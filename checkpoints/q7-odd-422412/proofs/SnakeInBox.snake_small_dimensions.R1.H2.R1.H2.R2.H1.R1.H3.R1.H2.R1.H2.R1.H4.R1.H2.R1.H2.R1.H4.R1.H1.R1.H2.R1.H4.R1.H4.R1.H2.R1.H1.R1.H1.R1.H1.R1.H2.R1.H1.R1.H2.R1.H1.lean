import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577494 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 119858445107246) (lf 548871) (lf 548871)) (lf 4094074931) (lf 7852433491) (lf 1925339)) (node (node (lf 116560313385109) (lf 16107044931) (lf 116560313385109) (lf 116560313385109)) (lf 12685107379) (lf 52233044189267) (lf 3326269)) (node (lf 1417385) (lf 1630279) (lf 893029) (lf 3441009)) (node (lf 7315365933) (lf 14832738445) (lf 132507057627309) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (lf 9002857885867424759956) (lf 48934106587207) (lf 1056889)) (node (node (lf 10330573028833030774804) (lf 123159664394326) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 106115557187741) (lf 6510321755) (lf 3457357)) (node (lf 100616656707719) (lf 127008023044231) (lf 127558852821190) (lf 3424633)) (node (lf 96768768688294) (lf 62127843434569) (lf 132506722107568) (lf 12483526684))) (node (node (node (lf 1663115) (lf 1876154) (lf 1663115) (lf 1663115)) (lf 35737953558569) (lf 66526426882121) (lf 3482023)) (node (node (lf 119859250954378) (lf 15369764960) (lf 119859250954378) (lf 119859250954378)) (lf 96718788228421268288241696) (lf 995415378645057692) (lf 3473755)) (node (lf 11879653543) (lf 15638143177) (lf 132506789404841) (lf 3408255)) (node (lf 62126769446929) (lf 114912858284177) (lf 8121131123) (lf 11678277678))) (node (node (node (lf 5436088337) (lf 133053792796736) (lf 5436088337) (lf 5436088337)) (lf 106115288719513) (lf 136903762043081) (lf 3326247)) (node (node (lf 53330676293657) (lf 128658296356966) (lf 53330676293657) (lf 53330676293657)) (lf 1663171) (lf 123709890961617) (lf 3408231)) (node (lf 96218878664843) (lf 1679437) (lf 15906726115) (lf 119856431841296)) (node (lf 132504104607889) (lf 63228026200147) (lf 66527500640313) (lf 15435874339)))) (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 7852204085) (lf 7852499029) (lf 7852630109)) (node (node (lf 1761433) (lf 16643981379) (lf 1761433) (lf 1761433)) (lf 1548475) (lf 1558297154224275530) (lf 3408193)) (node (lf 1876141) (lf 56630687948871) (lf 1941733) (lf 3359091)) (node (lf 11611234445) (lf 5302214727) (lf 62129722695761) (lf 123155503644696))) (node (node (node (lf 13745036271623) (lf 128655075131446) (lf 13745036271623) (lf 13745036271623)) (lf 11437260579666835947558) (lf 1540282755446358086) (lf 8658034801)) (node (node (lf 119309428007049) (lf 128657222615126) (lf 119309428007049) (lf 119309428007049)) (lf 864795044787617948) (lf 6241869853) (lf 3490127)) (node (lf 127005338427527) (lf 1646665) (lf 1908841) (lf 3539321)) (node (lf 11745444006) (lf 62128917192781) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 42334217707533) (lf 16241868914) (lf 42334217707533) (lf 42334217707533)) (lf 66524279136297) (lf 66526426865689) (lf 3375385)) (node (node (lf 12684861581) (lf 133055940280416) (lf 12684861581) (lf 12684861581)) (lf 106115557171377) (lf 6376087639) (lf 3375457)) (node (lf 12416589993) (lf 50033081294923) (lf 136905372803241) (lf 3539327)) (node (lf 106114751783081) (lf 132506252353741) (lf 7852679221) (lf 1523875))) (node (node (node (lf 114358941221000) (lf 14362001475) (lf 114358941221000) (lf 114358941221000)) (lf 106115288703129) (lf 123709622493337) (lf 3440943)) (node (node (lf 319523) (lf 131957099724906) (lf 319523) (lf 319523)) (lf 630857) (lf 15101264080) (lf 3211625)) (node (lf 129205167055019) (lf 5436448781) (lf 15772442795) (lf 128652524994576)) (node (lf 1466419) (lf 63227757748243) (lf 13872528070709319761976) (lf 16107044899)))) (node (node (node (node (lf 1597579) (lf 136351119769646) (lf 1597579) (lf 1597579)) (lf 12685058227) (lf 16443416787) (lf 1711438234930479196)) (node (node (lf 1499271) (lf 123159127523406) (lf 1499271) (lf 1499271)) (lf 4362575925) (lf 14832853195) (lf 3547567)) (node (lf 30239724216359) (lf 98531217821732469624815622) (lf 1612345848116297798) (lf 3506547)) (node (lf 15906250925) (lf 114363102478534) (lf 13577380161131920359472) (lf 128653061865496))) (node (node (node (lf 900812294115631238) (lf 12886425664) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416639155) (lf 118761685926086) (lf 8657969217)) (node (node (lf 1794205) (lf 123159932829786) (lf 1794205) (lf 1794205)) (lf 4228309039) (lf 6241755165) (lf 3424599)) (node (lf 8486322021408760414342) (lf 7047094345) (lf 66527500754985) (lf 3391869)) (node (lf 62125695688745) (lf 53331750363153) (lf 1666395090623021106) (lf 10469810204))) (node (node (node (lf 112711552868493) (lf 113262583201856) (lf 112711552868493) (lf 112711552868493)) (lf 66524279119897) (lf 66526426767385) (lf 3522845)) (node (node (lf 18143888220177) (lf 15704342629) (lf 18143888220177) (lf 18143888220177)) (lf 12953551024) (lf 53332555800657) (lf 3490145)) (node (lf 15637881001) (lf 58829174300683) (lf 9150666052578913616040) (lf 95667175669776)) (node (lf 132504104607919) (lf 123709085524113) (lf 136905641320661) (lf 13825761358))) (node (node (node (lf 936845489248239752) (lf 15033983072) (lf 936845489248239752) (lf 936845489248239752)) (lf 136902151184553) (lf 136904298930329) (lf 3195187)) (node (node (lf 1368227) (lf 136355548954736) (lf 1368227) (lf 1368227)) (lf 1745091) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 8633913990596238000266) (lf 100344827939109294114947084) (lf 7584194667) (lf 85772107743256)) (node (lf 11289920812058490978322) (lf 133605092925651) (lf 136905574121688) (lf 16644333688)))) (node (node (node (node (lf 581639) (lf 13087719478) (lf 581639) (lf 581639)) (lf 16443187381) (lf 16443482325) (lf 1056863)) (node (node (lf 117659959230598) (lf 131955220676686) (lf 117659959230598) (lf 117659959230598)) (lf 4094009373) (lf 1794259) (lf 3342661)) (node (lf 88858040197222780681601030) (lf 127008023060679) (lf 128108608643271) (lf 3342709)) (node (lf 3288719399) (lf 1712209) (lf 132506789224625) (lf 10469269532))) (node (node (node (lf 614411) (lf 14362820694) (lf 614411) (lf 614411)) (lf 1515577) (lf 48934106603545) (lf 3293443)) (node (node (lf 1532043) (lf 128657491050586) (lf 1532043) (lf 1532043)) (lf 35738222010417) (lf 123709890928797) (lf 3211609)) (node (lf 7046766631) (lf 13490512009) (lf 108807751456828358694338600) (lf 3506557)) (node (lf 62126769446957) (lf 132505178595533) (lf 134706483716307) (lf 131951865233436))) (node (node (node (lf 5301739527) (lf 15369502784) (lf 5301739527) (lf 5301739527)) (lf 66524279021593) (lf 119311441764505) (lf 3227941)) (node (node (lf 53328528777233) (lf 16241279077) (lf 53328528777233) (lf 53328528777233)) (lf 614467) (lf 106390194929471084095537184) (lf 3260771)) (node (lf 58827026554891) (lf 129207314800843) (lf 1630362445917470794) (lf 9664225296)) (node (lf 132503030833297) (lf 8855378520966094717072) (lf 1103514964915290292) (lf 14631067738))) (node (node (node (lf 29139004497941) (lf 15435874371) (lf 29139004497941) (lf 29139004497941)) (lf 9150449853405433594008) (lf 9150562459341049888920) (lf 3424567)) (node (lf 10773348927599370633250) (lf 1745101) (lf 8929260084949279064226) (lf 3309933)) (node (lf 4094009387) (lf 14832771277) (lf 7584194605) (lf 100065759117336)) (node (lf 837769598330101922) (lf 1089990970819895490) (lf 1121530463204868280) (lf 11677491246))))) (node (node (node (node (node (lf 548875) (lf 123156980039726) (lf 548875) (lf 548875)) (lf 7852171315) (lf 6241853525) (lf 1925307)) (node (node (lf 116560313417877) (lf 16107724912) (lf 116560313417877) (lf 116560313417877)) (lf 12685107379) (lf 12765570287955625001034) (lf 3309887)) (node (lf 1482921) (lf 47834058006599) (lf 958565) (lf 3457393)) (node (lf 7315234829) (lf 8707854109071898132620) (lf 1067481769849749676) (lf 113259898847256))) (node (node (node (lf 1368199) (lf 12214640694) (lf 1368199) (lf 1368199)) (lf 1499191) (lf 12617996333166656897094) (lf 1056881)) (node (node (lf 10330573028833030774792) (lf 14362124374) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 106115557138589) (lf 53332555816989) (lf 3359055)) (node (lf 127005875314855) (lf 7896134315035445444742) (lf 127558852821158) (lf 3449251)) (node (lf 96768768688294) (lf 62128917192783) (lf 1085497268139327664) (lf 105563585773596))) (node (node (node (lf 13624500363) (lf 15436562534) (lf 13624500363) (lf 13624500363)) (lf 35737953558553) (lf 66526426882073) (lf 3547567)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 96718788228421268288176160) (lf 6510338139) (lf 3490139)) (node (lf 12416524455) (lf 14564270217) (lf 136904835915977) (lf 3441023)) (node (lf 106114751783085) (lf 132506252353743) (lf 66528306159701) (lf 12214255651))) (node (node (node (lf 82209907429036952849055752) (lf 136352327729216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 136902151184567) (lf 119311441666201) (lf 3162411)) (node (node (lf 53330676293649) (lf 131956831289446) (lf 53330676293649) (lf 53330676293649)) (lf 1728707) (lf 123709823844560) (lf 3424615)) (node (lf 129204361732267) (lf 6241755211) (lf 15906726091) (lf 123154966773776)) (node (lf 7084346957107568115856) (lf 63227623530515) (lf 13872528070710125199448) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 128654538260526) (lf 1335431) (lf 1335431)) (lf 7852236853) (lf 7852433429) (lf 7852630077)) (node (node (lf 12282175623) (lf 16644595832) (lf 12282175623) (lf 12282175623)) (lf 12550824107) (lf 121510733439179) (lf 3440961)) (node (lf 1876149) (lf 47834057990151) (lf 2007269) (lf 3391859)) (node (lf 15906218155) (lf 12322848423588720623686) (lf 13577380161132188991568) (lf 10201374744))) (node (node (node (lf 22541666230281) (lf 131953610063926) (lf 22541666230281) (lf 22541666230281)) (lf 11437260579666835947558) (lf 14564384979) (lf 8658034785)) (node (node (lf 972878684850651272) (lf 131955757547606) (lf 972878684850651272) (lf 972878684850651272)) (lf 851282596235411612) (lf 6510321749) (lf 3162451)) (node (lf 127005875298439) (lf 5973286983) (lf 66528037642343) (lf 3187075)) (node (lf 1450033) (lf 53331750395921) (lf 1666395641519816786) (lf 117658213859356))) (node (node (node (lf 95117487743115) (lf 16644522104) (lf 95117487743115) (lf 95117487743115)) (lf 66524279136281) (lf 66526963769417) (lf 3490073)) (node (node (lf 14832607389) (lf 136354475212896) (lf 14832607389) (lf 14832607389)) (lf 106115490054320) (lf 6376087631) (lf 3408225)) (node (lf 11879653513) (lf 58829979623499) (lf 9150666052579048063144) (lf 83572547584016)) (node (lf 97318524493969) (lf 123709085556881) (lf 8121131093) (lf 12886237248))) (node (node (node (lf 936845489248239752) (lf 14362894422) (lf 936845489248239752) (lf 936845489248239752)) (lf 136902151184565) (lf 136903762026649) (lf 3457327)) (node (node (lf 352291) (lf 133056611369066) (lf 352291) (lf 352291)) (lf 11953940565911115726914) (lf 1859683) (lf 3309929)) (node (lf 129204361715851) (lf 7315628109) (lf 15772246187) (lf 131951059927056)) (node (lf 63225610018867) (lf 63228026183699) (lf 136905641238745) (lf 16107462768)))) (node (node (node (node (lf 106663500660870) (lf 12483739702) (lf 106663500660870) (lf 106663500660870)) (lf 16443154611) (lf 14832836821) (lf 1711438234930479164)) (node (node (lf 1761415) (lf 15369617486) (lf 1761415) (lf 1761415)) (lf 4362575917) (lf 14832853195) (lf 3178821)) (node (lf 56628540153895) (lf 118211393167559) (lf 1612345848116297766) (lf 3178869)) (node (lf 12684992653) (lf 13960339658) (lf 132507057856721) (lf 131951596797976))) (node (node (node (lf 900812294652502150) (lf 1523779) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416639143) (lf 1777753) (lf 8657838145)) (node (node (lf 12550643851) (lf 14630559834) (lf 12550643851) (lf 12550643851)) (lf 1432179870104207406) (lf 123709890978005) (lf 3473751)) (node (lf 8486322024707295297670) (lf 14027399367) (lf 66528037642313) (lf 3416479)) (node (lf 35737416622097) (lf 62127843385361) (lf 16443662563) (lf 15369207836))) (node (node (node (lf 918828891648401546) (lf 117660629778496) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737953443865) (lf 103972048106303450790821912) (lf 3326241)) (node (node (lf 35736342732825) (lf 15705350250) (lf 35736342732825) (lf 35736342732825)) (lf 12953518256) (lf 53332555800609) (lf 3514795)) (node (lf 15637749897) (lf 120410416455883) (lf 1925227) (lf 100065222246416)) (node (lf 132503030849681) (lf 132505178546321) (lf 136905641320629) (lf 14362001443))) (node (node (node (lf 5570453523) (lf 827459) (lf 5570453523) (lf 5570453523)) (lf 136902151184537) (lf 136903761928345) (lf 3309875)) (node (node (lf 1400995) (lf 136355683172466) (lf 1400995) (lf 1400995)) (lf 1679561) (lf 106994141370980030466244642) (lf 3457387)) (node (lf 8633913991695749628042) (lf 14027432139) (lf 7315742797) (lf 10200834072)) (node (lf 102816619602099) (lf 133605361377491) (lf 136905574121656) (lf 100067235512366)))) (node (node (node (node (lf 4765048839) (lf 113261912113206) (lf 4765048839) (lf 4765048839)) (lf 12685058197) (lf 14832803989) (lf 1056831)) (node (node (lf 1253401) (lf 133054732320846) (lf 1253401) (lf 1253401)) (lf 11658630518499183001628) (lf 1810525) (lf 3211591)) (node (lf 100617059377319) (lf 127008023109831) (lf 128108608643239) (lf 3252619)) (node (lf 34637770743847) (lf 53331750412365) (lf 132506990739664) (lf 10940022812))) (node (node (node (lf 5033517067) (lf 14631256154) (lf 5033517067) (lf 5033517067)) (lf 35737953558581) (lf 53332287348809) (lf 3326211)) (node (node (lf 1794187) (lf 131956025983066) (lf 1794187) (lf 1794187)) (lf 35738222010401) (lf 123709890863261) (lf 3359067)) (node (lf 3825606697) (lf 14564335817) (lf 108807751488355205353373736) (lf 3539325)) (node (lf 62125695672337) (lf 114912858316945) (lf 16309313715) (lf 133051376877596))) (node (node (node (lf 5301985297) (lf 126456722931776) (lf 5301985297) (lf 5301985297)) (lf 106115288719541) (lf 123709622509769) (lf 3309861)) (node (node (lf 53330676293661) (lf 16242221170) (lf 53330676293661) (lf 53330676293661)) (lf 680003) (lf 106390194929471084095471648) (lf 3309923)) (node (lf 10994466657705893576714) (lf 120410416439435) (lf 1630362445917470762) (lf 13087408144)) (node (lf 106114751733905) (lf 1728595) (lf 1117027413064843444) (lf 15033720928))) (node (node (node (lf 46731190542357) (lf 15436636262) (lf 46731190542357) (lf 46731190542357)) (lf 9150418326558640242840) (lf 9150593986187843141784) (lf 3473719)) (node (lf 1384611) (lf 1876173) (lf 8929278099347788546210) (lf 3285391)) (node (lf 7315234859) (lf 15906513101) (lf 110016382146554406048989228) (lf 12483493912)) (node (lf 1089973376486105250) (lf 1089990970954113218) (lf 1990891) (lf 13087653934))))) (node (node (node (node (node (lf 548883) (lf 11677769774) (lf 548883) (lf 548883)) (lf 4094107701) (lf 7852466261) (lf 1794235)) (node (node (lf 1253511) (lf 16241279043) (lf 1253511) (lf 1253511)) (lf 12685107371) (lf 1558297154291458130) (lf 3350935)) (node (lf 1876137) (lf 56630151028807) (lf 1876195) (lf 3482023)) (node (lf 11879686315) (lf 1695823) (lf 1080994217999302828) (lf 117657945423896))) (node (node (node (lf 1630343) (lf 15369420854) (lf 1630343) (lf 1630343)) (lf 34638441930803) (lf 1540282755513507922) (lf 1056865)) (node (node (lf 12416393353) (lf 15369683030) (lf 12416393353) (lf 12416393353)) (lf 106115557073053) (lf 6241869909) (lf 3408207)) (node (lf 100617059360903) (lf 8486430125394151096454) (lf 127558852591782) (lf 3473785)) (node (lf 11812593834) (lf 53331750412305) (lf 1990771) (lf 10469531676))) (node (node (node (lf 15944059559947) (lf 15704997994) (lf 15944059559947) (lf 15944059559947)) (lf 66524816023607) (lf 66526963769429) (lf 3383707)) (node (node (lf 10478164998020239958036) (lf 128657893703776) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 96718788228421268019740704) (lf 6510338135) (lf 3539291)) (node (lf 11342766217) (lf 15638012041) (lf 136904835915945) (lf 3473791)) (node (lf 97318524526737) (lf 123709085573265) (lf 66528306159669) (lf 12215148598))) (node (node (node (lf 114910844559497) (lf 13825065027) (lf 114910844559497) (lf 114910844559497)) (lf 136901614297257) (lf 136903762043033) (lf 3326251)) (node (node (lf 10625756967207516176400) (lf 133056342933606) (lf 10625756967207516176400) (lf 10625756967207516176400)) (lf 1859779) (lf 15101296856) (lf 3457383)) (node (lf 129205167038635) (lf 6241787981) (lf 15906726059) (lf 15369109520)) (node (lf 8855234388183685070992) (lf 63228026216531) (lf 13872528070710125199416) (lf 15704342563)))) (node (node (node (node (lf 1597575) (lf 131953073193006) (lf 1597575) (lf 1597575)) (lf 7852171285) (lf 14564368595) (lf 7852499005)) (node (node (lf 14429659271) (lf 117661569302606) (lf 14429659271) (lf 14429659271)) (lf 1532075) (lf 14832853203) (lf 3473729)) (node (lf 1026919682631073954) (lf 56630687883271) (lf 1892455) (lf 3424627)) (node (lf 12685025453) (lf 114912858300615) (lf 13577380161132188991536) (lf 15369175064))) (node (node (node (lf 40133852274697) (lf 133053121708086) (lf 40133852274697) (lf 40133852274697)) (lf 1396149973103861810) (lf 14564384967) (lf 8658034753)) (node (node (lf 1286283) (lf 133055269191766) (lf 1286283) (lf 1286283)) (lf 4362592311) (lf 6510321741) (lf 3359063)) (node (lf 6715398561535624495238) (lf 7047028807) (lf 62129454243913) (lf 3219847)) (node (lf 35737416622125) (lf 62127843418129) (lf 1666395641519816754) (lf 119857237147676))) (node (node (node (lf 112709673787531) (lf 12885450816) (lf 112709673787531) (lf 112709673787531)) (lf 35737953542169) (lf 53332287234073) (lf 3522841)) (node (node (lf 121508719730837) (lf 15435874405) (lf 121508719730837) (lf 121508719730837)) (lf 106115490054320) (lf 6376054863) (lf 3440993)) (node (lf 15637815465) (lf 58829979639883) (lf 8855486620552901755048) (lf 85771570872336)) (node (lf 132503030849705) (lf 132505178579089) (lf 8121131061) (lf 1597475))) (node (node (node (lf 114361021636748) (lf 14630469699) (lf 114361021636748) (lf 114361021636748)) (lf 136901614280857) (lf 136904298930377) (lf 3522863)) (node (node (lf 417827) (lf 136355146301546) (lf 417827) (lf 417827)) (lf 1646787) (lf 63229100089443) (lf 3342697)) (node (lf 6862972516324592599178) (lf 6241755149) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 63225610002451) (lf 102157552558725185994768402) (lf 136905641107641) (lf 16241279011)))) (node (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 12685090997) (lf 16443449557) (lf 1711438234930348092)) (node (node (lf 1761463) (lf 126457662455886) (lf 1761463) (lf 1761463)) (lf 4362575901) (lf 1810651) (lf 3195205)) (node (lf 30239724199943) (lf 127007486189767) (lf 1612345848116068390) (lf 3277173)) (node (lf 15906349229) (lf 13960339654) (lf 132507057856689) (lf 133051108442136))) (node (node (node (lf 1138699) (lf 1597626) (lf 1138699) (lf 1138699)) (lf 12282388647) (lf 53332287348821) (lf 3162371)) (node (node (lf 14698127499) (lf 15369715802) (lf 14698127499) (lf 14698127499)) (lf 1581121) (lf 123709890977997) (lf 3490135)) (node (lf 1384489) (lf 14564270279) (lf 66528037642281) (lf 3441021)) (node (lf 62126769446959) (lf 62128917192721) (lf 16443662547) (lf 126454307012636))) (node (node (node (lf 918828892453707914) (lf 119859653066816) (lf 918828892453707914) (lf 918828892453707914)) (lf 66524816023593) (lf 123709622509781) (lf 3178789)) (node (node (lf 53328528777241) (lf 16107044965) (lf 53328528777241) (lf 53328528777241)) (lf 106115490054320) (lf 53332555735073) (lf 3539297)) (node (lf 1400875) (lf 129206509478091) (lf 59930565173323) (lf 12483428368)) (node (lf 106114751766673) (lf 132506252353681) (lf 134706483601589) (lf 14362632278))) (node (node (node (lf 1220629) (lf 1597541) (lf 1220629) (lf 1220629)) (lf 136901614182553) (lf 8265118743802991411352) (lf 3326259)) (node (lf 1466531) (lf 1745097) (lf 133606435250403) (lf 3539307)) (node (lf 1417261) (lf 14832738507) (lf 7315742765) (lf 10939990040)) (node (lf 133602945179827) (lf 981902380739748034) (lf 136905573990584) (lf 12483674158)))) (node (node (node (node (lf 1122439) (lf 117659958689846) (lf 1122439) (lf 1122439)) (lf 16443220149) (lf 9003002018649834406036) (lf 778303)) (node (node (lf 48932092846089) (lf 136353267253326) (lf 48932092846089) (lf 48932092846089)) (lf 106115557187765) (lf 53332555817045) (lf 3293511)) (node (lf 96218610196615) (lf 118211393151111) (lf 128108608413863) (lf 3375481)) (node (lf 3154468903) (lf 62127843434573) (lf 132506990739632) (lf 95667980976156))) (node (node (node (lf 1155211) (lf 15033909344) (lf 1155211) (lf 1155211)) (lf 31339772813337) (lf 66526963769431) (lf 3350935)) (node (node (lf 1794235) (lf 133055537627226) (lf 1794235) (lf 1794235)) (lf 35738221944865) (lf 1008927827197329564) (lf 3391835)) (node (lf 7046832169) (lf 15638077641) (lf 136905372803303) (lf 3359103)) (node (lf 35737416572945) (lf 123709085573321) (lf 1099011914909499570) (lf 136349911810076))) (node (node (node (lf 5301985287) (lf 128655746220096) (lf 5301985287) (lf 5301985287)) (lf 136901614297269) (lf 136904298930391) (lf 3326245)) (node (node (lf 35736342700049) (lf 16643981413) (lf 35736342700049) (lf 35736342700049)) (lf 811075) (lf 106390194929471083827036192) (lf 3342691)) (node (lf 10994736873683535806474) (lf 129206509461643) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 132504104607913) (lf 50033618231379) (lf 2039929) (lf 1335397))) (node (node (node (lf 99516339658901) (lf 15704342595) (lf 99516339658901) (lf 99516339658901)) (lf 9150449853405433495704) (lf 9150593986187708924056) (lf 3506487)) (node (lf 1417379) (lf 1876181) (lf 827491) (lf 3375473)) (node (lf 4094042157) (lf 14027432077) (lf 132507057873101) (lf 105563317338136)) (node (lf 1482805) (lf 1744981) (lf 1990875) (lf 113261375242286))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369355310) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825639445) (lf 5973385237) (lf 133056612221114)) (node (node (lf 1499289) (lf 16241942642) (lf 1499289) (lf 1499289)) (lf 12685107371) (lf 1558297154291458122) (lf 3375425)) (node (lf 1482925) (lf 56630687899719) (lf 1908965) (lf 3506545)) (node (lf 12684992683) (lf 5436465223) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 31339772796967) (lf 1540282755513507910) (lf 1056833)) (node (node (lf 14563877001) (lf 126458199326806) (lf 14563877001) (lf 14563877001)) (lf 864795044787683484) (lf 6241869901) (lf 3457359)) (node (lf 127005875364007) (lf 8486466154191170060422) (lf 127008761233574) (lf 3506553)) (node (lf 11812593830) (lf 62127843434513) (lf 64329148555347) (lf 13087506460))) (node (node (node (lf 24740957921293) (lf 16107651184) (lf 24740957921293) (lf 24740957921293)) (lf 31339772715033) (lf 53332287332377) (lf 3490065)) (node (node (lf 10478164998020239958028) (lf 131956428636256) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 96718788228420168508112928) (lf 6510338127) (lf 3318163)) (node (lf 15637749927) (lf 1663051) (lf 136905372803273) (lf 3506559)) (node (lf 132503030849709) (lf 132505178595473) (lf 7852679253) (lf 1523747))) (node (node (node (lf 96766755176584) (lf 13826023502) (lf 96766755176584) (lf 96766755176584)) (lf 136901614297241) (lf 136904298930389) (lf 3408175)) (node (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (lf 598083) (lf 15101296848) (lf 3506535)) (node (lf 102816082649227) (lf 7315529805) (lf 15772442827) (lf 126453501706256)) (node (lf 8855301943827363070096) (lf 50033618214931) (lf 13872528070710125068344) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 133052584837166) (lf 1335435) (lf 1335435)) (lf 12416622771) (lf 14832804051) (lf 7315628093)) (node (node (lf 14429905049) (lf 119860592590926) (lf 14429905049) (lf 14429905049)) (lf 1548349) (lf 14832853203) (lf 3522881)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 57731273482311) (lf 3473779)) (node (lf 11879686285) (lf 114363102478534) (lf 13577380161132188794928) (lf 126454038577176))) (node (node (node (lf 110512261177481) (lf 136351656640566) (lf 110512261177481) (lf 110512261177481)) (lf 1396149973103861798) (lf 14430134471) (lf 8657969249)) (node (node (lf 1532061) (lf 136353804124246) (lf 1532061) (lf 1532061)) (lf 4362592303) (lf 6510321693) (lf 3408215)) (node (lf 8486285992611741450374) (lf 5973352521) (lf 66527500755017) (lf 3375485)) (node (lf 35737416622121) (lf 62128917192777) (lf 1666395641519685682) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 13087801408) (lf 95118293082253) (lf 95118293082253)) (lf 66524816023605) (lf 66526963769369) (lf 3490077)) (node (node (lf 990895282651824268) (lf 15436914790) (lf 990895282651824268) (lf 990895282651824268)) (lf 12953551032) (lf 1843297) (lf 3473761)) (node (lf 12416524425) (lf 50033081278475) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 106114751783057) (lf 132506252353737) (lf 112434528969722038816768052) (lf 1597603))) (node (node (node (lf 114361021636744) (lf 14631329882) (lf 114361021636744) (lf 114361021636744)) (lf 106115288604825) (lf 123709622395033) (lf 3162419)) (node (node (lf 811043) (lf 133057014022256) (lf 811043) (lf 811043)) (lf 1679555) (lf 106993846205060452603936802) (lf 3359083)) (node (lf 8633859947400709554314) (lf 7315496973) (lf 1941613) (lf 136349106503696)) (node (lf 11289650596080848748562) (lf 120410953392339) (lf 136904835801273) (lf 16241680498)))) (node (node (node (node (lf 319495) (lf 12214362166) (lf 319495) (lf 319495)) (lf 12416622741) (lf 14564368533) (lf 1711438234393477180)) (node (node (lf 14429905031) (lf 128656685744206) (lf 14429905031) (lf 14429905031)) (lf 4094074909) (lf 14698569931) (lf 3293509)) (node (lf 56628540203047) (lf 113812943986823) (lf 1612345298024710182) (lf 3309941)) (node (lf 1433647) (lf 13893189830) (lf 132507057660081) (lf 136349643374616))) (node (node (node (lf 352267) (lf 13825949774) (lf 352267) (lf 352267)) (lf 101167352135846) (lf 66526426882133) (lf 3187075)) (node (node (lf 14698373277) (lf 126458467762266) (lf 14698373277) (lf 14698373277)) (lf 35738356260921) (lf 123709890977949) (lf 3539287)) (node (lf 3288670247) (lf 15638012103) (lf 108807456308923179341512744) (lf 3473789)) (node (lf 62125695688721) (lf 123709085573325) (lf 16443662515) (lf 128653330300956))) (node (node (node (lf 3154255879) (lf 123158187999296) (lf 3154255879) (lf 3154255879)) (lf 66524816023577) (lf 136903762043093) (lf 3195173)) (node (node (lf 35736342732817) (lf 16108003440) (lf 35736342732817) (lf 35736342732817)) (lf 581699) (lf 106390194929471084095537232) (lf 3162467)) (node (lf 58827026571307) (lf 113813212455051) (lf 59930565173291) (lf 105562780467216)) (node (lf 132504104607917) (lf 8265082710607389065360) (lf 136905641074869) (lf 14630469667))) (node (node (node (lf 15944596496403) (lf 1876163) (lf 15944596496403) (lf 15944596496403)) (lf 7084382990303170461848) (lf 9150593986187843240088) (lf 3359031)) (node (lf 1859747) (lf 1876169) (lf 8634112179769926238370) (lf 3244397)) (node (lf 3288703019) (lf 15906480331) (lf 7584194637) (lf 95667712540696)) (node (lf 133603213631667) (lf 1089988771796639938) (lf 136904768684216) (lf 105564793733166)))) (node (node (node (node (lf 11208302727) (lf 119858981978166) (lf 11208302727) (lf 11208302727)) (lf 16443154581) (lf 1761367) (lf 210015311609918)) (node (node (lf 10330573015638421438472) (lf 119861129461846) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106115557187757) (lf 53332555817037) (lf 3342663)) (node (lf 127005338443943) (lf 127007486173319) (lf 127008828350631) (lf 3408249)) (node (lf 11142112670088899674150) (lf 53331750412361) (lf 132506990543024) (lf 100066027552796))) (node (node (node (lf 1400971) (lf 1523813) (lf 1400971) (lf 1400971)) (lf 66524279136309) (lf 53332287348761) (lf 3449251)) (node (node (lf 14698373259) (lf 136354072559706) (lf 14698373259) (lf 14698373259)) (lf 96718788228421268288241712) (lf 1008927827197264028) (lf 3440987)) (node (lf 7046897705) (lf 14027399305) (lf 132506789404873) (lf 3383707)) (node (lf 62126769446953) (lf 132505178595529) (lf 2007157) (lf 11677319203))) (node (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 106115288719529) (lf 123709622509721) (lf 3211559)) (node (node (lf 53328528744465) (lf 16644874360) (lf 53328528744465) (lf 53328528744465)) (lf 1630403) (lf 106390194929469984315408416) (lf 3359079)) (node (lf 102816082665643) (lf 8634058123378647646346) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 132503030800529) (lf 63227757764691) (lf 66528306077753) (lf 1876131))) (node (node (node (lf 98966516727957) (lf 15705071722) (lf 98966516727957) (lf 98966516727957)) (lf 9150449853405299277976) (lf 1794139) (lf 3522871)) (node (lf 1482915) (lf 1026937276964864194) (lf 860261) (lf 3408241)) (node (lf 3288702989) (lf 15906611405) (lf 132507057873069) (lf 10201096216)) (node (lf 3825639475) (lf 5973385299) (lf 1990843) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fda1f9c3f30861 0x1d5a47ac1b70382 0x23d647a8751036a 0x23de1d184c70715) (w 0x23e616b82dd0a21 0xe4a47dc33b05fd 0xccc1c948fd8732 0x1cfc36f48ff872e)) (q (w 0x1b8c39186689203 0x230c29588ca9207 0x241e227878e920b 0x1e4a484c73f0d0d) (w 0x242e47888c7089e 0x230a347c6430d1d 0x1c82483c8e7120e 0x243e345890d8e46))) (q (q (w 0x244639087230e01 0x70416249138b22 0x245e27a8520922b 0x1fca231c46305fd) (w 0x1b3248cc2af055a 0x178a48dc7210e46 0x1cf430f491d8a56 0x1cfc38e491f8c8a)) (q (w 0x248e39f86c89243 0x1b24492c73f0e79 0x24a626e89278c3e 0x24ae47183b50ecd) (w 0x3e434b86c70cb5 0x1b92497c2eb125b 0x24ce28b89318c82 0x187c492c9250e39)))) (q (q (q (w 0x179249bc91d126b 0x248433b49398e3a 0x24ee18083969243 0x23ea49ec1470aa1) (w 0xe5249fc39506e6 0x1cfc37e494186e6 0xbfa4a2c73d1287 0x191a1e0c3bb0782)) (q (w 0x5a40d446478da6 0x252608b819e928f 0xb124a5c3990729 0x1d1c30f494d836a) (w 0x187c3218748929f 0x254e180839492a3 0x37c26e49558846 0xab44094957876a))) (q (q (w 0x130c262889e92b3 0x228426488b092b7 0x24fc1cb495b92b6 0x257615787f4927f) (w 0xb1426e85e10b21 0x257e34386c90dfa 0x19ba4b0c0f50025 0x14742a7466f8e56)) (q (w 0xd5c1c74963866e 0x176a4b2c3b906af 0x14d42c649678432 0x7c01941b18362) (w 0x25a64a186de803f 0x25ae2f489110b19 0x25b631085710a56 0x58c4b7c1c70349))))) (q (q (q (q (w 0x83e10781f892e3 0x4324b9c3c30b35 0x11c4055497584d2 0x25e623784e892ef) (w 0x25ee39887330d95 0x4a4bec3c309d1 0x1cba4bfc86b0faa 0x1b4c36849818c8a)) (q (w 0x1a9e38286a69307 0x237c13984710bf1 0xb4a4c2c5070a16 0xf3c274498783ba) (w 0x1aa636986a89313 0x1a224c5c63f0cf1 0xb0c4c6c7310e66 0x2d605a8012931f))) (q (q (w 0x1b244c8c73f0d75 0x1f2405a883a9327 0x1f6400940b5906a 0x2dc05987d990de) (w 0x264439740b3816a 0x213c3e58012816b 0x1f6c4388012932b 0x20d43e480128fb7)) (q (w 0xaaa4ccc0ad132f 0xb3c169899b831a 0x267e1de82fe933b 0x267a4d0c31b071d) (w 0x1d0c30f499f896a 0x25464a8867e8e87 0x25d24d1c19105a1 0x1164231497584de)))) (q (q (q (w 0x132c266889e88b3 0x19ae320866a88c7 0xbfa4d2c239045d 0x216442889a7876e) (w 0x2074264881e9353 0x229426488b49357 0x1f7e3ef8012935b 0x2ec00949af85fe)) (q (w 0x26ce39f86769363 0x1a1a4dac90f0bcd 0x26e611789b79366 0x1ab2358c7230d61) (w 0x26f638e89bb8e7e 0x4a4dfc5e7084e 0x1d124e0c8190f8a 0x190c33649c38e0a))) (q (q (w 0x19b60b081a48c87 0x22ba4e2c1c305a1 0x271e429881d048a 0x208440e843d105d) (w 0x272e4dd86c89393 0x21524e6c7330e61 0x4324e7c9950176 0x1f543ff829d0392)) (q (w 0x27460c68839114a 0x25d24e9c1c30219 0x204c41287c5053e 0xac40e187f493ab) (w 0x1f24420881312ea 0x1f1405c80128f93 0x1f5408647c59032 0x1a4c17547d5914a)))))) (q (q (q (q (q (w 0x3e431e865c92eb 0xbac103892c8c7b 0x19763568426840f 0x20c4356c0b91329) (w 0x274e0e489d2925b 0x275e41e84c51071 0x276605e80b90fb1 0x27024edc2b10fed)) (q (w 0x277605c8995055a 0x137a4efc1d10599 0x260435149e192f6 0x278e09381a69303) (w 0x1cfc35149e583a2 0x1af639986bc93cf 0x27ae24289e98d5e 0x27b6313862110c5))) (q (q (w 0xe524f7c31b0729 0x9cc4bb49f18626 0x23c40e8881092ef 0x229a4f9c6230c42) (w 0x232a4fac8ab0a7a 0x1aca4fbc6250c42 0x53408649f99262 0x6342fa85f7043a)) (q (w 0xe4c1ba84e693f7 0xb424ffc3b713fb 0x3d411b4a0183ae 0x26144fd8a0381e2) (w 0xb3c16985dd08e2 0x334041498584c2 0xc9a041c21b0836 0xdd417f40cd85be)))) (q (q (q (w 0xc9e273838f05c2 0x49c4e98211046d 0x49c0d449d39406 0x23941f288b693f7) (w 0xb0c484873c9407 0x281614a89098c3e 0x281e42a83e510c1 0x1eda504c2950f39)) (q (w 0xb942934a0b852a 0x14ac28a4a0d85be 0x1f043fd8012941f 0x219c3e880129423) (w 0x284e27688c48fa3 0x4ba50ac5810b35 0xcf42a7412f81e2 0x7ea50bc59f0b3a))) (q (q (w 0x1d1a50cc2130b6e 0x142c2f947478da6 0xd042d04a1b8a0e 0x19043814a1d8676) (w 0x1ffc21e8810943f 0x1ebc25488b09443 0x14241bd85849447 0x289e39f86ee944b)) (q (w 0x28a62c589110bd1 0x9e613e810304f1 0x9f6080810704f5 0x1c32515c1b30589) (w 0x250c377470d8e46 0x16741bc85828ddf 0x1cfc3844a2d8b42 0x16741bd85828e13))))) (q (q (q (q (w 0x28be08281510b42 0xb02518c31d0729 0x1bf2519c615131a 0x246c26f4a358e12) (w 0x28e610a82aa946f 0x157251dc71d0bd1 0x1cd2377c58f0dde 0x1c8639086150c7e)) (q (w 0x160a51ec0930025 0x14ac5144a3f8a12 0x1c7a514c6190ae2 0x17943088a41939a) (w 0x24ee1a3893a9487 0x1954522c72b0c69 0x564523c0f9000e 0x113c2f34a4982ae))) (q (q (w 0x2936399870a9497 0x1b82527c7090e39 0x184a370c70b0e66 0x18d4003470b851e) (w 0xccc06646358c6e 0x29464e686fe8c6f 0x16ba529c0250729 0x24842f44a558b82)) (q (w 0x18dc1c94921845e 0x6140b84637872e 0x90c122879694af 0x296e15582cc94b3) (w 0x4040818a5d83ba 0x29861df82fe94bf 0x292a531c5c10c29 0x113c51b8a4b8496)))) (q (q (q (w 0x299608b8516946f 0x13e607b850509f1 0x19ea533c4af0c21 0x15bc3094a698c82) (w 0x29b61ac839694d7 0x29be1da81b70b21 0x1a32351c9430d45 0x222a4a1c7030c82)) (q (w 0x8b2538c84f048a 0x1bca539c2c1136e 0x6340d246f38e0a 0x5040d24a75830e) (w 0x29a653486e494ef 0xe52378c7330de1 0x72c0d34a79877e 0x29ee29f859a8397))) (q (q (w 0x1aaa53ec56f0b35 0x14a428846ab8e56 0x2a06445801294ff 0x138a4cfc4b3133d) (w 0x14a42f44a838786 0x186448a4a858b42 0x6ac2c749158c3a 0x20340d9876a950f)) (q (w 0x185a544c197036a 0x2ec4ca4a8b8ae2 0x214c26489ce951b 0x92c43149cf8046) (w 0x2a4618a8394951f 0x163a549c0231361 0x1c8c3714a958ae2 0x1c8e18d83968dc7))))))) (q (q (q (q (q (q (w 0x26a254bc095139d 0x26a6428884f077a 0x139254cc4b505fd 0xfc0d24a9b88aa) (w 0x4c401f8a76953b 0x28f4218831b0266 0x115454b87cb109e 0x8c1c289a9139e)) (q (w 0x2a5e20982fe8267 0x130c549ca9310a9 0x213c0998a9f90ae 0x2a4a099c3930f96) (w 0x213c09988510996 0x126624c81338f96 0x132c42889a90725 0xe5a24cc49910aa))) (q (q (w 0x21542658851085e 0x4cc4e7849907de 0x4ce3e5884f153e 0x16fc2e085f110c5) (w 0x4cc02089948933 0x144c2ab858c8267 0x8c0994557833e 0x273e02d88508267)) (q (w 0x166c2cf814d0a9d 0x115422d82fe9527 0x2a8623682fe953f 0x1762551c40f05fd) (w 0x2a962f885f70432 0x179a553c4b31531 0x2ec51e4aa98886 0xe42555c7cb109e)))) (q (q (q (w 0x122e18984310916 0x15c42d58a350b1d 0xe4a24cc6190932 0x29a41174a358082) (w 0x14a42df85f094d3 0x1bf4397858d0c22 0x14a42fb4aad8c32 0x8bc28a8239155f)) (q (w 0x2ab432286770dbe 0x1b942ab46df8c3a 0x18fc32086fd0cd2 0x19dc33c867b0c8a) (w 0x1864125852b045e 0x215a2abc1170c3a 0x2aac42a84c309d2 0x10b41ab8a9e8c7f))) (q (q (w 0x215c42888590c7e 0x1f2c4278a3d0986 0xd5e55588550996 0x17c42fa81510a99) (w 0x216c2ab88630c7f 0x13ec3fb88f50a4e 0x10c1ae81a910ba 0x4cc3e58859109e)) (q (w 0xf0c42f83c5077a 0x10c41f88411072e 0x20543e5884f147a 0x1154044877d012a) (w 0x132c42883571352 0x2aac42a84c310ae 0x16444b485148c83 0x120424c46778c32))))) (q (q (q (q (w 0x218427685710dbe 0x19dc29485f10ba2 0x12660a685f68903 0x6a40b081e70292) (w 0x45c2404679834e 0x4cc33c87f711ea 0x6dc2ab448190be 0x1fdc01f81a88aaf)) (q (w 0x4cc24088630aae 0x1d5c4d483990efa 0x21441e1885f078a 0x120626188570996) (w 0x13922abc16b0351 0x218c33cc5f10832 0x45c33b85290a56 0x21742ab87f711ea))) (q (q (w 0xc0418d885b0902 0xf0c22a885f0c82 0xd5c1cc89a9078a 0x25451e8089102a) (w 0x132c261885110ae 0x1f2c4278aab10aa 0x1bcc2ae41338266 0x120619a839486af)) (q (w 0x2f4418464189d2 0x4cc42984c910aa 0x19de1de89a68267 0xe4236fc0bd1069) (w 0x6544d147cb878a 0xe3a4d1ca2512d3 0xb7c1cb49a78786 0x1f64264897e9353)))) (q (q (q (w 0x1e043ba80129557 0x2ab60d582d28eeb 0x22d2558c2e11351 0x22e2559c8930996) (w 0x8541684ab59452 0x79455cc2d3156f 0x185a55dc103020e 0x1a2322c6450e5e)) (q (w 0x2af603681db0066 0xbac0038a450d25 0x1dc01680290d27 0x34405080a300f6) (w 0x20dc265883a80f7 0x7e410882ce948b 0x132c45f4abf841e 0x103c2724ac1913a))) (q (q (w 0x3ee07d80129587 0x2b163ec84cb0fa1 0xb44167814904f5 0x2b261e782fe958f) (w 0x2b2e2f8850b1549 0x206a566c0bb135d 0x1e1a567c81f0996 0x1392568c7830996)) (q (w 0x11e4569c4e906f2 0x223256ac2f305f2 0x118e231888f0992 0x224a56bc239046d) (w 0xb3a56cc8a5099a 0x6341674adb84be 0xcec2724add85a6 0x5340f24adf89ce)))))) (q (q (q (q (q (w 0x13344334ae195ba 0x13344544ae390d6 0x16c41b4ae5912e 0x1ff426687fe95cf) (w 0x22ac266889895d3 0x20dc266883895d7 0x20ea577c0bd15db 0x22da578c8390992)) (q (w 0x2002579c8a70992 0x1e1a57ac7ff0992 0x185a57bc7850992 0x2be630c85710952) (w 0x2bee45584c91175 0xbfa27bc50509ed 0x200a017c105005e 0xc8a57ec7fd098e))) (q (q (w 0xbe425f4aff866a 0xed426e44bd897a 0x2c063698706897f 0x2c0e2f881510be9) (w 0x26de11689b70589 0x179a582c3cb09cd 0x1704492c61f124a 0x2c2649384d8960f)) (q (w 0x120c585c6bd0e81 0x18942508b0d8c3e 0x9640514b0f8986 0xd3c3494b118056) (w 0xa541604b138692 0x26d41604b158c4e 0xdfc2c149b58c5a 0x120c32286ba8b07)))) (q (q (q (w 0x10bc216841c8c8b 0x2c5e0ee859c8d77 0xca58cc5710ab1 0x1682010c0210672) (w 0xf7434943398a7a 0x11a417f4b1b87ce 0x14a42d04b1d88de 0x95c16285e90356)) (q (w 0x2a862338aa0963f 0x160a564c3c91591 0x2c862d0859b0322 0x6a2591c4a1090d) (w 0xd1c1c94a7794ee 0x12144c984d8964b 0x16ac3698710964f 0x2c043684b298d86))) (q (q (w 0x25464a8822c9603 0x2cae06a80ad0f39 0x2cb609185410a45 0x1362597c39f09b9) (w 0x76c1694b31889e 0x2cd60a0812e9667 0x1d1e30f87470d69 0x2c2259bc7410c3d)) (q (w 0x1cfc32e4b39895e 0x1cc43998b368cbb 0x2c2259dc6110e7f 0xa841674b3d8942) (w 0x1cc43998740967f 0x1a6634c82ea8e63 0x148a32ec65d0d91 0x270c3724733804e))))) (q (q (q (q (w 0x203429585110c3e 0x1d061cc84e28dcb 0x136a4e1c98d0c2d 0xf0c1c94b418732) (w 0x164e2c985f09687 0x1cf639e892309ad 0x185a35ac6d30d69 0x26c2398c61f0e62)) (q (w 0x162a491c7c10ff6 0x14ac488c91d1222 0x19fa4d8c809101a 0x92c4a8467f8d22) (w 0x2d1e1e18394968b 0x2c225a4c0250861 0x8e42f24b4b81c2 0x2d3e1c987fc969b))) (q (q (w 0x2d462c58b0109ad 0x185a5a9c15105a5 0x1b4636886d30e72 0x139239cc39909cd) (w 0xc942184b558866 0x10cc21843259692 0x2d6613285f696af 0x18fa5adc3a30b1d)) (q (w 0x8c0974b5d88ba 0x264c26d4b5f846e 0x1c14360848496c3 0x2d8e2c587038e06) (w 0x187a5b2c0bd0fe9 0x10345614945928a 0x2d9e29585109587 0x2da636686b10849)))) (q (q (q (w 0x17da5b5c25f046d 0x2db62a285230286 0x3845b7c0890eed 0x2dce091852296e3) (w 0x2dd62c58a510c21 0x148429180270645 0x2de618f852696ef 0x24f6290893d0a4d)) (q (w 0xe4a5bdc53d0be1 0xe645924b7d86ba 0x1fec3e08a3c96ff 0x28f61aa83928f83) (w 0x197426b4b818cee 0x2e0417f465d898a 0x2e0e24d84e49703 0x17dc5c2c1470a99))) (q (q (w 0x10c4047847c970f 0x1a5e34b82ea9713 0x187a5c5c2570eed 0xee41c947458e8a) (w 0x11741924b8d86aa 0x2e365c682fe971f 0x17d239ec73d0c3d 0x1b4c3614b9188d6)) (q (w 0x2e4e49b880c8d87 0x2022372c6e51011 0x252c26b4b939726 0x2ba422a8324972b) (w 0x136a57ec7fb15fa 0xe642c84927924e 0x187c5858484972f 0x139c20984e89617)))))))) (q (q (q (q (q (q (q (w 0x2e6e1cc873c9733 0x23da5cec3090715 0x14a42f148f78612 0x2e8618d8430973f) (w 0xbfa5d1c53d0b35 0x90c1624ba595a6 0x2ea613185f4974f 0x7a27cc2e509f1)) (q (w 0x3dc27b401f828a 0x7ee07a81fa828b 0xfd2096c0f10259 0x142c2ec43f585c6) (w 0x13ee07b84fa89ef 0xfe2191c2df0645 0x3cc0b643f985c6 0x5c6079817082db))) (q (q (w 0xfda0b7c0f302dd 0xb8c1fd43f785c6 0x4c6078813087f7 0x7e22ecc50712c5) (w 0x142c4b341f981ea 0x176e28585da92c7 0xd7a0b9c0f302e5 0x141c2a5435f85c2)) (q (w 0x1536283854c8a97 0x16122a8c5070aa1 0x141c2a745858a12 0x83e07a820e8a9f) (w 0x27b24b3c0f51431 0x3cc52b49f393e6 0x295e16f8afe9433 0x14da48ec6291239)))) (q (q (q (w 0xb5c188453789fe 0x576075815c8623 0x14ea29cc4ff0a71 0x140c2e7453b89fe) (w 0x7c607681f08b9f 0x462076c0ed03dd 0x14042bd411981d2 0xfb616d83ec83df)) (q (w 0xc3a0adc0eb02b5 0x3bc278430f85ae 0x13be07784ee89e3 0x2752279c0ef09e5) (w 0x18ac525457b84c2 0x292e2618b2293ab 0x6c24abc62f12ad 0x9843e441b18c52))) (q (q (w 0x1fc63f88a808f93 0x12fa07ac0f5157d 0xb244e944bf8c5e 0x2a0625c84e493a7) (w 0x292251bc62b146d 0xb645894a4981d6 0x2bfe2618b3c957f 0x2d42589c2db1635)) (q (w 0x130c5934b1b8c5e 0x28163138a049647 0x1a4afc62d12bd 0x18ec00346398c72) (w 0x18ee32a80f8800f 0x3e232ac65701f1 0x196c07c46578cb2 0xace34182b281f3))))) (q (q (q (q (w 0xdc2175c69505d5 0x1d2430f43718d42 0xdc638283708c3f 0x193a325c6d30c95) (w 0x1a44326464f8da6 0x194634886508c9b 0x198a32cc72b0dad 0x1cb4338465b8e56)) (q (w 0x195639686548cc7 0x195a175c72d05d5 0x1bec36c46578e36 0x1a0e363869c8ce3) (w 0x1a5a31cc6c70c71 0x1a1432946918d8e 0x198634286608ca7 0x19d2332c6850cc9))) (q (q (w 0x1a1434046758d0a 0x1e34280068d03 0x4a078c0f10025 0x3dc00940ff81fe) (w 0x39e073801281ef 0x4a079c0f30025 0x1f7400940fd81fa 0x1a563f180128d0b)) (q (w 0x4a34bc7ef0025 0x1e6c009469d8fd6 0x1b1e3f380128d43 0x432009c74f0025) (w 0x3c086400b8016 0x4363e7810c801f 0x13ba278c2dd09e1 0xb7427944ef85ba)))) (q (q (q (w 0x13c627e84f089e7 0x13ca277c4fd09dd 0x21dc3ef44f389fa 0x51617281448da7) (w 0x176227dc50509f5 0xb9407b45d9828e 0x39e3e680e681ef 0x432342c8750d09)) (q (w 0x21ec34a410d90ee 0x1a5e44386968d2b 0x1a8234ec8830d39 0x21fc36346a18f4e) (w 0x4e3ad80128d8f 0x1a4236bc62515fd 0xe3a21bc441086e 0x1b6c27944418602))) (q (q (w 0x1b661a68b9c89e7 0x15c42c546fb8ffa 0x1c6e35e86a48e0b 0xf0c37d472b890e) (w 0x153c2d046fb8732 0x1cb651f81910202 0x25823a4c5ff0fe9 0x139a3a7c00f0016)) (q (w 0x126c242479b8936 0xe523e7c4e70f9b 0x1af459b47dd885e 0x1f8e1a68b0c8fbf) (w 0x24ba3f3c32f125d 0x2cd2297c52f0a62 0x1a1a3f5c2370122 0x25142c747ef923e)))))) (q (q (q (q (q (w 0x179c4de842490eb 0x2c361a9839295ff 0xd344a786c3090d 0x2bd45d087fc964f) (w 0x64451f4b3d8996 0x1d125a8c59b0b42 0x202c4068b190de6 0xf1447a858e973b)) (q (w 0xa4c31e4bab8732 0x2ebe1cc84e8975b 0x24f25d8c23305a5 0x17445bd4bb38602) (w 0x2ede04880f6976b 0x185a5dcc2a505a1 0xb4434c828f094e 0x14cc0d581bb0c7a))) (q (q (w 0x162c2c787510a6a 0x139c1cc83c51756 0x2eae3df87f9100a 0x162a5ddc3c309cd) (w 0xdd41c94945928a 0x270e4e182c2977b 0x1fca5dfc34d090d 0x2bc3fa4bc1810e)) (q (w 0x2c125e2c79d1787 0x29443094bc78976 0xb125e5c58f1793 0x243c2f447ef8fde) (w 0x6ac294890f858a 0x28425e6c59f0b36 0x2f460078bcf8016 0xc04294810f0a49)))) (q (q (q (w 0x20342b8873097a7 0x14f459047319016 0x15bc0d589c297ab 0x270e29e859b0b42) (w 0x10925ebc5711019 0x21d25ecc94f0d6a 0x2c43ce48758ae2 0x2f762388ad297b7)) (q (w 0xb425efc4671769 0x2f8e0d58be1851e 0x120a5f2c3eb157d 0xf9437d8be78e36) (w 0xf0c3fe834d0996 0x2d605a84848df7 0x2fa624289e90849 0xd3430889810715))) (q (q (w 0x1cfc30a49818ae2 0x2fb61f2848497d7 0xb3a59ecb3d1001 0x1b0c3834bef8472) (w 0x15c41a686448e0f 0x120c36186e697e3 0x2fce1a683090a22 0x201c135827117a1)) (q (w 0x2fde30187f497eb 0x2dd45fcc5711016 0x20342e088090a56 0x13ec5d9898097f7) (w 0x170440387fb1016 0x2606406880f1022 0x2fb6397899117d9 0x180c40585710c22))))) (q (q (q (q (w 0x203440885c10fea 0x26065fb898097fb 0x2ff43ff8ba10ffa 0x204424d839917f6) (w 0x18425fec749101e 0x2ff42744bff97f2 0x1fcc12585e497fb 0x22404a852b0eee)) (q (w 0x2ff457a8b3d1012 0x20345ff8735121a 0x200420784130936 0x203c40885c10966) (w 0x1fec40382ff0e92 0x15bc39a861097fb 0x1bec2d58a930e1a 0x1fd4301880b09da))) (q (q (w 0x20442e0880707ca 0x30064048749101e 0x2d442c181010a9d 0x158c1c94c039526) (w 0xf0c5498c03180b 0x30043ff83251807 0x200420784130936 0x1fec40382ff0966)) (q (w 0x1a441594c0197fa 0xc0c11282950ae6 0x16bc2f286150c22 0x1c34486872f0716) (w 0x1b0435f89910d4e 0xd3459385290906 0xe641e187fd16ee 0xf943fc88050ff6)))) (q (q (q (w 0x203c24d85c10ffe 0x155430842b38e92 0x15564e684830b56 0x1c7438f89910e12) (w 0x13a2604c5c1180f 0x180c40584fb0566 0x1e7420983fd0fea 0x204425988010972)) (q (w 0x1fec40382ff0e92 0xe2a159cc0117fa 0xd3424d83990e56 0x1fd4301880b09d2) (w 0x2e8421887fd0602 0x103c2098c010566 0x201c17f84b31002 0x300c57e42b38ff6))) (q (q (w 0x104c5fe82b3167a 0x201c17f84b3081e 0xe645b142b38ff6 0xb1a395c5710936) (w 0x13a25b1c73b0d1e 0x1fd4301880b0e56 0xe52395c3e5101a 0xd7c0048bfd819a)) (q (w 0x2fcc3fe83931803 0x180c40584ed0df6 0x1cac5bd88090fea 0x200424d87ff07ca) (w 0x14a43a4880f0966 0x104c20c82b30be2 0x1bee3fd880705fe 0x2ebc2c586a30715))))))) (q (q (q (q (q (q (w 0x180c4058571069a 0x18fc5d087fd0fea 0x17c42948807101a 0x2e3a395c4310602) (w 0x1bec3958b7b12fa 0xacc2598801081e 0x201c17f84130832 0x25f431f46fb8ff6)) (q (w 0xacc37d8b3d15fa 0x104c259840f0832 0xace3fd880705fe 0x202237dc0911421) (w 0xacc272472b927a 0x2cf65bb880895fb 0x26c62e085711361 0x2f62601c9bb0849))) (q (q (w 0x1ffc2198bd987ca 0x30361258afe9817 0x2afa390c7210bcd 0x16fc2d54abf8606) (w 0x7bc34886f8981f 0x1ba429b41818302 0x1bcc35946558caa 0xc2427684230ab2)) (q (w 0x2032374c3e5069a 0x2d2450846f99362 0xc04184872a9363 0x234508472b900e) (w 0x2d4e0a68b52811b 0xa8c5e74c118aa2 0xb3c0ed818d179f 0x1caa609c80705a6)))) (q (q (q (w 0x1c2421185ab09d6 0x8e42f3871d1376 0x1ff440883d91826 0x75c0ee8bce8e57) (w 0x2f3e40382d3059e 0x1cac5e7823915fd 0xacc27383e5015a 0x201c17f84550ffe)) (q (w 0x170457e84330ff6 0x1cae4088749101e 0xb3c57fc28f0c29 0x179c4c882390e5e) (w 0x202c1a68c090906 0x1e7425487f50c06 0x10cc40885c10e56 0x2bf422a87ff07ca))) (q (q (w 0x203c3fd880705fe 0x1092395c7fd0e92 0x30263ff8bcf87ca 0x1fdc12b85c10bcd) (w 0x30244dd871d0e56 0x11a43bb84331022 0x201c17f8afd08aa 0x1cae3a4880f0ff6)) (q (w 0x30262bc8577125d 0x94412c85331756 0x1c7439785e70bc6 0x1efc3fc88050dfa) (w 0x300c27383c3101a 0x10cc40883fd0b82 0x1ffc1f284690eee 0x201c17f8afd08aa))))) (q (q (q (q (w 0x1cac3a4880f0ff6 0x6ac2c8472b8566 0x2eae11c85df05a6 0xb4c167818d03c9) (w 0x1c745d585e89807 0x2eae38e85e30dfa 0x248a609c28f059d 0x1be637c893d063e)) (q (w 0x1cae3958b651001 0xf0c40584fb0df1 0xe6457a8ae90c02 0x1394273843308aa) (w 0x201c17f8749101e 0x1cac40882b30ff6 0x1be614f82d08567 0x1664169472b83ae))) (q (q (w 0xacc2338afc9247 0x2ba63fd880705fe 0x17d257ec53d16ed 0x305e11c8c158b7e) (w 0x164260ccb150c2a 0x306e16289439286 0x2be260ec46709c9 0x263e30e8295131e)) (q (w 0x17da4a1c9430585 0x2b4c5744af984c6 0x2ca65948482983f 0x33a610c261059d) (w 0x2c844064c238102 0x1cbc2f18bff0a52 0x201c35f8991121a 0x202c1a684870936)))) (q (q (q (w 0x2ba424d837917ee 0x307c21988010ffa 0x20443a4880f0b82 0x12a44c08bfa983f) (w 0x2f14408880f0ffa 0x307c27383990792 0x26064008ae90e92 0x2fee18083db0861)) (q (w 0x1ffa5e8c80717a1 0x641884c1f97b2 0x30961d1873c8623 0x2dba613c13f0a6d) (w 0x30ae5108c29889e 0x1a6c1884c2d9022 0x2f62617c2eb0716 0xb02618c7ff1442))) (q (q (w 0x27343084c3381c2 0x164409d85e4986b 0x14ac2774c378a6a 0x80410285ad0bca) (w 0x1a4436d8c3701f2 0x184430a85790aee 0x273450f844b088a 0x1d14612870d121a)) (q (w 0xe8c2e08743166e 0x30ee2b886109873 0x273425085c11872 0x1fe43df8811166e) (w 0xfe42184c39900a 0x7ba61fc319187b 0x14fc29041ef8dee 0x14a453e46f78632)))))) (q (q (q (q (q (w 0x17042f186111883 0x2cdc4e68743121a 0x253c4c184d70732 0x30e44068811185a) (w 0x310e047812c9873 0x7841684c458046 0x30e62508c38988f 0xe2a624c3190a41)) (q (w 0x7842d043118622 0x3136593880a9897 0x203a627cb710fed 0x12846268c390bf6) (w 0xd941b1838a9873 0x178c61385e6989b 0x16ac03983ec984f 0x78416940738b5a))) (q (q (w 0x31462578bda87db 0x315661c8c539002 0xd8e1b583630ab1 0xb52174c2e9184d) (w 0xb5614787f703c2 0x109a62bc63d0dd9 0xaec16a4c598602 0x273449286150472)) (q (w 0x17f440742d5966e 0x1d4458482d50b82 0x253c4c184d7074a 0x31544088c25101a) (w 0x136216acc391002 0x30e630a897b92f6 0xb564088c2b05a9 0x30ea615c0350c69)))) (q (q (q (w 0xcdc2914c558b82 0x2da426c4c5b8a4e 0x176e10e85da98bb 0xb12625c5291895) (w 0x2c742724c5f8d0e 0x318e56484e698c3 0x108a543ca8705a1 0x18144c04c658612)) (q (w 0x1fd416a8803070a 0xf943e68ade98cf 0x200c63386051002 0x1af43fa87ff05aa) (w 0x2c1a3e6c80f166e 0x1d243e64b8b9716 0x15c41478a868f9b 0x287c406880b0e62))) (q (q (w 0x20c0554a878e8a 0x15dc2c54083859e 0x318a634c39d18cf 0x117c5c54a9b9536) (w 0x1f342728b8b8866 0x203c3fb82d51006 0x28245f54c6b9022 0x200c635849b096e)) (q (w 0x203c2e087f705aa 0xccc61e4c6d9022 0x116c4c44c6f85ea 0x30fa639c98118e3) (w 0x31bc2744c3f85ea 0x282425d82b318eb 0x2cdc5c589cd0c2a 0x17046368c6b0936))))) (q (q (q (q (w 0x200c3e68811101e 0xace3a487f705aa 0x2e2e179853f16a1 0x1f3440387fb1535) (w 0x31ca635c2d51006 0xe145748c6b096a 0x31c416a88030f9a 0x31ae16a88030f9a)) (q (w 0x184c2b886011015 0x2c1c11c82cf051e 0x20342e084e50866 0xb544018b37139a) (w 0x31ac40788110566 0xb5440183851302 0x31b425a898098db 0xb54401838515d2))) (q (q (w 0xb5456f88029303 0x13bc2d54c6d9302 0x18f429583ff0dba 0x30dc2c88b071812) (w 0xb3c1cc81ab0472 0x1c342e084e905a2 0x1d1450f8743121a 0x12dc3ce82970af2)) (q (w 0xacc3df87f9100a 0x1f344c0845b0652 0x315430882d51006 0x31b424d8615051e) (w 0x31ac4068b37139a 0x31d440788110b82 0x200c3e6898108b6 0x2c2a159c74905aa)))) (q (q (q (w 0x7dc11b42d587ca 0x1ddc13983ec8f9b 0x36406a87f70ea2 0x31ae5ed898181b6) (w 0x185411c85bf0be5 0x1b2c34789cd0582 0x270c1cc84db0daa 0x180440049c38a7a)) (q (w 0x1a8e351858e98db 0x3062638c2630599 0x1a3c59b89cd1412 0x1b2504c79d0c3e) (w 0xb445fa8c198326 0x28243fb81e105a6 0x314c58484330162 0x20041cc83a50ea2))) (q (q (w 0x136c1d1880d0566 0x20044a7898318a2 0x31ac4064a099006 0x1fda635c2b30746) (w 0x1e7406d8981150e 0xacc6358c510162 0x31b440188011412 0x1484013812c9303)) (q (w 0x10cc2fa4a098a46 0x9cc3fb4a878472 0x31ae2a382fe98a3 0x31ce230845705fd) (w 0x31220b6c03f02d9 0x10d426b4c498a86 0xcd45bb4c758956 0x11ac17f4c778a42))))))))) (q (q (q (q (q (q (q (q (w 0x9cc1694c7988e6 0x31f620c8aa498f7 0x23ea63fc53d16f6 0x2a9247dc41306f2) (w 0x166a640c2f50a8e 0x13dc2fa4c838afa 0x321e13985f6990b 0x2a92615cc2b12e9)) (q (w 0x2602644c2f5067a 0x32242744c8b89ca 0x322c25a8ae9100e 0x322e15989811002) (w 0x56e31d865b02b5 0x32363a1870d0b55 0x20242c585290a41 0x203418083090ae2))) (q (q (w 0x139c1cc8ac9084e 0x119c3fd88070866 0x253c35a891f0dfa 0xacc22e87ff1016) (w 0x2a8430084fb096a 0x322c40087fb100e 0x14524c0c9810566 0x9742fa4c8b8a52)) (q (w 0x324610e84f6991f 0x26c216ac2d5101d 0x324e24289b187b6 0x325617a82f915d1) (w 0x325e2a6810309ed 0xd344a786c31495 0x2fdc40189811016 0x326e24d87409933)))) (q (q (q (w 0x326c3f185a70c21 0x2e7437e872f0b16 0x26041a6880f123e 0x202c40685711932) (w 0x2a94294853d17ee 0x326464a82b3100e 0xc2461e87fe9937 0x14a45654c9d8602)) (q (w 0x1d0c3718c9d0a22 0x11fc64d880909da 0x26045fb880b101e 0x2fde64c8c950566) (w 0x31925f2c3e117c9 0x11746054c6587ca 0x203c5fb82b31932 0x2b2464142b39302))) (q (q (w 0x2fde3a38c649303 0x2822605c5d3191d 0xcec5c54b6d96da 0x323e07084dc9907) (w 0x323a64cc49b0c2d 0x98c3bb87f7087e 0x10341fa4c8f84ce 0x18441cc8a7c9937)) (q (w 0x1284364872f09ae 0x32761a68a4a94fb 0x327e06d80b70f39 0xb32159c7490565) (w 0x13d46244ca1853e 0x11061a384409947 0x255635f86b112a9 0x264421184410905))))) (q (q (q (q (w 0xd641c944419376 0x2f6e06a8bda86b3 0x2c362358b0d05fd 0x2d3a652c57d05fd) (w 0xc6c2904b4f8566 0x2cae59587c0994f 0x10cc23287770dae 0x2c32232c433183e)) (q (w 0x1fec5ed877708e6 0x2c2415987fd100e 0x247c36484d70732 0x10cc40784651002) (w 0x2da426b44659006 0x2024276851088e7 0xe3c4d08b0d8602 0x2e84586843096d3))) (q (q (w 0x2da41a38b0f07b6 0xd744d88b0e961b 0xacc3fe8b4f068e 0x1ff45868c1f9016) (w 0x1d0c37185290566 0x175c2fa4b0d901e 0x20342b88c1e9953 0x1cbc308856f0b36)) (q (w 0x2c342f885bf123e 0x307e1a38396961b 0x2dba627cc87189d 0x1b2426d8b6f9656) (w 0x11945868399123e 0x31142934b0d9006 0x311618d8ca70a8a 0x120a627c529189d)))) (q (q (q (w 0x307e21883db183e 0xe342b6803f1421 0x1b244c88c1f063a 0xe6415987fd09b6) (w 0x1b2c2b78c34863b 0xc761cc84db063a 0x30d62a4853d025d 0x14a429e87051019)) (q (w 0x17dc6478b6c9957 0x36c5e24c8f9956 0x16fc2fa82730fee 0x31442fa4cab8b56) (w 0x2c3416a87fe995b 0xacc53687fc85ab 0xd4c5a08b68961b 0x14a436486e317b6))) (q (q (w 0x247c3a1877705fe 0x13ec6228c49194e 0xc6c1f78b0d1016 0x201c3fd87ff1742) (w 0x2c3615987fd101e 0x31b25a0c43f0849 0x99c5b64c4585aa 0x6fc6284b6d8bee)) (q (w 0x16fc2e4863d0bea 0x1634308869902fa 0x203439885710752 0x1ddc5b685290a7a) (w 0x201421d8435087e 0x323c39787bf0ff2 0x202c48f86c90dfa 0xaf42df8cac9893)))))) (q (q (q (q (q (w 0x1cc42b8858d0c22 0x2db4294853d101a 0x31245848bdb0eee 0x202c48f872f0dfa) (w 0x1fec5868c4509f6 0x2004232880f1006 0x2d445eb473185aa 0x2a942df82f90c22)) (q (w 0x2c3640588070be2 0x28c45b4835b1421 0x28c42948b0c9463 0x1a518c80f1016) (w 0x16c43f9803503da 0xf6c04787c10d3e 0xcac00d8431061e 0x1fe428885130602))) (q (q (w 0x1ddc62787ff0f7e 0x1ffc26d84d717b6 0x1c1cc8a30800f 0x1b2439786e30e1a) (w 0x202c276891f0e86 0xacc3fe87ff0c02 0x1442003c80f1002 0x1ff4586852912a6)) (q (w 0x247c39784ed0566 0x203c40587430dc6 0xed406c84da8657 0x2024300832a8d3f) (w 0x327c3fa432b9002 0x14442948c870fee 0x2f6c3bb8cab0842 0xcac1cc84db09ae)))) (q (q (q (w 0x1d0c36486e30e1a 0x180440584ed123e 0x20043988809000e 0x1194407880305aa) (w 0xb56580858e800f 0xcae15989ef0ff9 0x1c40189ef1861 0x119640782b30ffa)) (q (w 0x1cc61cc84330e79 0xe5c1a385c11651 0x30fc1ed893d09d6 0x20444038ba10636) (w 0x11ca39ec801101e 0x1cf43ff8a2107ca 0x1ff423283990e62 0x200400388030566))) (q (q (w 0x28f422c4465901e 0xe643ff8b2b0eee 0x10cc26b8bd91612 0xacc3fe88070ff6) (w 0x1166407894f1306 0xd1c1ae89b10905 0x1b0c15987fd169e 0x2bfc1684473929e)) (q (w 0x6ac5b887f70b82 0x11cc1cc859109b6 0x2cdc4e6894f1306 0x30c44078745143e) (w 0x1194404852b08b2 0x1c4088803101a 0xcaa22cc801101e 0x307a195c4331736))))) (q (q (q (q (w 0xacc3fe894f0d86 0xacc3fe831b0656 0x2e7c53e432b9002 0x17043a1891f121a) (w 0x11964088433101e 0x11ce17a83131879 0x1ff44038c051525 0x2dbc18e47318566)) (q (w 0x204440785c10e62 0x1194239846509f2 0x200415987fd0656 0x200c40084591862) (w 0xc76300880f000e 0x236227808d0eed 0x2343bb80091885 0x17042f1408d889e))) (q (q (w 0xe6426b86cd121a 0x14a40a3808d13de 0x200c18d8ca70a4e 0x13ec40780071022) (w 0xacc3fe87fb063a 0xd1c4aa8482811b 0xacc3fe839307ca 0x24ec241432b9002)) (q (w 0x1b244dd89910846 0xf94195839909ae 0x2d9415987fd1002 0x234510880f0ffe) (w 0x1362046c0071006 0x1a6c187432b9236 0x170c28982eb0036 0x2e4c29583af0752)))) (q (q (q (w 0x1fe4402880d0dca 0x1d0c37188090566 0x15bc592855888b3 0x201c1ca83131526) (w 0xacc3fe84d708b2 0x1bc448f86c909da 0x107c4088809166e 0xc4e40788111852)) (q (w 0xc4c1cc8c2909ad 0xc4e408891f0d92 0x1ffc5108c591729 0x1b2415987fd0626) (w 0x202c4a786b5123e 0x1166175869a8627 0x200c18e808d0625 0x6fc31e4007800e))) (q (q (w 0x44c289408d8372 0xf9422043138a62 0x110613182ce863b 0x119634887170b9d) (w 0x1a2e1c273059d 0xdd454b40078e92 0x82c20284648dcb 0x166a202c6170c22)) (q (w 0x14f44d0871786ee 0xddc1c947318772 0x1f061aa838e8e7b 0x2d4248dc3b914c1) (w 0x24ee17f83bf0a8e 0xe5a4aac1490b41 0xddc39649b18082 0x1c5e38b8b508e5b))))))) (q (q (q (q (q (q (w 0x2c5a396c72d1525 0xcdc5a84a218a82 0xbcc2fd8337872a 0xdd45514a31877e) (w 0x1b244dd8bce94c3 0x10f426e4a7d89b2 0x2bfe29e8ca6952f 0x314a586c31f072d)) (q (w 0x200c0038b178942 0xe4c1a38b9c800f 0x2ca618f8394964b 0x2cae29083411279) (w 0x1c425a7c71d0bc5 0x9d42fb4b698d6a 0xdec17f42758a8a 0x151413285f296db))) (q (q (w 0x2dc654882fe96df 0xed425f8b010b21 0x2e761af8b0c972b 0x17a25cfc3e50845) (w 0x2145084935926a 0x2e4e2e08b9297af 0x1c64a867709cd 0x1fec40382b30ffa)) (q (w 0x17041f28c0c97b3 0x325433b864097b7 0x1fec40382b30ffa 0x1c5ec84bb15d2) (w 0x120c4f484288c83 0xc043a38b9e93d3 0x2a4c5c94747872a 0x19dc22e831b1022)))) (q (q (q (w 0xacc3fe8007192a 0x2e4e21987fb100e 0x2cea5decbbd0981 0x17041ca8b930ade) (w 0x19dc22e845b1022 0xacc3fe8007192a 0x200425487fb100e 0x1ffa5c9c6410f3a)) (q (w 0x19dc2198b930e8e 0xacc3fe8007192a 0x1d1e40087fb100e 0x19dc3a38bbd09c5) (w 0x1ff43fd8807192a 0x190632080070566 0xcd4248c491071d 0x325433b84b515d2))) (q (q (w 0x201c15987fd000e 0x19dc27386410ff6 0xacc3fe8007192a 0x27c23a3c7fb100e) (w 0xacc3fe8c950cee 0x12d457487fb100e 0x13b45924b93800e 0x19dc40486011016)) (q (w 0x1ff43fd8807192a 0x2c9632080070566 0x2ba459283150921 0x19dc3a384e3096a) (w 0x1ff43fd8807192a 0x2c9600386410566 0x201c3fd83591275 0x325433b83589277))))) (q (q (q (q (w 0x178a5dec7fb100e 0x243428885ab0842 0x13b43a186e30e1a 0x2e2c59088090a52) (w 0x20442e08bbd1016 0x2c945c987ff1276 0x1d1c27184b515d2 0x1c64a86770c82)) (q (w 0x1fec40382b30ffa 0xace3a4880e800f 0x19d434c4007800e 0xd1c1c8442181da) (w 0x19d620c82fe8c83 0x1f3a3a3c6251005 0xf9463286af0d7a 0x2024219845d0ffe))) (q (q (w 0x204429e8749101e 0x1c311880d0c42 0x1d1c3fe880109d2 0x1ba459e47cf800e) (w 0x1ffc407880b09f6 0x117423385d31302 0x17cc219846d1542 0x7745fa8bd10bee)) (q (w 0x166c2d0856f03ae 0x200440387fb0f9e 0x188c40687470ffa 0x189c3fb86211022) (w 0xa7c3fa46e9800e 0xb4416987cf97ea 0x204431387f70b32 0x188c40686e90c42)))) (q (q (q (w 0x119c33c493b800e 0x24ec00386211022 0x188c40686e91592 0x1c3a388070ff6) (w 0xd345f386d88cf3 0x1d1e33f822e8dd3 0x24ee17f837f0b35 0x2a82592c625000d)) (q (w 0x204440387fb13fa 0x188c40683c30c42 0x2c944018679000e 0x188c40683c309d2) (w 0x2c9440180070cf2 0x27f629e85208cf3 0x2a8423384b518c5 0x188c310880d1022))) (q (q (w 0x2c9440188070ff6 0x2a82592c679000e 0x13a44014b3d876e 0x2e4e59280070c4a) (w 0x203456484b309c9 0x1fec31286231006 0x2c9433c8007100e 0x9c42fb40079726)) (q (w 0xb3c20c8c908cf3 0x15b430347fb8bea 0x2f4414e87f4900f 0xb3c0a6818d164b) (w 0xb325c9c5ef05a6 0x1b4426c4bbd8356 0xd0460846d1895e 0x105427b4b939726)))))) (q (q (q (q (q (w 0x12fa5f3c5f317b3 0x17ca16ac3b505aa 0x7ec11b44bf843a 0x30462578c38980b) (w 0x307e25780d91871 0x1fd25e5c61b1795 0x307c3ce8c298542 0x6345e881db0ea2)) (q (w 0x12fc2f985bf05a6 0x1c30d82cf051e 0x2e4e5c984331006 0x1d4406f8bf905a9) (w 0x1ddc16881ab03aa 0x1fd45fa8273053e 0x2034003861b1726 0x2c925c9c4331006))) (q (q (w 0x307c592c75103b6 0x203c2e08c290f3a 0x63414780070c36 0x2fe616984330bf6) (w 0xe5418f8a351421 0xe641d188090ffa 0x287c2c6858f0a56 0x1e7425786170e6e)) (q (w 0x2fe440585711852 0x1c30d82d30356 0x204440182cf051e 0xf8c11280ec8ffb) (w 0x19bc27785ab0b5a 0x302431e863b0dba 0x19be3fe880c87c7 0x2f0c3ce84af17fd)))) (q (q (q (w 0x1c7c4e680070c36 0x10cc30d85c10bce 0x1ff615980070472 0x1c8630d85c10e41) (w 0x2e4c40887fd0cdd 0x1542337c803101a 0x30223fec341029a 0xf8a404c5cd0b96)) (q (w 0xa6414b85350a66 0x18442f385e3123a 0x186c2e0861518aa 0x1b2c4e686c90e12) (w 0x1dda1f1c6cd121a 0x302412c82491782 0x16442c685e9075e 0x186c3df87f9100a))) (q (q (w 0x186c29a85e90276 0x14d412c85e89727 0x14cc2c84bc18c36 0x20225e1c61b075e) (w 0x17342e58bc31726 0x185c2df85f51022 0x287c4e6890d0c2a 0x201436786cb0d9a)) (q (w 0x6ac30d87bf0ff2 0x1c167828f05a6 0x135c1da8b248f7f 0xb4c0c6861b0f7e) (w 0x2f423dfc007059e 0x6342fa821d0932 0x1efc61682cf05a6 0x19bc401880d162e))))) (q (q (q (q (w 0x15c4301880a8f7f 0x1ddc3a880df05aa 0x1fd45fa827303aa 0x20160d580070c36) (w 0x24342f385c10565 0xace003861b0d9a 0x9a43bb80d51789 0xed43a881d517a2)) (q (w 0x204415984d909ae 0x186c1688149100a 0x2f42402c239000e 0x1d443bb826f1832) (w 0x135c06c80d50732 0x1f3c40882b309b2 0xb2410a8c290f3a 0x8e4003861b100a))) (q (q (w 0x2002159c80d162e 0x26445b280b91926 0x37c3ff84db0d92 0x1ddc3a8843f076a) (w 0x1fd45fa827303aa 0xb4458b80070c36 0x20341598c2d0f9e 0xace33788030f7e)) (q (w 0x572337c02301e1 0x81a3a8c63b0cb6 0x4ec0bf8369080e 0x20ba0bfc0c7018a) (w 0x2243bc420784ae 0x101e02d87f286d3 0xda23dfc03f01e5 0x133c41789c9089e)))) (q (q (q (w 0x1f3e0e781a686d3 0x20161cb83bb06bd 0x3022405c1550349 0xb0258bc5330a6a) (w 0xbfa592c24f0522 0x27025b2c4bb0972 0x16aa5c9c825001e 0x128c5914bc58b82)) (q (w 0x2e4e0058b9297eb 0x6a25fcc1d30349 0x27aa5ffca770262 0x6a24f5cb9f07ca) (w 0x104c54c4c29804e 0x69c50c81a89533 0x119c4c08aa0985b 0x30e60e981a69863))) (q (q (w 0x28ea61ec11f0a45 0xdcc1af4a3b9376 0x13644c984829887 0x11dc17a847a988b) (w 0x11ee4128b9288ef 0xb4a5c9c3c509cd 0x313e0ed8c4984de 0xa8c628c269059d)) (q (w 0x2ee60ea8bb898a7 0x8262cc2a3059d 0x31b6034806d0296 0x243e0da852b121d) (w 0x2472643c1470261 0x47c0d14c8f921a 0xa7c14e847a9927 0x32ae3e28812993f)))))))) (q (q (q (q (q (q (q (w 0x32be3bc8cad810a 0x32c6134826f08f5 0x2a2a659c70d181d 0x17c24f0c3b513c2) (w 0x325c31f4c7d98fa 0x1b842d54aa5954a 0x14a408789208dc3 0x69264bc5210a4e)) (q (w 0x71c50b4cb58316 0x90c5394cb78202 0x29ce0f4861d0c32 0xb124dbc243136d) (w 0x24c3ed49b99372 0x20f405e80b912b6 0x4c408081709973 0x2ffc01f8c2d17fe))) (q (q (w 0xe5c62183949977 0x6a401f8c2c9887 0x6ee0dd80f8997b 0x26de30e8619136d) (w 0x32fe07980f10351 0x1f62660c2431371 0x51c0964cc38126 0x1d82096c5210a4e)) (q (w 0x6d40d988bb078e 0x24c4ec883a998b 0x130c65c495b92b6 0x37448a495b92b6) (w 0x231c1e38762922b 0x26da65cc1b50366 0xc6c29349b78366 0x256c05e89d6998f)))) (q (q (q (w 0x332605e899693af 0x275c0498ccb8176 0xc6c096495b92b6 0x2a5458084de93af) (w 0x33360db875489bf 0xc3a667ca1b11bd 0x16ba187c2d708b2 0x190c0cf4459949a)) (q (w 0x141c65388ce8b5f 0x6d45d34cd18a0a 0x334e02d8762974f 0x25fa66ac5c10bc9) (w 0xe642c74cd78122 0x336e004809899b3 0x337611b809112c1 0x149a520ca410c25))) (q (q (w 0xc5c53c4cdf89f6 0xcde1df833694f3 0x296a670c53d0a45 0x4bc08181010282) (w 0x330252dc2370122 0x374671c61d0c32 0x13a425c867699cb 0x2143ec4ce789ca)) (q (w 0x1eb40578af099d3 0x33a457b8ce301a6 0x54c0104ce38992 0x33a42d0806f072a) (w 0x6d4662876115f6 0x118c67181ab0366 0x945554cc58992 0x8ba671c463072a))))) (q (q (q (q (w 0x14ac1258bab1366 0x2cf458e88bf15ee 0x26b430e86190866 0xedc1cc84c910de) (w 0x118c4ad83c315f6 0x180c1258ab499d7 0x22fc1558af70886 0x13942fb84b90106)) (q (w 0xb4c167818d19d6 0x132443786770732 0x256c1e18afb135a 0xc7c5554ab588c6) (w 0x2ad4579852519db 0x40c0a0814d0296 0x338c1e183c51806 0x256c662885505a6))) (q (q (w 0x2ad60cb84c908c6 0xd7a662cced08c5 0x118c1cb85678ace 0x256c1db8cc50a4e) (w 0x43c08b8af308c6 0x1b942734cc5956a 0xe4c1ca831509d2 0x118c4d68cc512b6)) (q (w 0x45c57984c910de 0x8c3ec4315956a 0x21bc18a881f19ba 0x24455543158992) (w 0x2ad62e088bc9557 0x337a662c60315e1 0x1f64578831f0bfe 0x43c08b8af3198a)))) (q (q (q (w 0x6cc6748af719ca 0x26ac264886f08c6 0xe42662c1331556 0x2a841ba838118da) (w 0x13a4273827918db 0x33143b083c519d2 0x21bc23189ad12b6 0xc5655583150992)) (q (w 0x30408b8ceb1501 0xd7c293860315e6 0x8c01283970ace 0x338c1db86770fb2) (w 0x13244378463135a 0x256c18a8aab1356 0x159e50e8ca4862b 0x256c2728b3d09cd))) (q (q (w 0x2aae1ba835e90df 0x2bc2579c5710c25 0x132418a800913b2 0x329619a80cc862b) (w 0x33a4662c0b915e1 0x27ec0664cdf8992 0x244d8803f19b6 0x310c0b48af099c7)) (q (w 0x1f6401180250352 0xc5457a8cdf19c6 0x118c4ad83bd0992 0x28d401287d8862b) (w 0x118c2648315072a 0x1140238a46862b 0x11e03b80c4808b 0x1daa523c5470b35)))))) (q (q (q (q (q (w 0xe9c2c84af180b6 0x24644ed881499bf 0x276e25784d89233 0x121a671c6230b15) (w 0x187430d84a316c2 0x3c005869696c3 0x70c0054ce591b6 0x70c3a74ce98392)) (q (w 0x61c0b84ceb8392 0x3c005899699db 0xac43fa4cef9082 0x692679c57b19e3) (w 0x3c40d14cf5830e 0x2c67cc0f319ef 0x69267dc10d001e 0x43467c4cfd82ce))) (q (q (w 0x1c4267cc08519fa 0x10f459147119306 0x2c8e1f28b2299fb 0x9bc13486f919f1) (w 0xa7c1588bd08df3 0x98437c82d1193e 0xb4237cc26f04d2 0xb42679c6f919e6)) (q (w 0x33cc6778cf999ea 0x1be613782690df2 0x43404280b9197d 0x1f2413782690386) (w 0x2e45eb4cf38df2 0xac404287c497af 0x1be43e48cf317ae 0x103c1fc46f984c2)))) (q (q (q (w 0x4940d4448f891e 0x12a45b18a8a8f93 0x17925b1c29501ae 0x26525ebc61b1482) (w 0x33ce42c800b001e 0x168467fc37b147d 0x2144964d018b3a 0xe945b04d038df2)) (q (w 0xcac2f34b61869a 0x341e62d83229a0b 0x342642d830910a5 0x33f630d83e519f9) (w 0x69a685c2850341 0x343e0a48d0d8286 0x34460a481430341 0x32b668182ad1959))) (q (q (w 0x340e1d283b51131 0x1d543d08b611075 0x2e405d8845106e 0x265c5b089d89a27) (w 0x4c36387d10d42 0x2e43ed4b619a26 0x32b268ac83d1a27 0x6dc16a4d17810e)) (q (w 0x1e8268cc61d0c36 0x1dc268dc77b01aa 0x1e1a68ec7bd089e 0x20c268fc8bf089e) (w 0xa94677495d92ba 0x348e4ac88309a43 0x584692c093132d 0x9c467781c30342))))) (q (q (q (q (w 0x349e04a8d2304d6 0x34a641e84a30f41 0x33bc4cb81c30cd9 0x9ac1388d270046) (w 0x204a693c0951a46 0x2546938d2b99e2 0x34b617a84c09a4f 0x69c0a18ab704f5)) (q (w 0x204c6788d23156f 0x34be68b8d27012a 0x2f0c4ea8bc11011 0x1b3c3668a1f121a) (w 0x744423895705aa 0x187430d8d2f0356 0x1f1c41f88331a46 0x113c04a881319e2))) (q (q (w 0x345c3bd8d271096 0x21141a5848692af 0x18742fe85fb1076 0xd8454f84e50936) (w 0x30ba5e1c841106a 0x20dc2958533069a 0xe641e483b7108e 0x30be41f88330c3a)) (q (w 0x14cc54a86910375 0x2a6a0ddc61b1782 0x2a2a516c1d1145a 0x2a7c0bc84e50936) (w 0x27342788c2f0ab6 0x1b6c07c89e7144e 0x6ec34886fd0dfe 0x20cc41a841f0c36)))) (q (q (q (w 0x2f043e3883f1082 0x6ee1cc85330a56 0x279e31e86dd09e1 0xdc437980491632) (w 0x2f0c253834b0d82 0x1f1c41f83990376 0x17ec42285fd1076 0x1262958bc11092)) (q (w 0xe9c1a686a30621 0xb4441b869b0356 0xd8451c839305d6 0x139c54f84bb06ea) (w 0x14cc404804909d2 0x28b44238bc10a56 0x17f42fd883b108a 0x17342e085cb1092))) (q (q (w 0x20d413e841f0c3a 0x1f1c41f88411066 0x204c6788d170ef6 0x14a42f380951a46) (w 0x349c42582390bd2 0xd341c540498c36 0xbfc3008c3e8377 0x2c5c42185fb07fa)) (q (w 0x2a542c7852b108a 0x85416881ab0b22 0x20cc41a861b03fa 0xdc63e3883f1082) (w 0x1a6e13d81c91a19 0x2b4c274839906e2 0x33c4693884b1a2e 0xdc604a8d231026))))))) (q (q (q (q (q (q (w 0x33c468b8d270d35 0x1a6e04a8d231026 0xd4056807b0f41 0x2a7c1b08093132e) (w 0x20cc41a823906e2 0x1dec3e3883f1082 0x287c394864d1a2e 0x255c41e80490e4a)) (q (w 0x1240e888468093 0x33c434d821505a2 0x12604a8d231026 0xbd42078ba107b1) (w 0x2b40d484c10262 0x24c4cb803f0176 0x85416881d106e3 0x204c678869b0206))) (q (q (w 0x13a456984e500be 0x25469180490866 0x33a024c957107a 0x1a8e25d84e706fa) (w 0x2a7c272837109d1 0x85416881d10d46 0x1e8434d8103042e 0x12406f80d1107a)) (q (w 0x1dec42088351a46 0x2544098cf11a2e 0xfc0b8404980be 0x265a1b8cd11042f) (w 0x1d540e78093153a 0x348c4098cf10092 0xa141684049812a 0xab435681cf034a)))) (q (q (q (w 0x24c05c87c50026 0x28da142c0950092 0x2a34dc3a5095e 0x27724abc26b04e2) (w 0xa3402449dd8126 0xf6426084e6945b 0xbb417882ef1562 0x2ac43018b610fb6)) (q (w 0x1a840e880d1197e 0x2f40578775034a 0x17c68b80930172 0xa160248a2d050a) (w 0x124142809513b9 0x27762b88d18850b 0x28b640082b1103d 0x28de50882b11381))) (q (q (w 0x200e40182b11041 0x2f0625084af0f59 0x23aa5e1c5c11135 0x17043b64c2f8b82) (w 0x187430d8d049a1b 0x24c04a8a369a23 0x12602482850172 0xa162728ad30981)) (q (w 0x110c30e861b17b5 0x2f6e30e8be8946f 0x203641582b11019 0x2fa640e82b10ffd) (w 0x12a468cc3e517b5 0x1e7c417882d0886 0x28dc4074d278ef2 0x349c15887771022))))) (q (q (q (q (w 0x2f40578a2d0bfe 0x345c5f4891904d6 0x10cc5ed4a378092 0x2bc3ce82850952) (w 0xacc30d8c9508fe 0x5241f28bd10e56 0x18742ff82d1101e 0x28dc0248be91232)) (q (w 0x1e7405e8a2c8f3b 0x14a45cb84e88f3b 0x1b042f88803143e 0x2f6c2428433087e) (w 0x1afa401c61d0c36 0x121440184ed1966 0x12a429383e5104e 0x17fc27d8829105a))) (q (q (w 0x1e7c01280230c06 0x2f451680af0f8a 0x9ec23d872b101a 0x1de416881ab0292) (w 0x28dc3ce82b11032 0x345c5f489190c3a 0x13b4413479d8092 0x1bc1be80549007)) (q (w 0xa243ce480d80ce 0x187430d8c5c8f3b 0x28de14482ce945b 0xb423cec9190f3a) (w 0xa741674b979a16 0x235c00586f917b7 0x7440e481c30f26 0xd3c1a48b128df3)))) (q (q (q (w 0x317614681a8869f 0xe9c24387070b1d 0x1e443c1834d0ae2 0x1d2c0d481691886) (w 0x2e5c0d581cf0df2 0x1dc401280230952 0x21405e87870efa 0x1e74004861d0c36)) (q (w 0x2143bc46f9855a 0x4a40d446f98df2 0x2e5e37c87c48e0f 0x32fa659c1c90219) (w 0x7240e1829d021a 0x2e44ca82d3059e 0x32b66568d0b8f3a 0x32b4693c0b90ee9))) (q (q (w 0x2bc37c8b97055a 0x1f140118c5c8df3 0x10cc2744b978f3a 0x8c62e879c995b) (w 0x34be01189468f3b 0x2e5c156879d1329 0xe9c3774b978172 0x262377c61b069a)) (q (w 0x1be404d8d0b0092 0x1be63ce8b97056a 0x1e763a982ad0ead 0x288a685c2f31a59) (w 0x342c56f4a239782 0x34c613882d29a5b 0xb52699c49b16a9 0x69a69ac44f01be)))))) (q (q (q (q (q (w 0x1bc458c4d378252 0x17fc27d85229a73 0xf4417f4d3b8c06 0x8c0d34d3d8796) (w 0x15b42fd84f89a7f 0x17d41a08b849a83 0xbd45c34d438be6 0x2e1e6a184f7082a)) (q (w 0x4ec10283650fcd 0x184c308858b02fa 0xf5a3f3c6230b1a 0xe8c26d4d4585f2) (w 0x3526295858c9a8f 0x2b245c54d4b836a 0x16725c5c2f505da 0xe644934d4d8a7a))) (q (q (w 0x35461e982fe9a9f 0x354e27284190509 0x2512370c6e10a21 0x15424a2c6230ae2) (w 0x17bc0a88d558682 0x30362218c0c9aaf 0xae016802b125d 0xaa2016c3c50725)) (q (w 0x3282153c2a7020e 0x189c42b42a984c6 0x98c11b492f8c4a 0x18cc12187ee9ab3) (w 0x24cc3a24d5b81c2 0xf944f4493389da 0x212c221877a93d3 0x20bc22187789abb)))) (q (q (q (w 0x358619e85509abf 0x358e3ba84430fe1 0x333a6b2c0f119b9 0x1e226b3c8c1087a) (w 0x232a6b4c43d0886 0x35ae6b48797087e 0x1e126b6c095115d 0x2546b7c8a1089e)) (q (w 0xb4a6b6cd6b1ada 0x35ce0e48d7184be 0x2b4c272833d0ce9 0x16640d24d7589d2) (w 0xf626bbc33d0a9a 0x16726bcc2f505f2 0x3c26bdc1c7196a 0x35bc4574d7d8176))) (q (q (w 0x84c11b4d6b9ad6 0x360637e858a9aff 0x360e462843f0f21 0x36163ca843f1191) (w 0x6926c3c33f0061 0x5ac0d24d8982c6 0xbcc58e89889b17 0x17cc20a85669b1b)) (q (w 0x8da2b3c5f71a02 0x363e60282838506 0x5346c8c147034d 0xcde17983369b27) (w 0x3656179835f11fd 0x1b1a6cbc5491a01 0x9ac4698957001e 0x17dc6b54d9984e2))))) (q (q (q (q (w 0x2ac43e84d9b8866 0xab44294d9d81e2 0xd0c0344d9f903a 0x368637283928687) (w 0x368e0ee81d708f5 0x36960ea81db08f5 0x369e27384550ced 0x7926d4ca9f09d1)) (q (w 0x2a626d5cac91a7a 0x1334567881d08b6 0x256c4128819070a 0x36b604289c09533) (w 0xc5227dc2e509f5 0xb8c3374315883e 0x36c62158c9a9b5f 0x2e122c1c5090b05))) (q (q (w 0x25466b4b858a0e 0x32c61308cb099af 0x1b926b4cd691add 0xb8c53046e585c2) (w 0x35be0438dac94c3 0x291a54ac6231529 0x188453143bf877e 0x298e3118a8a948f)) (q (w 0x1b62545c4c9179d 0x131463a46d98996 0x31be19d8c6e979f 0x3202632c4cb18c9) (w 0x256c1594c7585ee 0x2c963108b248567 0x352a640c62f1a8d 0x18cc6194d478c52)))) (q (q (q (w 0x119628184649867 0x2e9a5fbc4cb17ed 0x3744db4ba7855a 0x352e2838d74936f) (w 0x365a6a1ca1b1a85 0x18a449b4d758202 0x2af60048abc926f 0x2dd2583c621160d)) (q (w 0x18bc6124b758c46 0x263e311898e984b 0x28ca61bc629186d 0x14046044a338c4e) (w 0xb5631782d49813 0x307a58bc4ff162d 0x14044044c1f8c4a 0x33061568cc09013))) (q (q (w 0x14ba4f0c62f13c1 0x188c26f452f89fe 0x2d8e3188b6289bf 0x34d234dc0d10d35) (w 0xab46ad4d358c56 0x243e157890e9ab7 0x2fca5a5c6331695 0x18a45d54bf3899a)) (q (w 0x2f363168bcc9757 0x1d3a58fc62d163d 0x18945e7474f821a 0x31a63118c68979f) (w 0x2e7a262c4c51681 0x11842394b418992 0x2e7e2638c8088e7 0x32da62ac62918a9)))))))))) (q (q (q (q (w 0x18c45d34c818212 0x30962638c24974f 0x27aa3f1c4cb0fc5 0x133437449eb8992) (w 0x2d8e0e08b628dd3 0x243a4f4c4c913d1 0x132418e490f8c62 0x270e31989c28993)) (q (w 0x124e020849306bd 0x291a65bc2951465 0x8c04c4d978952 0x12416981a71a2e) (w 0x6826d6c1d105a6 0x12fc1674ced99da 0x1ccc1914db384d6 0x144a191c91709ea))) (q (q (w 0x24060473389da 0x36d613e82cc922f 0x6a4021856b1431 0x9c28e8c869b6f) (w 0x187430d86d09b73 0x1d341d287a88da3 0x36f65508ba89b77 0x33ea51fc2f3147d)) (q (w 0x6926dfc1a70236 0xc2428a4dc182e2 0x37162508cfc9b87 0x2f425d8cbb1034d) (w 0x16726e3c25f04b6 0x285a6e4c5070a12 0x153a6e5c1270236 0x186c6084a3f947e)))) (q (q (w 0x98c1694c118c3a 0x373e0938d429b9b 0x36566218d950199 0x3746007810d01e1) (w 0x1e8a6e9c0911329 0x15a427d4dd581aa 0x148c62d85509baf 0x14ac51d842698b7)) (w 0x28ee30e861b0612 0x6ecc49b0e71 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,95663820357678),(5,1026919682631073927),(7,1026919682631073931),(9,79174099320848),(15,109962371203209),(16,109412682498185),(21,16617053857904990317674203731435069449),(22,123708951314577),(23,7822338328240803946633),(34,16616688715103144019930474951534026758),(35,85837127663781805736271891),(36,14429921343),(57,916177787583101432530488442964),(61,381132868086438622484051445136945460682762),(65,8154433764214355206280),(70,123616834470152191827386402),(89,10537189466),(90,1715923141249425490),(102,1035945575462789254),(115,9262120995),(118,1378131176279400466),(120,106663836205190),(121,106664104640646),(122,106115355820211),(123,15234842758),(124,14905419600110310195234),(125,106663970422918),(126,106664238858374),(127,106664775729286),(134,107214464712872),(140,10846928735012546469894),(150,8523413684433464967302),(151,1035923583082487942),(152,1035927981128999046),(153,12885680192),(162,15705358563),(173,247603725590029681966163705866),(174,1342130966025822218),(182,102266259734699),(183,1053937981860438154),(184,1053944578930204810),(185,1053944579064422538),(191,25942769225122153660684405521167855167062856171549),(192,2271899778577775247328590166507581),(216,13577348635934796931113),(221,100949253964441708053258310),(229,96218610188433),(247,14610325769466728251436),(248,1378164161628233746),(252,102266796671155),(253,133053390684339),(259,9150404751430072582169),(263,102266998014131),(267,128655344107691),(314,1121523315305160857),(316,1116998273120780440),(318,1116994424628682904),(321,851283146259751078),(322,1013429777423040668),(339,105565801365660),(340,9187347846252058771629),(345,1080987068824666158),(362,279807093454717274161278091281),(372,7627077366491404415415201427030093),(373,14499591248083033849922),(391,247614002861602096447494873094),(392,6775131975356348764950071230414920),(393,13208413748962376736809),(394,14630510679),(398,8377150211930636942867534420050007),(401,73450914556265487358607560),(402,69521204589670402503540930),(403,68917073707744516361486534),(405,113945981302062516437450784),(411,132506856317129),(412,1121528813870252208),(417,977395481838755980),(423,2028466291749516073564784185065478),(427,1914089222441615402),(428,129207314809039),(431,1053962173263995018),(433,1630361895557636173),(436,1116992769656299574),(440,8633913997743332098217),(479,1121528814205788361),(480,8412670175645416308881),(497,480498808998558266358223298099851800363037),(502,132504104665233),(505,1094495120471548102),(506,119861130461395),(507,133055269994707),(508,133055538430163),(509,133055538446547),(514,517250467801930458530140274575428035346498),(515,819750794995089425),(528,2028448957264014187372742386802706),(539,122408203798455938494070850),(544,136902151209143),(556,1878064824006098994),(561,119861130412127),(562,297140974714950986839901093940),(569,9187568539678377894089),(571,1117015867454570648),(573,819754099772031030),(576,119310971953353),(581,66801232180508277658476745),(583,16242155731),(584,995415928132460742),(585,128657693180107),(588,1121515066820534441),(606,123160135155868),(607,1121523863249158325),(610,1540284404713799705),(612,1022601344229814078840305811543),(623,279806791223253363306877288480),(631,194620672491619),(632,194621209362531),(633,222109000089699),(635,134706416484532),(636,16242229475),(637,16242262243),(663,2454431560583041301546289728946210),(667,13282160193960348811304),(668,13282196222757367775272),(669,13282196226605859799080),(677,1117024664621465768),(678,1080992019110232232),(679,1117020816129196200),(680,1117024664621220008),(682,567652471836961079992657672206893076668498),(683,129204361674891),(691,5050916750045616617199726799225004),(701,869298644347723830),(705,130307833176236),(706,131957301805228),(713,9187577559523492823249),(727,15975159617400802197542),(737,136902151209113),(743,13724918087124272185396),(748,136355079839911),(749,136355885252797),(783,237503102304318),(794,14351864145614343323654),(795,1035945575932575878),(796,14942159955973048975366),(797,14315123789751604543522),(798,15089887040847405711394),(799,75264635363109006095352008),(800,114363102445643),(801,3547439),(802,316945294522589212418289254460),(803,3514641),(805,3514649),(806,3547417),(807,3514653),(808,3547421),(809,3350817),(810,2271889873848535090615370251567138),(811,14647165183078376472610),(812,3187043),(813,3186987),(814,38689205310397983312445510),(816,3350823),(817,3219763),(818,3350827),(821,3481903),(822,96768768712843),(823,13020487818),(824,3285347),(826,9039931538342447481026),(827,8412728724089973891266),(828,1121523865061171369),(831,3547447),(832,3350845),(833,3318087),(834,9262121061),(839,3547457),(840,14942313105852063088706),(841,2028448957264014187361744988487686),(842,126453099315302),(843,133050169081970),(844,15052993570294320398402),(845,299616551934855015680385949713),(846,131950657454192),(847,871548477452536443168008413201),(848,85771169087516),(849,1013422628717961364),(851,3481935),(852,3514703),(853,3187027),(854,105565666721856),(856,3449175),(858,3514711),(861,9003002018100078502036),(862,3416411),(865,3514715),(867,128652122570858),(872,32644576194296693221752861),(873,15369060486),(875,436899197540089888),(876,100949254004974105169363023),(879,1794243),(880,35063091988392191936053318),(881,3449191),(882,1026942225639629000),(884,264950301641537240492568870991),(887,2292179712603247737977171568050193),(888,3416427),(889,3481963),(891,1085494518957662409),(892,12550848575),(893,100616992014382),(897,1661879945720979538),(898,13577380161132121882704),(899,127005338452103),(900,3383667),(901,1711471770840498284),(902,3449203),(904,3039585),(907,1085496168627699915),(909,2842959),(912,36574249208859034189791288),(913,127008023109834),(917,132504104689837),(918,614091105900292577526392905928),(920,9187564043225576104141),(921,13208386729564038815782),(924,15101296721),(926,130306088231117),(927,209465555796030),(928,123709823844433),(929,230906032537662),(930,233105055793214),(931,1950092727270432806),(932,16308879406),(935,1026919683100868776),(936,262473513392650549699564290058),(954,83572145831960),(973,15101198429),(974,864791193677455376),(991,13020520582),(992,1058460275534569670),(994,102816552108086),(996,100617059385479),(997,1013423729169449105),(998,1094477526137757862),(999,106114617491601),(1000,113258959781966),(1002,963869287847886934),(1004,119856029548634),(1005,123154564431968),(1006,118211661660367),(1007,190773858123838),(1009,38689574245281106435366974),(1011,4237642502641024136902981601790237691821367330),(1013,8486331036855090684078),(1015,38689094508322055384334368),(1016,136348703965304),(1021,9187568541327712329912),(1022,1117024664621359281),(1025,8486321992267675230262),(1026,70730204169238078947467402),(1027,73148719967821232088760490),(1028,299616854756740847033538379810),(1029,11812593707),(1030,6494028618853308776584),(1079,9187505490382569357407),(1082,38689795673765634493628464),(1146,864786795631353905),(1147,100949475365906288218857546),(1148,196819561537603),(1149,1026942225639678146),(1150,13893189713),(1151,13893189833),(1152,3383655),(1153,2941231),(1154,9150621011627119288416),(1155,9150621011629736509529),(1156,38689094508322055652769824),(1157,9150666047626010296409),(1158,3449209),(1159,299615645461891771489036132384),(1160,2596448045819939095722619451408464),(1161,13909421554458692288560),(1162,96718234961208694821560337),(1163,119859250954375),(1164,105565331505215),(1165,8892357580805304344770),(1166,13872496542763753201752),(1167,227057741840446),(1168,316949223900419811094125010982),(1169,1085495617328259256),(1170,38690090862203211029659704),(1171,38689205319407381120532512),(1172,38689205319405182097276960),(1173,8855473062466563088465),(1174,12885999680),(1175,15033958529),(1176,3481959),(1177,316947410622438425180156444710),(1178,38690090808160015501213752),(1179,36574286196931022201487422),(1180,15200693644017212915768),(1181,596757225045801650684908077250),(1182,74962256293719262832951494),(1183,8412692695292820635842),(1184,113813212455110),(1185,2596428235151315392007592103772192),(1186,4169446102999400841278),(1187,129205167055014),(1188,91277699689437103546294314),(1189,13893156945),(1190,792320314938127972791786790944),(1191,235304079048766),(1192,4722789855323237048370),(1193,13960339527),(1194,1085495067505270953),(1195,9187505475537685807239),(1196,102266795728959),(1197,1835103),(1198,105565599940671),(1199,68457696234288978104637167672406442016),(1200,106664641511558),(1201,136355885252793),(1202,1085481323408703627),(1203,16443195571),(1204,15906381997),(1205,316949224232551299505336025136),(1206,36574175489444981777039408),(1207,132502896615594),(1208,132506923163821),(1209,1085497268139466959),(1210,14315123807345938333762),(1211,9187491964736656015496),(1212,123709018415257),(1213,115154907121677145612156960),(1214,132506252411087),(1215,117657006293078),(1216,596758131887771846590951170242),(1217,3514721),(1218,1121520015226888345),(1219,132504104665257),(1220,132506252411081),(1221,3449143),(1222,3121473),(1223,279806791149461870765880377373),(1224,3383643),(1225,2892123),(1226,105562378387520),(1227,12483379334),(1228,12483534982),(1229,851282596235452572),(1230,869296995013394588),(1231,68917073748282960456048834),(1232,1040449725382910154),(1233,131957301846209),(1234,1396217593471623206),(1235,1085491219147604166),(1236,13893189827),(1237,981902378725531702),(1238,125908712865887),(1239,7822338331541016494214),(1240,13893157003),(1241,3383607),(1242,299616551602750575809202159648),(1243,28714386540302495591374865),(1244,316932297389274585057173225504),(1245,3383639),(1246,3088727),(1247,316949224343168704756650131512),(1248,100064820248630),(1249,41377110001477604666076760561070604320),(1250,106115489980589),(1251,9150548936445525671993),(1252,9150593984536427307062),(1253,2892119),(1254,3416445),(1255,927847080649941009),(1256,7896075762191498395694),(1257,69823878667341090608521391),(1258,13872496542762679066649),(1259,69823804979453883109982342),(1260,12550455386),(1261,106390194929471083826642973),(1262,279806791223235335162257735697),(1263,1085473625686343855),(1264,279806791223253363305534980113),(1265,127005875372207),(1266,1085494516742807727),(1267,282281160255261575416230772770),(1268,4243165518152533098566),(1269,4243165518152600313926),(1270,16644571265),(1271,127008023118031),(1272,118211460325577),(1273,136351321169966),(1274,9187528005075795230806),(1275,16644833409),(1276,2941271),(1277,127005875364010),(1278,1121528813870399686),(1279,15101190349),(1280,132504104698029),(1281,8929260079443331440723),(1282,3468280653921256734749),(1283,8929206021953145167936),(1284,8560329705972183711912),(1285,1053928081825734717),(1286,15503745190),(1287,13208413754460270542886),(1288,95666773737518),(1289,8634085096041432768608),(1290,1085495067505434797),(1291,74962293209726508034556072),(1292,1053944579265749130),(1293,16711983288),(1294,132505715417264),(1295,3481969),(1296,1085497268072095913),(1297,123159933321309),(1298,131957301846188),(1299,3383659),(1300,299615645609533294567945273400),(1301,792320313167227027617648738321),(1302,29319845722928921511976992),(1303,8892384587557446713513),(1304,133606837706953),(1305,35062243262501873290510368),(1306,13960339595),(1307,12953542840),(1308,851282596570955932),(1309,299615645461891783585207672888),(1310,129206576603341),(1311,74962145626768368505028776),(1312,1697927436048367676),(1313,38690090862210908685041720),(1314,119860593377375),(1315,1711434386572542012),(1316,2170465435547780508135207559380998),(1317,190222021910602),(1318,3416435),(1319,3088755),(1320,3121521),(1321,13960339591),(1322,1666398390298755122),(1323,977398780709625990),(1324,1116976274834137143),(1325,569510755605088890679926833308),(1326,596745436469367255078037430428),(1327,8892199940523017183388),(1328,1026942225236975816),(1329,1711429987989159996),(1330,13208332681418425950255),(1331,14020102020550485614621),(1332,1616826354845016102),(1333,1711498159119564860),(1334,129207314800838),(1335,111225898279992692725637137),(1336,1116999922856960055),(1337,54102935601895625202073625),(1338,12685009069),(1339,11745444009),(1340,132505044328583),(1341,1085497268072218825),(1342,2596433184796368979650289248952352),(1343,1612416766616289350),(1344,123709555384477),(1345,1085491220020134095),(1346,931003754997875986706373214264),(1347,136905572950073),(1348,1080943079768596527),(1349,1540294300586934359),(1350,120409409241152),(1351,9150449786876590481433),(1352,127007553347785),(1353,74962293209726508034818248),(1354,1657386792460615728),(1355,871548477747684348347026112544),(1356,8154438261760695328822),(1357,8892357587952868188354),(1358,11812593803),(1359,8412728726839155589314),(1360,9187505493132019597506),(1361,8412710709141372993730),(1362,616567288431679170618536394952),(1363,8412728729038447247554),(1364,113643749955257344492765209),(1365,1053963823470960778),(1366,12953518129),(1367,136903694680169),(1368,1695939),(1369,125908712800351),(1370,1089990964712218714),(1371,74960522092585459152969880),(1372,12953493680),(1373,1080970025589129360),(1374,62871522186868501603516555),(1375,16617195862012337906097615151594356742),(1376,1117012568180719711),(1377,15101239507),(1378,981897977726550111),(1379,9150454358654328406168),(1380,8892357587952331268290),(1381,1121529363693240532),(1382,8080628779569395548294),(1383,981897980679020598),(1384,981897978665754648),(1385,15101264077),(1386,1117016417008984216),(1387,100617260679225),(1388,125908444364895),(1389,106115490046121),(1390,12953518253),(1391,15101296841),(1392,72544146228911994165379216),(1393,117661570195551),(1394,1053959974374162527),(1395,113262180294673),(1396,8301953677456122576942),(1397,1080981572138434655),(1398,117661570121823),(1399,120410886226015),(1400,1080943082922958895),(1401,14020102020550821240892),(1402,981902378188660782),(1403,981902376712265752),(1404,1121523865061171383),(1405,1080983771698561119),(1406,616566985868164851538708725954),(1407,9187564043226314367183),(1408,3023201),(1409,136905573990569),(1410,123709823754385),(1411,4464630031477811691576),(1412,38689205319407381657403424),(1413,4722789871818260496446),(1414,127007486197895),(1415,436899197137535038),(1416,84629271881429189285584913),(1417,2028466291749516060052333485178886),(1418,11806208975238510936093),(1419,299615645683329272013247643682),(1420,1630365194696540234),(1421,279807093712985205293582057552),(1422,8412728726838417309849),(1423,62480206769714182103696266515259326489),(1424,8892384613399460028624),(1425,316947410253454002462005059616),(1426,11806461178467313950752),(1427,38689574254288856049901630),(1428,127007553347719),(1429,74962256293719262833090758),(1430,1085494518957400233),(1431,871548476862227118711013711904),(1432,871548477747684348347361263641),(1433,106115221495953),(1434,1035925232752582790),(1435,228707009282110),(1436,38689205319405180889071645),(1437,4722888959806357078078),(1438,75264044999737504878420162),(1439,106115422945437),(1440,12618090910408166268998),(1441,132506252337354),(1442,38690090763106424826773529),(1443,132506252337350),(1444,118761685926023),(1445,29319919527920163474620441),(1446,13872784779737511657576),(1447,15200693644017212915800),(1448,1085496168627699916),(1449,15637946537),(1450,15101296729),(1451,118211594469465),(1452,1121523865061089449),(1453,111225898279994891749154864),(1454,616567892894588977933727752392),(1455,8486331036855090659496),(1456,579418203821300865072798097440),(1457,34156102417208352006447121),(1458,8412728729037172129949),(1459,13208413754460270772294),(1460,3039575),(1461,869295345343209638),(1462,8744783628215627874498),(1463,1121530463137489065),(1464,69823878752919930499858626),(1465,1044962122311065769),(1466,4280153591239116816464),(1467,70126220951341723301773506),(1468,1040455772629418119),(1469,1121530463808970968),(1470,129206576603275),(1471,13892198475),(1472,71032804631083553853604034),(1473,15101263965),(1474,1080992019110232231),(1475,616567288431679170616388649127),(1476,614085967264501865862003212471),(1477,8892384612849704247497),(1478,72846451628433328431497410),(1479,616563661100750440629039333570),(1480,1121530461929537689),(1481,123709823770769),(1482,2596428235151942711924780267995153),(1483,105565667115071),(1484,15101239504),(1485,63171096878248091099791422),(1486,70730683825116392444739719),(1487,12987016787981905813536),(1488,1040450275608510671),(1489,1121528814205984976),(1490,8412728726289198416066),(1491,96718234826095207838384153),(1492,1121530462130938039),(1493,124526480408516941180502096),(1494,123616354697178089397747746),(1495,15101263953),(1496,106115154444463),(1497,74962256293719262832951367),(1498,9187573055923462799573),(1499,15235211402),(1500,106114483200145),(1501,132506252443855),(1502,106115490054193),(1503,12765628835850359627855),(1504,119857237205085),(1505,1089984367642452046),(1506,1666398390298886226),(1507,123708816728209),(1508,1661898639029403708),(1509,35063018219417648874618928),(1510,4888645085047202400040100240490528),(1511,1585320400987529296),(1512,810743601982406702),(1513,127000640020519),(1514,75264524655623515829674192),(1515,36574286174413571739844664),(1516,134706416525492),(1517,106115422945461),(1518,136904298832025),(1519,9187573055923462873301),(1520,12953452605),(1521,12952510513),(1522,2332724719933924086383570313297926),(1523,9187568547375093317812),(1524,963870387493060671),(1525,4722888952109641220156),(1526,14056936949807047204951),(1527,12953550905),(1528,2596428236058526387165762186502204),(1529,2170475350252355925755882562535503),(1530,38689205305894383349137437),(1531,316947410474810426097557692478),(1532,132502896590993),(1533,118761684885575),(1534,8486466158589753491590),(1535,1035927981598785670),(1536,4746653365566915466453483746058440),(1537,8855306451275415355536),(1538,8929061902373466046630),(1539,7646785368289828809076530523889746),(1540,279807395206457740615961870370),(1541,1121529912375042229),(1542,316949224343168704206558650393),(1543,1666466560019808338),(1544,35062427833525951571165213),(1545,12953518141),(1546,136903694680181),(1547,136903694131257),(1548,936852638154465425),(1549,2596428235151315392007591835336736),(1550,136904298954965),(1551,35062427860561293230710801),(1552,106115490046105),(1553,66498742345067553988214924),(1554,4169401060405654708286),(1555,7627077366491404415415201427030088),(1556,109413152407687),(1557,2819502548305685706285523610517510),(1558,1053944579131490442),(1559,1089999760805240938),(1560,616566986015765833424005963970),(1561,96717644530288698296041497),(1562,9187564044322335940742),(1563,113652604392412726822567977),(1564,132502896558225),(1565,14020102020550821240924),(1566,1044962122311000233),(1567,8929264583050610270409),(1568,132505110683753),(1569,1053962173465280650),(1570,2596388618048186549767876863672352),(1571,132504104698001),(1572,106114684625049),(1573,1085481872358776937),(1574,12322848430735546228806),(1575,106114214731921),(1576,106115490029721),(1577,106115020071065),(1578,14020070494803673833564),(1579,13318999609771288756258),(1580,106115221594269),(1581,9150666051479267508390),(1582,12550791334),(1583,124524082079557739037982752),(1584,8412728728487684751513),(1585,8892357587952868163778),(1586,103367400792108542938767439),(1587,13577380161131920359501),(1588,1657386792259280973),(1589,75264524651118265860980930),(1590,41376846315334957961766277215939657873),(1591,1089990971021205705),(1592,1121502422705299632),(1593,9187505488733838868674),(1594,1121529364297220297),(1595,70126220951343373106135234),(1596,9187505488733100589209),(1597,136902151110809),(1598,9187568547375831818456),(1599,75264561580636860640370904),(1600,9150670557827942441133),(1601,1085496168560664777),(1602,9187568538578664751284),(1603,1049465169229701254),(1604,9187568545176003158217),(1605,1612416766616059942),(1606,38689906390261073732845630),(1607,15532703509397612847192),(1608,134706416484541),(1609,1040428282691272873),(1610,1013427025824710702),(1611,4685796227187843842207020829048887),(1612,1711489363026477116),(1613,119861331804371),(1614,1558304301452582991),(1615,7121294495598012334134),(1616,869297544769175725),(1617,9187573052624927908041),(1618,1035947225669755014),(1619,1044962122311327951),(1620,1121515068766748853),(1621,12214911030),(1622,15101198425),(1623,12214255640),(1624,869296444452053046),(1625,7195099482442733838508),(1626,130303940485293),(1627,35062243262501873021878301),(1628,67707557569739948162424879),(1629,8634112156677162000518),(1630,128655344132262),(1631,106664373076102),(1632,38688024552122086167150617),(1633,119861196963930),(1634,119861129863263),(1635,1040455773166624934),(1636,14697971846),(1637,1794182),(1638,837748703111815215),(1639,15369437304),(1640,125908511481958),(1641,1008885487811289135),(1642,13872528070710058090552),(1643,12282052694),(1644,13577744960948678787120),(1645,117659959230603),(1646,873799495061913738),(1647,111225898279992691517685777),(1648,1121528813870399654),(1649,1657386792527921232),(1650,1089970077414260850),(1651,8412728726288862822557),(1652,8412584591307564245127),(1653,68915929924028158407221423),(1654,70729134154481968390389898),(1655,102266662387880),(1656,102266258841655),(1657,864790096045736000),(1658,103915661418669),(1659,7158129430352400302214),(1660,106114684674221),(1661,8412526042313250930856),(1662,299616249703458678613350015008),(1663,130307833077932),(1664,1085496168627437740),(1665,1080977166776803345),(1666,2596448045819348736855267885908000),(1667,69823804974949734867583110),(1668,8486466149785069477952),(1669,121510666248348),(1670,1089950282781990928),(1671,12416573609),(1672,299616551934913580619765579808),(1673,123157852766304),(1674,15033483360),(1675,12416393279),(1676,4243165518152600313919),(1677,837755302799220769),(1678,9150287705671201398812),(1679,9150566928848098377817),(1680,7121294495048122302621),(1681,105565600006207),(1682,14429929610),(1683,102814538842136),(1684,1008908581582119003),(1685,102266796621887),(1686,123709689503900),(1687,129205167054983),(1688,136902151110825),(1689,15100256345),(1690,299615645646399760565159534609),(1691,127005405601927),(1692,1878063174201917514),(1693,1044962120163614886),(1694,8412728724089973784721),(1695,11812593799),(1696,1062978720112394410),(1697,9187577558973266985127),(1698,8265100726655300206736),(1699,111225640025577860217970735),(1700,111225898316026438285582384),(1701,1103510016911671490),(1702,1121528814205984944),(1703,63171096878248091099578400),(1704,72846193301957052991029393),(1705,1103505618395398300),(1706,1117024664621359272),(1707,131957033476281),(1708,1121502422369714342),(1709,3579091724402445123609),(1710,1116994972370542679),(1711,9150404799260976144438),(1712,1117024664621293736),(1713,9150269683578593550423),(1714,873799495061684358),(1715,1031447472318914647),(1716,1008923974476701785),(1717,1117015867252736089),(1718,1117015865172361305),(1719,10268786742),(1720,106115154444457),(1721,106115154436265),(1722,1121528814071316649),(1723,8597218681173656813736),(1724,1080981022584717456),(1725,132506721837229),(1726,120409543729286),(1727,1103483076057931942),(1728,15200693639618629533776),(1729,8634085116382599127127),(1730,8929233021562488823895),(1731,941344690761965702),(1732,129204428857517),(1733,129204428857483),(1734,8892357587951592947865),(1735,8929075413172348158118),(1736,128104917229737),(1737,15637799081),(1738,70730646931632093517660294),(1739,14020070494802197053469),(1740,9187532497135450030186),(1741,8560298174177856389209),(1742,91818483040334),(1743,963875885588070463),(1744,68916926156309924821926082),(1745,8892199938323725557814),(1746,7121262966551994310710),(1747,68917073743778261719703746),(1748,8412728725739174199490),(1749,4624946526731039330177480918401192),(1750,1085473625283616831),(1751,14161338506),(1752,14631510227),(1753,136904768495797),(1754,74960522106096258035064984),(1755,914332990817296550),(1756,128106460790951),(1757,7600761199081552486428),(1758,616567892451844588970341572791),(1759,8412539555311223431340),(1760,8633913992795529773194),(1761,13208337187767973437478),(1762,36574249231378683204722720),(1763,7121276478999942758446),(1764,16175112368),(1765,614091105974070521880817033383),(1766,136902151168176),(1767,75264635363083714307678375),(1768,8412526040113757872262),(1769,105565398319168),(1770,7084252339176946802713),(1771,16242204843),(1772,15100256337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577494,get4 s2577494 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577494 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x298a6edc6e509cd 0x315c29c4ddd8952 0x377e6e382ce98af 0x30126f0c1411b1d) (w 0x14f42f94de38282 0x379e0568cdc9bcb 0x37a666e812501e1 0x22426f5c091197d)) (q (w 0x33a6f6c763074e 0x155c27d407d80fa 0x239429588f29bdf 0x238429588ec9be3) (w 0x37d60078cbe9be7 0x70c0e4810d19d2 0x33a400786949bef 0x96c6fcc1c90386))) (q (q (w 0x1fc26fdc8cf10b6 0x37f646f800b001e 0x5240e1825b04c6 0x341e68385269bff) (w 0x3806004835d0c6d 0xb52701cab11bd1 0x17ec0a242d58ae2 0x381e1a684889c0b)) (q (w 0x157a704c5c11159 0x96c1674e0b869a 0xcae19585e89c1b 0x1a5a707c3450065) (w 0xa7467d4dc59b8a 0x75c1544e11853e 0x384e1f285aa8553 0x385622784af1a21)))) (q (q (q (w 0x164270bc4bb153d 0xa6407c4e199bb2 0x237c2e088da9c37 0x1fc42e08ce49c3b) (w 0x387e70e800b001e 0x1414005800f01ed 0x388e0f9874e9c43 0x23ba712c1c31941)) (q (w 0x12a445f4e278b82 0x12a445e4e298f7a 0x5e40ad4e2b8f76 0x38be075803b1c5b) (w 0x38c641685c1105d 0x2a926afcd5f1039 0x14ac2f24aa58832 0x38d601383949c67))) (q (q (w 0x31403b80790089 0x186c34f4045818e 0x294454a40778c3a 0x2a52528ca630d3f) (w 0x76c7114e37943e 0xf8c26c4e3983aa 0x136c5808a949c77 0x186c5984b01876a)) (q (w 0x110c5454b318c3a 0xcf419d85f69c7b 0x12a405a8a469c7f 0x39061f280b58c3a) (w 0x2fca721c3a714a1 0x46c0d34bf387ca 0x28fe51f8d009c8b 0x38f2723c127046d))))) (q (q (q (q (w 0x1cfc5234e499376 0xf0c2d0473f8c42 0x2f9e5f38af89c97 0x2f642fb4e4d8a92) (w 0x9c42a285f317b3 0x13940a580829c9f 0x110c4904e5185a6 0x1be43bd49218496)) (q (w 0x395637283929ca7 0x1e345688af708b6 0xe543c14e5789c2 0x2bda72cc785099a) (w 0x267c47d840f1742 0x256c3c0878d0cee 0x2dc272ec9ef1cb7 0x397457b84b3096a))) (q (q (w 0x256c3c0878d1cb6 0x396e274895a96e3 0xbfc72d83351cb1 0x12d43c0878d0966) (w 0x2a7c2454e5992b6 0x12cc25a82ff1cb2 0x122e4ad87810f1a 0x13a272cc45d09d1)) (q (w 0x122e245895b1cae 0x26e630e86191371 0x35c14a81c11285 0x1e524a1c61d0c32) (w 0x294452387910bf6 0x17042ff87949caf 0xb3c3bd82390bca 0x27344868e57051e)))) (q (q (q (w 0x18642c886ff0e02 0x8c01f8d9c9caf 0x6dc3bb81a5034e 0x250c3be8e570356) (w 0x2d743b887970a56 0x106425c874b15ee 0x19dc1e2899f0f26 0x122c1cc83bd0786)) (q (w 0x1e341c28b710f1e 0x122e4ad849b0f02 0x1e1404980bb0ee9 0x122c3c184cd15a2) (w 0x250e04987748917 0x1dd25b8c0910ee9 0x1e34005878d001e 0x3c00586c69b3b))) (q (q (w 0x2c0794e5791a6 0x3c00587d09cbb 0x45c40d4e5f9126 0x13b45f94e61912a) (w 0x398e573875497e7 0x1d52732c2b11025 0x7746984e6780b6 0x39ae29e8a089cd3)) (q (w 0x2d22736cdc919f5 0x226a551c00d1546 0x249a737c76d00b6 0x113c5844e718c56) (w 0x20f43bd8e738c56 0x39cc3ca4e7592b6 0x1f62739c95b1192 0x39de35087db0946)))))) (q (q (q (q (q (w 0x39e6007800b0fb5 0x39ee35080d90025 0x1d2a73ec00f0016 0x24a273fc0d901aa) (w 0x246e04e818c56 0x3a0e00780129b83 0x1d9273cc8c11cf1 0x2c34a4e8580b6)) (q (w 0x187a743c8cf001e 0x45c47345af8b5e 0xf1c2d04e89905e 0xccc19d83f29d17) (w 0x258e20a896287e7 0x17da746c1b50585 0x352e23885f51a96 0x3a3e28585070be1))) (q (q (w 0x23d654488f510bd 0x2a26318862d11e1 0xb423f7c2450fdd 0x1be441b4e91839e) (w 0x3a560ea82d09d27 0xc5e33b83170729 0x3a5e31183a710e9 0x2eb274cc4ab0d21)) (q (w 0x2b44bf4bad8522 0xea46334e9b810a 0x57601b815c98cf 0x67a74ec9530a29) (w 0x12ac34c415d82ba 0x112c5974e9f895a 0x3a662568e98965f 0x279e2e085cd13cd)))) (q (q (q (w 0x18f25bcc12916f1 0x1792750c249047e 0x177c3094ea39c12 0x182c2c645df8b1a) (w 0x1bcc2ad4ea58bca 0x3aa625084da9d4f 0x36ba388c7110b59 0x2bc3d54eab86b6)) (q (w 0x3abe06a86d09d5b 0x7ba758c4710be9 0xf542cf41ef8cae 0x3ace1e284e88caf) (w 0x3ad627284b91a79 0x3ade5e38b1d09d2 0x310a38cc7190b9d 0x6a45ff8009004e))) (q (q (w 0x3aee0e08cde9d73 0x1eac25783a5124d 0x1e1474d87aa9d7b 0x1ce639c8a949d7f) (w 0x1f52760cbdf1591 0x249a761c2a3054a 0x256c45083b5095e 0x174c13585f49d8b)) (q (w 0x188c1da8ea89d8f 0x3b163118ec49d53 0x2c22764c26b18b1 0x34f42744ecb9ad6) (w 0x3b3e1db8b1c9d9b 0x318a768c6dd09dd 0x105c0674ed3983a 0x105e273895a819f))))) (q (q (q (q (w 0x139427384691a79 0x3b5e66d80c09dab 0x9ea76ccd0f05a5 0x9ac1674edb9a1e) (w 0x3b7e1da89269dbb 0x1e12770cedd0fa9 0x45c1174ee39d36 0x145c196853a9dcb)) (q (w 0xf345d1432d8a26 0xdfc17f4ee78afa 0x1d7a50ec59f143a 0x15c42c64ee983c2) (w 0x3bb610186149dd7 0x19dc777caa109d1 0x21be43784b90976 0x139c27484bb1541))) (q (q (w 0x3bce32c84ee9de3 0x3e427785c50b59 0xf542734ef58db6 0x28762098a1c9def) (w 0x114a77cc05b0ebd 0x31aa175c2eb0d72 0x114e2cf85a10b02 0x114c1e6c3cd1aa1)) (q (w 0x1ae66d885bc8b03 0x31ae6a18213170d 0x2dca6a8cdcb0345 0xf4c2d04b7382a2) (w 0x1bb419643d38a7e 0x85411b453f8c7a 0x46c6024dcb8422 0x3bc45508eb49df7)))) (q (q (q (w 0x2a842724efd978e 0x3bc277fc4e70796 0x1a32780c4b91592 0xf444bc468d9c6e) (w 0x159e2b3859c9c6f 0x98c29e81d116bd 0x3c162e087ba9e07 0x22fa783c3e514a9)) (q (w 0x57c6804f098942 0x10f41d2889c9e17 0x10a2786c4d909b6 0x1a787c2d705b6) (w 0x6ac0878199034e 0x9040de82c49e23 0x3c4e2508614837b 0x1ea278ac1c50349))) (q (q (w 0xc245324f17852a 0x6540c68d4c9e33 0x136421e876e9e37 0x36ec54b4f0d9e1a) (w 0x2a5e78684af0f7a 0x1daa1a2c3450061 0x340e681875d0746 0x3c3625783e300ed)) (q (w 0x28aa2a2c5450a49 0x231a78ec91f0d0e 0xe944474f1f8c46 0x3c8626c84dd0942) (w 0x3c8e3a982430e95 0x1de25f5c4a117d5 0x1df2103ca59040e 0x1d5a547ca59151e))))))) (q (q (q (q (q (q (w 0x6d44844f25939e 0x4340078e5c9e4f 0x3ca61808b409cbb 0x3cae08b83091265) (w 0x2d6a796c3a31251 0x3c411b4b5b836a 0x2652797c00b001e 0x1d82508ca11055e)) (q (w 0xde41eb4f318942 0x3cd614a87b89e67 0xb6c43687e310f9 0x3ce614a873e9e6f) (w 0x178a79dc1231809 0x17da79ec50309fe 0xd9c0c04f3f8a7a 0x14820c0c6110c2a))) (q (q (w 0x2d7a7a0c2e505be 0x253479a4e239c46 0x2eb474f4f438582 0x3a0e0058e829e8b) (w 0x3cba7a3c0310155 0xb7c0964f2f8e9e 0x1fba7a4c2e5001a 0x16427a5c62d036a)) (q (w 0x8243094f4d962e 0x3c9e3188f269e9f 0x3d4606d80e30e99 0x2f962438be50909) (w 0x3d4e13685d30be9 0x17a26e1c1171b85 0x18ce3198245087a 0x17da7aac3090a2d)))) (q (q (q (w 0x15c444c4a7f94fe 0x8742fa4f57912e 0x11ec1228dfc9eb3 0x3c00586a09eb7) (w 0x3c005869c9ebb 0x2a161cc8a849ebf 0x3d862ce81951a01 0x37927b1c4a11171)) (q (w 0x174c2f94f658ba6 0x1a4e1ef86929ecf 0x1e8a7b4c57116e9 0x10cc7944f6b8946) (w 0x16760ca859c9e53 0x1cca7b6c1851cb9 0x31944704f6f822e 0x3af43af4f71912e))) (q (q (w 0x211c719884a9d7b 0x14ac6e14f739086 0x3af675e888c9b87 0x792797c10d1e5d) (w 0x211a7bac103020e 0x1be46954ccd999a 0x3de614f8e949eef 0x3dee007800b0fb1)) (q (w 0x22727afc8d71ebd 0x3dea7bec783089e 0x113c4254f7b916a 0x1dbc227874a9eff) (w 0x136426d8f7d074a 0x3a0e3b28e829efb 0x39fc3b880df0e99 0x367406a8f5c9cff))))) (q (q (q (q (w 0x133c5118b089f03 0x3dfe7bf877a9f07 0x1ee27c2c4af0f79 0x12847be4f87895e) (w 0x7540f08f5e9f13 0x3e360ed8d309f17 0x5040a687cd17cd 0x3b2a3e6c25f0206)) (q (w 0x97c4c34ecb9446 0x23c44f088ec930f 0x137c47649e18ede 0x3543d444df91e2) (w 0x12843c34f8f8f06 0x3e4e79880df1f23 0x1ee27cacb0719c9 0x1eca7cbc79301aa))) (q (q (w 0x3e067c08d9d01aa 0x22f27cccdcb1809 0x1eb43eb88bb07c6 0x18521f1c86d117e) (w 0x1d3a7cdc8af1c12 0x7541654f9d999e 0xa941518f7a9f3f 0x22ec0db82d49f43)) (q (w 0xb562508f311ec6 0x3e247988d1f1e41 0x10ac5d44d1f9efa 0x146c2de442b8b6a) (w 0x17ac2904f218be6 0x147457c4f318862 0x3c842d98f31085a 0x149a215c42b1ab2)))) (q (q (q (w 0x16dc5d48235085a 0xb32215c42b0b76 0x13627c4c1d70b3a 0xa8c6e842d585aa) (w 0x37f27d1cadd059e 0x2c1c4774f959f2a 0x30fc75589a09f4b 0x2cac49e8d611742)) (q (w 0x143418d8cd1194e 0x111c34c4eab98b6 0x3cea7d3c3a9075e 0xaa47114f3b8206) (w 0x1482154c2631436 0x3e944784e238a0e 0xbd41a08c849f4b 0x2d7c0f98be70a9a))) (q (q (w 0x343448e41f384c6 0x24ae3b7892b0ed6 0xb3408181231b1d 0x3932642c25f03ba) (w 0x337a6c7c25f0206 0x2c0784e4d943e 0x24d27d4c00f021a 0xb8449f4fab8a56)) (q (w 0x3ebe18d87231f5b 0x20ea7d8c52b1129 0x98c2154fb39a52 0x247c3048d808857) (w 0xe8c2958937184a 0x3ed62a08d009b03 0xaa27dbc10103ba 0x3c46ac4fb99b1e)))))) (q (q (q (q (q (w 0x942168a569f77 0x3ef60c881e494af 0x1eea7d6cfad072d 0x11027dfc7bd0e7e) (w 0x37945f38fc1843a 0x3d342c74fc38a7a 0x3f1629e8af89e9b 0x3f1e7ba821d18e1)) (q (w 0x23c47c28edf0edd 0x286c5c38c049dbf 0x29be2958a6e9f93 0x378e6018de305a5) (w 0x30ba7e5c1fb16bd 0x17045794c2f8ae2 0x2bce47188e511c2 0x3d727e6c1b71729))) (q (q (w 0x15c459d4fcf83b6 0x48c0a685229fa3 0x1b1c2578c549fa7 0x3f5634e86970d42) (w 0x247c3648a971d79 0x3af63d98f5c952f 0x24a449583b51f0d 0x3d7648f871d1612)) (q (w 0x1d7c4558ec50f55 0x17742678f5d087a 0x3e7e14f8f9e9f0f 0x3f3a7ebc03d00cd) (w 0xb3c169829d053e 0x2cfe59f8fcf8f66 0x3f6662c8d21059d 0x11d27edc5fb1f6e)))) (q (q (q (w 0x37942158c830ba2 0x3b2a215c5fb1f8a 0x3f6c73f8fdd899e 0x133c21580950bfa) (w 0x27c0148a489fb7 0x107427580750abe 0xbfc1a385d50b7a 0xf9c1808965072e)) (q (w 0x2c442138d6507b6 0x7f40fa8091145a 0x289c4dd86d50c9a 0xa606f8b310d92) (w 0x246c20e83db1459 0x178c0ca85bf0b3e 0x3e240eb8529059a 0x28c4014807f19de))) (q (q (w 0x24347ec84bd1cc6 0x37c2508b310d9a 0x211441d88391096 0x20fc41988350eaa) (w 0x11dc7ed88410ef6 0x3edc21580951ad6 0xa62fd84cf0bfa 0xb4c15281dd19dd)) (q (w 0x353a03acc59059e 0x6542fe859f1446 0x17747ce81d718e2 0x296c0fa8e7f099e) (w 0x1fe014819700ea 0x1fc2fe80951fb9 0x297203fc0751cfe 0xd4589409f8202))))) (q (q (q (q (w 0x109c07e830d060e 0x31cc41c8091145a 0x1b241dc85731376 0x10cc26d8e630da2) (w 0x167c41d8ba90732 0x1f1c42085fd0b6e 0x210c4228835107e 0x65414787a1095e)) (q (w 0x27c67781d7059a 0x17ec03a8a5b03ea 0xb340ca8a17032e 0x1fc4208cef03ae) (w 0x39fc52d81f5013e 0xa60cb802900ea 0x359c3b280df14f9 0x2546b28ec3001e))) (q (q (w 0x33946ce810d0942 0x316416782a51f42 0x15844fe4075899e 0x11d471f833514f6) (w 0x3f146f28415012a 0x1fc3008eca80ff 0x1d473f8095099e 0xa43008091190a)) (q (w 0x7bc37682e8813f 0x94414c86110c7a 0x30444e6890d04b2 0x170436586cd1c2a) (w 0x21244258f7f1662 0x1dec3e3883f0f42 0x39fc511807f013e 0x133c2a9860100ea)))) (q (q (q (w 0x3214048850d0b0e 0x10b423a40758052 0x37944fe8c83082a 0x359203fc4fb1f8a) (w 0x27e1c982e106b6 0x35ac54b89290732 0x181c7ec8e7f0122 0xa403a807f190a)) (q (w 0x148a0f7c095099e 0x178c29482519afa 0x170459886cd121a 0x21244258f7f095e) (w 0x7bc3bd88350f42 0x181c7ec8e7f00fe 0x244642807509f6 0x20da03ac029099e))) (q (q (w 0x20ec41c805b063a 0x1b2404a87551092 0x17cc219859909b2 0x39fc51182cd1752) (w 0x2d7c62c821112ce 0x133c0cb8d8f1f96 0x1fe30080750052 0x316416981dd1f95)) (q (w 0x20e43848f0683df 0x1b24424883b1096 0x7a404a8d6b09b2 0x7bc73f8a5b1446) (w 0x133c0cb860100fe 0x36ea03fc0750052 0x24404f4259895e 0x2c2412c8928813f)))))))) (q (q (q (q (q (q (q (w 0x181c04f8e6285d3 0xb3410985f30b32 0x296c52f8fcb0422 0x3472183c19703de) (w 0xba47be830d895e 0xba648f86c91cfe 0xe64493830d1251 0x39fc1748607013e)) (q (w 0x17043888b30813f 0x212442584ed095e 0x1dec42288430f42 0x296c0f48307013e) (w 0xa40cb81ef1cfe 0x3f4a014c07500fe 0xb4c5b580758b76 0x65c0148c030246))) (q (q (w 0x27e2b88d3480ff 0x48e3c9843f1155 0x7be3a683b50f71 0x2c02174cd831151) (w 0x1e8442381b7095e 0x379a183c755108a 0x2be42e8847505da 0x211a186c0950be6)) (q (w 0xc7648f86fd14de 0x211442380df13b9 0x1d54425831d0ef6 0x366c2fd830d1086) (w 0x300c0a68141012a 0xa403f84cf05a6 0x10fc41c407f832e 0x2ce40f7430d8ef6)))) (q (q (q (w 0x10fc3d5431d9252 0x6dc04f441d8ee2 0x1d5442288471096 0x17ec183409f8ef6) (w 0x1fe014807f1cfe 0xa40cb8c591bc5 0xc347c1430780fe 0x18041838e7f012a)) (q (w 0x3dd410882cc8857 0x1d2a23bcfc914b6 0x242c50f844f14de 0x3d743a28edf120e) (w 0x3f1c2f9447788ee 0x3dfc78645b797ce 0x20cc41f87c71096 0x287c2c885290b6e))) (q (q (w 0xed40db80770d9e 0x1e844248847095e 0x1ee203bc1970eaa 0x175659c874d1f9a) (w 0x14742088f310619 0x17d47e38c0509ee 0x16dc29485d50866 0x10ac27d8e7f032e)) (q (w 0x1fc014830700ee 0x35b473f831c8823 0xc1c03b84cf0822 0x1dc23b802900fe) (w 0xa403f83071cfe 0x3592014c4cf032e 0x76c08640778122 0x2b403b82d318b2))))) (q (q (q (q (w 0x150c23a407795ba 0x302c2f98f21081a 0x288c612407f83ea 0x2e6c51a4307899e) (w 0x3e5c1838f8f0182 0x133c5118d6b1fba 0x21142b88eae860f 0xc1c3bd88470f42)) (q (w 0x25403f8d6b0bfa 0x372c10e8a5b0bf6 0x7540f082ab03ea 0x65c16782d3051e) (w 0x1de0148077099e 0x1fe6b2812b19b9 0x24da183c0911331 0x10440344118b82))) (q (q (w 0xbe46b285850176 0x150c28d847505e2 0x296c2fa85f3012a 0x5b41088dcb043a) (w 0xb4c0ea81e10556 0x3efa0b6c0910882 0x35ac3bd8b0901aa 0x20ea215c4cf1446)) (q (w 0x212c41c87a11c82 0x265c05d842b1092 0x244167828f012a 0xa403b830702da) (w 0xa60438197099e 0x98c13085fb013d 0x10431b40778052 0x75c2ce82d0813f)))) (q (q (q (w 0x17a42948cef02db 0x1364366890d1096 0x2542678a231ad6 0x98c12d82390bfa) (w 0x9841838e7f04be 0x33ba03bc0770052 0xcfc019442b9772 0x33ba23ac06700da)) (q (w 0x265c01e847503aa 0x96c03b809108ef 0x1de014825f04c2 0x24a438e8a851f09) (w 0x385228dc91f1612 0x212442587a10b82 0xa94500459d8ef6 0x97c12d8cef0bab))) (q (q (w 0x3e540eb851a8c6f 0x97c12d84cf1ad6 0x98c03b8e7f0b3a 0x18dc014823904c2) (w 0xc7228dc0950052 0x146c4cc8e7f0b3a 0x133c04880951ad6 0xa413182610472)) (q (w 0x346c2ce451b80ee 0x18de0c984748b3b 0xf423a81d51f29 0x16740488d6b132e) (w 0x96c12f851b060e 0x9841318077099e 0xa604a80290472 0x1de3b7805b1139)))))) (q (q (q (q (q (w 0x383a249c3750925 0x65c47a451b82a6 0x1c460438b708da3 0x2e2a403c1db1f15) (w 0x4466b48f585ee 0x27764678df892cb 0x3aea0ddc4cb0375 0xbec4c04a5b8c62)) (q (w 0x29761768d8c9303 0x394253dc1031c9d 0x18c44a64a7d84de 0x2a163118c66929b) (w 0x299a263c4c7165d 0x15247814a678c4a 0x2c063148d48952f 0x28aa588c4c31d51))) (q (q (w 0xab40de4a2b855e 0x29be3148a6e837b 0x322250bcdc9142d 0x13fc62b4b1385ee) (w 0x56e075815a965f 0x3852598c0eb1c59 0x3bc4f34b7181aa 0x2e2e1588f4a93cf)) (q (w 0x1fba5cac62f1729 0x42422947ef855a 0x1606084858088a7 0x3caa5cdc62517d5) (w 0x98c5f34beb899a 0xdc6080837097cf 0xc5a5c3ca1b170d 0x286c635431785ea)))) (q (q (q (w 0x319e3128b0898af 0xf8a2b3cdc90acd 0x18847a643e39166 0x116068804498d7) (w 0x29724c0c2ef1301 0xabc4a64a5d85ee 0x131e31584c6929b 0x2efa641c6251e25)) (q (w 0xcec5894bbf8996 0x279e28189e68677 0x1fba589c63116b5 0x188c43a462d8c5a) (w 0x21d66e48a1c8fdf 0x2e6a2c0c1d90b01 0xac45f544c38986 0x2d6e2658be4943b))) (q (q (w 0x2e6e1318fc31f71 0x30425f2c2f51a89 0x307c48f87651cfa 0x12bc523843d0e5e) (w 0x37f470f8ebd0faa 0xa740ee81e119ca 0xb3c169828f0542 0x3e044ed4beb8e56)) (q (w 0x1c9c4c180af1d7a 0x37f470f8d6b0bce 0x8e412f825b1962 0x17fc5cd822317d6) (w 0xa43958197099e 0x15c45334727812a 0x395c7af8e1f1d7a 0x2e6e04880f294cf))))) (q (q (q (q (w 0x185430b8c2f1c4d 0xed426f49e193c2 0xed449544df8ede 0x164429588e09257) (w 0x137e26f892b152a 0x137c4778a8b1155 0x278414782cd0356 0x26ec50f89cd121a)) (q (w 0x1b3c36586cd07c6 0x35ac26c831d0d92 0x2aa21f1c4cf1446 0x1e4c47888ab1c4e) (w 0x347ea888a89bf 0x1b2c4e683e300fe 0x133c3938d6b05aa 0xb5601480b9010e))) (q (q (w 0x2f416a80871cfd 0x378216ac029015e 0xb3c1698c03053a 0x16dc57082d287c7) (w 0xb56393819705aa 0x25fc34b8bed1fa9 0x288c05c89d90fe2 0x24426780af017a)) (q (w 0x434007807e8b6f 0xb4c14e87cd03e6 0x3e7c2db8a1b0882 0x1c9c014819705aa) (w 0x1a5c67e831c83e7 0x2e44ec87f112fe 0x2e43f8897f087a 0x10f467e8b0885ab)))) (q (q (q (w 0x27643f8897f0d2e 0x7ca18ec0910172 0xa42ff80290c06 0x1a8406a877483e7) (w 0x288c04882d48b6f 0x98439380af1cfe 0x2f40f98263099e 0x3de47c042d58052)) (q (w 0x97c2678a23063a 0x7cc130826304b6 0x2bc16a8029017a 0x25401485ff0052) (w 0x25fc59186968053 0x2e426789d91cee 0x1d5406f877a83e7 0xc760ed8d7085ab))) (q (q (w 0x155635e8a4d0aa9 0x1b362f1850f0b55 0x27ac35f890d0e1a 0x2d0235fc3e5090a) (w 0x26ec384890d0d9a 0x1b361f2872f0e6a 0x13b42ad819b0a25 0x1b3e2948eea8337)) (q (w 0x2404513819b123d 0x66e2b88b010dfa 0x1f6a393cf3b1805 0x24468a4901815a) (w 0x278612d8bda9257 0x22e2495c0291255 0x66c4e687b71b2e 0x170448e852b0e3e))))))) (q (q (q (q (q (q (w 0x12a43668a4693d7 0x17044f587b91176 0xe9c26488948d9b 0x12a43978a510732) (w 0x238c47088b715e6 0x1b3636687670f6a 0x1e444f5c52b0335 0x110c3c7879315c3)) (q (w 0x50414146cd8d9a 0x65c16782d31806 0x183c1cc84c88507 0x2c042c888b91ee2) (w 0x13264dd852b12da 0x238445b84a918a9 0x273450f84c90f6a 0x179c38e871f0e4a))) (q (q (w 0x2b843c744c98b82 0x301a264c4c90886 0x22ec26f83e50952 0x1b3426488e90f72) (w 0x1c0c2c744c98b82 0xf942b88b990732 0x22fc71488ed05fe 0x424264888b11e2)) (q (w 0x2b5416881ab03ca 0x2f40578d2d0472 0x65c141825f1256 0x12a43908b068993) (w 0x3af46fe8f7b0886 0x137e147829f1b3a 0x2f426f86030991 0x2bc12d825f0472)))) (q (q (q (w 0xe6448944c98506 0x6dc6f88b990bd2 0x1db447782ff0886 0x236c443879511e6) (w 0x8e40578d2d0992 0x24ac56a80bd0506 0x132630188a88507 0x22ac0db852b0336)) (q (w 0x22bc456875f114e 0x2e6423c419b8506 0x8cc291428389d2 0x97c0578d2d0aa2) (w 0x66c30184fb07c6 0x24ac0cb8087017a 0x1a544f586c68337 0x2b541ec828287c7))) (q (q (w 0x1dec724883a8d9b 0x3ea381ca470e5e 0x2b7c23c82f1015a 0x27ac454491389ca) (w 0x244a570c8a71156 0x3dd415580910196 0xb3c1698c03031a 0x65c0cd892b010e)) (q (w 0x1a7e34f8c5495e7 0x1e4445c84430d7d 0x1afe2e0869f11c2 0x24343808a951089) (w 0x126c27284330bce 0x212c42385c10d7e 0x1afe69682830732 0x1afc056809107c5))))) (q (q (q (q (w 0x8e44238ccd15c2 0x212c495808715e6 0xd7406043e38336 0x7940c286bf8ada) (w 0x28e40c386be8e03 0xf644d1870105a2 0x21c56a8d2d0506 0x24407e46bf84be)) (q (w 0x614056856d05c2 0x348416881e51f7a 0x66c49583e30d7e 0x96c12f819709f2) (w 0x27ac422418595e6 0x211c4258ccd1086 0x1afe6ae883887c7 0xf8a380c73f0e42))) (q (q (w 0x21240cd81850c02 0x2ec4cb41858336 0x181c4f5c09107c7 0x17046ae89be95c3) (w 0x8cc29283011096 0x8e40568d2d0aa2 0x2444cb860104be 0x1c9c57080871072)) (q (w 0x65c495819b030a 0x1cfa0c2c19b1092 0x3dec3ea84a91c82 0xa747e78ce51bfa) (w 0x3e7c167828f0542 0xa8426f87d48337 0x126c39c4233853e 0xb442aa8a1f0356)))) (q (q (q (w 0x8cc38f87251cae 0x1f5455483e50c06 0x3d7c70f8dfd1ef6 0x8e412d8ce51b3a) (w 0x3de405e831d0336 0x3f2a0cdc92b030a 0x2440cb812f1b96 0x21c167819b063a)) (q (w 0x2b403f4233830a 0x1e8226fc2ab021a 0x1c0c2a8c83b0952 0x1c0e14788391096) (w 0x2122393ca1f18d5 0x8cc26f8c590e06 0x614043819b063a 0xf8c16782d3031a))) (q (q (w 0x8ce043819b0122 0x33ba26fce9519dd 0x137c16480910c6e 0x66c18e823304b6) (w 0x1c720c2c185010e 0x3dec3ea8aa91c92 0x33946ce8e1f1bfa 0x1cba0cdc23904b6)) (q (w 0x1f542548a471c92 0x33946ce8dfd1ef6 0xa3c150829d1d7a 0x1cac05e819b059e) (w 0x33ba0cdc087130e 0xb4412d823383ae 0x66c4c384df859e 0x261c6774637830a)))))) (q (q (q (q (q (w 0x1c0a39cc2d3031a 0x18dc043873918b2 0x39ba381c1850336 0x316469682830786) (w 0xb4c0c6870319ca 0x24ac0c28087130e 0x154438047038c6e 0x33bc2ea884b0e03)) (q (w 0x8e412d8849051e 0x6140cd8087130e 0x78438146378c6e 0x18de0c2863705a6) (w 0x13a42d183410505 0x66c4f586368e07 0x33c2724185830a 0x97c67740cf8972))) (q (q (w 0xa7c14e8dfc8337 0x1ce658e84e88c6f 0x24ae272846918c5 0x39e2240c4810505) (w 0x20f40c6829d0f9a 0x110413182d30052 0x3c7dd49bf830a 0x1f340868f9d0016)) (q (w 0x98c50d85dd053a 0x5345f347cd831a 0x2c7d14ae18206 0x2af2579c2ab180a) (w 0x265c6de8d3d009a 0x119c4c28a1b106a 0x4ac4df82630bea 0x8742f98dcb0a86)))) (q (q (q (w 0x300c579821116be 0x110450d818d0f9a 0x65c13182d315c2 0x2a5c2f9404d830a) (w 0x26fe1318211043a 0x26fc5f3853d1f95 0xb4c3e68ae1009a 0x65c0c282630882)) (q (w 0x2a2c18488b6809b 0x26ec5454185884e 0x2bce12d8cee95c3 0x3e458c834b0d21) (w 0x298c308829713ce 0x15443d08a27139a 0xff406786fd0dfe 0x20fc1cc8677152a))) (q (q (w 0x15c43e388351066 0x1204274434b9076 0x16c41b834b0903 0x14cc2fe88451096) (w 0x15c44b6896b0a6a 0x3574423884b108a 0x63c2fd87551072 0x2bcc084817503aa)) (q (w 0x9842ff883d0356 0x2b6c16882cf0472 0x137a0bac029009a 0x13456d81750bfe) (w 0x24424d891282eb 0x2c0437f89cd14c6 0x210c14788450ae2 0x63408182ab0356))))) (q (q (q (q (w 0x1342ff883d1096 0x2dac03a802902ea 0x211c043804d0282 0xa0a03ac04d0bfe) (w 0x15446968a510732 0xa8c2fe80870697 0x6ac1478cef108a 0x1340ba85ff031a)) (q (w 0x1342ff8075107a 0x1342ff88470052 0x137e787886880eb 0x1d602685fb00e9) (w 0xd2e14785fd0695 0x21144238029107a 0x97c67782a504c2 0x1d416985ff1572))) (q (q (w 0x11d237fc04d02ea 0x3334130825f0122 0x2ae467781930dfe 0x1d416985ff04be) (w 0x1342fd804d02ea 0xa0c1e18ae680eb 0x7d45af88f5010e 0x6340f08cef0eaa)) (q (w 0xa441e817505a6 0x1d44c385ff0bf6 0x398a37fc197009a 0x65438183d50786) (w 0x96c13082c919de 0x5d4014883d0dfe 0x13403a89870bfe 0x1d6520891c809b)))) (q (q (q (w 0x387c6ce8b711d79 0xb260938c5a82eb 0x232446384111185 0x20e421e883c8dff) (w 0x244e2b489fa8e07 0x25ae49a8b071be1 0x290645384430f1d 0x20f43aa8f0d0f41)) (q (w 0x211c41f88330f8e 0x24747434adb9092 0x110c3098735121a 0x387c7af8d9d0ae2) (w 0xa7414f8e570faa 0x170403a4ae7851e 0x211c42185711aba 0x1d642288391092))) (q (q (w 0x1fd414e829f17a1 0x27964f287f49603 0x3c1250bca3f142d 0x2ad430b86130952) (w 0x5d473c4a3f8c26 0x8e412d8dff1f2a 0x2dae0e181c9059e 0x2dc63018ae70c6d)) (q (w 0x2dae6b581c916d6 0x39e46fe81751f29 0xb4c14f823904be 0x35ac5b58ab905a2) (w 0x1cd421e8c8e82eb 0x299c6fe8e1f13ba 0x180c4e88f5f1cf2 0xb3c71281c9053a))))))))) (q (q (q (q (q (q (q (q (w 0xacc0ba826105a6 0x34ec5a98c5a82eb 0x180c0938a0d09f6 0x3d7c4b68e5693bb) (w 0x70c6fd8d6b0c06 0x96c0a48dff0356 0xb3c1688c210472 0xad44ee81750542)) (q (w 0x2bca0bac04d0566 0x3e1a533c1c30392 0x212c56d86ff1cfe 0x383237fcd6b039e) (w 0xb242828e2113a6 0x1bfa4e9c1c30392 0xaaa37fc9d3010e 0x1bfc55c82d114ea))) (q (q (w 0xb3c1518cee8dff 0x70c0e486ff14ce 0xb4c152819a95b7 0x1bfc56d8ab905a2) (w 0x5d602682b302ea 0x1bfe57480bd1a59 0x2b6e0ba8ad5009a 0x3d7c3ea844312d9)) (q (w 0x37fc6fd8e571b3a 0xb3c301823904b6 0x70c0e481ab056a 0x2b6e56d81c916e2) (w 0x2b5456d89dd0dfd 0x2bc0438175009a 0x27743018ae68dff 0x98412f8dc71bfa)))) (q (q (q (w 0x2ae416882d3053e 0x291a37fc04d0dfe 0x1c944e68a1f1c32 0x1704295891d0e3e) (w 0x212442388431aba 0xb3c0d5828f1072 0x1343fa89d314ce 0x1bfc42586ff02ea)) (q (w 0x13a46c380aa82eb 0x5d6043817493bb 0x212403a86010e01 0x1c064b58fa480eb) (w 0xa94425828f00e9 0xb4455c86ff0336 0x5d416982610472 0x49c6eb81a280eb))) (q (q (w 0xb4c12f80750592 0x13437f87f502ea 0x5d65808dde80eb 0x5d40e88ab91cd9) (w 0x61c6a84175930e 0x1cac16887f5032a 0x1d40ba810903ae 0xecc3484075809a)) (q (w 0x298c0e78be08337 0x1b2c1da89cd0eaa 0x20ec25084d91636 0x17ec42285710bfa) (w 0xb3c0d5834a8347 0xd2e2fd884505a6 0xa3c5318dd90b15 0x1c9416889cd143e))))) (q (q (q (q (w 0x25b42f481ab0e3e 0x3f622c5c52b0ae2 0x8e4169834b0392 0x1afc423884b0b16) (w 0xd2e42185fb108a 0xb443d08ab91a41 0xb5406a81cf063a 0x14ac1a5883d0346)) (q (w 0x211c42587f51086 0x1d42ff86bf0ef6 0x274c4f141a3809a 0x17fc3fa81a30697) (w 0x27120d1c04d00ea 0xbd47a346cb854a 0x16f42fe83f51936 0x8740fa821b0116))) (q (q (w 0xb4c0e781c9059e 0x7240e18cef04c2 0x5140d1826105a6 0x17fc3fa85fb0696) (w 0x285a045c075009a 0x32020d1cd011b22 0x1fd40e881a3196a 0x22c2fd804d0bfe)) (q (w 0xcac41e426180ea 0x17fc4f2432b9096 0x1d4045804d04c2 0xbc45c4404d812a) (w 0xa1c0d2407585be 0x17942958e868117 0x66a130cf5f1c3e 0x70c6c4419b875a)))) (q (q (q (w 0x34b41f984e8850f 0x40c77d434b88b6 0xa940e182cc8dff 0x1f9e60487e692d7) (w 0x329c66381471d55 0x244e48984fa828f 0x31624b6c1c913c5 0xc6c5a349c584b6)) (q (w 0x279612f86fe93a7 0xb4a533c7031095 0x264c5df4adb8392 0x2b9e2578e3a9327) (w 0x1d617682e300e9 0x1c743ca852b19a9 0x247c22789071216 0x62423a49078e02))) (q (q (w 0x10444304189834a 0x242e06f87568823 0x104642d841110bd 0x1dd20f9c0af03e5) (w 0x2bce05c86ad01c2 0x133c6b580bd03e5 0x24720f9c04d15e6 0x1e4c3c787950b82)) (q (w 0x26643d0491d8e3a 0x1f1c4248ae71603 0x35ac423883f1066 0x2472573c1f3099e) (w 0x35ac483891f04ae 0x35ac5738411099e 0x1dea208c04d099e 0x1044483c83101c2)))))) (q (q (q (q (q (w 0x17fc0f9c04d03e6 0x12842fe883a8823 0x1dec12b852b0656 0x133c41888471086) (w 0x35ac0f98411009a 0x2bcc48341f3899e 0x7ce04a804d03e6 0x35041c981911449)) (q (w 0xcae0b5835d034a 0xe4a0f9c08703e5 0x25ec64144118086 0x2e437d491d8942) (w 0x28965588cbe92f7 0x1a82573c0b90d39 0x36c579c0b9015e 0x242e485877c9637))) (q (q (w 0x1e8c04380d50ef9 0x21c3b84b47815a 0x21c3ba4b53815a 0x8d40d04b6b81c2) (w 0x10f404a883896e3 0x23e04787749713 0x3ec07f809b04fd 0x1d603a808f1aca)) (q (w 0x1dc2047cf6b10a9 0x2d1c05680db01c2 0x381c4284b47810e 0xb025e8c85d10aa) (w 0x2e44254be79e9e 0x1c6c0dd4beb83e6 0x258e4b185bc8e37 0x7ce0f98beb0fe1)))) (q (q (q (w 0x226a5f5c0b90fe1 0xabc78e4bed8612 0xfac1b38420980b 0xa442aa8b3b0b5a) (w 0x1c3459b8f9b1c12 0x21a448f872f0e86 0x3ce21b3c8ad1146 0x249a1f5c7ad1446)) (q (w 0x22a425084ed06ce 0x112c42988a7115a 0xd9e36b843d088a 0x2a2c2138bed11c9) (w 0x2fb60e68e448843 0x3442603c43d0dad 0x1704250891d056e 0x214215bc8311092))) (q (q (w 0x37144bf491d9a12 0x2cc1f54c118fb2 0x30441b38855117a 0x88c05c8075099e) (w 0x20ea03ac4cf009a 0x1d430340b3856e 0xade30180759996 0x2cc41c8c071075)) (q (w 0x2e2404a804d056e 0x1d603a8601056e 0x1b5c41d40b38bfe 0xade41c843d12ba) (w 0xfc5fc809f16c1 0xadc36b8997015a 0x13441d8839087a 0x2ce04a80b303e6))))) (q (q (q (q (w 0xf8c05942b7817a 0x1d603a85fb056e 0x2ce07180e10e95 0x265215bcb1b0d59) (w 0x13403a8b4716d6 0xd9e2768e0a80eb 0x3d443d180d90ead 0xfa61f4869287d7)) (q (w 0x30b2349c3531541 0x132c44a4125824a 0x132c44c4b1b916e 0x132c3b04b479176) (w 0x2f0c2658ab496c3 0x2dae05d86d2956b 0xfc42178677071d 0x95c60d4b8992b6))) (q (q (w 0x19b40074bc38a56 0x18645e1466d9bee 0x17445ae4bc38c3a 0xc041ed8b56980f) (w 0xb7c170838e96af 0x38742b889109823 0x2446295861911a6 0x306e17182df0861)) (q (w 0x307e45784cd1139 0x3ec6b2808704fd 0x244665427f81fe 0x30be19d83d89843) (w 0x335a640cc211989 0x2546108c81062a 0x1cb428387169843 0x141c284859a8e5b)))) (q (q (q (w 0x320e14a89b49903 0x1a4a595ce231655 0xb7c49e469385c2 0x3dc369827f05da) (w 0x19bc07b8cc6990b 0x132c1d387608cdf 0x2d865b0875c9913 0x323e3d484cb0f59)) (q (w 0x3cea65ac4e512b5 0x244446b4b7396e6 0x2f0c4134911919e 0x3316610882b0ef2) (w 0x116c46f888b05fd 0x2f8c0994ccb88ba 0x234c2958f6899ab 0x235c46f8e1d119e))) (q (q (w 0x290e30c8a4299fb 0x1d4a552caa50c7d 0x320a203c81b080e 0x2b12641c61d156a) (w 0x1d2a684c00d0022 0x2b45624d1181ae 0x10cc2fd8c829a37 0x256c22f8ad10496)) (q (w 0x34c5608c21159e 0x320e4ad845f15a2 0x2a666108a991035 0x744049842d0259) (w 0x2a7c1bf8c211526 0x273430a828f05a2 0x92c21985e70e3e 0x2ad424d845f0916))))))) (q (q (q (q (q (q (w 0x12545608ab31a12 0x256c20b86191532 0x348626588b89a3b 0x34d65a38f570ae2) (w 0x1c7c4e686111a3a 0x186455a84fb0bce 0x2b04125849b0866 0x12544ad845f0916)) (q (w 0x1ea68ec4171532 0x193452185011066 0x140630c85e90e52 0x187430c8f3710c9) (w 0x1404281807a9a8b 0x187401a822f01d2 0x17a4394867f0c9a 0x304280c24b0c32))) (q (q (w 0x166c0f0852916c2 0x122c24d843310ea 0xdfc1b08a9908be 0x342454f84bb191e) (w 0x1f5a6a4c95b1566 0x192c03d88370996 0x1494087822f0cfa 0x323c30e84ff0a52)) (q (w 0x14042958b1b0a4b 0xd841258433085a 0x256c5598d09153e 0x2d845a38d45191e) (w 0x1c1445c4501806a 0x287c41b84cb1912 0x2d1c30c85e90e4a 0x192e0498ac48997)))) (q (q (q (w 0x2af432545018a02 0x17fc6a28d490a02 0x117c245849b1a3a 0x2a7c25d83811582) (w 0x12544ad8ab31a12 0x2912325c4171532 0x105c24a864b0c06 0x2c5c53187e48c97)) (q (w 0x1c145e68b468e0b 0x17342e5837f1a8a 0x1a244e68617136a 0x24342f482950936) (w 0x18740698b150d16 0x4cc54f84bb191e 0x10cc5598d090c96 0x1254560824b0c32))) (q (q (w 0x2a644ad845f0916 0x192c0998c83082e 0x342454f84bb191e 0x105c24a895b1566) (w 0x12566908896882f 0x2b4220bc4171cb5 0x2a9c273464b8112 0x1c1656c8ae30d17)) (q (w 0x105e20b846312b6 0x1d323f2c4430f05 0xe524dac0d301ba 0x105c4ad84e9085a) (w 0x23ac5b188bc9533 0x3c142e08d0d1c4e 0x15c42958a4295a3 0xa5479a87b70f6a))))) (q (q (q (q (w 0x290e30e8ad11466 0x256c2748e5509cd 0x12a45214417882e 0x1dac06b87b91176) (w 0x124c1c94ad18f72 0x320e6888770979b 0x18746868cb70e99 0x2a644d684169913)) (q (w 0x11e40428b6a996f 0x396c65b841705fa 0x3ec62d44179532 0x2ca407b8b2901e2) (w 0x2dae22d84e89533 0x316e4ad841708c6 0x25e4240841713e2 0x27c662d841712b6))) (q (q (w 0x20bc4088e891371 0x2dac4ad48119842 0x70452849b9882e 0x316e644876e96d7) (w 0x322614a85c11465 0x1525e1c1c11785 0x133444d4cb7831e 0x2bbc4f84d0d915a)) (q (w 0xa5453149b99372 0x26e424889f09a23 0x256c274833515be 0x1e40154417882e) (w 0x16f2015c0a10146 0x17441f885f5041e 0x41413b8a1a80f3 0x14f463b40a18216)))) (q (q (q (w 0x211468888468147 0x344445544918f42 0x35d24dcc7ab1152 0x39ac29e85230282) (w 0x118c4d68e5493e3 0x13a4273846d08ba 0x1c1263bc41712b6 0x105c274846d08ba)) (q (w 0x2f34273441792b6 0x31dc20b895b0e0b 0x31dc1ac8416979b 0x2e45224417979a) (w 0x13842318aa3158a 0x105c1bc8ab312b6 0x2b14056834a9547 0x118c5518c6f0126))) (q (q (w 0x24521a5c41712b6 0xe645e1468d8d1a 0x2a6c4ad4aa3882e 0x2b166848ab308c6) (w 0x105c1cc81c10d19 0x323c0498d1a8d1b 0x2f3666184629787 0x3084567842d0a49)) (q (w 0x2d8454f83610866 0x2acc23184551a7a 0xd44ad84171a12 0x132c254886d179a) (w 0x28a458d80c30a02 0x92c1cc84950866 0x34f45a38c21159e 0x118c1a584e508aa)))))) (q (q (q (q (q (w 0x256c20b8d091566 0x2b0423185ff1786 0x118c325834b158a 0x184c66a8a94806b) (w 0x2d844e68a1f0d1a 0x179c69e871f0e4a 0x92c65a843308aa 0x105c1cc895b0c32)) (q (w 0x2b3c6848ab308c6 0xd455a864b1842 0x2d1c56084631a6a 0xd624a834b158a) (w 0x12564ad845f09c9 0x11745da83f1171d 0xd422e84e48997 0xd61a5846312b6))) (q (q (w 0x2e846688a611711 0x138455883bd0a1a 0x20aa1a5c41712b6 0x32ec64a868d136e) (w 0x10642de85ff03d2 0x308430c8677081e 0x256c0498ab10786 0x118e1a58145082e)) (q (w 0x237c6688aa311ad 0x256c1e180dd08c6 0x308404d8207082e 0x16f414a8a7288c7) (w 0x103c20c89b50e9a 0x1d4c3b2867716ca 0x256c1de83c51842 0x2382280cab1082e)))) (q (q (q (w 0x118c47688e91546 0x256c1e1850101ba 0x118e1a58145082e 0x140620784190b79) (w 0x1304292c0ad135d 0x4cc2ff80f50a02 0x30841a5814508c6 0x24c55883bd076e)) (q (w 0xd2e01a841712b6 0xf141e18ad111e1 0x118e20b895b006a 0x316c3468a4311d9) (w 0x308410389b508c6 0x256c01a83c50786 0x9ea231c09b082e 0x2e416780ff01f6))) (q (q (w 0x118c09986070512 0x13ec0a38cfd16ca 0xe64610809b0696 0x126c55883bd0786) (w 0xd420b895b0126 0xd2c044848a8697 0xedc54f8cb48697 0xd2c558895b082e)) (q (w 0x2d545144463806a 0x334446988d70496 0x308423188df104a 0x256c01a83c30732) (w 0x2a7a231c34b082e 0x118c24a84e50f1a 0x2ac44ad8417076e 0x2a021a5c34b006a))))) (q (q (q (q (w 0x2d8c57b87ab163a 0x227c4d6895b0d1a 0xedc122831510d6 0x2bec4548c211356) (w 0x19dc1e2875f0786 0x21ac4ad8035135a 0x2bd2231c417062a 0x6ac0db82d10116)) (q (w 0xf143af83c315f6 0x256c18a8839082e 0x1a7c2548eac8117 0x4cc2ff88ad0116) (w 0x20e44548afb08c6 0xe641a588af113e 0x256c01a83c3062a 0x2e434b434b882e))) (q (q (w 0x10645d08b5c88c7 0x192e22e8e8f081e 0x2ac4747867709ca 0x105c1e183bd0d3f) (w 0x256c1a5845d006a 0x26de0b38bfe9357 0x263a437c86f12b5 0x2624c7c1c101ae)) (q (w 0xd7c1cb4a439842 0x290c0048b9c94c3 0x10641de83b70c7e 0x170c33b8b3d196a) (w 0xe640458a51051e 0x1eac4c781330952 0xd2c4d6886b10de 0xf0c57d83c50ebe)))) (q (q (q (w 0x22a420b895b006a 0xd618a89ab113e 0x2a9c54d408b8bfa 0x105c4ad834b879e) (w 0x2ec049869c90df 0x1b7e01a86df10de 0x1b7c437c0bd1081 0xccc21846df806a)) (q (w 0x1384553848d131f 0x1e52246c41712b6 0x26ae3b688eb0d1a 0x2a544d6c1c10ea9) (w 0x17042f38725143e 0x290e20b83990c32 0x290c3b7868d0f2d 0x2114346cc21040e))) (q (q (w 0x115469e89ab9356 0x125427282070866 0x256c3028835091a 0x1b7c01a84171842) (w 0x2ec34b4a438116 0x162c4728b2b0642 0x23cc47587950496 0x161c6108619105a)) (q (w 0x32d4219849509f6 0xd43028835091a 0x2f8c54a449592b6 0x1c944e68a1f0c26) (w 0x105c1cc86190e3e 0x2f2454a4a738ae2 0xb4c16781ab051e 0x15c453985e70472)))))))) (q (q (q (q (q (q (q (w 0x29ce20b83990c32 0x2112540c0bb0d8d 0x1814551c5c114e6 0x24c3f84ab3806a) (w 0x125455980bb156b 0x20d42468cb50866 0xd452181330c0a 0x28e2045c08b0dbe)) (q (w 0x123616982d104fa 0x22c05d80930da5 0x2ac4553408b806a 0x125620b895b077a) (w 0x105c55383f30675 0x256c22e8c1b1d1e 0x256c045845d09ca 0xa545b5408b806a))) (q (q (w 0x13347d88b748dbf 0x343441c85210b82 0xcf42fe860509f6 0x2bac2b88aa70666) (w 0x12cc5718ad91592 0xd44ad808b15ca 0x307c20b83990936 0x220c17f44cd8116)) (q (w 0x2ac42664a4391ae 0x267e437899e9567 0x256c01a84cd1566 0x2bbc01a44cd882e) (w 0x2f44234ab38116 0x256c55983c3006a 0xf144d54ac1882e 0x2b0420b895b1566)))) (q (q (q (w 0x79c6e049ab848a 0x141c4888acd1412 0x308458e81050212 0xf141e183b70732) (w 0x181420b8ab3077a 0x11a421985fd09f6 0xd4266895b09ca 0x24465588ab288d3)) (q (w 0x17f415a84691355 0x139421980350c0a 0x11a648884cd12b6 0x239464b831f0131) (w 0x187430c88eb1452 0x22c20b83991842 0x2a8c27d8ac11566 0x1704539461d9582))) (q (q (w 0x187412587910f2a 0x3874539461d9582 0x4cc30e8b1d11a6 0x105c55983b708d2) (w 0xd430285fd1582 0x13344ad84e50866 0x29cc09944699222 0x20b47188b1d0d1a)) (q (w 0x308423488251052 0x105c55983c5076e 0xd430285fd1582 0x13344ad84e50866) (w 0xd4302884b1222 0x22e0458aec88d3 0x11a401a8e8f0929 0x125620b895b09c2))))) (q (q (q (q (w 0xd433b86931351 0x11a44ad8467082e 0x22c24a84e51082 0xd601a80bd12b6) (w 0x180c01a86011489 0x17ec01a408b806a 0x125608b884288d3 0x133630c89b51982)) (q (w 0x26d42668cc51021 0x268c3688133040e 0xfc1958d4115d2 0x2e84218838d0182) (w 0x186433b8b65081e 0xf0c1db80350732 0x20e455883bd078a 0x13840458c21062a))) (q (q (w 0xcae245841712b6 0xcac17e85250509 0xef41db84e10126 0x20e4558841712b6) (w 0x4ca195c08b062a 0x287c48a8591155a 0x98439487250d1e 0x92c295814704f6)) (q (w 0x2094668878d0eca 0x42c28281050212 0x115454f8ccb1486 0x1864558832b09ca) (w 0xf141e183b70732 0x105c4ad808b077a 0x308418a883908d2 0x4cc22e869e8267)))) (q (q (q (w 0xef41e183151072 0x180420b895b0116 0x180c01a408b806a 0x20e2045c0890116) (w 0xd404581338c06 0x22c30083148117 0x18b44254035806a 0x9864f982c48117)) (q (w 0x1a1c4d982291025 0x43c11081e904c2 0x69453b81a9001e 0xa9c01f819712de) (w 0x8864ac82b5015a 0xf54110808b080d 0x6cc3aa408b806a 0xd40d581a5000e))) (q (q (w 0x8a64da8c828443 0x2b41ea82210116 0xad413c8959007e 0x2734248408b840e) (w 0x17ec24d82c50d12 0x88654485ff12b2 0x69400381b5108d 0x98601a89590356)) (q (w 0x9e63bd80d30f41 0x81c04582610442 0x22417e841b012a 0x2b401f82851aa6) (w 0x22e27485ff1a4a 0x3fc4ca827b059d 0x22404a809301f6 0x247a065c0c10196)))))) (q (q (q (q (q (w 0x1c6c5df4221806a 0x98641d8837108a 0x982153ca8f1029 0xa1420784310602) (w 0x126c04580cb015a 0x13a41cc85ff0bf6 0x17c42da84308117 0x1e2065c33d0666)) (q (w 0x17c42188519012a 0x354c20784cb180e 0x3a3c0658b6505fe 0x17fc27483790116) (w 0x22e31382c080f3 0x32e310862311e1 0x2262130c035009a 0x2b44ca43158c46))) (q (q (w 0xe365f18a628657 0x15c437e872f0b1e 0x105e0568d24880f 0x1e603c84bd0bfe) (w 0x1f7a234c991177d 0x132e5df848b806a 0x13363c380d30f59 0x149653184690e5d)) (q (w 0x11f22dac24b1269 0x11f662c8c530bde 0x136230cc6c3177d 0xd4633461d9326) (w 0xe361c68a948d13 0x6ac04a862d1025 0x117442588fb10ea 0x116c5b2845f04f2)))) (q (q (q (w 0x1a3601a85ff1082 0x1a3c58a809512b1 0x95c34684910e76 0x212c3bd82790f42) (w 0x117422f845b16ca 0x17fc42085fb0936 0x187404489068923 0x10cc24d8491107a)) (q (w 0x17ec422883b00f2 0x17fc4188627106e 0x39942da4491806a 0x1dec31080951026) (w 0x10cc22e845f1096 0x17fc4208b210a52 0x12f22dac0350bf6 0x33bc3fa85b508fa))) (q (q (w 0xd040a681d703a2 0x104c2fd8b2110ea 0x11f62ff884111f6 0x101e3118469080d) (w 0x282459b84eb1a71 0x188c0e781db19e2 0x1d5424687fd006a 0x162c4218407074e)) (q (w 0x9843bd88130496 0x117c22d8b651096 0x2104219849b08ba 0x11a64238623069a) (w 0x11a441e83a3080d 0x20ec24d847d108e 0x12442fd85ff108a 0x20d42ff8079106e))))) (q (q (q (q (w 0x26245b240798bfe 0x11a61ea8e84880f 0x1d8a23ec5d316f5 0x2ce059878901ba) (w 0xd44488b271189 0x162e2a48b588923 0x13a22dac03517e1 0x3a3c31f461d87a2)) (q (w 0x188c313885e8c7f 0x9c424c8d308d1b 0xc942078ba48933 0x1c6e01a89268d3f) (w 0x22ea39dc1c91a61 0x2b6a3efc88f0746 0x1b2c71087fd84de 0xd3458c481198a6))) (q (q (w 0x121601a848490bf 0x141c50449118d7a 0xf4a48ac505020a 0x35c3b043d383a6) (w 0x2cc4858856923f 0x242601a89089217 0x1a82493c0d31a4d 0x249e04989270172)) (q (w 0x278a4adc2af1d19 0x92c3bd49938356 0x26ae1258ee49353 0x21524dac6271e49) (w 0x90c41549f38c4e 0xa544ad8b150f26 0x26364c6895a9453 0x29163b381170ea5)))) (q (q (q (w 0x33ba539c1011f69 0x37d2544c1d903be 0xd45854a8f8016 0x151608f85449547) (w 0xc8619081290a4d 0x33ba4c6c98d14c5 0x2b061698ab38392 0xc92562c16701e5)) (q (w 0x20aa566c40f0826 0x3c7a567c8e3022e 0xd43a14ad18c4a 0x18b601a862c8e87) (w 0x11255dcabb158d 0xd44a840458ca2 0xc9456683f892a3 0x385c61f4ac780f2))) (q (q (w 0xd46824ad996ca 0x108e01a842295b7 0x136226ec03509b9 0xd424344d9806a) (w 0x120e01a8482890f 0x135a26dc03509b5 0xd421344d7806a 0x10a601a8428884f)) (q (w 0x1222212c0350849 0xd44af4489806a 0xe2e01a838a92bf 0x1912502c0351409) (w 0xd45844645806a 0x2b9601a8b0695c7 0x2492574c0351689 0xd430f4925806a))))))) (q (q (q (q (q (w 0x2bae01a8b368c3f 0x1d124a7c035129d 0xd41884745806a 0x2bb601a8c0c8623) (w 0x270a577c0351899 0xd400349c3806a 0x24a601a8928800f 0x24ca4a2c0351289)) (q (w 0xd46464933806a 0x2bde01a8b4a95eb 0x24da57dc0351ab5 0xd459d4937806a) (w 0x1cfe01a873e960f 0x3a5a584c0351729 0xd47404b0b806a 0x2c9e01a8e709637))) (q (q (w 0x16ba3f7c0350fdd 0xd478845af806a 0x2cde01a8b8a9657 0xa259dc0351e4d) (w 0xd43804029806a 0x2d1601a8faa8e03 0x36025a3c0351fa1 0xd40c24b4b806a)) (q (w 0x276e01a89da830b 0x24d25acc0351a3d 0xd459c4935806a 0x137e01a84de9673) (w 0x1322aac0350aa9 0xd403a404d806a 0x2d7601a8c0480eb 0x10825b0c03517a1)))) (q (q (q (w 0xd40f94421806a 0x2d8e01a8f2c83e7 0x2f6201ac0351889 0x30025b5cde50a7a) (w 0xf0c2cf839306ee 0x236c6d0897c96eb 0xf0c27383c3110e 0x2e242368c749713)) (q (w 0x744737880e9713 0x13a4273887503c2 0x2e243138861110e 0x2e3e0d280069717) (w 0x32a25cac5490cf1 0x29d46724b9d84d6 0x74455c8e6905a2 0x189c430805b000e))) (q (q (w 0x186c5c583d50eda 0x109a5c4cb891136 0x189c4294b8b8d6a 0xe4c6408692974b) (w 0x189c42d46938786 0x98c0eb82d29787 0x2f360fa8f9c9793 0x17cc2a48bc90d72)) (q (w 0x2f262fe85dd04c6 0x17ec0a28c9b0b79 0x139a5e8c45d0bfa 0x2f4410785f31246) (w 0x17ec0a28bc90bfe 0x388408680a2841f 0x9ac273816d0786 0x83c29e8de51f6e))))) (q (q (q (q (w 0x2b22107c5fb08ba 0x2162491c2e50a0a 0x189c42748598c4e 0x2f6638b839297a3) (w 0x83c42c8bd118c5 0x1d5c1c989ce841f 0x7340ef87170e92 0x34045e88cf31592)) (q (w 0x7740868c6283bf 0x2a820efcd0103be 0x3e245e88ac9142a 0x142c2fd862703be) (w 0x83c2f685eb0ba6 0x189c42841df89ca 0x2e2460e81de841f 0xe4c0048aaa83bf))) (q (q (w 0x17fc41845ed97fa 0x168a3a4c6271712 0x273e08081490b06 0x2856553846d1311) (w 0x103c0a280f50b79 0x354c1428ba916f6 0x17fc2fd81df0e92 0x2aae3a485d51712)) (q (w 0x4342808b650509 0x3a3c5558e210e9e 0x1d247638989172a 0x2e242fe8b8903be) (w 0x267410886b89557 0xa8c0864be3859e 0xb3c0eb8be316ca 0x5142f585ef05a6)))) (w 0x32047348bd51642 0x2e243a485fb0bfe 0x77c55584e108da 0xefcb890bfa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,11677450286),(5,1026919682631073927),(7,1026919682631073931),(9,79174099320848),(15,109962371203209),(16,109412682498185),(20,869295341987176495),(21,25577393810344079191474197003519500691723604140049),(22,123708951314577),(23,7822338328240803946633),(26,316941969902793790644325793824),(34,589385676723157839923478653743176161042438),(35,85837127663781805736271891),(36,14429921343),(38,136352395354240),(57,916177787583101432530488442964),(58,74961887142613322904313953),(59,1117005966950203439),(60,1094496220117393614),(61,381132868086438622484051445136945460682762),(62,8117414168678488023180),(63,1040438178900009098),(65,8154433764214355206280),(69,11806208975238779568160),(70,123616834470152191827386402),(71,8043645193034236928064),(79,1035945575932059782),(80,1121522214183026840),(81,616566985868164853188513087682),(89,1008889889078911009),(90,36574249204352136027537437),(101,16644964481),(102,1035945575462789254),(103,1013427026764472460),(115,9262120995),(118,1378131176279400466),(120,106663836205190),(121,106664104640646),(122,106115355820211),(123,15234842758),(124,14905419600110310195234),(125,106663970422918),(126,106664238858374),(127,106664775729286),(134,107214464712872),(140,10846928735012546469894),(145,8855401009271242760281),(146,8633913996643820191879),(150,8523413684433464967302),(151,1035923583082487942),(152,1035927981128999046),(153,15772336214),(162,15705358563),(163,74962330121229603585056975),(173,30225064158939170161885194),(174,747805852612919969107342098470),(182,132506721984685),(183,1053937981860438154),(184,1053944578930204810),(185,1053944579064422538),(186,1085473625350701102),(191,25942769225122153660684405521167855167062856171549),(192,517250467720795867750913541548476402827330),(194,103371644061172647422779471),(196,53199193202684586743701638),(205,122407908650548009959440401),(209,74962293200719305290145964),(216,13577348635934796931113),(221,12322906976431257542726),(222,96718788228417418722279441),(229,96218610188433),(239,1121528813466951794),(247,8855139796093801996316),(248,1378164161628233746),(249,74962256289190918019350625),(252,102266796671155),(253,133053390684339),(259,1116992773347090489),(263,113262583619662),(267,128655344107691),(272,27717009470),(276,702645114417717281),(281,8892199940522748813480),(296,8560329705974666903686),(300,7600761199081552584785),(304,136355549552823),(314,1121523315305160857),(316,837755302798958625),(318,1116994424628682904),(319,9150458864453045796998),(321,9150598488137800417432),(322,1013429777423040668),(323,129205569708205),(339,9150449851754151936057),(340,616566985831122729758635704488),(345,1080987068824666158),(347,864793941785714721),(356,74962256293718160435437736),(362,837753103239094305),(372,8634085150470546735193),(373,2434136767347830231678982132613144),(387,12483747997),(390,963872585040011353),(391,247614002861602096447494873094),(392,827042477460455760500823244872),(393,13208413748962376736809),(394,131955220815950),(395,8412728721340657844359),(398,106115154387089),(400,1040455773166362759),(401,73450914556265487358607560),(402,69521204589670402503540930),(403,68917073707744516361486534),(405,105563653455936),(406,891425031574052344718489354278),(411,132506856317129),(412,1121528813870252208),(413,136905439715529),(417,977395481838755980),(418,1049431081818857606),(421,72846193360509346443305154),(423,2028466291749516073564784185065478),(427,1914089222441615402),(428,129207314809039),(431,1053962173263995018),(433,1630361895557636173),(435,109412029908202684592807978),(436,1116992769656299574),(440,1053944579802652841),(453,1504246261309063238),(454,114861530536284879497953360),(479,1121528814205788361),(480,8412670175645416308881),(486,8892357580805304238225),(489,1085494517279613073),(497,14698365062),(500,19109680895795185690677187267669344262),(501,864776900026572833),(502,132504104665233),(505,1094495120404390089),(506,119861130461395),(507,133055269994707),(508,133055538430163),(509,133055538446547),(514,517250467801930458530140274575428035346498),(515,72846193360510446021918877),(520,114363102224523),(523,14429929629),(526,7895909108658951888924),(528,103372086837123639960862807),(529,1540279456911474758),(530,188022394642514),(531,188022394642502),(532,188022327492678),(533,7121280980949899911313),(539,122408203798455938494070850),(544,136902151209143),(553,75264524556531677361733805),(556,1878064824006098994),(561,133053457416306),(562,297140974714950986839901093940),(564,8892362091551756247087),(569,9187568539678377894089),(570,6494010602255776055430),(571,58337533795941579737931910),(573,819754099772031030),(574,9187573055923462799541),(576,9150598488137800474776),(577,1558296054712647754),(578,190221686366290),(579,190221686366282),(580,190221619183690),(581,23287824446),(582,74960522097089058780184728),(583,16242155731),(584,579423645832091459789945266238),(585,15705284811),(586,1035930172567969831),(588,136903694753961),(606,123160135155868),(607,1121523863249158325),(609,522470889196339260),(610,1540284404713799705),(611,12987052816778052313120),(612,117660294398038),(613,4722848418613416288318),(614,8043483061248158343201),(619,12987084341976316444752),(620,12987084341976316444704),(621,12987084341976316379168),(622,12987084341976047943712),(623,22952984643),(631,194620672491619),(632,194621209362531),(633,222109000089699),(635,134706416484532),(636,16242229475),(637,16242262243),(640,1094498969097773234),(653,128103306305670),(658,4169446096402129739836),(663,2454431560583041301546289728946210),(667,13282160193960348811304),(668,13282196222757367775272),(669,13282196226605859799080),(671,487304290122605574901487157182466651111458),(674,1121523314097250473),(677,1117024664621465768),(678,1080992019110232232),(679,1117020816129196200),(680,119859250954333),(682,1032480682670397415287270629458),(683,129204361674891),(691,75264524646595972656660652),(701,869298644347723830),(704,9187564032778806075537),(705,130307833176236),(706,131957301805228),(709,1121528812863414441),(713,9187577559523492823249),(718,614091406360526741946252124216),(727,4722645732437975711782),(730,316946806159479076621206020156),(731,5756068774016036118561),(737,136902151209113),(743,13724918087124272185396),(746,132504104575133),(748,136355079839911),(749,136355885252797),(751,7708226811946639649682388093968432),(758,579425459774628592790428836040),(780,1932103070188789839),(782,123709555286161),(783,28992077886),(790,544971292731113504),(793,113643491624268673533354039),(794,14351864145614343323654),(795,9150454359204419666040),(796,14942159955973048975366),(797,14315123789751604543522),(798,15089887040847405711394),(799,9187577558973267247304),(800,114363102445643),(801,3547439),(802,38689611138769253854429244),(803,3514641),(805,616566683415326501548989210824),(806,3547417),(807,3514653),(808,3547421),(809,3350817),(810,2271889873848535090615370251567138),(811,1085497267669303441),(812,3187043),(813,3186987),(814,38689205310397983312445510),(816,3350823),(817,3219763),(818,3350827),(821,3481903),(822,8412584591307429970059),(823,8523364149786171228294),(824,3285347),(826,9039931538342447481026),(827,8412728724089973891266),(828,1121523865061171369),(831,3547447),(832,3350845),(833,3318087),(834,9262121061),(836,436899747295903776),(837,8412728727938197422274),(838,16107700353),(839,3547457),(840,14942313105852063088706),(841,9187564039927309738191),(842,126453099315302),(843,133050169081970),(844,15052993570294320398402),(845,299616551934855015680385949713),(846,131950657454192),(847,4665518777508030118012423333544130),(848,85771169087516),(849,1013422628717961364),(851,3481935),(852,3514703),(853,3187027),(854,105565666721856),(856,3449175),(858,3514711),(860,9003105606939157668018),(861,9003002018100078502036),(862,3416411),(863,1117010367815549017),(865,3514715),(867,128652122570858),(869,106114617548957),(870,614090803336724210853124178064),(871,13577853047339735670832),(872,1080969473349263407),(873,15369060486),(875,436899197540089888),(876,100949254004974105169363023),(879,34156102421720198575005713),(880,35063091988392191936053318),(881,3449191),(882,1026942225639629000),(884,264950301641537240492568870991),(887,2292179712603247737977171568050193),(888,3416427),(889,3481963),(891,1085494518957662409),(892,12550848575),(893,100616992014382),(895,8929061902373466005673),(896,5030636817228663644870905034162232),(897,1008923976758403161),(898,128657961648335),(899,127005338452103),(900,3383667),(901,1711471770840498284),(902,3449203),(904,12282052632),(907,1085496168627699915),(908,15053083660431359901748),(909,4722803382616404246560),(912,36574249208859034189791288),(913,127008023109834),(915,8620323697196720809646022338150434),(917,132504104689837),(918,74962293200719307437859016),(920,9187564043225576104141),(921,13208386729564038815782),(924,8412728721890614984857),(925,136902151102633),(926,130306088231117),(927,544998783004950588),(928,123709823844433),(929,28186771518),(930,28455206974),(931,1950092727270432806),(932,9187564039925497077874),(935,1026919683100868776),(936,262473513392650549699564290058),(954,83572145831960),(973,15101198429),(974,864791193677455376),(991,13020520582),(992,1058460275534569670),(994,102816552108086),(996,100617059385479),(997,1013423729169449105),(998,9187347847351838892209),(999,106114617491601),(1000,113258959781966),(1002,963869287847886934),(1004,119856029548634),(1005,123154564431968),(1006,118211661660367),(1007,8855419053355559501905),(1009,38689574245281106435366974),(1010,7600743172038122463310),(1011,284383374390356128959444418741978210379772631227629602),(1013,8486331036855090684078),(1015,508965587134169136),(1016,136348703965304),(1021,9187568541327712329912),(1022,106114617516185),(1025,8486321992267675230262),(1026,70730204169238078947467402),(1027,869293696008462448),(1028,299616854756740847033538379810),(1029,11812593707),(1030,6494028618853308776584),(1032,1022423230030520473),(1068,15369502849),(1071,13355951674954057736271),(1079,1876187),(1082,8892326058356624605360),(1146,1085496168560730313),(1147,100949475365906288218857546),(1148,196819561537603),(1149,1026942225639678146),(1150,13893189713),(1151,13893189833),(1152,123155839500384),(1153,2941231),(1154,9150621011627119288416),(1155,864793393237860385),(1156,4722659250934311682080),(1157,1008911879848984609),(1158,3449209),(1159,299615645461891771489036132384),(1160,229254349152338),(1161,1089998118651879599),(1162,127008962429102),(1163,119859250954375),(1164,105565331505215),(1165,8892357580805304344770),(1166,8486466157489234174016),(1167,8043428983966091452445),(1168,316949223900415307494430392345),(1169,1085492319867273425),(1170,4722911482202137542712),(1171,7932942210597533524001),(1172,4722803380417380991008),(1173,8892357587952868016281),(1174,12885999680),(1175,15033958529),(1176,3481959),(1177,38689869460746876463071270),(1178,4722911475605067776056),(1179,4464634545523806371902),(1180,15200693644017212915768),(1181,596757225045801650684908077250),(1182,74962256293719262832951494),(1183,8412692695292820635842),(1184,113813212455110),(1185,118207701663768),(1186,508965588744929342),(1187,129205167055014),(1188,91277699689437103546294314),(1189,13893156945),(1190,11806425149669892284448),(1191,28723642430),(1192,576494840922431538),(1193,13960339527),(1194,1085495067505270953),(1195,9187505475537685807239),(1196,102266795728959),(1197,96718788444595699669393440),(1198,105565599940671),(1199,8356652372349728709480075435048992),(1200,106664641511558),(1201,74962366951659658565591218),(1202,13087727702),(1203,16443195571),(1204,15906381997),(1205,869295894897729693),(1206,1040437629077020841),(1207,132502896615594),(1208,132506923163821),(1209,1085497268139466959),(1210,14315123807345938333762),(1211,9187491964736656015496),(1212,123709018415257),(1213,102816619544622),(1214,132506252411087),(1215,117657006293078),(1216,8892389116998885998797),(1217,3514721),(1218,1121520015226888345),(1219,132504104657065),(1220,132506252411081),(1221,3449143),(1222,316946806159479062326078201888),(1223,972895731106586825),(1224,3383643),(1225,127005875363889),(1226,105562378387520),(1227,12483379334),(1228,12483534982),(1229,851282596235452572),(1230,869296995013394588),(1231,8302030249097497796802),(1232,1040449725382910154),(1233,131957301846209),(1234,1396217593471623206),(1235,1085491219147604166),(1236,837753101695262775),(1237,93696215596104448922214425),(1238,837748703111946289),(1239,7822338331541016494214),(1240,13893157003),(1241,3383607),(1242,927847086019321903),(1243,8486344547104015343750),(1244,940906974040105969258225909825),(1245,3383639),(1246,3088727),(1247,75264524470952838343073969),(1248,100064820248630),(1249,5050916748227246654317405447618592),(1250,106115154485405),(1251,9150548936445525671993),(1252,9150593984536427307062),(1253,2892119),(1254,3416445),(1255,72846414752964527391187113),(1256,7896075762191498395694),(1257,1085494518890553551),(1258,13872496542762679066649),(1259,69823804979453883109982342),(1260,12550455386),(1261,12987084341976047550493),(1262,557138306461838821665126088838),(1263,1085473625686343855),(1264,106115422937269),(1265,127005875372207),(1266,8929093428670369226921),(1267,4464639043075850993704),(1268,4243165518152533098566),(1269,14698365111),(1270,16644571265),(1271,127008023118031),(1272,75264524655623515695136942),(1273,119859653386330),(1274,9187528005075795230806),(1275,16644833409),(1276,2941271),(1277,127005875364010),(1278,1121528813870399686),(1279,15101190349),(1280,132504104698029),(1281,8929260079443331440723),(1282,292768063861030941),(1283,8929206021953145167936),(1284,8560329705972183711912),(1285,1053928081825734717),(1286,15503745190),(1287,13208413754460270542886),(1288,864786795228872767),(1289,8634085096041432768608),(1290,75264524628598619060789442),(1291,74962293200719305290121384),(1292,1053944579265749130),(1293,16711983288),(1294,316947410622438421332469669935),(1295,3481969),(1296,1085497268072095913),(1297,123159933321309),(1298,113811198656646),(1299,3383659),(1300,53173988060357629520737056656881614877),(1301,96718788228417968880746513),(1302,29319845722928921511976992),(1303,8892384587557446713513),(1304,133606837706953),(1305,35062243262501873290510368),(1306,13960339595),(1307,12953542840),(1308,851282596570955932),(1309,299615645461891783585207672888),(1310,129206576603341),(1311,940907577912458742044503670844),(1312,8486466127797655748697),(1313,1080980472493310064),(1314,8486322008206566809616),(1315,1711434386572542012),(1316,2170465435547780508135207559380998),(1317,190222021910602),(1318,3416435),(1319,3088755),(1320,4169446096401391386672),(1321,13960339591),(1322,1666398390298755122),(1323,14564311239),(1324,1116976274834137143),(1325,13577312602188029632529),(1326,132506252288153),(1327,8892199940523017183388),(1328,8634058125027982229642),(1329,1711429987989159996),(1330,13208332681418425950255),(1331,1117015867253014617),(1332,1616826354845016102),(1333,1711498159119564860),(1334,129207314800838),(1335,111225640025575111036100625),(1336,1116999922856960055),(1337,1085496168560328873),(1338,12685009069),(1339,11745444009),(1340,132505044328583),(1341,1121529363625943209),(1342,1013428676367556761),(1343,108208048306936699987705926),(1344,128657558388842),(1345,1085491220020134095),(1346,1657386792259428429),(1347,136905572950073),(1348,1085469776858718353),(1349,1540294300586934359),(1350,120409409241152),(1351,8412589094907057373352),(1352,127007553347785),(1353,74962293209726508034818248),(1354,1657386792460615728),(1355,75264524651099022461124785),(1356,74962256293708266441556106),(1357,8892357587952868188354),(1358,11812593803),(1359,8412728726839155589314),(1360,9187505493132019597506),(1361,576511335945879614),(1362,616567288431679170618871972040),(1363,8412728729038447247554),(1364,113643749955257344492765209),(1366,12953518129),(1367,136903694680169),(1368,1695939),(1369,7121280980950504038572),(1370,136353871380600),(1371,74960522092585459152969880),(1372,12953493680),(1373,614090802156015483349516877968),(1374,62871522186868501603516555),(1375,16617195862012337906097615151594356742),(1376,7121280983149728620716),(1377,15101239507),(1378,873801143792525446),(1379,569519219266561946583702241474),(1380,8892357587952331268290),(1381,1121529363693240532),(1382,69521389057112788866498754),(1383,8855473083357954695207),(1384,16107962497),(1385,15101264077),(1386,1117016417008984216),(1387,100617260679225),(1388,4908915121298927836564649309388957),(1389,316949224343182217754622492704),(1390,12953518253),(1391,15101296841),(1392,1860049874130239575),(1393,4722803382616941117472),(1394,544998782736515128),(1395,131953945788528),(1396,4722911452513108901913),(1397,27918336062),(1398,38690090862199362336251929),(1399,1504253408134668358),(1400,1080943082922958895),(1401,12550455324),(1402,4722888963654916128830),(1403,3579082729848245305369),(1404,1121523865061171383),(1405,436884901674221593),(1406,616566985868164851538708725954),(1407,9187564043226314367183),(1408,12483346460),(1409,136905573990569),(1410,123709823754385),(1411,576524531226345534),(1412,34155991763778151360233489),(1413,4169446089253357748241),(1414,127007486197895),(1415,436899197137535038),(1416,12987016787981838319633),(1417,111225344855148633803726895),(1418,11806208975238510936093),(1419,299615645683329272013247643682),(1420,1630365194696540234),(1421,4464548963385447268384),(1422,8412728726838417309849),(1423,62480206769714182103696266515259326489),(1424,8892384613399460028624),(1425,316947410253454002462005059616),(1426,11806461178467313950752),(1427,4464548965584470523936),(1428,127007553347719),(1429,4161151015),(1430,1085494518957400233),(1431,297137347494716228791800496162),(1432,30225396227355194209665034),(1433,106115221495953),(1434,1035925232752582790),(1435,4464621008333423632416),(1436,4722803380416172785693),(1437,4169256928723025125408),(1438,75264044999737504878420162),(1439,869297544768921628),(1440,12618090910408166268998),(1441,132506252337354),(1442,38690090848697359949873208),(1443,4722888962556008562750),(1444,118761685926023),(1445,316949224232528777658908663870),(1446,13872784779737511657576),(1447,15200693644017212915800),(1448,1085496168627699916),(1449,100614642303000),(1450,15101296729),(1451,118203473354823),(1452,7140022264638931450027757563289632),(1453,7017998479299053705295269300813830),(1454,4722659247634904252433),(1455,8486331036855090659496),(1456,104580717454789901032243264),(1457,38689795628726339617931296),(1458,8412728729037172129949),(1459,13208413754460270772294),(1460,3039575),(1461,9187568552323835166900),(1462,8744783628215627874498),(1463,1121530463137489065),(1464,824257149912080554),(1465,8929264587446643253417),(1466,4888640139939974774716667598012592),(1467,70126220951341723301773506),(1468,1040455772629491847),(1469,1121530463808970968),(1470,129206576603275),(1471,13892198475),(1472,71032804631083553853604034),(1473,15101263965),(1474,1080992019110232231),(1475,75264561576132708304060583),(1477,235851150450758),(1478,72846451628433328431497410),(1479,96768432259118),(1480,1121530461929537689),(1481,123709823770769),(1482,1121528812863496361),(1483,105565667115071),(1484,15101239504),(1485,106664910217354),(1486,1121515068766822581),(1487,12987016787981905813536),(1488,1040450275608510671),(1489,1121528814205984976),(1490,117660630130774),(1491,96718234826095207838384153),(1492,1121530462130938039),(1493,124526480408516941180502096),(1494,15089887047995372142626),(1495,15101263953),(1496,106115154444463),(1497,74962256293719262832951367),(1498,9187573055923462799573),(1499,15235211402),(1500,106114483200145),(1501,132506252443855),(1502,106115490054193),(1503,1558304301117038671),(1504,119857237205085),(1505,126456723152998),(1506,1666398390298886226),(1507,123708816728209),(1508,616567893005318980871837458615),(1509,35063018219417648874618928),(1510,73449032767664997121982584),(1511,1585320400987529296),(1512,13087801473),(1513,127000640020519),(1514,75264524655623515829674192),(1515,36574286174413571739844664),(1516,1085496168627699919),(1517,106115422945461),(1518,136904298832025),(1519,9187573055923462873301),(1520,12953452605),(1522,1008923428546789520),(1523,7708107969702388421632010448445472),(1524,963870387493060671),(1525,136351992299640),(1526,132503433502889),(1527,12953550905),(1529,284758551638698843234070356047),(1530,38689205305894383349137437),(1531,316947410474810426097557692478),(1532,132502896590993),(1533,118761684885575),(1534,8486466158589753491590),(1535,1035927981598785670),(1537,8855306451275415355536),(1540,279807395206457740615961870370),(1541,1121529912375042229),(1543,1666466560019808338),(1544,13960339651),(1545,12953518141),(1546,136903694680181),(1547,136903694131257),(1548,936852638154465425),(1549,14497276099),(1553,66498742345067553988214924),(1554,4169401060405654708286),(1555,7627077366491404415415201427030088),(1556,109413152407687),(1557,2819502548305685706285523610517510),(1558,1053944579131490442),(1559,75264561576121164908560528),(1560,616566986015765833424005963970),(1561,96717644530288698296041497),(1562,9187564044322335940742),(1563,113652604392412726822567977),(1564,132502896558225),(1565,14020102020550821240924),(1566,1044962122311000233),(1568,132505110683753),(1569,1053962173465280650),(1571,132504104698001),(1572,106114684625049),(1573,1085481872358776937),(1575,106114214731921),(1576,106115490029721),(1577,106115020071065),(1578,14020070494803673833564),(1579,75264561576132708304052391),(1580,106115221594269),(1582,12550791334),(1583,124524082079557739037982752),(1584,8412728728487684751513),(1585,8892357587952868163778),(1586,103367400792108542938767439),(1588,1657386792259280973),(1589,7464226349788575595481029014847522),(1590,41376846315334957961766277215939657873),(1591,1089990971021205705),(1592,1121502422705299632),(1593,9187505488733838868674),(1594,1121529364297220297),(1596,9187505488733100589209),(1597,136902151110809),(1598,9187568547375831818456),(1599,75264561580636860640370904),(1600,16175112400),(1602,74962256293699468737462406),(1603,1049465169229701254),(1604,299616249518869624741316263965),(1605,1612416766616059942),(1608,134706416484541),(1609,1040428282691272873),(1612,1711489363026477116),(1613,119861331804371),(1614,1558304301452582991),(1615,7121294495598012334134),(1616,869297544769175725),(1617,9187573052624927908041),(1618,1035947225669755014),(1619,1044962122311327951),(1621,12214911030),(1622,15101198425),(1623,12214255640),(1624,869296444452053046),(1625,7195099482442733838508),(1627,918831641232777354),(1628,67707557569739948162424879),(1630,128655344132262),(1631,106664373076102),(1632,38688024552122086167150617),(1635,1040455773166624934),(1636,14697971846),(1637,8302012232500166361208),(1638,1080966174814380079),(1639,15369437304),(1641,1008885487811289135),(1643,12282052694),(1644,13577744960948678787120),(1645,117659959230603),(1646,873799495061913738),(1647,111225898279992691517685777),(1648,1121528813870399654),(1649,1657386792527921232),(1650,1089970077414260850),(1651,8412728726288862822557),(1652,8412584591307564245127),(1653,68915929924028158407221423),(1654,70729134154481968390389898),(1655,102266662387880),(1657,864790096045736000),(1658,103915661418669),(1659,7158129430352400302214),(1660,106114684674221),(1661,8412526042313250930856),(1663,130307833077932),(1664,1085496168627437740),(1665,1080977169931051089),(1667,8523413693231168536710),(1669,121510666248348),(1671,12416573609),(1672,14020034461607198728221),(1673,123157852766304),(1674,15033483360),(1675,12416393279),(1676,4243165518152600313919),(1681,105565600006207),(1682,14429929610),(1684,1008908581582119003),(1685,102266796621887),(1686,123709689503900),(1687,129205167054983),(1688,136902151110825),(1689,15100256345),(1691,127005405601927),(1693,1044962120163614886),(1694,8412728724089973784721),(1695,11812593799),(1696,1062978720112394410),(1697,9187577558973266985127),(1699,111225640025577860217970735),(1701,1121520015294005401),(1702,1121528814205984944),(1706,1117024664621359272),(1707,131957033476281),(1708,1121502422369714342),(1710,1116994972370542679),(1711,9150548930945954291766),(1712,1117024664621293736),(1713,9150269683578593550423),(1714,873799495061684358),(1716,1008923974476701785),(1717,1117015867252736089),(1719,10268786742),(1721,106115154436265),(1722,1121528814071316649),(1723,8597218681173656813736),(1724,1080981022584717456),(1725,132506721837229),(1726,120409543729286),(1727,1103483076057931942),(1730,8929233021562488823895),(1732,129204428857517),(1733,129204428857483),(1737,15637799081),(1738,70730646931632093517660294),(1740,9187532497135450030186),(1743,963875885588070463),(1745,8892199938323725557814),(1746,7121262966551994310710),(1747,68917073743778261719703746),(1748,8412728725739174199490),(1749,4624946526731039330177480918401192),(1750,1085473625283616831),(1751,14161338506),(1752,14631510227),(1753,136904768495797),(1754,74960522106096258035064984),(1755,914332990817296550),(1756,128106460790951),(1758,616567892451844588970341572791),(1759,8412539555311223431340),(1761,886401642303803698614343491631),(1764,16175112368),(1765,103916131229862),(1766,136902151168176),(1767,75264635363083714307678375),(1768,8412526040113757872262),(1769,105565398319168),(1770,7084252339176946802713),(1772,15100256337),(1773,8412728726838685819080),(1774,14020034461607131578397),(1778,1121530463808970936),(1780,873799495061987466),(1781,106664910250122),(1782,8265069165717538734161),(1783,1089995916138823819),(1785,9150639029324163661929),(1787,1026926829993599151),(1790,1116991675178483832),(1792,1058472370632253579),(1793,932346290217803914),(1794,16309338339),(1796,1089988765688963158),(1797,13355924648408021327914),(1798,106115490046133),(1800,68915893012529460567990440),(1801,13651113095330339184727),(1803,68917073748281861346967709),(1805,122105197404640455812202525),(1806,136355684065397),(1807,9150675030637351862389),(1808,124806650757288),(1810,869297544769167533),(1813,1089990967061004381),(1815,30225912776724953459679272),(1817,113643749955257346237980728),(1818,114363102191751),(1819,123708548259985),(1820,68915893003520062491336849),(1822,12618117945200271351833),(1823,136903225057464),(1824,36574249204354884806606877),(1825,34156102421719648483803153),(1827,1040432681274720431),(1829,1085495068646301872),(1830,128453091209501157257248785),(1833,100065759191064),(1835,1053941280395296874),(1836,136904298914000),(1838,1026919682631098536),(1839,927840490828922958),(1840,8486430115490425069607),(1841,113262181089327),(1843,102264245706799),(1844,136905372475561),(1845,75264524642109965081100456),(1849,599230684468377668925912498208),(1850,67706708771828323725066272),(1851,8265123215511814979677),(1852,1008905284121591904),(1853,5756032745219017154593),(1855,702645114417979425),(1857,810742502202146832),(1859,1035926881885814886),(1860,9150620988537844391975),(1861,1085495067438088337),(1863,16711983320),(1864,106115489980561),(1865,113261912113215),(1866,106115489964177),(1868,14942313113000029519938),(1869,117658281517142),(1870,13208805619304965660710),(1871,15052993577442286829634),(1872,123617129618052973334986786),(1873,931004057450475642616636162104),(1874,7627097173532032967984400132669488),(1875,1914089222441812010),(1878,117660294234140),(1880,1121530462734844057),(1881,123709555335313),(1882,68917073725759463754014865),(1883,8412728714190879137937),(1884,70730646931628243549544618),(1886,810742502202245148),(1887,117653515763736),(1888,616567590700032066023480500418),(1890,554661819300551250128975142929),(1891,1121529912375124149),(1892,136902151151773),(1894,8412728726289198366865),(1895,68917073730263064254103705),(1896,224307486441571),(1897,9187564041576979857602),(1898,8412728728487013326993),(1899,8043744288724418265240),(1900,106114684674217),(1901,9150418326558640300184),(1902,136902151209141),(1904,75263528346772307533168726),(1905,117658280968216),(1907,9187564045425673085073),(1908,8892294519963012218896),(1910,14020102007353124495411),(1911,9187505493131415617730),(1912,9187505493131415535773),(1913,213862125977699),(1914,549957784193497929607120731413282958934050),(1915,132506252443793),(1916,963849490866495535),(1918,9187505493130475708561),(1919,9187505493132220842129),(1920,75264524628598619060584605),(1924,1117012562409168989),(1925,72846414752945833545949355),(1930,96218878656657),(1931,927827290380312637),(1932,108202661326189092844003375),(1933,1121528813870096557),(1937,6715299469142836846608),(1940,12618550336945597931607),(1943,8412544060560386654376),(1945,8265136755452319170704),(1950,1693423836756484184),(1951,1121528813870317752),(1952,15571148995),(1953,6490965331540221142416543847931936),(1954,2028481148842970340628111674376226),(1956,127006680727726),(1961,1121529912375025817),(1962,13208332681419566997542),(1964,1121515067156136117),(1965,74960116241692341310070841),(1967,1080962878159519856),(1968,1085496168627544240),(1969,1053962166686457949),(1970,9187573055923462537397),(1971,1121529913448792245),(1974,1026919682966642856),(1975,108203104088588605979025455),(1977,931005871798895159291025457208),(1978,1080963428250927248),(1979,12215238719),(1980,106115422855313),(1981,981883686357368922),(1983,1116994972370608217),(1984,54408008319310178454085665),(1988,1085495066498629805),(1990,136902151053457),(1992,981868288160800792),(1993,8043465042452072341537),(1996,8929075414271926919334),(1997,940909392186893088302765359164),(1998,6789212565475876470904),(2003,1010193227901060130431339872281),(2004,1026919682631073959),(2006,1026940026280861894),(2007,8523422702080295076047),(2009,1008926175781945437),(2011,1085496168560468137),(2012,616567288468572639522555617454),(2016,1121531010343166133),(2020,616567288431679147526644490420),(2021,599232499111769452597506064552),(2025,1040455771018895529),(2027,96766755168392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577494 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa45af82111f95 0x17ae55384e28553 0x2aae138826b19f5 0x9ac5c4c6231ebd) (w 0x12dc56c4be384e2 0x111c226869895b3 0x300610c827697e3 0x192e1de864b0ced)) (q (w 0x256c0d589e3000d 0x35fc2fa4c058586 0x6346724c0784ba 0x98c18e844105a6) (w 0x307643a84e8981b 0x1bf426d836b0b1d 0x16321b5c3a90d92 0x127c26d4c1f955e))) (q (q (w 0x5ac4fd449f8736 0x30fe0a486fe9843 0x311612e8d7f1bc9 0x3a7c31e8bad17cd) (w 0x2e8c0c8833897cf 0x31362bf8d4c8323 0x1a5a597c13f165d 0x260c26b4c5b815a)) (q (w 0x319e315843d129e 0x212263bc0850d2d 0x2e44244c83815e 0x1e54647cc77191b) (w 0x325664187bb01aa 0x121a64bc301084d 0x77443a434f869e 0x2be657c804c9953)))) (q (q (q (w 0x212265ac6f91091 0xe344758cbb8c06 0x32d411086fd0e5e 0xf2c1cc8dbd1987) (w 0x34f427284190936 0x1eec068876d110e 0x232446d87951906 0xc2c1a74cc5992a)) (q (w 0xd3e21384250606 0x126c662804d1985 0x3254464839909ca 0xa3c05e8a3e9987) (w 0x163c0d582d1091a 0x14d429985cd1812 0x24d449286fd0e5e 0x320c3f688850442))) (q (q (w 0x134416824b196a 0x10cc23388f30f2a 0xe6469e83fd1986 0x3254464888711b6) (w 0x320c3dd80d10eda 0xe742c74a3f8f2a 0xb4407c81ab0d22 0x302430b828f0532)) (q (w 0x14d429985cd0b96 0x24d449286fd0e5e 0x20b465a824b0442 0x221446c88f3009a) (w 0xa744244cc38fda 0xd3a662c26b059e 0x32d44a786b50d86 0x12d445e8cc5181a))))) (q (q (q (q (w 0x330c22e8aa1115a 0x13a427384330936 0x236444388db147e 0x1db464a88c90fda) (w 0x320c3ca87bb01a2 0x336c54c434f9136 0x92c5a288e51f5e 0x23cc026882d196a)) (q (w 0x161c3ca888711b6 0x2e4c5cc8c6d0866 0x188c1a783c51d66 0x3254464888711b6) (w 0x320c3dd80d10eda 0x3064672434f8f2a 0x311c55c84e91952 0x23bc0f083d51dee))) (q (q (w 0x1eec068876d069e 0x232444387951906 0x2144ee434f992a 0xd3e647834e947f) (w 0x139a606c2210e5d 0x8841cc872f1932 0x1eea636c7ef0ae2 0x8843434c839906)) (q (w 0x1e540698c82992b 0xd3e1a78861191e 0x1b259dc2af1675 0xa544ad4c839a7a) (w 0x330e0be863c9933 0xb1416081371759 0x1ab604886ac826f 0x38f42e089bd1551)))) (q (q (q (w 0x33164dd8426937b 0x20c435686f91061 0x334609385268d5b 0x56a554c5c11551) (w 0x2a8a0bdc17b0406 0xf94244420387ca 0x14f46188b7a99ab 0x1af43cd848499e3)) (q (w 0x2e041078c650d5e 0x27cc29e83e510b6 0x10cc3a486011862 0x11745d2846708da) (w 0x27b45e88aa10792 0x189c497868d10b2 0x31961e483949703 0xc0463280a31239))) (q (q (w 0x2f4455084330846 0x2e0427d862710b2 0x11745d283e50b4a 0x24bc4f6868d0e92) (w 0xd341c98850923b 0x1abc35e8483068e 0x2a841e4879b123a 0x189c42e885917a2)) (q (w 0x11745d283e51702 0x24bc4f6868d0e92 0x247434589f2923b 0x2f4455083c908da) (w 0x24bc4f6868d10b2 0x216463e8a828793 0x1a343a485a50792 0x27a2345c92f13da)))))) (q (q (q (q (q (w 0xd1c4f9849b0602 0x2a0c5e88393154e 0xf0c1e4874910b2 0x2e943458547125e) (w 0xf0c1ca868d13da 0x20c2345c68d125e 0x13a4497491d8c4e 0x189c42e4a838792)) (q (w 0x1a9648886a48c4f 0x397412e89170261 0x1c6a08971034e 0x1a941c589b5068e) (w 0x2c0c2c985f50b32 0xe6430d860318fa 0x10645b2849b07aa 0x31fc5e183091592))) (q (q (w 0x1a2c10783c90b4a 0x2f4455389f307ca 0x2e9454183cf10b2 0x24bc4f6868d0e92) (w 0x164e49783c909ca 0xc0418489fd1785 0x83c5d289ed0d1a 0xf544da46a58d16)) (q (w 0x2a0c345892f0d1a 0x343c6bd8a8e92e3 0x175c30d8971000e 0x2b244f683c90be2) (w 0x21645e8868d1506 0x181448e4971925e 0x1aa40dd891d93e6 0x25c429485110dce)))) (q (q (q (w 0x13b43528399041e 0x169427d8afd1786 0x2f443458a83079e 0x1a343a485930c4e) (w 0x2472107c92f13da 0x14a42df86e107ca 0x13b410785f70bea 0xf243528afd1786)) (q (w 0x2f441e7868b174a 0x1d242d284fb1506 0x189c49789ed0d1a 0x31fc566420f8b26) (w 0x2f441e18ac91536 0x16941078c7510b2 0x27b41e4892f0e92 0xf2449784e90d1a))) (q (q (w 0xf263618484841f 0x10921dfc3bf1719 0xf3e08b851313f2 0x3d022c9c009013d) (w 0x81c15346278a7a 0xa9e24d8482840f 0x1aba345cd3d09cd 0x1a96214868d9222)) (q (w 0x2dda373cc1b10d5 0x216629e87499e82 0x88462f49118ece 0x24be1f28484923b) (w 0xb024b8c3e50851 0x246400342c1992a 0x9c0048a609233 0x3745ae49b5986a))))) (q (q (q (q (w 0x27ce11086fc93db 0xccc29049f98b22 0x2cac28949fd96ee 0x2a0e0e0858e94c3) (w 0x10a20b1c1631e29 0x30343094afd8d6a 0x2cae0da891c9607 0x2d6a22cc45915d5)) (q (w 0xf1c2cf4b5b88a2 0x367c05c8cd696ef 0x25144544b81856a 0x22bc2f886030a52) (w 0x126c2ff88ad0e7e 0x2e0414a88ab0832 0x21ac17f8b650f56 0x104c17c82f5114a))) (q (q (w 0x32a42744b818732 0x35445083d51dee 0x1f543d5826f0f0a 0x311c55c82d30542) (w 0x20e443581e11ef2 0x2e9605c897e971b 0x2f4641c8bc3810a 0x1e1261ac0af1071)) (q (w 0x1eac5e8c0d317a2 0x2e365c68853186a 0x3de418e89e10fa9 0xff439349e19072) (w 0xa0c17f87450732 0x21a43e9886b1a5a 0x2b544578629114a 0x7f437c8b8d1156)))) (q (q (q (w 0x9ac1348ab90356 0xa7405e89e1059e 0x1c9e41c80af1072 0x1c9c45080d51d59) (w 0xa7416782690f0a 0x15403347279072 0x3544508ad50172 0x9bc0a787ab0f0a)) (q (w 0x34c416882d30542 0x3de439387d503b6 0x2f44429414f9072 0x30d43d5414f829e) (w 0x1d120a7c14f04df 0x344137435786ae 0x53c3af80850f0a 0x24aa0a7c839174a))) (q (q (w 0x1362137ca5d16ca 0x85425f47278942 0x27861358f66897f 0x2b5614e829f0fa9) (w 0x2e362f88c010bed 0x2c0a5e8c6f30e89 0x16fc581c5710c46 0x30d62ff88389803)) (q (w 0x317e5998ad5059d 0x227a632ccc10f09 0x3e9c26d4c95817a 0x12a4022861e9953) (w 0x227c04287850c46 0x1eac4bf828f026a 0xb3c60180b9017a 0x317c3af8057015e))))))) (q (q (q (q (q (q (w 0x161c43487d31146 0x2f0c63240458ffe 0x83c42981b5029e 0x45c5f48839008a) (w 0x3e6a022c7ff103a 0x22bc57289c71826 0x15e45682210e5e 0x214c53d8c5f1805)) (q (w 0x3bc423887ab1452 0x13a424d843300ae 0x53c435883909ce 0x187c34787ff114a) (w 0x1fbc264405797d2 0xe641e2875f036e 0x2e0476a8784836f 0x317c69e8853174e))) (q (q (w 0x6dc446805b0ebe 0x53c435883900ae 0x1a3c2c388a5103a 0x1144538c350c3e) (w 0x11631187ff17d2 0x6d464c8afb1d7d 0x15e31787ff029e 0x317c3af8ec51d59)) (q (w 0x187c347805710a6 0x20e402288a10c5e 0x1165f4881d029e 0x24743d582431dc5) (w 0x2fa440e814f140a 0x6de3188b2a80af 0x34ec27d81431411 0x6643ff4a298c06)))) (q (q (q (w 0x28a436788a88333 0x11443588390c06 0x188c5f48745143e 0x45c4538c350332) (w 0x187a0ccc7ff103a 0x1d1e40e86cf8e8e 0x188c022823917d2 0x83c11040458332)) (q (w 0xae460f41999b3e 0x15c42fa85bf0c26 0x8e410781331152 0x1cbc37e8853138e) (w 0x2dc3d54b818332 0x1c9c4ed8bc3913e 0x2e0421984711142 0x271c107814f1072))) (q (q (w 0x214c40e82430f0a 0x121a0ccc1990d92 0x6643674b818946 0x66640e820f1b3e) (w 0xb4c0cb89d1059d 0x66402287470472 0x1b3e37c88388333 0x20e431186f90331)) (q (w 0x20e44a380448333 0x22323a3c199021e 0x310c3af81ab1616 0x22a40128e9105a2) (w 0x1b3c05c897f017a 0x304e02288390e8e 0x1140cb89d11a61 0x274641c8c1315aa))))) (q (q (q (q (w 0x12a470485fd113d 0x8843978a630c26 0x15c44e888af0d9e 0xa3c15087ab0c46) (w 0x20e43a388a91826 0x26e424d8ed48543 0x26e2367c8a510d6 0x2bda3a3c7ab095e)) (q (w 0x113426e49b99952 0x6e44dc8be7075e 0x90c57d8137037e 0x1d1c2b88e9b0f0a) (w 0x53c43487d31146 0x83c0cc8587103a 0x154c15088531b3e 0x4de39786c90d0e))) (q (q (w 0x1e141218b151d59 0x367c41c881d029e 0x1b3a3a3c2a110a6 0xa8442985871d36) (w 0x1cbc34385530e8e 0x1eaa367c1371142 0x271c14a83991de2 0x70416282c3152a)) (q (w 0x53c43586cf0ebe 0x214c6cf820f114a 0x228437e86870542 0x367c1078221026e) (w 0x251c45441378542 0x1140cc810f026e 0x53c31640459072 0x4f609e8654826f)))) (q (q (q (w 0x148c29080271749 0x22ac41c88af0a7a 0x18b442942a1808a 0x20740a781ab03a2) (w 0x694291c0451156 0x271c11089388cab 0x2ae4367c5dd1b3e 0x29cc68087d50a52)) (q (w 0x4cc32a815f0a46 0x20e415086211c12 0x68a150c0451156 0x7442ee816902be) (w 0x148e0e881a48347 0x11445588390346 0x340429486ce8347 0x22ac41c816902be))) (q (q (w 0x19560d28621008a 0x214c32a81ab026d 0x4de150881d0346 0x16b437682270659) (w 0x24c43868241175a 0x1d143a1891d1212 0x1f4c45188a909da 0x180c0d1c8a7029e)) (q (w 0x1aa44a7432d8356 0x14a44988a608cab 0x34040d184ed0e8a 0x6940b4815f1152) (w 0x83c6cf8853065a 0x22ac41c88ad103a 0x4dc15088a7008a 0x2aac56a82cc8347)))))) (q (q (q (q (q (w 0x22940b4815f1aea 0xcb60e881a503a2 0x20e409b88af0346 0x20e209bc0451156) (w 0x68e02288ab065a 0x1c6c44683c31141 0x18f434c8399060a 0x15d430485730b3e)) (q (w 0x144c2ad81130ade 0x14a449886f30a22 0x22a468084ed0e8a 0x6940aa816902be) (w 0x21a43e988a31072 0x114455881d029e 0x83c2e385c9114e 0x170445781a31b3e))) (q (q (w 0x1564717855a8227 0x242437982410c16 0x22a42768745123a 0x214c08981ab0c06) (w 0x22bc0d1820f1b3e 0x229c09b85c10b92 0x20740a788a30542 0x44e0cb88ad1072)) (q (w 0x20e4089860309f5 0x4de12589248227 0x15a0d1c2450581 0x12bc5e140578226) (w 0xf54450871b0942 0x114455814f1072 0x3be4089839917d2 0xa8608987ff111a)))) (q (q (q (w 0x32541e184a11141 0x2fa40a788390e36 0xf0c45083990226 0xa8602288ab0542) (w 0x22ba182c05b1dd1 0x8e4135832d9d46 0x144e3ea8ad5059a 0x22bc1668e090e15)) (q (w 0x14a4289854902a2 0x156e70486ce8a27 0x144e2b785950a25 0x1ffc02283051155) (w 0x27d419643058226 0x227c1a6855909da 0x144c65082390c0a 0x16842cf85290ade))) (q (q (w 0x22b402288ab060a 0x1cbc38e88a90542 0x4cc3a286f30442 0x20e4089888d17d2) (w 0x3dbc4fa88ae860b 0x11440e85290ab6 0x1d1449887ff115a 0x15a196c11317d2)) (q (w 0x214c19685a10356 0x22ac09988a9060a 0x2f6402bc2a1008a 0x154c15080451156) (w 0x156a099c8390992 0x4cc29e88af0a52 0x1c72182c0451156 0x2d34167432d8442))))) (q (q (q (q (w 0x2b5470482210e3a 0x44c5f48839060a 0x14f445785410a52 0xc1602288ab0266) (w 0x15c3a289311d39 0x207408b81330a52 0x1ffc1508305114e 0x3b8202bc11317d2)) (q (w 0x22bc3958e6915aa 0x20e402b820f0c42 0xd5a022c0451156 0x17fc0224057869a) (w 0x128438d40459072 0x4ce78581a48227 0x1222150ca0716c1 0x206c41483e5069a))) (q (q (w 0xd5e4168305903e 0x204a264caa709c9 0x10ec34c45138df2 0x195436c4435886a) (w 0x1a1c38e8b1e8a83 0xe841ce86988ab7 0xb3c0a48f6c8aeb 0x272c545459585a2)) (q (w 0x1c6a2e4c43f09ba 0x253a367c625095e 0x1d1e184870b9716 0x1b923e9c5c1160d) (w 0xe4c1ca8335866a 0x220c77880ca8fff 0x2b74107481d91ae 0x22862ff8a2890d7)))) (q (q (q (w 0x1d1c371843314fd 0x229618484ed0e86 0x3aca455c21d1b9d 0x12a43db49398ffe) (w 0x271e5e8855e9373 0x274642582451061 0x160a4fac7ff09cd 0x6d40cf4a07832a)) (q (w 0x11043e682d29453 0x7346494a6184c6 0x28d401f8d7694e7 0x29fe081825d1c06) (w 0x20f43bd85c91091 0x156443e45c99076 0x153256ac2d905ba 0x17cc0818af78682))) (q (q (w 0x15f41df4b1f9f92 0x23bc0ef88f2877f 0x25f25a6c6230c42 0x272c21249f593ea) (w 0x2e960e08cd89717 0x1d3a5e1c8fb10e9 0xe8c3f7474f838e 0xa2e14581a897a3)) (q (w 0x4c1408e390599 0x258406980d1109e 0xa0416746d38da6 0x28440da8a048503) (w 0x1a843698281132a 0x1bec3888231015e 0x83c50888a48503 0x180c34a86c71f72)))))))) (q (q (q (q (q (q (q (w 0x8c414088830c4e 0x7dc34b8cd712c2 0x7dc1cb886683ef 0x7de4b082e105be) (w 0x7de0fb82350515 0x1d2a118ca131185 0x6d454a4281887e 0x1b4e18489708517)) (q (w 0x1ab20fbc09103ed 0x280c21246fb855e 0x2e40fb48a58e8e 0x83c37d894e83ef) (w 0x48e09188c692e3 0x1c6a508c185111d 0x11742fa4a138946 0x340c6f688c697cf))) (q (q (w 0x33621680cc97d3 0x12e004804b08e9 0x2b6a609c2950e99 0x73c1694adb8c56) (w 0x98c6678f2e983f 0x30444334c358bba 0x31967478ecc98bf 0x2ed46f2846b04ed)) (q (w 0x40408385810ba2 0x424760819084ef 0x16061988b2e88d7 0x302a597c25d1ec9) (w 0x1ae60fa85d30d72 0x20ea605c6271105 0x265a64ac2230df2 0xe5c05e80bb004a)))) (q (q (q (w 0x39042de88489943 0x86c42580ab1b62 0xb3c14784bf043a 0x1ab4134822301ea) (w 0x1c8c0cc8099055a 0xc40878db90a3e 0x37dc0d48bff108e 0x1e840e881c9039e)) (q (w 0x32fc0568a9d007e 0xab43568223004a 0x32541cb88ff1562 0x109a0ccc8411942) (w 0x364c2a64723887e 0x88c37c8198992b 0x328611186f88333 0x104654c023132d))) (q (q (w 0x32a40d34cc19b6e 0x328466081a50086 0x88c74941998332 0x1be43fa41998332) (w 0x66611182b10332 0x6643f9897b0fe9 0x3dd428e87ca8fe7 0x372c4df84bf025e)) (q (w 0x2b4020899d0206 0xb4c3e68837132e 0x98c0488d150882 0x186c014861b009a) (w 0x6643f985130df6 0x6660cc85128f97 0x2546f58c211c01 0x105449f47cd9562))))) (q (q (q (q (w 0x29fc57c85f3194a 0x380c0048a1b1562 0x27a3f9c04d04c6 0x27e6f5803f13f6) (w 0x1f2c5588091012a 0x2e43e847cb8332 0x6643e588370122 0x10b62168ca48333)) (q (w 0x2dc46ac8c011b9d 0xa3c0c385fb112e 0x70c4f182cd1f92 0x1341318199020e) (w 0x3f0472f47cb9132 0x134131811b1b9e 0x244c293493f8f96 0x295c2f983410a9a))) (q (q (w 0x33ac5e68c070426 0x98c50d85dd0392 0xb4c0268d5910ce 0x13413187cb127e) (w 0x1ae453a8dbe8a9b 0x286c2fd85fd028a 0x13413182cd13c6 0x373c10e8fc88f97)) (q (w 0x278c16687cb1f32 0x1fca3e5c04d04c6 0x98c0938fc9012a 0x3e6422047f3809a) (w 0x1fce02682630fe6 0x35646e785d31bed 0x7240e187f3179a 0x286c2ee854d0f96)))) (q (q (q (w 0xe5a2a6c04d04c6 0x63422047cb9282 0x98c50d81411ba2 0x98c1698023009a) (w 0x98c60147f3809a 0x27e2489c103009a 0x14a428e83950732 0x110455c84bf0356)) (q (w 0x24e45c9493f809a 0x244c49f88c7078a 0x286c3f98103025e 0x1c014804d04c6) (w 0x6346e847f38046 0x3e62489c31d05a6 0x76c0ea8441179a 0x356413185dd05a6))) (q (q (w 0x20f249fc04d1273 0x15c443f49418052 0x126c2738b3d1106 0x250460686150c26) (w 0x5342fd85f30b7e 0x300c24c828f1f32 0x1fcc49f844105a6 0x1c02682631436)) (q (w 0x24fe0c68f9c8fe7 0xc9e1e28b99064d 0xb4c18e8211127d 0x24fe13185dd0882) (w 0x6642a687f3106d 0x12fc28e83268a9b 0x3acc48987eb08da 0x286c60f844105a6)))))) (q (q (q (q (q (w 0x2b446ac82630046 0x32c49f854d062a 0x19dc40e43278a9a 0x119c18a86231106) (w 0x15345688499133a 0x32c12f81050206 0x32c2a6425f8a9a 0x1fce131886a8a3b)) (q (w 0x110460188ab1b95 0x153413187f31ebe 0x97e28e825f064e 0x27846ac83411709) (w 0x97a193c1f51d8e 0xe5212fc54d0c46 0x31c42cc8091019a 0x2ea46f280cd9b96))) (q (q (w 0x35644b385f30a8e 0x3e7228ec25f04c6 0x98c6ac851d10d6 0x372c167451d8bba) (w 0x18846fe454d84b6 0x21d40eb854d0fe7 0xf0c62f897d09ce 0x147612f851d13ee)) (q (w 0x2ea40fd85bb1791 0x151c066804d12ce 0x259c6f28ba90be6 0x147402682631ab2) (w 0x158c38b40cd84be 0x246c5d1851d8726 0x2a5c6058de50bae 0x286c2c382350fd6)))) (q (q (q (w 0x37945af423584c6 0x8d46388211043a 0x3c6c6e8421184c6 0x26d211acb5f0046) (w 0x167c2fd85fd0772 0x3e2478d81950552 0x177463882351f3a 0x3ea211ac2631436)) (q (w 0x98c50d823503ae 0x14742cd42118422 0x27dc1e183950bb2 0x97c0668211009a) (w 0x8464fb804c819b 0x33612f89870199 0x13411ac6211139 0x26fc0eb8e5e8553))) (q (q (w 0x98c4c3844105a6 0x336066825f0552 0x2ec2154c1d105a5 0x33612f80cd03a2) (w 0x98212fc1f71ab1 0x332130c0cd14c2 0x188431b43b994c2 0x1cac3f98e0d0a3b)) (q (w 0x984066804d130e 0x10f426c40cd8772 0x7de0fb823684c3 0x7da1dcc5490b41) (w 0x26022b1c12104ca 0x115466545d985f2 0x1fae1de8a908c6f 0x1c4240ec62513b5))))) (q (q (q (q (w 0x18c44ad487596a6 0x244e5f1820e9157 0x252249fc16112dd 0x189439349498562) (w 0x11ae313846a8e4f 0x33c203ac62b00e9 0x18c464c462b8c4e 0x26063108aa892b7)) (q (w 0x28a21b5c62f06d5 0x37245e149b5855e 0x12e080804a93b7 0x2c8249cca611271) (w 0x32045494a299902 0xc9660d832494eb 0x66253fce8f18f9 0x28ec0cc46ef8dde))) (q (q (w 0xc5e17683169477 0x2b322dac6230b69 0x188c4c64a9185ea 0x273e0a889ce931b) (w 0x26f24fecf4113f9 0x43454749bd8c42 0x4f627f813c821b 0x9da27fc1990c3d)) (q (w 0x188c5a342778c4e 0x2a4e3128b38951f 0x301254bcc1b158d 0xb6c1f446318c62) (w 0x2aa61578f4287d3 0x622563c62f1695 0x3a3c55241898202 0x1a7e60d869e954b)))) (q (q (q (w 0x1c02566c6291d49 0x34401547018c42 0xad410782c28057 0x10b6012842c8587) (w 0x1d2489c9130195 0x147410740758bba 0xc5e17b83168a3b 0x2a4257cc6291689)) (q (w 0x41c5b54a9185e2 0x1f4e31087d29643 0x28a317c62f16c5 0x7140c440a38c4e) (w 0x1c062ee87008313 0x353419c827719fd 0x2486295892084ef 0x4f256dc43d15b5))) (q (q (w 0x2db41c94b39835a 0x16e421848ff91fe 0x96c0eb87f28b73 0x96e06582cf05a2) (w 0x1fca5a2c6210edd 0x311c0368ab90326 0x32c18e83d503c2 0x16c5a242118422)) (q (w 0x8440668175168f 0x61c4b7800682eb 0x5d45a2825b00b6 0x84430d80cd130e) (w 0x70c67c41758196 0x1360ba804c8423 0x7da0bac6211095 0x30d4026425b821e))))))) (q (q (q (q (q (q (w 0x1a41c0868a92df 0x119c6018dab003e 0x2ea46de8dcf0682 0x40c2a6821d097e) (w 0x21ac568899d130a 0x220c530844105a6 0x177466780c30c46 0x1ee24c3c04d04c6)) (q (w 0x25bc4e28b4b8c46 0x98c169886b0282 0x2bc25a9c987009a 0x35cc0038af18c46) (w 0x2d4c49c861b019a 0x21ac4b74b53809a 0x261c5a589c516a6 0x2af24c3c04d04c6))) (q (q (w 0x1fc6d58aa10702 0x177466788350d16 0x12fc1a08a61130a 0x25bc10e8ba908ce) (w 0x110413182d3031a 0x350c6e78c03009a 0x6344b7854d043a 0x134220826305a6)) (q (w 0x35cc73387f480ff 0x334530807f063a 0x15a4616407f809a 0x13218ec7c90a4e) (w 0x298402647c99b9a 0x1341318adc8feb 0x2d7c5e68c56930b 0x271602682630bba)))) (q (q (q (w 0x26144e281210fb5 0x261c03f82b30052 0x21c4026826319ba 0x1fc4c382b30052) (w 0x1341318cdc8243 0x261c159802910e2 0x4ac3ed498580fe 0xacc0148121130a)) (q (w 0xc72090c07f130e 0x97c5068961004a 0x13413181271c8e 0x259c58f8c068257) (w 0x333c2fd8d3f1bee 0x97c090812b0bba 0xc7602682631ab2 0x84c6038af70be5))) (q (q (w 0x4ac1318fc913ca 0x13412f8d590242 0x26166768c7092cf 0x1774667831d19d2) (w 0x259c193825f04c6 0xc7602681210256 0x97e026825f1309 0x359412f81c31965)) (q (w 0x259c193831d0bf6 0x484095804d04c6 0x25ac712899c84bf 0x134131832712de) (w 0x484095825f0236 0xc747e08b86863b 0x13409582631a86 0x1072090c12104be))))) (q (q (q (q (w 0x19b2095c9290d9e 0x350c59a8141043a 0x97e00485dd199e 0x33ac159802919a5) (w 0x97c6ac89390a9a 0x333c066844105a6 0x261c02682630bba 0x97e090801100fe)) (q (w 0x33218ec9390099 0xacc014831d19a6 0x149a014c07f130e 0x2f346038a571bde) (w 0x278c4b681c319d6 0x3341c28d590052 0x13413185dd199e 0xa612f81210022))) (q (q (w 0xa409389410565 0x1fd403f898704be 0x25bc4df84408053 0x1343e481d703ba) (w 0x96457140298052 0x10fc7c8404d9252 0x20f203fc4dd09b6 0x95c42540cd920e)) (q (w 0x53464941218ef6 0x27444094259987a 0x98e14a87a084bf 0x4f2159c4a1111d) (w 0x7343a7431d8a5e 0x23412982c4864f 0xbac348869901f2 0x107621e8ae0811b)))) (q (q (q (w 0x3aca220c2051c35 0x34b41e2802d1bb6 0x10461e184108a9b 0x8c0128a6d1859) (w 0x1d3e05e8a8d0176 0x138a3e4c0df1251 0x18ac61887eb0cea 0x138e29e83c30bb2)) (q (w 0x18ae20988fb1275 0x1ebc42b80d70ec5 0xe8c42343eb87d6 0xee60e683b88ceb) (w 0x136426e839f1d3d 0x5fe197817e8fd7 0x3ad23fac41b0155 0x241e5e38da9153e))) (q (q (w 0x31fa2f5c6930bd5 0x379249cc53d0c56 0x36e41ca493b8b7e 0x259e1f28aec9283) (w 0x25b622e897d0d3d 0x2d9a352c3e50d49 0x1ba4b7c30909da 0xa82017c1db005e)) (q (w 0x2152150c20f0916 0x1c2a245c7870486 0x253c35a88a51766 0x1da402b87608e17) (w 0x22961d38a828ec3 0x13a24c2c6fb12f5 0x1be24c3cd551ac2 0xa43d149bf8052)))))) (q (q (q (q (q (w 0x271612582570f3e 0x1a361f2868d1515 0x274646580e30edd 0x31d24e2c9c50ee1) (w 0x2fcc3b349e58b4a 0x29862cd8ba30a52 0xe6419d86e91221 0x1cbc523876f14c2)) (q (w 0x120c32289910ade 0x17fc3b684fb07ca 0x1d7c1a68553070a 0xf942ff876c8dd3) (w 0x1d7c374876b0b6a 0x12a43ce8755012a 0x16d63ab8295041e 0x12a426546e9937e))) (q (q (w 0x24461358bda8f3b 0x1dac3958e691d06 0x1ba43ce8b450c46 0x83c3ce46e98eaa) (w 0xce22dac6e90b6a 0xefa374cd4d06f6 0x189458343bf85f2 0x1e2406d877c8f3b)) (q (w 0x34c3d747898ee2 0x2114276884294c3 0x200e40188289507 0x139a56ec43d1251) (w 0x2143df4ae196ca 0x1bb429d47bf97f2 0x2bde71b8aa68a77 0xe5a0a9c1530689)))) (q (q (q (w 0x1284633434586ba 0x1f261d287c8963f 0x1ed259ac0291ba5 0xd044be4b53852a) (w 0x228a2a5c54b0a9e 0x13f445988d91c26 0x9462148a38a06 0x2dae01181f696c7)) (q (w 0x2db6494839914a5 0x13fa5b8c6b50849 0x13fe014820f070a 0x26da092c0090249) (w 0x321c0d349b78012 0x61c0b885670012 0x2e164ef81d1034a 0x13a476a83811639))) (q (q (w 0x132671b84c8970f 0x21d25c3cb8700d1 0x17fc131487581c2 0x249420186109753) (w 0xafc5d686990b96 0x14cc110872f0d0e 0x2ec611086fd0b1a 0x93c12a85e10fcd)) (q (w 0x1f9e04886a08bc3 0x1b2426b85890fa5 0x2cfc3d04bb38442 0x16243098bad0f46) (w 0x161c3cc87b103de 0x330a0f7c13f0472 0x2cfe309858f040a 0x15e458b81ff1de9))))) (q (q (q (q (w 0x3a640f78b3f0ae2 0x178c09f85331d3e 0x1e943cc87b1126e 0x1c7437e84ab0b82) (w 0x1d0c38682210e5e 0x3a843cf41ef8c52 0x2cfc3d185790052 0x134474f85e1186e)) (q (w 0x1c7439781ef0896 0x1e643d882210dfa 0x12ac2e086290f4a 0x7fe57287bc83df) (w 0xa4100822d0f3d 0x2eb40be87a30c7a 0x1cc2778b030fde 0x187c3a1867f0e1a))) (q (q (w 0x1c742f28e330a6a 0x25d436d86ab0442 0x112c2688e9f1d32 0x12b40f781ff087a) (w 0x1e643d884a10956 0x1ef42e086290f4a 0x80477a41ef8f5e 0x17947198535162e)) (q (w 0x7fe2bc85c10c52 0x7fc2f082050535 0x15dc34c86910d02 0x1bf4397870d0af2) (w 0x8843a1873f0fa6 0x18a43d287990f62 0x1c740ffc5c1151e 0x18a4222844b0442)))) (q (q (q (w 0xa6e0f787af0f7a 0xa6c1108bb3169d 0x170431487af03de 0x18043d641ef8f7a) (w 0x13bc57a83e10537 0x15e458b863d0dba 0x1ec439f87d3040a 0x1edc31487a50f32)) (q (w 0x178c09f85c1151e 0x170449b86290bce 0x4fe3de8629065a 0xae4102c2cb0f45) (w 0x17942c882390356 0xa3c3148533065e 0x8e40d582048573 0x14ac719859114b6))) (q (q (w 0x1ea431d865909de 0xe6433b874d186e 0x1ecc27482850992 0x18a43cc87b10f4e) (w 0x1dc422c8af50402 0x7fc1fe844907fe 0x1c7414785790572 0x88439f87d30dfa)) (q (w 0x18a4547813f0866 0x4fe0f787bd0b82 0x3b542738ba50e99 0x126c30787a70f66) (w 0x7fe31482210dfa 0x93c3d684a5162d 0x10cc57285e30c02 0x2c0c30987b709ca))))))))) (q (q (q (q (q (q (q (q (w 0x126c3d2879903fe 0x18a4110872f0e3a 0x1ef42e081ef027e 0x1edc252829a83ff) (w 0x1e943cc8571162e 0x163c1478bbc840b 0x8e411f82050c26 0x10cc1cc8ae50bc6)) (q (w 0x1bf424d84e509ce 0x18a4110872f0e3a 0x1e8c014879f0b82 0x1ef409f81ef03fe) (w 0x27145aa8ae483ff 0x126c0f787bd03fe 0x26043b8413f827e 0x3b3c27241ef938a))) (q (q (w 0x2f7c49141ff89ce 0xccc2dc86f6840b 0xbfc6518b5105fe 0x1ba46398bb516f6) (w 0x93e29e86271b92 0xa6e7d48e2119c1 0xae6663802313ad 0xb2e2a489550bed)) (q (w 0xc92196c1d718f5 0xcce17a845707e2 0xb421ffc98f0649 0x9468344579832) (w 0x15260938cd109a3 0xab469185ff1059 0x24ec42345b98d5a 0x344430a82390242)))) (q (q (q (w 0x289c347872f058e 0x154413c8e0b0dea 0x5540b388450f42 0x69c5d481ab13f6) (w 0x11fc048808701ee 0x13ec27581990c36 0x21220b3c6ad024e 0x49c0b384f5128e)) (q (w 0x26144ae41678b72 0x59e2dc8167058f 0x1bec4ae85ff101d 0x334404a84d089eb) (w 0x59c27a84d1824e 0x59e0cc83850b72 0x13460cc838509a1 0x134427ac97b12b9))) (q (q (w 0x155c5db45b98df6 0xb1c09385a509f6 0x2b120b3c1670b72 0xb1e29381a9004a) (w 0x59c2dcc6f91a45 0x134627d84d082cf 0xc1e2dc80af060d 0x10fc01a416782ce)) (q (w 0xc0c1858c2a806b 0x171c04889e90d2a 0x194439780470c2a 0x34c2b986c51322) (w 0xd343c786450906 0x238450180870952 0x1f845a987b511ca 0x11fc4538879119a))))) (q (q (q (q (w 0x59c35681990c36 0x180c2ff8095060e 0x15ce05c87e6808f 0xd3466b830913d1) (w 0x12a404886c70d2e 0x180c02380b90ae6 0x1be418381990bfe 0x13b42978464808f)) (q (w 0x8341b781830662 0x145430b86150816 0x31406386d90a2e 0x194435389310e5e) (w 0x2efc36286c11322 0x3160cc83090c36 0x32f2063c3991881 0x17ec42280c5021e))) (q (q (w 0x1f1c13c86a51092 0x11fc2a887a11066 0x20e4184830704c6 0x210c3568959012a) (w 0x3160cc8167008e 0x11c062808712b1 0x13d448c40478d5a 0x3dda023c6fb008e)) (q (w 0x59e02380c58052 0x60e06a843f1459 0x2672106c4a11a31 0x10cc53382cf1eb2) (w 0x60c3bd8d17041a 0x133c023884907ca 0x1be420f80c30942 0x60e02380290bf6)))) (q (q (q (w 0x204c729824b0b39 0x30c01480891096 0x3642198b08841b 0x211c3aa85f50a52) (w 0x7440e7821d097e 0xb4c167899d0356 0x30c0b38047041a 0x11430185fb0092)) (q (w 0x60e02380290306 0x8945458b6914a9 0x107438e420d87ca 0x299c2e0820d0bce) (w 0x114267861b1096 0x83602380291026 0x3b2453d86cb19dd 0x11c0b38849041a))) (q (q (w 0x180c3d088430bf6 0x105c3d0420d8306 0x60e0c1820d0c06 0x24c5ff816b132d) (w 0x14340b380470052 0xc3432e420d8306 0x54c2fc42258c36 0x86c10e80850156)) (q (w 0x299c63d82cf1bee 0x345c32e88410866 0x186c02f83a5044a 0x11418484a1099e) (w 0xa40cc8183041a 0x33ba0a9c167008e 0x69c4cb811d1572 0x1d540e781631b16)))))) (q (q (q (q (q (w 0x180c0b3804702a6 0x31440248cda823b 0x212a0a9c029059e 0x11404c8e4112ee) (w 0x34b401887a10052 0x73c0b58a77015a 0x37dc0a9821b051e 0x210441e8997153a)) (q (w 0x11c23f811d137e 0x2c5c726418382ce 0x2d45e5873707c2 0x1f1c30d85c1148e) (w 0x2d60cc83a71066 0x60c05a8be71095 0x54c1478a39043a 0x37dc423875503fa))) (q (q (w 0x15440d581d1039e 0x265c0568a9d0f42 0x17ec42482111082 0x59c08e89bf107a) (w 0x26f205ac47f008e 0x31643bd884b0472 0x245c04280451d92 0x2d469f809319d2)) (q (w 0x210401485fb1092 0x11c23f8167137e 0x9ac1088cee816b 0x476023816704e2) (w 0x59c083896b1339 0x390a0a9c11d008e 0xb3c2da81ab051e 0x21140cc8c1f05a6)))) (q (q (q (w 0x2b0476487a1016a 0x11c0b3811d02a6 0x54c5608ec90aa2 0x4740b3804708fe) (w 0x7447b089de8307 0x2d40b38183108e 0x2e120c1c11d008e 0x1d52106c0290a7a)) (q (w 0x6ac0e7828f1c86 0x3b242a882d3059e 0x83442381531582 0x66423f811d0306) (w 0x211441a8167008e 0xb4c023411d816a 0x31642a8848682a7 0xe9c54a86fd1322))) (q (q (w 0x70c0e78cef0eaa 0x11fc0a981ab0392 0x21141a68167008e 0x211a0a9c199016a) (w 0x11c0b381530552 0x343c55c8cfa82a7 0x59a0c1c84103a2 0x11c0148d17156e)) (q (w 0x262106c153023a 0x1bbc0aa81a90252 0x8340d581cf0eaa 0x211c2b88a3b1086) (w 0x9f402286bf0306 0x54c11c80491a2e 0xa4422811d1096 0x2d605a8167008e))))) (q (q (q (q (w 0x11e02380290df2 0x2ae4395815119f5 0x4760998dc905a6 0x11c089c6250225) (w 0x33d4135859482a7 0xb4c6e48aab034a 0x60e049846282cf 0x22f45a68e2b0995)) (q (w 0x8964f98c6a841b 0xa7462889ef0901 0xaa61e189f484fb 0x11c25283dd0fc5) (w 0xdbe0148cb4860f 0x2e441680910d2d 0x21241b78861055a 0x118a1f0c61f06df))) (q (q (w 0x60c456440b810a 0xdbc2678ae31b0a 0x11fe76e8594883b 0x120625180bd1179) (w 0x107424080af0f75 0x3bb220ec625069e 0x18520f8c1f1052e 0x8f412384410b9e)) (q (w 0x19cc0f8895115d2 0xe431a86390e26 0x121424383dd07ce 0x253c57586c3139a) (w 0xdbc46c88850fda 0x22f400a8e2b169a 0x2e434b87bb115a 0x23240578183017a)))) (q (q (q (w 0x1e54014882d083a 0x1ffc27440158816 0x60e2388a7c8073 0x24aa00ac0151091) (w 0x12320f8ca5d154e 0x2854769423d8162 0xcc41cd831c848f 0x24a4105817d0812)) (q (w 0x39cc48e8925126a 0xdbc44287ed0582 0x95c07084cf041e 0x82e3ca844f10c2) (w 0x8aa18ec0bd1091 0x239431e81170402 0x6b40d783390d32 0x262c1cc839b0356))) (q (q (w 0xb044798447089a 0x2b8c3a1871b15f6 0x236444287ed0416 0x203c1218b2b11de) (w 0x21843ca80e106de 0x1c62100c015041e 0x15bc5d6879d0522 0x111c0d581af16ee)) (q (w 0x39cc5718afb0582 0x23bc26788d90fda 0xdbc40782431656 0x54107886101c2) (w 0x22f425082011136 0x316a100c31d0f2a 0x2b8c25187bb0122 0x2184070820f06de))))))) (q (q (q (q (q (q (w 0x26d2115c8bd002a 0x2340bc884904b6 0x934335868706d6 0x2cec3a282210472) (w 0x22143f681b51656 0x83c407836f11b2 0x111c00a886101c2 0x23622788f3089a)) (q (w 0x4bc10981f703f5 0x4be79f8b5f0bea 0x6ac3dd804f00d5 0x83c1b782c5162a) (w 0x13fa027c01510c2 0x974672804f0d1e 0xb2c019812f0472 0x25c04688ef078e))) (q (q (w 0x113c45688f308e6 0x133c11584331b0a 0x54430879501c2 0x13e100882d063a) (w 0x3843938bad17e1 0x8e41628c33035e 0x203c46c88850fda 0x253c4c1886101c2)) (q (w 0x83c1b782210d0e 0x96c0cf406b802a 0x203c1b781791092 0x12741cf8698812f) (w 0x127c5f88ae31252 0x2422097c94f1306 0x218440781ad012e 0x83c1b787450cd6)))) (q (q (q (w 0x2eb46194097802a 0x1a1c3f6863d049a 0x221446c812f0442 0x260c24f806b012e) (w 0x22f4107836f129e 0x226c2c3820b11e6 0xc74100882d009e 0x54430879501c2)) (q (w 0x6bc129891c80d7 0x18bc6c2808c83ef 0x226c0fb806b11de 0xdbc100882d009e) (w 0x384267820f101e 0x13e00a88610f2a 0x2745f8836d00c5 0x253c323871b1252))) (q (q (w 0x1a442558ae280c7 0x18c1d583b117e2 0x23cc04b863d01f2 0x8e412b824d105a) (w 0x22143f68b5d15f6 0x384107836f11b2 0x54430876d0366 0x18e0278795101e)) (q (w 0x1db4515868f07c1 0x13c031825301c2 0x83c430880f0f2a 0xcd44be404f802a) (w 0xf5401683951dee 0x1ae60e84e680c7 0x20b40488c8d0d2d 0x5443087950486))))) (q (q (q (q (w 0x3bdc24d8bbe811b 0x28ac595876d11de 0x1a3c430834f011a 0x23ac4a786c307c2) (w 0x541078cbb101e 0x23602788c906de 0x2cac3b6806311dd 0xd3c1b788db1456)) (q (w 0x1a3c430804f1192 0x203c00a820f07c2 0x25e77e854c80c7 0x1a5c14a80ad0f75) (w 0x1db40d989090122 0x95c41688f3012e 0x23444d80630486 0xdbc44388db117a))) (q (q (w 0x1e5402788c9069e 0x203c00a820f10c2 0x109a00acc8f063a 0x5fa027c309087a) (w 0x2a4c36782c10c9e 0x1db2031c4af129e 0x18bc3e488ef1872 0x189400a836f1136)) (q (w 0x8c4568d8516da 0x133c1a7836f0126 0x1a5c63b87950c4a 0x74408e40158172) (w 0x834621889a811b 0x23ac1b780af017a 0x180c23180250012 0x5642480151192)))) (q (q (q (w 0x1b3a04bc24b045d 0x110c213409d8746 0x5fe168820e823b 0x310a0fdc0db1425) (w 0x68a100c3970086 0x91411741a3975a 0x16844a081a68417 0x8ae1db87c0841b)) (q (w 0xc9a129c9db080d 0x7d672389e303ea 0xfc014884f1735 0x96e01487f713f6) (w 0x1e343c08a3d153d 0x2c143a5431d8f06 0x4ec0bb80f90336 0x16342ae82090b96))) (q (q (w 0x15c449b8af9128a 0x1e2c3bf87730a56 0x1bcc11086fd0866 0x6643c886210e8a) (w 0xdd41a3845d0f2e 0x4ee3c68781153e 0xddc09d8a750f25 0x19dc54f845b08ba)) (q (w 0x11543c687810f06 0x19dc1c9413b8f1e 0x11543c687810f06 0x170449b413b8276) (w 0x11547d7813a82ef 0x19dc18e878d0f06 0x11543c687810f06 0x1dec05e87868277)))))) (q (q (q (q (q (w 0x180c3bd419b808e 0x14a452b85208413 0x1884110871d0bc6 0x17fc00a84fb0b82) (w 0xe1422e87970866 0xc760cd813b0412 0x1dea193c05b0eed 0x1704581431d863a)) (q (w 0x17f403c8b04866b 0x2a7c4a283a70e96 0x1e441c2878d0f02 0x1e5c29582090276) (w 0x1e4c18e878f08ba 0xab44df877c869f 0x2543bc436b8ef6 0xd3e1a7836b86d6))) (q (q (w 0x1e4c219836b02ed 0xd3c00a845d0f2e 0x2a6a0bbc31d0f1e 0x249218ec5fd00f2) (w 0x2543bc8207055a 0xd3e3cb86210efa 0x29aa193c1d1064d 0xc9c16685a3051e)) (q (w 0x178c1f685290e96 0x249438e872f0472 0x10cc1a789bf0442 0x11540bb8ac90276) (w 0x18843bd878d0f02 0x52166c45d0f2e 0x5dc16685c1063a 0x11743cb813b070a)))) (q (q (q (w 0x340209dc7810f1a 0xa40e88f611b6a 0xb362fd801482ef 0x139218ec9890d3d) (w 0x4ec3c6831d0276 0xc9e7028500863b 0xc7609d897d0639 0x6ea1a7c13b09d1)) (q (w 0x8243c8436b8caa 0x103c218830106d6 0x1e0c3cb86211536 0xe6409d831d13a6) (w 0xd3c3c687811592 0x31fc2724209808e 0x4ec18e878d0412 0x8241a587868413))) (q (q (w 0x8263c68781069e 0x1e442fe836b0f0d 0x66c2fd86210f06 0xfc43cb84310602) (w 0xe645648209176a 0x1e3418e89d3069e 0x250a09dc13b0f02 0xfcc553419b8172)) (q (w 0x66e0cd877a8413 0x1e218ec4ed10bd 0xde461742098412 0xd3e0e98e8a8697) (w 0x3321b5c0ad01e5 0xad41b6c789015e 0xdd60148aba86df 0x22743c18e611241))))) (q (q (q (q (w 0xdde44c881b112a 0xf943c38443117d 0x2f6a1d5c4270852 0x39a43958e571b32) (w 0x23a4422862111da 0x20f21eec623041e 0xa476b43e18c4a 0xfc6310888a87cf)) (q (w 0xfce08581050fe5 0x9f403bc62100ed 0x7740f087f314ea 0x2b2454d837f0b3e) (w 0x1cac1f883f3153e 0x117422d84550196 0xd04514427d841e 0xa7462884790683))) (q (q (w 0x101e2708413041e 0x1fcc0ee89cf05a5 0x83c065872b080e 0xf941e7440789c2) (w 0x18145148f7b0a52 0x368c5d18e8709da 0x83c01481df1cd2 0x102602d8314879f)) (q (w 0x34ec2f6440b8ed6 0x188c4418aa70816 0x9f4203846d09c2 0x4140a0814d03b6) (w 0x21ac2c183cf1712 0x11421983dd05a6 0x101c270820f0052 0x302c450414184fa)))) (q (q (q (w 0x17bc01481970c46 0x83c0a0827d080e 0x8bc4d98648829b 0x1dac5678b4b00f6) (w 0x2354440882b0f26 0x1ee10780290c36 0xdfc03d872b079d 0x56407583610976)) (q (w 0xa4022843307ba 0x9f4203847109c2 0x83c40381410472 0x1ec5a88a4280f7) (w 0x17bc23684e10826 0x188c13e84070282 0x168c489407b829a 0x1ec168829f140e))) (q (q (w 0x138410781410bde 0x101c488827d080e 0x1da03dc27d041e 0x244c1e1807787aa) (w 0xa7416784e704d6 0x139a0a0c20f020e 0x7740a88e4b00ee 0x83c065872b0fe6)) (q (w 0x397c3498f7a829b 0x24c435a8f191516 0x13b4117867b0cfa 0x11ec4f88e87022e) (w 0x186c0ef872b1c42 0x10cc0cb820f0052 0xedc3118a4282a3 0x119c236831509ce)))))))) (q (q (q (q (q (q (w 0x3de41bfcaf102b3 0x53413881511712 0x1ec0a083dd0472 0x83c014827d008a) (w 0x2e240ed837e829b 0x2eec72f4151841e 0x39a41f68e8300b6 0x21ac03d814102a2)) (q (w 0x546107814d05a6 0x54406581dd0fe5 0x5040a682d310d6 0x8d203dc20f00f6) (w 0x1dc274414180b6 0x1de4be820f1cd2 0x147411a8c47168d 0x3c620a6c97d041e))) (q (q (w 0x3a1c276811714d2 0x186c11c826b08f6 0x3a0a0a8c20f0052 0xb3c1f6829d00b6) (w 0x77c107872b02a2 0x5444888e5e82a3 0x77c2d284fb13e2 0x65c0148077029a)) (q (w 0x25f4107872b07ba 0x82449c407780f6 0x5363738e8f0d3e 0xb3c2cc88a107fd) (w 0xa43f9851d1572 0x5461f8820f0e56 0x103c0a88fb70d3d 0x5341f883f31592)))) (q (q (q (w 0x11427484e51312 0xa4395897d00ee 0x1de03d8197041e 0x30bc3fd8f791225) (w 0x3a3c3258209029b 0x1b9c2748ad309ca 0x32c1078029008a 0x32c0a6820e82a3)) (q (w 0x1daa0a6c4e906f2 0x7ac524427d8c46 0x8b4088811503da 0x19f2116c61b045e) (w 0x22ec1f2822d0792 0x8b631188d51102 0x83c01486231055 0x8e4302822c86ff))) (q (q (w 0x54272849b0ff6 0xdfc0a880cb041e 0xf7403d80770bfe 0x1ee2d2860680ef) (w 0x211c0a8c24703be 0x20d442081750c46 0x189473c407780ee 0x1cac7348911045b)) (q (w 0xf8456889f7041e 0x188c441407780ee 0xede2ff801486ff 0x83c14f829d0459) (w 0x25244818f6e8793 0x56602d8158879f 0x39a44fb43dd89ca 0xf241f043ed841e))))) (q (q (q (q (w 0x278427d43c987da 0x101e014853d13e2 0xf241078edd13ed 0xfb4500822c8817) (w 0x8b620583c9041e 0x5d441a884102a1 0x239a0a8c289045a 0x83c28e8fb70c42)) (q (w 0x3a1c71089f08513 0xa7c14e82891cd2 0x5fa144c20f0052 0x27c4421415182a2) (w 0x8b40ef85a509f6 0xf260cb820f0052 0x774743826b17b6 0x169427d89f103ae))) (q (q (w 0x65c014822d03be 0x204a1f6c20f02a2 0x368c13582cf053a 0xa40a883ed022e) (w 0x269c40d43ed841e 0x207c1a3834d0602 0x200c123855f0a2e 0x209440c8829104e)) (q (w 0x102e0ef820f0052 0x395c6cc8bdb1089 0x382c7bd440f841e 0x83c30289111cbe) (w 0x33bc6d9820e8827 0xd1c18089a70826 0xf3c2af85170a52 0x199c37881df09da)))) (q (q (q (w 0x186c0cf86690dc6 0xf2414482ce879f 0x103c1e78e8704d6 0x19a437886e30816) (w 0x27c41f6819f0cce 0x186c0ef85a509f6 0x75c0ee81970052 0x83c0a8822d0356)) (q (w 0x7845a3407780ee 0x67e03b820f02a2 0x67c0efc2a90469 0x5440eb807707e6) (w 0x219a03bc20f045a 0x54616f82e1134e 0x67e04c8aa7122d 0x3ac42fa845d08da))) (q (q (w 0x3b2410e829d1dfe 0x2e2450d82cf1806 0x83c014837f1226 0x3042598c82845b) (w 0x83a0c9c04b0326 0x13840ac42358932 0x300c0828ef1046a 0x17c568837f032e)) (q (w 0x56610780770196 0x63c06786770811 0x4241528ef105a2 0x32c10781591226) (w 0x56603b8ad106fe 0x1dc06583dd15a1 0x8d63118846831f 0x2c34552428980ee)))))) (q (q (q (q (w 0x53656880cb029a 0x13841c98af10629 0x124c05c80fd029a 0xa2405e85ff1a5a) (w 0x2b441bf8913031e 0x5360ac805f00ee 0xe4c0c7c0770811 0x41456884e10dca)) (q (w 0x65c03b814d1806 0x32c24c820f00be 0x65c03b814d1806 0x342a144c20f00be) (w 0xb3c1558289017a 0x300c081886b02b2 0x17c0cb8077029a 0x2cf40c74159841e))) (q (q (w 0x4140ac84e509ce 0x83c02f814d1806 0x2b441bf80cb032e 0x4245c4414d80ee) (w 0x8b20acc10b020a 0x1dc56880cb032e 0x3de41398192831f 0x63c4358e9503aa)) (q (w 0x56477e820f1dfe 0x32c1bf814d04fa 0x9f47c6807715a2 0x1dc065820f029a) (w 0x53614e847e80ef 0x63e03b86031069 0x21047698f0107cd 0x1dc3008603031e)))) (q (q (q (w 0x31fc7694193841e 0xa429e89151862 0x1dc2fd8197041e 0x262454b84e4845b) (w 0x8b40c9845d12fa 0x8d403b8601031e 0x21aa0c7c0770c06 0x83c01487f304f6)) (q (w 0x2d1402d81de8327 0x42c1078ab903c2 0x195a0efc18f0196 0x1aa116c20f03c2) (w 0x9f60f0823587aa 0x2d140a0c3c30281 0x75c2bf822d0b3e 0x83c0ef80cb0fe6))) (q (w 0x1aa0efc18f00ee 0x77411a8b450282 0xfc406581df041e 0x31443f94141831e) (w 0x5d4107872b0a3a 0x50410780cb1442 0x2eb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,11677450286),(5,1026919682631073927),(7,1026919682631073931),(9,79174099320848),(10,1982578),(15,109962371203209),(16,109412682498185),(20,1581239),(21,3122240455364267479428002563906189049081307153),(22,123708951314577),(23,64080743203950998997770385),(26,2596388617443686728454717275635737),(28,1026944424931360975),(34,14362787926),(35,745535),(36,14429921343),(37,792728652374745227),(38,510078449605780451109127045152),(39,12618117938603604238415),(43,38689611206323248063561770),(49,174241189181024964028389033158270920163357),(53,1085491219214647472),(57,916177787583101432530488442964),(58,1035928528602734689),(59,15704530991),(60,1094496220117393614),(61,128657491705971),(62,8117414168678488023180),(63,871575679722463423311165128736),(65,8154433764214355206280),(69,11806208975238779568160),(70,1085496166010282159),(71,8043645193034236928064),(75,11437526295343385591833),(78,4169401053257083912221),(79,7896138815335464034438),(80,1121522214183026840),(81,75264524642109967430238414),(89,1008889889078911009),(90,12482994239),(98,12953436223),(99,132498466873425),(101,16644964481),(102,1008911882130751521),(103,1013427026764472460),(115,9262120995),(118,1378131176279400466),(120,106663836205190),(121,106664104640646),(122,106115355820211),(123,15234842758),(124,14905419600110310195234),(125,106663970422918),(126,106664238858374),(127,106664775729286),(134,1026919682832433320),(137,436899197003218976),(140,10846928735012546469894),(142,1540297598853234713),(144,1116994972370346041),(145,8855446079355061403737),(146,1053944579668435079),(149,529885490529494440686328987680),(150,8523413684433464967302),(151,67793224181077304597773377133519044633),(152,1035927981128999046),(153,8892384613396708196527),(155,38690090862199910749888537),(157,1085491219684065304),(158,277330306866150144393750085666),(159,9150287685331309805596),(160,123705259728943),(162,15705358563),(163,74962330121229603585056975),(166,9187505475537820098731),(167,14362001441),(168,132506252238926),(169,53332421509152),(172,16108003457),(173,30225064158939170161885194),(174,747805852612919969107342098470),(177,129204361732241),(179,1121528811319853231),(182,132506721984685),(183,1053937981860438154),(184,1053944578930204810),(185,1053944579064422538),(186,9150648037080690597935),(187,74962293200720405942624408),(189,289710916110942006585965477898),(191,12617908353),(192,517250467720795867750913541548476402827330),(193,1121520015226773657),(194,103371644061172647422779471),(196,788225052747374726),(200,1121528813870252205),(201,1116991674909917313),(204,639039),(205,14429650968),(207,37887561969265106278662783594115858584),(209,67959377732544806466929776458346020896),(216,13577348635934796931113),(219,4169256928722756689952),(221,12322906976431257542726),(222,96718788228417418722279441),(229,96218610188433),(247,113644783112539811334512668),(248,8892357587952800907417),(249,74962256289190918019350625),(250,73451135912689120964960431),(251,38688024583646734004256793),(252,102266796671155),(253,38689205305889984162021405),(255,8412728728487886078105),(256,1053962173465280683),(257,4722884447410435317822),(258,75264598474125007992398033),(259,1116998272919207993),(260,601707776166443094362407157954),(261,11437526296993122934822),(262,8892267506062165672111),(263,1572993),(264,12953444525),(267,128655344107691),(272,27717009470),(274,21270102383920535091066383379047252002),(276,702645114417717281),(277,1058469621383405766),(278,1085497267669049473),(280,8634112177563386011744),(281,8892199940522748813480),(282,1085491218274975889),(286,74961481359308288494534808),(291,9187564041576979849410),(295,9187573055923462791344),(296,8560329705974666903686),(297,72846193360510444545376413),(300,1040455770481967273),(301,127005874454574),(303,1116998273187889209),(304,106390195037559124419862560),(305,102265050898493),(311,8892357587951122882713),(314,1121523315305160857),(315,5050921703014773378821449644900497),(316,837755302798958625),(318,1085491218275115153),(319,9150458864453045796998),(320,5608458770086332391440),(321,9150598488137800417432),(322,1013429777423040668),(323,129205569708205),(325,13577312603837364183087),(333,75264524642111064458494120),(336,599233709218279772077454524478),(339,1558366973212639306),(345,981897974974750798),(347,864793941785714721),(348,8523413693780991590574),(352,4722659250934311747616),(353,11806208975238779502624),(355,8523413682234777264294),(356,74962256293718160435437736),(357,1121528812863619241),(358,1925234),(362,837753103239094305),(372,8634085150470546735193),(373,2434136767347830231678982132613144),(386,856725237389638863760793460790),(387,4722848418063392088143),(390,963872585040011353),(391,247614002861602096447494873094),(392,827042477460455760500823244872),(393,13208413748962376736809),(395,123708951306375),(398,109412029935226482185691215),(400,1040455773166362759),(401,73450914556265487358607560),(402,8486475169637500305608),(403,1094501168121028786),(405,105563653455936),(406,1121528811319828633),(409,9187573049875075080398),(410,4464630041924447223868),(411,132506856317129),(412,1121528813870252208),(413,136905439715529),(416,8892384607351407771849),(417,977395481838755980),(418,129206509420683),(421,75264561576127762179670160),(423,1085495067438080145),(427,856727655831627959772012798006),(428,129207314809039),(431,1053962173263995018),(433,1630361895557636173),(435,109412029908202684592807978),(436,1116992769656299574),(437,106664104796294),(438,1008911879848075288),(439,1008889883777048600),(440,1053944579802652841),(442,74962256122560483270262928),(443,337599989490908798379657678137870158118959),(453,1504246261309063238),(454,114861530536284879497953360),(469,103372308143979643743690822),(475,1532018),(476,1121528812326477993),(479,75264524660125464780185794),(480,8412670175645416308881),(486,8892357580805304238225),(489,1085494517279613073),(496,15033909377),(497,14698365062),(499,8043744292572977397912),(500,2332724718724998253256490438705158),(501,1008911880117420065),(504,16644595841),(505,136354811183233),(506,119861130461395),(507,133055269994707),(508,133055538430163),(509,133055538446547),(511,8486475169637500330190),(514,517250467801930458530140274575428035346498),(515,75264524655623513480536238),(520,1085491219147350155),(523,14429929629),(528,103372086837123639960862807),(529,1540279456911474758),(530,188022394642514),(531,188022394642502),(532,188022327492678),(533,7121280980949899911313),(534,15436816583),(538,123314123386405015691821122),(539,122408203798455938494070850),(553,75264524556531677361733805),(555,936854837177720977),(556,4722888963653842223154),(562,297140974714950986839901093940),(564,8892362091551756247087),(565,9187573055923462873261),(570,6494010602255776055430),(571,58337533795941579737931910),(573,819754099772031030),(574,9187573055923462799541),(575,1121521664494370987),(577,1558296054712647754),(578,190221686366290),(580,190221619183690),(581,8043645190834743615543),(582,74960522097089058780184728),(583,16242155731),(584,579423645832091459789945266238),(586,1035930172567969831),(588,136903694753961),(606,123160135155868),(607,136904768463029),(609,522470889196339260),(610,1540284404713799705),(611,12987052816778052313120),(612,68917073739274110926790801),(614,8043483061248158343201),(616,8929278100994103042111),(619,12987084341976316444752),(620,12987084341976316444704),(621,12987084341976316379168),(622,12987084341976047943712),(623,22952984643),(625,616566986015761329824378511554),(631,194620672491619),(632,194621209362531),(633,222109000089699),(635,134706416484532),(636,16242229475),(637,16242262243),(649,12214329398),(653,128103306305670),(657,132504104591530),(658,4169446096402129739836),(667,13282160193960348811304),(668,13282196222757367775272),(669,15053083657681976754216),(671,487304290122605574901487157182466651111458),(672,316944992623171196288982704190),(674,1121523314097250473),(676,8523413693231168676015),(677,9150634525732053311656),(678,8412728727388374139025),(679,1117020816129196200),(680,119859250954333),(682,1032480682670397415287270629458),(683,129204361674891),(685,8356949506672030896337829201444889),(689,1121499123834757255),(691,75264524646595972656660652),(698,123314603015258981840576578),(701,869298644347723830),(704,297137347494756763937762803746),(706,131957301805228),(709,1121528812863414441),(713,126458200187019),(727,4722645732437975711782),(731,5756068774016036118561),(732,12886392895),(737,136902151209113),(740,4908897787114624135368617537175584),(743,13724918087124272185396),(746,132504104575133),(748,1085496718383653069),(749,136355885252797),(751,7708226811946639649682388093968432),(757,5050916747325275228125080701173954),(780,1932103070188789839),(782,123709555286161),(783,28992077886),(787,136905372786883),(789,72846340947973834647601346),(790,544971292731113504),(791,4169401058206027333664),(792,792351447360743394244156686368),(793,113643491624268673533354039),(795,1013429227600052344),(797,14315123789751604543522),(798,15089887040847405711394),(799,9187577558973267247304),(800,114363102445643),(801,3547439),(806,3547417),(809,3350817),(813,3186987),(816,3350823),(817,3219763),(818,3350827),(822,8412584591307429970059),(823,8523364149786171228294),(824,3285347),(826,1080966171660525647),(827,8412728724089973891266),(828,1121523865061171369),(831,3547447),(833,3318087),(834,9262121061),(836,436899747295903776),(837,8412728728488221622417),(838,517964540790112343),(839,3547457),(840,14942313105852063088706),(841,9187564039927309738191),(842,126453099315302),(844,15052993570294320398402),(845,299616551934855015680385949713),(846,131950657454192),(847,569521335145023207765188395208),(848,85771169087516),(849,1013422628717961364),(851,3481935),(852,3514703),(853,3187027),(854,12885426239),(856,3449175),(858,3514711),(860,9187573047676252905653),(861,9003002018100078502036),(862,3416411),(863,1117010367815549017),(865,3514715),(867,128652122570858),(869,106114617548957),(870,614090803336724210853124178064),(871,436893148481060893),(872,1080969473349263407),(873,12618090917005437362255),(875,436899197540089888),(879,34156102421720198575005713),(880,35063091988392191936053318),(881,3449191),(882,1026942225639629000),(883,14497112150),(888,3416427),(889,3481963),(892,12550848575),(893,12885418031),(895,8929061902373466005673),(896,73148867559734886309281848),(897,1008923976758403161),(898,128657961648335),(899,127005338452103),(900,3383667),(901,2765621837830441560534961973834282724974256190),(902,3449203),(904,12282052632),(907,1085496168627699915),(909,4722803382616404246560),(912,36574249208859034189791288),(913,1540284404713701401),(915,1585320401255989280),(917,132504104689837),(918,74962293200719307437859016),(920,9187564043225576104141),(921,13208386729564038815782),(924,8412728721890614984857),(925,136902151102633),(926,130306088231117),(927,544998783004950588),(928,123709823844433),(929,28186771518),(930,28455206974),(931,4722830402015615115326),(932,8560329705974331457736),(935,986402130733948992),(936,262473513392650549699564290058),(944,4746623632637671664045227380129808),(954,83572145831960),(973,15101198429),(991,1085474174569488529),(994,102816552108086),(996,38689205292378635322466321),(997,13893214406),(998,129206509297839),(999,106114617491601),(1000,113258959781966),(1001,544998784078938174),(1002,963869287847886934),(1004,119856029548634),(1005,123154564431968),(1006,118211661660367),(1007,8855419053355559501905),(1009,38689574245281106435366974),(1010,7600743172038122463310),(1013,8276094666766854454064430677770272),(1015,508965587134169136),(1016,136348703965304),(1017,1116991675178483841),(1018,8154433775209471484040),(1022,106114617516185),(1025,8634112154473641828406),(1026,70730204169238078947467402),(1027,869293696008462448),(1028,299616854756740847033538379810),(1029,11812593707),(1030,6494028618853308776584),(1032,1022423230030520473),(1038,1585320401054203933),(1068,75264524642109967228846280),(1071,13355951674954057736271),(1079,1876187),(1082,824212062485094428),(1104,70126220807211690409509038),(1105,1666464917665529957),(1106,111225898279994890541080593),(1109,11806425149670160719904),(1146,1085496168560730313),(1147,100949475365906288218857546),(1148,196819561537603),(1149,1026942225639678146),(1150,13893189713),(1151,8744783628215493673154),(1152,123155839500384),(1154,9150621011627119288416),(1155,8412728725738234290321),(1156,4722659250934311682080),(1157,1008911879848984609),(1158,3449209),(1159,299615645461891771489036132384),(1160,136902151200949),(1161,131953811882113),(1162,127008962429102),(1163,119859250954375),(1164,105565331505198),(1165,8892357580805304344770),(1166,4722659250934043246624),(1167,8043428983966091452445),(1170,4722911482202137542712),(1171,7932942210597533524001),(1172,4722803380417380991008),(1173,8892357587952868016281),(1174,12885999680),(1175,1558308699163549783),(1176,3481959),(1177,38689869460746876463071270),(1178,4722911475605067776056),(1180,616567288468577162365918314690),(1182,74962256293719262832951494),(1183,132502896615563),(1186,508965588744929342),(1187,129205167055014),(1188,11142297321521979711530),(1189,13893156945),(1190,11806425149669892284448),(1191,28723642430),(1192,576494840922431538),(1193,13960339527),(1195,9187505475537685807239),(1197,11806425149669288181789),(1199,8356652372349728709480075435048992),(1200,106664641511558),(1201,74962366951659658565591218),(1202,13087727702),(1203,316949224343263281998092230681),(1204,15906381997),(1206,616566985831280376638865072328),(1207,886401642377635721902182555727),(1208,28724166703),(1209,1085497268139466959),(1210,14315123807345938333762),(1212,123709018415257),(1214,132506252411087),(1215,117657006293078),(1216,13872496542212252172313),(1217,3514721),(1219,1117024664621424808),(1220,132506252411081),(1221,3449143),(1222,34156102421711951902400544),(1224,3383643),(1225,127005875363889),(1226,105562378387520),(1227,12483379334),(1228,12483534982),(1229,851282596235452572),(1231,8302030249097497796802),(1232,1040449725382910154),(1233,131957301846209),(1234,1396217593471623206),(1236,837753101695262775),(1237,93696215596104448922214425),(1238,837748703111946289),(1239,7822338331541016494214),(1240,13893157003),(1242,11142342363015744405542),(1243,1035930730847658123),(1244,1053928081825964123),(1245,3383639),(1247,12953542719),(1248,100064820248630),(1249,5050916748227246654317405447618592),(1251,4722848421910810181674),(1252,9150593984536427307062),(1253,2892119),(1254,3416445),(1256,9150593946049359388705),(1258,13872496542762679066649),(1260,12550455386),(1262,557138306461838821665126088838),(1263,1085473625686343855),(1264,1121529913448865973),(1266,1121528812863561843),(1267,4464639043075850993704),(1269,14698365111),(1270,4722659247634904195089),(1271,127008023118031),(1272,75264524655623515695136942),(1276,4722875446807511941168),(1277,127005875364010),(1278,8560329705974331482318),(1279,15101190349),(1282,292768063861030941),(1284,8560329705972183711912),(1285,1053928081825734717),(1286,15503745190),(1287,13208413754460270542886),(1288,846820508149536170097108516951),(1291,74962293200719305290121384),(1292,1053944579265749130),(1293,16711983288),(1294,316947410622438421332469669935),(1295,3481969),(1297,123159933321309),(1298,113811198656646),(1299,3383659),(1301,96718788228417968880746513),(1303,8892384587557446713513),(1304,133606837706953),(1305,35062243262501873290510368),(1306,13960339595),(1307,12953542840),(1308,851282596570955932),(1309,36574175471422336863297592),(1311,68010047175517434285293712),(1312,8486466127797655748697),(1314,8486322008206566809616),(1315,1711434386572542012),(1316,2170465435547780508135207559380998),(1317,190222021910602),(1318,3416435),(1319,3088755),(1320,4169446096401391386672),(1321,13960339591),(1324,1116976274834137143),(1326,132506252288153),(1327,8892199940523017183388),(1328,8264843959344669401113),(1329,1711429987989159996),(1330,13208332681418425950255),(1331,1117015867253014617),(1334,129207314800838),(1335,111225640025575111036100625),(1336,1116999922856960055),(1337,1085494515534741673),(1340,132505044328583),(1341,1121529363625943209),(1342,1013428676367556761),(1343,1121529363693281496),(1344,128657558388842),(1345,1053968769125081187),(1346,1657386792259428429),(1347,136905572950073),(1348,1085469776858718353),(1349,1540294300586934359),(1350,120409409241152),(1351,522479686363349054),(1352,1035949424760234190),(1353,436897546527571997),(1354,1657386792460615728),(1356,74962256293708266441556106),(1357,8892357587952868188354),(1359,8412728726839155589314),(1360,9187505493132019597506),(1361,576511335945879614),(1363,8412728729038447247554),(1364,792354166447780901173491785760),(1365,75264044855604722401665196),(1366,12953518129),(1367,136903694680169),(1368,1695939),(1369,7121280980950504038572),(1370,136353871380600),(1372,12953493680),(1374,62871522186868501603516555),(1375,16617195862012337906097615151594356742),(1377,15101239507),(1378,873801143792525446),(1379,36574175471427284732862526),(1380,8892357587952331268290),(1381,1121529363693240532),(1382,931042135182631542382517485616),(1383,8855473083357954695207),(1384,16107962497),(1385,15101264077),(1386,199027308986435),(1387,100617260679225),(1388,599232802892935526924194168989),(1389,36574286124867380379582496),(1390,38690090776630969282052128),(1391,15101296841),(1392,8412728721890346549405),(1394,544998782736515128),(1395,131953945788528),(1397,27918336062),(1398,38690090862199362336251929),(1399,1504253408134668358),(1401,12550455324),(1402,4722888963654916128830),(1403,68917073748282959448973457),(1404,4464621029226359275576),(1405,436884901674221593),(1406,235851083300934),(1407,9187564043226314367183),(1408,12483346460),(1411,576524531226345534),(1413,4169446089253357748241),(1414,127007486197895),(1415,436899197137535038),(1416,12987016787981838319633),(1417,111225344855148633803726895),(1418,11806208975238510936093),(1419,299615645683329272013247643682),(1420,1630365194696540234),(1421,4464548963385447268384),(1422,8412728726838417309849),(1423,4464548965035184619582),(1424,9187568552323835166893),(1425,316947410253454002462005059616),(1426,11806461178467313950752),(1427,4464548965584470523936),(1428,127007553347719),(1430,1085494518957400233),(1431,9187573055923462529205),(1432,30225396227355194209665034),(1433,106115221495953),(1434,12282052672),(1435,4464621008333423632416),(1436,2271889873847502041422045460684834),(1437,508942496047685664),(1438,75264044999737504878420162),(1440,12618090910408166268998),(1441,132506252337354),(1444,118761685926023),(1451,118203473354823),(1452,7140022264638931450027757563289632),(1453,470970902724739800522338860997953651417094),(1454,4722659247634904252433),(1455,8486331036855090659496),(1456,104580717454789901032243264),(1457,1053962173464789127),(1458,8412728729037172129949),(1459,13208413754460270772294),(1461,1121499123901980807),(1463,1121530463137489065),(1464,235851150450770),(1465,8929264587446643253417),(1466,4888640139939974774716667598012592),(1467,1085497266461343889),(1468,1040455772629491847),(1469,1121530463808970968),(1470,129206576603275),(1471,13892198475),(1472,1558298803491651613),(1473,15101263965),(1475,68917073689722417646280840),(1476,1080962878159519873),(1477,194069708595282),(1478,75264192533143952200892568),(1479,96768432259118),(1480,1121530461929537689),(1481,123709823770769),(1482,1121528812863496361),(1483,105565667115071),(1484,15101239504),(1486,1121515068766822581),(1487,12987016787981905813536),(1488,1040450275608510671),(1489,1121528814205984976),(1491,96718234826095207838384153),(1493,124526480408516941180502096),(1494,15089887047995372142626),(1495,15101263953),(1496,11693362447557310902965970623228083159031452336162),(1500,106114483200145),(1503,1558304301117038671),(1504,119857237205085),(1506,1666398390298886226),(1509,35063018219417648874618928),(1511,1585320400987529296),(1512,4169446099150103363632),(1513,127000640020519),(1514,75264524655623515829674192),(1515,36574286174413571739844664),(1516,1085496168627699919),(1518,136904298832025),(1519,9187573055923462873301),(1520,12953452605),(1522,1008923428546789520),(1524,1080987069696835665),(1525,136351992299640),(1526,132503433502889),(1527,12953550905),(1528,123314123386405014953541657),(1530,38689205305894383349137437),(1531,316947410474810426097557692478),(1532,132502896590993),(1533,118761684885575),(1534,8486466158589753491590),(1535,1035927981598785670),(1537,8855306451275415355536),(1540,279807395206457740615961870370),(1541,136904701403248),(1543,1666466560019808338),(1544,13960339651),(1545,702640711069573136),(1546,136903694680181),(1547,136903694131257),(1548,936852638154465425),(1549,14497276099),(1551,106115221545105),(1553,66498742345067553988214924),(1554,4169401060405654708286),(1555,7627077366491404415415201427030088),(1556,109413152407687),(1558,1053944579131490442),(1560,616566986015765833424005963970),(1565,14020102020550821240924),(1567,8929061901823307538601),(1569,1053962173465280650),(1570,9187564043223428407462),(1571,132504104698001),(1572,106114684625049),(1573,1085481872358776937),(1574,9187564045425672847533),(1575,106114214731921),(1576,106115490029721),(1577,106115020071065),(1578,14020070494803673833564),(1580,106115221594269),(1582,12550791334),(1583,13960241230),(1584,8412728728487684751513),(1585,8892357587952868163778),(1586,9187491977384999534737),(1587,4464548965584940433470),(1588,1657386792259280973),(1589,7464226349788575595481029014847522),(1590,68006800228771346648629296),(1591,1089990971021205705),(1593,9187505488733838868674),(1596,9187505488733100589209),(1597,136902151110809),(1599,75264561580636860640370904),(1601,68917073707736817699266700),(1602,74962256293699468737462406),(1603,1049465169229701254),(1604,299616249518869624741316263965),(1605,1612416766616059942),(1608,134706416484541),(1610,1080992019110232239),(1611,188029843734615),(1613,119861331804371),(1614,1558304301452582991),(1615,7121294495598012334134),(1616,12549873719),(1619,1044962122311327951),(1621,12214911030),(1622,15101198425),(1623,12214255640),(1624,869296444452053046),(1627,918831641232777354),(1628,67707557569739948162424879),(1630,128655344132262),(1631,106664373076102),(1634,227055057428550),(1636,14697971846),(1638,1080966174814380079),(1639,15369437304),(1640,1040455772025577647),(1642,1558308699096408138),(1643,12282052694),(1645,117659959230603),(1647,111225898279992691517685777),(1648,1121528813870399654),(1649,1657386792527921232),(1651,8412728726288862822557),(1652,8412584591307564245127),(1655,102266662387880),(1657,864790096045736000),(1658,103915661418669),(1659,7158129430352400302214),(1661,8412526042313250930856),(1664,1085496168627437740),(1667,8523413693231168536710),(1669,121510666248348),(1671,12416573609),(1672,14020034461607198728221),(1673,123157852766304),(1674,15033483360),(1681,105565600006207),(1682,14429929610),(1684,1008908581582119003),(1685,102266796621887),(1686,123709689503900),(1687,129205167054983),(1688,136902151110825),(1689,15100256345),(1691,127005405601927),(1694,8412728724089973784721),(1695,11812593799),(1699,111225640025577860217970735),(1701,1121520015294005401),(1702,1121528814205984944),(1707,131957033476281),(1710,1116994972370542679),(1711,9150548930945954291766),(1713,9150269683578593550423),(1714,873799495061684358),(1716,1008923974476701785),(1717,1117015867252736089),(1719,10268786742),(1722,1121528814071316649),(1724,1080981022584717456),(1726,120409543729286),(1732,129204428857517),(1733,129204428857483),(1737,15637799081),(1738,70730646931632093517660294),(1746,7121262966551994310710),(1747,68917073743778261719703746),(1748,8412728725739174199490),(1750,1085473625283616831),(1751,14161338506),(1753,136904768495797),(1761,886401642303803698614343491631),(1764,16175112368),(1770,7084252339176946802713),(1772,15100256337),(1774,14020034461607131578397),(1778,1121530463808970936),(1780,873799495061987466),(1781,106664910250122),(1785,9150639029324163661929),(1792,1058472370632253579),(1800,68915893012529460567990440),(1803,68917073748281861346967709),(1806,136355684065397),(1807,9150675030637351862389),(1818,114363102191751),(1819,123708548259985),(1823,136903225057464),(1827,1040432681274720431),(1835,1053941280395296874),(1836,136904298914000),(1838,1026919682631098536),(1839,927840490828922958),(1840,8486430115490425069607),(1841,113262181089327),(1843,102264245706799),(1844,136905372475561),(1845,75264524642109965081100456),(1850,67706708771828323725066272),(1851,8265123215511814979677),(1852,1008905284121591904),(1853,5756032745219017154593),(1855,702645114417979425),(1857,810742502202146832),(1859,1035926881885814886),(1860,9150620988537844391975),(1863,16711983320),(1864,106115489980561),(1866,106115489964177),(1868,14942313113000029519938),(1875,1914089222441812010),(1881,123709555335313),(1883,8412728714190879137937),(1884,70730646931628243549544618),(1886,810742502202245148),(1891,1121529912375124149),(1892,136902151151773),(1896,224307486441571),(1897,9187564041576979857602),(1898,8412728728487013326993),(1899,8043744288724418265240),(1900,106114684674217),(1901,9150418326558640300184),(1907,9187564045425673085073),(1911,9187505493131415617730),(1912,9187505493131415535773),(1913,213862125977699),(1915,132506252443793),(1918,9187505493130475708561),(1919,9187505493132220842129),(1920,75264524628598619060584605),(1924,1117012562409168989),(1931,927827290380312637),(1932,108202661326189092844003375),(1937,6715299469142836846608),(1940,12618550336945597931607),(1945,8265136755452319170704),(1950,1693423836756484184),(1951,1121528813870317752),(1954,2028481148842970340628111674376226),(1956,127006680727726),(1961,1121529912375025817),(1962,13208332681419566997542),(1964,1121515067156136117),(1965,74960116241692341310070841),(1967,1080962878159519856),(1969,1053962166686457949),(1974,1026919682966642856),(1975,108203104088588605979025455),(1977,931005871798895159291025457208),(1978,1080963428250927248),(1979,12215238719),(1980,106115422855313),(1981,981883686357368922),(1983,1116994972370608217),(1984,54408008319310178454085665),(1990,136902151053457),(1993,8043465042452072341537),(2004,1026919682631073959),(2006,1026940026280861894),(2009,1008926175781945437),(2011,1085496168560468137),(2021,599232499111769452597506064552),(2025,1040455771018895529),(2027,96766755168392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577494 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fca0c7c10907e5 0x1ce453e85971572 0x77e0c78b1d041e 0x77a144c1dd1891) (w 0xfc40ba857d0afe 0x5d6065814100ee 0x83c3f98269147d 0x2c7417f822d0836)) (q (w 0xa240c781df1256 0x17640b6820f14ba 0x1dc1f88a5d0a9e 0x504065828902ea) (w 0x740184175841e 0x13a40418065067e 0x11c463d8a7d09ca 0x83c0a0817504e6))) (q (q (w 0x1dc30183e0803b 0x2a2c022401d803a 0x3b6203bc43308ba 0x7400380cb03a2) (w 0x64a0a0c20f0c36 0x1c06581d11572 0x504107861b003a 0x61c49f8cf682eb)) (q (w 0x2ae40ba80850fe6 0xfc40e8814102fe 0x186c00e80070196 0x83c63d80cb841e) (w 0x170c10d8a3e8283 0x73c5688b8908e2 0x5040e881c90386 0x186c00e800704e6)))) (q (q (q (w 0x32a0a0c0cb041e 0x83c167821d0bea 0x26401181a882eb 0x2e24489817508ba) (w 0x7440e481c315a2 0x186c00e80070052 0x5060a080cb041e 0x50430d801d171d)) (q (w 0x7247ac8f6c8283 0x186c00e800705a6 0x244c0ac80cb041e 0x11fa0bac141030e) (w 0x32c0ba814102b2 0x61c5554175841e 0x50406582d305a2 0x1c10781d11b92))) (q (q (w 0x5d40c7c61b003a 0xb4c0c3891282eb 0x504107818f02fe 0xa8c14e8ed682ff) (w 0x2b44238820f0052 0x28620c7c0cb02ea 0xb3c0c786010176 0x244c0a081c91cba)) (q (w 0x2b4422e81590386 0x5fc0e880cb02ea 0x83c30d801d000e 0x70c0ac8e5d029a) (w 0x5040bf81d10392 0x83c00e80070196 0x31b472b401d8c36 0xa3c14e8f5f0c06))))) (q (q (q (q (w 0x7240d580290df2 0x397a065c01d0386 0x1fbc58583990e0a 0x3d7c74186031cae) (w 0x2d8a0a0c0290df2 0x1b3404c80b91a5e 0x50413580bd1a5a 0x70c0e780cb059e)) (q (w 0x32e01481ab0392 0xd5c11784431d11 0xddc361898b0e16 0x17fc4a7874309f2) (w 0x42c04d80291142 0x74003826b0472 0x153404c800d0c06 0x9ac4c380bd1a5a))) (q (q (w 0x42c7ba829d059e 0x26c06580450206 0x52081c0290df2 0x207c25485ff0406) (w 0x50600e8029008a 0x15c45248b0b0ec1 0x23845678e611ef2 0x26401285271d0e)) (q (w 0x43c0888117022a 0x7b426f822f1146 0x1ad44c5870d03d6 0x253c3a1801509f6) (w 0x6ac2ff860312a2 0x52411c86f9000e 0x32c0a0801d0052 0x26c06181030df2)))) (q (q (q (w 0x32e51b80bd0052 0x2e4c17d82fd0981 0x7430f41038a9a 0x50623884c8822b) (w 0x5360c8847d0535 0x31ea05ac0b51075 0x2f444234159839e 0x27e20bac845106e)) (q (w 0x176c167417f803a 0x64e6f988e8831f 0x741f285c115e9 0x129c2bb8b068393) (w 0x744a841df803a 0x291402d8e6083d7 0x20842578c24841f 0x8b640d882b0f3e))) (q (q (w 0x11745ce86e718c9 0x322c2fb42a5883e 0xc562fe80148553 0x521abc5d30029) (w 0x169427b43778b7a 0xf262d284fa86ff 0x521e7c5bb0029 0x7416243dd8b66)) (q (w 0xafe00e82be858b 0x13721f0c5a507f1 0x7426c43ed803a 0xfce00e85e687e3) (w 0x178a1fcc01d0bd1 0x742f24409803a 0xfde2d283f68817 0x163a1fdc5a507f5)))))) (q (q (q (q (q (w 0x74308440f803a 0x107600e86168827 0x184a220c01d0b19 0x7426d444d803a) (w 0x118e00e84d688ab 0x52239c01d0c29 0x742c8447d8ba2 0x12062d28aca88ff)) (q (w 0x882243cbdf0029 0x744924221803a 0x127600e8c268927 0x2baa24fc01d0e85) (w 0x744a744a5803a 0x12ae00e8744894f 0x2bb2264c01d0fc5 0x169463f44cb803a))) (q (q (w 0x101600e840489af 0x31ba19dc5a50675 0x745fb44d98b4a 0x1376518801489b7) (w 0x24a2270c01d1645 0x169464844f5803a 0x13e62d28a7e89ef 0x24ca247c5a5091d)) (q (w 0x7457a44fb803a 0x140600e8cde89ff 0x1c6a191c3230029 0x169470e4515803a) (w 0x149e2d28e1e8a3b 0x2c1a297c5a514f5 0x74484454f803a 0x15ce00e85ae8abb)))) (q (q (q (w 0x28aa2bec01d1e79 0x740c0457f803a 0x6f600e81bc8303 0x3dca2c1c01d1439) (w 0x1694380458d803a 0x51e2d281468b1f 0x2fd22c8c5a51f95 0x745ac4595803a)) (q (w 0x166600e89348b2f 0x1bfa2aac01d0aa9 0x745ae459d8b4a 0x10862d284208b43) (w 0x520f9c01d03e5 0x16945b945af92c6 0x1e603c80148b67 0x2c822dac01d1545))) (q (q (w 0x7410145bb8b4a 0x16f62d28c3e8407 0x522e1c01d1239 0x744f645d19d8e) (w 0x742d285c88ba7 0x176600e87468b93 0x271a2edc9e10029 0x7402b45e1803a)) (q (w 0x150600e854080af 0x1fa130c01d04c1 0x2cbc00a407f803a 0x9de13b80148bc7) (w 0x4aa235c46b0029 0x74026412b803a 0x116600e8458809b 0x522f2c01d1551))))) (q (q (q (q (w 0x169415045e78d72 0xb0600e82c08543 0x30ea2f4c01d1149 0x7409b45ed803a) (w 0x17be00e87ea826f 0x7da2fcc01d12cd 0x169449c41f7803a 0x13462d284d08bf7)) (q (w 0x892248c01d0921 0x16944514225803a 0x4be00e812e8bfb 0x2ec2102c2050029) (w 0x7401a45ff803a 0x93e1278014806b 0x18a303c01d0f91 0xccc00a4063803a))) (q (q (w 0xc1e00e83068667 0x68a0fdc01d03f5 0x169456c41a3803a 0x7d60fa80148c23) (w 0x52309c01d15b9 0x742ef4327864e 0x8261048014803b 0x521a5c5a50695)) (q (w 0x3d4c00a414d829a 0x169657b8ed4802b 0x28ba156c2ad0d59 0x88439741018202) (w 0x12a430c84a68bbf 0x1af42524615808e 0x1f4430a86c68c2f 0x276451286198c06)))) (q (q (q (w 0x186e04980b915e6 0xb0230fc2451911 0x5ac5ff46218486 0xe6422a46238012) (w 0x12ac2768ea68c4b 0x62c2b282168c53 0x22c421e88be8317 0x62e146818a842f)) (q (w 0x15e41b80571075 0x159600380471001 0x178e2f181450bcd 0x1ed231ac2210d0d) (w 0x210a31cc7b709f6 0x1cca322c84509f6 0x160422046478a56 0x2dc4253440f881e))) (q (q (w 0x3dbc409458187ca 0xdba324c8451086 0x192e6798e7901c2 0x216c42e8f6f1029) (w 0x20f431788368c9f 0x24c3e24651908e 0x88436446559026 0x196605d89c08caf)) (q (w 0x197606a8779010a 0x2a2c40f80bd1025 0x10cc28984a70d6a 0x72a32ac655008a) (w 0x224022411f823e 0xc54254881e8397 0x1cbc1668829071a 0xe6441582210dfa))))))) (q (q (q (q (q (q (w 0x2b4c2738c630caa 0xbe42898819104a 0x327c40946678f3e 0x1d4c65882cf1666) (w 0x208406a877901b2 0xe0c1a38b808cd3 0x19a40288e95032a 0x1d4c28984a70d86)) (q (w 0x196440f882101b2 0x208406a8779010a 0xb42028c79f0cce 0x1de41c1c2d30af6) (w 0xb3a2bdc82101aa 0x19465880ab0436 0x10cc2bd81d51b4a 0x1441dd83cd045a))) (q (q (w 0x35406c87790ea6 0x209417c86671042 0x1463cf85131032 0x1e7c1c181d50cd1) (w 0x8b640c88251daa 0x17343978b170839 0x12a424982210b32 0x8e405e828f103e)) (q (w 0x1f0c169848d05a2 0x20ac1fe8513102e 0x1a2c41784331dee 0x20644128eff09ca) (w 0x8b43bc80d51042 0x7f411243bb8f3e 0x20bc1dd81ab1b4a 0x3bfc1fe882b0732)))) (q (q (q (w 0x20843458ef709ce 0x1f0c116877901aa 0x144c40c8825102e 0x3184410422d8f3e) (w 0x1d4c06880d90ef2 0x1e7c40c8825045a 0x197425e405180a2 0x8b63cf80511042)) (q (w 0x7540328cb10155 0x2c7417f841b0706 0x209440c8e370e72 0xb4c054807080cb) (w 0x172c2ba822480e3 0x7f4628828f08e6 0x6ac0f08da51056 0x884417872f00e2))) (q (q (w 0xde41c08ad308e2 0x40c329881b00ca 0x208c04d85a501ca 0x206441288170f86) (w 0x14424d82b50a26 0x19602f822d099e 0x1de40f080cb1025 0x40c569865500f2)) (q (w 0x8b40328051096a 0xbe41c08c830f3e 0x8b40288819104a 0x2a9c02580c080e3) (w 0x34c41e88c9f08f6 0x14440c88251dde 0x2ae40388065045a 0x202420e404b85a2))))) (q (q (q (q (w 0x2eac249872f0a66 0x1cfc1048d5f0442 0x2e641cc83d51056 0x209440b87c30982) (w 0x14424d85131032 0xa3c11c8071045a 0x9ec09a882f05a2 0xb4c0328ab90096)) (q (w 0x12cc1e8802e8153 0x40c054402f954e 0x2ae4025827b005e 0x14440c882505a6) (w 0xbe0388065045a 0xff45cc83990449 0x144c40b87c30982 0x6ac038822d00a2))) (q (q (w 0x36940fe81e11056 0xd0a025c82f005e 0x2ec30e83d1196e 0x2064412804b154e) (w 0xbc038822d00a2 0x24441e8819e8097 0x36940258eef054a 0x20940328071005e)) (q (w 0xbe11680511032 0x20c19f80850061 0x60c238827309d2 0x1d4c0688cae8063) (w 0xafa017c79f005e 0x144c0d5804b8c6a 0xbc40a82950472 0x3f5c6b740518f3e)))) (q (q (q (w 0x35c3a980d30ef2 0x1443cf802f102a 0x20540698779014a 0x20a2028c79f005e) (w 0x20ac1018525059a 0x2e6404483d5008a 0x3b5424d82950a26 0x16942a6881b103e)) (q (w 0x209406d88211032 0x34c3bc80d70ea6 0x1963cf802f102a 0x169403280a70509) (w 0x1d4c40c80db1042 0x34c3bc882501ae 0x1963cf802f102a 0x2e1c47d87f51a79))) (q (q (w 0x1d4c76a805100ca 0x34c06b88210ef2 0x1e7c017881501b6 0x204a017c819104a) (w 0xbe0178051815e 0x36a2032cda709c9 0x1945b284bb077a 0x1c6557847e80cb)) (q (w 0x20e7788b3d19cd 0x1452053c4b700f1 0x12aa054c83d1f66 0x89c2d640ab9262) (w 0x34e4e888628197 0x20f2072c18d1831 0x36e41887a101b6 0x20c209ac1af0a7d)))))) (q (q (q (q (q (w 0x6ac6a641838582 0x7f621e8af8833f 0x2982112c2d51079 0x375442b422781c2) (w 0x3af2113c36d044e 0x1d52116ce8301b2 0x60206cc7a101b2 0x11541f88b9f088e)) (q (w 0x1272142c6c90e5e 0x141c3a442a58dd6 0x170434d42b585ee 0x20dc41e87550ef6) (w 0x132a15fc84b0f42 0x1b5c41042d58b82 0xd0e1368cee867f 0x26521b6c9470791))) (q (q (w 0xde600987db01c6 0xad21c0c5950f71 0xc3432842b58a0a 0xa043b14383907a) (w 0xeee12b85a08503 0xa6a1dec2430b41 0x71c79f8b7b0432 0xbcc00f41cd839a)) (q (w 0x62423a880d00aa 0x232a02acd37034e 0xd343e841899e12 0x185c4ec8cd50d8e) (w 0xf46122808a8433 0x289223acafd094d 0x180c1e48b790172 0x3409482c688f7)))) (q (q (q (w 0x11405c83c90432 0x180c01486f90433 0x28c4f242c788f6 0x2e5c10c40a390b2) (w 0x866163860308f6 0x864093836d0a91 0x2f42b2421988f6 0x2c415f42198432)) (q (w 0x1d5411283a50b92 0x20f44098199070a 0x6941b58054857f 0x73c08f8d371b16) (w 0xac2bb841280ab 0x1c7c14c864d139a 0x260439083df0e52 0x2c43d085c105aa))) (q (q (w 0x2b7c24d868d1076 0x20cc41f88470d9a 0x35740cc83850f8e 0x212c3bd824b1072) (w 0x2d2015c7551026 0xafc01581d1047a 0x348c41a883900aa 0x156254892e8057)) (q (w 0x33ba08fc5df14c5 0x41408582ad137e 0x22d211ec8250212 0x186c42042998b02) (w 0xb1e2b88628857f 0xb5643780471169 0x147424084330531 0x3a1c27683e509fe))))) (q (q (q (q (w 0x1f5445a850705fa 0xedc082810b0212 0x149c5c185548533 0xc045a084331d1e) (w 0x41428385050a42 0xa641f2810b0212 0xb5424f84a50d62 0x42c08487d5116a)) (q (w 0x234a1b6c3b7020a 0x2541b683df8c06 0x11e6043847886db 0x3a0a1b6c36d1081) (w 0x6ac0d985a307aa 0x141c08481050216 0x12760da88d70a12 0x12ce284850712e5))) (q (q (w 0x42c11c8a1b1eb5 0x3a3a25ac109020a 0x2102050c0a108e2 0x2144d744bb876e) (w 0xbdc4c0878d0172 0x12d443b82fd05f6 0x237c24f890d19e6 0x12ec16a836d0142)) (q (w 0x41408581090faa 0x2bc49342f79082 0x127431682fb8112 0x33cc420861b000e) (w 0xb54084810b020a 0xdb405088df104a 0xedc0fc40a185ee 0x142c282810b06ee)))) (q (q (q (w 0x210405e80a083f3 0x44c07187648143 0x166c6e4839903a6 0xb5467985090a0e) (w 0x42408280a11182 0xbde30288b50216 0x118c1e3843307fd 0x166c6e4839903c6)) (q (w 0x42408285090a0e 0x1b2405088c10942 0xa641f082d50442 0xbdc30288b505fa) (w 0x78e1ef850d05aa 0xe6408980870c95 0x78c4678a090b36 0xb5428485070a0a))) (q (q (w 0x42408280a11182 0xbdc30288b50216 0x21020f1c841076e 0x1ecc25088b5016e) (w 0x28605088c1095e 0x1ecc14a811f07bd 0x424085810519e6 0x21040f188d705aa)) (q (w 0x28642080af0142 0x78408980af0459 0x141c2cd8dc90732 0x22d402380a10a12) (w 0x42408288410c0a 0x2bc7c040b78216 0x286c13984330dae 0x235c54785271d1e)))))))) (q (q (q (q (q (q (q (w 0x234c02384a1016e 0x18141db8603116a 0x42408280a11082 0xa448a40b78216) (w 0x269466741138142 0x210430188d30c8e 0x3a1c33f86e3022e 0x65c0898115093e)) (q (w 0x209408481050216 0x12cc46b8029047a 0x44e05080b71182 0x1814146847b1d71) (w 0x8f408980070c06 0x44e42080a10052 0xfd421789b11885 0xa417e831503f2))) (q (q (w 0x44e0508113059a 0xa411e89a51049 0xe1c0bf41e38142 0x333c556852b141e) (w 0x209424f86e3022e 0x8f40898893000e 0x19fc0f180a10052 0x1c4128117022a)) (q (w 0x78e0508029047a 0x142428384690b35 0x44c44980b71182 0x8f400381e311ae) (w 0x233a05bc0a10052 0x141428380b71412 0xafc08280a10052 0x2dc08982b4816f)))) (q (q (q (w 0x210405e88b483c7 0x1ac43ea88930da6 0x8f408980b7093e 0x4240f18e870052) (w 0x28425d810b020a 0xedc05f83fa8143 0x211c0db8830816f 0x41611c81b6817f)) (q (w 0x4261c2819908e9 0x98c418410b8602 0x78e0da847e8227 0x26c20fcc2010351) (w 0x2b0c33b422d885e 0x98e05082e3047b 0x13a42738aa71935 0x284171809912f2))) (q (q (w 0x98e1318a530fba 0x326c20683f70629 0x98e131809509d2 0x25441c80b719ad) (w 0xb8c11e8262851b 0xb8c04f423d8142 0x22ea04fc0950122 0x22ac65c81230702)) (q (w 0x48e1c281990586 0x2644091848510a9 0x89c36a86c90d1e 0x48c03f8d148247) (w 0x89c05d81131446 0xa411e83db015a 0x1c1468091010e 0xe641c28199013e))))) (q (q (q (q (w 0x20f2091c095016e 0x38427a426383e6 0x1c4459a87db087e 0x6641468091047a) (w 0x48e1cc8123070a 0xa661f689cb0845 0x3592091c1231469 0x3841c28199020a)) (q (w 0x1c4459a87db0d3a 0x66404f80070246 0x24411e82e3070a 0x6ac0378012813f) (w 0x1adc34782c50afe 0xf6c18080210846 0x289400380fb010e 0xa3421f83850332))) (q (q (w 0xb8c4b08ad701c2 0x2446d78711166a 0x1a3c2bf4021872a 0xf1c1f680130daa) (w 0x38456b80210732 0x2cd44b08007087e 0x6645128daf0e22 0xa3404882e3070a)) (q (w 0xc341f64021813e 0x28d432b80e30732 0x1be05b83850332 0x242c1408b8b07d9) (w 0x28d41ed8399078e 0xa340438029047a 0x1ba04fc021013e 0x27c04a8021010e)))) (q (q (q (w 0x2154250803480df 0xa41ed834706b6 0xe641808298806b 0x10fc01a8393072e) (w 0x17c037890b0efa 0x8f41ed8021013e 0x8614680870052 0xc0414683db0211)) (q (w 0x24401087db1362 0x10a40224021847a 0xd61ed8301085e 0xd1c24b84890fb1) (w 0x1b0c01a83db072e 0x66401084a70d6a 0xfec1664035870a 0x1f2c24b835f0126))) (q (q (w 0xd601a8025072e 0xd4010822d19b5 0xf6c08589b080bf 0x17c0448045006a) (w 0x45c27d40218042 0xd64e086950d8e 0x17e166814506ed 0x15ca037c0a1120d)) (q (w 0x28417f409f841e 0x4160508676816f 0x24f2084c0a1153d 0x284564410b8142) (w 0x83e0508fac8247 0x2f52116c0a11541 0x284007423d8142 0x2e050800a801f)))))) (q (q (q (q (q (w 0x31ca146c0a109ad 0x28454d42998142 0xafe0508c62856b 0x30c216ac0a118f1) (w 0x28459e42f78142 0xbfe0508ce885fb 0x246a1afc0a11a79 0x284372436d8142)) (q (w 0xf7e05089568703 0x38421fac0a119f5 0x28476a43f78142 0xffe0508ef087f7) (w 0x3972206c0a11d6d 0x28433644298142 0x11a60508aa6885f 0x2d9223dc0a11c2d))) (q (q (w 0x2841e644858142 0x436050810c879b 0x1a7a244c0a11555 0x28413744978142) (w 0x12760508f6c84df 0x3ea21e0c0a10781 0x28447f44b38142 0x12ee05085ea896b)) (q (w 0x25b2265c0a10c55 0x28427144d78142 0x14160508efc89c7 0xe21dfc0a1077d) (w 0x2842fd40398142 0xa6e050829a8a0f 0x7fa284c0a115c1 0x2840f841ff8142)))) (q (q (q (w 0x91e050824683e3 0x3b4a285c0a11dfd 0x28449545138142 0x149605085a48a3b) (w 0x94a293c0a10c21 0x2840a042538142 0x15260508eee8283 0x7d2104c0a10411)) (q (w 0x2840a641f58142 0x15360508f00829b 0x1922aac0a10e71 0x28404140658142) (w 0x28605081cc8107 0xbe41798485057d 0x343c1fa41cd85de 0x175415fcab905a6))) (q (q (w 0x694108817085e7 0x288c5b1849082e3 0x2e405e8d151162 0x20f401486f9015e) (w 0x6ac147801c8423 0xfd611c82d3059e 0x2f122b2c25d16d5 0xedc2b9c2db05ba)) (q (w 0x15d624f870d1066 0x14a4099457b8562 0x277c38e82390816 0x1fe438481d107ee) (w 0x3edc2bd85c10ae6 0x39aa099c553076e 0x88c1db83c9011a 0x4cc44485531f6e))))) (q (q (q (q (w 0xb6440585e08267 0x4cc41943f785ba 0xafe36582be8267 0x22222bdc0211741) (w 0x1842b7862d1746 0x1bc41c58ad50732 0xb5c25384a50d52 0xab4426855305b2)) (q (w 0x6ac0e987590266 0xfde09982ad07ee 0x15bc5d1820b1111 0xe2c56a819d0732) (w 0x1784354867f0de2 0xb5c4b88115094a 0x21342a982dd05b2 0xfdc1118919055a))) (q (q (w 0x15ea105c8650266 0x165639883f78532 0x65c1db841f0431 0x15cc52783f88b37) (w 0x10cc2948889048a 0x21a42bd8ca715fe 0x82c099884d0b36 0x15ce2a983b70792)) (q (w 0x25c435a82b909bd 0xedc1e485731232 0x82c09985530446 0x180c41941339066) (w 0x4ce099887d0417 0x21a416d82d708e9 0x45c05585168ae7 0x20cc105808c8157)))) (q (q (q (w 0xe2c06385588b37 0x1b8c35386f30a22 0xb6416b849f0956 0x21e42cd82ad05ba) (w 0x31e105887d0266 0x55428b810f0351 0xb5c24f85e10dc6 0x82c43e82dd05b2)) (q (w 0x31c0cc813310f2 0x1fe415880aa818f 0xb5c0998879018e 0x5e43a840ab85ba) (w 0xc6c3e58298818f 0x328441941338af6 0x8ae115810882f3 0x1bcc16e8b1910f9))) (q (q (w 0x2ac44081790956 0x2ae419860305b2 0x5e60558095102d 0xb5c0bc847510d1) (w 0xedc419417985b6 0x1bec04a85728563 0x1fe405588170052 0x2ac04388168ab3)) (q (w 0x197c33180ec8ae7 0x16c409c81190b8a 0x293428b88f90b56 0x108c35986af1262) (w 0x21a42b9877f0886 0xb7416b8879012a 0x205c16d80050002 0x22242ac81970156))))))) (q (q (q (q (q (q (w 0x82c26840058562 0x2ac40b85590562 0x2224002857501db 0x23e409c8118800b) (w 0x416e82d70a2e 0x62ac81970156 0x4e433085890a75 0xe2c28b800115aa)) (q (w 0x1c3c35389310de6 0xb6416b86e10b56 0xac417382db05ba 0x16c409c817a8003) (w 0x145c47c8ad50abe 0x1abc49886f3149a 0xb7416c82d70d66 0xac416d800310e6))) (q (q (w 0x137c43e8559032e 0x25443c86030002 0x205c2ee817901da 0x219400288330156) (w 0x120c3048ad48003 0x129427f86bd0de2 0x66416d82dd05b2 0x180c302886d070a)) (q (w 0x600082b11066 0xe2b285630851 0x7ac2c085bf150d 0x244195400588b2) (w 0x3b615088528157 0x2da08cc1c50341 0x113c34441398bae 0x5ee0c3842882f3)))) (q (q (q (w 0x21c442780e30eb5 0x82e06e857e838b 0xabc09781f70c79 0xe64320412f8002) (w 0xb4c1238eda83ef 0xa860e880291572 0x36b20bbcd9302ed 0xabe0148f770052)) (q (w 0x1d52158c61b0189 0x6640d581cf0a02 0x287c16982af108e 0x14ac125840b0e4a) (w 0xabc423884b0b82 0x210c3bd80291026 0xfbc20a832485af 0x325216cc4f705ea))) (q (q (w 0xb642fa85f308c2 0xb660248199070a 0xabc16c832107c5 0x18041e482b1018a) (w 0x10cc23484e485b3 0x27541f98319107a 0x1cd4294890d0a42 0x1704125844d17ae)) (q (w 0x15c416c884b05ae 0xa3c30088450792 0xa440982af108e 0x2243bd8049106a) (w 0x12416782b1018a 0x12601486f9016a 0xa469581c31565 0x2c641a883e8818b))))) (q (q (q (q (w 0x109421385a70606 0x20f402c84e50866 0x12c425789bb144e 0x29445e586fd0936) (w 0x20fc3e38571152a 0xe9c0148049008a 0x16615788470332 0x1e8402c86011089)) (q (w 0x73c062875518b2 0xb3c169828f0356 0x16601480b51a56 0x28ec421802b1a55) (w 0x92c15788470d7e 0x124022877b1096 0x32f2015c0291026 0x210c69583e30252))) (q (q (w 0x211c42586bf1476 0x12402280b5055e 0x12602c82390052 0x61c1f180230341) (w 0x9c40628cef05a2 0x2d4695804904d6 0x33ba024c0590052 0x9ac13880c51b12)) (q (w 0x34ac02c80490056 0x2141f1402b8052 0x1be405a802b0093 0xc5405a402b8052) (w 0x204a015c9bf0056 0xac156805993d6 0x11c4ec40b5816a 0xfe2023c0b50122)))) (q (q (q (w 0xac2dc40b58a56 0x3d543f0402b808e 0xa02023c0e901de 0xac095804d074a) (w 0x31601584a6809b 0x1202077c02b0229 0x88208ac33917ca 0x10fc1f641298056)) (q (w 0x88601584f48333 0x2c3a138c3c116f9 0x2ee47af42818056 0xabe3768536855b) (w 0x18820f5c02b03d5 0x11bc24242b18056 0xb66015868885af 0x82a101c02b0405))) (q (q (w 0xac4d5420b8486 0xb5e16b81fe85b7 0x13a427284b90209 0xb1216bc2d705bb) (w 0xac16142c58056 0x8be015822e8587 0x257a045c02b0115 0xac50242e78056)) (q (w 0xc0e0158b1485eb 0x1b5a18cc02b15c9 0xac249432b8056 0x10560158c2487df) (w 0x1292211c02b093d 0xac25544298056 0x116601584c8889b 0x1a4221bc001086d)))))) (q (q (q (q (q (w 0x44ba44818002 0x124e00086988907 0x1192202c0010809 0xac51944658002) (w 0x129601589c2893f 0x136a253c0011811 0xac00344ab8056 0x12c60158b24800f)) (q (w 0x2512264c0011011 0xac27d44d18056 0x137e01584fe89b7 0x57227ac02b0a29) (w 0x474c415d8056 0x13ee015854e89ef 0x1cfa27fc02b1ce9 0xac58545018056))) (q (q (w 0x145e0158b1a8a2b 0x1fba290c02b164d 0xac2ae45378056 0x130e01584c28a77) (w 0x163a0c0c0010301 0xac57c454f8056 0x15760158a8e8ab3 0x31aa2afc02b158d)) (q (w 0xac2cc45638002 0x15ce0158a928acb 0x16d22bac02b0c5d 0xac318457f8056) (w 0x163e0158c668b13 0x170a2ccc00117e1 0xac2ad459b8056 0x168e01587d28ab7)))) (q (q (q (w 0xbaa2d2c02b0bb1 0x421a42eb8002 0x169e01586ce886b 0x4aa2a0c02b0a81) (w 0xac160412b8056 0x4de01581368583 0x12422d5c0010bdd 0xac0db44918056)) (q (w 0x16c60158b1e836f 0x4fa0bfc02b02fd 0xac2ff413f8056 0xac30345b58002) (w 0x401580628b73 0x276015809c80c7 0x2f420fdc02b03f5 0xac0ef45c38056))) (q (q (w 0x5d6015817483bf 0x7222e2c0011e89 0xac30941c98056 0xcd601583348b93) (w 0x18e20d1c02b0345 0xac01a45d78056 0x27e015809e806b 0xf421c1c02b0705)) (q (w 0xac0fe43d18056 0xb1e01582c683fb 0xa122ecc02b0c3d 0xac23a40018002) (w 0x11d60158580850b 0x47a2c0c02b0ca1 0xac314411f8056 0x178601586448bbf))))) (q (q (q (q (w 0x12a02bc02b00ad 0xac0c1404b8056 0x2a601580a88307 0x25a05fc02b017d) (w 0xac00240978056 0x3b601580ec800b 0xcfa0bcc02b02f1 0x19fc117402b8056)) (q (w 0x1af4214433f81de 0x17be09486868bd7 0x3d22fdc07909c9 0xa405540f58052) (w 0x15362a685128bff 0x321213fc02904fd 0xa424646078052 0xa42de81e6891b))) (q (q (w 0x127e257849e8b7b 0x1a080c10114bd 0x49c6224611985a 0x13944cf84e88c27) (w 0x3142d48b708c2f 0x7ae125813703d6 0x139a2d4c6b50189 0x28408a461f8072)) (q (w 0x95431d40a18a7a 0x12c429d859b0526 0x1e3a08ac1290d0e 0x1e0a06fc76701be) (w 0x289212ac89d0496 0x21451244b18046 0x12842704621815a 0x11641cc8c5e89c3)))) (q (q (q (w 0x1f643ed8e7703f6 0x54444141fb8d42 0x7ec2548d1108b2 0x1f6401489950d42) (w 0xf94094872f015e 0x1b1c05e89650fb2 0x3cc4cb83b702ca 0x5bc301899682cb)) (q (w 0x3cc07b82df19a2 0x186c10c416582ca 0x3dc1db812d032e 0x5944cb80f305be) (w 0x5961f28284825b 0x181436383670fb1 0x2ac43e889970c06 0x3cc0aa844d0de6))) (q (q (w 0x5ca0b7c12d0d2a 0x5be0b782cd076e 0x5ce0798ab110cd 0x265a0fdc3b7132d) (w 0x1bcc1b3887f02d2 0x5cc0aa81fb089a 0x5bc3ec812d0d2a 0x18c29d40f381e6)) (q (w 0x33240794063852a 0x14f42dd856681e7 0x4f4205412d8c4e 0x5a60b18006827b) (w 0x4da0b7c1e10919 0x45c11741738b82 0x34922b3c67f03f7 0x1a2ddc0ad015e))))))))) (q (q (q (q (q (q (q (q (w 0x2bcc5804605983e 0x66c06a80930c53 0x20f40498d128c57 0x5cc425462b8c56) (w 0x1f64081861882e7 0x24c57980af017a 0x2d6a30cc62b1a4a 0x17c40b9884b00ba)) (q (w 0x15b42188a910a32 0x1cbc361838d108a 0x20dc41f87c70dfa 0x4a406288471076) (w 0x126c03c848f0832 0x268c1af810909ca 0x2af41cc83d50796 0x2e401f803d1a5a))) (q (q (w 0x10405680bb005a 0xa401786190022 0x1e82020c62b0336 0x2b402ec75501a2) (w 0x152a1e5c0410336 0x132c1c081dd1342 0xad4035845b08ba 0x15620eec3c312fa)) (q (w 0x3dd44cd44198496 0x172247c375091a 0xdda28cc19b0082 0x92c18c85af031e) (w 0x306c219845d0c6e 0xb9417182f105de 0x3d40cd8029005e 0x172c2b1418f8c56)))) (q (q (q (w 0x1f1c66688470b9a 0x212c09486fd026e 0x42428481cd0732 0xb8e219845b08ba) (w 0xdd414785011569 0x12e405381230696 0xb8c27284e90936 0xf2c28c818f00ca)) (q (w 0x18ac0cd8029005e 0x4fa171c041032e 0xbc62ee85010952 0x24c00980d115e5) (w 0x7741e18c5e86ef 0x2e41bb43cb870a 0x10617180410336 0x104003861b031d))) (q (q (w 0xb4c0d58514831f 0x4c2b6827b1cae 0x3cc3e880ff01f6 0xdcc049869d01ee) (w 0x42428481cd06f6 0x194014845b08ba 0x136207fc6cb015a 0x13a40538485096e)) (q (w 0x29e03280ff09ca 0x1c30d818f00ba 0x3fe315819b0082 0x73c0378cf51471) (w 0x3fc037cc1f1d22 0x104003861b031e 0x187424b40418c56 0x4fc3dc40ff89ca))))) (q (q (q (q (w 0xc9c1db80f48213 0x139410481050af6 0x102082c45f09d2 0x3443d140418112) (w 0x1272068c2290eae 0x4fe0d381a90292 0x1a4036814b0065 0x1d5406e88308067)) (q (w 0x5265fc800681bb 0x10405682791061 0x1a0a5c0891a4a 0x18f4249418f8342) (w 0x7360e980068343 0x2652104c0b90295 0x52c049804105f6 0x5f420e40418412))) (q (q (w 0x338c22080f909aa 0x172c54284c90902 0x163c3048ce281f3 0x8fc20480f9075e) (w 0x273437e871d0492 0x10f421481290aca 0x2ca418f880481f3 0x2bc42240098012)) (q (w 0x1b1c05c88448297 0x1edc06a8791010a 0x128c27a814b8296 0x2a047b1417d9172) (w 0x8260a582d9010a 0x9cc63d81ab00e1 0x126410e8e5680e3 0xb3c0c682cf0bea)))) (q (q (q (w 0x10f4476827318f6 0x82421980891152 0x5660ac80068413 0x8fe05d80930d8d) (w 0x92610484cf05d2 0x1edc3b481cf057d 0x52c1108573076a 0x1eda171c24911d2)) (q (w 0xb8c0e88573057e 0xcaa124c2490296 0x92445c82e38296 0x23b40e8816685f7) (w 0x225c1d1815282cf 0x59c47488b90296 0xbec1048791089e 0x19e4098431f8492))) (q (q (w 0x4c60148023190e 0x69c0e78b110ed1 0x15ec09486c90262 0x23b40b388e9063e) (w 0xbec21982e9089e 0x8243c8814b099e 0x4ca098c2491172 0xc04154413390fe)) (q (w 0x8411784310472 0x1b8c195843302cf 0x22e407784230cfe 0x4cc47081170296) (w 0xa44148131000e 0x19fc37181668493 0x882154c0ef0846 0x10cc14c835311fa)))))) (q (q (q (q (q (w 0x45c0a5887f0552 0x4c4003813311c2 0x4ce12480291052 0x1ad41cc89530e45) (w 0x1e440a580c50442 0x82409982e91152 0x201c19c4133899e 0x1da44748399080e)) (q (w 0x16e42ba822111c2 0x133c45482e90b4a 0x225c10487910296 0x8fc098c1310266) (w 0x10cc5ca88e8847f 0x225c0a582d9173e 0x92609981290d92 0x10cc2238c150301))) (q (q (w 0x5f416c8b9f065e 0x9ac76487b70946 0x4a439786c911a2 0x8243c8823f1172) (w 0x9ae0a58133112e 0x395c3b481d708ad 0x9241cc83a511d2 0x1b24251817d173e)) (q (w 0x225c11f88b90252 0x4ce135814b0266 0x4c409985bb0f6d 0x23b422782e28263) (w 0x4ce10487910262 0x1edc09980b11171 0x4c40bc88ec8267 0x12bc0a582090f22)))) (q (q (q (w 0x69c00341318266 0x5c00c84da8267 0x660e38006802f 0x1a0afc15f000d) (w 0x12ac46141798a8a 0x71e270883a82fb 0xa6a104c10f045d 0x6ac19c423f94e6)) (q (w 0x11d450842498732 0x20f2135c4230d62 0xee400341c7838e 0xb262d982c88533) (w 0x22c2171c53d069d 0x10f4195417d82fa 0xbee533858085d3 0xa1218fc4b31a0d))) (q (q (w 0x14ac07c432787d2 0x23b41d1854081f3 0x227445f88f111ce 0xce622c889c865f) (w 0xd3e5cf82611139 0x23720d2c1a5000d 0x44c16043538afa 0x7d41bbc23906e7)) (q (w 0x4f21bdc19704b6 0x97c18c413d8526 0x8044fd43b99096 0x20f453387268403) (w 0x80618d820087d3 0x7060e083b505cd 0x10cc21e857b1071 0x15ec18d822a85cf))))) (q (q (q (q (w 0xed64c980068457 0x11520ddcbfb0375 0x16aa1cdc39b095a 0xe6c126863d0b32) (w 0x112c148813c849b 0x4a41dc82c10e3a 0x212c2e0825f0f8e 0xa9627b82a4827b)) (q (w 0x101e42582611079 0xd3e130834f11e1 0x10e4fd80431859 0x20f4409813d0c59) (w 0x124c22285aa827b 0x1fa2204c39b098e 0x72074c0e9136a 0x6c41ce85b50576))) (q (q (w 0x211c2b881b50516 0x20fc41b884b108a 0x76094872f0dfa 0x212c4228335108d) (w 0x10c624888b0866b 0xc3a0fcc1f9000d 0x14841fe844b06c6 0xe641e082210b92)) (q (w 0x11140c0430f870a 0x12840a9832b098e 0x212c41d88370b82 0x4a439786c9107e) (w 0x111422581808783 0x1cbc25081530656 0x9bc3c741818252 0xe52222c87b0f6a)))) (q (q (q (w 0x494003444786da 0xcdc3968b42824b 0x14943aa43378786 0x113e21b84f28897) (w 0x115647386d3117d 0x17ca22bc2cb0299 0xb121abc35704da 0x54c41d41bf837e)) (q (w 0x117e33a883688b7 0x167a0dfc241037d 0x11844f2418b8316 0x996132859c88c3) (w 0xc9431f83db181d 0xf4c19182768923 0x11a20e9c53d03a6 0x1f7a191c4e50c3a))) (q (q (w 0x11a21e9c3ed0e4e 0x11f45c843ed88de 0x124e3f2889c88df 0xb9417682df0215) (w 0xb7e31385948217 0x185c23482fd09cd 0x15c41fa831885db 0x10cc09486fd0e5e)) (q (w 0x211c3008617108a 0xe2256c8351096 0x1dea1e2cb93078a 0x11b423444b383d6) (w 0xf62191c3230a16 0x231225bc4e715be 0xbfc18f414b8296 0xafc3658c531022))))))) (q (q (q (q (q (q (w 0x4c446242bf8ffa 0xe5c6148bfe863f 0x10407c814e8973 0x95424980b481f3) (w 0x2d644c8895113a 0x20da12ac24b07f1 0x1326421883b0da6 0x25c42544d98b52)) (q (w 0x138608b877b09b7 0x91c27383410505 0xf0c0f883cb0c2e 0x13ce0e8848c8797) (w 0x211c3bd84191095 0xf0c30f44199086 0x5c60e7817089ef 0x181455c81430219))) (q (q (w 0x65c0e781a702c6 0x69e5bf8a4a82c7 0x26c470086bb04e1 0x86c10e80c1097a) (w 0x76c0ea8cef18b2 0x8bc11c82d3059e 0x58c0038843022e 0x20ec0d3845a8437)) (q (w 0x314361883d034f 0x343c10a842e843b 0x1c30281711d22 0x31646948a6282e3) (w 0x754147884719de 0xb4c16781e103b6 0x76e2588cbc83ab 0x1dec41c894b0331)))) (q (q (q (w 0xf8c04280250126 0x66641e80c51306 0xa020c0c5c10301 0x66410e421587ca) (w 0x8760448f7e8333 0x14a41808717071d 0x2a0c324884314ca 0xe3e1f4883a84e3)) (q (w 0xfa675c803f03b5 0x11f424c842d041d 0x3d411c805f1806 0x33ba010c021045e) (w 0x10cc18685d1065a 0x17e734883b0e4e 0xc6c04989b10cdd 0x83e3118a2481eb))) (q (q (w 0xa410781d11a7d 0xcb601488128637 0x10b634e80850f25 0x3492217c0850d29) (w 0x2c43da44b18176 0x74424482d2897b 0x3dfc2c04489850e 0x148622f845a8a33)) (q (w 0x20f40cc85258c02 0x154c24483c08a8b 0x305c11744898b0e 0xcac08b80010866) (w 0x210c3bd839f0942 0x4a441f883708b6 0x2241e080ef0cfe 0x154c24480071076))))) (q (q (q (q (w 0x20e2000c83d0b0e 0x1514000848989b2 0xa92000c1990c02 0x101c53384c70b82) (w 0x20e441f88371096 0x4a438e80c51306 0x101e21e87f0854b 0xd3c0c4843d07a5)) (q (w 0x161c2a983c08313 0xd3e2a286010332 0x14f40b68db30535 0xd3c41e416d9cd2) (w 0x6000854502da 0x66417d80890a31 0x17c429484d085f7 0x137c0dd8072869f))) (q (q (w 0x120c355834f0b7e 0x100c1b184910652 0x160422f8b9f0866 0x1aa441f88471506) (w 0x108c38680c51306 0x1ce20f84290de2 0x2bbc1a88017064d 0xc2447b8b9f0876)) (q (w 0x20fc42188470b02 0x11c06289830d52 0x2a200bc4230dc6 0x2a604983e31332) (w 0x10cc05480710705 0x1bf4423858108be 0x20f40cc82fb0252 0x20f410e822080e3)))) (q (q (q (w 0x148c0038a65070e 0x12c441d836702aa 0x1bc421186e3063e 0x2a0c42188370852) (w 0x2a402788388153 0x1ad441b88431096 0xb42027c83d018a 0x7442918ab902f6)) (q (w 0x12c41c3845a8153 0x2a0c2c18a651072 0x1c37188371086 0x20f473484230152) (w 0x1ea027c31f009e 0x14342c382a50962 0x664027816d107a 0x1f6a000c0710002))) (q (q (w 0x4166404f810a 0x2274159826080e3 0x74476c80a882f7 0x98600083148377) (w 0x260c5cf84171445 0x327445d42a5818a 0x62441c8837054a 0xc7c06286c31306)) (q (w 0x2f0422f84f4854b 0x6ac2e188068567 0x170c7af42fb98f6 0x2fa411084330932) (w 0xb3c0d5818d05f6 0x636764827318f6 0x2fa41d18f8d0559 0x105c41c818d00fe)))))) (q (q (q (q (q (w 0x260c41b82b31d92 0x984152831f018a 0x1c641e80710332 0x105c044816f0b2d) (w 0xe3a03fc0c51306 0x20f403f80c51306 0xaac6238e8280ff 0x6340eb8452831b)) (q (w 0xe942e8814d0666 0x13d441b84330732 0x105c5e08e6905b2 0x5344c1805e829b) (w 0x20f4130807f018a 0xcb4000819900e2 0x212a02fc8350003 0x1ef2038c77b04aa))) (q (q (w 0x3dfc2b9407f83de 0xe942d3414d8f42 0x6363aa87a1106e 0x7aa0ebc56701dd) (w 0x245c10741eb8886 0x212c295864883df 0x1b8c01488471086 0x126c10142558846)) (q (w 0x1502130c43309ca 0x1afc20c42a5874e 0xace21985a4855b 0xc6238803109c9) (w 0x9aa167c2031075 0x370c41b42fb8866 0xc9e42388431096 0x1a194c085132d)))) (q (q (q (w 0x2fbc5664327864e 0x3334178852b051e 0x210c178c8471096 0x20ec09486fd0e3a) (w 0x1941078103000e 0x33a196c0290126 0xbfc02980b70546 0x27fc0f783171a7e)) (q (w 0x58c10782870c46 0x40c17840538052 0x1c7437e82ad05ae 0xcb4421883b0252) (w 0x14e1668053000e 0x32b2067c60100be 0x92c23f85650732 0x210c09486fd0a56))) (q (q (w 0x29c24681ab1096 0x1a7403780890336 0x58e01486230126 0x136a178c9a30ad9) (w 0x1c044819b092a 0x1224077867f02c6 0xbfe219841882c7 0x33c0b1c1630599)) (q (w 0x1612067c05f0c02 0xbbc079856d12d2 0xb94006801105c2 0x1a067c0cf062f) (w 0x7fa196c1db04aa 0xcb418a433387da 0x164c060432d8176 0x123a082c2d7020a))))) (q (q (q (q (w 0x194156434f8206 0x1c12a8105069e 0x196014832d07d2 0x14ac082c3a709a1) (w 0x4c3e886c70fe2 0x26c05d8085085a 0xd3e0e78006865b 0xd4602484b10559)) (q (w 0x73c0528fd70181 0x212a052cc1f081a 0x211c422883712de 0x113c5b341cf9072) (w 0x31a41d383091756 0x23a40c98769112e 0x64e37e88d111da 0x41641b81050ea9))) (q (q (w 0xfd41cc8cad0ab1 0xd8e295857109a2 0xd9e094872f0dfa 0x227445f82a50edd) (w 0x2940c9884706ce 0x20e421186e30252 0x1b8c0e783270112 0x22441c83510846)) (q (w 0x13a2052c84300ca 0x10cc0c9cad307b2 0x34b4425824b0a9e 0x1be0cd806f014e) (w 0x1c03781cf1085 0x19421186e304aa 0x211a037c0a506a2 0xbfc27240a7952a)))) (q (q (q (w 0x1941a8806f00f2 0x19605282ad014a 0x222c43d836310fd 0x1bf439780651106) (w 0x1be02f80cf0252 0x28d404c82fd02cd 0x20c08b80c1122e 0x19fc1e280310052)) (q (w 0x210c21186e301de 0x20c30081ef000e 0x141406040a58052 0x39641a584e4819f) (w 0x132441c416788ba 0xa431180cf02ce 0x180405280c50d6a 0x20e422e80fe819f))) (q (q (w 0x3fe06286b50992 0x29406780071cc6 0x11742fd40a58c02 0xc5c05282cc819f) (w 0x185c23682ec814b 0x20e415984e4839f 0xe9c1c684b10936 0x211c41b88450eaa)) (q (w 0x1bf43978323039e 0x95642180a50252 0xc0458c81f70719 0x211c4228a830aa2) (w 0x3bc33f80210bc2 0x1bc4094872f0dfa 0x125401483e90852 0x20c1f48103000e)))))))) (q (q (q (q (q (q (q (w 0x8612a80a50052 0xe841ce829708c9 0x11641c6811f0802 0x211407f87a10aba) (w 0x1bf42ee88471076 0x141441b81290e5e 0x126c052802104aa 0xe9c1c540ff8a16)) (q (w 0x1d541a6885f0a1e 0x20ec41b8845020a 0x31435480ff108e 0x95405284290de2) (w 0x20d4010c8430042 0x20da037c05f00de 0x9f473140ff8b4a 0x7de0dd800709ee))) (q (q (w 0x8ba037c06f00be 0x27c425819d1352 0x1c246816f0356 0x19fc0f882a10162) (w 0x27e01484f701de 0x5be41d8bbf1089 0x147424d819d906e 0x27c27b80c50d86)) (q (w 0x11ec4c48484813f 0x19fc2704255856a 0x5dc05442a181de 0x210c04f82a1000e) (w 0x1be41a806e813f 0x5de1e183bf0a91 0x342c26b82cf1071 0x144c12382cd0936)))) (q (q (q (w 0x1b0c0ce42a18a9a 0x13dc123849b018a 0x212a0cec2a10a26 0x10dc54542a18966) (w 0x7240ef84ef0db6 0x211c425883b0b82 0x17f4152c0c50d6a 0x20e4211870d0567)) (q (w 0x154c28686010456 0x1afc15042cf859a 0xa5c25342a19072 0x149c27d84730212) (w 0x102c27285350936 0x92c219844908a2 0x211c42581730b82 0x4a4397871d0f8e))) (q (q (w 0x5ce044819b059a 0x1c340b982b31071 0x18042a9850d0846 0x46c0034173859a) (w 0x5ae0b580068237 0x1a0cdc1d1000d 0x49c00341a98352 0x70e0e18006824f)) (q (w 0x1a0e8c19703c9 0x155c003416182c2 0x92e0cb8c0283cb 0x1a159ccbf000d) (w 0xdc400342ed98ba 0xbfe687800685fb 0x1a18bcde9000d 0x34fc00343279bd6))))) (q (q (q (q (w 0xd464fd80068697 0x16421b1c19716bd 0x1b2c0034367832e 0xe0e5f6800686e3) (w 0x1a1c3c19713e1 0xc84003438b9d22 0x43608680068643 0x22821cec93f000d)) (q (w 0x391c00343a1832e 0xf4e3e680068783 0x1a1f6c74f000d 0x65c15c425984b2) (w 0x10063df80068573 0x1a201cbff000d 0x65c1ba440b936e 0x7d60fa800686eb))) (q (q (w 0x1a106c20d000d 0x2de4003440d958a 0x10663118006882f 0x1a20fc707000d) (w 0x186c003442d944a 0xbce1798006886f 0x1a227ccbd000d 0x464003408d811a)) (q (w 0x114e2de80068233 0x1a050c0a1000d 0xb8c00344598c26 0x4fe09f800685c7) (w 0x1a143c287000d 0x8fc00344658c42 0x11b62798006847f 0x1a0cbc1971e91)))) (q (q (q (w 0x994003437b86f6 0x10e021800684cb 0x1a23dc7cf000d 0x83c00341db83b6) (w 0x120e25c8006841f 0x1a0e9c1d3000d 0x80400343e987d2 0xb2616480068403)) (q (w 0x1a18dc31b000d 0x2a400342bf857e 0x7be0f780068153 0x1a246c73b000d) (w 0x4407940078376 0x1040a74011801a 0x53e2a380b681e7 0x940d4856b072d))) (q (q (w 0xa40ddc20f0046 0x29bc10d8754891f 0x4a407786fd0cfe 0x211c421883d0c02) (w 0x86e2478ab11096 0x20f442580f9108d 0x2d2247c83f0f8e 0x2ec21740b58b4a)) (q (w 0x1fc4203855e8923 0x2143ed87d10d3a 0x2d2203c0bb01e6 0x101c6b581290e3a) (w 0x86c02f80f30082 0x105425784bc816b 0x239c4718895087a 0x17c07980b51186)))))) (q (q (q (q (q (w 0xa8c08640b58436 0xe2c30280c10286 0xa420c828708f6 0x3400884028287) (w 0xa8e247805e850f 0x22dc44a83a30b61 0xa8c46188e711c6 0x86c02f80f3016a)) (q (w 0x65406482aa816b 0x311c55c806d0b3e 0x1f62036c3c703c2 0x18400940c98b62) (w 0x65406487f0832b 0x1d2a064c0f3010a 0x118c030876f05b6 0x3240208d6b1f26))) (q (q (w 0x1b2403680411c02 0xc6c077867f0252 0x20f402f80b50c02 0x37e21780de8193) (w 0x380403680c91186 0x1b605a805f0082 0xb4c08b8239067d 0x180405a81e10286)) (q (w 0x223c03085b08193 0x399c079889d0eba 0x18040648007107a 0x1e03680b500be) (w 0x16c42b283991895 0x10f40f082d30472 0x1d9c1d285b080c3 0x225430088b700c2)))) (q (q (q (w 0x1b400388c311ce 0x1e02f80f3016a 0x10aa002c3e50009 0x18047c680c11d92) (w 0x1c02f80411c02 0x38041948224800f 0x1e02f80070082 0x180400384d90599)) (q (w 0x76a003c05f01e6 0x402030c3e90176 0x1b60cd80a905e6 0xbf413d84070921) (w 0x1841a786051572 0x39fa05ac06d0052 0x2d406f832d0162 0x1c030821100da))) (q (q (w 0x2d602f80bb0052 0x32673f80851cf5 0x16dc0c380230231 0xe2c30280b11472) (w 0x322011c0bb02b2 0x2ec05a80230162 0x8e003805f0422 0x1f5c45b80f91175)) (q (w 0xd4c0b88be90b62 0x1c74108832f087a 0xa403080230252 0x17c003806d01e6) (w 0x3045dc83de816b 0x5643028cdb0132 0x29a060c0410052 0x3d7a053cc7b0356))))) (q (q (q (q (w 0x39fc1c68ec906e2 0x3045f480a71f26 0xc7c03680b5091a 0x4a439786fd0422) (w 0x1c01480610046 0x12840b7402380be 0x20f421486bd1076 0x3543bd406d906e)) (q (w 0x20f41f187a1010a 0x2d602f80a78162 0x8bc41d823903a9 0x19fc094872f022e) (w 0x1c18f802301de 0x2662003c843016a 0x89406c8023810a 0x17c003883d0183))) (q (q (w 0x3b241b8810c800f 0x128410140c9891a 0x180406fc83d1076 0x3e602f80f3059a) (w 0x12407984751075 0x1260208a670542 0x2a62080c31500be 0x20d4003845f015a)) (q (w 0x892086c399107a 0x33bc55c8c5303c2 0x1c0868fb70baa 0x17c07980f90b62) (w 0x212c080883b107a 0x33bc0728e94821b 0x3543bd8c4f04d2 0x43406c87a103aa)))) (q (q (q (w 0x212c41d85b10732 0xc7c094872f107a 0x40402f80f301f2 0x3047c6842a81cb) (w 0x17c0728ec9107a 0x9cc00480988203 0x20f441d80c103aa 0x1cbc18f80410052)) (q (w 0x17c07c80e50252 0xc32004c007016a 0x3ecc0ea841504e6 0x20ec423883701b2) (w 0x5b418f8041107a 0x394094872f000e 0x40405a805f01f2 0xbc00040078012))) (q (q (w 0x601480071032 0xccc15083cb028d 0xf2441a8617039e 0x1bc0008601062a) (w 0x2602a87a0800f 0x8ac0b980450106 0x1b0c01488351076 0x403782cd018a)) (q (w 0x17e00084f7000e 0x155204cc00700f6 0x15441c6839913fe 0x25a05ac00105ae) (w 0x3574038811d17a6 0xe2038c84b0ef6 0x7fc05a88470786 0xe6422800100e2))))))) (q (q (q (q (q (w 0xeb41ca8405192d 0x15c41c683990766 0x5b404188470aa2 0x1ad433f80390bba) (w 0x3bc37e871d0e5e 0x3d40228129018a 0x20fc3aa88450132 0xf1402f80070052)) (q (w 0xf9a003c00100de 0x2ac4003405f8062 0x180427b8052800f 0x67405240538002) (w 0x14e000805300df 0x402984f7059d 0xc402e877a80a7 0x41e280530106))) (q (q (w 0x5441784031800e 0xb9417080111822 0xc61c280010062 0x427b802100c9) (w 0x4256831480a7 0x1cbc38e86fd0072 0x19fc06286b50252 0xc402980f301de)) (q (w 0xc600084f7000e 0xc404181cf00bd 0x1c0008041078a 0x58c0004007906a) (w 0x40fb80070c02 0x314411982d08063 0xa244258501051e 0xb340b9851d0936)))) (q (q (q (w 0x11b201cc0310002 0x20dc3aa825500b6 0x5cc13e80070542 0xe40188001059a) (w 0xe603780008063 0x11da029c2731a95 0x59c0498c65173a 0xa9a02ec00108ba)) (q (w 0x10e40f684e5157e 0x109400280770616 0x17402283e5050a 0x20fc41d88370ef6) (w 0x400380290f8e 0x14c06286c30d6a 0x18040b680058a5e 0x40188039059a))) (q (q (w 0x27c0324031906a 0xe641a80010062 0x14e2d18d330631 0x211c3aa8ccd0a29) (w 0xfd4029831480bb 0x15c409486fd0e5e 0xc44258845108e 0x34b43a4405f8002)) (q (w 0x412c82bf130e 0x279c24d84fa80cb 0x6c402e815707f6 0x1bf4286808900ca) (w 0x15c0aa884b0252 0x20ec42f84eb0ae2 0x421486f1106e 0xc42032c845108e))))) (q (q (q (w 0x41403883a70a66 0x1aa438e81710eaa 0x3bc33f80c50d6a 0x4a400388370a1a) (w 0xe44258031108a 0x1124228848080df 0x55c4f3813703be 0x1943bd806f0362)) (q (w 0x217c27886db0d06 0x17c41d8057069a 0x20dc2b883f500a6 0x20fc422884b108e) (w 0x4a439786fd000e 0xe428684290de2 0x1e82029c0010062 0x7c4137883b0c2a))) (w 0x2fc001106e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033966778),(1,9187320822454533054599),(2,41377089719106691215885972566436634679),(3,113812407009335),(4,12765984654307325861975),(5,98967590600839),(7,98967590600843),(8,1597611),(9,79174099320848),(10,1121515066619011186),(11,326709292092749579989639204380625372569632),(12,132503030833198),(14,5030631863654232591390312927346721),(15,109962371203209),(16,616566683599811945138379767863),(17,12483535001),(20,1581239),(21,8264961050187745640480),(22,123708951314577),(23,12214255649),(24,129205569798199),(25,7674746338161263214726),(26,579425458335422223084186812463),(28,1117019164378611767),(32,1761313),(33,70730683757550851753033774),(34,14362787926),(35,1612415116274950179),(36,9150593969138767945761),(37,35738154893360),(38,37222724827711275799777736282075684896),(39,123155571097696),(40,12215099446),(41,9150666031136087949367),(42,1558308699096408093),(43,8043708259922432843818),(44,14698364982),(46,8855274904083294183471),(47,72845381564144219176771691),(48,8634112168222302584878),(49,3689785699642175127581),(53,1085491219214647472),(54,1053965472738427066),(56,7627032855660800925140297167069239),(57,22747295638928515625991175329813794709895165632544),(58,1035928528602734689),(59,103372345069028727178813531),(60,995415378846400626),(61,128657491705971),(62,8117414168678488023180),(63,113648177331480814831722524),(65,1121520016166502557),(69,1441187618913452064),(70,1085496166010282030),(71,8043645193034236928064),(78,508960089508675613),(80,5050916748231932685836002540806190),(81,75264524642109967228846195),(83,123160000675873),(84,132504104534062),(85,105565398474816),(89,1008889889078911009),(91,116561924391106),(95,8855301948767379775520),(98,428),(99,262473513724727971823355183114),(100,136902150955054),(101,111829918476946136319320103),(102,1008911882130751521),(103,9187491978484712587378),(104,7084252369418885275673),(105,9150593972439249518625),(109,1008911882130784289),(110,864793392700465177),(111,1008926175781609559),(115,9262120995),(116,11142914320168420458531),(118,70730204191755526925606976),(119,432),(120,106663836205190),(121,704545),(123,15234842758),(125,106663970422918),(126,106664238858374),(127,927843784732639319),(129,1013429776818602129),(132,1117024659453141020),(133,136355549864131),(137,105565599793213),(138,117270269065080567744446496),(141,100616656707630),(143,62129588371516),(144,1116994972370346041),(145,1085491219483205826),(146,1053944579668107310),(147,127005875298350),(148,413),(149,7895909108658951815200),(150,9187564043223495475315),(151,136129065503719165595781142110711018946585),(152,128655813328993),(153,11812519982),(154,32702437332454480851705718958408879864043574444066),(156,9187582042779671871669),(157,1085491219684065304),(158,337597330264136146006433222537138441560096),(159,101716906524718),(160,9187491979033058680977),(162,15705358563),(163,74962256293718162583183475),(164,132502560841774),(165,128657893703713),(166,9150422815862736822304),(167,9187564044324886380738),(168,132506252238926),(169,53332421509152),(173,30225064158939170161885194),(174,91284894117780385517895718),(175,102815948431406),(176,95119232557102),(178,63228026216518),(179,75264487721594174194188403),(180,129204227285038),(181,129204093018158),(186,8855491110955570176048),(187,9187564045425270448322),(188,1121523314097201198),(189,871584749101432031530571120672),(190,569520125960471728564357226575),(191,62129386946608),(192,299616250256924056167893393440),(193,864793387063509024),(194,103371644061172647422779471),(196,7140022271288687837966529754488864),(197,132505111232683),(198,7600896313670597615648),(199,96768433111086),(200,1121528813870252205),(201,8855450584057825001616),(203,127006680727599),(204,123159195369504),(206,9187564042676491272378),(207,1121528814205984817),(208,247613398103517349159771635746),(209,1012671525831125986356962279456),(210,11812552750),(211,12766128797537713004576),(212,11409866798),(216,13577348635934796931113),(219,508942495779250208),(221,1058472370162286638),(222,11806208971389213605905),(223,11806425149669825126432),(224,124523824041332731275378705),(225,106114751766574),(226,1008913531800780833),(227,67707889516568129663852576),(228,544998783407841367),(229,12215066710),(230,132503030603822),(231,1121520016971915458),(232,8855234387083904811055),(233,41377110001512969878821585265108074542),(235,56628607377455),(237,1053956124741550126),(238,8892344071655555350721),(241,13577312602188096741423),(242,129203757473838),(245,544998782669348889),(247,581901339742469333907160662062),(248,1085491219952844953),(249,9150666050926625734753),(250,8892371076209278074926),(252,8634058125027579314222),(253,1396172513092231215),(254,4464621029226963460152),(256,70730683825120790692945966),(257,63228093358167),(258,75264524642110517722882162),(259,1116998272919207993),(260,170435509944375),(261,11806208971389616201745),(262,8892267506062165671982),(263,8671005656369452859438),(266,517967289569173578),(267,9150593986729276547159),(268,1040449174217056302),(270,1117010917570912345),(272,53332220182560),(275,1008911880117485601),(276,702645114417717281),(277,8671010169866900070594),(278,1121520016837673154),(279,170428060852262),(280,8634112177563386011744),(282,1085491218274975889),(286,9187564044875917402320),(287,75264524642084675642540078),(291,1121528813467689154),(292,1121528813869211697),(293,8855306451275012505647),(294,479134189942218013732409561801003679088665),(295,9187564043225575850098),(296,8560329705974666903686),(297,8892344074953217671325),(298,1085491219684409501),(301,127005874454574),(303,1116998273187889209),(304,1013373144184594519),(305,74962256289213461497831558),(306,9187316318854703898670),(309,8486484171882576412759),(311,1085491218274820249),(312,487324397170810262814566228936920228356143),(314,1121523315305160857),(315,5050916749138885196864423306862706),(316,837755302798958625),(319,1116999372497830022),(320,53332421525578),(321,9150598488137800417432),(323,126456924913710),(325,13577312603837364183087),(326,9187564043225978830963),(332,1121528812326428718),(333,9187564043223227007144),(336,9150548933144977760311),(338,5030631858817791123435817983049815),(340,75263602232838234902552614),(342,74962256289207963939438647),(343,15053047625036465766440),(344,292766964819165209),(345,106661890015278),(346,1085491220020125890),(347,864793941785714721),(348,8523413693780991590447),(352,35738154893344),(353,1441187618913386528),(354,1441187618644951072),(355,517976086736068650),(356,614090803558139171936909811758),(357,1121528812863619241),(358,1925234),(362,1121515617918664857),(364,53332488683552),(366,1013428677307285661),(367,1121528813870309583),(369,9187564043225038725166),(371,8523328109439380889689),(372,544988887333396512),(373,297135835857889432578000748568),(374,12550717486),(378,35737349390365),(379,75264524660127665011499202),(381,8486484177935997493335),(383,12416524334),(385,1441187618644819997),(386,856725237389638863760793460790),(387,481935193746874447),(390,963872585040011353),(391,33068805254270961505160498141812225759252645675014),(393,13208413748962376736809),(394,1794162),(395,873799495061684270),(398,109412029935226482185691215),(400,1040455773166034990),(401,1121520016971808913),(402,8486475169637500305608),(403,106664909946926),(405,53332421574688),(410,9150666053125850161212),(411,9150670556728431222991),(412,74961001415156162498355282),(413,136903225057395),(415,3758546982),(416,8892384607351407771849),(417,9187316319954417287321),(418,129206509420683),(421,11812266030),(424,127005875322926),(427,1121523862712033394),(428,129207314809039),(431,1013426478418247825),(433,8486331036855090610223),(435,569508639911113083534466506799),(436,1116992769656299574),(437,106664104796294),(438,1085484072456282306),(439,1008889883777048600),(441,7084387479601428234272),(442,74962256122560481793802287),(443,7084387495550453817376),(444,8265006115324433580065),(445,4888632700813504772400412660973600),(447,134704402956403),(448,121510599155912),(449,132503433453614),(451,75264524655623515695136815),(454,114861530536284879497953360),(455,106394622720074104972984352),(461,1585320400450592800),(462,132502762119214),(464,70126220807211690409508911),(469,103372308143979643743690822),(474,127005874331694),(475,1532018),(476,9150449853955188875352),(477,4464404825654161514513),(478,2398324453402418028561),(479,9187564045424062472386),(480,1040432681274720302),(484,15705333875),(486,1085484072456175761),(487,15235178610),(488,11806461178467179749408),(489,129206509297710),(494,16443531378),(496,119860996235379),(497,14698365062),(501,1008911880117420065),(502,986402130733039662),(503,66528238829624),(504,1585320401323098144),(505,1693419988130136120),(507,9187518998432672481474),(508,1693419987324829752),(511,1121520016233611421),(512,1085474173093027886),(514,7707612789455434058513330266013768),(516,123323420653510604347793440),(517,1035930730847363118),(518,873801143523786798),(519,61146921975065661993044060364001869858),(520,1085491219147350155),(521,208914994790492),(523,1040455772629164078),(524,1058472368484212782),(526,208914457788476),(527,127005002620974),(528,103371644007129452095668311),(529,420),(531,188022394642502),(532,416),(534,113808715595822),(536,8634085152673193787484),(538,15052993577442018517068),(539,14429937710),(544,1657386792527921200),(546,8892366595144202551320),(547,1085484072321990850),(549,8302021228152803762192),(550,424),(551,128655344058414),(553,594267440659900174887608541230),(554,846825948758500339643409162319),(555,9187564043225643221106),(556,9187564043223428407342),(557,981886979858366496),(559,1080977172749623377),(560,1121528812796452979),(561,1585320401323098192),(562,113809990819886),(564,1013431426891710658),(565,9187564043226246914162),(567,1121513417552896114),(569,208914994659388),(570,63228026224727),(572,9150562459341049888951),(574,136905641074802),(575,1657386792259289136),(576,1824012830304206920),(577,8486434630092149047342),(578,1013431425616593053),(579,9187564043226247241842),(580,8486484176286730633331),(581,8043645190834743615543),(582,136902151053358),(585,9150512885652033036366),(587,69521536658088626178605256),(590,98967926169768),(591,35062427729941510605766685),(594,616566985867583820107105140768),(597,4243215057748501389391),(602,1067469673812541634),(603,8855450586256848289936),(605,616566985646772394158334738626),(607,136904768463029),(609,63778184716348),(610,1540284404713799705),(612,103371644061222681778741335),(613,8892375600152152965314),(614,8043483061248158343201),(616,62129588469840),(619,75264524637605818315497672),(620,8486484171887341363287),(622,132505044328562),(625,75264524660127115255603394),(632,194621209362531),(634,53332488618016),(635,16175079631),(636,1121523865396904051),(639,8264979098123574673440),(640,66528171753532),(642,1121520015293784209),(643,75264524642107217510154355),(644,1013424278791012509),(645,1121520017038917777),(649,1121528813467697346),(651,544988887132012576),(653,128103306305670),(656,8855419053361532248096),(658,8855495614555197546528),(663,1121523313761656947),(667,62129588273200),(668,13282196222757367775272),(669,35738154827808),(671,487304290122605574901487157182466651111458),(672,3948067152569081397327),(678,1121528813467484317),(680,119859250954333),(684,544997684231733304),(685,1020135437826175646525613670425),(690,66527433523256),(697,53332219789341),(701,127008090284239),(703,6174761042),(708,96722588789153246367678496),(709,1121528812863414441),(710,113648177709826069249294392),(713,126458200187019),(717,35737886392352),(720,292764765259038737),(722,56630755123279),(723,53331682918429),(725,123323420558933362301591584),(728,544988887333396560),(730,20106865615957339651758356902892077090),(733,1761437),(738,247617327739620402358680616994),(743,13724918087124272185396),(745,292764765258981393),(747,70730646652354481600380956),(748,36574249208846389268971549),(749,1121523863517569138),(751,517973337956999210),(753,75264524655616365983866994),(754,96722920708922994317451296),(755,9187496482082192269426),(756,13577312604387052888081),(757,347),(758,1711431637659377756),(759,321),(764,36574286205931623916429337),(766,1666451723256750181),(767,12282208320),(771,9150666051476381581446),(776,1053944578527281198),(778,58829979639837),(786,1585381974309830688),(787,136905372786883),(788,1097756),(790,544971292731113504),(793,113643491624268673533354039),(797,14315123789751604543522),(798,15089887040847405711394),(801,3547439),(803,108203325485551235583762470),(807,7261682063566002567025611843829807),(810,119309226369078),(813,3186987),(818,3350827),(824,3285347),(831,3547447),(834,9262121061),(839,3547457),(841,9187564039927309738191),(842,126453099315302),(846,131950657454192),(849,1013422628717961364),(856,3449175),(858,3514711),(863,1117010367815549017),(865,3514715),(867,128652122570858),(872,1080969473349263407),(873,12618090917005437362255),(879,34156102421720198575005713),(881,3449191),(888,3416427),(889,3481963),(897,1008923976758403161),(902,3449203),(907,1085496168627699915),(917,132504104689837),(926,130306088231117),(928,123709823844433),(954,83572145831960),(973,15101198429),(1000,113258959781966),(1004,119856029548634),(1005,123154564431968),(1016,136348703965304),(1025,8634112154473641828406),(1038,1585320401054203933),(1071,13355951674954057736271),(1082,824212062485094428),(1146,1085496168560730313),(1152,123155839500384),(1154,9150621011627119288416),(1157,1008911879848984609),(1159,299615645461891771489036132384),(1160,136902151200949),(1167,8043428983966091452445),(1174,12885999680),(1175,1558308699163549783),(1176,3481959),(1188,11142297321521979711530),(1190,11806425149669892284448),(1197,11806425149669288181789),(1200,106664641511558),(1208,28724166703),(1214,132506252411087),(1215,117657006293078),(1217,3514721),(1222,34156102421711951902400544),(1226,105562378387520),(1227,12483379334),(1228,12483534982),(1238,837748703111946289),(1244,1053928081825964123),(1248,100064820248630),(1252,9150593984536427307062),(1260,12550455386),(1262,557138306461838821665126088838),(1266,1121528812863561843),(1271,127008023118031),(1278,8560329705974331482318),(1279,15101190349),(1285,1053928081825734717),(1286,15503745190),(1291,74962293200719305290121384),(1297,123159933321309),(1312,8486466127797655748697),(1315,1711434386572542012),(1324,1116976274834137143),(1330,13208332681418425950255),(1331,1117015867253014617),(1334,129207314800838),(1336,1116999922856960055),(1340,132505044328583),(1345,1053968769125081187),(1348,1085469776858718353),(1350,120409409241152),(1368,1695939),(1385,15101264077),(1387,100617260679225),(1389,36574286124867380379582496),(1395,131953945788528),(1405,436884901674221593),(1414,127007486197895),(1417,111225344855148633803726895),(1420,1630365194696540234),(1428,127007553347719),(1430,1085494518957400233),(1432,30225396227355194209665034),(1435,4464621008333423632416),(1436,2271889873847502041422045460684834),(1437,508942496047685664),(1441,132506252337354),(1444,118761685926023),(1451,118203473354823),(1456,104580717454789901032243264),(1463,1121530463137489065),(1466,4888640139939974774716667598012592),(1467,1085497266461343889),(1469,1121530463808970968),(1470,129206576603275),(1478,75264192533143952200892568),(1484,15101239504),(1489,1121528814205984976),(1491,96718234826095207838384153),(1494,15089887047995372142626),(1495,15101263953),(1503,1558304301117038671),(1511,1585320400987529296),(1516,1085496168627699919),(1518,136904298832025),(1520,12953452605),(1522,1008923428546789520),(1525,136351992299640),(1534,8486466158589753491590),(1541,136904701403248),(1545,702640711069573136),(1553,66498742345067553988214924),(1569,1053962173465280650),(1574,9187564045425672847533),(1578,14020070494803673833564),(1583,13960241230),(1605,1612416766616059942),(1611,188029843734615),(1621,12214911030),(1634,227055057428550),(1642,1558308699096408138),(1643,12282052694),(1648,1121528813870399654),(1655,102266662387880),(1664,1085496168627437740),(1669,121510666248348),(1674,15033483360),(1686,123709689503900),(1699,111225640025577860217970735),(1701,1121520015294005401),(1702,1121528814205984944),(1707,131957033476281),(1713,9150269683578593550423),(1714,873799495061684358),(1716,1008923974476701785),(1717,1117015867252736089),(1722,1121528814071316649),(1724,1080981022584717456),(1726,120409543729286),(1738,70730646931632093517660294),(1772,15100256337),(1774,14020034461607131578397),(1778,1121530463808970936),(1792,1058472370632253579),(1818,114363102191751),(1823,136903225057464),(1835,1053941280395296874),(1839,927840490828922958),(1841,113262181089327),(1844,136905372475561),(1851,8265123215511814979677),(1859,1035926881885814886),(1881,123709555335313),(1886,810742502202245148),(1896,224307486441571),(1899,8043744288724418265240),(1907,9187564045425673085073),(1913,213862125977699),(1915,132506252443793),(1931,927827290380312637),(1932,108202661326189092844003375),(1937,6715299469142836846608),(1940,12618550336945597931607),(1945,8265136755452319170704),(1951,1121528813870317752),(1962,13208332681419566997542),(1967,1080962878159519856),(1980,106115422855313),(1981,981883686357368922),(1983,1116994972370608217),(1990,136902151053457),(2011,1085496168560468137),(2025,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577494 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5423482b50541 0xe447a884500be 0x1c000803100a6 0x11403c82b480cb) (w 0x17c032807b00e2 0x4a438e8007108a 0x3bc33f80c50d6a 0xc400080530052)) (q (w 0x1e6a01cc8350072 0x1cbc294838d13fa 0x59c09484d10dfa 0x211400080390792) (w 0x211c3aa83a70062 0xc8c18a8007106e 0x14e00080390042 0x401c80050041))) (q (q (w 0xa5c2e7400580a6 0x126c3d0811f0bda 0x1774000850b0a0a 0x3242a8838c80bf) (w 0x17c3aa805d074e 0x217c27886710e2a 0x10a437e872f0de2 0x33c02283070252)) (q (w 0x20dc029883b000a 0xc40038845108e 0xe4010850d0052 0x176c14d40058002) (w 0x144a003c53d08d6 0x23d400380218a0e 0xc4002819d1f6e 0x204c41a80390002)))) (q (q (q (w 0x7f442340018052 0x112002c83d1086 0x20f40028559043a 0x97c42588471086) (w 0xaca002c0010446 0x1e070836f010a 0x4ca018c0011061 0x6ac33f80398412)) (q (w 0xc4122862d01de 0xd642dd838e80a7 0xb041e386c90226 0x42d087550252) (w 0xc4122800500a6 0x15942dd8a6680bb 0x44c20481a30a62 0x20dc09482c10d92))) (q (q (w 0x43e3883f1086 0x20f4018805d048a 0x440a481c480bb 0x4620c8007800e) (w 0x17e12281d71085 0x42032c24503ad 0x1402e803100be 0x38d2008c0010446)) (q (w 0x2244099836b078e 0x35a42d28149039a 0x106402780b3044e 0x215c07980410446) (w 0x230c03288c310e2 0x402e801110ae 0x2662008c84b000a 0xb040d581130696))))) (q (q (q (q (w 0x459b883080bb 0x94c77b406f80a6 0x6ac08988350eaa 0x25e2d0862d0582) (w 0x1bc4238031048a 0x14e008800100a6 0x88c10780850559 0x180426c80530082)) (q (w 0x1be166805301e6 0xb3404cc60109b1 0x10435f80fe813f 0x35c3b340a581e6) (w 0x26e04d8401088a 0x1bc27b809f01e5 0x1632008c01100a6 0x19401840538b82))) (q (q (w 0x4642588430022 0xe2032c1ab0469 0x3bc33f859b0356 0x252401b80c68073) (w 0x16b201bc7c71086 0xda037c50309fa 0x6d459d81bf0476 0x20fc4188847017e)) (q (w 0x190c09486870002 0xff4175403781de 0x2d601c8830813f 0x18040f740bf8002) (w 0x90c3bd852508ca 0x441e8831017e 0x154c01b40c18446 0x154c01b80c0818f)))) (q (q (q (w 0x33401180da806f 0xde01b80c18002 0x90c064cd4b0ef5 0x20d401c80cf8472) (w 0xc401b801101b3 0x7bc11682dc81c3 0x20d404c860113fe 0x3cc00880370446)) (q (w 0x31e063809981c2 0x15dc2e3852d0341 0x1074239847f0af2 0x1394274849b0732) (w 0x90411d877b08e2 0x7ec0da82430576 0x20fc4218831108e 0x1cbc37e80010f8e))) (q (q (w 0x31c077867f0252 0xde00880370132 0x265c0d580270265 0xfb453681130a76) (w 0x26620c80010162 0x11c406b8eb30ea9 0xb32063c2790f42 0x2640d34037806e)) (q (w 0x11204cc0c50d86 0x10cc15480e18406 0x45c41d84a10656 0x20f442180990c02) (w 0x26616680110446 0x88c022830d038d 0x53c2fb40e5907a 0x20ea07ac2d508de)))))) (q (q (q (q (q (w 0xe4a07cc83d042a 0x38c1a38755078e 0x441e883101f2 0xdc04c860101e6) (w 0x5440bb4099859a 0x11c44be40ff870a 0xdc07f80988203 0xac404f40998022)) (q (w 0x16ec192811307c2 0xe7c022843308c2 0x116c1cd84d90656 0x441f88371076) (w 0x4a436485dd0446 0x2640188601107a 0x29c04fc0370022 0x3cc06286b50992))) (q (q (w 0x20da04fc099013e 0xb32053c8431e32 0x125c289409f813e 0x3fe41a845d08c2) (w 0x1142648835048d 0x26401b822301fe 0x4406286b5013e 0x97c05a4011859a)) (q (w 0xa9201bc0010446 0x14342a980998162 0x4401b883f01e6 0x2141f182a4813f) (w 0x20fc418809f04f2 0x3cc000850d0aa6 0x3b5a04fc011006e 0x2c441d40b58082)))) (q (q (q (w 0x16ec0228adb0942 0x88c12f884b107a 0x127c3d040ff8002 0x97c2e080ff0226) (w 0x88c41e884b1062 0x20ea07fc0c10002 0x2c402285c10bf2 0x88c13782550ef6)) (q (w 0x41642580ff013e 0x1e842ec86010aa1 0x44258831020a 0x100406b8754821b) (w 0x20c408282790f42 0x27e086809f0002 0x27a082c91f0f59 0x2cdc423409f906a))) (q (q (w 0x404f884b1062 0x12c04c8112821b 0x4008850d0aa6 0x20fc122810d01e6) (w 0xc404f8847036a 0x409e40999096 0x4428682231096 0x43601880990b0e)) (q (w 0x88c425825f012d 0xc404c809f0002 0x1260248097821a 0x9bc36180091075) (w 0x26415080c503e2 0x12404b80f30082 0x44111809f032e 0x3ca413a4009859a))))) (q (q (q (q (w 0x150c09c404982f2 0xcec0e683d6812f 0x10b204ccba31a9a 0x25c2fa409f882e) (w 0x124677826d0bee 0xf94262877b05aa 0x20f441d83f7008a 0x440048223106a)) (q (w 0x147c2b640498c02 0x5ac1ae834503ca 0x31435a8048812f 0x436290883c8093) (w 0xaca024c0490c02 0x3040244119815a 0x12d404b842c8093 0xd5458682ef05f2))) (q (q (w 0xfaa024c0110092 0x43204bc90b08ca 0x12630080490182 0xe645be8b29132d) (w 0x20f4008883b02a6 0x37e06f80f2823b 0x43408ec0c10239 0x5740888538826f)) (q (w 0x10d424086650dd6 0x5fc1a485790876 0x12845898bcf08c6 0x20dc22f80f9036a) (w 0x20c4423883d1076 0x4dc02080f30bfa 0x1b2437e86430e1a 0x47409480ef0846)))) (q (q (q (w 0x14342a980010092 0x180400485dd0022 0x3cfc13a83428093 0xefc30080e505aa) (w 0x24024862705be 0xb8c04b80f98022 0x2402480110002 0xc842b4841e812f)) (q (w 0x128425281131332 0x4de0008831107a 0xcac20084330141 0x20f441d813701ca) (w 0x2402486270c02 0x1f2050c0970022 0xdf448583eb097e 0x52411f833b1e66))) (q (q (w 0x15842b48ba30132 0x25c05080410146 0x44024853d0002 0x9b414d407d8012) (w 0x189c16a8f3f04ea 0xa6c1368b8c812f 0xe6421982cb1e7e 0x215c42a81530656)) (q (w 0xd0c3bd40998a7a 0x10cc09782cb1e7e 0xb6414882930732 0x20dc25084a509ea) (w 0x1f1c41f883d1076 0x88c00080f90132 0x12430080090022 0x3b9c3aa407d80fa))))))) (q (q (q (q (q (q (w 0x20f406680e3012e 0x12403e80310002 0x32a024c0090022 0x196c207815d0c16) (w 0x18ec37e86430e1a 0x90409480ef0846 0x6dc0da8b3b0476 0x1f1c41f8831108e)) (q (w 0x4428685530002 0x47203ec0090bba 0x2c43d040978c02 0x211c41e8837013a) (w 0x26604b810d012e 0x379411c859b0061 0x6ac0ec8be506fe 0x25c04c8191189a))) (q (q (w 0x12408380110012 0x8e406440498182 0x20c441a80390562 0xe600480490002) (w 0x44188835019d 0x20c0898038812f 0x240248001106a 0x2cec04181128073)) (q (w 0x1240008831108e 0x440048039032e 0x20c06340398446 0x20e00088351062) (w 0xe600480490072 0x4401c862709c5 0x166a01cc0490012 0x12202ec09700ba)))) (q (q (q (w 0x266018800901b2 0xa4c5d68ed100f9 0x1a1c0df80991676 0x1f1c41f88470252) (w 0xc4008850d0aa6 0xbdc27c851280fb 0x1f404cc6270a7a 0x1f600480490022)) (q (w 0x3741ec8bdd0ef5 0x41ff85050676 0x5a4677409d906a 0x1d5441a8d4b04da) (w 0xe6429481e28143 0x35c27484f90142 0x1e84238827509ca 0x4a437e809d04f2))) (q (q (w 0x1f40008831108e 0x4400480490072 0x4400480490132 0x1cc0224009859a) (w 0x21141118837002e 0xd1c241883d0012 0x211c1638b1902aa 0x210c5418845000a)) (q (w 0x2421486f10446 0x241118060800b 0x1606080048023 0x56a00bc2911661) (w 0x60c29d823b0372 0xb1c58c803b002e 0x21144188847037e 0x441f88431506))))) (q (q (q (q (w 0x10a437881290d0e 0x97c02940178012 0x9e201cc0011096 0x17a43aa81410a0a) (w 0xe404184d9106e 0x211441888470ae2 0x1bf41118001106a 0x1400481290e3a)) (q (w 0x20da002c01701e6 0xd1c1c483990722 0x299458c828b0602 0x210c5418845108e) (w 0x108c37181290dfa 0x1400484290de2 0x69c08640058062 0x90c3bd808507c6))) (q (q (w 0x314361883d017e 0xda00bc0011062 0x4418801700ba 0x6ac0aa81a4802f) (w 0x126c3a08536806f 0xee462a82bd0866 0x88c000884b066a 0x5c06081290e5e)) (q (w 0x211c00488450062 0x9e4225807a8073 0x20c41b809d0bd2 0x211442385710072) (w 0x2409486fd106a 0xe601880170182 0x103a01dc0eb01d1 0x2cdc11d85710526)))) (q (q (q (w 0x211c0da894d1676 0x43e388451062 0x1bf434380050a1a 0x12600480390252) (w 0x5d4594825101bd 0x12400283c9107a 0x14a41458399106a 0x15c401881b50882)) (q (w 0xe409486fd108a 0x13a2002c8470012 0x20d41ff827908e2 0x6c41b285b480a7) (w 0x14c425825f18aa 0xa2c2b88399000a 0x20fc4228847036a 0x1cbc37e82230002))) (q (q (w 0xc401d80490252 0xe400480ef0c86 0x171420282d8800b 0xebc1d482410e5e) (w 0x14dc0db8b3b0252 0x20f42b88b37036a 0x211441f87c7000a 0x211c00088310012)) (q (w 0xffc0894039802e 0x20d429b8b3b0732 0x2cdc42581b5108a 0xe400088310012) (w 0x113a00bc847002e 0x88c12f80398412 0x15a01dc0090002 0xe6418a8537006e)))))) (q (q (q (q (q (w 0x19fc01d808300a6 0x1406080ef0ae2 0x44188009108a 0x8ba002c017108e) (w 0xa2c26a811f0576 0x211c0028843022e 0x19fc09486fd1062 0x2114000883d01de)) (q (w 0x266201bc0170012 0x5d429b83991652 0x211441e80db006e 0x140da80170012) (w 0xde0008831108e 0xe646a380531095 0x4a42b885370dfa 0x5c00488451086))) (q (q (w 0x20c44238005036a 0x44a01dc0370002 0x12c59480499332 0xe64029825f003a) (w 0x6d401b803b0a6e 0x20c44238017000a 0x88c00087c7108a 0x2401c40058012)) (q (w 0x7605681da802f 0xde3b480d70f6d 0x252201cc0bb013d 0x166a01dc157035a) (w 0x83202bc2210492 0x167a02ec3990356 0x177c2b7860f0c4a 0x166c0d581a502aa)))) (q (q (q (w 0x4a436486870116 0x14ec02e85a680e7 0x8c089818d0f42 0x1cc121877b0802) (w 0x2114418883d1086 0x241118001106a 0xa4409a405d800a 0x4a4343808b0b36)) (q (w 0x14fa039c4230dc6 0xec039823b0482 0x20c45418843022e 0x43e3883f108a) (w 0x3bc32180050b0e 0x1ce00484230dc6 0x30407f85dd00ba 0x6ac12984e480bb))) (q (q (w 0xf4431684330226 0x88c000884b0772 0x277203ec835000a 0x21456984c10836) (w 0x11c427281f10802 0x8e40d5877b1aea 0x44c160853b0562 0x441a807d0a9a)) (q (w 0x24094868700ba 0xa8203ec031000a 0x20d426c824703e2 0x440798041000a) (w 0x1ca008c05d00fa 0x44000883100be 0x29c1e1827080e7 0x1402e82231506))))) (q (q (q (q (w 0x4400484230dc6 0xfba008c07301e6 0x8c7bf84ff0c1a 0x212c12f83d10226) (w 0x20c409486870446 0x69202ec83d0002 0x543bd40738316 0x6ac00c8afb19de)) (q (w 0xe64219829900e6 0xc5441d81530656 0x4400ac83d00ba 0x6600280011062) (w 0x114039c3990a81 0x95403588371076 0x44c0d5801d0162 0x20d411183d10c5a))) (q (q (w 0x44188009108a 0x25c045401d800a 0x74425854d0226 0x4a434380050032) (w 0x210c0008831106a 0x7602f884a8033 0x2dda02fc0011062 0x130c41d407d8e7a)) (q (w 0x10cc2fa85bf062a 0xf3403e88370b56 0x14ec0d581b30eaa 0x8ec120863d0d92) (w 0x90c3bd80f508de 0xec19f8239106a 0x45c42280ef0c86 0x20fc00088311086)))) (q (q (q (w 0x17c00280110f8e 0x240948019107a 0xc04645871680fb 0x22e1b684470726) (w 0x16ac21a85bb0089 0x1f4089808b106e 0x17c23780f506c2 0x1b240028223107a)) (q (w 0x20d421186e30252 0x18f4121877b0472 0x45c19f823b0482 0x6401d8011107e) (w 0x20c442180ef0c86 0x1f1c00488450002 0x11c456980f48077 0x90c3bd803b04be))) (q (q (w 0x6408b833f0472 0x441a88311086 0x6600880050446 0x6201dc4430b49) (w 0x1004069405f8182 0x5c1228a5914e2 0x1d5406b87a0802f 0x210c052840104de)) (q (w 0x6427b8031106a 0x1aa03ec00500be 0x20ea045c3d5039a 0x210c41b805300e6) (w 0x1502029c0f3108a 0xdc238809b175e 0x22c05a8105106e 0x3cc00482230a9a)))))))) (q (q (q (q (q (q (q (w 0xc5400c84f70062 0x1402f801100fa 0xc400e8223050e 0x7604180528023) (w 0xc40048005048e 0x20d400c805f0022 0x95403880448023 0x1741e881130046)) (q (w 0x88c00088351096 0x4a438e86870022 0x31435a80ef0cfe 0x8ba00cc031000a) (w 0x400b40238222 0x9bc3d04017800a 0x3743aa877b01ae 0x5c00088350116))) (q (q (w 0x1400c80ef0cfe 0x2eb415740178062 0xcc459c804b0046 0x1734058883b0b62) (w 0x36c381863307e6 0x161c3e3883f107a 0x1c7400080110a1a 0x14077867f0252)) (q (w 0x6400b80f30082 0x5e4258031048a 0x35c0d582350ea9 0x9bc08987a10096) (w 0x44000883500e2 0x3bc33f81290e3a 0x3cc00280c50d6a 0xc412280170032)))) (q (q (q (w 0xb8c0e940179096 0x3384087833e8033 0x4400280090792 0xec42e24023802e) (w 0x88416c853b0eaa 0x4b421981ab039a 0x8c11c82411e7e 0xc43e3883f107a)) (q (w 0x3040088017000a 0x10ec0de85c48047 0x1143aa856f0826 0x93c13b8d4d0b7e) (w 0x166c21981ab16f6 0x88c00080570582 0xc400b8011000a 0x24094872f0d0e))) (q (q (w 0x1201bc83f0f8e 0x560118031002a 0xfac0568007009d 0x5402080190166) (w 0x4411180010046 0x1e0188017000a 0xdc11c83dd1bc9 0x1c1c383c9107a)) (q (w 0x5c1118011000a 0x2a2413b40158012 0x33407183570eaa 0xc429e8001107a) (w 0x1400383870792 0x2400b82230022 0x90c3bd4007802a 0x8200ac59b08e2))))) (q (q (q (q (w 0x23d42c380171816 0x140048011000e 0x6ac00a84568033 0x11ac2438d010246) (w 0x161c60580090032 0x1400880170a7a 0x27f200ac0070062 0x8f428382050786)) (q (w 0x23d400a80410a26 0x5c605853d000e 0x1400885870012 0x3dc0788ce0800b) (w 0x260028812800f 0xc3c1ca401187a6 0x14443a9801b0602 0x200c0e086470a56))) (q (q (w 0x208441788271052 0x440a88231056 0x108c3718129000a 0x4455884290de2) (w 0xe5c1ad81f8802b 0x43c18080178c22 0x231448286470a22 0x231c46188cb0462)) (q (w 0x1b8c00a812503e6 0x5616680110846 0x54004812504c5 0x114174881e802b) (w 0x20bc32a857b0c02 0x541e980051042 0x11d401c881e8033 0xb240a380451392)))) (q (q (q (w 0x5400280190792 0xc54015881e8033 0x64410882f05ce 0x113a00dc005002a) (w 0x64166801b024e 0x440304015802a 0x2542c98d948033 0x2ac405d83268037)) (q (w 0x64011c07b0043 0xb3400d402b8022 0xac00c80910042 0x127412e8d648033) (w 0x9941a8813302d6 0x49c2278127141a 0x5400c80090122 0x49c166844e802b))) (q (q (w 0x6400a80090037 0x541e9802e802b 0x164c0ed4021800a 0x8600a80210082) (w 0x8409383d3089d 0x560028015005e 0x3f4c17f83cf0781 0x584016845303ce)) (q (w 0x6a430881330086 0x400481270022 0x8a00ac019002a 0x1a1a008c0090022) (w 0xc046b582c5198a 0x184420880870356 0x20e40d48133002e 0x96c16683150402)))))) (q (q (q (q (q (w 0x440fa8239024e 0x5e00480150032 0x7d400b8459027d 0x2400c81270022) (w 0x6c00c4015802a 0x440028015005e 0x56056827e8023 0x48200bc09104fd)) (q (w 0x6e0db8019810e 0x240088031108e 0x21c4cc82788043 0x2401080238062) (w 0x72a015c0090122 0x156c1808779084e 0xda428b8399072a 0x31435a8129105e))) (q (q (w 0xb427b8820805b 0x1400088150056 0xf0c5be8996805b 0xac4258075107a) (w 0xcdc0154037805a 0xdc4258075107a 0x2440164037805a 0x1d43f8402d806e)) (q (w 0xe604887da806f 0x3804048803709ee 0xb401780410056 0xd041c04043800a) (w 0xf0c4be84e70726 0x2442c980370072 0xb4020802f0086 0x9fa016c0050056)))) (q (q (q (w 0x325c1ca403796fa 0x1ad41cc89ef1072 0xb417380c50442 0x1aa021c83d1096) (w 0x3bcc08a404b8356 0x211c41d81b50392 0x43e3883f1062 0x42c11586011072)) (q (w 0x10c2a9850d0022 0x54401b404f805a 0xe14048804f0786 0xde16680090086) (w 0x13e04880bb04fd 0x4418804b0a75 0x54447a85090226 0x401b80210786))) (q (q (w 0x212c021802d070a 0xde04382268043 0xf1c62f40438bfe 0x2b41bc860704fe) (w 0x12e0488385006e 0xbc02584f70055 0x14000802d0042 0x1a4c4f284ba8043)) (q (w 0x12429d402b8786 0x20c44238091036a 0x4400280011026 0xb604782028023) (w 0x2a32024c0950011 0x1a025c0910002 0x19544be40078c4e 0x14e0088199000a))))) (q (q (q (q (w 0xefc11689e517f9 0x54404883c3012a 0x440108053070a 0x544015807b0332) (w 0x6640088021070a 0x137404a8bfc8057 0xf0c01580090122 0x2f62015c1990022)) (q (w 0x5441e1853d09c6 0xe140cc802b0022 0x21d401c40118042 0xdc02180c3015a) (w 0xe61338d4a8057 0x1401780830055 0x4600080210022 0x21c186402188be))) (q (q (w 0x2402480210442 0xc5c0b581a48043 0x20f2021c1ab0472 0x4441b40218042) (w 0x223c249842080a7 0x1154520818480af 0x15e1d580570612 0x1f4202cc00500b1)) (q (w 0x122202ec7d90da6 0x1640048011012a 0x8e405d831680b3 0x13e027800880bf) (w 0x44c025805f0581 0x2441a80010162 0x17e05680168097 0x25435f812107f1)))) (q (q (q (w 0x212c421852b010e 0x24094871d0062 0x17b434e4061908e 0x17c404885bf0d8e) (w 0x2dc25b833d0936 0x20414786a3045a 0x35e411c82670582 0x2ac05683ff062e)) (q (w 0xb3400880010a0a 0x1ae094872f0042 0x34b4033801f031d 0x7e043803d007e) (w 0xc5c00f89ad108d 0x14ec16081ab0472 0x403588310226 0x8416681450bce))) (q (q (w 0x184004804b00b2 0x44731401f906a 0x48435f890e807f 0x21c423884b1086) (w 0x7c0048031012a 0x40898b3a8097 0xc442380598a0a 0x12e025801f0042)) (q (w 0xdf4611821f0be5 0x2dc24285290d46 0xe646bc8e3f02fe 0xfa030c3ff1a96) (w 0x7e41a801f0096 0x408980910231 0x96c09486870b12 0x113a025c01f0012))))))) (q (q (q (q (q (q (w 0x12c048869d03ca 0x7e00f8009024e 0x7c018801b0011 0x184089401b908e) (w 0x6dc147823900b2 0x8401881b51676 0x4400f801b0002 0x8a00dc835108e)) (q (w 0x1400d802f0122 0x7e043802e8037 0x9e2010c001006d 0x24400a8031010e) (w 0xde13084748047 0xd7c034404b899a 0x17cc2fa851b08ce 0xd7c696803280b3))) (q (q (w 0x359401e805908fa 0x24404385050646 0x8a4068877c8067 0x1661da853a807b) (w 0x14000825b1029 0x19e1ce8a1680c3 0x1d2034c0750fb5 0x53441e406b8122)) (q (w 0x240488015010e 0x40898a46802b 0x4a402f872f0936 0xf5427486551dee) (w 0x212c00a80050036 0x216c01d883880e3 0x444288061012a 0x218c00d81f10efa)))) (q (q (q (w 0x21443ab805b0002 0x2403880110002 0x484160403b802a 0x17c01d80010226) (w 0x5400d81f10012 0x1a546b184aa8077 0x2b441c87d90fa2 0x4413782550122)) (q (w 0xee01d80150036 0x408980190581 0x66004803b0062 0x96c02c805f0225) (w 0x6600480010032 0xfa01dc05f0011 0xba00cc01900e2 0x166002801900be))) (q (q (w 0x640028021005d 0x7c00c402180b2 0x44c280401f800a 0x6c0008ef70936) (w 0x64000801f007a 0x66425802100b2 0x1e0c3c386d30f1d 0x1a5421f85a4803f)) (q (w 0x4405687d10eea 0x8604a89011072 0x21c01080ad000d 0x2400c801b0a9a) (w 0x22003c0090122 0x7340c54021810e 0x4ac02683990292 0x20e4267801b0022))))) (q (q (q (q (w 0x133c060809500a6 0x20f401080070012 0x64123801a809b 0x215202dc04d00b3) (w 0x402fc7a300aa 0x14ec02182c080c3 0x20e4000811300c2 0x16c02480c50d86)) (q (w 0x16c03d80070012 0x10c045803c8087 0x1c00d8001009a 0x84c1b340218042) (w 0x6c2c585f506c6 0x10cc16c817c8087 0xb0411c80530086 0x44c04a883900c2))) (q (q (w 0x1b0c00086011446 0x8c47aa404d818a 0x15cc3d440539186 0x934461405b9122) (w 0x7a42d2878f00de 0x1be11c8237010e 0x1c63da83090bad 0x43c038857300a5)) (q (w 0x10cc02d804700de 0x6bc0d682390086 0x20e4089853b0582 0x4a436480010092) (w 0x108c386844d1262 0x2402680310022 0x11e00c80070042 0xddc00882fb0085)))) (q (q (q (w 0x11e02c80468087 0x10c024c0611071 0x1b0c02380951072 0x840038001018a) (w 0x122010c0090032 0x91c06286c30096 0x10407980c10072 0x6c00c80090042)) (q (w 0x35f46704021800e 0x6404886010792 0x67a01cc01b0042 0x1ec051853b0ac2) (w 0x4400080490226 0x25406286c30036 0x1c01080090072 0x342c26540398032))) (q (q (w 0x3042898247051a 0x1c010853d0072 0x22003c01b0032 0x6641e884b00d6) (w 0x21543d1861510b9 0x44000802190a2 0x46c0334039859a 0x6ac11c8133062e)) (q (w 0x4089853b0582 0xec01c801b059a 0x1060038009009e 0x13a45cc8d0b08f1) (w 0xfc77b83d500f2 0x44027803b0082 0x6c00380090032 0x1c000837a8033)))))) (q (q (q (q (q (w 0xec004801b0032 0xfc032853a8033 0xc401d81130032 0x5600d80150002) (w 0x1400a8023005d 0x560038314800b 0x54166801100d9 0xe0c0074011800e)) (q (w 0x1c01c400f873a 0x6c00280110a9a 0x42a683728033 0x178c00783170472) (w 0xc5400c8011059a 0x6c00280070012 0x8c04582288047 0x99c008854d0032))) (q (q (w 0xc542f1800f062e 0x24003801b059a 0xcc3aa400f800a 0xb0429d82390366) (w 0x241668031003a 0x540898007001e 0x6c00280110a9a 0xf7459640018002)) (q (w 0x4235829b16de 0xb3400880150bc6 0x6c00380050012 0x1614e8001906a) (w 0x2003c6030001 0x2e40004009817a 0x460578000801f 0x200ac3b70001)))) (q (q (q (w 0xa7c000401982be 0x764ec80008037 0x2011c72b0001 0x3de4000402f85da) (w 0xce5f580008063 0x201ccae70001 0x102c000403b8742 0x1064888000807f)) (q (w 0x2021c2b70001 0x10dc0004047881a 0x12e10c80008093 0x2026c08d0001) (w 0x1a43f840018006 0x10241898bac8007 0x22dc45c83d109da 0x223c45f87d71166))) (q (q (w 0x1b24077868f103e 0x13e22689310252 0x600c8001008d 0xfc62180251b29) (w 0x12400480070033 0x11e0278854807f 0xa02027c18111d9 0x11c1f2804f069a)) (q (w 0x5ec0c48587009a 0x17f409486c9008a 0x12400384230e1a 0x22c43698890808f) (w 0x1ac4023804d9186 0x24022803f0846 0x12400c40478092 0x6413580448033))))) (q (q (q (q (w 0xce2027c049000e 0x85c21e84d307ca 0x640a58045009e 0x240248007008e) (w 0x6421186b1009a 0x1240228009000e 0x1362518bbe808f 0x3452023c0470029)) (q (w 0x4411380850086 0x13e0dd80188087 0x18a400e86150fa1 0x1343d54053801e) (w 0x136454889f111a 0x11c00780910005 0x11e21f826a8007 0x7a02cc05d0d29))) (q (q (w 0x9c017401f808e 0x1c007842d1886 0x39dc49740278012 0xbe0078011003a) (w 0xbc35a8085003d 0x2401380c50d86 0x1e1a00fc049008a 0x7c00a4027810a)) (q (w 0xc240b288b0803f 0xfc00a88c31122 0x1240228009003e 0x1240488d94803f) (w 0x166c0d581a4805f 0x124003802f01da 0x5411c800f0052 0x2400783170002)))) (q (q (q (w 0xa40158003003e 0xa541614001803e 0xe40a80510f3e 0x37642a0401f8bde) (w 0x1b1c3e88695177e 0x1140008085003a 0x1c2f5800f0092 0x52015c009009e)) (q (w 0x13c06286b500ae 0x124022802b0012 0x3c5c15887828057 0x3d7c18e8e5e808f) (w 0x1467bd8e871cae 0x14400d81c305a1 0x13c22686f3002a 0x24020848d0152))) (q (q (w 0x7200dc02b000e 0x21424d804f8406 0x26e2028c47109ca 0x15e1018cd5069a) (w 0x16e3d6848b0605 0x314361804700ae 0x144023c0ef0d1e 0x4022830501da)) (q (w 0x314361801b0022 0xac0038009007e 0x6201fc0150092 0x1c0158001039e) (w 0x126c03b84e48033 0x14407684cd0406 0x540088049008a 0x1ad401f80010036))))))))) (q (q (q (q (q (q (w 0x640158009018a 0x240174001800e 0x16466b4019801e 0x6406286b50122) (w 0x240038015001e 0x12402540018002 0x3af2000c0150002 0x6672b8f7b1bba)) (q (w 0x24b401c8ba70ee9 0x263200dc00f1956 0x256c3b8402b852a 0xbe2f282430f26) (w 0xfe00380091885 0xb642b802d10a9 0x2024c20312fd 0x39c031404b870e))) (q (q (w 0x18a468a892d0d0a 0x18c3d64051801e 0x288c10188b10fae 0x146049805080b3) (w 0x134101843f004d 0x260c361843107e2 0x17f402c404d818a 0x11401684230e1a)) (q (w 0xb602880090022 0x24400e8e770091 0x240088051005a 0x4c2016c043001e) (w 0xb468a8053000e 0x132024c0930087 0x10c0248a23000e 0xb62021c0090022)))) (q (q (q (w 0x39dc01a857f16ae 0x44007801d1a2a 0x24c1e482b90012 0xb40148001000e) (w 0x13c02240358086 0x240088a230052 0x2072021c02d006a 0x22c43d68787087e)) (q (w 0x21409482030d92 0x240088a230086 0xb40148035008a 0x1eb406a8026805b) (w 0x288c101801d1162 0xb407980090022 0xae254802a804f 0xb62d08c130581))) (q (q (w 0xe368802f0005 0x22bc3af83bb0f09 0x1d2c12b876e806b 0x1fc01682f50366) (w 0x214a021c1290e3a 0x7ac45f4035806a 0x112024c81f0f0e 0x6c0178093060a)) (q (w 0x25c407786c30d1e 0x6e00480110042 0x15c49784a90f51 0x1952017c0f3099a) (w 0x135c2748045008e 0x6c77b83d5070e 0x844b886c3005e 0x440048d2d0792))))) (q (q (q (q (w 0x13e02986c6809b 0x9c000804d0122 0x2d22026c007001e 0x2d841ed80ed08ba) (w 0x4ec0224051932a 0x6cc00f80470416 0x14401680031e46 0x25c407786c30d1e)) (q (w 0x1c004800f004e 0x44026803d0002 0x4c56b85d2808f 0x13a026c0f10eea) (w 0x146003804f801e 0x14a023c0470122 0x282c69682830126 0xbc00d82c107aa))) (q (q (w 0x81c01089710d86 0x400b80090022 0x11c003800f004e 0x4c56b85a0802f) (w 0x4496896101e2 0x6e008803d001e 0xf4103802d0041 0x24c0218034805b)) (q (w 0x24008803d0042 0x11c00b802d0036 0x440048001000e 0x6e02f8852802f) (w 0x860038085009d 0xbec0224017802e 0x34b401481670326 0x39a4011800a805b)))) (q (q (q (w 0xc47c6800a8047 0x355c01d400b8082 0x64c016852f0496 0x2c0088d2d0002) (w 0x240148007009e 0x13c0118017004e 0x2e00b8041000e 0xa402280370091)) (q (w 0x2400b800b004e 0x84003804f0126 0x27041de80128017 0x5e007892d0eea) (w 0x1a3c00180930035 0x5c4b880ef0d86 0x440048103007a 0x1b1c01580388007))) (q (q (w 0x24400e8629125a 0x3c00080070006 0x240058103007a 0x16a001c011004e) (w 0x1b8c327801f19aa 0x14a40d586c30d1e 0x1144b880ef0846 0x24c5ec8b75068e)) (q (w 0x5c0258a791686 0x24081803d0002 0x9c00183c30022 0x5e00383c90016) (w 0x24449689610099 0x40c0078001002e 0x9c00480110016 0x640e88be0802f)))))) (q (q (q (w 0x3c07e80fb0072 0x4094872f0022 0x9401f40198012 0x40c00780070032) (w 0x10400480110016 0x5c27b801b804e 0xcda00bc00b004e 0x140200fc3c31652)) (q (w 0x24b401984a9052a 0x7c010c01d0c52 0x2c0138003000e 0xf0c1414003802e) (w 0x34b400b800b03ba 0x4400480270006 0x11402a8048803f 0x6406286c30126))) (q (q (w 0x4241ba8007000a 0xc0148103003e 0x440138001002e 0x1b1a000c00b0012) (w 0x4c1cc89950dbe 0x13a400d8039000e 0x2423881010206 0x18a400784a90022)) (q (w 0x9c0008085003a 0x404280210016 0xa404480e08007 0x7431484a90006) (w 0x600a8001010a 0x2001c051001a 0x31562 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h7 h29 h55 h59 h61 h62 h79 h80 h95 h111 h119 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2577494 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4024,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1293 18),(R u34 Z2125 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4095,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u77 Z1479 77),Z2277,Z3604⟩,⟨(R u82 Z906 82),Z1746,(R u34 (R u18 Z2560 18) 34),Z3828⟩,⟨(R u18 Z1094 18),(R u98 Z1949 98),Z2795,Z3927⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1337,Z2172,(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨(R Z588 u11 11),Z4115,(R Z588 u11 11),(R Z588 u11 11)⟩,Z1529,(R u62 Z2332 62),Z3675⟩,⟨Z951,Z1792,(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨(R (R Z1176 u71 71) u95 95),Z2017,(R (R Z2910 u119 119) u128 128),(R Z3945 u29 29)⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),(R Z4058 u29 29),(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,Z1399,Z2231,Z3335⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4134,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,Z1629,(R Z2380 u126 126),Z3738⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),Z2680,Z3882⟩,⟨Z1202,Z2044,(R u62 Z2966 62),Z3982⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4076,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1426,Z2257,Z3506⟩,⟨⟨Z796,Z4153,Z796,Z796⟩,(R u98 (R u65 Z1692 65) 98),Z2472,Z3786⟩,⟨Z1052,Z1905,(R u125 Z2731 125),Z3908⟩,⟨Z1228,Z2070,Z3091,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R u62 Z3194 62)⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4099,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,(R u125 (R u77 Z1483 77) 125),(R (R Z2302 u13 13) u61 61),Z3615⟩,⟨(R u82 Z912 82),Z1763,(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨(R u82 Z1108 82),(R u7 Z1971 7),Z2871,Z3931⟩⟩,⟨⟨⟨Z146,Z4045,Z146,Z146⟩,(R Z1362 u11 11),(R (R Z2196 u11 11) u59 59),(R u63 Z3269 63)⟩,⟨⟨Z611,Z4119,Z611,Z611⟩,(R Z1550 u126 126),(R u62 Z2339 62),Z3686⟩,⟨Z962,Z1799,Z2647,Z3864⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2025,Z2922,Z3949⟩⟩,⟨⟨⟨Z263,(R Z4062 u29 29),Z263,Z263⟩,Z1403,Z2239,Z3432⟩,⟨⟨(R u77 Z705 77),Z4138,(R u77 Z705 77),(R u77 Z705 77)⟩,Z1643,(R u63 Z2394 63),Z3758⟩,⟨(R u82 Z1007 82),Z1854,Z2691,Z3886⟩,⟨Z1213,Z2051,(R u62 Z2972 62),(R Z3986 u29 29)⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u80 80),Z4081,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,Z1432,Z2262,Z3539⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4158,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 Z1719 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3794⟩,⟨Z1064,(R u34 Z1918 34),(R u125 Z2744 125),Z3913⟩,⟨Z1235,Z2080,(R Z3096 u59 59),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1319 82),(R u98 Z2151 98),(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z4105,(R u79 (R u75 Z555 75) 79),(R u79 (R u75 Z555 75) 79)⟩,(R u62 Z1513 62),(R u125 Z2310 125),Z3620⟩,⟨Z922,Z1770,(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨(R u82 Z1115 82),(R (R Z2006 u71 71) u111 111),(R Z2884 u55 55),Z3935⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4050 u29 29),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u75 Z1370 75),(R (R Z2217 u111 111) u123 123),(R u63 Z3273 63)⟩,⟨⟨(R u79 (R u77 Z648 77) 79),Z4124,(R u79 (R u77 Z648 77) 79),(R u79 (R u77 Z648 77) 79)⟩,(R u63 Z1571 63),(R u62 Z2349 62),Z3719⟩,⟨Z967,(R u34 Z1811 34),Z2656,Z3874⟩,⟨Z1189,Z2029,(R (R Z2938 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨Z289,Z4067,Z289,Z289⟩,Z1410,Z2243,Z3458⟩,⟨⟨Z788,Z4143,Z788,Z788⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2446,Z3762⟩,⟨(R u82 Z1011 82),Z1868,Z2699,Z3900⟩,⟨Z1217,Z2055,Z2994,Z3994⟩⟩,⟨⟨⟨(R Z405 u80 80),Z4086,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1438,Z2268,Z3555⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4163,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1732 98),Z2512,Z3803⟩,⟨Z1074,Z1929,(R u62 Z2755 62),Z3918⟩,⟨(R Z1260 u29 29),Z2093,(R (R Z3118 u123 123) u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4037,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1329 82),(R u98 Z2160 98),(R u63 Z3235 63)⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4110,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,(R u62 Z1520 62),(R u125 (R u77 Z2321 77) 125),Z3641⟩,⟨Z938,Z1780,Z2623,Z3849⟩,⟨(R u7 Z1135 7),Z2011,Z2904,Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4054 u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1394,Z2227,Z3325⟩,⟨⟨(R u79 (R u77 Z658 77) 79),Z4128,(R u79 (R u77 Z658 77) 79),(R u79 (R u77 Z658 77) 79)⟩,Z1617,Z2368,Z3726⟩,⟨(R u18 Z974 18),(R u98 Z1829 98),Z2671,Z3878⟩,⟨Z1197,Z2040,Z2946,Z3957⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4072,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1414,Z2253,Z3491⟩,⟨⟨Z792,Z4147,Z792,Z792⟩,(R u34 (R u1 Z1666 1) 34),Z2458,Z3771⟩,⟨Z1039,Z1892,(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨Z1224,Z2060,(R Z3016 u126 126),Z3998⟩⟩,⟨⟨⟨Z471,Z4091,Z471,Z471⟩,Z1443,Z2273,Z3575⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),Z2538,Z3816⟩,⟨(R u18 Z1081 18),(R u98 Z1942 98),(R u62 Z2768 62),Z3923⟩,⟨(R Z1282 u73 73),(R Z2115 u73 73),(R Z3123 u128 128),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4025,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1297 18),(R u34 Z2128 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4096,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u125 Z1480 125),(R Z2297 u61 61),Z3611⟩,⟨(R u82 Z907 82),Z1751,(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R u18 Z1095 18),Z1955,(R Z2804 u126 126),Z3928⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4042,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1341,(R Z2191 u59 59),(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R Z590 u11 11),Z4116,(R Z590 u11 11),(R Z590 u11 11)⟩,Z1538,Z2333,Z3680⟩,⟨Z952,Z1794,(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨(R (R Z1177 u95 95) u119 119),Z2019,(R Z2911 u128 128),Z3946⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4059 u29 29),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1400,Z2233,Z3339⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,Z1630,(R u63 Z2385 63),Z3739⟩,⟨(R u82 Z998 82),(R u98 Z1840 98),Z2681,Z3883⟩,⟨Z1210,Z2045,Z2968,Z3983⟩⟩,⟨⟨⟨Z379,Z4077,Z379,Z379⟩,Z1427,Z2258,Z3517⟩,⟨⟨Z797,Z4154,Z797,Z797⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2482 u111 111) u128 128),Z3787⟩,⟨Z1053,(R u34 Z1910 34),(R u125 Z2734 125),Z3909⟩,⟨Z1229,Z2074,(R Z3092 u59 59),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1306 18),(R u34 Z2137 34),(R u62 Z3195 62)⟩,⟨⟨(R u75 Z546 75),Z4100,(R u75 Z546 75),(R u75 Z546 75)⟩,(R u125 Z1491 125),Z2307,Z3616⟩,⟨(R u82 Z914 82),Z1764,(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨(R u82 Z1109 82),(R Z1979 u55 55),(R Z2880 u55 55),Z3932⟩⟩,⟨⟨⟨Z158,Z4046,Z158,Z158⟩,(R Z1363 u59 59),(R u75 Z2200 75),(R u63 Z3270 63)⟩,⟨⟨(R Z617 u80 80),Z4120,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1551 u126 126),(R u62 Z2341 62),Z3697⟩,⟨Z963,(R u34 Z1801 34),Z2652,Z3866⟩,⟨Z1182,Z2026,(R (R Z2933 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨Z276,(R Z4063 u29 29),Z276,Z276⟩,Z1404,Z2240,Z3437⟩,⟨⟨(R u77 Z707 77),Z4139,(R u77 Z707 77),(R u77 Z707 77)⟩,(R (R Z1653 u80 80) u95 95),(R u63 Z2396 63),Z3759⟩,⟨(R u82 Z1008 82),Z1860,Z2695,Z3895⟩,⟨Z1214,Z2052,(R u62 Z2977 62),Z3988⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4082,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1433,Z2265,Z3540⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4159,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R Z1729 u2 2) 34),Z2488,Z3799⟩,⟨Z1065,(R u34 Z1922 34),(R u125 Z2746 125),Z3914⟩,⟨Z1239,Z2083,Z3111,Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4034 u29 29),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R u82 Z1323 82),(R u98 Z2154 98),(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z4107,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,(R u62 Z1515 62),(R u77 Z2311 77),Z3632⟩,⟨Z926,Z1777,(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨(R u82 Z1119 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2897,Z3936⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4051 u29 29),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u75 Z1375 75),Z2223,(R u63 Z3274 63)⟩,⟨⟨(R u77 Z652 77),Z4125,(R u77 Z652 77),(R u77 Z652 77)⟩,(R (R Z1574 u15 15) u29 29),Z2356,Z3721⟩,⟨Z969,(R u98 Z1826 98),Z2664,Z3875⟩,⟨Z1190,Z2030,(R u125 Z2943 125),Z3954⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4068,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1411,Z2247,Z3475⟩,⟨⟨Z789,Z4144,Z789,Z789⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2448,Z3763⟩,⟨(R u82 Z1012 82),Z1880,Z2700,Z3901⟩,⟨Z1218,Z2056,Z2995,Z3995⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4087,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1439,Z2269,Z3560⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4165,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1735 98),Z2513,Z3806⟩,⟨Z1075,(R u98 Z1932 98),(R u62 Z2761 62),Z3920⟩,⟨Z1262,Z2102,(R (R Z3119 u123 123) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4038,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1331 82),(R u98 Z2161 98),(R u63 Z3236 63)⟩,⟨⟨Z565,Z4111,Z565,Z565⟩,(R Z1521 u29 29),Z2329,Z3644⟩,⟨Z948,Z1789,Z2624,Z3854⟩,⟨Z1140,Z2013,(R (R Z2906 u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4055 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1395,Z2228,Z3327⟩,⟨⟨(R u79 (R u77 Z659 77) 79),Z4129,(R u79 (R u77 Z659 77) 79),(R u79 (R u77 Z659 77) 79)⟩,Z1618,Z2370,Z3733⟩,⟨(R u18 Z981 18),(R u98 Z1836 98),Z2673,Z3879⟩,⟨Z1198,Z2041,(R u125 Z2956 125),Z3958⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4073,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1421,Z2254,Z3495⟩,⟨⟨Z793,Z4148,Z793,Z793⟩,(R u34 (R u1 Z1668 1) 34),Z2459,Z3773⟩,⟨(R Z1044 u29 29),Z1893,(R (R Z2722 u55 55) u61 61),Z3905⟩,⟨Z1225,Z2064,(R Z3017 u126 126),Z4000⟩⟩,⟨⟨⟨Z472,Z4092,Z472,Z472⟩,Z1444,Z2274,Z3577⟩,⟨(R u82 Z901 82),(R u98 Z1740 98),Z2539,Z3823⟩,⟨(R u18 Z1083 18),(R u98 Z1943 98),Z2776,(R Z3924 u29 29)⟩,⟨(R Z1286 u73 73),(R Z2116 u73 73),(R u127 (R u125 Z3161 125) 127),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4026,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1299 18),(R u34 Z2131 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z4097,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,(R u77 Z1481 77),(R (R Z2299 u13 13) u61 61),Z3613⟩,⟨(R u82 Z909 82),Z1752,(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨(R u82 Z1103 82),Z1958,(R Z2805 u126 126),Z3929⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4043,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1342,(R (R Z2193 u11 11) u59 59),(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨(R u75 Z599 75),Z4117,(R u75 Z599 75),(R u75 Z599 75)⟩,Z1540,(R u62 Z2335 62),Z3682⟩,⟨Z960,Z1795,(R (R Z2645 u119 119) u123 123),Z3862⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2020,Z2912,Z3947⟩⟩,⟨⟨⟨Z249,(R Z4060 u29 29),Z249,Z249⟩,Z1401,Z2235,Z3341⟩,⟨⟨(R Z694 u13 13),Z4136,(R Z694 u13 13),(R Z694 u13 13)⟩,Z1631,(R u63 Z2388 63),Z3741⟩,⟨(R u82 Z999 82),(R u98 Z1841 98),Z2682,Z3884⟩,⟨Z1211,Z2046,Z2969,Z3984⟩⟩,⟨⟨⟨Z398,Z4079,Z398,Z398⟩,Z1429,Z2259,Z3525⟩,⟨⟨(R Z802 u15 15),Z4155,(R Z802 u15 15),(R Z802 u15 15)⟩,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3789⟩,⟨Z1058,(R u34 Z1916 34),(R u125 Z2735 125),Z3911⟩,⟨Z1231,Z2076,(R Z3093 u59 59),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1308 18),(R u98 Z2145 98),(R u62 Z3196 62)⟩,⟨⟨(R u75 Z547 75),Z4103,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u125 (R u77 Z1493 77) 125),(R u125 Z2308 125),Z3617⟩,⟨(R u82 (R Z916 u66 66) 82),Z1766,Z2594,Z3837⟩,⟨(R u82 Z1113 82),Z1985,(R Z2881 u55 55),Z3933⟩⟩,⟨⟨⟨Z159,Z4047,Z159,Z159⟩,(R (R Z1364 u11 11) u59 59),(R u75 Z2205 75),(R u63 Z3271 63)⟩,⟨⟨(R u79 (R u77 Z646 77) 79),Z4121,(R u79 (R u77 Z646 77) 79),(R u79 (R u77 Z646 77) 79)⟩,(R u63 Z1560 63),(R u62 Z2343 62),Z3716⟩,⟨Z964,(R u34 Z1802 34),Z2653,Z3868⟩,⟨Z1184,Z2027,(R (R Z2934 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z277,Z4065,Z277,Z277⟩,Z1406,Z2241,Z3439⟩,⟨⟨Z716,Z4141,Z716,Z716⟩,(R (R Z1654 u95 95) u128 128),(R u63 Z2399 63),Z3760⟩,⟨(R u82 Z1009 82),Z1866,Z2696,Z3896⟩,⟨Z1215,Z2053,(R u62 Z2978 62),Z3990⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u80 80),Z4083,(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,Z1436,Z2266,Z3543⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4160,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u98 Z1730 98),Z2499,Z3800⟩,⟨Z1070,(R u34 Z1923 34),(R Z2749 u119 119),Z3915⟩,⟨Z1251,Z2086,Z3113,Z4011⟩⟩⟩,⟨⟨⟨⟨Z88,Z4035,Z88,Z88⟩,(R u82 Z1325 82),(R u98 Z2157 98),(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4108,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,(R u62 Z1516 62),(R u125 (R u77 Z2312 77) 125),Z3633⟩,⟨Z934,Z1778,(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R u82 Z1120 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2898,Z3937⟩⟩,⟨⟨⟨Z194,(R Z4052 u29 29),Z194,Z194⟩,(R u75 Z1381 75),Z2224,Z3317⟩,⟨⟨(R u77 Z653 77),Z4126,(R u77 Z653 77),(R u77 Z653 77)⟩,Z1606,Z2357,Z3722⟩,⟨Z970,(R u98 Z1827 98),Z2665,Z3876⟩,⟨Z1191,Z2031,(R u125 Z2944 125),Z3955⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4069,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1412,Z2250,Z3488⟩,⟨⟨Z790,Z4145,Z790,Z790⟩,(R (R Z1658 u80 80) u128 128),Z2450,Z3764⟩,⟨Z1023,Z1881,Z2706,(R Z3902 u29 29)⟩,⟨Z1222,Z2057,Z3001,Z3996⟩⟩,⟨⟨⟨Z459,Z4089,Z459,Z459⟩,Z1440,Z2271,Z3561⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),Z2525,Z3809⟩,⟨Z1076,(R u98 Z1936 98),(R u62 Z2762 62),Z3921⟩,⟨Z1265,(R Z2112 u73 73),(R (R Z3120 u123 123) u128 128),(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4039,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u82 Z1332 82),Z2166,(R u63 Z3246 63)⟩,⟨⟨Z585,Z4112,Z585,Z585⟩,Z1527,Z2330,Z3649⟩,⟨Z949,Z1790,Z2630,Z3858⟩,⟨(R u7 Z1141 7),Z2014,(R (R Z2907 u119 119) u128 128),Z3943⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),(R Z4056 u29 29),(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1397,Z2229,Z3328⟩,⟨⟨(R u79 (R u77 Z660 77) 79),Z4130,(R u79 (R u77 Z660 77) 79),(R u79 (R u77 Z660 77) 79)⟩,Z1620,(R Z2378 u126 126),Z3735⟩,⟨(R u18 Z983 18),(R u98 Z1837 98),Z2678,Z3880⟩,⟨Z1199,Z2042,(R Z2962 u123 123),Z3959⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4074,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1424,Z2255,Z3496⟩,⟨⟨Z794,Z4149,Z794,Z794⟩,(R u34 (R u1 Z1669 1) 34),Z2460,Z3774⟩,⟨(R Z1048 u29 29),Z1894,(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨Z1226,Z2065,Z3071,Z4003⟩⟩,⟨⟨⟨Z497,Z4093,Z497,Z497⟩,Z1445,Z2275,Z3578⟩,⟨(R u82 Z902 82),(R u98 Z1742 98),(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨(R u18 Z1087 18),(R u98 Z1944 98),Z2782,Z3925⟩,⟨Z1288,Z2117,(R u127 (R u125 Z3162 125) 127),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4027,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1302 18),(R u34 Z2132 34),(R (R u125 Z3175 125) u126 126)⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4098,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,(R u125 Z1482 125),(R (R Z2300 u13 13) u61 61),Z3614⟩,⟨(R u82 Z910 82),Z1754,(R u98 (R u82 Z2583 82) 98),Z3831⟩,⟨(R u82 Z1107 82),(R u7 Z1965 7),Z2859,Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1343,(R (R Z2195 u11 11) u59 59),(R u63 (R u62 Z3268 62) 63)⟩,⟨⟨(R u75 Z600 75),Z4118,(R u75 Z600 75),(R u75 Z600 75)⟩,(R Z1549 u126 126),(R u62 Z2337 62),Z3684⟩,⟨Z961,Z1796,(R (R Z2646 u119 119) u123 123),Z3863⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2021,Z2920,Z3948⟩⟩,⟨⟨⟨Z261,(R Z4061 u29 29),Z261,Z261⟩,Z1402,Z2236,Z3397⟩,⟨⟨(R Z695 u13 13),Z4137,(R Z695 u13 13),(R Z695 u13 13)⟩,Z1632,(R u63 Z2390 63),Z3756⟩,⟨(R u82 Z1000 82),Z1852,Z2690,Z3885⟩,⟨Z1212,Z2047,(R u62 Z2971 62),(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R (R Z400 u71 71) u80 80),Z4080,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,Z1430,Z2261,Z3538⟩,⟨⟨Z830,Z4156,Z830,Z830⟩,(R u34 Z1714 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3791⟩,⟨Z1063,(R u34 Z1917 34),(R u125 Z2743 125),Z3912⟩,⟨Z1234,Z2077,(R Z3094 u59 59),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4031,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1316 82),(R u98 Z2148 98),(R u62 Z3197 62)⟩,⟨⟨(R u75 Z548 75),Z4104,(R u75 Z548 75),(R u75 Z548 75)⟩,Z1500,(R u77 Z2309 77),Z3619⟩,⟨Z917,Z1768,Z2597,Z3839⟩,⟨(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),(R Z2883 u55 55),Z3934⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,(R (R Z1366 u11 11) u59 59),(R u75 Z2211 75),(R u63 Z3272 63)⟩,⟨⟨(R u79 (R u77 Z647 77) 79),Z4122,(R u79 (R u77 Z647 77) 79),(R u79 (R u77 Z647 77) 79)⟩,(R u63 Z1562 63),(R u62 Z2345 62),Z3718⟩,⟨Z966,(R u34 Z1810 34),Z2655,Z3873⟩,⟨Z1187,Z2028,(R (R Z2935 u59 59) u61 61),Z3952⟩⟩,⟨⟨⟨Z287,Z4066,Z287,Z287⟩,Z1407,Z2242,Z3456⟩,⟨⟨(R Z723 u80 80),Z4142,(R Z723 u80 80),(R Z723 u80 80)⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2435,Z3761⟩,⟨(R u82 Z1010 82),Z1867,Z2697,Z3899⟩,⟨Z1216,Z2054,Z2989,Z3992⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u80 80),Z4084,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,Z1437,Z2267,Z3553⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4162,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 Z1731 98),Z2511,Z3801⟩,⟨Z1072,(R u34 Z1924 34),Z2753,Z3916⟩,⟨(R Z1256 u29 29),Z2091,Z3117,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1328 82),(R u98 Z2158 98),(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨(R u75 Z558 75),Z4109,(R u75 Z558 75),(R u75 Z558 75)⟩,(R u62 Z1519 62),(R u77 Z2320 77),Z3639⟩,⟨Z935,Z1779,(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z1129,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2901,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4053 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1389 u95 95) u123 123),Z2226,Z3318⟩,⟨⟨(R u77 Z654 77),Z4127,(R u77 Z654 77),(R u77 Z654 77)⟩,Z1607,Z2359,Z3724⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),Z2670,Z3877⟩,⟨Z1192,Z2039,(R u125 Z2945 125),Z3956⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4070,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1413,Z2252,Z3489⟩,⟨⟨Z791,Z4146,Z791,Z791⟩,(R u34 (R u1 Z1663 1) 34),Z2456,Z3765⟩,⟨Z1027,Z1882,Z2707,Z3903⟩,⟨Z1223,Z2059,Z3007,Z3997⟩⟩,⟨⟨⟨Z460,Z4090,Z460,Z460⟩,Z1441,Z2272,Z3572⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),Z2537,Z3813⟩,⟨(R u18 Z1077 18),(R u98 Z1937 98),(R u62 Z2767 62),Z3922⟩,⟨Z1274,(R Z2114 u73 73),(R (R Z3122 u123 123) u128 128),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1334 82),Z2170,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z587 u11 11),Z4114,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1528,Z2331,Z3651⟩,⟨Z950,Z1791,Z2636,Z3859⟩,⟨(R Z1151 u55 55),Z2016,(R (R Z2909 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),(R Z4057 u29 29),(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,Z1398,Z2230,Z3333⟩,⟨⟨(R u77 Z664 77),Z4131,(R u77 Z664 77),(R u77 Z664 77)⟩,Z1628,(R Z2379 u126 126),Z3737⟩,⟨(R u18 Z985 18),(R u98 Z1838 98),Z2679,Z3881⟩,⟨Z1200,Z2043,Z2965,Z3981⟩⟩,⟨⟨⟨Z353,Z4075,Z353,Z353⟩,Z1425,Z2256,Z3500⟩,⟨⟨Z795,Z4150,Z795,Z795⟩,(R u98 (R u65 Z1689 65) 98),Z2461,Z3784⟩,⟨Z1051,Z1903,(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨Z1227,Z2067,Z3086,Z4004⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z4094,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1446,Z2276,Z3579⟩,⟨(R u82 Z903 82),(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2557 18) 34),Z3827⟩,⟨(R u18 Z1088 18),(R u98 Z1948 98),Z2783,Z3926⟩,⟨(R u18 Z1290 18),(R u34 Z2119 34),(R u127 (R u125 Z3163 125) 127),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
