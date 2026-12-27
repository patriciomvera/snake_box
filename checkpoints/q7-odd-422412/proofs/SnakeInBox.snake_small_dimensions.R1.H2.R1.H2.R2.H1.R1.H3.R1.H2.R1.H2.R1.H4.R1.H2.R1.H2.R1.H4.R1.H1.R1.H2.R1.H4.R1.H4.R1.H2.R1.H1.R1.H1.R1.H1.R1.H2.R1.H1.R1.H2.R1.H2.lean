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
private def s2577744 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 136351119769646) (lf 548871) (lf 548871)) (lf 1396149973103861810) (lf 1777753) (lf 1056889)) (node (node (lf 1499271) (lf 119860592590926) (lf 1499271) (lf 1499271)) (lf 4362592303) (lf 123709890863261) (lf 3227973)) (node (lf 56628540203047) (lf 15638012103) (lf 66527500755017) (lf 3277173)) (node (lf 11879702699) (lf 62128917192781) (lf 16174948529) (lf 136349643374616))) (node (node (node (lf 13355786375) (lf 12886425664) (lf 13355786375) (lf 13355786375)) (lf 66524279136297) (lf 103972048106303450790821912) (lf 3449251)) (node (node (lf 1794205) (lf 133055269191766) (lf 1794205) (lf 1794205)) (lf 106115490054320) (lf 53332287299617) (lf 3473751)) (node (lf 7046766631) (lf 99740291233316286277107722) (lf 9150666052578913616040) (lf 3441021)) (node (lf 106114751783085) (lf 132505178546321) (lf 1099011914909499570) (lf 128653330300956))) (node (node (node (lf 1663115) (lf 117660629778496) (lf 1663115) (lf 1663115)) (lf 136902151184565) (lf 136903761928345) (lf 3326245)) (node (node (lf 18143888220177) (lf 15435874405) (lf 18143888220177) (lf 18143888220177)) (lf 1679555) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 58827026571307) (lf 7315497035) (lf 7315742765) (lf 12483428368)) (node (lf 1466419) (lf 133605361361107) (lf 1117027413064843444) (lf 14362001443))) (node (node (node (lf 96766755176584) (lf 15033983072) (lf 96766755176584) (lf 96766755176584)) (lf 4362575925) (lf 53332555817045) (lf 3424567)) (node (node (lf 1400995) (lf 136355146301546) (lf 1400995) (lf 1400995)) (lf 98530627489893313900199942) (lf 1612345848116297798) (lf 3506539)) (node (lf 4094042157) (lf 8707854109071898132620) (lf 1925295) (lf 95667712540696)) (node (lf 4094107701) (lf 14832836821) (lf 136905573990584) (lf 16644333688)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (lf 12416639155) (lf 53332287348809) (lf 8658034801)) (node (node (lf 117659959230598) (lf 126457662455886) (lf 117659959230598) (lf 117659959230598)) (lf 35738356228145) (lf 995415378645057692) (lf 3375433)) (node (lf 96218610196615) (lf 14027399305) (lf 62129453998121) (lf 3375481)) (node (lf 1450033) (lf 62128917192721) (lf 64329148424243) (lf 100066027552796))) (node (node (node (lf 13745036271623) (lf 14362820694) (lf 13745036271623) (lf 13745036271623)) (lf 35737953443865) (lf 123709622509769) (lf 3383707)) (node (node (lf 1532043) (lf 15369715802) (lf 1532043) (lf 1532043)) (lf 106115490054320) (lf 106390194929471083827036192) (lf 3391835)) (node (lf 89464347826477860678582280) (lf 120410282221707) (lf 1630362445917470794) (lf 3359103)) (node (lf 97318524493969) (lf 50033618231379) (lf 8121131123) (lf 11677319203))) (node (node (node (lf 95117487743115) (lf 15369502784) (lf 95117487743115) (lf 95117487743115)) (lf 136901614182553) (lf 1794139) (lf 3522857)) (node (node (lf 53328528777233) (lf 16107044965) (lf 53328528777233) (lf 53328528777233)) (lf 1876169) (lf 1876069) (lf 3342691)) (node (lf 102816082665643) (lf 7315628109) (lf 132507057873101) (lf 117657408552976)) (node (lf 11289920812058490978322) (lf 1089990970819895490) (lf 66528305946681) (lf 15033720928))) (node (node (node (lf 936845489248239752) (lf 1876163) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094009373) (lf 6241869909) (lf 3326269)) (node (lf 1384611) (lf 8486430125394151096454) (lf 15638257891) (lf 3408241)) (node (lf 12684992683) (lf 12322848423588720623686) (lf 1080992568866095278) (lf 10201096216)) (node (lf 12416622771) (lf 1761367) (lf 8657936477) (lf 11677491246)))) (node (node (node (node (lf 1597579) (lf 123157516910646) (lf 1597579) (lf 1597579)) (lf 1515577) (lf 66526426882073) (lf 8657969217)) (node (node (lf 10330573028833030774792) (lf 136353267253326) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 35737953509409) (lf 6510338127) (lf 3359055)) (node (lf 127005875364007) (lf 1663051) (lf 136905372803303) (lf 3473785)) (node (lf 62125695688745) (lf 114912858284177) (lf 1666395641519685682) (lf 13087506460))) (node (node (node (lf 110512261177481) (lf 1876154) (lf 110512261177481) (lf 110512261177481)) (lf 106115288719541) (lf 119311441666201) (lf 3490077)) (node (node (lf 119859250954378) (lf 133055537627226) (lf 119859250954378) (lf 119859250954378)) (lf 811075) (lf 123709823844560) (lf 3318163)) (node (lf 15637749927) (lf 129206509461643) (lf 15906726115) (lf 3473791)) (node (lf 106114751766673) (lf 63228026216531) (lf 7852679221) (lf 1523747))) (node (node (node (lf 5301739531) (lf 133053792796736) (lf 5301739531) (lf 5301739531)) (lf 9150449853405433495704) (lf 1558297154291458122) (lf 3457327)) (node (node (lf 53330676293657) (lf 16643981413) (lf 53330676293657) (lf 53330676293657)) (lf 1026937276964864194) (lf 958565) (lf 3457383)) (node (lf 129205167055019) (lf 15906480331) (lf 1067481769849749676) (lf 126453501706256)) (node (lf 133603213631667) (lf 7852433491) (lf 13872528070710125068344) (lf 15435874339))) (node (node (node (lf 46731190542357) (lf 15705071722) (lf 46731190542357) (lf 46731190542357)) (lf 106115557187741) (lf 6510321741) (lf 3375425)) (node (lf 1482921) (lf 7047028807) (lf 128108608413863) (lf 3506545)) (node (lf 12684992653) (lf 1712209) (lf 62129454063665) (lf 119856968712216)) (node (lf 16443187381) (lf 1540282755513507922) (lf 1711438234930479196) (lf 119858445107246)))) (node (node (node (node (lf 581639) (lf 128655075131446) (lf 581639) (lf 581639)) (lf 35737953558569) (lf 66526963769417) (lf 3285391)) (node (node (lf 119309428007049) (lf 15369683030) (lf 119309428007049) (lf 119309428007049)) (lf 96718788228421268019740704) (lf 1843297) (lf 3162451)) (node (lf 8486322021408760414342) (lf 50033081278475) (lf 136905372803241) (lf 3219847)) (node (lf 62126769446957) (lf 123709085556881) (lf 134706483585203) (lf 123155772080156))) (node (node (node (lf 614411) (lf 16241868914) (lf 614411) (lf 614411)) (lf 136902151184567) (lf 136903762026649) (lf 3195173)) (node (node (lf 10478164998020239958028) (lf 128657893703776) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1859779) (lf 1859683) (lf 3473761)) (node (lf 12416524425) (lf 8634058123378647646346) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 132504104607913) (lf 102157552558725185994768402) (lf 136905641320661) (lf 1597475))) (node (node (node (lf 5301985287) (lf 14362001475) (lf 5301985287) (lf 5301985287)) (lf 12685107371) (lf 14832853195) (lf 3277107)) (node (node (lf 352291) (lf 133056342933606) (lf 352291) (lf 352291)) (lf 56630687899719) (lf 2007269) (lf 3342697)) (node (lf 1417261) (lf 14027432077) (lf 1974479) (lf 136349106503696)) (node (lf 1482805) (lf 7852499029) (lf 136905641107641) (lf 16107044899))) (node (node (node (lf 1499289) (lf 16241942642) (lf 1499289) (lf 1499289)) (lf 106115557073053) (lf 123709890978005) (lf 3522881)) (node (lf 1876149) (lf 7047159881) (lf 1908841) (lf 3424627)) (node (lf 34637770743847) (lf 62127843434569) (lf 13577380161131920359472) (lf 126454038577176)) (node (lf 1499191) (lf 14564384979) (lf 1056863) (lf 126455514972206))))) (node (node (node (node (node (lf 548875) (lf 12483739702) (lf 548875) (lf 548875)) (lf 1396149973103861798) (lf 53332287348821) (lf 1056881)) (node (node (lf 1761415) (lf 123159127523406) (lf 1761415) (lf 1761415)) (lf 4228309039) (lf 1008927827197329612) (lf 3293509)) (node (lf 56628540137479) (lf 13490512009) (lf 66527500754985) (lf 3309941)) (node (lf 11879702695) (lf 62127843418129) (lf 1085497268139327664) (lf 10469269532))) (node (node (node (lf 1368199) (lf 1523779) (lf 1368199) (lf 1368199)) (lf 66524279136281) (lf 123709622509781) (lf 3482023)) (node (node (lf 12550643851) (lf 136353804124246) (lf 12550643851) (lf 12550643851)) (lf 12953551032) (lf 106390194929471084095537232) (lf 3490135)) (node (lf 3825606697) (lf 120410416455883) (lf 1925227) (lf 3473789)) (node (lf 97318524526737) (lf 132506252353681) (lf 1099011914909499570) (lf 131951865233436))) (node (node (node (lf 15944059559947) (lf 119859653066816) (lf 15944059559947) (lf 15944059559947)) (lf 106115288604825) (lf 8265118743802991411352) (lf 3211559)) (node (node (lf 35736342732825) (lf 15436914790) (lf 35736342732825) (lf 35736342732825)) (lf 1745091) (lf 133606435250403) (lf 3228003)) (node (lf 58827026554891) (lf 6241787981) (lf 7584194637) (lf 105562780467216)) (node (lf 63225610018867) (lf 133605361377491) (lf 2039929) (lf 14362632278))) (node (node (node (lf 114358941221000) (lf 827459) (lf 114358941221000) (lf 114358941221000)) (lf 4362575917) (lf 53332555817037) (lf 3473719)) (node (node (lf 1466531) (lf 133057014022256) (lf 1466531) (lf 1466531)) (lf 118211393167559) (lf 1612345848116297766) (lf 3309933)) (node (lf 3288702989) (lf 1695823) (lf 1892559) (lf 100065759117336)) (node (lf 3825639445) (lf 16443449557) (lf 136904768684216) (lf 100067235512366)))) (node (node (node (node (lf 1335431) (lf 113261912113206) (lf 1335431) (lf 1335431)) (lf 12416639143) (lf 66526963769431) (lf 8658034785)) (node (node (lf 1253401) (lf 128656685744206) (lf 1253401) (lf 1253401)) (lf 35738222010417) (lf 1008927826794610844) (lf 3162443)) (node (lf 100616656707719) (lf 15638143177) (lf 108807456308923179341512744) (lf 3408249)) (node (lf 35737416622125) (lf 123709085573325) (lf 63228563054643) (lf 12483526684))) (node (node (node (lf 40133852274697) (lf 14631256154) (lf 40133852274697) (lf 40133852274697)) (lf 66524816023593) (lf 136904298930391) (lf 3375385)) (node (node (lf 1794187) (lf 126458467762266) (lf 1794187) (lf 1794187)) (lf 581699) (lf 106390194929469984315408416) (lf 3440987)) (node (lf 11879653543) (lf 129206375243915) (lf 1630362445917470762) (lf 3383707)) (node (lf 132503030849705) (lf 63227757764691) (lf 66528306159701) (lf 11678277678))) (node (node (node (lf 112709673787531) (lf 126456722931776) (lf 112709673787531) (lf 112709673787531)) (lf 7084382990303170461848) (lf 51133398278219) (lf 3162411)) (node (node (lf 53330676293661) (lf 16108003440) (lf 53330676293661) (lf 53330676293661)) (lf 1745101) (lf 827491) (lf 3359079)) (node (lf 96218878664843) (lf 100344827939109294114947084) (lf 132507057873069) (lf 119856431841296)) (node (lf 102816619602099) (lf 1089990970954113218) (lf 66527500640313) (lf 1876003))) (node (node (node (lf 5570453523) (lf 15435874371) (lf 5570453523) (lf 5570453523)) (lf 11658630518499183001628) (lf 6241869901) (lf 3211583)) (node (lf 1417379) (lf 8486466154191170060422) (lf 128108608643271) (lf 3441009)) (node (lf 12685025453) (lf 14027448523) (lf 1974385) (lf 13087473688)) (node (lf 12685058227) (lf 52232775721043) (lf 7852630109) (lf 13087653934)))) (node (node (node (node (lf 106663500660870) (lf 12214640694) (lf 106663500660870) (lf 106663500660870)) (lf 35737953558581) (lf 66526963769429) (lf 8657838145)) (node (node (lf 12416393353) (lf 119861129461846) (lf 12416393353) (lf 12416393353)) (lf 96718788228421268288241712) (lf 6376087639) (lf 3440975)) (node (lf 127005875298439) (lf 50033081294923) (lf 136904835915977) (lf 3506553)) (node (lf 35737416622097) (lf 132506252353743) (lf 1666395090623021106) (lf 113260167282716))) (node (node (node (lf 900812294115631238) (lf 15436562534) (lf 900812294115631238) (lf 900812294115631238)) (lf 136901614297269) (lf 136903762043033) (lf 3522845)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 15101296856) (lf 3375457)) (node (lf 12416589993) (lf 129207314768011) (lf 15906726091) (lf 3506559)) (node (lf 132504104607917) (lf 50033618214931) (lf 8121131093) (lf 1523875))) (node (node (node (lf 3154255879) (lf 136352327729216) (lf 3154255879) (lf 3154255879)) (lf 9150449853405299277976) (lf 1558297154224275530) (lf 3522863)) (node (node (lf 10625756967207516176400) (lf 16644874360) (lf 10625756967207516176400) (lf 10625756967207516176400)) (lf 1630279) (lf 1876195) (lf 3506535)) (node (lf 129205167022219) (lf 13758980237) (lf 1080994217999302828) (lf 128652524994576)) (node (lf 837769598330101922) (lf 6241853525) (lf 13872528070709319761976) (lf 15436374118))) (node (node (node (lf 116560313385109) (lf 16107044931) (lf 116560313385109) (lf 116560313385109)) (lf 103916399665309) (lf 6510321693) (lf 3408193)) (node (lf 1876137) (lf 4899528713) (lf 15504007367) (lf 3539313)) (node (lf 15906349229) (lf 53331750412365) (lf 13577380161132188991568) (lf 123155503644696)) (node (lf 12685058197) (lf 1540282755513507910) (lf 1711438234930479164) (lf 123156980039726)))) (node (node (node (node (lf 4765048839) (lf 131953610063926) (lf 4765048839) (lf 4765048839)) (lf 35737953558553) (lf 53332287234073) (lf 3293443)) (node (node (lf 972878684850651272) (lf 126458199326806) (lf 972878684850651272) (lf 972878684850651272)) (lf 96718788228420168508112928) (lf 53332555800657) (lf 3359063)) (node (lf 1384489) (lf 58829174300683) (lf 132506789159081) (lf 3375485)) (node (lf 62125695672337) (lf 132505178579089) (lf 134156727894226) (lf 10469810204))) (node (node (node (lf 5033517067) (lf 16644522104) (lf 5033517067) (lf 5033517067)) (lf 136901614297257) (lf 136904298930377) (lf 3227941)) (node (node (lf 14832607389) (lf 131956428636256) (lf 14832607389) (lf 14832607389)) (lf 598083) (lf 63229100089443) (lf 3490145)) (node (lf 15637881001) (lf 1679437) (lf 1941613) (lf 10939924496)) (node (lf 132503030800529) (lf 102158438002440724053245970) (lf 136905641320629) (lf 1597603))) (node (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (lf 12550824107) (lf 14698569931) (lf 3309875)) (node (node (lf 417827) (lf 136354877866086) (lf 417827) (lf 417827)) (lf 56630687948871) (lf 1892455) (lf 3359083)) (node (lf 3288703019) (lf 15906611405) (lf 1974447) (lf 85772107743256)) (node (lf 3825639475) (lf 14564368595) (lf 136904835801273) (lf 16107462768))) (node (node (node (lf 1761433) (lf 16643981379) (lf 1761433) (lf 1761433)) (lf 851282596235411612) (lf 123709890977997) (lf 3547567)) (node (lf 1026919682631073954) (lf 99135754527527676485877768) (lf 66528037642343) (lf 3473779)) (node (lf 3154468903) (lf 62128917192783) (lf 16175177961) (lf 128653061865496)) (node (lf 34638441930803) (lf 14564384967) (lf 1056831) (lf 128654538260526))))) (node (node (node (node (node (lf 548883) (lf 105565330604086) (lf 548883) (lf 548883)) (lf 1396149973036711974) (lf 66526426882133) (lf 1056865)) (node (node (lf 1761463) (lf 13825253454) (lf 1761463) (lf 1761463)) (lf 1432179870104207406) (lf 1008927827197329564) (lf 3342661)) (node (lf 88858040197222780681601030) (lf 14564335817) (lf 66528037642313) (lf 3342709)) (node (lf 11745452199) (lf 62128917192777) (lf 1990771) (lf 10940022812))) (node (node (node (lf 1630343) (lf 1597626) (lf 1630343) (lf 1630343)) (lf 35737953542169) (lf 136903762043093) (lf 3514795)) (node (node (lf 14698127499) (lf 123159932829786) (lf 14698127499) (lf 14698127499)) (lf 12953551024) (lf 106390194929471084095537184) (lf 3211609)) (node (lf 7046832169) (lf 113813212455051) (lf 59930565173323) (lf 3506557)) (node (lf 132503030849709) (lf 8855378520966094717072) (lf 133605831098546) (lf 133051376877596))) (node (node (node (lf 24740957921293) (lf 123158187999296) (lf 24740957921293) (lf 24740957921293)) (lf 136902151184553) (lf 9150562459341049888920) (lf 3227943)) (node (node (lf 53328528777241) (lf 15704342629) (lf 53328528777241) (lf 53328528777241)) (lf 1679561) (lf 8634112179769926238370) (lf 3260771)) (node (lf 10994466657705893576714) (lf 7315529805) (lf 7584194605) (lf 13087408144)) (node (lf 63225610002451) (lf 981902380739748034) (lf 66528306077785) (lf 14630469667))) (node (node (node (lf 114361021636748) (lf 1876035) (lf 114361021636748) (lf 114361021636748)) (lf 4362575901) (lf 6510321755) (lf 3506487)) (node (node (lf 1859747) (lf 136355548954736) (lf 1859747) (lf 1859747)) (lf 127008023060679) (lf 1612345848116068390) (lf 3285391)) (node (lf 7315365933) (lf 5436465223) (lf 1892527) (lf 12483493912)) (node (lf 7852204085) (lf 16443482325) (lf 1121530463204868280) (lf 12483674158)))) (node (node (node (node (lf 1597575) (lf 117659958689846) (lf 1597575) (lf 1597575)) (lf 12282388647) (lf 53332287348761) (lf 8658034753)) (node (node (lf 48932092911641) (lf 131955220676686) (lf 48932092911641) (lf 48932092911641)) (lf 35738222010401) (lf 6510338139) (lf 3244363)) (node (lf 127005875314855) (lf 14564270217) (lf 108807751456828358694338600) (lf 3424633)) (node (lf 62125695688749) (lf 114912858316945) (lf 1666395641519816786) (lf 105563585773596))) (node (node (node (lf 84122371432583) (lf 15033909344) (lf 84122371432583) (lf 84122371432583)) (lf 66524816023577) (lf 123709622509721) (lf 3522841)) (node (node (lf 1794235) (lf 128657491050586) (lf 1794235) (lf 1794235)) (lf 614467) (lf 123709890961617) (lf 3473755)) (node (lf 12416524455) (lf 129207314800843) (lf 1630362445917274154) (lf 3408255)) (node (lf 106114751783057) (lf 63228026200147) (lf 66528306159669) (lf 12214255651))) (node (node (node (lf 112711552868493) (lf 128655746220096) (lf 112711552868493) (lf 112711552868493)) (lf 9150449853405433594008) (lf 12765570287955625001034) (lf 3408175)) (node (node (lf 35736342700049) (lf 16241279077) (lf 35736342700049) (lf 35736342700049)) (lf 1876173) (lf 860261) (lf 3408231)) (node (lf 129205167038635) (lf 14027432139) (lf 130307900154029) (lf 123154966773776)) (node (lf 133602945179827) (lf 1744981) (lf 13872528070710125199448) (lf 1335397))) (node (node (node (lf 15944596496403) (lf 15436636262) (lf 15944596496403) (lf 15944596496403)) (lf 106115557187765) (lf 6241869853) (lf 3309887)) (node (lf 1482915) (lf 1646665) (lf 15638257863) (lf 3457393)) (node (lf 11879686285) (lf 14027448519) (lf 62129722695761) (lf 113259898847256)) (node (lf 16443154611) (lf 52232775721031) (lf 7852499005) (lf 113261375242286)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 31339772813337) (lf 53332287332377) (lf 3162371)) (node (node (lf 14563877001) (lf 123159664394326) (lf 14563877001) (lf 14563877001)) (lf 96718788228421268288241696) (lf 6376087631) (lf 3457359)) (node (lf 6715398561535624495238) (lf 58829979623499) (lf 136904835915945) (lf 3539321)) (node (lf 62126769446959) (lf 123709085573265) (lf 134706483716307) (lf 117658213859356))) (node (node (node (lf 900812294652502150) (lf 15704997994) (lf 900812294652502150) (lf 900812294652502150)) (lf 106115288719529) (lf 136904298930389) (lf 3326241)) (node (node (lf 51131384602653) (lf 15369764960) (lf 51131384602653) (lf 51131384602653)) (lf 1663171) (lf 15101296848) (lf 3408225)) (node (lf 11879653513) (lf 8043708269824413548682) (lf 15772442827) (lf 3539327)) (node (lf 132503030833297) (lf 63227757748243) (lf 8121131061) (lf 12885426211))) (node (node (node (lf 5301739527) (lf 13825065027) (lf 5301739527) (lf 5301739527)) (lf 103916399648939) (lf 121510733439179) (lf 3162419)) (node (node (lf 1335331) (lf 128658296356966) (lf 1335331) (lf 1335331)) (lf 47834058006599) (lf 1908965) (lf 3211625)) (node (lf 8633859947400709554314) (lf 14832771277) (lf 1974507) (lf 131951059927056)) (node (lf 1089971177462849698) (lf 7852466261) (lf 136905641238745) (lf 15704342563))) (node (node (node (lf 116560313417877) (lf 16107724912) (lf 116560313417877) (lf 116560313417877)) (lf 103916399599773) (lf 6241820701) (lf 3440961)) (node (lf 1482925) (lf 5973352521) (lf 15504007335) (lf 3359091)) (node (lf 1433647) (lf 62127843434573) (lf 13577380161132188991536) (lf 10201374744)) (node (lf 16443220149) (lf 1540282755446358086) (lf 1711438234930348092) (lf 11677769774)))) (node (node (node (node (lf 1122439) (lf 133053121708086) (lf 1122439) (lf 1122439)) (lf 66524816023607) (lf 66526963769369) (lf 3350935)) (node (node (lf 1286283) (lf 128657222615126) (lf 1286283) (lf 1286283)) (lf 106115557171377) (lf 53332555800609) (lf 3408215)) (node (lf 3288670247) (lf 58829979607051) (lf 8855486620552901755048) (lf 3391869)) (node (lf 62126769446953) (lf 132506252353737) (lf 134156727894194) (lf 15369207836))) (node (node (node (lf 1155211) (lf 13087801408) (lf 1155211) (lf 1155211)) (lf 136901614297241) (lf 123709622395033) (lf 3260709)) (node (node (lf 121508719730837) (lf 133055940280416) (lf 121508719730837) (lf 121508719730837)) (lf 11953940565911115726914) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 15637749897) (lf 5436448843) (lf 7584194667) (lf 95667175669776)) (node (lf 132504104607889) (lf 120410953392339) (lf 136905641074869) (lf 13825064995))) (node (node (node (lf 3288604689) (lf 14630469699) (lf 3288604689) (lf 3288604689)) (lf 103366643826858) (lf 120960977617098) (lf 3326259)) (node (node (lf 811043) (lf 131957099724906) (lf 811043) (lf 811043)) (lf 47834057990151) (lf 57731273482311) (lf 3391851)) (node (lf 4094009387) (lf 14832738445) (lf 1925351) (lf 10200834072)) (node (lf 4094074931) (lf 14832804051) (lf 136905574121688) (lf 16241279011))) (node (node (node (lf 14429659271) (lf 16644595832) (lf 14429659271) (lf 14429659271)) (lf 864795044384964764) (lf 123709890977949) (lf 3178821)) (node (lf 1368103) (lf 14027399367) (lf 62129454243913) (lf 3506547)) (node (lf 11142112670088899674150) (lf 53331750412305) (lf 16175145169) (lf 131951596797976)) (node (lf 34638441930791) (lf 14430134471) (lf 778303) (lf 131953073193006))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 101717107957927) (lf 48934106603545) (lf 1056833)) (node (node (lf 14429905031) (lf 15369617486) (lf 14429905031) (lf 14429905031)) (lf 1581121) (lf 1008927827197264028) (lf 3211591)) (node (lf 100617059377319) (lf 15638077641) (lf 66528037642281) (lf 3252619)) (node (lf 96768768688294) (lf 62127843385361) (lf 64329148555347) (lf 95667980976156))) (node (node (node (lf 1122313) (lf 13825949774) (lf 1122313) (lf 1122313)) (lf 66524816023605) (lf 119311441764505) (lf 3547567)) (node (node (lf 14698373277) (lf 14630559834) (lf 14698373277) (lf 14698373277)) (lf 12953518256) (lf 106390194929471084095471648) (lf 3359067)) (node (lf 7046897705) (lf 129207314784459) (lf 59930565173291) (lf 3539325)) (node (lf 106114751783081) (lf 1728595) (lf 2007157) (lf 136349911810076))) (node (node (node (lf 42333143965709) (lf 12885729344) (lf 42333143965709) (lf 42333143965709)) (lf 136902151184537) (lf 9150593986187708924056) (lf 3326247)) (node (node (lf 35736342732817) (lf 15705350250) (lf 35736342732817) (lf 35736342732817)) (lf 1745097) (lf 8929260084949279064226) (lf 3309923)) (node (lf 10994736873683535806474) (lf 5436448781) (lf 110016382146554406048989228) (lf 113259361976336)) (node (lf 11289650596080848748562) (lf 1089988771796639938) (lf 66528306077753) (lf 14631067738))) (node (node (node (lf 114361021636744) (lf 1597541) (lf 114361021636744) (lf 114361021636744)) (lf 4094074909) (lf 53332555816989) (lf 3522871)) (node (node (lf 10773348927599370633250) (lf 136355683172466) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 127008023109831) (lf 1612345298024710182) (lf 3375473)) (node (lf 11879686315) (lf 5302214727) (lf 1695919) (lf 105563317338136)) (node (lf 7852236853) (lf 14832803989) (lf 8658002029) (lf 105564793733166)))) (node (node (node (node (lf 1335435) (lf 119858981978166) (lf 1335435) (lf 1335435)) (lf 101167352135846) (lf 66526426882121) (lf 8657969249)) (node (node (lf 10330573028833030774804) (lf 133054732320846) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 35738221944865) (lf 6510338135) (lf 3539277)) (node (lf 100617059360903) (lf 15638012041) (lf 108807751488355205353373736) (lf 3449251)) (node (lf 35737416622121) (lf 123709085573321) (lf 1666395641519816754) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 1523813) (lf 92919001391241) (lf 92919001391241)) (lf 66524279021593) (lf 136903762043081) (lf 3375389)) (node (node (lf 14698373259) (lf 131956025983066) (lf 14698373259) (lf 14698373259)) (lf 680003) (lf 123709823844560) (lf 3490139)) (node (lf 11342766217) (lf 120410416439435) (lf 1630361895557480490) (lf 3441023)) (node (lf 132504104607919) (lf 63227623530515) (lf 7852679253) (lf 12215148598))) (node (node (node (lf 918828892453707914) (lf 131954281152576) (lf 918828892453707914) (lf 918828892453707914)) (lf 9150418326558640242840) (lf 1558297154291458130) (lf 3440943)) (node (node (lf 53328528744465) (lf 16242221170) (lf 53328528744465) (lf 53328528744465)) (lf 1876181) (lf 893029) (lf 3424615)) (node (lf 102816082649227) (lf 14832738507) (lf 132507057627309) (lf 15369109520)) (node (lf 133603213615283) (lf 5973385299) (lf 13872528070710125199416) (lf 1876131))) (node (node (node (lf 29139004497941) (lf 15704342595) (lf 29139004497941) (lf 29139004497941)) (lf 106115557187757) (lf 6510321749) (lf 3350935)) (node (lf 1417385) (lf 5436416071) (lf 15638257831) (lf 3482023)) (node (lf 15906250925) (lf 114363102478534) (lf 62129722695729) (lf 117657945423896)) (node (lf 12685090997) (lf 12617996333166656897094) (lf 7315628093) (lf 117659421818926)))) (node (node (node (node (lf 319495) (lf 126456051843126) (lf 319495) (lf 319495)) (lf 66524279136309) (lf 66526426865689) (lf 3187075)) (node (node (lf 14564139161) (lf 14362124374) (lf 14564139161) (lf 14564139161)) (lf 96718788228421268288176160) (lf 6376054863) (lf 3490127)) (node (lf 8486285992611741450374) (lf 58829979639883) (lf 136905372803273) (lf 3187075)) (node (lf 62125695688721) (lf 132506252353741) (lf 134706483716275) (lf 119857237147676))) (node (node (node (lf 352267) (lf 16107651184) (lf 352267) (lf 352267)) (lf 106115288719513) (lf 123709622493337) (lf 3178789)) (node (node (lf 10478164998020239958036) (lf 126458870415456) (lf 10478164998020239958036) (lf 10478164998020239958036)) (lf 1728707) (lf 15101264080) (lf 3440993)) (node (lf 15637815465) (lf 8634004080183119200394) (lf 15772442795) (lf 83572547584016)) (node (lf 106114751733905) (lf 63228026183699) (lf 112434528969722038816768052) (lf 12886237248))) (node (node (node (lf 5301985297) (lf 13826023502) (lf 5301985297) (lf 5301985297)) (lf 12685107379) (lf 14832853203) (lf 3195187)) (node (node (lf 319523) (lf 131956831289446) (lf 319523) (lf 319523)) (lf 56630151028807) (lf 1941733) (lf 3309929)) (node (lf 8633913990596238000266) (lf 15906513101) (lf 1974503) (lf 133050571571216)) (node (lf 1089973376486105250) (lf 5973385237) (lf 136905641238713) (lf 15704809578))) (node (node (node (lf 1253511) (lf 16241279043) (lf 1253511) (lf 1253511)) (lf 106115557138589) (lf 6241755165) (lf 3473729)) (node (lf 1876141) (lf 7047094345) (lf 1044962122311188646) (lf 3391859)) (node (lf 3288719399) (lf 53331750412361) (lf 13577380161132188794928) (lf 15369175064)) (node (lf 16443154581) (lf 119311441748167) (lf 1711438234393477180) (lf 15369355310)))) (node (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 31339772715033) (lf 66526426767385) (lf 3416479)) (node (node (lf 1532061) (lf 131955757547606) (lf 1532061) (lf 1532061)) (lf 106115490054320) (lf 53332555735073) (lf 3424599)) (node (lf 3825541159) (lf 99739700883462732043010058) (lf 9150634525732254580904) (lf 3416479)) (node (lf 62126769446929) (lf 123709085524113) (lf 134156727763122) (lf 126454307012636))) (node (node (node (lf 1400971) (lf 113262583201856) (lf 1400971) (lf 1400971)) (lf 106115288703129) (lf 136904298930329) (lf 3309861)) (node (node (lf 990895282651824268) (lf 136354475212896) (lf 990895282651824268) (lf 990895282651824268)) (lf 1646787) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 1400875) (lf 6241755211) (lf 62129722712109) (lf 100065222246416)) (node (lf 8855234388183685070992) (lf 133605092925651) (lf 1103514964915290292) (lf 13825761358))) (node (node (node (lf 114910844559497) (lf 14631329882) (lf 114910844559497) (lf 114910844559497)) (lf 1548349) (lf 1810525) (lf 3359031)) (node (node (lf 1368227) (lf 133056611369066) (lf 1368227) (lf 1368227)) (lf 56630687883271) (lf 56631493189671) (lf 3457387)) (node (lf 7315234859) (lf 15906480269) (lf 1925327) (lf 10939990040)) (node (lf 7852171315) (lf 16443416787) (lf 136905574121656) (lf 16241680498))) (node (node (node (lf 14429905049) (lf 117661569302606) (lf 14429905049) (lf 14429905049)) (lf 4362592311) (lf 123709890928797) (lf 3195205)) (node (lf 56628540153895) (lf 14564270279) (lf 62129454243881) (lf 3178869)) (node (lf 97318524510375) (lf 62127843434513) (lf 16175145137) (lf 133051108442136)) (node (lf 11437260579666835947558) (lf 118761685926086) (lf 210015311609918) (lf 133052584837166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a474c3c307fd 0x1d0a475c197033e 0x23ae475873d032a 0x23b61bd849106d1) (w 0x23be15582b109c1 0x23c606b80dd09c5 0x15e2479c30505a1 0x1cac36548f591d6)) (q (w 0x1b3c387864e91ef 0x23ee20e877891f3 0x1df247ec72b0ce1 0x23fe47288bb083a) (w 0x22da33cc6270cf1 0x1c3247dc8db11f6 0x240e33a89018e1e 0x2416386870f0dd5))) (q (q (w 0x67c14c49078af2 0x10c621882d09213 0x1f8a485c4fb0ff1 0x1ada486c28104fe) (w 0x12a4487c70d0e1e 0x244e27d85cc9223 0x245631487290bfd 0x1aca48bc72b0e11)) (q (w 0x1cac39449198e56 0x24762ff86b31237 0x23dc384491f8952 0x235c1c487509243) (w 0x1a0c358863e9247 0x249e15e892581ce 0x139c494c6230da1 0x246e48d87089257)))) (q (q (q (w 0x24be489892d8bfe 0x23ca498c9170cbd 0x1cac3734933869a 0x15e449bc729126b) (w 0xe4416849398bfe 0x4040be493b871a 0x24fe0ca8298927b 0x1cd24a0c7330bfd)) (q (w 0x12a24a1c5ff0c4e 0x200a4a2c389019e 0x123c449494784fe 0x124c4524949891a) (w 0x23d24a4c949112a 0xa043f248f589f6 0x253607180129297 0x170232ac7170ca9))) (q (q (w 0x141c2ba494f83e2 0x7c01a49518322 0x24d649a86ca803f 0x24142ba49538ae6) (w 0x180429e84fb0ba6 0x4fc12e882a92ab 0x25660f481d292af 0x12da4adc23f01f5)) (q (w 0x1c7c35a495d887a 0xe4c25b495f8e3a 0x216c3e1801292c3 0x2596314871a92c7) (w 0x1a524b3c6bd0d75 0x10fc2f249698dde 0x135426c88d3048e 0x25b60dc82a692d7))))) (q (q (q (q (w 0x1a5a4b7c39d096d 0x188433046978d7a 0x1c7438f867292e3 0x1a9a4bac29712e7) (w 0x25e635989778e56 0x25ee42f87c70025 0x4a4bec9770e35 0x4a4bfc83d0f6e)) (q (w 0x4a3e4c7c910c2 0x2744c0c8250f66 0x26160b5827a9307 0xb424c3c2a3054e) (w 0x17fa4c4c47b071e 0x250c333498b8e5e 0x26360b782a49287 0x10c24adc24312b5))) (q (q (w 0x125c4494427884e 0x188c3284431892a 0x263e10882028ca3 0x264641f85670fcd) (w 0x20fc4c9c38b05a1 0x124c40749959092 0x124c4544997901a 0x1f3c00949999132)) (q (w 0x4a4cec2d11337 0xadc22e499f8156 0x1cac32f49a1856a 0x269648185d09347) (w 0x80c4d3c9a30ce1 0x189631286649353 0x1a6a4d5c70f0d3d 0x26be38489ad8e56)))) (q (q (q (w 0x26c640487af0025 0x194a4d9c6ef0e61 0x26ac34946278c4e 0x684152465387e6) (w 0x203410e88a2936b 0x102c40f49b79082 0x1c724dcc811101a 0x4c407d49bb8e3e)) (q (w 0x211410e88be937b 0x69c07d49bf9022 0x22643e187ef04da 0x3ea4e0c16b1052) (w 0x9bc4ad49c38342 0x271640188150f5e 0x256c14181a10fc9 0x1ece3d988311006))) (q (q (w 0x1ebc4adc0a90025 0x186432c47af9012 0x3ea30cc63d0392 0xaf232cc8990f86) (w 0x2a44a649c78cfa 0x27224e5c7eb1393 0x27264e582831012 0x1876073861d0c81)) (q (w 0x78e15e81e31249 0x25fa320c69b07e5 0x272e41089258152 0x9724e1c1a71385) (w 0x273613782a102ce 0x178c26c85bb1379 0x16724dec0df0bc2 0x20a24e7c4d309b2)))))) (q (q (q (q (q (w 0x25ea4e8c82d091e 0x1f9a4e9c0ad0152 0x9fc4d849d58506 0x20424ebc0a912fe) (w 0x12aa4ecc84504fe 0x259434849db92be 0x277e24784a693bb 0x1acc4f0c72b0d21)) (q (w 0x1aa638f86a893c7 0x279e22789e58d3a 0x27a6303860110a5 0x27ae44f85111135) (w 0x27b63028601117d 0x27be304860f117d 0x178c0fa813701f5 0x12d24f8c16b0bc2))) (q (q (w 0x6cc15249f3869e 0x37c071820e93eb 0x10fc4b589f113ef 0x8dc15182a70b86) (w 0xf9c05e807492d7 0xacc175407583e6 0x60c0f5820e817b 0x22aa4e1c9f71386)) (q (w 0x1ca24f8c8d90762 0x23f62ff829711fa 0xec442849f784ca 0x9943c349f99086) (w 0x27f613287a093f7 0x15e24ffc4fb09c9 0x1fac0094935926a 0x1efc0094a018f56)))) (q (q (q (w 0x12ec45c47bf90ae 0x134c26c859a9407 0x45e06f8116940b 0x2392503c6bd0e65) (w 0x27be4f788bb0c16 0x282613681cb04b9 0x282e26a84d90bbd 0x2002506c6230dd9)) (q (w 0x2292507c7ef0816 0x154a508c79908da 0x1b6a509c4d706ae 0x24142e94a158e56) (w 0x93250cc573142f 0x93a126c25101e2 0xa62128c0ef01ea 0x1c3c37c4a1b8326))) (q (q (w 0x287639586f48df3 0x17d450fc9730529 0x203c08088aa9443 0x1bd64b286f49447) (w 0x174a4b2c1ef04f5 0x18843904a258e12 0x4a513c70d0bea 0x135c2a84a298106)) (q (w 0x14f427d8a189457 0x26ec3854a198bf2 0x28be2e785f1145b 0x18dc518c7170c29) (w 0x50c519c0e7000e 0x1c7c37b4a358282 0x1bdc38f86cc946f 0x185c30a80068d9b))))) (q (q (q (q (w 0x185e04080128c2b 0x174a37bc9bb0dd1 0x55a498c2031262 0x8743c04a3982ce) (w 0x9ec1504a3b8436 0x28fe2d485f4947b 0x131a520c10109cd 0x17c2263c0e509a6)) (q (w 0x188c3314a4388e6 0x291e29d85f2948b 0x29261c481970af1 0x19da525c4fb0ba5) (w 0x802526c6ed0c46 0x1b7a4d3c295134e 0x291436846df8dde 0x1b7638f86dc948b))) (q (q (w 0x1a62527c3df078d 0x294633e86998e2e 0x1382529c5a70ba1 0x1c5c3454a5589f2) (w 0xaf418f867d0d17 0x295e43e8012863f 0x12dc4c4c4791311 0x17e44844a598966)) (q (w 0x6242bb49098bfa 0x1ff40c9875494b7 0x297e0ba819514bb 0x292a52ec8eb14b9) (w 0x14f42fb4a618bf2 0x2996055897e94c7 0x214a533c9ad0dcd 0x14f42bb4a698446)))) (q (q (q (w 0x29b638786ce94d7 0x20fc41e838f1329 0x29be23d82d0932b 0xb42538c4230965) (w 0x245c3484a7387c2 0x138c29385748d23 0x15c41f452782fa 0x29d61f184b2922f)) (q (w 0x29de211842905a1 0x15d253cc43b05a1 0xb4253dc5f70dee 0x7c42df4a7d87ba) (w 0x29ba53fc5dd0bc6 0x1c7c34e4a8188f2 0x2a1620885d09507 0x1edc41e80ab1451))) (q (q (w 0xffc22a836e950f 0x291410142e385c6 0x1772544c4e5148b 0x13e42f14a8b8b4e) (w 0x193c3688526951b 0x18a431086230dce 0x80c32f86610cc6 0x17f42fc822309f6)) (q (w 0x12dc42245278202 0x188e5438843091a 0xfec53b832506dd 0x211441f88490c46) (w 0x1edc41e8a29091a 0xc965438843092a 0x17742f0813b0a39 0x213429388530c47))))))) (q (q (q (q (q (q (w 0x158c2af81971096 0x21241ff83df1322 0x1ec3b38085100a 0x1d0c4ca8423071e) (w 0xc941c9884f072a 0x12344228495107e 0x178a327ca871086 0x65c293465f826e)) (q (w 0x1ede1f284b28cc3 0xdb432749958bba 0x210c24a883f064a 0xdac25a4325950e) (w 0x2a1e36f852c8c9f 0x124c42180ad1041 0xdba192c3251082 0xb42547c99f004a))) (q (q (w 0x2b4547838f1062 0x2672547c45d08f6 0x117423d836f071e 0x264e1c789929523) (w 0x11ec4ce82ff1521 0x1f3c4c984b5096e 0x2a3e547800b001e 0x1172548c0ad1049)) (q (w 0x2a3e5488a8f08f2 0x2632549c39506dd 0x284e509898d82e6 0x20243b5866110f9) (w 0x21c4042807b0856 0x158c2af83ff10da 0x28042ac88750566 0x216c54987450ace)))) (q (q (q (w 0x44159885f0926 0x124c4b14a95801a 0x1d7c0094a9792f6 0x624153475f8ed6) (w 0x1f5c12785271533 0x3a407687d30fb6 0xadc54a4a9b8b86 0xf741ff4a95856a)) (q (w 0x12dc259836d1326 0x1f3c54d87e10856 0x1d7c4d88a950026 0x159c2ac855f1402) (w 0x25ec24a87bf0ac6 0x167254dc07b010a 0x3e426984d903a6 0xe2c1ee82d10792))) (q (q (w 0xfe41b784b3071e 0xdb41ff4a9d87fa 0x19844694a9f896e 0x1fdc40a88c31196) (w 0x264c3a78777118e 0xfec2118a9306de 0x256c54e8a9f0856 0x159c2ac855f0082)) (q (w 0x3c03d80850ac6 0x12544544a9d8022 0x7bc1524aa1910e 0x3d40df8aa3854e) (w 0x1c6c2fb4aa581e2 0xd40314aa78c52 0x2aae03281b71553 0xaf40038a310cf9))))) (q (q (q (q (w 0x1b401580290cfb 0x304047809100e2 0x209c24a882a8053 0x44007895b00e3) (w 0xa8a047ca9b153a 0x28c64ac81d303d6 0x2a6e2b285610989 0x13ec080893509c5)) (q (w 0x2a760fa85c0926b 0x2ab644884951165 0x2a940f58a9b0b39 0x2ac61388488955f) (w 0x12ca49ac5f91269 0x3a40094ab387ba 0x25ec24a87be81d3 0x115c1fc84b2956b))) (q (q (w 0xa8c099824e956f 0xe741684ab9854a 0x177426c8a7e9577 0x2ade55b808e957b) (w 0xbf455fc0ab1339 0x11ec23c84b707fe 0x29dc3e7899e9583 0x2adc548847b1582)) (q (w 0x108c4ce47cf811e 0x12cc1a68041060a 0x1f3c4d0845d096a 0x202a047c08f156e) (w 0x1dc23e7c80f092a 0x23a55bc76d092a 0xd54259408f8106 0xb2c2228ac1896e)))) (q (q (q (w 0x124c43f4ac3858a 0xdba218c4311102 0x2b161c784b705fe 0x1f0c54a895b1051) (w 0x228a3e1c08f0862 0x1d244c98661086a 0x2a544cc8a9306de 0xdac4f94ac78862)) (q (w 0x14724f9c55f0672 0x17742f0813b158a 0x12cc33083e51146 0xdbc56387491326) (w 0x265c3b789f31526 0x24012808100ee 0x1fbc44d889f0f86 0x159c2b18999113a))) (q (q (w 0x10c454a855f0ab2 0x97c4ab47c3811e 0x20429585f703aa 0x187c4e986db0e3a) (w 0x1b9c374882b0c52 0x65c45885770976 0x2a943a5859b0a7a 0xe5422f83dd07ca)) (q (w 0x12dc25983711326 0x22bc2b387f10bf2 0x131445588ad0ab2 0x158c3e184930f8e) (w 0x2664218855f152a 0x844107461f811e 0x138c53080fd0db7 0x256c365870d03ae)))))) (q (q (q (q (q (w 0x1bac04086290c42 0x15e44cb84bb0dce 0x65c27d86611162 0x1d2c3b888b30b36) (w 0x10d41ed83e3154a 0xdc44c98395086e 0x22bc2b387f10bf2 0x131445588ad0ab2)) (q (w 0x158c3e184930f8e 0x2664218855f152a 0x187e30f8401011e 0x10456282eb06dd) (w 0x27cc1b742eb92f6 0x187c1758009004a 0x2a542b187c30926 0x221a175c08f0862))) (q (q (w 0x12ca30fc899092e 0xa8a310c4b51266 0x3ec13d8629846a 0xa9c0b582a28cc3) (w 0x12d418284b28d97 0x1b2c09b81be8e1b 0x1f1e15385df0f87 0x255e42d849710ad)) (q (w 0x2b1622c8457151d 0x2a3c1ed88311325 0x268425a84b306d6 0x2a3e17580ad158a) (w 0x2b1644584971139 0x2b1e3a484970e8d 0x1fba564c057104d 0x2232565c7ed092e)))) (q (q (q (w 0x20a2566c89f092e 0x2b4567c827092e 0x23c54782eb15a3 0xbae18384b6811f) (w 0x2a3e41484931055 0x156456381931595 0x2a5252ec32514ba 0x124c4554a959522)) (q (w 0x124c3f84ad39136 0x124c3b84ad58fde 0x11b42fb4ad78ede 0x22ba56cc5f90a7a) (w 0x131256dc89f0926 0xc416844c589a6 0x12443f9403181e6 0xb2c2434add8fda))) (q (q (w 0xe242544485890a 0x2b7e35e86f0890f 0x1782570c3e50b35 0x39a571c5dd0276) (w 0x7442d246198c32 0x2b9e1cc84b495cb 0x246e2ff891b0ba1 0x24742524ae98b52)) (q (w 0x2bb6354872c95d7 0x1194577c5ff089a 0x19f2578c48d0c0a 0xcda579c3130632) (w 0xa5219bc45d0082 0xa5257ac60704ca 0x15424d2c60d134a 0x18442ff455186b6))))) (q (q (q (q (w 0x2a9c3534af7921a 0x14f429446a7889a 0x841818034954f 0xecc1d4867c8043) (w 0x10f421b82d08607 0x29e621a8a7895f3 0x74a55dc3971575 0x2bee2cd85a50b76)) (q (w 0x2bf60f681f504b9 0x13ec20e89110ba5 0x2bfe23284509223 0x2c0622789790949) (w 0x1abc2c686bd0df9 0x2b7e56f86ba9607 0x1672582c19d0ae9 0xe142b94b0783a2))) (q (q (w 0x141c5824b0989fa 0x250e4a18200960b 0x189610086250d45 0x7a42a5c54b01f5) (w 0x2c2e2f08ae30c46 0x2c363f3824501f5 0x1e1a587c37b0ae5 0xa9a588c0c5013a)) (q (w 0x4ac08b4b13836e 0x17fc50386a2962b 0x2c5e39685fe940f 0x190258cc47315d5) (w 0x1c7c58b46418e56 0x2c762f88b1b8e3a 0xa8a58fc46515d5 0x1c7c3964b2184e2)))) (q (q (q (w 0x1a1415e4b238e3a 0x1c7454183f28d0b 0x169c23285f11507 0x190632086b2964b) (w 0x13842ff89b30da1 0x188a4d9c7fd09f6 0x152e0e78ae30a96 0x152e2a589590bc1)) (q (w 0x1382571c371095d 0x14c42cd495392a6 0xffc594c3e3164f 0x1ca448c84a29657) (w 0x1fcc21a8b0a9233 0x2cb62dc8b269617 0x17da597c6bd0d45 0x2c9a591c5ff1646))) (q (q (w 0x14ec24a82db164a 0x2cc60a9894c964b 0x2cce3f78a0f1649 0x2c9c59ac3e30f6d) (w 0x2cac5968b330fe6 0x157c3f687eb05d2 0x267a595c7f90fe2 0x2cac4cfc7ab0fd6)) (q (w 0x244c48285729657 0x24163fc87fd09f6 0x1afc596c67915e9 0x199e33d86669667) (w 0xffa59bc2231285 0x2ca65948b39804a 0x2c9459dc55f0fd9 0x2c9459a87f2964b)))))))) (q (q (q (q (q (q (q (w 0x3445754b258ff2 0x2c9a59fc94b167b 0x2cac59487ef164a 0x1eac2a54b258fe2) (w 0x17822a5c5b90fee 0x1d842cf854b047a 0x1fbc507840d0b72 0x152e2008b2b1652)) (q (w 0x1fcc59384010f6d 0x2c9a2a5cb250a96 0x14cc2a5845d07ca 0x15cc56f84a28a67) (w 0x1ede10882a68a97 0x1f92592c13b054d 0x12d2593c25f04ba 0x10042594b2986e2))) (q (q (w 0x14ce2ae85329657 0x188c3078a790fe5 0x2d063f587f70ffa 0x167c26186051615) (w 0x180440085b90b36 0x14ce3fb87ab0a66 0x128c27c84010bc5 0x157c3f6837b0ae6)) (q (w 0x2c2e57b87e7048a 0xba659c82e907fd 0x1740c480650e79 0xdec253805d8aee) (w 0x1ad4374855f0fda 0x169c2f8871d0e3e 0xffa5a1c6030b36 0x8ec2f14b458802)))) (q (q (q (w 0x14ec2988b42968f 0x15243fe835f06ae 0x14cc1688465091a 0x15da5a1c7f70fd6) (w 0x2bdc5864b4986f6 0x1af42ef873303d2 0x128c2a586bb09f2 0x1fdc3d586230802)) (q (w 0x13e42a54b0d8ffa 0x188c11d85df0802 0x2d3621586229697 0x1fca5a7c42b095d) (w 0xd6c1ab8b43096a 0x14cc3fb87eb05a2 0x2d4601181169687 0x3c45a84b53841e))) (q (q (w 0x13e44a94b51841e 0x2d0c22e87f092a7 0x14cc168835b06a2 0x2c32299c7f70fd6) (w 0x2c363fe860f0b32 0x1cb435a86e91615 0x17c407d871d0e3e 0x1fdc3d585a70b76)) (q (w 0x2c342ce472d8c1e 0x1fb41bd872d0a62 0x1ff4299853b0abe 0x7345a580fa8e5b) (w 0x128a585c60f0b32 0x83c4de86b50802 0x3ec38e823b0e3e 0x16742d385bb0be2))))) (q (q (q (q (w 0x157c3f6837b1616 0x14ec3fb87ab0a62 0x14c63fe860f0a66 0x1cb238ec979094d) (w 0x12342a684650a62 0xf6c1ef86228a63 0x1fac3fb853105a2 0x1ab422745318a66)) (q (w 0xdec2b986ed0dde 0x183c246855f0fda 0x14cc1d3853b08ca 0x1fcc298880109f6) (w 0xfba298c7f90ffa 0xdec16d857314ce 0x155429846ed8c1e 0x1b9c02e84a88a63))) (q (q (w 0xfbc34d872b0d66 0x254a02ec37b091e 0x92436385e30982 0x16ec34180fb0d62) (w 0x100c3118761057a 0x1742008409081a 0x157c3f6837b05b6 0x1fd43d587a90fd2)) (q (w 0x14ec29185850fee 0x1ff43fc8533074e 0xd7c302833b0a9a 0x1fcc1e187ef06ae) (w 0x1fc41e082d10a92 0x1fdc3f585330a62 0x13ec3768b3a80bb 0x1ff402e8801141e)))) (q (q (q (w 0x1fbc168848f0a92 0x14c43f883c30782 0x14ec3f587f70fe6 0x1763fc8533074e) (w 0x12d21afc0ad0fc9 0x17fa298c35b06ae 0x14c402e4549926e 0x15361ed8ab28a63)) (q (w 0x1fac3fb853105a2 0x138202ec05d0a66 0x8d4107453189f6 0x1762ae805c8a67) (w 0x1672376c07b0ec1 0xaf238fc5bb039a 0x1bdc2f846818d02 0x14442ee472d8ae6))) (q (q (w 0x254e1ef85dc926f 0x4c598832b0a71 0x1eac0428afb0106 0x1762d2805d0fd6) (w 0x214195c9c90fc9 0x1aec35e87330bfe 0x1cce24684650946 0x167c2d38b270be9)) (q (w 0x1aec35e87250e66 0x14dc24684650946 0x10043fb82d100ba 0x1fb41bd87eb05d2) (w 0x28a202ec55f0ffa 0x24399c7eb0f56 0xd7c3f8405d80ba 0xba202ec05d1393)))))) (q (q (q (q (q (w 0x1fcc2158a298abe 0x128a02ec7eb00ba 0xb6c1bd86418c82 0x1ff4200855f0fda) (w 0x299e3f7848f0ff2 0x139c081830307e9 0x1a0c35886c70982 0x10242018319057a)) (q (w 0x1b3c34a84a311da 0x1c3c37786b30d3e 0x1ca439787310e56 0x1a561bd82db091e) (w 0xdec16d848f0c81 0xa9c09b851c8c83 0x10343b082470bc6 0x1a5457b87e70c82))) (q (q (w 0x1fa4533855f0fda 0xcec29187f50f52 0x1ff43fb87eb05a2 0x1fbc24787e30ff2) (w 0x12ca34ac9c908ca 0x100456046cf88be 0x1a7c16d83f30e53 0x1fe42ff872f0e1e)) (q (w 0x1fdc3f582d10e5f 0x18c00e895a94cf 0x12d439e835d1567 0x1fac3d5837106fe) (w 0x13f401582fa95ef 0x1cf422780150606 0xda418c8ab312b6 0x1c3c34486930d56)))) (q (q (q (w 0xfcc34d869f0e56 0xd5425b843f0ec2 0x1ea43f4845f06ba 0xcec3f587f50f56) (w 0x13f4272402b85b6 0xa422781fd0606 0x15404f878708da 0x18ac36986ab00a2)) (q (w 0x1a7c39586bd0e1e 0x1d841f9869b0d46 0x12cc573843f0e7a 0x1fd43d487e90056) (w 0x1ca43f282db0676 0x1fe453387e515ee 0x1fb43f187ef05a2 0x1a543f9855f1596))) (q (q (w 0x1743fb87eb0b0a 0x1172015c7fd0c06 0x1fc40fec32708f6 0x1a543f9802b05f7) (w 0x1fdc3f582d10b0a 0xae3fe860300ba 0x178c098c1310a39 0x103403c87608d13)) (q (w 0x180c2af87ed0c82 0x11943f787f90ffa 0x1eac05586168d2b 0x17434a87f10fd6) (w 0x1a5601587fd0c06 0xfca34dc40107e5 0x1cba34fc70f0d3e 0x185a351c7fd0c06))))) (q (q (q (q (w 0x7342cf470f8152 0x1b2c330472b8b76 0x1c3c4a587e70472 0x1cac3f587f70f56) (w 0x2a0c2fa46618902 0xa8c3e3825f0b4e 0xe644a587e70472 0x12cc25a84010e1e)) (q (w 0x180c33087eb0f56 0x27430b46618ffa 0x1a8c330846d0f0e 0x2b2c01582d10f56) (w 0x1fcc2af87ed05b6 0x1fbc3fb87eb0d2a 0x1fe43fe860300ba 0xb4434a87f305f6))) (q (q (w 0x111a015c7f70fd6 0xaf202ec3ff00fe 0x1ac416b82fb8d06 0x39c25c863f09c2) (w 0x16cc2da81230b36 0x244c2e985790b4e 0x1af438986d30de2 0x152c25185450d76)) (q (w 0x111e1bd84fb0c12 0x166a30bc22d0ec1 0x7b42e046618972 0x1f92341c59b0b4a) (w 0x1fac3d5808312b6 0x11942238b3a8d2b 0x1fd43d487e9141e 0x124c3fc88010676)))) (q (q (q (w 0x1a6c3f746a38fde 0x138436886ef0d42 0x1fe43fe880109f6 0x157c3f682db1582) (w 0xb4424986a30fe6 0x12e43fc87fd0fd6 0x1fbc3fb802b0d06 0x283c223469b8d2a)) (q (w 0x157c3f987ed1596 0xc9c22e845f08f6 0x1fa434a869b0fe2 0xcec3fc87f50f52) (w 0x1ff43fb87eb05a2 0xa52015c02b1002 0x17fa34ac22d0186 0x10ac174469b8e62))) (q (q (w 0xae2aa802a8d47 0xaf235dc9190bfd 0x1094514470f94a2 0x1194320472b8fd6) (w 0x2d0431184010e5f 0x157c2aa87ed0ffa 0x16e416587f90fee 0x1f1e21c85e08f57)) (q (w 0x1fba357c6bd0d5d 0x188a3d5c7f30f56 0x1cac3d58a790aaa 0x16e416587eb0fee) (w 0xf8422e472b8056 0x1fc42aa85350c46 0x16e42cd87f70e56 0x24bc3fe472b8056))))))) (q (q (q (q (q (q (w 0x24662aa87fc8f57 0x283c2af87ed0e5e 0x1cac3f58a290fde 0x1cbe01583e30ff2) (w 0x1fe24adc9b30ff1 0x1a4448947ab8f56 0x1a841f9469191da 0x1a4448c49b38dde)) (q (w 0xba43f78a0f05b6 0x1174188832d0fda 0x20043f5872f0fe2 0xf8c2d387f90e56) (w 0x1fca348c02b07ca 0xf941f186910966 0x150c2a546918056 0x13ec3f88465088e))) (q (q (w 0x14d43fe845d06f6 0x1fd43d487e90aaa 0x108c3f9855f0fda 0x166c3fc872b1002) (w 0x1a4401583e10802 0x13844d986d0888f 0x1ff416d853589f6 0x1fe42af85550fda)) (q (w 0x1fbc200859b0972 0x1a443958801088e 0x1fe429a87fc888f 0x1dc03c832a8a6b) (w 0x17fc29a84110ec2 0x138436886ef0e62 0x1fbc16d87fd09f6 0x12e42cf88010ff2)))) (q (q (q (w 0x157c3f685550b36 0x1cac3f5855f05d2 0xba2195c4470d22 0x2b7456584478846) (w 0xcac2af85358fd6 0x744486402b8056 0x2ccc252432b9296 0x1b46042890c8d23)) (q (w 0x129a377c0ad1295 0x1804015472f923a 0x113a015c72b1002 0x12da395c5ff15da) (w 0x26ce25a873187c2 0xda2514c2db12b5 0xb6c4764a5185b6 0xb9e17383fe94cf))) (q (q (w 0x1534015c55d0055 0x2ace3f583c49507 0xd5456ec3f9096d 0x2a0c168847b1566) (w 0x2bb601587f70fd6 0x2bb425983f90055 0x2a0e0158a831566 0xb42559c9af07dd)) (q (w 0x86c14c4aed9582 0x2a0e1af8a8295ef 0x23d257dc2390bc1 0x131a585c371072a) (w 0x4bc00f44c78572 0x4be07284c4803f 0x4520ebc0e303ad 0xadc1e2411581be))))) (q (q (q (q (w 0x131626c85be878b 0xf220eac0e303a9 0x3840ab43c9856e 0x556070815482af) (w 0xf1a19ac2b50669 0xadc1e543c7856e 0x46606f81188797 0x253a0e9c0e303a5)) (q (w 0x13642e045bf89b2 0xce615a83388b83 0x1472499c2b51265 0x1354290451d89aa) (w 0x154e26b85528a43 0x256228fc4d50a3d 0xadc527494f81c6 0x28e60708a3892b3))) (q (q (w 0x2a72527c0e51535 0xa0c1af4a9b87ca 0x244e3048912953b 0xc82285c4cd0a15) (w 0x3640a34321855a 0x1436266850c828f 0x16da287c4cd0a1d 0x36c0e445b789a2)) (q (w 0x71e06d81c68393 0x151a082c0d70209 0xabc1dc4547899e 0xeee15783ba8773) (w 0xb820a2c0d90289 0x37425f42e18556 0x12f606e84bc897f 0x2712260c0dd0981)))) (q (q (q (w 0x123457f49c5846e 0x2516307894495ff 0x1eca4a8c60912a1 0x1f8452b47b3846e) (w 0x38e0718a308fc3 0x1882243c60f090d 0x11fc2594621856a 0x28d606c8a349463)) (q (w 0x2c7a52bc2ad15e5 0xabc1814af3891a 0x152e307854a8607 0x27da580c48d1601) (w 0x182c48849f78c0e 0x2abe0768aae9223 0x39a003c61b000d 0x18e4073461b8c6e))) (q (q (w 0x18e631d80e68c6f 0x39a31dc63d01cd 0x192409440e78c7e 0x18f633582848253) (w 0xaf2142c66d0509 0x1a3c1a542bd8cfe 0x17fe39a85fe8697 0x18b2318c6bd0c61)) (q (w 0x19ec319462d8cf6 0x4a633d81288c67 0x192a31fc7170d81 0x1c6432b46498e2e) (w 0x18de38c86368c97 0x1b0a15ec7190579 0x1c1c32246578e0e 0x18e638386388c8b)))))) (q (q (q (q (q (w 0x1b12335c7070d01 0x1b9431d466d8dca 0x1e35880068c77 0x18d217dc6b105f5) (w 0x19bc32346358cde 0x1976337865c8c8f 0x4a334c66f0cd1 0x3b400940df81be)) (q (w 0x396072801281db 0x4a06ac0d50025 0x3ac00940e181c2 0x19be3e6801281d7) (w 0x4a33dc7d30025 0x1f6c009467f8fbe 0x1a3e3c280128d03 0x4a358c7d70025))) (q (q (w 0x2c07d40138e76 0x3e00780fa8017 0x12fa07dc7bb01f5 0xac425e44bf8562) (w 0x130615884c0897b 0x12f225fc4cb097d 0x132c26044bd8996 0x1af6434899a8983)) (q (w 0x293a360c2b9025d 0x136454d46c389a6 0x39615c80e48d8b 0x19ba06ac7b901a9) (w 0x21a407d466f90ce 0x19ee436867a81f7 0x1a0233fc8790cfd 0x1e44347468190ea)))) (q (q (q (w 0x1ac643886b08d1f 0x270a009c7450025 0xad44f946e5853a 0x1c5e30488f48e0f) (w 0x2aba38cc60515e5 0x101417d473583ea 0xd3c257473b881e 0xdc41cc87168e8b)) (q (w 0x1eee55989128f0b 0x29423e6c6c70981 0x1f5e3f687d3862e 0x12ca3edc53d0ae5) (w 0x194c3e947df87b6 0xdc41c987d68ca7 0x23d6104894e8faf 0x4bc2cd499b8bc2))) (q (q (w 0x2cd44e1ca830fd6 0x15343f587f705a2 0x27ce3f587f705a2 0xb2c4e183f90789) (w 0x25324e1c9f31582 0x12d2527c00f0016 0x117c2274a5188be 0x2abe3548b169537)) (q (w 0x27ca559c31715dd 0x10ac1e24aef9582 0x2c3617a892695e7 0x2c7e1cb838b0ad1) (w 0x12543f64b31896a 0x2cce1cb838b0f56 0x1fac09787f70d05 0x2cd654189f30596))))) (q (q (q (q (w 0x2d064a582a30fcd 0x249a5a1ca2d1225 0x9ea281c5010a06 0x120436582a304ae) (w 0xcac59885d90fce 0x14a25a5c5bb1582 0xc0c073831d0a82 0x40c26f82d905f6)) (q (w 0xfcc1d4811f042a 0x1f8c1f88943040a 0x1b74597866703a2 0x2c5c4a085ff0fca) (w 0x10fc3f78ad50ec2 0x2d2c57784010856 0x1fa43fa85a50382 0x1fe43f5812f0f52))) (q (q (w 0x1fec3f889f30676 0x40e4e18b351506 0xc7610780811629 0x3d426fc03f02a9) (w 0x1b142e0854184ba 0x2bbc57984b50fca 0x27cc1658a83163e 0x40e4e181030b32)) (q (w 0x15da2ccc9150ce1 0x18044004aef8a92 0x1b2c0dc8a4e963f 0x2b042ea85d90b06) (w 0xe5c3fb87eb06b6 0x1fac09785a5096a 0x27cc1cb85bb1506 0x180c30387fd0fce)))) (q (q (q (w 0x2bcc5604b35963e 0x40c59a8b1f0596 0x2cc2081c9f31386 0x40c4f9847b1506) (w 0x84448085d28207 0x95c22882a30d56 0x27ce54e87e29387 0x1692570c3dd15c1)) (q (w 0x1142579c59d07be 0x2a9c3708b1f8d5e 0x155c3f687fd062e 0x2c7c4a04b318ac6) (w 0x158c3f64b1f862e 0x2d2e2ab87fc966b 0x2cc43fd4b55954e 0x2cc625c87f108be))) (q (q (w 0x125456a82e70fd9 0x2b843f88b3116af 0x2cc61f0847907ba 0xa94104825701c5) (w 0x1ba42bb8189054e 0xdc429e8aa70dba 0x1fec19587e7096a 0x1fac3fb82d11662)) (q (w 0x40c2ab87fd1506 0xcac53a859e8657 0xd8c19b87f1062e 0x40c3fb82d11662) (w 0xcae54187fb0fd6 0x12e434d86df16a9 0xcdc3f8832b062e 0xb4459887fb06c6))))))))) (q (q (q (q (q (q (q (q (w 0x2a0c08187eb0fee 0x1b7c34d432b8972 0x2d563fd87fd154e 0xcae081832b1669) (w 0x2cc41958a750b35 0x40c3f587f705a2 0xb4459887df1506 0x2a0c08187eb0fee)) (q (w 0xefc19b87f08657 0x1fac3f68acb092a 0x2a0c598832b0ac6 0x1fac3fb82d10206) (w 0x1f7e131861c8657 0xa5a53ac0a901c9 0x12da598c8eb13f6 0x25f42284b5986e2))) (q (q (w 0x2d762dc893696b7 0xa925afc08101c9 0xe4c25a4b6184f2 0x2d962a4857296c7) (w 0xcaa330c3a70cc1 0xc5c2284b679582 0x2dae1e2859a96d3 0x17c425c8b6d8b4e)) (q (w 0x25dc36f871b154e 0x14244e14b6f8d5a 0x1fea284c2fb0c3a 0xb2c5b7846d16d2) (w 0xc5c236832b0892 0x14f408185630fda 0x270e54187fb0ffa 0x1f9a5b7c46d08a1)))) (q (q (q (w 0x1b1c3648b270a12 0x99413481e70b66 0x17dc2f884bf027e 0x1b7c38d8aa70a5a) (w 0x20045b786ad12ee 0x11b43f289c30856 0x16143d487e90fea 0x2d9c200833b09b6)) (q (w 0x158c3f683170a7a 0x1fec19587fd0206 0x1e43f145099506 0x270e04f87e48a5b) (w 0x14262848a838f0e 0x17da5b3c48115cd 0x8444dd82a304be 0x7443f18943162e))) (q (q (w 0x1bdc2f94b6f8382 0x166414c4b718aee 0xa6448185d296e7 0x14242ab810296eb) (w 0x3c0058a008a13 0x2de61d3859e96ef 0x14416a830308a5 0x1aa434b83690032)) (q (w 0x1fb458b8941062e 0xdc41cc838b0e7a 0x1fec19d87a90fea 0x2df603c8ac296f7) (w 0x1ff4591c53d1645 0x3c413d4b7f8ff6 0xe641cb89c3037e 0x14f43fe4b8182d6))))) (q (q (q (q (w 0xf0c5be89f29707 0x28025bec47b08ba 0x744057820f0226 0x2d045c082a6970b) (w 0xd345be8239170a 0x1bbc3f384b513e6 0xfc2377c10308f6 0x1ca44f9c941165e)) (q (w 0xcac28487f10dde 0x1ca629e8aee8ddf 0xe9c1e186ef0fdd 0x1fc423d834d08ba) (w 0x12d2377c32b0a12 0xcac28487f108f6 0x29c3f245098dde 0x2bbe05087868ddf))) (q (q (w 0x2cd25a0c34d08b9 0x2b2a5bec7f1092a 0xca43994b818ac6 0x11ec5c083c308ba) (w 0x40c195850916fa 0xcae21a8b5c8653 0xca408186031695 0xa9c02f809a8207)) (q (w 0x1c244d683f48653 0x1d8419482110b9e 0xe9416d87bb0822 0xca63fe84fb0fda) (w 0x14f42c686f50be1 0xca2284c5a90976 0x14243fd87f90abe 0x1ff43fc85a90762)))) (q (q (q (w 0x1fbc54f82e88653 0xf9c1f0845f0652 0xb4423c87f107ba 0x40c3ff87eb0fee) (w 0x14d454f8ad48653 0x11e41ee83e10652 0xca63f587f705a2 0x173c29a82891229)) (q (w 0x283448085791616 0x17d438d87230e42 0x117c19487e713f6 0x1ffc2d483dd08fe) (w 0x1fac3fb82d10206 0x1fe43fe84fb06e2 0xca612f82a48513 0x1be434945098312))) (q (q (w 0x12ec3eb85358b1a 0x1fbc1d885550ff6 0x40c3ff87eb05d2 0xe4c3f684950ff2) (w 0x1bd61db8a568d27 0x16a41ee83e10d25 0x200414481030ffe 0x1fdc16884790fe2)) (q (w 0x1cc416842898fd6 0x113a349c7eb0fee 0x27941f8473192fa 0x1a4a585c44f13cb) (w 0x25f422642898512 0x1fb429e83170be2 0x1a4e2ae85630ff6 0xc5c2f889dd06d1)))))) (q (q (q (q (q (w 0x15743fd497d8a7a 0x1fb4169897d13bb 0xec43f782e707fe 0x25f61b8845f0d26) (w 0x25f25becb1b0be9 0x11e43f883dd07c2 0x40c3ff88010b52 0xa243f587f705a2)) (q (w 0xec4227497d8ffa 0xf844be84b69703 0x25f63f587f705a2 0xa8a5abcb570fe1) (w 0x155c4be4b858422 0xf741f0828916ae 0x1fac3fb82d108f2 0xf941f086228513))) (q (q (w 0xa243f587f705a2 0x113435786f092fb 0x1fb429e83170ae6 0x117c2ae85630ff6) (w 0x1a9a5c3c3b106e2 0xffa5c4c53d062e 0x13e45c387ef09da 0xf844be85dd096e)) (q (w 0x11e43f883e507ba 0x1ffc3f587f705a2 0x13b63fe82890206 0x13b456a8b571699) (w 0xf941ee847907c2 0xa243f587f705a2 0x113435786d289db 0x1b4e18b82db09c2)))) (q (q (q (w 0x15643fd87ed0976 0x1a8a4bec3b10aaa 0x25f43f78b578ab2 0x40c3ff85dd09f2) (w 0x11e43f883dd08be 0xf8427689370ff2 0x1fac3fb82d107ca 0x9145bb497d8512)) (q (w 0xa525c3c7f70482 0x2d5c56a45998b32 0xa24276893712fa 0x11e41f283dd07c2) (w 0xa263f587f705a2 0x13b638d89771701 0x17c2142c2fb0509 0x26ec226858d0a4a))) (q (q (w 0x1c9c33c829a92fb 0x2d5e0408a008537 0x1eea5c0c2890965 0x1a4a5c5c2db0b52) (w 0x2a0c5c6c5a908da 0x1ff43f68b8b0ff2 0x24125c7c3b10802 0x158c3fd85a90a7a)) (q (w 0x12d41b88b8f0abe 0x1ff414481030ffe 0xb4421187ef0802 0x2ba2482c7eb0fee) (w 0x27ca5c7c7e7045a 0x1fbc20089f38762 0x2e0448288009723 0x289e51385d0920b))))) (q (q (q (q (w 0x16325c9c2d514ad 0xbec36b4b958b4e 0x12ec2d485348daf 0x155c3fd87f90fae) (w 0x1fbc1d884b50aaa 0x2e0421181030ffe 0xa243f587f705a2 0x1b8a3ebc9051002)) (q (w 0x151e0b2854705f6 0x142a371c55705d1 0x1a82285c6370daa 0x12ec1f785290dbe) (w 0x18de1d8831705b6 0x10436acb391401 0x15743d5490588ba 0x155419b4b978b52))) (q (q (w 0x1f5c4e44b998fd6 0x148409b8b248faf 0x11743278aca8a43 0x12cc21183db15aa) (w 0x1fac3fb82d10fae 0x279422942898512 0xfc2327c7fb062e 0x27263f787d78762)) (q (w 0x27962a28543124d 0x171c15381890af1 0x5ac0df4acb8422 0x174a5cdc2a70546) (w 0x173437387091596 0x97c1514acb8e12 0xa925cfc5f3173b 0x2e8e0d98ba184de)))) (q (q (q (w 0xb4414484351701 0x11725c0c7eb0fee 0xfd41b483a70622 0x262c4a089ab0d2e) (w 0x2e9e2d385e0974b 0x2ea657a85f50422 0x15e25d5c5a70e59 0x12ca526c299149a)) (q (w 0x25d456c4bad886a 0x178a4bac5fd04ca 0x2b045c04ad98472 0x1fe416d87ba975f) (w 0x1a4e2d483b10d26 0x3fc094802700c5 0xaf417d863d01ce 0x1ea43f487f5075a))) (q (q (w 0x6fc1bc844f0422 0xa940c481330af2 0x99c0a687e70546 0x1f942a2825f13f6) (w 0x26ec50685f10bea 0x1c24385871112ee 0x13ec48985390e2a 0xcec2ae87f9098e)) (q (w 0xd541a7835b0b52 0x1ff4240878706ba 0x9e3ff880108be 0x141411682230509) (w 0x1c8448085cd0ba2 0x14f45c685f1075a 0x1d8401387fb0ad2 0x1ff434987ef085a))))))) (q (q (q (q (q (q (w 0x1fb419d87e90fea 0x20043ff85a90802 0x9e240878708be 0x2c9a094cb030899) (w 0x163c2fa813f0382 0x1b7c37c871b0a5e 0x114435686ab12ee 0x1fe43fd84bb062e)) (q (w 0x117c01385570aaa 0x20043ff85a90fda 0xa1611b82a2804f 0x2e2c3fc855d0c9d) (w 0x100440087ef0762 0x193e25a83970ffa 0x15e2349c1890549 0x28342fa87850a12))) (q (q (w 0x244c38587111376 0x1c561b885a909f6 0x1b442e882230c79 0x1c842828901057a) (w 0xeb429e85f10e5a 0x1fe42ae8b8d0ff6 0x1fa43fa846d0e2a 0x1ff41b885a90676)) (q (w 0x1cc05f463d872e 0x1d8431e8a828da3 0x9c25a864f085a 0x1ffc20087f10fda) (w 0x2ebc0818b811002 0x18f622f872a804f 0x8b42fa8b9d0fcd 0x2c5c57489bb0422)))) (q (q (q (w 0x1fbc21687610b52 0x100422f863d0762 0x1fbc2ae8b7a8c9f 0x1c565c084011666) (w 0x2e5c3fd853d173d 0x10b43b08b8f0f0b 0x2ba44dd82110e2a 0x12d41cb87fd162e)) (q (w 0x2e0432785a90802 0x9c40081030ffe 0xffa013cbaf0fe2 0x1134327c2d3074e) (w 0x1eee3fb8b768e2b 0x1fba1ddc70f0775 0x112c2c6470f93e6 0x27ce2ab87f88897))) (q (q (w 0x1bb235dc37b0d75 0x2c9e5078b03883a 0x6d43dd4b339002 0x2dee068829496ef) (w 0x141c2bc81230b9d 0x2e361d3872a9717 0x23b25c7c53d0be1 0x2c9c35d47158e2a)) (q (w 0xf241ff4b9f9002 0x2ece1d3844e9763 0x1eea5dac1bd0549 0x2c7c3fd4bb7847e) (w 0x2ee45cf89189773 0xb6c34f898a973f 0x2e7e2328b9e8d3f 0x2ee61a1833f06d1))))) (q (q (q (q (w 0x166a5ddc2d507e5 0xfca5dec3f1074e 0x1ac1dc4bbf85b6 0xa9a1dcc58f0b1a) (w 0xe41904bc1837a 0x11cc577432186d2 0x2e7c5e2c7f11787 0xd2419f8528978f)) (q (w 0x24161e189049793 0x97c3f381bd0551 0x2f3630e86d89797 0x17d4108828d1795) (w 0x2f2e58b89bb1236 0x2efc35d89f30ff9 0x2f1c3f7898b1356 0x296052848a979f))) (q (q (w 0x166c2ab8555025d 0x169c2d487ff0786 0x122e57587eb1796 0x1cf25e5c2e507fd) (w 0x259c251837d0916 0x200435d87fd1282 0x2e7c3f88bcf178e 0x257e4af84a48917)) (q (w 0xb1c0524b9f8bea 0x2961e1802b058a 0x122e4008b270915 0x2d425e3c5a9171d) (w 0x17025a8c5c10b7e 0x19c414c4bcf83ea 0xb2c1e381fc97a3 0x2f5657c84b297a7)))) (q (q (q (w 0xb2c5ebcabb0969 0x11725ecc7f70fd6 0x296c1524bdb878e 0x2f76386810294b7) (w 0x2e02514ca290ff1 0xec45594bd997b2 0x2f6422f847b0fe2 0x1fcc5c085550ff6)) (q (w 0x2f663ff87ef0916 0xb141b183c71731 0x84448d4b99858e 0x1f9c25b82a30802) (w 0x11f42fa825f13f6 0x1ffc2d48b9908be 0x122c3f9839d1002 0x2e6658b89bb17b2))) (q (q (w 0xec4559845f17ad 0x15543fd8b990fe2 0x1fdc3f58bd9058e 0x1ffc3f7848b0fe6) (w 0x2f6616d83ee9733 0xb6c34183a707dd 0x10042ab87f9025e 0xb1c3f787f70fd6)) (q (w 0x15544c589ab096e 0x1fcc5cc8103073a 0xd345ed4b998916 0x2e04165847b096a) (w 0x122c3f98363004e 0x2f1c5cb87fa97bf 0x1c3425b845f0802 0x2e5e58b89bb0ffa)))))) (q (q (q (q (q (w 0x279439d83ab07e1 0x594133854301ce 0x11f42fa85f10f0e 0xdc45c5870d08be) (w 0x1ea43f487f5172e 0x24044d587fd0fde 0x283458b89bb1316 0xbb43ff85a90d36)) (q (w 0xec454d870c972f 0x1fcc5ef8b970fe2 0x2c5c35487ef0916 0x2e5e40087ff1732) (w 0x1f9a30bc61715d1 0x2f745cb4b319662 0x1a525eec48b0fe6 0x137a34ac78713f6))) (q (q (w 0x2dbc12e82a502ce 0x1fec5bf853d04be 0x2efc3fc4b6f8ffa 0x1a543f38b6f0aba) (w 0x12dc200843d0ec2 0x19e43f287ef1002 0x2e644c589ab0bfe 0x11f422f8b970206)) (q (w 0x1a5624587f317ba 0x1e1c3f380c71661 0x97c52d4b318e7a 0x1ff43fd8b7f0a7a) (w 0x1cea52dc69b141a 0x15cc56586c70682 0xb6c27d84c106d2 0x148c2ae87f91452)))) (q (q (q (w 0xdc41cf8b3114b6 0x20043f487f50d2a 0x17fc33c89150fde 0x1a6c50689410d2e) (w 0x40c2c28b990ffa 0x2f7423e845f172e 0x12fa1a0c48b0fe6 0xc5c30d8b550c7e)) (q (w 0x15742fb87fb04c6 0x16d42d987f913ca 0x174c48d84fb0a0e 0x100421e8761045a) (w 0x20043d487e90fea 0x2c5c4dd898b1202 0x40c17685850ffa 0x1fea34ac48b0fe6))) (q (q (w 0x1fe42bb855d0a7a 0xdc41cf871711d6 0x1f9c34a84b70e2f 0x1ff434d8a0d1002) (w 0x1a5624587f30206 0x2dbc514c55d0ff1 0x1ff420085d309f6 0x242a598c98b1202)) (q (w 0xdc452d85790aba 0x6241088b31096e 0x1a5413882a50546 0x1a6c50687e51002) (w 0x122422f8b990ffa 0x40c16282c717ba 0x1fc424587f3172e 0x1c5c08143418682))))) (q (q (q (q (w 0xa8c03a809a8d2b 0x1c5e2a1857280eb 0x29c45eb490b86ea 0x1004216861694e3) (w 0xe741cb8b808c2f 0x185c2594b31895e 0x1f9c24587f30682 0x2df25b7c8010ffe)) (q (w 0x2dbc22f847d13f6 0x16a43f3848b0fe6 0x2ec25cbc8010ffe 0x25ba5ccc2c705fa) (w 0x2f7e0138bdd8852 0xa245f0cb99096d 0x26ec2fa89fb0902 0x2dbc22f8b170c2e))) (q (q (w 0x20043ff85a9172e 0x1f9c24587f30682 0x12dc2a486948513 0x10a4400896f0ffa) (w 0x1fcc1a082890206 0x1fac53842898916 0x122c3f983410fee 0x152423d8bde8a93)) (q (w 0x1fcc1a083631702 0x1fcc1a08bdd0916 0x8443c245498916 0x16a4259840115d2) (w 0x1fcc58b89bb0ffa 0x1ffc40082890916 0x11ec01346178a92 0x1fcc1b18b810c2e)))) (q (q (q (w 0x12f42c640278916 0x187427d83cf0d92 0x2e2c2bc8ae913ca 0xa8c1b881890422) (w 0x1be42d484b7054a 0x1a6c506898b1202 0x11f43c382670a8a 0xa243d487e90fea)) (q (w 0xd04013842905da 0x2f1c2f8848b0fe6 0x185c22f85f504be 0x15243fe8b171376) (w 0x2f843ff88010b52 0x1fcc1a080270852 0x18f43f840278916 0xbf41ff83a70786))) (q (q (w 0x40c21484b3096e 0x122c3f98341004e 0xa261d8872a804f 0x83a1a0c3c7066d) (w 0x1874382448b83a2 0x185e4b389de8a93 0x18f63fc82db1749 0x15543fe837b0aba)) (q (w 0x185c4a046958fe6 0x185e2aa87fd06f6 0x1cf43b082471781 0x32c06480c50fce) (w 0x9c4efcaef0f0b 0x267a30bc45f0c2e 0x1aec206876100ee 0x1a5422f86170ffa)))))))) (q (q (q (q (q (q (q (w 0x20c4cf46178fe6 0x271a30bc6170fde 0xcfc345c3210d16 0xdec533840905b6) (w 0x185c3f8469587a6 0x267e36b850c8c2f 0x2ea2577c2390541 0x19e458b89bb13f6)) (q (w 0x1925b7c7870bfe 0xa945c38b9782e2 0x2dbc3f381bd054e 0x2f1457584010142) (w 0x1fc41b8837d0e7a 0x129c1bd87fd004e 0x1fc44a089671786 0x277c3fe4b6f8fe6))) (q (q (w 0x1f9a4efc02706f6 0x1e1c065878514b6 0x9c4ef8bc30142 0x185c3f987f116de) (w 0x1e161bd8b4a8c2f 0x277e10884010bc1 0x1096217842505a1 0x296e23784030945)) (q (w 0x10e6220843905a1 0x29fa220c247054d 0x144449b8b4b87ca 0xf841aa88f296df) (w 0xb1c28b8a7e91e7 0x2ea626285e0974b 0x267a5eec2470bc5 0x82c08a499f824a)))) (q (q (q (w 0x45627b8023025a 0x1ff2105c1d504b9 0x2f7e27c85170ae6 0x29fa5f0c55d098d) (w 0x185a5f1c2c7060e 0x2f8c25b4be58966 0x2f9423d8b810fee 0x2f9601386170fe2)) (q (w 0x51630d86490289 0x2f9e4c586f90b19 0x2fa65ed89330969 0x1fdc53c847b086a) (w 0x2f9421587f10fd6 0xa2230bc617004e 0x1fcc3ff861708ca 0x1b5458887608513))) (q (q (w 0x129c22783a700f6 0x1abc2aa87fd06f6 0x119448a89410d66 0xa243f787f30c2e) (w 0x2f9627c84e48513 0x13125f5c2330bc1 0xe9c36a4bed83ea 0x2ecc1744bef889e)) (q (w 0x2fce16d83f497e3 0x25043578a9b1661 0x185c3ff83b10512 0xb1c1658b809537) (w 0xbec16a83f49663 0x2fcc25e4bf58d8e 0x15cc2f5858d17ea 0x1fd422f846915c6))))) (q (q (q (q (w 0x113c48583b10fd2 0x1b9c59786af0df2 0x13e448a89411316 0x1fdc54d8a7f0ffa) (w 0xa2459880270a46 0x2a6e30b87ff0762 0x1fdc53f8301175d 0x1fbc59884491762)) (q (w 0x185c14480271536 0x147407884c48513 0x25043578afe9537 0x2fce3fd8baf862e) (w 0xa243f98bf58c2e 0x2b8e22f8ae297ef 0x2b8c55985870be1 0x2d54373871b0ae6))) (q (q (w 0x185c18b87ff122a 0x1fec3fe853d17ee 0x29fc27c85110512 0x2fdc59880270fee) (w 0xb6c5d887ee95c7 0x13e455e4bf985a6 0x262c5368bf909c2 0x112457187f90976)) (q (w 0x185c14487fb0ffe 0xa265fb8b31004e 0x246237ac3ad0de9 0xa2420084650d76) (w 0x2f62571c6170fe6 0x2b8c5fa4bd98762 0x6f42c14ae38fe6 0x33c1b887e70e7a)))) (q (q (q (w 0x2b8c2158b9097eb 0x185c3ff8289004e 0x185e5038bd88513 0x281e015830107fd) (w 0x972571c5bb17d5 0x97c3f281d1029a 0x1eec3b080d11442 0x8e411d823d0fce)) (q (w 0xf0c5034b918422 0xdec29e854a940f 0x153c0da85828a97 0x27844bb8714836b) (w 0x1ff4288812e8a9f 0x13e42ea854b0b36 0x152e20087fb0fd6 0x1c561ad835108b9))) (q (q (w 0x10924f0c0d10951 0x2eaa212c3c30e2a 0x13ac3fe859b0a7a 0xc0417487850a22) (w 0x1fec1b187eb09f2 0x17da38ac3ff08be 0x10344f0478588be 0x8f411c87610fce)) (q (w 0x1ff42aa8bf293c3 0x10043f984650d76 0x2cfc5fa87fc9757 0x1aec575854b0946) (w 0x24543598bc3015a 0x10cc212802b0ec2 0x1fdc3f583c3085e 0x1fc420087f3004e)))))) (q (q (q (q (q (w 0x1f6a212c2891756 0x100434f454b86f6 0x10943f7855d0ff2 0x11c45dd899e8fb7) (w 0x1a7c35d8a5b0aee 0x1acc1bd853d0a96 0x250459789150dce 0x27ce5df89f2933f)) (q (w 0x2504597899f0ffa 0x10943f787db0ff6 0x9c2e187e90fea 0xf12212c4010fe6) (w 0x152c4ee47db87b6 0x144448a87fd0dce 0x27763f9802709f2 0x1fec57fc31715fd))) (q (q (w 0x2504357855d167f 0xe9c1744bab8fe6 0x1f8a5ddc7fb1566 0x2efe0e082091286) (w 0x2ecc14482110b3e 0x250435787f308ca 0x2f0e01384250bc2 0x62414782a90fcd)) (q (w 0x97c1bd8579094e 0x145c2aa8bba851f 0x175c2fa828f0ffa 0xd8c3f58bc30b4e) (w 0x1fcc2328425004e 0x1c6c37386b30fde 0xaa627c8bab122a 0x2e363f984651719)))) (q (q (q (w 0xf3c1dd806b1285 0x2e3401582ed089e 0x150c3fd8b910fc6 0x1fa43fa86bb0a7a) (w 0x16ec4a086af0b0a 0x169c2f885e30422 0xa2421282a90bba 0x1c6c3f98465004e)) (q (w 0x4cc5bb42a9922a 0xdc41be85830e7a 0x1ff42aa8b3e8777 0x1fcc4a086af0552) (w 0x100c18982fa8553 0xe9c1f7844d0812 0x148c260859b0d8e 0x1ff259fc4b90b0a))) (q (q (w 0x175c2fa8555051e 0x2ebc3fd8b3f0b4e 0x1abc53682db09c2 0x1acc373871b165e) (w 0x24544a0898b0ff2 0x1fa43fa84f913ba 0x1fcc23280270512 0x10942ee8026851f)) (q (w 0x98427f89e493bb 0x91c26087e709c2 0x103417d87610d8e 0x1aec2a18a5b0812) (w 0x178c2aa87fd06f6 0x16143d487e90fea 0x29b43598425004e 0xb6c29185f51316))))) (q (q (q (q (w 0x17c4144855d0ff2 0x1c6c14789dd0b4e 0x2fcc3f98465122a 0x1c52147c2a90fe6) (w 0xaa61e18905140e 0x2ce448280a51401 0x109414787f10786 0x2efc2d240a58512)) (q (w 0x14f43fe8557025e 0x8442f880a50ff6 0xaa42ee85e30b4e 0x1fcc01387eb0786) (w 0xa2414787f1084a 0x28a2052c9150e36 0x1a3419082a985b6 0x242c52d84090cd6))) (q (q (w 0x15543fe837b0d76 0x1fcc3f487f50a46 0x245437386b3051e 0x2943f789410d2e) (w 0xe9c1fa471589f2 0x277616d82890b36 0x1cf42bf804d00c9 0x14941b4837106fa)) (q (w 0x16ec2f882d10f76 0x13844ee85a70b72 0x145c3fc812f05b6 0x152c3fe85110a32) (w 0x1fac27c87150ff6 0x1fcc14480270fee 0x1a5c48a871b0dce 0x262c5368941165e)))) (q (q (q (w 0x1a2a292c0a50fde 0x17742d385f10a86 0xdec35d8a5b0812 0x1fcc01387e90fea) (w 0x1c6c359828f084a 0x148c4a08697122a 0x2943f785250552 0x2a2c2f847159232)) (q (w 0x1c6c21280270a7a 0x1c543fd8525122a 0x1f9c37789fa8e2b 0x128c2068761048e) (w 0x17c42fa853b0776 0x17742f185a70b76 0x1fbc29287150ffa 0x2454359871b014a))) (q (q (w 0x10943f980270512 0x1a7a052c28f0fe2 0x1fec2ae87f90d2a 0x1fcc3f487f50a96) (w 0x250434b89150dce 0x29422f89050fde 0x1094144828f0fe2 0x144431e43bb89f2)) (q (w 0x29422f89050fde 0xa24212828f0fe2 0x149601383bb0ffa 0xb6c292849b07e5) (w 0xeec3fe85110ff2 0x1fbc3f98941165e 0x9c052845f120a 0x1094144828f0fe2))))))) (q (q (q (q (q (w 0x1a34204866a8777 0x148c154832107e6 0x1872292c7e90fea 0x17cc3f3816104c2) (w 0x17742f185a7048e 0x103434281250ec2 0x14f44cf82f90aee 0xdec29287fb0a96)) (q (w 0x170c3d487e90fea 0x1a5c48a871b0dce 0x11c42378941165e 0x117c48287ef0fe6) (w 0xa3c3f88027014a 0x14961dd84250512 0x98430e811d0405 0x1f9c0ac8299052a))) (q (q (w 0x1d8412482470f76 0x1024206849d0d0a 0x1fd44f087e313e6 0x1acc33887a90fd2) (w 0x16ec4c58971122a 0x1ff42f182110bba 0x24143f783bb0a4a 0x2cbc237847108be)) (q (w 0x10943f880a51282 0xa243f9828f004e 0x92424d89f28493 0x24143f785250ffa) (w 0x25040528b2f08be 0x109414787f10fe6 0x10ec17540a58512 0x9c14480a50206)))) (q (q (q (w 0xa3e18183f48493 0xa821ddc4590a71 0x7445a9442584de 0x18f617e84b68a4b) (w 0x40c21d8bb307fd 0x250435787f1004e 0x10ec31e80a50512 0x9c05282890206)) (q (w 0x1cf402a828e8c7b 0x1ea43fa84b7073e 0xda418c810305da 0x1fec31e87ef0552) (w 0x2cbc2f885430a7a 0x24544a0871b0d2e 0x9242ee85a70fe2 0xa2405281030876))) (q (q (w 0x2bc3f2428f804e 0x250a31ec3c30daa 0x5c31c810503ba 0x130427084e709fe) (w 0x157432b86450ff2 0x1fbc15483210d1a 0x151429e87fb0c7a 0x29b42f885f50a86)) (q (w 0x25044c5871b0d2e 0x1fd41478449122a 0x17742d385850f52 0x10ec12485e30422) (w 0x9c14480a50206 0x40c21d84b68493 0x9c14480a5051f 0x1ff2124c24906e2))))) (q (q (q (w 0x40c21d824912de 0x1b3c01380a50512 0x29414481030876 0xbac2ee4027804e) (w 0x9260138b3a814b 0x1c64144cb110e65 0x1c3c20084330ec2 0xec18f42a98802)) (q (w 0xbae2f8852b0b5e 0x14f41c2838116aa 0x15643fc87fd0976 0x1c6c36e84a30ac6) (w 0xaa448a8b170d66 0x9c3f687e90fea 0x9243fd87ff0802 0xc8c5ed42a98fe6))) (q (q (w 0xc8608e8926863f 0xcf40ae85af0b62 0x17c42ba8b090ae6 0x14f45aa84e30a56) (w 0x1fe43fe8b7f0976 0x157c2b185590ff6 0x1b9c38d8a6d0dba 0x1fd448a898b162e)) (w 0x9c3f687a90fd2 0x2d8c4f90ffe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048975366),(5,1026919682631073927),(7,1026919682631073931),(9,79174099320848),(15,109962371203209),(16,109412682498185),(19,6420043450085575999534),(20,381132868086438622484051445136945460682762),(21,8966176081197418266670),(24,7822338328240803946633),(46,614085967264501865862003212471),(56,119860593377375),(58,8154433764214355206280),(71,15101075551),(82,1121530462735106249),(94,1035945575462789254),(106,9262120995),(111,106663836205190),(112,106664104640646),(113,106115355820211),(114,15234842758),(115,14905419600110310195234),(116,106663970422918),(117,106664238858374),(118,106664775729286),(125,107214464712872),(129,1094498417932353582),(130,10846928735012546469894),(138,8560329705973257543854),(139,1035923583082487942),(140,1035927981128999046),(148,287236849347507371761057022026),(151,128658297348290),(152,8855486620552901755047),(162,247603725590029681966163705866),(163,1342130966025822218),(170,1053937981860438154),(171,1053944578930204810),(218,8892375593004521857169),(227,1378131176279400466),(228,1378164161628233746),(233,102266796671155),(234,133053122248883),(235,133053390684339),(241,16617053857906804222971012032785301525),(254,1058469622188753101),(261,8929070911221921120426),(292,8670753411353704644654),(294,1116998273120780440),(296,1116994424628682904),(322,106115490046105),(324,7932883631359670886425),(327,9187573047125825929262),(333,115154906977543263422382112),(340,41377130266592318493981496860020817966),(350,14499591248083033849922),(368,12027664488512367419398),(369,66801232180508277658476745),(371,1040450275608510671),(372,69521204589670402503540930),(373,2329664114368916062091060844262885778850932163770996817986),(381,14942313105852063088706),(385,2028466291749516060052333485178886),(398,8486331036855090684078),(399,73148129640483477639520461),(400,16617053857906804222948496783695994914),(402,12885680192),(404,12953452605),(405,9187573055923462873301),(410,981897982156300426),(411,70730278001252019864174786),(412,1053962173263995018),(416,4908922546521090517159659309727938),(421,130567973429475023482601484),(431,14698266670),(476,916177787583101432530488442964),(477,8707921672962987221162),(482,119861130461395),(483,133055269994707),(484,133055538430163),(485,133055538446547),(530,869297544769175725),(531,8412692696941886718105),(536,119861130412127),(540,9187505488733100589209),(544,136902151110809),(547,569520428081687583222958457026),(549,111829918476946138735534155),(578,123160135155868),(579,106389641527148872540094481),(581,1094477526137757862),(606,194620672491619),(607,194621209362531),(608,194621209395299),(610,134706416484532),(611,16242229475),(623,128654538801323),(630,14056936949807047204951),(641,20106703344301110340738612848971055138),(644,12952510513),(645,2271889873848535090615370251567138),(646,13282196222757367775272),(647,13282196226605859799080),(654,1080992019110232232),(655,1117020816129196200),(656,1117024664621220033),(658,73450729886136926427529384),(659,2454451368833296749082463590277145),(662,95667779715118),(664,13208413754460270772294),(665,869295345343209638),(666,1508769654561849426),(672,8633923006042501169326),(675,2271899778577775247328590166507581),(676,13761721467540317995042),(677,111225898279994342463250511),(678,15101239507),(679,68625776815219043325679982822327705674),(680,1067481769849888940),(681,131957301805228),(716,38689094508322055652835360),(728,4908920056735007186423423624003630),(731,13724918087124272185396),(735,136355885252793),(736,136355885252788),(767,237503102304318),(778,14351864145614343323654),(779,2596433186609757704566984049025086),(780,282280554021248159845097685010),(781,14315123789751604543522),(782,15089887040847405711394),(783,125908444364895),(784,1026944424864284875),(785,75264635363109006095352008),(786,1544768760807088178),(787,3547439),(788,106115490046121),(790,3547417),(792,3514653),(793,3547421),(794,3350817),(795,2332744531810993868252225357930575),(797,14794739135668052885538),(799,3187043),(800,316946806011927642579824992335),(803,3350823),(804,3186987),(805,3219763),(807,118761684885575),(808,3481903),(809,2170472871651935988428787184951366),(810,3186995),(812,963869287847886934),(814,3350835),(815,1121515066820534441),(816,134156726853715),(819,3547447),(820,3350845),(822,3285347),(823,9262121061),(828,3547457),(829,126453099315302),(830,2028448957264014187361744988487686),(831,133050169081970),(832,131950657454192),(833,9150679560628882538706),(834,15052993570294320398402),(836,616566683599825468032359530663),(837,3724368744495445259213762556098501381221564482),(839,85771169087516),(840,21269615559050744104914389037192839197),(841,12953550897),(843,3514703),(844,3187027),(845,233105055793214),(849,616563661100750440629039333570),(851,316945294522589212418289254460),(852,3416411),(855,3514715),(856,128652122570858),(861,316946805790553202896428195902),(862,15369060486),(864,15705358563),(865,15235301551),(866,136355885326525),(869,12953518253),(870,3039591),(872,66498742345067553988214924),(873,17780534069267299817583672046115242063),(875,13318999627365622546498),(877,100617260679225),(878,3416427),(879,3481963),(881,72845750593610632733982914),(882,8412584596255769239727),(886,118209177305112),(890,2332724719933924086383570313297926),(891,3121521),(892,3449203),(899,1013429776818987146),(902,15101296841),(907,13577380161131920359501),(908,436899197540089888),(910,104879037654952797627088928),(911,1121529913046130869),(916,38689795673765634493628464),(917,4722789871818260496446),(918,38689906381259372707414096),(919,38689205319407381120532512),(920,1715923141249425490),(922,601711403054460793406279295120),(925,122408203798455938494070850),(930,1013428677374484683),(943,83572145831960),(962,1711489363026477116),(981,39881505258598139833486258552131010606),(983,102816552108086),(985,7121280983699282927679),(987,12953452601),(989,810743601982406702),(991,113258959781966),(993,72544146228911994165379216),(995,1121530461929537689),(996,123154564431968),(998,222109000089699),(999,981897980679020598),(1001,826976288808761382545797021775),(1003,12618090912057635045463),(1005,119861331804371),(1007,123616354697178089397747746),(1008,136348703965304),(1140,1094495120471548102),(1141,864786795631353905),(1142,12322934001327489499206),(1143,196819561537603),(1144,196819561537571),(1145,1026942225639678146),(1146,12483764403),(1147,3383655),(1148,2941231),(1149,9150621011629736509529),(1150,38689094508322055652769824),(1151,9150666047626010296409),(1152,3449209),(1153,3088705),(1155,13909421554458692288560),(1156,96718234961208694821617681),(1157,13577380161131920351309),(1158,100067235602495),(1159,3088737),(1160,2454451367624149564049094705676313),(1161,13872496542763753201752),(1162,227057741840446),(1163,927847080649941009),(1165,38690090862203211029659704),(1166,194072393007166),(1167,38689205319405182097276960),(1168,3088743),(1169,8855473062466563088465),(1170,105565666721856),(1171,2028448957264014187371642338213922),(1172,3481959),(1173,1914086473058533414),(1174,207266532540478),(1175,316949224343254281396377288766),(1176,316949223900419811094125010982),(1177,1026940026280878283),(1178,2454451367624186462040841685172271),(1179,1121530463808970968),(1180,38689795660254835611516976),(1181,8412670175645416308881),(1182,91277699689437103546294314),(1183,792320314938127972791786790944),(1184,235304079048766),(1185,4722789855323237048370),(1186,106389641527148872540037137),(1187,102266795728959),(1188,123159933796447),(1189,102266258858047),(1190,106664641511558),(1191,102266998014131),(1192,13577348635934796931113),(1193,1121523865061335251),(1194,36574175489444981777039408),(1195,117661570195551),(1196,134706416500947),(1197,39881505258598139833405193757630382126),(1198,123709018415257),(1199,115154907121677145612156960),(1200,132506252411087),(1201,117657006293078),(1202,851282596570955932),(1203,3514721),(1204,3481935),(1205,1121520015226888345),(1206,132504104665257),(1207,132506252411081),(1208,3449143),(1209,3121473),(1210,2596428236058563276136014044987421),(1211,3383643),(1212,2892123),(1213,119856029548634),(1214,567652471836961079992657672206893076668498),(1215,105562378387520),(1216,12483379334),(1217,12483534982),(1218,851282596235452572),(1219,869296995013394588),(1220,68917073748282960456048834),(1221,230906032537662),(1222,15906381997),(1223,1396217593471623206),(1224,105558351282222),(1225,8412728724089973891266),(1226,1121523865665339605),(1227,981902378725531702),(1228,125908712865887),(1229,1121530462130880691),(1230,7822338331541016494214),(1232,14765744323),(1233,3383607),(1234,299616551602750575809202159648),(1235,316932297389292600005908381728),(1236,1445689569004937254),(1237,3449175),(1238,3383639),(1239,3088727),(1240,100064820248630),(1241,15101239504),(1242,106115489980589),(1243,9150548936445525671993),(1244,9150593984536427307062),(1245,3416445),(1246,9187573042176412975271),(1247,9150593972441799458873),(1248,7896075762191498395694),(1249,11678228526),(1250,869298644347723830),(1251,14315123807345938333762),(1252,846815670822534393983073452078),(1253,12885999680),(1254,869297544769192109),(1255,16309330098),(1256,123159665131615),(1257,12550455386),(1258,864786790262235191),(1259,864793945007243327),(1260,1008911881861857343),(1261,115154907121676045832028192),(1263,136905572950073),(1265,2892111),(1266,2292182186367447838471540521107490),(1267,1544786355409346642),(1268,16644571265),(1269,9187528005075795230806),(1270,16644833409),(1271,136355549806721),(1272,8929260079443331440723),(1274,132504104698029),(1275,3468280653921256734749),(1276,8929206021953145167936),(1278,1053928081825734717),(1279,13208413754460270542886),(1280,95666773737518),(1281,8634085096041432768608),(1282,16309330130),(1284,869297544702107818),(1285,16711983288),(1286,3481969),(1287,9150548926544216793134),(1288,1008926173768187997),(1289,131957301846209),(1290,3383659),(1291,13614273653677386039352),(1292,299615645609533294567945273400),(1293,792320313167227027617648738321),(1294,3383667),(1295,115154906977544363202510880),(1296,316947712300319852247466311712),(1297,8486484158686758821927),(1298,15200693644016407478328),(1299,38690090862202111518015544),(1301,130307833036972),(1302,3121529),(1303,38690090862210908685041720),(1304,123709555384477),(1305,2028404384168011861222355525255174),(1306,2170465435547780508135207559380998),(1307,3416435),(1308,1053944579265749130),(1309,1116976274834137143),(1310,58337533813962576928014492),(1311,14020102023299734405180),(1312,13208332681418425950255),(1313,14020102020550485614621),(1314,1616826354845016102),(1315,1711498159119564860),(1316,111225898279992692725637137),(1317,113643749955255696299327544),(1318,2596428235151315392007591835336736),(1319,8412589094907325808808),(1320,15101198429),(1321,13873054995715153657912),(1322,1612416766616289350),(1323,2028466290842674116885172300431366),(1324,8412728727938734350530),(1326,7896071250343319298097),(1327,1080943079768596527),(1328,113643491664804369251631160),(1329,14020102018901151023164),(1330,120409409241152),(1331,100949475365906288218857546),(1332,9150449786876590481433),(1333,13577380161132121686064),(1334,3449191),(1335,68917073748282960657318082),(1336,8892357587952868188354),(1337,8412710712439907877058),(1338,15235244166),(1339,8412728726839155589314),(1340,9187505493132019597506),(1341,38689795678274732484427824),(1342,8412710709141372993730),(1343,9187568547375831777492),(1344,8412728729038447247554),(1345,11677319196),(1346,113643749955257344492765209),(1347,1914089222441615402),(1348,31435871654545605244936230),(1350,136903694680169),(1351,119861130248287),(1352,1794243),(1353,1013423729169449105),(1354,123708951257183),(1355,981902375773061215),(1356,12953518129),(1357,74055635756519731484065992),(1358,120408200699959),(1359,1013428677844287695),(1360,125908712800351),(1361,12953493680),(1362,1080970025589129360),(1363,1630365194696540234),(1364,62871522074278510919254150),(1365,62871522186868501603516550),(1366,1117012568180719711),(1367,190773858123838),(1368,66801195268999683409158331),(1369,316944992291134308760995618878),(1370,981897977726550111),(1371,981897978665754648),(1372,9150454358654328406168),(1373,8892357587952331268290),(1374,1121529363693240532),(1375,8080628779569395548294),(1376,15101264077),(1377,1117016417008984216),(1378,1053959974374162527),(1379,963883579619401744),(1380,113262180294673),(1381,1020120927764861232928501989456),(1382,1080981572138434655),(1383,117661570121823),(1384,120410886226015),(1385,1035947775424774239),(1386,981902378188660782),(1387,981902376712265752),(1388,1121523865061171383),(1389,1080983771698561119),(1390,123709488259280),(1391,3023201),(1392,133605831188693),(1393,1121529912375042229),(1394,1094498968359362743),(1395,123709823754385),(1396,38690090857699611402289208),(1397,38689205319407381657403424),(1398,8412728726289198416066),(1399,1121502422705299632),(1400,436899197137535038),(1401,133605831123122),(1402,11806208975238510936093),(1403,792320313167227027067960033305),(1404,8412728726838417309849),(1405,1121530462130938039),(1406,134702725243050),(1407,1558304301452582991),(1408,38689205310399632647012384),(1409,7932883644557233430574),(1410,111225898316026438285271081),(1411,1099011914909311159),(1412,111225898279994892151955529),(1413,3468402267056799146066),(1414,16617155289764583561958767352223170594),(1415,111225898279994892219064399),(1417,106115221495953),(1418,1035925232752582790),(1419,228707009282110),(1420,38689205319405180889071645),(1421,209465555796030),(1422,4722888959806357078078),(1423,38689574254288856049901630),(1424,106115422945437),(1425,38689795673765635298934844),(1426,128106058088617),(1427,9150368753422063837230),(1428,15101296721),(1429,15101296729),(1430,15975173135896869601309),(1431,3514711),(1432,1013427025824710702),(1433,1116988371609788462),(1434,127005270589486),(1435,38690090763106424826773529),(1436,118761685926023),(1438,316941969976585270537650421785),(1440,990912328639324365),(1441,14056963983500848717912),(1442,118211594469465),(1443,1121523865061089449),(1444,111225898279994891749154864),(1445,75264672265605452280864984),(1446,616567892894588977933727752392),(1447,1121520017039089872),(1448,74962440756647601322213550),(1449,8486331036855090659496),(1450,4868357713407782420839677339090990),(1451,100616992014382),(1452,15101263953),(1453,1715923141249425482),(1454,9187573055923462799573),(1455,15235211402),(1456,106114684657821),(1457,132506252443855),(1458,38689795678274732618809406),(1459,123708816728209),(1460,12765628835850359627855),(1461,9003105606939157643476),(1462,8966135553199758278773),(1463,75264561580636860640370904),(1464,38689906381259371096539184),(1465,38689094508322055384334368),(1466,2596448042192239105997169574150176),(1468,134156727500883),(1469,792320314347832162433349648409),(1470,4722888952109641220156),(1471,4868357713407782402824178512658478),(1472,8301953677456122576942),(1473,1080959575396278318),(1474,12953550905),(1475,9187347845151943131182),(1476,2596428236058526387165762186502204),(1477,931042135440921994812029796393),(1479,14020102020550821240924),(1481,16617195862012337906097615151594356742),(1482,1666466560019808338),(1483,936852638154465425),(1484,8929206035155875668169),(1485,8855306451275415355536),(1486,12953518141),(1487,316947712484917913868309069856),(1488,106115422879917),(1489,132504104689837),(1490,9187568552323634102473),(1491,136903694680181),(1492,9187568538578664751284),(1494,136904298954965),(1496,8929206035155875692742),(1498,132504104698001),(1499,58337496875434034651668526),(1500,12322848430735546228806),(1502,103372160682657725272490071),(1504,132504104665233),(1506,783679667718275118),(1507,114852675774871425656905820),(1508,1630361895557636173),(1509,1040450275608510665),(1510,13318999609771288756258),(1511,136355885252797),(1512,124524082079557739037982752),(1513,8929282601297611768013),(1514,8412728728487684751513),(1515,8892357587952868163778),(1517,8929215044004330766538),(1518,1121523865061171353),(1519,7464543298710724202755980058558510),(1520,16242270435),(1521,9187568545176003158217),(1522,1612416766616059942),(1523,38689906390261073732845630),(1524,599231896087867832412541731028),(1526,134706416484541),(1527,7018248577946632143736906229440558),(1528,57493776306761535722335113252229054555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577744,get4 s2577744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fea2dec5bd0bc1 0x17c42af85591706 0x9c3f689150e36 0x16c62d885dd0b4e) (w 0x1bb231cc3df05a1 0xaa42d842898512 0x9c59a42a98fe6 0x18f620683f08b63)) (q (w 0x1fd45aa853d05d5 0x245438d80270fd2 0x1ff43fd8b170dba 0xcf619e8bde85d7) (w 0x19161c480c9094d 0x129232bcadf0aed 0x1a1c170466b921e 0x16ac27182bd0036))) (q (q (w 0x1eac27d83850702 0x1fa43fa87fd12b6 0x262c53687f9004e 0x9c3f684a30ab2) (w 0x1fe448a86b30976 0x200458183e91002 0x56c295401b8ffe 0x47c073853f0aea)) (q (w 0x16b42e984e305f6 0x13ec1c283810b56 0x1fa43fa87fd0f56 0x1c2437384bb0f52) (w 0x1b744c58a6d122a 0x128c2ac87f9162e 0x9c3f6801b141e 0x1fec40089150d66)))) (q (q (q (w 0x1fcc12485b10ffe 0x67430e401b8552 0x8e4151411f8332 0xbec38185b682b7) (w 0xb8612382a28553 0x2cbc2f885a71779 0x4bc48a89410e36 0x129414487ef0ac6)) (q (w 0x9243fd853d123a 0x1fcc01387ed0fd6 0x29ca144c7fd0036 0x2cbc5de453f869e) (w 0x16ae3d589410b4e 0xaa22a4c5490b6d 0x166a343c1e707aa 0x17c2346c3bf0b72))) (q (q (w 0x188a343c5f70d0e 0x58431d46958b72 0x15cc2bb870109fe 0xf540f383810b6e) (w 0x1c6c58485f10d0e 0x14f448a8b7f0dce 0x16c43fc82490ff6 0x1fcc3d487e90fea)) (q (w 0xa243fe801b0b0a 0xa242e18b268037 0x1fb200dc01b0fe6 0x6e00d80270ab2) (w 0x12a2124c1b1176d 0x12a2144c57315be 0x11945e244ff8816 0x6e3f9801b0b63))))) (q (q (q (q (w 0x1bf231dc7090b99 0x10419c469f965e 0x174c2b882988d9f 0x259c48086710952) (w 0x15c64a0898b122a 0xe242438adf0af1 0x92612487608dab 0x174a376c3b107dd)) (q (w 0x1dc50046ef925a 0x1c0e2d487aa8dfb 0x2722387c5a91349 0xc8238ac4010856) (w 0x79c0ae85af05de 0x15cc27084e30aea 0x117c27c8b7f0be2 0x14ac38a84af157a))) (q (q (w 0x1b744dd8a0d062a 0x1a6c5aa8b2f14da 0x12ec4a0898b162e 0x1ea43f487f50ffe) (w 0x1fdc00d8b311326 0x14f42b187f90fd6 0x15643fe855f0ff6 0x264c14780270fda)) (q (w 0x1fac3fb801b1662 0xa3e3f880270fda 0x16a45e3844b16a9 0x1fc42ac87fd0976) (w 0x2c5c4dd898b0df2 0x158c3fc828f1002 0x9c3f6855f0ff6 0x10a45b687aa85df)))) (q (q (q (w 0x4bc2ac8b310802 0x1fb42af87eb0ac6 0x40c1478801004e 0x12dc00d82ef0ffe) (w 0x1fdc00d8b311326 0xa3e01387ed0fd6 0x29e4215847b17b5 0xbbc381880085df)) (q (w 0x2cc43fb87eb0802 0x2d54188828f0036 0x158c3fc87ff0976 0x1fb42ac855f0ff6) (w 0xcf41754315804e 0x2e0440082ed157a 0x12bc22f847b178e 0x2d544dd8a0d062a))) (q (q (w 0x1ffc25d8b170d36 0x1fdc00d8b311326 0x14f42b187f90fd6 0x15643fe855f0ff6) (w 0xa3c22480270fda 0x20042d587ee851f 0x4bc200843b0852 0x157c2ac87eb0ac6)) (q (w 0xa3c08180270fda 0x2cc44c984b70036 0x1fdc01387ed0036 0x1974342401b8fd6) (w 0xc441b74027838e 0xbae1fb836e851f 0xf94168431588ba 0xcf630287f28643)))))) (q (q (q (q (q (w 0xfde5c3826f0fc9 0xa9a225c4351329 0x17a409445ab826e 0xec431b84bb0bce) (w 0x10ac08187ef0ffe 0x180440084010876 0x1fe43fd84b7062e 0x180c3fe85570aaa)) (q (w 0x1fb400d833d0036 0x15f422541298fe2 0x18043fe88011576 0x6c3fb87eb0c06) (w 0x179e33382028897 0x6c19e844b0251 0xcf6302801a8253 0x6c30185590ff9))) (q (q (w 0x11ec5eb41298252 0x1ff44008a79086a 0x1fdc3f586030c02 0x4a400d833d0fe6) (w 0x112e1c58a78867b 0x6c30284b70fe5 0x11e425945e9867a 0x180c3f987fd1576)) (q (w 0x6c3fb87eb0c0a 0x6e2f4833d0252 0x2fb2094c2450bc5 0x1784151833d87ca) (w 0x1eec13687e48bd3 0xa8c09b816b0c6f 0xa8232ec5db054e 0xc2c29047038312)))) (q (q (q (w 0xf8c26245218cba 0x121a38ac5df0cbb 0x177a32bc3890cae 0x75c107473383ea) (w 0x1fae2398b9e8f57 0x241623980c9173d 0x1f92487c5fb16e1 0x24143c3891984e2)) (q (w 0x5ac3dd81b70e7a 0x1ccc2ef85a7054e 0x6c2fd82a304be 0x148629084010fe6) (w 0x1904015842f0fdd 0x1fc40ea8b01074e 0x157c1af87f90fda 0x17ec0a6855d04ba))) (q (q (w 0x2e1c13782410802 0x1fec2d882390fca 0x1cf406786570a7a 0x1d8415281890362) (w 0x1f945c3824704de 0x1ff400d85fb0a42 0x18da015c4010fe6 0x128a290c73d036e)) (q (w 0x15e437889670b62 0x1fb43fc837b09f6 0x10042fd855f0aba 0x18de00d82a70312) (w 0x13ec1bd8b350ff1 0x1c8c50685750aee 0x24643c384730bee 0x62431b87fb0a7a))))) (q (q (q (q (w 0x97c00d85fb054e 0x1b2426084e08c6f 0xa8a16bc61d05ae 0x18de40087f30c6e) (w 0x163c1d781fb038d 0x1b2432a84bd0b1a 0x7ee4f2861d0c36 0x2cd21d7c6370ff9)) (q (w 0x1ae4506857706f6 0x25543fc853d0bf6 0x31404b87608c6f 0x1c4c04bc967094a) (w 0x100400d85fb0ba6 0x92439e46558422 0x18dc25280c9018a 0x13ec3fc855d0ff6))) (q (q (w 0x270c3c384730caa 0x17ec15281890266 0x92610884010036 0x1bc62fd85a9144d) (w 0x1c9232ac4730ca9 0x1fec29e85f7012e 0x195427d87f90aba 0x97c48c878708e6)) (q (w 0x100400d85fb0492 0x17dc2b785d2812f 0x200404b83ae8493 0xae3f987fd0056) (w 0x25e2da85b313c9 0x99c283850503f5 0x17442e6891304d2 0x16a42fa8bc70be2)))) (q (q (q (w 0x26ec3598a1d0bf6 0x7ee35b89010d6a 0x8bc110852d0ec1 0x15d42e9838513ca) (w 0x1ea43f487f50af2 0x141c2e981230bf6 0x14142bc422f8bf6 0x25a1d7c5fb070a)) (q (w 0x16d42d983af045e 0x17dc2d385e11002 0x28344dd89010bea 0x1fd435c86b50d6e) (w 0x6242fd87a90fd2 0x6c151825f054e 0x128c1c48520845f 0xa9c0b585fb045e))) (q (q (w 0x1eea117c01b0546 0x5ac2f081f50cbe 0x8bc59982a3054e 0xac3f987fd0b62) (w 0x17742cb8538845f 0x1fc40ea84510622 0x15e427c825d06be 0x14f44bb8a0d0ff6)) (q (w 0x251432b86b30d72 0x1d8439e80cf0712 0x91c0b781b102ce 0x1f9411c8b870482) (w 0xebe0c4801b0bf6 0x1fe42ae86370ff5 0x1adc48085d309f6 0x2a0a290c01b0bf6))))))) (q (q (q (q (q (q (w 0x1eec11f8761018a 0x128c1c4873d0362 0xebc4008521094a 0x17ec15281890266) (w 0x9221d7c2110036 0x1adc29089bb1202 0x92600d85fb0d6a 0x1d841218b970f75)) (q (w 0x32406283710e7a 0x200412484a50946 0x7bc48c878707ee 0x17ec1d7825f053a) (w 0x1ff42d882110036 0x2a45f787f08493 0x129c359897706be 0x10341c480cf0fde))) (q (q (w 0x91c0d887610e7a 0x6c2fd87e5170e 0x2ccc1fb82a50b62 0x1fcc11787fd0492) (w 0x8c06f402b8056 0x186c3248146845f 0xd1c1eb81e2828f 0x2e405b812302c6)) (q (w 0x78e239869082c7 0x382124c22d103d 0x141c4f24347807e 0x98414a435f8a0a) (w 0x7942fa43af844e 0xb421ebc261052a 0x39a1fbc48108fe 0x26c2290c18b031e)))) (q (q (q (w 0x1e22296c815001e 0x14b22b7c48104ca 0xf6c2cd452d8016 0xec44f343db87c6) (w 0xf8453745978dda 0xbfc01280bc8b63 0x19264d68a248c6f 0x195625289790899)) (q (w 0x14b2348c1cf04b9 0xe5425a452d902a 0x1c8e11f82a28ddb 0xa8a392c1b116c1) (w 0x4d401047f984ee 0x2dd2010c06300ca 0x13923fdc19509f6 0x244a48cc5d31242))) (q (q (w 0x16ec2ce491d9202 0x17142f84921839e 0x251602b880a925b 0x2a40aa495b8ac6) (w 0x14b40f4897984ba 0x155415282a30372 0x294c2ce49959746 0x1bc4355881d1202)) (q (w 0x203c18b846d08a2 0x20642ac880b015a 0x15544048557025e 0x844138878904be) (w 0x9b429681b9054e 0x265412b8ba3132a 0x19863308aa6932b 0x158c40583170d4e))))) (q (q (q (q (w 0x24042e984fb102e 0x298c38d8721142a 0x25a353c5fd0a7a 0x26ec2fb854505ae) (w 0x174c384870b11ee 0x157c40b880b09f6 0x46c35388190aba 0x27144ca824f1036)) (q (w 0x5d414088051006 0x17f440987ad100e 0x207c2d4881d0b6a 0x1a9c40d42d783de) (w 0x1f8c2b0855b1032 0x207c2d4881d05ae 0x9bc136852c85af 0x26563d788028d4f))) (q (q (w 0x270e3b1899f80ee 0x158c40549c9881a 0x1acc4bb8451062e 0x272630789c90946) (w 0x27264e4855d1031 0x277611f82430a59 0x276e1c489db14c5 0x188a4f0cb4b0bb9)) (q (w 0x16324f3ca7f1536 0x86c4d346cd8d9a 0x269e0e085fd0bf2 0x1f224d4c9a90531) (w 0x2a44a489f38106 0x1f224fdc82d015a 0x7b40e94a078156 0x169250ec5a50b36)))) (q (q (q (w 0x7b42d24a258786 0x28ca514c3c30b36 0x74c2d24a5382ba 0x26a2514c3c31452) (w 0x20c4bd49a98436 0x20c4e9882a94b7 0x12344fd49499292 0x33448449499292)) (q (w 0x29be1ad855293f7 0x27464a480ad13a1 0x2602539c0a10f29 0x20c53fc0ab015a) (w 0x12aa4a4c94913a2 0x1d02255ca6b15be 0xdc41b749d1832e 0x2a2e50588d29507))) (q (q (w 0x24d22c8ca370b21 0x189c0be4935832e 0x2c0e2b188c29537 0x109257bc19515ed) (w 0x15c3a64b118366 0x2cce2d485ce964f 0x15da59ac08112c5 0x240444b3b86e2)) (q (w 0x83c040894c967f 0x2d5651685f29697 0x28f25b0c101116d 0x45c07880ef0256) (w 0x26a251ec20f0102 0x3345b6c5fd0bf2 0x12dc23f899296e3 0x1dc4bd4b758966)))))) (q (q (q (q (q (w 0x1e5c04f8a8e96ef 0x2ddc56b8b6d0186 0x156456d4b6d8926 0x2db62188b6d032a) (w 0x25245b6808f1085 0x158c2184b6d8926 0x2db65b6810115a6 0x203c5a5802312f5)) (q (w 0x2db6249885f16da 0x22c254bc081152d 0x158c5694b7f8b52 0x2ddc56b8b710202) (w 0x265c24984310326 0xdba5b8c325152e 0x29e41a7835d0042 0x12dc25a824d1707))) (q (q (w 0x2dc43a5839516ee 0x217c21889991292 0x23c54b8b6d0926 0x112c25a424d9292) (w 0x2a3a54bc9490966 0x124c126800913a6 0x860108a92849b 0x2a3a5b6c2ff0179)) (q (w 0x159c56a4a8f8152 0x2982126c431049a 0x8b420882991206 0x28ca481c5fd0bf2) (w 0x1d52021c043008a 0x28ce446804580ae 0x20125b8c37f0af1 0xa22486c90d13aa)))) (q (q (q (w 0x2042144c60f06f6 0xfe45b549d596c2 0x2b42cd83db16c3 0x2e1e2ce80f103a6) (w 0x14725c6c2650f31 0x2daa5c3c30b170e 0x2b44a74b91815a 0x2d842ce8b870bbe)) (q (w 0x12925b0c3db0b36 0x15745b04b8788e6 0x180c2b94b618aaa 0x2a4041894c973f) (w 0x166c15b85e1129e 0x2c3a5d5cb610b3a 0x2eac5c84b0f8c1e 0x15542ae8623058e))) (q (q (w 0x17842ee894f09aa 0x11425b0c59d16c2 0x17f42fd84670e3a 0x3c005867e8e3b) (w 0x6840054b91919e 0x6845274bab834e 0x5a40ab4baf834e 0x3c00589809767)) (q (w 0xa0c3f24bb79062 0x4625dec9c51777 0x1dc08cc1870aca 0x53c08c4bbf82d2) (w 0x3ec07081189787 0x2c025e1c0771786 0x159c19b4bc58816 0x2c061d88b0097b3))))) (q (q (q (q (w 0x8fc11b8ba11785 0xa0c3dd4ba18486 0xa945e1c6a704de 0x90c11f82371742) (w 0x2e845de82a49743 0x2edc5df82a4977b 0x8fc11b8ba1177a 0x253412e4ba18486)) (q (w 0x2a45dfc0e1177b 0x8fc0d080fb00ee 0x2e843d9829d0486 0x1bf605486fc97bf) (w 0x1bf414180770f5d 0x8dc5d087b317be 0x115c1ee83c88dfb 0x11b414d8a628793))) (q (q (w 0x298a14dc265018e 0x17f42fd831716b6 0x2c007897e8f67 0x2bcc2df4b5b9092) (w 0x1dc4e54ba18b3a 0xdf438e46fd8dfa 0x19ac2e8471d862e 0x212c16d88408cd7)) (q (w 0x2fae0f7825c97bf 0x2f162fd83b11789 0x61a5f7c3dd0789 0x7a45f54bf384b2) (w 0x4cc096818697d7 0x1bf413f899e825b 0xdf41c4888c8dfb 0x2fd605487c8933f)))) (q (q (q (w 0x1e437e4bf7905a 0x1e1c062876097f3 0x1d94062878a97f7 0x2ffe361859c97fb) (w 0x1dc2600c45f095d 0x2082601c8b3083a 0xe24488494b9296 0x301e2ac8ac8980b)) (q (w 0x2eda602c0cf1809 0x251c4104c0984f2 0x303604189809817 0x2edc0d081870296) (w 0x2146058241048a 0x20b4233878a981f 0x6840a581189823 0x303c0118bb71302))) (q (q (w 0x2146058241048a 0x303e5dd88028297 0x12220a5c0850296 0x1b2425f4c13858e) (w 0xc5c1b44c158c3a 0x12d41ac80be982f 0x7c412740bf8902 0xfc1e4812d17fe)) (q (w 0xffc041894f1302 0x2b0425b83a505fa 0x20940a58bf90966 0x2eec2b3855b00b6) (w 0x55a4a7c0851006 0x93c0abc12d007e 0x15e40c482a503de 0x10042e98711141a)))))))) (q (q (q (q (q (q (q (w 0x302c10885fb129e 0x13ec2b08bf904a2 0x52c41d85651066 0x20dc2b3882706fe) (w 0x2144018bbb0ab6 0x253c602882c929f 0x15942ad8833106e 0x2fe43b282110bfa)) (q (w 0x200c5dd814b1076 0x4b408c414b810a 0x20c4c0803f129f 0x2eec0a58741035a) (w 0x52e0428c0b1006 0x206260cc2590549 0x22d260dc84d04fe 0x2a38ec79d0e3a))) (q (q (w 0x275a60ec241048a 0x60460c49d78106 0x307e0a5808513ae 0x6845de8beb01f5) (w 0x2140548119053a 0x52c60f812d0106 0x2ef404289d6977b 0x15c39f4bbd8296)) (q (w 0x203a610c283183f 0x26c2611c7f10506 0x2042612ca010506 0x1e5a613c7f30506) (w 0x2202614c46508e6 0x223a615c74b00ae 0x16a446f4c2d8b52 0x30c62d48756985f)))) (q (q (q (w 0x19ae2fe85fb0cd5 0x3092619c0570e6d 0x2ef40548083010a 0x155c360414b8296) (w 0x2b042444bbd8aaa 0xb5a61bc4b3186b 0x207c2368a270b4e 0x97c10885fb0f12)) (q (w 0x289e2fe8b0a85af 0x168c3ff82831039 0x1ff22d1c3a70762 0x1fba3fec81b0506) (w 0x1ffa585c80d0506 0x2c2c1d383b10b3e 0x11b45134c399846 0x1e1c40084111872))) (q (q (w 0x30e66118b0b0ec2 0x11b451385370b45 0x1d8c3c4881f0822 0x2c2c0aa8c390506) (w 0x2b4611809f167e 0x7a40f8824104ba 0x52c5fc890d01ea 0x11b42008a2683e3)) (q (w 0x112404f8787186e 0x309c2d1c5fb1662 0x1e1c2368a27081a 0x10ec61b4c39813e) (w 0x2e8c0158b310206 0xa94099824f0f76 0x24345fc85fd0bf6 0x59c3dd4c3b8892))))) (q (q (q (q (w 0x75412e82a50266 0x7c4486809f1876 0x30ec0568c229877 0x157c320880a9877) (w 0x12ac4e48819102e 0x17f42fd840d0712 0x166c2dc89928c83 0x157c38386c106de)) (q (w 0x205440480571016 0xa0c4ad47078506 0x289c1d3870692b7 0x30dc16386948e0f) (w 0x309c4ad87070802 0x20540ea846d0c82 0x1ff448682a50312 0x3043d780251846))) (q (q (w 0x974141809f0f12 0x59c0d880ad0e7e 0x4cc127852d1746 0x30ec1418763054a) (w 0x2cfc585890d03e2 0x205a0f8c14b17f2 0xd6402746418976 0xb5a34ac06100ce)) (q (w 0x9bc60e881f0822 0x27c056880f03e2 0x52c585890d0f5e 0xb5e40a8bf90ec6) (w 0x295c3f685590055 0x2441f9845105e6 0x1acc31689ad12ee 0x12941d983a90d7e)))) (q (q (q (w 0x12642068bfb144e 0x84448685fd0bf6 0x2fe43b087a90fea 0x308c04f814b1616) (w 0x2a45008015153a 0x7c2048c2d70506 0x40c162870d1562 0x17ec598890d153a)) (q (w 0x168a0f8c2d70506 0x2c2c0f887ff0762 0x2a7461182830296 0x11b40488c2705ae) (w 0x2a7404f8c230f0e 0x2f0a048c2d70506 0x2e20f8c90d04da 0x150c023834b0c66))) (q (q (w 0xecc1d4830314ae 0x30e423680510182 0x1ea43c3873d0ec2 0x1ff400a8c210fea) (w 0x308c0418b0b00ee 0x7c415381b9036e 0x27c056825f121a 0x11e0548c250122)) (q (w 0x14639e82830e7d 0x6e43fe837f008d 0x24415381b700a2 0x1fb2023c90d03e2) (w 0x1ffa16bc80b0506 0x1d8461c81030762 0xbb402b82f38056 0x2c2c03b85fd008e)))))) (q (q (q (q (q (w 0x2b40dc8c230106 0x6dc02880a9184a 0x24340f88091054e 0x24342fe82f2808f) (w 0x1c32028c0ad1846 0x14459882c50912 0x24342fe85fb0056 0x4ba028c0ad013e)) (q (w 0x20742af85a50ac6 0x3451383a70762 0x11b402382d704ae 0x2c2c02882830f12) (w 0x2a461280770106 0xa9c04f81f10372 0x2b4611890d0122 0x12cc1f285e4808f))) (q (q (w 0x1044613881f186e 0xa0c0238401081a 0x1dc0418b0b00a2 0x2a461280ad026e) (w 0x24415381b9013e 0xa0c3b1890d03e2 0x20c03b8b0b00a2 0x309404882a70372)) (q (w 0xa8c0f8890d0152 0xa92023c90d0122 0x9b4151405197e6 0xc6418983028123) (w 0xa8c0c08bea825f 0x8c0288bab04da 0x1dc3b3877703e3 0x1d8a16bc27f008e)))) (q (q (q (w 0x1ebc16bc2d700ee 0xc4e0d380fa85e7 0x159c35887b30f7d 0x1a0412f846d0ac2) (w 0xa9c4e982a3035e 0xc6602380a912fe 0xd2e37e80a90d1e 0xd2c2d1c0a90ebd)) (q (w 0x27c16b82f304fe 0x212c13f881685af 0x1e2413f878c85e7 0x18b620084b68697) (w 0x23b41f9837113b2 0x1aac4b489ab06d2 0xb6c18b84510d5a 0x159c40d82f31016))) (q (q (w 0x306c2fe855b0aca 0x2034056880f0ac2 0x203c236804713ae 0xdc432946bf815a) (w 0x211425984b50802 0xb6c2fe845f08ce 0xdc431688448ca7 0x26ac1b488ed07e6)) (q (w 0x114435686ab12d2 0xbcc18b82db0ca6 0x156c2b28991109e 0x2b442181750bfa) (w 0x1afc13f89d71082 0x158460d42f3808e 0x27c023834b05e6 0xd2e5f582a285e7))))) (q (q (q (q (w 0x61c5d5865384da 0x6060c080508d7f 0x7c237ec5a716f1 0x11c2b086b1118e) (w 0x9720f8c2f30152 0x1c7425a81d51562 0x221c1d28b6b0182 0xb3c3ce874f1152)) (q (w 0x3e416484d9059a 0x1440c081ad0d7e 0x1b0c2b380830046 0xb5c023800d0ab6) (w 0x7c417980ad013e 0xc640a58088808f 0xbcc14382d70116 0x2a404f80470d1e))) (q (q (w 0x203c13f8842808f 0x1cfc13f874280a3 0x7c61628c128303 0x1c3216bcc291421) (w 0x91415342f383e2 0x1afe22f8b2a8633 0x195a383c45717dd 0x61a38ec41d019e)) (q (w 0xb42084c1a90212 0x4c20d4c399073e 0x1e1e2ef85e10616 0x13141f182c70d11) (w 0xd0c58644c58f0e 0x15cc0b0812303c2 0x180c2ba85f30be2 0x1ea61bd84a68d13)))) (q (q (q (w 0x6543d9c4fb0ae9 0x160c2ab851e8fdb 0x1fd626f8bea8a3f 0x177a3fecabb095d) (w 0xe8416848ed848a 0x1b3636684e08743 0x256e301853d16c9 0x10924c8c51305a1)) (q (w 0x181c42249c98472 0x8e410749d78c0a 0x15642b1851c93b3 0x184c10d8b729423) (w 0x24ac34d4a2781a2 0x283c3f9492b8976 0x20ec20887648fe7 0x207c2088762941f))) (q (q (w 0x2a7622b83fe94af 0x2ac63af84110fc1 0x2a2a586c0df1695 0x1dca598c8b50816) (w 0x22fa5b2c40b0822 0x2de65b28781081a 0x1dba5e1c0851145 0x2145f7c895083a)) (q (w 0xa9a5e1cb791786 0x2fee0d38bf3846a 0x2b0425983070641 0xb2c1d24321896e) (w 0x2fbc4514c13858e 0x103443f4b7996f2 0x7b41074c1b8eda 0x309637385729843))))))) (q (q (q (q (q (q (w 0x309e1ff830105d1 0x30e645c840d0ef5 0x30ee3bf840d1179 0x25ba61ec3090065) (w 0x1ac261fc2c515f2 0x9044638c1d001e 0xc042f14c41848a 0x9fc420430187fe)) (q (w 0xc340314c43901a 0x6e40d9852c861b 0x206c1bd880a988b 0x6c40db852c988f) (w 0x12d421189929893 0x313653b84b69897 0x313e55d81a9037d 0x2034628c4290b61))) (q (q (w 0x20241b184970f9e 0x26c2629c949102a 0xae43614c5580ee 0x9361f4824c8d87) (w 0x8ba047c08f1291 0xfe43ed422f856e 0x2a5654a894898af 0x4c22a8c4d70aa1)) (q (w 0x21459a413189aa 0x277611b89dc966b 0x14fa5b2cb6517dd 0x1e462a453f856a) (w 0x6d61cd81b497df 0x28fa535c60314d5 0x180c5314a3f8c02 0x1f5e24987d698ab)))) (q (q (q (w 0x2e623e9c4950fa5 0xb245d24b99860a 0xae4a4802a974b 0xa221d7c601075d) (w 0x183c3d442898922 0x1fb630487ec8f53 0xc025bdc61316f5 0x268419b4301885e)) (q (w 0x1a0e502868298b3 0x152a154c4d10551 0x125430b454b8c1e 0x2bde13f8af68c2f) (w 0x1e1a190c4d50641 0x15845ec47879416 0x24be304892e97b3 0x2aaa39ac0f90e69))) (q (q (w 0x18045744aab8012 0x1cb6301872c95d3 0x25d235dc60f0d75 0x18245c549758c06) (w 0x28863038a209717 0x195a4f2c4cf13c9 0x13341af46578c1e 0xf5e30383d686bf)) (q (w 0x25a482c6051209 0x9fc4d44097899e 0x276e30789da9353 0x12aa281c4cd0a05) (w 0x184414d44ab8c06 0x1c76305871c8537 0xd02513c27f144d 0x10d417743419342))))) (q (q (q (q (w 0x1fee14087fa85df 0x1b4a59ec6131679 0x182456546d3892e 0x293e07d8a4e9597) (w 0x242a584c60f1611 0x123c31e490b8c06 0x1ea624887a88c7b 0x2bda5e3c609178d)) (q (w 0x124435d4af78c22 0x2ace24a8ab28d77 0xa6a249c4930b2d 0x18443fd429b833e) (w 0x10422c83388b2f 0x2bcc2e0859c8ff7 0x316e1328a208b83 0x4625d9cbb3030d))) (q (q (w 0xa8a62ec1870046 0x205a62fc2410e66 0x12ec2714c618aca 0x319600480b098c7) (w 0x319e39c837d0f25 0x1392634ca7915f5 0x8c43dd4c6b85b6 0x17ec3f54c6d846a)) (q (w 0x8e415347eb8bfa 0x31c6088878698df 0x31ce00780fb01bd 0x1e3263ac08112fd) (w 0x19241f94c77818a 0x17f42fd82db09f6 0x31e622f8b288c93 0x315263dc53f0969)))) (q (q (q (w 0x8445ce4c7d88da 0x2f365e6850c98ff 0x1672640cc6d0545 0x4ac3d54c8389ea) (w 0x321e28885de990b 0x37a644c09d1695 0x220a087cb4b021e 0x239a645c74d06fe)) (q (w 0x2382646c8d909f6 0x19ea647c8d509f6 0x69c0d08bab001e 0x230c42582311923) (w 0x2c00787e09927 0x8c411c8c9591a6 0x195a64bc1330342 0xc5c22946578a7a))) (q (q (w 0x326e2d488a09933 0xa8a64ec3170a5d 0xc3c01a4c9f8462 0x27260d989c8861f) (w 0x137e07a84df1411 0x1b02650c1d11741 0x1632651c5c1021a 0x11cc3354ca58762)) (q (w 0x120453b466b883a 0x32a663c8578994f 0x122a655c26901cd 0x233a656c5250256) (w 0x2e42657c8d30b52 0x2c00787e10b52 0x81c12e4cb1995e 0x3c0724207830e)))))) (q (q (q (q (q (w 0x293a659c4d30016 0x6842124cb58396 0x32de2d488e2884b 0x32e63d2846d1161) (w 0x9b4504817f0541 0x28260ae814482ff 0x279a52bca571019 0x13ec2e74cbb87ca)) (q (w 0x1b40378042997b 0x166a021c0b9016e 0xf0c59c406d8786 0x17f42fd864480df) (w 0x2e637b8a6a816f 0x2834535464598aa 0x2f865f085388def 0x32fe0d881b71969))) (q (q (w 0x972660c1fb0949 0x59c1524cc383a2 0x331e011848a998b 0xe242538adf14d5) (w 0x332e1bf8a6a9993 0x178a666c4110fad 0x28fa667c307060a 0xec42fe846d0e62)) (q (w 0x33461bf86448e63 0x3332369c3b10da5 0x2c6c51f4cd3935a 0x1bf42fa4b1b8c02) (w 0x1abc38d86fd889e 0x2b6266ac941122a 0x336628c8cd78e2a 0x336e2ef865d0bc5)))) (q (q (q (w 0x1d266ec2450a2a 0x337e15384b3026a 0x24c611184111261 0x177c47682411965) (w 0x9940ca8a7a91db 0x29ee3b384fb0a7a 0x157c047877d0ef6 0x1d6c3bc87610ab2)) (q (w 0x29dc24085630ace 0x1dac3bb8ab715ae 0x1d82670c60108be 0x159c047877d14f6) (w 0x117c3bc86010ab2 0x125c3b6855f0ef6 0x12dc4a44a7b8ede 0x29e453d878099c7))) (q (q (w 0x11f43ad856319c6 0x252423d876b0eee 0x29ec53b82e294f7 0x1ddc23c847b05a2) (w 0x12da171c9490ed6 0x2b5c4a48a7b8856 0x338425b4ce585c6 0xb8c67289490f02)) (q (w 0xf7454f8ad685c7 0xb8c4c9898911e6 0xb8e4a4876b0eee 0x1dbc04180ab0ebd) (w 0xb8c3b68497156e 0x3386041875e85c7 0x1d7a672c0810ebd 0x1ddc0058777001e))))) (q (q (q (q (w 0x3c00586b099cf 0x2c0704ce9918e 0x8d465985c099d7 0x2c3df4ced8472) (w 0x202a677c887001e 0x1efa678c8890202 0x1b5c2874cf380ae 0x2b2656487408daf)) (q (w 0x1d0267ac2831005 0x6e418c4cf780ae 0x3453e8b3899f3 0x1d5c02b888e94fb) (w 0x2a260808a8899f7 0x1dfc305841d15d5 0x25ea67ec949117a 0x33fe34787c908ce))) (q (q (w 0x3406007800b0f91 0x340e34780c90025 0x1cda682c00f0016 0x4a683c0c9018a) (w 0x22d46804d09801e 0x342e02b874e9a03 0x230c007800b0cf5 0x2a6e54d85fe9a1b)) (q (w 0x343e40f810111b5 0x23a617e830511d1 0x294e0be803714a5 0x16fa688cb271105) (w 0x65414b43e387c6 0x178419085e29a27 0x13542ee4321887e 0x23ac4274d1589b2)))) (q (q (q (w 0x8745b948eb94be 0x2dce0d682a494bf 0xae415b82c30d05 0x346602388269a2f) (w 0xa9268dc1d10b3d 0xdfc3944d1d8362 0x11bc17d4d1f8c06 0x1f7e13087de9a43)) (q (w 0x348e03b809d12c5 0x12c238bc3810e2d 0x1c12258c45f0802 0x11bc3424d25823e) (w 0x34942db4d2788e2 0x11c46904d2583ca 0x16a42da8c149a43 0x34a62828684982b))) (q (q (w 0x128a695c9b70529 0x85c30e492d925a 0x171c2f94d2d8442 0x40427145c78aea) (w 0x1b7c2954d2f89f6 0x34ce23284a69a63 0x1e5269acd2d0d09 0x97c1388c5508e6)) (q (w 0x34e604f87949a6f 0x196269dc43f0bc1 0x12da0d2c1ab034a 0x11fc0d441ab872a) (w 0x34fe25b8d3d8966 0x2dc26a0cb6715f2 0x2bcc1e24d43833e 0x348c3ca4d458b4a))))))))) (q (q (q (q (q (q (q (q (w 0x29aa6a4c76f1a8f 0x1aa437e4d4b9652 0x90c32c46fd9376 0xb2c23d831e9a9b) (w 0xe24239872e863f 0x17826a7c949112a 0x34ca6a8c5bb0482 0x353a699c6030712)) (q (w 0x9043fc4d4f8c06 0x35560d484b69aa7 0x113a6abc38b15f1 0x2eb45eb4d5988ce) (w 0x357625a89489ab7 0x12cc25a84370351 0x358659f80b09abf 0xa8a6b1c6091979))) (q (q (w 0xe243974d658482 0x35a66b286589acf 0x80a6b5cd230edd 0xbc42874d6d8202) (w 0x1d22178c4e309ce 0x10642514d6f837a 0x35ce0ef85f49ae3 0x12da6bac191012d)) (q (w 0x12044c98d7794f2 0x15c43f4d7988fe 0x35f66bc8a969af7 0x29e26bfc19714d5) (w 0x360625a84b70902 0x39c25e85ad0b1d 0xbdc2864d838d8e 0x36161d184b48a1b)))) (q (q (q (w 0x1d226c3c5571135 0x17642594d8980ae 0x11cc53988929b17 0x1a942104a7388ca) (w 0xe6c1d042bd857a 0xe8662b85a08737 0x1312210c1cd16a5 0x24e2352c78703da)) (q (w 0x1b64178493989f6 0x7bc10742f18c3a 0x41c3d54d8d83d6 0x360453c8d3c9b1f) (w 0x29e42594d9196ce 0x36026c9c4b50732 0x19da6cac47f1576 0xe7c4ae46f78dee))) (q (q (w 0x14440d78b529b2f 0x16a43d24d998472 0x367638c88429b37 0x22ca6cfc21d0f11) (w 0xdf44484da188ca 0x368e25284a70816 0x369615582af07e9 0x1e4a6d3c4650be9)) (q (w 0xb6c5204da984ca 0xb4419d83029b57 0x129420587588607 0x319c27f4da39b46) (w 0x13fe6d184730f4e 0x267c3a3837b0ea9 0x11cc0fd80b6933f 0x24543388a1a9b47))))) (q (q (q (q (w 0x36be30188ba9b5b 0x12a4232837d1101 0x86c39b4db1894a 0x11945be4db38e7e) (w 0x28ec124876296fb 0x28ec53487668493 0x1d9c14087609477 0x245e48b874294d3)) (q (w 0x33aa6dac19511f9 0x233a675c0fb001e 0xb6c4954db7940a 0xdec48f4db98202) (w 0x1d6410e873e9b77 0x2d260ca8b489b7b 0x2c00780df041d 0x2804140897e9b7f))) (q (q (w 0x2d2456f87a89403 0x3706232874a9693 0x21ba6e1c2650f45 0x3716157885d1566) (w 0x371e39c80570f25 0x372626884cd0b99 0x17c42fa83450a8d 0x372e0728d448a8f)) (q (w 0x258a65accb516a5 0x24fc6e14dcd8146 0x1f7c6934dcf852a 0x34260058d089ba3) (w 0x36fa6e9c2650f4d 0x65452f4dbf949e 0xd7c2bc4dd58c1a 0x7960f285f29baf)))) (q (q (q (w 0x35c26dac6111b69 0x1bd42274d7186ee 0x40463546f588a2 0x376616d84e698d7) (w 0x223252aca550bc5 0x19626edc88b0a7a 0x7d42f0427384e6 0x367e6cf87a69bbb)) (q (w 0x377e405821d1121 0x3786296821d1929 0x378e007800b0d1d 0x3796007800b0d01) (w 0x229c3e2885d124d 0x379e23288ac924f 0x19f26f4c5bb0bbd 0x14f4396467d8756))) (q (q (w 0x37ae233878c8e5b 0x318a6f6c16719d5 0x293c6a24c638202 0x20dc65e883a9bdf) (w 0x13ec6354df19066 0x37d60fa859c9be7 0x6fa6dfc0fb1b7d 0x20da6fbc0f101ea)) (q (w 0x11c60749d193a2 0x37ee1378d1c9bf3 0x25ea6feccb31bdd 0x37926ffc00f0016) (w 0x10744484de59196 0x22a46ff4e018eda 0x380e20e883a9bff 0xdf43ac841d0e6d)))))) (q (q (q (q (q (w 0x381625284a71c02 0x1ce2684c74f1a11 0x341e683875b019e 0x381e67380c51bc5) (w 0x1e9a701ce030ec9 0x11cc3d14e0988e6 0x38362328e049c17 0x383e0d881bd1bc9)) (q (w 0x335a708c1b70631 0x3c409581370916 0xdec47f4e13846a 0x126425284a71c02) (w 0x25b611a896c9c03 0x1d6447289db11c1 0x239425588e093b7 0x385620687788957))) (q (q (w 0x385e3b680c50f25 0x33c70cc4650ee1 0x2ba45c84e1b9b82 0x1df406287a29c3b) (w 0x1e7270bce170d76 0x381e7038ce7018a 0x22c270fcd8d0f55 0x1e5c3e288af03f6)) (q (w 0x17d20fdc85d1166 0x293a710c8a31936 0x6c414f4e239516 0x22bc0cb86569c4b) (w 0x195e2328dc11bce 0x155c2928bbd1941 0x83c27a85a48a4b 0x37046018db09c4f)))) (q (q (q (w 0x33b2601ce051c1a 0x12926d8c231149e 0x9dc63946578cae 0x14ca639c6cb0546) (w 0x33b2299c0f11946 0x387464a4ca38462 0x370657488e299db 0xe041c284150d09)) (q (w 0x282c4e48cb49c0b 0x37044724cb58472 0xb1c1858ba89b83 0x2d4c0e58cd70a3a) (w 0x30c448941cb8472 0x248e3ac89230eaa 0x2ea611a80f119b1 0x1d0266cc4fb0ddd))) (q (q (w 0x20ec4198837180a 0x3836608882a980b 0x1aec48a85eb1849 0x30961bd84fb125e) (w 0x27625d4cba91969 0x5bc0df4e1d81be 0x1e9c58d87a482df 0x38ae0fa815a9c53)) (q (w 0x321e2888c8719ae 0x2bba6ebcdd70aed 0x1d62716cdf703ea 0x359e4728e091ace) (w 0x38be50584c50f55 0xa9a524c4fb1491 0x9ea642cb9b190a 0xa9c36581b70842))))) (q (q (q (q (w 0x75c5a944218546 0x30be29e8c2e83af 0x378a36ac1970da9 0x3c1174e31836e) (w 0x2a2c4e684df1c4e 0x122c08681d10aba 0x8be29e8b1c821b 0x122c26f84f50b81)) (q (w 0x2f1a27ac55d03a2 0x19fc34786b108e6 0x6c403249cd8d02 0x378e3ce8de29c4f) (w 0x247c49183891c15 0x38ce48a870915d6 0x1d2444f8d4f0f29 0x170c24c8e330816))) (q (q (w 0x38961378e249c6b 0x38c271bc03d00c1 0xa8c153826d04de 0x2c865908e318f3a) (w 0x38e63a880571111 0x319a603cc070e81 0x345c6444c6788e6 0x1c7629e871c9c77)) (q (w 0x38f63be840d113d 0x38fe39c83890f45 0x2272720cc55115d 0x11cc6644c399872) (w 0x20d43c58837032e 0xafc6444cc98e82 0x177c56c85b90886 0x12640958e3b010a)))) (q (q (q (w 0x301c5cd82a7026e 0x10344144ad982ea 0x157c5644c898eca 0x247c58c8e3e9c77) (w 0x1d6c20687949c87 0x20ec0cb871c9c8b 0x1d943a08835106e 0x341c71d8cc88e3b)) (q (w 0x321256ccc0715b2 0x2b6460381750ff2 0x37dc0f582a0990b 0x1cda664ce2f147a) (w 0x23fc506841d1492 0x38cc34d8d6711f6 0x38b42ef4a499992 0x380c6d14cc999ae))) (q (q (w 0x208c41787b11076 0x28342bc84f91992 0xe240cb80b70d72 0x1e2c41c883708e6) (w 0x1e8a05bc1750e82 0x1b5658c87390daa 0x178471684ef0f55 0x332427c86d50802)) (q (w 0x321405b8d0702ea 0x390a36acad9180e 0x126436a8bc31a0e 0x301c56c8c85016e) (w 0x321468380b71492 0x12640ba8c0715b2 0x1b560408b0c816f 0xa9c3fc81b701f5))))))) (q (q (q (q (q (q (w 0x1b56365809d0daa 0x36340fa8c831479 0xa9c0d8827b039a 0x2dc36a81750546) (w 0x2c340898b4a9493 0x2f0e040898295b3 0x177a642c5a9125d 0x36340fa8a3d09de)) (q (w 0xa9c0d8827b03d6 0x31471444ef82b6 0xb5c5bc876515d6 0x1cc44154a3d8932) (w 0x20e441d88290f16 0x2144c080ab147a 0x13bc04082a304be 0x5d405b8a491786))) (q (q (w 0x13be70b8aea816f 0x1d9205bc079016d 0x157438e4a3d980a 0x155c05b8239046e) (w 0x1c746038a3c8e3b 0x2dc11c82370422 0x28f63928bb68e3b 0x8e468b80eb1b61)) (q (w 0x20405586bd046a 0x19418480349493 0x6c45db4c0580c2 0x359e4c0803d180a) (w 0x8dc118871d0102 0x19aa05bc0b7046a 0x20e441d878b0b52 0x9e44fa471d8eca)))) (q (q (q (w 0x1c765fe871c9b63 0x160a5fec1711809 0x110c1628ccf1456 0x27646568519137a) (w 0x1e411c8cb51392 0x2ef42e08af3010a 0x7442ab855509be 0x1d6402b88908887)) (q (w 0x1fee1a787fa89bf 0x23aa09ec13d061d 0x1ec670430f82ea 0x26f603c8ce491d7) (w 0x2cd24e4c1b71c1d 0x230c6484cb58022 0x305e24a8c169923 0x3562672c6111a85))) (q (q (w 0xafc61f4d43891a 0x33760788cdc987f 0x24fa66fc24319bd 0x180c38b493f8c22) (w 0x290e3028a428e2f 0x1eca6acc5191b31 0x123469947b38c12 0x286e1408a1a9a67)) (q (w 0x2f8a6b8c60b1ae1 0x13345e64be38592 0x51606c8144979b 0x19aa504c0d91411) (w 0x37460a466b818a 0x36661418dd4982b 0x297a544c2831511 0x18145be4a5f84fe))))) (q (q (q (q (w 0x78e30281e296fb 0x335a6dcc4971b71 0x3bc0ab4cd78472 0x131650584c482af) (w 0x2baa352ca0b0d49 0x123c27f4dd58c0a 0x13fe305892c891f 0x375a0fdc8a703f5)) (q (w 0x304021492d8c02 0x375e261859a8087 0x24fa61fc2c9187d 0x12446b8493f8502) (w 0x35c63028da68923 0x2f8a5b4c49516d1 0x134460a4305860a 0x5fe118817e97c7))) (q (q (w 0x1ca2306c60d14bd 0x12345be47298c06 0x297e3088b48891b 0x36e20f1c0cb03c5) (w 0x125437a4b498506 0x8e46438ba88deb 0x1d3c68287ea96fb 0x102c38d8905122a)) (q (w 0x378c32c8473147e 0x6f45c88c951962 0x97c138826d0372 0x1fae5d182a3054e) (w 0x27c6f18e07170d 0x2de42e8871312ce 0x8c44ee8c951962 0x7e43f58211046a)))) (q (q (q (w 0x5d424c844316fa 0x110e04280b71746 0x32c46f1853d1485 0x32da389cce91bca) (w 0x276c2fa85f7185e 0x1d641c484aa8fd7 0x24161c489228957 0x29ac2bc84fb11a9)) (q (w 0x227a255c4ab120a 0x62425588e30fae 0x24043f5825f0542 0x7ec4d68a0d1376) (w 0x1acc35c86b50d6e 0xb5c5bc84a51c86 0x273443e41fb8932 0x26ec0fd8ad9001a))) (q (q (w 0x110c5bc86570d6a 0x2dc05480790932 0x7ec03c8d0683f7 0x7ee05b809f015a) (w 0x7ec66487c3054d 0x27320fdc44302ea 0x1f844b1867f09da 0x2b416b80a913a6)) (q (w 0x12ae0408499013e 0x72c07d800f15b1 0x56c153826d1c26 0x7ec71284ab1416) (w 0x7ee22180b702ea 0x258c33f8bc51c85 0x102c05489d30fc2 0x12ae05487e112c6)))))) (q (q (q (q (q (w 0x19fc2058bc515d5 0x2a44e987e112c6 0x3144de44ed8102 0xb5c27680a90d1e) (w 0x72a32bc0810932 0x195c2ae82a71c26 0x5d40fd809f015a 0x2c320e5c443016e)) (q (w 0x7ee6638d170152 0x170c0868cad054d 0x2dc0ba81cb03f6 0x1a3c062875e821b) (w 0xb5c04084aa8397 0x8dc221809f1a0e 0x2b408682390932 0x37ec70341fb816e))) (q (q (w 0x8d424c82d709da 0x43411b82390462 0x27c0fd80b7015a 0x331466141fb816e) (w 0x7ec0e88ca304de 0x2de04280b7021a 0x33fc4b18b010cfd 0x436054849913a6)) (q (w 0x1d920fdc4bb0cf5 0x222a221c741019e 0x552255c75300ae 0x6dc5f944ed82ce) (w 0x1ade29e88b88caf 0x1ae63548a3712f9 0x1be42e684dd0b19 0x113c24986ab1202)))) (q (q (q (w 0x5e427144938762 0x166a0bcc4bb0a56 0x5e448a46ab856e 0x1ecc37388f7142a) (w 0x2743e441798a7a 0x1fae0408bf68f87 0x1faa482c2310121 0x95c10747eb816e)) (q (w 0x25f627d81789247 0xa9c5cd812b1245 0x972491c1750546 0xa940df81670412) (w 0x27360ba8923046a 0x104423686f115d1 0x339c6f18c951bfe 0x27344edc25f04de))) (q (q (w 0x8c411a8211015a 0x241a4e6c923013e 0x32344d985d306e2 0x238c1688411032e) (w 0x21e43bf88e70eae 0x27c17989cd119e 0x2b0c05689230422 0xe944d949078fd6)) (q (w 0x27c17982d10abe 0x65c27d8179113a 0x22843a4889b113e 0x241c42d88991146) (w 0x5e605687eb1586 0x241e25b89b30889 0xbcc48385630749 0x2b0c0568179013e))))) (q (q (q (q (w 0x1ac20bcc7eb00f2 0x241a491c67b12fa 0x20aa4e6cac3074a 0x28fc38d876519a6) (w 0xb0c04e80e89603 0x2df6259870d088a 0x226c44f897d1139 0x20405d8b7c978b)) (q (w 0x2e6c0b58df704f6 0x1fac03c82a3054e 0x2f1a5f9c17502f2 0x104424940b98172) (w 0x2e446a877b115a 0x29ac41a40b98b52 0x10042e889010dd6 0x16a405c845f0966))) (q (q (w 0x241c1b8883b106e 0x20449140b985e6 0x27445e280b9013a 0x1e45f98211106e) (w 0x2e60bc883b0fd6 0xbcc483855f0749 0xcd2249c0791586 0x274375cbe10abe)) (q (w 0xa940df816f02ce 0x2b0c05c84931812 0x5d40bc87eb00f2 0x2e65f98231046a) (w 0x2744419897d1069 0x2f82249c8371076 0x6fc0b7816708b2 0x25f6507882882df)))) (q (q (q (w 0xeea378cb1b0de2 0xa944b2816902e6 0x2734386847d02de 0x1e405c84930abe) (w 0x131c0bc81750fd6 0x5e441c8bf3046a 0x5be05589808173 0x260c17943bb8102)) (q (w 0x1e41dd8563139a 0x1fac0bc80b90102 0x11b43988b1a8173 0x2e4464a8dff0cb2) (w 0x97c138826d1c62 0x248a0bcce250546 0x10444aa88c3001e 0x339c64a865919d2))) (q (q (w 0xa9468e81891392 0x9c44ed86588927 0x384375473184de 0x124c2a980fb0152) (w 0x352a249c7311a3a 0x1ae4506818908be 0x1c2c3888ce9054a 0x2a141d8855d0e62)) (q (w 0x32546ff86590926 0x2e446738de51962 0x2b0c0bc82110462 0x37ec05686570102) (w 0x75a0bcc7eb0172 0x2040ba81171b1a 0x1e415181790cae 0x27456c44938172)))))))) (q (q (q (q (q (q (q (w 0x1e2a375c27b01f6 0x2c04398c82b08da 0x248e12f88291076 0x20e24edca0d1259) (w 0x124c37587f91246 0x2e403c81790cae 0x5bc15182a702d6 0x124e03c81790102)) (q (w 0x2eda375cd1d176d 0x1bac14e808117fa 0x5e432b84930462 0x1c2205cc0b900f2) (w 0x37fc32c8a8519a6 0x2e446738cb1192a 0x1c6a0bcc2110462 0x19642368a3f19a6))) (q (q (w 0x2e446738c951bfe 0x97c138826d1bc6 0x2e8c05681790546 0x2eda0bcc07912da) (w 0xa8c15282310366 0x2e40bc896d0927 0x5ac4b68bb68dd7 0x1fe44914b01854e)) (q (w 0x5e437580791602 0xe4c67d49238172 0x2e443fc82f3120e 0x25b4153816b1246) (w 0x1bac3f580b900f2 0x20ec39886f08fd7 0x20e412f8bb71b62 0x1e44b682110462)))) (q (q (q (w 0x1bae37580b902f2 0x1bac15381bd0fd5 0xc2c48346eb8172 0x1baa378c4b70b06) (w 0x2e605c81790776 0x32520bcc235176d 0x12da375c26f04da 0x10dc5eb47eb95f2)) (q (w 0x384c68049238966 0x2dc416816b04da 0x2e40ad8239054e 0x2c0078e1c9603) (w 0x9b470980fb1c46 0x5ac11c8a0b0b86 0x3c409b8cd6801f 0x1eac0058c72978b))) (q (q (w 0x12c55547ab84f6 0x20944c08c690352 0x178421a896b1416 0x144c0898b010472) (w 0x2d4c0fa85df1b1a 0x3c5cd87ab03d6 0x2f140ad8a0b02d6 0x2e40ba8239054e)) (q (w 0x7d46ac85de8097 0x75a3d5c23903d6 0x12c3d58cd70a22 0x56c153800f178a) (w 0x12e0ba80b90472 0xfcc3eb82db1155 0x330c0b38ca28173 0x8c45db4b0183a2))))) (q (q (q (q (w 0x15c2b18826978b 0x20ec41a89551066 0x1d044148a0f106e 0x13ec50b8b7097e7) (w 0x15742af8833104e 0x20dc507874117e6 0x1ca250bc8291076 0x6c450b4bf386e2)) (q (w 0x8dc5808189178a 0x18a415282a30422 0x14942494a178096 0x12c0ba8629142e) (w 0x13d627a8cac8927 0x3154040845f16f9 0x14f43d986e91376 0x624419825f106a))) (q (q (w 0x20ec0b580f104f6 0x12c14e84f5105a 0x18a605b849302ea 0x117c41a8cd1104d) (w 0x18a42b189cd0e1a 0x20b432b87410312 0x5d4025829d09ea 0x1e405b849304be)) (q (w 0x124c14e84f5106e 0x241a314c1750096 0x1cc4179864506e2 0x36346418b528dd3) (w 0x5ac5db81cd03ea 0x12c249829d09ea 0x2162314c62902ea 0x195c5644a179b4a)))) (q (q (q (w 0xa7427a86290abe 0x2df60ba804b0926 0x2df45cd86d50841 0xa7427a86290aba) (w 0x1086249804b02ea 0x18a60e8826f1945 0x20b412f8a490dd1 0x8dc41a8837016e)) (q (w 0x2a8c11a8bb704f2 0x124c21082a70c52 0x20460246d58096 0x1b544e88237046a) (w 0x8d45518bb702e2 0x124c21082a70c52 0xf6c25b46d58096 0xe9c25c83710d06))) (q (q (w 0x28341f785310af2 0x1c2438889ad11ee 0x209c27d82db0ba6 0x20b441d8a0f1066) (w 0x8dc10880b71052 0x124c21082a70c52 0x12c36a855d0abe 0xb6c0bb891887b7)) (q (w 0x283c419882709f6 0x8441ed88291076 0x10841538629046e 0x1b542ae855f0926) (w 0xa9c31488370096 0xf6e249804b0842 0x2edc0e6855716a5 0x149424982a702d6)))))) (q (q (q (q (q (w 0x5d402583db12da 0xe8c1c98ac88843 0xa745db81730de2 0x20b42108231046e) (w 0x25b42928493016e 0x12e0ba804b07b6 0x378a1edcb551225 0x10866588ce70cd6)) (q (w 0x22f445d8c85116d 0x20a4205882c8927 0x1bbc5748c8c8a4b 0x1d046d1878a8cd7) (w 0x20bc41187b1105a 0x343236ac839106e 0x17cc39089011226 0x3794673853d0822))) (q (q (w 0x9bc67486591962 0xf6a374c25f04da 0x20cc29e8a0f0b52 0x20d44148839106e) (w 0x1bc620f89e487b7 0x1f94136826f0f75 0x1c7638e882c8f77 0x17dc2f9846d1b35)) (q (w 0x340247bc5f316fe 0x8c464b8ced0842 0x6840d382a30422 0x158437486ea9233) (w 0x2de40d389191493 0x32542108cec9233 0x9bc10882351a02 0x246455182a5054e)))) (q (q (q (w 0x102c48e442196f2 0x32546588c910e42 0x27046f28d010e26 0x10940d3826d0ac2) (w 0x108411b82a70546 0x255467444218056 0x324c5bc85611bca 0x4cc64b81890342)) (q (w 0xa9414282110462 0x159421082710546 0xa16025802b050e 0x10860d081a71789) (w 0x1b542498d071c69 0x1e45bc81ad1076 0x382453144938aca 0x1c6c33588bf11c2))) (q (q (w 0x97c2b089151b82 0x8dc2b28b790e3a 0x124c15282a70422 0xa8c13b8bb68927) (w 0x6840d384930842 0xa9c13c81788dab 0x124c36a8aa3054a 0x5e6025802b050a)) (q (w 0xa165c080ad05e5 0x124e0bc8ac30096 0x379432c841112a9 0x325c6498ce919ce) (w 0xa8c2b082110462 0x6840d38189050e 0x124e24981a71492 0x2b0c24985650509))))) (q (q (q (q (w 0x27c03c81790096 0x15942b086e8850b 0x8dc11a8c6d192a 0x2a8c15282a704de) (w 0x28fa142c04b050a 0x1c444dd8a0d1952 0x16a427d89130e16 0x20e441b8833141e)) (q (w 0xa8c0c4825f1052 0x12c3f285650842 0xa1441d828502f2 0x12dc61e809a82f3) (w 0x5e603c81788843 0x37021edc56107b5 0x97c1ed44938cd6 0x12c14287e51076))) (q (q (w 0x5e41538237054a 0x12c14287e50aca 0x156c3dd8c8082f3 0x156c3f2428592da) (w 0x5e41428ba307b7 0x2c0415241798096 0x13d415342858546 0x122a142c2850c52)) (q (w 0x1b0c65085c102fe 0xbea0bfc1d1050a 0x159c4134285870e 0x20d429e8289070f) (w 0x1b9415142898ac2 0x15ca27ac831054e 0x283412f8c5518f2 0x1c2c38882a51376)))) (q (q (q (w 0x14f44aa85d30312 0x84427a462989f6 0x25f441b883b0c52 0x13d64198561106a) (w 0xa943c58aa31811 0x110c06281ad0cae 0x13ec27a882d0512 0x20dc41d87e51066)) (q (w 0x5e40bf897d0eca 0x5fc3f285650096 0x26d2144c04b02f2 0x3e437244f584f2) (w 0x2edc11b82a70546 0x8dc15381a70342 0x12c0bf87e50512 0x14cc5a9417f82f2))) (q (q (w 0x1b040e88ca10ab6 0x5fc02583db0aaa 0x2140bf855702f2 0xacc161805c8097) (w 0x173c27d8d0c80bb 0x17c20bccde51962 0xa120bfc5b308ea 0x15ca11bc0e70706)) (q (w 0x23c42e785791aea 0xdc4142c4fb11de 0x23a425b4289896e 0xba21c1c42905e6) (w 0xf6e1e181fd14ee 0xa82299c0f11b1d 0x1a22335c2790342 0xf0c22e468993ca))))))) (q (q (q (q (q (q (w 0x1b565e582d088bb 0x1a0a372c2310ff1 0x8d429946e995c2 0x32542058d008a67) (w 0x149441d470b8cb2 0x1c4e2398cc08a4b 0x17615f82b700b9 0x1c243bf84fb1665)) (q (w 0x245420e88fb11fe 0x8b42cb471d8926 0x25fc340875f0e43 0x2a450047bb8cf6) (w 0x23ee642885091e3 0x126404e80ab05ad 0x23ec42748ff95d6 0x27c08648fb9096))) (q (q (w 0x2494068875e821b 0x2b408649198152 0x12c48c849916f2 0x1dfc2d48912821b) (w 0x244e384877d0ef2 0x1c4c48ec9830f15 0x20bc41187b11072 0x43424c8b79106e)) (q (w 0x245411689128e27 0x23ec24c8b790e3a 0x12c24c8b790e26 0x208406887648e27) (w 0x12c08687130e3b 0x1c4e02588f0821b 0x1704245818515f9 0x7443618bff1942)))) (q (q (q (w 0x2a43dd41859a2e 0x12c0c287130036 0x436086849916f2 0x8b4488837b070d) (w 0x208441b88330eca 0x23fc245c04b1296 0x1eec24c8b79021a 0x2de4086804b0fca)) (q (w 0x27416b47138932 0x20dc6dd83868f77 0x2de4086848b0e26 0x246438e410d8932) (w 0x1e4042804b021a 0x1f7c29088fc821b 0xe1e5758d271a42 0x122e232895f1ae1))) (q (q (w 0x1a02389c0a916ad 0x7446a248f18152 0x2a404f868e91f7 0x1d9a488c0cb11ff) (w 0x2743c68079018a 0x27403c875a9227 0x34403c875e9233 0x836106818692bf)) (q (w 0x26d620580851051 0x94a03fc07f0ebd 0x2c3407480ed0116 0x210a02ec05d00fe) (w 0x3443ad407f9bd6 0x1e4489809d0196 0x210c64c883e9227 0x79414a4a0f909a))))) (q (q (q (q (w 0x434054883a83cb 0xf8e1f185a09493 0x4360868a490fc1 0x36b2524c0a90fc1) (w 0xd140134a638502 0x1ae458e858f076e 0x2c5c7108c9b04c2 0x245438d898b0df2)) (q (w 0x12ec450889710b2 0x104c20c889b113a 0xb5c575872f0816 0x14041c340278932) (w 0x2ba41d785cd0456 0x19c44c589010b52 0x25342e04345922a 0x20fa1c3c0e501da))) (q (q (w 0x280438c43af97be 0xa0401343b792f6 0x373442088931142 0x1741db840b0fe6) (w 0x2a424c804b03f2 0x22ac1a288b0804f 0x1c646e4884310ba 0x1ec44da89150e12)) (q (w 0x12c013894b0fca 0x155453f810d0ab6 0x2a402e4027821a 0x7445728af3078a) (w 0x1b0401384990096 0x252c38c882a804f 0x12c2ad88290816 0x9e0428027021a)))) (q (q (q (w 0x5bc013405d815a 0x1554086402780ba 0x24444924027804e 0x244c4af897e80bb) (w 0x1a3a013c04b004e 0xed433e43458196 0xede52c8948876b 0x1b32280c32314f1)) (q (w 0x221a1f5c3eb07da 0x22221f6c74f00ae 0x223233ec8ab092a 0x1d2a35cc8af092a) (w 0x12545bf47f3892a 0x316c3c54911985a 0x2ac35e49138bfa 0x108c62b868292bf))) (q (q (w 0x8b452649b58856 0x29662fe85f909f6 0x2d1257ec5b91699 0x2552580c2d3074e) (w 0x10ac68a4955832a 0x244e11689129667 0x2d1615b82b307fd 0xd46165835117b5)) (q (w 0x94a481c9030ed9 0x3b40748b0d00f2 0x12ec1f58b4284a7 0x16a429e85f109f6) (w 0x1f84358867b0cfe 0xfae2fc868112c6 0x125c44489031121 0x2d0e0408a7e9207)))))) (q (q (q (w 0x2a3a5aac3050749 0x93459a4a8f9686 0x279a547cb43151e 0x21454749e787be) (w 0x2d0e13289a4951f 0x39a280c2b50a01 0x1d1a5bec2fb0282 0x12543cb47478fe6)) (q (w 0x12cc4a447f38f26 0x17e450f85f296ff 0x2d0419b4a1f8bfa 0xad41918a76866f) (w 0x234c43e82d09683 0x2f1a5c0c42b0852 0x234c4638179145a 0x3cc07b88cb119e))) (q (q (w 0x10ac5a2417981f2 0x231c27d872c945b 0x232c4698caf1186 0x28be2fc8a2e8e5b) (w 0x4a5e2ccbb0c45 0x24445a14bcb99e6 0x4455a49118bfa 0x31c39b4b43801a)) (w 0x2446061891097b7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14942159955973048975366),(5,1026919682631073927),(7,9187347847351838892209),(9,79174099320848),(13,95663820357678),(15,109962371203209),(16,68009752131213737992528012),(19,614087779472288341232139903070),(20,381132868086438622484051445136945460682762),(21,1080987068824666158),(24,7822338328240803946633),(33,386577386038278515699307387713842307014662),(34,1080943082922958895),(35,12550848575),(37,1116998822741934174),(40,981890284097585215),(46,864793941785714721),(54,1099011914909573335),(55,1094495120471548039),(56,119860593377375),(58,8154433764214355206280),(63,8043645193034236928064),(71,1581151),(72,106115422945461),(75,299616854756740847033538379810),(82,1121530462735106249),(91,7121267441558950232111),(92,846820508149126330986011484239),(94,1035945575462789254),(95,1013422628717961364),(106,9262120995),(111,106663836205190),(112,106664104640646),(113,106115355820211),(114,15234842758),(115,14905419600110310195234),(116,106663970422918),(117,106664238858374),(118,106664775729286),(125,107214464712872),(129,1094498417932353582),(130,10846928735012546469894),(132,788223404620783751),(134,614090803521052000414520320094),(135,873799495061987466),(138,8560329705973257543854),(139,1035923583082487942),(140,6715407572583371309190),(143,123616834470152191827386402),(148,1121523865061171369),(150,101716571013289),(151,2028466291749516073564784185065478),(152,1080992019110232231),(158,128103306305670),(162,30225064158939170161885194),(163,262473513392650549699564290058),(165,14429921343),(170,1053937981860438154),(171,1053944579802652841),(173,136902151209143),(177,25942769225122153660684405521167855167062856171549),(183,14698365062),(188,5030636817228811678250033014865976),(191,14020102023299264585757),(192,864791193677455376),(194,1117026310801514671),(210,8892294512816187367510),(212,8412728724089973784721),(213,123709555335313),(218,1085495067303846033),(227,1378131176279400466),(228,1378164161628233746),(229,5756068774016036118561),(233,102266796671155),(234,133053122248883),(235,599232499111769452597506064552),(241,29319919509893120380043293),(242,7708107969702388421632010448445472),(248,121510666248348),(253,8486123844329968328803),(254,1058469622188753101),(259,56826413437437686773571754),(261,8929070911221921120426),(262,824257149912080554),(279,38689906381258822280511550),(283,18777373889420711654804180977653661713),(292,1116992773347090489),(294,14630510679),(296,1116994424628682904),(297,9150458864453045796998),(313,64684505060910222651138134),(322,511845831598317142510599525243580232171567),(324,4193041052455381660391527123103761720314101807),(327,114363102445643),(333,34156102417208352006447121),(340,297140974714950986839901093940),(350,2434136767347830231678982132613144),(363,123159933321309),(368,136902151209113),(369,121506236194840),(371,1040450275608510671),(372,69521204589670402503540930),(373,8006855317922267128010),(375,616567287988934789903635005634),(376,487304290122605574901487157182466651111458),(377,123709689503900),(381,14942313105852063088706),(384,1121514518809747640),(385,2542573545314274923653608200986032597666709510),(386,136905439715529),(390,977395481838755980),(391,1080969473349263407),(393,7195099482442733838508),(394,66499000730108219992170698),(396,136902151110825),(398,8486331036855090684078),(399,8929237562002467578061),(400,1121520015294005401),(402,12885680192),(404,12953452605),(405,9187573055923462873301),(410,981897982156300426),(411,70730278001252020065517762),(412,1053962173263995018),(414,134706416558269),(416,599233709292125307270466224332),(418,5756005721419746385953),(419,13020520582),(421,869298094726357162),(424,8929291605748087439565),(431,299615645683329272013247643682),(449,1094498418939207836),(451,1117026311270908038),(461,8892357580805304238225),(464,9003105606939157668018),(471,8486466157489234174016),(474,19109680895795185690677187267669344262),(475,8412701704691098599519),(476,916177787583101432530488442964),(477,14698365111),(482,119861130461395),(483,133055269994707),(484,16242155731),(485,133055538446547),(491,114859759193963849717293088),(493,40380067307745012927016967075641491650),(497,74962366951659658565591218),(501,41210976806738425268156721963748548700),(502,125907906986031),(507,8412728729037172129949),(528,557138306461838821665126088838),(530,869297544769167533),(531,8412692696941886718105),(536,119861130412127),(540,9187505488733100589209),(544,136902151110809),(545,837753103239094305),(547,569520428081687583222958457026),(549,75264044999737504878420162),(558,1094495670428688586),(578,123160135155868),(579,106389641527148872540094481),(581,316947712484917913318553255968),(582,522470889196339260),(583,7140022261010309280738903891566624),(584,12987052816778924777545),(585,41210976806737212578782457340136767544),(597,1053955572166901807),(600,123709017530457),(606,194620672491619),(607,194621209362531),(608,194621209395299),(610,75264561576132708304060583),(611,16242229475),(623,1117005966950203439),(630,1053939631262097546),(631,39881018436209064592208930336062242878),(634,106114617548957),(639,7708187195749282681807231766986832),(640,75264044999738604926918859),(641,2454431560583041301546289728946210),(644,12952510513),(645,2271889873848535090615370251567138),(646,13282196222757367849000),(647,13282196226605859799080),(654,1080992019110232232),(655,74962293209714411527602344),(656,122105197422654854925770786),(658,1117015867253014617),(659,2454451368833296749082463590277145),(662,819754099772031030),(664,13208413754460270772294),(665,8929093428670369226921),(666,1508769654561849426),(671,1026942225639629000),(672,8633923006042501169326),(675,517250467720795867750913541548476402827330),(676,2434178864865468816020628893401122),(677,13577312603838975057999),(678,15101239507),(679,68625776815219043325679982822327705674),(680,130307833176236),(681,131957301805228),(695,68010231737541454230691894),(696,21270102383924464616588045829473239072),(712,1878064824006098994),(715,299615645461891771489036132384),(716,38689094508322055652835360),(721,102814538842136),(725,128106058154153),(728,68917073748282960992862402),(731,13724918087124272185396),(734,1121515068766748853),(735,136355885252793),(736,1117026313418735794),(739,7708226811946639649682388093968432),(755,1950092727270432806),(756,9187568541327712329912),(767,237503102304318),(774,4464535439940503601184),(778,14351864145614343323654),(779,316947410474810426097557692478),(780,282280554021248159845097685010),(781,14315123789751604543522),(782,15089887040847405711394),(783,125908444364895),(784,1026944424864284875),(785,75264635363109006095352008),(786,1544768760807088178),(787,3547439),(788,4564020044366880850873802581278776),(790,15101198425),(792,3514653),(793,3547421),(794,3350817),(795,126458401571015),(796,9039931532844889342146),(797,15200693644017212915800),(798,1540284404713799705),(799,3187043),(800,8486321992267675230262),(802,4169446096401391386672),(803,3350823),(804,299615645461891783585207672888),(805,3219763),(807,118761684885575),(808,3481903),(809,106115422920874),(810,2596388618048186549767876863672352),(811,106115154387089),(812,963869287847886934),(814,134706416525492),(815,1121515066820534441),(816,109416789780668749611425866),(819,3547447),(820,3350845),(821,869295894897729693),(822,3285347),(823,9262121061),(828,3547457),(829,126453099315302),(830,1035947774887903327),(831,133050169081970),(832,131950657454192),(833,1117026313418997970),(834,15052993570294320398402),(835,517250467801930458530140274575428035346498),(836,284383374390356128959444418741978210379772631227629602),(837,3724368744495445259213762556098501381221564482),(838,1121529913046393045),(839,85771169087516),(840,1094478076094881962),(841,12953550897),(842,6494028618853308776584),(843,3514703),(844,3187027),(845,233105055793214),(847,3039575),(849,616563661100750440629039333570),(850,75264561576132708304052391),(851,7121294495598012334134),(852,3416411),(853,134156727894211),(855,3514715),(856,128652122570858),(859,1053965465691201632),(860,1080983771161690207),(861,4169401060405654708286),(862,15369060486),(863,15100256345),(864,15705358563),(865,1859759),(866,136355885326525),(869,12953518253),(870,35063091988392191936053318),(871,128657491853515),(872,66498742345067553988214924),(873,2332742055024220950795652145274959),(874,571997214891525551191091675330),(875,2434166482744992868098160277864488),(877,100617260679225),(878,3416427),(879,3481963),(881,72845750593610632733982914),(882,106115154485405),(884,1117026313419071698),(885,9150454359204419666040),(886,123709823770769),(887,38690090808160015501213752),(888,20106865618429895479477583801879904281),(890,7017998479299053705295269300813830),(891,1445717609974202416),(892,3449203),(894,1032515441575166140664358068284),(897,106115490054193),(899,14832812243),(901,74961665921321318558793817),(902,15101296841),(903,299616249371295672151908483104),(905,102816619544622),(906,9187568547375093317812),(907,1657386792259428429),(908,436899197540089888),(910,864793393237860385),(911,1121529913046130869),(912,299615645461891771488432029721),(913,106115490029721),(914,106114483200145),(916,4169446097500903030832),(917,4722789871818260496446),(918,614091408353126425567630688336),(919,38689205319407381120532512),(920,119859250954333),(921,1121523863249158325),(922,73451098852548546215190672),(925,122408203798455938494070850),(930,1013428677374484683),(931,981897978128883728),(943,83572145831960),(962,1711489363026477116),(963,9187577558973266985127),(980,12987016787981905813536),(981,75264524470952838343073969),(983,102816552108086),(985,13577348635934797389872),(987,12953452601),(989,123159933182045),(991,113258959781966),(993,123155839500384),(995,1121530461929537689),(996,123154564431968),(998,222109000089699),(999,981897980679020598),(1001,100949254004974105169363023),(1003,1540294300586934359),(1005,119861331804371),(1007,15089887047995372142626),(1008,136348703965304),(1013,8412728721890614984857),(1014,111225640025577860217970735),(1017,981897978934190108),(1018,8633918501343362138284),(1020,106115221594269),(1021,15705284811),(1022,72846193360509896266252482),(1140,1094495120404390089),(1141,14429536280),(1142,9187577554575019221164),(1143,196819561537603),(1144,131953945788528),(1145,1026942225639678146),(1146,12483764403),(1147,940907577912458742044503670844),(1148,2941231),(1149,8966135553199758074039),(1150,38689094508322055652769824),(1151,12550455324),(1152,3449209),(1153,41210733333618471480329606359641620512),(1154,106115422937269),(1155,9150598488137800417432),(1156,96718234961208694821617681),(1157,1657386792259280973),(1158,105565331505215),(1159,35063018219417648874618928),(1160,40213568947855170916390326375144464409),(1161,3772914460145753853360136914206745),(1162,227057741840446),(1163,927847086018789423),(1164,100614642303000),(1165,38690090862203211029659704),(1166,12483346460),(1167,38689205319405182097276960),(1168,1121529913046163637),(1169,8892357587952868016281),(1170,105565666721856),(1171,539769061058762446553242501160),(1172,3481959),(1173,316947410622438425180156444710),(1174,7464226349788575595481029014847522),(1175,36574286196931022201487422),(1176,316949223900415307494430392345),(1177,1026940026280878283),(1178,2454451367624186462040841685164049),(1179,1121530463808970968),(1180,316949224232528776009104212016),(1181,8412670175645416308881),(1182,91277699689437103546294314),(1183,11806425149669892284448),(1184,235304079048766),(1185,4722789855323237048370),(1186,927841582420713489),(1187,102266795728959),(1188,1835103),(1189,105565599940671),(1190,106664641511558),(1191,6826115059173484216454),(1192,13577348635934796931113),(1193,1121523865061335251),(1194,299615645609533290718110875695),(1195,117661570195551),(1196,134706416500947),(1197,4169446102999400841278),(1198,123709018415257),(1199,15369724038),(1200,132506252411087),(1201,117657006293078),(1202,851282596570955932),(1203,3514721),(1204,3481935),(1205,1121520015226888345),(1206,132504104657065),(1207,132506252411081),(1208,3449143),(1209,3121473),(1210,279806791149461870765880377373),(1211,3383643),(1212,8633923006042299809964),(1213,119856029548634),(1214,1117010367815549017),(1215,105562378387520),(1216,12483379334),(1217,12483534982),(1218,851282596235452572),(1219,869296995013394588),(1220,68917073748282960456048834),(1221,230906032537662),(1222,15906381997),(1223,1396217593471623206),(1224,75264229494205887253414082),(1225,8412728724089973891266),(1226,12214911030),(1227,981902378725531702),(1228,125908712865887),(1229,1121530462130880691),(1230,7822338331541016494214),(1231,1080977169931051089),(1232,14765744323),(1233,3383607),(1234,299616551602750575809202159648),(1235,54102935601895625202073625),(1236,38688024552122086167150617),(1237,3449175),(1238,3383639),(1239,3088727),(1240,100064820248630),(1241,15101239504),(1242,8966135557048317452503),(1243,9150548936445525671993),(1244,9150593984536427307062),(1245,3416445),(1246,12282052632),(1247,9150593972441799458873),(1248,7896075762191498395694),(1249,12214255640),(1250,869298644347723830),(1251,14315123807345938333762),(1252,869293696008462448),(1253,12885999680),(1254,614090803336724210853124178064),(1255,16309330098),(1256,1080966174814380079),(1257,12550455386),(1258,8486511180284925698087),(1259,15033958529),(1260,1121502422369714342),(1261,8620323697196720809646022338150434),(1262,869296444452053046),(1263,136905572950073),(1264,9187568547375831818456),(1265,2892111),(1266,279807395206457740615961870370),(1267,5050926655077383331691284913610952),(1268,16644571265),(1269,9187528005075795230806),(1270,16644833409),(1271,136355549806721),(1272,8929260079443331440723),(1273,123159731847264),(1274,132504104698029),(1275,3468280653921256734749),(1276,8929206021953145167936),(1277,96718234961208694821560337),(1278,1053928081825734717),(1279,13208413754460270542886),(1280,864786795228872767),(1281,8634085096041432768608),(1282,16309330130),(1283,123160000249952),(1284,30225396227355194209665034),(1285,16711983288),(1286,3481969),(1287,856725237389638869256942272576),(1288,128106997809320),(1289,131957301846209),(1290,3383659),(1291,188030850416707),(1292,299615645609533294567945273400),(1293,96718788228417968880746513),(1294,1094498968359354550),(1295,35062833693421870084718624),(1296,35062243262501873290510368),(1297,8486484158686758821927),(1298,1094498968963571890),(1299,3579091724402445123609),(1300,8966135553749580988598),(1301,130307833036972),(1302,136904298913987),(1303,36574286174413573887590456),(1304,123709555384477),(1305,1080977169931173935),(1306,2170465435547780508135207559380998),(1307,3416435),(1308,1053944579265749130),(1309,1116998270905163831),(1310,7121280980949899911313),(1311,1711434386572542012),(1312,13208332681418425950255),(1313,1711431637323751453),(1314,1616826354845016102),(1315,1711498159119564860),(1316,136351992299640),(1317,113643749955255696299327544),(1318,2596428235151315392007591835336736),(1319,1026919683100868776),(1320,15101198429),(1321,27586958531725566733702461551460960173513735553030),(1322,108208048306936699987705926),(1323,9150548930945954291766),(1324,2454451367624075714014158210203673),(1325,119861196963930),(1326,7896071250343319298097),(1327,279807093454708262015361998880),(1328,113643491664804369251631160),(1329,38689094508318756245340177),(1330,120409409241152),(1331,100949475365906288218857546),(1332,864786796167815192),(1333,1657386792460615728),(1334,3449191),(1335,131957301944492),(1336,8892357587952868188354),(1337,117654254493782),(1338,15235244166),(1339,8412728726839155589314),(1340,9187505493132019597506),(1341,136904298914000),(1342,68916926151810173283926151),(1343,1794182),(1344,8412728729038447247554),(1345,113813011087441),(1346,113643749955257344492765209),(1347,1914089222441615402),(1348,3837386676579871416367),(1349,15369437304),(1350,136903694680169),(1351,1499231),(1352,1794243),(1353,1013423729169449105),(1354,13893132383),(1355,9187505490382569357407),(1356,12953518129),(1357,38689094494803559316799526),(1358,995415928669397190),(1359,1013428677844287695),(1360,125908712800351),(1361,12953493680),(1362,1080970025589129360),(1363,1630365194696540234),(1364,62871522074278510919254150),(1365,62871522186868501603516555),(1366,1117012568180719711),(1367,190773858123838),(1368,9150269683578593550423),(1369,38689574245281106435366974),(1370,981897977726550111),(1371,981897978665754648),(1372,9150454358654328406168),(1373,8892357587952331268290),(1374,1121529363693240532),(1375,8080628779569395548294),(1376,15101264077),(1377,1117016417008984216),(1378,1053959974374162527),(1379,963883579619401744),(1380,113262181089327),(1381,124526480408516941180502096),(1382,1080981572138434655),(1383,117661570121823),(1384,120410886226015),(1385,1035947775424774239),(1386,981902378188660782),(1387,981902376712265752),(1388,1040438178900009098),(1389,1080983771698561119),(1390,123709488259280),(1391,3023201),(1392,133605831188693),(1393,1121529912375042229),(1394,1094498968359362743),(1395,123709823754385),(1396,4464630031477811691576),(1397,38689205319407381657403424),(1398,8412728726289198416066),(1399,1121502422705299632),(1400,436899197137535038),(1401,133605831123122),(1402,11806208975238510936093),(1403,96718234826095207838384153),(1404,8412728726838417309849),(1405,1121530462130938039),(1406,5050921702712394336472547949453512),(1407,1558304301452582991),(1408,118203473354823),(1409,15369625702),(1410,111225898316026438285271081),(1411,1099011914909311159),(1412,13577312604388663763017),(1413,963870387493060671),(1414,873799495061684358),(1415,13577312604388730871887),(1416,1085473625619234989),(1417,106115221495953),(1418,1035925232752582790),(1419,228707009282110),(1420,38689205319405180889071645),(1421,4464630031478080127036),(1422,4722888959806357078078),(1423,38689574254288856049901630),(1424,869297544768921628),(1425,38689795673765635298934844),(1426,128106058088617),(1427,1008885487811289135),(1428,15101296721),(1429,15101296729),(1430,15975173135896869601309),(1431,3514711),(1432,1031447472318914647),(1433,136904567431383),(1434,12282052694),(1435,38690090763106424826773529),(1436,118761685926023),(1437,13577744960948678787120),(1438,29319919527920163474620441),(1439,117659959230603),(1440,68917073739274662092333259),(1441,119860593451103),(1442,14497276099),(1443,1121523865061089449),(1444,316947410622438421332469669935),(1445,873799495061913738),(1446,616567892894588977933727752392),(1447,1121520017039089872),(1448,74962440756647601322213550),(1449,8486331036855090659496),(1450,75264561576121164908560528),(1451,100616992014382),(1452,15101263953),(1453,864790096045736000),(1454,9187573055923462799573),(1455,15235211402),(1456,9187577560622870315190),(1457,132506252443855),(1458,1008923974476701785),(1459,123708816728209),(1460,1558304301117038671),(1461,9003105606939157643476),(1462,1035947225669755014),(1463,75264561580636860640370904),(1464,111225898279992691517685777),(1465,106115489980561),(1466,8412728726288862822557),(1467,119857036214362),(1468,1117015867252736089),(1469,96717644530288698296041497),(1470,145657470096019569166547280476480911769634),(1471,14765719647),(1472,8302012232500166361208),(1473,41376846315334957961766277215939657873),(1474,12953550905),(1475,106390194929471083826642973),(1476,2596428236058526387165762186502204),(1477,113652604392412726822567977),(1478,1008892084880941117),(1479,14020102020550821240924),(1480,1089970077414260850),(1481,16617195862012337906097615151594356742),(1482,1666466560019808338),(1483,936852638154465425),(1484,1089990971021205705),(1485,8855306451275415355536),(1486,12953518141),(1487,1657386792527921232),(1488,1117026313418776754),(1489,132504104689837),(1490,1121529364297220297),(1491,136903694680181),(1492,616567288468572639522555617454),(1493,8412584591307564245127),(1494,136904298954965),(1495,68915929924028158407221423),(1496,8929206035155875692742),(1497,70729134154481968390389898),(1498,132504104698001),(1499,102266662387880),(1500,12322848430735546228806),(1501,102266258841655),(1502,1974499),(1503,873801694353375366),(1504,132504104665233),(1505,12483747997),(1506,616567288431679170618871972040),(1507,14020070494803673833564),(1508,1630361895557636173),(1509,927820697337643055),(1510,297137347494716228791800496162),(1511,136355885252797),(1512,124524082079557739037982752),(1513,8929282601297611768013),(1514,8412728728487684751513),(1515,8892357587952868163778),(1516,8117553796213009563823),(1517,5608458752490387775512),(1518,1121523865061171353),(1520,1090000867967975594),(1521,4464639043075850993704),(1522,1612416766616059942),(1523,38689906390261073732845630),(1524,599231896087867832412541731028),(1525,102816753819818),(1526,134706416484541),(1527,10268786742),(1528,57493776306761535722335113252229054555),(1529,7711247988398666268720),(1530,123157852766304),(1531,15033483360),(1532,12416393279),(1533,106115154436265),(1536,123709555343453),(1537,58491062391922126438627389958469173280),(1538,6494010602255776055430),(1539,132503634575407),(1541,105565600006207),(1542,14429929610),(1543,102266796621887),(1544,1008908581582119003),(1545,1080981022584717456),(1547,12322906976431257542726),(1548,106115422879915),(1549,7896134288640320413774),(1550,9187505475537685807239),(1551,819734302320672815),(1552,1103483076057931942),(1553,981884786002575423),(1554,2596448044912875746585078913425470),(1555,70428415467721786926940354),(1556,119857237205085),(1557,981897978128842799),(1560,1089950282781990928),(1561,684626313499500568),(1562,8302030248548211785884),(1563,1013429777423040668),(1564,8634085150470546735193),(1565,8929233021562488823895),(1567,132506252288153),(1568,9187532497135450030186),(1569,963875885588070463),(1570,8892199938323725557814),(1571,8855364996965891448886),(1572,7121262966551994310710),(1573,68917073743778261719703746),(1574,8412728725739174199490),(1575,4624946526731039330177480918401192),(1576,68917073748282960992985282),(1577,8154438261760695328822),(1578,1711429987989159996),(1579,14631510227),(1580,8634067138824709456076),(1581,35062243262501873021878301),(1582,819751900950118568),(1583,136904768495797),(1584,100067303014454),(1585,108203104088588605979025455),(1586,119859250954375),(1587,7600761199081552584785),(1588,616567892451844588970341572791),(1589,108202698242195238399959087),(1591,136902151168176),(1592,75264635363083714307678375),(1594,105565398319168),(1595,7084252339176946802713),(1596,15100256337),(1597,8412728726838685819080),(1598,14020034461607131578397),(1599,12952510521),(1604,963872585040011353),(1605,8265069165717538734161),(1606,9150675058121249792105),(1607,9150639029324163661929),(1610,1116991675178483832),(1613,1089988765688963158),(1614,13355924648408021327914),(1615,106115490046133),(1618,13651113095330339184727),(1619,68917073748281861346967709),(1621,122105197404640455812202525),(1623,136355684065397),(1624,9150675030637351862389),(1625,124806650757288),(1626,13087727702),(1627,1090003059340124272),(1628,1089990967061004381),(1630,113643749955257346237980728),(1631,68915893003520062491336849),(1633,1094478076094898346),(1637,13577312603837296934929),(1638,12618117945200271351833),(1639,136903225057464),(1640,34156102421719648483803153),(1642,601692661014457536417509130300),(1644,316949224232528776009641082936),(1645,1121529363692978356),(1646,1121529363625943209),(1647,1013428676367556761),(1648,118207701663768),(1649,14497218655),(1650,13577312602188029632529),(1651,810742502202212376),(1652,1053941280395296874),(1653,1026919682631098536),(1655,927840490828922958),(1656,8486430115490425069607),(1658,102266795712559),(1659,102264245706799),(1660,136905372475561),(1661,1089984369185931311),(1662,599230684468377668925912498208),(1663,8265123215511814979677),(1664,1008905284121591904),(1665,5756032745219017154593),(1667,702645114417979425),(1668,810742502202146832),(1669,125903745703983),(1670,1035926881885814886),(1671,9150620988537844391975),(1672,1008919575893114927),(1673,792320314938127972792055226400),(1674,16711983320),(1675,16644989123),(1676,113261912113215),(1677,1099011913835569335),(1678,106115489964177),(1679,34156102430726847872761873),(1680,14942313113000029519938),(1681,117658281517142),(1682,19940793260981850140194676532354359330),(1683,15052993577442286829634),(1684,1010195646232350740450671951938),(1685,435602640067581644792570118575608377606176),(1686,123617129618052973334986786),(1687,108203325476538538166509615),(1688,1914089222441812010),(1689,12987016787981838319633),(1690,20106601885204116591857456178595725346),(1691,7707845546062093411758592110633046),(1692,117660294234140),(1693,1121530462734844057),(1694,68917073725759463754014865),(1695,8412728726287990104209),(1696,8412728714190879137937),(1697,1558298803491717149),(1698,1094498968896454834),(1699,117658012532764),(1700,117653515763736),(1702,64684652625860011387723862),(1703,554661819300551250128975142929),(1704,1121529912375124149),(1705,136902151151773),(1706,8412728726289198366865),(1707,68917073730263064254103705),(1709,9187564041576979857602),(1710,14765654111),(1711,8412728728487013326993),(1712,8043744288724418265240),(1713,13872496542763753201720),(1714,136902151209141),(1715,58337533795941579737931910),(1716,75263528346772307533168726),(1717,117658280968216),(1718,11437445230550160171055),(1719,8892294519963012218896),(1720,1711431636585504828),(1721,14020102007353124495411),(1723,9187505493131415617730),(1724,75264044999739703767351453),(1725,963883575726694417),(1726,75264044999732006313238623),(1727,13577312603837364035601),(1728,9187505493131415535773),(1729,549957784193497929607120731413282958934050),(1730,132506252443793),(1731,132505513279574),(1732,963849490866495535),(1733,1121531012490952889),(1734,103916131229862),(1736,9187505493130475708561),(1737,9187505493132220842129),(1738,75264524628598619060584605),(1739,123708548259985),(1740,36574175430877293685628960),(1741,1089956879851757596),(1742,65893541155619141151342624),(1743,9150404801458388541468),(1744,1117012562409168989),(1748,927827290380312637),(1749,108202661326189092844003375),(1751,131956428775520),(1752,132504104575133),(1753,6715299469142836846608),(1754,34155622684767196247613472),(1755,15369650290),(1757,316946805790553200696800821280),(1758,9150404794861318774800),(1759,8412544060560386654376),(1761,1080949679992610877),(1762,70730203804383279225266238),(1763,927827294809350172),(1764,1693423836756484184),(1765,8966099522201299533958),(1767,6490965331540221142416543847931936),(1768,2028481148842970340628111674376226),(1769,1116978477548445757),(1770,3579091739248066805792),(1771,1099011915513651410),(1772,13208332681419566997542),(1773,1080992567254687822),(1774,1121515067156136117),(1775,9150512902143969075257),(1776,74960116241692341310070841),(1777,810742502202245148),(1778,1080962878159519856),(1779,1053962166686457949),(1780,1121529913448792245),(1782,1026919682966642856),(1783,601707776203323071159241900200),(1784,931005871798895159291025457208),(1785,886401642303803698614343491631),(1786,1094498966950027442),(1787,1080963428250927248),(1788,12215238719),(1789,106115422855313),(1790,73450656238788712510881960),(1791,981883686357368922),(1792,58491062446391488167112047417361137696),(1793,1116994972370608217),(1794,1010193227901060130431339872281),(1795,54408008319310178454085665),(1796,1116978477548707933),(1797,1080949679992873053),(1798,1008926175781945437),(1800,136902151053457),(1802,8486186877131357364311),(1804,981868288160800792),(1805,8043465042452072341537),(1807,8929075414271926919334),(1808,940909392186893088302765359164),(1809,6789212565475876470904),(1811,936854836976165004),(1813,1121531010343166133),(1815,616567288431679147526644490420),(1819,96766755168392),(1820,1035941173657387055),(1822,8855401009271242760281),(1823,8855139796093801996316),(1824,114856808282388700995469372),(1826,7895909108658951888924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f25efc09d1569 0x19d44808a610aba 0x10042fe80c315ea 0x25242168ab70446) (w 0x29865568a8f0f9e 0x2ff65478c531015 0x2ffe13280c31349 0x30262fe8caf0f3a)) (q (w 0x21e434785a917fd 0x30242d8800d0022 0x252423e84010bfa 0x345c50285b097ff) (w 0x23c1924c158786 0x88c60a8bff185b 0x11ec5c0842d05c6 0x22b25ffc9490846))) (q (q (w 0x376c29e8495892a 0x371442a4c158d72 0x2ad2617c5fd0bf2 0x31543ea4c3d8106) (w 0x2ef44da47d586be 0x244461787d50d72 0x17dc4d285b50b66 0x99422f86731376)) (q (w 0x2bd433a89010ba6 0x12043f985fd0186 0x2d0c047832514ee 0x88c2fc84011542) (w 0x10b41718bff155a 0x19ce6ae8bfd1292 0x298433ac5550d71 0x1fcc04783250ce6)))) (q (q (q (w 0x2a845a18a770902 0x35745fe8bff1292 0x125624a888a8ce7 0x67c4fd837f0ded) (w 0x1e4c39c875b0f42 0x19cc67147d58f46 0x244603d8ab68ce7 0x1c9c33c8af50186)) (q (w 0x1c9e2fe826518aa 0x269616583c118b1 0x12d2481c19f1205 0x187c4ab8a619502) (w 0x19cc218894917fb 0x30be208876c8ce7 0x314e06180cd0e71 0x158c36082eb0d05))) (q (q (w 0x252425b89b30ff6 0xbae4a484b50ce6 0x32dc46f829b1161 0x31b66cd85a91862) (w 0x1e7c29e84fb145d 0x28841328dc30f42 0x2522510c5fd18da 0x314c51040218042)) (q (w 0x117c244835d0042 0x30b4547824905c6 0x158c2ac853f07ee 0x12dc4d984b5085a) (w 0xbac3398a951292 0x65c4ba8c2c945f 0x8440087590182 0xd7447285670f4e))))) (q (q (q (q (w 0x156429f82e307ee 0x12dc25a842d14ee 0x252451788b311c2 0x5e2400c673152a) (w 0x117c17182230ab2 0x158c25b84b5085a 0x17e440088d3102a 0xbac3398a8f1292)) (q (w 0x22bc2368a2082f3 0x1e8c3aa80c70f46 0x20065ed875a85d7 0x17f46188c5b0e71) (w 0x19cc2af8178945f 0x2d042d8831482f3 0x5e43398a951292 0x2ffc25a431599c6))) (q (q (w 0x25246718315102a 0x25520bcc179151e 0x2b4c44e8325136e 0x158c2af808f15b6) (w 0x19cc2b38ad50ab2 0x228c5478ce30802 0x298218ac179049a 0x255618a89491a2e)) (q (w 0x117c006801107d5 0xc7c48384b515f2 0x15642b1855f12aa 0x338c0bc86731292) (w 0x1dc4af431f862a 0xc5418f82cf088a 0x12da0bcc17919c6 0x5e421883158852)))) (q (q (q (w 0xc544a4431f9292 0x654293431582f2 0x2b6c569889d15aa 0xc544cb88a315ae) (w 0x159c047895d064a 0xc7c2ac85630abe 0x5e45478949049a 0xfae0cf8644863f)) (q (w 0x2962293ca2f0eb1 0x125c3c94673833e 0x5b402744978f2a 0xc54568831e82db) (w 0x25561328c54862b 0xc5418f845906dd 0x252425b82ff0e1a 0x92c505417982f2))) (q (q (w 0x20da125c0f901e6 0xbfe3c5883512aa 0x1e5444e8955113d 0x2b6c4ba8324862b) (w 0x10c42ac808f14ba 0x1d24060824d1126 0x1e542b3835d0042 0x22746bc853f14f2)) (q (w 0x934218899910b6 0x12d4171843b0856 0x5e44a484b7087e 0x10ec2158bfc8043) (w 0xc7e4a48179096e 0x2a3c540808f0495 0x12dc21f843b096a 0x2a4401081791292)))))) (q (q (q (q (q (w 0x157c21840218042 0x25240bc84b70856 0x157c18f41798042 0x1c2010c02102f2) (w 0x10c453e8ab50152 0xd545508949095a 0x93c15341798042 0x17f462d431f9546)) (q (w 0x2ad404e838288b3 0x10c40bc8b990106 0x27ea0bcc0211292 0xdc433943838dee) (w 0x29c44a4453f8042 0x19ce5a18aa10862 0x249a1c1c19f0705 0x15cc0ce81990a0a))) (q (q (w 0x11d42da8a0d14d6 0x287c33b846d08ee 0x30c1328af50e4e 0x841b885fd0bf2) (w 0x2a3c3e782230862 0x841b883828cef 0x1fcc0418bde8707 0x2ab461684310cee)) (q (w 0x5e433986b9182a 0x12562188911092a 0x19ce4a4842d0965 0x1a8a33bcc3d0861) (w 0x1bde2158b5d077e 0x1254393c42b0965 0x5e60bc84311292 0x252454a8ae11325)))) (q (q (q (w 0x12562b186c10042 0x234c581853f1195 0x25241c980cd092a 0x9944d344958042) (w 0xf9462987390b42 0x1d3c4c983f707ba 0xe3c1ca8a8f0e7e 0x125454a80211292)) (q (w 0x5e461685630d82 0xe4c17588e4892b 0x844a48179072a 0xe0c51088e085d7) (w 0x92462982eb0a4e 0x5e41ca8393151e 0x30b404580211292 0x12542b1872d07ee))) (q (q (w 0x2a541c7839306e2 0x5e4010894908be 0xbac03d82e285d7 0xe2c53b8b7e85d7) (w 0xbac54a89490042 0x2cac50c449582f2 0x2c0c46388cb0446 0x2a3c24a88d3102a)) (q (w 0x25240bc839306e2 0x29da24ac2eb0042 0x125433984b30eee 0x2a544a480210716) (w 0x28c2175c2eb02f2 0xa6c56b879515f2 0x224c4cc89490706 0xe2c10e824d10b6))))) (q (q (q (q (w 0x2b6c44e8a8f132e 0x264c1ca87490726 0x216c4a481791332 0x228c6168021049a) (w 0x19fa14dc24d05d6 0xdc449a42eb8152 0xb9c5a644958042 0x10ac68a83dd07ca)) (q (w 0x2a5468a89930966 0x5e40108393071e 0xb9e4a4829b0856 0xa5c10d82650eb5) (w 0x29ac37986791212 0x841b885fd0bf2 0x35f44a446f3833e 0x67c06389748e5b))) (q (q (w 0x216c3968795185a 0xe543a4829b1332 0x25240bc839315b6 0xb9c449889d0042) (w 0x2a0419b4179849a 0x252447483c31a2e 0x29c2126c1790042 0x844a4839d1502)) (q (w 0xb9e04186808537 0x268214dc29b0156 0xa6c1cecb45095a 0xa6e0bc80211292) (w 0xa6c396c0ad1061 0x2ac340429b82f2 0x237c1c1877e8f9f 0x67c3a047f38eae)))) (q (q (q (w 0x1c445068a6b1213 0xdc42fc85a90ba2 0x16a447045f98042 0x1fcc29384590706) (w 0xb8c1248c530faa 0x11e423e81a900f6 0x84547894908be 0x93414d856b02f2)) (q (w 0x87403d87f28a4f 0x1f56547881d11ce 0x17e64a48b2b0bf1 0x19ce54786730491) (w 0x20ec33985f91069 0xef40d487d5015a 0x844a48527066e 0xe7414d824d02f2))) (q (q (w 0x9360bc80211292 0x1f8214dc0ab0d61 0x93461643378106 0xa941288964849b) (w 0x20c35e439d854e 0x9360bc824d0156 0x25241c78a951501 0x29dc1db45278042)) (q (w 0x844a4838b152a 0x1fda1dbc24d02f2 0x230c25d84950ace 0x1d3c0368b910ac6) (w 0x234c40a88c71196 0x134c07984d901ee 0xe4c1ca83b701f2 0x845478949049a))))))) (q (q (q (q (q (q (w 0x23a4182424d82f2 0x2d1468a80211502 0x12cc1dbc9490856 0x5e44a4824d0856) (w 0xfae13283ea849b 0x6a45638495985a 0x255c30f8abb159a 0x93424b8ac508f2)) (q (w 0x117c0bc894908fa 0xb422fcc02106e2 0x1a3a339c8cb10ea 0x444388013092a) (w 0x11f422f8371001a 0xe4c1c78673072a 0x25240bc84790bf2 0x1e723eac02106aa))) (q (q (w 0x2624463874f092a 0x11f422f83710faa 0xe4c1c78673072a 0x25240bc84790bf2) (w 0x5e224ac02106aa 0x20da2fcc24d15a2 0x17e41c98179015a 0x1bca3a7c0211292)) (q (w 0x1bce39b875b018e 0x28437983830e81 0x20d40108949072a 0x5e42fc874f043a) (w 0x1cfc1c187628de7 0xc9412486f31032 0x17e41ca8a8f011e 0x1bce3a780211292)))) (q (q (q (w 0x1f561928a3b0705 0x2dfc03b8437157d 0xe3c1c5849502f2 0x1bcc4a480210bf2) (w 0x10de24a81791342 0x1d3c3c0808f0fa9 0x1d644708a8f103e 0x25242fc8395086e)) (q (w 0x10dc3f080770042 0x5e405681790156 0x9361268ace886f 0x4c4d8821b0705) (w 0x4443888750ed6 0xe542938a97001a 0x2a3c125824d0726 0x252421b81790042))) (q (q (w 0xadc50e424d850e 0x2844c343838572 0x2b41268c2c8a4f 0x1254259417982f2) (w 0x25240bc8437087e 0xf946eb82e882f3 0x5e4179848907ba 0x841aa8949095a)) (q (w 0x19f2126c4311686 0x1d1c2ae80cd0a7e 0x9341fb839f086f 0x2a840bc80211292) (w 0x157448144959686 0x2b345638c531052 0x2a0455d81a911d2 0x11e417181790042))))) (q (q (q (q (w 0x255a29fc94908fa 0x17e654782b91452 0x134c26c806d0c3d 0x2a7229fc5f90a7e) (w 0x8454082fd095a 0x30c48942fd9292 0x17e64698caf0f3a 0x1a3c2d480c308b1)) (q (w 0x34008887d10f2 0x14fc56785f905fa 0x11f422f8a8f0492 0x30b44a482e300e2) (w 0x8442d3845885fb 0x23c66785dd064a 0x2b1c0608021060e 0x187c24b8a810352))) (q (q (w 0x11e423e83b712ae 0x12b417182fd00e2 0xb8e010894908be 0xbf617484c31439) (w 0x252421181a9086d 0x2d0c55081790042 0x12cc218808f064a 0x1bc1c343b78d72)) (q (w 0xc9c1998a0514ee 0x26844a4845d0786 0xb8c0388acf02f2 0x20e4132870e80df) (w 0x314c2fe883b0f16 0x28420084230352 0x268401089490966 0x1bc56782e300e2)))) (q (q (q (w 0x3022193ca8f0492 0x234c25984010142 0x2a3c4a48249064e 0x30b4171807100de) (w 0x1c9c4a4406f8eca 0x1be03782e3159e 0x135430f8b810bb9 0x170c26c82cd059e)) (q (w 0x125433a40719292 0x23e047832502f2 0x5e44a48555076d 0x2b455b8aad011e) (w 0xf74174408f80de 0x5e45cc82d10aba 0x12b45a18aa10862 0xb8e01083551292))) (q (q (w 0xd5c5f081530ced 0x25242118a771266 0x2a8421881790042 0x1bc1718b7f1686) (w 0x23e03780ad011e 0x10ac259809f0499 0x2524047806f0862 0x1a8a0a9c06f015a)) (q (w 0xc142aa862313ce 0x842188b430856 0x5e44a4855d00e2 0x1bc0478153015a) (w 0x1be08088328043 0x86010855f02f1 0x1c6010807b0861 0x2b4567807b0041)))))) (q (q (q (q (q (w 0x860bc855f00e2 0x2002038cd1511a5 0x30c3c5408f98a6 0x8448a41538eca) (w 0x93651d880482f3 0x22b2171c6070529 0x180c47243259c82 0x8402583278c02)) (q (w 0xede301888c870f 0x25fa218c3a71565 0x142462a4437813a 0x125604e8c0c88b3) (w 0x1e4a24bc97716d1 0x10a41fb876d0186 0x220c443883f085a 0x14fe0108aae8a13))) (q (q (w 0x30c3cb45f996d2 0x125c38d45fd8ee2 0x1abc5b4449798aa 0x19d60108dd48c3f) (w 0xfda22cc45914d5 0x1bdc61b467792de 0xb1416384828cfb 0x1ae60de80648d47)) (q (w 0x22e2379c4b90dd1 0x1bde0108883163e 0x1ae61ae83550d71 0x1b52387c519168d) (w 0x845c44727940a 0x8bc2e2895a8e8f 0x1716010837b0d76 0x30d23a7c39f096d)))) (q (q (q (w 0x80a3eac2e907ba 0x2fc207fc22101fe 0x26442ee47f38d52 0x200623f84811a2a) (w 0xc0618088f50b49 0x213a47acd150c45 0x166a481c6030c0e 0xc62488c5dd09d6)) (q (w 0xffa32fc2450cbe 0x24461ee83e51222 0x4562f185650229 0x2bb22a7c0210a9d) (w 0x1cba489c2e907ba 0x1b044da472f8042 0x1ade35b88ba924f 0x22ba499c1a70631))) (q (q (w 0x343249ac88106f6 0x25266a98e110e4a 0x113a4abc317154d 0x21450e444f8042) (w 0x25d6354844e92bf 0x257a4c8cabb096d 0x1ec3b8495f874e 0x26660ca8292932f)) (q (w 0x221c5028431118d 0x345c51684828863 0x23f24d3c2c10586 0x252c55948fd8042) (w 0x2c1c0e88b5093cf 0x286661b848493f7 0x7c450c83dd0dc5 0x1b8c2ab89268dc7))))) (q (q (q (q (w 0x12e44ab46e3890a 0x1c6c1d38a150d06 0x20dc13282ff0e8e 0x209c41a878b1042) (w 0x9242cc42ff93d2 0x2c8c42645998042 0x844f48599109e 0x15bc6cc8dd28b33)) (q (w 0x2132493c0211b86 0x249c41f8a1f963e 0x27a422f890d0b32 0x40c24480850042) (w 0x121437181f10aca 0x168e06185a28b33 0x20c2d180a90d1d 0x24340108a1f0b47))) (q (q (w 0x1664284808513d2 0x121424c85651432 0xbfe22f86e305fe 0x30da0c2c18513f5) (w 0xbfc3608509936a 0x169c33042ff890a 0x2c5c1178ab30dba 0x1ec17f4599862e)) (q (w 0xffc27982e885ff 0xbfc1ee8ae10846 0x2cb217fc48503e2 0x200c330c5ff043a) (w 0x21401088211816 0x10b461b46e38f16 0x208424286e302a6 0x111e1ee84468dc7)))) (q (q (q (w 0x111c4f486e31075 0x7c424282ff0aba 0x249c12482948dc7 0x26d61268cd8924f) (w 0x249c429884f1096 0x27a402385ff0cf2 0x100421680850042 0x12242b08103186e)) (q (w 0x1b8c2aa81f1090a 0x121417f855d088e 0x11c4da492783e2 0x214c427884b010a) (w 0x30dc200842d0b46 0x1b8c493802113d2 0xbfc2ae8555088e 0x198217fc48503e2))) (q (q (w 0x111c0c2880f00a2 0x27a40f885570d82 0x210c3cb88b31056 0x616010848505fe) (w 0x1dc42ab842d0fa9 0x12140f881850186 0x61617f88430f2e 0x265a330c2811a25)) (q (w 0x21402346e38186 0x61419289bb162e 0x99441589e908be 0x8417f88430f2e) (w 0xa043718db4830b 0x155445785610206 0x1e5c4218265030a 0x8424281f105fe)))))))) (q (q (q (q (q (q (q (w 0x156c5dd8b1e830b 0x20d4413882b08be 0x842cc42ff8042 0xa8c0d68734864b) (w 0x2eec0a58987054e 0x200c17f8837064a 0x20d441d86010096 0x61422f882b104e)) (q (w 0x2c942c142ff8042 0x13cc374451f8a3e 0x20c53a44f387fe 0x121461b8c570d06) (w 0xf7421184f28b33 0x1422279c4850b32 0x7c427986c1088e 0x1d9217fc48505fe))) (q (q (w 0x10b466c84f38446 0x15845608bbb0802 0x20cc41b88030042 0x84193804b1076) (w 0x16661118d6c8a13 0x23943be88d71036 0x1b8e01085ff0cce 0x2224405822319b1)) (q (w 0x1ba601088910eda 0x25c17d8cab0bed 0x141428385b50b66 0x246c43587d10f3e) (w 0x372438d8cd90dde 0x1f5601089150e12 0x249e1118d2f0ef1 0x205c39f837f1271)))) (q (q (q (w 0x12e46598927036e 0x840c4898b14da 0x14e412a859c924f 0x1b2c362826d124e) (w 0x1f5410882a70546 0x292212ac04708be 0x95437446c58106 0x1b1420080470dc6)) (q (w 0xd6c2b081030676 0x12c0f88489069e 0x84242842d064e 0x6142aa8509186e) (w 0xbfc2ae84470912 0x210a0c2c1f1090a 0x10ac33e42558c0e 0xbfe0c2848503e2))) (q (q (w 0x2bd43be821b1035 0x1982223c2650cc2 0x244457e450992e6 0xbfc61b842b1a2a) (w 0x12140c2842b03e2 0x1d44080873e830b 0xd1e1a38cc285ff 0x19f641389e71069)) (q (w 0x19f44fd890d0e55 0x27a434183a70ab6 0x155c3608ae108be 0x10ac33b467d8042) (w 0x257c57846779062 0x209c41a83170d82 0x61433b894b105a 0x27c2ad867d0aae))))) (q (q (q (q (w 0x27c4154677830a 0x19de0c286770cfb 0xe9c559808519e9 0x155c3608ae10d06) (w 0x20d43f2883b0c02 0x27c2ad845f104e 0x10ac4c846c5830a 0x120c35c8ac88dc7)) (q (w 0x27c41887e50dc6 0x156c2ab86c115c2 0x19f433b81850d8a 0x2c145f14677830a) (w 0x1b7c38d89570be2 0x98c3568977141a 0x14f418b8747089a 0x329c39346b98042))) (q (q (w 0x152a362c47f0902 0x259c373871b09fe 0xdec29e86e1142a 0x1bcc4ab44ff8042) (w 0xe9c362882d09fe 0x208441b883b0d72 0x117c4188827106a 0x1caa27fc9e909b6)) (q (w 0x27c27f46b98042 0x45227fc1850cee 0x16541fb851305ca 0x10ac40087271a2a) (w 0x2efa08ac47f0902 0x10cc2a740a38146 0x29ac52f86e70e3a 0xc5c0ca837b0a7a)))) (q (q (q (w 0x208441b882d0fca 0x3152172c827106a 0x27c17244338a12 0x13fc2b2845f022a) (w 0x61433e8677030a 0x1f9467a832485cb 0xc9c4138835106e 0x142613880a289ff)) (q (w 0x1f425b8251189d 0x10c4099847f194e 0x11c15282a30a12 0x12c2b284ff04e2) (w 0x1f6010832708be 0x20b43f280b709fd 0x159404f8021064e 0xb9422f867700fa))) (q (q (w 0x6245f9407d830a 0x12c02382a5096e 0x8413888a9194e 0x2dc61185c484a3) (w 0x94445285650fe2 0x20ac45688af1166 0x117c193807d1102 0x841728677030a)) (q (w 0x2edc3928ac880fb 0x354c15282a30266 0x2edc70889d084a3 0x94412f82790c8a) (w 0xdec2b2802b1aa6 0x209c41a8837105a 0x1f408a845f013e 0x1f633b818505ca)))))) (q (q (q (q (q (w 0x20b41b88ca7096d 0x1ab4506854b0ae6 0xc5c29e84fb089a 0x20d441b883b1066) (w 0xc9c22f8831104e 0x1a0c1d3809f0042 0x19dc03e86c115c2 0x4560c2867d030a)) (q (w 0x17c42d3899b0b39 0xe9c22689770e36 0x117c21583f70602 0x251c19242518042) (w 0x117c41080850c06 0x9e641b8827106a 0xa9c172c1a7176d 0x2eec6a9866b0603))) (q (q (w 0x180c40183250296 0x19ac5fd8bb6864b 0x8e438f80b70fca 0x9444168279064a) (w 0x20dc18b853d0c06 0x117c4188827106a 0x45404f80210d82 0x9460c2867700fa)) (q (w 0xd1a0a7c14f01c1 0xa9205dc0870176 0x28e13880a31756 0x14411785a70149) (w 0x117c21583f70176 0x19dc4578603115a 0x1b0449088a90146 0x454128882b00fa)))) (q (q (q (w 0x1a1a052c021030a 0x1aec4ad89bb09fa 0x229c42e8051162e 0x841bd853d0c06) (w 0x120c452833b0176 0x161422f80a3014a 0x22a42e18ae1030a 0x19dc45788ad1102)) (q (w 0x94441589211156 0x15a403e86c1022a 0x1584028c67700fa 0x8746b6883280fb) (w 0x15744c589711042 0x20ec30087e500a2 0x200c010807d1296 0x1d3c67b40a3810a))) (q (q (w 0x20c40c28ca707ee 0xbf2052c7e5104e 0x34d205dc3dd07c2 0x24e41428413031a) (w 0x155441b837b0d76 0x124405d84830676 0x259c373870914da 0x33d44a089151316)) (q (w 0x20b441980b71006 0x28c05286a30aba 0x20ec300807d0fca 0x1ec4413882f1046) (w 0x27c010805108be 0xf84174407d830a 0xf9468d40a387ba 0xe7c6c040a587ba))))) (q (q (q (q (w 0x15843f280570e82 0x144413842b1a2a 0x6142158d1507ee 0x1f60c2807d013e) (w 0x2ee46b81011035 0x1aec58b84010fe5 0x18142aa88371776 0x117c4138803105a)) (q (w 0x158403e86a30aba 0x36ba028c02100a2 0x27c028407d8c0a 0xf9447a4051830a) (w 0x1460428050822b 0x146028867d0309 0x18320c2c0211315 0x2a9455c42518042))) (q (q (w 0xbf6319804284f3 0x250a192c03f1985 0x269c02843478042 0xfbe01083ee80a3) (w 0x1292218c0210951 0x8422844838042 0x1136010844c88a3 0x128a248c021094d)) (q (w 0x841f944a38042 0xfd601083f487e7 0x114a1f8c02107e1 0x841b444538042) (w 0x129601089f686d3 0x121a253c02115d5 0x8457444878042 0x13fe0108b368953)))) (q (q (q (w 0x17fa284c0211235 0x8458b45138042 0x165601089408a9f 0x2ee22e2c0210d35) (w 0x8434545ff8042 0x6e010801a8c1b 0x256a319c021123d 0x8449546778042)) (q (w 0x1a2e0108be68cfb 0x289a34dc0211679 0x8449746a38042 0x1b160108b1c8d5b) (w 0x3352370c0211635 0x8468f46e38042 0x1bce01087288dd3 0x2a6a37ec0210df9))) (q (q (w 0x840f1471f8042 0x1c9e0108e0083c7 0x36d2394c0211b31 0x8405b472b8042) (w 0x124e0108492816f 0x8ba3eac02119b1 0x84612422f8042 0x2e601080b88fe3)) (q (w 0x300a3f9c021170d 0x8437748018042 0x21760108b188ddf 0x285a277c02109dd) (w 0x8402549118042 0x9e01080268097 0x283a48ac02114c5 0x84245491b8042))))))) (q (q (q (q (q (q (w 0x436010810c8917 0x15c248fc0211b75 0x8449c45718042 0x860108654924f) (w 0x16f2094c5190251 0x7401a45bd8482 0x110425b80670876 0x33ec0de83a319f2)) (q (w 0x19562ac855b0ffe 0x146412287150251 0xcf42ef471581e2 0x195430388509257) (w 0x1aae15c86aa8cab 0x2102497cb2f07e5 0xfb455d49398c0e 0xfb62ac84b50746))) (q (q (w 0x18962fd862507e1 0x40a4a0c6071095 0x10ec355855b07da 0x250e0e68e2287db) (w 0x20f2424c6071091 0x160415349478c0e 0x13645eb8947096a 0x37ba1f6c3ed0bb2)) (q (w 0x12ca2c0cb6b0b76 0x181c41f43ed87da 0x19545d683ec92b7 0x6d40dd8dee87db) (w 0x17542c18607122e 0x156c5b5801b0b76 0x21242fd8559177a 0x29e41ad8655086a)))) (q (q (q (w 0xfb44248947096e 0x262e2ad801a92bf 0x2b824afca7b12bd 0x2aec19585550d82) (w 0x251c1f6865512be 0x15442c1432b9092 0x25ba4afc0ef0266 0xcac4c8ca810876)) (q (w 0xcae1f689471092 0x6cc0568c6f0705 0x4a468a8a8101f6 0x36c461a49979aa2) (w 0x2b844cb80510b02 0x4a44b78559177a 0x19541f6832b1a2a 0x17643658dee8b03))) (q (q (w 0x33e45b584d90b76 0x10d432a832b177a 0x293a4cbc5810856 0x16942dd85d90d96) (w 0x10ec2d882b70d56 0x7043128c448bb3 0x160c1088239074e 0x282c50288990b3a)) (q (w 0x3e426c84d509ae 0x265c5de8cf90bb2 0x1604200842b095a 0xfb632a83ed0656) (w 0x221c2c181bd1a15 0x160a2c0c4d509ae 0x1b2c15285db02e6 0x15fc49545d98366))))) (q (q (q (q (w 0x3ec1208aa30546 0x12b42c085b10bb2 0x161438a85590876 0x17ec2ad801b07da) (w 0x27842be84b681f7 0xfb42c280fb1a2a 0x15f44a98c5881f7 0x34543fe84af0596)) (q (w 0x16064d085550ab2 0x10ac1a082cd17d1 0x155407d8581086a 0x3ee1f685850ab2) (w 0x9041a0c6031bc9 0x106c34245b1848a 0x30842f045d9882a 0x5ac5c846258466))) (q (q (w 0x8e432b815b054e 0x12441a485768cab 0xd261c086b30dce 0x178c2f085170c71) (w 0xdcc23184908c73 0x18743ef81e488c7 0x49c5e641e59a4e 0x1ff604e867e8e2b)) (q (w 0x102c2ca89670945 0x1dc33f492b8c16 0x265e04f883892a7 0x254c4cdc0a91071) (w 0x1e94062877f1343 0x4bc22849a7932e 0xa9c2aa895e936b 0x11c41c49e78372)))) (q (q (q (w 0x27ee2ae88f493ef 0x1b9c38d845911be 0xdc463489f702f2 0x117c2b5839f0732) (w 0x21e40d484b307ca 0x265c3d280c10eae 0x269c45e88cf0efe 0x107c07f8096940b)) (q (w 0x323424985cf0ae6 0x15ac3ee887711b2 0x144c33388e70446 0x3fe0bc87090dce) (w 0xfc416a82dd1369 0x157407f457387e6 0x1b9c38d845911be 0x12c40e89f702f2))) (q (q (w 0xdc4259845f140a 0x3fe4d388bd0efe 0xe7412f80ad11ed 0x27942bb8189054a) (w 0x1c6c28385050b6a 0x5e437785090dce 0x27dc4cb87dd10ee 0x1dfc025881d0446)) (q (w 0x3fc200843511ce 0x233c1b881a9079a 0x1d5c4d388bd10f2 0x1dfc4cb87a50182) (w 0xbec1ba857681ff 0x9a415280e70312 0x16cc4f285f704be 0x1c6c28385050b6a)))))) (q (q (q (q (q (w 0x5e437785090dce 0x12c40e89f70446 0x1f7443b88cd11ce 0xa8c136883884d3) (w 0x1abc2b948f78482 0x19544fb8595165e 0x228423d88b111ee 0x117c134842b14f2)) (q (w 0x3fc25b84b50802 0x1f744668879119e 0x3043ab89a7117a 0x223c4cb877f0f4a) (w 0x1f542b188d881ff 0x12c40e89f70446 0x2e0c200877f11ce 0x3fc1ca81ab0dda))) (q (q (w 0x22f443c88cf0c06 0x1e940608757134e 0x279a07fc77f132e 0x2e42134c2a70276) (w 0x2ed45518269172e 0x238c0de83a31b0a 0x1e94060875701fe 0x269c45e877f132e)) (q (w 0x108603b842081ff 0x1c6a07fc9a101fd 0x1e1425a457382f2 0x14f40bc83710e36) (w 0x265c3d246558de6 0x23de0bc86708f0b 0x26843bf80c30f09 0x1caa07fc0ff10a2)))) (q (q (q (w 0x6a4032472b8502 0x265e12f88fc8f0b 0x18724d3c2650cc1 0x4743ef49b582c2) (w 0x249208ec299052a 0x26bc54249258102 0x20824d7cccd0b52 0x24964108925008e)) (q (w 0x1fea4f2c5a91509 0x5123fdc36f0abe 0x1ae20afc15f03be 0xec422941df8762) (w 0x1a7e34f83f493cf 0xeba502c5551205 0x10041f785590aae 0x10ac49c83b10c0e))) (q (q (w 0x275c4f489030656 0xc5c2ac883e941f 0x283c34e86a9089a 0x251c53c839714a2) (w 0x2814303884d1092 0xcac21589390762 0x28164eb89e91206 0x10ec5028a6104a9)) (q (w 0x21244a38a79072e 0xe5e4eb89e91206 0xcd2502c5591205 0x181c4264335869e) (w 0xec429a8c16869f 0x12bc2d3825506e2 0x21244f085dd0b02 0x256c16d83970b0a))))) (q (q (q (q (w 0x250425d8939140a 0xcac2aa834f0aae 0x14d64eb89e91206 0x117c54086d304a9) (w 0x14d427c857d095e 0x2e944a0834f0976 0x28144ad85570aaa 0x161442489471272)) (q (w 0x275c4f489030656 0x2dbc0514255872e 0x251c1c98abb14e2 0x161412a8ba51092) (w 0x27a41cb89d70656 0xe5c4eb84b71206 0xcae5f5820a84ab 0x1132124c2490499))) (q (q (w 0x6a425a424d88be 0xe5e4ba869c869f 0x177229acb4510b5 0x4a2c0c937184e) (w 0x5e45e846078022 0x21261d8844e8da7 0xa52481c3b107e9 0x243400d493791ee)) (q (w 0x24e60668914921b 0x1b9a4a0c211068d 0x256e2bc894782f2 0x20fa4bac1951499) (w 0x67c2bb49d79bbe 0x281623686fc93d3 0x144a507cb2f07e9 0x15cc2f94a178cce)))) (q (q (q (w 0x287e0ca86d29433 0x1bd22c8c5910a9d 0x2a459a46f5883e 0x2272510c2871886) (w 0x17742ae84f90cee 0x228437088a30c46 0xf9422f8899014a 0x6a052c265113e)) (q (w 0x227c0ca86238ac2 0x8442f289b6944f 0x19e42bc829309f2 0x289c2e28513141a) (w 0x994143889f0c06 0x17942b983148bcb 0x1e5422f8a21014a 0x180c16883e507ee))) (q (q (w 0xb1c44c885b113e 0x2961b883e10596 0x22541d182691b09 0x1e54121876f018a) (w 0x2a8c15382710cb2 0x20a40de8dfb176a 0x1796054896284d3 0x289e4148a2180ee)) (q (w 0x1dba516c09f1051 0x1e54517c0c3144e 0x9a61348841145a 0x37ec32b89050cb1) (w 0xf344ed49059052 0x241c16885c506e2 0x21643e0885b05e6 0x2b0c45186091132))))))))) (q (q (q (q (q (q (q (q (w 0x7640238269113e 0x90411f8aa30312 0x9b405689050546 0x9a6414809f1052) (w 0x9a444a80c51a71 0x9b4151823f0ede 0x13c03042699052 0x31444a8ac30152)) (q (w 0x90c09c87950ede 0xc6415282a704e2 0x37ec1348659036e 0x28bc420404f9052) (w 0x28b43ca404f809e 0x1712027c04f0273 0x30409c4243950e 0x13c3a480770ede))) (q (q (w 0x248a027c8290bca 0x120a09ccc3f07ee 0x9d4139426988ca 0x9d60f7873284e7) (w 0x86c2f1843f0edd 0x9046f445e58422 0x13de16984f68e67 0x2416136826f0cb1)) (q (w 0x5524edc6df0b89 0x3d412e803f0aca 0x20a449084c3039e 0x130c27482748987) (w 0x1522261c8291242 0xc542f9821308ea 0x19e438d819d15ea 0x1e54289817911fa)))) (q (q (q (w 0x1964139853d02b2 0x161402787c1112e 0x227412f85c30ad6 0x3bc13782551082) (w 0x1526395884088eb 0x286629e86031431 0x9142ef8a2f8b4e 0x196428a854904be)) (q (w 0x1fbc2ae889d08ea 0x13c12f85651616 0x11d62618829101a 0xe1429e826303c9) (w 0x22542008431094e 0x1c6c10885e50bc6 0x5e436986790d66 0x157444e872b0a26))) (q (q (w 0x21643e08897032a 0x145628a811b009e 0x14542a4c5650035 0x203412a8c431082) (w 0x28c62b1887e8a2b 0x6dc44e87490dd2 0xa84585855d0312 0x11d428a82450aca)) (q (w 0x1ba46fd87488a2b 0x1a4c51dc56310fe 0x11d444e8b0b1052 0x157426185150cb2) (w 0x15d436c850c88eb 0x98450682190c3a 0x1bcc39585c50da6 0x157444e853d032a))))) (q (q (q (q (w 0x1fbc23a82551082 0x13c3e088971616 0x5642e184db101a 0x159426185150cb2) (w 0x1bcc1bd8a3082b3 0x6dc3fa865888eb 0x28ec5b982a50546 0x294462a44c3913a)) (q (w 0x1ba43a484c304be 0x11d444a856310fe 0x944379884106e2 0x18240bc871b009e) (w 0xd3c3a44475913a 0x26942b287ef032e 0x9c43ca846d1126 0x117c2b1889910b6))) (q (q (w 0x143669588408987 0x13c12f8c550986 0x5e438d85130cf2 0x228c23a889d0c12) (w 0x130e414880d02b2 0xa9442081950a91 0x11d40c484c30a2b 0x20a440681591146)) (q (w 0x14560c485148987 0x145412f8d370a19 0x1c6c23a84c3112a 0x13c28981790cf2) (w 0x228c3048829101a 0x2c2a0acc89d02b2 0x5662ae81590aca 0x11d658989050545)))) (q (q (q (w 0x1242261c9a90edd 0xbf4289450d9c0a 0x1dc3b7860308da 0x258c12f811b1126) (w 0x2e6c05480ad0f2a 0x1d24029809f0546 0x21643e0889708ea 0x130a17ec7ef0ad6)) (q (w 0x21040ca804f1442 0x2c2c41482fd04aa 0xbf63f7880d0202 0x12a44db8b9d1c41) (w 0x22840bc871b1146 0x337423a8b9a8987 0x10fc3ca84471082 0x117c20084c31b02))) (q (q (w 0x216c41484b5096e 0x19e43f78899009e 0x2272223cb0b0a26 0x1d240cb86f30abe) (w 0x1dba261c371072a 0x210457b80a51abe 0x15c3a484750352 0x20a422384c310fe)) (q (w 0x2264406804f10b6 0x56428986790ad6 0x1fbc58582fd1136 0x1a8c6a440a58c06) (w 0x1fbc0278195134e 0x11943d442fd8c1e 0x1d246a78d38888f 0x19e417e884108ea)))))) (q (q (q (q (q (w 0x29444a860f0a26 0x2c2c406804f1052 0x1e5410d8d6a814b 0x130e3088a1e85fb) (w 0x353228aca1703fd 0x2d64496423f847e 0xa9455c818903b2 0x12a42008b65082e)) (q (w 0x84442c87c10b86 0x2284513876f014a 0x226c0ac85c5141a 0x1fba2a4c6031616) (w 0x28ec44e417782ee 0x9141208ceb029a 0x5dc19585491146 0x2034080889b02b2))) (q (q (w 0x2943f78b0b1132 0x179c289414d9052 0x2c2c195c80d02ef 0x53430180a50422) (w 0x2d9420f8288829b 0x29b448087d50802 0x180c2e28a0d030a 0x17cc1e986f08513)) (q (w 0x326c71084a90386 0xa2444d81591142 0x5e4333871b03fe 0x203442c87c10a26) (w 0x180c10887ef1616 0xc64451811b04be 0x8fc3b7829d120a 0x294414814d04de)))) (q (q (q (w 0x10042598b648387 0x228437084a908be 0x70c080889b02b2 0x241418c823f1146) (w 0x53412f829d04de 0x1fbc585880d1052 0x21020a6c0a50422 0x844301814d143e)) (q (w 0x13c58587ef014a 0x20341088176814b 0x10c20a6cc4304aa 0x10fc44a81c386f6) (w 0x225211fc04f0802 0x152c11783711802 0x178c2d384f90cee 0x1acc373823f0bc2))) (q (q (w 0x158443f889d02f2 0x26dc10d876f0ace 0x294406814d02ee 0x5364208c4304aa) (w 0x1e520bbc5610149 0xa26449823f814e 0xa8a2a4c46708a1 0x84415381751382)) (q (w 0x5360a680a50656 0x532195c0471051 0x5364148603008e 0x2b9c4d2870d05a1) (w 0x1ba443f454b8dda 0xa942b387490312 0x5dc195889d16e6 0x270418c45e7814a))))) (q (q (q (q (w 0x179c48280a502ea 0x66c11b46939052 0x1d2427d87b30cee 0x224c0ac854b1136) (w 0x117c2368c9b0b6a 0x31542f9817f112a 0x5e4506871b1a6e 0x1a4c451832b0b8a)) (q (w 0x1e5408d86030a7a 0x179c12f8271120a 0x1f0444b8177113a 0x20a444c885910b6) (w 0xc5422f8d5e82b3 0xc520bbc89910b6 0x1a6a0bfc79508e6 0x106c218419b8a1a))) (q (q (w 0x6640cd81e5070a 0x86c351811d033a 0x5fc29e8d230ede 0x13c42c87c1112e) (w 0x9540a6856b101a 0x148c0ac88411886 0x47638d86b30ce2 0x86c0a6caf51a71)) (q (w 0x20a4406804f0ede 0x5fe0ac88411886 0x21042b58d2302ed 0x19c4291817f02b2) (w 0x5de08e88950e36 0x9941b88d810f29 0xa6414b8a6b136e 0x216c0bb8749033e)))) (q (q (q (w 0x310c12a8899009e 0x1b9c33881591082 0x9540bc811d112a 0x227208ec1591886) (w 0x296052811d0ac2 0x227a08ec1250a15 0x1652092c0a50ab6 0x88c28441598d2e)) (q (w 0xa6413282fc82ef 0x5fe406804f052e 0x1cbc23284730511 0x13c41483a3112a) (w 0xdc458580a5113e 0x35ba0cdcd89024a 0x1fbc052889f00ae 0x5e438441e5824a))) (q (q (w 0xa265368184846f 0xbf6450889d18c6 0xc56515855106a1 0xc5407a81730415) (w 0x14a409f83171126 0x21fc414853b0a56 0x226c44e84bb0ab2 0x171436f88a10aae)) (q (w 0x2c2c052889f0aaa 0x5fc4204315824a 0xc542c1818903ca 0xbf427c855910fe) (w 0x20343f785571136 0x227c2aa81790ce2 0x66c0928b0b014a 0x29444f855910fe))))))) (q (q (q (q (q (q (w 0x35a20bfc1250fde 0x228c5d18cf9120a 0x5fc0cdc2550c02 0x5fe052889f1052) (w 0x24da0f2c3170485 0x66c0278519136e 0x210441480a5113e 0x13c47b8af48487)) (q (w 0x1fcc44a42fd8336 0x17843b78401087e 0x203402789b70436 0x20a4052889f0336) (w 0x147c12143159082 0x29444f85190a36 0x9cc18a87948487 0x7fc1088243120a))) (q (q (w 0x144c0e086b30cce 0x1fbc2ce810102f2 0x15fc2be889b1616 0x155c2ad8bbd0af6) (w 0x227c0cd817f101a 0x90e12f8829014a 0x1d246c28a731129 0x1c6c2fa845f00ae)) (q (w 0x9ce2ac887f02f2 0x20a4052889f0336 0x262c12185a704be 0x20a402380a5113e) (w 0x227a1a8c2a50487 0xcac41480a505fa 0x20a404f87951082 0xd461a882fd936e)))) (q (q (q (w 0xa2625c828909c5 0x142e0528555113d 0x178418a823f0fb5 0x7040ff82111622) (w 0xcac406859d0b36 0x5fc41489210cb2 0x8fe052889f0a32 0x351a139c28b04e5)) (q (w 0x1dbc139829704ca 0x66c406804f0436 0x2941958829113e 0x175c5888841029a) (w 0x1964333823f0b4e 0x248428986710d66 0x40428586c102f2 0x66c0bf880d009e))) (q (q (w 0x144428c832b1052 0x2941a889eb113e 0xcac052889f1316 0x9740a886c0829b) (w 0x5460d281cf1242 0x34e20d2c2891241 0x210447e823f84ca 0x4040d286590366)) (q (w 0x14444f581510fde 0x66c0bf880d009e 0xcac12184f91052 0x227c0a681370312) (w 0x40438f41a5814a 0x73c12e813f1b0e 0xbf40d982738cb2 0x227c0cd817f101a))))) (q (q (q (q (w 0xcac1218829014a 0x6940a681370312 0x21044db86d28487 0x694121801b035e) (w 0x13c195814d0312 0x20a4052889f0336 0x69612888a2829b 0x21040c48c43132d)) (q (w 0x6bc414804f0336 0x692121c0a5113e 0x21042b2824302a2 0x227c406804f035e) (w 0x624414817f014a 0x6cc482827282a3 0x66c0bf880d0372 0x62441480a5113e))) (q (q (w 0x6960a887ef1616 0x210411f804f11f9 0x6240a88b0b034a 0x20a4052889f0336) (w 0x696232872e82a3 0x28843b7821b0a29 0x20a408082830336 0x70440680a5113e)) (q (w 0x90e1088474847f 0x144c33387b703fd 0x544052889f0336 0x70440681010506) (w 0x8fe414823f1082 0x144a139c5591af5 0x20a4052889f0336 0x19d2144c80d0506)))) (q (q (q (w 0x8444db85e30802 0x28b43ca847315ea 0xa0c0a6804f1082 0xbf61448679101a) (w 0x40414182430405 0x1d22121c829101a 0x199c17e824304e6 0x90e052889f0512)) (q (w 0x153c236825f0df9 0x224c04f8795054a 0xd3a139c19b015a 0x16742d386c508be) (w 0x160c5de853b15e6 0x66c44c885b0746 0xa0c11f8243112a 0x5fc0a68151101a))) (q (q (w 0xa2641480a5113e 0x2ef42e085e51229 0x21041448749009e 0x8fc121889504e6) (w 0x29444f819b02fe 0xa0c0a8814d1052 0x37d44bc414d901a 0x73c07a8555177a)) (q (w 0x29444f814d02a3 0x361c0ba882902fe 0x1fba052c0a5113e 0x246a052c0a5024a) (w 0xc5c229412593f2 0x203c40588190762 0x5fe54084b2829b 0x1a120cdc0471005)))))) (q (q (q (q (q (w 0x205a0e7c4030812 0x8fe40f86091496 0x1a120acc1590fa5 0x37b2121c37906ea) (w 0x9ce15282a30266 0xa2630284730e5d 0xb6c17ec92f0b29 0x1f4c4f184a2862b)) (q (w 0xd462d486c48657 0x18dc229c7fb0969 0x114a23ac563096e 0x114e25b847507f6) (w 0x232c43a8d81064d 0x142e365825488eb 0x2952286c08111e1 0x61418a8a6d0802))) (q (q (w 0x31c2288c2db0976 0x11b43d0451583ea 0x146e4ed852e8a33 0x14ae41d821d1041) (w 0x5f229dc1730aa1 0x3c1534551832a 0x21ba2bdc23902b6 0x14a615682b10a52)) (q (w 0x239a2bec30b0a39 0x180c30088e307da 0x17960cf8b3a8aff 0x1ac22f3c4fb1511) (w 0x7ee2b0856503f6 0xa8231bc37b0de5 0x20f40098257197e 0x1af44a680c30182)))) (q (q (q (w 0x1af612b82a28d27 0x25fc50081950949 0x27c34786930d7a 0x1a4e5ab89bd0412) (w 0x1442378c6bd04a9 0x1ac45d482551402 0x21d42ab85550cf6 0x2cd44a682090d26)) (q (w 0x2802288c1d10cfe 0x164c51b854f0d7a 0x1bc44e981c10762 0x157c33d86b10976) (w 0x82428888570ac6 0x2cd44a681d10cfe 0xec434f85928413 0x19ec16d80ad12f6))) (q (q (w 0x2cd40e0856503f6 0x74433f85670f7e 0x280c45b41fb8412 0xa5c4b98d708413) (w 0x1a4e20687368a23 0x240a34fc19514d5 0x2040fd46bd85b6 0x1bc6140892483f7)) (q (w 0x16520fdc0a903f5 0x22ea37ec2550de2 0x2e444047b79c7a 0x1f065c688448173) (w 0x1f4e4cf8c8b1175 0x12600480491809 0xa9a3f7c2650e71 0xdec60d47f5835a))))) (q (q (q (q (w 0x2a2c6df47fb8f6e 0x3552406c5c30472 0xbdc38a48959a2a 0x16ec1d08ae28e2b) (w 0x10341f943a1839a 0x23de0fc8046913f 0x240e2b381f91a31 0xa0c48180470fc9)) (q (w 0x1c4c3f2490383f2 0x2a4a482c9030fc6 0x9d408b8df709e2 0x261c0788d8d0f56) (w 0x209c4c0809d0082 0x2fdc0ad82a7001e 0x17ec02582390102 0x66c37885fb016e))) (q (q (w 0x66a007c903120a 0x159c00741179206 0x20405487be801f 0x3e08b800f104e) (w 0x31c208bc3fb16d9 0x222c10689d9145e 0xa8412f81690ac2 0x12c11c800f0342)) (q (w 0x38ac677420d911a 0x12c11c810718e2 0x159428e420d841a 0x7b42ef830b07f7) (w 0x282c0d38baf0c4a 0x12c4ec88570472 0x12c11c820d054e 0x2c54153420d8ace)))) (q (q (q (w 0x8c02582390ac6 0x56c4a18e1e89e3 0x170c15381b70362 0x12c481c9d90472) (w 0x24be05b882c920b 0x112c43a853d10e1 0x17d42f9845f096a 0x177c2d3892f0ae6)) (q (w 0x197c12f81370abe 0x24140ad82a71736 0x12c11c8a0b09e2 0x5ac71144f18036) (w 0x56c153865703d6 0x209a0f5c2390b86 0x836007820d09e2 0x1fd415385630639))) (q (q (w 0x7ac10683b70472 0x11d20f5c20d064e 0xedc30188751326 0x1f432f8987086a) (w 0x8d407980f1041a 0x83211ac20d064e 0x8e4285431d864e 0x2e6c28a8d8c88eb)) (q (w 0x8e423a8de502b6 0xc7411a81eb041a 0x2764185813083d7 0x4c60e68d510e66) (w 0x736106860303d5 0x7ae1188d8d0545 0x732106c6011929 0x27b402542318ab2)))))))) (q (q (q (q (q (q (w 0xc763008890846b 0x6cc67744758096 0x25b40ad82a70f56 0x8c40e684750472) (w 0x8c60d782a6839b 0xe1a23ac1fb13b1 0x7321c3c1cd0af6 0x180437544f18af6)) (q (w 0x2e8c1068c9f0a2b 0xe1c0e6804b12da 0x2146e541cd89e2 0x74405480ad0102) (w 0xe1e50f88e283a3 0x83a278c40b0905 0x42c11d81fb83f6 0x15ce2118b808477))) (q (q (w 0x1fca0a8c55b02a1 0x24644de46eb8c0a 0x198630886608fe7 0x9522d8c5b104a9) (w 0xa0c49e40fb81f6 0x9a63028268920b 0x9a0e1c60f0385 0x181424540278c16)) (q (w 0x182e30889a68917 0xd2248cc60113c9 0xa042a843498c1e 0x12607780488aa3) (w 0xba2077c57b1205 0x34544f042e9968a 0x24f65a28c269207 0x2bf2324c649001d)))) (q (q (q (w 0x180c3a3496d858e 0x28e16380a28e8f 0x257a219c6030865 0x18044d7413b8276) (w 0x18e615b863892bf 0x8ba08ec4cd0239 0x181442e422f8c06 0x249e304892690bb)) (q (w 0x14421dac2af0769 0xa046e745118c26 0x1fc630787f092e7 0x2f122b8c6130ae1) (w 0x2d1448946139a2a 0x184630889749227 0xa12249c6010925 0x45c0d542858c02))) (q (q (w 0xe541b78563004a 0xa1c12a829692eb 0x45e0128116852f 0x9a2d8c5b1064d) (w 0x145412a40278b86 0x1f5630487d48a2b 0x28a4b6c2cf12d9 0x18041a840a38586)) (q (w 0x183e307891e86a3 0x124a140c2810c21 0x18043ac44938b86 0x2a8c0b8820c8c23) (w 0xe8c0de8bb500ca 0x8d611a83270cae 0x262a48fc0570c21 0x17ec0e6861100ae))))) (q (q (q (q (w 0x12e0258327046a 0x7ea11ac6011075 0x2034025499781fa 0x18c1ae834e901b) (w 0x10d45cd8c4f003e 0x2bec6348c710616 0x3c40f581f504ea 0x142c03e898712d6)) (q (w 0x21d42bd815b054e 0x170c54580b30c06 0x1e8a078c04b0472 0x203437289a58c06) (w 0x8e4153850b0256 0x112095c0f10096 0x2fec00d80458c06 0x4ac07785fb039a))) (q (q (w 0x142c406412b8096 0x3c44d286e50256 0x2aaa078c04b0472 0x2b646278a7906ba) (w 0x170c5458825069e 0x9d4185857b12d6 0x20340fa8afb086a 0x56c11c82a702d6)) (q (w 0x1e1c6388b9b0096 0x5ac40681eb03ea 0x12c0ad8239054e 0x2fec67b87e48257) (w 0x7342bd812b0cae 0x31bc025412b8096 0xc2e2bd804a84eb 0x15ee02582390d95)))) (q (q (q (w 0x170c5a989430d49 0x1f2232bc04b0472 0x2dc2bd86570216 0x2d2c078812b0056) (w 0x2dc430804b0472 0x42e09580f10056 0x218402582391695 0x4ac078802b016e)) (q (w 0x15ec08987c88af7 0x3c401580b70216 0x44e2b0810b8256 0x7b4312857d0bbd) (w 0x159411c8e2f0a66 0x12c23a89d90216 0x15ee5d98aee8a67 0x170c54581131756))) (q (q (w 0x14cc09884750472 0x44e025810b0aca 0x11d602584750af5 0x2c3423a81a10625) (w 0x14cc09881130ac2 0x42c2b2804b0472 0x19ac21289868227 0x12c11c8131101a)) (q (w 0x42c2b28113020e 0x41c71584c4820f 0x12c2b282390f0e 0x3912083c10b0226) (w 0x2c52085c6330512 0x2c9a089c0090306 0x7ac5d7802b016e 0xa9c08989d901de)))))) (q (q (q (q (q (w 0x8e42e18a8b039a 0x4409580f10096 0x3bc0254107820e 0x3bc59381cc81df) (w 0x4ac078802b016e 0xaa05bc1070aca 0x41c05b8111125e 0xae185812b01e2)) (q (w 0x6e440687ab02b5 0xac02582750366 0x18cc63384a68057 0x12442068e188097) (w 0x1c7441640b78862 0x1d94116883a81df 0x41e232822e81e3 0x2392088c52b1005))) (q (q (w 0x44e40d884f043a 0x1e2a095c60f11c9 0x140c08e413184ca 0x56e16d83ee823b) (w 0x39c08f82290531 0x60e15e82fb0d0a 0x6aa0e6c1e11955 0xbcc1ca897518f6)) (q (w 0x8e61d383f083d7 0x9d6427837b107d 0x20da08ac3e10229 0x3942d242bd86f6) (w 0xf0c59c8333129a 0xab4306430b88ba 0xcce1b48313867e 0x206c40b87b3103d)))) (q (q (q (w 0x10c41bb8d26867f 0xbd40b143958906 0xf0e1f3809a82c7 0x2d9c6268a771a79) (w 0x10ac4b08912884b 0x8fe52b823e88bb 0x11d616d84bb0a61 0xc60db803100cd)) (q (w 0x19e12a853f0249 0x4963b8821b1085 0x95414a86610225 0x1e9c356879e852b) (w 0xdfc4f444c58f46 0x14ae0ca85768a07 0x22b444984751155 0xac02345339166))) (q (q (w 0x1e24015878c8af7 0x332a2bec223045a 0x18364278743061e 0x4ae448812b117d) (w 0xe5e1d883970fad 0x2b92312c57d0eb5 0x28543ab8aa70972 0x1d1c38d83a70762)) (q (w 0x1d242ad875512aa 0x6043a0873d010a 0x99423683170de2 0x195e2bd81818e86) (w 0x242330c46d0bf1 0x33e468486a58482 0x184430187551746 0x195e3a086570cc2))))) (q (q (q (w 0x195c0c082550cc1 0x11361d3844c8303 0x1d6c3b980cb0ecd 0x198606187988caf) (w 0x1b9641a84bb1065 0x18ca320c6411031 0xfdc25a471d8816 0x143e36c850e8e7b)) (q (w 0x1a4236ccd971501 0x1194495469184da 0x1eae0158c748f0f 0x14723f2c2650f3d) (w 0x203625b8961060a 0x229c4668ca5112d 0x7ea44bc4d10996 0x2cbc1f841fb8046))) (q (q (w 0xd541ad8582914f 0x357c1ae8af8925f 0x365c0bf4943896e 0x250e4a1806282ff) (w 0x14223f9c0d10fe5 0x25562a280971a5a 0x16cc28483d30be1 0x19c414987df0d0a)) (w 0x15d428281790e36 0x2f8c1790dce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14942159955973048975366),(5,1026919682631073927),(7,639039),(9,79174099320848),(13,11677450286),(15,109962371203209),(16,316941969902793790644325793824),(19,1035928528602734689),(20,381132868086438622484051445136945460682762),(21,1581239),(24,64080743203950998997770385),(33,386577386038278515699307387713842307014662),(34,1080943084063809583),(35,12550848575),(36,792728652374745227),(37,510078449605780451109127045152),(39,14362001441),(40,1094496220117393614),(46,864793941785714721),(51,599233709218279772077454524478),(54,1099011914909573335),(55,1035930172567969831),(56,15369699448),(58,8154433764214355206280),(62,16107962497),(63,8043645193034236928064),(71,702645114417717281),(72,106115422945461),(75,299616854756740847033538379810),(81,1035949424760234190),(82,14362787926),(91,871575679722463423311165128736),(92,846820508149536170097108516951),(93,8855473083357954695207),(94,1035945575462789254),(95,1013422628717961364),(106,9262120995),(111,106663836205190),(112,106664104640646),(113,106115355820211),(114,15234842758),(115,14905419600110310195234),(116,106663970422918),(117,106664238858374),(118,106664775729286),(119,1008911882130751521),(120,1116994972370346041),(125,1121528813467689089),(127,16241279009),(129,1094498417932353582),(130,10846928735012546469894),(131,4280153590688891232318),(132,788223404620783751),(133,529885490529494440686328987680),(134,74962256289190918019350625),(135,873799495061987466),(136,1116998273187889209),(137,9150666030035837517881),(138,9187559539076595622088),(139,15436816583),(140,6715407572583371309190),(142,164715276911536210420766502787198669389858),(143,123616834470152191827386402),(146,8043645190834743615543),(148,1121528812863496361),(149,614090803299794646622169186336),(150,101716571013289),(151,2028466291749516073564784185065478),(152,102265050898493),(156,8892357587951122882713),(157,8892384607350803603625),(158,128103306305670),(162,30225064158939170161885194),(163,262473513392650549699564290058),(165,14429921343),(166,856725237389638863760793460790),(167,873801143792525446),(168,133606837543093),(169,837755302798958625),(170,1053937981860438154),(171,1053944579802652841),(172,316944992623171196288982704190),(173,12618036865563303231567),(175,289710916110942006585965477898),(177,3166841946426044148030950735741819418986151965),(182,918831641232777354),(183,14698365062),(187,38690090862199910749888537),(188,27717009470),(191,68917073739274110926790801),(192,5313144228421560410128),(193,131646793073555944723233504734770078373673784334724770425716621344),(194,28186771518),(205,12214329398),(210,4722803382066648432672),(212,8412728724089973784721),(213,123709555335313),(218,1085495067303846033),(225,12987016787981637378080),(227,1378131176279400466),(228,1378164161628233746),(229,5756068774016036118561),(230,122105197404643204591271965),(231,123314123386405015691821122),(232,16308986039),(233,102266796671155),(234,133053122248883),(235,599232499111769452597506064552),(239,4722884447410435317822),(241,3579064702805150728221),(242,38689611206323248063561770),(245,8412728727388374139025),(248,121510666248348),(253,1121499123901980807),(254,1058469622188753101),(259,56826413437437686773571754),(260,8634112177563386011744),(261,8929070911221921120426),(262,1116991675178483841),(279,522479686363349054),(280,132504104665263),(282,16644522113),(283,25301090366),(284,188030649040983),(285,1121499123834757255),(287,7626800098753644282063944331755574),(289,123314603015258981840576578),(292,1116998272919207993),(293,1121522214183026840),(294,1558366973212639306),(296,544971292731113504),(297,9150458864453045796998),(298,1572993),(308,1585320401255989280),(313,1026926830530494635),(314,8855365002463449587776),(316,614090802156015483349516877968),(320,34155991687204313848209440),(322,62481180615026832144998639187232489519),(324,436893148481060893),(327,114363102445643),(330,53174150463247594541649066376441487392),(331,11806208975238779502624),(333,128657558388842),(340,297140974714950986839901093940),(350,1080966171660525647),(363,123159933321309),(368,136902151209113),(369,11806208975238779568160),(370,7121280980950504038572),(371,131955824869488),(372,8486475169637500305608),(373,133053457416306),(375,616567287988934789903635005634),(376,487304290122605574901487157182466651111458),(377,123709689503900),(381,14942313105852063088706),(382,576509136654090302),(383,8486322008206566809616),(384,7121280983149728620716),(385,2542573545314274923653608200986032597666709510),(386,136905439715529),(389,73450914502215694894686402),(390,977395481838755980),(391,1080969473349263407),(393,454634856505789181738788928763192979030086),(394,4722830402015615115326),(396,136902151110825),(398,136353267327054),(399,9150454355355390771352),(400,1121520015294005401),(402,1094478076094898315),(403,16644964481),(404,12953452605),(405,21269818405431212633721052220078293071),(409,55497419007054343473973257905663180870),(410,995415378242396298),(411,136353871380600),(412,1053962173263995018),(414,134706416558269),(415,911198831170329072692273528880),(416,1080962878159519873),(418,5756005721419746385953),(419,576494840922431538),(420,15200626076826045120544),(421,869298094726357162),(423,8412728728488221622417),(424,544998784078938174),(431,299615645683329272013247643682),(436,1504246261309063238),(449,133603750527158),(451,4908937373992393603212190157234208),(458,8276094666766854454064430677770272),(459,517964540790112343),(461,8892357580805304238225),(462,74960522097089058780184728),(464,9187573047676252905653),(471,8486466157489234174016),(474,2332724718724998253256490438705158),(475,131955220815950),(476,916177787583101432530488442964),(477,14698365111),(481,8154433775209471484040),(482,119861130461395),(483,133055269994707),(484,16242155731),(485,133055538446547),(491,114859759193963849717293088),(493,40380067307745012927016967075641491650),(497,74962366951659658565591218),(501,34156102421720198575005713),(502,1121528813466951794),(503,1540279456911474758),(504,188022394642514),(505,188022394642502),(506,188022327492678),(507,8412728729037172129949),(509,1080992017096761512),(528,68010047175517434285293712),(530,8412728725738234290321),(531,8412692696941886718105),(536,12987084341976047943712),(537,34156102421711951902400544),(539,105563653455936),(540,9187505488733100589209),(544,136902151110809),(545,837753103239094305),(547,12987016787981838704672),(549,75264044999737504878420162),(550,1558361475721683018),(551,190221686366290),(552,190221686366282),(553,15101198543),(556,114861530536284879497953360),(558,616566985831280376638865072328),(561,106390194929469433955590176),(570,886401642377635721902182555727),(577,12987084341976316444704),(578,123160135155868),(579,12987016787981636993041),(581,4280081524298156048416),(582,522470889196339260),(583,7140022261010309280738903891566624),(584,12987084341976316379168),(585,73148867559734886309281848),(586,14429929629),(587,4169446096402129739836),(593,12987084341976316444752),(594,292768063861030941),(595,4722803382616941117472),(596,544998782736515128),(597,1053955572166901807),(600,123709017530457),(606,194620672491619),(607,194621209362531),(608,194621209395299),(609,4169256928722756689952),(610,614090803520930393326292025372),(611,16242229475),(623,1117005966950203439),(630,1053939631262097546),(631,4868288383326301830103629057163326),(632,106390195037559124419862560),(633,837753101695262775),(634,106114617548957),(635,1044962122310926407),(639,4722911452513108901913),(640,75264044999738604926918859),(641,111225898279994890541080593),(644,4722911482202137542712),(645,12349448321),(646,131953946189936),(647,15053083657681976754216),(648,287231408922934068013888307232),(649,28992077886),(650,1116996623987441793),(652,1053928081825964123),(653,4722848421910810181674),(654,1080992019110232232),(655,74962293209714411527741616),(656,122105197422654854925770786),(658,1117015867253014617),(659,986394433749975220),(660,199027308986435),(661,111225898279994890608189487),(662,819754099772031030),(664,13208413754460270772294),(665,59487983428382150590640564383324520527),(666,14497112150),(669,130307833176253),(671,23287824446),(672,8633923006042501169326),(675,517250467720795867750913541548476402827330),(676,1558298803491651613),(677,601709589665870997896386068625),(678,15101239507),(679,27918336062),(680,11142342363015744405542),(681,131957301805228),(695,68010231737541454230691894),(696,299615645240530842604924239904),(697,1013429227600052344),(701,12953542719),(702,702628066148712473),(703,133056007512178),(704,616567892931419408538531381442),(712,4722888963653842223154),(714,28723642430),(715,299615645461891771489036132384),(716,93696215596104448922214425),(721,7932942210597533524001),(725,128106058154153),(728,131953811882113),(731,13724918087124272185396),(734,1121515068766822581),(735,136355885252793),(736,1117026313418735794),(738,28455206974),(739,7708226811946639649682388093968432),(748,123314123386405014953541657),(754,111228886720091576624226321),(755,36574175471412439178207279),(756,9187568541327712329912),(760,11693362447557310902965970623228083159031452336162),(764,4722848418613416288318),(766,8043483061248158343201),(767,1504253408134668358),(771,107212048482320),(773,11806425149669288181789),(774,911196411547415061556221181999),(775,4169401058206027333664),(776,136349106577424),(777,75264561576132710787383496),(778,14351864145614343323654),(779,316947410474810426097557692478),(780,282280554021248159845097685010),(781,14315123789751604543522),(782,15089887040847405711394),(783,1932103070188789839),(784,1026944424864284875),(785,15771090990),(786,702645112874147868),(787,3547439),(788,4564020044366880850873802581278776),(790,15101198425),(792,3514653),(793,4722803380417380991008),(794,3350817),(795,4169446099150103363632),(796,75264524628593670587252920),(797,15200693644017212915800),(798,1540284404713799705),(799,3187043),(800,8634112154473641828406),(802,4169446096401391386672),(803,3350823),(804,36574175471422336863297592),(805,3219763),(807,118761684885575),(808,3481903),(809,106115422920874),(810,68006800228771346648629296),(811,8265006121922442043416),(812,963869287847886934),(814,134706416525492),(815,136903694753961),(816,8264843959344669401113),(819,3547447),(820,3350845),(821,869295894897729693),(822,3285347),(823,9262121061),(825,1080980472493310064),(826,436899747295903776),(827,508965588744929342),(828,3547457),(829,126453099315302),(830,38689869460746876463071270),(831,133050169081970),(832,131950657454192),(833,1117026313418997970),(834,15052993570294320398402),(835,517250467801930458530140274575428035346498),(836,284383374390356128959444418741978210379772631227629602),(837,4722888963654916128830),(838,1121529913046393045),(839,85771169087516),(840,1094480824873951402),(841,5608458770086332391440),(842,6494028618853308776584),(843,3514703),(844,3187027),(845,3579082729848245305369),(847,13577312603837364183087),(849,436884901674221593),(850,136902151200949),(851,7121294495598012334134),(852,3416411),(853,16376553667),(854,4464634545523806371902),(855,3514715),(856,128652122570858),(859,1080992568462647392),(860,576511335945879614),(861,4169401060405654708286),(862,12618090917005437362255),(863,15100256345),(864,15705358563),(865,1859759),(866,576524531226345534),(869,12953518253),(870,35063091988392191936053318),(871,128657491853515),(872,66498742345067553988214924),(873,4722659250934043246624),(874,571997214891525551191091675330),(875,2434166482744992868098160277864488),(876,68917073748282959448973457),(877,100617260679225),(878,3416427),(879,3481963),(880,544998783004950588),(881,73448811158990298909491260),(882,1053968769125081187),(884,4169446089253357748241),(885,1585320401054203933),(886,123709823770769),(887,4722911475605067776056),(888,12885418031),(889,508965587134169136),(890,470970902724739800522338860997953651417094),(891,579423645832091459789945266238),(892,3449203),(894,28724166703),(897,106115490054193),(899,14832812243),(901,74961665921321318558793817),(902,15101296841),(903,1121528812863414441),(905,102816619544622),(906,297137347494756763937762803746),(907,1657386792259428429),(908,436899197540089888),(910,38690090776630969282052128),(911,4722645732437975711782),(912,299615645461891771488432029721),(913,106115490029721),(914,106114483200145),(915,7140022271288023457899419850735648),(916,4464621008333423632416),(917,508942496047685664),(918,1876187),(919,4722803382616404246560),(920,119859250954333),(921,1121529913448865973),(922,73451098852548546215190672),(925,122408203798455938494070850),(926,8412728721890346549405),(930,1013428677374484683),(931,34156102421726247030218812),(935,123709555286161),(943,83572145831960),(962,68917073707736817699266700),(963,4464548965035184619582),(980,12987016787981905813536),(981,12282052672),(983,102816552108086),(985,13577348635934797389872),(987,8855446079355061403737),(989,123159933182045),(991,113258959781966),(992,1008911880117026877),(993,123155839500384),(995,1121530461929537689),(996,123154564431968),(998,222109000089699),(999,131956093272176),(1001,1080987069696835665),(1002,4464621029226359275576),(1003,1540294300586934359),(1005,119861331804371),(1007,15089887047995372142626),(1008,136348703965304),(1010,1035913683047817277),(1013,8412728721890614984857),(1014,111225640025577860217970735),(1015,702640711069573136),(1016,36574175471427284732862526),(1017,824212062485094428),(1018,106115221545105),(1020,106115221594269),(1021,594278926599015239825683587153),(1022,133051444150386),(1024,7140022264638931450027757563289632),(1030,616567288173424751937335189672),(1060,1558308699163549783),(1070,436897546527571997),(1098,9187491977384999534737),(1099,1666464917665529957),(1103,1540284404713701401),(1107,235851150450770),(1140,1094495120404390089),(1141,14429536280),(1142,9187577554575019221164),(1143,196819561537603),(1144,131953945788528),(1145,1026942225639678146),(1146,9187577558973267247304),(1147,12549873719),(1148,2941231),(1149,8966135553199758074039),(1150,4722659250934311682080),(1151,12550455324),(1152,3449209),(1153,1121529363693281496),(1154,11142297321521979711530),(1155,9150598488137800417432),(1156,837748703111946289),(1157,1657386792259280973),(1158,105565331505198),(1159,35063018219417648874618928),(1160,22952984643),(1161,569521335145023207765188395208),(1162,4722659247634904252433),(1163,927847086018789423),(1164,13872496542212252172313),(1165,104580717454789901032243264),(1166,12483346460),(1167,1116971881082773551),(1168,1121529913046163637),(1169,8892357587952868016281),(1170,12885426239),(1171,4464621029225822404656),(1172,3481959),(1173,4464548965584940433470),(1174,7464226349788575595481029014847522),(1175,1085495068377850032),(1176,316949223900415307494430392345),(1177,136902151102633),(1178,8855419053355559501905),(1179,4722659250934311747616),(1180,4722659247634904195089),(1181,8412670175645416308881),(1182,8597218685024632193230),(1183,11806425149669892284448),(1184,833236303968919602),(1185,68917073689722417646280840),(1186,927841582420713489),(1187,24764219454),(1188,9187514482735061278822),(1189,105565599940671),(1190,106664641511558),(1191,6826115059173484216454),(1192,13577348635934796931113),(1193,133051175747698),(1194,37361063016679354952667691480171322662143624806434),(1195,13355951674954057736271),(1196,134706416500947),(1197,4722875446807511941168),(1198,123709018415257),(1199,4464630029828477091865),(1200,132506252411087),(1201,117657006293078),(1202,851282596570955932),(1203,3514721),(1204,3481935),(1206,75264598469620858474914005),(1207,132506252411081),(1208,3449143),(1209,792354166447780901173491785760),(1210,123708951314577),(1211,3383643),(1212,8633923006042299809964),(1213,119856029548634),(1214,1117010367815549017),(1215,105562378387520),(1216,12483379334),(1217,12483534982),(1218,851282596235452572),(1219,869296995013394588),(1220,68917073748282960456048834),(1221,16173744174),(1222,15906381997),(1223,1396217593471623206),(1224,75264524628598619060789442),(1225,8412728724089973891266),(1226,12214911030),(1227,1121499123901980711),(1228,792320314938127972792055300143),(1229,16241483890),(1230,7822338331541016494214),(1231,1080977169931051089),(1232,16241598578),(1233,3383607),(1234,131951865372700),(1237,3449175),(1238,3383639),(1240,100064820248630),(1241,15101239504),(1242,123616354679158742884614178),(1244,9150593984536427307062),(1245,3416445),(1246,12282052632),(1247,9150593972441799458873),(1249,12214255640),(1250,869298644347723830),(1251,14315123807345938333762),(1252,869293696008462448),(1253,12885999680),(1254,614090803336724210853124178064),(1255,16309330098),(1256,1080966174814380079),(1257,12550455386),(1258,8486511180284925698087),(1259,9150512907648506642489),(1262,869296444452053046),(1263,136905572950073),(1267,1558308699096408138),(1270,16644833409),(1271,136355549806721),(1272,8929260079443331440723),(1273,123159731847264),(1274,132504104698029),(1275,133053121708095),(1277,9187577558973602791624),(1278,1053928081825734717),(1279,13208413754460270542886),(1282,126039482614156022828728349),(1283,123160000249952),(1284,30225396227355194209665034),(1285,16711983288),(1286,3481969),(1287,235851083300934),(1288,128106997809320),(1289,131957301846209),(1290,3383659),(1292,522479686363103292),(1293,96718788228417968880746513),(1294,1094498968359354550),(1295,38689795484596856347287584),(1297,8486484158686758821927),(1298,1094498968963571890),(1300,8966135553749580988598),(1305,1080977169931173935),(1306,2170465435547780508135207559380998),(1307,3416435),(1308,1053944579265749130),(1310,7121280980949899911313),(1311,1711434386572542012),(1312,13208332681418425950255),(1313,1711431637323751453),(1314,1616826354845016102),(1315,1711498159119564860),(1316,136351992299640),(1319,1026919683100868776),(1321,27586958531725566733702461551460960173513735553030),(1323,9150548930945954291766),(1325,119861196963930),(1330,120409409241152),(1331,100949475365906288218857546),(1332,864786796167815192),(1333,1657386792460615728),(1334,3449191),(1335,131957301944492),(1336,8892357587952868188354),(1339,8412728726839155589314),(1340,9187505493132019597506),(1341,136904298914000),(1343,1794182),(1344,8412728729038447247554),(1345,113813011087441),(1349,15369437304),(1350,136903694680169),(1356,12953518129),(1359,1013428677844287695),(1361,12953493680),(1362,1080970025589129360),(1363,1630365194696540234),(1364,62871522074278510919254150),(1365,62871522186868501603516555),(1368,9150269683578593550423),(1369,38689574245281106435366974),(1372,9150454358654328406168),(1373,8892357587952331268290),(1374,1121529363693240532),(1376,15101264077),(1377,1117016417008984216),(1380,113262181089327),(1381,124526480408516941180502096),(1390,123709488259280),(1391,3023201),(1392,133605831188693),(1394,1094498968359362743),(1395,123709823754385),(1400,436899197137535038),(1401,133605831123122),(1402,11806208975238510936093),(1403,96718234826095207838384153),(1404,8412728726838417309849),(1407,1558304301452582991),(1408,118203473354823),(1409,15369625702),(1411,1099011914909311159),(1412,13577312604388663763017),(1414,873799495061684358),(1415,13577312604388730871887),(1417,106115221495953),(1424,869297544768921628),(1428,15101296721),(1429,15101296729),(1431,3514711),(1432,1031447472318914647),(1433,136904567431383),(1434,12282052694),(1436,118761685926023),(1439,117659959230603),(1442,14497276099),(1444,316947410622438421332469669935),(1447,1121520017039089872),(1449,8486331036855090659496),(1450,75264561576121164908560528),(1453,864790096045736000),(1455,15235211402),(1456,9187577560622870315190),(1457,132506252443855),(1460,1558304301117038671),(1461,9003105606939157643476),(1464,111225898279992691517685777),(1465,106115489980561),(1466,8412728726288862822557),(1467,119857036214362),(1468,1117015867252736089),(1469,96717644530288698296041497),(1470,145657470096019569166547280476480911769634),(1474,12953550905),(1477,113652604392412726822567977),(1479,14020102020550821240924),(1481,16617195862012337906097615151594356742),(1482,1666466560019808338),(1483,936852638154465425),(1484,1089990971021205705),(1485,8855306451275415355536),(1487,1657386792527921232),(1488,1117026313418776754),(1489,132504104689837),(1491,136903694680181),(1495,68915929924028158407221423),(1496,8929206035155875692742),(1498,132504104698001),(1499,102266662387880),(1502,1974499),(1504,132504104665233),(1505,12483747997),(1507,14020070494803673833564),(1508,1630361895557636173),(1509,927820697337643055),(1511,136355885252797),(1513,8929282601297611768013),(1514,8412728728487684751513),(1515,8892357587952868163778),(1516,8117553796213009563823),(1518,1121523865061171353),(1521,4464639043075850993704),(1522,1612416766616059942),(1526,134706416484541),(1527,10268786742),(1530,123157852766304),(1531,15033483360),(1532,12416393279),(1539,132503634575407),(1541,105565600006207),(1542,14429929610),(1543,102266796621887),(1544,1008908581582119003),(1545,1080981022584717456),(1547,12322906976431257542726),(1548,106115422879915),(1549,7896134288640320413774),(1550,9187505475537685807239),(1551,819734302320672815),(1556,119857237205085),(1557,981897978128842799),(1559,7600743172038122463310),(1561,684626313499500568),(1563,1013429777423040668),(1564,8634085150470546735193),(1565,8929233021562488823895),(1567,132506252288153),(1568,9187532497135450030186),(1570,8892199938323725557814),(1571,8855364996965891448886),(1572,7121262966551994310710),(1573,68917073743778261719703746),(1574,8412728725739174199490),(1576,68917073748282960992985282),(1578,1711429987989159996),(1579,14631510227),(1580,8634067138824709456076),(1581,35062243262501873021878301),(1582,819751900950118568),(1583,136904768495797),(1584,100067303014454),(1585,108203104088588605979025455),(1586,119859250954375),(1589,108202698242195238399959087),(1595,7084252339176946802713),(1596,15100256337),(1598,14020034461607131578397),(1599,12952510521),(1604,963872585040011353),(1607,9150639029324163661929),(1614,13355924648408021327914),(1619,68917073748281861346967709),(1623,136355684065397),(1624,9150675030637351862389),(1626,13087727702),(1628,1089990967061004381),(1630,113643749955257346237980728),(1639,136903225057464),(1640,34156102421719648483803153),(1645,1121529363692978356),(1646,1121529363625943209),(1647,1013428676367556761),(1648,118207701663768),(1650,13577312602188029632529),(1651,810742502202212376),(1652,1053941280395296874),(1653,1026919682631098536),(1655,927840490828922958),(1656,8486430115490425069607),(1660,136905372475561),(1662,599230684468377668925912498208),(1663,8265123215511814979677),(1664,1008905284121591904),(1665,5756032745219017154593),(1667,702645114417979425),(1668,810742502202146832),(1669,125903745703983),(1670,1035926881885814886),(1671,9150620988537844391975),(1672,1008919575893114927),(1674,16711983320),(1677,1099011913835569335),(1678,106115489964177),(1680,14942313113000029519938),(1682,19940793260981850140194676532354359330),(1683,15052993577442286829634),(1684,1010195646232350740450671951938),(1686,123617129618052973334986786),(1688,1914089222441812010),(1689,12987016787981838319633),(1693,1121530462734844057),(1695,8412728726287990104209),(1696,8412728714190879137937),(1697,1558298803491717149),(1698,1094498968896454834),(1704,1121529912375124149),(1705,136902151151773),(1707,68917073730263064254103705),(1709,9187564041576979857602),(1711,8412728728487013326993),(1712,8043744288724418265240),(1713,13872496542763753201720),(1714,136902151209141),(1715,58337533795941579737931910),(1721,14020102007353124495411),(1723,9187505493131415617730),(1727,13577312603837364035601),(1728,9187505493131415535773),(1729,549957784193497929607120731413282958934050),(1730,132506252443793),(1733,1121531012490952889),(1736,9187505493130475708561),(1737,9187505493132220842129),(1738,75264524628598619060584605),(1739,123708548259985),(1742,65893541155619141151342624),(1743,9150404801458388541468),(1744,1117012562409168989),(1748,927827290380312637),(1749,108202661326189092844003375),(1753,6715299469142836846608),(1755,15369650290),(1758,9150404794861318774800),(1761,1080949679992610877),(1763,927827294809350172),(1764,1693423836756484184),(1768,2028481148842970340628111674376226),(1772,13208332681419566997542),(1774,1121515067156136117),(1776,74960116241692341310070841),(1777,810742502202245148),(1778,1080962878159519856),(1779,1053962166686457949),(1782,1026919682966642856),(1784,931005871798895159291025457208),(1785,886401642303803698614343491631),(1787,1080963428250927248),(1788,12215238719),(1789,106115422855313),(1790,73450656238788712510881960),(1791,981883686357368922),(1793,1116994972370608217),(1795,54408008319310178454085665),(1796,1116978477548707933),(1797,1080949679992873053),(1798,1008926175781945437),(1800,136902151053457),(1802,8486186877131357364311),(1805,8043465042452072341537),(1811,936854836976165004),(1819,96766755168392),(1820,1035941173657387055),(1823,8855139796093801996316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c11585cb0d11 0x25ae040868e8d13 0x1acc251856d06a1 0x2c843c549a782f2) (w 0x15b42f987df0f1a 0x15ac3c1879b1c7e 0x26d24d4c1270422 0x26be2f9857703c2)) (q (w 0x15141af81db1b05 0x34844d489af0a7a 0x173409385051a4e 0x1e3c3c1879b0d5a) (w 0x1c24373846f0b52 0x61437c81790e36 0x34b43c449a98c12 0x26bc3c685450056))) (q (q (w 0x126c69386891716 0x1c2438d89a90832 0x1e0c3cd81790dce 0x11bc2d486090f1e) (w 0x26be25487a69353 0xac0ee82010f11 0x1f7c0b0878d0c3a 0xee425e8a190de6)) (q (w 0x144c0c286670df2 0x1c242e78cbd0a0e 0x271c363869902f2 0x106424d8d271a42) (w 0x11c44d489af0816 0x1e0c3cd846508de 0x1e9c2d486090f1e 0x7746c142018f32)))) (q (q (q (w 0x173c65e850706be 0x11be2a285a90c12 0x11bc34481e104d5 0x150c34282fb0cd2) (w 0x1b9c38d86f90a8a 0x5e40c286e106a2 0x18243c787830f36 0x1c24135c5a9045e)) (q (w 0x1824209841902f2 0x11be10087990f4e 0x11bc0bc89a70c75 0x16a430487990402) (w 0x109c36a42018f4e 0xeac3cb879503fa 0x12f434583a7075a 0xd7c30e83cd0d92))) (q (q (w 0x1b841a881e10a8a 0x1e0c3cd87910f3a 0x8bc3d086090f1e 0x173409386250b52) (w 0x16a435686090ba2 0x18242b584c5046e 0x7f63d385a90402 0xa2c11bc29f0f19)) (q (w 0x173c2bc82110312 0x97c304850505ea 0x8440c482368517 0x13ec65e857919ca) (w 0x1e4c30d863f097a 0xdc44c987391716 0x1e7425b8c3702fe 0x18243c1879b0f22))))) (q (q (q (q (w 0x1d6c2c8868b03ba 0x9ac1e68417079e 0x1c2412f85450516 0x5e437083510dce) (w 0x182411781fd0802 0x7f610087a70b52 0x357c25a85e50e71 0x117c2f787910f3a)) (q (w 0x8de30481790dce 0x89c3cb846906bd 0x10b425485cd17a6 0x1e84259840115f2) (w 0x1e7411b8a190be6 0x16143c787830f22 0x5e438d870908be 0x16a410081fd0c12))) (q (q (w 0x2f4c3cb42378f4e 0x14f41af87a108d2 0x1c0a135c78f0f06 0x9ac2f9857704be) (w 0x12a42e68211042e 0x100457c842d06e2 0x1e443ce84b3096a 0x1c24373845f0b0a)) (q (w 0x16a430481790e36 0x8dc3c6802b0f12 0x8de3d381fd0402 0x8dc3128b2b0951) (w 0x7f422f82010f4e 0x189448c875a83fb 0x12d46ab84b28403 0x23ac0678012846f)))) (q (q (q (w 0x6cc220426b8106 0xa7e5cb82a48517 0xeae04180ab01c9 0x252a1d6ce15116d) (w 0x11c60544278e26 0x11bc04f8bc288df 0x1d1c2ad850c8937 0x3c492826508da)) (q (w 0x23ec358867f0762 0x11245af8b350ac2 0x2a44b58081010a 0x20d225ec0470936) (w 0x20dc24b84c58ac2 0x1124398855b001e 0x12f4492849b0262 0x126c213890c8937))) (q (q (w 0xac6fc44278de2 0x158425ec4270937 0x30dc1f285dc8a1b 0x125c41b45d18966) (w 0x20d4007892f0bcb 0x29e412f87310a1a 0x13d40d082a50ba2 0x12f41228241176e)) (q (w 0x20944188449084e 0x17bc5eb85e48bdf 0x20c400785d1086a 0x1cc42868835104a) (w 0xa9412f844909ea 0x9141208bb70342 0x4522f2c427097a 0x12cc61b855b0aca)))))) (q (q (q (q (q (w 0x13d417985e50bb6 0x9141208bb70892 0x20da2f2c427097a 0x159441945ef8ab6) (w 0x20dc1bd832b0c37 0x20b42328c890ab6 0x52c5fc80a50bca 0x20d401584bd0bf6)) (q (w 0xcae213800f0a1a 0x12f407a866b130d 0x33422f2c32b084e 0xa8c0c0818904be) (w 0x20d400787f5054e 0xc046a9878b0a1a 0x109c25e832b0bca 0x17941808d530e62))) (q (q (w 0xcac25e84270892 0x109a0c0c4bd0bde 0x1cc42284301854e 0x29ac37389770ff2) (w 0x6b45db874106fe 0xc040c481a70342 0xc5c25e84270892 0xc06007850d106a)) (q (w 0x12f41808231106d 0x192430d4231884e 0x2944be855b106e 0x8c4108814b17f2) (w 0x109c01581811076 0xac0238181897a 0x24c445f4231884e 0x692180c8110ee6)))) (q (q (q (w 0xcae11881a58c0a 0x17e2213c08305d5 0x12f6458857f1972 0x2aca286c9471259) (w 0x179611884690752 0x27da258c4b116d1 0x20433f45ef8056 0x214413f80a9103a)) (q (w 0x144c2f7c8390bde 0xbae03b82ea8bf3 0x129c61d84271141 0x9ca30dc5ef0932) (w 0x2b445842739aca 0x27c3d2462588ce 0x181407f861b0c4a 0x7241338d728c37))) (q (q (w 0x7342db85f48393 0xd1c27f8215043e 0x1c37f865b0392 0xea41d980390c2a) (w 0x1abc4dd844f08a2 0x21dc3ee85950a9e 0x32e42bf85ef119a 0x1e9445088b1002a)) (q (w 0x109c05680a90cfe 0x207430d88bd013e 0x1e175877f0056 0x20e201cc43f19bd) (w 0x2a044914007800e 0x26446ad41c9987e 0xbdc1b9811c839b 0x18cc0f3816107b2))))) (q (q (q (q (w 0x33f436985090dde 0x17bc43b87dd126e 0x8b4068849904aa 0x4763bf841d10a2) (w 0x7fa0f3c0ad1071 0x236430e810103ba 0x62c0c785570d0a 0x105420d897106e6)) (q (w 0x61439786a3126e 0x233443b87dd094e 0x1ffc10d8a1f11c6 0x21443bf80d10bde) (w 0x238a0eec00704aa 0xbde50f82eb8ab2 0x3442f787ff0436 0x223c003825510a2))) (q (q (w 0x1dfc458846503ba 0x2043fe41dd83ce 0x17bc25384670f4a 0x1c42880d104aa) (w 0x265c2a843a99162 0xd240c1815d1072 0x84411286510ce2 0x287c39585c502f2)) (q (w 0x233443b87dd032a 0x34412a87ff0bde 0x106c20a800710a2 0xbac0c1c41d11ce) (w 0x1dfc24c83a91876 0xbae0ee881d03ce 0x34413487df0bb1 0x84414c8b7b031e)))) (q (q (q (w 0x1ffc46688770fba 0x16544b3885101a2 0x9542f781790ce2 0x265c0be4349800e) (w 0x1ffc2f7815d1072 0x11841bb86848753 0x118c2ec84a70c66 0x23f21bbc59512ce)) (q (w 0x21443ff818b0752 0x9542f785c50ca2 0x1f7c5bd43a9800e 0x19c43ee861d044a) (w 0x21dc466837702f2 0x259c23183490752 0x22c412a85ef0b2a 0x223c2b5811d11ce))) (q (q (w 0x79c0ee881d05d6 0x1c428877f01a2 0x63c11486d2823b 0x183c61d81828453) (w 0x223c114811d11c6 0x17bc0ee881d05d6 0x34424c82550ffe 0x47600388510efe)) (q (w 0x1ffc2f78555070d 0x1c42880ff04aa 0x2044cd867e8307 0x60c0eec21b103a) (w 0x60e00388510efe 0x1c42881dd0efd 0x361422f8b6883bb 0x286c50f875711c6))))))) (q (q (q (q (q (q (w 0x19e442880ff03ba 0x237c2ca86af0bf2 0x1c12a81830ffe 0x60e08e88bd0bde) (w 0x214407f85ef05ed 0x7763ff800704aa 0x1e92114cd9103d5 0x20433f8265013a)) (q (w 0x8a43ab819311fa 0x86c116881d11ce 0x22c40c1888f03ba 0x3fc2f78879119e) (w 0x21443bf811d117a 0x79c3ff800704aa 0x102c1f940079342 0x18c40b1411d85b6))) (q (q (w 0x165442e8289126e 0x172c36b416388e6 0x238a093c12705f2 0x17bc447860f0ab6) (w 0x228461d8567000e 0x126407f80070106 0x3fe054867f12a6 0x223a0c1c561000d)) (q (w 0x27c05684bd0ace 0x60c46f80070bde 0x1e41c80ff117a 0xa2207fc2230405) (w 0x10441f9418386f6 0x79e152825483bb 0x8a601585650fcd 0x1db2175c55f0ed9)))) (q (q (q (w 0xa9c3b342f78ab2 0x6242b3801b032a 0x14f43ea85750422 0x1b9c17b877d09f6) (w 0x3c200860102f2 0x1e043bc877b0eda 0x16a435642f78856 0x1db42b182f68693)) (q (w 0x30cc08142eb85d6 0xf6c028856115ce 0x1ddc3b58a770852 0x1dc2081c2eb06c6) (w 0x1ab41188765015a 0x40c3c080070b52 0x40e21587790802 0x157408185550ef9))) (q (q (w 0xa0c01587628207 0xbde2b2876114d2 0x17342348d2d1a51 0x5045f1822f0a12) (w 0x2544384895703ca 0x1b7c0bc86e70a7a 0x1ba21bbc6090b8a 0x2a045738737032e)) (q (w 0x1da43ae83770ee2 0xcec3b587770eea 0x1d843bd802b0ec6 0x2df21c3c7810efa) (w 0x89c115846906f2 0x12a41a886f303ca 0x89e29e81950c12 0xc945e783f91a35))))) (q (q (q (q (w 0x89c00380870ebe 0x2b43b883770ec6 0x1d843be83870ece 0x1da43ae85650aae) (w 0x108c21484010eea 0x29dc19d842b0f02 0x1dec17587770ed6 0x21e17b84db0206)) (q (w 0x1d92113c0570ec1 0x1445734087810e 0xdfc2d3873700da 0x29dc20086770d5a) (w 0x1dec1b187770ed6 0x13ec08186c105d6 0x21c3bc842b0f02 0x15ec3b342f78efa))) (q (q (w 0x1d8a192c76504fe 0xbdc192c325010a 0x1004192834885ef 0x1c21587810efa) (w 0xbde043877905ee 0xc96036805114e1 0x1d8c124827f0a11 0x1e043008767010a)) (q (w 0x89e0d782268693 0xa842c1825f148d 0x2f0427c8737044e 0x1c2438d82110b9a) (w 0xd242bd81790a12 0xbdc55d82eb0802 0x1d943bb876b0846 0x89e21587810c02)))) (q (q (q (w 0x169c2d48325000d 0x21c36082f7044e 0x1e0417583630206 0x21e3b587770856) (w 0x12ca081c96f1225 0x21c3bb8103010e 0x21e2ab808712c2 0x2a02081c0a919c1)) (q (w 0x40c3b2422791d2 0xa8625d89568207 0x2d52113c22700a1 0x4bc1b442eb86aa) (w 0xc541fa84090942 0x1654597869705b6 0x195c04f80ee825f 0xc96512800685ef))) (q (q (w 0xc0213cc02b04f1 0x275445b88bb09f6 0x242180c9ef117e 0x33e45d18ce91882) (w 0x237441a860111c2 0x20b21a4c60304aa 0x180443e43778c0a 0x3e4079820c870f)) (q (w 0xece30084de8753 0x6e410685150695 0x2aec538835b0a3e 0x2e8c1c383a914ee) (w 0x10ac2148423064e 0x9521a5c13f04aa 0x4ec15343878ca6 0x2e8c1c3820d0372)))))) (q (q (q (q (q (w 0xe1e2568255064e 0x33e407d83971bfd 0xe5e22f825507da 0xf6e0ba84530ad1) (w 0xfe63aa8057076d 0x180c1fc856307b5 0xe5c1a081b7095a 0x29420082a70a16)) (q (w 0xd2c1c382550056 0x155c1fc43db827e 0x95430189c90ac6 0x80c4d1862a87f3) (w 0x1d5405d89a50052 0x2324439881b0efa 0xa612a802b0bf6 0xa41cbcba3072d))) (q (q (w 0x50c06c833b0902 0xac05284010692 0x4fc1a58387087e 0x9544e483db0422) (w 0xa41cb86728053 0x95401580a50802 0xd2c1c3843b07c2 0xa61fc8603027e)) (q (w 0x9bc29d85830b61 0xf6c2ed8029054a 0x4fc1c384ad04aa 0x4fc12a83870d4a) (w 0x50e1d183b28053 0x12d412085b10726 0x95407a826d0546 0x15640a184b481eb)))) (q (q (q (w 0x15646774387864e 0x198c4948dab0727 0x343408084bb0406 0xfb45d1852d0aae) (w 0xe5e12a802b0bf6 0x12d41c586030ce5 0x11421a843b076e 0xe5c1a08dfb0717)) (q (w 0xd241088387048a 0xd2c052802901ea 0xe2a1a5c2550056 0xe2e12a8341036e) (w 0x342402b8b6319dd 0x3d41c58cf91782 0xd2c153850b0052 0x6e4106438b84aa))) (q (q (w 0xa9c285838b064e 0x95401480f50696 0x3d602b831c8053 0x95467c8143096d) (w 0x2ed448f414392c2 0x258412a8515063a 0x4045228daa863b 0x9042968d0d0976)) (q (w 0x95401585fb0422 0x9b402b8d088697 0x2e8c1a582a31782 0x33ba1c5c3ed04aa) (w 0xc742ab838b0d4a 0x9545d183490286 0x244a0a1c02912c2 0xe2e68a831d8aae))))) (q (q (q (q (w 0x25bc1c583a90639 0x25840a180a50966 0xa412a802b1746 0x17a46fd85b08287) (w 0xd54193825516aa 0x180c3aa431d896e 0x240c2b1880c872f 0x954259831d0cbe)) (q (w 0x2844609431d864e 0x30dc17985d1096e 0xd046fd809f015a 0x9541938d510cbe) (w 0xa60148143063a 0x1f5c413840112c1 0x19944948b2f1b56 0x14c3a041438cc6))) (q (q (w 0x87c0e28bc1146a 0x80c1028211042a 0x20bc12a85fb0286 0x2b22029c1011046) (w 0x91c21f8bc112c2 0x20ac12a80530eca 0xfb44128831039a 0xe2a029c833046a)) (q (w 0x10ac538896f0ab2 0x155c3728053014a 0x8d4301883707da 0xa440188251062) (w 0xa61a482550056 0x1a94029c6051a01 0x27b412a8ba319f2 0xa6014837700fa)))) (q (q (q (w 0x14a0a1c60310e9 0x85612a826f04da 0x8d648288f918c5 0x27b20eac58503a9) (w 0xdda18ec25519f2 0x27b210ac31d042a 0xd2610a82551aca 0x95418e89f500a5)) (q (w 0xe4a029c349042a 0x9bc1228d0900ae 0x95460382a704da 0x18442ac80f4842b) (w 0x236a10ac21501eb 0x343218ec5570c02 0x9b418e8cf90aae 0xe1a18ec25504de))) (q (q (w 0x29209dc0530276 0xa9c677834b14f6 0x33a41f685590aae 0xe8c12a802b041a) (w 0x2a8c12a420d80a6 0xe8c5cb820c8693 0x83602982150692 0x9541538cf90275)) (q (w 0x83402982150746 0x155c419413b83ce 0x34341208091041b 0x4ec2ab81b30372) (w 0x9b4401421584aa 0x40462282410546 0x954015813b042a 0xc5c2ac880a842b)))))))) (q (q (q (q (q (q (q (w 0x19040e6852f101e 0xac40a88091032 0x20d21a4c3ed04aa 0x9546748c410122) (w 0x33bc64e8dfe8123 0x3ee12a80fb0d4a 0x3ec5db8c5f04a9 0x12ec11a84f90ab2)) (q (w 0x5f432686dd07da 0xc7415140fb8bf6 0x3ec6868241041a 0x193436e83490122) (w 0x17ec2ab821502fa 0x14c0c481b30372 0xa601482550276 0x3d2029c5a5000d))) (q (q (w 0xa412a813b037a 0x2462ac88568053 0x9b42d88b130681 0x14a07ac25504de) (w 0x3ee1d384b90b16 0x114a09dc029064d 0xe5c02b83b70896 0x10fc2158089001a)) (q (w 0xa401581b70cbe 0xa9c09d825501e6 0x5f609d8255048a 0x8360448a8118c9) (w 0x34ec2f0842b0876 0x354c0fa826d1b26 0xd0450582a31736 0x95401581430b62)))) (q (q (q (w 0x4ec014817502fa 0x85608a84b282fb 0x114c1c789930896 0x11e43c242358ac6) (w 0x6c402481710162 0x364c6c88dfb1a3a 0x8d41db8057072e 0x95436582470286)) (q (w 0x5f407b813b0052 0xa8a014c02900fa 0x9540d880f50b62 0x5c630188368277) (w 0x3e407980f70681 0x8d621582e882fb 0x9ca15fc2b7057e 0x4ec022431d84da))) (q (q (w 0x11607a80448277 0xedc022813b0549 0xa412a81710abe 0x229a014c0290aaa) (w 0x1f5c0524045874e 0xc9a07ac4010856 0x17ec014801b0ab6 0x5c612a84410277)) (q (w 0x10fc17081f30841 0x6840d6807d0682 0x91c0b881af034e 0x9542fd80290036) (w 0x178409d41718276 0xb8612a82a303ea 0x2a0439a862105dd 0x10d421d808918ca))))) (q (q (q (q (w 0xa8c13682e10856 0x5f41a085b10ff2 0x6840d6807d0286 0x6c01581af034e) (w 0x4ec12a85fb0052 0xac62e417182e2 0x17ec014801b0632 0x5c60b8813b04aa)) (q (w 0xa9c0d38ddd1bd9 0x9542fd80290036 0x5a42d8817d0276 0x5f413942e182e2) (w 0x95409d82e102e2 0x17ec014898a85c3 0x16c2170c2e105df 0xbbc0f382a702d2))) (q (q (w 0x35820f3c17104aa 0x954015827704da 0x4ec170807d087e 0x10ec1fd873284ef) (w 0x68403e817d19d6 0xa400d81af034e 0x5c409d82550bf6 0x28e2177c1e705c2)) (q (w 0xa8c13b8bd30156 0x5c40d38ceb05de 0x50c53c81a10b62 0xb8403e842b02fa) (w 0x6c0f381af0276 0xc7412a85fb0052 0x69c0d0817d19d6 0x4ec0b881e7035e)))) (q (q (q (w 0x17ec12a80290036 0x158432a8ce88053 0x11c12f826d1bca 0x6840d381890056) (w 0x159c677407d8052 0x34242b08ce90dd2 0x4ee01580471bca 0x2b417985671399)) (q (w 0x1f4151813b0482 0x6240d381a1035a 0x7a4136854080fb 0x343c4af8a228277) (w 0x15745d080070e3e 0x29429b80290422 0x2b409d825d027e 0x9b4151824103d2))) (q (q (w 0x22c03e801b0312 0xc5209dc02b008e 0x34345b08abd0802 0x136416784d5110e) (w 0x9cc0b3855d09a6 0x11c59f825d09da 0x4cc127829d014a 0x4ec03e80290056)) (q (w 0x307a099c08b0166 0x50e015880b1892 0x11c03e801b068e 0x704015808b0422) (w 0xa4059813b0266 0x30dc2ef84448267 0x22c26c82cf09aa 0xdc181416785e6)))))) (q (q (q (q (q (w 0x215c44287bd1102 0xc5448282df05b2 0x281445541718052 0x1a0bec02913e2) (w 0xac05287d7140a 0x1ba43a541a78052 0x22b44578881036e 0x5f42ae81a71bfe)) (q (w 0x19441f983f102e2 0x16542e2854f165e 0xa401580a50312 0x6c61b84010286) (w 0x59c12b82f304be 0x4ec151826f015a 0x2cc099808b00fa 0x22203ec02b008e))) (q (q (w 0x26cc60981b70016 0x9bc056816700fa 0x22c01581330546 0x122203ec0b30276) (w 0x7ac37682cd059e 0x4ee01485128267 0x10fc0bf41678cce 0x15e414886ee82e3)) (q (w 0x5e4373850506f2 0x604415417d8052 0x6060d6844082ff 0x20d44138637106d) (w 0x6be0148998834f 0xa8a0f3c02912b5 0x323c46e4255979e 0x11ac2a186c484ef)))) (q (q (q (w 0x6c461542918052 0x2504151429d9bfe 0xa41a342d98052 0x9740e082d885c3) (w 0x14fc22842d98506 0x37b416c42ef88da 0xbbc6f142d98286 0xa418b80f7013e)) (q (w 0x221c46380ad053a 0x50e0a1828305b2 0x9c46f1846d092d 0x33bc4e4814304be) (w 0x6dc14e81b119d2 0x50e0d881b7176e 0x6dc0a180ad176d 0x15c67841438362))) (q (q (w 0x11cc35d429d85fe 0x202c40d87891022 0x16f429a889485b3 0x178a177c3e90856) (w 0x16ec003430397ca 0xc9e2ce8006863b 0x1a1a0c59b000d 0x168400343478b3e)) (q (w 0xa6601482988693 0x10c2149c0290525 0xa4241434b8052 0xe1e01485d286ef) (w 0x173a1c5c0290b99 0xefc00343938052 0xea61e08006872f 0xf2a1d9c585078d))))) (q (q (q (q (w 0xa42bb43b78b0a 0xf0601485f6877f 0x17ca1e3c0290ae9 0xa424843cb8052) (w 0xfb601484a287b7 0x1a1fcc0290be9 0xa42bc43fb8b72 0x108e2c289588843)) (q (w 0x2af2213c585098d 0x2b9400344318b0a 0x114e3418006889f 0x5e2230c5851761) (w 0xa428441798052 0x616014818488c7 0x1652234c0290a9d 0xa42e2446b8052))) (q (q (w 0x12460148ab28907 0x1a251cae1000d 0x1a3400344a795e6 0x12f60148686895b) (w 0x2e62182c5850609 0x2dac00344c78b0a 0x13b6014861689bf 0x1a27fca29000d)) (q (w 0xa4319450996c2 0x144e49080068a17 0xcf228ac58517d9 0x16141e4433d8b0a) (w 0x147e014867c8793 0x2dc229bc0290d15 0x1704003453b8052 0x1b603680068a7f)))) (q (q (q (w 0x32ba2a0c0290e5d 0x1614658454f8b0a 0x15d658380068ad3 0x1b122bbc58519b9) (w 0x287400345798052 0xa437180068aff 0x16562c2865c8b17 0x1a2cdc02911f9)) (q (w 0xa438f459d9a8a 0x16860148dc88b3f 0x151a2d2c0291435 0xa424745478052) (w 0x16c60148b48891f 0x37c22dcc0290e4d 0x161424945bb8052 0x75e2c281d68927))) (q (q (w 0x18a22e0c0291001 0xa437745c58052 0x13be01484ee8b97 0x1a2e6c0291229) (w 0xa408645cf92da 0xf8e1f18006821b 0x1a010c0290041 0xa435c405180a2)) (q (w 0xe0e1c180068ba3 0x77a2e9c5850c25 0x37f400341df8052 0x82e2c2820a8bb7) (w 0x1a2f4c0290da5 0x354400345ef8d56 0x17d601489388be7 0xc522a5c54b000d))))))) (q (q (q (q (q (q (w 0x1ccc00343158052 0x146e014851a8bef 0x1a0f2c02903c9 0xa40ac415182a2) (w 0x13c601484f082b3 0x2da17ec02905f9 0x74400340b78052 0x17e62c28cda83a3)) (q (w 0x12a085c0290215 0xa42c8404b8052 0x17ee01489728b23 0x1a300c9cf000d) (w 0x161403343a18742 0xc2e185800680cf 0x140a301c029126d 0xa45c745038052))) (q (q (w 0x5de01481768c0b 0x1a1cac0290729 0xa437b46098d22 0x1436014850c8c23) (w 0x14aa309c585112d 0xa42f8452b8052 0x185601489548be3 0x1a0b1c02902c5)) (q (w 0xa42f2461791f6 0x186e014871c8bcb 0x1a2e3c0290b8d 0x16141754007844e) (w 0xa6014812e844f 0x2492097c6d91abd 0x5e438d427f84fe 0x11b430f846a85d7)))) (q (q (q (w 0x1efc35885858462 0x23fc4e985670ac2 0x180a30fc0830152 0x12ec69846218436) (w 0x79441546258906 0x5e43384629904e 0x1e8428f879e8c57 0x20d428f88328c63)) (q (w 0x22fc6a187a68c67 0xefc38a83c68c77 0x1906453846a8c7f 0x318c401464d8762) (w 0x1902328c8351066 0x183c41346418802 0x118a329c837105a 0x217232ac3470b4e))) (q (q (w 0x20c3d74657818a 0x304573873e8cb7 0x196e32d88028cbb 0x1dc331c0ab1361) (w 0x200a332c0c50ec6 0x1f5c4078669815a 0x10040cd846b165e 0x6a335c65b014a)) (q (w 0x19dc0cb84fb18c2 0x157440c819b0de6 0x5e456584fb102e 0xdc440d843f103e) (w 0x2f5c39f84010ec6 0xd3c560865d096a 0xb2c0cd8809102a 0x1a9c401465d8f12))))) (q (q (q (q (w 0x1cfc4ee82a31626 0x204406287630192 0xd8418885488ce7 0x19cc0268d1d02e6) (w 0x1cfc0cd846b0d5e 0x198c40788110192 0x2044062876300ee 0xa92026c7890cba)) (q (w 0x1d8c1b0c2a7138a 0xa8a2a4c811018a 0x17c4ee809b03e6 0x10042a481b11892) (w 0x1341c6839b05b2 0x31406487630e7e 0x2054165865d1022 0x1363c4819b1012))) (q (q (w 0x1e241b081b10ce5 0x7ce40488151abe 0x16d438d835f0781 0x11b423181790b96) (w 0x844056825f101e 0x1eb4153839d054a 0x206c1e6819b100e 0xd3c40f84011b0a)) (q (w 0x202440a8d930966 0x7cc3b180c51022 0x76428642d98f12 0x207c16c81891892) (w 0x364c1e6881b06e2 0x20441a78d85096a 0x1eb40f98763018a 0x66c4048815100e)))) (q (q (q (w 0x2f5440841f38f12 0x1cfc06080c90ec6 0x1e24404881503e6 0x1994242404d809a) (w 0x7ce3c4804d1022 0x6c402f89dd0135 0x2be416883e706c2 0x20544048d970fd6)) (q (w 0xa9c04c80688137 0x16cc121850c80d3 0x764391825f07f2 0x6240de8c491036) (w 0x5e440f871b00d2 0xd541ae8ac1087e 0x4cc31a880b0136 0x204c045812f01a6))) (q (q (w 0x202440a88070f5a 0x13422f82870336 0x1a602d81f30932 0x1d8c0de807d1005) (w 0x4cc560866b00a2 0x7cc034804d08f6 0xb2c1ae87850f12 0x7cc0268809102a)) (q (w 0x2a0402480b080fb 0xc641cf86a70a5a 0x13440488151aee 0x2a8c03e806903e6) (w 0x25c1e04049854a 0x2b2c231871b0a0a 0x1b840038a5702f2 0x26cc1b883a31036)))))) (q (q (q (q (q (w 0x205440387ad0912 0x13422f819b1012 0x97c108807d03e6 0x93c08d881f054a) (w 0xa9c0348aa30092 0x11e41cf80308133 0x4cc04c40319502 0x2a8c024824f0062)) (q (w 0x1344048815054e 0xc603e806903e6 0xf344d983710a19 0x66c40387ad0912) (w 0x62403e81f3009a 0x31240ec81bd1036 0xc32024c81f0062 0x2ac3a7839f02da))) (q (q (w 0x202440a80491502 0xc403e81f3009a 0x1a941cf820c8093 0x31240248d7705de) (w 0x2054034807d0062 0xc60f9804d1012 0x1d418480770065 0xe421f8247096e)) (q (w 0x1cfc06089c28067 0xa4a018c7890062 0x66c0c480398c56 0xc440282650422) (w 0x38dc5f740498f12 0x31c39f80c30ec6 0x1243c48031100a 0x201406187630126)))) (q (q (q (w 0x207a024c7890062 0x15744fd8817124e 0x125c3f18819032a 0x2fbc40d803f0232) (w 0x26cc1b883a300be 0x9940cd83e107ca 0x203c6af845f1b2e 0x202409781eb1016)) (q (w 0xbc40a80cb1022 0x1d8c063873f005a 0x1e2401888050186 0xb404a8c36805b) (w 0x20240658811025e 0x1d8c40a80c70e7e 0x1e2401888050186 0x23cc1e181a8805b))) (q (q (w 0x357c024802d1286 0x31c40887630e7e 0xc440280cb0186 0xb640488150f12) (w 0x200a017c1c1068d 0xb60168031813e 0x12ca024c3a70681 0xe3c626404d9896)) (q (w 0x13602683f70902 0x2dd202fca8d0841 0x142034cd810896 0x38342a0407588fa) (w 0x24a4241407d905a 0x1e2c065882c812b 0x18ec45940999042 0x34e0c782f08137))))) (q (q (q (q (w 0x1f5208cc6031041 0x110c416416d8816 0x7ae06886608337 0xbdc0f58c771089) (w 0x1dcc060879883d7 0x836683874d03e7 0x3263c580c90e81 0x25fa017c5a7005d)) (q (w 0x32243294243868a 0x306c44142d9905a 0xc26349874c85df 0x1732186c22d0b99) (w 0x368445f43198436 0xd3e10e82e2868b 0x261a1aaca0f08d5 0x21221afc2a303ea))) (q (q (w 0xbac62a436188da 0x9fc2bd8bb685d7 0x205407b80f301f2 0xe3e32688a8871b) (w 0x358a1e1c61f1061 0xf86202840f0d12 0x22a21f3c53d0c49 0xe3a202c72d0462)) (q (w 0x14dc2a784310802 0xe3e68684bb0762 0x187c2b288c70cb2 0x3dc07980f90ac2) (w 0x15d445484d5059e 0xe3a221c4d309b2 0x196445484d5059e 0x15d407980f901ee)))) (q (q (q (w 0x1a7a1c7c4d309b2 0x155c22f88cb1652 0xe3c2b188870922 0x6c5ad81790dce) (w 0x22a41d884050886 0x3cc07c80f70cb2 0xe3e26984d90aea 0x10c4469856907c1)) (q (w 0x24044dd8a0d0802 0x614234848309da 0x157444388cb1a1a 0xe3c463855f0aaa) (w 0x1f2c26a84c9059e 0x22a42028b5b10ca 0x3cc07c80f70cb2 0x21426984d90aea))) (q (q (w 0xf8603c8444871f 0x34221c7c38f1061 0x6240c985830746 0x135407b80f301f2) (w 0x110e0ca88cb09ae 0x3782222c623118d 0x3cc07c82111416 0x10fc68a447981ee)) (q (w 0x134c26f424b8496 0x267223dc2cf09b2 0x1ddc240c0a900ee 0xb3c16682c91232) (w 0x24045ad847910d2 0xe3c12588d3030a 0x3dc32c847b080a 0x11e641880f301f2))))))))) (q (q (q (q (q (q (q (q (w 0x11ee03d809f0b45 0x187c00d844304a2 0x3e40798b5b1062 0x234c40a840501ee) (w 0x2b423c838f0496 0xe3e0e086008497 0x20c2221c0a70f39 0x704170424b8496)) (q (w 0x2cc223cc8150c02 0x4040ad81ff0422 0x343444389711356 0x155c2ac81850036) (w 0xe9c40a86590ab6 0x36dc2ba806d0382 0x3cc26980f90c02 0x92c20280f709b2))) (q (q (w 0x25e4053827c82b7 0x3e40fc81d5090b 0x3e424241d581ee 0x1a6c3bb448581ee) (w 0x10c411e845f0802 0xe9c2a78c590bf2 0x12140e085930b1e 0x61437c81d5102a)) (q (w 0x15644638d0d0976 0xb342aa855b0aae 0x10145ad84d5059e 0x3cc0ad824b116a) (w 0x221a0adc0f901ee 0x22a4232855916d2 0x1aa412588b502b6 0x231a0adc40508d2)))) (q (q (q (w 0x18020adc15b0aaa 0x20c20e9c0f903a6 0x29c418415b82b6 0x11cc3ce84651152) (w 0x11120eac24b116a 0x32c13282eb0e56 0x3e40798b5b0f3a 0x92c45a840501ee)) (q (w 0x27c0ea815b1196 0x27c70340cb9062 0x56e07b80f301f2 0xb3c16682c90901) (w 0x107403841d590d2 0x1ddc0ad86750802 0x80a038c46503aa 0x6c11781010b92))) (q (q (w 0x2c0c2af8567118e 0x10044438d1511a6 0xac40a86750f52 0x199c0bc86b30196) (w 0x34b4142415b8276 0x151400d8d0d0d0a 0xd442b0855d0a86 0x106422c806d118e)) (q (w 0x134c250870b0826 0x21943e584c909b2 0x1264065802b102a 0x234c07c80f701e6) (w 0x1f5463f82ea80db 0x158c2af8d0d118e 0x234c03686bb110e 0x32c07c80f701e6))))) (q (q (q (q (w 0x5e438d87090dce 0x1c4454818514da 0x3e40538e0680db 0x282a053c0f701e6) (w 0xefa125c0cb048e 0xa9469381890c2a 0x2b2c13885070a0a 0x11cc24e849f0f3a)) (q (w 0x29c12588d300da 0x205443287cb0992 0x5e437380cb0056 0x110a036c0711152) (w 0x22a4036815b08e6 0x32a036c8cb00e2 0x1b6418806d0af6 0xba425d83a70a6d))) (q (q (w 0x16a425484010e16 0x155446384990592 0x3dc03685571a1a 0x1c62e180f901e6) (w 0x199c038838f03fd 0x155c68681010276 0x205407c80f301ee 0x156c00d80cb0056)) (q (w 0x342c3fb407180da 0x1c2053c06d0ab6 0x92c5e088d30422 0xd8c2ad87f70506) (w 0x32c015881500da 0x9c4418415b814e 0x100432b82a50f3a 0x29c0de824f1a2a)))) (q (q (q (w 0x1fdc14180f901e6 0xac40a806d0ab6 0x29e0ad87770196 0x29c545822300e1) (w 0x1fdc141815b0eee 0xac40a83630ab6 0x1b2038c0cb00da 0x1b603888870ab2)) (q (w 0x1712038c98f1515 0xdc410884b70802 0x13ec3d986771532 0x231c0bc86e70a7a) (w 0xe342ac88cb0abe 0x32c015806d116a 0x3cc07b85631a1a 0x3434080807101f2))) (q (q (w 0x199c2b3801b0ac6 0x3dc07980f90276 0x32c015838d102a 0xe344c7881480e3) (w 0x79a053c0cb0056 0x2a6427d89ff06ca 0x61453681011516 0x1c4443801b102a)) (q (w 0x29c065802b071a 0x2054080813b0cce 0x32c015838d0036 0x1e74236849082b7) (w 0x74c6db809f074e 0x221c065802b071a 0x15a40bb41d380e2 0x1184200842d0eee)))))) (q (q (q (q (q (w 0x16c428f889905a6 0x231c39688a903a6 0x3dc07980f90aaa 0x56c4658101059e) (w 0x22d41c6801b102a 0x221c065802b00da 0x2a2a0adc5c300e2 0x4ec333815b014e)) (q (w 0xe3400d88150202 0xfca0adc0cb0056 0x196420080fd09ee 0x2a2c5998d15014e) (w 0x3cc26980f911a6 0x1b445a84d501ee 0x2e6c0a182a6814f 0x170c41881d5049e))) (q (q (w 0x61433389ab014e 0xe3400d80f90276 0x230c2ae855700e2 0x3cc065802b02b6) (w 0x50e13882a4814f 0x29a0adc55b014d 0x159405341d38786 0x1fd4108847883ab)) (q (w 0x32c053802b071a 0x12d43838db6814f 0xb3416480a7074a 0x74c038806d116a) (w 0x2b4454406d82b6 0x196444386bd1062 0x1c40e981851356 0x754686802b071a)))) (q (q (q (w 0x1b407c80f301ee 0x2bc1db406d8196 0x24ec1b7407183a2 0x20dc2618820814f) (w 0x32e10884c2815f 0xd52053c06d014d 0x2082079c363001e 0x102c4ea40f78262)) (q (w 0xfc44dc82051a1e 0x4ec0e08b2f0cce 0x6c36084a708d6 0x159c2b1855f11ea) (w 0xb1c0528363001e 0xdbc3a2833881f3 0x12dc1ee89928263 0x56e03682b7046e))) (q (q (w 0xadc0e9c54d1325 0x2a043ed41d580da 0x2244ae84b7096a 0x2b720ffc06d056e) (w 0x1154098424b83aa 0x94320836f095e 0x92c05281ff0012 0x7541d38363001e)) (q (w 0x140412940098abe 0xdbc036802b065e 0x12dc3ed8563022e 0x240428081056e) (w 0x2603682b703a6 0xb1c08bc3df11e9 0x4340558c57078a 0x20b404280810ac6))))) (q (q (q (q (w 0x1c6042800900e2 0xd8c00780cb1619 0x1eac3e4868101a2 0x159c00d8071137a) (w 0x2415b8363001e 0xe9c07940718102 0x1c62ac80708197 0x296a079c45b0671)) (q (w 0x2b7c699410d95e2 0xc8c1e2413194d6 0x157c07941d38596 0x3ce0388b3f03a6) (w 0xd8c007810d13e5 0x116c1888009074e 0x176a079c0f30082 0xedc07580e901da))) (q (q (w 0x1dc15b832d0662 0x43603680f300f6 0x3cc03d81d30d9d 0x1a3a079c45b021a) (w 0x2840048a070512 0xdc40558363001e 0xc22086c0f306de 0xfc43db8c391afe)) (q (w 0x11ac0bc8b2f0dce 0xd8c00783a91276 0x1b41b883a7056e 0x108c16388f483ab) (w 0x10045bc81d50766 0x2942358b2f07e2 0x6c086808300ee 0x157c2ac836f0ac6)))) (q (q (q (w 0xe9c1b1800f0ace 0x43607980710012 0xb4c1fe83550149 0xd8c007810d03ab) (w 0x32a086c071074e 0x1c41fe80a505a6 0x1a042d381068197 0x157c2ac83270d62)) (q (w 0x25ec4a680e50f92 0x3c0868009056e 0x1eec2a0410786c6 0x20420ffc363001e) (w 0xefc4228a99131e 0x275445d86b70a56 0x5e44b886e703fe 0xd8c007801b030a))) (q (q (w 0x157c1b7837103ff 0x32c2b385630ab2 0x24038810d01e6 0xf141ef80f88497) (w 0x41c041855901f3 0x1c400483a70496 0x296a083c10d18ae 0x3c0ff89f3034a)) (q (w 0xedc2b3800906c6 0x15642af80710ac6 0x32c541810d020e 0x3a455440cb81e6) (w 0x1ec04189f304d6 0xce4162835303a6 0x32c00482b70082 0xb1c1e240f38abe))))))) (q (q (q (q (q (q (w 0xdbc1fe8025017a 0xdba012c56301e6 0xe9c1b1800f03aa 0x96012845b00e2) (w 0xadc1c881171275 0x7cc18440bd80da 0x10045bc80bd1a0e 0x20c1d380a507e2)) (q (w 0x11ac5978a7f00ee 0x241b1800f0142 0x942ac856300e2 0x15f424940f38196) (w 0x29c1cb809b083a 0x11ac35783a7056e 0x40c0628363001e 0x20c5fb8d07017a))) (q (q (w 0x15642b1800900f6 0x32c012836d06d6 0x3e2012c0f318ae 0x26e2ac83a7076e) (w 0x9404e809f1301 0x3cc62b809b0106 0x4c2004c00900e2 0x40428f40258712)) (q (w 0x1c64d8867b0d62 0x167a04dc06d0849 0x1b416840a7853a 0x32e0368992817b) (w 0x2aea079c06d14ed 0x1b453c40f980da 0x2e036800a820f 0x2f5a086c06d14e1)))) (q (q (q (w 0x1b421c411780da 0x696036844a8263 0x2eba0e9c06d149d 0x1b40d441d580da) (w 0x7ce03689888353 0x357a0ffc06d1839 0x1b46c0424b80da 0x9c60368d4084d7)) (q (w 0x2a02142c06d19d5 0x1b4653428980da 0xb1e03683f6853b 0x176a164c06d0735) (w 0x1b469f42cd80da 0xb460368912859f 0x4e2191c06d0c71 0x1b42a5413980da))) (q (q (w 0xcbe036845c865b 0x1cf2198c06d1b21 0x1b411b433980da 0x72603681c8846f) (w 0x9ca0e6c06d0399 0x1b46c9427380da 0xdae0368d5a86a7 0x4ba1b6c06d1245)) (q (w 0x1b40b8412f80da 0xe360368d7682e3 0x3652003c06d000d 0x1b4026438f80da) (w 0x1a60368068809b 0x45a036c06d18a1 0xb0416582c5058e 0xb5c2b38610822f))))) (q (q (q (q (w 0x11c04f80ad114a 0x171a162c82d0056 0xa9c151818904be 0xf6469243918422) (w 0x286417586030b36 0x7ee11981fa872f 0x216415782ab06a9 0x40404a84e68467)) (q (w 0x21ac2ad87e90506 0x25615882ab0aae 0xe6e15882ab1481 0xab424186df154d) (w 0x25443982830562 0xe6c2ae886a8767 0x21bc141818514da 0x51a141c7e90766))) (q (q (w 0x159c141414782ba 0x15b42b0852882bb 0x25a436f84e106d2 0xaac0c2848314da) (w 0x21ac14182b1055a 0x57442a809510e6 0xa0c2b2882311ee 0x2540e88806812b)) (q (w 0x214119415d9046 0x254403802b0de2 0x1e440342338fd2 0x192c0e34283812a) (w 0x48408285ad0c86 0x139c477858d0b26 0x1a8434e8929146e 0xa0c3b4841107de)))) (q (q (q (w 0xaac435808510b2 0xabc00280010562 0x8cc0ba8095100e 0x8ca002c15d10f6) (w 0x1600281c78aca 0x139c47781210209 0x25400082b10556 0x143a000c23302ea)) (q (w 0x14a409086470ada 0x1b7c1b484e70002 0x163437d89691252 0xac415682ab0d9a) (w 0x60ae82bb055e 0x14bc2c9812102bd 0x28dc27388ef0a52 0x1a8434e89290dbe))) (q (q (w 0x218c15882ad0556 0x5d40ae82af0006 0x4488886f0466 0x71c042886b0ac2) (w 0x25440385c30466 0x8ca000c855000a 0xa12000c0010ace 0x277a001c1fb0476)) (q (w 0x1644170864d0b4e 0x2560d48b4e800b 0x2102082c081086d 0x68c0c3406780ce) (w 0x57620e86748243 0x16920afc1690509 0x19c414a40cd819a 0x130a0d1c6f102f2)))))) (q (q (q (q (q (w 0x12220e3c88d13ae 0x4bc12580310ade 0xde417d8811079a 0x249c073837506f6) (w 0x207c40b81650456 0x20243d68813067e 0x7840ca8483141a 0x4be00082870492)) (q (w 0x182c41d809f1b3d 0x15c6de812f0e52 0x68c0bc86710986 0x80a097c287038e) (w 0x4bc40d80bb0226 0x44e143818512e2 0x37e2097c371051d 0x126a0b2c02b0ab6))) (q (q (w 0xef45ec41c78c3e 0x14720f0c5150596 0x178421785df0b56 0x7ee2b2814b02ca) (w 0x6240d6853b0e81 0xa9c0b28837001e 0x88c1c98711141a 0x20dc41d85a909f6)) (q (w 0x1d94015880302ca 0xcf40f0422b9066 0x20942b2822b03f6 0x126c0e3807b0296) (w 0x11c0bf814b0546 0x684172414b8056 0xed20e3c02b181e 0x161c16a8aa70636)))) (q (q (q (w 0x12cc20083f107e6 0x26b450a882d00aa 0x1b9c22f847708e6 0x14f45358645121e) (w 0x52c052882f0f62 0x20dc007837f0056 0x1fe43c584c502ca 0x6240d681c70e82)) (q (w 0x303c15182a704be 0x159460740558056 0x25f4324883303c3 0x2940b288371076) (w 0x154108802b0296 0x5bc01181868297 0x71c5db82a502d2 0x303c0a58241048a))) (q (q (w 0x15602a802b02fe 0x1540a5c07702dd 0x11e015804702fe 0x156015857b03c1) (w 0x290c2df8d8b1059 0x38c19385a706be 0x115c1fa869d1376 0x20d429e83a70752)) (q (w 0x20cc16d8165106e 0x294050878b001e 0x5fc02a86c109fe 0x15fc01580470af6) (w 0xac02380550d82 0xac60785610af6 0xeec401400f8af6 0x5fc007827f008f))))) (q (q (q (q (w 0x20411889d280ab 0x13ec1c3405580aa 0x154007846e82cb 0x1f4202ac167001f) (w 0x37606b80dd1bb2 0xc220b3c3ad1135 0x3c085804b06fa 0x71e007846a82ff)) (q (w 0x5e209dc00f0275 0x3c2854179801e 0x7ee3928de483c3 0x1882115c00f05c1) (w 0x3c33a4231801e 0x77e00781de8467 0x1662066c21b0199 0x3c14c423b801e))) (q (q (w 0x9fe0078296848b 0x80a141c00f0525 0x3c1714203801e 0x8160078204850f) (w 0x2bd2147c00f0949 0x3c2544293801e 0xa5e0078718852b 0x1aea14cc00f08c5)) (q (w 0x3c0c242ab801e 0xab60078468830b 0x1242157c00f0905 0x439d42b1801e) (w 0xb2e00082fa8577 0x1a1216ac001138d 0x425e42e18002 0xaa600082a885c7)))) (q (q (q (w 0x6a172c00f09d9 0x3c1eb401b801e 0x25e000809685f7 0x147a184c00f0ced) (w 0x3c29b433d801e 0xe4e0078540867f 0x3482021c0010085 0x3c2bc439b8002)) (q (w 0x3c0008a528753 0xece00786e0875b 0x1ba21dbc00f0b15 0x3c37943bb801e) (w 0xefe007859a877b 0x12321e1c00f0b3d 0x42a343c5801e 0x78e00781e287af))) (q (q (w 0x1f521ecc00f0925 0x3c11743dd801e 0xf7e00787f0845f 0x172a1f7c0011259) (w 0x3c42e43f7801e 0x101600784ee87fb 0x15c2211c00f0c1d 0x3c4934425801e)) (q (w 0x10c60078d9c885f 0x174221bc00f18b5 0x3c4954439801e 0x111600085d88887) (w 0xd42225c00f0bd1 0x3c18a4351801e 0x11560078a18862b 0x146a0e7c001039d)))))))) (q (q (q (q (q (q (w 0x3c0f24457801e 0x566007815883cb 0x42a17ec00f05f9 0x3c025410b801e) (w 0x116e00785108097 0x180a095c00f0255 0x3c0bb445d801e 0xe56000839482ef)) (q (w 0x130a230c00f0c21 0x3c3c34463801e 0x79e00781e688d3 0x7f2093c001024d) (w 0x3c2f841fd801e 0x3c0b1446b8002 0x3c0c141638002 0xa600780288307))) (q (q (w 0xa42237c00f0c6d 0x3c0d34291801e 0x60008dd0834f 0x186a180c00f0601) (w 0x3c0d74477801e 0x5f6007817c835f 0x1c223cc00f0c61 0x3c0534071801e)) (q (w 0xb6600782d8814f 0x5b21a7c00f069d 0x3c1f3416d801e 0x1206007865687cf) (w 0x19321aac00f06a9 0x3c3294483801e 0xbae00782ea890b 0x18ca246c00f0ca9)))) (q (q (q (w 0x3c3144491801e 0xe600780388927 0x1f208cc00f0231 0x3c057407d801e) (w 0x3fe00780fe815f 0x121cbc00f072d 0x3c0334005801e 0x576007815c80cf)) (q (w 0x80a007c00f0225 0x2ec089c13b0cce 0xab224bc81b0036 0x20c478449b8d52) (w 0x12860e0822a893b 0x12ca252c1790ce1 0xbc11544a980a2 0xac071402f8532))) (q (q (w 0x49e266812681c7 0x2ae225ec02b0209 0xac04444c38056 0xe3e1c7836a898b) (w 0xe72129c02b04a5 0xdc41c9439d8056 0x12cc0f984b68993 0x71c2c488a683e7)) (q (w 0x134e11181770456 0xfc426acb2f038d 0x1262d3804889af 0x33e3a880cf0ef1) (w 0x136644882230ed9 0x217a270c09110e9 0x117c22844e7815a 0x1efc0f289d288a3))))) (q (q (q (q (w 0x14a0f2c6b10a7a 0x79434044ed84b6 0x26042b1855d0aae 0x39427641e5827e) (w 0x242276c0e1056e 0xf9c297887506ce 0x1b7c35880710976 0x20f2048c67b055e)) (q (w 0x155434081951832 0x4041e181890122 0x79433d813f03f2 0x24607084ed0036) (w 0x2b465a86bd12f5 0x13be33d855f0f7e 0x1efc273c31709cd 0xf9c29788750ab2))) (q (q (w 0x2cbc27786b10976 0x19ec15786df038e 0x79427680911012 0x115a048c13f01c2) (w 0x1ac43df84bb09ce 0x13b404885610ace 0x79433d80e1027e 0xec41aa40919302)) (q (w 0x9940b183be83cb 0x47e08f82e082c7 0x8ca22bc5610035 0x6f41ce44138826) (w 0x20c232897a8977 0x16a40bb44e7813a 0x13be080820289db 0x27c60644f78cce)))) (q (q (q (w 0x1fd400d4501813a 0x142e47f891c8a0f 0x143608180c50106 0x143e416808317e9) (w 0x13b441d450d8a1a 0xe9c2ae823489db 0x161421c87e10d62 0x8d63df846d0766)) (q (w 0x14c29f82b706a5 0x97c136823500a2 0x39409982f304ba 0x27c04880ad12f6) (w 0x74a11ac08311fe 0xa9415181b703d2 0x30346fd823504ae 0x16437a41d38a1a))) (q (q (w 0x13ac2ee84ed1076 0x20d429c83ff0146 0x1b9c38d86af08b2 0x20ac413882f0f62) (w 0xf940bc81c7106e 0x12cc22f80510792 0xe6450981a901e6 0xbcc55583710746)) (q (w 0x25d4054803f007a 0x44020809d0156 0x40c015802d03a6 0x3043c540418a1a) (w 0x40c04e80a38e82 0x88c1ee41d38082 0xe746fb898483d3 0x104051423584f2)))))) (q (q (q (q (q (w 0x9541a443998206 0x15cc111829507c6 0xb045a284010856 0xb415c82b70586) (w 0x143407181030056 0x16d42d983ee84ab 0x5dc3d889d1106e 0xdc441d81790dce)) (q (w 0x10ac0798339022e 0xcda1a4c4010852 0x89c13c825f0766 0x117c23f807501f2) (w 0x1341a484b3096e 0xb40e9839904aa 0x5d428681030056 0x11b40fe40f98082))) (q (q (w 0x23fa0e9c5c30766 0x2a404180130182 0x10607c80410206 0xb041f485730a69) (w 0x6c30f825481f3 0x6241dd42558082 0x14e41278ce9054e 0x1efc07680e90026)) (q (w 0x20c34080e50122 0xce408b8357069a 0xac214842b01e6 0x3ce27a809d009a) (w 0x1d4163847d098d 0x13407984b3096e 0x187c12a80a300eb 0x143408180410036)))) (q (q (q (w 0x25940b4894e8147 0x1fd45b981ad0136 0x187c12a80a30106 0xac28680410036) (w 0x1d3c2b282d08083 0xe7421583530356 0x80a051c09b035a 0x1d3c16840f393aa)) (q (w 0x7f43d141178966 0x1c0ad8a9e83fb 0x56e21684b70966 0x14fa12ac39b01cd) (w 0x102168c0e5129a 0x3043c6404180f6 0xd2060c08f0e86 0xd60318065026a))) (q (q (w 0x10404e81531041 0x6a032c07b181a 0x61c00d41358ab6 0xb8630e82e0830f) (w 0x25fa19bc0a900c9 0x194041804108f6 0x3b41684041866e 0xb4610d811280cb)) (q (w 0xf0219bc21b0405 0xf1c073849f02c2 0x1c5c04b82cb173e 0x17ac5cf40978b66) (w 0xe2c04b83850886 0x1b9c3848221042e 0xab40bc83f71376 0x27c41a40978816))))) (q (q (q (q (w 0x5862da825481cf 0x1dc35880a91069 0x39c3d080c50ef6 0x22b4233839301cf) (w 0x1dc14d8de6842f 0x17a110c0e70466 0x17e12384410312 0x178432f81f519d1)) (q (w 0x1104151816b0546 0x227420588e1048e 0x7d6110840100f6 0x6a110c4231115) (w 0x20c35841818302 0x126461c82558156 0x88446e429b83ea 0xa6c073855b0ace))) (q (q (w 0xa6e07382968443 0x222c19cc37b0655 0x156c46e88ad01ce 0xc0a110c5670442) (w 0x80c1ff821105a6 0xc0e2008c390012 0x1c9462087f919d1 0x1d4c24087a11c22)) (q (w 0x199c5368303090e 0x5e409d81850d66 0x7d43bd80e70932 0x2354080855911ba) (w 0x2064110801b0ac6 0x155c46e42218056 0x30e418a842311aa 0x7d40738499113a)))) (w 0x954181c2211116 0x100409488dc84ab 0x222c07382330f52 0x4a611081790d66))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,247617327739620402358680616994),(1,9187320822454533054599),(2,75259875432023019672231986),(3,68010231782592303374811250),(4,1728719),(5,98967590600839),(7,614090803521155609590000640032),(9,79174099320848),(13,1425454),(15,109962371203209),(16,29319845736440270149992480),(18,34156102444244242884984849),(19,1035928528602734689),(20,2089335806503787954654319904825350),(21,1581239),(22,12214255649),(23,7748177509190992330807),(24,12215099446),(25,9187491980132503199888),(26,7674746338161263214726),(28,35738154893360),(32,1761313),(33,47189622319123981246824399612831473670),(34,235859404849239),(35,14698364982),(36,124252666609747),(37,7600761199081552543776),(38,1013428127551471773),(39,14362001441),(40,995415378846400626),(41,124258908258418),(42,311),(46,864793941785714721),(47,111230362855978224082362448),(50,1116999369477898354),(51,70730204191755526925606976),(52,1121520016166502557),(54,8302030249098034733250),(55,1035930172567969831),(56,579425458335422223084186812463),(58,557138004599431401567939657872),(62,8265123232005696913440),(63,8043645193034236928064),(67,1085491219684065304),(71,702645114417717281),(72,11476746374),(74,75263934296753965173850257),(75,2454451367926491712931841362378785),(76,1008911882130784289),(77,1013428126678753425),(81,557138004599431407616461570193),(82,14362787926),(83,69520835506133846121111594),(87,8855301948767379775520),(91,106393515591103980252037152),(92,846820508149536170097108516951),(93,8855473083357954695207),(94,116561924391106),(95,1013422628717961364),(96,7084252369418885275673),(100,837755302262349857),(101,1013426478418354370),(102,11806208971389616201745),(103,8486186900221437157409),(105,32702437332454480851705718958408879864043574444066),(106,9262120995),(110,1612415116274950179),(111,106663836205190),(112,106664104640646),(113,12953534643),(114,15234842758),(115,128649974784033),(116,106663970422918),(117,106664238858374),(118,106664775729286),(119,1008911882130751521),(120,1116994972370346041),(121,767592345856524664549379858479),(122,103372345069028727178813531),(123,105565599793213),(124,123709488128120),(125,97863179329587),(127,1396182408629633049),(129,14429650968),(130,105565398474816),(131,1121520016837673154),(132,788223404620783751),(133,7895909108658951815200),(134,1085491220020125890),(135,873799495061987466),(136,1116998273187889209),(137,3758546982),(138,9187559539076595622088),(139,8486515702584237998225),(140,864793387063509024),(142,12618117938603604238415),(143,2292159898610742275262346529480738),(144,788225053955506321),(146,8043645190834743615543),(147,4132543599405718667321),(148,75264266216524806125002844),(149,74962256262181963698995232),(150,101716571013289),(151,113812741693515),(152,1121515617918664857),(153,1013429776818602129),(154,1974318),(156,1085491218274820249),(157,432),(158,128103306305670),(161,106115422879901),(162,30225064158939170161885194),(163,262473513724727971823355183114),(165,14698365081),(166,856725237389638863760793460790),(167,873801143792525446),(168,132503701987442),(169,837755302798958625),(170,1053937981860438154),(171,1053944579802652841),(172,3948067152569081397327),(173,1013428126678720626),(174,544988887400054809),(175,103915929821352),(176,2454461270237769477872323538518050),(177,3689785699642175127581),(178,13872496541113814548536),(179,8486511197880870289497),(182,4464621029226963460152),(183,14698365062),(184,9187491979033058680977),(187,544999332492271641),(188,413),(190,36574175403863393710907425),(191,37222724827711275799777736282075684896),(192,1121502420356177966),(193,508960089508675613),(194,420),(195,96768433111086),(205,1008908581314101281),(209,614090802119094909275252056096),(210,9187491977934554128578),(211,8855491110955570176048),(212,1013426478418247825),(213,123709555335313),(215,11806425149670160793647),(218,1085495067303846033),(225,12987016787981637378080),(227,428),(228,1085491219952844953),(229,5756068774016036118561),(230,1121528813467689154),(231,15052993577442018517068),(232,12550856818),(233,5755929149781794578492),(234,7158205994295448969391),(235,569508639911113083534869594227),(238,1540297598853234713),(239,63228093358167),(240,53332220182560),(241,436897546729095197),(242,63228026216518),(243,62129386946608),(244,4464621029226359218201),(245,1008911880117485601),(248,121510666248348),(249,1013430327178813634),(250,1053948425945301089),(253,72542670430830504809996400),(254,1117024659453141020),(255,1121502422503882887),(256,113644783112539811334512668),(257,170428060852262),(258,170427993702438),(259,56826413437437686773571754),(260,8634112177563386011744),(261,6936818044912748806259),(262,1008892088639684641),(266,75264487744117670560833736),(267,8634058069495463411741),(272,9187532504832567754849),(275,75264487703576477149823091),(276,127005874454574),(277,3758546994),(279,63779258589276),(280,292766964819165209),(281,53332488683552),(282,614090802156006471751007666320),(283,1013430876330541209),(284,188030649040983),(285,11437526317883374034969),(287,7626800098753644282063944331755574),(289,7084252361721633316897),(290,1441187618644951072),(292,1116998272919207993),(293,1013430875457790097),(294,1558366973212639306),(296,544971292731113504),(297,1116999372497830022),(298,9187532511429637521505),(308,1585320401255989280),(309,1121520016233611421),(312,1013416579323601041),(313,136902151209131),(314,8855365002463449587776),(315,9150666053128802877545),(316,74962256122560483270262928),(319,1441187618913386528),(320,34155991687204313848209440),(321,1441187618913452080),(322,98967590625448),(323,1441187618913452064),(324,1013431426891710658),(325,1121528811319828633),(327,35737349390365),(328,63779258458189),(329,1441187618644819997),(330,66528171720760),(331,53332421574688),(332,66528238829624),(333,1053900593431273560),(334,8302030247998388715677),(335,936854837177720977),(336,109412029935226482185691215),(340,36272091640008665385730100),(341,508960090381549647),(342,416),(343,424),(344,481935743771099215),(349,14942407690241203429452),(350,1080966171660525647),(351,9187514500331140137155),(354,1053965471060451424),(355,1013431425616593053),(356,1085484072456175761),(357,1824012830304206920),(358,8043744285425212391538),(359,1013428676434567313),(360,35737819201561),(362,1747451636638908488),(363,123159933321309),(364,72543814282106354799935520),(368,247613398103517349159771635746),(369,7707612789455434058513330266013768),(370,4243215057748501389391),(371,131955824869488),(372,8486475169637500305608),(373,62129588371516),(375,8265105228602035347534),(376,487304290122605574901487157182466651111458),(377,123709689503900),(379,1008911879848075288),(381,14020966698481915174944),(382,5906292806),(383,8486322008206566809616),(384,5030631862445970836595770831593519),(385,9187532508680858452065),(386,136903225057395),(388,62129588469840),(389,71032509456158976296632434),(390,4464404825654161514513),(391,1080969473349263407),(393,454634856505789181738788928763192979030086),(394,56630755123279),(396,2398324453402418028561),(398,136905640812658),(399,9150454355355390771352),(400,1121520015294005401),(401,9187564034978970435768),(402,1017933926738837618),(403,134155586650226),(404,12953452605),(405,53332421509152),(406,70730462473201303583596658),(407,75264524637605818315497672),(408,1121520015293784209),(409,55497419007054343473973257905663180870),(410,995415378242396298),(411,1396151622304055321),(412,508960090314367008),(414,517972787932479526),(415,63779392733266),(416,134155586912370),(418,1117015867520909405),(419,134154512908402),(421,1585320401054597152),(423,11806461178467179749408),(424,66528171884636),(425,1121520017038917777),(426,5839142982),(431,1103488024061608092),(432,1558308699096408093),(436,1504246261309063238),(437,1121528813467697346),(438,1085491220019953817),(443,1585320401323098144),(449,107214867447922),(451,1693419987324829752),(454,1121520016233693378),(455,1121528813467484317),(456,114861530536289277947248697),(457,53332488618016),(458,123323420558933362301591584),(459,2434171436923259975317096075903008),(461,1824012831176761416),(462,9150454357554413928600),(464,9187496482082192269426),(468,7785513052),(469,15235506391),(470,411077715827796721407849408258558233034758),(471,8486466157489234174016),(473,66528171753532),(474,2332724718724998253256490438705158),(475,801703412009492540),(476,916177787583101432530488442964),(477,508965587066945553),(478,62129588273200),(479,35738154827808),(480,208914457788476),(481,26391433527334),(482,63778184716348),(483,1657386792527921200),(485,208914994790460),(491,7707602885330583078687521311957064),(492,8855473049823051710520),(493,1585320401323032608),(494,544997684231733304),(495,4464621029226963468367),(496,9150562459341049888951),(499,517976086736068650),(501,34156102421720198575005713),(502,1585320401323098192),(503,911160443089425731869303242786),(504,188022394642514),(505,188022394642502),(506,188022327492678),(508,208914994659388),(509,136905641074802),(510,53332219789341),(514,72543149938081230081458264),(521,544988887400488992),(528,1657386792259289136),(529,508960090113040416),(530,36574175444400737622622240),(531,15436898419),(535,544997684231667760),(536,8043645160598039691296),(537,34156102421711951902400544),(539,4280058992004220321821),(540,6174761042),(544,136902151110809),(545,544988887400505424),(546,15052993577442018426905),(547,12987016787981838704672),(549,35737886392352),(550,1558361475721683018),(551,1017928977057505394),(552,190230343409738),(553,1117016966630621298),(554,63779258589244),(555,1925166),(556,114861530536284879497953360),(557,35062427847037849965035552),(558,35738154893344),(560,8634085146068742013019),(561,508942495779250208),(564,544988887333396560),(565,20106865615957339651758356902892077090),(567,508965588275159088),(570,886401642377635721902182555727),(571,544988887064903712),(572,70730646652354481600380956),(577,63228026224727),(578,8855446074959296397344),(579,12987016787981636993041),(581,4280081524298156048416),(582,7748434218219788238904),(583,871584748658485019619367772192),(584,8634112156672664846374),(585,8043708259922432843818),(586,14429929629),(587,8855473083362115977272),(589,347),(590,131955825270896),(592,12012945463),(593,124259646742642),(594,321),(595,124259109585010),(596,8302016736649750888562),(597,1053955572166901807),(598,1121520566459342962),(600,104580385368306145383096399),(605,74962293016047529969778833),(606,12282208320),(607,194621209362531),(608,194621209395299),(609,1116998823077904536),(610,117660697428102),(612,114905475416096),(617,4464630028179209642009),(618,343),(619,5906292818),(620,9150512885651294593079),(623,9003029041347177382002),(624,13087146062),(627,981902926803640413),(631,1396172513092231215),(632,12987052816778924843040),(633,837753101695262775),(634,106114617548957),(635,1950115267258802223),(639,8338914727845095194738),(640,1761437),(641,13577312604387052888081),(643,106115221299246),(644,9187577556224219463794),(645,1097756),(647,15034146912),(649,1121520564580032626),(652,1053928081825964123),(654,1080992019110232232),(656,122105197422654854925770786),(658,1117015867253014617),(659,986394433749975220),(662,819754099772031030),(664,13208413754460270772294),(665,59487983428382150590640564383324520527),(680,11142342363015744405542),(681,131957301805228),(699,1121523313761656947),(703,1017928976990388338),(704,616567892931419408538531381442),(706,58829979639837),(714,134704738500723),(715,299615645461891771489036132384),(718,1017933376915914866),(720,206716307021912),(728,34760565381070958293868591),(731,13724918087124272185396),(732,871584749913088801011032358944),(733,113648177709826069249294392),(734,1121515068766822581),(736,871584749101432061770966245408),(739,940945655496914586780666634288),(742,292764765259038737),(743,75264487744117670493724786),(745,75264487744115471537471603),(754,481935193746874447),(755,36574175471412439178207279),(759,16376160370),(761,1121515067424546930),(762,292764765258981393),(763,1121523863517569138),(765,96722920708922994317451296),(766,8043483061248158343201),(767,1504253408134668358),(770,1711431637659377756),(771,107212048482320),(772,869297544567799922),(773,11806425149669288181789),(774,911196411547415061556221181999),(777,1666451723256750181),(779,8338910223695779127410),(780,282280554021248159845097685010),(782,15089887040847405711394),(783,14429937839),(787,3547439),(790,15101198425),(798,1540284404713799705),(799,61146921975065661993044060364001869858),(807,118761684885575),(808,886435798775119776134854410287),(813,14429896758),(815,136903694753961),(819,3547447),(820,14698332214),(821,119309226369078),(822,3285347),(823,9262121061),(828,3547457),(829,126453099315302),(832,131950657454192),(842,6494028618853308776584),(843,3514703),(844,3187027),(847,13577312603837364183087),(849,436884901674221593),(850,136902151200949),(852,3416411),(855,3514715),(856,128652122570858),(862,12618090917005437362255),(863,15100256345),(864,15705358563),(865,1859759),(872,66498742345067553988214924),(877,100617260679225),(878,3416427),(879,3481963),(882,1053968769125081187),(885,1585320401054203933),(892,3449203),(894,28724166703),(902,15101296841),(903,1121528812863414441),(907,1657386792259428429),(912,299615645461891771488432029721),(913,106115490029721),(914,106114483200145),(916,4464621008333423632416),(917,508942496047685664),(920,119859250954333),(935,123709555286161),(943,83572145831960),(980,12987016787981905813536),(985,13577348635934797389872),(987,8855446079355061403737),(991,113258959781966),(992,1008911880117026877),(993,123155839500384),(995,1121530461929537689),(996,123154564431968),(998,222109000089699),(999,131956093272176),(1001,1080987069696835665),(1005,119861331804371),(1007,15089887047995372142626),(1008,136348703965304),(1010,1035913683047817277),(1014,111225640025577860217970735),(1015,702640711069573136),(1017,824212062485094428),(1018,106115221545105),(1020,106115221594269),(1021,594278926599015239825683587153),(1060,1558308699163549783),(1098,9187491977384999534737),(1103,1540284404713701401),(1142,9187577554575019221164),(1144,131953945788528),(1146,9187577558973267247304),(1154,11142297321521979711530),(1155,9150598488137800417432),(1156,837748703111946289),(1157,1657386792259280973),(1163,927847086018789423),(1165,104580717454789901032243264),(1172,3481959),(1177,136902151102633),(1178,8855419053355559501905),(1182,8597218685024632193230),(1183,11806425149669892284448),(1186,927841582420713489),(1188,9187514482735061278822),(1190,106664641511558),(1191,6826115059173484216454),(1192,13577348635934796931113),(1195,13355951674954057736271),(1199,4464630029828477091865),(1200,132506252411087),(1201,117657006293078),(1202,851282596570955932),(1203,3514721),(1207,132506252411081),(1208,3449143),(1210,123708951314577),(1211,3383643),(1213,119856029548634),(1214,1117010367815549017),(1215,105562378387520),(1217,12483534982),(1219,869296995013394588),(1222,15906381997),(1226,12214911030),(1231,1080977169931051089),(1237,3449175),(1240,100064820248630),(1241,15101239504),(1245,3416445),(1247,9150593972441799458873),(1252,869293696008462448),(1253,12885999680),(1254,614090803336724210853124178064),(1256,1080966174814380079),(1257,12550455386),(1258,8486511180284925698087),(1267,1558308699096408138),(1278,1053928081825734717),(1279,13208413754460270542886),(1284,30225396227355194209665034),(1286,3481969),(1297,8486484158686758821927),(1305,1080977169931173935),(1310,7121280980949899911313),(1311,1711434386572542012),(1312,13208332681418425950255),(1316,136351992299640),(1323,9150548930945954291766),(1330,120409409241152),(1331,100949475365906288218857546),(1333,1657386792460615728),(1334,3449191),(1335,131957301944492),(1341,136904298914000),(1345,113813011087441),(1361,12953493680),(1362,1080970025589129360),(1363,1630365194696540234),(1368,9150269683578593550423),(1376,15101264077),(1377,1117016417008984216),(1380,113262181089327),(1381,124526480408516941180502096),(1403,96718234826095207838384153),(1407,1558304301452582991),(1408,118203473354823),(1412,13577312604388663763017),(1414,873799495061684358),(1415,13577312604388730871887),(1431,3514711),(1434,12282052694),(1436,118761685926023),(1439,117659959230603),(1449,8486331036855090659496),(1455,15235211402),(1460,1558304301117038671),(1465,106115489980561),(1467,119857036214362),(1468,1117015867252736089),(1474,12953550905),(1481,16617195862012337906097615151594356742),(1482,1666466560019808338),(1483,936852638154465425),(1485,8855306451275415355536),(1489,132504104689837),(1491,136903694680181),(1498,132504104698001),(1499,102266662387880),(1502,1974499),(1507,14020070494803673833564),(1508,1630361895557636173),(1509,927820697337643055),(1518,1121523865061171353),(1521,4464639043075850993704),(1531,15033483360),(1542,14429929610),(1544,1008908581582119003),(1545,1080981022584717456),(1547,12322906976431257542726),(1551,819734302320672815),(1556,119857237205085),(1557,981897978128842799),(1559,7600743172038122463310),(1563,1013429777423040668),(1571,8855364996965891448886),(1578,1711429987989159996),(1589,108202698242195238399959087),(1596,15100256337),(1598,14020034461607131578397),(1604,963872585040011353),(1639,136903225057464),(1651,810742502202212376),(1652,1053941280395296874),(1655,927840490828922958),(1656,8486430115490425069607),(1660,136905372475561),(1663,8265123215511814979677),(1665,5756032745219017154593),(1667,702645114417979425),(1668,810742502202146832),(1670,1035926881885814886),(1671,9150620988537844391975),(1672,1008919575893114927),(1689,12987016787981838319633),(1705,136902151151773),(1713,13872496542763753201720),(1715,58337533795941579737931910),(1730,132506252443793),(1748,927827290380312637),(1749,108202661326189092844003375),(1753,6715299469142836846608),(1761,1080949679992610877),(1763,927827294809350172),(1772,13208332681419566997542),(1777,810742502202245148),(1778,1080962878159519856),(1785,886401642303803698614343491631),(1789,106115422855313),(1791,981883686357368922),(1793,1116994972370608217),(1795,54408008319310178454085665),(1796,1116978477548707933),(1797,1080949679992873053),(1798,1008926175781945437),(1800,136902151053457),(1805,8043465042452072341537),(1811,936854836976165004),(1819,96766755168392),(1820,1035941173657387055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100420a8ba707ad 0x85c11987a905ea 0x9046a987a108ce 0x5e438d86b3118a) (w 0x7d43bd8255115a 0x90607382211116 0x33a43a981b3053d 0x4a41b8837d11ba)) (q (w 0x1acc23382170f52 0x222c12a88ad02f2 0x4a612080e70442 0xc0c09485010f41) (w 0x238420e829a8253 0x85e0fa877b0252 0x1e8410b80a11159 0x4a40ae88e0842f))) (q (q (w 0x11cc07381f50ef6 0x6419e4129842e 0x6ec1664017802e 0x6ee02b801a8033) (w 0x3ea0a4c1490035 0x4046d582050382 0x71c022802e81f7 0x11618a884a805f)) (q (w 0xb5c11941f5907e 0x26ac24180b8842f 0x102418940b9830a 0xb6c3d4837b0806) (w 0x209c417848514ce 0x235a110c8371066 0x782120c8890846 0x14942424255870a)))) (q (q (q (w 0xa7e1da83548537 0x56204bc4fb012d 0x239446d88e106f6 0x224217ac8911166) (w 0x2342181c7a909e2 0x3dc22e43138b42 0x1494134433d8422 0x10944164349905a)) (q (w 0x6a1a6c83b0222 0x193c60b43578aca 0xe6630e81ce8717 0xdce1b9847107b5) (w 0x18741dac4450729 0x23921e4c373044a 0x2c3a181c4f10606 0x1f621ebc4cd099e))) (q (q (w 0x171a06bc0d70aa2 0x25441ba846b051a 0x20dc29e81950d3e 0x20bc413883b106a) (w 0xf8e0bc871b0dce 0xf721f2c4611149 0x117c18543f78802 0xc2e0e187a90802)) (q (w 0x102c08e81c311ad 0xaee15d87cc823b 0x104027840f02f9 0x6760ce824482fb) (w 0x209a122c32b1055 0x8640ce42bd857a 0x178c191893c833b 0x23d41d38b948647))))) (q (q (q (q (w 0x1d3c14442e985d2 0x9a449a43ff8966 0xb1400d434b8696 0x103e21e8288858b) (w 0x224220ec3fb0f8d 0x25340294425985e 0x69425a44298012 0xa220d2c1f30512)) (q (w 0xa261ff83530876 0x10b625a870d0749 0x22e2073c0e71171 0xe04171443d8252) (w 0x95620c8254888b 0x25e0208097009d 0x224426c842502c9 0x209a0b2c88d1112))) (q (q (w 0x1066419882b0d7a 0x3fc41d442589aa 0x11c6080876508c3 0x20dc3b281e91075) (w 0x3fc3b841e99066 0x3fe4598a2316ee 0x1dc0418c8907f9 0x284416816f0f16)) (q (w 0x11f62b3801a88f7 0x2edc3fc8c1118a9 0x6dc0d8825f106e 0x6c615382a3037a) (w 0x80c08085631065 0x199c41581b10422 0x10f40bc871b0276 0x11ee2af847b08fa)))) (q (q (q (w 0x121c23fc559106d 0x5bc03b80831912 0x20b40e389670e82 0x34cc05d448188f6) (w 0x1ec70140bb85fe 0x9141c4847e890f 0x120423d882d0e82 0xd261a4882a8713)) (q (w 0x1b0401580090afd 0x17cc1458bb68013 0x20ac13484011912 0x844101428b99f2) (w 0x11fe015880288f7 0x65c01243898712 0xb6c1eb8332804b 0x1024201837b0f52))) (q (q (w 0x1a0403b877c8667 0x120603b867a87af 0x1e7a25ac0ab1819 0x13360c184c78142) (w 0x148c25a82211051 0x71c4b386970892 0x8862aa882d0712 0x912267ce030909)) (q (w 0x20b41c48221057a 0x135621288288443 0x1f82110c5550441 0x1dc1ce44d98816) (w 0x13ae050848f037a 0xc0c1a2840b0695 0x8862ae8220868b 0xe2414d807b099d)))))) (q (q (q (q (q (w 0xd2e0508e088537 0x133e2ee84f90611 0x169c19f838b0771 0xbb416a8699099e) (w 0x10041e98bc905d2 0x1b9424282bd0f52 0x259c34b882f106e 0x1b740c286f9038e)) (q (w 0xa7a16ac3e9055a 0x10242ff831b002e 0x121416d8a670f52 0x1a5c4178833106e) (w 0x29b406e81c712ce 0x260c03e4017830a 0xb6203ec08302de 0xaf4200807d00be))) (q (q (w 0x5e43738837090a 0x17e41683890536 0x20a425a83650489 0x20cc37285b11482) (w 0x156c00d8a6d104e 0x155c21e882d030a 0x17e02f82210712 0x1c5c1cd84130595)) (q (w 0x40427184c10d8e 0x95427d85610036 0x2224442888d1122 0x1b9c291805f0712) (w 0x1f60c28a6d02f2 0x71c4b38b2f0239 0x2ac18582e6823b 0xb5a110c1c712ce)))) (q (q (q (w 0x91641b87a909ce 0x17c08e88290442 0x20ec03e81c712ce 0x17dc293407d905a) (w 0x4761238c6b09f2 0x47608e84cd11ad 0x227c3be83330845 0x259c597869705b6)) (q (w 0x9560bc86e7038e 0x47412a81670481 0x148c22482211052 0x158400d818514da) (w 0xe2402f807d104e 0x71c4b3824480fb 0xb6c07d8354823b 0x614536813b0cce))) (q (q (w 0x235c19c88aa82cf 0x1f408e882902ce 0x158400d8389104e 0x1f62aa855d105a) (w 0x1f3a08ec3ab09fd 0x209a110c37b00ee 0x11dc1a542418712 0xdec0508e0a848b)) (q (w 0x4744148303048a 0xac0e389670482 0x472120c05f0712 0x10042f9411d8056) (w 0x91c110898703c2 0x1fec1fe87a28443 0x284110810b06f6 0xe24120811d104e))))) (q (q (q (q (w 0x125416b410b80be 0x4760e389670f52 0x209c08e8aff115d 0x1abc4b383451052) (w 0xe4a08ec43d038e 0x2722110cc29057a 0x906220818908de 0x100432f846f1bc9)) (q (w 0x5ac12087d303c2 0x91c22082a30312 0x38440fd416b9aa6 0x5ac05b87d306f6) (w 0x8846a984951052 0x10f40e38967104e 0x1f41c4810b023a 0x3ac13d40b7905a))) (q (q (w 0x6f405582a703de 0x13ac050848f176a 0x2e5a085c8290712 0x339c5da81bd0592) (w 0x2841af824702fe 0xe9c18e863d104e 0x33e402984a7064e 0x2cbc4b388290216)) (q (w 0x38c36081c7064a 0x1f405b882d0aae 0x1702029c38900be 0x259c24a807b0976) (w 0x259c1a4410b838e 0x42e416810b038e 0x47613d8bb51a11 0x5cc19385d70b05)))) (q (q (q (w 0x1b0408e81b3054a 0x17cc2ab898701c6 0x209c200837106fa 0x30a467c82330726) (w 0x259c145411d892a 0x14c08581c7023a 0xe2403e80b7105a 0xcac407405380be)) (q (w 0x14e029847e80bf 0x5fc177407d904a 0x8043d3404b8096 0x1e2c70183fc816f) (w 0x47627b813a8217 0x19420b5c41109a5 0x20dc419883b09f6 0x5ce0c28a6d0056))) (q (q (w 0x1004259845f03bd 0x6ce1d883f102ff 0x7a20f7c37f02b1 0x100418a41fb92fa) (w 0x10fc01984b28403 0x88620080b88067 0x20cc41d8df3104d 0x1584120c01b106e)) (q (w 0x29b425a82459052 0x91212ac55f030a 0x28a13dc18514da 0x1bc23040a380f6) (w 0x158400d807b0206 0xa2e26a813b0cce 0x56c0f4c40103d1 0x91414580510966))))))) (q (q (q (q (q (q (w 0x1f42af818514da 0x26342a9424584aa 0xad416080910a72 0x4615c800d0022) (w 0x5cc00d4091848a 0x103c11b42458ace 0x91427f81f303f6 0x167211bc02b0d82)) (q (w 0x56e360815b01c6 0x7ea11ac1330469 0x5cc0ad8235009a 0x13611b85670036) (w 0x13ec0adc37f0611 0x4c3df86b10fc2 0x22c055807707ae 0x8d60d6801a8117))) (q (q (w 0x8de0a584b503f5 0x6b40498e370161 0x20ea049c7f504e2 0x20dc41a882708ea) (w 0xaec29841ad9052 0x242c1bf82db1596 0x237413b87531116 0x91637388c511c2)) (q (w 0x56e413815b0e81 0xe441b8862d07b9 0x95627d853d0612 0x9c60bc871b0dce) (w 0x224445981ef0eb1 0x24c122883704e2 0x20a40c28a6d02f2 0x29b40d6824100f6)))) (q (q (q (w 0x1ec4148237030a 0x12da049c833009a 0x1004120cac1074a 0xbcc41d822307b2) (w 0x1d608180a300ea 0x6c03a81ad1065 0x1340c28a6d02e6 0x20da03ac093046e)) (q (w 0x7a425940a394d6 0x13411b807500a2 0x13604981fb0126 0x21f4436825510e1) (w 0x1b9c38d804d10ea 0x1d603e809102f2 0x6c4c3810108f5 0x199c0508561154a))) (q (q (w 0x6ea048c2890276 0x24444487510ac2 0x12ca048c55f0512 0x24e2158a7b044e) (w 0x1064414842b022d 0x2b2408bc1c7165e 0x2442af85610036 0xd7471382cc82e7)) (q (w 0x14740d484890bee 0x38441798051022a 0x12a208ac33106a6 0x45456441ad8856) (w 0x157c0b985610036 0x692008c0110122 0x12ca048c1f30876 0x12d422f88290402))))) (q (q (q (q (w 0x20d43a0837f08b2 0xa240488837104e 0x440bc86e70e36 0x4bc22c41739066) (w 0x1b9439882d3154e 0x242488837106a 0x1b740bc871b0dce 0x159c00d806f055a)) (q (w 0x260b9801100d2 0xde41ba82670551 0xac422c82eb07a2 0x20d408b878b045e) (w 0x1b9c2e188371056 0xcc441381790e36 0x117c008800902e6 0xdfc1b4406f86a6))) (q (q (w 0x1d0418b895709ba 0x20ac413883502b6 0x71c34b806f106e 0x5cc00882ad0dba) (w 0x2094004c8330012 0x1554037c07d00ea 0x5ec279820280eb 0x12ec0c480a71076)) (q (w 0x156c050801b073a 0x156409d86670392 0x2da441a41178056 0x56e413812f9056) (w 0x71c357836d08be 0xb1a08bc1170ab2 0x5ce086829d12de 0x4d409d866708e1)))) (q (q (q (w 0x1d408bc833022e 0x1d6412806f00fa 0x117c0e386af02b5 0x15541b58559039a) (w 0x1bc03a882502b7 0x5d40aa406f80fa 0x5560d0801a80eb 0x6a0bdc175037d)) (q (w 0x5d45cd41a18d86 0x6ee0ea801a834b 0x6a0abc1570035 0x42400d41bf929e) (w 0x4b6096801a8213 0x2d4a087c10f0035 0x5d40eb41d582ea 0x7a6103801a83af))) (q (q (w 0x6a0f9c4f50035 0x5d413c41fb96e6 0x53e0a7801a8403 0x6a103c61f0035) (w 0x5d424b41218242 0x6e499801a82eb 0x2f2027c041009d 0x25c41b42278a2e)) (q (w 0x20bc3d8882d1076 0x91618a8164846f 0xf7a12ac0ab0901 0x1efc34087e109b2) (w 0x2ac02780770f92 0x5e4384824484e3 0x13c020827116f2 0x131a122c55f00fa)))))) (q (q (q (q (q (w 0x222420582ab08e6 0x91445b88db11ae 0x9162af807d009e 0x11a211bc23700f9) (w 0x235c455888906f6 0x91411b88b711b6 0x15542af807d009e 0x33e24080ce846f)) (q (w 0x9543cf80c50ef1 0x1d92122c8b71292 0x209c16d889f0296 0x13c0c289ab105a) (w 0x9140a5c55f00fa 0x38e2122c07d046e 0x157c22b82450296 0x161d880048297))) (q (q (w 0x13e42008bdd1911 0xaf42328c6b07da 0x1acc419882b104e 0x15540c28a6d02f2) (w 0x52c22b855f105a 0x1f40278041046e 0x4b403b824e8297 0xac11a8507037e)) (q (w 0x93c1388254825b 0x8d42838aa302ae 0x6fe09a802b08fa 0x33c04580a11a0d) (w 0x11f41628135037e 0x22e03e80ab0296 0x33e68380771a05 0x72c0b480230241)))) (q (q (q (w 0x7ec28380a112ca 0x33a0b4c0ab0302 0x2ac04581690142 0x22e0a5807d058a) (w 0x2a8c0ab815f0259 0x4b611a81fb0a0e 0x1f144558097115d 0xc4c09687d308d2)) (q (w 0x1c2416282f50816 0x13c23e808b02f2 0x25e03e814b026a 0x224058872503fd) (w 0xac0c08507167e 0x62405140898082 0x7cc6f240a38882 0x386c68384591aa6))) (q (q (w 0x6c04487d30146 0xb1421e8135012e 0x22c0bc871b0dce 0x22603e814b08fa) (w 0x1aa44158465025d 0x22e413882d055a 0x1e2c03b80c50ec9 0x1f4050882d02de)) (q (w 0x20ac10881b0812f 0x5e438d81010406 0x10f4044813b0cce 0x22641980970296) (w 0x324051c0771305 0x22441680b18336 0x4b61ab808980fa 0xa62097c55d0111))))) (q (q (q (q (w 0x644282839102c2 0x110c565853d031a 0x20ec41b82bd034e 0x1ec44178525105a) (w 0x5e438d86e70082 0x13c096812f087a 0x2242ab856300fa 0x2c47088a3c825b)) (q (w 0x1f40968d53105a 0x52e2b180888163 0x6c415582471911 0x20dc41380c91c1a) (w 0x10f4020882d1056 0x5e438d80890aae 0x25c03e812f025a 0x101203ec14b0162))) (q (q (w 0xb4029408996f2 0x14e015807d1012 0x132008c15b0021 0x158c02985590012) (w 0x9ec03ec8250abe 0x15742aa806f0082 0x46008805280df 0x359a04bc2470641)) (q (w 0x24c04188950b7a 0x932058c0530856 0x101c0e284b31726 0xfc400280f505ba) (w 0x2c405283b106aa 0x20bc41588270eca 0x14c03e802b0f62 0x25c0e386af165e)))) (q (q (q (w 0x157400840058aee 0x132008c82500de 0x20940298011022e 0xd4435f8294809b) (w 0x1d044e883ba80df 0x8e40524097906e 0xcb4200806d091a 0xd5c071809707fe)) (q (w 0x1f441381c7165e 0x1b9c38d839100de 0x20dc29e802b02f2 0x44026883b106a) (w 0x117c1d4406d80a6 0x25c0a0824b17c6 0x1b9c26d835712a2 0x14f4249883b02f2))) (q (q (w 0x1b74413882b12ae 0x20d441b8053055a 0x3261ab804c8163 0xa4420b841f0595) (w 0x25440a08be302ee 0x1b1c05887650192 0x20ac2498957097e 0x14f41c8806f00da)) (q (w 0x20d441d8837104e 0x1c6c373807d105e 0x136c15686dd02f2 0x1b60298011009a) (w 0x1b2037c0510219 0x136412804d0aae 0xa24036c09706ad 0x20d4029804d0012)))))))) (q (q (q (q (q (q (q (w 0x25e03e88270022 0x14c02680050011 0x99c2db4005812e 0x117c3c582eb0c0a) (w 0x170c02983530662 0x12fc336870100da 0xab438d86dd12ae 0x6b405285e502f2)) (q (w 0x209c04b882b000a 0x4403e8835106e 0x13400484db0056 0x134029815b00a6) (w 0x160158803104a 0x20b4419816d106d 0xf7424380a48013 0x20dc419882d0012))) (q (q (w 0x140fc81111076 0x4612f83be8013 0x20ca026c0051041 0x472029c21d023a) (w 0x16a42dd406d843a 0x115c036804c80fb 0x51a036c83b1066 0x1ec44198905006e)) (q (w 0x1344265858e806f 0x212c0b3883e812f 0x84c01b40b1800a 0x2bc0ca872b033a) (w 0x144178821106e 0x4ec31381790ce2 0x26201bc52308ae 0x26600280ef0146)))) (q (q (q (w 0xc142e940a3806e 0x2be2158a7b0966 0x150c2d784fd05c1 0xf041fc84210a8a) (w 0x12cc25b845f06e2 0x8641098765087e 0x13bc0ca821b051a 0x20bc4198821106e)) (q (w 0x1c6c37380050f62 0xdc09d866702f2 0x32603680a308ae 0x38e13a832b1085) (w 0x10fc06381ab0e81 0x115a063c1530f16 0x157c01b804f0162 0x10fc1fd88948163))) (q (q (w 0xcc425c81530a12 0x20cc4138ac91b56 0x115c0c28a6d009e 0xe0c01b855f0162) (w 0x32403680a303f2 0x1b60ef80a4806f 0x4c420e82270bc5 0x2c621f89608147)) (q (w 0x3264198dab104d 0x210a01bc555006d 0x924429876712be 0xde2ae803681df) (w 0x31a086c0e31089 0x14412882100d2 0x5c16a80a4818f 0xdc41a81f9104e))))) (q (q (q (q (w 0x264004847d105a 0x5e1308a088013 0xefc10981990289 0x2a9c01d80170232) (w 0x208441b819d07ce 0x20bc41986e5106a 0x1b740bc8671000a 0x1f200bc037055a)) (q (w 0xee002883b0222 0x1d040b8833102a5 0x31c21288270a06 0x208441b853d0076) (w 0x7e40028825106a 0xdc0bc87090dce 0x2600b804f0012 0xd9c1b8836f104d))) (q (q (w 0x2a9c34f82d30622 0x1b9441a88371482 0x29b40bc86e71066 0xdc15686dd030a) (w 0xd5c004c04d0012 0xee06c80d6802f 0x84c29e82630c7d 0x65449f872b0e52)) (q (w 0x1ec441a8821106e 0x19c400484db000a 0xdc00b81790dce 0x35e2b181a680fb) (w 0x1340ca8009105a 0x2641b8037002e 0x9ac0a9843f096d 0xd0c23540d9904a)))) (q (q (q (w 0x20ec0888bc712a2 0x14f41b8800901b2 0x20d441b81950d3e 0x1b9c0fc8005105e) (w 0xec03e81790e36 0xdc09d8627009a 0x121c2924009802e 0x20b40028821069a)) (q (w 0x8cc1ea85b6802f 0xbe4184403b845e 0xec000838503c2 0xe5c13087df0e0a) (w 0x1ec441680170b86 0x5e0028821105e 0x26c16787db0afd 0x3dc3a081a10142))) (q (q (w 0x20ec128834f033e 0x19c40ce8017104a 0x20d4002882102f2 0x1d0201dc1f9006e) (w 0x1a441383310a06 0xec2e1839701ee 0x19c4373819d002e 0x1ec400481f902f2)) (q (w 0x144108825105e 0xdc41a88370a7a 0x41718232802f 0xe141c082190e36) (w 0xef4231872b02f2 0x20b429e8729032a 0x20d441787b10012 0x20dc0028821006e)))))) (q (q (q (q (q (w 0x9ac07b4001802e 0x20941de872b06e2 0x1ca441d8195106a 0x40028821006e) (w 0x47a000c837002e 0x5f43d9890b0b6a 0x20ec08884fb1ac6 0x14410882f0f62)) (q (w 0x260bc87090dce 0x3640d4839f0429 0xd5420083cf0012 0xb6c2818741062a) (w 0x7e4419847d104e 0x2640028821104a 0x1b9c41a88370a7a 0x4027803702f2))) (q (q (w 0xa34101400986ae 0x40434f849f05d6 0x208441b80091066 0x4ec33381790dce) (w 0xdc41a8005105a 0xdc41680d70002 0x208441b8009032a 0x36441d4017800a)) (q (w 0xef437383710fda 0x20d441981790a7a 0x240ca8001006e 0x5c0028821106e) (w 0x1f64c180f68077 0xdc406c856307c5 0x65400b803b077a 0x208441b80010012)))) (q (q (q (w 0xdc00287b1106a 0x21d4394887c8003 0x10fc20e88948013 0x1df406187a2802f) (w 0x5040c589048077 0x35e09a80008137 0xa1c225826101a5 0x61453681790ce2)) (q (w 0x84c10c82f081a7 0x20cc080809b01a6 0x20bc41a88210dca 0x42b580050f62) (w 0x614536813b0c4e 0x144108053006e 0x156406440d381ae 0x61453680010dca))) (q (q (w 0x34c02780d7006e 0x34e1b881588193 0x2084029c0531075 0xf144154117800a) (w 0x178405285a709fe 0x209c1ca8401039e 0x1acc36081f90ab2 0xcec10982190c3a)) (q (w 0x209410d87650146 0x189c04d81130422 0x20cc08088350276 0x1ec441780051042) (w 0x20b408b80010192 0x46601b817901ae 0xe540e785010149 0x46407b8559104e))))) (q (q (q (q (w 0x20b408b80a30676 0x5e4359800103f2 0x86c3b28211104a 0x44c10982190c3a) (w 0x26c064882f0202 0x20cc09d862701ae 0xdc41a80051042 0x2b04051409b8f62)) (q (w 0x1d9404d8111087e 0x40408982110436 0x2094410883301ae 0x32400081f9000a) (w 0x28e20883148137 0x21c43a980170ef5 0x32604c809a802f 0x209c06c80d31055))) (q (q (w 0x34e02788351066 0x14e026805301ad 0x734069c0c701a5 0x14c02680370002) (w 0xde412809b0192 0xda029caff1085 0x200c000c0010aae 0x26e5848444806f)) (q (w 0x94a064c09d04a5 0x1e407840d78102 0x20dc088c46301b3 0x45e01b847d009a) (w 0x13403c898302a5 0x20401b81170233 0x2043e44117806e 0x45e2ac8116823f)))) (q (q (q (w 0x4b604080ab04a5 0x12f4097c07903d5 0x3944a683268263 0x1f41df41418bde) (w 0x208441b8081032a 0x11f400080051006 0x1fe03f81de80fb 0x29920a2c085006d)) (q (w 0x1f20a3c081000a 0x1fcc08f407d8ab2 0x4bc09880b3013a 0x47e11e83208167) (w 0x401680c70165 0x1f6002811700fa 0x1e464440c7857a 0xdc0a280c703c2))) (q (q (w 0x2ac418a40c7905a 0x11a08bc67b0f7e 0x1af43df40478002 0x21426a413192f6) (w 0x11e023803700fa 0x2562e780510129 0x2ae10880ab021d 0x1172096c12d006d)) (q (w 0x28407b81470156 0x2ae01b8825000a 0xe1a0a3c09d01ad 0x1e4042897d01e2) (w 0x13441d883309f6 0x20dc01b81790e12 0x1ac430286808297 0x117c2ee80810b4e))))))) (q (q (q (q (q (q (w 0x41c05e842d060e 0x1174039825f017e 0x43c6098211047a 0xcc4082809d04d6) (w 0x31c22b807d000a 0x61a039c1790e36 0xfc1798061003e 0x20da00fc079007a)) (q (w 0x844087801f1212 0x3dc1df845d0312 0xe8400280731042 0x11c06384570d82) (w 0x20940a580370156 0xfe03e8ac8803f 0x20cc078897d0b2d 0x21403c88371076))) (q (q (w 0x11e00f8037009a 0xcc400280f70e55 0x31c026883700c3 0x177a023c047003e) (w 0x2fc1ac86d103ee 0x79c05e82c709f2 0xc841b88c13199e 0x11c01f407384d6)) (q (w 0x7e1ab8825003e 0x7c0268111006d 0x1cc07b4047906e 0x118c12f821100c2) (w 0x31c02681950e56 0x1f400f8047000a 0x46200fc825106e 0x400f802d0102)))) (q (q (q (w 0x11e03c802c803f 0x120a030c005025d 0x2ae2fe807382fe 0x18a01dc03b109d) (w 0x178409e84350352 0xbcc01a40638bbe 0xf403183fb0352 0x1e41988289161a)) (q (w 0x3043b340358102 0x8a4402403d811e 0xed2031c001000a 0x9c3e440bf86e6) (w 0x9e04080268183 0x20b2063c2cb0a41 0x20406480790216 0x3dc51f40c9806e))) (q (q (w 0x51c38d845f000a 0x12dc3358d8502f2 0x324000801f0746 0x28c41441059076) (w 0x20fc03180851096 0x7c0e4876700fa 0x1d0c02b800510a6 0x41403e8005107e)) (q (w 0x1172031c0c9006e 0x18c00280f701e2 0x7c0e48037028e 0x2ac417240638192) (w 0x20a44bd87bf0cf6 0x4e40b98081013a 0x18c064801f00fa 0x3dc06c845c80c7))))) (q (q (q (q (w 0xdc031804d000a 0x51c01b406386ae 0x18c082803e8147 0x18c0a3802c80c7) (w 0x18401640c98002 0x18606480630002 0x6000804700c5 0x361422f80f70765)) (q (w 0x401e801f000a 0x1840648063000a 0x1af43bc40019076 0xc52023c76d0ee2) (w 0x1d7c33d8061881a 0x20a403e809d0f7e 0x1e42ab80850f86 0xdc000801f071e))) (q (q (w 0x7a031c0370102 0x73400f409d826a 0xd8442140c98002 0x3c600280d98f1a) (w 0x17840ea81ed03ad 0x7a082c01f0e1e 0x8246ec41078aaa 0xff43c9410b916e)) (q (w 0xf2445b41119106 0x70418a8779012e 0x1e6108820f00f2 0x25e3cf82db08f1) (w 0x3f404b83fd0215 0x100408880dd00f2 0x63c0c58211020a 0x20a407b83bf08ba)))) (q (q (q (w 0x5e43598005028a 0x61437c82af1252 0xdc083804d00fa 0x1e60008063013a) (w 0xcf403e82210209 0x1e60648078812f 0x25c064c0f11051 0x1abc03c80851052)) (q (w 0x2740318005038e 0x32203cc0370002 0x7340e386af0156 0x1040278099023e) (w 0x7c000803700f2 0x600f855700c6 0x20b441d8027006d 0x1e342c2884c804f))) (q (q (w 0xf82031c83f1086 0x14425b89b303e2 0x27401f8d850746 0x9c03e812d0146) (w 0x9e00f8001006e 0x9e0138557003d 0xe6201fc051095d 0xdcc091818b05f6)) (q (w 0x11741df847307fa 0x20b4413878b01ee 0x26400287b1105e 0x2144148135009a) (w 0x1c6c359867100fa 0x28400f803702f2 0x155403e808a80a3 0x734028c01f00a2)))))) (q (q (q (q (q (w 0x1d0203cc01f004e 0xefc1088193006a 0x155402680d308ba 0x3dc000809d006e) (w 0x9c028838f00f2 0x7c2ab8005003e 0x161368001904a 0x200fc0ad0001)) (q (w 0x96c00040278152 0xde12b8000806b 0x2026c09f0001 0x524000405184ba) (w 0x1f6137800080f3 0x2045c2590001 0x113c000409793a6 0x2765d180008133))) (q (q (w 0x204fc5130001 0x37ec00040a183d2 0x2a652480008147 0x2055c8f10001) (w 0x54400040ad8416 0x34e0e880008193 0x2078c6090001 0x1a9400040f78c2e)) (q (w 0x17602e800081fb 0x2082c14f0001 0x50c0004107840e 0xe00180008217) (w 0x1e8a000c49d0001 0x232442788bb02c6 0x117442241198fb2 0x1f8208fc2c5137e)))) (q (q (q (w 0x97c02840c18182 0x17e623805e8247 0x4b64408533115d 0xe03c80030209) (w 0x1acc05281350689 0x119c5b4407982f2 0x77403b8772820b 0xb6c0e38b2f17ee)) (q (w 0x7c03c412f9106 0x1f0203cc10708fa 0x1e4162811f009a 0x1745fb407988ae) (w 0x17602681eb00ee 0x142c04b85850f7d 0x4d4044411f804e 0xb5c083811f00ee))) (q (q (w 0x11f422b80e7009a 0x4ba03cc079003e 0x1e445b88bf08fa 0x1e5203cc107014a) (w 0x2274449887f020a 0x9c04080c0825f 0x103405c407980f2 0x4c6098867a8183)) (q (w 0x2122023c0c1008d 0x9c026809719fe 0x2cbc03b80468273 0x11e0e386af0272) (w 0x41c052801f08fa 0x50e03b8770827b 0xe4c11980770ff5 0x4d42ce82d7129a))))) (q (q (q (q (w 0x41c22b86c1027a 0x11f4013804d003e 0xb6c0f288a4827b 0xf920a2c8b71106) (w 0x11f402682d708ae 0x51209ec01f027a 0x11f408380a5008e 0x8c0908e06808f)) (q (w 0xd44a6810900ee 0x115c360809f0b3a 0x7c0238107019e 0x9c0268079027a) (w 0x115c2c280e6808f 0x11c3cc88a51106 0x4f400f847d009a 0x33e09c8962808f))) (q (q (w 0x112c12f81890141 0x115c23e806708ba 0x286108802b020e 0xc05081a101ed) (w 0x7c0838027021e 0xac0598079008e 0x143914003808e 0x1e24132827e808f)) (q (w 0x129403cc8050062 0xdc0dd82a48143 0xe7c1fd88f48167 0x6cc09640e78352) (w 0x71c59780a508fa 0x41c22b82af1252 0x43e09a801f0006 0x562096c23f1035)))) (q (q (q (w 0x1efc33d8b6918f2 0xc03b80970d62 0x4e60138107014a 0x8d434a801d0989) (w 0x41c17989cd0146 0x8ac0e0859c827b 0x5e43848249025a 0x71c3578139027a)) (q (w 0x7c08781070006 0x13423e84570d82 0x126c09c410f804e 0x43e09a810e825b) (w 0x20fc42181ef0e85 0x4e6425884d109e 0x1de439b81ef0ef5 0x49410d876d0efa))) (q (q (w 0x1db209cc1390456 0x33ba09ecda90462 0x34346748de50542 0x55415241459bfe) (w 0x16720a2c14500fa 0xabc36f81450166 0x3f400d813508fa 0x115c360801f020e)) (q (w 0x77c04b401b821e 0x12cc03b845f0167 0xc5c28c4145887e 0xa4a0a3c1df13ce) (w 0x51c092c797024a 0x19e40e386af027a 0x19c0a2813d8276 0x13400180a5029a))))))))) (q (q (q (q (q (q (q (q (w 0x11f40e386af0036 0x41c0878457003e 0xb3408481388293 0x11f4096801b014a) (w 0xd40e08135013e 0x43c083859d129a 0x52400f84570d82 0x48409c414b804e)) (q (w 0x2940a580238046 0x253401a81c1025a 0x52409a80270b3a 0x7c360801b08fa) (w 0x202a090c10708ae 0x203c40c87890b0a 0x7c026847d0242 0x3d4259412188ae))) (q (q (w 0x19c2fe81df08be 0x13408380a5028a 0x424011800a81eb 0x70401a894d011e) (w 0x4b404f859d00c6 0x134013801b01ea 0x48401680a50006 0x1b0400f81c7165e)) (q (w 0x41c22b847d021e 0x4c459a4003826a 0x71c597801b8102 0x1b0407b802708fa) (w 0xc083801f08ae 0x102c0e18e0a8007 0xd5c00140238606 0xd610288048007)))) (q (q (q (w 0x2ee51180bb13a9 0x378a07ac2110941 0x4266748dff18fa 0x1e7a087c5950bbd) (w 0x40417f89d50662 0x4041e141218006 0x38440518cee825b 0x4e607d83f48263)) (q (w 0x10ba098c0fd0261 0x1f7c143414586ca 0x2fc0c5818f0792 0x22fc13488b2817f) (w 0x2ac57b875e8293 0x52e01389951396 0x10ca053c13f014d 0x111c3e4414f84ca))) (q (q (w 0x5464bd87bf0d02 0x142c05581830f7d 0x1f020a9c02717ee 0x259c3958da90f52) (w 0xb5c08681c70232 0x1df4305875a821b 0x210a08cc5fb0436 0x258a03fc84500fe)) (q (w 0xcdc3b6415583be 0x64c008415799e2 0x19bc06a81628023 0x9c2858bf71396) (w 0x4e616d813881ab 0x22943e281630f2d 0x20620adc2d703be 0x202c3c4880f020a))))) (q (q (q (q (w 0x35604180d4820b 0x33e00f8027019d 0x4bc0ef840d0285 0x259c35783e506ee) (w 0x184c0ad412f838e 0x29403f81850df2 0x1fe06a801f009a 0x20404b8cff02a9)) (q (w 0x7c02680d500fe 0x344202ec05d004e 0x6f418f404b8096 0xe4c688407f8056) (w 0x4a206ac7d305ae 0x2fdc0a9811f0aaa 0x54e041812980ba 0x77c45280c10ee1))) (q (q (w 0x3042ae812e8183 0x54c05282d700ee 0xac00f804d0252 0x4a62af80c180ba) (w 0x1c421c8b010465 0x9c04b8bf719fe 0x20c2b1801f009a 0x17401580030252)) (q (w 0x2cc05240718182 0x7c02682d70056 0x1baa059c05d00e2 0x22943cb8771081a) (w 0x1dc0bc81df0d66 0x7c02682d70166 0x1740158071014a 0x9c0e58bf680bb)))) (q (q (q (w 0x3140a14071809a 0x77c04b88a50f2e 0x13c00f804d05ae 0x11b40a7405d80ba) (w 0x17343f7845c8167 0xc3c08c80788183 0x1d24186876e80f3 0x8b43ac40c59146)) (q (w 0x30414781930e6e 0x2de0bc8709016e 0x22ca062c0c51081 0x4a6407877102d6) (w 0x384076827d00a1 0x134013894d01d6 0x12cc1d185d2825f 0x29405c8401096e))) (q (q (w 0xbcc09780810106 0x17400f804d0aba 0x50e6e181a28173 0x29407784630aaa) (w 0x4bc04080830492 0x2e400f804d0006 0x272c061875e829f 0xa0a0a9c0270a16)) (q (w 0x77c0ca8679016a 0x13c01d81fd0276 0x92407785fd0aaa 0x53c02781530102) (w 0x7c02680030172 0x4c0088050816b 0xc4e5894d01c2 0x1e448b4011804e)))))) (q (q (q (q (q (w 0x4ec33c8555007a 0x20405a804d0006 0x2d4026803d0022 0x20c0a680a48023) (w 0x1abc33c814b0232 0x13403186fd0276 0x11b43c940b5803e 0x13c2fe81471092)) (q (w 0x29409e866a8173 0xe8c2ab832f096e 0x1abc05c80b51b0a 0x7c17980630dfa) (w 0x47c35840ef809a 0xc0778081028f 0x3be008802700ba 0xe9c033842b1671))) (q (q (w 0x292033c97f1236 0x28409e80cd010e 0x30403c8db30326 0x4ec357867900ce) (w 0x7c013805d0dfa 0x3bc01e80030022 0x9c0a34067809a 0x19c0408011010f)) (q (w 0x241c041811e80cf 0x11741d189fd05e6 0x1bf435780b9016a 0x7c026824900c6) (w 0x9c02e800301ae 0x173205ac0670022 0x253406f80130db6 0xf401380031396)))) (q (q (q (w 0x30403140b9809a 0x312066c03d0492 0xf40318083016e 0x33405c801f009a) (w 0xc0088067016a 0x4ba008c04d003e 0x364420406780ee 0x460338010816b)) (q (w 0x29ba033c077010d 0xa1419a85390aaa 0x9c0518e1106a6 0x109c02e80fd003e) (w 0x2ba05bc0110aba 0x157402e84c50aaa 0x88405240af8022 0xbcc01580930482))) (q (q (w 0x33e404e800a8127 0x2dc05780930173 0x3f4026801f0aba 0x2a057c05d0022) (w 0x31607e80a31c22 0x2c03e82730159 0x3f402680930aee 0xac0578087018a)) (q (w 0x2e4008805d003e 0x4407e80af010e 0x379412f81d28127 0x3b405480ad00fe) (w 0x9c04b80e101d2 0x28c049802b009a 0x1abc1b0407f8022 0xe8c0fe81c70252))))) (q (q (q (q (w 0x1fc04180a5120e 0x17400882f30056 0x1fe049804d003e 0x3b412785550349) (w 0xac013800301d2 0x1fe03f80930022 0xac05280730251 0x4403f808300e7)) (q (w 0x1fe049801f00ba 0x44049807300b9 0x1fc0438083003e 0x17405b803280e7) (w 0xeca019c0730022 0x2a4056846d04be 0x9c04b850b01c2 0x4403980470056))) (q (q (w 0x19c03980770066 0xc64009401180e6 0x9c4e5875f1362 0x11e2af80108067) (w 0x19e403c80830169 0xcc37e813b0d5e 0x13400f8133007a 0x1ac405980aa8067)) (q (w 0x20404b850b1396 0x9c00180470066 0x7c0088133007a 0x442ac804d00ba) (w 0x19e04582728067 0x2ac084817b0651 0x13401380eb01d2 0x7c00181790e36)))) (q (q (q (w 0x3f4087865e80e7 0x7fc00582a7026e 0x157c03980ad00fa 0x7c02680110266) (w 0x17403380fd0056 0x44019855900f3 0x11b413283b280ff 0x25c28589cb0152)) (q (w 0x22e2ac80108103 0x20c05283610251 0x1403981c70d5e 0x22c0fe8201008e) (w 0x1fc019802b0266 0x7c026805d0006 0xfac35840338022 0x157c009837112fe))) (q (q (w 0x4cc25b80790156 0x13400f843f0162 0x25c285802708da 0x4402e803300ee) (w 0x4601980770102 0x44015807b00d9 0x1dc04b850b08da 0x86c40540118066)) (q (w 0x230405f40138eda 0x204405f87628067 0x4e43bc40479026 0x26ac4b880030436) (w 0xa4c3c4405d94da 0x40c3b7406d8062 0x38a02ec21b00ba 0x1ce0208555003e))))))) (q (q (q (q (q (q (w 0x71c357801f00a5 0x211441f8073109a 0x1ce02681ea80a7 0x1d9c422840d03c1) (w 0x9d42ab804480f3 0x103441f807300f2 0x1d9c4228053014a 0x7c04a8916808b)) (q (w 0x157400885550006 0x100407384b680a7 0x14c052891703ea 0x4400185550aba) (w 0x20c4e54053808a 0xa24198806280f3 0xc0bc86e70c1a 0x3ea031c84d107e))) (q (q (w 0x6141aa866714da 0x155c42583af0276 0x14c03c80a500c6 0x1144028003107e) (w 0x294208802e808b 0x20143b3801100f2 0x11602288530492 0x116022801101a5)) (q (w 0x432029cb5f01ed 0xc00f804d03d6 0x13bc28087e480c7 0x104001821b0462) (w 0x1dc203cc13b0cce 0x1abc03c877b15fe 0x11342c0407f838e 0x19c420085a712ee)))) (q (q (q (w 0x10414981e3086e 0x31c22d408188ca 0x178419185a70676 0x10420084150836) (w 0x84024848a8117 0x20410882250116 0x1194280878904ca 0x20643b1880f062e)) (q (w 0xc03f87ad1026 0x155c00f8041177a 0xb42010c0110aaa 0x2063b9881113aa) (w 0x1e4405408b8006 0x155c04580210eda 0x1acc06d80328043 0x1a8c11583150ce2))) (q (q (w 0xce206821b02f2 0xdcc20181270225 0x259c53682fd09ca 0x71c0c282db0202) (w 0xce00180330ef2 0xcc3b18061102d 0x8403980a50ad6 0x860318557008a)) (q (w 0x84405805502ad 0x18c2ab80450006 0x11400185570102 0x155c031402180c6) (w 0x1fc03c876c8067 0x11c4054061803e 0x19c422580610f5a 0xc02081790d66))))) (q (q (q (q (w 0x114019808b0aaa 0xce010824900c6 0x22c14c85ed09e1 0x5e4359814908ba) (w 0xbdc06880f2808f 0x2941248045008e 0x155c09d866716f2 0xc03180210066)) (q (w 0xb40234061803e 0x1142ab801f00c2 0x2de4052824900c6 0x5d2010c0210066) (w 0x174009403388c6 0x1140c28033008f 0xce00185550aba 0x17d406181210405))) (q (q (w 0x17609d86670006 0x1cdc13283310eb5 0x1db43be8057035e 0x19c424c800300ba) (w 0xcc0c2804702f2 0x842aa855d008a 0x206c0ca80a08067 0x1554019802d008f)) (q (w 0x3a019c0450006 0x1142aa80030aba 0xb6c2f3400f8066 0x13c061879f0f26) (w 0x199c1018d0f009a 0x176001813b02ea 0x61427d8a6d18d5 0x1db43c0877d0ef2)))) (q (q (q (w 0x13c124804500ba 0x3c2ae85550006 0xdc401f400f8066 0x1c84140840114ae) (w 0xb4008800309f6 0x206a01fc81f0ec6 0x205c00f803f0aaa 0xcc124800f0aba)) (q (w 0x36ca007c021008a 0x4e060801300ae 0x19c4019c04d0231 0xfe001804502f2) (w 0x27f202bc04d0079 0x5a02ecda916d2 0xe4108821b18aa 0x6541a9845f00ba))) (q (q (w 0x16c19885fd0076 0x5e438d80450022 0x7c01081c70d5e 0x15c001800f007e) (w 0x2cc4074017807e 0x206401887891036 0x3c0228017005a 0x6200bc01f0006)) (q (w 0xd6c2ea8583036a 0x128c1c684b709be 0x2ef46c283a300de 0x4a00cc0110192) (w 0x5c1c78019007a 0x7c01080450006 0x118c02681428027 0x9240228003002f)))))) (q (q (q (q (q (w 0xdc41de40198026 0x13417989fd120e 0x19c40208195035e 0xea018c00302f2) (w 0x11400c8031009a 0x92400f800f0042 0x117c02e40198026 0x13409280c11b0a)) (q (w 0x117433886af00da 0x3c0228179038e 0x64124801f0006 0x241a007c0130042) (w 0x10404782f30746 0x4c00c800f009a 0x3e0228021003e 0x3c013808500a5))) (q (q (w 0x158c007c01f0022 0x6602a823a8027 0x1edc45d8297115d 0xc62af800e8043) (w 0x10c4232809b0655 0x1c6c37388470022 0x213429e884302f2 0xd0421587da8073)) (q (w 0x8bc27c85a70bba 0x1e34187846d078e 0xe442280690266 0x1b042e1884f0a7a) (w 0x212c42681790dce 0x7c42180030022 0x3c2ac80130062 0x19c42ac80328063)))) (q (q (q (w 0xc007803102f2 0x156400180d3008e 0xc600780310022 0x34c40282490239) (w 0x4c42580310022 0x156400b40338006 0x34c01882490066 0x5e00780030022)) (q (w 0x6342a283ad0795 0xb7c1a386190b4e 0x135c1f983a700d6 0x7040ed808d043e) (w 0x156401a8203109e 0x1c6c3138667165e 0x4040bc813b038e 0x211c3b380131096))) (q (q (w 0xb402780030f6a 0x4400780d3002e 0x134099808e8027 0x3c00b80730026) (w 0xa2408a400f803e 0x5e00f81ac8027 0x1acc09887a90a1d 0x416b817901aa)) (q (w 0x157c0268003003e 0xb32018c00f0aaa 0xce05180fd1c22 0x1554018801f01aa) (w 0x4402680030abe 0x16e42874031801e 0x5e4359803585ae 0x13400f85550abe))))) (q (q (q (q (w 0x6445f40398062 0x85a00cc773116e 0x157400cc019003e 0xc018803916f2) (w 0x4c44cf4031809a 0x5e435983930f52 0x20c0a8403987ca 0x169c04181408077)) (q (w 0xec35a89bb0c0a 0x42b1843d004e 0x13400f82d70aae 0xe4010403b8022) (w 0x158c01d801f05ae 0x3c018804d0aae 0xc404180868043 0x4404184288073))) (q (q (w 0xe601c86c1004e 0x21a01dc0310042 0x134001804b018a 0xac01d80a50062) (w 0x2ec102403d801e 0x16740e0894d018a 0xf42ac801f004e 0x5e40c286b312e2)) (q (w 0x4401086c10076 0xc00780310056 0x13400f80348043 0x155c2b181790d66) (w 0xc601880210072 0x8c3b98223005d 0x5e435981110256 0x4402685570ac6)))) (q (q (q (w 0x2de4007802b014a 0x2de400c80210062 0x13400180210062 0x8609183b68033) (w 0x70401b8b850455 0x371c615846d0042 0x1554009801f00ce 0x134001855d0abe)) (q (w 0x5a009c011001e 0x14200bc0110ac6 0x1152010c2a301ea 0x97c03e88ed0b4e) (w 0xc51984e90042 0xdc2ce85630aae 0x19c06284ab0042 0x158c00b801f010e))) (q (q (w 0x4c008800f0006 0x12cc0658006802f 0x442158a7b095a 0x167401b8020800f) (w 0x1b04003801f00ce 0x3c0088013002e 0x9c0418064800f 0x1a52009c0070022)) (q (w 0x741668017836e 0x2734051807501e2 0x9c00f808705e6 0xc2ab855d0ac6) (w 0x860078011009a 0x4b40ba83ef11b5 0x3c4151813f0422 0x6dc00581d9000a)))))))) (q (q (q (q (q (q (w 0x37400e86950312 0x1344e681650146 0xdc401580a50022 0x2b0c05e83cd120e) (w 0x5e438486e7001e 0x84001818514da 0x29a011c0070026 0x130c15280f10312)) (q (w 0x3c01580110006 0x1e7c2368042805f 0x40417f87791182 0x3fc115820301b6) (w 0x6144b881790c5e 0x6e41538211002a 0x97c002800b0236 0x8c04e83a3005e))) (q (q (w 0x2940018027022e 0xbcc48380210056 0x1c009804d003e 0x562af8005801e) (w 0x8e10080370b39 0x7c00285590266 0x4c01080150d82 0x1340018019000e)) (q (w 0x412009c00f0022 0x311c1ed86b312ee 0x119c2ab855d0ac6 0x1e244088669101e) (w 0x17a00cc02b009a 0x4c33485550abe 0x14b2017c00f0056 0xc601580a31c22)))) (q (q (q (w 0x9400085591289 0xc04f80310e7e 0x444088669101e 0x57440f40018056) (w 0xbc21e86c10002 0x19a440784670032 0x204402687890ec6 0x6009800f0056)) (q (w 0x4052840d07f9 0x4c3c487631022 0x6007802b009a 0x202c00f8585101d) (w 0x1e242ae85631032 0x3c015804d0026 0x4c015865a8033 0xc460f4025801e))) (q (q (w 0xac405800301fa 0x292017c013001e 0xbc0158a57062a 0x9400988171016) (w 0xbe00c800f0056 0x11b411780490871 0x2064360880f1036 0x1e242af80910ab2)) (q (w 0x640008011009a 0xbc007802b0026 0xc62af802e8003 0x1c6c29e839107b9) (w 0x15640bc881b0dce 0x207c52b80311032 0x205c012802f0002 0x3c01580130032))))) (q (q (q (q (w 0xcc6838d108003 0x13402080030abe 0x440078001003e 0x10416b80888027) (w 0x13c00183010abe 0xac000801f009a 0x1554009855d001e 0xac000802d002a)) (q (w 0x7400b4013801e 0x1d403880f10016 0x8340098003004e 0x40078011009a) (w 0x3c026820d0146 0x1b04011400b8002 0x1401081330ab2 0x4c00f800b000e))) (q (q (w 0x4020802d009a 0x44001800f0056 0x2534072859c8003 0x1603d80008007) (w 0x44013801f0005 0x60008077000a 0x3400040038572 0x1e15b8000800b)) (q (w 0x2005c2b30001 0xad4000400d8586 0x463dc8000801f 0x33fa009c8670001) (w 0x21841bd8393009a 0x9c00f88570d02 0x21a00ac001000a 0xa200bc0050aba)))) (q (q (q (w 0x218400a804f00b2 0x217c00b886d10ae 0x40098011003e 0x8441fb8c368023) (w 0x3400f82a70216 0x4c0c481448027 0x3e400489ff107a 0x215c027885b057e)) (q (w 0x61453680110d02 0x400b886d0202 0x215c09c8027000a 0x4ec33381c7165e) (w 0x5c436818514da 0x6c04c40098002 0x71c59780091012 0xc013801f002e))) (q (q (w 0xc52004c001000e 0x299c1b888610962 0xc5c0ac86970d5e 0x41c438885b038e) (w 0x7c42f800908ae 0x215c340801710da 0x260138001000a 0x217c0268cff16d1)) (q (w 0x21c40e386af003e 0x9c42b80090aaa 0x3612008c001000a 0x1abc0088bcb08a2) (w 0x7c42f8317038e 0x242aa887110ae 0x4d40008005004e 0x461b180098012)))))) (q (q (w 0x1322009c55f0011 0x7c026836f19fe 0x24002802710c2 0x56000800f0016) (w 0x181c0cb8a8303cd 0x138407c897509f6 0x216c2b1886d002a 0x3c0058009009e)) (q (w 0x5e00880050002 0x4430804d1a05 0x114a00cc005004e 0x13412180cf0066) (w 0xfa443080150032 0x7c00b81c70d5e 0x14003800d0006 0x1c001004e))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,194),(1,1835055),(2,135),(4,206),(5,199),(7,203),(8,79),(9,235),(343,424),(574,1695790),(624,13087146062),(771,107212048482320),(1210,123708951314577),(1286,3481969),(1333,1657386792460615728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577744 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x4c1b88a6b10e1 0x65c1578a0d06de 0xc27089750c0e 0x3c00580090002) (w 0x22000c0050022 0x108fa 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2577744 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4032,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1364 u11 11) u59 59),Z2223,(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z4104,(R u79 (R u75 Z555 75) 79),(R u79 (R u75 Z555 75) 79)⟩,(R u63 Z1562 63),Z2370,Z3635⟩,⟨Z935,(R u98 Z1828 98),Z2655,Z3847⟩,⟨(R u119 Z1159 119),Z2025,(R u119 Z2895 119),Z3938⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4050 u29 29),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1403,Z2247,Z3333⟩,⟨⟨(R u79 (R u77 Z648 77) 79),Z4121,(R u79 (R u77 Z648 77) 79),(R u79 (R u77 Z648 77) 79)⟩,(R (R Z1654 u95 95) u128 128),Z2453,Z3721⟩,⟨(R u18 Z974 18),Z1877,Z2699,Z3876⟩,⟨Z1210,Z2056,(R Z2962 u123 123),Z3956⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4068,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,Z1433,Z2269,Z3496⟩,⟨⟨Z788,Z4141,Z788,Z788⟩,(R u98 Z1731 98),Z2513,Z3765⟩,⟨Z1027,(R u34 Z1911 34),(R u62 Z2762 62),(R Z3902 u29 29)⟩,⟨Z1235,Z2096,(R Z3017 u126 126),Z3995⟩⟩,⟨⟨⟨(R (R Z400 u71 71) u80 80),Z4086,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,(R u62 Z1513 62),Z2330,Z3575⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4160,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1768,(R (R Z2615 u55 55) u59 59),Z3808⟩,⟨(R u18 Z1087 18),Z1955,(R u127 (R u119 Z2847 119) 127),Z3922⟩,⟨(R u18 Z1299 18),(R u98 Z2154 98),(R (R Z3120 u123 123) u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4037,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u75 Z1370 75),Z2228,(R u63 Z3269 63)⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4108,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,Z1611,(R Z2380 u126 126),Z3652⟩,⟨Z949,(R u98 Z1838 98),Z2666,Z3858⟩,⟨Z1182,Z2031,Z2922,Z3944⟩⟩,⟨⟨⟨Z146,(R Z4054 u29 29),Z146,Z146⟩,Z1411,Z2254,Z3341⟩,⟨⟨(R u79 (R u77 Z658 77) 79),Z4126,(R u79 (R u77 Z658 77) 79),(R u79 (R u77 Z658 77) 79)⟩,(R (R Z1658 u80 80) u128 128),Z2460,Z3735⟩,⟨Z995,Z1887,(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨Z1214,Z2065,(R u62 Z2966 62),Z3981⟩⟩,⟨⟨⟨Z276,Z4072,Z276,Z276⟩,Z1440,Z2276,Z3515⟩,⟨⟨Z792,Z4145,Z792,Z792⟩,(R u98 Z1737 98),Z2541,Z3774⟩,⟨Z1051,(R u34 Z1922 34),Z2782,Z3907⟩,⟨(R Z1260 u29 29),(R Z2115 u73 73),Z3087,Z4000⟩⟩,⟨⟨⟨(R Z405 u80 80),Z4090,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u62 Z1520 62),(R u62 Z2335 62),Z3604⟩,⟨(R u82 Z901 82),Z1795,(R u119 Z2621 119),Z3827⟩,⟨(R u82 Z1107 82),(R Z1979 u55 55),(R u119 Z2855 119),Z3926⟩,⟨(R u82 Z1316 82),Z2170,(R u62 Z3191 62),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4041,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1394,Z2233,(R u63 Z3273 63)⟩,⟨⟨(R Z590 u11 11),Z4112,(R Z590 u11 11),(R Z590 u11 11)⟩,Z1623,(R u63 Z2390 63),Z3680⟩,⟨Z961,Z1852,Z2678,Z3862⟩,⟨Z1189,Z2044,(R (R Z2935 u59 59) u61 61),Z3948⟩⟩,⟨⟨⟨Z186,(R Z4058 u29 29),Z186,Z186⟩,Z1421,Z2258,Z3456⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4130,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2483 u80 80) u111 111),Z3756⟩,⟨(R u82 Z1000 82),Z1894,(R u119 Z2727 119),Z3884⟩,⟨Z1222,Z2076,(R u62 Z2972 62),(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4076,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1445,(R (R Z2300 u13 13) u61 61),Z3540⟩,⟨⟨Z796,Z4149,Z796,Z796⟩,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨Z1064,(R u98 Z1937 98),(R Z2804 u126 126),Z3912⟩,⟨Z1274,(R u34 Z2125 34),(R Z3094 u59 59),Z4005⟩⟩,⟨⟨⟨Z472,Z4094,Z472,Z472⟩,Z1529,(R u62 Z2343 62),Z3614⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z2630,Z3831⟩,⟨(R u82 Z1119 82),Z2011,Z2878,Z3930⟩,⟨(R u82 Z1329 82),(R (R Z2193 u11 11) u59 59),(R u62 (R Z3198 u61 61) 62),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1399,Z2240,Z3324⟩,⟨⟨Z611,Z4117,Z611,Z611⟩,Z1631,Z2435,Z3697⟩,⟨Z967,Z1867,Z2691,Z3868⟩,⟨Z1197,Z2052,Z2948,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4062 u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1427,Z2265,Z3489⟩,⟨⟨(R Z695 u13 13),Z4136,(R Z695 u13 13),(R Z695 u13 13)⟩,(R u98 (R u65 Z1695 65) 98),Z2488,Z3761⟩,⟨(R u82 Z1010 82),Z1903,(R Z2751 u125 125),Z3896⟩,⟨Z1226,Z2086,Z2994,Z3990⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4081,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u77 Z1481 77),(R u77 Z2311 77),Z3559⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4155,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1754,(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨Z1076,(R u98 Z1944 98),(R u127 (R u119 Z2840 119) 127),Z3916⟩,⟨Z1288,(R u34 Z2134 34),Z3113,Z4009⟩⟩,⟨⟨⟨(R u79 (R u75 Z544 75) 79),Z4098,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,Z1540,Z2356,Z3619⟩,⟨(R u82 Z914 82),(R u34 Z1813 34),Z2647,Z3837⟩,⟨Z1140,Z2017,(R Z2884 u55 55),Z3934⟩,⟨Z1341,(R u75 Z2200 75),(R u63 Z3235 63),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4034 u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1366 u11 11) u59 59),Z2224,(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z4105,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,(R u63 Z1571 63),(R Z2376 u126 126),Z3639⟩,⟨Z937,(R u98 Z1829 98),Z2656,Z3848⟩,⟨(R u119 Z1162 119),Z2027,(R Z2911 u128 128),Z3941⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z4051 u29 29),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1404,Z2250,Z3335⟩,⟨⟨(R u77 Z652 77),Z4122,(R u77 Z652 77),(R u77 Z652 77)⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2456,Z3722⟩,⟨(R u18 Z981 18),Z1880,Z2700,Z3877⟩,⟨Z1211,Z2057,(R Z2963 u125 125),Z3957⟩⟩,⟨⟨⟨Z249,Z4069,Z249,Z249⟩,Z1437,Z2271,Z3500⟩,⟨⟨Z789,Z4142,Z789,Z789⟩,(R u98 Z1732 98),Z2525,Z3769⟩,⟨Z1039,(R u34 Z1916 34),(R u62 Z2767 62),Z3903⟩,⟨Z1239,Z2102,Z3071,Z3996⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u80 80),Z4087,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,(R u62 Z1515 62),Z2331,Z3577⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4162,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1777,(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨(R u18 Z1088 18),Z1958,(R u127 (R u119 Z2849 119) 127),Z3923⟩,⟨(R u18 Z1302 18),(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u75 Z1375 75),Z2229,(R u63 Z3270 63)⟩,⟨⟨Z565,Z4109,Z565,Z565⟩,Z1617,(R Z2381 u126 126),Z3661⟩,⟨Z951,(R u98 Z1839 98),Z2670,Z3859⟩,⟨Z1184,Z2039,Z2932,(R Z3945 u29 29)⟩⟩,⟨⟨⟨Z159,(R Z4055 u29 29),Z159,Z159⟩,Z1412,Z2255,Z3432⟩,⟨⟨(R u79 (R u77 Z659 77) 79),Z4127,(R u79 (R u77 Z659 77) 79),(R u79 (R u77 Z659 77) 79)⟩,(R u34 (R u1 Z1663 1) 34),Z2461,Z3737⟩,⟨(R u82 Z997 82),Z1888,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z1215,Z2067,Z2968,Z3982⟩⟩,⟨⟨⟨Z277,Z4073,Z277,Z277⟩,Z1441,Z2281,Z3517⟩,⟨⟨Z793,Z4146,Z793,Z793⟩,(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨Z1052,Z1929,Z2783,Z3908⟩,⟨Z1262,(R Z2116 u73 73),Z3091,Z4002⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4091,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1521 u29 29),(R u62 Z2337 62),Z3608⟩,⟨(R u82 Z902 82),Z1796,Z2623,Z3828⟩,⟨(R u82 Z1113 82),(R u119 Z1987 119),Z2859,Z3927⟩,⟨(R u82 Z1319 82),Z2171,(R u62 Z3194 62),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4042,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z1395,Z2235,(R u63 Z3274 63)⟩,⟨⟨(R u75 Z599 75),Z4114,(R u75 Z599 75),(R u75 Z599 75)⟩,Z1628,(R u63 Z2394 63),Z3683⟩,⟨Z963,Z1854,Z2681,Z3863⟩,⟨Z1190,Z2045,(R (R Z2938 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4059 u29 29),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1424,Z2259,Z3458⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3758⟩,⟨(R u82 Z1007 82),Z1898,(R u119 Z2729 119),Z3885⟩,⟨Z1223,Z2077,(R u62 Z2977 62),(R Z3986 u29 29)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4077,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1446,(R (R Z2302 u13 13) u61 61),Z3543⟩,⟨⟨(R Z802 u15 15),Z4150,(R Z802 u15 15),(R Z802 u15 15)⟩,Z1746,(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨Z1069,(R u98 Z1938 98),(R Z2805 u126 126),Z3913⟩,⟨(R Z1282 u73 73),(R u34 Z2128 34),(R Z3096 u59 59),Z4006⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z4095,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1532,(R u62 Z2345 62),Z3615⟩,⟨(R u82 Z909 82),(R u34 Z1803 34),(R u119 Z2632 119),Z3832⟩,⟨(R u82 Z1120 82),Z2013,(R Z2880 u55 55),Z3931⟩,⟨(R u82 Z1331 82),(R (R Z2195 u11 11) u59 59),(R u62 (R Z3199 u61 61) 62),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1400,Z2241,Z3325⟩,⟨⟨(R Z617 u80 80),Z4118,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1632,Z2446,Z3716⟩,⟨Z970,Z1868,Z2692,Z3873⟩,⟨Z1198,Z2053,(R (R Z2959 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4063 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1429,Z2266,Z3491⟩,⟨⟨(R u77 Z707 77),Z4137,(R u77 Z707 77),(R u77 Z707 77)⟩,(R u34 Z1714 34),Z2499,Z3762⟩,⟨(R u82 Z1011 82),Z1905,Z2753,Z3899⟩,⟨Z1227,Z2088,Z2995,Z3992⟩⟩,⟨⟨⟨Z353,Z4082,Z353,Z353⟩,(R u77 Z1490 77),(R u77 Z2320 77),Z3560⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4156,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1763,Z2594,Z3801⟩,⟨(R u18 Z1077 18),(R u98 Z1948 98),(R u127 (R u119 Z2841 119) 127),Z3918⟩,⟨(R u18 Z1290 18),(R u98 Z2145 98),Z3117,Z4010⟩⟩,⟨⟨⟨(R u79 (R u75 Z545 75) 79),Z4099,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,(R Z1551 u126 126),Z2357,Z3620⟩,⟨(R u82 (R Z916 u66 66) 82),Z1824,Z2652,Z3839⟩,⟨(R u7 Z1141 7),Z2019,(R u119 Z2886 119),Z3935⟩,⟨Z1342,(R u75 Z2205 75),(R u63 Z3236 63),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4035,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1367 u11 11) u59 59),Z2226,(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4106,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,(R (R Z1574 u15 15) u29 29),(R Z2378 u126 126),Z3641⟩,⟨Z938,(R u98 Z1836 98),Z2664,Z3849⟩,⟨(R u119 Z1168 119),Z2028,Z2912,Z3942⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R Z4052 u29 29),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1406,Z2252,Z3337⟩,⟨⟨(R u77 Z653 77),Z4124,(R u77 Z653 77),(R u77 Z653 77)⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2458,Z3726⟩,⟨(R u18 Z983 18),Z1882,Z2706,Z3878⟩,⟨Z1212,Z2060,(R (R Z2964 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨Z261,Z4070,Z261,Z261⟩,Z1438,Z2273,Z3501⟩,⟨⟨Z790,Z4143,Z790,Z790⟩,(R u98 Z1735 98),Z2537,Z3771⟩,⟨(R Z1044 u29 29),(R u34 Z1917 34),(R u62 Z2768 62),Z3905⟩,⟨Z1251,(R Z2112 u73 73),Z3085,Z3997⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u80 80),Z4088,(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,(R u62 Z1516 62),(R u62 Z2332 62),Z3578⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4163,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1780,(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨(R u18 Z1094 18),(R u7 Z1965 7),(R u127 (R u119 Z2850 119) 127),(R Z3924 u29 29)⟩,⟨(R u18 Z1303 18),(R u98 Z2160 98),(R Z3123 u128 128),(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4039,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u75 Z1381 75),Z2230,(R u63 Z3271 63)⟩,⟨⟨Z584,Z4110,Z584,Z584⟩,Z1618,(R u63 Z2385 63),Z3665⟩,⟨Z952,(R u98 Z1840 98),Z2671,Z3860⟩,⟨Z1186,Z2041,(R (R Z2933 u59 59) u61 61),Z3946⟩⟩,⟨⟨⟨Z172,(R Z4056 u29 29),Z172,Z172⟩,Z1413,Z2256,Z3439⟩,⟨⟨(R u79 (R u77 Z660 77) 79),Z4128,(R u79 (R u77 Z660 77) 79),(R u79 (R u77 Z660 77) 79)⟩,(R u34 (R u1 Z1666 1) 34),Z2472,Z3738⟩,⟨(R u82 Z998 82),Z1892,(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨Z1216,Z2070,Z2969,Z3983⟩⟩,⟨⟨⟨Z289,Z4074,Z289,Z289⟩,Z1443,(R Z2297 u61 61),Z3538⟩,⟨⟨Z794,Z4147,Z794,Z794⟩,(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨Z1058,(R u98 Z1932 98),Z2789,Z3909⟩,⟨Z1265,Z2117,(R Z3092 u59 59),Z4003⟩⟩,⟨⟨⟨Z460,Z4092,Z460,Z460⟩,Z1527,(R u62 Z2339 62),Z3611⟩,⟨(R u82 Z903 82),Z1799,(R u119 Z2626 119),Z3829⟩,⟨(R u82 Z1114 82),(R u119 Z1990 119),Z2871,Z3928⟩,⟨(R u82 Z1323 82),Z2175,(R u62 Z3196 62),Z4022⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,Z1397,Z2236,Z3317⟩,⟨⟨(R u75 Z600 75),Z4115,(R u75 Z600 75),(R u75 Z600 75)⟩,Z1629,(R u63 Z2396 63),Z3684⟩,⟨Z964,Z1860,Z2682,Z3864⟩,⟨Z1191,Z2046,Z2946,Z3950⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4060 u29 29),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1425,Z2261,Z3475⟩,⟨⟨Z687,Z4134,Z687,Z687⟩,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3759⟩,⟨(R u82 Z1008 82),Z1900,(R u119 Z2738 119),Z3886⟩,⟨Z1224,Z2080,(R u62 Z2978 62),Z3987⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4079,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1478,Z2307,Z3553⟩,⟨⟨Z830,Z4153,Z830,Z830⟩,Z1751,(R u98 (R u82 Z2583 82) 98),Z3794⟩,⟨Z1072,(R u98 Z1942 98),(R u127 (R u119 Z2834 119) 127),Z3914⟩,⟨(R Z1285 u73 73),(R u34 Z2131 34),Z3111,Z4007⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z4096,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1534,(R u62 Z2348 62),Z3616⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),(R u119 Z2633 119),Z3833⟩,⟨Z1129,Z2014,(R Z2881 u55 55),Z3932⟩,⟨(R u82 Z1332 82),(R (R Z2196 u11 11) u59 59),(R u62 (R Z3200 u61 61) 62),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4047,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1401,Z2242,Z3328⟩,⟨⟨(R u79 (R u77 Z646 77) 79),Z4119,(R u79 (R u77 Z646 77) 79),(R u79 (R u77 Z646 77) 79)⟩,Z1643,Z2448,Z3718⟩,⟨(R u18 Z971 18),Z1872,Z2696,Z3874⟩,⟨Z1200,Z2054,(R (R Z2960 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4066,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1430,Z2267,Z3493⟩,⟨⟨Z716,Z4138,Z716,Z716⟩,(R u34 (R Z1729 u2 2) 34),Z2511,Z3763⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R u62 Z2755 62),Z3900⟩,⟨Z1228,Z2091,Z3007,Z3993⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4083,(R u7 Z361 7),(R u7 Z361 7)⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3561⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4158,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1764,Z2597,Z3803⟩,⟨(R u18 Z1081 18),(R u98 Z1949 98),(R u127 (R u119 Z2843 119) 127),Z3920⟩,⟨(R u18 Z1293 18),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R u75 Z547 75),Z4100,(R u75 Z547 75),(R u75 Z547 75)⟩,(R Z1552 u126 126),Z2359,Z3632⟩,⟨Z917,(R u98 Z1826 98),Z2653,Z3840⟩,⟨(R Z1151 u55 55),Z2020,(R u119 Z2891 119),Z3936⟩,⟨Z1346,(R u75 Z2211 75),(R u63 Z3246 63),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1369,Z2227,(R u63 (R u62 Z3268 62) 63)⟩,⟨⟨(R u75 Z558 75),Z4107,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1606,(R Z2379 u126 126),Z3644⟩,⟨Z948,(R u98 Z1837 98),Z2665,Z3854⟩,⟨(R (R Z1176 u71 71) u95 95),Z2030,Z2920,Z3943⟩⟩,⟨⟨⟨Z141,(R Z4053 u29 29),Z141,Z141⟩,Z1407,Z2253,Z3339⟩,⟨⟨(R u77 Z654 77),Z4125,(R u77 Z654 77),(R u77 Z654 77)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2459,Z3733⟩,⟨(R u18 Z985 18),Z1886,Z2707,Z3879⟩,⟨Z1213,Z2064,Z2965,Z3959⟩⟩,⟨⟨⟨Z262,Z4071,Z262,Z262⟩,Z1439,Z2275,Z3506⟩,⟨⟨Z791,Z4144,Z791,Z791⟩,(R u98 Z1736 98),Z2538,Z3773⟩,⟨(R Z1048 u29 29),(R u34 Z1918 34),Z2776,Z3906⟩,⟨(R Z1256 u29 29),(R Z2114 u73 73),Z3086,Z3998⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u80 80),Z4089,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,(R u62 Z1519 62),Z2333,Z3579⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4165,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1789,(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨(R u82 Z1103 82),(R u7 Z1971 7),(R u127 (R u119 Z2852 119) 127),Z3925⟩,⟨(R u18 Z1306 18),(R u98 Z2161 98),(R u62 Z3188 62),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4040,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1389 u95 95) u123 123),Z2231,(R u63 Z3272 63)⟩,⟨⟨(R Z588 u11 11),Z4111,(R Z588 u11 11),(R Z588 u11 11)⟩,Z1620,(R u63 Z2388 63),Z3679⟩,⟨Z960,(R u98 Z1841 98),Z2673,Z3861⟩,⟨Z1187,Z2042,(R (R Z2934 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨Z184,(R Z4057 u29 29),Z184,Z184⟩,Z1414,Z2257,Z3451⟩,⟨⟨(R u77 Z664 77),Z4129,(R u77 Z664 77),(R u77 Z664 77)⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2482 u111 111) u128 128),Z3739⟩,⟨(R u82 Z999 82),Z1893,(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨Z1217,Z2074,(R u62 Z2971 62),Z3984⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4075,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1444,(R (R Z2299 u13 13) u61 61),Z3539⟩,⟨⟨Z795,Z4148,Z795,Z795⟩,(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨Z1063,(R u98 Z1936 98),Z2795,Z3911⟩,⟨Z1268,(R u34 Z2119 34),(R Z3093 u59 59),Z4004⟩⟩,⟨⟨⟨Z471,Z4093,Z471,Z471⟩,Z1528,(R u62 Z2341 62),Z3613⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R u119 Z2627 119),Z3830⟩,⟨(R u82 Z1115 82),(R (R Z2006 u71 71) u111 111),Z2872,Z3929⟩,⟨(R u82 Z1325 82),(R Z2191 u59 59),(R u62 Z3197 62),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1398,Z2239,Z3318⟩,⟨⟨(R u75 Z601 75),Z4116,(R u75 Z601 75),(R u75 Z601 75)⟩,Z1630,(R u63 Z2399 63),Z3686⟩,⟨Z966,Z1866,Z2690,Z3866⟩,⟨Z1192,Z2051,Z2947,Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4061 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1426,Z2262,Z3488⟩,⟨⟨(R Z694 u13 13),Z4135,(R Z694 u13 13),(R Z694 u13 13)⟩,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3760⟩,⟨(R u82 Z1009 82),Z1901,(R u119 Z2739 119),Z3895⟩,⟨Z1225,Z2083,Z2989,Z3988⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4080,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u77 Z1479 77),(R u77 Z2309 77),Z3555⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4154,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1752,(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨Z1074,(R u98 Z1943 98),(R u127 (R u119 Z2837 119) 127),Z3915⟩,⟨(R Z1286 u73 73),(R u34 Z2132 34),Z3112,Z4008⟩⟩,⟨⟨⟨(R u79 (R u75 Z543 75) 79),Z4097,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,Z1538,(R u62 Z2349 62),Z3617⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),(R Z2644 u123 123),Z3835⟩,⟨(R u7 Z1135 7),Z2016,(R Z2883 u55 55),Z3933⟩,⟨(R u82 Z1334 82),Z2198,(R u62 (R Z3201 u61 61) 62),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1402,Z2243,Z3331⟩,⟨⟨(R u79 (R u77 Z647 77) 79),Z4120,(R u79 (R u77 Z647 77) 79),(R u79 (R u77 Z647 77) 79)⟩,(R (R Z1653 u80 80) u95 95),Z2450,Z3719⟩,⟨(R u18 Z972 18),Z1874,Z2697,Z3875⟩,⟨Z1202,Z2055,(R (R Z2961 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4067,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,Z1432,Z2268,Z3495⟩,⟨⟨(R Z723 u80 80),Z4139,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u98 Z1730 98),Z2512,Z3764⟩,⟨Z1023,(R u34 Z1910 34),Z2757,Z3901⟩,⟨Z1231,Z2093,(R Z3016 u126 126),Z3994⟩⟩,⟨⟨⟨Z398,Z4084,Z398,Z398⟩,Z1500,Z2329,Z3572⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4159,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1766,Z2610,Z3806⟩,⟨(R u18 Z1083 18),(R u98 Z1950 98),(R u127 (R u119 Z2846 119) 127),Z3921⟩,⟨(R u18 Z1297 18),(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨(R u75 Z548 75),Z4103,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u63 Z1560 63),Z2368,Z3633⟩,⟨Z926,(R u98 Z1827 98),Z2654,Z3842⟩,⟨Z1156,Z2021,(R u119 Z2892 119),Z3937⟩,⟨(R Z1363 u59 59),(R (R Z2217 u111 111) u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4031⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
