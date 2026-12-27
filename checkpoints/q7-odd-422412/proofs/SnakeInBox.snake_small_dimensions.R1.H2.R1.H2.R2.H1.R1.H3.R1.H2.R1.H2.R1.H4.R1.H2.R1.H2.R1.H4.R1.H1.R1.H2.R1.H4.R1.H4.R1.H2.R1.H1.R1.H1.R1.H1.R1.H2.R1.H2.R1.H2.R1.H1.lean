import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2537832 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1035945575462789254) (lf 1135043461982863540) (lf 141838208024582)) (node (lf 1261056277933637640) (lf 1728595) (lf 3408183) (lf 1261056277933637640)) (node (lf 7315234859) (lf 120960977617098) (lf 3375485) (lf 7315234859)) (node (lf 101167352135830) (lf 15906726091) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 221195) (lf 50033081294923) (lf 2072701) (lf 221195)) (node (lf 1261718) (lf 6241820755) (lf 3408207) (lf 1261718)) (node (lf 11745452199) (lf 16980353229) (lf 133052584837166) (lf 11745452199)) (node (lf 11584834534455804051482) (lf 1974503) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 647215) (lf 1053955576194228362) (lf 778303) (lf 647215)) (node (lf 127005875298439) (lf 119311441748119) (lf 3490139) (lf 127005875298439)) (node (lf 11289668611578937106450) (lf 57731273482279) (lf 1785946) (lf 11289668611578937106450)) (node (lf 139100906021037) (lf 13577380161132188794928) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12080816274) (lf 114912858300615) (lf 3522835) (lf 12080816274)) (node (lf 58827831877675) (lf 14564384969) (lf 3482023) (lf 58827831877675)) (node (lf 16443154611) (lf 136905372803303) (lf 133056342933606) (lf 16443154611)) (node (lf 56630687899719) (lf 134156727763122) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 9799024774) (lf 7047028745) (lf 2039929) (lf 9799024774)) (node (lf 3959644171) (lf 50033618214931) (lf 3359035) (lf 3959644171)) (node (lf 12685025453) (lf 120410617757850) (lf 3359103) (lf 12685025453)) (node (lf 8120639543) (lf 1941613) (lf 8120639543) (lf 8120639543))) (node (node (lf 13624254603) (lf 50033081278475) (lf 14020102025498287898684) (lf 13624254603)) (node (lf 1482925) (lf 14832804051) (lf 3539279) (lf 1482925)) (node (lf 7583703085) (lf 6376054863) (lf 117659958689846) (lf 7583703085)) (node (lf 103916399648939) (lf 1925327) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 5570224147) (lf 7315497035) (lf 8658034801) (lf 5570224147)) (node (lf 1384489) (lf 972895731106496662) (lf 3342691) (lf 1384489)) (node (lf 133603213615283) (lf 1612345298024710182) (lf 1982578) (lf 133603213615283)) (node (lf 138551150149804) (lf 1085497268139327664) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 47832446984211) (lf 114363102478534) (lf 3178789) (lf 47832446984211)) (node (lf 10994520702001000833034) (lf 16711885001) (lf 3424627) (lf 10994520702001000833034)) (node (lf 1499191) (lf 136905372803241) (lf 1499191) (lf 1499191)) (node (lf 118211393167559) (lf 66528306159669) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 10134560903) (lf 14564335817) (lf 13872528070709319761976) (lf 10134560903)) (node (lf 12550627467) (lf 133605361377491) (lf 3522875) (lf 12550627467)) (node (lf 15906349229) (lf 8389369947) (lf 3473791) (lf 15906349229)) (node (lf 136901614297257) (lf 68726792478765) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 909820593553113227) (lf 113813212455051) (lf 139104127525053) (lf 909820593553113227)) (node (lf 56628540153895) (lf 16443482325) (lf 3424599) (lf 56628540153895)) (node (lf 131953275011240) (lf 14765719760) (lf 133053121708086) (lf 131953275011240)) (node (lf 103366643826858) (lf 1695919) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12013723795) (lf 15906480331) (lf 3326211) (lf 12013723795)) (node (lf 12416589993) (lf 1777753) (lf 3359083) (lf 12416589993)) (node (lf 133603213598867) (lf 15504007335) (lf 119860592590926) (lf 133603213598867)) (node (lf 1432179320012849198) (lf 1666395641519816786) (lf 1432179320012849198) (lf 1432179320012849198))) (node (node (lf 118209782145171) (lf 7583965263) (lf 3359023) (lf 118209782145171)) (node (lf 129205167038635) (lf 12765570287955625001034) (lf 3342709) (lf 129205167038635)) (node (lf 11437233557518980268054) (lf 59930565173323) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 118210990497927) (lf 139104933028083) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 891803995751907463) (lf 14564270217) (lf 136905574121656) (lf 891803995751907463)) (node (lf 120409073868939) (lf 981902380739747986) (lf 3178821) (lf 120409073868939)) (node (lf 4228243495) (lf 16980353243) (lf 117659421818926) (lf 4228243495)) (node (lf 136351858458792) (lf 139104127393965) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 385035) (lf 120410416439435) (lf 139104060407996) (lf 385035)) (node (lf 100616656707719) (lf 12617996333166656897046) (lf 3359067) (lf 100616656707719)) (node (lf 63225475784723) (lf 15705358563) (lf 126456320278586) (lf 63225475784723)) (node (lf 1548349) (lf 62129722695729) (lf 1548349) (lf 1548349))) (node (node (lf 14161436819) (lf 14832738445) (lf 3482023) (lf 14161436819)) (node (lf 15637881001) (lf 8120901717) (lf 3375473) (lf 15637881001)) (node (lf 7852171315) (lf 66528037642343) (lf 126458467762266) (lf 7852171315)) (node (lf 1745101) (lf 134706483585203) (lf 1745101) (lf 1745101))) (node (node (lf 118209782145159) (lf 16174948559) (lf 3162419) (lf 118209782145159)) (node (lf 1053937981860438154) (lf 121510733439179) (lf 3449251) (lf 1053937981860438154)) (node (lf 101717107957911) (lf 1630362445917470762) (lf 101717107957911) (lf 101717107957911)) (node (lf 127007486173319) (lf 139104664576181) (lf 127007486173319) (lf 127007486173319))))) (node (node (node (node (lf 1138823) (lf 1035945575865442438) (lf 1117027414004367540) (lf 1138823)) (node (lf 1269787) (lf 50033618231379) (lf 3424567) (lf 1269787)) (node (lf 11879686315) (lf 990912328639266970) (lf 3391869) (lf 11879686315)) (node (lf 101167352037526) (lf 15906726059) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 614411) (lf 58829174317131) (lf 14020102025498824900700) (lf 614411)) (node (lf 160532187676712) (lf 7852433491) (lf 3440975) (lf 160532187676712)) (node (lf 96768768688294) (lf 1135028616763703500) (lf 102266795671606) (lf 96768768688294)) (node (lf 11584834534455803985946) (lf 1974479) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 5301985291) (lf 1053962173263995018) (lf 210015311609918) (lf 5301985291)) (node (lf 1035923583082487942) (lf 119311441649815) (lf 3539291) (lf 1035923583082487942)) (node (lf 11289920813158069854226) (lf 1612345848116297798) (lf 1884262) (lf 11289920813158069854226)) (node (lf 103916332548268) (lf 13577380161131920359472) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 1237015) (lf 14027448523) (lf 3375385) (lf 1237015)) (node (lf 58827831894059) (lf 16711885015) (lf 3506545) (lf 58827831894059)) (node (lf 12685090997) (lf 136904835915977) (lf 133056611369066) (lf 12685090997)) (node (lf 56630687948871) (lf 133605831098546) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1105927) (lf 14027399367) (lf 13872528070710125199448) (lf 1105927)) (node (lf 6107389979) (lf 63227757748243) (lf 3391803) (lf 6107389979)) (node (lf 11879686285) (lf 1810525) (lf 3383707) (lf 11879686285)) (node (lf 8120639541) (lf 68727060930667) (lf 8120639541) (lf 8120639541))) (node (node (lf 11476885643) (lf 58829174300683) (lf 139104664527069) (lf 11476885643)) (node (lf 12081004712) (lf 16443416787) (lf 3342675) (lf 12081004712)) (node (lf 7583703081) (lf 1810649) (lf 119858981978166) (lf 7583703081)) (node (lf 103916399648923) (lf 1925295) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 3422773267) (lf 6241787981) (lf 3162371) (lf 3422773267)) (node (lf 11879653543) (lf 118761685926038) (lf 3359079) (lf 11879653543)) (node (lf 102816619585683) (lf 15638257891) (lf 2031736) (lf 102816619585683)) (node (lf 4228341815) (lf 1990771) (lf 4228341815) (lf 4228341815))) (node (node (lf 47832446984199) (lf 1712209) (lf 3309861) (lf 47832446984199)) (node (lf 102816082665643) (lf 1117012018962530504) (lf 3473779) (lf 102816082665643)) (node (lf 34638307680295) (lf 136904835670185) (lf 34638307680295) (lf 34638307680295)) (node (lf 127007486189767) (lf 68727329415253) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 11208417415) (lf 15638077641) (lf 136905641238713) (lf 11208417415)) (node (lf 14698111115) (lf 120410953375891) (lf 3162431) (lf 14698111115)) (node (lf 8707709976289488486540) (lf 8389369941) (lf 3506559) (lf 8707709976289488486540)) (node (lf 101717040857256) (lf 139104127639757) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 11543879818) (lf 129207314784459) (lf 139104597410012) (lf 11543879818)) (node (lf 56628540203047) (lf 9003002018649834406036) (lf 3473751) (lf 56628540203047)) (node (lf 1466419) (lf 1859683) (lf 136351656640566) (lf 1466419)) (node (lf 103366643826842) (lf 1080992568866095278) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14161207443) (lf 14832771277) (lf 3350935) (lf 14161207443)) (node (lf 11879653513) (lf 5973401685) (lf 3391851) (lf 11879653513)) (node (lf 837769598330101906) (lf 15503777959) (lf 126457662455886) (lf 837769598330101906)) (node (lf 178126521466952) (lf 1666395641519816754) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 12282159239) (lf 7583965261) (lf 3408175) (lf 12282159239)) (node (lf 102816082649227) (lf 12765570287955625000986) (lf 3375481) (lf 102816082649227)) (node (lf 11437260579666835849238) (lf 59930565173291) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 127007083520135) (lf 136905641320661) (lf 127007083520135) (lf 127007083520135)))) (node (node (node (lf 11275411590) (lf 15638012041) (lf 136905573990584) (lf 11275411590)) (node (lf 981886983751221386) (lf 1089988771796639890) (lf 3293509) (lf 981886983751221386)) (node (lf 11142112670088899674150) (lf 139103053766869) (lf 119858445107246) (lf 11142112670088899674150)) (node (lf 1531963) (lf 1135039063399415980) (lf 1531963) (lf 1531963))) (node (node (lf 647179) (lf 129206509461643) (lf 1139544861982818492) (lf 647179)) (node (lf 100617059360903) (lf 12617996333166656798742) (lf 3391835) (lf 100617059360903)) (node (lf 32439284424723) (lf 16242229475) (lf 128655343566906) (lf 32439284424723)) (node (lf 4094124077) (lf 70926084186193) (lf 4094124077) (lf 4094124077))) (node (node (lf 172051) (lf 8707854109071898132620) (lf 3514795) (lf 172051)) (node (lf 15637749897) (lf 8120901705) (lf 3408241) (lf 15637749897)) (node (lf 93091568025198314593337364) (lf 62129454243913) (lf 131956025983066) (lf 93091568025198314593337364)) (node (lf 14228750536) (lf 133605898215603) (lf 14228750536) (lf 14228750536))) (node (node (lf 963870385950048390) (lf 16174948557) (lf 3326259) (lf 963870385950048390)) (node (lf 1053944578930204810) (lf 121510733439131) (lf 3473785) (lf 1053944578930204810)) (node (lf 101717107859607) (lf 1630362445917274154) (lf 101717107859607) (lf 101717107859607)) (node (lf 127008023044231) (lf 139104933028053) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 1204359) (lf 1646665) (lf 1135041812513849524) (lf 1204359)) (node (lf 3959644179) (lf 63227757764691) (lf 3473719) (lf 3959644179)) (node (lf 12684992683) (lf 120960977617050) (lf 3416479) (lf 12684992683)) (node (lf 100617260679318) (lf 15772442795) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 2885902347) (lf 58829979623499) (lf 14020102025498824900668) (lf 2885902347)) (node (lf 1417385) (lf 7852499029) (lf 3457359) (lf 1417385)) (node (lf 1450033) (lf 6376087639) (lf 1490998) (lf 1450033)) (node (lf 11584825526706189451290) (lf 1974447) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 663565) (lf 1053962173398212746) (lf 8658067577) (lf 663565)) (node (lf 1035927981128999046) (lf 118211661586583) (lf 3318163) (lf 1035927981128999046)) (node (lf 102816619602099) (lf 1612345848116297766) (lf 1917034) (lf 102816619602099)) (node (lf 138551150198964) (lf 16175177937) (lf 138551150198964) (lf 138551150198964))) (node (node (lf 5838659603) (lf 14027448519) (lf 3522841) (lf 5838659603)) (node (lf 58827026554891) (lf 136903762043081) (lf 3359091) (lf 58827026554891)) (node (lf 16443187381) (lf 136904835915945) (lf 133057014022256) (lf 16443187381)) (node (lf 56630151012359) (lf 2007157) (lf 56630151012359) (lf 56630151012359)))) (node (node (node (lf 188423) (lf 14564270279) (lf 13872528070710125199416) (lf 188423)) (node (lf 12550627475) (lf 12470512453668838203410) (lf 3473723) (lf 12550627475)) (node (lf 15906250925) (lf 6241869909) (lf 3408255) (lf 15906250925)) (node (lf 8120639529) (lf 62129722712141) (lf 8120639529) (lf 8120639529))) (node (node (lf 13624369291) (lf 120410416455883) (lf 139104664527037) (lf 13624369291)) (node (lf 1368103) (lf 14832836821) (lf 3359063) (lf 1368103)) (node (lf 131953275027628) (lf 1810641) (lf 126456051843126) (lf 131953275027628)) (node (lf 102816351084699) (lf 1892559) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 82814444134824463330082835) (lf 14027432139) (lf 3187075) (lf 82814444134824463330082835)) (node (lf 12416524455) (lf 118761685827734) (lf 3424615) (lf 12416524455)) (node (lf 133603213631667) (lf 128108608643271) (lf 2064508) (lf 133603213631667)) (node (lf 4228341807) (lf 64329148555315) (lf 4228341807) (lf 4228341807))) (node (node (lf 12282159251) (lf 5436465229) (lf 3326245) (lf 12282159251)) (node (lf 96218878664843) (lf 1794139) (lf 3506547) (lf 96218878664843)) (node (lf 11437260579666835947558) (lf 1080992019110232232) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 113812943986823) (lf 68727329415221) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 13355901063) (lf 14027399305) (lf 136905641107641) (lf 13355901063)) (node (lf 14698373275) (lf 133605092909203) (lf 3350935) (lf 14698373275)) (node (lf 1433647) (lf 14832853205) (lf 3539327) (lf 1433647)) (node (lf 136351858475188) (lf 139104127639725) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 13691363466) (lf 120410282221707) (lf 139104597409980) (lf 13691363466)) (node (lf 56628003266567) (lf 1761367) (lf 3490135) (lf 56628003266567)) (node (lf 63225610018867) (lf 63229100089443) (lf 1523770) (lf 63225610018867)) (node (lf 103366643761306) (lf 1974385) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 12013756563) (lf 15906513101) (lf 3416479) (lf 12013756563)) (node (lf 15637815465) (lf 5973401673) (lf 3441003) (lf 15637815465)) (node (lf 1089971177462849682) (lf 1044962122311188646) (lf 128656685744206) (lf 1089971177462849682)) (node (lf 1679561) (lf 1666395641519685682) (lf 1679561) (lf 1679561))) (node (node (lf 14429642887) (lf 14027448525) (lf 3440943) (lf 14429642887)) (node (lf 129205167055019) (lf 12765570287955624935450) (lf 3408249) (lf 129205167055019)) (node (lf 11437260579116744491030) (lf 59930564976683) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 127008023109831) (lf 136905641320629) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 13423149193) (lf 8560262142083443769480) (lf 1121530463204868280) (lf 13423149193)) (node (lf 1279072873453092876) (lf 1089990970819895442) (lf 3342661) (lf 1279072873453092876)) (node (lf 11879702699) (lf 139103053766861) (lf 126455514972206) (lf 11879702699)) (node (lf 32439015923739) (lf 1080994218401956012) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 385031) (lf 129207314768011) (lf 1056863) (lf 385031)) (node (lf 127005875364007) (lf 12617996332616565440534) (lf 3440987) (lf 127005875364007)) (node (lf 63225878470707) (lf 16242262243) (lf 1687630) (lf 63225878470707)) (node (lf 8389107771) (lf 13577380161132188991568) (lf 8389107771) (lf 8389107771))) (node (node (lf 3556941843) (lf 1695823) (lf 3547567) (lf 3556941843)) (node (lf 1400875) (lf 14564384981) (lf 3441009) (lf 1400875)) (node (lf 12416622771) (lf 62129454243881) (lf 133055537627226) (lf 12416622771)) (node (lf 1630279) (lf 134156727894226) (lf 1630279) (lf 1630279))) (node (node (lf 5972877333) (lf 16174948553) (lf 3424565) (lf 5972877333)) (node (lf 1053944579064422538) (lf 121510733373595) (lf 3539321) (lf 1053944579064422538)) (node (lf 100617327796375) (lf 1630361895557480490) (lf 100617327796375) (lf 100617327796375)) (node (lf 963883583378350214) (lf 139104933028021) (lf 963883583378350214) (lf 963883583378350214))))) (node (node (node (node (lf 1204363) (lf 7047094345) (lf 1135043461982617780) (lf 1204363)) (node (lf 6107127827) (lf 63228026216531) (lf 3522871) (lf 6107127827)) (node (lf 15906218155) (lf 120960977551514) (lf 3441021) (lf 15906218155)) (node (lf 1515577) (lf 1062978719843958954) (lf 1515577) (lf 1515577))) (node (node (lf 10403029131) (lf 58829979639883) (lf 14020102025498824769596) (lf 10403029131)) (node (lf 1482921) (lf 14564368595) (lf 3490127) (lf 1482921)) (node (lf 7583703087) (lf 6376087631) (lf 113261912113206) (lf 7583703087)) (node (lf 11584834533905444192282) (lf 1925351) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 401417) (lf 6241755211) (lf 8658067569) (lf 401417)) (node (lf 1035927981531652230) (lf 118761685926086) (lf 3514795) (lf 1035927981531652230)) (node (lf 133602945179827) (lf 1612345848116068390) (lf 1966192) (lf 133602945179827)) (node (lf 138551150198956) (lf 16175145169) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 5838921751) (lf 13893198023) (lf 3522845) (lf 5838921751)) (node (lf 58827831861259) (lf 16711885013) (lf 3391859) (lf 58827831861259)) (node (lf 16443220149) (lf 136905372803273) (lf 16443220149) (lf 16443220149)) (node (lf 56630687883271) (lf 68727597867123) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 319495) (lf 15638012103) (lf 13872528070710125068344) (lf 319495)) (node (lf 14698111123) (lf 120410953392339) (lf 3506491) (lf 14698111123)) (node (lf 12684992653) (lf 6241869901) (lf 3441023) (lf 12684992653)) (node (lf 136901614297269) (lf 62129722712109) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13624500363) (lf 129206509478091) (lf 139104664395965) (lf 13624500363)) (node (lf 56628003282983) (lf 16443449557) (lf 3408215) (lf 56628003282983)) (node (lf 131953275027624) (lf 1777873) (lf 131953610063926) (lf 131953275027624)) (node (lf 846779546229620890) (lf 1892527) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 10403111059) (lf 14832738507) (lf 3293443) (lf 10403111059)) (node (lf 15637749927) (lf 118211594469526) (lf 3457383) (lf 15637749927)) (node (lf 133602945163411) (lf 15504007367) (lf 117661569302606) (lf 133602945163411)) (node (lf 4228309039) (lf 63228563054643) (lf 4228309039) (lf 4228309039))) (node (node (lf 14429642899) (lf 5436465225) (lf 3309867) (lf 14429642899)) (node (lf 102815948431499) (lf 51133398212635) (lf 3539315) (lf 102815948431499)) (node (lf 11437260579666835947542) (lf 1925227) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 127008023060679) (lf 13724918087124272185396) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 13356032135) (lf 15638143177) (lf 136905574121688) (lf 13356032135)) (node (lf 120409073868947) (lf 133605361344659) (lf 3547567) (lf 120409073868947)) (node (lf 34637770743847) (lf 14832853197) (lf 1425454) (lf 34637770743847)) (node (lf 136351858475176) (lf 139104396091565) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 13691617421) (lf 129207314800843) (lf 139104597278908) (lf 13691617421)) (node (lf 100617059377319) (lf 12617996333166656897094) (lf 3539287) (lf 100617059377319)) (node (lf 32439150206995) (lf 194621209395299) (lf 113262180548666) (lf 32439150206995)) (node (lf 102816283967642) (lf 70926084186217) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14161240211) (lf 15906611405) (lf 3449251) (lf 14161240211)) (node (lf 12416524425) (lf 8120901719) (lf 3457387) (lf 12416524425)) (node (lf 1089973376486105234) (lf 1908841) (lf 133054732320846) (lf 1089973376486105234)) (node (lf 1745097) (lf 1666395090623021106) (lf 1745097) (lf 1745097))) (node (node (lf 14429905047) (lf 14027448521) (lf 3522863) (lf 14429905047)) (node (lf 129205167022219) (lf 12765570287405265141786) (lf 3424633) (lf 129205167022219)) (node (lf 101717107957927) (lf 1630362445917470794) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211393151111) (lf 139104664576213) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 1138699) (lf 1663051) (lf 136904768684216) (lf 1138699)) (node (lf 1269911) (lf 1089990970954113170) (lf 3359055) (lf 1269911)) (node (lf 11879702695) (lf 16980353237) (lf 128654538260526) (lf 11879702695)) (node (lf 11584834534455804051498) (lf 1974507) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 647175) (lf 981897982156300426) (lf 1056831) (lf 647175)) (node (lf 127005338427527) (lf 119311441748167) (lf 3473755) (lf 127005338427527)) (node (lf 63225610002451) (lf 1892455) (lf 1753174) (lf 63225610002451)) (node (lf 139100906021045) (lf 13577380161132188991536) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 434197) (lf 12322848423588720623686) (lf 3383707) (lf 434197)) (node (lf 58827026571307) (lf 136903762043093) (lf 3457393) (lf 58827026571307)) (node (lf 12685058227) (lf 66527500754985) (lf 131956831289446) (lf 12685058227)) (node (lf 56630151028807) (lf 134156727894194) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 1261038683465875464) (lf 1080978823360118984) (lf 3359031) (lf 1261038683465875464)) (node (lf 1417261) (lf 120410684874907) (lf 3187075) (lf 1417261)) (node (lf 101167352135846) (lf 15906726115) (lf 101167352135846) (lf 101167352135846)) (node (lf 1035941177416278150) (lf 136905641074869) (lf 1035941177416278150) (lf 1035941177416278150))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a2b3c291058d 0x7741634569824e 0x15b62b483c28ad7 0x11d22b7c50b0995) (w 0x13e427b457189f2 0x13dc27c84dc8ae7 0x15de1ac840a8aeb 0x15e622f85090885)) (q (w 0x14222bdc50b09e5 0x142c244457d8a16 0x126c262846a8aff 0x133a2c0c1d30146) (w 0x16161a4858388b2 0x15f6221857d09e5 0x15ec23f45878aee 0x162628584d88af7))) (q (q (w 0x2cc08d45098a12 0x144e28984428b17 0x1636221845d0a29 0x15b22c7c1cd0a2d) (w 0x544004456d86b2 0x11e627f84788b23 0x101a2c9c0770141 0x844166459582ca)) (q (w 0x162426545978416 0xd641a383bd0b33 0x54a2cdc4450716 0x41c21a459d82ba) (w 0xc642a6459f820a 0xfc41f045a18a82 0x169622f85008b47 0x129a252c4e10949)))) (q (q (q (w 0x142c25c44a7898e 0x116e22d848e8b4f 0x1302247c5050915 0x169c280445b88b6) (w 0x143e28784428b4f 0x76a2c6c58d090d 0x145a2d4c321063e 0x16b629e85ab8762)) (q (w 0x14f42d7c27503b5 0x16ce04980088b63 0x142c23f45b5811e 0x16e62bd81728b6f) (w 0x12b2258c4f90961 0x117423b44ad8a16 0x16ee25884a288ef 0x140a2dec31d03b5))) (q (q (w 0x12640e945bf8a0a 0x28c229846c8b83 0x11b61f8841a88a7 0x222e1c0950141) (w 0x171e04885c5811a 0x145a2e4c0910141 0x123c24045cb839e 0x17360ba81a1091f)) (q (w 0x127a2e7c3f107bd 0x141425d45d18a16 0xbcc2e9c4af0977 0x1116222854a8bab) (w 0x16a40ed827b0661 0x106c20f83fb06ce 0x17661f884168baf 0x12ca2edc4490a95))))) (q (q (q (q (w 0x15c424145dd8b06 0x177e27c84a28ae3 0x17862b082870ab1 0x178e2a082870a91) (w 0x137a2f2c359068d 0x142c26844df88b2 0xef42ba84108bcf 0x65c05381948bd3)) (q (w 0x65e27c84e8832b 0x722285c50b09c9 0x7dc00c45eb82c6 0x17be28584d88bdb) (w 0x17c627385050901 0x169621385a509c9 0x10f409e81bd07a6 0x1d403780088be7))) (q (q (w 0xe2c1ac85e88beb 0x58c0d945e9887a 0x16fc27a45f782ba 0x13fc22544f58846) (w 0x28c00084690bf3 0x37e06f80e50bf7 0x139a072c1b90365 0x142c27944e78a0a)) (q (w 0xf4c2f8816e8a17 0x17c40ba45fd8882 0x22ffc44107a6 0x22225c44d0896) (w 0x136a226c07300da 0x11c04046018b7e 0x5cc23f845f08c6 0x19c220818905ae)))) (q (q (q (w 0x5cc2bd841088c7 0x122c28284728af7 0x181604a83048c07 0x1242303c0b302e5) (w 0x1bc050445d88ba 0x182603680a08923 0x1402305c0b30691 0xd64208457f8afe)) (q (w 0x127e2c4849e8c1b 0x2822c4c3e50865 0xc6c2de460f80a6 0x184615784028b7b) (w 0x184e1e883890b11 0x135a30ac2fb0369 0x1866246861789c2 0x186e21c81670865))) (q (q (w 0x134a30ec13d0341 0xf9421a461f8a0a 0x68c30c83788c43 0x188e155829a8c33) (w 0xddc27484f909a9 0x11740cf44e987a2 0x189e15884388c4b 0x1832314c3e5081d)) (q (w 0xe2c214462b887a 0xc2c2d081bd0c5b 0x15c2d9462f887a 0x14f22d9c301060e) (w 0x14fc19486318752 0x76c13b82688c67 0x14f42d98315062e 0x14fc19285410652)))))) (q (q (q (q (q (w 0x152c1ab84168c6b 0x136431bc56d0786 0x38c08d847108be 0x15a418085350556) (w 0x76c197832d012a 0x9d405085470a86 0xeb42d6826b04ee 0x4c13483a30762)) (q (w 0x2b4220843d0c6a 0xc942a083290a7a 0x18d631985450a7e 0x107c31cc40707bd) (w 0x5f40bd80a70536 0x28406380c300a6 0x83c18c83090762 0x76c0f58339041a))) (q (q (w 0x16d41838315062e 0x14f41928541002e 0x18cc31a853f0652 0x18ee1c5854c8c6b) (w 0x153231ec1890a95 0x6e40de83890872 0x134c31fc1a306f6 0x46c23984550916)) (q (w 0x16b42a3856901c6 0x25429a83a30762 0x1104050808305fa 0x1504194853d015a) (w 0x18cc2a2853f064a 0x134e0098635043e 0x18ce1d883ad018d 0x16d400480a100da)))) (q (q (q (w 0x14f431a823909a6 0x14fc19285410652 0x18d600980a089a7 0xb2c0f482dd03b5) (w 0x99c1674641859e 0x284016800900ae 0x282321c4d300ee 0x1504322c0770b6a)) (q (w 0x134c29e8647864e 0x192e02a80a08c93 0xb32321c6430c91 0xb32324c2e103d2) (w 0xa9c154833104c2 0x986324864103b6 0x6041ef81650331 0xce431a809b029a))) (q (q (w 0xc116822f053a 0xb8c05c80c1000a 0xb3c15382e103b6 0x4c2698017059a) (w 0xbfc05046358c86 0x193e19385410c9b 0xb3c32786350a79 0x134c3218013002e)) (q (w 0x9a42cb85b08c6b 0xb3c153863504ba 0x4c2698017059a 0x190e020853c8c6b) (w 0x18d605d85170c6a 0xf02327c2910611 0x191c26946518716 0x13e426646478c6a))))) (q (q (q (q (w 0x46c30181a68ca7 0x151c2a2856901c6 0x60409983a30752 0x110428b80c3019a) (w 0x14d4041853d015a 0x1dc32386350b8e 0x191c29e83b109a6 0x284323853d075a)) (q (w 0x16c2301c4d300ee 0x76a2d8c53d04ee 0x16e42064635862e 0x152c1f2818906b2) (w 0x33c030841f0566 0x150c06280a7019a 0xb1c031806f03ea 0x2b4220843d0c82))) (q (q (w 0x134c16e86030a4a 0x16c413c8547065a 0xb22030c27504ba 0xb740308013002e) (w 0x18612e84d30b62 0xace0098017059d 0xc22156c2ad03b5 0x16e62a082b30b6a)) (q (w 0x180c320c3b1018d 0x5c1344647875a 0x18603086470cab 0x18429e83270b71) (w 0x5c166406189a6 0x14f431980130b73 0xa3c16e8541064e 0x191e030860309a6)))) (q (q (q (w 0x16c41d686550c81 0x190632386030a7a 0xc406280a5006d 0xc5c2da8121075e) (w 0x195e02085168243 0x180c2d980090242 0x190419385410526 0x1532090c4d300c2)) (q (w 0xf941f381b9086e 0x13cc245840f0342 0x11fc240845f08aa 0x25429a813d02da) (w 0x62418b83070106 0xb8c170854b03b6 0x2b4220843d05a2 0x152432386030a4a))) (q (q (w 0x190419385410522 0x5c16684d300c2 0x18626981210026 0xf941f384170a95) (w 0x1684138859a8243 0x151c20f854b0662 0xe9406683270a8a 0x834105820f0756)) (q (w 0x7fc06380c50a7a 0x2b41a982670a86 0x5c0ee80610c06 0x120604780a0818f) (w 0xc9c2cdc6330a79 0x134c2fa84810a82 0x17fa319c0090c06 0x10ec09e854d07ce))))))) (q (q (q (q (q (q (w 0x152c20185350386 0xe740aa841f036e 0xcd405280a7019a 0x195c1d78543018a) (w 0x1524198821304fa 0x18c16382f90522 0xb8411e85450142 0x149405683270a82)) (q (w 0x7540168007018e 0x184319802f03ae 0x180c2cd84d30c06 0x4c605481308bff) (w 0x76c14782dd058d 0x134c1938541046a 0x18431985ff018e 0xefa2cdc6030b36))) (q (q (w 0xdce08d834506e6 0x115c23884cb09ba 0x13cc27b85ff88be 0x6241ac85690c56) (w 0x151416882e30a96 0xea416685430a8e 0xeb42d683b10746 0x2b4220843d04ba)) (q (w 0x31c301852509a6 0xaca063c59b0026 0x4c03084d30c9a 0x14f419385410b36) (w 0x134431f4061818e 0x76a063c4410912 0xcc2269c2af0432 0x16d400c84d304c6)))) (q (q (q (w 0x68c0dc843704ce 0x135c17e8459091a 0x9441bd82410486 0x87c03084410712) (w 0x166e2a2802d0106 0xb412682630481 0x134c00c85b48c07 0x134e01680610486)) (q (w 0xc9402b82cf0a7d 0x10ca319c5410136 0xbf4301833109a6 0x14fc194853d045a) (w 0xb431982ff059e 0xb4133824089a7 0x4241e485468c07 0x70c2a1857706ae))) (q (q (w 0xb442a584f30816 0x117c1f2816703f6 0x10e42da833105c6 0xca429f80c70866) (w 0x934133853d048a 0x166c2698603049e 0x20c10f843d0a8a 0x1502205c535005a)) (q (w 0x8bc119853d064e 0xb7417081da845f 0xbfc29f82cb09a7 0xb429e823f0652) (w 0xc94130853e8b37 0x8bc2cd82370a82 0xb41d88240845f 0x4240e14261845e))))) (q (q (q (q (w 0x10cc21c81670246 0x145c130824f04a2 0x18420580dd01c6 0x102e29a822f0a8a) (w 0x61c0c481830a49 0x17a613885e88b37 0x151c301c3a50cad 0x152c2a1859b0bd2)) (q (w 0xb3c17181fb05a2 0xbfc29f85b50662 0x18429e82450652 0x93c1178545005a) (w 0x99c31945e9849a 0x153401685e9045a 0xe8c2a342678816 0x116426b837b0716))) (q (q (w 0x145c07181a3091a 0x6f4133824104c2 0x87c220840b0a9a 0x8bc2a2802d0106) (w 0x7dc16742618a6a 0xb404a824484cf 0x13dc05985fe8817 0x18ac2b4852509e6)) (q (w 0x150c2a3818306b2 0x16b41d883a301ae 0x152c00e859b075a 0x171c16882e30bda) (w 0x93c126853f0662 0x1504121832503aa 0x984205825d012a 0x110421e822f0a8a)))) (q (q (q (w 0x8be050802d00c2 0x118c0b985710235 0x98603384410312 0xa9c205c2e903b5) (w 0x986059826088c7 0xb322b8c0a50331 0x142c1ea45e989a6 0x153409e83e7081e)) (q (w 0x18440c184370a4a 0x29405380d70386 0x642cd8535003a 0x10f418385b3012a) (w 0xb442a4822f00c2 0x142e0ea82810a96 0x142a2f6c0e30a69 0x17a416682e30522))) (q (q (w 0x984292450b859e 0x36c20e81830a96 0x16c400e82ab01ae 0x9a4071832f04ee) (w 0x151404a80190a6a 0xea418385b30a86 0x14f418083ad0b5a 0x184285853f0652)) (q (w 0x9d42f440db845e 0x8bc192853f04d2 0x36c2a083270a7a 0x165c15481da81b7) (w 0x9a406d8253059e 0x17a2129c22f0a7a 0x94c1938541062e 0x16c4134425381b6)))))) (q (q (q (q (q (w 0xc9429e8541062a 0x36c129853f0652 0x59420240db845e 0x282129c417083e) (w 0xca429e426185f6 0xb2c2da853f03da 0x36c106822f0612 0xc5418b81db04c2)) (q (w 0xd041bc42618a82 0x135c1a0c3bf0236 0x115422c84d908e6 0x1224245848d08be) (w 0x10f40de838b0346 0x70a20ec0e30882 0x10dc1ef839902be 0x10742a683f10866))) (q (q (w 0x151c2a283390ad2 0xec41d183a90a86 0x16b417581f90a6a 0xca42d980950a7a) (w 0xafc0ed853f0536 0x20c02b820d054e 0x98418383310602 0x7e62a080db045e)) (q (w 0x18d2117c22f0601 0xdc41df4261862a 0x132c06384dd0686 0x13cc27b845f08ae) (w 0xd64315856901c6 0x171c2a385450a6a 0x2841d183a90106 0xb44171854b0b36)))) (q (q (q (w 0x774030843d0662 0xec428b80db03ee 0xc9c29e83ad0a86 0x31e0fc83250a7e) (w 0x14d420ec5690839 0x20c2e385470a8a 0x153405083a30752 0x145c2a180c70b52)) (q (w 0xec41d6864903ee 0xc9c192853d0a7e 0x145a063c0db03f2 0x29409641f9883a) (w 0x10f431b412d825e 0x99429e412f8ad2 0x186220ec0db018e 0xd5c09044738882))) (q (q (w 0x132c272834307a2 0x4941e084d908be 0xe2c23980dd0246 0xcd4030843d037a) (w 0x1226082812288e7 0x10e40b381c30212 0xecc239854d0866 0x150c29a80610a8a)) (q (w 0x136409744738a8e 0xeac32b412f88be 0x76c12a827b08e6 0xa4415f828f0a92) (w 0x2540fd822f0502 0x9ac0ee80830b6a 0x97406d80c70416 0xca429f83270a82))))) (q (q (q (q (w 0x31c19680a1083a 0x36e17c8268818f 0x76c13b81e9058e 0x8be18b84d3062a) (w 0x107629a8133036d 0x31c03185f30bfa 0x122e19a854488e7 0x16941ea44dd8a86)) (q (w 0x13de21e813d037a 0xe2c2a183a10a8d 0x6d407b8545066a 0x10f421384230372) (w 0x6dc07986568a17 0x117c27283d50266 0x13dc29a850b0a02 0x11fc1d5812e8a17))) (q (q (w 0xcd4138816f0a8a 0x106c2a18547030e 0xf342a5836306ce 0x142c1f283e70242) (w 0x4be06380630882 0x6f40cf848f02dd 0xc429a80dd027a 0x58c0ae80370366)) (q (w 0xdac0c381930152 0xf9c090854b0836 0x31c031844107ca 0x106c2a543cd8a4a) (w 0x17f40b0815d0312 0x6e40d9813302aa 0x139422f8501084e 0xf3427b83d10a6a)))) (q (q (q (w 0x31c031843d025e 0xbe414885490a4a 0xbb42d0830b0502 0xc5c269831503b6) (w 0x17d4049807700de 0x4be063822f0a7a 0xbc11e848b08e5 0x94c2a581890612)) (q (w 0x168418585490242 0x24c18c831505da 0x7240528192845f 0x54c20381b5083e) (w 0xce41f183dd02c2 0x8bc327802f047a 0xb1c10781ef0a86 0x1bc2928093025e))) (q (q (w 0x76c26980770bea 0x31c18a8319062e 0xc1401685f4825f 0x4bc06382910602) (w 0xf362fa80c6845f 0xf34049812f0609 0xf442f783c0879b 0x11ce21e81210716)) (q (w 0x107c1fe80d10325 0xd641c4854b0866 0x49421e83c30782 0x139430983768917) (w 0x122c26c845f09a2 0x48c09284730a9a 0x151c13580610766 0xd542a28543066a)))))))) (q (q (q (q (q (q (q (w 0xcc4030821304fa 0x8f40ed833d00ee 0x87c11c8235005e 0x15240978093060e) (w 0xb041628281045e 0x17d41e6828f018e 0x16dc26c412f818e 0x105a117c3bf02e6)) (q (w 0x108c1e6c35707ca 0x10f426c8501077e 0x61c1ab841e88e7 0x11fc2658173068e) (w 0x122e220847308be 0x152c0c48359045d 0x15142b4838b0916 0xe8c1d480b30a8e))) (q (q (w 0x16a42a685ad0762 0x7740fa81e90a86 0x14940318441087a 0x31c198830b00ee) (w 0x4bc2a083270a7a 0x11d4267837283eb 0x117c22b845909b2 0x5cc23f8483090a)) (q (w 0x110421e818906b2 0x5740c9422f8166 0x106c1ef836b06e7 0x8bc2a583f1082e) (w 0xce42a185470ad2 0xa7419181db0a8a 0x16b41d683b10746 0x9a4154824f0476)))) (q (q (q (w 0x18c19881f5058e 0x1bc19385f50a7a 0x4bc2a080770a4a 0x8c413441f5818e) (w 0x14f40fa82c309a6 0x4bc2a083270bea 0x3641b641f5818e 0x152c118c4170836)) (q (w 0x49c2a18545045e 0xaac2d683ad0752 0x1dc2928063058e 0x16c416e8277018e) (w 0x14f40fa82790a8e 0x9940978541064e 0x1504193853d03ea 0x27c0634127825e))) (q (q (w 0x374071841c825f 0x11c423f811b02ea 0x8bc2a5847308be 0xcac059838b0ad2) (w 0xec41d185430a8e 0x18c22085ad075a 0x113429282370a8a 0x1504194853d0472)) (q (w 0x1684185812f018e 0xc14093853f064a 0x14fc1928541025e 0x8bc2a5412f824e) (w 0x150c2a384630ad2 0xeb41d883a30662 0x8b403182630b5a 0x113429282370a8a))))) (q (q (q (q (w 0x31c194853d0472 0xc942a0812f05f2 0xc1a097c1270a7e 0x7d62a085a1013e) (w 0x150c2a381f90a89 0xec41d183a90a6a 0xc1c0418095075a 0x4bc0fa85410a7a)) (q (w 0x49c29f8329064a 0x136c1a041f9818e 0x117c22a847109a2 0x18bc07185010a06) (w 0xec428b8441087a 0x14fc194853d064a 0x3bc2f5422f824e 0x5340db81b302fe))) (q (q (w 0x15a403d822f0a6a 0x150c2a385450716 0x7ac1d183a90012 0xbec14d8269002a) (w 0x7d4210806100a6 0xec418b81db018e 0x15040fc83150b62 0x14fc194853d064a)) (q (w 0x9a2030c12f024e 0xc220fac5b5002a 0xc542d881f500c2 0xca429e80c703f2) (w 0x49c29f83250a82 0x9dc2d74061825e 0x60406680c2818f 0x10a2097c185024f)))) (q (q (q (w 0x12620fac45f0a02 0x7e60e980010bf2 0xebc117c3ab0671 0x10bc0b38406846f) (w 0x99613e81da8477 0x6da13ec14d0309 0xdac20b4315829a 0x10bc0b381c88683)) (q (w 0x10f6029807a883b 0x7f222ac3090c9e 0xac41ee41fd841a 0x116618c843688af) (w 0x117e1b582e5082d 0x118e20b80d90835 0x11c6167820d0595 0x11ce184824f0609))) (q (q (w 0x143223ac14d07c5 0x110c178847f8976 0x88411481f88907 0x8a617182ca8443) (w 0xc14180802d0481 0xdf40ce83d6890b 0xbc40fa84b8833b 0x122e1c5837683eb)) (q (w 0xa0e144828303f1 0x992144c2e70815 0x138425f426584f6 0xdf4178827b89ae) (w 0x5840b381b08817 0x12660a683de891f 0xc5225cc58d02dd 0x32c06144cb81ee)))))) (q (q (q (q (q (w 0x133e28684428197 0x134621185030a0a 0xcc224ec49d03a5 0x16641a144d784d6) (w 0x12d626384b489c3 0x1452272c27f0661 0x110c0d384f788ba 0x121e24b8486834f)) (q (w 0x140e16380150595 0xb1a282c1ab0141 0x107a285c50303fe 0xb8c118450d8322) (w 0x166617183308b1b 0x6042cdc0130185 0x29c2cd45a582fe 0xcc22cdc17f0302))) (q (q (w 0xef22d7c25704aa 0x142422145b384e2 0x16de1ac83428a13 0xef22f4c0530301) (w 0x59c0d945eb86ae 0x17ce15584168bdf 0x6022fcc3f10865 0xc5c18045fd882a)) (q (w 0x33c1b642338466 0x184e1f284228bff 0x101a0e9c49b03a5 0x126e1ee83e302c2) (w 0x142a288c5110885 0x131c260461985c6 0x131e04c83088983 0x9fa27bc4f70885)))) (q (q (q (w 0xc7c219462b83b2 0x18ce04180a08c5f 0x133227bc4f70341 0x11fc17944cd8bbe) (w 0x177e045847f8886 0x97a31ac5a90865 0x2e40c2463783c6 0x8ee158823a8173)) (q (w 0x17322bbc4490aed 0x113c00045cd8396 0x62288000889f 0x28a026c4610099) (w 0x11ac051445188d2 0x56e23e815a8147 0x110a0e8c49303a1 0x13e40ad44438a2a))) (q (q (w 0x118624b846482b7 0x132232c49708cd 0x13fc0e8404d892e 0x113e262844e83a3) (w 0x11ea0e9c4c503a5 0x12540004467892a 0x11a6224856c8003 0x18da235c24f0661)) (q (w 0x12ec250447b844e 0x124e2bf842488fb 0xbca24ac33907b9 0x12ec26744978116) (w 0x120e1138482898b 0x13e614c805907bd 0x6040bf80730195 0x14029812e8197))))) (q (q (q (q (w 0x145608281c889ff 0x6dc0d9810501f1 0x15fe00380570adb 0x104231bc5090781) (w 0xaa422b463f8ae6 0xf7c15583e288af 0x191e2e982f68c83 0x10dc326c1110739)) (q (w 0xbd2317c62f0cb3 0x22c21485a78b4e 0xef232dc1bd0622 0x14c14c45098a12) (w 0xf0430084248cbb 0x198614083e08cbf 0x18da331c4c505e9 0xa0418246378716))) (q (q (w 0x93418046658106 0x199e18b85990522 0x128a334c1fb059d 0xbc2335c3d1032e) (w 0x174c15c447d88fa 0x1304179466d85e6 0x1304271466f89da 0x108a271c3bd05e2)) (q (w 0x16fc17883d106e2 0xef424f825e8ce3 0x19ce1d0850a893f 0xadc1bb86170965) (w 0xa1c11381e3066a 0x19de04a83068ceb 0x10ca33cc04f0011 0x19ee1fd86598cb2)))) (q (q (q (w 0x6ca27fc05909fd 0x12f233ec0830266 0x16fc211467f832e 0x1a0e1c584228d03) (w 0xb3416380530539 0xf7a343c1ef0d0b 0x91c12f43f987f2 0x3400042478496)) (q (w 0xa34255825f0046 0x3615b82bb0092 0xb32011c0790cd1 0x7bc163404983ba) (w 0x6dc0e080f88497 0x101c2ca859a851b 0x12ae0fd82cc880f 0x6dc0da815f02a9))) (q (q (w 0x5be099816e8b37 0x19a618380570535 0x15fa344c1e3056d 0x82c342457f80b2) (w 0x75c343468b83ae 0x7540eb83228d0f 0x1a3e14083d48d1b 0x15c348c241060d)) (q (w 0x1a4e242829b000e 0x11a234ac14d02fd 0x7c4166469784e2 0x60c0ae81568d33) (w 0xb4420d469b830a 0x76a34fc1870d3b 0x12aa16fc2e505be 0xac412946a180f2))))))) (q (q (q (q (q (q (w 0x19a633483008d47 0x1a961ca81c10871 0x6c40da805502a9 0xcee1d3833a8d4f) (w 0x1aa6287819707a1 0x106a355c14b0309 0x59c20246ad831e 0x1ac61b2850c8d5f)) (q (w 0x1ace1b680a70809 0x7e2344c2870d11 0x17f41ef46b5861a 0x1ab61fa86ac8bfb) (w 0x10da2dec5bd0bf1 0x94418046b78222 0xc742fc46b984ae 0xa4435c82de863b))) (q (q (w 0x1af60a681b28d77 0xc7616f86bb0639 0xf7235dc3970869 0xfec11844f989f2) (w 0x19ec0ed46bf83ae 0x75c0f486848cf7 0xd7c05883448d83 0xd7e0ee83428163)) (q (w 0x184a361c24f0559 0xa5416546138716 0x39e073837c8d8b 0x13b2363c2a70539) (w 0x95432646c9896a 0xe7212ac4370866 0xa1c15c464d83b2 0x1b3614382b68d97)))) (q (q (q (w 0x1042367c3590785 0x174c15e457d8afa 0x116c0d146d185e2 0x1b4e10f826888b7) (w 0x11ea36ac3fd0835 0x68a23ec22708fa 0x121c0b946d788ba 0x1b6e13a82888db3)) (q (w 0x55a36ec2af0809 0x1b7e0bf818300da 0x28232fc43f0cbd 0x7dc16646e180ea) (w 0x6d40af81b68dc7 0xabc15383dc8dcb 0x1b9e1538298855f 0x1752374c15f086d))) (q (q (w 0xc022eac6cd050e 0x1972375c30700ae 0x191c344465d854e 0x174c15b4647850e) (w 0xd6431f45d385ee 0xca423d800c8c7f 0x10e2376c4ad0ba2 0xfd41ef46ef821a)) (q (w 0x24407c46f18292 0x1540d846f38362 0x35c00e46f5836a 0x1a8e35184168def) (w 0x1ace12986b30461 0x61c1e885f102e5 0x17c620b841f07ca 0x722240c06f0901))))) (q (q (q (q (w 0x1bee08486f982be 0xb3237ec17d036d 0x7dc13386c78d8e 0x1c0602880088dff) (w 0xf8c1ee816102a5 0xb2c10681fe8e07 0xa4e1498705859e 0x2b41e181250245)) (q (w 0xa441f1470784e2 0xf740b083e28e13 0x54c1f1470b8522 0x166a385c2910e16) (w 0x7741a4470d81e6 0x3340ab81808e1f 0x1c4634d80c3014e 0x2be05a80af0bf5))) (q (q (w 0x105a2fdc13d07a9 0x139c1ea471385a2 0x46e23b811a8e2b 0xb3238bc13d02d9) (w 0x64a38cc217041e 0x1c6e20d846302c6 0x122357c42f0d5d 0x23c307404985a2)) (q (w 0x1c761f883dc8c1f 0xce2146c28d0365 0xaa4183471f875a 0x1ea263c4c70536) (w 0x282390c003000e 0x1cc3804723889a 0x10e2392c18302fe 0xcd41bc47278732)))) (q (q (q (w 0x83c100472981c6 0x1cb610682008e57 0x54a397c3f10931 0x93c0af83870352) (w 0x1cc61c98433086a 0x10d417c81a9070d 0x10c430a47338866 0x10dc0d583068863)) (q (w 0x1ccc1c083830862 0x85c27c84190b3a 0x16439881db05be 0xabc1f883df07ba) (w 0xe540e0843485bf 0x118c2ce815d0156 0xf7402c82df0836 0xf0a16fc3f107be))) (q (q (w 0x172c292438184e2 0x10c604880088707 0x106a2e5c4470779 0x18561ef846306e6) (w 0x110a398c0950369 0x113c23746258c4a 0x2540db40e981d2 0x48c1d780c4889f)) (q (w 0x11be04881b4818b 0x1cce17d82a90539 0x10fc11385a70c59 0x19042ca45a78882) (w 0x234050459587be 0x1cde1d285468e6b 0x19ba39cc0550309 0x15242a083d50622)))))) (q (q (q (q (q (w 0x20c220827d012a 0x171c0e685348cdf 0x1cee05e80c10a2e 0x2fc0e585c70a69) (w 0x2fe39d83830a4a 0x14fa39dc58f0a69 0xe0a39ec54303c6 0x58c0d8473f8756)) (q (w 0x1d0e1f185488e83 0x161425f47458502 0x1d2615482988e8f 0x10ca313c6270805) (w 0x5743a046b78d6e 0x34406681228e83 0x100631384008e97 0x7fa313c2e30331))) (q (q (w 0x1540c280bd0762 0x15c16782cb041a 0x4ba3a6c0770012 0x1540c2874d06a6) (w 0x1dc0048057059e 0x1dc05f812e86a7 0x1d3e11b83de8e9b 0x1d3a32dc2270cb5)) (q (w 0x1d4e313875182ca 0x1d562cc85d90645 0xa743aa87510331 0x7540eb820b0e32) (w 0x33400382cd03fe 0x5dc3a680bd0e0a 0x1d461a9809300ee 0x1d4415387530539)))) (q (q (q (w 0xd4c04980070e0a 0x1d3405e80cd00ee 0x5dc3a683b102ee 0x1d461d887048e9b) (w 0x189c2c68719082d 0x1c141ec87538332 0x1d2c1d783a50762 0x61434d815d0e76)) (q (w 0xd4c003802b0e9a 0x6121a9c59300ee 0x1cec0cc80bb02ba 0x48c1d580fa8e9b) (w 0x29406880cd0e76 0x1dc3a647558006 0xf723abc3530eaa 0x26a3acc2cb082a))) (q (q (w 0x28411b87590522 0x1d5c39d80bb0d36 0x1dc1a98003000a 0x72e0e5852486a7) (w 0xebc3a847578a6a 0x1d6e113825e8ea3 0x6ba3abc3530ead 0x1d2c0c9815d02c6)) (q (w 0xacc00b86c6835f 0xc2423982408d8f 0x1d7e04684908ebb 0x25437084810011) (w 0x1244004448181e6 0x1d863ab80f30dc2 0x89c138838b093d 0x10fc2a0854d0a8e))))) (q (q (q (q (w 0x129412f449f8882 0x1d8e17b8271097e 0x1d8a3b2c0bb0309 0x7743b1c547044e) (w 0x15041d285ad0502 0x151417182cb059a 0x11042e28765032a 0x120407a80f3022a)) (q (w 0x1d840d6809f0106 0x86437b41958eae 0x171616680190433 0x6be0488593035d) (w 0x6543a587410325 0x17cc14e46f78eae 0xe940f882cb06da 0x17143138199075e))) (q (q (w 0x1d043a58095029a 0x2437087650176 0x6540d786f700ee 0x6563ab875f0eae) (w 0x2400b82e30599 0x6dc0cc8091011a 0x1d5c06681770e82 0x6be0ca838300ee)) (q (w 0x1dc0c285050ead 0x482282c1950706 0x153413f866f078e 0xaac2a484370662) (w 0x1ccc14e82bf03b2 0x61404a81330502 0x24400481f103ee 0xe0c03b827d0d56)))) (q (q (q (w 0xc4427a840e8243 0x15242a5854d07ce 0x1a5a27ac43f0a82 0xf2427d854709be) (w 0x13d41f38389081e 0x15242a1854b0a9a 0x10dc06880d90a7a 0xcbc19586270c22)) (q (w 0x484165861905a2 0x17140fb81f103f6 0x164c04880950012 0x1aac13e8187087e) (w 0x1dc0c2815d0eae 0x6bc28281950706 0x2415981848243 0x1dc2c98091035a))) (q (q (w 0x1cd20d7c0770e6a 0x1d5c0ca838300ee 0x6542c9838283ef 0x3e41c283de87cf) (w 0x13d60cc80a902ca 0x17f405580f10671 0xa9c14e84f5031e 0x3040668017059a)) (q (w 0x2540d68009030a 0x6bc0fb83e70122 0x1d5c1c180770242 0x1c040504121832a) (w 0x1042a841958dc2 0xe7c1d08338835f 0xf9e220866c83ef 0xe7227ac3f10869))))))))) (q (q (q (q (q (q (q (q (w 0xf94330425784ae 0x1524143847c8a0b 0x1716220853f0a82 0x95e21a8257086d) (w 0x106420d82170bfd 0x17f61ac83be8be7 0x16ee15b85bb04bd 0xf5a313c3670791)) (q (w 0x9941984661832e 0x19be11382f48cdb 0x142234bc4cd0685 0xde2284c4470716) (w 0x11e422846ab81c6 0x71405481c688a3 0xcd42c28510838b 0x7340458662838f))) (q (q (w 0x161616b853288f3 0x198e03980bb0031 0x5841ec805902ad 0x6f42d385448def) (w 0xeac2d685470622 0x20c1d285410a9a 0x55c050809307e2 0x5840e6819b0012)) (q (w 0x60c05d864b0b4f 0x6f432f464b8302 0x4942a682710716 0xfc42a385450b5a) (w 0x55c1d283ab0246 0xf940e6819b02fa 0x1cc036800901da 0x19b410985fe8e6b)))) (q (q (q (w 0x78c2d645ff8662 0x109c280856f068e 0x6f42ffc5ff0616 0x10fc1f883f30a9a) (w 0x2b41ab83e5039a 0x17142a243f38a86 0x151c1d585ad04e2 0xac420285d70632)) (q (w 0xe941b645d78836 0xc2c2eb466d8426 0x150c1f9866d0662 0x2ac39a817f017a) (w 0x106c20f864b039a 0x17fc2a143f38a7e 0x5fc0de80ad017a 0xff40b083ff0a9a))) (q (q (w 0x14fc0e6843f07e6 0x107c1ab841b07ca 0xbc184849e87e7 0x16b409183f103c6) (w 0x27c37b81570a8a 0x1c941d5854300da 0xda406a818302fe 0xfcc05380b70d62)) (q (w 0x66c20d841f06ae 0x138206ac53f039a 0x9c42a483c3066a 0x16b43a7812503c6) (w 0xeac2a381230a8a 0x5e400483a501da 0x63c055806d00e6 0x3b620983570322))))) (q (q (q (q (w 0x24c1d582990929 0x83c10d86630012 0xe9434d836d03ae 0x3b40c280a100aa) (w 0x150c20981910a7e 0x3540e6843f0336 0x75c31540ed875e 0x1a8c129833106db)) (q (w 0xa1c335847a84a7 0x1a4a1e1c3350882 0xfce1968669049a 0x15041f985a10661) (w 0x94c21083fb0786 0xe942d6854704e2 0x15241d585450762 0xebc2a183e5039a))) (q (q (w 0x56a129c53f082e 0x112c229813700ba 0xec11185c1093a 0x141c2e8825f007e) (w 0x197c212812b0a02 0x151c0f182710716 0xeac1d285ad0a8a 0x6f40e68441087e)) (q (w 0x150c12983f10a9a 0x3b420b83e5075e 0x2ac07f81870a7e 0x17606a8191031e) (w 0x171423e828107c5 0x3b62a0853f0882 0xa1c07fc5cf0a91 0x12ec18882f70a9a)))) (q (q (q (w 0x89c23d84a101da 0x9c404185b50a82 0x16b42a285470142 0x150c11b83ab074a) (w 0x2f40bd81770176 0xb542a580d500ba 0xb4429f82d705a6 0x1760e581cd0882)) (q (w 0xe942d687630a89 0x20c2a080d58756 0x2ec00485930126 0x60c0ee828100b2) (w 0xd4c16682cb0302 0x66c168805d00ee 0x1760e581cd0882 0x3b618b82350605))) (q (q (w 0x4de163820f0a15 0x1760cd805d0e75 0xa1c36586c907ad 0x5ee2e3859282b7) (w 0x89c19a874705ed 0x4542d642538882 0x6d407987008607 0xb0432e43178366)) (q (w 0xf0e15886ae86a7 0x19421f9c0570e65 0x111c31643ff888e 0x114e19286ca8897) (w 0x11ea24ac0790ec9 0x844345447b864e 0x127e1938688893b 0x191a270c4490b0d)))))) (q (q (q (q (q (w 0xc942e94507864e 0x171619286d08b0f 0x3522ddc3290b75 0xc9436640d5822a) (w 0xb9617286c08ba7 0x120a2ebc0070e19 0xc942ea4483864e 0x11f6194847c8bab)) (q (w 0x3522ffc3290ce9 0x41c1ce40d580c2 0xb417e8242873b 0xbf63208638805b) (w 0xd12315c0bb0d35 0x78c1a3462d866a 0x66c1d2873a868f 0x191e02a81568c73))) (q (q (w 0x192e0ab80050185 0x17ca328c1ff0599 0x15c1f1465d817a 0x6040b086468cbf) (w 0x141c2a446478142 0x7142a083f1044e 0x2ec05080830b6a 0xeac2a283af0a86)) (q (w 0x64424480aa838b 0x7160b381c50306 0x60c37b80bb0ea1 0x71429f81210302) (w 0x66c39d81cb00ba 0x60a0e2c1cd0b5a 0xa1c12944898cba 0x20c2da85490a82)))) (q (q (q (w 0x2ec0bb80a107be 0x151411b81cb015a 0x48429f81e30756 0x66c39d83af0a86) (w 0x48c336c1cd0b5a 0x63c0c880ab020a 0x72c31c81c50912 0x6920e2c19b0e76)) (q (w 0xadc25b845d037a 0x55c2a683dd0502 0x20c02a80dd0b3e 0x78c09980a10246) (w 0x19b429f80ab030a 0x1224090818f0322 0x18e40e5805d0882 0x150c11b81cd0b5a))) (q (q (w 0x19b60cd873b075e 0x6f421f84930349 0x55c27a854d0716 0x20c02a80dd020e) (w 0x4cc05580a10246 0x60c0c2818f0322 0x151431c85470396 0x7140cd873b0756)) (q (w 0x169a0abc66d07ca 0x1cec0e580bb00aa 0x1d142c341a58336 0x48429f81e30a0e) (w 0x150411381a50302 0x2ec05080830b6a 0x72c02e866d02ae 0x150c11b81cd0b5a))))) (q (q (q (q (w 0x1cec1d58545075e 0x9c412f41578336 0xf7a0d2c1e30882 0xaa414d85a10c26) (w 0x150418483070616 0xcac20d41c5887e 0xc2418381790dee 0x87c1138541038a)) (q (w 0x12942df809f034a 0x78c15d84b3095e 0x18c03b806d0a7e 0x8dc2a1854502ae) (w 0x1cec2d683af0756 0x7340cd84410a8e 0x55e31c81cb00ba 0x160c1a183710b65))) (q (q (w 0xa0415b84b309be 0x174220843f0612 0xebc2a181e306b2 0x15141138541043e) (w 0x16b40cd873b0756 0x1d543a641c5839a 0x2405d80730e4a 0x714249c093011e)) (q (w 0x152c0e582270a82 0xeac2a281cd0b5a 0x72a0e2c19b0e76 0x124e0cd873b0926) (w 0x15dc27985d10349 0x152414083dd07ca 0x124c2a085070b0e 0x8dc2a5805d0106)))) (q (q (q (w 0x1cec1d7854303c6 0x7140e685ad0336 0x12cc25281a48b4f 0x17422080630576) (w 0x1cec1d7854303c6 0x16ce0e685ad0336 0x7160e285a70142 0xb342a6832b0865)) (q (w 0xef40ee83890716 0x12fc26f827101aa 0x1bdc2a0822705ee 0x1d4404184930502) (w 0x6040c180bb0142 0x71429f812100ee 0xeac2a1854506b2 0x110421f85ad075e))) (q (q (w 0x66c39d81cb039a 0x18e42a381c58a96 0xdc42db415782ae 0x76415484e486e3) (w 0xd441ef449383ae 0x169e1b0841889cb 0x220f0c1e10505 0x16b2309c7250176)) (q (w 0x9c42d64639839a 0x70c21b466d839a 0xa8c15084228ceb 0x12b437685bf056e) (w 0xffc1c584d909b6 0x13d40f185450a9a 0x1a6c2d683ab0796 0x10fc00480bb00e6))))))) (q (q (q (q (q (q (w 0x1740e6819b0882 0x42433681250396 0xa862c78157021a 0x112c211c3ab0a89) (w 0x24c2a081bd0622 0x16ca344c4db0b7e 0x14fc0508031043e 0x127c2d6468b8242)) (q (w 0x15042a684f50a92 0x12b434580930d12 0x42402e81cd09b2 0x150c150810d0216) (w 0x2ac2c78103075e 0x55c06881cb031e 0x18ea0e6c1210a7e 0xeac34d854509ea))) (q (q (w 0x4242c7819b023e 0x72c0c780ab021a 0x19b40e683c101a2 0x73621f8157024a) (w 0xa840e6809f0d15 0x14fc2c783af0a86 0x2ac08581030242 0x55c06881cb031e)) (q (w 0x47c39c80a0839b 0x152c0e682a180da 0x7362c781570396 0x18c2a683f10911) (w 0x13642a482bb07fe 0x128c2e882870962 0x11040f1847b0b76 0x55c09281cb00ba)))) (q (q (q (w 0x89c33683b50b1e 0x1c1437b865c80bb 0x1dc0c081830176 0xed42c781cb0336) (w 0x14fc02e8422876b 0xcfc31c825d076a 0x150a02ec5410b1e 0x163c02e833f875e)) (q (w 0x242da860880bb 0xed40028612876b 0x42c12c8036876b 0x16cc10f8031060e) (w 0x14fc0508157023a 0x163c0e580930b26 0x72c2a5805d076a 0xbda01bc1cd0b1e))) (q (q (w 0x10240e2405d844e 0x89c1be4037806e 0xdc39b858e8217 0x47602781b2806f) (w 0x16520abc18d0b01 0x100435d418d829a 0xd641c041c5872e 0x73601a81128397)) (q (w 0x96609181770361 0x10121dac1450155 0x9c42ab43c18556 0x12261d783388883) (w 0x1aca294c5850a51 0xd6420645858562 0x165614885028b1f 0x16ce225860107fd))))) (q (q (q (q (w 0x6c219dc33b070d 0x4c0c04387829a 0x10d2009c14d0d2a 0x83415644018802) (w 0x114a106c2cb059e 0x193420142ad85ae 0x107a2e8c2570802 0x1012108c2130422)) (q (w 0x109a300c14d028a 0x130428082f30a0a 0x32213c5130af2 0x1b7420f400d83c6) (w 0x19c2bd45058832 0x2aa0c4c18905ae 0x140a0c7c18f0322 0x101636e84050556))) (q (q (w 0x12622bdc1bf0365 0x15fc1f045ef8bde 0x154c05985268c13 0xdc0e785228c73) (w 0x3f607e81cc8c77 0x1c5a03dc07b0141 0x46c22141cd806e 0x11cc10683048237)) (q (w 0x85c2b3464d8522 0x8e409b4217841e 0xf841a680510012 0xac422b85950ace) (w 0x193c10b81db0d86 0xa4418284730c9a 0xd3601b84f6842f 0x5d227bc0f1070d)))) (q (q (q (w 0xa1c2fd45958276 0xfbc23384f08bf7 0x1a720a1c1590286 0x15a42a343ef87ca) (w 0x8dc1c280f888cf 0x13c60548570870b 0x15a622382710c6d 0xd1222dc45b05e9)) (q (w 0x11440a045718166 0x114630b83788283 0xa62327c6d70885 0xbd214cc3e30c82) (w 0xcc217ac42906ea 0xf943474375818e 0x187601b861c8cbb 0x163a336c3f1086d))) (q (q (w 0x38c31246898892 0x1640a94625806e 0xe9c19e83548d17 0x1a761ab87128d1f) (w 0x10d20cfc0e3033d 0xf5a351c16502c6 0x51c1fc46af866a 0x133c30f837c828f)) (q (w 0x58c0bf43f9866a 0x18c0c146b382be 0x1b0608481c88d77 0x14560d98515036d) (w 0x107a305c1e30c15 0xfbc1ea436b86d6 0xac6158860087ab 0x13e21f7c3c30835)))))) (q (q (q (q (q (w 0x7742e9460187e2 0x4cc1a646c384d2 0x39609980e48d93 0x15ea1b0c361083d) (w 0xd1a2bdc0ab076a 0x1642ce43478166 0x7e22cec3dd07be 0x78415d4285850a)) (q (w 0x40c05541e18572 0x18b6059862c8d97 0x1c12366c16707bd 0x1b460c182cf002e) (w 0xf72157c2af0935 0xd4e1f8846d06a6 0x7f22bec3590af9 0x1b7a36bc0150586))) (q (q (w 0x1342325c5a50c96 0x30439244d18716 0x24c32646df8012 0xb6127802c8ddb) (w 0x119a181c3030705 0xdc0d04467822a 0x68e01b81a28343 0x1d6a0e8c03703a1)) (q (w 0x14408e46f7864e 0x17be0a285ee823b 0x18ba2fec4490bf9 0x2a40e2462f863e) (w 0x124e1538492838b 0x182222dc03708b5 0xdc0d3415182a2 0x182601b864e834f)))) (q (q (q (w 0x19ba0f0c32503c1 0xdc0cf4327864e 0xfde1fb862e833f 0x18da0adc32502b5) (w 0xca40064325888e 0xaa40ec8690801b 0x5ea194c75d0536 0x18be03b80950d8e)) (q (w 0x19c20d0c45d0341 0xd1231bc4bb09ce 0x15e419a8379022e 0x17f426c856f0bce) (w 0xcd40ad41178716 0x45e1ac81168adf 0x8fe19d83a9047d 0x15da327c08b0ab1))) (q (q (w 0x222bac5fd0aea 0x134c28545778296 0x76a119c2910466 0xe242ba424b8496) (w 0xc1a2bac3e50872 0x9f22fec2390126 0xeca093c14d024e 0x1a6a337c23d0472)) (q (w 0xc1a338c18500b2 0xbc24c8299085e 0x132c0d981b70672 0x6d40e0857a8997) (w 0x132e0a684ca8d23 0x15ee34880ef0af5 0x6ca265c0070995 0xf2c38846918aee))))) (q (q (q (q (w 0x150402e853c8d8f 0xa5c1f1405d8a8a 0xa9c328470d829e 0x1aba0ebc29d03ae) (w 0x71c2a24651850e 0x1c12357c5430a92 0x1c26341d783ae 0x1a463988691005e)) (q (w 0x8f6003823d098d 0x1ba202cc0590bd1 0x1cf429e416182c2 0x14d439485488bd3) (w 0x197a374c5450a86 0xa2c142465f80aa 0xc6435b8674850b 0x1cc050428b87e2))) (q (q (w 0x15d62ba84368ceb 0x164a0c6c18d0025 0x1405d869b012a 0x1437f471180f2) (w 0x7541c986348dff 0x1c4e04980a08727 0xcc238bc0f3036d 0xa541f147258b52)) (q (w 0xea419c4295829e 0x1cce0a5828c8e53 0x131a39ac6230cb1 0x872263c0070132) (w 0x8d4180401b8036 0x76412886688e73 0x1d1e02b85928e8b 0x1212038c0710525)))) (q (q (q (w 0x1d1c14e42938e72 0x1d3611c84c68e73 0x8c23a8c1e90b51 0x1bc36245858b0a) (w 0x1b16307829a80df 0x19b206dc0db0661 0x15e23aac3f10e36 0x18f4292475780c2)) (q (w 0xe2c223865a8eb7 0x15042a2853d0a9a 0x131232dc0610a8e 0x1d438044c580c2) (w 0xdc36484268e03 0x190c28b442780c2 0x14323afc3a50d93 0x22c213450d86d2))) (q (q (w 0x1d861858427837a 0x1d843b1c4470a8d 0x1d862a685410ebe 0x1c0a3b2c061092d) (w 0x1c0e03782cb00ee 0x150403080370bbd 0xce438185df8502 0x1c0c2ef824a8e07)) (q (w 0xc7c190830b0336 0x176c2a3419b8ec2 0x66c29e86030497 0x1d6c25c85248337) (w 0x15ac2f245db80c2 0x149424b80b30502 0x1842a1854b0a8e 0x143c32984cf0976)))))))) (q (q (q (q (q (q (q (w 0x125a2b5c061006e 0x15ac03b82cb0502 0x145c26784bb073e 0xe9c01b830b0756) (w 0x92a24bc0610336 0x15040cd8497073e 0x125e03c86988337 0xce41ef81790c29)) (q (w 0x11b42d483630e32 0x66c2b5c3f1082e 0xdfc35145df8ec2 0x1c6403b82df0326) (w 0x118c20b85a906ff 0x66c2ef846d07e2 0xb842d4419b8ec2 0x66e3b0819b0bbf))) (q (q (w 0xe0c29e84830a89 0x1116222854c8c2b 0xa041d2873b0905 0x14dc29d83a10a16) (w 0x101a29dc4450616 0xe9430a8499029a 0xe8428583390502 0x1a3429d84450616)) (q (w 0xaa433944078336 0x101e195868d080e 0x151c2a284670ad1 0x1841c1854d0a7a) (w 0x1264350817a8933 0x66c29a83af0a2e 0x138a24cc4070656 0x89c1c5835904e2)))) (q (q (q (w 0x152c2a385450a86 0x1114185854d0a7a 0xce424d828100c2 0x142a203c4070932) (w 0x115c16e82c7069e 0xb7634684070552 0x150a1a7c19b0a69 0x14f42a585470396)) (q (w 0x1841c1857909b2 0x9f42dc81268397 0x111423381cb00ee 0xe7c19583ab0a2e) (w 0x150416e83a7069e 0xb761d786c88397 0x27c16681dd01a9 0xb8c29a85150106))) (q (q (w 0xfd41d986190502 0x1864171823107b2 0x1a340cd82dd0a82 0x1b2206ac75f0396) (w 0x35606a819b8756 0x6cc0a480eb0155 0x140c2c841cb836a 0x1d8c2a643f587c6)) (q (w 0x157c059852e880f 0x117c1bf8416888b 0x184287437f88da 0x121c031816e88af) (w 0xa04221820d07c6 0x5be030830b0906 0xfd411d8091062d 0x117e10683dd0a06))))) (q (q (q (q (w 0x18f42a0816f0a89 0x35419c824b0642 0x149416e853d0ebe 0x18c02f807e82df) (w 0xb640e982cd0146 0x4a41c6804703ba 0xef412f84110256 0x137c25285730702)) (q (w 0x130c25f84bd08c2 0x9c4102828105e2 0x151c2d4845f06b2 0xc84185863d0a96) (w 0x149403082270496 0x15041c185430656 0xb7419c816f0a8a 0xd3c06a853d0ebe))) (q (q (w 0x18423f40478336 0x11c171856a80bf 0xdfc2d4407f81aa 0x11c03f83f105c6) (w 0xac1c3407f81aa 0x125c0bd40a38d7a 0xd3c06a85a90bbe 0x18415b407f80fe)) (q (w 0x4a603082f281ab 0xaea0b7c06105e1 0x18415e417b80c2 0xade03082b883a7) (w 0x97a15cc06105ed 0x1840fa425f80c2 0xaee03084b883eb 0x133a15ec0610885)))) (q (q (q (w 0x18428942f180c2 0xbde030851085e7 0x91a0d3c061034d 0x184205424780c2) (w 0xdfe0308478869f 0x71a205c0610a11 0x18435441c780c2 0x117e03084e08887)) (q (w 0x116a1a6c0610699 0x1842b4445b80c2 0xbd603082f488f3 0xc9223fc0610c49) (w 0x1841fc432580c2 0x46e030811a87f3 0x45a241c0610c11 0x1842be411780c2))) (q (q (w 0x126e03084d08933 0x1aba25cc0610c6d 0x18402e44cf80c2 0xec01f828280bb) (w 0x5ea01dc47b04da 0xe8c3af4061896a 0x14d40de819e8507 0x6a0cfc54d0a8a)) (q (w 0x6e03b80730406 0xcc2101c6d9096d 0x5940c943ef87de 0x13861d7851689a3) (w 0xd9435881fd06a9 0x138e03c86e283fb 0x3cc04c86fd0245 0x142e3ab85008a13)))))) (q (q (q (q (q (w 0x1ad2287c0e3034d 0x84137803f010e 0x12ec37b824700ba 0x171425984af094a) (w 0xdbc113825d03a6 0x742123c1e305da 0x19c16a85c10c86 0x18c05080830b0e)) (q (w 0x974187830d03a3 0x144612381e3044e 0x35413682d303a1 0x5bc23e84bd0962) (w 0x97411382470a22 0x11412f40d583c6 0x19403e8221013a 0x119425284b103a6))) (q (q (w 0x4a426184bf097a 0x97a022c2d505a6 0x4cc0ad406589ae 0x145c1d4864280fb) (w 0x18ba0e8c3ab013b 0x11424f42218026 0xa1c09484bd0962 0x171c05d809c848f)) (q (w 0x150c2f48246813b 0x1752123c53f0a7a 0xd52022c287008a 0x1ac419e801d0436) (w 0xebc1c1421b874e 0xb4416b854b0436 0x51410d819884db 0x1b7c0c2821901ae)))) (q (q (q (w 0x9b41f380670a4a 0x2fc02281dd0032 0x14d429e800b048e 0xc04f8083006e) (w 0x14fc2a48287000a 0x114c2a0400b8a82 0x52c02781b6808b 0x25c029875c809f)) (q (w 0x86614380d4812f 0xc442d9421b867e 0xa1c06a8422848f 0x12b40bd426d8a7a) (w 0xec4136435589e6 0xebc2a083830a86 0xf8a1f3c5490706 0xec404b43e3846e))) (q (q (w 0xf8c1f381b701ea 0x14c028808d000e 0xdc29a806d0706 0x3d610d8544812f) (w 0x12821f1c0d5067d 0x151c0d2838b0d02 0x10fc1ee83e5074a 0xc441f18281044e)) (q (w 0x12241c183af0a86 0x15042a280f50a92 0x3d61c183b10a7a 0x1d6c16b8355081d) (w 0xf741f283f10a96 0xad421f83af0e7a 0xe0c1d8853d00c6 0xa0424480f50a9a))))) (q (q (q (q (w 0x14f42a0854507c6 0x152207ac3830762 0xec429e80f50436 0x3d62a285410706) (w 0x17aa10dc3b10705 0x9842d0821d0716 0x87c183832b065a 0x12cc26f84a5034a)) (q (w 0x17a42a381d304e2 0xa041d783a50a86 0x4410d853d0eba 0xad421f8009002a) (w 0x27c1c1809700c6 0x1c8407a82ed0a8a 0x461c183ab056a 0x3d635e84cb0391))) (q (q (w 0x86e1d783ad0d91 0x152c35f85b107dd 0x14f416882d70746 0x150c19a821902b6) (w 0x131c2a081c90436 0x25c0048063056a 0x15240da81d10a8a 0x5140bc8133062a)) (q (w 0x4403985c7036e 0xd5605280370a6a 0x15040ad82d107dd 0x18c15a874d04c6) (w 0x15240da80970012 0x6dc0bc8133062a 0xdc29a80730b8e 0xf0c24242638022)))) (q (q (q (w 0xad416884630c46 0xf8e1d285168787 0x6941a485470232 0x5ec25984a50b06) (w 0x8642a082350786 0xad4131853d0bd2 0x6d404b800900c6 0x150c19a8355043e)) (q (w 0x1cc2e383150a92 0x14d400881d10a8a 0xf141984119806e 0x188c24982a70866) (w 0x8d418c82930d26 0x56c2a081c90472 0xcd408c854b05ae 0x2403182b50a86))) (q (q (w 0x6d40e88545012e 0x51409983150a92 0x4403985c7036e 0xd5405280370a6a) (w 0xc6439a82928233 0x86c08c41a58392 0x1bec09186c88233 0x6dc08c817d0af6)) (q (w 0xdc29a85c7036a 0x25c00880730012 0xa1c18881f48433 0x1d342a385410716) (w 0xc410f82190746 0x15ec1da854d021e 0x6d42a481b90232 0xad421f8315036e))))))) (q (q (q (q (q (w 0x25c03980090b8e 0x14d400881d10a8a 0x17bc07a4031806e 0x394214410f8672) (w 0x179c0cb850107ae 0xe2c1bc831109aa 0x39601b8535087e 0x152c16883e508c5)) (q (w 0x65c156845307a2 0x15342bd80630962 0x131c2a0828701ca 0x43c2a48543066a) (w 0xad401780ef075a 0xc406e83a30a8e 0x25c00481d10a8a 0x14d400880730b8e))) (q (q (w 0x5640a04119806e 0x50601b83d707a2 0xb4c16a81e703f1 0x13b425a845303a6) (w 0x21c0a0c2870282 0x18c1a782250252 0x15ec064801f02d2 0x150414380e50a9a)) (q (w 0xde41c784bd098e 0x152419a811909aa 0x2401780ef021e 0xad404b80730b8e) (w 0xc406e83ad0a86 0x7442a283a30a8e 0x21e01b85350022 0x114c09c82d50b01)))) (q (q (q (w 0x16c18684b5009a 0xf941e884ef09da 0xc2c17781410866 0xe3c043837d071a) (w 0x46426a83790712 0x3942a6857b0192 0x131c19a8541050e 0x151c2a1810f0a92)) (q (w 0x18c15a83a3075a 0x7c0e8854502d2 0xc4077802f01ba 0x1cc2e380970012) (w 0x13601b85350022 0xdc29a80f30d91 0x4403980090062 0x1502008c04d012e))) (q (q (w 0x4401b85350b86 0xc413685428063 0x145c1d7825d009b 0x2aa02dc25d0c86) (w 0x7040df81ab0172 0xb5c08b854d0aea 0x4421f85c708ce 0x14d41d485450a2e)) (q (w 0xe0c1d68543006e 0x14f41d185470762 0x16e00880a100b6 0x2a043c0110141) (w 0xc417682b504ba 0xebc1d8804c8017 0xf442c4854c809b 0x12f430b81970916))))) (q (q (w 0x87c12882b9097e 0x10dc188854c812f 0x77420a81ab0baa 0x19541348183030a) (w 0x9d419882d1012e 0x171c0418031050e 0xea42a280110142 0x1341c180370a6a)) (w 0xe8c2a3805b0a96 0x12f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(5,73145731185384448099737663),(6,56831271426894235342291427456484769871),(8,10134151231),(9,1094477526137757831),(13,4706088545754927845858890942316695),(17,1040449725516931207),(22,128657693171867),(24,6040510527),(27,516155),(29,826976288808747869547623211080),(34,12618554794363924963350),(35,74962366929142210520268982),(36,118207567044679),(38,96214985662527),(39,842273747041968275),(44,116010826260627),(45,990858446193221695),(46,12766200861180406939674),(47,4722780864068645797914),(48,1932092624492609558),(50,12323415951908559994950),(55,133605160050835),(56,69521315270132644193656966),(61,963870386151374982),(62,54103673620294405932638230),(63,1094496220117393614),(67,10335477823),(75,66498557954152272470138943),(78,1058448729051553947),(81,1094478076094898315),(87,31131758528153741401669642),(88,13208413748962376736809),(95,127004801458239),(98,6715407572583371309190),(99,14228791503),(101,8486331036855090684078),(106,32342566113845914941120575),(109,8080646797816732704966),(111,32340684347767820887670790),(115,13355924648406880313355),(116,17531121683048928624328710),(118,986403780873633931),(122,4929195050789858443869563278016651),(126,4787228084062333391904306187575434),(127,1139547610090455154),(133,13355924648408021327914),(141,4722645732437975711782),(142,103366643605651),(144,14429921343),(147,73450729886136376067539078),(148,1558296054712647706),(150,16107577518),(151,8486326530506415587462),(152,131953543487656),(155,8597218685024632193230),(161,36272091640008663909163026),(163,1139544311555612853),(168,9003105611335123452051),(171,36573105438660073663922220),(173,34760233285634986286137366),(176,139102986346675),(183,1558296054712647754),(189,1540279456911376406),(196,38690090808156165465628710),(198,76171477315281164759916679),(199,136901614297260),(202,118209513734282),(203,3449203),(205,1925326),(206,7505387856700126030729720984199195),(207,11585690314051038887983),(208,1950091627960090650),(209,1414163272302936090),(210,2698716878978810755363339769848559630921384075),(211,576493191252230170),(215,119860592590895),(226,9335169527061702738093),(227,38689869460746876463071270),(229,8965964399368870363290),(230,11437499272096421175334),(232,235),(233,1540278906820018198),(235,599232500292500697545736077446),(240,6936839127603273488371326264623110),(251,1974499),(252,3099395317538511470598),(254,5050891987919620723782104919621766),(257,12654745688531666255894),(262,995413729243398294),(264,136903225057464),(267,1094502817254269082),(269,231),(272,532370740964006571797088714887),(276,136903627784342),(279,15436898479),(280,9187577558973267247304),(281,73450914547251691101208776),(283,1859759),(285,136355885326525),(286,73148683042805687247913099),(287,73148720008353628869181578),(291,37783101309053013345140784),(293,16644964481),(297,19109822912278910582534009236425588762),(298,9335151511563212128465),(299,9335151511563211866284),(300,56826413437437686773571754),(303,1504246261309063238),(304,14832853192),(306,16174973137),(307,968389382498336903),(317,2974043),(318,1094477526070509718),(321,241),(322,34759827421229969580310534),(324,16711885004),(325,9335174031209609511092),(326,76473192009122789901680778),(330,1094498968694874259),(332,8966135553199758000274),(336,100617193644179),(342,12618117945200271351830),(343,9298276039463033053394),(344,9298262516566905512115),(345,118211594215559),(347,1540279456911474710),(348,1558295504352788506),(349,4722645736836559159318),(350,28992077886),(366,1892558),(367,9335174031210683580598),(370,9187568539678377894089),(376,27918336062),(377,28723642430),(378,63145347830456800377835441619514777626),(379,28455206974),(382,9298276039463032750258),(385,12214452287),(394,1094477526070542490),(395,6936818041062713122950),(398,9335174031209609765079),(402,4612194984014522073136),(403,12765628834750780792858),(404,599233709255209296722970951818),(413,1090000867967975594),(415,1433702),(416,1121530462131003561),(419,108202698242195238399959087),(422,576493741612089370),(423,32342381650910976496189482),(425,76473745663672971553079447),(431,1612398074985767010),(432,1121528813870317752),(437,1121515067961442473),(438,131955691233486),(440,886401642303830731208834768966),(441,101717040849064),(442,120960776306895),(447,4722780864068108902447),(448,13577380161131920351280),(449,12215238719),(450,124806113878154),(451,1094478076094898346),(457,139104597401805),(462,1080994218401956011),(474,842273747646120104),(480,1135041812513841332),(486,136903694131305),(490,111834825621627465345155122),(497,1974318),(503,9187568538578396356792),(505,133055739748507),(506,73450582442805770187137162),(507,9335147007963584700620),(508,38689869460746876731506730),(511,13577366650333239574576),(512,9335169527061367193780),(514,9298262528113656627335),(515,16913399937),(517,4612194984016132833342),(526,134705007009964),(531,8965694149300797005883),(536,102814740267142),(542,963886330949066886),(544,1089984367172657233),(545,4722888963654916128830),(546,8855473083357954695207),(549,14020088508102268911676),(550,12282159242),(551,120409074057386),(552,1914089222441812010),(553,12618090910408166268950),(554,73450324125320197769977990),(555,28186771518),(556,139104597270716),(557,27808651491857247890653210),(558,3547451),(559,4464634545523806371902),(560,3547417),(561,136905573990569),(563,16106528815),(564,13577587331113430081616),(565,118761216123083),(566,1139547611231617208),(567,103366643761291),(568,118211594494102),(569,120410617782426),(570,1094498968359362743),(571,3547439),(572,4612194984014454964272),(573,100949254004974105169363023),(575,4722848401019082522671),(576,986406528444915883),(577,576493741612023834),(579,3547447),(580,15705333935),(581,13356005721448725102666),(583,134702725243050),(584,14429667475),(585,131955691249870),(586,968374537145409671),(587,972895730502393991),(588,38690090848697359949873208),(589,38690238436166247341850686),(590,1089990971021205705),(594,3481935),(595,3514703),(597,1040450275608019079),(598,3383639),(600,3449175),(602,3514711),(604,8458081755156015649691427482067026),(605,3416411),(608,3514715),(610,23287824446),(611,8929210537655118815371),(614,2941263),(615,73148646198809848877400102),(616,134702591033512),(617,14564384972),(622,128658296430691),(623,3481969),(624,1892398),(625,972895730905047175),(626,1099011915244781735),(627,3416435),(628,35063092006408789468790858),(632,16644513965),(634,1139547611231781052),(635,8966176069101918019757),(636,9003105606939157643476),(639,1035943925054292115),(641,118761685926023),(642,9298280542513306992820),(643,284757342233196325944452268058),(644,66195588530440015264800907),(645,25569525822),(646,1121528812863414441),(647,4722848400468722704410),(650,1135009922515615898),(660,1117010367546597430),(691,1094495120471548102),(693,76473745663677369801179351),(694,8633918497494601515146),(695,284758551601751309691830812694),(696,13208337187768711438383),(697,3449209),(699,842273747645841542),(701,9334894775043940892811),(703,1053958323832209555),(704,3099395317540793450536),(705,3481959),(706,623997044361407791259945992392),(709,91277699689437103546294314),(710,9187577558973267239112),(711,113643749955257346237980728),(713,14429905050),(714,93694038682141518159069203),(715,118211527385238),(716,136903963369680),(717,8929066404872709161106),(718,9003105606937009922230),(719,139104596893867),(720,14832074842),(721,1139547611231568050),(722,8486331036855090659496),(723,1121530463808970936),(724,16980353224),(725,1695790),(726,639022),(727,15906570445),(728,14228791374),(730,14698111110),(731,13208413754460270772294),(733,26599578134329822517215302),(734,9335174031210750632136),(735,3416445),(737,14698373270),(739,12550627462),(740,12550586507),(741,13577366650333306880080),(742,18136064257745605194104854),(743,1139547611231699122),(744,626472622208523650349258932396),(745,12618090910408166268998),(747,8929066404873044705419),(748,1139547611231748312),(749,9150404786065024368662),(750,2941271),(752,8929260079443331440723),(753,133055537406035),(754,13208413754460270542886),(756,126458200178759),(758,102261762416683),(760,41376927422658410936198717563786805270),(761,9187577558973266985127),(762,14429642890),(763,102816753819802),(764,1139547611231781084),(765,111829918476942290041921591),(766,120960977592459),(767,284758853980834210783664201807),(768,76473745663672971553325268),(769,1974351),(770,120960977617083),(771,93695551328666912121282582),(773,108202661326189092844003375),(774,113643749955255696299327544),(775,14698569875),(776,1117027414004408500),(777,828762948495360138),(779,3481963),(780,9187514494833246453960),(781,139104060407989),(782,11585073225236054728730),(783,3416427),(784,139104060145781),(785,1103514963975757970),(787,9187564045973885362352),(788,13873054995715153657912),(789,73146875099735434166681735),(790,108203104088588605979025455),(792,1925198),(793,1228827),(794,139104597409992),(796,8486430115490425069607),(797,102266795712559),(799,127244165425920274514772024),(800,133605831123122),(801,1687599),(802,120410953146502),(803,9039994569494434865302),(804,118211393167510),(805,599232499111769452597506064552),(806,1094495120403939478),(807,1035947767908229147),(808,111829881547431942942285874),(809,3449191),(810,936862535503896711),(811,1425487),(812,9335151511563212128460),(813,9298240005717674803259),(814,1666466566462398514),(815,133605830647955),(816,1896078671618916402),(817,891813343278465159),(818,120960976576539),(819,1121529912576630989),(820,8929215044004330766538),(821,1508769654561849426),(822,1139547611231649980),(823,8855473103705027756171),(824,8929174493463661822102),(826,12282183815),(827,120960977551547),(828,85222285721734),(829,76473745650166570851860680),(830,103366642786331),(831,3039579),(833,114852675792886373922201692),(834,8929206035155875692742),(835,8929264583050610270409),(836,13872496542763753201720),(837,950361788171845811),(839,1089998668676251814),(840,599229175598801197092744413318),(841,599233709292125307270466224332),(842,1094477526137757862),(843,1508763056686776390),(845,8929061901822569136274),(846,136905573081177),(847,136905572950073),(850,1139539913106481325),(851,8929070911221921120426),(853,13355929156955920621615),(854,1121529912375042229),(857,103916131229862),(859,139104597278893),(860,130306826453197),(861,101167352037399),(862,1094478076094898330),(863,9335174029561080512725),(864,138551150149809),(865,846813858651681905616595124311),(866,1089991520709935315),(867,569508639874179046496250413171),(868,1687726),(869,98967926169768),(870,1094498966950027442),(871,111225898316026437949849648),(872,69521167673662056447795350),(873,114363102445643),(874,1139547609419415733),(875,119310837670039),(877,136903761993935),(878,1135041812513890484),(879,1040432681274458250),(880,14429667463),(882,102816485294234),(883,981904030141407378),(884,109416715953224384858914863),(885,120960977551507),(886,1094495120403906699),(887,1139531664621707437),(888,1121529913046163637),(889,70729097265498520043225243),(890,103366643761299),(891,12322906976431257542726),(892,138551150141612),(893,138551150141617),(895,8929206034605582499975),(896,118209513709706),(898,8486470663288824971398),(899,911176765691117530295086735399),(900,1094498968963571890),(901,73450582456316567458594962),(902,1094498968963309715),(903,1612398074918617126),(904,8929210538203599462535),(905,14698070155),(906,1878064824006098994),(907,842270998598467723),(909,1121530462130905270),(910,1139547611231699154),(911,15705333967),(912,117659959222411),(913,12282183818),(914,139102718132424),(915,1139531665762648237),(916,15436898511),(917,1049465171377447046),(918,1035947225669755014),(919,9335174031210079281335),(920,120409141239978),(921,626468388938756412872705859722),(923,1433712),(924,8929206034605918544055),(927,15772074047),(928,102816753819818),(929,124258908258418),(930,8929291605748087439565),(931,118211661455507),(932,995415378779332754),(933,101716571013289),(934,8929210537655454359691),(935,134156727500975),(936,1139532216189706439),(937,604187283206913101444439933078),(938,9335174031209676865718),(939,27717009470),(940,75264598406562216347639958),(941,16644489273),(942,8634062630277010899082),(943,1974478),(946,1558296054712647739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2537832,get4 s2537832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2537832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc441ff84b909b5 0x1afc118854d07ca 0xcc413580c704ee 0x119c19a80970512) (w 0xea41d185450a8e 0x145c0188287087e 0x16c2a5804d0a86 0x16e02685170c86)) (q (w 0x16c04bc3ad0c85 0x1a0a026c04d0a2e 0xfc42df854d0622 0x11ec1ee84a107ca) (w 0x151c06a82710502 0xe942a183390a8a 0x10fc36483af0756 0x97402685490062))) (q (q (w 0xec104841080b7 0x118425284f30102 0x5ec25b84b3095a 0xc421f81e301aa) (w 0x1d6c033833f05ae 0x2062a585250706 0x2442e380bb01f1 0x3340cc85f70e82)) (q (w 0x53413e818109e2 0x4404080370a6a 0x2742fb408186de 0x9f40c080cd0332) (w 0x4401b8535029a 0x16c04085450e7e 0xc0c02dc04d0a92 0xa6405f87288103)))) (q (q (q (w 0x234040814d04fa 0x14d401882ed056a 0x152402d853d006e 0x440508011009a) (w 0xe0c04e827c809b 0x4401b85350756 0x2fc19c405b810e 0xad40a6827d0532)) (q (w 0x23401882ed0022 0x16c01b8535010e 0x11ec137803a8023 0xc9c06a84bf094a) (w 0x20c026830b0062 0xee02d8545010e 0xcfa02dc0110605 0x441c1805b0076))) (q (q (w 0x134185800a8023 0xdc29a80870b8e 0xea4016400b8022 0xe8c2c2402d84d2) (w 0x174c2d482d70a96 0xeb401681dd03da 0x2c29e832b065a 0xa1c09484bd0962)) (q (w 0x20c2e380110a92 0xc4026830b010e 0x60a005c0370a6a 0xec41c180118442) (w 0x14f403a808d0242 0x14fc01b85350b8e 0xcbc16640318016 0xdc29a85c700ea))))) (q (q (q (q (w 0x12f201dc00b0a7e 0xeac02e85430c7e 0xb441408547075e 0x1d6c16682cf074a) (w 0x20c21f85990a96 0x1d4018825d012a 0x14d4005853f0b8e 0xee1c1803b006e)) (q (w 0x1fc19583f30591 0x1d40468010809b 0x254026803a8023 0x44018825d00ea) (w 0x2c29f81210b8e 0x198201dc0370a6a 0x17412984bd02d6 0x14d404a85410106))) (q (q (w 0x151419a825d006e 0x16dc26686f6809b 0x18642a5873704e2 0x152419a804d0502) (w 0x7c40ee852504ba 0xeac2a281fb0a86 0x171c00883830076 0x1504005853f0242)) (q (w 0xc401b8535012a 0x152c3ad8628809b 0xfd430c83dd05a2 0x12ec2b9805d0502) (w 0x9c437b84a10946 0x20c21f83a50a8e 0x97404a85410122 0x15140f881dd0062)))) (q (q (q (w 0x441c183ab0672 0x171c01d81fb0242 0x2c29f80370a6a 0x14fc2c98011809a) (w 0x107c11d40318016 0x8d418283dd09a6 0x115410b8291046e 0x1cc400180a10bae)) (q (w 0x6dc09081950902 0x4401883830902 0xdc29a800b0a7e 0x2c2fa853e8077) (w 0x16e00880a0809b 0x4402d87170099 0xdc29a80310706 0x1bec05280c4809b))) (q (q (w 0x1c1c0b840818df2 0x13f427d848709be 0x152c3ad8359081a 0xf741f2808107e2) (w 0xc0c1d782370a86 0xe9418b85d70a8e 0x18c03a870101e6 0x14fc008843f00b6)) (q (w 0x149401b85350016 0x13409980310706 0x11c12a833080b7 0xf641d5846d0762) (w 0xe9418b85d70102 0x1d438082c101e6 0xec026805b0142 0x48400880310706)))))) (q (q (q (q (q (w 0xdc29a800b0a7e 0xd4c18e846c8017 0xc6143805e8023 0x101a01dc3a3080d) (w 0x3a201dc03b0ebe 0x12c0ac81e5015e 0xd140ce80250202 0xddc1e883d70686)) (q (w 0x139c32982b90216 0x128425184bb0c3e 0x1a12012c227066a 0xcc418c83a90ad6) (w 0x1d4401d824b018e 0xec1d180c70662 0xec1d686be808f 0x11c1d1804d8496))) (q (q (w 0xe8c125404785c6 0x4b2023c04700b7 0x2aa043c3b10746 0x106c0b18463020a) (w 0xfec18f839d0876 0x97401d82750b62 0x168204ec05b0746 0xec210853f050e)) (q (w 0xedc1af8268815f 0x13ac2c1861706f2 0x2fe0b180aa8173 0xd042cf82570836) (w 0x87c05c83d107ca 0x16842d48335069e 0x10842a285470a86 0xcc418580dd0076)))) (q (q (q (w 0x1522062c331015e 0xce406280c98c02 0x2741d18331063e 0xeb401d804700b6) (w 0x1cac134409d8752 0x3f41d680030052 0xfbc20f842b0226 0x11b419883210836)) (q (w 0x44c0138034818b 0x7040da841b0856 0x274023812d018a 0x16c1d183310642) (w 0x3161d483b10076 0x3562fd867f0ec9 0x314055836b0b51 0x1b54198803b00b6))) (q (q (w 0x181a062c03b00b6 0xec425b8517090e 0x15242a180af03a6 0x176403381dd03d6) (w 0x10fc06b80d9043a 0x14fc062818700b6 0xcc401d85a9008e 0x58c1d4825681af)) (q (w 0x149406b80ab07fa 0xe8c01d80c500b6 0x316062805b031e 0x14d4374827b0ec9) (w 0x35c01681b481af 0x13e41c48549015e 0xce41d88517086a 0xc2c20b8363041e))))) (q (q (q (q (w 0xea41988541063e 0x6d42f640d78076 0xf4401480270172 0x150c0898335006a) (w 0xeb405780870b5a 0xf941f8842b0a92 0x274023825d01ae 0x3142d485470642)) (q (w 0xe8c19883a90a8a 0x116a014c05b0076 0x16b404580e30da6 0x70420b8535041e) (w 0x151401481b9085e 0xc2c02d825d0752 0x31401d85a90a82 0x1342d840298662))) (q (q (w 0xa61d1825d0052 0x118c20d86b7017d 0xec1fd831b086e 0x13418c8374809b) (w 0xa602d80290076 0xe8c026c2e90495 0xa24125405b8052 0x21e014822d0746)) (q (w 0x1c7c0e1816107bd 0x19b41c983990cee 0x19a40ed85bd07e2 0x11c125831905ce) (w 0x21c01d805b0052 0x80c15b40878746 0x64429280b300ce 0x10fc0c381630156)))) (q (q (q (w 0x177415b409d8496 0x2be0598067068a 0x60c0bf806300f9 0x10641ab80af0a4a) (w 0x10cc1cc809d0be6 0xec190824b086e 0x1b0a03ec2870a86 0xf941e884ed096a)) (q (w 0x1524143833500fa 0x16b42a283390c02 0xb4412e83a90a86 0xb9c0ed803b018e) (w 0x1504023853f00b6 0xe8c1258029010e 0x2b435d407d875a 0x12d4292834508a6))) (q (q (w 0x13ac27680af0b06 0xcd427483d1076e 0x15042a18545050e 0xf9420a853f0a8e) (w 0x1524128824f0866 0xce4173860103b6 0xe8c1d485170496 0xb44023803b0762)) (q (w 0x87c043805b0052 0xedc1bb402980fa 0xeb401440478686 0x16e26083268053) (w 0x149203ec0290a79 0xc64349408780ce 0x2be0148642813b 0xb9c17184890c01))))))) (q (q (q (q (q (q (w 0xdbc01d82830496 0x17a42dd40b985da 0xb8c29f82d10052 0x31611382830496) (w 0x404007804b01d1 0x840ad837d033a 0xcd40f185ff0692 0x12cc30b85830abe)) (q (w 0x12bc25d82b909ce 0x3e1138287056e 0x3c1dd85ff0a85 0x45416883af018a) (w 0x14fc05c8549050e 0x3e141824b05c6 0x18c19f86330a0d 0xb4405c8549001e))) (q (q (w 0xa0c12582e30a7e 0x97a007c657044e 0x2b4252801903ba 0x187400e85cd091a) (w 0x21c29280a5027a 0x14d40e1800904e2 0x27c302808f0c8e 0x87c2a485470a7e)) (q (w 0x105430d8669046a 0x11cc04181b90866 0xc8417187450872 0x13412582e703b6) (w 0x3c2a0803b0506 0x92c17382e30d8a 0x86141800f0a82 0x173c20c834b0671)))) (q (q (q (w 0x254145816102c6 0x17e4128830707e2 0xb9c0ed83210cda 0xec141804d0496) (w 0xdbc00785410042 0x86014819a801f 0x3e03e800f0a8a 0x1494043813d02e9)) (q (w 0x121c05785170cc6 0x2b42f480650952 0xb2400c83a70a7e 0xbfc00485350482) (w 0x23c04a8093013e 0x82c10a821f087e 0x9fc10985d90a92 0xc641988029049a))) (q (q (w 0x12e01d824b001e 0x9040c9802f0e95 0xb341d583fd00ee 0x3c0148211082e) (w 0x82c109824d0076 0x84c2ec836d0d8a 0xcc4014824d04fe 0x12c182824b001e)) (q (w 0xa4364803b0632 0x12e01486c8805f 0x92c3aa86ad0515 0x136007803b0632) (w 0xf440dc81a109dd 0xf9419a813d0872 0x8c42a285250b5e 0xeac2a1871103b6))))) (q (q (q (q (w 0x19a4255804b0b2e 0x14d4004804d0a92 0xa040418093013e 0xc0418386eb0cee) (w 0xc64198836d005e 0x92c00780290076 0x1bdc0cd8544805f 0x1414e404d8052)) (q (w 0x12c1d7861903fe 0x1d541b6849d0d0a 0x3c014803b0662 0x11a025c24b005e) (w 0x842a28227066a 0x1284251861f0ca6 0x150c0ee8271009a 0x1fc34385490d0a))) (q (q (w 0xa401d85a9063e 0xbc2a08547001e 0x16bc2fc8738808f 0xdb42cb82cb03b6) (w 0x11c198804b00ee 0x92c00780290076 0xcd43354047805e 0x92025c28708f6)) (q (w 0x151423d804b079a 0x92c00785430042 0x1524143854704e2 0xbc2a080470a7e) (w 0x9601482dc8043 0x82025c67f0bf5 0xccc34b4021804a 0x150c2f48601009a)))) (q (q (q (w 0xbc2a080290d7e 0x17641ab854704e2 0x9601d824b001e 0x16a433d85af0c69) (w 0xfc401283a706c6 0x3c01d80210bb2 0x3e30180470496 0x145a010c137082d)) (q (w 0x3c03e4025835e 0xa6048857a801f 0x1a6a017c2870251 0x115a01dc00500e6) (w 0x109a023c3d3032e 0x12d40e9404d8622 0x1f6285842480cb 0xbc2047c1c10e4d))) (q (q (w 0x2e614380af8e2a 0x31620b84d1083d 0x1f206bc61705ed 0x31a03ec38b088e) (w 0x396198843707f6 0x3a605483fd04ad 0xd8207ec4a705e5 0x6ca080c5a70dba)) (q (w 0x7dc366810b8de6 0x43e0a480a9073e 0x150a08bc5e300b9 0x183429641198b6e) (w 0x11ea090c5330892 0x18417940fd81fa 0x35c1be412983c6 0x4e609e81a681af)))))) (q (q (q (q (q (w 0x11a0a0c0f708dd 0x19442a74047866a 0x15442ab85550aa6 0xa6c153841a8293) (w 0x1b6c35f41598782 0x11429f415b818e 0x23c33d40458a92 0xd941b180ab0b52)) (q (w 0xc8404741638d1e 0x14742b7851a811f 0x5ae29085190a3e 0x14fc09485e1056d) (w 0x115c25881970292 0x3b41d181298016 0xb9c168800f03b6 0x56404880630266))) (q (q (w 0xe7c03b83670296 0x5140808505089a 0xcc2076c14d02f2 0x3b420d82b1078e) (w 0x5e40a2814d0a0a 0x1814007812881db 0xe8c36b868f073e 0x1dc03181b5083a)) (q (w 0xe8c0a4410185a2 0x2c22b81970082 0x3dc1d0869102d6 0xb4431181010352) (w 0xda4286800f0832 0x2440768029014a 0x53409983a500ee 0x5f40bc80630296)))) (q (q (q (w 0xbca076c44d0006 0x18407bc00f0016 0x65c1ea804480c3 0xa1c07b8457096a) (w 0x1524005853f0a82 0x18c0a68133001e 0x1812022c07702f2 0x14140ac836304c2)) (q (w 0x52c33781fd0052 0xc0be8179028a 0x24411e833d01da 0x53403b874d098e) (w 0x692080c44d008a 0x8d408085090212 0x8f434884c70e9a 0x53403b8091008a))) (q (q (w 0x113400181450296 0xaac14e404581da 0x3be077811281db 0x40606685f70155) (w 0x107a094c06702f5 0xb0c39641458512 0x52e02281828293 0x1b2c1e4841309e1)) (q (w 0x16941ef8387020e 0xbf20acc14d014a 0x70408483c90826 0x2942d281590222) (w 0xf220acc14d07be 0x64406c82fd085a 0x722068c3df01a2 0x32c06783c9085a))))) (q (q (q (q (w 0x42c05580d10d2a 0xe84087839f02b2 0x190413283df074a 0x9f2065c14d03ee) (w 0x47200bc017002a 0x402067c04f020a 0x22068c315020a 0xe1423a40d9823a)) (q (w 0x1c0278053019e 0x61406886bc809f 0x49a067c14d0302 0x33c32f823706a2) (w 0x534002804f030a 0xd443188338809f 0xa62068c14d030a 0x10541668101812a))) (q (q (w 0x33c02781c1031a 0xf7c0b280ab002e 0x5340c28181019a 0x4060a68100802f) (w 0x40427184150331 0x2ac00b84f70766 0x334067804f0182 0x6041ef8165030a)) (q (w 0x13c0658431029a 0x10c200bc0d1019e 0x61406780170176 0x2200bc04f029a) (w 0x70428a809100e6 0x306027814d0152 0x1acc3a784e50185 0x14f2061c0a702ce)))) (q (q (q (w 0x3d400440cb875a 0x1dc06180cb0862 0x304027814d00e6 0x1cc06c40c1802e) (w 0x5e00b80c10146 0x46a060c679025d 0x1cc0c280ad08ce 0x14f41d183ad0182)) (q (w 0x6cc0d880dd0056 0xae0058517001e 0x14fc2a486510a81 0x65c060c5450a86) (w 0x28404a80c388ae 0x2c1d683a9001e 0x32e00b80450266 0x15142a180470a91))) (q (q (w 0x39404e4047801e 0x19d204ec3190512 0x52c0bf40cd812a 0xfda06cc19101a3) (w 0x1403840f583b2 0x4060e7858a80e3 0x133a082c0070e65 0x111c24d410b8016)) (q (w 0x11e0058046821f 0x52208ec00f0bb5 0x112424c4127802a 0x42e007810a8293) (w 0x17e208ec00b0239 0xb1a088c66d0222 0x62c0ab414b8ea2 0x181a0abc2d905b6)))))))) (q (q (q (q (q (q (q (w 0x284292875b00c6 0x220acc00b0b26 0x5dc00c4167892e 0x486294812082d7) (w 0x151c2a1858f0a95 0x5c6007875709e6 0x151c2a186cf0a95 0x424377417d801e)) (q (w 0x6061b185a902ff 0x2c14386210885 0x62e084810d001e 0x20c32781b50a71) (w 0x62c19a800f0062 0xc2c08181090016 0x15140c0817f0632 0x13641c085508317))) (q (q (w 0x3c09687570762 0xd9c2ad8357024a 0x5fc18c818b0b52 0x3c17b41258016) (w 0x1294220847a8317 0x15742b2825d0316 0x4b20c6c17f0632 0x158c0c685570762)) (q (w 0x42408684f50ac2 0x16a41b381250016 0x14fa092c17f0302 0x16a410781250d0a) (w 0x42408684f5063e 0x352092c17f0632 0x154429b8527050e 0x148c007837e81ab)))) (q (q (q (w 0x160c0c5412d8a56 0x12c0b74181868e 0x6042ac85e10a72 0x12e31d80d5025a) (w 0x15842ab81810a61 0x14fc28b863b0096 0xea434281410c96 0xd8c10783ab047e)) (q (w 0x87c1f284130b52 0xd5c092833b086a 0xc2c08180a50152 0x43427a8321063e) (w 0x12e0bf83190212 0x152206ac00f05e1 0x496084810d09ea 0xdc185808b0061))) (q (q (w 0xc64092800f0a82 0xc642a0403782fe 0x6d429a412d82fe 0x3c005805f0106) (w 0xc2c081812d050e 0x49401b810902fe 0xa8427f40378a7e 0x31400d820d03ae)) (q (w 0x82c0f781e903e2 0x12c01b86850b52 0x42408680a509ea 0x5fc18c8321063e) (w 0x78c19a85b68037 0x12e1c585ca806f 0x118a02fc3630b51 0x131408b40c587e2))))) (q (q (q (q (w 0x38c2414103801e 0x154405c85568213 0x185c1bb40b98a9e 0x15042a2822705ee) (w 0xa240724117801e 0x2205cc00b0172 0x844105821502d6 0x974144833104fe)) (q (w 0x3b411480290172 0xf94047800f014a 0x4cc37a83970d6e 0x10e408381b1008a) (w 0xa240b340b98382 0x2e404c809d0cf6 0x1a9435b808f07f6 0x41c0da86f5072e))) (q (q (w 0xdb204cc1c10872 0x4cc1f28047075a 0xe5c35281070362 0xcc420181c10872) (w 0x2a435b80990c22 0x4cc00780c28133 0xeb408381c10362 0x27600580990632)) (q (w 0x8340a582c30059 0xc7c14e808f013a 0x41c0e086f5036a 0xc7c06380990632) (w 0x4cc023402d8132 0xec41f2825d0056 0xeb40e0802d086a 0x50411f402b8752)))) (q (q (q (w 0x704047839501e2 0x3ba016c0990632 0x23c01382890036 0x105406840278382) (w 0xd4089801b023e 0xecc07581b5004e 0x23c0548401086a 0x9e015802d0382)) (q (w 0x1bd41d982590c25 0x9c08681070052 0xac01681c1014a 0xd62698686804f) (w 0xa1c018867d015d 0x3c18581c10016 0x27629f809907ca 0x5dc0f9816309e1))) (q (q (w 0x1bd401486df0012 0x2a404e859f0362 0xb401381c1014a 0x942a480990b52) (w 0xac01383af0632 0xd42d440258132 0xc640478027004a 0x99431340258132)) (q (w 0xa2400d831f0b52 0x26401281c5072e 0x4a00dc1c1011e 0x41c00484f509e2) (w 0x6c1c380a3009e 0x1a42ca40138382 0x11b406280be8037 0x167420d40258cda)))))) (q (q (q (q (q (w 0x19b439781c2804f 0x402015c1470222 0x444012402d81c6 0xd613c8466804b) (w 0x612027c3590c59 0x1a612e869b0196 0x61409986330a1d 0x119c1ff408f80e6)) (q (w 0x2b404740998a8e 0x38c1d184670236 0x151429a800f0016 0xea4004825d0b5a) (w 0x23c0668008811f 0x195403482ea813b 0x7540ec82750b5e 0x15341d186590866))) (q (q (w 0xae41858311043e 0x1cc33a80830062 0x1504143800f0016 0x97400b85490a7e) (w 0x1504143844307ca 0xeb42a18335013a 0x5c2a480f70982 0x24007825d0016)) (q (w 0xea42a2853f011e 0x1a600180050063 0x18aa047c0730309 0xb8c271409d800a) (w 0x1e413340a380d2 0x15c02980ce814b 0x15e0a684750532 0x140a053c0a70261)))) (q (q (q (w 0xb5c09440b9855e 0x174405b80d8817f 0x95c0d8848f076a 0x18616b8060816f) (w 0x96012805f0bb1 0x152202fc2df0a91 0x199405740c38e12 0x1b4a065c13d0272)) (q (w 0xc6418240cf83ba 0xccc1e7874281b3 0x168c2a440e58502 0xb8c229853e81db) (w 0x3c15e40ef85a2 0x14d2080c48701e3 0x4642a341078cb6 0x1060208638821b))) (q (q (w 0x1522088c2910a91 0xf742a4411387be 0x47e1f085488233 0x552092c3db0a91) (w 0xf2c14e41298796 0x4c61f88548825b 0xa7a09cc3cb0535 0xa5c2a441418796)) (q (w 0x52e1ec8548828f 0x10a20aac00f0779 0x3c1df4163801e 0x5360a6854882cf) (w 0xaea0a7c14f0a91 0x9f42a4416b801e 0x3d607a854882ef 0x1d5a0bfc6670a91))))) (q (q (q (q (w 0x3c22b4181801e 0x63600782f2830b 0x15220c7c5670a91 0xf2c172419389f2) (w 0x66e3858548832b 0x15220cec3cb0d35 0xf2c2eb41a18de2 0x69e3ac8548834b)) (q (w 0x15220d4c00f038d 0x3c0c441af8e9e 0x6c61e584048313 0x15220d9c00f0699) (w 0x5442a441bf8c9a 0x70e00782f482a3 0x15220e2c00f08fd 0x3c1fc41c78cda))) (q (q (w 0x46e007811a8393 0x15220e7c2330a91 0xf2c08541d38dda 0x75614a85488217) (w 0x19c20ecc70d0a91 0xf2c37f41db8796 0x75e1e581d683cb 0x15220f4c3cb0e99)) (q (w 0x1fc2a441eb8cbe 0x72e0e5854880ff 0x15220f6c7550a91 0x3c026406f80de) (w 0xf2c01d404d8a92 0x7be18a85488077 0x1a9a0f9c3cb0651 0x1c742a441f58796)))) (q (q (q (w 0x7ee2ec854883ef 0x35a008c0110a91 0x3c07e40d7801e 0x5e00b854881fb) (w 0x11a060c3cb0181 0xf2c2cd40478796 0x2be00780ae83fb 0x143a081c3cb0205)) (q (w 0x3142a441ff801e 0x4260078108818b 0x152204ec3cb0139 0x2e42a44027804e) (w 0xae01585488173 0x2da02bc0570a91 0x942a440b78796 0x3e00780ca804b))) (q (q (w 0x634065c4c100b9 0x20c15982810016 0x1b8404a83ab0762 0xf9400581708407) (w 0x48c0d681af02e3 0x1d6c00c801d01a6 0xe9417182e1057e 0x5c42194019875e)) (q (w 0x7c43ad827f0b5e 0x6416681ed0662 0x14249812d00fe 0x2541d883af074a) (w 0x6603a82030dc2 0x150c2a381490a95 0x8a4168875b0016 0xebc1d280190a06))))))) (q (q (q (q (q (q (w 0x6b405b401980ea 0x5dc24a80130356 0xe9403a86e10032 0x1d4a009c2030756) (w 0x5740d681b10e96 0x1b840c18177092a 0x1d410183af074a 0x1b040fa40198026)) (q (w 0x4b200ec123014e 0x96c26940a78926 0x29c281832b065e 0x7407580330736) (w 0xec412283a5000a 0x6410183ab0006 0x6637080950026 0x760c682810195))) (q (q (w 0x8a2019c00b0172 0x2c00c8033003a 0x8dc03a80830026 0x1b8404a83ab0762) (w 0x660c085008027 0x2c188805b0319 0xce0098008803b 0xca02dc08d0122)) (q (w 0x6da019c05b0922 0x164c07981b50102 0x4e009805b0066 0x2ac3a580110239) (w 0x1b940d28063046e 0x164c2e481b70266 0x3cc0da80130382 0x68a009c05b0066)))) (q (q (q (w 0x22c18881bd0386 0x62c19a84508067 0x149409e804680b7 0x15143168524808f) (w 0x4f40ff40818a86 0x2ae2588184814f 0x15c42a140b788a6 0x22e04585408173)) (q (w 0x6fa013c2d1004d 0x66c06181eb00a2 0x196032818c80a3 0x1532065c60f03e5) (w 0xc4401740d3837a 0x6600c844a805f 0x272075c38b00b5 0x1e40f2409d80f2))) (q (q (w 0x5c0f4814080f3 0x2ac15b411d84ba 0x34e06985348157 0x36a055c2d10155) (w 0x90a06dc28f018e 0x5f2091c26908d6 0xeb4118818109b2 0xd4155827704d6)) (q (w 0xec4153800b0a2e 0x150a0b8c0c704f2 0xeb4078848702b2 0x420acc00b0a2e) (w 0x56407f80c506e6 0xce4096824f0646 0x27c154826901b6 0xb1419883ad0762))))) (q (q (q (q (w 0x460b880530582 0x9a419882f90245 0x10f400180150156 0x18c00580110a7e) (w 0x461d481710502 0x15142a380190b41 0xc6400b83a301a6 0x1d2409c82ed0752)) (q (w 0x2c198830b0552 0x4403b805304ba 0x9a411c8008802b 0x5437383ad024e) (w 0x4403b807300a6 0x186030854a802b 0x3d406982470a99 0x151c2a281410a82))) (q (q (w 0xd4004811d0bfa 0xaa413c826b0a2e 0x541d483b1018e 0x14c008807300ee) (w 0x560b081528023 0x46a01ac12d00fd 0xf9434f40418082 0x14e057816b016e)) (q (w 0xdbc00584dd01ad 0x2ae081853e813f 0x322057c0cb0eb9 0xf9408940b781ea) (w 0x2c08040c58266 0x32600580f0818f 0x4ba065c00b0301 0x2c0b940d7822a)))) (q (q (q (w 0x3c6005816c81b7 0x612080c00b02e9 0x2c06a41038016 0x476005818a81ab) (w 0x102a091c00b0be1 0x2c0d441278016 0x4be005845e825b 0x11e209cc00b0311)) (q (w 0x2c19241418016 0x56600581c882a7 0x52208dc00b0235 0x2c08741498016) (w 0x1f6005807c821f 0x45a07ec00b01f9 0x2c00d41178016 0x3e005800e8037))) (q (q (w 0x3aa020c00b0081 0x2c03240eb8016 0x66005801880cb 0x14a02dc00b00b5) (w 0x2c05540538016 0x32424380da8017 0x2ae2978517088a 0x56a01ac0350e91)) (q (w 0x44184415b84f2 0x24e04982390e26 0x1260a480490bc9 0x8e19c81250045) (w 0x1512073c22b01cd 0x18c08041258bda 0x5940ae811e82c3 0x12403180da823f)))))) (q (q (q (q (q (w 0x4cc07240db8166 0x396059860b0202 0x13220aec3ab0a2d 0x122000c3370002) (w 0x76c02c80ad030e 0x12604e870503ae 0x166070839106f1 0x22070c2510cb1)) (q (w 0x7640498111014a 0x44423881ce814b 0x5ae26e810c82cb 0x10ca0b6c22f03ed) (w 0xf9414086590d72 0x1c3a0b8c3d307ae 0x4d406f41738166 0x39403240df827e))) (q (q (w 0x10c00d800100d6 0xdbc05981e30c16 0x40c32980c9090e 0x3fc34581f68003) (w 0x121c32980da8037 0x4e2021c0c90206 0x9c407e406b86b2 0x2ee05d851681b7)) (q (w 0x145a072c11501f1 0x2f428b40f381e6 0x3e608a8468817b 0x15fa09ac2370a2d) (w 0x4543634139822a 0x5d60d28516827f 0x145a0bbc1150519 0x125428b417d8e96)))) (q (q (q (w 0x54608a81508303 0x15b20c1c1cb0a2d 0x4540824185822a 0x4e0098516820b) (w 0x145a055c1150155 0x5b428b40498092 0x27604e8516822b 0x3c2029c28700a5)) (q (w 0x13cc34481cd018a 0xccc06484870196 0x194c1ac80b3068a 0x150c2a3875b0206) (w 0x14d41cf80c582d2 0x31429a40f182ba 0x3c6078854a818b 0x107c20d865d026d))) (q (q (w 0x150c000853c82db 0xb8c0b640018a6a 0x5b4043853e82db 0x2cc0e68101030e) (w 0x32424381690a86 0x14d409e8103032e 0x5b6078815d0752 0xa240fd83570171)) (q (w 0x4c402f83930666 0x574081865302da 0x160202fc0f102d2 0xccc0b940b986b6) (w 0x14fc1718051031e 0x194c0b485430002 0x5741d480f10206 0x1342a0400182da))))) (q (q (q (q (w 0x5b429a80010a9a 0x5c2000c3a700be 0x40c0cb831909ba 0x13629a813d0002) (w 0x88c093812b0171 0xfb41f582710282 0x137402380590916 0x15342a3853d0a8a)) (q (w 0x16ac06a861f0a86 0x40b48535009a 0x861718020809b 0x2c41f481df0b01) (w 0xa8c010854b0b6e 0xf941c7838d0502 0x11c08b80c107ae 0x151c29e854509ba))) (q (q (w 0x4f432981690a86 0x1340008103032e 0x1aaa010c5ab0a6a 0x1374040802d0772) (w 0x5a42a185470a8a 0x194c06484770a6a 0x406a861f0206 0x14a010c4e10042)) (q (w 0x3a016c541010e 0x22c18c845907ca 0x38c05381c50372 0x4f400080210a8a) (w 0x11740cf400f8a6a 0x4f400080210192 0x3a2007c00f0a6a 0x5a407f801b02be)))) (q (q (q (w 0xce200dc00f0002 0x52010c01b09c2 0x144037811300fe 0xb4416b853f0b56) (w 0x1d6c344814907ca 0x152c27083390a86 0x13cc007854702d2 0x401080010196)) (q (w 0x1440198540802b 0x1d6c0a482d70a7e 0x14d400783390a86 0x152c2a685450a8e) (w 0x32422e80cb0a02 0x40b480f70982 0x9a010c01509c2 0x1f4043817b07ca))) (q (q (w 0x144069853f0bd2 0xce42d5865b0a9a 0x15142a3853502d2 0x12d4010800f002a) (w 0x56270800101ee 0x542a580970189 0xe2435585448043 0xce401282e90c6a)) (q (w 0x14d400d81310666 0x8406a861f001e 0x7e2007c001002a 0x81c139803d0112) (w 0x58c09d831302ce 0x67c23380990212 0x32c28084d901a6 0xe2c29a80c908ba))))))))) (q (q (q (q (q (q (q (w 0x151c2a2800f0a9a 0xf8c000c001002a 0x41d18642801f 0x56c3924001801e) (w 0x4fa007c2e3032a 0x1dc2c980d700aa 0x6e0008524802b 0x3e2010c26b019d)) (q (w 0x87c0ee826904d6 0x13740718159021a 0x151c2a285430a96 0x32c26c83a90a6a) (w 0x962d581030ca6 0x35c041813303fd 0xce03b8593004f 0xdea013c0270141))) (q (q (w 0x15040f0838d044a 0x79c00f809305ae 0x18c03680610012 0x14d4019853f004e) (w 0x152c2a185450a8e 0x3dc25a83a9024a 0x6c2d580d50c3e 0xc4052809a803f)) (q (w 0xc00280730142 0x6c1d48339003e 0x7e1d683a3004a 0x240a7814701d9) (w 0x1632012c0a30126 0x7dc0c980110c92 0xce09880f50672 0xa12012c025075a)))) (q (q (q (w 0x2d401c8065040a 0x774100853f00c6 0x9a400a80270236 0x9242a6815b08ce) (w 0x27c075805b043e 0x151409285430146 0x429a85470a4a 0x561d485ab003e)) (q (w 0x71415280850285 0x34c03e80190212 0x14d42a385450a9a 0x7c20485ab0002) (w 0xea400d801f004a 0x561d683a3002a 0x67405e864503ad 0x7e00a809d00ee))) (q (q (w 0x13c40cc80fb02f9 0x5740118180804b 0x4443688705034e 0x54038801e8047) (w 0xe60ae8544804f 0x152c08e8583006e 0x14fc00a853d0a86 0xf600d8027006f)) (q (w 0x542a180490a95 0x4742c1801b00ee 0xde2a38037007a 0x9e00080270a49) (w 0x284142806300c9 0x9c401f825f0446 0xd0c01d835b0b6a 0x42c26e80ad01ce))))) (q (q (q (q (w 0x5429e85e90a8a 0x185c2c184a50a7e 0x14d400d815d023a 0x8a2013c543004e) (w 0x7e00f80770e8e 0x150413880fd0071 0x7c29f80150a7a 0x150c01380370036)) (q (w 0x5e40a2401f8a8e 0x4440bf80c3026e 0x8e09a82e30046 0x92013c3190055) (w 0x1b440b281d3023e 0x4292811100ee 0xdc412f4001802a 0x137c252858302aa))) (q (q (w 0x9c40ae8545023a 0x150c2a585e906b2 0x7c00080150a7a 0x1a7400640018a8e) (w 0x9c41f282a50096 0x15142a6807d0032 0x574176853d0a86 0x34c00a80230a7e)) (q (w 0x129426f8135004e 0x151c07b84b5023a 0x600f80010036 0x4bc34481bb02ad) (w 0x46409983e50366 0xc9c140830f0e86 0x15042a2808b00ba 0x151c29e85430a96)))) (q (q (q (w 0x32c27983390a6a 0x57400a80f70982 0xd2006c01f0002 0x3d401580b703aa) (w 0x41c0ae8339022a 0x6c000801f02ba 0x190a000c00d002a 0x1384000800d802a)) (q (w 0x600683e3001a 0x2006c2ad0a81 0x2440004015812a 0x6e0d580008033) (w 0x200fc08d0001 0x5340004023836e 0x9e0798000804b 0x2015c5c70001))) (q (q (w 0x68400040358272 0xe60ba8000806f 0x201dc1770001 0x1724000403d82a2) (w 0x11e0c18000807f 0x2024c5150001 0x7bc000404b830a 0x1460828000809b)) (q (w 0x2014c0290001 0x3340004017802e 0x156068800080a7 0x2022c0450001) (w 0x15c000405983fa 0x16e227800080af 0x202ec5c30001 0x15dc00040138026)))))) (q (q (q (q (q (w 0x6c17d81c68003 0x9c226805c8037 0x11401f800080bf 0x14c02f805b00c3) (w 0x9e013872280a7 0xf8c21980e1060d 0x17a40b5405b8632 0x3fc00d81f680bf)) (q (w 0x4d40ae813100b6 0x36006854a8037 0x14ba02dc52500ce 0x17a405f40678242) (w 0x13cc3ad80670a96 0x14fc07b80cb096a 0x19e1f185ab0026 0xe60098039015d))) (q (q (w 0xb44231871b008d 0x52c02e8063056e 0x4c29f875d0502 0x4c390803e808f) (w 0x6c0238048807f 0xce40338039006e 0x16ac07b84b5007e 0x36c2a0401b82ba)) (q (w 0x150c2a285470a7a 0x14fc0ae85ab0036 0x2a00dc3e30026 0x5401bc5ab0106) (w 0xe6009815d0036 0x14f42a0801d0a99 0xe41f180b70a8a 0x5403383390b56)))) (q (q (q (w 0x4c0ae801b0106 0x7605d80088037 0x6a01cc05f0a95 0x16ac01c403f804e) (w 0x4742c1803f009a 0xe6009801b02ba 0x4c0ae85ab0015 0x22005c0150106)) (q (w 0x740058025011e 0x6c01c8019003e 0x18400d400b87c6 0x19d401380230016) (w 0xce402b80370036 0x4c005805302ba 0xbc2a0400b8036 0x138400540138a9a))) (q (q (w 0x149404381008017 0x149402785448037 0x37a00ec5430a96 0x4b41ae810103ce) (w 0x151404080b301d6 0x12a012c5430a9a 0x600580930002 0x392013c6430015)) (q (w 0x12c02c81290152 0xde03a81e4805f 0x1a200ec3ad0039 0xd5c091403980f2) (w 0x150c26e80810166 0xe7c233403f8a4a 0x37400583a70082 0x150c059810a8083))))) (q (q (q (q (w 0xb8c16381dd0a4a 0x440e8800b075a 0x740554047804e 0x18c023875b0746) (w 0xeb408186530142 0x1ec01381d10016 0x1492024c491008f 0xec099853f005a)) (q (w 0x16c01a80d9000e 0x36429f80f7096a 0x11c0e8800b006a 0x942a340078092) (w 0x121c00583ad0746 0x149408186530192 0x1c013853f010e 0x46a003c04903a2))) (q (q (w 0x119c01180ad01ba 0x6441d1804500aa 0x14400480290142 0x840b740098016) (w 0x54c03184c100ca 0x28407b82870622 0x14fc2a285410a8e 0x241d184670a9a)) (q (w 0x14fa004c0010016 0x40508063001a 0x164c00480f7096a 0x60e88027000e) (w 0x4002804100b1 0xc005802f0752 0x433a8001000a 0x14fa001c02b0003)))) (q (q (q (w 0x3bc01f40058026 0x14fc2a08087050e 0x194c07b84b5001e 0x2c01383ad0206) (w 0xc40e88001002a 0x7c00c83ad001e 0x1e0138001002a 0x40c329801d0a8d)) (q (w 0x1c0e880270016 0x1c01c8002800f 0x9c00080150506 0x130401b80048007) (w 0x54041802b01ee 0x600180270002 0x30c0df813302c1 0x2cc0354003802a))) (q (q (w 0x14942a385430a96 0x4402e8032800b 0xce400081f70746 0x14fc099801a800f) (w 0x5404980030096 0x97400b85250016 0x1b9a001c001004e 0x105c01e811905c6)) (q (w 0x59c087835707ca 0x151c1c584670622 0x153406584d90672 0x2c0008545000e) (w 0x31c00140078a82 0x14942a180070166 0xce4005825d002e 0x9c1d1821b03a2))))))) (q (w 0x10c29f40038002 0x14943ad80050a8e 0x4013825d002e 0x86c2a180030a96) (w 0x1383a30016 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h7 h32 h55 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3903 u32 32) u72 72) u96 96)
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2537832 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1796 u97 97),(R Z3013 u114 114),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R u12 Z590 12) u16 16),Z2064,Z3574,(R (R u12 Z590 12) u16 16)⟩,⟨(R u18 Z1083 18),(R (R Z2323 u111 111) u125 125),Z3873,(R u18 Z1083 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u119 Z2729 119),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1854,Z3177,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u34 Z2122 34),Z3682,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,⟨(R u119 Z1168 119),(R u112 Z2369 112),Z4031,(R u119 Z1168 119)⟩,⟨(R Z1470 u61 61),(R u127 (R u119 Z2837 119) 127),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u8 (R u7 Z310 7) 8),(R Z1901 u97 97),(R u63 Z3246 63),(R u8 (R u7 Z310 7) 8)⟩,⟨Z963,Z2200,Z3739,Z963⟩,⟨(R Z1256 u17 17),Z2598,(R (R Z4069 u32 32) u96 96),(R Z1256 u17 17)⟩,⟨Z1535,(R Z2883 u55 55),Z1535,Z1535⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z1985,Z3410,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨Z1032,(R u112 Z2254 112),Z3830,Z1032⟩,⟨(R u82 Z1323 82),Z2678,Z4155,(R u82 Z1323 82)⟩,⟨Z1754,(R (R Z2961 u123 123) u125 125),Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u34 Z1815 34),Z3071,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u14 Z626 14),Z2077,Z3589,(R u14 Z626 14)⟩,⟨(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3880,(R u82 Z1113 82)⟩,⟨(R u12 Z1404 12),Z2753,(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨(R u65 Z227 65),Z1867,(R Z3201 u61 61),(R u65 Z227 65)⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3688,(R u82 Z910 82)⟩,⟨(R u8 Z1198 8),(R u63 Z2399 63),Z4039,(R u8 Z1198 8)⟩,⟨Z1478,(R u127 (R u119 Z2846 119) 127),Z1478,Z1478⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1911 34),(R u63 Z3269 63),(R u1 Z421 1)⟩,⟨Z970,(R Z2218 u111 111),Z3774,Z970⟩,⟨Z1268,(R (R Z2620 u55 55) u59 59),(R (R Z4076 u32 32) u96 96),Z1268⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z2911 u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨Z528,(R (R Z2006 u71 71) u111 111),Z3488,Z528⟩,⟨(R Z1044 u17 17),(R u112 Z2266 112),Z3837,(R Z1044 u17 17)⟩,⟨Z1341,Z2691,Z1341,Z1341⟩,⟨Z1777,Z2969,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1836 98),(R Z3096 u59 59),(R u65 Z116 65)⟩,⟨(R u79 Z658 79),Z2102,Z3596,(R u79 Z658 79)⟩,⟨(R u82 Z1120 82),(R u14 Z2339 14),Z3884,(R u82 Z1120 82)⟩,⟨Z1429,Z2762,Z1429,Z1429⟩⟩,⟨⟨(R Z244 u71 71),Z1882,Z3223,(R Z244 u71 71)⟩,⟨Z926,(R u98 Z2160 98),Z3719,Z926⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4047,(R (R Z1234 u72 72) u96 96)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u127 (R u119 Z2852 119) 127),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1937 98),Z3327,(R u65 Z446 65)⟩,⟨(R u82 Z1007 82),Z2223,Z3801,(R u82 Z1007 82)⟩,⟨Z1280,(R u119 Z2633 119),Z4104,Z1280⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z2933 u59 59) u61 61),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩⟩,⟨⟨Z554,(R u8 Z2021 8),Z3536,Z554⟩,⟨Z1058,(R Z2297 u61 61),Z3849,Z1058⟩,⟨(R Z1365 u59 59),Z2706,(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨Z1781,Z2992,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R u98 Z1840 98),(R (R Z3119 u123 123) u128 128),(R Z139 u71 71)⟩,⟨Z664,(R Z2112 u97 97),Z3632,Z664⟩,⟨(R u7 Z1146 7),(R u112 Z2358 112),Z4023,(R u7 Z1146 7)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2799,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u8 (R u7 Z303 7) 8),Z1893,(R (R Z3227 u125 125) u128 128),(R u8 (R u7 Z303 7) 8)⟩,⟨Z951,(R Z2193 u59 59),Z3733,Z951⟩,⟨Z1245,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4059,Z1245⟩,⟨Z1500,Z2872,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1949 98),Z3335,(R u65 Z452 65)⟩,⟨(R u82 Z1011 82),(R u12 Z2239 12),Z3826,(R u82 Z1011 82)⟩,⟨(R u18 Z1297 18),Z2652,Z4127,(R u18 Z1297 18)⟩,⟨(R u98 Z1739 98),Z2948,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z558,(R u112 Z2045 112),Z3553,Z558⟩,⟨(R Z1072 u81 81),Z2307,Z3861,(R Z1072 u81 81)⟩,⟨Z1370,(R (R Z2722 u55 55) u61 61),Z1370,Z1370⟩,⟨Z1791,Z2998,Z1791,Z1791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1798 u97 97),(R Z3015 u114 114),(R u65 Z24 65)⟩,⟨Z618,Z2065,Z3575,Z618⟩,⟨(R u82 Z1103 82),(R Z2324 u111 111),Z3874,(R u82 Z1103 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u119 Z2730 119),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1855,(R Z3198 u61 61),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2125 34),Z3683,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2380 u78 78),Z4034,(R (R Z1176 u71 71) u95 95)⟩,⟨(R Z1471 u61 61),(R u127 (R u119 Z2840 119) 127),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1903 u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u7 Z316 7)⟩,⟨(R Z966 u81 81),Z2205,Z3741,(R Z966 u81 81)⟩,⟨(R Z1259 u17 17),(R (R Z2615 u55 55) u59 59),(R (R Z4073 u32 32) u96 96),(R Z1259 u17 17)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z2884 u55 55),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨Z512,(R u119 Z1987 119),Z3432,Z512⟩,⟨Z1038,(R u112 Z2255 112),Z3831,Z1038⟩,⟨(R u82 Z1325 82),Z2681,Z4159,(R u82 Z1325 82)⟩,⟨Z1763,(R (R Z2964 u123 123) u125 125),Z1763,Z1763⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1826 98),(R Z3092 u59 59),Z88⟩,⟨(R u14 Z628 14),Z2080,Z3591,(R u14 Z628 14)⟩,⟨(R u82 Z1114 82),Z2329,Z3881,(R u82 Z1114 82)⟩,⟨(R u12 Z1410 12),Z2755,(R u12 Z1410 12),(R u12 Z1410 12)⟩⟩,⟨⟨(R u65 Z237 65),Z1868,Z3220,(R u65 Z237 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2151 98),Z3706,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u8 Z1201 8),(R u112 (R u80 Z2474 80) 112),Z4040,(R u8 Z1201 8)⟩,⟨Z1479,(R u127 (R u119 Z2847 119) 127),Z1479,Z1479⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1916 34),Z3317,(R u1 Z423 1)⟩,⟨(R u82 Z997 82),(R (R Z2219 u111 111) u123 123),Z3784,(R u82 Z997 82)⟩,⟨Z1273,(R u119 Z2621 119),(R (R Z4077 u32 32) u96 96),Z1273⟩,⟨(R u63 Z1566 63),Z2912,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z532,Z2011,Z3495,Z532⟩,⟨Z1051,(R Z2273 u76 76),Z3839,Z1051⟩,⟨Z1352,Z2693,Z1352,Z1352⟩,⟨Z1778,Z2971,Z1778,Z1778⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1837 98),Z3112,(R u65 Z128 65)⟩,⟨(R u79 Z659 79),Z2103,Z3606,(R u79 Z659 79)⟩,⟨Z1126,(R u14 Z2348 14),Z3885,Z1126⟩,⟨(R (R Z1441 u76 76) u96 96),Z2787,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z1886,(R (R Z3224 u125 125) u128 128),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z935,Z2166,Z3721,Z935⟩,⟨Z1235,Z2488,Z4048,Z1235⟩,⟨(R (R Z1496 u95 95) u125 125),(R u119 Z2855 119),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1942 98),Z3328,(R u65 Z447 65)⟩,⟨(R u82 Z1008 82),(R u12 Z2227 12),Z3803,(R u82 Z1008 82)⟩,⟨(R Z1282 u81 81),(R u119 Z2639 119),Z4108,(R Z1282 u81 81)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2934 u59 59) u61 61),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u79 Z555 79),(R u8 Z2027 8),Z3538,(R u79 Z555 79)⟩,⟨Z1063,(R Z2299 u61 61),Z3858,Z1063⟩,⟨(R Z1366 u59 59),Z2707,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1782,Z2994,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R Z669 u78 78),(R Z2114 u97 97),Z3639,(R Z669 u78 78)⟩,⟨(R Z1151 u55 55),Z2361,Z4024,(R Z1151 u55 55)⟩,⟨Z1447,(R Z2801 u114 114),Z1447,Z1447⟩⟩,⟨⟨(R u8 (R u7 Z304 7) 8),Z1894,(R Z3229 u128 128),(R u8 (R u7 Z304 7) 8)⟩,⟨Z960,(R Z2195 u59 59),Z3735,Z960⟩,⟨Z1247,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4060,Z1247⟩,⟨(R u14 Z1508 14),Z2873,(R u14 Z1508 14),(R u14 Z1508 14)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z1955,Z3337,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u82 Z1012 82),(R u12 Z2243 12),Z3827,(R u82 Z1012 82)⟩,⟨Z1311,Z2653,Z4129,Z1311⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2958,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R Z562 u76 76),(R u112 Z2051 112),Z3561,(R Z562 u76 76)⟩,⟨(R Z1074 u81 81),Z2309,Z3862,(R Z1074 u81 81)⟩,⟨Z1375,(R (R Z2724 u55 55) u61 61),Z1375,Z1375⟩,⟨Z1792,Z3003,Z1792,Z1792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1799,(R Z3016 u114 114),(R u65 Z25 65)⟩,⟨(R u14 Z624 14),Z2067,Z3577,(R u14 Z624 14)⟩,⟨(R u82 Z1107 82),(R (R Z2325 u111 111) u125 125),Z3875,(R u82 Z1107 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u119 Z2739 119),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z211 1),Z1860,(R Z3199 u61 61),(R u1 Z211 1)⟩,⟨(R u82 Z906 82),(R u34 Z2134 34),Z3684,(R u82 Z906 82)⟩,⟨Z1182,(R u63 Z2394 63),(R (R Z4035 u32 32) u96 96),Z1182⟩,⟨(R Z1472 u61 61),(R u127 (R u119 Z2841 119) 127),(R Z1472 u61 61),(R Z1472 u61 61)⟩⟩,⟨⟨(R u8 (R u7 Z357 7) 8),(R Z1904 u97 97),(R u63 Z3265 63),(R u8 (R u7 Z357 7) 8)⟩,⟨(R Z967 u81 81),Z2211,Z3756,(R Z967 u81 81)⟩,⟨Z1262,(R (R Z2616 u55 55) u59 59),(R (R Z4074 u32 32) u96 96),Z1262⟩,⟨(R (R Z1549 u78 78) u96 96),(R u119 Z2888 119),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩⟩,⟨⟨(R u12 Z516 12),(R u119 Z1990 119),Z3439,(R u12 Z516 12)⟩,⟨Z1039,Z2257,Z3833,Z1039⟩,⟨(R u82 Z1329 82),Z2682,Z4162,(R u82 Z1329 82)⟩,⟨Z1765,Z2965,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u98 Z1827 98),(R Z3093 u59 59),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u79 Z656 79),(R Z2089 u33 33),Z3594,(R u79 Z656 79)⟩,⟨(R u82 Z1115 82),(R u14 Z2336 14),Z3882,(R u82 Z1115 82)⟩,⟨(R u12 Z1414 12),Z2756,(R u12 Z1414 12),(R u12 Z1414 12)⟩⟩,⟨⟨(R u65 Z238 65),Z1880,Z3221,(R u65 Z238 65)⟩,⟨Z917,(R u98 Z2154 98),Z3716,Z917⟩,⟨(R (R Z1232 u72 72) u96 96),(R u112 (R u80 Z2476 80) 112),Z4044,(R (R Z1232 u72 72) u96 96)⟩,⟨Z1490,(R u127 (R u119 Z2849 119) 127),Z1490,Z1490⟩⟩,⟨⟨Z429,(R u98 Z1932 98),Z3318,Z429⟩,⟨(R u82 Z998 82),(R (R Z2221 u111 111) u123 123),Z3787,(R u82 Z998 82)⟩,⟨Z1274,Z2623,(R (R Z4078 u32 32) u96 96),Z1274⟩,⟨(R u63 Z1568 63),Z2921,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z550 79),(R u8 Z2015 8),Z3496,(R u79 Z550 79)⟩,⟨Z1052,Z2276,Z3840,Z1052⟩,⟨(R Z1363 u59 59),(R Z2696 u114 114),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z1779,Z2972,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1838 98),Z3113,(R u65 Z129 65)⟩,⟨(R u79 Z660 79),Z2106,Z3613,(R u79 Z660 79)⟩,⟨Z1129,(R u112 Z2356 112),Z3886,Z1129⟩,⟨(R (R Z1443 u76 76) u96 96),Z2788,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1887,(R (R Z3225 u125 125) u128 128),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z936,Z2170,Z3722,Z936⟩,⟨Z1239,Z2499,(R (R Z4050 u32 32) u96 96),Z1239⟩,⟨(R (R Z1497 u95 95) u125 125),Z2859,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1943 98),Z3331,(R u65 Z449 65)⟩,⟨(R u82 Z1009 82),(R u12 Z2232 12),Z3805,(R u82 Z1009 82)⟩,⟨(R Z1285 u81 81),(R Z2644 u123 123),Z4109,(R Z1285 u81 81)⟩,⟨(R u98 Z1735 98),(R (R Z2935 u59 59) u61 61),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z556 79),(R u112 Z2039 112),Z3539,(R u79 Z556 79)⟩,⟨Z1064,(R Z2300 u61 61),Z3859,Z1064⟩,⟨(R Z1367 u59 59),Z2710,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z1789,Z2995,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1850,(R Z3121 u123 123),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R (R u14 Z693 14) u16 16),(R Z2115 u97 97),Z3641,(R (R u14 Z693 14) u16 16)⟩,⟨(R u119 Z1159 119),Z2363,Z4028,(R u119 Z1159 119)⟩,⟨Z1464,(R Z2802 u114 114),Z1464,Z1464⟩⟩,⟨⟨(R u8 (R u7 Z306 7) 8),Z1898,(R u63 Z3235 63),(R u8 (R u7 Z306 7) 8)⟩,⟨Z961,(R Z2196 u59 59),Z3737,Z961⟩,⟨Z1248,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4067 u32 32) u96 96),Z1248⟩,⟨(R u14 Z1510 14),(R Z2880 u55 55),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨(R u12 Z462 12),Z1958,Z3339,(R u12 Z462 12)⟩,⟨Z1023,(R u112 Z2250 112),Z3828,Z1023⟩,⟨(R u82 Z1316 82),Z2654,Z4130,(R u82 Z1316 82)⟩,⟨Z1746,(R (R Z2959 u123 123) u125 125),Z1746,Z1746⟩⟩,⟨⟨(R u12 Z569 12),(R u112 Z2054 112),Z3566,(R u12 Z569 12)⟩,⟨(R Z1075 u81 81),Z2311,Z3864,(R Z1075 u81 81)⟩,⟨Z1381,(R (R Z2726 u55 55) u61 61),Z1381,Z1381⟩,⟨(R Z1794 u97 97),Z3004,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u34 Z1811 34),(R Z3017 u114 114),(R u65 Z28 65)⟩,⟨(R u14 Z625 14),Z2076,Z3579,(R u14 Z625 14)⟩,⟨(R u82 Z1109 82),(R (R Z2326 u111 111) u125 125),Z3876,(R u82 Z1109 82)⟩,⟨Z1394,(R Z2751 u125 125),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z225 65),Z1866,(R Z3200 u61 61),(R u65 Z225 65)⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3686,(R u82 Z907 82)⟩,⟨(R u8 Z1192 8),(R u63 Z2396 63),Z4038,(R u8 Z1192 8)⟩,⟨(R Z1473 u61 61),(R u127 (R u119 Z2843 119) 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u8 (R u7 Z359 7) 8),(R u34 Z1910 34),(R u63 Z3266 63),(R u8 (R u7 Z359 7) 8)⟩,⟨(R Z969 u81 81),(R (R Z2217 u111 111) u123 123),Z3763,(R Z969 u81 81)⟩,⟨Z1265,(R (R Z2619 u55 55) u59 59),(R (R Z4075 u32 32) u96 96),Z1265⟩,⟨(R (R Z1550 u78 78) u96 96),(R u119 Z2891 119),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R u12 Z522 12),(R u119 Z1996 119),Z3458,(R u12 Z522 12)⟩,⟨Z1043,(R u112 Z2261 112),Z3835,Z1043⟩,⟨(R u82 Z1332 82),Z2690,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1766,Z2966,Z1766,Z1766⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u98 Z1828 98),(R Z3094 u59 59),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u79 Z657 79),Z2091,Z3595,(R u79 Z657 79)⟩,⟨(R u82 Z1119 82),(R u14 Z2338 14),Z3883,(R u82 Z1119 82)⟩,⟨Z1424,Z2757,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z239 65),Z1881,Z3222,(R u65 Z239 65)⟩,⟨Z924,(R u98 Z2157 98),Z3718,Z924⟩,⟨(R (R Z1233 u72 72) u96 96),(R u112 (R u80 Z2479 80) 112),Z4046,(R (R Z1233 u72 72) u96 96)⟩,⟨(R Z1494 u95 95),(R u127 (R u119 Z2850 119) 127),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1936 98),Z3325,(R u65 Z443 65)⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3789,(R u82 Z1000 82)⟩,⟨Z1277,(R u119 Z2632 119),Z4103,Z1277⟩,⟨(R u63 Z1571 63),Z2932,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 Z551 79),(R u8 Z2018 8),Z3524,(R u79 Z551 79)⟩,⟨Z1057,Z2285,Z3841,Z1057⟩,⟨(R Z1364 u59 59),Z2700,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1780,(R Z2989 u50 50),Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R u65 Z130 65)⟩,⟨Z663,Z2109,Z3620,Z663⟩,⟨Z1140,(R u112 Z2357 112),(R (R Z4019 u32 32) u96 96),Z1140⟩,⟨(R (R Z1445 u76 76) u96 96),Z2794,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z1892,(R (R Z3226 u125 125) u128 128),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨Z948,(R Z2191 u59 59),Z3724,Z948⟩,⟨Z1241,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4053,Z1241⟩,⟨(R (R Z1499 u95 95) u125 125),Z2870,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1948 98),Z3333,(R u65 Z450 65)⟩,⟨(R u82 Z1010 82),(R u12 Z2233 12),Z3806,(R u82 Z1010 82)⟩,⟨(R Z1286 u81 81),Z2647,Z4111,(R Z1286 u81 81)⟩,⟨(R u98 Z1736 98),(R (R Z2938 u59 59) u61 61),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z557 79),(R u112 Z2042 112),Z3543,(R u79 Z557 79)⟩,⟨Z1069,(R Z2302 u61 61),Z3860,Z1069⟩,⟨Z1369,(R (R Z2721 u55 55) u61 61),Z1369,Z1369⟩,⟨Z1790,Z2997,Z1790,Z1790⟩⟩⟩,⟨⟨⟨Z194,Z1852,(R (R Z3122 u123 123) u128 128),Z194⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z2116 u97 97),Z3680,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u119 Z1162 119),(R u112 Z2367 112),Z4029,(R u119 Z1162 119)⟩,⟨(R Z1469 u61 61),(R u127 (R u119 Z2834 119) 127),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u8 (R u7 Z307 7) 8),(R Z1900 u97 97),(R u63 Z3236 63),(R u8 (R u7 Z307 7) 8)⟩,⟨Z962,Z2198,Z3738,Z962⟩,⟨Z1251,Z2594,(R (R Z4068 u32 32) u96 96),Z1251⟩,⟨Z1533,(R Z2881 u55 55),Z1533,Z1533⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z1979 u55 55),Z3341,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1027,Z2252,Z3829,Z1027⟩,⟨(R u82 Z1319 82),Z2656,Z4154,(R u82 Z1319 82)⟩,⟨Z1752,(R (R Z2960 u123 123) u125 125),Z1752,Z1752⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z2060 u72 72),Z3572,(R (R u12 Z586 12) u16 16)⟩,⟨Z1076,Z2320,Z3866,Z1076⟩,⟨(R (R Z1389 u95 95) u123 123),(R u119 Z2727 119),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z1795 u97 97),Z3007,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
