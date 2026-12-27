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
private def s1872345 : Store4 := (node (node (node (node (node (lf 548871) (lf 50033081294923) (lf 3195173) (lf 548871)) (node (lf 118209782145159) (lf 1540279456911376406) (lf 3473779) (lf 118209782145159)) (node (lf 102816082665643) (lf 1612345848116068390) (lf 1335363) (lf 102816082665643)) (node (lf 136351858475188) (lf 1666395641519816786) (lf 15436636262) (lf 136351858475188))) (node (node (lf 319495) (lf 6241787981) (lf 3178821) (lf 319495)) (node (lf 51129237069837) (lf 136903762043081) (lf 3383707) (lf 51129237069837)) (node (lf 15906250925) (lf 136905372803241) (lf 1597614) (lf 15906250925)) (node (lf 103916332548268) (lf 139104933028083) (lf 136353267253326) (lf 103916332548268))) (node (node (lf 10403029131) (lf 62127843434569) (lf 3539287) (lf 10403029131)) (node (lf 1417385) (lf 120410617757850) (lf 1490968) (lf 1417385)) (node (lf 100617462112403) (lf 62129722712109) (lf 14362787926) (lf 100617462112403)) (node (lf 1679561) (lf 136905641238713) (lf 133055537627226) (lf 1679561))) (node (node (lf 12013723795) (lf 133605361344659) (lf 3391851) (lf 12013723795)) (node (lf 8486285992611741450374) (lf 1859683) (lf 1523740) (lf 8486285992611741450374)) (node (lf 16443220149) (lf 1892559) (lf 1876154) (lf 16443220149)) (node (lf 7896134315035445444742) (lf 139104597278908) (lf 138553901154406) (lf 7896134315035445444742)))) (node (node (node (lf 1138823) (lf 129207314784459) (lf 3162411) (lf 1138823)) (node (lf 10330573028832560988180) (lf 119311441649815) (lf 3375481) (lf 10330573028832560988180)) (node (lf 102816082649227) (lf 15504007367) (lf 14630469667) (lf 102816082649227)) (node (lf 103916399648923) (lf 134706483716307) (lf 16107724912) (lf 103916399648923))) (node (node (lf 13355901063) (lf 14832738507) (lf 3440973) (lf 13355901063)) (node (lf 1261718) (lf 1794139) (lf 1490960) (lf 1261718)) (node (lf 11879702695) (lf 1630362445917470794) (lf 1425509) (lf 11879702695)) (node (lf 581699) (lf 139104664576181) (lf 15369683030) (lf 581699))) (node (node (lf 15944059559947) (lf 16174948559) (lf 3473755) (lf 15944059559947)) (node (lf 1876141) (lf 68725718605853) (lf 13825064984) (lf 1876141)) (node (lf 133603213631667) (lf 139104127639757) (lf 15436529766) (lf 133603213631667)) (node (lf 1876181) (lf 136905573990584) (lf 15436914790) (lf 1876181))) (node (node (lf 14161436819) (lf 8929206032956583854226) (lf 3539307) (lf 14161436819)) (node (lf 7046832169) (lf 8929260084949279064226) (lf 14362001436) (lf 7046832169)) (node (lf 100617327796375) (lf 1974385) (lf 16241868914) (lf 100617327796375)) (node (lf 1646665) (lf 3260675) (lf 138554169589866) (lf 1646665)))) (node (node (node (lf 1204363) (lf 129207314768011) (lf 3277107) (lf 1204363)) (node (lf 12550627475) (lf 118211594469526) (lf 3187075) (lf 12550627475)) (node (lf 8633859947400709554314) (lf 1908841) (lf 15704342563) (lf 8633859947400709554314)) (node (lf 103366643826842) (lf 134156727894194) (lf 16912449603) (lf 103366643826842))) (node (node (lf 40133852274697) (lf 8707854109071898132620) (lf 3457359) (lf 40133852274697)) (node (lf 417827) (lf 1558295504352788506) (lf 14362001424) (lf 417827)) (node (lf 3288670225) (lf 15906726091) (lf 16107552880) (lf 3288670225)) (node (lf 1630403) (lf 9150688575524852891828) (lf 133055269191766) (lf 1630403))) (node (node (lf 13691363466) (lf 1728595) (lf 3514795) (lf 13691363466)) (node (lf 1324080283297005574) (lf 139103053766861) (lf 15435874328) (lf 1324080283297005574)) (node (lf 8929043885775664726162) (lf 8855504637150434525356) (lf 16644489336) (lf 8929043885775664726162)) (node (lf 118211393167559) (lf 1711436585663037500) (lf 16241279077) (lf 118211393167559))) (node (node (lf 1237015) (lf 16443416787) (lf 3441009) (lf 1237015)) (node (lf 12416589993) (lf 958565) (lf 15704342556) (lf 12416589993)) (node (lf 100617260679318) (lf 1657386792527724592) (lf 13826023502) (lf 100617260679318)) (node (lf 15638012103) (lf 3482023) (lf 136355683172466) (lf 15638012103)))) (node (node (node (lf 1597587) (lf 8634058124478159274122) (lf 3440961) (lf 1597587)) (node (lf 14698373275) (lf 14564384981) (lf 3416479) (lf 14698373275)) (node (lf 11879686315) (lf 136905372803303) (lf 16644333688) (lf 11879686315)) (node (lf 4094074909) (lf 68727597867123) (lf 126457662455886) (lf 4094074909))) (node (node (lf 1138699) (lf 14027448519) (lf 3408215) (lf 1138699)) (node (lf 1466531) (lf 120960977617098) (lf 15704342544) (lf 1466531)) (node (lf 131953275027624) (lf 15772246187) (lf 1523894) (lf 131953275027624)) (node (lf 598083) (lf 1693419988130267224) (lf 15369715802) (lf 598083))) (node (node (lf 10035389090457605734408) (lf 133605092925651) (lf 3457383) (lf 10035389090457605734408)) (node (lf 127005875314855) (lf 1810649) (lf 286748) (lf 127005875314855)) (node (lf 12685058227) (lf 1974447) (lf 13825949774) (lf 12685058227)) (node (lf 127007083520135) (lf 139104664395965) (lf 128658296356966) (lf 127007083520135))) (node (node (lf 14429642899) (lf 1761367) (lf 3539313) (lf 14429642899)) (node (lf 15637881001) (lf 2007269) (lf 1425571) (lf 15637881001)) (node (lf 8120639513) (lf 132507057856721) (lf 14631329882) (lf 8120639513)) (node (lf 15638143177) (lf 3522833) (lf 15638143177) (lf 15638143177))))) (node (node (node (node (lf 548875) (lf 58829979639883) (lf 3211559) (lf 548875)) (node (lf 963870385950048390) (lf 1540278906820018198) (lf 3506547) (lf 963870385950048390)) (node (lf 96218878664843) (lf 1612345298024710182) (lf 1597603) (lf 96218878664843)) (node (lf 136351858475176) (lf 1666395641519816754) (lf 15704342595) (lf 136351858475176))) (node (node (lf 11208302727) (lf 7315529805) (lf 3195205) (lf 11208302727)) (node (lf 10478164998020038606868) (lf 16711885013) (lf 196624) (lf 10478164998020038606868)) (node (lf 12684992653) (lf 136904835670185) (lf 13825851470) (lf 12684992653)) (node (lf 138551150149804) (lf 136905641320661) (lf 138552290541646) (lf 138551150149804))) (node (node (lf 11476885643) (lf 62127843434513) (lf 3359067) (lf 11476885643)) (node (lf 1482921) (lf 1810525) (lf 1523736) (lf 1482921)) (node (lf 133602945179827) (lf 59930564993069) (lf 14631223386) (lf 133602945179827)) (node (lf 1745097) (lf 136905641107641) (lf 136354072559706) (lf 1745097))) (node (node (lf 14161207443) (lf 8929206034056162730178) (lf 3441003) (lf 14161207443)) (node (lf 8486322021408760414342) (lf 63229100089443) (lf 548892) (lf 8486322021408760414342)) (node (lf 101717107957927) (lf 1892527) (lf 15436562534) (lf 101717107957927)) (node (lf 8486430125394151096454) (lf 139104060407996) (lf 131957099724906) (lf 8486430125394151096454)))) (node (node (node (lf 1204359) (lf 120410282221707) (lf 3309867) (lf 1204359)) (node (lf 10330573028832560988168) (lf 118761685926086) (lf 3424633) (lf 10330573028832560988168)) (node (lf 129205167055019) (lf 15504007335) (lf 14631067738) (lf 129205167055019)) (node (lf 102816351084699) (lf 134706483585203) (lf 16241942642) (lf 102816351084699))) (node (node (lf 13356032135) (lf 15906480331) (lf 3359055) (lf 13356032135)) (node (lf 1335331) (lf 1558296054712647754) (lf 1523728) (lf 1335331)) (node (lf 11745452199) (lf 1630362445917274154) (lf 1876142) (lf 11745452199)) (node (lf 614467) (lf 139104933028053) (lf 126458199326806) (lf 614467))) (node (node (lf 24740957888523) (lf 16174948557) (lf 3490139) (lf 24740957888523)) (node (lf 1876149) (lf 14832853205) (lf 14362001432) (lf 1876149)) (node (lf 133602945163411) (lf 139104127639725) (lf 15704965226) (lf 133602945163411)) (node (lf 1026937276964864194) (lf 136904768684216) (lf 15704342629) (lf 1026937276964864194))) (node (node (lf 15944596496403) (lf 6241853525) (lf 3285391) (lf 15944596496403)) (node (lf 7046766601) (lf 8929278099347788546210) (lf 14630469660) (lf 7046766601)) (node (lf 101167352135846) (lf 62129722695761) (lf 16644522104) (lf 101167352135846)) (node (lf 7047028745) (lf 3293443) (lf 133057014022256) (lf 7047028745)))) (node (node (node (lf 1335435) (lf 8043708269824413548682) (lf 3350935) (lf 1335435)) (node (lf 14698111123) (lf 1777753) (lf 3219847) (lf 14698111123)) (node (lf 8633913990596238000266) (lf 66528037642343) (lf 15704809578) (lf 8633913990596238000266)) (node (lf 103366643761306) (lf 134156727763122) (lf 117661569302606) (lf 103366643761306))) (node (node (lf 11275411590) (lf 1695823) (lf 3490127) (lf 11275411590)) (node (lf 811043) (lf 121510733439179) (lf 14630469648) (lf 811043)) (node (lf 7583703057) (lf 15906726059) (lf 16241770610) (lf 7583703057)) (node (lf 1663171) (lf 9298262528114529304756) (lf 136353804124246) (lf 1663171))) (node (node (lf 5301739531) (lf 63228026216531) (lf 3359079) (lf 5301739531)) (node (lf 100617059377319) (lf 16980353237) (lf 15704342552) (lf 100617059377319)) (node (lf 8929061900174174208146) (lf 1974507) (lf 16912924796) (lf 8929061900174174208146)) (node (lf 113812943986823) (lf 1711436585662906428) (lf 16242221170) (lf 113812943986823))) (node (node (lf 47830433718291) (lf 14832836821) (lf 3457393) (lf 47830433718291)) (node (lf 11879653513) (lf 1876195) (lf 16107044892) (lf 11879653513)) (node (lf 1515577) (lf 1657386792259289136) (lf 14362001475) (lf 1515577)) (node (lf 14564335817) (lf 3547567) (lf 138554706460786) (lf 14564335817)))) (node (node (node (lf 873787397950750854) (lf 5436448843) (lf 3506497) (lf 873787397950750854)) (node (lf 120409073868947) (lf 136903762043093) (lf 3441021) (lf 120409073868947)) (node (lf 12684992683) (lf 136904835915977) (lf 1491118) (lf 12684992683)) (node (lf 8389107741) (lf 66528306159669) (lf 128656685744206) (lf 8389107741))) (node (node (lf 221195) (lf 13893198023) (lf 3424599) (lf 221195)) (node (lf 1859747) (lf 990912328639266970) (lf 16241278992) (lf 1859747)) (node (lf 1466419) (lf 1062978719843958954) (lf 1491011) (lf 1466419)) (node (lf 11953940565911115726914) (lf 1693419988130267192) (lf 126458467762266) (lf 11953940565911115726914))) (node (node (lf 3422740499) (lf 133605361361107) (lf 3506535) (lf 3422740499)) (node (lf 100617059360903) (lf 1810641) (lf 1335324) (lf 100617059360903)) (node (lf 16443154611) (lf 1925351) (lf 14362820694) (lf 16443154611)) (node (lf 118211393151111) (lf 139104127525053) (lf 131956831289446) (lf 118211393151111))) (node (node (lf 12282159239) (lf 48934106587159) (lf 3359091) (lf 12282159239)) (node (lf 8560118009301034123400) (lf 1892455) (lf 1491107) (lf 8560118009301034123400)) (node (lf 136901614297269) (lf 132506789224625) (lf 827459) (lf 136901614297269)) (node (lf 14564270217) (lf 3522841) (lf 14564270217) (lf 14564270217))))) (node (node (node (node (lf 548883) (lf 50033081278475) (lf 3309863) (lf 548883)) (node (lf 48929945346069) (lf 119311441748167) (lf 3539315) (lf 48929945346069)) (node (lf 102815948431499) (lf 15638257863) (lf 13825761358) (lf 102815948431499)) (node (lf 136351858458792) (lf 1666395641519685682) (lf 15705071722) (lf 136351858458792))) (node (node (lf 13355786375) (lf 100344827939109294114947084) (lf 3260741) (lf 13355786375)) (node (lf 10478164998020038606860) (lf 16711885001) (lf 1335312) (lf 10478164998020038606860)) (node (lf 15906349229) (lf 9150666052579048063176) (lf 14362722390) (lf 15906349229)) (node (lf 175925887434800) (lf 136905641320629) (lf 119861129461846) (lf 175925887434800))) (node (node (lf 13624369291) (lf 14027448525) (lf 3391835) (lf 13624369291)) (node (lf 1876137) (lf 51133398294557) (lf 548888) (lf 1876137)) (node (lf 133603213615283) (lf 139104396091627) (lf 1491045) (lf 133603213615283)) (node (lf 1876169) (lf 136905574121688) (lf 138553095848026) (lf 1876169))) (node (node (lf 12013756563) (lf 8043744303020015894674) (lf 3457387) (lf 12013756563)) (node (lf 1384489) (lf 133606435250403) (lf 1597468) (lf 1384489)) (node (lf 101717107957911) (lf 1695919) (lf 15704997994) (lf 101717107957911)) (node (lf 8486466154191170060422) (lf 3162371) (lf 133056611369066) (lf 8486466154191170060422)))) (node (node (node (lf 1335431) (lf 129207314800843) (lf 3162419) (lf 1335431)) (node (lf 1269787) (lf 118761685926038) (lf 3449251) (lf 1269787)) (node (lf 129205167022219) (lf 15503777959) (lf 15435874339) (lf 129205167022219)) (node (lf 846779546229620890) (lf 133605898215603) (lf 16643981379) (lf 846779546229620890))) (node (node (lf 891803995751907463) (lf 15906513101) (lf 3408207) (lf 891803995751907463)) (node (lf 319523) (lf 1558296054712647706) (lf 548880) (lf 319523)) (node (lf 96768768688294) (lf 1630361895557480490) (lf 15436464230) (lf 96768768688294)) (node (lf 680003) (lf 139104933028021) (lf 128657222615126) (lf 680003))) (node (node (lf 24740957921293) (lf 16174948553) (lf 3539291) (lf 24740957921293)) (node (lf 1026919682631073954) (lf 14832853197) (lf 14630469656) (lf 1026919682631073954)) (node (lf 133603213598867) (lf 139104396091565) (lf 16107618416) (lf 133603213598867)) (node (lf 1630279) (lf 2072701) (lf 15705350250) (lf 1630279))) (node (node (lf 29139004497941) (lf 14564368595) (lf 3375473) (lf 29139004497941)) (node (lf 12416524455) (lf 827491) (lf 1875996) (lf 12416524455)) (node (lf 101167352135830) (lf 1657386792527921232) (lf 16912957564) (lf 101167352135830)) (node (lf 14027399367) (lf 3416479) (lf 136355548954736) (lf 14027399367)))) (node (node (node (lf 1597579) (lf 8634004080183119200394) (lf 3375425) (lf 1597579)) (node (lf 12550627467) (lf 48934106505241) (lf 3375485) (lf 12550627467)) (node (lf 1417261) (lf 62129454243881) (lf 16107462768) (lf 1417261)) (node (lf 102816283967642) (lf 133605831098546) (lf 119860592590926) (lf 102816283967642))) (node (node (lf 13422895238) (lf 1504246261309063238) (lf 3539279) (lf 13422895238)) (node (lf 1368227) (lf 121510733439131) (lf 1875984) (lf 1368227)) (node (lf 132503030849709) (lf 15772442827) (lf 16644423800) (lf 132503030849709)) (node (lf 1728707) (lf 9298276040562678857908) (lf 138552827412566) (lf 1728707))) (node (node (lf 5301739527) (lf 63228026183699) (lf 3408231) (lf 5301739527)) (node (lf 96218610196615) (lf 16980353229) (lf 16107044888) (lf 96218610196615)) (node (lf 7852171315) (lf 1974503) (lf 1523779) (lf 7852171315)) (node (lf 127008023060679) (lf 1711436585126035516) (lf 16644874360) (lf 127008023060679))) (node (node (lf 47830433718279) (lf 16443449557) (lf 3482023) (lf 47830433718279)) (node (lf 15637815465) (lf 1908965) (lf 16241279004) (lf 15637815465)) (node (lf 3825639449) (lf 16175177937) (lf 14362894422) (lf 3825639449)) (node (lf 15638077641) (lf 3383707) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1105927) (lf 6241755211) (lf 3522881) (lf 1105927)) (node (lf 120409073868939) (lf 14564384969) (lf 3473789) (lf 120409073868939)) (node (lf 15906218155) (lf 136904835915945) (lf 1523886) (lf 15906218155)) (node (lf 139100906021045) (lf 68727329415221) (lf 131955220676686) (lf 139100906021045))) (node (node (lf 352267) (lf 114363102478534) (lf 3473751) (lf 352267)) (node (lf 10773348927599370633250) (lf 120960977617050) (lf 1335320) (lf 10773348927599370633250)) (node (lf 1378130076700524562) (lf 1941613) (lf 1597622) (lf 1378130076700524562)) (node (lf 1646787) (lf 1693419988130136120) (lf 128657491050586) (lf 1646787))) (node (node (lf 3422773267) (lf 133605361377491) (lf 3342697) (lf 3422773267)) (node (lf 127005875364007) (lf 1777873) (lf 1425436) (lf 127005875364007)) (node (lf 12685090997) (lf 1925327) (lf 14631256154) (lf 12685090997)) (node (lf 127008023044231) (lf 139104597410012) (lf 133056342933606) (lf 127008023044231))) (node (node (lf 14429642887) (lf 1540279456911474758) (lf 3391859) (lf 14429642887)) (node (lf 1400875) (lf 1612345848116297798) (lf 1523875) (lf 1400875)) (node (lf 136901614297257) (lf 1085497268139327664) (lf 1876163) (lf 136901614297257)) (node (lf 8560262142083443769480) (lf 3522845) (lf 8560262142083443769480) (lf 8560262142083443769480))))) (node (node (node (node (lf 9518817198302440800262) (lf 58829174300683) (lf 3326247) (lf 9518817198302440800262)) (node (lf 48929945346057) (lf 119311441748119) (lf 3277173) (lf 48929945346057)) (node (lf 129205167038635) (lf 15638257831) (lf 14362632278) (lf 129205167038635)) (node (lf 103916399648939) (lf 1666395090623021106) (lf 16107044931) (lf 103916399648939))) (node (node (lf 11208417415) (lf 14027432139) (lf 3293509) (lf 11208417415)) (node (lf 1269911) (lf 1117012018962530504) (lf 1425424) (lf 1269911)) (node (lf 8707709976289488486540) (lf 8855486620552901755048) (lf 14631157850) (lf 8707709976289488486540)) (node (lf 1597507) (lf 139104664576213) (lf 14362124374) (lf 1597507))) (node (node (lf 13624500363) (lf 14027448521) (lf 3440987) (lf 13624500363)) (node (lf 1482925) (lf 51133398229021) (lf 1597464) (lf 1482925)) (node (lf 102816619585683) (lf 132507057873101) (lf 1876150) (lf 102816619585683)) (node (lf 1745101) (lf 136905574121656) (lf 15435874405) (lf 1745101))) (node (node (lf 14161240211) (lf 8929188018558074372242) (lf 3506539) (lf 14161240211)) (node (lf 7046766631) (lf 8634112179769926238370) (lf 13825064988) (lf 7046766631)) (node (lf 101717107859607) (lf 1080992568866095278) (lf 16107651184) (lf 101717107859607)) (node (lf 8486466157489704943750) (lf 3195139) (lf 136355146301546) (lf 8486466157489704943750)))) (node (node (node (lf 1597575) (lf 120410416439435) (lf 3195187) (lf 1597575)) (node (lf 50029725442067) (lf 118761685827734) (lf 3506553) (lf 50029725442067)) (node (lf 8633913991695816810658) (lf 1044962122311188646) (lf 15436374118) (lf 8633913991695816810658)) (node (lf 103366643826858) (lf 134156727894226) (lf 16644595832) (lf 103366643826858))) (node (node (lf 13745036271623) (lf 15906611405) (lf 3440975) (lf 13745036271623)) (node (lf 352291) (lf 1558296054712582170) (lf 1597456) (lf 352291)) (node (lf 1450033) (lf 15906726115) (lf 15704899690) (lf 1450033)) (node (lf 811075) (lf 9298276040563618513076) (lf 131955757547606) (lf 811075))) (node (node (lf 11543879818) (lf 1080978823360118984) (lf 3318163) (lf 11543879818)) (node (lf 1368103) (lf 16980353243) (lf 1875992) (lf 1368103)) (node (lf 6863008549520194945170) (lf 139104127393965) (lf 16241836146) (lf 6863008549520194945170)) (node (lf 56630687948871) (lf 1711436585663037532) (lf 16108003440) (lf 56630687948871))) (node (node (lf 46731190542357) (lf 14832804051) (lf 3408241) (lf 46731190542357)) (node (lf 15637749927) (lf 860261) (lf 15435874332) (lf 15637749927)) (node (lf 101167352037526) (lf 1657386792527921200) (lf 13825065027) (lf 101167352037526)) (node (lf 14564270279) (lf 3449251) (lf 138554572243056) (lf 14564270279)))) (node (node (node (lf 1335443) (lf 8634058123378647646346) (lf 3408193) (lf 1335443)) (node (lf 14698111115) (lf 66526426882073) (lf 3391869) (lf 14698111115)) (node (lf 7315234859) (lf 108807751488355205353373736) (lf 16241680498) (lf 7315234859)) (node (lf 1548349) (lf 2007157) (lf 15369617486) (lf 1548349))) (node (node (lf 13423149193) (lf 14027448523) (lf 3359063) (lf 13423149193)) (node (lf 1400995) (lf 121510733373595) (lf 15435874320) (lf 1400995)) (node (lf 131953275027628) (lf 15772442795) (lf 16912859260) (lf 131953275027628)) (node (lf 1859779) (lf 2039929) (lf 14630559834) (lf 1859779))) (node (node (lf 148435143573510) (lf 120410953392339) (lf 3424615) (lf 148435143573510)) (node (lf 100616656707719) (lf 1135028616763703500) (lf 16241279000) (lf 100616656707719)) (node (lf 12416622771) (lf 1974479) (lf 1597626) (lf 12416622771)) (node (lf 118210990497927) (lf 139104664527069) (lf 16913309820) (lf 118210990497927))) (node (node (lf 12282159251) (lf 16443482325) (lf 3506545) (lf 12282159251)) (node (lf 12416524425) (lf 1941733) (lf 1425443) (lf 12416524425)) (node (lf 3825541145) (lf 16175145169) (lf 14630469699) (lf 3825541145)) (node (lf 14027399305) (lf 3293455) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 188423) (lf 7315497035) (lf 3547567) (lf 188423)) (node (lf 981886983751221386) (lf 16711885015) (lf 3539325) (lf 981886983751221386)) (node (lf 12685025453) (lf 136905372803273) (lf 1425475) (lf 12685025453)) (node (lf 139100906021037) (lf 112434676557187076642734132) (lf 133054732320846) (lf 139100906021037))) (node (node (lf 2885902347) (lf 1712209) (lf 3490135) (lf 2885902347)) (node (lf 1417379) (lf 120960977551514) (lf 1425432) (lf 1417379)) (node (lf 102816619602099) (lf 68727060930667) (lf 13825917006) (lf 102816619602099)) (node (lf 1745091) (lf 1693419987324829752) (lf 131956025983066) (lf 1745091))) (node (node (lf 10403111059) (lf 133605092909203) (lf 3359083) (lf 10403111059)) (node (lf 127005875298439) (lf 14765719760) (lf 1490972) (lf 127005875298439)) (node (lf 16443187381) (lf 1925295) (lf 1523813) (lf 16443187381)) (node (lf 8486466157489772093634) (lf 139104597409980) (lf 136354877866086) (lf 8486466157489772093634))) (node (node (lf 14429905047) (lf 1540279456911474710) (lf 3424627) (lf 14429905047)) (node (lf 1342096881098178570) (lf 1612345848116297766) (lf 1597475) (lf 1342096881098178570)) (node (lf 101717040857256) (lf 1990771) (lf 15435874371) (lf 101717040857256)) (node (lf 1663051) (lf 3178789) (lf 1663051) (lf 1663051))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf22fac133094d 0xdca2fbc1a9035e 0x128422945f98bea 0xfce1f9841c8bf7) (w 0x106420ec48d0915 0x122c24684708bfb 0xee618983b888e3 0xbf42ffc5fb0911)) (q (w 0x1162300c3130772 0x1816181860387e2 0x17e2303c4a108d9 0x53400d45f98626) (w 0x124420646098172 0x182e03f80a8881b 0x114a306c15f0769 0x183e1b684538c0e))) (q (q (w 0xf7a308c157029d 0x6a309c11b023a 0x10c230ac5750a0e 0x1144219443188ea) (w 0x185e25084428867 0x142e2bc850b0035 0x6a30cc6170929 0x72a27ec55709fa)) (q (w 0xf7a30dc2d505a6 0x32c17b82f90342 0x9140e5461d8192 0x6cc0da82b88c3f) (w 0xbdc17c83dc8c43 0x10ee246843a8c47 0x6a312c4a1086d 0x10ba27dc53d09f6)))) (q (q (q (w 0x126424b46278876 0x16a428380cc8c53 0xbdc17c83de8a0f 0x18ae1d083c88b53) (w 0x2a2316c2f90721 0x2e40b8462f8132 0x2442854631816a 0x2a2319c099012a)) (q (w 0x6d41484635812a 0xe841c846378362 0x18ee250842a8c73 0x10e4222c4990889) (w 0xf1231fc2ad0c7b 0x180c21e46418742 0x7960d881e48c87 0xae2217c48d085d))) (q (q (w 0x94c2dd4645841e 0x66c29b46478bba 0xc4c180464989ba 0x13e4290801a8c97) (w 0x18dc318801a8c9b 0x15c4282801a8c63 0xbcc17c838e8a0b 0x194605a80e08c9f)) (q (w 0x194e17a82f9078d 0x11ca32ac14702d9 0x128422f43f187e2 0x11ce23883be88bf) (w 0x6060c180c30301 0x11ea0c1c48d08fd 0x117c24a447f8942 0x196623f846c8caf))))) (q (q (q (q (w 0x126a32dc489077d 0xfbe24583d307de 0x197603e80790035 0x197e0ab815d0321) (w 0xffc1f2c49107c9 0x11f2330c0bd000e 0x115418146638932 0x126422a43ed87da)) (q (w 0xe1c181847d88fa 0x11be314846e8ccb 0xaf2333c39707a1 0xe641e946698132) (w 0x19b603c80a88cd7 0xba2337c0710151 0xefa174c0bb05e6 0x181c21546718626))) (q (q (w 0x181e13a83b08857 0x119215ac2b50325 0x5841d8467388ea 0x118233ac3e307ba) (w 0x9c413344618932 0x19de13b83e28933 0x19e60d981b50581 0x14c233dc24905bd)) (q (w 0xcfc1ea467d8bea 0x1a06312846c8cff 0xa340e882990395 0xcfc1b846838522) (w 0x1a1e24684568d0b 0xa42344c2cd0395 0x72a345c0270056 0xac11e468d84e6)))) (q (q (q (w 0x1a4604980a88d1f 0x1a4e14c829d0395 0x72a34ac1db0521 0x3040c24697854a) (w 0xfd423d83808d33 0xf2c0af83b288f7 0xb2c344469b878a 0x1a7614b83bc8d13)) (q (w 0x4de09c80c1026d 0x4e608f811b0259 0xc9a34fc15702fd 0x1a861e283c901f2) (w 0x1942123c2470c3d 0x5c430fc16d01da 0x131c25e801a8d47 0xfd424a83d4897b))) (q (q (w 0x1c1f2842087eb 0xc401783e58376 0x224045806f00d6 0xd8c1af82e6805f) (w 0xf640b083b48063 0x93612681ca8843 0x652263c14902e1 0x5840d146a58292)) (q (w 0xbcc17346a787b2 0x7860f781e085cf 0xf82354c277071d 0xa841e246ab859e) (w 0x3e41e446ad8646 0x8a415e46af878a 0x5241ca46b18582 0x1ad60a0816c8d67)))))) (q (q (q (q (q (w 0xf96100820507c9 0x85235bc29f0519 0x1ae615e82b9008a 0x1aee0ad838b0761) (w 0x110a35ec0990321 0xca21fac2ab07ea 0xa8c34b4443867e 0x936125824c8d2f)) (q (w 0x119623284750891 0x63a35fc32d0556 0xe42360c15b02c2 0x43435246c38292) (w 0x1b1e11f82de8d8b 0xf12307c60f05f9 0x114421f437986f2 0x1b2612782de887f))) (q (q (w 0xb2426e46cb86a6 0x9d413b86ca8d9b 0x11c41b646cf838e 0x14b429883130772) (w 0xa2c014828c86db 0x1b3e1ae86ce8da3 0x148a369c32f0729 0xa5c25f46d5839e)) (q (w 0x1b660c480a88daf 0x1b6e0cb818f0a39 0x1b7636881e30515 0x1a8236fc17d0795) (w 0xa7c16f46e1853e 0x146c0a4851c8dc7 0x1b9e01386508dcb 0x1b4a374c16b02da)))) (q (q (q (w 0x30c37346d38dca 0x1a82373c16b02da 0xac0f146eb84e2 0x8bc11682de8ddb) (w 0x96414f81cb0ddf 0x19c352851c8de3 0x148415482650a36 0xe4436d86668de7)) (q (w 0x125428d851d0292 0xa4c13e84370942 0x8bc116853705be 0x1494128833d0692) (w 0x1baa21bc333065e 0x10da250c1cb0d2e 0x1284292835d0daa 0x14ac29086d30de2))) (q (q (w 0xde416f44378a5a 0x72c34b827104de 0x14842958437068e 0x1b0428e43478da6) (w 0xe421bcc52b076a 0x71c1bc84378dca 0xd24197833306f3 0x5c4376828e8ccf)) (q (w 0x146c28e814900fe 0xd1c33346d58a42 0x199e1ae86ca868f 0xd1c0e5826d04de) (w 0xd1e36985210a56 0x5b2369c31305f9 0xd6c1a346ed80c6 0xe940a18390868f))))) (q (q (q (q (w 0x1bd60b081908de3 0xf1237bc3190789 0xe841ee46f984e2 0xa7c1ae86dc8df7) (w 0xf0c0b646fd8a42 0x82416682b88dff 0xb5437d47018a4e 0x3bc19347038a6e)) (q (w 0xfb2382c3cb01df 0xf4c2638497019e 0x19240ca8397014e 0x52417083370726) (w 0x14b41e6851d0d66 0x148c0e7851b0d9a 0x14b437e852506ba 0x14ac29081cb0e02))) (q (q (w 0x14ac29081cb0e06 0x109c0dd43ed868e 0x125e0bc84be884f 0xe3c1ca815b0769) (w 0x1c0603f851a8dfb 0x5ac061807b01c1 0xe4c30683b502da 0x13e428d851d0292)) (q (w 0x38629583ed079a 0x78c01584c70a39 0x148428d807f0522 0x1acc28e470386ba) (w 0x14d4300851b05c2 0xe5c29285350dae 0x186c29183dd039e 0x14dc381852506ba)))) (q (q (q (w 0x1484296834701c2 0x38629883ed0a56 0x3821f6c29f0db9 0x114422540e186a6) (w 0x114604e82c08897 0xe4a070c6cf01c1 0x38607086018dca 0x2a2367c2d307b9)) (q (w 0x1b4c2984703811a 0x26428e47078a5a 0x10be21784568e13 0x8d222bc61b07b9) (w 0xd6c070470b839e 0x9b413786ca81c3 0x1c36070835d038e 0x99403381950a39))) (q (q (w 0xb6436a470f8a42 0x72c166870f06ba 0xcdc29585210e1a 0x652388c0e1071a) (w 0x13a389c51d012a 0x1474118818f0246 0xcdc19a838d05ba 0x72c36a80e1068e)) (q (w 0x1c34387835d0e22 0xe3419b852b0a42 0xcdc1c6871301c2 0x1b5c13e412381c2) (w 0x1c1c22c8475087a 0x48c12e8525039e 0xd74291852d04a2 0x48e1a980e105c2))))))) (q (q (q (q (q (q (w 0xafa1c6c6f30a4d 0xe3422cc2cd0e12 0x1a8437084a104da 0xcd419b81230a6a) (w 0x384290852b0712 0x19c054412386a6 0x1484386826500c6 0xf341bc433581c2)) (q (w 0xac4046819486f3 0x122c24684470a3a 0x115c1cb838b0772 0x14d414983790a6e) (w 0x8a411386e305be 0x9441a3833b03fe 0x48c1a985310a5a 0xcd412c81cb0a4e))) (q (q (w 0x48e295852101c2 0x89e19a835d0da9 0xde624a864907a5 0x5c2113c2d9044d) (w 0x1974147851b0056 0x13e428e810d0036 0x35c0b843898a42 0x41c086804e871b)) (q (w 0xce416e851d0462 0x48c11386e50712 0xcd412c825f0396 0x3841a385210a56) (w 0x72c10484588247 0x1484295812304b6 0x6dc17440e181c2 0x82605d82e68247)))) (q (q (q (w 0x9920a9c0b902a5 0xbe41d84227836a 0x96e17c83b284b3 0x79a132c0bb05d5) (w 0x6c40ef41e78362 0x54605c815083bf 0x43a134c1b504d1 0x2dc089410f816e)) (q (w 0x44605b81108227 0x98a109c1b30425 0x6d41334263836a 0x38e05a80e284cf) (w 0xeba0f1c1b103c5 0x2e40a742e785f2 0xba617c860c829f 0x85a175c2f90769))) (q (q (w 0xbdc1a842178366 0x8560d98214866b 0xc9210cc1b30431 0xbd4193432585ea) (w 0xce605c8610864f 0x181a1a3c1b50931 0x2ec018435185f2 0x7860d881e08063)) (q (w 0x10821c4c2f90d75 0xbbc18b43af84ee 0xe7e178839e862f 0x342058c0b10279) (w 0x2bc07f40d1815a 0x4f631b868281ff 0x1a1d8c1ab07c9 0xf9c00343b387d6))))) (q (q (q (q (w 0x1e1f48006876b 0x2f21f2c3ff0179 0x108c0dd40bd8802 0x6ee21281ba87cf) (w 0xfe2112c4290449 0x107c1fd43e9883e 0xfe620f83fc87d7 0x103a1fdc4910811)) (q (w 0x124c1da43fd8926 0x2f624980bc876b 0x1a1f3c49307cd 0x11ac0dd400788d6) (w 0xfde22783f68377 0x109a1d9c44f0765 0x104c20343ff889e 0x2d605a801a8803))) (q (q (w 0x6a05dc0bb0035 0x2dc00d40ab8156 0x2e605c801a816f 0x6a05fc0bf0035) (w 0x143c00d44078a02 0x103e28b801a8813 0x6a209c5150035 0x146400d441f89b6)) (q (w 0x108e289801a8843 0x33200dc4a50035 0x4c066400d801a 0x5e00b80cc8027) (w 0x822066c5030199 0xbcc1324425836e 0xc6179803084cb 0xeba1c4c2710711)))) (q (q (q (w 0x6dc05d43af85f2 0x2ae27f80aa8177 0x3320d3c1a7080d 0x160420440cd8afa) (w 0x10262c5840e880f 0x107a207c5890825 0x163c210441389ca 0x10862c28422883f)) (q (w 0x38200dc4af0035 0x1b5c1b640e186b6 0x8fc2978531067e 0x108e101870a86db) (w 0x1b941ca44278a46 0x384214c5210412 0x113c1388436889f 0x14ac0e580e10412))) (q (q (w 0x111421644598a42 0x8fc124842688d7 0x14841048436884f 0x3405c443781c2) (w 0xd5c29144758026 0x89c03483908917 0x92c1228366891b 0x12460218110848b)) (q (w 0xbac0c8818f018e 0x1a8a249c61b075e 0x68a24cc00b00c6 0x1a940c884a58236) (w 0x185c1bc44af811a 0x14dc1d284af055a 0xb7c161861b0926 0x14ac290851d0a36)))))) (q (q (q (q (q (w 0xe2c12883970a4e 0x10dc22781c7048a 0x6121bcc0e108b2 0x5b40b8815f01da) (w 0x124e28d82a7050e 0x644257c11b0221 0x4403384db832a 0xa7c113851d09f3)) (q (w 0x71c07083790926 0x10dc227838b08b2 0x10de10582be86f3 0x9c326844f8132) (w 0xa9c1e1816b02da 0x91416f851d0a36 0x148410486e50722 0x116416681c701c2))) (q (q (w 0x10a41bc826104ba 0x82c257420981c2 0x147415f81950322 0x1aa2122c7090dca) (w 0x9c41ca426184de 0x13e411343798722 0x116631e82b08853 0x14c2249c3610a45)) (q (w 0x9dc30044af86aa 0x9d436444f984de 0x8cc1aa86e50726 0x82429581cb09f2) (w 0x4cc1b844ff8a42 0x124a281c46d0a03 0x93a27fc20909fe 0x9b416f820906aa)))) (q (q (q (w 0x14ac0e584f909fe 0x49419a44f98a42 0x143e36784ff87c2 0x13e6104836109f1) (w 0xe4c1cb864907a1 0x110c33986e5093a 0x14c42978537067e 0x1ec03b80ba8a27)) (q (w 0x90c1f883708a2b 0xf5425385f5093a 0xb0c24ec3cd0c92 0x1b3424e4517867e) (w 0x12ba24ec531067e 0x92c24e44af8a2e 0x13e410484af05be 0x82424980e10a5e))) (q (q (w 0x124e03182268497 0x1b6c1c78069044d 0xf3c17080fd072e 0x1254221832b07aa) (w 0x127622486170ce6 0x94428982e10729 0x80c1e682ab0dca 0x71c24e82c90a5e)) (q (w 0x80c16484f90552 0xcfc10483610a46 0x1276070852f0a62 0x1fc1c982e902d9) (w 0xaac28d86e504a2 0x12be16483cd038e 0xf5407e86e50db5 0x185c33984950656))))) (q (q (q (q (w 0x127414f84af0892 0x80c19f824b0592 0x14c410483610a46 0x1374070852f09f2) (w 0xdc423783d08497 0x92c1aa820887a3 0x5c006864c8497 0x9441c9449d8026)) (q (w 0xef42fe81a4895f 0xe5c0cb85f502f2 0x12fc22b83e3052e 0x14ac29082df045a) (w 0xd5429884f905aa 0x71c29a82a70412 0xe4a22bc4f90a4a 0xe8428e86e50852))) (q (q (w 0x13e40e380e108ae 0x10a612585370552 0x6440c7834f0921 0x61222bc2d507c6) (w 0x1fc263816d01b2 0x14743728457033a 0x82610480e10a36 0x13e222bc07f051d)) (q (w 0x10a412585370412 0x1bec11686e28413 0x14dc16a84290412 0x5b2104c4f90496) (w 0x912116c14b00ee 0x82429380e1059a 0x11ac15540e189f2 0xd4c213852e8413)))) (q (q (q (w 0x14b429086dd0a4a 0x125c1dd42458492 0x19241e9849b083a 0x38429983990586) (w 0x14ac0e582d30a6e 0x14b429883130a42 0xb8c1a9852e8493 0x1c0409e424b8702)) (q (w 0x92c12985250dba 0x19241e9849508fe 0x384299839904de 0x149c16985370a5a) (w 0x14d412482c30596 0x148429581cb04e6 0xf3c30c82aa827b 0x14bc291833f0406))) (q (q (w 0xa32124c35b06c2 0x92412985250e02 0x14d416185370732 0x9cc29880e10a66) (w 0xb4c165852704de 0x4f4290852b0396 0x1a8209ec13d06aa 0x14ac0e5827704e6)) (q (w 0x11da124c13d0a42 0xfd2125c2ab0896 0x148c1fac33f0406 0x19241ad83610a5e) (w 0x1494182828a8853 0x14dc1298428860b 0xb0c12483c5060a 0x9dc13782d304e6)))))))) (q (q (q (q (q (q (q (w 0x14ac0e582cb0a4e 0x4f407085330a42 0x112c22d42498a62 0x80c0e782fd0556) (w 0x14bc29182e3060b 0x10a6129835306ae 0x10a4292835707d9 0x38429983c50622)) (q (w 0xb2c293826f0586 0x9cc12486f70a5a 0x148429581cb04ee 0xfcc0d2413d827a) (w 0x1932139c49f0493 0x1b22165c07b00ee 0x5e42394429827a 0xd8429683130bf2))) (q (q (w 0x12fc2988297049e 0x8e422b446b847e 0xb7c23585250852 0x10a629a851b027a) (w 0xb240cd83ef0779 0x19c429643bd8732 0xcd420c835b083a 0xf740cb8125034a)) (q (w 0x17d41de853707c2 0x12fc29884dd02f2 0x72c214829304ea 0x14d409e85210a56) (w 0xe021f7c0e10a66 0xef426e44198cc6 0x12fc14b8179077b 0x109c313827c8853)))) (q (q (q (w 0xd54297852d039e 0x12fc14b82df06a6 0x109e129867b0a46 0x10c411a81cd08ad) (w 0x14dc1cc83810902 0xb8c128827107ba 0x14bc29686dd0406 0x146c1a9835506ea)) (q (w 0x148c07085330a42 0xdd616f823f0cf6 0x1492235c3550db9 0x14ac0e5842706ea) (w 0x384299813d0a42 0xca4339843c86eb 0x80c0e782e304fa 0x14b4245842784a6))) (q (q (w 0xcf41a2852f06aa 0x4f4214853707ba 0x9d414980e10a66 0x72c1ba82990a4a) (w 0x14d41f785210a56 0xae411d828a86eb 0x8dc15c423b84ae 0xd741b0836c87df)) (q (w 0x83415f436d8732 0xf740928099066a 0x9c41b685370d56 0x93c11d852507de) (w 0x384299851d05be 0x4f4290852b0396 0x9b438482bc841b 0x14ac0e5820d0477))))) (q (q (q (q (w 0x149c29a813d0a42 0x95c36e420d86ea 0xdb604c82be84af 0x10f4218823503fe) (w 0x73c334825104fa 0x12fc12b8525052e 0xb7c291851d047e 0xd5429685210cf6)) (q (w 0x14ac0e5820d0476 0x149c29a813d0a42 0x4f4333420d86ea 0x148429581cb0546) (w 0x94c20c423b841a 0xfb41228525085a 0xf14171839704e2 0x93c1aa83770a5a))) (q (q (w 0xa8c070853305be 0x916290852b0396 0x1494281825308f5 0x1a8414582e3072e) (w 0x8e419f852d0942 0xb7c298823f06c2 0x38429982450cf6 0x14ac0e582a3027a)) (q (w 0x149c253820d0a42 0x91211cc23b0a5e 0xf8409283350cf6 0x8e429b83ab07ba) (w 0x4f4293823b0a5e 0x148429581cb0546 0xddc37c4239841a 0xb7c365824f0d72)))) (q (q (q (w 0x128415c423b8546 0x8ec33d8361046e 0xa8c09e823905be 0x148429581cb041a) (w 0x83627f83dc827b 0x1a424c42378756 0x8ee0b082588473 0xf8a122c183088d)) (q (w 0x127211dc3dd0476 0xfcc21a42578a56 0xa2c031826886eb 0x10660ea83ef851e) (w 0xe42214c2030a5d 0x87411a43a98752 0x754145421d8442 0xbac17486e68443))) (q (q (w 0x11ce0ac8150885b 0x99a23bc1950326 0x9f223dc2bf00ce 0x70c20c448b839e) (w 0x7040e182d68833 0x126610a82be892f 0x1ae4133801100ce 0x127e0a4816a893b)) (q (w 0xf1a250c19f04ad 0x75c14744f9872e 0x5bc0ab815289ff 0xa6c0e5450382e2) (w 0x9dc34d429b8542 0x11ee23d82b88a27 0x145e1d6817b078d 0x14661a5819f07c5)))))) (q (q (q (q (q (w 0x63c0c9806502a1 0x17e61ad812282a3 0x17f60e181f50d35 0xfee1f283fb01fd) (w 0x96a300c14702e1 0xc7436f460782c2 0x70c0e3813c8c1b 0x197601481e08c23)) (q (w 0xe42245c2530915 0x4941f046678dfe 0x8bc11582b88cf7 0xb4616886fa8457) (w 0x8ae12e822b0535 0xb42341c1490321 0xf7a115c29b0456 0x57425042d1869a))) (q (q (w 0x1236246838e8943 0x115a34dc1490dd1 0x1a8222bc3c503e2 0xe7a354c1c30756) (w 0xe7e1c0838702aa 0x8ea11bc2370395 0x14ba11dc1cb0692 0xe8c1c746bb86ba)) (q (w 0x104620880b08747 0x120a365c26d04d1 0xe5c1c246cd887e 0x1b560e383348d9f) (w 0x9f236bc25304fd 0x18f414146db84a6 0x186c11d46e18556 0x1b9e1d683c88477)))) (q (q (q (w 0x82610182090845 0xf7a374c43308cd 0x9d412d46f38242 0x5bc03b81528def) (w 0x18c05a46ff82d6 0x1f40544707804e 0x1c2e08481928e13 0x652386c1790aa1)) (q (w 0x10c05b470f8216 0x1c4e0cd85528e23 0xb0238ac10d0329 0x5640ca47178132) (w 0x4c27d47198326 0x137a38dc547002e 0x1c6a389c2d50e26 0x9b41c7471b801a))) (q (q (w 0x9b4113471d84ea 0x1c860ac83e08e3f 0x18fe36d82530c7d 0x196a249c26d0925) (w 0x1164245465b8c4a 0x24427d445984a6 0x151c38d4723812a 0xefc2ff83008e37)) (q (w 0x1c960bc83130bff 0x442393c12107c5 0x63a394c18f012a 0xda395c19300ca) (w 0x144c1e2472d81ee 0x1cbe23e83808a27 0x1cc61458707051d 0x1a4223ec47d0705))))) (q (q (q (q (w 0x5640d1407980f2 0x652399c11f0d23 0x1b2c147473582d2 0x1a560ed86950e6f) (w 0x78a39cc0610171 0x1cee148828d03de 0x175223bc10908ed 0xcf419d45d58ca6)) (q (w 0x7e40f8828e8e7b 0xcb423084548e7f 0x5740bf44618606 0x181a3a0c3c90d5e) (w 0x1cfc192460787b2 0x1d0e1d0838e864b 0x1d1603d80770c29 0x1144133826f057d))) (q (q (w 0x24008808288a3 0x5ac03d87388107 0xd3c1f1474782de 0x1d260f881e4869f) (w 0x19820f2c1ef03c9 0x28a024c049009a 0xe0a026c08f00d6 0xe84361466185c6)) (q (w 0xcec0c3814e8e97 0xf741ef822902b2 0x61c19d414f8692 0xace1ee83df0566) (w 0xafa15ac3db0569 0xccc15a83e10312 0xf1c19c82b30662 0x72c14d81f9091a)))) (q (q (q (w 0xe3c034814f036a 0x53e38e83a10722 0x32c062817f0ba9 0xf7a0a7c3b7029e) (w 0xbd423a834b033e 0x1abc1e2833902ae 0x6d4034814f0792 0x53e1d08391071e)) (q (w 0xf2214dc24306e5 0xace1c886af0d3e 0x14ca15ac0990325 0x102a198c51b0d66) (w 0x1022199c0ff0766 0xce62e98013001a 0x1584009800d09f9 0xece04c81948693))) (q (q (w 0x38e096836301c5 0x64a1edc0170691 0x9cc33f45d5812a 0xba2139c19b0592) (w 0x2a2174c39106f2 0x1940b8469f8122 0x1d360ae818e8e3b 0x11223a7c18b0151)) (q (w 0x67c0a846058c0a 0x19de33b82588ea3 0x1d3233dc67b07b9 0x3b4096474d82ae) (w 0x19dc173475381e2 0x19de14f818485cf 0x5c406e836503c5 0xa4414681ef00ca))))))) (q (q (q (q (q (q (w 0x1d5603f863100ce 0x5c43aa830d0d45 0x18c4033829100ca 0xc41c8430d80fe) (w 0x19dc3aac15f0d47 0x1b8c32082d68eaf 0x19043aa81848c83 0x70c0f6873f04d2)) (q (w 0x18dc14781e30382 0x37439d80ed0022 0x25c03f81630a3a 0x1d5c1344641861a) (w 0x18dc39d864104da 0x1fc18680970022 0x58c28e80dd01da 0x15b2320c51d06ca))) (q (q (w 0x47c09083df04e6 0x15741a485650ace 0x4bc39d838b09c2 0x4b41b1835906ca) (w 0x55c28e875306be 0x25c32081710a06 0x5cc18680110086 0x180c180427380fe)) (q (w 0x9cc30543018892 0x36c0ab817084e7 0x44a186c51d030a 0x3b428e812d06be) (w 0x44e00480c101e2 0x9cc089807f0619 0xb4150872c8227 0xf0c1c742a1851e)))) (q (q (q (w 0x97404f430d851a 0x140c0548031061a 0x2c089851d01b6 0x1fc31b82730012) (w 0x44e1018234813f 0x63204fc09f0a71 0x1d4c0bf815702ba 0x29c00d810904e7)) (q (w 0x6e04f807d00fe 0xc36345802b0e6d 0xa340eb86eb04d1 0x61425a86770542) (w 0x62c3a9836306b2 0x36c263817102ae 0x25404c84a90c62 0x6e04f801b0152))) (q (q (w 0x85616086b10429 0x6c150c0910cd9 0x1e405b401b813e 0x42404c86790e12) (w 0x1c2433680b680f3 0x18c2160c09f0212 0x6429e834980fe 0x27c08487090582)) (q (w 0x24431887228583 0x11242188234896b 0x80c2a682b10486 0x14fc1ac8251039a) (w 0xa7c1b2828d051e 0x6c0c0854b0a86 0x6e04f80790216 0x6c03cc0db02e1))))) (q (q (q (q (w 0x29c0468109096a 0x6e04f82c10316 0xa3c01681fb0e59 0x25430582728217) (w 0x1d4c3a6817e83f7 0x9a2139c09f0036 0x75c14683270df2 0x19dc0c2836306b2)) (q (w 0x1d4c04c81490216 0x1c2403c80db0e9a 0x7ec139807f0c62 0x4b200dc09f0036) (w 0xa8400d41fb81b6 0xa7c147401b813e 0x25404886310056 0x58c3a68195030a))) (q (q (w 0x146c03f809f01da 0x1b6404f42738036 0x6c28d807f02e2 0x26430882688543) (w 0x146c03f84c70c02 0x149c1de85328583 0xd441f085350a6e 0xa341f6829305b2)) (q (w 0x76c0eb81dd0582 0x25404c86310216 0x131c31b81730c16 0x5c40ab809f0c02) (w 0xa8400d851b00fe 0x1a2c0b8410b84e6 0x182c04a818b0c62 0x76e03f869f00fe)))) (q (q (q (w 0x6c28d807f0d3d 0x182c28d41dd813e 0xcdc1c842738036 0x614063815f0222) (w 0x95c08384248543 0x9a4150817b0cce 0x3b4015828f04da 0x62c318817101be)) (q (w 0x77413980950132 0x146c03f810b03b6 0x2a200dc01b013e 0xe841ef409f8e72) (w 0x76e17185488217 0x12ba0eec22f0669 0x7741f0422f872e 0x35409641dd87be))) (q (q (w 0xf240fc80ee84e7 0x70c38240ef878e 0x9d6077825b04ea 0xdf2150c31306dd) (w 0x80c15742c1863e 0xdbe39782fc86a3 0xf8a1dec40d07c9 0x94c37043e58586)) (q (w 0x15ac14b84c2881b 0x154414b84c0895f 0x12f414b841e8c83 0x1ec06d802c8ccf) (w 0x1bae05a87468db3 0xe2c37cc06902a5 0xcfc1e8470582b6 0x1cde0ad816a8e5f)))))) (q (q (q (q (q (w 0xaea318c6310c29 0xe1a15dc2cd0416 0x1d5612986d70d9a 0x182c04a80910c61) (w 0x1dc32a463180fe 0xb8c30282b08cab 0xd7c2c246058406 0x101c12981cf0c0a)) (q (w 0x1c8c35980dd0b16 0x18540da83650ae2 0x24425a80b50176 0x33c04680950c66) (w 0x14fa3abc0a9096b 0x42439c475986ca 0x9923adc1910326 0x6dc0184265836e))) (q (q (w 0x1c1e0da87068063 0x181a143c2870925 0x1fc3a2449384ee 0x11d600b84748c0f) (w 0x1ae203cc08100f1 0x193c37e46b98c42 0x7260e486a88dfb 0x3ba199c0af0665)) (q (w 0x188424e40ef8ca6 0x11d60668474893b 0x85a23bc01108ed 0xf6a10bc045056e) (w 0xbac1c842b78ac2 0x36c28142eb86f2 0x1aa61ac854c87b7 0x147235ac0770d69)))) (q (q (q (w 0x1940a9474586b2 0x1d760f1828e82a7 0xe523afc0dd01dd 0x52c0b8476180ce) (w 0x56c0a9476380ee 0xa020a9c0a902da 0x196e0e783130cb6 0x70c0e3826f0d91)) (q (w 0x1d9620180d08d93 0xf1a3b3c30b0721 0x36c05a47698632 0x6841f0476b8e8e) (w 0x1c7638e80a88343 0x18da3b6c0770252 0x1dbe00786150c0e 0x5b23b8c2030659))) (q (q (w 0x17c0c847738036 0xba60a482e88eeb 0xb423bbc2530701 0x63a3bcc34d05ce) (w 0x2ea3bdc12d02c6 0xbcc0068013002e 0x1dfe09f84748efb 0x96a3c0c0170169)) (q (w 0x90c2cf478384e2 0x19042a047858976 0xeee18983ba8c83 0x28c035806d0091) (w 0x9741c74049814a 0x19fc2378684814b 0xcee2fc833a88df 0x5b22fcc149031d))))) (q (q (q (q (w 0x1e1e0a4849f004e 0x9c06b877f02d9 0xb9e17383de804f 0xa4431b81ef0d19) (w 0x1b5412c41ef851a 0x57c146c1dd05ce 0x196632c83828c6f 0x1a360fa81f30795)) (q (w 0x96a36ac6cd0709 0xbfa3c4c149027e 0x484173447d88fa 0x2f43b2478b851a) (w 0xc1612983048ecb 0x1b5a06ec0dd02d5 0x3643bf478d8c4a 0xf4a3c7c16d02de))) (q (q (w 0xf2a117c2ad045e 0x1df23c8c3c70dee 0x1b423c9c17b02fa 0x96e37b825b04e2) (w 0x1b0a3cac19d0321 0x1ec25e46f58dea 0x3405b479780ee 0x3b40668799802e)) (q (w 0x1e6e0b8816d02ba 0x5c009800d0a09 0xb8c18245978b2e 0x13e618884f8860b) (w 0x101a3cec3a1078d 0x17240098017001a 0xce600b83388f3f 0x17e20a2c1450751)))) (q (q (q (w 0x1dc3b547a1820e 0xbe417a83c48f47 0x6d40df86fc85eb 0x5241c947a5836e) (w 0xc419b81108727 0x1a660638698866f 0x2c20ddc2410375 0x36c3ab4241877a)) (q (w 0x1e9e099829a877b 0xde61ca8379044d 0x8be3148445045d 0xc3a3d4c3a107c1) (w 0xf7a3d5c35b04ca 0xe1a3d6c15f02ba 0x7e41e447af85c6 0xeb628b83ad064e))) (q (q (w 0x5aa0a1c1430751 0x1bfa1d4c15902ba 0x12940ca451781a6 0x6b414144a58322) (w 0x66c27347b18352 0x9de13b878889cf 0x13023d9c4930791 0x4c3cc470d8e1a)) (q (w 0xe842464799819a 0xce62e98338891b 0x13ce279819b0bdd 0x1e5218cc3190795) (w 0xf222f7c0130efe 0x67c3d047b58756 0x1e263c483c88f43 0x103a3dbc1cf0605))))))))) (q (q (q (q (q (q (q (q (w 0x5e009800d002e 0x19923dcc22907c5 0x110a332c1cf05c6 0x18641e746e98dd2) (w 0x159c1dd856a879f 0x173c00b43bb8ac6 0x1b9e0bd86e6802f 0x1cea3ddc4750c71)) (q (w 0x1ef60b782910056 0x4c066800d0f01 0x18ac143838e819b 0xe8407747818742) (w 0xa414481e08f7f 0x194c13a86fe8053 0x1bfe33f85be8513 0x1bae37580df0e8d))) (q (q (w 0x1dca10bc229042d 0x1d6428d477380fe 0x1dbe00a876e8eb3 0x1dd2318c2790c61) (w 0x4fc37a406180c2 0x143e169850e8deb 0x1de22fec1c50bf9 0x9b43644775818e)) (q (w 0xfee05783fa8d93 0x9d23bcc11b0f35 0x643b742758ca6 0xe9e1d3850e8edf) (w 0x2da0f9c1f30bf9 0x2a4287c07b00ee 0x9bc0e384988bfb 0x18c224cc21504ce)))) (q (q (q (w 0xc3603f8099061a 0x1ef23cdc2e3080d 0x1d5237cc16d0df2 0xd7410947bd85c6) (w 0x12bc2ad47c18676 0x157416484e0895f 0x1b5c0e785ba8f87 0x1ec42b947c58502)) (q (w 0x16b414b84d28f8f 0xa8423883b88f93 0x1e00384108543 0xee62d5829709a1) (w 0x6c0b780db0c61 0x30c28b441180fe 0x88611081ca8187 0x18c228bc2cf0571))) (q (q (w 0x1f2e03f816f01be 0xbac24f812b0d81 0x52401886a305d2 0x187c263412b8f4a) (w 0x83c1b342e98292 0x187c30042eb8422 0xde41ec82be8c3f 0x65421280470d86)) (q (w 0x17ba3d2c6c50322 0x1e923e6c193033e 0x4142f747a58292 0x443d245ef8f9a) (w 0x6440a380b68f4b 0x24420947cd8326 0x24420747cf812a 0x5a409647d1812a))))) (q (q (q (q (w 0x24404a841e8fa7 0x1f5e0e7859e8fab 0x9a40e1826d0eb9 0x187e0a3861e8ebb) (w 0x17723d7c2530f5d 0x1f5e36b82810fae 0x114239dc75d0e75 0xad43e680470022)) (q (w 0x1c2c3e646798cf2 0x4410884508e17 0x1a603486ec8423 0x1d82376c15b0e41) (w 0x19ec0d0472180ca 0x1d7603d80a88343 0x2a234ac00b0d29 0x4240ca4761812e))) (q (q (w 0x52c12f83948f9b 0x1f661ae84248297 0x11423edc3470419 0x7f2228c011013a) (w 0x82c15c40338066 0x6d40d8828a8573 0x7ce0f9824e8363 0x1ae221bc097086d)) (q (w 0x83c22842b98572 0x1ae6099846e841f 0x159a3eec19b0cfd 0x1f7e25585590f4e) (w 0x14fc25487a70a99 0x159c3ee856c8fc3 0x1ea23f1c4e10aca 0x1ae23a0c3a10e82)))) (q (q (q (w 0xd442e246b98336 0x16f23f2c5e90b46 0x11143f282ad0dfe 0xc8436f46ff8c52) (w 0x88632782208fcb 0xf3e19f83cf06a1 0xd42327c2f50d41 0x110a30cc67f0c32)) (q (w 0x20427f46a18406 0xe440b282b289ff 0x186c18d873f084a 0xe841e282f50c56) (w 0x5fc19787ac8567 0xcbe39f807f029e 0x7041c782210849 0xa7430d42218386))) (q (q (w 0x182a30ec61d0723 0x52421647e7811a 0x10941ac851b0d86 0x382216c74506aa) (w 0x9bc23547e986b2 0x10b616c8497085a 0x117c37e82e10d41 0x1f8c1fa849504a2)) (q (w 0x15b427085670336 0x382235c5590aca 0x1532350c49706c6 0x1d642a5855307ea) (w 0xd9c09582c30e26 0x1a8421286fd04a2 0xb0c216846b05ae 0x10b627385a285af)))))) (q (q (q (q (q (w 0xa6414583090db9 0x125c16b826f04c2 0x9be1af851c84c3 0xa2e24b835f01c1) (w 0x4ac2a1426184c2 0x9842ae849701c2 0x4ae24b87e881c3 0x12ac130c2430d71)) (q (w 0x15b427082998ace 0xf4a16bc5590aca 0x152c2a983cf09e6 0x78c24a80790eb2) (w 0x29c156828f0c2e 0xe5c16b84a5011a 0xfb4128829f0c9e 0x193c1c583a506ce))) (q (q (w 0x12ca053c3ed053e 0x13ac2de85bf04c2 0x1a8405385950b8a 0x4ac07084970586) (w 0x182426d40a78516 0x37c04084c681c3 0x19fa095c6310103 0x1b4430441e38cae)) (q (w 0x3640b5428b872a 0x2da16bc1490f26 0xf12184c1950212 0xcbe31586ad065e) (w 0x146a1c5c3590a35 0x2543ad43a586c6 0xe3c368828b075e 0x944125428b83de)))) (q (q (q (w 0x1534189828b0fc2 0x80c16c85510a8e 0x152c2a1851b0a92 0x14fc1c583a5084a) (w 0x14e405382c305aa 0x92c1af851a8497 0xa2e14f82b28497 0x92a159c77d0f75)) (q (w 0x186a145c0a70516 0xbcc1d0829f065e 0x29c125828b029e 0x158c18987de829f) (w 0x1d142b3851d06c6 0x944155844907e2 0x15942b582030442 0xd8c28e42218ab2))) (q (q (w 0x185c3f383508497 0xe5c12583bb0912 0x15ac26181790442 0x186c3a285590aca) (w 0x29c2b082c30c3a 0x1c42110c55d029e 0xe4434185f909fe 0x1b0c17c83af0c36)) (q (w 0x4ac212414b8296 0x8840a780a70296 0x1a0c02185f88257 0x4ae137812a8087) (w 0x186c1c884ff0c61 0x4ac053814b05e6 0x115c30d412b829e 0x53c2b083a10c3a))))) (q (q (q (q (w 0x1df20a5c0a70256 0x10c0ce819f05ae 0x97c3a580810176 0x5b2040c3a10726) (w 0x1e843c9862b050e 0x5241c98081084a 0x4ac0a583a10e96 0x13ea040c0a7029e)) (q (w 0x3c00a80190d66 0x2042ab81b7036a 0x29e12882828103 0x1fc03d81e70065) (w 0x4ae3d982de8067 0xf220a5c15f02fd 0xc3a0a7c17b0e6e 0x5fe18e860d03c2))) (q (q (w 0x42404e87350259 0x88639f832683c3 0x8d2137c0950e29 0x1e1c186428b8d8e) (w 0xc3e128839285af 0x17e0a3805f0329 0x852197c2cf0949 0x4b204dc09b00c6)) (q (w 0xac21c5c1690e66 0x11ba1c8c387048a 0x51c05a43af8592 0x2d60b7816d01b6) (w 0x1bba1ddc6030da5 0x1e940d142a7854e 0x111415543cf8d06 0x1f6c15c43ed8872)))) (q (q (q (w 0xf3a22bc1a3059e 0x902235c4250dea 0x9061c3838102aa 0xb3c35583470cd1) (w 0xe661cc869c88df 0x85e11e835d042d 0x146c16bc2d702dd 0x1f4048801b06ca)) (q (w 0x45c0aa83fa892b 0x1f404882d6892f 0x1b4c217811285af 0x304071442f8486) (w 0x18aa071c6910e66 0xac2115c7810456 0x1b3414144e784a6 0x84e114821289e7))) (q (q (w 0x4de1b28357026d 0x1e62114c3ab0789 0xf240ae86af0236 0x95612a82b08a7f) (w 0x446088804708a1 0x127226dc09909b5 0x1741994547859e 0x1d5419681170042)) (q (w 0x73c21383030076 0x180c2c385db05c6 0x1114158843d0ce6 0x80c129827f0872) (w 0xee38184588043 0xab202ec1b10ae9 0x4ec0468385048a 0x43e088810e84ff))))))) (q (q (q (q (q (q (w 0xa0a088c0950bdd 0x1ec28145a384a6 0xd6429146098016 0xb24117460d86ae) (w 0xd3e0cf834e845f 0x185e0b7865d0795 0x52e1e2814b0795 0xb7c1f083ab048d)) (q (w 0x1da437b83188c3b 0x197c1a284908633 0x6421a2c7ad0e9a 0x19c42a444918e52) (w 0xb640fe46318aa2 0x12232bc2db0c36 0xb240cd81a502ee 0x2a406d87d082ef))) (q (q (w 0x197409c80168cbb 0x80c01d413982ba 0x1d4c0c387788077 0x5bc31a85cf0272) (w 0xb8c1c841398cba 0x176c04685e30406 0xd8c054835f0b3a 0x16fc129813b06ca)) (q (w 0x10442d78139056a 0x5c432e84c70bd6 0x1d3c0b841398cba 0x1f3209cc65d0272) (w 0x1dc03d840f0fa2 0x4e40b283918272 0x11441058456881f 0x8408f85bf0cbb)))) (q (q (q (w 0x13542d78297025a 0x16742f1807f0e8e 0x16241b2836306be 0x17c2f6840f00e2) (w 0x17ac09c8169027e 0x1daa010c3910292 0x162402f80210baa 0x143a010c40f0272)) (q (w 0x4e42c480210212 0x4e42c487a28043 0x5843af4391881e 0x34c0c685ef04ea) (w 0x103c09c85cf02d2 0x243e886a50042 0x6361c8810906c6 0x124c3aa82b90b7d))) (q (q (w 0xf2c1e38293068e 0x64c08f801701ea 0x4fc2f1836505c6 0x5ac1af812d0276) (w 0xd8c2f585db031a 0x1fc3e885af0d4a 0x84207813900e2 0xe4408480110012)) (q (w 0x1b6c12983ec802f 0x6bc19485828043 0x1143a3418d8356 0x1752022c19302a2) (w 0x7e43c44275821a 0x5243c883270386 0x5941ac8363027e 0xd8c3cd842083f3))))) (q (q (q (q (w 0x51c326439186be 0x94c279838687db 0x101c0e787170a16 0x1c409d83630722) (w 0x181c05c81b3036a 0x51c20483650a0a 0x164a0d9c3ed0292 0x167c2cd85990f5e)) (q (w 0x9b41e443918b2a 0x168a136c78304ce 0xd3c11b43ed839e 0xc7418d800d0c36) (w 0xd3a207c00f0f56 0x1ec0d9434f85aa 0x170433085bc8367 0x14b43de85268927))) (q (q (w 0x135629985250a5e 0xa4c00a81cb0576 0x254038813b0546 0xd6418f814704da) (w 0x1e440d9835300fe 0x59409f83190ca6 0xddc16f42bb8292 0x1e4415d83c904ee)) (q (w 0x9de0b2813f0292 0x1eac1a9866909a9 0x64c35383570052 0xa6149807f00e2) (w 0x4341aa867909a9 0xa4c1a38029030e 0x30419087e5078e 0x1fc04a82770222)))) (q (q (q (w 0x52409d865306b2 0x5a40b28071028e 0x112014c1b30012 0x11611e80470256) (w 0x524038836509a9 0x112095c07f0276 0xf2c1238749002a 0x4ac149852b0c22)) (q (w 0x240b2813f0292 0x6cc1b2807f002a 0x1e9a022c36102d2 0x12dc36b812b8d02) (w 0x9de2ee85bb0b32 0x1e9c17e82e30971 0x73c21e83f10c06 0x1ef42cd42bb8f8a))) (q (q (w 0x1f5a15dc2bb0b2a 0x167c2e084bb0256 0x1e9a095c2770576 0x164c25882e30cb2) (w 0x4ac2d885ad0b56 0x5d41a083fa8633 0x19cc0d283710ee2 0x121424083f307e2)) (q (w 0x12c417182430706 0x16b42d585930b4a 0x124a0bac4cb0b62 0x1652190c38504a6) (w 0x120c21f87d70f8a 0x189c21143418642 0x167c2e087850fae 0x1b5a1a0c3410bca)))))) (q (q (q (q (q (w 0x17742dd86470daa 0xc6417781750682 0x4bc00b870b032e 0xd407280fb06ce) (w 0xa941cb81110f56 0xf1c3c886170526 0xe400a80090796 0x1b3a01ac653012a)) (q (w 0xa4c23683c908fe 0x12dc32382770f4e 0x3962ed85dd0b32 0x4b407a811103f1) (w 0x194c0d981690212 0x1e9c29140f582ca 0x12041f880f5094e 0xd418883970642))) (q (q (w 0x6cc014807f008a 0x4fc038816502d2 0x4aa0bac1490276 0x3940ba83c90526) (w 0x5a403f80350622 0xa402281b3027e 0x4ec0a4807102ca 0x4ac00b85308257)) (q (w 0x10ac211412b8052 0x17ac25d87850f4e 0x4ac2f2859f0b82 0x11401a831101ca) (w 0x5a40d9802900fe 0x52409f807102ca 0x90c1d740e58276 0x14bc293853709ba)))) (q (q (q (w 0x14c429185f5094e 0x11d40828193032e 0x3940bf83630222 0x194c04a82650012) (w 0x6cc014807f008a 0x52409f816502d2 0x39407a852481cb 0x52409d8045006a)) (q (w 0x5a40b28071027e 0xd60d9807f0052 0x198c1b984f90709 0xa0c21e843907e2) (w 0x90c1ad852d039e 0x148c12985f5094e 0x14cc292852706ba 0x4ec01a835f0a62))) (q (q (w 0xa40b280710292 0x1a24334403580fe 0x4443c8826d0636 0x51c32982eb02fe) (w 0x240b48165027e 0x8441328029002a 0x1fc1078451012a 0x1160d980350292)) (q (w 0x1140f0811f08ad 0x19e4228820f0416 0x1fc04a80350422 0x2409f81470292) (w 0x9a2014c0290366 0x414093403584e2 0x39615187b4808b 0x3d6076865f0f31))))) (q (q (q (q (w 0x95a095c2cb0151 0x6740cf8189071a 0x74c10b41758a3a 0x4741a783e3027a) (w 0x91c28e818f0922 0x5fe29585210c22 0x9641e1868f02dd 0xb0c0ff83e105be)) (q (w 0x120c22582ad0562 0x5fc09d813f070e 0x5d41ae852f05c6 0x193424a852504a6) (w 0x25404885270596 0x91c299808d0132 0x14b429585210c22 0x13520bac51d06c2))) (q (q (w 0x14d41ae817f852e 0x1c4014852508de 0x4ec0a380a90c16 0x14741b084bf0322) (w 0x83c0bf41b382ea 0xb2c292835d0a6a 0x2a430580710052 0x5fe1b0851d0276)) (q (w 0x1b7c21e83bb0a69 0xb8c12985310506 0xd5c0e6874903ca 0x83c11e852f0a4e) (w 0x1ec165804706ba 0x14cc28e80a900e2 0x65429283610a5a 0x67c12b817f0ee6)))) (q (q (q (w 0x91c0ba81b3033a 0x14ac2918611097e 0xf3a0bac51d0a42 0x46c05482cb06c2) (w 0x5243b987950d4a 0x5d4291851d0d06 0x6ce06f87d882ff 0xde4165864d098e)) (q (w 0x5fc04c80950122 0x14740ba81490ee6 0x6cc1bc41758a46 0x5fe0a484c70ee6) (w 0xb8c17f80e90481 0x1340d2835d0a5e 0x5ec12b8649022a 0x33c25f83990a6a))) (q (q (w 0x5b40b8817301da 0xb24294851b09ee 0x13612984dd0a6e 0x4ec1c382e30d75) (w 0x180c20e8183009a 0x112422383f307f2 0x149412982ad089a 0x14cc29b82c90d2a)) (q (w 0x193426e817f0a5a 0x24429380950596 0x147428d808d0132 0x3bc0b5404d86c2) (w 0xa41ab836102e6 0x87c1cb8535005e 0xaac1e9866b07aa 0x10e41f584450c52)))))))) (q (q (q (q (q (q (q (w 0x147427b86d70882 0x94c03885290a3e 0x58429f40e98592 0xa40c88195094a) (w 0x3a414982970a6a 0x149c25384dd0c92 0x14ac28e837f041e 0x1fc29284bf0a6e)) (q (w 0xe628d82cb0072 0x1b1408d836108d5 0xe429986a50d06 0x146c28e807f0596) (w 0x148c0ba804d0152 0x4c40bb40398a36 0x1a5c1e540498092 0x3a61b28038809b))) (q (q (w 0x69415683e50859 0x165c1f9844b0242 0x1d4c2428483025e 0x62412983910ef6) (w 0x167c09d818b027e 0x141406d84c702e2 0x23404c80910b2a 0xd8c05a81730152)) (q (w 0x10442c9857106be 0x3a43ac80390ab2 0x2d607485590c6a 0xa5c189865d0575) (w 0x47c09d80290b42 0x1c2c0ca859d0752 0x15c41af812d06b2 0x132403884110b26)))) (q (q (q (w 0x166404a86a50b3e 0x14142ac810906c6 0x1d6405a807b00ee 0x42439a80e90072) (w 0x1ec03b8505012a 0x1d640748559016a 0xa40b740b58072 0x17c08d806081d3)) (q (w 0x5d63be862c8263 0x524352811b01ea 0x1aca0bbc15d01da 0x2de05b80bb036a) (w 0x1aca030c5f900c2 0x17c0318131066e 0x5dc341405f8022 0x4c60a4816d02e2))) (q (q (w 0x1c84018830b05d1 0x2c02f81710262 0x18742a3405f8292 0x1d420bbc2cf0d2e) (w 0x2643ae417f818e 0x8341c481948367 0xaf415f844f008e 0x5aa0e9c09d059e)) (q (w 0x7860be80e981d2 0x5d43cc40d781ae 0x7960e383a682eb 0x14720fcc4a10a39) (w 0xb3421b420b8662 0x1860218060841f 0x187a0d8c1b10e61 0x191415c42178016))))) (q (q (q (q (w 0x84604c8210843f 0x26a114c2a30451 0xbd428940118022 0x8f632d80b48137) (w 0x2d2120c0c70689 0x5ec1d642478c0a 0x9b6048830c84cb 0x1df213bc31d0849)) (q (w 0x1f320cec19f033a 0xb141ff42a3813a 0x2041ee42a5858e 0xae617c82f70ba6) (w 0x15aa15dc6ed08e9 0xe52166c4c302f2 0x11d212fc25f029a 0x18e43d486fb024a))) (q (q (w 0x1ea409286fa85d7 0x13840cd856c824b 0xbfe27f80be85df 0x10f2186c1630059) (w 0x1e1c17443198776 0x7d41bd832685d3 0xc7608f872683eb 0x3a2198c11f0de5)) (q (w 0xf042ab817f060e 0x47c08581190662 0xb5409080c90396 0xc1e18d831d05a6) (w 0x160419383050c19 0x15e42c5858500ba 0x12da193c311037a 0xfc42ed812f0536)))) (q (q (q (w 0x80c18282ab0892 0x186c18f8311016a 0xb0c1678307064e 0x42c064831d0182) (w 0xa6e129811f0242 0xf0404a876b0a5d 0x15941ef872b0326 0x64c2b243058a96)) (q (w 0xa6c182431f811a 0x42c18383270232 0xb0c167811f0242 0x124a14dc31d0182) (w 0xe5c09d84550cc6 0x73c1ef818f05fa 0x16ec17180b50aba 0xb3c08c829b0b7a))) (q (q (w 0x42c18e83070622 0xc0214dc11f0242 0x2340748351019e 0xf7c0c981510782) (w 0xc4405a8569039e 0x17042f285dd0216 0xc1c08c80c70536 0xb3c08f81210216)) (q (w 0x16c20a8c31d0586 0x33c23e429b87de 0xf040c780e90276 0x15041ef82e3072e) (w 0xc442ad85ab0b5a 0x7c40a8829b07de 0x30418383270c36 0xb4c16181190192)))))) (q (q (q (q (q (w 0xb3c08f81210216 0x9d428e4151863a 0x4640a8835f0f82 0x47c090810b05aa) (w 0x17920a8c31d059e 0x7c60ff82030676 0x8d41ac87850271 0xabc22484310416)) (q (w 0x64c0c7808d02ca 0x7c411983cb0a9e 0x17742b480b5039e 0x170416181190246) (w 0x47c090810b059e 0x2fa0f8c31d02a2 0x1eac0ec820b8222 0x153c395818f02c6))) (q (q (w 0x162c08c80c90182 0x15a408f81210216 0x162c30d81f10796 0x42c0a8831d0192) (w 0x1d920f8c11f0242 0x1e9c181819901ce 0xfcc1f88603034a 0x73c17184850902)) (q (w 0x4d409c85bb0642 0xcec29385bd06c6 0x4dc25985950426 0x5940888633003a) (w 0x15740c9818f0276 0x30409785090b6e 0xb3c08c81150192 0x42c18e83c5072e)))) (q (q (q (w 0xf2c0b9811f0242 0xb8c2b2413582a2 0x4e61af81378ac6 0x4ec0c7851d06c6) (w 0xc7a0ccc3850702 0xaac0ff82030676 0x60c0cc4213855a 0x42c05a8213088e)) (q (w 0x46409a82530333 0xc741e283970586 0x4d60a8811f0242 0x64c0c7825304fd) (w 0x46409a84e109d6 0xf141cb82cf0586 0x4d608f831d02a2 0x484085811902fd))) (q (q (w 0x7c409a8539023e 0x48408582d304c6 0x4d618e82cf023e 0xb8c1a882450705) (w 0xd8c1af85ab0b5a 0x23409d80b50a4a 0x16942d88193031e 0xb0c08c81350ab6)) (q (w 0xf141cb82cf0216 0xc74090811f02a2 0x1cec3b682388233 0x75c0a5803303de) (w 0x186c0f681d503a2 0x46413c805d07de 0x324060810b02a2 0xb54169811f0242))))) (q (q (q (q (w 0x1b4a019c31d059e 0x186a02ec1cf05c6 0x1aba08cc4ed09ca 0x96410641358742) (w 0x14020a5c1c10386 0xc3405f41518486 0x6f434681ed03ee 0x193205fc2df049e)) (q (w 0x162c01d858106c6 0x3c2bc85750b0a 0x8cc05f82930d2e 0xd435b8111016a) (w 0x19ec1a780c90182 0xa4395834d0a32 0x67c1f1811d031e 0x8dc34b82fe806b))) (q (q (w 0xd4310809d02ee 0x19ec1a780c90756 0x64c395834d0a32 0xd60cf83e3023a) (w 0x30410581fb0279 0x1cac090834f0192 0xd3428c814b023a 0x9640df819f07c6)) (q (w 0xd6063867b006a 0x3a204ec2330169 0x1a5c1e1800f0ca2 0x1f0205fc0c90182) (w 0xd3c1a5810704ea 0x52e01a82cf033e 0x10434b80330089 0x67c1a780c9002a)))) (q (q (q (w 0x4a41e180e88083 0x10402881270066 0xf7c1b381010326 0x67c1a780c705ce) (w 0x5ba020c09d0296 0x1f4c3bd8045877a 0x48408e818f06ce 0x2740a5819f0082)) (q (w 0x14634984188083 0x19340b8802303f9 0xb6c048818b039a 0x112421880a9046a) (w 0x66410182430556 0xb2c298852f094e 0x67c06082530222 0x52c05a83630586))) (q (q (w 0xd3c34b83d7072e 0x32430d80410636 0xd416980c704b2 0x8e02083630a4a) (w 0x58c0ec840f0d31 0x1cac08886eb0172 0x31c0118613031e 0x52c020819f0182)) (q (w 0x14cc01a80c90c36 0xb3c293804106c6 0x8e01a804106c6 0x3c00a80190c99) (w 0x1041b180230033 0x27613c876e8047 0x8c04e80510c35 0xb3c1a780c90082))))))) (q (q (q (q (q (w 0x9341604023806a 0xcc00c82d30c36 0xb441aa8359017e 0xd40118775069a) (w 0x660cf834f0192 0x2dc08586990f0d 0x17e4021805f023a 0xca200cc19f0032)) (q (w 0xaca011c21b0446 0x18ac09a82f502ba 0x76c2a540358f52 0x14622e83168083) (w 0x69201ac1250069 0x77425b81970266 0x106c0bc869d072e 0x101a02fc369091e))) (q (q (w 0x2762b186350d3e 0x134402f83590bb5 0x2a404682b10896 0x16ac06d84c70c8e) (w 0x6cc2dd82030822 0x2741af85d9016a 0x15242b180190a5a 0x5f43bf817080bf)) (q (w 0x6402f85df01d2 0x27406d85630b92 0x12202fc5490a5a 0x1782024c2c90336) (w 0xfcc1fc804900be 0x23410182b1089a 0x2a42dd86470bb2 0x36c0d984c706be)))) (q (q (q (w 0x12dc277809d003a 0x2d4286857f0b8e 0x14b426884110b56 0xbf2024c5490ac6) (w 0x169a02fc32906d6 0xbb42db85d10eee 0x16c003409d85e2 0x105205cc15500b7)) (q (w 0x2c1ed40bf8f1a 0x19c03181308217 0x19e0a486b306f2 0x4760cb804305dd) (w 0x48603b807b0825 0x18404a83a90949 0x524263807b0596 0xc3c35f41258a3a))) (q (q (w 0x1a9425280fd02c2 0x80c0a48043012a 0x2440704127816a 0x49406f81270c9a) (w 0x14cc16482e50a5e 0xb841b184dd0a3a 0x3861d283cd036e 0x14cc0a4877300cd)) (q (w 0x3841b181258a3a 0x14c2070c2a9074a 0xd6c1aa852f07ea 0x192405a852504a6) (w 0x3841b184dd0592 0x6c3e540e1879a 0xe941b1851d01c2 0x49e1af856481c3))))) (q (q (q (q (w 0x5a094c66f0dc1 0x66c16483f506b2 0x36c25a4135816a 0x73c206414b82e2) (w 0x1024129813482bb 0x181c1af80670842 0x1dc20882a90a2a 0xe2c0ca413580f6)) (q (w 0x5408480950e16 0x4d4090417780f6 0xaaa090c3cd02ee 0x94c10184830896) (w 0x185420484210f5e 0x4d609d8147080e 0x12940c880cb0ef1 0x4c41af8135032a))) (q (q (w 0x52a0bbc411016a 0x12d4263835f026a 0x104407080b502ee 0x4d61648121079a) (w 0x179420b82530dfd 0x5cc30c81a50b5a 0x4bc1ac816f002e 0x2340a5818b025a)) (q (w 0x104405a82330552 0x36c263819b0592 0xf34090813506be 0x16a09ac1210152) (w 0xe041c3803d073a 0x10ec0c187710506 0xac422484470ce6 0x13c4129820305c6)))) (q (q (q (w 0x36c263835f09ea 0x2a404687cf003a 0x136427184e9039e 0x48431a813509de) (w 0x16e07080b50822 0x1aa405a82610951 0x137c164835f0a96 0xd6414c405b80b6)) (q (w 0xaa43e184e1016a 0x16e02d812700b6 0x10ec05180850505 0xab4226844707f2) (w 0xf52042c2530c7e 0x14bc314810d0e7a 0xa0c0ff82030872 0x14940e782530252))) (q (q (w 0x2d403887010596 0x192428e852d0a36 0x16c26e82c9079a 0x2a4070837f0246) (w 0x1094086850e8147 0x14cc09286a50262 0x43628e85210a36 0x16c07082a90146)) (q (w 0x149422a87b68147 0xb843b9822f019e 0x14cc09286e5098e 0x38429680b50552) (w 0xb2c046864909ba 0xf3428e80a3012a 0x90c05b0a36 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19949194714727321077628934),(6,1026919682631073927),(8,8634062628076712550547),(9,1026919682631073931),(11,1080966727188471920),(12,139100771770541),(13,1761465),(16,34760011924706101771714630),(17,1630361895557537869),(19,68915671629080378624761991),(20,1121499123834839191),(23,3122240455364105195389349438561857214248787978),(24,1859759),(25,1139547609419358381),(26,1139547611231650008),(28,1425486),(29,371416772350995155627658633295),(32,1053968768856645731),(33,1094478076094898315),(34,842274297670394006),(36,15436267622),(38,9187523509178924023992),(40,15053083657681976754216),(45,11745075291),(46,886401642377635721902182555727),(47,7343118675746135497015423893323846),(48,8965964399369407094918),(51,8966135553199758074039),(52,116010826260627),(60,968374537145409671),(64,1094496220117393614),(65,117659959222411),(66,2332704912893443053711115734433817),(77,9298280542513307295960),(78,1666464917665529957),(79,873796744336457862),(81,10335789147),(82,1099011914909573335),(83,1540347076876484630),(85,80273610948643),(88,168228769128466),(90,78),(91,73449143448125039587704966),(92,35363515423647907258122246),(93,124804368777350),(94,14499591230488700059682),(95,11843327659312365101078),(97,8929061902373466005673),(102,1026919682631073959),(104,161630893957126),(107,1121499123834757255),(110,1040432681274720431),(112,15503171675),(113,76169300324735050434560134),(114,139104932765880),(116,1121499123901980838),(119,9187577558973266985127),(122,68915671633577930871070874),(127,163830185680906),(133,8929061901823173116039),(134,1035947772740845682),(135,73148646149317538956542123),(136,9335079424828693086347),(137,12322906976431257542726),(140,139103053611036),(142,1135040709042200637),(144,8389541979),(148,46547038665948186133741638),(149,100616992145546),(155,1053968769125081187),(156,1035930180621590627),(158,13691846830),(161,1139544311555612853),(162,1139544311555645621),(165,6899906540167461298326),(167,1121515066753458342),(168,1657386792527716369),(169,9039994569494434865302),(174,284757342270103324890753482774),(186,8965928365623847772328),(191,9335142475223409205418),(192,16644513974),(193,3449203),(198,199027308986435),(206,1139535512979595432),(208,1139544860908798132),(211,80273610948675),(216,972895730300936330),(217,120409074098311),(221,992862067351006255389415669826),(228,9335174029561080512725),(233,76473708756678423365509259),(238,9335151511563211866284),(239,1035945575865450695),(240,1121499123834757286),(241,13392899209596144156732),(242,1139544312495554773),(243,1035945575865442438),(249,76171514204273410609627340),(250,1049465171041722536),(252,1139514621990125736),(260,264950301641537240492568870991),(263,14698520715),(264,8929282597998741119115),(266,8634062630277010899082),(267,8486344547653704138899),(268,1053962173398212746),(270,1504253408134668358),(271,1053963273782313099),(272,8855486620552029077654),(274,126941195970631135958482956),(275,981902380739747986),(276,139104932921557),(277,5132066197314093011453614564507799),(278,133603012305043),(285,626472622208501129054197973186),(286,36574175471422336863240214),(288,9335137971623983227054),(291,284758551601751306392154980378),(292,238048294404144),(293,1892538),(294,1085492868750647490),(298,12765664862996902658067),(299,98967724851368),(301,9298262528113656627335),(303,1094498968694907027),(306,76473745650164369345388712),(307,1089988771796639890),(308,1089990970819895442),(310,8929192508411927126171),(311,129205167079563),(313,792729753094529159),(315,1121524965713928361),(323,119861331779735),(324,5111783787408652625982233968566452),(325,12323415951908559994950),(326,626472622208523650349258932396),(336,36574286196933771584536624),(337,986391134678147211),(338,122407429003680743806222365),(339,9150652531333597339848),(346,120409141239978),(347,102266662387880),(348,9335083945472898482290),(349,9335079442970366541992),(357,100616992120970),(358,16644522041),(363,7932942225992777425031),(372,73450729886136926427529366),(373,626472924476817994562544238760),(375,16912957501),(388,58639802135330033620893830),(396,12655011432248984223814),(402,9150666052579047956630),(407,8154447271714434203802),(409,2435168399753973153798),(410,1080994218401956012),(411,124806113878154),(412,1089970077414260850),(413,1090000867967975594),(420,968374534997622918),(423,139101979762861),(438,120960977551547),(439,35063091988392191936053318),(442,2744641),(457,1099011913835569335),(460,113643639274792352479641625),(463,921139219441970303187357958226),(465,1121529913046376658),(466,1892534),(472,2028466290842674116885172300431366),(473,120409074057386),(474,14499438098204019736582),(476,1035945570160394329),(478,842273747377643670),(488,37783212016548399215509552),(499,14499591248083033849922),(500,3547409),(501,3547417),(502,103367400792108542871592982),(505,3547457),(507,3318031),(510,3219763),(512,3350823),(515,1035908187906162790),(516,1089951383434608754),(520,118210050842799),(526,3449209),(527,1116972981198831736),(528,1053922586415644778),(529,100949254004974105169363023),(530,15705358563),(531,284758853980834210783664201807),(532,1053937976423866443),(535,2454451368833296762613055762251793),(536,3481935),(537,3514703),(541,3449175),(543,3514711),(545,13356005721448725102666),(546,3416411),(553,3023207),(556,284757342233196325944452268058),(559,3383659),(560,32342566145363964701524006),(562,2974043),(568,3088753),(569,1089975025887764626),(571,8929066404873044705419),(573,8929215044004330766538),(581,103367400792108542938767439),(582,76473745663672971553325268),(584,8633923006042299809964),(587,35365102064323975211974666),(588,599233709255209296722970951818),(590,599233709292125307270466224332),(591,1094477526137757862),(594,1135009922515615898),(599,136353804664921),(606,80273610948632),(611,1094477526070509718),(621,8634062617630748295306),(627,12765664862997775466522),(637,100065357152390),(638,102264380407942),(641,8929061901822569136274),(642,927821796849270862),(643,963869287847886934),(647,873798944500670602),(650,124806851911818),(651,139102919475402),(724,16980418748),(763,196819561537603),(764,1094478076094898346),(765,3383655),(766,873798944500695178),(767,36573843430029008950460454),(768,842273746773524627),(769,3481959),(771,100615448510550),(772,1089973376687325319),(773,14429905050),(775,34156139369264188121284678),(776,1745070),(778,963850593868234838),(785,16980418780),(786,3383639),(791,14698373270),(792,113648177664763679797346360),(793,102814740168794),(794,12550586507),(795,5132063722038993922395282962063532),(796,1139547611231699122),(797,3383631),(798,2842967),(799,34760011924706101771681818),(800,136353804632153),(801,2941271),(804,16912859197),(805,13208413754460270542886),(806,95667310641286),(807,9187577558973267247304),(808,1035923583082487942),(810,102816686727315),(811,76473118406817720896602248),(815,102816753819802),(817,3416435),(818,284758551601733291994249576486),(819,9150242661980829327447),(820,120960977617083),(822,14429667475),(825,3481963),(826,76473708765686722736128212),(827,977399329055998120),(830,16107552817),(833,1094478076094898330),(834,13577366650333239574576),(835,3449191),(837,118211594215559),(840,138551150141612),(841,1026940026482163906),(843,1121521666105114818),(845,73450729886136926427529384),(849,1099011912761753775),(850,1094477526070542490),(851,134705007009964),(855,136905573990569),(856,120410617782426),(857,1094498968359362743),(858,101167352160403),(859,136903627784342),(860,37783101309053563100700689),(862,120409141239986),(864,134702725243050),(865,1099011914909311159),(866,8966176068551893532811),(868,131955691249870),(869,1089990971155439762),(870,3039575),(872,118761685926023),(873,13208413754460270772294),(876,891813343278465159),(881,136903963369680),(882,16308920494),(883,1139547609419407541),(884,12359881541468409315402),(885,8523269561548874596490),(887,15906570445),(888,1121529913046130869),(892,4908912641489139218137072927146134),(893,1139547611231781084),(898,134704335896755),(899,116009685147786),(900,14429667463),(901,58639839069354977142194310),(902,16644489273),(903,1058448728716075162),(907,120410617757883),(908,102816485294234),(909,100067639132328),(910,100616455241875),(911,981904030141407378),(913,102816552280198),(914,36574175471422335722242073),(918,13423288457),(919,37783212016547849459695664),(921,138551150141617),(922,6899906535768877908119),(924,873796744135131270),(925,599232500292500697545736077446),(928,9335174031209676865718),(929,1139547611231699154),(930,1974458),(931,873799495061913738),(937,101716571013289),(938,34760233285634986286137366),(939,842269348794122374),(941,58639839069350577686372486),(942,12282183815),(944,14698070155),(945,133602945056915),(947,1099011915244781735),(949,7158165463547801387146),(952,13355924648408021327914),(953,14429905074),(958,124806650757288),(959,8412557571359201657000),(963,1094477526137757831),(965,626472622208523650349258932401),(967,69823878640316744065187990),(969,1121521114201645228),(970,1139513522210095258),(971,100615448510488),(972,1026919682631098536),(974,1139547611231748280),(975,1035926881885814886),(976,9335147005211651268781),(979,1657386792259280913),(981,1089998668676251814),(983,111829881547431942942285874),(984,188022327369750),(988,1139540461855793340),(991,76473745663680668939780263),(992,73148720008353628869181578),(994,846820508149126327687409426454),(995,188030850195478),(996,1053959968669909081),(998,842270998598467723),(1002,1116995522328051832),(1006,14020088508102268911645),(1008,1657456618093592680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872345,get4 s1872345 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872345 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x48e05a81cf0109 0x48c292801b05ad 0x24404a864d0242 0xb2425f80a3011a) (w 0x146c1e684dd0c92 0x16c28e80e10a5a 0x28e1ac856680b7 0x2bc05987710a21)) (q (w 0x1d742c5870a815f 0x180420440b38a9e 0x8f2070c6350eae 0x153a090c179052e) (w 0x162c29982a30bfa 0x16c2e08569032a 0x143c0b841238be6 0x14cc2a7810901a6))) (q (q (w 0x46c09187950f32 0x162c2e98191032a 0x2cc29941238ad2 0x48c2b481870ad2) (w 0x17c409084d68167 0x3840748071024b 0xd8c2ee875d0ea6 0x153c20880d30b62)) (q (w 0x5640cf83390a66 0x48c2b480b30326 0xa409285dc8167 0x16c4070836300e2) (w 0x14cc2a784110366 0x16c2e081230ad2 0x32059c0b30be6 0x4b43c580d70032)))) (q (q (q (w 0x16c06d85f306be 0x153c2e08409027e 0x62404c80950a66 0x15a42e980650316) (w 0x52a032c0b306d2 0x14cc2a7840900f6 0x2cc2b480950122 0xd642f5406580ca)) (q (w 0x5fa032c53300ca 0x782059c1010032 0x1b043bf828d01a6 0x1daa070c1dd031e) (w 0x2940404123841e 0x772052c3650062 0x70415341258c6e 0x56c0ee4127866a))) (q (q (w 0x170a098c491051a 0xa0c12984cd052e 0x9dc3a141358502 0xb3c15e413f8f3a) (w 0x56e1ca806482b3 0x11ca0bbc6a50aa1 0x64c00581770eba 0x5fc2c7809e82ff)) (q (w 0x4d436687ae813f 0x47c0d181d30b86 0x1c40b481cf025a 0x182c31a83590b66) (w 0x168438c819308ee 0x4ec03285df06ca 0x5dc04f835f0bce 0x16c2b6409f832a))))) (q (q (q (q (w 0x4d612e8064823f 0x9a20bfc38f00c9 0xe84032418786fe 0x6661bf8266831f) (w 0x1920a4c14900c9 0x1acc032414d829a 0x6f63728064836f 0x1920dfc6c500c9)) (q (w 0x131c03241c18df6 0x7561bf867483a3 0x1920ecc1e500c9 0xdfc24e41db845a) (w 0x7861bf847a83bb 0x8ea0f2c69b00c9 0xdfc28141ed86fe 0x7c61bf847683df))) (q (q (w 0x19204dc37f0135 0x1a8c03241f78c72 0x7f63c3806483f7 0x192105c6c300c9) (w 0x127c032420d8bf2 0x54e1bf81528427 0x19210dc37f04b5 0x51403242238726)) (q (w 0x8b61bf833a828b 0x1920a1c14300c9 0xdfc144422f8de2 0x8e61bf86f8846f) (w 0x1f0211dc76700c9 0x1efc032424586fe 0x30e1bf80c284b3 0x7ca12dc37f04d9)))) (q (q (q (w 0xdfc39d41f386fe 0x206040806484bb 0x192021c04300c9 0x1d0403242618f42) (w 0x8461bf821084c7 0x1eaa133c37f0c11 0x1a94032426986fe 0x43e1bf810e84db)) (q (w 0x19213ac37f0931 0x1d0c0324277891a 0x8ae115806484ff 0x192144c68300c9) (w 0x2dc032417582ea 0x1860308064816f 0x192146c37f0d95 0xbac03242998746))) (q (q (w 0x97e12f80648537 0x192151c2e900c9 0xdfc04e411d823a 0x42e1bf810a813b) (w 0x19201ac03500c9 0x1d8c032406780ce 0x2ce1bf80b2854f 0x192070c37f01c1)) (q (w 0xdfc09240a5814a 0x4c61bf8130824b 0x19209fc13f00c9 0x1dc38e406582ee) (w 0x150c02d855282ef 0x3341a786928553 0xa3415481450572 0xac06a81b10d16)))))) (q (q (q (q (q (w 0x3c005800901b6 0x1c2404c83650062 0xac4232832a8057 0x2d42a585430406) (w 0x8c4096833d01fa 0xd3c01b804f01e6 0xa741428693005a 0x864046800f05ba)) (q (w 0x204128835f0012 0x692016c3650572 0x152c2a1811306ea 0x3ec0cb812f016a) (w 0xd3c377800d07c6 0xc94386823f049e 0x7340eb80250302 0xb4147826305be))) (q (q (w 0x61c04081450572 0xd64018800b0d92 0x2641af836506c6 0x2e03e802b0e12) (w 0x15242a882a10a99 0xaec1cb8273025e 0x188c0ad817f0316 0x1544217854c804b)) (q (w 0x1524254854305c6 0xcf401280b50a96 0x1a4c1a7804f0462 0xa4c16c82dd0c46) (w 0xa4436886b7039a 0xd64018800f0016 0x241b2821906c6 0x1f41af87090132)))) (q (q (q (w 0x62c2d480e08017 0x1e4007c0190312 0x1f4384800b03a2 0x2e015835f06b2) (w 0x88433b83c50309 0x55c0c5821b0ea6 0x1c240b781d100f2 0x1f4015836306b2)) (q (w 0x26400582a90016 0x16c2f4400b8e12 0xd2439140258b7a 0xae0058091012a) (w 0x13ea016c363080d 0x2c33680378692 0xf64052404f8056 0x2c09a866901c6))) (q (q (w 0x64c0ca860b03e2 0x1e6015804f0212 0x4240c980e30329 0x2c015804f0c16) (w 0x1f612484788017 0xc4c25487e10266 0x19438685490a9a 0xc400987530456)) (q (w 0x541b283630572 0x65c03c871903e2 0x67c305863506b2 0x13c08481930016) (w 0x80c293400b8056 0xae233832b016a 0x13e29b805b0a4d 0x1a032c11f0ab9))))) (q (q (q (q (w 0x23c12a400782aa 0x149c101802080f3 0x49c0ea82c3059e 0x734308835b0a5e) (w 0x3e429a8269052e 0xe4295817d01b2 0x12fc28d83550a4a 0x5c406f864c8043)) (q (w 0x44432f82cb0122 0x14ac01082570efe 0x2fc0d240218a36 0x4c40e981970a4e) (w 0xa5c0bc835b0cfa 0x44406c80e90a6a 0x1e3c03882cb097e 0x14ac29283550042))) (q (q (w 0x1412010c3630a36 0x18cc27384210406 0xeca01cc08d0122 0x13c08782b50d22) (w 0x146a047c02106c6 0x26404782110256 0x860108363009e 0x23e049809709f9)) (q (w 0x1c2a049c2cf0c45 0x24c04c81b30346 0x1c6c12b85610afa 0x24e06480cb018a) (w 0x65c094808d0109 0x188c08c83df0586 0x16c12982030bae 0x73c26780930b72)))) (q (q (q (w 0xd7c3cf85070b9a 0x158410583630822 0xbcc05a871b04ae 0x31417b82f9038a) (w 0x193a042c0c90196 0xa1c11381c304e2 0x2140e5406380c6 0x296042824c8127)) (q (w 0x4a05fc0850d2d 0x2140064013810a 0x31604281ec801b 0x9a064c0850efd) (w 0x2143cc4027810a 0x35604281108197 0x332070c0850cad 0x21407a40cd810a))) (q (q (w 0x3ce042829a81c7 0x3a2026c0850099 0x216063817b004e 0x4742c381e30885) (w 0xb0c16783550b22 0x160c29d81af0356 0x11c1368554818f 0x14ec0638097057e)) (q (w 0x52426d409786b6 0x25c1ad853b0aaa 0x90c256409786c6 0x10cc1b2856f046a) (w 0x6ac0d486d308b6 0x31e1ac8587035e 0xb3c0e0833d0319 0x6bc0d584430b22))))))) (q (q (q (q (q (q (w 0xfdc02b40f58b06 0xc0c18a80d1080a 0x40d781a905fa 0x10cc11a82430006) (w 0x3d423184670d0e 0x31c2c683650ade 0xd642c381ab0352 0x147c1af80970afe)) (q (w 0x25e1ac851e80af 0x8fc2c886e90469 0x6a414f86e3006a 0x25c2c381af0356) (w 0x2d402b82330102 0xc428f40358b06 0x14ec02b803500ce 0xd41af851e806b))) (q (q (w 0x15c02d8576806b 0x1fc29d40c78b22 0x3ee1b1851e81eb 0x6a42bf83190f61) (w 0x3ec2b9858d035e 0x25c2c3807101ea 0xc2c0e840f5806a 0x3340cf80428223)) (q (w 0x44412f8143034e 0x5b407680c701be 0x14ec07a81d10292 0x10cc149828a8223) (w 0x1b4c189845b0bfe 0x6a404081110afe 0x163402b81af0356 0x5cc0e880cf006a)))) (q (q (q (w 0x14ec0a480f502da 0xd604b85870466 0x8340218019066d 0x15c01a8067033a) (w 0x5240b680ed018e 0x2d429d80f503a2 0xff405840358aaa 0x39c068839b0806)) (q (w 0xc0c2fb8381070e 0x10f421c86030cc6 0x15cc262829704fa 0x6a42bf85550822) (w 0x6b40028001035e 0xd42c6851f0a76 0x342002c51f06c6 0x6a418185f701ce))) (q (q (w 0x142000c001035e 0x634073840106d6 0x19cc11a83030002 0xe0424084310c06) (w 0x6bc0d581a906de 0x601a81b9035a 0xcb41c380e7092d 0x198c18185f7031a)) (q (w 0x10f421c86030ce6 0x15ec0d781ab0352 0x160c01a81ad0006 0x4ec0a580a88007) (w 0xbf43018481070e 0x1c414983c50622 0xe5c00187c704fa 0x15fc2b9835f0002))))) (q (q (q (q (w 0x6bc0d480fb0822 0xedc28f8035035a 0x15bc00285550a76 0x41b2851e8003) (w 0xe06b800c8003 0x1629880170acd 0x159425582430225 0x147429c800506be)) (q (w 0x5e05a8563039e 0x1dc403c81170665 0x1540298203084e 0x13842558565026e) (w 0x111421e867306a6 0x158c05a848b0872 0x10f421880170002 0x5e2b180b50916))) (q (q (w 0xd6054810b011d 0xc4c1df84710f4d 0x10e05a856b059a 0x11b42fd813905f9) (w 0x158c28e80b50f4e 0x7fc128851680a3 0x69411a827d05de 0x11b41f9863b0c4a)) (q (w 0x14e2ae80b508f2 0x7fc0d283750469 0x8a41f181e1032e 0xcf42b680b5059e) (w 0x14c18883710d0a 0x158c0e7827900a2 0x1405a82430266 0x157429c835f0aca)))) (q (q (q (w 0x1dc0a940538a3a 0x3940d081dd0246 0x2d411982cf04ca 0x14e428e835f0aae) (w 0x48c188804c80ab 0x8dc19f86b50c1e 0x158c2ab80550ada 0x1405a84ab0486)) (q (w 0x14e41af81370aca 0x10c02981730a3a 0x158c0e782790956 0x1d14002855d016a) (w 0x97200bc539002e 0x8e40a080370ec2 0x1fc3b9801b0216 0x147429c80b50466))) (q (q (w 0x14e04780a8806f 0xd629c80350a39 0xc4423687a70145 0x59c18183cb0bf6) (w 0x156c0e7851d019e 0x1562558539016a 0x83c04d81f305bd 0x4b402880330622)) (q (w 0xadc1ac8103000a 0x4dc2558055029e 0x1dc03d84fd06be 0x73c28e8233006a) (w 0x12bc14980b50ac6 0x14e401b855b002e 0x13f4081812c806b 0x14628e853900ee)))))) (q (q (q (q (q (w 0x99c028817703dd 0xa9420540558a72 0x23401f80ff0252 0x154067824708c2) (w 0xcc27084c3052a 0x94c14981cf0abe 0x405a8203022a 0xadc1af8565026e)) (q (w 0xd42ae80650dce 0x156c00b8293095e 0x158c28e8539006e 0xce0298064802f) (w 0x5c06d835904b2 0x7ea01ac51d0a72 0x14740c2815702be 0x28a01bc0170aae))) (q (q (w 0x1c403f855b0242 0x158c28e803702de 0xde2b584c30a72 0x17ec14781cd0c95) (w 0xa4c257846d00fe 0x33c18980430f4e 0x158c05a856b006e 0x14e43a280050956)) (q (w 0x58c0fb8032806f 0xdc1af8425006a 0x14e428e80db002e 0xbbc1cb872e8067) (w 0x59c12c80ef0ada 0x1412181330066 0x159425580b50e8a 0x14e400b803706be)))) (q (q (q (w 0x7d41e240338a3a 0xadc16f839700a2 0x8bc05f82c307a2 0xbbc10786b9067e) (w 0x13842ab80650ada 0x1d1400282430266 0x10942b284ab016a 0x13f428e803706be)) (q (w 0x5c01982a700f6 0xb3c13b40358a72 0x7640a1803f81e6 0x10943a2807f006a) (w 0x14e400b803706be 0x76401f40358a3a 0x14603e8684807f 0x5ec01f856d05de))) (q (q (w 0xd40b781730036 0xd7c2b284250066 0x140998243006e 0x2d400b84ab0e8a) (w 0x5e125851d0a72 0xa6404983230099 0x4fc032808f0d62 0x5bc03d835f084a)) (q (w 0x34c2ab817d0186 0xce28e8539002e 0x156c257823d0009 0x1c403f8359059a) (w 0x14e400b80d302de 0x12aa01ac56b0a3a 0x14741b185630086 0x5c29c817d095e))))) (q (q (q (q (w 0xde29c80050036 0x92c2b180330069 0xd2019c745006e 0x2fa01ac745006e) (w 0x1fc35780630246 0x5bc0b580690e0a 0x34c2ab8563006a 0xdc29c851d002e)) (q (w 0x14741b180330e8a 0x5d40b0823a802f 0x84c13680d9020a 0x1bac04a82890292) (w 0xce00b81b500d2 0x70c0e383630279 0xce03480330332 0x14d420e81790731))) (q (q (w 0x1f74014849b097e 0x14bc16184dd0c5e 0x13c29b8211043e 0xcc0a386eb01aa) (w 0x148400b80210182 0xecc02740298a4a 0x5b4165810501aa 0x5c01080c10052)) (q (w 0x414066402986c6 0x18404a81610e6a 0x5b406e80d90c9a 0x52410981db03fa) (w 0x5c01980290446 0xa41aa80048053 0xce12d860a8053 0x1dcc005816f037a)))) (q (q (q (w 0xa600b802900fe 0x2c0b780330545 0xce014801700fe 0x5a01ac62f002d) (w 0x43c1d940378c6a 0x116c21f83ed0a4e 0x9bc29782e30606 0x30401b807102d2)) (q (w 0x73c00b80090ca2 0xa429680330a4a 0x8b2004c0cf016a 0x41c1a582450f72) (w 0x67c12986650a5e 0x4ec01a804f0a4e 0xb2c326816d004e 0x5c05a80cf0012))) (q (q (w 0xa429680330a4a 0x149c12881588013 0x14bc17187af070e 0x12241cc853706a6) (w 0xa0421c86250cc6 0x4840bc8297000a 0x1c404a813b097e 0x5bc3a3816b0a6a)) (q (w 0x148400b800901d2 0x14b40198525039e 0xafa004c0b50052 0x1094023820b0d4e) (w 0x2540df810d04da 0x79432680610182 0xa400b81fd0546 0x1dc10b40098012)))))))) (q (q (q (q (q (q (q (w 0x2601480170012 0xfb2013c017008a 0xb8c2bc83030c86 0x10840db8215039e) (w 0x1c1c30384070ed6 0x1c432a80b50466 0x1c3c21280cf00f6 0x9c0b480170012)) (q (w 0x2400b87cd0052 0x161201bc02702d2 0x6dc0e78253048e 0x181c203876b06be) (w 0x25431985150e0e 0x2d40678037011a 0x5c00486550052 0x1201bc02700f6))) (q (q (w 0x1e5c20383590242 0xa404a87d50c0e 0x1ec03880090caa 0xdc00b80e9004e) (w 0xb8c3aa8578807f 0x199c0da8585042a 0x1ce4303840706be 0x2432a80b50466)) (q (w 0x3a4013807b00e2 0x4ec01480170426 0x10e01f803702d6 0x134c3d3845300b9) (w 0x2d418981210946 0x74c31287c4808b 0x5e40d28733082a 0x2d402284d10772)))) (q (q (q (w 0x1160cb812f002e 0xc4c0bc807d0f4d 0x1142d584cb0962 0x4bc002875b032e) (w 0xd7c0968359013e 0xfc02180150212 0xdc074821302d6 0xcc0148017016a)) (q (w 0x9c03d80710012 0xfb431e80388013 0x1454319835f00ce 0x2d4119807100f6) (w 0x26404a80090036 0x1cc0034015802e 0x1ebc1c0801f007a 0x10ec0c187710506))) (q (q (w 0xb8c22484470ce6 0x12f4210803904a6 0x25411986330156 0x2d40e780170122) (w 0xf405c40078002 0xb8c3b887af0702 0x7e0008253016a 0x642f386e70005)) (q (w 0x6c00b80250f92 0x7a012c2930012 0x112422386730306 0x80c12384e7015a) (w 0x7e12980b5039e 0x7a40ef872d0db1 0x18fc22c82c50762 0x134c278802500e6))))) (q (q (q (q (w 0x6c00f85cb0a22 0x1c00e81cf011a 0x5c04c82fb06be 0x9e00480b50466) (w 0x13c4012802f0971 0x804101820509a6 0x198c05782b1013a 0x10e41f58673088a)) (q (w 0x9c1f68441087a 0x23400d817304a6 0x5c04c835f000e 0x960008009016a) (w 0x87401183430449 0xf9c05e804b040e 0x7ac0688403076a 0x3ac036806f00d6))) (q (q (w 0x22c044830305fa 0xfac21886030ce6 0x1f14220843d0876 0xb8c05a81cf05f6) (w 0x66c02840238002 0x142e2812f0486 0x62c1ac80b3025a 0x2140a5800d0966)) (q (w 0x2d414b85c301ae 0x133427580db02e6 0x3600b80990012 0x9e09983590009) (w 0xa600b80c902e1 0xa406b83590249 0x65c0cd85c50032 0x5cc2598027034a)))) (q (q (q (w 0x9e00b80db0012 0xed4103803d0659 0xbf407380d10806 0x10542fd845f0606) (w 0x340118073004e 0x13ac26685bd05c6 0x7401285090b6e 0x240b9835f000e)) (q (w 0x2d40e780170132 0x52a003c001002a 0x5c00a80070292 0x1414b8724800f) (w 0x1df43c982410a6a 0x33c076842504c2 0xbec00d81d100ce 0x2425f80b5039e))) (q (q (w 0xa006c017009e 0x7a40628003810a 0x129c01780730762 0x1104308801907d6) (w 0x122c16382c5040a 0x5cc00b863f08b2 0x14a429080b5039e 0x2425f801d09ee)) (q (w 0xc29a40158002 0x12fc00b82970032 0x116400a84288007 0x149c26e800d0006) (w 0x1c165864d009e 0x26404a808d016a 0x82001c0170122 0x6c296804f0032)))))) (q (q (q (q (q (w 0xc00b80990012 0x1ec1b18048800f 0x24404a802c801b 0xc003800d002e) (w 0x52c06f852c800f 0x19c05d851503a2 0x6c00180070292 0x24404c80950012)) (q (w 0x3c0a54003802e 0xd7c0e885b506b2 0x181c2d280db00b6 0x24400185250c2a) (w 0x6c00b80950132 0x1e3ae80038012 0x18d43ab86010c29 0x6c2928007002e))) (q (q (w 0x594184400d8012 0xc00b800d00ee 0x6c29280070aea 0xa9c05b400d8012) (w 0x3e00b8109000e 0xc004865f002d 0x5f4090841e802b 0x1c403b8797080e)) (q (w 0x32c1ac80a9000a 0x4240078021002a 0x6c00b80070202 0x1600680030012) (w 0x38419e836d0055 0x29421f84a506fa 0xd9c0e782810c22 0x2d4119852d03ce)))) (q (q (q (w 0x1c432f85210036 0xb2c137852f00f6 0x5c00180a902ca 0x3400484bf052e) (w 0xfcc33e81a4800f 0x149c170877108d2 0x6c0b980b500ce 0x65c137852f0012)) (q (w 0x3600180170322 0xd54006832f057d 0x3dc29a80070042 0x4c0be80f101f2) (w 0xb2c0b28105008e 0x6c00b80a90cbe 0x1400480fd0006 0x1e00180a8800b))) (q (q (w 0x1a006c195002d 0xc002800d02ca 0x59c1de40058012 0x1e00b8009000a) (w 0xc00b81f90321 0x24002816301da 0x46c071400f800e 0x34007804f0d7a)) (q (w 0xc0028163000e 0x29a001c0170012 0x7fc01a871700e2 0x11b431d8625046a) (w 0xd642a6824302a2 0x15041b18549039e 0xc00b851b0016 0xb3c0e04005816a))))) (q (q (q (q (w 0x20c09082750aa2 0x130401a80710022 0x1419e833f0aa6 0x15341b185490952) (w 0x2641af83590a96 0x2c2a080b50466 0x1600180170a36 0x180c339805f0469)) (q (w 0x1041f6843d0862 0x152c10183590a9a 0x15240e7854306be 0x2c2a0800506c6) (w 0x2d400180170a36 0x2c031827e800f 0xaa41b1803106b2 0xc28d8017000a))) (q (q (w 0x3609084c08013 0x152400380090aa2 0x15041ac854d06c6 0x5c001851b0016) (w 0x1544006854c800f 0x5c28d800b0a82 0x15241ac80098006 0x146c1b180030a36)) (q (w 0xc1d2400d8006 0x53438f81c8801f 0x10940fd827f04ee 0x63c007835f06b2) (w 0x146c005853d001a 0x5c00180050552 0x8740dd8486801b 0x10c4331839f046a)))) (q (q (q (w 0xec21e843904d6 0x1040ae81cf07da 0x15341b182030a92 0x2d41af83590a96) (w 0x1c15483cd0a8a 0x2c2a0800d04a6 0x142a180170a36 0x61db80010006)) (q (w 0xd6400483630a91 0x6001851b0002 0xc28d800b0c81 0x11c43f04007802e) (w 0x1524189870d0c62 0x8cc1ac854d06c6 0xc2a8851b016a 0x76413b4007800e))) (q (q (w 0xc41b185490076 0x2d41af83590a96 0x150c28d800b0a82 0x5c00180050552) (w 0x26003800100e2 0x28421a83e900b1 0x4cc00f84230412 0x12a403a80870486)) (q (w 0x150c05a84c109be 0x152c000854104f6 0x9dc2a4854d06be 0xa4c1ac83630392) (w 0x1415480310012 0xc28d800b000e 0x2e 0x0))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h7 h31 h32 h55 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872345 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1854,Z3489,(R u1 Z11 1)⟩,⟨Z558,(R (R Z2195 u47 47) u59 59),Z3839,Z558⟩,⟨Z1051,(R (R Z2619 u55 55) u59 59),Z3991,Z1051⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z2933 u59 59) u61 61),Z4092,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u34 Z1916 34),Z3632,(R u7 (R u1 Z100 1) 7)⟩,⟨Z680,Z2257,Z3881,Z680⟩,⟨(R u82 Z1115 82),Z2691,(R Z4021 u23 23),(R u82 Z1115 82)⟩,⟨(R (R Z1547 u78 78) u96 96),Z2992,Z4112,(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z225 65),Z2017,Z3724,(R u65 Z225 65)⟩,⟨(R u82 Z906 82),(R (R Z2328 u111 111) u125 125),(R (R Z3923 u27 27) u76 76),(R u82 Z906 82)⟩,⟨Z1264,Z2757,(R Z4039 u27 27),Z1264⟩,⟨(R u98 Z1735 98),Z3112,Z4130,(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z446 65),Z2109,Z3803,(R u65 Z446 65)⟩,⟨Z966,Z2488,(R (R Z3945 u29 29) u78 78),Z966⟩,⟨(R u82 Z1332 82),(R u127 (R u119 Z2849 119) 127),(R Z4058 u29 29),(R u82 Z1332 82)⟩,⟨Z1794,(R (R Z3226 u125 125) u128 128),Z4157,Z1794⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1886,Z3517,(R u65 Z24 65)⟩,⟨(R Z588 u16 16),Z2205,Z3858,(R Z588 u16 16)⟩,⟨Z1063,(R u119 Z2632 119),Z3997,Z1063⟩,⟨Z1479,Z2946,Z4096,Z1479⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1936 98),Z3674,(R u65 Z129 65)⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z2276,(R (R Z3901 u27 27) u72 72),(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,⟨(R u119 Z1162 119),(R (R Z2721 u55 55) u61 61),(R Z4026 u23 23),(R u119 Z1162 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2998,Z4117,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z249,(R u112 Z2045 112),Z3738,Z249⟩,⟨(R u82 Z912 82),Z2339,(R Z3928 u76 76),(R u82 Z912 82)⟩,⟨Z1274,Z2787,(R Z4044 u27 27),Z1274⟩,⟨(R u98 Z1742 98),(R (R Z3120 u123 123) u128 128),Z4142,(R u98 Z1742 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2115,Z3809,(R u65 Z452 65)⟩,⟨(R u18 Z983 18),Z2538,(R Z3950 u78 78),(R u18 Z983 18)⟩,⟨Z1381,Z2859,(R Z4062 u29 29),Z1381⟩,⟨Z1799,Z3323,Z4161,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1898,Z3559,(R u65 Z28 65)⟩,⟨(R u79 Z656 79),(R (R Z2222 u111 111) u123 123),Z3866,(R u79 Z656 79)⟩,⟨Z1072,Z2647,Z4007,Z1072⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4101,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z159,Z1955,Z3684,Z159⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2302 u47 47) u61 61),(R Z3907 u72 72),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1199 32),(R u119 Z2729 119),(R Z4030 u23 23),(R u32 Z1199 32)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3015,Z4121,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z2064,Z3763,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R (R Z938 u23 23) u27 27),Z2363,(R Z3934 u76 76),(R (R Z938 u23 23) u27 27)⟩,⟨Z1285,Z2802,(R Z4048 u27 27),Z1285⟩,⟨Z1777,(R (R Z3199 u61 61) u64 64),Z4147,Z1777⟩⟩,⟨⟨Z512,(R u98 Z2151 98),Z3828,Z512⟩,⟨(R u82 Z1007 82),(R u34 (R u18 Z2561 18) 34),(R Z3956 u78 78),(R u82 Z1007 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2883 u55 55) u64 64),Z4080,(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1828 98),Z3335,Z4165,(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1904,Z3616,(R u65 Z32 65)⟩,⟨(R u79 Z660 79),(R u112 Z2250 112),Z3875,(R u79 Z660 79)⟩,⟨(R u82 Z1103 82),Z2678,Z4014,(R u82 Z1103 82)⟩,⟨(R u32 Z1512 32),Z2966,Z4108,(R u32 Z1512 32)⟩⟩,⟨⟨Z194,(R u119 Z1990 119),Z3718,Z194⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2323 u111 111) u125 125),(R Z3913 u72 72),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1233 u72 72) u96 96),(R u119 Z2742 119),(R (R Z4034 u27 27) u29 29),(R (R Z1233 u72 72) u96 96)⟩,⟨(R u34 Z1714 34),(R (R Z3092 u59 59) u64 64),Z4126,(R u34 Z1714 34)⟩⟩,⟨⟨(R Z379 u16 16),Z2093,Z3789,(R Z379 u16 16)⟩,⟨Z952,(R u112 (R u80 Z2474 80) 112),(R Z3941 u78 78),Z952⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2841 119) 127),(R Z4053 u29 29),(R u82 Z1319 82)⟩,⟨Z1782,Z3222,Z4153,Z1782⟩⟩,⟨⟨(R u79 Z551 79),Z2170,Z3832,(R u79 Z551 79)⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2587 82) 98),(R Z3982 u23 23),(R u82 Z1011 82)⟩,⟨(R u32 Z1413 32),Z2897,Z4084,(R u32 Z1413 32)⟩,⟨(R u98 Z1839 98),Z3399,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1866,Z3500,(R u1 Z14 1)⟩,⟨(R Z562 u76 76),(R (R Z2196 u47 47) u59 59),Z3840,(R Z562 u76 76)⟩,⟨Z1052,(R (R Z2620 u55 55) u59 59),Z3992,Z1052⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z2934 u59 59) u61 61),Z4093,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u34 Z1917 34),Z3633,(R u65 Z117 65)⟩,⟨(R Z694 u16 16),(R u112 Z2261 112),(R (R Z3895 u72 72) u76 76),(R Z694 u16 16)⟩,⟨(R u82 Z1119 82),Z2693,(R Z4022 u23 23),(R u82 Z1119 82)⟩,⟨(R (R Z1552 u78 78) u96 96),Z2994,Z4113,(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),Z2021,Z3733,(R u65 Z237 65)⟩,⟨(R u82 Z907 82),Z2329,(R (R Z3924 u29 29) u76 76),(R u82 Z907 82)⟩,⟨Z1265,Z2763,(R Z4040 u27 27),Z1265⟩,⟨(R u98 Z1736 98),Z3113,Z4131,(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2111,Z3805,(R u65 Z447 65)⟩,⟨Z967,Z2499,(R Z3947 u78 78),Z967⟩,⟨Z1369,(R u127 (R u119 Z2850 119) 127),(R Z4059 u29 29),Z1369⟩,⟨Z1795,(R (R Z3227 u125 125) u128 128),Z4158,Z1795⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1887,Z3524,(R u65 Z25 65)⟩,⟨(R Z590 u16 16),(R (R Z2217 u111 111) u123 123),Z3860,(R Z590 u16 16)⟩,⟨Z1064,(R u119 Z2633 119),Z3998,Z1064⟩,⟨Z1490,Z2948,Z4098,Z1490⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1937 98),Z3680,(R u65 Z130 65)⟩,⟨Z830,(R (R Z2297 u47 47) u61 61),(R (R Z3902 u29 29) u72 72),Z830⟩,⟨(R u119 Z1168 119),(R (R Z2724 u55 55) u61 61),(R Z4027 u23 23),(R u119 Z1168 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3003,Z4118,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z255,(R u112 Z2051 112),Z3739,Z255⟩,⟨(R u82 Z914 82),(R u112 Z2356 112),(R Z3929 u76 76),(R u82 Z914 82)⟩,⟨Z1277,Z2788,(R Z4045 u27 27),Z1277⟩,⟨(R u98 (R Z1745 u66 66) 98),(R (R Z3122 u123 123) u128 128),Z4143,(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z460,(R u34 Z2128 34),Z3823,Z460⟩,⟨(R u18 Z986 18),Z2539,(R Z3951 u78 78),(R u18 Z986 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2871,(R Z4063 u29 29),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u34 Z1815 34),Z3325,Z4162,(R u34 Z1815 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1900,Z3613,(R u65 Z29 65)⟩,⟨(R u79 Z657 79),Z2223,Z3868,(R u79 Z657 79)⟩,⟨Z1074,Z2652,Z4008,Z1074⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z4103,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1958,Z3686,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2307,(R Z3908 u72 72),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1202 32),(R u119 Z2730 119),(R Z4031 u23 23),(R u32 Z1202 32)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3016,Z4122,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u7 Z304 7),Z2076,Z3784,(R u7 Z304 7)⟩,⟨Z948,(R u112 Z2367 112),(R Z3935 u76 76),Z948⟩,⟨Z1286,(R u127 (R u119 Z2834 119) 127),(R Z4049 u27 27),Z1286⟩,⟨Z1779,(R (R Z3200 u61 61) u64 64),Z4148,Z1779⟩⟩,⟨⟨Z516,(R u98 Z2154 98),Z3829,Z516⟩,⟨(R u82 Z1008 82),(R u98 (R u82 Z2577 82) 98),(R Z3957 u78 78),(R u82 Z1008 82)⟩,⟨Z1394,(R (R Z2884 u55 55) u64 64),Z4081,Z1394⟩,⟨(R u98 Z1836 98),Z3339,Z4166,(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 Z1906 34),Z3618,(R (R u65 Z34 65) u66 66)⟩,⟨Z663,Z2252,Z3876,Z663⟩,⟨(R u82 Z1107 82),Z2681,(R (R Z4017 u23 23) u27 27),(R u82 Z1107 82)⟩,⟨(R u32 Z1516 32),Z2969,Z4109,(R u32 Z1516 32)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u119 Z1996 119),Z3719,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2324 u111 111),(R Z3915 u72 72),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,(R Z2751 u125 125),(R Z4036 u27 27),Z1235⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z3093 u59 59) u64 64),Z4127,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u1 Z420 1),Z2096,Z3791,(R u1 Z420 1)⟩,⟨Z960,(R u112 (R u80 Z2476 80) 112),(R Z3942 u78 78),Z960⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2843 119) 127),(R Z4054 u29 29),(R u82 Z1323 82)⟩,⟨Z1790,Z3223,Z4154,Z1790⟩⟩,⟨⟨(R u79 Z555 79),Z2174,Z3833,(R u79 Z555 79)⟩,⟨Z1021,Z2594,(R Z3984 u27 27),Z1021⟩,⟨Z1424,Z2904,Z4087,Z1424⟩,⟨(R u98 Z1840 98),Z3439,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1867,Z3505,(R u1 Z16 1)⟩,⟨Z569,Z2198,Z3841,Z569⟩,⟨Z1057,(R u119 Z2626 119),Z3994,Z1057⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z2935 u59 59) u61 61),Z4094,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1929,Z3637,(R u65 Z118 65)⟩,⟨(R Z695 u16 16),(R u112 Z2266 112),(R Z3899 u72 72),(R Z695 u16 16)⟩,⟨(R u82 Z1120 82),Z2694,(R Z4023 u23 23),(R u82 Z1120 82)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2995,Z4114,(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩⟩,⟨⟨(R u65 Z238 65),(R u112 Z2039 112),Z3735,(R u65 Z238 65)⟩,⟨(R u82 Z909 82),Z2336,(R Z3926 u76 76),(R u82 Z909 82)⟩,⟨Z1268,Z2781,(R Z4042 u27 27),Z1268⟩,⟨(R u98 Z1737 98),(R (R Z3118 u123 123) u128 128),Z4132,(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2112,Z3806,(R u65 Z449 65)⟩,⟨Z970,Z2525,(R Z3948 u78 78),Z970⟩,⟨Z1370,(R u127 (R u119 Z2852 119) 127),(R Z4060 u29 29),Z1370⟩,⟨Z1796,Z3317,Z4159,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1892,Z3553,(R u65 Z26 65)⟩,⟨Z618,(R (R Z2219 u111 111) u123 123),Z3861,Z618⟩,⟨Z1069,(R u119 Z2639 119),Z4005,Z1069⟩,⟨(R Z1494 u95 95),Z2958,Z4099,(R Z1494 u95 95)⟩⟩,⟨⟨(R Z139 u71 71),(R u98 Z1943 98),Z3682,(R Z139 u71 71)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2299 u47 47) u61 61),(R Z3904 u72 72),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2726 u55 55) u61 61),(R Z4028 u23 23),(R (R Z1176 u71 71) u95 95)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3004,Z4119,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z261,(R u112 Z2054 112),Z3741,Z261⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2357 112),(R Z3930 u76 76),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1280,Z2794,(R Z4046 u27 27),Z1280⟩,⟨Z1746,Z3177,Z4144,Z1746⟩⟩,⟨⟨Z471,(R u98 Z2145 98),Z3826,Z471⟩,⟨(R u82 Z998 82),(R u34 (R u18 Z2551 18) 34),(R Z3954 u78 78),(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2880 u55 55) u64 64),(R Z4064 u29 29),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z3331,Z4163,(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1901,Z3614,(R u65 Z30 65)⟩,⟨(R u79 Z658 79),Z2232,Z3873,(R u79 Z658 79)⟩,⟨Z1076,Z2654,Z4010,Z1076⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z4104,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R (R Z1979 u47 47) u55 55),Z3688,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2309,(R Z3911 u72 72),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1212,(R u119 Z2738 119),(R Z4032 u23 23),Z1212⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3017,Z4123,(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u7 Z307 7),Z2083,Z3786,(R u7 Z307 7)⟩,⟨Z949,(R u112 Z2369 112),(R Z3936 u76 76),Z949⟩,⟨(R u18 Z1297 18),(R u127 (R u119 Z2837 119) 127),(R Z4051 u29 29),(R u18 Z1297 18)⟩,⟨Z1780,(R (R Z3201 u61 61) u64 64),Z4150,Z1780⟩⟩,⟨⟨Z521,(R u98 Z2157 98),Z3830,Z521⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2583 82) 98),(R Z3958 u78 78),(R u82 Z1009 82)⟩,⟨(R u32 Z1406 32),(R u119 Z2888 119),Z4082,(R u32 Z1406 32)⟩,⟨(R u98 Z1837 98),Z3341,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨Z88,(R u34 Z1910 34),Z3619,Z88⟩,⟨Z664,(R u112 Z2254 112),Z3877,Z664⟩,⟨(R u82 Z1109 82),Z2682,(R (R Z4018 u23 23) u29 29),(R u82 Z1109 82)⟩,⟨Z1533,Z2972,Z4110,Z1533⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z2006 u71 71) u111 111),Z3721,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2325 u111 111) u125 125),(R Z3921 u76 76),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1256 u27 27) u29 29),Z2753,(R Z4037 u27 27),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 Z1730 98),(R (R Z3094 u59 59) u64 64),Z4128,(R u98 Z1730 98)⟩⟩,⟨⟨(R u1 Z423 1),Z2102,Z3800,(R u1 Z423 1)⟩,⟨Z961,(R u112 (R u80 Z2479 80) 112),(R (R Z3943 u23 23) u78 78),Z961⟩,⟨(R u82 Z1325 82),(R u127 (R u119 Z2846 119) 127),(R Z4055 u29 29),(R u82 Z1325 82)⟩,⟨Z1792,(R (R Z3224 u125 125) u128 128),Z4155,Z1792⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z2191 u47 47) u59 59),Z3835,(R u79 Z556 79)⟩,⟨Z1023,(R (R Z2615 u55 55) u59 59),(R Z3986 u29 29),Z1023⟩,⟨Z1429,(R Z2911 u128 128),Z4090,Z1429⟩,⟨Z1850,Z3458,Z1850,Z1850⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1868,Z3506,(R (R u1 Z18 1) u2 2)⟩,⟨Z574,Z2200,Z3847,Z574⟩,⟨Z1058,(R u119 Z2627 119),Z3996,Z1058⟩,⟨Z1478,(R (R Z2938 u59 59) u61 61),Z4095,Z1478⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1932 98),Z3639,(R u65 Z128 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z2273 u76 76),(R (R Z3900 u23 23) u72 72),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1126,Z2696,(R Z4024 u23 23),Z1126⟩,⟨Z1659,Z2997,Z4116,Z1659⟩⟩,⟨⟨(R u65 Z239 65),(R u112 Z2042 112),Z3737,(R u65 Z239 65)⟩,⟨(R u82 Z910 82),Z2338,(R Z3927 u76 76),(R u82 Z910 82)⟩,⟨Z1273,Z2782,(R Z4043 u27 27),Z1273⟩,⟨(R u98 Z1739 98),(R (R Z3119 u123 123) u128 128),Z4141,(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2114,Z3808,(R u65 Z450 65)⟩,⟨(R u18 Z974 18),Z2537,(R Z3949 u78 78),(R u18 Z974 18)⟩,⟨Z1375,(R u119 Z2855 119),(R Z4061 u29 29),Z1375⟩,⟨Z1798,Z3319,Z4160,Z1798⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1893,Z3555,(R u65 Z27 65)⟩,⟨Z625,(R (R Z2221 u111 111) u123 123),Z3863,Z625⟩,⟨Z1071,(R Z2644 u123 123),Z4006,Z1071⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4100,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z146,(R u98 Z1948 98),Z3683,Z146⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2300 u47 47) u61 61),(R Z3905 u72 72),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,(R u119 Z2727 119),(R Z4029 u23 23),Z1182⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3013,Z4120,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R Z2060 u72 72),Z3756,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z917,(R u112 Z2358 112),(R Z3933 u76 76),Z917⟩,⟨Z1282,Z2799,(R Z4047 u27 27),Z1282⟩,⟨Z1763,(R (R Z3198 u61 61) u64 64),Z4146,Z1763⟩⟩,⟨⟨Z472,(R u98 Z2148 98),Z3827,Z472⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2557 18) 34),(R Z3955 u78 78),(R u82 Z1000 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2881 u55 55) u64 64),Z4079,(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1827 98),Z3333,Z4164,(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1903,Z3615,(R u65 Z31 65)⟩,⟨(R u79 Z659 79),Z2233,Z3874,(R u79 Z659 79)⟩,⟨(R u18 Z1083 18),Z2673,Z4012,(R u18 Z1083 18)⟩,⟨Z1500,Z2965,Z4107,Z1500⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u119 Z1987 119),Z3716,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2311,(R Z3912 u72 72),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1232 u72 72) u96 96),(R u119 Z2739 119),(R Z4033 u23 23),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3071,Z4125,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R (R (R u7 Z321 7) u15 15) u23 23),Z2091,Z3787,(R (R (R u7 Z321 7) u15 15) u23 23)⟩,⟨Z951,(R Z2380 u78 78),(R Z3937 u76 76),Z951⟩,⟨(R u82 Z1316 82),(R u127 (R u119 Z2840 119) 127),(R Z4052 u29 29),(R u82 Z1316 82)⟩,⟨Z1781,Z3220,Z4152,Z1781⟩⟩,⟨⟨(R u79 Z550 79),(R u98 Z2160 98),Z3831,(R u79 Z550 79)⟩,⟨(R u82 Z1010 82),(R u98 (R u82 Z2586 82) 98),(R Z3981 u23 23),(R u82 Z1010 82)⟩,⟨(R u32 Z1411 32),(R u119 Z2891 119),Z4083,(R u32 Z1411 32)⟩,⟨(R u98 Z1838 98),Z3388,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u34 Z1911 34),Z3620,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z669 u78 78),(R u112 Z2255 112),Z3879,(R Z669 u78 78)⟩,⟨(R u82 Z1113 82),Z2690,(R Z4020 u23 23),(R u82 Z1113 82)⟩,⟨Z1535,Z2991,Z4111,Z1535⟩⟩,⟨⟨(R u1 Z211 1),Z2011,Z3722,(R u1 Z211 1)⟩,⟨(R u82 Z902 82),(R (R Z2326 u111 111) u125 125),(R (R Z3922 u23 23) u76 76),(R u82 Z902 82)⟩,⟨Z1262,Z2755,(R Z4038 u27 27),Z1262⟩,⟨(R u98 Z1732 98),(R (R Z3096 u59 59) u64 64),Z4129,(R u98 Z1732 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2106,Z3801,(R u65 Z443 65)⟩,⟨Z963,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R Z3944 u27 27) u78 78),Z963⟩,⟨(R u82 Z1329 82),(R u127 (R u119 Z2847 119) 127),(R Z4057 u29 29),(R u82 Z1329 82)⟩,⟨Z1793,(R (R Z3225 u125 125) u128 128),Z4156,Z1793⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z2193 u47 47) u59 59),Z3837,(R u79 Z557 79)⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2616 u55 55) u59 59),Z3990,(R (R Z1044 u23 23) u29 29)⟩,⟨(R (R Z1441 u76 76) u96 96),Z2912,Z4091,(R (R Z1441 u76 76) u96 96)⟩,⟨Z1852,Z3488,Z1852,Z1852⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
