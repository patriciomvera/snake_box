import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 86871082516496) (lf 90119) (lf 90119)) (lf 7046832169) (lf 15638143177) (lf 62129722499121)) (node (node (lf 1204243) (lf 1425443) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 63227757748243) (lf 14020102025498824900668)) (node (node (lf 101715094446217) (lf 113262583201856) (lf 101715094446217) (lf 101715094446217)) (lf 1515577) (lf 12765570287955625000986) (lf 3162419)) (node (node (lf 35736342749213) (lf 16644014200) (lf 35736342749213) (lf 35736342749213)) (lf 1581231) (lf 128108608643271) (lf 3440993))) (node (node (node (lf 4764917767) (lf 10200834072) (lf 4764917767) (lf 4764917767)) (lf 129204361732267) (lf 129207314768011) (lf 64329148555347)) (node (node (lf 14161240211) (lf 16107044899) (lf 14161240211) (lf 14161240211)) (lf 92487031301390908245950482) (lf 981902380739747986) (lf 3187075)) (node (node (lf 50031738740763) (lf 16107044931) (lf 50031738740763) (lf 50031738740763)) (lf 101717107875993) (lf 6241869853) (lf 3522875)) (node (lf 88521357598865) (lf 11806492703664571285536) (lf 66528037642281) (lf 3309929))) (node (node (node (lf 221195) (lf 10201563160) (lf 221195) (lf 221195)) (lf 11879686315) (lf 12322848423588720623686) (lf 66528306159701)) (node (node (lf 47832447000599) (lf 15436464230) (lf 47832447000599) (lf 47832447000599)) (lf 7852171315) (lf 16443482325) (lf 3277077)) (node (node (lf 120409073868939) (lf 128657222615126) (lf 120409073868939) (lf 120409073868939)) (lf 11584825526706189451290) (lf 6376087631) (lf 3162439)) (node (lf 1859747) (lf 56629748359175) (lf 1925227) (lf 3391859))) (node (node (node (lf 2080514059) (lf 10940039198) (lf 2080514059) (lf 2080514059)) (lf 62126769446957) (lf 5436416017) (lf 66528306077753)) (node (node (lf 118208171532435) (lf 133053121708086) (lf 118208171532435) (lf 118208171532435)) (lf 31339772796967) (lf 972895731106496662) (lf 3227941)) (node (node (lf 8117414157133615939732) (lf 16643981413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 133606435250403) (lf 3342675)) (node (lf 127005338443943) (lf 1035941177416278150) (lf 1941613) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 102264245534736) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 1663051) (lf 13577380161132188794928)) (node (node (lf 5570224147) (lf 12482723875) (lf 5570224147) (lf 5570224147)) (lf 7084346957107568115856) (lf 102158438020455122562727954) (lf 25636634718)) (node (node (lf 7969822190145161576596) (lf 126456722931776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558553) (lf 121510733439131) (lf 3359031)) (node (lf 35736342749201) (lf 1532063) (lf 127558852821190) (lf 3539297))) (node (node (node (lf 13355786375) (lf 102264782405656) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 128657491845258) (lf 1666395641519816786)) (node (node (lf 86321931657363) (lf 16643981347) (lf 86321931657363) (lf 86321931657363)) (lf 133603213615283) (lf 6241820755) (lf 3285391)) (node (node (lf 87421711769747) (lf 117661569302606) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184565) (lf 6241755165) (lf 3408193)) (node (lf 106113677861009) (lf 581699) (lf 136905372803303) (lf 3457387))) (node (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (lf 12685025453) (lf 114363102478534) (lf 68727597867093)) (node (node (lf 30238650327047) (lf 16644423800) (lf 30238650327047) (lf 30238650327047)) (lf 7852236853) (lf 1761367) (lf 3490073)) (node (node (lf 8043618172539877081226) (lf 14362312790) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1414162721943142426) (lf 6375989279) (lf 3162443)) (node (lf 1384611) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 3178869))) (node (node (node (lf 5301854219) (lf 105563719991326) (lf 5301854219) (lf 5301854219)) (lf 11215908654132547092496) (lf 114912858284177) (lf 1693423836756508728)) (node (node (lf 118209782145159) (lf 12482797626) (lf 118209782145159) (lf 118209782145159)) (lf 1396146674501828630) (lf 119311441764505) (lf 3162407)) (node (node (lf 1302559) (lf 133056342933606) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 827491) (lf 3473751)) (node (lf 127005338427527) (lf 5436416071) (lf 68726792478765) (lf 3441021)))) (node (node (node (node (lf 89070240874630) (lf 119856431841296) (lf 89070240874630) (lf 89070240874630)) (lf 15637881001) (lf 50033081278475) (lf 132506789224625)) (node (node (lf 10134659219) (lf 13825064995) (lf 10134659219) (lf 10134659219)) (lf 32439284441139) (lf 133605361361107) (lf 8658067521)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 990912328639266970) (lf 3522871)) (node (lf 2214830097) (lf 864793395251757214) (lf 127008761233574) (lf 3359079))) (node (node (node (lf 891803995751907463) (lf 117657945423896) (lf 891803995751907463) (lf 891803995751907463)) (lf 8633913990596238000266) (lf 6241787981) (lf 134706483716307)) (node (node (lf 117108525703317) (lf 12215238710) (lf 117108525703317) (lf 117108525703317)) (lf 133603213598867) (lf 7852433429) (lf 3449251)) (node (node (lf 120407060603027) (lf 128656685744206) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184537) (lf 14832845012) (lf 3522881)) (node (lf 1335331) (lf 630857) (lf 136904835915945) (lf 3342701))) (node (node (node (lf 11476885643) (lf 113260167282716) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 1712209) (lf 112434676557187076642734132)) (node (node (lf 84023517546404981246148614) (lf 12214362166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443154611) (lf 1540282755446259734) (lf 3293467)) (node (node (lf 86322065875085) (lf 131956025983066) (lf 86322065875085) (lf 86322065875085)) (lf 12550824091) (lf 12987084340327048937504) (lf 3359055)) (node (lf 1482921) (lf 127008023060679) (lf 130307900334251) (lf 3252619))) (node (node (node (lf 114910844559501) (lf 119857371365406) (lf 114910844559501) (lf 114910844559501)) (lf 132503030849709) (lf 114912791167120) (lf 136905574121656)) (node (node (lf 31338296188951) (lf 12483076154) (lf 31338296188951) (lf 31338296188951)) (lf 101717107957927) (lf 136903762026649) (lf 3326247)) (node (node (lf 2080595991) (lf 133056611369066) (lf 2080595991) (lf 2080595991)) (lf 106115557187741) (lf 1892455) (lf 3391835)) (node (lf 8486322024707295297670) (lf 7047028745) (lf 110016382146554406048989228) (lf 3359103)))) (node (node (node (node (lf 188423) (lf 136349106503696) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 99740291233316286277107722) (lf 132506990543024)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 63225878470707) (lf 120410953375891) (lf 1056881)) (node (node (lf 32437673615379) (lf 14630469699) (lf 32437673615379) (lf 32437673615379)) (lf 94300641436780481642561560) (lf 1810525) (lf 3359035)) (node (lf 4362346513) (lf 35738221944865) (lf 62129454243881) (lf 3506535))) (node (node (node (lf 110512261177481) (lf 128653061865496) (lf 110512261177481) (lf 110512261177481)) (lf 7315234859) (lf 44535523139655) (lf 134156727763122)) (node (node (lf 17044108140563) (lf 13825851470) (lf 17044108140563) (lf 17044108140563)) (lf 8929061900174174208146) (lf 14295916693) (lf 3383707)) (node (node (lf 120407194820755) (lf 13825441870) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487979) (lf 778327) (lf 3227973)) (node (lf 811043) (lf 1630279) (lf 136904835670185) (lf 3457393))) (node (node (node (lf 86321394720907) (lf 133051376877596) (lf 86321394720907) (lf 86321394720907)) (lf 11745452199) (lf 7583965263) (lf 136905641074869)) (node (node (lf 100615985504407) (lf 12214640694) (lf 100615985504407) (lf 100615985504407)) (lf 12685058197) (lf 119311441649815) (lf 3490079)) (node (node (lf 121508719730837) (lf 15435874405) (lf 121508719730837) (lf 121508719730837)) (lf 1548349) (lf 63229100089443) (lf 3260753)) (node (lf 56628540153895) (lf 118211393151111) (lf 1062978719843958954) (lf 3449251))) (node (node (node (lf 936845489248239752) (lf 131951999451166) (lf 936845489248239752) (lf 936845489248239752)) (lf 132504104607919) (lf 63227757764691) (lf 1121530463204868280)) (node (node (lf 101715094462613) (lf 133053390143546) (lf 101715094462613) (lf 101715094462613)) (lf 101717107859607) (lf 1117012018962432152) (lf 3326251)) (node (node (lf 10671579287) (lf 136355548954736) (lf 10671579287) (lf 10671579287)) (lf 106115557073053) (lf 1612345848116297798) (lf 3244381)) (node (lf 2751782921) (lf 15638012103) (lf 16108069036) (lf 3473791))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10939924496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046897705) (lf 14564270217) (lf 62129454063665)) (node (node (lf 1812111379) (lf 1425571) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 63228026183699) (lf 14020102025498824769596)) (node (node (lf 119309428007061) (lf 117660629778496) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558581) (lf 12765570287955624935450) (lf 3277107)) (node (lf 2214846493) (lf 1581215) (lf 128108608643239) (lf 3473761))) (node (node (node (lf 4765048839) (lf 10939990040) (lf 4765048839) (lf 4765048839)) (lf 102815948431499) (lf 128657491869899) (lf 64329148555315)) (node (node (lf 14161436819) (lf 16107462768) (lf 14161436819) (lf 14161436819)) (lf 92487031319405306755432466) (lf 1089988771796639890) (lf 3195139)) (node (node (lf 50031738707987) (lf 16241279043) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297257) (lf 68725718605853) (lf 3244349)) (node (lf 88521223381137) (lf 11806492703664302850080) (lf 108807456308923179341512744) (lf 3342697))) (node (node (node (lf 352267) (lf 86871887822876) (lf 352267) (lf 352267)) (lf 12684992683) (lf 114912858300615) (lf 66528306159669)) (node (node (lf 30238650327059) (lf 15704899690) (lf 30238650327059) (lf 30238650327059)) (lf 4094107701) (lf 14832803989) (lf 3211543)) (node (node (lf 6862900449933387776138) (lf 131955757547606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1414163272303001642) (lf 6376087583) (lf 3211591)) (node (lf 368681) (lf 56630687948871) (lf 59930565173323) (lf 3424627))) (node (node (node (lf 2080514055) (lf 11678236702) (lf 2080514055) (lf 2080514055)) (lf 35737416572945) (lf 7583965201) (lf 1693423836756607080)) (node (node (lf 118209782145171) (lf 136351656640566) (lf 118209782145171) (lf 118209782145171)) (lf 31339772796951) (lf 118761685827734) (lf 3260709)) (node (node (lf 8117414157133615939724) (lf 1015909) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860085) (lf 128658297348258) (lf 3359063)) (node (lf 127005875314855) (lf 1035945575462789254) (lf 68727060930667) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 105562780467216) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 50033081294923) (lf 13577380161131920359472)) (node (node (lf 3422773267) (lf 12483584058) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497320616) (lf 120410953392339) (lf 8658067577)) (node (node (lf 7969822186296669536392) (lf 128655746220096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023607) (lf 121510733373595) (lf 3408183)) (node (lf 2214846481) (lf 1499311) (lf 127558852821158) (lf 3162467))) (node (node (node (lf 11208417415) (lf 105563317338136) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 5436448843) (lf 1666395641519816754)) (node (node (lf 99516071190675) (lf 16644333688) (lf 99516071190675) (lf 99516071190675)) (lf 133602810945683) (lf 7852433491) (lf 3293443)) (node (node (lf 87421711769739) (lf 119860592590926) (lf 87421711769739) (lf 87421711769739)) (lf 136901614280857) (lf 8389369885) (lf 3440961)) (node (lf 864779649745649816) (lf 614467) (lf 132506789404873) (lf 3178861))) (node (node (node (lf 10403029131) (lf 102265050841116) (lf 10403029131) (lf 10403029131)) (lf 11879686285) (lf 13960339658) (lf 68727597867061)) (node (node (lf 47830836371463) (lf 1425532) (lf 47830836371463) (lf 47830836371463)) (lf 12416622771) (lf 47834326425623) (lf 3522841)) (node (node (lf 1286173) (lf 14630559834) (lf 1286173) (lf 1286173)) (lf 12685107379) (lf 6241787937) (lf 3195211)) (node (lf 1417379) (lf 118211393167559) (lf 1630362445917274154) (lf 3277173))) (node (node (node (lf 5301854215) (lf 10603749406) (lf 5301854215) (lf 5301854215)) (lf 11216124826914660876304) (lf 132505178595473) (lf 136905641238745)) (node (node (lf 6715326495144419672198) (lf 113262180548666) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146674501730326) (lf 136903762043081) (lf 3211559)) (node (node (lf 18144022454295) (lf 136354877866086) (lf 18144022454295) (lf 18144022454295)) (lf 68723839311917) (lf 860261) (lf 3490135)) (node (lf 127005875298439) (lf 7047028807) (lf 68727060930637) (lf 3473789)))) (node (node (node (node (lf 1105927) (lf 128652524994576) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 58829174300683) (lf 132506990739664)) (node (node (lf 10403094675) (lf 14362001443) (lf 10403094675) (lf 10403094675)) (lf 63225610018867) (lf 120410819158163) (lf 8658034801)) (node (node (lf 32437673631771) (lf 12885917760) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023593) (lf 120960977617050) (lf 3211577)) (node (lf 4362346525) (lf 1581121) (lf 1908841) (lf 3408231))) (node (node (node (lf 84122371432583) (lf 119856968712216) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 7315529805) (lf 134706483585203)) (node (node (lf 117110136316053) (lf 12483674170) (lf 117110136316053) (lf 117110136316053)) (lf 6863008549520194945170) (lf 14564368595) (lf 3482023)) (node (node (lf 102814874558603) (lf 131955220676686) (lf 102814874558603) (lf 102814874558603)) (lf 136901614182553) (lf 14832844956) (lf 3547567)) (node (lf 319523) (lf 11953940565911115726914) (lf 136905372803273) (lf 3285391))) (node (node (node (lf 13624369291) (lf 119857237147676) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 5436465229) (lf 136905641320661)) (node (node (lf 87421443301523) (lf 113261912113206) (lf 87421443301523) (lf 87421443301523)) (lf 12685090997) (lf 12617996332616565440534) (lf 3359007)) (node (node (lf 103914386186381) (lf 133055537627226) (lf 103914386186381) (lf 103914386186381)) (lf 12550758555) (lf 1585337443887480864) (lf 3457359)) (node (lf 1482925) (lf 118210990497927) (lf 130307900137643) (lf 3375481))) (node (node (node (lf 114910844690577) (lf 10604027934) (lf 114910844690577) (lf 114910844690577)) (lf 97318524493969) (lf 131955422724240) (lf 136905573990584)) (node (node (lf 10330428900450345598996) (lf 126456320278586) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101717107957911) (lf 136903761928345) (lf 3162411)) (node (node (lf 10551960966121102983190) (lf 136355146301546) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 103916399665309) (lf 57731273482311) (lf 3440987)) (node (lf 1384489) (lf 12101532530700077023240) (lf 110016824881924623227781164) (lf 3383707)))) (node (node (node (node (lf 319495) (lf 9664692240) (lf 319495) (lf 319495)) (lf 58827831861259) (lf 129207314800843) (lf 132506722107568)) (node (node (lf 12013723795) (lf 15436374118) (lf 12013723795) (lf 12013723795)) (lf 63225610002451) (lf 133605092909203) (lf 8657969217)) (node (node (lf 50029859659795) (lf 827459) (lf 50029859659795) (lf 50029859659795)) (lf 101717107974297) (lf 6241869909) (lf 3391803)) (node (lf 88521357631641) (lf 35737953509409) (lf 66527500755017) (lf 3539303))) (node (node (node (lf 900812294115631238) (lf 131951596797976) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094042157) (lf 5436465227) (lf 133605831098546)) (node (node (lf 17044108140551) (lf 14362722390) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 14832836821) (lf 3211535)) (node (node (lf 120407194820747) (lf 119861129461846) (lf 120407194820747) (lf 120407194820747)) (lf 33539064487963) (lf 778319) (lf 3260741)) (node (lf 1368227) (lf 47834058006599) (lf 1080992019110232232) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 136349911810076) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 5436465169) (lf 134706416484532)) (node (node (lf 118208171548823) (lf 126456051843126) (lf 118208171548823) (lf 118208171548823)) (lf 16443220149) (lf 118211661586583) (lf 3522847)) (node (node (lf 121508719730829) (lf 15704342629) (lf 121508719730829) (lf 121508719730829)) (lf 35738222026805) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 56628540137479) (lf 127007486173319) (lf 129758144315562) (lf 3506553))) (node (node (node (lf 936845490254913676) (lf 133051511095326) (lf 936845490254913676) (lf 936845490254913676)) (lf 132503030849681) (lf 63228026200147) (lf 68727329366109)) (node (node (lf 101715094462601) (lf 136351925076026) (lf 101715094462601) (lf 101715094462601)) (lf 12282388631) (lf 1794139) (lf 3211569)) (node (node (lf 87971601793174) (lf 16107143280) (lf 87971601793174) (lf 87971601793174)) (lf 864795044787683500) (lf 1612345848116297766) (lf 3318163)) (node (lf 7046766631) (lf 13490512009) (lf 1974385) (lf 3506559))))) (node (node (node (node (node (lf 1138823) (lf 11678122000) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 15638012041) (lf 13577380161132188991568)) (node (node (lf 3422724115) (lf 12214255651) (lf 3422724115) (lf 3422724115)) (lf 132503030800529) (lf 102157552558725185994768402) (lf 14020102025498287898684)) (node (node (lf 6789122479188201341064) (lf 119859653066816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136309) (lf 12765570287405265141786) (lf 3309875)) (node (lf 35736342749209) (lf 1532087) (lf 128108608413863) (lf 3490145))) (node (node (node (lf 10134560903) (lf 11678187544) (lf 10134560903) (lf 10134560903)) (lf 129205167038635) (lf 119860593516682) (lf 64329148424243)) (node (node (lf 7748434236364146507923) (lf 16241279011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945179827) (lf 1089990970819895442) (lf 3227907)) (node (node (lf 85232590831888008332066826) (lf 16643981379) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 136901614297241) (lf 8389369941) (lf 3350935)) (node (lf 106113677893785) (lf 12953460897) (lf 108807751456828358694338600) (lf 3359083))) (node (node (node (lf 614411) (lf 10940022812) (lf 614411) (lf 614411)) (lf 11611234445) (lf 114363102478534) (lf 68727329415253)) (node (node (lf 47830836371475) (lf 16107552880) (lf 47830836371475) (lf 47830836371475)) (lf 7852204085) (lf 16443416725) (lf 3375385)) (node (node (lf 8043618172539944263826) (lf 133055269191766) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1414163272303001626) (lf 6376054863) (lf 3293511)) (node (lf 434217) (lf 47834057990151) (lf 58830516477995) (lf 3506547))) (node (node (node (lf 5301739527) (lf 100066161770526) (lf 5301739527) (lf 5301739527)) (lf 62126769446953) (lf 101553901283135817486237712) (lf 13872528070710125199416)) (node (node (lf 118208171532423) (lf 12214829110) (lf 118208171532423) (lf 118208171532423)) (lf 31339772698647) (lf 118211594469526) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 128658296356966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570860077) (lf 133056343859362) (lf 3408215)) (node (lf 127004935774343) (lf 1035945575865442438) (lf 62129722712109) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 9664225296) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 58829174317131) (lf 132507057856721)) (node (node (lf 5570256915) (lf 12885426211) (lf 5570256915) (lf 5570256915)) (lf 8855301943827363070096) (lf 133605092925651) (lf 8658067569)) (node (node (lf 7969822190145161576584) (lf 131954281152576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136297) (lf 120410684874907) (lf 3424567)) (node (lf 4362346527) (lf 1499295) (lf 1044962122311188646) (lf 3309923))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 6241755211) (lf 1666395641519685682)) (node (node (lf 117108257235091) (lf 1015843) (lf 117108257235091) (lf 117108257235091)) (lf 133603213631667) (lf 7852499029) (lf 3326211)) (node (node (lf 120407194837147) (lf 13825253454) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 105181121517887267174711324) (lf 3473729)) (node (lf 864779649745649808) (lf 680003) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 11476770955) (lf 105563585773596) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 13960339654) (lf 112434528969722038816768052)) (node (node (lf 47832447049751) (lf 102266795671606) (lf 47832447049751) (lf 47832447049751)) (lf 12685058227) (lf 1540282755446358086) (lf 3244315)) (node (node (lf 33537319477275) (lf 126458467762266) (lf 33537319477275) (lf 33537319477275)) (lf 103916399648939) (lf 1585337443887579216) (lf 3244363)) (node (lf 1482915) (lf 127007486189767) (lf 1630361895557480490) (lf 3309941))) (node (node (node (lf 1216014781417340934) (lf 113260301500446) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 106114751783085) (lf 132505178546321) (lf 136905641238713)) (node (node (lf 7896026205551422750854) (lf 117660227125306) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146124410372118) (lf 119311441666201) (lf 3260711)) (node (node (lf 2214846491) (lf 15436054630) (lf 2214846491) (lf 2214846491)) (lf 68723839311901) (lf 893029) (lf 3539287)) (node (lf 6715398561535624495238) (lf 7047094345) (lf 68727060930605) (lf 3506557)))) (node (node (node (node (lf 73735) (lf 131951059927056) (lf 73735) (lf 73735)) (lf 8560118009301034123400) (lf 99739700883462732043010058) (lf 132506990739632)) (node (node (lf 12013707411) (lf 14630469667) (lf 12013707411) (lf 12013707411)) (lf 63225878454323) (lf 133604958691475) (lf 1056889)) (node (node (lf 50029859676187) (lf 13825065027) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023577) (lf 120960977551514) (lf 3277113)) (node (lf 2214797329) (lf 35738222010417) (lf 66528037642343) (lf 3424615))) (node (node (node (lf 92919001391241) (lf 10201374744) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 7315628109) (lf 134156727894226)) (node (node (lf 954862087519248530) (lf 12886327360) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929061901273753084066) (lf 14832804051) (lf 3514795)) (node (node (lf 120407060603019) (lf 133054732320846) (lf 120407060603019) (lf 120407060603019)) (lf 7084382990303170461848) (lf 14832795804) (lf 3178821)) (node (lf 352291) (lf 1745097) (lf 136905372803241) (lf 3375473))) (node (node (node (lf 13624500363) (lf 128653330300956) (lf 13624500363) (lf 13624500363)) (lf 11879702699) (lf 62127843434573) (lf 136905641320629)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 12416622741) (lf 119311441748167) (lf 3408159)) (node (node (lf 103914654638221) (lf 136354072559706) (lf 103914654638221) (lf 103914654638221)) (lf 102816351084699) (lf 1585337443753263136) (lf 3490127)) (node (lf 98967590600866) (lf 127007083520135) (lf 129758144512202) (lf 3408249))) (node (node (node (lf 792721505079361672) (lf 126454441230366) (lf 792721505079361672) (lf 792721505079361672)) (lf 132503030849705) (lf 1728595) (lf 1121530463204868280)) (node (node (lf 10330428900450345598984) (lf 128655343566906) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416639143) (lf 1117012018962530504) (lf 3244331)) (node (node (lf 10805829787) (lf 15704490090) (lf 10805829787) (lf 10805829787)) (lf 103916399599773) (lf 57731273482279) (lf 3490139)) (node (lf 3288670247) (lf 14027399367) (lf 132507057873069) (lf 3408255)))) (node (node (node (node (lf 581639) (lf 85772107743256) (lf 581639) (lf 581639)) (lf 10994520700901422022666) (lf 120410416439435) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 15704342563) (lf 14161207443) (lf 14161207443)) (lf 63225878437907) (lf 133605361344659) (lf 1056833)) (node (node (lf 32437673615371) (lf 15435874371) (lf 32437673615371) (lf 32437673615371)) (lf 106115288719513) (lf 6241869901) (lf 3440955)) (node (lf 88521357631633) (lf 11806492703664571351088) (lf 66527500754985) (lf 3178857))) (node (node (node (lf 900812294652502150) (lf 133051108442136) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 5436465223) (lf 2007157)) (node (node (lf 30238650343447) (lf 14631157850) (lf 30238650343447) (lf 30238650343447)) (lf 3825639475) (lf 16443449557) (lf 3244303)) (node (node (lf 120409073901723) (lf 14362124374) (lf 120409073901723) (lf 120409073901723)) (lf 33539064422427) (lf 778271) (lf 3293509)) (node (lf 1400995) (lf 56630151028807) (lf 1117020816129196200) (lf 3506545))) (node (node (node (lf 94567664820362) (lf 10469998620) (lf 94567664820362) (lf 94567664820362)) (lf 1450033) (lf 7583965261) (lf 136355885252788)) (node (node (lf 118207768879239) (lf 128655075131446) (lf 118207768879239) (lf 118207768879239)) (lf 16443154581) (lf 118761685926086) (lf 3178789)) (node (node (lf 6936696433977169445004) (lf 16107044965) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026797) (lf 106994141352965631956762658) (lf 3277139)) (node (lf 10846928731713944436742) (lf 127008023044231) (lf 1062978719843958954) (lf 3539321))) (node (node (node (lf 936845490254913672) (lf 136350046027806) (lf 936845490254913672) (lf 936845490254913672)) (lf 106114751766673) (lf 63228026216531) (lf 68727329235005)) (node (node (lf 119307280507017) (lf 12483264570) (lf 119307280507017) (lf 119307280507017)) (lf 100617327796375) (lf 51133398278219) (lf 3244337)) (node (node (lf 1318945) (lf 136355683172466) (lf 1318945) (lf 1318945)) (lf 1581243) (lf 1612345848116068390) (lf 3375457)) (node (lf 3825606697) (lf 14564335817) (lf 62129722695761) (lf 3539327))))) (node (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 8560262142083443769480) (lf 13577380161132188991536)) (node (node (lf 3422740499) (lf 12215148598) (lf 3422740499) (lf 3422740499)) (lf 132504104607889) (lf 102158438002440724053245970) (lf 1056863)) (node (node (lf 7969714099905612644488) (lf 12885729344) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 121510733439179) (lf 3326259)) (node (lf 2214846489) (lf 1532079) (lf 127008828350631) (lf 3514795))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (lf 129204227498123) (lf 128656686538890) (lf 63228563054643)) (node (node (lf 10182981059645553156114) (lf 16241680498) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816485367955) (lf 1744981) (lf 3260675)) (node (node (lf 85232590957988797898440714) (lf 1015875) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 106115288703129) (lf 8389369933) (lf 3375425)) (node (lf 106113677893777) (lf 869298094524989600) (lf 108807751488355205353373736) (lf 3391851))) (node (node (node (lf 2885902347) (lf 11678220316) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 114363102478534) (lf 68727329415221)) (node (node (lf 47832446984211) (lf 16241770610) (lf 47832446984211) (lf 47832446984211)) (lf 4094074901) (lf 9003002018649834406036) (lf 3424537)) (node (node (lf 8043618172539944263818) (lf 136353804124246) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1414163272302936090) (lf 6376054815) (lf 3424585)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 1630362445917470794) (lf 3539315))) (node (node (node (lf 5301854225) (lf 102265185058846) (lf 5301854225) (lf 5301854225)) (lf 62126769446929) (lf 132505178595529) (lf 1693423836756607032)) (node (node (lf 118209782210711) (lf 105565599039546) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501828646) (lf 136903762043093) (lf 3326245)) (node (node (lf 8117414157133615890572) (lf 131956831289446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860061) (lf 133056612294818) (lf 3424599)) (node (lf 127005875364007) (lf 1646665) (lf 68726792478797) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 113259361976336) (lf 1335443) (lf 1335443)) (lf 12416524425) (lf 58829979639883) (lf 132507057660081)) (node (node (lf 5570453523) (lf 12886237248) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 118211795902611) (lf 1056893)) (node (node (lf 7969822190145161560200) (lf 133053792796736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 120960977617098) (lf 3506487)) (node (lf 2214830105) (lf 1433759) (lf 127558852591782) (lf 3342691))) (node (node (node (lf 13356032135) (lf 113259898847256) (lf 13356032135) (lf 13356032135)) (lf 6862972516324592599178) (lf 7315497035) (lf 1666395090623021106)) (node (node (lf 99516339658901) (lf 1335420) (lf 99516339658901) (lf 99516339658901)) (lf 133602945163411) (lf 6241820693) (lf 3350935)) (node (node (lf 102814874558611) (lf 126457662455886) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 121510733455517) (lf 3506497)) (node (lf 864779649745617040) (lf 811075) (lf 136904835915977) (lf 3309933))) (node (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 13893189830) (lf 112434676543674628493180980)) (node (node (lf 47832446984199) (lf 105565330604086) (lf 47832446984199) (lf 47832446984199)) (lf 12148170901) (lf 1540282755446358038) (lf 3277083)) (node (node (lf 51131384569877) (lf 128657491050586) (lf 51131384569877) (lf 51131384569877)) (lf 12550824107) (lf 1585337443887579168) (lf 3342667)) (node (lf 1417385) (lf 113812943986823) (lf 130307900334283) (lf 3342709))) (node (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 97318524526737) (lf 131955422773448) (lf 136905574121688)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 12416639155) (lf 136903762043033) (lf 3309863)) (node (node (lf 2214846487) (lf 131957099724906) (lf 2214846487) (lf 2214846487)) (lf 95507501207548606221221916) (lf 958565) (lf 3359067)) (node (lf 8486322021408760414342) (lf 5436416009) (lf 68726792233005) (lf 3539325)))) (node (node (node (node (lf 2617319431) (lf 133050571571216) (lf 2617319431) (lf 2617319431)) (lf 1400875) (lf 99740291179273090748661770) (lf 1085497268139327664)) (node (node (lf 14161191059) (lf 14631067738) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 133605361377491) (lf 8658034753)) (node (node (lf 50031738724379) (lf 14362001475) (lf 50031738724379) (lf 50031738724379)) (lf 94298575369917379513745432) (lf 120410617757850) (lf 3309881)) (node (lf 4362346521) (lf 35738222010401) (lf 62129454243913) (lf 3457383))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 1695823) (lf 134156727894194)) (node (node (lf 1237015) (lf 1425475) (lf 1237015) (lf 1237015)) (lf 8929043885775664726162) (lf 16443416787) (lf 3547567)) (node (node (lf 120409073885339) (lf 136353267253326) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 778331) (lf 3195205)) (node (lf 417827) (lf 1736904) (lf 132506789159081) (lf 3408241))) (node (node (node (lf 909820593553113227) (lf 131951865233436) (lf 909820593553113227) (lf 909820593553113227)) (lf 11879702695) (lf 5436465225) (lf 134706483601589)) (node (node (lf 87421443301511) (lf 119858981978166) (lf 87421443301511) (lf 87421443301511)) (lf 16443187381) (lf 119311441748119) (lf 3440927)) (node (node (lf 103914386137229) (lf 14630748250) (lf 103914386137229) (lf 103914386137229)) (lf 846779546229620890) (lf 1859683) (lf 3244369)) (node (lf 1368103) (lf 127008023109831) (lf 129758144512170) (lf 3424633))) (node (node (node (lf 936836693155217544) (lf 128653464518686) (lf 936836693155217544) (lf 936836693155217544)) (lf 106114751783057) (lf 50033618231379) (lf 136904768684216)) (node (node (lf 84122774184073) (lf 131953878499386) (lf 84122774184073) (lf 84122774184073)) (lf 12416639127) (lf 1117012018962530456) (lf 3309867)) (node (node (lf 10805829783) (lf 133057014022256) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 57731273252903) (lf 3539291)) (node (lf 3825541159) (lf 14564270279) (lf 15906717868) (lf 3441023)))) (node (node (node (node (lf 2617434119) (lf 86871619387416) (lf 2617434119) (lf 2617434119)) (lf 10994736873683535806474) (lf 129206509461643) (lf 1990771)) (node (node (lf 12013756563) (lf 15704809578) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 1089990970954121427) (lf 3162371)) (node (node (lf 50029859659787) (lf 15704342595) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184567) (lf 8389369947) (lf 3506491)) (node (lf 106113677910173) (lf 11806492703664571351072) (lf 66528037642313) (lf 3211625))) (node (node (node (lf 1138699) (lf 136349643374616) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 5302214727) (lf 68727597867123)) (node (node (lf 47830836387863) (lf 1425509) (lf 47830836387863) (lf 47830836387863)) (lf 4094074931) (lf 14564368533) (lf 3178773)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 32439015923739) (lf 6376087639) (lf 3342661)) (node (lf 1466531) (lf 56630687899719) (lf 1117024664621220008) (lf 3359091))) (node (node (node (lf 94568470126730) (lf 10603487262) (lf 94568470126730) (lf 94568470126730)) (lf 35737416605713) (lf 7583965257) (lf 2039929)) (node (node (lf 118209782161559) (lf 131953610063926) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 118761685926038) (lf 3195173)) (node (node (lf 8117288054694580748428) (lf 16241279077) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026781) (lf 106994141370980030466244642) (lf 3293523)) (node (lf 10847144904496058220550) (lf 963883583378350214) (lf 129207784521898) (lf 3187075))) (node (node (node (lf 7674638256168252833928) (lf 10604216350) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 50033618214931) (lf 14020102025498824900700)) (node (node (lf 119309428007063) (lf 12885450816) (lf 119309428007063) (lf 119309428007063)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3326257)) (node (node (lf 18144022470681) (lf 16241361010) (lf 18144022470681) (lf 18144022470681)) (lf 1581239) (lf 1612345298024710182) (lf 3408225)) (node (lf 3288670217) (lf 15638077641) (lf 62129722695729) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11024c1c49709b9 0x261e22c89858a76 0x112a4c4c3fd076d 0x1e424c5c44f07ea) (w 0x1fcc36947918fe6 0x5cc4c6c7270da7 0x26463f98726931f 0x1cc24c9c12102e5)) (q (w 0x1f643eb47318d6e 0x16224cbc72b132b 0x13b41db49998ac2 0x26763ec87809337) (w 0x26862a9899f8fae 0x268e0c6853d0aa5 0x23ca4d2c5950cc5 0x1df24d3c94d0242))) (q (q (w 0x1fc434449a98da6 0x1fcc3e949ab8d72 0x26be3f9877c935b 0x1df44d8c7f30fe1) (w 0x154c4dac6891367 0x15e43c887d2936f 0x1c624dcc595134a 0x26f63be89bb8fe6)) (q (w 0x71c39e877b0dc9 0x1acc3cb49bf8766 0x1f4a4e1c57f1383 0x271634489b19362) (w 0x26b438449c7934a 0x272e20d850e9393 0x113a4e6c3b9089d 0x8242df49cf89b6)))) (q (q (q (w 0x274e1ec844e93a3 0xeda4eac9890899 0x11a41db49d78796 0x276e35b86da93b3) (w 0x1a224eec4510899 0x1adc3fe49df8ff6 0x264a36dc6db0d12 0x278629c818d019a)) (q (w 0x11324f1c35f10ad 0x279e26689e58772 0x11124f4c4690899 0x37427149eb93b2) (w 0x27be20e844e93db 0x27c629b853d10e1 0x424f9c77d0aa5 0x1c024fac1bf0562))) (q (q (w 0xa8436e87018fbe 0xc2c17349f7838e 0x27ee1b0839c93f3 0x1a024fec2d70cb9) (w 0x27fe345864b06c6 0x28061fa83fd09c5 0xaca501c3f5076d 0x26ec3934a058596)) (q (w 0x28262598988940f 0x1dfa505c4ef0ced 0x218a506c7e50fce 0x1f8a507c3830702) (w 0x1e1c3c24a118d72 0x1d4a50ac72f1427 0x1e1c3aa4a178f76 0x1c36358870c8eab))))) (q (q (q (q (w 0x1ca250cc9a90aa1 0x21c250dc7e50fce 0x4d40084a1d8a7e 0x1fcc3b74a1f8262) (w 0x1c7a511c77d1443 0x1f9c38d4a258d6a 0x1dd2513c6d50e37 0x287c4774a25944a)) (q (w 0x225c0084a299116 0x4dc0978133112f 0x28843f14a299452 0x28b645780109457) (w 0x42517c88f0021 0xf5c222488b9116 0x28ce3fb86889463 0x266a51ac41d1201))) (q (q (w 0x14e4481499b89d2 0x51c0058144946f 0x21b42a38928828b 0x15242a2886e828f) (w 0x4ec0084147828e 0x1fcc3844a398272 0x28f64e482ea9477 0x1c9a4cbc9970ccd)) (q (w 0xa3c1a24a3f9476 0x290e3ec87669483 0x291e2688a458dae 0x1f4c524c7f30ec5) (w 0x293638686d69497 0x251a443c8870021 0x251e48188d50616 0x1f92527ca490ef9)))) (q (q (q (w 0xcc40874a518fce 0x1ad635a86d894a7 0x1b7a36cc4ef0ce5 0x1c4e0e387130fc2) (w 0x1b8c15186a90e05 0x295639a83b28d53 0x1b9a457c8af03a9 0x144a357c1c70d5e)) (q (w 0x27c00846e7813a 0x29662b085d694af 0x1d4252dc5390aa1 0x297e3be8a5d8fe6) (w 0x1132530c7e70ee1 0xf2c2264a6387ae 0x130c0ac80b494cb 0x1524431415985b2))) (q (q (w 0x287443742d99172 0x151c2a1893a8a93 0x107428745498a92 0xd841af885c943b) (w 0xe844c887f094cf 0x29a61b689918d12 0x42535c5950af9 0x14f44374a6d9106)) (q (w 0x14f443a4a6f8a72 0x29ce2ac887694e3 0x29de29e8a7590f6 0x186a53cc53d10c1) (w 0x123c26f4a039406 0x82430d4a7b89d2 0xffc2de4a7d840a 0x1fea53fc6190c2a)))))) (q (q (q (q (q (w 0x100430d47fb8f0e 0x1acc3dc4a8187fa 0x90c12885da9507 0x2a1e1da8472950b) (w 0x1f4c3d2c7f30f49 0x2a2e1ed844c9513 0x1f0a546c4750a2d 0x13403a47c38fb2)) (q (w 0x2a463f987be951f 0xc2549c3d90899 0x286c1cf403187b2 0x1e943f14a958d06) (w 0x2a443da4a978b8e 0x2a6e24583b69533 0x1f0454ec7e70e15 0x1efe50887be953f))) (q (q (w 0x1f4a508c99f0aa9 0x1ac43f44aa19376 0x42358c7d70d06 0x27323f4c0e501c2) (w 0x281c1a24aa38812 0x1f7c34f4aa5873e 0x71c00186dd154f 0x2aae32086669553)) (q (w 0x1f02556c63f10f9 0x2a7c17447c18fce 0x2ab443f4aaf8c56 0x1a8434f8002955b) (w 0x1a861fa83e28d3f 0x2ac635c870905d1 0x1eda559c7d3051e 0xb422647b794a2)))) (q (q (q (w 0x2ade31f862c956b 0x2ae617589c90cd1 0x1a8622786a10895 0x2aee184830b107d) (w 0x2af6458830b1169 0x1c8255fc467076d 0x178434246b78d6e 0x14ac1b386829583)) (q (w 0xc3c3334ac38d0e 0x2b1e20d89d2958b 0x1592508ca111589 0xd8448045658382) (w 0x2b2e4dd87e29593 0x107c2274acd868a 0x14402985de959f 0x2b4e20d844e95a3))) (q (q (w 0x1cb256ac5950cd1 0x14f443646b38d66 0x27c420d872d8a76 0x1a1c1af8aa495af) (w 0x1ace35987b8954b 0x207a552c2991549 0xc2c4344ad98a7a 0x2b7629e886495b7)) (q (w 0x4256fc2990c5d 0x14f44314a7994f2 0x2b8e29e887695c3 0xd123d4c7bb0f51) (w 0x1f9c3d34ae58532 0x2b9e25b84a28f4f 0x1132574c28300e9 0x34c0084aeb88ce))))) (q (q (q (q (w 0x15642e64aed81ae 0x2bc635b834295df 0x186a579c5e10c25 0x1f7c3ad4af584ba) (w 0x1d2257bc7350eb7 0x105439a87498fbe 0x106c28b4af98766 0x2bf62f1868495f7)) (q (w 0x244257fc44f1201 0xf342264b01861e 0x14f41c688689607 0x2c1e1e584e2960b) (w 0x1822584c4970a2d 0x1f643ca4b0b8bc6 0x2c3e1eb844e961b 0x2132588c53d10d1))) (q (q (w 0x28f43324b1386ce 0xac01784e4947b 0x2c5e25d83b6962b 0x2c6e5008b1989be) (w 0x21a458a8a390a2d 0x223c29b853d120a 0xf2c2224b1d946e 0x122c4eb844e963f)) (q (w 0x14dc29d89051202 0x2c4258eca37163a 0x223c1eb81f1071e 0x2c160178b05146e) (w 0x2c14590c53b1201 0x26b64d68750960b 0x126427280e11621 0x2412588cb05146e)))) (q (q (q (w 0x445888b238a6e 0x28d44824b11911e 0x2c4451ac5370a76 0x28242714b11963a) (w 0xac5828a37162a 0x2c84582844d1622 0x186410685bc960b 0x12f41db420d8c26)) (q (w 0x2c8420d8b229623 0x14f451c8868963b 0x143451b84e507b2 0x14c44784270852) (w 0xf642724b1d963a 0x138c20180309643 0x12644eb83b7145e 0x144a018c41d0916))) (q (q (w 0xfdc592c3b70976 0xc4593c4e509be 0x14ec4808b1d160a 0x1dc2018cb23146e) (w 0x14ec57f4a9d953a 0x12d41db4aff8062 0x19dc16b865a960b 0x2c1458d4b1d8cde)) (q (w 0x112c594c3cb0a2a 0x240443483d91472 0x14dc29d853d120a 0x223c0188aff146e) (w 0x1fa451a89ce8063 0x240429e8869111e 0x4ec28b80310a76 0x14f443487e9146a))))))) (q (q (q (q (q (q (w 0x242a018c031111e 0x1372447c9090ab2 0x14c2254a358886 0x2bfe31e866e9473) (w 0x19bc33982110b75 0xc60188b229657 0x2a5e3438a970d09 0x1132591c7a90b95)) (q (w 0xc451b4b2d87ee 0x208e41180108063 0x1ae635c87e30d09 0xecc0018aa70e69) (w 0xa4414b8aa8946f 0x2cbe16d865c954f 0x143a0e4c1c90021 0x151445d4b318966))) (q (q (w 0x1adc1a24b339172 0x22ec29f88bc966b 0x22c41848824966f 0xe601c83b69673) (w 0x244a59dc53b1171 0xf7a59ec68f0d3a 0x118c2a94b3f87ee 0x1ef63c387bc9683)) (q (w 0x27b25a1c49709bd 0x130431a49ed9336 0x2d1e2488513168b 0x19ca5a4c41b0889) (w 0x137a5a5c66f0422 0x71a5a6c4e507ee 0x161c2b246a98d52 0x2d3e3f386d48b0f)))) (q (q (q (w 0x26c634489b10ccd 0x26d42a74b518c7e 0x2d5653087f496a7 0x147c5abc68909fe) (w 0xba25acc5370d1e 0x11f414c8501153a 0x102c2088a36953b 0x10462b086348817)) (q (w 0x144c2878053084d 0x1a441b6839e96b7 0x1a5c4cb839e96bb 0x13fc35c876e932f) (w 0x136c26c84c696bf 0x164c31e866296c3 0x171a5b1c5890c6a 0x16a430d4b658bc6))) (q (q (w 0x1344527855296cf 0x2d3e5a7877096d3 0x2dae09085031326 0x2db623f8477146d) (w 0x1eec5b7c7f90d11 0x17da3cbc79716e3 0x2dce30d8613049a 0x2dd63ba878713bd)) (q (w 0x2dde2a783970ccd 0x5ca4d4c9a90aa5 0x122c2124b798226 0xf5c2724b7b876e) (w 0x2dfe28f850296fb 0x1a0a5c0c4090895 0x153a5bbc63f16ee 0xea5c1c5011446))))) (q (q (q (q (w 0x1c943a7403b841e 0x83e00184170d5a 0x18123dec7bd0f09 0x16fa5c2c59708be) (w 0x195c32981d50bea 0x154c52f8440970f 0x2e26058884694bf 0x7525c5ca4d05d1)) (q (w 0x3044124b8d8bea 0x1d9c4ce854e971f 0x26a64d48172933b 0x5ca5c8c4590c09) (w 0x2e4e0668a47948e 0x162a5cac05900ad 0x2e660f18b978b5a 0x232a5cdc4570aa5))) (q (q (w 0x2e7e5a98b9d8a3e 0x20925d0c183108d 0x5944234ba3830e 0x19fc340852306b2) (w 0x1a243fd876a974b 0x264a5d3c4d10ff7 0x1fd43444ba98db6 0x2eb62958b529757)) (q (w 0x2ebe4318ba91165 0x2d4a5d8c0b70211 0x1f9c3fa4bb38a3e 0x2ed634487f58fca) (w 0x232c28f8bb78cfe 0x1cfc1d94bb98c7a 0x110439284530e7f 0x166c0ee840b0de2)))) (q (q (q (w 0x15e42bf847f0b3a 0x1d9c3ca8753099a 0x1fe42ab87d90f76 0x2ee434486350fee) (w 0x129c45f8881116e 0x4244124bbb8786 0xc04078817d177b 0x1d94333854f09a2)) (q (w 0x1f943f387d50efe 0x1314465851f0cfe 0x153a5dfc63d097a 0x2e840b94bc1973a) (w 0x1a025d0c111026e 0x2f163f98bc38fc6 0x7542fc81e5172d 0x1624017858a972f))) (q (q (w 0x195c5cb81cf170e 0x2eba5e3c5610c6a 0x2f264318543030e 0x1b6c0b94bcb870a) (w 0x39c5e588248db7 0x12f426f80b701be 0x83c5ba85049797 0x1d842438b830a3a)) (q (w 0x2e400186ad0e4a 0x20945e481870176 0x220445b84df09d2 0x14dc26484a70b82) (w 0x2ee45988630242 0x2dc06f8bc91049 0xfc21b838d0176 0x83e3cb85788177)))))) (q (q (q (q (q (w 0x423cbc8c50b2a 0x18e415782ad0176 0x2ee30f88831796 0xaa45a58b8d1655) (w 0x2f2e5028672971b 0x18e426f809b171a 0x2ee25c6c65309ce 0x1c225e6c5e10a6e)) (q (w 0xba42a78709935e 0x2f3e05e8187135f 0xe7c50dca1b0d09 0x22d25e8c361032e) (w 0x22cc5e88bd3941e 0x2f565e788630712 0xa3c2f088cb0a3e 0x13a4412830f0a6e))) (q (q (w 0x2f5e5e686391162 0x22d455e818d135d 0x232c28f837d1162 0x11ac2fc49af8a6e) (w 0x62c0e988050896 0x218c4d78baf0566 0x26be29b828f1106 0xe2445a8bd11165)) (q (w 0xc3c465851f0706 0x17844d780db104a 0x137c04d80b71162 0x23245e6863917ae) (w 0x22f405d8883171a 0x1836306866e8177 0x26be45a83611165 0x2ee05d83e3089d)))) (q (q (q (w 0x2f4c2a08197173d 0x2e3641280eb02d2 0x2e3415680e71791 0x13a431c88250136) (w 0x139426e80b7097a 0x13c45c784d081cf 0x1e542bc85930cde 0x1a243fb87d90ece)) (q (w 0x23041e185411162 0x13c44124b8d8ca6 0x218c5cf8b2b030e 0x19c25c7c38d0a82) (w 0x17d40ea82ef0b6a 0x220c5c682a5171e 0x18d431c85570ca6 0x1e1c3b54b8d8ca6))) (q (q (w 0x2e3e0668ba68ed7 0x22cc3f883610d71 0x283c1c48689116a 0x2e7e5c786b990c6) (w 0x232c28f85411162 0x2eea5d3c5e10786 0x17842a0886300d6 0x1a243fa8684975f)) (q (w 0xb7c1c68bae8feb 0x8b44fa4ba7974e 0x23245d388ba975f 0x1fc41b08bc49777) (w 0x23025e2c689116a 0xd8459a47978f2e 0x218c45a87fd0242 0x2cd61c6837f0d12))))) (q (q (q (q (w 0x2eea5c4cb89098d 0xf8407388bb171a 0x230445e80bb1172 0x39e22884408177) (w 0xd245c6c6b70ff9 0x2b2c3424bbb8d12 0x5044598367068a 0x444147809f0022)) (q (w 0x18e44418a1f108e 0x143c28c84c11196 0x2ee2f080bb0a2e 0xf8404d841f0021) (w 0xbb250fc4dd09be 0x22c45df85770996 0xabc04d866309fe 0x443ea870b0ede))) (q (q (w 0x1f8c20f87e70fe6 0x2e9c33f88b90fca 0x10242f088830a3e 0x232431d828f0c7a) (w 0x173c31a88cb0ca6 0x2b2e4e388c48aef 0x2cdc45e85771181 0x295c28945779176)) (q (w 0x130450f85770842 0x220c31a863b097a 0x2d7205dc0bb0b9e 0x1c422bbc7890e62) (w 0xba43fe87118e66 0x3041878ba78d12 0x2d4c0c386b89793 0x137c27488250a3e)))) (q (q (q (w 0x137a5e6c5e101d2 0x2f525ebc4dd005a 0x17845e688b1061e 0x139c46484e9104a) (w 0x12f431c828f0a3e 0x11125e6c53717ae 0x2ee25eac3b908a2 0x2cd44594bb98bc2)) (q (w 0x18e41478b35855a 0x22f45e68b371772 0x26d42a64bb98176 0x112c5edc45117b3) (w 0x22e41e18b9e97bb 0x22c42f0851f17ba 0x2f3445d8b371772 0x2e7e46080bb117a))) (q (q (w 0x218c5078389135d 0xe141bf89ae9773 0x2e7e5cf88ca935f 0x218c55e80cd174d) (w 0xacc458838906fa 0x2cdc59a828f1106 0x2f5c46488cb1176 0x195c25e8653051e)) (q (w 0x2e7c2e786350c76 0x2cd605d8007117a 0xd440a181690d71 0x232c2f08007000a) (w 0xd9c1a24b9f8a72 0x2f7622588b8979b 0x2f5c31c8b9f1175 0x146429784bb0982)))))))) (q (q (q (q (q (q (q (w 0x2cd405d85170a1e 0xacc1bf8bc4973f 0x2ccc44183511166 0x195c25e8bd71196) (w 0x18d431d8b470c7a 0x2cd45cf85cf0836 0x2ee05d80070bc2 0x2cd630287bd0a99)) (q (w 0x17e40ea8b990565 0x2e662b08247175e 0x7b25cfc2ed1161 0x15845c3858b05fa) (w 0xbec0eb8b9e85fb 0x73c2fc85ad0b16 0x1f943f3870b05fa 0x177c0278053174a))) (q (q (w 0x2dc04d80111732 0x220c5e385e109be 0x131425e86570c7a 0x232c31d828f0982) (w 0xbf605d85610c6a 0x7b420f82af0021 0x177c2c4858b07be 0x15840e78247170e)) (q (w 0x1fbc38882ec8fcb 0x147c5df867f016e 0xee40eb81e31162 0x7542d685890b16) (w 0x22ec59b87e50bf2 0x2f1c2f088bd05fa 0xa3c32b863d1106 0x232c32988c90c76)))) (q (q (q (w 0xbf605d85610c6a 0x2d1c287805314ad 0x18d431d84c105fa 0x220c05d8561178e) (w 0xbf634c88c48177 0x2ec3f2c68f1195 0x2f5c1f084dc8177 0x295e3be854c8fdf)) (q (w 0x19da5c3c37f1169 0x2c342bc43238646 0x2ee05d83b69733 0x1404511ca230aa1) (w 0x22d45cfc121031a 0xe341bf88b310c6 0x218a5d2c537070a 0x2dc43dc4bbf831a))) (q (q (w 0x2ef25e2c60516e3 0x3345dc40f181e2 0x1fb43b18685099e 0x1df445887870fe6) (w 0x11442a68ba50f0a 0x147c34785370bc2 0x5340b08846977b 0x14040be83590222)) (q (w 0x1f8c3b98bc10d0a 0x1d9c3f987d90efa 0x22e41e184cd0ec6 0x12d445d8bbd0896) (w 0x1a3c28f848d0972 0x11d42f088cb076e 0x53629b88c10176 0xf0c5e0c44d1171))))) (q (q (q (q (w 0x1d945de84cd0772 0x147c27f87710fce 0xedc24688bb1196 0x11d429b814d0812) (w 0x5ca0a6c8c10176 0x12441db4bc7819a 0x2ec0a68bdf917a 0x1e2c3ef8734829b)) (q (w 0x1dec3e647358766 0xecc327873d17c3 0x2f962ca857897c7 0x2f9e3c08a43099d) (w 0x19da5f4c2ef0ce5 0x2fae2d8858b040e 0x177a5f6c4b7076d 0x78c2c54bef845e))) (q (q (w 0x2f843a24bf18b62 0xb2401083c90c9a 0x1334267845908be 0x1f8c3b2854d0cfe) (w 0x1dc43f987e70efa 0x102427f8b5f0ede 0x17e445d82470bbe 0x147c1db84a7091a)) (q (w 0x187c45f88b70a6e 0x15c405d84750bc2 0x197c462814d0ac2 0x1d1605d88cb17be) (w 0x2f6239cc7390765 0x1edc33f476f88b2 0x2ebc15947718c0a 0x107c1ef47b783c6)))) (q (q (q (w 0x16242c5802f0022 0x73c12385bf0bbe 0xa941ed81ec8fcf 0x16fc0ea85890b16) (w 0x162c1ed87b697c3 0x1ede0e885610b12 0x112c3f9845114ad 0x16441dc84cd0ec6)) (q (w 0x220c5f087b70412 0x295e2b085df0a6e 0x2fce2c5802f07bd 0x2cd42c98bf58b12) (w 0x16425fbc8b908b2 0x440f28bf987b6 0x2f8452b81e5883e 0x231423a85e117ee))) (q (q (w 0x12dc31b88bb0a6e 0xedc24a848d0fce 0x5342b087450176 0x5f42a94a579106) (w 0x1fcc228815f0efa 0x1d8c2258051009a 0xee41ed84cd0022 0x177c3db82090b22)) (q (w 0x15845f081e50ac2 0x1eec3b484cc83cb 0x18142c887b90772 0x2fd42c985bf0412) (w 0x211c0f288b908b2 0x18dc3f38a570a42 0x12e425b84b51176 0x220c1db8495091a)))))) (q (q (q (q (q (w 0x158405d84750bc2 0x14dc3a288c5029a 0x16244e8859083cb 0x2ec0f28bde8e8b) (w 0x1ede2d4866e83cb 0x443dcc41f0895 0x10945f747e79516 0xf7c0f6859093a3)) (q (w 0xa9415489d1000a 0x15845fa85ad03aa 0x220c5de87e693a3 0x18dc4e888bb1196) (w 0x124424684b7117a 0x7942fa83b7092a 0x158405d84751106 0x2e0205dc7e5029a))) (q (q (w 0x153427f814d88a2 0x1fcc3ec877d0ee6 0x2ee20f2c7630ece 0xd0c1a487e78242) (w 0x295e5d1886293a3 0x220c00887e901aa 0x62c0cc8bd28fd3 0x176a5dec8051747)) (q (w 0xe244594be18812 0x2fde31e868297df 0x11225fdc63d0cfd 0x48428144498772) (w 0x1344527854c97fb 0x1cf639e83b2949f 0x18d25ffc5430d11 0xb4432e4c018aae)))) (q (q (q (w 0x19a2601c6350c76 0x267c33149c5938a 0x301e55e839e980b 0x2f4a604c1830a9d) (w 0x2d4c605c187032e 0x169a607c825181b 0x30462bc857f03f6 0xe7a609cbdb0419)) (q (w 0xe3445a8abd0332 0x11fc23b840a982b 0x1104266859b003e 0x1d443b185790afe) (w 0x1df43c387f30f32 0x1a542a68a4f0f0a 0x2bdc1d947638786 0x8b417d8bca8f33))) (q (q (w 0x26c50f80110bb6 0x220c27384df17ae 0x232c28f8c0c949f 0xbf459584f1104a) (w 0xa1c40242fd8ca6 0x2bde0c6818b116a 0x2c41f18029020d 0x211c22684f115da)) (q (w 0x22d40cb8193104a 0x5f457b8863141e 0x112c20f8bb31106 0x13ec59b82fd0c32) (w 0x27444594aed8176 0x27461478217069e 0x2eca606c4f10ce5 0x2bb423588051746))))) (q (q (q (q (w 0x2bb627d8b3705fa 0x164c20480e70c25 0x1d4c4e885790bb6 0x1f643dd87210f2a) (w 0x1ff43fb87f90e66 0x2bb445c83c30d12 0x2cdc46088bb05fa 0x1dd2073c0bb09f6)) (q (w 0x1a3c07342fd8f0e 0x155c05d8a4f1196 0xedc32986390c6a 0x1e560a0851681cf) (w 0xbdc50f80111796 0x137c5eb86730136 0x2fa45e54a4f89ce 0x143c1a7809f0976))) (q (q (w 0x2ee2576c5db0a2e 0x1d9c1a284d1017e 0x1fdc39987d90e42 0xd4445986890ffa) (w 0x13c428988250222 0x83a3b3c28f0976 0x1a3c3b3866f0b26 0x106c45c83c31666)) (q (w 0x220c52788bb15da 0x2e34344420f9182 0xd545dd88b28ecf 0x176c28b82170222) (w 0x83c46547f7851e 0x18e405d80e7117a 0xedc32986350aae 0x83e2c9857881cf)))) (q (q (q (w 0x2302527c0cd05d1 0x2ec6098acb9596 0x147c31e80e71192 0x8344624aed9196) (w 0x261c4d689a4971b 0xc0405b80f0935b 0x1f4c3b4866709a2 0x1d4c0be87f30f76)) (q (w 0x11442208a5f0ea2 0xf0c4d688c5041a 0x106c45c87ef1176 0x2bb445e850f0812) (w 0x230407388c90176 0x130426284bd0c7a 0x272c45e40f1876e 0x22f40bc8512935b))) (q (q (w 0x2bb626f853715c2 0x2bb459b89cb1665 0xedc25e84c101e2 0x302c5d989ac81e3) (w 0x114422c8b8c935b 0x1fc43f9877d0aa6 0x26b445c8c0b0d12 0x232c073899b104a)) (q (w 0x26b605d83b70976 0x1fcc3be89dd0a99 0x1e5c34483b90fe2 0x62c5a947f18a3e) (w 0x283c5dc8c1495db 0x1e1c3978aed10c6 0x11ac2a688050f0a 0x147c3f8820d08a2))))))) (q (q (q (q (q (q (w 0x22f43c2c8c90176 0x232c31a85571396 0xedc07380f10976 0x114428f87628fe3) (w 0x220445b8797041a 0x23041e188c9117e 0x11443a984408ec7 0x1e5c3fc820d0f76)) (q (w 0x22f428784090d12 0x1fc445c83c30ec6 0x12ec46589ad1176 0x39c46483b70176) (w 0x3c431a85571182 0x11044e88be08ec7 0x1eec22887210ea6 0x1ff43fc820d0e66))) (q (q (w 0x23241e186890f2e 0x2c426347219182 0x1c843c288b88ea7 0x155c31c80e70176) (w 0x1c8645d80f10c6a 0x232a3b3c7670689 0xe940ae47218e42 0x131c23585330512)) (q (w 0xb3c166879714fe 0x89c159844b03a2 0x176c1168051009a 0xbec1dc8a1f0022) (w 0x13745eb87ef0136 0x220c27d872109be 0x39c46483b70176 0x3c431a85570c72)))) (q (q (q (w 0x14ac5c443a58ec6 0x1fcc3be854d0a32 0x11046058751104a 0x1e5c106845114be) (w 0x23241e187f70812 0xaca263c8bb1182 0x50c117838d03a6 0x145c1a78051013e)) (q (w 0x272c20d852f0bb6 0x1fbc26388ca8e43 0xe9445e87211172 0xedc05d88830ec6) (w 0x18d42ab863901ce 0x14dc45e43a581e2 0x18e41d28b3b0e42 0xedc05d888301e2))) (q (q (w 0x153c4de834481e3 0x131e0c68121074b 0x10922bbc5770a9d 0x175c2ea872180aa) (w 0x1d8e06688b08ea3 0x1e162ab84090ba9 0x147c5ff89b30aa1 0x232434a80f08f2f)) (q (w 0x2d5428040e781ce 0xf0c22040f18d12 0xd34121822e8f77 0xd541a488b2869b) (w 0xa3c10b8b470222 0x2fd42c9866286ab 0x1c741aa47f19192 0x2f5c3f887d70fb2))))) (q (q (q (q (w 0x220c5a3809f0022 0x194c25e863b0c7a 0xd5602a84250c6a 0x1dd434187e716fd) (w 0x1c7c3f987870fc6 0xd3c4e888b30e32 0x137238cc51f0a6e 0x1c6445e471d87ae)) (q (w 0x296446583550836 0x102431a863b0c7a 0x39c05d85610baa 0x16a430940e7876e) (w 0x39e3f280e686ab 0x158a38cc31f0ce5 0x6fc15c45638382 0x7b60dd81ec8573))) (q (q (w 0x159a0f8c1bb03e1 0x6fc15b45678382 0x8be0de822e856f 0x7ba118c1bd0461) (w 0x6fc15a41ef8376 0xace0df82b2856b 0x2cba3bac1bf1409 0x6fc1a647d78982)) (q (w 0x87e0da821e869b 0x168a3f3c6931349 0x15bc32745a38ad6 0x1fce34e89a28c9f) (w 0x105a20cc3ab0831 0xeac20a44178756 0x16962b585a4882b 0x19422d3c56b0b4d)))) (q (q (q (w 0x15bc32646518ade 0xa8e0db82a28c9b 0xa7a150c1b70541 0x6cc0ee429f836e) (w 0x17ce2b685f283bb 0x12222f8c56d0be1 0xeb42424489875a 0x121e1d68486890b)) (q (w 0x77a10ec1b50439 0xea41e441df8366 0x15760dc855c8793 0x157a2adc1b90ab5) (w 0x35453d455f8372 0x1fe634a8ac48fef 0x2dfa441c5431325 0x1a4c4dc49938a6e))) (q (q (w 0x269634c8b409347 0x28424d6c1b713ed 0x14e45b449b38d2a 0x102e1d5840a9373) (w 0x2eca4dec53b14bd 0xeb45b649d18a6e 0x26a629e89a893ef 0x2e0a502c6991669)) (q (w 0x1a445344a118a6e 0x1e5e29e8796943f 0x2e8252fc53d179d 0x1a5c4f94a698a7a) (w 0x29ee0048b9693e7 0xa355c6ab0005 0x1a8c00146ad8d5a 0x1a9635280028d47)))))) (q (q (q (q (q (w 0x71a001c6a70005 0x1b7c0e346a78dba 0x1b7e37081c68dbb 0x71a370c6e3038d) (w 0x1cdc1d941c78dca 0xece39d83b28dc7 0x1a221f9c74707e5 0x1f6436346898ffa)) (q (w 0xfce3ec83f28d8f 0x1b2a364c7870d91 0x1f7c3c546cb8e66 0x1cce3ef87408dcb) (w 0x1bca374c7df0dd1 0x1f843a546f38fbe 0x1a8e3f086a28e6f 0x1b8a36ec7e10db9))) (q (q (w 0x1f4435246e38fc2 0x1b7e3e886de8d4b 0x1bb239cc7d10e71 0x1ecc3ac46ed8f66) (w 0xe3d980028e77 0xeca370c7b30dc1 0x1dec36843b38f66 0x1d063bd875e8da3)) (q (w 0x1cf2355c77b0d55 0x1c94378473d8ef6 0x1be639286f88de3 0x1c1a37fc7250dfd) (w 0x1c9435647078e4a 0x6ee0dd80108d5b 0x420e6c1cd0021 0x6c400841c18382)))) (q (q (q (w 0x6f60de80108363 0x420dfc1bf0021 0x218400841cb8396 0x1d1e44d80108e4b) (w 0x423a5c8a70021 0x211400847599146 0x1dee45580108ebf 0x423c3c89f0021)) (q (w 0x240ea40119006 0x3600681d48013 0x1572007c00f03a9 0xebc2ad41d5875e) (w 0x15761d7855e8ab7 0x156a0eac56903a9 0x15a42ae455b8ad2 0x157e34889fa8abb))) (q (q (w 0x2daa3c5c547178d 0x1a3c4e847b38a86 0x1f662a38b8e8fa3 0x1e5a3efc53f1539) (w 0x7ac15947978d1e 0x1eee20787ba8fc3 0x9340e785bd0c35 0x45c5e645bd8bee)) (q (w 0x200e17987748ffb 0x6fa422c5630c69 0xe7a430c00d0012 0x45c423489b86be) (w 0x12840518636913f 0x166c2ce89be9147 0x22ae4d58726914f 0x218a4e8cb710c11))))) (q (q (q (q (w 0xe3445849fb871a 0x29fe05f80c110c6 0x133a54ec6ab0e09 0xd12525c6671496) (w 0x2bb61af8ac58226 0x27da597c71105d1 0x12d45a24b338082 0x18dc25b863a966b)) (q (w 0x2d061bf88b0966f 0x2dba5a2c5810899 0x230c4628b650f52 0x32c06286ac96ab) (w 0x2dae1b586ae96d3 0x45c3428a2b0a05 0x1eda515c3670a46 0xeec51b4b6d8ca6))) (q (q (w 0xf6c5364b7f878a 0x2e2623a8c009707 0xe825c6c8ab0745 0x8043574a1b9436) (w 0x2e5e53188b8971f 0x34007800914d9 0x2ece23a86389743 0x26fa5e3c0b702f5)) (q (w 0x178c3fa4bcb8432 0x2dca3fac8c3118a 0x97450d4bcd8b52 0x16a4309861b0bc2) (w 0x2f3e2f188c49437 0x1d8e507837f0ec5 0x10524e8c5e313a1 0x2ffe2e48be98092)))) (q (q (q (w 0x211c1b081371165 0x144a600cb5d073e 0x30560888c1388ea 0x1a0a60bc4830815) (w 0x178433f4c19976a 0x3076398839e9837 0x2e82525c0c11495 0xe7a194c329065e)) (q (w 0xf8c226432f9156 0x189434148ab800a 0x113c1dc84d2983f 0x308e2f085d49843) (w 0x30962ef82470bf1 0x110c2b28c278baa 0x133a614c4dd0e3a 0x8ec4df4c2b8182))) (q (q (w 0x1a044ff859f0b42 0x1ed43f186050c12 0x292e1878a4a985b 0x1eba617c73d0f41) (w 0x168a618c5f10e7a 0x2d92619c6dd0f3e 0x18fc2ac87e71512 0x30d64f284d09513)) (q (w 0x137c5eb809914d9 0x143c2898053186f 0x133261dc48b1873 0xee456949cd939a) (w 0x30fe286844a987b 0x26fa620ca8b14d9 0x1812621c5ed0bd6 0x10242874c458bc6))))))))) (q (q (q (q (q (q (q (q (w 0x134c2208c4788ea 0x28cc4ef8a430eaa 0x312e20d8c269893 0x19ca626c47509bd) (w 0x31461808c4f8c7a 0x1dc217cc2f909bd 0x164c3094c538c7a 0x11d426e4c558cc6)) (q (w 0x28844c384ff0772 0x11443094c5794ba 0x171c11c85f298b3 0x31763cc848698b7) (w 0x39c62fc48d076d 0x2d5e2078b5698c3 0x133427f84390a99 0x277c5218a611426))) (q (q (w 0x168a631ca331756 0x26c43318c658406 0x22cc14c88b098cf 0x11f46314c69871a) (w 0x31b606d84de98d7 0x5b6636816d10c5 0x31be2ea840909fd 0x31c6073856108ea)) (q (w 0x153a639c76f1189 0x31c41064c759816 0x31de1408ba098e3 0xe7a63cc1971049) (w 0x294433f4c7b832e 0x182c0fe866498fb 0x2e944584c7f8b42 0x32062f1867e974b)))) (q (q (q (w 0x22d2641c51f0edd 0x320c4654c858ec6 0x137404e84a49907 0x32261e88c8789c6) (w 0x19fc341823f0be1 0x17c63d685f09917 0xf443d6c5ab0b11 0x323e2c98af2991b)) (q (w 0x18fc648c6630cfe 0x294451989951196 0x284c2a684511756 0x320c46288c913be) (w 0x32261da8c889927 0x1622649cb9d1925 0xf442714c9587a2 0x32662b08c8c992f))) (q (q (w 0x184a243c08d090d 0x185264dc3f907ea 0x138a64ec61907fe 0x327457b886301b6) (w 0x2ea64fcc611936 0xe8c45a4ca19932 0x264c24384fe9947 0x13ec2b08750890f)) (q (w 0x329e143861a994b 0x71c1b58ca9916a 0x10e42bc85930b3a 0x1d743c684870aba) (w 0x116c1d9873d100a 0x192c324845108a6 0x284c33f86850a9a 0x277c5868a6114a2))))) (q (q (q (q (w 0x23041f38a331756 0x170465080bb1196 0x231c44088b7117e 0xeda243c5e10992) (w 0x13b40b64ca1894e 0x31746508c0b104a 0x1534046845708a6 0x11d45308a130a06)) (q (w 0x2d5c5d589df16a6 0x22fc24388c3081e 0x31c20b6c4c9116e 0x2984509854d08a2) (w 0x23240b68bab13be 0x1dbc4628c93118e 0x327c1c68b38890f 0x100443188b50cd2))) (q (q (w 0x184c57b82870b26 0x116c40288c9193a 0x2654509854d08a2 0x121c51989df16a6) (w 0x1dbc462816d118e 0x3152243c8c91926 0x115c2298c5d0956 0x140c2a6808d08a2)) (q (w 0x277c4ca8a611426 0x103c5ab8a331756 0x13240b684871186 0x324c46488b7117e) (w 0x300a0b6c76f118a 0x10428144878ac2 0x15fc00f840b0d3e 0x29543c6855d09a2)))) (q (q (q (w 0x284c2a684530e7a 0x277c5218b0d14c2 0x11dc23f8a331756 0x230462ac3c318c6) (w 0xed41f3848718e3 0x22dc45f85c10176 0x11d464988c71102 0x327e0b688bb18c6)) (q (w 0x32ae1e2801909a1 0x11c22b845313ee 0x284c28185cb0a9a 0x277c5218a610f4e) (w 0x230c2078a331756 0x220445f85e1193e 0x27de0b688bb18c6 0x1d4462a85611181))) (q (q (w 0x22fc2e080e707ce 0x13ec21b8881116e 0x31566318475118e 0x295465580410d3d) (w 0x140c2a6845708a6 0x277c5218a611426 0x230c2078a331756 0x11fc23b89f718aa)) (q (w 0x22fc0b688bb18c6 0x5b66498881116e 0x17524fbc0db02f5 0xb143274c558ac2) (w 0x5b2649c6630cd2 0xf442c7416d973a 0x1cfc03486ac973b 0x32b622b8453193f)))))) (q (q (q (q (q (w 0x7e400a82e503b9 0x166c1f9857d0cd2 0x22fc37683b308ae 0x7e64ca8b0d116e) (w 0x1cf40e3836b1909 0x1a04101859b0586 0x122431f8b510cc6 0x232c29381f90eba)) (q (w 0x220445b88bf0bc2 0x12a45d58a51132a 0x290c26684d10112 0x11021f9c3c31466) (w 0x1ab2376c431085a 0x1104402804500ca 0x22dc309845108da 0x114410640659102))) (q (q (w 0x643564c858ae2 0x3212657c441008a 0x13340448caf00ca 0x220445d83c309a2) (w 0x164c2cd873f116e 0x1224465863f0cc6 0xfcc37681f90eba 0x133426884a90112)) (q (w 0x277c52189950eaa 0x22dc45f83c31466 0x19645d816d1192 0x714101864f1361) (w 0x1e7c3e68c930b46 0x28cc4ca86e30e7a 0x13440448488838b 0x164c64941f9899a)))) (q (q (q (w 0x75437285890f92 0x5ea1f9c5571182 0x5bc43185a3825a 0x122465787608c9f) (w 0x122626684d10112 0x1584461843f0b8d 0x28cc4ca847516c6 0xee44638bab0f4e)) (q (w 0x2ec2d5899896c7 0x321657b8bb88177 0x10e405d85c71185 0x1d6c0ea81f90772) (w 0x115c39e8a550f1a 0x178446088b7117e 0xeec24440bb918e 0x26546334caf88ae))) (q (q (w 0x5f43274c679466 0x4b428a464f816e 0x2d8c32784ce9963 0x10f42a98c670cf6) (w 0x14ac0ea81f9108e 0x7143cf878d0eb6 0x22fc371873d14aa 0x22f450988c10bf6)) (q (w 0x290c4ef8755195e 0x71645b88811466 0x193c1f98b63099d 0x1bb442385530772) (w 0x149c29484350862 0x290c46088bd038a 0x284c3aa8a33132a 0x1e7c63341c593be))))) (q (q (q (q (w 0x193c26843f38dc6 0xfcc22b83bb0aa6 0x14ac293863f108e 0x22dc45f81c51196) (w 0x22ec0b688bd1192 0x28cc52180650bf6 0x232a032c9df1426 0x1452032c0650a4a)) (q (w 0x7e20e2c1350842 0xf9c1d945298f32 0x7e423a875d01ce 0x231c45b88bf099a) (w 0xedc24880e68c9f 0x2d8e09685128f33 0x31943334cb390c6 0x2d0445a4c658cc6))) (q (q (w 0x1b8c3cf8c649683 0x1e7e04e8a6c8dc7 0x17b4304823b0d01 0x156c31582bd038e) (w 0x198c2cf873d0f1a 0x1f0c31f8b5118fe 0x2eac5288a33132a 0x198a2f6cb6f1506)) (q (w 0x266263fc6050cf6 0x17b4463864f0772 0x220445b88bf0b82 0x32d64608a331486) (w 0xe6c161823b06dd 0x18fc5a88681185a 0x71c4ff821c86df 0x2d542e48413046a)))) (q (q (q (w 0x178c304836f03aa 0x22dc45f8cb51186 0x29443d389ab1102 0x23145b78a831756) (w 0x1bd439185950f1a 0x16842cf87390e7a 0x149c2928c7f0b26 0x265445b88bf0a56)) (q (w 0x154c5b78a831466 0x231422c89df1426 0x31fe0988a6c985b 0x22ec0328c2d1195) (w 0x14b2032c16d1192 0x18d2296c7390ef2 0x155c2c4477988ea 0x23c2424c2d8c52))) (q (q (w 0x39a65ac62b0c52 0x30da65bc4971932 0x143c28984211336 0xf7458a858e9973) (w 0x144c210813114da 0x29b265dca9b0a1e 0x143c28a8499026a 0x159c2c483dd197b)) (q (w 0xfac22084091976 0x198c1f384570b26 0x22fc30f863f07e6 0x1d545198995116e) (w 0x32ee2b885fb13be 0x2d6a65fc0dd09c9 0x32ec4638497196e 0x19428c88c9086e))))))) (q (q (q (q (q (q (w 0x1494293816d117a 0xe8265dc52b108e 0x71c1b58681047a 0x152c4028ca90622) (w 0x220445f845108b6 0x110402284189953 0x32a465a85730ab2 0x1cf452a874d0eb6)) (q (w 0x164c2ce859b0e72 0x22fc5a8863f0cc6 0x1f0c3448731116e 0x2eac5288a33132a) (w 0x149429389df0eaa 0x32a64cd88248ae7 0x5cc03486ad0172 0x22fc22b854b0e7e))) (q (q (w 0x14942938881116e 0x32fc4124cc18026 0x154c22081870772 0x218c5368c371982) (w 0x44409680530262 0x125c28785130812 0x32fe29588470a32 0x11641f985731189)) (q (w 0x149c45b88bf08ae 0x23021f9c63f0a4a 0x13244648cbb0ae6 0x1d545098cbf118e) (w 0x19434489db13be 0x18222b9c16d117a 0x1ce42f1872306de 0x23143f3859f0bda)))) (q (q (q (w 0x198c1f985530ae6 0x149465f88c70c7e 0x22dc45f852b0a4e 0x5b445e88c91102) (w 0x276c4d580650992 0x294451989950d12 0x277c50987551756 0x1964658b6f1506)) (q (w 0x1fa407280dd14ad 0x10d421685c686df 0x15ce24b8c3887e7 0xd6445a8287074d) (w 0x1a0c5bb83010bdb 0x20144658b510c7e 0x284c0be854d08b6 0x277c5a9899514a2))) (q (q (w 0x23144648a331756 0x1e8a391c0650ede 0xf9c61947e78d5e 0x1fc411f82c30406) (w 0x19fc34186630cce 0x23044648881117e 0x26642d587988fd3 0xee4324864e8fe3)) (q (w 0x23242b087f10fd2 0x230446388bb117a 0xb0c35747e9918a 0x198c10187a30bd2) (w 0x26c4633867f0d06 0x2eac5288a33132a 0x19a418988b48fe3 0x184c30c8593050e))))) (q (q (q (q (w 0x10e42e385e9038e 0x1e343ad81d503f2 0x192405d873d14aa 0x1fa446187f10c96) (w 0x10dc44088b7117e 0x231445d816d1192 0x265452187230ede 0x2eac52887a71466)) (q (w 0x2014229845708a2 0x277c509854d08b6 0xe5c2f647e980ca 0x29444d886830602) (w 0x14a22f6c17d1756 0x1fa41e185ed0c92 0x5b446488b7117e 0x1c8c3b788c51176))) (q (q (w 0x115c5198a4316a6 0x153422d880508a6 0x1c8e03289df1426 0x329c57b89fb1579) (w 0x232a3f4c5930c36 0x1fa433347238e46 0x266c26e47e98cc6 0x302c4128b730b02)) (q (w 0x14d23f8c497196e 0x32e44fdcb09026a 0x302c1b788250842 0x158c07383b5169a) (w 0x231c24b86350fe2 0x2d4c2f6863d0c7e 0x277c509854d08a2 0x153422d88051196)))) (q (q (q (w 0x1dbc46289df1426 0x22f439180651192 0x30743c4406582da 0x121c1da80e682db) (w 0x10841da89fa8bdb 0x3202391c49701ce 0x4d458447f18c7e 0x295e01a821493f7)) (q (w 0x2d362b08c2518a9 0x209442380d70b45 0x218c0be8c0b0326 0x162a2d1ca0f116a) (w 0x153a5bbc59107f2 0x14ac6044be797ce 0x4dc09e884710c6 0x30761ee84e29813))) (q (q (w 0xe8a50cca1902e5 0x3545364c258e4e 0x2842514c3981ba 0x4445204c678a2a) (w 0x2642520c5130c72 0x2c2504c8186c2 0xc545a04cb7884a 0x32e61e184cc9683)) (q (w 0x230265dc4750999 0x9941ce4cbf9332 0x192c3248c430626 0x1812660c6850d06) (w 0x115622a85eb8bd6 0x3132661c5ab16e5 0x26546484cc5816e 0x102428a4c9194a2)))))) (q (q (q (q (q (w 0x33266628500998f 0x14ac2e78cb1108d 0x16a450d8bf50c26 0x2cc5d884d29963) (w 0x15e45d084f10c42 0x164c2da8681076e 0x186430d85e10bea 0xe841cf825d0602)) (q (w 0x290c5868a510e62 0xf0c5198bab0d12 0x10dc1b08cb11182 0x218c5e980650992) (w 0x13c425b87b68167 0x296a5d8c513076e 0x211c38f852b1426 0x2ec4088812d068a))) (q (q (w 0x1c7e1c688b10532 0x14ac0bd812d108d 0x312450980b70aa2 0x1c7a52dc3c313be) (w 0x114452d88c11772 0x2ce03288630166 0x283c45a8bb91961 0x11d45b1471f90c6)) (q (w 0x290c29584cd108e 0x296e1e18a3316a6 0xe342a98b3902d9 0x283c22888b51772) (w 0x2cc52d88c10e3e 0x1942648863086e 0xa640608ab08167 0x22c459c88250e4e)))) (q (q (q (w 0x2ee41c684f30742 0x218c5078b1d116a 0x5b61da88c71196 0x1942d9861b04ba) (w 0x2ac41fe8b1c9563 0x232c05983b50b66 0x218c5f78065118e 0x296e52d88c08167)) (q (w 0x232c43184370e3e 0x185238fc0650992 0x14542e7847100e6 0x296c2d48bf502ea) (w 0x218c03284370e3e 0x2fba38fc4c91196 0x5b6032886302da 0x5b412e8a811639))) (q (q (w 0x2cc38f83b50b66 0x11644db40b380ca 0x2cc38fc8c502db 0x5ec06b879e8167) (w 0x4b428985150842 0x64c0cb8847104a 0x2cc3cfcbd302fa 0xc041cf40b390c6)) (q (w 0x283c33988b51772 0xedc2798b1c94b7 0x64c41288470a5e 0x16a450788b51816) (w 0x175c10b83429563 0x22cc45885e10532 0x2ee41c4838d0d72 0x2ec65d5871b10c6))))) (q (q (q (q (w 0x2ec25e9c52f076d 0x1945588bef8aca 0x231c465851916a6 0x2f4c2d78b1c9563) (w 0x64c658c8470a5e 0x31ca665ca0f116a 0x2ce05985191562 0x19c2558c4eb076d)) (q (w 0xe7c34183010c7a 0x1e243bf873114a2 0x286e50d84510aa2 0x333636f86f5043d) (w 0x11c0fe8303046a 0xd0c1a2839f0742 0x2eac344871b0e62 0xe3445988b10532))) (q (q (w 0x283c45a8bb90712 0x218c4638881117e 0x3072667c8cb0b82 0x1e7c6674cd181ca) (w 0x16a450d479f90c6 0x2ee445a8bef1437 0x333e4638065141e 0x1164669c9b50aa1)) (q (w 0x14644658ccf118a 0x13bc6654ccf8f3e 0x283c45a8197104a 0x1e7c28c8ccf17de) (w 0x19446580b31176 0xd7c1a240b3918e 0x22d445988b10532 0x1e7e1c18389071a)))) (q (q (q (w 0x1852059c0b31179 0x73c1028bef8bee 0x162c1c6802f03da 0x1692667c5a90b12) (w 0x333c38f4c2f985e 0x3054317471f80ca 0x22cc4588299068a 0x218c5dc8389071a)) (q (w 0x335633d85c6982b 0x145423a84090c52 0x14ac423812d0a26 0x1f0c38d8c1499af) (w 0x23042ac8a331756 0x218c45e871f19b3 0x1a1238fc8cb1186 0x14ac1b38551141a))) (q (q (w 0x159c38f88c6941b 0x333c66c471f8166 0x218c0328459118a 0xb9a66dc8cb1186) (w 0x22c431181d70736 0x30542c58681116a 0x218c5dc8383071a 0x18143048593182b)) (q (w 0x1f0c38d8a511506 0x28cc5d58b6f0e1a 0x333c46188c50bc6 0x336c465886300ca) (w 0x1c7c46588c319b2 0x2cc2b388bd118e 0x336601781ec8e3f 0x1622634c38918d1)))))))) (q (q (q (q (q (q (q (w 0x201266cc58b19b2 0x66430a8cd9050a 0x22d42f085a91436 0xe0c1c686b90fea) (w 0x231266dc8631772 0x33762288459179a 0x232c28c8cdb00c9 0x13cc236840699b7)) (q (w 0x2f4c1f285b3006e 0x2094423880501b6 0x302c0c9819902f6 0x109c0028b5302fa) (w 0x18bc08884750a2e 0x1fd445a88b3068a 0x2ee41c1838918d2 0x14644318065086e))) (q (q (w 0x1c6c51987c30ab2 0x336c46188c11756 0xcc441243e59196 0xf9438f4cdb916a) (w 0x22f446380b30ace 0x137c0708a6c8167 0x2cfc58e43e597ae 0xbc53684990926)) (q (w 0x2c7238fc5890b16 0x337e2d487b7096e 0x1c7c2e786131412 0x16a428985150842) (w 0x19dc17a8cd88e3f 0xeda17ac58b17d6 0x2cfc1fb8a0989ce 0x16242c5802f05ea)))) (q (q (q (w 0x82c63b8470967f 0x173c670c6150c26 0x337c1da86590a1e 0x2cfc3db8b1d0cee) (w 0xc043384ce38b52 0x262445a84bd0746 0x1854309825d050e 0x2bdc2a98a150b9e)) (q (w 0x128a672c5cf0c2a 0x143c05084b31562 0x173c62c8ce49563 0x2cfc03388051562) (w 0x10dc2d4871f19c6 0xa6c458471f80ca 0x1204536862f03d6 0x1b9434f855b0102))) (q (q (w 0x164445d83bb14aa 0x7403484a71876 0x10844c383b70772 0x11542f085d50812) (w 0xbd42c985af0c0a 0x170444088b7117e 0x22ca558c4590ae2 0x3143178a69053a)) (q (w 0x129c52a869f0902 0xedc1dd801d00d2 0x137420488bb130e 0x22dc45f850f0a26) (w 0xcc445a4a699102 0x61c0c68cda967f 0x18f433d86730aa2 0x115453484750c52))))) (q (q (q (q (w 0x164c2d785810c0a 0x285c51987c300ca 0x284c35a8b6f1506 0x11562ab845913be) (w 0xee453485270edd 0x12dc2878409130e 0x115458e866f076a 0x231c0328ab10aae)) (q (w 0x285c51987c31196 0x277c35a8b6f1506 0x13cc27883b688ab 0x61c558c82514d3) (w 0x231422c84550aa6 0x277c50980650e3e 0x120406284d288ab 0x14943228c8a8e3f))) (q (q (w 0x1aac34f87af14aa 0x114c034806b0e3e 0x22ec1e1844108ae 0x144c2048421186e) (w 0x220445b88bf0a1e 0x32e445d47af8b82 0xeda61bc4751182 0x30ec58e8c598b66)) (q (w 0x232c46387af186e 0x32b23d7c5fb1182 0x1c7c266844108f2 0x2822645c3c31956) (w 0x311c2664cad89d6 0x32b445d83c31916 0x220445b88bf0f5e 0x154a3d7c8c1118e)))) (q (q (q (w 0x284c1e18c4902de 0x154a623c45913be 0x261c1dc84e306de 0x17842ea84090842) (w 0x30ec58e85930c0a 0x61c2a94c4988b2 0x22ec62484ef104a 0x1ebc4628459188e)) (q (w 0x284c22a88c10aca 0x290c5288a171506 0x28cc5d58b6f13be 0x115645e80b300ca) (w 0x16223d7c051045d 0x16bc64a4c478b5e 0x3256292854c9893 0x32e62c483f717e9))) (q (q (w 0x114430d8af716a5 0x336e03285a90a32 0x1edc671c4c11639 0xca46514ce58b52) (w 0x2a04338825d0602 0x17d433f83b70c7a 0x328e25d85190bc2 0x328a673c4bb1311)) (q (w 0x339c309861b15ee 0x1e243bf873114a2 0x16a466d8ce50a9a 0x328e03285191196) (w 0x145c2fa83530f5d 0x322c20485d50bbe 0x22dc45f88bb186e 0x159446088c71102)))))) (q (q (q (q (q (w 0xed42d98b1c86a7 0x1ebc58287ee8f5f 0x19421b8353186f 0x2dbc50b8a331486) (w 0x2bdc54043539946 0xd4c25d854f076e 0xd4e28c89df1426 0xe7a651c1831961)) (q (w 0x22cc1b0868318a2 0x31461bf8385116a 0x115428c835318e5 0x2e821a9c8bd0166) (w 0x319c28744558416 0x32c6198867698cf 0xe8c5d0827f1169 0xc0464e825d0416))) (q (q (w 0x336424582f884ff 0x2c745fa86770b16 0xbe62d487af17d6 0x209445a85931961) (w 0x1ed40c3818d0c0a 0xe7a66dc9ab136e 0x33ae45a8ce986c2 0x2e1a676c201185d)) (q (w 0x116466d4b87831a 0x19421b82f9118a 0x33c6098851299df 0xbe446285e319dd) (w 0x33be03288cb086e 0x32e2679c3610741 0x19421b85a9195a 0x33d6461856719de)))) (q (q (q (w 0x1ed430285931971 0x61c41284ef1356 0x5b422c8065086e 0x33bc67a88c50bc6) (w 0x33be46588c30ace 0x2c7433784b716b5 0x22ec61d83b699eb 0x33d42c985790786)) (q (w 0x156403284370f5e 0x33bc4608a33161a 0x18aa61dc8c3118e 0x1abc10e8647052a) (w 0x33d644088bf0df2 0x1cfc29286450cfd 0x182411a859919ea 0x10345c285c90c0a))) (q (q (w 0x2d5422c85e30826 0x156445b88bf118a 0x1f0c4d587e30f6a 0x230c5d587a71466) (w 0x10e466a8cb4881b 0x1e843ad8c110786 0x114c292873d14aa 0x15642a98b5308ae)) (q (w 0x1f0c58689ab0efa 0x10e65d587a71466 0x22ec1e1876309a1 0x63441288b509de) (w 0x17ec61d8439030e 0x23044ef876b081a 0x22dc45f88cb19de 0x22f446380650cbe))))) (q (q (q (q (w 0x10e61a988c30166 0x30463b587551915 0x7c0ee86ab0ddd 0x1f64268841303f6) (w 0x30442bc857f0e3e 0x220445b88bf0786 0x22ea0eec76b0ab2 0x178c66d471f995a)) (q (w 0x10dc66e82f9118a 0x232c461856700ca 0x77461b88ba85f3 0x10344ef8a33161a) (w 0x19421b82f91182 0xbe646588c3118e 0x14640328cdd17b1 0x209427788ba881b))) (q (q (w 0x2d4c586818703ba 0x103446089df1466 0x230c463806505f2 0x22f41a984390a32) (w 0x181446240b38166 0x2c720eec5930b66 0x1a1217cc3b507fe 0x1bcc10e43538c02)) (q (w 0x18a2206c6a7043b 0x162221cca330f86 0x31aa379c6050b26 0x231c05988cb0a3e) (w 0x209423a8c6c97b3 0x2d4c2ab8c0b0c5e 0x1f0c4318bb118d2 0x2cc28f88c71466)))) (q (q (q (w 0x30465ec88bb1196 0x18f432c8c1b19c1 0x16a43db8b1d0cee 0x1e143154c1b9196) (w 0x48414c863d1326 0xdf419888b30ce6 0x178441288b51162 0x336c0c3818d170e)) (q (w 0x306c46284590aa2 0x1df460884371912 0x277c17e89ab0fc6 0x2f6445d8a330f86) (w 0x13ec46388cb0a3e 0x102a3c2c0650166 0x29b43cb801308ae 0x22d4322848f031a))) (q (q (w 0x8b41be867f076e 0x17542ef88b30bc2 0x140420481210236 0x1ebc3f7847516b2) (w 0x147c21b8881117e 0x26ac3f180651196 0x231c05989df05fa 0x1024611440b8aca)) (q (w 0x4842c989930c0a 0xdf419888b30cee 0x61c0c68825116a 0x102c46284590aa2) (w 0x1ed417e87850aca 0x30444d589df0efa 0x232c28f8bd91176 0x5ca205c0650166))))))) (q (q (q (q (q (w 0xb6c32d47859992 0x2f661208be0970f 0x31e25f0c3d1076d 0xca45d088b50666) (w 0x306e63c88b49823 0x308e2dd81d10cb5 0x1dc22eec4090bb9 0x2d5422c85e30c42)) (q (w 0x147c5ab840f118a 0x1dc646188c70166 0xef402385e7146d 0x15e42e685c7078e) (w 0x1dc42d488c10ab2 0xbf458687a71326 0x28cc5d5847b0906 0x22dc45f8b5713be))) (q (q (w 0x103c46380651102 0x164c059851f1186 0x178c67088c4878f 0x18f432c867f0bc2) (w 0x2c743378677076a 0x19421b89ab0fc6 0xf1c059851f1186 0x305a1e3c40b1196)) (q (w 0x31ac38f440b88f6 0x147c1e388c700ca 0x192059c8cb0166 0x114430d43c7995a) (w 0x32e426a80e688f7 0x120e4cc856107ee 0x1c7e07383f909c1 0x2bdc3b8c4510c31)))) (q (q (q (w 0x137260bc54f0a9a 0x201261bc0e707f2 0x114422d86190502 0x31ae5f58cd89877) (w 0x1e6261bc497186d 0x127431d4c798b5e 0x32d62b082f49917 0x330a50dc3611435)) (q (w 0x2f40b94cc987fa 0x336e0cb855299ab 0x231431a85e318a5 0x1fbc66e85a90b02) (w 0x230c21b859307f2 0x314e26e85191196 0xc7c4128cdb1169 0x302c3e84cdb864a))) (q (q (w 0x337603284ef104a 0x264c22b84531665 0xbf4207854d1956 0x277c461877d0ed6) (w 0x10040738b339356 0x11d40598881117e 0x147c66e88bb18c6 0x120c1f38c709957)) (q (w 0x22dc45f85c101ce 0x2cc30f84371102 0x32ac5998c6308ea 0x147c66e88bb18c6) (w 0x22f2599c881117e 0x11646224c638f32 0x31c665d8634988b 0x16a446085630786))))) (q (q (q (w 0x1ed43b58c45118a 0x318c46189ab13be 0x1942c984010cd6 0xf1c45d80b31666) (w 0x1dac29284888cd7 0xf0c4ef876f0eaa 0x29fc4124c6388b2 0x134423a80e709e6)) (q (w 0x23041e187fb099a 0x2cc03284370906 0x120e33583c71176 0x18242938caf19d9) (w 0x3114631876f192a 0x1ed43be84590bc6 0x277c3b587551356 0x7b406685a28ff7))) (q (w 0x19c419283331162 0x11d43188825099e 0xee42c78b5b1816 0x154c64a85190912) (w 0x10dc44088b70a9a 0x2d1c8bd0c3e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(24,12885680192),(28,116559575130249),(29,900821639964467334),(50,1116988373690204239),(89,1089966775925981263),(93,270911801754519231541222859201601019397073217534943308),(115,1094503916161794222),(120,4722789871818260496410),(162,981886983952629915),(163,117661569892447),(166,13892198475),(172,121508719665298),(182,576522881019273248),(216,80273610948643),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(226,1058466873409249419),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(234,194621209362531),(238,911199133143398950531735846992),(239,1324114368224616454),(242,103673026560513403010113618),(246,819750800968704134),(247,1035927981128999046),(248,1035927981531652230),(252,846853145309238580850876645446),(262,9150670557827942711496),(263,1612416766616289350),(270,1751932143837470730),(271,1342130966025822218),(279,837765199746654346),(280,1053944578930204810),(319,6490967831601509870601273124847648),(335,11289668611578937106450),(336,11289920813158069854226),(337,11289920815357093109778),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(348,1089973376486105234),(364,113261375897695),(378,9187523510829668040878),(380,1121529362619441353),(382,3514715),(401,1121523865061089449),(404,1121502422503899308),(407,4722789856972772933664),(422,851278747542053002),(425,940873120095311652825176965169),(426,1121528814205984976),(439,968369587530842145),(466,316941063208289452138929848346),(473,14794739153262386675778),(483,8006855297575932379215),(484,12027736546106405347334),(498,7969961829222810116234),(505,1630361895557636173),(517,2332724719933924086383570313297926),(518,247605539200120032794440384522),(520,1099011915513651410),(522,12175256455500821782538),(523,12175328513094859710474),(524,12175328519691929477130),(540,4722888963654916227154),(548,114363102478407),(554,833264898989736108),(573,132506721845329),(577,71032398572984166255411279),(578,12470404365078758055954),(579,9150679564477508780242),(580,3813882065134348640283093646355903765662941218),(611,2596381189803450917081780444348447),(660,465525221475257473365679089245810938396738),(662,2515266406971510306941989988876316),(676,119861130018911),(685,194620672491619),(686,194621209395299),(687,11806479192865622130736),(689,15705358563),(690,16242229475),(691,16242262243),(697,8966108532151884112046),(699,316950432457322560296885420061),(707,133056142303399),(721,144821577242214538384940319674635038931590083621513435306357555279),(722,13282196222757367775272),(723,13282196226605859799080),(734,74962293214232306819662024),(750,1062978719843696715),(757,111225898334040836526440525),(758,9150679564477508763822),(760,14610325769466728251436),(761,13429788193594314162220),(774,9187577559523492823249),(806,13724918087124272185396),(807,56829263616899603234751989685663924294),(808,13724936103172250435636),(821,70427935663176851668058191),(836,28992077918),(847,14351864145614343323654),(848,1035945575932575878),(849,14499438098204019736582),(850,14647012050793696149510),(851,14315123789751604543522),(852,2312442300355490579888528234397714),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,13909421561056567459900),(857,3023169),(858,3514655),(859,3547451),(860,52592996082728572103131166),(867,3449113),(868,3514649),(869,3547417),(872,3318043),(873,3383583),(876,1121530462063755417),(877,4722789838828884672534),(878,14499591230488700059682),(879,14647165183078376472610),(880,14794739135668052885538),(881,511805949951482805687534735418538844553282),(882,3187043),(883,990912324880752787),(884,3186983),(886,12322848430735546228806),(888,3350823),(889,911193692718942731579859763280),(892,3350827),(895,3350833),(896,3186995),(899,3350835),(900,2892087),(902,3449143),(904,3547447),(905,11548112178695171801122),(908,1121530462130938039),(909,3416379),(910,1040450275608510671),(911,601709892081752807144745713814),(912,119860593516715),(913,73450914506719294454612107),(914,711649014735487006),(918,13825720415),(920,3547457),(921,3187015),(922,13097638698481107927106),(923,3219787),(924,14647165200672710262850),(925,3285329),(926,14942313105852063088706),(927,15052993570294320398402),(928,3318099),(930,9150666051479267770566),(931,1035908187906162790),(932,3187019),(933,1089951383434608754),(936,1062978719844090062),(937,73752592536779443454320793),(938,3514703),(940,1080944184179867760),(941,3187027),(943,702641815480746012),(945,106114549735447),(947,4722789854223926706202),(949,3514711),(951,576522881019379791),(952,132506990280785),(954,837771247731761298),(956,134156727894099),(957,1116972981198831736),(962,57494912121699336083321736398595416090),(963,1053922586415644778),(965,10551929453568162258970),(968,3383655),(970,986403780672577675),(971,562999986569347103),(972,1094503916765773998),(975,11585338992043653046298),(978,3383659),(979,3416427),(980,3481963),(982,1085494518957547718),(983,1121529364297220297),(985,27808651491856696322809878),(987,1121530463808970968),(988,129206576603275),(989,826976288808761382545797021775),(990,3023201),(991,3121523),(992,3416435),(993,3449203),(1000,8389353504),(1003,136355885326525),(1004,576508585757302815),(1007,2332704912893443004169322554933270),(1008,69822329082286605218234503),(1010,1425537),(1011,13318999609771288756258),(1012,7626782760942526372687358704123937),(1015,8486475169637500305608),(1016,940873120095347694268727517276),(1017,193519415730207),(1018,594281947437473454887313047612),(1019,118211795427475),(1020,1693419988129865753),(1021,11693407058576611422743456765390708405954413084706),(1022,11585118278274758623261),(1025,837771247530205330),(1041,684627416971264024),(1058,1099011915446534354),(1072,810746350761476242),(1089,10551947470165694996502),(1091,819735405792378934),(1093,837749804301860922),(1095,8634112159971199967296),(1099,981864992377716826),(1101,96718788228419618752167965),(1103,783712103176822811),(1105,73753441132045579415355603),(1107,20106703344301110340738612848971055138),(1109,8486466158589753491595),(1111,98967590600828),(1187,9150548936445525671993),(1217,1094495120471548102),(1218,1504246261309063238),(1219,1504264403250921542),(1220,14564360401),(1221,13893189833),(1222,2629919),(1223,11843233051280771596310),(1224,4722789856972772868128),(1225,1558314196654440474),(1226,3449209),(1227,4464634519132641361952),(1228,1094503917638443206),(1229,14564384921),(1230,1544805047241244704),(1231,3088737),(1232,1697927434571743264),(1233,4464634545523806453830),(1234,1585329197549879313),(1235,8486484160886587252763),(1236,4722726788434101485590),(1237,27717009502),(1238,282280554095039643588122443794),(1239,100616991907901),(1240,576527280542302264),(1241,36574286102342783025283097),(1242,23690477662),(1243,70375053066272),(1244,4722758340022389440534),(1245,3383611),(1246,4722726814275510779936),(1247,2028448957264014187371642338213922),(1248,3481959),(1249,1914086473058533414),(1250,576527279736995896),(1251,4722911482203815600222),(1252,3088695),(1253,1058466873409683663),(1254,12618505302597182349394),(1255,968389932254576791),(1256,38690238422652149052342320),(1257,118211393175687),(1258,119311240388806),(1259,118211728761031),(1260,116562259992721),(1261,3547423),(1262,13893156945),(1263,28723642462),(1264,86441553801716306798895135),(1265,8855139778499468304443),(1266,13960339527),(1267,12618509808945588789330),(1268,113812943978641),(1269,954876934013632657),(1270,118210788794503),(1271,120410416398475),(1272,14631026783),(1273,15200662103973998108704),(1274,1094477525801844870),(1275,968361891486449817),(1276,11437526296992653131814),(1277,8966104026352293486731),(1278,136355885252793),(1279,14020088512500382261301),(1280,118211527385238),(1281,1085495067773821104),(1282,4169450606599028310096),(1283,2629947),(1284,136903762043080),(1285,1121523864993988761),(1286,316950432973840409806546141213),(1287,1581086),(1288,4722780864068645552154),(1289,3514721),(1290,2892097),(1291,3481935),(1292,316941063208379509286795165718),(1293,41377110001486974984885928550029811744),(1294,990912328639307915),(1295,4612109392529710120989),(1296,3383643),(1297,12802616899589953421344),(1298,2842939),(1299,2580767),(1300,707150362641645626),(1301,316950432973840415854866948125),(1302,80273610948732),(1303,864771402066083904),(1304,1040449725382910154),(1305,28186771550),(1306,7969961829225159319755),(1307,2028448957264014187361744988487686),(1308,114363102093451),(1309,3383607),(1310,316949224343213723158590046230),(1311,2629943),(1312,777500098112323837167787278395),(1313,3449175),(1314,2810143),(1315,28412966809682179250143254),(1316,3383639),(1317,316949224343168704206558650393),(1318,2547999),(1319,11437373169657520209951),(1320,3416445),(1321,75263602133733207933354120),(1322,14315123807345938333762),(1323,70124486732194071539032209),(1324,1094504467595583658),(1325,6490987641060543428668954654277662),(1326,3383631),(1327,38689020680809515206303769),(1328,3416411),(1329,127008023118031),(1330,118211460325577),(1331,85766269542459),(1332,16711884953),(1333,13208413754460270542886),(1334,95667310641286),(1335,14362591327),(1336,126454441230431),(1337,8633787858466026315806),(1338,8929278060856559296542),(1339,8929278060856559296607),(1340,711649014735487071),(1341,8744797146709144993927),(1342,132505111175335),(1344,132505715417264),(1345,3481969),(1346,129206173802669),(1347,131955691233424),(1348,37783396492999086157127754),(1349,127007553347719),(1350,120410080493651),(1351,6494024117452704669832),(1352,3383667),(1353,118211460325511),(1354,316950433268979299540374323232),(1355,309517654766519300482801418300),(1356,3039601),(1357,120410953375944),(1358,11326598117525976858630),(1359,3039543),(1360,3088699),(1361,13892149319),(1362,2332712332674627857776404397793306),(1363,16616688732438838669006218255830958086),(1364,2028404384168011861222355525255174),(1365,13872528070710057934904),(1366,1116979576859156510),(1367,35063091961344752762634262),(1368,136903761707032),(1369,1697955469567909910),(1370,114363102060679),(1371,13651153631026661179442),(1372,38690090808139122565496854),(1373,1116976274834137143),(1374,864791195691196473),(1375,132505379938511),(1376,14020592919508079575100),(1377,14020088509750730776605),(1378,11584825526706189361181),(1379,1058466323385409671),(1380,7600923318221502128187),(1381,72544035462848368903880798),(1382,1715904447336824858),(1383,129206509420683),(1384,129207784136843),(1385,129207314800838),(1386,13872528070709923864632),(1387,129206240657503),(1388,86871619919896),(1389,7084261359569871495198),(1390,100066162106422),(1391,13651108582383788974135),(1392,11678236767),(1393,128653464518751),(1394,11585073225236054728730),(1395,1103514963975757970),(1396,7121204408759574691976),(1397,132505044328646),(1398,11584848044704326213661),(1399,13355960682153647882282),(1400,1950091627960090666),(1401,132506722107501),(1402,132506722107441),(1403,1085464828652560415),(1404,2028463814962558657141726528421898),(1405,1058466323049865370),(1406,114852675792884724251983932),(1407,136904768684149),(1408,9150449786876590481433),(1409,127007553347785),(1410,14832787656),(1411,972895730905194646),(1412,1094495120404332698),(1413,111225898334040836727767088),(1414,3449191),(1415,127008023109834),(1416,16443449544),(1417,7084252354570109820987),(1418,118211594215559),(1419,14832836808),(1420,995413729243365526),(1421,995413729243439254),(1422,1121529363693240532),(1423,968388282987135177),(1424,968389382498336903),(1425,1914089222441615402),(1426,986407629500252314),(1427,986406529988247702),(1428,542282724681472225721445466262),(1429,9187577558973267247304),(1430,119310971953353),(1431,1950089428668399638),(1432,990912329109119178),(1433,65590645757560761740910671),(1434,133605831188693),(1435,133605831123122),(1436,819750799894126649),(1437,13825851487),(1438,1572993),(1439,1121498023719018560),(1440,783692859441594393),(1441,1094495120471548054),(1442,1049465722005749967),(1443,1094498968963555482),(1444,1058466322915647686),(1445,136905573990569),(1446,1094506666618839242),(1447,2842911),(1448,4722929499351238295608),(1449,70375053164576),(1450,594281947437473454887581499466),(1451,38689574254288856049926223),(1452,68725584314442),(1453,1053963273782313166),(1454,11806479192865420607517),(1455,2596457946921700691196017059119164),(1456,73752592532275843088703636),(1457,990912328638914717),(1458,13356005721448725102666),(1459,1121528813870252208),(1460,123615875086320927760375818),(1461,1012672734756945604285477224482),(1462,9187573055923462799573),(1463,28455207006),(1464,24764219486),(1465,132506856521936),(1466,23287824478),(1467,127008761258150),(1468,86441664356061815668711446),(1469,7933050324479804768394),(1470,1040449725517127830),(1471,16617114724944771795730637837180223498),(1472,13960339531),(1473,8523328116589763641482),(1474,13577380161132188983369),(1475,134706416484541),(1476,134156726853715),(1477,1292563883072307222),(1478,4722789856972504432672),(1479,123616539322239865447612450),(1480,13577380161132188991567),(1481,28412966809694823701012506),(1482,7453250304037310570635),(1483,1040449725382639694),(1484,1896072624640639046),(1485,12987084340326176464928),(1486,1044962121573015718),(1487,2596381189803450993653969628651551),(1488,98967724851368),(1489,11677212689),(1490,52592995934100437745664054),(1491,4722789852024635015190),(1492,38689094625413994817773590),(1493,27918336094),(1494,576529478088654877),(1495,8966176068551625236614),(1496,4766925858348895624244278850191390),(1497,134156727500883),(1498,25569525854),(1499,4722929496601989464156),(1500,95665900724254),(1501,4722789853673566847002),(1502,11678122017),(1503,95668115349537),(1504,114362498269262),(1505,15200693646216236204092),(1506,4722875449008146071632),(1507,87971601793047),(1508,38690090763120168722120729),(1509,145657470096019569166547312004427082432546),(1510,1121528814071767248),(1511,1080959576470036587),(1512,316950432973831394360954388505),(1513,121510733349021),(1514,113813010128967),(1515,118761685926023),(1516,1062978716555386955),(1517,114907555807324),(1518,114362766704718),(1519,1094490721350959194),(1520,127008023150791),(1521,2515308503280075497729613917339700),(1522,13208413754460270772294),(1523,38689094629932990963384342),(1524,12175256455500821782571),(1525,1121523315976634537),(1526,16443400392),(1527,1085496168627437740),(1528,1121523315976364201),(1529,70126220951341723301773511),(1530,8560329705974331457736),(1531,14020628948305098539068),(1532,1040455772629418119),(1533,14020628948305098670172),(1534,104575551798932479471476767),(1535,7343049349592778218679346689310795),(1536,6490913343499733752652221431349280),(1537,1117026313418997970),(1538,1589841045327085672),(1539,6490846497156164957619237167792160),(1540,871575983245397609599575498846),(1541,11677212697),(1542,1121530461929537689),(1543,783709906636882012),(1544,9187311813606145097761),(1545,120960977158227),(1546,156341515091697708641566378309242657240667264140983150885206237214),(1547,871582634145186394437883494431),(1548,4722929496601049923644),(1549,105564794454049),(1550,1040450275608019079),(1551,940873120095320660024565923891),(1552,103370795438876117806235670),(1553,74055635756519731484065992),(1554,15200693613226860347424),(1555,131957167767754),(1556,599235523234243541176254341327),(1557,12617996332616565317657),(1558,111834198644043773251575890),(1559,2434149150677748508063339809095720),(1560,2271899778577775247328590166507564),(1561,2271889873848535090615370251567138),(1562,12618509808945588789270),(1563,73450914560762490050502830),(1564,968369587665166474),(1565,8892393588709185429583),(1566,129207314800711),(1567,986404330831208603),(1568,8523332624587437523082),(1569,20771479616325677961960456857401491490),(1570,111225898334040836727963727),(1571,1121523315976511686),(1572,1121523315976626377),(1573,1080993118353580239),(1574,118761685434451),(1575,136903694680181),(1576,63144820787416100808137093048917786656),(1577,338961617500287470543079924090741659271247),(1578,1094504467595583690),(1579,8377170021389043361204896317169738),(1580,136905372803284),(1581,7383693401798483610300883088785451),(1582,2312442308819152052944432278290450),(1583,133605092909256),(1584,1094503916497338542),(1585,174245343363429133002239093596855219011618),(1586,931039717589282765553613455432),(1587,8929215044004330766538),(1588,95668182868019),(1589,75264192600716640590938286),(1590,972895731106177177),(1591,856725842479827993193997885522),(1592,103372160682657725272481862),(1593,8855220852090800406607),(1594,12987291524601739968537),(1595,8892141388779387945105),(1596,75264598447104510008189102),(1597,11806492703664571351065),(1598,15385161086953331720284),(1599,8080457616942011859078),(1600,38690238337060664039047200),(1601,6420043460531943333967),(1602,8892127876327949180961),(1603,8929206035155875692742),(1604,8929264583050610270409),(1605,1094498968963268755),(1606,1085494518957662409),(1607,132505110683753),(1608,8539926957975572309476609511817308),(1609,931043344366755122988932989012),(1610,12987084357369613426768),(1611,1040450275608436886),(1612,8966203116541158547657),(1613,132506990485703),(1614,132506990485680),(1615,16617053865335653605904364094353457158),(1616,1638485),(1617,5050919224111900589648408534589471),(1618,8966180598543021621339),(1619,1085495067505336465),(1620,119311441444888),(1622,16711885015),(1624,1121523865061171353),(1625,8117553796210995994654),(1626,75264598447103960252350638),(1627,8043744303020015993035),(1628,8560329705974532849870),(1630,66499000721093871629738118),(1631,8966176093291911954534),(1632,34714232180086052712446159812967899255549509206050),(1633,1085496168560591049),(1634,118761684885527),(1635,120960977158219),(1636,1085496168560664777),(1637,5050919224111900589648408534589470),(1638,262473513392650549699564290058),(1639,75264524655623515695071391),(1640,1040450275608092807),(1641,576512435524599840),(1642,86441664338047417159204889),(1643,503678055072470576503757586962286996373597),(1644,8560329705972183711912),(1645,871585050115298285865554133072),(1647,9187568552323835429075),(1649,9187582063672540504280),(1650,9187568552323835470040),(1651,14832836817),(1652,96718788498638895130804256),(1653,792339660002028345262489403424),(1656,990912328638898323),(1657,96718788498638895130738720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114c3098ca10175 0x332465c85a308a2 0x22ec30f84371182 0x325424445a39196) (w 0x1f8c579867e94ff 0x14a2650c4511356 0x115c2298ca10a4a 0x11d431a863d14fe)) (q (w 0x15c41e18563099a 0x1e9c3fd88c50b46 0x2eac3be87550ed6 0x120c46189ab13be) (w 0x2ccc1e388bb0cd6 0x220445b88bf1196 0x194059861f0cbe 0x2d4c6058ab0878f))) (q (q (w 0x19fc2288af28907 0x147c3be87e30a9a 0x1edc31e89ab0b47 0x1943b788c50b52) (w 0x3292335c51f078e 0x311430288c30bc2 0x26ac46287b508b2 0x19421b85930b52)) (q (w 0x1de45ab4af38166 0x22c23bcc8c30ac6 0x2dc179c2f3174e 0xf1c31c871f051e) (w 0x306a38fc0b30602 0xca65d083290656 0x9144598163113d 0x4442ed8a85044a)))) (q (q (q (w 0x140427f84090652 0x17840be871f08ea 0x7742a888c30a62 0x16ec22c8c45076a) (w 0x22ec28f84fb118a 0xbf44d587b50efa 0x164c465866b13be 0x1941e38b4b0ce6)) (q (w 0x16cc630877883bb 0x147c03280b303ba 0x776465866b1176 0xe640be83a71169) (w 0x1164305855104ba 0x18c4637422586b2 0x1fba2ddc0e708ea 0x16ec4618b5708ea))) (q (q (w 0x178411288c50b66 0x18f4336867f0d06 0x194059843703ba 0x1df445d851f078e) (w 0xbf44d587e30f6a 0x232c2c9866b13be 0x9fc6428c9c83bb 0x19432a851f0b76)) (q (w 0x82c63b427f8166 0x114422d861d100a 0x320c462866b8a9a 0x18f432a867f0bc2) (w 0x1f8c0ee866f0cee 0x19405989ab0efa 0x776465851f078e 0x28da38fc55718e1))))) (q (q (q (q (w 0x115c22980410036 0x1eec4c9847708fe 0x1d5428f840f16ae 0x16ea3bcc9df05fa) (w 0x89446245bb8b66 0x19fc34185e10b76 0x230c38f863d0cda 0xf0c2bc857d0ef2)) (q (w 0x1f8c3b582fd161a 0x28cc460877d0f6a 0x164c57989ab13be 0x2cc44088b7117e) (w 0x192112c51f00ca 0x31ca2ddc3c70cde 0xf1c032867704fe 0x19fc2f086830e4e))) (q (q (w 0x1f8c11285bb0c7a 0x277c17e851f1356 0x178c2d188c484ff 0x18f433f827f1186) (w 0x147c4d587e30b76 0x77646581dd044a 0x125c2b98c3718a5 0x1c8c1b7854e844b)) (q (w 0x22f424b84df0ae6 0x26ac3be83c703ba 0xa3c179427f8166 0x9fc5f085630c76) (w 0x19bc33b86530602 0x137426f80b7044a 0x22f41e38065092e 0x1e62112c0b303ba)))) (q (q (q (w 0x22f40328c730b66 0x2ca13fc0b303ba 0x1102179c3c318e2 0x2e842f085c31876) (w 0xbcc31e86550cfe 0x23042b183c30af2 0x311446285a90b6a 0x1942c9827f1186)) (q (w 0x1f8c3da88cb0166 0x277c3b587551356 0x89445d8a33161a 0xee41e18cbe84ff) (w 0x11045ec832885e7 0x1854228820b0aa2 0x18f433f85e10c26 0x1dbc462866f0cee))) (q (q (w 0x232c1e3806505e6 0x26ac3f1877d0166 0x89445d89df0eaa 0x2bfc33f422584fe) (w 0x232c1e380650bc6 0x230c13f89ab0fc6 0x17843354225844a 0x19dc31e86550cfe)) (q (w 0x9fc11288c50cde 0x2cc4d5877d0fc6 0x89646583c700ca 0x230c63c8c631181) (w 0x187c44088b7188a 0x22ec4d587b51196 0x19411285190ae6 0xf1c05981dd117a)))))) (q (q (q (q (q (w 0x22dc244427f8b26 0x232c292861f1102 0x22ec2d488c10786 0x1dac11285190ae6) (w 0x77445e89df0eaa 0x9fc46280b3078e 0x115c294432980ca 0x16a446083c30652)) (q (w 0x22dc45f827f118a 0x14944ef876b0c3e 0x15cc45d88cb0a4e 0x22f403282250a32) (w 0x9fe1e380b303ba 0xbce30f82f30c9d 0x22fc17987fb1185 0x187c32f8881116e))) (q (q (w 0x149c29289df0ed6 0x14642b988bb1196 0x77445e8065044a 0xca613f83c70166) (w 0x73c66c863116b5 0x154c1e18c111182 0x10dc44088b714fe 0x336c32a88bd0c3e)) (q (w 0x19dc33789ab0efa 0x15cc45d827f05e6 0x232c29285270a32 0x8944ef87550ed6) (w 0x77403283c7117a 0x2ec30940658166 0xecc3ae81f90786 0x2314032845108ae)))) (q (q (q (w 0x15cc45d827f0652 0x1e9c28c85250a4e 0x277c5d582250ed6 0x232c30f88b7117e) (w 0x2cc1e381dd117a 0x2ce02d807480cb 0x184c30d85f508a9 0x77618086768177)) (q (w 0x1122112c8a30c69 0x133427f827f8812 0x112a179ca491442 0x1945ee43298836) (w 0x11261eb8588878f 0x272a22ac04915f1 0x102422245298966 0x13fc228827e8ae7))) (q (q (w 0x1dac17e854d099a 0x22e44d589df0efa 0x168e23e827f80ca 0x13544ea45bb9176) (w 0x11d41f288628b87 0x107c4c984ff0242 0x1df4510844b0812 0xf9603288b90a9e)) (q (w 0x3132335c247045d 0x102420f8b5906de 0x15642bc466d8896 0x28c438fc3b91182) (w 0x1c7c26e4779888a 0x10245ac84750e3a 0xdac554471f8ef2 0xe7c14981d903b6))))) (q (q (q (q (w 0x209459c8a5f05d6 0x137c46080b71872 0x107c27f84750e3a 0x47c08d844b0812) (w 0x22c443188b50f0a 0x28841c2838906fa 0x22cc39889db0e22 0x153c1f287890efa)) (q (w 0x22e444088b7117e 0x2d4a149c8c700ca 0x22e438f88c30cda 0x28cc586859300ca) (w 0x1b7437d43e5918e 0xf94465471f84d6 0x2e9c313857887cb 0x102445885fd16b2))) (q (q (w 0x175433682f70f2e 0x23142f188c31762 0x230433b83010c26 0x19445c871d0aca) (w 0x137c05b84dd0772 0x28cc5868b1d096e 0x26ac3f1867f0bc2 0xf94337863d118e)) (q (w 0x102422742f79196 0x120c5ed82f687cb 0x11d41f284fe85ef 0x110c2ea466d89ba) (w 0x15443be8a210cda 0x19b622880651172 0x19b43bf85e118f9 0x231a336c4510aa2)))) (q (q (q (w 0x2cfc33947798b46 0xbdc3bc88ba8f0b 0x19456988b885ef 0x159c62483b68ef3) (w 0x1c741eb848b0ef2 0x1de603288b91176 0x1fee26084b71395 0x211c3c5879f10c5)) (q (w 0x272c28b8bd30222 0x2ee45fb479f8836 0x29443c4873114b6 0x334610489f8efe) (w 0x22c43cf8475113e 0x19445c841b18a2 0x1e2435b89db0e62 0x1dfc528877d1492))) (q (q (w 0x227e6518cca8f3f 0x19bc451c581089d 0x319c66f84b71896 0x1e7c44fc89f1396) (w 0x132419488cb05f2 0x19445c87790836 0x120c17b88bd118e 0x1e7c44f85508f3f)) (q (w 0x22e420d832908a2 0x22f43bc84c900ca 0x31aa3bcc48305ee 0x1e123cfc677064a) (w 0x181c33f83990c7a 0x16a446287f50bc6 0x302c412879f0b26 0x26ac3f187b516a6))))))) (q (q (q (q (q (q (w 0x1de42b388cb1186 0x2dcc5e743998906 0x230c337863d0cfe 0xdbc5a947799196) (w 0x18363fd860c8f0b 0xca417c85f9076e 0x106c2ea85df048e 0x27942bc479f8aca)) (q (w 0x19445c87790b26 0x2c344d587e30ab2 0x1e7c46388c31466 0x19445c88bd1182) (w 0x1de4228854c8ef3 0xbdc1cc89ab0efa 0x2e045ac42f78906 0x1de618086748733))) (q (q (w 0x2f4c28a479f8c7a 0x27960328b96913f 0x133c26680210791 0x22e453185ba8043) (w 0x22f45ed88c700ca 0x22ec6058ca894bf 0x168e46385a316a6 0x13fc23a878509bd)) (q (w 0x22e41e38409083e 0x1e164ef82fd00ca 0x107c53fc36f09c5 0x18142f085d50886) (w 0x22e43c284510aa2 0x2a0c4ef8a1300ca 0x16542d185bb16de 0x231452f88c10aca)))) (q (q (q (w 0x22f446382f71192 0x1e165ed89e48b47 0x27963bf8c910f01 0x266c4128c0b0a9e) (w 0x232446588c70c7e 0x199c4d98b4094bf 0x265460588cb0c7e 0x15344cd8781104a)) (q (w 0x231c4648a5f08a2 0xed41e58c869367 0x137c1b7829294bf 0x232c3dc8a6d091e) (w 0x19445c8a93076e 0x18fc33642939366 0x11ac4028ba31196 0x15944d98a5f0526))) (q (q (w 0x19445c88c90f0a 0x168c2dd88c7117a 0xa4e46382f7117a 0xf1a1b7c4bb0a51) (w 0x11d44e643c797b6 0x106c1e345299396 0xa4e14980651172 0x106c4e58c3f0a29)) (q (w 0x168e19488bc878f 0x13fa294c41b0a51 0x292451084cd1546 0x1f8c3f888ca8b77) (w 0x19b646188c51356 0x2f02056c0ad0149 0x305c5dc47f180ca 0x294433f86830bc2))))) (q (q (q (q (w 0x164c4f286630faa 0x19b44658b730c7e 0x18fc341466d918e 0x26ce221850e8fab) (w 0xbdc4648bdb0cd9 0x267c2a742938526 0x10744cd8a7e85ef 0x19b66058825088a)) (q (w 0x267e13082650d5d 0x27362ce81d90af5 0x30b253fc62505d1 0xe62542c4cd0772) (w 0x11341e580e708ea 0x2a8e1e580e68733 0xe6445e866d092e 0x19445c88cb0526))) (q (q (w 0x26d42a684510a9e 0x2be624a83b695e7 0xf6c1e68a6d01ce 0x22d257fc7b9089a) (w 0x2cce1bf838d177e 0x13cc65883f90899 0x17f41dc857889e7 0x22d40c686b9089a)) (q (w 0x114463a882509e6 0x39c39e878d0aba 0x22fc13f847508ee 0x22e42e0861f116e) (w 0x117c22e854f00ca 0x168c5198b0d0a9a 0x23044658af31176 0x153422888c515fe)))) (q (q (q (w 0x19445c8293136a 0x2d945c484fe89e7 0x17f62288a628b47 0x19322d1cb810b45) (w 0x22f235cc73d0f9a 0x18f431a84970b46 0x1f8c17e87a70cfe 0x158c4d589df1756)) (q (w 0x178c03288b914c6 0x279a579c8c51186 0x19fc16486b90956 0x26ac4ef87e30ed6) (w 0x22e445b88bf0fea 0x231446185e300ca 0x117422f8af31176 0x13cc4da854d08a2))) (q (q (w 0x2314149861f1196 0x741e444f39192 0x17b423a827e936b 0x18f42d14af39176) (w 0x1e9c2a6867f08a2 0x2eac3be87e305fa 0x230c2f189ab13be 0x22e446588c515e6)) (q (w 0x106c5a645a380ca 0x7545ff8b5495e7 0x192452a86e50e92 0x153433f845d08be) (w 0x2eac3be87e30f4e 0x2bcc46185e31356 0x15c43c285a3117a 0x19445c88b7117e)))))) (q (q (q (q (q (w 0x232c32f88c50c3e 0x9a22d1c29309e6 0xe5c303823b03fa 0x1bfc46187f50bc6) (w 0x117422f873f0732 0x1534334845108c6 0x19243be87b50fa6 0x22fc3e88acb1356)) (q (w 0x165403288b9116e 0x14d21ccc8c51182 0x145c1da872318fe 0x106c07389cb13a6) (w 0x18f45654723892e 0x125c39185630c6a 0x19445c8399117a 0x168c14984f31196))) (q (q (w 0x1a1411d86068733 0x1cf40fb8c43038e 0x155c22e845f0af6 0x2c3431a854d0cd2) (w 0x1df43da87d30fc6 0x11d423b863d0c96 0x9fc56589ab1466 0x165444088b7117e)) (q (w 0x193a13fc8c51182 0x114422e84450772 0x19243be876b0a9a 0x231456589ab13be) (w 0x19445c88bd0836 0x7f435744778c3e 0x1cfc30386690476 0x1ed43e9845d08be)))) (q (q (q (w 0x1fd4502864b0c92 0x230c2f18acb1356 0xe6445d827f08ee 0x232c2d188c10b2a) (w 0xa4c44088b7117e 0x29b213fc4f3118a 0x194c31a43998f72 0x1372279c48d08ef)) (q (w 0xf3c1cc45a39546 0x41a1ccc469089a 0xe643cc464f81a6 0x1fd61cc83b68f0b) (w 0xedc502c4b301cd 0x1122551c999079a 0x16a43db871d0c62 0x119c2d98b728c63))) (q (q (w 0x317c2d14acb876e 0x2c7e2338b1e95ff 0x288427f840915fe 0x20145d1854f0efa) (w 0x11d4246849b0fea 0x168e39185a3117a 0x2b2a391c49b09bd 0x18c42d1856309e6)) (q (w 0x19445c827f0526 0x16a465a44f38906 0x19dc32a80ba8b47 0x7944f340bb8cde) (w 0x1e6423a88bd1176 0x2ec2d981e581ce 0x133c0668ba48177 0x194c3988a4914b6))))) (q (q (q (q (w 0x1df45d18475117a 0x39c3cc83b70f12 0x11ac233854d100a 0x19445c80bb08a2) (w 0x124431a40bb9176 0x194c22588ab0852 0x2f342b18acb076a 0x232c03288b90176)) (q (w 0xa4c24184f317b6 0x186a05dc8c904fe 0x266c60744838416 0x18c6066888289e7) (w 0x2a8c259840109e9 0x2d1431a45ed8bda 0x13d23fac4bd0966 0x17b45b987f51992))) (q (q (w 0x1fd650284f48bdb 0x1fd425e84b31089 0x22e42f68b2d09ea 0x197c13f829300ca) (w 0x220a2f6c4f30176 0x218a3faca0f0ec6 0x2af41b0838d098e 0x22c2263c7f5116a)) (q (w 0x4444d78bb90f16 0x33aa422c5131482 0x211445e87f5098e 0x218a263c639051e) (w 0xe244588abd149e 0x131c45982ad06fa 0x1adc5d18639051e 0x12cc39889db0e22)))) (q (q (q (w 0x201427a8789097a 0x11ac2338ce70a9a 0x13cc45d85ed08a2 0x19445c827f0526) (w 0x131e46580bb0cbe 0x1c74531848d157d 0x17b62338a6489e7 0x16f410647f595fe)) (q (w 0x2e8c402846b0b7b 0x1fd4279865f16a6 0x22e42f680651172 0x16ec45e44f380ca) (w 0x11442a687990efa 0x22e4073847503ca 0xaca073c8bb00ca 0x16045b941e5859a))) (q (q (w 0x27942ddc63d0c6a 0x1e663f8854f1196 0x1e6423a82f317bd 0x19445c854f0efa) (w 0x2ee4560861285e7 0x134431a80cd0b02 0x27945248a510c7a 0x1e661dc877d0efe)) (q (w 0x1d9431a8a5117f5 0x305c26885810bc2 0xee45078763194e 0x201435887e88fe3) (w 0x6345dc85bb1746 0x232c3cc87f1116a 0x2ccc4588ba3100a 0xc041ac83a68b77)))))))) (q (q (q (q (q (q (q (w 0x164c2f086690d0a 0x283c6538287182e 0x164c57a839c8d63 0x2af40c686691772) (w 0x1e043e986b1116a 0x290c524873114a2 0x11d4266876d0eca 0x201422683b90b76)) (q (w 0xbcc0be8ba31666 0x39c45d80651172 0x39c32f85bd1196 0xbce5e9851281cf) (w 0x44445e884708ea 0x22cc3188b79099e 0xdf450787630f16 0x301a2ddc37f1162))) (q (q (w 0x22d44318bb9071a 0x39e5ed80e68d63 0xe823b1c7631869 0x33412e88b1135e) (w 0xee41fc84d11406 0x22d4358844d076a 0x22e423388cb0ec6 0x29243c4873100ca)) (q (w 0x39c45d854f0efa 0xfe45b946b189e6 0x2ac3274763889a 0x2bdc1428ba110c6) (w 0xfe464d8a030bea 0x119c1da8399089a 0x302c412803702fa 0x119c3b18ba3100a)))) (q (q (q (w 0x131c27980e70d62 0x19445c827f0526 0x11ac22640ab8176 0x39e39e87cc8177) (w 0x114430287bd0aa5 0x9fe224859314c6 0x2a0c2e48b8508a9 0x2eac5b78b550f4e)) (q (w 0x19445b88bf0ab2 0xa4e46188c50bc6 0x28cc52189b509a1 0x86c02285ca8733) (w 0x1ccc5b4839888ab 0x149422f873f14aa 0x16a422443998a4e 0x13ce2c98b72898f))) (q (q (w 0x193e22683b90af2 0x1ac633184511341 0x26e43b1c45116e5 0x106c4e98cbc8f33) (w 0x22f429588470a32 0x19445c80ab0a3e 0x178c13f88c08f7b 0x1ef446185670526)) (q (w 0x149c29280651172 0x231446380ab0a3e 0xf6c227427f9196 0x28409a8a6d0f7b) (w 0x106c62585150aca 0x302460947cd9396 0x1ccc1e488b3099a 0xe6452a800108aa))))) (q (q (q (q (w 0x22dc45f855308be 0x149c29285191102 0x194055851f117a 0x1dac4d5877d0bc6) (w 0xa4c5d587a713be 0x9fc45d87cd1186 0x146403288b9118a 0x147c45e85270a4a)) (q (w 0x231c055852b108e 0x292429440019196 0xf1c22885530efa 0x19445c80ab0a32) (w 0xedc24588bb0733 0x14641e389cb08ce 0x22e4055851f117a 0x18fc35843c980ca))) (q (q (w 0x131c2c988c914c6 0x114432744558892 0x28cc3be8b0d0aa6 0x115446085591356) (w 0x22e445d88c31196 0x2fc558445580ca 0x162417a83b90f32 0x1b8a17ac5670b52)) (q (w 0x1f4c2a9866307da 0x31fc28945298efa 0x2a141ed8475143a 0x1ac633185930b12) (w 0x1334536847519e1 0x107422683b907b6 0x284c2a984510896 0x211c28c86b10fb6)))) (q (q (q (w 0x22e428f88bd0a56 0x14a45488a4900ca 0x149c2fd85710c7e 0x22fc45b80ab0a4a) (w 0x159c22a82f51192 0x231c00088cb0792 0x1a7c1f68a5485eb 0x32c26580430af2)) (q (w 0x11d428981110db6 0x19ec3158629011e 0x112c20485cd0b8e 0x1f04586855308a2) (w 0x2eac519877d0f4e 0xbd446085591356 0x146444088b7117e 0x147c45e85270a4a))) (q (q (w 0x230c03288b90156 0x232c1e4856708aa 0x2692000c8c70002 0xbd646289ab0efa) (w 0xeda1e4c21b0b99 0x144c13f848b0bda 0x211c0008863025a 0x19445c85190a56)) (q (w 0x2ac465851f117a 0x6745e384ce84ff 0xbd44ef88050ed6 0x18b217ac8bd025a) (w 0x18fc2948a9118d2 0x22fc2b88ccf1192 0xbd42fd8567116e 0x144c23a827f1176)))))) (q (q (q (q (q (w 0x146409685150836 0x218c03288b9117a 0x14ac42388c70002 0x2ac28f85250a4e) (w 0x1f0466b427f9196 0x230c2ac8bab0f4e 0x211c09685150836 0x147c45e85190a56)) (q (w 0xbd603288b90156 0x218c17a827f1181 0x646588c70002 0x2c8405b89dd1351) (w 0x4c44318a6d07b2 0x28742898111025a 0x14ac4238519092e 0x22f400080651172))) (q (q (w 0x9fe05588cb0a3e 0x754225840916a9 0xbd603288b90ae2 0x163a22ac49d19e1) (w 0x1cd417a44cb87b6 0x1df42a9845108be 0x22dc45f88c51356 0xedc1ed8aea85eb)) (q (w 0x144c20e849114da 0x4d462045298a2a 0x22ec1cc82f50a52 0x1494293861f04fe) (w 0x14ac423800108aa 0x1464465851f117a 0x17b603288b90156 0x1c0c1a282bd0541)))) (q (q (q (w 0x22d400183611802 0x1adc52485bb00c2 0x334062873113b6 0x26a440287890efa) (w 0x114423584670aa6 0x29b443180130bda 0x4dc09a812d1166 0xe6417a85290222)) (q (w 0x149c2928881116e 0x115413f88bb0c3e 0x211c03288b90002 0x232c28f88bd0a56) (w 0x2eea150c0ab0a32 0x2cdc001828f0086 0x2240fc83b70eba 0x11340b983b9079e))) (q (q (w 0x4dc09688b310c6 0x279c23a85130222 0x112c20e8a6d0026 0x1ad43b5855308a2) (w 0x158c4d589df0efa 0x220445b82a10732 0x9fc45d861f0a4a 0x19445c800108aa)) (q (w 0x147c45e852b108e 0x605585191196 0x2df213fc4b30949 0x1d12150c0a10132) (w 0x154a17ac5890802 0xccc33b4399980a 0xf3462345298b62 0x16b453e858a8b77))))) (q (q (q (q (w 0x1ac653283b68bdb 0x154c33486030745 0x26ac50989950e4e 0xeda371c9df1466) (w 0xf5c33647359606 0xee43ec88b08cdb 0x16245998c151176 0x182430285930cda)) (q (w 0x1f0c3da87e30e36 0x28cc4d58bab0e1a 0x230c2a588c50bc6 0x147c45e8519078e) (w 0x19445c80010156 0xedc2498cf08cdb 0xf6c225841d14da 0x159c3368cc3089a))) (q (q (w 0x14ac4238519078e 0x2ac465851f117a 0x19b646380651172 0x11241dc87d91175) (w 0x18242c98589182a 0x1ed43f1871b0c0a 0x26ac5d5870d0f86 0x230c2b385e31466)) (q (w 0x146459988b10f9a 0x14ac42380010a96 0x22e4055851f117a 0x231446588c700ca) (w 0x28cc586864e8f33 0x230c46082930ab2 0x149428c83c70cda 0x147c45e88c70a4e)))) (q (q (q (w 0x19445c80ab1196 0x23043e68292878f 0x20141e3846b0f32 0x146403288b91746) (w 0x22f429385250002 0x232c29588470a3e 0x2e0a149c8c70156 0xf1e225844d083a)) (q (w 0x2d543da85570de5 0x143c20484431356 0xf1c23483b70922 0x42a58ba3100a) (w 0x1464295884708aa 0x22f457988c30bc6 0x22e414980ab0a3e 0x19b646588c500ca))) (q (q (w 0xf1c336846b1779 0x14ac423829308aa 0x1464465851f117a 0x19445c80010156) (w 0x265456a88c8878f 0x41451984f10602 0xb41db80b1020e 0x107453683cf0052)) (q (w 0x20940be844b089a 0x211c14984551816 0x232c28f88bd0a56 0x22e400080ab0a32) (w 0xf1c46288c100ca 0x8d437f82688cdb 0x2e142e585990e7e 0x1ed43d386050c12))))))) (q (q (q (q (q (q (w 0x218c0c689ab1756 0x143c2898409025a 0x230c1db85e30922 0x22fc402878508d2) (w 0x149c292854b116e 0x211c14984550002 0x22f403288b90a56 0x2ac28c88cb0a3e)) (q (w 0x45d188c50cda 0x32ca134c3c71182 0xedc03e849115ee 0x107453683cf0052) (w 0x9a4235844b089a 0x11545d1880502fa 0x19445c85190526 0x147c45e852b108e))) (q (q (w 0x600080ab1196 0x1332032c47d099d 0x1fdc1db40ab88fa 0xa4e069817a84d3) (w 0x265a1e3c41d14d9 0x28941a343cf8c7e 0x125c1e584dc8cdb 0x1bfe20083b68de7)) (q (w 0xd1a000c7e50001 0x1c4417547858d6e 0x1f3625e865a8f33 0x1f9632586491885) (w 0x6ea3f4c5610e89 0x221a3f8c02b013a 0x14ac2bb47f58252 0x20162f188dc8aef)))) (q (q (q (w 0x177a422c31511c5 0x10a422748478ac2 0x22ae1b386849103 0x2c841ec850d089d) (w 0x138c25989d49167 0x230659083d9117f 0x9aa3fac12b0fe9 0x1bee36e86fb00ce)) (q (w 0x230e08c811d0d59 0x23161888369073d 0xda41cf82c50d05 0x46c08f86aa9197) (w 0x3c00688869343 0x12cc31a49a58012 0x19c46949af897a 0x27761c78864936b))) (q (q (w 0x12824f2c561135d 0xe0c46749e78966 0x62c0cc8a0590ca 0x161e30f858694b7) (w 0x299628a80a10a1d 0x1dc21e7c361079d 0xed427c47718bc2 0x39c64944f789ee)) (q (w 0x13e634e89de81cf 0x2a161bc83771349 0x24e0b1809302cd 0x32e2548c20903dd) (w 0x2a8e2b089e50dfe 0x2ac615486550c6d 0x57c0b0824f00b9 0xc9c19689a4957b))))) (q (q (q (q (w 0x2b56225872c9583 0x2a94575ca0f0061 0x2bce29e8111031e 0x2c8405b8aad155d) (w 0x2bcc421813114f2 0xc3c286841d0532 0x266c56c8cad10fa 0x14f453789f10e5a)) (q (w 0x2abe56b8ae30ab2 0x2abc433838715c1 0x2dc5974aaf8a7a 0x29e43fc8b210fba) (w 0x18d4147809f0c7a 0x158c557887b0c76 0x143420e8ad70ae2 0x2b64656887d061e))) (q (q (w 0x29bc4f8872d1336 0x2acc31c4aaf8a7a 0x159c2c984bd0cd2 0x2c542c8858f13aa) (w 0xa841eb80b714f2 0xc3c557887516fa 0x32b44cd887d15b2 0x1a1c56b841d0a1a)) (q (w 0x14f44f8872d14de 0x1cb45878a6e8a1b 0x2ace58d844a955f 0x26ce2728b1b1365) (w 0x18e4342828f1599 0x176c61485e1159b 0x75c12e825a95e7 0x15fc5858ae115ef)))) (q (q (q (w 0x1fac53b87911506 0x158c57e8b350fc6 0x219c1b38af315c6 0x29e41dc814100a2) (w 0x2f5c43f884314e2 0x444557809909ba 0x146425d84c117a6 0x1144343850f0a2e)) (q (w 0xedc24589b310f2 0x1e46537872d13e2 0x143453c80e915b9 0x137467385130132) (w 0x26cc3c8841d0886 0x29bc1db848b0e5a 0x1cb4234846b13e2 0x144404c8a788f23))) (q (q (w 0x156455689a28fd7 0x1e4456a49a390fa 0x2b561b38842955f 0x16f2570c50f13e1) (w 0x26426f8af3995a 0xf2c56b83d70932 0x1e445498a79089a 0x27c4557841d14de)) (q (w 0x2d745754aff8e5a 0x19cc3cd83010e62 0x63c2dec5bd0c9e 0x2f4c25d84c11086) (w 0x29dc3fb8ad90a26 0x2b5c2b183b7168e 0x2bfc43f83d714e2 0x29e424c844d0796)))))) (q (q (q (q (q (w 0x2abc20e87911526 0x2bae4f88a6f0e5a 0x29e257fc1d70b21 0x38e53780e301d2) (w 0x16542038cad10f9 0x38c56e4b038b26 0x29bc26e84e50a1a 0x143639689f1083a)) (q (w 0x18ec65689a310f5 0x126404c809f09be 0x2a5c1b688429347 0x283c28c8bd30062) (w 0x268c5a38a770a26 0x158c53c83b70932 0xf5c1ec83cb14e2 0x10742048a6f0772))) (q (q (w 0x21fc2f1872d13e2 0x2b5c5718aeb10f2 0x2d1c6014a0f955e 0x21f4544887b092e) (w 0x11343964a7190fe 0x1e463c88a0f1513 0x1cb453789d30fd5 0x143428947eb93e2)) (q (w 0x27c45448ce70fd6 0x27bc53784dd09ca 0x2b823f5c9f10e5a 0x29bc3f584d91566) (w 0x26428b4a0f8e5a 0x27c453c8a0f09be 0x29bc39687eb07b2 0xc7c19880ea941f)))) (q (q (q (w 0x19cc180839f0062 0x2944561863d155a 0x1a1c3cd87930e62 0x19ba18fc87f06ce) (w 0x11442aa479399c6 0x21e43f68b731426 0x21f455685951586 0xc7c2bc85930f26)) (q (w 0xee443f868709b2 0x210c0c8851907b2 0x29bc39683cb17a6 0x21ec3c8880113e2) (w 0x145c4f8419194ee 0xedc59a8190863f 0x28e40a08b1b10ce 0x15c42b189f1063e))) (q (q (w 0x29bc39687eb0796 0x283c50e8a0f0016 0x29c20c8c9f10e5a 0x16f42b888791656) (w 0x2cd4260884314ee 0x21fc2858bd30976 0x10242b8856315c6 0x1fdc56c81950886)) (q (w 0x107453c83cb076e 0x1fac1ec89f10322 0x1e44400872d14de 0x137c5798878863f) (w 0xc7c28980991346 0xee42b8856315c6 0x107453c83cb0886 0x1fac1ec89f10322))))) (q (q (q (q (w 0x18aa0c8c72d14de 0x308c595431f8532 0x2a6430244d9963a 0x21f455685950c52) (w 0x119c22245558d0e 0x64424589d68b7b 0x1e6e3968a6f13e2 0x1cb43cd8abf1511)) (q (w 0x29bc4f881910916 0x1fae31e86748f37 0x122c1db8cad05f1 0x268e53789f1092e) (w 0x1ed43d2857316c9 0x118c39686870c0a 0x15ce2f187911002 0x94222841d14f1))) (q (q (w 0x32b427185731606 0x126439689a3076e 0x200423185550916 0x2b8c43f85e30f22) (w 0x21ec53b879b10f2 0x11d453789f1092e 0x135426c40258322 0x178c2aa80250796)) (q (w 0x29dc3cd887908c6 0x11d424b848b10f6 0x1cb45378ae30322 0x15c43c8880113e2) (w 0x2c7c1db402590fe 0x17542ef82470bf2 0x29bc24b848b0aca 0x64656b89f10e5a)))) (q (q (q (w 0x272c5a48ce709b9 0x17841b38acc89ab 0x177c2ed88670aca 0x29e43fd80510282) (w 0x1a1c4d98099076e 0x145c088851913a6 0xf2c5e9884315ae 0x1cb44e58a6f09aa)) (q (w 0x26458c455593e2 0xf2c2aa8a3914f2 0x272c4e9851709aa 0x21fc0128ad70322) (w 0x15c44f8872d14de 0x64636f874c804b 0x32b41db8c8d05e9 0x21d41eb8ad70ace))) (q (q (w 0x122c24b872d004a 0x21d226ac9f114de 0x15563968025161e 0x15ce26e87f109c5) (w 0x2b743ee830f0f31 0x2b6405b80e30cc6 0x266c5be887d155a 0x75c2b984d5195a)) (q (w 0x159c2c485910b26 0x21d41eb868710f6 0x107456b8a6f004a 0x2752071c72d13e2) (w 0x260c28685130976 0xf5c4f880e3092e 0x29bc396802510ea 0x2ae2012ca6f0aaa))))))))) (q (q (q (q (q (q (q (q (w 0x16242c8859303ae 0x9629e802481c7 0x145226ac09b037d 0xaca286c517160a) (w 0x18ec31a855585a2 0x1cb62f486808d0f 0x139426f83f707c1 0x1e4624b863a8e9b)) (q (w 0x125c31a82d10c75 0x1e64159863a8f33 0x109c288479b892e 0x268e1c780248f4b) (w 0x16242c8820903d9 0x22fe45f8b7c9367 0x5ea4e9c9a31179 0x12cc27149f18256))) (q (q (w 0x274a507c3d91642 0x19ac2ea49d38a6e 0xf5c2c8466b8bbe 0x42424580b494df) (w 0x208c3bd84ef18da 0x2d618083090616 0x1d2c05a81931549 0x1d7c0e081cd0f36)) (q (w 0x22e205ac8871116 0x14ec4d180b51166 0x4b40888389071a 0xc44e9817b0276) (w 0x268c45d80250706 0x268c45d40318a72 0xfd428640b58a72 0x4ec0e6c44f0896)))) (q (q (q (w 0x22e40728a6d083a 0x268c0128031016a 0x22ea018c53b13a6 0xc409c817b01c2) (w 0x14e44e989a3004a 0x14361eb89b28063 0x18b23a5c4750c5d 0x5d4012475f8532)) (q (w 0x5dc01241758062 0x2ca422740258062 0x1f0431640318896 0x18b614c82e682ef) (w 0x2c9c0188499078d 0x9429b88c1117a 0x22fa012c1751346 0x12cc2e1403187ae))) (q (q (w 0xebc2b48aa882eb 0x170e1eb858e878f 0x208e20083f909c5 0x964d180251675) (w 0x139426f83d11649 0x9601280b49167 0xd0a05ac5a90b15 0xeda1b1c29106c6)) (q (w 0x83c33748b99502 0x22f61fb83e2841f 0x19c245fc5590c55 0x17e237fc7750dfe) (w 0xcd40e7820b0c36 0xedc4c484010ce2 0x2ac41be85d714d2 0x18d405186ff069e))))) (q (q (q (q (w 0x21e237fc9af0c6e 0xb6400049a380ce 0x274e06684ce85b3 0x29b6434818b1015) (w 0x23dc43c811310ad 0x29de295854e94e3 0x253cc5f50bad 0x2a5e1c38a89804a)) (q (w 0x28c37f86730eea 0x2e4237fc6370c6a 0x2bc43444a998d32 0x244454aa586c2) (w 0x1c92557c00f001a 0x2ace0078009001a 0x24006800f145d 0xbde17b86669573))) (q (q (w 0x1642561cb7707bd 0xf0c4814acd8ac2 0x15842c54ad79212 0x2b761dc859095b3) (w 0x24ca570c4b50941 0x2172571c45b08c6 0x1d32290c51f0a42 0x109c28b4aeb8936)) (q (w 0x214c295895695e3 0x267403245218a42 0x2bce2ac88da933b 0x21da581c63d1765) (w 0x9c45594b058bc6 0x88453c4b0b84ea 0x2c6609a8514962b 0x29f258dc4590aa1)))) (q (q (q (w 0x16dc2c5858907ea 0x2cb601b81069653 0x50a597c5a90c29 0x1f0c3174b3380a6) (w 0x120e2da84829673 0xeda59dc40f0a05 0x29443b24b3f88da 0x2d1609b85129683)) (q (w 0x1294643800707c1 0x1a342f18bc496ab 0x19cc65689e696d3 0x1bfc31b80a305de) (w 0x66440049e78b9e 0x2e0e28f88709703 0x210c5098b450a9e 0xd841b687db10ce))) (q (q (w 0xc5434589970cce 0xfdc4cc4b89832e 0x285c4c34b918802 0xacc005866a972f) (w 0xeda5d0c1e303c2 0x2e961e68ba393ca 0x19545d8cbeb1565 0x107c5a64bb38ac2)) (q (w 0x18dc3db80a30e4a 0xf6c2b08ba51766 0x2be657c8724974b 0xf341ed8ba5044e) (w 0x177c20f8af8974b 0xf341ed8561174a 0x16c62d8858a95f3 0x18d45d2c653076d)))))) (q (q (q (q (q (w 0x2be61e6856115f2 0x153c421817d02bd 0x292435b877d0ffa 0x1a2c28f84cd0eda) (w 0xd640b24bb390fe 0x2ecc4334bb99086 0x177c5d78051009a 0x21c42a48725083e)) (q (w 0x11d424884b9092a 0x2cdc1478b3510de 0x2e842c5404d8ac2 0x91c5d78ab30b5a) (w 0x158462a85df169a 0x1ff455086629743 0x59466c88430b26 0x8bc1a681cf048a))) (q (q (w 0xd36433868b051e 0x2c2c55985ad0c2d 0xd362e9834d162a 0xd3453c85ed1565) (w 0x594421434d883e 0x17e4515825304a2 0x33622f6c87f0bc2 0x1ff60e782210b7e)) (q (w 0xe0440f8b8910d1 0x162c10882130216 0x1ff4559822f03c2 0x219c1a685ed14b2) (w 0x27d426a82af013e 0x1024221841f0e4a 0x152443f868b1742 0x18f432b84c510e2)))) (q (q (q (w 0x2cdc02686351396 0x21f41db8b3513ca 0xf5c1ed83cd15f2 0x1092026c3b90ac2) (w 0x21c21a6c04d09f6 0x2ddc1ef834d1166 0x1584559822f03c2 0x10921a6c055009a)) (q (w 0x33641fc83df1166 0x26c1a681cf0442 0x28c15582af013e 0x1540268561000e) (w 0x73c1c5822e869b 0x1c8602687208ffb 0xd0c550c16515a9 0x2eac5dd871b0222))) (q (q (w 0x1ff455982450486 0x1314159887f0d16 0x2cd424886350cae 0xf540a38721076e) (w 0x219c1a6872507ba 0x85c43e804d0ac2 0xd361a7828f00aa 0xd3e1ee849b0e49)) (q (w 0xf543a8849d0e49 0xd3431d8b37076e 0x1342b085d300aa 0x12742108724869b) (w 0x300c3feccb70e43 0x1341da83d107aa 0x22cc1ef4ad58ac2 0x22ce003809f0136))))) (q (q (q (q (w 0x2fd40e78a790b7d 0x22cc39283dd14f6 0x108424886350cae 0xedc59b85d7009a) (w 0x22ce2b0834d15aa 0x19fc34085231771 0x131434589ab0fc6 0x123431a887f0c7a)) (q (w 0x14027805307be 0x22cc43884250a82 0x178456a83b7166a 0x21b42b0834d0bae) (w 0x2e821a6c87d009a 0x2cdc24686350cae 0x8ac43148b38ac2 0x15841a685df15ab))) (q (q (w 0xf7445983b695f3 0x147c5e848b3869a 0x207c1c0830f10d2 0x219c11788650216) (w 0xaa415282cb059e 0x178443f8a7b0d16 0x27942ef8c55048e 0xb41db8561166e)) (q (w 0x2be445983df0052 0xd3443e804d10e2 0x18d432b8a7a8053 0x1341ef83b70922) (w 0xd342ef8c55048e 0xa645980290ac2 0x19aa016c49d1805 0x292c43281e7070a)))) (q (q (q (w 0x1fc404b810b103e 0x300c4fe868b08ea 0xb4112863d10fe 0x21bc0a38af90e4a) (w 0xf441ea83fb16ee 0xd3401483b507ee 0xa6026856110fa 0x31542ef82471761)) (q (w 0x15841fb83d50ffa 0xa432a8653009a 0xa4329834f076e 0xbc1578724805b) (w 0xa2112c58b19b2 0x1464550434d974a 0x9443f1867f0d02 0x1a344d585e104a6))) (q (q (w 0x2c5411088790bae 0x2ec42b081cf044a 0x27d404f809510ce 0xf441ea81470e4a) (w 0x18ec1a683f70b5e 0x158431e8655005a 0xb643f8029009a 0x51e31b82a50dfd)) (q (w 0x2e8c33942258ac2 0x18dc05182b305de 0x1bfa177c5610c6a 0xf5411282ef055a) (w 0x18d431b80a30e4a 0xb60148561005a 0x177c21089e70c69 0xa401682270bae))))))) (q (q (q (q (q (q (w 0xbc433b42258ac2 0xedc1fb85af16ee 0x2fc455982250ca6 0x8962b08029054a) (w 0xfdc2d7838718d5 0x194c32a82b3076e 0xa4016800b0ac2 0x158411286ff044a)) (q (w 0xf443fe40298052 0x1402685df076e 0xa459b863b005a 0xa60168ad50ac2) (w 0x2d34016c5ab076d 0x2acc1528b37009b 0x15411582271366 0x15842c88209000a))) (q (q (w 0x1c92112c0291332 0x18dc11780a303d2 0x89e32a8ab10c6a 0xaa439281e9045d) (w 0xbbe31a86370146 0x2acc17786570099 0x164410482470ba6 0x89401489990ac2)) (q (w 0xbc628f84fe809b 0xbc43b989950cc5 0x1c8424d88710a92 0x1a2c43181e90e4a) (w 0x195c601887f08ea 0x89c177887d0c7a 0x164c2b0859103a6 0x102411280291332)))) (q (q (q (w 0x1c92026c04d18aa 0xabc4d942258fc2 0x8962c88225000e 0x134559822110c5) (w 0x26642b085910412 0xe1c159404d8052 0x218c0f3c1d303ce 0x16fc1da865d0c6e)) (q (w 0xa44cc85910412 0x1342eb85f903a6 0x194c37f42278ac2 0xa44cc85af076e) (w 0x14c2f642ef8ac2 0xbbc1568867044a 0x124425c802510e2 0x2cd459b863503ce))) (q (q (w 0x89c2d783b70ca6 0x21e42fc868d03a6 0x175c01485911332 0x158402685df0812) (w 0x30407141e790fe 0x9c085881f061e 0x21942c889b30056 0x14c0b240e390de)) (q (w 0x38c0f48725009e 0x21c42a48a2b1086 0x18d4433848d0922 0xaa416682cb059e) (w 0x2cdc32b868b054a 0x21f45598b3513ca 0x79c2d48a79005a 0x26642c8820910fe))))) (q (q (q (q (w 0x17842ef84090052 0x38e2b0804d0bae 0xb455982ab166d 0x26642c8820914f2) (w 0x38c2b0804d0052 0xed432987e88217 0x8962d783b683cf 0x28c31a81e71806)) (q (w 0x38c2b080291332 0x74c2fc40e38216 0x2cdc1db85af0cba 0x175c08580e30c6e) (w 0x15840148999009a 0x1a3c34a89808053 0x1a741848b8c809b 0x270c5b740e3832e))) (q (q (w 0xffc2df410b8ab2 0x18cc05182b883cf 0xfe43f7422785a2 0xbec2aa42a589ba) (w 0x123426f86350136 0x21ea154cb37135e 0x12f445c42ab8052 0x2fba156c6770ce2)) (q (w 0x5fc66a42b98b6a 0x13741fc867682ff 0xbbe37c874e859f 0x15ac1d483bb185d) (w 0xbee0c68b8085e3 0x234a1a6c3811161 0x26921a7c8df08b2 0x43a1eac27d0506)))) (q (q (q (w 0x26d44034549815e 0xb4c0bc815c8aab 0x5e60578549020e 0x17b606980d7110d) (w 0xd3237cc4c1170d 0xc74560434d86fe 0xbee17d8a6c863b 0x33ca06cc0d90bd9)) (q (w 0x150c5fe45ed8d22 0x1c8600788608a87 0x2bf23b9c68b0fa9 0x151c4e947d58d1a) (w 0x19629f80648fc3 0x32523ddc5410f75 0x1a2c46247e98a72 0x13e629e84f88ffb))) (q (q (w 0x2c6a1e3c1b9078d 0x1a7463d48618d32 0xb3e27582ce90c7 0x1ae2459c3ad18b9) (w 0x1a6462246b98ade 0xae60e782b89173 0x271a178c3c305e1 0x66c0bc48c58d26)) (q (w 0x26be3458b5082f3 0x2a523b7c6990edd 0x15b462149b58d22 0x232e34888ca9387) (w 0x229a3f2c56d0fc9 0x1a541cc48a78ad6 0x271e34c8b848733 0x30aa3f4c68f0fd1)))))) (q (q (q (q (q (w 0x14fc05545398a72 0x14fe2758a5e8157 0x1dba430c53b10c1 0x15045ab476f8a76) (w 0x279e3478a0c93a7 0x2a92506c6911901 0x1a7450d4a2b8d22 0x292e1af89909437)) (q (w 0x1af635286bd00d9 0x142e029850b0851 0x29b659b865d0c6d 0x29e600280070285) (w 0x2fca54ac5190a25 0x15ea550c9990ac2 0x106c0e64aa58ab2 0xbc2c28a909563))) (q (q (w 0x2b561f084e29583 0x2be62c58b770b7d 0x8ba57ec05b00f5 0x2c2e2eb85d500aa) (w 0x262a3f3c7e70b49 0x17e42eb4b1b8836 0x2b0e561859096a3 0x18525abc40f0b99)) (q (w 0x11f431445d18ba2 0x2e0667385128c53 0x7025c2c50709b9 0x2e1e004800d001e) (w 0x196a5c4c00f0375 0x18fc4714ba1896e 0x2e960318aa89747 0x18d226cc4c109b1)))) (q (q (q (w 0x125c5eb4baf892e 0x1e5621087949763 0x1cfa5d9c5f90bb5 0xfdc58b4bb9933e) (w 0x19da5dec4df09ca 0x18aa5dfc3ff07fa 0x11d454a4bc18f82 0x1efe3df8772952b)) (q (w 0x2ed63458bb50ee5 0x1f8c2808b030d05 0x2c0e4ef89ab05fa 0x12225e2c3c310d9) (w 0xa443b44898786 0xa64174402990f6 0x20961c78824978f 0x3c00680090f0d))) (q (q (w 0x3c00481bc979f 0x214e089885297a3 0x214a5ecc5a919b1 0x2f441848538242) (w 0x12c02e4bdb819a 0x26da02ec16702c2 0x4844214bdd8d2a 0x2fc46a4bdf822e)) (q (w 0x186a05fcbdb104e 0x125c5934bdb88d6 0xfe4200898297e3 0xfd41fe898297e7) (w 0x6fc20e82a497ef 0x260c31c85810136 0x2c5c2608b351762 0x2fc45848bf3076e))))) (q (q (q (q (w 0x2dba5f9c4970a26 0x3341754bfb8d1a 0x2ffe089817e97fb 0x30061848185073d) (w 0xd0c1a28047043d 0x7dc16281c6980b 0x3740de4c078ade 0x11f43af4c0981aa)) (q (w 0xa2e105828a8ebf 0x2e32605c00b0565 0x19b42814b8d8616 0x94c126807a8cdb) (w 0x3046292873c981f 0x2daa60ac4510651 0x11742f54b6b86d2 0x305e4cf87ce8bd7))) (q (q (w 0x1f8c1a9c35319a5 0xb1435c4c1b9356 0x1a041cf85270a4a 0x1cfa610c5e30faa) (w 0x2d4c611c5270a4a 0x271c6108369133e 0x26ac39387b50fc6 0x305c3264c218bc6)) (q (w 0x10842ef4c17858a 0x30462938c109853 0x77a5fcc1e917f1 0x1640ae4c2b803e) (w 0x11641948928985b 0x2712617c93b08a2 0x1ea42e44c358b2a 0x30e620d8a64986f)))) (q (q (q (w 0xca261dc41d0fe1 0x10742254c3f88d6 0x310e08e869e9883 0xcba622c5a90ce1) (w 0x63429e83610d22 0x16c60f085b0988f 0x8f408e806b1551 0x1adc14b8681068e)) (q (w 0x1a245158a0d0fc6 0x24f448b89291356 0x14f41b086911126 0x17c2494c303031a) (w 0x251c19745f18dbe 0x63429e83610d22 0x30dc5fd4c4d9206 0x1e143444c518bc6))) (q (q (w 0x178455f86188f0b 0x1a044a183071252 0x1f8c12e8c21073e 0x24fc4d58a0d0e4e) (w 0x1a44449893d122e 0x24a60c6853d06c2 0x314e29e818d065d 0x21ba62ac0251455)) (q (w 0x3176348836118a6 0x3162626cc4d10dd 0x29a433986770ca6 0x317418083091062) (w 0x26dc3e88c2e9063 0x250c3488025031a 0x31344a0886f1062 0x240a418c90311aa)))))))) (q (q (q (q (q (q (w 0x30124a0c86f188e 0x283411a86df0dea 0x1a24515818d0d6e 0x1a44449893d004a) (w 0xc1c18186f586c2 0xa6443789031282 0x20c641888d5128a 0x308c1358461136d)) (q (w 0x308436f86af0dfa 0x1f8c50682190d06 0x944d5818d1252 0x1a44449893d122e) (w 0x2cdc31e893f06c2 0xc2c18383030c6e 0x240c46a856318ba 0x18de437861f0b82))) (q (q (w 0x2f34494c4510fe5 0x14943e7864c979b 0x178c60d899f0d02 0x284c3f18bcd1286) (w 0x24f427c89ab141a 0x17041b086911126 0x2f360c680250c3e 0x31744a383030616)) (q (w 0x21bc48188d50c6e 0x1d7424246379062 0x18ac31786e10c8a 0x1f0410c81190242) (w 0x1a445d58a2b0ece 0x6c176475d86c2 0x4641e380c9180b 0x1d74388821b0432)))) (q (q (q (w 0x943448a2b0ece 0xd843488893127a 0xc1c18183c78532 0x20c431b89451282) (w 0x21bc476890311aa 0x18ec59b84a08c6f 0xe041c786368ebb 0x20c60988afa8c6f)) (q (w 0x1cc4344c0250d11 0x32434f4c1b8742 0x97c1818ba4985f 0x1a445068c5304c6) (w 0x85c12d4ba586c2 0x9aa626c1d7188f 0x2f3437e893f1842 0x47437a86df174a))) (q (q (w 0xc2c18383030232 0x314c3b38235128e 0x24f448b8a0d1456 0xd8434888d51126) (w 0xa3c29e861f1206 0x634476886f0c6e 0x1bd2135c86f1206 0x25041838303078e)) (q (w 0x2354437826b128a 0x23b44818637051e 0x14ac1d2426b871e 0x1a3c29e83670226) (w 0x48428f8a18874b 0x9aa1e3c68f0a7a 0x2a4076426b8702 0x1b7e22e8bb88c6f))))) (q (q (q (q (w 0xcba37ac03700f9 0x264237ec0250d3a 0x1942449c0250d3a 0x1ba435346518956) (w 0xccc2da86788dd3 0x23560128baa8cf3 0x2522476c3450e36 0x11cc225426b84d6)) (q (w 0xfac2d344739316 0x22ea2d3c57b0afe 0x464621426b84d6 0x25060618c2e927f) (w 0x18ba4a3c55d0af5 0x156c328c62b0ca2 0x1a9c35786e50f9e 0x156c321862a8dcb))) (q (q (w 0x16924a4c78d038e 0x8fc304860707da 0x2fc437423f8476 0x264634e8c528b4b) (w 0x28ae2ef80510399 0x150a335c41b0cd6 0x9342ed4ba5881e 0x316430d42418482)) (q (w 0x11025e6cb3f1773 0x1cfc20c83bd08ae 0xe2c45d43bd8e9e 0x94506441984d6) (w 0x1d3e2ac862e8883 0x186a217c42f0be5 0x163a2f9c5ab08da 0x1e9c2e64c2187ee)))) (q (q (q (w 0x169a617c5591756 0xabc6454c438f46 0xc6e18d8548855f 0x24122a4c0fd00ed) (w 0xc2c4244c538fa2 0x2a7654e82a298bb 0x317e4c0851f12a9 0x1f4c1cf867d0ccd)) (q (w 0xdcc1ba89a498c3 0x1a94366812698c7 0x1a9623a87e0824f 0x1b361d483ad09a5) (w 0x2a760db808b1539 0xc1c634c2630745 0x3345c5878a98d7 0x31be18186a69717))) (q (q (w 0x31c6034806b024d 0x31ce46d85a911bd 0x2b8c40784591029 0x2b8e28f8c18901f) (w 0x11ac2da82850c35 0x2aec42288269833 0x2aec580882a908b 0x2fc060881e9577)) (q (w 0x345e84b018992 0x2dc65b8860a97a3 0x31d614082850e41 0x264a23dc59308f5) (w 0x2e0c43f4c77881e 0x31e61f084e09707 0x198a63dc28f0ecd 0xcba63ec56f0ad6)))))) (q (q (q (q (w 0x31fe43e88650616 0x235a640c5a90ced 0x2e1a49dc93b019a 0xa0457e4c838656) (w 0x2984215850295fb 0x10ae28e8bab19a6 0x308a642c45100fd 0xb443904c8b96d6)) (q (w 0x2bf62358afc9923 0x2332649c7d111c9 0xdc03b4c958242 0x14bc058815e9943) (w 0x34636180d09947 0x1da35cc3ed0d71 0xa643b346c380b2 0x329622b854c8ecf))) (q (q (w 0x102e281840b0a01 0x329e19586550ce5 0x32a634e830b0cd1 0x32ae25d84c3020d) (w 0x1aaa657c3c30afd 0x178c4994cb38086 0x317442d4cb59262 0x234c185893698bb)) (q (w 0x240078758996f 0x11f43174cbb801a 0x64c5254cbd8532 0x24844df4a4b8d3a) (w 0x1e1a4dfc8a112ba 0x147c4a74cbf8256 0x93c0af4cc392ea 0x1c4c18c424f86f6)))) (q (q (q (w 0x332e23c8a368e27 0x1d72667c1831099 0x60c5bc475d8e42 0x206c033887e99ab) (w 0x20ec0cb890c99af 0x6340c3882a99b7 0x6340cb881e99bb 0x3c5c3875c99c3)) (q (w 0x3400488968ebb 0x60c40e4ce3801e 0x63c421481d830e 0x32ea0c7c81d103e) (w 0x207a40ec27d050e 0x1ffa0cac18b032a 0x6560ca8801030e 0x32d649c8cb50d09))) (q (q (w 0x33ae0d3827d074d 0x220a073c4ad01cd 0x33aa522c065148a 0x4844ab4ceb86f2) (w 0xbd42714ced91fa 0x33ce09a851099df 0x28c2677c3d719dd 0x79c38e8c891876)) (q (w 0xf5c22482f50e8a 0xf5c27141e795f2 0x340048b8885eb 0x117422f80e69463) (w 0x2f745a988c50fa6 0x73c5951356 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,846849518089057877544720253000),(18,95),(20,1040418382992457758),(22,132506789404884),(24,127008023109782),(28,116559575130249),(29,900821639964467334),(38,2031745),(46,66497856829283426775498896),(50,1540294300586926102),(73,8117414157133615882380),(85,1540294300586926150),(86,64383048328715367900954771),(89,6494033124652764766344),(90,1121528813870399654),(93,132505044304017),(95,963870386016215063),(104,118477903405421912725274630),(108,716156463526002742),(113,423374102792110105),(115,21270163250965454835942612282580156448),(120,4722789871818260496410),(133,38689869460746878073749542),(147,1825580289944514897476308764278790),(162,981886983952629915),(163,9187577560622870315189),(166,13892198475),(172,121508719665298),(182,576522881019273248),(186,119311441748175),(187,1878064824006098994),(188,65288672696703320975310984),(191,86441664338046867269173273),(199,86871888822305),(200,12212194965348715659298),(202,86871620321313),(216,80273610948643),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(226,1058466873409249419),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,120410416431258),(234,194621209362531),(238,136904768684089),(239,1324114368224616454),(242,851282596369686674),(243,5030636817228700979763500968902807),(246,819750800968704134),(247,1035927981128999046),(248,1035927981531652230),(252,846853145309238580850876645446),(262,9150670557827942711496),(263,108208048433055081740124230),(270,1751932143837470730),(271,1342130966025822218),(274,136904835915988),(275,134704335896755),(279,837765199746654346),(280,1053944578930204810),(287,7464818089662154145019176805572648),(288,129206173704365),(295,4462605538907061055616509398958228),(308,118210923012243),(309,117660227911766),(319,1089990971155439762),(325,8855301948225745174700),(329,720663361889706131),(335,11289668611578937106450),(336,1040449725315375251),(337,11289920815357093109778),(338,8597218685024632193230),(340,1094498968695120058),(341,1058472916629209118),(342,1121528813937164464),(343,1094498968963309715),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(348,1121528814071316649),(359,1121514518809747640),(364,13825851550),(375,2711851),(376,297137346941367964621597106216),(377,986403780538114202),(378,1040450275608486038),(379,38690090862203211298045984),(380,1121529362619441353),(381,105563720646689),(382,3514715),(397,65288746582760457151651976),(398,869296444452053046),(399,13651113095330338922551),(401,1121523865061089449),(404,129207314809039),(407,4722789856972772933664),(422,1581110),(423,1080977172481056822),(425,7707632599820793068957096267358240),(426,1121528814205984976),(433,11585118260682304167978),(439,1058466323519676623),(460,4464634540575400001568),(466,4611951758295341195293),(473,14794739153262386675778),(478,4549806655356813774616205968754182542806499338),(483,37782289530698984778358806),(484,13355924648406880313355),(487,37783396492972694656450592),(490,7121262966551994310710),(498,13893156939),(505,1630361895557636173),(517,470969905499491962500187657180306317983750),(518,247605539200120032794440384522),(520,1099011915513651410),(522,12175256455500821782538),(523,12175328513094859710474),(524,14362820694),(533,4722789871267564748826),(535,13429788193594314154028),(540,4722888963654916227154),(544,562985691509030944),(548,1044962122311327951),(554,1094495670428213395),(569,131955288522896),(571,1121529913046376658),(573,132502963167313),(577,1121528812326559913),(578,12470404365078758055954),(579,9150679564477508780242),(580,3813882065134531191873953630735951853125124130),(611,9187564043226314367183),(613,1044962121035858055),(618,98416425255046),(620,616568195199875894981376540872),(633,132506856325225),(635,136354006220952),(636,28723126303),(645,128657693171867),(646,69823804979453883109982342),(656,14631010397),(660,1121523315305160857),(662,2515266406971510306941989988876316),(668,1540278906819895321),(671,9187568539678377894089),(673,12765561280205473407007),(676,65591900280288359054712972),(682,927841588460568607),(685,194620672491619),(686,194621209395299),(687,11806479192865622130736),(689,15705358563),(690,16242229475),(691,16242262243),(697,972895730300936330),(699,38690238337060663837589533),(707,124807925784691),(721,75264598474127207284015278),(722,7896026205551489368087),(723,891425031574052344718489354278),(728,1121523315976298665),(733,1121523315976560841),(734,1085481323207401670),(737,1044962121573064870),(744,8892389116999019921579),(750,1062978719843696715),(757,13577380167729594302541),(758,11806479192865622065184),(760,2271899778577775211286597128749090),(761,1085494517279621265),(766,127008023109713),(774,5050916750045727257143868984533199),(788,13651113095330339184727),(790,11437499272096421175334),(792,86441553801713007995387935),(795,529893348768813499840763961478),(806,13724918087124272185396),(807,108207753240109515046445154),(808,921139219441970303187357696050),(821,8670987648569691291822),(822,232760536037143348928926007322),(828,9187577559522083152025),(835,8966135548799832473746),(836,3539072),(847,14351864145614343323654),(848,1035945575932575878),(849,14499438098204019736582),(850,1540347076876361759),(851,14315123789751604543522),(852,2312442300355490579888528234397714),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,118211728769231),(857,3023169),(858,3514655),(859,3547451),(860,2434178864865653283477311055216692),(862,23576488605835282576654342),(865,7674566196924947456136),(867,3449113),(868,3514649),(869,3547417),(870,1540282755446235158),(872,3318043),(873,3383583),(876,1121530462063755417),(877,4722789838828884672534),(878,14499591230488700059682),(879,18777373889420711876228171802628988962),(880,14794739135668052885538),(881,38690090848692410603995168),(882,4125806661722910743014263376384913609589063714),(883,990912324880752787),(884,10884029392041627942946),(886,12322848430735546228806),(888,3350823),(889,8966104026902922125513),(890,7674750854956036858001),(892,134706416558269),(893,2271877487495047783010237644292127),(894,35738154893344),(895,9187577560622870315190),(896,3186995),(899,3350835),(900,2892087),(902,3449143),(904,3547447),(905,2434136759790973803798492227059736),(908,1121530462130938039),(909,3416379),(910,1040450275608510671),(911,277328793864097631546246447120),(912,98968060395688),(913,1094493471136465043),(914,711649014735487006),(918,114852675792886373519163437),(920,3547457),(921,3187015),(922,127007821791439),(923,3219787),(924,14647165200672710262850),(925,3285329),(926,14942313105852063088706),(927,15052993570294320398402),(928,3318099),(930,9150666051479267770566),(931,1035908187906162790),(932,3187019),(933,1666447868322136114),(934,8486470663288824971398),(935,13651108587333000773682),(936,1062978719844090062),(937,73752592536779443454320793),(938,3514703),(940,1080944184179867760),(941,3187027),(942,8966099522201434030248),(943,111829918476942290041921591),(945,132506856521809),(947,38689869402176441069002778),(949,3514711),(951,7584055375),(952,132502963200081),(953,14020088512500852293692),(954,837771247731761298),(956,1121530463204868153),(957,1116972981198831736),(962,4722789854223926640666),(963,1053922586415644778),(965,10551929453568162258970),(968,1094498968963571890),(969,1121529363693281496),(970,1058466323049701515),(971,562999986569347103),(972,1094498968963571893),(973,73450582456316567458594962),(975,1121523865060548665),(978,70730278001252019863765130),(979,3416427),(980,3481963),(982,1085494518957547718),(983,1121529364297220297),(985,27808651491856696322809878),(987,1121530463808970968),(988,129206576603275),(989,100949254004974105169363023),(990,127007486197895),(991,13688047119174080364604),(992,3416435),(993,3449203),(998,134706416525492),(1000,8389353504),(1002,14020088508102268911676),(1003,136355885326525),(1004,576508585757302815),(1007,2332704912893443004169322554933270),(1008,1540278906819895327),(1010,2535600817311215543840439949131810),(1011,2434149150677748454006948261855266),(1012,1585335794150318160),(1013,1121523865061097589),(1015,8486475169637500305608),(1016,116009685147786),(1017,193519415730207),(1018,6715331001493094449206),(1019,118211795427475),(1020,1693419988129865753),(1021,1103511116020621519),(1022,11806479223652350337056),(1025,837771247530205330),(1026,8633895950355312517174),(1031,131955220938833),(1038,7121253957702868148336),(1041,128107534688406),(1042,10671554584),(1048,8670956118424497135763),(1058,1116992773347090489),(1059,1094503917571096746),(1065,981870484633411611),(1072,1585329197416046624),(1073,1441187618913452057),(1088,1053962173465280650),(1089,10551947470165694996502),(1091,819735405792378934),(1093,837749804301860922),(1095,8634112159971199967296),(1097,35738154827808),(1099,981864992377716826),(1101,96718788228419618752167965),(1103,986399382491603098),(1105,1049465722005741770),(1107,2454431560583041301546289728946210),(1109,114852675792881974466011165),(1111,98967590600828),(1113,282280555275775397087943393298),(1116,13577366650333239771215),(1118,1035947225669755014),(1119,13651113095330943262770),(1120,118211392749703),(1121,123615100291544634567647238),(1122,544999334170386526),(1125,114859759342597481028821024),(1130,3408000),(1142,576493741612089370),(1172,193528072773663),(1181,8043744286519219970071),(1183,117570471193471488694116358),(1184,117570471175457090184601610),(1187,108211921663782136115421222),(1188,549957784193497929607120731413282958934050),(1217,1094495120471548102),(1218,1504246261309063238),(1219,1504264403250921542),(1220,14564360401),(1221,13893189833),(1222,2629919),(1223,11843233051280771596310),(1224,35738154893343),(1225,1558314196654440474),(1226,3449209),(1227,4464634519132641361952),(1228,1094503917638443206),(1229,14564384921),(1230,316947410142773538019680190486),(1231,123616834470152191827386402),(1232,122407096840658888262115334),(1233,1080950779504353297),(1234,819754099772031030),(1235,8486484160886587252763),(1236,4722726788434101485590),(1237,27717009502),(1238,282280554095039643588122443794),(1239,563016481593081912),(1240,576527280542302264),(1241,8523413684433464967302),(1242,37783211921949166198521888),(1243,70375053066272),(1244,4722758340022389440534),(1245,3383611),(1246,4722726814275510779936),(1247,594245071879327059109264850984),(1248,3481959),(1249,2535581007851665260734022372622370),(1250,576527279736995896),(1251,1657386792527913033),(1252,3088695),(1253,1058466873409683663),(1254,13208413748962376736809),(1255,968389932254576791),(1256,38690238422652149052342320),(1257,4722848418613416312911),(1258,119311240388806),(1259,118211728761031),(1260,116562259992721),(1261,3547423),(1262,100067302621214),(1263,28723642462),(1264,86441553801716306798895135),(1265,8855139778499468304443),(1266,1094503917571219669),(1267,37782916783059432370339869),(1268,113812943978641),(1269,954876934013632657),(1270,118210788794503),(1271,120410416398475),(1272,720663362091008139),(1273,15200662103973998108704),(1274,1094477525801844870),(1275,968361891486449817),(1276,11437526296992653131814),(1277,8966104026352293486731),(1278,136355885252793),(1279,14020088512500382261301),(1280,118211527385238),(1281,1085495067773821104),(1282,100059853537310),(1283,2629947),(1284,136903762043080),(1285,1121523864993988761),(1286,4612109392530448449568),(1287,968391031765778567),(1288,4722780864068645552154),(1289,3514721),(1290,2892097),(1291,3481935),(1292,316941063208379509286795165718),(1293,5050916748228279681007576045543456),(1294,990912328639307915),(1295,4612109392529710120989),(1296,3383643),(1297,12802616899589953421344),(1298,2842939),(1299,2580767),(1300,707150362641645626),(1301,8670987648569691422859),(1302,80273610948732),(1303,864771402066083904),(1304,98967590600871),(1305,28186771550),(1306,7969961829225159319755),(1307,2028448957264014187361744988487686),(1308,114363102093451),(1309,3383607),(1310,316949224343213723158590046230),(1311,2629943),(1312,777500098112323837167787278395),(1313,3449175),(1314,34759975013187609233186838),(1315,28412966809682179250143254),(1316,3383639),(1317,423374103060545565),(1318,2547999),(1319,11437373169657520209951),(1320,3416445),(1321,75263602133733207933354120),(1322,14315123807345938333762),(1323,70124486732194071539032209),(1324,1094504467595583658),(1325,100059182276625),(1326,3383631),(1327,8929206035155875651785),(1328,3416411),(1329,127008023118031),(1330,120960977551507),(1331,85766269542459),(1332,16711884953),(1333,13208413754460270542886),(1334,1117026313418735794),(1335,1040455773166624934),(1336,8855274911783164182555),(1337,8633787858466026315806),(1338,8929278060856559296542),(1339,12987084357369612992541),(1340,837756402579759239),(1341,8744797146709144993927),(1342,132505111175335),(1343,93696068076206599713513494),(1344,132505715417264),(1345,3481969),(1346,7121294492848293650486),(1347,131955691233424),(1348,174),(1349,127007553347719),(1350,120410080493651),(1351,6494024117452704669832),(1352,1049465169229701254),(1353,118211460325511),(1354,120406858768467),(1355,187),(1356,1657386792527921231),(1357,120410953375944),(1358,282270278373146871828672757766),(1359,3039543),(1360,73450914556265487358607560),(1361,8966176092743431536846),(1362,13208386729564038815782),(1363,16616688732438838669006218255830958086),(1364,2028404384168011861222355525255174),(1365,13872528070710057934904),(1366,1116979576859156510),(1367,837768498281513018),(1368,129207314800794),(1369,810742502202261534),(1370,114363102060679),(1371,13651153631026661179442),(1372,864790096045736000),(1373,1116998270905163831),(1374,66496823744058005491155082),(1375,132505379938511),(1376,128106460790951),(1377,8523413693231168536710),(1378,11584825526706189361181),(1379,1058466323385409671),(1380,7600923318221502128187),(1381,1121528814071611599),(1382,1094503917571063974),(1383,129206509420683),(1384,129207784136843),(1385,129207314800838),(1386,69521204589668203077222534),(1387,8486466149785069477952),(1388,1094503917638443174),(1389,7084261359569871495198),(1390,127008760971335),(1391,13651108582383788974135),(1392,995415378779332754),(1393,4722929496601049915452),(1394,11585073225236054728730),(1395,1103514963975757970),(1396,7121204408759574691976),(1397,73450730012249808406995078),(1398,11584848044704326213661),(1399,13355960682153647882282),(1400,8634062630277010899082),(1401,8486321992267675230262),(1402,132506722107441),(1403,96218676338727),(1405,1058466323049865370),(1406,8892262983769364078737),(1407,127008761233447),(1408,6715326495140123959319),(1409,4929066279031579845472555744329754),(1410,8633787863964255625246),(1411,972895730905194646),(1412,1094495120404332698),(1413,8707921672960638042284),(1414,3449191),(1415,127008023109834),(1416,16443449544),(1417,7084252354570109820987),(1418,1085496717980590253),(1419,14832836808),(1420,990912328102027403),(1421,129207314800841),(1422,1121529363693240532),(1423,1085485721589465289),(1424,968389382498336903),(1425,1914089222441615402),(1426,986407629500252314),(1427,986406529988247702),(1428,1085494518957547689),(1429,9187577558973267247304),(1430,65289410570967669760229521),(1431,1121528814205984944),(1432,990912329109119178),(1433,7490215850328657715346),(1434,133605831188693),(1435,133605831123122),(1436,1896078671618916402),(1437,104576031423286146071388186),(1438,1572993),(1439,132505379938449),(1440,3121495),(1441,1094495120471548054),(1442,990912328639144093),(1443,1094498968963555482),(1444,1058466322915647686),(1445,136905573990569),(1446,1094506666618839242),(1447,2842911),(1448,1080993118353195178),(1449,70375053164576),(1450,4908912642396202648349303235002568),(1451,13355924648408021327914),(1452,68725584314442),(1453,1053963273782313166),(1454,11806479192865420607517),(1455,2596457946921700691196017059119164),(1456,73752592532275843088703636),(1457,990912328638914717),(1458,13356005721448725102666),(1459,1121528813870252208),(1460,4612194984016132948048),(1461,123617277192009961460531234),(1462,9187573055923462799573),(1463,28455207006),(1464,4722875446808451612720),(1465,132506856521936),(1466,23287824478),(1467,127008761258150),(1468,86441664356061815668711446),(1469,7933050324479804768394),(1470,1040449725517127830),(1471,16617114724944771795730637837180223498),(1472,986407629500326042),(1473,119857371389982),(1474,8154447287659701821638),(1475,124806650757288),(1477,26296202859679909463449626),(1478,38690090763108074094198816),(1479,123616539322239865447612450),(1480,1094503917571219657),(1481,28412966809694823701012506),(1482,7453250304037310570635),(1483,1914091969341636678),(1484,1896072624640639046),(1485,12987084340326176464928),(1486,1044962121573015718),(1487,2596381189803450993653969628651551),(1488,134706416476340),(1489,9150404784419448447030),(1490,104576031414278396255363103),(1491,4722789852024635015190),(1492,38689094625413994817773590),(1493,27918336094),(1494,576529478088654877),(1495,1099011914909573335),(1496,1094495120471548039),(1497,1080993116742582442),(1498,4612231017210527318076),(1499,4722929496601989464156),(1500,1121528812595183792),(1501,4722789853673566847002),(1502,121510464995478),(1503,136903225057464),(1504,1878064824006230066),(1505,15200693646216236204092),(1506,7600770183740147687454),(1507,11437499272096421175318),(1508,38690090763120168722120729),(1509,145657470096019569166547312004427082432546),(1510,1121528812594921617),(1511,1053941280395296874),(1512,98967590625448),(1513,121510733349021),(1514,113813010128967),(1515,118761685926023),(1516,75264524642109965081100456),(1517,1085495067438088337),(1518,66526762369056),(1519,711654509138894875),(1520,127008023150791),(1521,2515308503280075497729613917339700),(1522,13208413754460270772294),(1523,38689094629932990963384342),(1524,12175256455500821782571),(1525,1121523315976634537),(1526,16443400392),(1527,1085496168627437740),(1528,1094495120403939478),(1529,1094502817254269082),(1530,8560329705974331457736),(1531,1094495120404390089),(1532,1040455772629491847),(1533,233104854622302),(1534,11437373169657520111647),(1535,86441664356074460052430873),(1536,96718788228420168440864793),(1537,1117026313418997970),(1538,1396146124410241031),(1539,14905496164052754554914),(1540,968367938397724810),(1541,837769598330101899),(1542,1121530461929537689),(1543,1067467472507240593),(1544,14942425704639981224002),(1545,120960977158227),(1546,129207314800721),(1547,19940793260981850140194676532354359330),(1548,1121528812259319953),(1549,576496490458251296),(1550,1040450275608019079),(1551,940873120095320660024565923891),(1552,1044962121707233446),(1553,15053106169082238533698),(1554,15200693613226860347424),(1555,131957167767754),(1556,1058470171944239243),(1557,1324114368224616471),(1558,56825417187140972093513867),(1559,38689869460746878073782314),(1560,2271899778577775247328590166507564),(1561,2271889873848535090615370251567138),(1562,4722911480553876996152),(1563,1914089222441812010),(1564,1058466873409659027),(1566,129207314800711),(1567,1085496717511090321),(1568,120410483581067),(1569,1010267275345448851108805279782),(1570,1121530463808970936),(1571,96768768655403),(1572,1121523315976626377),(1573,1080993118353580239),(1574,96768767647783),(1575,136903694680181),(1576,4612194984015730294826),(1577,981890280272166944),(1578,562985691509047338),(1579,8377170021389043361204896317169738),(1580,136905372803284),(1581,7383693401798483610300883088785451),(1582,9150404801458388541468),(1583,136354072559709),(1584,8357145077019869316715450512900128),(1585,6973711533059362496566),(1586,931039717589282765553613455432),(1587,8929215044004330766538),(1588,96718788228417968478093329),(1589,96718788228417418722279441),(1590,972895731106177177),(1591,960671696029278924051612762146),(1592,1825612478804273427332050008104978),(1593,9187527987483609186358),(1594,1085466478256726161),(1595,12765709907790410670106),(1596,569517707998579937309006938246),(1597,6604510890821396422682),(1598,206716776947813),(1599,5030488239637206808193806773780510),(1600,1121528813870317752),(1601,9187500967539139477657),(1602,6493974569610130817105),(1603,8929206035155875692742),(1604,8929264583050610270409),(1605,2535548816574497813508442351271970),(1606,1085494518957662409),(1607,132505110683753),(1608,134702188298408),(1609,100061665476640),(1610,6863008500583537827867),(1611,1040450275608436886),(1612,8966203116541158547657),(1613,132506990485703),(1614,132506990485680),(1615,16617053865335653605904364094353457158),(1616,7674750846159474008204),(1617,66196547657538609962229900),(1618,12987084340327048929353),(1619,1121529912375025817),(1620,1693419987324641335),(1621,8154420235271450837128),(1622,16711885015),(1623,13208332681419566997542),(1624,1121523865061171353),(1625,14942159960921925107718),(1626,940906974040069925068044091452),(1627,9150512902143969075257),(1628,8560329705974532849870),(1629,1080962878159519856),(1630,111829881506892948957519927),(1631,70728027219221609805037674),(1632,34714232180086052712446159812967899255549509206050),(1633,128657491050589),(1634,118761684885527),(1635,120960977158219),(1636,1085496168560664777),(1637,156546505898354161178027518096747805097990),(1638,262473513392650549699564290058),(1639,864776894657339423),(1640,1040450275608092807),(1641,576512435524599840),(1642,10551960980964509982742),(1643,86871083286607),(1644,8560329705972183711912),(1645,1080969473886650401),(1646,105563317084191),(1647,9187568552323835429075),(1648,86871619674145),(1649,981883686357368922),(1650,9187568552323835470040),(1651,14832836817),(1652,96718788498638895130804256),(1653,869295894763380881),(1654,981886981669904411),(1655,74962256293718162583183510),(1656,990912328638898323),(1657,8117553796212875042955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ba257cc459105d 0x16545b84ae9806a 0x24dc033881896e3 0x2e262f18bb69033) (w 0x254261dc1bd0bbd 0x94c2fc4cf58faa 0x301e0d98c0684a7 0x2072580c2df1601)) (q (w 0x14f466a481d8506 0x17ae34685ea99ab 0x32925cdc53b1735 0x15ac3f34ca58d2a) (w 0x10360da840c8fcf 0x17c2618c56d1861 0x151c5c945f18ada 0x14f629e8a188a8f))) (q (q (w 0x8fa1d2c1830749 0x6dc55341c38386 0x28663478ae2847f 0x26722bbc68f0aed) (w 0xca4327499d8a6e 0x2a9e34d8cc08c9f 0x3292571c6951735 0x150459d4b938a76)) (q (w 0xbe61fe82f89677 0x27425c6c6971719 0xa045e649d18d1a 0x14de29b8a189737) (w 0x102a2bbc1930aed 0x14ec1de440b8a82 0x12262a28488877b 0x21d229dc3b508e1)))) (q (q (q (w 0x1b3448b4541978a 0x9461288b508a8b 0x79a50cc38b0001 0x11245378cef0412) (w 0x2f1624b850e83cf 0x2022562c3671589 0x2d425e6c8eb00ce 0x33844344ca5837a)) (q (w 0x55403c4cc199ba 0x130431c415580fa 0x33de02a844a99df 0x270e44e891f1385) (w 0x33e60c6838d10f1 0x30b267dc469088d 0x14645f34c2d8346 0x2f9e28b851508ea))) (q (q (w 0x33f605481a30209 0x30a2667cccf10d1 0x68c0ae4c298456 0x64c0c6884299ff) (w 0x6344364ccf999e 0x63443a4d019202 0x6343924d039212 0x646594d05945e)) (q (w 0x147c1a94cb3838e 0x26ac3f18a0d06c2 0x28361ae86ae86a7 0x2b52683c38b1191) (w 0x2b5625283b50966 0x1d323a7c47d0e9d 0xc4c6344ad595aa 0x342655f844c98d3))))) (q (q (q (q (w 0x101a56bcad71201 0x111201cc5b70072 0x8d44d64445957e 0x26b6189871e8b6f) (w 0x172685c38f0001 0x28431d405d835e 0x11ac3dc4d0d813e 0x4d40988d049a1f)) (q (w 0x344e59a85309a23 0x3102665c4811995 0x12945904c4188d6 0x143a507c007141e) (w 0x4cc02b4a35946a 0xfe61fc83e080af 0x34565ad84210a1d 0x1e9600580990f49))) (q (q (w 0x169268bc38105b1 0x9c0f645a59602 0x163c2038a7d04ae 0x2caa013c5ab0c36) (w 0x178c4e141ed89b2 0x13662488b5a880f 0x3292391c0e10e45 0x17a4e1c1c10396)) (q (w 0x17e03b807d0496 0x32e2125cbe11305 0x1acc1ce4b018b52 0x2ade6098ab68d67) (w 0x255a609cabb119d 0x32964ba89391676 0x253a65ccb751675 0x9463f4cf599ea)))) (q (q (q (w 0x1a2c346897898ff 0x204603388109a33 0x21c443689d310ed 0x9409085009a37) (w 0x347e4418b4f1a3b 0x1542690c3610fa9 0x940be819f167a 0x348e0c6890a833f)) (q (w 0x2052692c18d1209 0x349e1b081990faa 0x21c2694c1991025 0x348c43b4d2b9a4a) (w 0x45c1b3866c9a5b 0xcf43ea466d804a 0xbf43f185cb1676 0x2fec4ef89ab0f52))) (q (q (w 0x34be01285e30d1a 0x33d6482836119e9 0x21e25a9c02516a5 0x2c0a5d2c951174a) (w 0x45c581c02518f6 0x300405e898e822f 0x19c405498f804a 0x946854c7b90d2)) (q (w 0x34c61da85309a17 0x344a699c6550f6d 0x31ec4804d358ac6 0x28660128a1898f7) (w 0x34de59e851916a5 0x22ca65cc1211971 0x48c2e38b930bce 0x2c0c68d87a71426)))))) (q (q (q (q (q (w 0x155c43e8bab13be 0x14c42538b3516da 0x103c439861f0a32 0x342c264802510ee) (w 0x342c69b8d01167a 0x12d4298412386c2 0x1a0c147863d0c72 0x288435b87e3068a)) (q (w 0x348c0908b3b0eee 0x34d2459cb3d0a32 0x34dc68088b30246 0x21a2091c3611a16) (w 0x242c6858d011972 0x48c0128b3d0a32 0x342c69b8d2b1a6e 0x22ce2b08d128247))) (q (q (w 0x32e629884b50fdd 0x48c4598d139a62 0x298421d85428247 0x348e5b685309a37) (w 0x9469bc3810001 0x48c6858d169a73 0x1c04d8c788247 0x2dd65ba8ca498f3)) (q (w 0x255c5d58d1b19a5 0xc8a652c02510fe 0x63465243238b6a 0x24e428c8b3d1226) (w 0x32960918d0b10fe 0x94026851916e9 0x2dd663c8774809b 0x34c402688b31971)))) (q (q (q (w 0x255c685887f0242 0x348c69a404d8246 0x1c645ba86728247 0x14c425a84c10c72) (w 0x329402681231166 0x32d2026c3371a62 0x242a091c90106c2 0x29845818b3b06c2)) (q (w 0x34ba38cc0251756 0x24344858b3b881e 0x215c59d885496eb 0x2c0c38c8ac898f3) (w 0x334c6938d288e33 0x945d58a51101e 0x11d46368cda9593 0x45a4e9c9d30bc6))) (q (q (w 0x2cec5d2411786ce 0xc340ec82ea86cf 0x25bc4e987d09607 0x945d58a510d0a) (w 0x65c4fb883893a7 0x6744e985e306a6 0x29445ba83610d0a 0x21da1a9c0251756)) (q (w 0x31e4564835306ce 0x2984528812316ea 0x2eac08b81110242 0x9402685190e32) (w 0x200a08bcd131166 0x1a4448641238136 0x45e02681170d1a 0xd4e33785810c69))))) (q (q (q (q (w 0x45a1b3cb0510f1 0xe3c69541179a72 0x1fb4509800110c2 0x24ac28c88b319ea) (w 0x9408b804d12a2 0x45e69c8d311972 0x940c68a230a85 0xe8c18488e48c6b)) (q (w 0x1e241338731071a 0x6740cf88411036 0x18d443f817d0336 0x24e422c8975081e) (w 0x315a0cdc9570d36 0x36c420419f804a 0x1df4430819702f6 0x28b4095819b033e))) (q (q (w 0x18d443f872319a2 0x22cc22c8975081e 0x255c49c85190a66 0x45c4bd89130d36) (w 0x4444fb419b809a 0x5f40cb85011082 0x14645d58cd314c2 0x2e7c43f419f804a)) (q (w 0x1fbc22c8475033e 0x24e44ab85191a62 0x45c4bd89130d36 0x34dc012819b009a) (w 0x12ec298404d804a 0x15fa026c04d022f 0x11644a8419b85c2 0x61c43c419f9256)))) (q (q (q (w 0x14ce1e989ec8a63 0x17ca31ac0251355 0x35408345f384f6 0x116443c469b8152) (w 0xc44353471990da 0x1fb64f1890c8e47 0x23ba197c025065d 0x12d46774803870e)) (q (w 0x26ae0128cd29167 0x219a4e9c7d111f9 0x239c4e9818d071e 0x1344018387009a) (w 0x9469b80250002 0xf740f485908003 0x12d425d87ee809b 0x278e0128b8c9007))) (q (q (w 0x21924f6c18d10f9 0x9407849f7831a 0xe8c57b82ea81e3 0xbda511c7310e22) (w 0x940b942f7804a 0x133601284cc82e7 0x153a2a9c0250aa5 0x94281454f804a)) (q (w 0x140601285008a07 0x154227fc02509fd 0x942a64551804a 0x134601284d08a9b) (w 0x133a269c02509a5 0x9428244cf804a 0x27ce01289f28a0b 0x2d7a50fc025143d))))))) (q (q (q (q (q (q (w 0x944d74ac9804a 0x2bde0128b78935f 0x2f22582c025174d 0x944d84b5f804a) (w 0x28ce0128a329363 0x2dba4efc02513bd 0x945dd4b6f804a 0x7e601281f896eb)) (q (w 0x1bb236dc0250db5 0x9450d46ed804a 0x279e01289e69437 0x26da010c0250041) (w 0x945b449b7804a 0x42e012810a96d3 0xe6221cc0250871 0x940714399804a))) (q (q (w 0x231601288c481c7 0x2eda0bfc02502fd 0x945da4b79804a 0x2e7e0128bfe971b) (w 0x2fea5d2c02517b9 0x946284ba7804a 0x274601289d09757 0x15da5dac025185d)) (q (w 0x942154577804a 0x1e1601287848857 0x292a366c0250d99 0x943b34a4b804a) (w 0x39e01280e68ecf 0x2e225dbc0251869 0x9453b4b89804a 0x271601289c494ef)))) (q (q (q (w 0x15125d6c0251759 0x940b64545804a 0x1b8e01286e282db 0x291a5b8c02516e1) (w 0x945d44a47804a 0x960128be69753 0x21925ddc76b09a1 0x19b22d2c0bf0b4a)) (q (w 0x298428045238a46 0xdfc135466d8daa 0x159c2b98a6e9793 0x2f761eb841b195a) (w 0x2f725f3c25b1511 0x1640af4bdd883a 0x2ffe662850497f7 0x243a617c2d70669))) (q (q (w 0x10d43044c358702 0x11743be87b50aa2 0x19cc2d98bec98a3 0xe141134bed8cee) (w 0x1542113c67305fe 0x28da17fc4530a3a 0x28da62bc4a9011a 0x2df2257c4af0106)) (q (w 0xc8452b4a378932 0x2d9a0f1c1e30b5a 0x2cba126c355049a 0x20c0b943218bea) (w 0x1df2041c0b901e6 0x231a05cc54d0c6a 0x295e0c6887b071e 0x231a05cc6950171))))) (q (q (q (q (w 0x339c0874c35986a 0x295c61a4c6d82be 0x41c673807e94af 0x3296038816698f3) (w 0x18d439887e3154d 0x2a9e34883610d12 0x57a65aca5111a9 0x2d22668c0590256)) (q (w 0x3c25a4c3fd07ee 0x11f42824cd388fa 0x2d3e5a7850499df 0x2f4267ac2711511) (w 0x23da689c3330656 0x120c33b4d178532 0x346e12b8a888907 0x233a609c8451825))) (q (q (w 0x1ac2054d239432 0x34a614c82ec9a4f 0x34be3db82a50cdd 0x2fd224fcb55093d) (w 0x16cc30d4b558b52 0x43401586369a63 0xd45058215021e 0x16d419182850666)) (q (w 0xc8e31a8c24842b 0x28ca280c47d0a01 0x263a31bc62b0f86 0xfd42c4498f830a) (w 0x2a0c5b74bf597ea 0xefe1df8578984b 0x87a65bccb71201 0x124216841705de)))) (q (q (q (w 0xd1468e8505046e 0x1f1435b82fd0692 0x126090862f0f8e 0x2352177c76b09a5) (w 0x10fc269417782ee 0x11ac30c442d8a0a 0x34d6019807c887f 0x63420c838910dd)) (q (w 0x240c1be8bc890df 0x2c8c5b7486f90de 0x2f2628f854e9647 0x19ba69bcb3d13bd) (w 0x30bc33b4d3b8b02 0x1ea45b74c2f8cde 0x1a3431a8bc29a7b 0x276439a4bc38bc6))) (q (q (w 0x34fe15f86a88e6b 0x14126a0c4590aa5 0x80461946278c4e 0x350e17085a69867) (w 0x2c8a6a2c75513bd 0xd442894b23881e 0x28425043518c66 0x22ea050c4b50a12)) (q (w 0x1412135c26b070e 0x237423e84a1881e 0x1a12284c8d711a6 0x8645544633996a) (w 0x1b6c1a380430032 0x1aaa45dc8d50e36 0x32d64c38041003a 0x26aa3ddcd450f75)))))) (q (q (q (q (q (w 0x277a6a2c68f0a56 0x351e1e18bbb9776 0x5411d82c71551 0xe8c04180f303fe) (w 0xd8431941ff81ea 0x18ce31f8b78858f 0xe7c12f82630e45 0x2ccc28947238742)) (q (w 0x60444d4aa98a1e 0x7fe0ff839e9137 0x1732599cb3d11a9 0x24ec4384b799a7a) (w 0x239a69ec0ab09a2 0x23da6a4c8fb0616 0x17c26a5c9510242 0x18fc3154435886a))) (q (q (w 0x353e1b08bc29a9b 0x2b126a8c29916e9 0x1a344ef4ac5944e 0x2f1c51f8ce89aa7) (w 0xebc2e3891e947f 0x295c3714d558756 0xe2c470897d0616 0x355e1c0890f167a)) (q (w 0x1c7453084750a09 0x220c0908cad0daa 0x10245ee80b712a6 0x23e452b8b0f0062) (w 0x1b561c7887b070e 0x12dc3cb8a3512a5 0x32b4595897f03da 0x295c228846913b2)))) (q (q (q (w 0x220c0908bfe88d3 0x25c46a7897e8f2f 0x18f43cb89530652 0x10242fd8a571656) (w 0x32b422683cb0896 0x23543448a6113b6 0x17ec6ab86d508d2 0x23e41c0890f167a)) (q (w 0x11a61c7887b070e 0x33dc12385d30461 0xf5c548823184b6 0x112c226861b0c32) (w 0x25dc235827b1526 0x91e1c5838708d2 0x144c4bf85191a41 0x134c194847512e2))) (q (q (w 0x18c4066811112a6 0xe3c470887b0f16 0x11341dc8a570716 0x20f4184899088d3) (w 0x2384685887b09de 0xe0448783610716 0x2d9c4bb44d3918e 0x9742a9845108b2)) (q (w 0x18d4393877d0bda 0x25140668d4712d2 0xe2c48788e109a6 0x342c43d88c70702) (w 0x12b432644d394ae 0x1f8c1b082c70d02 0x11044bf45d38c6a 0x11a236ac8f914ae))))) (q (q (q (q (w 0x21ec12389451252 0xc0c52742479a16 0x1ac49f823f0d4e 0x257c491878b00d2) (w 0x342c43d8a57114a 0x32d40e3446991c2 0x22944af89230606 0x1a9c4a08b049253)) (q (w 0x24a41cf835b0676 0x47408c85150812 0x22944af89230222 0x1c9c685887b14ae) (w 0x2cf44ef87550c6a 0xd6c0e349298726 0x8fc355834512d3 0x1b6c06180c900d2))) (q (q (w 0xe4c59e86890d6e 0x24a428c8860946b 0x24d451a812112a6 0x1f8c4ed876b048e) (w 0x18d434489df0efa 0x295c452895f1246 0xe4c59e8d0b10f6 0x231c40b838b11c2)) (q (w 0x1b54132826704c2 0x2b04118424791f2 0x2f6c21f844b089a 0x8c6235838b04f6) (w 0x10fe12389771512 0x25041a2835b0d4d 0x24fc63746d582e2 0x8fc36a86db160a)))) (q (q (q (w 0xe4c59e86890d6e 0x97c1ae8c1a8dab 0x18d43938c6b0daa 0x1840318393167a) (w 0x295c452895f1246 0xe2c4708d0b10f6 0x10fc40b88f91512 0x107c11585de887f)) (q (w 0x18c43cb89448457 0x1a0c11e84348f2f 0x134c339863d0d02 0x7f4181830b12fa) (w 0x1f8c2f68ce90602 0x2cf452b88a50e4e 0x25fc31a83610726 0xe4c59e838b11c2))) (q (q (w 0x10d654485c1126a 0x4844a9848b16b5 0x248c2348a35128a 0x21ec52b88a512be) (w 0x1c444ed89351a16 0x23841c98b3d0d12 0x444663895288d3 0x8f41a38b230b96)) (q (w 0x1a2435b823b046a 0x25fa269c8d50f4e 0x11a40fe85cb99d2 0x25c449a8a5709a6) (w 0xe4c59e86350e4e 0x1a403586d4902f 0xe841d1835d060e 0xe4c59e86350e4e)))))))) (q (q (q (q (q (q (q (w 0x254c29788589253 0x251242cc1210226 0x5cc3c580b709be 0x276c40b84b510b2) (w 0x24a41c98b3d0d12 0x342c43d893511c2 0x248c4af88a514ae 0x25f4277883c902f)) (q (w 0x18c433480bd128a 0x254c10081fd1106 0x12cc2698b5b08d2 0x1f4c4b888170976) (w 0x2cf434489db0c6a 0x24d447089290726 0x229452b8d0b10f6 0x1e5a234c92312be))) (q (q (w 0x342c43d8a57081e 0xb9c19c839e89a7 0xe4c59e81f503fa 0xc2c5f6897c8f2f) (w 0x1c9c5ad85cb0602 0x2a0426989530c6a 0x9744bb8469076e 0x231c1c588e11252)) (q (w 0x229452b8d0b10f6 0x277c17e892312be 0xe4c59e868913b6 0x24d4123843512e2) (w 0x25fa269c8f9087e 0x17842698519058e 0x97423483b7193a 0x231c1c588e11252)))) (q (q (q (w 0x25dc21f8935086a 0x248c1c98b3d048e 0x21ec52b88a512be 0x91e61a88f91a16) (w 0x5ca21ac41b1455 0x1b9a21fc9db016e 0x2f45d444698132 0x172e0d18b2c89a7)) (q (w 0x4140848403162d 0x205e097815c8dcf 0x18da039c0731949 0x11644e846378ab2) (w 0x2d4c54a84ce907b 0x253a42cca331486 0x12dc25248a5917e 0x9fe13f8673096f))) (q (q (w 0x333c17d813317f5 0xffc23748bf82fa 0x5f403a82fa91c3 0x29d45e08b3291f3) (w 0xcd243dc87b10ea 0x194c5b68c4509e2 0x73e0e781d31736 0x181219ac38b11c5)) (q (w 0x2bda491c3e907d6 0x11d42664935958a 0x243c3a78904928b 0x240e48589091206) (w 0x242c4848637121d 0x27642264637967a 0x254e13d861a921f 0x2a224a2c3c31289))))) (q (q (q (q (w 0xcb41d3497184f6 0x3bc66e49778506 0x6a60d4897692fb 0x33a24bbc68f14ed) (w 0xa140f14a2b8d22 0x6760ce8cd083c7 0x3502142c68f1791 0x28745ad4a358d32)) (q (w 0x287650e8d1494af 0x31a253ac69918a1 0x2743d246978d2e 0xbde34a82f68f4b) (w 0x3332401c3b51005 0x15ac6194a77836a 0x28fe3488a3e9503 0x2eb2346c68d1711))) (q (q (w 0x1a4c5b8468f8d1e 0xe61da80389523 0x315a10ac1a30429 0x132469e4a95875a) (w 0x2c8e1d68cca958b 0x2d4a371c69d0dc5 0x2cf41d0469d8d3a 0x1a4c5db4b2d8726)) (q (w 0x18ce34586328d27 0x5b2163c691058d 0x11b401c416d8d32 0x11b62778bb08073) (w 0x2619683270011 0x17da093c041024d 0x21920e7cb2f039e 0x28542a7468b95b6)))) (q (q (q (w 0x1cb234cc869073e 0x178c4f3472d86ca 0x1454514884a93cf 0x145627d85190a56) (w 0x18e2514cb831355 0x194c1a941238246 0x20cc05e88d686a7 0x514025816695b7)) (q (w 0x93c0b0404b8292 0x24ac09088ea828b 0x484250424f90da 0x8be605822e8943) (w 0x2db60be8163199d 0x21f24f6c9ed1221 0x35244664b718d16 0x243418589789713))) (q (q (w 0x12f432e4bad91be 0x2f061858a2a976f 0x99c4004bc992aa 0x33f2400c86910f2) (w 0x266c34d4bdd81aa 0x2fb61338c1a8d37 0x2925ffc51f1271 0xdb447e4c0b81aa)) (q (w 0x5821b6ca671096 0x2ffc495404b8096 0x2ffe1e184cc94cf 0xd241b0829912fd) (w 0x29a46584349868e 0x236c060883692ff 0x2402619cbff099e 0x27ea61ac90d08b2)))))) (q (q (q (q (q (w 0x13bc26f49fb8842 0x315e22c88f698a3 0x51a634c38105f5 0x70431d41478caa) (w 0x137c28984d50132 0x2f1424b8bd70842 0x154c22b8c228cab 0x8f43534c6f8a9e)) (q (w 0xe7c0fe86851196 0x8d453b43a18742 0xd141a18047193b 0x32c61dc84cc994b) (w 0x2ca40bc0a9102d 0x2c5c6724cb58066 0x137c2c28226998f 0x89e06f832509c6))) (q (q (w 0x41a192c38b11bd 0x212a16ac10d05aa 0x214c477811517be 0x16163368172822b) (w 0x2cf44888c01107d 0x20cc18489048cdb 0x2f7e64a88d690a7 0x60643c818110ad)) (q (w 0x2304c6b30c11 0x1c57546b39612 0x1ebe30f87ae95d7 0x15ee10181f70af5) (w 0x32561db8abf1a61 0x137a665c5611a19 0x218a666c48d09d2 0x218e41f89111576)))) (q (q (q (w 0x2aee47a855911e5 0xeda579caf311b9 0x239a5a4c36f1692 0x276c4418cd1870e) (w 0x2f44be8b3d0d12 0x49a674c82b119e 0x20c1758bc70036 0x276c365871102e6)) (q (w 0x18fc4bb86670fba 0x223447f8b3d1226 0x3342041c0bd12fa 0x1f7605e8711178e) (w 0x33a43ee87890105 0x20ac60988cf1222 0x1f761f784ae8107 0x28ba041c0831511))) (q (q (w 0x2f624bbc0d501ba 0x81605a8b2f040a 0xeda3afc63f0ebd 0x2e24bec9e51722) (w 0x35c0bd49e58a3e 0x29e45e989ca81af 0x29e61da8ab10922 0x182a5c8c1210a09)) (q (w 0x12cc083460b984a 0x257c314893c97b3 0x18a62b785691296 0x21e249eca911a05) (w 0x13141db495f831a 0x2f62262cbbf0ce6 0x3a45904a918972 0x27404c8afa81d3))))) (q (q (q (q (w 0x26ac30082c6977f 0x84c2df4bd98882 0x1cc46304213880a 0x175a202c76d1492) (w 0x234445d425184a2 0x6d404382e311b2 0x23b436d8263057a 0xd84220832f0f0a)) (q (w 0x1f5c31c42638d22 0x2e1c05a469183ca 0xac46047d79462 0x19ca5c3ca6f0a1a) (w 0x123432984df0246 0x120a630c3b7184b 0x12343f744838b6a 0x2612668c3b509ce))) (q (q (w 0x137252ec77d14ba 0x48c33a4ce99a76 0x323e2288c8e8247 0x6d40dc8b571139) (w 0x174e3e785d299fb 0x172462a899f0c46 0x2e9c3d485e306c6 0xd845e186890d6e)) (q (w 0x174e4cf85d29a2b 0x28ac476816b05d1 0x1c4439883030522 0x1cfa0b5c3610d12) (w 0xb1c218899f08be 0x1ae43034d2182d6 0x172462a8d150c46 0x2e9c3d48a8306c6)))) (q (q (q (w 0x2f0c25686890d6e 0x178c163843106c2 0xd8c1f68bca86c7 0x274430383070862) (w 0x1cc45d38a830abe 0xd845e184ad0d12 0x10621b1c5e3058e 0x2614266893703ce)) (q (w 0x1dac3aa85c50c42 0x6426845c58c3e 0x13f404684850d56 0x25ac2e2862f16ca) (w 0x22a439f83eb0b2e 0x277c3b58961124a 0x23543e08ba70f52 0x2f0c25685fb1a32))) (q (q (w 0x86c2f182c706c2 0x1f9a1f5c76111f6 0xfac1d883f30ab2 0xb1c5d387a90c06) (w 0x34642f185d3133e 0x9840e388fb0bf6 0xec64b082651152 0x34841f5c38f10f9)) (q (w 0x2b942b383b116d2 0x174c544861f0532 0x249445483631a2a 0x346434486b712c2) (w 0xd845e184ad0bf6 0x23ec4b985e3058e 0x5ac1f588c88763 0x23ec2fd8d190762))))))) (q (q (q (q (q (q (w 0x5cc031893e82d7 0x17fc30083988763 0x91e1c382468733 0x46c36d80890a09) (w 0x264a1f5c9df05fa 0xcec17443f38812 0x1a2438880bd0db6 0x91e12388c689fb)) (q (w 0x10b623f80c50859 0x141612685a917e9 0x15622780551101 0x2dac5e182c5065d) (w 0xc2c1974597933e 0xfb454045c596d6 0x71c6088b528c43 0x1ff434b825f08c2))) (q (q (w 0x16f2311c6350e4e 0xcec58245bd879a 0xe4c59e86db065e 0x2cf4330832e8d73) (w 0xe2c45a432f8726 0x49c0b947e786fe 0x22d631f8bc2824f 0x1102463c37d1825)) (q (w 0x2f6a464c2670312 0x2b341234bcb84f6 0x146c28e8a54959b 0x20964128ce097b7) (w 0x338628e84530a99 0x1ac2630ccad18c1 0x178416346b193b2 0x1e463c882469a2b)))) (q (q (q (w 0x237a68cc97d0ca9 0x154a690c83b0182 0xe0c43b46958d2a 0x34ee3ce85a69a63) (w 0xd0a31dc63b048d 0x16bc610423f847e 0x2cf669c8b3c8b5f 0x306a575caeb048d)) (q (w 0x23dc48687ed0302 0x1f8c60f4c1b967a 0x2cf431a88ed01e2 0x93469987d6983f) (w 0x16fc108810e9843 0x209441542118426 0x21fc2af88668427 0x2cf430545bf90d2))) (q (q (w 0x209611e85f08c17 0x1042216c11b0859 0x329232bc4870cae 0x34f60fe82990606) (w 0x33ca4f3c18313cd 0x91a679c41d17a6 0x15840a34a5994b2 0x125e24b82469a83)) (q (w 0x91a31cc639048d 0x187c32d45618ac2 0x27d64fa82468cb7 0xe8a2b3c61f0acd) (w 0x2cf41ce43a3967a 0xade30f82b6873b 0x154a252c61f0949 0x2cf42a74553967a))))) (q (q (q (q (w 0x199e59e86668a9f 0x198a334cb3d0cd1 0x2cf43324663967a 0x123624682468ccb) (w 0x91a248c491048d 0x187c2514495892a 0x127624e82468947 0x181224dc49b048d)) (q (w 0x2cf433f4605967a 0x1a1659e86848cff 0x1a02303cb3d0c0d 0x2cf42a84681967a) (w 0x153659e854c8aa3 0xad2341cb3d0d05 0x194c12342b58c3e 0xac615882468ca7))) (q (q (w 0x91a1cfcb3d073d 0x187c5734b099612 0x159630f856495cf 0x26e2555cb3d1555) (w 0x187c58e49b9967a 0x2b2659e8ac8963b 0x91a5a9cb3d16a5 0x300c1234b47968e)) (q (w 0x26f659e89bc9807 0x2d7a582cb3d1609 0x2cf44d44b5f967a 0x284659e8a109353) (w 0x91a3eccb3d0fb1 0x187c6434487890e 0x326664c8246990f 0x18d24ccc999048d)))) (q (q (q (w 0x2cf44d84635967a 0x319659e8c649363 0x28ca344cb3d0d11 0x2cf446a4a33967a) (w 0x277e59e89de91ab 0x2dd25b7cb3d16dd 0x2cd41234b75967a 0x2cde59b8246966b)) (q (w 0x339236dcb3d0db5 0x168c1234ce58c3e 0x322630f8c888b47 0x91a4c1c983048d) (w 0x187c6334a419482 0xbe630f82f898cf 0x91a52fc61f14bd 0x187c29f46f38de6))) (q (q (w 0x115622a82468a7f 0x91a3cdc79b048d 0x1bfc12347998f32 0x26de59e89b68dff) (w 0x1e4a5a6cb4d048d 0x187c37c47938c3e 0x2a8e55182468df3 0x10e2085cb3d0215)) (q (w 0x29b41234439967a 0x2a86550824694db 0x91a5d8cbb1048d 0x2cf44d54baf975e) (w 0x14f659e853c9357 0x91a154c2a9048d 0x2cf447646878d0e 0x300659e8c0091db)))))) (q (q (q (q (q (w 0x91a5f9cbf3048d 0x2fc41234bf797ee 0x1f3630f87cc97e3 0x91a0e1cb3d0385) (w 0x2cf45da4847908e 0x31fe59e8c7e976b 0x10aa63ecb3d18f9 0x2cf43c2442b967a)) (q (w 0x31ae59e8c6a8f0b 0x1d9a4cecb3d1339 0x2cf40734767967a 0x79e30f81e681cf) (w 0x2712208c411048d 0x2cf445549c5967a 0xabe15782469157 0x925d4cb3d1751))) (q (q (w 0x187c5074025967a 0x2b5630f8ad4941f 0x263a686cd0d048d 0x4123498f967a) (w 0x136626c82468003 0x288a5e2cbc5048d 0x34cc1234a23967a 0x92e12582469a67)) (q (w 0x7b2078cb3d01e1 0x187c66f41ed8c3e 0xbfe59e82fe99bf 0x91a669cb3d19a5) (w 0x2cf4191475d8eba 0x127e30f849e8647 0x226a5d0c61f1741 0x2cf46a8489b967a)))) (q (q (q (w 0x22ee59e88ba9a93 0x7fa269cb3d09a5 0x2b6412341ff967a 0x1c8e59e872295b3) (w 0x28f26a3cb3d1a8d 0x2cf45bc4a3d967a 0xd461a8824696f3 0x21623ddcb3d0f75)) (q (w 0x2cf45dd4859967a 0x73e0e782469777 0x1a62481c61f1205 0x187c13f4699967a) (w 0x18de30f863684ff 0x91a491cb3d1245 0x187c43d446d88da 0x5de59e817690f7))) (q (q (w 0x1cb225bc61f096d 0xd4c123472d967a 0x11de23b824686a7 0x91a32ac655048d) (w 0x51c12346b38d66 0x2fb659e8bec828f 0x31ba1a4c61f0691 0x2cf45144c6f967a)) (q (w 0x27ee4fd82469453 0xe82304cb3d0c11 0x187c66343a1967a 0x332e6658246998f) (w 0x91a4bec97d048d 0x2cf45ec46918d22 0xd8e59e836297b3 0x91a30fc61f0c51))))) (q (q (q (q (w 0x309412341238246 0x2d0e5a182468c53 0x174a612cccd048d 0x334412345d3967a) (w 0x101659e8404999b 0x13f253cca79048d 0x2cf41f544fd967a 0x165e59e859687d7)) (q (w 0x188a2e2cb3d0b89 0x22cc1234623967a 0x2cf659e8ce09167 0x91a630cc61048d) (w 0x30841234cd19a32 0x329e65382469843 0x91a32bc657048d 0x8d459642479a82))) (q (q (w 0xb8c353835d0682 0x1adc39883070606 0x1fb63f688f68683 0x1bf2578c49715e1) (w 0x9bc0064ce18612 0x156461b427384e6 0xd843404c3796de 0x128623a84a09a33)) (q (w 0x350647a810b11e5 0x2d4a36fc45f0dbd 0xa6431b4d4f8a32 0x5b44754d51919e) (w 0xa645824d5791ee 0x20ec46f83091ab3 0x60c43b4d5b921a 0x2e4c205485590aa)))) (q (q (q (w 0x102e4ef82fd1426 0x2e4e0c181931409 0x237a6aec37d119d 0x319a6afc8d302da) (w 0x2e4c3474b319662 0x2c8a6b0c8e51092 0x290c5194b2380d2 0x23926b2c0651ac7)) (q (w 0x238c1be8c13135e 0x58404b84a3195a 0x25e2598d61026e 0x359e4718c13135d) (w 0x2fe13580bf10b1 0xdc44728cad1acd 0x353c6b08b45012e 0x4dc4138187017e))) (q (q (w 0x2fe4cd80979ac2 0x4144728301135d 0x128c27a80a90806 0x146405b8b450966) (w 0x358409b8b5310b2 0x3572201c8e304d6 0x25c20184a3831a 0x25e04b8a69017e)) (q (w 0x1a7c08f804519dd 0x2e945a983e917b6 0xbf46b280c50196 0x29a447184a313be) (w 0x9ac4ef876b158a 0x2194468888511b2 0x324a05fc99b11ae 0x235c05f8827030e))))))))) (q (q (q (q (q (q (q (q (w 0x233a04bc865012e 0x79c20c40bf869a 0x12a421c80210aae 0x1b7435787430e7e) (w 0x236c4698b2d06ba 0x237c4628a350c06 0x2334468888511b2 0x1dac31a877d0e4e)) (q (w 0xfb45a9843113be 0x238c33083130622 0x198c31f88e4869b 0x100e31a87d311c6) (w 0x1cfc1ae8b8f0645 0x1904321832f0cc2 0x1abc61188e4865f 0x128e468888511b2))) (q (q (w 0x128c1ae8af51659 0x26c41888313069a 0x100c2c983ed065e 0x1fcc5a984510862) (w 0x1c9c3be80bf031a 0x221446c88e30c6a 0x25c466886511a2 0x61c0cb8a04812f)) (q (w 0x16406c432f904e 0x2fa1a6c17b00ee 0x40405940bf93ee 0x100e5c988488203) (w 0xe761ce86350e4d 0x5f408280d9017d 0xd344fb88ce8947 0x128c057815107aa)))) (q (q (q (w 0x5f403b807d00b2 0x35c4fb434d8806 0x2a41d38887119e 0x1640be815702a2) (w 0x54c5c044a38806 0x12cc46788d7074e 0x238c1db89f713ca 0x41453483fd01b2)) (q (w 0x23940be84a3021e 0x1c4201805908a2 0x128e1bb83d480e3 0x233c4fb819d01b1) (w 0x41467380730946 0x1ce201817d021e 0x128e124838906f5 0x339c26280b911c5))) (q (q (w 0x100c0be81630a32 0x262408644f588a2 0x128c27a812b01b2 0x2bc1ea88cf13ee) (w 0x1c403a80730162 0x1c6201817d069a 0xf545428c7902cd 0x100c0be8327065a)) (q (w 0xa2a039c10301fe 0x40e03a8077167e 0x22c2145c09f0c71 0xd3646789f7071e) (w 0xd3418e805b00e5 0x221a039c0710806 0x41c054815101ae 0x164039817d01b2))))) (q (q (q (q (w 0xc7446789f70806 0x35e038840300b6 0x33fc0a8c24906f5 0x4ac03a838902f2) (w 0x5f41c989f701b2 0x3e406b80730806 0xf5403a40f980e2 0xc760be832702f3)) (q (w 0x1c418e80f9119d 0x90440240f981ae 0x4b41b084250c12 0xe244f8817b119a) (w 0x2cfc4d288df13ee 0x974105845113b2 0xc04472807500ee 0x2c416a80d700e2))) (q (q (w 0x1cc0be80f9020e 0x5e446740718806 0x35c07c82d500e2 0xeda038c17d00e6) (w 0x18e434880738ca6 0x2d0403240d783ca 0x1be433988e30ee6 0x2f4c46b8ae101ae)) (q (w 0x34c135819d0a32 0x3ec07b80db01b2 0x1fd40bd80b701fa 0x2a1463188cf13ee) (w 0x100c472817d06b2 0x1c401a8033006e 0x3dc61680d880cb 0x100c0be87f502f6)))) (q (q (q (w 0x2fc03280710066 0x19452d880680cb 0x1c6147863880cb 0x1bf2032c065065d) (w 0x233403288e506c2 0x35e4ee88b0817f 0x1a0206cc9db0d11 0x30ba06dc72914a2)) (q (w 0x26aa07cc4830b66 0x19ec4d541798a3e 0xb560888766833b 0xbea18ec451136d) (w 0x326c3d6432f9a16 0xdee4e08b6e869b 0x2144475835f0df9 0x350c32843939202))) (q (q (w 0x1b8435787cb0f46 0x15421eac303060e 0x32aa201c72f1426 0x109626181090076) (w 0xb9a251c5ef0d09 0x43a261c2e91856 0xeda004c0090066 0x62c00844f58dea)) (q (w 0x17be69c8cc08023 0x2fc2301c7110d11 0x1e6c3c88d0d0136 0x238c46382f68c13) (w 0x18f4032899b195a 0x14642b18609175e 0x1e2320c4970a26 0x116c46f880718ea)))))) (q (q (q (q (q (w 0x29742a8407988b2 0x234c027806500f2 0x1bcc44383b907f6 0x2fdc3208bb11306) (w 0x2c241db85190812 0x1e6424b8b470a26 0x158c30487910562 0x1e441a88bae80f3)) (q (w 0x1e5403c43518c12 0x32b45d8824b110e 0x18243c882b1092e 0x1e2421f8bbc80f3) (w 0x19409e88650a9e 0x4f628c8609092e 0x125c59a80791805 0x1e4088813c80f3))) (q (q (w 0x83446f407986a2 0x32b44de845108b2 0xf7446985630b9e 0x139459083b907a6) (w 0x102403c849700ca 0x219203ccbb1178a 0x2dc03280e50db6 0x125c289811100f2)) (q (w 0x18e41fb8b1080f3 0x26404f84e51686 0x144c0298079110e 0x1c203cc497178a) (w 0x1945a940718c7a 0x153a03cc0790a32 0x26da072c6d30efa 0x269209ec45900ca)))) (q (q (q (w 0x2d42828c81040e 0x32c64f42079a66 0x1494472420d818a 0x2b8c2a98431041a) (w 0x234444288d90a9e 0xac603c826b00ca 0x300c2c983b51541 0x11d4208863d0cc6)) (q (w 0x1e045248995099a 0x81c47182b10efa 0x1e413585611546 0x114c1064207886e) (w 0x236447189b715c6 0x9ac03288d1110a 0x8364ef8a1300f2 0x11dc3298557041d))) (q (q (w 0x129c248820d09e2 0x2c3403c81690b4a 0x12a45ff42b19466 0x9ac032820d0a9e) (w 0x277c509876b00f2 0x233c1808a2a841b 0x29a4032897f0cee 0xac41db820d0b66)) (q (w 0x169447286890e62 0x237c10388db02d2 0x81e4668079027a 0x26ca09ec13d11bd) (w 0x1a1c6488007162a 0xedc2488b370822 0x2664104813d0b56 0xf0c46d8561159a))))) (q (q (q (q (w 0x1e413582070772 0x2e8c2798662827b 0x28cc4ca8cad11c6 0x8263d08c64840f) (w 0x221a106c0650639 0x33cc1068a8b19e2 0x14646b083b70966 0x1052158c06516a6)) (q (w 0x2bcc61b85c70436 0x2d1446682b111b6 0x13ec6b083b70966 0x14645a488dd0bc6) (w 0x29543a488d50f4e 0x2d4c218852508be 0x236421b8065136e 0x2fa42e342b191a2))) (q (q (w 0x237446d8af3186e 0x295446f87490bc6 0xed41f385bb1596 0x237446988d111b2) (w 0x2bcc32743518ace 0x237c5b985a918e6 0x234c5a483510562 0x2c344db8431041a)) (q (w 0x149446a87a71466 0x1943e888d716a6 0x16940968b248563 0x9ac6b088db1a8e) (w 0xc0419188ce86a3 0x2d9c622825d050e 0xedc25e84b306a2 0x235c5348cad041a)))) (q (q (q (w 0x201c22c88df0fa2 0x1944db82b108b6 0xf4e2f988b086a3 0x351c23a8b630b49) (w 0xd441e988db1866 0x116422d88df100e 0x35843e888d70562 0x1944db8b530a32)) (q (w 0x32b41358a331486 0x12b421c42b194d2 0xfb41df435188f2 0xac615888e4877f) (w 0x1204453872d053d 0x10e43158663057a 0x1cf45d189af0e0a 0x2bcc1a883bf0a5a))) (q (q (w 0x234444288d911b6 0x2d4c2188d610296 0x2c344ca8065136e 0x23545288a330f86) (w 0xc5a15ec8dd11c6 0x319445a8c8b0586 0x80c39e87170f42 0x2e8c4d7866307da)) (q (w 0x234444288d90a4a 0x82101c8e30862 0x2e8c104431788fa 0x238c46888d91822) (w 0x80c07784f68413 0x164c46e85670892 0x2e8c46b86631692 0x2d4c46985710fa2))))))) (q (q (q (q (q (q (w 0x28cc4ca8065136e 0x80e47282b111c6 0x265422b820911c9 0x2d4c51989b70562) (w 0x17ec10180650ae2 0x235c0328c9286a3 0x27141f6852c877f 0x23646b38c131556)) (q (w 0x26546b0814b11a2 0x2d4c4db84311466 0x10e21e9c8e300ca 0x81c29684ad0952) (w 0x234c1018b4915e6 0x118c22d846111be 0x25c1e981a7100e 0x52c46888d91336))) (q (q (w 0x8341df84fb1ac2 0x2d4c4db84310562 0xac404b420780ca 0x80c5a482bc812f) (w 0x201c22d88d30407 0x9ac27b80970346 0xefc27d8d61040e 0x25e1588065136e)) (q (w 0xefc27d84370405 0x251428942038562 0x5b446f835111b6 0x266c135820311a6) (w 0x290c0328b530a32 0x25c6b0812d1466 0xe0c1e9412d877e 0x13ec1588097025a)))) (q (q (q (w 0x4d44434097877e 0xb3415a412d8262 0x81e0328d5e8407 0x32f2106c32b155d) (w 0x28ca158c62d153e 0x1efc3af42bd8f86 0xefe53088d486a3 0x32043db82d70fad)) (q (w 0x26da1e9c27504e2 0xc2c1cf43f7887a 0xbbe17789de887f 0x116e5aa8b010f5d) (w 0x11861b68b131225 0x1d9c669867d02ed 0x2352254c29908fa 0x13de3ea84f394a2))) (q (q (w 0x141621f8a150a9d 0x1992320c5e3186d 0xc2c371459d8b3a 0x19966b184ce8c9f) (w 0x19f64418121169d 0x1a46027805302bd 0x9aa36ec1a317f5 0x286423a80b70cca)) (q (w 0x11841b688e68ccb 0x123426d890e86db 0x2a5c44544618cca 0x1c9444b80111752) (w 0x4606e844f083e 0x199426d809d016e 0x6544db46f588c2 0x1994549845108c2))))) (q (q (q (q (w 0x27450c86f501d6 0x1bd608a853c88c3 0x207c4338309147d 0x1bd4434886510fe) (w 0xe040d78abd0a42 0x65405b83870292 0x2a2404e80eb000a 0x28640758a9308a2)) (q (w 0x321c25a84b9013a 0x199426b84db08c2 0x136c04e80b70022 0xd6456440118cca) (w 0x177c1ab85e10812 0x347c088888b0bae 0x225c516851f0b0a 0x302439281c109aa))) (q (q (w 0x27423a80b701ba 0xc7454941498cca 0x27450c814901d6 0x20c43441498cca) (w 0x37405d89c28107 0x27433284db0022 0x219c0c388288023 0x161609087668a43)) (q (w 0x10242c28b5910fd 0x21c40c388328b0b 0x16141ac804a8deb 0x1bd40c7817d066e) (w 0x63c1be8520831f 0x442278cc10972 0x2864032809d096a 0x135c26d8c870292)))) (q (q (q (w 0x2b3c23a866508c2 0x136c569866509b6 0x273c33240118cca 0x63e1c388e88293) (w 0x1df406e81950aa5 0xa3412d41958c6a 0x6f40e481cb0702 0x2a242268451032a)) (q (w 0x10743f884db013a 0x136c68486650292 0x136c48786650916 0x13fa0a4c6650916) (w 0x136c23a8b8307ca 0x5244ef82fd10e2 0xc2c51f41958cca 0x72633e8955120a))) (q (q (w 0x23ec5c4863f1479 0x19f447e41c98392 0x19f4466428d92ae 0xa340e4833791ae) (w 0xe1c204838105f6 0x14342638593089e 0x72623585670b12 0x2554482830b0d71)) (q (w 0x288c344428d8cfa 0xcdc1468b8911ce 0x10241c08c69051b 0xe1c22780550cf2) (w 0x11ac0e481f103de 0x1b6a0e4c44d03ae 0x14340f84115822a 0xcde015838703e3)))))) (q (q (q (q (q (w 0xcdc08a8381199d 0x113c02986dd03e2 0x3ac22681c9150e 0x11d405b85730056) (w 0x27425b81951432 0x12d425c80110ace 0x199426b84db190e 0x1a44667402b8292)) (q (w 0x1844595405382fa 0x1024029828d0cde 0x15412d8381089a 0x11d405b8a89089e) (w 0x27425b8a5f032a 0x136c64384b50972 0xac537814909ae 0x286400885670cca))) (q (q (w 0x28cc14c8b388057 0x1e1c3a3888b0ab2 0x199426d888080a7 0x2a5c0a4802b0022) (w 0xae07b86c28023 0x136c02ac31d0899 0x34e417d41158cca 0x4424689d90293)) (q (w 0xeda008c1150cca 0x27ac02781159942 0x136c008844c832b 0x27640ca40118cca) (w 0x466858010832b 0x13720e4cc7f10d1 0x2e6451941f18022 0xcde2da8a0a851b)))) (q (q (q (w 0x1bf444984ad182d 0x3d21becbc309ee 0xf9621880f30fba 0x118643488011659) (w 0x12b648b80cd0a89 0xbd638e801105e9 0x1e9c4c287711aa9 0xea44ef88d50eaa)) (q (w 0x21aa25ac5c10756 0x9ec406838f00ce 0xe2443544b5896a 0x245425a8a88898f) (w 0x135e65682f4896b 0x33426dc38f10d5 0x18bc3e2876b0d9a 0x13fe1d683af0532))) (q (q (w 0x6343c5833b073d 0xeda286c8ff149e 0x311464084bd1992 0x1434180830b124a) (w 0x1db439889db0e22 0x342c43580cd0d9a 0x23a469c88ff0b82 0x266c17a44bd952e)) (q (w 0x44c55e884e8a43 0x11ac4d481af0222 0x27bc25d84bf08a2 0xbd41eb89d5089a) (w 0x2f433e891902d2 0x20b40c283ad0756 0x23a425e89170a42 0x34e447f84b5152e))))) (q (q (q (q (w 0x5820d7ca8909b6 0xeda25acbd30262 0x158464c82a98552 0x23fa25ec3870977) (w 0x34f42f644bf8702 0x23fc2b9c3611456 0x1f1c39886b70702 0xebc25e82990c5e)) (q (w 0xe1c47483ad1236 0x12f649381af123e 0x2b7a2c2c18d097d 0x23a42dac3ad075e) (w 0x2f045b389248c23 0x2d1c49388ff167e 0x246430885610702 0x4441c388e90c62))) (q (q (w 0x1f04406878b04f6 0x1d94033873113b6 0x245c06686cd0eda 0x6bc48f8585097a) (w 0xc2c6408924897b 0x276c388850d0602 0x334366876d0e62 0x143647f82f5122e)) (q (w 0xf5c20d836f0889 0x13fc02489171232 0xebc286897d0532 0x24540d7891f075a) (w 0x1261c0818f097a 0xdbe1d683ab1721 0x334215ec2bd0b69 0x32645d783b70982)))) (q (q (q (w 0x33417744458ac2 0x12602488b6897b 0x12ec48f44c7898e 0x213a25dc4c7035e) (w 0x2d1c0b289190a46 0xacc04a809f166a 0x9145368927076e 0x2c2c10b81d30486)) (q (w 0xeac52c834d040a 0x131c474856105be 0x21ac0d7891f071e 0x110c53e41658092) (w 0x16b459483df15b2 0x8bc39089b3108e 0x17d42b08a6d14f6 0x246428f8ac8840b))) (q (q (w 0x195c66c802d0922 0xd842d1820503a2 0x5942f0892712fa 0xeac1c7838311fe) (w 0x12443582df075a 0x23a40d7891f0ac2 0x59615e84bb098e 0x21ac0b2838911d1)) (q (w 0x2c7c5e940498092 0x59624b841b1396 0xca43508a79157d 0xdbc48c81af8836) (w 0x2984435838711d2 0x21ac06685450eca 0x81648b8049071e 0x164c117c9531019)))))))) (q (q (q (q (q (q (q (w 0x26142bc806708a2 0x15143b48a171382 0xebc1d583a9019a 0x136c024891d122e) (w 0x8ba102c205122a 0x24544c2806708a2 0x226c48c884f02ca 0x1a2417e873106de)) (q (w 0xea45b78a1713be 0x23fc1c7886b0756 0x8141c388e90702 0xebc1d4828d0b26) (w 0x136a0b2c049123a 0xaf40b2420586de 0xaf44744165831e 0x5960b288b6831f))) (q (q (w 0xb942c98a0b0a89 0x28cc586857f0af2 0xc2c1848925105a 0x12448e83af0752) (w 0x358c25f822f8602 0x171a0b2c8b702ca 0x1ea42bc8985191e 0x28cc5b78b0d142e)) (q (w 0x24741d783ab0752 0x90e0b2891f0092 0x290c11781990745 0x185412e86890e62) (w 0x164c309846b101a 0xea45198b0d0af2 0x2dbc3d485c70bc2 0x24740b2891f075e)))) (q (q (q (w 0x90c48a83ab0092 0x8bc13c88fe845f 0x171c2c985e10c2a 0x2dbc58687a90af2) (w 0xebc1d583a91466 0x12448e8165123e 0x2e5c5b74049916e 0x35120b2c3ab0752)) (q (w 0x213c51c818308a2 0x2efc5e98143124e 0x2d0c379865515f6 0xdba0a1c169092e) (w 0x90e48c822f877e 0x22dc1c388e90286 0x9161c388b68287 0x90e47486090485))) (q (q (w 0xb7c0a18563048a 0x158c1c382428287 0x2462121c8b705be 0x914474822f1692) (w 0x22dc26d81430486 0x8be1c788b68287 0x245c11784bd10d5 0x50e1d683a90286)) (q (w 0x50c0c7c245031d 0x8be25684da8287 0x24840a181651229 0x182411741438092) (w 0xbf43b582051232 0xe1c474856113be 0xb7c45b8143031e 0x1ea45b289268287))))) (q (q (q (q (w 0xeac0a1891f16de 0x1260248921075e 0x50e2b083870c11 0x126024838b11a1) (w 0x144a0b2c49108ed 0x12445b418f96f6 0x81624a84768093 0xe7a117cb3f0c31)) (q (w 0xc8a121c173131a 0x13820c4c2670312 0x15e431783b908ea 0x2dec2d5858e848b) (w 0x2f5c1ee8c1d0fe2 0x122c401851284cf 0xa3624c8b2684f3 0xeda02fc1ab00bd))) (q (q (w 0xf2c57541ab8a66 0x2c2215ec49b09ca 0x123c056434d8836 0xdbe54a84ce815b) (w 0x12428e851b17c5 0xf5c3ec826a8753 0x158453643ab8772 0xedc4be8c96875b)) (q (w 0xefe18589c4875f 0x237c4bc8bc111ed 0x137a1eec97b121a 0xebe4be83af091a) (w 0x198a1efc0b70061 0x32bc44c44438b36 0x2c7224ac1b30372 0x2f6a256cb670a76)))) (q (q (q (w 0x2d4c22b80691282 0x2dfa25dc049136e 0x29340b944bf8092 0x208c5ce44c785d2) (w 0x13864ec87b889b7 0x21e227fc429161d 0x9dc486450d8712 0x215c0c188788a47)) (q (w 0x14ce50c88de8307 0x14ee48687ed0df9 0xa5411a81fd1965 0x23b43c2853b1836) (w 0x21e44ae88a10db6 0x24340c087ed11ee 0x33436d41818092 0x14ec17188ec8a8b))) (q (q (w 0x237c3f688f70db6 0x44469c8a890716 0x4c40c18879027e 0x14c45a941398272) (w 0x2fc407080d51076 0x127409c85130a32 0x4e46a7851281c3 0xe0c486413f893a)) (q (w 0x18f44bd868306c2 0x127409c85130a32 0x18e426a817a8a77 0x1c46a8a510a76) (w 0x23dc09c849d0016 0x294a29dc13f02fa 0x63440a890d006e 0x20ec53480a90316)))))) (q (q (q (q (q (w 0x21e40c1853117a6 0x144c09f817d0a76 0x18e229dc49d0272 0x172c087809b13fa) (w 0x161601b80a9034e 0x207465d805b18f1 0x69c193832d01fe 0x163e5db863881ff)) (q (w 0x9de1d382771511 0x1b9c04d858f06ee 0x2a401b858501fe 0x14c442c40ff834e) (w 0x21620d3c879019a 0x20ec07f88150316 0x144c2978bd3034e 0x21e4066849d0272))) (q (q (w 0x2bda07fc0e11286 0x3fc42b818301ca 0x127409c85130a32 0x250c43c80cd11ee) (w 0xd844bd40e181c2 0x384486818d0a0a 0x4e4289851910f2 0x3864bc88f7093a)) (q (w 0x153c3c4873107b9 0x5f41498cda81ff 0x25ec1b086fd0272 0xb7c47b890d175a) (w 0x14ec070838301c2 0x33e409f40e191be 0x2a5c070837f121a 0x4fe0c6850c81c3)))) (q (q (q (w 0x268a149c3f71775 0xf7640a8933071e 0x5f40d1893510ad 0x215c0c1893487ef) (w 0x41401b84b50307 0x135404a828f07ee 0x25ec43c80070016 0xf741c78879019a)) (q (w 0xb2c10188df11ee 0x286454480e1056a 0x100459242039286 0x2d7c4bc86710ce6) (w 0x20ec051828f0272 0xb2c4a1820311be 0x2a241c580e1056a 0x2c26a8b268407))) (q (q (w 0xf7609c80a3000e 0x135409c8b270405 0x80e05180070016 0xbb460381db0d55) (w 0xfde02480cd149e 0x18ac1c78879064a 0x8643e0870d1512 0x156446a8a330436)) (q (w 0x22840408967176a 0x2bec4b788f7051e 0x145c204894301c2 0x1b9a200c1390146) (w 0x250c0d3883b034a 0x60e0c18878834b 0x16ec486818d01fd 0x23dc0c18bd3034a))))) (q (q (q (q (w 0x21e406685130a32 0x25ec4a18a1911be 0xad41658a89071e 0x25414784011432) (w 0x159c003800b09aa 0x28c09c820315f6 0x602003c3dd01c2 0x16344b3409594e2)) (q (w 0x11342ac81d707fe 0x1c341dc862f05da 0x235451982ef0f82 0x12644a18475019a) (w 0x159c4b7838f10f2 0xc9407081391562 0x23da051c493076e 0xe2c46f8299070e))) (q (q (w 0x28e54480e10146 0x301207fc71b11a9 0x1a9c49f8a330e1a 0x257445083070606) (w 0x12447b890d10f2 0x25bc10c82991ab2 0xd141a188f715f6 0x38414c80b701fe)) (q (w 0x25ec48683611a16 0x3fe47b81390146 0x60605e8185147d 0x38400382d10569) (w 0x6061848180800f 0x3fc05280a91076 0x21e447b80e1121a 0x25ec16f80071a16)))) (q (q (q (w 0x2a241c081390146 0x28c1c080948147 0x2a2407080811a16 0x3545de40a38a66) (w 0x2a241c380a2814b 0x2a5c50c80068147 0x63469c890c800f 0x33405189330526)) (q (w 0x2bb207fc8791286 0x14ca0c1ccd5144e 0xb3c17940ff81fe 0x215c180830f12f2) (w 0x20ec05e8b9f160a 0xa644ef86b510f2 0x34e404a418591be 0x28640c28c0b0152))) (q (q (w 0x2a5c47b81390102 0x3fc24c800701c2 0x2060be817a800f 0x68404ac80f136d) (w 0x34c051808102f6 0x1a040c139000e 0xe0c00340d3871a 0x34841468942800f)) (q (w 0x34c0038d5b016e 0x2a5c47b81390102 0x100c515400781c2 0xa6426340818a3e) (w 0x90a069c8f71a96 0x316c5ab40e1819a 0x2eb407040ff881e 0x3282070c90d11be))))))) (q (q (q (q (q (q (w 0x4e60d1805b13b2 0x153c14282c10751 0xfa44ca877d0cce 0x26a45c586d70da6) (w 0x5ee066878b0a8e 0x5ea0c2c4c10cb9 0x25744868bad031a 0xea20d0c97911be)) (q (w 0x153c14282c107da 0x26543be86670cd2 0x26a426386d70da6 0x18423241a582e6) (w 0x1ce44a0875700d2 0x69e024851b17b6 0x302a101c0d509bd 0x124001428d8936))) (q (q (w 0xad602486aa8007 0x14b2165c0490d59 0x1241d942cf8092 0xbbe024873c85a3) (w 0x1cfa179c04914a9 0x12434f43258092 0xe3e02486a2871b 0x1f921d4c0491341)) (q (w 0x12446143b38092 0xffe02488a687bb 0x3042200c0491861 0x12424444038092) (w 0x124e0248c228913 0x25021dec0490779 0x12449f449d8092 0x13560248a9c896b)))) (q (q (q (w 0x39a286c04918e1 0x12455340e78092 0x12be02484ae8a5b 0x1b52298c0491175) (w 0x1240ff45338092 0x14ee024892883ff 0x1b7a2c2c0490d79 0x124637458d8092)) (q (w 0xd8e02483628b1f 0x188a1d8c0490761 0x12409345a38092 0x16ae0248c8a824f) (w 0x2f6a11fc049047d 0x1241f245b58092 0x3cc0a7854e8093 0x1b5c36986c70efa))) (q (q (w 0xc2405e898f02fe 0x4fc486414f831a 0x26c40388b04827f 0x5fe1c3823080e3) (w 0x14c2118c3fb00ed 0x219446e806511b2 0x1d9c0db8295053a 0x7bc6a081f311da)) (q (w 0x7ce1dc800503ae 0x224c4738767119d 0x7cc1f2c25b04ba 0x4442278565086a) (w 0xe04667838706da 0x10745878a1900a2 0x96a0f9c1350276 0x74c0f785f90c1e))))) (q (q (q (q (w 0x176c45982b303a2 0x2f1430485630a6a 0x14028813503e6 0x2c3c1c3844b0016) (w 0x10740e68a19083a 0x7be56083e483a3 0x7ce57384b30cde 0x295c67381ef0f25)) (q (w 0x144088800b03e6 0x7be0a0813506da 0x124452b8ce706a5 0x113c4c583b703de) (w 0x7443508a190896 0x4ec667841d000a 0x291a0f7c381026a 0x14ac4da41f38b4a))) (q (q (w 0x21a443f8843155a 0xec08442b396e2 0x7cc25984b91522 0x6b413584910566) (w 0x10942d289b88077 0x6b401d8a5719ce 0xee44c58c41157e 0x10742258451089e)) (q (w 0x1400580ed0222 0x9ac0f7813b199e 0x4d41b68a1903a2 0x9aa01dc3810282) (w 0x2dc434c41ad9372 0x237427b88e483e7 0x6b40f980e1019a 0x279c47241ad84d6)))) (q (q (q (w 0x7ce46e88cd1092 0x7241b680e1097a 0x6b428c850f08ea 0xee40f7836d0076) (w 0x10742258451089e 0x44450c81d104d6 0x4ec1c08ccf0282 0x9042fc403b826a)) (q (w 0x211c2c3825b0c1e 0x113c01d84350bb6 0x14420e86a10896 0x10740e681d1000a) (w 0x23d45e089728077 0x1464ba88dd1216 0x38645e8ce7088d 0x30ea01dc03b1511))) (q (q (w 0xec0e0803b1872 0x1a4165413b94ca 0xb2411d8a808283 0x27144c8832308ae) (w 0x6b60c689b71362 0x726472830b115a 0xbca0e8c4970a25 0xba4555829b071a)) (q (w 0x9061bd8aa483df 0xace1f484311529 0xd4e1858a7f0ccd 0xdee2d483d30959) (w 0xc8c1b583130d4d 0x18d439387fd1126 0xf2620983c88703 0xf961a180470689)))))) (q (q (q (q (w 0x1b6a1fdc95f1219 0x33fa209c8ed05c6 0xf52139c273015e 0x15641ae89c10f86) (w 0x224c5b78a330646 0x25744b789e30882 0xc420c441d9142 0x34c5c580b7084b)) (q (w 0x34e6a588f70532 0x35241ae804314ed 0xc0c183829911da 0x86c3cb8532886b) (w 0x1a246a487270e22 0x25744b3841d0c6a 0x12ba223c96f1142 0x154c1f780150a3a))) (q (q (w 0x284c07a80f30a9e 0x131c020870f0d92 0xba605e818705d2 0x154c00a811f0091) (w 0x284c07a81730a9e 0x2f40c386c90d6a 0x14743128a10802b 0xe3416882a3023e)) (q (w 0x29c35f86c10e02 0xfc400b80850962 0xb040c380f501e6 0xfb40f784d4802f) (w 0x154c08f801b0a3a 0x1b4c3c481730a9e 0xb0400b86c50d96 0x1c3c3fc866905d6)))) (q (q (q (w 0x2f417480150fb6 0xe343534015830e 0x12613d8522802f 0x219a042c5610d0d) (w 0x244a053c8e7031a 0x43a079c87f031a 0x341207ac33314d2 0x1ec69a81ef80b2)) (q (w 0xbec6678cc102fa 0x85432c87d68547 0x17445fa42158f6e 0x9d403e825b02fe) (w 0x12220f0c5ad03c2 0x1dac42f8b71135e 0x27944ef87d90eaa 0x19468082c18786))) (q (w 0x1f41c5845108d6 0x3cc07a89ed094e 0xbec01a8ccf0162 0x340c13a817d1982) (w 0xd40be886f03c2 0xf0ccc105f6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,1805962143481282566),(3,131956093378672),(4,534848433988481306033139097735),(6,98967590600843),(7,98967590600851),(8,14161666199),(10,20106601902529836385319151595296096281),(11,247603725516224686323537100806),(16,103375185313601849316196424),(18,8080583716077746520086),(19,72846304000435343800713398),(20,1040418382992457758),(21,515031419168469552435939123339),(22,132506789404884),(24,127008023109782),(28,8892303531561723437201),(29,14698537099),(36,797233351043711040),(37,4462669911486872350414054800654482),(38,1040455773166362759),(40,792356587177400502835592642592),(41,4746653355892999837050313785360439),(42,13893156896),(43,7453326872378002735243),(46,4462605538604312992797946832650384),(47,515041090611933468965125308552),(50,12214255649),(56,7748177509188844838934),(57,136905640968306),(60,986406528108871734),(64,37782289530702285125386272),(65,74960485185573317101117504),(66,71032915243979706371031154),(73,8117414157133615882380),(74,131955220938784),(75,119309226369078),(80,121510397894811),(81,1080984320984899696),(82,995413729242980499),(83,864793393640194081),(85,1540294300586926150),(86,64987621918987124745617555),(89,6494033124652764766344),(90,1121528813870399654),(92,8120926288),(93,132505044304017),(95,837769590611574838),(104,118477903405421912725274630),(105,326709458124557071362291888068830198759455),(107,12214255646),(108,287),(109,1445724207648178236),(112,69521389066120537944178822),(113,35737819283481),(114,19260997664),(115,37481165033591828967620640),(116,968389382498607239),(120,50583642456090),(121,105563720482849),(122,9187239745015581409416),(124,616566985314681457386364256408),(127,7383693401798483610300884095459404),(128,458091013654947857162178830481),(129,4300346260868479114723735360340104),(133,517972787932479526),(138,7822356323946542014604),(139,14832845017),(145,616567892599378012461369319538),(147,47521726409786392713951341594420592646),(150,8080493645739030790198),(156,64080706296940505408413841),(157,8670960626971927199878),(158,4766908530817115286564888622915607),(159,1080969476235460641),(160,15089792455358753685510),(161,71032915284528045936205938),(162,544751652587908354480348020884),(163,1121525514999603314),(164,10604380193),(166,13892198475),(167,2398324444606123687961),(168,864795044787683505),(170,7674696811760307019912),(172,121508719665298),(178,1121520566727778418),(181,614088988508747883508341940279),(182,7583948832),(185,1288047087694594070),(186,119311441748175),(187,63779392602162),(188,68725584298016),(189,20106885878557182997556400210248458266),(191,132505044115601),(192,37783174906860529969782809),(193,2398342469450127876118),(194,136355885326516),(196,508942495779119121),(199,544759813907219026735128592522),(200,12212194965348715659298),(202,64080706283422559432220811),(205,108202661326179745518772275),(206,563014282167058464),(207,1080983771161509969),(208,41210936123061253877660359395373211674),(210,20106885878557181853853751396178018326),(211,152463117617017165790310486939668335288343),(212,869298093518168209),(213,118211728318599),(214,299615343193502847287676911647),(215,4888642615819831966530084671832178),(216,80273610948643),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(225,111234457600773039487164461),(226,1058466873409249419),(227,14905419600110310195234),(228,450647655464902998644069244959),(229,95117554827398),(230,120410416431258),(231,5050916749138885196864423306862706),(232,990912328974418034),(234,194621209362531),(238,136904768684089),(239,1324114368224616454),(240,4888642610983907228045898329341985),(241,8892371075658583056529),(242,851282596369686674),(243,74962256293718162583183475),(246,75264487744115471537471603),(247,475416733448396047828116357153),(248,972895730905170071),(249,579412160151487515409336680479),(252,103375628089504463476916294),(255,3568508561317665510629469065947051408496967690),(257,972895731106128019),(258,1121520566324584562),(259,131955221250102),(260,62478746290120709115741044169283010614),(262,75262495293066586417733690),(263,108208048433055081740124230),(264,614090803631881119930512515220),(265,105563317084184),(266,41377110001513574599895724425747832977),(270,1751932143837470730),(271,1342130966025822218),(274,136904835915988),(275,75264229494199290384801945),(277,1058470171138973835),(279,1085497266796888209),(280,7674750867600420511884),(287,52174227224088951577941800193437548550),(288,517972787999858726),(289,19647258430245742634549270),(290,61484056442545548688442607980019204146),(291,1121525515335147634),(293,8523382169133892927602),(294,1121528813870252205),(295,8043708259925788049435),(296,1080993118353334442),(297,16108069005),(305,3691708065215589379378009461702673),(307,596756922371597864361950003335),(308,118210923012243),(309,14362787926),(313,3813531289156718643737033710862475),(315,869298094524858513),(316,8486488680436583743642),(319,9187460449436949430387),(322,193522435842080),(325,1098993768202395762),(326,64986330538815023928729714),(329,47834057670678),(335,11289668611578937106450),(336,1040449725315375251),(337,7674710322559256248353),(338,8597218685024632193230),(340,1017931726709014642),(341,1058472916629209118),(342,1121528813937164464),(343,1017933924591100018),(344,284755831075917288663650066470),(345,2028471242300673572443619741220870),(346,1823976541990764550),(347,819754100241612915),(348,1121528814071316649),(350,8486470658337264525426),(352,2765553771718734384636165637805048505731506231),(355,563009333223759931),(357,1841990940500246534),(359,307039356319764441765379637276),(360,1805998431794724936),(362,698121168188039223),(364,13825851550),(375,1824012830304206920),(376,297137346941367964621597106216),(377,1747451636638908488),(378,127008090284239),(379,544999332760715296),(380,136903225057395),(381,105563720646689),(382,3514715),(383,1585317101915709472),(395,846849518568709254457546358856),(397,65288746582760457151651976),(398,1712160),(399,13651113095330338922551),(400,9187564045425672847533),(401,35737886392352),(402,1837523629186318408),(404,129207314809039),(407,12886081569),(410,136351186878518),(411,9187564034427402395801),(416,589433529093262897542433812401564720250903),(420,94904919883651758474739738),(422,8670956121173276180594),(423,1080977172481056822),(424,2535600816705977789725482202652727),(425,931024605758256125914135322646),(426,1121528814205984976),(433,170161124172583240076370522944585802842146),(435,8855491084563197567006),(438,105565599793213),(439,465522895184270647144995823111639943692294),(445,616566985868119811142307676275),(446,20771621605576233774097302412956287008),(448,960679253881880512021227913248),(454,1751918947952836614),(455,1769933346462318598),(457,62266764097633004798017568),(460,4464634545524208705568),(462,35738154893360),(463,1441187618913452064),(464,64475265903537215234865257122017591328),(465,1441187618644951072),(466,562982392370028573),(468,14942272545964605792262),(469,8523328116590299766815),(470,9150643533478043730034),(471,1058472920454709362),(472,963203790936997240536834424849),(473,309521584144435491191459741730),(478,67797402372312751034125638329254379530),(479,66527433334839),(483,37782289530698984778358806),(484,13355924648407215857675),(487,37783396492972694656450592),(489,9187564043225642967215),(490,276899572657911084732245871725231149004965029429477410),(494,15089702383366206349318),(495,127008023109655),(498,1414163272303001611),(501,409868250168680467),(505,1558357079889764378),(507,421969577030705656456758333513648002187274),(508,1049465170840576134),(509,1080969474289303585),(511,299613227610234533879222730786),(512,33853944816845430664527916),(513,1824026575273435208),(514,103670001262959565684015136),(515,579393721486876025016562384936),(517,2454456318477427859907135211257862),(518,30225285546889652440727562),(520,1099007517198532722),(521,18136064266755552825303066),(522,12175256455500821782538),(523,12175328513094859710474),(524,14362820694),(526,39881586242154793436902133908132724768),(530,1040445325859536982),(533,50032946708506),(534,104584701379487241093767187),(535,13429788193594314154028),(538,284758249259498832057036365850),(540,63779392733266),(543,11806461178467179749408),(544,562985691509030944),(545,1693419988130259017),(546,8892389116448727556210),(547,21925134060230659347456452369539142474548751056902),(548,1044962122311327951),(554,990912325082046578),(557,75264524642109967228846195),(560,792354167776081625900378226718),(564,120960977133715),(566,9187464955233519591538),(569,131955288522896),(571,1121520566325100658),(573,132502963167313),(577,1121528812863619241),(578,12470404365078758055954),(579,9150643533480191475826),(580,56831271426894235342286922207321514018),(582,118211795902578),(584,120410819158130),(585,1837537374155546696),(586,1612415116274950179),(587,120410953375858),(589,118211661160562),(590,14351814606019314769930),(591,569518312498392242719450267763),(592,104579868404599722252656671),(593,14020088496555383291949),(594,981901281160478835),(596,37783175023969513712836634),(602,14351832620417824284678),(603,1103501769634365555),(605,247615513834305568113009352727),(607,2028456387322359838346022978994186),(609,93702598165047054264844328),(610,1121515068498313365),(611,16926990841650492131721238),(613,1044962121035858055),(614,188022327492678),(615,188022327492630),(616,188022327394326),(617,3357573164031870754841),(618,34456525915544701768908806),(619,136904701567183),(620,8634067138824910782578),(621,1040449724912812182),(624,1058462474557333643),(633,381),(634,7822356332743104864401),(635,563012083009683516),(636,28723126303),(638,18438295717155610491609113),(639,8634116677871190270090),(640,12765664863547799822362),(641,1558296054712582170),(642,4464526432741584461856),(644,7018293144695921571928420030791706),(645,128657693171867),(646,222853085496281290389990891538),(650,66196141946249932333359162),(656,127008023109785),(660,1121523315305160857),(662,2535600816101810032318700593831970),(664,145657469609199642671983077534381105168402),(665,136123747942639491146247041674998074916870),(667,68727262109756),(668,1540278906819895321),(669,2028436574538595664740951072702495),(670,3394561215127013769238),(671,9187460451637516640371),(672,8486430102296889712670),(673,12765561280205473407007),(674,391843406298734618),(675,3210048751038095417370),(676,65591900280288359054712972),(678,23623073872),(679,23623073824),(680,193520221159456),(681,23622975520),(682,927841588460568607),(685,194620672491619),(686,194621209395299),(687,11806479192865622130736),(688,129208120270962),(689,15705358563),(690,15436898419),(691,15705333875),(697,53175488817531951890484530488921219104),(699,68723839270941),(701,1612345298024603689),(706,2877845207782699122694),(710,279804675123404139547209375778),(711,15054128499942016802848),(715,67959316865511071794822338479277752352),(718,13872496542763081728041),(721,2535600812172100020686518409756689),(722,963870386419859479),(723,891425031574052344718489354278),(725,309515236398254127075517857826),(727,1121523315372531878),(728,1121523315976298665),(730,1747451637243011144),(731,2312442299146564760276648040136722),(733,1121523315976560841),(734,1085494517682487497),(735,96721149956651034312310814),(737,1044962121573064870),(738,8295815049477050233384640035700768),(741,65289410557456870878118033),(745,170161124192880507379636556270046649131042),(750,1062978719843696715),(757,1657393389933232205),(758,11806479192865622065184),(759,10604445729),(760,277331515939561726010775109666),(761,1085494517279613073),(766,127008023109713),(769,311),(770,1657386792527921232),(771,1657386792527921200),(772,8338914727845095194738),(773,62129386946608),(774,5050916750045727257143868984533199),(783,1666451723256750181),(784,277330306866190676790396420130),(787,104576326593708772664172570),(788,9187451444438664429682),(790,11437499272096421175334),(792,86441553801713007995387935),(793,563016481593196636),(794,413),(795,70730646814484620961644594),(796,134154512908402),(797,124258908258418),(800,4612203994514123972650),(806,13724918087124272185396),(807,544997681681326112),(808,921139219441970303187357696050),(809,136905641074802),(813,134704402956403),(817,206716307144808),(819,206716307144760),(820,206716307046456),(821,8670987648569691291822),(822,792356585627693820366824071199),(831,1711436585663037532),(832,1711436585663037500),(833,1711436585662906428),(834,1711436585126035516),(836,432),(837,7084369466306188484638),(838,563013732679901276),(839,8388870173),(840,8117481711128026448011),(841,66528037625912),(842,193522167316512),(843,11806461178465904492561),(845,7932820613957418115208),(846,6174548000),(848,1035945575932575878),(850,1540347076876361759),(851,14315123789751604543522),(852,2312442300355490579888528234397714),(855,15089887040847405711394),(856,118211728760977),(857,8154429267762761384050),(858,3514655),(859,3547451),(860,19647221536770239666315286),(865,7674566196924947456136),(868,3514649),(872,3318043),(876,1121530462063755417),(877,17594266632214),(878,66496713050082214595928203),(880,14794739135668052885538),(881,544997681681334304),(882,4125806661722910743014263376384913609589063714),(883,8154289630882257092756),(884,10884029392041627942946),(886,1504253408134668358),(888,3350823),(892,134705007009907),(893,2271877487495047783010237644292127),(894,35738154893344),(895,9187577556224219463794),(896,3186995),(899,3350835),(900,2892087),(902,3449143),(904,3547447),(905,2434136759790973803798492227059736),(908,1080977170870444062),(909,3416379),(911,277328793864097631546246447120),(913,7870367244415686452791706793541649),(918,14020088509751536082989),(920,3547457),(921,3187015),(922,127007821783185),(923,3219787),(925,3285329),(928,3318099),(930,9150666051479267770566),(931,1035908187906162790),(933,1666447868322136114),(934,8486470663288824971398),(935,111829881547431942942285874),(936,1062978719844090062),(937,73752592536779443454320793),(938,3514703),(940,1080944184179867760),(941,3187027),(942,8043744285425212391538),(945,132506856521809),(947,517946946456313882),(949,3514711),(951,7584055375),(953,14020088512500852293692),(954,837771247731761298),(956,1121530463204868153),(957,1116972981198831736),(962,32989308600346),(963,1053922586415644778),(965,10551929453568162258970),(968,1017933926738837618),(969,1121523865396904051),(971,6491138615640113003696900110884896),(975,1121523865060548665),(978,8634067138824440570003),(979,3416427),(980,3481963),(983,1121528812863561843),(985,27808651491856696322809878),(987,1121530463808970968),(988,129206576603275),(989,3948067152569081397327),(990,127007486197895),(992,3416435),(993,3449203),(998,134704738500723),(1000,8389353504),(1002,14020088508102268911676),(1004,47833453879327),(1007,2332704912893443004169322554933270),(1008,1540278906819895327),(1011,1499200),(1012,1585335794150318160),(1013,1121523865061097589),(1015,8486475169637500305608),(1016,116009685147786),(1019,118211795427475),(1021,1103511116020621519),(1022,11806479223652350337056),(1025,1035949424760234190),(1032,981863889644412959),(1035,56826413324833400894414988),(1036,1117005966950203423),(1041,128107534688406),(1042,277331515939561726011110653986),(1048,8670956118424497135763),(1054,563012083009577008),(1058,1116992773347090489),(1065,8043645190834743615543),(1066,1053929184693141537),(1068,986372986628210710),(1072,1585329197416046624),(1073,96723216019005593306497079),(1079,14362001441),(1085,579425458704447166655320440862),(1088,1053962173465280650),(1089,10551947470165694996502),(1091,819735405792378934),(1093,837749804301860922),(1095,8634112159971199967296),(1097,35738154827808),(1101,11806208973589243486237),(1103,986399382491603098),(1105,1049465722005741770),(1106,916146359274931756155043266610),(1109,14020088505352482938909),(1111,98967590600828),(1114,4612231017211802509372),(1116,13577366650333239771215),(1119,66498004470788910746787873),(1120,118211392749703),(1122,66528239034471),(1124,4612194960923368349713),(1125,114859759342597481028821024),(1130,416),(1136,131957033410766),(1142,32989308665882),(1148,7084342444709699977249),(1153,7505070978810781986962331767668786),(1169,1657386792527667271),(1181,8043744286519219970071),(1182,569510452340332553628889251873),(1187,108211921663782136115421222),(1188,549957784193497929607120731413282958934050),(1204,1000285777286429109445917474850),(1208,16174686353),(1211,7932964726946336424000),(1214,129208120189042),(1217,986407080079966322),(1218,1504246261309063238),(1219,1504264403250921542),(1221,13893189833),(1224,35738154893343),(1225,1558314196654440474),(1226,3449209),(1227,4464634519132641361952),(1228,1058473471284658290),(1229,14564384921),(1230,4243165518152532754454),(1231,123616834470152191827386402),(1235,8486484160886587252763),(1236,360305564456271894),(1237,6174670880),(1238,20106845313730116569565395107298164752),(1239,68727597850680),(1240,8121122872),(1243,655392),(1245,3383611),(1247,594245071879327059109264850984),(1249,1080993112984207494),(1250,8121024568),(1251,1657386792527913033),(1252,3088695),(1253,1058466873409683663),(1254,13208413748962376736809),(1256,563012083009585200),(1257,102260688764960),(1259,118211728761031),(1260,116562259992721),(1261,3547423),(1263,428),(1264,86441553801716306798895135),(1265,544971292731113504),(1266,68727597654096),(1268,113812943978641),(1270,1116998271308333089),(1273,1855549572299366432),(1274,842271545871089778),(1276,11437526296992653131814),(1277,8670956121169920614514),(1279,14020088512500382261301),(1280,118211527385238),(1281,1085495067773821104),(1283,2629947),(1284,136903762043080),(1285,1121523864993988761),(1286,1012665177679282912195445588002),(1287,8043748803866770071667),(1289,3514721),(1291,3481935),(1292,183),(1293,616566985867709920896671506464),(1294,120960977617035),(1295,562985690770702365),(1296,3383643),(1297,1072108970797933207916078432278),(1298,2842939),(1300,981871585554333726),(1301,11806479192865622130720),(1302,80273610948732),(1303,864771402066083904),(1304,98967590600871),(1305,420),(1306,193521630437408),(1307,8523382168583599734931),(1309,3383607),(1311,309519768837001462063827255318),(1312,777500097263769101223275757627),(1313,3449175),(1314,34759975013187609233186838),(1316,3383639),(1317,35738087718941),(1319,11437373169657520209951),(1320,3416445),(1328,3416411),(1329,127008023118031),(1330,120960977551507),(1331,119860592615502),(1332,16711884953),(1333,13208413754460270542886),(1335,1040455773166624934),(1337,8633787858466026315806),(1338,1855545174051389472),(1339,32040223802813787805122570),(1340,581898015011997952938223919218),(1342,132505111175335),(1344,277330306866150144393750085666),(1345,3481969),(1348,174),(1349,127007553347719),(1350,120410080493651),(1351,6494024117452704669832),(1352,7859263322892843270280),(1354,2028471242300489109506482273075206),(1355,187),(1356,1657386792527921231),(1357,120410953375944),(1359,3039543),(1360,71032952232058840738758770),(1361,8671010165468786442354),(1364,66499000698567076326113426),(1366,1116979576859156510),(1368,129207314800794),(1369,810742502202261534),(1370,114363102060679),(1371,916142128071627735384957280306),(1372,864790096045736000),(1373,8634112156672665083962),(1375,132505379938511),(1377,8523413693231168536710),(1379,1058466323385409671),(1380,37782916774058281973399612),(1381,1121528814071611599),(1384,129207784136843),(1385,129207314800838),(1386,569518312461471699435135221875),(1387,8486466157489234174016),(1388,1058473471284396146),(1389,8043600154838469697559),(1390,127008760971335),(1393,1585333594590093344),(1394,11585073225236054728730),(1396,7121204408760111603852),(1397,8486470661086043594866),(1398,11584848044704326213661),(1399,13355960682153647882282),(1400,70730241089747271422132338),(1401,8634112154473641828406),(1404,927825093705998360),(1406,8892262983769364078737),(1407,127008761233447),(1409,11437526317883373985814),(1410,30790016974870),(1411,972895730905194646),(1412,986406529451376754),(1413,8707921672960638042284),(1414,3449191),(1418,1085496717980590253),(1419,14832836808),(1420,990912328102027403),(1421,129207314800841),(1422,1121523865061326963),(1425,19109680895795185801375669406971191302),(1429,9187577558973267247304),(1431,1121528814205984944),(1432,8117553800061971415155),(1433,3408064),(1437,37783101309053563839307835),(1438,193520154042445),(1439,132505379938449),(1441,986407080079573106),(1443,1017933926604423282),(1444,129207314882767),(1445,136905573990569),(1446,1080993118688985202),(1448,1080993118353195178),(1449,753696),(1452,68725584314442),(1453,1053963273782313166),(1454,11806479192865420607517),(1456,73752592532275843088703636),(1458,13356005721448725102666),(1459,1121528813870252208),(1460,563012083009781840),(1461,123617277192009961460531234),(1462,66498004475292510776819745),(1463,424),(1464,9150449851754554531870),(1465,132506856521936),(1466,32438948806682),(1467,127008761258150),(1468,58830449360938),(1470,1040449725517127830),(1473,119857371389982),(1474,8154447287659701821638),(1475,8523413693780991590574),(1476,9150449853955188408377),(1478,563016481593065532),(1482,7453250304037310570635),(1485,1121528812594897041),(1488,134704335847539),(1490,8120827936),(1491,28455182449),(1492,409860003831472150),(1493,563012083009732650),(1494,9150666030035837517881),(1497,1080993116742582442),(1499,136355885293748),(1500,1121528812595183792),(1501,5839044630),(1503,1058466322848080019),(1504,96718677800160054364004384),(1505,563013732679901244),(1507,11437499272096421175318),(1508,6490985157319089344654892337651744),(1509,1085495067438080145),(1510,927843787483856927),(1511,1053941280395296874),(1512,98967590625448),(1513,121510733349021),(1514,113813010128967),(1515,118761685926023),(1516,4612194975767178207264),(1518,64986551913254707258335368),(1519,8043618185727237677083),(1520,127008023150791),(1522,13208413754460270772294),(1523,11812552870),(1525,1121523315976634537),(1526,508942496047562769),(1527,1085496168627437740),(1528,986406526230118514),(1529,1049459124130234482),(1531,986406529921523826),(1532,1040455772629491847),(1534,11437373169657520111647),(1535,1540287703248683087),(1536,11806208974138932191257),(1539,1819518574713471015),(1541,64987511238522682488291475),(1542,1121530461929537689),(1543,1067467472507240593),(1545,1116998272919207993),(1546,129207314800721),(1548,1121528812259319953),(1551,37783175028475312430604314),(1552,75264524642104469267742834),(1554,968391028141899890),(1555,131957167767754),(1556,1058470171944280203),(1562,1080977173152145472),(1563,517973337956999210),(1566,129207314800711),(1567,1085496717511090321),(1569,1010267275345448851108805279782),(1570,1121530463808970936),(1571,96768768655403),(1572,1121523315976626377),(1573,1080993118353580239),(1574,96768767647783),(1575,136903694680181),(1576,1121514518809354390),(1577,981890280272166944),(1578,562985691509047338),(1579,1080966170586767418),(1580,136905372803284),(1582,9150404801458388541468),(1583,136354072559709),(1584,1121514518138536050),(1587,8117553798412569755763),(1589,11806208971389213605905),(1590,4239479217460481894408915371786376),(1594,1085466478256726161),(1595,12765709907790410670106),(1596,4482848325663525781442146834940040),(1597,927847086958968896),(1598,25233924197),(1599,74960116142554318387806238),(1600,1121528813870317752),(1601,9187500967539139477657),(1602,6493974569610130817105),(1603,8043753311868605218931),(1604,8523377665534265466995),(1606,1085494518957662409),(1609,100061665476640),(1610,1121528812595175600),(1614,32040223802816536584192010),(1617,66196547657538609962229900),(1618,6368939089060312379133258705018920),(1619,1121515066619011186),(1620,1693419987324641335),(1622,16711885015),(1624,188029843726418),(1626,53199119357155449502834823),(1627,9150512907648506642489),(1628,69521389070625237620080840),(1630,111829881506892948957519927),(1631,70728027219221609805037674),(1632,105563720712225),(1633,128657491050589),(1634,118761684885527),(1635,9187564043225978699891),(1636,1085496168560664777),(1637,1058472916428152946),(1638,9187514494833447780466),(1639,105563720744993),(1643,86871083286607),(1646,105563317084191),(1647,9187564043225643245683),(1648,292766964819165209),(1649,981883686357368922),(1650,9187564043225978830963),(1651,14832836817),(1652,75264635322574959376261330),(1653,869295894763380881),(1654,981886981669904411),(1658,16174686381),(1659,114363102224523),(1661,932356187030601873),(1662,1630431714076123171),(1663,56825306493165181198278796),(1664,927847086958428193),(1665,1035933478015516705),(1666,7084261373319203307553),(1667,16644497528),(1669,159),(1671,1085496716705276043),(1672,66195772885280314973274145),(1673,1121498023584948377),(1674,1067421837338091579),(1675,8855274888140710928435),(1676,14020088509751603241019),(1677,1450151),(1678,12765561280206010277919),(1679,27808651527885493341773846),(1681,12885426230),(1682,981890277923102751),(1683,57491443542417847953778846112267100186),(1684,11437499272096353927190),(1685,981890282486972449),(1686,1053947876525031457),(1687,75264635367604908268863694),(1688,128655813328926),(1690,7674638256168789745799),(1691,3506368),(1692,193),(1693,960749673774033640112840310822),(1694,52174531574135881825911143057186021425),(1695,2312442301262406305528384630046738),(1698,68724845707293),(1699,56630687948822),(1700,517946396431958042),(1701,8855419042361449373723),(1702,13651153631026661310514),(1703,1810464),(1704,579425458704555253046377447483),(1705,28723617905),(1707,1080977172749303840),(1708,517946396499173398),(1713,343),(1714,63228026216470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c06e81ef00e9 0x2c40f084e90d36 0x9d46678cc1006a 0xa8a0f0c17d05f6) (w 0x1f20f7c2fb167e 0x330401a81e1167e 0x1f60be827505f6 0x14020f0c51f1339)) (q (w 0x237a13ac347144a 0x1df451a42a39a2e 0xd1e65687b685d3 0x3202156c5a90559) (w 0x2f426343ef995a 0xfbc16b834687e3 0xa6418783f085af 0x2b94503843e861f))) (q (q (w 0x2b8c24e85b487df 0x22b44b18a1300d2 0x1ccc17943f18a3e 0x241409088e6895b) (w 0x1b6c0d38d26895f 0x3461c780d0834f 0x12c6034888300d6 0x69a25ec51f0c65)) (q (w 0xbf4229845708b2 0x7d438f41a793be 0x278c4fc835b06ba 0x9b417d44e9887e) (w 0x2c41db426d84de 0x7be13d81ee84df 0x18a2280c4991061 0x180c316451d89ce)))) (q (q (q (w 0x161e0908c1e8a47 0x71a136c26d1511 0x18d43da45ad8806 0x180e4cd8b428ba3) (w 0x17ba145c49b0515 0x342c0a445ef9a16 0x183c0198cc08c1f 0x6aa307cd0b1a72)) (q (w 0x5f406e81070162 0x342c6678cc10c1e 0x342c660899b1a72 0xd6445a41079a72) (w 0x71409a8d2d02c6 0xbec667817d00b2 0x126409885108c1f 0x184458c8d048c23))) (q (q (w 0x184669c8ccf020e 0x2a3c1a1835904e5 0x1adc5448b95042e 0x29c0be82990d12) (w 0x333c0838d0500b2 0x34e417d8cc1006e 0x37c500807684e7 0x1640be827300ca)) (q (w 0xbec6608bd3006e 0x4d4308803b0d66 0x34e466781071a0a 0x9ce4cd85ca826b) (w 0x4d406a80a917a6 0xbec6678cc10c22 0x2bc0a841359a72 0x2e1402c86dd02c6))))) (q (q (q (q (w 0xdc03b807507ea 0x164651899b076e 0xbec6678cc102fa 0xdc34d46119a72) (w 0xb340a2461397a6 0x1264605861302c2 0x5f43088d050152 0xbec6678cc1020e)) (q (w 0x333c09a8d111a72 0x4d668581071a72 0x35620a2c16b1301 0x1b720b0c767072e) (w 0x2864032416b8162 0xe5e4cd8cc0859b 0x3562308c48d09b9 0x284c2a64613816e))) (q (q (w 0x1144079851f13be 0x34e468581351a56 0x18960bf8a888c47 0x41c67b82691a09) (w 0x156415446299a72 0x181c2f085d71a5a 0x155c314825b04ba 0x16545358be503ae)) (q (w 0x11341dc817f07f6 0x28cc58686350f6a 0x340c4f686230292 0xe4212dcd391a16) (w 0xaa669c8d0b1432 0xaa224dc49b09bd 0x1a6c682425b84b6 0x333c12d80370d86)))) (q (q (q (w 0x5240838d3902fa 0x34e46608d0b0c46 0xa6416641499a16 0x1f0469685590c56) (w 0x34e44f6863f1666 0x9ec1408b0a84b7 0x23142c983fb0c3a 0xbec2b286230cc6)) (q (w 0x12f412d85e10c7e 0x18d43e980f313da 0x29c09a8d2b1a06 0xc9212dcd0b1a72) (w 0x35457542a98d5e 0x138c11883e0897b 0x164311817d1336 0x5242f784bd1a0a))) (q (q (w 0xbec12d8ccf020e 0x3c2118cd391a16 0x3cc69584750a3e 0x3f43f743e19a72) (w 0x44403b803707c2 0x164118802b02be 0x41c0be82fb1a0a 0x342c69c8ccf0c46)) (q (w 0x96c25e81350002 0x1a3207ec1490bde 0x3cc59583fb0c7a 0xd401b800d15fa) (w 0x5f43dc86c31a5a 0x146417d8ccf1982 0x341406a849a8293 0x41c0008ca70292)))))) (q (q (q (q (q (w 0x8c669c8cc109de 0x4245cd832b001d 0x13bc06a80a90fee 0x196419586d884b7) (w 0x34143dc81491596 0x14fc0f68c1904b6 0x13bc17d8ccf020e 0x8c469c817d1982)) (q (w 0xc046ac80648293 0x2b5433b80b701be 0xdc643869b07f2 0x8c40a48cb91006) (w 0x13bc17d8ccf020e 0x52669c817d1982 0xc0413f82a51415 0x2dc06f80651ab2))) (q (q (w 0x8c6277810715aa 0x1fdc3a685cb093d 0x41c11880d50152 0x330427782fb199e) (w 0xee410742319a72 0x83e26f84e3096e 0x1b6402582db02a1 0x2c3410780fb01ee)) (q (w 0x1ec69685591466 0x341402c87b90d86 0x41c118853f04d2 0x13bc68182fb199e) (w 0x5f405381491982 0x342c31180fd1a72 0x9bc0b340fb826a 0x1b0c03d803702a2)))) (q (q (q (w 0x33040be8d0500b2 0x9a2107c2fb199e 0x1ea118c0d5057a 0x54602c804b02a2) (w 0x3ec6538231041d 0x29c09a81070292 0x342c3118cc109de 0x19207dc0fd1a72)) (q (w 0x9cc1db40fd8ece 0xbec05487f701aa 0x34e46678d0b1a72 0x89c07e41499a16) (w 0x2e344f640fd8f26 0x1464695812101fa 0x407980a706c2 0x342c07d813505ea))) (q (q (w 0x99453b40fd9a72 0x182c62a82390c8e 0xa64163853709ee 0x1e4c2c9822700ca) (w 0x1c6443983610a32 0x2e344f68cc707f6 0x34ac053836101fa 0x41c0a48d05007e)) (q (w 0x464480f30a32 0x342c07d813505ea 0x1ac205403f9a72 0x241c446886913da) (w 0x16042ec40fd9a72 0x181426e84090bc2 0x1ed423a8d2d0a06 0x3c459d821705fa))))) (q (q (q (q (w 0x1946a489df0c6a 0x30d43c98593044e 0x12bc07e8cc707f6 0x3224079803f10d2) (w 0x34ac05385190002 0xbd469c8d01026a 0x137a01fcd0b01f6 0x2c425286c301ee)) (q (w 0x12c169815081ef 0x137c25280b10212 0x188c09a817d01be 0x52468282fb199e) (w 0xfc69c81071a16 0x4441ac876681bf 0x5f407b815f0096 0x1640538623026a))) (q (q (w 0x333c08381491a0a 0xfc69c8d0b05f6 0x184206fc0df00ca 0xb4c08483b716c2) (w 0xdc124800d05b6 0x12c03b807b006a 0x16409a862302fa 0x333c08381491a0a)) (q (w 0xfc69c8d0b05f6 0x82c086403f81be 0x45203fc03500fe 0x341402c803f0162) (w 0x34e40be8ccf05f6 0x5243118d0b020e 0x34e46858cc11336 0xdc5fb86c2807f)))) (q (q (q (w 0x7440528bd31a0a 0x41c0be8137092e 0x34e417d8ccf1982 0x40b140a5807e) (w 0x5f409984e100b2 0x2a414640df807e 0x41c68289f5025e 0x34e46678cc1007e)) (q (w 0xeb449e83fa81ef 0x131459f825d13da 0x1dc081807508a2 0x1644cd82fb02fa) (w 0xd42708001117e 0x37c1ba8373001a 0xe1c17d8cc1014a 0xfc07b8d39199e))) (q (q (w 0xbec05280df0696 0xfc69c8ccf01ee 0x107c6878bb281bf 0x22fc0ae800106ea) (w 0x5f411680df0162 0xfc09980a51982 0xbec66780f700b2 0x15c01f40df9a72)) (q (w 0xbec66780f700b2 0xdcc0ae40579a72 0x8a454440fb815e 0x40e01f80f701fb) (w 0x82c4ec80b118d9 0xd403b80750846 0x2c44eb819480eb 0xdd40b1815d0002))))))) (q (q (q (q (q (q (w 0x40c02b8075001a 0x4cc02c80df01f6 0xfc0be80a501ee 0x34e417d8ccf1982) (w 0xe1415b83568003 0x3414099822300af 0x74c02d8375102e 0x330401f810702fa)) (q (w 0x469c82fb199e 0xfc07d805680eb 0x34e41cb405782fa 0x296279868080ef) (w 0x1be432d80b1117d 0x23e206fcccf1982 0xd40be810f0416 0x1fa07bc2fb1982))) (q (q (w 0x2c41db83f50056 0x1d4006807701ee 0x333c09980fb05f6 0x34e40be803f1982) (w 0x2e3428f8d2a8057 0x34e409f80010c1e 0x16e433a407f807e 0xe403f89ed0666)) (q (w 0x2c40ac83b70056 0x3cc03b80df01ee 0x417d805706b2 0x4cc07d800d0016) (w 0xfc69c8cc1199e 0xfc07e807502fa 0x2f741058c788003 0x3ec0af800f006a)))) (q (q (q (w 0x341409780d50152 0xfc083817d0002 0x34e417d8ccf1982 0xa9c056400180ea) (w 0x172c01a83b7001e 0x1a6c09780d50152 0x402c8d051336 0x330466782fb00ea)) (q (w 0xfc0838d3902fa 0x1392000c03f0712 0x1a12006c4e302ea 0x181c0e3854b0476) (w 0x17ac1d982ef0c0a 0x19ec302400f8c92 0x198c007845f0172 0x1ed43e9830d060a))) (q (q (w 0x235431a89c514a2 0x141ed8880801f 0xae6858d2c800b 0xde41bb8ae9179d) (w 0xd4201cc17d0056 0x144c31c894f1986 0xff41db84b3007f 0x443781e502aa)) (q (w 0x23d41ac837f11ba 0x2f3c141897506e2 0x15e015837906ee 0x15c04d809d007d) (w 0x41407a8973176e 0x56c0ab8153021e 0x2f3c19680350072 0xddc1bc88f512ea))))) (q (q (q (q (w 0x21bc0be835906e2 0xac1bf88dd0002 0x2f3c1938276806b 0xd40d4817d00b6) (w 0xeac22640398056 0xcc43b80e1007f 0x23742a481050706 0x3b202bc50b06fe)) (q (w 0xdfc0048109197e 0x1dbc498400999d6 0x14640048ce700ae 0x2bc4b78cff02ce) (w 0x33ac1d38bcf050e 0xd40d4800102fa 0x18e2004c0390056 0x23d43ba80cd178e))) (q (q (w 0x2374095813310ee 0x32d43c340578602 0x2654333863d00ae 0x15343c487810e22) (w 0x1464050807b08a2 0xdfc0be8cff02ce 0xcc44b983010072 0x2f3c13e800110de)) (q (w 0xd40d48009064e 0x2f3c13e81010056 0x6a40be8009064e 0x18e2004c02b006a) (w 0xcc419387df030a 0x14641bf88dd0602 0x1b9c67f81110142 0x26443b894f019a)))) (q (q (q (w 0x23d40948131013e 0x2a440b809319fe 0x5f401a80390012 0xdfc46e800110de) (w 0x61c69840098056 0x2601580091072 0x24409818b1a61 0xe0c42a40098056)) (q (w 0x3c2004c02b0012 0x87a015c6db198a 0x2ea201ac2b50dee 0x128c16840398976) (w 0xc64389871506ca 0xb0c162868280af 0x44442c405780ae 0x16e03583dc80b3))) (q (q (w 0x1d64db847b1389 0x1de00d801d0215 0x338203dcd471299 0x1040ff407f86c2) (w 0x6944ca8c7c8127 0x26e44181210dae 0x1c345218353099d 0x10c41b7409d932a)) (q (w 0x1dac1f4801d0082 0x277c5dd86db16a6 0x359444a894b136e 0x24b444882b2813f) (w 0x741498b53136e 0x1dac26786db0082 0x24a050cbbb13be 0x214c36486b50e4e)))))) (q (q (q (q (q (w 0x235c4ef86350db6 0x24e44a894b120a 0x2a647781e111f9 0x2b623e851f1a3d) (w 0xfa418b87330b69 0x2d4c4db876b0156 0x1d6c17940ab93be 0x149422b81f9015f)) (q (w 0x26dc5218a170dda 0x2e65198b6f16a6 0x126486804916cd 0x37e05085411775) (w 0x1bb422b8b2317fd 0x26dc0658a43142e 0x351c5198b6f16a6 0x1f4442040e18786))) (q (q (w 0x77c15a86ee81db 0xa6423e88ee81e3 0x3de1ca8d3c81eb 0x1a41c740fb978e) (w 0xbb418681df0dd6 0x1a243888299178e 0x19a44e4862c81fb 0x16a45e541018b26)) (q (w 0x4160668d288207 0x1d2083c0cd0525 0x1b8c43c407584ba 0x426434887d16e2) (w 0x234a087c0cd1489 0x2364066888501c2 0x1e7206fc0df019a 0x1c9c2b940e1871a)))) (q (q (q (w 0x45646a871b0c6a 0x255c472863111f9 0x2aa095c3870253 0x9ac46a87c10c3e) (w 0x4be3c585088157 0x18c2099c2710c31 0x5ea072c51f01ca 0x8c54a41358616)) (q (w 0x1f84175869507d2 0x47451d8a1309a2 0x1c9c39784050a4e 0xd845e085050486) (w 0xd841be40238616 0x4fe2ca800e826f 0x6341fd888d120e 0x2e0c1b084f68293))) (q (q (w 0x2f620a8c86901e6 0x55643f81539706 0x31fa0abc27b045d 0x4dc46f415986c2) (w 0x236444288cd11ba 0xdc642415b919e 0x68c28c8bd30aa2 0x33409e88d282bb)) (q (w 0x57e37484c2827b 0x1e3a0acc15910fd 0x25820b1c55d0596 0x10ec281416798fa) (w 0x1d419141759356 0x12bc0908b8911f6 0x23c425d88cc830b 0x237425084de830f))))) (q (q (q (q (w 0xa64274418b812e 0x147c1f888e4832b 0x277c36d817518be 0x69663b88f482eb) (w 0xe2c0ba838b0309 0x5d65448b3314c2 0x4844c9843b13c9 0x5a44f68b3314c2)) (q (w 0x5a40ba80a701e6 0x278c185807482eb 0x24144aa8a1911ae 0x1d60ba81691a56) (w 0x238c4c0836115c9 0x236464e41759222 0x74e1b083ee8353 0x2dc06683af0831))) (q (q (w 0x234c5e0893883c3 0x79648088eb126e 0x23ec5c489af11f9 0x7fe1ef8ba883f3) (w 0x1cc40f280ab03f2 0x1d42b88a190d12 0x83e4cd88288417 0x1c8c34b835d12d1)) (q (w 0x135210fc38d056a 0x2c140308063057e 0x1bf2031c6fd0db6 0x24e41b08a19196e) (w 0x88e03a890111d6 0x12345be80b71351 0x4845318451157e 0x15dc00a820e844f)))) (q (q (q (w 0x23345c4888911e2 0x89c47388fb11fa 0x2864111820b05ea 0x32a410086a8802b) (w 0x26541b583a3149e 0x46c32587310e22 0xbdc3c487810a0a 0x1064142851f02f6)) (q (w 0x2e2447d888911e2 0x82c47388fd119a 0x4d4472417b9432 0x4843e8898112c6) (w 0x233c0728912826b 0x5ec50c8419026a 0x40200ac20b002a 0x396537844903ae))) (q (q (w 0x8a080c5fd0aa5 0x284c08084191276 0x235c4ab8bc10e5e 0x23bc48289551432) (w 0x5444a894b1256 0x5a4680401580ea 0x4060c680148047 0x34dc17e83f30895)) (q (w 0x349408084af1226 0x8c0b482fb08d6 0x1a9a00ac075002a 0x12e40254023893a) (w 0x137c6448269094a 0x257401c404b8346 0x5b400a88df1142 0x24dc65b86e280eb)))))))) (q (q (q (q (q (q (q (w 0x28646ab80751266 0xd640254075802a 0x24ac0b689508097 0x27ca03ac01500ea) (w 0x2eb4069410188c6 0x286403a801511be 0x23ec5c486e281a7 0x15c405581ff026b)) (q (w 0x34c50c8075086e 0x254432788d681a7 0x286400a80d312aa 0xe446740d3831a) (w 0x241c44689011432 0x10620bdc8e7120a 0xc3c415810f0a42 0x12bc4828a19119e))) (q (q (w 0x1f9a087c17b11ce 0x359443741ff81a6 0x7fc03280cd0002 0x2444087800110de) (w 0x3aa069c0d3120a 0xc429084ff0016 0x4d447b4005800a 0x7fe50c8015021f)) (q (w 0x237c5d681e10135 0x34c50c801512f2 0x7845d4409b83fe 0x34c0ff8a1911c6) (w 0x28641858c928417 0x26c10586e30416 0x160b480048137 0x5400281a10831)))) (q (q (q (w 0x26c50c807501a6 0x1092002c1ff0242 0x6865d480b7019a 0x1484422420b91c6) (w 0x283429842238dc6 0x146c22f80c5064a 0x2d4c4db8ba90856 0xc4c46c888511ba)) (q (w 0x1b8c090830b0622 0x1410582230832 0x7fc04d8a1900ea 0x2dc018893a800b) (w 0x255446b830b0d72 0x1d450c800511de 0x1f9a018c17b000b 0x6844674075800a))) (q (q (w 0x2414473803100ea 0xc60c68005800a 0x2b645bb826f0421 0x134203ac97d0ac2) (w 0x146c0b78069097e 0x1df422c8b3d0a9a 0x1dac17e842d0c6a 0x2404000886f13be)) (q (w 0x24344828907111a 0x26e0028031002a 0x1941d589e90e89 0x5a42b082fb1432) (w 0x26c002801501a6 0x2c428c8690802b 0x11444ec84290a9a 0x1941d5844d089e))))) (q (q (q (q (w 0x5f466082fb0fce 0x5a431a877d199e 0x14018809b002a 0x5a41c582d8800b) (w 0x114c2938550802b 0x11044f188e48063 0x2c624e83b08137 0x1bbc4a48a9f0985)) (q (w 0x74c0b88a3e81a7 0x5a42aa8cd70616 0x68600a8bcd1032 0x24b446981151271) (w 0x2f3400a85c10342 0x74e00a81f88343 0x26044b085c10229 0x2b8c10441ff91c6))) (q (q (w 0x29444ca8a130ee6 0x82e394872b0e5e 0x7f438f823d0149 0x82c3fe85ed1456) (w 0x221447283610c7e 0x227a052c57111b2 0xd220c7c1c5031e 0x2f4c0c78111188e)) (q (w 0x2dc20c885d09b6 0x2f1c5278aed03ae 0x1c9c51d89bb13f2 0x82e18582990746) (w 0xd6c38f81f50a45 0xc2c03785fb06ba 0x34a108c963115a 0x7c0fa8235056a)))) (q (q (q (w 0x26ec4fc8bc70686 0x84421f87271476 0x17042b8811d0232 0x258c456830b0532) (w 0xd240348034803f 0x7d4316870b0e36 0xd6c06180c90e3e 0x7c1f784c706ba)) (q (w 0x170445689630416 0x2a2413d806f0bf6 0xc2c1e7830b0532 0x1bc0e981ff014a) (w 0x142fd80150342 0x32dc1e78938803f 0x540e981ff003e 0x23dc50c8134802b))) (q (q (w 0x4544c0401f802a 0x25ea052c96111c6 0x17040528bad079e 0x7c00a8a1902da) (w 0xe2c08a88d2802b 0x5449689391512 0x57a00ac01f0b82 0x7e1ae835b04ca)) (q (w 0xa4a069cb890359 0x1ac2994135827a 0x14ec130826500d2 0x6b647189790343) (w 0x286430481350831 0x74e00a8561000a 0xfb421884ad0041 0x19a434a854f08ea)))))) (q (q (q (q (q (w 0x29244ca8a130822 0x1cac397863d0c92 0x15c451589970e4e 0x286465b402186c2) (w 0x111449c84190042 0x24dc475892d000a 0x286432788d28043 0x74c49b80211266)) (q (w 0x4445584015802a 0x276066809c8043 0x106c6a787bd0275 0x56002801503a7) (w 0xf4426e847502ed 0xe944268bd309da 0x233c14c89130c7e 0x6ac51741ff91ce))) (q (q (w 0x244c1d2884d038a 0x7fc532850f0916 0x233c14c8911000a 0x33405041ab91ce) (w 0x6ac105c41903ff 0x5a43f388cf0106 0x126451741ab802a 0x266c4bb826709be)) (q (w 0x1f9c46780830416 0x140b481ab0842 0x1f9c09a41ab802a 0x140d584450832) (w 0x243209ac0151202 0x240409a81ab82da 0x30d44db4135802a 0x26a45ea85468423)))) (q (q (q (w 0x106406680250222 0x286446780830a42 0x4d420d801502d2 0x332c5174025800a) (w 0xec01281cd0f7a 0x1400a81350836 0x12446658084802b 0x3ca012c561168e)) (q (w 0x14645e983e70a5a 0x63400a4083999e 0x88e1e68cfa826b 0x319c00880331521) (w 0x88c5e989cb0276 0x7ac03a42238836 0x7ae5e9813a80eb 0x1f841e2848101f9))) (q (q (w 0x19407ec0cd0fb2 0x24044ef876b0fce 0x21bc473888d0ae2 0x5409a89110002) (w 0x40be80050446 0x5417d8cc1199e 0x32c44cc422382d2 0x2d344ef802d0ed6)) (q (w 0x14bc24384750a0e 0x2ae2016c00110de 0xc6c1d68c750166 0x1a9404240b383c6) (w 0x277c3b580b300ca 0x4437817d12fa 0x11540e28d050066 0x88c09a8ccf005a))))) (q (q (q (q (w 0x5466082fb000a 0x358c3f0403382d2 0x1d4032808508ea 0x71422a8d050066) (w 0x333c0be8005005a 0x443781691982 0x238a00ac223002a 0x2a6c5ad402d820e)) (q (w 0x1bea019c567191a 0x31540fe83030432 0x260414c853b1456 0x258445488fb11c6) (w 0x1c9c02881e50bf6 0x1d650c80150c6a 0x239445689630329 0x236444289ac810b))) (q (q (w 0x2f0451587fd0e5a 0x1c9c03380850c7e 0x28cc38686350fc6 0x14403a81f90136) (w 0x286431a872703ca 0x23ea03ac0150bf6 0x25844548937035a 0xd6c0fa815e8167)) (q (w 0x278c21f862d06ba 0x257446f8bad0546 0x1c3431a87271142 0x15b454c41359466) (w 0x5b409a41958ad6 0xa6400f41ad8ae2 0x32dc46989910746 0x1c9c0d6892d1122)))) (q (q (q (w 0x4d4519870d0c6a 0x7c21f41358ae2 0x2cc09a8d56803f 0x1d60c680751432) (w 0x1062059c5190a9d 0x2cc0198b5b0d4a 0x233c4ef876b000a 0x5431a877d0fce)) (q (w 0xce03a89010356 0x21bc4ef876b01f9 0x1f9c03240b38002 0x244448080330166) (w 0x15c403a888d11ce 0x2dc51b877a8067 0x75c5c382ed17f2 0x196471803b14de))) (q (q (w 0xd7403ac2190685 0x47400d83070a66 0x1064082878b149e 0x1ad438686b700ca) (w 0x277c51986890532 0x23ec4b98a1911c6 0x159c00289611152 0x190c3104065802a)) (q (w 0x10fc4d889c50476 0x23345c489b713c6 0x392059c5711112 0x39617a80970616) (w 0x18fc10483ed0cc5 0x26dc2a7809d11ca 0x1df451985fb0ae2 0x39420c86350fa6))))))) (q (q (q (q (q (q (w 0x1cc450c80b30ace 0x542fd80650d12 0x11e426640658066 0x59c22682cf0772) (w 0x153c53a845108be 0x18d43e9877d136e 0x1e2a059c9df0ed6 0x1ad447180cd00b2)) (q (w 0x292c05940e593be 0x1cd4253858d0bda 0x1f4c0b3872709f6 0xc4440389b70c6a) (w 0x221446f86e30202 0x39431a8a33013a 0x79c20c8a19021e 0x542b3800500ca))) (q (q (w 0xfa032c18d0066 0xcc01fc9b708a2 0x1943f38065119e 0x27431282fa813b) (w 0x41204ec03302d2 0x286446783ab15fe 0x79c20c86890e22 0xcc03288e7013a)) (q (w 0x226a019c0150ace 0x1c9c089835f0826 0x13c0ae40658c6a 0x44458481d115e2) (w 0xd84515841310c6 0x1df439388191302 0x22a429d825d0c6a 0x19442d893712c2)))) (q (q (q (w 0x13c0168418809f 0x5a44f68033000a 0x24dc68388e311f6 0x266c41f402d802a) (w 0x13e17a8113029e 0x1b6c28c811103a1 0x1cc4336409d96a6 0x2f4c2a784ed0f12)) (q (w 0x114455a40b38a32 0x1dec08889a901cb 0xd84059845503a2 0x2dc027885b1302) (w 0x23ec17a849716fa 0x13e47180050076 0x33402cc0590db5 0x13c07ec4190167))) (q (q (w 0x341c016800511c6 0xb6019816913da 0x15c444480d311d5 0x13e2fd8a19005a) (w 0x22b45718a811389 0xd841ad8a131272 0x26c4c884f90476 0x15c4069c0790616)) (q (w 0xf74298410f8bf6 0x1ff424988850626 0x31406583611456 0xa4c0e48457019a) (w 0x1f4c0f2805102ce 0x2d4c4db86350e4e 0xb420c8a190ae2 0x13c08780cb802a))))) (q (q (q (q (w 0x28640168033000a 0x2fc420c404f8bf6 0x2e2437188f6821f 0x1e432780d28227) (w 0x32c327820681a7 0x142b8811301a6 0x13c50c802d0066 0x2dc038404f831a)) (q (w 0x1e424b830b16fa 0x2a240bf88068197 0x2214472809b0b46 0x26dc0b380cd119a) (w 0x1f4c065841900b2 0xb400280330c6a 0x9a065ca19009e 0x2902013c3cd08ce))) (q (q (w 0x3940e040d38922 0x2dc08882a11352 0x153c38482ea81cb 0x7442e1851903ae) (w 0x2df405b80e517e6 0x182403c84970616 0x163452540e58076 0x115439a8849094e)) (q (w 0x14644038a8b110e 0x2d4c080831108a2 0x237c31a86e3174a 0xec46688d9110a) (w 0xcc0278a190196 0x1064059802d000a 0xb450c804f01ca 0xb60c680050066)))) (q (q (q (w 0x16c36d404f8fce 0x32406182ca80b7 0x163c48940cb80b6 0x155c1e480e58196) (w 0x239c483888d0c12 0x2ccc3d388cf1216 0x40631a877d1202 0x404089c1070831)) (q (w 0x1532080c901119e 0x18d43be8519087a 0x7bc54441358fb2 0x240409a84d908aa) (w 0x21bc46782fb199e 0x5a402781010002 0xb400280150066 0x1dbc28c8b5a826b))) (q (q (w 0x1f8423a8135121a 0x1dac080800110de 0x14019890113be 0xb402788cf002a) (w 0x139405b809c8203 0xcc07e83d7092e 0x404016804f119e 0x16b433f4005800a)) (q (w 0x3c49186610e5a 0x189448689130bc6 0x11d4038830d060a 0x1ed43f1876b0fc2) (w 0xcc31a89df0fb2 0x242c4738907111a 0x5a417d8101002a 0x443780cd1222)))))) (q (q (q (q (q (w 0xb402788cf000a 0x2eb41858144800b 0xce6238a88805b 0x238a027c1211a92) (w 0x1cdc20b40719432 0x161403683eb0d76 0x12d44a586a680db 0xe2c335409d8242)) (q (w 0xc2c00f40fd8aca 0x226446d829913c6 0x18d4393896712b2 0x15200fca330e1a) (w 0x16742e240558772 0x163c50c88cd1712 0x23f447988eb0c7e 0x1df4478888911f6))) (q (q (w 0x40600286350fa6 0x1bea09ac8250d01 0x27e41ad835d03ea 0x258c4568299087e) (w 0xc4c412414f91ca 0x28ac3fe8681110a 0x18fc5e0803106c2 0x794052809b029e)) (q (w 0x1c9c2fd81011432 0x1c3431a87e30efa 0x161a052c5c11466 0x4064c0895518be) (w 0x40433581150669 0x258447d898106c2 0x3f40fc41018b82 0x53e47e87d111de)))) (q (q (q (w 0xd7402187970045 0x239421f834906b6 0x22b45d48a190136 0x1c9c4ab8ced12c6) (w 0x1adc519870d0c6a 0x22542f840238d12 0x14dc1898527047a 0x28ac3fe869d0d02)) (q (w 0x8c31f83610882 0x57631a87e30e4e 0x3240bfc4b50d4d 0xd2434b825f06b6) (w 0x2394042843f01f6 0x3462042c963115a 0x178410b80850c7e 0x3f42ea85df0136))) (q (q (w 0x4040a7815d0836 0x1f8c39385c10aca 0x1adc519870d0c6a 0x2942fd80050d12) (w 0x1404563888a810b 0x18fc46240a58076 0x23ec47b88fd11e6 0x24e462580228203)) (q (w 0x15944c0897b02da 0x45403840238202 0x23145d6407192c2 0x18fc1b086fd003e) (w 0x40401180711432 0x7e04285c1000a 0x26ac2f385a308c9 0x100c2c783810c66))))) (q (q (q (q (w 0x1c1438387010e76 0xb7c0fc40238e06 0x18ac0478023053e 0x1f4c3e187fd0886) (w 0x28cc2fd87311426 0x18fc4ef84390c6a 0x23cc55d81010d12 0x222447d88f511fa)) (q (w 0x1d84242402391e2 0x30c25586af009e 0x18ac1ad835d03ae 0x9745828a4f0c5e) (w 0xc2c21f862d139a 0x2864472809b0532 0x1cc43888b0d0f86 0x25d434485591466))) (q (q (w 0x25b44c08963115a 0x13e002801f0046 0x1c610c85e90b91 0x47435380b10e3d) (w 0xe2c47181750606 0x1e9c0fe80711512 0x110437e86b50d6e 0x277c2ac86891666)) (q (w 0x2584454896b12e6 0x8c02783610bf6 0x4d2042c005003e 0x1f8c29383110626) (w 0x18d4220869d0dfa 0xaa2047c89d06c2 0x236c46c88850886 0xc2c18883130e5a)))) (q (q (q (w 0x1f4c3f185270a4a 0x18d434e86fd011e 0x21450c863f06c2 0x7c01185fb009e) (w 0x193c472404f800a 0x2164c0897b1432 0x178c047c9c70925 0x25e43ea81018b2e)) (q (w 0x2584454896b12e6 0x4d631a87e30f6a 0x26fa0a7c39912dd 0x53c45a89670886) (w 0x1a042938525047a 0x4d431f87fd0d3a 0xd842208a2b03fa 0x1c9c3e987e3010a))) (q (q (w 0x14011804f0c6a 0x10bc5bc401f803e 0x1f3c32883390b92 0xd6c1ae86af0f62) (w 0x1722011ca330f86 0x902027c219047a 0xc8c011820103ea 0xad2042c5590dfa)) (q (w 0x1b6c5bc8019008a 0x194414e833b0672 0xd7435781c70f9e 0x4d651987c306b6) (w 0x36e2f080db073d 0x23b404382950a61 0x7c489414f8db6 0x44455884ae82bb))))))))) (q (q (q (q (q (q (q (q (w 0x12bc3138b7482eb 0x102420d8217120a 0xbf447385d50bae 0x5b448041ab93be) (w 0xce12e8032835b 0xcec28985191719 0x18fc21c862b08ea 0x7160888a330f86)) (q (w 0x1a0428c833b156d 0x726088863f0c66 0x24042c780cb1a45 0x7140e485e10356) (w 0x241c4468565023a 0x1df40ae891111ce 0x28cc3e186350fc6 0x163a0e2c005003e))) (q (q (w 0x233c07e89010282 0x10e431580890532 0x18fc4738907111a 0x28cc3e186350efa) (w 0xffc33140fd8032 0x27fc293852506ca 0x239c44686330d02 0x18d43f187d30c7e)) (q (w 0x1a414e82ca8283 0x85c4808b750b1e 0x5042f085d70356 0x71436d801901fa) (w 0x22342b287d1120a 0x57448488e7120e 0x7c31a877d1222 0x28646a840fd800a)))) (q (q (q (w 0x24440ae863f01fa 0x7e002801f11ce 0x612073c0e71a95 0x23c407388ef1432) (w 0x1400f88f311f6 0x3f650c8bde81cf 0x32404e81d913f1 0x1ae411d835b0676)) (q (w 0x22544f1830b087e 0x1c3431a87270242 0x25544a680fd1466 0x39e00280e70242) (w 0x74207ec0cd0d71 0x5c442c41419a9e 0x4440a0841902bb 0x43a073c01f01ce))) (q (q (w 0x138a087c0b7019a 0xedc4cd88231406 0x97420c8829184a 0x23344f1878b017a) (w 0x277c35a8a890716 0x1a4a0a0c6db016e 0x50447b8a191712 0x23cc47d80e7003e)) (q (w 0x9842994141800a 0x5c629d806904ca 0x624030849d0681 0x87a0c2c6db0d12) (w 0x309435841ab80c2 0x258c01c8938838b 0x13d201cc957115a 0x30940d1803913b2))))) (q (q (q (q (w 0x21740d588411036 0x30c05e825d0832 0x239404d812900ca 0x1c9c35a80b71432) (w 0x18d44ef86db0032 0x7c4c08963115a 0x1e4201cc14101ce 0xec24b80e9037e)) (q (w 0x180c42040e9855e 0x239406680bd0832 0x7c50c86db016e 0x2a2201cc03901ce) (w 0x305434a40e782ae 0x201c53c89d88283 0x1bf20abc3290d42 0x28640d1c8e30826))) (q (q (w 0x23ec1b089550242 0x1f4447741ab8072 0x1c9c5ef8bc1037f 0x61c47741c98c6a) (w 0xc4c0d441e39112 0x26c5158bc10f0a 0x170403481e306c2 0x1b6c31a87270ffa)) (q (w 0xe450c81ab0392 0x78e22881788353 0x2f44148c25076d 0x2dc00683cb119a) (w 0x21c02180d083cf 0x23b43c28315110a 0x79c1b08a2b1782 0x1b6c00c81a903ca)))) (q (q (q (w 0x286431a87270392 0x6ac00f80390992 0x47c0ed84d481a3 0x2e243c58bfd149e) (w 0x1447988ef119a 0x3142db411f803e 0x236436d88ed0f0a 0x28ac5e0831317be)) (q (w 0x286408f83610136 0x1c9c35a870d0ffa 0x106431a89df1466 0xe400f81ab01a2) (w 0x3160df80388137 0x3465ef81211791 0x642c284b111ad 0x104c0db80870086))) (q (q (w 0x98c36d88ed0f0a 0x28ac60980ef01a2 0x1ad426480c506c2 0x18d4393805113be) (w 0x14650c809b0072 0x26e47d87fd023d 0x3443c587d111ad 0x1c3402884190136)) (q (w 0x277c51987270d6a 0x14601c8a190c6a 0x26e2b7856d0d01 0x316582808b0a19) (w 0x233444485350296 0xd3413c88eb016e 0x18245f881d10ac6 0x7c02884fb000a)))))) (q (q (q (q (q (w 0x3460888a191712 0xdac0458b031a7d 0x28cc37e8b050e1a 0xe40688419019a) (w 0x23ec44488f1003e 0x2e24466800511e6 0x34636d808b9432 0x2dc05e820f1685)) (q (w 0x2334028801f01a2 0x151420c40d19432 0x2864466808b01a2 0x37406a877a8117) (w 0x317408889fb17e2 0x1945e084130ac6 0xd8437e80790c12 0x572068c6350e4e))) (q (q (w 0x304c06884190222 0x286404583610dfa 0x1400f803900a2 0xc4404385b680a3) (w 0x104c47687850db6 0x1f8c04d80510346 0x110431a86fd03fa 0xe450c808b06c2)) (q (w 0x30944eb4039803e 0x5cc05b800d801a 0x2c1c1db405199da 0x200c29a40879336) (w 0x125c00589fb1552 0x22e010878a8017 0x1eca068c0391225 0x37628f83c7029a)))) (q (q (q (w 0x34601c8c5301a1 0x1a41c580e5119d 0x223431a877d1512 0x39601c88e7120e) (w 0x28ba08fc0391202 0x29e43fd86a10516 0x576558841b0076 0x57455f89d908e5)) (q (w 0x5760b4841b0652 0x1401c801f023e 0x286409e411f81a2 0x3a4304413d9a8e) (w 0x1640668d2281d3 0x39448080e90832 0x142b1801f01a2 0x63400fc039023e))) (q (q (w 0x24240b78d468073 0x14000890110de 0x3ca068c01f0072 0x1f641dc80bb0292) (w 0x24440b482fb1212 0x2864467800110de 0xe4002801f01a2 0x1f3416e805c803f)) (q (w 0x19dc622811714d2 0x224c180835906da 0x9345b3825d0646 0x7c2d48169063a) (w 0xc744b88b668073 0xa2201cc01f0072 0x9345b38a7d04ae 0x2fac2fa8a3080bb))))) (q (q (q (q (w 0x158456c897d0ea2 0x308205dc5a9048e 0x2ec5b940d18906 0xe418e801f0b52) (w 0x69a04ac0950073 0x352c49988a112ba 0x146402540bb833e 0x1d9c05b8851105e)) (q (w 0x2ea403284d30056 0x2ec22c88eb049e 0xd3a015c19f02d2 0xe404a802b1432) (w 0xd3c22c80ba8057 0x67c544838b0156 0xae01c802b0ae2 0x67c05d84d315f1))) (q (q (w 0x13bc50c80971aae 0x12e0158039003e 0x27c0668a19012d 0xae015804b0832) (w 0x26da025c5d10329 0x9941d1402b8056 0x237c1b08766812b 0x2ee6a5897b11ee)) (q (w 0x396477817911f9 0x23aa074c7d11271 0x6844a8411798ae 0x22544a5892b11ae) (w 0x11643e8897a823f 0x24e45338bd88293 0x67c08b81491266 0x25618380948293)))) (q (q (q (w 0x1e840e381c30741 0x46c46583a9071a 0x6940f0853c8237 0x1a404a806b0236) (w 0x1cc45108a8314a2 0x1e243be87830efe 0x23dc466851f0aa2 0x23c444488fd11d6)) (q (w 0x258c0d0411b8ae2 0x24e40bc816f915a 0x46c649817912f6 0x23ba08dc1490cbe) (w 0xe4015811b023e 0x1eaa015ca19003e 0x171c07f8239043a 0x2de43d382ff00d2))) (q (q (w 0x18d42078b330efa 0xe64758abb11ea 0x2142bd8023029d 0x2ccc2ac8b0d0f4e) (w 0x24b444889311466 0x3fe00f865f125e 0x46e30d85b318c1 0x1e7a09ac5590269)) (q (w 0x2da45e18a2b0b26 0x2cfc08d414986c2 0x5ce4e988ee8237 0xd24173825d1899) (w 0x2a2414c84350a76 0x239449c8963115a 0x28cc38681210fa2 0x255a0cac6890d6e))))))) (q (q (q (q (q (q (w 0x6544a588d7022a 0x65650c85c102e6 0x202408dc27b0235 0x67e4758ccd00ce) (w 0x206a0d1c8cd0416 0x46c40880670fa2 0x278464941a5999a 0x1ee49d807a834f)) (q (w 0x10644ef86b5034e 0x3a449541a5834a 0x5a41c881a3034a 0x65400f8a190056) (w 0x258c4568170832b 0x1f4400c88e512f6 0x3a66ab80e91752 0x28640ca8d57023e))) (q (q (w 0x23bc0df8038832b 0x15a425d40398bf6 0x32c1ad87cf0ca2 0x1a467e829915ca) (w 0x10643e880ff0316 0x4845d4812f016e 0x277c17e86b50cbe 0x1a2435b8a330f86)) (q (w 0x17ec00f8b330f4e 0x24c41940ff8072 0x34bc24284ef0186 0x24e23a88d70992) (w 0x24c20c848107ed 0x32c31e84ab0ec2 0xf2402788a50c5e 0x253c29d82990ab2)))) (q (q (q (w 0x22544a5892b11ae 0x1c3401c80ff129a 0x2ccc3d38a330f86 0x12c0b84039803e) (w 0x2b941ae8447009f 0x277c17e818b19fa 0x2dc09086890d6e 0x2b92049cba90032)) (q (w 0x234c4988095026a 0x24bc49689331122 0x4bc20c87d10126 0x18d4393865f0242) (w 0x1adc4ef82fd0d6a 0xe46ab811f0d12 0xac00f8b330f4e 0x12ea01cc1951432))) (q (q (w 0x239449c8963115a 0x24e4e98ba90fa2 0xcdc04e823319c5 0xc1c18184ef194e) (w 0x28ac41983010826 0x22544ab836100fe 0x24ac03586350e4e 0x27403d8418813b)) (q (w 0x24c477892b11ae 0x355c08f80e900f7 0xac00f803900f6 0x13ac672402b9432) (w 0x32b466f4039998e 0x137a049c0390a26 0x2761a38cad1742 0xab2074c5190a21))))) (q (q (q (q (w 0x17b4515825d0602 0x1494323858c81ff 0x122c27387ee823f 0x4d627587ae825f) (w 0x2dc6a280c50db5 0xb5c04e84510602 0x23f44b88b67055a 0x23ac44480671012)) (q (w 0x23ac4668113119a 0x2cba062c01f09f6 0xd84180863d01b6 0x239464087b707a6) (w 0xc0430940db812e 0x9ec15682d7013a 0x3fc49c80671036 0xe4406d86350e4e))) (q (q (w 0x276062801f02d2 0x170406680fb0a75 0x23944b188ad1272 0x1adc22d80ff0ace) (w 0x28cc34487270e1a 0x31404e84190c6a 0x37c479409d803e 0x4bc1db40c582d2)) (q (w 0x256c08a897481f7 0x3ee09a80fa81ff 0x5a408380df11b5 0x31540eb803281bf) (w 0x24e414c81050882 0x106406280df11a6 0x274519870d01f6 0xce50c802b003e)))) (q (q (q (w 0xba44ae409d9aae 0x1062062c6350a76 0x106410380cd0142 0x13e035804e81bf) (w 0x13042348a1d0381 0x122c67484df17ae 0x44c1128b1c8227 0x17a097c0970227)) (q (w 0x144c01e8bd308de 0x126426f809901aa 0xf60b48c291386 0x1e94075816b084d) (w 0xedc24584df0a22 0xf40f9812d17a6 0x4bc62485b1009a 0xd3c03388071512))) (q (q (w 0xac469809711be 0x5a400f8a190066 0x16043bc86b8807b 0x32b426f84dd016e) (w 0x18ac317863d08ea 0x155c51987c30532 0xd8416a405f9aae 0x215c4bd8bd3031e)) (q (w 0x12c08a816e8133 0x1942e08c490132 0x8d408c80168097 0x1d9c1f283070606) (w 0x3141b08a2b18aa 0x1c9c450895d12f6 0x1ac34486b70c6a 0x2eac45640998532)))))) (q (q (q (q (q (w 0x3160da81b9113a 0x2740258099009e 0xac019803d00be 0x16340a4404b803e) (w 0x1494417830309de 0x4545ec84411456 0x224449c89330302 0x1c9c025892d11d6)) (q (w 0x7c019803d0c6a 0xf60198a1901be 0x81c6ab816d0131 0x13e2cb808e8097) (w 0x2f6422080950201 0x24e4499811500bf 0x24bc49688eb1122 0x1ed439382070096))) (q (q (w 0x2864019803d0c6a 0x48c329824a807b 0x125c5a189830b02 0x702025ccad0c12) (w 0x12c015409988da 0x12e00f803d1432 0x9ec2f98aa1039d 0x2cc2aa409d8b52)) (q (w 0x28640b48391013a 0x106400f803d0056 0x2cc10340d58096 0xac025841901aa) (w 0x2e4472404b9432 0x1e420c88d909f6 0x234c03c84190786 0x6cc07840b991b6)))) (q (q (q (w 0x3b456d40d583ee 0x1a406540df89de 0x138c2458be081d7 0x35417640ed89be) (w 0x35614c8bc70232 0x235a078ca0905e9 0x194c60641018156 0x4b629f80f08247)) (q (w 0x331c5a48cdf1395 0x412097c41b0b7a 0x1fc408641358e22 0xbac14783010c76) (w 0x2ddc01b81d705da 0x15842108aa3076e 0x1f5423a80e8806f 0xcfc19e84090c5e))) (q (q (w 0x236c579864116ca 0x166400b40e98222 0x18ac12280890592 0x1f0c58683450c5e) (w 0x2dc34486b71466 0x44406688588113 0x121429380ae821b 0xcf425583f70faa)) (q (w 0x1904452862f00e2 0x1c343f182990ab2 0x23543d38a330f86 0x252c44a8119023a) (w 0x1ed42f189c70242 0x1f444b640af8c6a 0x317c5a9416b929a 0x22435380df139a))))) (q (q (q (q (w 0x18ac24e856f0592 0x35242ac82370436 0x1f0c58687670532 0x1b6c05e80c91466) (w 0x10c11b80348113 0x1d9c6a480c3036a 0x6e40b140198032 0x10e61e857e806b)) (q (w 0x2b4c1db8a7907c5 0x61c47540df9636 0x106430488ef1112 0x58e2b188cd019a) (w 0xf2c4cd81f1010d 0x11f45ac4087876e 0x45e08b80e482df 0x80a0b8c7191451))) (q (q (w 0x11a426f41818932 0x5b443c41878932 0x14ac455418b90da 0x182420c418f8bc6) (w 0x29cc556831e832b 0x17720d1c86710ea 0x88454441a58bc2 0x6a60f48a88834f)) (q (w 0x2a220d5c2591511 0x2c5454441b984aa 0x7266148a888387 0x2a220e7ca231511) (w 0x13454441d18b62 0x7962f98a88809b 0x2a220f3c22b1511 0x50c54441e997f2)))) (q (q (q (w 0x7be1bd8a888287 0x2a22081c1031511 0x12454441338266 0x4ae0958a888093) (w 0x2a2203ec07d1511 0x67c544409d813a 0x36e06d8a88833f 0x21ba08dc11b1511)) (q (w 0x4fc43f41f18002 0x9a09fc87310be 0xa646a640279992 0x7ce2b880290ab6) (w 0x1c43968aad03a9 0x7cc2f189ff038e 0x1f8c3e184030f1a 0x28cc3d4859f0b42))) (q (q (w 0x1dbc5d3800f0c6a 0x21cc42f857110da 0x3e43e887f10f2 0x7562ab8cbd0ac1) (w 0x21fc1b0813f0df9 0x4fe69c886910ce 0x5020f9c9af10fd 0x21f4515872f1426)) (q (w 0x7c434886716e2 0x30fc17d41419a72 0x10020a0cd390282 0x8f4324859b0866) (w 0x14dc4f289c5058e 0x21c45c18361073a 0x21d443e85c10282 0x21a4433887f16e2)))))))) (q (q (q (q (q (w 0x50669c801f10f2 0x11442a58d150c2d 0x164c4d884ab0582 0x7c412e8ca917fe) (w 0x1bf41ce87d30ed6 0x504436863513be 0x21fc1b0813f10f2 0x21f443a886916e2)) (q (w 0x34e400f82df10ce 0x5d43c5413f9a16 0x351c68041419a72 0x444558809e82eb) (w 0x219c04fc78b019a 0xb7c135868913b6 0xb7c04f826a83f3 0x15602a87d8813f))) (q (q (w 0x50669c814110d1 0x80e2b785690c55 0x219a103cd0b10d1 0x6cc0bf42099a16) (w 0x5fe082878b0036 0x39435884a70b19 0x212c1b48809014a 0x2d744c883230312)) (q (w 0x239c47e88f11112 0x62631a87271a72 0x23bc231845d00d9 0x4440208ab101ca) (w 0x170417281db0db6 0x1b621b88f31112 0x15f40bb85930fd5 0x138c26f83b908ea)))) (q (q (q (w 0x1a2438882ed016e 0x6fa105ca33161a 0xb8c36d81111562 0x20a4277806d0416) (w 0x7e40c483010612 0x34e44738867007a 0x23dc479813f11fa 0xf2c595406d9a16)) (q (w 0x11d40bb863d09c6 0x2f441584ef09be 0xb7c527826b1a72 0x1a243888bc7016e) (w 0x2a620c4c299027e 0x6244808c35033a 0x11d40bb862f0aea 0x2f441584ef09be))) (q (q (w 0x18b45e3826b016e 0x1ed414c82df149e 0x1f0c34487110c6a 0x2434484813f1466) (w 0x24120bbcd391226 0x6265d486db0042 0x2f410584ef1055 0x504135818905ca)) (q (w 0x1a244ed829905be 0x34e44348909027e 0x32c1de419d8602 0x218403481790a4a) (w 0xc64808c350062 0x244c4348177033a 0x34e44468909121a 0x1d5431a877d0b82))))) (q (q (q (w 0x28cc3e1820313be 0x62034c06d0532 0xd6c06486a7096a 0x264419186b90476) (w 0xa6451987c30406 0x76c25a86da8193 0xd7410586a705ca 0x210404f889309de)) (q (w 0xc04184830301ee 0x25ec01e80950192 0x45443f88ad12da 0x1adc3e1820300d2) (w 0x1a24519872713b6 0x4fc2e08d390c6a 0x7aa034c06d0532 0x342c034406d8836))) (q (q (w 0xb1c10b81a480d3 0x21a45c18c5516b2 0x34ac23e84a90242 0x27e14c80f303e2) (w 0x24344c38409184d 0x2db2065c9df0eaa 0x178412982c70a32 0x85c08885d704a2)) (q (w 0x32c1b08c550ece 0x27c6258d010786 0x29c14c80f303e2 0x1a42b28d391a06) (w 0x699a16 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,1805962143481282566),(2,1117019714067316767),(3,131956093378672),(4,15704342561),(5,4766935775472835476250488495759474),(6,968387729607016562),(7,5030631862747538100575253481922590),(8,14161666199),(10,9150643533478849101855),(11,247603725516224686323537100806),(12,34760528289406831862956055),(15,136352328269855),(16,129207314800667),(17,33067857354168633469377840186987115144480955891746),(18,71032915284526946693070962),(19,8892384612848294764726),(20,1040418382992457758),(21,65894058092349045755609119),(22,5030631863653716082620571698274359),(24,17678366080499630028320034751217647872169650203135153545674783),(25,596749365699650902965314912287),(26,4206335084793312657414),(27,231991008258493402158758956386207166809702213739798550),(28,9187564043225978822771),(29,14698537099),(30,62266764097610463937036319),(31,8523328107235927916575),(33,108207531811626079386091558),(36,75264155603627005279338560),(37,69823067006096590573404191),(38,127008761372807),(39,33615931609011251879311252449994475152494538539040),(40,47524322946981124187220012512529612831),(41,4746653355892999837050313785360439),(42,932292955312750623),(43,34712057846536005809471313895814696332731686862872),(44,986336149297684502),(45,123615579906890551083130902),(46,75264524642100070147481744),(47,4103772698730773070650630371112739223321722912),(49,2312355644552888195229675807752209),(50,2398342472198974070813),(52,8855495627749337227319),(54,8670956116774759932038),(56,13356005718149585920045),(57,136905640968306),(58,11585037196439035723821),(59,63229100089351),(60,986406528108871734),(61,338961285112121743163747678164087055056927),(62,8892389095004894904353),(63,4611978784842451255321),(64,37782289530702285125386272),(65,300846003869108083301354254151590361710625),(66,33067857354168633469377841093755266830647962124320),(67,118211728760985),(68,19915357386487067365572766015546020157432896151578),(69,708172734943746073946409402399),(71,1010270297844469834767580037213),(73,75264524642106119004831859),(74,11806425149669825126432),(75,119309226369078),(76,616562754185024769432535253106),(77,208915598712892),(78,5050916748231563705910838045057138),(79,4766925871649440971865419948679201),(80,927789354141868054),(81,1080984320984899696),(82,71032472544651480619262010),(83,864793393640194081),(84,65893319875754499770679318),(85,539806541374907995385489899552),(86,309519769796358256334014242838),(87,318540519436469501580852173003409827553307),(88,7890565455356656166736593024065546),(89,986336150841196575),(90,1121528813870399654),(92,569518614360795155363147464736),(93,594277112177160043023171067935),(95,837769590611574838),(98,15704399907),(100,19109802535776191579278972644869013535),(104,9187564043225643221106),(105,777500097263769102872543199291),(106,51509917566327511716459643920892116998),(107,12214255646),(108,287),(109,5050916748230382704392727299538976),(110,62566523260935491010420758),(111,581901339779394358797111902322),(112,1625818158386462726),(113,35737819283481),(114,981886978717335584),(115,132506990575761),(116,284383559821217172344920345452291851139774541633863707),(117,123615579906902096089448479),(118,1040451924943102102),(120,1121523315238363336),(121,105563720482849),(122,65893319875754501448589363),(124,616566985314681457386364256408),(125,75264524637602519377887347),(126,26296534919090934823256095),(127,70726403676010058506231840),(128,539806541374907995384617287712),(129,1121528813870243985),(130,93695994163116321102151711),(131,391856601981779999),(132,74962256118053584033284126),(133,517972787932479526),(134,8080065747691082342427),(135,66195551506313385737445399),(137,75264155689210246371926131),(138,309519770349819128640803627040),(139,8855419053361531928608),(141,75264524570044674729975922),(143,20771560760823302639370857688104050722),(145,1121513417552896114),(147,47521726409786392713951341594420592646),(148,708167595791415033260014829599),(149,86446239702585431097081887),(150,9187519000082476818547),(151,75264524660127114852950131),(153,132506990543021),(154,130870463116266168224366623),(155,20771621605576233774097302412889178144),(156,64080706296940505408413841),(157,8670960626971927199878),(158,4766908536861891958603820527378463),(159,1117021915640709175),(160,5801351041031615935447170376196128),(161,8671010166568364982386),(162,74962034730069013874352183),(163,1121525514999603314),(164,53174170686215824254681170998230212640),(166,13892198475),(167,19109822904841900322993826641530314778),(168,539799891397447394934347014174),(169,539789614310495538631787413534),(170,65892286849067078220251166),(171,2620650656996872815352320560933972693421047824),(172,74960116142554318320697374),(173,39881586432819927529369380045145423904),(174,4766935775472540265294911406342175),(175,51509653890049997393332488773183012898),(176,34759015656392787813941270),(177,38884584341005147117950902971840847895),(178,1121520566727778418),(179,25234964581),(181,126458467762208),(182,7583948832),(183,563013181447528522),(184,8855419053359652667422),(185,119859250151456),(186,62266763971503078777298966),(188,68725584298016),(189,65894058092349045688500255),(191,3457004807909685036328169793717562286308327455),(192,986407080079597715),(193,2398342469450127876118),(194,18777373842372340664042409058449440785),(195,990912329042026643),(196,581894387459131773380739719190),(197,1080977170870042654),(199,14020088508102268641309),(200,12212194965348715659298),(202,8338914711901907599446),(205,108202661326179745518772275),(207,5050916747929369144492025071484959),(208,2292159897099179113822144528908319),(209,7505105642341250392962945882972190),(211,15772000427),(212,15503515783),(213,1400999),(214,927847083938414624),(215,4888642615819831966530084671832178),(216,80273610948643),(220,1450155),(221,91819019944070),(222,94018043199622),(223,981886981737234464),(224,124804368777350),(225,132506923581613),(226,7933032280940679929970),(227,14905419600110310195234),(228,129207784661131),(229,95117554827398),(230,120410416431258),(231,130872492159033435205402646),(232,136904701657257),(233,1058472920723611680),(234,916146661986501892092209881143),(238,136904768684089),(239,1324114368224616454),(240,71032915135853724371771415),(241,114907354456096),(242,132506654941329),(243,129207784562827),(244,127008761307271),(246,75264487744115471537471603),(247,75264524642104469133328499),(248,704545),(249,711635269295996958),(255,927789355685380127),(257,203417369485362),(258,1121520566324584562),(259,12885426206),(260,12482723870),(262,75262495293066586417733690),(264,1080977173152006176),(265,105563317084184),(266,41377110001513574599895724425747832977),(287,52174227224088951577941800193437548550),(294,1121528813870252205),(305,3691708065215589379378009461702673),(309,14362787926),(310,97318390186017),(314,284754017687187867269845041178),(329,47834057670678),(341,1058472916629209118),(342,1121528813870055600),(344,284755831075917288663650066470),(346,1823976541990764550),(348,1121528814071316649),(352,2765553771718734384636165637805048505731506231),(355,563009333223759931),(358,442401),(372,226506979270688),(376,297137346941367964621597106216),(378,127008090284239),(380,136903225057395),(381,105563720646689),(382,3514715),(400,9187564045425672847533),(401,35737886392352),(404,129207314809039),(407,12886081569),(426,1121528814205984976),(433,170161124172583240076370522944585802842146),(435,8855491084563197567006),(438,105565599793213),(446,20771621605576233774097302412956287008),(457,62266764097633004798017568),(463,1441187618913452064),(466,562982392370028573),(469,8523328116590299766815),(479,66527433334839),(483,37782289530698984778358806),(484,13355924648407215857675),(490,276899572657911084732245871725231149004965029429477410),(498,1414163272303001611),(507,421969577030705656456758333513648002187274),(509,1080969474289303585),(515,579393721486876025016562384936),(518,30225285546889652440727562),(521,18136064266755552825303066),(522,12175256455500821782538),(524,14362820694),(526,39881586242154793436902133908132724768),(540,63779392733266),(544,562985691509030944),(554,990912325082046578),(557,75264524642109967228846195),(560,792354167776081625900378226718),(571,1121520566325100658),(578,12470404365078758055954),(580,56831271426894235342286922207321514018),(584,120410819158130),(585,1837537374155546696),(586,1612415116274950179),(590,14351814606019314769930),(599,8043645209524696244251),(602,14351832620417824284678),(606,8486470661086244921458),(613,1044962121035858055),(617,3357573164031870754841),(619,136904701567183),(635,563012083009683516),(638,18438295717155610491609113),(640,8670956121173276205203),(650,66196141946249932333359162),(654,1121514519010951282),(660,1121523315305160857),(665,136123747942639491146247041674998074916870),(667,68727262109756),(668,1540278906819895321),(672,8486430102296889712670),(673,12765561280205473407007),(678,23623073872),(687,11806479192865622130736),(688,129208120270962),(689,15705358563),(690,15436898419),(691,15705333875),(701,1612345298024603689),(706,2877845207782699122694),(722,963870386419859479),(723,891425031574052344718489354278),(725,309515236398254127075517857826),(726,309515236398254119927551426594),(727,1121523315372531878),(733,1121523315976560841),(735,96721149956651034312310814),(745,170161124192880507379636556270046649131042),(758,11806479192865622065184),(772,8338914727845095194738),(774,5050916750045727257143868984533199),(786,16174932113),(790,11437499272096421175334),(794,413),(795,70730646814484620961644594),(806,13724918087124272185396),(808,921139219441970303187357696050),(809,136905641074802),(819,206716307144760),(832,1711436585663037500),(834,1711436585126035516),(836,432),(837,7084369466306188484638),(839,8388870173),(848,1035945575932575878),(851,14315123789751604543522),(852,2312442300355490579888528234397714),(858,3514655),(859,3547451),(860,19647221536770239666315286),(872,3318043),(876,1121530462063755417),(877,17594266632214),(880,14794739135668052885538),(882,4125806661722910743014263376384913609589063714),(888,3350823),(894,35738154893344),(895,9187577556224219463794),(904,3547447),(905,2434136759790973803798492227059736),(908,1080977170870444062),(911,277328793864097631546246447120),(922,127007821783185),(928,3318099),(931,1035908187906162790),(933,1666447868322136114),(935,111829881547431942942285874),(937,73752592536779443454320793),(938,3514703),(940,1080944184179867760),(942,8043744285425212391538),(945,132506856521809),(947,517946946456313882),(949,3514711),(951,7584055375),(963,1053922586415644778),(965,10551929453568162258970),(971,6491138615640113003696900110884896),(979,3416427),(983,1121528812863561843),(989,3948067152569081397327),(990,127007486197895),(993,3449203),(1000,8389353504),(1004,47833453879327),(1008,1540278906819895327),(1012,1585335794150318160),(1054,563012083009577008),(1065,8043645190834743615543),(1072,1585329197416046624),(1085,579425458704447166655320440862),(1091,819735405792378934),(1093,837749804301860922),(1095,8634112159971199967296),(1097,35738154827808),(1105,1049465722005741770),(1111,98967590600828),(1114,4612231017211802509372),(1116,13577366650333239771215),(1120,118211392749703),(1124,4612194960923368349713),(1130,416),(1136,131957033410766),(1142,32989308665882),(1153,7505070978810781986962331767668786),(1187,108211921663782136115421222),(1208,16174686353),(1214,129208120189042),(1218,1504246261309063238),(1219,1504264403250921542),(1221,13893189833),(1225,1558314196654440474),(1228,1058473471284658290),(1231,123616834470152191827386402),(1235,8486484160886587252763),(1240,8121122872),(1243,655392),(1249,1080993112984207494),(1251,1657386792527913033),(1256,563012083009585200),(1260,116562259992721),(1261,3547423),(1263,428),(1270,1116998271308333089),(1287,8043748803866770071667),(1292,183),(1293,616566985867709920896671506464),(1295,562985690770702365),(1301,11806479192865622130720),(1302,80273610948732),(1303,864771402066083904),(1305,420),(1306,193521630437408),(1319,11437373169657520209951),(1332,16711884953),(1337,8633787858466026315806),(1339,32040223802813787805122570),(1350,120410080493651),(1355,187),(1368,129207314800794),(1369,810742502202261534),(1373,8634112156672665083962),(1375,132505379938511),(1377,8523413693231168536710),(1379,1058466323385409671),(1380,37782916774058281973399612),(1381,1121528814071611599),(1384,129207784136843),(1387,8486466157489234174016),(1390,127008760971335),(1399,13355960682153647882282),(1401,8634112154473641828406),(1410,30790016974870),(1414,3449191),(1419,14832836808),(1422,1121523865061326963),(1429,9187577558973267247304),(1431,1121528814205984944),(1432,8117553800061971415155),(1443,1017933926604423282),(1444,129207314882767),(1445,136905573990569),(1448,1080993118353195178),(1449,753696),(1456,73752592532275843088703636),(1458,13356005721448725102666),(1461,123617277192009961460531234),(1464,9150449851754554531870),(1467,127008761258150),(1468,58830449360938),(1473,119857371389982),(1485,1121528812594897041),(1500,1121528812595183792),(1503,1058466322848080019),(1505,563013732679901244),(1507,11437499272096421175318),(1512,98967590625448),(1513,121510733349021),(1516,4612194975767178207264),(1519,8043618185727237677083),(1523,11812552870),(1526,508942496047562769),(1527,1085496168627437740),(1536,11806208974138932191257),(1539,1819518574713471015),(1542,1121530461929537689),(1543,1067467472507240593),(1554,968391028141899890),(1555,131957167767754),(1562,1080977173152145472),(1563,517973337956999210),(1569,1010267275345448851108805279782),(1572,1121523315976626377),(1573,1080993118353580239),(1575,136903694680181),(1576,1121514518809354390),(1577,981890280272166944),(1578,562985691509047338),(1580,136905372803284),(1584,1121514518138536050),(1589,11806208971389213605905),(1597,927847086958968896),(1600,1121528813870317752),(1601,9187500967539139477657),(1610,1121528812595175600),(1618,6368939089060312379133258705018920),(1619,1121515066619011186),(1620,1693419987324641335),(1622,16711885015),(1630,111829881506892948957519927),(1632,105563720712225),(1638,9187514494833447780466),(1639,105563720744993),(1646,105563317084191),(1647,9187564043225643245683),(1650,9187564043225978830963),(1651,14832836817),(1654,981886981669904411),(1658,16174686381),(1664,927847086958428193),(1665,1035933478015516705),(1669,159),(1673,1121498023584948377),(1677,1450151),(1678,12765561280206010277919),(1685,981890282486972449),(1686,1053947876525031457),(1690,7674638256168789745799),(1692,193),(1693,960749673774033640112840310822),(1699,56630687948822),(1700,517946396431958042),(1701,8855419042361449373723),(1704,579425458704555253046377447483),(1705,28723617905),(1707,1080977172749303840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x21fc67680190db5 0x28cc3e18203022a 0x14545a940198532 0x32e20d88fd158e) (w 0x32c07bc08b04d5 0x354c35a82df0197 0x23f40df88f711fa 0x314a0bbc8671aae)) (q (w 0x57669c886902ba 0x277c3be87550062 0x243448988690c6a 0x34e444689071212) (w 0x28b2018c0690b82 0x3dc01d8501158e 0xb7c43f806510ba 0x104a032c68913b6))) (q (q (w 0x10c43a40218042 0xc0c65282e10042 0x1104515809b03fa 0x312c2ab806506c2) (w 0x18d43f187270b82 0x28cc58686890d6e 0x206c0e288408043 0x614269826b016e)) (q (w 0x33b44ab81290db6 0x21fc456896312f6 0x1a244ed806905be 0x7600e857c8087) (w 0x2fb42e985850bfe 0x104c0208d4b134e 0x26c2208a33161a 0x28ac18187e306c2)))) (q (q (q (w 0x21e207bc6350e4e 0xb8414b80f702a6 0x7f41818ca5036e 0xd842208a2b0136) (w 0x170421b80210086 0x5dc01880690cbe 0x1adc31a87e30e4e 0x24e2010c13f0d12)) (q (w 0x24ba021c97b02da 0x6842c285ff003a 0x28cc58688c90ba6 0xc0c3f1809b0882) (w 0x1c9c5158413023a 0x310a00ec3610c6a 0x24cc035805b006a 0x104c08e801d12ce))) (q (q (w 0xb840db8a33161a 0xc0c652829705c6 0x11040fe86890d6e 0x1f8c04d87271456) (w 0x21b200ec3610c6a 0x10c00e8879146a 0x7631a877d0b82 0x72021c02b02e1)) (q (w 0x1a409f865f0042 0x7668581770062 0x244c61a81791209 0x342c00080de8043) (w 0x161400986a08063 0x150c23f8409008a 0x2234434851f1a3a 0x277c17e81f10002))))) (q (q (q (q (w 0x1bc69580a7086e 0x2aca022cd3905f6 0x2cac5a583b50272 0x329c0c685370c7a) (w 0x34ac534804506c2 0x29c07982fb1982 0xc409f8d39199e 0xc66858069003a)) (q (w 0x30d4022c7e90911 0x1dac3aa86350efa 0x7c468080f313be 0x1c64022405b89f6) (w 0x13ec02d81f1031a 0x1dac3aa86350efa 0x125468180f313be 0x7c45198b0d1a02))) (q (q (w 0x16e0668d46808b 0x1dba06fc1f110d2 0x37c0c683fb1706 0x34e46818d01008a) (w 0x342c018801d00d2 0x21340368c52803b 0x13bc3d78913074a 0x2dc05e88c11056)) (q (w 0x504434826b0312 0x1a244ed801d05be 0x34e44738299027e 0x145434240319a16) (w 0x9ac0528ac706da 0x23f42ea85e10116 0x1f8c16f8d390836 0x5cc34489db0c6a)))) (q (q (q (w 0x192022c56510ce 0x80c2e08019022a 0x1a651987c30532 0xc66858031008a) (w 0xb7c34489db0195 0x342c47e81bf10ce 0x2dc0068840808b 0x255c36d826b09a6)) (q (w 0x21fc0328ced0256 0x34e434489db1226 0x15440f400d85be 0x325428e812304d6) (w 0x1104515825d0602 0x1c9c006815d00fe 0xb7c09f801d0c6a 0x3e2006c0450062))) (q (q (w 0x32b46308abf010e 0x32018cd390a3a 0x1834194400d9a16 0x2d242ea87af076e) (w 0x4ca022c5650836 0x2efc26f40558bea 0x2b1c24585df037a 0x2412032c03b0836)) (q (w 0x1784564406d815a 0x21e2ef85d70812 0x1b643480cd00d9 0x2a2052c217010d) (w 0xb7c13588290182 0x2b668581ae8153 0x29a40918c590ced 0x1d7422880548183)))))) (q (q (q (q (q (w 0x30418083330102 0xcba02aca69194e 0x27c05340818c4a 0x23f40b788ee8197) (w 0x34e4040800c81ef 0xcc433400d803a 0x21a2019cd3911ce 0x21fa040c901020e)) (q (w 0x20408a8939020e 0x80c07d826b01f3 0x170416f8a330f86 0x4fc69c80330532) (w 0x21a207dc01d001a 0x2612091c1f10fb2 0x178420482c70a96 0x315410b85d70bbe))) (q (q (w 0x277c07987550246 0x29c68083c30532 0x34e407d81f11a06 0x21a207dc565001a) (w 0x64095cd3902f6 0x7407d85c10066 0x34e407d80cb001a 0x45448040cb8aca)) (q (w 0x28cc3e182031272 0x342c06540fb8532 0x19c08d880a8197 0x21a4040826b199a) (w 0xb7c0068d391202 0x4fc00e80cb1a16 0x67c09e826a80cf 0x342c47988eb10ce)))) (q (q (q (w 0x4ce18080c08237 0x24e403f8a2b105e 0x7431a8727001a 0x12f404c4139827e) (w 0x22ba005c6090016 0x30418083331456 0x25b204cc1470386 0x66a02dc87f00b6)) (q (w 0x41c65288750a82 0x28ac04d83070606 0x155c02d83610882 0x1704005826b0132) (w 0x1adc31a87e30e4e 0x4e45198b0d0d12 0xb7c033800d0236 0x32c09f801d1a16))) (q (q (w 0x110407188408017 0xc2427e8c008133 0x18d4393887f1082 0xd41708d3a81c7) (w 0x329408e8119096a 0xc1c181841300d6 0x20dc4108835103e 0x38c03f83611456)) (q (w 0x197c2e0800b0132 0x1adc31a87270bf6 0x4e45198b0d0d12 0xb7c033800d0236) (w 0x32c09f801d1a16 0x21fc3e888708017 0x34e400580670056 0x1b3a005cd0b001a))))) (q (q (q (q (w 0x31c06781250006 0x1adc58288ed07ca 0x70c55940038d12 0x320a01acd0b028e) (w 0x164c30a80c10bea 0x1f401a85570af2 0x37c4b88d0b031a 0x34041e18a33161a)) (q (w 0x7c468182fb1982 0x34e40658d0b0016 0x2e006813f003a 0xd6c0fa81b302bd) (w 0x1bf4191862d06ba 0x1f0c10186890e22 0x7ca006c2991466 0x5416f887d0d16))) (q (q (w 0x766858d390016 0x34e400a8d0b0555 0x10e200ac01d0016 0x28cc3e1862b01ea) (w 0xd60ff8866803b 0x3445683070dc9 0xd0c040811506ba 0x34e401a82990406)) (q (w 0x197c00585710b82 0x28cc3e186890d6e 0x261c1c94067802a 0x2d84180800717a6) (w 0x3b433989c30122 0x19c1358cad009a 0x72462582df1a72 0x1d5400583b70772)))) (q (q (q (w 0x2b0a003c01513be 0x417d8cc11a6a 0xedc32c800702fa 0x16445bb82bb11c2) (w 0x6e42048bd10b16 0x175468581d10356 0x312c5a885f9042e 0x1e00580151a72)) (q (w 0x24c0c38ad10375 0x116c0178039195a 0x16a405a812f0b12 0x1e0058015000e) (w 0x352431781111519 0xbe51987c30532 0x34e4473803d10cd 0x219c053808a8073))) (q (q (w 0xbc685804d9a72 0x276c20d85db042e 0x29c01a402f8d12 0x34e407c40359a72) (w 0xd414c82030b82 0x44a033ca330f86 0x320c339406b995a 0x18ac534863d0a52)) (q (w 0xd403382991982 0x155c69c802f1a16 0x1c035826b0bf2 0x28cc3e182df0016) (w 0x25c4238402f802a 0xd61aa8b2f05f2 0x19e69c80a70071 0x1f666f8ce50a1d))))))) (q (q (q (q (q (q (w 0x339c0f2805d0b5d 0x173c03e8b31162e 0xbc035812f006a 0x1c00580151a72) (w 0xbe6858038800f 0x276c2e080190281 0xe668580358d12 0x34aa02ecd0b013d)) (q (w 0xe402e81d51a16 0x28cc3e1800b1a72 0x18f445186748073 0x155c5348d13003a) (w 0x14e42ea85db1052 0x23bc07b847d0812 0x1c4ef876b0072 0x2c26b826b0bf2))) (q (q (w 0x244a00ec2df002a 0x342c053403980da 0x34e400c802080bb 0x1c68581170b82) (w 0x342c0334021803a 0x27c0ea8d2a80d7 0x28cc3e18d0b03e2 0x1ac003800b1a72)) (q (w 0x2a00ec01d0042 0x25ea010c015025a 0x1f0c101811505d2 0xa6431a8a3301f6) (w 0x3204294820c80db 0x135c00380a914d2 0x1f60058015003a 0x135c13580070069)))) (q (q (q (w 0x1f416f800b002a 0x34e4081832f1a16 0xd600a801d0016 0x12203ecd0b00ce) (w 0x244c4828c7b03c6 0x2c2e08d390032 0x742fd8007002a 0x2c72003c07d006a)) (q (w 0x662d481ef042a 0x1a024c51f1435 0x29a400c40079a16 0x1c6858cc1199e) (w 0x2c00e8d39006a 0x4c44264007802a 0x81c14c8ab1074a 0x72c69c88e71226))) (q (q (w 0x2c003841b0f7a 0x36402640198076 0x4c40c1885c803b 0xb1c43f8ab1019a) (w 0x146400c801d0532 0x342c0e5813b04d6 0x176c3de85e109ae 0x2c16f803b0836)) (q (w 0x6600381a7002a 0x342c01c401d8042 0x34e4473801d04d6 0x2aa00ec01905be) (w 0x15c416f88ef09ae 0x6421b80150016 0x84034801c8043 0x1704036401d9a16))))) (q (q (q (q (w 0x34e400e802f0422 0xbe414084708043 0x84017c24d0642 0x1c0058015003a) (w 0x15c3788492803b 0xf141dd81f703be 0x48c0778105149e 0x7c46858cc110d2)) (q (w 0xa644898907111a 0x1a2438886350fc6 0x30d431a877d0fd2 0x34e447389131202) (w 0x7c400a865f0ae2 0x8600c800b003a 0x11c181830714ed 0xd8462a88ed0006))) (q (q (w 0x342c079885f10e6 0x64c27d81f10b82 0x840358299031a 0x7400382331a72) (w 0x5400c802f0032 0x4d200cc0070016 0x34745f3877703ae 0x147c23e826d10d2)) (q (w 0x239c48989051a16 0x6400e81f11a72 0x172010c007034e 0x774158402f9a72) (w 0x75c04385570b06 0x11f41b08a6917ce 0x34ac079826d1706 0x84c0c681a703e2)))) (q (q (q (w 0x840178d0b032e 0x1c00a800b1a72 0x2412003c019003a 0x1bfa00cc91301ba) (w 0x8141db401d80e6 0x16ec0f481e71386 0x1c00a80218ac2 0x12c47340358016)) (q (w 0xa4c13540399a72 0x30d41e389050286 0x12a023c9131202 0xa401a804d9a72) (w 0x11c00580070b82 0xa40f080350072 0xb7c00580070b82 0x309a01acd0b1a72))) (q (q (w 0x5f42b08025006e 0xa40f08cc105f6 0x8434487110b82 0xb7c00580070002) (w 0x9600a80351a72 0x94695851f0edd 0x8468080f3121a 0x2c69c8015006a)) (q (w 0x1704014818d000e 0x342c01a800b000e 0xedc1fa80d0804b 0x1bfc4cc865312fa) (w 0x1c2b080250b52 0x1e16f800b002a 0xb7c69c801f0211 0x4465684dc8017)))))) (q (q (q (q (q (w 0x61a008c8c107b2 0x10244c58cad03da 0x23dc44588fd16ca 0x23543d38abb11ea) (w 0x56008803b000e 0x1c23a849900a5 0x6c402f8786804b 0x28bc51687470eb2)) (q (w 0xa631a87b50e4e 0x213420481310a2d 0x242c44783a516ca 0x60201ac913040e) (w 0x13c41b403789de 0x178c03f8441058e 0x1c9c07f809501c6 0xa6410186350f6a))) (q (q (w 0xd40628a330f86 0x9401480a3006e 0x4400a82990406 0x1e9c51987c31a72) (w 0xec005800711aa 0x73c181840c8023 0x2de42e382170bca 0x44402081cd0812)) (q (w 0x219c04a80cd0f16 0x2aec47a88e711ee 0x18d43938d3911e2 0x23543d3868913b6) (w 0xb7c008826b000e 0x223c3a58034802b 0x102410c8aee804b 0x6c350853301aa)))) (q (q (q (w 0x3343c58105023a 0x1e9c344871113b6 0x80c16f826b11aa 0xd651987c30532) (w 0x191c03889c70b59 0x21ec43f836717b2 0xd401bc87514e6 0x31401280ff012a)) (q (w 0x1ed439380290146 0xec46a87a70c6a 0x28cc3e182990406 0x191c0fb86a6804b) (w 0x1e2c0828a4f096a 0x242c4478d5100e2 0xb7c4468913040e 0x1e9c344871113b6))) (q (q (w 0x1f0c14c820311aa 0x1c432840299466 0xc0c3e485330ab2 0x293c25a811d01aa) (w 0x1c444ed80cd0f16 0x80c46a87a70d12 0xe651987c30532 0x1c9c0628095006e)) (q (w 0x23543d386350f6a 0x28cc3e182990406 0x1e5c01c403781fe 0x25ec43c841d18aa) (w 0x3fc01b88a112ce 0x1c4431a87270052 0x92014c2990d12 0x9ac00a80290026))))) (q (q (q (q (w 0x1c16f8d390022 0x2182008c00b0cbe 0x242c2f180eb011e 0x244c486890110d2) (w 0x1ed43be888d1212 0x34e401e40158c6a 0x80c00a80258316 0x34e400880670532)) (q (w 0x460038a330f86 0x23f4072814d16c9 0x1e9c55d88f511ee 0xa6008800711aa) (w 0x12bc48580891205 0x34e44468909121a 0x1c51987c305be 0x2bc67640398532))) (q (q (w 0x1c06282df0112 0x4c01b404182d6 0x254020826b006a 0xe407f80bb018a) (w 0x18d439382df1a72 0x44005865f000e 0x55443c40138052 0x34e4014801310d2)) (q (w 0x10c09540138022 0x4669c80110026 0xfdc389811d02c1 0x41452781b303ee) (w 0x7c43448711019a 0x28cc3e182990406 0xd8c1cd80028027 0x21a443c885f06c2)))) (q (q (q (w 0x18fc03886470026 0x18ac65e88d50f4e 0x156431784810406 0x7c414c8a330f86) (w 0x33040a580ef01e6 0x34b4681802f199e 0x342c0038d390022 0x21fc1b084608023)) (q (w 0x7ec0ed80168053 0x191c08585790902 0x2b5c03883c90c5e 0x2404485888f1aa2) (w 0xb7c44689091226 0x80c46a87a7161a 0x5e51987c30532 0x1e2c08e801b01a9))) (q (q (w 0x240200dc105019a 0x342c5b84035946a 0x3416f8d39000a 0x312407840058ae2) (w 0xb7c01f8066806f 0xd201cc01110ce 0x243431a877d01e2 0x7c00d826b1892)) (q (w 0x159c16f8d3910d2 0x1c444ed80110ae2 0xd600380390d12 0x1a0439a863d1819) (w 0x207c43c83610bc6 0x9ac00d887f0052 0xb7c69c8025006e 0x18d43f187270ace)))))))) (q (q (q (q (q (q (q (w 0x3fc344871113b6 0x341848301000e 0xe401a80050ae2 0x48a002cd0b0022) (w 0x21a408281d715ba 0x1c440f885671a72 0x51200dc0070d12 0x1c00483fb116a)) (q (w 0x14079802f06c2 0x13ec0a840259a72 0xd8c1cd8a4f0006 0x1c440f88bc30c8e) (w 0x28cc3e182030d12 0x6d41b08ccf0296 0xfec14c80f318aa 0x2400d80250cbe))) (q (q (w 0xbc00880071a72 0xfea002cd0b000a 0x7c10440119a16 0x117c4db40259a72) (w 0x197c1be8b530b56 0x239c4788889004a 0x18d439380951a72 0x23f469c88e7000a)) (q (w 0xbc00388f511ee 0x21f42ca83be804b 0x7c685886910ea 0x342c43c40299a72) (w 0x34e4014801f006b 0x34e400f82068053 0x2e685800a806f 0xbd201cc2df007d)))) (q (q (q (w 0x342c43f404189de 0x20c06987348087 0x3cc0a882fb06c2 0x18f468586890d6e) (w 0x1f4c00481670cce 0x31416f802d0c6a 0x2c0148037028a 0x140128d39003e)) (q (w 0x34e40058011000e 0xb4685800e805b 0x34e400f80250052 0x1824629400b8016) (w 0x43400c400f9a72 0x3c13580cd0f16 0x9416f8169002a 0x158c4898907000a))) (q (q (w 0x34e4003868913b6 0x5469c8206802b 0x34e448681ad0072 0x276200acd39040e) (w 0x1c2b1844d08ee 0x11d456b8d3905f6 0x5a43ec87e10772 0x1dac0f8800b000a)) (q (w 0x34e400a800113be 0x1d4a00ccd39040e 0x194c29784f10922 0xeac22740298e6a) (w 0x34ac25789930812 0xbf400580050052 0x1f8c0c7884d13be 0x242c01282df0c6a))))) (q (q (q (q (w 0x644868913000e 0x34e40b482fb19ba 0x149c1784019802a 0x1fa410087d90a9a) (w 0x240461a883d1172 0x2434005865f0032 0x1df40f889131216 0x1c00a86350f6a)) (q (w 0x5669c82071a72 0x1416f860900a1 0x38c34489db0ac6 0x1c012801502d2) (w 0x33402c81288033 0x276c16f801904d6 0x16c13540198d12 0x6401589390c12))) (q (q (w 0x5400282df1a72 0x660b480070ac6 0x25940ed83c10af9 0x29dc11f84070bfe) (w 0x9842e981370a4a 0x1a2435b80c517b2 0x26c2208a33161a 0xc1c18187e306c2)) (q (w 0xa631a87271456 0xa46a580b30329 0xd845158413023a 0x9400282df0032) (w 0x158c00a800b0cbe 0x6600386350e4e 0xb844a3402d8086 0xf942ff878f12ca)))) (q (q (q (w 0xa42e9899f026e 0x2c3434486b7018a 0xd8404d84411466 0x1c9c51583030fc6) (w 0x5401680350c6a 0x14012800b0cbe 0x12a00cc019000e 0xb7c69c8029807e)) (q (w 0xb602180150032 0x3142e98601136d 0x1f8c04d84410cbe 0x352a01cc3610c6a) (w 0xd8437e84130166 0x9ac01a8015004a 0xe441d82df0082 0x641b086fd0606))) (q (q (w 0xb403f80050016 0xfe0038025002a 0xe401f804d0069 0x1c00286fd0606) (w 0xb41b080190016 0x3ca00cc015004a 0xa44001402d9a16 0x147c4e8839b0ba6)) (q (w 0x3142f184f70a96 0xd8404d8193031a 0x440f886350fc6 0x197c00a8009005a) (w 0x34e400280250016 0x219a002c019000e 0x34e447382df0052 0x234092400b9a16)))))) (q (q (q (q (q (w 0x76404280c88023 0x1c44316800d0366 0x80c46a87a70d12 0x5651987c30532) (w 0x1564011807507a9 0x1e9c58686890d6e 0x1f0c14c820311aa 0x68a00cc3071466)) (q (w 0x1f0c69c801f1a16 0x2c12011c0071466 0x76c15a849d0536 0x71c35387a30b4e) (w 0xe7c1b4836b16d6 0x28cc58686350e4e 0xfdc12f8a1e804b 0x3342408077024e))) (q (q (w 0x18f436c826b0e9e 0x276c16f862b0c5e 0x28cc3e186890e22 0x1dc070402980c2) (w 0xa414d82e10b4e 0x9418083091052 0x18944048c6b00c2 0x1c9c2fd88670066)) (q (w 0x197c5198b0d0c6a 0x23c444480050046 0x2aec69c88e711ea 0x342c47e88f3000e) (w 0x9ac628882a804b 0x2f1c52780b7017a 0x1212014c29905be 0x134c3a086db0232)))) (q (q (q (w 0x1c4c0bf81c7017a 0x18bc23a80290af6 0x21a4322864700e2 0x18dc484888f1226) (w 0x1c444ed888d1216 0x23543d38b0d0d12 0x1f0c14c82030cbe 0x5443f40299466)) (q (w 0x5631a87271456 0x66456801912d9 0x1f4434780110c5d 0x1b44058887514e6) (w 0x8d40e386a70e3e 0x31543b383e5036a 0xc1c00c83610882 0xa407f80150606))) (q (q (w 0x1a2435b89db0bf6 0x1f0c14c82030cbe 0x34e40128d0b1466 0x460118007000a) (w 0x1b440924015805e 0xc0858767180e 0xf241e183610026 0x18fc3238481092a)) (q (w 0x18ac3178d01002e 0x52c31280ef00e2 0xbec66085590e9e 0x342c0798d03199e) (w 0x7c400080051a72 0x1f0c58680110012 0x1c46a87a71466 0x6fa001c0150532))))) (q (q (q (q (w 0xb7c527826b0c12 0xc34487110ac6 0x1aa2008c8fd000e 0x1c9c63580630186) (w 0x58c17540138c6a 0x202438f862503b2 0xda41b580110026 0x17ec16f839f0646)) (q (w 0x1c4431a87270006 0x23c444480070d12 0x34e447e88f311ce 0x14943264011800a) (w 0x17843e586850d02 0x97412f86190dc2 0x197c31a87e31126 0x5667a8bb88027))) (q (q (w 0x239c18480c11051 0x1400180110602 0x461048d39003e 0x44400bcb471595) (w 0x2043e8878b120a 0x21a400f800f04d6 0x1416f8d391226 0x1a244ed80030ac6)) (q (w 0x7c0ac400f800e 0x22ba00cc2df1a72 0x1ec55f8ca7002a 0xae43048c2509de) (w 0x1ae412e826b016e 0x158c16f832301fa 0x140088003000e 0xc0608004802b)))) (q (q (q (w 0x6407180150602 0x4a00ac011001e 0x1ffc4298b47157e 0x26c31280c11042) (w 0xc0c18086350fc6 0x2841354013860e 0x4c0158609021e 0x142b182df1a72)) (q (w 0x484088807f0006 0x1c9c51583610826 0x5400880070c6a 0x4e008800f0032) (w 0x1fc5158133103d 0x3c00c801310fe 0x4431a87270006 0x5d2007cd0b000a))) (q (q (w 0xbec4348625019a 0x3c685890903e2 0x3a008c0051a72 0x152c1634013805e) (w 0x192438f82c10bd2 0x340410089b10c96 0x18940378ca90abe 0x27b45b8885f10e6)) (q (w 0xb7c17d80f31a06 0x18d43e987270bf6 0x14685800903e2 0x7c008800f000e) (w 0x17da008c0131a72 0xbec0b280e71736 0x186460785f68027 0x4c69587bb08a2))))))) (q (q (q (q (q (w 0x340c31289711a02 0x7c40be856305f6 0x1469c8d0b0012 0x4400780070006) (w 0x7c00c88668007 0x2601b8d0b1a72 0x192c38f823317dd 0x32a42c982010cce)) (q (w 0x18d43e985fb0332 0x21cc43f85bf04ba 0xb7c5b8887d10be 0x18d43938d39003e) (w 0xdc0048007000a 0x1d8c4db40099a16 0x1400180090b52 0x342c00d400f800e))) (q (q (w 0x3c69c88e70006 0xcbc081809c8023 0x3c00080110027 0xc00282df1a72) (w 0x2c00140118012 0xc0468d82ac8017 0x442b8800b001a 0x140038567016a)) (q (w 0xbea005c0090006 0x4685845b0206 0x1c69c85670016 0x1e00280090006) (w 0x1c00780010025 0x1400182df1a72 0x6a426540018012 0x7040dd80b48007)))) (q (q (q (w 0xec0138bd308aa 0x2192001c5a90006 0x34e400f80011432 0x147c5ec40059a16) (w 0x233446f88e511ae 0x1e0008d39119e 0x2650c85651896 0xd84074857b029d)) (q (w 0x21944728007017e 0x23644428d39119e 0x1f8c57988dd11be 0x446688db0c6a) (w 0x1e9c51987c3161a 0x2864685800911aa 0x1e420d81568013 0x233c00480071192))) (q (q (w 0x219446f88cd1a72 0x197c0ad800111ca 0x34e44728009000a 0x1e6858a190002) (w 0x2f640a4811f1785 0x1c9c47283610882 0x22140e988dd0c6a 0x40404b88df11b2)) (q (w 0x233c466809705ea 0x1421b80011a72 0x2650c80070ae2 0x34e432f815b11c9) (w 0x1400380090042 0xb32002ca190002 0xb3400240078002 0x123c44340058002))))) (q (q (q (q (w 0x37405b8a0f09be 0x2604b806511ae 0x11f428f80a504e9 0x106402288d717be) (w 0x233447283610012 0xedc2b281e7119e 0x7c00080970f5e 0x443280051a72)) (q (w 0x1542d280dc8013 0x2401880ad11ae 0x7c47288cd119e 0x40028d3910ca) (w 0x16ec00e40099a16 0x233c00280db0ac2 0x2400088cd1a72 0x2e00f80d68013))) (q (q (w 0x260008d390012 0x179c20a82950321 0x1c461b85cd0686 0xcfc627862a801b) (w 0xc040fe8121001a 0x1e9c2f6836104c6 0x239405f86b70f86 0x28cc46a80610e4e)) (q (w 0x25c57986350d12 0x236444288cd119e 0x7c00088db11ba 0x5c5ef400d9a72) (w 0x3447282630222 0x10dc00f8625100e 0x233469c88cf000a 0x24000856311ba)))) (q (q (w 0x2a006c00101ae 0x34e4467800501b6 0x2e0068001119a 0x235c29580031091) (w 0x1447280491436 0x3400488cd119e 0x4432801f0016 0xb3450c8d0b1a72)) (q (w 0xf443240038002 0xc0008d39119e 0x12c05c40059432 0x34e446788650056) (w 0x1450c80030002 0x54b80071a16 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h23 h44 h48 h55 h59 h61 h95 h97 h102 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3897,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z983 18),(R u98 Z1839 98),Z2875⟩,⟨⟨Z406,(R Z3981 u23 23),Z406,Z406⟩,Z1224,Z2080,(R Z3199 u61 61)⟩,⟨⟨Z605,Z4067,Z605,Z605⟩,Z1394,(R Z2299 u61 61),Z3553⟩,⟨⟨Z780,(R Z4167 u126 126),Z780,Z780⟩,(R u127 (R u95 Z1588 95) 127),Z2623,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3920,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1053,Z1898,Z2920⟩,⟨⟨(R u65 Z450 65),Z4009,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1259,(R Z2112 u97 97),Z3318⟩,⟨⟨Z634,Z4095,Z634,Z634⟩,Z1428,(R u48 Z2333 48),Z3596⟩,⟨Z808,(R Z1630 u31 31),Z2665,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3939 u126 126),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1103 82),(R Z1979 u55 55),Z2968⟩,⟨⟨Z522,(R Z4028 u23 23),Z522,Z522⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z3417⟩,⟨⟨Z664,Z4119,Z664,Z664⟩,(R Z1468 u31 31),(R u63 Z2396 63),Z3642⟩,⟨(R u82 (R u65 Z866 65) 82),Z1756,Z2700,Z3835⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3962,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1197,(R u48 Z2029 48),Z3086⟩,⟨⟨Z551,Z4047,Z551,Z551⟩,Z1343,(R Z2220 u123 123),Z3491⟩,⟨⟨Z720,Z4149,Z720,Z720⟩,Z1504,Z2525,Z3706⟩,⟨Z950,(R Z1795 u97 97),Z2753,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),Z1852,(R Z2883 u55 55)⟩,⟨⟨(R u1 Z421 1),Z3985,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1229,Z2089,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z614,Z4073,Z614,Z614⟩,Z1400,Z2309,Z3572⟩,⟨Z785,(R u127 (R u95 Z1595 95) 127),(R (R Z2641 u119 119) u123 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,(R (R Z1903 u97 97) u102 102),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z486,Z4013,Z486,Z486⟩,Z1268,(R u34 Z2122 34),Z3324⟩,⟨⟨Z645,Z4103,Z645,Z645⟩,Z1433,(R u48 Z2344 48),Z3615⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),Z2678,Z3806⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3944,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1113 82),(R (R Z2007 u71 71) u119 119),Z2977⟩,⟨⟨Z529,(R Z4032 u23 23),Z529,Z529⟩,(R u18 Z1306 18),Z2170,Z3437⟩,⟨⟨Z670,(R Z4123 u126 126),Z670,Z670⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2402 63),Z3661⟩,⟨(R u82 Z901 82),Z1769,(R (R Z2722 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3966,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1203 u23 23),Z2044,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z558,Z4051,Z558,Z558⟩,(R (R Z1364 u31 31) u59 59),Z2253,Z3498⟩,⟨⟨Z724,Z4155,Z724,Z724⟩,Z1513,(R u34 (R u18 Z2551 18) 34),Z3721⟩,⟨Z962,(R u34 Z1800 34),Z2762,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3908,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1011 82),Z1867,Z2904⟩,⟨⟨(R u65 Z434 65),Z3993,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1236,Z2096,(R u63 Z3268 63)⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,Z1407,(R Z2324 u111 111),Z3579⟩,⟨(R u48 Z792 48),(R u95 Z1600 95),(R (R Z2646 u119 119) u123 123),Z3784⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3929,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1074,(R u34 Z1916 34),Z2946⟩,⟨⟨Z498,(R Z4017 u23 23),Z498,Z498⟩,Z1280,(R u34 Z2137 34),Z3333⟩,⟨⟨Z651,Z4109,Z651,Z651⟩,Z1439,(R (R (R Z2376 u102 102) u112 112) u126 126),Z3619⟩,⟨Z830,(R u34 Z1719 34),Z2682,Z3817⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3949,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),Z2011,Z2991⟩,⟨⟨Z536,Z4036,Z536,Z536⟩,(R u82 Z1323 82),(R (R Z2195 u44 44) u59 59),Z3447⟩,⟨⟨Z702,Z4129,Z702,Z702⟩,(R u95 Z1485 95),(R u48 Z2459 48),Z3680⟩,⟨(R u82 Z907 82),Z1780,Z2733,Z3854⟩⟩,⟨⟨⟨Z395,Z3971,Z395,Z395⟩,Z1212,(R (R Z2059 u102 102) u112 112),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z571,Z4057,Z571,Z571⟩,Z1369,Z2265,Z3506⟩,⟨⟨(R u7 Z735 7),Z4159,(R u7 Z735 7),(R u7 Z735 7)⟩,Z1529,Z2594,Z3735⟩,⟨Z969,(R u34 Z1815 34),Z2776,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,Z1877,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4005,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1248,Z2103,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z630,Z4083,Z630,Z630⟩,Z1420,Z2329,Z3589⟩,⟨(R u48 Z797 48),Z1620,Z2654,Z3791⟩⟩,⟨⟨⟨Z186,Z3935,Z186,Z186⟩,(R u18 Z1083 18),Z1959,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z513,(R Z4022 u23 23),Z513,Z513⟩,Z1286,(R u98 Z2152 98),Z3341⟩,⟨⟨Z657,(R Z4113 u126 126),Z657,Z657⟩,Z1452,(R u63 (R u48 Z2388 48) 63),Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z2693,Z3829⟩⟩,⟨⟨⟨Z275,Z3958,Z275,Z275⟩,(R u95 Z1166 95),(R u48 Z2019 48),Z3007⟩,⟨⟨Z544,Z4042,Z544,Z544⟩,(R u82 Z1331 82),Z2205,Z3465⟩,⟨⟨Z716,Z4141,Z716,Z716⟩,Z1500,Z2499,Z3692⟩,⟨Z926,Z1790,(R Z2749 u119 119),Z3861⟩⟩,⟨⟨⟨(R Z402 u71 71),Z3977,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1217,Z2067,(R Z3123 u128 128)⟩,⟨⟨Z594,Z4062,Z594,Z594⟩,Z1375,(R Z2274 u112 112),Z3525⟩,⟨⟨(R u95 Z762 95),Z4163,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1540,(R (R Z2615 u55 55) u59 59),Z3745⟩,⟨(R u18 Z973 18),(R u98 Z1828 98),(R (R (R Z2805 u102 102) u114 114) u126 126),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3899,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z985 18),(R u98 Z1840 98),Z2878⟩,⟨⟨(R u1 Z411 1),(R Z3982 u23 23),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,Z2083,(R Z3200 u61 61)⟩,⟨⟨Z607,Z4068,Z607,Z607⟩,Z1395,(R Z2300 u61 61),Z3559⟩,⟨(R u48 Z781 48),(R u127 (R u95 Z1589 95) 127),Z2624,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3921,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1057,(R (R Z1899 u97 97) u102 102),Z2921⟩,⟨⟨(R u65 Z452 65),Z4010,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1260,(R Z2114 u97 97),Z3319⟩,⟨⟨Z637,Z4097,Z637,Z637⟩,Z1429,Z2339,Z3601⟩,⟨Z814,(R Z1631 u31 31),Z2670,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3940,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1107 82),Z1985,Z2969⟩,⟨⟨Z524,(R Z4029 u23 23),Z524,Z524⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3424⟩,⟨⟨Z665,Z4120,Z665,Z665⟩,(R (R Z1469 u31 31) u61 61),(R u63 Z2398 63),Z3644⟩,⟨(R u18 Z890 18),Z1763,Z2706,Z3837⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3963 u23 23),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1199,(R u48 Z2031 48),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z554,Z4048,Z554,Z554⟩,Z1344,(R (R Z2221 u111 111) u123 123),Z3493⟩,⟨⟨Z721,(R Z4151 u126 126),Z721,Z721⟩,Z1507,(R (R Z2537 u97 97) u114 114),Z3716⟩,⟨Z952,(R Z1796 u97 97),Z2755,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3903,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),Z1854,(R Z2884 u55 55)⟩,⟨⟨(R u1 Z423 1),Z3986,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1230,Z2091,(R u63 Z3265 63)⟩,⟨⟨Z615,Z4074,Z615,Z615⟩,Z1401,Z2311,Z3574⟩,⟨(R u48 Z786 48),(R u127 (R u95 Z1597 95) 127),(R (R Z2642 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3925,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z488,Z4014,Z488,Z488⟩,Z1271,(R u34 Z2125 34),Z3325⟩,⟨⟨Z646,Z4104,Z646,Z646⟩,Z1436,(R u48 Z2345 48),Z3616⟩,⟨(R Z826 u112 112),(R u34 (R u1 Z1666 1) 34),Z2679,Z3810⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3945,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1114 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2978⟩,⟨⟨Z530,(R (R Z4033 u23 23) u126 126),Z530,Z530⟩,(R u82 Z1316 82),Z2185,Z3439⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,(R u95 Z1474 95),(R u48 Z2450 48),Z3663⟩,⟨(R u82 Z902 82),Z1777,(R (R Z2724 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3967,(R u7 Z318 7),(R u7 Z318 7)⟩,(R Z1205 u23 23),Z2047,Z3111⟩,⟨⟨Z559,Z4053,Z559,Z559⟩,(R (R Z1366 u31 31) u59 59),Z2257,Z3500⟩,⟨⟨Z725,Z4156,Z725,Z725⟩,Z1515,(R u34 (R u18 Z2557 18) 34),Z3722⟩,⟨Z963,(R u34 Z1802 34),Z2767,Z3877⟩⟩⟩,⟨⟨⟨⟨Z88,Z3913,Z88,Z88⟩,(R u82 Z1012 82),Z1868,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z3995,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1239,Z2097,(R u63 Z3269 63)⟩,⟨⟨Z621,(R Z4078 u126 126),Z621,Z621⟩,Z1412,(R (R Z2325 u111 111) u125 125),Z3582⟩,⟨(R u48 Z793 48),Z1606,Z2647,Z3786⟩⟩,⟨⟨⟨Z172,Z3930,Z172,Z172⟩,Z1076,(R u34 Z1917 34),Z2948⟩,⟨⟨Z501,(R Z4018 u23 23),Z501,Z501⟩,Z1282,(R u98 Z2145 98),Z3335⟩,⟨⟨Z652,Z4110,Z652,Z652⟩,Z1440,(R (R (R Z2379 u102 102) u112 112) u126 126),Z3620⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z2690,Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3951,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),(R u48 Z2013 48),Z2994⟩,⟨⟨Z539,Z4038,Z539,Z539⟩,(R u82 Z1325 82),(R Z2196 u59 59),Z3460⟩,⟨⟨Z705,Z4130,Z705,Z705⟩,(R u95 Z1487 95),(R u48 (R Z2460 u44 44) 48),Z3684⟩,⟨(R u82 Z910 82),Z1781,Z2736,Z3858⟩⟩,⟨⟨⟨Z399,Z3973,Z399,Z399⟩,Z1214,(R (R Z2063 u102 102) u112 112),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z588 u44 44),Z4059,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1370,Z2269,Z3517⟩,⟨⟨(R Z747 u31 31),Z4160,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1532,Z2597,Z3737⟩,⟨Z970,(R Z1824 u44 44),Z2779,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3917 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1043,Z1892,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1251,Z2106,(R u63 Z3273 63)⟩,⟨⟨Z631,Z4087,Z631,Z631⟩,Z1423,(R u48 Z2330 48),Z3591⟩,⟨Z804,Z1623,Z2655,Z3792⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3936,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1087 18),(R u7 Z1962 7),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z517,(R Z4023 u23 23),Z517,Z517⟩,Z1288,(R u98 Z2154 98),Z3384⟩,⟨⟨Z659,Z4114,Z659,Z659⟩,Z1453,(R u63 (R u48 Z2390 48) 63),Z3637⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,(R Z2696 u114 114),Z3830⟩⟩,⟨⟨⟨Z287,Z3959,Z287,Z287⟩,(R (R Z1178 u71 71) u119 119),(R u48 Z2020 48),(R (R Z3016 u114 114) u126 126)⟩,⟨⟨Z545,Z4044,Z545,Z545⟩,(R u82 Z1332 82),Z2211,Z3467⟩,⟨⟨Z717,Z4143,Z717,Z717⟩,Z1501,Z2511,Z3697⟩,⟨Z937,Z1791,(R (R Z2750 u119 119) u125 125),Z3863⟩⟩,⟨⟨⟨(R Z403 u71 71),Z3978,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1218,Z2070,Z3194⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,(R u95 Z1379 95),Z2276,Z3546⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R Z4164 u126 126),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,(R Z1548 u126 126),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u18 Z974 18),(R u98 Z1829 98),Z2859,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3900 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),(R u98 Z1841 98),(R Z2880 u55 55)⟩,⟨⟨(R u1 Z414 1),Z3983,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1227,Z2086,(R Z3201 u61 61)⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,Z1398,(R Z2302 u61 61),Z3560⟩,⟨Z783,(R u127 (R u95 Z1592 95) 127),Z2630,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3922 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1058,(R (R Z1900 u97 97) u102 102),Z2922⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,Z1265,(R Z2115 u97 97),Z3321⟩,⟨⟨Z640,Z4099,Z640,Z640⟩,Z1430,(R u48 Z2341 48),Z3613⟩,⟨Z815,(R u95 Z1640 95),Z2671,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3942,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1108 82),(R (R Z2005 u111 111) u119 119),Z2971⟩,⟨⟨Z525,(R Z4030 u23 23),Z525,Z525⟩,(R u18 Z1303 18),(R u98 Z2163 98),Z3432⟩,⟨⟨Z667,Z4121,Z667,Z667⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2399 63),Z3649⟩,⟨(R u18 Z891 18),Z1764,Z2719,Z3840⟩⟩,⟨⟨⟨(R u7 Z307 7),Z3964,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1200,Z2034,(R Z3093 u59 59)⟩,⟨⟨Z556,(R Z4049 u126 126),Z556,Z556⟩,Z1349,(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨⟨Z722,Z4153,Z722,Z722⟩,Z1509,(R (R Z2538 u97 97) u114 114),Z3718⟩,⟨Z953,(R Z1798 u97 97),Z2757,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3904,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),Z1855,Z2897⟩,⟨⟨(R u1 Z424 1),Z3987,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1234,Z2093,(R u63 Z3266 63)⟩,⟨⟨Z616,Z4075,Z616,Z616⟩,Z1403,Z2320,Z3575⟩,⟨(R u48 Z787 48),(R u127 (R u95 Z1598 95) 127),(R Z2643 u119 119),Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3926,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z489,(R Z4015 u126 126),Z489,Z489⟩,Z1274,(R u34 Z2134 34),Z3327⟩,⟨⟨Z648,Z4106,Z648,Z648⟩,Z1437,Z2354,Z3617⟩,⟨(R Z827 u112 112),(R u34 (R u1 Z1668 1) 34),Z2680,Z3813⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3946,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2989⟩,⟨⟨Z531,Z4034,Z531,Z531⟩,(R u82 Z1319 82),(R (R Z2191 u44 44) u59 59),Z3445⟩,⟨⟨Z674,Z4127,Z674,Z674⟩,Z1478,(R u48 (R Z2456 u44 44) 48),Z3665⟩,⟨(R u82 Z903 82),Z1778,(R (R Z2726 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u23 23),Z3969,(R (R u7 Z323 7) u23 23),(R (R u7 Z323 7) u23 23)⟩,Z1210,Z2056,Z3112⟩,⟨⟨Z564,Z4054,Z564,Z564⟩,(R (R Z1367 u31 31) u59 59),Z2258,Z3503⟩,⟨⟨(R u7 Z726 7),(R Z4157 u126 126),(R u7 Z726 7),(R u7 Z726 7)⟩,Z1516,(R u34 (R u18 Z2560 18) 34),Z3724⟩,⟨Z964,(R u34 Z1811 34),Z2768,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3914,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1021,Z1874,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z3997,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1242,Z2100,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z622,Z4079,Z622,Z622⟩,Z1413,(R (R Z2326 u111 111) u125 125),Z3585⟩,⟨(R u48 Z795 48),Z1617,Z2652,Z3787⟩⟩,⟨⟨⟨Z184,Z3932,Z184,Z184⟩,(R u18 Z1077 18),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z510 u66 66),(R Z4019 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1283,(R u98 Z2148 98),Z3337⟩,⟨⟨Z653,Z4111,Z653,Z653⟩,Z1441,(R (R (R Z2381 u102 102) u112 112) u126 126),Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2691,Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3956,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1157 95),Z2014,Z2995⟩,⟨⟨Z542,Z4039,Z542,Z542⟩,(R u82 Z1328 82),Z2198,Z3462⟩,⟨⟨Z711,Z4131,Z711,Z711⟩,Z1490,(R u48 (R Z2461 u44 44) 48),Z3686⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1782,(R (R Z2747 u119 119) u125 125),Z3859⟩⟩,⟨⟨⟨(R Z400 u71 71),Z3975,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1215,Z2064,(R Z3121 u123 123)⟩,⟨⟨(R Z590 u44 44),Z4060,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u95 Z1372 95),(R Z2270 u112 112),Z3521⟩,⟨⟨(R u95 Z753 95),(R Z4161 u126 126),(R u95 Z753 95),(R u95 Z753 95)⟩,Z1534,Z2598,Z3739⟩,⟨(R u18 Z971 18),(R u98 Z1826 98),Z2783,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1044 u23 23),Z1893,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4007,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1254,Z2109,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z632,Z4091,Z632,Z632⟩,Z1426,(R u48 Z2331 48),Z3593⟩,⟨Z805,(R Z1628 u31 31),Z2656,Z3793⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3937,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),(R u7 Z1965 7),Z2965⟩,⟨⟨Z518,(R Z4024 u23 23),Z518,Z518⟩,(R u18 Z1290 18),(R u98 Z2157 98),Z3385⟩,⟨⟨Z660,Z4116,Z660,Z660⟩,Z1455,(R u63 (R u48 Z2392 48) 63),Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,(R Z2697 u114 114),Z3831⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),(R Z3960 u126 126),(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,Z1182,(R u48 Z2025 48),(R (R Z3017 u114 114) u126 126)⟩,⟨⟨Z547,Z4045,Z547,Z547⟩,(R u82 Z1334 82),(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨⟨Z718,Z4145,Z718,Z718⟩,Z1502,Z2512,Z3703⟩,⟨(R Z938 u23 23),Z1792,(R Z2751 u125 125),Z3864⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3979,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1222,Z2076,Z3196⟩,⟨⟨Z600,(R Z4064 u126 126),Z600,Z600⟩,Z1381,Z2281,Z3547⟩,⟨⟨Z777,Z4165,Z777,Z777⟩,(R u127 (R u95 Z1583 95) 127),(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R u18 Z981 18),(R u98 Z1836 98),Z2871,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),Z1850,(R Z2881 u55 55)⟩,⟨⟨(R u1 Z420 1),Z3984,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1228,Z2088,(R u63 Z3235 63)⟩,⟨⟨Z613,Z4071,Z613,Z613⟩,Z1399,Z2307,Z3561⟩,⟨(R u48 Z784 48),(R u127 (R u95 Z1594 95) 127),Z2636,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1059,(R (R Z1901 u97 97) u102 102),Z2932⟩,⟨⟨(R Z484 u2 2),Z4012,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1267,Z2117,Z3323⟩,⟨⟨Z643,(R Z4101 u126 126),Z643,Z643⟩,Z1432,(R u48 Z2343 48),Z3614⟩,⟨Z817,(R Z1658 u128 128),Z2673,Z3803⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3943 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),(R (R Z2006 u71 71) u111 111),Z2972⟩,⟨⟨Z528,(R Z4031 u23 23),Z528,Z528⟩,(R u18 Z1305 18),Z2166,Z3434⟩,⟨⟨Z668,Z4122,Z668,Z668⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2401 63),Z3654⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,(R (R Z2721 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3965,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1202,Z2043,(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z557,Z4050,Z557,Z557⟩,(R (R Z1363 u31 31) u59 59),Z2252,Z3496⟩,⟨⟨Z723,Z4154,Z723,Z723⟩,Z1510,(R (R Z2539 u97 97) u114 114),Z3719⟩,⟨Z961,Z1799,Z2761,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1010 82),Z1866,Z2901⟩,⟨⟨(R u1 Z426 1),Z3988,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,Z2094,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z617,Z4076,Z617,Z617⟩,Z1404,(R (R Z2323 u111 111) u125 125),Z3578⟩,⟨(R u48 Z790 48),(R u127 (R u95 Z1599 95) 127),(R (R Z2645 u119 119) u123 123),Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1070,(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z497,(R Z4016 u126 126),Z497,Z497⟩,Z1277,(R u34 Z2135 34),Z3328⟩,⟨⟨Z650,Z4108,Z650,Z650⟩,Z1438,Z2362,Z3618⟩,⟨(R Z828 u112 112),(R u34 (R u1 Z1669 1) 34),Z2681,Z3816⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3947,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2990⟩,⟨⟨Z532,Z4035,Z532,Z532⟩,(R u82 Z1322 82),(R (R Z2193 u44 44) u59 59),Z3446⟩,⟨⟨Z690,Z4128,Z690,Z690⟩,(R u95 Z1484 95),(R u48 (R Z2458 u44 44) 48),Z3670⟩,⟨(R u82 Z906 82),Z1779,Z2732,Z3849⟩⟩,⟨⟨⟨Z353,Z3970,Z353,Z353⟩,Z1211,(R (R Z2058 u102 102) u112 112),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,(R u95 Z1368 95),Z2259,Z3505⟩,⟨⟨(R u7 Z729 7),Z4158,(R u7 Z729 7),(R u7 Z729 7)⟩,Z1521,(R u34 (R u18 Z2561 18) 34),Z3733⟩,⟨Z967,(R u34 Z1812 34),Z2773,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3915,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1023,Z1875,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z441 65),Z3998,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,Z2102,(R u63 Z3271 63)⟩,⟨⟨Z628,Z4081,Z628,Z628⟩,Z1415,(R (R Z2328 u111 111) u125 125),Z3586⟩,⟨(R u48 Z796 48),Z1618,Z2653,Z3789⟩⟩,⟨⟨⟨Z185,Z3934,Z185,Z185⟩,(R u18 Z1081 18),Z1958,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z512,(R Z4020 u23 23),Z512,Z512⟩,Z1285,(R u98 Z2151 98),Z3339⟩,⟨⟨Z654,Z4112,Z654,Z654⟩,Z1447,(R u63 (R u48 Z2385 48) 63),Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2692,Z3827⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3957,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u95 Z1160 95),(R u48 Z2016 48),Z3001⟩,⟨⟨Z543,Z4040,Z543,Z543⟩,(R u82 Z1329 82),Z2200,Z3463⟩,⟨⟨Z714,(R Z4132 u126 126),Z714,Z714⟩,(R Z1498 u125 125),Z2488,Z3691⟩,⟨Z917,Z1789,(R (R Z2748 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨(R Z401 u71 71),Z3976,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1216,Z2065,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z593,Z4061,Z593,Z593⟩,(R u95 Z1373 95),(R Z2272 u112 112),Z3524⟩,⟨⟨(R u95 Z756 95),Z4162,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1538,Z2604,Z3741⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),(R (R (R Z2804 u102 102) u114 114) u126 126),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3919,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1046 u23 23),Z1894,Z2912⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1256,(R Z2111 u97 97),Z3317⟩,⟨⟨Z633,Z4093,Z633,Z633⟩,Z1427,(R u48 Z2332 48),Z3595⟩,⟨Z806,(R Z1629 u31 31),Z2664,Z3794⟩⟩,⟨⟨⟨Z194,Z3938,Z194,Z194⟩,(R u18 Z1094 18),(R u7 Z1971 7),Z2966⟩,⟨⟨Z519,(R Z4026 u23 23),Z519,Z519⟩,(R u18 Z1293 18),(R u98 Z2158 98),Z3412⟩,⟨⟨Z663,Z4118,Z663,Z663⟩,Z1464,(R u63 Z2394 63),Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,(R Z2699 u114 114),Z3833⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z3961,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,Z1196,(R u48 Z2028 48),Z3071⟩,⟨⟨Z548,Z4046,Z548,Z548⟩,Z1341,(R (R Z2219 u111 111) u123 123),Z3489⟩,⟨⟨Z719,Z4147,Z719,Z719⟩,Z1503,Z2513,Z3704⟩,⟨(R Z940 u23 23),(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨Z405,(R Z3980 u126 126),Z405,Z405⟩,Z1223,Z2077,(R Z3198 u61 61)⟩,⟨⟨Z601,Z4065,Z601,Z601⟩,(R Z1391 u123 123),(R Z2297 u61 61),Z3551⟩,⟨⟨Z778,(R Z4166 u126 126),Z778,Z778⟩,(R u127 (R u95 Z1586 95) 127),(R (R Z2620 u55 55) u59 59),Z3759⟩,⟨(R u18 Z982 18),(R u98 Z1837 98),Z2872,Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
