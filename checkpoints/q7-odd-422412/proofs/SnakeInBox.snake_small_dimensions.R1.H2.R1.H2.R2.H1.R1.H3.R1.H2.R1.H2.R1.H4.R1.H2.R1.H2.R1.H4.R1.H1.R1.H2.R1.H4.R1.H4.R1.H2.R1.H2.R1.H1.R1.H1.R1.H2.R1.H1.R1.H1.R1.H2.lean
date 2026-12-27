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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 83572547584016) (lf 155659) (lf 155659)) (lf 7046897705) (lf 7047028807) (lf 132507057873069)) (node (node (lf 7674638256168252833928) (lf 131951999451166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 114912858284177) (lf 136905574121656)) (node (node (lf 101715094462613) (lf 113262583201856) (lf 101715094462613) (lf 101715094462613)) (lf 12282388631) (lf 119311441764505) (lf 3326251)) (node (lf 10671579287) (lf 12953559197) (lf 128658297348258) (lf 3244381))) (node (node (node (lf 4765048839) (lf 133050571571216) (lf 4765048839) (lf 4765048839)) (lf 129204361732267) (lf 58829979639883) (lf 132506789224625)) (node (node (lf 14161240211) (lf 14631067738) (lf 14161240211) (lf 14161240211)) (lf 63225878437907) (lf 102158438020455122562727954) (lf 25636634718)) (node (node (lf 32437673615371) (lf 16643981379) (lf 32437673615371) (lf 32437673615371)) (lf 94300641436780481642561560) (lf 12765570287955625001034) (lf 3522875)) (node (lf 4362346521) (lf 35738222010417) (lf 128108608643239) (lf 3457383))) (node (node (node (lf 352267) (lf 133051108442136) (lf 352267) (lf 352267)) (lf 7315267629) (lf 6241755211) (lf 134706483716275)) (node (node (lf 30238650343447) (lf 14362722390) (lf 30238650343447) (lf 30238650343447)) (lf 4094074931) (lf 1744981) (lf 3449251)) (node (node (lf 120409073901723) (lf 14630559834) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487979) (lf 6241869901) (lf 3342661)) (node (lf 1859747) (lf 811075) (lf 108807456308923179341512744) (lf 3342701))) (node (node (node (lf 94568470126730) (lf 131951865233436) (lf 94568470126730) (lf 94568470126730)) (lf 62126769446957) (lf 13960339654) (lf 16443662517)) (node (node (lf 118208171548823) (lf 128655075131446) (lf 118208171548823) (lf 118208171548823)) (lf 16443154581) (lf 1761367) (lf 3440927)) (node (node (lf 121508719730837) (lf 136355146301546) (lf 121508719730837) (lf 121508719730837)) (lf 35738222026805) (lf 6376087583) (lf 3244369)) (node (lf 127005875314855) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 14564270279) (lf 1974385)) (node (node (lf 3422740499) (lf 1425571) (lf 3422740499) (lf 3422740499)) (lf 7084346957107568115856) (lf 114912791167120) (lf 1121530463204868280)) (node (node (lf 6789122479188201341064) (lf 126456722931776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 136903762026649) (lf 3277107)) (node (lf 35736342749213) (lf 1581243) (lf 860261) (lf 3318163))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 99739700883462732043010058) (lf 132506722107568)) (node (node (lf 86321931657363) (lf 15704809578) (lf 86321931657363) (lf 86321931657363)) (lf 133603213615283) (lf 133605361361107) (lf 1056881)) (node (node (lf 50031738707979) (lf 126457662455886) (lf 50031738707979) (lf 50031738707979)) (lf 136901614297257) (lf 121510733439179) (lf 3375425)) (node (lf 88521223381137) (lf 11806208974138999439392) (lf 127558852821158) (lf 3260777))) (node (node (node (lf 10403029131) (lf 10940022812) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 7315628109) (lf 134156727763122)) (node (node (lf 47830836371475) (lf 15704899690) (lf 47830836371475) (lf 47830836371475)) (lf 4094074901) (lf 6241820693) (lf 3383707)) (node (node (lf 8043618172539944263826) (lf 133055537627226) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 11584825526706189451290) (lf 12839352759550854397980) (lf 3342663)) (node (lf 1417379) (lf 11953940565911115726914) (lf 132506789404873) (lf 3457393))) (node (node (node (lf 5301854219) (lf 10940039198) (lf 5301854219) (lf 5301854219)) (lf 11215908654132547092496) (lf 62127843434573) (lf 16443416757)) (node (node (lf 118208171532435) (lf 105565599039546) (lf 118208171532435) (lf 118208171532435)) (lf 31339772796951) (lf 1540282755446259734) (lf 3195173)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 6241787937) (lf 3359063)) (node (lf 127005875298439) (lf 127008023060679) (lf 130307900334283) (lf 3473785)))) (node (node (node (node (lf 89070240874630) (lf 105562780467216) (lf 89070240874630) (lf 89070240874630)) (lf 15637881001) (lf 15638077641) (lf 62129454063665)) (node (node (lf 5570453523) (lf 12483584058) (lf 5570453523) (lf 5570453523)) (lf 8855301943827363070096) (lf 63227757764691) (lf 15906611389)) (node (node (lf 7969822190145161576584) (lf 136352327729216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023607) (lf 1117012018962530456) (lf 3424567)) (node (lf 35736342749201) (lf 1532087) (lf 57731273482311) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 105563317338136) (lf 84122371432583) (lf 84122371432583)) (lf 8633913990596238000266) (lf 120410416439435) (lf 64329148555315)) (node (node (lf 99516339658901) (lf 16241680498) (lf 99516339658901) (lf 99516339658901)) (lf 133603213598867) (lf 120410953375891) (lf 3187075)) (node (node (lf 120407194837147) (lf 136353267253326) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 120960977617098) (lf 3506497)) (node (lf 864779649745617040) (lf 11806492703664302850080) (lf 127008761233574) (lf 3391851))) (node (node (node (lf 13624369291) (lf 105563585773596) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 5436465223) (lf 66528306159669)) (node (node (lf 47832447049751) (lf 102266795671606) (lf 47832447049751) (lf 47832447049751)) (lf 12685058227) (lf 14295916693) (lf 3211543)) (node (node (lf 1286173) (lf 16107044965) (lf 1286173) (lf 1286173)) (lf 1414162721943142426) (lf 14832803997) (lf 3244363)) (node (lf 1482925) (lf 47834058006599) (lf 136905372803273) (lf 3391859))) (node (node (node (lf 114908697043081) (lf 105563719991326) (lf 114908697043081) (lf 114908697043081)) (lf 97318524493969) (lf 5436465169) (lf 1693423836756607080)) (node (node (lf 118209782145159) (lf 119859250413626) (lf 118209782145159) (lf 118209782145159)) (lf 1396146674501828630) (lf 119311441649815) (lf 3326245)) (node (lf 1302559) (lf 103916399665309) (lf 12987084340327048937504) (lf 3490135)) (node (lf 1384489) (lf 118211393151111) (lf 129758144315562) (lf 3416479)))) (node (node (node (node (lf 319495) (lf 9664503824) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 8560262142083443769480) (lf 13577380161131920359472)) (node (node (lf 10403111059) (lf 13825761358) (lf 10403111059) (lf 10403111059)) (lf 32439150206995) (lf 63227757748243) (lf 15839494332)) (node (node (lf 50029859676187) (lf 15435874371) (lf 50029859676187) (lf 50029859676187)) (lf 35737953443865) (lf 51133398278219) (lf 3211577)) (node (lf 2214830105) (lf 1499295) (lf 1612345848116297766) (lf 3309923))) (node (node (node (lf 900812294652502150) (lf 119856968712216) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094009387) (lf 119860593516682) (lf 1666395641519816754)) (node (node (lf 1237015) (lf 12483674170) (lf 1237015) (lf 1237015)) (lf 8929061900174174208146) (lf 981902380739747986) (lf 3285391)) (node (node (lf 120407060603019) (lf 128657222615126) (lf 120407060603019) (lf 120407060603019)) (lf 136901614182553) (lf 990912328639266970) (lf 3195205)) (node (lf 811043) (lf 869298094524989600) (lf 66527500755017) (lf 3539307))) (node (node (node (lf 95117487743115) (lf 119857237147676) (lf 95117487743115) (lf 95117487743115)) (lf 11879702695) (lf 114363102478534) (lf 16712114419)) (node (node (lf 87421443301523) (lf 117659958689846) (lf 87421443301523) (lf 87421443301523)) (lf 12416622741) (lf 16443482325) (lf 3293467)) (node (node (lf 103914386186389) (lf 131956831289446) (lf 103914386186389) (lf 103914386186389)) (lf 12550824091) (lf 778319) (lf 3440975)) (node (lf 56628540137479) (lf 47834057990151) (lf 1080992019110232232) (lf 3178869))) (node (node (node (lf 936836693155217544) (lf 119857371365406) (lf 936836693155217544) (lf 936836693155217544)) (lf 132503030849681) (lf 5436416017) (lf 136905641238745)) (node (node (lf 31338296188951) (lf 131953878499386) (lf 31338296188951) (lf 31338296188951)) (lf 101717107957927) (lf 972895731106496662) (lf 3309863)) (node (lf 2080595991) (lf 12685107357) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 7046766631) (lf 1035941177416278150) (lf 62129722712109) (lf 3441023))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 85771570872336) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 7047094345) (lf 15906726061)) (node (node (lf 1204243) (lf 133051511095326) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 132505178595473) (lf 136905573990584)) (node (node (lf 119307280507017) (lf 117660629778496) (lf 119307280507017) (lf 119307280507017)) (lf 12282290327) (lf 136903762043081) (lf 3211569)) (node (lf 87971601793174) (lf 12685058205) (lf 133056343859362) (lf 3277149))) (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (lf 102815948431499) (lf 50033081278475) (lf 132506990739664)) (node (node (lf 14161436819) (lf 15435874339) (lf 14161436819) (lf 14161436819)) (lf 92487031319405306755432466) (lf 120410953392339) (lf 8658034801)) (node (node (lf 50029859659787) (lf 117661569302606) (lf 50029859659787) (lf 50029859659787)) (lf 136901614297269) (lf 12765570287955625000986) (lf 3178813)) (node (lf 4362346513) (lf 35738222010401) (lf 128108608413863) (lf 3506535))) (node (node (node (lf 614411) (lf 136349643374616) (lf 614411) (lf 614411)) (lf 7315365933) (lf 7315497035) (lf 134706483585203)) (node (node (lf 47830836387863) (lf 14631157850) (lf 47830836387863) (lf 47830836387863)) (lf 7852171315) (lf 6241820755) (lf 3482023)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487963) (lf 6241869853) (lf 3162439)) (node (lf 434217) (lf 630857) (lf 108807751456828358694338600) (lf 3285391))) (node (node (node (lf 2080514059) (lf 133051376877596) (lf 2080514059) (lf 2080514059)) (lf 35737416572945) (lf 13893189830) (lf 16712114389)) (node (node (lf 100615582834823) (lf 131953610063926) (lf 100615582834823) (lf 100615582834823)) (lf 9002857885867424759956) (lf 47834326425623) (lf 3490079)) (node (node (lf 121508719730829) (lf 133057014022256) (lf 121508719730829) (lf 121508719730829)) (lf 35738222026797) (lf 6376054863) (lf 3162451)) (node (lf 127004935774343) (lf 118211393167559) (lf 1630362445917470762) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 11678122000) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 15638012103) (lf 62129722695761)) (node (node (lf 5570224147) (lf 12214255651) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497320616) (lf 131955422724240) (lf 16443613405)) (node (node (lf 7969714099905612644488) (lf 128655746220096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136309) (lf 136903761928345) (lf 3391797)) (node (lf 2214846493) (lf 1581239) (lf 893029) (lf 3375457))) (node (node (node (lf 13355901063) (lf 11678187544) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 99740291179273090748661770) (lf 1085497268139327664)) (node (node (lf 117108257235091) (lf 16107044899) (lf 117108257235091) (lf 117108257235091)) (lf 133602810945683) (lf 120410819158163) (lf 8657969217)) (node (node (lf 85231410240267290920763402) (lf 128656685744206) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 136901614297241) (lf 121510733439131) (lf 3408193)) (node (lf 106113677893777) (lf 11806492703664571351088) (lf 1044962122311188646) (lf 3309929))) (node (node (node (lf 11476770955) (lf 11678220316) (lf 11476770955) (lf 11476770955)) (lf 12685025453) (lf 1695823) (lf 133605831098546)) (node (node (lf 47832446984211) (lf 16107552880) (lf 47832446984211) (lf 47832446984211)) (lf 7852236853) (lf 14564368595) (lf 3211535)) (node (node (lf 8043618172539944263818) (lf 136354072559706) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1414163272303001642) (lf 14832853205) (lf 3424585)) (node (lf 1482915) (lf 1745097) (lf 132506789404841) (lf 3482023))) (node (node (node (lf 5301854215) (lf 11678236702) (lf 5301854215) (lf 5301854215)) (lf 11216124826914660876304) (lf 5436465225) (lf 1117027414004367540)) (node (node (lf 118209782145171) (lf 12482797626) (lf 118209782145171) (lf 118209782145171)) (lf 31339772698647) (lf 12617996332616565440534) (lf 3227941)) (node (lf 8117414157133615939724) (lf 11658617006051033448476) (lf 1585337443887579216) (lf 3408215)) (node (lf 6715398561535624495238) (lf 118210990497927) (lf 130307900137643) (lf 3539321)))) (node (node (node (node (lf 1105927) (lf 9664225296) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 15638143177) (lf 13577380161132188991568)) (node (node (lf 10403094675) (lf 12885426211) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 63228026200147) (lf 16376496348)) (node (node (lf 7969822190145161560200) (lf 13825065027) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136297) (lf 1117012018962432152) (lf 3473719)) (node (lf 2214846481) (lf 1532079) (lf 57731273482279) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 10201096216) (lf 92919001391241) (lf 92919001391241)) (lf 8633913991695749628042) (lf 129206509461643) (lf 64329148424243)) (node (node (lf 117108525703317) (lf 16643981347) (lf 117108525703317) (lf 117108525703317)) (lf 6863008549520194945170) (lf 133605092909203) (lf 3195139)) (node (node (lf 102814874558611) (lf 119861129461846) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 990912328639266970) (lf 3522881)) (node (lf 319523) (lf 12953559225) (lf 1908841) (lf 3441003))) (node (node (node (lf 13624500363) (lf 10469531676) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 5302214727) (lf 66528305913909)) (node (node (lf 47832446984199) (lf 105565330604086) (lf 47832446984199) (lf 47832446984199)) (lf 12148170901) (lf 14832836821) (lf 3375385)) (node (node (lf 85837127663781805736280076) (lf 16241279077) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12685107379) (lf 121510666338460) (lf 3342667)) (node (lf 98967590600866) (lf 56630151028807) (lf 136905372803241) (lf 3424627))) (node (node (node (lf 114910844559497) (lf 10603749406) (lf 114910844559497) (lf 114910844559497)) (lf 132503030849705) (lf 62127843434513) (lf 13872528070710125199416)) (node (node (lf 6715326495144419672198) (lf 12483076154) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146674501730326) (lf 118211661586583) (lf 3162407)) (node (lf 18144022454295) (lf 12685107381) (lf 1585337443887480864) (lf 3539287)) (node (lf 3288670247) (lf 127007486173319) (lf 129207784521898) (lf 3359103)))) (node (node (node (node (lf 581639) (lf 126453501706256) (lf 581639) (lf 581639)) (lf 58827831861259) (lf 1663051) (lf 132507057856721)) (node (node (lf 12013723795) (lf 14362001443) (lf 12013723795) (lf 12013723795)) (lf 63225878454323) (lf 63228026183699) (lf 134156258083004)) (node (node (lf 50031738724379) (lf 15704342595) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023593) (lf 51133398278171) (lf 3359035)) (node (lf 2214830097) (lf 1433759) (lf 1612345848116068390) (lf 3342691))) (node (node (node (lf 1138699) (lf 126454038577176) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 128656686538890) (lf 1666395641519685682)) (node (node (lf 17044108140563) (lf 12886327360) (lf 17044108140563) (lf 17044108140563)) (lf 8929061901273685835922) (lf 1089988771796639890) (lf 3293443)) (node (node (lf 120409073885339) (lf 131955757547606) (lf 120409073885339) (lf 120409073885339)) (lf 7084382990303170461848) (lf 120410617757850) (lf 3227973)) (node (lf 1368227) (lf 581699) (lf 66527500754985) (lf 3178861))) (node (node (node (lf 95118293049483) (lf 10469810204) (lf 95118293049483) (lf 95118293049483)) (lf 96768768688294) (lf 114363102478534) (lf 136905641320661)) (node (node (lf 118207768879251) (lf 119858981978166) (lf 118207768879251) (lf 118207768879251)) (lf 16443187381) (lf 14832803989) (lf 3490077)) (node (node (lf 121506572230805) (lf 136354877866086) (lf 121506572230805) (lf 121506572230805)) (lf 12550758555) (lf 778271) (lf 3457359)) (node (lf 10846928731713944436742) (lf 56630151012359) (lf 1117020816129196200) (lf 3277173))) (node (node (node (lf 936845489248239752) (lf 10604027934) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751766673) (lf 7583965201) (lf 136905641238713)) (node (node (lf 10330428900450345598996) (lf 133053390143546) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101717107957911) (lf 118761685827734) (lf 3162411)) (node (lf 10551960966121102983190) (lf 12953559221) (lf 106994141352965631956762658) (lf 3490139)) (node (lf 3825606697) (lf 1035945575462789254) (lf 13429720636300764741676) (lf 3473791))))) (node (node (node (node (node (lf 1138823) (lf 86871082516496) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 12101532530700077023240) (lf 16175177901)) (node (node (lf 1812111379) (lf 136350046027806) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 132505178546321) (lf 1121530463204868280)) (node (node (lf 101715094446217) (lf 119859653066816) (lf 101715094446217) (lf 101715094446217)) (lf 828762948696850582) (lf 119311441666201) (lf 3244337)) (node (lf 1318945) (lf 12684992669) (lf 133056612294818) (lf 3293533))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 129204227498123) (lf 58829174300683) (lf 132506990739632)) (node (node (lf 7748434236364146507923) (lf 15436374118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945179827) (lf 133605092925651) (lf 1056889)) (node (node (lf 50031738740763) (lf 119860592590926) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184567) (lf 12765570287955624935450) (lf 3277117)) (node (lf 88521357631633) (lf 35738221944865) (lf 127008828350631) (lf 3178857))) (node (node (node (lf 2885902347) (lf 86871887822876) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 6241787981) (lf 134156727894226)) (node (node (lf 47832447000599) (lf 1425509) (lf 47832447000599) (lf 47832447000599)) (lf 4094107701) (lf 7852433491) (lf 3514795)) (node (node (lf 120409073868939) (lf 128657491050586) (lf 120409073868939) (lf 120409073868939)) (lf 33539064422427) (lf 6241820701) (lf 3211591)) (node (lf 10773348927599370633250) (lf 696393) (lf 108807751488355205353373736) (lf 3375473))) (node (node (node (lf 2080514055) (lf 136349911810076) (lf 2080514055) (lf 2080514055)) (lf 62126769446953) (lf 1712209) (lf 16712114357)) (node (node (lf 118207768879239) (lf 133053121708086) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 1540282755446358086) (lf 3522847)) (node (node (lf 6936696433977169445004) (lf 136355548954736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026781) (lf 6376054815) (lf 3277139)) (node (lf 127005875364007) (lf 127007486189767) (lf 1630362445917274154) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 100065222246416) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 13490512009) (lf 62129722695729)) (node (node (lf 3422773267) (lf 12215148598) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497320592) (lf 1728595) (lf 16443613373)) (node (node (lf 7969822190145161576596) (lf 131954281152576) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558569) (lf 1117012018962530504) (lf 3359031)) (node (lf 35736342749209) (lf 1581231) (lf 958565) (lf 3440993))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 6862972516324592599178) (lf 99740291233316286277107722) (lf 1990771)) (node (node (lf 99516339626131) (lf 16107462768) (lf 99516339626131) (lf 99516339626131)) (lf 133603213631667) (lf 133604958691475) (lf 1056833)) (node (node (lf 87421711769747) (lf 131955220676686) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703129) (lf 121510733373595) (lf 3440961)) (node (lf 106113677861009) (lf 11806492703664571351072) (lf 1044962122311188646) (lf 3342697))) (node (node (node (lf 13624254603) (lf 100066027552796) (lf 13624254603) (lf 13624254603)) (lf 15906250925) (lf 44535523139655) (lf 2007157)) (node (node (lf 30238650327047) (lf 16241770610) (lf 30238650327047) (lf 30238650327047)) (lf 93091568025198314593337364) (lf 14832804051) (lf 3244303)) (node (node (lf 8043618171440365453450) (lf 15435874405) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1414163272303001626) (lf 121510733455517) (lf 3162443)) (node (lf 1417385) (lf 1736904) (lf 136904835915977) (lf 3506545))) (node (node (node (lf 1216014781417340934) (lf 100066161770526) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 97318524526737) (lf 62127843434569) (lf 2039929)) (node (node (lf 118208171532423) (lf 113262180548666) (lf 118208171532423) (lf 118208171532423)) (lf 11437233557518980268054) (lf 119311441748167) (lf 3260709)) (node (lf 8117414155484147122316) (lf 11658630518499183001628) (lf 1585318752055590944) (lf 3424599)) (node (lf 8486322021408760414342) (lf 127007083520135) (lf 129758144512202) (lf 3187075)))) (node (node (node (node (lf 73735) (lf 113259361976336) (lf 73735) (lf 73735)) (lf 8560118009301034123400) (lf 14564270217) (lf 13577380161132188991536)) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (lf 32439284441139) (lf 63228026216531) (lf 16376496316)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 1117012018828214424) (lf 3506487)) (node (lf 4362346527) (lf 1532063) (lf 57731273252903) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 113259898847256) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 129207314768011) (lf 63228563054643)) (node (node (lf 954862087250813074) (lf 16644333688) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929061901273753084066) (lf 133605361344659) (lf 3227907)) (node (node (lf 120407060603027) (lf 14362124374) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184553) (lf 120960977617050) (lf 3547567)) (node (lf 352291) (lf 12953559217) (lf 66528037642343) (lf 3457387))) (node (node (node (lf 909820593553113227) (lf 113260167282716) (lf 909820593553113227) (lf 909820593553113227)) (lf 8707709976289488486540) (lf 12322848423588720623686) (lf 13724904574675183108148)) (node (node (lf 84022336846697872777953286) (lf 12214362166) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16443154611) (lf 16443449557) (lf 3490073)) (node (node (lf 121506840682651) (lf 16643981413) (lf 121506840682651) (lf 121506840682651)) (lf 12685107355) (lf 778331) (lf 3359055)) (node (lf 1368103) (lf 56630687899719) (lf 132506789159081) (lf 3506547))) (node (node (node (lf 114910844690577) (lf 113260301500446) (lf 114910844690577) (lf 114910844690577)) (lf 106114751783057) (lf 7583965261) (lf 1693423836756607032)) (node (node (lf 7896026205551422750854) (lf 126456320278586) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146124410372118) (lf 118761685926086) (lf 3211559)) (node (lf 2214846491) (lf 103916399599773) (lf 1859683) (lf 3359067)) (node (lf 3825541159) (lf 127008023044231) (lf 1941613) (lf 3383707)))) (node (node (node (node (lf 2617434119) (lf 128652524994576) (lf 2617434119) (lf 2617434119)) (lf 10994520700901422022666) (lf 50033081294923) (lf 132507057856689)) (node (node (lf 14161207443) (lf 14362632278) (lf 14161207443) (lf 14161207443)) (lf 32439284424723) (lf 102157552558725185994768402) (lf 134156258083004)) (node (node (lf 32437673615379) (lf 16107044931) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023577) (lf 51133398212635) (lf 3391803)) (node (lf 4362346525) (lf 864793395251757214) (lf 1612345298024710182) (lf 3359079))) (node (node (node (lf 106507) (lf 128653061865496) (lf 106507) (lf 106507)) (lf 4094042157) (lf 128657491845258) (lf 1666395090623021106)) (node (node (lf 47830433718291) (lf 1425475) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 1089990970819895442) (lf 3326211)) (node (node (lf 120407194820755) (lf 133055269191766) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405433594024) (lf 1810525) (lf 3260741)) (node (lf 1400995) (lf 614467) (lf 66528037642313) (lf 3244397))) (node (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 114363102478534) (lf 136905641320629)) (node (node (lf 87421443301511) (lf 12214640694) (lf 87421443301511) (lf 87421443301511)) (lf 12685058197) (lf 16443416725) (lf 3359007)) (node (node (lf 103914386186381) (lf 131957099724906) (lf 103914386186381) (lf 103914386186381)) (lf 846779546229620890) (lf 6376087639) (lf 3490127)) (node (lf 10847144904496058220550) (lf 98530627489893313900199942) (lf 1117024664621220008) (lf 3309941))) (node (node (node (lf 936845490254913676) (lf 126454441230366) (lf 936845490254913676) (lf 936845490254913676)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 136905641107641)) (node (node (lf 10330428900450345598984) (lf 136351925076026) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416639143) (lf 118211594469526) (lf 3244331)) (node (lf 10805829787) (lf 106115557073053) (lf 106994141370980030466244642) (lf 3539291)) (node (lf 3288670217) (lf 1646665) (lf 13429734148748914294828) (lf 3506559))))) (node (node (node (node (node (lf 1204359) (lf 9663963152) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 14027399367) (lf 131957302050988)) (node (node (lf 1812127763) (lf 1425443) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 131955422773448) (lf 136904768684216)) (node (node (lf 119309428007049) (lf 12885729344) (lf 119309428007049) (lf 119309428007049)) (lf 1515577) (lf 136903762043033) (lf 3162419)) (node (lf 18144022470681) (lf 7084401006900703232156) (lf 827491) (lf 3342685))) (node (node (node (lf 13355786375) (lf 86871619387416) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 58829979607051) (lf 132506990543024)) (node (node (lf 46732801122323) (lf 15704342563) (lf 46732801122323) (lf 46732801122323)) (lf 102816485367955) (lf 118211795902611) (lf 8658034753)) (node (node (lf 50031738707987) (lf 13825253454) (lf 50031738707987) (lf 50031738707987)) (lf 101717107875993) (lf 12765570287405265141786) (lf 3350935)) (node (lf 88521357598865) (lf 35737953509409) (lf 127558852821190) (lf 3211625))) (node (node (node (lf 5033517067) (lf 10469269532) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 7315529805) (lf 134156727894194)) (node (node (lf 30238650327059) (lf 15436464230) (lf 30238650327059) (lf 30238650327059)) (lf 7852204085) (lf 7852499029) (lf 3547567)) (node (node (lf 6862900449933387776138) (lf 131956025983066) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 32439015923739) (lf 6241755165) (lf 3293511)) (node (lf 1384611) (lf 696397) (lf 136905372803303) (lf 3441009))) (node (node (node (lf 5301854225) (lf 10603487262) (lf 5301854225) (lf 5301854225)) (lf 62126769446929) (lf 5436465229) (lf 136905641074869)) (node (node (lf 118209782161559) (lf 136351656640566) (lf 118209782161559) (lf 118209782161559)) (lf 31339772796967) (lf 1540282755446358038) (lf 3178789)) (node (node (lf 8117288054694580748428) (lf 136355683172466) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33539064504349) (lf 6375989279) (lf 3342675)) (node (lf 127005338427527) (lf 113812943986823) (lf 1630361895557480490) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 102264245534736) (lf 1335443) (lf 1335443)) (lf 12416524425) (lf 14564335817) (lf 62129722499121)) (node (node (lf 5570256915) (lf 12482723875) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497287824) (lf 50033618231379) (lf 16443482301)) (node (node (lf 7969822186296669536392) (lf 133053792796736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 977398781112287384) (lf 3408183)) (node (lf 2214846489) (lf 1581215) (lf 1892455) (lf 3473761))) (node (node (node (lf 891803995751907463) (lf 102264782405656) (lf 891803995751907463) (lf 891803995751907463)) (lf 8633859947400709554314) (lf 129207314800843) (lf 64329148555347)) (node (node (lf 117108525670547) (lf 16241279011) (lf 117108525670547) (lf 117108525670547)) (lf 133602945163411) (lf 133605361377491) (lf 3162371)) (node (node (lf 87421711769739) (lf 133054732320846) (lf 87421711769739) (lf 87421711769739)) (lf 136902151184565) (lf 120410684874907) (lf 3473729)) (node (lf 864779649745649808) (lf 11806492703664571285536) (lf 127558852591782) (lf 3359083))) (node (node (node (lf 11476885643) (lf 102265050841116) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 5436465227) (lf 66528306159701)) (node (node (lf 47830836371463) (lf 16644423800) (lf 47830836371463) (lf 47830836371463)) (lf 12416622771) (lf 16443416787) (lf 3162391)) (node (node (lf 8043618172539877081226) (lf 15704342629) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1414163272302936090) (lf 14832853149) (lf 3195211)) (node (lf 1482921) (lf 1630279) (lf 136904835915945) (lf 3359091))) (node (node (node (lf 5436088337) (lf 102265185058846) (lf 5436088337) (lf 5436088337)) (lf 132503030849709) (lf 7583965263) (lf 66528306077753)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501828646) (lf 119311441748119) (lf 3309861)) (node (lf 8117414157133615890572) (lf 12953559227) (lf 1585337443887579168) (lf 3473751)) (node (lf 8486322024707295297670) (lf 127008023109831) (lf 129758144512170) (lf 3219847)))) (node (node (node (node (lf 188423) (lf 117657408552976) (lf 188423) (lf 188423)) (lf 1400875) (lf 15638012041) (lf 13577380161132188794928)) (node (node (lf 14161191059) (lf 13825064995) (lf 14161191059) (lf 14161191059)) (lf 63225610018867) (lf 50033618214931) (lf 16376365244)) (node (node (lf 32437673631771) (lf 14630469699) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023605) (lf 1794139) (lf 3522871)) (node (lf 35736342732825) (lf 1499311) (lf 1612345848116297798) (lf 3162467))) (node (node (node (lf 900812294115631238) (lf 117657945423896) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288703019) (lf 128657491869899) (lf 1666395641519816786)) (node (node (lf 954862087519248530) (lf 12215238710) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929043885775664726162) (lf 1089990970954121427) (lf 3260675)) (node (node (lf 102814874558603) (lf 126458199326806) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184537) (lf 120960977551514) (lf 3178821)) (node (lf 417827) (lf 12953526449) (lf 62129454243913) (lf 3506539))) (node (node (node (lf 86321394720907) (lf 117658213859356) (lf 86321394720907) (lf 86321394720907)) (lf 11879702699) (lf 114912858300615) (lf 13724918087123332661300)) (node (node (lf 84023517546404981246148614) (lf 113261912113206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685090997) (lf 14564368533) (lf 3522841)) (node (node (lf 86322065875085) (lf 128658296356966) (lf 86322065875085) (lf 86322065875085)) (lf 12550824107) (lf 778327) (lf 3408207)) (node (lf 56628540153895) (lf 56630687948871) (lf 136904835670185) (lf 3539315))) (node (node (node (lf 792721505079361672) (lf 117658348077086) (lf 792721505079361672) (lf 792721505079361672)) (lf 132504104607919) (lf 7583965257) (lf 1693423836756508728)) (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (lf 12416639155) (lf 118761685926038) (lf 3260711)) (node (lf 2214846487) (lf 12685107373) (lf 63229100089443) (lf 3391835)) (node (lf 2751782921) (lf 963883583378350214) (lf 62129722712141) (lf 3408255)))) (node (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (lf 10994736873683535806474) (lf 58829174317131) (lf 132507057660081)) (node (node (lf 12013756563) (lf 14630469667) (lf 12013756563) (lf 12013756563)) (lf 63225878470707) (lf 102158438002440724053245970) (lf 1056863)) (node (node (lf 50029859659795) (lf 16241279043) (lf 50029859659795) (lf 50029859659795)) (lf 94298575369917379513745432) (lf 50033349713947) (lf 3506491)) (node (lf 2214797329) (lf 1581121) (lf 128108608643271) (lf 3424615))) (node (node (node (lf 221195) (lf 131951596797976) (lf 221195) (lf 221195)) (lf 3288702989) (lf 5436448843) (lf 134706483716307)) (node (node (lf 17044108140551) (lf 13825851470) (lf 17044108140551) (lf 17044108140551)) (lf 3825639475) (lf 1089990970954113170) (lf 3350935)) (node (node (lf 120407194820747) (lf 136353804124246) (lf 120407194820747) (lf 120407194820747)) (lf 1531963) (lf 6241869909) (lf 3293509)) (node (lf 1466531) (lf 680003) (lf 66528037642281) (lf 3309933))) (node (node (node (lf 94567664820362) (lf 128653330300956) (lf 94567664820362) (lf 94567664820362)) (lf 35737416605713) (lf 13960339658) (lf 16443662549)) (node (node (lf 100615985504407) (lf 126456051843126) (lf 100615985504407) (lf 100615985504407)) (lf 16443220149) (lf 9003002018649834406036) (lf 3408159)) (node (node (lf 121506572230797) (lf 133056611369066) (lf 121506572230797) (lf 121506572230797)) (lf 1548349) (lf 6376087631) (lf 3211601)) (node (lf 127005338443943) (lf 98531217785703672605851654) (lf 1925227) (lf 3342709))) (node (node (node (lf 936845490254913672) (lf 128653464518686) (lf 936845490254913672) (lf 936845490254913672)) (lf 132503030833297) (lf 132505178595529) (lf 136905574121688)) (node (node (lf 84122774184073) (lf 12885450816) (lf 84122774184073) (lf 84122774184073)) (lf 12416639127) (lf 136903762043093) (lf 3309867)) (node (lf 10805829783) (lf 12953559213) (lf 133606435250403) (lf 3178845)) (node (lf 7046832169) (lf 5436416071) (lf 16175177963) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ea4b4c4af09e9 0x156422a496b8b16 0x165a4b7c46f12db 0x16624b8c3bb0782) (w 0xf324b9c1b30372 0x101c22f4975881e 0x1fd43ce497788c6 0x1b763fa86dc92f3)) (q (w 0x25f60bd897b8e52 0x5ea4bfc7f50e51 0x15540ca8981824a 0x260e4a5888511fa) (w 0xec4399c6c70e65 0x261e3f387e4930b 0x1f9c3e349898e5a 0x99c1d847c78fca))) (q (q (w 0x26362bf85a69317 0x1f8a4c7c5050799 0x1f9c3c649918dba 0x264e2b987e58fca) (w 0x156c2b949958cea 0x16d43384997832a 0x250c09288f49333 0x267636e878a9337)) (q (w 0x267e36487f30d41 0x1e2a4d0c7f50fc5 0x1fd43f949a38fea 0x269e350878b134b) (w 0x25e43f149a98ae6 0x16d44cc85971357 0x1c6e3fa871a935b 0x11ec40249af8f16)))) (q (q (q (w 0x1e2437749b19102 0x26ce1e481c50e7e 0x16744dac6c30f41 0x26964d287e2936f) (w 0x26ee4cc89b98d42 0x14c24d0c9a10e19 0xf3c23149bd885e 0x27062798462937f)) (q (w 0x118a4e1c2070bb9 0x25d423049c587e2 0x27261f183cc938f 0xf324e5c7f50f89) (w 0x1b1c37249cd8902 0x1cec3f087bc939f 0x11822fdc3c90bf6 0x1ff435049d188ca))) (q (q (w 0x1a8436387fe93a7 0xd9443046e58dca 0x275e1e7846093ab 0x120423049d989ca) (w 0x27764e6845893b7 0x118a4efc0e509f5 0x156c43c49e18862 0x1e2c2b949e38aaa)) (q (w 0x6fc158801093cb 0x1c1e3f6870693cf 0x176a4f4c31105dd 0x13ea4f5c40b0b46) (w 0x1e724f6c407081e 0xf323cec6131396 0xb3c15949cb880e 0x91c124869493df))))) (q (q (q (q (w 0x27ce38d872893e3 0x25d24fac5ff0c45 0x7942d449f78996 0x22ec46989090b8e) (w 0x1a1a0f2c911121a 0x196432449f98a0e 0x27f62ff85ec93f7 0x21aa4ffc5d10cfd)) (q (w 0x42500c38f071a 0x1e4c3c84a03913a 0x1d6a503c731140b 0x1ab4438475b8f96) (w 0x282e35688309413 0x21423aec7930eb9 0x1b043884a0d8d5a 0x1c464ce85708d83))) (q (q (w 0x1dd2507c55d10f1 0x28463c587758fea 0x1c72509c6c50e3d 0x285636f871d8fe2) (w 0x23a2509ca130ef5 0x1ab44824a178d5a 0x228645080109433 0x4250dc8950021)) (q (w 0xfbc22c48919122 0x287e3fc86a0943b 0x263a510c4311201 0x155c481498f8a02) (w 0x52c00581489447 0x21d42b289228293 0x159c2b188768297 0x4fc008414b8296)))) (q (q (q (w 0x1fd43864a25827a 0x28a64c48674944f 0xd32515ca270e51 0x1b1438a4a2d8526) (w 0x28c63f3876c945f 0x28d62748a338dc2 0x1f8c51bc7f50ed1 0x28ee36086e09473)) (q (w 0x24fa446c88d0021 0x28f648188d90622 0x44a51fca370f15 0x1b143714a41866e) (w 0x290e28386828dc7 0x71438c87ef0dd1 0x1b143c88570948b 0xa8c35c87088d8b))) (q (q (w 0x22740e946b98dda 0x227639b83c88e13 0x1afe0e286bf0de1 0x191a378c6590d05) (w 0x15fc2f74a478cb2 0x292e3fa87549493 0x1fc43bb4a4d8f16 0x1182528c76b149f)) (q (w 0xf8c2304a5387de 0x295e32c867e94ab 0x296635186ab1221 0x296e35686a51221) (w 0x77c52ec5cb0b5d 0x136c0b080b694bf 0x159c4354a6185ba 0x283c43b4567917e)))))) (q (q (q (q (q (w 0x15942b08932941f 0x10c42984a0f941e 0x299624a894294c7 0x1a841d7897f0fe5) (w 0x218c1b288fa94cf 0x29ae2da859a94d3 0x42536c8890021 0x156c43b48999132)) (q (w 0x15dc43f4a6f8aae 0x156c539c88314e3 0x29de2ad886894eb 0x13da53cc9cb0c51) (w 0x18a253dc501094e 0x176a53ec203040e 0x29fe31386250822 0x18a23fec7930ff9))) (q (q (w 0x1f22540c40f0826 0x172420c4a838d86 0x9442f84a8588fe 0xf2c2454a87848e) (w 0x2a2e3fa87ae9513 0x1f1e30987c70ced 0x1f4a546c3f308c1 0x12c03b4a8f8fce)) (q (w 0x1f3e3fa87ce9523 0x1eba549c3f108c1 0xba3d7c3ad12fe 0x128c1e6497f87e2) (w 0x1f443f8870e952b 0x3b40748010952f 0x2a6e20d89be9533 0xeb454ec9f30699)))) (q (q (q (w 0x2a863f686ae953f 0x2a8e0e280030dce 0x1f42552c64f0ce9 0x105401b47d18fe2) (w 0x2584188890a806f 0x1ac43578002954f 0x1ac620383fa8d5f 0xa4c364870d05e1)) (q (w 0xac23046c98fc6 0x118c358845e9553 0xc3c18888428d63 0x22dc18888ba9557) (w 0x2abe23f83cc955b 0x19d2363c6c70e41 0x7042c14721862a 0x1b0e36187128b07))) (q (q (w 0xbba558c43308c5 0x10bc23145938b26 0x189c20884889567 0xc441d84ab58c4a) (w 0x2ae62da8676956f 0x21d255dc5ff0bdd 0x10bc55ec5590ab6 0x19343494abf93c6)) (q (w 0x1a7c1b28a9e9583 0x19341af8696953f 0x2b162ff86929587 0x209a54fc29f153d) (w 0xc444384ac78ab6 0x2b2e2ad886c9593 0xf32566c29f0c79 0x2b462988acf8a96))))) (q (q (q (q (w 0x19aa53bca770021 0x28ac1784ad389aa 0x18dc2fa8ac09457 0x2b5e2ad886a95ab) (w 0x1ed256cc55b10fd 0xb7c34947b58f96 0x1b0c3d04adb8d32 0x2b7614f834c8d87)) (q (w 0x1ec256fc5f50d25 0x11fc23047b18fe2 0x2b8e30f860695c3 0x17843e987e70f65) (w 0x172431147d38c6e 0x2b9e2fa85e095cb 0x18a2574c5f50c45 0x136434c4aeb84ba))) (q (q (w 0x1cdc3f6876295db 0x1d363f6874c8ec7 0x262a577c42f0a75 0x198c34b498b8d3e) (w 0x2bce231890095e3 0x244257aca370f89 0xf942304af7862a 0x156c1cc887095f3)) (q (w 0x2bf61f184fa95f7 0x1e7a57fc4af0a75 0xfbc2314b018fce 0x2c162ad88709607) (w 0x2c1e014802d09f9 0x13dc584c4d30799 0x289429d4b0b93da 0x156c4828871160e)))) (q (q (q (w 0x2c3651188950aaa 0x118a587c3e308b1 0x2404588c4a31392 0x2c342aa8559120a) (w 0xe6c5824b0d9446 0x288c44a83ef03de 0x240257dc02d15f6 0x2bee57d8b138ab2)) (q (w 0x12c427e80e91609 0x2412582cafb1446 0x445828b158aaa 0x28844824b05912a) (w 0xa42510c5550ab2 0x28845824b1783a2 0x27dc27d4b05961a 0xa457d8a23160e))) (q (q (w 0x2c4c57d8461160a 0x189c10685da93ef 0x13541e64afb8c46 0x2c4c2178b14960b) (w 0x156c5128870961b 0x14bc51184fd07e2 0x14444a843b087a 0xfc427e4b0d961a)) (q (w 0x13ec20a897e9627 0x12c44e483cd1436 0x14d24bfc4310946 0x102458cc3cd09a6) (w 0x25fc58dc4fd09ee 0x15644808b0d13ee 0x27de20483cc92ff 0x25fe58a897f1445))))))) (q (q (q (q (q (q (w 0x2bce4bf855915e5 0xe1a586c4cd0799 0x7341464b1d85a2 0x2c34585428d851e) (w 0x117c147c3e30a6e 0x240443883f1144a 0x15542ac855b120a 0x22544bf8af31446)) (q (w 0x2a6451089c092ff 0x24042ad8871112a 0x4fc29d897f0ab2 0x156c4388a991442) (w 0x242a44ac97f112a 0x17824bfc9090aee 0x14422f4a2195aa 0x16cc326867e944b))) (q (q (w 0xc1c2d9868695ab 0x2c7e167833a95e7 0x19fc34182110bb1 0x225644a8b149643) (w 0x118258ac7b50bc9 0x22545114b238812 0x20a64148010912b 0xf240018aa10e6d)) (q (w 0xa5414e8aa28e6f 0x71e0e38010852b 0x1a6214ec25d0c55 0x13543494a2386be) (w 0x23042ae88c29543 0x22dc187882a964b 0x2ca62ac88be964f 0x15ca595c40907ed)))) (q (q (q (w 0x1442314b2d88f6 0x1e4c3e64b2f8306 0x2cce25784f69663 0x19124efc98f13bd) (w 0x12a429a8b3589b2 0x2ce62178458966f 0x2cee2eb85030cfd 0x2cf633f82110d05)) (q (w 0x2cfe27e840909ed 0x181a35cc6b90389 0x1a4c32282510bd2 0x26742b74b418d2e) (w 0x14f45a2c17b1687 0x12bc57f8531022a 0x1594061817a968f 0x2d2e2d285829693))) (q (q (w 0x19d25a6c7f10dbd 0x15ba4d2c6a1134a 0x293c3fb4b4f934e 0x2d4e350852116a3) (w 0x107620e84230e6d 0x2d5620884070b5d 0x14d429880510875 0xb5c12881d296af)) (q (w 0x2d663418b3d0d26 0x28a63538a290759 0x2d6e2f383470c79 0x2d7627984f109bd) (w 0x19142d9864d0ce1 0xa0c3124b5f8b4e 0x9c206803896c3 0x18a2107c20f004f))))) (q (q (q (q (w 0x28fc2b94b638b8e 0x2d343bb4b6589d2 0x125c24787368eef 0x1fee3fd86a0969b) (w 0x1e863d08b678f96 0x19dc12e85b30c51 0x14925b4c31d0762 0x274a5b5c4210232)) (q (w 0x15ca5b6c77b0f26 0x45c0bd4b6f933a 0xf34251843896e3 0x2dd61f784fc96e7) (w 0x15ba5bbc41b08bd 0x2de62918a119422 0x1dec31b87930fa9 0x1af4393875296f7))) (q (q (w 0x1e425bec0030856 0x11dc3094b319662 0x293422a45b78b6e 0x28bc3b84a4d8ae6) (w 0x28ec1784a2f85e2 0x22ea5c0c17b16ff 0x18040e94b83850e 0x2e1e062882a970b)) (q (w 0x1a8c5c4c5ff1195 0x2e365b7817a9717 0x2d3a5c7c46f0c25 0x28d40bd4b918a86) (w 0x1525c9c0d1146b 0x11ac2b94b9580ae 0x15cc23788ca972f 0x1fd43c585ff1733)))) (q (q (q (w 0x20aa3f9c6a10fe6 0x1ff43b84b9b831e 0x2e7627487fd8d42 0x1a825cfc6e51301) (w 0x2e7c45c47f78fee 0xde44254ba190d6 0x1a5c5d2c5431747 0x20ac05c810c974f)) (q (w 0x2e9e29e8ba69753 0x20aa3a0c7410791 0x3e40c28bab821a 0x2ebe32f8644975b) (w 0x63c5d04bb18afe 0xe445d9c86b0ac2 0x1b96372817a976b 0x39c0778bb51055))) (q (q (w 0x2ed626a84f70172 0x15045be8b6d0a4d 0x1c9c3b3849f16f2 0x2fc05d80030d7a) (w 0x14044158bb3031e 0x177c44388bd09ee 0x4942aa84e10982 0x20aa05fc8b910d6)) (q (w 0x2fc05c80e71766 0x2fe01d844b0732 0x232c2da87a10b2d 0x2ede073882a8f43) (w 0xabc15680bf0021 0x18b44448bb50c92 0x2cf45c28b20817f 0x1a0a5dac2a9170b)))))) (q (q (q (q (q (w 0x26c5da8bb993de 0x196c27f864909ee 0x165c4d58676976b 0x26ae46388cb0b6a) (w 0x22ea386c9a30e19 0x17fc4d549a39402 0xc5427e83cf1777 0x2ef42788462977b)) (q (w 0x15d445b85011056 0x2ab2278c65f0c8a 0x2ef62ff89ab0712 0xb4c425855109bd) (w 0x2ef45d082b30316 0x2e862aa888910d6 0x38441583151775 0x13d41e788b71742))) (q (q (w 0x13c427b809b0172 0x197c32486450aea 0x2fc4448bb5119e 0x1e742cb40bf9186) (w 0x2d3a3cec5b509e3 0x21ac5d9818f174e 0x186c33f4ba1818a 0x2fc1fd8462976b)) (q (w 0x16d423787c6817f 0x157c0d087f28f8f 0x20ac07981711346 0xab40778bb29777) (w 0x1924415809b1776 0x13d405c84d50a02 0x14245904bbb89fa 0x2d925d0cba11056)))) (q (q (q (w 0x13a25dec0c50342 0x16cc33f8509170e 0x1f9c3b6879f0b2e 0x157c45b86a10ff2) (w 0x1db632d88c707ae 0x2c840c785091055 0xe642af886b0fe6 0xbdc2e986808f3f)) (q (w 0xa943cf860103a6 0x15d432d88890eda 0x1db632d86450c92 0x1e7e2da846f09e1) (w 0x2e723b8c7930ee1 0x1e7c5c447f381a2 0x15d43fcc5f507ae 0x279a5c3c65f0c8a))) (q (q (w 0x2e1c4604bbf8456 0x1e844634bc1919e 0x23043b68bc08f43 0x2fc45f83f91776) (w 0x1ffa05fc8c71186 0x1a841a8876d8d8e 0x2f062a585309777 0x10cc00840bf817e)) (q (w 0x13d427b83f90136 0x2f162f48bae9787 0x21aa5e3c9bb1195 0x2f1405f4bc9872a) (w 0x1c5e39a8716817f 0x2f2e35082f10ffe 0x22ea5e6c0c5062a 0xac27b4bcf96d2))))) (q (q (q (q (w 0x119422c4bd189ea 0x2d3a5eac3cf17a7 0x269c2b54bd78342 0x13f25edc46517b3) (w 0xc541e788b701e2 0x20ac46787c70f3e 0x271428084ff117e 0x2ef4415479f97a2)) (q (w 0x2c841c785091176 0x233a3e3c5ff1742 0x118c1e787c70f3a 0x231c2fa845f08ca) (w 0x233a3cec5ff1196 0xf5c3fc846f0f8e 0x231c45b879d117e 0x2eca3cec5ff1196))) (q (q (w 0xe64415886b0186 0x1f1e4448b850a12 0x119423183cf09e1 0x22fa278c5b508be) (w 0x1f1c46784f1170e 0x19243ce82a5055a 0x19142ba879f1182 0x2fc2ff88cb0cbe)) (q (w 0x1e7c59285f5118e 0x197c46586450aea 0x2fc46385f50bfe 0x22fa05fcbc51186) (w 0x2f0405f42ad88be 0x2cc42b540bf978a 0x38443544f18c26 0x2fe5d880be8f3b)))) (q (q (q (w 0x2fc2ff86a91195 0x2f441fc84f4817f 0x1f1e3c5856a8f3f 0x185a3fcc3290d0d) (w 0x2c042cb4b8588de 0x2fe05f83cc970f 0x20aa5d0c19510d5 0x133c5904bb38656)) (q (w 0x2d9c3e44bc18996 0x184c57a84e496cf 0x2bd6354846f07ae 0x15cc18380b91759) (w 0x1dbc3c7867709ce 0x184c3e487cb0fd2 0x2eb65e080be8fd3 0x26b44d582c70ca9))) (q (q (w 0x1e643ee83cf0afa 0xf2439f878908c2 0x22f4232847708ea 0x1aa446388c5110e) (w 0x2bd445f87e91196 0x1aa45d688cf0b6a 0x17d42ef862d1196 0x13442608555091a)) (q (w 0xf3425288c10996 0x1fa62ff88c7017e 0xf324d5c0d102f5 0x2bd646189ad8952) (w 0x13923f4c0bf0fd2 0x1e243ee4bad8ffa 0x2f061e486550e7e 0x139a5e2c5b50b2d)))))))) (q (q (q (q (q (q (q (w 0x1a1a5eec78d1462 0x2f7e2e785a9040a 0x191a5f0c4cf0799 0x7842d44be385ee) (w 0x2d6434b4be58b9e 0x19641e684cb099a 0x2ece5d988b696b3 0x2f9e4448b59017d)) (q (w 0x2f6239dc73b0791 0x2efc1594be988de 0x10cc1fb4beb83c2 0x169c2d4802d0022) (w 0x73412485dd0be6 0xa941f981ea97db 0x17740e985a70b52 0x16a41f98bea97df))) (q (q (w 0x2fae0e7857f0b4e 0x117c3fa84650f8d 0x16c41e784e50ed2 0x22245f78beb040e) (w 0x1f1e2bf85f30aaa 0x169c2d4802d07ed 0x13c45f9c5b317e3 0x16c25fac8bf08de)) (q (w 0x440f18bf787e6 0x2fbc3e381e38866 0x232c24685f517ea 0x133c32388c10aaa) (w 0xf3425684a517da 0x1fa42bf8be7017e 0x6142b947c79112 0x11940b3878b17eb)))) (q (q (q (w 0x117c027804b0fea 0xfcc27280110ed2 0x2fac10385b1079e 0x2fbc0f1857f0be6) (w 0x1dbc27241e38afe 0x16c43e483cf0f96 0x16cc2ee82070c26 0x78c45f846f17e2)) (q (w 0x2fb43e385431096 0x133c26688c10c8e 0xf3425684a509a2 0x2fc24685f51112) (w 0x2f9c46587e90afe 0x270c2d841e38aaa 0x16cc30947c78b4e 0x2fc0f18af48f93))) (q (q (w 0x1f2e2e3867e83c7 0x78a3f4c43308bd 0x2d6446741e38bfe 0x2fc44481e31716) (w 0x78e32c8692817f 0x36c4e1cb9b10d5 0x2a6644480111532 0x2bd60c981a31345)) (q (w 0xf3c22e4b599016 0x2e2e2ba859688bb 0x15aa5cdc1250a49 0x13d25f3c4e9147e) (w 0x1cfc1e44beb938e 0x2fb62ba86448e7f 0x26e433b4bef8c9a 0x17ee12085fa9373))))) (q (q (q (q (w 0x268a5fcc7e50ce1 0x17125fdc18f0342 0x2ff62cb859d03f2 0x49408c8ba31171) (w 0x125c247841c97ff 0x115427285b9003a 0x1d543b485970b3a 0x1e2c3c987f50f46)) (q (w 0x1a942b58be70f22 0x1d8c1e4475587ae 0x8ac1808bb88ec7 0x26c5e180110be2) (w 0x222427f84f717a2 0x1da61d788ba8457 0x64c45d82871015 0x14243414791832a))) (q (q (w 0x1dee3c9877a8feb 0x106c1a68a130a49 0x74c45c8a870236 0xb441a98b3d1096) (w 0x14f4269855106be 0x196c44481e30d2a 0x145c59280bf0526 0x196c32480bf0456)) (q (w 0x51429d422b879a 0x2ee65e488b8964b 0x1a825e1c54b03c5 0x2f0c461476d8eda) (w 0x8ae1e680bf0456 0xbc25e1c5b30b2d 0x2f1c4634c0181a2 0x300e32f83cc978f)))) (q (q (q (w 0x2ee2602c9d10ad5 0x137a5dcc1190236 0x1db41a64c078166 0x212c45c8bb90edb) (w 0x1a542a8835f06a6 0xa4c1e680bf0d26 0xaca604cc030c92 0x51c116839903a2)) (q (w 0x14ec1ab804f013e 0x26f4217854d0be2 0x30362a586929817 0xf3405f8c091186) (w 0x15544614c099806 0x19246048b291816 0xf3405f88891806 0x15bc4d7834c9113))) (q (q (w 0x300e0298438935f 0x232a604c5ef0bda 0x2eda605c8c7178a 0x2ede45d8aad063a) (w 0x303e33b89890759 0x1d54608c53d0d25 0x1d564628887117a 0x2222609c0d1116d)) (q (w 0x8ae11588cf0d4a 0x22263508b510a45 0x22ec556819d181d 0x303e2d9862496a3) (w 0x25ba60ac3d708a9 0x16cc3384c1787ae 0x13d260cc8cf17e2 0x2ec41154c1b87de)))))) (q (q (q (q (q (w 0x171c311422b879a 0x30761a788b89763 0xae22c0c1c10b01 0x6ec0f542b9837e) (w 0x7be0dd81ee83d7 0xada2c2c1c10b09 0x6f411642b7837e 0x8c60de8230845b)) (q (w 0x7b2117c1bd045d 0x6fc15d41ed8376 0xad60df82b48577 0x8ca159c1bf0565) (w 0x6fc4f74233837a 0x87e0da821e93df 0x17024ccc6a31331 0x163432a45c18b12))) (q (q (w 0x265e35689968cab 0x10b21f0c3bb07c1 0xef4215442d877a 0x10a61de84288857) (w 0x17122e1c5890b85 0x163432b45c58b12 0xa8e0db82a28caf 0x17f20edc1b303b5)) (q (w 0xefc25045fd8b16 0x12761df849c8943 0x87224fc3bf093d 0x6cc0ee421d836a) (w 0xf7e1dd83de83bb 0x15ea1eec3bb07b9 0x6e42bc457b8372 0x15f60dc857c8af3)))) (q (q (q (w 0x2a1253dc0db14f5 0x1a943904a8587ca 0x26062b089808e43 0x2df2596c6a91659) (w 0x155c5b24b7d877a 0x10761de841c96cb 0x2d32526c5591499 0x155c5f34b4d877e)) (q (w 0x2e362ad8b8c97cf 0x2de2278c6a909e1 0x1a9c4f24b798aaa 0x1aee35d800293cb) (w 0xa35ec6bd0005 0x1ad400146b38d66 0xe35b80028d6b 0x71235bc6e70389))) (q (q (w 0x1bac0e246e78dd2 0x1bae37681c48dd3 0xb320e2c6ef0389 0x1ce41e442cd8e16) (w 0xf2639e83c88ddb 0x1a82202c74b0809 0x1fc416646a18ffe 0x10163f38404859b)) (q (w 0x1b6a36ac7930da9 0x1cd436b46db8f26 0x1bbe3f687968daf 0x1b3a385c7ed0e85) (w 0x1fb437946cf8fda 0x1bee3f686fa8de7 0x1aca39ac7ef0e9d 0x1fbc37346b38fde))))) (q (q (q (q (w 0x1bb63f786ec8dcf 0x1ba235ac7e10d69 0x1f8439d46e98fc2 0x1bde3e186f68e73) (w 0xa39dc7c30f51 0x1f0c37540038f86 0xf263e183c88dd7 0x1d1a36cc7890db1)) (q (w 0x1e243c2473d8f12 0x1aee3c486ba8e87 0x1c0239fc7890e7d 0x1c9c35e47018e4e) (w 0x6ee0dd80108d7b 0x420e5c1cb0021 0x6f400841c18382 0x6fe0df8010837b))) (q (q (w 0x420e4c1c90021 0x2294008472790d2 0x1d2e45880108e8f 0x423a7c8ad0021) (w 0x22d400847859092 0x1e4e45480108f13 0x74a008c8090021 0x340e940098012)) (q (w 0x3e00781d2801b 0x15e20e9c3c10af5 0xf042be45798782 0x74e2c381d28af7) (w 0x15ea2bcc5870af1 0x81c4f5457b8b0e 0x1e5e2b289aa8afb 0x30523d4c5650fe5)))) (q (q (q (w 0x293c3ab47c38842 0x1f9e38e834c8fc3 0x6fa17dc2fb13dd 0xeb23f6c00d0012) (w 0x28c32347ef86ca 0x16ec4d947f18972 0x267c39447f38b72 0x202639983ae8fff)) (q (w 0x21aa424cb670c2d 0xe6445b48698732 0x28e427348a590d6 0x45c1a648a98cea) (w 0x1f9c36f48ad86ca 0x22c638b82f08fcf 0x2cd245ac1190f2d 0x133c32549ab899a))) (q (q (w 0xe2c45b49eb8c8e 0x1abc093821c9473 0x112439f889d0dfe 0x1041ec83d10476) (w 0x17842f385210a4e 0x1d6c3da877b08aa 0x22f446287fb13a6 0x181a59ac421110e)) (q (w 0x305634b8b6784a2 0x1f2a60fc3cf0f8d 0xf4439b4c218cb6 0x129460d4c2387b2) (w 0x309e1f98a6c984b 0xec2614c5750bc1 0x15d45f94c2b8ffe 0x30b604e84b897e7))))))) (q (q (q (q (q (q (w 0x22fa617c1ff0d7d 0x245364c3194a6 0x1922619c00d001e 0x16ba61ac293091a) (w 0x2d2261bc5b303aa 0xe2c6094c398232 0x3c45364c139402 0x188c4654c3b81d6)) (q (w 0x4542468534987b 0x310624d841c987f 0xeb2621c3cf08a9 0x3144544c458e66) (w 0x1e8e3bd87a29153 0x10841eb85970a42 0xcbc19a8c32988f 0x1ffe3ff83ac9893))) (q (q (w 0x312e00283fb08c1 0x313e22f8c4d887a 0x1a5c42584dd02d1 0x314608a8bff0232) (w 0x2e02629c4cf0d2d 0x5ec4354b81853e 0x315e1af8a6698ab 0xc1c5db831d1755)) (q (w 0x1f1c4634bab9176 0x316e05c84fa98b3 0x184a62ec0c509cd 0x28ba62fc6930bea) (w 0xfc2934a2f853e 0x22a618a88a898c3 0x1eaa631c64d0c6d 0x1af43d64c658e7e)))) (q (q (q (w 0x18dc5f9867098cf 0x31a62ff8c0897e7 0x31ae37387a70b81 0x13942f087b50edd) (w 0x125421083d70aee 0x31be4eb84e898db 0x13dc5e8809914d9 0x31c6298853500a2)) (q (w 0x26fc2724c738946 0x22dc071810a937f 0x22e4536829f0062 0x3162071c13b0272) (w 0x117a62cc3cf07ae 0x4f45364c758a5e 0xb5c6194c77827e 0x1a4c34b860318f3))) (q (q (w 0x31ee3318b3d0d06 0x198c60acc150d25 0x31fe08a853498fb 0x1a4a5d9c7971765) (w 0x106c2984c818cc6 0x1d742758455091a 0x320e50f89d31462 0x1a62642c48d09ed)) (q (w 0xb7c3354c8785be 0x2dee5bd85209913 0x19c4645c5b30c45 0x2a3c4c38bf2991b) (w 0x1a625f9cbc7143e 0x2d9a644c6931912 0x14f46088697017e 0x2f645b3c3cd0cbe))))) (q (q (q (q (w 0x2f66465846f119a 0x25bc1ec80411699 0x23142108b350bce 0x1fdc3d8846f110e) (w 0x13d259ac9d30eba 0x14841e78c8f891a 0x2f665ec88be9923 0x1cfc0e983d509c9)) (q (w 0x19140e286ef091a 0x8642ba83170d6e 0xe042f285e11176 0x1a5c42585f51172) (w 0x15042a18c11174e 0x221c45e88c50a7a 0x163c2e04c93919a 0x1bb432287a70b02))) (q (q (w 0x14842018467091a 0x130432f8c930ad6 0x28143388201079a 0x28c44c38a4f0f62) (w 0x287c3fb89d3134a 0x22f446288c90842 0x182446688c3117e 0x2bec23287549927)) (q (w 0x15d42bf863f118e 0x302411580bf119e 0x233c6498755817e 0x230446688c3117e) (w 0x13940938c229927 0x1914149848d069a 0xf3410d857513d6 0x22e41af85e50bc2)))) (q (q (q (w 0x30445d386970bea 0x231429e8541098e 0x10843268887117a 0x178411d85fc992b) (w 0x1ef464cc5e7192f 0x119c32287390aea 0x15ac246848f08d6 0x1ec45028c950a42)) (q (w 0x274c3638a31149e 0x10843508a1f0fee 0x193430488bd118a 0x32543aa88c8992b) (w 0x230c45f88c11926 0x17d46144755919a 0x129460886451927 0x2eba64dc3cd0cbe))) (q (q (w 0x17d42f083cd0aea 0x15ac24684650c46 0x19c42d98c9b0a42 0x261c52787b1140a) (w 0x108450f87f713a6 0x68418e8c449937 0x178445d882b0f72 0xd7c1c085750166)) (q (w 0x1a5c32284df0bea 0xf3432f84a51822 0x1ee629e85431096 0x292c3ba8c9108a9) (w 0x30ca622c56b0f16 0x188c31385cb0496 0x311634a8c4508ca 0x119c3b1c763093d)))))) (q (q (q (q (q (w 0x14942b5808f08d6 0x1edc3bd8a050a42 0x2332648c5f50bc2 0x12941e64c9b9936) (w 0x232464fc22b193b 0x326e46688cf1936 0x2b1446484210f71 0x10842904ca18a7a)) (q (w 0x1a541688c449947 0x15d42c084211922 0x8ac32286491192 0x32841e684c1094a) (w 0x1d542708c9b0c9a 0x233c45e88c517b2 0x2f6646688c3117e 0x2e9629e8ba50d31))) (q (q (w 0xf5c463857f18b1 0x3116115848d09ca 0x1af25f9cac117e5 0x17942938045010e) (w 0x318435e4c598842 0x15e431e8089083a 0x1e645f985f518b2 0x150429f873f0e82)) (q (w 0xf5c1e883d90a7a 0x281427284e70ad6 0x28c45478a4f0f62 0x11bc50f87f713a6) (w 0x221c45e88c51196 0x2fce4608495117e 0xf642a08c590e81 0x1394273852107a2)))) (q (q (q (w 0x1fdc5188a4f0f62 0x23242608421143e 0x23142fa85ff079a 0x139a630c887117a) (w 0x28c4183831d1752 0xe0445d8a1f134a 0x2b0434c884b09ba 0x14f42a18c111912)) (q (w 0x233c24a8c610c5a 0x10845a94ba9917e 0x1484226856a96a7 0x28c45278a0509ca) (w 0x318650f87f713a6 0x230424a8bf31752 0xf825d4c8cf117e 0x32464b783e18036))) (q (q (w 0x22e41af8237069d 0x19445d38697038a 0x14f444388c50c9a 0x326c28c86369937) (w 0x3244210851d0af2 0x1bb439f87450f32 0x185c2da85bf0b7a 0x150445e88c50c26)) (q (w 0x1a84363846f0a7e 0x274c3ae8a1f151e 0x2eaa648c99f0f8a 0x1a6426e89a50702) (w 0x2eae6088c891582 0x233c3168c910bea 0x150c425853d09c2 0x16cc0ea85a89937))))) (q (q (q (q (w 0x22e414f867713d2 0xe5445b8aad1176 0x328643583991402 0x11ac020806b0e6d) (w 0x16cc2d383cf08aa 0x149c24d862f0ce2 0x15dc4638ca118a2 0x17d42f085e5079a)) (q (w 0x108444388bd118a 0x314631685df0b0a 0x14f4467862d1755 0x23225d5c5431096) (w 0x2eac652c5ff18a2 0x261c52787b10eba 0x287c3fb89d30e2e 0x150429e88cf0d42))) (q (q (w 0x22fc64d88cb0a7e 0x8042e04bab9752 0x18bc4d286711937 0x329e50f89870aee) (w 0x1ce43d387bd1932 0x10845a984930dda 0x13ea3dec7f70f62 0x328433b859f176e)) (q (w 0x2bec3c882870b66 0x23242ff86270c46 0x119c238880b0f7a 0x28142b5846508d6) (w 0x274c5a78717130e 0x22f446286a1143e 0x32664678be91196 0xe6445c829f116d)))) (q (q (q (w 0x2ea45d58c989953 0x15dc2f04ba9917e 0x17d42ff88c90842 0x326624a8c609757) (w 0x2ea64618ba917b1 0x13da5ecc3ad1175 0x15441e64cab81c2 0xe04657c699195b)) (q (w 0x62c0ca884b1176 0x32ce08a81829963 0x384655848d0a46 0x212a65accb110d6) (w 0x32be08c8bff195e 0x32de655817510d5 0x293c5028cb50ae1 0x148265ac7f713a6))) (q (q (w 0x15fc24685ed0836 0x12946034cb98456 0x2fa44654c078cbe 0x32f635f87c09977) (w 0x233c64884e117e5 0x32225f9c8bf1196 0x2fcc2fa8c1109aa 0x23325f9c53d0c5a)) (q (w 0x22fc65d8bf316ce 0x15ac2338c5096cf 0x281438b89870f62 0x287c3fb875d0ef6) (w 0x130426989d30d42 0x233c2ff83cd1192 0x212c1c1869497e7 0x22ec338819d0c9a))))))))) (q (q (q (q (q (q (q (q (w 0x9fc14385b31866 0x202c3138623050a 0x261c2b5846508e2 0x274c50f8b4f140a) (w 0x2a862698aa098a3 0x2fce4678bf318a1 0x1fdc3d88bed0bc1 0x2fec2b74bed8842)) (q (w 0x197c2658bec997f 0x17d405f88c9079a 0x330665c8afa97db 0x23242108cb30a49) (w 0x21ac23280e11982 0x293c5028cb10ad6 0x32ce3fb89d3169e 0xa14661c27f1865))) (q (q (w 0x14345f68cb2998b 0x23345f68aa10a2a 0x2ea45b388bf17e6 0x1ec46524bed9186) (w 0x1d743bd8717130e 0x274c3508a1f0fee 0x32965508c8897e7 0x2fce467862d17e6)) (q (w 0x68418e87af0bc1 0x263c322882b0aea 0xd7c1c088bb0eaa 0x108432f84cb0d2e) (w 0x17d405f88c9079a 0x233446188bf119e 0x1ebe55083cc8eab 0x150c4258bf30eaa)))) (q (q (q (w 0x2fb429e85410a7e 0x230c45f8ba916ce 0x2d9e5ad85268eab 0x1ef25d4c1a11055) (w 0x1ef62b5846b08ce 0x26925f6c1a10759 0x1cfc0e28651062e 0x185c2df85bd04c2)) (q (w 0x1fec541846f0c26 0x1d525f9c53f0a82 0x22ea659c5170896 0x2fcc24a84e71826) (w 0x18b464485f51922 0x2fd465983cb0ee2 0x14f423789d3140a 0x22f444388cf17d2))) (q (q (w 0x27425e4bf3918a 0xfa4648c4fb09ea 0x331e2e485a69967 0x17fc6284cc987d2) (w 0x2ba62d98ae898a3 0x281462887bd1191 0x233c45e88c513a6 0x32ca3decbf31196)) (q (w 0x15d431c4c518796 0x6ac5e7882a9967 0x1194238880b0352 0x33243aa81850ae6) (w 0x17fc5d58585118e 0x281431685170896 0x32225d5c8cf13a6 0x332e3aa8bcf8796))))) (q (q (q (q (w 0x6a46654ccd830a 0x33342b984711016 0x2da45c14ccb8896 0x11c44058b698c4e) (w 0x20ac5fd857308ca 0x18b428b8bab1996 0x2e0e46789d3140a 0x17d42ff8c591191)) (q (w 0x20aa5d5c887117a 0x11c440581a916d2 0x1d540c2857308ca 0xf443a08bab179e) (w 0x125427384e507b2 0x261c3d88b831182 0x1dc43bd8a050e66 0x274c3508a1f0fee))) (q (q (w 0x145c22588bd118a 0x150429e88cf0c5a 0x1ef42a1884b0a7e 0x169a3decbf31196) (w 0x2e0e2bf8b6987d2 0x13ea5d5c0e709f5 0x10844644bcf87d2 0x31662bf8cc897e7)) (q (w 0x332e20584070c45 0x333631384110c49 0x21ac667c0e109f5 0x327c6658ccd0f22) (w 0x334662c80be993f 0x30221f0c3e108a9 0xa1c3144cd38afe 0x335e26083cc99ab)))) (q (q (q (w 0x2fec4158505196d 0x11ac233876319ae 0x2814292856b011e 0x274c5a7848d149e) (w 0x23242108b530fee 0x138445e88c50bfe 0x15ac2328cc0996f 0x1fdc4e98a4f140a)) (q (w 0x232c3de88cd196e 0xe645934cc197d2 0x21ac45d8677193e 0x1e4414385b30826) (w 0x202c4678ccd0c46 0x28142b5846508e2 0x287c4e98b4f130e 0x232c65b88cd1982))) (q (q (w 0x3232593c7bd17d2 0x11ac2338763098a 0x14942b5808f08ca 0x274c4c38a4f140a) (w 0x10845a98a1f0fee 0x138465b8b271192 0x1ef446788bd118a 0x14923b1cbe91196)) (q (w 0x7420e86af007e 0x1e642bd84e90b3a 0x15ac233873f113a 0x28c45808a4f140a) (w 0x125c50f87f713a6 0x10761eb8c61091e 0x2fa45c4457b918e 0xf6400b84e8964f)))))) (q (q (q (q (q (w 0x11ac2338b4d1713 0x14942f2856b008a 0x28c452787b1140a 0x108450f87f713a6) (w 0x23142fa8b271192 0x1d8c4608c61110e 0x10742bf88c6964f 0x177c11583fd1812)) (q (w 0x112c44388bd118a 0x318424688cd0a2e 0x2e2401f86ae883b 0x15ac2358467113a) (w 0x28c45278a050a4a 0x108450f87f713a6 0x123c593841d1192 0x1d8c4608c61092e))) (q (q (w 0x1ef444388bd118a 0x189c3c88868883b 0x2c9e4c688c88ec7 0x2fa646c57f0bd9) (w 0xf8421088c91706 0x16cc2de86ed0e8a 0x22f446285f50c26 0x334a5c1c8c709c2)) (q (w 0x2e0c1f08bf30896 0x138428b88cf118e 0x1bb43a288cb08de 0x19525c1c8bd118a) (w 0x26645f9c677058e 0xf243ed8b830b6a 0x2a0c5fa875507fa 0x1fec4c3875d140a)))) (q (q (q (w 0x232c2378a1f13a6 0x233c22588bd118a 0x107429f85410a2e 0x19125c1c7bd119a) (w 0xf3426a8bf5894a 0x17842ba8cc90f72 0x17d466888c90842 0x327e0f085ae8f73)) (q (w 0xf342e58aad07d2 0x193432f8c33134a 0x30441c283810706 0x1fdc3d887b90d32) (w 0x233c2a1884b0a7a 0x10745c187bd119a 0x2fd632f8bf48f73 0x2f625f9cbf30ce1))) (q (q (w 0x195434b82cb0702 0x1a8439989a50c9a 0x6a401a8110996f 0x2edc18e882b0a0a) (w 0xee25dbc3071176 0x6ac1438cc18702 0x202c65b8307176e 0x164422a84710ad2)) (q (w 0xff41e487db17e6 0x10842f08bf5079a 0x17d42ff88c90b02 0x14f446688bd118a) (w 0x150c425853f0a82 0x1fdc3d88a1f130e 0x32de46389d30eba 0x68c3aa8bb71015))))) (q (q (q (q (w 0x1d5645d88cf030a 0x15cc1d784650539 0x269433885b30eaa 0xd7c1c0864d1176) (w 0x281465b86991822 0x287c4e98733130e 0x112c5c187b90d42 0x212c29e8517119e)) (q (w 0xa763de841d0a86 0x1d56272851912dd 0x231c0e98b35164d 0x231439f8799119a) (w 0x2fcc2d983d7117a 0xf3c1e883c90fb6 0x28c44c3875d0eaa 0x22f44628a1f13a6))) (q (q (w 0x30623dcc53f0a82 0x1e6439f83fd192a 0x10842f0857503a6 0x23142fa85ff1192) (w 0x14fc2a0844b117a 0x1ee446588c7119a 0x1ef420e829d1182 0x1ec450f8987119e)) (q (w 0x332c64f4b278fee 0x26941e685cb155a 0xe0c326865f1866 0x1a6460883850702) (w 0x150c425853d164e 0x1ee446588c7119a 0x1ef420e829d1182 0x17944644b27919e)))) (q (q (q (w 0x307259ac5f50bfe 0x2cd434c8ba506be 0x11542358b4d0082 0x139428c851b1712) (w 0x1b1c51887b10eba 0x1a8450f87f713a6 0x1ee44658b2707ae 0x221c462829d1182)) (q (w 0x10742a0853d119e 0x1984323429d8f7a 0x1d0403486bc883b 0x2d5a3dcc46b08ce) (w 0x2c9e22587bd8bfe 0x7dc00a82eb03b5 0x16e4202859b0cee 0x231437b83c908d6))) (q (q (w 0x7de4c38b01117a 0x123429e8b271185 0xf5c50f8a3109ca 0x11142208454880b) (w 0x189466284888b37 0x16cc64483cb0c46 0x1a4c32682df0ce2 0x1af237bc8cf0d32)) (q (w 0x2e0e22a8043002e 0x12845dbc62d0ded 0x10142cd81f70eca 0x139427484c30116) (w 0x274c51889870eba 0x233c22583d7143e 0x7de460853d053a 0x70c10086551349))))))) (q (q (q (q (q (q (w 0x1e9c3ee8bf30b82 0x287c4c386ed0e7e 0x113461485a68387 0x1394202c5c9079e) (w 0x70c26084c3079a 0x231c30488bd118a 0x1fdc3d88a1f1462 0xda418d81c48cab)) (q (w 0x30cc1d783b1057a 0x97414382851176 0x178a608c887118a 0x9ac11b834b0c62) (w 0x22e445d83af0636 0x1a5c1af837306f6 0x19c433b8c330c9a 0x304431485b30b96))) (q (q (w 0x1cfc38187810a92 0x22f446286ed0e72 0x304640586090a7a 0x13942e483cf0b4d) (w 0x306626084c3079a 0x195431685851822 0x231c30285ff1192 0x28c435086c70e66)) (q (w 0x1fdc3d88a1f130e 0x11c42b484650bea 0xa74467846b08ce 0x2c9a32ac1f71182) (w 0x70c1fe83cd0952 0x233430488bd118a 0x32c06488a4964f 0x178421286bb114b)))) (q (q (q (w 0x169c2e085750f56 0x172400f83cf0402 0x139c27289a50ce2 0xf1426184c7079a) (w 0x221c45e8b270982 0x28c446386090a7a 0x1fdc3d88a1f130e 0x17062ff88c90bea)) (q (w 0x62c3d5c19d1345 0x13a424c8b82964f 0x1e1c39c83d109ca 0x30643c3c5490f02) (w 0x23142e0862d0b0a 0x231c4618887117a 0x17fc3ae8a1f1462 0x274c5028573164e))) (q (q (w 0x1f642d98bf28b83 0x231c0e986ef0b4e 0x319c6534c118aea 0x4c40c14c198932) (w 0x30a60bb886b183b 0x304460c84e70172 0x2cd42f083cf0082 0xf1c220859b1712)) (q (w 0x2c9c42585c10786 0x221c45e85ff1192 0x261c51886091186 0x1d743fb87b1143e) (w 0x28142b981850bea 0x2e0c3b345c193a6 0x1394274808b0942 0x232422985e08943))))) (q (q (q (q (w 0x261c2468b5f0afe 0x23343fb87b1143e 0x19542e04c19879e 0x7dc460829d119e) (w 0x11ac1e884a08b83 0x2e40c28c288cab 0x70a633c4e71853 0x1d7432a8609118a)) (q (w 0x221c50f8a3113a6 0x30642734c95917a 0x15cc1e78c291822 0x1124222859b1096) (w 0x231c4618c950a8e 0x1d7450f89871462 0x112c5db89d3140a 0x230429e829d119e))) (q (q (w 0x170450f898703ee 0x16bc1018c32976f 0x16cc31283850706 0x13943388699079e) (w 0x151426184c71096 0x28c44c385c1176e 0x230429e88cf143e 0x26320fbc1f7118e)) (q (w 0x30cc1e685cb1996 0x292412382df0cbe 0x17062ff86990d26 0x2ede09c84350a6d) (w 0x30661e684a90455 0x32563388c9b0ce9 0x325251cca391175 0x29b264dc6ed0f4e)))) (q (q (q (w 0x330445d4ca7813a 0x32de30b825d074e 0x212c3c38cc18892 0x22f44628307164e) (w 0x33160c2846f110e 0x22f44628b270f0d 0xe0c6194787910e 0x2b0434b860319a3)) (q (w 0x22dc2d781e10c9a 0x30a4273863305e2 0x151c2cd884b079e 0x19dc2d987870a7a) (w 0x1c5c4618cc5134a 0x287c4c38a310d42 0x15cc3fd8a830eba 0x335e23789d3140a))) (q (q (w 0x3e418381111055 0x104c27386770172 0x169c24685b3082e 0x15fc1e78c4516be) (w 0x22f466b88cd0942 0x287c4c38a31110e 0x28142b981850eba 0x7dc465846f13a6)) (q (w 0x3e614e88cf1182 0x1784614862f09cd 0x151c22484411096 0x230c66289a50f0e) (w 0x1fdc3d88a1f1462 0x15cc3fd8a830eba 0x1e1e23789d3140a 0x1e0639c87810a91)))))) (q (q (q (q (q (w 0x11242208c110bc1 0x22f44628b270f02 0x3046246864496bf 0x195425083cf16bd) (w 0x231c07c88c90f0e 0x261c5188887117a 0x1d743fb87b1143e 0x11bc4e98a050ae6)) (q (w 0x233c46081f71196 0x18bc25040f9853a 0xf5c4cc87a109ca 0x221c45e80f90b1e) (w 0x11bc460829d119e 0x1d7450f89871462 0x3e60fb88cb13a6 0x195631b85750b4d))) (q (q (w 0x15142618c671095 0x28c4502857301f2 0x232c2378a1f13a6 0xa7446188c103ee) (w 0x18dc048849c81f3 0x135463940918c72 0x7de2ff8ac51912 0x10b622a80430859)) (q (w 0x15ca3c3c98f1055 0x107c3c08b27089e 0x15dc31b85e10c9e 0xf341fe8cc9118e) (w 0x16145ab848d0946 0x1bdc2fa85ff1192 0x233c22588bd118a 0x261c54780f90a7a)))) (q (q (q (w 0x28143fb87b1143e 0x18b414e88c313a6 0x212c6608780883f 0x19c418385bd164e) (w 0x261c45e88c5134a 0x6143fd8a83143e 0x2d7e4e98a050ae6 0x7142da873d07c1)) (q (w 0xe0422088bb04c2 0x16f4593884b0f02 0x17d430986170b7e 0x19343288ac10d2e) (w 0x221c45e88c516be 0x1fec541875d0a7a 0x274c502846f0ae6 0xc1c2fa8cb687c3))) (q (q (w 0x15145528c891096 0x15cc0c283e10982 0x18b420f88cb08de 0x3e4270853d119e) (w 0x274c5028a1f130e 0xf8614e87fb1506 0x107e2d989f516ad 0x231439f87dd17e6)) (q (w 0x16f6461853d117a 0x16f4263841f0ce1 0x11ac23784671196 0x14f4467844b08ca) (w 0x107e46188cd095e 0x2a6407680e51385 0x11541e784fd0b7b 0x106c028841f0ae6))))) (q (q (q (q (w 0x233425785310a6a 0x261c3ae8a0507c2 0x3e429e8a1f13a6 0x29b207cc29d1186) (w 0x33241e643e18962 0x17ea0fbc1f70b0a 0x107e30986190892 0x17ee22484410bc1)) (q (w 0x22e239ec4af18e1 0x1af434b821b06f2 0x231464d87410c9a 0x19524e1c887117a) (w 0x130432783cd0b92 0x231c2f288a51386 0xf3c1eb83d9089a 0x212c24684e509ce))) (q (q (w 0x17fc4648b2716ae 0x11ac23386f70bea 0x261c3d88a050ad6 0x274c5a78a31151e) (w 0x233c2258a1f0fee 0x232c460829d1186 0x195631680f917d2 0x22962a78b271095)) (q (w 0xa744618655169e 0x21a4556465581f2 0x16cc3148cd50f22 0x287c4c389a50ce2) (w 0xf342fa840490d3 0x1934262869309ca 0x170426088c910d2 0x22f446288c70386)))) (q (q (q (w 0x287c5188b4f119a 0x11ac23287f70f62 0x15ac238880b08ce 0x2fa446589d3140a) (w 0x2c9c614884a8387 0x2d3c0e183d709d2 0x2d3c4528a1f1462 0x230c46788c10caa)) (q (w 0x2b3a0e1c0f9053a 0x101656289f50b92 0x2b3c0fb850118e5 0x193420285851992) (w 0x2fec41588cf10d2 0x4440c5879c83ef 0x153c01a85051096 0x18dc2468b57159e))) (q (q (w 0x16cc4fa88c90aee 0x233c4d28671060e 0x61450f8987151e 0x7dc4638bfb1056) (w 0x2d4442544058c5a 0x153c2d9828706be 0x27d43b186270d2a 0x38a282c5ff158a)) (q (w 0x106c425853702b2 0x1784593898f0c7a 0x1a5c2fa848d0962 0x20ac0c286f716ae) (w 0x2294464862d17f6 0x193428288c90aee 0x18b40fb88c7080a 0x287c4c38a8f119e)))))))) (q (q (q (q (q (q (q (w 0x188a071c7f70f62 0xfa427a41f78d16 0x2d5c567898f080b 0x193428286450b02) (w 0x38c46684af10d2 0x11c44058bfb1056 0x2d3c502856b08ca 0x112c5f488cb13a6)) (q (w 0x230c0e180f9119e 0x281c2b740e3853a 0x16ba0e1c3ad01f3 0xfa42e48b3f0606) (w 0x263420984f4853b 0x212a282c22b07d2 0x37460e45c1833a 0x2fec0ce882b1096))) (q (q (w 0x280445d886b030a 0x16c420585a88cab 0x1d8e5ee856e8def 0x1fa3cecc8b0b2d) (w 0xfd427d486984ba 0x270e66584f4914b 0x1f7c4b583c717e5 0x7ec16386bf0f82)) (q (w 0x18644cc86770482 0x1e3c3c68a83130e 0x13c62da856b09e2 0x27d2388c71102f5) (w 0x22ea3c7c40f0826 0x1e3c4e14a998712 0x18fc34a49c38bfe 0x2d7e39483b096a3)))) (q (q (q (w 0x12ea5a8cb511811 0xeba5eec5370142 0xe6445d886b0312 0x2c25c4c1d8716) (w 0xc7451c4c298872 0x139251cc82b062a 0x12342724c4587ae 0xf2c2038c9098cf)) (q (w 0x31ce05c8c8498e3 0x321629a848d0c75 0x14da645c41b0a6d 0x12ec00580a10876) (w 0x2b0c1d6443b96ae 0x31cc2914ac3934a 0x33065028572996f 0x232c662c46f1351))) (q (q (w 0x60c06e8ca699af 0x4c429a8537086a 0x6740d0884b1056 0xf324d1c9a3030a) (w 0x1bf410f4ca78a9a 0x3b445246e98dd2 0x33664d385708dfb 0x30cc10489750d0d)) (q (w 0x189433186650496 0x2b142e386990c46 0x335e0718cd70bfe 0x33345b0825d0ed1) (w 0x91c1e68c330ba2 0x17bc331866506be 0x336e2ff8ac50d32 0x22dc14f83650699))))) (q (q (q (q (w 0xe541cc88bb1172 0x336c5cc4cdd871e 0x274c3508a050e66 0x335e0718cd70b06) (w 0x91c5938ba30459 0x1a642f685ef086a 0x268c66b4ba38bfe 0x27d24d1c8c310d6)) (q (w 0x119423788cb0ba2 0x335c3d5857099af 0x153c42589d3140a 0x38c4d1853d159e) (w 0x31942e147ab9186 0x268e127807c8b87 0x29f4632c02d03d5 0x171c2d485a70732))) (q (q (w 0x18f42468b5699bf 0x32a61ca8ca899c3 0x14dc246841b1441 0x32a46704a218a6a) (w 0x231c2bb8a1f151e 0x119423788cb19be 0x337e07188c90896 0x31962d48c650b4d)) (q (w 0x16144668cdf1351 0xce43404cdf9186 0x94461986070ba6 0x193434b86930706) (w 0x14d4425848d0c76 0x22ec63b882b033a 0xe3c32a8bfb1952 0x38c50f8a8f10d6)))) (q (q (q (w 0x230c4358cdf119a 0xcdc41547ab8f56 0xfa428184fa99bf 0x22ec0ce8b4e99c3) (w 0x14f45a74ce3871e 0x153c671884a99cb 0x230c43587ab0a7a 0x1a1c17e8c648f57)) (q (w 0xf32671c5a917be 0x330c2444ce789fe 0x330e31286230412 0xf32674c3070d01) (w 0x20ac675c50b0a12 0x33be2b9818f19db 0x33c624c80c909d5 0x1ee2679c5d10799))) (q (q (w 0x33c427284550922 0x339a3dcc3d71712 0x5dc2b94b898a06 0x274c50283d71906) (w 0x16f42b94c8388de 0x8b267ac3cf09f6 0x17342d34cf7809e 0x2da62e68b6899f3)) (q (w 0x33ee2d3840917e1 0x33da67ec4d312e9 0x824619435b86b6 0x189433286870496) (w 0x17fc56285c70d32 0x2f765ee853099ef 0x22ec0c78cdf0d0d 0xf344cb85730b9a)))))) (q (q (q (q (q (w 0x33dc465846f18f6 0x180c543869899bf 0x274c5028cde99ff 0x28146774cdf81c6) (w 0x33be071846f13a6 0x2d843ca88091175 0x92c2328c330ae6 0x1994658835f04ba)) (q (w 0x1e3c34c86250c46 0x20262ff8ac50b8e 0x337c4048cef1195 0x2e8c66d4cdf81c6) (w 0x10d467a84549747 0x17ca66dc46f0836 0xd6e29b8cff06b6 0x1d6c64188c119b6))) (q (q (w 0x232c4e98a050ff6 0x230c35087331746 0xcdc3434c8381c6 0x232c6778c8299b7) (w 0x160c35087331746 0x1eac0718cdf118e 0x9f445d4ba39186 0x97410483b11866)) (q (w 0x3392641c307199a 0x337e2a7884b0316 0x2e8e3d588c31746 0x170a1f0c3e109e9) (w 0x4d429a45c383fe 0x171c5c48cfa99eb 0x184c2d98cfa99ff 0x20ac283899f0f8a)))) (q (q (q (w 0x11bc071844b031e 0x340e2e38ce29a03 0x1ee63b8875d0f71 0x14e408a8b491765) (w 0x18dc24687b90836 0x16cc343867f0c9a 0x22f446283d70b2e 0x165a5d9c6e3110e)) (q (w 0x12341e7863715aa 0x1b9405c84f709f6 0x2ecc4608a21022a 0x2a3c58089d301c6) (w 0x15dc3fb87b1143e 0xe0419b83b895ab 0x1e44425882b1176 0x6140c5818f032a))) (q (q (w 0x38c68188c715aa 0x1eac2c28b9915ab 0x267c3c588cd1186 0x1f225cccba31192) (w 0xcdc34c86870bea 0x212c41588bb0702 0x2e640c5818f032a 0x11bc4cf87c501c6)) (q (w 0x23242c28ad51196 0x233446187ab1746 0x17d41c086988f93 0x62c68088bb1096) (w 0x2b562378573132e 0x2e662d9867918bd 0x2ece33283230d01 0x33fc46589a715a9))))) (q (q (q (q (w 0x1be256ac0e30896 0x7e400e81db0d76 0x33c43d484e9084a 0xf5c3dc85970b3a) (w 0x15dc44388bd118a 0x130c3a041f98ee2 0x7e45c488c08f73 0x231c4e98a1f1602)) (q (w 0x233407187c915aa 0x2e8c46485850f56 0x7e63d588c319be 0x1eae33283730d2d) (w 0x22ec4158bbd116d 0x30cc62483390652 0x2b5637d821c8f93 0x2a3c31b4ba38d6e))) (q (q (w 0x16cc2d34bbd943e 0x32de65b817a99bf 0x1a62678cbdf1865 0x34063018cff870a) (w 0x15d42f8841b16f5 0x8246198c09048a 0x14f4343864d0cca 0x33dc2e387cb0c4a)) (q (w 0x2dee24a85170bfe 0x1e6433f857918c5 0xf4420f873f0b66 0x23142a0853f0eaa) (w 0x12542c785df117a 0x112c5bd88cb08de 0x1d743b88a8f1932 0x267c4e98a1f0f8a)))) (q (q (q (w 0x1e6646681f901c6 0x68c2b88a071905 0x121413e880b1176 0x8242328cc31866) (w 0x188c29e86870cca 0x33dc2e387cb0c4a 0x2dee071844b0bfe 0x320e34b8b3d19a1)) (q (w 0x16bc661c3e90799 0x30cc2e78687040a 0x212c6808c830cca 0x334629e854318f6) (w 0x16cc67bc6630cfd 0x32d42fa8613079a 0x145c6288bfb1056 0x1e2c2b881850f8a))) (q (q (w 0x1e644608cd1133e 0x232c23780e303f2 0xca4619479996f6 0x184c2d986871766) (w 0x31125bdc5f50c06 0x8243434c45892a 0x32d62ff85d30c4a 0x71416085930c71)) (q (w 0x22ec0d08261075a 0xc1c19c83351056 0x22dc39f85b30d0e 0x2dec2db86170c26) (w 0x221c45e88c50bea 0x164e65a88cb03e2 0x147437d821f069d 0x25ac4b787bb0846))))))) (q (q (q (q (q (w 0x16cc20f861307a6 0xebc18382610d0e 0x150445e88c5075a 0x44220fc46f0a7e) (w 0x147619c84238066 0x21ac415880b01c2 0x6140ca81a10346 0xd7c1c088bb083e)) (q (w 0x164c5d286991172 0x30cc65a88cb08de 0x2304641864d0cca 0x150c4258d01188a) (w 0x177c29e85410a7e 0x267c3e2872901c6 0x1b044e987710eba 0x1fdc38e8a1f151e))) (q (q (w 0x1e6446388cd03f2 0x164e3328c32883f 0x32ea37dcba91175 0x112c28b858318d2) (w 0x107e3cc81f9083e 0xce441580c5116d 0x119436247998652 0xe0c1c28c328d8b)) (q (w 0x150c425869916f7 0x17d45f48ba98a7a 0x173c465846f0c26 0x1f142d980e30b8e) (w 0x1af2641c1f9133e 0x22e45b3821b0936 0x150429f8ba50e82 0x179c44388bd118a)))) (q (q (q (w 0x2d4a5b3c5e10bea 0xf4c4608b67191e 0x165c1e783d707b6 0x1ec464188c70aee) (w 0x1fdc3bd8b01151e 0x108446689d3143e 0x16cc0fc841f1192 0x32ee3028cf0991f)) (q (w 0x185c30984010b85 0x32ec465846f12de 0x19b445e88c50bea 0x119462145c38b1e) (w 0x16b2621c6230b4e 0x25bc1e78ba9040a 0x19942e18c431196 0x14fc2a0867f0d0e))) (q (q (w 0x20ac5f688ba8b87 0xa7c45b832b064a 0x193418386390682 0x2e9445c867f0d0e) (w 0x15dc2f085e70bea 0x2a3c3d885c3118e 0x1fdc39487c50eba 0x23344cf89d3143e)) (q (w 0x107c46484210b0a 0xc9664780e303f2 0x12544608c510799 0x2324466851716a6) (w 0x198c19281f9083e 0x170e0718c8f0cfe 0x1b645ff8bb90255 0x22e410e86ff06ba))))) (q (q (w 0x193431c8293068e 0x85c11d80450cfe 0x14942f085e7022a 0x1dec54787b10936) (w 0x274c50f87f716a6 0xc942e188c70aee 0x108446680e3191e 0x4ae0fc841f1192)) (q (w 0x315210ec4931881 0x1a5a192c0b901de 0x14f42a1884b16f6 0x150c680884a883f) (w 0x33bc09544938a7a 0x27d467e88088937 0x4ac071849b1196 0x49b9906)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(19,109412682498185),(27,977373487780929670),(72,916177787583101432530488442964),(95,1094505017351143598),(113,1116988373690204239),(124,1445725855439093792),(149,8929197004861037330511),(164,981886983952629915),(165,117661569892447),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(225,38689094629920894859280416),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(233,194621209362531),(237,1324087979945549830),(238,1324114368224616454),(241,136905507045596),(242,68311392898444387619962934),(245,819750800968704134),(246,1035927981128999046),(247,1035927981531652230),(251,1103514415427985616),(252,8929007828385638596687),(263,109413823348873),(270,2332724719933924086383570313297926),(271,1342130966025822218),(277,1094503916161794222),(278,837765199746654346),(279,1053937981860438154),(280,1053944578930204810),(281,1053944579064422538),(326,1080969475564880016),(327,542282724681472225721445466262),(330,16616688732438838669006218255830958086),(334,8892371093253520957623),(337,11289920815357093109778),(342,114362766704718),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(348,1089973376486105234),(349,1089973376620322962),(358,126034796609696959604080660),(381,837771247530205330),(402,708166688986333843892734263322),(429,8670987649120252543150),(484,14794739153262386675778),(494,12027664488512367419398),(495,12027736546106405347334),(496,66196658585723573055340678),(514,1040450275608510665),(526,133605830860978),(527,1098973977865068635),(529,65288783422205408773849233),(532,12175256455500821782538),(533,12175328513094859710474),(534,6775141880085588885621298107613254),(541,73148646153823890047664334),(558,114363102478407),(585,1058441581554278491),(589,599234011929205871279218483231),(590,12470404365078758055954),(591,12470512451469814947858),(592,3813882065134348640283093646355903765662941218),(632,174244678749431241451329092837469168730146),(642,8966176092743297286318),(654,75263602025646816876478609),(691,113261375897695),(700,194620672491619),(701,172122328069795980296476637841887066462749841372495906),(702,136355079839911),(704,15705358563),(705,16242229475),(706,16242262243),(713,1121531009068007592),(717,12322848430735546228806),(731,13577380161132188983369),(734,968369587530842145),(736,95667981131809),(738,13282196226605859799080),(765,1630361895557636173),(766,1639371844329504812),(810,986383984965722142),(811,1675405039931916340),(848,28992077918),(855,14351864145614343323654),(856,1035945575932575878),(857,14499438098204019736582),(858,14647012050793696149510),(859,14315123789751604543522),(860,2312442300355490579888528234397714),(861,14942159955973048975366),(862,15089733908562725388294),(863,15089887040847405711394),(864,3449143),(865,2941239),(866,15828247737939968884768),(867,3547451),(868,1697955469567909910),(871,3186967),(874,3514649),(875,3547417),(877,3514653),(878,3383583),(881,3514655),(882,4722789838828884672534),(883,14499591230488700059682),(884,262473513392650549699564290058),(885,14794739135668052885538),(886,14499591248083033849922),(887,3187043),(888,136905506881720),(889,3186983),(891,127008761258150),(893,105564794454049),(894,1040450275608092807),(896,3350827),(899,3186995),(900,963869287847886934),(901,3187015),(902,2892087),(904,316941063208379509286795165718),(907,3547447),(909,3383611),(910,3416379),(912,1693419988129865753),(915,711649014735487006),(921,3547457),(922,3219787),(923,2028448957264014187361744988487686),(924,14647165200672710262850),(925,3285353),(926,8966108532151884112046),(927,14942313105852063088706),(928,15052993570294320398402),(929,3318109),(931,1035908187906162790),(933,1089951383434608754),(934,3187019),(935,1080944184179867760),(938,6937411062550736729897523099590726),(941,3481935),(942,3514703),(945,38689094629932990963384342),(948,96721149902591346377883680),(950,4722789854223926706202),(952,3514711),(954,3383643),(955,2842911),(957,3514715),(960,247616118703174372530829410332),(962,702641815480746012),(963,119311441444888),(964,1116972981198831736),(967,132506923507913),(968,1085464828652560415),(969,1053922586415644778),(971,10551929453568162258970),(972,9187311810307273973783),(974,108207753249116707321823302),(975,8486475169637500305608),(976,594280738511653838059383537734),(977,2941275),(980,576508585757302815),(981,136903963140277),(983,15839469768),(984,3416427),(986,3481963),(988,123314123368387317909225538),(990,8892398117600668303566),(993,826976288808761382545797021775),(995,9150666051479267770566),(996,41375974060293190865306034116772888646),(997,1121530463808970968),(999,3383667),(1000,3416435),(1001,35063092006408789468790858),(1008,2842959),(1010,3088737),(1011,1292566082363998234),(1012,129206576603275),(1014,810746350761476242),(1015,96718788228419618752167965),(1016,73753441132045579415355603),(1017,20106703344301110340738612848971055138),(1018,1121530461929537689),(1019,27918336094),(1020,1121523865061089449),(1021,28455207006),(1022,23019389022),(1023,4722789856972772933664),(1044,684627416971264024),(1060,4722875449007474868272),(1076,936836693155184689),(1092,4722789871818260496410),(1094,819735405792378934),(1096,837749804301860922),(1098,12885680192),(1100,927821796849270862),(1102,14315123807345938333762),(1104,981864992377716826),(1106,1040450275608019079),(1108,316949224343168704206558650393),(1110,11584848044704326213661),(1112,1950089428668399638),(1114,86441553801710807428620317),(1204,1094495120471548102),(1205,1639370194860736556),(1206,1504246261309063238),(1207,1504264403250921542),(1208,196819561537603),(1209,196819561537571),(1210,14564360401),(1211,13893189833),(1212,3383655),(1213,2629919),(1214,11843233051280771596310),(1215,8634112159971199967296),(1216,10551947470165694996502),(1217,708176663915671796788658446358),(1218,15975456864322661515296),(1219,3449209),(1220,3088705),(1221,96718234961208694821617681),(1222,1094503917638443206),(1223,14564384921),(1224,3088671),(1225,1697927434571743264),(1226,38690090862203210492739616),(1227,193519415730207),(1228,1693419988130340967),(1229,8486484160886587252763),(1230,2892063),(1231,27717009502),(1232,3088695),(1233,7674696811761380884625),(1234,576527280542302264),(1235,23690477662),(1236,70375053066272),(1237,133605831188693),(1238,133605361344712),(1239,316941063208289452138929848346),(1240,1080950781651853342),(1241,2028448957264014187371642338213922),(1242,3481959),(1243,1914086473058533414),(1244,576527279736995896),(1245,4722911482203815600222),(1246,1058466873409683663),(1247,12618505302597182349394),(1248,968389932254576791),(1249,1085496717242679497),(1250,118211393175687),(1251,119311240388806),(1252,118211728761031),(1253,14228791495),(1254,116562259992721),(1255,3547423),(1256,13893156945),(1257,28723642462),(1258,8855139778499468304443),(1259,13960339527),(1260,12618509808945588789330),(1261,113812943978641),(1262,954876934013632657),(1263,118210788794503),(1264,120410416398475),(1265,14631026783),(1266,15200662103973998108704),(1267,1094477525801844870),(1268,11437526296992653131814),(1269,133605831123122),(1270,118211527385238),(1271,837771247731761298),(1272,16375980203),(1273,2629947),(1274,132506923630800),(1275,14564360391),(1276,1121523864993988761),(1277,136905506832562),(1278,132506923581642),(1279,1121530463808848073),(1280,1581086),(1281,963850593868234838),(1282,3514721),(1283,2892097),(1284,105563720523806),(1285,105563317870616),(1286,105563586306076),(1287,119861130018911),(1288,1562819445750726688),(1289,2842939),(1290,2580767),(1291,105565599572026),(1292,119859653386330),(1293,864771402066083904),(1294,1040449725382910154),(1295,28186771550),(1296,916185044975410292786373419106),(1297,15839494205),(1298,114363102093451),(1299,3383607),(1300,4464634519132641361952),(1301,1445686270402904086),(1302,1414228693312036890),(1303,12654984380961251581974),(1304,3449175),(1305,2810143),(1306,28412966809682179250143254),(1307,3383639),(1308,95667713155129),(1309,2547999),(1310,9150548936445525671993),(1311,2892119),(1312,75263602133733207933354120),(1313,1121530462063755417),(1314,11548112178695171801122),(1315,136905506963634),(1316,1094504467595583658),(1317,3383631),(1318,4722726814275510779936),(1319,3416411),(1320,2842967),(1321,127008023118031),(1322,118211460325577),(1323,136905507012824),(1324,136352327802993),(1325,16644571265),(1326,1085494517078237350),(1327,1085494517078286505),(1328,121508719665298),(1329,990912328639307915),(1330,8486484121853924925523),(1331,4722789856972772868128),(1332,8929061886975671803965),(1333,13208413754460270542886),(1334,95667310641286),(1335,14362591327),(1336,8633787858466026315806),(1337,8929278060856559296542),(1338,8929278060856559296607),(1339,711649014735487071),(1340,1085495067773821104),(1341,118211795427475),(1342,132505111175335),(1343,9150670557827942449320),(1344,132505715417264),(1345,3481969),(1346,8892371093803075444872),(1347,129206173802669),(1348,131955691233424),(1349,3383659),(1350,127007553347719),(1351,3449203),(1352,6494024117452704669832),(1353,118211460325511),(1354,120410953375944),(1355,3039543),(1356,12550783040),(1357,13892149319),(1358,1445688469694595098),(1359,2332712332674627857776404397793306),(1360,15839469781),(1361,2028404384168011861222355525255174),(1362,13872528070710057934904),(1363,9150639008432972570679),(1364,114363102060679),(1365,1116976274834137143),(1366,864791195691196473),(1367,132505379938511),(1368,129206509420683),(1369,129207314800838),(1370,1085497266394235024),(1371,96718788480624496352821280),(1372,13872528070709923864632),(1373,132506923581610),(1374,13825720415),(1375,129206240657503),(1376,15839494261),(1377,792348120785633650646014427168),(1378,134156593750236),(1379,86871619919896),(1380,7084261359569871495198),(1381,100066162106422),(1382,13651108582383788974135),(1383,14832853192),(1384,120410617757896),(1385,1117027414004408500),(1386,1751932143837470730),(1387,11678236767),(1388,128653464518751),(1389,15839494325),(1390,11585073225236054728730),(1391,16376365165),(1392,132505044328646),(1393,1067481768574460076),(1394,1085497268072218825),(1395,1630433364417462346),(1396,132505110683753),(1397,132506722107441),(1398,134706013839548),(1399,1058466323049865370),(1400,136903963353276),(1401,136903694032953),(1402,11677212689),(1403,9150449786876590481433),(1404,127007553347785),(1405,9150670557827942711496),(1406,972895730905194646),(1407,1094495120404332698),(1408,3449191),(1409,127008023109834),(1410,16443449544),(1411,118211594215559),(1412,14832836808),(1413,995413729243439254),(1414,14832787656),(1415,968388282987135177),(1416,986406530055790794),(1417,968389382498336903),(1418,1914089222441615402),(1419,8855301946026721869968),(1420,986407629500252314),(1421,986406529988247702),(1422,7084401006900636123292),(1423,7084382990303103352984),(1424,9187577558973267247304),(1425,119310971953353),(1426,986403780672577675),(1427,11677212701),(1428,13825851487),(1429,977398780709625990),(1430,1585329197549879313),(1431,7637843847213575487627),(1432,3023201),(1433,1094495120471548054),(1434,13356528207179717099562),(1435,1094498968963555482),(1436,1058466322915647686),(1437,1121530462063894697),(1438,136905573990569),(1439,118211594494102),(1440,9003105614635873222859),(1441,1292603468108496928),(1442,38689094629902750971019286),(1443,4929167816411778774984116175888406),(1444,10551929440923711389721),(1445,133056142303399),(1446,2028466291749516060052333485178886),(1447,70375053164576),(1448,73450951463257286632915132),(1449,38689574254288856049926223),(1450,127007620407462),(1451,1053963273782313166),(1452,11678122017),(1453,7505387856700126030729720984199195),(1454,73752592532275843088703636),(1455,15200693613226860347424),(1456,1085497268139204777),(1457,1121528813870252208),(1458,4722758340022389440534),(1459,33801262269137772886478038285617666133936902307846),(1460,1121523315976626377),(1461,856686849419560108616812060701),(1462,23287824478),(1463,1292603468108398624),(1464,86441664356061815668711446),(1465,7933050324479804768394),(1466,1040449725517127830),(1467,13960339531),(1468,4722780864068645552154),(1469,103915527143581),(1470,262466865186225991416331452422),(1471,1292563883072307222),(1472,2332709854981049872613224501952534),(1473,67963555842068352477073370509482319890),(1474,13577380161132188786736),(1475,1896072624640639046),(1476,16711885015),(1477,1612413468148555846),(1478,4722726788434101485590),(1479,13577380161132188991567),(1480,576512435457097757),(1481,28412966809694823701012506),(1482,7453250304037310570635),(1483,12987084340326176464928),(1484,911199133143484542564155924560),(1485,104575551798932479471476767),(1486,576512435188973590),(1487,38689094625413994817773590),(1488,95668115349537),(1489,247605539200120032794440384522),(1490,1062952328074338395),(1491,1098981125093302363),(1493,972895730301067417),(1494,576512435189071942),(1495,133605831123154),(1496,1121528814205984976),(1497,136904768413877),(1498,9187577559523492823249),(1499,1058466873409249419),(1500,95663618760731),(1501,4722789853673566847002),(1502,4722888963654916227154),(1503,8966176068551625236614),(1504,289712427268365160154757873716),(1505,1612416766616289350),(1506,13208413754460270772294),(1507,72544035462848368903880798),(1508,12550783006),(1509,4722789852024635015190),(1510,38690090763120168722120729),(1511,1040450275608436886),(1512,118761685926023),(1513,113813011087441),(1514,113813010128967),(1515,576512435524476953),(1516,96721149902591346377949216),(1517,114907555807324),(1518,8929215044004330766538),(1519,1121523315976634537),(1520,16443400392),(1521,1099011914909294775),(1522,1121523315976364201),(1523,4722780861869488390166),(1524,576522881019379791),(1525,968390482211758278),(1526,11806492703664571351065),(1527,133604756594787),(1528,8560329705974331457736),(1529,113652751997893262736949332),(1530,133605831139541),(1531,1040455772629418119),(1532,1589841045327085672),(1533,11677212697),(1534,7302553858654636807934968194465862),(1536,11437373169657520209951),(1537,119860593516715),(1538,12987440181874631884892),(1539,73450361081876885873598617),(1540,1062978719844090062),(1541,108207716328588271648784454),(1542,134156258074837),(1543,132506990280809),(1544,134156727894099),(1545,106114549735447),(1546,134156526633180),(1547,12322934004626561294410),(1548,1094503916765773998),(1549,1040450275608510671),(1550,96720817861198019605954589),(1551,9150666051479267770439),(1552,9187573055923462799573),(1553,16617114724944771795730637837180223498),(1554,8966158070098450620623),(1555,8523328116589763641482),(1556,8043744303020015993035),(1557,4722789856972504432672),(1558,981902380739747991),(1559,123616539322239865447612450),(1560,1040449725382639694),(1561,98967724851368),(1562,134156726722611),(1563,127006881423399),(1564,86441553801698162977775641),(1565,968374536876777610),(1566,1062977069368328304),(1567,120960976576539),(1570,103367400792110192407535695),(1571,17780534069267299817583672046115242063),(1572,1121502422503899308),(1573,8486466158589753491595),(1574,579425459663930110651060019400),(1575,70730646931632093585334472),(1576,8929264583050610270409),(1577,120960574972092),(1579,6973445772295922909216),(1580,8966203116541158547657),(1581,118761685827607),(1582,12617996332616565317657),(1583,111230178406516148683997264),(1584,38689094629935190322593871),(1585,1666466560019808338),(1586,8560329705972183711912),(1587,1540347077346385990),(1588,1085496717980942542),(1589,2271889873848535090615370251567138),(1590,284758853980834212433132970063),(1591,12618509808945588789270),(1592,8929206035155875668169),(1593,118761684885527),(1594,986404330831208603),(1595,986383986577334406),(1596,851282046076944552),(1597,9187537015580565086382),(1598,1121528264315863253),(1599,120960977616923),(1600,136905037152469),(1601,73148609309850593745682511),(1602,111833755868118619438080050),(1603,134706013896885),(1604,1117025764334338260),(1605,120960977158219),(1606,1094504467595583690),(1608,8929206035155875692742),(1609,1630433372470599754),(1610,931039717589282765553613455432),(1611,901329760518984575619112189995),(1612,38689869402194035402793039),(1613,511805949951482805687534735418538844553282),(1614,133605092909256),(1615,1044962120432017577),(1616,7626953603621189809937467524931614),(1617,104576031423286146071412815),(1618,1117025764334338265),(1619,121510733349021),(1620,95668182868019),(1621,972895731106177177),(1622,14832697501),(1623,8707764018380001239067),(1624,1062959474899427359),(1625,1666456664482406450),(1626,1121528814138753193),(1627,57494912121699336083321736398595416090),(1628,57494040027610030316901101398695575643),(1630,13466573562360965169186),(1631,12987291524601739968537),(1632,1932114615195009056),(1633,127008023150791),(1634,576522881019273248),(1635,1085494518957547718),(1636,1085494518957662409),(1637,132506990485703),(1638,132506990485680),(1639,972895730300870809),(1641,8966180598543021719758),(1642,1085495067505336465),(1643,9187537005132384968783),(1644,576512435524599840),(1645,1121523865061171353),(1646,11585338992043653046298),(1647,127008761233513),(1648,1121523315238314134),(1649,9187523510829668040878),(1650,121504625573920),(1651,136903762043080),(1652,136905574121529),(1653,16711884953),(1654,136903761707032),(1657,136905372803284),(1658,990912328638898323),(1659,136904768684245),(1660,1121523315976511686),(1661,8560329705974532849870),(1662,14832836817),(1663,129757137445021),(1664,129207381631133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119423789f51195 0x20ac5fd89a88b87 0x170c071812b0a0e 0xf4409487368b87) (w 0x1394293808701a6 0x1f543b8877b09ce 0x15d42a0853f0c7a 0x230467d84951932)) (q (w 0xe5445b88b90b86 0x126c43583991952 0x112c44388bd118a 0x320c09588cd03f2) (w 0xf465c480e2810f 0x112c67d46d98256 0x21c2c28c830256 0x20262328628810f))) (q (q (w 0x1fda043c6d9010d 0x15d431e8ba98fa2 0x170c4608cfb092a 0x232424d886b1952) (w 0x7e422580870842 0x21e641812b119a 0x1dc462286d91181 0x7e404388c713a6)) (q (w 0x13b41154087919a 0x26342bf840919f6 0x7e623286268257 0x11c4313827f1015) (w 0x12d4325449b88ca 0x173405f8cd28b87 0x2ffe56781e28db3 0x9fc3154c41817e)))) (q (q (q (w 0x315612886969887 0x22ea641c5f50d29 0x30cc425837f033a 0xaca647c2d716f6) (w 0xb3c04f82f706b2 0x5ea64cc6810c92 0x2c9c6604cbb8182 0x11bc5cc884b0f9a)) (q (w 0x171c2e788cb16f6 0x4ac1fe857a8f9b 0x22f446285df0456 0x21c316844b110e) (w 0x165a2bdcc61091a 0x191c3b78575136a 0x12e41eb80a309ca 0x8ac463848d0996))) (q (q (w 0x112c2d984130db2 0x1d5236cc8c10cb2 0x274c2bd875d0ee2 0x1b6409588c707ae) (w 0x112c04380e30a2e 0x232a3aac3d11182 0x15ec3aa853d158a 0x21c07186590db2)) (q (w 0x15ee28b83d11182 0x12843a983c70859 0x2f45258a371706 0x2f62b58be70f16) (w 0x1a5c30182d70f91 0xf5c05e853d03c6 0x20ac340812b118e 0x3104285841319ae))))) (q (q (q (q (w 0xf44460857b1186 0x112c44388bd0bbe 0x21c07186590c5a 0x2d3c5fd8cec817b) (w 0x139a1e3c0e30257 0x289c51b82f1186a 0x22dc0d083ad0e52 0xce43cc83291056)) (q (w 0xb5c6248c331176 0x9443e68681060e 0x14f40f1869706be 0x2e244608659078e) (w 0x2eb21e3c0e3010e 0x16041eb8645091a 0x2e2446083c7118e 0x38c0438659017a))) (q (q (w 0x16046088b52817b 0xcc437d43c79192 0x1da1e8cc331892 0x6545e4442d80ba) (w 0x184c6478c828943 0x267c3c587c50ae2 0x16cc3418b3d08de 0x21c05e86590cfe)) (q (w 0x181434a457b81c6 0x1bee1e88c8f0db3 0x15ec46585c7078d 0x21c05e86590cfe) (w 0x126c63c43c781c6 0x230a24dc5ff0d2a 0x160432289ad078e 0x1bec4d385710936)))) (q (q (q (w 0x15ec46585c70ba2 0x1964341867f167a 0xf1e0718087017a 0x78c34b825118f1) (w 0x2cf434183c70a7a 0x38c04380bd0cb2 0x2f63f88644810f 0x1172071c57f16d1)) (q (w 0x28c44ec43c78836 0x10bc22f445d8ef2 0xab604382ac8937 0x26f22bdc3ef0b4d) (w 0x11941e347558996 0x1dec2b584e50a42 0x267c4e9878b0ee2 0x12543ccc087117e))) (q (q (w 0x271a3e6c8c10f93 0x92411644ed89da 0x231c2bb85968fe3 0x116450e8b83879e) (w 0x306c5c184f49733 0x1b9c3814b83891a 0x198c590426b84d6 0x17fc5e4c3cd0e07)) (q (w 0x28741f185830bda 0x154463d4be788b2 0x212c1f183cd186b 0x14942468bb909ea) (w 0x2ee65f3841b0a42 0x2e6420d8b830a41 0x22ec0ca8b4e9707 0x22dc14f88b90712)))))) (q (q (q (q (q (w 0x13dc65482ff10d6 0x15dc31b8639091a 0x1a1c2bd864d118e 0x16145c185b30cfe) (w 0x21c45f8bb91192 0x2a3c58089d30ef6 0x1c0a5c1c8cd143e 0x106c23147038796)) (q (w 0x4ac5ed8b829773 0x12345dc85209707 0x115c2f64be789ea 0xb0c32b4be797ce) (w 0xf32620c6370c7a 0x1f244664c618cc6 0x320e5bb852098f3 0x323c660c6030d29))) (q (q (w 0xf942314cd187a2 0x117622e852099af 0x2e0e5c18c791181 0x31e60438ab3117d) (w 0x31e42c28b690799 0x230460d83ef0946 0x2f72676c087117e 0x26f263dcacf18f6)) (q (w 0x7aa677c4d9099e 0x335c63d42fd85fa 0x138404388bf085e 0x4ac5c188c319da) (w 0x31f663e83cc99af 0x17342e38ced959e 0x4ac66b858519c6 0x19fa66bcb831186)))) (q (q (q (w 0x2b3c671c68b0822 0x10bc2f6845f06b6 0x10c41e783e099e3 0x2a4c2bb8b990b2e) (w 0x2e664e484f487c3 0x19343318637091a 0x15dc1f085b30cfe 0x2d3a1f0c8cd1192)) (q (w 0x11941f04d038b7a 0x1e2c5808a8f0ad6 0x2304678899f143e 0xf864618087117e) (w 0x126c1ad8ce318f5 0x31ee2c1842f0bda 0x16cc671c9d70b2d 0x2b3c64083cc99e3))) (q (q (w 0x21c67888be9903 0x33c650f8b010aee 0x7640eb803f1545 0x3440ca86e505e6) (w 0x32a411a829710d6 0x18e461988b70932 0xcac19c88bb0c6e 0x336c3268665060e)) (q (w 0x20ac678867f0d0e 0x221c45e88c5197e 0x1b044cf878b0aee 0x23344648a1f151e) (w 0x160c1f084e118f6 0x21c45f88c3118e 0xf86232856a852f 0x335c4cf878b052e))))) (q (q (q (q (w 0x320a095c12b1706 0x21c6184297949e 0x139400f83de9707 0x294c3e64c3189ce) (w 0x2f6c4668087117e 0x2fec3c34c7b9186 0x23343e48b4f1182 0x123468184f68f0f)) (q (w 0xab420d84330a42 0x274c3bd8087117e 0x16f62de84fa8f93 0x17d42f684570866) (w 0x1f2423285710c26 0x274c5028087117e 0x1e1c3e687fb1506 0x31ec46385830b6a))) (q (q (w 0x233409588cf1196 0x2f6c5c147879186 0x17fc3c78afa8f93 0xf3426a8ac498f7) (w 0x31ee63d840f19fa 0x320e1e583e31921 0x2f9a654c5ff15f5 0x15c43c587750bfe)) (q (w 0x1194241880b15ea 0x160c63d8c831952 0x230c04388bf0f92 0x1e3c550850c97cf) (w 0x2f9c3e6450d8bfe 0x233409588c30f0e 0x22fc1f78c788f0f 0x134c3aa47cd810e)))) (q (q (q (w 0x2f9e5ed82ac8eab 0x26fe4de848d137d 0x21c45f842f17cd 0x2b3c56247878f0e) (w 0x1fa45498a6c97cf 0x26f463a853698f3 0x10bc4df4c7b885e 0x2bd46578cb6937f)) (q (w 0x1dd44c38ca11542 0x1e2c3c689cf0e2e 0x2334467856b0f2a 0x202c30d84651186) (w 0xfbc3e383cd0906 0x15ec5c184110256 0x21c45f87870b0a 0x128c5508c1a9707))) (q (q (w 0x10443e3861b079a 0xfbc2bd8b8314a6 0x22fc3c385850256 0x106c22e4b83810e) (w 0x21c45f845f092a 0x2a6c290445d9186 0x1e2c51b877509ca 0x125422e84650ad6)) (q (w 0x117604388bf1186 0x14d445d81350b81 0x29b4567848d1826 0xfcc1f284e509d2) (w 0x274c3b88461079e 0x117404388bf169e 0x2a6e05580a48b83 0x22fc15684310b81))))))) (q (q (q (q (q (q (w 0x2334460845d010e 0x19c45678ac0855b 0x14c222ec5b30c36 0x2f6c15645c188ae) (w 0x1f942b742ad9706 0x843a283dc8fcb 0x11d432785990dda 0x1e845e385b508ee)) (q (w 0x21c45e88c51196 0x2b0650f8b01118e 0x17d45bbcb770bc1 0x11841f18afb1707) (w 0x21c45f856b1582 0x1ec44cf878b0aee 0x138446788c70fee 0x263c2de4ac1919a))) (q (q (w 0x2fec41584590862 0x1e2c1f08ac08b7b 0x8dc2f143e1933e 0x7d40e285f90c2a) (w 0x194433b85990e7e 0x16d423b84750c9e 0x22f446288cb178e 0x1f8c3e28577110e)) (q (w 0x1ec450f8b01133e 0x1cda560c8c70fee 0x17842f1843f008e 0x16cc2dc86230bea) (w 0x165c2488499003a 0xf3c2ce84e509d2 0x15ac2328ac1180a 0x22f446283e11182)))) (q (q (q (w 0x15dc04388bf110e 0x274c3b8899f0f16 0x1fdc3d88a1f1602 0x233446488cf118e) (w 0x2f6e376874487c3 0x4ac3c382ad07c1 0xdfc1bd8c328257 0xf861e58552855b)) (q (w 0x1e1e13082650d7d 0x30162dd81d70b31 0x1a5a650c63305e1 0x212c2a78ca98702) (w 0x32de1568696995f 0x2a6265cc0bf1971 0xf8c11544a18942 0x12341f2822a9533))) (q (q (w 0x12b41e64cd788c2 0xf94536822b19b7 0x33c63f4846107e6 0xe2c1cc8ba11175) (w 0x340e20584609743 0x294a682c3e714d9 0x2fd41e64d0788ca 0x38e2bf80e31a13)) (q (w 0x33ac3418b3d19a1 0x269c2b78bfb1056 0x94c03c4cd18cb2 0xf4464784170d2a) (w 0x1a0c33f8b3d1642 0x20ac529880b0a0e 0x6145fd846508f6 0x22fc4d3856f0ad6))))) (q (q (q (q (w 0x233c32c88cb010e 0x2c2433f43d18256 0x117c1f2859f1682 0x1e64246864508c2) (w 0x22fc2b584650cb2 0xe72647c9a7010e 0x32be0b8818b195e 0x230c23083e519d9)) (q (w 0x334404388bf191e 0x323e4d3856b08ca 0x11845d6c3cf1759 0x1234685c087117e) (w 0x323c2c08d0d8c8a 0x23044d3856b08ca 0x233c32c8cd107a2 0x2fec5a343d18256))) (q (q (w 0x3bc415843110d6 0x21c45f80e71876 0x104463c4b478172 0x14144c687c70966) (w 0x1392282c3ef0afe 0x2f424683cb183e 0xf9465c4c1f8c8a 0x193433885b3131a)) (q (w 0x28dc3ba8987183e 0x21c45f878b0f1a 0x15fc28b866d1182 0x15ac2328cf0983f) (w 0x307e04388bf183e 0x74c5f9860b16ed 0x22741e486ef0fb6 0x15ac232847508ee)))) (q (q (q (w 0x123c3c587e30f62 0x23243cc899f0fee 0x18b445e88c5183e 0x21c45f858f1196) (w 0x104422c47999182 0x10bc60c83e5131a 0x307e61b867696ef 0x12a4324809f0a69)) (q (w 0x2b3c1e68a6d0cbe 0x117c1f983e50862 0x269c2b5846508c2 0x22fc3e487991186) (w 0x1e6609583d1010e 0x4942ba8c110a45 0x2ab41e78a010f42 0x1f8c3bd867708c2))) (q (q (w 0x2f1c4cf89d30c9a 0x11945d084a11172 0x22fc4d3856f0ad6 0x232c46385b5010e) (w 0xf3c5e984f08f93 0x160460585df085e 0x266432686450aea 0x1e2c3c68979130e)) (q (w 0x232c3168887118a 0x263c39e44f1918e 0x20ac2de83e3159e 0x15bc2b58bfb08ca) (w 0x1f2446184af09e2 0x1492278c087117e 0x1e822dec9d30ef6 0x319a3e4cbc717de)))))) (q (q (q (q (q (w 0xf3c4e987c90ee2 0x269c2b5846508c2 0x13c44608087117e 0xf4609583d10f32) (w 0x29b2278c30705dd 0x2a6427a47998fd2 0x11841f38798934f 0xf323cccc190902)) (q (w 0x11fc5874a998996 0x17fc3c787ae961f 0x26164c287948f5f 0xedc5fd8cbf1176) (w 0x1a0412e882b060e 0xede2e88a810a16 0x1a045f7c2090c51 0xb442c08c330b8e))) (q (q (w 0x1a5c32486450c0a 0xf3426984cb1542 0x2f62605c6590f5e 0x1ccc34083070766) (w 0x1e5457a861b06be 0x15ac40581e30d2e 0x302c232848319fa 0x21c45f8659076e)) (q (w 0x2cf437d8b4e8767 0x233c1d986590d06 0x271a1d9c3d10256 0x307c17943b78812) (w 0x21ac07788b7062a 0xfbc5ba80b91302 0x2f6606889808df7 0x306c52984a5155d)))) (q (q (q (w 0x306623f8a549817 0x1daa60fc2d10565 0x329c29a4297852e 0x230c425848d186f) (w 0x2f645b884e7022a 0x280460987971172 0x30ee1c588b70712 0x3422633cc1318dd)) (q (w 0x33c457d4c6f8b02 0x154434b4c8f8bfe 0x11841f78c6e9973 0x1182637c483191e) (w 0xb4465c4cbf8906 0xa145938c331096 0x167c31186290c0a 0x32e632f86490c8a))) (q (q (w 0x12a427282971185 0x32e42c04297891a 0xf3432f82970c8a 0x31bc4608cbf079e) (w 0x2bd44058483191e 0x21c45f866d169e 0x30cc3308d0c852f 0x29e43028581050a)) (q (w 0x102c66588c113ea 0xd45428ae107c6 0x2c8c57a882b1016 0xf2c23f8b4f17f6) (w 0x22fc1e883b3052e 0x19fa095c12b010e 0x1cfc3ee42978b9a 0x184c59885728767))))) (q (q (q (q (w 0x31be1e789d087a3 0x26fa647c3f308c5 0x11942b9878b146e 0x22fc095853d18f6) (w 0x100c64d49bf810e 0x1f8c2b98c9b8ce2 0x12ac29a4cb98f16 0x33c610d85e699a3)) (q (w 0x2e3260ccc190799 0x12d467a4d0993a2 0xf341f98ae09a1b 0x14d421884a914da) (w 0x132c25e4d0f8a6e 0x344e1f78ab09a23 0xfbc27d809d1835 0x1e2c68385729a2b))) (q (q (w 0x230404388bf133e 0x28404c8b749a0f 0x30d627f8c349a2f 0x19dc26f898f1471) (w 0x233c5e385b50c9a 0xf3425380af186a 0x14f463c846107c6 0x22fc09585431096)) (q (w 0x11943f188c7010e 0x232c4cf878b0ae6 0x16640108596815f 0x14642f08b670c16) (w 0x231c2bb8ac11882 0x1f443d889d30ef6 0x1f7450f8b010fee 0x231446584770e7e)))) (q (q (q (w 0x4ac2a0853f117a 0x28e405788c89473 0x23044cf878b0ae6 0x17bc219822c815f) (w 0x17fc2498ba50bda 0x16cc5c186228927 0x119423083cf0b2e 0x1e2c3d88b010ae6)) (q (w 0x15dc4cf87f7143e 0x160c05784931192 0x230c4668d07118e 0x2be04388bf0256) (w 0x28e62e78679083d 0x2b062d384130f8d 0x30c25b3cbf90ae5 0x1da25c1c89d0e16))) (q (q (w 0x9743b4c35f0702 0x15cc63784e4974b 0x267c4e9878b0ee2 0x2bc24a8087117e) (w 0x30ca057c8c3119a 0xf3434c86690c0a 0x172c2e48b7b083e 0x2fe62a1884b0a7a)) (q (w 0x30d62e783390d0d 0x2c1c08a832503d5 0x2dbc54a853516ea 0x294c10384650822) (w 0x1f342c2857b0b62 0x2bc095853d07de 0x2ba192c087117e 0x1f3619288c1137e)))))))) (q (q (q (q (q (q (q (w 0xbf25b7c3e519f1 0x1a041f9845714fa 0x171c33185a70b52 0xbf65b78c7d079a) (w 0x22e410d8365069d 0x22dc06783910d7a 0x3374435879702f6 0x319c3a087811176)) (q (w 0x15cc232844508ee 0x1e2c37187710e3a 0x232c4cf89d30fee 0x145c44388bd118a) (w 0x126424887cd1192 0x45446683251182 0x4ac29e848d0a6a 0x31be0578087117e))) (q (q (w 0x1184232899308b9 0xbf446785a70b92 0x1f342c2848d0a62 0x2bc637812b0a7a) (w 0x2a8a22ec087117e 0x7ec15f82370436 0xebc1d6834d069e 0x5ec45d80cf06ca)) (q (w 0x273c3638a3718ce 0x23143ca878b0e66 0x21c45f8887117a 0xc1c3198a289327) (w 0xe741b28305069a 0x1c6c51b8c671176 0xab41ce4a299172 0x19341838697060a)))) (q (q (q (w 0x28a43f18cb90cee 0x22f446285b30afa 0xc9446084910b1e 0xbf44678115119a) (w 0x31bc30487cd0b0a 0x50c63b853108ae 0x212c2a3809f0132 0x11741f98a6d026a)) (q (w 0x14f4246853514c6 0x4ac0578087117e 0xd343198c9a860b 0x1ca4396871b130e) (w 0xe2c45d8365183a 0xc143148c6504ba 0x12442c788bd118a 0x18242c282fd119e))) (q (q (w 0x264c2b9854718de 0x4d442581431172 0x31dc4358a6314da 0x14c422e845707e6) (w 0x14f42468535022a 0x1f3446484990256 0x2bc19288c1119a 0x16a217ec087117e)) (q (w 0x115c17e85cb14fa 0x1f342c28c6f08ba 0x21c45f848d0a62 0xbf6095853d015e) (w 0xbf41928d0b1181 0xc1623289a885fb 0x182c61e42fd85fa 0x17d41e785970b66))))) (q (q (q (q (w 0x15cc2f0846508c2 0x287c3c587b11602 0x23242bb899f0fee 0x14f429889bd0836) (w 0x2bc04388bf0256 0xc9646682fd118e 0x31d21adc42f06b5 0x1f442b98a2108ca)) (q (w 0x267c3fb878b0f62 0x14f41ad88c90aee 0x21c45f80af0256 0x233417e88c70b06) (w 0x38c28240af864a 0x11dc66b8b8281c7 0x1e2c3b8857308ca 0x22f4462899f13a6))) (q (q (w 0x232c2c7853f0a82 0x4ac057857f0926 0x38c4608087117e 0x21c45f857f0926) (w 0x38e05788c30256 0x269c1e583e3138d 0x12cc63c42fd8456 0x233a17ec46505fa)) (q (w 0x2d041e786590f92 0x21c45f845f08c2 0x119409580af0a7a 0x17545bd43258ae6) (w 0xc942ff86990c46 0x212c057853d0456 0x15cc232812b0a86 0xd6c24689d886b7)))) (q (q (q (w 0x15cc23282fd1182 0x267c4e9878b0ee2 0xbf60578087117e 0x8ac2ea847f13e9) (w 0x2b1434c863f16f6 0x212c29e84930bfe 0x38c17e422b8a86 0x1da434c40e39186)) (q (w 0x106c2f085f50c1e 0x2274377845f03a6 0x1ec42b9846508ee 0x267c3fb8a050e52) (w 0x22f446288cb13a6 0x18b429e8087117e 0x212c29f8541015e 0xbf6464812b0a86))) (q (q (w 0x261c5d386fb1171 0x197c25289cf0e2e 0x20ac46787950f1a 0x263c5c48573079a) (w 0x294c605846508fe 0x163c17e8087117e 0x230c057812b01c6 0x146c516864886b7)) (q (w 0x1c6c51b84e5091a 0xd7c3b488b90e52 0xf3432f8697174e 0x18a41e783e504ba) (w 0x14f404388bf08c2 0xbf45fc85431096 0x230c05780e30b1e 0x11761ad88c10256)))))) (q (q (q (q (q (w 0x33c06480630d5d 0x1adc1cc886b1302 0x1a044678317155a 0x22ec1d6825f060e) (w 0x221c45e88c51876 0x1da40f888b9139e 0x1a5c20f8ba706be 0x1e2c32f8733146e)) (q (w 0x15cc40583cd0f2a 0x1174232848308fe 0xbf45fc835b1182 0x14f404388bf0b1e) (w 0x230c2a1884b015e 0x272217ec0e30256 0xf3c27288c117ea 0x2bc192848d08c2))) (q (q (w 0x15cc2328087117e 0xd6e52a83cc864b 0x313c22ec58117ea 0xb1411c86be8927) (w 0x9744d281f1075e 0x233c61985190bca 0x13942fa86050c52 0x102c32686590cc2)) (q (w 0x2f43a083cf1996 0x124c1e583fd08c2 0x11744608c671176 0x1ec42b98465064a) (w 0x1fdc3b88a050e52 0xbf42c089d3133e 0x22fc44388bd118a 0x14fc2a080af010e)))) (q (q (q (w 0x230c07188c90256 0x19645e388ce81c7 0x18441d842fd8c9a 0x261c39485730cee) (w 0x274c50f899f140a 0x3b4684886a864b 0x2dd468b80b914da 0x1c8222ec11507de)) (q (w 0x21ac45b817b1322 0x13f407680b9168e 0x193404f83e314da 0x2fd4322864b0a2a) (w 0x263c415845d0b02 0x14d44de88cf022a 0x1cf42578b8914c6 0x38c057812b0a7a))) (q (q (w 0x305222ec087117e 0x2be41e6449396ee 0xc1404388bf0a0b 0x4ac29e84930cbe) (w 0x21c45f80e3015e 0xfcc0f48a5c8927 0xb4453682b31866 0x14d43248355013e)) (q (w 0x11fc63a451994c6 0x12a425a83cd1a1e 0x1a4c34b86050a32 0x2abc32f85048a33) (w 0x14f424985190cbe 0x21c45f80e30256 0x1ca45d24493815e 0x17544cf83870c52))))) (q (q (q (q (w 0xf341598c330716 0x12a425a835305a2 0x118228cc6450c8e 0x1464303457d87ce) (w 0xc14349869704a2 0x26fc2c0812b0a7a 0x38c22e88c1015e 0x124c17e45198926)) (q (w 0x1392305c0af0a32 0x8642c886bf0f72 0x188c2fa8b350bc2 0x19c420d84450b66) (w 0xc6c18b845f0ae6 0x1dc450289870f62 0x274c50f87f7134a 0xe441c588b91176))) (q (q (w 0x22fc44388bd118a 0x23044df88c9010e 0x193446380e308ba 0xf341fe8659119e) (w 0x124c30585190cbe 0x2ab2071c12b015e 0x274c4d2877118ce 0x23040718087117e)) (q (w 0x1964467864d08ba 0x182c55780af0a32 0x21c45f85190cbe 0x2cc430c40af815e) (w 0xf342558cf481c7 0xfcc22f843114da 0x10c4613445d88c2 0x139a249c45f08c2)))) (q (q (q (w 0x12545d64519892a 0x230c52988c108c2 0x182e04388bf119a 0x5a40b78057029d) (w 0x20ac45d80b30702 0x6140b8818f032a 0x1cf64c78cce8df7 0x28e43e3476987de)) (q (w 0x19342ba85a709be 0x139431d863d079e 0x1da446084bf092a 0x1bec14f80b310d6) (w 0x128445b882b1172 0x1dc45478ba117f6 0x14f446689d3143e 0x212c3058481079a))) (q (q (w 0x2bc09588c30a86 0x13c225fc087117e 0x1df408481d50e2e 0x29b42938031005e) (w 0x60c597841b022a 0x139c1e780b908c6 0x193462f402f89ca 0x13945c1863b0802)) (q (w 0x267c3b88a8f0f8a 0x60a278c9d3143e 0x2e4609839d025a 0x230424a84f08ed3) (w 0x20ac45c8a7b053e 0x2e845fd84a1116e 0x15a445e88c5097e 0x2334465853f0a82))))))) (q (q (q (q (q (q (w 0x12041e6858f0a7a 0x2bc09588c30c16 0x2bc5ac8087117e 0x1e41058b7a897f) (w 0x289402b816b00fa 0x182e24a84e489e3 0x29b43beca7b0799 0x182c46083e307e2)) (q (w 0x1ee623083cf09e2 0x61429e8bfb1056 0x2bc09585431096 0x274c3b88087117e) (w 0x233c5568ab88f93 0x263c37d87031402 0x2e8446388cb14f6 0xe7237dcbfb1056))) (q (q (w 0x139c6098769005e 0x2cc37d88c1092a 0x22dc41588b9053e 0x6145d08bfb0942) (w 0x261c4e98771015e 0x1f2424083cd143e 0x14f42a1884b097e 0x22fc46188cd0256)) (q (w 0xbe0578b59010e 0x12044c78c070799 0x2e7225fc3ef08c2 0xf3c1f98a6d0ed2) (w 0x12840c2846109e2 0x20ac25f88c11742 0x4ac29e80af17f6 0x181a25fc087117e)))) (q (q (q (w 0x1a4c34b80bf070a 0x2fe24083cd0cbe 0x14f42a1884b097e 0x12fe04388bf0256) (w 0x17d401988690c2d 0x267c349841f0f8a 0x12fc5fd882b05fa 0x15a40c2853d017e)) (q (w 0x2bc09585431096 0x2d644658087117e 0xbe46180af005e 0x20ac0c287fd0f71) (w 0xbc24188cd17f6 0x14f446185431096 0x2bc04388bf0256 0x117c278843c883f))) (q (q (w 0x202c241841f0456 0x150c425802f15ea 0x14f404388bf1186 0xbe09580af030a) (w 0x8ae23083e508b9 0x288463e81351a09 0x1e8454787b1119e 0x231c2bb8a1f0fee)) (q (w 0x13c446483cf0456 0x4ac29e8c7b08c2 0x21c45f80af030a 0x94c303441f805e) (w 0x32c4657816f19de 0x2e840c28a010702 0x2fec41583cd0166 0x12fe2188a6c88bb))))) (q (q (q (q (w 0x60c32a853701b2 0x22ec1ce81950262 0x61420f848108ba 0x2fec41584a11742) (w 0x14f40178087117e 0x305220fc0af0256 0x2fc249879905fa 0x22fc20f88cd1a1a)) (q (w 0xbc593884b010e 0x2fe095853d015e 0x1ec42cb8ae90bc1 0x15dc50f87f71602) (w 0x8ac20d83cf118e 0x31ec464845f08c2 0x1fa115c087117e 0x29b401886550f22))) (q (q (w 0x13c411588cd1a1a 0x20ac0c280bf0906 0x212c04388bf17f6 0x14f4057802f164e) (w 0xbe0578b590256 0x13d2043ca13069d 0x19fa057c4af07c6 0x1c1c15140bf8d16)) (q (w 0x8ae33286828257 0xa8e2e98679196d 0xab417ec6650d2d 0x18a430282831866) (w 0xf32151c2a30c46 0x1176269841f8826 0x1a2c3028c490d01 0x22ec151845d0c46)))) (q (q (q (w 0x232c35288cf0d5a 0x318434b42a38d52 0x11762e885d3055a 0x312461986650d11) (w 0x188c31486050506 0x128613e85928927 0x13c615686270d2a 0x1a2c3028c490d05)) (q (w 0x124c2e9845d09e2 0x233c35688bb0546 0xa8e35488cb0d4a 0x124e34c8b610559) (w 0x3124278c4d50d01 0x11742498605079a 0x1ab445d840f19fa 0x1aa446586a5119e))) (q (q (w 0x13641e644938546 0x117415686950ad3 0x1176208861b0ba6 0xab461986650d29) (w 0xab63128b6104fa 0xab43028c490d0d 0x22ec151849308ba 0x232c35288cf0d5a)) (q (w 0x33f433f42a38d52 0x1a5222ec693055b 0xa8c01744938cc2 0xa8e363834e805f) (w 0x165a2c9c71705e5 0x132c5ab46558d86 0xcd434346c3879a 0x1c1e12686948df7)))))) (q (q (q (q (q (w 0x6ea3b4c11b0a45 0x22323c8c029013a 0xc744734799825a 0x1ee62bf85f28f43) (w 0x118a3e4c43d08c5 0x1f3658983f10a5e 0x1ff627d84cb138d 0x1e62405cb1307e2)) (q (w 0x48435e4799825e 0x1544578484b823a 0x83c109868690d3 0x34446420f804e) (w 0x9642d74887801e 0x221e00488869173 0x231626a84cb0c89 0x21b2463c06711ad))) (q (q (w 0x15fc46248c98736 0x161464c85349197 0x234a4c8c5c70b4e 0x68c4c9c86d071e) (w 0x10c5be49a78326 0x27663168b4a937f 0x289629b80a10a61 0x1a5a514c43d08bd)) (q (w 0xe3c4364a2d8706 0x29560ef85a89473 0x30b20fcc5f503f1 0x29442724a5d8996) (w 0xf2c2894aad8a4e 0xecc5f945118a22 0x144e09981688767 0x1ab44e94af186f2)))) (q (q (q (w 0x1f4105802695eb 0x2b4289402780f2 0x5ac049816e815b 0x92c12686988127) (w 0x2c9e10381ec8a27 0x17a597c24b0c4d 0x93e0b38169049e 0x225259ac45f1579)) (q (w 0x4540cc8a9f1402 0x17d45504b418ab6 0x1c4c3da85e1138e 0xfc458980b905e2) (w 0x2d04422813514ee 0x14bc218841b053e 0x2b1c5c48885062a 0x29bc4f18abd131e))) (q (q (w 0x2afc56c85770ab6 0x21bc1c98ad68e27 0x22c2389c55b0e26 0x1c8458987eb0172) (w 0xa4c04f864d14ee 0x1c4c441864b0c8a 0x10c455f858f0b02 0x2e2444283150a5e)) (q (w 0x278c55e898f158e 0x1922389c55b14de 0x16cc26a86770d92 0x16c42d789c70b0a) (w 0xfbc05c8a77160e 0x1c4c43e8b751a2e 0x263c4428ac7062a 0x2afc218852f1712))))) (q (q (q (q (w 0x278c55e8a6f0d3e 0x2c0c53746c98ab6 0x66c4224713957a 0x13f458585c09163) (w 0x75412e825a8b83 0xf342518ad09617 0x2d1e53789e31683 0x1b2453b80f11595)) (q (w 0x13d467e85350132 0x17045a3843108ae 0x29bc1e684a3157a 0x170655e848113c6) (w 0x2cd25a3c09914ed 0x26d43ce4b358b82 0x2d2e56785348f3b 0x11825acc1d50b61))) (q (q (w 0x29da2e0cabd0b82 0x3ae53780eb01e2 0x29bc55e83e30b81 0x1ec43e88a208b83) (w 0x1b240758aca9443 0x10c453784f509fa 0x2b5a5b0cabd13c6 0x13dc3648acb072e)) (q (w 0x2d841f88a770132 0xf3456784a30a6a 0x2cd42188a6f0b82 0x29ba2e0cabd13c6) (w 0x13d259acabd1392 0x2dde4de8b3919fa 0x2dde5bb83e315a1 0x2ddc2518b3508c5)))) (q (q (q (w 0x278c55e8a6f157e 0x2dde2318abc966b 0xc1c31b8a9705e5 0x2a5e33f86870c9a) (w 0x128c55e89c916ed 0x262a5bbc9e314de 0xe343958895061e 0x22040758acb1442)) (q (w 0x2b64230847f13da 0x2cd42578a751106 0x2b1c0cf85290a5e 0x12c42188a7713be) (w 0x2ddc25183cd07c6 0x201453789e3157a 0x13da297cad70b82 0x2d8436483f1168e))) (q (q (w 0x29bc53185310a6a 0x2faa2e0c9e3157a 0x1704567854b07c6 0x14bc56b83971596) (w 0x14be4f18abd14de 0x2b2c2e0854b138d 0x2dd460d89e101d6 0x2af4297887d07de)) (q (w 0x2b02075c9e314de 0x16145c483cd1992 0x14bc43e83ef157e 0x29bc25184af157a) (w 0x14bc43e871313c6 0x2c0c43e45c181d6 0x1b265378abd0a5e 0x16141e687910ded))))))))) (q (q (q (q (q (q (q (q (w 0x13ec3648abf0862 0x3ac25784a30b82 0x14bc43e83ef13c6 0x13ea075ca6f157a) (w 0x3aa297c4f50f22 0x9bc53f40eb8ab6 0x26c0df45c1839a 0x14ec58685368d93)) (q (w 0x1cae16a82b28e27 0xfe24c5c64b0c8a 0x278e27e84f70812 0x192a510c4af0c95) (w 0x29be257864505aa 0x12bc53782b30c95 0x29de1cd80ea94eb 0x169c2d8820703d5))) (q (q (w 0x1ff63fe8b74957b 0x60a55fca771185 0x13440864ac7825e 0x155455f4acb9956) (w 0x2b5e142807e957f 0x17b256cc3e91579 0x16ba3f8c5f30fe2 0xfbc2d84b0d8826)) (q (w 0x43425180b6966b 0x20a43c485071956 0x2de183830f0622 0x1d2c05b819d153d) (w 0x1e140e081cb14ea 0x22fa05bc88d1122 0x156453b80b70f9a 0x4c408a83950732)))) (q (q (q (w 0x225455f8183027e 0x29dc46080eb071e 0x29dc46040b78aae 0x101c38947cd8aae) (w 0x4fc389c46308be 0x22fc0768a6d0862 0x29dc07580b70f9a 0x230205bc559157e)) (q (w 0x2dc09e818301d2 0x155c55f8a7701d6 0x20a61f78abc816f 0x18ea44ac5530d2d) (w 0x5f40754a6d853e 0x5fc075417d816e 0xa3c23140b7816e 0x2f6c1ee40eb88be))) (q (q (w 0x1f4431d428f8776 0x2a7e14f82ee87bb 0x2c6c07584b1097d 0x2dc2aa880b1186) (w 0x1ff205bc17d14ee 0x132c27640eb87de 0xf042c38aa282fb 0x13b61f785ae897f)) (q (w 0x1ff6209840b09f5 0x2de53b80b71651 0x13f427b83e91631 0x29de3e8863c9187) (w 0x2b8205bc0b70f99 0x12a45a543e787ce 0x171c2d447cd879a 0x2b8654083cc957f))))) (q (q (q (q (w 0x2512594cbc30cfd 0x102c1fd4b478aee 0x2dde20483fa96c3 0x188a5bdc5770c71) (w 0x180c3f64b7d8ba2 0x27bc16783570bde 0x2f25c1c683167a 0x1a5c2948b9d9712)) (q (w 0x191c1ab83530be6 0x1a02294c6590c8a 0x2e0c29489ef083e 0x196432386450146) (w 0x180c1bb8694883f 0x2cf44f782cf0fda 0x231420f45298d06 0x191c32280a30a52))) (q (q (w 0x19c440441f8cb2 0x159e2b3802e8a53 0xf46354846f07a1 0x20425c1c0d109cd) (w 0x21825d0c8710326 0x2e9647c8881022e 0xba5d3c6010bdd 0x2f0e1c98bad816e)) (q (w 0x1d2a5c7c6a9171d 0x22423a5c00d0012 0x2f1e007800d0012 0x3c004800d0e4d) (w 0x340078a1a97b7 0x1f9433a4beb8012 0xb3c17c833c8fcb 0x1bdc1fb42f9840a)))) (q (q (q (w 0x2fe62bf85a897e7 0x19aa5fdc4cd0971 0x31543494aed95da 0x304e30285c09817) (w 0x307611086030bdd 0x309e238847b1259 0x1892616c543109d 0x108422a4c3b8bfe)) (q (w 0x30f625989e288ab 0x235a624c6590d29 0x15dc46f4c5587ae 0x319e030807698bf) (w 0x1a52637c5b30b51 0x2f4407946078c0e 0x9bc5ed4c7589ee 0x18042f84c7784e6))) (q (q (w 0x2e9e1108ba698f3 0x189263dc1390a6d 0x11bc2b84c998412 0x32be2da86149937) (w 0x32c613f828517b5 0x2b1265bc0350215 0x1a62643c5ff190e 0x18922b4c6950ad2)) (q (w 0x18145974cb98b8e 0x3334137886a965f 0x6745c84ccf8c0a 0x1440a34cd78d5a) (w 0x18942d98b6699bb 0x152c349864d110a 0x1ab466b88791902 0x21c405b83cd033a)))))) (q (q (q (q (q (w 0xe14125837f108a 0x18142328ccf0ad2 0x19941b98694999f 0x6743568b4e86e7) (w 0x2dc341832f10e2 0x33d6547863c99af 0x145c2a984d319ad 0x21e442281510a7a)) (q (w 0x18a42e88acf195a 0xab266bc7ab0cca 0x1ab45eb42ad8c36 0x26142b74bd7816e) (w 0x209c43886ad0342 0x1a046758307065e 0x14f433280b70cfe 0x335c12e861d130b))) (q (q (w 0x19943d58373055a 0x1a1c3458c98855b 0x2fba66bc5d3167a 0x33e667e8bef8ba6) (w 0x33f467c81f70d01 0x15ca0fbc5d319ae 0xeb43988a051012 0x21c441386ad0342)) (q (w 0xcd419c820906be 0x174c3408697060e 0x11144d94cd7816e 0x15bc11e84c90592) (w 0xeb41d880fb0ae6 0x267c39486d30f16 0xff418780c50342 0x33ac1e68877104e)))) (q (q (q (w 0x21ec43988671712 0x132643686ad016e 0x1322369cba90c71 0x335c33181f10722) (w 0xe2443841f183ee 0xc1431441f183e2 0x209c05b86ad0342 0xcd419c820910e2)) (q (w 0x2f6c2e981f10d0e 0x29cc36941f1855a 0x16a4436887d053e 0x1a1c2c282050652) (w 0x220c32685d3196a 0xab60f8886f0cb2 0xab435686fb10e1 0xab659e80b70ba6))) (q (q (w 0x70a182c6650cfd 0x14f4656884506ca 0x2dc35681a10d2e 0xcbc1988871104e) (w 0x1744332830705ae 0x13262ff86948387 0x199418281c30d05 0x7c443782ad17b6)) (q (w 0xc641ea89b28387 0x178c1d685970432 0x11143d88729136a 0x1fdc4cf87fb169e) (w 0x21c40cb86ad1352 0xe0c1bd8a73108a 0x130434b88c506be 0x33ac1e68877104e))))) (q (q (q (q (w 0x219c34985f51712 0xaf42d9887b10e6 0x21fc2c085d1016e 0x171c43e8679158a) (w 0x174c2e88bdb1612 0x7c60e181f110de 0x33f4314825d1309 0xab40fb8bda855b)) (q (w 0x21aa0fbc1f10386 0xc1631482ad98ee 0x1e543998ce90759 0xc6635681a10ae6) (w 0xc6443883350d01 0x2dc331869706be 0x119467583cd104e 0x70c5ed8305081e))) (q (q (w 0x1a020e1c1f703e2 0x70c332869705ae 0x14920e1c1f103ee 0x12141e641f18842) (w 0xc1609d853483ef 0x12f4648800707f1 0x15fc5f1841e8633 0x1b4e0d188048cf3)) (q (w 0x1bee20984091319 0xf324c2c75b12dd 0x2f6a4d9c3e51196 0x2ea62bf865d17be) (w 0x107c1528be517b5 0x15fc4d98ba90c8e 0x2ea666d87269367 0xf941f989b3044a)))) (q (q (q (w 0x17cc2198ba89367 0xf941f9857f1366 0x2ea62e785a89367 0x26cc322865b0799) (w 0x5b24d9c3e50afe 0x46c1a5884506be 0x1a8c3fb8bbb0e3a 0x12c43785ff1102)) (q (w 0x17cc10b8bbf009e 0x283c3938433191a 0x12a426884ad10f2 0x15fc4f582931356) (w 0x26cc44283cd175e 0x15fc1f783f307ca 0x12b428b8438895b 0x26cc46188789367))) (q (q (w 0x8b40ef86f707ee 0x14c256857f17b6 0xfdc46184389367 0x7341108c650816) (w 0xabc04f809b1366 0x15fc00380a30556 0x300a461c053095a 0x12a45d749b3895a)) (q (w 0xfb44d98baf879a 0x14c2bf88c30e4e 0x12d4393435786ae 0x27ac1e683ed1812) (w 0x17ac02983570c96 0x1c9a1abc4ad0afe 0x30a4461c4b5086a 0x2f6c0ef886a9367))))))) (q (q (q (q (q (q (w 0x191432582d50c06 0xfa41f686f71366 0xd5c2f784ad0796 0x15fc5d783578afe) (w 0x145fa83f69367 0xd5c1e689b30872 0x2fd21abc4ad0afe 0x8a443543f78afe)) (q (w 0x26ce2bf83570be6 0xeca1fbc3f70799 0x1f8c309846d08d2 0x13943b78a371506) (w 0x220432286a3091a 0xf3426085ff0cbe 0xfdc43b8bf10b66 0x21ec43988790abe))) (q (q (w 0x21d41e7857f0c5a 0x32342fa8885095a 0x15fc5d743f786ae 0x1a2c29c43f787ee) (w 0x12d4322864b013e 0x43c454882688d3 0x192c2468791012e 0x77c43687f10562)) (q (w 0x2f6c351820503c2 0x9242ff86611102 0x19342bf85f3191a 0x26cc3938469017a) (w 0x103437b88770296 0xf2c20483e907da 0x22141ab8c8d07ee 0x107a0f0c4ad0afe)))) (q (q (q (w 0x29221abc647054a 0x2f945ed860313e2 0x196420f8647054a 0x7860f083ed8afe) (w 0x2af45ed82a50839 0x81c0028229044a 0x7844c6857f0b62 0x1c9c0f3822c844b)) (q (w 0x191432380a30552 0x15fc2d881d10cc2 0x1a62112c22503c2 0x333c31342a58a7a) (w 0x2f6c110886a8553 0x15fc2d88207044a 0x2012112c1e1131a 0x184c12e847300f6))) (q (q (w 0x157c4cf87c50c2a 0x10cc026887910ea 0x21ac0f387271186 0x104420b86610c8a) (w 0x22042ee8bdb0d46 0xfb42ff8603110a 0x26342d882070b66 0x17bc2fa85f303c2)) (q (w 0x2f6a1f6c57f044a 0x81c15583f78c06 0x17bc0f0898d0b62 0xfb61f6857f044a) (w 0xfb4323866107ed 0x16c410382250bde 0x7862bf81e1131a 0x15b2112c30309f5))))) (q (q (q (q (w 0x1a7c2a18c39133a 0x32b41c2869c8607 0x15dc4db87fa87db 0x11a608d85bc87ef) (w 0xae2236c4110bb9 0xae616a86430146 0x11ce27a840b0f3d 0x191404d83010e55)) (q (w 0x27ac46284a509ee 0x7860f088828603 0x12b635582671091 0x1a1a29cc1871975) (w 0x1d4a2b6c4f50816 0x65436945bd8e02 0x1b4e1c688b68d3f 0x1c06471846f11ad))) (q (q (w 0x2032395c0b10225 0x19a41e64753918e 0x33f458286968cd3 0xcc43954849881e) (w 0x374446486b99d6 0x105c08948a981b2 0x2b8a2edc5db0826 0x13bc52e48c3849a)) (q (w 0x1b4e1c586d2918f 0x22a24cec69f1741 0x197c60640df81be 0x26ce2b08b9a9153) (w 0x1fb2056c3710159 0x11fc5be47ed801e 0x28de2b28b82936f 0x31e228cc55d0a31)))) (q (q (q (w 0x157c5b54a5d8442 0x2dae2808c0695c7 0x31c23e1c55f0f85 0x157c6224b83881e) (w 0x2e862078b229737 0xf4257ac55b15e9 0x6e425f43d18ab2 0x2ebe3548c9a897f)) (q (w 0x15b25dfc6ad17d9 0x61c181456d8a06 0xc0e35189ba830f 0x2ab24ddc6a917d1) (w 0x16243f94aad8aba 0x2d9e3528b668fe7 0x16da5f1c563188d 0x15445b545b78d52))) (q (q (w 0x155e2ab8c5c96d7 0x320a2aec55d0c15 0x15645d7460b8a06 0x26ee2ac89ba975f) (w 0x31b25a9c55f16a5 0xd9453345638ac6 0x1ad4366806c97cb 0x144296843c8d9b)) (q (w 0x14003814697d3 0x2fb629e8534828f 0x1c4a601c5770b31 0x168c5934c07885e) (w 0x11c442a402d805a 0xfe427d45a39006 0x30a602986b0981b 0x117c1e7841b1559)))))) (q (q (q (q (q (w 0x30e60cc8850955b 0x31162d486f70bb9 0xc7e3738719063d 0x17bc2f680530459) (w 0x1c6616f8680845b 0x1a5a623c42f12ed 0x3c3c44c5d870e 0x16c2636c009001a)) (q (w 0x10842934bf397e6 0x31de21085e698e3 0x13da154c6050551 0x125431b4c79899e) (w 0x181457686d8991b 0x3400781c09937 0x3c0dd4cbb8012 0x1c963758724999f))) (q (q (w 0x191266bc5b50ce5 0x12bc5e84cdb895e 0x2c9621a8b2499d3 0x1a523c3c7870e81) (w 0x10245844aed95da 0x1a0a67cc4f709fa 0x1a1a682c66309a6 0x18e2683c411081e)) (q (w 0x12545f14d098fa2 0x2fb62468bec97c7 0xbc2685c3d710e9 0xca465d4d0f853e) (w 0xe6c4154d198646 0x3400487929057 0x240de4d1b801e 0x2444c4d1d801e)))) (q (q (q (w 0x189244cc00f001a 0x18a2346c6810d1a 0x174c68fc6871092 0x34141e64d218506) (w 0x347c2e88c610d2e 0x1a5430e86809a3f 0x349608b88589a47 0x347a5f1c57717c5)) (q (w 0x171c6324d239a46 0xe342508d229a4f 0x30ca250cd1f1a42 0xdec1bf8d1f871a) (w 0x19643404d218942 0x34960928d249a47 0x348414185d30d19 0x19ec34a44a18942))) (q (q (w 0xcbc3028d1e8d1b 0x1a52690c4a1066a 0xcbc68f436f86de 0x1b6219ac4a1066a) (w 0x9f425086250cf6 0xcd6690833506fe 0x128606880c1106d 0x2d3a33dc6a519b1)) (q (w 0x4268fc0b70d4a 0x3c00487850336 0x12402f4d21801a 0x26a2694c16f02d2) (w 0x4944224d2b8d4a 0x30c46c4d2d8236 0x1d1a250c4a1105a 0x34be006800f0012))))) (q (q (q (q (w 0x18a23a5c00f0e95 0x12bc58d4d318906 0x102c20989689a67 0x101c20789689a6b) (w 0x6fc21884729a6f 0x25a4324859f0136 0x2c2426c89ab19d2 0x34cc57f8d35079a)) (q (w 0xbca69ac4af0a6a 0x45c29c4d3981a2 0xc3c0c683ac8a73 0x7d416381c49a77) (w 0x3940de4d3d8b1a 0xc8c0794d3f81b6 0x350600580050662 0x29b26a1c66514b5))) (q (q (w 0x153c34b4a6d892a 0xa2a6a2c93310ae 0xc446154d478412 0xcc419c88989857) (w 0x21e04385249a93 0x2e0646c84a11701 0x315e35680b718ad 0x2efa6a5c733177d)) (q (w 0x119424d4d4d863a 0x354621a85f29a9f 0x7725fbc1e717ed 0x16d44dc4d53803a) (w 0x355e3da85e29aab 0x1fa6acc42f1449 0x80c6324d5b882e 0x3576218879098cb)))) (q (q (q (w 0x1aba6afc43108bd 0x171c3404d618242 0x2ea60ef8ba89ac7 0x1ffa151c2a30d41) (w 0xf326b2c55b032a 0x11944cb43b7876e 0x1ca40b983ac9acf 0x5ce4cf876d1796)) (q (w 0x24cc50781250ed9 0x11342cb4d6990ee 0x192c4f584b8889b 0x35b605b86a09ad7) (w 0x1aba6b7c3af0e66 0x85c12d4d71819a 0xd2c6bac1d51ae7 0x1ca4513871b05da))) (q (q (w 0x20dc250830f1a76 0xe1438442ed91b2 0x174c49d4d778706 0xc1c51e82671a46) (w 0x35e648183ad075e 0x32b26bdc5cb1875 0x35f63028699199a 0x348c6bfcc2b127d)) (q (w 0x1ab46bb820d0412 0xcc46bf4d8184ba 0x1c2433080b105c6 0xb8e12e826f04e6) (w 0x185c2b885f50549 0x1cbc3988a83140a 0x360e67586829aff 0xc1c51e8d858cb2)))))))) (q (q (q (q (q (q (w 0x11ec6bf83b11b0f 0x9746c082e31276 0xb8e48186ad11b2 0x1cc4502847b132d) (w 0x348c40b8a591af2 0x83410482711276 0x240c1af8d7704e6 0x283c1714a5990ee)) (q (w 0x1c2433086970a9e 0x9e41378273102e 0x2a0c23d86169af3 0xec4138872f102e) (w 0x17d41268a3d0e12 0x1a5c34c86590cc2 0x1cbe48186ab04ba 0x9c401a886b0e11))) (q (q (w 0x30ac40b893f04da 0x153c6568a0f05c6 0x35e449d86ab0e5e 0x240c46c825d14b2) (w 0x21ae05480f48e5f 0x26923c3c4750f0d 0x1a5449f8a3d0c9a 0x296648186ab1892)) (q (w 0x36026bccccd159d 0x1c8449f4d7f816e 0x1a5c390c64d0cb2 0x2604499854f1afe) (w 0x1ca439686dd130e 0x97418786ad0762 0x19644d2893e9aff 0x2efa6c0c0b70c9a)))) (q (q (q (w 0xc3c05b853912f6 0xb8c40b4bbf86ca 0xb8e39781a9016e 0x24e2397c03500fd) (w 0x15d420d85e90bc2 0x14dc4994d898bea 0x1ffa6c5c115024a 0xd7c6c6c0b70d5a)) (q (w 0x26926c7cd871206 0x24fc51e80b70d4e 0x240c34b864d0cb2 0x192424688889b23) (w 0x333452c893a9b27 0x4943568d930d16 0x153c6568933141e 0xb8c6c78d910a7a))) (q (q (w 0xb8e43b890311de 0x296646c8d7f10ed 0x1c843238d890d25 0x2a2c4c3817b1b16) (w 0x2dc394872d0dba 0xd7c6c086968e43 0x128435687211a76 0x21dc46c8837061e)) (q (w 0x1ab45a1472191de 0x24cc5078a8b9302 0x1284390853d0a9e 0x21dc48188ef05c6) (w 0x1c863568a6685c7 0x150c3b44a0f816e 0x2dc6c387fe94cf 0x240c1b289030d5a))))) (q (q (q (q (w 0x35fe17188ef10ae 0x215c6bf8bbf106d 0x240c46c88ef05c6 0x131432b42e390ee) (w 0x1bce37986b6977f 0x31c06680410d5d 0x35fe09289811776 0x24ec40b847b0959)) (q (w 0x934384827304e2 0x351433286990bea 0xec418686b71afe 0x30ac3718733127e) (w 0x2dc3568af50d42 0xa7c44d8935122a 0x9740a888d9127a 0x240c1b0836306be))) (q (q (w 0x9743908877095b 0x1a22390c0b71206 0x28f26a2c3390ba6 0x240c0b983071b06) (w 0x1ab446c893d053e 0x4546424d839206 0x35a43fb876d0fa2 0x240c6c1864d0d5a)) (q (w 0x236449e829f10ee 0xbba642c0b711de 0x85c186825b03aa 0x4946bf8bbb0d6e) (w 0x1a8438b89d30dc6 0x7541868a9e9ad3 0x85c020825b097e 0x1b945dd80c7019a)))) (q (q (q (w 0x35a44998535022a 0x1c5c31c863b091a 0x24543fb86a10fa2 0x24f414f889b126a) (w 0xd8434b864d0d5a 0x1c84642835f06c6 0x240c46c88ef016e 0x1fda25fc2e310ee)) (q (w 0xd3438e86a1816e 0xa7c43b81170e43 0x240c1b288d9127a 0x12fc42b86ad1ad3) (w 0x12fe47782e31206 0x35fe12e8d6f1205 0x360e16882d50d2d 0x24ec13782730e12))) (q (q (w 0x1aae4818d7f0d56 0x23644778a3d02e5 0x2cf20b9c2931206 0x196434b8d7719d6) (w 0x21dc05b8c8502e6 0x35d41a44173897e 0x1ca4513871b13d2 0x236449f8a3d075a)) (q (w 0x2c72384c1171206 0x19640f1869704a2 0x5cc42b8d690e12 0x12fc355829310ee) (w 0x5ce48186ad11de 0x5a40b681a900bd 0x2c04f809503a2 0x17a15dc2bb056a)))))) (q (q (q (q (w 0x5a40b681a904a6 0x262c005809f012a 0x1a5c34c86410572 0xd7c1b288570576) (w 0x240c47784bf02e6 0xa7c171893c82e7 0xae646c88ef0526 0x128412e8a2b0751)) (q (w 0x236441b830f10ee 0xaec35682ec8577 0x1f9c29c42bb90ee 0x296425642e3822e) (w 0x215c41b88770942 0xbb648182bb06ca 0x196449f86a71b01 0x236441b830f0d2e))) (q (q (w 0x5cc48182bb06be 0x2e021d4c8ef0572 0x79c12d44ad98fe 0x280c2bb8217126e) (w 0x45409a893906a2 0x14d42988431085e 0x21dc4c089330296 0x18e431d848d095a)) (q (w 0x260449986970c9a 0x1c3c371871d0fa2 0xea449e8d0f0e2a 0xd7c1b2885705da) (w 0x20dc250830f0576 0x240c46c88ef02e6 0x26ba0a5c2b910ee 0x153c49981250d5a)))) (q (q (q (w 0x5ce29e8877016e 0x1aba0f3c1171539 0x2dc406380cd007a 0x1b8c0a9823f0d6e) (w 0xc241a6871f0db6 0x24541d783ad061a 0x240c46c889b126a 0x79c35681170a7a)) (q (w 0x21dc481817310ae 0x284c4d9403d816e 0x1abc020804306a2 0x4940bd80c7019a) (w 0xc3435b8b4302a7 0x236444d8935122a 0x1cba0b9c9030d5a 0x205c49d81a9090a))) (q (q (w 0x54c35b826304ca 0x97444d8935122a 0x3e40b983b11686 0x153c65689330d5a) (w 0xd8c1b2836110ae 0x21dc48188d9007a 0x24ca01ec0b70a7a 0x3e629e854f1516)) (q (w 0x3e442b836505c5 0x2dc01e88370942 0x236447782b90296 0x21dc0ca88771206) (w 0x3d9206 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(19,7674741838960152158348),(22,128106460790951),(23,1425502),(27,977373487780929670),(30,64684615736876563308986454),(67,232760536037143348928926007322),(72,916177787583101432530488442964),(73,8117414157133615882380),(86,8117409665079062012051),(87,8966104026902922125513),(91,95),(94,9003105606939157643476),(95,1121526614914212056),(111,716156463526002742),(113,13023977838920633810992),(117,127008023109782),(149,14352080331592878678034),(163,837756402579759239),(164,981886983952629915),(190,119311441748175),(195,38991215381850356149624857),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(225,1121528809910419486),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(233,194621209362531),(237,1324087979945549830),(238,1324114368224616454),(240,1058472916629209118),(241,136905507045596),(242,68311392898444387619962934),(245,819750800968704134),(246,1035927981128999046),(247,1035927981531652230),(248,104576031423286146071388186),(251,132505379938449),(252,132502963200081),(263,1121515067826962569),(270,2332724719933924086383570313297926),(271,1342130966025822218),(274,972895730301067431),(277,136903694680245),(278,8707921672960638042284),(279,1053937981860438154),(280,1053944578930204810),(281,1053944579064422538),(295,66496823744058005491155082),(309,277328793864097631546246447120),(326,1080969475564880016),(327,247614002861602096447494873094),(330,16616688732438838669006218255830958086),(331,1121530463137759433),(334,8892371093253520957623),(337,4722789854223926640666),(338,15839232093),(340,1085464278830661662),(342,1085466478122352670),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(358,126034796609696959604080660),(380,1116998273120755879),(381,837771247530205330),(382,136903963148469),(384,1094498968695120058),(385,544999334170386526),(386,990912328639144093),(396,4908912642396202648349303235002568),(399,2028399433919380983149711151349784),(402,38690090848692410603995168),(410,16712081601),(427,9187577560622870315189),(429,118211728769231),(439,134156257861819),(441,136905036882101),(473,62476312249936261170587414017321009218),(475,14564360399),(483,114363101438023),(484,14794739153262386675778),(488,508966138500735008),(494,1878064824006098994),(495,12027736546106405347334),(496,121510666248348),(499,132505044328583),(502,1099008064873668765),(507,38689869460746878073749542),(514,1040450275608510665),(526,133605830860978),(527,1121529913650462902),(529,65288783422205408773849233),(532,12175256455500821782538),(533,12175328513094859710474),(534,6494033124652764766344),(541,73148646153823890047664334),(550,108202698242201285848326219),(554,100949253964441708053258310),(558,1121530463473434833),(564,38689094629935189449990173),(566,1117024664621293736),(569,8597218685024632193230),(585,133606502006965),(589,129207314809039),(590,12470404365078758055954),(591,12470512451469814947858),(592,963870386016215063),(612,134156593750204),(630,1044962121573064870),(632,1121523865128444088),(642,127007821791439),(646,1117025214511390934),(648,136354006220952),(649,14765400237),(652,1540294300586926102),(654,75263602025646816876478609),(660,1080950779504353297),(663,972895730300936330),(668,86441664356074460052430873),(683,1540278906819895321),(686,1540294300586926150),(689,34760602292582301121044559),(691,13825851550),(692,15839330492),(694,1121514518809747640),(700,194620672491619),(701,1044962122311327951),(702,114363102470279),(704,15705358563),(705,16242229475),(706,16242262243),(713,1950089428668301334),(717,12322848430735546228806),(721,927827294809628700),(731,1657386792527913033),(734,2711851),(736,9150670557827942441133),(737,1094498968963268755),(738,13282196226605859799080),(749,614088687900872197106937569428),(765,1630361895557636173),(766,1639371844329504812),(771,1099010266178748588),(773,9187568539678377894089),(810,1400676665629884486),(811,1675405039931916340),(820,16443310261),(828,9187577560622870356153),(829,544987238133006368),(838,1121526065225236665),(847,86871082803233),(848,3408000),(855,14351864145614343323654),(856,1035945575932575878),(857,14499438098204019736582),(858,14647012050793696149510),(859,14315123789751604543522),(860,2312442300355490579888528234397714),(861,14942159955973048975366),(862,15089733908562725388294),(863,15089887040847405711394),(864,3449143),(865,8634067138825179218120),(866,15828247737939968884768),(867,3547451),(868,98416425255046),(870,23576488605835282576654342),(871,3186967),(873,1581110),(874,3514649),(875,3547417),(876,134156593365165),(878,3383583),(881,3514655),(882,4722789838828884672534),(883,14499591230488700059682),(884,262473513392650549699564290058),(885,14794739135668052885538),(886,14499591248083033849922),(887,3187043),(888,136905506881720),(889,10884029392041627942946),(891,127008761258150),(893,1094503917571219657),(894,1040450275608092807),(896,1080977172481056822),(897,1121528264047395029),(899,134153036505261),(901,3187015),(902,2892087),(904,316941063208379509286795165718),(905,120410416431258),(907,3547447),(908,1121523863249158325),(909,3383611),(910,3416379),(912,576493741612089370),(914,11695686131284848214050),(915,711649014735487006),(917,65288783476248604570755208),(919,7674750854956036858001),(921,3547457),(922,3219787),(923,2028448957264014187361744988487686),(924,14647165200672710262850),(925,3285353),(926,118210788843673),(927,14942313105852063088706),(928,15052993570294320398402),(929,3318109),(931,1035908187906162790),(933,1089970077414260850),(934,3187019),(935,1080944184179867760),(937,927841588460568607),(938,1058466323519676623),(941,3481935),(942,3514703),(945,38689094629932990963384342),(948,104575551798932480008347677),(950,4722789854223926706202),(952,3514711),(954,3383643),(955,2842911),(957,3514715),(958,118210923012243),(960,247616118703174372530829410332),(962,702641815480746012),(963,18777373889420711876228171802628988962),(964,1116972981198831736),(967,132506923507913),(968,116009685147786),(969,1053922586415644778),(971,10551929453568162258970),(972,6715331001493094449206),(974,128457260727661745998151750),(975,8486475169637500305608),(976,9150404751430072582169),(977,2941275),(980,576508585757302815),(981,136903963140277),(983,16175161561),(984,3416427),(986,3481963),(988,1094503917571096746),(990,8892398117600668303566),(993,100949254004974105169363023),(995,9150666051479267770566),(996,1053962173465280650),(997,1121530463808970968),(998,133605361254554),(999,3383667),(1000,3416435),(1001,35063092006408789468790858),(1008,2842959),(1010,38690090862203211298045984),(1012,129206576603275),(1014,98968060395688),(1015,96718788228419618752167965),(1016,8670987639222433071242),(1017,2454431560583041301546289728946210),(1018,1121530461929537689),(1019,27918336094),(1020,1121523865061089449),(1021,28455207006),(1022,128107534688406),(1023,4722789856972772933664),(1028,132506721845329),(1029,118211392749703),(1044,69823804979453883109982342),(1045,10671554584),(1060,14564335804),(1061,123615100291544634567647238),(1076,136903493386397),(1077,529893348768813499840763961478),(1091,819754099772031030),(1092,4722789871818260496410),(1094,819735405792378934),(1096,837749804301860922),(1098,1098998170074448028),(1100,927840490828922958),(1102,14315123807345938333762),(1104,981864992377716826),(1106,1040450275608019079),(1108,133606502260949),(1110,11584848044704326213661),(1112,711654505246343185),(1114,86441553801710807428620317),(1116,1044962120431968431),(1121,130307833077937),(1122,133605831155925),(1123,119861331779735),(1124,100067302621214),(1125,1094503917571219669),(1204,1094495120471548102),(1205,1639370194860736556),(1206,1504246261309063238),(1207,1504264403250921542),(1208,196819561537603),(1209,196819561537571),(1210,14564360401),(1211,13893189833),(1212,3383655),(1213,2629919),(1214,11843233051280771596310),(1215,8634112159971199967296),(1216,10551947470165694996502),(1217,708176663915671796788658446358),(1218,1914091969341636678),(1219,3449209),(1220,3088705),(1221,8966135548799832473746),(1222,1094503917638443206),(1223,14564384921),(1224,5050924178894851949597395089244358),(1225,100059853537310),(1226,38690090862203210492739616),(1227,193519415730207),(1228,1693419988130340967),(1229,8486484160886587252763),(1230,105563720646689),(1231,27717009502),(1232,3088695),(1233,7674696811761380884625),(1234,576527280542302264),(1235,100059182276625),(1236,70375053066272),(1237,133605831188693),(1238,133605361344712),(1240,1080950781651853342),(1241,12765561280205473407007),(1242,3481959),(1243,1121528814205788361),(1244,576527279736995896),(1245,7584055375),(1246,1058466873409683663),(1247,32039412254177977467813894),(1248,968389932254576791),(1249,1085496717242679497),(1250,118211393175687),(1251,119311240388806),(1252,118211728761031),(1253,14228791495),(1254,116562259992721),(1255,3547423),(1256,13893156945),(1257,28723642462),(1258,8855139778499468304443),(1259,13960339527),(1260,124807925784691),(1261,113812943978641),(1262,954876934013632657),(1263,118210788794503),(1264,120410416398475),(1265,8486470663288824971398),(1266,15200662103973998108704),(1267,1094477525801844870),(1268,11437526296992653131814),(1269,133605831123122),(1270,118211527385238),(1271,837771247731761298),(1272,16375980203),(1273,2629947),(1274,132506923630800),(1275,14564360391),(1276,1121523864993988761),(1277,136905506832562),(1278,132506923581642),(1279,1121530463808848073),(1280,1581086),(1282,3514721),(1283,2892097),(1284,105563720523806),(1285,105563317870616),(1286,105563586306076),(1287,35738154827808),(1288,1562819445750726688),(1289,2842939),(1290,2580767),(1291,105565599572026),(1292,119859653386330),(1293,864771402066083904),(1294,1040449725382910154),(1295,28186771550),(1296,1094498968963571890),(1297,15839494205),(1298,120960977551507),(1299,3383607),(1300,1053962173532463242),(1302,134155184021661),(1303,12654984380961251581974),(1304,3449175),(1305,2810143),(1306,28412966809682179250143254),(1307,1540278906819895327),(1308,106115086336030),(1309,2547999),(1311,2892119),(1312,75263602133733207933354120),(1313,1121530462063755417),(1314,11548112178695171801122),(1315,136905506963634),(1316,1094504467595583658),(1317,3383631),(1318,4722726814275510779936),(1319,3416411),(1320,2842967),(1321,127008023118031),(1322,1044962122311000233),(1323,136905507012824),(1325,16644571265),(1326,1085496716369977517),(1327,1085494517078286505),(1328,121508719665298),(1329,990912328639307915),(1330,8486484121853924925523),(1331,12765570287405265018909),(1332,8929061886975671803965),(1333,13208413754460270542886),(1334,111829918476942290041921591),(1335,1094498968963571893),(1336,8633787858466026315806),(1337,8929278060856559296542),(1338,73450582456316567458594962),(1339,1878064273109434418),(1340,1085495067773821104),(1341,118211795427475),(1342,132505111175335),(1343,9150670557827942449320),(1344,132505715417264),(1345,3481969),(1346,8892371093803075444872),(1347,129206173802669),(1348,131955691233424),(1350,127007553347719),(1351,3449203),(1352,6494024117452704669832),(1353,118211460325511),(1354,120410953375944),(1355,5050894460773731803735194545209366),(1356,14564352200),(1357,64383048328715367900954771),(1359,11437499272096421175334),(1360,15839469781),(1361,2028404384168011861222355525255174),(1362,13872528070710057934904),(1363,9150639008432972570679),(1364,114363102060679),(1365,1116976274834137143),(1366,62871780468273592304025626),(1367,132505379938511),(1368,129206509420683),(1369,129207314800838),(1370,1085497266394235024),(1371,96718788480624496352821280),(1372,13872528070709923864632),(1373,132506923581610),(1374,8523413684433464967302),(1375,1121528813870399654),(1376,9150666051479267909830),(1377,792348120785633650646014427168),(1378,134156593750236),(1379,720663362091008139),(1380,7084261359569871495198),(1381,534855084593230290777869066390),(1382,13651108582383788974135),(1383,14832853192),(1384,120410617757896),(1385,1117027414004408500),(1386,1751932143837470730),(1387,8892267485169968095368),(1388,69823804979450584575099014),(1389,15839494325),(1390,11585073225236054728730),(1391,16376365165),(1392,132505715507376),(1393,104576031414278396255133725),(1394,1085497268072218825),(1395,1630433364417462346),(1396,132505110683753),(1397,132506722107441),(1398,1117025764334076084),(1399,1058466323049865370),(1400,8117409653533988520083),(1401,136903694032953),(1402,28723126303),(1403,9150449786876590481433),(1404,127007553347785),(1405,9150670557827942711496),(1406,972895730905194646),(1407,1094495120404332698),(1408,3449191),(1409,127008023109834),(1410,16443449544),(1411,118211594215559),(1412,14832836808),(1413,96218676338727),(1414,1040450824424702118),(1415,1085485721589465289),(1416,986406530055790794),(1417,968389382498336903),(1418,1914089222441615402),(1419,8855301946026721869968),(1420,986407629500252314),(1421,986406529988247702),(1423,7084382990303103352984),(1424,9187577558973267247304),(1425,119310971953353),(1426,1058466323049701515),(1427,1049465169229701254),(1428,108208048433055081740124230),(1429,977398780709625990),(1430,1585329197549879313),(1431,132505111339181),(1432,3023201),(1433,1094495120471548054),(1434,1040455773166624934),(1435,1094498968963555482),(1436,1058466322915647686),(1437,1121530462063894697),(1438,136905573990569),(1439,118211594494102),(1440,120410953302216),(1441,1292603468108496928),(1442,38689094629902750971019286),(1443,8634058074443668545626),(1444,10551929440923711389721),(1445,120410617741466),(1446,2028466291749516060052333485178886),(1447,70375053164576),(1448,73450951463257286632915132),(1449,4722848418613416312911),(1450,127007620407462),(1451,1053963273782313166),(1452,127008761233447),(1453,7505387856700126030729720984199195),(1454,73752592532275843088703636),(1455,15200693613226860347424),(1456,1049465171377447046),(1457,1121528813870252208),(1458,4722758340022389440534),(1459,4464634540575400001568),(1460,1121523315976626377),(1461,1094492921246490777),(1462,23287824478),(1463,1121523315976560841),(1464,86441664356061815668711446),(1465,7933050324479804768394),(1466,1040449725517127830),(1467,1035947225669755014),(1468,4722780864068645552154),(1469,13651113095330943262770),(1470,1121528814205796553),(1471,1292563883072307222),(1473,1089990971021205705),(1474,13577380161132188786736),(1475,1896072624640639046),(1476,16711885015),(1477,1612413468148555846),(1478,4722726788434101485590),(1479,1657386792527921231),(1480,576512435457097757),(1481,28412966809694823701012506),(1482,7453250304037310570635),(1483,12987084340326176464928),(1484,972895731240812751),(1485,12618090917005437362255),(1486,75264635376617605283127508),(1487,38689094625413994817773590),(1488,14564319433),(1489,247605539200120032794440384522),(1490,8855274911783164182555),(1491,1085496717980590253),(1492,1121523315976298665),(1493,972895730301067417),(1494,174),(1495,1585329197416046624),(1496,1121528814205984976),(1497,136904768413877),(1498,9187577559523492823249),(1499,1058466873409249419),(1500,13893156939),(1501,4722789853673566847002),(1502,4722888963654916227154),(1503,1675405039931908148),(1504,289712427268365160154757873716),(1505,187),(1506,13208413754460270772294),(1507,837768498281513018),(1508,1121528264047395016),(1509,4722789852024635015190),(1510,38690090763120168722120729),(1511,1040450275608436886),(1512,118761685926023),(1513,113813011087441),(1514,113813010128967),(1515,6174547993),(1516,86441553801713007995387935),(1517,810742502202261534),(1518,8929215044004330766538),(1519,1121523315976634537),(1520,16443400392),(1521,284758551638698843234070356047),(1522,38689094508320405579890717),(1523,1099010816001925320),(1524,128657693171867),(1525,864790096045736000),(1526,120406858768467),(1527,1121528812326559913),(1528,8560329705974331457736),(1529,8523413693231168536710),(1530,133605831139541),(1531,1040455772629491847),(1532,1094503917638443174),(1533,995415378779332754),(1534,7302553858654636807934968194465862),(1535,1121529913717514440),(1536,11437373169657520209951),(1537,13208386729564038815782),(1538,13208413748962376736809),(1539,129207314800794),(1540,1062978719844090062),(1541,16376365229),(1542,69521204589668203077222534),(1543,132506990280809),(1544,134156727894099),(1545,1117025214175502509),(1546,134156526633180),(1547,12322934004626561294410),(1548,132505581289679),(1549,1040450275608510671),(1550,129207784300717),(1551,851282596369686674),(1552,9187573055923462799573),(1553,16617114724944771795730637837180223498),(1554,8966158070098450620623),(1555,131955220422673),(1556,8486466158037581258886),(1557,38690090763108074094198816),(1558,837755298839748666),(1559,123616539322239865447612450),(1560,846849518089057877544720253000),(1561,98967724851368),(1562,1121523315305160857),(1563,986403780538114202),(1564,864776894657339417),(1565,132506923630768),(1566,73450730012249808406995078),(1567,120960976576539),(1568,112443752355270242096283730),(1569,8892393620597372199057),(1570,9150666051479267508390),(1571,129207314800841),(1572,136905507045564),(1573,8486466158589753491595),(1574,579425459663930110651060019400),(1575,70730646931632093585334472),(1576,8929264583050610270409),(1577,120960574972092),(1578,7600878270131204579382),(1579,103908211294240),(1580,8966203116541158547657),(1581,118761685827607),(1582,73752592428678206977310876),(1583,8486321992267675230262),(1584,16712114376),(1585,1666466560019808338),(1586,70126220951324129169359015),(1587,53199082463666751790989448),(1588,1085496717980942542),(1589,2271889873848535090615370251567138),(1590,1116991675178483832),(1591,127008760971369),(1592,104576031423285595711594522),(1593,118761684885527),(1594,65289927304997658451706002),(1595,13355924648408021327914),(1596,1103500670391722134),(1597,990912328102027403),(1598,1121528264315863240),(1600,136905037144264),(1601,8929206035155875651785),(1603,132506923532469),(1604,1117025764334338260),(1605,120960977158219),(1606,13651113095330339184727),(1607,127007486197895),(1608,8929206035155875692742),(1609,1630433372470599754),(1610,931039717589282765553613455432),(1611,901329760518984575619112189995),(1612,1085497268139139241),(1613,9150675064173530349741),(1614,133605092909256),(1615,1044962120432017577),(1616,93696068076206599713513494),(1617,104576031423286146071412815),(1618,1117025764334338265),(1619,121510733349021),(1620,134155184119965),(1621,972895731106177177),(1622,14832697501),(1623,111225898316026438285582384),(1624,8892141388778314014750),(1625,1666456664482406450),(1626,1121528814138753193),(1627,65289410570967669760229521),(1628,1121528814205984944),(1629,124806650757288),(1630,13466573562360965169186),(1631,132505044304017),(1632,134156190711981),(1633,127008023150791),(1634,576522881019273248),(1635,1085494518957547718),(1636,1085494518957662409),(1637,132506990485703),(1638,132506990485680),(1639,6641602578041531351174),(1640,990912328840200339),(1641,8966180598543021719758),(1642,1085495067505336465),(1643,113643749955257346237980728),(1644,576512435524599840),(1645,1099011914909573335),(1646,7490215850328657715346),(1647,127008761233513),(1648,1121523315238314134),(1649,13208805619304965660770),(1650,121504625573920),(1651,136903762043080),(1652,1094495120471548039),(1653,16711884953),(1654,1121528264315855048),(1655,1103511116020621519),(1656,13355924648406880313355),(1657,136905372803284),(1658,1896078671618916402),(1659,136904768684245),(1660,121510464995478),(1661,8560329705974532849870),(1662,14832836817),(1663,129757137445021),(1664,129207381631133),(1665,128107064975561),(1666,136904030462136),(1667,136903225057464),(1668,1878064824006230066),(1669,7600770183740147687454),(1670,1094495670428213395),(1671,11437499272096421175318),(1672,1089990971155439762),(1673,1058472920455176331),(1674,1040450275608486035),(1675,1040449725315375251),(1676,1121521114201645228),(1677,1053941280395296874),(1678,810742502403670154),(1679,8120926240),(1680,6641602578040793202721),(1681,136905507012792),(1682,981870484633411611),(1683,75264524642109965081100456),(1684,66497856829283426775498896),(1685,66526762369056),(1686,711654509138894875),(1687,1035926881885814886),(1688,1085495067438088337),(1689,1094495120403939478),(1690,1094502817254269082),(1691,1094495120404390089),(1692,11437373169657520111647),(1693,96718788228420168440864793),(1694,14905496164052754554914),(1695,968367938397724810),(1696,9187311814154826997899),(1697,134703060787329),(1698,9187577559522083152025),(1699,8855301948225745174700),(1700,9187406391946964574286),(1701,1950094376806318105),(1702,1441218405574606873),(1703,129207314800721),(1704,1058470171944239243),(1705,1324114368224616471),(1706,4722911480553876996152),(1707,1914089222441812010),(1708,1058466873409659027),(1709,8597119597583875178641),(1710,8080624277619236724887),(1711,120410483581067),(1712,963137300016918435382201303046),(1713,1121530463808970936),(1714,576496490458316831),(1715,193528072773663),(1717,8966135553199758000274),(1718,3539072),(1719,576496490458251296),(1720,963137299869344482792256454666),(1721,96768768655403),(1724,1085497267401220272),(1725,1085496718316142761),(1726,1085470876101877917),(1729,14765433011),(1730,136905506619545),(1734,35738154893344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5a07cc64d1589 0xe6c01e414b8cb2 0x2a0405f8ccc807b 0x122c22f41538ba2) (w 0xe3401e417392ee 0x167420085c4807b 0xf446041e78b32 0x8fe08e8d60807b)) (q (w 0x2aba15cc0c71ae1 0x2efc31e42bb8cc6 0x1f7c2bc82e38c72 0xbb635b86bf0dde) (w 0x1a5a1d4c57f083d 0x28c1594401959e 0x12b632f86968917 0x21da25fc5ff0c4d))) (q (q (w 0x134c57045c58942 0x1aae3568d648c83 0x1b6e2f9804f0e25 0x18a2384c42f0fe2) (w 0xe5c460470f99e6 0xb5c34a47e7807a 0x15dc31e481785b6 0x52c2098cac906f)) (q (w 0x43a44dc6f11a46 0x1214572410f806a 0x23be65e85fc91b3 0x18a2221c4430bf9) (w 0x181a49bc5c9090a 0x1ec42f349398cca 0x170a49fc5770fee 0x2e8462642af855e)))) (q (q (q (w 0x26be5b78c7c8b87 0x2132081c10300f1 0xf3c2d74a038622 0x28f62e58d309457) (w 0x13aa52cc48d146d 0xec2545c3bb077e 0x2b861868a9d84c6 0x2c760688b7f0f2d)) (q (w 0xb041b5c72506d5 0x2dfe18486b68e4b 0x175e1e685d70d0d 0x2e06128824b1971) (w 0x2efe46f85c711c5 0x309c40a846f103d 0x31fe0338820984f 0x16ba5a2c1191689))) (q (q (w 0x104c2874c858b9e 0x32f6341868109a6 0x120c2e982850c51 0x2aac3d0882c9ac3) (w 0x2aac57b88308f43 0x128406288269557 0x3468e4af789c2 0x199419886829a3b)) (q (w 0x2f632c80bc9acb 0x22d645a85431685 0x2d0e13f82850fd9 0x2d126b4c3cf0ab9) (w 0x146c2734b458a86 0x274c5a786e50ee2 0x208c188880c8a37 0x20262d988089ae3))))) (q (q (q (q (w 0x2e3a6bac4350be1 0x2eba598cbaf1662 0x1eea071c46f01c6 0x15143a04d778d5e) (w 0x1ab44814d7f8a8e 0x361e149876c9b03 0x36262c685890ce1 0x236a6c5c5c70d0d)) (q (w 0x32ea499c93301a2 0x10fc2924d8f8662 0x15043fb8cd9149e 0x364e02e816a9b23) (w 0x1e26cac12511a1 0xe146c94d97806a 0x2c41c181689b27 0x366e29e8c869b33))) (q (q (w 0x108a6cec5cb0c51 0x1b4406b4327864e 0x180c1c28c4881af 0x1b46058810c8847) (w 0x34c251ec2851479 0x1e22eac2850baa 0xa7c3b64d9f80ae 0x6740d188028edb)) (q (w 0x149410e85229b43 0xcc432e8682843b 0x1ab418886769b47 0x369e1eb859c9b4b) (w 0x21926d4c0410d75 0xc444984a039406 0xc446364dab91ae 0x173c3404dad910e)))) (q (q (q (w 0xe0c5e34daf8672 0x153c34c4db1870a 0x24007874e9b67 0x67442a4db5801a) (w 0xa7c24a863c9b6f 0x1ab40ce8be49b73 0x36ee02e825497cb 0x27ba6dec12f0f25)) (q (w 0x36fe32286470146 0x18926e0c1290d75 0x49c6e04c939926 0xf3c66f8b8e9b83) (w 0x370e19c8cba99bf 0xc826e2c7030bad 0x124439b4321948a 0x371e0c58850948b))) (q (q (w 0x2b8a6e4c54310a1 0x109c2934dcb8a86 0x91468e44278246 0x23dc6e5884e9b9b) (w 0x37461bf8c9a9b9f 0x23d447c8cd711f9 0x62c0c988029ba7 0x7441bd86069007)) (q (w 0x35ae3f68d6a9bab 0x200e40188b11009 0x20c2458c18b1169 0x209a45ac195031e) (w 0x146a6ebc1950342 0xe0c5f5451b8186 0x3c65d8d6a9bb3 0x3400488a09ad7)))))) (q (q (q (q (q (w 0x62c4124ddb801e 0x6644224ddd831e 0x209a6eecddd104e 0x20026efc193033e) (w 0x377e6ef8805031e 0x37860d5827b0771 0xeca6f1c7ed148d 0x7446e84de5898e)) (q (w 0x379e2ff822c9ba3 0x28ce28c8a331301 0x13ea1bec37d1bc1 0x28726f0c3ef1582) (w 0x11b460d8c511aba 0xfbc2bd8ac10f8e 0xfbc27d446d988a 0x340048cce943b))) (q (q (w 0x1c1e38386069583 0x196437888c70c89 0x31161bf8cc0918f 0x13dc27e84090a29) (w 0x30b661688f08a2b 0x31e65698c790cd5 0x1f8c23a84771bc9 0x267c6958b4f0606)) (q (w 0x11bc41a4cc18b6a 0x24c40338822999f 0x2dc44c088589abb 0x37a60de85f29bcb) (w 0x1826f5c0510d61 0x6cc69e425384a6 0x2bde1728af69a7b 0x11526d8c3791b61)))) (q (q (q (w 0x155453344558abe 0x109e2b0842694cf 0x2e5a2b0c3351ba1 0x1a8c65745598ab2) (w 0x326e0e88c9a972f 0x2e4a5d1c1b51745 0x155445845658aca 0x23be2c588ee9163)) (q (w 0x1c424cac6a51329 0x6dc14a455b8ab6 0x15562aa8b44852b 0x15621d9cd890765) (w 0x157c0f845598d4a 0x38e35480e283e3 0x1552388c6a71855 0xe146be45558316))) (q (q (w 0x8762af821c968b 0x1a5a2afc3cb0911 0x2e4e56786698cd2 0x2452615cd0b10f9) (w 0x6ec5f94caf9516 0x6ee004800d001e 0x342e42e811b1285 0xa3a6bec397005d)) (q (w 0x11b2147c5990042 0x15ec59a8de1040e 0x3746257853088db 0x191a202c4050799) (w 0x37866228cbb0fda 0x37b64768067101d 0x21c26f7c5431295 0x20426f8c8b51bae))))) (q (q (q (q (w 0x684417419f833e 0x13643244df391d2 0x37de029845e9beb 0x37e60ca83991101) (w 0x1d8a6fdc48108b5 0x14ec29b848d0a7a 0x1d8e0cf88308a77 0x37f605481a90211)) (q (w 0x364c0b48383001d 0x2a40198035195a 0x371e6e388709bff 0x3542700c0330019) (w 0x12943244d518452 0x38160d481649c07 0x21126e4cdc91209 0x371c703c19d032a))) (q (q (w 0x24040ca88749b8f 0x382e2a785349c13 0x3836484819510f9 0x242c4828c711201) (w 0x43401b810898e3 0x286c0ca8726806f 0x71400b8da89c1f 0x5b6169816c9b53)) (q (w 0x2192169c3630d7d 0xe5c4674e118a9e 0xf2c2658c0c9c27 0x6e431e4c0d897a) (w 0x125441b41b7836e 0x303660689e2906f 0x326a54ec31b1539 0x38566f38abb048e)))) (q (q (q (w 0x385e0e081bd1575 0x19d25e9c41b17a5 0x18042e04e19863a 0x267c3948ac28b83) (w 0x2aec1238de69587 0x35e63488d789bcf 0x116270dcaaf08c1 0xc6c1354459955e)) (q (w 0x387e1cd802e9c3b 0xe1a694c1b11a51 0x2843254e2185ae 0x6844004e23813e) (w 0x6545f548018346 0x21440cd88109c4b 0x1264522419b9b42 0x357e2418d5e948b))) (q (q (w 0x380a62ecc0b18b9 0x4dc02a4da18cbe 0x334609e8cd080ab 0x2cd2701c40b07f1) (w 0xfbc68a852f0382 0x344e68985849a2b 0x2dd22e2caf70b89 0x940f54e278172)) (q (w 0x16bc20c8a7d04b2 0x2d5a20cc5c90c52 0x1421e4e298952 0x330c4b44e2b88be) (w 0x2cf458f86469c5b 0x171c67d4b1f8d06 0x20bc0cb884e9c5f 0x38ce55588d29c63))))))) (q (q (q (q (q (q (w 0x21e443a8b5310fd 0x2dc09285229c6b 0x38de0ca890a8a47 0x205271cc1951209) (w 0x21e240ac9010346 0x38dc43f4e3b9c72 0x38fe05b8b4e9c7b 0x2dc69d80c112f9)) (q (w 0x34ee05b8e1e92fb 0x38fa70fc0b71af9 0xe340174e418a7a 0x1fe2722c0b71c87) (w 0x148c71a47f98ba6 0x39264dd890c9c8f 0x1912725c09b05f5 0x393627a867f0b3e))) (q (q (w 0x21fa608cc1116a5 0xe5c4694ca39946 0x34ec6f88b4e9c9f 0x249423789469ca3) (w 0x39560c788809ca7 0x2dc5a9876910bd 0x395e05b87f7149e 0xfa42d782250831)) (q (w 0x2e46f242258b92 0x7c4246887f09ee 0x1fdc5278d2d1cae 0x7c605b89d30dc6) (w 0x267a6f2c3eb13bd 0x67442c4e57816e 0x299c42a4e59920a 0x38245a74a67924a)))) (q (q (q (w 0x7c25a7c0b714b6 0x14f45a78a5b1b8e 0x154c6c38da083e3 0x216443c83651a4a) (w 0x2dc52d81f1120a 0x89465641f19a76 0x262c04d864a844b 0x12346be8b4f89ee)) (q (w 0x119411285811c8e 0x14f43fb8a4f19b2 0x7c469d8a5b067e 0x39c5a74d87816e) (w 0x391c5a7c48d09ee 0x32b424282250b02 0x296c19f853d1be2 0x2db469d899d03e2))) (q (q (w 0x89605b8a5b1b0e 0x296c1128e3b1c81 0x148c65142259a76 0x10142468b6d016e) (w 0x2dc2a88a5b0a7a 0x391c5a78df0880b 0x2dc19f87f7149e 0x390470484050b02)) (q (w 0x7c469d8a5b0a7a 0x38ec237867a83e3 0x7c4492894b128e 0x2dc29e8d3b044a) (w 0x89613c893683e3 0x101605480db0215 0xe6c1e6839915b1 0x1bf62bf86fd17ea))))) (q (q (q (q (w 0x154a3fbc5ff1999 0x339249bc57f17ea 0x220256cc0b714b6 0x1ada5a7c87508de) (w 0x13342a94b6d862e 0x334c1f0879f1947 0x26ec4304ce58bfe 0x274c3bd876914ce)) (q (w 0x1e7c2468e59016e 0x14f4672893707c2 0x299e0f88ad914b6 0x44c3b1c8010ec5) (w 0x32ec104820b050a 0x2d441c18161070a 0x30241e689c30fee 0x5862a881850bfe))) (q (q (w 0xbe43f680350e55 0x26746f8898d040e 0x16c4301868b0c8e 0x334c2bf86fd07d2) (w 0x58c03b4207830a 0xe9c339864d0d2a 0x2e3c30c85f504ba 0x267c2da87c50fc6)) (q (w 0x6544428881169e 0x614706899d1c12 0x37c401a8e49016e 0x14f469d8e09133a) (w 0x584656820714b6 0x5860f88ad914ce 0x58432c8ca31c99 0x12cc6be89ee82c7)))) (q (q (q (w 0x58c2c0879f0c8e 0x5841f086590de2 0xbea0b1c0b7067e 0x160423986470966) (w 0x58c65685cd0ffa 0x196433f86f1067e 0x196433c416382c2 0x1aa4356890c83e3)) (q (w 0x2dc6138cd90417 0x4bc0b280570ec6 0xcec0e0838305b2 0x3bc076817f083e) (w 0x38fa077c4b30e7a 0x108c65d417f8416 0x37c4198832b083e 0x102c3fe80ef02fe))) (q (q (w 0x11cc6518cad0ba2 0x1bc429e816303e2 0x58432c867f167a 0x270c1e640ef9c8a) (w 0xd320b0c5ff16a2 0x36dc48041639a5a 0x3bc269855282ff 0x14f44c78e5083e3)) (q (w 0xb6607780b714b6 0x243217cc19d10c1 0x1e841d842fb93aa 0x2dc72182d88657) (w 0x140c65681f085b3 0x1ffa077c0ef05b2 0x13346fa41f1816e 0xe9e05b8cd885b3)))))) (q (q (q (q (q (w 0x1fc22d8c1df1909 0x37cc68f46798aea 0x1334269879e8dfb 0x21bc0ca856e8e7b) (w 0x12343c5898f1956 0x23f45a9899f0dfa 0x23a447688f70a7a 0x372a37ec0b7142e)) (q (w 0x2dc1cd886f1422 0x23dc2c08c108ec7 0xd7c1878d4a8fe3 0x15bc44a882f0f2a) (w 0x67429e84d30a0e 0xba3ffc0b7109e 0x14f4427819d0ec6 0x2dc50b88e911e2))) (q (q (w 0x32b45c482968ec7 0x1bf432c87f10ec6 0x23b4478853d142e 0xa5e72280ef11ee) (w 0xf8449b873d0aa5 0x16cc59846fd852e 0x17d4103898d11f2 0x334c37d83e918b2)) (q (w 0x3bc65688ed0a7a 0xe741398db0840f 0xdaa0b0c1610fee 0xeb46e9836b8596) (w 0x9841328733130e 0x2ebc07187950f1a 0x6540b088f90b6a 0x23cc476888f10de)))) (q (q (q (w 0x234447483110d4a 0x34ec47a815111fa 0x81c65685510a7a 0x391407782970dfa) (w 0x406080816481c7 0x92c39886c5097d 0x205c1af8387075a 0x2c8418385ff1892)) (q (w 0x213c3ff819d0de2 0x23a432c853d07c2 0x23e20b0c0b7142e 0x17442fa8df31662) (w 0x19fc40b83310b66 0x2e2459d8cbb0de2 0x14f40b08cad0846 0xea420f865911a2))) (q (q (w 0xf845c48b2082c3 0x3782103c3350cb2 0xe0459d889b065e 0xea40b08207195a) (w 0x23b414b80e30cb2 0x2dc38840e381de 0x5861c988be81df 0x2dc0718393005d)) (q (w 0x38e0ca8884805f 0x2222103c19510d9 0x32ec6f14297816e 0x107e2e98622865f) (w 0xc62017ce1f005d 0x1b16017879f0e7a 0x1c5c1d88b0b05e5 0x2dc3f246fd8e66))))) (q (q (q (q (w 0x5ee05b817a8e23 0x15ca272c0b709c9 0x2dc2b74573816e 0x149605b85248adf) (w 0x15c2290c0b70a41 0x2dc2b54571816e 0x13a605b84e88ad7 0x139a275c0b709d5)) (q (w 0x2dc29344e7816e 0x1d8e05b89e48a4f 0x2dc23cfc0b71659 0x2dc5e547e5816e) (w 0x1ffe05b8bcc8fe3 0x287a400c0b71349 0x2dc4e94889816e 0x1fee05b87fa912b))) (q (q (w 0x1b9249bc0b71775 0x2dc2cd46e5816e 0x263605b8c308b37 0x11a24cfc0b71351) (w 0x2dc3b44469816e 0xfde05b83f68ed3 0x2d9a4d2c0b71779 0x2dc4ca49a9816e)) (q (w 0xc0e05b8302932b 0x14e2043c0b7010d 0x2dc6954539816e 0x19ee05b867a93a7) (w 0x364249fc0b7127d 0x2dc15149d5816e 0x279605b8a8a8547 0x146a508c0b717c9)))) (q (q (q (w 0x2dc3b6451b816e 0x287e05b8cc08edb 0x26e2533c0b71aa9 0x2dc65749b9816e) (w 0x2b6605b8c709517 0xc92585c0b71989 0x2dc51a4325816e 0x2cb605b8b9e946b)) (q (w 0x2e4229dc0b70a75 0x2dc5614b31816e 0x28d60618a34816f 0x198c561cbb50d25) (w 0x2d463b884e89677 0x128625085c510d9 0x21a2e2c2f713dd 0x2c045c540878236))) (q (q (w 0x106c4b687591356 0x164e2c9877296cf 0xfec21e800b18e9 0x14825b8c46108be) (w 0xe2c01e4b8b8836 0x16142978b349723 0x2e7e1f7842f1712 0x2e7a5ddc25b1759)) (q (w 0x15c0b34b9f8862 0x2f2e6398526977b 0x185a5e6c38d121d 0x1e2c3e285710892) (w 0x17445f04be588ea 0x15c25f0c6870d06 0x31fa608c4670a82 0x1ff42ec4c3184f2)))))))) (q (q (q (q (q (q (q (w 0x130c04787368bb3 0x1cde2588b74811f 0x2d8a638c6630f95 0x5ea126cbb1049a) (w 0x21605d80fb010a 0x2ee2b58e570f15 0x654441839b1199 0x2ee35280ba98eb)) (q (w 0x44a5e6cbcd1199 0x2f3263fc16719fa 0x33f40404c7598ea 0x119405d4c858216) (w 0x57e0af80789947 0x32be02b812f02cd 0xb84335850b0169 0xe620a803885c3))) (q (q (w 0xf3205bc6a7016d 0x16a45b7820509e2 0x102422d44f18b9e 0x103c2048b388cd7) (w 0x331628c89049983 0x334e07680e91435 0x160a66cc495052d 0x12146404b6796ce)) (q (w 0xa7c08b8b1c99cb 0x34ae14f8b1c9a3f 0x149a6a5c7710ab9 0xb5c34b4d55892a) (w 0x361e33286831afb 0x22126c8c8170d05 0x1ddc2934da18386 0x35de6bb85fc8eef)))) (q (q (q (w 0x117c03d804d04a5 0x372e13c807a9b6f 0x2eb26e9c6ad17d5 0x350c6e98de184de) (w 0x378e34386830ba6 0x181433f8d431ba5 0x39064db85d11beb 0x296c6f18209079a)) (q (w 0x296c387caaf0e1e 0x115c5434de38416 0x1a546e984f5165e 0x17fc5628817099a) (w 0x296c3318683167a 0x32ac1ce4e438416 0xbfc016833b04b6 0x19fc26684f709ea))) (q (q (w 0x374c123824b06ee 0x198c59e868305ae 0x374c302869314b6 0x198c3418b3d05ae) (w 0xcee6f1820b14b6 0x296c33184cd0d2d 0x15dc32a8d0e9c8f 0x2424485890f11a6)) (q (w 0x35945b846558d5a 0x186c1ca8acf1ba6 0x285c34a86970db2 0x19fc2d98b3d0caa) (w 0xbfc05c8683060e 0x13dc27a8bd1079e 0x16045fa833b1c8e 0x198c63886831c86))))) (q (q (q (q (w 0x378c1e5820b14b6 0xddc6e942ff9712 0x296a19dc3730d2a 0x33dc55742ff85fe) (w 0xe4c11743738c42 0x8be1228df70462 0x8bc1b982570519 0x198c4f8422f94b6)) (q (w 0x8c40028c28848b 0x18942e9833a851b 0x9141468bb506e7 0x2abc638866305fe) (w 0x8be52d820b045e 0x28a2122c6ad1211 0x3472117c22f1bee 0x347232ac68305ae))) (q (q (w 0x1952514c3390662 0x27c432ac695167a 0x30a64db83cc93e3 0x296c614866313e1) (w 0x8be117820b0bfe 0x242a4f8c6210cfd 0x34ac4694c298d5a 0x368267bc6ad121e)) (q (w 0x26746968cf70552 0xc1c5d6839b072e 0x1a4c6568d051356 0x286417f8d810cda) (w 0x198c1b98a170b02 0xf3433189f118e2 0x198c5da8a5b08fe 0xdce52d847f079a)))) (q (q (q (w 0x171400381ed1775 0x192419d862105ee 0x13346828cb50cfe 0x2aec2ff8ac50b06) (w 0xf343318c7106e6 0xbde1178a5b08fe 0x2d8c31485d1189d 0xb5c6e9433b897e)) (q (w 0x1a324f8cb2f06e7 0x33da346c33b0c3a 0x37d43114c4f824a 0x2fbc17f89f10d1a) (w 0x2fa682ca5b05ee 0x1a1a05fc9b70ba2 0x2cbc6e94d2b8c3a 0x10f26f1c69915b6))) (q (q (w 0x117c2c18c4b1576 0x1bc469589b71762 0xbfc17b833b1a0a 0x23e2117c22f14b6) (w 0x28543cb42f7853e 0x8be117820a8677 0x2cf43418c0b06e5 0xdce331854b0d2e)) (q (w 0x1c3a05fc0bf159d 0x243a1b9c20b06e6 0xdcc117470f8d5a 0x2fbc4f8422f94b6) (w 0x2e84117437394b6 0x187c1028bba942b 0xb5c1b9828d1ba6 0x181417f868106aa)))))) (q (q (q (q (q (w 0x26445a586971542 0x8bc26a8acf0996 0xd562178a15079a 0x2a841aa861b08c1) (w 0x296c50a83cd045e 0x282451a8a0a86ab 0x33ac6c08d3b133a 0x4541aa83cf14b6)) (q (w 0xbfc1e684cb1696 0xd561058a15045e 0x289426589ad0975 0x8bc17f8acf15a2) (w 0x35aa1aac355142a 0x52c3248b8105a2 0x169c2d78585040a 0x2eea102cd630b8e))) (q (q (w 0x16942e2800b0462 0x19145c0861f06a6 0x358c0a581e30c92 0x2a7c35681e48b4b) (w 0x19b430487ab142e 0x1a720f2c3070b1e 0x7946e986051702 0x15740ea87730e2e)) (q (w 0x161438784f10b52 0x358c10283cf0b4a 0x286417f8d810b8e 0x13543d78cfd06aa) (w 0x7961178aaf0996 0x13c611786051541 0x174c30d8adb1ba5 0x313c50b49918d02)))) (q (q (q (w 0xe6c1c9899d1412 0xb5c6e98329175a 0x264434b83071b02 0x33f41aa8a1909e2) (w 0x8bc22f8aaf09aa 0x16043228a5b05fe 0x1ebc26a84cb03ca 0x8bc52d845f155e)) (q (w 0x1ebc10544f18416 0xbfc6264991845e 0x264450a84f106aa 0x61c0b388509417) (w 0xe6c4188a090362 0x10f4002804d1bd6 0x11944ba84d70a12 0x241417f89031416))) (q (q (w 0x8bc2788b0906aa 0x296c4c88bad142a 0xdcc34b41878d5a 0x2c241e684d51ac6) (w 0x8bc52d820b03ca 0x2eb20c3c187142a 0x7966af82531b96 0xe4012827904b5)) (q (w 0xa342e181e5175a 0x1eac6758b8908be 0xdcc6b185ff0706 0x18146e98d430d2e) (w 0x61c1058d611bc6 0x1a5c1b9868314b6 0x378c3028dd31a86 0x61c52d820b1ac2))))) (q (q (q (q (w 0x61c241820a804b 0x374c6a18d908073 0x358401c862704fe 0x79652d81870416) (w 0x3594107861d1b6d 0x1a2c6e984610cfe 0x390465681e50c0a 0x82c6b08039004a)) (q (w 0xeda0c3ca5b030e 0x940c381e589a6 0x26dc58440258072 0x2e247158b768073) (w 0x1ab4480418788c2 0x1e743b7420f804a 0xf5c2b18b9b0bea 0x8646bb422f8aee))) (q (q (w 0x2e246c042538436 0x83c52d820b045e 0x19644628b9c845f 0x296c50c822f0e1e) (w 0x17142098680845f 0x291c32289ad0146 0x45c506428d8cb2 0xe6c4ce8a0919ee)) (q (w 0x1a5c2a78bad04f2 0x2e244f88bb31b02 0x181418382091ba6 0xa3431186290d02) (w 0x16041228c29045e 0xbfe52d820b067e 0xbfa1aacacf0d85 0x2df4281843b0d16)))) (q (q (q (w 0xa341aa83cb0826 0x946148581045e 0xcfc122820b14b6 0x285a117c20b0f5e) (w 0x2eb2117c22f1786 0xf3420485af04b2 0x8244f8869709a6 0x33ec2c286591a46)) (q (w 0x171c5b189f51712 0x82c52d8025045e 0x374c19489ee845f 0x291c32282cf0146) (w 0x38bc122428d94b6 0x360410785f50ac6 0x2d5c50c8c2909fe 0x1c3c0128cfd0f5e))) (q (q (w 0x7dc26584d50c8a 0x2a8452d820b045e 0xbfe105822f03ee 0x16142c085a50409) (w 0x132c3d78b5705fe 0x940fb84d509fe 0x82c1178cfd14b6 0x94117840f0912)) (q (w 0x20c406288d2845f 0x90c11d834e85ff 0xdce3d08e3286ab 0x8721dbce1f11a5) (w 0xa7c17a421d80d6 0x25b43f08520881f 0x19fa278c3d7092a 0x14263e5850388e6))))))) (q (q (q (q (q (q (w 0x2eb22b1c00b0871 0x378466645a584e6 0xc6618c84b68b87 0x296c117828d0de1) (w 0x149c1ed8dc0851b 0x1f742cb897312e2 0x1edc32b8b010ef6 0x15dc2f087d30f66)) (q (w 0x1eac50b828d0e1e 0x130433184cd057a 0xf346e982450b02 0x16cc2e885d30b8e) (w 0x108452d866d0416 0x1e8c29343db9852 0x133c56244b78b2e 0x18145be45c589ea))) (q (q (w 0x149c0bc84ea8c3b 0x1d5c3ac8a4f1462 0x195e21083d70f86 0x1952361c6ad1021) (w 0x19562ff85f114ba 0x195463485b316cd 0x195663886631876 0x108432284f10e1d)) (q (w 0xf5c32a8c290b02 0x198c63884cd048a 0x8bc012846503ee 0x82c13c8a1914b6) (w 0x2f8c38744f18a7a 0x16041e684cd0c8a 0x16cc2e8868b1852 0x18a431384bf048a)))) (q (q (q (w 0x296c29e84f116c6 0x13c610582791432 0x1c3c24a8577096d 0x1eac50b828d024a) (w 0xf346e984210cc6 0x1814614858107ae 0x9142d985d10ba6 0x2d8c3148627097e)) (q (w 0x34ec5048a5b0416 0x1254322870e851b 0x30a42c08657091a 0x198c6388ac5048a) (w 0x13c4146846503ee 0x19c5d686c304f2 0x82c1178a091432 0x7da122ca5b1a76))) (q (q (w 0x82c52d822f1676 0x181424683da851b 0x189c25f84730bea 0x8bc0128b630c52) (w 0x1cf21edca5b0416 0x12140fb828d18e2 0x2eb4361827907b6 0x282450c8d8100ce)) (q (w 0x34ec105822f004a 0x2ed2122c24514b6 0x35f45f0428d8cc6 0x1ef41e68dd3099e) (w 0x189c2e885d30c0a 0x1b0c13c80250c52 0x9145048bad00ce 0x82c69d822f14b6))))) (q (q (q (q (w 0x339414681f6804b 0x282403386c3004a 0x82c69d8a5b048a 0x17443144025845e) (w 0x152c56781f7045f 0x2eb43618279004a 0x82c1228a0900ce 0x3202012ca5b1a76)) (q (w 0x181467f420b8bfe 0x444014886a848b 0xcc4fc82150226 0x174c3fc82850672) (w 0x2f7c65a8584842b 0x83a1edc5d314ae 0x9bc45f4025804a 0xf6c44c86051972))) (q (q (w 0xf32107c7cb0cca 0x2abc1268cbb16de 0x31c41ed8665041e 0x395c5af420f8f96) (w 0x9e400881a307b7 0x340048beb1866 0xc1c5f78665001e 0x1a1c33f825d0c0a)) (q (w 0x12de01286290c46 0x1ec42cb83c70bc1 0x15dc44486a11602 0x346c6978a470e96) (w 0x18142ff8cbb0fda 0x174c2d980250bea 0x2c0467143c7896e 0x15dc2d980251112)))) (q (q (q (w 0x32ec3f68a470e96 0x34746978abb0f26 0x32ec007800d0012 0x1a52278c4b70ba6) (w 0x2cbc25b85d118c2 0x2dc21e3c3c709e2 0x1a5c05f84cd1a76 0x1994341832305ae)) (q (w 0x35942ff85d1079a 0x2a4c40b84b7078e 0x1a0c16b84010d1a 0x12dc2e883c70cca) (w 0xf345678cd0817f 0x72c25584de878f 0x83c05f42dd85ba 0x12de01283a6817f))) (q (q (w 0x2fc2418465133a 0x15a41468aae89e3 0x195616b8682851b 0x14f415dc2bb1585) (w 0x13c605f84f10caf 0x1a362e98c990d11 0x946568d21074d 0x1194241847f0caa)) (q (w 0x1956348868f0d1a 0x19541c2819b074d 0x19562328483004a 0xa3632a847f0519) (w 0xaea32ac5ff0ad1 0x2fe05f8657051a 0xa3605f8397117d 0xaee31c8a8f1111)))))) (q (q (q (q (q (w 0x2e427184f91245 0xc1c2cb87f1079e 0x2c0433f86830b66 0x1a4a271c48d1112) (w 0x193427146578f7a 0x24a414f86390c7a 0xa3446b8889151e 0x138e01280bf041e)) (q (w 0xc1c2328aeb07b5 0x17440bf8689074e 0x2404012853d159e 0x5844764689817e) (w 0x58605f892f09c6 0x2df40bf8465074d 0xddc15944e38a9e 0x35946a480a30db2))) (q (q (w 0x196458f86450c8e 0xa3605f828d0de2 0xa34497857702c1 0x2fc49485df0b02) (w 0x153c3444161841e 0x17b40298ac50872 0x5844958abb0bfe 0x138c1e6428d817e)) (q (w 0x138e012853d0872 0x7dc12e88151add 0x22642e9841f1876 0x138c34c835f048e) (w 0x14c14686650cc6 0x944808abb0bda 0x2fc0b0892b0bfe 0x32ec1f6817e851b)))) (q (q (q (w 0x205c2e8835f075a 0x295c32c8c49060e 0xa342c18cb50de2 0x1ca40b0892b0bfe) (w 0x83c05f89011cae 0x6344be40bf804a 0x2fc420385a682c3 0x83e54187fa82ff)) (q (w 0x2402146c3d50b2d 0x16f410f441f9b56 0x8e402384410856 0xd441a685230a4e) (w 0x1f5c3ea86c70ef6 0x13aa271c1250c7a 0xf7435045bd8ee2 0x6d40dc85e687bb))) (q (q (w 0x149c22984ea8d13 0x1b0e24186268d1b 0x21da387c03100fd 0x1d5e0ca87e7072a) (w 0x1d5c48183891721 0x1d6658a87fa8eaf 0x19f633e82db0679 0x19fa38cc2d70e31)) (q (w 0x1ed43fd479d8b3e 0x14164e685048f47 0x1ae23d5c48115f1 0x11bc2b946b98582) (w 0x1ede31a85268f67 0x31aa3e9c1d11271 0xb9c0f347e183fe 0x1fe63ae889485cf))))) (q (q (q (q (w 0x14d23acc4210eb1 0x12e21acc64306b2 0x286266852b0142 0xf601e83931181) (w 0x1254295c4210a4d 0x190e46d88d711c2 0x12543bc8a31146d 0x21ae21f84288ef3)) (q (w 0x2a8a43bcbc51211 0xd3c02080170432 0x22fe350871d0dca 0x25bc01f801b0d75) (w 0x1a8c55c88de9183 0x1fe43e1492391ce 0x24e65a888948f87 0xb24551497187ae))) (q (q (w 0x3ec0fe8015047a 0x5607e83b1010a 0xeb412f826316d9 0x2d342724085875e) (w 0x14c466e853481f7 0x7f60c487ee81fb 0x1a8200ac0150759 0x1e8c2f34263804a)) (q (w 0x13a449988788593 0xc4447445e78aba 0xf6c43847a391fa 0x49447c497d804a) (w 0x181453f4991928e 0xa7c49b49f1839a 0x31451784e89413 0x28363d780be9417)))) (q (q (q (w 0xef41e085e11235 0xc4463a8324942b 0x941cb88e512ce 0x149a50bc38d121e) (w 0x1b7c60d8a4f091a 0x25244c081251712 0x3ac20d8b9f0172 0xe4c47d8c751606)) (q (w 0x1c0a50cc39b1106 0x2f2a517c9cd1712 0x2f2251ac981024a 0x2e2423083e30c12) (w 0x182450b8a19145e 0x9242f58230942f 0x2c9c124c25b1bee 0x1184314862707de))) (q (q (w 0x120c13c8a9308be 0xe5c1c98a1712c6 0x267a50bcbad0bd7 0x208463a86a908f6) (w 0x12347054a17942e 0x45c4a484eb10c6 0x1e5c5ec80d1022a 0xe5c1cd88e51106)) (q (w 0x286623083cf18ea 0x285c49e88fb175a 0x35b44e788891462 0x31d471f4a1788ca) (w 0x28be29e839f004a 0xd7c34c85f51709 0x24bc72b8d6f0f8a 0x28bc1cf802518ea))))))))) (q (q (q (q (q (q (q (q (w 0x17d450b861694b7 0x35bc3e2835f0d32 0xe7c0128c751cae 0x286250bca5b145e) (w 0x220c2f5893d1ace 0xc2460045eb9a76 0x1ac11f82950d6e 0x254c48f879700d2)) (q (w 0x34ec4418c75115e 0x23040e24a1991ca 0x22bc4a9891f0612 0x1adc15c87f09183) (w 0x23041d683610686 0x48408e85370836 0x22bc4a9891f022a 0x1ca469d888318ea))) (q (q (w 0x9444a875d1cae 0xd840e248c1873e 0xa5435d834d145f 0x1b9406380cd00d2) (w 0xe7c0128d6d0d8e 0x230429e8bae94b7 0x24bc52d81251292 0x1e2c4e787710bd6)) (q (w 0x247c72b8d6d112a 0x220c63a88af12a6 0x23941cf80251a76 0x9844668821072e) (w 0x23ec50b826504ce 0x118401682488bd7 0x9e469886c308be 0x2eb4016c483072e)))) (q (q (q (w 0x362a124c5eb12c6 0xc44420896719d6 0x1ada460c307061e 0x5e415c834d06c2) (w 0x1fc411f8b7e942f 0x1b1c14a8a170dca 0xa561cf80251ada 0xa5412f83631add)) (q (w 0x9472b872915c2 0x247c0318065073e 0x220c63a88af12a6 0x2eb41cb88e51a76) (w 0x196124882111f6 0x92621982290be5 0x19cc2d98c311875 0x220c5678ac50c9a))) (q (q (w 0x97e39689871a76 0x20865ec8a351279 0x31c44b3825f1292 0x220c63a8aa11182) (w 0x23941cf80251a76 0x106c55d8583072e 0x1dd436e85ff0be2 0x22e212fc3cd0e52)) (q (w 0x17fc66587f70b92 0x97446083b09173 0xe7c0128c751876 0x259c12e8ab69183) (w 0x23042d085c704b6 0x2aec2c188b904be 0x23941cf802518ea 0x82c604425f872e))))) (q (q (q (q (w 0x1fdc2ff8cb90b06 0x19345f389488417 0x261c1a78673024a 0xeb4394872d0e36) (w 0xd7c10589670622 0x1fdc61d85b30caa 0x31d412f821704ae 0xe7c0128d3b1106)) (q (w 0x258c1cb88e5125e 0x128c5ab420b975a 0x296c49e81251292 0x22bc4a9891f1432) (w 0x24bc69d888318ea 0x946b68717139e 0x252212fc8e5073e 0x1d642f281151916))) (q (q (w 0x8f411b8241069e 0x1a843d88d6d0d8e 0x24f462984f68eb3 0xeb469c80b906be) (w 0x97c0f981fb05e6 0x34ec4418c750eb2 0x395c394895f125e 0xe7c0128d6d0e2e)) (q (w 0x1ac14a48b991ca 0xec41b1830d00d2 0x9472b8729075e 0x153443148c1873e) (w 0x153609281171292 0x1e5c05c84f71279 0x22e4266854d02f6 0xe7c0128d6d139e)))) (q (q (q (w 0x220c49788e51182 0x254c4578c751a76 0x141c420454d923e 0x19dc060893d12ce) (w 0x7fc0fd898117b2 0x1d645ab825f1292 0x257c2a684d30996 0x35b44e78e570fc6)) (q (w 0x2394460839f004a 0x31d469d8883125e 0x97e48f8953115e 0x220c63a84211041) (w 0xd041d6454d9a76 0x940f981fb05de 0x2f844b34759873e 0x34a2410c3070622))) (q (q (w 0x1d2c2428339016a 0x17445f086650c52 0x2d1434b80b712ce 0x20841d6835f14d2) (w 0x1ca45ab843b0962 0x2a042a689491cae 0x9744b1825f079a 0x23341cb88e51182)) (q (w 0x22bc63a8d3b1106 0x22543bd891f12a6 0xe7c0128d6d139e 0x24bc2f5820b12be) (w 0x7f23a5c8fb00ca 0x153c4b388630622 0x15344a4874b02a6 0x97412f83cd1502)))))) (q (q (q (q (q (w 0x23341cb88e51182 0x225439489cf0ef6 0x82c4af8e571ada 0x17ac4b18065125e) (w 0x254c48f839f004a 0x34ec4418c75115e 0x2b12032cbcd11f6 0x11fc5578acf19de)) (q (w 0x82e21786da82a7 0x97e4e780b902f5 0x32da2a6c0c11659 0x1fdc32a45eb8352) (w 0x43420a8b088db7 0x4cc0b2474b8212 0x5560aa815e9043 0x1a0433189f70d0d))) (q (q (w 0x21060d6808082bf 0x139a15dc5770575 0x22245188e3f17da 0x22be662890290c7) (w 0x217a45ccb7b1289 0x133c25e48e596f6 0x247e688868311f7 0x24be0c280771339)) (q (w 0x98a49ecd131669 0x220c43e8a731a12 0x25261cb88d09107 0x143a4afc39711cd) (w 0x358c6c584d51502 0x258e06284e88a1f 0x13924b3c11502cd 0xaec48749f7891a)))) (q (q (q (w 0xaee012890b1212 0x1002487c9cd08c1 0x18a250bc3cb0cc6 0x128c5a54a1984f2) (w 0xf5c4fb4a358796 0x174e2e9862894b7 0x192252ec2791759 0x371a534c65f0952)) (q (w 0xccc1dc4a739c16 0x196432242818502 0x2fe19a80be8c8b 0xa0253fc0f71169) (w 0x135c1704281835a 0x6960d28cae85c3 0x2d5a3d9c6a90f65 0x1aa45f24a6394c6))) (q (q (w 0x1a9e3538a9c9507 0x1cf2388c6a50e21 0x6d4374473d8796 0x1f862c487e08dd3) (w 0x146a506c3351419 0x6a410a451b831e 0xb7616f82dc842b 0x179a047c3bf011d)) (q (w 0xefc52245e789c2 0x2a761e58486948b 0x94a192c6ad0649 0x941d74253836a) (w 0x1a8c53343af873e 0x1aa63548b0a8d47 0xf2102cac50409 0xcb400446ad8f2e))))) (q (q (q (q (w 0x2b244364a678666 0x2ade52f8bac9547 0x192255cc9770799 0x1240b74ac39c96) (w 0x23b2024c14f0292 0x52643a8925024a 0xe9a0a7c1250a55 0x2442564c19308e2)) (q (w 0x2a8c44240e381c6 0x1e8e3d188d095f3 0x238c486831112c9 0x21f466b88849617) (w 0x2c7e3548964962b 0x2c9e0a5825103c5 0x201644082671009 0x36c6fe4b3b90e2))) (q (q (w 0x10164c78404968b 0x28b2052c0db0149 0x1240b44b4d8cc2 0x2d461eb84e48093) (w 0x2d7e4c6870b0f49 0xa7c2938a1306a1 0x34443e4a13892a 0x31441d4b6791be)) (q (w 0x2db65a884e711be 0x24025b8c0d10fcd 0x31225bdc90d08de 0x23e2543c603150e) (w 0xe344ce4b7f88de 0x174e13985d2970b 0x192a1abc65d06ad 0x14d436480990382)))) (q (q (q (w 0x12bc5e8843509ee 0x69c085464b9ba2 0x2a643244b918062 0xf3254cc6611b06) (w 0x2a643f68cbb13d6 0x28dc62a8b668fdb 0x139461584e709ca 0x11411b86e893d7)) (q (w 0x58a54cc34d0696 0x2f6a0b1c84506ca 0x20825cec26d04e2 0xc421648218152) (w 0x2ed64028d6e973f 0x22025e5c39711c5 0x340c57d4bcd8736 0x34b44274bdf8c46))) (q (q (w 0x46669288f10232 0x2cf25f1c60515c9 0xd944804b3d8cb2 0xa0c6ce4be590aa) (w 0x20e418789048507 0x2fb66ca88da97cf 0x35ea5f7cb3d065d 0x2ed44384bf184e6)) (q (w 0x386441c4bb5804a 0x30a601289051296 0x30c6440818910c1 0x24c2147c28f0b2d) (w 0x29443b44b1f963e 0xba3b4c4950a32 0x68c4114a5195fe 0x30f60038c3c9867))))))) (q (q (q (q (q (q (w 0x10fe21f84470bc1 0x80610081f50b31 0x1bc459e82d7065d 0x15fc71144478296) (w 0x129428084f6989b 0x12b62a884ac989f 0x7aa629ca53005d 0x314c2578b07053a)) (q (w 0x96465d86610d2e 0x2a045f185af14fa 0xf341f485c91992 0x36fc34141eb9092) (w 0x2a065eb8c38853b 0x2096412819d1061 0x209454081a11b91 0x23dc2bb88f4904b))) (q (q (w 0x2f5e62f88e09503 0x2f8e3aa8cc10799 0x260462ac39311d1 0x29fc0128d6d139e) (w 0x317e41888d30182 0x942b9846513e9 0x343c62a4c6b94fe 0x2dea62ac0c10e2e)) (q (w 0x11942d98c6b0936 0x1e543f585730cee 0x9462f890518aa 0x29fc1b988d31222) (w 0x286a3f5cbad1062 0x111a62ac0db01ca 0x361465e4447964e 0x1de42914c5f8cb2)))) (q (q (q (w 0x1bec1e64779892a 0x3740c146fb9196 0x51c65389bc9197 0x12a61e58c070952) (w 0x1254635c1250a4d 0x83e107861898eb 0xf6a30cc4cb0215 0x323449a4c9984ba)) (q (w 0x16342c3894112a6 0x21e441b887e926b 0x654440483790fa 0x20443cf890c92a7) (w 0x186626886188f3f 0x371a078c0f11625 0x73c58b4c8d8716 0x105c10985dc962f))) (q (q (w 0x307c3478648882f 0x171c5c48a56995f 0x2b0465d8abe996b 0x319663285a89583) (w 0x2cd441480291015 0x2abc67e8c24996f 0x32aa612c02f18a6 0x292c4b64c538a0e)) (q (w 0x12cc60f4a4b8f16 0x32ae32c86450c8e 0x148a65ec0c11301 0x307c0b64523891a) (w 0x32ac0a5416d8566 0x327664e8c1a9957 0x1a123cec79d09e9 0x119457446859586))))) (q (q (q (q (w 0x6e463b88a69587 0xe6c4424ae9836a 0xe4c0324cc1919e 0xddc302869880cb) (w 0x1b940458526998b 0x334644a877b023e 0x304372834305e1 0x233266bcd6d0e2e)) (q (w 0x35e4562406580ca 0x125c064868c919b 0x1a3629e80b6892f 0x14e23180530f91) (w 0x1fc266ec4030fc1 0x9437281f10686 0x19bc0f84ce3873e 0x22ea0f8c39f004a))) (q (q (w 0x214245dc38b072e 0x106c5ad4cf78236 0x153c246853716b7 0xdca67dc1151c16) (w 0x1fe422a4cff8712 0x1f763ee8c4088ab 0x34c23fcc4cf1829 0x150444e4d0384f2)) (q (w 0x20ac6eb4d058a7e 0x1504233856a9057 0xd6e4e6835a9a13 0xf72510ca2100c9) (w 0xf7614f8a09187e 0x118261fc6fb0c95 0x3144714d139512 0x1a942b94d1d907e)))) (q (q (q (w 0x34861c7887e8d4b 0xd32692cccd0ad1 0x1921b3c3670536 0x2e246e249fb93f6) (w 0x34ae5c4822a9a53 0x3306660811710c9 0x192012ce450049 0x20144be4c3d987a)) (q (w 0x30c46b7480590e2 0x9447c890d05f6 0x846108811292fb 0x2eb220bc4170bba) (w 0x20ac17f45d38ba6 0x20ac41842ff818a 0x9c47128b9c8bbb 0x94107482b84da))) (q (q (w 0x47e08f8496841f 0x2a6224bc8771219 0x21de0fd829f0612 0x192524ca4900c9) (w 0xaac03244af895e 0x197632e80648557 0x192330c66100c9 0x192403246478c8e)) (q (w 0x15fe2bf80648c93 0x16124f3c9e700c9 0x18fc03245858c5a 0xec601283b08c7f) (w 0xada1d5c0250755 0x18b425e42b78c5a 0x15ce0128572897b 0x1922b7c0250add)))))) (q (q (q (q (q (w 0x197c03246598cb2 0x19d601286748cbf 0x19c233bc0250ced 0x943394671804a) (w 0x129625280648ce7 0x19225dc62d0975 0x12cc03244b5896a 0x185e01286168967)) (q (w 0x1852309c0250c25 0x942b84615804a 0x15ae012856a8ae3 0x19215ac62d0569) (w 0xac4032465b8cb6 0xeb601283ac8563 0x160a54ccaff00c9 0x18b456945838c5a))) (q (q (w 0x2a960128aa495a7 0x38fa57fc02516c9 0x2cdc0324b65804a 0x29360128a4c966f) (w 0x1923f8c0250fe1 0x943ff41e383c6 0x2e360128b8c8fff 0x1ea25bcc02516f1)) (q (w 0x18b464447a9804a 0x32463168c909913 0x192610cc2100c9 0x31640324bf597ea) (w 0x34b60128e5698b3 0x3252400c0251001 0x2dac0324c95804a 0x350e0128d6c96d7)))) (q (q (q (w 0x1a82444c0251111 0x9444a46a1804a 0x1fee01287fa912b 0x24da5a9c02516a5) (w 0x26ac0324937804a 0x22a645480649357 0x3142372c0250dc9 0x25a40324c518c5a)) (q (w 0x10ee316843a92d3 0x2e0a5eec62d17b9 0x26b40324b838c5a 0x320e3168c82935b) (w 0x192652c62d1949 0x2bc03248c5918a 0x182e316860a815f 0x192686cd0d00c9))) (q (q (w 0x29bc0324a7594ea 0x267e012899e94df 0xeca3e6c7cd00c9 0x9423443b3804a) (w 0xfde01283f688d3 0x1924d2c0251349 0x33a40324a47948e 0x336e66d806499d3)) (q (w 0x156a1d3c025074d 0x18b464d455b804a 0x312662480649937 0x192180c30100c9) (w 0x18b4576441d883a 0x348e691806495db 0x1924c5c98b00c9 0x943904bff97fe))))) (q (q (q (q (w 0x34d669a80648e43 0x19269bcd3700c9 0x52c0324d339a66 0x1bc637880648297) (w 0x19244dc89b00c9 0x1ee403243a98752 0x24fe012893e8f73 0x3622458c0251161)) (q (w 0x942aa4d49804a 0x275601289d48aab 0x2b82151c0250545 0x9428d4ae1804a) (w 0x1db6012876c8a37 0x11b250fc025143d 0x18b463c446d8c5a 0x1586316856098f3))) (q (q (w 0x26e2463c8c700c9 0xabc03249b9804a 0x35863168e14855f 0x14ea596c0251659) (w 0x18b4606453b804a 0x359e7118064981b 0x1920b0c02502c1 0x94195402f805e)) (q (w 0x35b671480648657 0x1bf26b7cdd100c9 0x108c03246fd804a 0x35de71680648847) (w 0x38d214bc025052d 0x946084d7b804a 0x33660128cd89823 0x192170c62d05c1)))) (q (q (q (w 0x941ed4d6b9ad6 0xc66316831887b7 0x19205ec0bd00c9 0x295c03246458c8a) (w 0x7f601281fc94af 0x22fa504c0251411 0x942a648bf804a 0x1fbe01287ee8a9b)) (q (w 0x19200ac0250029 0x940424bf997f2 0x25c60128970810b 0x192164c0250591) (w 0x94598435986b2 0x1f0e01287c29663 0x24e2431c02510c5 0x18b448f4939804a))) (q (q (w 0xaee31682ba923f 0x220a688c62d1a21 0x29a403248838c5a 0x24f6316893c94d3) (w 0x19247dc62d11f5 0x2a1c0324b27964e 0xcbe1978064950f 0x1925f7cbef00c9)) (q (w 0x2944032464b8c96 0x2d365a6806494a3 0x2c521abc35700c9 0x2cf40324b15804a) (w 0x1fb63f68064967b 0x192612cc2500c9 0x9464c41eb83d6 0x32ae65580649933)))))))) (q (q (q (q (q (q (q (w 0x192256c4ad00c9 0x31340324c5f98be 0x1bee37d8064989b 0x2b22657ccaf00c9) (w 0x18b449a4ac9804a 0x1a1634280648c5b 0x19249acc9d00c9 0x2ccc0324447888e)) (q (w 0x313e62780649667 0x19264eccb500c9 0x12a4032429d853a 0x32d60128cd68953) (w 0x192668c02519a1 0x9422a42d985b2 0x335e0128d0888ab 0x192012c02507b9))) (q (q (w 0x124c03243dd987e 0x1966d180648927 0xeba61fcd711021 0x1adc1b18349046e) (w 0x1ccc186830905d2 0xbec47c43498d8e 0x43e285810e9a13 0x31da0cfc1a1033d)) (q (w 0xc3c6c64d718aee 0x9c4136800c9afb 0x1fec2bb8d5684db 0x355e246814e84e3) (w 0x1e1a6c0c5b51805 0x361629f878788ee 0x36126c4c53d16c9 0x36344cf8b6506c2)))) (q (q (q (w 0xa7c15d4d8587b6 0x30b45b24d9191a6 0x23e435488ec9b2b 0x36ae14f87f09b47) (w 0x243441f88e3061e 0x217c0c5887e9b6f 0x62c0ce89929b7f 0x372e1c488d29b8b)) (q (w 0x11943548a5311ad 0x374e0ce8d8c9ba3 0xe7c5c4898f06e6 0x2f0c468884d06ca) (w 0x21ac3f9844c9baf 0x178410d82190ca2 0x237c5eb82710122 0x22245478b011116))) (q (q (w 0xf243b287fb0f6a 0x235446e889d0e9a 0x1aa447140918bbe 0x15ec66483c991ae) (w 0x13842ef85850122 0x24620983fd133e 0x23843d78b390791 0x267c23284090122)) (q (w 0x1ebc1e4409191b6 0xa0c5eb444d8eaa 0x11344708c150bc2 0x2b441bd841b110e) (w 0x135425186971816 0x32942fa8091079a 0x151c2a2846511b6 0x267c3da853d0a86))))) (q (q (q (q (w 0x234447387fb16ca 0x6646eb88d31786 0x28e2048cb89109a 0x263c41641998316) (w 0x132c21d40918122 0x18bc272428396ae 0x16cc6bf867107fe 0x97411b86290d7e)) (q (w 0x106c1d785e50bc2 0x132c34b8ad106be 0x1f8c23283cb09aa 0x1ed444a87711a5a) (w 0x2dc18b831b0ff6 0x2c8c1e6444d8a7a 0x350c3998283089a 0x329428685f511c2))) (q (q (w 0x235444588dd11ce 0x236c29e8091007a 0x15cc232884d0a86 0x2b9a226ce4511a6) (w 0x106c5b78b7d17ae 0x16144708bdd079a 0x9742878bd68a1b 0xebc20d85e1060e)) (q (w 0xd7c56885f51b1a 0xf2c50b84cb1542 0x1fec39487b50a1a 0x2f8c67588e11a5a) (w 0x244141450d8122 0x1ebc72288d30a1a 0x15cc23288e3089a 0x14f4426854311b6)))) (q (q (q (w 0x183c62b8698889b 0x2f5c20d85e10bea 0x31f41e58b6f17ba 0x1ed42c288e10c12) (w 0xda4507450d8ff6 0xc6c18b87870d7e 0x2f8c28688e7064a 0x1ecc23b88d71afe)) (q (w 0x15cc72288d3089a 0x24446a888b11ba 0x150c46d85450a7a 0x34b43c54091909a) (w 0x2464268dc50122 0x244426819916c9 0x234c0ce8b648333 0x246048884d0332))) (q (q (w 0x22220ccc0691489 0x113628c83699462 0xf341708a2d0169 0x24409d8169012e) (w 0x24418283790996 0x25e416818f1b12 0x2a457840b5931e 0x14f418284cb0976)) (q (w 0x372a182c09116ca 0x25c18284bb832a 0x10c6aa4097816a 0xffc68286af0246) (w 0x32406789d316ca 0x2d644a877b089a 0x179c67588e70976 0x237401e88950ee2)))))) (q (q (q (q (q (w 0x236c43688d51116 0xb8451644bb931e 0x1b9405c851485c3 0x34441708169022a) (w 0x25c2888379015a 0x2441e6882d031e 0xde434b84d515a6 0xf45c4853d0122)) (q (w 0x25c46d882d0a36 0x12ec416818f16ca 0x234a04bc86d012e 0x36240ca80ad8da6) (w 0x11b43f342e190da 0x130c4d2898d0aea 0x1b9c35f87450e82 0x237c46b83af06c6))) (q (q (w 0x238c18187b30c22 0x234446a888b11ba 0x1dc4696878b0e52 0x100c5b28445112a) (w 0x239c337831b062e 0x1d0416983ae8977 0x236a286c4770f0e 0xd2c092863119f6)) (q (w 0x143e10c83630546 0x145c2f3898f0fcd 0x1e0c3a0854907fe 0x238428786eb0d7e) (w 0x193c28688e3158a 0xdcc18b831b0c9a 0x222c46e86770ce2 0x2344048815111aa)))) (q (q (q (w 0x1dc43f1872911ce 0x1b1c4448a8f112a 0xe7c3fd87b51a86 0x1e2c4cb8b65088a) (w 0x143e43681951a5a 0x1d041b18c2f07b5 0x193c32881f10cde 0x26944fa8bd683e3)) (q (w 0x1d0464a84c30b1e 0x237437386bf0f4e 0x34b43f188d51116 0x2bac1d745158c12) (w 0xc6c25d851506c6 0x100c0f88801062e 0x1194222850f0b66 0x2b40ca899716ca))) (q (q (w 0x239c69687290f16 0x21b446a888b11ba 0x25e170809711a2 0x2d5c32587af090d) (w 0x264a170cd37095e 0x143e416818f0342 0x2b1c2f580a91119 0x341c34781008a2b)) (q (w 0x104405d88e70cfe 0x37c02b807908ca 0xd429e87990a2a 0x56c2f54101995a) (w 0x32b408088cb01ba 0x5560aa88ca8203 0x60c03c805701bd 0x33f40aa879902b7))))) (q (q (q (q (w 0x40665680350202 0x404056c2070159 0x371442689a7101a 0x10b2080c1850a1e) (w 0x28ac2744105820a 0x22544b8877111be 0x3841068203007a 0x364c0c1828b0172)) (q (w 0x235c0fb838f0736 0x4420aac0b3139a 0xe6c42485131a8e 0x554097815901be) (w 0x5561c780b303ee 0x37c44382090211 0x5bc0d28383070a 0x2e420aac07702aa))) (q (q (w 0x1e640ab815d1092 0x55402b80df0306 0x1a5c104867c82ab 0x57406f8b910212) (w 0x56c02b879902ae 0x5541c7807f00f2 0x364c6cc888681bf 0x37c01880330f32)) (q (w 0x2b60808185015a 0x2b60568dc51099 0x20b41c781a111a5 0x63c43640df815a) (w 0x2b6056882d01be 0x2b605689a71019 0xeac06fcd2d0e51 0x55626d874a8203)))) (q (q (q (w 0x8ba0abc09f0c91 0x1284596415b84f2 0x22da0aec0ad10da 0x273c6a141a59192) (w 0x81e18383da8407 0x360c34b83530565 0x8be0cd8b64841b 0xa2e56786050b85)) (q (w 0x12221a9c24b13e1 0x33345978aaf03ee 0x22a414586990496 0x11945be428b8c0a) (w 0x181429e8acf074e 0x12162428c428757 0x1744242819b0755 0x15842a78605159e))) (q (q (w 0x174464043ab8516 0x1a6412586250c0a 0x374a1d5c6050756 0x143e474884f0f46) (w 0xa2c1d583531935 0x144e1cd8dc686a7 0x345c56e833b0079 0x2d2c07e8b57022a)) (q (w 0x144c1cd82a905ca 0xf3460584cf175a 0xddc1af85611af2 0x18141a98ccd070a) (w 0xa2c1d58c9b0496 0xd7c2b082e50a1e 0xeac64d838506ee 0x11944cf42a98516))))))) (q (q (q (q (q (q (w 0xeac64d8b2f0677 0x38c447443538516 0x4540c0876d1722 0x371c1e38b4b0382) (w 0x137426783530336 0x1ebc21a88cd079a 0x333415485f10bde 0xddc1c2824b048e)) (q (w 0x15841d58c9b06be 0x23f20c0c6050516 0x2e43f8829f1002 0xb940e8833d021a) (w 0x1464614428b839a 0x1c5451387710fc6 0xa2c6f982ff1a1e 0xa2e172803d030a))) (q (q (w 0xa2a154c38507c1 0x3222145c5610302 0xf2c3028c9b0552 0x21921a9c1810553) (w 0x20040cec911033a 0xd4c1e684dd07da 0xa2e2b086050516 0x1194605853d0175)) (q (w 0x66c0ce827f0c4e 0x19342b0860507da 0xa2e0c082a90516 0x326a154c3851935) (w 0xf34209862b0496 0x302c3028cfd09a6 0xa2e0e8828b15a6 0xd4e0e8837715d9)))) (q (q (q (w 0x2442145c6050516 0x193440043ab9866 0x9f41d586050d2a 0xfb63028d24878f) (w 0x9f469243c7878e 0xfb226ec60504fb 0xf1e1e383ed84fe 0x2092287c24b1345)) (q (w 0x32bc324809b02aa 0x7dc32f8693099a 0xdfc19e819b0a1e 0xa2c1e38377070a) (w 0x18140e681d105ca 0x2b2a0aac1850302 0x7dc0708185131e 0x66c6e3850f104a))) (q (q (w 0xdfc19e8385030a 0x60417281cd03a2 0x197c5578bde81c3 0x1a6434a802f184a) (w 0x384145c6051936 0x66a070c18102aa 0x13740e48ac707da 0x10842344155830a)) (q (w 0xc4448588511b92 0x95402e819d1cb2 0xe6c36d841f0466 0x604302827f0d86) (w 0x3841ca87a30016 0x5a2119c2e509ba 0x66c054812d0e96 0x38455583070466))))) (q (q (q (q (w 0x2ea096c18509ba 0x32b41f3881508e2 0x66c1d582450a7a 0x38417284dd187e) (w 0x10b41ca814c82d3 0x5a413f88cb0062 0x6040968155000a 0x3840c284dd1556)) (q (w 0x1dc01a8568825b 0x166302827f00b2 0x5ac29e806f0175 0x66c1d5812f00b6) (w 0x3640e48059187e 0x384555812d01ba 0x166172818509ba 0x113421081d30591))) (q (q (w 0x242c10b89710dde 0x107c48388930d6e 0xc4c18586db04aa 0x9fc361819501a2) (w 0x2be40718e3b00ba 0x181411a8dc7133a 0x3840c0828b007a 0x16602c82e509ba)) (q (w 0xc442878dc91945 0x6140c0819d0336 0x164070837f070a 0xcd469d8dc680b3) (w 0x1744242405b80b2 0x1bc656824480df 0x34ec4ce406f8c0a 0x16419a805b00de)))) (q (q (q (w 0x32e41378d2680b7 0x1874656406f839a 0x14f41d340dd848a 0x16c06e846501c3) (w 0x332c66340dd848a 0x53606e82a8825b 0x37606e8c131759 0xf345728465096d)) (q (w 0x14f4256805b01ba 0x18141c2814d0d32 0x5364da87fa81bb 0x18141c2827d01b9) (w 0x5561bf84dc81bb 0x213c47888b110dd 0x21ba0b4c2e5007a 0x36320cdcd39153e))) (q (q (w 0x240442a88ed06ca 0x1eb417382e2833b 0xc3437586bf0fb6 0xd7c69241cd8612) (w 0x223c0e68c991b1a 0x181411a860911e6 0x22245478b0100b6 0x112c50641d39786)) (q (w 0x349212acc690467 0x2a041bb86051bc2 0x160c12a866d03a6 0x2f0c47441d38302) (w 0x23a20e9c15503a6 0xd4c3d1835f1b1a 0x349213ec6051936 0xa2e1bb86051932)))))) (q (q (q (q (w 0x299443e8c530079 0x250c5a98ae3091a 0x2fc01c892885cf 0xa2c187883b05ce) (w 0x24241bb86990a7a 0x74c47a895710ba 0x1a84527827d04aa 0x37402d860505ca)) (q (w 0xe62c1818102aa 0x217448483650ed9 0x2d1c0e641d39a16 0x6d410b89411576) (w 0x2b741a583110236 0x8d430483650fde 0x1ccc14f858300b6 0x2a3c5808d430d8e))) (q (q (w 0x55401c81d31112 0x364213ec18101ba 0xd7c55d86950c9a 0x46c504876d042e) (w 0x1814172827d120a 0xe42c1818102aa 0x9f62bb885e8237 0x326c326825511c9)) (q (w 0x73212ac6050d2a 0x363455d831104fa 0x216c12a835f048e 0x74c08d884710a2) (w 0xa7c4448b01151e 0x8d430485830072 0x6040aa80dd00b6 0x280c12e8cb88073)))) (q (q (q (w 0x1ba08dcd8d141e 0x1a5464d864d1966 0x33dc48241d38c0a 0x302c32686730622) (w 0x11942d98cc101c2 0x92c5978add0c4a 0xa7c0e9835f1702 0x37402d860505ca)) (q (w 0x261c6a186c70072 0x5540c08889151e 0x19541f0869881c3 0x18140378b810b0a) (w 0x1a4c29e857080df 0x261c50286730c9a 0x23a41d6872d0e62 0x18942d988fd0f46))) (q (q (w 0x19cc4c483ac83a7 0x119407081d2848f 0xd4c1af824b165e 0xb9401c806f1936) (w 0x37402d81810c0a 0xc44123403982aa 0x189c23283a680df 0x181459380e18a7a)) (q (w 0x1bc6f7811a83a7 0x60417283a71b92 0x16cc0aa80dd00b6 0x27c431384650c4a) (w 0x11b8c0a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,29233222134314315883381309761762851770956257607690),(18,66499000275189672045895722),(19,7674741838960152158348),(22,1085481322133446801),(23,995415378846400626),(27,455612715245090992391564951686),(28,132502761922615),(30,14362787926),(36,4462669911486872350414054800654482),(41,1053962173465280683),(42,7453326872378002735243),(44,1117025210349314081),(45,132502761431073),(50,1121515066619011186),(55,36574286156377732552253472),(66,7870367244415686452791706793541649),(67,27808651491857247890653213),(71,2028471242300489109506482273075206),(72,977381185167450166),(73,8117414157133615882380),(75,74961407522778102492979254),(80,121510397894811),(82,64987511238522682488291475),(86,12214255649),(87,8080646800015688802418),(90,20106906160966786649294384199358480415),(91,990858442837524512),(93,8120926288),(94,9187496482084272898162),(95,136905372663886),(107,118477903405421912725274630),(110,132502762266679),(111,321),(112,1085497267400867872),(113,1116998271308333089),(117,127008023109782),(119,544971292731113504),(120,968389382498607239),(124,132506923532405),(125,56826525286096902824425371630515077126),(126,66499000698567076326113426),(128,35738154893360),(129,65591900280288359054712972),(130,458091013654947857162178830481),(135,75263048690874751508447377),(140,8043618172539943247899),(141,74962292939479186793791543),(143,104584701379487241093767187),(149,14352080331592878678034),(150,1085497268072366281),(163,837756402579759239),(164,8043708259925788049435),(165,136903963148402),(166,359),(167,104576031409769848825667615),(169,1085496717511106767),(170,16174817453),(171,1098993768202395762),(173,9187564030580252598417),(174,64684246675877801239207990),(175,136904768544952),(176,2398346975798534291481),(177,777474102996887604790609461278),(180,65894353213217240288542775),(182,544749839051600474697813344396),(185,131955288522896),(189,1288047087694594070),(190,119311441748175),(191,8560329705974331482318),(192,132505849405495),(195,75264266383184937822585039),(204,19109680895795185801375669406971191302),(205,767579045237236939775961128998),(206,62266764097633004798017568),(207,105562780213273),(210,12214255646),(219,203417369329699),(221,69823804974949733592563880),(222,94018043199622),(223,98416089710726),(224,124804368777350),(225,1121528809910419486),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(230,33801217360022313011377338762068873468206637219874),(233,9187564012986187005984),(237,1324087979945549830),(238,1324114368224616454),(240,1058472916629209118),(241,136905037152370),(242,14832836815),(243,891425031574052344718489354278),(245,72846304004942792456896626),(246,1035927981128999046),(247,1035927981531652230),(248,1349354355768604039291341017475397753363513376),(251,132505379938449),(252,132502963200081),(254,11806208973589243486237),(256,1612345298024603689),(257,287),(258,5050924178894741219592257083687110),(259,101709188038688),(261,1058470171944542347),(262,1098999267572736146),(263,62129386946608),(264,70427898747188300177637512),(266,616566985314505793359047762065),(270,57491443542417847953778846112267100186),(271,1342130966025822218),(274,1085494517279613073),(277,136903694680245),(278,8707921672960638042284),(279,105563586429020),(280,1053944578930204810),(281,136905372819663),(287,117570471193471488694116358),(290,132505916514461),(292,1058470171138973835),(294,1121528813870252205),(295,66496823744058005491155082),(297,2271899778879121177442568313651206),(303,1950141653927059482),(305,3408064),(309,277328793864097631546246447120),(310,810745251450986635),(312,517973337956999210),(320,869298093518168209),(321,70730278001255868691759219),(326,13208337187768711700553),(327,59485062437019639940397353020015870024),(330,1115127105272572548936901141727482352897179654),(331,50583642456090),(334,75264635300050911911919730),(337,32989308600346),(338,15839232093),(340,1117025210350149747),(341,99517816004722),(342,1085466478122352670),(343,1017933924591100018),(344,102816350888050),(345,837769598330101906),(346,837769598330101875),(347,819754100241612915),(348,117570471175457090184601610),(349,70730646814484620961644594),(356,58830449360938),(358,126034796609696959604080660),(361,1012665177679282912195445588002),(364,121510330515570),(366,544759813944144032382082695302),(368,8117553798962124275826),(369,112443752355270242096021554),(374,503637843795665278203456558679590902759458),(379,8855274888140710928435),(380,1080949679992610849),(381,8855301932278463569979),(382,136903963148469),(383,58035154640940006470066199),(384,1017931727581429874),(385,66528239034471),(386,36392018197390925244768959290459734048),(396,569518312498392242719450267763),(399,2028399433919380983149711151349784),(400,2434136759790973803798492227059736),(402,544997681681334304),(403,65288746528717261354746001),(405,96723215973969593341706272),(407,1121495274805854322),(410,16712081601),(413,1712160),(420,589433529093262897542433812401564720250903),(426,1414190210337841178),(427,1121525514999603314),(428,9039895508444775866482),(429,118211728760977),(435,11585073224685896048666),(436,343),(437,289708194589033360018655952924),(439,134156257861819),(441,1116998272919207993),(446,869295894763380881),(467,6174670880),(468,1121525515335155826),(470,1441187618913452064),(471,1441187618913386528),(472,1441187618644951072),(473,930967483754975378608289808450),(475,12885426230),(484,1080977172480835616),(488,508966138500735008),(493,35737886392352),(494,8671010167118389502066),(495,12027736546106405347334),(507,517972787932479526),(512,134155117068476),(514,7932820613957418115208),(519,11437499272096353927190),(523,614090803631881119930512515220),(524,72846304000435343800713398),(526,124256962101362),(527,9150512907648506642489),(529,1121525511442636914),(531,12765628834200420605963),(532,12175256455500821782538),(533,12175328513094859710474),(541,70730278001254219290099827),(543,1630361895557537869),(545,1639371844329496620),(547,136903963377778),(550,63228026216470),(554,481935193277063238),(556,1085484072322023622),(558,1121530463473434833),(566,74962256293718162583183475),(569,8597218685024632193230),(581,950361788171845811),(585,129754990026866),(587,886437612163876186140134916160),(589,129207314809039),(590,12470404365078758055954),(591,12470512451469814947858),(592,963870386419859479),(594,118211795902578),(596,581898015011997952938223919218),(598,117110606110834),(599,120410953375858),(601,118211661160562),(602,120410684416114),(605,337599988598423334445856797061750045720608),(606,981901281160478835),(607,132506923434160),(612,134156593750204),(625,2332739577330310856690096788619295),(626,188022327492678),(627,188022327492630),(628,188022327394326),(629,1540278906820018198),(630,1044962121573064870),(632,75264524574545525981036622),(641,75264635318065312367788238),(642,127007821783185),(644,75264635367604908268863694),(646,29231292874848680649675685155854446225827614179360),(648,136354006220952),(652,1540294300586926102),(654,75263602025646816876478609),(656,1558296054712647754),(657,12766097209112027160607),(658,1558296054712582170),(659,1558295504352788506),(660,1080950779504353297),(661,12765628834200420999194),(663,972895730300936330),(668,10551803352778528759833),(669,8080583716077746520086),(678,3357573164031870754841),(682,50029859676182),(683,1540278906819895321),(684,1585333594590093344),(685,3394561215127013769238),(686,1540294300586926150),(687,117112015798416),(689,119860593516691),(690,3210048751038095417370),(691,13825851550),(693,23623073872),(694,1121514518809747640),(695,23623073824),(696,193520221159456),(697,23622975520),(700,194620672491619),(701,1044962122311327951),(702,114363102470279),(703,129208120270962),(704,15705358563),(705,15436898419),(706,15705333875),(713,1544765462204956694),(717,1504253408134668358),(721,927827294809628700),(722,16174686377),(728,1121523314097250473),(731,1657386792527913033),(734,1932092074401251350),(736,9150670557278186627245),(738,72846451592406730972766406),(745,136905372598441),(746,1085481323140030609),(747,1121515068699639977),(748,8855486620552029077654),(749,614088687900872197106937569428),(750,105563317084184),(755,103371201177208933120139334),(757,65289410557456870878118033),(765,1630361895557636173),(766,1639371844329504812),(771,1099010266178748588),(773,9187460451637516640371),(777,1657386792527921232),(778,1657386792527921200),(779,1657386792527724592),(780,7859263322892843270280),(790,1666451723256750181),(799,134705409843314),(800,132505983983792),(801,7018293144695921571928420030791706),(802,136904365981810),(803,134155586650226),(804,134154512908402),(810,132506923368636),(811,9003096596441435095246),(812,16712114290),(813,136905641074802),(814,136905640812658),(815,16443416690),(816,16443154546),(820,120959702368437),(821,977395482241876169),(824,206716307144808),(826,206716307144760),(827,206716307046456),(828,8670879544034477555811),(829,66526628151328),(834,616567892599378012461369319538),(836,199018785882147),(838,544986686565056544),(847,86871082803233),(848,416),(849,66528037625912),(850,193522167316512),(851,11806461178465904492561),(852,7583948832),(853,35738154893343),(854,86446092128594904578514970),(855,14351864145614343323654),(856,1035945575932575878),(857,14499438098204019736582),(858,14647012050793696149510),(859,14315123789751604543522),(860,2312442301262406305528384630046738),(861,14942159955973048975366),(862,15089733908562725388294),(863,15089887040847405711394),(864,3449143),(865,1085497266461343889),(866,69521389070625237620080840),(867,3547451),(868,98416425255046),(870,23576488605835282576654342),(871,3186967),(872,65288783476248604570755222),(873,1581110),(874,3514649),(875,3547417),(876,134156593365165),(877,132506923270320),(878,3383583),(881,3514655),(882,17594266632214),(883,14499591230488700059682),(884,32040223802813787805122570),(885,14794739135668052885538),(886,14499591248083033849922),(888,136903694680178),(889,10884029392041627942946),(891,127008761258150),(893,129208120189042),(894,1072108970797933207916078432278),(896,1080977172481056822),(897,1121528264047395029),(899,1099010266178748593),(900,8670987648569691291822),(901,3187015),(902,2892087),(903,7674638256168789745799),(904,544999332760715296),(905,120410416431258),(907,3547447),(908,136904768463029),(909,3383611),(910,3416379),(912,32989308665882),(914,247606446115877198397983440924),(915,711649014735487006),(917,65288783476248604570755208),(919,7674750854956036858001),(921,3547457),(922,3219787),(923,8523382168583599734931),(924,14647165200672710262850),(925,3285353),(926,1035949424760234190),(927,14942313105852063088706),(928,15052993570294320398402),(929,3318109),(931,1035908187906162790),(933,8154289630882257092756),(935,1080944184179867760),(937,927841588460568607),(938,1058466323519676623),(939,14362001441),(940,6491138615640113003696900110884896),(941,3481935),(942,3514703),(945,1855549572299366432),(948,34760011924705550136483862),(950,517946946456313882),(952,3514711),(954,3383643),(955,1292583126337929242),(956,34760011924705550136696863),(957,3514715),(958,118210923012243),(960,247616118703174372530829410332),(962,702641815480746012),(963,2292159898610926715681485860773922),(964,1116972981198831736),(967,132506923507913),(968,116009685147786),(969,1053922586415644778),(971,10551929453568162258970),(974,75264635322574959376261330),(975,12987588797364873723936),(976,1116992773347090489),(977,9150449853955188408377),(980,47833453879327),(981,127007486189713),(983,16175161561),(984,3416427),(985,193521630437408),(986,3481963),(987,104576326593708772664172570),(988,1058472919582457970),(990,8892398117600668303566),(993,3948067152569081397327),(995,9150666051479267770566),(996,1053962173465280650),(997,1121530463808970968),(998,120409946275954),(999,3383667),(1000,3416435),(1001,1121528264315601077),(1006,122115158912187275493933138),(1008,277330306866150144393750085666),(1010,10551803340134145040406),(1011,14362820694),(1012,129206576603275),(1013,614089290961820438821230608415),(1014,8117544783514048987250),(1015,11806208973589243494429),(1016,30790016974870),(1018,1121530461929537689),(1019,132506923376816),(1020,1080992568195064019),(1021,424),(1022,128107534688406),(1023,544983387359035417),(1024,8121122872),(1025,86871888756769),(1026,72542633438249964670287902),(1028,132502963167313),(1029,118211392749703),(1035,15839207605),(1040,56826413324833400894414988),(1044,69823804979453883109982342),(1045,58035080966602087740874785),(1051,7505070978810781734718419558088734),(1056,62871263855890825760309384),(1060,14564335804),(1061,123615100291544634567647238),(1073,986372986628210710),(1076,136903493386397),(1083,52174531574135881825911143057186021425),(1089,579425458704447166655320440862),(1091,819754099772031030),(1092,420),(1094,819735405792378934),(1096,837749804301860922),(1098,428),(1100,927840490828922958),(1101,1121499673657581682),(1102,14315123807345938333762),(1104,981864992377716826),(1106,1040450275608019079),(1108,129757070663794),(1110,11584848044704326213661),(1111,103371201321342812893478934),(1114,105563317084191),(1116,916146359274931756155043266610),(1117,1499200),(1119,1193225992035504769351963476334033625973735442),(1120,16616952421097869300463539164922773535),(1121,130307833077937),(1122,124259378307186),(1123,9187496482082259132530),(1126,9003096604687772131504),(1132,1085497268072161425),(1143,33853944681719847509622818),(1149,1103501769634365555),(1159,116562125701265),(1167,9187460449436949430387),(1169,113648177664763679797084214),(1175,7084342444709699977249),(1177,8043744286519219970071),(1178,8523368657784718033010),(1179,32438948806682),(1180,5839044630),(1182,8523364149784292188275),(1183,517972787932512298),(1188,102266325909558),(1193,1080950779504238625),(1199,136351186878518),(1201,1540278906014588953),(1203,8117288054694178029595),(1204,986407080079966322),(1205,1639370194860736556),(1206,1504246261309063238),(1207,1504264403250921542),(1208,56630687948822),(1209,196819561537571),(1210,14564360401),(1211,13893189833),(1212,3383655),(1213,2629919),(1214,72542633564358457529598000),(1215,8634112159971199967296),(1216,10551947470165694996502),(1217,708176663915671796788658446358),(1218,1914091969341636678),(1219,3449209),(1221,8338874179505261527154),(1222,103375185313601849316196424),(1223,14564384921),(1224,8855419042361449373723),(1226,544999331955408928),(1228,1693419988130340967),(1229,8486484160886587252763),(1230,105563720646689),(1231,655392),(1232,3088695),(1234,63779392733266),(1236,544999333566218272),(1237,124259646742642),(1238,120410684850290),(1239,75264487762135368276345039),(1240,1080950781651853342),(1241,12765561280205473407007),(1242,3481959),(1243,1121528814205788361),(1244,8121024568),(1245,7584055375),(1246,1058466873409683663),(1247,32039412254177977467813894),(1248,968389932254576791),(1249,1085496717242679497),(1250,118211393175687),(1251,119311240388806),(1252,118211728761031),(1253,14228791495),(1254,116562259992721),(1255,3547423),(1256,13893156945),(1257,8120827936),(1258,50032946708506),(1259,13960339527),(1260,124807925784691),(1261,113812943978641),(1262,954876934013632657),(1263,118210788794503),(1264,120410416398475),(1265,8486470663288824971398),(1266,188022327369750),(1267,842271545871089778),(1268,11437526296992653131814),(1269,103371644007166290231484498),(1270,118211527385238),(1271,837771247731761298),(1273,2629947),(1274,132506923630800),(1275,188030649032774),(1276,1121523864993988761),(1277,136903291977842),(1278,132506923581642),(1279,1121530463808848073),(1280,1581086),(1281,9150404801458388541468),(1282,3514721),(1283,2892097),(1284,517946396431958042),(1285,34759827362673827502284825),(1287,35738154827808),(1288,35738087718941),(1289,284753715308100463677694885914),(1290,199027308986435),(1291,136903896244412),(1292,1085495067505189009),(1293,864771402066083904),(1294,1040450275608486038),(1295,36574212409954727765753888),(1296,1017933926738837618),(1297,15839494205),(1298,120960977551507),(1299,3383607),(1300,1121498023584948377),(1302,134155184021661),(1303,1000285777286429109445917474850),(1304,3449175),(1305,34759975013187609233186838),(1306,120410953392282),(1307,1540278906819895327),(1309,2547999),(1310,1085494517682217105),(1311,2892119),(1312,75263602133733207933354120),(1313,1121530462063755417),(1315,136904365719666),(1316,1062978720179241074),(1317,1589814654229102662),(1318,360331405865566240),(1319,3416411),(1320,8154429267762761384050),(1321,127008023118031),(1322,1044962122311000233),(1323,136904768684146),(1324,1540347076876361759),(1325,1540347077950365775),(1326,16174686353),(1327,1085494517078286505),(1328,121508719665298),(1329,1053963273782313099),(1331,869296444452053127),(1332,120410818887794),(1333,13208413754460270542886),(1334,111829918476942290041921591),(1335,1017933926738862194),(1336,8633787858466026315806),(1337,8080619765770252140577),(1338,68312389450507019835555954),(1339,1878064273109434418),(1340,1085495067773821104),(1341,118211795427475),(1342,132505111175335),(1343,105555331112985),(1344,8634112156672665083962),(1345,1855545174051389472),(1346,8892371093803075444872),(1347,1121525513388925042),(1348,131955691233424),(1349,188030850195478),(1350,127007553347719),(1351,3449203),(1352,6494024117452704669832),(1353,118211460325511),(1354,120410953375944),(1355,5050894460773731803735194545209366),(1356,986406529451376754),(1357,64383048328715367900954771),(1358,131955691233486),(1359,11437499272096421175334),(1360,15839469781),(1361,7084369466306188484638),(1362,1693419988063002680),(1363,9150639008432972570679),(1364,114363102060679),(1366,62871780468273592304025626),(1367,132505379938511),(1368,129206509420683),(1369,129207314800838),(1370,1085497266394235024),(1371,132506654916777),(1372,14228775114),(1373,132506923581610),(1374,8523413684433464967302),(1375,1121528813870399654),(1376,9187564043223227007144),(1377,132498466873425),(1378,134156593750236),(1380,50582836731921),(1382,13651108582383788974135),(1383,14832853192),(1384,120410617757896),(1386,1751932143837470730),(1387,8892267485169968095368),(1388,856725237389638869256136818714),(1389,15839494325),(1390,11585073225236054728730),(1391,16376365165),(1392,11806208971389213605905),(1396,1630431714076123171),(1399,1058466323049865370),(1401,136903694032953),(1402,28723126303),(1403,711652309847171095),(1404,9150449851754554531870),(1405,9150670557827942711496),(1406,972895730905194646),(1407,391857152744226838),(1408,3449191),(1409,127008023109834),(1410,16443449544),(1411,118211594215559),(1412,14832836808),(1413,9150666030035837517881),(1414,1040450824424702118),(1415,1085485721589465289),(1416,986406530055790794),(1417,968389382498336903),(1418,931005871429635980159749652510),(1419,1080969475833340048),(1420,986407629500252314),(1421,986406529988247702),(1422,26296202859679909463449626),(1423,1117024662808625184),(1424,9187577558973267247304),(1426,1058466323049701515),(1427,136903963025522),(1428,108208048433055081740124230),(1429,977398780709625990),(1430,409860003831472150),(1431,132505111339181),(1432,6107168797),(1433,986407080079573106),(1434,1040455773166624934),(1435,1017933926604423282),(1437,8855301933380122583070),(1438,136903694557298),(1439,118211594494102),(1440,120410953302216),(1441,1085466478256726161),(1442,64986551913254707258335368),(1444,10551929440923711389721),(1445,120410617741466),(1446,120958427046002),(1447,1080977170870444062),(1448,1540287703248683087),(1449,481935743771099215),(1450,127007620407462),(1451,1053963273782313166),(1452,127008761233447),(1453,7505387883296789250697935456788507),(1454,73752592532275843088703636),(1455,109118173252581696601702472),(1456,1049465171377447046),(1457,1121528813870252208),(1458,753696),(1459,8486322015906839584791),(1460,1121523315976626377),(1461,968391028410359922),(1462,103371643899063401735405647),(1463,1121523315976560841),(1464,963872578529910807),(1465,7933050324479804768394),(1466,1040449725517127830),(1467,1035947225669755014),(1468,414381199000338458),(1469,1080977173152145472),(1471,1080966170586767418),(1473,981902930294153331),(1474,96217871810593),(1475,1896072624640639046),(1476,16711885015),(1477,1558357077675171922),(1478,360305564456271894),(1479,1657386792527921231),(1481,120409946554549),(1482,7453250304037310570635),(1483,13577348635934797389872),(1484,972895731240812751),(1485,12618090917005437362255),(1486,6641625099887354978334),(1487,53199119357155449502834823),(1488,14564319433),(1489,30225285546889652440727562),(1490,8855274911783164182555),(1491,1085496717980590253),(1492,1121523315976298665),(1493,972895730301067417),(1494,174),(1495,1585329197416046624),(1496,1121528814205984976),(1497,136904768413877),(1498,72542633438249964938723358),(1499,1058466873409249419),(1500,13893156939),(1501,11812552870),(1502,66496823744058005491163275),(1503,9187527987483609186358),(1504,289712427268365160154757873716),(1505,187),(1506,13208413754460270772294),(1507,837768498281513018),(1508,1121528264047395016),(1509,131953140301878),(1510,131953140301854),(1511,1040450275608436886),(1512,118761685926023),(1513,113812741693515),(1514,113813010128967),(1515,8634112154473641828406),(1516,86441553801713007995387935),(1517,810742502202261534),(1518,8117553798412569755763),(1520,1121528812863643832),(1521,129207314882767),(1522,7600923335263932358715),(1523,8043645190834743615543),(1524,128657693171867),(1525,864790096045736000),(1526,8043618185727237677083),(1527,1121515066552057970),(1528,1085496718316134569),(1529,8523413693231168536710),(1530,124259244089458),(1531,1040455772629491847),(1532,1058473471284396146),(1533,995415378779332754),(1534,7302553858654636807934968194465862),(1535,1121526064285810802),(1536,11437373169657520209951),(1537,13208386729564038815782),(1538,13208413748962376736809),(1539,129207314800794),(1540,1062978719844090062),(1541,16376365229),(1542,569518312461471699435135221875),(1543,132506990280809),(1544,1585317101915709472),(1546,134156526633180),(1547,12322934004626561294410),(1548,132505581289679),(1549,1040450275608510671),(1550,129207784300717),(1551,851282596369686674),(1552,9187564043225643262066),(1553,16617114724944771795730637837180223498),(1554,8892371096552592826482),(1555,131955220938833),(1557,8486430102296889712670),(1558,981886983817895994),(1560,8855148809891133005857),(1562,1121523315305160857),(1563,986403780538114202),(1564,864776894657339417),(1565,132506923630768),(1566,8486470661086043594866),(1567,9150449851753615007760),(1568,112443752355270242096283730),(1570,134156190752941),(1571,129207314800841),(1572,136905036890226),(1573,8486466158589753491595),(1574,1058472916428152946),(1575,968391028141899890),(1576,8523377665534265466995),(1578,7932964726946336424000),(1580,8892389116448459006066),(1581,118761685827607),(1582,9003002005453882687644),(1583,1121517817612927090),(1584,16712114376),(1585,1666466560019808338),(1586,8560329705972183736494),(1587,53199082463666751790989448),(1588,1085496717980942542),(1589,12765556771658043711519),(1590,1116991675178483832),(1591,127008760971369),(1592,1121528813870317781),(1593,118761684885527),(1594,104576326557677776622018591),(1595,13355924648408021327914),(1596,9150688560678224183411),(1597,990912328102027403),(1598,1121528264315863240),(1599,4239479217460481894408915371786376),(1600,136905037144264),(1601,8043753311868269699187),(1602,4482848325663525781442146834940040),(1603,132506923532469),(1604,1117022464725647475),(1605,120960977158219),(1606,100615918420001),(1607,127007486197895),(1608,8043753311868605218931),(1609,109416679050727388246532170),(1610,113652309244507547402813512),(1611,901329760518984575619112189995),(1612,97311141593120),(1613,1117025211356913779),(1614,1121528813870309490),(1615,1044962120432017577),(1616,93696068076206599713513494),(1617,14026743900),(1619,121510733349021),(1620,134155184119965),(1621,75263971190242110848024690),(1622,14832697501),(1623,66800900017501816283611250),(1624,8892141388778314014750),(1626,18438295717155610491609113),(1627,8523413693780991590574),(1628,1121528814205984944),(1629,124806650757288),(1630,86441553675610017862246425),(1631,132505044304017),(1633,127008023150791),(1634,132505916629165),(1636,1085494518957662409),(1638,132506990485680),(1639,927825093705998360),(1640,409868250168680467),(1641,7932964730244871307328),(1642,1085495067505336465),(1643,193520154042445),(1644,517964540790104090),(1645,1099002568590942322),(1646,277330306866190676790396420130),(1647,111229698818183583326920775),(1648,1121523315238314134),(1649,19647221536770239666315286),(1650,9187564045974623625361),(1651,136903762043080),(1652,986407080079450226),(1653,16711884953),(1654,1121528264315855048),(1655,1103511116020621519),(1656,13355924648406880313355),(1657,136905372803284),(1658,1896078671618916402),(1660,121510464995478),(1662,14832836817),(1663,1116995524140138553),(1664,129207381631133),(1665,1085495067438080145),(1666,14315123812294747291714),(1667,136903225057464),(1668,8855301948774091194429),(1670,990912325082046578),(1671,11437499272096421175318),(1673,1080981022450434192),(1674,8523368657784717525126),(1675,1040449725315375251),(1676,1121521114201645228),(1677,1053941280395296874),(1678,8855256894083166822423),(1679,284752505349182113926925770781),(1680,128655813328926),(1681,136904768422002),(1682,132506990379184),(1683,75264524642109965081100456),(1684,9187559539076192731305),(1685,136903627571381),(1686,413),(1687,1035926881885814886),(1688,1085495067438088337),(1689,986406526230118514),(1690,1049459124130234482),(1691,986406529921523826),(1693,159),(1694,1819518574713471015),(1695,968367938397724810),(1696,9187311814154826997899),(1697,432),(1698,9187577559522083152025),(1700,25233924197),(1701,1932107468168159302),(1702,1441218405574606873),(1703,129207314800721),(1704,1058470171944280203),(1705,1324114368224616471),(1706,12765664862997775466522),(1707,104579868404599722252656671),(1708,1058466873409659027),(1709,8597119597583875178641),(1710,1117005966950203423),(1711,1085487920612253835),(1712,74962293205220706565341299),(1713,1121530463808970936),(1714,136903694655641),(1715,124255217016946),(1716,1540340481685938263),(1717,8043744285425212391538),(1718,8634067138824910782578),(1719,990912328974811250),(1720,109412029908202684592807978),(1721,96768768655403),(1722,1062978719373934731),(1723,8523382169133892927602),(1725,70730204155700334916419614),(1726,292766964819165209),(1728,108203325485551235583762470),(1729,14765433011),(1730,2292159900725993493177977736020000),(1731,136903963377845),(1732,1810464),(1733,1121528813870317752),(1734,35738154893344),(1735,9187500967539139477657),(1737,8117346603139205382289),(1738,981886983817609248),(1739,7674750846159474008204),(1741,132506923212893),(1742,1085494517749383337),(1743,7674566196924947456136),(1744,1085462078800461854),(1745,1080977172749303840),(1746,1693419987324641335),(1747,13208332681419566997542),(1748,2028404384168011874736454016098322),(1749,517946396499173398),(1750,74960116241692341310070841),(1751,1121530463137374361),(1752,103915124400186),(1753,129757070459037),(1754,1080962878159519856),(1755,594269254011623487355037900822),(1756,111829881506892948957519927),(1757,71333560125763489681875089),(1758,70728027219221609805037674),(1759,1053929184693141537),(1760,122407096840672632358789126),(1761,9187500967539676381337),(1763,105563720744993),(1764,981890282352779328),(1766,98967926169768),(1767,856725236208822013031818412063),(1768,69823399002413789971136544),(1770,1099010266178789557),(1772,7084400999203316408384),(1773,981883686357368922),(1774,86871888822305),(1775,86871620321313),(1776,16174686381),(1778,118210990121095),(1779,8892389113697934983342),(1780,8670987639219748421766),(1782,927843787483856927),(1784,105563720712225),(1785,864793393237540897),(1787,114363102224523),(1788,1080964523399585825),(1789,932356187030601873),(1790,55616380669045303061651592),(1791,48362825755862776908226697),(1792,6641602569793717756041),(1793,1049465170840576134),(1794,56825306493165181198278796),(1795,86871888109601),(1796,927847086958428193),(1797,120410617389210),(1798,1035933478015516705),(1799,7084261373319203307553),(1800,1117014218320576540),(1801,16644497528),(1803,1085496712611577990),(1805,132505379922118),(1806,20106845313730116569565395107298164752),(1807,183),(1808,7084401006901038776476),(1811,1040449725517127703),(1815,75264524642109967430238414),(1819,1053947873034772511),(1820,981890277923102751),(1821,981890282486972449),(1822,1053947876525031457),(1826,193),(1831,105564860842038),(1833,1080983771161509969),(1834,1080950779503976473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91e3028b2f1891 0xb6454385630565 0xa742a9844b0b02 0x19641238cfd017e) (w 0xb9408d8cb9164e 0x3740c0860503a2 0x46e6f0833f0072 0x23f41258c0f00dd)) (q (w 0x16c3028cc50d32 0x1bc64c8c0e848f 0x95617288fd0f46 0x9f634a84d90aa5) (w 0x604302825506ee 0x91c0aa80dd00b6 0x9fc11742478236 0x23a46e483771a4a))) (q (q (w 0x3740c08605048e 0x74a08dc11b02aa 0x181408d8c490496 0x15c201cc03900b6) (w 0x38208dc731140a 0x1b6430286930496 0xe602d80390c9a 0x37434c818104f9)) (q (w 0xe6302803906be 0xbba02dc4750ad5 0x113206ec2f11aa6 0x2d146fe87570172) (w 0xe0c01a88170926 0x35ec5a98e3681c3 0xaac32441559c12 0x1a2c0aa848d092a)))) (q (q (q (w 0x38ec29e80e10bfe 0xd420287570a9e 0x37c40c2899d195a 0x19ac54286b081c3) (w 0x2c00385ff087a 0x10142a881f70a9e 0x3a0aaccad006a 0x26dc13f85db102e)) (q (w 0x55446c86c30c46 0x7dc65681850baa 0x37c40548551133a 0x17404040e181c2) (w 0x2b5c007408184fe 0x7dc01a80e10102 0x6144ce8df1195a 0x356c66a40818aa2))) (q (q (w 0x38614383cd03ee 0x1d2c1968333001d 0x2a40b2809902ab 0x1640708ddf00be) (w 0xe2c19a8381015a 0x2c0c285510102 0xf3401a884080bf 0x1922040c28703ee)) (q (w 0x215c1c4884f0ef2 0x1c36480db013a 0x2ac0aa40e18016 0x13642a5885901c2) (w 0x2c29e80610102 0x6144018ddd0316 0xe2c056833500b2 0x1922070c05f1b8e))))) (q (q (q (q (w 0x1d5c1c481690ed2 0x21e405c86c901b6 0x133426c854b02aa 0x21146ee80810156) (w 0x2b402c806101c2 0x371c401838b066a 0x614003800b00be 0xc4089405f8a7a)) (q (w 0xccc006406194ce 0xdec7004081865a 0x1c9c04083b90226 0x2ae26984db00c2) (w 0x2ac0fb872f0799 0x200c143805f1bba 0x2b419a8059030a 0x44a055cdc70716))) (q (q (w 0x1904312800d0426 0xee43488a6106f6 0x62c3c240818102 0x3840188c6681c3) (w 0x1640558ddd0102 0xe2c19a8287015a 0x17c0c28dc71006 0x460c9801080b3)) (q (w 0x37c401a818500fd 0x7dc4ce8a5d133a 0x1544722899d079a 0x29744ce405980b2) (w 0x146618abc80bf 0x2ae2048b0c8103 0x5c40aace451be1 0x209c1c785dc83a7)))) (q (q (q (w 0xe3c22688788427 0x84c1c580ad018a 0x74e0e9854f0eae 0x84e687844d17cd) (w 0xbfc10987171a85 0x2b2109c75705ca 0x153c6f982130732 0x37c2109c1d31be2)) (q (w 0x74e10981d3072a 0x2d4c31e86791215 0x10e46698b3f091a 0x2a3c48089050a7a) (w 0x13d2109c39b1112 0x12f403c8027082a 0xa7c109800b00ae 0xd6c1cc8b83015a))) (q (q (w 0xf340cf83951be6 0x15440c28df10bba 0x17740d081d30a9e 0x68461c40279c8a) (w 0x686013819f8bba 0x684013838f1bb9 0x6867228dc6804f 0x26642ba864d19b5)) (q (w 0x35dc1e788df178a 0x26c65741d392d2 0x17d4324836f0d2a 0x16d44cc83d10c9a) (w 0x237c49188d706e6 0x74c37d8be3131e 0x12bc67c89c311c6 0x1e2c4bc8acf0a96)))))) (q (q (q (q (q (w 0x14f42b7878d130e 0x34ca0e9c8e7015a 0x29d45108d670136 0x239c67f87108137) (w 0x1934056898f1712 0x14f42c0809b19b6 0x1ea109c4af0a6a 0x11c4471880d1686)) (q (w 0x292c2b8407b88de 0x235c02680ad00f6 0x2bc44683cf081a 0x34dc1098ce912d2) (w 0x2a641e6853d0836 0x29bc2578b370a6a 0x160404d8a210562 0x28841ac8cda80f7))) (q (q (w 0x2c9403d42138136 0x2e246748d77111a 0x26c51082b1095e 0x1e5412f8cf8845f) (w 0x2b40a0886d0ade 0x50629e809b095e 0xac2d681d300f5 0x8bc6998d35160e)) (q (w 0x1ea015c4af1356 0x22341c98b250102 0x288415884af0056 0x502015c9ab0136) (w 0xae109802b022a 0x1ee54684651719 0x11942378afb11c5 0x16042f48b89149a)))) (q (q (q (w 0xf3c1f583f511ae 0x12bc05684fd1626 0x33a46b7841b0056 0x3b4372886c8057) (w 0x45401580b9015a 0x2c12015c4af0a6a 0x13f459986490812 0xac4468099013e)) (q (w 0x12bc6b7853500a2 0x14f40568b648057 0x1e2c2b7402b8056 0x2b44cf40818dba) (w 0x4b41e640ed88de 0x4b62bf85ff1152 0x2ffc32c878f13fd 0x9e445b41418bfe))) (q (q (w 0x119423884bf101a 0x2b407688e3133e 0x74e60f869c81db 0x1e02109c0ad0675) (w 0x237c5b68b9b0922 0x161471788d511ba 0x11bc23588e30f5e 0x111404881510896)) (q (w 0x8be5c4803d19d6 0x221c18386651ac5 0x9746328a550762 0x9342e388d30b0a) (w 0x84c19a87af16c6 0x91e0568d2d0e52 0x157212ac585135d 0x97e5f188db13ae))))) (q (q (q (q (w 0x14f4109824704aa 0x8bc46b8b89007a 0x2d944cf88891462 0x84c12f4247815a) (w 0x8bc46b8b89007a 0x2d944cf88891462 0x145c0c34255815a 0x124426389a4830f)) (q (w 0x1cfc24a87dc84bf 0x9545eb825f0f02 0x54446a88dd08ee 0x267c5b284450122) (w 0x19b44448a8f015a 0x9561238b89007a 0x97c3c084030519 0x1ebc0c3825f97ae))) (q (q (w 0x91c46f825511c6 0x2e2401e822f11ae 0x2440a888d511ba 0x267c5b284450426) (w 0x22245808a31015a 0x237412f88de830f 0x1114048815111aa 0x2c04056899f16ca)) (q (w 0x12544c6422f9112 0x235c529803d048f 0x332414142558b1e 0x16143c084c1079a) (w 0x236c46a88dd0896 0x111429e809102a2 0x267c35488e316ca 0x2d7c64a425f815a)))) (q (q (q (w 0x95213ec4c70986 0x9f43c0889d0e16 0x28c42228a53007a 0x22244cf8213130e) (w 0x235446e858f16ca 0x235c0488151015a 0x19c212ac8e70c12 0x1e0418284c70976)) (q (w 0x54446a88dd11b6 0x11dc2228889130e 0x6a436988d3064a 0x267c23d880d0a22) (w 0x238c4738b650122 0x1c2c123427d815a 0x237401e827d1a0a 0x22245188b6511aa))) (q (q (w 0x238c056899f08ee 0x163c4cf81871ba2 0x236a13ec8e3015a 0x221c2ae83831726) (w 0x20345298a3d007a 0xff423c83ff0552 0x61c13e8a3104aa 0x235c444899f0426)) (q (w 0x267a109c091015a 0x84c056825f08d6 0xd4212ac5170f5e 0x35410c82a1024e) (w 0x341439f86cf038a 0x1ebc00f83ff11c2 0xf4471844d0aba 0xc6c18b898f0a1a))))))) (q (q (q (q (q (q (w 0x222c46e8373063a 0x150429f899f11aa 0x1a8438e88891462 0x5c44738d2d0e52) (w 0x2d940c3839511a2 0x7e46988db015a 0x26e4400840303e1 0x222c46e88d3003e)) (q (w 0x239c2a0899f11aa 0x2d940c3839511a2 0x7e36988db015a 0xdaa05ac0b50bcd) (w 0x7fc11e840303e2 0xcac6a689b91002 0xf44c7882d06e6 0x21b436988d3016a))) (q (q (w 0x28c439488e7003e 0x34b44cf81870a82 0x237446d8b651112 0x54405688d51116) (w 0x100c3c0401f8122 0x23741b98aa51372 0x261c048815111aa 0x2d944cf84451112)) (q (w 0x269205ac8e7015a 0x2f5c3c084c70986 0x11e446b821317c6 0x2d40d5880d08e2) (w 0x235446e898f012e 0x7c28b809102a2 0x2d944cf8445030e 0x61c04b40d5815a)))) (q (q (q (w 0x84c5f1822e812f 0x203423888d7024f 0xf428880970352 0x7c28b809101aa) (w 0x25e0c380ad133e 0x7c28b844b024d 0x237c52d853481ab 0x235c35488e304aa)) (q (w 0x14f44c7803d01aa 0x222451880ad16ca 0x7c04b80910262 0x2441c780b48123) (w 0x7c28b8187012e 0x24616882b4803f 0x222204bc0ad0791 0x293c35040b5951e))) (q (q (w 0x1f2c16d8ac081ab 0x49e139826f1b16 0x6ea098c451133d 0x61e19483231a32) (w 0x22520d5c3110759 0x281c2b741bb8b7a 0xc4419241f18356 0x11ec13386168427)) (q (w 0x9561b484e6845f 0x24d212fc1250eed 0x2602137c93d16aa 0x1440b3425f84be) (w 0x6a45de427d809a 0x2e412a803c84ff 0x243a12ace1f091a 0xa0e12a84a509e6))))) (q (q (q (q (w 0x445968bc31121 0x118c21987271142 0x13cc04e80b901ca 0x267a008c28304aa) (w 0x2a4c23282831bbe 0x387c00880f304aa 0x2b146894011813a 0x3244266809d11f6)) (q (w 0x95427784f30022 0x1f144e886128507 0x1e2469685f50b6a 0x2b14381874f0bde) (w 0x72c68a8d2f0382 0x39469f81c70392 0x3244266809d11f6 0x95427784f30022))) (q (q (w 0x3cc19d8a928397 0x95404e8e1f0396 0xa2e3f588708397 0x1a5c1da838118cd) (w 0x3cc6f88023188a 0x32a47074023830a 0x8c072872701c2 0x27447d84cd0506)) (q (w 0x13cc64881cb1c3e 0x2ac412a801109de 0x13cc559825509e6 0x270412a401184aa) (w 0x3861c988ea8047 0x1e2c0728ddf0ae5 0xa4412d41cb9a5a 0x6f40e381c9071a)))) (q (q (q (w 0x2eb423084650396 0x10c43c884f3013a 0x13cc70d82550046 0x13cc48782550946) (w 0x2a8a011c2550946 0x291c4428b151402 0x220469687e30b02 0x231c1c68af8837b)) (q (w 0xa4c1788307175a 0x160405c81bd038f 0x8c4368d430e2e 0x191a0dece1f0022) (w 0x193443680b9038e 0x350c38b8581037a 0x6f600880231c3e 0x18f414f8bc310dd))) (q (q (w 0x2a3c24681bd14e2 0x387c436887d1112 0x2b7c2f041bd8022 0x13345dc86a10f62) (w 0x21fc64888fb14e2 0x71c2528c18838f 0x13bc04e887d037a 0x8c008825509e6)) (q (w 0x1e445aa83cc837b 0x4aa0e3c4f308c2 0x23468282bf068e 0x149c29082f305ea) (w 0x350c164877b0e2e 0x10442bd8575112a 0xf340ea841b07fa 0x21ec246826f1606)))))) (q (q (q (q (q (w 0x71c252887910e6 0x21b401180b9094a 0x1184008887f1c3e 0x9540de84f309de) (w 0x320c63e846c8257 0x186c34941c78b0a 0x13342d381c70393 0x4ac64888fb0b0a)) (q (w 0x13bc04e81bd08c2 0x8c008825509e6 0x236c12f88d08257 0x16140e485a6837b) (w 0x7261888ce2838f 0x72e12f894b120a 0x1e8c47486fd1a85 0x2e140dec1bd0396))) (q (q (w 0x14c6a2841b071a 0x7bc0f6839308c6 0x71e2308483038e 0x7ba0e5c1190dc9) (w 0xa41c981ed9052 0x72c1c68dc683df 0x14413f81ed03de 0x11840e38a8908c6)) (q (w 0x2e4297802901e6 0x23ec0958e1f091a 0x13440088585013a 0x13bc2798c91099a) (w 0x371a014c02304aa 0x2c82028c18504fa 0x1440de867f0c42 0x96c1c684610836)))) (q (q (q (w 0x2e45d6846300a6 0x23ec641812b091a 0x324426684d1013a 0x2cd401184ef09e6) (w 0x442c282550052 0xa7c67a40299c3e 0x1d1c44885771112 0x13cc3e440538f26)) (q (w 0x8c014801104aa 0x3fc6cf40119786 0xa619d84608047 0x2672095c25509e6) (w 0x12944e681bd9c8a 0x4609582550022 0x134095cd970799 0x44230404d93ba))) (q (q (w 0x132008c25509e6 0x28fc275404d939a 0x34ec00841c78ae6 0x72e6c182b28023) (w 0x22220f6c01109e9 0x12f401741ef970e 0x7f44bd87e484ab 0x27ea0c4c18901a2)) (q (w 0x1dc414984e7091a 0x9be06288950fe2 0x9fe48a80d11515 0xa0e60d80111439) (w 0x1ec44b681f91429 0xeec44a86a10eba 0x21ca0fcc5df077a 0x9e4409839b00ce))))) (q (q (q (q (w 0xe5443941f983f2 0x244c0fc8bac851b 0xa465c4828283f3 0x34414ec39b10e5) (w 0x18f43ea877113ca 0xaa61df83c1053e 0x6543cb83430759 0x348a158c8ff1802)) (q (w 0xc1c18889210b8e 0x1ccc4e787170562 0x21cc06889e50ee6 0x391447f82a91a76) (w 0xace5e18bad11d6 0x214a15fc98f0505 0x6c408a8117049e 0x135c2328483171a))) (q (q (w 0x271c23089e109a6 0x245c0b8828307de 0xefc1de80c104be 0x245415f8833031a) (w 0x7e45e188eb0566 0x2eb414e8e4511fe 0x273c3f280e0831b 0x6c606889e50ee6)) (q (w 0x7e60c684bf1235 0x3f405c853d0ab5 0x14042518a7b09ee 0x20cc0fc846503ee) (w 0xe3447f836502c2 0x45c13c818b02e2 0x7e6429839311d6 0x7e448b8543052d)))) (q (q (q (w 0xefc1c988eb022e 0x245442980671026 0x6c6429818b0362 0x23fa0fcc3010799) (w 0x2ac244424f871a 0x2ec413c8259024e 0x1b6a093c5ff1972 0xec40d5825d06be)) (q (w 0x3e4037425f8622 0x1fdc2d9835f195a 0x1be2ff86250db6 0x1bc12b8acd1491) (w 0x248412f87290f9e 0x17fc1c688ff024e 0xefc1e0839311d6 0x6c4225818d1236))) (q (q (w 0x49e0ca824e81f3 0x6c61df83c11599 0x248207cc12701f1 0xac418383111b16) (w 0x1dcc39989cf0e2e 0xa0c48a80d113ca 0x1d5422c412791fe 0x245448b83ef085e)) (q (w 0x1bec14f82a909c6 0x246c1df83c1024e 0x38407c8913031a 0xef463540f9871a) (w 0x2d40d84127877e 0xf3426c83dc8363 0xaa62bf8c5919b6 0x22f2158c0d10375)))))))) (q (q (q (q (q (q (q (w 0x54c24d40f981f2 0xa3607c828c82a7 0xa342bf80390459 0x21cc0c6891b0736) (w 0x63448d85ff01f2 0x8b63d78282831b 0x23aa0c6c1b10319 0x3e4439818d072a)) (q (w 0x26f45878ca681f3 0x2aba0c6c4af085e 0x10bc24d86b10952 0xe4c4758127122e) (w 0x2a2c3b58a4f10e6 0x3e41cd887301a2 0x2864409428d922a 0x19c23285b30567))) (q (q (w 0x1d6c4da896d0b2e 0xeec0688a8b0ede 0x246448a83c1077a 0xa34489829d01f2) (w 0x19c23282b2851b 0x214c0c6891312da 0x1ccc09381fd122e 0x1d6c44a8d430ef6)) (q (w 0x21cc1de83bb0ff6 0x23ac1c688ff0736 0x7bc2d9828d0726 0x3e448c83c10776) (w 0x7be093829c831b 0x38607081b10319 0x22f20c6c1b111d5 0x27e454540e181c2)))) (q (q (q (w 0x16742cb82eb0b66 0x248441988891602 0xf041dd8311061e 0x6c618380f91232) (w 0x22f40708369049e 0x25b456185e081c3 0x2c043ad87b50b2e 0xef41dd88890ff6)) (q (w 0x246c07c89190782 0x68c1d8424f81c2 0x350c3998a310362 0x120c409862504ba) (w 0x2c042cb85b30c46 0x17842fa83bb1112 0x246c1e087fb0f6a 0xef407c891901c2))) (q (q (w 0x23fa0d1c24f1226 0x17d431281a304ee 0x1ed42cb85e10b66 0xeec44487fb1602) (w 0x38448d83c1077a 0x38645e80f91232 0x3e647f819510e5 0xef41dd89850ff5)) (q (w 0x10bc0578ad08347 0x35409340af895e 0x2bc0d8c91701ab 0x2be45e839311d6) (w 0x49a127c3931179 0x26c0d841278ef6 0x160412781b191d6 0x6c2057c2e5015e))))) (q (q (q (q (w 0x22f417285810726 0x3545f189168363 0x2bc0d8824f11d6 0x22f2057c8bd053a) (w 0xac443940d58736 0xeec057891501aa 0x93c0c640af877e 0xa72057c0af01ab)) (q (w 0x68c489418d84fe 0x2be070891d015e 0x6ac429835f1b65 0xe6c439819503fa) (w 0x22f41c688ff0622 0x283c30783a68347 0xe6c1af853d01f2 0x68c4908c4903c6))) (q (q (w 0x28541c685f511fe 0x350c3fd87330f6a 0x247445e824f11d6 0x49c43940e181c2) (w 0xe4c1cd889511d6 0x245c04d818c81f3 0x22543bd877103de 0x3541c988eb0afe)) (q (w 0x2be17288bd015e 0x2bc07080f9122d 0x2352057c8bd01aa 0x31f2057c0af072e) (w 0x2e2422340d58a96 0x3e653b86a081c3 0xb22057c0af1179 0x382093c5df12fe)))) (q (q (q (w 0x7dc313418d805e 0x13542a8869a8347 0x5ec4bd83ac8363 0x99c0c883da83df) (w 0x19d432887e08323 0x17242d7424f8cee 0xfd4452879116e6 0x12c458d426797a2)) (q (w 0x9fe6f283cc84ef 0x2a6a146cbf50799 0x23c273429d894e 0x2f646280bc8563) (w 0x2bc2a0853f1781 0xfbc3d4803c8567 0x65c3f742d9879e 0xf3437d8bce832f))) (q (q (w 0xb9e18889b885b7 0xb6c175c4a509ed 0x2e407542db8df6 0xbfe5e9852485df) (w 0x36ea180c5b90ce1 0x369c4514305870a 0x3412185c1b30372 0x2d9423580690572)) (q (w 0x308a191c0af133e 0x28ec0bd4329815e 0x27343f4432b85e2 0xcd621e8b028667) (w 0xcf6141850708d9 0x22021a9c2751219 0x238a1acc8610316 0x34246c6436b9c3e)))))) (q (q (q (q (q (w 0x7ec6d4436f921a 0xdbc4be829b046e 0x22ac37287210546 0x342447c888112a2) (w 0x7ee057890d1862 0x2ccc61e8be30b01 0x27e04f80991442 0x24ec1bbc0d10dc9)) (q (w 0xdbc174872086f7 0xdbe68488f90dca 0x39145d6839711c6 0xd644408143022a) (w 0x2d9209ec13d026a 0x3a406d883f1caa 0x4f429a853d1a66 0x362429a40e9896a))) (q (q (w 0x60a0a1c4b5027a 0x1c32c86490d92 0x61409e84b50016 0xd4520437f8286) (w 0x64c0ca881f121a 0x329c41f8ceb0152 0xdfc44083591caa 0x4f429a8143030a)) (q (w 0x9d45d6437f896a 0x4f470542758772 0x2043f24389896a 0x14f41c4886106b2) (w 0x23e425a813d0a6a 0x3a449d888101a2 0x7c47058d088103 0x3a64b288e3121a)))) (q (q (q (w 0x4f429a853d071e 0xdfc4718081096a 0x12d409e8e0b05f2 0x2041c782e5121a) (w 0x37e40a1408191c6 0x2f0c040838b121a 0x4c609889388103 0x207c496839b0a51)) (q (w 0x1d2c0d680e88287 0x14d408783590a7a 0x50c1cd8b4b1c16 0x2c3648095027a) (w 0xad416780a3000e 0x25670f8bad0102 0x1a0434184131631 0xa4c09e87ff12ca))) (q (q (w 0x254471883f0146 0x20415a82cf1276 0x2c6a04acbad072e 0x28c003800b0d92) (w 0x2c6c04a40e9827a 0x1c00586c9027a 0x76435d40958146 0x34460082f51a7a)) (q (w 0x3754684410f815e 0x2c2c0f741439c16 0x50c5398ba5121a 0x34470587d31baa) (w 0xad45d6839b1102 0x2bbc70f88e30122 0x204051813d012a 0x7ea048c0e91276))))) (q (q (q (q (w 0x16ac4ac4095974a 0x11842bb81d50822 0x1b041e7863d05ea 0x1a8444481bb0fa2) (w 0x12c449d848d01a2 0x16144ae839b1102 0x2f2c040813d180e 0x23e2051c4ab079a)) (q (w 0xe5c471829f0726 0x28e5d680810146 0x20404882d50569 0x4f40518e0a8123) (w 0x28c1c680948147 0x2eb404080831a76 0x3a606d8cf88147 0x28e5d683930145))) (q (q (w 0x2465e18e1f0121 0x50e0ca8e451219 0x344051892d0262 0x6b61b588811276) (w 0xc544b2856d186d 0x14e43f88861060e 0x1b8c440883f0182 0x6ee471829f112a)) (q (w 0x2940548e450129 0x4f40418e1f0376 0x2440408bc311f2 0x60a041c1ad0962) (w 0x309c4cf4091830a 0x2440c181a7012b 0x4f404180d90146 0x3661cc80828123)))) (q (q (q (w 0x24ea041c38f0105 0x36dc05c8d1d04ee 0x4f404880d90106 0x2060408bc311f2) (w 0xcaa041c30f032d 0x24647c8991053e 0x3662108c9718ed 0x387c471814306f5)) (q (w 0xaca09ecd3b1102 0x1e2c33a856f0586 0x1b8436e83ff130e 0x1e5c2b28b8d163a) (w 0x2434585819501a2 0x50e4b288e312a2 0x15bc16184030565 0x261c3c586750cee))) (q (q (w 0x2e3419586e10dba 0x18c23e418382f6 0xae43b081a780d2 0x2bc29f8d050e72) (w 0x6ee4c784f6835b 0x30441f84b30172 0x2044a389650306 0x238c69d888112a2)) (q (w 0x6ea0f7c13d1c3e 0xc5441f81bb81b6 0x4f425988e303de 0x6ea0f7ce1f12ca) (w 0x63c41f813d0966 0x6ee0f78d3b1102 0x24320f7c0db09ed 0x52c1af838102c2))))))) (q (q (q (q (q (q (w 0x21843c5856f0a7a 0x3040bd85550dba 0x141c0f741f1831e 0x12cc0dd81f1107e) (w 0x251c70f88e3027a 0x4f669d88810102 0x1ad2052c4b30149 0x2bc00141bb815e)) (q (w 0x7be05786ba8007 0x1e020fdc0af0d79 0x2bc39c4277815e 0xace057889c8527) (w 0x1bb215ac0af0e81 0x2bc35742c3815e 0xbe605786b285ab 0xeca1acc0af1095))) (q (q (w 0x2bc15c436b815e 0x8fe057823e8573 0x287a1bfc0af1b81 0x2bc1294389815e) (w 0xe6605788be84a7 0x5214ac0af0529 0x2bc4604015815e 0xeae05786cc8737)) (q (w 0x34121d6c0af0f0d 0x2bc6c243b3815e 0xcfe19f87e6815f 0x462016c3930059) (w 0x5c4646411982e2 0x95612a8bfa8727 0x1e20c5c18b1661 0x45c15143b5881a)))) (q (q (q (w 0x25dc5888ad08777 0x1db446943bd8862 0x1fe455c43bf91d2 0xdc25081c68783) (w 0x1a5c62e82d7039e 0x2abc0d784cf09a2 0x2b3c24683c11abe 0x118c1e7897715a2)) (q (w 0x514218845f08ca 0x371c002800b01ea 0xf409c813f071a 0x2bfa01bce1f077a) (w 0x2c5c03a810d0942 0x1a5c62e84d105ae 0x33bc30f8ad1159e 0x276455c825b17c6))) (q (q (w 0xdc10585f10f72 0xf3c4bb838d1b8e 0xf422f846508c6 0x4e402784310d62) (w 0x2c09f80f5028a 0x1c4c1de8e1f000a 0x33f422d40378862 0xdc5d6407596ee)) (q (w 0xdc6ac8de8806f 0x4fe51280370382 0xaca0a2c4af0a69 0x53460141af85aa) (w 0xffc222808e829b 0xc446508674811f 0x73e2128cf0838f 0x194c05382990599))))) (q (q (q (q (w 0xb0c3738361062e 0x29e0ed86f505f2 0xd8435b82b91799 0x76e455895111f2) (w 0x1161a580450699 0x1d3a105c9531219 0x43408880a90062 0xba437241118352)) (q (w 0x2c470242998e42 0x2a3c0e642cd84da 0xf6c2bb8363136a 0x3bc50787fb1112) (w 0xba6455895112ba 0xd3618780c10121 0x2e41c6c0eb0fcd 0x23e414f8091163a))) (q (q (w 0x10437443bd9322 0xa7c3908a0906c6 0xa521e0c309061a 0x1ca438b821b0eb2) (w 0xf1e6968d431412 0x22ac4a8895905d2 0xf1c1cd43d192ba 0x25441e8833d125a)) (q (w 0xcf62c2895d1156 0x20fc19e83631b19 0x1f9c04880cd069a 0x23e414f8991163a) (w 0x26443b688f8867b 0x18c088881e878f 0x2e415c85070076 0x22ac3cb817b0fce)))) (q (q (q (w 0x2c2c35b81118406 0x22ac4a88307061a 0xd3441f899105ca 0xe7c684836306c2) (w 0x442101c8f9078e 0x254445586b71322 0x1a449641119a12 0x34043f38cad0c16)) (q (w 0x24419e8b1d0572 0x264447c88ab053e 0x95414185808123 0x1924323850b0972) (w 0x196421189ef195a 0x24409e84ad0296 0x44419883391b6a 0x1adc1af899105ca))) (q (q (w 0x243468489511156 0x14f429186488123 0x52c32c8a4f13de 0xd3436f813d1136) (w 0x3424048883f197a 0x264417288f9121a 0x69a048c35f128e 0xecc16182d50ebe)) (q (w 0x1762088c53f0a82 0x1ada0d3ca57167a 0x9e41a942c385aa 0xd4e1f28418869b) (w 0x21ba1cfc57f1315 0x30ea1eec8e9032a 0xe140b743e184f2 0x15c70743e780ba)))))) (q (q (q (q (q (w 0x37c40c2807d0e1e 0x2b021f6c99d1b8e 0x8563e582150cce 0x2cc3d782111875) (w 0x37c44ce80331b8e 0xfb2108c273030a 0x1fa1f6c99d03ee 0x37c4019821103ee)) (q (w 0x1fe0c28273133a 0x238a108c2291ae9 0x1e2c3d942f785ee 0xc54060832a881b) (w 0x104602083aa862b 0x6aa18ac29f0629 0x15ba209cadd13e6 0x19a220ac543140a))) (q (q (w 0x3672212c383195a 0x494474442d850a 0x6b410e4431920a 0xbe406b41ad8dca) (w 0x11ac23781ac81af 0x6b644a877b08ce 0xd841b181f304d5 0x8760d580ef13d2)) (q (w 0xfb2135c0b30799 0xf9c00743ed84f2 0x141c6b243e78152 0x10e669687c48867) (w 0x5520abc4b302ad 0x34ec0de41559a76 0x11640188df088b3 0x9fa22ccd3b1c8a)))) (q (q (q (w 0x614072810b0166 0x34ec6e38df108b2 0x34ec6f8898f1c8a 0x4d429940e59c8a) (w 0x31ec707410b8962 0x39146e380e50216 0xd2c1af82cc8217 0x2eb45ca82171522)) (q (w 0x61414f8d430d8e 0x394707805707ba 0x26746f880351b8e 0x27b403c427f9c8a) (w 0x61413f80ad01ce 0x37c4653803500ae 0x42c01b8a51133a 0x371c0728e0f0272))) (q (q (w 0x263c2f5427f9c8a 0x36c0548ca7059b 0x371c6f8810b04fe 0x29ca085ce45133a) (w 0x39146e384b1026a 0x1dc1368bac84ff 0x2cc1e6803508b3 0x153c02b80510162)) (q (w 0x3940c2827f1c1e 0x39144ce8dc71be2 0x117a028cd3b0216 0x2cfc1e6410b939a) (w 0x1db41d18daa84ff 0xe141c1800c88b7 0x121c300821488cf 0x32ec6044215879a))))) (q (q (q (q (w 0x359410a8d01186a 0xf8454e4215995a 0x15fc2cf8c89073a 0x115471e82151812) (w 0x382423283cf195a 0x101c07283f91c76 0x39146f88dc7133a 0x121a10ac0511a76)) (q (w 0x115471e82150bfe 0x382423283cf1c3e 0x391469d80511c76 0x39146f8898f080e) (w 0x387c05642159a76 0x34ec4c78df087c3 0x129427a44079c8a 0x13344b3845a88d3))) (q (q (w 0x61427d84f50172 0x7dc238c0b308d2 0x15c6f88bab015a 0x11f6722899d1b8e) (w 0x13c080825d1775 0x406024816706be 0x40405880ff08b1 0x371c02b8df1030a)) (q (w 0xc4417981d5133a 0x1c5c05680b901c6 0x350439541019a86 0x121a039c26d00e6) (w 0x6140398077006a 0x26746e380571be2 0x2eac0808bad00e7 0x394707847d1be2)))) (q (q (q (w 0x13d412a84fb07ba 0x8547228d3b080e 0x383c02b847100a2 0xf744ce8dc701ca) (w 0x8542038bab015a 0x4067228d3b1be2 0x101c08080db09f5 0x391469d8df1042a)) (q (w 0x36c2f583cc8203 0x22ec1df42158152 0x37c44c7821484ab 0x34ec722899d1b8e) (w 0x8a420d85f2842b 0x2b642938bad0afe 0x10c471d88950ef6 0x383c080887100a2))) (q (q (w 0x391469d80e5042a 0x272c20384f5091a 0x38c2ba849684db 0x106c22980730be6) (w 0x2b642938bad0452 0x2254444877b1602 0x13ec27a848d04da 0x21c402884311c76)) (q (w 0x3824080899d03ee 0x272c07282151c1e 0x32447228d3b080e 0x1ce02884071396) (w 0x406502853d0ad5 0x119c0198285125d 0x1446f881850092 0x371c0728e0f00ae))))))))) (q (q (q (q (q (q (q (q (w 0x8567228d3b133a 0x29ec10a81011129 0x39146e38df10166 0x1cc1e584871a76) (w 0x2dac6e3407388ca 0x34ec4ce8df1139a 0x1012080ce4500e6 0x32b4024816f00e2)) (q (w 0x40470f83bf06be 0x1440c288710862 0x371c4e680b30902 0x34ec0398df1133a) (w 0x2be435140719c8a 0x82c0ca80e31c3e 0x391414187031c1a 0x120c4e6898f00e2))) (q (q (w 0x34ec7228df1133a 0xb45d6407180e6 0x37dc3be8e0e80e7 0x7e2080ce4501ca) (w 0x17d42f78e3d0aee 0x40412d825d0c2a 0x29ac5e281d50aea 0xf3c016820b0b6a)) (q (w 0x2c0469687c508c2 0x38c03881bd1112 0x4067228d3b1c1a 0x391469d8e1f0739) (w 0x85625984f683f3 0x383a080c10103f1 0x40401a8d9f080a 0x39472281851b8e)))) (q (q (q (w 0x37c469d8071037a 0xad2080cd3b1c8a 0x18e4328864f0d7e 0x2eac056829f180a) (w 0x17e45e283cf07a6 0x16d44b985770bee 0x17842c588891602 0x2e3a0dec5770842)) (q (w 0x6f471e8c090bea 0x38c71d85830b6a 0x1f443d88d2d0f8a 0xf747048e0d04c6) (w 0x34ec08081551c8a 0x34ec722820b00a2 0x32241e58afa837b 0x15dc21085e10bea))) (q (q (w 0x160c02c8c691c7a 0x383413187b11c76 0x263c0de41f99c12 0x34ec0288e4503f2) (w 0x6f60aa810100e2 0xfe20fcc0db1879 0x6144c784fb076a 0x7e4707805700e2)) (q (w 0x371c072810102aa 0x391469d899d037a 0x1e401984668453 0x15c114802302de) (w 0x3940c2899d1c1e 0x34ec7228dc700e2 0x6f40fc8051005e 0x32b2011c10102aa))))) (q (q (q (q (w 0x37c40c28d9f006a 0x852080c99d1b8e 0x3940808e0f01b6 0x4067228df10a0e) (w 0x39146e3860b1959 0x36ac05641558202 0x1a1c05c80e7060e 0x32442028e03181a)) (q (w 0x554362873d006a 0x26746e380e50202 0x39140c28df10a0e 0x247c23989f88203) (w 0x39c0568dab060e 0x141c0728c0d0172 0x278c2f5831882ab 0x55406d80a914f6))) (q (q (w 0x141c4ce8dc701ca 0x2ca20aace451be2 0x13dc27d88fb079e 0x7e62338048837b) (w 0x222458081bd01fe 0x367c71e80330aee 0x182c3be8e0f0fd2 0x26746e380e502aa)) (q (w 0x4046f885071c1a 0x8c722818507ba 0x111c0288d3b00e2 0x141c1ee80510202) (w 0x391469d80711be2 0xb341e640238046 0x26740548a7b01b6 0x39146e38d3b1c8a)))) (q (q (q (w 0x314465641019a76 0x39140288dc7005e 0x8e69d80230506 0x13da0aac82b1759) (w 0x2cc25e8d9f01fe 0x12f405981f881ff 0x614073832709ee 0x383c4ce8dc700a2)) (q (w 0x39140728d3b0202 0xd7c3b640e78046 0x3fc0b38049022a 0xf740388051030a) (w 0x3940808e0f00ae 0x391469d899d1b8e 0x39e07380ad0046 0x4341e68b5d08d1))) (q (q (w 0x92c00682df05ae 0x1e403e8033006a 0x14403881850092 0x3940808e0f00ae) (w 0x391469d899d1b8e 0x4aa011c0e70046 0x383c02b80230166 0x39140c28dc7133a)) (q (w 0x4040388d3b01ca 0x391469d8df1131e 0xd469b8d9e8047 0x5140748ca71c1e) (w 0x3940c2813b095e 0x39144ce8dc71be2 0xbc0b540358046 0x61409b833300ae)))))) (q (q (q (q (q (w 0x2a405240518046 0x39470789e70266 0x39146e38df10046 0xd41bc805080e3) (w 0x1c47228dc7133a 0x371c6f88b6b0046 0x15401140519c8a 0x26746e3807100ae)) (q (w 0xdc40b240559c8a 0x89c5d640a58162 0x3a6011807101cf 0x8244e680b318fd) (w 0xcc03c8077086e 0x2cc4e4804c80ef 0xdd40b58165005e 0x3a402a8077001a))) (q (q (w 0x4dc02b8051014a 0x8c0c2803500e2 0x39144ce8dc71be2 0xe4415b835c801b) (w 0x383c09b8223006b 0x74402e83751042 0x37c401180e5030a 0x34722899d1b8e)) (q (w 0x8c0528034809b 0x2c0068379030a 0x39146f88dc7026e 0x3601180e70046) (w 0xcc5a282091909 0x2a40528167001e 0x34707813301b6 0x37c401180e5030a)))) (q (q (q (w 0x134722899d1b8e 0x3c153829c801b 0x2a42f58033079a 0x263c202813301b6) (w 0x13400680571c1e 0x6146f88dc7133a 0xe5401180e51c8a 0x1aa441f400d8046)) (q (w 0xc1c00689f9106a 0x13ec0be84fc801f 0x141f987c88047 0xce69d8e3c800b) (w 0xcb413a40358702 0xa040c2805d1a36 0x1182026c033006a 0x21fc03a805185b2))) (q (q (w 0x40c084838f0062 0x1565f4838b11c2 0x1840868dbd01e9 0x24aa02bc37d0716) (w 0x15c67e80551376 0x2574702816f0a7a 0xee468d82870162 0xa04006818506fa)) (q (w 0x1560268033006a 0x15e67e81071081 0x27bc0688d0f0c91 0x4bc09b887f11ee) (w 0x1e4a02ec30711c2 0x19d4326805d173e 0x1e543c68717130e 0x28403e84650ad6))))) (q (q (q (q (w 0x614702816f0a7a 0x2584183804d0716 0x9ec0068757066e 0xa0402a832d1a36) (w 0x9ec0828033006a 0x61402a832d1a36 0x15601980350502 0x9ec02b85eb1959)) (q (w 0x1d2c140832d1a36 0x2a40498e050132 0x61401a804d00aa 0x63c69040358066) (w 0xd60198035107a 0xd440e81931a41 0xe3c6df40358066 0xa5a019c033006a))) (q (q (w 0x87a01ac6e518e6 0x2cb2026c1ef0dfe 0x45443140558646 0x176035835880af) (w 0x1864cf88091371 0x1ccc34b835f0355 0x15cc4ca87950c9a 0x6400d83f680e3)) (q (w 0x1de1e1842880eb 0x252a03cc5b11759 0xfc00a407d8a32 0x2663468b648127) (w 0x1ccc4e786d70029 0x15cc5c687950242 0x2962bf8c688143 0x1b840c189871a91)))) (q (q (q (w 0x139a054c981024a 0x261c3608a31038e 0x36e10d82d48163 0x6c01f84450561) (w 0x1b945b2877107fe 0x25044cf88951272 0x23a072c44d113e 0x2d944cf8927112e)) (q (w 0x1b9401f801b0262 0x24e444a877109ce 0x1b8c39480928037 0x34b43728be70daa) (w 0x250448288db112a 0x48c00a408f913e 0x273c36b830f1692 0x23a444788f30e66))) (q (q (w 0x1464519877311a2 0x1ca400a40938186 0x289c09086d50dc6 0xa7c687832b0e2a) (w 0x241446d88f1061e 0x30c049889f1282 0x91c38583b2802b 0x267c3b8855d07fe)) (q (w 0x2d8a049c89516ca 0x24e2061c90d069a 0x2d42073c01b1856 0x1d6c2cd846b0332) (w 0x2d944cf80cf1462 0xf5c4b888890ff6 0x7740f786f881d3 0x27544df8d5481ff))))))) (q (q (q (q (q (q (w 0x21da080c8950ef6 0x41668781038742 0x77437a806905f1 0xa7c68782f50626) (w 0x1b42083cd430e2e 0x2c403e41098662 0x1f651888af1462 0x252c482872d04bd)) (q (w 0xcfc0688a3300fa 0x19dc4d08a9e8247 0x171c681412b8b66 0x4ce068840e825f) (w 0x1d4c09bc0d10261 0x18612e80608277 0x221457c83251101 0x344519416590e2))) (q (q (w 0x222c07488d682cf 0x3a606888dd01a2 0x5ae49486a912b1 0x39a0b7c3070321) (w 0x3a40b5417d81d2 0x5d443840e781ce 0xa7c504834b074a 0x5ae068844c81d3)) (q (w 0x1a843e8862d0125 0x245f94093807a 0x5d63cb86428013 0x344499818b1099) (w 0x60e08c87e70dca 0x21644a583110311 0xe24473418991b6 0xe9a0c7c8df11ba)))) (q (q (q (w 0xe0c26441939362 0x9e40d141998cc2 0x34407688d6837b 0x37637980dc81db) (w 0x236a0e3cd4912a9 0x14920c5c84d0316 0x21920e8c3a7089e 0xa7c423885b043a)) (q (w 0x7446e48c2d0a86 0x7e66a187170e66 0x252c42c83650825 0x62c0fc88f1120a) (w 0x2eb45278067072e 0x5c46e3860904c6 0xc740cb41f98232 0x127c0a7885e832f))) (q (q (w 0x1d94616853f0a86 0x2ba4034800303a2 0x3340638a4f0f62 0x371c372826301a2) (w 0x8560c5811902e2 0x1b940c180b905b5 0xd940d5421f8232 0x24144a588590e66)) (q (w 0x87c10a8d4311e2 0x7e40b88dc70316 0x1841ed41f99c3e 0x10c409287a311fa) (w 0x91456d8cba842b 0x1ebc62887e6843f 0x87c29e8cad19b2 0x87e2ff8c6917e2))))) (q (q (q (q (w 0x88e479832311a1 0x89e4aa832311cd 0x7c4708d5709ed 0x161c06c894e8453) (w 0xae419182478f76 0x281460882230452 0x1b9405c889500d2 0x87c0ba87e715d2)) (q (w 0x293c2258609042a 0x225437182630f62 0x872125c1f9072e 0x236c14f821d80ce) (w 0x250447889051296 0x18241cb824b113e 0x92e6a187170e66 0x4940a7821f1c79))) (q (q (w 0x1d5c71d83dd092a 0x7e4225824b001a 0x2eb40b88263149e 0x108466882d4829f) (w 0x1a446e88e10566 0x15415c8246843f 0x89c29f8559043e 0x2ba45028c1103a2)) (q (w 0x225403586e500d2 0x854372822303a3 0x2ba45278609072e 0x53c05282630f62) (w 0x295210fcbad0896 0x172c1428bad1926 0x91471e8d6b0842 0x112c02c80a5169a)))) (q (q (q (w 0x98c3d8899d001a 0x53c0fc821f02e2 0x3bc1888060814b 0x252c70f88db029f) (w 0x2940b88e3b120a 0x34416d87e6814b 0x27407a41f98172 0x276089810d0062)) (q (w 0x2404498825f11ad 0x3d4116809281eb 0x350c39980a50b1e 0x86c14a40f59c3e) (w 0x2a7c066836303e6 0x2cb420980ef1412 0x24c449588d7083e 0x249c44b88ed0292))) (q (q (w 0x350c38b81711202 0x24c19d8a52821b 0x387c07a810d0b1e 0xbbc59640f5814a) (w 0x87e55684608227 0x2143538363145d 0x1ccc113c2d503de 0x1a94406879500c6)) (q (w 0x33c10f84650906 0x28cc46e888b0192 0x91e24a812502ce 0x7ac4f683e90831) (w 0x34425683cd0fce 0x3634671835f0172 0x387c46b841f033a 0x294476890101ea)))))) (q (q (q (q (q (w 0x7ae2e58c9e833b 0x92e1228b4d178d 0x2de42aa848d1c4d 0x92c08c8c2d109e) (w 0x7ae61283ef03d6 0x234452f80390fd9 0x30945d081eb073a 0x3d40b8828307de)) (q (w 0x2e841a941eb833a 0x9b62a88cad155e 0x9cc314846500e1 0x23f4136824b0b96) (w 0x23443d1816911a2 0x23a40f58e1f073a 0x1c60ce80f502e2 0x21243f682511541))) (q (q (w 0x2e8452f8461155e 0x5a614183ef184a 0x35ac70b82ab0839 0x2fc45d3824917ee) (w 0x60a0f5c1690afe 0x5c41ce816904da 0x92e07a819d1c3e 0x60a128c2731b39)) (q (w 0x5c470f839d02d2 0x35aa13ac0f5033a 0x94413a8425048a 0x5a4125846107ca) (w 0x67470f8171073a 0x1dc44fb424b81ea 0x2c0b6871f0c92 0x8c4027804b069e)))) (q (q (q (w 0x297c1e7825b042e 0x35ac1af88c303be 0x109412284ad0d26 0x2abc32f818304da) (w 0x1c4092824b08fe 0xe740f581690fce 0x3d40ce8e1f02e2 0x249411681228097)) (q (w 0x387c46d88f1014a 0x754095404f8096 0x93a038cb350af6 0x227c6d286a50806) (w 0xec41b1894b0622 0x281439487e30356 0x1f9c6008715144e 0x163c027858500e2))) (q (q (w 0xc4405289250c12 0x236c14f89051296 0x13e02588f11c3e 0x36741e7846515fd) (w 0x2d346ed8a5f04e6 0x1f9c499818904da 0x5c401c839d02d2 0x241447880a5124a)) (q (w 0x13c0258e1f11b6 0x13e0b88e088097 0x87a07ac1950095 0x343ab84950906) (w 0x267471c80f50862 0x12c052804f02e2 0x2d341228bea8247 0x48c07a8a3d00b2))))) (q (q (q (q (w 0x13c0b8899d0726 0x2b207ac0a50096 0x13c24180f500a2 0x5c4052804b133a) (w 0x13e15c86b68097 0xd8c1b0804104ca 0x1c8449b839b165a 0x22cc4738965053e)) (q (w 0x122052c12512aa 0x31443be84bd09a2 0x152024c1a909ee 0x12c47188ab12a2) (w 0x107c19240f58d52 0x3d449689310247 0x3d60258e1f1b46 0x251a024c35f0091))) (q (q (w 0x12c07a89250d52 0x4ae23d876281eb 0x12c4718b0b0779 0xc920b4ce1f01ea) (w 0x44c0b6c8fd0f46 0x3d4225858f0126 0x236a089c1691c3e 0x44c4a589470426)) (q (w 0x44e0ca8e1f0096 0x240470f805511a5 0x24140b4c9071126 0xafc3f3418391d2) (w 0x234c18a883102ce 0x23a421889051c3e 0x44c45d41678306 0x3422687568313)))) (q (q (q (w 0x1d5c0c480ad01a2 0x24144888167001a 0x15447141138226 0xcd400580f282cf) (w 0x1600280eb057e 0x12c005c16d11f1 0x7e405440f39c3e 0x12c4b288e31616)) (q (w 0x2a607981131c3e 0x387c47381f91659 0x37fa0c4c11301e6 0x2e461f8dfd0352) (w 0x34b4596818b0256 0x31343d08311060e 0x3cc70f8311111a 0x9245fb81890152))) (q (q (w 0x2eb4089857f01ea 0x2a60548189064a 0x1f9a002c1710009 0x44c02580050286) (w 0x4940548e1f01ea 0x3441c6400581e6 0x239c0a1cb2d0172 0xc9415f87a08313)) (q (w 0xad41698398833b 0x275429f84770192 0x23845b2899f165a 0xc5c18d88dd1116) (w 0x1f9c19281250622 0x3d40028189033a 0x1607980a91c3e 0x338c05c80eb1265)))))))) (q (q (q (q (q (w 0x23c44a588db0622 0x1607a8e1f000a 0x1445d40a98306 0x3ac0a188d281d7) (w 0x1448288e90152 0x105a054c195000b 0x15fc5fc86f704d6 0xca427440eb8df6)) (q (w 0x15ac29f817700d2 0x34b43c5846f19ae 0x22543b8877b023e 0x224c480800d0eae) (w 0x12c4868905120e 0x1f1a079c0050152 0x2b407ac2d913b6 0x5c42bf899d1c3e))) (q (q (w 0x3cc002804b0226 0x2cc29e827c8097 0x11944e6843d0ad6 0x2b416c846108c6) (w 0x6146f8899d1176 0x5c4696878b1b8e 0x1405480f30096 0x5c41cb8566800b)) (q (w 0x23342678b4a8097 0x2a636d87f7079a 0x30fc6d68d9b1591 0x97a059c3db083e) (w 0x153c42685a30236 0xd7c1b286990a7a 0x5e417840f38bfe 0x1d4c14f83110826)))) (q (q (q (w 0x3cc1d78729144e 0x9746f6804b1aba 0x3ce00285ff156a 0x6045d68bf118d9) (w 0x16cc4d4411391ce 0x9e425f8c3b08ca 0x321c3268113175a 0x17fc46c8acf158a)) (q (w 0x12e002804b01e6 0x3ce47c8e1f02d9 0xd846c641138096 0x1b1c3e8810305da) (w 0x350c131826104ca 0x239c4b2829f0736 0x3e208dc9551166 0x4c1ac879b0af2))) (q (q (w 0x153c5db848d0e9e 0x5c408a8ba51c16 0x4e04088ab0bbe 0x2edc3a783f513bd) (w 0xbec41f87e70a9e 0x4c2098315163a 0x20417b88e31616 0x163c2ef811b000a)) (q (w 0x44c0258e1f0d52 0x2eb41cb81228027 0x12c009892d1262 0xd8413280dc8027) (w 0x3b4098404b86c6 0x1a4035829481f3 0x44e1cd826104ca 0x47e473811b92ca))))) (q (q (q (q (w 0x387c04d80f90fcd 0x4c6009857f000a 0x235a0a1c12d0009 0x50c4968e1f0426) (w 0x4e00981311262 0x2c2098c115180d 0x323c09f40b181a2 0x4c0a1c42f1b12)) (q (w 0x95c6664013800a 0x5b62ff8acf0be2 0x128c0c0c5ff1911 0x5b6002816d0a62) (w 0x1f9c0c1c0d10035 0x22ec469816d0313 0x286a0b6c013175a 0x315413384f70962))) (q (q (w 0x234c1458189131e 0x5c40b684351176 0x3e20b6c013000a 0x5b415487e71176) (w 0x3e60098901000a 0x3e40b6c6a91219 0x267a07cc0131202 0x2f542b2418996f6)) (q (w 0x34429d8115171a 0x234c14582bf0fce 0x10bc00981711c3e 0x286a0cec00501f2) (w 0x6743898c8f189a 0x4c07c842f006e 0x3440e44013800a 0x6760ca801281f3)))) (q (q (q (w 0x18620e4c3e51bf5 0x4fc5ee80110062 0x10bc0e48ca7137a 0x3ae0f480ea8063) (w 0x28dc1ec8499020d 0x2b4083c0d10f52 0x240444a87711176 0x1d5c47488930b1e)) (q (w 0x4c0ce8911001a 0x340c280050062 0x4c4ce8df11b8e 0x14096803182e2) (w 0x12341b48a36825b 0x4b407580ad073e 0x153c5db8d0d1c1e 0x37c46e38185000a))) (w 0x4c006875702e2 0x138062 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(2,9150625511933514039327),(4,571996610354788217590283305126),(5,614090802119112987995527397408),(6,1761313),(7,75264487753119371585069080),(8,14161666199),(9,9150643533478849101855),(10,4422040718792915483330936995831833),(13,927789354141868054),(15,119309226369078),(17,118211393142934),(18,66499000275189672045895722),(19,121506236358689),(20,13893156896),(21,986406528108871734),(22,132505044115601),(23,995415378846400626),(25,15704342561),(26,65289926773522866186215450),(27,14698537099),(28,16174653495),(30,14362787926),(34,1414163272303001611),(36,21102883267698866722234427808068532048312425930813),(37,3456769330351780199292207726965581284947402786),(38,32038157726939636452900870),(39,2028377149487147582856308617043978),(40,8523332624587973648415),(41,4746653355892999837050313785360439),(42,247615513834323594056525152287),(43,986336149297651734),(44,132505983500321),(45,193521630543949),(46,15089792469102850465819),(47,1085473075192119329),(48,1085434034408267808),(50,1121515066619011186),(55,596758129821416697577467207712),(56,4685796232328693161147684136353847),(57,16174932113),(58,63229100089351),(59,12175256455500754657290),(60,136904701427881),(61,69823103642794894555299862),(62,8539508527291192037313336679260182),(63,72846451466283398330564641),(64,131956093378672),(65,11806208973589176360985),(66,7870367244415686452791706793541649),(67,27808651491857247890653213),(71,4422040717582882746451657926844438),(72,186345845695644709184180313313672213040423439580790815),(73,539806541374907995385489899552),(74,131955220938784),(75,131955221250102),(76,66524816015392),(77,8338914727845095194738),(78,35893496844314223907341769931154948241),(79,8486488680432690946162),(80,16616972701029779374058731787887255574),(81,1080984320984899696),(82,337599988517140191465862210370610561024031),(83,312047499297970129331924029042210458677167662586478598),(84,1085496717510836378),(85,127008157278374),(86,12214255649),(87,279804675381586495686838599712),(88,127243907144467348615258143),(89,22655962938325074593492593265883242759732903280671),(90,371),(91,990858442837524512),(93,8120926288),(94,9187496482084474241138),(95,136905372663886),(97,616563962704912443743230885952),(106,9187559541275484659912),(107,212942008510136900825406062598),(108,901329760518984575620118863948),(109,117571983826490480880926726),(110,51509653890049997393332488773183012898),(111,321),(112,136903963369586),(113,1116998271308333089),(114,8043298377925415657494),(115,4868347819560867213301995561811999),(116,6369152032278522990802421638578209),(118,8670897556228124434455),(119,544971292731113504),(120,968389382498607239),(121,74962256118055776815628320),(122,5030631862748276191082209610227743),(124,36573216069577773060194335),(125,56826525286096902824425371630515077126),(126,66499000698567076326113426),(127,30829084315358019092299782),(128,19109802600157536914418208596308410374),(129,6368961373795884011951493940174897),(130,52178486666293329288804682820804288534),(131,56826951276124235272885971350452453407),(132,75263602079690012673384598),(133,116562125734033),(134,2765610945138876804894737416507941126517555231),(135,421969577030705656456758333513648002187274),(136,18611220412233540745869475321911328774),(137,2292159897099179113822144528908319),(140,981886983817388059),(141,337599987259581267556595531573897764012063),(143,337599988517140186931947601904287130845215),(145,5030547671036954343154889974620192),(147,69520318695538267999698986),(149,15200662114418351669265),(151,9187564043225038971025),(152,129207314800667),(153,93695994163116321102151711),(155,391856601981779999),(157,62266394973562413173178399),(158,1080944732324888602),(160,1121528814138777714),(161,1058472920723611680),(162,990912328974418034),(163,837756402579759239),(164,8043708259925788049435),(165,136903963148402),(166,517972787999858726),(167,1085434035012296736),(169,132506923524303),(170,7084360469554777956385),(171,1098996516981465202),(173,9187564030580252598417),(174,64684246675877801239207990),(175,136904768544952),(176,2398346975798534291481),(177,777474102996887604790609461278),(178,74962256118053584033284126),(179,39880531549424136094210155738491519007),(180,62266763669740461387677727),(181,517963990765592607),(182,1080969468987310112),(183,833228057832841233),(185,131955288522896),(186,470998320466051795553780915749505871372314),(189,1288047087694594070),(190,4665464295148024255744633737576479),(191,8560329705974331482318),(192,9150670557277515841651),(193,927789355685380127),(195,75264155630656302309892268),(196,1080977173152006176),(197,981884784794320927),(198,1121516168412774514),(199,74961887138098727153483808),(200,508942495779119121),(201,8855148803292720791582),(203,11806461178467112427545),(204,1085496714960543858),(205,767579045237236939775961128998),(207,105563586494497),(208,10604478497),(209,1085497266796888209),(210,12214255646),(211,75264487744112722690883698),(213,11806461178467179749408),(214,19109680905698101652654307808546906138),(215,247613398103517339262421909510),(216,1062968823366779037),(219,203417369329699),(221,1787947744971800582),(222,1085497266796880017),(223,98416089710726),(224,124804368777350),(225,1121528809910419486),(226,14905419600110310195234),(227,25234964581),(229,990894184818172050),(230,33801217360022313011377338762068873468206637219874),(231,13355924648407215857675),(232,4036905872940675771275072449194129428893130778),(233,73753182850589355383611538),(237,326701980344701923074022205257883479891978),(238,1324114368224616454),(240,1058472916629209118),(241,136905037152370),(242,14832836815),(243,891425031574052344718489354278),(246,972895730905170071),(247,1823976541990764550),(248,5050914236986641257642064309600281),(251,132505379938449),(253,1841990940500246534),(254,11806208973589243486237),(256,1612345298024603689),(257,39881261899389527615105452986928988191),(258,5050924178894741219592257083687110),(259,101709188038688),(261,1080969474289303585),(262,1098999267572736146),(263,62129386946608),(264,1062978719373975691),(265,544997681681326112),(266,41210956469846764543365992794716102683),(270,29233489526839107420772414367747548927022401323039),(273,3772978823959487820298184087035927),(274,1085494517279613073),(275,435581536260639390488881671462789463490566),(276,470989680098624262520963309167350720675871),(277,136903694680245),(279,1657386792527601681),(281,136905372819663),(287,14351832620417824284678),(290,132505916514461),(291,328066599177873777590990599947744211894303),(294,1121528813870252205),(296,1085494517749375145),(297,277331515976455218006417620998),(298,7084387457061372788762),(303,96722957958226299228446752),(305,3408064),(311,9186992006897391296537),(312,517973337956999210),(315,30226576990133590396829724),(319,118211728785558),(321,127008090284239),(326,124259243982962),(327,59485062437019639940397353020015870024),(328,136904701567183),(329,1787984033285242952),(330,136123747942639491146247041674998074916870),(332,18136064266755552825303066),(337,32989308600346),(338,15839232093),(342,1085466478122352670),(343,1017933924591100018),(345,1747451636638908488),(348,14351814606019314769930),(349,70730646814484620961644594),(353,247603725516224686323537100806),(356,58830449360938),(362,1751918947952836614),(364,8523328116590299766815),(366,544759813944144032382082695302),(368,8117553798962124275826),(369,112443752355270242096021554),(371,66527433334839),(372,39881586242154793436902133908132724768),(373,972895731307430002),(379,8855274924974552252467),(380,1769933346462318598),(382,136903963148469),(383,104579721240475249228259354),(384,1693419988130259017),(385,66528239034471),(386,8707655931444491165841),(389,1612415116274950179),(399,2028399433919380983149711151349784),(400,2434136759790973803798492227059736),(401,247615513834305568113009352727),(402,544997681681334304),(404,2028456387322359838346022978994186),(405,16926990841650492131721238),(407,1121495274805854322),(413,1712160),(414,326709956585003475765550050731639445913631),(420,589433529093262897542433812401564720250903),(422,797233351043711040),(426,1414190210337841178),(427,1121525514999603314),(428,15089702383366206349318),(429,118211728760977),(435,11585073224685896048666),(437,113643491669308517896519752),(439,4868253730072292988437552559284250),(441,1116998272919207993),(443,391843406298734618),(445,72543444887774695153459226),(447,14942272559708702466054),(452,4464625538324551729184),(460,145657469609199642671983077534381105168402),(461,2028436574538595664740951072702495),(468,1121525515335155826),(469,2877845207782699122694),(470,279804675123404139547209375778),(472,1441187618644951072),(475,12885426230),(477,270248416054075421),(479,58035302350015978734583834),(480,284758249259498832057036365850),(483,594277112176858300195380060191),(484,1080977172480835616),(488,21925134060230659347456452369539142474548751056902),(493,35737886392352),(494,864793393640194081),(495,12027736546106405347334),(496,442401),(499,544748025146276650297196699793),(502,596751179088330808958112636961),(512,134155117068476),(518,226506979270688),(520,2877885748975572746246),(522,235851351326749),(527,9150512907648506642489),(529,1121525511442636914),(530,13423255709),(531,12765628834200420605963),(533,12175328513094859710474),(534,1085494517749325969),(536,8043645209524696244251),(537,136903627546777),(540,369),(541,70730278001254219290099827),(543,1630361895557537869),(545,1639371844329496620),(547,136903963377778),(550,63228026216470),(554,481935193277063238),(557,34759015656392787813941270),(558,1121530463473434833),(566,74962256293718162583183475),(569,8597218685024632193230),(581,950361788171845811),(587,886437612163876186140134916160),(589,129207314809039),(590,12470404365078758055954),(592,963870386419859479),(596,581898015011997952938223919218),(599,120410953375858),(602,120410684416114),(607,132506923434160),(612,134156593750204),(626,188022327492678),(630,1044962121573064870),(632,75264524574545525981036622),(641,75264635318065312367788238),(642,127007821783185),(644,75264635367604908268863694),(654,75263602025646816876478609),(658,1558296054712582170),(659,1558295504352788506),(661,12765628834200420999194),(678,3357573164031870754841),(683,1540278906819895321),(684,1585333594590093344),(687,117112015798416),(691,13825851550),(693,23623073872),(695,23623073824),(697,23622975520),(702,114363102470279),(703,129208120270962),(704,15705358563),(705,15436898419),(706,15705333875),(713,1544765462204956694),(717,1504253408134668358),(722,16174686377),(731,1657386792527913033),(736,9150670557278186627245),(738,72846451592406730972766406),(745,136905372598441),(746,1085481323140030609),(747,1121515068699639977),(750,105563317084184),(755,103371201177208933120139334),(765,1630361895557636173),(766,1639371844329504812),(771,1099010266178748588),(773,9187460451637516640371),(777,1657386792527921232),(778,1657386792527921200),(779,1657386792527724592),(799,134705409843314),(802,136904365981810),(810,132506923368636),(811,9003096596441435095246),(812,16712114290),(813,136905641074802),(814,136905640812658),(815,16443416690),(816,16443154546),(820,120959702368437),(824,206716307144808),(827,206716307046456),(829,66526628151328),(834,616567892599378012461369319538),(836,199018785882147),(847,86871082803233),(848,416),(849,66528037625912),(850,193522167316512),(852,7583948832),(853,35738154893343),(854,86446092128594904578514970),(856,1035945575932575878),(859,14315123789751604543522),(860,2312442301262406305528384630046738),(863,15089887040847405711394),(864,3449143),(865,1085497266461343889),(867,3547451),(877,132506923270320),(881,3514655),(882,17594266632214),(883,14499591230488700059682),(885,14794739135668052885538),(888,136903694680178),(894,1072108970797933207916078432278),(896,1080977172481056822),(897,1121528264047395029),(899,1099010266178748593),(900,8670987648569691291822),(902,2892087),(905,120410416431258),(907,3547447),(908,136904768463029),(909,3383611),(910,3416379),(912,32989308665882),(914,247606446115877198397983440924),(921,3547457),(922,3219787),(923,8523382168583599734931),(925,3285353),(929,3318109),(935,1080944184179867760),(937,927841588460568607),(939,14362001441),(940,6491138615640113003696900110884896),(942,3514703),(950,517946946456313882),(952,3514711),(954,3383643),(957,3514715),(964,1116972981198831736),(971,10551929453568162258970),(974,75264635322574959376261330),(975,12987588797364873723936),(976,1116992773347090489),(977,9150449853955188408377),(980,47833453879327),(981,127007486189713),(983,16175161561),(984,3416427),(985,193521630437408),(987,104576326593708772664172570),(990,8892398117600668303566),(993,3948067152569081397327),(996,1053962173465280650),(997,1121530463808970968),(998,120409946275954),(1000,3416435),(1001,1121528264315601077),(1011,14362820694),(1014,8117544783514048987250),(1015,11806208973589243494429),(1016,30790016974870),(1018,1121530461929537689),(1019,132506923376816),(1022,128107534688406),(1024,8121122872),(1026,72542633438249964670287902),(1029,118211392749703),(1051,7505070978810781734718419558088734),(1073,986372986628210710),(1076,136903493386397),(1089,579425458704447166655320440862),(1092,420),(1094,819735405792378934),(1098,428),(1100,927840490828922958),(1101,1121499673657581682),(1110,11584848044704326213661),(1114,105563317084191),(1116,916146359274931756155043266610),(1117,1499200),(1143,33853944681719847509622818),(1177,8043744286519219970071),(1179,32438948806682),(1183,517972787932512298),(1188,102266325909558),(1199,136351186878518),(1201,1540278906014588953),(1204,986407080079966322),(1205,1639370194860736556),(1207,1504264403250921542),(1208,56630687948822),(1209,196819561537571),(1210,14564360401),(1211,13893189833),(1215,8634112159971199967296),(1216,10551947470165694996502),(1217,708176663915671796788658446358),(1221,8338874179505261527154),(1223,14564384921),(1224,8855419042361449373723),(1229,8486484160886587252763),(1230,105563720646689),(1231,655392),(1238,120410684850290),(1241,12765561280205473407007),(1244,8121024568),(1245,7584055375),(1246,1058466873409683663),(1247,32039412254177977467813894),(1249,1085496717242679497),(1250,118211393175687),(1254,116562259992721),(1255,3547423),(1257,8120827936),(1258,50032946708506),(1268,11437526296992653131814),(1269,103371644007166290231484498),(1274,132506923630800),(1275,188030649032774),(1276,1121523864993988761),(1277,136903291977842),(1278,132506923581642),(1281,9150404801458388541468),(1284,517946396431958042),(1285,34759827362673827502284825),(1287,35738154827808),(1288,35738087718941),(1289,284753715308100463677694885914),(1291,136903896244412),(1293,864771402066083904),(1296,1017933926738837618),(1297,15839494205),(1299,3383607),(1300,1121498023584948377),(1302,134155184021661),(1306,120410953392282),(1307,1540278906819895327),(1313,1121530462063755417),(1315,136904365719666),(1322,1044962122311000233),(1323,136904768684146),(1324,1540347076876361759),(1326,16174686353),(1329,1053963273782313099),(1332,120410818887794),(1333,13208413754460270542886),(1334,111829918476942290041921591),(1336,8633787858466026315806),(1337,8080619765770252140577),(1340,1085495067773821104),(1342,132505111175335),(1343,105555331112985),(1344,8634112156672665083962),(1345,1855545174051389472),(1350,127007553347719),(1351,3449203),(1354,120410953375944),(1355,5050894460773731803735194545209366),(1359,11437499272096421175334),(1361,7084369466306188484638),(1363,9150639008432972570679),(1364,114363102060679),(1367,132505379938511),(1369,129207314800838),(1370,1085497266394235024),(1371,132506654916777),(1373,132506923581610),(1375,1121528813870399654),(1376,9187564043223227007144),(1378,134156593750236),(1383,14832853192),(1384,120410617757896),(1386,1751932143837470730),(1389,15839494325),(1390,11585073225236054728730),(1392,11806208971389213605905),(1396,1630431714076123171),(1401,136903694032953),(1402,28723126303),(1403,711652309847171095),(1404,9150449851754554531870),(1405,9150670557827942711496),(1406,972895730905194646),(1408,3449191),(1412,14832836808),(1413,9150666030035837517881),(1415,1085485721589465289),(1422,26296202859679909463449626),(1423,1117024662808625184),(1424,9187577558973267247304),(1427,136903963025522),(1429,977398780709625990),(1430,409860003831472150),(1433,986407080079573106),(1434,1040455773166624934),(1437,8855301933380122583070),(1439,118211594494102),(1440,120410953302216),(1446,120958427046002),(1447,1080977170870444062),(1448,1540287703248683087),(1449,481935743771099215),(1451,1053963273782313166),(1452,127008761233447),(1453,7505387883296789250697935456788507),(1456,1049465171377447046),(1457,1121528813870252208),(1458,753696),(1459,8486322015906839584791),(1460,1121523315976626377),(1461,968391028410359922),(1463,1121523315976560841),(1464,963872578529910807),(1466,1040449725517127830),(1471,1080966170586767418),(1476,16711885015),(1477,1558357077675171922),(1478,360305564456271894),(1479,1657386792527921231),(1483,13577348635934797389872),(1484,972895731240812751),(1486,6641625099887354978334),(1487,53199119357155449502834823),(1489,30225285546889652440727562),(1491,1085496717980590253),(1492,1121523315976298665),(1494,174),(1495,1585329197416046624),(1497,136904768413877),(1498,72542633438249964938723358),(1500,13893156939),(1501,11812552870),(1503,9187527987483609186358),(1505,187),(1506,13208413754460270772294),(1507,837768498281513018),(1508,1121528264047395016),(1515,8634112154473641828406),(1516,86441553801713007995387935),(1517,810742502202261534),(1520,1121528812863643832),(1521,129207314882767),(1522,7600923335263932358715),(1523,8043645190834743615543),(1525,864790096045736000),(1526,8043618185727237677083),(1527,1121515066552057970),(1528,1085496718316134569),(1530,124259244089458),(1531,1040455772629491847),(1534,7302553858654636807934968194465862),(1536,11437373169657520209951),(1538,13208413748962376736809),(1539,129207314800794),(1541,16376365229),(1544,1585317101915709472),(1546,134156526633180),(1547,12322934004626561294410),(1548,132505581289679),(1550,129207784300717),(1552,9187564043225643262066),(1558,981886983817895994),(1562,1121523315305160857),(1565,132506923630768),(1566,8486470661086043594866),(1568,112443752355270242096283730),(1571,129207314800841),(1572,136905036890226),(1573,8486466158589753491595),(1575,968391028141899890),(1576,8523377665534265466995),(1581,118761685827607),(1583,1121517817612927090),(1584,16712114376),(1585,1666466560019808338),(1588,1085496717980942542),(1591,127008760971369),(1592,1121528813870317781),(1594,104576326557677776622018591),(1596,9150688560678224183411),(1598,1121528264315863240),(1600,136905037144264),(1601,8043753311868269699187),(1604,1117022464725647475),(1605,120960977158219),(1608,8043753311868605218931),(1610,113652309244507547402813512),(1613,1117025211356913779),(1614,1121528813870309490),(1617,14026743900),(1621,75263971190242110848024690),(1622,14832697501),(1624,8892141388778314014750),(1626,18438295717155610491609113),(1627,8523413693780991590574),(1629,124806650757288),(1631,132505044304017),(1636,1085494518957662409),(1639,927825093705998360),(1640,409868250168680467),(1644,517964540790104090),(1646,277330306866190676790396420130),(1647,111229698818183583326920775),(1648,1121523315238314134),(1649,19647221536770239666315286),(1650,9187564045974623625361),(1651,136903762043080),(1653,16711884953),(1654,1121528264315855048),(1655,1103511116020621519),(1657,136905372803284),(1664,129207381631133),(1667,136903225057464),(1670,990912325082046578),(1671,11437499272096421175318),(1675,1040449725315375251),(1679,284752505349182113926925770781),(1681,136904768422002),(1683,75264524642109965081100456),(1684,9187559539076192731305),(1685,136903627571381),(1686,413),(1688,1085495067438088337),(1689,986406526230118514),(1690,1049459124130234482),(1693,159),(1697,432),(1701,1932107468168159302),(1703,129207314800721),(1704,1058470171944280203),(1706,12765664862997775466522),(1710,1117005966950203423),(1712,74962293205220706565341299),(1713,1121530463808970936),(1714,136903694655641),(1716,1540340481685938263),(1718,8634067138824910782578),(1720,109412029908202684592807978),(1721,96768768655403),(1723,8523382169133892927602),(1726,292766964819165209),(1728,108203325485551235583762470),(1729,14765433011),(1731,136903963377845),(1732,1810464),(1734,35738154893344),(1735,9187500967539139477657),(1737,8117346603139205382289),(1738,981886983817609248),(1742,1085494517749383337),(1744,1085462078800461854),(1745,1080977172749303840),(1746,1693419987324641335),(1750,74960116241692341310070841),(1751,1121530463137374361),(1752,103915124400186),(1756,111829881506892948957519927),(1761,9187500967539676381337),(1763,105563720744993),(1766,98967926169768),(1767,856725236208822013031818412063),(1772,7084400999203316408384),(1779,8892389113697934983342),(1784,105563720712225),(1795,86871888109601),(1796,927847086958428193),(1797,120410617389210),(1798,1035933478015516705),(1799,7084261373319203307553),(1800,1117014218320576540),(1801,16644497528),(1806,20106845313730116569565395107298164752),(1807,183),(1808,7084401006901038776476),(1821,981890282486972449),(1822,1053947876525031457),(1826,193),(1831,105564860842038),(1833,1080983771161509969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3622018c13711cd 0xa7c45640eb832a 0x4b647e88e710ca 0x16146648a9516ad) (w 0x1394228841e827f 0x4fc3f3899f016e 0x140968b57091a 0x1b1c44a877101d6)) (q (w 0x6760098e1f1a86 0x4c075813f0009 0x12240d4809c8393 0x1e846d6825d1b3a) (w 0xd7c6c68a0f060e 0x132c26784250d2e 0x2d5c21d83cb09a2 0x387c0ce81c9048a))) (q (q (w 0x3ac009800502e2 0x24c408f88fc813b 0x372075c9551166 0x2a7c1b1836103e6) (w 0x2c2c17b80ef0356 0x1ca4455895111c6 0x47e44486c11a5a 0x6762248cdf0b35)) (q (w 0x7262c4858b171d 0x77e2c786a9023d 0x1aac1d8829f0095 0x249c44b841f11ae) (w 0x1b04696872903be 0x47e2c7811f1112 0x368a025c04b0355 0x27470f80eb023e)))) (q (q (q (w 0x14f42b7409d832a 0x2d5c52c87e681d7 0x1dc400280eb027e 0x1e2c45d88d3112a) (w 0x24040b680131a5a 0x1dc4083411f813a 0x41e0068757112a 0x47c08388bb0159)) (q (w 0x224c47489111202 0x1e2204ec58f013a 0xbd45fb80b90e6e 0xdc59a81d5196e) (w 0x8641a540ad91ce 0xc3414a8363020f 0x1e5c60081210032 0x1b1c05687e70266))) (q (q (w 0x350c14f86e30d82 0x387c47388951112 0x255445988fd12c2 0x2b60098585000a) (w 0x26e411e865119b9 0x267c07781ab1002 0x163c44788d10f46 0x7c1888070823f)) (q (w 0xff464a40718506 0x36b432687a7084a 0x326c34b86e7109a 0x18241af836306ca) (w 0xc5c18d888b038e 0x19a45fb82dc827f 0x18142e48dad079a 0x283c12e86270c52))))) (q (q (q (q (w 0x16142c78251027e 0x7c69687e3006e 0x15bc29e8bad016e 0x267c2328d2d0f16) (w 0x161403887e70162 0x1ccc70f811f1112 0x1430480ad1a86 0x1392038c09d0026)) (q (w 0x118413b83cf0922 0x2a0c2328477038e 0x1f8c3c5899f0ade 0x2b644a87711a5a) (w 0x47e06880570f2d 0x4fe44a86e311ce 0x13041d68a110159 0x1f8c0e385170a0a))) (q (q (w 0xc5c406899f1a5a 0x222c47183250256 0x4fc69688890162 0x11b43f38e1f0016) (w 0x4c2c2800500e2 0x142038c195013a 0x274028c99f08ca 0x1c445d807111a6)) (q (w 0x2b4039899c815b 0x4ca056c09d02e2 0x387c46982d916b2 0x11b43f38d430e2e) (w 0x27403888e9015a 0x7f2038c0130b0a 0x1ca408b83650532 0xb84313409d9a5a)))) (q (q (q (w 0x974257854f0f7a 0x24c44aa88b30736 0x1f9a056c09d10ca 0x1c400280ad0062) (w 0x239c47e817101c6 0x24c408d89311c26 0x5c407188b312aa 0xc670988e711fa)) (q (w 0x1b9429e81150289 0x119455440ad96ca 0x15e02b86e48163 0x4fe3f3811b81a2) (w 0x1e220efc09d11cd 0x382c686811500f6 0x2dd405c80370a9e 0x47c3f3407b895e))) (q (q (w 0x219444a807b0dc6 0x384c473803103be 0x1c40b880e311fa 0x7045104031800a) (w 0x153c6868a63037e 0x2b3c5ab407b895e 0x1d4c11283cc823f 0x14f46b680b70622)) (q (w 0xc40098e1f16ca 0x5c41ce800500e2 0x7a607981df9c3e 0xfd4192807b06dd) (w 0x2e469984fd022a 0xac18884af19c6 0x1f9c07c809680f7 0x1c400281e900f6)))))) (q (q (q (q (q (w 0x4c0ef8e1f0062 0x1e8c04c407b832a 0x7a670f803103bf 0xac0f5c3110131) (w 0x18143308dac83f3 0x21210fc6990d2e 0x87c1af8399047e 0x14f418d831704a2)) (q (w 0x119444588e1101a 0x2640e380c9019e 0x15c4cf80f90ade 0x1e2c3f181f90fce) (w 0x7a40168d2d0e52 0xc40b88013073a 0x140388e1f00f6 0x1a5c32f83cc805b))) (q (q (w 0x2c40e0408586be 0x2e408a8d17171a 0x15bc38682f28163 0x514276853d03aa) (w 0x2dd405c80b11a6a 0x26c01584af0622 0xeb450840b1806e 0x3434282884d0982)) (q (w 0x14f44068a8d111a 0x2d94095831708ca 0x238c696832513a6 0xdc46888dd1116) (w 0x1c403d8e1f005a 0x1f9c08d8031000a 0xc470f807b0162 0xb60ca800500e2)))) (q (q (q (w 0x89408f40319176 0x174372407b873a 0x33406381fa80bb 0x1ec0b6405d80ba) (w 0x5c425780671022 0x4dc3f340b19202 0x2c648088d30162 0x1e2c29e84510ad5)) (q (w 0x2eb207cc7a91a5a 0x3e46b68d0d07da 0x234c4ce8dc71202 0xc4058800d0eae) (w 0x14009807102e2 0x14f45ab40f9805a 0x123407c890d1376 0x2c40068757146e))) (q (q (w 0x1c448088950ee2 0xc44698013000a 0x2e405640b1805a 0x4fc1f784af09fa) (w 0xb401888d300e2 0x74a056c0050162 0x1784534865f0bea 0x3d420d85750a0a)) (q (w 0x29cc2a781350a62 0x98c3d8890b000a 0x22543b88a37091a 0x234c006875700e6) (w 0x2c40568dc7133a 0x4c038802d0062 0x2341d5400582e2 0x373c476402d807e))))) (q (q (q (q (w 0x387c468403191e2 0x235c5f681d080e3 0x1ec40388e1f11b6 0x31a444a82630ef6) (w 0x23630480050b06 0x2b62c183971ac1 0xd941dd40b1800a 0x382c08a82a281eb)) (q (w 0x2b1434c84cf06be 0x3d4426854f0302 0x2aec10b89490162 0x142c185ff1ac2) (w 0x19c70e40b1811a 0x7f41b380f5046e 0x1ca44268a11022e 0x235c6a186c71a5a))) (q (q (w 0x3d644588e711ba 0x9c418d83470731 0x1a4c1af85f50d56 0xa8414d864d0d2e) (w 0x2d5c246863d0c6e 0x23845eb80f50a9e 0x237c46e88e71116 0x222454780711c3e)) (q (w 0x1824002808d0162 0x51c16e838680e3 0x1b6c55a81f70a5a 0x1ebc2ff84bf0152) (w 0x23f406f825e811b 0x9e405940b180e2 0x5c4046825d04e6 0x844038803905ca)))) (q (q (q (w 0x17fc2f68c691ac2 0x92046c0050b06 0x2342a78ac50c9a 0x2aec63482170162) (w 0x9603880050b06 0x6d442c885b00a9 0x2b74504809d17ca 0x22543bd81190062)) (q (w 0x1c92018cd430d8e 0x35c460287f1046e 0x2a0411180ef0356 0x23f447b87a311ea) (w 0x23c4479888f11da 0x2c04696872905ca 0x1413187b11112 0x742018c03102a2))) (q (q (w 0x15644a877b024a 0x227c4a0821d1295 0x34b439482e500aa 0x15614f88890d82) (w 0xc402a810d1249 0x15613187b105ca 0x23617281df11f9 0x7640e780c70585)) (q (w 0x338c1b0836303ae 0x280c0d589e90aee 0x217442f884710b6 0x34b439482e5025a) (w 0x350c36388890d82 0x256a058c09d053e 0x36340d58aa70aee 0x18ec326869706be))))))) (q (q (q (q (q (q (w 0x1ca45ab848d0c7a 0x2ce4448a8f1a5a 0x2cc2a780b110a9 0x154046829f013a) (w 0x1c401282630f62 0x1492012c609000a 0x1564788119185a 0x154038c25700dd)) (q (w 0x234412f87290eea 0x358455d88fd015a 0x160c4fe842f0836 0x21a02ac025000a) (w 0x1712043c54306ca 0x2bec1e68cad08ae 0x1ebc4fe842f1906 0x1f9a046c5830bfe))) (q (q (w 0x21c426808d048e 0x2aec10b88e711b6 0x160c4fe842f0836 0x21c432408d815a) (w 0x1c6c394825f1296 0x2bea056c11906a2 0x60427c83cb08ae 0x149c05c853d091a)) (q (w 0x1b8c3bd817b1366 0x284c1a887e70e3e 0x106c55d8217024a 0x160c4fe85ff0f5e) (w 0x1c44a540b1853e 0x23414f80ad0162 0x85c20d842f00aa 0x160c6b08abb13fa)))) (q (q (q (w 0x3ba02ac025000a 0x23443d1806180c2 0x2d02038c8fd1c3e 0x3344129408d961e) (w 0x2cb400b82c90bc2 0x106c19d845e815b 0x27543d880ad0163 0x2584092857704c6)) (q (w 0x1824002894b12b6 0x37e23289d28167 0x1ec4056841b08be 0x23845eb826313aa) (w 0x2cc70f88db17da 0x1540128609000a 0x35cc5d640ad80e2 0x53c05940f59412))) (q (q (w 0x1c40568055004a 0x45c7088536815b 0x1dc5fe40b3822a 0x118c3d28751079e) (w 0x32402182d50376 0x1f9c05986e5019e 0x112c304841b011a 0x2c0445989550a2e)) (q (w 0x288c6c640779112 0x239c09681cd0a9e 0x178470982190bea 0x1b1c3d880770592) (w 0x350c1318b01151e 0x256c4b085771112 0x182400289551166 0x23670f88e080ef))))) (q (q (q (q (w 0x3e608a8a351831 0x22b40cb82a101ad 0x1a4c56d8c7881af 0x17d406b884d0a9e) (w 0x2f5c16485e10436 0x1b9405c80171c3e 0x34b439484e101f2 0x35e3448d430d8e)) (q (w 0x13941e2893f07bd 0x1d2424685490432 0xd6429a877f0d6e 0x145c08a8117047e) (w 0x36c2f240f98a7a 0xe641b188ef0d6e 0xc6c06780c901f2 0x71c04c8057062e))) (q (q (w 0x1f9c4cf856f088a 0x112c304868901ae 0x1dc469687e30f16 0x7ac058808d112a) (w 0x1dc00282630f62 0x9402a8071015a 0x1562468b5a804b 0x25a038c02501e5)) (q (w 0x1de0128bad072e 0x2364a580a51261 0x264411f81c90d6d 0x2822052c1710292) (w 0x740f980a51ae6 0xd841b181d50366 0x6ac4f4825d19c6 0x2eb404680ef0622)))) (q (q (q (w 0x9403b82e5053e 0x1b0469687c50e52 0x32408040779112 0x1041b1804c811b) (w 0x239c504876d018e 0x260c09280171c3e 0x1b8c0b888b31296 0xc0414740a5912a)) (q (w 0x24dc29f86350c66 0x10c02089b30a4e 0x22543bd8d2d0fc6 0x10aa056c8891602) (w 0x1b466886cb0e6a 0x5c04680ad0756 0x16d459689d50256 0x222c46d8bed11c6))) (q (q (w 0x1469688df11ba 0x8fc4a086b680db 0x7cc07a808d824a 0xd8c0ea81b3003a) (w 0x27a412e8ce306c2 0xa7c07783110356 0x1ca40528e1f00da 0x112c44486c11a5a)) (q (w 0x32422089be803b 0x1b600b8cd918ea 0x177c012801d00ed 0x44c473401d80e2) (w 0x25544988bad072e 0x1c64b288fd1166 0x2cc10b8a0912bd 0x1c4384842f0be6)))))) (q (q (q (q (q (w 0x368a038c58311fa 0x353c30940a5804a 0x17d469687c5015b 0x16d4052842f0bda) (w 0x1c42c188f911ea 0x2960028025003a 0x387c47182f70439 0x1ca449688ab12a2)) (q (w 0x2c644486c11a5a 0x2534451811311bd 0x1aa409140b39252 0x1c40588bad072e) (w 0x140528025003a 0xf3c4fb87e68163 0x311c55989c515a2 0x10bc01b80a30e9e))) (q (q (w 0x160c1cb8708819f 0x237c0988a0881af 0x36c2da80ac81b7 0x17d410b80cf01ae) (w 0x2c421785ed0be6 0x34b444a87c50ee2 0x740388583014a 0x234200ec005004a)) (q (w 0x387c03b801d0062 0xeac57082948063 0x31c50482190436 0x260c4738125019a) (w 0x2554459894b12c2 0x1b8c696872902e2 0xcf44714071912a 0x33441d540779616)))) (q (q (q (w 0x1f24231803b0836 0x2f1403a83cf0896 0x237c44588db17ae 0x4ac4448b0111c2) (w 0x387c005807100ee 0x7469680310896 0x1dc1098025000a 0x112c70f800b00e2)) (q (w 0xc6012801d0062 0x30140e7836303b5 0x238c2bb8ce31b1a 0x24b44ac895d1616) (w 0x98c3d888891602 0x29a038c005175a 0x17ec13082650042 0x2ebc1078bc5039e))) (q (q (w 0x2f5c6c0855908de 0x1e2c47088d711ba 0x16d44b987b11a5a 0x2cc10988891602) (w 0x387c6d18b1f00e2 0x14012801d04c6 0x18e43268c148043 0x15dc14f854f00e3)) (q (w 0x256c4b088e7025a 0x350c3638889151e 0x3bc188804a80ef 0x253445188df053e) (w 0x1b04696872912b2 0x202c3f3404b9112 0x1d3c6718c010172 0x28c58582f711c6))))) (q (q (q (q (w 0x28e01b88890d82 0x2f14014c3cf0051 0x2224580804b17ae 0x1dc0518213000a) (w 0x740108e1f0016 0x2e0188005004a 0xb2200ec23f0d6d 0xb8c1a085e30886)) (q (w 0xd8c35f87c10fbe 0x864448a8f06c2 0x9610c82410bc5 0x840ff81f30299) (w 0xc62bb8d8d07b6 0xb2400b804303dd 0xa841a183410dca 0x1afc0e287df05c6))) (q (q (w 0x2224547836106c6 0x2aec12b86da8087 0x21441398dd88097 0x45421881170152) (w 0x85c025835f0546 0x160c6b08abb0b82 0x12e002800b11d2 0xc7a03bce1f06e5)) (q (w 0xd1411c86e5009e 0x8042f08271008e 0x13e16288891602 0x23bc21f84490cf5) (w 0x1dc07b804f0486 0x23a44838893058a 0x80413187b11222 0x2c48488891602)))) (q (q (q (w 0x322c218404f800a 0x10c203bc127022a 0xefa051c1150a6e 0x2d9429e80a3072e) (w 0x1ec42f08bad0836 0x296485897f04c6 0x23a411d807706a9 0x194414d82ba80ef)) (q (w 0x14f42fd807711de 0x80402780a516ca 0x224c025897f1216 0x1824484891111d2) (w 0x350c36388891602 0x1400582630f62 0x29e1398bea809f 0x1c84044829b0731))) (q (q (w 0x16ec33b40898dca 0x194404581ef038a 0x1b9415d863d002e 0x11c1a282390682) (w 0x241c44985e104e2 0x34b43f1890911d2 0x98c3d88889151e 0x2d92023c90b12fe)) (q (w 0xd7c02385f5054a 0x45c2a78850808f 0x23a41aa80770862 0x15242608c8880ef) (w 0x14f44748125022e 0x5c15082528117 0x22c37282a30e42 0x17ec2fe87bf0e86)))))))) (q (q (q (q (q (q (q (w 0x2942fa807716ca 0x182448888e9008e 0x98c3d88d430d8e 0x242c002897f009e) (w 0x1182023c00b0096 0x244424b83cf01be 0x12e48088891602 0x13e08a8c070861)) (q (w 0x1c144d9853f0525 0x126c134841b120a 0xf3c53581f308be 0x119423a847b08c2) (w 0x16dc5cb8613047a 0x1de2da88e9120e 0x241421887b7126d 0x17bc20d842f042e))) (q (q (w 0x22543bd88e90bda 0x1dc02782548117 0x2404025808b0bea 0x244448685830d52) (w 0x1dec69687c51212 0x11c4448b01112a 0x28a025c00b000a 0x21442a78e0b00aa)) (q (w 0x23a408a8431022e 0x98c3d88889151e 0x1de354890080ab 0xaec12d864d0e0d) (w 0x23a410b8341175a 0x2ee4093408b86be 0x28c04582548147 0x75424b83cf00ee)))) (q (q (q (w 0x242448685b50b32 0x242c02a88891602 0x2444023804b12fe 0x2642005c0050016) (w 0x387c10a40478712 0x23f4479804711e2 0x11e002800b11ea 0x27a2025ce1f17d9)) (q (w 0xd0c066808d03ae 0x6ac671823d06c2 0x49444f80ef0622 0x22243608d2d0e52) (w 0x4944a589430096 0x1602023c005008e 0x12e015809b04be 0x512045c0d119c5))) (q (q (w 0x5e4431408d9b12 0x11c08a808d0fce 0x1fdc3e640478016 0x1a6431f8de6811b) (w 0x13ea051c5ff158a 0xf344c787fd14f2 0x9743f3882f189e 0x234407787970182)) (q (w 0x22543718bad072e 0x1a8a052c6e50172 0x29447c8e1f0f46 0x23d447e80470016) (w 0x2fd460c40a5800a 0x17fc0de40ad8b02 0x24c44678d5d03a2 0x210c5b588950ef6))))) (q (q (q (q (w 0x3443f3894b0a9a 0x239c04e88650c12 0x2dac60c8e1f0dca 0x1534421809d10ca) (w 0x1b9406887e71296 0xa52058ce1f11ce 0xe6c034826504c2 0x18c15c83488167)) (q (w 0x33e3728d430322 0x208c4988b6b06b5 0x2c44b280b3019e 0x33443288430fce) (w 0x2742a687b101a2 0x387c47382630dca 0x2c4aa88b31296 0x2bea058c0a5008e))) (q (q (w 0x197c0de40d78816 0x97c562839d0ea6 0x2da06dc1710bfe 0x14ac46b40b78622) (w 0x123405b88db11c2 0x30f406d85811316 0x1dec6968729005e 0x2de37288950172)) (q (w 0x1a44ea855901f5 0x237444588d707ae 0x1f9c499879716ce 0x34b43c58171016e) (w 0x225437180170ee2 0x140058e1f0dca 0x1ebc17583cc816f 0x2b6056802307c6)))) (q (q (q (w 0x27d206dc063044d 0x44206bc5ff01ae 0x15bc3528c4b07fa 0x117c23080d7087a) (w 0x222c06d880d0906 0x24cc3cb80c911ba 0x5c05b80ad0fce 0x1ca43c586e30172)) (q (w 0x387c69688950dca 0x2de00580050c12 0x22ac4a88167128d 0x249c1c440d78d52) (w 0x387c06b892d1252 0x2c405b800b000a 0xeaa06bc047014a 0x1d3c063803b01b6))) (q (q (w 0x22ac4a888e3027a 0xd6a01dc0170896 0x206c060883b189e 0xa3206fc0b911be) (w 0x4ac06f8bc50aea 0x202c1e783e30076 0x2c0469687290046 0x2c37280b91112)) (q (w 0x35c05280b1016e 0x8e02380051c3e 0x1f9c3cb818f11c5 0x2c405b800b0046) (w 0x22543718047014a 0x2bea011c0051c3e 0x288201dc5ff1386 0xdc25780f1037e)))))) (q (q (q (q (q (w 0x1a8c47c40a5855e 0x1e8c06887e70096 0x1447e88f511a2 0x12bc13f40b18016) (w 0x21943f3884316d6 0x239c04e80d10182 0x130c0d740b78172 0x107c4f580690ab2)) (q (w 0x87a06bc56f02e2 0xe641af80850baa 0xc6c06b849b11c2 0x119429e8445062e) (w 0x20344cf856f0132 0x32446e888b01b6 0x1e2c02587e70f2e 0x225437180170ee2))) (q (q (w 0x34b439480b1016e 0x8c70f80470dca 0x9fa025c0050016 0xd7c07e85e90362) (w 0x6ac2c08acf15a2 0x34cc5998b3f013e 0x216257802b0136 0x2d9c46e838911c5)) (q (w 0x12c04287e70f2e 0x8c0b880b1016e 0x2e469687290016 0x387c37288950dc6) (w 0xb82011c047000a 0x2cfc01d8acf02a6 0x54c076403b895e 0xee05c803b0fce)))) (q (q (q (w 0x2b12023c3770fcd 0x9e4361404b8cbe 0x263c57e83cc810b 0x2c60988796813f) (w 0x387c0568b7111a5 0x24140b48b2d0172 0x14005802311d2 0x241c0058388815b)) (q (w 0x2b448689091222 0x29a056c023000a 0x382c2a780a3048a 0x45c4288199011a) (w 0xea046c8e9022a 0x2343728bad072e 0x2b40058023000a 0xec01181888077))) (q (q (w 0x1ac40ab8a1a8077 0x10bc01b84a919de 0x27340b9408d980e 0x10bc24d808d155e) (w 0x2c01d808d82e2 0xee05680050046 0x5142468b510fcd 0x45c428854f1c16)) (q (w 0x1dc448488e9022a 0xe5c04d40a3912a 0x1f9c3cb8e4e814f 0x2b40518bad014e) (w 0x225437185810016 0x28e00280230076 0xeda052c0a50135 0x2943f3805701a2))))) (q (q (q (q (w 0x2c05680a31202 0x8c01d80050b02 0x17dc22286128017 0xee0ca800a8047) (w 0x1d5c051c17712e1 0xbfc05d40a5801a 0x120c1a68628814f 0x16cc2da820b175a)) (q (w 0x123c053854106d6 0x1ea451b83cf07aa 0x387c46980d100fa 0x1dc43bd80a51c12) (w 0x34b444a88890fc6 0x1448489050862 0xec4888171133a 0x1f6005800d0eae))) (q (q (w 0x24043ab80a31211 0x2c01d8005001a 0x120c2a78c148147 0x19c432684611566) (w 0x371c47481330b2a 0x24440b8899d1212 0x387c469800d0eae 0xf3c01d80050016)) (q (w 0x16c011890a814b 0x13142a7836b137a 0x32fc48685b50606 0xf5451b848d014a) (w 0x1f8c3b886c1079e 0x22243d4878b0f8a 0x24246e38d2d112a 0x1d5c4888171133a)))) (q (q (q (w 0x387c469807d001a 0xec002800b0146 0xd7c68386548017 0x9741ed8a0f060e) (w 0x2c2e389f51876 0x29f412c82888047 0xcec01dc24d16c6 0x2c0118585157e)) (q (w 0x9e45d98d2680b7 0x9345b1842d1582 0x13fc638407d8b8e 0x171c03e81f702fe) (w 0x2c011858500b6 0x2ac58487ec8047 0x9345b1803b0412 0xee2e38d2314ae))) (q (q (w 0x295c01d855f12e9 0x8c005805b8b8e 0x1974103868080fb 0x2d8c216825d1582) (w 0x2c01185c7049a 0x1c59540a380fa 0x27ec1028187041a 0x132c2e386811816)) (q (w 0x196c61084ff09a6 0x8c03e80a303ee 0x1f604a80078016 0x24b445589510359) (w 0x12204ace531322 0x2e442a88350a7a 0x2742a680350eda 0x11bc4768149165a))))))) (q (q (q (q (q (q (w 0xd67298171012a 0x1f401a8e1f0e01 0x11bc04a4035800e 0x2eb41cb80930e02) (w 0x1c01a858f1ca6 0x2542a68cce806b 0x387c00f8da31ca6 0xd4003800b0a0e)) (q (w 0x34470f801e8093 0xd402487e701ca 0x12621c81c8806b 0xec201ac035133d) (w 0x2dfc476407d84ca 0x141c0f8883e812b 0x28e1bd802f088e 0x141c1af81611069))) (q (q (w 0x11c01784470296 0x25409280a308de 0x251a023c7011ca6 0x250449288db0226) (w 0x11c4cf4095913e 0x1f2051ce1f008f 0xd4051407d861a 0x1eea003c00b000e)) (q (w 0x178406c823b15aa 0xb243d88c1100d2 0x34b421082630f16 0xd64768a8111ee) (w 0xc410080210111 0x98c2bb8b010f62 0x249c44b892b1112 0x28e005866d1252)))) (q (q (q (w 0x111a052c5770085 0x160c63440a7817a 0xd8c3ac80908157 0xf1c1cd8a0906c2) (w 0x22ac4a888e30406 0x22243608d2d0e52 0x49405586a90016 0xd8c02082c28123)) (q (w 0x2b7450480c706c2 0x24b444b88d700fa 0x49400b8091124e 0x1b1c6968729165a) (w 0x1f9a048c0ab1a86 0x24404a40ad81ce 0x387c00380ab1b46 0x14f42ff81e28123))) (q (q (w 0x11c048800b16ca 0x11e70f800b0122 0xd6304803511e1 0x1f7c17185870645) (w 0xa7c56e805d06c2 0x28c114806915d2 0x2cb40ba80b90fce 0x1dec371866d024a)) (q (w 0x1b1c4448a8f112a 0x2c13187b11a86 0x20e2034c0350c12 0x127428380c7011e) (w 0x123446d84e10a12 0x1f9c24c810e811f 0x19342628767011e 0x9445c863d00ba))))) (q (q (q (q (w 0xe6c14f8577039e 0x250449288db128a 0xd40348943113e 0x1ec44448a8f0d82) (w 0x2ca01ac00b04c6 0xd8c1e880498092 0x1dec1148ae915ba 0x4946a186c7112a)) (q (w 0x17659680170172 0x24ac03e80a515b9 0x249c496889711ae 0x5d43f3805d1252) (w 0x34b4394866d024a 0x1b1c44a877b0dc6 0xd46d180951a86 0x1c00582630f62))) (q (q (w 0x32aa01ac0471c3e 0x29a02ec581005e 0x160402e8b650a7a 0x1c0058047006a) (w 0x2e2428140079c3e 0x12fa01ac4af0cb2 0x11ca023c5ff19ca 0xf3202ec68717c2)) (q (w 0xd7c50b81f702b6 0x2e2402e83071b1a 0x19c407856700bb 0x2ad2034c17111da) (w 0x940e6408f8bfe 0x2074012c5770062 0x201c1cd825d011e 0x19c406881b1032)))) (q (q (q (w 0x22245478b010c12 0x19c5c480be80cf 0x1a45d6866d00ba 0x5c40be88f480bb) (w 0xc4579859680cf 0x7c4708bd707ae 0xc2c33688df11ba 0x11c09b88891602)) (q (w 0x1a6304813b04f2 0x23e0b8817d1251 0x19c04780691759 0x98c3d8805d0fce) (w 0x2c0038e1f0046 0x7542468a968047 0x33842d784f50172 0x368a02ec5cd07d2))) (q (q (w 0x56471040678046 0x128c26f86030d06 0x32043318a17146a 0x2da4034cacf079a) (w 0x12345c4879c811f 0x15d431c863d0c9a 0x23e5c4808e8123 0xa7c0488b6919d9)) (q (w 0x2440478889151e 0x222454783c9053e 0x1c0118e1f00ce 0x6c3f340958016) (w 0x2543f3809701a2 0x318a00dc0231c3e 0x316a04acb21091a 0xe6c3a7810507d6)))))) (q (q (q (q (q (w 0x222436089510102 0x1ac0248d430d8e 0xc3c2d9800e8103 0x6e44518a9f0b32) (w 0x222458086c10366 0x2e2404080688147 0x2062ef800b1aa2 0xba2024c06b0091)) (q (w 0x25644a8895d004a 0x19b45d680810092 0x1ec44448a8f1602 0x96005858304c6) (w 0xce46c68cb51069 0x361c44c8d29060e 0x21542a78d011712 0x15dc0384049813a))) (q (q (w 0x21542a780491256 0xa7c05180251252 0x8c04b8067013a 0x387c0038889151e) (w 0x6c056800b0036 0x6e0118e1f02e2 0x35da012c4b11119 0x25a42cf86850cb6)) (q (w 0x2e2404d84af1666 0x2c00d8e1f000e 0x1ec11289ac8093 0x5c41ce814100b6) (w 0x2c00d80071c3e 0x213418381fc80b7 0x25a033c54f18be 0x1243f3805b0236)))) (q (q (q (w 0x72a024ce1f000e 0x19c3228a47096a 0x34b4394802b11a2 0x1f9c4b880ed0b02) (w 0xae46f88d70056 0xbd40fa81b301fd 0x16e14f8d0f023a 0x236a033cce70505)) (q (w 0x196c3fa406b8126 0x2062a781a080f7 0x1272049c3071801 0x105431e8639098a) (w 0xb2c391876506da 0x86c31c82b90006 0x28242bb8239036a 0x2224547876d053e))) (q (q (w 0x31c44a86e30f2e 0x132001c6e5019a 0x31c0da80410472 0x5e00b876d1412) (w 0x2acc1e684a907f5 0xd7c1514041988e 0x263c0f6809e809b 0x220204bc3cd07c6)) (q (w 0x18e204dc8750d52 0x2c8443e864d14e2 0x2224547860b0506 0x291c2458644813b) (w 0x28e1108bac813f 0x2eb2052cba71759 0x2ea45d640a78dfa 0x2b660e8bac8157))))) (q (q (q (q (w 0x2eb2059ca551759 0x4bc5d640b7973a 0x2f60618bac8177 0x2eb203fc07f1759) (w 0x2145d640c397e2 0x35e0068756810b 0x3662e68c610d05 0x15fa004ccbb0011)) (q (w 0x220206dc5751b72 0x21f41728af90d46 0x37e722800b110a 0x75c1b1837f0389) (w 0xd2c1a882bd03b2 0x289c38d82ad153e 0x97c422872900de 0x21443c899d010e))) (q (q (w 0x21c443d886702a6 0x2a2037c29f0bfe 0x1ca408a825f00be 0x1bc6348d2d1412) (w 0x27f42f7841b042e 0x21f4442886f0b06 0x39140058af910e2 0x17e06f85ff05ca)) (q (w 0x26740cc8cb10345 0x12c2ff88711c0e 0x34b4394825f00b2 0x21c444280df00be) (w 0x12e69d8e450016 0x2b144fa853d1945 0x20044dc864d0b66 0x2e24381809680bf)))) (q (q (q (w 0x300406089031062 0x69a037c29f1a1e 0x2e448188310a0e 0x24144c08bd90a9a) (w 0x273c474806f011a 0x12c7228d430e2e 0x1be722890d00ee 0x216722804f0f2d)) (q (w 0x2b46958d2917d5 0x1bc40f280e0810f 0x21448180870b06 0x39146a189cf10e2) (w 0x1bc18380770096 0x1be722890d10e2 0x196211806517dd 0x282411c82c50641))) (q (q (w 0x4cc02781f5077e 0xb9467580651a1e 0x241c44988e90cda 0x12c6a187171c8a) (w 0x25c4704404f81a2 0x29fc6e380d1009e 0x242403780d7116a 0x182a027ce4510e2)) (q (w 0x2e2438183cd188e 0x30040ec802c80df 0x23d447c81910f2e 0x350c38b89cf10de) (w 0x28a42eb402d8366 0x4245dd886917b6 0x2bdc59d81a919d6 0x343c60088450172))))))))) (q (q (q (q (q (q (q (q (w 0x754016829f0fde 0xf6c1af825d0336 0x34b43948e451b1a 0xb62258d430e2e) (w 0x34408a8c0701c9 0x273c43780858f2e 0x21e172803d1a86 0x21617280850079)) (q (w 0x11942c8849b0bcd 0xb8c4b585730c2a 0x1bac35f87db0f82 0x40c5418a0f06c6) (w 0x219c43d887d1102 0xc24043829f010a 0x1bc01e802d061a 0x177c1728583015a))) (q (q (w 0x1f4438e804f0cda 0x1f143c58e4504c6 0x1dc46a189cf1a5a 0x382016c04b112a) (w 0x216696878b01d6 0x36341af8d890295 0xa601487a8810f 0x1bc40148ceb104d)) (q (w 0xf40438307061e 0x13c172802d010a 0x6c43740298096 0x6a043ce45005b) (w 0x1aa443a408d9c8a 0xa4046809a812f 0xd401740a9809e 0x60c04d402f81c2)))) (q (q (q (w 0xa4054802f007a 0x52a014c04b05ca 0x2f6a017c53d06be 0x38ea01ac1090a3a) (w 0x116c08a8a73089a 0x33ac01a80b90022 0xd605680d7030a 0x85c2fa80e90c2d)) (q (w 0x305c20d85f30bda 0x65401a8875169e 0x267406b804f0b06 0x1c746e383dd1be2) (w 0x1d7469687c504c6 0xa4706820b112a 0x19201ac04b1c8a 0x371c01a804f99d6))) (q (q (w 0x12c72280291be2 0x2e245e440299a76 0x161c31c40358c16 0x9bc2ee40658b1a) (w 0x295c6918ceb060e 0x34ec43840a981ae 0x38669d886e81bf 0x1e5c00c81b30039)) (q (w 0x8fc00b401d8266 0x8f41b080cd0d6e 0x19435583db19c6 0x39e14f8889151e) (w 0x35c43880d112e1 0x12c119802881d3 0x1ec679868681d7 0x8c43740ed99d6))))) (q (q (q (q (w 0x1322011ce4511d2 0x16946e6835f0cca 0x320410b87f70696 0x350c36385ff1576) (w 0x12c011829f0b06 0x11a011c02901d6 0x3914011899d14ba 0xa463480290096)) (q (w 0x8e69d858301d6 0x8c02581410051 0x1c2188796808f 0x63401c81c3007a) (w 0x273c02382e51c8a 0x8c69d80eb1a86 0x2f6a023c04b0052 0x29669d8357014a))) (q (q (w 0x189407686011b1d 0x2942ba85970b66 0x297469d819500fe 0xf5c4448b0101d2) (w 0x38344ce8df11c12 0x8c69d804701ae 0x3ac02580291c8a 0x4c69d81648047)) (q (w 0xa672282e50046 0xd840f981b301b9 0x36341ed8a9f06c6 0x2a3c0328d430e2e) (w 0x112023c29f1112 0x1bd417c86e706c6 0x16fc328819b03ba 0x1c7438b80d30196)))) (q (q (q (w 0x350c3f889b91002 0x11614f8e4504c6 0x2a8c01480d70b1e 0x21bc44082e5110a) (w 0x4c43d886710e2 0xa669d8e450046 0xb944428aa300bd 0xa472280230026)) (q (w 0x34ec0f040299a76 0xa40118e450026 0x21442a78a2c8027 0xb94047803d1a3e) (w 0x199472288e90046 0x10cc41840298026 0x2c74195803d0182 0x4c17280290862))) (q (q (w 0xa672288e9053e 0x2f8c01e80151061 0x1aa4480829119d6 0x2fac01483070456) (w 0xb9472280ab015a 0x382a00ac0230026 0x347c58e8851022a 0x18f4048848d007a)) (q (w 0x8c00982e5016a 0x15d472288e9053e 0x10c400b832a8053 0x23a414f85df0052) (w 0x2f8c03b40179c8a 0x2d431c864d0d06 0x3914474829f0026 0x167c64840298aea)))))) (q (q (q (q (q (w 0x141c52189f90cc6 0x12c2a688308097 0x5ac01e404b920a 0xc1c01489050096) (w 0x21c44868015002e 0x3914009802311d2 0x1b8c058401585ca 0x359200bcaf5011a)) (q (w 0x5c00a402999d6 0x8c047804b807a 0x17e1728e450026 0x17c03fc04710dd) (w 0x17e01180150b1e 0x4c72282910035 0x34407240918046 0x24604882e5007a))) (q (q (w 0x542c7805f00fe 0xa4413405f8046 0xf400b807f97b6 0x8c05680ab011e) (w 0x5e1728e450026 0xc3c00b809100fd 0x8c05580ad00be 0x1a200bc0150026)) (q (w 0x4c7228b8900ba 0x320202ec5750046 0x12a02fc5cd0c06 0x12e00b805d05ca) (w 0x32ea02ec58f008d 0x33ac61a868700be 0xc1c18788270052 0x8c025886f00ba)))) (q (q (q (w 0x12e00b80150026 0x198c60584cd0f39 0x1765c48c51079a 0x17e67580d90d0d) (w 0x1a602580910029 0x10cc413830f008d 0xc3c007407f8b1e 0x173c03c83ef008e)) (q (w 0x17465d400f8b1e 0x1e2007c07f001e 0x2e2c2f8405d9ad2 0x180c0518385054a) (w 0x209c014805d1976 0x1dc43bd81630aae 0x12543eb87d50d8e 0xa7c007803d01b6))) (q (q (w 0x12c034886f10f2 0x4c0118015002e 0x199422e400f85ca 0x17fc06189f51582) (w 0x4c00785c70072 0x2f6a007cd3b0046 0x37c40148beb032a 0x391469d80ab015a)) (q (w 0x5600780230026 0x20402f8d011b85 0x28c18240178052 0x1dc402e8cbb0c06) (w 0x5c71d80db0faa 0x37c46e3802902aa 0x391469d83dd133a 0x3c06b80230026))))) (q (q (q (q (w 0x67c0138a2c801f 0x5200bc6650052 0xb4474400f801e 0x39141ee80159c8a) (w 0x391469d83dc804f 0x391402488e88053 0x12e7228048805b 0x8c00783a90025)) (q (w 0x2c0b2400f85ca 0x352009c2e51c8a 0x362403840238796 0x1764448a8f14e2) (w 0xfc40088b8909e9 0x8c5cc40119016 0x12c402940699712 0x44034800f091a))) (q (q (w 0x14e01b8013001e 0x17e405383091745 0x106c16485e1042e 0x1e5c08a803f0e26) (w 0x23e4437807d01a2 0x23cc54088f711d2 0x273c69687291c8a 0x3c35087b11a86)) (q (w 0xfe1728053007a 0x341c1838c011009 0x1e66a187170902 0xc1c2308b6102bd) (w 0x1fe172803d1802 0x15f403f805d10f9 0x391401183cd00f2 0x4c0078d430e2e)))) (q (q (q (w 0xa7c1728053007a 0x15dc1714023807e 0x48402d83090fb2 0x3443cb8c01047e) (w 0xa7c6a18717139e 0xa01fc889151e 0x2424485897f00aa 0x6c001c00f1c8a)) (q (w 0x8c0138e450136 0xf424a8a368047 0x22543b882e5006a 0x8c009886f11e2) (w 0x251409283c0806b 0xa7c03288a701ce 0x2f9a029c889151e 0x363459081250a0e))) (q (q (w 0x18e4021864d0112 0xa7c032866d0aee 0x1ca403e8889151e 0x33420840559a5a) (w 0x260450480cf018e 0x391402a89431336 0xa7c0328d43139e 0x1f40298889151e)) (q (w 0x1560078d2d0e52 0x1a2444f851f1411 0x14c02a81b5036e 0x2a3c696872900fa) (w 0x3c35087b11112 0xc41d0876c80a7 0x25644ae82e91322 0x19435087b11156))))))) (q (q (q (q (q (q (w 0x3c4448a8f053e 0x112c305805280ab 0x14e336800300aa 0x640d9803f1289) (w 0x14c01e813317b2 0x1c5c4e782e50006 0xfe336800f1a86 0x141c057830f104d)) (q (w 0x219c41b803d013a 0xfc438888110f2 0x8c00982e51c8a 0x2a3c01a829f00ca) (w 0xa01ac00f1112 0x9c722809b000e 0x1c2011c023006a 0xa7c6dc8e3b0102))) (q (q (w 0x38f470680290aee 0x2a3c722802301ae 0x8e69d800f1112 0x37a00ec01d0079) (w 0x39140118027800a 0x48400c805a806b 0x6609980d10f2e 0x2dbc033803d01be)) (q (w 0x1c5c4e7858f05ca 0x1ecc480403f9a86 0x2434696878b007e 0x23a40118585006a) (w 0x9a01ac00f1c8a 0xc1c02f40279c8a 0x1c5c4388df11802 0xa7c69d80d71a86)))) (q (q (q (w 0x39144748035004e 0x1407040278046 0x5201ac0231c8a 0x2da469d802300ce) (w 0xd4011800f0b0a 0x113467688f0807f 0x21bc00a80d116de 0xf4011800f0b0a)) (q (w 0xd401f8d3b05ca 0x1469d8af8802b 0x163c02382e51c8a 0xfe5b48066806b) (w 0x23443a840d1101 0x3c2c28d2d007e 0x8c0138015006a 0x6402f8826807f))) (q (q (w 0x273c172803f007a 0xc3c1838d430e2e 0x5401a858f008e 0x5669d8023004e) (w 0x2be443380451101 0xb94722800501c6 0x35c01380230b1e 0x54014829f00ca)) (q (w 0x31f2002c889151e 0x371c0028b6f195a 0x5401185851c8a 0x4e47074035801e) (w 0x2f6c05b8d93173e 0x20400b83e7032a 0x371c34f81851c76 0x67419440179be2))))) (q (q (q (q (w 0x3554263812912de 0x2ba42108b530196 0x5c24a8a6d089a 0x1470480ab0416) (w 0x8c2c28e450066 0x34b43e280d7004e 0x1ec444a877b0eba 0xa414f80650d42)) (q (w 0x3c4448a8f002a 0x382002cd3b006a 0x1f4a00ace450016 0xb94523809f05a2) (w 0x20ba00bc005001e 0x36346be830700be 0xf2011ce4511d2 0x52c1488c5f0126))) (q (q (w 0x45d1402785ca 0x8d416086b90bc6 0x312430380270bea 0x223c016802306be) (w 0x350c38b88f711e6 0x1ca403e86a10f62 0x196472288e91a5a 0x5400b85810aea)) (q (w 0x384002800f11f2 0x173405440018052 0x16d41734023995a 0x34ec438887d110a) (w 0x2202013ce450016 0x9c005802d9a76 0x2c06f40279c8a 0x34ec00940359c8a)))) (q (q (q (w 0x1eac6568c148027 0x116400864d007f 0x26ec029c53d1829 0x200432680451c12) (w 0x371c4ce80e315f2 0x4c0138d3b05ca 0xb4722800b001e 0x1ab2009ce450016)) (q (w 0x21443d5811700ce 0x273c3cf8077007e 0xb946968d430f16 0x140008e450cb2) (w 0x4c00780170b02 0x16041728050804f 0x12c016c00f002e 0x4c00780170b02))) (q (q (w 0xbc5da4027804e 0x1ec282402f8326 0x1fbc0418307104e 0x1ca432c803f108a) (w 0xbc04b8d3b1a5a 0x39140138d3b10e2 0x3c00b85810002 0x2202000c013000a)) (q (w 0x3914486804b005a 0x16040008d3b1102 0x6009800f002e 0x16841c283830011) (w 0x2c9a004cd231136 0x24198832f0046 0x26746f8803f1b5e 0x34ec000800d1b8e)))))) (q (q (q (q (q (w 0x160400286591c8a 0x60078013002e 0x2002c0510091 0x34c432b400980c2) (w 0x369441b8a5d0b66 0x2406b899d00b2 0x19342bb863d091a 0x2be443f888310fa)) (q (w 0x2a3c69687e305ca 0x221400780011112 0xa7c01a8e450016 0x31bc6d24009802a) (w 0x75469687e30b0a 0x3c6a1871713d2 0xa7c722800b110a 0x34ec00a80350012))) (q (q (w 0x2be404c88848013 0xd4722800b05ca 0xf3c55b40139a76 0x38ec3e184551c1a) (w 0x18a423281f71ada 0x38245ed89b90b66 0x16452e8073169a 0x2be44428dc7133a)) (q (w 0x4c69d803301ae 0x2c01c800f05ca 0x2600480011c8a 0x174c5e38db105f9) (w 0x267c5b284650a7a 0x4e00080090072 0x23a4172800510dd 0xf2002cd3b1c8a)))) (q (q (q (w 0xacc5c482b900ae 0x18c21f84790a8a 0x203c6ca899f16ca 0x21c22584f100e6) (w 0x23cc44782e51502 0x3914474800f11ee 0x1ec4009884f0002 0x4e43780090d42)) (q (w 0xb3c6c18d2b18bd 0x4a00aca47013e 0xb942c080151a76 0x160028009001e) (w 0xc009cd3b0385 0x400280090072 0x75c01880e68007 0x1c5c54f80470366))) (q (q (w 0x19435087b11a86 0x5e4448a8f053e 0x13c41b185070039 0x20f400d839b141e) (w 0xb9472288a70206 0x350c3638717139e 0x2224547829f00ca 0x5c186830f0612)) (q (w 0x19b400280391b42 0x3c00086090012 0x8e08381cc803b 0x350c36385770086) (w 0x2a3c14f80651602 0x13c2013c30d1112 0xf400d85070896 0xb94722883b0032))))) (q (q (q (q (w 0xc3c6a18717139e 0x1401c8da1002e 0x430480090cda 0x1cec0f340198006) (w 0x9c17181b30fb6 0xc3400e80190aee 0x18246d080170612 0x2a3c580866d0072)) (q (w 0xa7c00480011112 0x8a001c003000a 0x350c36385770042 0x19435087b11602) (w 0xc344448a8f053e 0x5469d8002802f 0x2400782e50b02 0x2a7c1838d628007))) (q (q (w 0x16a456081d50cca 0x171c01c85850156 0x119405e803a8033 0xf200ec609133e) (w 0x368400e808b193a 0x646918d3b060e 0xb9472280030b8e 0x1c5c3368039001e)) (q (w 0x2400080051a86 0x3142c989628007 0x352c41c4005905e 0x1400c8a0b0e2a) (w 0xcc42008b89007a 0x1f2c6b18409060e 0xf3c56086650e32 0x16a42d380b303aa)))) (q (q (q (w 0xe400782e50b0a 0x1600080090b8e 0x86413882430695 0xb8c10087db0dd6) (w 0xaec484897f058e 0x350c36388931216 0x222454780651602 0x7601480028033)) (q (w 0x7414f8c010025 0xc06b8d430e2e 0x4e00080090072 0x34ec0da80171c19) (w 0x4c00c83a30696 0x350c363801d053e 0x19b400086091c8a 0xc00780330012))) (q (q (w 0xb3c62f8d828027 0x16040098a47013e 0x34004800f05ca 0x2a4002800d8006) (w 0x24001800d0b8e 0x21b2000c0011c8a 0x391400580011c3e 0x45402640039a76)) (q (w 0x20340858c07142e 0x17cc2fa8217045e 0x16471842f0bda 0x1b94037806d0079) (w 0x1f140028bed11b6 0x21b457a8d2d0ef6 0x391446988d11116 0x160c001844b0002)))))))) (q (q (q (w 0x1669d8e1f0bbe 0xdc008802500d1 0x57c30682068013 0x2c041e78b610b2e) (w 0x5bc406400d9112 0x1182007c4811a0e 0x25dc20d85e1001a 0x3c2be86a10f62)) (q (w 0x234c3818009079a 0x238400f88e31c8a 0x1400088df17ae 0x7ec3ef40098006) (w 0x32429f84271882 0x22245478b65092a 0x25427b400d965a 0x2e4006803d0c16))) (q (w 0x2446d8075165a 0x7c44588d10cda 0x22543bd8bd711c2 0xc4448a8f11be) (w 0x34ec000886d000a 0x59c3e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1523767),(1,2031802),(2,8855473097106816655392),(3,65894058092349045755609119),(5,136352328269855),(10,1121520564512931954),(13,62266764097610463937036319),(15,119309226369078),(21,41376886865294350178043729655995219999),(29,75264524642100070147293298),(32,581901339779394358797111902322),(36,69823067006096590573404191),(39,1121525510368862322),(41,134156526633053),(53,539806541374907995384617287712),(66,136903626997792),(80,16616972701029779374058731787887255574),(93,1121528813870243985),(95,136905372663886),(161,1058472920723611680),(174,64684246675877801239207990),(197,981884784794320927),(210,12214255646),(281,136905372819663),(321,127008090284239),(328,136904701567183),(468,1121525515335155826),(496,442401),(592,963870386419859479),(632,75264524574545525981036622),(704,15705358563),(706,15705333875),(812,16712114290),(1458,753696),(1463,1121523315976560841),(1503,9187527987483609186358),(1505,187),(1653,16711884953),(1654,1121528264315855048),(1681,136904768422002),(1693,159),(1807,183),(1826,193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2404126 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x236c0c5804f02b9 0x21b446880850082 0x400280150b02 0x1669d8e1f0006) (w 0x50c2c28b6f19d9 0x400f828300d6 0x142c780030896 0x14c5b240099c3e)) (q (w 0x1400483a90cb2 0xf82001ce1f0006 0xf8400140058002 0x8cc00540038002) (w 0x40018e4510da 0x2c0d240099a76 0x3e00f80be801b 0x54722800b0002))) (q (q (w 0x3914001844b0016 0x40d280090b02 0x112c007800c8013 0x360008e450006) (w 0xc1c41684a10141 0xec6918ceb08ca 0x2344469844b09e2 0x2efc00688dd1116)) (q (w 0xa4405d858f0c12 0x3914000886d0016 0x387c69d80090006 0x21b2001c00107c2) (w 0x472288d30036 0xaa004ce1f0006 0x21b400580070092 0xc0008e4511a6)))) (q (w 0x1469d80091c3e 0x1786 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3895,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z985 18),(R u34 Z1802 34),Z2783⟩,⟨⟨Z405,Z3977,Z405,Z405⟩,Z1225,Z2044,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z594,Z4067,Z594,Z594⟩,(R u95 Z1379 95),Z2253,Z3525⟩,⟨(R u95 Z762 95),(R u126 Z1542 126),(R (R Z2537 u97 97) u114 114),Z3745⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1053,Z1866,Z2904⟩,⟨⟨(R u65 Z450 65),Z3998,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1254,Z2089,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,Z1420,(R Z2297 u61 61),Z3596⟩,⟨(R u48 Z796 48),Z1617,Z2624,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3937,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1089 18),(R u34 Z1910 34),Z2947⟩,⟨⟨Z518,(R Z4023 u23 23),Z518,Z518⟩,(R u18 Z1293 18),Z2117,Z3333⟩,⟨⟨Z660,Z4125,Z660,Z660⟩,Z1452,(R u48 Z2331 48),Z3641⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1669 1) 34),Z2670,Z3817⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z3957,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,Z1197,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u126 Z2998 126)⟩,⟨⟨Z545,Z4045,Z545,Z545⟩,(R u82 Z1334 82),Z2170,Z3463⟩,⟨⟨Z716,Z4160,Z716,Z716⟩,Z1501,(R u63 Z2398 63),Z3691⟩,⟨Z952,Z1770,(R (R Z2721 u55 55) u61 61),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1007 82),(R u98 Z1827 98),Z2859⟩,⟨⟨(R u1 Z420 1),(R Z3982 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1229,(R (R Z2059 u102 102) u112 112),(R Z3123 u128 128)⟩,⟨⟨Z612,Z4073,Z612,Z612⟩,Z1395,Z2265,Z3559⟩,⟨Z780,(R u127 (R u95 Z1583 95) 127),(R u34 (R u18 Z2557 18) 34),Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3921,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,Z1874,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z486,Z4008,Z486,Z486⟩,Z1268,Z2096,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z638,Z4108,Z638,Z638⟩,Z1429,Z2307,Z3614⟩,⟨Z814,(R Z1627 u31 31),(R (R Z2642 u119 119) u123 123),Z3797⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3942,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z525,(R Z4029 u23 23),Z525,Z525⟩,(R u18 Z1305 18),(R u34 Z2135 34),Z3341⟩,⟨⟨Z667,Z4130,Z667,Z667⟩,(R Z1468 u31 31),(R Z2354 u62 62),Z3651⟩,⟨(R u82 Z902 82),(R u34 (R Z1729 u2 2) 34),Z2679,Z3829⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3962,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1203 u23 23),Z2014,(R u126 Z3010 126)⟩,⟨⟨Z551,Z4050,Z551,Z551⟩,Z1344,(R (R Z2195 u44 44) u59 59),Z3489⟩,⟨Z720,Z1514,(R u48 Z2450 48),Z3716⟩,⟨Z963,Z1780,Z2732,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3903,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1011 82),(R u98 Z1837 98),Z2878⟩,⟨⟨(R u1 Z426 1),Z3986,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1234,Z2067,(R u126 Z3223 126)⟩,⟨⟨Z616,Z4077,Z616,Z616⟩,Z1401,(R Z2272 u112 112),Z3575⟩,⟨Z785,(R u127 (R u95 Z1592 95) 127),Z2597,Z3762⟩⟩,⟨⟨⟨Z172,Z3925,Z172,Z172⟩,Z1074,Z1893,Z2921⟩,⟨⟨Z497,Z4012,Z497,Z497⟩,Z1280,Z2103,Z3318⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,Z1436,(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨(R Z828 u112 112),(R Z1631 u31 31),(R (R Z2646 u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3946,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),(R u7 Z1965 7),Z2969⟩,⟨⟨Z531,Z4034,Z531,Z531⟩,(R u82 Z1319 82),(R u98 Z2152 98),Z3424⟩,⟨⟨Z671,Z4145,Z671,Z671⟩,(R (R Z1473 u31 31) u61 61),(R u126 Z2374 126),Z3665⟩,⟨(R u82 Z910 82),Z1751,Z2690,Z3835⟩⟩,⟨⟨⟨Z392,Z3966,Z392,Z392⟩,Z1214,(R u48 Z2020 48),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,(R (R Z1364 u31 31) u59 59),Z2205,Z3496⟩,⟨Z724,Z1532,(R u48 Z2459 48),Z3722⟩,⟨Z970,Z1790,(R (R Z2750 u119 119) u125 125),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z1850,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z443 65),Z3994,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1241,Z2080,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,Z1411,Z2281,Z3582⟩,⟨(R u48 Z790 48),(R u127 (R u95 Z1598 95) 127),(R (R Z2616 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3930,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1081 18),(R (R Z1900 u97 97) u102 102),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z512,(R Z4018 u23 23),Z512,Z512⟩,Z1286,(R Z2112 u97 97),Z3324⟩,⟨⟨Z653,Z4119,Z653,Z653⟩,Z1440,(R Z2327 u125 125),Z3633⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1658 u128 128),Z2655,Z3809⟩⟩,⟨⟨⟨Z276,Z3951,Z276,Z276⟩,(R u95 Z1160 95),(R (R Z2005 u111 111) u119 119),(R u126 Z2992 126)⟩,⟨⟨Z539,Z4039,Z539,Z539⟩,(R u82 Z1328 82),(R u98 Z2160 98),Z3447⟩,⟨⟨Z703,Z4154,Z703,Z703⟩,(R u95 Z1485 95),(R u63 (R u48 Z2390 48) 63),Z3683⟩,⟨Z937,Z1764,(R Z2696 u114 114),Z3842⟩⟩,⟨⟨⟨(R Z401 u71 71),Z3971,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1218,(R u48 Z2029 48),Z3111⟩,⟨⟨Z571,Z4061,Z571,Z571⟩,Z1369,(R Z2220 u123 123),Z3505⟩,⟨(R u7 Z735 7),(R u126 Z1536 126),Z2511,Z3737⟩,⟨(R u18 Z974 18),(R Z1795 u97 97),Z2757,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3896,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R u34 Z1811 34),(R u126 Z2788 126)⟩,⟨⟨Z406,Z3978,Z406,Z406⟩,Z1226,Z2047,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z600,Z4068,Z600,Z600⟩,(R u95 Z1384 95),Z2257,Z3546⟩,⟨(R (R Z772 u71 71) u111 111),(R u126 Z1545 126),(R (R Z2538 u97 97) u114 114),Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3916,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1057,Z1867,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4005,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1260,Z2091,(R u63 Z3269 63)⟩,⟨⟨Z633,Z4103,Z633,Z633⟩,Z1424,(R Z2299 u61 61),Z3598⟩,⟨(R u48 Z797 48),Z1618,Z2630,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3938,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1094 18),(R u34 Z1911 34),Z2948⟩,⟨⟨Z519,(R Z4024 u23 23),Z519,Z519⟩,(R u18 Z1297 18),(R u34 Z2122 34),Z3335⟩,⟨⟨Z663,Z4127,Z663,Z663⟩,Z1453,(R u48 Z2333 48),Z3642⟩,⟨(R u18 Z891 18),(R u34 Z1719 34),Z2671,Z3823⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3958,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1199,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u126 Z3003 126)⟩,⟨⟨Z546,Z4046,Z546,Z546⟩,Z1337,Z2185,Z3465⟩,⟨⟨Z717,Z4162,Z717,Z717⟩,Z1502,(R u63 Z2399 63),Z3697⟩,⟨Z953,Z1777,(R (R Z2722 u55 55) u61 61),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3900 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),(R u98 Z1828 98),Z2871⟩,⟨⟨(R u1 Z421 1),Z3983,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1230,(R (R Z2063 u102 102) u112 112),(R u126 Z3220 126)⟩,⟨⟨Z613,Z4074,Z613,Z613⟩,Z1398,Z2269,Z3564⟩,⟨(R u48 Z781 48),(R u127 (R u95 Z1586 95) 127),(R u34 (R u18 Z2560 18) 34),Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3922 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,Z1875,(R Z2911 u128 128)⟩,⟨⟨Z489,Z4009,Z489,Z489⟩,Z1271,Z2097,(R u63 Z3273 63)⟩,⟨⟨Z639,Z4109,Z639,Z639⟩,Z1430,Z2309,Z3615⟩,⟨Z817,(R Z1628 u31 31),(R Z2643 u119 119),Z3799⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3943 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1113 82),Z1958,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z528,(R Z4030 u23 23),Z528,Z528⟩,(R u18 Z1306 18),(R u98 Z2145 98),Z3384⟩,⟨⟨Z668,Z4131,Z668,Z668⟩,(R (R Z1469 u31 31) u61 61),(R u126 Z2361 126),Z3654⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),Z2680,Z3830⟩⟩,⟨⟨⟨(R u7 Z318 7),(R Z3963 u23 23),(R u7 Z318 7),(R u7 Z318 7)⟩,(R Z1205 u23 23),(R u48 Z2016 48),(R Z3015 u114 114)⟩,⟨⟨Z554,Z4051,Z554,Z554⟩,Z1349,(R Z2196 u59 59),Z3491⟩,⟨Z721,(R Z1525 u62 62),(R u48 (R Z2456 u44 44) 48),Z3718⟩,⟨Z964,Z1781,Z2736,Z3864⟩⟩⟩,⟨⟨⟨⟨Z88,Z3904,Z88,Z88⟩,(R u82 Z1012 82),(R u98 Z1839 98),(R Z2880 u55 55)⟩,⟨⟨(R u65 Z437 65),Z3987,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2070,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z617,Z4079,Z617,Z617⟩,Z1403,(R Z2274 u112 112),Z3577⟩,⟨(R u48 Z786 48),(R u127 (R u95 Z1594 95) 127),Z2598,Z3763⟩⟩,⟨⟨⟨Z184,Z3926,Z184,Z184⟩,Z1075,Z1894,Z2922⟩,⟨⟨Z498,Z4013,Z498,Z498⟩,Z1282,Z2106,Z3319⟩,⟨⟨Z650,Z4114,Z650,Z650⟩,Z1437,(R Z2324 u111 111),Z3619⟩,⟨(R u18 (R u1 Z833 1) 18),(R u95 Z1633 95),Z2647,Z3805⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3947,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),(R u7 Z1971 7),Z2981⟩,⟨⟨Z532,Z4035,Z532,Z532⟩,(R u82 Z1322 82),(R u98 Z2154 98),Z3432⟩,⟨⟨Z695,Z4147,Z695,Z695⟩,(R u95 Z1474 95),(R (R Z2377 u102 102) u112 112),Z3670⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1752,Z2691,Z3837⟩⟩,⟨⟨⟨Z398,Z3967,Z398,Z398⟩,Z1215,Z2021,(R Z3093 u59 59)⟩,⟨⟨Z559,Z4057,Z559,Z559⟩,(R (R Z1366 u31 31) u59 59),Z2211,Z3498⟩,⟨Z725,(R u126 Z1533 126),(R u48 (R Z2460 u44 44) 48),Z3724⟩,⟨(R u18 Z971 18),Z1791,(R (R Z2752 u119 119) u125 125),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3912,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1043,Z1852,Z2897⟩,⟨⟨(R u65 Z446 65),Z3995,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1242,Z2083,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z628,Z4093,Z628,Z628⟩,Z1412,Z2283,Z3589⟩,⟨(R u48 Z792 48),(R u127 (R u95 Z1599 95) 127),(R (R Z2619 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨Z194,Z3934,Z194,Z194⟩,(R u18 Z1083 18),(R (R Z1901 u97 97) u102 102),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z513,(R Z4019 u23 23),Z513,Z513⟩,Z1287,(R Z2114 u97 97),Z3325⟩,⟨⟨Z654,Z4120,Z654,Z654⟩,Z1441,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1663 1) 34),Z2656,Z3810⟩⟩,⟨⟨⟨Z281,Z3953,Z281,Z281⟩,(R (R Z1178 u71 71) u119 119),(R (R Z2006 u71 71) u111 111),Z2994⟩,⟨⟨Z542,Z4040,Z542,Z542⟩,(R u82 Z1329 82),(R u98 Z2161 98),Z3456⟩,⟨⟨Z704,Z4156,Z704,Z704⟩,(R u95 Z1487 95),(R u63 (R u48 Z2392 48) 63),Z3684⟩,⟨(R Z938 u23 23),Z1765,(R Z2697 u114 114),Z3847⟩⟩,⟨⟨⟨(R Z402 u71 71),Z3973,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1222,(R u48 Z2031 48),Z3112⟩,⟨⟨(R Z588 u44 44),Z4062,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1370,(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨(R Z747 u31 31),(R u126 Z1539 126),Z2512,Z3739⟩,⟨(R u18 Z981 18),(R Z1796 u97 97),(R Z2778 u62 62),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3897,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R Z1824 u44 44),(R u126 Z2794 126)⟩,⟨⟨(R u1 Z411 1),Z3979,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,Z2056,(R Z3121 u123 123)⟩,⟨⟨Z605,Z4069,Z605,Z605⟩,(R Z1391 u123 123),Z2258,Z3547⟩,⟨Z777,(R u126 Z1546 126),(R (R Z2539 u97 97) u114 114),Z3747⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1059,Z1868,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,Z1265,Z2093,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z634,Z4104,Z634,Z634⟩,Z1427,(R Z2300 u61 61),Z3602⟩,⟨Z805,Z1620,Z2636,Z3793⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3940,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z522,(R Z4026 u23 23),Z522,Z522⟩,(R u18 Z1299 18),(R u34 Z2125 34),Z3337⟩,⟨⟨Z664,Z4128,Z664,Z664⟩,Z1455,(R u48 Z2342 48),Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1720 34),Z2673,Z3826⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3959,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1200,Z2011,(R u126 Z3004 126)⟩,⟨⟨Z547,Z4047,Z547,Z547⟩,Z1341,(R (R Z2191 u44 44) u59 59),Z3467⟩,⟨⟨Z718,Z4163,Z718,Z718⟩,Z1503,(R u63 Z2401 63),Z3703⟩,⟨Z961,Z1778,(R (R Z2724 u55 55) u61 61),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3901,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),(R u98 Z1829 98),Z2872⟩,⟨⟨(R u1 Z423 1),Z3984,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1232,Z2064,(R u126 Z3221 126)⟩,⟨⟨Z614,Z4075,Z614,Z614⟩,Z1399,(R Z2270 u112 112),Z3572⟩,⟨Z783,(R u127 (R u95 Z1588 95) 127),(R u34 (R u18 Z2561 18) 34),Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3923,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1070,Z1877,Z2912⟩,⟨⟨Z491,Z4010,Z491,Z491⟩,Z1274,Z2100,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z645,Z4110,Z645,Z645⟩,Z1432,Z2311,Z3616⟩,⟨Z820,(R Z1629 u31 31),(R Z2644 u123 123),Z3800⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3944,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1115 82),Z1959,Z2965⟩,⟨⟨Z529,(R Z4031 u23 23),Z529,Z529⟩,Z1311,(R u98 Z2148 98),Z3385⟩,⟨⟨Z669,Z4141,Z669,Z669⟩,(R (R Z1470 u31 31) u61 61),Z2362,Z3661⟩,⟨(R u82 Z906 82),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z2681,Z3831⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u23 23),Z3964,(R (R u7 Z323 7) u23 23),(R (R u7 Z323 7) u23 23)⟩,Z1211,Z2017,Z3071⟩,⟨⟨Z556,Z4053,Z556,Z556⟩,(R Z1362 u31 31),Z2198,Z3493⟩,⟨Z722,(R Z1526 u62 62),(R u48 (R Z2457 u44 44) 48),Z3719⟩,⟨Z967,Z1782,(R (R Z2747 u119 119) u125 125),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1021,(R u98 Z1840 98),(R Z2881 u55 55)⟩,⟨⟨(R u65 Z440 65),Z3988,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1236,Z2076,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,Z1404,(R Z2275 u112 112),Z3578⟩,⟨(R u48 Z787 48),(R u127 (R u95 Z1595 95) 127),Z2604,Z3764⟩⟩,⟨⟨⟨Z185,Z3928,Z185,Z185⟩,Z1076,Z1898,Z2932⟩,⟨⟨(R Z509 u66 66),Z4014,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1283,Z2109,Z3321⟩,⟨⟨Z651,Z4116,Z651,Z651⟩,Z1438,(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨(R u18 (R u1 Z836 1) 18),(R u95 Z1634 95),Z2652,Z3806⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3949,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1126,(R Z1979 u55 55),(R Z2990 u62 62)⟩,⟨⟨Z533,Z4036,Z533,Z533⟩,(R u82 Z1323 82),(R u98 Z2157 98),Z3437⟩,⟨⟨Z701,Z4149,Z701,Z701⟩,(R u95 Z1476 95),(R u63 (R u48 Z2385 48) 63),Z3680⟩,⟨Z917,Z1754,Z2692,Z3840⟩⟩,⟨⟨⟨Z399,Z3969,Z399,Z399⟩,Z1216,(R u48 Z2025 48),(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z564,Z4059,Z564,Z564⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3500⟩,⟨(R u7 Z726 7),Z1534,Z2488,Z3733⟩,⟨(R u18 Z972 18),Z1792,Z2753,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3913,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1044 u23 23),Z1854,Z2898⟩,⟨⟨(R u65 Z447 65),Z3996,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1247,Z2086,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z630,Z4095,Z630,Z630⟩,Z1413,Z2285,Z3591⟩,⟨(R u48 Z793 48),(R u95 Z1600 95),(R (R Z2620 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3935,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u18 Z1087 18),(R (R Z1903 u97 97) u102 102),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z516,(R Z4020 u23 23),Z516,Z516⟩,Z1288,(R Z2115 u97 97),Z3327⟩,⟨⟨Z657,Z4121,Z657,Z657⟩,Z1442,Z2329,Z3637⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1666 1) 34),Z2664,Z3813⟩⟩,⟨⟨⟨Z287,Z3955,Z287,Z287⟩,Z1182,(R (R Z2007 u71 71) u119 119),Z2995⟩,⟨⟨Z543,Z4042,Z543,Z543⟩,(R u82 Z1331 82),(R u98 Z2163 98),Z3460⟩,⟨⟨Z705,Z4158,Z705,Z705⟩,(R Z1498 u125 125),(R u63 Z2394 63),Z3686⟩,⟨(R Z940 u23 23),Z1768,(R Z2699 u114 114),Z3848⟩⟩,⟨⟨⟨(R Z403 u71 71),Z3975,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1223,Z2034,Z3113⟩,⟨⟨(R Z590 u44 44),Z4063,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u95 Z1372 95),(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨(R u95 Z753 95),Z1540,Z2513,Z3741⟩,⟨(R u18 Z982 18),Z1799,(R Z2779 u62 62),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),(R u98 Z1826 98),(R (R Z2802 u102 102) u114 114)⟩,⟨⟨(R u1 Z417 1),(R Z3981 u23 23),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1228,(R (R Z2058 u102 102) u112 112),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z611,Z4071,Z611,Z611⟩,Z1394,Z2259,Z3553⟩,⟨Z778,Z1547,(R u34 (R u18 Z2551 18) 34),Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3919,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,Z1872,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z469,Z4007,Z469,Z469⟩,Z1267,Z2094,(R u63 Z3271 63)⟩,⟨⟨Z637,Z4106,Z637,Z637⟩,Z1428,(R Z2302 u61 61),Z3613⟩,⟨Z808,Z1623,(R (R Z2641 u119 119) u123 123),Z3794⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3941,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z524,(R Z4028 u23 23),Z524,Z524⟩,(R u18 Z1303 18),(R u34 Z2134 34),Z3339⟩,⟨⟨Z665,Z4129,Z665,Z665⟩,Z1464,(R u48 Z2344 48),Z3649⟩,⟨(R u82 Z901 82),(R u34 Z1723 34),Z2678,Z3828⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3961,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1202,(R u48 Z2013 48),Z3007⟩,⟨⟨Z548,Z4048,Z548,Z548⟩,Z1343,(R (R Z2193 u44 44) u59 59),Z3488⟩,⟨⟨Z719,Z4165,Z719,Z719⟩,Z1506,(R u63 Z2402 63),Z3706⟩,⟨Z962,Z1779,(R (R Z2726 u55 55) u61 61),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1010 82),(R u98 Z1836 98),Z2875⟩,⟨⟨(R u1 Z424 1),Z3985,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1233,Z2065,(R u126 Z3222 126)⟩,⟨⟨Z615,Z4076,Z615,Z615⟩,Z1400,(R Z2271 u112 112),Z3574⟩,⟨(R u48 Z784 48),(R u127 (R u95 Z1589 95) 127),Z2594,Z3761⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3924,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1072,Z1892,Z2920⟩,⟨⟨Z492,Z4011,Z492,Z492⟩,Z1277,Z2102,Z3317⟩,⟨⟨Z646,Z4111,Z646,Z646⟩,Z1433,Z2320,Z3617⟩,⟨(R Z827 u112 112),(R Z1630 u31 31),(R (R Z2645 u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3945,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),(R u7 Z1962 7),Z2968⟩,⟨⟨Z530,(R Z4032 u23 23),Z530,Z530⟩,(R u82 Z1316 82),(R u98 Z2151 98),Z3422⟩,⟨⟨Z670,Z4143,Z670,Z670⟩,(R (R Z1471 u31 31) u61 61),(R u126 Z2365 126),Z3663⟩,⟨(R u82 Z907 82),Z1746,Z2682,Z3833⟩⟩,⟨⟨⟨(R u7 Z362 7),Z3965,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1212,(R u48 Z2019 48),Z3086⟩,⟨⟨Z557,Z4054,Z557,Z557⟩,(R (R Z1363 u31 31) u59 59),Z2200,Z3495⟩,⟨Z723,(R u126 Z1530 126),(R u48 (R Z2458 u44 44) 48),Z3721⟩,⟨Z969,Z1789,(R (R Z2748 u119 119) u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,(R u98 Z1841 98),(R Z2883 u55 55)⟩,⟨⟨(R u65 Z441 65),Z3993,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1239,Z2077,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z621,Z4083,Z621,Z621⟩,Z1407,Z2276,Z3579⟩,⟨Z789,(R u127 (R u95 Z1597 95) 127),(R (R Z2615 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3929,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1077 18),(R (R Z1899 u97 97) u102 102),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),(R Z4017 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1285,(R Z2111 u97 97),Z3323⟩,⟨⟨Z652,Z4118,Z652,Z652⟩,Z1439,(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨(R u18 (R u1 Z838 1) 18),(R u95 Z1637 95),Z2653,Z3808⟩⟩,⟨⟨⟨Z275,Z3950,Z275,Z275⟩,(R u95 Z1157 95),Z1985,(R Z2991 u62 62)⟩,⟨⟨Z536,Z4038,Z536,Z536⟩,(R u82 Z1325 82),(R u98 Z2158 98),Z3439⟩,⟨⟨Z702,Z4153,Z702,Z702⟩,(R u95 Z1484 95),(R u63 (R u48 Z2388 48) 63),Z3682⟩,⟨Z926,Z1763,Z2693,Z3841⟩⟩,⟨⟨⟨(R Z400 u71 71),Z3970,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1217,(R u48 Z2028 48),(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,(R u95 Z1368 95),(R (R Z2219 u111 111) u123 123),Z3503⟩,⟨(R u7 Z729 7),(R u126 Z1535 126),Z2499,Z3735⟩,⟨(R u18 Z973 18),(R Z1794 u97 97),Z2756,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3914,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1046 u23 23),Z1855,Z2901⟩,⟨⟨(R u65 Z449 65),Z3997,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1248,Z2088,(R u63 Z3235 63)⟩,⟨⟨Z631,Z4097,Z631,Z631⟩,Z1415,Z2294,Z3595⟩,⟨(R u48 Z795 48),Z1606,Z2623,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3936,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1088 18),(R u34 Z1906 34),Z2946⟩,⟨⟨Z517,(R Z4022 u23 23),Z517,Z517⟩,(R u18 Z1290 18),(R Z2116 u97 97),Z3328⟩,⟨⟨Z659,Z4122,Z659,Z659⟩,Z1447,(R u48 Z2330 48),Z3639⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1668 1) 34),Z2665,Z3816⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z3956,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,Z1196,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u126 Z2997 126)⟩,⟨⟨Z544,Z4044,Z544,Z544⟩,(R u82 Z1332 82),Z2166,Z3462⟩,⟨⟨Z706,Z4159,Z706,Z706⟩,Z1500,(R u63 Z2396 63),Z3690⟩,⟨Z950,Z1769,Z2700,Z3849⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3976,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1224,Z2043,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z593,Z4065,Z593,Z593⟩,(R u95 Z1373 95),Z2252,Z3524⟩,⟨(R u95 Z756 95),(R u126 Z1541 126),Z2525,Z3742⟩,⟨(R u18 Z983 18),(R u34 Z1800 34),(R u126 Z2781 126),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
