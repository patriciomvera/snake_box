import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2568178 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11611234443) (lf 1859683) (lf 141838208024582)) (node (lf 783713206245908614) (lf 12416622741) (lf 132507057856689) (lf 783713206245908614)) (node (lf 84122774184073) (lf 106115221553312) (lf 3522847) (lf 84122774184073)) (node (lf 1318945) (lf 14430134419) (lf 1179664) (lf 1318945))) (node (node (lf 13355901063) (lf 1360113478899384334) (lf 66528037642343) (lf 13355901063)) (node (lf 10403111059) (lf 35737953558581) (lf 134156727763122) (lf 10403111059)) (node (lf 32437673631771) (lf 117661167575174) (lf 3473729) (lf 32437673631771)) (node (lf 106113677910161) (lf 1540279456911474758) (lf 117658348077086) (lf 106113677910161))) (node (node (lf 13624254603) (lf 97318524493969) (lf 15906660523) (lf 13624254603)) (node (lf 30238650343447) (lf 136901614280857) (lf 136905574121688) (lf 30238650343447)) (node (lf 10671579275) (lf 5436448843) (lf 3473751) (lf 10671579275)) (node (lf 100617059377319) (lf 136903762043093) (lf 1523770) (lf 100617059377319))) (node (node (lf 2080514063) (lf 100617462112403) (lf 1941677) (lf 2080514063)) (node (lf 118209782161559) (lf 12550815914) (lf 3187075) (lf 118209782161559)) (node (lf 1302559) (lf 1712209) (lf 3457393) (lf 1302559)) (node (lf 11879653543) (lf 14967005339) (lf 11879653543) (lf 11879653543)))) (node (node (node (lf 9799024774) (lf 12550758539) (lf 57731273252903) (lf 9799024774)) (node (lf 97317584773261) (lf 1396146674501828646) (lf 1085498367650955440) (lf 97317584773261)) (node (lf 101715094462601) (lf 106115221553312) (lf 3440943) (lf 101715094462601)) (node (lf 18144022437905) (lf 5973385299) (lf 105563317338136) (lf 18144022437905))) (node (node (lf 110510650499207) (lf 1071953480082866318) (lf 136904835915977) (lf 110510650499207)) (node (lf 14161240211) (lf 66524816023577) (lf 136905641320661) (lf 14161240211)) (node (lf 87421711769747) (lf 14564270279) (lf 3178821) (lf 87421711769747)) (node (lf 106113677861009) (lf 119311441748167) (lf 136350046027806) (lf 106113677861009))) (node (node (lf 13624369291) (lf 132503030849681) (lf 16040681643) (lf 13624369291)) (node (lf 30238650327047) (lf 136901614182553) (lf 1121530463204868280) (lf 30238650327047)) (node (lf 6862900449933387776138) (lf 14832738507) (lf 3514795) (lf 6862900449933387776138)) (node (lf 127005875314855) (lf 136903762043033) (lf 131954281152576) (lf 127005875314855))) (node (node (lf 25840603750407) (lf 133602810945683) (lf 1974511) (lf 25840603750407)) (node (lf 100615985488007) (lf 102816283967642) (lf 3449251) (lf 100615985488007)) (node (lf 1288047087694594070) (lf 132505178546321) (lf 3375481) (lf 1288047087694594070)) (node (lf 12416589993) (lf 122060556288154) (lf 12416589993) (lf 12416589993)))) (node (node (node (lf 9597689991) (lf 11879686315) (lf 1612345298024710182) (lf 9597689991)) (node (lf 7674638256168252850312) (lf 101717107957927) (lf 64329148424243) (lf 7674638256168252850312)) (node (lf 7969714099905612644488) (lf 1745101) (lf 3359031) (lf 7969714099905612644488)) (node (lf 35736342732825) (lf 14295916693) (lf 131951596797976) (lf 35736342732825))) (node (node (lf 110511187435657) (lf 35737416622097) (lf 136904835670185) (lf 110511187435657)) (node (lf 117108257235091) (lf 106115288719529) (lf 16712114389) (lf 117108257235091)) (node (lf 102814874558611) (lf 15638143177) (lf 3359055) (lf 102814874558611)) (node (lf 864779649611399312) (lf 8191327264458147414166) (lf 102266795671606) (lf 864779649611399312))) (node (node (lf 112710479093899) (lf 106114751733905) (lf 129757540335786) (lf 112710479093899)) (node (lf 87421443301523) (lf 1531963) (lf 16376496348) (lf 87421443301523)) (node (lf 121506572230805) (lf 15906513101) (lf 3424615) (lf 121506572230805)) (node (lf 127005338427527) (lf 977398781112287384) (lf 1966192) (lf 127005338427527))) (node (node (lf 96216999387275) (lf 133603213598867) (lf 1958063) (lf 96216999387275)) (node (lf 6715326495144419672198) (lf 35738222010417) (lf 3383707) (lf 6715326495144419672198)) (node (lf 88521357615255) (lf 131955422724240) (lf 3539321) (lf 88521357615255)) (node (lf 15637881001) (lf 1810637) (lf 15637881001) (lf 15637881001)))) (node (node (node (lf 10134610055) (lf 15906218125) (lf 8781695141208057757862) (lf 10134610055)) (node (lf 10134659219) (lf 101167352135830) (lf 134706483585203) (lf 10134659219)) (node (lf 7969822190145161560200) (lf 127008023060679) (lf 3522871) (lf 7969822190145161560200)) (node (lf 88521357631633) (lf 16443482325) (lf 126454307012636) (lf 88521357631633))) (node (node (lf 2885902347) (lf 106114751783085) (lf 16040960227) (lf 2885902347)) (node (lf 954862087250813074) (lf 136901614297257) (lf 1693419988130267192) (lf 954862087250813074)) (node (lf 12550643867) (lf 1663051) (lf 3539279) (lf 12550643867)) (node (lf 1482925) (lf 1777753) (lf 126456051843126) (lf 1482925))) (node (node (lf 918828891648401546) (lf 1466419) (lf 1974509) (lf 918828891648401546)) (node (lf 100615985504407) (lf 3959840811) (lf 16376496348) (lf 100615985504407)) (node (lf 990879889489084564) (lf 183623811153990) (lf 3244397) (lf 990879889489084564)) (node (lf 1035923583082487942) (lf 14967087259) (lf 136354877866086) (lf 1035923583082487942))) (node (node (lf 96217938911371) (lf 4094107701) (lf 13577312604388730732592) (lf 96217938911371)) (node (lf 48932092846089) (lf 1441187618913452064) (lf 3359007) (lf 48932092846089)) (node (lf 999887088878043286) (lf 14430150867) (lf 3383707) (lf 999887088878043286)) (node (lf 102816082665643) (lf 14832738461) (lf 102816082665643) (lf 102816082665643))))) (node (node (node (node (lf 1138823) (lf 102816082649227) (lf 23757471843) (lf 1138823)) (node (lf 82209907429036952849072140) (lf 16443187381) (lf 1085498367919587536) (lf 82209907429036952849072140)) (node (lf 101715094462613) (lf 12953518256) (lf 3178789) (lf 101715094462613)) (node (lf 18144022470681) (lf 133605092909203) (lf 131951059927056) (lf 18144022470681))) (node (node (lf 13356032135) (lf 1360112928808026126) (lf 136905372803303) (lf 13356032135)) (node (lf 12013723795) (lf 35737953558553) (lf 133605831098546) (lf 12013723795)) (node (lf 32437673615379) (lf 126457260597382) (lf 3506497) (lf 32437673615379)) (node (lf 88521223381137) (lf 1540279456911474710) (lf 1294366) (lf 88521223381137))) (node (node (lf 10403045515) (lf 132503030849705) (lf 15906463915) (lf 10403045515)) (node (lf 47830836387863) (lf 106115288604825) (lf 136905574121656) (lf 47830836387863)) (node (lf 12550660251) (lf 7315497035) (lf 3490135) (lf 12550660251)) (node (lf 96218610196615) (lf 119311441764505) (lf 136351925076026) (lf 96218610196615))) (node (node (lf 3154255887) (lf 133602945179827) (lf 16175177933) (lf 3154255887)) (node (lf 100615985488019) (lf 12550815898) (lf 3227907) (lf 100615985488019)) (node (lf 18144022454295) (lf 7583965261) (lf 3482023) (lf 18144022454295)) (node (lf 12416524455) (lf 14966939803) (lf 12416524455) (lf 12416524455)))) (node (node (node (lf 1105927) (lf 837765199746654346) (lf 1612345848116297798) (lf 1105927)) (node (lf 6493974569610265067656) (lf 1396146674501828630) (lf 1990771) (lf 6493974569610265067656)) (node (lf 119307817394325) (lf 178126521466952) (lf 3457327) (lf 119307817394325)) (node (lf 35736342749209) (lf 14564368595) (lf 117657945423896) (lf 35736342749209))) (node (node (lf 92919001325703) (lf 1071953480082833550) (lf 136904835915945) (lf 92919001325703)) (node (lf 14161436819) (lf 106115288719541) (lf 136905641320629) (lf 14161436819)) (node (lf 87421711769739) (lf 15638012103) (lf 3227973) (lf 87421711769739)) (node (lf 725166411895472272) (lf 118211661586583) (lf 105564793733166) (lf 725166411895472272))) (node (node (lf 13624500363) (lf 106114751766673) (lf 130857723248842) (lf 13624500363)) (node (lf 47830836371463) (lf 7084382990303170461848) (lf 942139) (lf 47830836371463)) (node (lf 33537051025429) (lf 15906480331) (lf 3260771) (lf 33537051025429)) (node (lf 127004935774343) (lf 136903762026649) (lf 136352327729216) (lf 127004935774343))) (node (node (lf 2080497671) (lf 102816619585683) (lf 16175194343) (lf 2080497671)) (node (lf 118208171532423) (lf 35738222026781) (lf 3482023) (lf 118208171532423)) (node (lf 1288047087694594062) (lf 131955422757064) (lf 3424633) (lf 1288047087694594062)) (node (lf 11879653513) (lf 120960373571738) (lf 11879653513) (lf 11879653513)))) (node (node (node (lf 10134560903) (lf 15906218155) (lf 127008828350631) (lf 10134560903)) (node (lf 7674638256168252833928) (lf 101717107957911) (lf 7718330419) (lf 7674638256168252833928)) (node (lf 7969822190145161576596) (lf 14228750536) (lf 3424567) (lf 7969822190145161576596)) (node (lf 35736342732817) (lf 14832836821) (lf 136349643374616) (lf 35736342732817))) (node (node (lf 110512261243017) (lf 62126769446959) (lf 1080992019110232232) (lf 110512261243017)) (node (lf 99516339658901) (lf 106115288719513) (lf 16712114357) (lf 99516339658901)) (node (lf 10537361555) (lf 14564270217) (lf 3440975) (lf 10537361555)) (node (lf 160532187676712) (lf 999917878962176150) (lf 105565330604086) (lf 160532187676712))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 130857051963562) (lf 95118293082253)) (node (lf 100615582834835) (lf 4094124083) (lf 1999084) (lf 100615582834835)) (node (lf 121506572181645) (lf 14027432077) (lf 3457383) (lf 121506572181645)) (node (lf 127005875298439) (lf 1117012018828214424) (lf 1982578) (lf 127005875298439))) (node (node (lf 87420906365063) (lf 837769598330101906) (lf 16040911023) (lf 87420906365063)) (node (lf 7895918115861830975622) (lf 35738221944865) (lf 3522833) (lf 7895918115861830975622)) (node (lf 88521357615247) (lf 1728595) (lf 3187075) (lf 88521357615247)) (node (lf 15637749897) (lf 14832738461) (lf 15637749897) (lf 15637749897)))) (node (node (node (lf 11208351879) (lf 1433647) (lf 1071984270166769830) (lf 11208351879)) (node (lf 10403094675) (lf 101167352037526) (lf 133605898215603) (lf 10403094675)) (node (lf 1269787) (lf 118210990497927) (lf 3350935) (lf 1269787)) (node (lf 106113677910173) (lf 14832803989) (lf 100066161770526) (lf 106113677910173))) (node (node (lf 5033385995) (lf 97318524526737) (lf 16040960203) (lf 5033385995)) (node (lf 954862087519248530) (lf 136901614297241) (lf 1693419988130136120) (lf 954862087519248530)) (node (lf 102815008776339) (lf 181424519471114) (lf 3342675) (lf 102815008776339)) (node (lf 12081004712) (lf 66526426882133) (lf 131953610063926) (lf 12081004712))) (node (node (lf 918828892453707914) (lf 32439284424723) (lf 16175177933) (lf 918828892453707914)) (node (lf 118208171548823) (lf 3959840795) (lf 1958111) (lf 118208171548823)) (node (lf 990879889489084556) (lf 183623811153934) (lf 3285391) (lf 990879889489084556)) (node (lf 1035927981128999046) (lf 14832787659) (lf 1035927981128999046) (lf 1035927981128999046))) (node (node (lf 96217938911367) (lf 12416622771) (lf 1657386792527724592) (lf 96217938911367)) (node (lf 84628054252200188107210772) (lf 1441187618913386528) (lf 3440927) (lf 84628054252200188107210772)) (node (lf 999887088878043278) (lf 118211795902611) (lf 86871082516496) (lf 999887088878043278)) (node (lf 11745468587) (lf 1827031) (lf 11745468587) (lf 11745468587))))) (node (node (node (node (lf 1204359) (lf 12550791339) (lf 16309346531) (lf 1204359)) (node (lf 82209907429036952849072136) (lf 1098979476296319124) (lf 1085498367919587504) (lf 82209907429036952849072136)) (node (lf 119307280507029) (lf 12953518240) (lf 3309861) (lf 119307280507029)) (node (lf 18144022470673) (lf 16309182611) (lf 86871619387416) (lf 18144022470673))) (node (node (lf 7305658333200028598407) (lf 131403519221927) (lf 132506789404873) (lf 7305658333200028598407)) (node (lf 14161207443) (lf 66524816023607) (lf 2007157) (lf 14161207443)) (node (lf 32437673615371) (lf 7047028745) (lf 3522881) (lf 32437673615371)) (node (lf 106113677893785) (lf 1540279456911376406) (lf 126454441230366) (lf 106113677893785))) (node (node (lf 11476787339) (lf 106114751783057) (lf 16040878283) (lf 11476787339)) (node (lf 47832447000599) (lf 136902151184553) (lf 136905573990584) (lf 47832447000599)) (node (lf 12550627475) (lf 7315496973) (lf 3539287) (lf 12550627475)) (node (lf 127005338443943) (lf 136903762043081) (lf 1572928) (lf 127005338443943))) (node (node (lf 25840603750411) (lf 102816485367955) (lf 16175177901) (lf 25840603750411)) (node (lf 118208171532435) (lf 12550750362) (lf 3293443) (lf 118208171532435)) (node (lf 18144022454287) (lf 7583965201) (lf 3539313) (lf 18144022454287)) (node (lf 11342766217) (lf 122060556353738) (lf 11342766217) (lf 11342766217)))) (node (node (node (lf 1006706695) (lf 4094009387) (lf 1612345848116297766) (lf 1006706695)) (node (lf 7674566190327676371080) (lf 1396146674501730326) (lf 7852679251) (lf 7674566190327676371080)) (node (lf 119309428072601) (lf 1679561) (lf 3506479) (lf 119309428072601)) (node (lf 35736342749201) (lf 14832804051) (lf 1245208) (lf 35736342749201))) (node (node (lf 110511187370119) (lf 1071952929991475342) (lf 136905372803273) (lf 110511187370119)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 16443662549) (lf 7748434236364146507923)) (node (lf 102815008792731) (lf 14564335817) (lf 3244363) (lf 102815008792731)) (node (lf 864779649745649816) (lf 122609976533143) (lf 1425454) (lf 864779649745649816))) (node (node (lf 86321394720907) (lf 132504104607917) (lf 130857723248810) (lf 86321394720907)) (node (lf 47832447049751) (lf 9150449853405433594024) (lf 25368084538) (lf 47832447049751)) (node (lf 121506840682651) (lf 13758980237) (lf 3342691) (lf 121506840682651)) (node (lf 100617059360903) (lf 136903761928345) (lf 1753174) (lf 100617059360903))) (node (node (lf 3154370575) (lf 133603213631667) (lf 16175194287) (lf 3154370575)) (node (lf 118209782210711) (lf 35738221912093) (lf 3514795) (lf 118209782210711)) (node (lf 1288047087694561294) (lf 114912656949392) (lf 3449251) (lf 1288047087694561294)) (node (lf 15637815465) (lf 122059885199514) (lf 15637815465) (lf 15637815465)))) (node (node (node (lf 11208302727) (lf 11879686285) (lf 1071984270166999238) (lf 11208302727)) (node (lf 1812111379) (lf 100617327796375) (lf 7718199347) (lf 1812111379)) (node (lf 7969822186296669536392) (lf 1630279) (lf 3473719) (lf 7969822186296669536392)) (node (lf 35736342700049) (lf 16443449557) (lf 100066027552796) (lf 35736342700049))) (node (node (lf 900812294115631238) (lf 62125695688721) (lf 1117020816129196200) (lf 900812294115631238)) (node (lf 117108525703317) (lf 136902151184567) (lf 1117027414004367540) (lf 117108525703317)) (node (lf 102814874558603) (lf 15638012041) (lf 3457359) (lf 102814874558603)) (node (lf 1417385) (lf 999917878962077846) (lf 117659958689846) (lf 1417385))) (node (node (lf 112710479126669) (lf 132504104607889) (lf 1941613) (lf 112710479126669)) (node (lf 118207768879251) (lf 4094124075) (lf 1999068) (lf 118207768879251)) (node (lf 720662262378037388) (lf 15906611405) (lf 3506535) (lf 720662262378037388)) (node (lf 819750800968704134) (lf 14967087315) (lf 2031736) (lf 819750800968704134))) (node (node (lf 96216999387271) (lf 1089971177462849682) (lf 1657386792527921232) (lf 96216999387271)) (node (lf 7896026202252887867526) (lf 35737953509409) (lf 3522841) (lf 7896026202252887867526)) (node (lf 122606352326811) (lf 63227757764691) (lf 3277179) (lf 122606352326811)) (node (lf 8560118009301034123400) (lf 1810589) (lf 8560118009301034123400) (lf 8560118009301034123400)))) (node (node (node (lf 13355835527) (lf 1360113478899417126) (lf 1071983720075411622) (lf 13355835527)) (node (lf 12013707411) (lf 100617260679318) (lf 134156727894226) (lf 12013707411)) (node (lf 17044376608787) (lf 127007083520135) (lf 3375425) (lf 17044376608787)) (node (lf 88521357598865) (lf 1761367) (lf 102265185058846) (lf 88521357598865))) (node (node (lf 9597722763) (lf 132503030849709) (lf 16040960171) (lf 9597722763)) (node (lf 1237015) (lf 106115288703129) (lf 1693419987324829752) (lf 1237015)) (node (lf 10671579283) (lf 1679563) (lf 3359063) (lf 10671579283)) (node (lf 1368103) (lf 66526426882121) (lf 136351656640566) (lf 1368103))) (node (node (lf 1171471) (lf 63225878470707) (lf 16175177901) (lf 1171471)) (node (lf 100615582834823) (lf 3959775259) (lf 1949918) (lf 100615582834823)) (node (lf 990878240020267148) (lf 183623811121166) (lf 3375473) (lf 990878240020267148)) (node (lf 1384489) (lf 14832787611) (lf 1384489) (lf 1384489))) (node (node (lf 783705509597364358) (lf 12148170901) (lf 1657386792259289136) (lf 783705509597364358)) (node (lf 84628054252200188107210760) (lf 1441187618644951072) (lf 3473695) (lf 84628054252200188107210760)) (node (lf 999887088878010510) (lf 16309199059) (lf 95667175669776) (lf 999887088878010510)) (node (lf 102815948431499) (lf 1826975) (lf 102815948431499) (lf 102815948431499))))) (node (node (node (node (lf 1204363) (lf 11745452171) (lf 16242229475) (lf 1204363)) (node (lf 97317584773263) (lf 1499191) (lf 1085498367919390896) (lf 97317584773263)) (node (lf 119307817394327) (lf 12953452704) (lf 3359023) (lf 119307817394327)) (node (lf 35736342749213) (lf 1089988771796639890) (lf 100065759117336) (lf 35736342749213))) (node (node (lf 84122371432583) (lf 1071953480082866342) (lf 132506789404841) (lf 84122371432583)) (node (lf 12013756563) (lf 66524279136281) (lf 16712114419) (lf 12013756563)) (node (lf 10404224881745549475850) (lf 14027399367) (lf 3547567) (lf 10404224881745549475850)) (node (lf 106113677893777) (lf 1540278906820018198) (lf 131951999451166) (lf 106113677893777))) (node (node (lf 11476885643) (lf 132504104607919) (lf 16040878251) (lf 11476885643)) (node (lf 47832446984211) (lf 136902151184537) (lf 136904768684216) (lf 47832446984211)) (node (lf 12550627467) (lf 14027432139) (lf 3318163) (lf 12550627467)) (node (lf 100616656707719) (lf 119311441666201) (lf 126456722931776) (lf 100616656707719))) (node (node (lf 3154239499) (lf 133603213615283) (lf 15906480301) (lf 3154239499)) (node (lf 118209782145171) (lf 102816283967642) (lf 3326211) (lf 118209782145171)) (node (lf 18144022421519) (lf 132505178579089) (lf 3252619) (lf 18144022421519)) (node (lf 15637749927) (lf 122060556353690) (lf 15637749927) (lf 15637749927)))) (node (node (node (lf 2617434119) (lf 7315234829) (lf 1612345848116068390) (lf 2617434119)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 7852679219) (lf 7674638247921714299016)) (node (lf 6789122479188201341064) (lf 1745097) (lf 3522863) (lf 6789122479188201341064)) (node (lf 18143888220177) (lf 16443416787) (lf 126454038577176) (lf 18143888220177))) (node (node (lf 92919001391241) (lf 1450033) (lf 136905372803241) (lf 92919001391241)) (node (lf 86321931657363) (lf 136901614297269) (lf 16443662517) (lf 86321931657363)) (node (lf 10671595675) (lf 15638077641) (lf 3342667) (lf 10671595675)) (node (lf 864779649745649808) (lf 999917878962176198) (lf 131953073193006) (lf 864779649745649808))) (node (node (lf 95118293049483) (lf 132503030833297) (lf 130857723052202) (lf 95118293049483)) (node (lf 47832446984199) (lf 9150418326558640242840) (lf 16443613405) (lf 47832446984199)) (node (lf 86322065875085) (lf 14832771277) (lf 3359079) (lf 86322065875085)) (node (lf 127005875364007) (lf 1117012018962530504) (lf 1884262) (lf 127005875364007))) (node (node (lf 87420906365067) (lf 133602945163411) (lf 1958119) (lf 87420906365067)) (node (lf 118209782145159) (lf 1581121) (lf 3547567) (lf 118209782145159)) (node (lf 1288046537603203086) (lf 131955422757008) (lf 3506553) (lf 1288046537603203086)) (node (lf 12416524425) (lf 1810645) (lf 12416524425) (lf 12416524425)))) (node (node (node (lf 13355786375) (lf 15906250925) (lf 1071984270166999206) (lf 13355786375)) (node (lf 1812127763) (lf 101167352135846) (lf 134706483716275) (lf 1812127763)) (node (lf 7969822190145161576584) (lf 6912925767) (lf 3506487) (lf 7969822190145161576584)) (node (lf 88521357631641) (lf 14564368533) (lf 1277980) (lf 88521357631641))) (node (node (lf 1812062219) (lf 62126769446929) (lf 1117024664621220008) (lf 1812062219)) (node (lf 954848893111279762) (lf 101717107875993) (lf 1693419988130267224) (lf 954848893111279762)) (node (lf 10537361547) (lf 8560262142083443769480) (lf 3490127) (lf 10537361547)) (node (lf 1482921) (lf 999917328870719638) (lf 1490998) (lf 1482921))) (node (node (lf 112711552966797) (lf 8855234388183685070992) (lf 200118431744044) (lf 112711552966797)) (node (lf 87421443301511) (lf 4094124059) (lf 1933532) (lf 87421443301511)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 3539303) (lf 8117288054694580748428)) (node (lf 1035927981531660455) (lf 14967087307) (lf 131956831289446) (lf 1035927981531660455))) (node (node (lf 96217938927759) (lf 1089973376486105234) (lf 1657386792527921200) (lf 96217938927759)) (node (lf 7896026205551422750854) (lf 1441187618913452080) (lf 3244315) (lf 7896026205551422750854)) (node (lf 122606352326807) (lf 1522279351851835410) (lf 3342715) (lf 122606352326807)) (node (lf 1400875) (lf 14832803997) (lf 1400875) (lf 1400875)))) (node (node (node (lf 11208417415) (lf 1360113478899417102) (lf 1908841) (lf 11208417415)) (node (lf 14161191059) (lf 1515577) (lf 134156727894194) (lf 14161191059)) (node (lf 17044376608779) (lf 127008023044231) (lf 3440961) (lf 17044376608779)) (node (lf 106113677910169) (lf 47834326425623) (lf 105563719991326) (lf 106113677910169))) (node (node (lf 11476770955) (lf 106114751783081) (lf 15906660555) (lf 11476770955)) (node (lf 17044108140563) (lf 136902151184565) (lf 136905641238713) (lf 17044108140563)) (node (lf 102815008776331) (lf 1663115) (lf 3424599) (lf 102815008776331)) (node (lf 56628540203047) (lf 66526426882073) (lf 105565599039546) (lf 56628540203047))) (node (node (lf 25840603766799) (lf 102816619602099) (lf 1941709) (lf 25840603766799)) (node (lf 118207768879239) (lf 102816351084699) (lf 3162371) (lf 118207768879239)) (node (lf 990879889489035404) (lf 183623408467982) (lf 3441009) (lf 990879889489035404)) (node (lf 3825541159) (lf 14832722075) (lf 3825541159) (lf 3825541159))) (node (node (lf 783713206245908618) (lf 16443154611) (lf 132507057856721) (lf 783713206245908618)) (node (lf 88520954929301) (lf 106115288670369) (lf 3490079) (lf 88520954929301)) (node (lf 999886538786652302) (lf 16309215443) (lf 105562780467216) (lf 999886538786652302)) (node (lf 12550774955) (lf 14967038111) (lf 12550774955) (lf 12550774955))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16b22edc37f075d 0x16aa2eec581046a 0x15fa2d5c235046e 0x15f62d5857d0466) (w 0x153a2bfc32d0625 0x15e427c454f8af2 0x14222efc51d0b57 0x178e2a885e18ada)) (q (w 0x17962e784210ba9 0xb8a2f3c5790a39 0x13bc29245e98142 0xbf427685228a4b) (w 0x46c171452389fe 0x15ae2b6856a8bd7 0xbf425c85ed8a3e 0x17c619683d28bdf))) (q (q (w 0xc4a2f9c4050829 0x15e428345f5878e 0x17e621084b68bef 0x15a22fdc5790ad1) (w 0x179c28345fd8a9e 0x17ee2fd85108bcf 0xf922ffc1e7086d 0x15e42ae460186fe)) (q (w 0x140627785008c07 0x872302c2050459 0x7dc172421d837e 0x5ac10f811b0c0f) (w 0x13c427c85070c13 0x182e08d82e48a0f 0xbf2306c26d05c1 0x158c27e460f8466)))) (q (q (q (w 0x37c1da46118a16 0x18560c685808c27 0xa2230bc2710011 0xcb41da4619854a) (w 0x18440b5461b864e 0x187e13d82728c3b 0x1712310c21309a5 0x11642414623834a)) (q (w 0x189e1e484c68c4b 0x112a314c4a70941 0x177c0b6462b88b2 0xaf40dd462d85f6) (w 0x18c606d817c8c5f 0xc2229ac5630a69 0x152429b456384a6 0x144a319c50d0a6f))) (q (q (w 0x4dc00444e989d2 0x85c18346358266 0xb0c317463789ae 0xf0e1e185f48c5f) (w 0x884285c4eb0a15 0x15e428845f58a42 0x18ee27685168c73 0x14fa31ec4ff051a)) (q (w 0x18fe27d853f8ada 0x15e429e4641874a 0x13e2321c5690a7b 0x13a427d44f98c06) (w 0x11f427785648c8b 0x13fc31d828e8c8f 0x192605080f68c77 0xc1a277c4ef0a1d))))) (q (q (q (q (w 0xfc4189464b8472 0x13b627684fe8c9b 0x175227fc1e70375 0x193e2db85c5054a) (w 0xc2a328c2390375 0x3440bc45298a52 0x129c26246538276 0x195e0a382e48cab)) (q (w 0xb82328c23f0ca1 0x13fa32cc3030422 0x13fe26284c70956 0x196e171804705c1) (w 0x113a32ec14302fd 0x129c24f465f840a 0x198e202844c8cc3 0x14c2332c13d02f1))) (q (q (w 0x129c26045798af2 0x19a629a84fc8ccf 0x118c243466b86ba 0x194632883068cdb) (w 0x1784289466f8b5a 0x178612683068a27 0x103a338c64102d9 0x148c0b646738842)) (q (w 0xe6c0a880ba8ceb 0x9f405d41518136 0x884308816c8cef 0x121419784348cf3) (w 0x9ac14c467b890e 0x13ac2b0467d81a6 0xb3a340c47d0cff 0x6aa341c1b50372)))) (q (q (q (w 0x65c0bc46858272 0xec2343c0db032f 0x6e416643b186f2 0x7c419b42cd836a) (w 0x1a2e13d82e28d13 0x137a346c5130445 0x6cc00085030ae6 0x15ce20f84b88a07)) (q (w 0xbea347c3970175 0x2348c21f0bce 0xa2a26fc4e109be 0x22270c4f10a22) (w 0x17ec25e44f1827a 0xa942c94511851a 0xa9c25d45fb8546 0x1a560df84108d27))) (q (q (w 0x163228ac4eb0a29 0xa1c32782a7033e 0x116422646978baa 0x14c630185308d33) (w 0x1342275c4eb0a41 0x13ac2b04521894a 0x158625284d489d7 0xf94301c3ef0c99)) (q (w 0x5141c083ec8c9b 0x1a761ca84b48d37 0x148234fc27f09a9 0xf74172452188aa) (w 0x1a8e0a283e68d43 0x154a352c1e10451 0xe3c1c345158a2a 0x1a9e21284828aa7)))))) (q (q (q (q (q (w 0x135a354c14305d1 0x3142c646ab8732 0x16bc11885828d5b 0x172a2c1c21b0466) (w 0xdfc1f645af854e 0x15462b685508d5f 0x10d22b6c3930625 0x10d6241848703da)) (q (w 0xa32358c3bf0975 0x131a28ac40f0a2a 0x7c421946b3883e 0x131a35ac4c1098a) (w 0xcfc1f646b783da 0x1aee285821e8d73 0x762287c6470a1d 0xa74323c29903c6))) (q (q (w 0x1afe30f83048d7b 0xb3a360c04f02a9 0x1b0e183830503d2 0x127a362c06f02f5) (w 0x9b414e46c78802 0x1b2e13682e88d93 0xeca366c39509a1 0xcf41f446cf86fe)) (q (w 0xf0c30946d187e2 0xf9c1cc849c8c27 0x7c426246d386fa 0xca41d946d58982) (w 0x11bc33146d7876e 0x5a431f83a28cc7 0xfb41a483e68db3 0x1b6e06181688693)))) (q (q (q (w 0x106a36ec26d0945 0x127236fc32f064e 0x19140b646e1880a 0x126425a46e38516) (w 0x50c171449984fe 0x136c21184888dcb 0x1ba60d283048dcf 0x5a2375c27f05c1)) (q (w 0x1a9411646ed8242 0x1bbe22f844a8d4b 0x114a378c19d02f9 0x191414546f3867e) (w 0x1bde22e81ba8deb 0x18fe1d1863f02d9 0x1b2a37cc64102d1 0x109c20b46cb8412))) (q (q (w 0xad418246fb8392 0x71c15b829a8dfb 0x1c0620084528dff 0x14622a1c5490a85) (w 0x841d945198a4e 0x10e426e4549875e 0x1c1612983028e07 0x1c1e2a48323075d)) (q (w 0xa5c14c801f03b1 0x1c2e06681688e13 0x131a386c1e90535 0x1c3e215841703c6) (w 0xc82185c52b0615 0x14ae20a84170046 0x17fe20a85ff0839 0x1342388c4230981))))) (q (q (q (q (w 0x79c2194713894e 0x1c5e30187128e2b 0x137238cc4a709a5 0xe4c1f2471b88d2) (w 0x1c7e0a383ec8e3b 0x10d2390c0cd0515 0xfbc268443588d2 0x12f42f682f88e47)) (q (w 0x1c9e1a783e48e4b 0xe82394c4230905 0x1840b5472b8c86 0x1cbe15182fc8e5b) (w 0x1cc614c801f052d 0x19ae030866b02d5 0x1aba33bc09d0ced 0x37437f46af87f6))) (q (q (w 0x139627280008dff 0x2273c4e70001 0x14140d9400189c6 0x138e2ba84cc8367) (w 0x13ca266c5770999 0x149c27a44f38a4e 0x62b3800089eb 0x152a185c5670615)) (q (w 0x151c27245058ab6 0x139e28d84e689cb 0x17e224cc38f0931 0xbac17c451b8e56) (w 0x1405286bc8a4f 0x12ec32183a28a8f 0x156e28c828a8a97 0x13722b3c66902d5)))) (q (q (q (w 0x12a4388457588d6 0x15de33f847a8953 0x17b617e85ed0979 0x1841b2856706b5) (w 0x19a612c86c68acf 0x152a363c1e1052d 0x14c41ac454b818a 0xe3c26a471188ea)) (q (w 0x1cce00d80088e57 0x12ea2a5c2a70a95 0x158629e85690ac2 0x134239ac07302f9) (w 0x13ac23e47378962 0x2ac2a344eb85fa 0x1ce600e83b68a8f 0x1cee1fb83f90625))) (q (q (w 0x1052366c3930d99 0x9541834425884a 0xcac19384828e7b 0x121c19784848e7f) (w 0x1d0e06d83b48e83 0x112a2f9c46f0be5 0x127a3a2c46f080a 0x1d261318747895e)) (q (w 0x112a3a5c45909ad 0x23222dc45b067a 0x11a4312434d869a 0x1abe09b86ae8c4b) (w 0x137235cc1470d71 0xf5c26b474d88de 0xd6a3a8c44b0e9f 0x12341d147538672))))))) (q (q (q (q (q (q (w 0x74c18e841c891b 0x10741958416863b 0x1d5e25784d28eab 0xeba3acc31b0769) (w 0xcc4312475b8e7e 0xfec38d475d865a 0x11643ae875a8ebf 0x99c24f475b88d2)) (q (w 0x4d41724761895e 0xe1a3b2c2090ec7 0xe823b3c3e90152 0x7fc1724769862e) (w 0x1db613682968ed7 0x7523b7c2b50605 0x1dc620b84150046 0xc4a3b9c20905c9))) (q (q (w 0x14aa1e0c3c50782 0xc4a295c4150652 0xc221e5c3cd0796 0xd3c2bf4775858e) (w 0x1d9c1f2457f8726 0x1dde23084d68ecf 0x131a3bcc3fb0e99 0x4cc1f3477b858e)) (q (w 0x12cc15784c28efb 0x1bbe19e86ee8eff 0x135a3c0c4b309a9 0xfec26e478388be) (w 0xb9405382748f0b 0x11bc203478785c2 0x1e2e15c84c68f13 0x10bc24281e9098d)))) (q (q (q (w 0x45a3c6c45908d2 0xe14251478f805e 0x1e4e22a84d28f23 0xf923cac0c102d1) (w 0x1c4a1a5c3550696 0xfec1e0834b07e2 0xd3c189434b86fe 0xd5613682e2869f)) (q (w 0x1e5e25582670941 0x5ea3ccc14305c9 0x1194269479b87fa 0x1e7e0f684328f3b) (w 0x1ad23d0c2130415 0x134a35ac30f0962 0x1cdc18947a388c2 0x2c405647378c06))) (q (q (w 0x2c6248828a815b 0xc12248c0cd02d9 0xdfc24e47a5834e 0xc1c125862e8f4f) (w 0x51c36547a9860a 0x1d7436683128d97 0xc441e746cd88b2 0xe143be4311861a)) (q (w 0x10ac16484c6879f 0x1d0e1e187428ebb 0x5e23bec61705c5 0x12cc26247ab81c6) (w 0x1ebe18b866a8f5b 0xe1a3d8c4af09a9 0x10142ff47b38156 0x7c05280088bff))))) (q (q (q (q (w 0x1ede0fb821e8f6b 0x114a3dcc2a90b79 0x179c10f47bb880a 0x48c09284e68f7b) (w 0x19b61b3866c824b 0xb923dfc14307d9 0xe2c24e47c18272 0x1d411547c3872a)) (q (w 0x1f1e10282e48f8b 0x5fa3e4c4050f85 0x19c23e5c13d01a2 0x71420b46718186) (w 0x1f3e13382e08f9b 0x9443e8c2c30611 0x1f5615e83048fa7 0xb8a3ebc24b060d))) (q (q (w 0x10842f6427184e2 0x17f420745ed8466 0x71411345fd897a 0xb9405382e08fb3) (w 0x1f7616181ba8fb7 0xd8c1ac834308e9 0x153c2ae85550a6e 0x1f7e30183e68687)) (q (w 0xed23f0c27f04e9 0x14423dac3af0f6a 0x105420e841f037a 0x28c00c8008882b) (w 0x1f961c983e68fc7 0xdb2287c50f0441 0x1f9418947e7868e 0xecc19487de8fcb)))) (q (q (q (w 0x3ac00447e9876e 0x1fb605180088fd7 0x128c24e827f04e5 0x199607286648fdf) (w 0xecc3f8c3290645 0xdfc25147f3876e 0x127413f84a28feb 0x83428147f786fe)) (q (w 0x1fdc13984a2841b 0xd243f2427386fe 0xeae1d583ec8693 0xbea086c10d0361) (w 0x13c23f2c2eb0326 0xfd42cb44f18282 0x114c3d0844a8fef 0x1fe607281788f43))) (q (q (w 0x1cba0a0c14102f5 0x934181472f8466 0x147431c82888ff7 0x1c76222871c8513) (w 0xedc1d9801d0fe1 0x6c00e841c8fe3 0xecc18c83488ffb 0xe341f44349876e)) (q (w 0x3d238fc71f070e 0xe1a07ac003000e 0x6fc2e7438d871a 0xfbc39587de8fff) (w 0x117c26943ef861e 0x1a8635084d48e57 0x1374400c3d509a9 0x187c26986a1087a)))))) (q (q (q (q (q (w 0x1cac18983310986 0x129c24f849d0156 0x1e8c0dd46a18f86 0x1a8426286d504f6) (w 0x19aa350c4a7093e 0x1b42bd472b86ca 0xc5c1ae457b80c6 0x20161b2847c9007)) (q (w 0x19d2403c7ff0b6d 0x30433a48098466 0x11a422e844c9017 0x203606686e288bb) (w 0x5f2407c06d0b3d 0x1cca03dc0d700f6 0x1f6c11482270086 0x7e4408c2e50e67))) (q (q (w 0x134c1cc84b49027 0xa7240bc4d7102b 0x220e6c1cd01ba 0xfb240cc13b027e) (w 0x1d54190481b8156 0x207e202841c903b 0x89a410c405082d 0x1dda411c1e903c6)) (q (w 0x1cd240ac461102a 0x9d41704825833a 0x1aae35584b4904f 0xa72414c02d0221) (w 0x1184226429d814e 0x20b623881fb1057 0xb82417c46f0835 0x20642e0483184f6)))) (q (q (q (w 0x20ce23984dc9033 0x1fe241ac4590909 0xe0c3f948378252 0xffc09d87f88707) (w 0xafc16281ba8277 0x20e600e817e8ff3 0x20e241dc27505c5 0xb9241cc3ff01d6)) (q (w 0x1a2c41d483d83fa 0x5ec02282e49077 0x1f8c171483f827e 0x43a3f1c83f02f6) (w 0x35c01581170d1e 0x20fe10288308d1f 0x18120f5c1eb021d 0x814229460588e2))) (q (q (w 0x210e10288229083 0xc12422c2c50611 0x744115483f907e 0x70c3e248478ffa) (w 0xcbc23f836a8387 0x7c115447f86a2 0xa5c3f684db0032 0xe641a747c58536)) (q (w 0x84c26b8621069f 0x131419887149093 0x4dc1f447158986 0xc341b8484b867e) (w 0x11c171436f86de 0x11da1b8c27f0dd6 0x442426c2330842 0x11ac353484f8062))))) (q (q (q (q (w 0x134c1a784d68d4f 0x108c2358484869f 0x214e234874090a3 0x134a024c0490291) (w 0xb1418141498966 0x215e30184d490ab 0xc4a42cc45909a5 0x4e41f3485b86d2)) (q (w 0xcc419485f290bb 0xd261fd83488be7 0x152a319c6330441 0xad4263454b877e) (w 0x21861df858c90bf 0xac418448638baa 0x38c14e87aa90cb 0xa7643185cc81c7))) (q (q (w 0xebe1d7832b0e0d 0x89a383c2390605 0x28c13b4045808a 0x1372433c29b052e) (w 0x114115486988e2 0x1661ab8058808b 0x21ae129824d0375 0x21b60f681e70455)) (q (w 0xb8a3cac1830f29 0x80c3f6486f84ca 0x168a438c2e305ca 0x9440dd46158c2a) (w 0xfec2ed48738496 0x116e234845a8bb7 0x1ca232fc4710cbd 0x18542e2472988d6)))) (q (q (q (w 0x21de0d287d490eb 0x173243cc1a90fa5 0x12b4391486190c2 0x1f2e1fe87ca8e47) (w 0x1f62332c3ff0cc9 0x35c41247d988e6 0x2096234883481af 0x1d0a40ac1b91029)) (q (w 0x6dc347474387fe 0x1fc00180808d1f 0x2061f8878280ff 0x17fa347c0050d1d) (w 0x6439c45ff88de 0x1a0e34183028e73 0x103a3c1c2ab0605 0x140ec4835862e))) (q (q (w 0x6414d427784ee 0x21f625384c290f7 0x10da38ac4a70e29 0x5e243fc4170eaa) (w 0x12c105488181b2 0xc12025c44d0896 0xd942c0419b8336 0x207640e841c889b)) (q (w 0x16a1c7c38f0765 0x1104242435786ae 0x220e23284d6890b 0x1e7623286ab0f39) (w 0x6ea442c21305c1 0x8fc181488784be 0x222e21084b89113 0x206e0a2881b05c5)))))))) (q (q (q (q (q (q (q (w 0x223610284711021 0xfa22a4c37f0a91 0x150c1d3488f8272 0x113c3c484509123) (w 0x92c12888868f13 0x1db400f82989127 0x221c14c476d84da 0x15b244ac01f038e)) (q (w 0x225e1d983b70652 0x226625883930989 0x131a43dc01b10f5 0x221a44dc32f065a) (w 0x227614c829b0392 0xa6a44fc1c91039 0x31428848a181de 0x6ea288c2a7077e))) (q (q (w 0x6ea451c8311046 0x211a452c2af0572 0x70414d484789b6 0x179c17b48a7856e) (w 0xd3c24345e7843e 0x178e2f182209153 0x130a130c261052d 0x120618184d30902)) (q (w 0x1c1424084b30375 0x1322240c303049a 0xd9c18944c98796 0x1a6623486988e0b) (w 0x20923fcc7f90901 0x93424084d3097e 0x162a25fc4590ff2 0x6aa2c5c0cd0182)))) (q (q (q (w 0x6fc28a47f987ea 0x161c06185b48a2b 0x6242c0458b8b16 0xfec1bf87e88313) (w 0xcac19885da8b6b 0xc9c19685da8fd3 0x176e036835e865b 0x68418348ab862e)) (q (w 0x10342528668915b 0x13a42a884b90c32 0x7fc41546698ad6 0x22be0ff860c9057) (w 0x174a458c8950535 0x22d626588b3895e 0x17a400448b78b82 0xa6400f83711173))) (q (q (w 0xdc613f8283052e 0xb8445b48bb916e 0x13f4285821f03ee 0x1734066806d02da) (w 0x9fc1fe83fb0b46 0x60445d85b70b5a 0xa0c181822f060a 0x1ede28587b6916f)) (q (w 0x1b42e881871011 0x4e42d1874b0b2e 0x17142d683fd07b2 0x193c13f82e3116e) (w 0x22d42e088b71176 0x3342e648098966 0x22d61fe83fb0b46 0x202645d85b71012))))) (q (q (q (q (w 0x15f62c1857d0b91 0x89a2c1c245060d 0x1282148c2e10522 0x8143e048bb84da) (w 0x4b43f18178917b 0x74c06e829a8fc7 0x105c436887e917f 0x230e10486569183)) (q (w 0x2072462c2070451 0x4ac36248c78ffa 0x232623684dc8257 0x232e25582bf0989) (w 0xda41e584a90625 0x6ea1b4c6e706ce 0x109c41244a984f6 0x15ce25285728dcf))) (q (q (w 0xf2a466c21502a9 0x1d0430148cf88be 0x234e1ea84a091a3 0x5a246ac5ab02d5) (w 0x131a46bc5ab05b6 0xb24231842f0796 0x118e25384d4885f 0x56246cc3f10795)) (q (w 0x67c3e848db815e 0x22a63a088a88fa3 0x1c6246ec1210e59 0xafc18248df88c2) (w 0x238e20286a091c3 0x1c12472c3fd02fd 0x1c1624387410e46 0x215a473c06d02dd)))) (q (q (q (w 0x11a424348e98852 0x162c2d048eb88b2 0x23b6308821e8b43 0x113a477c4051039) (w 0x216a478c211042e 0xa0c269436786ce 0x98c25788d290b7 0x11602287c491a7)) (q (w 0x195443e83310f3d 0x10cc19884c48f3f 0x1d22219c77f0966 0x9bc3c847c5880a) (w 0x12c421d876684df 0x16602c815c8ecf 0x1d8a303c607043d 0x13dc09347638406))) (q (q (w 0x1b424841278002 0x1e46308822289ef 0x84c17248f382da 0x15ec10285ac91eb) (w 0x33437a870a91ef 0x23ee02f862c91f3 0x1aea47ec3170d29 0x1a82178c4fd05e2)) (q (w 0x10c426348ff8936 0xbc424849018626 0xbc6066806d0dc6 0xd247dc23111f5) (w 0x23dc3054035866a 0x23de0c084910e16 0x240e181821105c9 0x104419c81f70e01)))))) (q (q (q (q (q (w 0x6fc18b88ab0446 0xe4c19883d08823 0x8a21c9c4c50986 0x166a380c1f90476) (w 0x1ee42c3490580da 0x16bc2c445878bf6 0x3142c245af8bf6 0x11722fdc39d0b16)) (q (w 0x1b40b6445d83fe 0x1312483c0c30f73 0x162484c4b30582 0x9d41098007015e) (w 0x45202cc46309ae 0x12c413a86770146 0xbc16486d50caa 0x242e48481bb1212))) (q (q (w 0x452486c4310625 0x1742487c02f0592 0x16417149118466 0x1f041fa81390f02) (w 0x180c2314059835e 0x117c1e5890a9227 0xfaa48ac1a308c2 0xf341e58603067a)) (q (w 0x514055876b1216 0x24540a4871904ea 0x23a485c0590346 0x192400c847f03da) (w 0xb24017890f098e 0x6ec25880bb0796 0x5141ab878109aa 0xe74171865b07b2)))) (q (q (q (w 0x1640d1845f110a 0xf6417140599216 0x242c02c847f89ae 0x2364484405987fa) (w 0x110c1f546498f02 0xb8c26b849907d7 0x12661fa813909aa 0x15dc27e48d98f82)) (q (w 0x174422c847e8aef 0x19d412c82331217 0x193c03680cd0dc6 0xff42d185c50b6e) (w 0x1662d6818100b2 0x118c26b855307d5 0x1f041fa813909aa 0x3740fe87ec921f))) (q (q (w 0xc42188115110e 0xaec1e58313098e 0xfc41cc82e50176 0x135c269847f07b2) (w 0xaec06e88b08063 0xe6646180088177 0x2ee15d867d0176 0x2ec0dc84610061)) (q (w 0x243c0d782bb0cfa 0xe7402c82bb0cfa 0x23d440b403187fa 0x2ee17181bb04da) (w 0x24013887b011d 0x183425a830f06d6 0x220c10c8467042e 0x135433e81b90426))))) (q (q (q (q (w 0x2ec1ec814709ae 0xe6215dc1b9036a 0xa123f6c1bb0dfe 0x97c404829901fe) (w 0x16433e82bb0fda 0xff401888d9035e 0x6be1ec877681ff 0xadc15680bb0376)) (q (w 0xc602c803101fe 0x1bda02cc49708a5 0xfec2e640bb885e 0xaee283851c81ff) (w 0x119412788d11105 0xaec17e442f89b6 0x141e26d88a88577 0x1aea018c03101fd))) (q (q (w 0x168a35dc4fd05aa 0x178c20746f787fa 0x6fc3198802881f 0xb5416982f08bc7) (w 0x1fb61b088028c67 0x2352454c1c910cd 0xbec348851d05ba 0x1aec16b816a9163)) (q (w 0x1b445846bb80da 0x116438246bb8d76 0x87c308872c8e0b 0x68c2c082d505ae) (w 0x1b40c082eb0b2e 0x184603681811162 0x160426587050ba5 0x8bc11982310ba2)))) (q (q (q (w 0x16b426d85c10c22 0x1c8c18940318062 0x171401886f68c23 0x23ac3a087e68063) (w 0x1c1626d8459089e 0xbf40de829f0535 0x142c28e88b18442 0x6ea468c4fd0b56)) (q (w 0xb040dd4885910a 0xfd446d890e91ab 0x221c38448db8272 0x43c1cb867691eb) (w 0x221c1714915822e 0x2466152880c922f 0x236e01888db11b1 0x1cc414d80151229))) (q (q (w 0xadc3c7401581ba 0x19b626d866c8f1f 0x234434882dd02d5 0x2456098800891a3) (w 0x1104428491b826a 0x6fc2e78423082e 0x8cc14785d1037a 0x175431684e9045e)) (q (w 0x124448c82f109f6 0x96403684db019a 0x243c46c42f183ee 0xb9417885b704d6) (w 0x4e42e685ad05c6 0x173c1b4864e85e3 0x14742e8841105f2 0x8cc2a8850b0a6a))))))) (q (q (q (q (q (q (w 0x13f42d58581045e 0x124447d862d09f6 0x1b426d85b7019a 0x7dc231882686d3) (w 0x181c10f83d9028a 0x174405d85068823 0x1924208822f0466 0x183c12c890a8177)) (q (w 0x2ec2ea864f1232 0x147427e850b0b5a 0x1b42db84910b56 0x541cc40bb8b5a) (w 0x10bc2c040158cfa 0x6ec11982310ba2 0xa7c15b82ad0576 0x1b401880bb002a))) (q (q (w 0x562e682f10b5a 0x165a05dc68d051d 0x5600a818711b6 0x132c2e9863306d1) (w 0x23b40b742bb8b6e 0xbc616b82d505e6 0x179c28e82d909c1 0x233c38942f385ee)) (q (w 0xda614f864f0caa 0x19b422c87410c21 0x8bc11985d10823 0xfd4178836905e6) (w 0xaec0c386150b2e 0x58426d85b7019a 0xaee03684cb0ba6 0x135c10f84591221)))) (q (q (q (w 0x165c27e83f50a16 0xb5c16a82eb02d6 0x2f431642f180da 0x10442c042f391a2) (w 0x8bc11982310ba2 0xbc4179436989b6 0x132c2e9836900da 0x134057800885e3)) (q (w 0x1bfc31a815b02b2 0xfd426a88090376 0x136c202889e85e7 0xfd43bb82f286d3) (w 0xbc40c386150b2e 0x173400a85c10576 0xfec2d681610062 0xc626d88c6802b))) (q (q (w 0xaee16084ab0989 0xd3a178c1bf1069 0x20944758459065e 0xcbe1fa84d685e7) (w 0x145a00ac0150ded 0x1ad4480434f9122 0x5600a85c48823 0x1d42211c4ab0985)) (q (w 0x19f41cc442f89b6 0x12460cf83048733 0x5aa270c2110375 0x17840dd45e78242) (w 0x184616182bd0c0f 0x221423f4615860a 0x12bc46984d48c67 0x6dc0dc82568c93))))) (q (q (q (q (w 0x1676036859c8cdb 0x124233ec1e10535 0x23742d1468d8566 0x6040d2819f0b2e) (w 0x209618280148ea3 0x1a9c00181d50dbd 0x12bc22784070416 0x134c0dd83d70c06)) (q (w 0xc0c129824d09ae 0x75622c842f09b6 0x1154417841f08f1 0x6fc18a844f0b9e) (w 0x19ac19c81f7037a 0x11342b3821f0442 0x142c0ea85d10bba 0x1d4409084fd0cfe))) (q (q (w 0x17042cb85810b46 0x6a40cf857b0b6e 0x136c4128181034a 0x21220eac0150b5a) (w 0x6ec38288eb0e82 0x116430a81a905fe 0x75415e82c309b6 0x6a4183420b802a)) (q (w 0x11f22b3c01508f3 0x11342f2875109f2 0x17042e885810bba 0x10bc26986ab080a) (w 0xb0c18381bb08c2 0x754163820b057a 0x18da217c567002a 0x21cc12b88f107ae)))) (q (q (q (w 0xaf4105842f05fe 0x5426d81d50586 0x1f4c3ea860683ab 0x7fc382420b8352) (w 0x82e10583030c5e 0x134c0dd827f08fd 0x82c129824d08b2 0x23c2105c01503aa)) (q (w 0x6a412b876b07c6 0x5426d83050606 0x1daa105c20b03aa 0x82c31781af835e) (w 0x1242105c1d5002a 0xaf600a820b0586 0xf641f1805909a9 0x136c172878705c2))) (q (q (w 0x1643db84fc80b3 0x16dc2d185cd11ee 0xc14181822f07f6 0xb0c15e88790af6) (w 0x16b40ea820b036e 0x6142cb4059802a 0x134c45b81ba830b 0xacc181824d08b2)) (q (w 0x23c20eac01500b2 0x95c105c2170e9e 0xc1418181a903aa 0x5402c82b309b6) (w 0x113409087ae83ab 0x16042e685970b9e 0xda42e085a30ba2 0x78414d886701c2)))))) (q (q (q (q (q (w 0x1ba4181818104a6 0x1bfc0db82b3060a 0x1640ea868d10f2 0x75437f8399002a) (w 0x5600a80590566 0x135202cc1070535 0x21f443341d58726 0x141a15ec1c90856)) (q (w 0x10be126839988ca 0x135a23fc1a70fad 0x92c4564491829a 0xc0c0bb867c89f3) (w 0x1d12283c2b1060a 0xc222b3c7bb0426 0x158a303c251034e 0xe6c05c45638562))) (q (q (w 0x118a30ac15502b6 0x19c233ec4a70726 0xcbc0d5468d862e 0xc14181824b042e) (w 0x1a9e0dc879c865f 0x12e23484590095 0x95a355c8930e11 0x1dbc19787091126)) (q (w 0xfbc3d946df856a 0x4e41fa885d05c6 0x8c3f947058356 0x2332011c29b076e) (w 0x6dc454474585fe 0x1e761bf80228ea3 0xecc1db832907a5 0x1ebe30187768653)))) (q (q (q (w 0xe3e34e838f0969 0x151c158876d0011 0x111c3a486dd0376 0x9b41718047115e) (w 0x94435540478c1a 0xa6c0f08886896b 0x95a34ec3030532 0x9dc4334257842e)) (q (w 0xfd43bb42778e12 0x1c5402c87748d57 0x16615986550f3e 0x21f402c84291225) (w 0x16615984810566 0x23d2240c61d043d 0xf7c3c4461d8ff6 0x15d4129861c8dbb))) (q (q (w 0x41c34e45758606 0x41e159830510be 0x50230ec0ed0f39 0x3a439a414180de) (w 0xca438e87c28e2b 0x38a38ec37f0a92 0xd5a071c00503b2 0xfec2a441d98432)) (q (w 0xd5e10d857c8433 0x17ea2a4c46b0df5 0x4d441e457d850e 0x159e23785668bf7) (w 0x4aa37dc4bf0d4d 0xff40a0412b8332 0x17a605185e88283 0x1123a4c4711145))))) (q (q (q (q (w 0xae415e404589b6 0x1dd61ef82e4857b 0x67c318c3ff0c61 0xaf60db82bc8f3b) (w 0x1e0a109c2130375 0x94443247b38cda 0x1eee15583048f6f 0x1c761bf871d0fe5)) (q (w 0x3b434e81431205 0x1f4e1bf87388f87 0x5e40be80430012 0x132c2e0482581da) (w 0x11f42988802904f 0x173c2f2853180c6 0x86c2ee874d089a 0x1c6c2e848358b02))) (q (q (w 0x20f60d085cd106a 0x140430448498b46 0x115423b856509de 0x19b42e888170bca) (w 0xacc1818575045e 0x86c2c0805f0e0a 0x19c22bac83d0302 0xa742c6831700da)) (q (w 0x1d342e785750352 0x209c2e688490302 0x1d342e745758ba6 0xa74338858c8c13) (w 0x48433547058b9a 0x188c2c0844d0b2e 0xc5c2e087050352 0x18242e8804700da)))) (q (q (q (w 0x86c2e6871b0e9a 0x1374424818105de 0xdd41d042ef8aea 0x131c2ac83b90616) (w 0x83c1a2841f08ae 0x20c402847b064a 0x13cc29f855d010a 0x200c29c85330af2)) (q (w 0x18242268063062e 0x60410d85810bba 0x17442e985cd056a 0x1b7a041c2ef097e) (w 0x1704237830304a2 0x6840d484cb09ba 0x86c2e984bf0106 0x1bb2041c2ef056a))) (q (q (w 0x16433e420f8186 0x16617782b50106 0x174a041c12b0011 0x221c17042ef904e) (w 0xc2e40b84610426 0xc962f085630375 0x20d21a2c3651005 0x17342e881bb0496)) (q (w 0x1134298858086eb 0x17342e886090bca 0xac43db8309045e 0xc1a1d0c74d00b2) (w 0xe8402c87bb06ea 0x16602c87bb064a 0x168a192c26b0011 0x168a0c2c581030a))))))))) (q (q (q (q (q (q (q (q (w 0xdd62b8850102da 0xe860d085dd0ba1 0x12da22bc1830b2d 0x15ac04284b901f2) (w 0x20142b2855f09e6 0x944226408586ca 0xac43a840f98376 0x12de02c85ac86cb)) (q (w 0x12d40d587650011 0x1a7407080ef01ce 0x12dc40a82ff0f86 0x1e0c15881ba85ff) (w 0xbfe40a82ff0606 0x1eec18282b10615 0x11c26e42ff85fe 0x11e177886905fe))) (q (q (w 0x1a0217fc6c70e11 0x5b419784fd01f2 0xdfc01180bd01c2 0x17442d185e500da) (w 0x98c30e822f00b2 0x1640c0830305fe 0x212070c0470b5a 0x17943d18063094a)) (q (w 0x17542c681bb0b02 0x6040d083a10ba2 0x5b405e871c810b 0x129425c85710a02) (w 0x6ec2f2806d0f46 0x3e62e885d50b46 0xaac15982b1010a 0x16b402c80e1053e)))) (q (q (q (w 0x2160c0804709ba 0xc12070c0e31049 0x92c0c440e3810a 0x168c0dd80f90b1a) (w 0xa7c3dd84dd060e 0x38c15880e10566 0x16b402c8047010a 0x8fc184404790d2)) (q (w 0x1d3438d804680b3 0x2160fc81ba808f 0x17b2070c0711189 0x191c36440e38552) (w 0x6643d540f984da 0x9ac07386bc8333 0xc260ce865281cf 0xba2185c0770de1))) (q (q (w 0x1c7a101c203028e 0x7f448b432f867e 0x1c19741fd85ca 0xe8619282e2865f) (w 0x12d605781a3021d 0x1bca25bc43f09ad 0xf9a279c471040e 0x11c4070453187ea)) (q (w 0x29c05484a281c3 0x2a609c815c814f 0x17d2191c32b0645 0x1a8a195c60f0466) (w 0x15f42d045598702 0x158e07587348abf 0x24410ac21500b5 0x16bc2d94575811a))))) (q (q (q (q (w 0x7400c83b48afb 0x16340c485a28b43 0x16340ca85808b5f 0xb1435b8844832b) (w 0x16616180588bc3 0x168a2fac31b0c25 0x18262e28597030e 0x442309c63d02d1)) (q (w 0x214a30ec0af01aa 0x21a42d6462388b2 0x194e07787588c8f 0x156a0cac1950b89) (w 0x161c17e455b91ae 0x21613380848cfb 0xb8a340c7630ef9 0x1a1a042c2e5010a))) (q (q (w 0x1a02096c12d07fe 0x89a340c763122a 0x8bc408468783da 0x19a615286688d47) (w 0x1ade2eb81bf0b75 0x19d231ec63d0f71 0x18f2363c061046e 0x1a8c17e46c98182)) (q (w 0x23e1b5808e8d47 0x2044133823f0375 0x1e7a1b5c20505c2 0x20c414c46df83d2) (w 0xa6a378c1bb110e 0x136c37881c11046 0x2400c822c8de3 0x166a379c26b052a)))) (q (q (q (w 0x2ea2afc58b0abe 0x6c0ed458b837e 0x1c26030816c8e0b 0x18b603082370c59) (w 0x1c2238ec2830595 0x6f4280829b017a 0x1b4402850f0aca 0x1f942ef816a8a1f)) (q (w 0x51c0fe471f8242 0x1d46476816c8e6b 0xe400781df0419 0x5ac110821f012e) (w 0x9e428084ef02da 0x3c01c84e683bf 0x5ac110821f012e 0x1b42d585f70f72))) (q (q (w 0xbf40ef82fa801f 0x2540b441df8a4a 0x22c204ac0bf01f6 0x55205fc52509de) (w 0x15fc049420d8166 0x42c05c47598222 0x5740ad839704fa 0x1c17282e3007e)) (q (w 0x67c0bc403f826a 0x57600a84dc8217 0xcba105c4db0415 0x1c4380432f87fa) (w 0x3ac072800880e3 0xc5c20d85ce872f 0x23e23b1c4db062a 0xb2446a47658242)))))) (q (q (q (q (q (w 0x1e8e41887868efb 0x16ca261c3310985 0x15f23e1c589018a 0xebc260457d8b0e) (w 0x161e1ec84dc875f 0x17142e085270b2d 0x201641884c48fcb 0xe8a022c1c10089)) (q (w 0x105a0e0c3bf0186 0x136c43f803110da 0x17ac0c586da8063 0xe7c1af45eb8a02) (w 0x22221cfc53702de 0xb0c37448258562 0x53c00c8110906b 0x53e01380930122))) (q (q (w 0x1222291c52302d5 0x2042244c42708d6 0x108a408c1f90472 0x741904423857e) (w 0x130438e84c6803b 0x19541e583928643 0x183c03687bc8983 0x1c14113471d8466)) (q (w 0xff43a647058452 0x7dc03687508f7b 0x21260558274907b 0x84410b87190f45) (w 0x81423886a290a7 0x117c19e865e8d47 0x21760dc87868cbf 0x20441b54865840a)))) (q (q (q (w 0x1bac269436b88e2 0x21b642d88169023 0x8ac20c83270039 0x11b421381c50912) (w 0x8bc20f85ee803b 0x216a115c4870906 0xf74250432788b2 0x99c25782e309aa)) (q (w 0xb8c1ee84a288db 0xc140f484e0890f 0x1a940ed4489860e 0x1241f341db845a) (w 0x19b4181404987ca 0x12be0c385268947 0xa5411680430de5 0x170c15285be845b))) (q (q (w 0x17be24586a68a4f 0xa42352c2430fb1 0x136c383823903f2 0xe9c1c483768523) (w 0xb5410e4377874a 0xe2629284ef05f6 0x1a9e24082d70d21 0xd3235dc2330d75)) (q (w 0xfd44474347868e 0x1bce0d1884e869b 0x189647581ed0c49 0x452323c06d0c8d) (w 0x189c1c380a5013e 0xc3401983cb0592 0x17d2019c431061e 0xa8c405409f861a))))) (q (q (q (q (w 0x8a40f08604814b 0x1e1a114c20508e2 0x12222fac4d50dd6 0x15b2313c30504f6) (w 0x44e08781130666 0xb8408d81f70901 0xd8c19d456d85c6 0x202e098815486c7)) (q (w 0x1ac22b6c2330ad9 0x12542a5448d891a 0xd8c2ed448f891e 0x12cc22f84c886c7) (w 0x18b2264c2c10292 0x11c4420454b831a 0x21ec14a86048bb7 0x562316c293064a))) (q (q (w 0x23410a83f50272 0x2241fa80a8842b 0x2261288215035a 0x168c2e6868d0b19) (w 0x15ec2d780a98b9e 0x21ec0fa85ad0112 0xcc41dc889b061a 0x95c24881aa8113)) (q (w 0x12fc4818303060a 0x22441581ba83eb 0x9b4198882f080e 0x4c07780e9052a) (w 0xa4c31684db0042 0xc9406e830f0172 0x20aa009c25f04d6 0x10c421481bb080e)))) (q (q (q (w 0x136c1368013098e 0x1712009c25f0526 0x2262c685a30316 0x1bbc18984b110ad) (w 0x9b4203801309b6 0x10ac3d781ba8173 0x97c00980b9105e 0x4e1928021052a)) (q (w 0xfa42a9843b09a1 0x11241f640b987ce 0x2e444c838705ca 0xe4c26786dc8173) (w 0x135c3b384d4842b 0x137405c82df042a 0x374149826b04da 0x4e192801301de))) (q (q (w 0x2e61e083cb01e5 0x9b4076813f065d 0xfe401f413f8026 0xc04080b8807f) (w 0x541fd80f2842b 0x117c48681ba852b 0x12c426384d70eee 0x4fc12f8215098a)) (q (w 0xcbe149826b0026 0x180a1f3c6570025 0xf9c16f81fd0862 0x9ac10a84c7065e) (w 0x7f609f82930026 0x174210ac06d0b49 0xfc0d5432f889a 0x7b442f81070172))))))) (q (q (q (q (q (q (w 0xc0c0018735036a 0x9ac1818893060a 0x4e149813f0026 0x205201fc1751205) (w 0x205a05cc26d056a 0xc0c10b889303ea 0x6d412f826d0172 0x1bf205cc291002a)) (q (w 0x2e440a82b5007e 0x23640d5403f84da 0xc0c34e88930026 0x141c1588015060a) (w 0xfc12f81bb104a 0x196c2f480088027 0xfe00987310532 0x2e615882ab0375))) (q (q (w 0x4c15882ab0c65 0x136c3c24013807e 0x41e1ea849c807f 0x218209fc2b50e0d) (w 0x13ec2b584bd007e 0x170410780fe807f 0x5d4355859682eb 0x179401f83fd0b46)) (q (w 0xc1c0c0858d0baa 0x7ec113403f8472 0xa7c159803f039e 0x8e426d85d10e0e) (w 0x8e41cc813f0026 0x209432481ba807f 0xfe00982ef007e 0x4fe0f086df10cd)))) (q (q (q (w 0x6ec25f8303057a 0x1d4a0bac2b50026 0x1dbc27e88f10a6a 0x160422685af0e12) (w 0x16b403685d109b6 0x168c1fd85cd0186 0xfc00a858d07fa 0x7d4125830283eb)) (q (w 0xad43fd8175056a 0xf5c2b3417582ea 0x2a4177846109ae 0x165c0c183fb053a) (w 0x54355806d0b1a 0x1edc2d741838b5a 0x72440f41f58302 0xe9403680a9062a))) (q (q (w 0xfec29f829d0b9a 0x136c0b482ef09f6 0x168c0c181bb03ea 0xff400985ad02ea) (w 0x3fa107c03f002a 0x542c6820f0186 0x6ec30385970242 0xff42d181830172)) (q (w 0x4c01f81750b82 0x107c0e48762841f 0x173428780a90ce2 0x17c1fd844d053a) (w 0x7d410785dd0b02 0x17440c180b90376 0xff42d180150b1a 0x4c01f85ad02ea))))) (q (q (q (q (w 0xd9420285488307 0x7d43fd81ba83eb 0x2e20fac0130306 0x60c05481f5085e) (w 0x1b41fd8015053a 0x16b40ba83fd0b46 0x1cf42d740b9807e 0x540c183fd0302)) (q (w 0x19e205cc0b9007e 0x2f40bb85a30af6 0x9fc14b8299037a 0x60442c822f04aa) (w 0xaac2d687bb0f06 0xe920bbc03f0172 0x1dd434f4183818a 0x69c25141f585c2))) (q (q (w 0xbfa0d3c2ab0f76 0x97c15580130e9a 0x7f414d420f8f06 0x10f424384d68523) (w 0x1374306826d088e 0xa66036856c8527 0xa5a144c2890c1d 0xde43ef42918522)) (q (w 0xf0432942b1861e 0xae414842b38626 0xff414a42ff838e 0x52c093429587d2) (w 0x3ec16b8037001a 0xbe40b6809501fa 0x1514292850109ea 0x30c0c586d90746)))) (q (q (q (w 0xde0bb8046801b 0x180204ac5310c11 0x129c24e40fb87f6 0x49e237882081fb) (w 0x39a0a5c3fb0ab1 0x4a40cc40e7800a 0x6661fe87be82ef 0x29217cc4730f99)) (q (w 0x61c38f40a58316 0x53e0d1814e861f 0x72116c2df0459 0xfec158401d8486) (w 0x6360c686c68563 0x3da1ccc2af0865 0x4bc0cb40998132 0xefc006419787fa))) (q (q (w 0x21dc0d28488801b 0x841d680f287af 0x6f420d82610536 0x11dc110841f0bca) (w 0x179c27e867f0a16 0x8bc22a85a300da 0x1e0c26981a10302 0xaac26d87b30f76)) (q (w 0x17440d38597002a 0x16b42e080b91012 0xdc0238013007e 0xde01e86148043) (w 0x6dc01082b5027d 0x10ac43e8364807f 0xfe01f8021056a 0xe640dd870704ed)))))) (q (q (q (q (q (w 0x8415a879f007e 0x11e3b78020807f 0x8425988e90efd 0x1d3205cc047007e) (w 0x8401f80b902ea 0x1b7426b403f808e 0x6ec172860d042e 0x1374112820f09c2)) (q (w 0xfc148801303c2 0x12fc01082b5008e 0x115c2c640138042 0xfe0d2864a8043) (w 0x11e17c81ed0fb1 0x2e60c088450111 0x1c3209fc1fb0e09 0x542d7417583c2))) (q (q (w 0x78629385b0834f 0x60423f864b034d 0x83e226835a834f 0x70e12084db0385) (w 0x1872112c0d50969 0x1b42d142618786 0xaae03685a684ef 0x5b42d6805d0451)) (q (w 0x62438485808453 0xfa41c683ec8313 0x112c1098452856b 0xd3e1a7828e85f3) (w 0x199a1b2c4950745 0x10b418682ef0d9a 0x16b21c6c603061b 0x12a4314439988e2)))) (q (q (q (w 0x21a411985ac875b 0xe9c2e887c308ee 0x15542a785430aba 0x10042e783170816) (w 0x232c15782c10d42 0xeb42e683730376 0x1b5420f87e90852 0xbbc25386670caa)) (q (w 0x16340c887e48583 0x151429285970b8a 0x16e4062858e87cf 0xdcc1f387690746) (w 0x6dc211877f075a 0x1a821f3c29f05de 0xf9c0dd82b90e06 0xf1419885cd0726))) (q (q (w 0xb041dc85f3079a 0xbbc253838d08c2 0xbbc38c84550c06 0x64c2c042c187ea) (w 0x1aba0c9c5970b8a 0x9643b24331867e 0x195436a83ac867f 0x15ec054438d894e)) (q (w 0x110404988230b5a 0x6b4003871903b2 0x229430f86df0172 0xccc1c983ad058a) (w 0xe341dc857f0796 0xfec26d840511be 0xfc41fa84a7020e 0x18a4301830d07fa))))) (q (q (q (q (w 0x2a617782c107aa 0x2e60c0805910e9 0x2a617780a908c5 0x16ba022c2430089) (w 0x4cc0ac40b98172 0x2bc4054107815e 0xc5c066851483b3 0x18c11a85e28583)) (q (w 0x45c140811085df 0xe3625386d4861b 0xe7a114c9070451 0x4c361439f89da) (w 0xe361c681ba875b 0x1b9a0e4c1c90521 0x19140b743c58486 0x141fd838287cf))) (q (q (w 0xb9413384888707 0xc3c2e0426785c6 0xc3e2cb85a30b8a 0x1d521f4c405014d) (w 0xfec18c85f30f6a 0x165a18cc46f080a 0x23e42d141918322 0x11bc40f440b8b6e)) (q (w 0x108e1fd87d28837 0x1f3c0dd86df10a9 0x10be25384c08853 0xc4a01ac1f30069) (w 0x1c9a218c7c90be6 0xcb41bf836d0fce 0x38e071858c86db 0x10ce3fe81d11181)))) (q (q (q (w 0x105e20b81f110fd 0x7ce19a81f3086d 0x20da19ac0db0215 0x14442ea444b87fe) (w 0x2392226c5b70b1a 0x1400380a300fa 0xf5e1eb82e488a7 0x3043ca82a70de9)) (q (w 0x11fe470848888af 0x1e1a140c28102a9 0x4c10285db03ea 0x121e22184d683eb) (w 0x7e00f80190c09 0x60a248c2a70519 0x8143754183877e 0x1a942138484877f))) (q (q (w 0x7612184db003a 0x23ba213c0130b89 0xdc0bd448588de 0x12e417a847c806f) (w 0x106e20d85d285eb 0x56a23ec6a10ba5 0x1fd42e9449587ea 0x5340a181aa893b)) (q (w 0x9143e383bf09aa 0x8e411f81bb107e 0x51c3e34239911a 0x17442bb870a8947) (w 0x5cc19785a30b6e 0x128c00481d10c0a 0x46c3ed81f5080e 0x134c22a87c7040a)))))))) (q (q (q (q (q (q (q (w 0x8bc1b580130b9a 0x6ec41f8181048a 0x6ec1df8247047e 0x18bc11c4173847e) (w 0xdac43281730606 0x14e41ae41738026 0x4c0ff885c83eb 0x84425386828473)) (q (w 0x1b0a1b5c0130c42 0x4c182830710a6 0x95c34144a38372 0x6d400984d708c6) (w 0x67c0a182668953 0x17c1f344b58472 0x16dc2c08721019a 0x46c17082590b46))) (q (q (w 0x99c3eb8489053e 0x8e40dc85cd060a 0x12d40b980130b5a 0x9640ff82e084cf) (w 0x60425a85cd0816 0xf9e009829f04ce 0x16042d1805f1019 0x46c17182590b6e)) (q (w 0x5cc2d685cd07ce 0x99c0d48181096a 0x1142133c013053e 0x135c2698775092e) (w 0x19641818211042e 0x6aa133c23904ce 0x92c254814d0f32 0x128c0b983030ff6)))) (q (q (q (w 0x8e4133836b05ca 0x6e446f82ce86d7 0x8e4133836b036a 0x110421442398026) (w 0x4c38c88e30d42 0x1fe2133c4bf0472 0x8e40dd885504a2 0x99c00987870912)) (q (w 0xe4a1b5c4b3059f 0xb3e1b582cf04f6 0x2de1cd809b016d 0x6aa142c2bf0509) (w 0xa140dd885504a2 0xb8423f814d016e 0x8e41b582cf05c6 0x21242218198816f))) (q (q (w 0x53626980130f0e 0xc0c18281a104ad 0x1b940a681b704f6 0x114a0a6c4bf09a6) (w 0x68437287e105be 0x53425987870912 0x99c0b98013016e 0xb8c3728684816f)) (q (w 0x99c00987870912 0x1e040dd885504a2 0x17420a6c239016e 0x173c2db858105de) (w 0xfaa12bc32f0b5a 0x1e1c0a6884905be 0x99c05b84d70f02 0x10f42c340b78026))))) (q (q (q (q (w 0x216c418868b09aa 0x4c18286c30506 0x1084226414d816e 0x175440385cf0ba2) (w 0x173435685b6850b 0xc5c1d242cf8026 0xa9c14685170a86 0x201c2e785b70b1a)) (q (w 0x2dc14e85ad0baa 0xb3c0b980130b9a 0xb7e00985b6859f 0x1c2c2c2848f0b51) (w 0xa2c12c82e30236 0xe942a285010a32 0x21b42208419062a 0x11bc09385d30f46))) (q (q (w 0xc0c14f81e303e2 0x168a177c01304a2 0x6f420b436b8c26 0x216c08d844106d6) (w 0x60414f868b1062 0xdae23781bb0342 0x20f417283d90be9 0xdac181822f0e9a)) (q (w 0xbbc2d681bb08da 0x6040d0829d0abe 0x8e405b82cf05be 0x168c00985cd02e6) (w 0xc9c181436b8342 0xbbc0dd836b04aa 0x17340d0829d0abe 0xb3c00980b70472)))) (q (q (q (w 0x6aa16fc18105be 0xb3c05b88d90f7a 0x57205bc14d05be 0x95a0a6c0b702e6) (w 0x4c0a685cd08de 0x18bc18281a902e6 0x53423480b70472 0x53606685b6816f)) (q (w 0x5fa0b9c27f10b1 0x205a0d4c3ff0fe2 0x18a42e942398916 0xb3e1e0841084ff) (w 0x174a16fc3c10f59 0x7c408c42ef8706 0xb2a0f8c1f3086e 0x119c409842f002a))) (q (q (w 0x6ec26a84d3042e 0x85e1fd826709b6 0x174a022c2b70089 0x117c16f42678cc6) (w 0x2a415f8149016e 0xc9e0318580856f 0xc9e19381a104ed 0x174a1b5c37f0ba5)) (q (w 0x9a42e9426384c6 0xdfe25585d284d3 0x174a1c1c49f0ba5 0x10142e9439b8942) (w 0xfae30b85d287cf 0x9d2202c49b0ba5 0x129c2e942758916 0x104625685d28817)))))) (q (q (q (q (q (w 0xe1a1bec37d0ba5 0xe142e943878916 0x9b613685d2870b 0x101a20bc4ff0ba5) (w 0x1b4c2e944078916 0x10a638985d28833 0x174a217c7230ba5 0x17fc2e9434b8696)) (q (w 0xf3e1e785d2886f 0x174a139c2730ba5 0x122c41d427184e2 0x11362458814887b) (w 0x174a228c6610ba5 0x1e9c2e942198432 0x119e3b685d288a7 0x174a236c60d0ba5))) (q (q (w 0x1d1c2e9447f8e32 0x123e45d85d28913 0x174a24bc87d0ba5 0x1fbc2e9449b8f2e) (w 0x128638b85d2893f 0x174a251c8af0ba5 0x16d42e9432d865a 0x12a63b085d2894f)) (q (w 0x174a255c48b0f11 0x118c2e944ad8fd2 0x12d632a85d288c7 0x174a25cc7c50ba5) (w 0x122c3c344bf91c6 0xda61b485d28983 0x174a1c7c48b071d 0x122c37d44cf8dc2)))) (q (q (q (w 0x3e607c85d289eb 0x174a137c26f0ba5 0x3ec2e940a7814e 0x13fe36585d281f7) (w 0x174a042c0850ba5 0x19a42e9450791be 0x144647f85d28a1f 0x174a07ec0fd0ba5)) (q (w 0x122c3f045179196 0x49e09385d28a4f 0x174a019c48b0065 0xd542e942938526) (w 0x150e245885c86ab 0x174a15ac48b0569 0xe342e945498d02 0x154e3d885d2871b))) (q (q (w 0x174a198c3310ba5 0x1f3c2e943198632 0xfa61f485d28aab 0x174a218c4310ba5) (w 0xdb42e945598d9e 0x122e245884886db 0x174a211c4230ba5 0x1d5c2e94485890a)) (q (w 0xaee15d85d28acf 0x64a10bc2170ba5 0xccc01241298252 0xca619483d30752) (w 0x4f609e83810691 0xc03c820703b5 0x18ec0b7407988e2 0x20e2b1808283b7))))) (q (q (q (q (w 0x120a103c11b0f8d 0x8aa196c4ad065a 0x11a42ea85c50c9e 0x178c1f385ce8457) (w 0x8ac1b0858100c6 0x134c252832d0b9a 0x93411e81930b5a 0x11a43a0822f049e)) (q (w 0x180c1fa8465050e 0x6e427086988457 0x8ac3018623036a 0x119423f846509ae) (w 0x101c22e80a88457 0x574190424f8456 0x1ca4428857f047a 0x6d4143824f08d6))) (q (q (w 0x13d42328603085a 0x8ac2f788830456 0x8ae39f842482bb 0x168c010862f0601) (w 0x4c12a85b702ba 0x8f60c08609030a 0x8f2127c0df0011 0xfd4010423d87ea)) (q (w 0x16340c885c484ab 0x209a190c3f50323 0xc86190832d816e 0x158c0a086650011) (w 0x604190814187fe 0x165a12ac2550b46 0x9542c0858d031e 0x1ce440c425587ea)))) (q (q (q (w 0xffc06d810b0f3a 0x36c08583dd0996 0x61412a832d07fe 0x6043d4410b8326) (w 0x42c12a86090643 0x29c05184a684ab 0xc4a053c273093a 0x116c22c842f0456)) (q (w 0x27413a422b87ce 0x276171815904fa 0x1312015c02b021d 0x12f2087c3b91012) (w 0x40c37442738c86 0x9641c1433382aa 0x6f418a8413069e 0xcce0d283328693))) (q (q (w 0xf0c02881a502a9 0x3c407b8105026e 0x1ba2028c0130006 0x4c00180f10212) (w 0x464360862e820b 0xc07881a5020a 0x1252082c0510026 0x14c2027c1a5009e)) (q (w 0x104199410986d6 0xc0a982948083 0xdbc1d5833682a7 0x1040a9815b0e76) (w 0x540f688790202 0xc0405981bb047e 0x3dc02781a50206 0xc078810500a2))))))) (q (q (q (q (q (q (w 0x1ba2020c1370026 0x3c40d280410c22 0x1242020c0130006 0x184107404f818a) (w 0x12941cd40518b02 0x12bc2ef86ec8167 0x1b22078c187019a 0x17142d188070546)) (q (w 0x3de04485b70b1a 0x6e415788950521 0x40e11782f28203 0x2da082c2a505fa) (w 0x11c43c241378f0a 0x20ac02381ba82a7 0xf9c23982050952 0x6e619e87a0808f))) (q (q (w 0x1712107c0d9032d 0xfdc26c4295816e 0xbfc0dd4333872a 0xa6c11682e4866f) (w 0x8bc291829f052e 0x814302822700ba 0x73e23881cf084e 0x62e0c582a30c79)) (q (w 0x3ac0bfc07302fd 0x197441342278286 0x225a116c3fb00ba 0x16742d6429787b6) (w 0xa6e11681530996 0x1cdc1da831b0011 0x2044268838f0782 0xa5c224843b0296)))) (q (q (q (w 0xcf414d83fb09ba 0x15d419381ac8297 0x101a14bc05d0af6 0x181400485db03a2) (w 0xc4c1bc864c83a3 0x27c0148296864f 0x204193857b0c36 0x1a6c0e885ad045a)) (q (w 0xa6c0a5834d00ba 0x52c34d800907f6 0xba20a5c3fb0536 0x51434d80a30892) (w 0xfec41387850012 0x9dc2d641d18296 0x52c0e880eb003e 0x209a00fc4cb0b82))) (q (q (w 0x2b200fc01f1186 0x6d409f40ad86f6 0x52e26d8842827f 0x131a0e8c3e70e1d) (w 0x52c10284170d0e 0xe0a116c1b509b6 0x6f41f381270ae6 0x15ac145828d04b2)) (q (w 0x1bbc218429789d2 0x11bc1f383fb0ab2 0x11f438d84368537 0xc7c18c841b03a6) (w 0x74e1f383fb0006 0x133a174c101066d 0x82c09f43199166 0x22cc3c9413f89b6))))) (q (q (q (q (w 0x174419781bb08f6 0x82c1878247047e 0x19fc0308015045e 0x484396882709fa) (w 0x16042d185970b82 0x1072105c3fd030a 0x173c18a83e7038a 0x136c2e8872b068a)) (q (w 0x1cb427e853500c2 0x1fb42e7423f8b02 0x18411f801d0c4a 0x160439684fd0a6a) (w 0x1164115867a803b 0x9a4004422b89b6 0x10cc27982f90912 0xd142e7833907ce))) (q (q (w 0x7411585d100a2 0x13f429a88270416 0x2a409080610e5a 0x168c2e085970b02) (w 0x6141fd85cd09b6 0x1f9200ec01507fa 0x1ac2028c5c50552 0xa9c12c825d0166)) (q (w 0x14400985b708ae 0x18fc1ba851d06e6 0x175403081210b56 0xa742e085970312) (w 0x742d180c30152 0xfec2e683fd030a 0x1462c0801d0b1a 0xae43c581e70521)))) (q (q (q (w 0x2ce103870a80c3 0x7fc23083df0955 0xbfc08081bb0eee 0x626060818a8203) (w 0x1af20c5c1ff0981 0x28417741e78436 0x82e1f582e28143 0x102115c3fb0ab1)) (q (w 0x842d14041800e 0x8fe00986be8043 0xda2123c3ff0ac5 0x11cc219425d87f6) (w 0xa461fd836c84d3 0xda114c0c30451 0x14040594037800e 0xbbe06683a50a8a))) (q (q (w 0xd1a17cc4df0a51 0x18c10f42ff804e 0x2c425d42318462 0xff418540b1854a) (w 0xc3e1f3849e8617 0x72209ec0e50279 0x2e20e4c2bd0572 0x35412740b98482)) (q (w 0xae64378008849f 0xaf606f80270619 0xeb218fc0b50625 0x209a193c3f50aa6) (w 0x9ec1cd433785a2 0xfec04142838506 0xa0401b40838896 0x5e40bd8397007a)))))) (q (q (q (q (q (w 0x604097819b07f6 0x20643628008806f 0x91c1fd82d10276 0x63c0a08580807b) (w 0x16340c080370b2e 0x4ee0c08306806f 0xfd407d84b7014d 0x50600982d1066e)) (q (w 0x1340aa827d0cb5 0x9440dd891b0572 0x10f43d241558496 0x5ee00280130272) (w 0x201c10e85130519 0x15540fb81d30b9e 0x1754153815502f6 0x304117801311c2))) (q (q (w 0x16342d681bb0b46 0x17020aac24b04a2 0x60409d81550282 0x54c01b80130b6e) (w 0xdc2d780370042 0x1060208008806f 0xc8401b413b81be 0x61443b80368283)) (q (w 0xac0dd41538282 0x102015c0df0c5e 0x5040c2803701aa 0x55631a81848083) (w 0xb400b83b10625 0xac02b83c30222 0x5640af815501be 0x61401b818107f6)))) (q (q (q (w 0x20a2015c1530282 0x18ba016c3c701be 0x55408983070e8a 0x1cec1f9802d0082) (w 0x5040c280370302 0x1f74180402b8056 0x4c2db818102ba 0xb601b815310d6)) (q (w 0x45c1da80170069 0xb1c3bd813b07f6 0xac05781810792 0x5e0a08185006e) (w 0xd601b80df0081 0x6ec1eb81510c6d 0xdac1db4041906a 0x6fc265840f062a))) (q (q (w 0xd41fd805f046a 0x17942e785c10b02 0xac02085a30ef2 0x60401b818502a6) (w 0x17440a080130b6e 0x6043378017005a 0x108c03e401782a6 0x604318804308e2)) (q (w 0x1e1401b83fb066a 0xb0c0f5402b802e 0xb604d81bb0fa2 0x18bc0dd819b0d1d) (w 0xcd4318804300fa 0x225a01ac63707f6 0xd41ee810b07f2 0x1f5406d83fb066a))))) (q (q (q (q (w 0xac0c08037002e 0xd602c81ba8057 0xdc3ea802b0c96 0xb4004402b8302) (w 0x1f54015824709f2 0x604318804301b6 0xdc1fd8017066a 0x5c0cb8192802f)) (q (w 0x22a015c0eb00e6 0x5f2016c09106a6 0x3ac0c083fb0056 0x60412381948057) (w 0xf0a015c02b002e 0x3ec044887505fe 0x86401580170302 0xf1c04440378846))) (q (q (w 0x182410c80370e76 0x1cea01bc02b002e 0xfec0448609013e 0x209a020c02b002e) (w 0x5c30480370272 0xf0c02a815b0056 0x21d430480410302 0xde00b802b0112)) (q (w 0xc4c0dd831b0d11 0x232020c05500a6 0x45c05a80410b42 0x9c01b82bd0222) (w 0x224304887501be 0xac00b818107f6 0x10600b8088806f 0x10e015801710e9)))) (q (q (q (w 0x5c02180270111 0xd4426b40438056 0x2d404f831300af 0x22402180df0222) (w 0x5c1fd80370c12 0xc4c1f9802b0302 0x44405a83fb013e 0x224021818101be)) (q (w 0x10e00b802b0c12 0xdc1e1857f00ad 0x5c01580890086 0xe0409980948057) (w 0xde00b860907f6 0x10e1fd86d70625 0x42202bc84d0b89 0x1040c8812f104e))) (q (q (w 0x129a020c01707f6 0x10406d802b09e2 0xcc40044041904e 0x1044138609006e) (w 0x2201bc02b002e 0x60402981d90bf6 0x182404480370056 0xda020c01710ea)) (q (w 0x5c304813505ca 0x14e01b8209006e 0xbc11281e90eb1 0x2bc10681570376) (w 0x14c004813101aa 0x22401b802b0302 0x10400b88750c12 0x6ec13280ac80a7)))))))))) (q (q (q (q (q (w 0x2bc379802f0626 0xf0c130813101aa 0x14c02680550012 0x22430488750082) (w 0xdc01580170302 0x60401e81928057 0xbe01b802b002e 0xbc09680830329)) (q (w 0x60400b80370056 0xae0f6802c802f 0xcea016c45f0851 0xeca000c0010a5a) (w 0x2a2017c38101ca 0x52c4804037816e 0x2a414e403d8cbe 0x84c236404187f6))) (q (q (w 0xf7424d404d855e 0x134c02682170d16 0xabc1b884c4809b 0xf8434584c480a7) (w 0x1daa02ac49b06fe 0x18cc13580090202 0x10402981bb0e6a 0x14e1dc83fb053a)) (q (w 0x1e043d683d90d15 0x1640c581ba80b3 0xa7402980a90772 0x1cbc2d6405387f6) (w 0x1e3428e803d0ba2 0xa542db85ab0962 0x168c05480610452 0x173402986d507fa)))) (q (q (q (w 0x16341fd829d0772 0x91415f810e807b 0x69c2f083070376 0xff404480210b5e) (w 0xa741dc803d0302 0x102c026403d87f6 0xf40208463096a 0x1361dc83fb053a)) (q (w 0x1aca029c4db03a1 0x173c07b82f1058a 0x16b427d855100a6 0x1842db822d0452) (w 0xff42d18041009a 0xf42c6829d0772 0x6ea020c3fb0b9a 0x8428b85e1034e))) (q (q (w 0x1040c083fd0112 0xfec14e83b9007a 0x8141df8804807b 0x1363dc85ac8083) (w 0x241c36d82070b59 0x15ac29f848c80b3 0x1a8c48385ac80bf 0x13ec28f83fd0b46)) (q (w 0x17e01e82a900be 0x18621385d5104e 0x1ce02c83170c81 0x3fc03080c30b45) (w 0xd94145406187fa 0x15f4041c4e90a7e 0x16f402c80b709f6 0x157c2e685a90b86))))) (q (q (w 0x17c2e240598996 0x157c02c8827016e 0xfec01e80610b9a 0xcb4044405987fa) (w 0x1661fd83fd00b2 0x6ec230820104cd 0x17e00184b904ba 0x1ac42528373091d)) (q (w 0x17ac2a285710382 0xc4a030c2a904da 0x1bbc2088009063a 0xf9c02f84cf04de) (w 0x4843fb405f89b6 0x17341d286f90ac2 0x22e1fe85a307f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,342314804574240774),(6,36573216146142265327476761),(7,15238852603523117613087),(9,1581239),(10,14966702233),(11,1761313),(14,1004404981955240080),(15,14429347855),(16,86871888822305),(17,69521425950599285541626006),(21,70427492918818678030581896),(22,136903963287666),(23,999917878961758355),(24,614090803558139192279955792038),(25,9187428918740993122419),(26,7121253956603625078937),(27,16711860417),(30,14966521945),(31,869290946961055897),(32,1121515067021893807),(33,968390482211733654),(34,8892335046861966876825),(35,127006143799410),(36,67103500501862538332569746),(37,1085491767493902508),(38,1288125153087315990),(39,11437526309087280939033),(40,122608030023824),(41,9187519002831322685554),(42,9187482970184066965618),(43,111228259499267873108189231),(44,1117015313335869465),(47,1040454123563442290),(48,463044887513605116125365133337),(56,8781492448434943303819),(57,463020707779606087248250085398),(60,1035927981598695563),(61,8191142586633432539271),(63,95668115996815),(64,205),(65,127243685661941273557655574),(66,842269348861263986),(68,105563720712225),(69,552157830774265186523692662806),(71,594272881453273220781851115656),(74,8191300230212509450273),(76,7896026205551422775430),(78,66497819980831275630149747),(79,999917328266371207),(80,1035946122198278258),(82,2398324453952106733582),(83,1017931725769457778),(84,2039994),(88,7626953570371634206016490975977494),(89,86445095972907320600690719),(91,14362878139),(92,797233352654700577),(93,16624574905800796888285198),(95,1072111387911702669827462397966),(107,999886538719502471),(112,96768768483467),(113,376370346118227025904720535584),(115,8486470650642897944723),(120,26296534919090934823247901),(122,963870386017198219),(123,8486367065101011451951),(124,69520134534379144305754226),(125,120960709116018),(126,136904365981810),(127,1826902),(129,1974321),(130,11807001641209125330976),(131,990879889489076371),(134,8006751720834031911056),(146,1842004685268148230),(147,127558852329586),(148,7084265881867237064737),(149,999886538987937931),(155,15973490875),(158,127008022716563),(159,1035950522056958125),(164,16712040629),(166,100061396852759),(167,534852967607865303783185719431),(185,16174719155),(186,100617193595030),(187,8191178614880561422481),(191,8191070525740255682695),(193,12618117929805699014681),(194,86871888756769),(196,2398324453402820730905),(198,4169256925422543880209),(200,105563586494497),(201,105563586428961),(202,105563317993505),(204,115462278439071),(212,8486470663285670887574),(215,14966808749),(217,222104838832168),(220,8781668105313957822602),(225,1004398935513636999),(228,136904701305001),(230,824256600088977543),(231,69822365989283343435554842),(234,1121530461996646552),(237,16624574865262352122691598),(239,130868618266211813188427790),(240,9150449853955188408377),(243,8486326530504804843567),(248,614090803631881119930512515220),(249,136355549880457),(250,237499880882190),(254,1121499123834839191),(257,102816284008587),(261,842257801975742578),(263,100615985537177),(266,1035914782559297551),(270,11142297321521979711530),(275,8191322745461934268551),(276,86445095945885721292955673),(277,118761685434482),(280,1360122824748253201),(284,136355281010803),(286,132505983500321),(287,869296994677686418),(295,118207768879242),(298,995382389537398817),(299,8855473083362116239447),(305,100617462112370),(308,9150666051479267565703),(310,102816619585650),(312,102814673166450),(313,1544801199621603384),(314,819754100241612915),(315,10603585551),(319,136903291977842),(321,115461137539186),(322,74962256289190369471160367),(324,279794095989347741577211330592),(328,118211526918258),(329,122058341539954),(330,14362828864),(331,127247965455200005283831830),(332,56523849616816649693036575),(333,127008022642802),(334,136353804386393),(341,1080950779504091151),(344,14430150810),(345,75263823593769874975285383),(346,8191318250108308570227),(347,16711688373),(349,1121515066619011186),(352,31435871731103500308176927),(358,1116998273120780461),(359,75264487744112172197150889),(367,1121514518406955189),(372,1121499123834781831),(375,463042468444359171465726394399),(376,13208337187767973240879),(377,1974448),(378,7627097171416228316218063256559649),(380,3099395317538511470598),(388,8191196629278802469009),(389,788217356233130129),(390,7969808679346279465096),(391,8523341620242357043314),(392,136354006221005),(396,127007687352434),(399,918844285683703957),(401,128108541304966),(402,842273747645841542),(403,9150454343259487666290),(404,41210571101595367365678629146781139079),(405,34154552733070276633559054),(407,16107307089),(409,129756936446109),(415,443208830377710789114013671453),(417,1616854395612930118),(420,4949479931739378680936744920473622),(421,136903762042994),(422,122059348205725),(426,102816619380850),(427,1080969473349263407),(433,827043686792081221253765259274),(435,132505379938449),(437,14430134386),(443,103375628089502813068115986),(446,14295916658),(447,136905640812658),(450,14161174642),(451,963886882650996851),(452,1072087206259336866963938205728),(454,1121515066552057970),(457,9187577548526832779416),(460,1957934),(461,134154512908402),(463,129660504260977257531785230),(464,842273745968119942),(470,1116998822540869784),(471,75264635318068610969821394),(480,136903762043084),(481,119311441690777),(482,132506654728361),(485,136903761952921),(487,999920074092601458),(499,15504007282),(500,127003996086386),(503,14899912858),(514,124808731189362),(515,15436898419),(517,16712114290),(519,31435871654537908059422734),(522,4827785482278861670450123736801302),(524,1017935575871864946),(531,1499200),(535,15839436914),(536,127008157302898),(538,9150670557827942711496),(542,6899915549564329934963),(550,16644415603),(552,136904365719666),(553,134155586953330),(561,16711909490),(563,842274297670066290),(572,106114684493969),(574,136904365752434),(575,16712040562),(576,14508844018487257410519054),(578,1040449172807925874),(579,14765613227),(581,950359589014364275),(587,136904768422002),(588,136351992602781),(589,1121511768487010418),(592,136905036988530),(593,102816619536498),(595,118207835979890),(596,124257364779122),(597,129755929460851),(602,136903694680178),(607,136904701296754),(608,842273197957398643),(609,1121530462198112440),(612,136904768397465),(614,27381350458),(615,134155922456690),(625,26844479546),(626,222652312666118),(627,224851335921670),(628,3449143),(629,34155991687204313848217632),(630,3514655),(631,3547439),(632,10671579270),(633,15168037003),(635,10551929453569168900127),(636,106114483216529),(639,102816619257970),(640,3547423),(641,1918659564040838266886),(642,3285347),(643,16711524466),(645,3481903),(647,1042382087290659613793833115686),(648,1121512317907263602),(650,31435871654542306642878486),(652,3547447),(653,299616552525258930575983132742),(656,14764908653),(657,19647110820264355939172366),(658,3547457),(659,1103481976277581939),(661,8781695141208057913558),(664,122059884830874),(667,3514703),(670,3383639),(671,3449175),(673,842273197487636595),(675,1035943925054292115),(676,842269348122902642),(677,4169256927621567135761),(679,3383655),(680,3449191),(681,14765432946),(685,1072180897788982561040507330582),(687,963870386419859479),(691,15839174770),(693,3449209),(694,463043376060961994285355622414),(700,3383631),(702,1116998272919207993),(705,106114617442449),(709,31131869222130632009891854),(720,999917878961627271),(725,3383583),(727,86871620321313),(749,124258371461295),(751,2629919),(754,136354877808745),(756,12550594707),(758,299615645461891771489036132384),(760,1117012018828288152),(763,3383599),(764,13872496542763753201752),(766,36573843430029008950460454),(769,1810632),(772,105563720744993),(773,12550750235),(775,11806425149669892284448),(780,11437526296992653131814),(786,16174940329),(787,106114885968032),(789,132507124908234),(796,3383607),(798,16926990828142991851642902),(803,14898421775),(805,106114617548960),(806,122059885199560),(807,136352328237113),(808,106114953109664),(815,13758849199),(818,118208238706835),(821,2951794321361710825489),(822,1080963428250927248),(825,13208413754460270542886),(826,19647110820264355939139598),(827,116560246309013),(828,14508844000472858901004302),(830,96723215973969593341706272),(831,3481969),(837,102816753819802),(840,19647258394225192691040270),(841,13872496542762075086873),(842,13208332681418425950255),(843,1116981228944695351),(844,16175087786),(849,11806758476516061282336),(851,160950038534037874867708354574),(852,102816283967647),(858,1121528264047395029),(859,8855473083357954695207),(860,122059885076619),(861,4169256927072885145631),(868,16926990828142991851642905),(872,14899847322),(875,999917328870744214),(881,16926990841650492131688462),(887,15973761229),(888,67404514350054094482522262),(891,1826846),(895,100616656593031),(896,8781492448434943303822),(901,10551929453568162258970),(904,4169450606598088638534),(906,8191178615430451437703),(909,1974494),(910,34154552733070276901994527),(914,36573843362462369485094944),(919,96718234826095207838384153),(921,8781492448984833540251),(922,102816619495563),(929,968386083359547545),(932,842274846889312426),(933,1974492),(934,1892574),(935,15839518923),(936,14508844018487257410486286),(938,1071983720075436198),(941,1085489570417098953),(942,1121523315305160857),(943,1974487),(948,1540287703315832914),(952,71939646596776408078729384),(953,12550619275),(954,121509659500714),(955,1802413),(958,136901614207129),(960,16711909557),(962,1949911),(965,1121523865061089449),(967,65288746528717261354746001),(968,1292558934397468686),(972,12550750367),(973,87971601793166),(981,8191178615430451511443),(988,1288055334098952214),(992,12550750365),(995,12550791322),(997,87421443268750),(1002,106115020095641),(1009,999901932352168093),(1013,968361341193699466),(1017,8486502191235264069766),(1019,1810460),(1023,126447528566823),(1024,16376389843),(1025,1504258906229702670),(1027,126456051392551),(1031,864777994169081871),(1037,122059348205715),(1038,8781690634858845749382),(1043,1523827),(1045,130857051840685),(1046,15168037037),(1049,15503966383),(1052,968383331963191431),(1059,8523413698176957669511),(1061,122060555919499),(1068,1999089),(1072,117657945710681),(1073,136349643120727),(1076,1818799),(1080,842269347921715334),(1081,106114953126033),(1082,105563720646689),(1083,106115020071065),(1084,106114214731921),(1088,8191178615430451511449),(1091,842273747646120104),(1093,13872496542763753201720),(1099,8191349782456284315798),(1102,8523238036351483216022),(1104,968375087236694151),(1106,136901614297260),(1107,824254950418882710),(1109,12322888959833321889823),(1113,16443154546),(1114,14965727255),(1116,842270996987723910),(1118,12550791325),(1119,1040432681274515591),(1123,8781690634858845749391),(1124,16175055023),(1138,87421510402190),(1139,1288055334031802390),(1145,14206428078128464511811598),(1150,13208332681419566800943),(1154,819741997224288271),(1156,136903694655641),(1160,131945757810735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568178,get4 s2568178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x22c18b805f0b9d 0x1842e0800d06e6 0xf41fe85a30186 0xaa41fd85cd00b2) (w 0x3600985c50baa 0x4c02fc3fd0111 0x156c2b4400d801a 0xf9c20a40618ae2)) (q (w 0xdcc1a4408b89b6 0x22e04584cf024e 0x22c2f288590ba1 0x1a4c25e84a5083e) (w 0xff42d185c100c2 0x132030c5d5054e 0x10242e7404d8166 0xa5c25e804f0306))) (q (q (w 0xa9c2b584e90a7e 0x168c0268060809f 0x175402784fb07fa 0xf41fe855f0b6e) (w 0xfec00685cd00b2 0x2241938020801b 0x340c0805907fa 0x11341028748801b)) (q (w 0x14fc05883a28043 0x1632026c56b09d2 0x13e054800d801a 0x229444388b91139) (w 0x72439a81c905d2 0x16403985ce80b3 0x3401e804f035e 0xe4a02cc0ff0186)))) (q (q (q (w 0x1e0425983d90d16 0x13ea030c00d07f6 0x16dc11482a30106 0x6bc03081bb052a) (w 0x30c02c804f07f6 0x752027c03d01fe 0x18600683fb0816 0xf841e8868b0985)) (q (w 0xdfc02a849b0716 0x6ec02ac00d07f6 0xf9c295805280e7 0x14e1fd84db0856) (w 0x173c2d6831705dd 0x1cc02985b701ee 0x164054804f02c2 0xf601e800d01fe))) (q (q (w 0x1540da82cb00c1 0x3402c80a9007a 0xf602f86f7009e 0xfec01e80370019) (w 0x22fc438400d8b1a 0x73c01086f10236 0x11340068015040a 0x147432786a28043)) (q (w 0x842db80b30b56 0x1714413800d002a 0x861fe80ff0b46 0xde102860b02d1) (w 0xf2c3ae80410375 0x8405481af0cbe 0x1702010c00d002a 0x8430484cb117a))))) (q (q (q (q (w 0x861fe800d002a 0xde01b85df0d45 0x17042ed83e30f8d 0x101c265800d002a) (w 0x91423c40218042 0x84006803d803a 0xfc0d280348083 0x84020803f90ee)) (q (w 0x8405b800d002a 0x3c42cb402187f6 0x32020c5b70c9e 0x6dc0424045808a) (w 0x924423404f8042 0x13cc1c2800904d2 0x5401083e70632 0x2a4006801d001a))) (q (q (w 0xf9c41681ba80a7 0x15600680150042 0xfec0e281c30909 0x15400680150042) (w 0x76029800d003a 0x84029c3f50aa5 0xc200ec055003a 0x841fd83e7078a)) (q (w 0x740068015038a 0xb2421584968063 0x34010801d0062 0x22cc400839a803b) (w 0x113a018c02104c6 0x6ec0fd84610e9e 0x3400a84db0062 0x90407080088063)))) (q (q (q (w 0x19aa02ac00d002a 0x174418b854b05ae 0x17042d185cf0b02 0x15443a832f0b8a) (w 0x1bfc02280bd01a6 0x3400a8031114e 0x741fd85cd07fa 0x5412182f28063)) (q (w 0x154c3bb81bb001a 0x116010805107ea 0x16042e8814d0319 0x1142e285a30c9e) (w 0xc41fd85cd07fa 0x3409f8014808b 0x6ec010855280a3 0x193c19f405580a2))) (q (q (w 0x17042d185970b6e 0x182402a83d50736 0x22cc1fd85cd07fa 0xc401080510376) (w 0x840dd8053003a 0x14e00e803100a2 0x17142e080410b45 0xc41fd85cd07fa)) (q (w 0xfd40d181068083 0x70c07080090082 0x5402280530482 0x117c2504041801a) (w 0x12d4022c3cd0796 0x1443be8021001a 0x1040188051801a 0x5141aa401d803a)))))) (q (q (q (q (q (w 0x80c0e680090063 0x3400a802104da 0x5401080468083 0x1ccc1054047801a) (w 0x1c4380823b00ea 0x5401084db03f2 0x11c00e4053801a 0x193c45a8036808f)) (q (w 0x542e285a30b6e 0x7402083fd001a 0x11c0208050806f 0x152201bc037003a) (w 0x21d402981bb0386 0xdc3048139009e 0x5400e802107fa 0xf400a401d801a))) (q (q (w 0x52010c01d001a 0x8400e800d007e 0x361fd801d016e 0x5620184e70a99) (w 0x1d3200ec00d0e35 0xc7c0f84021801a 0x10c41f381270eaa 0xf600684dc806f)) (q (w 0x10641be83e9061d 0x20ca01fc00d07ce 0x3240b64041801a 0x13e25385cc808f) (w 0x2322028c00d10d1 0x14c42cb4053801a 0x1fdc3a54055801a 0x1aec2e840598242)))) (q (q (q (w 0x16402fc0510b5a 0x33402740598b82 0x8dc275404f817a 0x1c602885ac80c3) (w 0x3422c875b0869 0x10fc199804280e7 0x180c3268049067a 0x10e11586d70142)) (q (w 0x40c35382d505f5 0x16b40b585ab0a3a 0x14c2d6806d00a6 0x191a024c0590b82) (w 0x17c2e04059801a 0xa4403940498092 0xec000405f86d6 0x6401835f0682))) (q (q (w 0xd9a01dc0490b89 0x12622c8625085e 0x14ec299853f06ed 0x59409181250002) (w 0x5c2e6831702c6 0x103c06e88068003 0x7a42d6811700da 0x2540a7822f0482)) (q (w 0xe941d383b906e6 0x21d404480270302 0x17340b085cf062e 0x24203ac00d002e) (w 0x239c02e85ad0172 0x1d42a2850102de 0x21d404480270302 0x15bc2fc407582c2))))) (q (q (q (q (w 0xce426a839f094a 0x5c2e6837307ca 0x115402b4083801a 0x1504252867f09a2) (w 0xee404187690a36 0x534434878f0b5a 0x2240c080bd02ce 0x173418b816110ea)) (q (w 0xbd202bc00d002e 0x15ac2ae84d1094a 0x1c44299857908aa 0x148417a408386b2) (w 0x14f433f856908ea 0xf941b983a70a82 0x1d41b080830672 0x173418b800100ae))) (q (q (w 0x17042ea85cf002e 0xf3c42580090016 0x6ec02485d10bca 0x61c3fb85530eee) (w 0x58441388750c12 0x171400680210076 0x2e03580468003 0x201dc0530b59)) (q (w 0x84417940478152 0xeba024c6990096 0x341b5840b0696 0x33414d85cc8097) (w 0xa3a029c827017a 0x6e202bc22305b2 0x1d5440e83130006 0xfc0538057037a)))) (q (q (q (w 0x16b4009846f07ce 0x13f4274850b0b82 0x16b43dc806d09f6 0x16dc02988270082) (w 0xc4421840038026 0x14e1fa82548083 0x60432588770069 0xb6c16e80ba806b)) (q (w 0x5c2e680cd02ca 0x5bc16c879080af 0x15c036806b83b6 0x1bbc1898755037a) (w 0x17342db80cd007e 0xf9c2d68003002e 0x20cc009882708de 0x13a001c5c1001a))) (q (q (w 0x9dc2c5403f8236 0xb6c16e803f0b9e 0x10a01fc4cb02c2 0x4c02780a706d6) (w 0x173405e800302c2 0x10e265800d019a 0x1a4032825b0029 0x1794035828f081a)) (q (w 0x132c2e785d1100e 0x5a427d84e90aa2 0x16b4009803f0086 0x16dc054800300a2) (w 0x6042c140158026 0x1442c585ac807f 0x59416d82dd0b9e 0x5c2e680cd0006))))))) (q (q (q (q (q (q (w 0x10e00980150b6e 0xfc2d780350309 0x9dc035403582c2 0x10c01a85ad100e) (w 0x5c2e685b7019a 0xc0b08013002a 0x9342b381ba8007 0x132c22c82f304a6)) (q (w 0x60a001c5c10006 0xd6153801584e6 0x114407e80ab047d 0x10e00185a2807f) (w 0x225c45980db0759 0x8fc07d839b07e2 0xdac3328785088a 0x13e0068013014e))) (q (q (w 0x95c27c88790375 0x14600987d50ca2 0x1442c688610069 0x179402785cd062e) (w 0x209c2e885cf0baa 0x10e423f40358086 0x209c01a84dd007e 0x74006874d001a)) (q (w 0x1b5a01ac0130b6e 0x11141f6864d02e2 0x34053836b0f0a 0xa7418b8014807f) (w 0x1634009803f0b9a 0x168c34b85d5033e 0x17442f285cf0006 0xd4054800d0e9a)))) (q (q (q (w 0xe006871b104e 0xeda01ac00d0769 0x341f6403f801a 0x13e00681788087) (w 0x1eaa028c00d0da1 0x343264057801a 0x1a600683ee80cb 0x1fca035c00d00f5)) (q (w 0x3406b4075801a 0x20e00686b880f7 0x8a042c00d1035 0x340954023801a) (w 0x23600687148117 0x14c2048c00d1101 0x340bb4095801a 0x28600683088137))) (q (q (w 0x27a053c00d0b41 0x34149409f801a 0x2b600682b28157 0x1f8a058c00d0569) (w 0x3419440b3801a 0x2e60068226816b 0x5fa05dc00d0699 0x3401740c3801a)) (q (w 0xbe10d81d6801b 0x16b203ec21b00f9 0x86c2a3407780ee 0x34e10d87708193) (w 0x1fa035c06b0b59 0x86c336407f8436 0x35e10d80f881ab 0x12206ec21b01cd))))) (q (q (q (q (w 0xc2c2d640498436 0x38610d825681bf 0x173203cc0790b59 0x8f426b40e7802e) (w 0xc2db40f188b2 0x42d140038026 0xc5433940018006 0x183c287851e81ef)) (q (w 0xc14381e10b7e 0x3e60df85c30842 0x1c9207dc0030b89 0xe1414e805505d6) (w 0x15600484f10f96 0x18619780610b01 0x17342c6829d0029 0x1dc03d8054802b))) (q (q (w 0x173418b8061002a 0x17042e785e50f0a 0xa1c03c80fb054a 0x174400088270732) (w 0x13c06f812880ab 0x54035800901a2 0x173c2e885e5062e 0x5c07380fb054a)) (q (w 0x1e400180550302 0x562ea8001050e 0x3e410e82d90511 0x14742fb8233037e) (w 0xa942e785d10c1e 0x15600a882701f6 0xbe2030c2d30c31 0x19c1a183bb077a)))) (q (q (q (w 0xbc42fe80c7019e 0x8cc18b8515081e 0x173c2e888070bca 0x15407380fb054a) (w 0x562ea8015050e 0xd9c039403b8076 0x1164217805f06d6 0xc5405e803e80ab)) (q (w 0x544138054807f 0x173447e85ce80bf 0x41428e854f00be 0x5401d80490802) (w 0x155c47e405f81f6 0x15411785cd0712 0x17c2e185d905e6 0x124200882701f6))) (q (q (w 0xbda02ac0150076 0x8bc292851900c2 0x201c47e82f30aae 0xa1c15285c10b9e) (w 0x5401d80490802 0x175407d805501ce 0xa3401f8694802b 0xee0df86390a9e)) (q (w 0xfe28382bb0719 0xfc1e583f90059 0x840548014805b 0x126062804c802b) (w 0x34a02ac19d01e9 0x11bc0f9812703ca 0x78c0dd405f87ce 0x18608b830d059a)))))) (q (q (q (q (q (w 0xe1a033c23308ed 0x2540ac8391015e 0xa74071406b87ea 0x168a039c5d10b9e) (w 0x7d2023c003008e 0x1f43e54077817e 0x1604031807680f3 0x18e2e88233065e)) (q (w 0x8c1dc829f0bd9 0x242011c36b0456 0x1ec0ce807789e2 0x1734039831700c6) (w 0x174400185c50046 0x209c00a85b7008e 0x8e2ea80710b9e 0x8c07680d900e5))) (q (q (w 0x542db80470baa 0x2a403880030b8a 0x22c00440238042 0x642031c09b008f) (w 0x234031800300ee 0x8c2db80010302 0x83c0ca4063802a 0x8c2db80030326)) (q (w 0x60318001002a 0x2001c8ab0b45 0x23402340018152 0x2c200ac181032a) (w 0x2011c0430192 0x11e1688001803a 0x2031c1370001 0x97c00040778932)))) (q (q (q (w 0x23613280008117 0x204ac1ff0001 0x51c000409b8412 0x2be0a280008153) (w 0x2062c1390001 0xb9400040c78286 0x33e17380008193 0x138a068c2e30001)) (q (w 0x11c26640d3808e 0x3663cc8000808f 0x206fc43d0001 0x1a2c00040e38f82) (w 0x3d6443800081db 0x2041c0830001 0x21400040f98bd2 0x3ee2548000810b))) (q (q (w 0x207ec2e10001 0x35c00040ff8eea 0x37606e800081af 0x2050c0a10001) (w 0x130400041018742 0x41e3b98000820b 0x2084c1990001 0x20ac00040ab8156)) (q (w 0x43e0fe80008217 0x2088c3550001 0xa6400041138ada 0x4862a18000822f) (w 0x2091c4ff0001 0x128c00040b7816e 0x2ce0598000824b 0x2094c6a90001))))) (q (q (q (q (w 0x274000412b88ce 0x4b61388000813b 0x2097c3250001 0x2e4000413185d2) (w 0x2ee05d80008173 0x2018c0310001 0xfd424340018e6a 0x5c05b40bb8176)) (q (w 0x5600a81908267 0xc0a09ac0bb01c5 0x140a09bc27504f6 0x314304400b8016) (w 0x28c00280748273 0x34405b82750916 0x214221823880eb 0x852042c0d104ea))) (q (q (w 0x28e119821f043a 0xcaa042c0850191 0x4ee03882a50ffe 0x4fe2e6877d059d) (w 0x23cc06080cd0b12 0x7dc04a81bb101e 0x6fc2cf8051010a 0x1c403a85b30b8e)) (q (w 0x13dc2e641418192 0x1474307829f059e 0x87428685f709da 0x50e038823300a2) (w 0xbb408e811f0015 0x13b434884810542 0x1434036871d0b32 0x7740a180a30176)))) (q (q (q (w 0x2140fb80950376 0x32403881410466 0x173406584e48017 0x25c17682cf0366) (w 0x165414f8279023e 0x1c7434884810ea2 0x6ec0ee89050176 0x14404281f7012a)) (q (w 0x2c03881410466 0xc541b1835c8017 0xe400780350a5e 0x19d4291851d017a) (w 0x32201cc2330c1e 0xce4001400b8016 0xb3c01985cd0086 0x1cbc189829f0b0a))) (q (q (w 0x14dc28e80690c1e 0x8740dd850d0bee 0x14404281f7012a 0x166c2d281410466) (w 0xe06480710016 0x23cc2c880cd027d 0x2540dd82ab0312 0x16ec2d3808503ee)) (q (w 0x14403a85c90d6e 0xe064800300e2 0x604304806b0111 0x1d4001800b802e) (w 0x107c2644003803a 0x342019c0670b1e 0x3b4181406782e6 0x2942b2803280d3)))))))) (q (q (q (q (q (q (w 0x5242e3845503be 0xce2eb8071056e 0xa405e80870049 0x243a880d50636) (w 0x7dc04d83030626 0x3b4158808d0c4e 0x1c405b80d10192 0x4ec2e3402580a2)) (q (w 0xbc01985d9004a 0x19c2eb8071036e 0x171a014c5a500b2 0xbcc2eb823300d2) (w 0xa60388029045e 0x242401a80f70b95 0x1662e485890786 0xbf414f82df0c9d))) (q (q (w 0x154428e85cd00b2 0x17dc05e80c1019a 0x88433c80250a12 0x1b403881bf00a2) (w 0x168c03881b7005e 0x96001802900ce 0x244411780690b89 0x8bc00182f300e2)) (q (w 0x1822001c5b7004a 0x60405b8053013a 0x1d2a001c003002e 0x96234862b07be) (w 0x8bc0fb813701f9 0x142c3ff82210446 0x2dc00f816b09fa 0xa6057811b00e2)))) (q (q (q (w 0x4ec13a80330bb1 0x175c2e381170466 0x9401480af00e2 0x23f2017c4070006) (w 0xbc0df81db0926 0x13ec2a880cd00e2 0x1b4001811b0e16 0x29c047403380e2)) (q (w 0x16441e18027013e 0x8bc2e480090312 0x1712013c07106ae 0x48402d80270466) (w 0x6fc110822303ee 0x5ac27e850b005e 0x20401985cd003e 0x2bc0548029004a))) (q (q (w 0x46c2038071018a 0x842db85a30006 0x9608186748007 0xa013c07701c5) (w 0x1e2c0004029884e 0xd405683230012 0x44c1e0810f0d6a 0x37400f85d10102)) (q (w 0xc010802900e2 0x2d4049807e8003 0x46c01c82b10be2 0xa7c0f785230e3a) (w 0x5d445081ad0a72 0x3bc0e386ff017e 0x374009800900b6 0xa60388233004e))))) (q (q (q (q (w 0xbe04d80a90191 0x109c089802901e9 0xbc00f844d0102 0x84001800100e2) (w 0x7e04a80c88003 0x12aa000c0010ba1 0x254230877701fe 0x4c407c80088053)) (q (w 0x4c409781e70006 0xc038802f0052 0x1cc2ea40298042 0x22c09781bb0dfe) (w 0x1c4017844d022e 0xc2e880130b8a 0x168c01480010042 0x4e40054001803a))) (q (q (w 0x400b80b70002 0xf0400680088003 0xe00085cd0172 0x1e6c027801900f9) (w 0x239441c807c8017 0x173403880db0e86 0xbc001800b0362 0x1c4063813500a2)) (q (w 0x3ac06140038002 0x414224803c8017 0x234068848b0212 0x4083800901a2) (w 0x52413a80d0801b 0x1406480b10886 0x31c001839d001a 0x1124067400d8002)))) (q (q (q (w 0x1c40178023025e 0x8c00f81308047 0x84006803d018e 0xe0008003073a) (w 0x1bc47280550f35 0x2407288e4801b 0x4083807100fa 0x340508008803f)) (q (w 0x5c05981930322 0x604027879b0032 0x41c00440198002 0x4f41c081a88047) (w 0x1e2014c00101ca 0x1632003c0070142 0x147c2ea85b70092 0x171411988630cfa))) (q (q (w 0x400385d10006 0xa42e6400780e2 0x452003c023000e 0x6c41e1867701be) (w 0x14415880d10022 0x2c472804f004e 0x46002800101d6 0x1ec05e88630099)) (q (w 0x8c402e858111ca 0x147428f85f7043e 0x175432785b70c1e 0x1c411980110b9a) (w 0x3240fb80030b8a 0x31c2e88001000e 0xbc08040078002 0x9c0864011800e)))))) (q (q (q (q (q (w 0x6e00d80a71142 0x362014c53906b5 0xa4277821f03ee 0x1400d80b10672) (w 0x239402e80c3009e 0x30c197835701d2 0x4038801101d2 0x406380070006)) (q (w 0xc06380188007 0x24400a40078002 0x31c003818100ae 0xe00e80030002) (w 0x400f81a10cc9 0x1e00180b70046 0x37c18180d504e9 0x14005801301a2))) (q (q (w 0xc000800700e2 0x34429384d28017 0xc005801308b2 0xc05b8007000a) (w 0x33a000c001018e 0x10fc2208043080a 0xe000840b09a6 0xa7c03686e30b6d)) (q (w 0x1c42d1840b03aa 0x9fc12c80890abe 0x425f804b0002 0xc1ee8462800b) (w 0xe000847d000a 0x12c09880f301ad 0x1c401081250062 0x168a001c0030002)))) (q (q (q (w 0x8cc0008047001e 0x1714307851d00e2 0x224001857d00e2 0x1b401240058ba2) (w 0x1d7c2af85c50b46 0x15f40388089000a 0x405540038006 0x442001c003000b)) (q (w 0xc0008007818e 0x129c04187ea8017 0x3e063836b025a 0x31c02185110251) (w 0xf423e8445088e 0x143a001c0030002 0x201c2e785d50bca 0x8400080710b6e))) (q (q (w 0x174400b860f0a3e 0xc2be85c500e2 0x1c401082848023 0x7400885cd0006) (w 0xa0c18240038016 0x1b242d4400b875a 0x134c21c84528023 0x164a00ac0b700c6)) (q (w 0xec2b4888b0022 0x21cc1814011837e 0x12944598011053e 0x2c0d585cf002a) (w 0xdac06985050806 0x742e88071004e 0x18c23780b70096 0x4c2db80030002))))) (q (q (q (q (w 0x4007400b8006 0xc05b800b001f 0xfa001c0030266 0x402280030002) (w 0x8cc33c400b8006 0x171440382770ba2 0x93c11540118b46 0x41b580830006)) (q (w 0xf1c19e80648027 0x41b580130786 0x33400840138006 0x4c2d185cd00e2) (w 0x18f2008c5b70042 0x1c4066864f100e 0x2c008875f0b9a 0x2e2db85a30042))) (q (q (w 0x1bfc15681250375 0x48c01880090256 0x2e00180010016 0x4600180010059) (w 0x49c463802b006d 0x11bc00083e70006 0x18404c8118802b 0x6ec00a81cb03c6)) (q (w 0x10402f810b01f6 0xc03883e708de 0x4443a80170302 0x4005860901e2) (w 0x173c2f282c0802b 0x16dc2e282a5002a 0x174400885d501ce 0x1c4005860901e2)))) (q (q (w 0x22002c0050b46 0x12004c4f1001a 0x284004800b801e 0xe002800300f6) (w 0x1c400580e10b99 0x1c00e80210006 0x2da000c001000a 0x10026)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  intro h39 h48 h55 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568178 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u117 Z1059 117),Z2488,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z351 u103 103),(R u82 Z1328 82),Z2898,(R Z351 u103 103)⟩,⟨Z593,(R (R Z1653 u94 94) u95 95),Z3467,Z593⟩,⟨Z777,(R u109 Z2103 109),(R (R Z3909 u48 48) u112 112),Z777⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1154 u31 31) u55 55),Z2652,(R u65 Z129 65)⟩,⟨(R u65 Z443 65),Z1395,(R (R Z2961 u123 123) u125 125),(R u65 Z443 65)⟩,⟨Z621,(R (R Z1794 u97 97) u103 103),Z3617,Z621⟩,⟨Z811,(R (R Z2191 u47 47) u59 59),Z3970,Z811⟩⟩,⟨⟨(R u65 Z227 65),Z1214,(R u117 Z2733 117),(R u65 Z227 65)⟩,⟨Z518,Z1436,(R (R Z3118 u123 123) u128 128),Z518⟩,⟨(R u109 Z659 109),(R u34 Z1906 34),Z3721,(R u109 Z659 109)⟩,⟨Z948,Z2252,(R (R Z4056 u48 48) u112 112),Z948⟩⟩,⟨⟨(R u39 Z309 39),Z1264,(R u126 (R u117 Z2788 117) 126),(R u39 Z309 39)⟩,⟨Z548,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3318,Z548⟩,⟨Z724,Z2011,Z3829,Z724⟩,⟨(R u82 Z997 82),(R u109 Z2315 109),(R u82 Z997 82),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u117 Z1069 117),Z2604,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z393,(R (R Z1363 u31 31) u59 59),(R Z2910 u128 128),Z393⟩,⟨Z599,(R (R Z1657 u95 95) u128 128),Z3539,Z599⟩,⟨Z782,(R u34 Z2119 34),Z3925,Z782⟩⟩,⟨⟨Z174,(R Z1179 u95 95),Z2681,Z174⟩,⟨(R u65 Z450 65),Z1413,Z2994,(R u65 Z450 65)⟩,⟨Z645,(R u98 Z1827 98),Z3632,Z645⟩,⟨Z820,Z2198,Z3979,Z820⟩⟩,⟨⟨(R u65 Z238 65),Z1218,(R u117 Z2742 117),(R u65 Z238 65)⟩,⟨Z529,Z1440,(R Z3123 u128 128),Z529⟩,⟨Z665,(R u98 Z1936 98),Z3763,Z665⟩,⟨Z952,Z2259,Z4075,Z952⟩⟩,⟨⟨Z317,Z1271,(R u127 (R u117 Z2834 117) 127),Z317⟩,⟨Z555,(R (R Z1499 u95 95) u125 125),Z3333,Z555⟩,⟨(R (R Z747 u31 31) u47 47),Z2056,Z3858,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),(R (R u109 Z2326 109) u125 125),(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1103 82),(R (R Z2620 u55 55) u59 59),(R u65 Z115 65)⟩,⟨Z404,Z1369,Z2922,Z404⟩,⟨Z613,(R u98 Z1739 98),Z3572,Z613⟩,⟨Z789,(R u98 Z2152 98),Z3936,Z789⟩⟩,⟨⟨Z185,Z1190,Z2693,Z185⟩,⟨Z489,Z1425,(R u126 Z3003 126),Z489⟩,⟨Z650,(R u98 Z1839 98),Z3680,Z650⟩,⟨(R Z829 u112 112),Z2218,Z4034,(R Z829 u112 112)⟩⟩,⟨⟨Z282,Z1225,(R (R u117 Z2751 117) u125 125),Z282⟩,⟨Z539,Z1447,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z539⟩,⟨Z704,(R u98 Z1943 98),Z3787,Z704⟩,⟨Z962,(R Z2271 u112 112),(R (R Z4137 u48 48) u112 112),Z962⟩⟩,⟨⟨Z329,Z1280,(R u127 (R u117 Z2847 117) 127),Z329⟩,⟨Z559,Z1617,Z3341,Z559⟩,⟨Z751,(R (R Z2062 u103 103) u112 112),Z3864,Z751⟩,⟨(R u82 Z1011 82),(R u126 (R u109 Z2363 109) 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1121 82),Z2643,(R u65 Z125 65)⟩,⟨(R u65 Z434 65),(R (R Z1390 u95 95) u123 123),Z2948,(R u65 Z434 65)⟩,⟨Z617,Z1780,Z3579,Z617⟩,⟨Z805,(R u98 Z2160 98),Z3955,Z805⟩⟩,⟨⟨(R u1 Z211 1),Z1210,(R u117 Z2727 117),(R u1 Z211 1)⟩,⟨(R Z509 u66 66),Z1429,(R (R Z3093 u59 59) u64 64),(R Z509 u66 66)⟩,⟨(R u109 Z654 109),Z1852,Z3688,(R u109 Z654 109)⟩,⟨(R u82 Z910 82),Z2223,Z4044,(R u82 Z910 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1235,(R u126 (R u117 Z2781 117) 126),(R Z296 u66 66)⟩,⟨Z544,(R u61 Z1465 61),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z544⟩,⟨(R Z720 u94 94),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3813,(R Z720 u94 94)⟩,⟨(R Z966 u81 81),(R u109 Z2306 109),Z4156,(R Z966 u81 81)⟩⟩,⟨⟨Z340,(R u18 Z1299 18),(R Z2882 u55 55),Z340⟩,⟨Z585,(R (R Z1629 u31 31) u64 64),Z3460,Z585⟩,⟨(R Z773 u95 95),(R u109 Z2091 109),Z3881,(R Z773 u95 95)⟩,⟨Z1051,(R u126 Z2375 126),Z1051,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1063,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u65 Z24 65)⟩,⟨Z377,(R u82 Z1329 82),(R Z2906 u128 128),Z377⟩,⟨Z594,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3488,Z594⟩,⟨Z778,Z2106,Z3914,Z778⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1155 u31 31) u55 55),Z2678,(R u65 Z130 65)⟩,⟨(R u65 Z446 65),Z1400,(R (R Z2964 u123 123) u125 125),(R u65 Z446 65)⟩,⟨Z630,(R (R Z1795 u97 97) u103 103),Z3618,Z630⟩,⟨Z814,(R (R Z2193 u47 47) u59 59),(R (R Z3972 u48 48) u112 112),Z814⟩⟩,⟨⟨(R u65 Z231 65),Z1215,(R u117 Z2736 117),(R u65 Z231 65)⟩,⟨Z519,Z1437,(R (R Z3119 u123 123) u128 128),Z519⟩,⟨(R u109 Z660 109),(R u34 Z1911 34),Z3722,(R u109 Z660 109)⟩,⟨Z949,Z2253,Z4063,Z949⟩⟩,⟨⟨(R u39 Z310 39),Z1265,(R u126 Z2793 126),(R u39 Z310 39)⟩,⟨Z550,(R (R (R Z1496 u94 94) u95 95) u125 125),Z3321,Z550⟩,⟨Z725,(R u39 Z2014 39),Z3830,Z725⟩,⟨(R u82 Z998 82),(R u109 Z2317 109),(R u82 Z998 82),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1070 u81 81),(R (R Z2615 u55 55) u59 59),Z88⟩,⟨Z400,(R (R Z1364 u31 31) u59 59),Z2912,Z400⟩,⟨Z604,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3540,Z604⟩,⟨Z783,(R u98 Z2145 98),Z3929,Z783⟩⟩,⟨⟨Z175,(R Z1180 u95 95),Z2682,Z175⟩,⟨(R u65 Z452 65),Z1421,Z2995,(R u65 Z452 65)⟩,⟨Z646,(R u98 Z1828 98),Z3635,Z646⟩,⟨(R Z825 u112 112),Z2211,Z4019,(R Z825 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1222,(R (R u117 Z2747 117) u125 125),(R u65 Z239 65)⟩,⟨Z530,Z1441,(R u63 (R u61 Z3137 61) 63),Z530⟩,⟨Z677,(R u98 Z1937 98),Z3771,Z677⟩,⟨Z953,Z2265,Z4077,Z953⟩⟩,⟨⟨(R u39 Z318 39),Z1273,(R u127 Z2837 127),(R u39 Z318 39)⟩,⟨Z556,Z1503,Z3335,Z556⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2058 u103 103) u112 112),Z3860,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1008 82),(R (R u109 Z2327 109) u125 125),(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1109 82),Z2636,(R u65 Z116 65)⟩,⟨Z405,Z1370,(R u61 Z2930 61),Z405⟩,⟨Z614,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3575,Z614⟩,⟨Z791,(R u98 Z2154 98),Z3938,Z791⟩⟩,⟨⟨Z187,Z1191,(R Z2696 u114 114),Z187⟩,⟨Z497,Z1426,(R u126 Z3004 126),Z497⟩,⟨(R u109 Z651 109),(R u98 Z1840 98),Z3683,(R u109 Z651 109)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2219 u123 123),Z4035,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z287,Z1226,(R (R u117 Z2752 117) u125 125),Z287⟩,⟨Z541,(R u61 Z1454 61),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z541⟩,⟨Z715,(R u98 Z1944 98),Z3789,Z715⟩,⟨Z963,(R Z2275 u112 112),(R (R Z4138 u48 48) u112 112),Z963⟩⟩,⟨⟨Z331,(R Z1282 u81 81),(R u127 Z2850 127),Z331⟩,⟨Z560,Z1620,Z3399,Z560⟩,⟨Z752,Z2064,Z3866,Z752⟩,⟨(R u82 Z1012 82),(R u109 Z2364 109),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1129,(R Z2645 u123 123),(R u65 Z126 65)⟩,⟨(R u65 Z437 65),(R (R Z1392 u95 95) u123 123),Z2958,(R u65 Z437 65)⟩,⟨Z618,Z1781,Z3613,Z618⟩,⟨Z806,(R u98 Z2161 98),Z3964,Z806⟩⟩,⟨⟨(R u1 Z212 1),Z1211,(R u117 Z2729 117),(R u1 Z212 1)⟩,⟨(R Z510 u66 66),Z1430,(R (R Z3094 u59 59) u64 64),(R Z510 u66 66)⟩,⟨Z656,(R (R (R Z1877 u33 33) u45 45) u53 53),Z3706,Z656⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2226,Z4046,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z298 u66 66),Z1247,(R u117 Z2782 117),(R Z298 u66 66)⟩,⟨Z545,(R u61 Z1466 61),(R u127 Z3260 127),Z545⟩,⟨(R Z721 u94 94),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3823,(R Z721 u94 94)⟩,⟨(R Z967 u81 81),(R u109 Z2307 109),(R Z967 u81 81),(R Z967 u81 81)⟩⟩,⟨⟨Z343,(R u82 Z1316 82),(R (R Z2883 u55 55) u64 64),Z343⟩,⟨Z588,(R (R Z1630 u31 31) u64 64),Z3463,Z588⟩,⟨(R Z774 u95 95),Z2094,Z3897,(R Z774 u95 95)⟩,⟨(R u117 Z1053 117),(R u127 (R u109 Z2420 109) 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z1064 117),(R u117 Z2525 117),(R u65 Z25 65)⟩,⟨Z378,(R Z1337 u94 94),(R Z2907 u128 128),Z378⟩,⟨Z595,(R (R (R Z1655 u94 94) u95 95) u128 128),Z3495,Z595⟩,⟨Z779,(R u109 Z2109 109),Z3919,Z779⟩⟩,⟨⟨Z139,Z1162,Z2679,Z139⟩,⟨(R u65 Z447 65),Z1401,Z2965,(R u65 Z447 65)⟩,⟨Z632,(R u34 Z1815 34),Z3619,Z632⟩,⟨Z815,(R (R Z2195 u47 47) u59 59),Z3975,Z815⟩⟩,⟨⟨(R u65 Z232 65),Z1216,(R u117 Z2738 117),(R u65 Z232 65)⟩,⟨Z522,Z1438,(R (R Z3120 u123 123) u128 128),Z522⟩,⟨(R u109 Z663 109),(R u34 Z1924 34),Z3724,(R u109 Z663 109)⟩,⟨Z950,Z2257,(R (R Z4070 u48 48) u112 112),Z950⟩⟩,⟨⟨Z314,Z1267,(R u126 Z2794 126),Z314⟩,⟨Z551,(R (R (R Z1497 u94 94) u95 95) u125 125),Z3325,Z551⟩,⟨Z726,(R u39 Z2021 39),Z3832,Z726⟩,⟨(R u82 Z999 82),(R (R u109 Z2323 109) u125 125),(R u82 Z999 82),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1081 18),(R (R Z2616 u55 55) u59 59),(R u1 Z89 1)⟩,⟨Z401,(R (R Z1366 u31 31) u59 59),(R u61 Z2918 61),Z401⟩,⟨Z610,(R u98 Z1735 98),Z3542,Z610⟩,⟨Z785,(R u98 Z2148 98),(R (R Z3931 u48 48) u112 112),Z785⟩⟩,⟨⟨Z176,(R Z1181 u95 95),Z2690,Z176⟩,⟨Z455,Z1423,(R u126 Z2997 126),Z455⟩,⟨Z647,(R u98 Z1836 98),Z3665,Z647⟩,⟨(R Z826 u112 112),Z2214,(R (R Z4025 u48 48) u112 112),(R Z826 u112 112)⟩⟩,⟨⟨Z275,Z1223,(R (R u117 Z2748 117) u125 125),Z275⟩,⟨Z531,Z1442,(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),Z531⟩,⟨Z701,(R u98 Z1938 98),Z3774,Z701⟩,⟨Z960,Z2269,(R (R Z4115 u48 48) u112 112),Z960⟩⟩,⟨⟨(R u39 Z320 39),Z1274,(R u127 Z2841 127),(R u39 Z320 39)⟩,⟨Z557,Z1514,Z3337,Z557⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2059 u103 103) u112 112),Z3861,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),(R (R u109 Z2328 109) u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1114 82),(R Z2641 u123 123),(R u65 Z117 65)⟩,⟨(R u1 Z411 1),Z1381,(R u61 Z2931 61),(R u1 Z411 1)⟩,⟨Z615,Z1746,Z3577,Z615⟩,⟨Z794,(R u98 Z2157 98),Z3944,Z794⟩⟩,⟨⟨(R Z190 u66 66),Z1192,(R Z2697 u114 114),(R Z190 u66 66)⟩,⟨Z498,Z1427,(R Z3015 u114 114),Z498⟩,⟨Z652,(R u98 Z1841 98),Z3684,Z652⟩,⟨(R u82 Z906 82),(R Z2221 u123 123),Z4039,(R u82 Z906 82)⟩⟩,⟨⟨Z288,Z1228,Z2753,Z288⟩,⟨Z542,(R u61 Z1456 61),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z542⟩,⟨(R Z718 u94 94),(R u98 Z1948 98),Z3791,(R Z718 u94 94)⟩,⟨(R Z964 u81 81),(R u109 Z2303 109),(R (R Z4139 u48 48) u112 112),(R Z964 u81 81)⟩⟩,⟨⟨Z332,(R Z1285 u81 81),(R (R Z2880 u55 55) u64 64),Z332⟩,⟨Z562,Z1623,Z3439,Z562⟩,⟨Z754,Z2067,Z3870,Z754⟩,⟨Z1021,(R u126 (R u109 Z2365 109) 126),Z1021,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1151 u31 31) u55 55),(R Z2646 u123 123),(R u65 Z127 65)⟩,⟨(R u65 Z440 65),(R (R Z1393 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R u65 Z440 65)⟩,⟨Z619,Z1782,Z3614,Z619⟩,⟨Z808,Z2170,Z3965,Z808⟩⟩,⟨⟨(R u65 Z221 65),Z1212,(R u117 Z2730 117),(R u65 Z221 65)⟩,⟨Z512,Z1432,(R (R Z3096 u59 59) u64 64),Z512⟩,⟨(R u109 Z657 109),(R u117 (R u109 Z1886 109) 117),Z3716,(R u109 Z657 109)⟩,⟨Z917,Z2231,Z4048,Z917⟩⟩,⟨⟨Z300,Z1248,(R u117 Z2783 117),Z300⟩,⟨Z546,(R u61 Z1467 61),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z546⟩,⟨(R Z722 u94 94),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3826,(R Z722 u94 94)⟩,⟨Z970,(R u109 Z2309 109),Z970,Z970⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1322 82),(R (R Z2884 u55 55) u64 64),(R Z349 u103 103)⟩,⟨Z590,(R (R Z1631 u31 31) u64 64),Z3464,Z590⟩,⟨(R Z775 u95 95),(R u109 Z2096 109),Z3900,(R Z775 u95 95)⟩,⟨Z1057,(R u127 (R u109 Z2424 109) 127),Z1057,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u117 Z1065 117),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u65 Z28 65)⟩,⟨Z387,Z1341,(R Z2909 u128 128),Z387⟩,⟨Z598,(R (R (R Z1656 u94 94) u95 95) u128 128),Z3536,Z598⟩,⟨Z780,(R Z2114 u97 97),Z3923,Z780⟩⟩,⟨⟨Z172,(R Z1177 u95 95),Z2680,Z172⟩,⟨(R u65 Z449 65),Z1404,(R u126 Z2992 126),(R u65 Z449 65)⟩,⟨(R Z643 u45 45),(R u98 Z1826 98),Z3620,(R Z643 u45 45)⟩,⟨Z817,(R (R Z2196 u47 47) u59 59),Z3977,Z817⟩⟩,⟨⟨(R u65 Z237 65),Z1217,(R u117 Z2739 117),(R u65 Z237 65)⟩,⟨Z528,Z1439,(R (R Z3122 u123 123) u128 128),Z528⟩,⟨(R u109 Z664 109),(R u98 Z1932 98),Z3756,(R u109 Z664 109)⟩,⟨Z951,Z2258,Z4073,Z951⟩⟩,⟨⟨(R u39 Z316 39),Z1268,(R u126 Z2799 126),(R u39 Z316 39)⟩,⟨Z554,(R (R Z1498 u94 94) u125 125),Z3327,Z554⟩,⟨Z729,Z2053,Z3854,Z729⟩,⟨(R u82 Z1000 82),(R (R u109 Z2325 109) u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1095 18),(R (R Z2619 u55 55) u59 59),(R u1 Z102 1)⟩,⟨Z402,(R (R Z1367 u31 31) u59 59),(R u61 Z2919 61),Z402⟩,⟨Z612,(R u98 Z1736 98),Z3543,Z612⟩,⟨Z788,(R u98 Z2151 98),Z3934,Z788⟩⟩,⟨⟨Z184,Z1182,Z2691,Z184⟩,⟨Z486,Z1424,(R u126 Z2998 126),Z486⟩,⟨(R u109 Z648 109),(R u98 Z1837 98),Z3670,(R u109 Z648 109)⟩,⟨(R Z827 u112 112),(R Z2217 u123 123),Z4030,(R Z827 u112 112)⟩⟩,⟨⟨Z281,Z1224,(R (R u117 Z2750 117) u125 125),Z281⟩,⟨Z532,Z1444,(R u126 Z3220 126),Z532⟩,⟨Z702,(R u98 Z1942 98),Z3784,Z702⟩,⟨Z961,(R Z2270 u112 112),(R (R Z4135 u48 48) u112 112),Z961⟩⟩,⟨⟨Z328,Z1277,(R u127 (R u117 Z2843 117) 127),Z328⟩,⟨Z558,Z1606,Z3339,Z558⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2061 u103 103) u112 112),Z3863,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1010 82),(R u126 (R u109 Z2361 109) 126),(R u82 Z1010 82),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1115 82),(R Z2642 u123 123),(R u65 Z118 65)⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),Z2947,(R u1 Z417 1)⟩,⟨Z616,(R u39 Z1763 39),Z3578,Z616⟩,⟨Z804,(R u98 Z2158 98),(R (R Z3952 u48 48) u112 112),Z804⟩⟩,⟨⟨(R u1 Z205 1),Z1202,(R Z2699 u114 114),(R u1 Z205 1)⟩,⟨(R Z507 u66 66),Z1428,(R (R Z3092 u59 59) u64 64),(R Z507 u66 66)⟩,⟨(R u109 Z653 109),Z1850,Z3686,(R u109 Z653 109)⟩,⟨(R u82 Z907 82),(R Z2222 u123 123),(R (R Z4041 u48 48) u112 112),(R u82 Z907 82)⟩⟩,⟨⟨Z293,Z1231,(R (R (R Z2778 u50 50) u53 53) u62 62),Z293⟩,⟨Z543,(R u61 Z1457 61),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z543⟩,⟨Z719,(R u98 Z1950 98),Z3792,Z719⟩,⟨(R Z965 u81 81),(R u109 Z2304 109),Z4154,(R Z965 u81 81)⟩⟩,⟨⟨Z334,(R Z1286 u81 81),(R (R Z2881 u55 55) u64 64),Z334⟩,⟨Z564,(R (R Z1628 u31 31) u64 64),Z3445,Z564⟩,⟨Z757,(R (R Z2089 u33 33) u45 45),Z3872,Z757⟩,⟨Z1023,(R u126 Z2374 126),Z1023,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1153 u31 31) u55 55),Z2647,(R u65 Z128 65)⟩,⟨(R u65 Z441 65),Z1394,(R (R Z2960 u123 123) u125 125),(R u65 Z441 65)⟩,⟨Z620,Z1792,Z3616,Z620⟩,⟨Z809,Z2185,Z3966,Z809⟩⟩,⟨⟨(R u65 Z226 65),Z1213,(R u117 Z2732 117),(R u65 Z226 65)⟩,⟨Z513,Z1433,Z3112,Z513⟩,⟨Z658,(R u117 (R u109 Z1898 109) 117),Z3719,Z658⟩,⟨Z935,Z2233,Z4050,Z935⟩⟩,⟨⟨Z308,Z1262,(R u126 (R u117 Z2787 117) 126),Z308⟩,⟨Z547,Z1490,Z3317,Z547⟩,⟨(R Z723 u94 94),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3828,(R Z723 u94 94)⟩,⟨(R u18 Z972 18),(R u109 Z2311 109),(R u18 Z972 18),(R u18 Z972 18)⟩⟩,⟨⟨(R Z350 u103 103),(R u82 Z1323 82),Z2897,(R Z350 u103 103)⟩,⟨Z592,Z1649,Z3465,Z592⟩,⟨(R Z776 u95 95),(R u109 Z2102 109),Z3903,(R Z776 u95 95)⟩,⟨(R u117 Z1058 117),(R u127 Z2427 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
