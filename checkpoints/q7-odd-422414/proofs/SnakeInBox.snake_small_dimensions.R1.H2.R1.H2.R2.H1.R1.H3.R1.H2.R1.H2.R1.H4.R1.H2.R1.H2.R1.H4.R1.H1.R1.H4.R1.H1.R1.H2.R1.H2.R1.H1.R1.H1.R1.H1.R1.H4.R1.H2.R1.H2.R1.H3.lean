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
private def s2568178 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318524510375) (lf 1810645) (lf 10940022812)) (node (lf 792713258540826760) (lf 1396146674501828630) (lf 1941613) (lf 126456320278586)) (node (lf 972878684850667656) (lf 1876181) (lf 1949918) (lf 972878684850667656)) (node (lf 1482915) (lf 16309199059) (lf 3440993) (lf 1482915))) (node (node (lf 11208417415) (lf 106114751783085) (lf 893029) (lf 102265185058846)) (node (lf 12013723795) (lf 136901614297269) (lf 1657386792527724592) (lf 15369683030)) (node (lf 10671579283) (lf 13490512009) (lf 3440927) (lf 10671579283)) (node (lf 127005875314855) (lf 14832803989) (lf 3285391) (lf 127005875314855))) (node (node (lf 11476787339) (lf 8855234388183685070992) (lf 1071984270166999238) (lf 12886237248)) (node (lf 47832446984211) (lf 9150449853405299277976) (lf 134156727894194) (lf 47832446984211)) (node (lf 17044242358287) (lf 14027432139) (lf 3359031) (lf 17044242358287)) (node (lf 11879653513) (lf 1777753) (lf 3416479) (lf 11879653513))) (node (node (lf 25840603750411) (lf 8929043885775664726162) (lf 8855486620552901755048) (lf 131953073193006)) (node (lf 118208171532423) (lf 12953518256) (lf 1693419988130136120) (lf 118208171532423)) (node (lf 4362313745) (lf 925777) (lf 3342667) (lf 4362313745)) (node (lf 6862972516324592599178) (lf 1117012018828214424) (lf 136349106503696) (lf 6862972516324592599178)))) (node (node (node (lf 1204363) (lf 1071953480082833550) (lf 14832803997) (lf 105563585773596)) (node (lf 936845489248256136) (lf 101167352135846) (lf 1941677) (lf 117660629778496)) (node (lf 32437673615379) (lf 6912925767) (lf 3285391) (lf 32437673615379)) (node (lf 1482925) (lf 16309182611) (lf 3162467) (lf 1482925))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 1941733) (lf 10604027934)) (node (lf 14161436819) (lf 101717107875993) (lf 1085498367919587536) (lf 136353804124246)) (node (lf 12550627475) (lf 15638143177) (lf 3178789) (lf 12550627475)) (node (lf 127005875298439) (lf 1540279456911474758) (lf 3482023) (lf 127005875298439))) (node (node (lf 13624500363) (lf 63225878470707) (lf 1071983720075411622) (lf 15436374118)) (node (lf 87421443301523) (lf 3959840811) (lf 13724904574675183108148) (lf 87421443301523)) (node (lf 999886538786652302) (lf 14832771277) (lf 3506487) (lf 999886538786652302)) (node (lf 1400875) (lf 8120901717) (lf 86871082516496) (lf 1400875))) (node (node (lf 87420906365067) (lf 7852204085) (lf 16040960171) (lf 105565330604086)) (node (lf 7896026202252887867526) (lf 12953518256) (lf 136905641107641) (lf 7896026202252887867526)) (node (lf 204817) (lf 132505178579089) (lf 3490127) (lf 204817)) (node (lf 7315365933) (lf 14832787659) (lf 95667712540696) (lf 7315365933)))) (node (node (node (lf 1543626759) (lf 26941189365777) (lf 14967038111) (lf 126454307012636)) (node (lf 5570224147) (lf 1515577) (lf 1974511) (lf 131954281152576)) (node (lf 102815008792731) (lf 127007083520135) (lf 3449251) (lf 102815008792731)) (node (lf 1368103) (lf 7852433491) (lf 3359079) (lf 1368103))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 1612345848116297766) (lf 133051511095326)) (node (lf 99516339658901) (lf 136902151184565) (lf 1990771) (lf 16644874360)) (node (lf 86321998758028) (lf 1663051) (lf 3375405) (lf 86321998758028)) (node (lf 8486322021408760414342) (lf 119311441748167) (lf 3342709) (lf 8486322021408760414342))) (node (node (lf 112710479093899) (lf 102816485367955) (lf 108807456308923179341512744) (lf 100067235512366)) (node (lf 100615985504407) (lf 12550815914) (lf 16443662517) (lf 100615985504407)) (node (lf 999886538786652302) (lf 15906480269) (lf 3350935) (lf 999886538786652302)) (node (lf 11745468587) (lf 119311441764505) (lf 102264245534736) (lf 11745468587))) (node (node (lf 96217938927759) (lf 12148170901) (lf 16040878251) (lf 126456051843126)) (node (lf 119307280507029) (lf 680003) (lf 136904768684216) (lf 119307280507029)) (node (lf 811043) (lf 131955422724240) (lf 3359063) (lf 811043)) (node (lf 15906218155) (lf 14161633435) (lf 10201096216) (lf 15906218155)))) (node (node (node (lf 13355786375) (lf 35737416622097) (lf 16309346531) (lf 10603487262)) (node (lf 10403094675) (lf 66524279136297) (lf 1958063) (lf 15435874371)) (node (lf 102814874558603) (lf 1646665) (lf 3391763) (lf 102814874558603)) (node (lf 100617059377319) (lf 14832836821) (lf 3539303) (lf 100617059377319))) (node (node (lf 10403029131) (lf 132504104607913) (lf 131407277777095) (lf 12215148598)) (node (lf 1237015) (lf 136902151184537) (lf 134706483716307) (lf 133057014022256)) (node (lf 120956816359564) (lf 1679437) (lf 3457327) (lf 120956816359564)) (node (lf 12416524455) (lf 8191327264458147414166) (lf 3449251) (lf 12416524455))) (node (node (lf 918828891648401546) (lf 133603213631667) (lf 136904835915945) (lf 117659421818926)) (node (lf 118209782161559) (lf 35738222026781) (lf 9150688575524852891828) (lf 118209782161559)) (node (lf 253969) (lf 183623408467982) (lf 3227973) (lf 253969)) (node (lf 102816082649227) (lf 136903762026649) (lf 15369109520) (lf 102816082649227))) (node (node (lf 783713206178758790) (lf 16443154581) (lf 130857723248810) (lf 12482797626)) (node (lf 828746454143238280) (lf 1679561) (lf 1999084) (lf 828746454143238280)) (node (lf 1859747) (lf 12470512450370236071954) (lf 3539287) (lf 1859747)) (node (lf 1360113478899417126) (lf 120960373571738) (lf 131951596797976) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 96218744414351) (lf 1810637) (lf 95667980976156)) (node (lf 936828446616682632) (lf 1396146674501730326) (lf 1639370194458083372) (lf 131953878499386)) (node (lf 972878684850651272) (lf 125358554317000) (lf 3162371) (lf 972878684850651272)) (node (lf 1417385) (lf 16309215443) (lf 3473761) (lf 1417385))) (node (node (lf 13355901063) (lf 97318524526737) (lf 958565) (lf 105563719991326)) (node (lf 14161207443) (lf 106115288719529) (lf 1657386792259289136) (lf 126458199326806)) (node (lf 102815008776331) (lf 14564335817) (lf 3473695) (lf 102815008776331)) (node (lf 127004935774343) (lf 16443416725) (lf 3375473) (lf 127004935774343))) (node (node (lf 13624270987) (lf 1466419) (lf 1071984270166999206) (lf 1335363)) (node (lf 30238650327047) (lf 1531963) (lf 134156727763122) (lf 30238650327047)) (node (lf 1288046537603203086) (lf 14832738507) (lf 3408183) (lf 1288046537603203086)) (node (lf 15637815465) (lf 8120901719) (lf 3383707) (lf 15637815465))) (node (node (lf 3154239499) (lf 8929061900174174208146) (lf 9150634525732254580904) (lf 133052584837166)) (node (lf 118209782210711) (lf 12953518256) (lf 1693419987324829752) (lf 118209782210711)) (node (lf 237585) (lf 663569) (lf 3359055) (lf 237585)) (node (lf 3288703019) (lf 14967087315) (lf 85772107743256) (lf 3288703019)))) (node (node (node (lf 1335435) (lf 1071952929991475342) (lf 14832738461) (lf 10469531676)) (node (lf 936845489248239752) (lf 101167352135830) (lf 16175177933) (lf 12885729344)) (node (lf 32437673615371) (lf 6912794631) (lf 3293443) (lf 32437673615371)) (node (lf 1876141) (lf 1089988771796639890) (lf 3260771) (lf 1876141))) (node (node (lf 92919001325703) (lf 132503030849705) (lf 2007269) (lf 15369224222)) (node (lf 7748434236364146507923) (lf 136901614297257) (lf 1085498367919587504) (lf 15436914790)) (node (lf 12550627467) (lf 14564270217) (lf 3260709) (lf 12550627467)) (node (lf 6715398561535624495238) (lf 1540279456911474710) (lf 3506545) (lf 6715398561535624495238))) (node (node (lf 1155085) (lf 92487031319405306755432466) (lf 1908841) (lf 16107462768)) (node (lf 100615582834835) (lf 3959840795) (lf 16712114419) (lf 100615582834835)) (node (lf 122056462254230) (lf 15906513101) (lf 3522871) (lf 122056462254230)) (node (lf 32438747504683) (lf 66526426865689) (lf 10939924496) (lf 32438747504683))) (node (node (lf 96216999387275) (lf 7852236853) (lf 15906660555) (lf 12214362166)) (node (lf 7896026205551422750854) (lf 12953518256) (lf 136905574121688) (lf 7896026205551422750854)) (node (lf 532505) (lf 132505178546321) (lf 3539279) (lf 532505)) (node (lf 90673421238059478307651596) (lf 14832787611) (lf 100065759117336) (lf 90673421238059478307651596)))) (node (node (node (lf 4764917767) (lf 62125695688749) (lf 193520221225040) (lf 131951865233436)) (node (lf 3422773267) (lf 66524279136309) (lf 16175194343) (lf 133053792796736)) (node (lf 10671595675) (lf 127008023044231) (lf 3482023) (lf 10671595675)) (node (lf 30239724216359) (lf 14564368595) (lf 3424615) (lf 30239724216359))) (node (node (lf 110512261243017) (lf 132504104607917) (lf 1612345848116068390) (lf 136350046027806)) (node (lf 117108525703317) (lf 136901614280857) (lf 7852679267) (lf 131956831289446)) (node (lf 990878240020267148) (lf 1486229663507824650) (lf 3359023) (lf 990878240020267148)) (node (lf 1384489) (lf 119311441649815) (lf 3252619) (lf 1384489))) (node (node (lf 95118293082253) (lf 133603213615283) (lf 132506789404873) (lf 102266258800686)) (node (lf 118208171548823) (lf 12550815898) (lf 16712114389) (lf 118208171548823)) (node (lf 4362330141) (lf 183623811153990) (lf 3375425) (lf 4362330141)) (node (lf 102815948431499) (lf 136903762043081) (lf 105562780467216) (lf 102815948431499))) (node (node (lf 96217938911371) (lf 16443154611) (lf 16040681643) (lf 131953610063926)) (node (lf 101715094462601) (lf 811075) (lf 942139) (lf 101715094462601)) (node (lf 1368227) (lf 1728595) (lf 3424599) (lf 1368227)) (node (lf 11879686285) (lf 122060556353738) (lf 117657945423896) (lf 11879686285)))) (node (node (node (lf 10134610055) (lf 62126769446959) (lf 1089997568963535010) (lf 10940039198)) (node (lf 12013707411) (lf 66524279136281) (lf 16040911023) (lf 16107044931)) (node (lf 10537361547) (lf 14027399367) (lf 3162391) (lf 10537361547)) (node (lf 96218610196615) (lf 16443449557) (lf 3342697) (lf 96218610196615))) (node (node (lf 11476770955) (lf 132503030800529) (lf 131407277777063) (lf 12482723875)) (node (lf 47830433718291) (lf 136901614182553) (lf 134706483716275) (lf 136355548954736)) (node (lf 1302559) (lf 6241755211) (lf 3506479) (lf 1302559)) (node (lf 11342766217) (lf 999917878962176150) (lf 3473785) (lf 11342766217))) (node (node (lf 918828892453707914) (lf 133602945163411) (lf 136905372803273) (lf 11677769774)) (node (lf 100615985488019) (lf 33539064438813) (lf 66528306077753) (lf 100615985488019)) (node (lf 532511) (lf 1712209) (lf 3293509) (lf 532511)) (node (lf 12550791339) (lf 136903761928345) (lf 126453501706256) (lf 12550791339))) (node (node (lf 97316511015053) (lf 1499191) (lf 130857723052202) (lf 117660227125306)) (node (lf 972861642219094152) (lf 1745097) (lf 1999068) (lf 972861642219094152)) (node (lf 10773348927599370633250) (lf 14430150867) (lf 3244381) (lf 10773348927599370633250)) (node (lf 1360113478899417102) (lf 122059885199514) (lf 133051108442136) (lf 1360113478899417102))))) (node (node (node (node (lf 1204359) (lf 1071953480082866342) (lf 14832738461) (lf 100066027552796)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 1974509) (lf 136351925076026)) (node (lf 1269787) (lf 1630279) (lf 3187075) (lf 1269787)) (node (lf 1482921) (lf 14430134419) (lf 3490145) (lf 1482921))) (node (node (lf 13356032135) (lf 132503030849709) (lf 1876195) (lf 10603749406)) (node (lf 12013756563) (lf 106115288719513) (lf 132507057856721) (lf 131955757547606)) (node (lf 10671579275) (lf 15638077641) (lf 3490079) (lf 10671579275)) (node (lf 127005875364007) (lf 1761367) (lf 3441009) (lf 127005875364007))) (node (node (lf 11476885643) (lf 32439284441139) (lf 1044962122311188646) (lf 14362001443)) (node (lf 47832447049751) (lf 4094124083) (lf 133605831098546) (lf 47832447049751)) (node (lf 122606218076311) (lf 15906480331) (lf 3424567) (lf 122606218076311)) (node (lf 15637881001) (lf 5973401625) (lf 83572547584016) (lf 15637881001))) (node (node (lf 3154239495) (lf 1482805) (lf 9150666052578913616040) (lf 136351119769646)) (node (lf 6715326495144419672198) (lf 1581240) (lf 136905641238745) (lf 6715326495144419672198)) (node (lf 532509) (lf 7583965201) (lf 3440975) (lf 532509)) (node (lf 4094042157) (lf 14967087307) (lf 86871619387416) (lf 4094042157)))) (node (node (node (lf 1335443) (lf 1450033) (lf 1827031) (lf 117658213859356)) (node (lf 1204243) (lf 101167352037526) (lf 16175177901) (lf 15369502784)) (node (lf 87421711769747) (lf 127008023060679) (lf 3326211) (lf 87421711769747)) (node (lf 1876149) (lf 1744981) (lf 3309923) (lf 1876149))) (node (node (lf 110511187370119) (lf 106114751783057) (lf 1892455) (lf 126454441230366)) (node (lf 86321931657363) (lf 136901614297241) (lf 1085498367919390896) (lf 16108003440)) (node (lf 86322065875085) (lf 15638012041) (lf 3309861) (lf 86322065875085)) (node (lf 8486322024707362447522) (lf 1540279456911376406) (lf 3277173) (lf 8486322024707362447522))) (node (node (lf 86321394720907) (lf 102816619602099) (lf 66528037642343) (lf 16241680498)) (node (lf 118207768879251) (lf 3959775259) (lf 136905641320629) (lf 118207768879251)) (node (lf 122056462254222) (lf 14027432077) (lf 3391803) (lf 122056462254222)) (node (lf 32438747488267) (lf 8120901705) (lf 95667175669776) (lf 32438747488267))) (node (node (lf 87420906365063) (lf 7852171285) (lf 15906660523) (lf 117659958689846)) (node (lf 84122774184073) (lf 581699) (lf 136905574121656) (lf 84122774184073)) (node (lf 532497) (lf 131955422757064) (lf 3293523) (lf 532497)) (node (lf 11879686315) (lf 14967005387) (lf 102264782405656) (lf 11879686315)))) (node (node (node (lf 10134560903) (lf 35737416622121) (lf 1859683) (lf 133051376877596)) (node (lf 82814444134824463330082835) (lf 35737953558553) (lf 16175194287) (lf 136352327729216)) (node (lf 102814874558611) (lf 117661167575174) (lf 3514795) (lf 102814874558611)) (node (lf 56628540153895) (lf 16443416787) (lf 3457383) (lf 56628540153895))) (node (node (lf 5033287691) (lf 132503030833297) (lf 1612345298024710182) (lf 11677319203)) (node (lf 954862087250813074) (lf 106115288604825) (lf 7852679251) (lf 133056342933606)) (node (lf 120956816408724) (lf 1679563) (lf 3408175) (lf 120956816408724)) (node (lf 3825606697) (lf 118211661586583) (lf 3375481) (lf 3825606697))) (node (node (lf 112710479126669) (lf 133602810945683) (lf 132506789404841) (lf 105564793733166)) (node (lf 100615582834823) (lf 12550750362) (lf 16712114357) (lf 100615582834823)) (node (lf 253981) (lf 183623811153934) (lf 3440961) (lf 253981)) (node (lf 12550774955) (lf 119311441666201) (lf 9664225296) (lf 12550774955))) (node (node (lf 96217938911367) (lf 12416622741) (lf 15235375275) (lf 133053121708086)) (node (lf 101715094446217) (lf 696397) (lf 16443613405) (lf 101715094446217)) (node (lf 1400995) (lf 47834460741651) (lf 3473751) (lf 1400995)) (node (lf 15906250925) (lf 122060556353690) (lf 15369175064) (lf 15906250925)))) (node (node (node (lf 11208351879) (lf 62125695688721) (lf 827491) (lf 95668115193886)) (node (lf 14161191059) (lf 106115288719541) (lf 1657386792527921232) (lf 16643981379)) (node (lf 12550643867) (lf 14564270279) (lf 3293463) (lf 12550643867)) (node (lf 127005338443943) (lf 14564368533) (lf 3244397) (lf 127005338443943))) (node (node (lf 13624254603) (lf 132504104607889) (lf 131407143526599) (lf 12483584058)) (node (lf 47832447000599) (lf 9150449853405433594024) (lf 134706483585203) (lf 47832447000599)) (node (lf 2080595991) (lf 7315497035) (lf 3522863) (lf 2080595991)) (node (lf 15637749927) (lf 999917878962077846) (lf 3506553) (lf 15637749927))) (node (node (lf 1171471) (lf 133603213598867) (lf 136905372803241) (lf 15369355310)) (node (lf 118208171532435) (lf 1581121) (lf 1693419988130267224) (lf 118208171532435)) (node (lf 4362313753) (lf 7583965261) (lf 3244363) (lf 4362313753)) (node (lf 11745452171) (lf 1117012018962530504) (lf 131951059927056) (lf 11745452171))) (node (node (lf 114908697059469) (lf 31339772796951) (lf 129757540335786) (lf 12483076154)) (node (lf 972878684850667668) (lf 1876169) (lf 1933532) (lf 972878684850667668)) (node (lf 1384611) (lf 133605092925651) (lf 3318163) (lf 1384611)) (node (lf 1360113478899384334) (lf 1810525) (lf 136349643374616) (lf 1360113478899384334))))) (node (node (node (node (lf 1335431) (lf 1071953480082866318) (lf 1810589) (lf 102265050841116)) (node (lf 936845489248256140) (lf 100617327796375) (lf 1941709) (lf 12885450816)) (node (lf 32437673631771) (lf 5839069255) (lf 3227907) (lf 32437673631771)) (node (lf 1876137) (lf 133605092909203) (lf 3514795) (lf 1876137))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 1908965) (lf 117658348077086)) (node (lf 14161240211) (lf 136902151184567) (lf 132507057856689) (lf 133055269191766)) (node (lf 12550660251) (lf 14027399305) (lf 3522847) (lf 12550660251)) (node (lf 127005338427527) (lf 47834326425623) (lf 3457393) (lf 127005338427527))) (node (node (lf 13624369291) (lf 32439284424723) (lf 1071984270166769830) (lf 14362632278)) (node (lf 84023517438318590189256710) (lf 4094124075) (lf 2007157) (lf 84023517438318590189256710)) (node (lf 87421510402190) (lf 13758980237) (lf 3473719) (lf 87421510402190)) (node (lf 15637749897) (lf 66526426882073) (lf 85771570872336) (lf 15637749897))) (node (node (lf 3154370575) (lf 3825639475) (lf 16040960227) (lf 102266795671606)) (node (lf 7895918115861830975622) (lf 1581232) (lf 136905641238713) (lf 7895918115861830975622)) (node (lf 4362280977) (lf 7583965201) (lf 3457359) (lf 4362280977)) (node (lf 7315267629) (lf 14967087259) (lf 10939990040) (lf 7315267629)))) (node (node (node (lf 89070240874630) (lf 35737416622125) (lf 1826975) (lf 15369207836)) (node (lf 1812127763) (lf 100617260679318) (lf 15906480301) (lf 126456722931776)) (node (lf 87421711769739) (lf 118210990497927) (lf 3350935) (lf 87421711769739)) (node (lf 1026919682631073954) (lf 6241820755) (lf 3342691) (lf 1026919682631073954))) (node (node (lf 92919001391241) (lf 132503030849681) (lf 1612345848116297798) (lf 131951999451166)) (node (lf 117108257235091) (lf 106115288703129) (lf 1085497268139327664) (lf 16242221170)) (node (lf 121506572181645) (lf 8560262142083443769480) (lf 3326245) (lf 121506572181645)) (node (lf 8486285992611741450374) (lf 1540278906820018198) (lf 3309941) (lf 8486285992611741450374))) (node (node (lf 95118293049483) (lf 133602945179827) (lf 66528037642281) (lf 16644333688)) (node (lf 87421443301511) (lf 11584825526706189451290) (lf 16443662549) (lf 87421443301511)) (node (lf 122056462221454) (lf 15906611405) (lf 3522875) (lf 122056462221454)) (node (lf 102816082665643) (lf 8120901657) (lf 100065222246416) (lf 102816082665643))) (node (node (lf 96216999387271) (lf 12416622771) (lf 15906463915) (lf 15369420854)) (node (lf 101715094462613) (lf 614467) (lf 136905573990584) (lf 101715094462613)) (node (lf 1335331) (lf 131955422757008) (lf 3342675) (lf 1335331)) (node (lf 11611234445) (lf 14967005339) (lf 105563317338136) (lf 11611234445)))) (node (node (node (lf 11208302727) (lf 62125695688745) (lf 13060808269526108487714) (lf 136349911810076)) (node (lf 10134659219) (lf 66524816023607) (lf 1958119) (lf 14362001475)) (node (lf 10537361555) (lf 126457260597382) (lf 3547567) (lf 10537361555)) (node (lf 56628540203047) (lf 14295916693) (lf 3506535) (lf 56628540203047))) (node (node (lf 9597722763) (lf 106114751733905) (lf 131407277777123) (lf 11678277678)) (node (lf 954862087519248530) (lf 136902151184553) (lf 7718330419) (lf 136354877866086)) (node (lf 120956816408716) (lf 1663115) (lf 3440943) (lf 120956816408716)) (node (lf 11879653543) (lf 999917878962176198) (lf 3424633) (lf 11879653543))) (node (node (lf 112711552966797) (lf 102816619585683) (lf 136904835915977) (lf 11677491246)) (node (lf 118207768879239) (lf 102816283967642) (lf 136905641074869) (lf 118207768879239)) (node (lf 253977) (lf 183623811121166) (lf 3547567) (lf 253977)) (node (lf 11611234443) (lf 136903762043033) (lf 117657408552976) (lf 11611234443))) (node (node (lf 783705509597364358) (lf 16443187381) (lf 130857723248842) (lf 105565599039546)) (node (lf 119309428007061) (lf 11953940565911115726914) (lf 16376496348) (lf 119309428007061)) (node (lf 1466531) (lf 12470512451469814947906) (lf 3490135) (lf 1466531)) (node (lf 1433647) (lf 122060556288154) (lf 126454038577176) (lf 1433647)))) (node (node (node (lf 13355835527) (lf 62126769446929) (lf 860261) (lf 100066161770526)) (node (lf 10403111059) (lf 101717107974297) (lf 1657386792527921200) (lf 14362124374)) (node (lf 102815008776339) (lf 15638012103) (lf 3359007) (lf 102815008776339)) (node (lf 100616656707719) (lf 16443482325) (lf 3342701) (lf 100616656707719))) (node (node (lf 10403045515) (lf 8855301943827497320616) (lf 131407143526567) (lf 12885426211)) (node (lf 30238650327059) (lf 9150418326558640242840) (lf 134156727894226) (lf 30238650327059)) (node (lf 2080595983) (lf 6241787981) (lf 3277107) (lf 2080595983)) (node (lf 12416589993) (lf 999917328870719638) (lf 3187075) (lf 12416589993))) (node (node (lf 3154255887) (lf 6863008549520194945170) (lf 136904835670185) (lf 126455514972206)) (node (lf 100615985488007) (lf 1441187618913452080) (lf 1693419988130267192) (lf 100615985488007)) (node (lf 237593) (lf 7583965257) (lf 3293515) (lf 237593)) (node (lf 12550758539) (lf 977398781112287384) (lf 133050571571216) (lf 12550758539))) (node (node (lf 97316510998665) (lf 1396146674501828646) (lf 130857051963562) (lf 15369453626)) (node (lf 7969822186296669536392) (lf 1745101) (lf 1958111) (lf 7969822186296669536392)) (node (lf 1417379) (lf 118211795902611) (lf 3375457) (lf 1417379)) (node (lf 1360112928808026126) (lf 1567303803253391388) (lf 86871887822876) (lf 1360112928808026126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120a35ec383076d 0x87c32a44218842 0x86c2e946bf843a 0xd4a35fc6bf0b9a) (w 0xc8c18146c186c2 0x1b162e185908d87 0x14da28fc5c30a3d 0x16e42db46c78b72)) (q (w 0x16dc2dc85a48d93 0x1b3620c84408d97 0x14ca367c3d50605 0x16e42c045338b86) (w 0x113426e45b78b6e 0x1b4e2e185b48da3 0x10bc36ac6c50b69 0x172236bc44d0da2))) (q (q (w 0x16521b3c62f06ce 0x1b4c2a045958a26 0x1b6e0de84648db3 0x168a36ec38307e5) (w 0x16dc27046df8b86 0x149e28b85268dc3 0x120c2ac85b30b39 0x76c105448385ee)) (q (w 0x1b8e25c84768b3b 0x148a372c25905a1 0x1882373c5390b52 0xef2374c61d03b6) (w 0x97400746eb81ae 0xa5c13f46ed82ee 0x85c227849e8ddf 0xc6c19183bc889f)))) (q (q (q (w 0x1bce137825e8de3 0x12a237ac1f109f1 0xf5c27846f7890a 0x1be626584c287af) (w 0x53a37dc2af031d 0x34c0a546fd81a6 0x1c0630e86590dff 0x52c06880d30cd9)) (q (w 0x1c16323800e8e07 0x159a383c5870b09 0x161c2b445678b52 0x15122d4c53b0ad3) (w 0x46c00747098a22 0x17042a6470b822e 0x47431e870a8a9b 0x1906320800e8e17))) (q (q (w 0xb9a31ec63d001d 0x1c3e27e870d83ea 0x1b3a37dc2b50df5 0x144c29c43d187a2) (w 0x1b3e21584f88a73 0x170c2a047118852 0x152628a85488a83 0x15c22b9c5b90ae5)) (q (w 0x1c4e2da85718b86 0x152629285490509 0x14f238ac639001d 0x15cc2b2453d8a2e) (w 0x1c661ab83ad0e2f 0x1aa238dc22105cd 0x1c76344866d052e 0x15fa38fc4030605))))) (q (q (q (q (w 0x145429247218ae2 0x92c284853e8a2b 0x191c0c7424b8a56 0x5dc16845098d42) (w 0x1c4437d452582ea 0x143c29745258a4a 0x3240a5450f82f6 0x13ba297c11f0a57)) (q (w 0x4ac16a453f8996 0x18e4297800e8c8f 0x5dc14746398cce 0x132c260472382e6) (w 0x1c9e20c84788e4b 0x158a394c1210295 0x1cb62bf872b8b86 0x13aa397c5930865))) (q (q (w 0x144439747318996 0x151636385448a23 0x1592363c23305cd 0x1134219472f8b72) (w 0x1cd631b800e8e67 0x1a22391c723001d 0x9c405b47198e32 0x109421584be816f)) (q (w 0x1ce60ec82068e6f 0x118a0d7c173035d 0x1cee25684ab064a 0x1a0431681070c21) (w 0x109c21584ec8e7b 0x32c12b828a8e7f 0x144e28985a68e83 0x169e32c83c30cc9)))) (q (q (q (w 0xcba3a1c37b0771 0x3740074745838a 0x9bc169474781c2 0x1d2e2a281fe8e93) (w 0x429485bf0a05 0xf3c270474d82f6 0x141428180008e9f 0x6b60b981ac8a07)) (q (w 0x1382282c5170a9d 0xa6c3a745178536 0x1d3e0cb84348a9f 0x106e0bc84250835) (w 0x1d46022804708fd 0x1d4e020804308fd 0x158a3aac48508f1 0x131c27b46df8dbe))) (q (q (w 0x1d6626384fa8eaf 0x188a3adc48509ed 0x100438f475d852e 0xee23afc3f30e3f) (w 0x13ea3b0c3d1019a 0xfac16a476384e6 0x1d9e09483f48ecb 0xe2a3b4c1b7040d)) (q (w 0x114c254476b872a 0x1dbe225842e8edb 0x86c33082190bb9 0xe0c1fd477183ee) (w 0x16e62dc85928ee7 0x158a3bac3990605 0x70c23145638da6 0x7e2369c4a9095a)))))) (q (q (q (q (q (w 0x15042d145458a8a 0x13bc0e284608eef 0xcdc1fd477989d6 0xa2c0dc81ae8ef7) (w 0x179c007477d851e 0x914123874c8bcf 0x1e0602781308eff 0xafa0bec17d001d)) (q (w 0xafe17382e5037e 0xa3a3c1c0690299 0xe6c27b478584b2 0x1e262c385aa8f0f) (w 0x1e2e201833507ed 0x12fa375c3d10dd5 0x1e361c083f5073e 0x1e3e27581c509dd))) (q (q (w 0x1c9a125c24b02f5 0x11ac25f4727892e 0xd0c1fa446b89ee 0x964262479187f6) (w 0x1e5620c84be8f27 0x12f613984bd09b1 0x49c1fd847505ad 0x1cb639684128f2f)) (q (w 0x82a3ccc36106aa 0x121c23b47698ed2 0x16163c485848f37 0x11fa3c4c1130299) (w 0x106427f879d866e 0x1e8603481468f3f 0x1c36172870d0df5 0x12723d1c1550c05)))) (q (q (q (w 0x1c342f447a586c2 0x18740ad81570caa 0x1e9e26784be8e1b 0x8dc17447a98832) (w 0x1eb615282e48f57 0x1ebe0ad85e90caa 0xb923d8c1570bd1 0xaa414647b3854e)) (q (w 0x1eba0cfc19f0f6b 0xa407c47af82ae 0x1ee608e87a28f6f 0x197431b840f0e19) (w 0x1eee20a847e8e1b 0xba22bbc5870aed 0x1b2c24e45878df6 0x197c330844d0da2))) (q (q (w 0x152e2ab854a8df7 0x155e1db80230775 0x12fc233c4670a01 0x1bea386c70d099e) (w 0x104a37dc66106c2 0xba22c2c49d0b0a 0x8e417147bd838a 0x155c18b83b68f7f)) (q (w 0x1f0e1b084a08f83 0xa241458021035d 0x1f1e24383028f8b 0x1952386c65d0e1a) (w 0xe0418147c985ce 0x1c36386865d090e 0x161a3e5c44d085d 0x19542e685e9047a))))) (q (q (q (q (w 0x18dc0ad815902ae 0x6e427845878cba 0x110a3e6c4590886 0xbda3e7c4590342) (w 0x9418a45598ab2 0x11223e8c4410886 0x13da36dc4410db6 0x1ec430e47d38996)) (q (w 0x3c3a380cd0fab 0xcd43af47d78c6e 0x1f4a3ecc65d0606 0x1c3432e87db8e3e) (w 0xeb439084128fbb 0xbde2ad82f68e43 0x156e2638415097d 0x15fc20983fd09ed))) (q (q (w 0x1b5c2c884c70b86 0xd8432f844d085e 0xff43ab46d78cc2 0x15fc2da84130da2) (w 0xf240f384828eaf 0x1d5c24e84a3079a 0x113432d86570b46 0x104c2db84dc879b)) (q (w 0x13f427c83fd098e 0x16442e183cc8907 0x10541848361085e 0x103432c833508ee) (w 0x199422687d909fe 0x197c38686610fba 0xce632e83030672 0xf3c1dd80cd0bd1)))) (q (q (q (w 0x1b400743cd8782 0x43c3a3814f021a 0x1c0430e86030b9a 0x18dc0ad816502da) (w 0x132c27c4591874a 0x170e24885008b6f 0x5642e646378672 0x103c369861d06d2)) (q (w 0xce424885b70c6e 0xce6386865d0606 0x56432a823d0b99 0x10043e9463782b6) (w 0x1cb639686c08e8f 0x1d1a140c0c50501 0x1b4a3a3c3390e1a 0x158c36847578922))) (q (q (w 0x133c19c45638d82 0x1c341cc84f68fb3 0x1b5a3efc7d90672 0x12fc20a86650b4e) (w 0x197c32c83090922 0x1f643a3870d0f82 0x13da3ecc5010fbe 0x1f2c33047df8802)) (q (w 0x1cbc2c947e18cbe 0x12fc20a86d68b27 0x161a36bc65f0612 0x18dc32e873b0306) (w 0x1b5c207861d0c6f 0x196427f86650b4e 0x133c38687470fb2 0xce63ec840d0672))))))) (q (q (q (q (q (q (w 0xff418483610e59 0x1b5e1fd83f50662 0x1b02396c3fd0825 0x1ea419c472f8612) (w 0xc0c1a184fc8e8f 0x106423b865d0e8e 0xce619c84970e1a 0xd5a1a1c7130751)) (q (w 0x841444713860a 0x26c05b47478516 0x98e0bb8262816f 0x13620d5c1730355) (w 0x5dc13044d98856 0x7860ba81e084c3 0x97a0d8c1730361 0x109c230425f82ee))) (q (q (w 0x1196213846488c3 0x1bca231c42708c5 0x10343b946f382ee 0x12f621584bc8ee7) (w 0x132220fc41f08a1 0xbbc19944238846 0xde617883788667 0x105a1bbc2f106ed)) (q (w 0x3540cf417182e2 0x105e2858000833f 0x2228c50d0001 0x146404a40018a0e) (w 0x1326294817a812b 0x7aa0bdc52d02f5 0x170404a41eb8a62 0x141e2df8588812b)))) (q (q (q (w 0x2285c5bf0a35 0x16cc2ac40018b66 0x14662d0858a8a1b 0x157a28dc57d0a39) (w 0x15f42b6451d8afa 0x105e2be84168a53 0x114217bc57d05ed 0x5cc00744518aa2)) (q (w 0x6060c0800e82e7 0x3a0bcc179001d 0x5d4007416f82de 0x5de0bb800e82eb) (w 0x3a0bfc17f001d 0x186c007452d8c86 0x1546324800e8a63 0x3a2acc64d001d))) (q (q (w 0x1804007455f8c96 0x15f6327800e8adb 0x63a007c5cb001d 0x2c0c74007800e) (w 0x36006818e8017 0x5c620e82f302e1 0x1b420c7c3950979 0x6a412f43438686)) (q (w 0x2c0038176883b 0x14051877c897b 0x13041ca84c48b13 0x168624985008b17) (w 0x1cd22d9c4510b1d 0x16fe005800d000e 0xb9c15a82af0466 0x16fa2e0c65d05ca))))) (q (q (q (q (w 0x172e32e82b1056e 0x13ea300c48108ed 0x740b9461b872a 0x1926036814e8c87) (w 0xeec2ab809f0e69 0x27c02387348c97 0xeec2ab83f307ea 0x1d8406b87348c9b)) (q (w 0x1d8609a86028c9f 0x136c174820d0945 0x168c2da84e30522 0xfda3bec5b509ba) (w 0x13da3d4c331020a 0xcc41f947d989a6 0xa8c12047e386e6 0x162605485888fcb))) (q (q (w 0x16fa3f3c01f077d 0x102c18145bf8cba 0x8343e444098812 0xd8422684a30b22) (w 0x1ed60d087b48b23 0xb4a3c3c3990f0d 0x18723e4c4d904e6 0x8f417345878b0e)) (q (w 0x5ac0b486550b9a 0xc7c18d84a88fd3 0x12b419284aa8fd7 0x1b3624b86cc8fdb) (w 0x125c3f7c41908ed 0x138c13484228fe3 0x133c1be84be8fe7 0x1fce3f984dc86fb)))) (q (q (q (w 0x1fd612784d10981 0xcfe19f833b06a5 0xd4c01a801108a1 0x170432a47f786ae) (w 0x17063f485e902ca 0x2441bc87f70add 0x1b32048c3a9075a 0x13f21bcc70d08a6)) (q (w 0xe0419c456f890a 0x161a3f4c65d0606 0x15ec1ff4587881e 0xf4432543ff8a1a) (w 0xfcc1fa8337066a 0xcca286c40d0cba 0x15ee1ab8353006a 0x1bda1a3c3470105))) (q (q (w 0x35c3ea464b8922 0x198237bc7d701c2 0xe0c32647d58ade 0xcd43f4464d881a) (w 0x1b341bc84530fde 0x10404185cc86f3 0x104c39a83630076 0x1604190831b0622)) (q (w 0x1fbc23f85730e1a 0xdcc1c483e90752 0xee2386c3050832 0xc3438f464f8c9e) (w 0x103432e83b70a1a 0x1f5e08d87728a1b 0x180c3f4c1550c39 0x1fe61fa811d024e)))))) (q (q (q (q (q (w 0x4ac3bd47fb87fa 0x14023bdc4f30ca6 0xcdc1fb47fd892e 0x1b42400c12b0fff) (w 0x15c436483a9096a 0x1f82401c57f0b02 0xd0c2ba84b30b2a 0x104c3fd83730752)) (q (w 0x170c33083611006 0x19943fe865f0612 0x13cc32985a70cb2 0x9cc2df43438cc6) (w 0x6dc0ea84f905a6 0x1fb43f5847b088e 0x1c7c1f283e708a6 0x194c32e848509fa))) (q (q (w 0xd0c27f866309e6 0x12ce29282e4888f 0x1fee0ad86550e1e 0x13f41fc846f05a9) (w 0x1ee627986530f72 0x194c402c3fd0ff5 0x11b4220480789e6 0x120424e82d50896)) (q (w 0x20243e484f89013 0x1f2633184f30ca6 0xa4414580b701fd 0x31425a865109c2) (w 0xc8439083a90172 0xf9c3e48305063a 0x1ee4200871f080e 0x16042b885130d92)))) (q (q (q (w 0x201c209857f0b06 0x169c32c86650cba 0x103c30e84ff0cc6 0x111c33083610686) (w 0x111c1f187fa888f 0x13cc32981570bd2 0xd0c207861d0cc6 0x12d61f284fc888f)) (q (w 0x198424287b988ee 0x1f2620d84ff06c2 0x104a31bc4850c6d 0x55c40185e9100a) (w 0xc243e486370cc2 0x103c30e84470cbe 0x1964332834309fe 0x198c27986530b4e))) (q (q (w 0x6a418884488687 0x125c20c825b0e6a 0x26c0aa8760888f 0x18de20c84c5014a) (w 0x1e7c19b804507f1 0x9cc31b825f088e 0x106419c84c5097e 0x180a223c40f0c3a)) (q (w 0x78401d8155026e 0xfbc3f7847f0912 0x103c30e844707da 0xfbe24b84190ffa) (w 0x103c30e87fb0f61 0xfbe1a183ef0ffa 0x111e224831f0885 0x13d43f783e50a01))))) (q (q (q (q (w 0x18de20c8497097e 0x112c33083610b09 0x1fbc36683790902 0xff431b83e90e1a) (w 0x169c32c849707de 0x1b8420943798686 0x11ac263856287df 0xcc428084910cc2)) (q (w 0x1f52235c65f07e6 0x11343be456386c2 0x161c2b886610dc3 0x1954062870f075a) (w 0x158c3d7815b0ca2 0xc24235840f0c3a 0x169c1a183790cbe 0x1b42235c6650cb2))) (q (q (w 0x1b2404883a90722 0x15fc2c0872b0ae2 0x161e18483610826 0x8e42df84d109f1) (w 0x1fb40b286550466 0x192a328c491090a 0x170c330470d8ede 0x197c23583fd0b0e)) (q (w 0x169c1a184b106f2 0x195c31a86650cb2 0x1dbe20387a28ec3 0x11ac3b0840f0c3a) (w 0xcc42b1835288d7 0x1d6a2b1c30907ee 0x1b8e24884850dc6 0xcfc2c6851d0af5)))) (q (q (q (w 0x1f841b0858702e2 0x158c1f886e30cc2 0x159c25886350cae 0xdcc1d485750b2a) (w 0x127219fc65f0612 0xd8422684150c02 0x197c37186610fc2 0x199419f84ff07da)) (q (w 0x15d428985950686 0x169c23583730752 0x19641bc865f0612 0x101c2e08602867f) (w 0xcfc1fe85870cc2 0xd0c25883790cbe 0x196433286350cae 0x1d6437d433f8b4e))) (q (q (w 0x1ff433284fd0902 0xd0e19f840d0ade 0xef21bcc40d0ff1 0x19742438303061e) (w 0x194c40087350782 0x13f4331840d09e6 0xe141bd873501ae 0xd0c1e785e906f2)) (q (w 0x198c27986531002 0xd0e19f840d0cca 0xce418e86f7077d 0x19341fa83f3008e) (w 0xcfc20683430706 0xd0e3f583b6808f 0xde627986510cc5 0x16c421082f50fe5)))))))) (q (q (q (q (q (q (q (w 0x6d4134850f0b3e 0x128c36884e303ce 0x160c2c085130d92 0x6d622684130b0a) (w 0xeec2f480d30fd1 0xd840da83c1079e 0x197c30183790cc2 0xe0c31b871f080e)) (q (w 0x196c32e84f30cc6 0x9a61fe840d0c6a 0xde619183290c95 0xdee19f840d0b85) (w 0x113424e84810905 0x19841b087fd0cbe 0x11ae20985830a26 0x193a241c66106c2))) (q (q (w 0x168c2c8451d8cba 0xfec19886c10e56 0xc1418787350252 0x17a4286865f0a3a) (w 0x1dec24183c1079e 0x11aa241c661081a 0x11ae330836107fa 0xf3c2f481550e01)) (q (w 0xdec24183eb08d6 0x1c7c20184070c06 0x10341d2865d0cc6 0x11c134865307fa) (w 0xd0a1bdc665067e 0x1c7c248848506f2 0xd0e1c1840d0cba 0xedc1ea815f0bd1)))) (q (q (q (w 0x18d432d81b488d7 0x6d6330865f06c2 0x1cd409583370ee5 0xc3c18681b5079a) (w 0x1c7c203860308d6 0xdec25883830686 0x11c1fe82690ca6 0xcfc332865d081a)) (q (w 0x134412984c0808f 0x6d608c82d48257 0x294145426983be 0xd0e18483a8867f) (w 0xb521bdc3730751 0x96414443cd83aa 0x198422d864a88d7 0x1282241c35b06c2))) (q (q (w 0xf142f4450d8dbe 0x1cd406e80c90cb2 0x52c0a6801b00d2 0x110401281aa8a3b) (w 0x9bc13140258886 0x6a42b1c28f051a 0x11cc16a458381be 0x103c09383f70a02)) (q (w 0xc241bd86d68b0f 0xeec06e873486f7 0x1646207877b0aae 0x5441de805d0e25) (w 0x17060ef82d48b4f 0xe142d380e10e6a 0x194c093840f0b22 0x3241c5459189e6))))) (q (q (q (q (w 0x1741fd85e902a2 0xdec1ab8331078a 0x103c32c83090e5e 0x16421bdc5710e56) (w 0x1244330837b07a6 0x1ff432f81270a02 0x100420784f30ca6 0x198c32e871f0906)) (q (w 0x14742e6437b8e56 0xdec2bf841302c6 0x1c7c20384830c06 0x194c093858707fa) (w 0x197430e840f09e6 0xc0a1bdc663008e 0xc743e8451d866a 0xf6418145878882))) (q (q (w 0xae417443d987b6 0xe641a486c28b23 0x173624484fc8b4f 0x13c2300c7c709f9) (w 0x45c1fa46378572 0x135415084ec8c9f 0x194e19a879a8ca3 0x195232dc4d509f5)) (q (w 0xaec2e585e902d6 0x56c17286548b97 0x196c2e685bf0b96 0x121c27e45bf808e) (w 0x198e20685008b97 0x199616a80a504c1 0x1dbc2df46c385a2 0x125c20d437b86f6)))) (q (q (q (w 0x114622885608b7f 0x117425581bf09e1 0x40236bc4850922 0x123c27e46f7805e) (w 0x161c1d883388df7 0x1b3420c8497063a 0xec618f83b68673 0x1312380c7cd0049)) (q (w 0x120427c47138712 0x1d661a483028e6b 0x1c7a3b0c25905a5 0x19341c1840d0762) (w 0xf4c3ee43b18cba 0x15ea326c37b008e 0x1fdc048856105ea 0x15fc05d872b0ae2))) (q (q (w 0x13ea05dc4130e42 0xc2405d856187fa 0x120c2f483390cbe 0x19643ee83db0652) (w 0x12c431a86570c9a 0xdec02384cb0782 0xdd422883328177 0xea401a801105ea)) (q (w 0x15c436083570122 0x104c390857f0e56 0x14c04042f586c2 0xce6207814c8667) (w 0x180a1bac7350b09 0x195427d840702ca 0xdd41e285e90572 0x13bc1b083b10cb2)))))) (q (q (q (q (q (w 0x2ec26584eb0896 0x1f721bac04706f6 0x2ec26584eb08b6 0x1f4a05dc04706f6) (w 0xe0438f83030916 0xdd405d86608763 0x11c1bd84cb0ac2 0x2ee0e18460808f)) (q (w 0x1de21bac1f103c1 0xc0a1bdc2fb09a6 0x122427c445189a6 0x13c415687008907) (w 0x1c7c3ec83028ac3 0x17a620483f68b0b 0x12141bc878707b9 0x2ae05780aa87bb))) (q (q (w 0x1492057c383097d 0x180e17282e70462 0x12141bc87870605 0xbde17b85ae8c6b) (w 0x1b6a2d7c3890c9d 0x13c2326c4410652 0x137a327c4590576 0x36c0a5426b84d6)) (q (w 0x197e26a84ee8cbb 0x1cba330c4d109f5 0x3440a746db8662 0x1cd608687148e03) (w 0x11fa16bc1db05ad 0x43c39a476f8832 0x83c10a84c88e6b 0x340058714841f)))) (q (q (q (w 0x47416a42158cde 0x85600382148ef3 0xe4e1cd8393097d 0xb523bdc06f0411) (w 0x10641c9477d83b6 0x1e6e12982d08f0f 0x85217bc2f70fe5 0xad417442158cde)) (q (w 0xb923d1c2370f3f 0x8c417347af855e 0x97612e82d28f63 0x1b5627186d50865) (w 0x1f2609b80990271 0xc0a3e6c6c90da1 0x125c3c385870652 0x29416847d58832))) (q (q (w 0xad410a47d985aa 0xcf424e47dd855e 0x165c2b4835d06a6 0x17fa19ec6c50b46) (w 0x1c7c1fa47e182c6 0x1fbe13982608fd3 0x1fce050801b02ed 0x1fde181839907e9)) (q (w 0xefc1dd831d0fd1 0x1fee05081768ff3 0x131425f827304bd 0x1ca606e87289003) (w 0x131218bc31d062d 0x9cc26248038706 0x1312402c383097e 0x20161c1880504be))))) (q (q (q (q (w 0xfea3c8c7910fed 0x5cc10543b5876a 0x6f40d547f782ea 0x11da220c4410892) (w 0x52a1bac47f06ea 0x3742f3480781ba 0x4940a648098be6 0x6e4131828a9017)) (q (w 0x20362b181af030a 0xef2124c24904fd 0x9fa407c329063e 0xc5a408c5530a82) (w 0xc5e1df83bb003e 0x2036406801d0ac5 0x204e00e801f0891 0xefc1dd830d0f21))) (q (q (w 0x44c20383f6861b 0xc00480e88f23 0x72c0e6874c81d3 0xa2406f87fa8e9b) (w 0xe043f44815851a 0x116c25447e98606 0x206624384f8902f 0x13ea3b2c76509f5)) (q (w 0x11a4280881b87c6 0x13b437984f90eca 0x2a440c83030652 0xe4c26584c1097e) (w 0xe4c21484f88727 0x120c25e43938996 0x1e3c275826f084e 0x12fc054839309de)))) (q (q (q (w 0x11fa1c9c4cb0982 0x17221a2c479068a 0xd5a275c05f00ce 0xd9425146f38612) (w 0x188c0ac85d28ecb 0x20761b083549033 0x1cbc288c5110ac9 0x19c311481f8612)) (q (w 0x120428686c09043 0xd8423f84790662 0x177c11686928a1b 0x2c00385589047) (w 0x1c31e48258d5e 0x53a413c67f0016 0x14aa414c0cf00ea 0x5cc102482b8242))) (q (q (w 0x20b6005800702ea 0x81c102803f0c85 0x209e00688268c87 0x20b2321c7d90c85) (w 0x190c16a482d801a 0x1c0058530905f 0x20c6315800d0c56 0x20ce27c839f09b1)) (q (w 0x34320483589fa 0x20de34680070016 0x20e603980750c81 0x20ee08f81230c81) (w 0x112241ec4470629 0xc24344483f8832 0x6e410248418d1e 0x20cc2e64843837e))))))) (q (q (q (q (q (q (w 0xb407d48338912 0x211e052828e908b 0x744424c48908f1 0x9bc168484b8932) (w 0x213e0af8606909b 0x12aa428c49b0a01 0x4344034853890a 0x104408f880690ab)) (q (w 0x1c4039800e900f 0x1b4391485780ea 0xb4a42cc0e300d2 0x74c16a485b84c2) (w 0x216e3a4885a83a7 0x53442ec04105a9 0x1fcc169485f8246 0xd3402d47f3829a))) (q (q (w 0x1fca430c0810112 0x10c3b947f390be 0x218e0ed884c90bf 0x822432c1c101f1) (w 0x12642ce48678372 0x21a61e287208b3b 0xb92435c2b705d1 0x69c104486390c6)) (q (w 0x66c3bd486d9026 0x1bc03585308337 0x204640882de8ef7 0xd2c19284a506d9) (w 0x8ac1128830894b 0xe7e1cf8758844b 0x1d6619b811b07ed 0xdbe1b782f906e1)))) (q (q (q (w 0xdc610d844d093d 0x21be11a823b1061 0xd4a438c03101f5 0xbaa1a9c3a90e2e) (w 0x1db2175c1b9036e 0xe7c27e47178926 0x12443f6439f89f2 0x13f420387e08edb)) (q (w 0xe7c1b585c9091a 0x118a439c48d0c56 0x118e25684af0926 0x124e24284d509f1) (w 0x18ac36b85a70c95 0x5ac2f246d788ba 0x20c436b856e90eb 0x13cc31844938926))) (q (q (w 0x21de38f84fa8daf 0xc0a43cc48509f1 0x4741fa487b86d6 0xca418e86cc90fb) (w 0xc0c1c087a690ff 0xc54206830c8f4f 0x7840ce8447061b 0x106424b862b1062)) (q (w 0xc7c18648818092 0x22040c181d1004a 0x95412d80a50142 0x125c31580050152) (w 0xcd43d3430d8832 0x18ac18685310622 0x188a186c0490832 0xb8c07f888190ea))))) (q (q (q (q (w 0x1f541c084bf0746 0x106431583350606 0x20c43e881c50386 0xc4c18880190046) (w 0xc3412986ed03aa 0xc360248419092e 0x147418883890a61 0x12418684c50b16)) (q (w 0x14c2186c4190c56 0x7f2189c389066e 0x86c28643a38b52 0x67430e82e30c46) (w 0x18bc41881b9036e 0x131413984850912 0xc442238313097e 0x125c1868479060a))) (q (q (w 0xc341a287a70832 0x6e620c862b092e 0x18ac3e3841906f9 0xbda186c1b90fe2) (w 0x16d424e835f06ba 0xea42ba85710a26 0xe5c07f85e5078e 0x119425f81c506e6)) (q (w 0x1e1c24284cf0c5e 0x6401187c7071a 0x189c3e883150896 0x18a4312862b061a) (w 0xc1420c84970962 0x6e43f884810c66 0x13ac10680848047 0xd5a0e2c1ff03f2)))) (q (q (q (w 0x2142e484eb06c6 0x20c43fa802485ef 0x14ec2b482f7036e 0x77401d861d038a) (w 0x1fc40f883050ea6 0xc6c0dc847f0392 0x111c0c88321063e 0xee20c84970046)) (q (w 0x131405284f507f1 0xec2988389097e 0x6e43f880230622 0x1bd439340238832) (w 0x93c3e788310912 0x125c26583930982 0x8e011803b8832 0x75c22087f51061))) (q (q (w 0x11240de800303ba 0x8c3668419092e 0x14c40d381e0836f 0x12fc26080a904a6) (w 0x7c441881b989a2 0x106424b8449037a 0x7160db80230d9a 0x106422481890371)) (q (w 0x6e624b81b70046 0x110217bc41d0a61 0x112417b800504b6 0x6dc0e8871305ef) (w 0x6f40dc883103aa 0x1b3420c84970892 0x21cc256430d8046 0x14cc2d187648623)))))) (q (q (q (q (q (w 0x2142e4821d03f2 0xc9419685311026 0xc443178465061a 0x187417b84c10996) (w 0x7b40f781d103aa 0x6dc0e281b91062 0x6f40c8844b0392 0x1b3420c84970892)) (q (w 0x16c421141b78046 0x137c109850f0796 0x16d424f844f09c6 0x9fc2a385410a26) (w 0x8407f85e50536 0x18a430c81f70882 0x6e630f84490322 0x6e430e81a70625))) (q (q (w 0x90c127826f04e2 0x99426884bf0982 0x11943268831065a 0x121424486330c5e) (w 0x112c258862b0076 0x8c3668449037a 0x6dc23c848108fe 0x18ca011c4970832)) (q (w 0xee1e083c309e2 0x13c20dbc2a70511 0xf142fe41b9854e 0xf3c2f941c58786) (w 0xc3615182e885ef 0xc4606d88470cb9 0x7160e282f70d51 0xbde1db831f0f81)))) (q (q (q (w 0x98a189c22105c5 0xc5614682890142 0x1621a2c4990a01 0x4e427e803906a2) (w 0x8cc4184039826a 0xac441840598472 0x8c318435d856e 0x70c0de820886bf)) (q (w 0xb540ec87fa871b 0x5b42e443c785a6 0x135c18143cb82b6 0x8c411b8214879f) (w 0x113e0588102883b 0x113a26bc4070c09 0x1c52227c3d90566 0x1af227ac0c9019e))) (q (q (w 0xa943ee450d881a 0xf2e1e588188a27 0x13d228ec40f0f21 0x133c3ef44f581a2) (w 0x16c620787888b53 0x12f22fec4110e51 0x33c32444bd801a 0x1936207882a8c3b)) (q (w 0x1e5a35ec49110a5 0x6244194713881e 0xdee180837a8e53 0x113a2c1c0050b05) (w 0x100c2e5444f831a 0xd8c02f83568ecb 0x19fc41347878612 0x1e4600d87e68f13))))) (q (q (q (q (w 0x10ca3cbc29d05c5 0x103c28047c18612 0x98c00281ae8f8f 0x109c21484aa8f9f) (w 0x1f4600d828c8957 0x19723eac4cb09d9 0x57c30447dd821a 0x110c22384648fbf)) (q (w 0x36c19f865c88cb 0xcfe087814c81b7 0x7823f3c0d10295 0x1fee23c84770092) (w 0x1fc402481ed03c1 0x113431940498e4e 0x343fb41e18c5a 0x2c006857c8fe3))) (q (q (w 0x1122358c6b1000e 0x123427e4819907a 0x20ae0f882d0904f 0x1c005800d02f1) (w 0x340b94833884a 0x211e11382e2907b 0x20be0ed8499105d 0xfda2abc3830aad)) (q (w 0x1bc1054853823a 0x11ec2df847c90e7 0x11ac010828a88fb 0xc743ba446b84b2) (w 0x1ca22dfc3bb077e 0x1f42441c1d50dca 0x126423f47d1803a 0x6960d28288910b)))) (q (q (q (w 0x2420d0c1a11031 0x38440440918612 0x342f34809874a 0x17d400385f50016) (w 0x21b627f886c8beb 0x221e15481990519 0x5d2444c1cf0fb1 0x12b2445c00d000e)) (q (w 0x129c276488d873e 0x1d52253c2e309f2 0x34005800702ea 0x129c21584d51066) (w 0x124417182330f7e 0x129e27987888857 0x1d523dfc3690605 0x20cc0ba888f8922))) (q (q (w 0x224621582b1056e 0xac444886cf000d 0x2246242842b056e 0x121444886cf0015) (w 0x224621582b1056e 0x121444886cf0019 0x1b3e21582b70562 0x10ac27c84e70d79)) (q (w 0x10ae24286cf0466 0x1ad634084f30d69 0x19d633384f30ce9 0x1b3e0b1815f0b89) (w 0x1542448c00b001d 0x1aac005800d000e 0x209600688248d57 0x1fe620683830ff1))))))))) (q (q (q (q (q (q (q (q (w 0x224e18f83290a19 0xc8e18d83230a19 0xc2444ac06706b1 0x22660628282912f) (w 0x1b92424c1d51091 0x6c0a5489b83aa 0x227e1238284913b 0x35c0ba408f811e)) (q (w 0x152c44c48a1819a 0x228e20384fa9133 0x1afc34848a58c1a 0x70411f46bf8ee2) (w 0xb9a043c0870106 0x43c38241c1845a 0x76c3bc423f829a 0x1fce3f9814a8ee3))) (q (q (w 0x35414648a78222 0xe3423248a98352 0xa4c28748ab8886 0x43429548ad8532) (w 0x191e0ef86468a57 0x81a3b3c3890ecd 0x1ac39c48af83ba 0x22c640988188e73)) (q (w 0x140a459c10f0f05 0x4340a348b58216 0x125428048b78192 0x89c1108508892b) (w 0x17cc45cc2e70f5e 0xac427748bb82ae 0x30c28148bd899a 0x115622a86bc8a07)))) (q (q (q (w 0x16dc27d834f07b1 0x15ba1a7c4cb09de 0x7cc09848bf880e 0x1424268887883e7) (w 0x230e33085089183 0x231633d84f30d4d 0xf62463c4cb09f5 0x56c31348c98806)) (q (w 0x1f1a466c6891197 0x13ea467c8cd0932 0x22ec46748d184ee 0x22363f6888c9177) (w 0xd1445d840f0c4d 0x1f54194871e9177 0x12242db48cf8a7e 0x142427986a711a7))) (q (q (w 0x4c0b8843491ab 0x83c283850b018e 0xa0c1248245048e 0x13c2124c19704fe) (w 0x64c13f450788ae 0x42445a41938532 0x140e05f85028213 0x17ca45ac1710861)) (q (w 0xa0c382829b019e 0x53405c809f024a 0xb9246bc40f029e 0x1740fe48d98562) (w 0x5ac12448db841a 0x14cc2a086c503f2 0x19140ad81970aa6 0x1e2c3f442498d3e))))) (q (q (q (q (w 0x121424881130fda 0x86c0b286a50c1a 0x103c35082df041a 0x150416486ee85bf) (w 0x1a9c16f85530492 0x1c740ad862709e6 0x19b40cb86890d52 0xec422d86bc8493)) (q (w 0x1a84106821b0d4a 0x112c14887d48763 0x16e42a9843105be 0xec40fc85370a66) (w 0x90c16484c3119a 0x1054265866d032e 0x92427986a70726 0x19ec45d86590d12))) (q (q (w 0x1af422d87da8763 0x83410d86a5090a 0x121c3ed478b8d42 0x14fc2f983db07b2) (w 0x1e2c4088291052a 0x92427986a70762 0x19b433d86a1032e 0x92634488bb0cb2)) (q (w 0x83c008850b018d 0x7e40ff82830a9e 0x155429985410d92 0x131c09d82df0aa6) (w 0x91c16484c1119a 0x191434f8243048a 0x106445d86590cda 0x1c7427986a70d46)))) (q (q (q (w 0x19ec34482490d52 0x91e16f88ca841f 0x1504336820f0ddd 0x13cc35382470aa6) (w 0x1964344871d0d52 0x1e9a107c67b1176 0x83c123c191088e 0x1a9c24b84190ca6)) (q (w 0x1a8c33d86a109e6 0x10641c9420f8492 0x83c27986a7052b 0x83e33d82490d46) (w 0x65c1b887770ddd 0x6442a286ee8493 0x1a8c24b8419088e 0x1a94181821b0492))) (q (q (w 0x133c2408485090e 0x1a9c20384fb09fa 0x1aa427982c5058e 0x22ec32c866d0d42) (w 0x19ec10782d90c1a 0x132c35342498d12 0xb6412484f3114a 0x83e33d8689041e)) (q (w 0x189c0a8c40f02a1 0x17408280b90282 0x92624f86a48283 0x12b43f685a90f7d) (w 0x1a942eb84850922 0x83435082130422 0x18446b86268423 0x124439d406180ba)))))) (q (q (q (q (q (w 0x6cc10b86a5090a 0x83410880610efe 0x1a5c0ff81f90022 0x1aa432286a10d3e) (w 0x1af2109c197085a 0x112c22686a50472 0x5c400985b285b3 0x1a9216fc4310866)) (q (w 0xb6622682d91182 0xf2428c85ad0845 0x10c426f84e302e2 0x1a9411986bc86e3) (w 0xb66225844d05b2 0xec636485b906e1 0x84e0cb82130505 0x15042ca85b506e1))) (q (q (w 0xec429b82130a8e 0x9140cb86a70d52 0x84c14882e48427 0x13cc35382d90592) (w 0x19ec45d8659041e 0xb9a109c66d0d52 0x108e0fc83b1841a 0xb7c046825f0981)) (q (w 0x105435386450d2e 0x196433681970862 0x25420b408d9176 0x734166808d0616) (w 0x163429483770846 0x131c1e4826504da 0x137c271837102e2 0x16542da84310866)))) (q (q (q (w 0x151c2a185410a72 0x65c322869704fe 0xb6445d86590cda 0x1aa433d84f30d4e) (w 0xb3a046c213041e 0x152c28282850282 0x163c0b884310b32 0x7fc0fc8211115a)) (q (w 0x65c35386450d3e 0x42c28d80c6812b 0x4c0b882df0b1a 0xa142188433011e) (w 0x153438485b9059e 0x1a5c04a85350a6e 0x4e14d81970c8a 0xba2047c20d03f9))) (q (q (w 0x140c31388d711b6 0x166429e854b050a 0x13242c781710862 0x4c0e681cb115a) (w 0x23414882930532 0x1a5c0cb82d90426 0x196433686450d3e 0x1a9c354820f1176)) (q (w 0x1a92009c67b09e6 0x6cc10b802508a6 0x443bf408d8cb2 0x1a7c34b828300c2) (w 0x2242eb40958c8a 0x1b3410e83210636 0x16d426f844b083e 0x143c2cd80950a82))))) (q (q (q (q (w 0x1741068211011a 0x191434f81ff03f2 0x1a8c20c84970cb2 0x23618c866d048a) (w 0x9419082b50201 0x112c2f980b90d9a 0x1c2426f854f0506 0x19b404685370d92)) (q (w 0x125c329830310fe 0x9635186a10832 0x1dfa046c0650cb1 0x7e4108808d00c6) (w 0x191434f869703fe 0x22ec32c866d0cf6 0x236033814280c7 0x9f4031853b0a2a))) (q (q (w 0x162c26380250532 0x90c16582c90982 0x106445d86590cda 0x1a8c24b87c70c4e) (w 0x83c33d84f30d4e 0x18e0338658804b 0x9fc28182930991 0x15ac293854b0286)) (q (w 0xcc43528217103a 0x734166876f0eaa 0x7f40ff82110392 0x125c322869f0d2e) (w 0x25627986a70832 0x4dc240804b03d5 0x1324203821109fa 0x41408381090c1a)))) (q (q (q (w 0x191434f8697059e 0xa4c06180bf0e9a 0x1c240c9827f050a 0x14d429b85330a9a) (w 0x1a7c34b8025012a 0x1aa432c866d0c8a 0x125c3e3862700c6 0x13cc35380130d46)) (q (w 0x194c12388bb0cf6 0x4c35184970832 0x19ec35084f30d4e 0xac415b88d48027) (w 0x12042d187a4804b 0xca421887db0d8a 0x9429f87d50896 0xa5420a86a3032e))) (q (q (w 0x1a9427986a70726 0x19ec35080130856 0x83c45d86590cda 0x7940e581f88027) (w 0x12c416c88b48097 0x31e207814e8187 0x2fe05c80bf0c4e 0x101c2d1856f0491)) (q (w 0xb6c025860d0a66 0xdc2025c1e503d2 0x15042ca85b504d6 0x105a083c27f0a8e) (w 0x17403080bf0022 0x14f42a581ff050a 0x5ec2c780c30b32 0x41c1498299115a))))))) (q (q (q (q (q (q (w 0x1a5c0cb82d90096 0x1a9c33686450d3e 0xb8411b88c28023 0x9fc20382910b9a) (w 0x55438485d70c1a 0xb1404a853702b2 0x18c12384f30d4e 0x10643e386530c4e)) (q (w 0x1a8400886a3092e 0x83c45d86590cda 0x1a9c00982c7058a 0x231a008c67b09e6) (w 0x443548025119e 0x1a8410784f30d4e 0x124425640118cf6 0x106440c4013890a))) (q (q (w 0x7b40fa847a804b 0x1861b4887a8097 0x2ea031c27709f1 0x25629f87d50652) (w 0x1f5446383290811 0x10643fa40bb8a7e 0x30e1b58716817f 0x53c30e803f0e09)) (q (w 0x34413d87dd0e06 0x56c3e38626820f 0x115c1ed84f08213 0x424344410b855a) (w 0x17cc08385d68213 0x5ac0b686270c1a 0x42427f815b02ca 0x1422083c6890022)))) (q (q (q (w 0x41c14e82a30f62 0x42608382e50022 0x7fa0a0c1d90369 0xbc41d741718dce) (w 0xc243a7417b85da 0x6ce0ed88728327 0x6d6181845f09e1 0x72e1b183610bb9)) (q (w 0x1eea0e6c3c30d75 0x7fc21a83310392 0x7660cb8309112e 0x13b41cc832907bd) (w 0x88c10341e589de 0x8220f5c1cf03d3 0x222a0fcc2290332 0xacc27742098016))) (q (q (w 0x1e3c419420f89aa 0x8d411d84bc8423 0x85e38f88c68427 0x9160c481f10cc9) (w 0x11e2123c6af1049 0x92627f88330412 0x99632d88c9041d 0x63c135c46f07f1)) (q (w 0x47427d82d309fa 0x9aa0c7c779080e 0x13ec46384fd0ed6 0x9ae3bc8407023a) (w 0xa22136c21b0f85 0x1c005827d82e6 0xa6e32386408527 0x2232162c3e70b99))))) (q (q (q (q (w 0xb3e24282c789fe 0x1bca16cc40f0c41 0x2ea16dc1970746 0x122441940bb8e7e) (w 0xb44415820885bf 0xc2c12284bc8617 0x75436142458e22 0x91614a82450492)) (q (w 0x21a124c1c30111 0x123c1a8848b0696 0x14fc1ed83d90fb6 0xc2e0298136810f) (w 0x40407c839d016d 0x1c0068890816f 0xa3400b80b68633 0x15ba05bc0d50e8e))) (q (q (w 0xc6e009836b0e3e 0xf6401883cf09dd 0x102c27d4351889e 0xd4615984d506a2) (w 0x1f121b4c45d09e1 0x1cfc085845f097a 0x2c407c436b855a 0x1f14143810086e3)) (q (w 0x134c181810b065a 0x1cfc1ec84f109de 0x102c37d4377855a 0x2ec1bb8314873b) (w 0xab40c48183073a 0x13bc1b584508177 0x1cfc1ec820f09e2 0x6f418a436b855a)))) (q (q (q (w 0xe21bbc4f10a7e 0x1c0b940398162 0x14fc1bb83150016 0x12f414943778e7e) (w 0x98c0de87d48527 0x4cc078828b051a 0xa4c0cf817d00a2 0x102c156873f06ee)) (q (w 0xa340dd80f8837b 0x6f405680cb001a 0x6f605881348377 0xa34003801706e1) (w 0x9f2131c0d5033e 0x46c08b827d82ee 0xab439f81ba8517 0x6ec1a880388377))) (q (q (w 0x2ec1b582630516 0xe620382ad0e7e 0x1bda05dc04d0101 0xa7c3e241bb8552) (w 0xa12126c185049a 0x13fc45842638e96 0xd460b285fe8517 0x63c1a84377823a)) (q (w 0x26c05080f8873b 0xaec017808704c2 0xddc16983cd1062 0x11c275839d04ca) (w 0x56c207805d0e22 0xec39684fc810f 0x128c136844b0902 0x14cc1b087070b46)))))) (q (q (q (q (q (w 0x7ec31782bb0a76 0xf340e484930412 0xe74132837705aa 0x21c20787110c4e) (w 0x171a01dc15b008e 0x1ada043c16502da 0x83c10841fb8f0e 0xe4c244848707b2)) (q (w 0xb62108c4cb0b6e 0x14c201dc15b0076 0x1d0413580b70c8e 0x32c29840b7855a) (w 0x103c05b839c84d7 0x56c01d82d902b6 0xaec1b4403b881a 0xacc26684ee816f))) (q (q (w 0x1cac2b8809085b3 0x18bc18d85c886d3 0x86410d820d0c56 0xee0ad80470076) (w 0x3ea10cc1970f81 0xea18dc3990742 0x1b40a3403b881e 0x157c1cec0cf06ef)) (q (w 0x1214192839e8747 0x15b21cfc6bd0026 0xf260058007001a 0x18c21e7c10f0f41) (w 0x84631584f30422 0x120427086cb04d9 0x101c27d84fd098e 0x13f2136c3c3052e)))) (q (q (q (w 0x22fc31743df880e 0xb0c083861f04da 0x11c10883510c66 0x157a108c03b02b6) (w 0x9b60058007001a 0xd42108c40f0421 0xea201cc2c30072 0x168c2b88369071e)) (q (w 0xd8422682f50946 0xd4217ac3090786 0x18bc24284fd080e 0x18b4312861905ea) (w 0x18ba1a8c6310046 0xd44106821b059e 0x18ac01c863309e6 0xb0c083815b008e))) (q (q (w 0x103420782110076 0xee14a86928073 0x188c27f882103b1 0x84627f884883b3) (w 0x1d54198881d0d21 0x6d2167c4ff08fe 0x20dc05b82bb06f6 0x83c27986770422)) (q (w 0x1a341c983d90d26 0x159c2ca81d8816f 0x6d62bc85750a7a 0x2de27f8653016d) (w 0x14fc2cc82911131 0x2dc20a841b0326 0xeb41e083c30d2a 0x1a3c0cb8841036a))))) (q (q (q (q (w 0x19a431180c5074a 0x6d62068688816f 0xe432a840f016e 0x12b411a85d2816f) (w 0x76627f835b06c6 0x5c0c8808f0111 0x13fc22084491026 0xc141ad83630ba6)) (q (w 0x5e32a835906aa 0x1582047c4cd09d9 0x20da1a8c4ff0b0e 0x13cc33b82650422) (w 0x116401d82118d1a 0xe405b840d06a2 0x91634682448077 0xf6c1ec871f0b95))) (q (q (w 0x19dc13282450c9e 0xec20c869309e6 0xee01c80b70d1a 0x1822122c4850d21) (w 0x19dc0c7826582aa 0xb1a1a8c4f3031f 0x922024c4850092 0x11943fd84a5038e)) (q (w 0x6442e684430516 0xb2c3048263080e 0x50c0aa83cb059a 0x31432a882109fe) (w 0xb0c311840d0d12 0xe3c19d83fe838f 0x5c209830702aa 0x159c2bf83ab075a)))) (q (q (q (w 0x148c28f85730a72 0x1a441b081c70a42 0x1a2c34682c30092 0xf0c06284190d0e) (w 0xd44349840d0d12 0x19a431186551042 0xec311818f0d2a 0x5e05b8039081e)) (q (w 0x11da01dc40f1041 0x1d941b54049848a 0xe400b82110306 0x2de20d80390d26) (w 0x1d0432081df0f39 0x1ca441b82a9033e 0x13fc2798677049a 0x5c05b841b0d26))) (q (q (w 0x12ec27640b78072 0xab4346834e831f 0x1220e3c0170072 0x1c643208361066e) (w 0x13fc05c80d50196 0x7fc0e482ce8093 0x4020e4c5390ace 0x112c1bc864b064e)) (q (w 0x1b4426e83030d22 0xdcc25f84c7099e 0x7242dd85750752 0x194c024828d0322) (w 0xc241d2868d09fe 0x1a42024c3c30d1e 0xd6c1b085950e1a 0xe941d687190aea)))))))) (q (q (q (q (q (q (q (w 0x1a420e4c68f0612 0x8341ad83610026 0x14f42b481fd0de6 0x64421a85990b2e) (w 0x10540e480b9051a 0xf0c34783090092 0x72627f87b88093 0x1bcc3e581d90d21)) (q (w 0x76618485670b2a 0x1bd427b83e508f5 0x7642dd84e1098e 0x13fc24481c9082a) (w 0xa7c41b83c30d1e 0x1a5402482910552 0x5c05b81c70076 0xe40da80390caa))) (q (q (w 0x17342e5836a8077 0xe4346810b0e3e 0xa6a024c0170076 0x22a427986770e82) (w 0xe4349803b002e 0x42e2798676816f 0xaa414f8729106d 0x12401c8017016e)) (q (w 0x20dc24481c88093 0x68405bc419017e 0x5c01c84ff1152 0x2fe01d80490832) (w 0x5c05f82a9016d 0x2fe01d80490072 0x2fc06c87b5016d 0xe401d80170092)))) (q (q (q (w 0xe608c8640802f 0x181a01dc1ed0411 0x113410c404982aa 0xabc3638832816f) (w 0x6aa05fc2e5056a 0x36627f8465000e 0x6860aa81590b8d 0x9020dac00d0525)) (q (w 0x17220e3c1850312 0x18820d0c1a10fc2 0x2fc0e441d980ce 0xb9400b40bf890a) (w 0x2fe05f80168393 0x42108c2e7002d 0x65c226840d103e 0x11fc2a8855f0662))) (q (q (w 0x1c006800b01b2 0x1ac43fd84290412 0x13fc118841d1066 0x12c1f2870e81b3) (w 0x2fc10880d90482 0x72415c82b5055e 0x2fe00b804709fe 0x72429282c50799)) (q (w 0x12a05fc0bf002e 0x2fa025c1f5096a 0x1a9200bc0170f5a 0x5ac34840bf839a) (w 0x55c2f740d98bf2 0x56c43a41c982b6 0x8460888748839b 0x55c2e282310be9))))) (q (q (q (q (w 0x5542f1424582b2 0x57c2ff424982ae 0x9b2126c2490bca 0x13cc35c426d8d5a) (w 0xc2435942938d06 0xb1e36b8620858b 0xb9c14e82a30489 0xb3e0fb801705ca)) (q (w 0xa7415182311061 0x5a417282e70b92 0x5c16785e5060f 0x72431142cf83ee) (w 0xb3e0fb8017059e 0x175a193c20905a1 0xc6219dc5f302d2 0x5a42e3434f8bb2))) (q (q (w 0xf221a8c6cf0bc6 0xb3a1adc5f502be 0x5a42f242cf881e 0x55c2e2436382b2) (w 0x184a1b1c3630b92 0x183a1b5c5f902be 0xd6e1ad85f502be 0x7ee2f081fb0d51)) (q (w 0x1c921bcc23105c1 0x794463437b897a 0x12143fd43cd8996 0xa7417243ff8922) (w 0x6dc21f84c4882f 0x63e21b818e836f 0x6e60dc84390a19 0x139414383b30889)))) (q (q (q (w 0x6dc0c780af0372 0x6a439140af8706 0x1c41e418f8ac6 0x2bc14641a98016) (w 0x2be3ea843b079a 0xc7421e837d07c1 0xf820dbc3bb077e 0x6e61dd83bf063a)) (q (w 0x5d2143c4a7048d 0x8242c482a308d6 0x226c23887f50f26 0x96416980450e22) (w 0x55c18340458dca 0x17643d78318851b 0x7d4120430782b2 0x1f143e783148633))) (q (q (w 0x17d420385cc862b 0x1eb4172829d0546 0x9242f2431d851a 0x1642124c31d051a) (w 0x85a146c2a5012a 0xa943ea828d08ae 0x9263d68248842f 0x1a92146c60f0791)) (q (w 0x202a18ec5f9078a 0x37c324437d80d2 0x49439b87f881bf 0xfc03b43b38706) (w 0x140d78310877f 0xc46090865c835f 0x38c0d7880d029d 0xf3620685568793)))))) (q (q (q (q (q (w 0x20221f0c1f70d7d 0x125c3b7441f81a6 0x74e08c81d28847 0x7221bec40f06f9) (w 0x12ac39d4245848a 0xf2620883c88863 0x6ca219c4110df9 0x57c2f341b38932)) (q (w 0x7c410444378ada 0xc9e25e832683e3 0x1ecc151829d1106 0xa1a21cc71105ca) (w 0x1ca417282a3053a 0x71214ec7b30872 0x8dc18644398f5a 0x1b2427081fa861b))) (q (q (w 0x104c2bf85810e56 0x173424183fd098e 0xa4415182e70482 0x10e43fe81cb05ca) (w 0x7dc16e82cf0b86 0x14b41d882f483f7 0x6bc1be855102de 0x1ec418686b104da)) (q (w 0x1140fd80df0212 0x9240fb87fd0b86 0xb3c14e85010962 0x252022c41705ba) (w 0x1cfc1748217015e 0x140402282a70856 0x11616e82cf053a 0xb9c0fa88590fc9)))) (q (q (q (w 0x105c41a880705ca 0x203415180da815f 0x5be071814f0792 0xa940dc83010019) (w 0x36c05387b1061a 0x5bc2c1818f077e 0x53c01f8417015e 0x1c8a057c0e30296)) (q (w 0x53c01f80db0fa2 0x1e4206dc0e30296 0xfc391816f8706 0x63e071814b029e) (w 0x63c1c381b7035d 0xa8c07180af0a02 0xa9c2e180db054a 0xb3c124804501b6))) (q (q (w 0x1bca022c2dd03ee 0x18b2057c4a30dbe 0x13cc2e840db8612 0x13cc2f6418f8bbe) (w 0x1a5a0dbc5fb035f 0xf0c3e6417b82f6 0x7ee24c84788373 0xd14022c045008d)) (q (w 0x14241e186b0842f 0x92627986828483 0x2202136c06b115d 0x5a42e941c98392) (w 0x20e40b68856853b 0x19dc0b585ec854f 0x95c09482d2859f 0x9a40bb41298536))))) (q (q (q (q (w 0xe212bc2d304ae 0x188c0aa8609022a 0x85c09440399076 0x72445385e28253) (w 0x4a410b816502d6 0x1f9c12b85fe84d3 0x4a40ad816504d2 0x48c08c85fe84af)) (q (w 0x9ae068826a84d3 0xa6e08f81110ad9 0xa6c2ff81150a61 0x5940ad825704d2) (w 0x13cc34941298252 0x1f9c3c185c484af 0xa7614e85ee84d3 0x1ffa17ac7e70f06))) (q (q (w 0x5543048301880e 0x17fa17ac2f50c46 0x56c0b582690602 0x85c17a816502da) (w 0xc4204813484d3 0x14c09842f58d1a 0x3e414f82a9001a 0x55430480ad05ea)) (q (w 0x7241e586230196 0x85c34686410cba 0x2b407c42a984d2 0x14c4135814a85eb) (w 0x101c2d7426b8bce 0x19742ff865d058e 0x5940ad816b04d6 0x4a609482690552)))) (q (q (q (w 0x1824068815f0bdd 0x9a601f810f029e 0x188c0aa811b0c11 0x994311426984d2) (w 0x1904090811704cb 0x3442f1426984d2 0x46c2ff426b821e 0xfc135814e8553)) (q (w 0x4842b6426b8552 0x45c2ff42a98226 0x5ac13582a90a62 0x4a4134816502b6) (w 0x7743ce4129842e 0x56c2ff42698932 0xfd2132c26502ca 0x56c298426b880e))) (q (q (w 0x99401c81150553 0xaa615486408603 0x1312136c49904d9 0x1712052c0a5014e) (w 0x20da053c16d02d6 0x59414d430d82b6 0xc0201cc0390246 0x15b2091c2650232)) (q (w 0x95c33b429b82ca 0x18240b185d284af 0x3441604301810e 0x5cc0bb827d051e) (w 0x12a20b9c18102fa 0x1fca0bbc4270852 0x384324427d824e 0x17740b385f8851f))))))) (q (q (q (q (q (q (w 0xb0609287fe82cf 0xef205ac09d0169 0xa0a1c3c01f0036 0x3a0cac299032a) (w 0xad4423429980be 0x1ebc38d88330763 0xefe18786ea877b 0xf2605680cd01f5)) (q (w 0x11a213c4850ed9 0xd843174439868a 0xa76053829c8877 0x36221ec1c106c5) (w 0x8dc43540d986c2 0x118c3de84ae887f 0x176c0cb85ce8883 0x94c0e784bc888b))) (q (q (w 0x1bfa227c2d505a6 0x179a228c1110822 0x3bc09844539166 0x118e0b2861288bb) (w 0x187a235c15b0c65 0x6fc04a446f82b6 0xdee419837a812b 0x6c2241c19704c5)) (q (w 0x19c1ab448f803a 0x12961a0836c8927 0x1182254c4090271 0x4342ac4461901e) (w 0xf3e1e7861d0296 0x12ae03680690ab1 0x18540b683cf0bbd 0x18c40b585fb02ca)))) (q (q (q (w 0xcdc28e43cf82b6 0x33c4598558895f 0x18542ef83cf0192 0x5940b686310bf6) (w 0x15621e7c15b02d6 0x16c2064c0cf0192 0x17ec0b485df0956 0xb9a25dc4af0192)) (q (w 0x27c0a6813100f6 0x5a42ef84bb012e 0x1a4c25780c90bf6 0xdf40644097879e) (w 0x57c0b185fb0bbe 0x91a04bc0970c2a 0x2c40408379046e 0x91a064c0ed01de))) (q (q (w 0x8dc08184af855e 0x20409c85a70462 0x12ee35780c90106 0x14c11b87af048d) (w 0xad425744c18c2a 0x1304264c2e1095f 0x6c00a84bb00a6 0x1a4c04f811b0ab2)) (q (w 0x12ee30a85df0bf6 0x14c260c4af05c9 0x32409844cd8c2a 0x4c2064c615099a) (w 0x8dc12384cd8162 0xde203dc4c900f6 0x32403d805308ba 0x17ec2ef86150976))))) (q (q (q (q (w 0x18c40ab815902aa 0x1ee1e78693012e 0x12bc05887ab048d 0x32609887b1012f) (w 0x25c07c807f05c1 0x18543d884af0192 0x18c40ac81550bbe 0x1ec1e786930296)) (q (w 0x3ec2d3808a812f 0x177c3d884c08193 0x91e1e7869302b2 0x58c2ef81210955) (w 0x18c40a781130c2a 0x25e03d8097048e 0x52c08684ab029d 0x57c31885df0c2a))) (q (q (w 0x25c2fd815702d2 0xb9c349407b80f6 0x13fc025409782b6 0x43603581ea8097) (w 0x1902123c6df06a9 0x1fc21aac0e101ba 0x8221bcc00b000e 0x1b0a1e7c2bb0566)) (q (w 0x141c20d445d909a 0x17bc05e86688957 0x12ee4208718895f 0x1402260c8671059) (w 0x87c25043e787ce 0xa2c1c68442843f 0x7a2145c4ff08ca 0xe9c1ac41e983a2)))) (q (q (q (w 0x211a1c6c5690286 0xa404442a38546 0x14bc38243a780de 0x132600b861d1166) (w 0x189a272c1650d11 0x57c0ab860d0422 0x42417282af0be6 0x142411b82e68213)) (q (w 0x1394084c7b10212 0x51c06783c68423 0x189c264811100e2 0x18340b5815b0be6) (w 0x42408386890422 0x189c45b823e820f 0x183445c801702b2 0x175c0b6868902c6))) (q (q (w 0x42084c1070676 0xfc02087e705aa 0x5c29581090e0a 0x18340ac86271172) (w 0x175c0b6868902c6 0x42020c1070676 0x33c0a581110f5a 0x189c45c80170082)) (q (w 0xcec0ac86890c1a 0x41c2eb816d02c6 0x13a413b82bc8023 0x4b400d80fa8083) (w 0x41e014808b0112 0x23a084c0ad0265 0x126c3e3408f8562 0x81c24782048423)))))) (q (q (q (q (w 0x7d42db845c840f 0x12ac2c2423f83da 0x62436142bd83f6 0x13ec1f584c28677) (w 0xfac26243c785a6 0x6fc01d445d85a6 0x6c2247c2e705ca 0x52a0d8c20b0ed2)) (q (w 0x1fc254420b8e6a 0x70400b44a98062 0x56c2ee85f90d22 0x16a255c15902ae) (w 0x117c14344c9806e 0x91e12384a089cb 0x214a1a0c341068d 0x101c3ac4347880e))) (q (q (w 0x4c0e1864a8943 0x91c033843889d3 0x19fc3af833106c2 0x12143418481041a) (w 0x101c08982c70c36 0x9ac1cb8134848f 0x1ec2798407048e 0x1802123c40709fa)) (q (w 0x6da21cc67f080e 0x5640c78157020e 0xdb43858113058e 0x101c1ca839b07ea) (w 0xf7c27d848505fe 0x13cc2038439048e 0x27407f410780f6 0xaec1eb838b0146)))) (q (q (q (w 0xbec17c803307b2 0x44c09a403388be 0x2740ad82c6813b 0x3fc3d7867681ff) (w 0x9e403d84f3080e 0x3fe08382fb09b2 0x9e404e8157058d 0x101c08382fb09b2)) (q (w 0x6da07fc0ff036e 0x2d4135424782ae 0x91c1638113013a 0x1354203810705f6) (w 0x56c33b409d81fe 0xfd408982c705ca 0xa1c04e80330576 0x173433f80ff09aa))) (q (q (w 0x1ec2798407020e 0xbe41df40339146 0x3f41958774813b 0x45409840b581f2) (w 0x18b40ab85f681ff 0xc0c2698876820f 0x5c20680e684f3 0xbfe19284a481cf)) (q (w 0x11e20fdc1db03f5 0xa240d282010836 0x1344031879704e6 0x6d20d2c4f909fe) (w 0x103c21e42018626 0xa8c0d28201054a 0xf8c25f41a58e22 0x403)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1753174),(9,16174940336),(11,14966702233),(17,133606166216734),(18,8966189603542111928454),(25,133055806652573),(28,864793943463911558),(29,1026919682966642856),(32,9039881982802352586920),(34,12953510062),(35,1425454),(36,102265050841119),(37,14966726829),(44,8892199937224012447774),(48,1085492868750647441),(49,15839207605),(61,16242163826),(67,10470162497),(70,1288055334031802390),(71,1121529913448865973),(72,56831271426894235268499945912483201058),(74,9187573055373639557289),(75,133052719054879),(78,8412715214939821908103),(82,133605830647955),(83,10201727041),(85,64383048328715367900954771),(87,34155991790799201516257294),(90,68916926097749931902288020),(91,108203325476538537428312111),(93,6493961058811382947976),(95,1117024663345430617),(97,1085497268072161425),(99,10671538318),(100,4624936612328326437093035213947016),(108,131954281480273),(109,1035914781552861214),(111,999899733261688967),(115,8228031570081175715974),(116,963870386017198219),(127,842259451914379404),(131,126454441640038),(132,8117274542246364078220),(133,105565599457344),(134,8781492448434943303819),(145,864793943396802694),(148,14899667078),(149,133605830910133),(160,102816082534539),(168,87421510402190),(179,1080947483117224001),(183,1094496769671291015),(184,1292558934397468686),(185,74960485190077466081837190),(186,94018043199622),(187,132507124932816),(188,124804368777350),(189,188030850195478),(190,92918531571846),(191,95117554827398),(192,99515601338502),(199,133053390389264),(201,13208332681419566800943),(202,11437526317883373985814),(205,8781442908838773792903),(207,100616656593031),(208,10604478608),(210,1062972120559444143),(212,1026919682631073959),(213,819750800968704134),(214,1035927981531660455),(215,102264782872600),(216,71939572589095693147291782),(217,842269348726972551),(218,8412544060560386654376),(219,133053390454808),(220,15532703509397612847191),(221,7969817691493336531089),(222,990891434361176217),(224,12953444497),(226,136353804386393),(227,1080963428250927248),(228,12886196376),(229,16107307089),(230,10604445761),(233,102815948316811),(236,837756396002205711),(240,9150620975343235571742),(242,9187577548526832779416),(244,1071952930192629902),(245,8781492448434943303822),(248,1067478468093370536),(249,797232252337733780),(252,8781474434036165386382),(253,129757540212911),(256,1099011914909606109),(259,71939572589096243238879400),(260,1026919682631098536),(261,67102098319613411955097654),(263,136903694655641),(264,15503581343),(265,8892357563211104788625),(266,819754099772031030),(267,14899749047),(268,13208337187767973240879),(271,13577312604387119996945),(274,8892141388779454971934),(287,9187320823554715820205),(288,9150548929847785488473),(290,810745250981281823),(291,133053390454815),(292,131953878524016),(293,2312442300355490579888528234397714),(294,10604478616),(299,133053793386560),(302,133603213394067),(303,837769598330101906),(304,1089971177462849682),(305,16624574905800796888285198),(306,12886196380),(308,15168037003),(309,122059884830874),(310,96768768483467),(316,136904500150472),(318,14899699871),(320,11437373169657520209951),(323,1089973376486047912),(325,614090803558139192279955792038),(326,810742502202245148),(327,999917325447733383),(329,133057014612080),(330,136905507004598),(332,5387097863744825712655),(333,702641815480746049),(334,12886147216),(337,106115154436265),(339,864787346394071183),(340,864777999672754310),(350,5050919225623316105066331657068714),(351,1116998822675251352),(352,122060555935883),(354,1080990361923018823),(355,133053390503966),(359,105565599760442),(363,102816284008602),(364,1121529912375025817),(365,31133049948863736691679246),(367,130307363078312),(373,12953395367),(378,6789108968389319221384),(379,8597218688323234226386),(383,131957033410763),(384,12886179984),(387,7121217923957040218143),(389,990887036314665105),(390,864790096045735967),(392,122058072907923),(394,599232499111769452597506064552),(395,8486502191235264069775),(396,8855504605810728960144),(397,995412625906122888),(398,1080981568514555993),(401,133605092892873),(403,1026923531458674856),(409,6494033123002691993736),(412,10671571086),(413,1089973926376087722),(414,1616854395612930118),(415,999886538987913355),(416,923349533773119624),(417,1540287703315832914),(418,1818799),(419,122059348205725),(423,810742502202146832),(424,10470228112),(425,3247018815225808371782),(426,7932964730244871307328),(429,810742502202245272),(430,9187347845151808798750),(431,127004197142558),(433,10604445840),(435,1080950781651853342),(436,8376917447770183825685918350065698),(437,131951865561200),(439,16107839632),(440,6789217056979600720008),(442,8781668103664690380938),(443,716157013214765191),(444,71939498793112199188775054),(445,9187573048773214306472),(446,10671497355),(451,999917878961627271),(454,1062238995113066030127984623630),(457,136905506963638),(462,716157013416091783),(463,16175104176),(465,594259279340598519180884525168),(467,7674638264415126954119),(472,106114617516185),(473,1094492917622554763),(474,8191322753710955905175),(478,124807523197081),(483,134156727574706),(484,7969961800084342595720),(485,12886196368),(486,133605160050823),(487,9187505471138766872729),(488,1026940026482163865),(492,1121521666105114777),(494,136355616858326),(495,1933469),(496,1080969473349263407),(499,15973720219),(503,4464634533977927581752),(511,1085491767493902508),(516,125359158263965),(523,12953510069),(525,16242229475),(526,7121262966551994310710),(527,968361341193633816),(528,200118431744044),(529,133606166577322),(531,16174882992),(533,16712081601),(536,74962293218737005958398120),(537,118208171548814),(539,702645114552533126),(541,131951999197214),(543,136902151053457),(544,74962293209714411527741616),(546,8486322008206566809616),(547,1071983720075436198),(551,8966144543353965183130),(552,968376734893449369),(553,549693438037000790127145959448),(554,132506654736553),(558,1094498969097560242),(560,72544146395566073649102998),(561,131951865233473),(562,74962256325246109491724454),(563,15906660574),(565,136350046027841),(567,100066161860662),(574,133056746307754),(577,31131869222130632009891854),(583,125357279051947),(585,1504246260704862239),(586,16175055023),(592,14899454091),(595,837768498281513075),(596,68915302572585220209516681),(597,131956361527327),(599,7084369463005371957271),(601,106115422847129),(602,15839518923),(605,569517102686570394170880606222),(606,1026919683100868776),(608,589328374297665096689170874510),(612,918828892453724301),(614,815237854552858764),(619,121508249124892),(626,75264561544591568128082092),(628,16174940329),(629,86871082655759),(634,716156463526002742),(648,1508763056686546982),(649,869296444452053046),(650,3514655),(651,13872496542762075086873),(659,3547423),(662,80273610948675),(664,711649014735487006),(670,3547439),(671,136905506881720),(676,1292563332980850710),(677,3547447),(680,1035908187906162790),(685,133604756594787),(687,1080944184179867760),(691,3481935),(692,3514703),(694,702641815480746012),(696,3383639),(697,3449175),(699,3514711),(701,1504383700329660486),(702,1116972981198831736),(706,1121526064889823432),(713,2941263),(714,3481959),(718,102816082608270),(720,16175128798),(723,125359158403281),(724,16309387477),(727,1094496770006950035),(728,10671595662),(731,16712098028),(732,3449191),(735,68916963067816319242567830),(736,12550619275),(737,1974494),(742,1802413),(755,684627416971264024),(756,8412715207792929251482),(762,810742502202212376),(766,14429708435),(769,106115422691473),(782,999886538719502471),(794,132506453745868),(795,1121523865061171353),(796,549700389434255049740580765750),(798,837749804301860922),(800,864771402066083904),(801,8781492448984833540251),(805,16175136976),(806,10671562899),(808,136904768413877),(809,15973761229),(813,16711909557),(814,999899733261762707),(815,136903694680245),(816,16309256373),(817,1949911),(826,133053390700598),(853,1035926881885814886),(856,1116991675178483832),(858,133056343523430),(862,16175136944),(864,183626025746502),(865,1089973926376145066),(866,3383655),(867,16174817453),(872,13872496542763753201752),(873,614091106047893552814687387848),(874,36573843430029008950460454),(876,3088695),(877,1504313883556110423),(878,1094496770007425226),(880,124526480408516941113393232),(881,1094507215367856330),(882,133603213631658),(884,770202401591640094),(886,1094477525801844870),(888,999917328803635350),(889,1504258906229702670),(890,16375980203),(892,136905506832562),(895,999917325447807129),(896,999899733261754510),(899,3514721),(903,14765531309),(904,229),(905,1022432576684834975),(906,819735405792378934),(909,12953444525),(911,15302631624),(912,3394597274163891191830),(915,133606502359210),(916,16644980909),(917,3383631),(919,1504264404861640778),(920,136905507012824),(921,13208413754460270542886),(922,6715331001493094449206),(924,8781492448984833335435),(926,8486340030308973068315),(929,8191327264458348740758),(930,65289669010057027776749704),(932,102816753819802),(935,13208332681418425950255),(936,130857051578507),(937,130857051480203),(939,74962293209726508034818248),(940,122060555919499),(941,16376537308),(942,7084261359569871495198),(944,133603213631642),(945,14765433011),(946,205),(947,1094496770007195795),(952,12550791325),(953,133605092835482),(957,6457072074813548388382),(958,12550791322),(960,779209057533853835),(962,1094477526070509718),(963,1504258906229432337),(964,837768498281513018),(966,1094498969164882074),(967,136905573990569),(968,999917328870269063),(970,134156727935186),(972,508957341333929998),(973,133603213615274),(975,106114684625049),(977,106114214731921),(978,202317723697256),(980,122060555247643),(983,12953493657),(984,12953428113),(987,6789090952341408063623),(996,120956816351372),(997,13208413754460270772294),(1001,136905507045596),(1002,136905507012792),(1003,1094492920508293259),(1004,12550750355),(1006,999899733261787283),(1007,105563585773593),(1009,122060555313227),(1011,999899733261762713),(1013,1085498367919333575),(1014,1085498367919333552),(1015,1103514961828012178),(1019,8781438389294415822982),(1020,1094500068206264470),(1022,1892574),(1024,8966135548799832473746),(1025,133605831139506),(1026,8966135551548611543186),(1033,1071983720074961031),(1034,828762947891486858),(1035,9187564047075276095689),(1036,8781690634858845749382),(1037,16376389843),(1038,183626025746446),(1039,4169432591650293104678),(1041,8929021365024385925136),(1043,16175038637),(1044,999895335215243399),(1046,71939498793112749145948328),(1047,12550799535),(1048,810742502202261534),(1049,124806650757288),(1051,864790096045736000),(1052,7084337941660231131200),(1053,7084391984856363483200),(1055,1094505566838505638),(1056,1035945574924869696),(1057,1071958427885191337),(1058,7969898747490334834823),(1060,130857051840685),(1061,15168037037),(1062,102816753819818),(1063,102265050841113),(1064,15503966383),(1066,999917325447831699),(1069,8929066406522781909138),(1070,102814673133707),(1071,1094492917286953099),(1072,53199082445646305766228104),(1073,106115422920879),(1074,6789199049178161004692),(1076,3394592766715301666838),(1077,136902151110825),(1078,8523413698176957669511),(1079,8892141388778314014750),(1080,7969898747490334834833),(1084,1999089),(1086,999920077649698973),(1087,133606166700233),(1090,124258371362986),(1091,824254950418882710),(1092,102816082665619),(1095,16175087786),(1097,133606300901577),(1098,1504242962169978911),(1102,999886538786594951),(1103,11437247068317056942099),(1104,968367938397724810),(1107,122058341343389),(1109,614090803816416128956676489358),(1110,123617129618052973334986786),(1112,8781690634858845749391),(1113,999886538987937931),(1115,716158662683549838),(1118,1121529912375124149),(1119,1974429),(1122,133055269781590),(1123,16712098012),(1128,14765465781),(1129,16712097965),(1132,16711688373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568178,get4 s2568178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa941a781690be9 0x13fc41681b5045a 0x6941518429082e 0x11602281a50912) (w 0x11c4234845d09f9 0x69628086e504b2 0x39a0dac3c30da1 0x7c2073c3f7081e)) (q (w 0x11410b41f18852 0x85e1358264808b 0xc4212cc7a906b1 0x103436e4289881e) (w 0xa9626584be8547 0x1b4a13ec40f04f9 0xbf404e417782ee 0xad41578006813b))) (q (q (w 0x103c089814a8623 0xcae3ae861e8627 0x1bca193c711064d 0x7221b6c3090a22) (w 0x744103439590d6 0xe6e255862e840f 0x18ca1dfc46b0d29 0xa5c35d432b8656)) (q (w 0x66a1ebc6730d22 0xbd220bc22909fe 0xf441e44439819a 0x10f60e4802f0793) (w 0x7c623b81f108fd 0xd5e1ab85930e65 0x117609281210c81 0x6340c3818b050d)))) (q (q (q (w 0x636207807a830f 0xf640db8157058e 0x91a235c765030e 0x57c0db447187b2) (w 0xcc303818707b2 0x11de3b2846b09e6 0x103c310818708e1 0x1d9423b846b09e6)) (q (w 0xf3c15b81c888d7 0x134c181845f09e2 0x61c0e882870f1e 0xf3e207876508d6) (w 0x103c1638017048d 0x56c4118096848f 0x1394181409782b2 0x13bc15e84d30912))) (q (q (w 0x1d94235818709e2 0x210c2e68286857b 0x196c12384ff057a 0x11c632d8247079e) (w 0x11f4442884305bd 0x13fc12383cf057a 0x932123c47107ca 0x11c42038247041e)) (q (w 0xb3a123c46b081e 0xac415ec07b09e6 0x91c235820f0cbe 0x1d940c38278841f) (w 0xab41e281b684f3 0x65c2bf86750826 0x2314397881f0e56 0xff419883e9076e))))) (q (q (q (q (w 0x1bd427d84ef08fa 0xd84244824708d6 0xac61f484fc855b 0x65c40f801105ee) (w 0x11f419883150cea 0x122435a844b0526 0x106c143884b008e 0x55c07082c6859f)) (q (w 0x22841c281b702fe 0xb7e0eb82f708c2 0x17402f8085031d 0x11440a8264810b) (w 0xdb40c881970cea 0x7bc16f88c5010a 0x139c16781d70076 0x212c1b08047055a))) (q (q (w 0x117c20d86b5050e 0x115c192831f065a 0x11ac0c3844b04f2 0xa4c10782470066) (w 0x63e05e8868810b 0x75e30381650ced 0xcc03d81ef89e6 0xec12382e704f3)) (q (w 0x1ff201dc20f030e 0x91c13c42ad848e 0xff41b0818e859f 0xb3c31b84fd036e) (w 0x214149846b118a 0x19d410782870912 0x159c44a418f860a 0x37414182c70a8e)))) (q (q (q (w 0x5fc1c283bb0172 0x11ac182818f061e 0x61c3b28585048e 0xec23e83370662) (w 0x212c02381970912 0x19d410782870836 0xeda0c7c2ad0d6a 0x12dc03d41b78562)) (q (w 0x152c2dc827f0326 0x231436d856b0aca 0x11c0cb818f036e 0xab420d86b51096) (w 0xa4c123846b0cea 0xa1c244803b08fa 0x9e201dc291041e 0x13c4123803b008a))) (q (q (w 0xaf201dc08508d6 0x91c01d82bb056e 0xee235808509e2 0xbec40b8061010d) (w 0x124424282570b0a 0x91c019803b0856 0x1cc201dc1870eca 0xbf417c803b0c6a)) (q (w 0x1c4438f408588b6 0x11a0c3c085010f 0x9bc419418f8932 0x11a0dbc2a50df2) (w 0x12bc24f83450436 0x168c1d483af063a 0x10bc2cb86c50aee 0x594308420f8612)))))) (q (q (q (q (q (w 0x105410782478d1e 0x22f415082b30726 0x6dc008837306f6 0x1e3c225889308ae) (w 0xec26587310a7e 0x364209420f85fa 0x17da06cc5710afe 0xd0c1d58671017a)) (q (w 0x19440db837301b2 0xff401d8185011e 0x119c1c9408f830e 0x794047837b0556) (w 0xf6c1e983290022 0x122410783c110fe 0xbf401d84cb030e 0xec2db8481010e))) (q (q (w 0xd84348408f880e 0x36619b87d6817b 0x6da0c3c3610d05 0x83e265853f0f1e) (w 0x7940db80950729 0x1064469820f07b2 0x132c1008425081a 0x21c042840f0806)) (q (w 0x21601d808f07c6 0xd0a043c3b10795 0x3ea047c72f0fc6 0x21446341b78052) (w 0x1d8c261403b8076 0x20cc262408589a2 0x12242148085097a 0xec01181e0810b)))) (q (q (q (w 0xf3400841e1858e 0x1af2100c3c10786 0x112c0f0862f044a 0x184043836283c3) (w 0x89424280130862 0xba2009c4990c56 0x42043c7b10982 0x105c181808f0646)) (q (w 0x17340408831069a 0x99401483a7080e 0x1cac2b880870392 0x137400985b50c5e) (w 0x1264315820100de 0x8c316803b0c66 0x13440f084cf098e 0x1b6c1fc4013858e))) (q (q (w 0x45c21e872b0022 0x18bc29885b50712 0x184026834d09be 0x7e404480810656) (w 0xec31984990c56 0x133c26380230c5a 0x101c16384d103c2 0x8e0e4802f04ca)) (q (w 0x2b4040c1170269 0x8c0358531010f 0x99420385cd1062 0x4c16384d10392) (w 0x8a441840138382 0x134400980238446 0x2842618013858e 0x23e163838905ea))))) (q (q (q (q (w 0x210c0098475097d 0xe2408b808f07f2 0xb1c136819b0a62 0x994203802f0932) (w 0x4e0e080230392 0x4e0098023105d 0x4a047c1c10391 0x7041324013830a)) (q (w 0x3fe05680fe8337 0x14c407c80210365 0x7dc37487d9109a 0x50431584a90586) (w 0xcca010c82f0162 0x2224298806f0052 0x50401080231062 0x4e04780130336))) (q (q (w 0xb6a010c44d015d 0x3ea02fc05f043a 0x222047c10104ea 0x132c3c740af8992) (w 0x66e28a838c8283 0xdea0f0c045057d 0x8ac22a41418282 0x83e1b2821e8403)) (q (w 0x123a10ec16d0bc1 0x87e16982d504a6 0x292060c0c1113d 0x5942f742258832) (w 0x35c320422b8bc6 0x12041ef4253819a 0x210424280c284af 0x30e40e83590d22)))) (q (q (q (w 0x131213ac4070601 0x109a13cc6ed0e26 0xf0c3cc86910426 0x95405087f90d12) (w 0x164c0c942138d1a 0x1fe2061c6890186 0x1a3c061825586aa 0x19a426284150832)) (q (w 0x1a5438f82130cba 0xfec19882790076 0x190422e80470712 0x9d4036806900e2) (w 0x103c1fe805d0d1a 0x84e34682548187 0xea12ac4970891 0x8433486950ec2))) (q (q (w 0x1a441f0836500be 0x1a3c2e180218ba6 0x7400f806d04aa 0xe2441c8641008e) (w 0x103c02e80c307ea 0x12e43ad405f8d12 0x8420780c307ea 0x17402f84190d1e)) (q (w 0x1b403a80470006 0x125c41f40218d12 0x117442f821280bf 0x84e20783830f22) (w 0x103c02180c307ed 0xe2406183f484ab 0x103c01082550c82 0x1b418040218426))))))) (q (q (q (q (q (q (w 0x86010845d0226 0x50a061c40d02dd 0x15d4293856704b2 0x2f20b7c3ad0af2) (w 0x159c379803b07ba 0x1f2a109c6890aea 0x18d434881b50ab6 0xf642de85970d2a)) (q (w 0xfcc19883350336 0x1e14109834306e6 0x5bc062813d0cd2 0x1a3c344868d0782) (w 0x21427e413d9082 0x3141b986690376 0x2161e1816f0686 0x1a2404288c70d29))) (q (q (w 0x5c09e88410d1e 0x72431183cb00de 0x7400f805f0186 0x216010805d0036) (w 0x2f419886e307e5 0x15d42b386f306b2 0x21043478689010a 0x7241e5806f002e)) (q (w 0x7c010805f0186 0x994203805d003a 0x45c320401d8042 0x1bb416b401f807e) (w 0x7400f826a80bf 0xe242508640810b 0x992042c01d010a 0x216042813d8042)))) (q (q (q (w 0x2e406288870cd1 0x1f427480bd0976 0x17343308133106e 0xec34a83c3080e) (w 0x1ac320805f015a 0x7c1e581c9002e 0x1742168085027a 0xe940108623003a)) (q (w 0x1c9c2448836803f 0x1e41398203033a 0xe243ca84c51032 0x125c20c87530c82) (w 0x741d2801f0d1e 0x8943fc401f8042 0x1d4c40186410142 0x7434684970832))) (q (q (w 0xc5a035c01f0d12 0x7401f8641013e 0x7c3448383081a 0x94c0e4401d80d6) (w 0x743fc87730086 0x1a34010801f0d12 0x12f404a886a803b 0x7e26583c70f36)) (q (w 0x44c207889d0b61 0x1ae1e183a88043 0xdc203cc15b0c5d 0xdf42b64085853e) (w 0x204c0d388aa812b 0x43c0348148813f 0x107c0b4800e821f 0x215206ec0dd01c2))))) (q (q (q (q (w 0x5c03d413d8822 0x66e46c848e82df 0x18c40ab816f0bf5 0x131c43c416f831a) (w 0x69e20785c2831b 0x6d618483c30759 0x5ba0ddc2c30075 0x103c3184097812e)) (q (w 0x9203dc07b012e 0x103c0e64025892e 0xa3c09e85e6812f 0x3a4087416f9166) (w 0x37c3ee845281d3 0x179c051826a821f 0x29c08780e90042 0x25c0e681130296))) (q (q (w 0x25c0b782dd0456 0xb7405381cd0456 0x28e2038136812f 0x912053c80300f5) (w 0xb9c27d8277046e 0x5bc2f2840705ca 0x3a620680970bde 0x179c01bc0370145)) (q (w 0x842fe85b10226 0x179a074c0e906c6 0xd441be828f0bfa 0x3a620680e9049a) (w 0x8841138863064d 0x75419d410f905e 0x8fc15f416f808a 0x62402282e505ce)))) (q (q (q (w 0x1c44093821e839b 0x5642f0416f82de 0x1b6414041d58c66 0xf0c2e7820389c2) (w 0xf0c1f7421382b2 0x131c0ea821306ce 0xff416884f90486 0x123c14882b903ea)) (q (w 0xb9c36387b10e1e 0x624388801105ca 0x5be0e6816f008a 0xa541c9846d003d) (w 0x5bc38880450b6e 0x123c361401f8856 0x7e388801f008a 0x9bc0f2418989aa))) (q (q (w 0xb420c4c189003e 0x62638881890336 0x7e0c4865b003d 0x1d2427d846907cd) (w 0xafc13b8063109a 0x12cc00f804505ca 0x131403d401f82de 0x5be268807a80c7)) (q (w 0x179a0c4c0970bdd 0xc34011419b82d2 0xde2011c2230452 0x73627f82290446) (w 0x1ea0eac38300f5 0x12fc03d41e5849e 0x84e261807a83eb 0x1ea10fc41900f5)))))) (q (q (q (q (q (w 0x12c4130422b8dda 0x9161c0807a847f 0x1ea127c4b10715 0x96c03d42538712) (w 0x966258841a84ab 0x1ea12dc78d00f5 0x16a403d42618fa6 0x9ce2d7807a84df)) (q (w 0x1ea13ac80500f5 0x12c442d425d84ba 0x9e6258872884ef 0x1ea13fc3cd00f5) (w 0x200403d42878faa 0xa563fc807a8527 0x1ea095c12b00f5 0x1d9c03d429f8846))) (q (q (w 0xa963ca807a8543 0xb1a155c3b300f5 0x29403d42ad8962 0xa8e151807a814b) (w 0x1ea158c44f00f5 0x12c43f742b391a6 0x6960d2807a856f 0x1ea15ec76100f5)) (q (w 0x198403d41418282 0xce2588032857f 0x1ea06cc0d900f5 0x7403d4225844a) (w 0x17e02f807a803b 0x1ea061c0c300f5 0xb6403d4025804a 0xb1e093877c80f7)))) (q (q (q (w 0xc03981dd0361 0x15240a140738932 0x77627a820a8363 0x82e2f5815f09ad) (w 0xb3e3d8851305c9 0x82c16781630b9d 0x82e26b81650cd2 0x524041804d09e9)) (q (w 0xb462e685128293 0x82c237866905ca 0x1cd4084871485af 0x53403e806900da) (w 0x1f430e873480fb 0x13ec0df804080fb 0x4b427a81b701f2 0x20c0a4804d0e6a))) (q (q (w 0x10603e82cf0112 0x104034806d03b9 0xc2c0de82148083 0x1f6014802f0e6a) (w 0x51c0e680bb09e9 0x85205dc071037a 0x42633781cd0666 0x105c08488d106e1)) (q (w 0x1c405d8735028a 0xb5c03e8041002e 0x19a2020c66f0416 0x1043028165059e) (w 0xb9c468841c8083 0x5ac334407d85ca 0x1042f5820b00fa 0x5a416885ea8083))))) (q (q (q (q (w 0x1042e7820b05ca 0x1f40b6866880fb 0xc02020c0410b9e 0x12443f682350466) (w 0x62c38f8407091a 0x185a03ec48d09fa 0x1a5205dc69502ca 0x5543074109843a)) (q (w 0xc4045412d8c56 0x51611e80610606 0x51e004805b0802 0xbe424583490881) (w 0x9320a4c23d0856 0x6840a4812d028e 0x51e203826500fa 0x53618880290205))) (q (q (w 0x5a615782b50015 0x534298818b85c2 0x2ba0a6c3990742 0x18418181450062) (w 0x4b40a3824d029a 0x1f40d08149047a 0x5542b6403184ca 0xc6c00d8860815f)) (q (w 0x16c0578029028a 0x1f4018824d0316 0x684096823d0292 0x3a018c14704ca) (w 0x101c018405b82b2 0x2be1d888308063 0x4b602282eb0355 0x4f4459828f0c81)))) (q (q (q (w 0x5ac3ef41458822 0x52620381478312 0x57c00f84f30c0d 0xa3c2fe856c829b) (w 0x9341be840f029a 0x5360af8149080e 0x534074801f035d 0x52620383510292)) (q (w 0x5361a781630519 0x5320c5c2e50601 0xad415c82af04f2 0x5360a483010316) (w 0x6c20781270295 0x190441d885c8317 0xe441a1418b8316 0x6ae2b8836106d2))) (q (q (w 0x29c05280a10529 0xe3c1a140a184ea 0x9c404d823e814b 0x190204dc2d3026a) (w 0xac07c41b78536 0x3e610880468057 0x17b202dc05b0a61 0xb920e6c62102ae)) (q (w 0x4c20eec13101de 0x46c38883d100a2 0xc07280eb01e2 0x3cc1724051808a) (w 0x3c6022800301ca 0x3c4081878102d1 0x144022800301ca 0x13c05140f18e22)))))))) (q (q (q (q (q (q (q (w 0x28e0ea826a809f 0x39a01ec03d03b9 0xcba073c003025e 0x4dc204836f076a) (w 0x1e8c076803d01ce 0x2c11380170386 0x1c4407782e10162 0x3c402880eb009e)) (q (w 0x46c022800301ca 0xb943638168807b 0x11400180e5007a 0x1c4418140038e22) (w 0x13e38883d0807b 0x2a006c7110019 0x1c44003400b8e22 0x14638885a6800f))) (q (q (w 0xf62072c7110811 0x1c4425e40e78e22 0x3b6388882c81d7 0xa52078c7110b7d) (w 0x1c4410440f38e22 0x4be38885e88207 0x1d5a0eec7110561 0x1c4403042098e22)) (q (w 0x32638880c880c3 0x2d2105c71106f1 0x1c440d440b58e22 0x84638883108353) (w 0xe7a0a0c7110281 0x1c441e442158e22 0x5a63888168843b 0x2ba050c7110141)))) (q (q (q (w 0x5ea057c71b0f5e 0x2020bdc697018a 0x554305408181ca 0x69c3124227917e) (w 0x1fac0bb41a7844e 0xbcc176874e82ef 0x8d60ad8624844f 0x1b0211ec68704fa)) (q (w 0x9d62cb82718ad2 0x125c113c699044e 0x1b0213cc2ef05da 0x9e434d427d8ace) (w 0x198c00f4279834e 0x8f611e865704f2 0xbb4050821f044d 0x1a6c32b827b05de))) (q (q (w 0x19e4279823d034e 0xbb40354227847a 0x15d2035c69705e2 0x1a74035827984fa) (w 0xbbc17682270076 0x1ae11e81a70d36 0xec34e82750f95 0x1a6417982ef05da)) (q (w 0x1aa113c1a70d36 0x182a11ec40d068a 0x9c213ac40702ca 0x69c34d82ef05da) (w 0x14b408f805e84e3 0x5ec312807300ea 0x1741ac85650ae6 0x1ac13d82ef0b3a))))) (q (q (q (q (w 0x10d40c8823d044e 0xbb417982710b2e 0x3429640758d32 0x83c2ea81b30452) (w 0x9d424082050cb6 0x9a424c81db1092 0x1a1c03a825903f6 0x10d434e8191021e)) (q (w 0x9c42cb85ab0f96 0xbcc1768699044e 0x1d603581a70d36 0x3e4312827902f5) (w 0x69c34d82ef05da 0x198c035807503ee 0x1ae03580750936 0x52a03ac40f0581))) (q (q (w 0x1ac33580e30822 0x1742d840e38226 0x15d42b3835901f3 0xbc417782ed0752) (w 0xc4a087c0e30d2e 0xf142f8811f81a2 0x1a5c035866b021e 0x59434340e381c6)) (q (w 0x182c035866b008a 0x114343823501c6 0x12b2035c06b0cd6 0x22b42cf40e380c2) (w 0xdfc055410f8842 0x5960c182068157 0x5920bdc16f0549 0x682025c4ff0096)))) (q (q (q (w 0x1e43484165881e 0x184c0aa862e80f3 0x69e08b81210307 0x60e0c1825304d6) (w 0x69c326826b06d5 0xb4a0c1c18304a6 0x69c12e41b38456 0xa4417283d683b7)) (q (w 0x90c12a86730406 0x1aec207862f0d4a 0x60c206803b017e 0xf5a0fdc1db098e) (w 0x138402385f9077a 0x16542da81930a2e 0x3140da85750ae2 0x80e20a86bb04f6))) (q (q (w 0x19cc022815b0d21 0x18c10f86b30406 0x1a9412984c703f6 0xec05f840f0c5e) (w 0x7ee0c1840d03b6 0x165414084db085d 0x6d42bc85750a96 0xb1433980c50406)) (q (w 0x90c12a84150d66 0x7ec10981f5054a 0x76c01d86bb017e 0x103420786a50c5e) (w 0x140205fc2530306 0x2a40d383fb08e6 0x2a4207839a8153 0x69c16981a705aa)))))) (q (q (q (q (q (w 0x2054c0bf0492 0x1ac048400180d6 0x1ae03581aa8123 0x7a2001c0090005) (w 0x104414740098932 0xe601c8122817f 0x27a091c04502e5 0xa41a0409f8936)) (q (w 0x3e0cd800e82e7 0x1ebc38d83b1069d 0x66e10f82928307 0x69e33b815b0c41) (w 0x3920d5c83303e1 0x8841e541db87aa 0xc1c05741e98446 0xec4173822d03d2))) (q (q (w 0x35c014808e815f 0x1260248620811f 0x524019811d0135 0x26e022824d081a) (w 0x93420382bf03c1 0x5e204dc09b03d3 0x229c1fd80a10086 0x103408985b10042)) (q (w 0x10e2fe81d5008a 0xd4405f85fd0129 0x26c021809b02be 0x25646881e08087) (w 0x10e021814905ca 0xb941b187b106b9 0x1ec446c835a8137 0x44416a4149887e)))) (q (q (q (w 0x23643d881030f12 0x6ec021843f0292 0xcfc06e41038086 0x3a06ec40d029e) (w 0x3740898021006e 0x26c0818351027a 0x3e07481570086 0x3dc1c340218f46)) (q (w 0x1034029817f0272 0x1e2427980a0806f 0x84021c0451066 0x26e00782e1055e) (w 0x27419980e5006d 0xde206817f0052 0x39407a86f10115 0xc08d81370262))) (q (q (w 0x103404d8053006e 0x21c201bc2e1001e 0x334056808107aa 0x3c301800f006e) (w 0x20606b87b6806f 0x1f22045c603001d 0x3f403f804f0816 0x1fe05880cd0872)) (q (w 0x13407e81db0271 0x20403f81810006 0x22c02182af0162 0xdc1188021001e) (w 0xa340aa88308043 0x3c01087a30f62 0x3a010c00f0f5e 0xac00340378f5e))))) (q (q (q (q (w 0x16a015c0d70422 0x68400780cd0006 0x45c02d40038042 0xf2021c1a10236) (w 0x3ec01680190e86 0x35c0158057009e 0x103409a81390086 0xdc01081a1001e)) (q (w 0xf5406b88448033 0x16c0f981688057 0xc841dc838505ce 0xc02180b501f6) (w 0x39420283d50056 0x840d0800f081a 0x5641a740038032 0x6611c823300b2))) (q (q (w 0x2e003800b00b5 0x6403e82e1056a 0x3c00180ad006e 0xf7a001c0210342) (w 0xb9417382b50632 0x840d080af0006 0x30c03b4003801e 0x1bfc219803f0932)) (q (w 0xc331800f081a 0x1e7c15a88648033 0xb92010c099001a 0x10cc01f80770422) (w 0xae387840d0dfe 0xfac0a6840b01e1 0x34c20686ff0056 0xae00c800f0006)))) (q (q (q (w 0xb638d83b1094d 0x1ebc00c802b058e 0x29a00cc00f0006 0x5e431e825f09e6) (w 0x2fc30187b10042 0x34c02287af0032 0xc37f8433007e 0xc02001c00f081a)) (q (w 0x38403680030626 0x1a3c0b685da801f 0x1034007814e8033 0x5cc027400f81c2) (w 0xc15181c90796 0x86061827f001e 0x8407283d50391 0x3c001826504fe))) (q (q (w 0x99404e80e48043 0x3c001840d0392 0x103408e80328057 0x3c00182650042) (w 0xac0278055026e 0x3c0e483cb04ca 0xc3c3a240218006 0x154029803d000e)) (q (w 0xac1c380828057 0x23c07d81010166 0xf2c06b80290042 0xc20681c904ca) (w 0xc0e44021801e 0x3c00183ca8057 0xdc01481c8806f 0x13f201bc00f0006))))))) (q (q (q (q (q (q (w 0x27401e80438696 0xdc06b80fb0166 0x103401082650392 0xf4202800f0006) (w 0x3ec059840d013a 0x9940e4803701ae 0x10a01bc003001e 0xdc010804f00a2)) (q (w 0x3e001800f0392 0x10341c28117042d 0x6da010c00304ca 0x54c31040378226) (w 0xcc05140438c0e 0x103401581470226 0xaac01b402b8006 0x3c00185fd01e6))) (q (q (w 0x7ba015c02b01a6 0xc206802b0066 0x13cc021810a8057 0x36415440378066) (w 0xac01b82650042 0x860078003081a 0x14c07f81d30551 0x9940e48021001e)) (q (w 0x82015c0030796 0xc132811905aa 0x10e01081df0042 0xbc21c81bf0191) (w 0x2b42668133001a 0x10c1548115019a 0x9940e48021001e 0x10e01580030796)))) (q (q (q (w 0xf400682510155 0x3340568871005e 0xaa4027821d022a 0xac021804d00aa) (w 0xc0e482650796 0x52a015c021001e 0x10340a380d30072 0x84015800f0006)) (q (w 0xa740b58144801f 0xac00784510312 0xe001800f8042 0xea010c48704c1) (w 0x7c0e6402b803e 0x103420781c909e6 0xe620781c8805f 0x10e17284070129))) (q (q (w 0xbc20781e90391 0xae20680390056 0x103c0d3877104c9 0xbe015801709e6) (w 0xe600381a91031 0xe2005c00d0015 0xb2006c40d09fe 0xac00b802f0f5e)) (q (w 0xb6206802f003e 0x772017c16f10f1 0x21b201cc02d030a 0xa7c0ba809f045e) (w 0x5ec13483ed04a6 0xac00b802d043e 0x32026c03b02ca 0x5c016821f1096))))) (q (q (q (q (w 0x105c012400d8056 0x5c016840d033a 0x1340b2800d0056 0x13620382be804b) (w 0x360068025005a 0x103410f82010515 0xac00b819d005a 0x11641434025801a)) (q (w 0xb400680250576 0x206c109400d8056 0x9601681e502de 0x3ac0d583ed00c5) (w 0x13e01684ff1066 0x74424484b508f5 0x5c27f8025009e 0x5d410240258056))) (q (q (w 0x5c27f822904da 0x66406583cb0056 0x5c0128887033e 0xf2a012c40f0056) (w 0x12c00b4051881e 0x103c132404b8056 0xb4027804d00a7 0x3600680250096)) (q (w 0x5f40298407010d 0x34114841704da 0x36015801700a2 0x88c03786430365) (w 0x13fc0e7810d03d6 0x960158017005a 0x20dc39c841700bd 0x4c27f815b0046)))) (q (q (q (w 0x47401c83cb004a 0x5c006802d04ca 0x13a006c40f0056 0x5c3d7871b0762) (w 0x1684006c00d0056 0x5e00685c28027 0x66a011c00d0ff9 0x87c12d8245044a)) (q (w 0x341a24025801a 0xb600684948057 0x11a01cc48502ed 0x9bc030402b8056) (w 0x20dc025c48509d2 0x1362038827057e 0x168c2d2806b0371 0x95c24e404f8786))) (q (q (w 0x1a4405e844d009e 0x99431f8037009a 0x4ec1e580230d1e 0xc008815b0d2a) (w 0xb40234051801a 0x240fc820a805b 0xffc0f682148013 0x12640044053911e)) (q (w 0x1560c185c48013 0x3409d80330091 0x8b4076405789e6 0x1c6c3d783b10016) (w 0x70c17f80888017 0x110c232812f0052 0x3422388191162 0xb2c166826280b3)))))) (q (q (q (q (q (w 0xc00880c5027e 0x50c164817080b7 0x18e033805f8362 0xf4223819100b6) (w 0x10406280250ca6 0x87c02380030022 0x21440228057092e 0x1c0964025801a)) (q (w 0x101c15f85cd0f46 0xf610f849700b2 0x8941ba83f10335 0xc01d803d0ea2) (w 0x7340ac85d1008a 0x87c24b813b0092 0x87c029802500ae 0x5642e881c100ae))) (q (q (w 0x70402a4025804a 0x1aaa01ec15702b2 0xc2c0de80558f46 0x1114083873d080e) (w 0xf4023805b0906 0x314012813b02b2 0x11402080030022 0xb34165813f020a)) (q (w 0x1114275805e80af 0x4406280250276 0x15c02280410006 0x16e0ac803d008e) (w 0x101c15f85cd00a9 0x9409d81070c22 0x1540cb806280ab 0x44062815500b6)))) (q (q (q (w 0x15c02280410006 0x156279803d008e 0x159c249803d008d 0x61c0da83090aea) (w 0xec34280250d02 0x199c0018011018a 0x92a01ec055008a 0xa0c0f1809304ce)) (q (w 0x7f40468195050a 0x14f4293854b03fe 0x65c0ec81b50af2 0x2c0628033008e) (w 0xc0088049039a 0x18ec33e813b0922 0x11433380250d02 0xf402a803b0d0a))) (q (q (w 0x96156800b801a 0x187401ec37d0abd 0x12600681cb06c2 0xfd202ac00d0295) (w 0x3431c4057801a 0x17e006827280b7 0x1872031c00d1051 0x3443e4067801a)) (q (w 0x1be00682a080d7 0x37a03bc00d1165 0x34094407f801a 0x20e00687e68103) (w 0x1f72043c00d04d5 0x343ac4089801a 0x23600681a48117 0x1c02019c00d0065))))) (q (q (q (q (w 0x34453408f801a 0x25600683468127 0x6b2006c00d006d 0x1c4023403783ee) (w 0x2663fb804680e3 0x71a031c063008d 0x7dc029409b83ee 0x2763bd804680a7)) (q (w 0x11a04fc1c1008d 0xa9c023407380e6 0x2600480468143 0x43a023c0030021) (w 0x65c10c86d5067a 0x79c1ef81a1013e 0x13c3d284a30902 0x18a430c80db0876))) (q (q (w 0x18bc22680470786 0x2c012862d0c66 0x121401884fc8017 0x2e01d800b004b) (w 0x157a018c04306a1 0x1934033857d016e 0x124370409f86fa 0x15f42af82410d8a)) (q (w 0x1ebc03387a3013e 0x1263d8837d0c9a 0x15c05c83fd0e41 0x15e129812100aa) (w 0xff411b82bf000d 0x2e400a872110c2 0x15c21b806d018e 0x10c1b5830906c2)))) (q (q (q (w 0x1e3d8837d008e 0x13cc019884f035d 0xc02481c5000e 0x15f2003c00b008e) (w 0x5614c855f06ae 0xb9c02e820d05b5 0x5406780c70093 0x19340cb80470612)) (q (w 0x4940248338802b 0x72c0188047002a 0x1e015800b000e 0xdf432680670aa1) (w 0x57c0218610802b 0x3bc09a40318bee 0x44c1728313080e 0x542ed81630c22))) (q (q (w 0x5c00580070062 0x11402080230076 0x11c0528090800f 0x1cac2b887070826) (w 0x113427185b50b7a 0x2c1e180468017 0x186431782ad0876 0x144195862d0c66)) (q (w 0xab2005c27b000e 0x38a00ac00700a2 0x12441e5802f10de 0x54242826f090a) (w 0x2e00380510016 0x13cc003803303ad 0x51c06781b6802b 0x742d88057018e))))))))) (q (q (q (q (q (q (w 0x1c05e88410786 0x262018c0470006 0x25c031864d0142 0x54018800702d6) (w 0x63c005827b00e6 0x2ec03885b08063 0x2c00380310212 0x304000855c8063)) (q (w 0xcf42a585690af6 0xd403285990b2e 0x65c40f836d0e66 0x1a4405e8841089a) (w 0x1c33b863f0d1e 0x65c18486d48003 0xf0c14b8033889a 0x17c1ce8550806b))) (q (q (w 0x91c203811300ea 0xe8a021c0070032 0x1774203811300ea 0x10c01a80a908c6) (w 0x2c0b6816b012e 0xc400180470002 0xe742be4001802a 0x22dc203811300ea)) (q (w 0x5ac16d809700ba 0x86c02381090176 0x1a5435d86b706c2 0x2c00380310002) (w 0x9a016c02d0003 0x82401b845d065a 0x8ec0a8864b0072 0x74137821500c2)))) (q (q (q (w 0x1e1c0da85d30172 0x64c2cb85690aee 0x9ec003868f0d2a 0x124424280150016) (w 0x40168053082a 0x634270401d808e 0x11c0c986c50b6a 0xf0c04b8043052e)) (q (w 0x14c20a804702d6 0x401680150016 0x12c358400b803a 0x1f40058109005e) (w 0x600380150002 0x2e159807b0281 0x2c073840b0041 0x8c01d80008017))) (q (q (w 0xe5c056824e8003 0x562038087026a 0x214002809d0011 0x402080d50052) (w 0x128c006804e8013 0x10ec04080090436 0x11c0e482650796 0x188c30c80010082)) (q (w 0x144319862d089a 0x341af4009800e 0x240038051000e 0x22403b81228013) (w 0xfc1448122801b 0x1c0a38083011e 0x104004807f001a 0x47c14e401d8002))))) (q (q (q (q (w 0x402080070602 0x17e2004c01d0012 0x1a4309808f02ba 0x2a403f855f001a) (w 0x5841898612801b 0x340b385dd01a2 0x14400486910c5e 0xec0008041000e)) (q (w 0x1e1618001802e 0x2004c11d0001 0xb54000400d824e 0x861698000803b) (w 0x2003c00700b5 0x1ac000402784ee 0xb609580008053 0x2017c06f0001))) (q (q (w 0x23400040318b82 0xde4248000806b 0x201cc2bd0001 0x24c000401f803e) (w 0xfe0c580008077 0x7a000c0950001 0x2413240438006 0x99400a81c88093)) (q (w 0xc00f80490006 0x760ba801c802b 0xce2024c0e106ed 0x193400e404b80d2) (w 0xec18081470096 0x5402a83390036 0x76018801c8037 0x6e00a800d0035)))) (q (q (q (w 0x7c00e85fd0029 0x26c11f401d8036 0x114010802705c6 0x7401580050092) (w 0x13e2013c01b002a 0x1142428021056e 0x74002801b004e 0x54006801b003e)) (q (w 0x51a00ac035000b 0xce200dc1c90076 0xe200ec03f08ba 0x10c00d401f801a) (w 0x6c002800a8037 0xbc0d182a88017 0x24203808b00b2 0x2c1e580030036))) (q (q (w 0x125c002821f04ca 0xdc01688370026 0x26002821f092e 0xcc405e884106a5) (w 0xa4000804d06e6 0xf0c1e58003080e 0x99400583bf008e 0x60ad8009000a)) (q (w 0x18b419583c30065 0x9403c800106be 0x994015800b077e 0x540238041000a) (w 0x2a4033803c8003 0x1741b082da8007 0x12c19c8551000e 0x6c32680670056)))))) (q (q (w 0x7410d800d0022 0x19c326800f0006 0x8c000801b0056 0x72c07c82da8007) (w 0xc00c83e10602 0x401580470082 0x400f80170046 0x43000a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h39 h48 h55 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2568178 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1156,(R u126 (R u109 Z2361 109) 126),Z3942⟩,⟨(R Z400 u80 80),(R (R Z1364 u31 31) u59 59),Z2753,Z4059⟩,⟨(R Z616 u80 80),(R u98 Z1742 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z616 u80 80)⟩,⟨(R u82 Z903 82),(R u109 Z2096 109),Z3760,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1210,(R u34 (R u18 Z2560 18) 34),Z3965⟩,⟨(R u65 Z446 65),Z1424,(R (R Z2883 u55 55) u64 64),Z4117⟩,⟨(R u109 Z657 109),(R u98 Z1829 98),Z3463,(R u109 Z657 109)⟩,⟨Z952,(R u98 Z2161 98),Z3823,Z952⟩⟩,⟨⟨(R u65 Z232 65),Z1231,(R Z2641 u123 123),Z3988⟩,⟨Z528,Z1446,(R (R Z2960 u123 123) u125 125),Z528⟩,⟨Z735,(R u98 Z1932 98),Z3572,Z735⟩,⟨(R u82 Z1008 82),Z2223,Z3875,(R u82 Z1008 82)⟩⟩,⟨⟨Z314,Z1285,Z2696,Z4030⟩,⟨Z556,(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R Z3094 u59 59) u64 64),Z556⟩,⟨(R u16 Z791 16),(R u48 (R u39 Z2019 39) 48),Z3670,(R u16 Z791 16)⟩,⟨Z1070,(R Z2275 u112 112),Z3916,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1180 u95 95),(R u126 Z2374 126),Z3946⟩,⟨(R Z404 u80 80),(R (R Z1389 u95 95) u123 123),(R u126 (R u117 Z2788 117) 126),Z4068⟩,⟨Z630,(R u39 Z1763 39),Z3324,Z630⟩,⟨(R u82 Z910 82),(R u109 Z2109 109),Z3765,(R u82 Z910 82)⟩⟩,⟨⟨Z172,Z1214,(R u98 (R u82 Z2586 82) 98),Z3973⟩,⟨(R u65 Z452 65),Z1428,(R Z2906 u128 128),Z4122⟩,⟨(R u109 Z663 109),(R u98 Z1839 98),Z3488,(R u109 Z663 109)⟩,⟨Z963,(R (R Z2191 u47 47) u59 59),Z3830,Z963⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R Z2646 u123 123),Z4006⟩,⟨Z539,(R u61 Z1465 61),(R Z2990 u62 62),Z539⟩,⟨(R Z772 u80 80),(R u98 Z1942 98),Z3578,(R Z772 u80 80)⟩,⟨Z1023,(R u48 Z2235 48),Z3897,Z1023⟩⟩,⟨⟨Z328,(R u18 Z1303 18),(R u117 Z2730 117),Z4035⟩,⟨Z562,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3113,Z562⟩,⟨(R u48 (R u16 Z795 16) 48),Z2053,Z3686,(R u48 (R u16 Z795 16) 48)⟩,⟨(R u18 Z1094 18),(R u109 Z2307 109),Z3922,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1185,(R u127 Z2427 127),Z3955⟩,⟨(R u1 Z421 1),Z1394,(R u127 (R u117 Z2834 117) 127),Z4075⟩,⟨Z647,Z1782,Z3333,Z647⟩,⟨Z917,(R u34 Z2125 34),Z3784,Z917⟩⟩,⟨⟨Z185,Z1222,(R (R Z2616 u55 55) u59 59),Z3978⟩,⟨Z497,Z1433,Z2912,Z4150⟩,⟨(R (R Z718 u80 80) u94 94),Z1852,Z3527,(R (R Z718 u80 80) u94 94)⟩,⟨Z967,Z2198,Z3849,Z967⟩⟩,⟨⟨Z282,Z1267,Z2670,Z4017⟩,⟨Z544,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u126 Z2998 126),Z544⟩,⟨(R Z776 u95 95),(R u98 Z1950 98),Z3613,(R Z776 u95 95)⟩,⟨(R u117 Z1053 117),Z2253,Z3902,(R u117 Z1053 117)⟩⟩,⟨⟨Z334,(R u82 Z1322 82),(R u117 Z2739 117),Z4044⟩,⟨Z595,(R u34 (R u1 Z1668 1) 34),(R (R Z3122 u123 123) u128 128),Z595⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2062 u103 103) u112 112),Z3716,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),(R u109 Z2320 109),Z3926,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1190,(R u117 Z2525 117),Z3961⟩,⟨(R u65 Z437 65),Z1403,(R u127 (R u117 Z2847 117) 127),Z4091⟩,⟨Z652,Z1799,Z3403,Z652⟩,⟨Z948,(R u98 Z2154 98),Z3792,Z948⟩⟩,⟨⟨(R u65 Z225 65),Z1226,Z2626,Z3984⟩,⟨Z512,Z1439,Z2946,Z4162⟩,⟨(R (R Z723 u80 80) u94 94),Z1905,Z3540,(R (R Z723 u80 80) u94 94)⟩,⟨(R u82 Z998 82),Z2218,Z3861,(R u82 Z998 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1274,Z2682,Z4023⟩,⟨Z548,Z1503,Z3015,Z548⟩,⟨(R u48 (R u16 Z786 16) 48),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3635,(R u48 (R u16 Z786 16) 48)⟩,⟨Z1063,Z2265,Z3911,Z1063⟩⟩,⟨⟨(R Z352 u103 103),(R u82 Z1334 82),(R (R u117 Z2748 117) u125 125),Z4051⟩,⟨(R Z612 u80 80),(R u98 Z1735 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z612 u80 80)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2089 u45 45),Z3724,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u109 Z2327 109) u125 125),Z3936,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1167,(R u126 (R u109 Z2363 109) 126),Z3943⟩,⟨(R Z401 u80 80),(R (R Z1366 u31 31) u59 59),(R (R Z2778 u53 53) u62 62),Z4061⟩,⟨(R Z617 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3317,(R Z617 u80 80)⟩,⟨(R u82 Z906 82),(R u109 Z2102 109),Z3761,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1211,(R u34 (R u18 Z2561 18) 34),Z3966⟩,⟨(R u65 Z447 65),Z1425,(R (R Z2884 u55 55) u64 64),Z4118⟩,⟨Z658,(R u98 Z1836 98),Z3464,Z658⟩,⟨Z953,(R u98 Z2163 98),Z3826,Z953⟩⟩,⟨⟨(R u65 Z233 65),Z1235,(R Z2642 u123 123),Z3991⟩,⟨Z529,Z1447,(R (R Z2961 u123 123) u125 125),Z529⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1936 98),Z3574,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),(R u48 Z2229 48),Z3881,(R u82 Z1009 82)⟩⟩,⟨⟨(R u39 Z316 39),Z1286,Z2697,Z4031⟩,⟨Z557,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z3096 u59 59) u64 64),Z557⟩,⟨(R u48 (R u16 Z792 16) 48),(R u48 (R u39 Z2020 39) 48),Z3680,(R u48 (R u16 Z792 16) 48)⟩,⟨(R u18 Z1077 18),(R u109 Z2303 109),Z3918,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1181 u95 95),(R u126 Z2375 126),Z3947⟩,⟨(R Z405 u80 80),(R (R Z1390 u95 95) u123 123),(R u126 Z2793 126),Z4071⟩,⟨Z632,(R u39 Z1765 39),Z3325,Z632⟩,⟨(R u82 Z912 82),(R Z2114 u97 97),Z3771,(R u82 Z912 82)⟩⟩,⟨⟨Z175,Z1215,(R u98 (R u82 Z2587 82) 98),Z3974⟩,⟨Z455,Z1429,(R Z2907 u128 128),Z4142⟩,⟨(R u109 Z664 109),(R u98 Z1840 98),Z3493,(R u109 Z664 109)⟩,⟨Z964,(R (R Z2193 u47 47) u59 59),Z3831,Z964⟩⟩,⟨⟨Z247,Z1260,Z2647,Z4010⟩,⟨Z541,(R u61 Z1466 61),(R u126 Z2992 126),Z541⟩,⟨(R (R Z773 u80 80) u95 95),(R u98 Z1943 98),Z3579,(R (R Z773 u80 80) u95 95)⟩,⟨Z1025,Z2239,Z3899,Z1025⟩⟩,⟨⟨Z329,(R u18 Z1306 18),(R u117 Z2732 117),Z4036⟩,⟨Z564,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z3118 u123 123) u128 128),Z564⟩,⟨(R u48 (R u16 Z796 16) 48),Z2056,Z3688,(R u48 (R u16 Z796 16) 48)⟩,⟨Z1100,(R u109 Z2309 109),Z3923,Z1100⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1186,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3957⟩,⟨(R u1 Z423 1),Z1398,(R u127 Z2837 127),Z4076⟩,⟨(R u109 Z648 109),Z1792,Z3335,(R u109 Z648 109)⟩,⟨Z922,(R u98 Z2145 98),Z3787,Z922⟩⟩,⟨⟨Z187,Z1223,(R (R Z2619 u55 55) u59 59),Z3979⟩,⟨Z498,Z1436,(R u61 Z2917 61),Z4154⟩,⟨(R Z719 u80 80),(R (R Z1877 u45 45) u53 53),Z3536,(R Z719 u80 80)⟩,⟨Z970,Z2205,Z3854,Z970⟩⟩,⟨⟨Z287,Z1268,Z2679,Z4018⟩,⟨Z545,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u126 Z3003 126),Z545⟩,⟨(R u16 Z780 16),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3614,(R u16 Z780 16)⟩,⟨Z1057,Z2257,Z3903,Z1057⟩⟩,⟨⟨Z340,(R u82 Z1323 82),(R u117 Z2742 117),Z4046⟩,⟨Z599,(R u34 (R u1 Z1669 1) 34),(R u63 (R u61 Z3137 61) 63),Z599⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,Z3719,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1114 82),(R (R u109 Z2323 109) u125 125),Z3929,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1191,(R Z2538 u97 97),Z3962⟩,⟨(R u65 Z440 65),Z1404,(R u127 Z2850 127),Z4095⟩,⟨(R u109 Z653 109),(R u98 Z1826 98),Z3422,(R u109 Z653 109)⟩,⟨Z949,(R u98 Z2157 98),Z3800,Z949⟩⟩,⟨⟨(R u65 Z226 65),Z1227,Z2627,Z3985⟩,⟨Z516,Z1440,Z2947,Z4163⟩,⟨Z724,(R u34 Z1910 34),Z3542,Z724⟩,⟨(R u82 Z999 82),(R Z2219 u123 123),Z3862,(R u82 Z999 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1277,Z2690,Z4026⟩,⟨Z550,Z1508,Z3086,Z550⟩,⟨(R u48 (R u16 Z787 16) 48),Z2011,Z3639,(R u48 (R u16 Z787 16) 48)⟩,⟨(R u117 Z1064 117),Z2269,Z3912,(R u117 Z1064 117)⟩⟩,⟨⟨Z382,Z1341,(R (R u117 Z2750 117) u125 125),Z4054⟩,⟨(R Z613 u80 80),(R u98 Z1736 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z613 u80 80)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2091 109),Z3745,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R u109 Z2328 109) u125 125),Z3937,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1177 u95 95),(R u109 Z2364 109),Z3944⟩,⟨Z402,(R (R Z1367 u31 31) u59 59),(R u126 (R u117 Z2781 117) 126),Z4063⟩,⟨Z618,Z1746,Z3318,Z618⟩,⟨(R u82 Z907 82),(R u109 Z2103 109),Z3762,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1212,(R u98 (R u82 Z2577 82) 98),Z3967⟩,⟨(R u65 Z449 65),Z1426,Z2897,Z4120⟩,⟨(R u109 Z659 109),(R u98 Z1837 98),Z3465,(R u109 Z659 109)⟩,⟨Z961,Z2170,Z3828,Z961⟩⟩,⟨⟨(R u65 Z237 65),Z1236,(R Z2644 u123 123),Z3995⟩,⟨Z531,(R u61 Z1454 61),(R (R Z2964 u123 123) u125 125),Z531⟩,⟨Z763,(R u98 Z1937 98),Z3575,Z763⟩,⟨(R u82 Z1011 82),(R u48 Z2230 48),Z3895,(R u82 Z1011 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1288,Z2699,Z4032⟩,⟨Z559,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z3111,Z559⟩,⟨(R u48 (R u16 Z793 16) 48),(R u39 Z2021 39),Z3683,(R u48 (R u16 Z793 16) 48)⟩,⟨(R u18 Z1087 18),(R u109 Z2304 109),Z3919,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,(R u127 (R u109 Z2420 109) 127),Z3950⟩,⟨Z406,(R (R Z1392 u95 95) u123 123),(R u126 Z2794 126),Z4072⟩,⟨Z645,Z1780,Z3327,Z645⟩,⟨(R u82 Z914 82),Z2117,Z3773,(R u82 Z914 82)⟩⟩,⟨⟨Z176,Z1216,Z2594,Z3975⟩,⟨Z486,Z1430,(R Z2909 u128 128),Z4146⟩,⟨Z702,(R u98 Z1841 98),Z3495,Z702⟩,⟨Z965,(R (R Z2195 u47 47) u59 59),Z3847,Z965⟩⟩,⟨⟨Z275,Z1262,Z2652,Z4012⟩,⟨Z542,(R u61 Z1467 61),Z2995,Z542⟩,⟨(R (R Z774 u80 80) u95 95),(R u98 Z1944 98),Z3591,(R (R Z774 u80 80) u95 95)⟩,⟨Z1037,(R u48 Z2240 48),Z3900,Z1037⟩⟩,⟨⟨Z331,(R u18 Z1308 18),(R u117 Z2733 117),Z4039⟩,⟨Z593,(R u34 (R u1 Z1663 1) 34),(R (R Z3119 u123 123) u128 128),Z593⟩,⟨(R u48 (R u16 Z797 16) 48),(R (R Z2058 u103 103) u112 112),Z3704,(R u48 (R u16 Z797 16) 48)⟩,⟨(R u82 Z1103 82),(R u109 Z2313 109),Z3924,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1187,Z2488,Z3958⟩,⟨Z429,Z1400,(R u127 Z2841 127),Z4077⟩,⟨Z650,(R (R Z1794 u97 97) u103 103),Z3337,Z650⟩,⟨Z926,(R u98 Z2151 98),Z3789,Z926⟩⟩,⟨⟨(R u1 Z207 1),Z1224,(R (R Z2620 u55 55) u59 59),Z3981⟩,⟨(R Z509 u66 66),Z1437,(R u61 Z2918 61),Z4155⟩,⟨(R (R Z720 u80 80) u94 94),(R u117 (R u109 Z1886 109) 117),Z3538,(R (R Z720 u80 80) u94 94)⟩,⟨(R u18 Z981 18),Z2211,Z3858,(R u18 Z981 18)⟩⟩,⟨⟨Z288,Z1271,Z2680,Z4019⟩,⟨Z546,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u126 Z3004 126),Z546⟩,⟨(R u48 (R u16 Z781 16) 48),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3616,(R u48 (R u16 Z781 16) 48)⟩,⟨(R u117 Z1058 117),Z2258,Z3904,(R u117 Z1058 117)⟩⟩,⟨⟨Z343,(R u82 Z1328 82),(R u117 Z2745 117),Z4047⟩,⟨Z605,(R u34 Z1723 34),(R u126 Z3220 126),Z605⟩,⟨(R u82 (R u65 Z862 65) 82),Z2068,Z3721,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1115 82),(R (R u109 Z2325 109) u125 125),Z3933,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1192,(R u34 (R u18 Z2551 18) 34),Z3963⟩,⟨(R u65 Z441 65),Z1421,(R (R Z2880 u55 55) u64 64),Z4099⟩,⟨(R u109 Z654 109),(R u98 Z1827 98),Z3428,(R u109 Z654 109)⟩,⟨Z950,(R u98 Z2158 98),Z3813,Z950⟩⟩,⟨⟨(R u65 Z227 65),Z1228,Z2632,Z3986⟩,⟨Z522,Z1442,Z2948,Z522⟩,⟨(R u16 Z725 16),(R u34 Z1911 34),Z3543,(R u16 Z725 16)⟩,⟨(R u82 Z1000 82),(R Z2221 u123 123),Z3863,(R u82 Z1000 82)⟩⟩,⟨⟨Z300,Z1280,Z2691,Z4027⟩,⟨Z551,Z1606,(R (R Z3092 u59 59) u64 64),Z551⟩,⟨(R u16 Z789 16),(R u39 Z2014 39),Z3665,(R u16 Z789 16)⟩,⟨(R u117 Z1065 117),(R Z2270 u112 112),Z3914,(R u117 Z1065 117)⟩⟩,⟨⟨Z383,Z1344,(R (R u117 Z2751 117) u125 125),Z4057⟩,⟨(R Z614 u80 80),(R u98 Z1737 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R Z614 u80 80)⟩,⟨(R u82 Z901 82),Z2093,Z3756,(R u82 Z901 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2329,Z3938,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1179 u95 95),(R u126 (R u109 Z2365 109) 126),Z3945⟩,⟨(R Z403 u80 80),Z1381,(R u126 (R u117 Z2787 117) 126),Z4065⟩,⟨Z621,(R u39 Z1751 39),Z3321,Z621⟩,⟨(R u82 Z909 82),Z2106,Z3763,(R u82 Z909 82)⟩⟩,⟨⟨Z139,Z1213,(R u98 (R u82 Z2583 82) 98),Z3970⟩,⟨(R u65 Z450 65),Z1427,Z2898,Z4121⟩,⟨(R u109 Z660 109),(R u98 Z1838 98),Z3467,(R u109 Z660 109)⟩,⟨Z962,Z2185,Z3829,Z962⟩⟩,⟨⟨(R u65 Z238 65),Z1247,(R Z2645 u123 123),Z3996⟩,⟨Z534,(R u61 Z1456 61),Z2965,Z534⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1938 98),Z3577,(R (R Z771 u80 80) u95 95)⟩,⟨(R u82 Z1012 82),Z2233,Z3896,(R u82 Z1012 82)⟩⟩,⟨⟨(R u39 Z320 39),(R u18 Z1290 18),(R u117 Z2727 117),Z4034⟩,⟨Z560,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z3112,Z560⟩,⟨(R u16 Z794 16),(R u48 Z2031 48),Z3684,(R u16 Z794 16)⟩,⟨(R u18 Z1089 18),(R u109 Z2306 109),Z3921,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1184,(R u127 (R u109 Z2424 109) 127),Z3954⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),(R u126 Z2799 126),Z4073⟩,⟨Z646,Z1781,Z3328,Z646⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2122 34),Z3774,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z184,Z1218,(R (R Z2615 u55 55) u59 59),Z3977⟩,⟨Z489,Z1432,(R Z2911 u128 128),Z4148⟩,⟨Z715,Z1850,Z3496,Z715⟩,⟨Z966,(R (R Z2196 u47 47) u59 59),Z3848,Z966⟩⟩,⟨⟨Z281,Z1265,Z2665,Z4014⟩,⟨Z543,(R Z1468 u31 31),(R u126 Z2997 126),Z543⟩,⟨(R (R Z775 u80 80) u95 95),(R u98 Z1948 98),Z3596,(R (R Z775 u80 80) u95 95)⟩,⟨Z1051,(R u48 Z2242 48),Z3901,Z1051⟩⟩,⟨⟨Z332,(R u82 Z1316 82),(R u117 Z2736 117),Z4043⟩,⟨Z594,(R u34 (R u1 Z1666 1) 34),(R (R Z3120 u123 123) u128 128),Z594⟩,⟨Z830,(R (R Z2061 u103 103) u112 112),Z3706,Z830⟩,⟨(R u82 Z1108 82),(R u109 Z2315 109),Z3925,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1189,(R Z2513 u53 53),Z3959⟩,⟨(R u65 Z434 65),Z1401,(R u127 (R u117 Z2843 117) 127),Z4081⟩,⟨(R u109 Z651 109),(R (R Z1795 u97 97) u103 103),Z3339,(R u109 Z651 109)⟩,⟨Z935,(R u98 Z2152 98),Z3791,Z935⟩⟩,⟨⟨(R u65 Z221 65),Z1225,Z2621,Z3982⟩,⟨(R Z510 u66 66),Z1438,(R u61 Z2930 61),Z4156⟩,⟨(R (R Z721 u80 80) u94 94),(R u117 (R u109 Z1898 109) 117),Z3539,(R (R Z721 u80 80) u94 94)⟩,⟨(R u82 Z997 82),(R Z2217 u123 123),Z3860,(R u82 Z997 82)⟩⟩,⟨⟨Z293,Z1273,Z2681,Z4020⟩,⟨Z547,(R (R Z1499 u95 95) u125 125),Z3007,Z547⟩,⟨(R u48 (R u16 Z784 16) 48),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3620,(R u48 (R u16 Z784 16) 48)⟩,⟨(R u117 Z1059 117),Z2259,Z3907,(R u117 Z1059 117)⟩⟩,⟨⟨(R Z349 u103 103),(R u82 Z1329 82),(R (R u117 Z2747 117) u125 125),Z4050⟩,⟨Z607,(R u34 (R Z1729 u2 2) 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z607⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2085 u45 45),Z3722,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1129,(R (R u109 Z2326 109) u125 125),Z3934,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1202,(R u34 (R u18 Z2557 18) 34),Z3964⟩,⟨(R u65 Z443 65),Z1423,(R (R Z2881 u55 55) u64 64),Z4116⟩,⟨Z656,(R u98 Z1828 98),Z3460,Z656⟩,⟨Z951,(R u98 Z2160 98),Z3817,Z951⟩⟩,⟨⟨(R u65 Z231 65),Z1230,Z2633,Z3987⟩,⟨Z524,Z1444,(R (R Z2959 u123 123) u125 125),Z524⟩,⟨(R u16 Z726 16),(R u34 Z1916 34),Z3559,(R u16 Z726 16)⟩,⟨(R u82 Z1007 82),(R Z2222 u123 123),Z3866,(R u82 Z1007 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1282,Z2693,Z4028⟩,⟨Z555,(R (R Z1628 u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z555⟩,⟨(R u48 (R u16 Z790 16) 48),(R u39 Z2017 39),Z3668,(R u48 (R u16 Z790 16) 48)⟩,⟨(R u117 Z1069 117),(R Z2271 u112 112),Z3915,(R u117 Z1069 117)⟩⟩,⟨⟨Z391,(R (R Z1363 u31 31) u59 59),(R (R u117 Z2752 117) u125 125),Z4058⟩,⟨Z615,(R u98 Z1739 98),(R u127 Z3260 127),Z615⟩,⟨(R u82 Z902 82),Z2094,Z3758,(R u82 Z902 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2354 u45 45) u62 62),Z3940,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
