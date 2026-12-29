import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (lf 155655) (lf 170428060852274) (lf 53332555767837) (lf 3506553)) (node (lf 10403111059) (lf 139100905971869) (lf 127558852821190) (lf 10603839518)) (node (lf 102815008792731) (lf 1679437) (lf 1693419988130267192) (lf 827470)) (node (lf 10773348927599370633250) (lf 9003002018649834406036) (lf 3359031) (lf 10773348927599370633250))) (node (node (lf 1237127) (lf 136901614297269) (lf 123709890863261) (lf 102264245534736)) (node (lf 30238650343447) (lf 614467) (lf 16980484301) (lf 13087719478)) (node (lf 8043618172539944263818) (lf 5436465223) (lf 1135045111048782010) (lf 14630600794)) (node (lf 3288670217) (lf 66526963769431) (lf 3547567) (lf 3288670217))) (node (node (lf 10403029131) (lf 9150449853405433495704) (lf 1008928926708973726) (lf 102264782405656)) (node (lf 100615582834823) (lf 1876173) (lf 1666395090623021106) (lf 123157785346106)) (node (lf 8117414155484147122316) (lf 15101206673) (lf 1139548161054703804) (lf 16643981418)) (node (lf 1548461) (lf 123709622493337) (lf 3490135) (lf 1548461))) (node (node (lf 1216014781417340934) (lf 68723839311917) (lf 106993846205060452603936802) (lf 105563585773596)) (node (lf 972861642219094152) (lf 14564270279) (lf 136905641320661) (lf 138551351017536)) (node (lf 53328528793625) (lf 8929188018558074372242) (lf 3490073) (lf 53328528793625)) (node (lf 7852171315) (lf 122610379350227) (lf 3309929) (lf 7852171315)))) (node (node (node (lf 1597575) (lf 101717107957911) (lf 123709890978005) (lf 3375485)) (node (lf 14161436819) (lf 9298010295745849426076) (lf 15638257865) (lf 10604027934)) (node (lf 102814874558603) (lf 7315529805) (lf 136905641238713) (lf 16241279054)) (node (lf 1482925) (lf 1540279456911376406) (lf 3522871) (lf 1482925))) (node (node (lf 110510650499207) (lf 136901614297241) (lf 9298167940976811344076) (lf 117657408552976)) (node (lf 47830836371475) (lf 1663171) (lf 876647) (lf 123157516910646)) (node (lf 51131384569883) (lf 647243) (lf 1711436585663037500) (lf 15369764960)) (node (lf 1384585) (lf 66526963769417) (lf 3293509) (lf 1384585))) (node (node (lf 1663115) (lf 1414163272303001626) (lf 1585320401323098144) (lf 117657945423896)) (node (lf 118208171532435) (lf 98531217785703672605851654) (lf 1126034063570518226) (lf 133053390143546)) (node (lf 122606218076311) (lf 63228026216531) (lf 2056415) (lf 122606218076311)) (node (lf 15906349229) (lf 136904298930329) (lf 3440987) (lf 15906349229))) (node (node (lf 114358941221000) (lf 106115557187741) (lf 860261) (lf 119857237147676)) (node (lf 972878684850651272) (lf 15638077641) (lf 139104933028053) (lf 14631329882)) (node (lf 18143888220177) (lf 7852433491) (lf 3391773) (lf 18143888220177)) (node (lf 12416622771) (lf 8191345281055680184474) (lf 3359091) (lf 12416622771)))) (node (node (node (lf 106662426919046) (lf 35737953558553) (lf 139103053766869) (lf 3506557)) (node (lf 99516071190675) (lf 1441187618644951072) (lf 16712016041) (lf 136350046027806)) (node (lf 120407194820755) (lf 15906480331) (lf 136904768684216) (lf 123159664394326)) (node (lf 1499305) (lf 8191327264458147414166) (lf 3506491) (lf 1499305))) (node (node (lf 110512261243017) (lf 106115288604825) (lf 9298154428528259072156) (lf 15369109520)) (node (lf 47832447049751) (lf 11953940565911115726914) (lf 1933544) (lf 133053121708086)) (node (lf 103914386186381) (lf 53331750395921) (lf 139105067180253) (lf 136354475212896)) (node (lf 15637749897) (lf 119311441764505) (lf 3342663) (lf 15637749897))) (node (node (lf 112710479126669) (lf 16845856923) (lf 123710025212113) (lf 126454038577176)) (node (lf 7896026202252887867526) (lf 963880284776317062) (lf 9224471048769685307570) (lf 12885540928)) (node (lf 14899470486) (lf 133605092925651) (lf 3227907) (lf 14899470486)) (node (lf 133602945179827) (lf 9150593986187843240088) (lf 3375457) (lf 133602945179827))) (node (node (lf 1543675923) (lf 103916399599773) (lf 1908965) (lf 133051376877596)) (node (lf 32437539397651) (lf 15638012041) (lf 9298276040563618513108) (lf 15436636262)) (node (lf 53328528777233) (lf 14564368595) (lf 3408159) (lf 53328528777233)) (node (lf 12685090997) (lf 9224371956382669815962) (lf 3539315) (lf 12685090997)))) (node (node (node (lf 581639) (lf 66524816023593) (lf 139103053766813) (lf 85771570872336)) (node (lf 117110136348821) (lf 1581244) (lf 7315742795) (lf 15033172003)) (node (lf 120409073868947) (lf 15906611405) (lf 16980598971) (lf 138552827412566)) (node (lf 1892535) (lf 999917328870719638) (lf 3408193) (lf 1892535))) (node (node (lf 106507) (lf 7084382990303170461848) (lf 15101321375) (lf 138548129792016)) (node (lf 118207768879251) (lf 1679561) (lf 1990771) (lf 13087752250)) (node (lf 846763051944411276) (lf 14027432081) (lf 139104664527037) (lf 1876074)) (node (lf 12483657866) (lf 136903762043081) (lf 3277139) (lf 12483657866))) (node (node (lf 5301739531) (lf 35738222026781) (lf 123709958095064) (lf 86871887822876)) (node (lf 84628054252200188107210772) (lf 5973352521) (lf 112434528969722038816768052) (lf 126456722931776)) (node (lf 35736342749213) (lf 120410953375891) (lf 3514795) (lf 35736342749213)) (node (lf 133603213598867) (lf 1558296054712647754) (lf 3514795) (lf 133603213598867))) (node (node (lf 5570256915) (lf 139101174472885) (lf 128108608643271) (lf 100066161770526)) (node (lf 50031738740763) (lf 50033081278475) (lf 9298276040562678857908) (lf 16913031292)) (node (lf 53330676293657) (lf 16443449557) (lf 3178789) (lf 53330676293657)) (node (lf 16443220149) (lf 68725987057755) (lf 3375481) (lf 16443220149))))) (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828630) (lf 68725987057741) (lf 3539321)) (node (lf 12013723795) (lf 139100905906333) (lf 1908841) (lf 117658348077086)) (node (lf 120407194837147) (lf 5436448843) (lf 1693419988130136120) (lf 1876046)) (node (lf 1417385) (lf 1761367) (lf 3408183) (lf 1417385))) (node (node (lf 13355901063) (lf 106115288719529) (lf 139103322218653) (lf 105562780467216)) (node (lf 47830836387863) (lf 680003) (lf 16980484269) (lf 12214452278)) (node (lf 8043618171440365453450) (lf 663631) (lf 2072701) (lf 133055537627226)) (node (lf 7046832169) (lf 53332287348761) (lf 3178821) (lf 7046832169))) (node (node (lf 1155211) (lf 1531963) (lf 1843297) (lf 105563317338136)) (node (lf 118207768879239) (lf 1876181) (lf 138005152948435) (lf 15369453626)) (node (lf 990895282651824268) (lf 1008921229187940496) (lf 1139548161054572732) (lf 16912449642)) (node (lf 1417357) (lf 136903762026649) (lf 3539287) (lf 1417357))) (node (node (lf 1187857) (lf 68723839311901) (lf 126459139875010) (lf 13087506460)) (node (lf 972878684850667668) (lf 15638012103) (lf 136905641320629) (lf 639043)) (node (lf 35736342749201) (lf 8929206032956583854226) (lf 3522841) (lf 35736342749201)) (node (lf 7852204085) (lf 121510733439131) (lf 3244397) (lf 7852204085)))) (node (node (node (lf 1204363) (lf 12416639127) (lf 123709890977997) (lf 3391869)) (node (lf 7748434236364146507923) (lf 1581121) (lf 15638257833) (lf 15369224222)) (node (lf 120407060603019) (lf 5436448781) (lf 136905574121688) (lf 16643981390)) (node (lf 1876141) (lf 1540278906820018198) (lf 3359035) (lf 1876141))) (node (node (lf 110511187370119) (lf 106115288703129) (lf 8265136760400524181660) (lf 119856431841296)) (node (lf 47832446984211) (lf 1728707) (lf 876623) (lf 15369420854)) (node (lf 85837127663781805736280084) (lf 647239) (lf 1711436585662906428) (lf 126458870415456)) (node (lf 1908905) (lf 66526963769369) (lf 3342661) (lf 1908905))) (node (node (lf 86321394720907) (lf 172627352576026) (lf 1585320401323032608) (lf 119856968712216)) (node (lf 100615985488007) (lf 127008023060679) (lf 1126034063570518194) (lf 136351925076026)) (node (lf 10671571094) (lf 102158438002440724053245970) (lf 2048222) (lf 10671571094)) (node (lf 1466419) (lf 136903761928345) (lf 3490139) (lf 1466419))) (node (node (lf 13959831692) (lf 139101174472891) (lf 893029) (lf 123155772080156)) (node (lf 1269787) (lf 14027399305) (lf 139104933028021) (lf 15033172035)) (node (lf 35736342732825) (lf 5973385237) (lf 3490077) (lf 35736342732825)) (node (lf 12685058227) (lf 9224371956933029675162) (lf 3391859) (lf 12685058227)))) (node (node (node (lf 73735) (lf 66524816023607) (lf 121510733455517) (lf 3539325)) (node (lf 99516339626131) (lf 12953551032) (lf 15638012073) (lf 138549069316126)) (node (lf 102815008776331) (lf 14832771277) (lf 1121530463204868280) (lf 15369683030)) (node (lf 1892521) (lf 999917878962176150) (lf 3522875) (lf 1892521))) (node (node (lf 900812294115631238) (lf 136902151184553) (lf 9298167940976408625308) (lf 126453501706256)) (node (lf 47832446984199) (lf 1646787) (lf 1933520) (lf 136351656640566)) (node (lf 121506572230797) (lf 53331750363153) (lf 139105067180221) (lf 138553498501216)) (node (lf 1532077) (lf 123709622509769) (lf 3162443) (lf 1532077))) (node (node (lf 918828891648401546) (lf 1126003273486450842) (lf 123710025179345) (lf 10201415704)) (node (lf 7896026205551422750854) (lf 1035937878814244998) (lf 1126033512673722546) (lf 119859653066816)) (node (lf 122056462254230) (lf 118211795902611) (lf 3293443) (lf 122056462254230)) (node (lf 102816485367955) (lf 9150562459341049888920) (lf 3408225) (lf 102816485367955))) (node (node (lf 1812111379) (lf 139100906021037) (lf 1941733) (lf 136349911810076)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 9298276040563618513076) (lf 868419)) (node (lf 53330676293661) (lf 14832804051) (lf 3440927) (lf 53330676293661)) (node (lf 12416622741) (lf 1810525) (lf 3309941) (lf 12416622741)))) (node (node (node (lf 4764917767) (lf 66524816023577) (lf 139103322218709) (lf 86871082516496)) (node (lf 954862087519248530) (lf 1581240) (lf 7181459531) (lf 868387)) (node (lf 6862900449933387776138) (lf 14832738445) (lf 16846315739) (lf 123159932829786)) (node (lf 1892487) (lf 1777753) (lf 3440961) (lf 1892487))) (node (node (lf 221195) (lf 9150449853405433594024) (lf 14967070935) (lf 85772107743256)) (node (lf 87421443301511) (lf 1745097) (lf 64329148424243) (lf 12482887738)) (node (lf 990878240020267148) (lf 15101206729) (lf 139104664395965) (lf 16644874360)) (node (lf 4094042157) (lf 119311441666201) (lf 3359063) (lf 4094042157))) (node (node (lf 5301739527) (lf 68723839311931) (lf 123709958095056) (lf 10469269532)) (node (lf 84628054252200188107210760) (lf 7047094345) (lf 112434676543674628493180980) (lf 12885770304)) (node (lf 53328528793629) (lf 133605092909203) (lf 3547567) (lf 53328528793629)) (node (lf 837769598330101906) (lf 1558296054712647706) (lf 3539297) (lf 837769598330101906))) (node (node (lf 10134659219) (lf 106115557073053) (lf 15638257891) (lf 102265185058846)) (node (lf 85232590957988797898440714) (lf 58829979607051) (lf 2039929) (lf 14362001486)) (node (lf 53330676293649) (lf 16443482325) (lf 3195173) (lf 53330676293649)) (node (lf 16443154581) (lf 53332555816989) (lf 3408249) (lf 16443154581))))) (node (node (node (node (lf 1138823) (lf 170428060852246) (lf 53332555702301) (lf 3187075)) (node (lf 14161207443) (lf 7084401006900703232156) (lf 13282128667113555558440) (lf 119857371365406)) (node (lf 102814874558611) (lf 7315497035) (lf 1693419987324829752) (lf 15435874382)) (node (lf 1482921) (lf 1540279456911474758) (lf 3424567) (lf 1482921))) (node (node (lf 1630343) (lf 101717107875993) (lf 139103053717661) (lf 13087408144)) (node (lf 47832447000599) (lf 811075) (lf 15906480301) (lf 117659958689846)) (node (lf 8043618172539877081226) (lf 5302214727) (lf 68727329235005) (lf 136354072559706)) (node (lf 7046897705) (lf 66526426882073) (lf 3195205) (lf 7046897705))) (node (node (lf 1269899) (lf 33539064487963) (lf 53332555800657) (lf 13087473688)) (node (lf 118209782161559) (lf 1026937276964864194) (lf 134706483716307) (lf 126456320278586)) (node (lf 1302559) (lf 1728595) (lf 1139548160517701820) (lf 136355683172466)) (node (lf 1941677) (lf 136904298930377) (lf 3359067) (lf 1941677))) (node (node (lf 5436219409) (lf 106115557187765) (lf 133056209641666) (lf 10469621788)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 139104664576213) (lf 1597518)) (node (lf 53328528793617) (lf 8929206034056095482002) (lf 3244315) (lf 53328528793617)) (node (lf 4094074901) (lf 122610245066907) (lf 3309933) (lf 4094074901)))) (node (node (node (lf 1597579) (lf 101167352135830) (lf 139103322218715) (lf 3416479)) (node (lf 1220629) (lf 1441187618913452064) (lf 136904835915945) (lf 126454441230366)) (node (lf 120409073885339) (lf 7315496973) (lf 136905574121656) (lf 16912449614)) (node (lf 1876149) (lf 122610110882003) (lf 3391803) (lf 1876149))) (node (node (lf 110511187435657) (lf 136902151184565) (lf 9298167940976811344028) (lf 123154966773776)) (node (lf 30238650327047) (lf 1859779) (lf 843855) (lf 126456051843126)) (node (lf 85837127663781805736280076) (lf 1712209) (lf 1711436585126035516) (lf 15033253984)) (node (lf 12416524425) (lf 123709622509781) (lf 3162439) (lf 12416524425))) (node (node (lf 95117487743115) (lf 172627285393434) (lf 1585320401054597152) (lf 123155503644696)) (node (lf 118208171532423) (lf 118210990497927) (lf 1126034063570387122) (lf 138550948364346)) (node (lf 122056462254230) (lf 102158438020455122562727954) (lf 3162371) (lf 122056462254230)) (node (lf 63225878470707) (lf 9150593986187843240136) (lf 3539291) (lf 63225878470707))) (node (node (lf 13959831688) (lf 103916399665309) (lf 958565) (lf 15369207836)) (node (lf 32437673631771) (lf 15638143177) (lf 136905641074869) (lf 15033983072)) (node (lf 53328528777241) (lf 6241820693) (lf 3522845) (lf 53328528777241)) (node (lf 12148170901) (lf 9224371956933029609626) (lf 3424627) (lf 12148170901)))) (node (node (node (lf 4764803079) (lf 66524279136281) (lf 139103053766861) (lf 3383707)) (node (lf 99516339658901) (lf 12953551032) (lf 136904835670185) (lf 1597475)) (node (lf 120407194820747) (lf 15906513101) (lf 16980599027) (lf 14362165334)) (node (lf 15503646889) (lf 972895731106496662) (lf 3350935) (lf 15503646889))) (node (node (lf 900812294652502150) (lf 136902151184537) (lf 15101321435) (lf 9664544784)) (node (lf 87421443301523) (lf 1679555) (lf 1900752) (lf 138550679928886)) (node (lf 121506572181645) (lf 15101206733) (lf 139105067049149) (lf 15436914790)) (node (lf 1417355) (lf 136904298930391) (lf 3342667) (lf 1417355))) (node (node (lf 918828892453707914) (lf 1548349) (lf 123709890961617) (lf 133051108442136)) (node (lf 1253401) (lf 1646665) (lf 2007157) (lf 123158187999296)) (node (lf 18144022470681) (lf 133605361361107) (lf 3326211) (lf 18144022470681)) (node (lf 133603213615283) (lf 9150593986187843141784) (lf 3440993) (lf 133603213615283))) (node (node (lf 1812127763) (lf 139100906021021) (lf 2007269) (lf 138548935098396)) (node (lf 32437673615379) (lf 58829979623499) (lf 9150688575524852891828) (lf 1597546)) (node (lf 35736342700049) (lf 16443416787) (lf 3490079) (lf 35736342700049)) (node (lf 16443187381) (lf 53332555817045) (lf 3342709) (lf 16443187381)))) (node (node (node (lf 10134560903) (lf 106115288719541) (lf 123709890928797) (lf 9663963152)) (node (lf 1237015) (lf 1597507) (lf 1941613) (lf 102266795671606)) (node (lf 8043492070650799079562) (lf 15906480269) (lf 16846315707) (lf 15369715802)) (node (lf 126456052383878) (lf 53332287348821) (lf 3506497) (lf 126456052383878))) (node (node (lf 614411) (lf 9150449853405433594008) (lf 14967070879) (lf 86871619387416)) (node (lf 100615985504407) (lf 1876169) (lf 1666395641519816754) (lf 117660227125306)) (node (lf 990895282651873428) (lf 123709085524113) (lf 139104127525053) (lf 15435907174)) (node (lf 3288702989) (lf 136903762043033) (lf 3408215) (lf 3288702989))) (node (node (lf 5301854225) (lf 68723570860061) (lf 123709958062288) (lf 100066027552796)) (node (lf 101715094462601) (lf 5436416009) (lf 112434676557187076642734132) (lf 133053792796736)) (node (lf 18144022437905) (lf 133605361344659) (lf 3383707) (lf 18144022437905)) (node (lf 1089973376620322962) (lf 1558296054712582170) (lf 3342691) (lf 1089973376620322962))) (node (node (lf 10403094675) (lf 139101174472877) (lf 15638257863) (lf 105563719991326)) (node (lf 87421711769747) (lf 99740291179273090748661770) (lf 66528305946681) (lf 14630469710)) (node (lf 417827) (lf 14832803989) (lf 3227941) (lf 417827)) (node (lf 9002857885867424759956) (lf 68725718605853) (lf 3424633) (lf 9002857885867424759956))))) (node (node (node (node (lf 1204359) (lf 170427993702422) (lf 68725987057693) (lf 3219847)) (node (lf 14161240211) (lf 9298023808194401697964) (lf 16712016103) (lf 123155906297886)) (node (lf 120407060603027) (lf 6241787981) (lf 136905641238745) (lf 868430)) (node (lf 1876137) (lf 1540279456911474710) (lf 3506487) (lf 1876137))) (node (node (lf 84122371432583) (lf 136901614297257) (lf 139103053652125) (lf 9664315408)) (node (lf 30238650327059) (lf 1630403) (lf 1135037413527748780) (lf 119858981978166)) (node (lf 1286173) (lf 5302214727) (lf 1711436585663037532) (lf 138553095848026)) (node (lf 1515689) (lf 66526963769429) (lf 3260741) (lf 1515689))) (node (node (lf 13624369291) (lf 172627352576050) (lf 1585320401323098192) (lf 10201186328)) (node (lf 100615985488019) (lf 1630279) (lf 138005018468531) (lf 12483117114)) (node (lf 1288047087694594070) (lf 63228026200147) (lf 1139544861982818492) (lf 138555109113976)) (node (lf 12684992653) (lf 123709622395033) (lf 3391835) (lf 12684992653))) (node (node (lf 9731932296) (lf 106115557187757) (lf 827491) (lf 117658213859356)) (node (lf 972878684850667656) (lf 14564335817) (lf 139104664576181) (lf 14362894422)) (node (lf 53330676293663) (lf 6241820755) (lf 3375389) (lf 53330676293663)) (node (lf 7852171285) (lf 9224371956933029675210) (lf 3285391) (lf 7852171285)))) (node (node (node (lf 1597587) (lf 1515577) (lf 123709890977949) (lf 3441021)) (node (lf 86321931657363) (lf 1441187618913386528) (lf 16712016073) (lf 10604068894)) (node (lf 102815008776339) (lf 14832738507) (lf 136905573990584) (lf 119861129461846)) (node (lf 125356406571176) (lf 999917878962176198) (lf 3440955) (lf 125356406571176))) (node (node (lf 110512261177481) (lf 136901614280857) (lf 9298167940976811278492) (lf 9664503824)) (node (lf 47830836371463) (lf 630857) (lf 15839592656) (lf 12214681654)) (node (lf 121506572230805) (lf 53331750412305) (lf 139105067245805) (lf 133055940280416)) (node (lf 15637881001) (lf 136903762043093) (lf 3211591) (lf 15637881001))) (node (node (lf 95118293082253) (lf 16845873339) (lf 123710025212121) (lf 15369175064)) (node (lf 118209782210711) (lf 127008023044231) (lf 1099011914909499570) (lf 13087801408)) (node (lf 14899470490) (lf 120410953392339) (lf 3187075) (lf 14899470490)) (node (lf 63225878437907) (lf 8265118743802991411352) (lf 3318163) (lf 63225878437907))) (node (node (lf 1204243) (lf 139100906021045) (lf 1876195) (lf 10469851164)) (node (lf 50029859676187) (lf 14564270217) (lf 139104664330421) (lf 1876163)) (node (lf 35736342732817) (lf 7852433429) (lf 3359007) (lf 35736342732817)) (node (lf 16443154611) (lf 9224362949183415074970) (lf 3506547) (lf 16443154611)))) (node (node (node (lf 188423) (lf 66524816023605) (lf 121510733389981) (lf 83572547584016)) (node (lf 117108525703317) (lf 12953551032) (lf 9150634525732254580904) (lf 639011)) (node (lf 120409073901723) (lf 14027432077) (lf 16980599003) (lf 136353804124246)) (node (lf 1499271) (lf 999917878962077846) (lf 3375425) (lf 1499271))) (node (node (lf 1138699) (lf 136901614182553) (lf 15101321431) (lf 136349106503696)) (node (lf 100615582834835) (lf 1745091) (lf 15839592656) (lf 105565599039546)) (node (lf 121508719730837) (lf 123709085556881) (lf 139104664527069) (lf 868453)) (node (lf 1532043) (lf 123709622509721) (lf 3162451) (lf 1532043))) (node (node (lf 2080514059) (lf 35738222026797) (lf 1013431976714764496) (lf 136349643374616)) (node (lf 48932092911641) (lf 5436416071) (lf 68727597867123) (lf 15369502784)) (node (lf 18144022470673) (lf 133605361377491) (lf 3449251) (lf 18144022470673)) (node (lf 133603213631667) (lf 1794139) (lf 3490145) (lf 133603213631667))) (node (node (lf 5570224147) (lf 106115557138589) (lf 1892455) (lf 10603487262)) (node (lf 32437673615371) (lf 58829979639883) (lf 9298262528114529304756) (lf 16644595832)) (node (lf 53328528744465) (lf 14832836821) (lf 3522847) (lf 53328528744465)) (node (lf 12685058197) (lf 53332555817037) (lf 3252619) (lf 12685058197)))) (node (node (node (lf 1122439) (lf 101717107974297) (lf 139103322218701) (lf 100065222246416)) (node (lf 17044108140563) (lf 581699) (lf 13429720636300764741676) (lf 105565330604086)) (node (lf 8043618172539944263826) (lf 5436465227) (lf 16846119099) (lf 126458467762266)) (node (lf 3825606697) (lf 53332287348809) (lf 3522881) (lf 3825606697))) (node (node (lf 5033385995) (lf 9150418326558640242840) (lf 14967038111) (lf 100065759117336)) (node (lf 118208171548823) (lf 1745101) (lf 1666395641519685682) (lf 119859250413626)) (node (lf 990895282651873420) (lf 14027399313) (lf 1139548161054703836) (lf 16241279082)) (node (lf 7315234829) (lf 136904298930389) (lf 3424599) (lf 7315234829))) (node (node (lf 5301854219) (lf 68723839311925) (lf 123709823844560) (lf 102265050841116)) (node (lf 828746454143238280) (lf 14027399367) (lf 139104933028083) (lf 136352327729216)) (node (lf 35736342749209) (lf 8043744303020015894674) (lf 3244303) (lf 35736342749209)) (node (lf 1482805) (lf 1558295504352788506) (lf 3211625) (lf 1482805))) (node (node (lf 12013707411) (lf 139101174472861) (lf 15504007367) (lf 13087522846)) (node (lf 87421711769739) (lf 112163810721930) (lf 1693419988130267224) (lf 15033172046)) (node (lf 811043) (lf 16443416725) (lf 3309861) (lf 811043)) (node (lf 1499191) (lf 68725987057749) (lf 3449251) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ba3a4c2e70589 0x1d2e2cb856f8c2a 0x3e40a3474d828e 0x167e2ad859e8e9f) (w 0x17f23a8c0eb04a5 0x1d562cd87538bfe 0x17523abc3bb0589 0x17f62fe87598bfe)) (q (w 0x17423adc503089a 0x18542fc475d8ade 0x1d8630a85d08ebf 0x15fa2c5c6150b15) (w 0xac40c085a90b9e 0x1d7e3af85808aff 0x15da3b1c20f0419 0x2c43a745778ab6))) (q (q (w 0xa3412c86688ecb 0x1da605d81508ecf 0x1dae0b381630c59 0x8023b6c1d90021) (w 0x11f424b476f8426 0x7d427c447d85c6 0x12d418a84b08ee3 0x1dd600f80348ee7)) (q (w 0x76a3a8c2550ea1 0x7142a0477783d2 0x165a3bdc1c10ef3 0x1dfe123877d8b16) (w 0x59c3c0c25b051a 0x1e1621c81508f07 0x63a3c3c3bd0a21 0xf1c22e47898456)))) (q (q (q (w 0x1e3605f81508f17 0x3a23c7c6e70021 0x15743044791841e 0x1e562ec85d68f27) (w 0x1e6622587978b3a 0x1cec11a83c90a25 0x1172289c47108ea 0x155c2c2479b8676)) (q (w 0x16163ae844a8aaf 0x1e76305860d0b31 0x17443cfc6150b89 0x1e8e2ac85908f43) (w 0x15c42c6c60d0b19 0x1e8e3d185ca8f4b 0x18223d3c6e90021 0x1be400847a98f3e))) (q (q (w 0x1eb636780108f57 0x423d7c6ed0021 0x3f407f87b18d72 0x107c20d82c48f67) (w 0x1ede13e82988f6b 0x1d5a3c4c2310f11 0xd5c1c747578762 0x484005811e8f73)) (q (w 0x34007811a823f 0xaa415583e68237 0x1eee30a85808243 0x140a3dec75f0409) (w 0x1eec2cb47bf8eaa 0x9223e1c2050f83 0x15642c347c58396 0x1f262ba82050f8f))))) (q (q (q (q (w 0x1f2e23984750a7d 0x15cc3e6c5ff0b7d 0x18542dd47cf8712 0x15ca3e8c5f90b77) (w 0x1f1c10347d38aae 0x423eac1cd0aea 0x105416247d78d42 0x1f6e2dd85d08fb3)) (q (w 0x15d2305c60d0c15 0x84c39845598ab2 0xac22bac6a90daa 0x11d42a047dd8b46) (w 0x137c28747df88e6 0x1f8e21b854a8fc3 0x132a3f2c5190a95 0x11412947e788ea))) (q (q (w 0x1fae0db87ae8fd3 0x45c089810f0f4d 0xa9c15583988fdb 0x1fc62c685828fdf) (w 0x1ed23f9c5170a95 0x18342e347f58676 0x1a4a2dec5bd0fef 0x142a3fac68b0fea)) (q (w 0x1edc0c747f989be 0xdf409b809a8ff7 0x1a0209bc07b03ee 0x1a3a3fec68d095a) (w 0x19d23ffc6810956 0x1b22400c25b04b2 0x1d0a401c67104b2 0x26a402c66f04c6)))) (q (q (q (w 0x4be03e837d025e 0x26a403c6e50021 0x11d4264480983da 0xd4c1c9480b88de) (w 0xba424b480d8762 0x1432407c4b30962 0x12d2408c47108ea 0x1c6a409c2e705da)) (q (w 0x2056335873307fa 0x8f612081850479 0x9060c18189047d 0x163c2f6c5ff0bd9) (w 0x205e02180668bff 0xa3230ac6150bd1 0x160a3cec52b0f3a 0x206e2f588198c1a))) (q (q (w 0xbca2f4c7930bd1 0x7c414442f3835e 0x207623984a68f27 0x207e0f481f104a5) (w 0x149c2fdc60b0bf5 0x165c14648218a02 0x2096302854c9047 0x15e60c080030af2)) (q (w 0x80a2f5c60d0bd5 0xbbc019481b9036 0x1d0410986da904f 0x153c2a680029053) (w 0x153e26b84be8a9b 0x1eba415c7f1040d 0x1d7c282482d8222 0x84c32b475f840a)))))) (q (q (q (q (q (w 0x1df4125482f8422 0x7341264831851a 0x156e2ad85929067 0x14aa2c9c49d0a59) (w 0x3240a9483589ae 0x20e62fe8504906f 0x20ee26a82550a85 0x19f241ec7f10401)) (q (w 0x84c37b483f8426 0x10443ec48418d9e 0x210e1bc84f48fb3 0x1f0614687c10405) (w 0x922422c1c10a89 0x88c14a4847839a 0x212e1bd85449093 0x213615482ab07e1))) (q (q (w 0x16de2d186050b6d 0x1c322d9c6050b65 0x85436f484f89ae 0x102e20582c490a3) (w 0x1402429c25d0cc1 0xddc16247bd8f7a 0xeb41d982c490ab 0x21661e282c490af)) (q (w 0x12ca40cc8190b8d 0xdcc162485b893a 0x14440fa84f690bb 0x1024205485f8a16) (w 0x21861d285028817 0xa62431c6450021 0x14b2432c29b03e2 0x168a2aec55d0c12)))) (q (q (q (w 0x168e1588003104a 0x1ddc0ed81eb052d 0x14ec0fc84f88eef 0xe4c1b984588a77) (w 0x219e19d82c4904b 0x21a622e831308b1 0xf4e15c82bf07a6 0xb12231c46f08c5)) (q (w 0x10ba017c187005e 0x1322216c42d057e 0x10342a1442f86f6 0x142c0d7850e90d7) (w 0xc340df857e90db 0x14b410b821906de 0xa34095812d0a56 0x85e2cb85670c12))) (q (q (w 0x8660a3875d0891 0xc361f8830f07d5 0x134a187c0a3028d 0x15c22bfc51d03ae) (w 0x2064101486f8c1a 0x20661a481cd07b6 0x56413180ef042d 0xc3c3d2824a842f)) (q (w 0x11c17f47a581da 0xa32023c3eb07ce 0x1efc14643e784c6 0x129e18c84a68f7f) (w 0x15761ec855d0b89 0x10fc35383490d49 0x121c25a45c5887a 0xe243ed844c90e3))))) (q (q (q (q (w 0x171e43785c690e7 0x21be07c83dd0e9e 0x21d61e383c10589 0x141443bc4830969) (w 0xefc42c48798436 0x219e19a886690b3 0x64c00881b5031d 0x1d74226487b8336)) (q (w 0x21f607681468ebb 0xc3c05183a30f9d 0x220628e854a90ff 0x220e30b81570c75) (w 0x1122442c5150a7d 0x16d2443c3db0f42 0xc17e85550b2a 0x22260e584cc8b6b))) (q (q (w 0x22223e3c7c70b81 0x72c101488989aa 0x1f4e3e982029117 0x1d64224488d828e) (w 0x1d740a345bf8b7e 0x1d763e781468eb3 0x16ac15847cf8162 0x16063b085808b57)) (q (w 0xf9a2e0c5d90b81 0x16223b0c5db0b3e 0x8c1c945898b42 0x8a42874023871e) (w 0x224612e8248911f 0x175c2ec86110a59 0x18462c482068baf 0x224e01182d3071d)))) (q (q (q (w 0x17ca44ac0b1028d 0xac426d85a90b9e 0x225e042820c89b7 0x226624681a70a21) (w 0x226e27181d10995 0x2276240802505a1 0x221244fc4870a15 0x74426648a189be)) (q (w 0x3e41ee41d189c6 0x22963ed84469147 0x13e22d4c5a90561 0x229e26484d303de) (w 0xac2454c3390965 0x17642e545b78b6e 0x22ae05882028b97 0x2212456c0970701))) (q (q (w 0x1d8422448af8822 0x1d563aa828c8ec3 0x2216272841b1109 0x1172458c2550529) (w 0x94a459c45b06ee 0x120c258426984d2 0x22de24384ae916b 0x20223bac1a90ee9)) (q (w 0x11d4278407f80fe 0xd7e155835e89e3 0x13da27ac47509e9 0xa9c16844f788ea) (w 0xd8e155836285a3 0xd921b0c2ab06c1 0x11c423e43658556 0xb4e15382d288fb))))))) (q (q (q (q (q (q (w 0x1dc2279c47509e5 0x11d427c477188ea 0xbfe15482fe89f3 0x210a24bc471092d) (w 0xdec29d480988ea 0x121623484848a77 0x137217ec2a105f9 0x11b426c44dd88da)) (q (w 0x127e235849e89b3 0xd2a1a6c2a30699 0xa7c164434b8546 0xb260bf8460853f) (w 0x53a230c0b91019 0x145c435480d8872 0x1fd633f87f49087 0xa2dac2a10b69))) (q (q (w 0x155400145538aa6 0xe2a880028aab 0x6022a8c57b0301 0x169415841818afa) (w 0xac62d382b08af7 0x15822b4c60d0ad1 0x17642b545618bb2 0x158e2d085628ad7)) (q (w 0x16b22b6c5a10ad9 0x181c2a8457d8c0a 0x15ee303857a8aa3 0x602001c5f70005) (w 0x179c15841818bee 0x154e2e785528563 0x15522d0c5cf0b51 0xa9416445558b2a)))) (q (q (q (w 0xab423142a588ce 0x118e23784648593 0x14ea232c1ab08f9 0xab4008446788ea) (w 0x14ee34a801088fb 0x63a14ec29d0021 0x19fc00845958dde 0x169e37880108b4b)) (q (w 0x422d4c6630021 0x1bd400845ad8dee 0x176631280108b9f 0x21fa2f3c1550f49) (w 0x3cc44845f782c2 0x181e28a854a8c0b 0xa32306c51b0a95 0xc64259469584b2))) (q (q (w 0x140c3e883868f4b 0x21fe075814e90d7 0x10ba448c0ef1129 0xdd4269442f86e6) (w 0x40412948b98996 0x22f6021813a9177 0x53a45fc4e1113d 0x9ec14c48c181fe)) (q (w 0x2316044835e9187 0x116a463c5550bb9 0x542464c421066e 0xd1426648cb819a) (w 0x1432467c1cb119b 0x72c3b148d188f6 0x22c610788b08ec7 0xf6a469c3bf117d))))) (q (q (q (q (w 0x29443548d58f52 0x235e2e383da90d7 0x97407988d50a55 0x2366052838691ab) (w 0xe1a435c21510d5 0x20ec28148db8146 0x16ec2cf85f9051a 0x177c24248dd8b86)) (q (w 0x231c15245518aa2 0x80c25d85028bbf 0x15cc3a98878918f 0x23561fe88d491bf) (w 0x14fa470c2670531 0xff41ed48e389d2 0x7e427a48e581de 0x23a60e5825291cf))) (q (q (w 0x239e29f88e70a89 0x111a1a5c5b70695 0x174c1c285b78642 0x23ae2e487f70f9a) (w 0xc9422387db0709 0x23ae47583d9063e 0x1212476c43f0a95 0xd2447541a5834a)) (q (w 0x10fc05f8392890b 0x109421382c491d7 0x23c621f878c91df 0xe5c1c7808506c5) (w 0x178e2f1849e91e7 0xb2c47ac4890901 0x23e60f7825291ef 0x12ba47dc27f0531)))) (q (q (q (w 0x12c247ec2e305be 0x132247fc4b305d2 0x240628a84e506a2 0xbfa481c4e70995) (w 0xc8c22649058622 0x13fc0d28502920f 0x242621d854a834b 0x242e14687970891)) (q (w 0x12ba486c1f909f1 0x16140a3490f865a 0x2446433845a8b0b 0xfac26680eb0f89) (w 0xff410b49138a36 0x39c09b80e8842f 0xeb422c4137852e 0x23ca1d6c4371222))) (q (q (w 0x12d248ac2bb0596 0xbfc1f649178912 0x11c1b0800b010e 0x3a403d809a85ff) (w 0x104c162407b81ce 0x13542864417882e 0x182c146852b041e 0x112c2ed85d30b3e)) (q (w 0x24662438871065a 0x101c12e85d70895 0x246e21e814e8baf 0x123c162491d8206) (w 0xee41d782c4923f 0x1204170889c875f 0xf2c1e182c48773 0x248e11a829a9243)))))) (q (q (q (q (q (w 0x121c44f837b10bd 0xddc1898748924b 0xaec247885e8e93 0x24a612d828c924f) (w 0x150a495c10707d5 0x217a496c4eb04de 0x143a174c2bb05d2 0x3ac0a5485f8442)) (q (w 0xcb4259492f813a 0x217e271885e9263 0x150a48cc25b1231 0x2840a349338392) (w 0x24de0eb8252926b 0x24e627181d50999 0x19a49dc3130965 0x2314265493d809e))) (q (q (w 0xabc14f48c58992 0x1d42aa85b50b62 0xf641ed801b007e 0xb1203ac387070a) (w 0xe8c46c45b186ea 0x1f6447182c48b6b 0x20c12948d98a2e 0xe1400d829e91c7)) (q (w 0xd2403a401b870e 0x17f62fe844880eb 0x80a49fc2bb0855 0xafc1e649418976) (w 0x7c01949438572 0x251e0f581da928b 0x1d24a4c48b0961 0x11242e885bb0f3e)))) (q (q (q (w 0x252e0e584c080eb 0x1f024a6c3a10899 0x24aa3e0c25b039a 0xd8a495c51b06ba) (w 0x15f400d494f86e2 0xafc25088e68037 0x123411b85108afb 0x25461a4838691cf)) (q (w 0x1efa4a9c3490709 0x1db4129495589ae 0x255e3d1824a8edb 0x142a4acc4eb0a1d) (w 0x1ed24adc53f0e92 0xf1622e845b078a 0x12ba4aec4e70a85 0x20624afc2c50632))) (q (q (w 0x141c2574819814a 0xf6a4b0c4a10a7e 0x12ac351496381e6 0x3f43eb49658d5e) (w 0x25a61db839692cf 0x1aca3b0c4070ec1 0x114008496b8436 0x25be12e852c92db)) (q (w 0x242a4b3c0ff12cd 0x14aa4b8c3ab0436 0x78e12f828d03c6 0x97e210841d0589) (w 0x63a1f8c11707e1 0xfec44344218d56 0x25ce02e86a28d57 0x13224bac32507bd))))) (q (q (q (q (w 0x12124bbc37906e2 0x9ec210448587f2 0x714258497984ee 0x25f61b8835e92f7) (w 0x254a4bfc1eb0a85 0x1aba452c3f9114a 0x1e841ec49818956 0xaec1ea47a18892)) (q (w 0x8c414d43d187a2 0x260e115829687ab 0x764129498584ee 0x262613b8296930f) (w 0x262e09f807d0285 0x10824c6c1ab0339 0x14a4c7c26704ca 0x71e09d813d038e))) (q (q (w 0x1d7a4c8c1710cb1 0x203a4c9c4810906 0x253c1cb49958306 0x265e06687ae929f) (w 0x76a4ccc0830021 0x266e26984c903de 0xd5c26481ef09a5 0x26740ed84d2933b)) (q (w 0x3240a8499d86ae 0x20b608a882c933f 0x218a41ec83d0491 0x26724d0c6490192) (w 0x253c1cc499d8a36 0x150418c842a929f 0x73425f49a38a86 0x2696408873a897f)))) (q (q (q (w 0xe4a100c1cd0401 0x1e3a1a9c35306ee 0x342063c0cb018e 0x14a2065c0050016) (w 0xcb443b45fb8bf6 0x269e058838690ef 0x1b5433e81650c45 0x1a0407686649353)) (q (w 0x101c22449ab8d76 0x26be361818e935b 0x26c605a810f0295 0x63a4d9c1b3031d) (w 0x17ec28049b58d16 0x26de36b818e8bf7 0x12d44dcc3151039 0x135c46a49bb8962))) (q (q (w 0x26f62fe850291ab 0xd7a4dfc1c104a5 0x212c27a49c186e6 0x270e01580e09097) (w 0x13ca4e2c4a31329 0xfec33a484b9096 0x219c25a467587f2 0x1b041fd865e938f)) (q (w 0x272e07e88369393 0x232a41bc43f106d 0x14744c349cd887e 0x19a42038726930f) (w 0x213c38449cf8cea 0x253e28e894e909f 0x274622c88690861 0x25424e9c4df0a81)))))))) (q (q (q (q (q (q (q (w 0xc5c02a45bf8b7e 0x164a4eac06700da 0x2d40a545938c16 0x233626a88cc93af) (w 0x10c615c82bb0861 0xa6a40ac9cf1029 0x21c26649cf8466 0x27024c3c9870a3a)) (q (w 0xcf416243e387c6 0x1f6421549d9866e 0xdec47783130f6a 0x277615f834293b7) (w 0x245a4efc02d01c1 0xaec15989e190ce 0x25a621b896893c7 0x276e2a089db0a89))) (q (q (w 0x23fa4f2c4870961 0x124425a49e78946 0x27ae433845693d3 0x13ac2a381f10a19) (w 0x27be17b83dc93db 0xb4a4f8c33f0589 0x23ce1b188f3000e 0x21aa4f9c2810a85)) (q (w 0xa0c2a3486b874a 0xe9432049f591de 0xe9432649f78d96 0xe8c39849f98742) (w 0x19224fcc9f90cae 0xa6a4fdc7110756 0x10fc0a842238446 0x44408a801093fb)))) (q (q (q (w 0x27e44fd871693ff 0x191c1d186fa8e2f 0xe3c171889293f7 0x1cb41d1865285c7) (w 0x280e17580329403 0x281613d82771369 0x1514020831d00a5 0x1e6a503c13d0286)) (q (w 0x26d2504c2b910ea 0x26ea505c233045a 0x55449a4a0d8922 0x274e28a89d2926b) (w 0x11bc1648193031d 0x28461728032941f 0x1dac30d817b0d0d 0x284e42b845c8ed7))) (q (q (w 0x3a200ec01d0065 0x25cc30f4a15812a 0x285e27782c492e7 0x286615c82bf079d) (w 0x129a231c2ad08c5 0x10ec3dc44a788e6 0x24b628c892c8f73 0x26a2063c0cf018d)) (q (w 0x139445740cf8ed6 0x22be0c589c48ed7 0x253a493c2bd124d 0x484023494f8a92) (w 0x229e40588a6808f 0x27d21a5c2a30695 0x60c50649a98316 0xbfe09082fe938b))))) (q (q (q (q (w 0x261a4a7c51f129d 0x62c4ca498783b2 0x25c60bc8970932b 0x27d6001855f00c1) (w 0x283645c84f90995 0xa5250dc2410529 0x18e210ec21d04f2 0x199250ec70d065e)) (q (w 0x207250fc619065e 0x6440c74a218572 0x11c423984b09447 0x6640c8880e944b) (w 0x125e5108496944f 0x1982144c1c10511 0x70414c4a2182da 0x28ae022814a9453))) (q (q (w 0x1432306c43d0c19 0x7e42864a2d890e 0x28c65028296945f 0x1fba39dc73b031d) (w 0x243c780c7087e 0x1c6c4a88710818f 0xbdc1ef47118e5e 0x1e3e28a89028e5f)) (q (w 0xe4a2fec5fd0a09 0x20408e490386ea 0x23943d4852a9467 0x28de1788034946b) (w 0x99e1338265031d 0x151251cc0c50419 0x6541644a3b8946 0x1de20cac1d7141a)))) (q (q (q (w 0x63a506c4a31096 0xdd427b4a3d88de 0x28fe28c854089ef 0xb8442a484b9096) (w 0x21561c983990fde 0x26d2520c3a512a1 0x832521c1f104e6 0x125c4dd4a458102)) (q (w 0x17a62f48834892f 0x23361ed88cd0a55 0x8541d280a50ebd 0x291e0e682028ebf) (w 0x292628c826f04a5 0x2682168c43b05a1 0x63a4d0c383019a 0x145c2a14a4b8c9e))) (q (q (w 0x293e39c818e949b 0x63a528c43b0df9 0x3b43344a538e06 0x13ec4d2818e94ab) (w 0x269614a827904fa 0x143252bc5390961 0xce41624a5989be 0x124452b829494b7)) (q (w 0x2694248850d134a 0x1c162558704934b 0x63a52ac0f914a9 0x271a52bc4730946) (w 0x21ba274c50b09d2 0x28940c74a5d85ee 0x8ce119822d14bf 0x1c0ce49a5934a)))))) (q (q (q (q (q (w 0x2442e8022833b 0x21763db89a48047 0x192605880a10c91 0x26960b8816d0c2d) (w 0x50c09e804100a5 0x298e25586ba94c3 0x12ac3844a658d8e 0x12ac3234a678e7e)) (q (w 0x29ae1d58a698ca6 0x29b63a084ab0e15 0x12ac37f4a6b94d6 0x29c600281b894df) (w 0x1962537ca6f0e59 0x1bf2539c0f301f2 0x29de3428a7580ba 0x1af253cc0ef0cbd))) (q (q (w 0x29ee320867b0146 0x192431f80a30d49 0x1a9629984b08c93 0x63a53ec729031d) (w 0x1a9414c4a7f8e6a 0xc3442a83ea8d4b 0x1ee2186c43b06ae 0x4921f5c2df05ce)) (q (w 0x8123dcc00d001e 0x27442a4a818162 0x8440af828c90ab 0x2e406180109507) (w 0x4e40288428950b 0xd2425f4a87827a 0x11d4238850a897f 0xaac15b88a69513)))) (q (q (q (w 0xff451a48a7855a 0x8dc5294a3584c6 0x75c2664a8b845e 0x2a3e4ab83dc951b) (w 0x2a4638a84ab0df5 0x94a24fc5e5093d 0x12c09c45e583a6 0x6060c085e29527)) (q (w 0x26ea2f1c20f0401 0x18a254ac9e5038a 0x7343c04a9780ba 0x2a662c5824a8f03) (w 0x2a6e05a80fd0295 0x2a7626988b906bd 0x219a1a5c2d90695 0x233254fc87111a6))) (q (q (w 0x143a466c60b0fee 0x2622550c4e3045a 0x8441014989845a 0x2a96056854c9547) (w 0x1c400b82d90b45 0x14ac185803906de 0x4ac0a384490896 0x15643ca8609025a)) (q (w 0x9242c8858b0ad6 0xb6612e80ed080e 0xc2e07c83f90b09 0xdbe0f581e90529) (w 0x128c2a288ff11dd 0xbc417584b48b0b 0x37c00f8826954f 0x2aa60f881f701c6))))) (q (q (q (q (w 0x1b2555c8ff0fb1 0xfec4b14aad805a 0xda61b484dc955f 0x116226ec1c11475) (w 0x27621dfc911077e 0x2ac622c845b0782 0x150a559c1c10509 0x211a55ac51509be)) (q (w 0xa6a55bc5970b16 0xc641624ab9834e 0x2a9218cc4b31026 0xda42604aa5814e) (w 0xa962fa82a5097a 0x150a1b4c08903b5 0x177415244bd89ca 0x17761a0845a854b))) (q (q (w 0xc622fac6490d05 0x1ed422c431986ee 0xfe407c88cc8d07 0x247a3e2c0f90f8a) (w 0x233625984b5094a 0x233419cc33913e1 0x27c60cc82c8923f 0x2aee244833f0969)) (q (w 0x1b6a55ec2130519 0x2b063688abf8956 0x17e414685250a05 0x2b0e0d989ba8a4b) (w 0x1c2a562c05d0e19 0x112422583a1065e 0x2b262558740958f 0x3ee001856501f5)))) (q (q (q (w 0x159605887d31129 0x5023e9cac50c71 0x98c3324ac58086 0x196421e86689597) (w 0x19d633a8407159b 0x1122567c1c913c9 0xe8431b4ad18742 0x2532563cac70892)) (q (w 0x2532569c673143e 0x2b4c2038747143a 0xbc40194ac7958e 0x2274256873485e3) (w 0xaf423886ef0e06 0x3bc10c46ef88de 0x1cd62a487e88433 0x1fa6417896b0c7d))) (q (q (w 0x214641788510c85 0x17f24b5c4ab0ca5 0x29431e45fd87f2 0x28fa569c3830c92) (w 0x143a51fc47508e6 0x12ca56ac4eb045e 0xfec10c4ad78946 0x15241398a3a8433)) (q (w 0x2b6e43b844c95b3 0x1f2a024c0491209 0x152416082c30856 0x1f41bf809a8583) (w 0x2b761bf807e920b 0x23e62a4826d11f1 0x16aa169c2d30729 0x242a56fc4050802))))))) (q (q (q (q (q (q (w 0x28ea485c3a10426 0x3cc3324ae18506 0x11a427f4ae38dfa 0x1743164ae588da) (w 0x2ba6243851095cf 0x2bae15682a70901 0x1a2308c6110b85 0x13c09f4aed80a2)) (q (w 0x2bbe0f7818e827f 0x2bc600280070249 0x144209fc283027d 0x25c09d4af38922) (w 0xa0409e44138826 0x120c4874af5812a 0x1a0421e86fc921f 0x2be605d880695ef))) (q (q (w 0x2bee33282f70cdd 0x2bf633c843d0d4d 0x2bfe0b9817b0c31 0x143a579c23715e5) (w 0x294a580c22f09c6 0x1c2a581c66504da 0x1aa582c6a30426 0x5cc3324b0780a2)) (q (w 0x7341a484c09613 0x12c40e489ba9617 0x1d0c1fc8720961b 0x13241b484ca961f) (w 0x6a407343698a92 0x12b436c41a9844a 0x56c33042258da2 0x2c4e25586d09623)))) (q (q (q (w 0x12c258ac4a1116d 0x12ac3964b178392 0x1d0c42e87409633 0x56c0b286189637) (w 0x7ac0fc84ca82cb 0x1742ec44cb8a92 0x9961328982963b 0x186a58fc2791305)) (q (w 0x21f20b2c1651322 0x164c259499182b6 0x18e402e86928b27 0x1a1a591c70d1643) (w 0x55c3354ae795ce 0x94c39a811c964b 0x59c0b08642823b 0x59c0bc863c964f))) (q (q (w 0x5840ad863a9653 0x18f40b686589657 0xeac3854b2b9656 0x1c740c74b2d8c8e) (w 0x2cc61108958965f 0x1862599c631031d 0x26964d2863b02ee 0xc3a59aca510df5)) (q (w 0x1c3259bc6471356 0x199259cc665080e 0x5b43364b3b82da 0x63a59ec18f1496) (w 0x12541e74b3f84f2 0x145452c87e112ee 0x2d061898428892b 0x13d24e4c9c90d7d))))) (q (q (q (q (w 0x26ea481c8091206 0xe4a5a1c1830916 0x131e0628a39098e 0x28e6385805d0c6d) (w 0x2d1643e874f0cd1 0x1c525a3c66d031d 0xe8c3334a019402 0x175c33746678c76)) (q (w 0x454405830c8baf 0xa6208ac51b06ae 0xbac01a4b17962e 0x28da5a4c06700d6) (w 0x7ec4824a378362 0x2a3628e8a8c920b 0x2b4a4d0c0bf1341 0xaf44f14ad383fe))) (q (q (w 0x31e00680c693c7 0x24e23c5c4390f15 0x146c48449398a3a 0x2d2e21c85dc9213) (w 0x282233ac5230ce9 0x6145544a098566 0x203e512880e9553 0x2832174c2bd05d1)) (q (w 0x14644254a0d8312 0x60623581809097 0x233216cc15b05b1 0x62c48f48cd8316) (w 0x6560c28194923f 0x31a2c2c18b0b09 0xaf450440c7801e 0xc3628d830c9413)))) (q (q (q (w 0xc62174c2e705d1 0x56c10c4319944a 0x1d860b987608433 0x16120cac51d0329) (w 0xaec4ee45858506 0x2d360e2818e93bb 0x285a5a7c0f30d55 0x145c3ec85430afa)) (q (w 0x10344624b51831a 0x2d5615584c896a7 0x18625abc8c10f5d 0x220c31e4b5982ba) (w 0x21f60aa887c9107 0x2d625adc87508b9 0x24425acc88302aa 0x2d7e22c8b5d8782))) (q (q (w 0x11d41618b530f95 0xe843604b538a2a 0x17431c46bd8d7a 0x2d8e5128b4c96c3) (w 0x1bfa24bc497101d 0xca407c72b095a 0x12b43194aa7954e 0x18b4592868696cb)) (q (w 0xa2414c416582ca 0x280c074428990ca 0x219452f4b2588ba 0x1c62111ca290446) (w 0x1c8238cc7330742 0x19aa5b3c71f0952 0x17431a4b6982aa 0x924467896296d7)))))) (q (q (q (q (q (w 0x922467c58b0f3e 0x5543384b6d81da 0x215c4124b6f8caa 0x209619b87ef13b2) (w 0x186a5b8c9e30589 0x2d64441865902d2 0x2b7c02b85549107 0x2b7e59b868080af)) (q (w 0x188235ec6bd0d95 0x2d6635d8b3780ba 0x1a3a5b9ca390d21 0x70c5a44b7596d6) (w 0x2c9c594867c96ef 0x2de60bb86229653 0x2dee35b81790c81 0x190a5bec21b0ca9))) (q (q (w 0x2c4433e4b7996f2 0xd461a884cc9623 0x2c440b981670cb1 0x1b440b386809623) (w 0x1b640b3868c96ff 0x38c41380de8d1b 0x1eb40b385a48db3 0x43c08985ac904f)) (q (w 0x5f40bf84c09703 0x5fe382873c82fb 0x1c1625484ad0e0d 0x86c430417f82fe) (w 0x2e1629e8aaa9707 0x25fa044c089112d 0xb9407241ef83de 0x96412540e585c2)))) (q (q (q (w 0x5ec0bc861685cb 0x25fe0b985a8912f 0x2bfc33081710c45 0x1a2c0b386d695ff) (w 0x1ac0168a5a970f 0x3402588170826 0x163412d87c48827 0xa343b182488f8b)) (q (w 0x191a3b1c59d0b22 0x145c2be4a5b82be 0xd4627283509713 0xe3a5c5c35b09a5) (w 0x12ba5c6c2ab054e 0x12ca257c47108e6 0x17fc4234b8f894e 0x2e4612a88468bff))) (q (q (w 0x185a2facad30be9 0x5d430c4b9382de 0x2e4c31d4b9582d6 0x2e5e26b879c9727) (w 0x1e721c8c2cd0721 0x1444285820f09aa 0x2e6e24383b89733 0x2e761b9837b099d)) (q (w 0xa6c14c82410f25 0xaac007899a8483 0x3241a94793855a 0x421a9c9d10246) (w 0xd4c07e8151019a 0x2e4e5ca8b9286a7 0x14542a4804506a5 0x214434f43538a3a))))) (q (q (q (q (w 0x266423e8b9c972b 0x2e7e438817e9333 0xd4c5d0c549029d 0x2e8e25585ce86a7) (w 0x17430c4ba5900e 0x1d0c255870c974f 0x19a44f7866e9753 0x1fdc125825d0cca)) (q (w 0x29545a285710b1a 0x152423283969757 0x2eb65d587fe872f 0xe4c04e83f31755) (w 0x14544e883730ffe 0x18625d5c3530a92 0x28f25d7c16302b2 0x2c9423c822b162e))) (q (q (w 0x2b043bb83d5173a 0x2eac44180b9175e 0xdf41a9851d0ffe 0x224c43482c30046) (w 0xd041b9838f0726 0x14544e8843108ba 0x1f4c3fa44318a92 0x145422e83410862)) (q (w 0x2992218c3530a92 0x220c591851d175a 0x19ba23cc5150682 0x1fd633287778956) (w 0x299421880c508f1 0x27441b98393013a 0x14542a483f308ba 0x18aa218c3530a3a)))) (q (q (q (w 0x3e41ed447980ba 0x1a2c02e863093a3 0x117443383410e06 0x15241a98431083a) (w 0x10c618987a486a7 0x246417183730852 0x96c4b8870b1732 0xfcc37f86d10c8e)) (q (w 0x2c5e1a985150a92 0x194c5ccc25b12e1 0x2e7639686db0e82 0x27745a04bab8956) (w 0x2eb62a4878c9683 0x157612d885b0ab9 0x2e3a42dcbad1755 0x26840a84b8f9186))) (q (q (w 0x1b44385825b12e2 0x230442d85490dfe 0x1524465485b8a92 0x157617b855c92e3) (w 0xfcc5c78b9f10b5 0x216e28a8353085a 0x23041c980c91331 0x216c189842906e6)) (q (w 0xd4c216854912e2 0x216e28a8ba90a2a 0x1bf407c8b051061 0xe5a4b8cb9f04b6) (w 0x152406284c70452 0x1a044b886d0898f 0x26662558b7492e3 0x25c24d0c4ab0e41))))))))) (q (q (q (q (q (q (q (q (w 0x26660678b411332 0x19f43488b990c79 0x131c5d54b758d0e 0x63c1b988cc975b) (w 0x21c4248885f05c6 0x26642638b17175a 0x216c2a483f3019e 0xd4c5a084af096a)) (q (w 0x2d042168b8f0a2a 0x1454591851506a6 0x28dc034499990b6 0x7cc0f88a8715e2) (w 0x10a4287831b0472 0x124417183730986 0x15241f98bab10e2 0x25c44cc842d0a3a))) (q (q (w 0x145425a835310b6 0x96c1098830946f 0x12ac35786db0e82 0x20c63ff89a101f2) (w 0x26dc527855d165d 0x130c48f850f045e 0x1244171834506e6 0x25c451b883110e2)) (q (w 0x216c2a483f3096a 0xc2c37e44c39332 0xc2c396455d8dfe 0x1ffc2ae89a114ba) (w 0x10a41b98393013a 0xfcc261832d0626 0xd4c28a885b0a92 0x130e5bf86fe8617)))) (q (q (q (w 0x157639681670db5 0x130c418c7ff0956 0xd4c42d830b12e3 0x26861b9891e8617) (w 0x124442f82e3136a 0x15241f98b7510e2 0x192a51bc4b5098e 0x1c6c39286d31732)) (q (w 0xe5c5ce809d14ba 0x26840c74397898e 0x21c4248885f05c6 0x15241f98b17072e) (w 0x28dc25784b5098e 0xd4c42d89990616 0x1b540af864c85c7 0x131c51b82e31652))) (q (q (w 0x266442d8353096a 0x130c58b42e38616 0x31444f8b9d0956 0xdcc1bd83931126) (w 0xb8c189833f0852 0x14542a483f30616 0x3164cc885b06a6 0x26ec171c1af031d)) (q (w 0x230c14d8a2510ca 0x1e94214430b8a2a 0xe4c2258373065a 0x21bc3cf809d0ba2) (w 0x1b8417b81671146 0x1a4c3a1870d0e4e 0x216c18580c50e66 0xd4c216854907e6))))) (q (q (q (q (w 0x5ec31340c58a2a 0x18d2185c6ff0da2 0x172c3b1435382f6 0x12be2ae868e872f) (w 0x31628e80c514c9 0x131e34281590cd1 0x198432181550cf9 0x1c9e0af863a8d27)) (q (w 0xbdc079825d151d 0x31422a83188f4b 0x10a4189831890b7 0x3141bb851510b6) (w 0x1b6c0bc8652818b 0x21be10a899290b7 0x1bd24ccc15f0d9d 0x28de37289a18956))) (q (q (w 0x1e6c12f40c5818a 0x1f8e06287e294bb 0x1d3654180a10e99 0x152a547c05d0c45) (w 0x3144764b17818a 0xae415d842891db 0xd4e1a9872c9647 0x225c32681750c59)) (q (w 0x1c8425586fc912f 0x112c2c985d296eb 0x1b4c315825b065e 0x24a22c9ca510e36) (w 0x2dfe3e28a518b32 0x2daa5c7c6ff160a 0x6645c74b998956 0x5fc56088711732)))) (q (q (q (w 0x33c58b85930ffe 0x23b406283f31682 0xdcc21445938fc6 0x127425984cd0626) (w 0x14ac29681cb09aa 0x1e7c2ad86090492 0x157407c89ef0b9a 0x247c4dd431387e6)) (q (w 0x29425a0c487117e 0x1abc3a087c50426 0x6645c784ab0e5a 0xc4c26147c582fe) (w 0x2b0412d87ff0f8a 0x164c0bf8b4116ea 0xc4e47687e3018a 0x28f22c9c86514f9))) (q (q (w 0x10bc266836f1186 0x10c4214837306f6 0x10a6216817f1686 0xb4e003808305a5) (w 0x1f8c18980c50851 0x27443ff43139752 0x1f1619e845c8853 0xc62393c1590e4d)) (q (w 0x31440588ed8e92 0xc4c405cb17071a 0x1a040b186268627 0x216c3964a518da2) (w 0x19ac0ac868690b7 0xd2a588cb110daa 0x112c224807106d6 0x15643ca812b168a)))))) (q (q (q (q (q (w 0xbd412585910ad6 0x255c539842907ba 0x1c04332870704b2 0x664357407194e6) (w 0x165c146821305eb 0x10c4162837b119e 0x1d0431a82591576 0x1c4255805d0cde)) (q (w 0xfcc56087ff14de 0x3141c18a730972 0x10fc21b83130582 0x1f240a3407182fe) (w 0x157c03280608583 0x174400182910896 0x17343cf80370b3e 0xd141ad89d1100e))) (q (q (w 0x27405380ad072a 0x2c14351819b0582 0x1a0407c86970dc6 0x1bfc21f82cb0332) (w 0x1b44477817f086e 0x1c418983f30e06 0x2aec4774003962e 0x12ac02e87390c6a)) (q (w 0xc03883130ffe 0xe0bf8b17087e 0x10fc21b8abb019d 0x23c05c80e080c3) (w 0x23bc030817e80e3 0x2c441898a6f170e 0x2c5c21b843f0006 0xae449f400396ea)))) (q (q (q (w 0x225c5bc86d480c3 0xd2e26f889e8597 0x24041adc4310855 0xd2e21b834b0592) (w 0x2a241a5848f11dd 0xc4c00184df0a16 0x55c2ec4003962e 0x20c23f83948697)) (q (w 0x10bc1a8836f03b6 0x31421b84310856 0xb4c26940838486 0x31404182c91336) (w 0x18621b80610486 0xc030837306b5 0x23ec58b84370626 0x10ba030c3130006))) (q (q (w 0x10dc218842b13e2 0x20e0308b17018a 0x8745128585031d 0x314030827f1092) (w 0xe18980030106 0x1b42030c3b30f69 0x202c00140839612 0x76e07988ce8007)) (q (w 0x8762e6855b0499 0x19fc07c86f513de 0x1e4c26980c70396 0xab415586e90dca) (w 0xfcc1c182430006 0x5ac32c4003818a 0x31e34987270c7a 0x10b213fcacb0e19))))) (q (q (q (q (w 0x86c32542d38fc6 0x19940aa86468627 0xdae077893486b7 0x1db21b7c1d51365) (w 0xc53243b3836e 0xdbe1b782528007 0x42214c5890409 0x11fe084842d820a)) (q (w 0x2c0c2afc4ab149d 0x9c413681270326 0xc0cd847f0766 0x24da169c0c505a6) (w 0xb4c0bf456b88fe 0x1a4e082847c85a7 0xece0db842d0765 0x201a216c1090d25))) (q (q (w 0x42084c109020a 0xddc4494693836e 0x76443d472786e6 0x10c4215835103aa) (w 0xc16980c5144a 0x186a0ecc17f0fc6 0x1bfa1a8c65902de 0x59c34840838106)) (q (w 0x66c1d944318e62 0x314001817f04ea 0x63a001c2d303b2 0x2d3425940c5834e) (w 0xe51b800283b3 0x23ca169cbaf06a1 0xd4600188930e4e 0x112a393c84f0e15)))) (q (q (q (w 0xf743cf85d10646 0x258442c47318652 0xd4620583508edb 0x19e23e4c2ad16a9) (w 0x21322fac6490bea 0x1e8c4b1411b8236 0x51c3a78a788c93 0x202e53a862a8fc7)) (q (w 0x13da424c43708b9 0x13de44f8ae903ea 0x8e2426c04b0275 0xcd458a484f83ea) (w 0xc6618c845c9127 0x1444287848f0b61 0xd9c03c85a28b63 0xdb403985a280f3))) (q (q (w 0x364039814686cf 0x1140a74073813e 0x4ce0998068813f 0xdb622c812f01c1) (w 0x168e02580ff0275 0x2a32467c87508bd 0x57432148f3868a 0x135c3e888609203)) (q (w 0x135447947d19482 0x33406487ac91e7 0x43c08c8440927f 0x1bfc21e8ae68233) (w 0x734076856492af 0x124624884e89337 0x113c274c4530ed9 0x254a248c5490922))))))) (q (q (q (q (q (q (w 0x7c42a1476d8b82 0xb1424989c693df 0x17fe2ff84be8927 0x1b924f8c5c707bd) (w 0x24006800f163a 0x29e656e80e294eb 0x2a3625181c10a8d 0x27c607789f11121)) (q (w 0x1dca565c2ed0a19 0x71a3b9c5470a0e 0x121c57541c78016 0x2b9e3f48b9495bb) (w 0x1162584c40d05fd 0x1f143414b158846 0x2c7604d80e0962f 0x1a0a5a0cb8d0dcd))) (q (q (w 0x2bac44e46838f36 0x17625a6c4870f37 0x27925aac00d001e 0x22645298b798946) (w 0x29325c3c89f09d6 0x12a437a4a4d8fb2 0x2d143f186be8953 0x2e1e5c3817e968b)) (q (w 0x1d3258bc439162d 0xb7c240474d82be 0x2c14368489d913a 0x236e1d288da971f) (w 0xc3a5cac1cd0d45 0xa343a88b9982be 0x57c2a4859f0aee 0x2e760ac86648ea3)))) (q (q (q (w 0x13324dfc549137d 0x7ae2a481f903d6 0x1b249bc51d126d 0x9c0344bab804e) (w 0x282412f8b5e975b 0x2ec61fc8448975f 0x4ea5d9c48b0969 0xdf404d4bb5811e)) (q (w 0xaec1738b1c8137 0x28be0f88a2e85cf 0x213e285884f0a21 0x22e404383e506bd) (w 0x754265825309a6 0xf1c3e2435f8a3a 0x22e655887b509a7 0x27863da841b13c1))) (q (q (w 0xa520d1c1a30aa1 0xf8c2664551834e 0x14740c281d506de 0x12641ee43e3930e) (w 0x20e44d649878a5a 0x9c4136818e9073 0x1abc1a4872e9563 0x2c7635886a70d46)) (q (w 0x269c52384fd097d 0x1f342e685890162 0x13f61a485c90bda 0x16aa3b3c7670da5) (w 0x21e21cfc39d073e 0x1f6c4a845ab8bf2 0x15e23edc3a3089a 0x68400981bb03ca))))) (q (q (q (q (w 0x36c148807301b2 0x68619d840a8027 0xa320ddc1590d29 0x131c36940138026) (w 0x1d0c1fe866e83cb 0x1b2c10986b6898f 0x21e6077866e8af3 0x79635f81e50ecd)) (q (w 0x1b523b3c265031d 0x12ec1c349a7964e 0x15cc3a987cd0a06 0xe940508565126a) (w 0x1f1e3e38a46926b 0x2ede0528b278712 0xcac1c44bb9874a 0x238e04088e29777))) (q (q (w 0x16d213ac2751175 0xa403448bb8b76 0x1a625485a68053 0x1934343815f134d) (w 0x15541cf44a99652 0x140268b488b4f 0x24264848002809b 0x10bc26483e11189)) (q (w 0x174529442f8a92 0x1bea264cb33136a 0xf0c11c49a7887e 0x247c27088bf145a) (w 0x2a7a1e1c1830312 0x207c0c744e18316 0x219c1e7491f834e 0x2ba443883791026)))) (q (q (q (w 0x1a8454fca25145a 0x83c06a83830332 0x6643594b298422 0x2ca6108821b1652) (w 0x2ef61d180a50711 0x12ca5dfc8590a21 0x296c3404bc1838a 0x247c51e87e694b7)) (q (w 0x69c0eb851d0382 0xaac2bf47e783e2 0x24da5e1c01108fa 0x1f9e0eb820d0fce) (w 0x24de206885713d5 0x188a4f5c2310525 0xb4c330867d02ae 0x9d628c827485a7))) (q (q (w 0x2e22217c909085d 0x240344b89882a 0xfc621e83f080d3 0x2d4a270cadd09c1) (w 0x14741d94b5388de 0x15ae28e856a8767 0x1e921b7c51d06dd 0x289447647a587fa)) (q (w 0x1360c1804c91db 0x276a1dccaeb0771 0x2bac44e49db8fbe 0x16c615585b0913b) (w 0x68a509c4371425 0x8545dc41a388d2 0xb9e17582e688d3 0x20921e1cadd0785)))))) (q (q (q (q (q (w 0x12843b94825886e 0x1e615180788ee7 0x2dda151c437126d 0x145c58449378306) (w 0xd465c683509613 0x1a25dcc4391629 0x147c1f84069801a 0x12460c3849087e3)) (q (w 0x104a5cdcadd1735 0x10d4584410b8216 0xd4621b83508827 0x26ea01dc03b01f5) (w 0xf0c4dc40fb890e 0xb221e1c9e510e2 0x23741c3448d891a 0x26e61d089bc91bb))) (q (q (w 0x2c26139826f1479 0x150a41fc83f0cf1 0xb3c23e4bc59612 0x45418683990222) (w 0xe3a08ac3570876 0xd3c151438f898a 0xe66079866a8547 0x63a262c27912b9)) (q (w 0x3ea4aec26b147e 0x2dec36040fb959e 0xc4e189872496f7 0x2da65958b690c99) (w 0x2dd439884ab10f1 0x2f1e077873090f3 0xa6a5e4c1ef031d 0x230c3374bcb8456)))) (q (q (q (w 0x1b1a5e6c55d02b6 0x2dd439880f90366 0x16143374bcf8956 0x2f345e78b0f07f6) (w 0x29bc25586f516ea 0x15741fd8bc6979b 0x150c14082790cde 0xdba5e7c4ab09ce)) (q (w 0x3ac07c86c704da 0x1ce45ba873110f2 0x21942ae47398956 0x293c5e78b0f0e72) (w 0x2dd45378bcd0326 0x10ec2a484ab02fe 0x10fc3ff8909086e 0x1ce643284c28abb))) (q (q (w 0x17f2265c47b0995 0x260c14a8b2d041e 0x120c2438a6d0996 0x132e5d4817f1376) (w 0x11ec0cd8b8b0021 0x294c2a481d5036e 0x5fc2ae86e50326 0x17f45bf86ba8bfb)) (q (w 0x26ec2438199160a 0x132c3688ba90a92 0x5fc0c98a530e72 0x10ec37e84370dfe) (w 0x132e2ae843f0ffe 0xfec0ed8b051045 0x1aec36887e10332 0x9e40f8838d0cca))))) (q (q (q (q (w 0x133412a828104de 0x132c27381ef0a86 0x10fc2a48a530e72 0x1bfc21d86fd1212) (w 0x15740bf8193086e 0x112c1968bc083b7 0x222429341ef8ba6 0x228c1a28499049a)) (q (w 0x16343fb860b13a2 0xfe42a480f903de 0x56c461866483df 0x6cc35d81ef0986) (w 0x1c1c0ed84dd1752 0x10fc3ff89090a92 0x157437f843b0dfa 0x1040a141db886e))) (q (q (w 0x1b2a08fc125023e 0xe52092c6410436 0x1aea0f7c2cf0042 0xb3e34086fd01f2) (w 0x14fa1c6c0f90e5d 0x10c436f44cb9266 0x137641f86908863 0x47229fc5790d39)) (q (w 0xb7c1a1411d8a92 0x12c425a84a10672 0xde427c455d854e 0x2ad40e488a086f3) (w 0x15e610989288393 0x1b44323825b0e99 0x17f635182cf0d76 0x283a397c3f90e19)))) (q (q (q (w 0x2e404547398306 0x197c13186cc8117 0x139c4f942639002 0x47e08f813c8d9b) (w 0xf7a397c72f0df9 0x20061a481cd043a 0x257a411c03100f5 0x18b241fc3770e92)) (q (w 0x2bfc33586d502de 0x2226013893c90f3 0x232646483411425 0x1482484c25d0495) (w 0x20fc49249338006 0x1e8c4234925890e 0x127441047a392c6 0x208625a84b30906))) (q (q (w 0x16a24afc34910d5 0x34007867f0696 0x208c3da434b8012 0x6140c3823110ea) (w 0x208e20f841b0846 0x1b9e37384371681 0x206e0e6881b097d 0x11624f9c2590cdd)) (q (w 0x24408e4a0f8872 0x2bfe03d80e900fe 0x29de21a843914ed 0x1ed453b8aad0c55) (w 0x114421a871d0dd2 0x39c0f980e094ef 0x19f407982e4955b 0xb962c586590cf6)))))))) (q (q (q (q (q (q (q (w 0xf741a483290e11 0x1fd43cf80ef07b6 0x1fd25a0c42307e6 0x238c08e4b7f8846) (w 0x2e2e228806c823b 0x3a403d81f715fd 0x4762a4811c83ef 0x2ab403f812f04a5)) (q (w 0x34a03fc54901c2 0x238c08e82090042 0x4760fb854900fe 0x7dc08e81a71485) (w 0xa340468790823b 0x9642cb85670256 0x47433d82e501e6 0x10d421b86590cfa))) (q (q (w 0x29dc227841b07e6 0x108c21c8b8b05a6 0x840cc80d2811b 0x39c03d809102fe) (w 0x10e4227841b01d2 0x76203dc4370846 0x1f7c0f98451034e 0x108c0f98ab30a92)) (q (w 0x1a7c34a869c81a7 0x83c1058a810cba 0x15cc2b785570b2e 0x34c070809d0fc6) (w 0x113c21b8a9100f6 0x10e45c582d314ee 0x132203dc08d0846 0x3bc0a3809d155a)))) (q (q (q (w 0x69c169856f16fe 0x106c22781f70366 0x1ec21c84350846 0x23653b8b8b011a) (w 0x28fc03f8a33123d 0x26da03fc1f70a92 0x1fc12a81f1051a 0x6cc0db808d0b2e)) (q (w 0x1ec0fb820f034e 0xb4c227841b086a 0x1ee21184391716 0xb9403fc5970d29) (w 0x23632c867d0cf6 0x34e0778a730cbd 0x1ed203fcb4100fd 0x1ed2074c6cf0dae))) (q (q (w 0x476211866d0cc6 0x4ae36186b90f69 0xc4016802b154d 0xc621b86ee8057) (w 0xac0188a370f69 0x34c35f402b80f6 0xf542ca407b94aa 0x208c52f412f8f6e)) (q (w 0x1edc0158b1f025e 0x14f4259402b8056 0x1b2097c4510532 0x2ca434a402f805e) (w 0x1b7432a86710d92 0x165c0bf83db0692 0x2d142b8856f0fee 0xfcc21b8a9101a6))))) (q (q (q (q (w 0xac21c812f018e 0x51a069c4350846 0x3bc3fa41d991ae 0x766533834903b2) (w 0x34c0ec87131365 0x4bc06383f3086e 0x7de211802b0872 0x29a2104c4371521)) (q (w 0x7dc104820b8146 0x2dd421c87ff0056 0x64c0bf41f7886a 0x2b5a0fbc1f70413) (w 0x7dc5a9818f08a2 0x1f2424942e5886e 0x106c2a484b30a6e 0x7dc5a98451083e))) (q (q (w 0x21b20fbc43705ca 0x7643ff42e589be 0x31c54885f516ea 0x13260cc817e83b3) (w 0xfcc21a843703b2 0x108c0158439025e 0x76427383e283b3 0x7dc0c6843704de)) (q (w 0x1f240c689e083b3 0x7dc27388c50592 0x152420d8435086e 0x236046868487c7) (w 0x1c8c353899b0d7d 0x83c04680d30cd2 0x10d459889590bea 0x10e409780c7089e)))) (q (q (q (w 0x2a440fb84230056 0x7de1f1843703b2 0x1c8c39289350d4d 0x1ec06986690c96) (w 0x10d42fa8ae7011a 0xac21c812f018e 0x10dc0ec8a910846 0x792227c1f707c6)) (q (w 0x10d40698b450e96 0xac21c812f018e 0x14de1f181d90846 0x192c321807f0c75) (w 0x10d429b80a314f6 0xac21c812f018e 0x10dc0ec8a910846 0x9641cb407f87c6))) (q (q (w 0x190c31d834907b6 0x2740518a7b0c96 0xe5e03d8a91018e 0xe5c06983130da5) (w 0xfcc21b843900fe 0x764097802b0846 0x113c0fb843507c6 0x1a4410d808c81a7)) (q (w 0x236063863d0cfa 0x34c3a28b7d0db9 0xf8c0fb808d00fe 0x108c015812f03b2) (w 0x179a015c4350872 0x494339807f84b2 0x2a42046c21b1522 0x13a43f0407f80fe)))))) (q (q (q (q (q (w 0x1f2c35c86c901a7 0x19c2092c5490056 0x49403f866301a6 0x2342a4802b0f96) (w 0x1b2a03fc20f086e 0x135443086730376 0x9544018543156a 0xac2a4807f051a)) (q (w 0x15bc2cb85730ea6 0x1ec21b8a91061e 0x1fe21c80c7086a 0xe6c1928b870e15) (w 0x254452083df0716 0x664353408d8692 0x79425682110e3e 0x28c03f808d0dfa))) (q (q (w 0x15cc3e685710fee 0x2a44187856f0b2e 0x31c21a807b086e 0x28c046407f8872) (w 0x15cc3e685710fee 0x34e21b8a91061e 0x1fe534807f1581 0x1a8a092c193149d)) (q (w 0x7660bf812f8332 0x10d437e87090bfe 0x5fc2ff82f483cb 0x79425587210e7e) (w 0x135421b8a91086a 0x7962a4802b0a86 0x7de25589f31581 0xc3e33282590da1)))) (q (q (q (w 0x10d403d81e503ee 0x12ac36341e58872 0x7960f28a6483ef 0x66458283c915d1) (w 0x165c0dd817f041e 0x10d403d86651532 0x73441543138872 0x299c17a80b1108e)) (q (w 0x12ac12a8a9102fe 0x10d403d84370626 0x79412a807f0872 0x1b3a0f2cac114ca) (w 0x276446742f582b2 0xbd617a86628627 0x61451187930925 0x150c25084e50306))) (q (q (w 0x6140c182850a8a 0x7942a4802b0f96 0xe5e1a088ce850b 0x22541ef83290d45) (w 0x26021f1c5590b96 0x16741468b8f0426 0x2dd45368ac107c6 0x16c41cb82d30332)) (q (w 0x9540f88875068a 0x150c3e484cd0592 0x63c5e484e70f1e 0xac3e584a10946) (w 0x1ec21b8a910a92 0x79403f8439086a 0x289c3c9407f850a 0x228444284b310ce))))) (q (q (q (q (w 0xac3e581e500fe 0x10e43ff407f8a92 0x16aa03fc07f03cb 0x219c2594285874a) (w 0x1edc2a8818e87c7 0xac03f84c50f96 0x14e41f1444f8a92 0x1e4c3e584e5089e)) (q (w 0x1524015807f0446 0x88c39c836887c7 0x1f2c1f184cb031e 0x1524015807f098a) (w 0x266c10a870a86d3 0x1a8c1ad864710ba 0x2a4433286bb0e12 0x79403f8223086e))) (q (q (w 0x22c4423435b86d2 0x155c2b8858d148e 0x290435943e38ae6 0x1f3411183e30d4e) (w 0x854540444f8ae6 0x155c22786b10e8a 0x113e111887d0ae6 0xd2427e897508d1)) (q (w 0x19a433886730cba 0x194a227c223089e 0x19541a484fd071a 0x113c325863f0cae) (w 0xda40f2807b1522 0x10e411185f5086a 0x21741ea835b086e 0xc9c4f8438d80fe)))) (q (q (q (w 0x1a741a481550f9e 0x1afc364865f13ee 0x2a4442e838d0c82 0x79403d8223086e) (w 0xd6c21a83690872 0x1fea193c07f07aa 0x152401587cb163e 0x12fa1c6c32700fe)) (q (w 0x17ac2c688471076 0x27c417b86c6889f 0x197c34e81550692 0x79432086bf0d92) (w 0x88c5488369086a 0xe341ad843700fe 0x113c2c1820685ef 0x2cfc14b435b839a))) (q (q (w 0x2dbc160820f0f6e 0x152401587cb06b6 0xda421a81e500f6 0x88c2fa83271522) (w 0xe3421b843900fe 0x1f5443e432785ee 0xc9c334864b0e46 0x17d41b481e5086a)) (q (w 0x10e403f8223071a 0x2c72193c2f7086e 0x18fc32e887d0b8e 0xe342fa82f7064e) (w 0x88c0f2807b06d2 0x10dc548843500fe 0x2345ba407b8872 0x10dc548843514ce))))))) (q (q (q (q (q (q (w 0x15cc3e685710fee 0x23607c8b7480ff 0x4f203fc43500fe 0x2cbc140854303f6) (w 0x1743158191027e 0x3ac16780f90d4e 0x10e401584350a92 0x291434f42f780f6)) (q (w 0x7ec14b811f027a 0xc9e140854303ea 0xc9c4db82230841 0x2b02193c7cb1792) (w 0x64434f435b8f6e 0x2e641ad832711f6 0x10d42a4807f05ee 0x10e421b8a910056))) (q (q (w 0x20409e407f80f6 0x7d40fd820d023e 0x292c5e482810a86 0x2bc449b42f78f96) (w 0x185c0c882f7027e 0x190c325874f02c6 0xc941c5413f8446 0x15cc3fb87cd07be)) (q (w 0x3e41a4813f0ae2 0x191c325863f0caa 0x10e4015854900fe 0x10dc548843500f6) (w 0x4fe192895280ff 0x10dc548820b00fd 0x63a03fc4390ffe 0x82e366820915c2)))) (q (q (q (w 0x152401587cb00fe 0x8240c7407f80f6 0xac3e5820a85ef 0x2b02105c07b0a92) (w 0x113c2c1432782be 0x192c32a80f9148e 0xcac234872486b7 0x299c0e6856501f2)) (q (w 0x34a1b4c435064e 0x1b44167870902be 0x15241ad83690dfa 0x2b4c10588510056) (w 0x10d403f84371522 0x23ec21c87ff0872 0x69c11c40d380f6 0x2d340bf435b83fe))) (q (q (w 0x34c105843708c6 0xae42478bbe8417 0x1f2c1ad820b0566 0x23ec03f85490056) (w 0x82e06984eb00f6 0xa041ad8a2d02fd 0xac2a4820b0a86 0x1fc03d80d311f6)) (q (w 0x144189407f94ca 0xac3e58143140e 0x34e03d807f0a92 0xbdc2a4802b1475) (w 0x82e2a4802b0f96 0x152401587cb05ed 0x82e03d820b0506 0x34a17bc20914bd))))) (q (q (q (q (w 0x2542a187b909de 0x15240c4828115ea 0x1fc01584350872 0x63a03dc20b00f6) (w 0x5fa03fc5490f96 0x1fc24880d395ba 0x82e03d802b125a 0x150c189c4ef16e1)) (q (w 0x1f2c1048a5304de 0x82c2be86e500f6 0xd6e2a4802b02fe 0xc4a03fc20900fd) (w 0x297c13785430dea 0x1f2c2be817f0412 0x82c03d85490056 0x192a105c35b0956))) (q (q (w 0x1c3c36987251706 0xac137807e8627 0x564448435b80f6 0xda6347866f0d5e) (w 0xd6c2a184e700fd 0x2b642a4802b0416 0x2452015c02b00f6 0x296c368407b90ae)) (q (w 0x15240fa89ee80ff 0x25442de89628417 0x12e4493435b8692 0x1eec4a08386871b) (w 0xc5443844218b76 0x7c40c7444f93ca 0x2ad43f082e51512 0x145421284bc85cb)))) (q (q (q (w 0x124656e88a688d3 0xd9a249c16b0cd5 0x2d44b6436785ba 0x12f60a8814f0ed2) (w 0xbc2172c1c905c9 0x2ebc48041b18362 0xbc636b86cf0c46 0x185c3128631175d)) (q (w 0xbc6178815f02c6 0x132e1a484fd13a1 0x2f22272c4d7097d 0x1d2c3a744e98f96) (w 0x2143f345379252 0x75c2bf8a9d010e 0x1b5c0ac866c810b 0xb4c22e88250ffe))) (q (q (w 0x2c4406383b7086e 0x14f601588b88a73 0x14922a8c4ab0cc9 0x14962e185bb0b3e) (w 0x45408881171339 0x76c3034111861a 0x45e3cb8928822b 0xb1416f838f11ed)) (q (w 0x22fc44f81db096a 0x2b74512844f075e 0x10fc4e5430d890e 0x1596255869a871f) (w 0xb8a2b3c19b0b59 0x289414d886511c2 0x15f629182e39586 0x5fa2bfc2151071)))))) (q (q (q (q (q (w 0x4341344595890e 0x85410242698a3e 0x102c5af45b1814a 0x116a2dec4351412) (w 0x8a410643198632 0x171e1908758841b 0x179e43884871139 0xa622f5c4871529)) (q (w 0x93c12040fb81f6 0x297231fc2230532 0x16ec5dd465591da 0xee01d81468caf) (w 0xd5e53383571225 0x88c5868a1b1375 0x19c621b86068cb3 0xfae00183eb0815))) (q (q (w 0x238a342c2811645 0x27e2358c54904da 0x1f72361c39b109e 0x218a364c3f507ee) (w 0x1b5e46088cb071e 0x267c465809f10c5 0x292a36ec64d1656 0x1c264e788c31312)) (q (w 0xb9a135c26b0531 0xac2a542e78176 0x193405287108e1f 0x1a0c03083ac8e23) (w 0x1ed45ae40618056 0x2492389ca090d06 0x1b9c544835107d6 0x147628e8a6686a3)))) (q (q (q (w 0x2bba373c88114cd 0x12842a3471f88ea 0x1ce60508a688e47 0x276a1f1c3e3028d) (w 0x299a39fc4b311fe 0x103409046078c0e 0x2bac37847458056 0x3cc12e87a28f1f)) (q (w 0x29c2aa82a48f23 0x1e5e5ce86d0854b 0x2b043ff81590eee 0x2c432b85d08f47) (w 0x1ee60cc82248caf 0x6021b4c19906d1 0xf9c14781bd033e 0x165c09681e30a5a))) (q (q (w 0x15c42b785690c16 0x201426380ef06d2 0x606255869b0cde 0x67e3fb860b130d) (w 0x67c2b88891025d 0x199438383fd01de 0x2dd4548818104fe 0x1e8c180817f1752)) (q (w 0xac21a8ac103b6 0xf9c0cc8b04825f 0xff4077819f0b32 0x5fc13f86650e0e) (w 0x15bc10b41bd9752 0x1bcc3378369055e 0x12ac0c087370d36 0xb144698a6d037a))))) (q (q (q (q (w 0x2dd4548849113c6 0x4bc377817f1752 0x2b040ed85490f46 0x4be3ff802b086a) (w 0x2b020c0c0a514d1 0x78e53481bd82f2 0x1c240b08a0b1461 0x85e59588c3139e)) (q (w 0x78c07dc0fb02fd 0xd4c255830a83c7 0x2b02147c4430516 0x5fa147c28f01f6) (w 0x132414789230786 0x70c0a141e383c6 0x2a2451b88668387 0x227c0bf428f88a6))) (q (q (w 0x14244bd42af88a6 0x114c54480c5055e 0xc062318b4c855f 0xe04097819d06c9) (w 0xcd444f828f14c2 0x7cc0f882210682 0x6140c4822d03ea 0x10e421b8435055e)) (q (w 0x5fa0cec45308a2 0x676229819d15d2 0x7c40a1831714c1 0x74071414383e6) (w 0x61450a809505d6 0x186c0af8616803b 0x5d40b1863c845b 0x1a2c433422d845a)))) (q (q (q (w 0xc4433428f8cfe 0xa3e21c828f14ea 0xe041b28087038d 0x62404c8a6103f2) (w 0x69c52f41c7857e 0x10e4144812e855f 0x2dac0f243178056 0x50c06243698956)) (q (w 0x31614782c308a2 0x25c00e828714c1 0x31414d82bf0bfa 0x114421c802b086a) (w 0x760f2828f08a6 0x1b440a3874b1251 0x72062ca51171e 0x2c406283171186))) (q (q (w 0xda421b8a910d46 0x10e40ce81e501f2 0x230c04b8a60803b 0x17fc332864704aa) (w 0x1c9c1a488d512be 0x2c4062801d14ce 0x3e41b4870b0d46 0x67422884390056)) (q (w 0xa3c15f84371522 0x79421a880b03ca 0x760f2802b0fa6 0x72062cb5903c9) (w 0x38200ec0c50992 0x18d2062c1a9128a 0xac56141438956 0x294a143c47b003a)))))))))) (q (q (q (q (q (q (w 0x10dc1af828f8366 0x1c2c5c787bc8587 0x10dc54886a30162 0x1d9a18bc4390d02) (w 0x257c323831711c2 0x122c1618a670e4e 0xac143889d0906 0x1c0c21b8a91003a)) (q (w 0x67438584350dfa 0xa1e0bf83690d46 0x25c53081911605 0xcd4143801d08a2) (w 0x49c38186e510ce 0x236c47988608587 0x75c3a885c30c06 0x28c10d87d114ce))) (q (q (w 0x1c9c1a48a34862f 0x1a04097866514ce 0x1bf4015870d0872 0x1b4421b86fb086a) (w 0x25c13881c286d3 0xc5c32383690586 0x1bec38586d110ce 0x1c0c340870d0dfa)) (q (w 0xac21a84390dca 0x740ce8451086e 0xd920e1c2870446 0x25c456813d010e) (w 0x114c228827110ce 0x13cc21b8435003a 0xb0e015819d0312 0x28e21b4ca350cdd)))) (q (q (q (w 0x2684161836909ae 0x12ac1a48031033a 0x70a161c1c314ce 0x135c51a861900ba) (w 0x299c1a4819d1472 0x6a405b836486d3 0x25c2af84f30702 0x10dc0158435038e)) (q (w 0xa1c0ce845308a2 0x1bd443341a98386 0x12ac01883690352 0xac5b082c30386) (w 0x10b445e40318386 0x31406080b708fa 0x114419d8867012e 0xac0ce88a708a6))) (q (q (w 0x11bc21c8223025e 0x10dc00e8435010a 0x11e2060c2870a92 0x30421a81c30062) (w 0x2a3c21b81c3152e 0xc60e182870446 0x185a060c223151d 0x18a431b8639062e)) (q (w 0x7402e84370056 0x67414381c30182 0x70c21a84790062 0x9b451e401d83ca) (w 0x761a0801c8063 0xe8c195832310e5 0x1cbc4de40c18146 0x1fc412640c58e4e))))) (q (q (q (q (w 0x1c9c59c89bc833b 0x70e28d8a668353 0x299a0e3c1d514cd 0x139c53341d589c6) (w 0xb0e2668a66850f 0x299a18bc4d114cd 0x12e4278433b899e 0xda625c84f486cb)) (q (w 0xd8a1c0c4b908c5 0x145453343638972 0x114626f8a6687cf 0xd821aac35514cd) (w 0xd7453343618972 0x114e25c852086bb 0x299a0eec4b903b9 0x12e440441d783ae))) (q (q (w 0x7460e88a6688c7 0xbfa23cc76b14cd 0x244c53342ff8972 0xba625c82e888fb) (w 0x299a248c8c514cd 0x25dc53344cd90be 0x13464958a66899f 0x299a26fc99d14cd)) (q (w 0x12e450644e38c1a 0x6560ca8a6689cf 0x299a278c9d314cd 0x12e442544f3914e) (w 0x142652c8a6689eb 0x299a28ac93914cd 0x12e4481451b9136 0x157e25c8b508a43)))) (q (q (q (w 0x2e2224ac49514cd 0xc53345fd8972 0xece1d98a668007 0x299a2b5c56b14cd) (w 0x1e4c533436f86de 0x13de25c84f68bff 0x299a209c4b90825 0x1fe4533460d8f92)) (q (w 0x18a65508a668c2f 0x299a1afc35f14cd 0xf0c53341eb83d6 0x10be2178a668787) (w 0x299a270c4e114cd 0x1f9c53346819786 0x7260e48a668d17 0x299a03dc4b900f5))) (q (q (w 0x1b3453344c5898a 0x76e0ed8a668d9b 0x299a08ac11514cd 0x12e4492446988d2) (w 0x4460888a668ddf 0x299a172c2e514cd 0x214533430d861a 0x19c63388a66810b)) (q (w 0x1c421f5c3eb14cd 0x2c0453347098972 0x4be0978a668e23 0xc020f1c1e314cd) (w 0x12e406243018972 0x6a625c81a8818b 0x10fc2a58025129d 0x2e92012c0cd000e)))))) (q (q (q (q (w 0x33608780250226 0x33441b80251749 0x3cc4844025836e 0x44e3248604819b) (w 0x12e612c8777061d 0x1bda302c1cd107a 0x1926156886f15ba 0x291a393c43f013d)) (q (w 0x29943a5c5970f76 0x66c3938ba48ea3 0x1c8c16247678192 0x1c8e477809903f6) (w 0x285a3b5c0451589 0x6342a285430942 0x88c4c689ba8eef 0xafc1b04005800a))) (q (q (w 0x145c253881d07d2 0x11400581c50a92 0x1f263b381528f27 0x1dbc0ef80ad0549) (w 0x155c2f6887b040e 0x11cc0e6824d0b1e 0x1a6c379817f08ee 0x148c01b800b0dea)) (q (w 0x1b1c07c85190d8e 0x14640bf81990d5e 0xdc0a7868e806f 0x178a01bc0450a92) (w 0x9342c782950aae 0x7345d0868f01f2 0xdc0cc86db0d5e 0x5fc28c85330d8e)))) (q (q (w 0x114a01bc0450e42 0x50201bc037036e 0xa5436d42a58126 0x1d4c280820f0426) (w 0xa9426385270c1e 0x2d8c3a0848309ae 0x66c00885eb1376 0xc740cc86af0326)) (q (w 0x93c253881d0e86 0xdc0dc851904a2 0x5fc0e2849d0e42 0x22c412340378dea) (w 0x17c42c4855b0402 0x17ac3a085238a9e 0x2f1c1cd0e86 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,121510666362994),(2,1135033562887979147),(9,239478555724302879372056982676053456799775627191435274),(13,963220717485135060304172531784),(14,15101321425),(17,564567761451555793583522513031),(18,14429937823),(20,936859233143586951),(21,16980386015),(23,7822356348138549485713),(24,8375673092609590755485),(27,1130533813228560490),(29,389297982911288827668288268795826355191814),(35,9224371956933029675212),(36,1941707),(38,95117957537931),(43,136129065544266653944101787685919234596870),(48,1139536065151557826),(52,15436636306),(56,7969961800084342595720),(57,708186330525489717430808944659),(58,1282437145588709876344517400990511179273355296),(60,2028471242300489109506482273075206),(61,38386083324819199516112626683615920243),(63,864778000074915873),(65,1008911880116879393),(66,75566202636138019198263410),(68,116010826260627),(69,64987511238522682488291475),(70,119850727104539),(77,995394484165582994),(79,14899470475),(96,3579060206900091281433),(98,41875712444584986988392238206501191712),(99,864778000343957537),(101,963870386017198219),(102,1414199008578461725),(103,1008911880251637793),(105,2040003),(114,7416487435122425118868),(116,9335065932722649694272),(125,16913473729),(132,842259452384034894),(133,8412701672251881300107),(136,571997215002205999137251573874),(137,37782326473739374294351901),(138,16980303986),(139,13023964301730452537376),(140,8265145765399077544083),(141,75566055066678583721443484),(142,1139534415615557660),(143,544759510679549846363074363538),(144,1126021967399051459),(146,127005674012778),(149,9335065932722649645114),(151,8302039241449922592882),(153,8154397715624180719752),(155,8154433764214355206280),(159,103367400738063698075705419),(161,9664323600),(178,1008893188419747873),(190,203417369329699),(191,230),(192,83568722632727),(202,9298276008673821401202),(206,170978017951770),(207,126035128862779262621941786),(208,8412728729038447321282),(209,31738066224962816346259490),(210,113652309244507546731610184),(212,41875712291080422117005084119009787936),(216,128102769434758),(221,11806208973589243486237),(222,105559626096665),(225,16846119026),(227,102816485367922),(228,1139547609687761010),(232,9224493548622994382962),(234,136905640812658),(235,102816619585650),(236,639030),(237,14967038066),(238,837769598262722675),(241,1135044002946228257),(242,15101321246),(245,1004418178309595250),(247,1040450275608510599),(251,12482895930),(256,1396179110363332663),(260,169),(261,1139533316036698293),(262,1121496924475826326),(267,9187347830307059146785),(268,3579078226246335963158),(270,190769227251738),(273,1581239),(274,15436611648),(278,711652313672458273),(281,136902151184556),(286,1116998273120780440),(288,76171477090079192823070872),(303,8412728729037172129949),(305,1135009371148263485),(306,106115422920857),(307,1026926830597660840),(308,986394433817034909),(309,16980123835),(314,1139513522008613021),(319,1134992873239355453),(322,15201053931985456078873),(323,139104664068210),(324,138551418634396),(327,102816418168910),(334,80273610948675),(335,12027736546106405347334),(337,626466576952141692661269102786),(338,66497856869814173953056908),(343,12416614572),(344,14794739153262386675778),(352,2066283051829241790486),(353,1126034061355532402),(356,1884387),(357,1008911879848984609),(359,981886983951990811),(360,1004423126850265222),(361,864778000343892001),(364,2535548817783202240660741470543901),(369,16913014971),(370,1139547609688113266),(371,517519691585268614672229220487),(372,1135044009322422387),(376,68010268572469067900002335),(377,65289669010057027776749704),(378,878307490922766367),(379,1474732),(382,12175328513094859710474),(383,619037123143232547781328076915),(384,1121523315171197043),(389,1008911879311573025),(390,136904701567090),(391,864776895597092923),(393,931005870987166365753912754266),(395,9224471039422762467442),(396,123709957996738),(403,105555331112985),(412,1026937277300359313),(413,1099002567986659442),(421,878288799226003489),(422,12470512453668838203410),(424,5111783782270016853310808826380374),(425,1008885488482263073),(426,120410819158130),(427,6369280797389296321104462620360763),(429,284754017687192385712879280150),(430,120410684416114),(431,8338932741693915963506),(432,963886882650996851),(433,981901281160478835),(434,1135043461982617715),(435,136128400686889749762659555718424179056646),(436,1117027411990839411),(437,10551947467966604615705),(438,557140121031213908621675118728),(439,8412562077157113938034),(444,1135043461982658740),(448,1859699),(454,1135044009792184435),(455,118208171581587),(456,67103352950441143818174599),(459,68917073743771113484394641),(460,8264843959346414444571),(463,123314123386405015691821122),(470,1026944424864309442),(471,9187505488733838868674),(473,7158183480144126066802),(476,1044962122311344342),(479,9187505493132355272898),(481,76171514154707424617046130),(482,76473745596118427655340226),(488,1117015867454570648),(489,9150598492536249622680),(490,12953395353),(497,477879613958434222971333853206),(499,16980598898),(501,68917073748280761432686706),(504,986403780672577695),(517,8412728729038447247554),(521,76472860111864444965453939),(523,8412710713539151020189),(528,1022573837773095336522956595222),(532,238048025960470),(534,1022419930287661190),(535,1099002568859426930),(536,9150593972440189042721),(551,16711999693),(552,139104933027954),(553,1135045109437907059),(560,999917329071677587),(561,1117027412326383731),(562,16644907207),(563,136355885326525),(564,1139527816330846322),(572,1139540462795399282),(574,6369280797389296321101713841291323),(575,873801142584434822),(578,37783175050993312446734415),(582,136904835883177),(584,75566866754955670596518002),(585,8264843959344669401113),(586,5132066192176010650078611258933362),(587,1135043460975657128),(591,1819514179955556396),(595,138554371711148),(596,1008911880251703329),(599,1008911880251326497),(604,864776894724677691),(606,122058811105433),(607,111829918476942290041921591),(609,1008911880251097121),(610,9335178522163108290674),(611,1134992875118633051),(612,183),(613,299616249518986732075724759071),(614,1121515066753458290),(615,1126024166220931186),(616,8191345281052122964082),(617,1013431975439179921),(620,13724918087124272185396),(621,2515308503280075497729613917339700),(622,9150449851754554531870),(623,68312389450507019835555954),(624,1121523315909173362),(625,14698143858),(626,916113412467674390415538610231),(627,9335178537555935469683),(628,9335178522162168692904),(632,1139547610761625714),(633,1135044561695432818),(634,76473708738638733941047411),(635,9298280536464919519347),(636,1135043461982617780),(638,859166961513258265664530341919),(644,1139547610493157490),(649,1031448022679232632),(650,1121511768487010418),(653,9224493557419087405170),(654,16845856882),(656,74962440720620453369135219),(657,477882638560649768151567228978),(658,849264650346164774728439889952),(667,309512515282083774287235506198),(668,7932964729695451136033),(669,80273610948643),(670,9335079445720152088721),(671,9150449853955188408377),(678,14351864145614343323654),(679,13651153631026661179442),(680,10469859356),(681,14942159955973048975366),(682,15089733908562725388294),(683,3449143),(684,3514655),(685,3547451),(686,9335097461769942761671),(687,626472621359793256983292190835),(688,3514649),(689,3547417),(690,647203),(691,1117019710979915896),(692,3416349),(693,58639839069354975934070898),(694,3547421),(695,3383583),(698,9150593972441799458873),(699,3547423),(700,96718677800160054364004384),(701,14499591248083033849922),(702,12953542781),(703,2535600813381616239697596120277017),(704,2892087),(706,1139548157698744477),(708,3547447),(709,3383611),(710,3416379),(713,1008912430947172448),(714,2040041),(719,3547457),(720,14942313105852063088706),(721,8117283551094550700171),(722,711649014735487006),(723,16617317561422626556905373725637033990),(724,702641815480746012),(725,15201053931985523187737),(726,1116972981198831736),(728,1396182410777255961),(729,3187019),(730,12618009843415447429145),(731,12986944727638820380743),(733,3383639),(734,1026944424797028505),(735,284755528881373903497283764246),(736,3514711),(738,8228067599425534058550),(739,240186966904300631986192728086),(741,3514715),(743,80273610948714),(747,386275075173875757743683887136),(748,657604719695413264),(750,123709958094993),(751,262474119589653374185372729350),(753,623991602386875588072652103735),(754,9224218816401206624403),(755,136904701657302),(756,13688047119174080364604),(757,16913473767),(758,3449203),(762,963870386419859479),(763,3579060201952221806617),(765,37783396497499936803749944),(766,1139547059865100403),(767,1126007121710071922),(770,475416127435594899467404763162),(771,16980361330),(773,3416445),(774,137455329632370),(776,188569935560726),(778,3383667),(779,1139547610493419634),(788,1121515067424546930),(799,9298289553008479142040),(804,69822771871648333361782806),(810,8412728729588337229981),(811,13023797680640209903647),(812,1135043461110046872),(819,7895909108658951888924),(824,139103322169458),(826,8227950487142316875806),(832,6899906522572792053874),(833,9335079445722031653058),(834,67708000341195045775777949),(837,842273745968218226),(838,8486367051903113371681),(841,106665178448006),(842,11806208973589243494429),(850,139105067139265),(853,29319808829438021958082586),(856,8228090129521117946003),(862,9150593984536695742522),(865,574471885158684338592804446295),(868,117269494288334069109948482),(870,9335178522162302787698),(875,8191322730068637319192),(876,55616786497414924738887814),(878,67708037221147652816904216),(883,14899699826),(887,623997043955525373493595619443),(898,103),(900,56829040619362911808916063675453464631),(903,16980590817),(904,1121515066619011186),(905,9335079445722031472793),(907,1117015867252736089),(908,9298167937122211668057),(911,134702188298408),(913,626466576029691884139686633621),(915,14429708427),(919,1135026959375114318),(920,3579082731498452025370),(922,1004406083547447435),(924,83566574952471),(925,1116991675178483832),(927,1139548160517488828),(930,1139548159779496131),(932,1026942225639678146),(933,11843327641718031310870),(934,2398346975798534291481),(935,10551947470165694996502),(936,11843647428077900193814),(937,3449209),(938,1697892797673570336),(939,8412692696941886718105),(940,29319698112917294823981078),(941,36574286124865180886564896),(942,26599578080260235488083990),(943,544992735355396121),(944,4612122915974116999197),(945,1059731987518848873676346228762),(946,86441553801713007995387935),(947,127008022716567),(948,122056462246023),(949,990895282651824267),(950,15827824379233628250182),(952,1135043461982617785),(953,9335174018565091729596),(954,13423018121),(955,76473782453564032280920245),(956,1139548161054310573),(957,139105000128685),(958,2629947),(959,176475643273266),(960,37783174906860530037088288),(961,37782510824073876493189151),(962,15100797078),(963,1121523864993988761),(964,1026926830329102489),(965,1013424278857834649),(966,122060220391577),(967,15570853990),(968,309519769833269771526138683421),(969,75868839923914898735718515),(970,3514721),(971,864776895596863519),(972,1445708812874547232),(973,1044962122311319752),(974,37783211921949166198521888),(975,3383643),(976,29319845736440270149992480),(977,105563720744993),(978,4612167953620597694493),(979,981864992377716826),(980,3121499),(981,1134987379708313724),(982,864771402066083904),(983,1008886590141939808),(984,837749804301860922),(985,6862904954082770862138),(986,9335079445721964413122),(987,16980123821),(988,12886401088),(989,3383607),(990,4464634540572849659926),(991,36574286084320138514333728),(992,309519768837001462063827255318),(993,176475374805014),(994,1013431976446206097),(995,12654984380961251581974),(996,1040453574142976154),(998,3449175),(999,26599578080272879938953242),(1000,309521584070549423609117614102),(1003,819735405792378934),(1004,9335079443522806939842),(1005,284755528844462396549617623062),(1006,14315123807345938333762),(1010,16980361403),(1012,1116992773347090489),(1013,1008909130667180128),(1014,842260551895662682),(1015,122060220686486),(1017,16980361435),(1018,1277980),(1019,3416411),(1022,15436333086),(1023,1294366),(1024,34759975013195857382531098),(1026,1134992875118403645),(1027,80273610948686),(1030,15100797082),(1031,15436873824),(1032,16711983288),(1033,1777865),(1034,1135030266030686301),(1035,9731924104),(1036,2332704912893443004169322554933273),(1037,287236849089221411387440816150),(1038,138554371571884),(1039,1126002723596443802),(1040,7674408551144833646648),(1041,76472860120860647828562073),(1043,58034269170230913495998497),(1044,1116998267818156087),(1046,8265127720761850642528),(1047,1116976274834137143),(1048,1008911880251105313),(1049,1414193508872806426),(1050,14020088512500852293692),(1055,8560316192426871554242),(1056,1116999922856960055),(1057,1139544861244612796),(1058,1139548160517701805),(1059,11585073225236054728730),(1060,123709555400912),(1062,8117274542246028517515),(1063,75264192533143952200892568),(1064,1116998270905163831),(1065,7084252354570109820987),(1066,68916963067816319242567703),(1067,8412728726839155589314),(1068,9187505493132019597506),(1069,1008911879848673313),(1070,16980582593),(1072,13872496542762007986201),(1074,1581237),(1075,1026944424327389378),(1076,123709958062285),(1077,4464634531228745654297),(1079,571996609764109550677863374870),(1080,16711999696),(1081,29319698144468883111936022),(1082,8412728726838417309849),(1083,860241),(1084,1008911880117420065),(1085,1040456871268745362),(1087,14899470363),(1089,711654513233231905),(1091,29319845736440270149648410),(1092,779209057466720391),(1093,1396214294534086678),(1094,16926990841650492131721238),(1095,1121530462130856089),(1097,1139547610426384589),(1098,10551929453568162258970),(1099,1008889889078911009),(1100,136904701575337),(1102,1044962122311319761),(1103,136905574113496),(1105,12765561280205473407007),(1106,309519770017737215563648335942),(1108,15839371409),(1109,11437373169657520209951),(1111,139104865796269),(1113,123709958037712),(1114,1933417),(1115,136905037242576),(1117,15237447501882203758617),(1120,122056462278795),(1121,12953428125),(1123,7626953570371634206016490371997718),(1124,68917073752784360053121169),(1125,122060220391559),(1126,1121512869408030893),(1128,1121530463137849528),(1132,626472924218563573681246240962),(1134,344407298161287724538416036308078697906198),(1135,10589367913558135283737),(1136,12953542829),(1138,12765709898993713274909),(1139,1121523315305160857),(1140,1126003273486254131),(1141,972895731106177177),(1142,14832836802),(1143,9335079443521531822237),(1144,14429708441),(1146,127008761258182),(1147,127008761372873),(1148,9039909001651069100186),(1149,16980123805),(1150,15839338695),(1151,1933513),(1154,134700644655253),(1155,1585320401054588960),(1157,299610809352780439751368302624),(1158,1135043461982617789),(1159,15838552145),(1160,8412728729588270268610),(1163,15503851721),(1164,616563959642325039907743424544),(1165,14698143898),(1166,14698143901),(1168,9187505488733100589209),(1172,11806479192865622130720),(1175,10670530583),(1176,1933393),(1177,9298289538166750372026),(1179,95117957537926),(1181,15839502541),(1182,95118293082248),(1183,7932964730244871307328),(1185,1117015867454570701),(1187,851282596369686674),(1188,15839584425),(1189,1666430276136091730),(1190,12987052816778589241376),(1192,12618090910408166268950),(1193,12618090910408166268998),(1194,309521584070535900715876286496),(1195,1008928926775509088),(1196,1139547609419415733),(1197,5132068675008150652491811234914498),(1198,9334921798841533825192),(1199,36574286205931623916429337),(1200,76473782584179418134610125),(1201,12765561280206010277917),(1202,1490998),(1203,6715331001493094449206),(1204,1013428126947156118),(1205,10201194520),(1207,14020088505352482938909),(1208,123158188507169),(1209,100065222246431),(1212,7121294492848293650486),(1214,981904030141407378),(1215,47153494035810483368894497),(1217,106115490029721),(1218,106115020071065),(1220,136902151151773),(1221,990895282651816076),(1222,128108541165702),(1223,7121294495598012334134),(1224,10551974491763392094230),(1225,571996609764109550677930729494),(1226,136355281420461),(1227,67707778714526292569571424),(1228,878307482668359705),(1231,122060220391571),(1233,626473226745148367570164220060),(1234,702645114417979425),(1235,122606217510990),(1236,76473561164692741804105885),(1237,837756402579128347),(1238,12987070831177165439005),(1239,837768498281513018),(1240,102815008759955),(1241,125356876398760),(1242,810742502202261534),(1243,864790096045736000),(1244,36574286124867380379582496),(1245,16913334444),(1246,36574286124867380446691360),(1247,1004405533187612826),(1248,995415378779332754),(1249,7969898747490334834823),(1250,16913473705),(1251,1044960472976752834),(1252,8265123232005697019962),(1254,14429708423),(1255,16711688361),(1258,774704907546607752),(1259,87421510426771),(1260,8412728724089973784721),(1262,123159598211216),(1263,7969898747490334834833),(1265,15503990985),(1266,16712040679),(1267,16980189357),(1268,16711811241),(1269,106115489931417),(1270,9335174027362191507637),(1274,23576488605835282576654342),(1277,963853889651286094),(1278,14429708438),(1279,986394981693612166),(1280,1008923974476578905),(1281,941344690761965702),(1282,7121294485151041167390),(1284,123709957939353),(1287,123709823844511),(1288,896308694488260742),(1289,8412728725739174199490),(1290,7969822201690302128264),(1292,1008925627905581208),(1294,1134986279256858705),(1295,702640713217220636),(1296,7084252339176946802713),(1298,229),(1300,1581229),(1301,10671538315),(1302,136905574113464),(1303,136904768463029),(1307,195),(1310,124806650757288),(1315,11437499272096421175318),(1316,1139513522210095258),(1317,810742502202212376),(1318,76473561128674390548431036),(1319,98967590600810),(1320,864777999538044961),(1321,98967590600782),(1323,139104127189160),(1327,12081004712),(1329,12483125306),(1330,1523770),(1332,1245208),(1333,136349643186265),(1334,2031736),(1335,1835104),(1336,12483657863),(1340,74054676273596627674144918),(1342,1008905284121591904),(1343,1035926881885814886),(1344,1396163716999208991),(1345,11806208974138932191257),(1346,968380582781444234),(1347,5111721883152100232445456947511441),(1349,1121498023584800846),(1350,139104597278893),(1352,1753174),(1353,6936682921528617214091),(1357,87421711753363),(1359,9187518997882044088472),(1361,11437274089915626496022),(1362,117570471175457090184601610),(1363,92368641532038),(1364,851279845644222608),(1365,9335115476168250974402),(1366,972877035583225992),(1367,12765583798204147130397),(1368,1026924631440031901),(1371,11843327642267988451354),(1372,1581225),(1373,15503794321),(1374,11806461178467179749408),(1375,12885549120),(1376,1572928),(1377,16913334459),(1379,871585959133831136440144814112),(1380,16643981391),(1381,1121530462198112440),(1382,1004388484850630684),(1383,136904701354157),(1384,12987052816778924843040),(1386,1139547609419391129),(1387,16980246701),(1389,1585324799705153568),(1390,16711999683),(1391,708157923351723369901733822496),(1393,981870485908709403),(1394,206716307021912),(1395,1116998272919207993),(1396,136904701575352),(1397,15571148995),(1398,936861432972189832),(1401,136903694557337),(1403,122601586933790),(1404,5866753749205552021582),(1405,85768014487580),(1406,1004402778501988382),(1409,6973711527561803710492),(1410,1116992768381034553),(1411,114362967892113),(1412,1139535512979595432),(1413,111829881506892948957519927),(1415,1135026959979126877),(1416,1008911880251736097),(1417,12885778496),(1418,1139534415682797725),(1419,76472970819351583290286225),(1420,15033172047),(1421,106111194562666),(1424,1134993977180651599),(1426,4564091871487851971928147270697094),(1427,284752808613717738307371589654),(1429,711654513232846881),(1430,1116976276981882958),(1431,981883686357368922),(1433,810742502202146832),(1434,122601586999374),(1435,837748700830187551),(1436,1134992874514653262),(1437,702614873418506265),(1438,54408008319310178454085665),(1441,16913326249),(1443,810742502202245148),(1444,756688310013886598),(1445,123709823377553),(1446,1121523315976618184),(1447,29319808829438023770046493),(1450,107212048482320),(1451,67708036968946623038144608),(1453,68917073752780512433815705),(1457,15906275496),(1458,126453501517840),(1459,15436824666),(1460,8264852999535111446559),(1462,11584825526706189361181),(1465,136350046224504),(1466,1785946),(1467,779215104713564294),(1468,139104932913325),(1469,8265006138415116664865),(1472,9150427321111833264248),(1474,9335079443522806890685),(1475,139104932790350),(1478,122060287959235),(1479,1116998272918601785),(1480,11585406521845049909274),(1481,702645114417717281),(1482,819718359335002163),(1483,309521584070553915114385768480),(1485,1121523315976642774),(1487,2040016),(1489,80273610948687),(1490,9799024774),(1491,702640712008851484),(1492,2064508),(1493,114359478132871),(1494,936832844864520327),(1495,8412728729586524987545),(1496,12987070831177367224352),(1497,15503851689),(1498,8117274542246364078220),(1499,284752808613717738307371589657),(1500,1139534415279677597),(1502,12618009843414642122777),(1506,76473782561665268489609384),(1507,29319845736435318991872029),(1509,12953493657),(1510,9224380963029684707359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29b432983bd09ed 0x17b42cb854f1506 0x91c347858f0b16 0x178c36d825b0f92) (w 0x6641a286af039a 0x1d0c022879307d2 0x145c0dc86c7094e 0x7142a480370a3e)) (q (w 0x299201bc17f0092 0x2e3a123c5fb04b6 0x91c14584f78956 0x91e5d48a6d09ae) (w 0x2b0435181cd0a45 0x2ea453284ab14da 0x17ac4dd8483048e 0x129c1f48199068a))) (q (q (w 0x12424e854908a6 0x714022803702fe 0x9342558ae28093 0x73410085830b1a) (w 0x83c0f9876b12ca 0x14cc28b8037052a 0x298c58980490a62 0x3401b847310f6)) (q (w 0x91e0bf81990016 0x1812291c0990281 0x12ac3518b0515c6 0x1d7c548428b8516) (w 0x254391864711ee 0xa2c351870b0282 0xdc1238a630956 0x14cc28b8043008a)))) (q (q (q (w 0x21ec0cc80490a62 0x5fc00684730702 0xebc44e41418016 0x5042438871113e) (w 0x5fc1c084730942 0x506024852f001a 0x91e531828b1581 0x142c1dc84a1075d)) (q (w 0xdc0f9876b048e 0x21ec29785310a2e 0x1a94005800d08e6 0x14cc1c0817f0332) (w 0xa2e02481410906 0x91c04c89c70ab9 0x1a94145850d03fa 0x66424081dd10f6))) (q (q (w 0x14cc29781410906 0xe0423980490a2e 0x2c006803702fe 0x9fc2fd4049836e) (w 0x29b456084d7171e 0xdc24e8ba90956 0xa9424181990bd6 0x2d8c15a819b0022)) (q (w 0xc740bf89bb0916 0x93c28c84a7103a 0x71402481b904a2 0x19941fe88208133) (w 0x12ac5ba8a6d09ae 0x26414a820f1752 0x17ac18a851f006e 0xad40cd8011054a))))) (q (q (q (q (w 0x5fc4dd848b16c6 0x1464253881d063a 0x1240dc8251049e 0x1e943304037838a) (w 0x131a024c6db0da2 0x1e8a04cc3fd0aa2 0x184c2cf828d029e 0x12413180990a5a)) (q (w 0x7cc3b58a650a92 0x69c5b181f1094e 0x7140dc804507ce 0x12624e80370a3a) (w 0x5064b18afb07b1 0x1e7c304896f0fe9 0x11ec19d83450282 0x144c186590132))) (q (q (w 0x1dc424e8a650092 0x1dac0f4881d057e 0x6e41f384a703e6 0x7140d38b6303e2) (w 0xf9c5d480370a3a 0xdc0e18b75006e 0x6440cc84968093 0x2dd20c8c1c507ce)) (q (w 0x2b020eec0370386 0x14b412a825b052a 0xe6c22b8a6f07f2 0x120c5328ba90a0a) (w 0x1474253849d0a92 0x7141f3881d062a 0x17e40ee80370092 0x7141f389bb0c12)))) (q (q (q (w 0x260c5604049806e 0x92c323825504b6 0x54c3ff82cf0142 0x152443d8205013a) (w 0x2994022800b001a 0x7140dc84730956 0xf9c5d4851d0386 0x260c36d4247806e)) (q (w 0x92c329825504b6 0x54c3ff80f90142 0x91c43d8205013a 0x162c4b28a651752) (w 0x11cc2a480490f76 0x6e4022800b001a 0x64428e83e7038a 0x1260bf81dd006e))) (q (q (w 0x5020eecabf171d 0x2641a2852d0f52 0x29945d482770676 0x251c4868b6308f6) (w 0x9540028bb3096a 0x259410981dd052a 0xafc0dc800b093a 0xf9c0e2881d062a)) (q (w 0x12410781910a3a 0xdc0e18b75006e 0xdc1f385eb14da 0x5e4534400582fe) (w 0xde4658b568017 0x126337815b0d1d 0x20320a0c41f1285 0x9ac35a41038206)))))) (q (q (q (q (q (w 0x776514818e8323 0x1172123c3d510ca 0x2eac1d9428b8682 0x2dd41fd87f4862b) (w 0xece1f388448677 0x1cfc0c781b30bfd 0xecc23383e70773 0x11d41438949031e)) (q (w 0x2e1427843b388a2 0x115e251818b0392 0x11ce0c589e70fb1 0x137a223c32d088d) (w 0xab40ff81db0fca 0x251a23ac473001e 0xab43bc831704e6 0x26e218bc00f0556))) (q (q (w 0x9ac1f888410f46 0x2a4418b84d50bfe 0xaa437b86ed08ea 0x106420684730556) (w 0x211428b81ff07e6 0x12da18bc4a30a2e 0x183446c848f12b6 0xc5c0e48451082a)) (q (w 0xc5e28b84a30316 0x2aaa034c00f00d1 0x2114251818b01a6 0x139a1f8c5170946) (w 0x145c1f884518382 0x206c53243f1862e 0x2a44071809d16ea 0x60c0ff81890476)))) (q (q (q (w 0x17e44a8831288e7 0x291c2c387bb0b82 0x11cc5bd87170302 0x1a0c3db83f11522) (w 0x22a443c41818316 0x6241b482c51352 0x11d63db84a30316 0x11d41be837f1519)) (q (w 0x62c341818113ce 0x12f40cd8b768303 0x26a443c8b11132a 0x1a0c3db84a30306) (w 0x279c0c084d50316 0x128c40989a88303 0x12da247c18908c6 0xddc0a082c505da))) (q (q (w 0x2a34251818b0e92 0x5060c4818108c6 0x6060c4827309e9 0x50651b84a30282) (w 0x5060a0854908a1 0x62c0c181890771 0x7fc0e084a307ce 0x2d520a0c14106ef)) (q (w 0x3a408e800902de 0x1821dcc41f058a 0x125e0a0818b146e 0x23ac064804d0021) (w 0x13c4c5811e809b 0x7bc4ee804d1622 0x118c1bf83750a42 0xe4a08fc1890a8e))))) (q (q (q (q (w 0x21e458881ef009a 0x47c21288ed06e6 0x152447f88af08ea 0x454273818115ae) (w 0x2fc3f7404d8946 0x1b3c413800b087e 0x24006800f0dda 0x70424b87b7009a)) (q (w 0x12f2026c3f10282 0x1edc02688511082 0x13740b38ac0823f 0x7fc3db804d0aea) (w 0x152427383768283 0x1c4c08f814083df 0x1edc428884103de 0x1360e0804d0316))) (q (q (w 0x1adc32f81730d81 0x198c0b58644823f 0x27940bf41418d9e 0x13602681ef8946) (w 0x264a069c0d30e91 0x108c03483cd10aa 0xad437b88410a8e 0xacc15582a7056e)) (q (w 0x6241cd848f08c6 0xe042a484a30316 0x7bc14184e70f6e 0xdce47e88f480d3) (w 0xdcc0c58a3711dd 0x1ffa1bbc4a30702 0x161c2ac874f0ece 0x2745608213148e)))) (q (q (q (w 0x118e1c98b7514ca 0xcb436086bd0eb5 0x14fc32084b3175e 0x113448784fe88eb) (w 0x17e42f787950742 0x11cc326448f8c2a 0x1ffa239c1ff0aea 0x1d9424784731772)) (q (w 0x11d425f85f10aee 0x1340c581ff12be 0x1edc2a4818107e2 0xadc26a84e700d2) (w 0x7bc0c4836906fe 0x128c14183770a8e 0xe843ad437f8706 0x12cc1968b150e36))) (q (q (w 0x1341bf86d30426 0x139c3db854907e2 0xddc2a384d500d2 0xdfe0f784a30506) (w 0xfc41bf84631521 0x1edc2a48181009a 0xda41ba806909ce 0xddc2a381ef0312)) (q (w 0x7bc53684a30506 0x22ba034c1ef115e 0x7fc1d9418183de 0xa0c03483e70a82) (w 0x29b2034c1810946 0x1a520c0c6030a0a 0x19941878ae3156e 0x1a5412c8ab683df))))))) (q (q (q (q (q (q (w 0x19bc36d86c701e6 0x146453243698e42 0x13dc25581ee86ef 0x1341f881ff1582) (w 0xddc1f387b700d2 0x7bc414836883df 0x1edc034804d07e2 0x1dca0f7c3e70a32)) (q (w 0x2e1c49088ed0382 0x1cf41088653095a 0x62c37a86db06d2 0x1edc034804d07e2) (w 0xf9c0f789e50a32 0x34c2a343778946 0x7042558b870a0e 0x12cc1bb81ef0316))) (q (q (w 0x1c6a069c4a30962 0x1d5428041ef8732 0xdfe069870e86ef 0x34c0bf8b7908a1) (w 0xdde10983768733 0x17fc47684ad170d 0x70439f41c98392 0x90c06981ff0bfe)) (q (w 0xdda1d9c3990946 0x128c0d986cb116a 0x1ada026c3b3009a 0xecc3db804d0366) (w 0x9cc0e486c4809b 0xecc02684f1159e 0xe6406984a303fe 0x13426a877a809b)))) (q (q (q (w 0x24ec215404d81a6 0x15142a0837b06fe 0x1a4069804d04aa 0xb0a026c4a307e2) (w 0x132c3394069838e 0x192a069c6690cbe 0x34c0aa864106b6 0xcf43e283c50736)) (q (w 0x1ce401588830566 0x2a445b4822312ca 0x34e0a280c704d6 0x4743da81550c89) (w 0x2da420683f301a6 0x55433640d3828a 0x276450941c78c9e 0x34c53481550cc6))) (q (q (w 0x2da420d841f038e 0x12a2069c1451106 0x514069842311f6 0x225c55d880e81a7) (w 0x1bb439486d5058a 0x109421388fb0016 0x71e47d8ac10846 0x124a0e4c0c9132d)) (q (w 0x288436a427382f2 0x19b2139ca6904e6 0x1b21bbc64f02d6 0xddc58b82ef13b2) (w 0x2e4c1398141018e 0x106c56083770f6a 0x1b60e3814104e6 0x29440c80d706b5))))) (q (q (q (q (w 0x14d414c40d781e6 0x1b40a0c02b0a96 0xdde595868686b7 0xba1bdc2790531) (w 0x19b41bd8b3d0672 0xaec15c816d0cc6 0xdfe03681c70f6e 0xa6a1d9c43f133d)) (q (w 0xdec59e8067035a 0xecc2d4814f0082 0x5b43db843f1196 0x291c107829a8083) (w 0x197c4a885c30b12 0x2a441358667014a 0xdfc3ec86690082 0x25940b6866d0cc6))) (q (q (w 0x71c1ad83770446 0xba020c06d01a6 0x29f219fc6ed067e 0x1f6420a833f06f6) (w 0x1b0406b871b0822 0x25941f98a9104d6 0x1bb403687b70446 0xd6c020866b0e52)) (q (w 0x7240a840d7838e 0x35c21f809f087e 0x71c1ad83770082 0x10fc36e404181a6) (w 0xa642ad8b90813f 0xd244b180f30b9a 0x1e5438b844681af 0x2cf42c889cf005e)))) (q (q (q (w 0x259412a8279108e 0x10f414c887f0446 0x35c3258411082a 0x27c548826b0c82) (w 0x104322864d0c76 0x88c4b283f30f6e 0x34c0e3835b06ee 0x5a4335402f80da)) (q (w 0xbc4d2862d0c9a 0x7ba017c1c706b6 0x9ac36080eb1236 0x246c3b4882c8083) (w 0x8744b1406d887a 0x104036871b0692 0x2a4413586c1039a 0x88c4b2802f07e6))) (q (q (w 0x10601788f10cd6 0x1b65998171168d 0xa5c13e827907aa 0x21e40b28041005e) (w 0x8ac3db806c81a7 0x59402080d30462 0x504020c02f10f2 0x2ccc0b78b4681a7)) (q (w 0xdb40a640d7936e 0x28241dc4141816a 0xac01780d7030e 0x35e06980410836) (w 0x6341dc802b1411 0x10406b841b01a6 0x50400840d7805e 0x1c17341418312)))))) (q (q (q (q (q (w 0x5340da8140829b 0xacc1e3878b05d6 0x35c0c4818b0772 0x106c015802f01a6) (w 0x1edc16940d38082 0x132c4d740d781a6 0x8ac39d89b5165e 0x2a441358137046a)) (q (w 0xaf4175817f00f6 0x107c206802b07e6 0x2594017834b1046 0x35c06982d30446) (w 0x18c203dc04108aa 0x4743da87ff02ae 0xaf403d8b5a81af 0x107c069834b01ae))) (q (q (w 0x10601780410056 0x2a4403dc3b70515 0x1c744ae89af0996 0x14f40c6818b0a26) (w 0x259420683f31046 0x4740ac80e90446 0x34e015802f09a6 0x2a4413584cb0255)) (q (w 0x11741e483b70dee 0x259406986e90682 0x1ffc0ac80e90446 0xac20684d3023a) (w 0x34e020802f07e6 0x2a1a06bc90501c5 0x13b40fc80e30292 0x10e421e809512b2)))) (q (q (q (w 0x11ec5a640e98a1e 0x24f4444802d131a 0x6ac21f80e9031e 0x29e410640e98a22) (w 0x35c0a540bd817a 0x1444574898c81af 0x143c05e80d70176 0xaf4238879a817b)) (q (w 0x1aa45a7865c81af 0x279208ecafd0b8a 0xb8c120412b838a 0x21aa07dc0fb0446) (w 0x6a4385413789ae 0x5360d98a5e8283 0x1aea0abc3d504ca 0x1994351870d0f22))) (q (q (w 0x1b1a0acc3490956 0x1d0c33786af0f22 0x55c5ba834902b2 0x2a4421c881501f6) (w 0x3ee21e843f0446 0x18e450e81710895 0xf5452f41598e66 0x1d020b4c9851186)) (q (w 0x194c52781371312 0x88c1a484ab0d5e 0x10fc548843d16ea 0x262409b8a6c82e3) (w 0x191c3518a530692 0x2a4421e81710dfa 0x2d0c5d4843f0446 0x3ee07d88c302d2))))) (q (q (q (q (w 0x1edc104837b14bd 0x16dc4a940fb81f6 0x17243cf87cd0ba2 0xc7c19288a4826f) (w 0x4de1a4813707b2 0x1d020b8ca9b0021 0x61e25581370742 0x1cb209bc3a1026d)) (q (w 0x61e2558439030e 0x10fc0c5c3810bcd 0x10fc5488187031b 0x61c1fc8a6e830f) (w 0x10f45ba8ba90872 0x6a62f484e4830f 0x8bc0e2ca9b10f5 0x44c33281a90e16))) (q (q (w 0x1cbc1a4825b039a 0x1bfc36886a30e1a 0x61c38186fd0dca 0x3ec21c843d0332) (w 0x2994534843f1522 0x61e10086a08227 0x3ec0cc81a70475 0x71e02281b88353)) (q (w 0x25920e4c1890296 0x4e443c84ab06d2 0x3740dc88170086 0x7c40f981c70392) (w 0x10e40d48189043e 0x25ac10780fb087a 0x91426040dd831a 0x126c2cf8615051a)))) (q (q (q (w 0x1d43d085db0ba2 0xe841a48ad1110e 0x52c0258af880eb 0x2ab20c6ca9b0272) (w 0x6340a481330e92 0x1b9438181f103e6 0x20c477802d038a 0x11dc1f980750616)) (q (w 0x10f437e8703041e 0x1bfc37286e30d2e 0xb621c80fb0da2 0x1c2c016820b0351) (w 0x1a8a016c43f1522 0xb454582290732 0x299408980dd0c8e 0x20c3558664805b))) (q (q (w 0x1c2c07581010742 0x69c147822f103e 0x1bfc4d386470692 0x10f421c85490dfa) (w 0x205206ec02d01f6 0x1a4a089c3f30416 0x7c44d182b70336 0x152440f811903ea)) (q (w 0x1eac09b87ec8267 0x10e408c87eb1702 0x44c099819b087e 0x207c54887350202) (w 0x152411781f103d2 0x44e21c843d087e 0x6cc51e80d7031d 0x29a421f81a70226)))))))) (q (q (q (q (q (q (q (w 0x4fa016c02d01ba 0x11243d085d10b76 0xe045cd40dd8692 0x4ce21f8ae90227) (w 0x2f640880e90179 0x126c52486151295 0x11243d080eb0ba2 0x150c1f98707110e)) (q (w 0x9d419d40e984de 0x3a426a871f137a 0x3141cc8193051e 0x1a8c38583490742) (w 0x152437e86ff171e 0x2a4407d843d0872 0xbbc1e640e9887e 0x29240a480df01c6))) (q (q (w 0x10fc38f81fb09de 0x268a06fc1890872 0x10f413a81fd06fa 0x9bc2a485430872) (w 0x14140db8566826f 0x2741c4413f8906 0x12043cd82c701ca 0x17542dd8753027e)) (q (w 0x10fc54884490ba2 0x3941d08ac881cb 0x4cc074843f1522 0x7b458c83810332) (w 0x150c1f9813703a6 0x3a42a4826f01be 0x10e40c981990266 0x1eac1d0848481cb)))) (q (q (q (w 0x4fe3d385ad0f5e 0x66c09f811913ad 0x3a40db8a91087a 0x10fc21c81990266) (w 0x4442087d6827f 0x39409b81d30336 0x6dc07d813f01be 0x26cc0c981330332)) (q (w 0x10fc0c9838101ae 0x63405d8ba281bf 0x74c18d80530296 0x9b40fe813d0272) (w 0x39608088f9012a 0x66c3f5897f0f59 0x6cc0c780e51362 0x37c0c9838101ae))) (q (q (w 0x10e421f8a69036e 0x177a06fc02d01f6 0xe2c58580b30156 0xbe419285c10bda) (w 0x93440085910b1e 0x2dd2055c1cd0692 0x12ac05540b3887a 0x1b0435481ef0157)) (q (w 0x39634c86eb0dfe 0x92c0e682590d3d 0x2abc2e6855b049a 0x1a14019413381e6) (w 0x25450a81390276 0x10e02181b5031e 0xd0c50a8b630965 0x4415982b50066))))) (q (q (q (q (w 0x354016843d0086 0x64c05d8149016a 0x73430840338872 0x10e1cd896512a2) (w 0x1fd205dc46f01ad 0x35e1a480e50266 0x29bc09bc3a114d9 0x161c2e089510277)) (q (w 0x2f44b281cd040e 0x11dc02180d70066 0x2a4407d80bb087a 0x66406f809d0166) (w 0x10e421f80d5005a 0xce06a80df14ca 0x1444073801f0361 0x3540168199017a))) (q (q (w 0x259c41987b08087 0x3ac022807d0246 0x2f621e814b01c6 0x1ec42ab8841030d) (w 0x48c4b3858f0022 0x2f4071804500fa 0x10f4021819b0296 0xb40cc80df01f6)) (q (w 0x2aa021c03301aa 0x1ec4403853b053a 0x199432d80aa80fb 0xd2440081330542) (w 0x47c4e488868157 0x1f407e80e50156 0x2ae1a480eb008a 0x1b0408f89c901b9)))) (q (q (q (w 0x2ac0a540bd8d76 0x2a4407d843d08ee 0xcc059843f01be 0x66402189650736) (w 0xce0cd80d50872 0x1c5c24388990d85 0x1f6c5ba40439522 0x2ce4fd86fe8157)) (q (w 0xcc0c98487109d 0x1aba06bc0fb0332 0x16ec25583490b6a 0x376197844d0ba2) (w 0x1a9c18980a50841 0x1d4c2e88ae71522 0xcbc22680dd0baa 0xfcc46e40dd9522))) (q (q (w 0x29431c85bf01bf 0x187c3118349090a 0x25ac06e862b0c6e 0x3765738a910a92) (w 0x29403a80df0189 0x3a438586bb0692 0x1b8c36886470d46 0x2b9c06e86fd0d2e)) (q (w 0x152423b804301ae 0x10e401982cb087a 0x3ec0cc843f1522 0x21c2021c43914de) (w 0x2940554075865a 0xb43228a9e8157 0x2a444b28a6f0156 0x1d407d82cb087a)))))) (q (q (q (q (q (w 0xcc21f804307a2 0x1e9a016c1990872 0x40407e896700fa 0x10f40a58a2b01d6) (w 0x1c22021c43f1522 0x1d62e087950892 0x1c2203ec0bd0d7d 0x161c2e080750676)) (q (w 0x1c5c573807d0402 0xc0203ac2731522 0x47403e40ab9576 0x10f40a2871700ea) (w 0x10c21c82731522 0x3ec21f80330336 0x6cc4ea407588ee 0xd40558075036e))) (q (q (w 0x11dc0cd80431576 0xb40c9843f0066 0x15415c8774806b 0x66c49b8b4913aa) (w 0xd4065802d0326 0x6e2021c033087e 0x34449b818f0d62 0xd406580430336)) (q (w 0xcc21f80bb0326 0x2264427402d805a 0xd656e8a9e8067 0x2ec1138221031d) (w 0xb60cc802c8087 0xd9202ac10f1749 0x2645d44075857e 0xb402a814e80fb)))) (q (q (q (w 0x9fa02ac1b70336 0x297a04cc8050956 0x2e6c1c640ab8326 0x214c37040bb969a) (w 0x21c453640bd84c6 0x37641387ae81af 0x1d1a06fc45d0951 0x98c35b40e58e32)) (q (w 0xd8c00140bd817a 0x3ee51288c881d3 0x43e51288c3031d 0x140428284d701c9) (w 0x47651282c481cb 0x1d5a099ca250f69 0x28943ec413f944a 0x61e51288568293))) (q (q (w 0x219a0c6ca2510f5 0x289442c418f944a 0x6c651288748353 0xeb20e2ca25075d) (w 0x289448841c7944a 0x7b651284168393 0x23ba0f7ca251241 0x28944e341f3944a)) (q (w 0x8e512802283f3 0xdba085ca250215 0x289420541fb944a 0x82e512825e840f) (w 0x293210eca250671 0x28941cb421f944a 0x8a65128682844f 0x2eba118ca251561))))) (q (q (q (q (w 0x28945094235944a 0x916512853c8477 0xa8a0d0ca250341 0x28943c4425f944a) (w 0x996512883e84c7 0x44213aca250ddd 0x28941334111944a 0x9e651285bc84cf)) (q (w 0x18213eca25077d 0x289432a4061944a 0xa3e51283ea8517 0x772123ca25048d) (w 0x82c0e441dd944a 0xa5e15a82bf0572 0x1d4c536813b0a09 0xabc14d429d8baa))) (q (q (w 0x36a150c8c310ca 0xa8e18380d906ce 0xd7426881eb0279 0x12ac371413d820e) (w 0x21dc28242af8de6 0xae62fc82b3889a 0x152a15ec5bb0509 0x133c24841c38386)) (q (w 0x96612c8b6c858b 0x2a4a171c01d10e1 0x9b42f24045808a 0xc601881fa85cf) (w 0x3ea177c21d0965 0x76c22040fb886e 0xc061a7811c85f3 0x2194189c1c114bd)))) (q (q (q (w 0xc964e782990637 0x190c311815d0cf9 0x2664322422d845a 0x14244e243398cfe) (w 0x27a219fc2370356 0x12342844343803a 0xcfc1a181a7092a 0x1524162433f83b6)) (q (w 0xcfc4e242c583b6 0xfdc1fa84da867f 0x5ac34a4343855e 0x1a4c1738a5e82d7) (w 0xb439e434f8366 0x2a421adc4ab095a 0x1b1a09bc43f026e 0x2ea45878ac31232))) (q (q (w 0x1654255861703c6 0x4dc560839b087a 0x29ba09bc17f06b6 0x203a09bc1370872) (w 0xb40bf435b805a 0x1aec08081fa86bb 0x1c3412a827f04b6 0x9fc0f1879c84ff)) (q (w 0xd7430b870d0e5e 0x144426a820f046e 0x1bfc368843d0a16 0xe8438585950872) (w 0xe6c09b80b30dfe 0x4de21f8a910872 0x255a0f1c2310ad5 0x10f45b94237886a))))))) (q (q (q (q (q (q (w 0xd8e21e868e84ff 0x18cc1b2c1990c3d 0x12b41b1865700ba 0x10f40b2844d0956) (w 0x9fc11b83a1086a 0xd921b1c43b1522 0x12b419086330f9e 0xcbc310861b01da)) (q (w 0xe841b18365943e 0x59421d8a9104fe 0x9fe11b8435087a 0x1d8c3ca805715a1) (w 0x1a8c11186d1061e 0x27405880af0152 0x1a5c380843b1522 0x199435d83d715ee))) (q (q (w 0x15e157843d1356 0x150c25d82550491 0x69400084d5069a 0x16bc0bf8477053e) (w 0xac42bd85e10b72 0x2b441f984010b42 0x1f342e88387158e 0x15cc2b7858d0ea6)) (q (w 0x15c0a3875d0ae2 0x5942a483310666 0xf5c57b8701086a 0x10f44d586650d76) (w 0x9fc38583a10c4e 0xabc21d8a91046e 0x1b4418787628003 0x27405886a30446)))) (q (q (q (w 0x422687590f2a 0x1aec4d5870b0742 0x2a441eb827f15ee 0x10d421e81650876) (w 0x9643684001846e 0x1a8c10682230396 0x156c4c88895013a 0x2e1c59c40578aee)) (q (w 0x696226844b0736 0x7844478b9509b1 0x97429582d909aa 0x2e1c2d081590be6) (w 0x13ec1cd839d088a 0xccc19886970e02 0x7ba0f0c2af0c4e 0x1c341f98b8712c2))) (q (q (w 0xcb40f089ad0892 0x1b943328549034a 0x26ac02b85db0c26 0xf5c57b86bb0cca) (w 0x10f40b2843b1522 0x15e0008237086a 0x2c842038ba70ce9 0x1cf421d818a834b)) (q (w 0xd94226418b85ca 0x12ac256818b0736 0x10f40b2843b1522 0x15c0008237086a) (w 0x15c21e83f3034a 0x2b5c599418b846e 0x2d920f0caf315aa 0x5644b7849d116e))))) (q (q (q (q (w 0x287c197862103c2 0x1124225839b065a 0x10f40b286130316 0x15c0008237086a) (w 0x274106897282b3 0x3b44c881cb112a 0x186c30e862f05b2 0x287c1978a1d0c42)) (q (w 0x694225418b855e 0x59421d8a910316 0x411b8435087a 0x62e0ac857700ae) (w 0x15c1eb8ba71599 0x187431785a6834b 0x17405780a900be 0x2a659b82af1322))) (q (q (w 0x155407881cf0499 0x186c1cf805900b6 0x2a433d86770d12 0xfcc17281a5080a) (w 0x2a44226844b0736 0x10d421e81650876 0x15dc02b8001046e 0xabc0c581590ab6)) (q (w 0x7bc0a4896080b3 0xcbc0f086250796 0x15240c58059065a 0x16602b8001046e) (w 0x83431181cb04b1 0x225404e89730446 0x186c30c80ed1322 0x10f43ff405b8c42)))) (q (q (q (w 0x16c02b805d0153 0x1642ed85770ab6 0x10d40b282370002 0x621e843b1522) (w 0x38a02bc3a30899 0x23c1db8071035a 0x6fc2a9849e80b3 0x1dc00b8305007a)) (q (w 0x23941ee812d0a5a 0x1e7c2b4860b028e 0xff42cb85990ade 0x57c3e04017855e) (w 0x1a5202dc2110142 0x1e64494405d8e96 0x8440b5407787f2 0x8ec20f845a815f))) (q (q (w 0x2e41c940f18056 0x59615787dc82b3 0x2a920b5c2af0a99 0xabc009418b855e) (w 0x69615789f48027 0x1b2201dc2af0075 0xabc15141ad855e 0x73e28b8744837f)) (q (w 0x263a0f0c22312f1 0x76c1af420d8446 0x8de0a28b6883b7 0xdda11dc439025d) (w 0xac1144237846e 0x9261f384c48453 0x21212cc3e70d99 0x3a44e040858a3a)))))) (q (q (q (q (q (w 0x9760e7825e81d3 0x2f1212fc15b178d 0x584060427f8a32 0x27e04f82368183) (w 0xb4a120c2230481 0x1d0214fc0cf05e2 0x1abc36d86c70af2 0x80c34f42a38e86)) (q (w 0x170c2cf8589051a 0x120c3af42038716 0x5ae0b58164855f 0x231a044c08912f9) (w 0x5401d42b18426 0x170406d80730712 0x22ac2c385610ab2 0x5dc32840158142))) (q (q (w 0x64c11f403b8c66 0x12b4328829b10ca 0x12d40d7823e80e7 0x116a0d7c29b10ca) (w 0x219459942d9886a 0x12b401d81931186 0x110c16589a50c4e 0x2b0201dc17701aa)) (q (w 0x2ae4087417790ca 0x19bc0bc8177037a 0xa62087c16d0956 0x84033814b0262) (w 0x8cc11f401f803e 0x24dc14d8865034e 0x2cec3688223003e 0x5e406a803b021e)))) (q (q (q (w 0xa640c98a04803f 0x7c25482370ffa 0x7e0b080d50886 0x64c46188651495) (w 0x5a432384ad0ca2 0x28a4036403b803e 0xec4d283d50456 0x50c185403b8536)) (q (w 0x2b02033c4430076 0xee01d806702f6 0x19e35b81670cf5 0x46a036c4431061) (w 0x18fa087c1210832 0x13ec06a854b0542 0x10fc3ff40d58fe6 0x113c0e2889e8243))) (q (q (w 0x113c0e28ae88263 0x59e0bf814395ba 0x149c5d481a714ad 0x7d422585d30c16) (w 0x4c4196849d09aa 0x5fc56e887113ca 0x284446416782ce 0x2b740fa81308143)) (q (w 0x82452f817f0286 0x1e3c2c2872e8263 0x1654382833b179a 0x10ec2a481670262) (w 0x10dc5378121086e 0x28610a80a08263 0x2820a1c43714dd 0x1df455e40a1839a))))) (q (q (q (q (w 0x5a43294167908e 0x297a0bbcac10cde 0x1bd447b81930eee 0x15241c08bcd1752) (w 0x10dc21f843b05f2 0x5dc0b382550956 0xfcc0bf84ab0142 0x2dd439883fb07f2)) (q (w 0x10fc17c8121011a 0x29b40a1843b086e 0x4c426484ab0d5e 0x2e3c0ce820082ef) (w 0x5aa0bdc6a3039a 0xf40b5c3470752 0x2abc224844b0606 0xfec2e587951146))) (q (q (w 0x7342c8824c833b 0x6740b48664837b 0xf8c05680a7037a 0x1a8c050864702f6) (w 0x2cd438086970e16 0xe0c264808d02ee 0x10dc21f843b05f2 0x2360a181310242)) (q (w 0x2c0c332810904a5 0x23b42a180c4814f 0x2aa45c781f50736 0x2a9c0ab86d901c2) (w 0xe52062c70b0dca 0x94c25a808708ca 0x112c12a839b065a 0x15b42e8812d0892)))) (q (q (q (w 0xf41ee85cd0f3e 0x31403181a50072 0xdac04e86470122 0x10fc17c8549028e) (w 0x1a5c0988121086e 0x50c59a83fb03fe 0x10ec52f81d300de 0xe61c1808d0d76)) (q (w 0x112c18182fb02d5 0x17441ee83db0892 0xe42b8856f0fee 0x10dc21f843b05f2) (w 0x4c438586970e02 0x50c1c18b3507f6 0x244071403980de 0xe6c596820f150a))) (q (q (w 0xe405682190582 0x4c409081b70d26 0x1aec59a86e50286 0x1c1c52f8383011a) (w 0x1aec0d9817f0336 0x74c0534039811a 0xe40bf819b0d26 0x1b942a481b314be)) (q (w 0xe604686bb0412 0x66c52f81d30d25 0x8c40bf81b304a6 0x152407580ef0cca) (w 0x8241c18b350dca 0xf401c81d8807b 0xe604686bb0242 0x9bc263825f0cdd))))))))) (q (q (q (q (q (q (q (q (w 0x1cc201ec4ab04da 0x94c075847f0676 0x297c01e869303a6 0x2dd45e686f50336) (w 0x12ac0a181210a92 0x10ec21b80390412 0xe60468a6502fe 0xf614081f30eed)) (q (w 0x18e06180271559 0x10dc14c806d0985 0x1b601c8143087e 0x20d2037c3d50635) (w 0x1bc4b8408787f2 0xe421b843f00da 0x1be039864680db 0x88c0a1821702c2))) (q (q (w 0xe421f806d0952 0x7c31e4073886e 0xe40a1806d00e6 0x88c0374039887e) (w 0x7d40f482c280db 0x7c10b806c80df 0x1b5c221809e80db 0x1b601c801f00da)) (q (w 0xde1c78039006d 0x2e32039c06d14dd 0x1924378408d8072 0xe6c3f7809d095a) (w 0xe415386e5011a 0x236534822312ca 0x23041c789cd1749 0xba41a840918072)))) (q (q (q (w 0xa3c01782410706 0x1174012808d0122 0x960398a0f0072 0x9411183b5035d) (w 0x940c3833500e6 0xa22012c073011a 0x69c5a3402f81f6 0xbc3ff88e102aa)) (q (w 0xa640f8802514d2 0x1162017c0fb0536 0xcdc19e81870266 0x28dc01c802f01e2) (w 0x19fc0ae8624805f 0xe414581c680e7 0x29a4017888300e6 0x960368a6f004a))) (q (q (w 0x8d2017c8c30b25 0xe41db8b8d0072 0x8c1318b2480db 0x282443488e107aa) (w 0x1b41a5818f06fa 0x941db845908ba 0x34c49940238072 0xd2c22e81a10046)) (q (w 0x941db845900da 0xe42a540238072 0xa3c22c40238046 0x8c01c83b708ba) (w 0x8e012806d0696 0x94011803900f5 0x126024872c8047 0x124537815b0aa1))))) (q (q (q (q (w 0x8e15080230ffe 0x1261dd80c31385 0x8e01288f10045 0x47452f82cd05e5) (w 0x960048051009e 0xe45d6845d019d 0x82a036c9cd0046 0x12a4116845f0052)) (q (w 0x2734004802300da 0x8c01c80de8053 0x4d4024406d939a 0x126004845f0416) (w 0x39c07080970049 0x124067802700c6 0x8c014806d0186 0x11745884025939a))) (q (q (w 0x27340118039004a 0xa6346872a804b 0x2bb2024c0670d81 0x4fc58880cf004e) (w 0x27340048023076e 0x3ec1164025804a 0x942548063818e 0x964e680090046)) (q (w 0xb4c1db820b08b1 0x8c01c822d019e 0x9417589cd0012 0x12a407d80c680cf) (w 0x240118067004e 0x8c0314027939a 0xe42031c9cd0012 0x1164207820b01d2)))) (q (q (q (w 0x240038039012e 0x18c1db80c301c2 0x26c22c4067804e 0xedc55680e100ce) (w 0x1c01c80630186 0x25c10e4007804e 0x12a401380c301c2 0x33c01280091622)) (q (w 0x9e4e680070046 0x33c01383b10439 0x273401280070952 0x9ca003c0230012) (w 0x9601180390f1a 0x2c49f4027806e 0x9c4fe8023017e 0x2e01280391182))) (q (q (w 0x1e1400380c91749 0x280a005c7270016 0x1c05c807100b2 0x58c3d64025876e) (w 0x8d2013c5a50bb2 0x1c0128027001a 0xd0401c822d05a6 0x18d2012c0230016)) (q (w 0x25c2013c68f02c6 0x960058023004a 0x2c1c0c340379092 0x130c256802880c7) (w 0x19e012806a8053 0x1184007811d00a2 0xeec4ef40518072 0x1b6011883080d7)))))) (q (q (q (q (q (w 0x23c05c806b00a1 0x25a4508807080a3 0x14406783b700b2 0x2e400580070046) (w 0x2c01180b90a72 0x374025806680a3 0x33c588800700a2 0x1e011800b006e)) (q (w 0x1c1db806d0985 0xda003c00b0046 0xce4063822d00c6 0x2c01280070952) (w 0xbd433f40078046 0x4e44e081ea8017 0x6d45278095109a 0x12b439e8193005a))) (q (q (w 0x24742e788c10096 0x8e383814b016a 0x8c07f80fd0b9d 0x66c256873c8047) (w 0x5cc33780230e0e 0x1b6c257885b06a6 0x293a011c0070886 0x8c13b827b07aa)) (q (w 0xde0118293004b 0xdc11588c3149d 0x96011802513d6 0x96012801f0ca5) (w 0x19bc0b682470ca5 0x293a012c023004a 0xa6c11582990382 0x15f43a1403787aa)))) (q (q (q (w 0x17ac0bf404b8fca 0xb0a028c54b0a2e 0x176c26a85891116 0x1d0202cc4491372) (w 0xdc329805101aa 0x195c191805680a3 0x2804347870700c7 0x14421d843d0e2a)) (q (w 0x88c35780250886 0x16c2028c0370ca6 0xa8419d84490b02 0x194c38a805100cf) (w 0x9411186af006e 0x1b1c15085d680d7 0x27942be832d093a 0x1ac3a08b1b01ae))) (q (q (w 0x1ae01284ad0e7a 0x1c1a036cb630961 0x120c2bf406b80d6 0xc343a186590e82) (w 0x11243ca81bd022a 0x1abc337833b01e6 0x1c8401b86530446 0xe40bf804b0d8e)) (q (w 0xa84028802500d6 0x1654314806c80d7 0x27142a5804b08a6 0xeac3a0803910ba) (w 0xe6c01b8a010ca6 0xde221805100d6 0x167c2a182551579 0x11343ad85db09aa))))) (q (q (q (q (w 0x1d4c3ca82b28097 0x146012859b0b3a 0x161c3dd87950571 0x1b6100806b804a) (w 0xcb425a848902fd 0x1b1c28c804b0eee 0x1b6c01286f500da 0x10ec1b0406d806e)) (q (w 0xc4415283ef07da 0x12cc40e82bf063a 0x43428f875b065a 0x2c3c40282a309ae) (w 0xfcc0c4806d0e86 0x14436d8abd04aa 0xdc01284fb03fe 0x1340d982a280db))) (q (q (w 0x9427d8051149e 0x14603681ff006e 0x1b1a036c1ab0969 0x1d0c02585190402) (w 0x1b4196875b09ae 0x941f9806b00a2 0x23a201bc0370db6 0x1aec3328015021a)) (q (w 0x1a5c10887c10ec2 0x1bfc0b083d70a92 0xe437d80a3086a 0x5fc4f1879a8097) (w 0x143a028c0390702 0x14540ea83e5103e 0xe4548406b8a92 0x2cc2558a0080db)))) (q (q (q (w 0x165402840718072 0xe945cf8a6c80e7 0x29a401c8a91003a 0xe4220407180e2) (w 0x15dc2b1801280f7 0x1d642ed80f70b3e 0xd7403d401380ae 0x23e3e38950811b)) (q (w 0x1acc34880630e15 0x3b42e385f6812f 0x784106865d0d3a 0x12b43568193052a) (w 0x85457386a30cf2 0x10f404b85f5041e 0xe42648a91011a 0x18c35d409b80e2))) (q (q (w 0x6fc224409f8d3a 0x15843ca801900ae 0x1c0434b858701ee 0x18c5db8a470142) (w 0x25c2fa809f12ca 0x1324548808d087a 0x15e04d80710072 0xb1c16f82bd1779)) (q (w 0x29c437817e814f 0xe04529826f0abe 0x29e37283f10412 0x2ea44aa82550095) (w 0x17d406086a3014e 0x2a44046843d012e 0x26c03880390992 0x72c00a404b80ae))))))) (q (q (q (q (q (q (w 0x9ac0a0812704d2 0x259403186970da2 0x1c402b82430096 0xf5c01c84c91522) (w 0x10f43ff809b011a 0xba00aca6f011a 0x12a411b880f0326 0x5600a801f06b6)) (q (w 0xbe2017c1171761 0xd1445d404b802a 0x152422480590ba2 0xfcc12c833a80af) (w 0x164052805680b3 0x2ea44b2804d14be 0x2dd41048a65005e 0x5403887e914da))) (q (q (w 0x23601c84c91522 0x26e5de84290b85 0x21840f382dd0685 0x36c2248bb115ca) (w 0x158c2e885f901b2 0x2ef443985c30b76 0x11ec32c40a7814a 0x25940338ac0815b)) (q (w 0x2a44038808d14da 0x7ea033c0390992 0x264c0808ba91612 0x15c163833b07f2) (w 0x8244b280a7014a 0x12c5ba8a6d02fe 0x2a4400a80710fd2 0x12e03380390992)))) (q (q (q (w 0x1a7c2be81910d3d 0x9ac2be8746811b 0x9ac5d440a78dbe 0x85402b83f91582) (w 0x1c404680a5014e 0xe42648a91002a 0x11fa046c04b00ce 0x205413381fb0336)) (q (w 0x9ac5b380571686 0x1a9c3698215014a 0x12c04686e90e4a 0x2a4400a807100ce) (w 0x12e53780390992 0xe454880c10d45 0x26a033c43d0ffe 0x1e42da408d842a))) (q (q (w 0x22542dd80f70032 0xb5c18388df0b56 0x4e10a8013065a 0x2b4124831714bd) (w 0x82404f80131582 0xfcc163817f1326 0x1c0434b808d00ae 0x25c10a87ff00c6)) (q (w 0x12c21e85f500ce 0x5401c84c91522 0xa1c529401380e2 0x7ea03cc31704fe) (w 0x434018c03104e2 0xfcc00980791672 0x5fc10480571326 0x18c10a808d058e))))) (q (q (q (q (w 0x1c43ff809700ce 0x10f42fa8a91002a 0x29bc26480390096 0x2b9a009ca6f003e) (w 0x1f4400ac21b0f72 0x12e5368b751752 0x12c02bc0a30ffd 0x2ea410a87d08097)) (q (w 0x88c2fa896516ea 0x10d401c8a6d0096 0x4c03684390056 0x78c29b8a648097) (w 0x1ffc1048ba91582 0x10d4015819716ea 0x2a02031c439025e 0x1ffc56082850f76))) (q (q (w 0x7400a806312ca 0x29b4015854909e6 0x4c21c804b00da 0x5419387fe802b) (w 0x1b402b80130872 0x196200ac0130872 0x29b40158965055e 0x4c00a822300da)) (q (w 0x5632b89068027 0x155c3e682b1070d 0x4c4b5404b8ea6 0x742009c0130c8e) (w 0x297c02184cd0112 0x15e19f80390a92 0x297c0ea88d10a35 0x10e01c85490086)))) (q (q (q (w 0x14341aa82ed0239 0x7540e882211432 0x10c53f86f1099a 0x10d400980390a92) (w 0x4c01c8a9e8087 0x4c01c803480c7 0xf3c40f8aca806b 0x1ac28a837107ca)) (q (w 0x4c01c854903aa 0x51403d4067886a 0x72c551896480d7 0x1f341c383450586) (w 0x75403885490aae 0xb8c0bf40718026 0x213a035c01300d6 0x6140cc84870226))) (q (q (w 0x18a03cc0390026 0x6640c98add0472 0x532031c01300f2 0x18c0bf40798326) (w 0x2b7c12c8ba880c7 0x166c2b983e11252 0x1c4060821100de 0x299453789650a1a)) (q (w 0x75402185951582 0x4c2a481850312 0x18c0358435028a 0xe454880a308ee) (w 0x297c22b85ea8087 0x4c2ca820915d6 0x18c035804300e3 0x10c03380708087)))))) (q (q (q (q (q (w 0x10e0bf806300d6 0x5fc021802d0ffd 0xdc440983ce80c7 0x1654427850d00de) (w 0x10e401c854903aa 0x66400987ff067e 0xd2021c04300c6 0xcfc0cc80430472)) (q (w 0xd60bf80630026 0xb8c01a801f14dd 0x57c11240438026 0x7c40784390ffa) (w 0x297a01ac0350086 0xc9400940438256 0x179a009ca69006a 0x6644b240358072))) (q (q (w 0x1af400a86ba80c7 0x66c1a7866480cf 0x2b440c980eb0252 0x15cc2ea828d028e) (w 0x1c2c5c7804b0b36 0x2c42a480150dca 0x4ec56080391522 0xe40cc8a9100c6)) (q (w 0xe409d8a9080d7 0x253403281a480df 0x6407a80f70522 0x2c9c446859b0baa) (w 0x1a5c3858b8f0096 0x73454880b1002a 0x195c191894c8033 0x1bc00c86df0da2)))) (q (q (q (w 0x2a44031806b00ce 0x12e53780390332 0x1ffc02583810069 0x4141734035805a) (w 0xb44b880348097 0x84c3de402d82fe 0x120c0cc89650162 0x2b04536805109ae)) (q (w 0xb401580731752 0x10e43ff817f00da 0xb60098247005a 0x4c11781d51459) (w 0x1f0c2bc4035805a 0x12e448540518426 0x25945328a6d0676 0x66401c8a911582))) (q (q (w 0x12ac011406594de 0x8e032808314de 0xa440d185650d2d 0x176c12b829d0b3e) (w 0x2994224890b0426 0xb545608a6d12ca 0x11dc366803d07e6 0x2a4409b802303be)) (q (w 0xb40cc85ff0072 0xba032c07b0a92 0x25945328b750426 0x1945608a6d1752) (w 0x29bc03d8199026e 0x11ec233842e80cb 0x6e44dd85a3008a 0x17fc01d8abb007a))))) (q (q (q (q (w 0x1524016807b0332 0x8c00980950312 0x5c201dca6f00ca 0x64c52f819b036a) (w 0x6642ff80230076 0x1ec009802d0a92 0x4c5e5802382fe 0x4c01183d503ba)) (q (w 0xcfc02180350047 0x8e0bf802d0046 0x29b44b280991215 0x6dc5d2403b9582) (w 0x8c009819b1362 0xc40ed403d80f6 0x532022c02d030a 0x25f43884065806a))) (q (q (w 0xe42a485150096 0x76a025c02d0026 0x534033c02d0592 0x1ac0c182f680d7) (w 0x8e011803d00ce 0x87427483550585 0x26ec25a8149050e 0xf60c4802d0a92)) (q (w 0x2c4033c2131325 0x1ffc09d8a6d12ca 0x29c4168803d08f6 0x2b0401c8a911576) (w 0x6642ff8189087a 0x4c0008549005a 0xbba01ec0350046 0x8c01684a308f2)))) (q (q (q (w 0xec00a8b3880d7 0x1e8c3ff813b12ca 0xe45488023087a 0x540358a5e802b) (w 0x42a481990bfe 0xf4011802d0026 0xb403583c2802b 0x540cc85ff0332)) (q (w 0x42a4803d14be 0x29bc011802d0026 0x106436640018326 0x29b200ac02d0a92) (w 0x2c409d8ac100ce 0x66401c8a9112e6 0x26ec232847b0ffe 0x400a8189087a))) (q (q (w 0x4f400840158046 0x42c55d81ed14e2 0x2540c48023002a 0x4c0cc85ff0002) (w 0x4601a8549005a 0x10641418b630a89 0x14200ac5490046 0x29b44b28a650162)) (q (w 0x2ed201ac7ff1582 0x10f401a403b820e 0x8c5d480391522 0x209c0f6803a806b) (w 0x2224027810b1576 0x10f40098035019e 0xb42ff80010046 0x297c0cc80150a92)))))))) (q (q (q (q (q (w 0x653780010022 0x64c00080110085 0x461178a5e8003 0x1a02000c00102fd) (w 0x4643454015805a 0x6dc0cb8015016e 0x56009802d0072 0x10a42ed8adb0301)) (q (w 0x259453680b10426 0xe4548813b1582 0x8c0548001002a 0x824032401594de) (w 0x560bf8001002a 0x1e8c086804500f1 0x4011843d002a 0x8c21e80150052))) (q (q (w 0x5612380128003 0x8e0f280018002 0x29b45d482130a6d 0x2c45328b751582) (w 0xac0cc89650046 0x421a80391522 0x5fc000801d10e2 0x15c0ca4023802a)) (q (w 0xab421689bf03c6 0xe40cb808503ae 0xb400084350056 0xe416480848053) (w 0xa40008435005a 0x13540348a5e8053 0x12cc2818345094a 0x6c42e18603070e)))) (q (q (q (w 0x84c22f84290736 0x8242798a6d0416 0x742a4891705c6 0x2c40098ac10056) (w 0x8c11d802912ca 0xb40008a91002a 0x10e43ff817f0072 0x13e421740238002)) (q (w 0x4015802d083a 0x117c1bc82c48053 0x2c1c11340298052 0x2b041058027006b) (w 0x10e400e8013122e 0x4016823b0046 0x13242ff817f0956 0xd201cc02d0a92))) (q (q (w 0x7400989170416 0xe4528817f0002 0x411d80230872 0x152401684c90bfe) (w 0xb40ed8028806b 0x4015801d086a 0x82411883148053 0x10e400e8013004e)) (q (w 0x12ac000802d0046 0xb4015854909e6 0x12c0a640278002 0x10d40168027067e) (w 0x2eac08440278002 0x7400982090062 0xa60148001005a 0x117c52f841d1199))))) (q (q (q (q (w 0xa41e4833f0096 0x2b0401386e514a2 0x7421a8013006a 0x411d80230872) (w 0x181c000c015005a 0x1d943388a908027 0x29bc5878730802b 0x6b402f818a803b)) (q (w 0x84c44680370752 0x1cdc4b28731039a 0x3e42558a6f0d36 0x6640fb8a6d1582) (w 0x9e12d81668047 0x259427e832907bd 0x10c41a480f90332 0x8c0038a910092))) (q (q (w 0x8d43294023828a 0x259441480a106d2 0x42558a6d0dea 0x8c0cc81f701f2) (w 0x66426587d68053 0x3400786b90dee 0x116c18c83f30012 0x1c548829f0682)) (q (w 0x40a280230052 0x1cc402c81248013 0x12ac1f38bcd14de 0x3e0fb80f90012) (w 0x3e400784ab0039 0x15bc00a400f83ee 0x7e200ac1bb0b2e 0x1d34245825508d2)))) (q (q (w 0x8d43668653149e 0x13400a866f0846 0x299407c86f507ce 0x8d433740158002) (w 0x96c29b8739002e 0x3e400a8ba90546 0x1a6c37a89651052 0x6640078ac114ca)) (q (w 0x2600080090956 0x278c37a88b30239 0x1e8c25782970682 0x12ac0a28009053e) (w 0x4cb750002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,223),(1,121510666362994),(2,2056429),(3,1761313),(4,74961924193759347010560031),(5,878307491057991713),(8,1121498023584923801),(9,2072690),(12,2765583718229045175016528001863727639022534687),(13,963220717485135060304172531784),(15,6509830169),(18,7114334241),(19,309521584070432314625576140826),(23,309514329630174497402702463008),(25,75264192600711141422186648),(32,9335047882586253582369),(35,9224371956933029675212),(36,8265006138415519318049),(38,16979959863),(42,127006143668339),(45,37783174906860529969782809),(46,284745856257174233466464870422),(48,139103322169538),(49,1892406),(58,1135043461982560371),(59,309514329630138468605683499040),(62,138548934844507),(63,864778000074915873),(67,114852565094406982325723196),(69,64987511238522682488291475),(71,284753715345052498620337020950),(72,14429708445),(76,138548934615101),(77,29319661174406346881310742),(85,15503622316),(87,11806208973589176360985),(93,9298280536465590632563),(94,1135012671697158205),(101,963870386017198219),(102,1414199008578461725),(114,7626810007714493832351594782195768),(125,1013428126678753425),(129,123709756268701),(135,76473782462581676963217566),(136,69823546725023105737212018),(141,75566055066678583721443484),(142,116561924391106),(143,8265006138415385100321),(157,136354474958935),(164,1139532216458084546),(172,8191327264458147045523),(178,1747451636638908488),(179,299616248522722925113529073690),(189,74960485185549672634605594),(190,203417369329699),(191,230),(192,1945691385445941304),(198,127006613602450),(199,123709286916290),(207,126035128862779262621941786),(209,31738066224962816346259490),(212,1121520016837673154),(225,14899961970),(226,1121515618656944322),(227,123709823836354),(228,1013431976714731714),(231,139103322202307),(246,995415927595483293),(247,1121515617918664857),(256,1396179110363332663),(257,31905163512812197951481212663652155414),(259,1013431426891710658),(261,1013431425616593053),(271,9335151500016058122428),(276,139103322177730),(278,864778000075456545),(282,1013431974969450649),(286,1116998273120780440),(290,1139534413803233425),(302,9335065931624144855244),(306,1044956624149086402),(314,76171514154723368744009843),(316,123709756555417),(318,1121520017173348546),(335,8191219146726578593823),(338,66497856869814173953056908),(359,981886983951990811),(361,864778000343892001),(364,123709823869136),(379,1474732),(382,12175328513094859710474),(383,619037123143232547781328076915),(384,8080642294216836841666),(391,864776895597092923),(393,12685050024),(396,123709957996738),(427,6369280797389296321104462620360763),(436,4422040718791956252649551070421024),(441,129757876076745),(448,1859699),(489,9150598492536249622680),(521,76472860111864444965453939),(574,6369280797389296321101713841291323),(606,122058811105433),(609,1008911880251097121),(624,1121523315909173362),(625,14698143858),(657,66498779238556251163148428),(658,849264650346164774728439889952),(680,10469859356),(700,96718677800160054364004384),(708,3547447),(709,3383611),(710,3416379),(719,3547457),(728,1396182410777255961),(729,3187019),(750,123709958094993),(757,16913473767),(766,1139547059865100403),(771,16980361330),(773,3416445),(778,3383667),(841,106665178448006),(883,14899699826),(919,1135026959375114318),(924,83566574952471),(934,2398346975798534291481),(936,11843647428077900193814),(937,3449209),(941,36574286124865180886564896),(947,127008022716567),(948,122056462246023),(950,15827824379233628250182),(955,76473782453564032280920245),(959,176475643273266),(960,37783174906860530037088288),(961,37782510824073876493189151),(962,15100797078),(963,1121523864993988761),(970,3514721),(971,864776895596863519),(973,1044962122311319752),(975,3383643),(985,6862904954082770862138),(989,3383607),(991,36574286084320138514333728),(992,309519768837001462063827255318),(1010,16980361403),(1023,1294366),(1027,80273610948686),(1030,15100797082),(1047,1116976274834137143),(1050,14020088512500852293692),(1056,1116999922856960055),(1057,1139544861244612796),(1074,1581237),(1083,860241),(1097,1139547610426384589),(1103,136905574113496),(1139,1121523315305160857),(1141,972895731106177177),(1144,14429708441),(1147,127008761372873),(1157,299610809352780439751368302624),(1164,616563959642325039907743424544),(1175,10670530583),(1176,1933393),(1190,12987052816778589241376),(1202,1490998),(1208,123158188507169),(1237,837756402579128347),(1245,16913334444),(1265,15503990985),(1270,9335174027362191507637),(1279,986394981693612166),(1302,136905574113464),(1303,136904768463029),(1307,195),(1316,1139513522210095258),(1327,12081004712),(1330,1523770),(1332,1245208),(1333,136349643186265),(1334,2031736),(1335,1835104),(1352,1753174),(1373,15503794321),(1374,11806461178467179749408),(1376,1572928),(1390,16711999683),(1393,981870485908709403),(1395,1116998272919207993),(1396,136904701575352),(1441,16913326249),(1445,123709823377553),(1466,1785946),(1469,8265006138415116664865),(1481,702645114417717281),(1483,309521584070553915114385768480),(1492,2064508),(1496,12987070831177367224352),(1499,284752808613717738307371589657),(1500,1139534415279677597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1c2c35185790e19 0x5ea007c6d10d76 0x240a286bb059e 0x5600086070332) (w 0x199439782350dfd 0x162c38380cd033e 0x1d342cb85990c8e 0x96c0cc86a3001e)) (q (w 0x1b4435d82cf0e1a 0x5400481450dca 0x3e00486fd0002 0x1b9426182350f2d) (w 0x3c000814500fe 0x42a540098012 0xa7c1a082d8801f 0x10ca00ac001028a))) (q (q (w 0xadc15a811b0a2e 0x4ec00c40178002 0x2a4400ec96514de 0x2ea41098b968047) (w 0x52405e896514da 0xe04532802311ee 0x514004801707e6 0x7453240178332)) (q (w 0xe0447b81991522 0x2400b8a3703da 0x11a00bc14512e2 0x145c08785fd0602) (w 0x761c088f70002 0x6654883a10031 0x6400e87831751 0x6644b281cd0426)))) (q (q (q (w 0x5145368a6f14ca 0x5144b880170012 0x70c00440179582 0x70a00bc001002e) (w 0x2c10340198002 0x51400a89e3081e 0x278c51b82068017 0x80a00ac0170012)) (q (w 0x59c05889ab0656 0x29944b281cd0426 0xdd4421825514da 0x11c17f8a91068a) (w 0x51428b85fd003a 0x5400b81990012 0x1dfc55e40238002 0x29b45328965039a))) (q (q (w 0x8e0cc8023017a 0xbfa014c7510519 0x74421804706ea 0x7600085170bfa) (w 0x7453287c11751 0x2b9c39c802904aa 0x5140118965046a 0x540cc80170012)) (q (w 0x3ac013401d8002 0x1bdc35086f907d2 0xaac15486b9039e 0x5c0048015003a) (w 0x240e180010332 0x5c0058ac10002 0x42ee40098012 0x26004817e8017))))) (q (q (q (q (w 0x56236846b0a51 0xc4a00bc0250e59 0xa6c14c8865034e 0x8e000814e803b) (w 0x562012c00102a1 0x92013c00106b2 0x40a9402b813a 0xc600083d2805b)) (q (w 0x1b9a01ac001008d 0x43f240378002 0xee000847c8073 0x1da201ec0010391) (w 0x411a40438002 0x11e00084bc808b 0xc62025c00104f9 0x41ab404f8002))) (q (q (w 0xe00181c68003 0x29a2028c9311299 0x15e51b8179008e 0x47c02187b30045) (w 0x172021c01d16f6 0xc3c3328167125e 0x20409140598426 0x1c3c2880d0196)) (q (w 0x2aec204811c80bb 0x2e4c02e80311696 0x10c0244031800e 0xb63b3802c8087) (w 0x42024c3f91231 0x2b740f78ae911ce 0x10e00e80428023 0x19ba013c3bd004d)))) (q (q (q (w 0x81202ec653015e 0x194a02fc025013a 0x19ba032ca910b62 0x189a033c63502de) (w 0x5bc2a840698956 0x74560406980d2 0x17f412e803480d7 0x1ffa01ac517081a)) (q (w 0x59a036c01d0012 0xda4255830f15c6 0x60443b894c80df 0x8042c385890f2a) (w 0x4ec035821314ca 0x12ac187407194de 0x165c146809100ba 0x23c400e82010f76))) (q (q (w 0x1ac10980711522 0x176536806d14ca 0x201c068800d008d 0x8c25580810042) (w 0x1740038017004a 0x23a003c1ff00da 0xe6c5ba8a910056 0x28dc5dc810300c2)) (q (w 0xda42558058801b 0x3451b801d04f2 0x7403740218426 0x29401440258426) (w 0x1ddc25582550ca6 0x2a4417b82bb00b2 0x10342fe80350826 0x3401080250a2e)))))) (q (q (q (q (q (w 0x28dc026801d0426 0x1ac532800700da 0x10401e402194da 0x3401882450782) (w 0x29b40bf82290426 0x1c0368021146e 0x4c03581ff14ca 0x8041078a2c801b)) (q (w 0x1340c98a5f09d6 0x1904052809a8043 0x1db432540258d82 0x940108bb70b0e) (w 0x27b425081c51522 0x83c117821f04ca 0x227c516839b05c2 0xb1c52f84eb145e))) (q (q (w 0x1341c084810326 0x4c006848715ba 0x44019401382fe 0x2b7424388930352) (w 0x7fc00e801302fe 0x11a006c00d009a 0x4602f882f1082 0xb4a009c341009d)) (q (w 0x740084021808a 0x1e041098a6c8023 0x2994035800d1752 0x7c0238642804b) (w 0x7e367867d0daa 0xbf2014c00d1751 0xf6401f8499063e 0x5941a285b307b6)))) (q (q (q (w 0xe9c1d4830911d6 0x2ec403b852d0736 0x2fc0888b7507f2 0x200ac25b002a) (w 0x11245ba84d507e6 0x54535802f0f7e 0x162c3cf860b0f2a 0x15e42cb85990b3a)) (q (w 0x7fc5378a6d0426 0xc8400d400184b6 0xd1416d838502ca 0x1e540c0803b129a) (w 0x2dd423684d50b16 0xfcc29283ff0806 0x1efc2cb859d0b3e 0x84c2bc890b005e))) (q (q (w 0x2a445378a6d0276 0xa412d806d0002 0x1c23b806b14ca 0x3ac125400182fe) (w 0x442c180230b1a 0x1ffc021801f04b6 0x7400480010052 0x138c51b80028003)) (q (w 0x1e51b80468007 0x19425585b10c8d 0x1eec0018a91000e 0xa453685790b2e) (w 0x94532806d00d6 0x1a403340038002 0x18d40ba8652800f 0x189c0ba86468013))))) (q (q (q (q (w 0x1c02280090956 0x28dc00e80131582 0x632000c0030002 0x29a43c38027045e) (w 0x2b741c0805b0176 0x2ea40bf8001090e 0x7456087ff001a 0x1245ba801914ca)) (q (w 0x2ea45608a6f14ca 0x40bf800d003a 0x66c4ff802c8007 0x2dd427183810176) (w 0x2b045378a650092 0x3400e80031752 0xe0bf800115ba 0x2b0453780570985))) (q (q (w 0x7400180170956 0x2b7413a804a8007 0x13844dd400793c6 0x42438003000e) (w 0x5fc031800d02fe 0x2001c1d30003 0x147c000400784a2 0x3612780008013)) (q (w 0x2008c1b30001 0xdc0004015836e 0x6601c8000802f 0x200dca490001) (w 0x154000401f8d26 0x4c010822c8003 0x860cd801e8027 0x6e008801b0155)))) (q (q (q (w 0x2dd45d4807d1069 0x2b0455e85990c16 0x2dd40438ba88047 0x2af42cc860b14de) (w 0x1d402940259582 0x82c11e82a503fa 0x9e04980fb008a 0x96536802512c9)) (q (w 0xa44280817d0345 0x167c30a8753068a 0x176c2e885d50116 0x1d6c1d4844b14d6) (w 0xcb45378b7507f2 0x11dc26b82610966 0x6c5a18a5f03be 0x5fc0cd801f0022))) (q (q (w 0x2b0401282131752 0x340028373004e 0x2d0c52f8093002a 0x240cd801f0022) (w 0x5fc1c0801b001e 0x7e4b28a6d003a 0x2b04011c0990045 0x6c0078009003e)) (q (w 0x2594536801d02fe 0x1e540288a6e803f 0x2b0410980e50c02 0x63c0298522804b) (w 0x82c00584b3066a 0x2c01289648017 0x8c4b2400b9522 0x120c536800b1582))))))) (q (q (w 0x341b9801f0f36 0x297c0078009000a 0x440bf801b1686 0x1600e8381002a) (w 0x2d0c52f80030041 0x64002801102fe 0x7400989708007 0x3a001c0170006)) (q (w 0x5fc0cc8003000e 0xc00c85ea8007 0x40bf400382fe 0x51b80170006) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h80 h87 h88 h95 h103 h117 h120 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u85 := (R (R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95) u119 119)
  have u83 := (R (R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95) u119 119)
  have u81 := (R u83 (R u82 (R u65 Z859 65) 82) 83)
  have u19 := (R u83 Z917 83)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1363 u19 19) u31 31) u59 59),Z2342,Z3863⟩,⟨(R u65 Z443 65),Z1545,(R (R Z2641 u119 119) u123 123),(R Z3969 u103 103)⟩,⟨Z647,Z1905,(R (R Z3093 u59 59) u64 64),(R Z4106 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2166,Z3572,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u83 (R u65 Z128 65) 83),Z1424,Z2370,Z3902⟩,⟨Z518,(R u34 (R u1 Z1666 1) 34),(R u120 Z2793 120),Z4037⟩,⟨Z668,(R u55 Z1964 55),(R Z3175 u117 117),(R Z4128 u117 117)⟩,⟨(R u18 Z982 18),Z2229,Z3620,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1445,(R Z2430 u103 103),Z3924⟩,⟨Z546,(R u98 Z1740 98),(R (R Z2938 u59 59) u61 61),Z4056⟩,⟨Z722,(R u120 Z2057 120),(R Z3225 u128 128),(R Z4160 u117 117)⟩,⟨(R u85 (R u82 Z1107 82) 85),Z2262,Z3722,(R u85 (R u82 Z1107 82) 85)⟩⟩,⟨⟨(R (R u7 Z323 7) u23 23),Z1515,Z2511,Z3946⟩,⟨(R Z613 u80 80),(R u98 Z1827 98),Z2994,Z4078⟩,⟨Z784,Z2114,Z3437,Z784⟩,⟨(R u18 Z1297 18),Z2303,Z3799,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1370,Z2356,Z3873⟩,⟨(R u65 Z452 65),Z1551,(R u120 Z2679 120),Z3973⟩,⟨Z652,(R u34 Z1917 34),Z3112,(R Z4111 u103 103)⟩,⟨(R u82 Z910 82),(R (R Z2195 u47 47) u59 59),Z3579,(R u82 Z910 82)⟩⟩,⟨⟨Z174,Z1430,Z2376,Z3907⟩,⟨Z525,(R u98 (R u65 Z1692 65) 98),(R u63 (R u55 Z2817 55) 63),Z4041⟩,⟨Z681,(R u55 (R u7 Z1974 7) 55),(R (R Z3199 u61 61) u64 64),Z4134⟩,⟨(R u83 (R u82 Z999 82) 83),Z2240,Z3639,(R u83 (R u82 Z999 82) 83)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R (R Z1470 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3929⟩,⟨Z551,Z1769,(R Z2959 u123 123),Z4062⟩,⟨Z763,Z2076,(R u127 Z3255 127),Z763⟩,⟨(R u82 Z1120 82),Z2268,Z3737,(R u82 Z1120 82)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1529,(R u34 (R u18 Z2557 18) 34),Z3951⟩,⟨(R Z617 u80 80),(R u98 Z1837 98),Z3003,Z4084⟩,⟨Z788,(R u34 Z2125 34),Z3452,Z788⟩,⟨(R u82 Z1316 82),Z2324,Z3833,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1400,Z2361,Z3878⟩,⟨Z488,(R (R Z1631 u31 31) u64 64),(R u120 Z2691 120),Z3979⟩,⟨Z657,(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128),Z4115⟩,⟨(R u87 (R u83 Z948 83) 87),Z2218,Z3595,(R u87 (R u83 Z948 83) 87)⟩⟩,⟨⟨Z187,Z1437,Z2380,Z3911⟩,⟨Z531,(R u34 (R Z1729 u2 2) 34),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z4047⟩,⟨Z705,Z2026,Z3211,Z4139⟩,⟨(R u82 Z1012 82),Z2253,Z3651,(R u82 Z1012 82)⟩⟩,⟨⟨Z288,(R u85 Z1493 85),Z2463,Z3934⟩,⟨Z562,(R Z1794 u103 103),Z2963,(R Z4067 u103 103)⟩,⟨(R (R (R Z775 u71 71) u80 80) u95 95),Z2093,Z3321,(R (R (R Z775 u71 71) u80 80) u95 95)⟩,⟨Z1265,Z2272,Z3758,Z1265⟩⟩,⟨⟨(R u1 Z408 1),Z1534,(R u98 (R u82 Z2583 82) 98),Z3958⟩,⟨Z624,(R u98 Z1841 98),Z3012,Z4092⟩,⟨Z792,(R u98 Z2145 98),Z3462,Z792⟩,⟨(R u82 Z1325 82),Z2328,Z3841,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1412,Z2365,Z3896⟩,⟨Z504,(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R u55 Z2703 55),Z3999⟩,⟨Z663,(R u98 Z1948 98),(R u127 Z3154 127),Z4123⟩,⟨(R u87 (R u83 Z961 83) 87),(R Z2222 u123 123),Z3615,(R u87 (R u83 Z961 83) 87)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1441,(R u127 Z2418 127),Z3917⟩,⟨Z542,(R u98 Z1735 98),Z2912,Z4052⟩,⟨(R Z718 u80 80),(R u120 Z2053 120),Z3221,(R Z4144 u117 117)⟩,⟨(R (R u85 (R Z1074 u81 81) 85) u117 117),Z2257,Z3703,(R (R u85 (R Z1074 u81 81) 85) u117 117)⟩⟩,⟨⟨(R u7 Z304 7),Z1503,(R (R Z2484 u80 80) u128 128),Z3940⟩,⟨Z588,(R u34 Z1810 34),Z2989,Z4073⟩,⟨Z780,Z2103,Z3337,Z780⟩,⟨Z1280,(R (R Z2297 u47 47) u61 61),Z3763,Z1280⟩⟩,⟨⟨(R u1 Z424 1),Z1539,Z2623,Z3964⟩,⟨Z634,Z1867,Z3017,Z4102⟩,⟨Z796,(R u98 Z2157 98),Z3488,Z796⟩,⟨(R u82 Z1332 82),Z2332,Z3858,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1364 u31 31) u59 59),Z2343,Z3864⟩,⟨(R u65 Z446 65),Z1546,Z2647,Z3970⟩,⟨Z648,(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64),(R Z4107 u103 103)⟩,⟨(R u82 Z906 82),Z2170,Z3574,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1425,Z2371,Z3903⟩,⟨Z519,(R u34 (R u1 Z1668 1) 34),(R u120 Z2794 120),(R Z4038 u103 103)⟩,⟨Z669,(R u55 (R u7 Z1968 7) 55),Z3177,Z4130⟩,⟨(R u18 Z983 18),Z2230,Z3632,(R u18 Z983 18)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z1447,Z2435,Z3925⟩,⟨Z547,(R u98 Z1742 98),Z2944,Z4058⟩,⟨(R Z723 u80 80),(R Z2059 u103 103),(R Z3226 u128 128),(R Z4161 u117 117)⟩,⟨(R u85 (R u82 Z1108 82) 85),Z2265,Z3724,(R u85 (R u82 Z1108 82) 85)⟩⟩,⟨⟨Z353,Z1516,(R (R Z2537 u81 81) u117 117),Z3948⟩,⟨(R Z614 u80 80),(R u98 Z1828 98),Z2995,(R Z4079 u103 103)⟩,⟨Z785,Z2115,Z3439,Z785⟩,⟨(R u18 Z1303 18),Z2309,Z3813,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u83 Z1375 83),Z2357,Z3874⟩,⟨Z455,Z1606,(R u120 Z2680 120),Z3974⟩,⟨Z653,(R u34 Z1918 34),(R (R Z3118 u123 123) u128 128),(R Z4112 u103 103)⟩,⟨(R u82 Z912 82),(R (R Z2196 u47 47) u59 59),Z3589,(R u82 Z912 82)⟩⟩,⟨⟨Z176,Z1432,Z2377,Z3908⟩,⟨Z528,(R u98 (R u65 Z1694 65) 98),(R u63 (R u55 Z2820 55) 63),Z4043⟩,⟨Z694,(R u55 (R u7 Z1977 7) 55),(R (R Z3200 u61 61) u64 64),Z4135⟩,⟨(R u83 (R u82 Z1000 82) 83),Z2242,Z3641,(R u83 (R u82 Z1000 82) 83)⟩⟩,⟨⟨Z275,(R (R (R Z1471 u21 21) u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3930⟩,⟨Z555,Z1780,(R Z2960 u123 123),Z4063⟩,⟨(R (R (R Z771 u71 71) u80 80) u95 95),Z2088,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R (R (R Z771 u71 71) u80 80) u95 95)⟩,⟨Z1235,Z2269,Z3739,Z1235⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),Z1530,(R u34 (R u18 Z2560 18) 34),Z3952⟩,⟨Z618,(R u98 Z1838 98),Z3004,Z4085⟩,⟨Z789,(R u34 Z2132 34),Z3456,Z789⟩,⟨(R u82 Z1319 82),Z2325,Z3835,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1401,Z2362,Z3879⟩,⟨Z491,(R (R (R Z1653 u80 80) u88 88) u95 95),(R u120 Z2692 120),Z3980⟩,⟨Z658,(R u98 Z1942 98),(R Z3123 u128 128),Z4117⟩,⟨(R u87 (R u83 Z950 83) 87),(R Z2219 u123 123),Z3596,(R u87 (R u83 Z950 83) 87)⟩⟩,⟨⟨(R Z190 u66 66),Z1438,Z2381,Z3912⟩,⟨Z532,(R u98 Z1730 98),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z4048⟩,⟨Z706,Z2029,Z3212,Z4140⟩,⟨(R u87 (R u85 Z1051 85) 87),Z2254,Z3661,(R u87 (R u85 Z1051 85) 87)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1496 u95 95),Z2466,(R Z3935 u117 117)⟩,⟨Z564,(R Z1795 u103 103),(R Z2964 u123 123),Z4069⟩,⟨(R (R Z776 u71 71) u95 95),Z2094,Z3325,(R (R Z776 u71 71) u95 95)⟩,⟨Z1267,Z2273,Z3759,Z1267⟩⟩,⟨⟨(R u1 Z411 1),Z1535,(R u98 (R u82 Z2586 82) 98),Z3959⟩,⟨Z628,Z1850,Z3013,(R Z4093 u117 117)⟩,⟨Z793,(R u98 Z2148 98),Z3463,Z793⟩,⟨(R u82 Z1328 82),Z2329,Z3848,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1413,Z2367,Z3897⟩,⟨(R Z510 u66 66),(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R u55 Z2712 55),(R Z4007 u117 117)⟩,⟨Z665,(R u98 Z1949 98),(R u127 Z3162 127),Z4124⟩,⟨(R u87 (R u83 Z962 83) 87),Z2223,Z3616,(R u87 (R u83 Z962 83) 87)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1442,(R u127 Z2420 127),Z3918⟩,⟨Z543,(R u98 Z1736 98),Z2922,(R Z4053 u103 103)⟩,⟨(R Z719 u80 80),(R u120 Z2054 120),Z3222,Z4150⟩,⟨(R u18 Z1087 18),Z2258,Z3716,(R u18 Z1087 18)⟩⟩,⟨⟨(R u7 Z307 7),Z1504,(R (R Z2485 u80 80) u128 128),Z3941⟩,⟨Z590,(R u34 Z1811 34),Z2990,(R Z4074 u117 117)⟩,⟨Z781,Z2106,Z3339,Z781⟩,⟨(R Z1282 u81 81),(R (R Z2299 u47 47) u61 61),Z3764,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z434 65),Z1540,(R u83 Z2624 83),Z3965⟩,⟨Z643,Z1872,Z3071,(R Z4103 u103 103)⟩,⟨Z797,(R u98 Z2160 98),Z3489,Z797⟩,⟨(R u82 Z1334 82),Z2333,Z3859,(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1366 u19 19) u31 31) u59 59),Z2344,Z3866⟩,⟨(R u65 Z447 65),Z1547,(R Z2670 u56 56),Z3971⟩,⟨Z650,(R u34 Z1911 34),(R (R Z3096 u59 59) u64 64),(R Z4108 u103 103)⟩,⟨(R u82 Z907 82),(R (R Z2191 u47 47) u59 59),Z3575,(R u82 Z907 82)⟩⟩,⟨⟨(R u83 (R u65 Z130 65) 83),Z1428,Z2374,Z3905⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),(R u120 Z2795 120),Z4039⟩,⟨Z670,(R u55 Z1970 55),Z3196,Z4131⟩,⟨(R u18 Z985 18),Z2233,Z3633,(R u18 Z985 18)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z1453,Z2446,Z3927⟩,⟨Z548,(R u98 (R Z1745 u66 66) 98),Z2946,Z4059⟩,⟨Z724,Z2064,(R Z3227 u128 128),Z4165⟩,⟨(R u85 (R u82 Z1109 82) 85),Z2266,Z3733,(R u85 (R u82 Z1109 82) 85)⟩⟩,⟨⟨(R u7 Z363 7),Z1527,(R (R Z2539 u81 81) u117 117),(R Z3949 u103 103)⟩,⟨Z615,(R u98 Z1829 98),Z2997,(R Z4080 u103 103)⟩,⟨Z786,Z2116,Z3445,Z786⟩,⟨(R u18 Z1305 18),Z2315,Z3816,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1390 u95 95) u123 123),Z2358,Z3875⟩,⟨Z459,(R (R Z1629 u31 31) u64 64),Z2682,Z3975⟩,⟨Z654,(R u34 Z1924 34),(R (R Z3119 u123 123) u128 128),(R Z4113 u103 103)⟩,⟨(R u82 Z914 82),Z2197,Z3591,(R u82 Z914 82)⟩⟩,⟨⟨Z185,Z1433,Z2378,Z3909⟩,⟨Z529,(R u98 (R u65 Z1695 65) 98),(R u63 (R u55 Z2823 55) 63),Z4044⟩,⟨Z695,Z2011,(R (R Z3201 u61 61) u64 64),(R Z4136 u117 117)⟩,⟨(R u82 Z1010 82),Z2250,Z3642,(R u82 Z1010 82)⟩⟩,⟨⟨Z276,(R (R (R Z1473 u21 21) u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3931⟩,⟨Z556,Z1781,(R Z2961 u123 123),Z4064⟩,⟨(R (R Z772 u71 71) u80 80),Z2089,Z3317,(R (R Z772 u71 71) u80 80)⟩,⟨Z1248,Z2270,Z3741,Z1248⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),Z1532,(R u34 (R u18 Z2561 18) 34),Z3954⟩,⟨Z621,(R u98 Z1839 98),Z3007,Z4086⟩,⟨Z790,(R u34 Z2135 34),Z3458,Z790⟩,⟨(R u82 Z1322 82),Z2326,Z3837,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1404,Z2363,Z3881⟩,⟨Z497,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2693,Z3990⟩,⟨Z659,(R u98 Z1943 98),(R u127 Z3151 127),(R Z4119 u117 117)⟩,⟨(R u83 Z952 83),(R Z2220 u123 123),Z3613,(R u83 Z952 83)⟩⟩,⟨⟨(R Z191 u66 66),Z1439,(R u127 Z2411 127),(R Z3913 u117 117)⟩,⟨Z539,(R u98 Z1731 98),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z4049⟩,⟨Z715,(R u120 Z2051 120),Z3213,Z4142⟩,⟨(R u87 (R u85 Z1052 85) 87),Z2255,Z3670,(R u87 (R u85 Z1052 85) 87)⟩⟩,⟨⟨(R Z298 u66 66),Z1500,Z2472,Z3937⟩,⟨Z565,Z1799,Z2965,Z4070⟩,⟨Z778,Z2096,Z3327,Z778⟩,⟨Z1268,Z2274,Z3760,Z1268⟩⟩,⟨⟨(R u1 Z417 1),Z1536,(R u98 (R u82 Z2587 82) 98),Z3960⟩,⟨Z630,Z1860,Z3015,(R Z4094 u117 117)⟩,⟨Z794,(R u98 Z2151 98),Z3465,Z794⟩,⟨(R u82 Z1329 82),Z2330,Z3849,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1421,Z2368,Z3898⟩,⟨Z512,Z1659,Z2753,Z4034⟩,⟨Z666,(R u98 Z1950 98),(R u127 Z3163 127),Z4126⟩,⟨(R u83 (R Z967 u81 81) 83),Z2224,Z3618,(R u83 (R Z967 u81 81) 83)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1443,(R u127 Z2424 127),Z3919⟩,⟨Z544,(R u98 Z1737 98),(R (R Z2934 u59 59) u61 61),Z4054⟩,⟨(R Z720 u80 80),Z2055,Z3223,(R Z4153 u117 117)⟩,⟨(R u18 Z1088 18),Z2259,Z3718,(R u18 Z1088 18)⟩⟩,⟨⟨(R u7 Z309 7),Z1510,(R (R Z2486 u80 80) u128 128),Z3944⟩,⟨Z599,(R u34 Z1812 34),Z2991,Z4076⟩,⟨Z782,Z2109,Z3341,Z782⟩,⟨(R Z1287 u81 81),(R (R Z2300 u47 47) u61 61),Z3774,(R Z1287 u81 81)⟩⟩,⟨⟨(R u65 Z437 65),Z1541,(R u83 Z2630 83),Z3966⟩,⟨Z645,Z1875,Z3087,(R Z4104 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2161 98),Z3491,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1337,Z2339,Z3860,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1367 u19 19) u31 31) u59 59),Z2345,Z3868⟩,⟨(R u65 Z450 65),Z1548,(R u120 Z2678 120),Z3972⟩,⟨Z651,(R u34 Z1916 34),Z3111,(R (R Z4109 u103 103) u117 117)⟩,⟨(R u82 Z909 82),(R (R Z2193 u47 47) u59 59),Z3578,(R u82 Z909 82)⟩⟩,⟨⟨Z172,Z1429,Z2375,(R Z3906 u103 103)⟩,⟨Z524,(R u98 (R u65 Z1689 65) 98),(R Z2804 u117 117),Z4040⟩,⟨Z671,(R u7 Z1971 7),(R (R Z3198 u61 61) u64 64),Z4132⟩,⟨(R u83 (R u82 Z998 82) 83),Z2235,Z3637,(R u83 (R u82 Z998 82) 83)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1469 u21 21) u31 31) u61 61),(R (R Z2456 u47 47) u64 64),(R Z3928 u103 103)⟩,⟨Z550,Z1746,Z2957,(R Z4060 u117 117)⟩,⟨(R (R Z747 u31 31) u47 47),Z2070,(R Z3229 u128 128),Z4167⟩,⟨(R u82 Z1119 82),Z2267,Z3735,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),Z1528,(R u34 (R u18 Z2551 18) 34),Z3950⟩,⟨(R Z616 u80 80),(R u98 Z1836 98),Z2998,Z4082⟩,⟨Z787,(R u34 Z2122 34),Z3451,Z787⟩,⟨(R u18 Z1308 18),Z2323,Z3823,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1394,Z2359,Z3876⟩,⟨Z486,(R (R Z1630 u31 31) u64 64),(R u120 Z2690 120),(R Z3976 u117 117)⟩,⟨Z656,(R u98 Z1936 98),(R (R Z3120 u123 123) u128 128),Z4114⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2217 u123 123),Z3593,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩⟩,⟨⟨Z186,Z1436,Z2379,Z3910⟩,⟨Z530,(R u34 Z1719 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z4045 u117 117)⟩,⟨Z704,Z2020,Z3208,Z4138⟩,⟨(R u82 Z1011 82),Z2252,Z3644,(R u82 Z1011 82)⟩⟩,⟨⟨Z287,(R u85 Z1482 85),Z2462,Z3933⟩,⟨Z557,Z1792,(R Z2962 u123 123),Z4066⟩,⟨(R (R (R Z774 u71 71) u80 80) u95 95),Z2091,Z3318,(R (R (R Z774 u71 71) u80 80) u95 95)⟩,⟨Z1254,Z2271,Z3756,Z1254⟩⟩,⟨⟨Z406,Z1533,(R u98 (R u82 Z2577 82) 98),(R Z3956 u117 117)⟩,⟨Z622,(R u98 Z1840 98),Z3010,Z4090⟩,⟨Z791,(R u34 Z2137 34),Z3460,Z791⟩,⟨(R u82 Z1323 82),Z2327,Z3840,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1407,Z2364,Z3895⟩,⟨Z498,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2697,(R Z3993 u103 103)⟩,⟨Z660,(R u98 Z1944 98),(R u127 Z3153 127),Z4122⟩,⟨(R u87 (R u83 Z960 83) 87),(R Z2221 u123 123),Z3614,(R u87 (R u83 Z960 83) 87)⟩⟩,⟨⟨Z194,Z1440,(R u127 Z2414 127),Z3916⟩,⟨Z541,(R u98 Z1732 98),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z4050⟩,⟨Z716,Z2052,Z3220,(R Z4143 u117 117)⟩,⟨(R u87 (R u85 Z1063 85) 87),Z2256,Z3697,(R u87 (R u85 Z1063 85) 87)⟩⟩,⟨⟨(R u7 Z302 7),Z1502,(R Z2482 u128 128),Z3938⟩,⟨Z584,(R u34 Z1800 34),Z2966,Z4072⟩,⟨Z779,Z2102,Z3333,Z779⟩,⟨Z1274,Z2276,Z3762,Z1274⟩⟩,⟨⟨(R u1 Z421 1),Z1538,Z2594,Z3961⟩,⟨Z632,Z1866,Z3016,Z4100⟩,⟨Z795,(R u98 Z2154 98),Z3467,Z795⟩,⟨(R u82 Z1331 82),Z2331,Z3854,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z1423,Z2369,Z3901⟩,⟨Z513,(R u34 (R u1 Z1663 1) 34),(R Z2776 u56 56),Z4035⟩,⟨Z667,(R u55 Z1961 55),(R u127 Z3166 127),Z4127⟩,⟨(R u18 Z981 18),Z2228,Z3619,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1444,(R u127 Z2427 127),Z3923⟩,⟨Z545,(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),Z4055⟩,⟨(R Z721 u80 80),(R u120 Z2056 120),(R Z3224 u128 128),(R Z4159 u117 117)⟩,⟨(R u18 Z1095 18),Z2261,Z3719,(R u18 Z1095 18)⟩⟩,⟨⟨(R u7 Z315 7),Z1513,(R (R Z2487 u80 80) u128 128),Z3945⟩,⟨(R Z612 u80 80),(R u98 Z1826 98),Z2992,Z4077⟩,⟨Z783,Z2112,Z3385,Z783⟩,⟨Z1288,(R (R Z2302 u47 47) u61 61),Z3794,Z1288⟩⟩,⟨⟨(R u65 Z440 65),Z1542,(R u83 Z2636 83),Z3968⟩,⟨Z646,(R (R Z1901 u103 103) u117 117),(R (R Z3092 u59 59) u64 64),(R Z4105 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2163 98),Z3495,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1341,Z2341,Z3861,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
