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
private def s2400052 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524816023577) (lf 68725987057693) (lf 3449251)) (node (lf 117110136283283) (lf 1745097) (lf 15504007367) (lf 100066161770526)) (node (lf 120407060603027) (lf 53331750412305) (lf 9298276040562678857908) (lf 639043)) (node (lf 3825606697) (lf 999917878962077846) (lf 3277107) (lf 3825606697))) (node (node (lf 110511187370119) (lf 9150418326558640242840) (lf 139103053717661) (lf 100065222246416)) (node (lf 30238650327047) (lf 963880284776317062) (lf 16846266595) (lf 475171)) (node (lf 990895282651873420) (lf 102158438020455122562727954) (lf 2056435) (lf 16913031292)) (node (lf 1466419) (lf 136903762043093) (lf 3522881) (lf 1466419))) (node (node (lf 5301854225) (lf 106115557138589) (lf 1585320401323098192) (lf 86871619387416)) (node (lf 100615985488007) (lf 15638012041) (lf 1933544) (lf 119858981978166)) (node (lf 18144022437905) (lf 6241820755) (lf 1139544861982818492) (lf 136353804124246)) (node (lf 7852171315) (lf 8265118743802991411352) (lf 3211609) (lf 7852171315))) (node (node (lf 5570224147) (lf 1581240) (lf 1089997568963535042) (lf 10469269532)) (node (lf 972878684850667656) (lf 13758980237) (lf 68727597867123) (lf 1876026)) (node (lf 417827) (lf 1761367) (lf 3211543) (lf 15436914790)) (node (lf 31339772796951) (lf 9224371956933029675162) (lf 3342691) (lf 31339772796951)))) (node (node (node (lf 13020315782) (lf 106115288719529) (lf 139103322218715) (lf 3219847)) (node (lf 117110136348821) (lf 1876181) (lf 66527500754985) (lf 13087522846)) (node (lf 1286173) (lf 123709085556881) (lf 1693419988130267192) (lf 14630469699)) (node (lf 1384585) (lf 66526426882133) (lf 3506487) (lf 1384585))) (node (node (lf 110512261243017) (lf 172627352576026) (lf 9298167940976811344028) (lf 13087408144)) (node (lf 84023517546404981246148614) (lf 7047094345) (lf 2056419) (lf 14362001443)) (node (lf 1288047087694594070) (lf 133605361361107) (lf 1711436585663037532) (lf 827470)) (node (lf 63225878437907) (lf 123709622509721) (lf 3227973) (lf 63225878437907))) (node (node (lf 1187857) (lf 105565801316508) (lf 123710025212121) (lf 10201096216)) (node (lf 7896026205551422750854) (lf 50033081278475) (lf 1990771) (lf 126456051843126)) (node (lf 53328528793617) (lf 6241820693) (lf 3187075) (lf 15369715802)) (node (lf 12416622771) (lf 9150593986187708924056) (lf 3440987) (lf 12416622771))) (node (node (lf 14161191059) (lf 680003) (lf 958565) (lf 10469531676)) (node (lf 50029859676187) (lf 15906611405) (lf 136905641320661) (lf 16912449594)) (node (lf 1876137) (lf 1540279456911376406) (lf 3391773) (lf 16912449637)) (node (lf 170427993702422) (lf 1810525) (lf 3309933) (lf 170427993702422)))) (node (node (node (lf 4764917767) (lf 106115288703129) (lf 139103053766861) (lf 3441021)) (node (lf 47830433718291) (lf 56630687948871) (lf 15638257833) (lf 123155906297886)) (node (lf 86322065875085) (lf 14027399313) (lf 136905574121688) (lf 1876163)) (node (lf 15637749897) (lf 66526426882121) (lf 3440955) (lf 15637749897))) (node (node (lf 614411) (lf 35738222026797) (lf 15101321431) (lf 123154966773776)) (node (lf 87421443301511) (lf 14564270279) (lf 1639370194458083372) (lf 16241279011)) (node (lf 122056462254230) (lf 120410953375891) (lf 139105067180221) (lf 16643981390)) (node (lf 133602945179827) (lf 136904298930389) (lf 3342667) (lf 133602945179827))) (node (node (lf 114358941221000) (lf 1441187618913452080) (lf 1013431976714764496) (lf 119856968712216)) (node (lf 84628054252200188107210760) (lf 5436448843) (lf 1666395641519685682) (lf 12885426234)) (node (lf 53328528777241) (lf 16443416787) (lf 3285391) (lf 138553095848026)) (node (lf 12685090997) (lf 1558296054712582170) (lf 3318163) (lf 12685090997))) (node (node (lf 12013756563) (lf 1728707) (lf 2007269) (lf 119857237147676)) (node (lf 32437673615379) (lf 663631) (lf 134706483601589) (lf 117660629778496)) (node (lf 1384583) (lf 119311441748119) (lf 3440927) (lf 138553901154406)) (node (lf 35737953558581) (lf 53332555816989) (lf 3424627) (lf 35737953558581)))) (node (node (node (lf 13355901063) (lf 136902151184553) (lf 123709890928797) (lf 83572547584016)) (node (lf 47832447000599) (lf 127008023060679) (lf 16712016041) (lf 133051511095326)) (node (lf 121506572181645) (lf 63228026200147) (lf 1121530463204868280) (lf 16241942642)) (node (lf 7315365933) (lf 66526963769417) (lf 3375425) (lf 7315365933))) (node (node (lf 13691486349) (lf 68723570860061) (lf 14967038111) (lf 133050571571216)) (node (lf 118209782161559) (lf 15638077641) (lf 16980484301) (lf 12214362166)) (node (lf 18144022470681) (lf 8929206032956583854226) (lf 1139548161054703836) (lf 14362124374)) (node (lf 133053122248883) (lf 123709622395033) (lf 3408215) (lf 133053122248883))) (node (node (lf 1543675923) (lf 12953551032) (lf 123709823844560) (lf 133051108442136)) (node (lf 828746454143238280) (lf 7315628109) (lf 1126034063570518194) (lf 14362001466)) (node (lf 35736342700049) (lf 16443482325) (lf 3514795) (lf 133055940280416)) (node (lf 16443220149) (lf 122610245066955) (lf 3490145) (lf 16443220149))) (node (node (lf 15944596496403) (lf 1646787) (lf 6913024071) (lf 133051376877596)) (node (lf 50031738707987) (lf 647239) (lf 139104664330421) (lf 126456722931776)) (node (lf 1892535) (lf 999917878962176198) (lf 3195173) (lf 1892535)) (node (lf 66524279136281) (lf 68725987057749) (lf 3252619) (lf 66524279136281))))) (node (node (node (node (lf 1204359) (lf 106115288719541) (lf 105180088500219139439820828) (lf 3506553)) (node (lf 99516339658901) (lf 1876169) (lf 127558852821190) (lf 10603675678)) (node (lf 120407194820755) (lf 53331750395921) (lf 2039929) (lf 1597518)) (node (lf 3288670217) (lf 999917328870719638) (lf 3359031) (lf 3288670217))) (node (node (lf 92919001391241) (lf 33539064487963) (lf 139103053652125) (lf 9664151568)) (node (lf 47830836371463) (lf 1035937878814244998) (lf 1941731) (lf 12885426211)) (node (lf 990895282651824268) (lf 120410953392339) (lf 16846315739) (lf 14362001486)) (node (lf 63225878454323) (lf 119311441764505) (lf 3547567) (lf 63225878454323))) (node (node (lf 5301854219) (lf 139101174472885) (lf 1585320401323098144) (lf 100065759117336)) (node (lf 118208171532423) (lf 8560262142083443769480) (lf 15839592656) (lf 123157516910646)) (node (lf 35736342749209) (lf 7852433491) (lf 2056415) (lf 138552827412566)) (node (lf 7852204085) (lf 9150593986187843240088) (lf 3293529) (lf 7852204085))) (node (node (lf 10134659219) (lf 1597507) (lf 827491) (lf 100066027552796)) (node (lf 972878684850651272) (lf 14832771277) (lf 112434528969722038816768052) (lf 15435874362)) (node (lf 811043) (lf 48934106587159) (lf 3490073) (lf 16241279077)) (node (lf 170428060852274) (lf 9224371956933029609626) (lf 3211625) (lf 170428060852274)))) (node (node (node (lf 73735) (lf 106115288719513) (lf 123709890977949) (lf 3375485)) (node (lf 954862087519248530) (lf 1026937276964864194) (lf 13282128667113555558440) (lf 10603839518)) (node (lf 85835946946058649289785356) (lf 14027432081) (lf 1693419988130136120) (lf 14631329882)) (node (lf 1908905) (lf 53332287348809) (lf 3522871) (lf 1908905))) (node (node (lf 900812294115631238) (lf 172627285393434) (lf 9298167940976811278492) (lf 9664315408)) (node (lf 87421443301523) (lf 5436416009) (lf 1859787) (lf 14630469667)) (node (lf 122606218076311) (lf 120410819158163) (lf 1711436585663037500) (lf 1876046)) (node (lf 92484965266054652776169490) (lf 136903762043081) (lf 3293509) (lf 92484965266054652776169490))) (node (node (lf 5436219409) (lf 138551351550132) (lf 123710025212113) (lf 13087473688)) (node (lf 1253401) (lf 12175202411205714526218) (lf 64329148424243) (lf 133053121708086)) (node (lf 53330676293663) (lf 7852433429) (lf 3195139) (lf 126458467762266)) (node (lf 12685058227) (lf 1794139) (lf 3490139) (lf 12685058227))) (node (node (lf 10403111059) (lf 811075) (lf 1876195) (lf 13087506460)) (node (lf 32437539397651) (lf 15906480269) (lf 136905641320629) (lf 12885450816)) (node (lf 1876149) (lf 1540278906820018198) (lf 3490077) (lf 16913309820)) (node (lf 101717107957911) (lf 53332555817045) (lf 3285391) (lf 101717107957911)))) (node (node (node (lf 10134560903) (lf 136902151184565) (lf 121510733389981) (lf 3506557)) (node (lf 30238650343447) (lf 47834057990151) (lf 136904835915977) (lf 10604027934)) (node (lf 103914386186381) (lf 15101206673) (lf 136905574121656) (lf 15435874371)) (node (lf 4094042157) (lf 66526426882073) (lf 3506491) (lf 4094042157))) (node (node (lf 5033385995) (lf 35738222026781) (lf 15101321375) (lf 9664503824)) (node (lf 100615985504407) (lf 15638012103) (lf 2072813) (lf 16912449571)) (node (lf 14899470490) (lf 133605092909203) (lf 139105067049149) (lf 16912449614)) (node (lf 133602810945683) (lf 123709622493337) (lf 3162451) (lf 133602810945683))) (node (node (lf 13959831692) (lf 1441187618913452064) (lf 123709958095064) (lf 123155503644696)) (node (lf 101715094462601) (lf 7315497035) (lf 1666395090623021106) (lf 548922)) (node (lf 35736342732817) (lf 14832836821) (lf 3293443) (lf 15033213024)) (node (lf 12416622741) (lf 1558295504352788506) (lf 3375457) (lf 12416622741))) (node (node (lf 14161240211) (lf 1859779) (lf 1892455) (lf 123155772080156)) (node (lf 32437673615371) (lf 5302214727) (lf 139104933028053) (lf 119859653066816)) (node (lf 1892521) (lf 122610110881991) (lf 3490079) (lf 136355683172466)) (node (lf 35737953558569) (lf 68725718605909) (lf 3506547) (lf 35737953558569)))) (node (node (node (lf 1630343) (lf 136902151184537) (lf 139103322218701) (lf 85771570872336)) (node (lf 30238650327059) (lf 118210990497927) (lf 15638012073) (lf 136350046027806)) (node (lf 846763051944411276) (lf 63228026216531) (lf 16980599027) (lf 16643981379)) (node (lf 7315234829) (lf 66526963769369) (lf 3408193) (lf 7315234829))) (node (node (lf 2080514059) (lf 68723839311925) (lf 1008928926708973726) (lf 136349106503696)) (node (lf 100615985488019) (lf 14027399305) (lf 843855) (lf 13087719478)) (node (lf 18144022470673) (lf 8929206034056095482002) (lf 1139548161054703804) (lf 15369683030)) (node (lf 133052988022930) (lf 136904298930329) (lf 3424599) (lf 133052988022930))) (node (node (lf 1812111379) (lf 12953551032) (lf 1859683) (lf 136349643374616)) (node (lf 972861642219094152) (lf 7315496973) (lf 1126034063570387122) (lf 14630469690)) (node (lf 53328528744465) (lf 14832803989) (lf 3547567) (lf 136354475212896)) (node (lf 16443154581) (lf 122610245001371) (lf 3514795) (lf 16443154581))) (node (node (lf 46731190542357) (lf 1679555) (lf 128108608643271) (lf 136349911810076)) (node (lf 50031738707979) (lf 1712209) (lf 9298276040563618513108) (lf 133053792796736)) (node (lf 1892487) (lf 8191327264458147414166) (lf 3227941) (lf 1892487)) (node (lf 35737953542169) (lf 53332555767837) (lf 3375481) (lf 35737953542169))))) (node (node (node (node (lf 1597575) (lf 101717107974297) (lf 123709890978005) (lf 3539321)) (node (lf 117108525703317) (lf 1745101) (lf 1908841) (lf 105563719991326)) (node (lf 119857237680274) (lf 53331750363153) (lf 66528305946681) (lf 14362001475)) (node (lf 7046832169) (lf 1777753) (lf 3408183) (lf 7046832169))) (node (node (lf 110511187435657) (lf 172627352576050) (lf 9298167940976811344076) (lf 105562780467216)) (node (lf 47832447049751) (lf 1646665) (lf 2056429) (lf 1597475)) (node (lf 1302559) (lf 133605092925651) (lf 2056411) (lf 14630469710)) (node (lf 32439284424723) (lf 123709622509769) (lf 3178821) (lf 32439284424723))) (node (node (lf 5301854215) (lf 139101174472861) (lf 1585320401323032608) (lf 10201022488)) (node (lf 118209782210711) (lf 1663051) (lf 1933520) (lf 12214640694)) (node (lf 53328528793625) (lf 6241853525) (lf 2048222) (lf 123159932829786)) (node (lf 4094074901) (lf 9150562459341049888920) (lf 3359067) (lf 4094074901))) (node (node (lf 10403094675) (lf 581699) (lf 860261) (lf 10469457948)) (node (lf 1269787) (lf 15906513101) (lf 112434676543674628493180980) (lf 16241279034)) (node (lf 10773348927599370633250) (lf 1540279456911474758) (lf 3522841) (lf 16242221170)) (node (lf 1396146674501828630) (lf 9224362949183415074970) (lf 3309929) (lf 1396146674501828630)))) (node (node (node (lf 188423) (lf 136901614297257) (lf 139103053766869) (lf 3391869)) (node (lf 1237015) (lf 1630279) (lf 16712016103) (lf 117658348077086)) (node (lf 85837127663781805736280084) (lf 15101206729) (lf 1693419987324829752) (lf 15033172035)) (node (lf 12416524425) (lf 66526963769431) (lf 3359035) (lf 12416524425))) (node (node (lf 900812294652502150) (lf 1548349) (lf 9298154428528259072156) (lf 117657408552976)) (node (lf 100615582834835) (lf 7047159881) (lf 137454793015498) (lf 15033172003)) (node (lf 10671571094) (lf 133604958691475) (lf 1711436585662906428) (lf 15435874382)) (node (lf 92487031319405306755432466) (lf 119311441666201) (lf 3342661) (lf 92487031319405306755432466))) (node (node (lf 44533509398541) (lf 138551351550108) (lf 123710025179345) (lf 10201186328)) (node (lf 48932092911641) (lf 14698520779) (lf 1666395641519816786) (lf 136351656640566)) (node (lf 18143888220177) (lf 14564368595) (lf 3227907) (lf 133055537627226)) (node (lf 12148170901) (lf 1558296054712647754) (lf 3539291) (lf 12148170901))) (node (node (lf 12013723795) (lf 1630403) (lf 1908965) (lf 10469621788)) (node (lf 50029725442067) (lf 5436465227) (lf 139104664576213) (lf 13087801408)) (node (lf 15302295720) (lf 122610110882003) (lf 3359007) (lf 133056342933606)) (node (lf 101167352135830) (lf 53332555817037) (lf 3359091) (lf 101167352135830)))) (node (node (node (lf 1122439) (lf 136901614280857) (lf 139103053766813) (lf 3539325)) (node (lf 47830836387863) (lf 56630687883271) (lf 136904835915945) (lf 15369224222)) (node (lf 121506572230797) (lf 1008921229187940496) (lf 136905573990584) (lf 15436636262)) (node (lf 3288702989) (lf 66526963769429) (lf 3522875) (lf 3288702989))) (node (node (lf 112710479126669) (lf 68723839311931) (lf 14967070935) (lf 15369109520)) (node (lf 118208171548823) (lf 13490512009) (lf 1941709) (lf 12214288438)) (node (lf 14899470486) (lf 133605361344659) (lf 139104664527069) (lf 119861129461846)) (node (lf 133602945163411) (lf 136903762026649) (lf 3342675) (lf 133602945163411))) (node (node (lf 13959831688) (lf 1441187618913386528) (lf 123709958095056) (lf 15369175064)) (node (lf 119309428007063) (lf 6241787981) (lf 134706483585203) (lf 1597498)) (node (lf 53328528777233) (lf 16443449557) (lf 3326211) (lf 15369764960)) (node (lf 16443187381) (lf 122610379350227) (lf 3408225) (lf 16443187381))) (node (node (lf 14161436819) (lf 630857) (lf 7047274595) (lf 15369207836)) (node (lf 50029859659787) (lf 5302214727) (lf 139104933028021) (lf 123158187999296)) (node (lf 15503646889) (lf 122609976631495) (lf 3522847) (lf 138554706460786)) (node (lf 35737953558553) (lf 68725718605901) (lf 3539315) (lf 35737953558553)))) (node (node (node (lf 84122371432583) (lf 136901614182553) (lf 123709890863261) (lf 86871082516496)) (node (lf 47830836371475) (lf 127007083520135) (lf 136904835670185) (lf 138549069316126)) (node (lf 990878240020267148) (lf 63228026183699) (lf 2072827) (lf 16644595832)) (node (lf 35737416605713) (lf 103972048106303450790821912) (lf 3440961) (lf 35737416605713))) (node (node (lf 5301739531) (lf 68723839311917) (lf 1843297) (lf 138548129792016)) (node (lf 118208171532435) (lf 15638143177) (lf 15906709713) (lf 12214452278)) (node (lf 35736342749213) (lf 1744981) (lf 1139548161054572732) (lf 126458199326806)) (node (lf 133053122240658) (lf 136903761928345) (lf 3490135) (lf 133053122240658))) (node (node (lf 3422724115) (lf 12953551032) (lf 13060754226330580041762) (lf 138548666662936)) (node (lf 972878684850667668) (lf 14027432139) (lf 1126033512673722546) (lf 15033172026)) (node (lf 53330676293657) (lf 16443416725) (lf 3383707) (lf 138553498501216)) (node (lf 9002857885867424759956) (lf 9224371956933029675210) (lf 3539297) (lf 9002857885867424759956))) (node (node (lf 86321931657363) (lf 1745091) (lf 15638257891) (lf 138548935098396)) (node (lf 87421711769747) (lf 53331750412365) (lf 9150688575524852891828) (lf 136352327729216)) (node (lf 126456052383878) (lf 999917878962176150) (lf 3260709) (lf 126456052383878)) (node (lf 66524816023605) (lf 68725987057741) (lf 3408249) (lf 66524816023605))))) (node (node (node (node (lf 1597587) (lf 136901614297269) (lf 123709890977997) (lf 3187075)) (node (lf 117110136316053) (lf 1876173) (lf 66527500755017) (lf 10603749406)) (node (lf 119857371898002) (lf 15101206733) (lf 1693419988130267224) (lf 14362894422)) (node (lf 1515689) (lf 53332287348821) (lf 3424567) (lf 1515689))) (node (node (lf 110512261177481) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 9664225296)) (node (lf 47832446984199) (lf 5973352521) (lf 1941707) (lf 639011)) (node (lf 2080595991) (lf 118211795902611) (lf 2072701) (lf 15033172046)) (node (lf 63225878470707) (lf 136904298930391) (lf 3195205) (lf 63225878470707))) (node (node (lf 1216014781417340934) (lf 139100905971869) (lf 1585320401054597152) (lf 105563317338136)) (node (lf 7895918115861830975622) (lf 50033081294923) (lf 1900752) (lf 15369420854)) (node (lf 35736342749201) (lf 5973385237) (lf 3162371) (lf 14630559834)) (node (lf 7852171285) (lf 9150593986187843141784) (lf 3391835) (lf 7852171285))) (node (node (lf 12013707411) (lf 614467) (lf 893029) (lf 105563585773596)) (node (lf 32437673631771) (lf 14027432077) (lf 139104933028083) (lf 16643981370)) (node (lf 1482921) (lf 1540279456911474710) (lf 3375389) (lf 16644874360)) (node (lf 170428060852246) (lf 9224371956382669815962) (lf 3244397) (lf 170428060852246)))) (node (node (node (lf 581639) (lf 136901614297241) (lf 121510733455517) (lf 3416479)) (node (lf 17044108140563) (lf 47834058006599) (lf 15638257865) (lf 119857371365406)) (node (lf 85837127663781805736280076) (lf 123709085524113) (lf 136905641238745) (lf 15033983072)) (node (lf 15637881001) (lf 53332287348761) (lf 3391803) (lf 15637881001))) (node (node (lf 106507) (lf 35738222026805) (lf 15101321435) (lf 119856431841296)) (node (lf 118207768879251) (lf 14027399367) (lf 1941613) (lf 15435874339)) (node (lf 122056462254230) (lf 133605361377491) (lf 1711436585126035516) (lf 16241279054)) (node (lf 100617462112403) (lf 136903762043033) (lf 3342663) (lf 100617462112403))) (node (node (lf 9731932296) (lf 138551150149788) (lf 123709890961617) (lf 117657945423896)) (node (lf 84628054252200188107210772) (lf 119860459299010) (lf 1666395641519816754) (lf 138550679928886)) (node (lf 35736342732825) (lf 14832804051) (lf 3260675) (lf 136354072559706)) (node (lf 16443154611) (lf 1558296054712647706) (lf 3244381) (lf 16443154611))) (node (node (lf 14161207443) (lf 1663171) (lf 1941733) (lf 117658213859356)) (node (lf 50031738724379) (lf 5436465223) (lf 139104664576181) (lf 12885540928)) (node (lf 1499305) (lf 119311441748167) (lf 3408159) (lf 136354877866086)) (node (lf 1515577) (lf 68725987057755) (lf 3391859) (lf 1515577)))) (node (node (node (lf 1237127) (lf 106115288604825) (lf 139103322218709) (lf 3383707)) (node (lf 47830433718279) (lf 98531217785703672605851654) (lf 16712016073) (lf 126454441230366)) (node (lf 103914386137229) (lf 1728595) (lf 136904768684216) (lf 16241279043)) (node (lf 7315267629) (lf 53332287332377) (lf 3350935) (lf 7315267629))) (node (node (lf 13691388045) (lf 68723570860077) (lf 14967070879) (lf 126453501706256)) (node (lf 118207768879239) (lf 14564335817) (lf 16980484301) (lf 105565330604086)) (node (lf 122056462254230) (lf 8043744303020015894674) (lf 139104664527037) (lf 123159664394326)) (node (lf 100067639189650) (lf 136904298930377) (lf 3359063) (lf 100067639189650))) (node (node (lf 114358941221000) (lf 1441187618644951072) (lf 123709958062288) (lf 126454038577176)) (node (lf 101715094446217) (lf 5436448781) (lf 1126034063570518226) (lf 639034)) (node (lf 53330676293661) (lf 14564368533) (lf 3449251) (lf 126458870415456)) (node (lf 12685058197) (lf 122610379350171) (lf 3440993) (lf 12685058197))) (node (node (lf 7748434236364146507923) (lf 11953940565911115726914) (lf 7047274567) (lf 126454307012636)) (node (lf 50031738740763) (lf 647243) (lf 136905641074869) (lf 15369502784)) (node (lf 1499271) (lf 118211661586583) (lf 3178789) (lf 138555109113976)) (node (lf 66524816023607) (lf 68725718605853) (lf 3309941) (lf 66524816023607)))) (node (node (node (lf 110510650499207) (lf 7084382990303170461848) (lf 139103322218653) (lf 9663963152)) (node (lf 47832446984211) (lf 127008023044231) (lf 9150634525732254580904) (lf 12214255651)) (node (lf 990895282651873428) (lf 102158438002440724053245970) (lf 16980599003) (lf 16912449603)) (node (lf 35737416572945) (lf 123709622509781) (lf 3506497) (lf 35737416572945))) (node (node (lf 5301739527) (lf 68723839311901) (lf 53332555800657) (lf 85772107743256)) (node (lf 118209782145171) (lf 14564270217) (lf 15839592656) (lf 117659958689846)) (node (lf 53328528793629) (lf 5973385299) (lf 1139548160517701820) (lf 133055269191766)) (node (lf 1482805) (lf 9150593986187843240136) (lf 3539287) (lf 1482805))) (node (node (lf 1812127763) (lf 1581244) (lf 16309346531) (lf 86871887822876)) (node (lf 7969822186296669536392) (lf 14832738507) (lf 2007157) (lf 827450)) (node (lf 53330676293649) (lf 9003002018649834406036) (lf 3244303) (lf 15435874405)) (node (lf 1499191) (lf 8191345281055680184474) (lf 3309923) (lf 1499191))) (node (node (lf 117108257235091) (lf 1679561) (lf 15638257863) (lf 10603487262)) (node (lf 120407194837147) (lf 53331750412361) (lf 9298262528114529304756) (lf 138551351017536)) (node (lf 1384489) (lf 972895731106496662) (lf 3309861) (lf 1384489)) (node (lf 66524816023593) (lf 53332555702301) (lf 3424633) (lf 66524816023593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15b23bcc2b70515 0x1dee2cc856d8c2e 0x3dc094477d8252 0x1a6c373814b0eff) (w 0x156c2d047818e9e 0x1e0e30085fe8b43 0x117c24147858b3a 0x1e261d6828a8f0f)) (q (w 0x17fc3c5c6010bad 0x1e3628584470bff 0x174a3c7c14b088d 0x185c2fd47918ada) (w 0x1e5630b85d28f27 0x174c2c6c6170b19 0x16ac2e8857e8f2f 0x160a3ccc27702ca))) (q (q (w 0x9cc25647938f26 0x7bc0f6479b84de 0x1e7e16e87788f3b 0x15d23d0c5590c05) (w 0x2943bf45758ab6 0x1e9603581328f47 0x1e9e0f7808d03d9 0xe023d4c0b10269)) (q (w 0x51c31847ab816e 0x7dc0f147ad8296 0xacc23f849e8f5f 0x94611a82508f63) (w 0xb23d9c1d50a01 0xabc15147b5802a 0x1ee60e481b68f6f 0x8943ddc58d0b31)))) (q (q (q (w 0x8d43dfc2530f7b 0x4d23e1c14b0f83 0x12cc25f47c58866 0x11541a6879e8f8f) (w 0x10bc1f183e108a6 0x173c2fc85a887c7 0x145a201c40304ee 0x12cc25645a9875e)) (q (w 0x1e7e108816c8b9f 0x1f26306860f0ba9 0x4d23e5c4970a21 0x1c1c00447cd816a) (w 0x15762ae860a8f9f 0x167c3e8c5db0bb1 0x86c1dd85188fa7 0x1f5623684710ece))) (q (q (w 0x161a3ebc30d08ad 0x1e4422245578aae 0x1834307859a8b0f 0x171630b85c48fb3) (w 0x15642c947db8ba6 0x163e307858e8fbb 0x1f742e547df8ade 0x1f8638580088fbb)) (q (w 0x223f1c5c50c15 0x1bb400447e58e42 0x1fa638780088fcf 0x3f43f5c6d50011) (w 0x106c20b828a8fdb 0x1e7e10b879e8fdf 0xde23c4c3a30f11 0x9c41ee47f1865e))))) (q (q (q (q (w 0x185c2c147f384de 0x1e863d0850a8feb 0x16623fbc7850a15 0x1fee0f387f98fea) (w 0x16223fec1a1044d 0x15cc0f387ff8ab2 0x11bc23885389003 0x201630085ba9007)) (q (w 0x20261b488078ae2 0x17ec2dbc6170b6d 0x20362ab85709017 0x69c2b987ff03d1) (w 0x204635d8008901f 0x1d023d0c7a10b79 0x204e37886bf03ee 0x1b3240ac4110515))) (q (q (w 0x205e36186bf071a 0x183240cc5b70ba5 0x15642b9460d8c1e 0x15ce1d785148ab3) (w 0x1d6a40dc18b02d9 0x207636186f503ee 0x15f40d685510b01 0x154639d816c835b)) (q (w 0x14ea2bec5a504ed 0x5b240fc46f08e2 0x2ac098476b8ed6 0x208e27385149043) (w 0x206a412c4310a89 0x145428b847109d6 0x9b41388382904f 0x20ae2c785849053)))) (q (q (q (w 0x20be0f4882d844e 0x171a418c1030261 0x20d62dc88338c1e 0xf3a41bc48d0ee1) (w 0x139c28848398636 0x20f6246873c9077 0x1a2a41fc4b90989 0x19f2420c6970976)) (q (w 0x2102421c2350466 0x20a40044845891a 0x1c8c25d873c908f 0x212e38180089093) (w 0x135a426c1cd0115 0xdf2427c46b08e2 0x214e1d18851864e 0x131426082b9093d))) (q (q (w 0x1a5c0738676893f 0x11c428948558dc6 0xaf4263485788da 0xfdc3a24859856e) (w 0x17c242dc6730eba 0x18062c885f18c02 0x94a30bc6170bd9 0x217629687d98fb2)) (q (w 0x17b242fc60f0b09 0x63c161455d8aba 0x17f630685fc8bdb 0x151a430c7bb044d) (w 0x42bb88638c0e 0xe6c285486582ca 0x21a6270869a90cf 0xaa2f7c60f0bdd)))))) (q (q (q (q (q (w 0x21a434e486b857e 0x15242a3800090d3 0x152627084d08a8f 0x21b6112882b03d1) (w 0x1432437c1030fd1 0x21ce0f388718f26 0x21d60fa81f70cb5 0x94c43bc7bb0451)) (q (w 0x21ee127825a90f3 0x165243ec1a70455 0x1384296455b8ab6 0x219e0fc88668b2b) (w 0x118243fc0bd026d 0x1634305446188d6 0x131415c83149103 0x8b429e48838982))) (q (q (w 0x12cc29c488589be 0x22260fb8684910f 0x222e37681f70e39 0x2052446c1a709a5) (w 0x1fe40f24815881a 0x14e2448c253111f 0x89a449c53f03b2 0x82412d4895834e)) (q (w 0x226625784be912f 0x226e137827107cd 0x16942d9c6070b65 0x227627087328c0f) (w 0xa2a44fc1f90df9 0x8e433348a1880e 0x22961a9828a9147 0x229e1cf83a50515)))) (q (q (q (w 0x171a454c3b70515 0x75427f485f90be 0x2282455c5110a2e 0xe4c28548ad880a) (w 0x22c63258008915f 0x984459c1d104bd 0x443185a4916b 0xd3c22945a584ee)) (q (w 0xc34145486386fa 0x144423888aa916f 0x115c17184529173 0x9fc14283c51177) (w 0x115415b8452917b 0x2306116853e917f 0x19ba461c3550a71 0xa2a462c73501de))) (q (q (w 0x10aa013c169004e 0xdf2214c429050a 0x1e243d5442b865e 0x231e1ac84d68f57) (w 0x2326288818f0a29 0x232e1c182b106f9 0x110a0d6c1ad02c9 0xb7c1f048cd8f22)) (q (w 0x25409443e787ce 0x23460d781ec919f 0x792469c60f0add 0xc6c0d383cf10be) (w 0x23563ef822890bf 0x94a46bc3a706f9 0x1fdc12948d9847e 0x1b0c18986208fef))))) (q (q (q (q (w 0x1afa46dc15d02b2 0x10dc21c86c10636 0x237e24684c691bb 0x23861b48819088d) (w 0x1dfc2e3c8d30b8d 0xa2a469c0f707a2 0x131a471c3b90766 0x80428688e5890a)) (q (w 0x22a61d888a891cf 0x2245bc307116d 0x1e4422348e982f6 0x23ae07381288f23) (w 0x233c04a838f1011 0x186409d863e91db 0x23c628d853891df 0x110a479c3ef07a1))) (q (q (w 0x16c247ac3cf0fb6 0x416585550b2e 0x16c63ff85bc8597 0x20340f247ff83ca) (w 0x110a47bc129101b 0x4a22ddc5bb0f16 0x2024094478b8f22 0x111a404c0a50f23)) (q (w 0x91412e48f985fe 0x16b62d6827691f7 0x160a47ec5210a89 0xbec22245838f2a) (w 0x23fe25e85108f2b 0x16f2480c4990a25 0x168c2c545bd8bb6 0xde400c837c8b17)))) (q (q (q (w 0x240e10785148033 0x14a482c239044d 0x184c29749078072 0x7a22ecc5d90bb6) (w 0xa8c1bc46138b16 0x83428b40198032 0x242e1d384509213 0x1142486c0a50251)) (q (w 0x17442fb48ff91fe 0x139613b84e50b56 0x7b2487c80506cd 0x61c28b491180de) (w 0xa8248ac4951227 0x144248bc4830036 0x139c4784919891a 0x13ac0d884da9237))) (q (q (w 0x247e07b83d0923b 0xf22490c8190881 0xf261bc83830172 0x14022d5c5ab04ed) (w 0x248e26b84dd039e 0x1312492c5ff0a0d 0x181c13b49278616 0x172e2ed85ca8c0f)) (q (w 0x23c2494c08506bd 0x1e5c113492b881a 0x24be16784ac925b 0x94a498c0b30269) (w 0x105c47847858f0a 0xb1425648f189da 0x24d6116825a9267 0x24de22a835308ad))))))) (q (q (q (q (q (q (w 0x14b249cc4850a0d 0x123425f493b9102 0x24fe00b81ec927b 0x1ed2230c27308c1) (w 0x19c42647b58312 0x13ee23884fa80cf 0x13f219bc271066d 0x11c427f44fd88e2)) (q (w 0xa8613682a089ff 0xb3a19cc2710671 0x9c419d42cf84de 0x1ec623687b08677) (w 0x1eca151c26d0545 0x11c428047b388e2 0x213621988ba8a03 0x122a485c4311215))) (q (q (w 0x11a4271448b88ca 0x6ae0b081aa89c7 0xc82258c4670961 0x9a418f432184d2) (w 0xa5e1328296863f 0x214a22ec16308b9 0x10cc0994853815e 0x1ede13687b69283)) (q (w 0xb2a4a1c439026d 0x154c00042cb84ce 0x15562aa80008aa7 0x22a5c54b0001) (w 0x153c000454d8a9a 0x153e2bb81648003 0x5922bbc57902c9 0x15fc0b245798af6)))) (q (q (q (w 0x9de2d3827682cb 0x158a2b4c60f0ad1 0x176c2b545638bb6 0x15962d185648ad7) (w 0x15da2a5c6090a95 0x182413b45778c12 0x15362fc854c84ef 0x22bcc5f90af1)) (q (w 0x17442e140018bd6 0x154e2e885528af7 0x15522bfc5d10b55 0x9ac22e45558b2e) (w 0x62c3d8445d88c6 0x168e13980088b2f 0x222d3c6a50011 0x1a2400445ab84c6))) (q (q (w 0x174638a80088b87 0x222edc7190011 0x1c7400445eb8cd6 0x182631480088bf3) (w 0x15fa307c14511d9 0x89a1c4c3910712 0x3bc48243918b1e 0x7ae0f587b88d4b)) (q (w 0x15123d8c51b0a89 0x8cc12948ed8a46 0x251617484c4920b 0x1e624a3c2a70f31) (w 0xd9a243c4870912 0x4ca244c50b1016 0xe442b7494981ca 0x252e074890c8723))))) (q (q (q (q (w 0x1372463c34f118d 0x16924a6c4d906a2 0xcda4a7c293051e 0x15542f0495180ea) (w 0x107418484548bc3 0x2556061813492a7 0x4124abc31709b5 0x3a446749598006)) (q (w 0x1e760d0879c92b7 0x243e2b88393121d 0xf3a49ac1ef1269 0x20d41b3495d8fc6) (w 0xc6c1c98095079e 0x122604c848892bf 0x14b24b0c5c7079d 0x257611c80ef12ba))) (q (q (w 0xf3a4b1c2f707a1 0x259629686a50996 0x243a4b3c77b04a5 0x2641b3490f812a) (w 0x12260fc848892d3 0x142a4b5c09506cd 0x16842fd8253110a 0x15124b6c5bf0b6e)) (q (w 0x15fc2f4496f8866 0x178c24549718962 0x178422e45778aee 0x178e06081348bc3) (w 0x25ce0f284cb0a15 0x239a4bac141119d 0x25724bbc5710f06 0x8d43fb495d87ee)))) (q (q (q (w 0x14e24bdc20112f3 0x137c28a497d89e6 0x25924bfc52d03de 0xf3a4b2c3f701de) (w 0x13f24c0c0e907ee 0x12d426244fd83b2 0x14e427e853e9307 0x261616f84ac89fb)) (q (w 0x110218fc607063d 0x17541b2860785de 0x261e2e48833100a 0xbcc220881906c9) (w 0x261e4c383cd05da 0x261a4c4c4390a89 0x2d41be498b8636 0x108c145498d8872))) (q (q (w 0x10e43e6498f8842 0x230e1a988c29323 0x8044c9c15d04a5 0xde40378338932b) (w 0x179c25849978702 0x266624784828bcf 0x121444c499b8532 0x97a4cec5070a52)) (q (w 0x117c4cd499f848a 0xacc15784be9343 0x131415c84c09347 0x148422f8922934b) (w 0x26a622f84ac934f 0x146c276832509ad 0x16b402185549357 0xda40308320935b)))))) (q (q (q (q (q (w 0xbc422349af86ca 0x26ce21b85449363 0x26d625a82cd0959 0x14944dbc4350a89) (w 0x26ee120816c9373 0x15124dec2e100a1 0x1f2422149bf8a4a 0x94c3e984429383)) (q (w 0x271625184829387 0x117c4d482df125d 0x272614f8380938f 0x1f1a2c3c5870251) (w 0x11524e5c2b7057a 0xe7c22949cd916e 0x265a4e7c431139a 0x131a4e8c2810532))) (q (q (w 0x1e0c4ce49d3891e 0x123c230499d8c1a 0x147425987c7125e 0x275e24787c693ab) (w 0x38407180630115 0x26ce29289b280c7 0x2766209840f0515 0x14b40f784df0a25)) (q (w 0x17542d0860d04a6 0x237c17d84450bba 0x176422249db891a 0x4ca2ecc4010472) (w 0x277e07f89dd886e 0x26d24f0c4b90a71 0xe8414549b58a4a 0xac448b49e38756)))) (q (q (q (w 0xed414549e58906 0x86c13049e7877a 0x24641ac88aa8437 0xb8c3bc49e9891a) (w 0x125c455477986a6 0x12d425f48ab8502 0x27b625b828a93d7 0x9524f7c23504a5)) (q (w 0x81c28949f1846a 0x25447049f389ea 0x121424149f5828a 0x27e6103851493ef) (w 0x76427f49fb89ee 0x27fe28e854493fb 0x12cc500c4990981 0x234072812c9407))) (q (q (w 0x281e45b89ea940b 0x1312504c5c50799 0x13ac4fc4a0b85f6 0x246e40a891a93f3) (w 0x4a2506c23513b5 0x1f442234a0f8126 0x284e17184c49423 0x254626b895109b1)) (q (w 0xa2a4b2c23912c9 0x9d414b4a15896a 0x17c2aa82cb0b5e 0xf341e780110066) (w 0xa2a008c36706ca 0xe3c4b4427586a2 0x20544be828a852f 0xc6c00842cb8a3e))))) (q (q (q (q (w 0x16be28e88868023 0x110c2ea899d0bad 0x133c0d081ec92d3 0x17fe2ff844292fb) (w 0x7924cec281084d 0x230c1454a178996 0xefa50cc4b31396 0x14ba50dc27f050a)) (q (w 0x124426048999132 0x16dc2e28010943b 0x6aa008c4430ba6 0xe3422341ab8b02) (w 0x8d40d388908b03 0x287e49284469123 0x13f2510c5bd0be5 0x145a27ec2850972))) (q (q (w 0xd9a511c495043a 0xc6c1b24a258636 0x28a627087f6944f 0x8a2515c0bb0261) (w 0x13d428a4a2d8fba 0x28c627a853c945f 0x28ce29c87790a21 0x115c22a83b70fdd)) (q (w 0x28d6277853c876f 0x28de14582e9097d 0x12fa42fc09910bd 0x14e625c85390a1e) (w 0x145412e835913f9 0x28e61aa84fe93fb 0x2251dc0ef079d 0x204251ec01700de)))) (q (q (q (w 0xea41c04a3f81fa 0x290e10086cc9483 0x270a522c2390a5d 0x1552523c39b0402) (w 0x94a524c0f101e6 0x14b2525c1fd0476 0x70e11d82530386 0x293620e84190515)) (q (w 0x7ee11781fb04a5 0x1af2527c0410c41 0x5b2528c6c90976 0x13842664a538d8e) (w 0x295e020868094ab 0x25a627083ef12d1 0x294a52cc3f111e9 0x9041308a5b842e))) (q (q (w 0x1adc3318a5d84be 0x5140a5813f0c86 0x1af44c386be94bf 0x297c340843911ba) (w 0x27da46ec3ef12d2 0x17ec266850708b6 0xd9c2dc85b70bde 0x1b244718643012a)) (q (w 0x1a0418d84bb1306 0x10c421986bf0d7a 0x1b3427088dd0d86 0x23761c286c70d76) (w 0x12ec4b4c48d0d91 0xec445486bd140e 0x298636386bb13ef 0x1afc24689eb13c5)))))))) (q (q (q (q (q (q (q (w 0x1aec25d898b0d92 0xfbc35e83850d8e 0x237453089eb8d86 0x237c36448dd8d96) (w 0x26c2530c6bd0976 0x141c3018a638fa2 0x1b3427084c7090a 0x1b0c3408a5f14c2)) (q (w 0x1b0421784370d7a 0x2376365838511ba 0x1b3c52fc4b30989 0x262c35e48dd91ba) (w 0x23742a24a6187de 0x1e0c472850694cb 0xfbc29486118c22 0x1af2472c4e1070a))) (q (q (w 0x18843408a678082 0x239422a86c294d3 0x12cc14586cf06a6 0x1b1c35d84af096a) (w 0x131446e86cb10b2 0x1b341d389ea91cb 0x147436786cb11ca 0x298436749eb94ca)) (q (w 0x27dc3614a618a3a 0xe1436386bb14c2 0x27ac35f8a650d96 0x27de17983d293d7) (w 0x23964f588e50d99 0x239436088dd137d 0xd541a684d691bb 0x117c4da828b11cb)))) (q (q (q (w 0x260c14549eb8a42 0x1484528845f11ca 0x216436386bb11ba 0xf3c072813091bb) (w 0xc5c4c386bf06e2 0xdc61c286c307de 0xe0c06180bd1021 0x17141b8898b0d7e)) (q (w 0xbec1f784410ba6 0x10434088fd0d96 0xc1c36189bf0d82 0xe1446e830b0c42) (w 0xdc44ff86ce86e3 0xefc21c8a5686e3 0x18841b884c1091a 0xa1418582e5060e))) (q (q (w 0x12ec36488dd10b2 0x12b423e84c086e3 0x27124c3c4bb0d92 0x12ec3648987097a) (w 0x16524c3c8dd0a86 0x98435b49c5846a 0x142c0f7820114af 0x261e4c3854494c3)) (q (w 0x22ce13088b30441 0x299624184a10981 0x1afc4c5c3ef1315 0x1aec47187890d86) (w 0x25ea535c3850d8e 0x138445986b711b6 0x22ce32183850d9a 0x29ac459848d14c9))))) (q (q (q (q (w 0x1ad436586c102e6 0x147429085250d9e 0x12ec36488dd130e 0x138449c48db86e2) (w 0xed425386cd0982 0x24e61c288cf0c86 0x24e417c812711c1 0x17742eb85750f06)) (q (w 0x1a0421a86bf088e 0x1b3c36189bf086e 0x1b2c1aa8525110e 0x236c25d86c913d6) (w 0x1de442c83710516 0x237417d86bb0d8e 0x9045294939870a 0x198c35b811f12f7))) (q (q (w 0x1a0449c813f0296 0x26fc1ed843702e6 0x1b2446d83570d86 0x21641b8828b0976) (w 0x1aec36388dd0ef2 0x40c0bd881087b7 0x15c43c18a609273 0x138449c868112ea)) (q (w 0x1afc321862101ca 0x238c18983e10d9a 0xf6c21783b1114e 0x27ac44386cb0d9e) (w 0x23743bc83850a4a 0xd341aa84bb0d92 0x1b1c42c83710516 0xdc446d82cf0d76)))) (q (q (q (w 0xd3419b43718d7a 0x221e0e5853c87b7 0xfbc46dc921144d 0x24861f7844091bb) (w 0x228249cc8190f1d 0x281c45448a186a6 0x12d426049758762 0x12ec3648987891a)) (q (w 0x6c15049eb8d7a 0x1aec4f589e3140f 0x27ae1b888590d8e 0x1b0453581731165) (w 0x148429286b50d96 0x1b3c4f584bb0d92 0xa2c1a983550b5e 0x1af435d86c710b2))) (q (q (w 0x15141b989169167 0x1aec26388b30902 0x12ec364837110b2 0x1b241b8847f0d7a) (w 0x130a459c6bd0976 0x12d425d86c908fe 0x248427089248987 0x147429086cf0d96)) (q (w 0x121423d86c1095a 0xbec36684c1137e 0x286c1b984c305ba 0x22cc25a8371087a) (w 0x1af425d86c913d6 0xc1c2614373870a 0x1af41b986c306e2 0x130c4538a068987)))))) (q (q (q (q (q (w 0xdc442c86c70d76 0xf321b8c3730d86 0xd921b9c4430fb6 0xf1a261c3d3106a) (w 0x9821e1c3c30502 0x84412e43c7842e 0x972459c2410fb7 0x19409149218482)) (q (w 0x62c0be49258242 0x286e01b811c93d7 0x197a530c21114b5 0x12144394a6582aa) (w 0x14941f04a6b8906 0x952536c28b06a6 0x1fec12b487790ee 0x29c606187e894df))) (q (q (w 0x6da539c06d0011 0x29d626e84d7039e 0xa8a418c0bd1061 0x29de1c1837d0562) (w 0xf9c5364a798662 0x29be0fa8a6e94db 0x4d253dc15d0ca1 0x54c12a4a7d817a)) (q (w 0x2f44584a7f8466 0x69c2684a818c9e 0x2a1642b87669507 0x78a543c1a703c5) (w 0x29b2544c5990fea 0x20a41c1837d0532 0x30405d87ce94db 0x14aa546c1371517)))) (q (q (q (w 0x216450a45fd8bfa 0x3b403c810c942b 0x3b624b84be80f3 0x189225fc0a506cd) (w 0x2a3e37a86850292 0x19b23ffc7ff052d 0x2a4636b868b01ce 0xa2a549c4010885)) (q (w 0xf64256846f10b2 0x15141b68951136a 0xf6626b827111ca 0x232428a81c902d9) (w 0x13641ec851108da 0x2a563b2816c87b3 0x208254bc6e102d9 0x1a540b648218206))) (q (q (w 0x17f62fe85089533 0x1eca54dc6f702d9 0x257254ec4d9129a 0x17fc285495d89c2) (w 0x2a861a78336953f 0x19f2010c02101b5 0x1942551c3ef07e2 0x131a552c74f0736)) (q (w 0xfc43324aa7916e 0x12cc2604aa98dba 0x21fe07e887e9557 0x250a556c301088d) (w 0x10e44aa4aaf818a 0x19c420087509563 0x22743974ab39546 0x18f42708638913b))))) (q (q (q (q (w 0x16ee2dd8a24956b 0x13c02a82e70071 0x2ae60118054956f 0x245a55dc4df12ad) (w 0x10b255ec28308da 0x216a55fc27f0502 0x2afc45f485b9566 0x2afe10c8260917f)) (q (w 0x2b062178431066d 0x2b0e184830f0515 0xb8c3f78815084d 0xc52562c359131e) (w 0x9406d4315850a 0x9e445b89d2958f 0x10c452049d38502 0x2b2625988929483))) (q (q (w 0x2b1629d8ac50a7d 0x131a565c48d0981 0x22dc2284acd8932 0x244e24c8912959f) (w 0x23fa568c4f50a21 0x1fbc29e85410a86 0xa9c1c7831e91ff 0x110c0d382d700f6)) (q (w 0x1e4087810d088a 0x15a43e882271476 0x166c2cf858d0b8a 0x8cc07782530b32) (w 0x20544c7868f0cbe 0x1a440ae85af07d2 0x1a14320868111fe 0x7441098215040e)))) (q (q (q (w 0x1a1c34a868903de 0x1e624b84f50d26 0x145247fc4b30a75 0x2a6427a8ad100f2) (w 0x16ba03cc6831226 0x20fc1454ad18a1e 0x125c568877906a6 0x20fe03c86950d12)) (q (w 0x1a2434a8779098d 0x144a568c83f00f2 0x12e414584f3030e 0xadc34a86890982) (w 0x20fc03c8a99098e 0x2b560e8851295a7 0x1ffa2a0c4f50a82 0x7bc18d8099034e))) (q (q (w 0x144c34c868f0d02 0x1a0c28d851f13e6 0x2b5429e47ff89ea 0x1a3432086910ffe) (w 0x12e44f189e71152 0x2b4456984f50a82 0x1a543448079107e 0x1506188828a80f3)) (q (w 0xce44cb80030545 0x20fe123853c8fff 0x1a3a4f9c9e307b5 0xac43c34ad187de) (w 0x5cc54c4ad3857a 0x148426b84eb15ab 0x245454c4ad788be 0x29b621a8a6c95b3))))))) (q (q (q (q (q (q (w 0x170a56dc1b315a9 0x2b6e56d801b8036 0x2b761508003066d 0x2b7e14f83330b85) (w 0x2b8614582cd15b9 0x24bc571c3350b85 0x2b7c570827f053a 0x129c56d84dd129a)) (q (w 0x117c29086950d12 0x135c2788ad4925f 0x2b6e22f8521064a 0x2b7c56d89ed1245) (w 0x26a422f86950d12 0x245a4f6c521125e 0x117c34489ed08fe 0x1c429a83e493db))) (q (q (w 0xcd426b84dd1246 0x2b861c9848895b7 0x1a02572c4ef15a9 0x19041c9848903da) (w 0x1d451e806901be 0x2b9449187b3062e 0x170c56d895109be 0xa6414e82b50d1a)) (q (w 0x26a44f682810562 0x1a54344869b125e 0x2b6214ec45f0a42 0x122614e84eb0562) (w 0x122448b84951531 0x13ac22f868915be 0x2b5c14e4489853a 0x1d400d429d8912)))) (q (q (q (w 0x148414e84d709b2 0x123c145401b88be 0x5ec2e1429d896a 0x122626b84d900ea) (w 0x13c414e492f89d6 0x1a543448a990912 0x1e1c22f818b0a42 0x47c32f49ed8036)) (q (w 0xf4c1e680ef07d2 0x141c1c280dc95af 0x190456b85c90f06 0x1cc347868d15c2) (w 0x1a0c2e18ae30666 0x28f40f6868102f6 0x76c2778923062e 0x13c40e781d903aa))) (q (q (w 0x24bc244869b09be 0x121422f86950d12 0x26a4162801b0f0e 0x62c54c852113da) (w 0x191200dc01b0f0e 0x190a244c6e70726 0x194a497c6cd0726 0x1d6a4d4c38d0726)) (q (w 0x26a64d4865b071e 0x27b639b839b0c9d 0x98256bc39b0c81 0x10e409a4ad98412) (w 0x135403a81ba95b7 0x27b43a041bb839e 0xe3c39149ed9352 0xacc00c4adf8c9a))))) (q (q (q (q (w 0xe3c3ac4ae386f2 0xaec0154ae58cb2 0x2ba61208a9895cf 0x48c29f82eb006d) (w 0x9fc47187d695d7 0x8641098a9895db 0x144c1aa8a1495df 0x14841ec4a158a2e)) (q (w 0x2bce09c8a0e95e3 0x2af60b98abd02d9 0x1a4215ac2b50055 0x1eb63d6861d02be) (w 0xaa57ac8a708ad 0x20c0714af78026 0x299e533862095f3 0x228257dc4f90515))) (q (q (w 0x2c440843a5874a 0x92429f48a18156 0x9fc14283c095fb 0x28f61388a3c95ff) (w 0x2a2a3f8c4350fe1 0x82c5304a8b818a 0x1eb63d68a8e8417 0x24aa450c0b31141)) (q (w 0x10e4418492b89da 0x208621b88209063 0x22aa530c51d1591 0x4e44ad48ab8506) (w 0x2a365578a8c92b7 0xa724f9c27113e5 0x143d5429d88de 0x248e42789228f57)))) (q (q (q (w 0x286218fc269063d 0xe3c4fa4a198a3a 0x271e29089c693eb 0x121a4eac27913a9) (w 0xb3c256448788ca 0x275613f89d4951f 0x11a523c15d148d 0x96a023c54d0abe)) (q (w 0x4fc33e454d83aa 0x140426c455f8eba 0x8fc42e4aaf929a 0x289c27087a09593) (w 0x2c0650387868f43 0x2c0e101824304b5 0x18f2582c16f02da 0x19b2583c7330602))) (q (q (w 0x96a584c61b0602 0x5bc0b642038406 0x2c3605d88d09617 0xa1c587c46f151d) (w 0x1302589c46b1623 0xe02237c46d08de 0x5bc24f4b158546 0x3f45154b1782f2)) (q (w 0x2c660a886669457 0x1652586cb0d02d9 0x10dc4764b1b8fc6 0x2c761218a9891db) (w 0x144a03dc07b0f31 0x5dc0044b1f891a 0x2ec06080089643 0x3060ec85128177)))))) (q (q (q (q (q (w 0x1652591cae904b9 0x1d9c0b64b258472 0x1d1451287368ecf 0x13843a14b278eb2) (w 0x17fc2864b298e7e 0x26043f1852c8bff 0x2cae19583e48fc7 0x1302596c0b903d9)) (q (w 0xc6c2664b2f8946 0x3a41fb895e9663 0x2cce235816c92bf 0x1d3a1a8c35109fd) (w 0x1b3227fc67b07ee 0x2545124b3589c2 0x2ce649786be966f 0xe0c41482b11149))) (q (q (w 0xe4c51242b186fa 0xae415b85168707 0x2cee03581ec8573 0x165259ec0bf03d9) (w 0x2aec296455d8aba 0x1f242ca4abb879e 0x28e428b47c98886 0x2644394a398a26)) (q (w 0x792439c1f90726 0x8345994b3f834e 0x30c5404b41840e 0x19540b64a8186c2) (w 0x2d1621a87249687 0x19c25a3c72b02d9 0x2a140b64b4981ce 0x2a1612d82430a06)))) (q (q (q (w 0x13025a5c5f10ae1 0x2a1424c825b0a6e 0x2a1654284990a26 0x5b25a4c0f71691) (w 0x2d3e1098b4d88de 0x2a165428b518432 0x193a5a9c00302f9 0x18625aac0a50126)) (q (w 0x48a5abc15502a2 0x3dc5074037806e 0x3bc07b865e941f 0x2d6e020872496b3) (w 0x1b625aec0e90cc9 0x2d7e3228683012a 0x2d5432180950d7d 0x14c629884c096c3))) (q (q (w 0x5b25b1c75502d9 0x14c412f4b658ec2 0xf9c15883e08a63 0x41a158c435065e) (w 0x2940f343e7800e 0x2da60738af296cf 0x94a5b5ca7306f9 0x225b6c1f50286)) (q (w 0x2dc60578b6f816e 0x47c08d80350849 0x2a0e18d8a828237 0x2dce238846d0a21) (w 0x2dd632b81430d2d 0x9cc138827d1245 0x8fc1fb87e296ef 0x85410e8b468fc7))))) (q (q (q (q (w 0x2dee51683d096f3 0x15fa258c5e90961 0xfe42d645e987f2 0xe6447c4b7d87fa) (w 0x17a61fe85e891f3 0x21225bfc6010449 0x7645c0c4d908be 0x260a5c1c5270496)) (q (w 0xe144f3878f05f6 0x1cec3e188130a2a 0x193c2c987d10e0e 0x8942c6859916da) (w 0x1e3e35f86f1046a 0xfd40cb82ad12e1 0x14ac285850907e6 0x204c594859504a2))) (q (q (w 0x212439a8b1f0e82 0x15143c78737085e 0x1e0c29387390e0a 0x163430585990b22) (w 0x1afc39f81a7044a 0x1452128c6f1046a 0x2e0c1284b298776 0x149c12581d903a2)) (q (w 0x79a5c1c68d0db2 0x16341148a490142 0xe642cc8b7d0fea 0x204c3fb825310ba) (w 0x1aa439c87050e82 0x1bc40a582350d7e 0x15440b98848970b 0x137c5c284eb170f)))) (q (q (q (w 0x15e42f34b859702 0x14b40cb83fd0af3 0x1e3c12a84df0a56 0x7cc0f885990c16) (w 0x8943e1858d03de 0x52c5c2873f034e 0x8d435f86a90e72 0xfa408f45e78de2)) (q (w 0x19bc2c985cb079e 0x1cc07b87e30452 0x8d42178ac10e6a 0xa74262478f862e) (w 0x269c3c785449583 0x76c293873b1092 0x1a3437884eb09e2 0x1cdc5c08b8709be))) (q (q (w 0x2a1a3c7c68d0bce 0x16442ab825103de 0x8d439f81a7044a 0x13ea5c0c6bf0de2) (w 0x245c5478285107a 0x11cc3838545085e 0xb642ef857f054a 0x116c22e8341095e)) (q (w 0x133c268852b0a5a 0x21242398b8109be 0x16442c685f10c16 0x1e3c39f81a7044a) (w 0x1ce438285e70e6e 0x1bc411a85270d7e 0x13ee36c8b830d1a 0x115c22984191585))))))))) (q (q (q (q (q (q (q (q (w 0x1e3e4a988e30bcf 0x1f025c0c62d0cde 0x2e0439b47c1834e 0x1cec0a58147027a) (w 0x2e060a1864f0e0e 0x2e0435f87c10e7d 0x2e06378868d0a86 0x204c2528acb1091)) (q (w 0x2e0636c85211702 0x1bc09644fb89f6 0x253426e833700e6 0x2e0e424845f11da) (w 0x16645c2c7f5150d 0x2a1a5c4c253170f 0x8942c88b8b8aae 0x2e3639f81a7046a))) (q (q (w 0x20f428b898713cd 0x7bc40981f50c9e 0x2e0c4248473171a 0x1bc435f87070e76) (w 0x2e0e07e812c907b 0x253419b4b8f8156 0x20b459f4b9189ba 0x13ec41e86d8905b)) (q (w 0x1ac00b87ce907b 0x2e56290883c9727 0x1cd41f789db1091 0x3944174b97846a) (w 0x69c09a8133011a 0x20f42a18b950e7e 0x1afc378823509f6 0x20cc55d44fb8db2)))) (q (q (q (w 0x61c2a8482f8c1a 0x2aee13088b5107b 0x8aa5cac55b0451 0x14525ccc56f0b1e) (w 0x24825cdc4eb0426 0x22d427d49218426 0x2e7441e8260973b 0x7d40f244fb89f6)) (q (w 0x2af40d987ce907b 0x1c1c424845f02f6 0xabc2634abd89f6 0x73c0e48250973b) (w 0x13ec5c08abd0372 0x151a128c68d0db2 0xd40274abd8142 0x2e7e0128a4c9703))) (q (q (w 0x8d45cb88130f7d 0x25ba3dfc8ed0de2 0x6843df87370a42 0x36400a87ce8f7f) (w 0x6dc3dc808d039a 0x19bc3278b8f10da 0x68435f815702ba 0x9443df86f1046a)) (q (w 0x4d20e6c6d909f6 0x1cdc21981331726 0x2e320e6c251039a 0x7244248b1f1026) (w 0x1afc0e681b9039e 0x73636c86f109f6 0x16400682a70b49 0x14b416b802f0696))))) (q (q (q (q (w 0x4340948443088a 0x15643e8860b021e 0x89c2c9858d0ad6 0x16611c80e70802) (w 0x96a0e6cabb0399 0x1542128c1cb0392 0x1244555434b848e 0x734259874289f7)) (q (w 0x14fc4d2898e8f7f 0x21b6383873b0966 0x12cc26084911091 0xb0415d84c691db) (w 0x13bc3df853a92df 0x146c476834b0aa2 0x3225c6c1cd0e86 0x2e542ee4b9380fa))) (q (q (w 0x12cc50985ae972f 0x204c273851513ce 0x21e4383873b03de 0x39c11981cd0e86) (w 0x2e3437886d90cde 0x139c4ab48798d1a 0x2e36476834a92af 0xc7a5d0c1cd0e86)) (q (w 0x79422181a5072e 0x20cc2ab85d3079e 0x15bc2b8856d05a2 0x3dc3bf88d30b0e) (w 0x10544c78735054a 0x1544277853d07d2 0x1c1c39d873911da 0x2e8428d84c90db2)))) (q (q (q (w 0x2d840e687430e6e 0x1afc378864f03ea 0x13bc4768550872f 0xe5c20f8ba10a7a) (w 0x21e434687430a36 0x16645b64397839a 0x8cc0738af30ada 0x21e432783970cde)) (q (w 0x1a3437886bf0db2 0x161e0128054872f 0x146c1a58a350aa1 0x234e1f88a3a90f3) (w 0x280251acb8d0a79 0x1474436834b0a6e 0x21b62598aca8697 0x1d0c4248b891026))) (q (q (w 0x1cfc35f86f1039a 0x20c0ee4af38db2 0x2e361f6844483bb 0x1d0c3df851d0a7d) (w 0x2bcc3dfc22d039a 0x2e864f3851695e7 0x1eba579c39715e5 0x2e962cc8ba38fea)) (q (w 0x1cfa43cc8ed10f1 0x1afc36c81a7072e 0x21e643c8742872f 0x1692476c42f07c1) (w 0x284018833f05a2 0xf3c22184450136 0x172c3e8877f123e 0x3dc11385930ab2)))))) (q (q (q (q (q (w 0x107c39a82a50e6e 0x1ce43828415131e 0x1a3438386a90e76 0x39c4304ba787d2) (w 0x284017854690c3 0x6542a788eb0136 0x164c2b58559021e 0x94c0f981f1044e)) (q (w 0x1aa439c870504aa 0x39c1f486f10d7e 0x1afc5d3866f10c2 0x1634115402f8d1a) (w 0x247a2b5c0f70b32 0x151c018822b0fba 0x3dc094809b0142 0x110c18c839c90c3))) (q (q (w 0x15b441985d3079e 0x208c39f88610ade 0xef42a781650af6 0x7bc40981f703e6) (w 0x1afc35487390e0a 0x1bc407b82a50196 0x18b4188858682cb 0x1c14430854f033e)) (q (w 0x95c5cc86a90e72 0x1cdc07b856b02ca 0x10544c7841f0e6a 0x8c4119822f0cde) (w 0x1afc383873b005e 0xbe1f4868d0de2 0x105439a880d0efd 0xe445b4416583ea)))) (q (q (q (w 0x594337823301ce 0x2bcc017864f16c2 0x1d0c35f86d9072e 0xbe34686f1039a) (w 0x212453084fb0aa1 0x1d0c09e866f083e 0xbc0a58737039a 0x21e2017c6f10d1a)) (q (w 0xd2c51a4165839a 0x1d0c5c488130a3a 0x1cfc36c81cd0de2 0x114a117c6bf02ca) (w 0x2122152c9cd0762 0xd2e5c787cf02f6 0x4d44a4808d1059 0x7d40ae87370866))) (q (q (w 0x1cfc0d3834b0c9e 0x1afc36c822f02ca 0x16ba0b2c6f1005e 0x1efc0b2422f89be) (w 0xc7e163831e82cb 0x114c22a83b31585 0x7344ff87428697 0x146c273853c8723)) (q (w 0x69419f831e872f 0x234c1e8844311f2 0x17145c287d1044e 0x94c2cc859f0b1a) (w 0x1afc39c87411026 0x1bc40ab83f10466 0x6944368848834b 0x1c8c33781cd0e86))))) (q (q (q (q (w 0x10dc39a8165118a 0xe4421987370db2 0x1ac0824165805e 0xcfe25989a4863f) (w 0xec6383873b131e 0xec433788c50349 0x1c8c0b281cd0e86 0x10dc39a84330e6e)) (q (w 0x69636c802f0722 0x21644d285350a21 0x1c1c39d898f092e 0x1cfc0d089568763) (w 0x171444a822711a6 0x6544a3456b8b1a 0x7cc0f8834705ae 0x43408784450886))) (q (q (w 0x159c2e9825304aa 0x8cc0ab856b0b32 0x6941d8866f118a 0x10dc21987350e6e) (w 0x5941f483910a86 0x1ce438286f1005e 0x1d0c35f86d90d52 0x1e54262402f839a)) (q (w 0x5960c38260821b 0xba0d2c55b1129 0xba4145402f9576 0x2af20e6c4c510b2) (w 0xe6422041f18136 0xd1e45487d685af 0x115422b841d1151 0xec603a81b68723)))) (q (q (q (w 0x11522b5c31314bd 0x2d84346457b8626 0x7361a981cc8c5b 0x114a354c38508a1) (w 0x3dc41746bf8fde 0x5e4424473787de 0x18523cac02f0e77 0x1ff439b47bf972a)) (q (w 0x17041ce473781ee 0xc2c2a0427784ee 0x7540e8853a8617 0x14ee4da82ca873b) (w 0x15062478311098d 0x83c24983bd0a2d 0x106445b83908b83 0x1f3e50a84c08723))) (q (q (w 0x1d3a409c1f704a5 0x1342416c77707de 0x10439948618636 0xe34180873090db) (w 0x1c9a43cc443088a 0x9a41b548c58082 0x67c12b494784ca 0x203448641f383e6)) (q (w 0x21b431e480d814a 0x255e1f7852c90db 0x1f3a4d2c23f0cd9 0x117c3b84a158932) (w 0x6c4204a358976 0x197c21b86708037 0x2a8e55184011577 0xa3c1c582ff11c1))))))) (q (q (q (q (q (q (w 0x23164628630851f 0x18ea55ec38d0885 0x21e643c8443071a 0x2bce33d8b090b01) (w 0x10043bb8b070b01 0xaa43cc87915e6 0xc6c4c042c18582 0x245c25d876095e7)) (q (w 0xa0c23687110e56 0xaf41e0471188d6 0xaf628a851306a6 0x190a3b0c3ef0b75) (w 0x191a521c8751486 0x17fa44fc875113e 0x26432045ff87de 0x14525c2c36116c2))) (q (q (w 0x23325cac4f5042a 0x297a466c94b07e2 0x109c4014b9985f6 0xa1e2a182870512) (w 0x2e9e032835d0115 0x1a72033c35d00cd 0xa8c1bf4ad195a2 0xffc1fd85ac9753)) (q (w 0xe340fb89c287f7 0x2eae246874a9387 0x2eb623484650a0d 0x145a5d7c0410c61) (w 0x2943604bb1891a 0x9b42414bb38e6a 0x8545994bb584e6 0x184e30985be976f)))) (q (q (q (w 0x5b25dcc03500a1 0x940284bbb839e 0x2efe24c8516977b 0x47a5e0c08301b1) (w 0x29825e1c083048e 0x15840544bc587d2 0x1a2c21b87248153 0x1a0421b86c08ac3)) (q (w 0x55c0af861a978f 0x2f2e05685c29793 0x2efa16bc2ff05ad 0x13ac28a42ff843a) (w 0x12d44934bcd842a 0x7dc1c6850c924f 0x1af40fb8730979f 0x2f4e04280e297a3))) (q (q (w 0x14a5eac247152d 0xc6c2694bd7806a 0x1d43dc4bd9834e 0x1ee62a184d709b2) (w 0x150c26b83b109b1 0x2f6e2758b1e8763 0x2f7607c80fb0aa5 0x1be25efc31707c9)) (q (w 0x199a5f0c6ef0976 0x12e449e4be3827e 0x2f9e1218b3297cb 0x2fa609f81490c35) (w 0x150c0e581d909b1 0x2fb61a683be97d7 0x18222afc55f0d39 0x90c3ed4bef8082))))) (q (q (q (q (w 0x2fa4532861c97e3 0x2fa609f88ea94cb 0x2fce31e80410d39 0x5b25facbaf0d21) (w 0x2c4659985431622 0x225fbc13b0ce5 0x2fe60f6893f015a 0x191a466c13f1199)) (q (w 0x19025fdc14b028a 0x18fa5fec14b02ba 0x197a5ffc145027e 0x2ffe5ff864102a2) (w 0x3006326839b0e61 0x1b9a601c74902d9 0x18d40b64c058736 0x18fc0ad861a980f))) (q (q (w 0x30143224b5796ae 0x2d165a28722980b 0x10f44f684351549 0x193454888ce954b) (w 0x19b420087329813 0x7b449f80c69817 0x303e1c78656981b 0x5b45a181510ce9)) (q (w 0x304e121816c9823 0x305651288070efd 0x305e37480f70ea1 0x131a101c2410405) (w 0x2aa436d4c1988fe 0x306e07486da9553 0x18ea468c0ad11a1 0x19c260ec7310082)))) (q (q (q (w 0x5b260fc8eb0efe 0xe3c36c4c218cea 0xe3c3374c238c8a 0xaec0164c258c7e) (w 0x1d3a016c04f00a6 0x76c5d3496592ca 0x2a0605a8a80974f 0x274a5c2c1df1709)) (q (w 0x148c4db49d38506 0x15ee219857a936f 0x2bb2551c5271545 0x11bc24f4aed84f2) (w 0x25c62338970893f 0x2efa2bcc4670af1 0x4fc02c420d841a 0x1f3e23787ce80b3))) (q (q (w 0x2efe22f852109ad 0xac2576c28315d9 0x11bc0e642b18a46 0x28560b48a14839b) (w 0x1c1218ac2810629 0x1c5e1328717144e 0x23aa52cc0ef14b1 0x9c426b4c27812a)) (q (w 0x115c49b83c49853 0x30b624486d89857 0x30be36d83f70cc9 0x1902618c1410c35) (w 0x4e433e48ef91de 0x4e44754c338d3a 0x30de4718456986b 0xd2c20284071586)))))) (q (q (q (q (q (w 0x23bc09c8c309873 0x114c1d989cc9863 0x30f64a387049877 0x30fe33b80ef0e95) (w 0x1b6636c838d0db9 0x310631b80410e59 0x2912000c0010355 0x12ec39341ab8c1a)) (q (w 0x12ec3994c438eae 0x25be4b7802a988b 0x104623c4bb0c6d 0x311662287709893) (w 0x29943188bf70d21 0x22d4127825e94cb 0x115c57380e297ef 0x313645a8b4c9897))) (q (q (w 0x309c34b4ad995b2 0x1cf437186570cee 0x1d741c68742984f 0x314609c8672989f) (w 0xf22629c1410c75 0x18da1e4c26d04fa 0xfbc3a54c558082 0xcbc29183dc98af)) (q (w 0x3166073822687bb 0x316e32c81390cf1 0x20a456188a710c5 0xfdc59248638612) (w 0x101c4e9828a964b 0x82443d49d3880a 0x12942a2420982ce 0x5b2104c209093e)))) (q (q (q (w 0x5bc23782090406 0x53430e420382f2 0x82661888ef0cbe 0x15443b3838d16c5) (w 0xfec01d8554894b 0xfee604868a8077 0x188a2a8c6d90dcd 0x23be36b887b8082)) (q (w 0x2c12604cc1d0d35 0xf22101c20308de 0x1a121e4c27904e2 0x1892582cbfb17fa) (w 0x27044ab4c3182b6 0x2cc5e549c187de 0x317661886469797 0x1a1262fc07d01b1))) (q (q (w 0xdf43ca4be397c6 0x211a630c385071a 0x22c2423c1031516 0x5b2545c06b1796) (w 0xc9426d4bcb8046 0xf261e4800898c7 0x2f8c0ab814b0cbd 0x1bbc0a5868a97c7)) (q (w 0x319e20a83e098cb 0x31a637c814b0d2d 0x21ae06e886b01b1 0x170a635c06b0269) (w 0x2c52636c7e70296 0x2c5619c8281069a 0x1d2c637c4bb0e49 0x31ce0c9825298e3))))) (q (q (q (q (w 0x270253bcb1514ed 0x1dc427089c1846a 0x289c23b8506962b 0x174c2eb85b70f06) (w 0x1ba427083ef0886 0x31d61c686e30dca 0x1ccc44e89c10ddd 0x31d41c689c18976)) (q (w 0x1be263bc2030f2a 0x31d41c68c77162a 0x1cba58ac2030f2a 0x2c5463ac76d0976) (w 0x29844018b0a962b 0xb7c1674b0b8a3a 0x12cc2568b0b059f 0xb7e2308b150a3a))) (q (q (w 0x142c23a81ef12f9 0x175c30b87830a0e 0xfbc27084430ba6 0x11d637186e50dd2) (w 0x270437c89c50ee1 0x11d422185d50c1a 0x27043b8497d817e 0x80c23a897d07de)) (q (w 0xf244ff8c75017e 0x2a5a23ac2df087a 0x21724becc05040a 0xfbc27089c1846a) (w 0x7bc3778733138b 0x1be44e287709617 0x7bc1018b0b0976 0x166c3068898938b)))) (q (q (q (w 0x1edc1f7823504a6 0x80c4e286fb0eea 0x7bc05f83850702 0x5bc2cb897d13fe) (w 0x31841c08075167a 0xf2405f8475070a 0x22ba16fc43d05be 0x12ec37743c98402)) (q (w 0x31c447e82de88eb 0x1b8c25d86d685bf 0x1ede03a89108b2f 0x221a16fc9bf05bd) (w 0x10043334887839e 0x2e5c22148998dfe 0x174425d884a9223 0x1f2611c87c88ba3))) (q (q (w 0x25f633b84bb0cd9 0x1372423c361108d 0x1862038c07100e6 0x2f8226ec15f02ba) (w 0x4d24e2c8410296 0x4943f3815d1516 0x55c2f54a8b98d6 0x2c5628f8c669617)) (q (w 0x31a25cbc8c70849 0x80c16f813308ea 0x11d40a5884088eb 0x189223ac2df0266) (w 0x2f265e4866702aa 0x80c23a8a8b1389 0x52c37b420385be 0x8d439b42df8d2a)))))))) (q (q (q (q (q (q (q (w 0x12ec39844758b1e 0x94c3ce82269517 0x1dba3cec59f0b26 0x50c3264a8b9516) (w 0x319e28f84fc98c3 0xde2631c4ed18c5 0x4da635c27104da 0x29e2423c0c5108e)) (q (w 0xacc1514a79817e 0x1f663ec852a98ef 0x2cfa300c6011129 0x8b444a4c7983de) (w 0x18b65c2862c98f7 0x2cfa63ec3a718d5 0x54c30c4c7f8f26 0x320e1c9864c9903))) (q (q (w 0x32160a781590c35 0x2172640cc810c7d 0xdea643c23f09c2 0x12344f24c898536) (w 0x323645a816c9917 0x9cc138800714e9 0x32462598a8e991f 0x324e59f882b1129)) (q (w 0x320264ac23516f5 0x53c3324c81990a 0x227c35b4c858c8a 0x3266020861a992f) (w 0x326e0a3813d0c35 0x171c1e7c0f7079d 0xb8c4a24c9d8efe 0x291e11a8a46993f)))) (q (q (q (w 0x1c9a650ca810269 0x52c3794c6598ca 0x1bbc0af862a9947 0x57c3794ca58e4e) (w 0x172c3ce4ca78c5e 0x328e651868e9953 0x32ae347813d0ce1 0x199c32381390d09)) (q (w 0x32be0a1863e995b 0x2dee077823916f5 0x1bca227c44f0399 0x7e45354a7b94f6) (w 0x32ce0a186ec9963 0x209265ac7d71499 0x32a41e74cb78a42 0x2db4049877c9953))) (q (q (w 0x2c3e2358b0e8efb 0x109265cc5211311 0x18c265dc27f0502 0x137626e865302b2) (w 0x2e5a65ecca30e89 0x2e5e4e3845f05d2 0xd642ad87fd09b5 0x14bc2128615069e)) (q (w 0x1ff61f484af05d2 0x11d43fe85d50219 0x52c07b83e9046a 0x11d625d874a821b) (w 0x310c5f0810d18e1 0x32e42908b971082 0x28b41e7410d996e 0x25ec12f47fd81ee))))) (q (q (q (q (w 0x32e645a8b62945b 0x2ea6001806d1751 0x9445d48ad9036d 0x10941a7835909b6) (w 0x32ec2908b97193e 0x1dc2086ccb7021a 0x32dc2908b970976 0x115a086c10d0e66)) (q (w 0x1b40f54cbb861e 0x32fe1078b2c83d7 0x1daa39bc58f0e6d 0x32ba660c3c71166) (w 0x1de40e64caf827a 0xdb4290884f1987 0x436086836d91fa 0x1bbc34581470c55))) (q (q (w 0x1eae14d87aa909f 0x1bd4339813d0d21 0x20040944cc597c6 0x1f405780da9003) (w 0x33263d8810c998f 0x117c17489ab084d 0x43462189ab938e 0x263c4d08c429997)) (q (w 0x23f421887551996 0x9fc4ce4ccb821a 0x8b40d0892c933b 0xbec5628c63088a) (w 0x12cc64f84c5084e 0x2d6421e899d07d2 0x10e4638810d0a42 0x10f408689ab050e)))) (q (q (q (w 0x108419f828a925b 0x108c2908b0f961e 0x4346658cc9125a 0x33142118b0e925b) (w 0x24b466484310872 0x1bd2496c10d0a42 0x6da587c4dd18ba 0xd3c63182431752)) (q (w 0x327c2628427158a 0x24b429089ab0966 0x10c44ce810d050e 0xf1c61041b791fa) (w 0x267c0db442797e2 0x13120dbc10d125a 0x62c5554c5d958a 0x2a3c5628be718c7))) (q (q (w 0x148464f84b3098a 0x10c44ce810d050e 0x2d32143c8fd125a 0x6dc12288971606) (w 0xdb4086892d050e 0x10942188c7c821b 0x6de13d827d16ee 0x173413dc55b0455)) (q (w 0x6dc29a84ac850f 0x9cc138826f09ae 0x436290810d036f 0x32bc320814f0cbd) (w 0x2694399436d995a 0x19f409e86fe8a6b 0x19b409c864c912f 0x267605b89c8925b)))))) (q (q (q (q (q (w 0x165a4d2c58b03cd 0x4342908825172e 0xd3c1a98018904b 0x20944d585969393) (w 0x18724d5c10d196e 0x1a6a581c65f02a6 0x1a025cbc75b0296 0x5b263ec6c30296)) (q (w 0x12cc62e4cad830e 0x26842cb4c5d903e 0x43437089ab131e 0x43629081b7104a) (w 0xc4c0dbcc9b1605 0x27243ff482588ae 0x1cc23ffc10d0032 0x2204352489d913a))) (q (q (w 0x22042ca49a1964a 0xbc422249ab844e 0xf442e285d31393 0x22b43ff4b0385ee) (w 0x2afc4908a948fff 0x30a61398c289937 0x18b65b0862d0d01 0x9ce139846b116d)) (q (w 0xdaa5b0c3f716f5 0x12f45474807900e 0x1f7451d4b7b860e 0x4a43bf8b5c995f) (w 0x2d6e5ad862e96bb 0xd4265bc43108ad 0xd4648c8bb103aa 0x2f92664c1d5043d)))) (q (q (q (w 0x73422b4be5860e 0x2cf60d78b3c839b 0x2fc4284ccb8012 0x145424b8274817f) (w 0xbf45c642758a2e 0x214621a8a7885fb 0xd261a4805b0b49 0x4a22d2c4f31231)) (q (w 0x16e04780cf00b6 0x1ea409880fd0bb5 0x57432c81570cf2 0x176a047c14b0d32) (w 0x23c53cc0ab0162 0x52c0ae86990cb2 0x97c089804e811f 0x1bec2ed81330026))) (q (q (w 0x19640ad8639011e 0x1962009c7a514f2 0x4c33c815114f2 0x85c1088a948027) (w 0x19643d2c2610227 0x1bec0098699028a 0x1e9437d4013811e 0x15a047c08f0f4b)) (q (w 0x1a6202bc0db0ef2 0x23c32c8145026a 0x45402840138026 0x15415f8c2a811f) (w 0x179c45488a70626 0x1c64009875912a6 0x59454a41158eca 0x22f41ab80370482))))) (q (q (q (q (w 0x1c643b289cf139a 0x45400987591936 0x2e3645a8a94822b 0x1d6438c844f0229) (w 0x32d422941158026 0x1c643b28115089f 0x15ea08ac0130eb2 0x1a6431c8313039a)) (q (w 0x45433c8c5b029a 0x4c3ac87190cb2 0x25164a288e2822b 0x1c643b2845708aa) (w 0x326e08a80130eb2 0x44c06e80b11895 0x19e409d8699078e 0xecc2298a4d06b6))) (q (q (w 0x326c18988b70c72 0x1d6438c876515da 0x2932089c1150026 0x1d940a9867915da) (w 0x1bec00987590e32 0x115a08ac6390226 0x1d9408a8313128a 0x45600987590e32)) (q (w 0x2a521d9c1f70d95 0x1d941a54c4b830e 0x45400987590e32 0x51c0998698822b) (w 0x44c37d81150c72 0x3f43d485da9937 0x1a640a986791936 0x1bec08a8639028e)))) (q (q (q (w 0x5c2ed41158226 0x1d643e2813300d6 0x19640a186990026 0x4e08986fb022a) (w 0x191a089c8e308b1 0x202c45741158282 0x22ba64dc38309c2 0x2f43f34ccd89c2)) (q (w 0x8140f64ccf8186 0x13142308b7a99a3 0x10bc2a18acb0982 0x1c9c21b8bf499a7) (w 0x69c073880c97eb 0x335e4f382fe99ab 0x14f266cc31b07a5 0x13d428a8cdb83a2))) (q (q (w 0x126c5534cdd8a86 0x28841b5449b8516 0x18063008a829443 0xf4a66fc0790d35) (w 0x2fbc38145c78b8e 0x24625f7c005000e 0x372670c48d12ea 0x5c09b406780ce)) (q (w 0x3a42e3894a99c7 0x33962468bb49297 0x339e32380990d6d 0x325a0ccc1990451) (w 0x106c27e4c979486 0x33a6561845489fb 0x7a2675c41f08a5 0x32ec35f4ced834e))))))) (q (q (q (q (q (q (w 0x1afe3eb86be99df 0x33c649e8471116d 0x1234679cbb5122d 0x33de003860899eb) (w 0x2e4a29dc4b30a75 0x16a407180e1002e 0x1264106821d0046 0x24642d28cf0841b)) (q (w 0x13d448a8b468b4b 0xcac1af4b939232 0x1b6a0ebc1d70012 0x2b125aecc1f16ba) (w 0x2a3a562c4b30f36 0x2cca60fc4ad05ba 0x11845018823073a 0x2e4e5c984b30a3a))) (q (q (w 0x14ec1ce84970a31 0x16bc50082cf168e 0x12cc256872b0e06 0x13d45018b468a33) (w 0x146628e8b930a32 0x1df229dc43319dd 0xabc241472b8286 0x2f44377477d922e)) (q (w 0x25ae1c9896a922f 0x3dc269827b0be9 0x28060d386bc84f7 0x22a2501c143119d) (w 0x150c28a844913c2 0x2e4e09e866c8893 0x150c0ec81cb09b5 0x31e3db80c697a3)))) (q (q (q (w 0x142677c01d00a9 0x2b0c0284cf1803a 0x2bb45268c3a99f3 0x33f61f7844299f7) (w 0x1f408e4cff8fa2 0x22e1ad808a9a03 0x145a060c1d10181 0x79a664c5111992)) (q (w 0xee465d4d038fea 0x34161a587ef0773 0x2a7a2bbc1850aed 0x14145414d0783f2) (w 0x162c05284bf167e 0x17242f888050b9a 0x22b422944bf8636 0xe1c1c585ac8a0b))) (q (q (w 0x239e2fd88e68b5b 0x2892684c4bb0d91 0xe3c40cc4471032 0x12cc5308afc9a17) (w 0x343651f813095fb 0x2c0c981c510c9 0x95c02d80cf0306 0xc34456400b81a2)) (q (w 0x242c1d387fe80b7 0x2c12941838862 0x64e18d890e8017 0x1bca0e2cb9f00a9) (w 0x2ecc34747ff9956 0x1b42432ca2706d2 0x19ea487c6e703ee 0x1bd25cfc6fd027a))))) (q (q (q (q (w 0x96c40e4bfb97f6 0x16c459f4cab83de 0x264688c3691a1f 0x146268ac3931a27) (w 0x2646854d179432 0x1b7432286e51a33 0xbe41b44d1b8db6 0x1dcc4f38bb09a3b)) (q (w 0x7bc0fa81f70cb2 0xdaa68fc7190eca 0xb744de4d21814a 0x37415f88a485bb) (w 0x7c02842bf81b2 0x1d5c0a28656803f 0x50c5fd40518d2e 0x229658286530d22))) (q (q (w 0x16b24dec38f0c31 0x2b443484bfb8aaa 0x349616f87549a47 0x2542693c9b70219) (w 0x150c46384d707aa 0x33460d88cd087ab 0x2102694c0f71605 0xb145b04d2b82f2)) (q (w 0x3272162c543095a 0x300a5b0c31b07de 0x81c5ed4c9d82de 0x216445b83c097b7) (w 0x2c7c5d888df06aa 0x2641b4435588de 0x472697c38f1a5b 0x6ac2b7411d81ca)))) (q (q (q (w 0x34c60b78b468357 0x3312630cc610d15 0x4ec3124b15962a 0x6de0db86670d0a) (w 0x23fa1eec43507b9 0x349c1ea48ff8a3a 0x234610288d087ab 0x2142633c41118cd)) (q (w 0x10cc65d48518006 0x1eae13f87aa9a67 0x335a670cce519c1 0x33942d24cd782d2) (w 0x330e2378cc28b4b 0x279200ccc6b0031 0x31ac57149e5976a 0x86610c8a1495c7))) (q (q (w 0x1df2648c51d1921 0x10cc674477d976a 0x1d603a8ba899d3 0x2bd213ac27104e9) (w 0x11942bb4af58862 0x15de0fc8d1488cb 0x211a431c43110c5 0x7640eb4847886a)) (q (w 0x21961b0886483af 0x80a5d4c43319d5 0xa0c3d542038a06 0x322e6728c8a8f57) (w 0x2b1262ec51d18b9 0x9f40eb4ac58a3a 0x345624687ce83af 0x2a7a69ac96d06cd)))))) (q (q (q (q (q (w 0x22243404d37871a 0x17602e81ac9113 0x306a0d6c0ef0ce5 0x5e46214c1b9692) (w 0x34566728d149a73 0x194a0f5c1eb09b5 0x2c0a628cbff18a2 0x5cc5884d3b81d2)) (q (w 0x34fe27584351a7b 0x117c5784d418b2e 0x5b2578cd410b2e 0xccc4744887910e) (w 0x35062a18c29177e 0x142694cd290b2d 0x350e3ab8c69078e 0x34a26a2c0f70b2d))) (q (q (w 0x12ec3ab801b1a86 0x351e10882609a53 0x35145818c6900a2 0x1dc41f78d2916ca) (w 0x35043a587570b5e 0x6c6938431086a 0x97a6a4c4bb0872 0x2c0c5b28c6903b2)) (q (w 0x34a625d87571a52 0x318e5308c631621 0x34a26a5c4351a4e 0x352c3b883ef1a8a) (w 0x10c421a874b0eae 0x352425d84390036 0x2ddc19980089a53 0x2c4c27884ef134e)))) (q (q (q (w 0x34f40bd8543086a 0x34a621a8d491a52 0x2bc269fcd3f1a81 0x350c1f78b0301ee) (w 0x13ac2738b110ee2 0x34fc3a587571a92 0x6c21884351a52 0x34ea578c4bb0872)) (q (w 0x22d46324d2987e2 0x19345f587da9a77 0x2da40c58b4d0946 0x2b6435e84c7098a) (w 0x7840f686bc96d3 0x2da4377825303de 0x1dfc222808d05f6 0x1cdc2cd856f0baa))) (q (q (w 0x150c02c82390342 0xfc435387290e02 0x318c39941e1827e 0x1d20f0c72503c2) (w 0x1404557828111ca 0x5c41d887cf0012 0x128c0b78173030e 0x2c440c584c11556)) (q (w 0x10d457885430e06 0x1bbc2a684da80eb 0x8b411a81a1062e 0x171439b822b079e) (w 0x17742e985d50ab6 0x30021d8c3ef01ee 0x14061c288b31736 0x1bbc11a87bf0a5d))))) (q (q (q (q (w 0xbec26284af0a02 0x3dc1d8844519fa 0x298469d873307de 0x1b5c0f0866d00ea) (w 0x10e400d8d270a86 0x2bc439384350e4a 0x307c26240758862 0x24c36041e1896a)) (q (w 0x92c08f43b18ca2 0x191410086e68a03 0x1c9407b86d68a9b 0xb8425647378d16) (w 0x1bf2170c54305d6 0x222434d42eb972e 0x243e48786b48f7f 0x27ba0f0c1e11921))) (q (q (w 0x8d43954aaf83ee 0x1cdc36b86ef0c9a 0x2bc62f4af18d7a 0x2e5e25184c496d3) (w 0x1cca5cdc789198d 0x2bc03b4c5f87de 0x199411f86e898c7 0x13bc41f48439086)) (q (w 0x349e083811e907f 0x1f9a62fcc5f0e49 0xa1c1e94d3b8206 0x21ca69fc31b034e) (w 0x16c41b54d4188ee 0x5e423045b183d2 0x23445904d438992 0x1b2405286969643)))) (q (q (q (w 0xa601480629a93 0x18e1a98779146d 0x19cc37a81530c61 0x13ac1ec47799792) (w 0x28de00e80da87b3 0x14bc0e181970a9d 0x153e12a82530302 0x2f2632082010d35)) (q (w 0x7bc0f68b2d018a 0x100e16c84029a97 0x35364a9831315e9 0x27a2036c06d0379) (w 0x1a62031c48d00c6 0x69c4d041bd8036 0x5e434086831a9f 0x22b43478a4d0cbe))) (q (q (w 0x6c031869b0d32 0x1a5434487ef0d3a 0x354e18d8ae09aa3 0x2ca26a8cd511081) (w 0x8d43414d55841e 0x19326acc6851aaf 0x9cc52f4d5b8976 0x106c20b8c9104e7)) (q (w 0xa43f74d5d8812 0x59c0b4821711c6 0xa620d8417083e 0x36a6afc43308a5) (w 0x19926b0c0e103a6 0x1fba5acc0e916b2 0x1fba6b1c6ed0dee 0x359620f86750cd6)))))))))) (q (q (q (q (q (q (w 0x1b8637086d50fdd 0x1b6a388c4310e21 0x1525accb4916b2 0x25840944027804e) (w 0x232627388c892c3 0xe1417985190e61 0x28941c183d306d6 0x20cc04a8d678636)) (q (w 0x233c2b888050ade 0x2bf26b4c4310f2a 0x14fa57ecd5d0a86 0x35ae2a18d5d0966) (w 0x35b633682330ddd 0x2ec26b7c46103c1 0x4f43764d718776 0x35d656181129ae7))) (q (q (w 0x44a6b9cd730cd5 0xe4c47341138626 0x298450e8b109aef 0x10bc6ae88410966) (w 0x22dc52f4a1d8866 0x357440184b311e2 0x2bf456c8c8f0a86 0x7e439848f18a86)) (q (w 0x24b43268a8519aa 0x19b436b872f0d7a 0x2bf456c84310f2a 0x2252496c8f1143a) (w 0x15bc2c78b3f126a 0x1b3249ac5710aae 0x2b6449a86c10706 0x2d9a66ac571100a)))) (q (q (q (w 0x3354365877303f2 0x2b6461a85710aae 0x12fc4fb857696cf 0x19e433d86630636) (w 0x27de56c8b670ce2 0x24d45ae856b0411 0x1e544fb86430cb2 0x10bc4788a1d16b2)) (q (w 0x10c42198ad90c5a 0x2bf454283c7125a 0x202417a894a93ef 0x122435a831b0272) (w 0x191436d86e50cca 0x10c43ca8a8513ee 0x10cc50e8b5915b2 0xf1c496842f11e2))) (q (q (w 0x2fc40b642f595fa 0x2bf42a18d5d1006 0x3374588492d85ea 0x20141b38385125e) (w 0x198c4ad831b0ae2 0x24be32186cb0d82 0x163c44a88851505 0x13d40b648858bde)) (q (w 0x7bc0fc86e70892 0x199435a81391002 0x357440186d50c8a 0x10bc50e8b590a86) (w 0x2bf456c862d05ea 0x112649684310866 0x69c442858503d1 0x7bc609825c89eb))))) (q (q (q (q (w 0x200c27a8c5b1002 0x28745ac85431aba 0xbd43ca88f1085e 0x10cc57e8ad90c5a) (w 0x13d6224892d0862 0x19443a6880f1869 0x287421784f50ce2 0x2b64496862d11e2)) (q (w 0x1124218843315fa 0xbd4496862d125e 0x2bf456c8a1d11e2 0x10c43ca8d5d085e) (w 0x5bc54a42f58866 0x298464e444994c2 0x10bc2248d6709eb 0x15bc41984310f2a))) (q (q (w 0x11266ae8571100a 0x11243608d670d95 0x20cc2188795085e 0x11262b888050ade) (w 0x112407b84f50d81 0x47a224c42f1aba 0x300c123853d03b6 0x39407b86c102de)) (q (w 0xbd46ae842f0a86 0x47c59d86b689eb 0x7540ed825d1a4e 0x294a400c2470a7a) (w 0x221c4008a9b15b2 0x5bc35b48019006 0x13d45018801133e 0x357421785430892)))) (q (q (q (w 0xbd421984310f2a 0x349c035811e8893 0x14f40ea81db03da 0x200c5a18887048e) (w 0x150c224864302de 0x10bc17a84331aba 0x19646a181e08893 0x150c224862d012a)) (q (w 0x10c43ca842f0866 0x13d60b78b108893 0x10bc224868114c2 0x782224c4331aba) (w 0x10bc2d784ed04e6 0x1124139cd5d0a86 0x5042b586248893 0x22142c244ed8286))) (q (q (w 0x194432c80f7167e 0xbe42bb874e8ad7 0x15de0d3880d01ee 0x3dc25988c10e55) (w 0x13b42bb874d0df6 0x13b66ae842f0a86 0x1cdc39781431ad1 0x15ac27687250dde)) (q (w 0x9cc44f8d5d0a86 0x11242188795170a 0x354a276c433085e 0x190434c869b045e) (w 0x357421784ed0d1e 0x10cc21887950892 0x13b617a899f04e6 0x15ae0ef8187043d)))))) (q (q (q (w 0x15de32881f50de5 0x33942d2c8a90b49 0x35ac29b8d6f17ca 0x150c6ae8803085e) (w 0x35ba29bc4ed04e6 0x14f4123856b163e 0x267c6ae85430a6e 0x112413982f509da)) (q (w 0x12cc2d24449885e 0x3574401859717ca 0x13b622486d50a86 0x150c41f842f1a79) (w 0xa443718d5d05ea 0x25b451283690dca 0x13b424486e70a9a 0x35742a186d10286))) (q (w 0x1b6c34186450f2a 0x11245af86d7085e 0xbd44cf84330862 0x2bac01a8d748893) (w 0x150c6ae88030246 0x244c2f50892 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(5,239478555724302879372056982676053456799775627191435274),(8,156546838408199490898281799097936335093792),(9,133055806062625),(12,8486502191785355919560),(13,16308748318),(15,936859233143586951),(16,7969898747490334834823),(19,7822356348138549485713),(20,76472860120860647828562073),(22,756688310013886598),(23,14362787926),(27,8117486230120816607376),(29,136129065544266653944101787685919234596870),(35,23576488605835282576654342),(40,8486511167094544711713),(43,4624936617768492625358866500124808),(44,2535548817783202240660741470543901),(45,8412728729038447321282),(46,2312442300355490579888528234397717),(49,623997044361367257763787899074),(51,74054676273596627674144918),(54,133053122240663),(56,1126033512673271955),(58,16309280983),(60,139104932315166),(61,136125575894832257351907518491613175422997),(69,995394484165582994),(71,8154397715624180719752),(84,118477903405421912725274630),(93,106664910119063),(95,8191327264458348617875),(96,136904768463029),(99,529902114440353494074335092870),(118,136905037054153),(134,133605495619799),(137,68917073743771113484394641),(138,7084234306634415071249),(141,5111721883152100232445456947511441),(142,990878239617548315),(178,1581225),(193,616563661211475943816483635394),(201,86744892187379471762055193),(204,1414190210337841178),(210,15975398314778928013338),(213,10588994107642506338333),(214,8264843959346414444571),(219,864778000343892001),(221,16443400371),(222,10604134430),(225,114859759342597481028821024),(226,564568668145884464210357985425),(230,1013431976781807810),(235,66499000725603519577890950),(238,73751411801025943633633433),(240,139104999981274),(245,9224471048768611360919),(248,117570471175457090184601610),(249,11806208971389213605905),(253,11806208973589042167833),(257,8486502173637977514081),(260,711654513233231905),(261,106115288473654),(262,75263602025645717633310865),(268,136902218358953),(269,16711688345),(279,16980344949),(296,12953493683),(313,139104530211039),(314,9187505488183814619320),(315,2434136767347830231678982132613144),(317,34760233285631685872205855),(323,190769227251738),(327,3579060206902842753046),(331,12618009843415447429145),(334,1067481220295327938),(336,117661167575174),(337,126457260597382),(338,9187505493132355272898),(344,8966144560948835467414),(346,896308694488260742),(348,136903225057464),(350,75264635291046463315312792),(351,564567458592812495182448738452),(352,1049431081818857606),(354,71334962289955880512741405),(357,626472924218563573681246240962),(359,14832845003),(363,12987052816778924777545),(366,112713566134408),(367,1031429878388105249),(368,124259780894861),(373,9150593972440189042721),(378,139103322235036),(382,12986944727088460570656),(383,136903694557337),(389,1026937277300359313),(394,123159598211216),(399,119857237680279),(400,12470512453668838203410),(411,981902380739747986),(412,1089990970819895442),(413,1089990970954113170),(415,2072777),(419,75264044999740253321896130),(420,16617236399593237087901235419493253126),(421,68917073752787108832157841),(424,9298280542513240146131),(426,9187518997882044088472),(438,864778000343957537),(440,14564114486),(441,29319845736440270149992480),(449,103367622207080622914215958),(452,122408203798455938494070850),(456,75264044999740254462689437),(459,1139547611231649980),(462,1139548160517415093),(466,68917073748282960992985282),(472,8043600154838469697559),(473,8929043853335708835897),(475,76473745596118427655340226),(476,1013431975439179921),(481,1117015867454570648),(483,12953395353),(484,13872496542762008059929),(487,12765561280206010277919),(490,1099011914909606109),(492,1126036812349587637),(493,981904030141407378),(494,1094495670428688586),(497,75566276454642812110520474),(499,119859854950555),(509,86444025976218388802420768),(513,2211030263823540322784191168659484),(531,1139516819067052060),(532,1135030266232520860),(533,8966117539351138853014),(548,139103322235032),(551,8412728729588001685661),(558,23757373539),(560,16242229475),(562,31738066224962816346259490),(567,229),(570,126458467663951),(579,2454431560583041301546289728946210),(580,76472860129877742755217556),(581,1621353597059530792),(589,8412728724089638240425),(591,136355281420456),(594,9150593984536293736537),(600,222108664299564),(607,859166961513258265664530341919),(609,27506309415048039130251290),(622,1008889889078911009),(625,13724918087124272185396),(626,2515308503280075497729613917339700),(634,122610177728692),(637,16980435113),(638,9335178537559559774413),(639,9150566931049000927325),(640,76170444067904165248188564),(642,68917073752786560553124034),(652,139104932790350),(664,139105067139265),(666,1134992873239355453),(668,76473782584179418134610125),(669,76472970819351583290286225),(672,15503794321),(675,14351864145614343323654),(676,13651153631026661179442),(677,14499438098204019736582),(679,64475265903537215234865257122017591328),(680,1117015867252219962),(681,14942159955973048975366),(682,15089733908562725388294),(683,3449143),(684,3514655),(685,3547451),(686,13688047119174080364604),(687,9298167906338033598497),(688,122601586933790),(689,3514649),(690,3547417),(692,3416349),(694,3383583),(697,1121530462063755417),(698,3547423),(699,8043645190834743615543),(700,4021732510230617849890),(701,123709823377553),(702,14315123807345938333762),(703,14942313105852063088706),(704,12987052816778589241376),(705,2892087),(707,114362699423889),(709,3547447),(710,3383611),(711,3416379),(714,14020088512500852293692),(715,1884218),(720,3547457),(721,15234908294),(723,9798991907),(724,1121523864993988761),(725,9798991939),(726,123314123386405015691821122),(728,3210102802481504731158),(729,3187027),(731,3383639),(733,284755528881373903497283764246),(734,3514711),(736,1121523314298642585),(737,86871217586206),(738,3383643),(739,1292583126337929242),(741,3514715),(743,139104999981258),(744,15436234886),(748,37782916796570231252451357),(749,133050705952882),(752,30831261152755906758393862),(753,122058072907911),(755,68917073752784909808935057),(756,122408351372412926619615298),(757,85771705958428),(758,65289669010057027776749704),(759,3416435),(760,3449203),(764,136349240836216),(766,37783396497499936803749944),(767,309521583664748077786442694688),(768,287236849089221411937397956634),(771,12986944727638820380743),(772,80274013601808),(774,3416445),(775,3579060201952221806617),(776,1715985815358570584),(777,188569935560726),(779,3383667),(790,963870386419859479),(850,11585118278274758623261),(852,1013431976714698841),(863,9335079445722031653058),(876,1008923972396064826),(880,1139534415615557690),(904,15369773279),(907,12618662935181008764995),(917,2398346975798534291481),(923,119857371267099),(925,14362796118),(944,309519770017737215563647942678),(947,136351522816120),(949,138550546071676),(956,1008911880117420065),(957,2629919),(958,1044962122311319761),(959,10551947470165694996502),(960,708176663915545675106827640854),(961,3449209),(962,1697892797673570336),(963,133606233923782),(964,8412692696941886718105),(965,29319698112917294823981078),(966,36574286124865180886564896),(967,68917073752772812697968785),(968,26599578080260235488083990),(969,3088695),(970,1753174),(971,2892091),(972,2028448957264014187371642338213922),(973,16779149507),(974,1059731987518848873676346228762),(975,125357279092889),(976,309521584070549424160954171448),(977,86441553801713007995387935),(978,133051175551040),(979,100617259786263),(980,122056462246023),(981,999917328266371207),(982,1008911880251637793),(983,1396182409300860978),(984,16980533470),(985,1135043461982617785),(986,13423018121),(987,116010826260627),(988,9003105606939492950198),(989,2629947),(990,176475643273266),(991,9150449851754554531870),(992,37783174906860530037088288),(993,37782510824073876493189151),(994,15100797078),(995,16980443344),(996,2535600816706162261670368614023197),(997,136905573990601),(998,122060220391577),(999,136904768503992),(1000,3514721),(1001,2892097),(1002,1031448022679232632),(1003,123709958062281),(1004,37783211994006760236449824),(1005,106115490029721),(1006,2842939),(1007,2580767),(1008,119856566419546),(1009,37783211917454912755327005),(1010,138548264091772),(1011,105562915258432),(1012,123155101302880),(1013,9798991930),(1014,716158662817660986),(1015,9335079445721964413122),(1016,1094495120471548102),(1017,1126021967399051459),(1018,3383607),(1019,36574286084320138514333728),(1020,2629943),(1021,176475374805014),(1022,3394610782212651966495),(1023,8043645194137707954209),(1026,3449175),(1027,1292580927314640918),(1028,26599578080272879938953242),(1029,3088727),(1032,100065357119542),(1033,11806461178467179749408),(1034,9335079443522806939842),(1035,9150593984536427307062),(1036,284755528844466904000756973590),(1037,15638233268),(1038,9150593972441799458873),(1039,139105000005820),(1040,120407194804371),(1041,1139547611231617208),(1042,68010268680556009518276641),(1043,136905506881720),(1044,122060220686486),(1045,2580791),(1046,9298276025712023183453),(1047,8458383848191200402402953375744026),(1048,120410952949907),(1049,3416411),(1050,2842967),(1051,1135044010932404326),(1052,12765664863547799822362),(1053,1139547611231748312),(1054,11437274089915626496022),(1055,9335178534809303949469),(1056,15436333086),(1057,138548934615101),(1058,136904835317790),(1059,986406528176349318),(1060,15436791894),(1061,9798991950),(1062,123709555318943),(1063,864777999538044961),(1064,1035948325248360595),(1065,999917329071677587),(1066,1035914786183626779),(1067,16711983288),(1068,1777865),(1069,1135030266030686301),(1070,37783211921949166198521888),(1071,2332704912893443004169322554933273),(1072,13651113095329869389874),(1073,8412728725739240865937),(1074,846816880043695580120248672326),(1075,13872496542762679066649),(1076,9298275992726473170974),(1077,55616786497414924738887814),(1078,138548129792031),(1079,8265127720761850642528),(1080,1400686011545747512),(1081,544992735355396121),(1082,1116976274834137143),(1083,2398346977998698446874),(1084,871585959133831136440144814112),(1085,79170139275295),(1086,1414193508872806426),(1087,999917325447831699),(1088,3121467),(1089,129757406134416),(1092,7084369466306188484638),(1093,1116999922856960055),(1094,13651108582383788974135),(1095,1445686270402904086),(1096,309519768837001462063827255318),(1097,1139548160517701813),(1098,11585073225236054728730),(1099,9298023790048297885727),(1100,9298023790046486437952),(1101,1126021967331745946),(1102,1135043461780512846),(1103,1116998270905163831),(1104,87421443301430),(1105,7084252354570109820987),(1106,1008911880251703329),(1107,8412728726839155589314),(1108,9187505493132019597506),(1109,1135044011537137865),(1110,8412728729038447247554),(1111,13872496542762007986201),(1112,83572682702872),(1113,106115020071065),(1114,1581237),(1115,1026944424327389378),(1116,9298280542513307254996),(1117,123709958062285),(1118,9150598492536249622680),(1119,9298172445126194438300),(1121,1139548160517677269),(1122,123154966773791),(1123,1126033512673812693),(1124,1139547611231617193),(1125,999917328870744214),(1126,29319808829440772280672285),(1127,10551929440923711389721),(1128,100617461899411),(1129,12765583798204147130397),(1130,157783945601050),(1131,9187491980683735875734),(1132,11806479192865420607517),(1133,284755528881373903497284157510),(1134,309519770017737215563648335942),(1135,16711999696),(1136,29319698144468883111936022),(1137,8412728726838417309849),(1138,1126033512673779925),(1139,15201053931985523187737),(1140,15503736978),(1141,10551803340134145040406),(1142,9224385467731911786650),(1143,9664151583),(1145,12765709902292852490266),(1146,29319845736440270149648410),(1147,16926990841650492131721238),(1148,12987052816778052313120),(1149,139101174431901),(1150,1990878),(1151,16980541628),(1152,136905573728425),(1153,1121530462130856089),(1154,11806208973589243494429),(1155,114362900775057),(1156,1121523865061089449),(1157,1121520017039089872),(1158,10551929453568162258970),(1159,1116998272918437945),(1160,29319845722914076561244186),(1161,16711876777),(1162,136904701575337),(1163,1116998272918601785),(1164,136905574113496),(1165,626472924476854024459007885506),(1166,9224493566766748197045),(1167,12765561280205473407007),(1168,136902151151773),(1169,76171551124784806201295058),(1170,990895282651816076),(1171,1679505),(1172,73752592536779443454320793),(1173,1139544312226996437),(1176,122058072907929),(1177,137454793015371),(1178,86747548518508491603918870),(1179,123709958037712),(1180,12654903332112488210463),(1181,1418702609883824188),(1182,136905037242576),(1183,101167352135815),(1184,15100797082),(1185,118208171557014),(1186,68917073748281860877205657),(1187,188022327369750),(1188,14899470363),(1190,1126033512673747122),(1191,16617114724944771795730637837180223498),(1192,75566866831521262576779476),(1193,1013431975707648145),(1194,122060220391559),(1195,14020088509750865256508),(1196,119857237680263),(1198,37783396492986989851140125),(1199,309521584070549423607439925273),(1200,27808651527870649867649046),(1201,1558296054712623130),(1202,63145348291007673556275872826944610333),(1203,1292568831210225696),(1204,1121524412534538294),(1205,12618117929806504124441),(1207,92368641532038),(1208,4021768552223655608364),(1209,7626953570371634206016490371997718),(1210,9187523509180333498562),(1211,10589367913558135283737),(1212,309521584107429388863228280864),(1213,7121294492848293650486),(1214,15436316700),(1215,114857140314784724117061689),(1216,12765709898993713274909),(1217,1704141),(1218,1126029664383115469),(1219,16711999693),(1220,16778977439),(1221,37783175050993312446734415),(1222,972895731106177177),(1223,9335079443521531822237),(1224,14429708441),(1225,11806353092076122865689),(1226,11806461196059701379097),(1227,73148203422957272563351750),(1228,127008761258182),(1229,127008761372873),(1230,8523395679932774555783),(1231,16980123805),(1232,37783396492986988307562525),(1233,15839338695),(1234,238048025960470),(1235,76171477315283916290687186),(1236,1117015863091470423),(1237,309521584070553912365539541018),(1238,16617053865335653605904364094353457158),(1239,846853145309220565352855535686),(1240,1585320401054588960),(1241,1794207),(1242,15168397517),(1243,16309248215),(1244,1794263),(1245,1026926830597505181),(1246,5608458770086332391440),(1247,1818843),(1248,37783211921949166131413024),(1249,299610809352780439751368302624),(1250,1035933478015475745),(1251,8966180596343327375554),(1252,1585320401323024416),(1253,16980320457),(1254,8412728729588270268610),(1255,1026944424864309442),(1256,73148535482366097423524041),(1257,8523422706478744297666),(1258,1139543761263132873),(1259,139103724765385),(1260,8412710713539151020189),(1261,616563959642325039907743432736),(1262,14698143898),(1263,14698143901),(1264,1139548161054572749),(1265,9187505488733838868674),(1266,1044962122311344342),(1267,9187505488733100589209),(1268,76171514204268464082493656),(1269,128108541165702),(1270,1117015867252736089),(1271,11806479192865622130720),(1272,11806479192865622065184),(1273,75264044968212307621019794),(1274,3579060207452397232153),(1276,1121529912375042229),(1277,1121515068766740661),(1278,76171514204262965718819000),(1279,2072798),(1280,819718359335002163),(1281,10551929459065653248025),(1282,10670530583),(1283,14362935495),(1284,1860037229746470986),(1285,1933393),(1286,616563959642325039907743424544),(1287,86441553675610017862246425),(1288,1932097572362125344),(1289,15839502541),(1290,136902218285225),(1291,93696068076206599713513494),(1292,1139536064614596802),(1293,8117486213078185050256),(1295,36574286156395326617550880),(1296,1670883296013762582),(1297,1121523315305160857),(1298,12618090910408166268950),(1299,12618090910408166268998),(1300,309521584070535900715876286496),(1301,999899733261787283),(1302,869294794916208694),(1303,1139547609419415733),(1304,9335178538107838890165),(1305,5132068675008150652491811234914498),(1306,1135040711994867791),(1307,7969682573058819367047),(1308,9298280542513306992820),(1309,12765561280206010277917),(1310,1728663),(1311,6715331001493094449206),(1312,1013428126947156118),(1313,1116992773347090489),(1314,14020088505352482938909),(1315,37783396411922745173434393),(1316,123615100291544634567647238),(1317,11806479223652350337056),(1318,8412728729037172129949),(1319,819734302320672799),(1320,15436529718),(1321,100067639099446),(1322,13651153631026661310546),(1323,101167284092982),(1324,29319808829438023770046493),(1325,7121276478450589442102),(1326,869294794177978422),(1327,2072784),(1328,16980345013),(1329,1932097572362117152),(1330,1008893188419747873),(1331,100065222246431),(1332,100066162507830),(1333,571996609764109550677930729494),(1334,619039843521474586425945178262),(1335,2398324453952173842454),(1336,8265109706363072823392),(1337,106664641618054),(1338,9224466535823135129746),(1339,599232500440088165882096926854),(1340,1089958531266961522),(1341,8043645190835213647905),(1342,122060220391571),(1343,11806208973588706598929),(1344,118208171532312),(1345,111829918476942290041921591),(1346,16980582593),(1347,1396179110363332663),(1348,176475374805042),(1349,16644882552),(1350,999899733261762646),(1351,1126029664383090892),(1352,86871888216091),(1353,12987070831177165439005),(1354,133052987932786),(1355,12080971834),(1356,98967322083358),(1357,105565197238336),(1358,76171551124784806201073842),(1359,36574286124867380446691360),(1360,995415378779332754),(1361,8227950487142316875806),(1362,9150589446846235230297),(1363,1044960472976752834),(1364,1008926173768163386),(1365,2072808),(1366,12986944725439192760337),(1367,96718677800160054364004384),(1368,14429708423),(1369,1135026963334570077),(1370,9298248963432396005392),(1371,10470170760),(1372,114360551940241),(1373,1004388484850630684),(1374,12987052816778924843040),(1375,16711688361),(1376,1049465720999116994),(1377,8412728724089973784721),(1378,1139536064077693116),(1379,7969898747490334834833),(1380,37783211921949165929889821),(1381,16712040679),(1382,16711811241),(1383,68917073752787110309036226),(1384,9298140884736309698590),(1385,133606166700233),(1386,127005673898014),(1387,5829855740962542395422),(1388,1581239),(1389,14429708438),(1390,8043744303020015943879),(1391,963853889651286094),(1392,4464634531228745654297),(1393,8597218688323234226386),(1394,8929233021562488823895),(1395,941344690761965702),(1396,7121294485151041167390),(1398,123709957939353),(1399,1121502422503768094),(1400,539799892283093797199078342687),(1401,104576695600647841765384221),(1402,8412728725739174199490),(1403,900812294585450633),(1404,7969822201690302128264),(1405,76473598022154291630325941),(1407,1008925627905581208),(1408,1094502268303753416),(1409,3579082731498452025370),(1410,864778000075071521),(1411,1134986279256858705),(1412,702640713217220636),(1413,5756041750216765349921),(1414,8412544060559581241491),(1415,1008911879848984609),(1416,122610177704104),(1417,16779092186),(1418,5132004293964936075999498831347745),(1419,136355281404087),(1420,7084252339176946802713),(1421,12802603403636021887036),(1422,9334921799940240031774),(1423,136905574113464),(1424,106664910299289),(1425,7121271967152904314910),(1426,114852565094406981922807837),(1427,846824135148410040490903928854),(1428,1121530462734844057),(1429,75565981279712185561596051),(1430,968375087236792473),(1431,1900771),(1432,13651113095330339184727),(1433,15235186856),(1434,9150404784419448447030),(1435,103367400738063698075312153),(1436,9150548930945954291766),(1438,968375087236817043),(1439,11437499272096421175318),(1440,136904432885943),(1441,98967322034200),(1442,122601586999374),(1443,12080971854),(1444,981870484633411611),(1445,3039519),(1446,1474728),(1447,136902151184552),(1448,16711688377),(1449,126456052383891),(1450,963853886832238615),(1451,702645114417979425),(1452,981871590654599195),(1453,119856431841311),(1456,2535585955985303265378411156332566),(1457,123157383282784),(1458,126455918166118),(1460,7932928700348475007112),(1461,67103352950441143348650118),(1462,11806208974138932191257),(1463,968380582781444242),(1464,118210520359063),(1465,16711983320),(1466,8486213926217247629345),(1467,1135044561695826115),(1468,136901614051406),(1469,9224421499827868352721),(1470,123315045737123898500644930),(1471,203963433967666),(1472,112710479126664),(1473,87421711728787),(1475,1445718706264408119),(1476,34759015660898588008308768),(1477,1896078669001457719),(1478,133053860348018),(1479,87421711753363),(1480,75566829861467523177136274),(1481,702604427185627167),(1482,1139547609419391129),(1483,1859792),(1484,2072657),(1485,564565645204083058395279679624),(1486,15570903239),(1487,9150449837458353037343),(1488,75264192587193745604542617),(1489,1860053170920022066),(1490,1445722005201936434),(1491,134700644655253),(1492,1139534415279677597),(1493,1121524414950457434),(1494,206716307021912),(1495,1008885487811289119),(1496,136904701575352),(1497,8043744286519219970071),(1498,15571148995),(1499,1121521114201522329),(1500,936861432972189832),(1501,134705476690088),(1502,936859233680498828),(1503,134156727935186),(1504,6789217056979600720008),(1505,9335043392731394293913),(1506,16980025437),(1507,1004402778501988382),(1508,9150296712868308394014),(1509,1026919681355817097),(1510,1121529912375025817),(1511,113643491624268673533354039),(1512,1094497319091937461),(1513,7969952807728763314312),(1514,1139514620849135674),(1515,114362967892113),(1516,111829881506892948957519927),(1517,1121529913381675189),(1518,122407096840672632358789126),(1519,9224362949182877810771),(1520,15436611648),(1521,864778000343506977),(1523,1139535513248047272),(1524,10551974491763392094230),(1525,1094498969231794357),(1526,9150593986187843231944),(1527,13087408159),(1529,1134993977180651599),(1530,1008928926775509088),(1531,16913014940),(1532,873799495062012057),(1533,16617317561422626556905373725637033990),(1534,711652310518341665),(1535,711654513232846881),(1536,1116976276981882958),(1537,119858848399450),(1538,1116976276981882938),(1539,98967321968656),(1540,136350046224504),(1541,1134992874514653262),(1542,64684320575458384909893778),(1543,8486186877131357364311),(1544,6641584557044945133601),(1546,284753715345052498618726211606),(1547,1135026961186545691),(1548,15503851719),(1549,981870482754347035),(1550,136349106503711),(1551,1126029664383090897),(1552,98967322066972),(1553,963853889651286074),(1554,7895909108658951888924),(1555,708171223601783476480765640736),(1556,137455330025667),(1557,74961702850856957110714520),(1558,1117010365533331514),(1559,981870489063104570),(1560,7084198295981418356761),(1561,9297870667660967288857),(1563,68917073752780512433815705),(1564,68917073752786559076343953),(1565,8412728729588270121113),(1566,188030850195478),(1567,8486484144393913065499),(1568,126453501706271),(1569,15436873824),(1570,16913318012),(1571,126453501517840),(1572,126453501517855),(1573,133053323575410),(1574,1581224),(1575,9298167937122211668057),(1576,8264852999535111446559),(1577,9150233644879191466009),(1578,1035907085978165279),(1579,8486484127351483146333),(1580,11584825526706189361181),(1582,139101644275900),(1583,1135026959375114318),(1584,711652309243273249),(1585,64987511238522682488291475),(1586,1008911880251097121),(1587,1139547061408719053),(1588,8486367051903113371681),(1589,122060287959235),(1590,7084261373318934568993),(1591,14630576218),(1592,15436824666),(1593,11806208971939506397216),(1594,16242229362),(1595,128108541304966),(1596,11437814554856864014358),(1597,11585406521845049909274),(1598,8264961087019841667105),(1599,13909362977973501091862),(1600,702645114417717281),(1601,684613669787197518),(1602,702645109116059681),(1603,309521584070553915114117136413),(1604,67103352950441143818174599),(1605,1121523315976642774),(1606,15302402216),(1607,137455262523574),(1608,139103389302988),(1609,34758831188952601950634006),(1610,37782326473734976650567706),(1611,1116998272919207993),(1612,702640712008851484),(1613,309521584070549423609117614102),(1615,1810637),(1616,122060220391448),(1617,8043645194133748531233),(1618,1008911879311573025),(1619,8043645186437167136801),(1620,249111617477254935836288426313509052342298),(1621,9150593970242776203321),(1622,15302336692),(1623,11621863147636018077725),(1624,571996609764109550677863374870),(1625,878307482668359705),(1626,68917073752787660064702621),(1627,123709555400912),(1628,123158255698016),(1629,1013431976446206097),(1630,8265123235304366096417),(1631,1121514516997619865),(1632,1135013219506790524),(1633,14832836802),(1634,1008911880251736097),(1635,7969961800084342595720),(1636,75264192533143952200892568),(1637,7932973751190169231494),(1638,113643639274792352479641625),(1639,968379483672469568),(1640,1094475326912929942),(1641,1121529363961749727),(1643,1121508470421790873),(1644,12765664862997775466522),(1645,9335178535359059796149),(1647,139098825097246),(1648,1121530463137857761),(1649,122056462254215),(1650,16711999683),(1651,7084369463005371957271),(1652,68917073743775511530954897),(1653,1139534415682797725),(1654,1396179110363324438),(1655,114359478132871),(1656,936832844864520327),(1657,1044962122311319752),(1658,1121523315976618184),(1659,107212048482320),(1660,68917073707736815618850952),(1661,8412728729586524987545),(1662,12987070831177367224352),(1663,15827869418528638173216),(1664,8117274542246364078220),(1665,227052909682710),(1666,76472970819354881825120401),(1667,299616551934913580619228512281),(1668,126456051654710),(1669,284755528844462396549617623062),(1670,67102098319613411955097654),(1671,12654984380961251581974),(1672,284752808613717738307371589654),(1673,284752808613717738307371589657),(1674,16711999672),(1675,9335174022962265735246),(1676,284755528844462396551161184281),(1677,4908897787113369464011239283154976),(1678,1540279456911450134),(1679,73148535401244119391477815),(1680,12617964804669589348383),(1681,9298167939323516395550),(1682,1031447472856350753),(1683,66498963705984343874896018),(1684,3579078221298600763421),(1685,12282216478),(1686,12617969311017995788313),(1687,12618009843414642122777),(1688,12282396750),(1689,1013428676904345745),(1690,344407298161287724538416036308078697906198),(1691,36574286124867380379582496),(1692,15033884768),(1693,8080538682834816122944),(1694,127008560070836),(1695,34759975013195857382531098),(1696,4464575984432851640345),(1698,126449944354843),(1699,12953493657),(1700,8486322015906839584791),(1701,74961333740315296645193758),(1702,68917073752784360053121169),(1703,37783396492986988307603485),(1704,1013431425616298014),(1705,36574286205931623916429337),(1706,1121530462734835865),(1707,711637464963850270),(1708,864777998262837278),(1709,10201391128),(1710,16980386013),(1711,123709823844511),(1712,972877035583225992),(1713,9335065932722649694272),(1714,1139534415615557660),(1718,864776895597092923),(1719,1139548160920436954),(1720,1121523315909263513),(1721,878307490922766367),(1723,15201053931985456078873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400052,get4 s2400052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b637981470c5d 0x35bc29bc4fb1621 0x9ce1398543085e 0x14f41f384f90911) (w 0x150c1238bc30106 0x11246ae842f0866 0x5b2139c27305ea 0xf2432842f585fe)) (q (w 0xf2639a86f30e9e 0xf9e34d83930c81 0x1bba224c38519f9 0x75466d448998c2) (w 0x2a2a2a6c54309f3 0x20d451d456b82f2 0x22aa2d2c31b144a 0x285c1b345af8992))) (q (q (w 0x5b2400c5b70fea 0x208c4648b7303a2 0x14840384397872e 0xe8c1be407188be) (w 0x2daa401c075064a 0x9f403a894d11ca 0x53c339480d864a 0xd261558348901f)) (q (w 0x208e05780b70fcd 0x2241ac93b0451 0x221609a87a90156 0x147425989851921) (w 0x4c407e87e6910f 0x6460c882c09157 0x1bb43128cfb0229 0x18d467d41158dee)))) (q (q (q (w 0x50c0a386190c52 0x12fc1e74115822a 0x138454142c18636 0x230656287c68c6b) (w 0x195a478c0b1025d 0x24b634b873d1406 0x24be3b8823f0ced 0x1d1c3b18b310e71)) (q (w 0x1a3a39cc46908c6 0x2cdc34d44ed89da 0x1d043b9874f0cb6 0x196c0a1869a8ec7) (w 0x27bc3bd877e9277 0x1a7460b88ce8ef7 0x4f433a494b8cba 0x218c6a886f712b7))) (q (q (w 0x6dc1dc845708a6 0x33141b683a90862 0x1bdc4ad869492db 0x1f9c09e85ea92b7) (w 0x10bc1dc8504930b 0x27de1398d048a0b 0x1522501c4df1a6d 0x22442cc83630c2e)) (q (w 0x285e3e989ee86c7 0x13a41be81eb0a29 0x620f5c075064a 0xe9c45b830d064a) (w 0x303c3ab430d80ea 0x28762198a2a864b 0x256605889590259 0x17fa43fc43910fd))))) (q (q (q (q (w 0x298441645ff8736 0x16c57a4aeb87d2 0x21fc2ed405b939e 0x7e40f34afd92aa) (w 0x22b461d4b318132 0x22b259bc42f15da 0x10bc1528407068e 0x7360e68454868f)) (q (w 0x176a203cbcf0d95 0x31ca59dc7a9171e 0x6fc3fa84650b32 0x5b40f38a6f10e6) (w 0x1ac40bc81730d96 0x1ac6100876d0eca 0x1622537c2151741 0x28640f3877519fe))) (q (q (w 0x2b94664809902ba 0x261c68f8a6f0cb2 0x5e40b986cb02da 0x1d6438c8765091a) (w 0x5cc54a4b5d8df6 0x2d9e1c98d2c96bf 0x22d46254b6b85f2 0x261c3b94b8584c2)) (q (w 0x5e43658d1f03ee 0x94c39784bb0eda 0x8d4114858d0b32 0x1dca5d0cb850df6) (w 0x1db456581790766 0xece39784bb0966 0xbec54a8bc50889 0x1f445558a5f0316)))) (q (q (q (w 0x1fbc50c8452978b 0x1d9428e833f09fa 0x2f9654282730e32 0x2f9437d83b304a5) (w 0x16342cc8bc50eb2 0x2e843ba82290b26 0x297c19f8ac48767 0xecc1168765158b)) (q (w 0x7b21d9cba10eea 0x8d41144bc5841e 0x52c3d2865897cb 0x150c51847a5828a) (w 0x2fc607b86e49463 0x7dc1298a630b3d 0x1bec3658773071a 0x74412081791a2a))) (q (q (w 0x2d7c11684bb0eda 0x1cfc37280e70cf2 0x10bc3ac87a5086a 0x1d3439784bb0eda) (w 0x101c37d4a6397e2 0x14340f7825b02f2 0xe3422385d70f06 0x2b2c17d84850ee6)) (q (w 0x2caa203c4c50982 0x2cae247829d13b2 0x176c595877d098d 0x1d9425384a302f6) (w 0x101c21a85430e32 0x298c37280e70cf2 0x1cfc25d87a50eda 0x10bc21a872f0eb2)))))) (q (q (q (q (q (w 0x101e0728bf10e9a 0x298e05281790d95 0x2ec2595c3b30dc9 0x2b941c68773042a) (w 0x1e2a5f8c43d070a 0x2fc43c88c0f85de 0x101c5318173152a 0x298e3d2872f18ea)) (q (w 0x1dd427d8a6102d9 0x1d3458183e907de 0x1e94531873f086a 0x1cbc63a84070eca) (w 0x298e5d086e48f4b 0x1d641398775080e 0x293408944078f4a 0x196431c89270a82))) (q (q (w 0x4f40a181470cf2 0x2c4420388b50df6 0x1e943ac842f02e6 0x101e63a87190eca) (w 0x18e646f848d0ef9 0x1ac23bec4bb0ed9 0x1b2c3b98099051e 0x12ec3b6817916ba)) (q (w 0x19645c286fb02ba 0x1cfc21b874d0e5e 0x1a6421987590872 0x3941d9428f880e) (w 0x29e4372812d0d63 0x1e962038699051e 0x2e3c2ed817b0ef9 0x1bec3d281570cf2)))) (q (q (q (w 0x10cc3ac872f170a 0xa3e2038699051e 0x2cec5728afd0e7d 0xa3c2a24407851e) (w 0x5dc0bc82028efb 0x79c04681308f4b 0x110a0f3c28f0b16 0x10f41478013080e)) (q (w 0xcc414b873e880f 0x14941f085db062e 0x101c1f483ef0e9a 0x196414785bf0bba) (w 0x7e468a877287c3 0x1dd41f081e703de 0x1db432c828f13fe 0x1db20f3c72f0976))) (q (q (w 0xf8639784bb02f2 0x4dc2cc808d1a05 0xa3c00981f5120a 0x1b2c0f386790cb2) (w 0x5cc5c641e787c2 0x12ec3b681e70df6 0x1ac41478ce30e5e 0x79e372828f0026)) (q (w 0x1b9414780130d61 0x79c53c813087c3 0x1d32098c3e1051e 0x2caa0f3c0f71372) (w 0x1a641478013024e 0x14943a641278262 0x1b94093877d0efe 0x4c434c828f0026))))) (q (q (q (q (w 0xecc0f3873e824f 0x4c178844717e2 0x1cbc0988699051e 0x174c0b986e5152a) (w 0x49e63a81270ada 0x4c614780131655 0x1d9438c89cf0e7d 0x4c20f3c1270eb2)) (q (w 0x293433c86e501de 0x274c661874d13a2 0xa3c38c876503ce 0x4c639f81270eb2) (w 0x2640fa87fb04a5 0x14741268cfb0cb2 0x1c643b286cb0efa 0x49c3ac828f0026))) (q (q (w 0x5e437d822d0262 0x4c41208b5e8263 0x93c27d8a9483cf 0x4c609888b503ce) (w 0xf8c4568cc30fad 0x394077874d0a4a 0x1d94562877514c6 0x1d6414780130e32)) (q (w 0x19e409886e5024e 0x79e6618cb48027 0x114c1ab83e1023d 0x1c643b281e7139a) (w 0x4c40938759051e 0x114a009cc750026 0x16dc68e41278816 0x22dc4c188a68263)))) (q (q (q (w 0x93632a864b073e 0x195a127c8fd0025 0x1fc4086428f9ab6 0xd5c4e9899686af) (w 0x10c42288379069e 0x93414786551832 0x5e432143578c96 0x18fc3228d4f06f3)) (q (w 0xa3c32d89cf0832 0xd5c32a864b116e 0x114a1abc65d0026 0xd5c4f48431049a) (w 0x936126828f0caa 0x10c412689bf0ca1 0x10c44ff843111fa 0x8d44bf89ee849b))) (q (q (w 0x272c46183c486af 0x2a1a1d9c51d0966 0x5c45843c58b16 0x5e099813500d6) (w 0x1ae25e847d151d 0x1ae0358b2f19e5 0x249c1f0c7b500aa 0x193425d86570a82)) (q (w 0x5c2a184370872 0xe1466489a8802f 0x101e07e800887c7 0x15f22edc3ef1929) (w 0x2ff232cc3eb07da 0x5e26e8653002e 0x7ae4f181eb0515 0x22c2097ca81025d))))))) (q (q (q (q (q (q (w 0x194c5ff8a7d12aa 0x2afc4908b428cf3 0x19441c9874e8d33 0x1ac61b4836b0636) (w 0x1b2e3298099164d 0x932238c4711775 0x6ec1be46e58126 0x1bee20488ec8377)) (q (w 0x4a38cc9350251 0x10243f9472f8f62 0x2ed438a473f84e6 0x10c41d380188e9b) (w 0x1d9613882790eb3 0x7323b6c9c70025 0x1b945aa47738626 0x1414086834a8dcb))) (q (q (w 0x256c37684310752 0x1416662836d036e 0x6dc4ad842f1871 0x231c089477586da) (w 0x33cc2628927053a 0x2f84290845f0a82 0x6dc4ad85050626 0x14163768cc506da)) (q (w 0x237c35b8d4f0df9 0x27dc37f8be102f2 0x2cdc37983130dda 0xdb40db895b0dda) (w 0x14140098667198a 0x1df65c986ee8a0b 0x1a245768d510695 0x44c463828a8f63)))) (q (q (q (w 0x19dc2a0845f124e 0x4f42a1877d0976 0xdb4662801b1ae6 0x20923ebc95b036e) (w 0x35cc3eb834b128a 0xc4c1b6895b0036 0x1b421a5c1b7198a 0x6aa1a5c34b0a0a)) (q (w 0x2a3c35b87a3095e 0x2f8422f81790da2 0xfdc03a86f10a86 0x9cc37f842f0de6) (w 0x4c42e941ab8d0a 0x2e6444c4131814a 0x1bbc0988443088e 0xbd65e682f48a0b))) (q (q (w 0xe3c37e8647070a 0x1bdc35b8505071a 0x141603a86f50de2 0x1414378c17917c1) (w 0x1a141a581ab0a0b 0xd2c28241ab8cce 0xa7416245058d0a 0x2f84368845f1602)) (q (w 0x10bc37986ed00ea 0xa1428282730dfe 0x6ae33381ab04fe 0x127c2bc816f0d3d) (w 0x7dc0ca84af05b6 0x292c087852f0302 0x159c30588d904aa 0x1b5a0c0c23f0b32))))) (q (q (q (q (w 0x17141e882f70452 0x8fc54581810b1a 0x31ba0c0c3f701d2 0xd2c0c0874b085e) (w 0x25f400d842f0356 0x6560d884f48303 0x15bc46c87a70251 0xfdc0ca882f0b36)) (q (w 0x25f4638823f0a86 0x6c21781ab0696 0x8fe1dd82f4832b 0x1b24074872b0cae) (w 0x12ec33b874b125e 0x2c4c13981ab0302 0x311400d8543085e 0x8fc326425584e6))) (q (q (w 0x1af40c080e90e56 0x14d439987250cda 0x2c4c13981ab04aa 0x60600d8543085e) (w 0x6ae00d842f16b1 0x60413981951889 0x6560bc81818356 0x6ae69e81b30011)) (q (w 0x150c2178b13154d 0x8fc5bd8ac0847f 0x323c0bd81ab129a 0x65422f8543085e) (w 0x5c32341818302 0x5145778b22832b 0x8fe5ff8abf0d32 0x1e6a12ac42f1621)))) (q (q (q (w 0x2dcc2a188b7097a 0x2dcc0b642c5889a 0x11345b98cac85b7 0x6045a9833a85eb) (w 0x2464162803706be 0x81c2888313060e 0x84c0ea81d303a2 0x10c421782f502ce)) (q (w 0xb16226844b0866 0xb1428b849905b5 0x76401b42db889a 0x145422582db03b6) (w 0xc1c189844d058a 0xb6c0c08cd285b7 0x145c13084bd0866 0xda162c44d058a))) (q (q (w 0x74c0e8812305ce 0xaec57b80dc85b7 0xbd60b38af90106 0x12f630e81430c31) (w 0x12f40ac81470c81 0x1a2434a88b6897b 0x2fbc38888b689eb 0x1a0227ac43309ea)) (q (w 0x19046a9850582f2 0x2a6432f82db05ea 0x5cc434831b12ba 0x1a0c00d88410026) (w 0x10bc34d869d0d1e 0x1134225843304e6 0x6e2188795058a 0xd7c19d80731435)))))) (q (q (q (q (q (w 0xa14044803703b2 0x9540b98c488113 0x1134225842f0112 0xcee218801b09ea) (w 0x307418d895d1931 0x1e5416280130676 0x60219dc01b0862 0x159e139843317ee)) (q (w 0x32b234cc0410035 0x13d4144844b05b6 0x117c5bd8b008513 0x1c4434c86368e23) (w 0x10bc2a184bb0676 0xcee27a82810862 0x21417a824b006d 0xa24130828515e2))) (q (q (w 0x112c2198273085e 0x159c00d84f5089a 0x21401b424b8676 0x1804336864d045a) (w 0x227418d895d1aa6 0x1cc435e824b0026 0x112c13980f70676 0xa142188795058a)) (q (w 0x10bc5ad801b09ea 0x6c139886d0036 0x92e477801a806f 0x31541258179006d) (w 0x2d1a144c4bb0036 0xc6c4ae866d0112 0x1e54226844b0026 0x5bc16287310862)))) (q (q (q (w 0xdc21782890e4a 0x7b2044c4f50496 0xbd426d893f018e 0x2c4427881b105b6) (w 0x150c0b780890302 0x112c2198431085e 0xdc56c84f5089a 0x6c139886d0496)) (q (w 0xde18d87e28037 0x22607b8235044d 0x2efa00dc3130035 0x2f92063c9a709e2) (w 0x892125c59701ee 0x163c1254289834e 0x9cc4968c450ade 0x49456c86f90862))) (q (q (w 0x12ec468874b1a8a 0xfbc6b78c448497 0x310c21d8b0300ea 0x1d2c5b28d450496) (w 0x1c540bb800902de 0x92e2a181250976 0xb1617c82f111c1 0x2d9216dc095071e)) (q (w 0x310c16d86571642 0x92c428842f1092 0x1c540bb800902de 0x6bc5b2424b8976) (w 0x80c0568a8b178a 0x5dc0b780090496 0xb6c32b84bb0e2a 0x2b625d88491886))))) (q (q (q (q (w 0x6be290845f07b1 0x92e44e8c5f153d 0x1a6a17ac82b0455 0xcbc009433b95ae) (w 0x112e2918012865f 0x4a0d8c1b10025 0x13ac00941b38366 0x13ae2778012889b)) (q (w 0x4a26cc4d90025 0x136c00944d789ae 0x13be290801289b7 0xce222fc45f0025) (w 0x146c00943398992 0x139e273801289e3 0x4a194c3290025 0xcd4009432d865a))) (q (q (w 0xcce1998012866b 0x6e226ac4d50025 0x13a400941b98992 0x6d60da801289d3) (w 0x118227ac8270025 0x132445c44618992 0x148649180128a37 0x4a291c91d0025)) (q (w 0x1e1c0094567934e 0x1c4646380128d33 0x4a3c3c94d0025 0x13244f447a79256) (w 0x1fc626489d08faf 0x4a3f9c9510025 0x13244ea482593f2 0x20ae4728012904f)))) (q (q (q (w 0x4a417c4c913f9 0x2a74009485195a6 0x22662648ab490db 0x4a458cb010025) (w 0x29d400948b796ee 0x230e48d80129173 0x4a463c9b70025 0x2e4400942b18562)) (q (w 0x236651a801291a3 0x4a3dcc7b90025 0x2efc00948e597d6 0x1c5e264871691db) (w 0x29da477c4c918cd 0x43400948fd8992 0xf761ee8012821b 0x227248dcc8f0025))) (q (q (w 0x13241a8489d8992 0x13f626484fc86a3 0x4a48ecc290025 0x132468d483b9076) (w 0x248e5e880129243 0x4a495cbdb0025 0x132451c43d587aa 0x1b6264806c925b)) (q (w 0x4a41fc83f0025 0x232400943d987b2 0x1d603a80129193 0x4a031c4c900c5) (w 0x132439c407180e2 0x1d8e26487628e73 0x4a186c30d0025 0x20340094397872e)))))))) (q (q (q (q (q (q (q (w 0x10ae2158012901b 0x4a401c8030025 0x132436541eb83d6 0x24be5e680128d97) (w 0x4a49accd10025 0x6ac009434b8696 0x6060c080128357 0x4a063c0c70025)) (q (w 0x13241254013835e 0x2e41d781ba835f 0x150c1078573197e 0x92e0ae8c308377) (w 0xdfc1518c771739 0x24fe0fb8c868993 0x40c292833114d9 0x253665786a4928b))) (q (q (w 0x1f4446b8cfd0de9 0x353c1c285930dfa 0x199c0d3837d0d4a 0x250c07e807100e6) (w 0x1bdc21c89450de6 0x1a9666786d10dfe 0x1a96352817b0fcd 0x14fc29e84b915f5)) (q (w 0x41c090453f82d6 0x57400b4107924a 0x235e4aa87e88243 0x1ea44a2c8a11a19) (w 0x64e0c988ce92a3 0x20424adc4af0a55 0x2f1c32187a91042 0x27dc31048218d02)))) (q (q (q (w 0x1654201852a92ff 0x3fc4a0440389c2 0x198c0a886c2932f 0x1aec363898f0fde) (w 0x1adc4cf8662934f 0x34ca4d4c15d02a2 0x4e4310868106e2 0x1b0c20f8663029a)) (q (w 0x269e32189a71352 0x269c4d4c20b04c1 0x54c4bf86c2936f 0x25fe35d86c702ae) (w 0x269c4bf89b70d6d 0x23ec4598a5a936f 0x269c0af88fb8d6e 0x26dc331841f0d86))) (q (q (w 0x2736450812c938f 0x263c0128311011e 0x23ea047c6c70d76 0x188404788fb98fa) (w 0x26dc331841f138e 0x27dc47d408f934e 0x4d247dc6bb0d8e 0x2f0c52949a79142)) (q (w 0x26de00e8023147e 0x5c4529854d1781 0x25444e68a3f0256 0x153604788fb136e) (w 0x198c4bf89a90d6d 0xdc429d454d8a9a 0x4e40a886810d86 0x190c35d86c70cc6))))) (q (q (q (q (w 0xdc4675453b8a9a 0x1adc0ae86c304e6 0x14ec2a68643133e 0x190c1398cfa8a77) (w 0x1adc0af81590d86 0x188435d86c7133e 0xdc46af454d8a76 0x55434088fb8d86)) (q (w 0x18842a686630276 0x2132047c08f0a76 0xdc422c453b86e2 0x1a0409d86210612) (w 0x3232184c6630a76 0x26a4321454d878e 0xc243618151109b 0x54447d43098cc6))) (q (q (w 0x23ee33189a90c86 0x190c36181130c41 0x1a0409c813f0276 0x1aec363830911f6) (w 0xf2c41043098cc6 0x1b0c2148151027e 0x10a63318309011e 0x2afc529453b8a76)) (q (w 0xc4c49b4821916a 0x10cc184808f085a 0x9a216c53b0852 0x10b44568405061e) (w 0x98445a88210442 0x10a418486bb0d8e 0x1f12184c53b1352 0x18840a686431142)))) (q (q (q (w 0xc2633184290612 0x1a0433181391099 0xc4c22b43098612 0x1a0421983710853) (w 0x1b0c0a98621027a 0x198c18486b702ae 0x1adc4788c7c8613 0x44403e82591022)) (q (w 0x295a08bc309022e 0x45c06c88a118fa 0x238c5e98ac281b3 0x1aec36382e701b2) (w 0x36602a804f0612 0x33e208bc13518f9 0x45c14286bb0d8e 0x10b635b80d901aa))) (q (q (w 0x10b408bc8e3022d 0x36406a86bb0d8e 0xd408b442d8d6e 0x1aec36386b7085a) (w 0x82c06c80d50612 0x23c440840d581b2 0x228406d807d0222 0x31f206ac30901aa)) (q (w 0x82c35b80d50f1e 0x36418486bb0d8e 0x1aec3c740d5809e 0x4ca06cc6c70612) (w 0x25ec35b8c7d147e 0x354011801d0612 0x2514184411181b2 0x97208bc0d5003a)))))) (q (q (q (q (q (w 0x45c63e86b701a6 0x34e06a811101b2 0x1adc1b8820b01b9 0x34c06c811718fa) (w 0x34c06b825881a7 0x44408b8c7d0d6e 0x29a2069c0d501b2 0xc22069c0d3134e)) (q (w 0x2e3c40840d594ba 0xc2406a86b718fa 0x2c41b880da81af 0x188404180d7003a) (w 0x1adc63e86c302be 0x1b1c0b6830901aa 0x35c0b8881081af 0x35435b8c7d171e))) (q (q (w 0x10cc53440d58612 0x24ba06bc0d301aa 0x71422c40d98776 0xc2435d86c706e2) (w 0x35c06980d50036 0x106424d8a2c81a7 0x18841898459083a 0x1b1c0a181410d6e)) (q (w 0x34c32183090d76 0x35e219844e81ab 0x1aec36380d50d02 0x25ea06ac3710612) (w 0x1adc184825f02ca 0x190c06a86c302ba 0x1b1c06b40d381a6 0x150452640d58d76)))) (q (q (q (w 0xdc425d84590d92 0x1af400d86bb0d8e 0x35c1b885e681af 0x35206bc6c70d76) (w 0x35606b8a6906e2 0x1b2206bc22d1589 0xbec220411188be 0x5960728bde822f)) (q (w 0x3594002815319ed 0x71620d828b1ac6 0x1b4433281570db9 0x19ac0a7864a8417) (w 0x12ec38a43098dda 0x268c4cc441d8e06 0x1b644668682885b 0xbc33286db0dba))) (q (q (w 0x6b43a2444183be 0x1f4444a8445035b 0x113e2cc859f0b1a 0x1bbc24dc7850a11) (w 0x126a29dc9170e62 0x31b4387449b83ee 0x1c5cd46d9800a 0x263c18585868f0b)) (q (w 0x1c3d68d25114a 0x1e7c15f478f8842 0x267c3c742bf800e 0x1a5409f86748f1f) (w 0x2ef414546958eaa 0x13c426d48218616 0x1994450c2c1109b 0x29cc057806f0cde))))) (q (q (q (q (w 0x2a1433d80070006 0x19bc03f82be8cdf 0x20841ac840d0ce2 0x19be00383e90072) (w 0x110225cc4b91425 0x29cc05787951142 0x10343a2875b057e 0x4fc03f834f06b2)) (q (w 0xfa4628866f1042 0xe434a80070006 0x23c5428a650972 0x19be3c78cc515b2) (w 0x11041c685a51099 0x23453980af0f2a 0xd6420682bf0d1e 0x2ffc410807f069e))) (q (q (w 0x19bc66f86910cbe 0x23c34a84b90072 0x1e3c6628a6515b2 0x1fe1f48003000e) (w 0x96407182431795 0x9661a9835b0f3e 0x96418585870515 0x1a54344869117fe)) (q (w 0x9666628a650972 0x1a5412c854d18a1 0xafe4cf8259998a 0xc2c3d685871149) (w 0x1fc36c828b0f5a 0xafc12c84210846 0x14c4122881e857f 0xafc236875505be)))) (q (q (q (w 0xb0433d424584b2 0x194212cc6710cca 0x96409c86450b4a 0xc3c65d83b7070a) (w 0x1b94139820904f2 0x1e546288ad9011e 0x192a12cc12506da 0x9646b287ef0272)) (q (w 0x494628840907d2 0x195409c867484b3 0x19ac5618af4857f 0xafc12c824d0272) (w 0x82462884170836 0x267c4524209824a 0x8260928209083e 0x310a12cc99f0329))) (q (q (w 0x1bd414584dd0a82 0x209a15fc70f0eaa 0xb7e37b86ed0616 0x108c4cf8121057d) (w 0x92a15fc41f0842 0x1bdc37a828b05be 0x9644cf82bf0dda 0x108c20a8421083e)) (q (w 0x96605e8a708497 0x1bd215fc15d101d 0xafe0ca82bf1632 0x92c15f827313fd) (w 0x217c06685a485bf 0x97a066c0ef0132 0xc3e13985450a66 0x2ffc348434f85be))))))) (q (q (q (q (q (q (w 0xd6e121825e86b3 0xd6c608830b004d 0x9fc0a8866b0cea 0xede16f824b0502) (w 0x25542f5843914f9 0x98220dc1510872 0x16fc2c58b3f03de 0x309404c8665144a)) (q (w 0x2054338841b0f2a 0x54433a866b076e 0xd3c1ac8ad9011e 0xede16f82090496) (w 0xc463878311004d 0x1044188835b16c5 0x3343a2840d102a 0x23c1f487950dba))) (q (q (w 0x1d5438782df15b2 0x92c1a783b70ce6 0x10e412c8134819b 0xd3c1ac83b7019a) (w 0x19e2066c2090496 0x156c63d42598872 0x28ec07785cd04be 0x27b408b43118636)) (q (w 0x164c55f80270fa2 0x8b412188951822 0x97c4a48ad9011e 0x19442068411086e) (w 0x9643ca86450622 0x33432586530c7e 0xd6456c808f07d2 0xb7c104824b069e)))) (q (q (q (w 0x194c0a68672804f 0xd3c0138b570c62 0x27740d640278496 0x21ba066c6dd01ca) (w 0x45e21b89dd0f52 0x1d1418d82871475 0x1b740d380cd022e 0x23c01383e90f2a)) (q (w 0x9c4c8867315b2 0x301c0aa8c20819b 0x97412183c7022f 0x1de453280cd004e) (w 0x85c1088116829b 0x2994066814d022f 0xc3c066c0270ef2 0x301c0a98c20829b))) (q (q (w 0x2bb40e241539536 0x9cc013815302d2 0x54e0a680cd082e 0x5ac0e2827315d9) (w 0x3340a98417029a 0xea421440cd804e 0x1d2454b82c10f2a 0xa44fb816b0faa)) (q (w 0x2b64047840907d2 0xee46b2813d1ac6 0x1b82014c273004e 0xea438e87950582) (w 0x1c2c18984570776 0x358c56c808f0052 0xee46b28d51027a 0x9c1f482730812))))) (q (q (q (q (w 0x90c5b14029819a 0x109c09f825f078e 0x97c1e38b1c811f 0x9c0148cc5011e) (w 0xa65d380dc804f 0x293a047c6fb1629 0x33636386bb1872 0x53604e80a31359)) (q (w 0xfe414589d70d9d 0xb5417d814d067a 0x1b1455e88f9088e 0x1aec06986b90d3e) (w 0x26d4463802f0d8e 0x10b4145414d88be 0x117c4da84b30f4e 0x121414088b082a7))) (q (q (w 0x137c0a985070a42 0x1e0c1b2831711da 0x5342e985d70b6e 0x117c31c86cd102e) (w 0xbc22586c70d76 0x27ba0a6c43d118e 0x534684415383de 0x139c4e587ca829b)) (q (w 0x3320b4c4b31186 0x18b40a686c3085e 0x23b2066c8c7024a 0xa2c194878708e2) (w 0x1a640c589b5091e 0xa3414886c908be 0x112c36386bb019a 0x22066c8c7005e)))) (q (q (q (w 0x72c0dc414d99de 0x374095811a82d7 0x20c51784f703b2 0x5b428a8433086e) (w 0x2f1208dc5170316 0x4b2033c0b300ce 0x2ec44f540298052 0x19c01480b10a2e)) (q (w 0x11b467940298a2a 0x84c68a40678506 0x2c1c0aa84448257 0x2c420aac75d0c7a) (w 0x6e621b8173116a 0x1b0c36e8099167d 0x7440ea88fe838b 0x17ea104c187152e))) (q (q (w 0x1e8428582f31412 0xc6c373855109c2 0x84636e83ef0f2a 0x8440b98215152d) (w 0x1b5c32282090dd2 0x7bc21b84330db6 0x181c51342098872 0x17242e288050ba6)) (q (w 0xbb417988dc8423 0x84e18d8211079a 0x85e0bd8b8f0011 0x69c4a6867b0e3a) (w 0x10e4109838d102e 0x1522125c31b0866 0x1d6c0d382350aba 0x85412586c30dea)))))) (q (q (q (q (q (w 0xc6c0dc8433040a 0x9660b98b62840b 0x2c42125c4330496 0x5e4125821d086e) (w 0x81621c8795040a 0xf3417682f311b5 0x8543bb838d0422 0x84618d81730ed6)) (q (w 0x1b0c36783ef0409 0x1802125c1790866 0x1d6c08f84e101ca 0x96410a81d103a6) (w 0xfbc42d86f5046a 0x6e421b820507d2 0x92c21984390f2a 0x92e07e88e8840b))) (q (q (w 0x1c840e881d3023e 0x1d741088ab307d2 0x1daa0e9c4370866 0x1e5410281d302e6) (w 0xf1430241d38872 0xe3427082058a16 0x5cc0b682150e9e 0x1b043a487450ea2)) (q (w 0x1e540f7843703a6 0x5b60bc84330872 0x19b20e9c55d0c69 0xc6c0d3894d042e) (w 0x1c9c35e873318be 0x5e40b687250e06 0x10e43ca8433086e 0x84c50689ec82db)))) (q (q (q (w 0x194c326865107de 0x5b40ca86470cba 0x1e540dc84370866 0x2c420b6c2090872) (w 0x150c2598187073a 0x84654386ba8413 0x97610a821d1699 0x5b60b684370411)) (q (w 0x131a008c38d0021 0xa2104c2fb106e 0x262a014c8570236 0x1fa43f2811b871a) (w 0x1f9a141c7e10bf2 0x1ac48342879616 0x21c40f1406b924e 0x1c740d3838d090a))) (q (q (w 0x1fa4672874d1116 0x10cc23980090fd6 0x5ec0dc84390f2a 0x1fa40af87e683c7) (w 0xa460bd8b8f0c12 0x2f64053809f0bc1 0xbcc2de85f106d6 0x34fc2c985910592)) (q (w 0x27e0d3831b0456 0x9bc67285cf0505 0x2c42d180091096 0x10cc21b85430156) (w 0x17ac077809e814f 0x169c3f085ab1096 0x4b2141c8110fd6 0xb2621c8795014e))))) (q (q (q (q (w 0xe141158797088d 0x2c409680dd01ca 0xb7c20382c885bf 0x1b6c0d3870b0106) (w 0x32c0b681790d82 0x18bc18081b9194e 0x10dc3a281250ac2 0x19443542c98866)) (q (w 0x29c4ac8283025a 0x11cc69e81730592 0x32c3ca816d02f2 0x1aa053c4370872) (w 0x150c0f18541171e 0x10dc0bc86c10872 0x6b404f406b814e 0x1c3439386dd0d86))) (q (q (w 0x8cc35b40a78d5a 0x156c1158229034e 0x78e07788d30b9a 0xa0e06988171031) (w 0x9e40158af91699 0x2ac065816d0012 0x184a015c1730162 0xe141b88a25034e)) (q (w 0x19e23580668593 0xc6c05381e30bd5 0x137c0ee8b1085bf 0x17bc1128861045a) (w 0x69c0f485850b1e 0xa0c17d814c83bb 0xa40ee86bb0d86 0x11cc16482df0056)))) (q (q (q (w 0x1ac3ca81b9086e 0x5b40bc806d011a 0x2ac05881730196 0x2c43f584330872) (w 0x540c8402b8156 0x5b4014851701c2 0x21f43f540158196 0x3940328105147e)) (q (w 0x1b621b812d01ba 0x1fac2ab888b0421 0x41451f85910012 0x4b403680dd00ca) (w 0x6e421b801502f6 0xac065816d02f2 0x169c2d5809e802b 0x27a032c7eb1096))) (q (q (w 0x78c133866d0cc2 0x23d2036c31b1a7e 0x29c036820b1552 0xc6c072806501fa) (w 0x6e421b8473025a 0xac03584390f2a 0x5e400a8371070a 0xa2a00ac17b0866)) (q (w 0xae1df8ce5130e 0x264119888f1325 0x19442bb8671034e 0x3462032c6c10de6) (w 0x296431f86631612 0x16fa032c0650636 0x19cc0d68233034a 0x19437a86c30d96))))))))) (q (q (q (q (q (q (q (q (w 0xf8a032c02f161e 0xbc4f6848d122a 0x188c180892080d7 0x19436b86dd0d6a) (w 0x10e40178b0f00d6 0x10cc00a81b9086e 0x1b656f872680cb 0x192053c9bd0c61)) (q (w 0x1234664406582f2 0x160c223410582e6 0x5e400a81048323 0x91c56241058372) (w 0x262c0b9865d1686 0x69601780670ca2 0x1b3c67380d704a5 0xc6c4c58d0b052e))) (q (q (w 0x174c2db85dd0b42 0x200206bc301088e 0xbc36083c90132 0x175c3c185d3192e) (w 0x325c180844701ae 0xfa469a40d7805e 0x26431e85bb035b 0x1884312831b1316)) (q (w 0x69406b862f0c76 0x325c01780670a86 0x440d681ae80cf 0x1af4398831b0132) (w 0x1a9c38086ef0c9a 0x41464b80670e4a 0x10dc2a1847300d6 0x1942198015161e)))) (q (q (q (w 0x6e40bc8439005e 0x16fc2c581c48023 0x1b0c37a81f50d96 0x1ac032c653005e) (w 0x6e400a84370022 0x4621c81790866 0x1b6a033c2fb11bd 0x2646858577167e)) (q (w 0x1ae22385dd0b16 0x1ac0b6864b06a9 0x10dc017837100ca 0x19c1c281b9161e) (w 0x5421c80110786 0xc5401540118866 0x42032c85911be 0x9fc3da401182f2))) (q (q (w 0x5ec0168ab70072 0x5400881730073 0xd42a083e080cf 0x5cc033817b005a) (w 0x5421c84370a86 0x20b43ad40118022 0x19e6728354805b 0x16ba035c0110a89)) (q (w 0x146a06bccf51916 0xe2082c2810926 0xe60b9817b080e 0x5b642188a30dfd) (w 0x204a0d2c3a91319 0x80a0d6ca870ff2 0x31b43f441b982ee 0xd9c405850c838b))))) (q (q (q (q (w 0x1dfc07b85c683bb 0x80e22b88a483c7 0x1b42105cc4f0eed 0x1bf20b6c16d1086) (w 0x24e41b342118f02 0xb260fa88908507 0x3dc44a87dd07a5 0x1d440f186e885bf)) (q (w 0x16c40d084d885db 0x26ea187c28d0902 0xce4086431188de 0xd6e2378d4c869f) (w 0x1e22145c46f0515 0x11bc40a439d88de 0xee623788a6876f 0x238a1dfc46f1151))) (q (q (w 0x11bc2b343c388de 0xf8e23787d687c3 0x278a165c46f0595 0x11bc50c441188de) (w 0x106e23789ce882f 0x28ca210c46f13b1 0x11bc4f3442788de 0x10b623789748853)) (q (w 0x2b3a220c46f131d 0x11bc4f9444b88de 0x11b62378aa688d7 0x2c5a238c46f1619) (w 0x11bc158448188de 0x124e23788628563 0x338225cc46f1499 0x11bc18544dd88de)))) (q (q (q (w 0x15e23780568617 0x44a290c46f19d1 0x11bc35f411388de 0x9d623782748a63) (w 0x60a299c46f19f5 0x11bc68b418388de 0x18e23780628a93 0xc322aec46f1181)) (q (w 0x11bc59b430d88de 0x160e2378a6e8acf 0x16a1a3c46f068d 0x11bc152405b88de) (w 0x7ae23781ea854b 0x79a2c3c46f0f61 0x11bc06341e788de 0x16962378ac4818f))) (q (q (w 0x30da1c8c46f0721 0x11bc2a645b188de 0x171e23785e68a9b 0xe922e4c46f0f09) (w 0x11bc0b443a588de 0x1736237881a82d3 0x192015c46f0055 0x724436406588de)) (q (w 0x17860c38b4c88df 0x17c645a85e784c2 0xb54067834901a1 0x9a41358a5485ab) (w 0x22cc1e38b4c8693 0x51437586490bf3 0x9042f046078296 0x30f2120c25f04c2)))))) (q (q (q (q (q (w 0x166438485b7086a 0x24c3958b6d01ee 0x8d42d2871e8bc3 0x1bac36985e1045a) (w 0x10431345e18482 0x1084080811e8c27 0x176e07b85da8c5f 0x176c03e862f0e11)) (q (w 0x189c0bd85410b56 0x1c0413182670082 0x178432482410dd6 0x16ae36985a50e3e) (w 0x10ec03a82df0da5 0x49413482670796 0xb7e38685ab045a 0x7444098d150e35))) (q (q (w 0x251c2df8b4d0b42 0x10d43828173014a 0x16ac11682df0e12 0x1c3430382410dd6) (w 0x15d447586d28483 0xb7e05289470b7e 0x10d42d5cd290e11 0x19a409f82df0e0a)) (q (w 0x90638687010482 0x20cc1e980f70da5 0x1c2405289470b72 0x904218842f0e0a) (w 0x184a120c26904ce 0xb7e12082630ee6 0x4fc2d58241137d 0x4fe33482df0e1a)))) (q (q (q (w 0x192455785f90dd5 0x185c2d085fb10ce 0xd2627083490bea 0xa222d5cb511a29) (w 0x156c2d586eb046a 0xd24269871b0bea 0x9a4135824f034e 0xb7c38686d3027e)) (q (w 0x8b42d242898482 0x8bc24d43499026 0xcfc242822d0882 0x8be25984c10b4a) (w 0x90414489ff0e3d 0x9a4135888c8483 0x4fc303824084d7 0x4fe38082df0e1a))) (q (q (w 0x13bc09f89890d0d 0xfbc41f871e8483 0x20cc33483cd07d2 0xd9426185b901de) (w 0x9941ec871b071a 0x34f4277826904ce 0x10cc21b870d0e12 0x1b4c1208705049e)) (q (w 0x90609f868708be 0x90409f806b0d0d 0x114c1c2871680d7 0xfa41f7870d0836) (w 0x149438f8709079a 0x16f42e5806b0a3a 0x98c133826b0be6 0x1a1c120801104d2))))) (q (q (q (q (w 0x35da035c6d3027e 0x12ec380413f8b6e 0x112a035c06b0e26 0xa0421784091396) (w 0x5e425d87128483 0x1ae03586b90e02 0x20ea131c01b0a89 0x11241ab4265882e)) (q (w 0x9a61198c5884cf 0x93a135c01b11bd 0x1d4127428984e6 0x117c0d588d085bf) (w 0x2b021b2c4ef1236 0xd9458881b30f0e 0xb7c127801b1236 0x1a640c5845f09de))) (q (q (w 0x2b721b2c17902f6 0x143c45843cd86de 0xf3426b83e11216 0xa241b2845f09de) (w 0xd944858a06879b 0xa7c19980088893 0x9fc22483e115ba 0x13bc60f8a8f0eda)) (q (w 0xa241b2826d08be 0x9fc1428a8e84ff 0x281a13fc45f09de 0xa041b2845100ea) (w 0x117c277882b0e22 0x1142131c4ef04c6 0x11241f08add00ea 0xa2c17482e5079a)))) (q (q (q (w 0x9fc144836504da 0xacc236427f84c6 0x9fc131836504da 0x28ac2f187e684c7) (w 0xa7e18584c484ff 0x10ea159c43106b5 0x259c09442e980ea 0xf3627b828a86cb)) (q (w 0x1f92224ccc30991 0x3132061c0c3017a 0x2354094444b957e 0xf6c196828a88a3) (w 0x3044918515092e 0x2452236c44d03a2 0x172261c45f13ca 0x1d4411a823b047a))) (q (q (w 0x9944c980cf03ca 0x17742d085650b16 0x15dc1c78099088e 0xb943a28cd70ca2) (w 0x130436082fb0036 0x1264379816f159a 0x1c2c355817f0432 0x17603a87350e8e)) (q (w 0x329c17f83b50615 0x1d14385821914f6 0x10cc347417f8036 0x194453d81430e8a) (w 0x127425c42198de6 0x6041dd851708b2 0x329a132c21d0866 0x5fc13287451572))))))) (q (q (q (q (q (q (w 0x1743858abf0432 0x18940a0868480bb 0xefa0bfc4bd0c8e 0x13a41e0426597ae) (w 0x61c02a85130572 0x1d4587818b0312 0x1a24659864a8313 0x6040bf82650317)) (q (w 0x2afc0c484330036 0x87427a41899226 0x1c36c42658312 0xb9c48d84288573) (w 0x8c0b78055009e 0x1560c482650a86 0x1c3c376815f0c51 0x2e3c0b88008893b))) (q (q (w 0x1543bc849d0993 0x9941dd8abf05d2 0x132455b40558312 0x246c50a41898046) (w 0x8760b7821d0a86 0x1142132c01b1599 0x247420b449d81ee 0x150c46484e715fe)) (q (w 0x135e132821d00ea 0xf0425782b701d9 0x1d426f84e90a52 0x33f42ea860d1202) (w 0x9940c3838507de 0x15602e8055043a 0x61c02a870f1429 0x1c8450a405584ca)))) (q (q (q (w 0x244c26b818700aa 0xfb41f584e480ab 0xd6c31e405d80d6 0x30cc0a281410eba) (w 0xf82076c7210d3a 0x117c2778333101a 0x1ee42758b4c8283 0x298210ec45f030e)) (q (w 0x8c43cc42b7910e 0x7cc11282fd037e 0x16842ad87d1169a 0x57c2fa85f30932) (w 0xa426f863709a2 0x9740d385150a2e 0x1d7c357876f0dc6 0x4418d86f90cae))) (q (q (w 0x12ec0358439005e 0xe3c1c5838d070a 0x342421c802f070e 0x13ac47640298022) (w 0x1bc06e40c7818e 0x75426a81db11a2 0x76e21c84370a86 0x31c0ed81ab09b1)) (q (w 0xe1422f817b1a7a 0x196c38e84370a86 0x10e4017838f071a 0x10e4017838d0ede) (w 0x34f20d5c4bb0052 0x2d320edc4370026 0x1540ed8657125e 0xe3c01484bb0356))))) (q (q (q (q (w 0x10e40178437070a 0x10cc0ed8c428053 0x2a3c17080528357 0x7ce21b8543183e) (w 0x7cc118c45f1885 0xcb400441f38866 0x31c2a084b50516 0x1c3c621817b04b2)) (q (w 0x1fca0f9c1f30866 0xcb403480df0f66 0xadc3f48a3d12de 0x5ec12c8173018e) (w 0x7cc4f683851886 0x10e42198543086e 0x10cc01481ab0462 0x37e0088c4280d3))) (q (q (w 0xa6219802900d2 0x2d1a034cb790a2d 0x1cc4497843700aa 0x1cc45bc806c8357) (w 0xbc2198727071a 0x8d45bf41f38872 0x1ccc36b81a71506 0x8c621c802f0d7a)) (q (w 0x137c1188b950b99 0x1a40d581f30a2a 0x1bbc393838d0e62 0x10cc1c2802900da) (w 0x11d2014c439005e 0x1a621b87250022 0x24bc25d8d3d0e95 0xe3c3a7865100d2)))) (q (q (q (w 0xa43928745071a 0x10dc2198439005e 0xc9439e4029870a 0x1a5c02c867680d3) (w 0x1d5c3b8875f0d5e 0x10bc5fa41ab80d6 0xade1c68c1c83e7 0x287a170c4371811)) (q (w 0x220c24288ef10d2 0xbf621784370982 0x12bc25985d90d39 0x1a0c32f81bd05fa) (w 0xe34217843714ca 0xc960f984350f2a 0x18dc1adc1790c41 0x12ec19281310082))) (q (q (w 0x10bc21b8a65088e 0x1e5417081f3071a 0x20241ad4325886a 0x39c25d82ef0c6e) (w 0x2c2418086230c3a 0xb841c6832506b7 0x10dc53284350f2a 0x2af2170c1f3085e)) (q (w 0x35b43ce87d10076 0x27435e8ad90dde 0x1e5404680a50146 0x15843538729086a) (w 0x2a4433686d70796 0x21e201dc06b086e 0x4a42b685d314be 0x299417d83050076)))))) (q (q (q (q (q (w 0x2a441e58561085e 0xb84398862b086e 0xee21a879503e6 0x2b643778d6d0f39) (w 0x1f4404680a50d7a 0xe3401d84470f16 0x158436b8a910e62 0x10d43ca83cb05c2)) (q (w 0x7cc217843714ca 0x68413486ee8077 0x23435e8bc515b2 0x15d42ad8be9121a) (w 0xe1428c8c0a85c3 0x138a192c447088a 0x137c0e089031402 0x17dc11c852d00b2))) (q (q (w 0x10fc28c857f02aa 0x1ca42818385070e 0x18ac18283030d4e 0x14e4214423980d6) (w 0x110c39983e90a32 0xc9417d82391526 0x1854381866d0a86 0x19b454882e10bba)) (q (w 0x1e541e585610dae 0x10bc21b8a65086a 0x2a8a11cc03b03e6 0xb865f984011932) (w 0x31145d882151699 0x2e545a6432585fe 0xd6c223438785fe 0x10d43ca8387070a)))) (q (q (q (w 0x7cc217843714ca 0x10dc17082390076 0x301a1adc1f30472 0x311a1c3c2ff172a) (w 0x55452284af127a 0x2c241808623070e 0x110c222838505f6 0x10dc532861506b6)) (q (w 0x8e401d81f3085e 0x2345e28a6682ab 0x39c5f481a1121a 0x187430f863300b2) (w 0x2c241808b070c46 0xb84222435b80d6 0x299421a879506b6 0xec0f9842f086e))) (q (q (w 0xb860aa85750472 0x8e41e58c991575 0x187c3198bfa86b7 0x104051809d0086) (w 0x27643d806b17d2 0x155407581a90455 0x18742d6803d007e 0x274341867f0d26)) (q (w 0xfa41cb835b07fe 0x1e542238445070a 0x10bc21b8a65086a 0x15d411c803b03e6) (w 0x1ac17081550ab6 0x10a41db8538807b 0xc041c38629077a 0x150c170803d05f6))))) (q (q (q (q (w 0xf611c803b03e6 0x2f1431281a104d1 0x24340468a6715b2 0x187430d80e717d2) (w 0xc5428d403f8c46 0x2aac032809d91be 0x10d421b8845037a 0x8e40208841085e)) (q (w 0x17742ba855b007e 0x29940f9803b007a 0x10dc21a8795085e 0xf60208aba8077) (w 0x1a2448281ef06a9 0xfc2258684807f 0x17742d084bb184e 0x1904180838f088e))) (q (q (w 0xf402086910d06 0x10d43ca83cb07f6 0x10dc217803b14ca 0x1961c78446807f) (w 0x1a442b086410602 0x67c03d810a8147 0x29fc0fd804d033a 0x16642b785690466)) (q (w 0x28a026c06b0ada 0xfc2b685d30082 0x10d43ca8a650076 0x1ee1e58437085e) (w 0x1ccc0268a850ddd 0x1945498303060a 0x1ca435386d71522 0x1ec3938adf0c9a)))) (q (q (q (w 0x10dc53284350f2a 0x15b42e9803b085e 0x19431f407b807e 0x174c03d86731612) (w 0x10d43ca803f0ada 0xec217843714ca 0x28c03288c4807f 0x10dc2178a650076)) (q (w 0x1ee21a87950796 0x155c56c8b310d79 0x1cc402685710dde 0x1a9c36b8a9107f6) (w 0x2c2418183050e52 0x28c03d88c50602 0x10dc53287950796 0x10d4217803b007e))) (q (q (w 0x6f425982fc809b 0x10dc34883010d36 0x10043e4407b885e 0x28c03d869c8147) (w 0x1a6c2178691037a 0xf40208683086e 0xf2c2ee857507f6 0x27b421b8a650f2a)) (q (w 0x10d4217803b007e 0x194c556864c807b 0xfc4f6803d009a 0x10bc21b8a65086a) (w 0xbbc3c8403d8076 0x39c04a878b0f2a 0x1864311861d0c36 0xf4318862b014e)))))))) (q (q (q (q (q (q (w 0x10bc21b8a650076 0x195a01dc4350f2a 0xfe46f803d8976 0x84c03485f90051) (w 0x10e439e809f187e 0x1b8c21e86c90d5e 0x150c0f08c4507de 0x136035874b08c2)) (q (w 0x2c0c02885f918d1 0x1340d5869701ee 0x69c0f08c4507de 0x118436485430dc6) (w 0x253a026c43d0e96 0x63406e405180d6 0x1ee03e83a9198e 0xc40cd85530961))) (q (q (w 0x14bc030800d05a6 0x4a44c083d1021e 0x15b42e285690c1a 0x1ac1fb85990b36) (w 0x24c0a18890801b 0x7bc1b2406183ea 0x2fa43ef8268814f 0x704154805c81d7)) (q (w 0x142c286844319fa 0x15c42b687830ba6 0x42e094878b11ee 0xe22087c0af06f9) (w 0x1ac2aa412980d6 0x636035857c82ab 0x152a0cdc06b0a8d 0x1ac524419d80d6)))) (q (q (q (w 0x6a60358486833f 0x17a20d5c06b12e1 0x1ac5be41c180d6 0x166035805883e7) (w 0x2f720f8c06b03e1 0x1ac00541fb80d6 0x8e603582768017 0x2023c06b008d)) (q (w 0x1ac32c400180d6 0x9de035840284d3 0xb5204fc06b013d 0x66c2a7406b80d6) (w 0xb5628f873e85a7 0x3142170cad912f5 0x42460d42fd824a 0xc0e0928b588603))) (q (q (w 0x602182c4350855 0xbf41ac41818866 0x48621e812085fb 0x20fa18ac2730a61) (w 0x13bc1ec435989e2 0xd9628e85ce86b7 0x9021a7c34f1541 0x2b6413f424185aa)) (q (w 0xb5656c8a2c84ff 0xa920c1c7650305 0x51416d43878722 0x76e00881da85b7) (w 0x23a0f0c51d03c1 0x4410e408f8a3e 0x1eb408a81b6843b 0x294403890c822b))))) (q (q (q (q (w 0xe2e200885c8713 0xe3e3a181310d9d 0xe3c1c8c1791889 0x1a7421a8733088e) (w 0xe14217875d086e 0x82416d865d064a 0x10dc34e84350e86 0x11cc217875d0e66)) (q (w 0x197410d86fe8413 0x3112192c1450296 0x10bc3ae83250412 0x26c2104c4370d3a) (w 0x1d74399814b071e 0xe4421782090416 0xc9621a84370d3a 0x2fda1c7c38f088d))) (q (q (w 0x121443943978bf2 0x5141c782fb098e 0xc9437f83970cba 0x1ccc21b869d0e86) (w 0x82410587770eba 0xe44367842f086a 0x197466086fe8413 0x1a740a2814b0abe)) (q (w 0x66c0c6420b8eba 0x1f9400e82dc864b 0x1084080863d07ba 0xea43ae855f0292) (w 0xac418288cb073a 0x197434e8721065e 0x2e02158c07501da 0x157c0a4863d003a)))) (q (q (q (w 0x22ea16ec69d0eba 0xa2c16e83058752 0x200c39087e50f56 0xcbe03a80ed0cba) (w 0x1f409183c70621 0x18f437f8035021a 0x1d742af81490296 0x232c1be828b0752)) (q (w 0x1a74390832f0666 0x1d4076865d1006 0xc1432e40758562 0x2492086c43101da) (w 0x13c3f280230622 0x19740a586ff05ba 0x52431e8035028a 0xb8c2af869d0eba))) (q (q (w 0x52431e803500a6 0x4342af869d0eba 0x436660855e809f 0x43421884930b61) (w 0x82a086c04f0e42 0x171c3ae420b8862 0x43437f88970296 0x3b432e839d0d3a)) (q (w 0x436390804f0416 0xabc663833906f5 0x102c25c84190576 0x19f43ae84530b62) (w 0x43431e813b0292 0x82c076865d073a 0x1a743908075009e 0x81c3db83da809f)))))) (q (q (q (q (q (w 0x25ca03ac8250a46 0x4141e640ed83ee 0x41621482150a2a 0x2a4204ec48d0139) (w 0x21dc086c8550976 0x1024530413b8b2e 0x4ee09d8be08293 0x195a158cad90de1)) (q (w 0x193216ec63702b6 0x882182c73103f2 0x195c13088b502e6 0x63c11043118976) (w 0x63e13088b5098e 0x301a197c45f10d9 0x12ec16e8173116a 0x32c21e8b0f0c56))) (q (q (w 0x44063415b82b6 0x4b4099806f03b6 0x1bb40bd84070fce 0x2d3216ec8b517c2) (w 0x5745f0833382e6 0xb760ae82dd0bce 0x984099821d17ed 0x199c33b803915b2)) (q (w 0x32c25d82dd0cd6 0xe60ad815d02a2 0x22d40c38b510441 0xe43778ad904c2) (w 0x2ba201cc15d0196 0xbf4420825f02e6 0x32c21e8039114a 0x22d45a14039828a)))) (q (q (q (w 0x54625d865702e6 0x56e01c85f90c9a 0x9840ad811716ad 0x5ec5c78608822f) (w 0x1eb465284bb0c6e 0xc6c510415b8ef2 0x61e22d845f17b2 0x45c01c815b0329)) (q (w 0x1ea4455415b887a 0x1de414887ac843b 0x6540ad815f17c2 0x45e01c843d022e) (w 0x150422f87870515 0x150c00a80090366 0x5cc5a6892702f6 0x1c20adc6ed110a))) (q (q (w 0x2ac09a812d002a 0x444a4809e802b 0x1aec67286d5018e 0x2d340bc87e104e2) (w 0x5cc4ef80090e0e 0x17ac42585a71322 0x5ec0ca801508e6 0xe40ca815b02ae)) (q (w 0x22e2096c117087a 0xbe40c3415788be 0x4b4636415b814a 0x52c341412d82f6) (w 0x1fc530415f8da2 0x1a740a586fe80ff 0x14a416381aa830f 0x1f4430588f305ae))))) (q (q (q (q (w 0x8ac2c9858d0b96 0x2d3410a82eb09c2 0x200c06e8023034e 0xa1405783a30b92) (w 0x2f8c5828085067a 0x6ae1f7843d0f5a 0x1c438880c70a01 0xbac08d832d09de)) (q (w 0x6ac3ca815b19ea 0x1a140bc80f701a6 0x16940c38237046a 0x328c21e84bb18d2) (w 0x9f4116862f02be 0x2f8c58280850502 0x5cc27b8b3280e3 0xa04214891919ea))) (q (q (w 0x31b208dc28504fa 0x10f43d68b0519de 0x83427b8b4c8357 0x1c441a41b39232) (w 0xd7c63183e901ca 0xc9c27081d50392 0x2dc4004814101ba 0x9f41b2817b030e)) (q (w 0x6cc1758c65010a 0x1eb40af8b050746 0x5065a68be3087a 0xc9c1bf847b165d) (w 0x22106c3a3015e 0x21413e80db003a 0x83413e8b6f0746 0x1eb45828be30282)))) (w 0x31920a0c173087a 0x5cc4e242218976 0x1b6418581aa846f 0xd5c43d0f5a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,143617366974359995321851920390),(5,29233222134314316329594321042099601097795785900042),(6,6510962995287283709817432911880218),(8,127008559587443),(9,136904701288562),(10,127004264571027),(11,1008889883777048600),(12,8486502191785355919560),(13,15101321425),(15,936859233143586951),(16,7969898747490334834823),(19,9335047883686570516513),(20,1004408282235002969),(21,8523404687681718485192),(22,9298276029017134923869),(23,14362787926),(27,309520072913274905323253260317),(28,6509830169),(29,122610244616336),(30,126454038388760),(31,1121510666625736728),(35,2877845207782699122694),(38,569519823729318576528397443151),(39,9298127373940984610849),(40,2028456387322359838346022978994186),(42,1121518917392867442),(43,547228135911768698893206913160),(44,309515236545769524621889232925),(45,1013430327111680194),(46,2515308503280075556285756197109812),(48,37783174906860529969782809),(49,76171514154723368744009843),(50,12986944724889504055321),(51,1121523315171066008),(52,8486511197880870289497),(53,25577393817150391245278141298661327990851740188678),(54,1008923974476439630),(56,527420491004746709076470636577),(58,75567051186365409569185906),(60,139104932315166),(61,68010010214469245141696659),(63,9335061407129970827297),(68,94905288935630121780789279),(69,995394484165582994),(71,626464763342010796788405190689),(78,76171514154725019084783731),(79,2332729671694228801848462352334874),(81,309521584070576445756839034909),(83,55915217504139753480732694),(84,118477903405421912725274630),(86,69521499733057130297819167),(93,106664910119063),(95,8191327264458348617875),(96,136904768463029),(97,1135025314268897404),(99,1117019715275235442),(102,66195403752197569445617687),(105,12214255649),(106,123707273224246),(107,9298280536465590632563),(108,1121520014421336178),(111,1008928922748739680),(117,29318849468124207614500886),(118,7626953570371634206016490975977494),(130,623997043955417272257856348275),(131,8117549280515666976908),(133,1349350269887736214376938461898709597021224982),(134,126454441672731),(135,8191327264458147045523),(136,1022417178622476342),(137,8302025737250526142609),(138,8191219146726578593823),(139,9664471073),(141,1121523315171303577),(142,990878239617548315),(144,83569393803297),(147,1013431976647655581),(148,14942407690241203429452),(149,136904701386933),(150,1040437076837539873),(151,999917325447807000),(152,13023797680640209903647),(157,69520318889219989071855648),(159,12655403249813537955865),(160,571993285771872781410253938721),(164,139103322202293),(166,936855385389809809),(168,106113073274904),(169,11806749441829015871520),(170,1841990940500246534),(171,9224412483829634318450),(173,571996908047808095226448764959),(175,864777996383764513),(178,9224362949182877229083),(180,1139547609620824178),(181,103916064104563),(182,138551351279677),(191,864778000075456545),(192,1013432524591038578),(193,9187514500331140153544),(195,9298023791147810037793),(196,873791247113986193),(197,878307491057958945),(198,1747451636638908488),(199,1117007069750673560),(200,1400672816332406816),(201,299616249482075199291347124249),(202,1008911879848075288),(204,1414190210337841178),(205,1751918947952836614),(206,1769933346462318598),(207,15089702383366206349318),(210,1013428127752511641),(212,299613227610234533879222730786),(213,7822284265252522303521),(214,299616248522722925113596370976),(215,41875712444584986988392238206501191712),(216,100617462112370),(217,616563963000154915169715298449),(218,100617327632498),(219,864778000343892001),(220,1035949972367810657),(221,1130540410097557657),(222,10604134430),(224,14942425704640249831496),(225,114859759342597481028821024),(226,8265006123021551845409),(230,123709957996738),(233,2535600816705977789725482202652727),(235,66499000725603519577890950),(237,136904701632671),(238,36573843362474465589395478),(240,16980394202),(241,27506087995559712257204246),(243,1013431976781693085),(245,75567051172849114269892722),(248,14351814606019314769930),(249,15053106169082507141192),(253,14942272559708702466054),(257,67103352918906047936266273),(258,36574286205929972769947703),(260,138553432170620),(261,9298163434074621837345),(262,8523418197381021376659),(264,708176663915698818386422931478),(265,309519770017741720812610314319),(267,1040438177222074521),(268,8228229747156544340001),(269,16711688345),(270,67102467254494886347587648),(272,1008911880251301921),(279,76471716134457560919367712),(280,5111719396389733605999164221145153),(283,864784047791677473),(284,297135835857889432578000748568),(287,9187347830307059146785),(288,139103322202313),(290,1139533865859399713),(293,1040438177222074523),(294,123709487775768),(295,1818738),(296,12953493683),(298,123710024876200),(300,127008626868320),(302,16711622809),(305,127008694288498),(306,136904298979497),(307,517287690242628605853346771535619414253600),(308,14315123814493904920648),(309,136904701649119),(313,16980386015),(314,1121515068632694968),(315,517249969361716922252418954640481151582236),(317,34760233285631685872205855),(319,999899733261787200),(321,240186967199498103152007438358),(323,7084252366119679828001),(324,16980385906),(325,116561924391106),(327,15436283928),(331,12618009843415447429145),(334,1067481220295327938),(335,129756600746129),(336,117661167575174),(337,126457260597382),(338,1121520017173348546),(344,1499200),(345,1013428126678753425),(346,896308694488260742),(347,9150233632238566301727),(348,1008913531800895521),(350,75264635291046463315312792),(351,1008911880117485601),(352,299616249518986732075724759071),(354,3579064714900919287830),(356,309519768837001461512527880214),(357,76473745632143924931395778),(359,14832845003),(361,4237577169921693101025309759306218522854637574),(362,106114147655734),(365,436896997912600601),(367,1761394),(368,869298643206905910),(372,1008928926708514930),(373,9150593972440189042721),(374,623987670832162521972671242262),(378,170978017951770),(383,136903694557337),(384,119848848039963),(385,119857236664347),(386,1116976275706552375),(388,878307490923741217),(389,116562259886225),(390,75264118786712700204892274),(391,5071206585474897271905326614372374),(392,9150454355353779429400),(394,139103322177730),(399,119857237680279),(400,12470512453668838203410),(402,247613398103517339262421909510),(404,120410819158130),(407,76171551124778206379786354),(409,1892532),(410,120410684416114),(411,981902380739747986),(412,981901281160478835),(413,9150296712870456139806),(415,2072777),(419,136904298946754),(420,11807055684404653776928),(421,864778000343646241),(423,995415378645115026),(424,9298280536464919519347),(426,9187518997882044088472),(427,7708108006276379231926934898696224),(428,1139531664151781490),(429,136904365744242),(433,3579439765654531617179110517549393493321203744),(434,16980394186),(438,864778000343957537),(440,14564114486),(441,29319845736440270149992480),(444,127003793997848),(449,103367622207080622914215958),(451,1121520017173135517),(452,26297162157928485549760538),(453,309520072249075010235386822685),(456,16912932988),(462,977399330331181209),(466,8302030249098034733250),(472,8043600154838469697559),(473,1139547059730956440),(476,1013429227600052418),(479,1121520016837673154),(481,1013429226861772953),(482,1950121864529903671),(483,12953395353),(484,931005870987166365753912754266),(486,9187582042779671871669),(487,12765561280206010277919),(490,1099002568859426930),(496,9298276032865023705202),(497,9298280536465255104627),(499,9150296712869919252510),(515,873785749421645958),(520,1121515618656944322),(523,139102785208514),(525,123709823836354),(526,1884355),(528,995415927595483293),(531,626473226929705890196754145474),(532,1121515617918664857),(534,1121523865665347778),(544,1139532215182966941),(548,69521389057111138793341062),(549,2040001),(550,136905640812658),(551,436959781932318530379747368757458368913440),(552,2213875018817427685398),(558,23757373539),(559,15504007282),(560,15436898419),(562,31738066224962816346259490),(565,9187460452737296728210),(566,5050872178461140509467297585733746),(567,76171551124775457600741490),(568,828762948025704595),(570,126458467663951),(576,16644931767),(580,864778000074915873),(581,1621353597059530792),(589,36574286156377732552253472),(590,3357577669830521380886),(591,136355281420456),(594,9150593984536293736537),(604,1013431425616593053),(606,711652313672458273),(607,859166961513258265664530341919),(609,9187523510828862349426),(612,873791247114018969),(621,1126034061355532402),(622,136905574113505),(627,139104933027954),(629,139104664068210),(630,8043645194136902647841),(631,2056306),(636,1139548159443673269),(637,16980435113),(638,9335178537558418759795),(639,9150566931049000927325),(640,76170444067904165248188564),(642,127004196651038),(653,9298280537014675341427),(656,8302025741648572702865),(657,9224493548622994382962),(665,1013431974969450649),(666,1134992873239355453),(667,1139537714284806324),(669,614076294640027436117242904608),(671,76473782453564032280920245),(672,15503794321),(676,1139547608614191182),(678,1581209),(679,64475265903537215234865257122017591328),(680,1117015867252219962),(683,3449143),(684,3514655),(685,3547451),(686,139103791808700),(688,122601586933790),(689,3514649),(690,3547417),(691,123709756555417),(693,16644497528),(697,1121530462063755417),(698,3547423),(700,4021732510230617849890),(701,123709823377553),(704,12987052816778589241376),(705,9187523495984113295513),(707,8302034719158261915678),(709,3547447),(710,3383611),(711,3416379),(714,14020088512500852293692),(715,1884218),(720,3547457),(721,15234908294),(722,2072764),(724,1121523864993988761),(727,1135044009792184435),(729,3187027),(731,3383639),(733,284755528881373903497283764246),(734,3514711),(736,1121523314298642585),(737,86871217586206),(738,3383643),(740,7933018772341022417032),(741,3514715),(742,1908916),(744,15436234886),(753,122058072907911),(757,85771705958428),(758,65289669010057027776749704),(759,3416435),(760,193),(764,12953297049),(766,37783396497499936803749944),(767,309521583664748077784295014425),(768,287236849089221411937397956634),(772,80274013601808),(774,3416445),(775,3579060201952221806617),(776,1715985815358570584),(779,3383667),(790,963870386419859479),(791,66196068195332123476000915),(794,916113412467674390415538610231),(796,136904701657302),(850,623991603198879133623030046752),(852,1013431976714698841),(856,846825948315481241548315213846),(876,8265019652512937033761),(882,1013393482733314071),(888,12886401088),(908,477879613958434222971333853206),(919,16980361330),(923,119857371267099),(924,1666451723256750181),(925,14362796118),(934,15570853990),(940,9187514500331140169928),(944,309519770017737215563647942678),(945,6937198168602709920719459677266008),(947,136351522816120),(954,68010157901031067291451425),(956,1008911880117420065),(957,309512515282083774287235506198),(958,864776895596863519),(959,10551947470165694996502),(961,3449209),(965,29319698112917294823981078),(966,36574286124865180886564896),(969,3088695),(970,1753174),(973,16779149507),(977,86441553801713007995387935),(978,122058072596577),(979,1139540462795399282),(980,122056462246023),(982,1008911880251637793),(983,1396182409300860978),(987,116010826260627),(989,2629947),(990,176475643273266),(991,9150449851754554531870),(992,37783174906860530037088288),(993,37782510824073876493189151),(994,15100797078),(995,16980443344),(998,122060220391577),(999,136904768503992),(1000,3514721),(1001,2892097),(1004,37783211994006760236449824),(1005,106115490029721),(1006,2842939),(1007,2580767),(1008,119856566419546),(1009,37783211917454912755327005),(1010,138548264091772),(1011,105562915258432),(1012,123155101302880),(1013,9798991930),(1014,716158662817660986),(1016,69823657419017042332819571),(1018,3383607),(1019,36574286084320138514333728),(1021,176475374805014),(1022,3394610782212651966495),(1023,8043645194137707954209),(1026,3449175),(1032,100065357119542),(1033,11806461178467179749408),(1035,9150593984536427307062),(1038,9150593972441799458873),(1041,968379483269816384),(1042,1121515066753458290),(1044,122060220686486),(1045,1126024166220931186),(1047,76171514109684623221391475),(1048,120410952949907),(1049,3416411),(1051,1135044010932404326),(1052,12765664863547799822362),(1054,11437274089915626496022),(1056,15436333086),(1057,138548934615101),(1058,136904835317790),(1059,986406528176349318),(1060,15436791894),(1061,9798991950),(1063,864777999538044961),(1064,127008157278322),(1065,999917329071677587),(1069,1135030266030686301),(1070,37783211921949166198521888),(1074,846816880043695580120248672326),(1076,9298275992726473170974),(1079,8265127720761850642528),(1082,1116976274834137143),(1085,79170139275295),(1087,118208171581587),(1088,3121467),(1089,129757406134416),(1090,122058811105433),(1092,7084369466306188484638),(1096,309519768837001462063827255318),(1097,1139548160517701813),(1098,11585073225236054728730),(1099,9298023790048297885727),(1100,9297807598024261525520),(1101,1126021967331745946),(1102,1135043453391888462),(1103,1116998270905163831),(1106,1008911880251703329),(1111,13872496542762007986201),(1112,1044962121505898610),(1113,106115020071065),(1115,1135044561695432818),(1117,123709958062285),(1118,9150598492536249622680),(1119,9298172445126194438300),(1127,10551929440923711389721),(1129,12765583798204147130397),(1131,8265141262347326865504),(1132,1135031908989550671),(1135,16711999696),(1136,29319698144468883111936022),(1138,1017936124017287282),(1139,15201053931985523187737),(1140,15503736978),(1145,12765709902292852490266),(1146,29319845736440270149648410),(1147,16926990841650492131721238),(1148,12987052816778052313120),(1150,569519521498012310903213572211),(1151,16980541628),(1153,1121530462130856089),(1154,11806208973589243494429),(1156,1121523865061089449),(1159,1116998272918437945),(1160,29319845722914076561244186),(1162,136904701575337),(1163,1116998272918601785),(1164,136905574113496),(1165,137452041191538),(1166,137455329632370),(1167,12765561280205473407007),(1171,1679505),(1172,73752592536779443454320793),(1173,1121523313090666610),(1174,9298280537012527595635),(1175,1121515066619011186),(1176,122058072907929),(1177,137454793015371),(1178,824258247879999602),(1181,9150296712871999447073),(1183,309521584070553915114050027549),(1184,15100797082),(1185,118208171557014),(1189,708177872841365307330000511008),(1190,37782326473739374294351901),(1193,1013431975707648145),(1195,14020088509750865256508),(1196,981872140411412615),(1197,1711498158918238268),(1198,37783396492986989851140125),(1199,309521584070549423607439925273),(1200,27808651527870649867649046),(1201,1558296054712623130),(1202,63145348291007673556275872826944610333),(1204,1121524412534538294),(1205,12618117929806504124441),(1206,7932964729695451136033),(1211,10589367913558135283737),(1212,309521584107429388863228280864),(1214,15436316700),(1217,1704141),(1218,7084252366119679303711),(1219,16711999693),(1221,37783175050993312446734415),(1222,972895731106177177),(1224,14429708441),(1226,11806461196059701379097),(1227,123709756268701),(1229,127008761372873),(1230,8523395679932774555783),(1232,37783396492986988307562525),(1234,238048025960470),(1237,309521584070553912365539541018),(1239,846853145309220565352855535686),(1240,1585320401054588960),(1241,1794207),(1242,15168397517),(1244,1794263),(1247,1818843),(1248,37783211921949166131413024),(1249,299610809352780439751368302624),(1252,1585320401323024416),(1253,16980320457),(1261,616563959642325039907743432736),(1263,14698143901),(1264,1139548161054572749),(1266,1044962122311344342),(1270,1117015867252736089),(1271,11806479192865622130720),(1272,11806479192865622065184),(1274,3579060207452397232153),(1277,1121515068766740661),(1279,2072798),(1281,74051171000361621890990112),(1282,10670530583),(1285,1933393),(1286,616563959642325039907743424544),(1287,86441553675610017862246425),(1288,1932097572362125344),(1291,13023964301730452537376),(1294,1013410532143898771),(1297,1121523315305160857),(1298,12618090910408166268950),(1299,12618090910408166268998),(1300,309521584070535900715876286496),(1301,999899733261787283),(1304,9335174020214560358581),(1307,7969682573058819367047),(1312,1013428126947156118),(1313,1116992773347090489),(1315,37783396411922745173434393),(1320,15436529718),(1321,100067639099446),(1327,2072784),(1328,16980345013),(1331,100065222246431),(1333,571996609764109550677930729494),(1347,1396179110363332663),(1348,176475374805042),(1349,16644882552),(1350,999899733261762646),(1351,1126029664383090892),(1355,12080971834),(1356,98967322083358),(1357,105565197238336),(1359,36574286124867380446691360),(1362,9150589446846235230297),(1365,2072808),(1367,96718677800160054364004384),(1368,14429708423),(1374,12987052816778924843040),(1375,16711688361),(1379,7969898747490334834833),(1380,37783211921949165929889821),(1381,16712040679),(1382,16711811241),(1384,9298140884736309698590),(1386,127005673898014),(1388,1581239),(1389,14429708438),(1392,4464634531228745654297),(1393,8597218688323234226386),(1395,941344690761965702),(1397,9150566944792560541789),(1401,104576695600647841765384221),(1407,1008925627905581208),(1409,3579082731498452025370),(1416,122610177704104),(1421,12802603403636021887036),(1423,136905574113464),(1424,106664910299289),(1426,114852565094406981922807837),(1428,1121530462734844057),(1430,968375087236792473),(1432,1396182410777255961),(1433,15235186856),(1434,9150404784419448447030),(1436,9150548930945954291766),(1438,968375087236817043),(1439,11437499272096421175318),(1440,136904432885943),(1441,98967322034200),(1442,122601586999374),(1443,12080971854),(1444,981870484633411611),(1445,3039519),(1446,1474728),(1447,136902151184552),(1448,16711688377),(1456,2535585955985303265378411156332566),(1457,123157383282784),(1459,12618117929805699014681),(1460,7932928700348475007112),(1461,12618117929806302994457),(1462,11806208974138932191257),(1466,8486213926217247629345),(1468,136901614051406),(1473,87421711728787),(1475,1445718706264408119),(1476,34759015660898588008308768),(1477,1896078669001457719),(1479,87421711753363),(1483,1859792),(1487,9150449837458353037343),(1489,1860053170920022066),(1490,1445722005201936434),(1492,1139534415279677597),(1493,1121524414950457434),(1494,206716307021912),(1495,1008885487811289119),(1496,136904701575352),(1497,8043744286519219970071),(1498,15571148995),(1499,1121521114201522329),(1500,936861432972189832),(1508,9150296712868308394014),(1511,113643491624268673533354039),(1514,1139514620849135674),(1515,114362967892113),(1516,111829881506892948957519927),(1520,15436611648),(1523,1139535513248047272),(1526,9150593986187843231944),(1532,873799495062012057),(1536,1116976276981882958),(1537,119858848399450),(1538,1116976276981882938),(1542,64684320575458384909893778),(1543,240186966904300631986192728086),(1546,284753715345052498618726211606),(1547,1135026961186545691),(1553,963853889651286074),(1557,74961702850856957110714520),(1558,1117010365533331514),(1559,981870489063104570),(1568,126453501706271),(1569,15436873824),(1570,16913318012),(1575,9298167937122211668057),(1577,9150233644879191466009),(1578,1035907085978165279),(1579,8486484127351483146333),(1582,139101644275900),(1583,1135026959375114318),(1585,64987511238522682488291475),(1586,1008911880251097121),(1588,8486367051903113371681),(1589,122060287959235),(1590,7084261373318934568993),(1592,15436824666),(1596,11437814554856864014358),(1599,13909362977973501091862),(1600,702645114417717281),(1601,684613669787197518),(1602,702645109116059681),(1604,67103352950441143818174599),(1608,139103389302988),(1609,34758831188952601950634006),(1611,1116998272919207993),(1613,309521584070549423609117614102),(1615,1810637),(1616,122060220391448),(1617,8043645194133748531233),(1620,249111617477254935836288426313509052342298),(1621,9150593970242776203321),(1624,571996609764109550677863374870),(1627,123709555400912),(1628,123158255698016),(1630,8265123235304366096417),(1633,14832836802),(1634,1008911880251736097),(1635,7969961800084342595720),(1636,75264192533143952200892568),(1637,7932973751190169231494),(1638,113643639274792352479641625),(1639,968379483672469568),(1643,1121508470421790873),(1644,12765664862997775466522),(1647,139098825097246),(1650,16711999683),(1651,7084369463005371957271),(1653,1139534415682797725),(1654,1396179110363324438),(1656,936832844864520327),(1662,12987070831177367224352),(1664,8117274542246364078220),(1667,299616551934913580619228512281),(1668,126456051654710),(1671,12654984380961251581974),(1672,284752808613717738307371589654),(1673,284752808613717738307371589657),(1674,16711999672),(1678,1540279456911450134),(1680,12617964804669589348383),(1681,9298167939323516395550),(1683,66498963705984343874896018),(1685,12282216478),(1687,12618009843414642122777),(1688,12282396750),(1691,36574286124867380379582496),(1692,15033884768),(1693,8080538682834816122944),(1694,127008560070836),(1696,4464575984432851640345),(1699,12953493657),(1700,8486322015906839584791),(1701,74961333740315296645193758),(1703,37783396492986988307603485),(1704,1013431425616298014),(1705,36574286205931623916429337),(1706,1121530462734835865),(1707,711637464963850270),(1708,864777998262837278),(1711,123709823844511),(1712,972877035583225992),(1720,1121523315909263513),(1723,15201053931985456078873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4600484ef1235 0x18d438585251135 0x33942d2871d0fca 0x8ac11280e5045a) (w 0x69c2c2858f0bde 0x29409a8688858f 0x69c16381e9011a 0x138429442c78012)) (q (w 0x10541f187e50e3a 0x10bc1f2802b07d2 0x3dc073870b0bd6 0x163c306822b01ca) (w 0x29425781e90b0a 0x150c00885c3095a 0x9c413c85a3058e 0x69c004826f04fa))) (q (q (w 0xd843f588110522 0x1e4c283427183be 0x2341c281e983d2 0x8aa13cc82918d6) (w 0xfbc07b85291102 0x1f843f485c3095e 0x10d42188439095a 0x1f9427082790a86)) (q (w 0x121467283650e3a 0x69c1388795176a 0x243f5826f0b46 0x8a43ee883884e3) (w 0x9c40bc86ba84f3 0x5e414842718012 0x9f62e8827184e2 0x16fc148c58b1661)))) (q (q (q (w 0x32c41468369058f 0xb76003827c85af 0x7842d284fb17cd 0x113a17ec6851082) (w 0x282c116868307d2 0x16941a4822f14c2 0xba466f86890966 0xbf434088410a6e)) (q (w 0xcb6259848085fb 0x10c421a807905fa 0x10e469542fd8872 0x261c2088918867b) (w 0x17e44e0868486cb 0x353c54f865f0676 0x1a0c1b2869b10d2 0x1a3c34481ef03aa))) (q (q (w 0xbf434e869115a2 0x10c421a82e90d02 0x984342437b8872 0x255c30a85a11026) (w 0x96c6ac438f8d36 0x21a41c74397845a 0x21143e7438f8d3a 0xdec3408397071e)) (q (w 0x21040b98a99067a 0x1a3c34882fd0d3a 0x10e421a82e90d12 0xa9c11c42fd8862) (w 0x1114221831905a2 0x1f44507891f079e 0x8ac2c985590b96 0x1ca407b86bd034e))))) (q (q (q (q (w 0x2c440bb8cca8473 0x1c0c3e784990472 0x34542cb80f71606 0x10e421a82e906c2) (w 0x8e628182fd0862 0x1c9425d8d150e95 0x2ec211cc4350472 0xa9e67289870822)) (q (w 0x1f0c26587fd18e1 0x2f842cb823510ba 0x11840f08c4516a2 0x754199433d83de) (w 0x8e419e8ce506ca 0x10c421c82e905fa 0x24c47b4239886a 0x311425d8c568667))) (q (q (w 0x5cc555833d98be 0x7541b2437b8932 0xcf2153c2a719ca 0xdec58882a714c2) (w 0x8e611c83e9086a 0x8e462182a704b1 0x32ac5c542398862 0xd7c11581d90b22)) (q (w 0xa2c1ba87e90102 0x128c4cd848302f6 0x3dc11c870f0982 0x1b740d382fd0e8a) (w 0x1b0c21c82e907d2 0x10d40b98b1102f2 0x23da040c4311886 0x2340578719113e)))) (q (q (q (w 0x8e417e832706fe 0x10e421a82e9034e 0xa2c23f88e90862 0x3dc3878081091e) (w 0x1b0c36e82fd0e8a 0x10c4621843502f2 0xa9e4938bae8103 0x194c1b2c1f90665)) (q (w 0x69c1538081073a 0x10e417486dd01ee 0x8e43ad870f05fa 0x10d40bc86c30e8a) (w 0x20621887271886 0x19cc11a85f90de9 0xa9e0d38d4f1356 0x1d740f0847d1555))) (q (q (w 0x69c1b28653054e 0xbf421c82e901ee 0x5e436184350e8a 0x1d6c04086dd0862) (w 0x2062188c430472 0x6ba153c1a706c9 0x19346008201065a 0xcb656c86ef0e62)) (q (w 0xd960b78b211699 0x2041748703065a 0x10e421a84310472 0x78419e8b02865b) (w 0x5e425d84610e96 0x10c404082e9065a 0x1d2a196c439086a 0x1cdc1bac4bb02f2)))))) (q (q (q (q (q (w 0x10d417e832d01ee 0xbc40c8432d8872 0x194455281f903ca 0x646360874f0762) (w 0xe641ca83fd0319 0x2244514885d03e2 0x8bc60b84e1046a 0x64445986f303ee)) (q (w 0x1340d381731806 0x1aac3a786c10976 0x1cdc079870b0e8e 0x204a1bdc0f71692) (w 0x1d421bfc8950f76 0xdfc11682350b4a 0x19c402c8750871f 0x1bcc3ed85f90486))) (q (q (w 0x69c6018191071e 0x1aac3a786c102e6 0x64625d804d0e8e 0x19f432e88b30dfd) (w 0xfa40b98b1114c2 0x23e40f88268871f 0x1acc3b487d10086 0x16243d741f187de)) (q (w 0x9a42d281f084d3 0x7dc1bf88f7045a 0x1340d382a7071e 0x2c0c1f883ef0976) (w 0x8e4196837b0322 0x10c421c82e905fa 0x294a134c081086a 0xe3e367817314c2)))) (q (q (q (w 0xe3c1348aeb1a79 0x64458183e907de 0xcb41bd84bb009a 0xba417e82390102) (w 0x64621c84350862 0x69c48b82f5150d 0xe6419242698d7a 0x111416880310632)) (q (w 0x1f4448f88d30886 0x8aa018c3f10b96 0x19b2115c1a70b26 0x26c11580310bf2) (w 0x193413487190142 0x1a9c39886bd054e 0xdec0c88b450e52 0x10d41748361065a))) (q (q (w 0x8e417e84310872 0x26e36b80318102 0x1b9c6028d070c89 0x8ae3e889c88323) (w 0x180c12b84650a11 0x8f4168c22b0b3e 0x2a7c374839910ba 0x22cc368890f045e)) (q (w 0x1b5435084bb0322 0x64635a81bf0dce 0x138460b8bd511fd 0x1b6c581819109be) (w 0x298437441918dce 0xc0a0dfc3e907de 0x5e40df8b030322 0x1b6c2cb81731622))))) (q (q (q (q (w 0x10e421a82e90136 0x20411c82fd0862 0x110429f40318062 0x3dc3734081848e) (w 0x1bcc07b86d08137 0x1140ce80a88323 0x324a021c0430efe 0x8b436e81ef01ee)) (q (w 0x34c049825f04c2 0x1a44452865315b2 0x24e1e38cb8808b 0x2d8c1ce81d101b9) (w 0x249c0b9807d015e 0x1c3c621817b0fd2 0x11404987ad198a 0x10d43a2803105d2))) (q (q (w 0x256a054c4310872 0x8341758a8f09c2 0x2d34145820b020a 0x150449381730b4a) (w 0x16340bd860b0fd2 0x1c3c2a188951886 0xba402280930f5a 0x10d43a280f70062)) (q (w 0x2a421884390d22 0x8d42d2875c820b 0x24c37a80a9020a 0xba40188745008a) (w 0x1b742188439086a 0x10c469c40458862 0x11621880450d86 0x24e63681711699)))) (q (q (q (w 0x2a605b801d1ac1 0xd427c839d01b9 0xfa41f78107009e 0x1eb421a8ca30a86) (w 0x208c3768cc50106 0x10c4018804504be 0x24a414541058872 0xe7406e8ac703aa)) (q (w 0x47c01a817180e6 0x1eb421a81071a4e 0x208c3768cc50106 0x10e4218803104be) (w 0x1c464f828a833b 0x1104175820b1356 0x3745638c6d042a 0x20c3d68c650152))) (q (q (w 0x208c65180f7198a 0x1bb459080d3034e 0x97c0af843505d2 0x67408284390862) (w 0x330c01880450296 0x97c0a586ed033a 0x1122038c031008a 0x170c19380af0282)) (q (w 0x330c64f80a9084a 0x1c434487ad048a 0x10c4018804504be 0x41621a82cf0872) (w 0x47c01a80af02e1 0x1a2408281071a4e 0x331421a808300e2 0xc4218825f0f5a))))))) (q (q (q (q (q (q (w 0x8c2e440718872 0x1eb46628035169a 0x11412f80710126 0x41621c84310062) (w 0x15c011c0231699 0x41c3d6807d015e 0x24c0038435020a 0x11412f8cc500e2)) (q (w 0x15e21884390062 0x185407b87bf0789 0xfbc0d385951356 0x82c0af80d305d6) (w 0x7641238b2d0ae6 0x3314651822d0396 0xba402280570a9a 0x10c421c8031086a))) (q (q (w 0x24c0118b6880e3 0x15343d68cc500e2 0x10e40188431008a 0x74411b8b4c8047) (w 0x10e402b854d0046 0x1932011c0450062 0x11411f81450622 0x10e401188a515b2)) (q (w 0x190202bc4310062 0x11401180570072 0x136a011c4390062 0x235a018c1d50392) (w 0x9f2022c87f0046 0xb7202bc87f1562 0x79c20d4071800a 0x314c34d40938046)))) (q (q (q (w 0xeb405b8020820b 0x2d3414d85ec8043 0x41e00280350516 0x8c67884570f59) (w 0x12e20a0cab10be2 0x22940bf8459003e 0x2ac400285f10282 0x17c40118202803f)) (q (w 0x46401041419562 0x8600284590972 0x38406d8085020d 0x843d6801d0152) (w 0x17c400f8141016e 0x115c662401f9562 0x2ac42f88023003e 0x866348756803f))) (q (q (w 0x2ee2054c15f0db9 0xe7466287ad003a 0x2ac400285f10752 0xacc0bf401f803e) (w 0x7c45280e186da 0x7e55880050be2 0x6dc1d484b908a5 0x17c4011817f0f5a)) (q (w 0x7c15d8ab1000a 0x2294159836c820f 0x142f88107003a 0x17c407041079562) (w 0x3222070cab1000a 0x114c20584b9069e 0x140018023010a 0x3841d480b701b6))))) (q (q (q (q (w 0x22c2294119820e 0xea46b080db0232 0xc01180e1016e 0x2141854003820e) (w 0x229408380b701b6 0x1eb400f8005198a 0x21655880030be2 0x214045c3a30615)) (q (w 0x7c00188a50f5a 0xe2f880051562 0x8c198810107bd 0x17c46628003038a) (w 0xa6418582c2803f 0x22940128c43091e 0x1b640d585f10f5a 0x104c1ce840f0be2))) (q (q (w 0x7c45286d90842 0x2b1a042c5f1198a 0x2bc03e8421073a 0x104c0428007016f) (w 0x1eb466288a5003e 0x23c027401f8be2 0x8c05783310202 0x13e2f88cc5114a)) (q (w 0x712042c1870eb9 0x13e2f88003009e 0x1402047c413016d 0x318c047811f0396) (w 0xc0e2807d0662 0x17c43d68cc5114a 0x712047c52704de 0x7c027808f0202)))) (q (q (q (w 0x7e00185f1198a 0x50c12683a9024d 0x17c401187e70b86 0x170a027c01f0006) (w 0xc2f8804f130a 0x1c2f88774809f 0x114c1d4817e811f 0x1c047840b0566)) (q (w 0x17c4011801f009e 0x8c45d805a803f 0x1f9a027c5f10612 0xe7c1d285211902) (w 0xc244188003009e 0x17c44a180b5132e 0x17ac0a78ca0809f 0x8c02780ff1a76))) (q (q (w 0x13e41880030be2 0x1fa43f3815d025d 0x20c400185f10046 0x21ba02dc01f009e) (w 0x13c02d80ff050e 0xc2f8801f1062 0x8c3e682be803f 0x333a022c0450be2)) (q (w 0x2b6c2f880b50242 0x2f413e4045808a 0x11602287c50006 0x1a0a027c8970d39) (w 0x2b9a02dc665027a 0xc0578cc700f6 0x51c3f3408f8752 0xc04785c30c12)))))) (q (q (q (q (q (w 0x114189817f036e 0x340419c408f8be2 0x2d614282e305ce 0x2d414580bf0389) (w 0x229466280030046 0x1cc0e240b58be2 0x9b400f82df016a 0x11404782af0006)) (q (w 0xdf2039c36f0be2 0x8c05c80730116 0x17c404787ad114a 0x2292039c26d008a) (w 0x9b4045c7ad0116 0x348c2ca40b58be2 0x185c2ad860b0112 0x69c27084d10bea))) (q (q (w 0x8c1be82df062e 0x163c04440b7846a 0x2cfc09685850d22 0x55a05cc1f7034e) (w 0x2bc1bb80b909de 0x2a445280b7011a 0x214069801f197a 0xa2a00fc5f1008a)) (q (w 0xbac56582e50366 0xa8c03980b5003e 0x1eb413682af0006 0x23c2f888a5198a) (w 0x8c4ff401f808a 0x22a00fc01f00e7 0x22e2f88045011e 0x11404780030389)))) (q (q (q (w 0x2bc1c040b58be2 0x8c00f808b016a 0x11404782b9114a 0xc2c3d6401f8be2) (w 0x1142f8808f0572 0x2d62f88be08117 0x8c05a88530259 0x1142f888a50dea)) (q (w 0x7e047801f0116 0x24ec37e408b996e 0x2de5eb83b8811f 0x3194010c4bb0041) (w 0xd400f80528173 0x8c42980070516 0x14c1d68ac680a7 0x331a029c07d015e))) (q (q (w 0xea403d8a41056a 0xc2f880530f5a 0x2bc4b680af008a 0x714029c0450be2) (w 0x17c4022808b0006 0x1ec1d481c480f7 0x11400185f100a6 0x5fc05b808a8007)) (q (w 0xc452818b06da 0xe2f88045003e 0xbec00fc7d100c9 0x4c41788064808b) (w 0x1ee1638b6680a7 0x5140fa88910dad 0x1c8c04a842f0e4e 0x6c263408b8046))))) (q (q (q (q (w 0x144427b851a815f 0x2f625d8068816f 0x2d3205fc0230f29 0x36e0b98bb103aa) (w 0x1b425d80691232 0x1a601189ed070a 0xe4c467809b0e9d 0x1ac204dc0230f2a)) (q (w 0x201418d81e305e6 0x2542b8874f0e62 0x30b4217809b0726 0x10cc011879507ce) (w 0x5e432b409b80d2 0x3fe32680e18976 0xbcc1c4409b8136 0x1cc418d80f703c6))) (q (q (w 0x2d2c31a41078e9e 0xe4c328865d0f46 0x26c59c862d020e 0x10bc616879507ce) (w 0x8c034843304e6 0x466011873a8137 0x1be42cb82350939 0x9cc25d883702f2)) (q (w 0x1142090c09515b2 0x1ccc36b86ef046a 0x10cc13981210e6e 0x48604a8ad9085e) (w 0x4843928bb108e9 0x9cc21780b7040e 0x6c5668b108243 0x952090c121085e)))) (q (q (q (w 0x9cc42280b71212 0x1a41c281210866 0x165a090c0bf0136 0x3362093c0f7091a) (w 0xe242b782f31066 0x2eac18d8127119e 0x9ea093c4bb12d2 0x69c396838908f2)) (q (w 0x1b5c35e848d0636 0x10cc09387370e4a 0x2d32093c0af085e 0x211405b812d959a) (w 0x6c2198127025f 0x9cc04d80bf0242 0x1932090c38500d2 0x6c04d8121007e))) (q (q (w 0x150425c403f80d2 0x1c7408281390cf6 0x26e1c983e71516 0x20ba082c3e317c1) (w 0x50c0828abf169e 0x10cc139809b025e 0xfc22c80230f2a 0x26e03483850036)) (q (w 0x2b6425c854102fd 0xb044ae80d30c7e 0xc6c320864b07d2 0x195c1f1865b185a) (w 0x194432e864d0976 0xfc3ca84590136 0x6c21783850046 0xfe034843304e6)))))))) (q (q (q (q (q (q (q (w 0x212204dc2631515 0x2e5c1ad410584c6 0xe4c04d8265169a 0x8c21781050036) (w 0x12ec1318656820b 0x1a421781050c9a 0x8c21d403f807e 0x4160088a8a80d3)) (q (w 0x16fc04a85750421 0x1d6c08287630d36 0xfc08c8ad90046 0x15d42b2800a8243) (w 0x177407981278b42 0x28a209cc0650f16 0x291c6224141846a 0x2f840f08145867a))) (q (q (w 0x1a400884610b2e 0x16fa0abc12115b2 0x8041b380f5024e 0x1bd418d80950326) (w 0x1d4c3a280df0d22 0x2b6409081570d5a 0x1a6a090c03f0232 0xea093c73105b6)) (q (w 0x1d3420684150616 0x8b424284770a7a 0x16843c189950a1a 0x1e342ee85d709be) (w 0x297c17d806511c2 0x1b5a0abc2010a86 0x28a411a868305b6 0x80421b81570412)))) (q (q (q (w 0x34aa0abc437024e 0x48421b8157012a 0xac469c803f0232 0x15d43bf86e68233) (w 0x1a6c04c85bf0243 0x1d3c36681050ec6 0x8c08c802f007e 0x1fd417d8d76820b)) (q (w 0x64a0abcb3f0272 0x1320afc6f30322 0x7e40d7804d8976 0x442308a5103c2) (w 0x46401f810500d2 0x64c07b86dc820b 0x1d1406f86910eb6 0x8c08c802f020a))) (q (q (w 0x1a6c0298730820b 0x303c30741718d9a 0xb8433186b501ce 0x12ec364817304b6) (w 0x7e464b86bd0d02 0x10dc0b8862d03de 0x8c08c802f020a 0x55c36b40e7807e)) (q (w 0xb6c39486a70d7a 0x8c316802f007e 0x1ad402986d682af 0x16941218a52830f) (w 0x28c16a86628327 0x1b240b981930412 0x64e35e86b70976 0x3c032806b0885))))) (q (q (q (q (w 0x162407985630fa2 0x2cfc15387290d4e 0x61c0c980531a26 0x10dc0b8862d02ae) (w 0x8c08c802f020a 0x167a032c0e7007e 0x12cc1a484c5008a 0xabc09f8d2e808b)) (q (w 0x7c2c4406b851a 0x7e6898b3f05de 0x194340868b0d06 0x18b4017803f01ce) (w 0x4640118105086e 0x1b7417c8d1280cb 0x1d6c361872703f2 0xfc08c802f00ca))) (q (q (w 0x5cc65c40658046 0xe406f88a51886 0x285c67e406580ca 0x117c0b7849e81cf) (w 0x291a082c1e10966 0x46636b873318be 0x5e409fc1450b2d 0x1942b582b1020a)) (q (w 0x49e0938740820b 0xc841a083431a6d 0xda400781550b6a 0x16dc07980f112d6) (w 0xbec4bb8d77119e 0x1ca435386d70272 0x80405f809505b6 0x10dc15881bd024e)))) (q (q (q (w 0xfc01181050796 0x34e2082cd3900ca 0x41608282b102ba 0x782093c45f14d5) (w 0x1ddc545814588be 0xfc3a786e701ce 0x5560828a4300ca 0xb5a03dc28d00f5)) (q (w 0x1ad42cb809908be 0x4420abc023005e 0x11435e81e10976 0xb5a022c023005e) (w 0x46409f88d90132 0x55c07380450d9e 0x116011802f007e 0x117c658806b0541))) (q (q (w 0x12ec04c874b02f6 0xfc02287250d82 0x290c011802f00ca 0x96a022c155020a) (w 0x1ae12888e5065e 0x44622f81e11a7a 0x4662a186fd1516 0x4fe69789a50b7d)) (q (w 0x96c22f88e514a5 0x1af425d86c902e6 0x1940f781f9192e 0x7840354155820a) (w 0x1b240b9845f14a6 0x150c35b86bd0976 0x71c155805c80d7 0x110c67e8bad115e)))))) (q (q (q (q (q (w 0x174c2fd80cf01a2 0x23842df85b70aca 0x173202ec0991a5e 0x33e2d28aab0486) (w 0x794297822311e5 0x171430684af05e6 0x1754260872d0b16 0x121423b85dd0ba6)) (q (w 0x311419e85ff19fa 0xa340938be1019e 0xbc04c815700ba 0x4443a5405d8046) (w 0x17439286f30976 0x150c08c815500d6 0x1140828065007e 0x310c03d8126808b))) (q (q (w 0x7e4011802f0132 0xfc022875b0d86 0x1af2022c10500ca 0x6f4011802f05b6) (w 0x3504396405d886e 0x1ae0fc828d024e 0x14c03581f9027d 0xfc0de817100ba)) (q (w 0x10dc316802f00ca 0x1760828023008a 0x18c419485410515 0x26d45b18041018e) (w 0x1a44621845f02e6 0x10dc02e870f0e4e 0xe4020c065008a 0xc3c26f8ae0808b)))) (q (q (q (w 0x49c12c80c7062e 0x19401f85431886 0x7e4011802f0132 0x10406980450eb6) (w 0x2540904041820a 0x1d3c3b1869b0b7e 0x1760af8684808b 0x198a032c6f1192d)) (q (w 0x1b0434086cf12be 0x804032406b81aa 0x2894666875080cb 0x1b6a03dc5bf0c0a) (w 0x94c4a582351936 0x1ec2d0857500ba 0x2fc022827300ca 0xfc020842f0866))) (q (q (w 0x28a202ecad90046 0x1a743428bc91aae 0x1ac56c805d012a 0x9cc2178023008a) (w 0xfc02080bf0866 0x16dc68e873680bb 0x6f44bb88e7119e 0xfc5288ad917c2)) (q (w 0x10bc13184330036 0x1ac04a81bc80d7 0x10bc02e82631516 0x17602080bf0866) (w 0x1140fc829100f5 0x10cc139842f0046 0x10405f805d0132 0x2dac39b4045807e))))) (q (q (q (q (w 0x25dc47388cf0b6e 0x10cc00d803f037a 0x63c5f0406b885e 0x1141318a8b00d6) (w 0x10bc05f805d03be 0x63a022c0410036 0x10cc00d808f15b2 0x50c34e405d8082)) (q (w 0x19464d406b8dfe 0x2540bc869680cb 0x122425d806b00ca 0x10cc1398ad90432) (w 0x10421780230f2a 0x194035407b80ba 0x1e54139842f0432 0x8c03d862d00ba))) (q (q (w 0x1ec0c780410866 0x2dd202ec0410036 0x1962448be10976 0x11402e826315b2) (w 0x1ae020842f0866 0x1ac0c7843300c9 0x10bc022805d04c6 0x290a020c0410036)) (q (w 0x16dc2fd850b02f2 0x195c1318a2509c2 0x116328865b0976 0x114316804101c1) (w 0x1a4139865d0c9a 0x191c011864f007e 0x5e405640458082 0x17602080170046)))) (q (q (q (w 0xd9a032c1311361 0x1e0c2ab880501da 0x19402e864280d7 0x1904011864f007e) (w 0x10bc00b86530c9a 0x1160208647008a 0x193425d80110cad 0x78422f803c80bb)) (q (w 0x11402e864d086e 0x10407f407b8082 0x167c17d8a10811f 0x1912056c349098a) (w 0x325c03d865d01ce 0x194c00b8651011e 0x191c0228433086e 0x542022c041007e))) (q (q (w 0x10432680450082 0x2bfc3db846a8083 0x150c4128523040e 0xd52022c0410046) (w 0x60203dc0410046 0x8c033408f81aa 0x150c03a40678082 0x125426140758046)) (q (w 0x1d8437440cf8046 0x49403440d18db6 0x165c60a8c7081c3 0x1e5404a803f02f2) (w 0x272c2ae40ed8046 0x41646f804081ff 0x3b402a80751699 0x3d400540ed8082))))))) (q (q (q (q (q (q (w 0x15d42b281f5119e 0x1b4435086df0b42 0x289460a85bf0d6a 0x166400540f5812a) (w 0x1fd407985630ab2 0x69c59f88f70b12 0x1bcc36086db03ea 0x25407a86ab0e8e)) (q (w 0x68441e83708017 0xc5c01884db0a2a 0x150c2ab880506ce 0xc6020844d007e) (w 0x7d411a859d04a5 0x2f8462285970062 0x384139808f04c6 0x1e54076800b012a))) (q (q (w 0x1545a6803f0046 0x8c3ca80ed0016 0x1bba005c041007e 0xb2436e408b8116) (w 0x82404580530dea 0x30466480ff06e2 0x10bc020803f091a 0x8c3ca80950016)) (q (w 0x1ea029c17902ce 0x5e40b98ce5043e 0x11a029c04100a6 0xbec02489f5052a) (w 0xf9425384c51106 0x114407280f301e2 0x1cb43538543012a 0x26d42a48209046a)))) (q (q (q (w 0x310c16d870308c2 0x2f840118849085e 0xd341a9800b00a6 0x125c145804113f6) (w 0xb6c3818461136a 0x8c424842f1886 0x1f3c020800b00a6 0xb6c3818041040e)) (q (w 0x8c424842f1886 0x5bc5a3800b00a6 0x8242cb80610d7a 0x10423089b50a92) (w 0x10bc62182db0e06 0x14c5f080231092 0x4c02040498016 0x2d32029c0490027))) (q (q (w 0x14c03dc041019e 0xcd460640538092 0x150c29181b11682 0x2db2045c0410046) (w 0x22c35e80310b3a 0x254092804106b6 0x4e417d812c8117 0x22c69886bd03ea)) (q (w 0x1ca404a803f046a 0x1c0c0b482090d4e 0x21242178c4305b6 0xb6c36b80410046) (w 0x14c4248c4317c2 0x8c005842f0092 0x18b40fa801e8017 0x5e434886830d02))))) (q (q (q (q (w 0x211403c80b7085a 0x8c3468041007e 0x2b54008868b0d12 0x2c00886850022) (w 0x12ec4c5874a8093 0x4111854e80a7 0x11e401984d30336 0x20e414b8091012e)) (q (w 0xc6c5128a2706e6 0x14c35385610e5a 0x185c30681c30e72 0x17542d085b70b8a) (w 0x311422185dd0ba6 0x10dc06f81e1067a 0x21044248be10866 0x124230800b007e))) (q (q (w 0xce00980018046 0x5e4019821f00cd 0x1040de843700aa 0x11b2019c0010016) (w 0x113448e802313c2 0xaf2024ca310a86 0x8c02488ff03a2 0xdc2024c041089a)) (q (w 0x183401883570132 0x17742ea85d70b42 0x124622833d0886 0x1545a680450b2e) (w 0x2f8421984371886 0x8c01988411092 0x40058041007e 0x1040ed88a48003)))) (q (q (q (w 0x2114216400b8002 0x10cc139801b025e 0x104135800a8063 0x21040a18be08017) (w 0x2c01c8c430866 0x34436e40018002 0xce09580408017 0x6000844b0081)) (q (w 0x193c01f806506f1 0x193402e86410046 0x5cc5a140398002 0xe4329403f8002) (w 0x41478001032a 0x1934009803c8073 0xf401c807b0002 0xfa009c0010c9a))) (q (q (w 0x193401e80130066 0x6c08240138002 0x4c32684bb0cae 0x8c31c40018002) (w 0x45118bb1176e 0xd7c1eb80768027 0x404381d50392 0x204404380dd0656)) (q (w 0x15040bd89270516 0x1aec1b8800114ce 0x5cc162808d14a6 0x10ec36188170d7a) (w 0x8c0bc802f0022 0x154403286d68067 0x240eb862e8073 0x129401ec4210106)))))) (q (q (q (q (q (w 0x15040bd89270516 0x3ac33d8173056e 0xe141c6871d0dfa 0x294008843b0002) (w 0x5e40178039034e 0x11a01fc0330046 0x3cc12b85810096 0x16742eb800f01e2)) (q (w 0x245c0358d1111ee 0x29403286a70e62 0x1602007c1a7005e 0x1bf4377813105e2) (w 0xcc01c803f001e 0x3e0118179005e 0x8243fa85990691 0x207436e8891167e))) (q (q (w 0x294007875b0dea 0x10ec0bc802f0066 0xa0a007c0110046 0xaa019c78b02ca) (w 0x41da83bd0046 0x150c25b8892807f 0x3c01f80128083 0xfe4c38428801f)) (q (w 0xd2410440458026 0x11e03588910b3a 0x1261c684b30159 0x822025c0230d1a) (w 0x1a04025886912f2 0xe3434181790f7e 0x4434686850d36 0xed4015404b8046)))) (q (q (q (w 0x1a440258013077a 0x4011843b001e 0x3a44b0400f8022 0x12e5308a988057) (w 0x12ac4f2848503d1 0x1fc01e808509c2 0x40419583e5169a 0x249c21087e70516)) (q (w 0xe340b9854102f6 0x10ec00085430296 0x69c0118795014a 0x1eb4662817901a6) (w 0x4400780a90572 0x29ac1c2803c80bb 0xcac1f284ab169a 0x10843f4828b0202))) (q (q (w 0x15040bd89270542 0x29402e881d02e6 0x150c21d817901a6 0x331401187950002) (w 0x4417582b90f5a 0x114000403d801e 0xf4008800f0572 0x2341c68a6a807b)) (q (w 0x46c03b82eb0f7e 0x18bc1f2816b0956 0xa2c03e81010656 0x249c15084210b86) (w 0x5e42a080d302f6 0x8c3ca85430876 0x1a4415c87ad198a 0x4008803d001e))))) (q (q (q (q (w 0x461b28000801f 0x33b201ec17705ba 0x35241624045814a 0x3c54584bb071a) (w 0x294023405d824a 0x1cc435e8917071a 0x165c05f805d0dde 0x8c092843b007a)) (q (w 0x11e0078c43001e 0x160c28a84970799 0x16bc1e68b4680bb 0x152466b84290a2a) (w 0x19e000870316f2 0x10a45a6825d00b9 0x26d402ec00119ae 0x49421d8071008e))) (q (q (w 0x11e00784610046 0x1343988917035d 0x8c21d802903c2 0x310c0078461007a) (w 0x10dc420406b801e 0x11c007806b00ef 0x212c0298c4280d7 0x11c40e78903070a)) (q (w 0xe440b781ed1622 0x410781770166 0x784011843b0f2a 0x24cc1b9405388c2) (w 0x19c62f831b096a 0x7842a1804d0e4a 0x310c011879508c2 0x3c21d80530052)))) (q (q (q (w 0x11c03b806b0046 0x29460a4047801e 0x1ae1108c6880a7 0x8c444e892700cd) (w 0x2f84026872503c2 0x118408b806b086e 0x310c01e8047001e 0x1e8c374400f801e)) (q (w 0x198a023c7510d9e 0x13606a86c115e6 0x150449384b90225 0xf8c22c40678002) (w 0xbcc176406b8776 0x2942b8880506d6 0x1ccc0bc86cf008e 0xc6c007842f04e6))) (q (q (w 0x2940154047817e 0xae366867b09fe 0x172c02682f91a41 0x138426685f30b7a) (w 0xdaa026c31b0056 0x1de2f985bd05f2 0x30bc09480530cc5 0x20e2029c3f507ee)) (q (w 0x11742ef80531636 0x134181816d08c6 0x1b9a015c31b0056 0x1da026c0a5020e) (w 0x19c43d4053814a 0x13402986350daa 0x10bc139802b01aa 0x11cc05f831b001e))))))))) (q (q (q (q (q (q (q (q (w 0x4a023c179008e 0x3c00080470776 0x14d420c84588027 0x77429d829d070a) (w 0x245c44e8731098a 0x1af4242848d014a 0x4c38186ef015e 0xc6c00782730036)) (q (w 0x2c82009c179017e 0x40b78b1100e2 0x198a023c00f085e 0x25741bf804d81aa) (w 0x18040264053846a 0x85459484df0fc6 0x14c5458acd1622 0x11c2cb80f7046a))) (q (q (w 0xc6c0098c4517c2 0x9cc00d842f0002 0x1c92009c0bf001e 0x136007842f06ea) (w 0x1d3a03bc8910db5 0x1dc0f781f71ae2 0x1d2c02686c11766 0x1bcc39287510976)) (q (w 0x10bc00080230026 0x18f2009c00f04e6 0x1bfc390814700ce 0x1362198273009e) (w 0x10cc02d80670c45 0x16c2708600809f 0x16e5cf830302da 0x8d431d88990c01)))) (q (q (q (w 0x51c027806701ee 0x400d806b00b6 0x4c01e80d3009a 0x10bc1398433017e) (w 0x27a026c071001e 0x13435186d10322 0x11cc01e80d3017e 0x136007842f0026)) (q (w 0x1c0c42780670ef9 0x4c0078433009a 0x155c63c8b28809b 0x137c27085911516) (w 0x3dc11a8601112a 0x1346228be10b2e 0x29400782730002 0x2fc009803d01a6))) (q (q (w 0x12ec033874a809b 0x1c2c3ff84ed0e4a 0x10cc2178013009a 0x2abc3414013801e) (w 0x185c31a8682809b 0x11c340804d0b32 0x2fc347869d0d0a 0x10bc34480310d36)) (q (w 0x3c219801304e6 0x1a245908000808f 0x16f41c28864809b 0x3e407d845900a2) (w 0xfa41fa83f30be6 0x8d40e986350c02 0x11c02680d30d06 0x1a6c4348173169a))))) (q (q (q (q (w 0x1a3c345869d0062 0x1a4c344867f0d0a 0x10cc05f80131082 0x3c217801b04e6) (w 0x5f2007c0010a9a 0x113458f401392b2 0xc60078001042a 0x11e0fb87fb155d)) (q (w 0x246c4ac80150011 0x1a40bc8543001e 0x85c00040158002 0x150c00781791236) (w 0x24d200ac069002a 0x13600780010166 0x2a2c027c9c314a1 0x4c000405197c2))) (q (q (w 0x54034804d02ce 0x13ac12388fe8027 0xcf411a804e80b7 0x2f842cb8a8b188a) (w 0x13e02680230f2a 0x2c451b882b0615 0x127c004814d0946 0x40078543171e)) (q (w 0x5408b804e80cf 0x20c02d806700d2 0x3c48d81670026 0x13400080150a86) (w 0x13600a8c4300d2 0x216c0b6877900a1 0x5bc48d85a50312 0x3c2a18b4d0492)))) (q (q (q (w 0x5403487950002 0x54621804d0046 0x5bc48d84c8809f 0x1a40078543169a) (w 0x136026804f0002 0xf1c5a680011a8e 0x102026c001009a 0x449784291986)) (q (w 0x3c02684e7123a 0x13402a8b4d0a86 0x4741144041801e 0x156c2628c9f05ce) (w 0xcf411a84430bba 0x2f842cb8117188a 0x12d40098083053e 0x246c01483b50852))) (q (q (w 0x42a18075125e 0x54007804d00d2 0x13402a8b4d0082 0x86c00a8c43001e) (w 0x9c2009c001009a 0x3c063833502f6 0x1e9c14f40158026 0x2d3401880148053)) (q (w 0x12cc24f401582e6 0x42018c16f002a 0xc40078543116e 0xd642e68aaa8023) (w 0x4c007803b082a 0x29406686bc8063 0x3c25980288083 0x4448d80310026)))))) (q (q (q (q (q (w 0x1cc2014c543001e 0xb12018c6d7008e 0x8c3ca8a8b071a 0x2f8400982090062) (w 0x1e54007804114a2 0xa400880150046 0x10dc00781bd0026 0x5421b80b90026)) (q (w 0x4600a8c430026 0x3c00481b517f1 0x4107800102ee 0xca014c0710022) (w 0xb345f084b51416 0xe141de84290842 0x4403880010a86 0x1e540148041002a))) (q (q (w 0x4c01d800f0046 0x24bc17f8b4c8047 0x440118001001e 0x1c4493805c8047) (w 0x10dc05c80110046 0x3c0de80150026 0x546218013086e 0x4e2a680008023)) (q (w 0x10bc13140118022 0x260a00ac00f0022 0x9cc45b83c30036 0x4008800f0a86) (w 0xf5426f85fc8047 0x13145cb8485095e 0x8c11a8459098e 0x2f842cb8c4503ee)))) (q (q (q (w 0x23c139801b002a 0x10bc007809b007a 0x36458840158022 0x3c000801500aa) (w 0x60098011085e 0x93a007c8931665 0x8d444a40118002 0x4e37e86cd0eee)) (q (w 0x1b9400ac7210a65 0x8e159887a8037 0x1ffc0a185330ca1 0x4379870b024a) (w 0x1d6c0168b028053 0x167c0df822a805b 0xc627d8349152e 0x8ec11e839905a1))) (q (q (w 0x13841f7885d153e 0x1ad448780310dd2 0x1b7435086d10dce 0x2bac3b3403188e6) (w 0xce3ad8b0309f6 0x147458183e9001d 0xeb43f8400f8966 0x2ccc3ca86730102)) (q (w 0xa9c0ad82330ca6 0x1e6c00786c306fe 0x147425981e109f6 0x224a007c00101ee) (w 0x12cc27d8a9b07d2 0x3c37a8b030a3a 0x5e401880f70066 0x7c42c48a86801f))))) (q (q (q (q (w 0x1b3c0d381f711ee 0xce07b8b0307de 0x1b0c01dc23506fd 0xce07b80330eba) (w 0x1bfc01ec3ef1605 0xb401980418dea 0x5e401880f7001e 0x12fc17b83d2801f)) (q (w 0xc6c07b817901a6 0xc3ca80a905d6 0xc52007c125001e 0x147427e8031882e) (w 0x354c01187948067 0x436a85330c8a 0x1994617893e8047 0xcc37484e10046))) (q (q (w 0x1b5436886e70d6a 0xc2011c179001e 0x147425984fd0f36 0x14cc27f89628063) (w 0x1842c9865b0b96 0x1bf436687770026 0x11e00080f70e3a 0xc7430a85750085)) (q (w 0x198c0158053164a 0x7dc06a869f0d9e 0x198a015c0f70402 0x94c34f86cf001a) (w 0x3607b816d06fe 0xdfc47b82350035 0xac00680d5034e 0x36000804701ee)))) (q (q (q (w 0x353c32385330ccd 0x1bb435b86ff054e 0x3dc0188047001a 0x3c23981790046) (w 0xb04408400d8002 0x1c36a871d02f2 0x11540e683e9000a 0xc3ca81150626)) (q (w 0x4092800f001a 0x1b7401c8794800b 0x140bc86b505be 0x360028144800f) (w 0x3e361803d0d9d 0x1d7408582df189d 0xb7c3ca401b8ed2 0x1dec00d4023814a))) (q (q (w 0x1040fb80f70046 0x3dc006802d001e 0x98c0028179000e 0x1bc6b04007800a) (w 0xf8419b8173169a 0x361408851004a 0x37400e806f0191 0x20c2378bed01c6)) (q (w 0x22c42488b4d018e 0x229422f84ef001a 0x514131834b0006 0x14003811502f2) (w 0xd22002c001024a 0x1b04003c1f7170e 0x67c0f98276801b 0xab41a2860d0602))))))) (q (q (q (q (q (q (w 0x21742cd80a106fe 0x224411a849b0fee 0x343a884e1155e 0x1aac0bc86c103ee) (w 0x363a786db0e8e 0x3e09280291979 0x1bcc007800d0021 0x44ff4005800a)) (q (w 0x1af45578732801b 0x3e37786d70e62 0x49436b873704d1 0x1cbc00dc179000a) (w 0x8c3bd401d8002 0x1ccc0bc86bd122e 0x6c00286ef0dae 0x1844295401b803a))) (q (q (w 0x138411a84c5095e 0x1400d8724803b 0x3194299877c8037 0x409284890e06) (w 0x16002801b0047 0x26fa00dc0010a89 0x1600280258002 0x61424581c10bc9)) (q (w 0x28a442e849b0732 0x1ef44f8402989c2 0x2d8a015c235034e 0x204a016ca6109f6) (w 0x165a01cc1a70f7a 0x40dc4041800a 0x10c684800e8087 0x217430a81f70b42)))) (q (q (q (w 0x8d454584e10b2a 0x310a021c597188a 0xa2023c0010f4a 0x1d7c364802b03ee) (w 0x2e8a014c2350976 0x1af4015c599034e 0x310c0238029001e 0x142cb8c451516)) (q (w 0x14545400f801a 0x19dc29986568053 0xc400740478002 0x11a026c005188a) (w 0x92462e40478e2a 0xa3a027c2410292 0xfa422940518402 0x1440a0885d070a))) (q (q (w 0x146000823509c2 0x7600086a90039 0x8a2029c2350275 0x1562ad8125021a) (w 0x15e40b08163099d 0x14ac29682d9032e 0x14c02a85f50c2a 0x10411a84e1024a)) (q (w 0x7fc0fe8005009a 0x12ec38140538052 0x32c0848533008e 0x6a462040558002) (w 0xc4c0cc81610346 0x7408682270a12 0xfa416c858d0f06 0x1f641a285990b3a))))) (q (q (q (q (w 0x14c0a089ef10ba 0x10411a805100aa 0x14092802909c2 0x145f0804d001e) (w 0x11a4233852a801f 0x4007824e803b 0x52c0028c42801f 0x12ec0234029801e)) (q (w 0xa40a1813d0046 0x1972007c00f000a 0x2f8200ac001002a 0xc2a007c005001e) (w 0x14743e3842709e6 0x81c59e40298966 0x12d424b81ea8083 0x13627784c5098e))) (q (q (w 0x14603183ab07c5 0x419183a10031 0x14e1d585ae8033 0xa6672848d0051) (w 0x2ec4664821514a5 0x16e2468371122a 0x428b827515c5 0x19e641873080bb)) (q (w 0x133c3a884e10e9d 0x1ae1fb894c80d3 0x19c286847716cd 0x2a2c396864d060a) (w 0x1be000813280cf 0x4d203ac98d0f29 0xe3405140778002 0x69c5ec806880f3)))) (q (q (q (w 0x4198810e80d3 0x1f6000899c80f7 0x1da03dc07b0b85 0x1f403d4077811a) (w 0x7e0fc801e80f7 0x7a036c0bd00d9 0x19743bb87330132 0x1f60008380803f)) (q (w 0x4da03fc00108a5 0x41be40818002 0x21e00088bc810b 0x2a32045c00112a5) (w 0x43d4408f8002 0x26e00088be8123 0x30aa04fc0011455 0x42f140a18002))) (q (q (w 0x29600088fc8147 0x2212056c0010a65 0x449840af8002 0x2ce00082a48163) (w 0x73205bc0010b0d 0x40f340bd8002 0x31e0008386817f 0x452064c00104fd)) (q (w 0x410e40cd8002 0x60008cea819f 0x34637389650eed 0x2cc1a3809b1aa1) (w 0xc3ca409b818e 0x116c5ec845e81b3 0x17c4007884081bb 0x21740e980d881bf)))))) (q (q (q (q (q (w 0x1a7411a868f1a46 0x38e505858081c3 0x5e0ae80af002d 0x2aba074c00d1889) (w 0xbbc396402b8056 0x6342d989af08ee 0x39c1fe83f90552 0xe3455e8581179e)) (q (w 0x7401582df005e 0x16dc30687830fa2 0x16642cd859d0b3e 0x77c0748aaf046a) (w 0x310c05a859703ee 0x5e0388016803b 0x310c06f801d016a 0x9c1a5401d9516))) (q (q (w 0xeca000c00100fe 0x9e5d48093015a 0x9c230804f03c1 0x742f880710512) (w 0x2ac3f3402b81be 0xba027c091019e 0x1bb404980ad19ce 0x12ec598865680ff)) (q (w 0x19e0ef802f00ce 0x1e0c033841d0125 0x16642ce87f50b6e 0x19e02a8c45155e) (w 0x19c42180390021 0x7401580b50b2e 0x19e05f857a8057 0x5640a7862b0cda)))) (q (q (q (w 0x2ae25d80af0c9a 0x53c31b80670ced 0x2ac057865702b2 0x7406f802b016a) (w 0xdb200eca8b00e2 0xeec1df817f0116 0xeec0c5402b8002 0xcca000c02b0002)) (q (w 0x1f7c044402b83ea 0x182c13340678f46 0x164c2c687d10b32 0x308c04c800a8117) (w 0x1b740ef802f0c8a 0x12cc19f82ca8017 0xa2a055c071136a 0x6620885af0032))) (q (q (w 0x12ec140829f18a9 0x26d425985490596 0x155c02240bf80e2 0xbc11a82250b22) (w 0x31144da80710032 0x77c23081a7017e 0x17c42cb8be11082 0x22c0444019803a)) (q (w 0x2104638833d188a 0x165c0d380b51886 0x118400c81e1003a 0x2ba00cc5f10172) (w 0x2242022c01900e2 0x193205cc1f50132 0x2ac62280b9008a 0x165c2f88be108c2))))) (q (q (q (q (w 0x77c00e89b9005e 0x12ec0578656808b 0x2ac62280b9008a 0x1c4017859717c2) (w 0x740ef85f11372 0x892022c01908c2 0x311411a81a70116 0x310c5f08c71067a)) (q (w 0x17c402281e10b2e 0x2f82022c461003a 0x640228c43002e 0x78200bc0110be2) (w 0x7bc5c440198156 0x60c3ac830704ea 0x118400c83a700a6 0x19b4056864c808b))) (q (q (w 0x159a023c0470976 0x11a055c28f00e2 0x31c418d806b0cd6 0x2e414780550156) (w 0x311411a8045005e 0x2d42cb81a70032 0x118400b801d03be 0x116186804c8033)) (q (w 0xd1a00cc0190021 0x1074063404d80e2 0x69c18d806b12fa 0x7842cb8c4518e2) (w 0x6402680d908c2 0x5e008801d002e 0x38200ccd0f0705 0x250200ec69b10d2)))) (q (q (q (w 0x38a026c7c5063e 0xcea02ac02f0fa6 0x740a0838500f6 0x1a6c444800d0d3a) (w 0x76348868503be 0xe340a080490d39 0x12400e802e8093 0x1a140ef869b1112)) (q (w 0x914025401d8d22 0x12443482048093 0x7406c8237071a 0x77c34d88890d22) (w 0x107c27d804a803b 0x2abc11a87bc8093 0x69c34d80490d3a 0x197c5d289048093))) (q (q (w 0x1260d3869b0092 0x12f418985410141 0x2dc0db404b8006 0x74024804b015a) (w 0x1a6c44486830d0a 0x17c400b800503be 0xd240398054800b 0x1b6a00ec1df0966)) (q (w 0xbc69b83ef13be 0x243c37386dd00ae 0x1992024c5f103be 0x1384024816d0716) (w 0x1b44487801d0dd2 0x17c40ef86dd0dce 0xfa450188fe8093 0x2a6c0178a61048e)))))))) (q (q (q (q (q (w 0x12e0ef84fb00e6 0x162c59f804f19cd 0x13841c6850b0c0a 0x12c35286ff005e) (w 0x13c64b404b83be 0x12e37e81df0096 0x1a9437f8079005d 0x1bd40258667001a)) (q (w 0x17c400b81df0dfa 0x3242025c0050092 0x108c30b874501ba 0xb42cc802f082a) (w 0x77c1a48073003a 0x2445c787e4803b 0x7dc1c68141003e 0x2abc1b18140803f))) (q (q (w 0x15c017801f0eba 0x7dc0d381df003a 0x1c0b681ac803b 0x17c400b81f7003a) (w 0x1e02580050092 0x1ddc3e080af10e9 0x1240258007001a 0x92c0374007800a)) (q (w 0x7e05782be803b 0x5c2f88007003a 0x354c36d4007800a 0x19144cb802f09c2) (w 0x9c05680930dd2 0x1b9c003800503be 0xb60198006803b 0x28a41f483851abd)))) (q (q (q (w 0xb40b686e9127e 0x1b44487801d0cca 0x140ef85f10dce 0x326c379402d800e) (w 0x1bf403f86ff0c8e 0x26400c4049992e 0x224200ac0150ea2 0x6600a803b140a)) (q (w 0x643bb80b90cb5 0x325c4cb802f0092 0x77c01380ad0126 0x339c63f8ccc8033) (w 0x1bcc2b38c970c8e 0x1bfc3528d4f005e 0x5b401c81df0cce 0xb400c80170066))) (q (q (w 0xe62f88005000e 0x171430689b301a1 0x94c2cc859b0b1a 0x6433d80330466) (w 0x1c01680390dfa 0xba01dc5f1000a 0x1ac18b831b034a 0xec43a85670e9e)) (q (w 0x1bf433d80330eee 0xb40d380190072 0x1c00285f103be 0x740578c848033) (w 0x6400285f10da2 0x2b44cb8048803b 0x943794027804e 0x9c33386ff1a9e))))) (q (q (q (w 0x9e06c81df0dfa 0x5427086350791 0x7ea00ac1df192e 0x1cc43a785df0526) (w 0x54009816308ba 0x17bc2fd86b100d2 0x16143fa85bd0b1e 0x265c03b8b3f0b12)) (q (w 0x4e0ef80ad192e 0x15ec2a084050515 0xc640804d010e 0xc40138013015e) (w 0x6400180d9003a 0x5c2398005000e 0x1600880710be2 0x2ec448c81d51665))) (w 0x19432283851446 0x1b5c34180a905b6 0x1400b85f10dba 0xf)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9335174021312192692257),(1,1761313),(2,2031671),(3,8375830702647924965431),(5,5111721883152173857269069012983840),(6,253),(7,16644571167),(8,114),(11,1884215),(13,250),(15,8265015148913376854049),(16,8486511185786644848673),(17,105558351028255),(18,219),(20,139104932913297),(21,19647073935783407774810137),(23,14362787926),(27,309520072913274905323253260317),(30,4612122917624323768346),(31,1121523315372474521),(32,1121514516997644435),(33,5111781307900025190983828939218976),(34,9187514500331140038770),(35,1035951622372687896),(40,76171514154723369750642803),(41,1135044009725075571),(43,14429708445),(44,309515236545769524621889232925),(45,1121523313694654518),(46,9187514495383337795768),(48,37783174906860529969782809),(49,76171514154723368744009843),(50,29319698144468332349489183),(51,2535526531840143661293822783258655),(54,1035951073960067161),(55,1302682),(56,195),(58,972892978904506454),(62,118761685827734),(64,10671571094),(66,118761685926038),(68,94905288935630121780789279),(69,6389575557072351248608943141249056),(71,100615985512534),(77,9298280533164907806750),(78,76171514154725019084783731),(79,100615985537171),(81,12282224775),(82,69521278376613707965841523),(83,55915217504139753480732694),(87,13020422297),(88,12282224793),(89,136904298954946),(90,1884224),(93,106664910119063),(94,15101198530),(96,136904768463029),(97,1135025314268897404),(99,136904298741917),(100,100615985537088),(102,864777999537676319),(105,12214255649),(106,123707273224246),(107,9298280536465590632563),(109,136905641222360),(111,16644882590),(169,11806749441829015871520),(182,138551351279677),(193,9187514500331140153544),(200,981890276178255899),(202,1008911879848075288),(217,616563963000154915169715298449),(221,1130540410097557657),(240,16980394202),(265,309519770017741720812610314319),(316,34760011924705550203838490),(318,1196166),(325,116561924391106),(327,15436283928),(337,126457260597382),(351,1008911880117485601),(361,4237577169921693101025309759306218522854637574),(414,1135033564565086301),(421,864778000343646241),(424,9298280536464919519347),(440,14564114486),(497,9298280536465255104627),(515,873785749421645958),(520,1121515618656944322),(532,1121515617918664857),(534,1121523865665347778),(560,15436898419),(590,3357577669830521380886),(622,136905574113505),(642,127004196651038),(653,9298280537014675341427),(693,16644497528),(710,3383611),(715,1884218),(720,3547457),(724,1121523864993988761),(727,1135044009792184435),(733,284755528881373903497283764246),(736,1121523314298642585),(760,193),(774,3416445),(850,623991603198879133623030046752),(970,1753174),(982,1008911880251637793),(1012,123155101302880),(1014,716158662817660986),(1056,15436333086),(1059,986406528176349318),(1069,1135030266030686301),(1106,1008911880251703329),(1146,29319845736440270149648410),(1160,29319845722914076561244186),(1164,136905574113496),(1173,1121523313090666610),(1174,9298280537012527595635),(1198,37783396492986989851140125),(1214,15436316700),(1219,16711999693),(1224,14429708441),(1232,37783396492986988307562525),(1241,1794207),(1261,616563959642325039907743432736),(1286,616563959642325039907743424544),(1294,1013410532143898771),(1320,15436529718),(1348,176475374805042),(1380,37783211921949165929889821),(1381,16712040679),(1409,3579082731498452025370),(1434,9150404784419448447030),(1446,1474728),(1456,2535585955985303265378411156332566),(1473,87421711728787),(1496,136904701575352),(1520,15436611648),(1547,1135026961186545691),(1569,15436873824),(1570,16913318012),(1586,1008911880251097121),(1592,15436824666),(1600,702645114417717281),(1611,1116998272919207993),(1620,249111617477254935836288426313509052342298),(1634,1008911880251736097),(1650,16711999683),(1701,74961333740315296645193758),(1706,1121530462734835865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x4e0fa8a8904a5 0xa2c48c835d023d 0x14c67280510822 0x276c0b6822d130e) (w 0x35a00ac5f107de 0x39400a802f000e 0x1400b81df1606 0xfbc36b85f10da2)) (q (w 0x1b6c00686e90dba 0x5ec3f64007804a 0xfbc4ed816d002a 0x17c436886e90dba) (w 0x54057800a802b 0x9400686db000e 0x1e00b800519ca 0x1bcc37781910079))) (q (q (w 0x17c434286f50dfe 0x2740d9851a8017 0x197401f8015891a 0x305c581802b10b6) (w 0x1a743ae87330ea2 0x1c0d3801719ca 0x1400680250016 0xebc032802e8033)) (q (w 0x19c43288015070a 0x1aac392805900c2 0x77c3a3868f0e8a 0xfbc5064015834e) (w 0x16640a985a8803b 0x19c2c68653005e 0x74348808900c2 0x77c0058019002a)))) (q (q (q (w 0x5c2468025001a 0x2e00381a7000a 0x5606b84a11595 0x21200cc01b0d4a) (w 0x104200ec3510186 0x54672801d130e 0x14006800b0036 0x15c00a401d802e)) (q (w 0x9e00d8a0d10b6 0x69c4c880130ca5 0x740138015046a 0x1c005801b0032) (w 0x9400680170be2 0x12a400d4007800a 0x34003800301ae 0x1372001c005002e))) (q (q (w 0x3394001842d01b6 0x4400b8005091a 0x16344809a8007 0x292003c3130179) (w 0x5dc0628179108e 0x4e0018a508017 0x5650e80a30011 0x1fa200bc0b11901)) (q (w 0xafc04f80c902ba 0x17c405180b1032a 0x141200cc00301a6 0x37c00185f1001e) (w 0x3dc0468ca8801f 0x1e545b082350636 0x6ec6228c71067a 0x6c008800d004a))))) (q (q (q (q (w 0x2d42cb8c430026 0x31c401b8794803b 0x311401281bb09be 0x44006801b1aaa) (w 0x7405a80470026 0x8a200ec0cb001e 0x31c419e80f70116 0x346228025046a)) (q (w 0x3c05a85971886 0x17404680a6804f 0x31c4183807d01ee 0x9411a81830546) (w 0x5dc0068c450b5e 0xe9c2cb8013008a 0x9e05a8027001e 0x9411a849d18e1))) (q (q (w 0xa3c0068095188a 0x7401387950b2e 0x1ada00ec841016a 0x9e00185f102f2) (w 0xc2f8817900b5 0x7600e800f0057 0x8c06680070041 0x8e42085f1003a)) (q (w 0x48a000c0010009 0x10a40608083006a 0x17045d8892d00c6 0x17c44528cc5041e) (w 0x1234001801d01a6 0x1600780230052 0x14059842d07c5 0x8c007848d0052)))) (q (q (q (w 0x1eb40668000800b 0x5d45a640018be2 0x31c63280211256 0x34c00080050696) (w 0xc2f8800f003a 0x2f840218c428003 0x20408181e110b6 0x17c405d827d1706)) (q (w 0x4009817708c2 0x3e203806e800b 0x244200ec9b30001 0xe6c11983f101de) (w 0x1b3436086430cc6 0x3c0bc86b50d86 0x400180af02f6 0x16002801d004e))) (q (q (w 0x3e2f8802717c1 0x4001801501a9 0x1d464b4005800a 0x257456483170636) (w 0x14743678b3507ee 0xdc436086630036 0x3c00185f10d6a 0xc6c6a58794802b)) (q (w 0x26844ae8ac90342 0x78462284e107ee 0x11842cb8c7112fa 0x54092800f02f2) (w 0x1601280050002 0xc002856b0d99 0x28c04f8008800b 0x26000800301a6)))))) (q (q (q (w 0x2400085f1003d 0x540038016802b 0x34c0008009001e 0x23a001c003000a) (w 0x4c1b0800b01fa 0x1600080030056 0x25c2d0860d05a5 0x1a9c394805f01f6)) (q (w 0x23d42dd85dd0baa 0x1b418d84430426 0x8d414780050f2a 0xcf46228c710162) (w 0x165c009800d1366 0x640158c43001e 0x160018001018e 0x2d32003c02b0025))) (q (w 0x1c0b7800b0082 0x9e2004c0030002 0x311463883f701de 0x165c119800d1366) (w 0x4002800f12fa 0x1c0bc80090f2a 0x3880110006 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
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
  have u86 := (R u117 (R u87 (R u85 Z1053 85) 87) 117)
  have u93 := (R u117 (R u87 (R u85 Z1064 85) 87) 117)
  have u69 := (R u117 (R u87 (R u85 Z1065 85) 87) 117)
  have good : Claims4 f s2400052 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1413,Z2345,Z3861⟩,⟨Z495,(R u98 Z1736 98),(R u83 Z2636 83),Z3964⟩,⟨Z651,Z2020,Z3017,(R Z4079 u103 103)⟩,⟨(R u18 Z981 18),(R Z2221 u123 123),Z3559,(R u18 Z981 18)⟩⟩,⟨⟨Z176,Z1444,Z2374,Z3901⟩,⟨Z529,(R Z1794 u103 103),(R u117 Z2731 117),(R Z3985 u93 93)⟩,⟨(R Z721 u80 80),Z2089,(R u127 (R u117 Z3161 117) 127),Z4102⟩,⟨Z1235,Z2252,Z3619,Z1235⟩⟩,⟨⟨(R u7 Z309 7),Z1538,(R (R Z2456 u47 47) u64 64),Z3919⟩,⟨Z555,(R u98 Z1841 98),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z4040⟩,⟨Z782,(R u34 Z2122 34),(R Z3229 u128 128),Z4122⟩,⟨(R u18 Z1297 18),Z2271,Z3726,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R Z2538 u81 81),Z3941⟩,⟨(R Z616 u80 80),(R u98 Z1938 98),Z2966,(R Z4058 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2170,Z3424,Z4142⟩,⟨Z1344,Z2325,Z3774,Z1344⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z1425,Z2358,Z3868⟩,⟨Z504,(R u98 Z1742 98),Z2656,Z3968⟩,⟨Z671,Z2052,(R (R Z3093 u59 59) u64 64),Z4083⟩,⟨(R u83 (R u82 Z999 82) 83),Z2226,Z3578,(R u83 (R u82 Z999 82) 83)⟩⟩,⟨⟨Z187,(R (R (R Z1471 u21 21) u31 31) u61 61),Z2378,Z3905⟩,⟨Z536,(R u34 Z1811 34),(R u117 (R u85 Z2744 85) 117),Z3995⟩,⟨(R (R Z747 u31 31) u47 47),Z2096,(R (R Z3198 u61 61) u64 64),(R Z4106 u103 103)⟩,⟨Z1254,Z2256,Z3635,Z1254⟩⟩,⟨⟨Z353,(R (R Z1547 u86 86) u93 93),Z2462,Z3926⟩,⟨Z564,Z1867,Z2912,Z4044⟩,⟨Z786,(R u34 Z2135 34),Z3318,Z4126⟩,⟨(R u82 Z1316 82),Z2275,Z3737,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z441 65),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3947⟩,⟨Z622,(R u98 Z1948 98),Z2994,(R Z4064 u93 93)⟩,⟨(R u82 Z909 82),(R (R Z2195 u47 47) u59 59),Z3452,Z4151⟩,⟨(R (R (R Z1367 u19 19) u31 31) u59 59),Z2329,Z3816,(R (R (R Z1367 u19 19) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1432,Z2363,Z3876⟩,⟨Z516,Z1763,(R u120 Z2680 120),Z3972⟩,⟨Z702,(R u120 Z2056 120),(R (R Z3118 u123 123) u128 128),Z4090⟩,⟨(R u82 Z1012 82),Z2231,Z3593,(R u82 Z1012 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1502,(R u127 Z2414 127),Z3909⟩,⟨Z543,(R u98 Z1827 98),(R (R Z2776 u53 53) u56 56),Z4011⟩,⟨(R (R Z773 u80 80) u95 95),Z2103,Z3212,(R Z4112 u103 103)⟩,⟨Z1265,Z2261,Z3670,Z1265⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R (R Z1628 u31 31) u64 64),(R Z2482 u128 128),Z3930⟩,⟨Z590,(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),(R Z4050 u93 93)⟩,⟨Z790,(R u98 Z2151 98),Z3324,Z4132⟩,⟨(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3756,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2587 82) 98),Z3951⟩,⟨Z630,(R u55 (R u7 Z1968 7) 55),Z3001,Z4068⟩,⟨(R u87 (R u83 Z949 83) 87),Z2200,Z3463,Z4157⟩,⟨Z1395,Z2333,Z3837,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1438,Z2368,Z3895⟩,⟨Z522,Z1780,(R u120 Z2691 120),Z3978⟩,⟨Z715,Z2070,(R Z3123 u128 128),Z4098⟩,⟨(R u18 Z1094 18),Z2240,Z3614,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z1510,(R u127 Z2427 127),Z3915⟩,⟨Z548,(R u98 Z1837 98),(R u120 Z2793 120),Z4036⟩,⟨Z778,Z2115,(R Z3224 u128 128),Z4116⟩,⟨(R (R Z1283 u81 81) u93 93),Z2267,Z3718,(R (R Z1283 u81 81) u93 93)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R Z2487 u80 80) u128 128),Z3937⟩,⟨(R Z612 u80 80),(R u34 Z1922 34),(R Z2960 u123 123),(R Z4054 u93 93)⟩,⟨Z794,(R u98 Z2160 98),Z3337,Z4138⟩,⟨(R u82 Z1332 82),Z2313,Z3762,(R u82 Z1332 82)⟩⟩,⟨⟨Z460,(R u98 Z1730 98),(R u55 Z2606 55),Z3958⟩,⟨Z637,(R u55 (R u7 Z1977 7) 55),Z3010,Z4073⟩,⟨(R u87 (R u83 Z961 83) 87),(R Z2217 u123 123),Z3489,(R u87 (R u83 Z961 83) 87)⟩,⟨Z1404,Z2341,Z3854,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1421,Z2351,Z3863⟩,⟨Z497,(R u98 Z1737 98),(R (R Z2641 u119 119) u123 123),(R Z3965 u93 93)⟩,⟨Z657,Z2026,Z3071,(R Z4080 u103 103)⟩,⟨(R u18 Z982 18),(R Z2222 u123 123),Z3572,(R u18 Z982 18)⟩⟩,⟨⟨Z184,Z1453,Z2375,(R Z3902 u93 93)⟩,⟨Z530,(R Z1795 u103 103),(R u117 (R u85 Z2733 85) 117),Z3987⟩,⟨(R Z723 u80 80),Z2091,(R u127 Z3162 127),(R Z4103 u103 103)⟩,⟨Z1242,Z2253,Z3620,Z1242⟩⟩,⟨⟨(R u7 Z315 7),Z1539,(R (R Z2458 u47 47) u64 64),Z3923⟩,⟨Z556,Z1850,(R u120 (R (R Z2908 u88 88) u119 119) 120),Z4041⟩,⟨Z783,(R u34 Z2125 34),(R u127 Z3255 127),Z4123⟩,⟨(R u18 Z1303 18),Z2272,Z3730,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z434 65),Z1659,(R u34 (R u18 Z2551 18) 34),Z3944⟩,⟨(R Z617 u80 80),(R u98 Z1942 98),Z2989,(R Z4059 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2174,Z3437,Z4147⟩,⟨(R (R (R Z1363 u19 19) u31 31) u59 59),Z2326,Z3794,(R (R (R Z1363 u19 19) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1426,Z2359,Z3873⟩,⟨(R Z510 u66 66),(R u98 (R Z1745 u66 66) 98),(R Z2670 u56 56),(R Z3969 u103 103)⟩,⟨Z692,(R u120 Z2053 120),(R (R Z3094 u59 59) u64 64),Z4084⟩,⟨(R u83 (R u82 Z1000 82) 83),Z2228,Z3579,(R u83 (R u82 Z1000 82) 83)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1473 u21 21) u31 31) u61 61),Z2379,(R Z3906 u103 103)⟩,⟨Z539,(R u34 Z1812 34),(R u117 (R u85 Z2745 85) 117),Z3997⟩,⟨Z763,Z2097,(R (R Z3199 u61 61) u64 64),(R Z4107 u103 103)⟩,⟨Z1256,Z2257,Z3639,Z1256⟩⟩,⟨⟨(R u7 Z363 7),(R (R Z1548 u86 86) u93 93),Z2463,Z3927⟩,⟨Z565,(R Z1875 u53 53),Z2922,Z4047⟩,⟨Z787,(R u34 Z2137 34),Z3319,Z4127⟩,⟨(R u82 Z1319 82),Z2276,Z3739,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3948⟩,⟨Z624,(R u98 Z1950 98),Z2995,Z4065⟩,⟨(R u82 Z914 82),(R (R Z2196 u47 47) u59 59),Z3456,Z4152⟩,⟨Z1370,Z2330,Z3823,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1433,Z2364,Z3878⟩,⟨Z518,Z1764,Z2681,Z3973⟩,⟨Z705,(R u120 Z2057 120),(R (R Z3119 u123 123) u128 128),Z4091⟩,⟨(R u18 Z1087 18),Z2233,Z3595,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1503,(R u127 Z2418 127),Z3910⟩,⟨Z544,(R u98 Z1828 98),(R u120 (R u117 Z2781 117) 120),Z4015⟩,⟨(R (R (R Z774 u71 71) u80 80) u95 95),Z2106,Z3213,(R Z4113 u103 103)⟩,⟨Z1271,Z2262,Z3697,Z1271⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),(R (R Z1629 u31 31) u64 64),(R (R Z2484 u80 80) u128 128),Z3931⟩,⟨Z599,(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),(R Z4051 u93 93)⟩,⟨Z791,(R u98 Z2154 98),Z3325,Z4133⟩,⟨(R u82 Z1328 82),(R (R Z2302 u47 47) u61 61),Z3758,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 (R u65 Z1695 65) 98),Z2594,Z3952⟩,⟨Z632,(R u55 Z1970 55),Z3003,Z4069⟩,⟨(R u87 (R u83 Z950 83) 87),Z2201,Z3465,Z4165⟩,⟨Z1399,Z2335,Z3840,Z1399⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z1439,Z2369,Z3896⟩,⟨Z524,Z1781,(R u120 Z2692 120),Z3979⟩,⟨(R Z718 u80 80),Z2076,(R u127 Z3151 127),Z4099⟩,⟨(R u18 Z1095 18),Z2242,Z3615,(R u18 Z1095 18)⟩⟩,⟨⟨(R u7 Z302 7),Z1513,(R Z2430 u103 103),Z3916⟩,⟨Z550,(R u98 Z1838 98),(R u63 (R u55 Z2823 55) 63),Z4037⟩,⟨Z779,Z2116,(R Z3225 u128 128),Z4117⟩,⟨(R (R Z1286 u81 81) u93 93),Z2268,Z3719,(R (R Z1286 u81 81) u93 93)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2488,Z3938⟩,⟨(R Z613 u80 80),(R u34 Z1924 34),(R Z2961 u123 123),(R Z4055 u93 93)⟩,⟨Z795,(R u98 Z2161 98),Z3339,Z4139⟩,⟨(R u82 Z1334 82),Z2317,Z3763,(R u82 Z1334 82)⟩⟩,⟨⟨Z472,(R u98 Z1731 98),Z2623,Z3959⟩,⟨Z638,Z2011,Z3012,Z4076⟩,⟨(R u87 (R u83 Z962 83) 87),Z2218,Z3491,(R u87 (R u83 Z962 83) 87)⟩,⟨Z1406,Z2342,Z3858,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1423,Z2356,Z3864⟩,⟨Z498,(R u98 Z1739 98),Z2647,Z3966⟩,⟨(R (R Z669 u69 69) u93 93),Z2029,Z3087,Z4081⟩,⟨(R u18 Z983 18),Z2223,Z3574,(R u18 Z983 18)⟩⟩,⟨⟨Z185,(R (R (R Z1469 u21 21) u31 31) u61 61),Z2376,Z3903⟩,⟨Z531,Z1799,(R u117 (R u85 Z2735 85) 117),Z3990⟩,⟨Z724,Z2093,(R u127 (R u117 Z3164 117) 127),(R Z4104 u103 103)⟩,⟨Z1247,Z2254,Z3632,Z1247⟩⟩,⟨⟨(R u7 Z318 7),Z1542,(R (R Z2459 u47 47) u64 64),(R Z3924 u93 93)⟩,⟨Z557,Z1852,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z4042⟩,⟨Z784,(R u34 Z2128 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4124⟩,⟨(R u18 Z1305 18),Z2273,Z3733,(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),(R Z3945 u93 93)⟩,⟨Z618,(R u98 Z1943 98),Z2990,(R Z4062 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2191 u47 47) u59 59),Z3439,Z4148⟩,⟨(R (R Z1364 u31 31) u59 59),Z2327,Z3799,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1429,Z2361,Z3874⟩,⟨Z512,Z1746,(R u120 Z2678 120),Z3970⟩,⟨Z694,(R u120 Z2054 120),(R (R Z3096 u59 59) u64 64),Z4085⟩,⟨(R u82 Z1010 82),Z2229,Z3589,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1500,Z2380,Z3907⟩,⟨Z541,(R u34 Z1813 34),(R (R u117 Z2747 117) u119 119),Z3999⟩,⟨(R (R (R Z771 u71 71) u80 80) u95 95),Z2100,(R (R Z3200 u61 61) u64 64),(R Z4108 u103 103)⟩,⟨Z1260,Z2258,Z3641,Z1260⟩⟩,⟨⟨Z369,(R (R Z1550 u86 86) u93 93),Z2466,(R Z3928 u103 103)⟩,⟨Z584,(R u117 Z1886 117),(R (R Z2933 u59 59) u61 61),Z4048⟩,⟨Z788,(R u98 Z2145 98),Z3321,Z4130⟩,⟨(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3741,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2583 82) 98),(R Z3949 u103 103)⟩,⟨Z625,(R u55 Z1961 55),Z2997,Z4066⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86),Z2197,Z3460,Z4155⟩,⟨(R (R Z1390 u95 95) u123 123),Z2331,Z3833,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z1436,Z2365,Z3879⟩,⟨Z519,Z1766,Z2682,Z3974⟩,⟨Z706,(R Z2059 u103 103),(R (R Z3120 u123 123) u128 128),Z4092⟩,⟨(R u18 Z1088 18),Z2235,Z3596,(R u18 Z1088 18)⟩⟩,⟨⟨Z288,Z1504,(R u127 Z2420 127),Z3911⟩,⟨Z545,(R u98 Z1829 98),(R u120 (R u117 Z2782 117) 120),(R Z4034 u93 93)⟩,⟨(R (R (R Z775 u71 71) u80 80) u95 95),Z2109,Z3220,Z4114⟩,⟨Z1277,Z2265,Z3706,Z1277⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),(R (R Z1630 u31 31) u64 64),(R (R Z2485 u80 80) u128 128),Z3933⟩,⟨Z601,(R u34 Z1916 34),Z2948,(R Z4052 u93 93)⟩,⟨Z792,(R u98 Z2157 98),Z3327,Z4134⟩,⟨(R u82 Z1329 82),Z2303,Z3759,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1719 34),(R u55 Z2595 55),Z3954⟩,⟨Z633,(R u7 Z1971 7),Z3004,Z4070⟩,⟨(R u83 Z952 83),Z2207,Z3467,Z4166⟩,⟨Z1400,Z2337,Z3841,Z1400⟩⟩⟩,⟨⟨⟨Z172,Z1440,Z2370,Z3897⟩,⟨Z525,Z1782,Z2693,Z3980⟩,⟨(R Z719 u80 80),Z2083,(R u127 (R u117 Z3152 117) 127),Z4100⟩,⟨Z1196,Z2247,Z3616,Z1196⟩⟩,⟨⟨(R u7 Z304 7),Z1515,Z2435,Z3917⟩,⟨Z551,(R u98 Z1839 98),(R u120 Z2897 120),(R Z4038 u103 103)⟩,⟨Z780,Z2117,(R Z3226 u128 128),Z4118⟩,⟨(R (R Z1287 u81 81) u93 93),Z2269,Z3722,(R (R Z1287 u81 81) u93 93)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2511 u53 53),Z3939⟩,⟨(R Z614 u80 80),(R u98 Z1932 98),(R Z2964 u123 123),(R Z4056 u93 93)⟩,⟨Z796,(R u98 Z2163 98),Z3341,Z4140⟩,⟨Z1337,Z2323,Z3764,Z1337⟩⟩,⟨⟨Z486,(R u98 Z1732 98),(R u83 Z2624 83),Z3960⟩,⟨Z645,Z2013,Z3015,Z4077⟩,⟨(R u83 (R Z967 u81 81) 83),(R Z2219 u123 123),Z3493,(R u83 (R Z967 u81 81) 83)⟩,⟨Z1407,Z2343,Z3859,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1424,Z2357,Z3866⟩,⟨Z501,(R u98 Z1740 98),Z2655,Z3967⟩,⟨(R (R Z670 u69 69) u93 93),(R u120 Z2051 120),(R (R Z3092 u59 59) u64 64),Z4082⟩,⟨(R u83 (R u82 Z998 82) 83),Z2224,Z3575,(R u83 (R u82 Z998 82) 83)⟩⟩,⟨⟨Z186,(R (R Z1470 u31 31) u61 61),Z2377,Z3904⟩,⟨Z532,(R u34 Z1810 34),(R u117 (R u85 Z2736 85) 117),(R Z3993 u103 103)⟩,⟨(R u7 Z735 7),Z2094,Z3177,(R Z4105 u103 103)⟩,⟨Z1248,Z2255,Z3633,Z1248⟩⟩,⟨⟨(R (R u7 Z323 7) u23 23),Z1545,(R (R Z2460 u47 47) u64 64),Z3925⟩,⟨Z560,Z1854,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z4043⟩,⟨Z785,(R u34 Z2132 34),Z3317,Z4125⟩,⟨(R u18 Z1308 18),Z2274,Z3735,(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3946⟩,⟨Z621,(R u98 Z1944 98),Z2992,(R Z4063 u93 93)⟩,⟨(R u82 Z907 82),(R (R Z2193 u47 47) u59 59),Z3451,Z4150⟩,⟨(R (R (R Z1366 u19 19) u31 31) u59 59),Z2328,Z3813,(R (R (R Z1366 u19 19) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1430,Z2362,Z3875⟩,⟨Z513,Z1751,(R u120 Z2679 120),Z3971⟩,⟨Z695,Z2055,Z3111,Z4086⟩,⟨(R u82 Z1011 82),Z2230,Z3591,(R u82 Z1011 82)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1501,(R u127 Z2411 127),Z3908⟩,⟨Z542,(R u98 Z1826 98),Z2753,Z4005⟩,⟨(R (R Z772 u71 71) u80 80),Z2102,(R (R Z3201 u61 61) u64 64),(R Z4111 u103 103)⟩,⟨Z1264,Z2259,Z3651,Z1264⟩⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),(R (R Z1551 u86 86) u93 93),Z2472,Z3929⟩,⟨Z588,(R (R Z1900 u69 69) u103 103),(R (R Z2934 u59 59) u61 61),Z4049⟩,⟨Z789,(R u98 Z2148 98),Z3323,Z4131⟩,⟨(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3745,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2586 82) 98),Z3950⟩,⟨Z628,(R u55 Z1964 55),Z2998,(R Z4067 u103 103)⟩,⟨(R u87 (R u83 Z948 83) 87),Z2198,Z3462,Z4156⟩,⟨Z1394,Z2332,Z3835,Z1394⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z1437,Z2367,Z3881⟩,⟨Z521,Z1769,(R u120 Z2690 120),Z3975⟩,⟨Z714,Z2064,(R (R Z3122 u123 123) u128 128),Z4097⟩,⟨(R u18 Z1089 18),Z2236,Z3613,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z1509,(R u127 Z2424 127),Z3912⟩,⟨Z547,(R u98 Z1836 98),(R u117 Z2787 117),Z4035⟩,⟨(R (R Z776 u71 71) u95 95),Z2112,Z3221,Z4115⟩,⟨(R (R Z1282 u81 81) u93 93),Z2266,Z3716,(R (R Z1282 u81 81) u93 93)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z1631 u31 31) u64 64),(R (R Z2486 u80 80) u128 128),Z3934⟩,⟨Z605,(R u34 Z1918 34),(R Z2959 u123 123),(R (R Z4053 u93 93) u103 103)⟩,⟨Z793,(R u98 Z2158 98),Z3333,Z4135⟩,⟨(R u82 Z1331 82),Z2306,Z3760,(R u82 Z1331 82)⟩⟩,⟨⟨Z455,(R u34 (R Z1729 u2 2) 34),(R u55 Z2600 55),Z3955⟩,⟨Z634,(R u55 (R u7 Z1974 7) 55),Z3007,Z4072⟩,⟨(R u87 (R u83 Z960 83) 87),Z2211,Z3488,Z4167⟩,⟨Z1401,Z2339,Z3848,Z1401⟩⟩⟩,⟨⟨⟨Z174,Z1441,Z2371,Z3898⟩,⟨Z528,Z1792,Z2697,Z3983⟩,⟨(R Z720 u80 80),Z2088,(R u127 Z3153 127),Z4101⟩,⟨Z1199,Z2250,Z3618,Z1199⟩⟩,⟨⟨(R u7 Z307 7),Z1516,Z2446,Z3918⟩,⟨Z554,(R u98 Z1840 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4039⟩,⟨Z781,(R u34 Z2119 34),(R Z3227 u128 128),Z4121⟩,⟨Z1288,Z2270,Z3724,Z1288⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R u117 Z2525 117),Z3940⟩,⟨Z615,(R u98 Z1936 98),Z2965,(R Z4057 u93 93)⟩,⟨Z797,Z2166,Z3385,Z4141⟩,⟨Z1341,Z2324,Z3773,Z1341⟩⟩,⟨⟨Z489,(R u98 Z1735 98),(R u83 Z2630 83),Z3961⟩,⟨Z648,Z2016,Z3016,Z4078⟩,⟨Z970,(R Z2220 u123 123),Z3495,Z970⟩,⟨Z1412,Z2344,Z3860,Z1412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
