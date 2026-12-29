import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2569485 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 139100906021021) (lf 1958119) (lf 141838208024582)) (node (lf 30238247673863) (lf 1712209) (lf 8389500989) (lf 30238247673863)) (node (lf 123708011454609) (lf 66526426882121) (lf 3424599) (lf 123708011454609)) (node (lf 30240126951443) (lf 1827031) (lf 1982578) (lf 30240126951443))) (node (node (lf 110511187370119) (lf 696397) (lf 1990771) (lf 110511187370119)) (node (lf 84628054252200188107210772) (lf 1008921229187940496) (lf 3326211) (lf 84628054252200188107210772)) (node (lf 127005875298439) (lf 136904298930389) (lf 3359079) (lf 127005875298439)) (node (lf 1396146124410372118) (lf 16309346531) (lf 131954281152576) (lf 1396146124410372118))) (node (node (lf 112159850864778) (lf 1646665) (lf 68727597867093) (lf 112159850864778)) (node (lf 12550627467) (lf 7852433491) (lf 3522863) (lf 12550627467)) (node (lf 11745452171) (lf 14967005339) (lf 3375481) (lf 11745452171)) (node (lf 66524816023577) (lf 136905372803273) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 12013707411) (lf 1663115) (lf 136905641238745) (lf 12013707411)) (node (lf 35736342732817) (lf 1540279456911474710) (lf 3547567) (lf 35736342732817)) (node (lf 35737416622125) (lf 15101304989) (lf 105563317338136) (lf 35737416622125)) (node (lf 103916399583387) (lf 130857723052202) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 9799024774) (lf 138551351550108) (lf 1657386792527921232) (lf 9799024774)) (node (lf 100615582834835) (lf 7584096337) (lf 139104664527037) (lf 100615582834835)) (node (lf 1008911880453062800) (lf 66526963769417) (lf 3318163) (lf 1008911880453062800)) (node (lf 133602945163411) (lf 1585320401323032608) (lf 123157516910646) (lf 133602945163411))) (node (node (lf 13490135177) (lf 1745101) (lf 7718330419) (lf 13490135177)) (node (lf 6789122479188201341064) (lf 1522279351851835410) (lf 3547567) (lf 6789122479188201341064)) (node (lf 1908903) (lf 123709622395033) (lf 3539303) (lf 1908903)) (node (lf 101167352135846) (lf 1612345298024710182) (lf 136353804124246) (lf 101167352135846))) (node (node (lf 385031) (lf 13490512009) (lf 136905641320661) (lf 385031)) (node (lf 121506840682651) (lf 14832804051) (lf 3359031) (lf 121506840682651)) (node (lf 7315234859) (lf 122060556288154) (lf 3539321) (lf 7315234859)) (node (lf 12416639129) (lf 16040960227) (lf 12416639129) (lf 12416639129))) (node (node (lf 14161207443) (lf 5436448781) (lf 136905574121656) (lf 14161207443)) (node (lf 53328528744465) (lf 119311441748119) (lf 3342661) (lf 53328528744465)) (node (lf 62126769446929) (lf 14832738461) (lf 136349643374616) (lf 62126769446929)) (node (lf 103366643761306) (lf 68727060930637) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13355786375) (lf 1441187618913452064) (lf 132507192107217) (lf 13355786375)) (node (lf 118209782161559) (lf 132506252353741) (lf 139104597409980) (lf 118209782161559)) (node (lf 12282355879) (lf 136903762043093) (lf 3473761) (lf 12282355879)) (node (lf 133053390676114) (lf 123709890961617) (lf 138550679928886) (lf 133053390676114))) (node (node (lf 11476770955) (lf 6912925767) (lf 134706483585203) (lf 11476770955)) (node (lf 7969822190145161560200) (lf 16309199059) (lf 3227941) (lf 7969822190145161560200)) (node (lf 1515657) (lf 9150562459341049888920) (lf 3441009) (lf 1515657)) (node (lf 1515577) (lf 1071984270166769830) (lf 138553498501216) (lf 1515577))) (node (node (lf 936845489248239752) (lf 15638143177) (lf 136355885498580) (lf 936845489248239752)) (node (lf 121508719730837) (lf 16443449557) (lf 3522871) (lf 121508719730837)) (node (lf 3288719399) (lf 68725987057749) (lf 3416479) (lf 3288719399)) (node (lf 16711688377) (lf 15906660523) (lf 16711688377) (lf 16711688377))) (node (node (lf 29139004497941) (lf 15906480331) (lf 1024059) (lf 29139004497941)) (node (lf 106113677893785) (lf 999917878962077846) (lf 3359055) (lf 106113677893785)) (node (lf 132504104607919) (lf 139103322218701) (lf 1425454) (lf 132504104607919)) (node (lf 35738222026781) (lf 16980517101) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 891803995751907463) (lf 106115490054320) (lf 1085498367919587504) (lf 891803995751907463)) (node (lf 963853893275631750) (lf 123709085524113) (lf 1958111) (lf 963853893275631750)) (node (lf 15503646887) (lf 123709622509721) (lf 3162467) (lf 15503646887)) (node (lf 1499191) (lf 1013431976446263456) (lf 133053390143546) (lf 1499191))) (node (node (lf 13624500363) (lf 127008023044231) (lf 1099011914909499570) (lf 13624500363)) (node (lf 102814874558603) (lf 16309182611) (lf 3244331) (lf 102814874558603)) (node (lf 1400875) (lf 14832787659) (lf 3539313) (lf 1400875)) (node (lf 35737953558553) (lf 62129454243913) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 3422724115) (lf 181424519471114) (lf 1693419988130267224) (lf 3422724115)) (node (lf 1318945) (lf 16443416725) (lf 3440961) (lf 1318945)) (node (lf 130853696299178) (lf 68725987057693) (lf 123154966773776) (lf 130853696299178)) (node (lf 3959840811) (lf 16040681643) (lf 3959840811) (lf 3959840811))) (node (node (lf 116558434312338) (lf 15906611405) (lf 8389566573) (lf 116558434312338)) (node (lf 123708011454621) (lf 66526426882133) (lf 3293523) (lf 123708011454621)) (node (lf 16174686353) (lf 139103053652125) (lf 1753174) (lf 16174686353)) (node (lf 68723839311917) (lf 138554573168844) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 1138823) (lf 139101174472861) (lf 1958063) (lf 1138823)) (node (lf 47832447000599) (lf 6510223437) (lf 8389369917) (lf 47832447000599)) (node (lf 864779649611399312) (lf 66526426882073) (lf 3473751) (lf 864779649611399312)) (node (lf 11289920815357093109778) (lf 1843297) (lf 2031736) (lf 11289920815357093109778))) (node (node (lf 10268844169) (lf 178126521466952) (lf 7852679267) (lf 10268844169)) (node (lf 119307280507029) (lf 1080978823225868432) (lf 3350935) (lf 119307280507029)) (node (lf 1450151) (lf 123709622493337) (lf 3408231) (lf 1450151)) (node (lf 101717107957911) (lf 16242229475) (lf 136352327729216) (lf 101717107957911))) (node (node (lf 112160656171146) (lf 14027399367) (lf 68727597867061) (lf 112160656171146)) (node (lf 837755303000948874) (lf 7852433429) (lf 3309875) (lf 837755303000948874)) (node (lf 12550758539) (lf 14966939803) (lf 3424633) (lf 12550758539)) (node (lf 12953526455) (lf 16712081641) (lf 12953526455) (lf 12953526455))) (node (node (lf 14161191059) (lf 1679437) (lf 136905641107641) (lf 14161191059)) (node (lf 53328528777233) (lf 1540279456911376406) (lf 3178821) (lf 53328528777233)) (node (lf 35737416622097) (lf 16980353237) (lf 117657945423896) (lf 35737416622097)) (node (lf 102816351084699) (lf 129757540335786) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 188423) (lf 1581121) (lf 1657386792527921200) (lf 188423)) (node (lf 118207768879251) (lf 6510223377) (lf 139104664395965) (lf 118207768879251)) (node (lf 19596214316) (lf 53332287234073) (lf 3375457) (lf 19596214316)) (node (lf 133603213598867) (lf 1585320401054597152) (lf 126456051843126) (lf 133603213598867))) (node (node (lf 352267) (lf 14228750536) (lf 7718199347) (lf 352267)) (node (lf 7969714099905612644488) (lf 1522279351986053138) (lf 3522841) (lf 7969714099905612644488)) (node (lf 1515697) (lf 136904298930329) (lf 3244397) (lf 1515697)) (node (lf 101167352135830) (lf 1071984270166999238) (lf 126458870415456) (lf 101167352135830))) (node (node (lf 97317584773261) (lf 14564335817) (lf 139104664576213) (lf 97317584773261)) (node (lf 103914386186381) (lf 16443416787) (lf 3424567) (lf 103914386186381)) (node (lf 7315267629) (lf 120960373571738) (lf 3187075) (lf 7315267629)) (node (lf 16711622839) (lf 16040960203) (lf 16711622839) (lf 16711622839))) (node (node (lf 12013756563) (lf 7315628109) (lf 136905573990584) (lf 12013756563)) (node (lf 53330676293657) (lf 122610110881943) (lf 3162443) (lf 53330676293657)) (node (lf 12953460911) (lf 16980353181) (lf 1277980) (lf 12953460911)) (node (lf 846779546229620890) (lf 68727060930605) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 11208417415) (lf 1441187618913386528) (lf 132507057856721) (lf 11208417415)) (node (lf 118209782145171) (lf 123709085556881) (lf 139104597278908) (lf 118209782145171)) (node (lf 11745419399) (lf 119311441764505) (lf 3490145) (lf 11745419399)) (node (lf 7852171315) (lf 1013431976714764496) (lf 105565599039546) (lf 7852171315))) (node (node (lf 13624254603) (lf 127008023060679) (lf 134156727894226) (lf 13624254603)) (node (lf 1269787) (lf 16309215443) (lf 3309861) (lf 1269787)) (node (lf 1908921) (lf 9150593986187708924056) (lf 3457393) (lf 1908921)) (node (lf 35737953558581) (lf 1071983720075411622) (lf 131956831289446) (lf 35737953558581))) (node (node (lf 936845490254913676) (lf 14564270217) (lf 138554908754132) (lf 936845490254913676)) (node (lf 8117288054694580748428) (lf 14564368533) (lf 3522875) (lf 8117288054694580748428)) (node (lf 1360113478899417126) (lf 53332555767837) (lf 3383707) (lf 1360113478899417126)) (node (lf 136902151184537) (lf 15906463915) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 46731190542357) (lf 14832771277) (lf 942139) (lf 46731190542357)) (node (lf 123705863938201) (lf 999917328870719638) (lf 3440975) (lf 123705863938201)) (node (lf 132503030849681) (lf 123709890863261) (lf 1490998) (lf 132503030849681)) (node (lf 68723839311931) (lf 16175177933) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 84122371432583) (lf 106115490054304) (lf 1085498367919390896) (lf 84122371432583)) (node (lf 963870386017198226) (lf 132505178546321) (lf 1949918) (lf 963870386017198226)) (node (lf 15503515783) (lf 136903762043081) (lf 3228003) (lf 15503515783)) (node (lf 1396146674501828646) (lf 1013430876934635680) (lf 138550948364346) (lf 1396146674501828646))) (node (node (lf 86321394720907) (lf 126458200129735) (lf 133605831098546) (lf 86321394720907)) (node (lf 10537361547) (lf 1089988771796639890) (lf 3359023) (lf 10537361547)) (node (lf 1342104577746755594) (lf 14832787611) (lf 3309941) (lf 1342104577746755594)) (node (lf 66524816023607) (lf 132506789404873) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 3422740499) (lf 1679563) (lf 1693419988130267192) (lf 3422740499)) (node (lf 18143888220177) (lf 9003002018649834406036) (lf 3473729) (lf 18143888220177)) (node (lf 130853696299174) (lf 15101305045) (lf 126453501706256) (lf 130853696299174)) (node (lf 11584825526706189451290) (lf 15235375275) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 116558702747794) (lf 14832738445) (lf 8389566557) (lf 116558702747794)) (node (lf 106113677861009) (lf 53332287348809) (lf 3342675) (lf 106113677861009)) (node (lf 132504104607889) (lf 9298167940976408625308) (lf 1835104) (lf 132504104607889)) (node (lf 68723839311901) (lf 1974511) (lf 68723839311901) (lf 68723839311901))))) (node (node (node (node (lf 1204359) (lf 105565801365660) (lf 16040911023) (lf 1204359)) (node (lf 47832446984211) (lf 7583965261) (lf 14020088509751603462204) (lf 47832446984211)) (node (lf 1008894837687255184) (lf 66526963769429) (lf 3490135) (lf 1008894837687255184)) (node (lf 102816619585683) (lf 1585320401323098192) (lf 2064508) (lf 102816619585683))) (node (node (lf 110511187435657) (lf 1679561) (lf 7852679251) (lf 110511187435657)) (node (lf 88520954929289) (lf 1728595) (lf 3482023) (lf 88520954929289)) (node (lf 1515687) (lf 136903762026649) (lf 3457383) (lf 1515687)) (node (lf 100617327796375) (lf 1612345848116297766) (lf 123159664394326) (lf 100617327796375))) (node (node (lf 385041) (lf 14564270279) (lf 13724936101522781667380) (lf 385041)) (node (lf 85837127663781805736280084) (lf 102762974726248130400632852) (lf 3326259) (lf 85837127663781805736280084)) (node (lf 102266259726474) (lf 122060556353738) (lf 3449251) (lf 102266259726474)) (node (lf 106115288719513) (lf 16175145161) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 10403111059) (lf 6241755211) (lf 136904835801273) (lf 10403111059)) (node (lf 53330676293661) (lf 1540278906820018198) (lf 3227973) (lf 53330676293661)) (node (lf 62126769446959) (lf 14832803997) (lf 123155503644696) (lf 62126769446959)) (node (lf 103366643826858) (lf 130857051963562) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 10134560903) (lf 35737953509409) (lf 1657386792527724592) (lf 10134560903)) (node (lf 100615582834823) (lf 7583965201) (lf 139104127525053) (lf 100615582834823)) (node (lf 1368103) (lf 66526963769369) (lf 3408225) (lf 1368103)) (node (lf 102266796662930) (lf 123710025179345) (lf 131953610063926) (lf 102266796662930))) (node (node (lf 614411) (lf 1630279) (lf 134706483716307) (lf 614411)) (node (lf 7969822186296669536392) (lf 14430150867) (lf 3522845) (lf 7969822186296669536392)) (node (lf 1450121) (lf 136903761928345) (lf 3342701) (lf 1450121)) (node (lf 101167352037526) (lf 1071984270166999206) (lf 131956428636256) (lf 101167352037526))) (node (node (lf 792721505079361672) (lf 15638077641) (lf 139104933028053) (lf 792721505079361672)) (node (lf 121508719763613) (lf 14295916693) (lf 3473719) (lf 121508719763613)) (node (lf 1433647) (lf 122059885199514) (lf 3244411) (lf 1433647)) (node (lf 136901614297241) (lf 16040960171) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 14161240211) (lf 14027432139) (lf 136904768684216) (lf 14161240211)) (node (lf 53330676293649) (lf 999917878962176198) (lf 3244363) (lf 53330676293649)) (node (lf 11879702673) (lf 139103322218709) (lf 126454307012636) (lf 11879702673)) (node (lf 102816283967642) (lf 1639371844329504812) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 13355901063) (lf 1441187618644951072) (lf 132507057660081) (lf 13355901063)) (node (lf 118209782145159) (lf 132505178579089) (lf 139104060407996) (lf 118209782145159)) (node (lf 15503581351) (lf 123709622509769) (lf 3514795) (lf 15503581351)) (node (lf 7852204085) (lf 1013431976714764448) (lf 123157785346106) (lf 7852204085))) (node (node (lf 11476885643) (lf 118210990497927) (lf 134156727894194) (lf 11476885643)) (node (lf 102814874558611) (lf 14430134419) (lf 3326245) (lf 102814874558611)) (node (lf 1908873) (lf 14967087315) (lf 3482023) (lf 1908873)) (node (lf 31339772813337) (lf 1908841) (lf 133056342933606) (lf 31339772813337))) (node (node (lf 936845490254913672) (lf 8560262142083443769480) (lf 138555110105300) (lf 936845490254913672)) (node (lf 8117414157133615939732) (lf 16443482325) (lf 3350935) (lf 8117414157133615939732)) (node (lf 96768768688294) (lf 68725987057741) (lf 83572547584016) (lf 96768768688294)) (node (lf 16711622809) (lf 16040878283) (lf 16711622809) (lf 16711622809))) (node (node (lf 86321931657363) (lf 15906513101) (lf 207816020082746) (lf 86321931657363)) (node (lf 106113677893777) (lf 1777753) (lf 3457359) (lf 106113677893777)) (node (lf 12953460881) (lf 139103322218653) (lf 1523770) (lf 12953460881)) (node (lf 68723839311925) (lf 16980484301) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 9731907719) (lf 106115489988768) (lf 1085498367650955440) (lf 9731907719)) (node (lf 963870385950048390) (lf 132506252353681) (lf 3227907) (lf 963870385950048390)) (node (lf 100617059360903) (lf 119311441666201) (lf 3309923) (lf 100617059360903)) (node (lf 1396146674501828630) (lf 1859683) (lf 123158187999296) (lf 1396146674501828630))) (node (node (lf 112710479093899) (lf 117661167575174) (lf 2007157) (lf 112710479093899)) (node (lf 12550643867) (lf 1744981) (lf 3440943) (lf 12550643867)) (node (lf 102816082649227) (lf 14832722075) (lf 3342709) (lf 102816082649227)) (node (lf 66524279136281) (lf 16175145191) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 5570224147) (lf 13758980235) (lf 1693419988130136120) (lf 5570224147)) (node (lf 35736342732825) (lf 1761367) (lf 3506497) (lf 35736342732825)) (node (lf 130853629149350) (lf 15101305037) (lf 1245208) (lf 130853629149350)) (node (lf 103916399648939) (lf 130857723248842) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1237015) (lf 15906480269) (lf 8389566525) (lf 1237015)) (node (lf 123705863905425) (lf 66526963769431) (lf 3391829) (lf 123705863905425)) (node (lf 1080969475564880016) (lf 1843423) (lf 1884262) (lf 1080969475564880016)) (node (lf 106115557187741) (lf 16175194343) (lf 106115557187741) (lf 106115557187741))))) (node (node (node (node (lf 1204363) (lf 138551150198940) (lf 62129722695729) (lf 1204363)) (node (lf 47832446984199) (lf 6510223433) (lf 139104664527069) (lf 47832446984199)) (node (lf 1008911880453062808) (lf 53332287332377) (lf 3539287) (lf 1008911880453062808)) (node (lf 133603213631667) (lf 1585320401323098144) (lf 105565330604086) (lf 133603213631667))) (node (node (lf 13490069641) (lf 1745097) (lf 7852679219) (lf 13490069641)) (node (lf 119307817394327) (lf 47834460741651) (lf 3514795) (lf 119307817394327)) (node (lf 1368201) (lf 136904298930377) (lf 3506535) (lf 1368201)) (node (lf 828762948696850582) (lf 1612345848116068390) (lf 126458199326806) (lf 828762948696850582))) (node (node (lf 385035) (lf 15638012103) (lf 139104933028083) (lf 385035)) (node (lf 85837127663781805736280076) (lf 14564368595) (lf 3424565) (lf 85837127663781805736280076)) (node (lf 4094009387) (lf 122060556353690) (lf 3506553) (lf 4094009387)) (node (lf 136902151184567) (lf 16712016073) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 12013723795) (lf 7315497035) (lf 136905574121688) (lf 12013723795)) (node (lf 35736342700049) (lf 122610110882003) (lf 3293509) (lf 35736342700049)) (node (lf 62125695688721) (lf 16980353229) (lf 126454038577176) (lf 62125695688721)) (node (lf 103366643826842) (lf 1941613) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 11208302727) (lf 1441187618913452080) (lf 1657386792259289136) (lf 11208302727)) (node (lf 118207768879239) (lf 62128917192721) (lf 139104597410012) (lf 118207768879239)) (node (lf 56628540203047) (lf 123709622509781) (lf 3440993) (lf 56628540203047)) (node (lf 133053122240658) (lf 123710025179297) (lf 136351656640566) (lf 133053122240658))) (node (node (lf 10403029131) (lf 5839069255) (lf 134706483716275) (lf 10403029131)) (node (lf 7969822190145161576584) (lf 133605092925651) (lf 3178789) (lf 7969822190145161576584)) (node (lf 1908913) (lf 8265118743802991411352) (lf 3375473) (lf 1908913)) (node (lf 100617260679318) (lf 8781695141208057757862) (lf 136354475212896) (lf 100617260679318))) (node (node (lf 936836693155217544) (lf 14027399305) (lf 138555110105330) (lf 936836693155217544)) (node (lf 121506572181645) (lf 14832836821) (lf 3506487) (lf 121506572181645)) (node (lf 26941189349415) (lf 1810525) (lf 3391869) (lf 26941189349415)) (node (lf 12953526425) (lf 15906660555) (lf 12953526425) (lf 12953526425))) (node (node (lf 14161436819) (lf 14832738507) (lf 1024115) (lf 14161436819)) (node (lf 88521223381137) (lf 999917878962176150) (lf 3342667) (lf 88521223381137)) (node (lf 16174686383) (lf 123709890928797) (lf 138548935098396) (lf 16174686383)) (node (lf 1548349) (lf 1639378441399271468) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13356032135) (lf 106115557105825) (lf 1085498367919587536) (lf 13356032135)) (node (lf 819738705199775878) (lf 132506252353737) (lf 1139544861982818492) (lf 819738705199775878)) (node (lf 12282290311) (lf 136904298930391) (lf 3539297) (lf 12282290311)) (node (lf 93091568025198314593337364) (lf 1013431976714698912) (lf 126456320278586) (lf 93091568025198314593337364))) (node (node (lf 13624369291) (lf 127007083520135) (lf 134156727763122) (lf 13624369291)) (node (lf 10537361555) (lf 133605092909203) (lf 3162411) (lf 10537361555)) (node (lf 1044936280432230536) (lf 14967087259) (lf 3506545) (lf 1044936280432230536)) (node (lf 66524279136309) (lf 66528037642343) (lf 138554706460786) (lf 66524279136309))) (node (node (lf 7674638256168252833928) (lf 1663051) (lf 66528306077785) (lf 7674638256168252833928)) (node (lf 8117414155484147122316) (lf 14832803989) (lf 3375425) (lf 8117414155484147122316)) (node (lf 1071953480082866342) (lf 53332555702301) (lf 1179664) (lf 1071953480082866342)) (node (lf 1531963) (lf 16040878251) (lf 1531963) (lf 1531963))) (node (node (lf 117108525703317) (lf 14027432077) (lf 2072701) (lf 117108525703317)) (node (lf 123705863938193) (lf 53332287348821) (lf 3490127) (lf 123705863938193)) (node (lf 16174817457) (lf 139103053717661) (lf 1572928) (lf 16174817457)) (node (lf 35738221912093) (lf 139104396091597) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 110510650499207) (lf 106115221553312) (lf 1085497268139327664) (lf 110510650499207)) (node (lf 1253401) (lf 1080987069898653896) (lf 3293443) (lf 1253401)) (node (lf 127005338427527) (lf 136903762043033) (lf 3342691) (lf 127005338427527)) (node (lf 1396146674501730326) (lf 23757471843) (lf 126456722931776) (lf 1396146674501730326))) (node (node (lf 112710479126669) (lf 126457260597382) (lf 68727597867123) (lf 112710479126669)) (node (lf 12550627475) (lf 6241820755) (lf 3506479) (lf 12550627475)) (node (lf 12550791339) (lf 14967005387) (lf 3252619) (lf 12550791339)) (node (lf 35737953542169) (lf 16712016103) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 5570256915) (lf 13758980235) (lf 1693419987324829752) (lf 5570256915)) (node (lf 53328528777241) (lf 1540279456911474758) (lf 3522881) (lf 53328528777241)) (node (lf 1450033) (lf 16980386013) (lf 100065759117336) (lf 1450033)) (node (lf 103916399648923) (lf 130857723248810) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 30238247673875) (lf 183623811153990) (lf 8389501021) (lf 30238247673875)) (node (lf 123708011454617) (lf 53332287348761) (lf 3359063) (lf 123708011454617)) (node (lf 1466419) (lf 15101321431) (lf 1966192) (lf 1466419)) (node (lf 139101174472891) (lf 16175194287) (lf 139101174472891) (lf 139101174472891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fa2dcc2b305d9 0x92c11545bb8512 0x14862a985208b7b 0x135a2dfc5450979) (w 0x12a426f45c18aa6 0x170e2a2854289bf 0x171e22d85c589b2 0x17262a185450a61)) (q (w 0x8aa2e5c3a10755 0x154c25d45cd863a 0x150c2a2850e8b9f 0x11742e8c38b0a87) (w 0x17561db84588ba7 0x15022ebc5530a81 0xa3c2ad45d98a42 0xa3c2ab455b8b66))) (q (q (w 0x142425945b38afe 0x12ce111810b09ce 0x6aa292c4a50a49 0x17760d785db824a) (w 0x132225dc5c10975 0x9b42de45c18bae 0x177e2a9852e8baf 0xfbc272853f0a55)) (q (w 0x4fc0ae45e18446 0x179608781528bc7 0x476046811d0359 0x15d22f3c1650429) (w 0xbc22f4c571027e 0x62c00445eb811e 0x17be0dd819a8bdb 0x17c6121824b05e1)))) (q (q (q (w 0x102e22f85c90815 0x175a2f9c3f1082d 0xd1c1ca8397058e 0x11b22fac37d0692) (w 0x111c21b45f7863e 0x17ee1f883dc8bf3 0x144a2fec20103cd 0x180626e85ff8a2a)) (q (w 0x14d427a46038712 0x14d614b839889eb 0x8aa27bc51509ed 0x17321b8c37106da) (w 0x154c26445cd8626 0x18162e2845c8993 0x181e0cf84c909ad 0x1402253c4a7099d))) (q (q (w 0x154c27f45018a8a 0x1302304c54109ff 0xd9c11544c18952 0x183627f850a8c17) (w 0x88a2a7c5510a9d 0x128c25a460f89c6 0x111c23544a38216 0x18461bf849a896b)) (q (w 0x79a309c0c103d1 0xd40f2461583fe 0x1804109461783ce 0x186e15a82ee8c33) (w 0x13c20b8c1710431 0x187628585538aa6 0x106a30fc2f505c5 0x16fc265462187ee))))) (q (q (q (q (w 0x16040c385748997 0x16fe2c2846f08e2 0x7ce0f981f10add 0x15b62cb81f10ad9) (w 0x15be088816b02b5 0x188e04481850355 0x189612582510839 0xfe2313c4a50a65)) (q (w 0xc4026462984ea 0x18b620d857e8c57 0x160a317c13304a9 0x117a21fc585087e) (w 0x15a22e0c19f0b82 0x134a318c1b90376 0x6f422e44a98952 0x18ce08783a889a7))) (q (q (w 0x13c231ac3f107bd 0x129426d44f18bbe 0x177e09f8158894b 0x124a252c4a50a65) (w 0x123a299c43d03de 0x6ec2bb463787e2 0x182e1b1860a8c73 0xad41a6463b868a)) (q (w 0xb44228463d817e 0x190619d81e88c7f 0x190e1a7843d0925 0x562322c0bf068d) (w 0xb2c15d46478246 0x7bc1f384948c93 0x1936087819a8c97 0x13aa327c2d50929)))) (q (q (q (w 0x7fc24944eb8a96 0x194e0de85a28ca3 0x8aa32ac2b30699 0xb3c115465786ba) (w 0x105c097841a8cb3 0xc3c18a822a8cb7 0x132e26581528cbb 0xe9232fc3270455)) (q (w 0xd6c32b46618bb2 0x119c099846a8cc7 0x199e130834c8ccb 0x86a334c48b08a9) (w 0x8aa335c21d0256 0x61c0d74297852e 0xe6413983948cdb 0x89411483310cdf))) (q (q (w 0x19ce0c381ec8ce3 0x19d61cb824b0729 0x8aa33bc2d1091d 0x91411e4027804e) (w 0x186630c83868cf3 0x14da33dc28f0715 0xacc177467d8a2a 0xd9c12d83488cff)) (q (w 0x17ae2e685ea8d03 0xac41a382d50865 0x1a1617f83868d07 0xbba343c35f0925) (w 0x142344c2f3048a 0xd1a13dc27304f6 0x30a345c34d04de 0x10ea061c06b03be)))))) (q (q (q (q (q (w 0xa4c1cb468d830e 0x7ec108468f8202 0x1a4e21884508d23 0xa8a302c6050421) (w 0x89c1c9839501ee 0x5dc20c46958452 0xb8c306838a8d2f 0x1a6e078821a8d33)) (q (w 0x1a7619483230455 0xa5a32fc3210cbd 0x174422f42978522 0x5722e8c3b7061a) (w 0xfd41ee46478c8e 0x19f633e85128d3f 0x18761c5861d04fd 0x674253c4a70a09))) (q (q (w 0x1a8e14484088d43 0xeb2352c1430ce5 0xa1c1c546a7877a 0x1aae0ba821e8d53) (w 0x6b2356c2030435 0x1a6a357c1170392 0x13a4111469b83fa 0xfe408d86a689d3)) (q (w 0x1a9e219844b0237 0x1a621e4c3c90935 0x1412358c08301d6 0x50c2f645058a2a) (w 0x1ad607e83988d67 0x1ade28b84df0d21 0xbba268c4e109a1 0xe1235cc2ed002a)))) (q (q (q (w 0x87a35dc4090cfa 0x8fc17646bd8266 0x72c23646bf8d72 0x1b0e144840c8d83) (w 0x138a362c3fb0935 0x138e11185190a96 0xb8228cc12b0359 0x126a363c50f0a02)) (q (w 0x49423646c98802 0xeb2365c3bf075a 0x88a366c3bf0232 0x5c11e44e589ca) (w 0xeca367c3ab075a 0x111c24746d18252 0x1b561eb843a8da7 0x1b5e12d835d0689))) (q (q (w 0xe1236cc60b0da5 0x88a36dc2e30c1a 0x96c1a2422389ce 0x1b7622a843289cf) (w 0x11622f0c14b0bc1 0xa5420d46df8a86 0x1b8e060834c8dc3 0x123a16dc07705b5)) (q (w 0x1adc1c346e586c6 0x117c2e282108d6f 0x112c1b6848e8dcf 0xe5c167839886db) (w 0x151c23c85d48dd3 0x1aec1c285130a2a 0x14561b8848e8a27 0x16ea35dc2730689))))) (q (q (q (q (w 0x7740a246eb8462 0x1bbe12d822a8ddb 0x1812378c0670011 0x6e410a46f38382) (w 0x6ac00981a88deb 0x1be6030807a8def 0x19a232ac3810ca9 0x234357466985aa)) (q (w 0x1a561b786948d5f 0x2358c2ff0d61 0x1284000449f893e 0x624e80008943) (w 0x42a24ec4af0215 0x131c0cb410b8962 0xb1627e82c4832f 0xb1223ac54d08e9))) (q (q (w 0x15140cb42c58aa2 0x12ae27084aa832f 0x12da256c4e10959 0x14fc28d44af8a96) (w 0x629f80008963 0x1392085c53f0215 0x142427c44b78a7e 0x127e284849e898f)) (q (w 0x1312111c5090445 0x135425044c589aa 0x135616586928943 0x1772270c25b07b9) (w 0x137c10944e580d2 0x13f6252840c89f3 0x142622e860905c1 0x10ea28dc3f70cb5)))) (q (q (q (w 0x128a29fc4350596 0x4840d641f983f2 0x151607b83968243 0x117a2a5c3730526) (w 0x154610a854d8b8a 0x106c20b815f076a 0x196e0ff84948c13 0x1422349c1230351)) (q (w 0x13c413f45098106 0xb2c24946fb8812 0x1bfe04182e08dfb 0x1422380c3e70811) (w 0x14cc22e4509837a 0x13fc26f85410422 0x19400445338a0e 0xd1c01b82ef0d72))) (q (q (w 0xfa42594703868a 0xdf41ca470587d6 0x1c2622686648e0f 0x103a385c44d091d) (w 0x1392386c215094a 0x114424744e580de 0x1c4607286188e1f 0x1c4e1bb83790455)) (q (w 0x19da38ac1cf043d 0x1c5e3878677859e 0xfb238cc0eb0421 0xeec1d543ed8a56) (w 0x91c12184168777 0x106c12684188a57 0x1c76263851c8e37 0xf722e5c4010b95))))))) (q (q (q (q (q (q (w 0x1c86200871f8742 0x65622f81950889 0xabe22582af0865 0x12820cac19508b1) (w 0x1c8e13f802d0016 0xb8c02e82a909f6 0x8dc004405d85be 0xfcc27044fb8572)) (q (w 0x1c961c0849a89c3 0x1c9e13f802d04b1 0x17822f9c3fb0be5 0xedc204840f04d6) (w 0xe04159870284d7 0x1c0e30083868bc3 0x2ec32a47298422 0x199e06086668e57))) (q (q (w 0x304396c2610691 0x1c9c39184ee8e5f 0x1cc621282e08e47 0x1cce1d982470759) (w 0x1252363c6c7070d 0x7c4388473587e2 0x1cde0c781ec8e23 0x17ca39cc23505e1)) (q (w 0x1b1239dc24b04a2 0x171c108473d8702 0x50c05c81e88b8f 0xd2403682ba8e7f) (w 0xd7412d86d70e83 0xe5a3a1c37d0452 0x8c416f4745852e 0x1d2615282de8e8f)))) (q (q (q (w 0x1a4a3a5c3f907b9 0xfa42044693830e 0xfd438743e9850a 0x1d360c381a88e1f) (w 0xd961b483650455 0x13ae39384eb0c1d 0x13c4206426584ca 0x183e0e3821889e3)) (q (w 0x6ba3a7c17b0835 0x12340f447518322 0x1d560d884688ea7 0xc4618d83110455) (w 0xe123abc0350289 0x1b3a3acc35105ee 0x8aa3adc3ab048a 0x16f23aec32d064a))) (q (q (w 0xd122dec2cf04e6 0xe0436447418e82 0x1d861fa822a8ebf 0xd1a3b1c1d308d9) (w 0x80c24a4765816e 0x1a7e12d869e8ecf 0xfd424a81e107c5 0x63a3b4c25b0d02)) (q (w 0x1dae0f281e900d6 0x1da23b6c3cd0912 0xe8a3b4c69f0932 0x1da424d876f8802) (w 0x13be25084ee8ee3 0x1b020d7c185035d 0x4ac2364773877e 0xfc41fd83c30832))))) (q (q (q (q (w 0x75401180ae8eeb 0x1de61da85f28eef 0x13a3bdc2970be5 0x5433c477d81b2) (w 0x1dfe15c843a8cf3 0x1e0613c82710689 0x4823c1c3670da5 0x1e041884121811a)) (q (w 0x8aa3c0c2b30702 0x61c0f3478584e6 0xc443c087828f0f 0x138e271839e8f03) (w 0x88415384ef04b1 0x17416f802d0016 0x142c2a984ff0b76 0x2e14483850db6))) (q (q (w 0x65a016c4470cc9 0xd7c1c941818302 0x9661f9822a832f 0x1bfa277c44d0455) (w 0x1c2c11546db85fe 0x1c3c11546ff8c16 0x150e2a183868e17 0x86a387c2b30865)) (q (w 0x1e260ff8783839e 0xbba3c5c0c10d49 0x8aa3c6c2b70126 0x1e3e1f8873b0cee) (w 0x7b234bc3bd0d2d 0x77c1a347918316 0x112c15884930872 0x1e56111853a8f27)))) (q (q (q (w 0x10243cbc67d0715 0x1e6e17e838a8f33 0xe2a3b2c2b90ec9 0x19f420746df8dbe) (w 0x1c2a147c28f0cf6 0xc9c1b8467b86e2 0xaea385c399072e 0x118420b479d80de)) (q (w 0x114a20bc3f7091e 0x1e86234879f85a2 0x1e8e00980690011 0x7a23d2c14303d1) (w 0xd6435b47a7827a 0x7ec1ac86188d6f 0x163e0e0858e8f53 0x1ca23d5c0350011))) (q (q (w 0x8aa3d6c30d0382 0x18823d7c37306de 0x2f40f44621852a 0xb4416384328f63) (w 0x195a3dac3a10f67 0xd3c1c34657859e 0x6563ca81948f6f 0x154238ac1750e29)) (q (w 0xe9a2a8c165076e 0x17522ecc45f0bb2 0xedc28947958b86 0x1c7e1fc871e8a27) (w 0x1ed43ad82510455 0x11123dcc3a10802 0x130c29d818308e2 0x99c204453b8326)))))) (q (q (q (q (q (w 0x149c27b828504fe 0x15aa133c5210a5e 0x182c1a3428581c6 0x9b613682a08f77) (w 0x1ef611582cf068d 0x8523dfc1a503d9 0xb243c246078c0e 0x10ea3c2c34d0692)) (q (w 0x91411f47c1831a 0x10ea11fc2f305de 0xacc3e047c38566 0x1ef634587bc8f83) (w 0x152303c1b90c0d 0x5141f247c582f2 0x4940c881aa8f8f 0x12bc24e47518ea2))) (q (q (w 0x12be0b286f4893b 0xbc225dc4bb02a5 0x66a37ac251048e 0x1f1a3e4c4d70992) (w 0x122c22947cb87f6 0xd2413c83e28f9b 0x8cc3de47cf84b6 0xd22119c2f305de)) (q (w 0x1f4637182bb0592 0x16aa3e9c2c90575 0x1bf43dd47d5821e 0x54a37ec22706c6) (w 0x189412c47bb821a 0xce40ee83e284b3 0x19023ebc48f0922 0x12641a44641891a)))) (q (q (q (w 0xcfc24d47d987ca 0x77c3ec47db8796 0x124a320c6410926 0xf340ee849b066a) (w 0x6343eb87db0c82 0x111c21a843300de 0xf7c13883e4879b 0x1906022855684e3)) (q (w 0x9f42b887d780a2 0x4d43d9822b07ba 0xd223ecc251025e 0x623edc64104f6) (w 0xcac18b809b0476 0x8ac3ed85708477 0x94409781350f66 0x78c12d87d90932))) (q (q (w 0x6343d9822b027e 0x10d4219806f04a2 0x1e6614487988fb3 0x1f3a3eac7d50b11) (w 0x94411582710932 0x14408447db8f66 0xf8c004827d0476 0x96c19d872f017a)) (q (w 0x10d4219806f031a 0x19023eec2710932 0xf8c13e857100ae 0x1f74138840304b6) (w 0x1bc0c681df0432 0x1f643ed8465086a 0x8ac0948135025e 0x1f6612884330f66))))) (q (q (q (q (w 0x1cbc00481310475 0xc9c1be81250cae 0x1bc3ec8469031a 0xcba11dc433086a) (w 0x1f6e112865783aa 0x1b6a00cc09b0031 0x162c2b380830d42 0x6204dc5a70b56)) (q (w 0x1bc1308009024a 0x162e32685708033 0x2c3ac835509d5 0x16342c485910512) (w 0x134427a850b0b16 0xb7c283850309fe 0x26c2bc82f50462 0x94c00c874b0806))) (q (q (w 0x195c1208245065a 0x1084159823b0fb6 0x1ecc152817f079a 0x10cc3ec84690362) (w 0x11c42d84019886a 0xd641c3409b8b2a 0xb9c1df875a8477 0x90621986c90802)) (q (w 0xcfc1ee8275053d 0x92c2198499071a 0xf8c0f1818c85cf 0x96c13a8785067f) (w 0xe36125806f053e 0x175c13a833f0691 0x1bc1c683910cbe 0xb9c3d984350866)))) (q (q (q (w 0x11a200cc2410032 0x8ac1e386250256 0x1ecc00c83fb09c2 0x19042b840198cca) (w 0xb9e072856a8483 0x95c1f384f10b75 0xcfe14483e507be 0xe3621a853f08a9)) (q (w 0x11721c8c40302b1 0x1bc1a644f18a86 0xece1d083b28a07 0x55a2a1c3a10759) (w 0xe922c5c12b024a 0x193c22845918a42 0x8601080aa8b4f 0x1062227c5a7089d))) (q (q (w 0xadc11f45a787e2 0x1936145838a8b63 0x1242327c4010761 0x9dc0214657888e) (w 0x56a350c04d00aa 0x100c2f141138226 0x1d2e09f83e48db7 0x162a3c2c0130db5)) (q (w 0x74410f47d9827e 0x15e41bf857a8fb7 0xbbc35c80968fbb 0x1f8610481e88fbf) (w 0x8aa3f1c7c9041d 0xa7a149c2930532 0x104e13a824d0826 0xe223f2c60b0929)))))))) (q (q (q (q (q (q (q (w 0x10bc1d147e78512 0x1ec610087b08fd3 0x10323f5c1ff0431 0x137c31382130c96) (w 0x192e1c585170a22 0xf0c3ba85bd0be5 0x1fbe0e887ea8fdb 0x157214bc2970725)) (q (w 0xa042f947f18d62 0x1fce26e85ff0716 0x84c0af83fb0831 0x7bc100856b01ca) (w 0xb9c3f947f5892a 0xfc424a87f50402 0x1fce1e187ed05ea 0x15dc3fac1770fd5))) (q (q (w 0x1fb431b84630fe6 0x804081870a8fe7 0x125432d81790932 0xa441fb841f082e) (w 0x1fcc2bd865f0656 0x105e3ba87ed0786 0x18da385c4730b01 0x1dd41e0860b08c2)) (q (w 0x11860bc86408783 0x15d420a86d30e15 0x1d5410844158be6 0x3ac1c5851709be) (w 0x15dc0e884688eab 0x113424981ef0eaa 0x197c115855d0af6 0x105420c83f70eba)))) (q (q (q (w 0x17cc125828105ea 0x8ac14a8640882b 0xffc20886770ae2 0x105c2f9824b082a) (w 0xf063f683c10eea 0x8aa208c4c10a0d 0x2f41a344158536 0x94412285ca882f)) (q (w 0x63400387c68eab 0x10ec3598119022a 0x1f2a3bac3a10802 0x46408a818d000e) (w 0x1c7c35983bd075a 0x1c7e1d0840107ca 0x8ce11e83810465 0x10040a281150e66))) (q (q (w 0x1ac03380390742 0x6323e3c00500de 0xac4219844b0b7e 0x2411b825b0456) (w 0x1f1e01c83a10f8e 0x2b42bb82890fe1 0xdf416c82190af6 0x1ee415886830866)) (q (w 0x8b41d0825b0456 0x4cc097857f0af2 0x4400a86cf077a 0x78c2b98239046e) (w 0x1f1c0c381dd0bda 0xb6601c83a10802 0x1a0e11c82b70011 0x10ec29f84fb0ddd))))) (q (q (q (q (w 0xb661d0803905b2 0xae427dc2610011 0xce01987d68ddf 0x15ec2bb8165067d) (w 0x1ac1a3837d0432 0x4542b880330012 0x121c2bf81250246 0x10ec36e83f10912)) (q (w 0x92439986ef0866 0x8b41138243046e 0xe8420082d907be 0x1ac03382328067) (w 0x46c0044233800a 0xac4219844b0466 0x8ac29f83df04c2 0x100416c82710066))) (q (q (w 0xabc38f40338742 0x46e1d082290a7e 0x1a0c08d87610db9 0xcc39083a10472) (w 0x8a415886a68237 0xbe418084b68467 0x13fc39382df09da 0xa34204852f0aa6)) (q (w 0x4bc15280510aae 0x9d41fa857f0dba 0x8ac13184e104fa 0x8f41da80110466) (w 0x160c11685790d9e 0x1004019872107ce 0xd408d40118742 0xcc1f280110caa)))) (q (q (q (w 0x1612008c3a10802 0x48c3eb411b88e2 0xf940a080310ae2 0x1ccc12482430066) (w 0x8ce1d084010022 0x1b7403584870695 0x8f615c84330876 0x22124c3030a11)) (q (w 0x89c11b8233047a 0xe8401987210022 0xce12286ca8023 0x8ce00883a10802) (w 0x8cc11ec3bf0d9d 0x441d084010d06 0xeb400b87748467 0x441d08401077e))) (q (q (w 0x1004115827104b6 0x98e1d080110892 0x17b4157c4710ae9 0x8cc21d8263046e) (w 0x8f2119c5850742 0x1a0c0378009046e 0x10041198433086a 0xf32119c0110742)) (q (w 0x8de1d084010d9a 0xe8420086cd0021 0x9c4019822a847b 0x1004224818d0d66) (w 0x8cc00380030742 0x6411e8011046e 0xce00883a1047a 0x15c409181270fad)))))) (q (q (q (q (q (w 0x8f60a080310c52 0xc20086ef07c9 0x10ec00882370466 0x1c82131c3a10066) (w 0xefc1d68039047a 0x4411b823304c6 0x1b2a11ec4010742 0x8f41f9822b0c4a)) (q (w 0x1c841df83ad0246 0xcc29f82630072 0x100400882370466 0x100436840118742) (w 0x4600885cb0742 0xfe2019c34f0929 0x46c2ba423384e2 0xbf42368582846f))) (q (q (w 0x71c236423d85ea 0xbf4181856484c7 0x15a417f85ae84e3 0xc342b142d984e2) (w 0xc342ae42f98b4a 0xb6417c85a88603 0xbb412386be85b3 0x6a40338190848f)) (q (w 0x100c24d433f835a 0x5060a081588813 0x12de112869d0a69 0x15f4276c0110b01) (w 0x11a416882588a13 0x4a40ad425988da 0x8c434c453f825e 0x155c076857a8ac7)))) (q (q (q (w 0x15a61fa849481db 0xe622d2c3610be9 0xa241c545a98cba 0x894114832e8b97) (w 0x1a0e16a87cc8c4b 0x13822dcc3810b71 0x3b42bb44e187f6 0x1ace07d87148d4f)) (q (w 0x1a5a138c27105f1 0x112c37242f987fa 0x14ee213853a87fb 0x5022d3c3fb0b4d) (w 0x3943d441418806 0xd8e1b187928d2f 0x1da2366c37d0dad 0x3ac3d646d186ce))) (q (q (w 0x1b961b387708daf 0x155a377c231074d 0x51238ac57b0202 0x5161ef83dd0072) (w 0x160a2acc28d0ab1 0x1c7e1da83b708d2 0x174a119c23307bd 0xb2c17743df887a)) (q (w 0x1c8603280968597 0x10a393c37d0691 0x1940f3473384fa 0x1da61db845a8ec3) (w 0x140e05f850303cd 0x5621c8c13f0721 0xacc35c4217842e 0x1dd605e83488ee3))))) (q (q (q (q (w 0x36407186ab0aad 0x22071c0e50aee 0xf8a08ec623023a 0x7923b7c3e10ede) (w 0x4c0d54793830e 0x12423d4c1870e9a 0x1f7424d444f889e 0x1eb62ae8303061a)) (q (w 0xbbc17982450cb1 0x1134167846a8cb3 0x934125846c8f73 0x1f2e19580988f8f) (w 0x61c22947cd862e 0x1f76088815a88a7 0x6b22eac6610ba9 0x3ec35546618232))) (q (q (w 0xdec1ed834a8fdb 0xcbc03482250876 0x29c175838f0132 0xdee3d186d4814f) (w 0x1e7c053849b0286 0x7f4131846905a2 0x6ac094811703fe 0x70c091821f03c2)) (q (w 0xe3e2378580814f 0x6ac2c2814306f6 0x1b561be857a86f7 0x10f42ea47f186b2) (w 0x15fc21b87ad076e 0x2420c87a30112 0xe341ce83d10d4a 0x160c1bd846f0b02)))) (q (q (q (w 0x4340ff8585014e 0x15f40948123022e 0x7840e181ab0232 0xdee0608008814f) (w 0x6ac05381ed00ca 0xe3a053c1170386 0x7fc2c280a70e9a 0x7fc2df40a78386)) (q (w 0x1e843b940a7814e 0x38c0e7855c871b 0x38e0fe856b01be 0xe942bc839d0e1d) (w 0x115e21e845705fa 0x75c2b885e902b1 0xea2387c1770bab 0x442be839d0462))) (q (q (w 0x176118805c8ee7 0x642c1844108ae 0x43c39285790ee6 0x1604008857d0e1e) (w 0xf9c242846f087a 0x29c2b981ef0832 0x148427f855302ee 0xe24286854f0a16)) (q (w 0x15ec1ac80e30502 0x7f42b581ff0b0a 0x1164220805c88af 0x11bc392857905fa) (w 0xf0c1de85830afa 0x13fc2e18457076a 0xe24285850f0aa6 0x7fc2c283590502))))))) (q (q (q (q (q (q (w 0x15ec07181fd0ad6 0x155c145805c88af 0x11040de855d01f6 0x153c2e1848508be) (w 0x1434287855309fe 0x15e417e83870a16 0x160c237857d0e4a 0xf0c1de83e7043e)) (q (w 0x107420d83b50266 0x29c2b981ef08ae 0x15ac0ff858506b2 0x15ec071817703fa) (w 0x16e42bc445787f6 0xed41d3822d0462 0xee41d2445988da 0x1f0c038839d0e0a))) (q (q (w 0x1ef405981df018a 0xacc18f831b0aba 0x16040f7805d0af2 0x6d40c0407185ea) (w 0x1574085800100e6 0x4ec35580fb0972 0x54c01586410092 0x17c155400183ae)) (q (w 0x1cc26382c5018a 0xe7c118855d0a3a 0x155c1d283a701f6 0x57c0b384070fb6) (w 0x11e41f580710002 0x143c28682890932 0x154c28b84ad0982 0x74422c82f509fe)))) (q (q (q (w 0x43c3f3850b0a42 0x11bc2c084030ae2 0xd6422b857f01c6 0x7bc2bd81fd0ad6) (w 0x29c2b981ff0b0a 0x121421e871e8003 0x116417a80010f32 0x43c237858103a2)) (q (w 0x142c29084030ae2 0x15cc3f3850d0a9e 0x15fc07181ef014e 0x7fc2c2835908ae) (w 0x62bd81fd0ad6 0xe94184830509c5 0x160c1db851307d2 0x144429086270002))) (q (q (w 0x43c14487e70a16 0x38c23784030ae2 0x7fc2c2857b06b2 0x115c2bf81fd0ad6) (w 0xfa2000c0a70ae6 0x15742758763076a 0xbfc17b82fb0b06 0x8c400582f505fa)) (q (w 0x154c31387250af2 0x1f9c285851108de 0x15ec1ac80e30512 0x7f42b581ff0b0a) (w 0x15f400084570afe 0x12623784ec8003 0x60ff85850002 0x17e234879f08d9))))) (q (q (q (q (w 0x6f418180830b81 0x72408881ac80e3 0x29e223846880e7 0x3160bb83c30b4d) (w 0x18d2071c2950455 0x19641a3411187f6 0x6061c082b30d16 0x6d6121824b0b71)) (q (w 0x83a155c13f0c8d 0x108c1d242c58976 0x59410943b988b6 0xfae08b81ac87d3) (w 0x13a203c4c50a79 0x1d5a029c053025a 0xf741f186d10806 0xf8e1688330825b))) (q (q (w 0x108e1fd83f10e9d 0x1c62111c3510445 0x7d40fc44578382 0x117c2e2820e83eb) (w 0x9ae135838883f3 0x11e60a9802b0275 0xd461aa835109d1 0x88a25cc3090d51)) (q (w 0x14fc1d6422386aa 0x6de0db84a2898b 0x189c206847f0711 0x11fe26e85ff09b6) (w 0x1912263c1430c25 0xae421b44e38572 0x1436195846a89d7 0xa4a085c10b07d9)))) (q (q (q (w 0xdbe1cc839506de 0xca1dec3bd0b4d 0x17fc206838907ce 0xce26d84dd0c4e) (w 0x145204ec0750139 0x9402a43ed87ea 0x16e613a869c8a7b 0xe522e0c37d068d)) (q (w 0x18da2e2c7450642 0xc8c1494635887a 0x124a354c395072e 0xa242e84705888e) (w 0x123c14087008e1f 0x1c0617a843d0726 0x14d238cc71b0fc9 0xdcc32f474f8cbe))) (q (q (w 0x1b621b9c3970732 0x1d5e196875d07ea 0x17ba3b1c3a10799 0xff407144cb8996) (w 0xfc41fd841b0e36 0x1dce037818c81c7 0x106a3d1c44b0925 0x1c5a3d6c3f107f6)) (q (w 0xd7c1cb83950b72 0x1c5e1b883948b73 0x10523f9c1d30a19 0x4bc1c64295852a) (w 0x138437f438d8256 0x1fde0448008882b 0x11b23fcc12f014d 0x18da3fdc2f5076a)))))) (q (q (q (q (q (w 0xd842a247fd869e 0xf161e2822a8a8b 0xe523bfc1890efd 0x3f435447ff8cbe) (w 0x11341e5874081fb 0x96612c84188d53 0x1812400c1bb0421 0x177c120480388f6)) (q (w 0x145c0f784f88bbf 0xa2c09f838b03d2 0x13e62c380bd02be 0x85426e85ff0c99) (w 0x57c27c85770376 0x160a27cc5830482 0x3642ef84f905fa 0x4f408e44f98212))) (q (q (w 0x476320857102b2 0x47409185bf0351 0x155a08ec55709f2 0x47608e81c909f2) (w 0x1ada27cc20903cd 0xbf42b9856b0376 0x3642bb85830b0a 0x22326c11d01de)) (q (w 0x201635782090f4a 0x1ea400448078c46 0x11bc40385810182 0x50c3f048078c46) (w 0x201e40385849013 0x193608e864d01de 0xbf40d886b70ad5 0x19342c185850aee)))) (q (q (q (w 0x15ec06c811d01de 0x6ac046837a823b 0x4fc2b8437b8c46 0x11fe23f82128c9b) (w 0x15c2326c6410c99 0x3bc32686410c8e 0x13fc3a4834a8c8f 0xe2c30e850b04ae)) (q (w 0x2b422486f88c3b 0x8240f2464d88d6 0x202e11886328e93 0x15fa406c0230159) (w 0xbd43ae800b07e6 0xf941f0842f08d6 0x42a217c42103c6 0x12140d9816104d2))) (q (q (w 0x84c06383890fce 0x12b42ff854f0d22 0x14a4293852309be 0x1d242f4810f0752) (w 0x10ec21b839d087a 0x1242be8231085e 0x7ec3f880b303ae 0xd041c785850ad6)) (q (w 0x754063c5850686 0x191c08e80d90ae6 0x9a61e3846c8217 0x96c1a0c75d0456) (w 0xea622484310696 0xbd41e1800b0afd 0x13e41d4846b08d2 0x15f4118846f0b02))))) (q (q (q (q (w 0x42c323811d0092 0x43c2f185708753 0x1240cd857d021a 0x15ac34884d70992) (w 0xea40d884f902fe 0x42e085864701b2 0x15ca1d4c3590ad5 0x42e32383a90216)) (q (w 0x8bc17d82870d31 0x42e0858584845f 0x22218c6af0011 0x7341bd4485811a) (w 0x2409083a286f7 0x78c060834307ca 0x734311837b030e 0x42c0e68623100a))) (q (q (w 0x15ec2bb811d0c8e 0x47610b81e88217 0x472090c1cf02e1 0x17a412b81e5085e) (w 0x154c022827f0ae2 0xa2c11883890a16 0x124237857d0b02 0x161400083a90aae)) (q (w 0x3c406c81d703a6 0x4842bf411d81f6 0xa2c02285130ae2 0x155c02482fd0afa) (w 0x161400085830752 0x47607d80f1023a 0xec2085c57b0216 0x1d741344121877e)))) (q (q (q (w 0x5c6084836906ca 0x1494282861f08b1 0x8c40d084cd099e 0x9e40af862c842f) (w 0x16f43ae86970016 0x85c03e864d05ea 0x242f4801b021e 0x8c40c587e11012)) (q (w 0x11bc02485810afa 0x5c407780c70ad6 0x42c1a780d903ae 0x15cc2bb858502fe) (w 0x19040af85d4818f 0x15ac26f80ef042a 0x6ec1c386b70a2e 0x15cc063858305fa))) (q (q (w 0xd3c06c85850aee 0x3240f340c78216 0x11bc2c240c9819a 0x13e20b8c581019b) (w 0x31c064c0c9066e 0x4ac2ef40c78216 0x7542c1421781de 0x85c2b586b705fa)) (q (w 0x31c0d885850aee 0x42c06485bf01b2 0xcba063c57b023a 0x11ac23482cf04a2) (w 0x42e1e3822a8193 0xf0c08ec1790839 0x18c42c7855e842f 0x18c4329856084f3))))))))) (q (q (q (q (q (q (q (q (w 0xdee041855c8687 0x1021d4c16d0fb9 0x1c03a80d707ea 0x1063828495031e) (w 0x63c37c80670159 0x75433284b5089a 0x1644285442f8046 0x1174321838688b3)) (q (w 0x136426e85c30bfe 0x13e60e481aa895b 0x125421e834f09e1 0x1040f345138922) (w 0x4241b58201017a 0x125419b81e68083 0xf0c0bc84188a47 0xa24325454f8932))) (q (q (w 0x15fc305855f82ca 0x10bc1e082f5065a 0x10be2b880ef01b2 0xbec17b83570965) (w 0xe2c3f381b303ee 0x137c2ff85e70426 0xa2420685390a6e 0xf9c1e0857f02ca)) (q (w 0xe2c1da823c83ef 0x189c2ff823d881e 0xa2410984db09ba 0xf042bf81d502ca) (w 0x10bc0fb852303de 0x15ec2bb85730ad6 0x31c06c804101de 0xd2a020c5710932)))) (q (q (q (w 0x125426a840d87a6 0x80405e849303ce 0x12ce3d8842f86d6 0x59414480330bcd) (w 0xce2b981bb0afe 0xbf426ac55f0afd 0x160c019848d0a73 0xed4140811c8b1f)) (q (w 0x170c2ff845f0716 0x6ec10884d909ba 0x163a08ec2fd0932 0x1c0a2c7c57107e2) (w 0x6ec29c8211069e 0xd3c325453985fa 0x16340b282890c32 0xbf401981ef0a72))) (q (q (w 0x7bc08e40338b06 0x15cc17e81bb0a26 0x3642c780330b06 0x4242bd85770ae2) (w 0x126406380410966 0x1254324840c8067 0x80405e84930e0a 0x1b0a020c7b106d6)) (q (w 0xf1c277451382ca 0x1d74277c46d08d6 0x163e0e683f50b1b 0xd9c16a81cd0681) (w 0xf821a0c4950922 0x1fec1c543e184c2 0x137431385ff081e 0x594144821309b6))))) (q (q (q (q (w 0xf8624c83e08b23 0x7bc2c8854f0afd 0x73406c858f0682 0x2341f543418ae2) (w 0xd042bb43eb839a 0x188c02081090af6 0x31c16e8033039a 0x45c00442dd8932)) (q (w 0x188c0608485035a 0x12160a180088683 0x188c1a081e90d5e 0x153e37b80088683) (w 0x158a2c7c0c103be 0x464028857d0502 0x2417e80310246 0x7b403e80a50b06))) (q (q (w 0x61c3a687a90356 0xf92018c62301b2 0x1abc08c83a309f6 0x7743118499035a) (w 0x12341f884d4814b 0x160c00482fd07c2 0x31c0ee80a5011a 0x29606c86230932)) (q (w 0x29437b848503d9 0x15c41a0858f0062 0x12cc08485770c46 0xcc24c80c705ba) (w 0xc601981c90af6 0xce289867d0fcd 0x179a052c1650aed 0x15e2063c7e70c02)))) (q (q (q (w 0xc601882dd8702 0x15fa1a0c4990e31 0x13560b284858782 0xf342be839d1015) (w 0x135c2c085210ec6 0x7c426a821308e6 0x8dc2ba85730ad6 0x904077857101b2)) (q (w 0xe1a2b1c0310af2 0x10f429c85ff0ffa 0x844302858509ba 0x7c417e81bb0d6e) (w 0x160c2bd85730aea 0x158c12080ef0ad6 0xc42bc857101b2 0xc42ba45638aee))) (q (q (w 0xbd41da828e8bab 0x15fa2efc4b5014e 0xdac22385df0c6e 0x4242ab84d50b02) (w 0x73408d847301b2 0x177e2b885630baa 0x7c4242c5910909 0x46c2ef80ef0ad6)) (q (w 0x7342b880d90baa 0x1de22b1c57b0ac6 0xe2c2bf81950502 0x170c2ff855f0972) (w 0x13741a7835706a6 0x18642c2847309b2 0x7c417e84710426 0x904077856b0b06)))))) (q (q (q (q (q (w 0x15e42b1857501b2 0x8aa0cac0310ae2 0x38c2c0435387fa 0x15fc238858508e6) (w 0x57c0b281630aae 0xc42b88575032a 0x1d5c25a40318af6 0xe04018857681c7)) (q (w 0x65601f875c8063 0x200a1abc03f009d 0x9dc08544838906 0x4bc2248055009a) (w 0x14a25cc46d08d6 0x1d7436c827d04ea 0x13213ec4b5065a 0x1be22afc0230246))) (q (q (w 0xb4e05780a905a6 0x157e01d855f0e99 0x158e0f3873f0bd9 0x1bdc0d6800f05a5) (w 0x1e84360400f811a 0x734011862b025e 0x1756226846a85a7 0x16322efc3c308d9)) (q (w 0x4a419f458d839a 0x29a19fc46d096a 0x6ac0d681910252 0x2401e80d30146) (w 0xde40e6833f0d5e 0x6b409380a8807b 0xf601e80750112 0x28e05d80b70011)))) (q (q (q (w 0xf2093c1270359 0x163435780a3039a 0x6462568214807b 0x153a256c4990c41) (w 0x8c3e2454f8c2e 0x178e01d804e8b1b 0x12b41f8871b06a5 0x4cc09283ac86a7)) (q (w 0x7ec23f43ad8932 0x1d6402e447f81ca 0xbd428084f70bfe 0x75425c84bd097e) (w 0x7a400d813902a6 0x11fc2b580bd0ac6 0x15f423785810512 0x96225ec5850092))) (q (q (w 0x12640bc83c303aa 0x15f408784bd0afe 0x15cc2c286410092 0x132a25ec5790aea) (w 0x4e4024857d021e 0x2f40f381e902fe 0x160c17e86970ad6 0x15e42ba85730b0a)) (q (w 0x12f60188571097a 0x15ac24a80e503ed 0x6420fbc0bd066e 0xbf40dd856b01ca) (w 0x2a20c8c5830966 0x9f40c7806100ce 0x7dc0f381d50046 0x15c42bc86410322))))) (q (q (q (q (w 0x1992030c5730062 0x111c32b83f50eba 0x12f403085748323 0x188c2df854e80c3) (w 0x61421841f7839a 0x15ac39f80bd03ce 0x16142c182fd0d2e 0x220fbc1f70af2)) (q (w 0x188c020800f098e 0x2343fb400f839a 0x61c0a184f90083 0x3941c544bd8f26) (w 0x12cc29b856b0bfe 0xfc42bf82890a26 0xbf425e844f07ce 0x7dc2bc800f0b06))) (q (q (w 0x1842ba80310ae2 0x7542ef400f8702 0x12641f986e080c3 0x7dc3ae806083ef) (w 0x154c27f805c87e7 0xe1423d845c8967 0xaf4259850b0a82 0x1074140829b0456)) (q (w 0x8c408785d9076a 0xbf423780490afa 0xfcc15ec5830376 0x15cc2bc84990b0a) (w 0x15fc0b1855703ee 0x131e0af857102ca 0x1eb41f8829b0fc9 0x57c2bf8557098e)))) (q (q (q (w 0x15c4007816302ca 0x132e08786ee898f 0x13e60dd82fd08bd 0xe3a0a8c151074d) (w 0x131c2ba8585097a 0x12f41f8844e874f 0x5942ba857f09aa 0x3c2b884c7074e)) (q (w 0x65425c400f8702 0x19040ea8023009a 0x11fc237856b0b02 0x14220cac5850512) (w 0xbf40fc846f076e 0x18a41ee41f98376 0xfc1a58053085a 0x1e7c05e836504b6))) (q (q (w 0x11b4104832d0eba 0x5f4095812f08d2 0x15fc0fc8583032a 0x16140f785710932) (w 0x11841f9864080a7 0x15e42b980530ae2 0xac24f40538062 0xb1402d853b010e)) (q (w 0x15f408785ef033e 0x10fc22085810022 0x136426485c308ba 0x6ec17e820f09ae) (w 0x7bc2b880530b06 0xae2bc85730b0a 0x15fc0b183f30aad 0xac0af857102ca))))))) (q (q (q (q (q (q (w 0x15fc2ab81f7057a 0xac0af816502c6 0x15e42ba85730b0a 0xae00785710932) (w 0x189c2ff81d50479 0x14e426d84dd0b06 0x15fc07282890426 0x7bc2bc85730ad6)) (q (w 0x47432040538402 0x15cc2b5858301ca 0x14c1e0811d8af2 0x14e10081ef0ae2) (w 0x15fa0bec2fd0e51 0x135408e419582ca 0x15c41008053032a 0x6c4063405383de))) (q (q (w 0x3c0298574823b 0x15a015c3810056 0xf841d1838d0c52 0x157c169803b0466) (w 0x15fc2c880ed0046 0xfac00481ef0932 0x3c01581cd0c46 0x6a2029c0310ae2)) (q (w 0x11a4192812308a6 0x12641e1806104b2 0x8240158053039a 0x1a941c74053801e) (w 0x188c05e80090b0a 0x201a030c1c90d5e 0x15ac07286b70362 0x1842c182fd0b0a)))) (q (q (q (w 0x14e01580530af2 0x15ac07281c90909 0x155c2c6857e80c3 0xe2c140828b0512) (w 0x39410984dd0bfe 0xef42be40ed8ad6 0x163c305861d0462 0x8c02a82810536)) (q (w 0x5940b1857f0aae 0x160c17e80ed02be 0x724072862300c2 0x8040f785790ad6) (w 0x3c018857100a6 0x3e1c085750056 0xae23981910b01 0xf9c22e85c90a25))) (q (q (w 0xdac2498495087a 0x1252029c2fd0376 0x14c2bf83f106d6 0xfc41a040538ae6) (w 0x160c029857880c3 0x17fc3db849280a7 0x84430284dd087a 0x14c2b580e503e2)) (q (w 0xac2c181bb05fa 0x15e42b885730236 0x46c007402b801e 0x195c1f8857e80a7) (w 0x7c423985810b22 0x73401e856b01ca 0xafc16f403d83ae 0x103c29784ff0966))))) (q (q (q (q (w 0xbf414483b70016 0x1c442b5400b8462 0xfc424a834f06d6 0x15f417e800b0afe) (w 0x15fa076c5810022 0x3b40af816500c2 0x15c401e858308e6 0xac00785790062)) (q (w 0x6c413e402b80a6 0x202c29484df041e 0xf342be839d0c82 0x15cc23985810022) (w 0x3c2bc802b03de 0xc42b8805309aa 0x11cc07185808063 0x3c0298031039a))) (q (q (w 0xb140ec87e28063 0xedc2bf85a702be 0x43c11885d9076a 0x11cc2c080110afa) (w 0x160c17e85730376 0xd2c04484fa807b 0x1fa421680a30356 0x51431b81c90d5e)) (q (w 0xfc4008849906d6 0x75c005857f040a 0x1862c080110afa 0x58c2bf83530aad) (w 0x1604030815f02ca 0xc42c1803d08e6 0x3c2bc85710932 0x3e029802b03de)))) (q (q (q (w 0x10d2015c4990289 0x3a018c4330ee6 0x2ba007c57b0702 0x11c250403d824e) (w 0x1861cf851f00a7 0x164a007c00f0aed 0x5d432040a388e2 0x3b6142855681c7)) (q (w 0x16da093c0450ae1 0x16620c8c47308e2 0x6460c8859b08de 0x3c2b886b30c81) (w 0x15f40058582801f 0x1572005c57f0af2 0x37c2b540eb81d6 0xfc417c41958aba))) (q (q (w 0x7660bb87ac839b 0x8ac1d1844b0c6d 0xef41f8802b0c16 0x41425681d90536) (w 0x1c2c2ba402b843e 0x8640ba810483b3 0xe0c00781f78436 0x8c41db815083f3)) (q (w 0x1604008857d0016 0xe2c28584730a42 0x160c2ba857f0512 0x5dc015400b8af2) (w 0x70c0fc80010016 0x3c2ae8583061a 0x461c08383029a 0x1a8c015c3e70db1)))))) (q (q (q (q (q (w 0x160405383b5078e 0xe2c28884730c4e 0xcfc2bf82f50512 0x42ba8011018a) (w 0xe0c0a681c303f2 0xe0c0a6800f032a 0x86c07a86408023 0x15dc00882030386)) (q (w 0x5461db859e8023 0x5de0e180e30431 0x7e60ba80f50fb5 0x19040ba80f5043d) (w 0x410342338386 0x5de0bb83830466 0x155c074c0e90ab9 0x440bb8576840f))) (q (q (w 0x1ecc1e3832e8023 0x1a320bbc0a7096a 0x1394032879107ae 0x1b2211ec0990467) (w 0x51212cc20b0022 0x1e720a2c3fb07e2 0xdac20b81e70dfa 0x8fa13ec105017a)) (q (w 0x5e0d682f3002e 0x1d42142c7b30db9 0x50c1f2429b89ca 0xb160e187f4857b) (w 0xbbc17982450665 0x18fc1658450848b 0x183c09782628597 0x7e42ab426383fe)))) (q (q (q (w 0x1e62074c19501d2 0x1c7c17a82510056 0x3a422380a7096a 0x15f40e380c50afe) (w 0x15d404f82590e16 0x1ab40ca402b846e 0x53c0ed40c581b2 0x5fc20780b3074a)) (q (w 0x189c1a6839d03de 0x124421b84a90a42 0x142c28884fb0866 0x24c04a843d0a2e) (w 0x5c36f838b07ce 0x2c15982890f32 0x15fc1db830d0aea 0x82c00882370d8a))) (q (q (w 0xac2c182590afa 0x70c11b809f018a 0x1eaa005c5750e16 0x79c0f281ab00ca) (w 0x5e0c387a90002 0x70c005838302e2 0x5d4188827c8057 0x86c3f586d104c6)) (q (w 0xe0c00b83a303fe 0xa3c0ba8556802f 0x4400b8583076e 0x3643f5815f0416) (w 0xb142bf81ff0436 0x15f404f800b0056 0x98c2c1401784b2 0x2c00b82f5061a))))) (q (q (q (q (w 0x2e2ae81c30056 0x5e0e287ed0c81 0x2a015c167051d 0xcf43b7400b802e) (w 0x27e1c08770802f 0x16e2059c0670ec1 0xfd409640c586fa 0x4b61db828e81d3)) (q (w 0x19020a7c2310af9 0x11cc2ba41678202 0xe643748330838b 0xe541918744838f) (w 0x7961af839683b7 0x1e52105c1850011 0x3b42bd425985fa 0x2c0b3857a84c7))) (q (q (w 0x1b3432e86be82cf 0xacc1a2427d8566 0x59e0b38570851f 0x15c40b380e3043d) (w 0x15ac06d855681c7 0x70c07140db8aba 0x15ec096855681c7 0x5ac10f412d8b06)) (q (w 0x38e20480e282cf 0x24c21b82d10489 0x62615b878d0312 0x15da0e1c0930c35) (w 0x2940a940eb81d6 0x87e2ff85ca814b 0x170c2f3815108bd 0xe2c28b850f09be)))) (q (q (q (w 0x61c2ed866c82a3 0x5c424d823d048b 0x1f3c1fc4171846e 0x30413081430ede) (w 0x24c2ee423d8746 0x8f400442c5830a 0xb160b882c5047b 0x624169c78b0011)) (q (w 0xb160b88383058a 0x15742bb81f30dad 0xd1405d834f0aea 0x62400482610caa) (w 0x64407183830566 0x6ba0b8c2c502e2 0x6260448623024a 0xb4a0c8c171047a))) (q (q (w 0x8dc0b881910312 0x6262ed81ae82e3 0x20320c8c2610fa1 0x1cfc00441af8392) (w 0x7ce10081e7030a 0x155211ec0e30aed 0xedc2a8802b0382 0x156c0e081508057)) (q (w 0x1572015c02b0ace 0x15f40a8c5510382 0xb4e1f38496858b 0x59430c834f0e5d) (w 0xbe40f787a485f3 0x191217cc23d0ae2 0x152199c34f00d2 0x69c083812b0262)))))))) (q (q (q (q (q (q (q (w 0xe2c08682810666 0x13742e785ff02a6 0xac109861909ae 0x79c09c81ef0402) (w 0xbe4004818503da 0x5940b8838301c6 0x22015c571047a 0xcce0608131817e)) (q (w 0x38c07583010056 0x64600381908057 0x137219fc20b03cd 0x7bc109821f843e) (w 0x8f40b282f9067e 0x4c406082f98ae2 0x2442bc413185f2 0xf40d7810885f3))) (q (q (w 0xbbc15686f90392 0x50c0f687b10322 0xe0c07182f9048a 0xbf417a802b02e2) (w 0x173c3dd403d8262 0x84c0e484d7034e 0xcfc0f681ef0272 0xf43fb8009030a)) (q (w 0xac2b8823d02ca 0x7cc2b5402b8666 0x8f401580e502e2 0x42605c856a807b) (w 0x4242b580b50011 0x8f401580e5007a 0x12ec109402b8afe 0x15dc18082c4807b)))) (q (q (q (w 0x1b1a084c57101c6 0xd341a482a5069e 0x2442bc82fd04c2 0x103a084c07d0212) (w 0x59414481318f2e 0xacc14d4191876e 0xbf42bc81a785de 0x6be2b8819105ea)) (q (w 0xd3c1b5856d0c31 0x15dc0d7857c8393 0x42601580e30212 0x3942b5836b0e59) (w 0x5c407181090aee 0x1d407780a88213 0x6be0c885708153 0xbf42bc81c30011))) (q (q (w 0x15e20d7c1af05ea 0x72417a82fd0f1a 0x11cc2da82b9068e 0x5c40d785970012) (w 0x8f40b281090056 0xdac3b241af8ae2 0x394004856b03b2 0x5c4084823d035e)) (q (w 0x6442bb41098056 0x5c62be80e30ae2 0x15e40d380910ab9 0x5c417a82fd061a) (w 0x2ec2b5402b8056 0x2405b856a8177 0x15dc01580e50176 0xae2bf80e30212))))) (q (q (q (q (w 0x1b6a05dc3cf0929 0x102401540e5834a 0x42617385768057 0x160a0b8c36b068d) (w 0x6140c4402b8056 0x64628d822a8313 0x69e1ff816f0fb9 0x10ea0d7c7a7067d)) (q (w 0xaa036c06b00da 0x5442bf41c38d8a 0x35e05e80d682a3 0x1f420e4c22507d9) (w 0xd220f9c0070182 0x191211ec25d0182 0x9841a2425d856a 0xb161bd85788537))) (q (q (w 0x19ec32e82b30d99 0x10c02742e7861e 0xc3612182ec85f3 0x40a187c3430b0d) (w 0x81c2bd41038122 0xfec1e1841c840f 0xcfe1e186c08667 0x59a1a0c2990731)) (q (w 0xa6435a4167839e 0xd4e11a85ea8687 0x2aa084c1090af5 0x1c6a1bdc0750116) (w 0x6421c6c3f107f6 0xa242bf419187f6 0xe9604a8738871f 0xd02107c165041d)))) (q (q (q (w 0x3742b543418202 0x1c3206ec5770aba 0x1af420f428d851a 0x101408a8120874f) (w 0x9ee13d86408243 0x3862b580e10aad 0x1f921ebc39d08b1 0x4ac3fc43dd87e2)) (q (w 0x1e1c01a879287c3 0xb161628572806b 0xc1e183830b09d1 0x4f406087bf02a9) (w 0x14272823e8617 0x2ac2de805687cb 0xaae20182aa87d7 0x84c28981ef05a5))) (q (q (w 0x145c28884df0c4e 0x84e14481650716 0xb4e22284070305 0x1f720fdc1fb07d1) (w 0x1940f643ed8932 0x1960c281ab030a 0x16721f9c1cb0355 0xa440c843f98022)) (q (w 0x1dea0c8c2250452 0xf042c143c5878a 0x101620882e487ff 0x1c5a187c279061d) (w 0xfc420a44078a6a 0x2bc009809c8823 0x8c2fb81370162 0xf0c19f817903aa)))))) (q (q (q (q (q (w 0x1b3c12183aa813b 0xcfe24c84c48487 0x11b21d5c4990add 0x1df21e1c1ad0cf2) (w 0x1ebc0ed44158036 0xb5c03d41db896e 0x1076007832e80f7 0xd0a037c06f031d)) (q (w 0x3f41b883298652 0x4fe09f81108687 0x1dd20edc0f303b5 0x198c1ca437184b6) (w 0x10d617f838a883f 0xb7c11082a70e45 0x142c2a984ff0966 0xb9a110c2310716))) (q (q (w 0x5940a942a7862a 0xfa4252851282a7 0x10fe1b5877485cf 0x17ca220c695053d) (w 0x2b2222c7ad025e 0x17dc15d806900c6 0x894014875d03aa 0xd4a014c3c7044e)) (q (w 0x3cc1cb4063844a 0xe341ee40ad86ea 0x109c215824881e7 0xd4e00f804e8493) (w 0xee629485490771 0xf7618b850d0131 0x1072213c4030e95 0x352175c2eb0f96)))) (q (q (q (w 0x10c100836b017a 0xdac06b404f809e 0x13c083804b0402 0x4dc2b8864102ea) (w 0x17c12887c7044a 0x340d2818704a2 0x89c03c81a301ca 0x9a40c2820b011a)) (q (w 0x15ea025c37d0346 0x81c355804f81d6 0x84c2bf407981b2 0x8ac384844d05ea) (w 0x442c2869f0c16 0x161420884990af6 0x3942c0857108de 0x2341be80790096))) (q (q (w 0x61c10583a30346 0x441df864e8023 0x461058015034a 0xd2432483cb091d) (w 0xf641a6404b868e 0x32424582bb03d2 0x5a025c04b0f72 0x124a00bc0c9090e)) (q (w 0x78c00b84950d52 0x126c2df804b03be 0x2340d18185030e 0x5e1058011012a) (w 0x1ebc2a580f70ffd 0x8ac3e381968097 0x16fc3a1865f0e12 0x5c0088095030e))))) (q (q (q (q (w 0x262008c20b0346 0x8f200bc3110eba 0x11b423480170d06 0xe040d7830b025e) (w 0xc0c281870182 0xc04c81a30022 0x1e62b881850022 0x4400180c1035d)) (q (w 0x1264345408d8ae2 0x440ef813d02ba 0x11a400b8649034a 0x6140c3812f08da) (w 0x68c03c80910006 0x5542b8808d0022 0x15c4008813d034a 0x5c1b3856880f3))) (q (q (w 0xfd4085408d8006 0x11ac226846d092a 0x68c0c28011011a 0x4bc09a87d68123) (w 0x4d413d822a81af 0x1134048812f078e 0x614046846b08da 0x23603c81a30022)) (q (w 0x35a048c2e90dc5 0xdc017876f0826 0x23402f814303d2 0x1e40d18011030e) (w 0x78c01c8726805f 0x443098011005e 0xbe01785bf06be 0x9bc175809103e5)))) (q (q (q (w 0x11a400b82cf04a2 0x5e001868308d6 0x1cbc00783810131 0x97c3b740378006) (w 0x53400b80368073 0x68c03c802f030a 0x175200bc1870022 0xf7423540378642)) (q (w 0xf1c01c822a80bf 0x17c24487cd08da 0x77400b85bf006e 0x68c0c28187005e) (w 0x16b2001c0110006 0x15ea008c5b30ab2 0x2cc004400b8016 0xbe19a8432802f))) (q (q (w 0x1264140841b071d 0xeac0058570806f 0xe604182e28017 0xdf4005405f85fe) (w 0xc0d6400b81c6 0x1e611982448007 0x6a2046c7c90bcd 0x13fc39840038006)) (q (w 0x2ce1be83428123 0x35e08b81cb0005 0x42200bc035002d 0x3842bb403582e2) (w 0x38e1c0828e81c3 0x972072c4010a85 0xdf40f240eb8702 0x3a612d80e88217))))))) (q (q (q (q (q (q (w 0x27209bc37f0b51 0x89c220409d81de 0x5561bf827c827b 0xf920aec317054d) (w 0x8a409e40938126 0x65e18f809e827b 0xb4a0d1c2570b75 0x6740c982c300b2)) (q (w 0x20c0de84d30142 0x141c26884ab0606 0xb8202cc4ff0a82 0xedc03840a18a66) (w 0xbf42784193821e 0x6a631c8572834b 0x5f62bb817d0af5 0x1e3a0d7c5cb0af5))) (q (q (w 0x10ea0efc10b0522 0x14620f2c2b70316 0x6a42c141238246 0x8960e085d083e7) (w 0x168c2b0870f0b41 0x160a113c59d0b3e 0x11520a8c57d02a2 0x5a42ab422985a2)) (q (w 0x126408941698afe 0x22c054411382da 0x8ce2e6837a8153 0x13aa11ec1bd0e1d) (w 0x1f4c1a6418b8316 0x129c172425d8692 0x88434c425f8342 0x9be01681d884d3)))) (q (q (q (w 0x3240e583c90799 0x111c137832d0636 0x195c1af860b03b2 0xdac102426f83b2) (w 0x9be137827b83a2 0x9bc05382510969 0x1caa137c1d90c16 0x9bc08d427d84c2)) (q (w 0x162c120426f8aea 0x195c39983d100ae 0x9ec1f08107000e 0x3240e881cb031a) (w 0xb42de875d04a6 0x111c01783810932 0x182c1b3836b06be 0x76413783350bf2))) (q (q (w 0x1844054007846e 0x15e132827e805f 0x1860c6806b0695 0xd2c20980cb0fad) (w 0x15c4030800b040a 0xf3c1e885f902ae 0x4d41978177058e 0x944232812f0252)) (q (w 0x1d741c084990e0a 0x199436983f50cbe 0x76411b8447000e 0xf3c03085f880d7) (w 0x29c36981cb079a 0x76411b800700d6 0x137c108857680c3 0x13c16282e10a0e))))) (q (q (q (q (w 0x72c03080cb854a 0x1ac05381b103a2 0x1b4c1fa875d0cbe 0xe042bc870503de) (w 0x111c003866505ea 0xd12030c1d9046e 0x72c1e683cf0196 0x1c140f781b103a2)) (q (w 0x197c3ae82f500c2 0xfd433283110af2 0x1c0ec84470da6 0xf240bb406b846e) (w 0x1d74188865f00d6 0xfd403084470cca 0x1c0ec82370da6 0x172c3068746800f))) (q (q (w 0xe2c143835080c3 0x7042c1406b870e 0x27c2bc40a78aba 0x372065c2f505fa) (w 0x1692097c1ff0402 0xa640254135817a 0x198c1cb404b86e6 0x4f20abc37d0652)) (q (w 0x4dc32e8293053a 0x9c02a41378a96 0x80c335402782ea 0xfc41b683c4827b) (w 0x160c181855c82ef 0x141c085b0831b 0x7661bb87a283a3 0x198a128c4010765)))) (q (q (q (w 0xf843f742538652 0x1ed43aa822a84cb 0xa8413686ba84df 0x179a136c1b50566) (w 0x9ee0e083030a9a 0x107a138c2710de5 0x1ae2143c37d0652 0x87c2f34285850a)) (q (w 0xa3e18686be843f 0x16242b280710b5d 0x4de07b813680e3 0x197a11dc2fd0475) (w 0x198a148c3950d1e 0xdf42e2835d0e9e 0xa860de819e8533 0x125201cc3030071))) (q (q (w 0x3c40b342a7867a 0xb54164843681e3 0xb0e0da8662856f 0x103a163c3750729) (w 0xcc2106c45b041a 0xb261f8873b0cee 0x1602128c2510b01 0x5ac1c842d18f86)) (q (w 0xd7c1b5810482d7 0x7fc33587ef02ea 0x2f41be810485a7 0x196c0f383d30e82) (w 0x1dac3358651089a 0x5d40ff82650016 0x1032082c2d30fde 0x1dac082806f03c6)))))) (q (q (q (q (q (w 0x2c13282d30cb6 0x1db432d410583fe 0x15f20f1c00b0ca2 0x15cc2bf85830326) (w 0x5ac12041938aba 0x994080866a84cb 0xedc03842d383fe 0x16bc3ea85ab0b5a)) (q (w 0x5ac0c9857080e3 0x64e0058579020a 0xffa16ac00b0589 0x141c268819f037a) (w 0x15f4087823105c6 0x41416c81930ae2 0xb540b5857905a6 0x64e00585730aba))) (q (q (w 0x6f6118828b0d31 0x160a169c00b0ae5 0x13440ce855d0492 0xebc11682e30a0e) (w 0x16043b5844f07a2 0x494099840101ca 0x7fc0ba82190362 0x40416c82c50016)) (q (w 0x64c00581050af2 0x5ac2b8864105a6 0x992072c1ff0cd6 0x7fc0e7821b01f6) (w 0x77c20340e581ca 0xd7c2e040fb86fa 0x4ce1528404820b 0x16020b5c31109dd)))) (q (q (q (w 0x364143419383a2 0x67608480dd01c2 0x38406c829302ad 0x374084819d0646) (w 0x6760fc820682af 0x39e2ab80e70ab9 0x16020e8c3010b05 0x10dc2c041df8566)) (q (w 0x7fe21c858083f3 0x160210cc3a10b01 0x10840c7421b885a 0x9262238580831f) (w 0x1602132c44b0b01 0x108415d42878562 0xace15c85808563 0x16020c3c1870b01))) (q (q (w 0x19542c042b98892 0xb5621083a28577 0x1602170c6d30b01 0xdb42c042e58cda) (w 0xbae1fe858085d3 0x1b92180c7810b01 0x108433d43038842 0xc361b185808617)) (q (w 0x160218bc7c10b01 0x108434140198032 0x27e04f85808637 0x1602190c6930b01) (w 0x1d342c043238f52 0xcd632b8580865f 0x160219ec421089d 0x6d42c043438db2))))) (q (q (q (q (w 0x6060c08580836b 0x3121a8c4210edd 0x1c142c040c58842 0xd8e3b1858086bb) (w 0x16021b3c4e30b01 0x108416540318062 0x5560aa85808597 0x1602122c2450b01)) (q (w 0x1b42c0436d8efe 0x38e071858080db 0x16021b9c3e10b01 0x108401443778ce6) (w 0x5e00b85808053 0x16021bdc4210e6d 0x1e42c04197832e 0x976210825c80f3))) (q (q (w 0x16021c8c5e10b01 0xb42c0417782ee 0x32e0658580805b 0x160213ec27d0b01) (w 0x62c2c041e583ca 0x7660ec85808317 0x1602137c26f0b01 0x19fc2c043a18f16)) (q (w 0x9b613685808747 0x1602037c42100dd 0xadc2c04285850a 0xb0e1618580856f) (w 0x3f20f1c42103c5 0x3dc1b7425384a6 0x3e607c813c86df 0x80405682750929)))) (q (w 0x7f433540ad86fa 0xe0417640f581ea 0xbb629583ba84eb 0xe9a1d5c1bb0b8d) (w 0x9ce0bd83f704e6 0xb5c0e780230161 0x2cf859e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123158255870139),(1,1121499123901980838),(3,2039994),(5,1581239),(7,123160269013145),(8,131956428898385),(11,6936818045460558168178),(12,1121530462801936498),(16,65289410570967669760229511),(19,7822356348138482303121),(20,1121512319182119027),(21,74962256289212361784475745),(22,139104932790386),(23,886399526314612416350724964358),(24,1099002566376079474),(25,34156139337732941200875552),(26,76472823231884896062619681),(27,1062972119417888849),(28,12618117929805699014681),(30,19647258394225192691089440),(32,100615582834826),(36,1892477),(37,9187491980680044454033),(39,123158188458017),(41,224853282144262),(43,12322843922188183601222),(44,6957173539756478022558477596229657),(46,846851936383459497518836645968),(47,12618009843414642122777),(48,34155954870290006558785568),(49,999917328266371207),(50,842274297670353043),(53,15054128499941815549984),(54,124255217016946),(55,116010692010099),(56,5030631862445970836595770831593519),(57,100617059246230),(60,1076463127560872050),(61,121506505072786),(70,279794095989347741577211330592),(72,15237537589268316872726),(73,1035949974515802259),(77,138553499009120),(78,9187564034975346139281),(79,118761685311602),(80,42041297796418856933272514776873041942),(81,105565599539264),(82,11142698173774585741350),(83,136349642924089),(84,64986551913254707258335368),(86,76472860116363095112392857),(89,139103321661585),(93,1139535515060101308),(97,851278746333962378),(98,9335169517710417797235),(99,34155733486830477442932768),(100,75264635291046463315312792),(101,608052477799702617),(102,2064499),(107,136901748514951),(109,85772108693537),(110,105563586494497),(112,105563586428961),(113,120960709116018),(114,139102583791803),(115,83572547919905),(116,139103389196443),(117,120960708993171),(118,85771571437601),(120,106114617417881),(121,139104395690160),(122,106115422724241),(124,139103321989277),(125,139104395993248),(126,1013431976714248337),(129,64986847178257875573334160),(130,139103322128538),(132,123158188490785),(133,139103322112160),(136,139104396001450),(137,122607291736199),(141,2064443),(142,55916988558237003441102880),(144,136904701427887),(145,12282372246),(147,1425425),(150,614085964644618292200747696160),(151,1139514622124163105),(152,34155991763778153507848224),(153,1364706691409035286),(154,123707608793245),(155,1013431976378736785),(158,139101174235293),(159,1139543212044017839),(160,11812593803),(162,1139543212044009646),(167,15435751495),(168,614090803520912363533076127776),(169,11142342363015744405542),(170,1035951623783383154),(171,12886179873),(174,139103322185943),(179,106114617442457),(180,131951059542065),(181,1139547609352470712),(184,1139532765609566362),(187,1139543211977048178),(190,554655170503718310191405924384),(192,118207835979890),(195,102816619585650),(196,102816619348115),(197,134152969150578),(198,136349643120727),(199,100067571810419),(200,139104395993293),(201,1035946121862733938),(202,85772108308513),(203,1121514514984001650),(206,9187487461137297113121),(209,1504313883556061254),(210,36574286124867380379582496),(211,16174735535),(212,105565331071033),(215,1585390221720748064),(218,118211527385202),(219,1842038771873669164),(222,31133418919791599013773329),(225,9150621010532305518689),(226,1523827),(227,614086269754220192650973413528),(228,139104597319885),(230,139104396042433),(232,136349643186265),(236,1139527816330846322),(237,1085491220153868441),(239,14430134386),(241,9335128982567207264371),(242,1017931725836279922),(249,136352328237113),(250,224858517020733),(251,8265010643116403949720),(252,134154512908402),(253,96718677764131256539545629),(255,1099002567986659442),(259,123155504037921),(261,842273747645841542),(262,7627097171416228316218063256559649),(263,11806425149670160793647),(265,5132053810958133362695615044509728),(267,1121528814340014225),(268,15504007282),(269,134705409843314),(271,34155733468816078933450784),(272,282281462375986494279235403799),(273,1824026575072108616),(274,299615645461932312132623532057),(275,5030631862445970881631764957560864),(276,138555110105305),(279,436896997509955606),(281,64987289796530653948436616),(283,2064570),(285,106390084357094681826557981),(286,36574175471427282517884953),(287,8486502191235264069766),(288,1425552),(289,8781695141208057888977),(290,102816619348082),(291,8597218688323234226386),(292,139104933027954),(296,127006881923186),(297,123709957546129),(300,127243907148985244444270679),(302,8191318250108308570227),(303,26297162157928486757777430),(305,123155772473377),(306,139104664330354),(307,1616854395612930118),(308,282281462375986494279235715104),(309,500954132654754361014764254534006955638816),(310,8265141262350682292338),(311,127008157302898),(312,4543789635498434097596882393235481),(313,76473450416677053848092817),(314,118761685926086),(316,1116992773347090489),(317,299615645498780756036223762457),(318,118208037216370),(322,623996741539576004203577925746),(323,14295916658),(326,34155991619645371098333201),(327,8486502191785355919569),(328,75263934305763911932313745),(329,123709286916241),(330,132505379938449),(331,8892344075504718643412),(332,136905372737696),(333,122060556353675),(336,11437526291493953937430),(339,1139540461721452699),(341,1532079),(343,1523837),(344,963886882650996851),(345,14161174642),(347,121510330515570),(348,136905641074802),(349,118211057238130),(350,1071980969685639307),(353,1013431426623348850),(354,117659959230487),(355,9335065933273478987933),(356,9335169526510336524440),(357,9150688564528863690867),(359,8154420253413862482065),(360,124259243802738),(361,1581110),(362,15436898419),(364,1117015867252736089),(365,73752592536779443454320793),(366,1826902),(368,1139547610761887858),(370,842273746773524594),(371,34156139337718097458356256),(372,1139540463198052466),(373,139104060350578),(374,8892402629997194133705),(380,62871669612204502599942280),(384,1139547609486778482),(385,1139532765274267763),(387,1837521980254421017),(389,9335169517713907843187),(390,9335070436872905252978),(391,1116998272919207993),(392,136903762043084),(395,8338896697503398379634),(397,134705007009907),(400,842274297670410354),(401,842274297670066290),(404,1013431975439179921),(407,842274297670320242),(409,136905372598448),(410,1139547610761625714),(414,1139547061005811827),(415,1040455773703233702),(416,8302034751047320739985),(417,1139547610761724018),(424,129755929460851),(425,7674750846158937096327),(427,7674768860558251925640),(430,1139547609687883890),(433,1139547610426032242),(434,14832697501),(435,999920076105867378),(438,124257096065138),(439,1013431976445845649),(440,999920077314154653),(441,139104932470898),(443,842273747041992818),(445,6899902032168378056819),(454,139104395796656),(455,16106922065),(456,120960776331378),(464,102816619257970),(465,999917878961684594),(466,8191327264457543311495),(468,130854166061201),(469,36574286156377732552253472),(470,127008761438393),(476,130568453148416927244681254),(478,139104396042416),(480,16980582641),(481,75264192524140601371189414),(491,1589895470011703334),(495,74051171000359422397972512),(497,9150688561780017922200),(500,11806425149670160719904),(501,4482848325663525781442146834940040),(502,122607828861103),(505,136901480038550),(508,8265145753304180457519),(516,1818799),(517,36574175493949131160223792),(522,7674534665130150518817),(523,999920077649698973),(529,1139543210836107409),(531,124258371461295),(535,1139547057717338269),(536,100615582793866),(538,12986944724889504055321),(543,1139532765072941213),(546,16980517072),(555,11806461196059701379097),(560,16174686255),(570,217711624732730),(572,91284893901607603404111910),(577,37783396393906147640672288),(590,20065976364),(591,222652312666118),(592,224851335921670),(593,27447951404),(595,2810167),(599,96718234826095207838384153),(600,3252579),(601,124825797196778414036123728),(608,3547439),(612,3383607),(613,13208337187767973240879),(616,3547447),(617,13872496542762075086873),(623,3547457),(624,16175087821),(627,122060556353741),(630,1892466),(632,36574286124867380446691360),(634,3481935),(635,3514703),(636,113643491624268673533354039),(637,13624295558),(638,1445717610041311280),(639,3383639),(641,999910180568653971),(642,3514711),(650,1139544861982859464),(656,3383655),(657,9335115473417257050290),(658,3481959),(670,7674750854956036858001),(671,15973818543),(674,1013431975908974737),(677,1013431975707648145),(680,299615645461891771489036132384),(681,3383631),(722,123705796829338),(723,139104396050608),(729,131951059804241),(734,14832836817),(735,16912933043),(736,123709823795354),(737,3449209),(741,1585329197751664672),(742,119311441690777),(743,3383599),(745,36574286124865180886564896),(747,119311240405195),(748,36573843430029008950460454),(749,100617260687510),(750,12282380438),(753,7674566196924947456136),(754,11142297321521979711530),(755,11806425149669892284448),(759,11437526296992653131814),(760,999917328803635350),(762,123709823385754),(765,1139543212849643722),(766,1139513522008596634),(767,3514721),(768,2892097),(769,1445708812874547232),(771,19647073926779507122053142),(772,4888650045273050160963861810184224),(773,16980353224),(776,15973753047),(778,1139516821147631770),(786,1008925627905581208),(787,3481969),(791,7969930299079227023496),(793,13208332681418425950255),(794,139104395952245),(795,139104597450972),(797,1139532765609935048),(798,999917328333758611),(800,1179695),(802,999920077649698963),(812,8191349782456284315798),(814,123709622509772),(815,136904298930380),(816,127005942538390),(817,15101305032),(818,16712106200),(819,122059885076619),(820,136355885326525),(821,12953551008),(823,1013431976446238880),(824,74961702850856956909060248),(826,1013431976714641568),(832,139103120760986),(834,12986944727638752886809),(835,139104597319868),(836,999917328870744214),(837,122059885224090),(839,8302034753246612430993),(840,11806479192865420607517),(844,29319698144468883111936022),(845,869297544769020057),(846,123709622419609),(847,139104194674893),(848,6493974575657780330632),(849,1657386792527921249),(851,123158188392481),(855,12282175623),(856,29319661219450040407744537),(857,12953264273),(864,136904768684215),(866,1974494),(868,1892574),(869,1121527164602958040),(870,15101214925),(874,1826912),(875,4464548965583463874585),(877,12550791334),(879,36574286156395326617550880),(883,36573843362462369485094944),(885,12322934004627232448586),(886,851278747542053002),(888,98416425255046),(890,1049460773398061206),(893,4169450606598088638534),(894,1139532765811146906),(895,1139547610761756872),(896,7464553199813961816979552584138841),(899,123709823844512),(903,36574175471427282584993817),(905,139103053611165),(906,106113677393936),(910,2908499),(912,819740354534367366),(914,1949911),(919,122060556165259),(922,139104395952316),(926,1974487),(931,1540287703315832914),(937,9335119975917305544858),(941,8781695141208057913558),(942,136903761952921),(943,1892567),(947,1139540462862344349),(948,13872496542763753201720),(954,999920077112828061),(955,9187451414198067839121),(961,106115489857689),(962,102816082485383),(964,1139516821147484313),(967,139104395927756),(973,12987052816778589241376),(982,139104395854000),(983,123709890822301),(984,139100771664029),(990,999918428382363802),(995,136903225057464),(998,9187491977930661314694),(1004,130854434578607),(1007,67103352950441142543122578),(1011,1585329197751697440),(1017,1121530462734917785),(1024,11806461178467179749408),(1029,13208332681419566800943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569485,get4 s2569485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb3c14a853d0455 0x9cc0bd857b032a 0xdac08480d904c6 0x9ce0ca857a82f7) (w 0x712167c36b06be 0x3641af81090f12 0x41401a42cf859e 0x12cc1608746806b)) (q (w 0x60216bc4ff0512 0xe9e168806d00ce 0xbb41154317862e 0x86427083f105d6) (w 0xafe15f874685db 0x1f9a09dc1490275 0x7f410e43af869e 0xece1be8544843b))) (q (q (w 0x9021ddc399009d 0x20c150424182ce 0xa860bf86148107 0xa042d9816f0f59) (w 0xbf411d838b0b0a 0x7e633481f88477 0x3ca1d6c3d10759 0x854400815f03de)) (q (w 0x18d41d5415f8376 0xe341da81ef0e26 0x6ee1f8841901e6 0x1b7a1c6c4030e49) (w 0xa241db8061084a 0xe5c0ed82a280c3 0xdf433a80b3015a 0xa5420d40ad86ea)))) (q (q (q (w 0xdfe1bf813683b7 0x15c21cbc3610735 0x6dc29643ab8556 0xce432c41b787de) (w 0xbc411a80088673 0x123c16583110dfe 0x126c19c83cb01d6 0x96c0e280cd0702)) (q (w 0x1440ba810681d7 0x146021864105f2 0x24213811f05a9 0xab431d411f8db6) (w 0x197402842cb8456 0x18c11a801f04aa 0xb2c32085f10dea 0x18f408f85710606))) (q (q (w 0x3340e280eb087e 0x3ac31e80090702 0x54200fc381038a 0xf640f640eb83a2) (w 0x2405f863d00ce 0x7c1c081c50e4a 0x68415080a4823f 0x13442bf857d021e)) (q (w 0xa041c485170982 0xd7c167857b00a2 0xf6421f8349069e 0x1403e837b0272) (w 0x15c42b9808f001a 0x7c08f80950f0a 0xe04181840107f6 0x16f43ef40a5819a))))) (q (q (q (q (w 0x2f41af833b00a2 0x4ac23680ea82a3 0xa7c026824d0496 0x19042bd8051020e) (w 0x10e06e85770086 0x9d41c982ad0525 0x5440f1804302ba 0x100418180a5017a)) (q (w 0x14066838107f6 0x1904047800d012a 0x47c00a87850ae2 0x360e28725003e) (w 0x304397875306a1 0x3413081c50286 0x39a006c0cd0702 0x5602780dd026e))) (q (q (w 0x15da00fc4990fb1 0x6b4162404381ce 0xf0c1d8405180fa 0xefc24c81cb0232) (w 0x29610c86ca812b 0x77c1c886cd0cb9 0x8e40ef82f281cf 0x50c08840eb8702)) (q (w 0x15f411081bc820f 0xbf40e2855709da 0x160c36a837d04c6 0x155a08cc3810af2) (w 0x1c36a81190516 0x4c11c82508233 0xdf4129401381d6 0x47e045865881d7)))) (q (q (q (w 0x126a041c10f0105 0xa4c151407980f2 0xe6433787c70572 0x3fc19581d30fe6) (w 0x4de04582ee81ff 0x19d20a8c0bd06ed 0x2c1fc41ad86fa 0x78e1c083a283a7)) (q (w 0x9b2110c3810c79 0x5f42c142398702 0x7ec2b5417d83e6 0xd1a0fdc5770b0a) (w 0x79418b424b83be 0xc8c00b81aa83cb 0x126410b4017830e 0x65406c813c842f))) (q (q (w 0x94e07a823684a3 0x6541c1820704a2 0x9460eb81c4832b 0xdac07180bb062d) (w 0x75c128809b0406 0x8742ca40bb8016 0xdfc0ca80d90176 0x198c34740bb82ea)) (q (w 0x6561c083150cba 0x8761ca83410cc5 0x9cc06c8381032a 0xe342b886410176) (w 0x33402481548177 0xc641b083948093 0xb0c1ca41958702 0x9461c083190732)))))) (q (q (q (q (q (w 0xe54128835f0199 0xe0406c80bb0632 0x5140e682d484a3 0x95635980ba839b) (w 0x8618e808f0041 0x954131869b055d 0x2ec0e780bb04a2 0x80c06c8782839f)) (q (w 0x9540e7858504c6 0x13205dc0bb04a2 0x18ba026c05504ee 0x73e01f822b046a) (w 0xe0420a83990d4d 0x1eba101c0bb01b2 0x13c021839b06a6 0x80e05d80d90406))) (q (q (w 0x2ec06c83810775 0x1ebc0678020846b 0x1dc0e740218736 0x1a9c00d80af0156) (w 0x80c11a808f0042 0x422010c0bb01b2 0x3641c080210732 0x6c1ab40218176)) (q (w 0xc642e681090d4e 0x8601080bb01b2 0x33e06e837f0085 0x2ec01081cf809e) (w 0xc643d783948043 0xe0402186a701c2 0x8412780bb01b2 0x13c1bf80dc8407)))) (q (q (q (w 0x6e05d82030036 0x654067c0bb019d 0x1ec1ca419581b2 0x23c18c80ab032a) (w 0x1406c8381019e 0x4ac057407b8036 0x1dc031822b009a 0x13c00d808f0156)) (q (w 0x2ec35383810212 0x1dd200dc07b01b2 0x16f418983810bae 0x13c00d81090042) (w 0x38a026c0bb00f6 0xc4c2eb804d038a 0x1ec027801b0b7a 0x161200dc0bb0042))) (q (q (w 0xe0415a80b7006a 0x73a010c0bb0212 0x22c0c9404d8176 0x55c1b0839080ef) (w 0x13602683190176 0x11c4010827d0011 0x7140ab804d0aea 0x178a010c01b0176)) (q (w 0xd940048025036a 0x77c125868b023e 0x6c06c8381017a 0x2ec3538109009e) (w 0x7a4010404d8042 0x1ec10080cc80f7 0x2ec08480b9009a 0x13601081430042))))) (q (q (q (q (w 0x8c054812b07d5 0x2d4045807501a6 0x6c06c804d0012 0x1a9c084804f0042) (w 0x8c119404d8176 0x13401d803f0012 0x36402781090d4e 0x15da00dc01b0176)) (q (w 0x2cc070403b8176 0x3641c08015015a 0xec00d80210176 0xe5406682c28043) (w 0xec00a83190732 0x6c06c83810176 0xfd417040158042 0xa042ff84348037))) (q (q (w 0xee23d84d28043 0x137c24981ef1001 0xe2c2e98517087a 0x157417f8578807f) (w 0x292026c57b0702 0x4842b8407b8932 0x1361be804c8117 0x10f424883ad03d1)) (q (w 0xcdc36b84f103de 0x1772052c1c1069e 0x24428540a98dda 0xe3a048c685034a) (w 0x9c42e981ef0e6a 0x2441a780a1084a 0x11bc2c2804d0702 0x160c048c57b0382)))) (q (q (q (w 0x84a050c00b0aee 0x15c42bf838f07be 0x294091801f077a 0x29c2c1804d0cc2) (w 0xcf200fc00b0aee 0x41c09f81110152 0x15f4030857f07e2 0x15ec2c1801f05aa)) (q (w 0x1614050807d0aea 0x13416e846f08e6 0x3940488576803f 0x11bc2c28583038a) (w 0xe0400f8579058a 0x16140728574803f 0x13c048c46f08e6 0x182200fc381003e))) (q (q (w 0x8426e40a18502 0x12641f8815f0c12 0x145c26f84568043 0x18da052c43503de) (w 0x174c08c843d06d6 0xbac3048281052a 0x15f2054c49907e2 0x2a42bf838f044a)) (q (w 0x160c276804d0382 0x2a60058577003e 0x1b5c055c47d0349 0x28c056c1c10906) (w 0x2c02680a90b0a 0x292051c2dd0b06 0xfc430485230502 0x13b42be870f0afe))))))) (q (q (q (q (q (q (w 0x12640e080ad0b0a 0x74c1d540a5830e 0x7c02680a3014a 0x13c2bd82dd0b06) (w 0x2962b980a38016 0x13b40a7838f0d31 0x160c05685850042 0x15e400f804d04f2)) (q (w 0x2940518381058a 0xe3c21185568043 0x15f434c81bd0502 0x8dc276814f0aee) (w 0xb142bc804d0042 0x86051801f0702 0x142c2a0803b070d 0x53c02f84ff00b2))) (q (q (w 0x7c026858309da 0x840eb83810af2 0x94a00fc57b014a 0x15ac0278207027a) (w 0x8600f80df01b2 0x81c09e80f50135 0x8406c804f04e6 0x7e2ae837d003e)) (q (w 0xb5410584fb0579 0x6ac3308117030a 0xb1403e849900a2 0x1d6c03d40218702) (w 0xe0424c83bf0432 0x87c116808a8077 0xf041c7857f0d62 0x15cc0dc846f0b0a)))) (q (q (q (w 0x1341be857b012a 0x15dc1c08579003e 0xb140e5802080a3 0x16141e0838f0d32) (w 0x15e40a7800708de 0x7c026837d0af6 0x13b4010c38100a2 0x15c4064821280a3)) (q (w 0xdcc1f681cb0afe 0x1341c082490782 0x1ee1be857b003e 0x1f41e880370d31) (w 0xfcc1b680650642 0xe8406b80090396 0x13403d80070b7e 0x53c1be857b003e))) (q (q (w 0x842bb83810af2 0x85c2ab402180a2 0x1ac40de8281071e 0x15dc2be814f058a) (w 0x15e41be85730af6 0x7c02683810042 0xdf4027402180a2 0x39400340218042)) (q (w 0x840668381003e 0xcca01bc01f0076 0x155c140838f02ea 0x15f40a781bd0d32) (w 0xb142bc801f009a 0x8401b800b0702 0x9ca01bc37d0af6 0xdc010801f033a))))) (q (q (q (q (w 0x3a00fc55d06fa 0x712010c01f0556 0xdf400f800f0556 0x7c3598118806f) (w 0x12640b981da8077 0x86419f404d85d6 0x7c0078115006e 0x5b40a0800880a3)) (q (w 0x4b2032c01f001e 0x15f42bf816905fa 0x15ec35385770b06 0x1abc0d3808900ca) (w 0x15e400f800f00e6 0x169a032c0510702 0x3c24c816f0a7e 0xbf401f4073803e))) (q (q (w 0x15dc2c1857303e6 0x1a9c03283810af2 0x1cc008811906d6 0xfc402640118af6) (w 0xfe00f800f006e 0x15cc2be83b709f1 0x15e428785c30b06 0x1b41a5404d8702)) (q (w 0xdc15983d307a2 0x1f9c1a7849502b2 0xfc2bf8499009a 0x44c0b681410012) (w 0x55c00f800f0022 0x14403282050aee 0x175c058403f8af6 0xbac0ad8055024a)))) (q (q (q (w 0x3c0b680370932 0x8e00f80ef0046 0xdc24483cf0061 0x354159834b0046) (w 0x2405b807501de 0x44c01b816d0282 0xdac00f800f0022 0x4611b803f00ca)) (q (w 0xcb43ae83f50685 0x8400380108047 0x3a018c03b0023 0xc4008801f01e2) (w 0x128428f400f8042 0xdf40074011873e 0x1b2200fc409001f 0x3c3624021801e))) (q (q (w 0xa0c1aa83888063 0xee183806a806f 0xfe01b81bf0946 0x126a026c01f0ae1) (w 0x9341214051801e 0x1a7c137822b0726 0x3c10c840106be 0x196075864080ab)) (q (w 0x189c3b4870108bd 0x84426c84db0b86 0x5da035c00f076e 0x6b40e3406d8322) (w 0x2cc1bf80f70526 0x9aa039c00f06ea 0xc1418486270bfe 0x200437384db09ba)))))) (q (q (q (q (q (w 0x81203dc289076e 0x100c0b980f30376 0x22e1af80e68113 0xe4204ac2390889) (w 0x172c3f382f5069e 0x28e17482968137 0x3c0ef868902a9 0x11141758294814b)) (q (w 0x10f410640a987e2 0xf9c2e1852f091e 0x9fc37d84f30aa6 0x72410d80e8815b) (w 0xd1412b80ac815f 0x160c14383b70462 0x42c039857f0502 0xd8400a857901b2))) (q (q (w 0x962056c00f02ae 0xbf4297853105ae 0x2be05786cc816b 0x119a05bc4030751) (w 0x77c1248301048e 0x40410e40b9801e 0x3c27340bb801e 0xa4419386628193)) (q (w 0x1d9a067c00f0176 0xf3c0ff40d386d6 0xa1c14d83450186 0xf8c19886870a2a) (w 0xd7c2fa83950cea 0xb2405140c3801e 0x28e007835f07e2 0xa243f3823100ad)))) (q (q (q (w 0x4da02bc2fb05ee 0xc5a06fc00f056a 0x9a2071c09b07ae 0x39e2bc814f05fa) (w 0x129c01c40e381c6 0xedc07140398106 0x15fc276857d0016 0x1c940734083871e)) (q (w 0x20c08785710806 0x7141c785830afa 0x1b142bd8021000e 0x3c1794083801e) (w 0x39e007839281c7 0xd22074c00f0be1 0x3c1a640ef801e 0x3ce007867081e3))) (q (q (w 0x1a0207bc00f0d15 0x3c2a54101801e 0x44e007872e820f 0x191208ac00f0619) (w 0x3c3de4117801e 0x47e007863a8233 0x1f7a090c00f0df9 0x3c11f4123801e)) (q (w 0x4ae0078416824b 0x140a096c00f0ccd 0x3c1b34137801e 0x3f600780fc827b) (w 0x5c2015c00f0055 0x3c194413f801e 0x56600783a48283 0x70a031c00f00c5))))) (q (q (q (q (w 0x3c049415b801e 0x5b6007825c8127 0xa3a025c00f0095 0x3c1424171801e) (w 0xd6007803482e7 0xdc20bbc00f06dd 0x3c03c4185801e 0x3fe00780fe80f3)) (q (w 0x15c2007c00f058d 0x2cc120416782ce 0x64404580c28323 0x49a061c1c501f2) (w 0xe0c0618715003e 0x30e0b78570803f 0x15c207cc14d0289 0x5340e641278476))) (q (q (w 0x2de05b8570828b 0x15e2044c0890ae1 0x99c0db414d802a 0x59c08784cb0bb2) (w 0xf9c0a580d304e6 0xe3c05a86a3081e 0xbf406c8477029e 0x160c2bf83b7029a)) (q (w 0x20c2bd81c50afa 0x514054414b846e 0x34c13980ed02ce 0x15ec04180d907e2) (w 0x84003814b046e 0x1c11b801f05a6 0x20e0598640803f 0xe140a682bf00b9)))) (q (q (q (w 0x154c27f85ff0b96 0xedc22f85410a8e 0x7c41b5856a80bb 0x5342bc807b0722) (w 0xe3c02e82f505fa 0x15ec2ba857f038a 0x7cc2bb857d0b06 0x1ee23b8199003e)) (q (w 0x2a61fd80c30375 0xfec353817903b5 0x118405440c387e2 0x15e2054c3fb0376) (w 0x15ec0448095024e 0x15ac0af84dd0bfe 0xfc417580c30152 0x160c2bb807b038a))) (q (q (w 0x202c2bc4089803e 0x22407c8725073a 0x30c0af84d70a42 0xfc41fd857705d6) (w 0x160c2be807b038a 0x1e6a03dc237003e 0x38a044c2fd0142 0x67c319822d00fa)) (q (w 0x25608784c90a42 0x214160871d0551 0xb8c16f845d073e 0x149428285411016) (w 0x28626684cf0992 0x1cc2ab81690519 0x7c4343856b04ca 0x15fc1db806b03de)))))))) (q (q (q (q (q (q (q (w 0x3c0ab406b86be 0x2bc151400f81b2 0x42c2d281ad015a 0x8dc0ab835f01f6) (w 0x1aa054c0d9038a 0x1ec11b81c500da 0x6640f985770aea 0x15dc054801f0afa)) (q (w 0x1b603d801f0afa 0xedc2f384df0771 0x1b6036858280f7 0xb43ae83790035) (w 0x10c08380dc8037 0x3e007832b0cbe 0x15da036c00700d9 0xadc16d40a9803e))) (q (q (w 0x2be15c8287064a 0x222036c02100d9 0x37a044c15f0c02 0x1d415840c3863e) (w 0xdac09f80d5059a 0x17fc1d782e080eb 0xfa417384dd07ce 0xd3c1f3803281a7)) (q (w 0x34c0f7835d066a 0xce2bb857b0afe 0x4c2069c06d0ae5 0x160c01583b70196) (w 0xae2be857f0512 0x46a065c5ff0135 0x13b40b2802b0066 0x2a42ba857f0af6)))) (q (q (q (w 0x7c02681c501a6 0x1ac04180a68057 0x15f42ba85770236 0x134015801f0b06) (w 0xae0108007038a 0x1ae03680b70ae5 0x59420781c50169 0x15ec353838f00d6)) (q (w 0xedc2bb802b029a 0x1ae00f85830afa 0x15f42bb80ad0055 0x8dc0e2806b003e) (w 0x13b200fc04d0c82 0x7e2bf801f038a 0x7a015c6eb0af5 0xdc01d4007800e))) (q (q (w 0x1e0188006803f 0x10bc003403783ae 0x1ae0a180068077 0x1a036c0c1000d) (w 0x2f40034083817e 0x2b60fe80068153 0x1a05ac1e9000d 0x79c00340b783d6)) (q (w 0x2fe1008006817b 0x60a060c1ed000d 0x61c00340d3806e 0x37e0ee800681ab) (w 0x1a076c1e1000d 0x44c00340f985ca 0x41e01b847481f7 0x1a085c115000d))))) (q (q (q (q (w 0x4ac0034113822e 0x45e3d88006822b 0x1a08dc12d000d 0x4dc0034127865e) (w 0x4b601b84788257 0x1a000c001000d 0x9140034131827a 0x4f60c48006826f)) (q (w 0x162001c003000d 0x4d40034059806e 0x4be0978006826b 0x1a09fc18b000d) (w 0xe8400341438c2a 0x3960728006828b 0x4ea0a5c323000d 0x6140034037806e))) (q (q (w 0x57e10580068277 0x1a06bc0d7000d 0x884003415182a2 0x1e603c800682cf) (w 0x1a00bc017000d 0x3d400341698bfa 0x7940b98008800f 0xbf402e40f583be)) (q (w 0x15f42c1838f03e6 0x15c2e5405d8afe 0xd6c14385c080af 0x33c07f80da82df) (w 0x3fe06c813502ae 0x3820b9c1ef0169 0x5a416780dd01fa 0xacc0fc813081c3)))) (q (q (q (w 0x19c002812481fb 0x50c072818f00de 0xf1c08c4005819a 0x44c18d84690cca) (w 0x386070810880cf 0x18e0b680630011 0x15ea089c17d0af1 0x18c1878577018e)) (q (w 0xd3c305811302ce 0x1ac02883d901de 0x7bc06f80bf01c2 0xf640774063809a) (w 0x15fc031835f00a2 0x4ac1e9833c80c7 0x1403180bd031e 0x5942f2857c80c7))) (q (q (w 0x18e03180cc818f 0x1ea06fc0050aed 0x15cc2c181a9021e 0x13400280df0afa) (w 0x1bc060407b8afe 0x18c002807b006a 0x12740964035819a 0x95c0154063828e)) (q (w 0xa42bc810501e2 0x8ac0d8855d02d6 0x135c09085e7095e 0x12fc2e781ef09ee) (w 0xd409c85e5007a 0x43c06f81650202 0xa602685730afa 0x8ac2ae81410af5)))))) (q (q (q (q (q (w 0x135c09084af00ae 0x173c0f784f70bfe 0x5942f2803d097e 0x18ca015c04d021e) (w 0x23426b84290a42 0xda037c10f0bce 0xb9a01bc149093a 0x3ac2bd803702e6)) (q (w 0x1bc0d981b90aba 0x11c2bc814f0056 0x15cc014800d0c82 0x13408080df0afa) (w 0x1d2014c0cd0afe 0x424027802b817e 0x1d600a80d9001e 0xd4014846f0b0a))) (q (q (w 0x392002c031000a 0x3b41534029801a 0xfec08883f10bf6 0xa601480cc806b) (w 0x5940a9806307d1 0x18c01b84fc80c7 0x15a01bc16502a6 0x12fc02bc4f70bfe)) (q (w 0x2cc2bd838f006e 0x1bc0dc81b30aba 0x19040238579029e 0x15dc01a857f001a) (w 0x1342be810f0052 0x15cc066800505aa 0x19740d740058042 0x1ac1a8402985ea)))) (q (q (q (w 0xec08b403584c2 0xd424680b4806f 0xd603580fb00da 0x72c36081290005) (w 0xa4c08180e88007 0x1c1c0b882ad0616 0xdc0ae835f01ce 0xbf403040378016)) (q (w 0x1a403380bc8077 0x57c0e58083027a 0xd601a80d70012 0x15e401a803b0b05) (w 0x842be8005001a 0x1572006c0cd0afe 0xedc2bc827b00ca 0x15f401a8583006e))) (q (q (w 0x2c2bb857f0042 0x342bd804d000a 0x7d41084005819a 0x142c00f8161007e) (w 0xc4002400d89ae 0xd617a8176800b 0xde005815b0b39 0x3c03a80a90211)) (q (w 0xae054802a801f 0x394062813501b9 0xee002801501b2 0x13a01fc0ad0cd5) (w 0x36401d81090056 0x140078005002a 0xae1ed80b6801f 0x244237800f0b09))))) (q (q (q (q (w 0x1a62002c005002a 0xcc026400f85fe 0x4da019c005009e 0x1e405c80d70132) (w 0x1e3a01dc0050042 0x2e401680330c4a 0xce002803b06c6 0xb401981c90cbd)) (q (w 0xaa019c0050492 0x25c37883a701fa 0x77c15d81810236 0x27a015c033000a) (w 0x140ef80f70052 0x89c2f384dd0bfe 0xc3c026802b0026 0x142bf804f0066))) (q (q (w 0x1c840ef81248053 0xa601480050ebe 0x12c41cf80950af9 0x1340ef8573020e) (w 0x89c2f384d7000a 0x142bf80290026 0x13c019830f08ee 0x87c2bf4013809a)) (q (w 0x13c187822700e2 0x4c2bc82d909da 0x4e0198005009a 0xa61fd800505d9) (w 0x53c2c1805900bd 0x11dc2ae857b0ae6 0x4c39e85790052 0x4e0198005009e)))) (q (q (q (w 0x864085808b00a9 0x140454029800a 0x15442c1402b8026 0x15dc0c6857f0afa) (w 0x764039403b861e 0x140ab8043025e 0x154051803a80ab 0x4c014802b0af2)) (q (w 0x4e0198005009a 0xdc11381b10295 0x15ec0e8821e8053 0xa42bf80a7009a) (w 0x22c014c005009e 0x4c00280310042 0x29c2a8402b8066 0x15f42bc818d0b06))) (q (q (w 0x15401585770afe 0x4c01880210052 0x15ca009c04d0066 0x32014c55d0372) (w 0xae303819f0992 0x5fc04a839d05a1 0x34264819b03be 0x1340878585000a)) (q (w 0x17fc029801e801b 0x204006821509ba 0x1614087802b00fe 0x15742bd85730afa) (w 0x15dc0278029009a 0xaa006c0130042 0x15cc2be8585021e 0xa4026855d0af6))))))) (q (q (q (q (q (q (w 0x13c2bb800d058a 0x15aa006c0210026 0x135c14e86910766 0x58c264857f0aae) (w 0x134303819f02ca 0x294162401f8b0a 0x15f4087801f00fa 0x4c002855d0ae6)) (q (w 0x840068577009a 0xb8a00fc5770052 0x67c2678505006a 0xc3c2be810f0462) (w 0x15cc02182c50096 0x36400a814d02ae 0x134010800d003e 0x179c06584dc801b))) (q (q (w 0x15fa00fc005009a 0x15ec00f80298062 0xbfc10f8028803f 0x7c2bc4029809a) (w 0x7e2bd855d0052 0x5940a881390079 0x4340f7857f0412 0x6c409380170062)) (q (w 0x140278577003e 0x5e009800d009a 0x124004831502b1 0x2200fc5850126) (w 0x140a2807901ae 0x160c0c685508053 0x51400f85790052 0x15fc010857d009a)))) (q (q (q (w 0x1f3200fc0050062 0x4dc0a5800300f2 0x15dc00f81b1014e 0x1400680170026) (w 0x120426f820e8007 0xedc22f840b0a92 0x15fc053818d02ca 0x12c2c185770afa)) (q (w 0x3640a681570086 0x8400b80310006 0xe02680130b0a 0x15cc2bd80890b05) (w 0xf541d3400d87e2 0x27c09187210576 0x77c001800b03c6 0xe1c2bd4013800a))) (q (q (w 0x2541ce8018802f 0x142c0fb81b108c6 0x2c000857b0136 0x84018857f0afa) (w 0xc440648369009a 0x77c00180510026 0xc0058573000a 0x160c11e857a8003)) (q (w 0x15fc010855d0afa 0x2c2b980010062 0xe3c00740018006 0xc42ae814f0af6) (w 0x2c00082c50af2 0x4a000c0210006 0x143088155062a 0x33a007c0010042))))) (q (q (q (q (w 0x13402285570e2a 0x600180010706 0x53c2be80390b05 0x15e4010804d0aba) (w 0x2c2b98001001e 0x5d435040018006 0x9cc00382068017 0xa64003c0030002)) (q (w 0x1407f800101b2 0x9a007c0070002 0x5400780f30526 0x406c803f01b6) (w 0x2a009c003000e 0xa1c08d8009003a 0x3c1148013027e 0x36c05d801501ca))) (q (q (w 0x1c00280d9007e 0xb2000c0030002 0x40028023000a 0x30c08d80088007) (w 0x14000819703be 0xe3c1ac8602800f 0x15fc2c2856b03f6 0x2e001804d0af6)) (q (w 0x472007c0570a4d 0xed428e846d0446 0x3c40584cb073e 0x15dc2c2857d045e) (w 0x15e402680050af6 0xe0108003000e 0x21c2bd800f005d 0x14001857d010a)))) (q (q (q (w 0x1c2bc8021009a 0x1e1b4813a8007 0x1c3ae80030afd 0xc42b980010016) (w 0x27c00440038052 0x2e00281df0236 0x18cc29385ff002d 0xe7404780e3045a)) (q (w 0x47c1a780f50012 0x173418e825b0192 0x46c2be800b05ea 0x400281df00ee) (w 0x26010804d0006 0x242bc805d0af5 0x15cc0018021000a 0x120c055817c8013))) (q (q (w 0x160c00682fd0b0a 0xfec2bb81f30af6 0xc004873d0af2 0x51403c84308007) (w 0xe00080050006 0xc02680650001 0x4002801a8007 0xfc40bd84948013)) (q (w 0xedc11885d88017 0x15f40f982fd021e 0x2c2bf84ed0af6 0x13405f80090b06) (w 0x5342b9800502ae 0x4cc06340098006 0x3040688139022a 0x8ac01280b1017a)))))) (q (q (q (w 0x1d74054804d015e 0x13b40a78001000e 0x68c078400b800a 0x97c26682a509ea) (w 0x754005400d8342 0x43c000800d02fe 0x53c054804d0afa 0x1dda005c00509da)) (q (w 0x3642bf800b00fa 0x1d742b98577029a 0x40018157000e 0x4003875d013a) (w 0x15ec00186a702ae 0x1504221845c8017 0x202c261852101a6 0x140268011093e))) (q (q (w 0x67c02d8087008e 0x16140a780a10bde 0x15f408785770012 0x1342b9800509da) (w 0x2c2c182fd03e6 0x262bd8003029a 0x3e2005c0410001 0x544035800b0bb6)) (q (w 0x1902005c00501aa 0x5bc34e83970526 0x36402680a9000e 0x55c000800b0012) (w 0x435980050006 0x4d0c82 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h15 h59 h61 h79 h86 h90 h95 h103 h109 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u84 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have good : Claims4 f s2569485 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1536,(R u127 (R u117 Z2843 117) 127),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z520,Z2011,(R u61 Z3186 61),Z520⟩,⟨Z823,Z2231,Z3719,Z823⟩,⟨Z1238,(R u127 (R u109 Z2420 109) 127),(R (R Z3978 u15 15) u79 79),Z1238⟩⟩,⟨⟨Z176,(R u34 Z1723 34),Z2912,Z176⟩,⟨Z588,(R Z2059 u103 103),Z3327,Z588⟩,⟨Z963,Z2261,Z3784,Z963⟩,⟨(R (R Z1367 u31 31) u59 59),(R u117 Z2525 117),Z4075,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1799,Z2977,(R (R Z296 u66 66) u86 86)⟩,⟨(R u109 Z664 109),(R u34 Z2125 34),Z3543,(R u109 Z664 109)⟩,⟨(R u117 Z1065 117),(R u109 Z2315 109),Z3858,(R u117 Z1065 117)⟩,⟨Z1413,Z2690,Z1413,Z1413⟩⟩,⟨⟨(R u65 Z440 65),(R u117 (R u109 Z1898 109) 117),Z3111,(R u65 Z440 65)⟩,⟨Z791,(R (R Z2193 u47 47) u59 59),Z3620,Z791⟩,⟨Z1184,(R u109 Z2359 109),Z3925,Z1184⟩,⟨Z1481,(R (R u117 Z2750 117) u125 125),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1552 u86 86) u90 90),(R (R Z2880 u55 55) u64 64),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z541,(R u39 Z2019 39),Z3221,Z541⟩,⟨(R Z827 u79 79),Z2240,Z3756,(R Z827 u79 79)⟩,⟨Z1277,(R (R Z2459 u47 47) u64 64),Z4041,Z1277⟩⟩,⟨⟨(R u84 Z187 84),(R u98 Z1739 98),(R u61 Z2930 61),(R u84 Z187 84)⟩,⟨Z612,(R (R Z2089 u33 33) u45 45),Z3339,Z612⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2267,Z3792,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z4122,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),(R u98 Z1829 98),Z2994,(R u39 (R u7 Z319 7) 39)⟩,⟨Z701,(R u98 Z2148 98),Z3572,Z701⟩,⟨(R u18 Z1083 18),(R (R u109 Z2326 109) u125 125),Z3864,(R u18 Z1083 18)⟩,⟨(R u84 Z1428 84),(R u117 Z2727 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1918 34),(R (R Z3119 u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z795,Z2200,Z3641,Z795⟩,⟨Z1202,(R u109 Z2364 109),Z3938,Z1202⟩,⟨(R (R Z1497 u95 95) u125 125),Z2767,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1629 u31 31) u64 64),Z2888,(R u65 Z118 65)⟩,⟨Z548,Z2051,(R (R Z3225 u125 125) u128 128),Z548⟩,⟨(R u84 Z948 84),Z2252,Z3761,(R u84 Z948 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2472,Z4049,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z226 65),(R u39 Z1763 39),Z2948,(R u65 Z226 65)⟩,⟨Z617,(R u109 Z2096 109),Z3491,Z617⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2273,Z3828,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1394,(R Z2645 u123 123),Z4140,Z1394⟩⟩,⟨⟨(R Z402 u71 71),(R u98 Z1839 98),(R (R Z3015 u90 90) u114 114),(R Z402 u71 71)⟩,⟨Z716,(R u98 Z2157 98),Z3579,Z716⟩,⟨(R u7 Z1135 7),Z2341,Z3875,(R u7 Z1135 7)⟩,⟨(R u84 Z1438 84),(R u117 Z2733 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨Z471,(R u98 Z1937 98),(R u63 (R u61 Z3128 61) 63),Z471⟩,⟨Z815,(R Z2221 u123 123),Z3680,Z815⟩,⟨Z1217,Z2369,(R (R Z3963 u15 15) u79 79),Z1217⟩,⟨Z1503,(R u117 Z2781 117),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z1654 u95 95) u128 128),(R Z2907 u128 128),(R Z139 u71 71)⟩,⟨(R Z560 u79 79),Z2055,(R u127 Z3260 127),(R Z560 u79 79)⟩,⟨(R u84 Z952 84),Z2256,Z3765,(R u84 Z952 84)⟩,⟨Z1341,(R Z2486 u128 128),Z4062,Z1341⟩⟩,⟨⟨(R u65 Z239 65),Z1792,(R Z2963 u125 125),(R u65 Z239 65)⟩,⟨Z652,(R u109 Z2109 109),Z3521,Z652⟩,⟨Z1023,(R u109 Z2307 109),Z3832,Z1023⟩,⟨Z1400,Z2653,Z1400,Z1400⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z1877 u33 33) u45 45) u53 53),(R (R Z3092 u59 59) u64 64),(R u1 Z414 1)⟩,⟨Z777,(R u98 Z2163 98),Z3616,Z777⟩,⟨(R (R Z1179 u71 71) u95 95),Z2345,Z3909,(R (R Z1179 u71 71) u95 95)⟩,⟨(R u61 Z1465 61),(R u117 Z2742 117),(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u98 Z1948 98),(R u61 Z3182 61),(R (R Z509 u66 66) u90 90)⟩,⟨Z819,Z2226,Z3704,Z819⟩,⟨(R u84 Z1227 84),Z2375,(R (R Z3970 u15 15) u79 79),(R u84 Z1227 84)⟩,⟨Z1515,(R (R Z2805 u86 86) u114 114),Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1542,(R u127 (R u117 Z2847 117) 127),(R u65 Z24 65)⟩,⟨Z522,(R u39 Z2013 39),(R u61 Z3187 61),Z522⟩,⟨(R Z824 u79 79),Z2233,Z3721,(R Z824 u79 79)⟩,⟨(R Z1260 u17 17),Z2435,(R (R Z3979 u15 15) u79 79),(R Z1260 u17 17)⟩⟩,⟨⟨(R u84 Z184 84),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u61 Z2917 61),(R u84 Z184 84)⟩,⟨Z595,(R Z2060 u103 103),Z3328,Z595⟩,⟨(R u84 (R u82 Z997 82) 84),Z2262,Z3786,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1370,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4077,Z1370⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1826 98),Z2978,(R (R Z298 u66 66) u86 86)⟩,⟨(R Z665 u79 79),(R u34 Z2137 34),Z3560,(R Z665 u79 79)⟩,⟨(R u117 Z1069 117),(R u109 Z2317 109),Z3860,(R u117 Z1069 117)⟩,⟨(R u84 Z1425 84),(R u84 Z2691 84),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u65 Z441 65),Z1905,Z3113,(R u65 Z441 65)⟩,⟨Z792,(R (R Z2195 u47 47) u59 59),Z3632,Z792⟩,⟨Z1190,(R u109 Z2361 109),Z3929,Z1190⟩,⟨Z1490,(R (R u117 Z2751 117) u125 125),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1606,(R (R Z2881 u55 55) u64 64),(R u7 (R u1 Z99 1) 7)⟩,⟨Z542,(R u39 Z2020 39),Z3222,Z542⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z2241,Z3758,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1280,(R (R Z2460 u47 47) u64 64),Z4044,Z1280⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u61 Z2931 61),(R u7 (R u1 Z206 1) 7)⟩,⟨Z613,(R (R Z2090 u33 33) u45 45),Z3439,Z613⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2268,Z3813,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2641 u123 123),Z4135,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z393,(R u98 Z1836 98),Z2997,Z393⟩,⟨Z705,(R u98 Z2151 98),Z3575,Z705⟩,⟨(R u18 Z1089 18),(R (R u109 Z2327 109) u125 125),Z3866,(R u18 Z1089 18)⟩,⟨(R u84 Z1429 84),(R u117 Z2729 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1922 34),(R (R Z3120 u123 123) u128 128),(R u65 Z449 65)⟩,⟨Z796,Z2203,Z3661,Z796⟩,⟨(R u84 Z1213 84),(R u109 Z2365 109),(R (R Z3940 u15 15) u79 79),(R u84 Z1213 84)⟩,⟨(R Z1498 u125 125),Z2768,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1630 u31 31) u64 64),Z2897,(R u65 Z128 65)⟩,⟨Z554,Z2052,(R (R Z3226 u125 125) u128 128),Z554⟩,⟨(R u84 Z949 84),Z2253,Z3762,(R u84 Z949 84)⟩,⟨(R u18 Z1297 18),(R Z2482 u128 128),Z4050,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1780,(R (R Z2959 u123 123) u125 125),(R u65 Z227 65)⟩,⟨Z618,(R u109 Z2102 109),Z3495,Z618⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2275,Z3829,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1395,(R Z2646 u123 123),Z4154,Z1395⟩⟩,⟨⟨(R Z403 u71 71),(R u98 Z1840 98),(R (R Z3016 u90 90) u114 114),(R Z403 u71 71)⟩,⟨Z719,(R u98 Z2158 98),Z3596,Z719⟩,⟨(R (R Z1151 u31 31) u55 55),Z2342,Z3881,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1439,(R u117 Z2736 117),Z1439,Z1439⟩⟩,⟨⟨Z472,(R u98 Z1942 98),(R u63 (R u61 Z3137 61) 63),Z472⟩,⟨Z816,(R Z2222 u123 123),Z3683,Z816⟩,⟨Z1218,Z2370,(R (R Z3964 u15 15) u79 79),Z1218⟩,⟨Z1504,(R u117 Z2782 117),Z1504,Z1504⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1655 u95 95) u128 128),(R Z2909 u128 128),Z172⟩,⟨(R Z561 u79 79),Z2056,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z561 u79 79)⟩,⟨(R u84 Z953 84),Z2257,Z3769,(R u84 Z953 84)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2487 u128 128),Z4064,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z275,(R (R Z1793 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z275⟩,⟨(R u109 Z653 109),(R Z2114 u97 97),Z3536,(R u109 Z653 109)⟩,⟨(R (R Z1048 u17 17) u53 53),(R u109 Z2309 109),Z3848,(R (R Z1048 u17 17) u53 53)⟩,⟨Z1401,Z2679,Z1401,Z1401⟩⟩,⟨⟨(R u1 Z420 1),(R u117 (R u109 Z1886 109) 117),(R (R Z3093 u59 59) u64 64),(R u1 Z420 1)⟩,⟨Z788,Z2166,Z3617,Z788⟩,⟨(R (R Z1180 u71 71) u95 95),(R u109 Z2356 109),Z3912,(R (R Z1180 u71 71) u95 95)⟩,⟨(R Z1468 u31 31),(R u117 Z2745 117),(R Z1468 u31 31),(R Z1468 u31 31)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z1949 98),(R u61 Z3183 61),(R (R Z510 u66 66) u90 90)⟩,⟨Z820,Z2228,Z3706,Z820⟩,⟨Z1228,Z2381,(R (R Z3972 u15 15) u79 79),Z1228⟩,⟨Z1516,(R u127 (R u117 Z2834 117) 127),Z1516,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1547 u86 86) u90 90),(R u127 Z2850 127),(R u65 Z25 65)⟩,⟨Z528,(R u39 Z2014 39),(R Z3203 u64 64),Z528⟩,⟨(R Z825 u79 79),Z2235,Z3722,(R Z825 u79 79)⟩,⟨Z1273,(R (R Z2456 u47 47) u64 64),(R (R Z3980 u15 15) u79 79),Z1273⟩⟩,⟨⟨Z185,(R u98 Z1735 98),(R u61 Z2918 61),Z185⟩,⟨Z596,Z2064,Z3335,Z596⟩,⟨(R u84 (R u82 Z998 82) 84),Z2265,Z3789,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1381,(R (R Z2616 u55 55) u59 59),Z4115,Z1381⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),(R u98 Z1827 98),(R Z2990 u50 50),(R u39 (R u7 Z310 7) 39)⟩,⟨Z694,Z2140,Z3561,Z694⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R u109 Z2323 109) u125 125),Z3861,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1426,(R u84 Z2692 84),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1910 34),Z3117,(R u65 Z443 65)⟩,⟨Z793,(R (R Z2196 u47 47) u59 59),Z3635,Z793⟩,⟨Z1191,(R u109 Z2362 109),Z3931,Z1191⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R u117 Z2752 117) u125 125),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1623,(R (R Z2883 u55 55) u64 64),(R u65 Z116 65)⟩,⟨Z546,(R u39 Z2021 39),Z3223,Z546⟩,⟨Z917,Z2242,Z3759,Z917⟩,⟨(R (R Z1282 u81 81) u90 90),Z2466,Z4046,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1746,Z2946,(R u7 (R u1 Z207 1) 7)⟩,⟨Z615,(R u109 Z2091 109),Z3458,Z615⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2269,Z3817,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2642 u123 123),Z4137,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z400 u71 71),(R u98 Z1837 98),Z3003,(R Z400 u71 71)⟩,⟨Z713,(R u98 Z2152 98),Z3577,Z713⟩,⟨Z1129,(R (R u109 Z2328 109) u125 125),Z3869,Z1129⟩,⟨Z1430,(R u117 Z2730 117),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),(R u65 Z450 65)⟩,⟨Z797,(R Z2217 u123 123),Z3665,Z797⟩,⟨(R u84 Z1214 84),Z2367,Z3955,(R u84 Z1214 84)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2776 u50 50) u53 53),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1631 u31 31) u64 64),Z2901,(R u65 Z129 65)⟩,⟨Z558,Z2053,(R (R Z3227 u125 125) u128 128),Z558⟩,⟨(R u84 Z950 84),Z2254,Z3763,(R u84 Z950 84)⟩,⟨(R u18 Z1303 18),(R Z2484 u128 128),Z4056,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1781,(R (R Z2960 u123 123) u125 125),(R u65 Z237 65)⟩,⟨Z650,(R u109 Z2103 109),Z3496,Z650⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u109 Z2303 109),Z3830,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1397,Z2647,Z4155,Z1397⟩⟩,⟨⟨(R Z404 u71 71),Z1850,(R (R Z3017 u90 90) u114 114),(R Z404 u71 71)⟩,⟨Z720,(R u98 Z2160 98),Z3613,Z720⟩,⟨(R (R Z1176 u71 71) u95 95),Z2343,Z3895,(R (R Z1176 u71 71) u95 95)⟩,⟨(R u84 Z1440 84),(R u117 Z2738 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨Z486,(R u98 Z1943 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z486⟩,⟨Z817,Z2223,Z3684,Z817⟩,⟨(R u84 Z1225 84),Z2371,(R (R Z3965 u15 15) u79 79),(R u84 Z1225 84)⟩,⟨Z1513,(R u117 Z2787 117),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z1656 u95 95) u128 128),(R Z2910 u128 128),(R u84 Z173 84)⟩,⟨(R Z564 u79 79),Z2057,Z3321,(R Z564 u79 79)⟩,⟨Z960,Z2258,Z3773,Z960⟩,⟨(R (R Z1364 u31 31) u59 59),Z2488,Z4070,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z282,(R (R Z1794 u97 97) u103 103),Z2965,Z282⟩,⟨(R u109 Z654 109),Z2117,Z3539,(R u109 Z654 109)⟩,⟨Z1063,(R u109 Z2311 109),Z3849,Z1063⟩,⟨Z1404,(R u84 Z2680 84),Z1404,Z1404⟩⟩,⟨⟨(R u1 Z421 1),(R u109 Z1887 109),(R (R Z3094 u59 59) u64 64),(R u1 Z421 1)⟩,⟨Z789,Z2170,Z3618,Z789⟩,⟨(R (R Z1181 u71 71) u95 95),(R u109 Z2357 109),(R (R Z3919 u15 15) u79 79),(R (R Z1181 u71 71) u95 95)⟩,⟨Z1478,(R (R u117 Z2747 117) u125 125),Z1478,Z1478⟩⟩,⟨⟨Z512,(R u98 Z1950 98),(R u61 Z3184 61),Z512⟩,⟨Z821,Z2229,Z3708,Z821⟩,⟨(R Z1232 u86 86),(R u127 (R u109 Z2411 109) 127),(R (R Z3975 u15 15) u79 79),(R Z1232 u86 86)⟩,⟨Z1529,(R u127 Z2837 127),Z1529,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1551 u86 86) u90 90),Z2872,(R u65 Z28 65)⟩,⟨Z532,(R u39 Z2016 39),Z3220,Z532⟩,⟨(R Z826 u79 79),Z2236,Z3724,(R Z826 u79 79)⟩,⟨Z1274,(R (R Z2458 u47 47) u64 64),Z4035,Z1274⟩⟩,⟨⟨(R u84 Z186 84),(R u98 Z1736 98),(R u61 Z2919 61),(R u84 Z186 84)⟩,⟨Z598,Z2068,Z3337,Z598⟩,⟨(R u84 (R u82 Z999 82) 84),Z2266,Z3791,(R u84 (R u82 Z999 82) 84)⟩,⟨(R Z1388 u95 95),(R (R Z2619 u55 55) u59 59),Z4118,(R Z1388 u95 95)⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),(R u98 Z1828 98),Z2992,(R u39 (R u7 Z316 7) 39)⟩,⟨Z695,(R u98 Z2145 98),Z3566,Z695⟩,⟨(R u18 Z1081 18),(R (R u109 Z2325 109) u125 125),Z3863,(R u18 Z1081 18)⟩,⟨Z1427,(R u84 Z2693 84),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128),(R u65 Z446 65)⟩,⟨Z794,Z2197,Z3639,Z794⟩,⟨Z1192,(R u109 Z2363 109),Z3934,Z1192⟩,⟨(R (R Z1496 u95 95) u125 125),Z2753,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1628 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),(R u65 Z117 65)⟩,⟨Z547,Z2031,(R (R Z3224 u125 125) u128 128),Z547⟩,⟨Z935,Z2250,Z3760,Z935⟩,⟨(R (R Z1285 u81 81) u90 90),Z2468,Z4048,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R u39 Z1751 39),Z2947,(R u65 Z225 65)⟩,⟨Z616,Z2093,Z3488,Z616⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2271,Z3826,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2643,Z4139,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z401 u71 71),(R u98 Z1838 98),(R (R Z3013 u90 90) u114 114),(R Z401 u71 71)⟩,⟨Z715,(R u98 Z2154 98),Z3578,Z715⟩,⟨Z1130,Z2329,Z3874,Z1130⟩,⟨(R u84 Z1437 84),(R u117 Z2732 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1936 98),(R u63 (R u61 Z3125 61) 63),(R u65 Z452 65)⟩,⟨Z814,(R Z2219 u123 123),Z3670,Z814⟩,⟨(R u84 Z1215 84),Z2368,Z3960,(R u84 Z1215 84)⟩,⟨Z1500,(R (R Z2778 u50 50) u53 53),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1646,(R Z2906 u128 128),(R u65 Z130 65)⟩,⟨(R Z559 u79 79),Z2054,(R Z3228 u125 125),(R Z559 u79 79)⟩,⟨(R u84 Z951 84),Z2255,Z3764,(R u84 Z951 84)⟩,⟨Z1311,(R Z2485 u128 128),Z4059,Z1311⟩⟩,⟨⟨(R u65 Z238 65),Z1782,(R (R Z2961 u123 123) u125 125),(R u65 Z238 65)⟩,⟨(R u109 Z651 109),Z2106,Z3517,(R u109 Z651 109)⟩,⟨(R u84 Z1021 84),(R u109 Z2306 109),Z3831,(R u84 Z1021 84)⟩,⟨Z1398,Z2652,Z4166,Z1398⟩⟩,⟨⟨Z405,Z1852,Z3085,Z405⟩,⟨Z722,(R u98 Z2161 98),Z3614,Z722⟩,⟨(R Z1177 u95 95),Z2344,(R (R Z3897 u15 15) u79 79),(R Z1177 u95 95)⟩,⟨Z1447,(R u117 Z2739 117),Z1447,Z1447⟩⟩,⟨⟨Z498,(R u98 Z1944 98),Z3177,Z498⟩,⟨Z818,Z2224,Z3686,Z818⟩,⟨(R u84 Z1226 84),Z2374,(R (R Z3966 u15 15) u79 79),(R u84 Z1226 84)⟩,⟨Z1514,Z2793,Z1514,Z1514⟩⟩⟩,⟨⟨⟨Z174,(R (R Z1657 u95 95) u128 128),(R Z2911 u128 128),Z174⟩,⟨Z565,(R Z2058 u103 103),Z3325,Z565⟩,⟨Z962,Z2259,Z3774,Z962⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4073,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z288,(R (R Z1795 u97 97) u103 103),Z2966,Z288⟩,⟨(R u109 Z663 109),(R u34 Z2122 34),Z3542,(R u109 Z663 109)⟩,⟨(R u117 Z1064 117),(R u109 Z2313 109),Z3854,(R u117 Z1064 117)⟩,⟨Z1406,(R u84 Z2682 84),Z1406,Z1406⟩⟩,⟨⟨(R u1 Z424 1),(R u117 Z1888 117),(R (R Z3096 u59 59) u64 64),(R u1 Z424 1)⟩,⟨Z790,(R (R Z2191 u47 47) u59 59),Z3619,Z790⟩,⟨Z1182,(R u109 Z2358 109),Z3923,Z1182⟩,⟨Z1479,(R (R u117 Z2748 117) u125 125),Z1479,Z1479⟩⟩,⟨⟨Z515,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u61 Z3185 61),Z515⟩,⟨Z822,Z2230,Z3716,Z822⟩,⟨Z1235,(R u127 Z2414 127),(R (R Z3977 u15 15) u79 79),Z1235⟩,⟨Z1530,(R u127 Z2841 127),Z1530,Z1530⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
