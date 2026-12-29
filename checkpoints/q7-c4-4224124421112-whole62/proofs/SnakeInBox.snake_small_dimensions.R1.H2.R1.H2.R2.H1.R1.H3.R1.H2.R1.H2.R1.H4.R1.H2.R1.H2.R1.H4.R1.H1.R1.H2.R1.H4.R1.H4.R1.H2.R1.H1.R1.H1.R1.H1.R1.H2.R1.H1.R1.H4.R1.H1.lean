import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136901614280857) (lf 6510338139) (lf 3457387)) (node (lf 1253401) (lf 118211393167559) (lf 9150634525732254580904) (lf 10201284632)) (node (lf 8486322021408760414342) (lf 13960339654) (lf 136905641238713) (lf 113261375242286)) (node (lf 62125695688721) (lf 12617996333166656897094) (lf 3506487) (lf 15436636262))) (node (node (lf 22541666230281) (lf 35738221912093) (lf 123709890961617) (lf 3506547)) (node (lf 35736342732817) (lf 7047094345) (lf 16175177933) (lf 13087506460)) (node (lf 15637881001) (lf 132505178595533) (lf 1056863) (lf 117659958689846)) (node (lf 1466419) (lf 48934106505241) (lf 3522881) (lf 13825359950))) (node (node (lf 112710479126669) (lf 96716463925156082222497824) (lf 1908965) (lf 3473791)) (node (lf 368681) (lf 58829979639883) (lf 132507057660081) (lf 475171)) (node (lf 7315234859) (lf 8855378520966094717072) (lf 3449251) (lf 15033172026)) (node (lf 12685058227) (lf 136903762043033) (lf 3408215) (lf 16107044954))) (node (node (lf 46731190542357) (lf 1679561) (lf 66528037642343) (lf 126453501706256)) (node (lf 56628540203047) (lf 15906480331) (lf 66528306159669) (lf 1876131)) (node (lf 1433647) (lf 6241820755) (lf 3326245) (lf 15435874368)) (node (lf 35737953558581) (lf 1558297154224275530) (lf 3490145) (lf 1876082)))) (node (node (node (lf 1335435) (lf 1116994424494424216) (lf 6376087631) (lf 3244397)) (node (lf 10330573028833030774792) (lf 127008023109831) (lf 59930564976683) (lf 126454038577176)) (node (lf 3825541159) (lf 53331750412361) (lf 136905574121656) (lf 11677769774)) (node (lf 62126769446929) (lf 14564384979) (lf 3326265) (lf 933955))) (node (node (lf 900812294652502150) (lf 103915929829532) (lf 15101264080) (lf 3342709)) (node (lf 53328528744465) (lf 15638012103) (lf 1080994217999302828) (lf 123155772080156)) (node (lf 58827026571307) (lf 114912858284177) (lf 8658034801) (lf 15369420854)) (node (lf 63225878470707) (lf 66526963769417) (lf 3227973) (lf 14362124374))) (node (node (lf 918828892453707914) (lf 96718788228421268019740704) (lf 57731273482311) (lf 85771570872336)) (node (lf 1482915) (lf 112163810721930) (lf 132506990543024) (lf 1597475)) (node (lf 7315365933) (lf 63228026200147) (lf 3383707) (lf 868410)) (node (lf 16443187381) (lf 136904298930377) (lf 3539287) (lf 15369764960))) (node (node (lf 116560313417877) (lf 1876173) (lf 66527500754985) (lf 136349106503696)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 16712114357) (lf 1335402)) (node (lf 11142112670088899674150) (lf 5973385237) (lf 3162411) (lf 16643981376)) (node (lf 66524816023607) (lf 53332555816989) (lf 3342691) (lf 131956831289446)))) (node (node (node (lf 581639) (lf 1414164371881812010) (lf 53332555800609) (lf 3375473)) (node (lf 1286173) (lf 7896134315035445444742) (lf 1630362445917274154) (lf 136349643374616)) (node (lf 7046897705) (lf 62127843434513) (lf 2007277) (lf 131953073193006)) (node (lf 132503030849705) (lf 1777753) (lf 3506491) (lf 117661569302606))) (node (node (lf 5033517067) (lf 4228341815) (lf 106994141352965631956762658) (lf 3449251)) (node (lf 319523) (lf 14027399305) (lf 62129722499121) (lf 10469851164)) (node (lf 58827831861259) (lf 132506252353741) (lf 8657969217) (lf 12214747190)) (node (lf 1482805) (lf 123709622509781) (lf 3162439) (lf 131955757547606))) (node (node (lf 114910844559501) (lf 1630403) (lf 1612345298024710182) (lf 9664151568)) (node (lf 1482925) (lf 7315497035) (lf 64329148424243) (lf 14362001443)) (node (lf 15906218155) (lf 63227757748243) (lf 3424537) (lf 548928)) (node (lf 31339772796967) (lf 9150593986187843240136) (lf 3440987) (lf 15033319520))) (node (node (lf 12282175623) (lf 47834058006599) (lf 136905372803303) (lf 95667712540696)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 66528306077753) (lf 1335410)) (node (lf 11812593834) (lf 14832836821) (lf 3440943) (lf 737347)) (node (lf 66524816023605) (lf 12839366271999003951132) (lf 3457383) (lf 933994)))) (node (node (node (lf 1368199) (lf 35738222026797) (lf 106389051217826615441096736) (lf 3506545)) (node (lf 990895282651824268) (lf 5436416071) (lf 62129722712109) (lf 100066027552796)) (node (lf 12416589993) (lf 62128917192777) (lf 1941693) (lf 12214337590)) (node (lf 797232803100295312) (lf 53332287348809) (lf 3375425) (lf 15369617486))) (node (node (lf 13624500363) (lf 35738222010401) (lf 860261) (lf 3359103)) (node (lf 1368227) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 11677319203)) (node (lf 95668988559498) (lf 123709085524113) (lf 3195139) (lf 1597498)) (node (lf 4094107701) (lf 136904298930391) (lf 3457359) (lf 827482))) (node (node (lf 114361021636744) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 1368103) (lf 7315628109) (lf 1666395641519685682) (lf 15033172003)) (node (lf 12684992653) (lf 14228807874) (lf 3178789) (lf 737344)) (node (lf 1396149973036711974) (lf 51133398278219) (lf 3244381) (lf 1876074))) (node (node (lf 1761415) (lf 56630151012359) (lf 136904835915945) (lf 10201096216)) (node (lf 127005338427527) (lf 114912858300615) (lf 13872528070710125199416) (lf 11677417518)) (node (lf 35737416622125) (lf 16443416725) (lf 3359031) (lf 1876035)) (node (lf 94300641405253634983526424) (lf 123709890863261) (lf 3309929) (lf 16643981426))))) (node (node (node (node (lf 1138823) (lf 136901614182553) (lf 6510338135) (lf 3506539)) (node (lf 48932092911641) (lf 127007486189767) (lf 9150666052578913616040) (lf 123155503644696)) (node (lf 8486322024707295297670) (lf 13893189830) (lf 136905641107641) (lf 117659421818926)) (node (lf 35737416605713) (lf 1540282755513507922) (lf 3522871) (lf 1597546))) (node (node (lf 40133852274697) (lf 11658617006051033448476) (lf 123709823844560) (lf 3178869)) (node (lf 53328528777233) (lf 7047159881) (lf 16175177901) (lf 113260167282716)) (node (lf 8560118009301034123400) (lf 114912858316945) (lf 1056831) (lf 12214550582)) (node (lf 63225610018867) (lf 66526426882073) (lf 3547567) (lf 136353267253326))) (node (node (lf 112711552966797) (lf 96718788228421268288241712) (lf 1941733) (lf 3506559)) (node (lf 10773348927599370633250) (lf 58829174300683) (lf 132506789224625) (lf 1335354)) (node (lf 4094042157) (lf 1728595) (lf 3482023) (lf 827450)) (node (lf 16443154611) (lf 136904298930389) (lf 3424599) (lf 933978))) (node (node (lf 99516339658901) (lf 1745097) (lf 62129454243913) (lf 9664544784)) (node (lf 56628003266567) (lf 13758980237) (lf 13724904574675183108148) (lf 15435874339)) (node (lf 26941189349415) (lf 7852433491) (lf 3162407) (lf 868416)) (node (lf 31339772813337) (lf 1810525) (lf 3514795) (lf 16643981413)))) (node (node (node (lf 1597579) (lf 33539064487979) (lf 6376054863) (lf 3309933)) (node (lf 972878684850651272) (lf 118211393151111) (lf 58830516477995) (lf 10201415704)) (node (lf 7046766631) (lf 44535523123217) (lf 136905573990584) (lf 15369355310)) (node (lf 97318524526737) (lf 14564384967) (lf 3359035) (lf 1597554))) (node (node (lf 1138699) (lf 4362592315) (lf 1859683) (lf 3252619)) (node (lf 53330676293657) (lf 13490512009) (lf 1974385) (lf 10469810204)) (node (lf 58827831877675) (lf 132506252353743) (lf 8658034785) (lf 126456051843126)) (node (lf 63225610002451) (lf 53332287234073) (lf 3260741) (lf 15369683030))) (node (node (lf 5301985297) (lf 581699) (lf 1612345848116297798) (lf 10939924496)) (node (lf 1417385) (lf 1679437) (lf 132506722107568) (lf 1597603)) (node (lf 11879686315) (lf 63227623530515) (lf 3211535) (lf 16107044922)) (node (lf 16443154581) (lf 123709622395033) (lf 3211609) (lf 126458870415456))) (node (node (lf 1253511) (lf 1876181) (lf 108807456308923179341512744) (lf 85772107743256)) (node (lf 88859811120682653817520134) (lf 15906611405) (lf 1117027413064843444) (lf 16107044899)) (node (lf 96768768688294) (lf 7852499029) (lf 3244331) (lf 13826023502)) (node (lf 31339772715033) (lf 53332555767837) (lf 3359079) (lf 15435972710)))) (node (node (node (lf 4765048839) (lf 1414164371814629418) (lf 70925010313297) (lf 3441009)) (node (lf 51131384602653) (lf 8486430125394151096454) (lf 1630361895557480490) (lf 10469269532)) (node (lf 11879653543) (lf 62128917192781) (lf 2007261) (lf 11677876270)) (node (lf 132503030849681) (lf 53332287348821) (lf 3522875) (lf 13825163342))) (node (node (lf 1155211) (lf 4228341807) (lf 125359560868002) (lf 3187075)) (node (lf 352291) (lf 15638143177) (lf 62129454063665) (lf 131951865233436)) (node (lf 90067113590792198824411146) (lf 123709085556881) (lf 8657838145) (lf 136351656640566)) (node (lf 3825639475) (lf 136903762043093) (lf 3211591) (lf 14362230870))) (node (node (lf 96766755176584) (lf 1663171) (lf 128108608413863) (lf 9664200720)) (node (lf 1876141) (lf 6241787981) (lf 63228563054643) (lf 14362632278)) (node (lf 12685025453) (lf 63228026183699) (lf 3490073) (lf 1597504)) (node (lf 11437260579666835947558) (lf 8265118743802991411352) (lf 3473755) (lf 136354475212896))) (node (node (lf 14429659271) (lf 56630151028807) (lf 132506789404873) (lf 100065759117336)) (node (lf 127005875314855) (lf 1695823) (lf 66528305946681) (lf 16643981347)) (node (lf 11812593830) (lf 16443449557) (lf 3457327) (lf 1597530)) (node (lf 35737953443865) (lf 15101305045) (lf 3506535) (lf 16643981418)))) (node (node (node (lf 1630343) (lf 35738222026781) (lf 106390194929471084095537184) (lf 3539313)) (node (lf 18143888220177) (lf 5973286983) (lf 62129722466349) (lf 10469457948)) (node (lf 11879653513) (lf 53331750363153) (lf 1810621) (lf 12214362166)) (node (lf 1080961229026328720) (lf 66526963769431) (lf 3440961) (lf 126457662455886))) (node (node (lf 95117487743115) (lf 35738221944865) (lf 893029) (lf 3383707)) (node (lf 1400995) (lf 1663051) (lf 13577380161131920359472) (lf 11678277678)) (node (lf 1417261) (lf 132505178546321) (lf 3293443) (lf 13825065018)) (node (lf 3825639445) (lf 123709622509721) (lf 3490127) (lf 1876058))) (node (node (lf 5570453523) (lf 1646787) (lf 127558852591782) (lf 9664413712)) (node (lf 30239724216359) (lf 6241755149) (lf 1666395090623021106) (lf 15033720928)) (node (lf 15906349229) (lf 14363025602) (lf 3195173) (lf 15033172032)) (node (lf 12416639143) (lf 12765570287955625001034) (lf 3318163) (lf 16107044965))) (node (node (lf 1761463) (lf 56630687883271) (lf 136905372803273) (lf 13087473688)) (node (lf 127005875298439) (lf 114363102478534) (lf 13872528070710125068344) (lf 11677466670)) (node (lf 35737416622121) (lf 9003002018649834406036) (lf 3408183) (lf 1597541)) (node (lf 136901614297269) (lf 15101304989) (lf 3342697) (lf 136901614297269))))) (node (node (node (node (lf 1335431) (lf 833265998702641304) (lf 6510338127) (lf 3539307)) (node (lf 48932092846089) (lf 113812943986823) (lf 59930565173323) (lf 10201374744)) (node (lf 1384489) (lf 1712209) (lf 136904835801273) (lf 11677679662)) (node (lf 62126769446957) (lf 1540282755513507910) (lf 3211577) (lf 16107044931))) (node (node (lf 92918464454791) (lf 12685058205) (lf 15101296856) (lf 3277173)) (node (lf 53330676293661) (lf 14027399367) (lf 132507057627309) (lf 117658213859356)) (node (lf 1400875) (lf 123709085573321) (lf 778303) (lf 123157516910646)) (node (lf 63225878454323) (lf 66526963769429) (lf 3178821) (lf 14362034262))) (node (node (lf 918820095555379338) (lf 96718788228421268288241696) (lf 2007269) (lf 3539327)) (node (lf 1384611) (lf 58829979607051) (lf 132506990739664) (lf 524323)) (node (lf 3288702989) (lf 50033618231379) (lf 3514795) (lf 1876026)) (node (lf 12685090997) (lf 123709622493337) (lf 3473751) (lf 16643981402))) (node (node (lf 117110136348821) (lf 1876169) (lf 62129454243881) (lf 131951059927056)) (node (lf 56628540137479) (lf 14832771277) (lf 13724918087123332661300) (lf 15436374118)) (node (lf 3288719403) (lf 6241853525) (lf 3211559) (lf 16107044928)) (node (lf 35737953558569) (lf 53332555817045) (lf 3539297) (lf 16644874360)))) (node (node (node (lf 106663500660870) (lf 11584834534455804051498) (lf 1843297) (lf 3342701)) (node (lf 1286283) (lf 127007486173319) (lf 1630362445917470794) (lf 131951596797976)) (node (lf 3825606697) (lf 62128917192783) (lf 136904768684216) (lf 126455514972206)) (node (lf 132503030849709) (lf 14430134471) (lf 3391803) (lf 16643981379))) (node (node (lf 352267) (lf 4362592311) (lf 63229100089443) (lf 3375481)) (node (lf 53330676293649) (lf 14564335817) (lf 62129722695761) (lf 15369207836)) (node (lf 58827831894059) (lf 123709085573265) (lf 8658034753) (lf 12214681654)) (node (lf 63225878437907) (lf 66526963769369) (lf 3293509) (lf 126458199326806))) (node (node (lf 1216014781417340934) (lf 680003) (lf 1612345848116297766) (lf 95667175669776)) (node (lf 1482921) (lf 5436448843) (lf 1085497268139327664) (lf 13825064995)) (node (lf 12684992683) (lf 63228026216531) (lf 3293455) (lf 933946)) (node (lf 9002857885867424759956) (lf 136904298930329) (lf 3359067) (lf 15033253984))) (node (node (lf 1499289) (lf 1026937276964864194) (lf 108807751456828358694338600) (lf 10200834072)) (node (lf 100617059377319) (lf 14832738445) (lf 2039929) (lf 16107462768)) (node (lf 96768768688294) (lf 14832804051) (lf 3309867) (lf 14362001475)) (node (lf 66524279136281) (lf 53332555702301) (lf 3408231) (lf 136354877866086)))) (node (node (node (lf 11208302727) (lf 1548349) (lf 53332287299617) (lf 3457393)) (node (lf 10478164998020239958036) (lf 8486466154191170060422) (lf 1941613) (lf 10940022812)) (node (lf 12416524455) (lf 53331750395921) (lf 2007229) (lf 136351119769646)) (node (lf 132503030833297) (lf 66526426882133) (lf 3277117) (lf 123159127523406))) (node (node (lf 1400971) (lf 4228309039) (lf 1876069) (lf 3219847)) (node (lf 417827) (lf 14564270217) (lf 13577380161132188991568) (lf 10469916700)) (node (lf 96218878664843) (lf 132505178579089) (lf 3162371) (lf 524346)) (node (lf 4094074931) (lf 119311441764505) (lf 3408207) (lf 136353804124246))) (node (node (lf 114358941221000) (lf 1728707) (lf 127558852821190) (lf 13087408144)) (node (lf 1876149) (lf 7315529805) (lf 1666395641519816786) (lf 737315)) (node (lf 11879686285) (lf 102157552558725185994768402) (lf 3375389) (lf 13825065024)) (node (lf 1396149973103861810) (lf 9150562459341049888920) (lf 3490139) (lf 15435874405))) (node (node (lf 14429905049) (lf 56630687899719) (lf 132506789404841) (lf 10201022488)) (node (lf 100617059360903) (lf 44535523139655) (lf 66527500640313) (lf 16644333688)) (node (lf 11745444006) (lf 14564368533) (lf 3506479) (lf 15033172035)) (node (lf 66524816023593) (lf 123709890928797) (lf 3211625) (lf 16107061360)))) (node (node (node (lf 13356032135) (lf 33539064438813) (lf 106390194929471084095471648) (lf 3391859)) (node (lf 35736342732825) (lf 7047028807) (lf 13429720636300764741676) (lf 10469507100)) (node (lf 15637815465) (lf 62128917192721) (lf 16443613405) (lf 13087719478)) (node (lf 1080961229026295952) (lf 53332287348761) (lf 3473729) (lf 13825294414))) (node (node (lf 112709673787531) (lf 35737953509409) (lf 958565) (lf 3408255)) (node (lf 1466531) (lf 50033081294923) (lf 132507057856721) (lf 12214255651)) (node (lf 3288703019) (lf 132506252353681) (lf 3326211) (lf 14362001466)) (node (lf 7852204085) (lf 136903762043081) (lf 3162451) (lf 15435874394))) (node (node (lf 15944596496403) (lf 1679555) (lf 127008761233574) (lf 123154966773776)) (node (lf 56628003282983) (lf 14027432139) (lf 2007157) (lf 1876003)) (node (lf 15906218125) (lf 1744981) (lf 3260709) (lf 827456)) (node (lf 101167352135846) (lf 1558297154291458130) (lf 3375457) (lf 16108003440))) (node (node (lf 14429905031) (lf 98530627489893313900199942) (lf 136905372803241) (lf 113259898847256)) (node (lf 6715398561535624495238) (lf 114363102478534) (lf 13872528070709319761976) (lf 11677491246)) (node (lf 35737416622097) (lf 1761367) (lf 3424567) (lf 1876163)) (node (lf 136901614297257) (lf 14832803997) (lf 3391851) (lf 136901614297257))))) (node (node (node (node (lf 1597575) (lf 1116994424628740264) (lf 6376087639) (lf 3178861)) (node (lf 10330573028833030774804) (lf 127008023060679) (lf 59930565173291) (lf 15369175064)) (node (lf 3288670247) (lf 53331750412365) (lf 136905574121688) (lf 123156980039726)) (node (lf 62126769446953) (lf 1540282755446358086) (lf 3277113) (lf 16107724912))) (node (node (lf 756688309946753158) (lf 12684992669) (lf 15101296848) (lf 3309941)) (node (lf 35736342700049) (lf 14564270279) (lf 15906480301) (lf 10469720092)) (node (lf 32438747504683) (lf 132505178595529) (lf 210015311609918) (lf 12214640694)) (node (lf 63225475784723) (lf 53332287332377) (lf 3195205) (lf 123159664394326))) (node (node (lf 918828891648401546) (lf 96718788228421268288176160) (lf 1892455) (lf 83572547584016)) (node (lf 1417379) (lf 113813212455051) (lf 132506990739632) (lf 1335360)) (node (lf 7315267629) (lf 63227757764691) (lf 3547567) (lf 15435874362)) (node (lf 12416622741) (lf 136903762026649) (lf 3490135) (lf 15033213024))) (node (node (lf 116560313385109) (lf 1745101) (lf 66527500755017) (lf 9664610320)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 16712114389) (lf 868387)) (node (lf 3288719399) (lf 7852466261) (lf 3326247) (lf 933952)) (node (lf 35737953558553) (lf 53332555817037) (lf 3162467) (lf 15435907174)))) (node (node (node (lf 319495) (lf 1414164371881812018) (lf 53332555800657) (lf 3285391)) (node (lf 1278090) (lf 127008023044231) (lf 1630362445917470762) (lf 10201481240)) (node (lf 7046832169) (lf 53331750412305) (lf 1121530463204868280) (lf 11677810734)) (node (lf 97318524493969) (lf 118761685926086) (lf 3440955) (lf 16644595832))) (node (node (lf 614411) (lf 4362592303) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 1335331) (lf 15638077641) (lf 62129722695729) (lf 126454307012636)) (node (lf 58827026554891) (lf 132505178595473) (lf 8657969249) (lf 131953610063926)) (node (lf 12081062050) (lf 103972048106303450790821912) (lf 3342661) (lf 14362165334))) (node (node (lf 82209907429036952849055752) (lf 811075) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 1876137) (lf 6241755211) (lf 64329148555347) (lf 13825761358)) (node (lf 11611234445) (lf 50033618214931) (lf 3490065) (lf 16643981370)) (node (lf 1499191) (lf 136903761928345) (lf 3391835) (lf 131956428636256))) (node (node (lf 1761433) (lf 1630279) (lf 108807751488355205353373736) (lf 10939990040)) (node (lf 127005338443943) (lf 15906480269) (lf 66528306077785) (lf 933923)) (node (lf 96768768688294) (lf 16443416787) (lf 3359023) (lf 14362894422)) (node (lf 35737953542169) (lf 12839352759550854397980) (lf 3424615) (lf 16107044970)))) (node (node (node (lf 13355786375) (lf 35738222026805) (lf 106390194929471084095537232) (lf 3482023)) (node (lf 10478164998020239958028) (lf 1646665) (lf 62129722712141) (lf 95667980976156)) (node (lf 15637749927) (lf 62127843418129) (lf 1941725) (lf 12214288438)) (node (lf 132503030800529) (lf 48934106603545) (lf 3350935) (lf 13825253454))) (node (node (lf 1663115) (lf 35738222010417) (lf 827491) (lf 3416479)) (node (lf 811043) (lf 15638012041) (lf 13577380161132188991536) (lf 136349911810076)) (node (lf 94569476931722) (lf 132506252353737) (lf 3187075) (lf 548922)) (node (lf 7852171315) (lf 123709622509769) (lf 3440975) (lf 15033172058))) (node (node (lf 114361021636748) (lf 1859779) (lf 127558852821158) (lf 113259361976336)) (node (lf 1026919682631073954) (lf 5436448781) (lf 1666395641519816754) (lf 1335386)) (node (lf 15906250925) (lf 117661972979906) (lf 3490077) (lf 14362001472)) (node (lf 1396149973103861798) (lf 9150593986187708924056) (lf 3539291) (lf 15436914790))) (node (node (lf 1499271) (lf 56630687948871) (lf 136904835915977) (lf 10201071640)) (node (lf 127005875364007) (lf 12322848423588720623686) (lf 13872528070710125199448) (lf 100067235512366)) (node (lf 1450033) (lf 16443482325) (lf 3522863) (lf 15033983072)) (node (lf 66524816023577) (lf 15101305037) (lf 3228009) (lf 136355548954736)))) (node (node (node (lf 13745036271623) (lf 35738221977629) (lf 106390194929471083827036192) (lf 3424627)) (node (lf 53328528777241) (lf 5973352521) (lf 13429734148748914294828) (lf 10469531676)) (node (lf 12416524425) (lf 123709085573325) (lf 134156258083004) (lf 113261912113206)) (node (lf 1080961228892078224) (lf 66526426882121) (lf 3506497) (lf 131955220676686))) (node (node (lf 95118293082253) (lf 70922862469153) (lf 1876195) (lf 3441023)) (node (lf 1859747) (lf 58829979623499) (lf 132507057856689) (lf 12215148598)) (node (lf 4094009387) (lf 8265082710607389065360) (lf 3350935) (lf 737338)) (node (lf 7852236853) (lf 119311441666201) (lf 3359063) (lf 868442))) (node (node (lf 29139004497941) (lf 1745091) (lf 1908841) (lf 15369109520)) (node (lf 56628540153895) (lf 14832738507) (lf 66528306159701) (lf 1335397)) (node (lf 8707709976289488486540) (lf 5973385299) (lf 3309861) (lf 1876032)) (node (lf 1515577) (lf 1558297154291458122) (lf 3440993) (lf 933989))) (node (node (lf 117659959230598) (lf 98531217821732469624815622) (lf 8855486620552901755048) (lf 117657945423896)) (node (lf 8486285992611741450374) (lf 13960339658) (lf 136905641238745) (lf 13087653934)) (node (lf 62126769446959) (lf 48934106587207) (lf 3473719) (lf 15435874371)) (node (lf 136901614297241) (lf 14832738461) (lf 3441003) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bea3fdc43b0939 0x194a3fec1810312 0x1ff63fe864d02fe 0x1ffe186840505ed) (w 0x2006125824f0895 0x200e05880b70899 0xbfa402c2ad04d9 0x12ea403c303054a)) (q (w 0x18ec2f548098ffa 0x203631885709017 0x203e3e584610fa5 0x1662408c3ad0d11) (w 0xeb434648138c76 0xbfa40ac7f70f9e 0x151c2d048178646 0x1fb440887ca8b43))) (q (q (w 0x2066318862e9023 0x92427c881b8b36 0x18bc3188612903b 0x62412446138976) (w 0x20861df826c903f 0x1bda411c63b0add 0x177a412c22f045a 0x177e20f862f0c62)) (q (w 0x118427b462f89f6 0x152431c8526904f 0x20ae31d862c9053 0x18e2416c63b0bb9) (w 0x149c2ee882f8c76 0x18b2419c41f1063 0x18ec2c548359016 0x16b42ed855e8b17)))) (q (q (q (w 0x20e612c88378186 0x114441dc5430be1 0x20be417862c907b 0x2106413883f8a4e) (w 0x15e22b7c8130add 0x9bc181482b9056 0x211608b84829087 0xc04423c2dd1009)) (q (w 0x212e16e83009093 0x18e4426c63b0c21 0x9b2427c5270976 0x9b2194c3230652) (w 0x18ac3044851858e 0x127612c849d0b52 0x5a22a7c5e30a9d 0x184c413485381c2))) (q (q (w 0x215618283008c27 0x1aca42bc17f0491 0x149a42cc7c107d2 0x151c322485b8c86) (w 0x86c359485d8a4e 0x2186137830090bf 0x8cc37d48638702 0x8ac116871690cb)) (q (w 0x100420187a490cf 0x1e9c20387b690d3 0x2124181486990d2 0x202623088089093) (w 0x21ae117822b0df1 0x107c27ac4f50975 0x16642ee86110492 0x21be05e800c90db))))) (q (q (q (q (w 0x131a438c1e903a5 0x17aa439c4cb05ce 0xc8413645eb909a 0x5c2426c2a50526) (w 0x162c2cc4875831a 0x176431585a890ef 0x3dc22b487984b2 0x1c643b0847110f7)) (q (w 0x21f63b487650df6 0x10a243fc3cb0851 0x1b4c00648818656 0x8ac12348838ede) (w 0x221e2f185e0910b 0x185c2dc48898b3e 0x222e1e6850e8b73 0x16ea446c3370851))) (q (q (w 0x15042be45bb8bc6 0x173631d85cc911f 0x15142c848918bba 0x163631b858c8b23) (w 0x1d022c8c5910ba9 0x1d62449c7350a66 0x3244ac7b70a66 0x3236bc7730dae)) (q (w 0x3244bc7530d8e 0x3236dc6db0eee 0x234361c7390d86 0xfcc192826c9133) (w 0x226e212842907ee 0x149a44ec28905f5 0xc7c213463f8c7e 0x228613683f7113f)))) (q (q (q (w 0x228e44d83cb078a 0x9b242ec85d0b05 0x229e1fb88a587e6 0x1e92410c3b51041) (w 0x1e42454c4090816 0x1eac3b788ab9146 0x15ca456c4070812 0xc7c13648af8a86)) (q (w 0x22ce3af87551163 0x22d63d584070f75 0x9b4370c6e10019 0x22e631d8578916f) (w 0x22f60eb88bb8b32 0x170a2a2c5450b01 0x18ec2df45c38c62 0x3231dc62d0b7f))) (q (q (w 0x190235fc71d0d7e 0x149c2b988bf8c2e 0x15de2a385768ae7 0xe14460c5c30b6d) (w 0x231609a81709187 0x1d5c39081e90f69 0x1c841cd8732918f 0x16fc2ee48c98e4a)) (q (w 0x1d6c0f487d29197 0x18d42ad48cd8e4a 0x35a2c2c0c30b0a 0x962369c7ab0da6) (w 0x14fc2b048cf8b4a 0x6ec41b453f8186 0x2224123456184b2 0x234611a86fa906f)))))) (q (q (q (q (q (w 0x234e107858d0af5 0x229a46ac0f702e5 0x18dc2e748d7866e 0x108a46dc5c111b3) (w 0x11ec453826d0662 0x2376285850d09ce 0xc0246fc2890601 0x238e45388e18502)) (q (w 0x1cba472c52d0f69 0x235e38e872911ae 0x239e29485310ed1 0x23a63ad852b0ed1) (w 0x23a4299852d0fa5 0x2036406857c91d3 0xa52475c473114d 0x3dc0ba48ed84a2))) (q (q (w 0xbfc14a803911df 0xd343de42958602 0x18e2479c7eb11e3 0x204e29382471026) (w 0x23d63a3821b0d5d 0x23de35a821b0e99 0x23e63ac834d0ecd 0x23ee128825708b9)) (q (w 0x7e247ec461089d 0x322c2c7e30b0a 0x3247fc6bb0dfe 0x1f32367c76b0d9e) (w 0x21342654901885a 0x3fe05c80fe909b 0x132426382af0901 0x190e2f186429207)))) (q (q (q (w 0x241622084450a11 0x241e15682b30995 0x1c52484c5430c29 0x842485c7030736) (w 0x5f4124490d825a 0x2446318861e921f 0xa2c180458f8b1e 0x32c06882068517)) (q (w 0x244e08c8198840f 0x3248ac6370af5 0xaec421491780f2 0x24662cc82449087) (w 0x246e3ca84090f6d 0x156448ec6330a69 0x4bc48fc0c30002 0x18dc30e49218252))) (q (q (w 0x1fcc0f487628c3b 0x14dc29a80009247 0x14de15288ec8a6b 0x13f2492c01b0601) (w 0xbfa415c1d71056 0x4da29bc3030a6e 0x7a434849278296 0x21dc108492983ce)) (q (w 0x1d3c09687149257 0x1bdc0f486fa925b 0x10042028792925f 0xc9c136491b9236) (w 0x151e2a385929263 0x9222c9c5430afd 0x150c2ce493383d2 0x24de0928174926b))))) (q (q (q (q (w 0x24d430a493981b2 0x1e3a49ac2490c2b 0x136a49dc75303d2 0xdcc275493d8352) (w 0x91445d81d4927f 0x250630b86009177 0x250e0a6815302e1 0x17c24a2c11302e1)) (q (w 0x6a410745938b26 0x25260968490928f 0x15ec2fec6370bf9 0x252e19383008c6f) (w 0x17fa4a6c4c10951 0x123430fc61f0c62 0x187c249494f89aa 0x254e2a3820c92a3))) (q (q (w 0x1ef24aac0e103a5 0x16f24abc7cb0802 0x1e3c00645bd8c66 0x256e195842292b3) (w 0x207e2928521103d 0x2576388817d0cc9 0x25724afc16102fe 0x101c3ac495d8ffa)) (q (w 0x117c28349618eae 0x25960f6876892c7 0x17ba4b3c2830601 0xa2418145ef8c62) (w 0x25ae03d896092d3 0x1d543a983251165 0x25b61d884249167 0x25124b7c03502e1)))) (q (q (q (w 0xa240818101006a 0x1b1c3a98917071e 0x22cc4b083b112d6 0x9b2081c01905e6) (w 0x10043ac496b86e2 0x40e17f81030eb6 0x40c3aa84090eb1 0x1d541c683028207)) (q (w 0x40c4b087590812 0x40c01b88968207 0x113424384b68207 0x64081497182d2) (w 0x25ce02587548207 0x1314264811d0901 0x25de1b9826c92eb 0x9b24bcc3730849))) (q (q (w 0x5a24bdc3b1076e 0xf24136497d901a 0x173e48a85ce92ff 0x66a48ac12d0e69) (w 0x1d8a0cdc19d0196 0x245a0cec761085a 0xbfa4c0c6c70ea6 0x13742834983806e)) (q (w 0x261e22f850c930b 0x17c44b8498983be 0x15042a186110ae2 0x15e42be857f0a92) (w 0x14840f6846103ae 0x1d6a2a0c0e10a4a 0x150e3ac84010852 0xe2c4bd82c705f9))))))) (q (q (q (q (q (q (w 0x1d6c3aa875f0a86 0x1b1c3a989170802 0x11fa2a1c7590812 0x1526283850b0242) (w 0x11743b085410ed2 0x1d8c21986fb0ffa 0x1d7c3a9803902ea 0xcb419281030d8e)) (q (w 0xdbc181832b0eca 0x1b1c3a98917071e 0x1bc33b807b0e32 0x1d542a188b30762) (w 0x1d64200875b0812 0x12ec2f5844e8ae3 0x139c28345798a42 0x15e62bc845f0afb))) (q (q (w 0x67c08c811d0a19 0x17ae0b98175026a 0x1bec3fe80e10af1 0x15e63b281030bd6) (w 0x5d22a0c1810a81 0x150437d85eb806a 0x19dc08185790ed2 0xcb432988b3060a)) (q (w 0x10243aa832b0eca 0x1d843b184010eb6 0xec42b8826f0512 0x1bc38c85431166) (w 0x1d543ad807b122e 0x1d4c3ac84090802 0x250424841038d8e 0x150e15383008a83)))) (q (q (q (w 0x22c2081c10312c1 0xcb417e4571864a 0x1b1e19582fa8af3 0x220a458c2510605) (w 0x324b0c6d7080e 0x22c2337c67b0cde 0x10243dd48b184a6 0x24742d249718f32)) (q (w 0x7c2d2c2590002 0x224030805d0046 0x109a011c09b010e 0x10243e24061914e) (w 0x314006491d8f46 0x1b5c20486ce818b 0x263619b826c9317 0x263e39184090e3d))) (q (q (w 0x264633e84090d01 0x264e21482e50849 0x2656130826707aa 0x22a43c984070f21) (w 0x109c1568424932f 0x1cf4203873e9333 0x1c0c20387049337 0x1ec420387c0933b)) (q (w 0x26861538290933f 0x107a41bc8370835 0x178c30c49a3863a 0x141c090850a8c33) (w 0x269e1998426934b 0x20be293882f09f5 0x18f24d4c8310835 0x149c1ed89ab91b2))))) (q (q (q (q (w 0xf742e781d4935b 0x173e118834d0352 0x26be15782a508b5 0x26c61c6838b06f5) (w 0x5e00b82ab0051 0x107a155c4710995 0x16924d9c3851196 0x9b21a2c34f068a)) (q (w 0x132a1a7c3cb078a 0x13f40bb89b588be 0x25fa4dbc1f70492 0xcc44c6497f8786) (w 0x180430b85d2931b 0x131c252826c8c03 0x177c27e4617920e 0x5d22efc461075a))) (q (q (w 0xaec17f4945928a 0xf74448841a9373 0x13542f186209377 0x18642f049bd8baa) (w 0x186642e81d48bc3 0x7542a2c5450b8d 0x26fe18684b490bb 0x270604f808d0d2d)) (q (w 0x270e079847508ad 0x3fa4e2c309083d 0x190c2e349c78226 0x18f429346438a4e) (w 0x16be2d782588c7b 0x17c20aec15d0131 0x11842258527117e 0x1d433845f18e22)))) (q (q (q (w 0x27261828422917f 0x141a4e5c32b05fd 0x20b420b49cd897a 0x178c2e346398c72) (w 0x20b618282f68b8f 0x84c4e7c5470c89 0x168c2c149d18a4e 0x168e0f686188b07)) (q (w 0x26a24e9c01b071d 0x6c18149d58156 0x2766182842693af 0xa4e4e98293071d) (w 0x15224e9c1fd0a19 0xee421149db8772 0x77400c80fe93bb 0x2246448841c81ff))) (q (q (w 0x277e17582e70845 0x112a4f0c9cd0845 0x45428649e388c2 0x19c24f2c47908ae) (w 0x27a605589e780de 0x11e44f5c0f308ad 0x16a62d4825893db 0x115422b801d0521)) (q (w 0x27c6146845c93df 0x211622a884508b9 0x245a4f9c4710a0d 0x193235dc6ff0d76) (w 0x45c23f4917815a 0xe3c03a83d693eb 0x16b62d6825887af 0x149a24ec1470939)))))) (q (q (q (q (q (w 0x42c23746418c82 0x149a4fbc44b08a2 0x178c2ea46398c72 0x273e4e785268bab) (w 0x1c324fcc8410e21 0x27e438645f18be2 0x27ee42a841693f3 0x22fa107c9cf041d)) (q (w 0x24be37d892f03ee 0xf724fec8310839 0x10a24d5c5271356 0xbda4ffc42706e2) (w 0x9dc3ff4a0184ee 0x2816144838e9407 0x922503c4710989 0x2f40d74a0983ce))) (q (q (w 0x3f605c80fc817b 0x13aa0d7c25506ad 0x2fc2194357888a 0xa4612882908867) (w 0x4da1acc25506b1 0x9541ad41378176 0x40605c810086b7 0xb2209cc0bb0271)) (q (w 0x110c25442c984a6 0x13ae12988468953 0x120a23fc44108fd 0x110424044838882) (w 0x211e222893e8903 0x2682493c0bb124d 0x14a4413493f84a2 0x11ae21c846a904f)))) (q (q (q (w 0x9fa271c43d09c5 0x10e4236427f8496 0x11be21c846e88db 0x39a272c43d09c9) (w 0x10ec24f40e78162 0xd561268354893f 0x3aa099c0b30265 0x2c407440eb8162)) (q (w 0x9f6125827c81d3 0x10ba218c0b70861 0x110c4a6442f816e 0x21c61168870929b) (w 0x268a37ac6f512b1 0x1bcc2c249598a5e 0xa5600582948b0b 0x26ca490c0b31241))) (q (q (w 0x14cc41b49a18806 0xd161268344906f 0x23724d1c4011375 0x94442648dd920a) (w 0x177e29585de909b 0x2436c52d10d9 0x14f4000453b8a76 0x629c80008a7b)) (q (w 0x30a29cc5590185 0x157406145598ab6 0x30e2af80c28ab7 0x9622aec5a704b1) (w 0x191429342598b56 0x154631885508a4f 0x155a2a9c5e30aa5 0x18cc2f345578bc6))))) (q (q (q (q (w 0x169e31985b08abf 0x15a22b1c6330ac5 0x18d400045698c66 0x156631a85588003) (w 0x17da2aec6350ab9 0x18ac2d445ab8c56 0x156e307855a8b53 0x153212cc60f04b1)) (q (w 0x176c29d454d8bb6 0x16b62ed85ac8a77 0x16222b3c5970acd 0x165c29e45898b2e) (w 0x2e605c800c8a7b 0x32064c0c90019 0x2bc00640bf817e 0x2ee05d800c815f))) (q (q (w 0x32063c0c70019 0x1b9400645978dbe 0x176e378800c8b63 0x322f1c6ed0019) (w 0x1ba400645e78d2a 0x36325800c8bef 0x35a002c00501ad 0x1b2c06b40098012)) (q (w 0x10c6127843081af 0x10c2217c24f085d 0x10dc2174431886e 0x183e3be86e0885f) (w 0x2fa219c43f0865 0x1b2405740bf84ae 0x165e3bd8596815f 0x253206bc77d01ad)))) (q (q (q (w 0x1e042d8462b85ce 0x176e3c585da8b63 0x179a2f1c7870bc5 0x1e0c2fb45e78d42) (w 0x3632a800c8bef 0xa52318c5291011 0x101c2e742958006 0xe7c1ca85ac8b9f)) (q (w 0xc141998630872b 0x18ce13782fa873f 0x230c31ac2c11401 0x14437464584ee) (w 0x86c122464b8012 0x1a5646c863c8cab 0x1322365c2c11359 0x11a441c46df85d6))) (q (q (w 0x20a42cc446788ce 0x13ec31d83828dc3 0x1b9616489d68c77 0xf82374c4a112e9) (w 0x17541ef46ed91b6 0x202616086f190b6 0xbfa461c32b084d 0xb041ef494d85be)) (q (w 0x26ce1fc89a6935b 0x2212370c6e10491 0x206c27e49bb8b32 0x1447f481b8492) (w 0x1b44ca49d78012 0x280611886f700f6 0xe0a505c5fd0919 0x264a506c85b0b8e)))))))) (q (q (q (q (q (q (q (w 0x1c2c4524a0f879a 0x24442db48a58dfe 0x9bc17b4a1189aa 0x28562ea85f29427) (w 0xb0413b844b07b6 0x28664768300942f 0x28761648a1b8006 0x284c1c74a1f85fe)) (q (w 0x1092510c34307b2 0xd345064a23914a 0x289e3818391144b 0x135231dc1ed0c75) (w 0x16b42fc4a2989ba 0x15642fa846a9457 0x12344a085c4945b 0xb0413b842d0702))) (q (q (w 0x21841c24a2f869a 0x1cc47f4a318b86 0x28d61a683829467 0x21ac37d4a378e06) (w 0x1c4c1a68a0d1473 0x288c1d887030722 0x1c1437f870b04da 0x10941d8899c941b)) (q (w 0x229437f870b04da 0x185425d48a5941a 0xf0c21246158492 0x288e48885d0941b) (w 0x2624dec9bd07b5 0x280437c4a3b80ce 0x117c2624a01914a 0x21141cf870c947b)))) (q (q (q (w 0x16ec30882f704de 0xb04388885b1052 0x1c3c21983050662 0x1c5438586ff084e) (w 0x1c0450088a507ee 0xd0c1c7439f8e0a 0x221251fc26f1403 0x13140bb8335122e)) (q (w 0x50424f4917898e 0x275a520c493091a 0x289438149d78e16 0x2916008827e9487) (w 0xc3431c4a478ffe 0x13dc088846a8c73 0x206421684cf105e 0x17d43048a410c7e))) (q (q (w 0x1b2c1a4855d0b52 0x11ae31e85fd0582 0x1c3c160842d0919 0xeb44f34a49892a) (w 0xff41ff826c93cf 0x29364f3890a9497 0x112425a4a4f8e2a 0x18442468a470ffe)) (q (w 0x216c41485fd0b76 0x14fc30644498c7a 0xd241a985a494a3 0x124c24b813107c2) (w 0x11842168273096a 0x9bc00888450e1a 0x1c2c388830d0ffe 0x1c5435c86fd0e12))))) (q (q (q (q (w 0x16cc5224a538582 0xea4207855d05ee 0x115c08984ca94ab 0x275c17b8475060a) (w 0xdec1c7806504de 0x295e1a183e080cb 0x194381890b1449 0x20241f4869714ae)) (q (w 0x128c524826d0e1a 0x1c2c28885170942 0x19044848a530582 0x23642fe885b0b76) (w 0x1bfc21986f90c7a 0xf82032c7130e1e 0x2886160840f1442 0x131422f892f09f9))) (q (q (w 0xe3c13782f7060a 0x20641608a2114ae 0x16ec31e88d90c7e 0x2026382880910b6) (w 0x1c0c497c34d07c1 0x294c032880894af 0x216c2dd86411212 0x295c37f84330bfa)) (q (w 0xb0438a863d11b2 0x1c1438986f90e1e 0x20bc0fb86fa80cb 0x208433883e1099e) (w 0x1bfc24a84a1091a 0x17f446c870f0e16 0x20261c887130c7a 0x105c184830708d5)))) (q (q (q (w 0x2966055824488d7 0x19c410a86fb03ee 0xed61b983b50a3e 0x26422f82e90989) (w 0x137442381cb09ee 0x25d252dc3910a3e 0x245c20f8475060a 0x89437d89d713d2)) (q (w 0x9b452d8215044e 0xf8c1f48697076a 0x1941c8880908d6 0x242452984ab14ae) (w 0x23642fe85bb110e 0x216c32085a11032 0xb04293863f0c7a 0x1c4c38784330df2))) (q (q (w 0x1bf4384870b0dfe 0x1c1438087150e0e 0xed620682f300cb 0x202638a8a4d0c71) (w 0xb429e835307c1 0x295413c842d0926 0xe6c38782c10ffe 0x17f42ea85bb0d72)) (q (w 0x1c241f385af0c7a 0x216c1da82970dfa 0x245e40483e50e2a 0x12ec27081070185) (w 0x11842168827089a 0xc342248a470932 0x242431f88190bde 0x1c3c1608a350c82)))))) (q (q (q (q (q (w 0x15742d685b3122e 0xa5c40483e707ca 0x216c2dd85c7076a 0x1c5435c86fd0e12) (w 0x11261ac838e876b 0x27a437d4809850e 0x27a62398454922f 0x11ac3874a47850e)) (q (w 0x1c2442d8887149e 0x11ae1da87150dfa 0x1bea526c07501f9 0x28843874a4f8156) (w 0x11ac42d85bb0baa 0x192235c90b0722 0x2924219870d148e 0x288620682f30dfe))) (q (q (w 0xefc26282a90891 0x107c182806504c6 0x19620682f3122e 0x107c18289b70df5) (w 0x28840328671149e 0x28dc38a885b110e 0x171c2d088190bfa 0x216c293863f0c7a)) (q (w 0x19623583b50e22 0x13121dac28708a9 0x131a1dfc2a9054a 0xbda235c4c9055e) (w 0x6f42714a21948a 0x1c4a522c4f709fa 0xb3c17b406580ca 0x7d40614a4785a6)))) (q (q (q (w 0x294e18485ac9493 0xfbe2d485d907dd 0xd52032c0650e09 0xd5626b84d500b6) (w 0x12d425d82d90939 0xb3c246449d88c2 0x16ac30442cf85b2 0x176629f85fa8b57)) (q (w 0x106a52ac26f0709 0x1c52444c2451112 0xaa422b4a5b93ce 0x28f42254a5d88ba) (w 0x297e2cc8248947b 0xe02530c98d084d 0x25b45304a6384ee 0x98c152844892db))) (q (q (w 0x2026131880894cb 0x1362533ca650851 0x26641cf4a698686 0x29ae1a689aa873f) (w 0x29ac38183b714cd 0xe7c1f188a70e0a 0x1c1c179870b0dfe 0x22a032c71300ca)) (q (w 0x77c122406980d2 0x299e515846c873f 0x3f20acc15900ad 0x29b622b8455003a) (w 0x29be0ef83910a15 0x9b2538c1df0491 0xecc1364a7388f6 0x11dc22a4a75877a))))) (q (q (q (q (w 0xed623b83b494ef 0x29e622a82a713dd 0x9b2538c5a114e1 0x20121e7c3cf078e) (w 0x299a402c37105ca 0x76c07e4a67821e 0x29ee22c8019022a 0x29f627481fb0a11)) (q (w 0x4ca53fc3610b5d 0x13522b4c5390ad2 0x1152540c63f1222 0x29ac3894a8388be) (w 0x2a164f289d694d7 0x229613182671149 0x2a1e112822713ad 0x2a1c28f84e70891))) (q (q (w 0xfa434b892f0e06 0x2a26137871307c6 0x1ffc25a849507be 0x11c423c8711061a) (w 0x117c38382c100ca 0x17542dd88290c22 0x2a2e382870f10b6 0xf8409883530a79)) (q (w 0xf9c1f285af0df2 0x124c35c86fd0e12 0x2a3450086ca951b 0x9dc13c82730e06) (w 0x1c34216844b04de 0x17542f785fd1516 0x1c4c42d863f0c7a 0x1c1c382870f0582)))) (q (q (q (w 0x128c5424a8b88be 0x12d414e8a66950b 0x1c4418687ff0972 0x1bf43848495150a) (w 0x284a533c44709da 0x284e2628455060a 0x9bc544811508b1 0x299c50987110ffe)) (q (w 0xf9c283850d09d2 0x296437d4a6787ca 0x6a437b81ff0ce2 0x13740ef84d70416) (w 0x124c37c85070a1a 0x17f4533870d085a 0x18442dd85d51222 0x216c31f863d0b32))) (q (q (w 0x1bfc21987131052 0x1c1c382870f0582 0x1c42533ca8b00ca 0x299c3784a139426) (w 0x299e382870f0582 0x1c0a4e4c3e31391 0x2a1613782770892 0x1c2c544c8a70849)) (q (w 0x19423b8a670dfe 0x216c2ea892e9517 0x1c3c38282c10e26 0x9bc41689dc925f) (w 0x1c0c4048a7b114e 0x1c2c42d85bb125e 0x1c3c16086ff0866 0x299c545850d0e0a))))))) (q (q (q (q (q (q (w 0x16ac24f482d80ca 0xb54256814113ee 0x112c24684930542 0x16ec2f785fd05ee) (w 0x2a1442d863f0c7a 0x2294416870d085a 0x1c2438782c114ce 0x1c4c382806509da)) (q (w 0x20b6543851e8b57 0xf8c1f484950d2e 0x18441868639096a 0x11c423c88290e22) (w 0xe44382845f09fe 0x284a31cc0650b56 0x9bc4eb87ff094e 0x29d453e845513da))) (q (q (w 0x16ac032870b0dfe 0x24be42d85bb0c72 0x171c2d58391146d 0x284e389870510b6) (w 0xbdc38883050995 0x29b413781130ffe 0x284c497845508ae 0x1bfc219885b0b76)) (q (w 0xb0438746398c72 0x18e638387050c72 0x298a497ca4f0835 0x24bc3834a13869a) (w 0xf0433888290bba 0x171c5098703125f 0xe4431c870d10b6 0x1942d587130e0a)))) (q (q (q (w 0x9e41398a8c946f 0x2a32527c42d0582 0xbdc2288309001e 0xb042168a37149e) (w 0x17542f785fd0e1e 0x216c31f863d0b76 0x1c1438386390e1a 0xee451346398e26)) (q (w 0x1c4c2d580650c72 0x190c50940658e0a 0x18e64f28a6c8b57 0x112a321c1950999) (w 0xaec3194a279076 0x17442e18862946f 0x293e14484548ba3 0x24ba35dc9c10d75))) (q (q (w 0xe443898a430722 0x10b4225492f8e0a 0x290e137870d1383 0x2702531c2fb113a) (w 0x290c1c749c184de 0x1522521c343140a 0x290c1ed4a6789ce 0x14fa521ca630576)) (q (w 0x7f42d789d70276 0x6a438886f708c6 0x144437c84c5034a 0x117c35c86fd0e12) (w 0x42c1a482cb09d2 0x114426a84d704da 0x1124216826f0502 0x293c26e84e70e1a))))) (q (q (q (q (w 0x290c22f85070a1a 0x1c2c37f870f0866 0x216c2ea80650e02 0x1c4c31f89110bde) (w 0x1be61318a668217 0x9b2072c0e50ded 0x245c20e46f786de 0x42c18288290bba)) (q (w 0x1392085c707125e 0x6de26a84db036e 0x42e0858a6b0e05 0x245e28681ff0c71) (w 0x1122085c10b0e09 0x19c2497c2630502 0x1c02519c3ad1466 0x3f2521c06511be))) (q (q (w 0xc0c164800300f6 0x2114190845d022e 0x290c157810b0512 0x1943808433149e) (w 0x2932521c6ff0e16 0xeb451986710006 0xaec2e883da9467 0x19438082ff069a)) (q (w 0x210c1ed45d18e0a 0x17742df85cd0702 0xd342e88305082e 0x1c0c03287010e0a) (w 0x1c1c521890b0e26 0x16cc13e45d18216 0x137c226855d0026 0x27e423083190626)))) (q (q (q (w 0x1bf438487110be2 0x18fc2f7870d00ca 0x12544dc848c9087 0xc0414089751487) (w 0x1c0420b88430e16 0x20a42ee842d00ca 0x1c54386863d0bfa 0x1c4c38a89e706fa)) (q (w 0xc144f384169087 0x1c5441485dd1086 0x12dc09e848e9087 0x16b408480c30932) (w 0x137c27084fd089a 0x27e423083190626 0x1ae437e87090e22 0x20a43168611085a))) (q (q (w 0x18f42fe863f0bde 0x29544fd413d8e1a 0x1c0442187031216 0x171c41485dd00ca) (w 0x16ca35cc70f10b6 0x174435c45b38aba 0x14fa085c10b0e0e 0x11322e8c185030e)) (q (w 0xc0235cc46901be 0x1aec45f48438552 0x22fe16f896a8d77 0x11c444e82e10989) (w 0xc84498489d8642 0x98413383d09263 0x25ae01b830287a3 0x189a4f3c0ad0df5)))))) (q (q (q (q (q (w 0x178420f49f98b5a 0xe6c20f45e1896a 0x29362388a4e93f7 0x293c22e84751465) (w 0xa842254a338512 0xa36146830294ab 0x28ce5268a330e29 0x107a45dc1a91175)) (q (w 0x1c0441485dd10aa 0x1c04383828900ca 0x112a42ac70300ca 0x2a34256844d0026) (w 0x4f40db83d9091a 0x216c2ea870d085a 0x17bc31e861d0bfa 0xc642d686270c7e))) (q (q (w 0xf9437e87090e22 0x1c3c085870707ce 0x1c1c41485dd083e 0x117c52184c4827b) (w 0xc14180826f0896 0x17742fe85ef083e 0x10b4414863d0c7e 0x2154386813d0e1e)) (q (w 0x1c0438387050e26 0x76c285413d80ca 0x211408b801901fa 0x1154519844906de) (w 0xa24502880908ba 0x39242ac3910e16 0x13541ec8a8d00f6 0x117c151850709ba)))) (q (q (q (w 0x17c422584510e2a 0x10b41c8810b0e0e 0x18742fe885b0baa 0x1c3431f85ef0c7a) (w 0x118450081b68be3 0x189c13e8013089a 0xa6c46785ad0b4e 0x1c2438885f104de)) (q (w 0x42c1f283e70dfa 0xe4403287030e0e 0x17bc31e861d085a 0x20b22f8c70d0c7e) (w 0x296c27389a5139a 0xc04190832704da 0x1a5c1f1870b0dfe 0x20b61c8870507d2))) (q (q (w 0x13bc26a83d91481 0x16b42fc860b13ee 0x20b4137844b0546 0x18742f785f10956) (w 0x10b431e863f0bfa 0x1c3c21988550e1a 0x1c2437f8703027a 0xf9c03287010dfa)) (q (w 0x42c382871307ca 0xacc422413d8e0e 0xdc16443d988aa 0x1c4c512870489df) (w 0x80c28645f1827a 0x12141f0420388f2 0x175430e84b5036e 0x20a442d863d0c22))))) (q (q (q (q (w 0x1c1c08583e50e22 0x245c238845f0e1e 0x121638986ff0866 0x10b431e861d036d) (w 0x189c242870d0e1e 0xe641ce85ad0ce2 0xe44207839b1216 0x4f41be834d0be2)) (q (w 0x1c2438283e707ca 0x1c4c08587070dfa 0x12161418a76827b 0x39a25ac3051065) (w 0x12cc12445f188ca 0x20642cc841f09fa 0x216c31f8829110e 0xaec1448a568ce3))) (q (q (w 0x216c2ea82ff0602 0x1c4c38280650e02 0x23fc164828c8dfb 0x1932146c323011a) (w 0x1bf4146870993ce 0x42c38283e90d2e 0x1943808707027a 0x2a3435d80e4851b)) (q (w 0x11441a684630e06 0xaec13783e10896 0x175438882ff0602 0x17f431f85ef10b6) (w 0x1c34387842d0c7a 0x1c04383813d0216 0x1b9447f40e580ca 0x1c4c0728323011a)))) (q (q (q (w 0x1c1c38283e90d2e 0xa3403287010216 0xa361a6838081cb 0x1c1c09e80e50e11) (w 0x1aee41f84fc81cb 0x275c28f81cb0131 0x13240ca8197150e 0x260c16484a105c6)) (q (w 0x1a5c072832f05fe 0x42c1f1870507d2 0x193438380650e02 0x396383813d13ce) (w 0x42e1ed88db070d 0x18209ec5910421 0x229445042e38792 0x19438086ff0e16))) (q (q (w 0x22942b8854301ca 0x1c2c032870101ca 0x6840ee464d8dfe 0x1c2628e85068dfb) (w 0x22942b8864d0851 0x1bfc38580650e02 0x210c283406581ca 0x1936274850a81cb)) (q (w 0x9b2386c3730a11 0x14cc37d470f86ee 0xb8c214482d8e0e 0x1c4429886fa85c7) (w 0xacc030471180ca 0x109a030c70b0dfe 0x18441fc4c50a2e 0x1c44032882d0852))))))))) (q (q (q (q (q (q (q (q (w 0x1c5429686fa80c3 0x1bfc198806512fe 0x26341f984250e16 0x1c2c37f871100c2) (w 0x842030c065105a 0x160c0eb40658a8e 0x9b417584c48dff 0x164e2c9844a8e23)) (q (w 0xf244bf88a7113d 0x20b623884548e2b 0x1312421c31f12fd 0x2f40ee485589fe) (w 0x184e2308612913f 0x2286159811d0905 0x1582452c0190171 0x4340a282d706d2))) (q (q (w 0x1cca04bc097012a 0x1bc339414583ee 0xda601a80ba85af 0x1ccc46483ad05ad) (w 0x4940b842d7881a 0x1afa47fc2110ac3 0x7dc444490b811a 0xfd41364889875a)) (q (w 0x7bc122491787f2 0x5ec06149e7842e 0x86c4dd49f782f2 0x2435f49bb9052) (w 0x7d429f4a018e52 0x268e1f489a2944b 0x5c2500c0051401 0x4040ba4a338326)))) (q (q (q (w 0x249c0ba4a41928a 0xb2417f4a4382e6 0x295e0c98172949b 0xb2252dc0ef08ad) (w 0x26641ea42dd85ba 0xd343768a1294c7 0xf8446d83808ddb 0x27e64fc8a4491b7)) (q (w 0x109a500c7291401 0x46c00b4a45865a 0x206a00bc05500ae 0x113a40dc17f08c2) (w 0x7dc23084fd106a 0x299e08b8100906b 0x1322535c0ef02d9 0x260c35f4a7782a6))) (q (q (w 0x23341e0868294f7 0x3640ba4a8583ce 0x28f641d8a3c950f 0x2a2e2ff85ef0899) (w 0x2a36065818d1205 0x2212545c0d91515 0x1e436d492b9256 0xc00c8a42951f)) (q (w 0x40406581369523 0x290401a8a431482 0xc0c16e83009527 0x5d401a8a4285bb) (w 0x79c45e8244952b 0x22f629285210436 0xd418182891481 0x1ec36d8a97806e))))) (q (q (q (q (w 0x2a4648d88691522 0x5d254cc17702d5 0x290254dc0bb0172 0xc0417f82890072) (w 0x2a7e2618506953b 0x1e403d8a970dad 0x100c200891b0f4a 0x1e436b44039522)) (q (w 0x246c144896b1523 0x45c07e4a9790d2 0x1a9a07ec45508ba 0x1a04046873f117a) (w 0x1a02550c06f1522 0x1bc5508aa38156 0x1c143db886901c2 0x1c1654b89570806))) (q (q (w 0x5a254bc07b10d1 0x1c140814aa1825a 0x1f32382ca970e46 0x25ac5474a97825a) (w 0x1004434891b0512 0x27445e491b8e0a 0x1c9404680e10d52 0x1bc03d86db0d06)) (q (w 0x1c1c434874100f2 0x40c20187050802 0x2212201c91b12ae 0x1c92382c21b0142) (w 0x29c40f4707950a 0x1f3c197865c90d3 0x117245ec17f02fa 0x9bc228491b8512)))) (q (q (q (w 0x3f614480fc92af 0x247e07180dd123d 0x1f92542c1a909b1 0x16cc13e4aa5920a) (w 0x187426c427d8496 0x2a9e2bb81688b67 0x1f5a554c1a903a5 0x2aae21f8441149e)) (q (w 0x5a2504c17f1411 0x13143ee456f8ade 0x220a556c4410886 0xc03f4aaf80ee) (w 0x83406c86fc80ff 0x15dc2a386fd82d2 0x77403b886e9563 0xa16142894a90df))) (q (q (w 0x5a24a5c47108ad 0xc9c4764ab381b2 0x26d618289b4956b 0x109421483f50ae1) (w 0xc0400d8960956f 0x10b42474961932e 0x1c5444d4ab9825a 0x1b5a55dc4030e2b)) (q (w 0x265c4b0831f0dca 0x109a372c403080e 0x100c21289619086 0x2afe16f82c8957b) (w 0x12e429a849b0a71 0xc5c00f805f00ba 0x14840118089010e 0x8e15488ec803f)))))) (q (q (q (q (q (w 0x15c425d837712c5 0x1f1455e8429060a 0x100c29083910746 0x265c2038773116a) (w 0x17e40f875880bb 0x17400f85530b3e 0xac3b886d50f72 0x60404d84070dca)) (q (w 0x210c1bb850a803f 0x186c2d0805e810f 0x7e04d8407003e 0x25fa02fc0870ae1) (w 0x17c21482ff058e 0x265c45a8403157a 0x1f140fb875880bf 0x1dcc00f81df00be))) (q (q (w 0x214200fc6e5080e 0x109c17f8371054e 0x100c19583010852 0x242402e808880bf) (w 0x7cc2cd859d0aa2 0x26c4cd85210e0a 0x267c00f80210302 0x101c3b986e500be)) (q (w 0x101c3ac88b5132e 0xcb400b8578803f 0xdc019801f0cb6 0x1b9420384030102) (w 0xa9c476401f932e 0x1763b988a28043 0x1a0445a89970806 0x1a9a00fc407003e)))) (q (q (q (w 0x101c372801f011a 0x22d4203805c803f 0x23b202ec9970806 0x25ac01a807f11de) (w 0x6c16e405f8006 0x267402e805f0dae 0x100c1928407003e 0x6c36b401f932e)) (q (w 0x101c00f83011306 0x10b426b401f932e 0x17e23d84c480bb 0x21e3cf804b0cc9) (w 0x1c62044c3110975 0x178218bc82511a2 0x18224dc52f061a 0x14bc4df455192aa))) (q (q (w 0x15e64a985268aa7 0x148c1f4889107bd 0x14ec2b6459b8a4a 0x142ed456d8266) (w 0x1b0a2f0c7e10012 0x19963a28009000a 0x1405d80b902d9 0x1d22372c0d70012)) (q (w 0xdb41ac481f8582 0x140048896904b 0x8c439a48518ebe 0x22d603688918e32) (w 0x166a468c06b112d 0x1cd22cdc2c1061e 0x2974148486590ca 0x1d8413b875692a7))))) (q (q (q (q (w 0x25ae41e85d292ab 0x5ca4cdc4a31519 0x22d24cec119022a 0x166c39f48b590ce) (w 0x1d2439d86510d36 0x22d603688b48b37 0x267e35b83ad0cd5 0x26fe3e283ad0d01)) (q (w 0x132a432c86b10c9 0x12c39d4abd931a 0x199411588509583 0x224643388909587) (w 0x2b163a083e90d35 0x262563c2c105ed 0x2b261fc842705d2 0x2242565c035026d))) (q (q (w 0x8bc4eb4acd80f6 0x10b43954acf90a2 0x21441168a0095a3 0x2b5607c817295a7) (w 0x9b256bc3cd0849 0x5ca56cc3330672 0xacc4fa4adb8032 0xcfa4fac5090a16)) (q (w 0xc3420e4add84ce 0x2b8623084b695bf 0x230417b4ae382fe 0x11c426348c18702) (w 0x2b9e4c6842295cb 0x13a428f81c50a11 0x2bae19d826c95d3 0x484576c2b30905)))) (q (q (q (w 0x4b42474aef8a0a 0x2bce23c845695e3 0xbfa31dc3a30c75 0x89c28f4af5865a) (w 0x79c3704af79496 0x190257cc0ab0a66 0x42a41ec42d107a 0x8cc378410b869a)) (q (w 0x1d3c1d186748de3 0x8c4115871895f7 0x19bc1d186f48463 0x2bfe05c886e95fb) (w 0x2c061cd83a30d05 0x2c04348839d0fa5 0x1e9c1d6867e9603 0x2c16066889e9607))) (q (q (w 0x7f43ab83a30ed1 0x2c160768b05159a 0x1dc44b813502e9 0x1da40fd885103b6) (w 0x2c1e56687570746 0x264c21282af0e1d 0x142c286870f8852 0xe8c1ce87690eb6)) (q (w 0x2c14583807b0eae 0xe443af87530cee 0x5c2118c2310456 0x264e157847f0986) (w 0x2c1613182670681 0x2c0e5808b030f69 0x2c1e33e839d0f21 0xa4a584c1c303b9))))))) (q (q (q (q (q (q (w 0x1a2a585c38f0552 0x1f42586c7cd073a 0x147a587c68f073a 0x2c4613383f30952) (w 0x8c645a823110c9 0x2c4e130834f1119 0x47458ac11702e5 0x9841648806962f)) (q (w 0xe3c154850c900f 0x268613b89a09633 0xb04216896b07c1 0xf4c283496b8a4a) (w 0x994222826b0882 0x2e445886ce9637 0x2c7e45f82fe963b 0x2c86397830d0e3d))) (q (q (w 0x1afa591c97b0851 0xadc0454b2580d6 0xf4a045c4810566 0x10ca15bc26104ce) (w 0xdf400f443384ae 0x12060ab862a803f 0x22fa315c07b155d 0x1b459248bf84a6)) (q (w 0x22b64568402955f 0x28d2592c32700bd 0x34c4cd4a35880e 0x18d620486349337) (w 0x284a532c2ad14c9 0xab42a14a138812 0x279e11589e6964f 0x2b7a24dc4050935)))) (q (q (q (w 0x14a45714adf8a5e 0x29662998a5895c7 0x1be258cc3bd1631 0x10242d546f984d6) (w 0x2a760018a9c8b57 0x28222b6c0b30ad9 0x11043874a09845a 0x27d648289f48e1f)) (q (w 0x210257bc0d315ed 0x34c30b48418a52 0x1bb620486ec8c2f 0x236a444c52b1111) (w 0x2c448f48db880e 0x119e21c8466923f 0x230241ac52d1069 0x8b457c48c18816))) (q (q (w 0x206e117881a95f3 0x285a4eac53313a9 0x8cc5584a178816 0x26de29689b69563) (w 0xa32325c0d70c95 0xef4497428d880e 0x2b7e2028ade9653 0x2822546c0d31519)) (q (w 0x10243654a098a62 0x222605588888d97 0x28ba085c4070215 0x14c440d440b8816) (w 0x1276294849c9037 0x23a517c1510951 0x52441c4b2b80fe 0x2cbe216844c965b))))) (q (q (q (q (w 0x299a598c4971071 0x39a599c01d08a6 0xc3c3514b358026 0x3b43724b378c92) (w 0x2c44b46e582e6 0x2cee09b81709673 0x5cc07a896f112d 0x2cf611588651122)) (q (w 0x5ca59fc277089d 0x2ad41814b4181b2 0x110c2634ab585fe 0x9dc4604b438882) (w 0x3dc0768902968b 0x23b25a4c173168f 0x14da403c2dd100e 0x27c34e4b4b8072))) (q (q (w 0x115c52e8482969b 0x2d4601a816a969f 0x268618685231341 0x11b2073c56501cd) (w 0x10cc22a45658bb2 0x2d56019805496a7 0x8ce119822b0df5 0xd125abc4710a11)) (q (w 0x2c74437427584ea 0x2e21a2c03700ee 0x22425acc86f01ea 0x8ac44b8b5b80ee) (w 0x2a6a5afc98316bb 0x2d7c3aa4b6180ee 0x2d7e182830d0456 0x15401482b50851)))) (q (q (q (w 0x1d541888653031e 0xdc019806d05fe 0x8ac3ad8003060a 0x8cc5af8b3d1122) (w 0xd3446d4b5d96ba 0x1fac23087f896bf 0x8c4291861296c7 0x184e5ae8b3d02ee)) (q (w 0x1f9400280090de9 0x8cc0ed817496cb 0x22440fd88510296 0x2d9e59e822b0232) (w 0x1da24a9c95308b9 0x2d625b3c22b16ce 0xd1429b4b699162 0x22c45b4800300f6))) (q (q (w 0x8ac11988910eaa 0x8c42928644868b 0x2b343ab876316ba 0x8ac3ac8447068a) (w 0x21bc01a88ee868b 0x1d8407b88fb0c8b 0x8cc448822b068a 0x28d43d3434596ce)) (q (w 0xb041f04b678f6e 0x225c2f5823296d7 0x2db6115889100ee 0xe0c22684cf0ecd) (w 0x12ec30885bf1016 0x3dc3b0861308c2 0x148c3ab8b6d01b2 0x5dc11582310a4a)))))) (q (q (q (q (q (w 0xd145ae8233167a 0x3221a2c89100f6 0x6440c6885116b6 0x2cf411983450eca) (w 0x130c17f44cf8456 0x124a2dfc45712a6 0x17ac26746138582 0x8cc44880f711f6)) (q (w 0xc0c01b8a9a967b 0x2d6e1158b390466 0x224417c807b1569 0x8ac1a28765167a) (w 0x260c54d42f996b6 0x2ce4119875505f2 0xb043b142338456 0x8ac1188b5f05f3))) (q (q (w 0x1d5c13b87590ece 0x1d84448823300f6 0x133a115c22b167a 0x8ae1158003000e) (w 0xdc118c07b0a6d 0xd161a684d48467 0x57a267c3f912f5 0x2405f4045808a)) (q (w 0x1e8255ac43f000a 0x165259cc6670622 0x118427c45958ab6 0x2d6e2e885ae967b) (w 0x142a5aec3a31469 0x14325afc4e706e2 0x39a5b6c2af055a 0x4745a740e78ab2)))) (q (q (q (w 0x2dbe07b81dc8ab3 0x20ae0f683a31055 0x5cc52180390b7d 0x10cc03b80f711de) (w 0x2dc60d481d48b7f 0x2dce0fd81fd1569 0x19ba5bac22b0ce9 0x1dc3374b7780f2)) (q (w 0x1a1c004866e96f3 0x17da5bdc687000a 0x2df63ec8009000a 0x1b3a5bfc0050175) (w 0x2e063cc8009000a 0x1825c1c04b0d9d 0x187c26b4a399472 0x187e0d4842d15e2))) (q (q (w 0x325c2c47114d9 0x2b043284b878096 0x1e5416087b69583 0x8ac11a87169713) (w 0x2e3602586509717 0x26325c7c2c10dd9 0x10842624b9189ce 0x2b9a5c9c5070a3e)) (q (w 0x2e5628384e70a3a 0x384578863703a5 0x18de0d48235085a 0x11bc16883631455) (w 0x136c26b829d021e 0x5a422684510926 0x22bc216812d0c6e 0x18742bf89411076))))) (q (q (q (q (w 0x3840d481d30af6 0x4040b9457b846a 0x11609c80448c6f 0x28ae333804b0f41) (w 0x2e5e38b812d0e59 0x26a25ccc52b13f9 0x19d45cdc52b075a 0x1a3a5cec4030e82)) (q (w 0x2e6e20187d11736 0x2e7e00480050db5 0x142f380a30019 0x27c3234ba18012) (w 0xcc0234ba38146 0x14ac41940478132 0x2aa61158aa8974b 0x131a59dc0031675))) (q (q (w 0x240064ba78a32 0x2e7e3e48b9e9753 0x1f5c00480050b61 0x5a44068aa88faf) (w 0x1f343e5812d01c2 0x2e2c3e887250e82 0x2a9e5538526901b 0x83a5c5c32f0995)) (q (w 0x24d4571420f8456 0x15bc121493582fe 0x2eae0bf82468adf 0x2a125d6c4e911d1) (w 0x22e45b84a85869a 0x8ac45d4baf8b32 0x142c387850c9177 0x1104283470f879a)))) (q (q (q (w 0x1ff43b24bb1888a 0x3843f347fd92be 0x14c429687f692bf 0x1b860f486e09767) (w 0x1e4209ec13d07bd 0x2344414bb585fe 0xc4c5964bb780d6 0x18a25dcc4bb096e)) (q (w 0x6fc2718bbb8ba2 0x91427e84f9074a 0x62c0c786d2977b 0x27161d489c4977f) (w 0x15624f8c0f913e1 0x3aa2acc87b01ee 0x13da075c169001e 0x2ee65dc83a509be))) (q (q (w 0x215c10c82171449 0x3aa512c17f048e 0x209a5e0c5390ac6 0x158c4d480eb06d6) (w 0x16bc29c8577074a 0x4b451282190a4e 0x215c0fa81f1048e 0x209e4dc849281d7)) (q (w 0x1132512c3010f21 0x2cd623089e3166a 0x2f0e10584af091d 0x19fa5e2c941091d) (w 0x8ac4144bc780da 0x2f2e19884c89793 0x142c4bf83c908fe 0x3bc5794bcd8a12)))))))) (q (q (q (q (q (q (q (w 0x2bce19e84c881df 0x1b4a032c0650a4d 0xc025e7c191031a 0x2f4e4ba8bd1877e) (w 0x2b625eac32d0851 0x10a45ebc42507ea 0xc00e82dc97b3 0x22200ec1751482)) (q (w 0xd444140898312 0x234e4698b7097b7 0x2b6e0b88adb17b5 0x2f6e33f8bb70d49) (w 0x23fa5eec0a70142 0x273e4e78bdf8456 0x2a1a5f0c54717bd 0x265c1074be3806a))) (q (q (w 0x2f9e5e4873c97cb 0x17925f4c31316b5 0xfa41ee45e597c2 0x2fae115881297c3) (w 0x14e2272c36309c9 0x128c3694bed8ac6 0x29a626e8a6897df 0x29825f8c47b1579)) (q (w 0x1ed43d88a0d941a 0x14cc29685310f4e 0x234a5f9c76f0f56 0x6a45db867f03ce) (w 0x1c8439e822b0f66 0x2dc43d948d38eae 0x5dc12485991172 0x19fc0f38bf30456)))) (q (q (q (w 0x298e531842497e7 0x79c11584030c31 0x2fcc56d4bf58352 0x1cf43ab8721176e) (w 0x2fde1ba809897e7 0x10942138ad900a2 0x2edc33f80ab0f4e 0x2f7432c876f0f56)) (q (w 0x234c10a8bf315b6 0x86c5f540518eae 0x2fce213840291a7 0x1ecc4a3c22b128d) (w 0x22145fcc5990b16 0x1a9410d817717f7 0x1cf4390875700a2 0x1e9c56b87b497fb))) (q (q (w 0x1d5c5fe85330a5a 0x109c1e28ad895af 0x2ffe3d38bfd884a 0x2b5c5ee80a50cb2) (w 0x1a943ab876f0f56 0x2fe41204ad780a2 0x274115872103ce 0x1a9410d8ad70cfe)) (q (w 0x1d5c0bb873d00a2 0x100c45488aa95af 0x19fc3b787ab041e 0x1ecc0d488bb03ce) (w 0x144352821b0e42 0x8a2454c7570e7a 0x2f340e28171029a 0x14542638ae508fa))))) (q (q (q (q (w 0x2e4426445158a32 0x25fc4f048ab8a3e 0x145445585110942 0x14c43d387b50f62) (w 0x1dbc3d585330a5a 0x145656b80510eae 0x29432c8bff0cfd 0x14544548bdd013a)) (q (w 0x1a943ab876f0f56 0x6a4107405180a2 0xce443f8b2a8a2b 0x1443b787ab114e) (w 0x19fc5fa87b29153 0x1c8439e83fb176e 0x2fea45dc0510eae 0x86c39087a7014a))) (q (q (w 0x1d5c39e88bb0d4a 0x2fe438249e182ee 0x5dc4f088a90cb2 0x22ec352821b0e42) (w 0x912382c7570e7a 0x8ac3d380a517f2 0x22ec352821b0e42 0x278646387570e7a)) (q (w 0x9142cc858b11fd 0x278445486590142 0x1a9410d822b118e 0x1c143ab873d1176) (w 0x86c28a87b291ff 0x22ec39086a50806 0x2fea4f0c7570e7a 0x1eac5f887b10312)))) (q (q (q (w 0x1a94050821b0ede 0x229c1f988a90cb2 0x22ec38288ff13c2 0x1c8439e876f0f56) (w 0x251a382c0510eae 0x1312454c5990b16 0x263423d88bb8a2e 0x1ec447fc8a707e6)) (q (w 0x14b429887a70f6a 0x1dbc3d587050a66 0x262028c0510eae 0x120428f42ef85de) (w 0x6a430c4705884e 0x2fba4f0c22b0f66 0x14a459e4ad7933a 0x8ac1f489fc9657))) (q (q (w 0x2e461b98616967b 0x11ba5dbc0e103ad 0x2f362268451053a 0x9b25eec45f1715) (w 0xbae264890705d6 0x15a5f7c22b0421 0x10a4213897f05da 0x5f43d88659067a)) (q (w 0x1dbc3d5817702fe 0x8ac096857885db 0x2fc645f82fe8af3 0x109c21483f912fd) (w 0x2fd6115861887f3 0x7625fcc33d0851 0x149c2c187b30352 0x1e9c29984030456)))))) (q (q (q (q (q (w 0x1cf43908bfb81c2 0x2ffe3ab80510e06 0x1cf411586ff0a4d 0x1e9c29984030e42) (w 0x90c0b182108dff 0x18f4293858d0b42 0x14cc201873d0456 0x300602887030f4e)) (q (w 0x1bfa601c1630485 0x1bfe3ab88c71802 0x24c2600c4a104d9 0x139426d4c0589ce) (w 0x18a421784e589ae 0x301e29c853f0abe 0x74a604c1e503c2 0x8340938c091806))) (q (q (w 0x163430e85a10b06 0x6a42bc863d0a4e 0x8ac36887a90f66 0x14438187210e7a) (w 0x13b43d385330806 0x1bfe3ab8bff0dfe 0x14cc20189e10e41 0x231c3ab873d0f4e)) (q (w 0x25f64be887093c3 0x74c11b8aa11811 0x2a860d482190456 0x1394217812d13a1) (w 0x14e429f855f0c52 0x15dc2c18aa101b6 0x6a431e85270c3a 0x1b443d48bfb0f66)))) (q (q (q (w 0x1e9c29984030456 0x278427682170432 0x1c8439e87570dfe 0x243237fc0510e06) (w 0x8ac4e8490d8456 0x27860d487b293a3 0xa842364aa18e42 0x50c0a484b9096e)) (q (w 0x16415a88a688db 0x1dbc3d58429084e 0x5f43d88659067a 0x4b42b7817702fe) (w 0x384296822b0f5e 0x2fee19e84268adf 0x5fc0be87b10cb2 0x1ebc096816917ff))) (q (q (w 0x2784438857f115e 0x15bc10d86a507f6 0x1cf22b7c22b01c2 0x23ac21349e19542) (w 0x1ec432c833d0996 0x90c0bb817f02fa 0x4b4106858b0b32 0x1dbc3d589e10f5e)) (q (w 0x15bc3d6852d0456 0x1bfc3da8757118e 0x1cf439080510e06 0x25f65ff897c91d7) (w 0x1ec4461c8c3132d 0x211c2124aa187f6 0xfec28f8b4f019a 0xdd40ae84a897ff))))) (q (q (q (q (w 0x1094173834f07aa 0x12ac5ff84271332 0x1dbc3d584331542 0x25f406c856f0f5a) (w 0x8ac3da83fb025a 0x27843d78bf50e42 0x23ac10a821b0d4a 0x1cf43ab88c70a5a)) (q (w 0x1bfc02887030e42 0xdc4175415d8f6a 0x15be09687ae86eb 0x29c171833d0cb1) (w 0x90a463c76f0f56 0x19a475c22b175e 0x2b24173851f09d2 0x10944bf83cd0786))) (q (q (w 0x86c35283fb07f2 0x19e3b787ab042a 0x25f61e68b131511 0x16642c5856f0419) (w 0x25f433f88c70482 0x1eac47585310f62 0x1c0c176822b0ede 0x15be03387210352)) (q (w 0x25f43d8853117c9 0x15bc0f3867f1146 0x1d5c3d981a900ce 0x1c8439e876f0f56) (w 0x1460ae86ff00a2 0x11620aec5030849 0x1b402844598866 0x7ec0fe86d28adf)))) (q (q (q (w 0x15742e583ae8dff 0x132c2528a72875f 0xcd457544a58992 0x2f1a252c4a50b97) (w 0x117c43d47218156 0x2c0c25a89b6918f 0x18b42cc87b50cfe 0x100c3d385331052)) (q (w 0x23ae21684da896b 0x1cf4115806d0969 0x1ec43ab84b580a2 0x10741f487a493c3) (w 0x86c122859f110e 0x14041828af70d4a 0x2b5c26384c908d6 0x77c0fd86ff179e))) (q (q (w 0x14cc39e822b0ede 0x854409459f80a2 0xf8c10a851e94e7 0xe444d488131543) (w 0x29f427484bf0a16 0x14cc1158177179e 0x2bae39e80510f62 0x14342848b910da5)) (q (w 0x17bc226845f14fa 0x3b43d9842d0c7e 0x23540b987ad01b2 0x27842cf87af15d6) (w 0x1cf4115876f0f62 0x1e9c299840300a2 0x2ef4124459f8eae 0x278629985990c5a))))))) (q (q (q (q (q (q (w 0x61410b8bed1669 0x924122842d030e 0x18fc2cc89e10bde 0x1ea43d684611052) (w 0x1440e7822b0da2 0x61639e87b50a66 0x21b418c8bb90f65 0x1db40bb89e19026)) (q (w 0x18b430886d10f52 0x2bae299822b1052 0x151c381823717bd 0x1cf411584030a4e) (w 0x2bac4f087a70a66 0x7d40f886110c5a 0x1eb40c284611052 0x8ac36887a90eda))) (q (q (w 0x1ed43d385330806 0x10cc2ac41858e7a 0x61402884ab11aa 0x1c0c2cf87570f5e) (w 0x112c009853a830b 0x124c25782c5089a 0x13940d6820b091e 0x61c2e880c30c52)) (q (w 0x17bc124824513ce 0x18fc2cc85fd0c3a 0x1e9421688290c7a 0x1ea43b687ad0f66) (w 0x13b4299822b0da2 0x19fc0ef87af0e7a 0x14437f813b03fe 0x242446384ba8a77)))) (q (q (q (w 0x19642ce831d0866 0x8ac0bb8bbf0492 0x5cc02885330e7a 0x77c0fd853b01ee) (w 0xacc285453b80a2 0x156653e84e908fe 0x20cc4d4831314fd 0x14340d283910a7e)) (q (w 0x119409d84d71502 0x1b4c26e845f08c6 0x36407689f5089a 0x1b443d4876d113e) (w 0x18743d980510956 0x1eb431f85ef0c7a 0x1562463c73d0456 0x1ecc21688c7019a))) (q (q (w 0x1e9c20180510f5a 0x3dc32248c78956 0x6143d7853b118e 0x1443b787030b3e) (w 0x1d5c3d385330806 0x14ee09089ea830b 0x138a2cfc22b14e5 0xd9e27c84fd06ce)) (q (w 0x3aa271ca51093d 0x5fc43683130632 0x166431684b50f62 0x1b443d4876d1052) (w 0x100c02881cf0456 0x1cf43da87a70a66 0xb4424f40eb8f5e 0x17f45788493096b))))) (q (q (q (q (w 0x16642c58bee8c8b 0x16841cf48c7910a 0x2bc401286050246 0x12544d782910856) (w 0x132c5c5845708b6 0x8ac23a80f3098e 0x2641bc8356804b 0x61407587568133)) (q (w 0xb4406e84e281d7 0x22bc578849302d2 0x10b431e86410bfa 0x2fac10c82170f66) (w 0x12ac11586d10f52 0x127a091c73d025a 0x124c29f82d10c1a 0x17f40d2829195e2))) (q (q (w 0x1ecc216863d0af2 0x12ac11586d10f52 0x5e40bd873d025a 0x191431e43798246) (w 0x14fc30687b3085a 0x5ec0bc8379042e 0x1eb43d7812d0246 0x1cf411586d10f52)) (q (w 0x1b4a091c4ab0a66 0x2b9432c84a3004a 0x1cf45f5817702fa 0x1ebc028847114fa) (w 0x27bc6028af6804b 0x1b4c2518a07077e 0x1a9421989ed08aa 0x11c453e80250436)))) (q (q (q (w 0x1cf43b787ab0246 0x1443d385330806 0xe7e2998bea8247 0x1cf40bf85330b3d) (w 0x116e31484e48857 0xbc48f853f035a 0x92424981690212 0x16642fe861d115e)) (q (w 0x10b4414863d0c82 0x1b443d4876d0f66 0x86410b812d0456 0x5fc27687ad17d6) (w 0x1bf22cfc7af0f62 0x22142cc88230b16 0x4b40bf85330456 0x14437f873d0f5e))) (q (q (w 0xb9c1708bb48c8b 0x147c24a84a90936 0x11dc2858a4b0722 0x1b4c53e84e908be) (w 0x86c352843313da 0x1dbc3d586ff0c8a 0x48c3d8842b0b3e 0x100c3d3853300a2)) (q (w 0x5fc1cf442b8e7a 0xbc41638882873f 0x107c5258043060a 0xe441538a7904da) (w 0x77c284850d09ce 0x208c44385990492 0x36407d81690aea 0x1dbc3d5845708aa)))))) (q (q (q (q (q (w 0x14cc201873d0456 0x1ec40bf80510f4e 0xc3451240438246 0x208c30884bb060a) (w 0x227c06c845302d2 0x117c23b8af70a02 0x14cc115876f0086 0x1ec40bf80510f4e)) (q (w 0x10e39e80d10246 0x227a163c5330ae5 0x117c25b861b14e2 0xb1c0b480d908ae) (w 0x1a942198043092a 0x10ac068839f0436 0x5fc3d7812d0b3e 0x61407581230f62))) (q (q (w 0x100c028873d0456 0x10e3ab87a70a66 0x124a075c461109d 0x48e216863d0bfa) (w 0x1e9c02887210085 0x8ac03240438eae 0x9240fb8bc680cb 0x2f320c2c73d0456)) (q (w 0x772163c53f0bf6 0x2b6a178c1c1038a 0xbac214439f82ee 0x196419e842713fe) (w 0x10ae1958bd285d7 0x9244dd81f717b5 0x16641cf852d0456 0x1ed43ab852d17ce)))) (q (q (q (w 0x14b45e4439f8e7a 0x14b40c244538e7a 0x1ec20c2c0510eae 0x5dc0bf817d05d6) (w 0x1eac2298599030a 0x1d5c3da80430ede 0x8420c2c39f0e06 0x128c26342eb80ce)) (q (w 0x117c53e8bcf0da6 0x3b43d6842d089a 0x8421cfc0d901ee 0x1ecc1cf8067126e) (w 0x162c02887570456 0x10c3d7873d1016 0x1c0c09682ea88a7 0x2f9c29887b108a6))) (q (q (w 0x1d5c39e822b0f5e 0xbae2c581850086 0x19c1238177139d 0x1cf402187570456) (w 0x114e0c282eb0b32 0x124c246812b09c5 0x1e442f682c10bfa 0x2d641788295073e)) (q (w 0x13145e784ff0a3e 0xb2c25083310992 0x7cc46e897f0792 0x1b443d481df03de) (w 0x19fc3d9873d0eae 0x10c3d8805112fa 0x22aa178c7ab0ede 0x7ec37f8ad71286))))) (q (q (q (w 0xe7e028876f0f56 0x23744bf84a11795 0xbc41208177073e 0x19c115876f0f56) (w 0x1eb4216873d0eae 0x1ebc3d880430b7e 0x1ecc0c282eb0b32 0x11ec5c942f180a2)) (q (w 0xbc21cfc5130a36 0x114c29887b111fe 0x10c3ab876f0f56 0x1eb2178c7a5030a) (w 0x5fc3d88379004a 0x1ebc39e822b048e 0x1c0c021875700ce 0xbac2cc873d05e2))) (q (q (w 0xf0c5304025830a 0xbb412081df11ba 0x10c115876f0f56 0x14c43d8873d0e06) (w 0x1bfc46e42ed8eae 0x1eac25084a312fe 0xe7c45343798ede 0xde43b787ab05da)) (q (w 0x10c3ab85310f62 0xbc4012806700a2 0x166402187570e7a 0x2522012c18505d6) (w 0x678582 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(11,936858134101762188),(14,1035941725963935914),(15,778327),(16,1035947225669755014),(17,1049465171377447046),(18,117654053109792),(33,15034138710),(34,4787153802823830214726680507973770),(35,66498447197157976588845200),(40,14362787926),(46,13651113095330943262770),(47,1121528814205796553),(48,95663820357678),(50,576512433376944170),(51,109411771653779054783848495),(52,65289816507438526236926088),(63,117659959230603),(67,1080977169931173935),(68,111225898279992691517825041),(69,74961998034774438123348116),(75,25942769225122153660684405521167855167062856171549),(76,74962440711598410707476620),(87,9262120995),(92,106663836205190),(93,106664104640646),(94,1474739),(95,15234842758),(97,14905419600110310195234),(98,106663970422918),(99,106664238858374),(100,106664775729286),(107,107214464712872),(114,9187577545777651245257),(115,2028374673607142817089751238328326),(116,10847144907794660253702),(117,316949224232528776009104212016),(119,1121523315976298665),(126,69823804979453883109982342),(127,8486331036855090659496),(128,1035927981128999046),(129,778304),(133,4243165518152533098566),(145,316947410622438425180424880170),(153,10994520702001000833034),(155,11544125578),(156,11678343306),(158,232760536037143350028504883242),(162,9150404751430072582169),(172,936852638154465425),(174,1121531012490952889),(205,131953275027600),(206,126451555524672),(215,14363033811),(219,112443752355270242096283730),(257,1121523315305160857),(259,136351858475181),(263,576512433376944178),(277,516155),(280,1035941727306178694),(281,1035941726030749830),(300,14794739153262386675778),(314,17115838912022541379696567684838801414),(318,247614002861602096447494873094),(319,12027736550504451858438),(322,132505044328583),(325,118211460325511),(326,12618090910408166268998),(328,4036587345214876296287292840751223722029154338),(329,69521204589670402503540930),(330,64685206127272410331078795),(341,1121528813870252208),(347,1008925627905581208),(355,487304290122605574901487157182466651111458),(356,13691871370),(359,1630361895557636173),(363,1116992769656299574),(366,13893157002),(369,1121521666642018498),(375,8744747595568908574868),(380,50033081278528),(395,12215238719),(404,8412670175645416308881),(418,13651113095330339184727),(423,8412728726838417309849),(426,916177787583101432530488442964),(427,136355885252788),(428,1736915),(429,1753299),(435,931043344366741608341088698420),(436,13020520582),(442,72846193342493847952310448),(458,122408203798455938494070850),(471,2434136767347830231678982132613144),(474,1121523315976626377),(479,132506990485703),(487,9187505488733100589209),(488,1117015867454570701),(491,614085967264501865862003212471),(492,74962256293719262833090758),(503,247616118703174372530829410332),(508,9187505493131415535773),(513,1835103),(517,284758853980834210783664201807),(533,74962293209726508034957519),(535,194620672491619),(536,194621209362531),(537,227),(548,118761685942470),(556,127558852591782),(557,123324084731801904668377138),(563,2454431560583041301546289728946210),(565,132506990485680),(566,7464818089662154145019176805572648),(567,13282196226605859799080),(575,1080992019110232232),(576,15906513073),(577,1117024664621220008),(578,1121523315976560841),(590,500915750973232424705161973518060919259202),(591,1639371844329504812),(594,616566985757421325704538464401),(596,131957301805228),(602,1639371844329496620),(615,68917073748281861346967709),(625,277331515718200797126260490274),(626,112443752355270242096021554),(629,1026940026280878283),(631,1671371),(634,911162559004888571988586995760),(650,4722884448507866341431),(659,237503102304318),(666,14351864145614343323654),(667,1035945575932575878),(668,14315123789751604543522),(669,1040455771153162409),(670,15089733908562725388294),(671,15089887040847405711394),(672,1914089222441615402),(673,119310971953353),(674,2810167),(675,3547451),(676,75264635363109006095352008),(678,3318031),(679,3514641),(680,767575416430541658444316205106),(681,13577312604388730871887),(683,3514653),(684,75264487744095128357609640),(685,14794739135668052885538),(686,14499591248083033849922),(687,3187043),(688,11812593707),(689,3186983),(690,2434149150677748454006948261855266),(691,3350823),(692,2028384577127457100133599765872650),(694,163425616307353245215308726278),(695,14362550358),(696,8412728724089973891266),(699,3547439),(700,38689574254271261716135983),(701,163354646046384696539016463816118745096239),(702,136904768684245),(705,3547447),(706,614054529363309102598229131288),(708,3350841),(709,3383611),(710,3416379),(711,3039547),(712,2842939),(713,1400676665629884486),(714,11695686131284848214050),(715,9262121061),(717,62265435742876076761104416),(720,3547457),(721,38690090763106424826773529),(722,2028448957264014187361744988487686),(723,3187015),(724,14647165200672710262850),(725,316947410474810426097557692478),(726,14942313105852063088706),(727,15052993570294320398402),(728,126453099315302),(729,1878064824006098994),(732,3481935),(733,3514703),(734,3187027),(735,1085494518152093871),(737,3449175),(739,3514711),(741,8892357580805304238225),(742,3383643),(743,34760011924705550136705079),(744,123616834470152191827386402),(746,3514715),(748,13318999609771288756258),(749,9262121074),(751,2454451367624149564049094705676313),(752,98967590600818),(753,131950657454192),(754,1589867437229572155),(755,85771169087516),(757,11745411211),(759,3449191),(760,727942899128487870845396770822),(763,9262121066),(766,3416427),(768,2974043),(775,15369060486),(777,13355924648408021327914),(778,2596428235151315392007591835336736),(779,72846340898429289400500397),(780,4722789855323237048370),(782,3416435),(783,287236849716500806075570118703),(789,12282052694),(791,2596448045819348736853068325781536),(792,111227595520068409375907920),(793,114363102478407),(794,100949254004974105169363023),(795,8486322025807343845510),(796,75264192600716640590938286),(797,316949224343168704206558650393),(798,228707009282110),(799,230906032537662),(800,233105055793214),(801,8892393620597372199057),(805,1026919683100868776),(806,136903694680245),(810,792320313167227029267520159773),(818,98967590600762),(823,83572145831960),(824,21270102383924464616588045829473239072),(842,190773858123838),(860,13208413748962376736809),(861,38690090808160015501213752),(863,100064820248630),(865,9262121018),(867,1085491219147604166),(869,38689574245281106435366974),(871,113258959781966),(873,963869287847886934),(875,9262121050),(877,123154564431968),(879,1085489020191482032),(880,316949223531381346828437291040),(882,8412539555311223431340),(884,74962293182703809416765640),(886,34760417753075723381891146),(888,38689094629935189449990191),(890,136348703965304),(891,9039931532844889342146),(892,1121528264047395029),(898,1099002018902016177),(899,67707852753721205614714937),(900,1121526614914212056),(902,1121523865128444088),(903,1121520015294005401),(904,596757225045801650684908077250),(906,1121521666642010306),(1003,1035926881885814886),(1021,1639370194860736556),(1022,1080959577744613423),(1023,12322934001327489499206),(1024,196819561537603),(1025,196819561537571),(1026,1026942225639678146),(1027,1035945575932051590),(1028,127008090284233),(1029,3383655),(1030,69521499588894111922782255),(1031,9150621011627119288416),(1032,9150621011629736509529),(1033,38689094508322055652769824),(1034,9150666047626010296409),(1035,113813212446865),(1036,3449209),(1037,299615645461891771489036132384),(1038,2596448045819606860651415803920416),(1039,50033081278522),(1040,8412692696941886718105),(1041,3383599),(1042,1810643),(1043,13356379571894843359274),(1044,227057741840446),(1045,316949223900415307494430392345),(1046,1121528813870399686),(1047,38690090862203211029659704),(1048,194072393007166),(1049,38689205319405182097276960),(1050,299615645461891774238419107865),(1051,1967626492090138453476072975892512),(1052,2028448957264014187371642338213922),(1053,3481959),(1054,316947410622438425180156444710),(1055,132506722246864),(1056,36574286196931022201487422),(1057,75264044999737504878420162),(1058,74962256293719262832951494),(1059,136355885293748),(1060,8412692695292820635842),(1061,113813212455110),(1062,596757225119620152176533700742),(1064,98967590600768),(1065,91277699689437103546294314),(1066,9187582063123053093072),(1067,792320314938127972791786790944),(1068,1080949679992873053),(1069,235304079048766),(1070,1544768760807088178),(1071,8855139778499468304443),(1072,13960339527),(1073,103370832354882263429341266),(1074,1425471),(1075,12214345791),(1076,96718234961208694821560337),(1077,11677474879),(1078,68457696234288978104637167672406442016),(1079,873799495061913738),(1080,11437526296992653131814),(1081,132506722082992),(1082,132502896615594),(1083,2629947),(1084,12876277769596593307714),(1085,1044962122311065775),(1086,68308736531263476317208622),(1087,123709018415257),(1088,132506252411087),(1089,117657006293078),(1090,96718788228420168709439520),(1091,3514721),(1092,299610809426589934044477620249),(1093,9187577554574884929689),(1094,132506252411081),(1095,3449143),(1096,1491007),(1097,15033442362),(1098,15033442394),(1099,9262121024),(1100,10537189434),(1101,1026944424595808450),(1102,9187564043225576104141),(1103,101167352152230),(1104,1117024664621359281),(1105,1026944423991722137),(1106,13020487818),(1107,1026944424931295426),(1108,1445718706331541559),(1110,117658012606555),(1111,3481903),(1112,1695939),(1113,1013426478417297472),(1114,1253439),(1115,7822338331541016494214),(1116,3383607),(1117,132506722214096),(1118,67707557569739948162424879),(1119,1026942225639629000),(1120,26599578134329822517215302),(1121,1085491220020117599),(1122,96768768712843),(1123,38688024574646132289126432),(1124,9150593984536427307062),(1125,2892119),(1126,1117015865104793657),(1127,14315123807345938333762),(1128,10268786752),(1129,38689094508320405579890717),(1130,127005875372207),(1131,8302030243598126940214),(1132,3416411),(1133,3357703786016606339142),(1134,9187564039927108223160),(1135,127008023118031),(1136,118211460325577),(1137,68917073748280761365684418),(1138,1117010363989803073),(1139,16644055153),(1140,16644833409),(1141,13651108587333000773682),(1142,1035945575462789254),(1143,127005875364010),(1144,1035891143059628115),(1145,126450683011155),(1146,1035913683047817277),(1147,85769557909565),(1148,5839151168),(1149,15503745190),(1150,13208413754460270542886),(1152,1008869545362612320),(1153,74962293209726508034556072),(1154,16711983288),(1155,132505715417264),(1156,3481969),(1157,100066095317046),(1158,1414189110893436975),(1159,792320313167227027617648738321),(1160,3449203),(1161,833263249520951440),(1162,58828167438379),(1163,8412728729037172129949),(1164,124524082079557739306483744),(1165,1040455773166624934),(1166,136353267253343),(1167,2089335797133173826439968242941962),(1168,2170465435547780508135207559380998),(1169,136346555850807),(1170,13960339591),(1171,11879669898),(1172,1116976274834137143),(1173,316932297389292601654705995808),(1174,1116988373153439787),(1175,118761685901513),(1176,8892357580805304344770),(1177,792320315233275877971072516128),(1178,21270102383927789494529794945375920160),(1180,11744403495),(1181,136352528539703),(1182,13651108582383788974135),(1183,977398780709625990),(1184,3481963),(1185,12685009069),(1186,11745444009),(1187,1414193508939948087),(1189,1121528813870399654),(1190,121509995208909),(1191,35063092006408789468790858),(1192,1670894292203814954),(1193,8523413693231168536710),(1194,1035945567341568064),(1195,1612398074918617126),(1196,106389641527148872540094481),(1197,1085491220020134095),(1198,1080959577744744497),(1199,1035886192102858791),(1200,75264044999739154682732738),(1201,136905573990505),(1202,1116927895785627673),(1203,127007553347785),(1204,127008023109834),(1205,2332742054721546701969483549368358),(1206,8892357587952868188354),(1207,11812593803),(1208,15369617503),(1209,113253993013265),(1210,74962293209726508034818248),(1211,9039931536143424225474),(1212,134705275699413),(1213,8412728726839155589314),(1215,9187505493132019597506),(1216,14429536320),(1217,13960339595),(1218,136904768684149),(1219,136903694680169),(1220,136903694032953),(1221,113258959781983),(1222,8892357587952331268290),(1223,113261912252470),(1224,113259898986520),(1225,8597218681173656813736),(1226,1117016417008984216),(1227,14362984543),(1228,15101296841),(1229,1117025214175502509),(1230,12416573609),(1231,9150287705671201398812),(1232,279805582297415733729370300448),(1233,38689205305894383349137437),(1234,136905573990569),(1235,123709823754385),(1236,38689205319407381657403424),(1237,4722789871818260496446),(1238,12765628835850359627855),(1240,9003002018100078502036),(1241,123708816728209),(1242,132502963167313),(1243,62480206769714182103696266515259326489),(1244,13960339531),(1245,316941062212174279357734584349),(1246,287236849347507371761057022026),(1247,1116976276981891161),(1248,13208765036330985783399),(1249,1085494518957400233),(1250,871548477747684348346489184288),(1251,1035925232752582790),(1252,123709554401361),(1253,132506252337354),(1254,9187577559523492823249),(1256,576512433309761578),(1257,1121523865061089449),(1258,29319919527920163474620441),(1259,810743601982406702),(1260,15101296721),(1261,616567892894588977933727752392),(1262,1121520017039089872),(1263,130307229155533),(1265,13208413754460270772294),(1266,1121523315976634537),(1267,96718788228419618550841369),(1268,1085494518957547718),(1270,1121523315976364201),(1271,70126220951341723301773506),(1272,1040455772629491847),(1273,1121530463808970968),(1274,9187577558973266985127),(1275,122105197422654854925770786),(1276,511805949951477851509452113648690531991618),(1277,871548477747684348347026112544),(1278,38689205319407381120532512),(1279,15101239504),(1280,819754099772031030),(1281,100949475365906288218857546),(1282,1040450275608510671),(1283,1121528814205984976),(1284,96718234826095207838384153),(1285,1878060425422848074),(1286,9187564041576979857602),(1287,136904298832025),(1288,1508769654561849426),(1289,103367400792108542938767439),(1290,2941275),(1291,2170475350252355925755882562535503),(1292,8486466158589753491590),(1293,8486466158589753491595),(1294,69521130771167260872106184),(1295,8486466158589753524424),(1296,6775131975356348764950071230414920),(1297,3039579),(1299,1914087023150121030),(1300,1666466560019808338),(1301,113259362271279),(1302,2271889873848535090615370251567138),(1303,131957301805227),(1304,15533095372591697952855),(1305,132502896590993),(1306,1540294300586934359),(1307,114363101438023),(1308,11677712430),(1309,66498742345067553988214924),(1310,128457260727661745998151750),(1311,118761684885575),(1312,1035927981598785670),(1313,11745411210),(1314,123709823770769),(1315,12322848430735546228806),(1316,1000292125438272184708288053282),(1317,1026942224498704541),(1318,114363102494858),(1319,1044962122311327951),(1321,1002761658545695085601533558850),(1322,13208332681419164295238),(1323,132502896558225),(1324,96717644530288698296041497),(1325,1044962122311000233),(1326,127008761258150),(1327,124524082079557739037982752),(1328,8892357587952868163778),(1329,9150598491436738052248),(1330,14430118089),(1331,1049465169229701254),(1332,1666466566462398514),(1333,1040428282691272873),(1334,8560329705972183711912),(1335,136905572950073),(1338,9187505488733838868674),(1339,1085497266528559277),(1340,70126220951343373106135234),(1341,936862534161449014),(1342,136904768413877),(1344,38689906390261073732845630),(1345,127008761233513),(1346,111829918476942290041921591),(1347,11745443879),(1348,1026944424595751106),(1349,1634898480936575074),(1350,9150670557827942441133),(1351,123159731847264),(1352,14429536346),(1353,126456052441222),(1354,1433766),(1355,1008859097048932395),(1356,96218677297201),(1357,106664373076102),(1358,7933036814229268979851),(1359,9187577559522083479729),(1360,134156257042493),(1361,684600475714592801),(1362,15369437304),(1363,38689094494803559316799526),(1364,11437499272096421175334),(1365,125908511481958),(1366,15369633904),(1367,10268786742),(1368,1072111691360620170398830813226),(1369,11142585555746422120490),(1370,124806650757288),(1371,8412728726288862822557),(1372,109412029912708484048576559),(1373,1121521665433944159),(1374,72846340947976033335263408),(1375,14832722058),(1376,113259361812527),(1377,98967590600767),(1378,1008892084679827514),(1379,100949253964441708053258310),(1380,1013422628717961364),(1381,1409195),(1382,1761343),(1383,810743601982406719),(1384,8486321992267675230262),(1385,819754099772031039),(1386,127005405601927),(1388,8412728724089973784721),(1389,117659556765782),(1390,8265100726655300206736),(1391,12987016787981905813536),(1392,111225898316026438285582384),(1393,111225640025577860217970735),(1394,1121528814205984944),(1395,72846193360509896266252482),(1396,1121526065158389941),(1398,1117024664621359272),(1399,131957033476281),(1400,13355929156955920621615),(1401,1085497267669303441),(1402,123708951314577),(1403,9003074067446503940253),(1404,3579091724402445123609),(1405,1116976276444995642),(1406,9150269683578593550423),(1407,873799495061684358),(1408,1117015863091470423),(1409,1117015867252736089),(1410,1080981022584717456),(1411,7896134288640320413774),(1412,1103483076057931942),(1413,70428415467721786926940354),(1414,1008889886528970839),(1415,1008889887065841751),(1416,9003092095590183960748),(1417,8892357587951592947865),(1418,128104917229737),(1419,15637799081),(1420,1121514518809747640),(1421,1121522216330772632),(1422,91818483040334),(1423,68916926156309924821926082),(1424,8855364996965891448886),(1425,8412728725739174199490),(1426,1121528814205788361),(1427,14564319433),(1428,136903627759817),(1429,13872496542763753201720),(1430,18112759891526742782501747786997104674),(1431,13208386729564038815782),(1432,153825742750172195952898288667683769876514),(1433,128106460790951),(1435,7600761199081552486428),(1436,927820695726858321),(1437,96768768704647),(1438,316941969976580762539573641245),(1439,13208337187767973437478),(1440,11812593703),(1441,16175112368),(1442,31133086873891927057096778),(1443,614091105974070521880817033383),(1444,74962293209725405503029423),(1445,8486466158037581258886),(1446,702614872478982169),(1447,9150666051479267508390),(1448,96768768655499),(1449,15571148998),(1450,114358941212808),(1451,1121530463808970936),(1452,873799495061987466),(1453,18777373889419200718953653516160606242),(1454,12618117945200271351833),(1455,136904030462136),(1456,106664910250122),(1457,1117019159076413545),(1458,1116991675178483832),(1459,12618581870389326774360),(1460,932346290217803914),(1461,12765628835850292445263),(1462,136903225057464),(1463,1040432681274720431),(1464,11437499273745889951799),(1465,1121521114201645228),(1466,10201063448),(1467,118207701663768),(1468,100615515619352),(1469,810742502202212376),(1470,98967590600810),(1471,68915929865476964667949194),(1472,927840490828922958),(1473,927817398533611537),(1474,75264524642109965081100456),(1475,648594221636902959),(1476,1008919573410086987),(1478,79170139275311),(1479,34760565381073157921366095),(1482,616566986089552809718844162242),(1483,100059182391339),(1484,36573585135081780064796704),(1485,67705454253615874736373792),(1486,67705454253603778095169568),(1487,1008905284121591904),(1488,564555065922452715531917860897),(1489,684626314707345437),(1490,36573585135079581041541152),(1491,132506721951920),(1492,68915413320611902946066448),(1493,792320314938127972792055226400),(1494,134705208270977),(1496,16711983320),(1497,136355549028417),(1499,11437445230550160171055),(1501,112736502093620529255030818),(1504,3367551376800435427685103380448792050972033058),(1505,7342512083313423121744144143638577),(1506,1914089222441812010),(1508,227057741840443),(1510,891425031574052344718489354278),(1512,1085497266528706761),(1514,123709555335313),(1515,68917073725759463754014865),(1516,8412728726287990104209),(1518,1085481321462112361),(1520,12765583799854018740253),(1521,11745189927),(1524,153824247165813226898073070772647151149090),(1527,172627352576042),(1528,8412710712440176369864),(1529,14765654111),(1531,8117544790661948219532),(1532,132506252411025),(1533,132506252443793),(1534,8412728728487013326993),(1536,8892398121998244970690),(1538,75264672261099652355055810),(1539,503637843795665278203456558679590902759458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10aa0c2c0ed113d 0x1443d589970b7e 0x24e422642eb8086 0x16642c5880b0422) (w 0x147a176c22b048a 0x1a941fd8a6312f2 0xbb2178c2150436 0x23bc3d68461085a)) (q (w 0x16642c58211024a 0x19fc0fb82f1048a 0x1cf411587af00da 0x1ed429080430eae) (w 0xbac3d880510f66 0x14844634211804a 0xbb63d782eb825a 0x1c0c19584c902ee))) (q (q (w 0x22b417889970422 0x1d5c02180250f4a 0x5fc17643798e7a 0x22b417883790f62) (w 0x10c3ab873d0f4a 0x8461088703004a 0x144428b870515b5 0xbb602182110a32)) (q (w 0x86c426817705d5 0x1a9414282830552 0x230c1fd88a707e6 0x1eac19587af0602) (w 0x115a142c9970ede 0x117c175c12d1566 0x242425b87af0866 0x1eb42cc859d1046)))) (q (q (q (w 0x1ec40bf893510ae 0x7dc1768703050a 0x8ac3d288ad0cfe 0x148402187570e7a) (w 0x84424a87b5004a 0x8464dc84908087 0x1dbc3d58abb132d 0x960218025050b)) (q (w 0x26cc1fc897f17ad 0xbb64bf84248087 0x229a178c4270666 0xbc617182f10672) (w 0xde61fa898d07f1 0x18aa1cfc33910fd 0x19fc04e86a5011a 0x943ab80510ade))) (q (q (w 0x10ae0f48698804b 0x1e8a229c18d0fe9 0x106c20e839b061e 0x280423e872e8937) (w 0x92c12683868a37 0x59c0b980608adf 0x88a0b3c17701b2 0x54c57242238b2a)) (q (w 0xe6c334415b82b6 0x27ea24dc49b0836 0x243a2b9c6b7166e 0x19da2bac8290b32) (w 0xc3c3c9458b873a 0x11f40cb84ca8b2b 0x514339459d865e 0x259433b41459252))))) (q (q (q (q (w 0x25cc329459f9252 0x19160bf88128c37 0x196606b800916fd 0x1b4627482010a15) (w 0x20ca37ec11314d9 0xfa42b946ff861a 0x7a4327449b8936 0x2e40ee45738cd2)) (q (w 0x181a381c0050012 0xfac2d747058a6a 0x14cc3ab43eb87da 0x77c28643ed8f4e) (w 0x3ce079889e8e43 0x13de21e843909ed 0x11523dac4710a19 0xf7a426c25704a2))) (q (q (w 0x18f44fe88d9059a 0x145d442cd87ce 0x22ae10a815e909f 0x1c0a456c4e70a15) (w 0x24b43f9464b8c96 0x14b40bf86e08e07 0x191629886449187 0x231e05280ad0c91)) (q (w 0x114247fc0e1167d 0x2c2d8492d84ee 0x10ae21586b6926b 0x24de50081e916c9) (w 0x24e600480050bcd 0x184a4a4c0a51375 0xd3426d4965825a 0x14cc4a449738352)))) (q (q (q (w 0x1b543b888389293 0x1e1441c49798f72 0x17da41cc6eb0fb6 0x2a0c2a9497d811a) (w 0xd1c2d249af84de 0xe0c13a83848b4b 0x136c2c7821284eb 0xfa434e458f8a46)) (q (w 0x273e2508a069377 0x2cba4f0c14b0cb1 0x36455449eb81c2 0x1d3c09687f293f7) (w 0x1d2c09687ee944b 0x192e06b864a94a3 0x298e00480050dad 0x29c633e83ad0f45))) (q (q (w 0x1d3a531c7bb14c5 0x7ec3264a73875a 0x213e32f884e94ff 0x2e8c33580a90c91) (w 0x29ce53986749507 0x1074538830d1029 0x2056418840d0836 0x18fa418c39d0d11)) (q (w 0x28c641983051462 0xb4c40c836b13f1 0x18fc23088410632 0x11724fccba51352) (w 0x20244224ab38716 0x111c1448aab07b2 0x3ce06680f29577 0x112256bc44108a9)))))) (q (q (q (q (q (w 0x2b6e1448a0506de 0x2406b80050171 0x1e4c1f486a295d7 0x2dfe23086ba966b) (w 0x25a45c5c2531091 0x70c05e49698512 0x2b16562873e9723 0x2e4e00d838b127d)) (q (w 0x31a5c5cb8b0605 0x2f407f49839306 0x24e635689389747 0x2ea6346839d0f61) (w 0x1cf2586cb0d0f5d 0x2bfa5d7c675073a 0x3ec4374bb580ee 0xdc29b40fb95fe))) (q (q (w 0x15c15880289773 0x8ac35d405380a6 0x1bd436185e308c2 0x12c3d14bbd8b62) (w 0x5843fe4bbf8cd2 0x2dde0378b768ffb 0x84a5bcc06d16f1 0x8ac10642138456)) (q (w 0x2b1e2048ac6841b 0x2f82044c5310111 0x96c58944018802 0x215e29888569627) (w 0x2b82202c4051389 0x8bc48749c58a52 0x240e5a18902921f 0x15a22b2c4390ac9)))) (q (q (q (w 0x8ac09e45698166 0x230e11a88c2827b 0x18ba271c43b09c5 0x8b4370462f8a56) (w 0x306060846c8dc3 0x166a236c0d30949 0x32c31b44a58456 0x9d620382748b37)) (q (w 0x2dc2203c2651625 0x8bc42b46378456 0x1016295840490af 0x1b824d6c4091359) (w 0x2d0c1ba46e18a5a 0x11b60ca846c86eb 0x2ea56ec26315b9 0x27143e04ae180ee))) (q (q (w 0x2dc60a886589627 0x147a5e3c4a30991 0x23436d40998132 0xf525e7c6a91797) (w 0xd045e9c42913fe 0x2bec39e4995932a 0x2f5e04680fa95f7 0x10925edcafd1779)) (q (w 0x29821fac3f517ee 0x2f7e2128a61878a 0x1ef22a1c54317a5 0x2f861c28a3504ee) (w 0x1db22a1c5430851 0x2e44a9456f8ade 0x2f9606b80050012 0x1ebe3d783a30d15))))) (q (q (q (q (w 0x1d025f3c0f7169d 0x1a2239ec73d0736 0x9f25f5c7ad0746 0xf5a5f6c44d0026) (w 0x15a21ebc25104be 0x267c35440318062 0x6160668184933f 0x2c4e3de8b130f89)) (q (w 0x25b25fac73d0e9d 0x9541eb4bf7914e 0x53c02943d784b6 0x2ffe0fb881a829f) (w 0x300e44b81f70cdd 0x19d2604c0a90ca5 0x2f6a605c7350156 0x2343594bdb9806))) (q (q (w 0x303e01c82fe981b 0x92608c0751105 0x2342f14c1380ea 0x19da60ac0a50d66) (w 0x22c454d4c1780ea 0x5d401c80ba9833 0xbfc137883501b2 0xc14186873b0602)) (q (w 0x1ce433a81f70bbe 0x2194036822b0e8e 0x29ca2efc22b0e6a 0x302a41ac22b00da) (w 0x8ac41a85df00da 0x1a3a2efc22b0e96 0x10ec596483583ee 0x200440181f503e2)))) (q (q (q (w 0x17bc42b8ae30626 0x19142cc861110da 0x11840bf88290c7e 0x27e426f8840965b) (w 0x2004596843b074a 0x18442f7831915c6 0x5fc414863f01d6 0x27043b14ae388c2)) (q (w 0x1bfc182875505fa 0x1d743a88ba513f2 0x270631f85ef08c2 0xe6c1d68c170049) (w 0x225c01b87611382 0x1b404f8676965b 0x2cb460bc08d0d3a 0x292442b4b2d912e))) (q (q (w 0x85c1f283190b5a 0x2e9416685990432 0x1ef441486451352 0x1d1c3ea877f0dc6) (w 0x177c0308b2d15c6 0xe6c60988109493 0x1842068ae31492 0x19ba524c5df165a)) (q (w 0x1b43354ae39822 0x2ac0528c11811a 0x304e2ef8b2d1492 0x306e055806d0cdd) (w 0x177c5968a491826 0x26a404688589493 0x9140dd89f6965b 0x86c4a480950b5a))))))) (q (q (q (q (q (q (w 0x1acc42c83a50752 0x1e14375808d165a 0x20a42aa85990fb6 0x1d9403087c1059a) (w 0x178c52485df0e96 0x29243b28c151492 0x1bfc59a89a8812b 0x23f44a486ae8377)) (q (w 0x5d40b880d902ee 0xbfc180803904de 0x17bc20681bb158a 0x2e9418289a90c7e) (w 0x204c0a489c48377 0xdac2d785d10a7e 0x2dfc42081f503e2 0x184423088011006))) (q (q (w 0x18b427b863f0bde 0x2eec1b341f19052 0x6ec4e087608aab 0x1e1603d80248377) (w 0x2340dd88fd8736 0xc640f841bb806e 0x7c65d289a90626 0x25604a85df0375)) (q (w 0x8220ddc0750cdd 0x2bfc06280c90102 0x2b8a0ddc3d70376 0x16c40f8839b075a) (w 0x26ec3ac41f1912e 0x7c24ddc9a907af 0x19aa04ac0950bbe 0x305c04680a50156)))) (q (q (q (w 0x2dac3aa41f180da 0x2f6a4e0c7630eb2 0x18ac04a81f100da 0x1a3204ac09503e2) (w 0x86c444862b80da 0x2343a586b310b2 0x5dc2f248898eca 0x177c44485e28bcb)) (q (w 0x6cc5ad4095812a 0xb34107831906be 0x2cf420082451352 0x166410d83e91292) (w 0x8ac42d85d51052 0x6cc04686b68367 0x1f8c3c686f30f8a 0x2543fb87690e9e))) (q (q (w 0x1bd21afc0950dea 0x222635b85df811a 0x2543b4835f014a 0x1a8c430828c812b) (w 0x2e942d585c7060a 0x1ad4117839b10b6 0xfa434b86af0d4a 0x1a5e13b87a086bf)) (q (w 0x136a2bac22f0ae9 0x23aa352c0b5016e 0x20f43b148eb869a 0x1faa524c7610ece) (w 0x1a5e51a83850d2e 0xc84374c6e904d9 0x28c43c94ae384ce 0x8ac42d85c717c2))))) (q (q (q (q (w 0x941cd87c30e7e 0x25564aa87549463 0x255a0ddc1bb1105 0x3642ee83031016) (w 0x5d4216841b094a 0x1d343a48ac51466 0x103411588650e8e 0x126a252c035006e)) (q (w 0x28c41af8a3305fe 0xd401b8095004a 0x1774182807b011e 0x26ec41489a91066) (w 0x23e04a808f094a 0x1b3c2e3830510c5 0x16ac42d8833069a 0x176c2d881bb0456))) (q (q (w 0x23c04686d70d86 0x196a047c8fd081a 0x2ae43b341bb8b2a 0xd7e3b187610e6a) (w 0x126e05680ab0c8d 0x23c0f88c1b112d 0x7c62168612811f 0x231c34e80a30ca5)) (q (w 0xd461a885a4894b 0x1e6a2cac0f51485 0x1e7a2d2c7bd0812 0x196a431c7c10812) (w 0x7dc30a48838812 0x231e292852108c2 0xbea47ec3b7125d 0xe3a497c25104a6)))) (q (q (q (w 0x82212ac25504a2 0x3240628aff00da 0x110422184c48413 0x1cec204873e92af) (w 0xf6656b83d89377 0x82412d82511089 0x195a307c0bf0c1e 0x14ec07948839106)) (q (w 0x14ee00f802481e7 0x1e3c1364a3180f6 0x2b5e1dc83b70fca 0x32140c281114d) (w 0x2c4c54b2d9706 0x284323498b800e 0x25c44c588a6966b 0x2dae5f98b5b8806))) (q (q (w 0x19225c1c3a30cf9 0xc025ddc09d014e 0x2dac20184290716 0x2cd659a866a96d7) (w 0x2f6e17f80030591 0x2d3a5b5cb6b0a75 0x1f0a5f9c0b9018a 0x10a2204c7a10812)) (q (w 0x100c5b58997076e 0x150c5b588e11827 0x304c5b5840310fe 0x231e0c488c68a87) (w 0x15402c81550091 0x193c044872e8093 0x11c453c40598e3e 0xee400f828491c3)))))) (q (q (q (q (q (w 0xa162a184030852 0xa144cb8a6516b5 0xa1418288c68a87 0x265c4b68402918f) (w 0x115a5adc98b12e2 0x169422f88b913f6 0x21a446386150b32 0x149429080a70312)) (q (w 0x263c0f68285060a 0x220c4dd81031462 0x102421283b115b2 0x25c44cb82850866) (w 0x2d6c431891d1316 0x1092204c4030a86 0x10244c885258776 0x10262a189970806))) (q (q (w 0x147a292c5250805 0xee421245a5939a 0x150c4cb84030812 0x6040b9870a8813) (w 0x202c30884bb02ee 0x1124216826f13c6 0x293c23081010fc2 0x2aac3ec87dd0cbe)) (q (w 0x10fc06784410fca 0x108403c889b07e6 0xcac1828a310a42 0x22c41428403065a) (w 0x29c46341818812 0x2aac3ee865f0d0e 0x10941d8897b15ae 0xa14196832b063e)))) (q (q (q (w 0x100c29284091162 0x40e29d81030302 0xdb41bb8a0513b5 0x15c421283b91762) (w 0xcac19288b11762 0x40c1dc8409050a 0x28c400f80510806 0x40e03c8a92803f)) (q (w 0x6063ee878704d9 0x2cd2142ca65114d 0x27434d43779776 0x7c41444038cea) (w 0x14862cf87188813 0x1e543aa80ad0cad 0x14ee04688968a4b 0x150e32d80ad0eb1))) (q (q (w 0x1a9a30ac01f0d29 0x1d6234ac681013a 0x2ac345470b9546 0x29c32e480b8ec6) (w 0x1b7a24dc49b0d06 0x16445f746df85ca 0x20a623e89d28b23 0x1522431c3390851)) (q (w 0x7c5e445499762 0x220e00f89fc90d3 0x1e8a1eec01f07b9 0x1d6245cc7550a5a) (w 0x1d92463c7c50a5a 0x1c62473c8e71766 0x247600f85210c32 0x4f2405c80b0f99))))) (q (q (q (q (w 0x1aa45c4812d0436 0x246209ec01f0f9a 0x28432d49198436 0x262e0bf824292e3) (w 0x263e29785330ec9 0x1d6a4c8c3b7114d 0x217c3b2413d827a 0x204e00f881290bf)) (q (w 0x23524cbc22f1755 0x7b45db49bb82ee 0x1984070864e93b7 0x9fe2d3827e93fb) (w 0x26aa518c3bb0851 0x23433749ab803e 0xa3c07c845c9527 0x18fe00f863e9547))) (q (q (w 0x1b8259ac52d177d 0x49430946e1803e 0x2dae037859e96b7 0x186240ac01f1029) (w 0x7c1c04619803e 0x107e00f841e8703 0xf7a20dc01f0835 0x7c1ed43df803e)) (q (w 0x107600f841c87b7 0x105a20cc01f0831 0x7c1c24417803e 0xe1e00f8386870b) (w 0xf821c1c01f0705 0x7c43643e1803e 0xbde00f82f690db 0x20da4d4c01f1351)))) (q (q (q (w 0x7c4ac4837803e 0x168e00f85a292b3 0x149a417c01f105d 0x7c31e4527803e) (w 0x216e00f885a8c7b 0x26f2320c01f0c81 0x7c51049bd803e 0x18ee00f863a9443)) (q (w 0x291a4e8c01f13a1 0x7c0304a47803e 0x20ce00f883280c3 0x1bc22a8c01f0aa1) (w 0x7c41e46f1803e 0x2a0600f8a80907b 0x2752317c01f0c5d 0x7c57c49d5803e))) (q (q (w 0x234e00f88d295f3 0x28e2420c01f1081 0x7c1074a39803e 0x2e2600f8ba4841f) (w 0x15e25ccc01f1731 0x7c59e4579803e 0x48e00f8122967b 0x59a553c01f154d)) (q (w 0x7c1664167803e 0x19600f8064859b 0x230a4a4c01f1291 0x7c32248c3803e) (w 0x145600f85148c8b 0x2dfa4fcc01f13f1 0x7c5f04b7f803e 0x2eae00f8bbc974b)))))))) (q (q (q (q (q (q (q (w 0x15ba35dc01f0d75 0x7c047456f803e 0x15d600f8574811f 0x2702524c01f1491) (w 0x7c34b49c1803e 0x25600f80948d2f 0x19c237fc01f0dfd 0x7c0754671803e)) (q (w 0x7e00f81b281d7 0x22020d9c4a315c9 0xcac3c587e1163e 0x2da45998174963f) (w 0xcac58f842696d3 0x11ec384895a963f 0xcac58f83c900be 0x1e2c3f082e2963f))) (q (q (w 0x12c0b880609767 0x17845ddc14d176f 0x2734261851f038a 0x139c28389a50a16) (w 0x2c7c3d08523114e 0xf0c19e8667066e 0x2ecc3c587e1131a 0x2ece2e38384963f)) (q (w 0x2176291885d0705 0x2386416825111c1 0x2ef612b843f1319 0x2afa5dfc17300c1) (w 0x286650c82ff0006 0x1ef43d288ff0e45 0x12e40a485648f4b 0x5bc03048ff8976)))) (q (q (q (w 0xe9c1d585ae957f 0x2f860e482049793 0x304e04680790bb5 0x142a4e7c331139d) (w 0x10a2584c1fb1612 0xb6425c437586ea 0x1774308841d182b 0x11ec37b4c178626)) (q (w 0x107237bc50d0a16 0x61260dc30707ce 0x4240b44c1d8232 0x29de2518a76983f) (w 0xaaa610c4e713e5 0x1fea611ca0702ae 0x4442b24c25825a 0x307e60f8bc08acb))) (q (q (w 0x1ac613c08d0bb5 0x1a3c615c6b51853 0x105a616c0ab014a 0x14ac1cd885b110e) (w 0x30be03585da882f 0x1e82616cc2d0ecd 0xfec21342fb85f6 0x30ce115874c9863)) (q (w 0x199a61ac3fb0849 0x1ad41e580a110c6 0x1e2c3f083fb114e 0x30de3b38c2d0fa2) (w 0x2ff261cc4090b31 0x30b43e8878b0fc2 0x2846154c37986e 0x30ae3b38c370cce))))) (q (q (q (q (w 0x640b5812500c9 0x8fc0bb874d0bb6 0x2fea0b5c7670476 0x1c4c0bf87f507f6) (w 0x199c61687d102d6 0x1a3c04e86b5014e 0x147a0b5c7671856 0x90c25c8215092a)) (q (w 0x10240fb85990c22 0xdcc4bf85310ff2 0x10943fa830515b2 0x1f841fd8bfb084e) (w 0x1f444d98c330f16 0x1ad40538667185a 0x1d9c615868f013a 0x27435a808d02d6))) (q (q (w 0x5ae3b38c2b0d1e 0x274211fc22f0c89 0x259c4534645825a 0x454386826c92cf) (w 0x11e623c8457090a 0xf82386ca350eb1 0x1da2511c4db1446 0x8ac39a4c2b811e)) (q (w 0x30de07b845c985b 0x26aa54cc0d91531 0x18042464c3b869a 0x30f62168a168c03) (w 0x28d261fc43314f1 0x1c1424f4c418b86 0x310e46c83e08e0b 0x2e7a2dac2c10b6a)))) (q (q (q (w 0x260c622c8510a66 0x24c423e8bad0516 0x23745d8850d0a16 0x255c4714c4784aa) (w 0x954474832b12b6 0x256c47e88a691c7 0x2eb462248fd9762 0x11ec624c4a30a0e)) (q (w 0x86c3544c4b964a 0x90629185330482 0x40454eca9d1485 0xa2c4898c4503f6) (w 0x464625826d113a 0x9545d8893111fa 0x147a626c8e3188e 0x31344a6ca77129a))) (q (q (w 0x9b425084c50a02 0x24c447e81191896 0x238c62382551762 0x132423d8c00988f) (w 0x2ec44988c470996 0x1d6a600c25511c6 0x263e4c787cf0a62 0x15c421182810891)) (q (w 0x30044738bb1131e 0x226c4c7428184aa 0x2032600c26b04aa 0x1c62406c533117a) (w 0x1d843b187670af6 0x20343a8c75d0ea2 0x814039859b00c2 0x224c62281df0a46)))))) (q (q (q (q (q (w 0x311453b815300f6 0x23f427684ab038a 0x139c28589a504aa 0xa0460088e31842) (w 0x1f442bd872480e7 0x1f1c3ba87cb0f9a 0x15ec29987508af7 0x5cc3a8c0610b37)) (q (w 0xa2c44981fb0202 0x128c25f84bd188a 0x12ac291836d0a3e 0x141c12a88fd09da) (w 0x139c28581df134a 0xdb660088e31842 0x164e21685930c6d 0x1d843b187670e32))) (q (q (w 0x1f442c987248eeb 0x1dd429987cb0f9a 0x77c283845f1126 0xe3c137807b0a16) (w 0x139c610807306da 0xa0460088e311fa 0x9bc424407384aa 0x29dc0cc42818896)) (q (w 0x33c0698c448b27 0x25340cc477581aa 0x13fc23e807b0206 0x128444e84c9098a) (w 0x263c1d98a751262 0x40e03983b90eea 0x20363bb85330ea5 0x40e03983b90206)))) (q (q (q (w 0x255c49789690dd1 0x239c19583b1076e 0x1ce039810311d2 0x40e3a7852d0e69) (w 0x21263b3852d0ff1 0x2276473888111d1 0x602471cc0f1499 0x24c2459c8b30a62)) (q (w 0x4da4a6c4c30afa 0x2532600c14b181e 0x25361958775101a 0x46428784e71165) (w 0x67c192831f162e 0x30044a6898f0336 0x52e44e82f30296 0x19620cdc8b3131d))) (q (q (w 0x142c0e289a5029a 0x139c1f98a2f0a3e 0xc9418f819b04d6 0xf72287c2f3131e) (w 0x1aa41a6821b0b22 0x162a2c8c5330fa2 0x177438c841903fe 0xf742c785cd0352)) (q (w 0x1d9c21680a3069a 0x194c3b187610d3a 0x224c5af85910eb6 0x2d2a2c5c3e3024a) (w 0x162a2c7c1370006 0xfb419383051496 0x24c4610889500e6 0x52c5a1832b101a))))) (q (q (q (q (w 0x1d822c5c89d0a1e 0x147a32cc7cb0a66 0x163c0a6c4a3029a 0x24c42738c210b16) (w 0x143c1958b43101a 0x143e0a5889d00e6 0x132460784a11499 0x1fd429887668b17)) (q (w 0x1d5c1a687589167 0x1ec41a687c0929b 0x238a4a6c94d0a62 0x162c4c7842307ee) (w 0x259a0a5c14b0a1e 0xcac3ba450f925e 0x14cc3b1458b92ae 0x36455f48e38f9a))) (q (q (w 0x20ec5f7844d025a 0x10042eb85d30a8e 0x1d9c34e834d085a 0x902200c5230eb6) (w 0x4b445e8bef10ee 0x1aa4050817100c2 0x2bdc20085330cba 0x142c0ef81c5188a)) (q (w 0x131c22f847d1126 0x1cc1f6814b0a46 0x2a7c6108659112a 0x2034190826d09ce) (w 0x238c44e858b064e 0x139c4e682150656 0x162c193832104da 0x906195889d101a)))) (q (q (q (w 0xf8c525812d0b21 0x139c4e6851f1126 0xc9c406832104da 0x164619588e30b16) (w 0x17341ce85dd0831 0xd3405183dd0cee 0x1d6c3b3869d03fe 0x1842c8859b0ca6)) (q (w 0x224c1f18a4b02e2 0x142c0ef89cd0a3e 0x13b42918a9f0482 0xfb418284ab0296) (w 0x3084273889500e6 0x162c193832104da 0x52e44e832b101a 0x90623e81190995))) (q (q (w 0x132c250847b143d 0x311220cc4c90556 0x147a2c8ca77038a 0x11c425f85011432) (w 0x13122e6c41908f6 0x1cc2c885cd1892 0x174e44e814b0482 0x229c592847b0e11)) (q (w 0x24bc2c585d312b6 0x1f422e9c89d0296 0x123c1af842d0a66 0x224c471812d0cb2) (w 0x175e25f850c86bf 0x7940f084e30c3d 0x14cc36c87d10e4a 0x10b44a889728c3f))))))) (q (q (q (q (q (q (w 0x4b430f87670e32 0x6340308ba30b36 0x13742748c450276 0x238c32c850b1126) (w 0xb7c21183ed112a 0xaec50d82c90596 0x281c26282ff08fa 0x10642e985d7164a)) (q (w 0x1cc29184ab0296 0x263a0a5c89d09da 0xfc216fc14b0852 0x97c44d43f190f2) (w 0xc9418f819b04d6 0x52c4c782f305be 0x224c4ce87508297 0x1d9a16fc1df0a46))) (q (q (w 0x263a2e9c7d10a66 0x1d8a2ebc8e70792 0x214230fc7f30a5a 0x16423a8cb650a5a) (w 0x52a120c8e90482 0x272c4744877964e 0x1bd4296889690f3 0x25462388b52913b)) (q (w 0x584392853310f9 0x7ec4498b851552 0x77c22384ed0956 0x128c0ad851e90fb) (w 0x17242c1887d188a 0x11e422b828d01b2 0x254413784330ba6 0xfb41c8847116ae)))) (q (q (q (w 0xc84402889500e6 0x20342c5893106e6 0x79c39244798296 0x1845d1859b0b93) (w 0x1004299868302e2 0x224c263845f0a0a 0x147c57b821502a6 0x34406584a3029a)) (q (w 0x13b425588770a46 0x225403983ed101a 0x1964471814b06e6 0x3fc2e4857a90fb) (w 0x14cc341817100c2 0x894449858f0802 0x311428f82150382 0x117c23e84bd0986))) (q (q (w 0x13b425585230a12 0x70632c88e307da 0x7146228119174d 0x7f40fd8c44844b) (w 0x163c0b880610b36 0x89428f84c11126 0x21f40e081df0a0a 0x225427684ab0a46)) (q (w 0xdcc19083cf100a 0xbfc23c880d1262 0x1cc0a5858b1396 0xc7c0cd440190f2) (w 0x15ee4c782f30337 0x14c43af875304d9 0x15ec17f458f8302 0x1004473898f0786))))) (q (q (q (q (w 0xb8a200c8770296 0x15ee1e1858f04d2 0x22fc1298961131d 0x21dc0a584010ebe) (w 0x11f42c9851e8b93 0x128420c84c509fe 0x164e0a580730642 0xb2443cc0031771)) (q (w 0x22fc03985c90b26 0x21dc0a584010ebe 0xcac50e495182c2 0x23a4473896195c6) (w 0x21dc039895112cf 0x25463af840104a6 0xe44180826f11b5 0x286645988db869a))) (q (q (w 0xaec19588db163d 0x10043ac80730eae 0x174a50ec5c90296 0x1d5c15d88db91b6) (w 0x52c200875900e6 0x29f40044a1d943a 0x25144c988751482 0xc8416480030072)) (q (w 0x18420085c9143a 0x259c291875f12a2 0x94c43b80730ebe 0x1f944b045c98802) (w 0x21dc03988e911ce 0x1724296840104a6 0x249c5b48300928b 0x10642c984c50a0a)))) (q (q (q (w 0x21dc45f80731436 0x25140a5897f05c2 0x1f02170c40104a6 0x1cc17087b11432) (w 0x172429884010576 0x17242988aad0296 0x66e195819a85c3 0x52c17983c305c2)) (q (w 0x892170c94510ee 0x125428f81c10a0a 0x10b462085ff091a 0xdcc1e385d310fa) (w 0x251415d839109d6 0x225403983ed131e 0x52c20088bf0cb2 0x14cc3ba87cd10ee))) (q (q (w 0x225446d82e10b92 0x52c03982e107da 0x13ba039c4010576 0x263c23c8a070942) (w 0x1ce039840111d2 0x10040e0c26709dd 0x1d6429887c0844b 0xf1e213807285c3)) (q (w 0x1cc43b82f30335 0x255c2c7419b844a 0x66c1e388bf07ee 0x21dc2008073044a) (w 0x14c43d840738296 0xcb44c7414b8eae 0x1d5a0cdc073065e 0x175c2bd422591ca)))))) (q (q (q (q (q (w 0x263c473819b125e 0x144c07288a6878f 0x263c1e384231762 0x3960cd892f11ce) (w 0x166a1e3cbd1114d 0x281c28581fb03be 0x23a44498c4509da 0x6540c98061078e)) (q (w 0x144c26484c5023a 0x24bc03985230a2e 0x3942c584ab0336 0x142c120851e878f) (w 0x13240ca8c45175a 0xf1c21188e90b3a 0x90607280730336 0x17340e3836d06f5))) (q (q (w 0x311413685070a16 0x128c25085190a22 0x23a42ce8c4b0482 0x24bc03983c70846) (w 0x906072858b0336 0x29f4536894106bd 0x64c25f85c500c2 0x9bc1f68419051a)) (q (w 0x1284622830114ea 0x24bc29184950946 0xe442c584330336 0x16742e988950482) (w 0xd7e072807311d2 0xc0453a8bdb0041 0x17bc140436d925e 0xdb413388270bfe)))) (q (q (q (w 0x1964030842d025a 0x1314503819308be 0x238c2e9835f0992 0x1cc29188e91126) (w 0x3942c5819b125e 0x3940398bfb0482 0x162c1208b2717e2 0x1e52039c19b01ca)) (q (w 0x39603987550a66 0x284c24a8a3d0b89 0x66e21682770816 0x9342d4830b0cb9) (w 0x26b41f083610826 0x127c03086090326 0x2b1c309812b025a 0x17b42dd85d50bfa))) (q (q (w 0x12ac291844b0be6 0x10b407282c1131e 0xd4c1f042418876 0x4ac24f86070a6a) (w 0x17f430980b30262 0xb042f985ed0baa 0xd4c0d68a228503 0x4c409587048617)) (q (w 0x2fbc55089ac86bf 0x180c2a385d5078f 0xc2c1af86130c0a 0x9e414088030582) (w 0x263c25582410496 0x1d72140c42d01ca 0xf1a1afc7c70a66 0xd241f041318262))))) (q (q (q (q (w 0x4c4185853d0b5e 0x1134225801304e6 0x17bc2ea88011006 0x18142ff86030a8e) (w 0x117c27f8281091a 0xb2c25084c9098a 0x10b40cd83ed14ea 0x20343ba898f0722)) (q (w 0x394160835f11d2 0x196447188950ba6 0x29d461f41319126 0x4c42388a070942) (w 0x1dd44c788e900e6 0x14cc32e4131901a 0x394039804b0c36 0x147c27f88728503))) (q (q (w 0x9dc41686588617 0x174c1a688c104de 0xecc1f683050722 0x172c44a82c111d2) (w 0x20343ba813111c6 0xd2621980e5131e 0x634622435f8502 0x11c457280ef15d2)) (q (w 0x31121e3c98f11d2 0x130c0c6819115d2 0x5ca200c98f11d2 0x494209c6131516) (w 0x238c216889502e2 0x196420084c708be 0xb9c2e98433078e 0xd7c0308349067e)))) (q (q (q (w 0x3940988805055a 0x148c4c78775101a 0x10b4209413180e6 0x1e0c4bf861e867f) (w 0x25fc45c43498262 0xd7e09880730ed6 0x212219fc561067d 0x1e044bf4413963e)) (q (w 0x4c43b0852d0fda 0x1dcc4bf88c688f3 0xd7c1a48413067e 0x13ae09883311686) (w 0x1466003800b1139 0x1ccc29ec1a910b9 0x14f22b0c52d028a 0x2d1c2b087190a42))) (q (q (w 0xd34460826f08ba 0x14644bd834f004a 0x11c446381030582 0x10cc1a4841308f2) (w 0x131c22f835f09d6 0xcc418283911686 0x9dc23c44eb8262 0xd341608a791182)) (q (w 0x9446384130866 0x1d4406a897b0692 0xe4403988b90a32 0x14f60988331060a) (w 0x1f5c160834d1689 0x2e044708b7d14c6 0xf0c5748025177a 0x64429e8b1f0772))))))))) (q (q (q (q (q (q (q (q (w 0x1cc27584c3031a 0x4c421083050722 0x102c426847889d7 0x1dbc003800b0dae) (w 0xe4458f83b912fe 0xd241af84bd092a 0x4c419884eb0886 0x14640398c3e8a7b)) (q (w 0x14f428c897b097a 0x4c419884eb0886 0x104c20582248ac3 0x25ec463856108f2) (w 0xd7c1a4853d0a32 0xe442758443092a 0x186a275c1310662 0xcf403983c3166a))) (q (q (w 0x4c429184eb00c2 0x1586238884c8a7b 0x2634003800b170d 0x13ac030833d06be) (w 0x15ee09883310a46 0x33c06981991685 0x66429e857a8333 0x666098833d09d6)) (q (w 0x13ae0cc89ff0261 0x29e2290c1450a41 0x14f6136897b0566 0x1cc29e83f7084d) (w 0x255c28c84eb0262 0x66c112453d8332 0x1ba413083b708f2 0x187c21988c70a7a)))) (q (q (q (w 0x13ac0cc839112ae 0x1cc45c81310826 0x34c3a842258a32 0x1c6223cc0d5019e) (w 0x24d2275c7330a5a 0x1dbc2b087730336 0xd7c4bf8349000e 0xee420981990722)) (q (w 0xb8a0cdc131044a 0x8944ab819b04ba 0x1fa20ccc1990262 0x310c2e0419b8a62) (w 0x22cc1a683910706 0x239c1dc814b0582 0x1d82098c1990262 0x2b64213419b8336))) (q (q (w 0x66409882e0844b 0x1d54298879e8263 0x14c43f7434980e6 0xd7e0cc83490262) (w 0x6641a481310ec5 0x144c283413186be 0xfcc22482a90333 0x1d7c4c78131114e)) (q (w 0x4c421288e70ea6 0x10b450842a9931e 0x18d21afc34d0c6a 0xc440cd87630b6a) (w 0x22cc1a687650ca6 0xaa63ac82a90296 0x4c445384770331 0x1d4c3af898f11ce))))) (q (q (q (q (w 0x263c09882a9084a 0x4c4212898e8553 0x14f64318a888827 0x263c3af87530552) (w 0x2b1c3f742a98262 0x66c23b8b528af7 0x229c473826f04ee 0xaa429887dd0f0e)) (q (w 0x162e0a5898f0826 0x52c459894d070d 0x162c2bd85b70b86 0x15ee154853105c2) (w 0x22cc3f782c10215 0x104c0a582e107c6 0x9a170c2a90a62 0xae422c811f002a))) (q (q (w 0x9dc0cd84770a1a 0xc1443f82e104de 0x239c098853d0af6 0x1e1c4c78413114e) (w 0x52c15485310fba 0x5453282e2802b 0x1e1c3ee8413114e 0x239c4c782a90a62)) (q (w 0x9e0ef8b18802b 0x141a08fc2550edd 0x18e20a5c9f31616 0x2b9c1498471078e) (w 0x139c2888513077e 0xe3c0398bb10296 0x27244d6419b8262 0x16042dc85d5158e)))) (q (q (q (w 0x187c29086370afe 0x66c47484eb0206 0xe3c037826f00f6 0x4c408f80250866) (w 0x40e1a68343002a 0x52a0cdc88d1511 0x4c412a80730a26 0xae658f85d28553)) (q (w 0x40e00a81031092 0x147c2618bbb14c5 0x273428389a5038e 0x2b9c21184e706f6) (w 0x662170c8dd1762 0x196c17088a708f6 0x4c42918bb10a7a 0x541a18103118e))) (q (q (w 0x182170c1030ee6 0xdee622818d0502 0x40e08182e11129 0xa02170c4e706b1) (w 0x18428384e70b96 0x209426284c70802 0x23a400a81310a46 0x166a1e3c80d0eea)) (q (w 0x18d403083ed00f6 0x164418284c3067e 0x139c37b851f03be 0x238c2da835904ce) (w 0x12ac09885231126 0x13b440687750206 0x196423e845f112a 0x174c00a83c708e2)))))) (q (q (q (q (q (w 0xf8219fc82511d2 0x123430183c78baa 0x11c432c85d3085a 0x238c16088e9002a) (w 0x10b44c2894e8827 0x4c42e984598582 0xa1c0d744eb91d2 0x1964610845504da)) (q (w 0x238c209843309d6 0x4c419f84950942 0x1dd44748103002a 0x27ca19fc895101a) (w 0x4641bd44138a22 0x27cc27484710a1a 0x281c2e5852315ca 0x23a4610880d0826))) (q (q (w 0xdee3ba80150262 0x112c1208a0b0bd9 0x18d413b8a1705a6 0x117c58585b507da) (w 0x1cc26284c91126 0xb0440681030262 0x1964471842d112a 0x23a419f82b906f6)) (q (w 0x18d41f64241802a 0x4c40398b0b0b6a 0xa022bdc659101a 0x3114273806108da) (w 0x131c57485070802 0x5409885230af6 0x904182880d11d2 0xdec47188950206)))) (q (q (q (w 0xb7c2864241867e 0x20a447484ed0262 0x12ac098824108fa 0x90600a88e906f6) (w 0xfb426e89631879 0x9041f182a9137a 0x4c447182c1085a 0xdec32c88950206)) (q (w 0x54474833f0572 0x9dc0a583ec8483 0x13742ff85ef0896 0x13ac4a7848d08be) (w 0x125447182c1085a 0xae41bd86590482 0x23a44068895067e 0x40c00a813100e6))) (q (q (w 0x10b430083da8483 0x1e0c3b989350582 0x108c1f188a7000e 0x1254221847b097a) (w 0xaa616083c68503 0x108c33084c1176d 0x494384841317f6 0x116415486030922)) (q (w 0xa0424a85230582 0x40c1208b1f0826 0x2b9a154c131002a 0x104c08182810e12) (w 0x542218773163e 0x15f415482410262 0x90458f84130502 0xaa609880150206))))) (q (q (q (q (w 0x110c15487831729 0x90458f84130502 0xa0609880150206 0x47c3b9835f0f05) (w 0x13742228ae70f02 0x2c7c21183050a0e 0x5412085130afa 0xaa609885070262)) (q (w 0xae650384451319 0x15f415489f3109a 0xa0412080150262 0x112c50a83e08503) (w 0x1e0c3b9842d0582 0x66c3c0811f04ee 0xa04238844108be 0x540818241163e))) (q (q (w 0x11e40cd41038262 0x4c412081030a32 0x21344f74015802a 0x906005800c8207) (w 0x11b2140c43313c9 0xaa62518af709ce 0xae64f98c210571 0x1e64072819b0691)) (q (w 0x1cc09880150ed6 0x10cc175879c802b 0x243c2cc88230e76 0x5dc0c68701045e) (w 0xae457286570a4a 0x1d545c084a308da 0x11c44268c21002a 0x77c4f984e90502)))) (q (q (q (w 0x121445b40738f6a 0x2ad400480050942 0x1cc4988c23140e 0x2134140844509d2) (w 0x1ce4f98c2108e2 0x141a072c40914bd 0x1232098c4c50a22 0x17bc2fe844b146e)) (q (w 0x5bc567863f0c7a 0x1f5c05c85e1085a 0x2dc4004800516fa 0x5424a84a3097e) (w 0x4c423e845f12ae 0xb7e44d8b9e82df 0x7fc1248b7b0156 0x38428d864b03be))) (q (q (w 0x18fc2cc85ef089a 0x544eb8acf0812 0x1784216885108be 0x17bc430844a85d7) (w 0x5457f8ad30c7e 0x17dc2f0842d08be 0x255c23e8009000a 0xb7e05682de867f)) (q (w 0x77c16f8ac301c9 0xbac0c9800d067e 0x1442887d70bee 0x255c25580150012) (w 0x13240bb813108fa 0x1cc20b7c98302de 0x113c22580e1085a 0x1cac57c868885d7))))))) (q (q (q (q (q (q (w 0x1cb219fc7cb0ec2 0xbae22780e105d6 0xf720b7c92502dd 0x26c41804349869a) (w 0x12fc0e385170832 0x255c23d84a104da 0x4c40b784e90a16 0x9bc2f782ea86bf)) (q (w 0x28e4180863f067e 0xd7c2648177153a 0x173447e828b0202 0x1b4423e845f002a) (w 0x142c0e281fb1122 0x4c6098816f09d2 0x4c20b7c34d070d 0x1aa2098c92f00e6))) (q (q (w 0x543ad87410caa 0x1692175c8830517 0xc9c4988a4b09ce 0xd7e2228c04867f) (w 0x220a1bdcc390489 0x2e7c5698a4b1742 0x1821e3c01501ae 0xb7c2ba43dd862e)) (q (w 0x540028851001a 0xb7e0378878800b 0x1ac16f80c70009 0x77c45881c5040a) (w 0x11416f8204800b 0x126c3ad404581a2 0x1141e382011506 0xcfc1f182eb07c6)))) (q (q (q (w 0x130c0ef80050b4a 0x2734283850b134a 0x22c4204835f0b32 0xcbc182801502c2) (w 0x2ec419083270656 0xc16e40059122 0x130c0b98a671666 0xf74458835f0a0e)) (q (w 0xb241184005800a 0x1419080770466 0x1e42002c0730262 0x2462022c34d00f6) (w 0x27439d822b10d2 0x7fc57b867d0d46 0x141c285847b03be 0x29fc5c084a30ed6))) (q (q (w 0x244431f41319052 0x114540420589ae 0x1e743c9822b085a 0x4c426e87a10e76) (w 0x143cd8755002a 0x52c3c8404580e6 0x136c4b984dd0686 0x10b431f891109ae)) (q (w 0x1e743c987a10352 0x8b43cd876b0e76 0x14022871f0eaa 0x1842002c01500e6) (w 0x19f2039c4bb0812 0xa9422a413183ee 0x242427a414b93de 0xe1a118c64101ca))))) (q (q (q (q (w 0x5fc07242338b8e 0xbae2d9863c85bf 0x1902190c32f0991 0x245c5ef43278a82) (w 0x166442b433f880e 0xfb623a84ca878f 0x10062838be10a19 0x1072209c9410c81)) (q (w 0xe7c4534459863a 0x14c416f439f97fa 0x11d6186841e88db 0xb0430984d307c1) (w 0xfcc2398abc88f3 0x43c5164473914e 0x130625f8170897b 0x216a0e8c1d11799))) (q (q (w 0x117c40e44d38b76 0x13ae26484c502ee 0xc9a27ac1ed105d 0x16438c43278582) (w 0x144647c89c080b3 0x14661a682c107c1 0x146e391871f0e5a 0x1d82291c22b0e2d)) (q (w 0xe642d7452593c6 0x134c31a45418726 0x166431689b68af7 0x107c4658a348afb) (w 0x86c032457f873a 0x162e0c488128b03 0x86c2c7c0151025 0x2ecc42d45918142)))) (q (q (q (w 0x22fa2cdc2770b27 0xbfc180859d854e 0x104e20984928b67 0x16d63a781e90e69) (w 0x16de06584a31205 0x5a22e0c1a913a1 0x151431b45c982fe 0x21a43a645cd870a)) (q (w 0x175e48884d68ba7 0x1e42102c42d0409 0x1e843ce879b11d6 0x24043e545ed8f26) (w 0x245c4d982ec8be7 0x5be13b816e85db 0x17fe2b888430df1 0x1efa300c70d0ead))) (q (q (w 0x180e3e1805d80ba 0x216c302c22f1859 0x2ea43e74613802a 0x18e65d986128c3f) (w 0x136626c834d0c05 0x220a301cba50f25 0xf0c456464b87d2 0x1ba60bb80e48cb3)) (q (w 0x1bde001803b00a5 0x1c0648281ff1635 0x1f443db8c3b0f4d 0x1c26497876a8e0b) (w 0x1e1a386c13b0cc9 0x26341e947518ac2 0x1ed41558373120e 0x30b21b9cb4316ae)))))) (q (q (q (q (q (w 0xe741c2422d845a 0x1dbe58b847e87a7 0x2ee23bac97f0a19 0x2d843c8c03511de) (w 0x2194458807700f6 0x1e9e115873b1122 0x9b43d8c84b0605 0x200e01a815e9003)) (q (w 0x226c2138b27114d 0x1c24406c32b12ae 0x23ac3ac481d8656 0x1d8c3b087570ece) (w 0x1d841028766904b 0x106a102c0150ec6 0xec456b48278736 0x21266088b78905b))) (q (q (w 0x21d2298c531132d 0x8d4429484b826a 0x11662978458846b 0x229223ac52f08e9) (w 0x14ac047485384aa 0x14ae2978c16811f 0x195215cc5610571 0x8bc2e446558456)) (q (w 0x172606586f6845f 0xa4a37bc95712e9 0x954585429384aa 0x2186115894890bb) (w 0x1e9a432cc2d1491 0x21340a548759342 0x213600a8c2a8297 0x12f22c8c22b0b21)))) (q (q (q (w 0x25ac3d344bd8872 0x3ae29480ea90ef 0xd42185c4a10615 0x30b41024351849a) (w 0x19c62998670840b 0x247209ec13d0f6d 0x504612487d802a 0x13ae29684ea9123)) (q (w 0x91a00fc0a5003d 0x13b4047452d802a 0x224e2948b7e811f 0x1e42432c01510c9) (w 0x7ec2ac47918006 0x14be29786fe8ab3 0x21f212ec25d15c5 0x14cc00f46ff985a))) (q (q (w 0xc4b48852803f 0x2ed2429c0fd1236 0x1364479487d811a 0x1d0226cc2eb0c3a) (w 0x7dc3a748959816 0x6422e489d8cea 0x474535428f851e 0x29d44e948a594b6)) (q (w 0x16d62da8716915b 0x1cbc3b281e90fed 0x1e8c5388bfe9167 0x22e63cd879f0cfa) (w 0xe02233c4670979 0x7cc124438184ee 0x16b42d780c30ba2 0x2a441944bd875e))))) (q (q (q (q (w 0xdc440287108153 0x1d6c050865c8e23 0x1d52252c4a50d52 0x1d2a45fc765061a) (w 0x257440948c7861a 0x25e14f80969197 0xfec61a899912ed 0x236e5998300853f)) (q (w 0x147a31dc34d0c75 0x130c23f415d82ba 0x277c25442af855e 0x47c0ef85ce8953) (w 0x29fc326871d0e72 0x2c3b980d70bb6 0x173e1f188a7000e 0x67c06b82ed0451))) (q (q (w 0x1104280851f038a 0x2b640cf42ed823a 0x108c08e844101ae 0x173c176864d0cb2) (w 0x11dc238811d0882 0x1cb449987f281af 0x2cc43f942ed8ec6 0x119423186f30f1a)) (q (w 0x12ec25c843908c2 0x1e3611587388b9f 0xc14039c01500e5 0x604136878d0852) (w 0x34c0bb82b908ee 0x117c21283f707e6 0xabc214478d82ae 0x1eca157c0cb0f1a)))) (q (q (q (w 0xabc0cc478d8892 0x3943ac42af884a 0x95414248e3802a 0xa16212842901a6) (w 0x278a472c21b0d61 0x23a613b88e7885a 0x23ce3a9875f114d 0xfec35686a1114d)) (q (w 0x1a8c10d875491f3 0x2406096879c91fb 0x144600a86150a21 0x1d6230ac12d00c9) (w 0x182481c68103ce 0x14c44594907962e 0x1232459c015048a 0x1d8c16086411282))) (q (q (w 0x112a48cc0150eb2 0x7dc34e491d97da 0x19a41cf87d2924b 0x27405080a50d22) (w 0x6ea493c7e50f1e 0x26a44198b3707d2 0x2496492866a8377 0x24c608881090899)) (q (w 0xb9e57282e70555 0x19da499c9d51699 0x24d63358683014a 0x24ce49980ab07ad) (w 0x1d6c4a2c09d0d51 0x1d1a499c9351266 0x1cb24a4c749085a 0xe6c419494d95a2)))))))) (q (q (q (q (q (q (q (w 0x25461cd89f8929f 0x109a4abc12d0469 0x1ac1b44961922e 0x44c5c243699466) (w 0x1ff2089c94b15ca 0x2a24b1c32d0656 0x7dc44940a9861e 0x1f7c1a287a892cf)) (q (w 0xd1621e84370f72 0x39226cc4d90c79 0x171c1c147a992ba 0x25ae0c4859092bb) (w 0x92412281771155 0x194c4ac87649157 0xc2ca49738eb6 0x25d605588488b2b))) (q (q (w 0x5fc30282311711 0x115c0908b4e8463 0x25de03b85e68243 0x260e33181890ec5) (w 0x26165758ab51295 0x20061448aab1001 0x254a418c8310f95 0x3dc61b89538036)) (q (w 0x30dc03d8952931f 0x264e3d382f301ee 0x1e9c179895308b9 0x264e219899292a7) (w 0xfc2085c2770215 0xf8425d8361053a 0x17544848ac7135a 0xb0442d86410b76)))) (q (q (q (w 0x26b43208909182a 0x2c421f8c85b0baa 0x2b6414f83f5007e 0xa7e1fd84271366) (w 0xa7c333818907e1 0x1e2c3f087df0f12 0x1fd420680910f86 0x109c1828767002a)) (q (w 0x20d43fc43f187f6 0x6243338043073e 0xfc410a8247048a 0x5ac3fa878b0fc2) (w 0x5429385a10ece 0xfd6619852687e3 0x1fe22d9c5b30851 0x119a41ac68f0e1e))) (q (q (w 0x50c1b582a1060e 0x20bc35d8833037e 0x1bbc1bd8b9b01ca 0x103400a8c330f12) (w 0xeb43b381f70156 0xc2441941bf8d1e 0x27dc29f85ad1792 0xdec0bc817b042e)) (q (w 0xa860f380ab15f2 0x4b432089410421 0xcbc19084950fe2 0x1c4c0f382df0fea) (w 0x84600a8c330ece 0x1e84108817715f1 0xf941f3874d0542 0x1c4c3ef87890dde))))) (q (q (q (q (w 0x543b380ab1866 0x3840da81d28423 0xaac2d787eb0a7e 0xc1c0bb817902f6) (w 0xe9c1d5888f060a 0x220c57c837b0ff2 0x1bbc0df89a90c7e 0xb7c3fa87df0f12)) (q (w 0x2ac619871303ce 0xa8600a87670d1e 0x26a43fc83910009 0xb7c3fa840d1736) (w 0x2ac619871303ce 0x84415080150ece 0x309a108c68f0f86 0x26a41f486b500ee))) (q (q (w 0x1d9c05580151866 0x8643a642a18f86 0x166429584bd08cf 0xb7c11f840903de) (w 0x1f7c3c486ef02fe 0x2ac00a87131866 0xeb41d583a70ece 0x265c02287f4932f)) (q (w 0xe4458783ad0ff2 0x1a3c20682f30542 0x1692022c2110e62 0x20cc27383e30722) (w 0x2f1c18285cb1106 0x29642f08177042a 0x77c0fd81fd0492 0x1d9c055878b0fc2)))) (q (q (q (w 0x5461984090b32 0x17840d98ba28543 0x12ac0df87f90542 0x84439880450f42) (w 0x58c59f41b38d1e 0x17d419387b308de 0xc2c2ae8495115a 0xf9418487eb099a)) (q (w 0x20cc4e185cb07c6 0x10cc3f884e71352 0x11f441485090722 0x1e2c3f087df0f12) (w 0x221c60d863f0bde 0x12ac00a8c3310b6 0x1c4c0bd81770ff2 0x19c111430b8ece))) (q (q (w 0xe444d487f107d2 0x6cc0d88a7f09c6 0x1f7c37782150616 0x1fe415086411282) (w 0x221c60d84ab037e 0x540558c3310b6 0x84439880450f42 0x5e40bb868f0f86)) (q (w 0x6ce3b3871302f6 0x26a441983e514a5 0x7bc4fb853f1792 0x5e40bd81b3048a) (w 0x16643ef87890dde 0x216c4438c1b0812 0x1a3c0558c330e26 0x1143d087c30ece)))))) (q (q (q (q (q (w 0x119c3b341b3802a 0xf9418485ae837f 0x306c5e489a91066 0x204a108c85b110e) (w 0x1d9c3898179037e 0x9220dfc0151866 0x1bbc29f81ef0366 0x1f7c10884090b32)) (q (w 0x5461981bf0f12 0x2ac02287a10f86 0x3920d9c7670d1e 0x265a150c17b03e6) (w 0x6cc3fa852f161e 0x30cc02287a10542 0x2ac20680150e26 0x13a022c7670d1e))) (q (q (w 0x20cc0428bc905b6 0x13e42d854f1106 0x16b44d483e50f85 0x13c18a831b1792) (w 0x7bc0df853f0186 0x1f7c3c486ef0aea 0x5f405580151866 0x1a3c38987670cce)) (q (w 0x16841fa404f808a 0x7cc0558667121e 0x1c4c3478045009e 0x2202022c0150ece) (w 0x2bd41808bfb0b3a 0xdd4213404f867a 0x28ac02188f6810b 0x1f843a6812d17de)))) (q (q (q (w 0x541fa85470f16 0x1c4c3f881f70ff2 0x1d9c34780450fa2 0x2fec1f189ac8367) (w 0x243c16f86670fea 0x1d9c0b582f30366 0x216c2ea83f50b42 0x30cc00a87130fe2)) (q (w 0x1fd20d9c0450fa2 0x243c16f8667009e 0x1f440b58c330fc2 0xfd42d08767008a) (w 0x1c52027c713002a 0x7dc3fc878b0fc2 0x1f0c0d987a1009e 0x1d9c34780450fa2))) (q (q (w 0x24343a640459852 0x543f883f50a8e 0x11447b404f8e26 0x1552022c04f0ece) (w 0x13e3ef86ef046e 0x2c3c00d82dd0d2d 0x1ecc61787c30bb6 0x1f840468c130086)) (q (w 0x1e2c5ac401b8f16 0x79c398808d008a 0x199c0c482490d1e 0x5ac61984090b32) (w 0x6fe12387668367 0x7dc39880710d1d 0x43c1b3407183d2 0x20640a182170a72))))) (q (q (q (q (w 0x1bbc31f86e106f6 0x1d9c00a8c330fbe 0x5dc0df41ef8c46 0x91e10081cc837f) (w 0x11a0dfcc33037d 0x1a3c03181cd0a3a 0x1cc453e87f903ee 0x91a023c1df0342)) (q (w 0x1fe434784e900c6 0x11a123c1e903ce 0x91c0c984bf0942 0x1d9c0c8818d0bc2) (w 0x22a023c1a1008a 0x2dbc03181cd09d2 0x292c28f4063808a 0x7dc3fc84e908f6))) (q (q (w 0x1e2c3f080630d1e 0x18e123873103be 0x7dc045cc290d1d 0x18c53e81cd8ff2) (w 0x3941238731008e 0x6443b385e111ee 0x8540228177031a 0x18a023c1a11866)) (q (w 0x30d43e84063819a 0x14fc27f80050422 0x1a3c0fb81f30ff2 0x1f7c3c486ef1852) (w 0x18d43d941f39866 0xb8400287eb10ba 0x1fe4238835f09fe 0x13743e181f309f2)))) (q (q (q (w 0x292c18287f10a3e 0x131c23584c908be 0x216c2dd878b0fc2 0x7ce619863f1032) (w 0x1140b8896f026d 0x86447b81f30946 0x19410a81b5008e 0x111c218404793a2)) (q (w 0x5cc2478b3b0202 0x1fc402284950946 0x54023876683e7 0x1f444a887b2808f) (w 0x7dc347839f00ea 0x2dbc2ac87eb0ff2 0x6840ef82470e62 0x85447b89d101ca))) (q (q (w 0x1e240cf85e11256 0x30cc3c587e10fbe 0x5dc02387f5008a 0x1fe2123c767002a) (w 0x21b425d8391130e 0x18442ee831d12b2 0x30cc3b380e503be 0xc7c4b042db802a)) (q (w 0xfc44bf83c90f42 0xfec212851f108e 0x24ac47b82db0fa2 0x1e2c3f087f10ba6) (w 0x5dc02387f51866 0x54c0688767002a 0x1140c5866702ae 0x79c0454157848e))))))) (q (q (q (w 0x23dc07281850e62 0x1d9c0ab81191256 0x5dc0228c33002a 0x6245b184ba82af) (w 0xc1419685ff0cce 0x23dc3088c31048f 0x1f843b380650812 0x11c3fa8c330f16)) (q (w 0x1e241d689f885b7 0x199a16fcc330fbe 0x170c3e889590036 0x30cc20485dd0c7e) (w 0x12f416687c285c3 0xb8458783a70756 0x1f443ef87890dde 0x10242cc876711ee))) (q (q (w 0x1fe404087f51866 0x1fd43f587d105be 0x86410b88f70116 0x1d9c16d804700ca) (w 0x5c40224081802a 0x308c238814a859b 0xb7e052864a85b7 0xb86181803905b9)) (w 0x9bc22386f90891 0xc261608ac71442 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(2,136905372663886),(4,1026919682631073931),(6,79174099320848),(10,129),(11,936858134101762188),(13,12618694469178923032690),(14,1035941725963935914),(15,2292159902540304564310505339240477),(16,1035947225669755014),(17,1049465171377447046),(18,1753174),(19,1121514518809747513),(24,247610677356250354299502420008),(33,9187505493130475708561),(34,1425522),(35,1085430186318839840),(36,7674764354758795935880),(39,62476312249936261502646811296235159601),(40,14362787926),(41,6494010602255776055430),(44,111230030769542853118722102),(46,13651113095330674720818),(47,1121528814205796553),(48,11677450286),(49,40047780598623936964479416652295315513),(50,70372771192874),(51,109411771653779054783848495),(52,65289816507438526236926088),(56,608052477799440441),(57,508963937866727472),(63,117659959230603),(64,8486434581705381986336),(66,1085491219214647472),(67,1080977169931173935),(68,13577312602188029632529),(69,10537025560),(71,1035928528602734689),(74,74962256289190918019350625),(75,3166841946426044148030950735741819418986151965),(76,74962108670205083935547532),(84,38689205292378635322466321),(87,9262120995),(92,106663836205190),(93,106664104640646),(94,1474739),(95,15234842758),(96,911232676960712175905661231149),(97,14905419600110310195234),(98,106663970422918),(99,106664238858374),(100,106664775729286),(107,616565474784699833593200255148),(114,4722659250934043246624),(115,2028374673607142817089751238328326),(116,10847144907794660253702),(117,4464621029225822404656),(119,1121523315976298665),(121,127008761110697),(125,1040438178900009098),(126,69823804979453883109982342),(127,8486331036855090659496),(128,1035927981128999046),(129,8560329705974331457736),(133,34760417757580972276703306),(137,75264524664630714949877934),(143,14497112150),(144,9150666051479267647654),(145,38689869460746876731506730),(152,7600743172037384085561),(153,10994520702001000833034),(155,11544125578),(156,11678343306),(158,67707446659591926721241135),(162,1116992773347090489),(165,8560329705974331482318),(166,1099010814994915499),(167,53199119406701092650754182),(171,797199810167128096),(172,936852638154465425),(173,1121528813870096557),(174,9187541521929239756985),(179,4161151015),(181,933921),(183,12618090917005437362255),(192,1080980472493310064),(194,101167352111273),(204,136904768725208),(205,1085492869623120066),(206,126451555524672),(215,14363033811),(217,455609390403898602488425488449),(219,112443752355270242096283730),(221,510078449605780451109127045152),(223,11806713414684552691744),(224,1745099),(230,1116979026901606457),(232,59822521210098784730594229708680224808),(247,117270269128127664529793056),(248,109412029908202684592807978),(249,7343108810916243950927780128899114),(257,1121523315305160857),(258,126451622346802),(259,136351858475181),(260,1116999372497830022),(262,1414163272303001642),(263,70372771192882),(264,67793224181077304597773377133519044633),(265,172627285393450),(273,247606446115881701997610811420),(274,8412728728488221622417),(277,516155),(278,516151),(279,11142342363015744405542),(280,316949224232501746713751838752),(281,235851083300934),(282,11142297321521979711530),(287,508942496047685664),(288,107212048482320),(291,4103663825821808584309652618953349269780570177),(298,14497276099),(300,14794739153262386675778),(302,74962293182703809349656776),(314,56826586155609843855182518111602556934),(318,247614002861602096447494873094),(319,14352026303791855362054),(320,136904701575337),(322,123709555400877),(325,96722330413129678444757024),(326,12618090910408166268998),(327,127008761372807),(328,4036587345214876296287292840751223722029154338),(329,8486475169637500305608),(330,64685206127272410331078795),(335,72543961905591943441916049),(336,38688024583646734004256793),(340,75264524502480783842451601),(341,1121528813870252208),(343,1121520016770343085),(347,1008925627905581208),(348,9187564045975429062872),(355,487304290122605574901487157182466651111458),(356,13691871370),(358,11812552818),(359,1630361895557636173),(363,1116992769656299574),(365,75264524642109967228846253),(366,13893157002),(367,38689205305889984162021405),(368,13893157035),(369,1121521666642018498),(371,1121528813870227632),(373,4722888963653842223154),(374,792356585258650844805128912928),(375,8744747595568908574868),(376,1121521666641903761),(379,1504246261309063238),(380,50033081278528),(381,936859786455957582),(388,3724668217738168650358284819154781187647070280),(395,12215238719),(400,1085497266461343889),(403,38689611206323248063561770),(404,8412670175645416308881),(415,8892357587951122882713),(418,24832032869),(420,1558308699163549783),(423,8412728726838417309849),(424,2332724718724998253256490438705158),(426,916177787583101432530488442964),(427,136355885252788),(428,1736915),(429,1753299),(431,9187582063121241071810),(436,1085474174569488529),(438,75264118800224598531629260),(441,616566985868110797346587410584),(443,702645114417717281),(444,75264524628598619060584605),(445,4722659250934311747616),(448,12618036865563303231567),(449,188022394642514),(450,188022394642502),(451,188022327492678),(458,122408203798455938494070850),(463,1026944423118971025),(471,2434136767347830231678982132613144),(474,1121523315976626377),(479,132506990485703),(483,15200626059232449781792),(487,9187505488733100589209),(488,1117015867454570701),(489,1540284404713701401),(491,85768417288256),(492,9150666051479267909830),(493,1558296054712647754),(494,12215238702),(495,190221686366282),(496,190221619183690),(501,123314123386407213708361757),(502,1085494517749383337),(503,247616118703174372530829410332),(508,9187505493131415535773),(512,9187523502580377649304),(513,702645109116059681),(514,12987052816778052313120),(515,132506252288153),(516,27717009470),(517,284758853980834210783664201807),(521,4722848421910810181674),(523,4464548965584940433470),(524,9187564033879257505968),(525,12987084341976316444704),(526,12987084341976316379168),(527,12987084341976047943712),(533,9150404801458388541468),(535,194620672491619),(537,227),(548,118761685942470),(553,797233352922775664),(556,12987016787981905428497),(557,123324084731801904668377138),(565,132506990485680),(566,4169256928722756689952),(567,13282196226605859799080),(569,72846304054487886520139952),(570,12987016787981637378080),(572,896373164769245056596984619050),(575,1080992019110232232),(576,15906513073),(577,1117024664621220008),(578,1121523315976560841),(589,1008889889078911009),(590,500915750973232424705161973518060919259202),(591,1639371844329504812),(594,123155772473377),(596,1080994217798074540),(602,1639371844329496620),(608,1085497817961980074),(615,68917073748281861346967709),(617,22482518078),(620,69517957516804831723372594),(625,33853944681719847509622818),(626,112443752355270242096021554),(629,4888645085047202526140889806864416),(631,1671371),(634,38690090862199910749888537),(635,1693423836756484184),(647,8523422706478744207567),(648,113255536656446),(650,576523978249035831),(652,12765664871794137030735),(653,12766074740593524400182),(656,136351656902713),(657,12214329398),(658,108207346902780901425987648),(659,28992077886),(661,15200626076826045120544),(662,11806208975238779502624),(663,4169401058206027333664),(664,11806425149670160719904),(666,14351864145614343323654),(667,1035945575932575878),(668,14315123789751604543522),(669,10537189440),(670,1026944424595701905),(671,15089887040847405711394),(672,123314123386405015691821122),(673,79171347496993),(674,2810167),(675,3547451),(676,9187577558973267247304),(678,3318031),(680,93698170950976262201860146),(681,13577312604388730871887),(683,3514653),(684,9187559539074045223080),(685,14794739135668052885538),(687,3187043),(688,136905372786883),(689,3186983),(690,297137347494716231541116469282),(691,3350823),(692,247605539200129040543652315146),(694,163425616307353245215308726278),(695,22952984643),(696,8412728724089973891266),(697,9150404794861318774800),(698,4722659247634904252433),(699,3547439),(700,4722848401019082522671),(701,316944992623171196288982704190),(702,8356949506672030896337829201444889),(703,316947410253449496662817112089),(704,576496490391093277),(705,3547447),(706,614054529363309102598229131288),(708,3350841),(709,38689795484596856615600145),(710,3416379),(711,292768064666468384),(712,292766414593564689),(713,576509136654090302),(714,12282355847),(715,9262121061),(717,4722830402015615115326),(719,136349642858551),(720,3547457),(721,4722911452513108901913),(722,75264635367607107359219900),(723,3187015),(724,14647165200672710262850),(725,316947410474810426097557692478),(726,14942313105852063088706),(727,15052993570294320398402),(728,126453099315302),(729,1026944424931360975),(730,136351656132665),(731,1117025214175510701),(732,3481935),(733,3514703),(734,3187027),(735,1085494518152093871),(736,576523978181894186),(737,3449175),(739,3514711),(740,792728652374745227),(741,8892357580805304238225),(742,34759864332729216101974071),(743,61149518160634641779709352876397953068),(744,123616834470152191827386402),(746,3514715),(747,1896079222515712050),(748,13318999609771288756258),(749,9262121074),(751,136349979033720),(752,98967590600818),(753,131950657454192),(754,1589866879756230705),(755,85771169087516),(757,11745411211),(758,13651626560120932646962),(759,3449191),(760,727942899128487870845396770822),(761,1035951067315855456),(763,9262121066),(766,3416427),(768,1540348728023121984),(769,103371644007129452028559447),(770,516143),(775,9150666051476381581446),(777,3506223),(778,576519580202524719),(779,72846340898429289400500397),(780,576494840922431538),(781,113259361861679),(782,3416435),(783,8855446079355061403737),(789,131953677172760),(791,36574286124865180886564896),(792,111227595520068409375907920),(793,114363102478407),(794,100949254004974105169363023),(795,1396179110363332663),(796,48384350666799),(797,316949224343263281998092230681),(798,27918336062),(799,28186771518),(800,28455206974),(801,8892393620597372199057),(802,576519580135342127),(806,136903694680245),(810,96718788228419618752167965),(812,136904298897592),(818,98967590600762),(823,83572145831960),(824,299615645240530842604924239904),(842,702645110793838625),(843,12618608887587433807959),(850,203417369329699),(860,13208413748962376736809),(861,4722911475605067776056),(863,100064820248630),(865,9262121018),(867,1085491219147604166),(869,38689574245281106435366974),(871,113258959781966),(872,136903694655641),(873,963869287847886934),(875,9262121050),(877,123154564431968),(879,132505983885488),(880,544971292731113504),(882,8412539555311223431340),(884,6530723898583773806624),(886,34760417753075723381891146),(888,4722780864068108902447),(890,136348703965304),(891,9150670557827942711496),(894,70126220951324129169359015),(895,1116992773347082290),(896,1121522216330772663),(897,136351119769643),(898,8265105185717323792446),(899,67707852753721205614714937),(900,13960241230),(901,83569394008097),(902,98967321264173),(903,1121520015294005401),(904,72846340947973834647601346),(906,1121521666642010306),(912,136904768684089),(926,1008923972396064826),(936,136904701403248),(951,1080992019110232239),(954,75264192587205291147804856),(962,1499222),(966,972894081033060438),(968,963884131993116811),(978,886434589258986293865833160751),(979,639039),(980,594263812443374558039622746144),(983,963853891262038105),(984,13893214406),(986,1121528813870317752),(1003,1035926881885814886),(1021,1639370194860736556),(1022,131951059410991),(1023,12322934001327489499206),(1024,69823399137573463825858662),(1025,8707709976289488240779),(1026,1026942225639678146),(1027,1035945575932051590),(1028,127008090284233),(1029,123155503726625),(1030,132506252337346),(1031,9150621011627119288416),(1032,9150621011629736509529),(1033,4722659250934311682080),(1034,5030631855189759344536764891512864),(1035,113813212446865),(1036,3449209),(1037,299615645461891771489036132384),(1038,132506252337230),(1039,50033081278522),(1040,8412692696941886718105),(1041,3383599),(1042,1666458320326098994),(1043,106390195037559124419862560),(1044,1121528812863414441),(1045,316949223900415307494430392345),(1046,1013429227600052344),(1047,4722911482202137542712),(1048,8486511163792654278743),(1049,4722803380417380991008),(1050,8301908632660131856408),(1051,240188176162134634838995894304),(1052,594245071879327059109264850984),(1053,3481959),(1054,38689869460746876463071270),(1055,132506722246864),(1056,4464634545523806371902),(1057,75264044999737504878420162),(1058,74962256293719262832951494),(1059,136355885293748),(1060,12281151512),(1061,132502896615563),(1062,9150620989088540139584),(1063,810742502202146832),(1064,98967590600768),(1065,571997215260460432665081200814),(1066,9187582063123053093072),(1067,11806425149669892284448),(1068,1080949679992873053),(1069,28723642430),(1070,8597218685024632193230),(1071,1080949679992578107),(1072,436884901942657053),(1073,123709555286161),(1074,126448535339046),(1075,12214345791),(1076,27717009467),(1077,11677474879),(1078,8356652372349728709480075435048992),(1079,873799495061913738),(1080,11437526296992653131814),(1081,132506722082992),(1082,34155954870290006558629920),(1083,284758551601751306392155185190),(1084,126458200187019),(1085,1044962122311065775),(1086,106664977424541),(1087,123709018415257),(1089,4722803382616404246560),(1090,96718788228420168709439520),(1091,3514721),(1092,136348435415068),(1093,9187577554574884929689),(1094,132506252411081),(1095,3449143),(1096,13429720619805338624043),(1097,4464621029226359275576),(1098,123155503333409),(1099,9262121024),(1100,10537189434),(1101,1026944424595808450),(1102,1116976274834145337),(1103,101167352152230),(1104,1117024664621359281),(1105,1026944423991722137),(1106,1040455770481967273),(1107,1026944424931295426),(1108,1445718706331541559),(1109,53173906908441734816112367946806263840),(1111,3481903),(1112,1695939),(1113,6490985163970284168768115802759200),(1114,1253439),(1115,7822338331541016494214),(1116,41210936217151951820151936521968410656),(1117,132506722214096),(1118,67707557569739948162424879),(1119,1080977166776803392),(1120,26599578134329822517215302),(1121,4464621008333423632416),(1122,96768768712843),(1123,1080917242319331386),(1124,9150593984536427307062),(1125,594263812443374558039622778912),(1126,1117015865104793657),(1127,14315123807345938333762),(1128,10268786752),(1129,4722659249284238802973),(1130,127005875372207),(1131,8302030243598126940214),(1132,3416411),(1133,1049453076279640231),(1134,9187564039927108223160),(1135,127008023118031),(1136,75264524642109967430238414),(1137,405358055082295328),(1138,702619820348645435),(1139,108203325485551235583762502),(1140,886401642377635721902182555727),(1141,111829881547431942942285874),(1142,1035945575462789254),(1143,127005875364010),(1144,1035891143059628115),(1145,123709890822208),(1146,1035913683047817277),(1147,85769557909565),(1148,123709890822172),(1149,15503745190),(1150,927827290380279867),(1151,4103511361042210280158765329497078970909524002),(1152,927784408151613483),(1153,83568923975735),(1154,16711983288),(1155,128104446541870),(1156,3481969),(1157,100066095317046),(1160,3449203),(1161,833263249520951440),(1162,58828167438379),(1163,8412728729037172129949),(1164,486442641127899198),(1165,1040455773166624934),(1166,59485062437019639940397353020015870024),(1167,2089335797133173826439968242941962),(1168,2170465435547780508135207559380998),(1169,136346555850807),(1170,702645112874147868),(1171,1116958682647896093),(1172,1116976274834137143),(1174,13208332681419566997542),(1175,13960339651),(1176,1612345298024603689),(1177,8264843990132538720289),(1178,1008892088638775320),(1179,74960116241692341310070841),(1180,810742502202245148),(1181,136352528539703),(1182,13651108582383788974135),(1183,977398780709625990),(1184,3481963),(1185,12685009069),(1186,8264843959344669401113),(1187,1414193508939948087),(1188,126451555524666),(1189,1121528813870399654),(1190,1035927977571672118),(1191,38690090776630969282052128),(1193,1040455773099180095),(1194,1035945575864393792),(1195,91277847448039477437923375),(1196,12987016787981636993041),(1197,1085491220020134095),(1198,235851150450770),(1199,1035886192102858791),(1200,8412728721890346549405),(1201,1013424829015400495),(1202,109411734719758510718410799),(1203,36574175471422335386894361),(1204,8523422702080295076047),(1205,508942495980429329),(1206,8892357587952868188354),(1207,11812593803),(1208,648567828726947869),(1209,106394327572128235233214496),(1210,824212062485094428),(1211,100615784054812),(1212,27203930336646697224339496),(1213,8412728726839155589314),(1214,10537189482),(1215,9187505493132019597506),(1216,14429536320),(1217,79172421369905),(1218,75264524642111064458494120),(1220,136903694032953),(1221,792320314938127972792055300143),(1222,8892357587952331268290),(1223,8523413693231168676015),(1224,8412728729038313152706),(1225,127005875363903),(1226,614090803336724210853124178064),(1228,15101296841),(1229,1117025214175502509),(1230,12416573609),(1231,9150593952648576835612),(1233,38689205305894383349137437),(1235,123709823754385),(1236,4722803382616941117472),(1237,576511335945879614),(1238,1558304301117038671),(1239,911193692718559914615343013959),(1242,132502963167313),(1243,62480206769714182103696266515259326489),(1244,13960339531),(1245,127005875363889),(1247,1116976276981891161),(1248,190229336703040),(1250,13577348635934797389872),(1251,1035925232752582790),(1253,132506252337354),(1255,1121528813870391501),(1257,1121523865061089449),(1258,3579082729848245305369),(1260,15101296721),(1261,93696215596104448922214425),(1262,1121520017039089872),(1264,1026919682966642856),(1265,13208413754460270772294),(1267,96718788228419618550841369),(1268,1085494518957547718),(1269,108203104088588605979025455),(1270,1121523315976364201),(1272,1040455772629491847),(1273,1121530463808970968),(1274,9187577558973266985127),(1276,174244678749431240544524034147955868418080),(1277,11437733490063571353655),(1278,8486322008206566809616),(1280,819754099772031030),(1281,100949475365906288218857546),(1282,1040450275608510671),(1284,96718234826095207838384153),(1286,9187564041576979857602),(1287,136904298832025),(1289,103367400792108542938767439),(1293,8486466158589753491595),(1296,827042477460455760500823244872),(1298,136347495292971),(1299,1914087023150121030),(1300,1666466560019808338),(1304,123709488234649),(1305,132502896590993),(1307,114363101438023),(1308,1425454),(1309,66498742345067553988214924),(1311,118761684885575),(1312,1035927981598785670),(1313,11745411210),(1314,123709823770769),(1315,1504253408134668358),(1317,1026942224498704541),(1319,1044962122311327951),(1320,131948911910955),(1322,13208332681419164295238),(1323,132502896558225),(1325,1044962122311000233),(1326,127008761258150),(1328,72846193360509896333213849),(1329,98967590600794),(1330,14430118089),(1332,1666466566462398514),(1334,8560329705972183711912),(1335,136905572950073),(1337,1116976276981882938),(1338,9187505488733838868674),(1341,936862534161449014),(1342,136904768413877),(1343,136903694672053),(1344,4722888963654916128830),(1346,111829918476942290041921591),(1347,11745443879),(1350,9150670557827942441133),(1351,123159731847264),(1352,14429536346),(1353,86321864425496),(1354,1433766),(1355,1008859097048932395),(1356,96218676338727),(1357,106664373076102),(1361,1040455773166362759),(1362,15369437304),(1363,4722645732437975711782),(1364,11437499272096421175334),(1365,125908511481958),(1367,10268786742),(1368,1072111691360620170398830813226),(1369,1040455773300908198),(1371,8412728726288862822557),(1372,109412029912708484048576559),(1373,9150666051479267893455),(1375,792727004046147630),(1376,113259361812527),(1378,123155772055610),(1379,12322906976431257542726),(1380,1013422628717961364),(1381,1409195),(1382,1761343),(1386,127005405601927),(1388,8412728724089973784721),(1389,1103508916796055759),(1390,1008923428546789520),(1391,12987016787981905813536),(1392,106664910217354),(1394,1121528814205984944),(1395,72846193360509896266252482),(1396,1121526065158389941),(1397,1026919682631073959),(1398,1117024664621359272),(1399,131957033476281),(1400,13355929156955920621615),(1401,1085497267669303441),(1402,123708951314577),(1403,9003074067446503940253),(1404,436884901674221593),(1405,1117010365533331514),(1406,9150269683578593550423),(1407,873799495061684358),(1408,1117015863091470423),(1409,1117015867252736089),(1410,1080981022584717456),(1411,7896134288640320413774),(1412,1121515066753458342),(1414,1008923974476578905),(1415,1008889887065841751),(1417,111230326070596805665177648),(1418,128104917229737),(1422,91818483040334),(1424,8855364996965891448886),(1425,8412728725739174199490),(1427,14564319433),(1428,136903627759817),(1429,13872496542763753201720),(1430,927820697337643055),(1431,13208386729564038815782),(1436,927820695726858321),(1437,96768768704647),(1438,38689205305889983759122461),(1440,11812593703),(1441,16175112368),(1443,614091105974070521880817033383),(1444,74962293209725405503029423),(1446,702614872478982169),(1447,9150666051479267508390),(1448,96768768655499),(1450,114358941212808),(1451,1121530463808970936),(1453,13356212883732445225039),(1454,12618117945200271351833),(1457,1117019159076413545),(1459,12618581870389326774360),(1461,136353870716983),(1462,136903225057464),(1463,1040432681274720431),(1465,1121521114201645228),(1466,10201063448),(1467,14429536280),(1468,12282052632),(1472,927840490828922958),(1473,7600743172038122463310),(1474,75264524642109965081100456),(1476,4464548963385447268384),(1477,1026940026280861894),(1478,79170139275311),(1479,34760565381073157921366095),(1480,2007219),(1481,14564311239),(1483,100059182391339),(1484,4464548965584470523936),(1485,67705454253615874736373792),(1486,67705454253603778095169568),(1487,1008905284121591904),(1489,8486331036855224877224),(1490,12618608837559453409359),(1493,614090803520849338431288574008),(1495,963853889651286074),(1496,16711983320),(1499,792726998207676433),(1503,96768163823662),(1504,3367551376800435427685103380448792050972033058),(1505,7342512083313423121744144143638577),(1506,1914089222441812010),(1507,132505111232685),(1509,123155839500384),(1511,123154295685148),(1513,9150598488137800417432),(1514,123709555335313),(1515,1040438178900009117),(1516,8412728726287990104209),(1518,1085481321462112361),(1521,11745189927),(1522,571997215260455925765106925736),(1523,74962256293718160435437736),(1524,153824247165813226898073070772647151149090),(1525,8486466127797655748697),(1529,74962256293718161173332102),(1530,1117015867252219962),(1531,8892357587952532521154),(1532,132506252411025),(1533,132506252443793),(1537,684623018656211001),(1539,503637843795665278203456558679590902759458),(1540,648571676950536217),(1542,131950724382748),(1548,113811198656646),(1549,106390194929469433955590176),(1550,100617193644201),(1551,3367551376800435435113348226649338853659590690),(1552,1121528813870317781),(1553,1121528813870252205),(1556,10537345138),(1558,524351),(1560,15101198493),(1561,933951),(1562,15101264029),(1563,1040455772025577647),(1565,4722884447410435317822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8417082890101 0x1d3416681250612 0x1ecc3fc88cf0b4e 0x1a3c58783ad0756) (w 0xfa435a87f11852 0x10343ef878907ce 0xd941c886410b72 0x5461988331106)) (q (w 0x2063e184ab02d6 0x1a3c1cd806f0f65 0x30cc41987f9075a 0x21c2184c16b002a) (w 0x494023430b8416 0x1fd40b5874d059a 0x114c2f040478102 0x143422f811d0976))) (q (q (w 0x77c0bb80450c9a 0x5dc184876701ca 0x5ac4198391008e 0x30cc00a84090c22) (w 0x12444dc87a0808f 0x30cc3208941064e 0x2f606880bc8103 0x2043fa81250981)) (q (w 0x117c24a87c3096e 0x17842748a7d0a3e 0xf8c61984090c22 0x1fd2040c0450fe2) (w 0x6c0d98aff1096 0x227c07a878b1852 0x2dbc00dc04501a2 0x1140c28081017a)))) (q (q (q (w 0x11c182863f0b86 0x26a407281df042a 0x54619881311ee 0x2be4045408182d6) (w 0x23dc040808b8e62 0x5ac00a8c331026 0x39440988f7039a 0x2060b58c33002a)) (q (w 0x2e6c1cd80750f65 0x103c206816b1866 0x3dc00d40bd808e 0x29fc0c2889f0bc2) (w 0x170c02280bd0ff2 0xe4407281df0c7e 0x30cc40988f70102 0x23dc045816b002a))) (q (q (w 0x5ac61980151026 0x20626587f48037 0x2f427e867108be 0x5431f881902d6) (w 0x5dc02383051866 0x1c4047408b8036 0x5dc022808b11aa 0x13a038c7f90036)) (q (w 0xc2c0f9404f8966 0x132c0b98b1501b2 0x157c02787f50992 0x1143a681ef042e) (w 0x250431f888f1032 0x9140bb83050c82 0x16640b5873103d2 0x540388c330812))))) (q (q (q (q (w 0x13e3fc801b008e 0xc1413782f505f5 0x59c22740718576 0x5c4092849100e2) (w 0xaac24a87f10fd6 0x18fc2f780450992 0x30cc00a86411282 0x1c60bb8047060a)) (q (w 0x49415d84910fe1 0x12c43d0817105fe 0x11403887f5061a 0x30cc00a86411282) (w 0x1c60bb8047060a 0x1c422f84b30101 0x5dc0238305009e 0x5ca00dc7670036))) (q (q (w 0x1d4347404791b6 0x13e0f481f70e62 0x13c3fc83b90f69 0x39400d87d103be) (w 0x5ac61980150ece 0x35a027c1770f66 0xee418082af0902 0x10cc1448a4f1576)) (q (w 0x12a406b848280e3 0x228203ac2851012 0x109203ac0750772 0x115414388a71726) (w 0x55c09288a500ea 0x13c219874d00e2 0x1f440b5878b0fc2 0x13e3d980450036)))) (q (q (q (w 0x1c600d84250fa1 0x115414388a71726 0x10cc3c587e1149e 0x1d600d87d10f66) (w 0x1c2040c3b915d9 0x1f843c58809114e 0x1140278b150102 0x6c3e887b300ea)) (q (w 0x1c4239896c80e3 0x6c3e8878b0fc2 0x176a027c04f0f66 0x11407c804512de) (w 0x7a40f3883480e3 0x6c3e8878b03be 0x114038817280eb 0x263c3c880fa80e3))) (q (q (w 0x1e2c0ef80750e62 0x10cc027837d008a 0x5ac61980e50ece 0x1d9c00a807102ee) (w 0x1e2c3f088a6809f 0x1094038c01b0fa2 0x3940f3868f079a 0x30cc37080150ff2)) (q (w 0x1d600d87d102d6 0x1f0a040c59b0f41 0xcac4b687b30d2e 0xe44027878b0fc2) (w 0x22e00d87d1084a 0x1fe45b185210d75 0x1f4461983c3078a 0xe4400a804f0036)))))) (q (q (q (q (q (w 0x199c0c48074817b 0x22c3fa80bd15b2 0x1e2c3f088a7084a 0x1d9c0e7801b0fa2) (w 0x30cc00a885b0b8e 0x1f44038842680eb 0x1f42038c0750036 0x266203ac01b0852)) (q (w 0x18d43c6408b87f6 0x1fc402787eb0f86 0x30cc42d85bb04c6 0x1e8415282ad060a) (w 0x6c3e88071064a 0x1ecc1808080817b 0x10a45918391054e 0x98402787eb1866))) (q (q (w 0x1f843c5801b0fa2 0x1c600a8071017a 0xfec0318b910a3d 0x3942f0821511ee) (w 0x5dc0c8818d037e 0x1d9c0b584c9098a 0x1f4419584090b32 0x30cc00a80450036)) (q (w 0x256c4bd802080c7 0xcac28b83010b2a 0x15f434740218942 0x1e2c3f08391069e) (w 0x6c3e8816b1866 0x8403140818ece 0x1f44027878b0fc2 0x1c439880450036)))) (q (q (q (w 0x1fe44b3868e8043 0x1e2c3f0897f069e 0x1fac00d87d11866 0x18e1c88767009e) (w 0x224c0fb88a30d1d 0x1d9c3c587e10ff2 0xe44619804f0fd6 0x1fd400d87d10846)) (q (w 0x23b416e40bd8042 0x2f44ee8077052a 0x1f44211806304c2 0x1c439880450036) (w 0x11602780210fea 0x2ca418080230331 0x122c1ef402380ee 0x9bc3a689e30b02))) (q (q (w 0x17543b387f10602 0x1fac31f85ef10b6 0x1ad41f18c33002a 0x18c01187f90f86) (w 0xfdc1fd80210fea 0x1143f0878b114e 0x1c4398801b0fa2 0x10243088247009e)) (q (w 0x1e2c3f080210fea 0x13c00d87d11866 0x1eca010c767002a 0x16ec3e1863500f6) (w 0x5461987f110b6 0x843d080710e62 0xc14011c04f0fd6 0x98425086f6808b))))) (q (q (q (q (w 0x1d6022807480e3 0x18c13383f70449 0x1f443c587e11672 0x1d401180210036) (w 0x1fe403880808043 0x30cc00a8409008a 0x843fa8075009e 0x1f443c587e105c6)) (q (w 0x2b8200dc0450036 0x1bec47780350ea6 0x8e1d186388043 0x16a40d3834b09b5) (w 0x138c30386090a6a 0x51c08784af093e 0x2a9c14e802f0022 0x1874320883b165e))) (q (q (w 0x10b420982d10c7a 0x20ec31989e2808b 0x15c43d385290c82 0xec4343867b0cfa) (w 0x972027c3b90d22 0x58c55f40638d0e 0x36414c85cf02ee 0x278c24681250282)) (q (w 0x250448e8413089a 0x137c15d86111076 0x13c204864109c2 0x1a3429484611082) (w 0x1a2400d842d00c6 0xedc1c8837d0d0a 0x25ec16583b90d22 0x1a1c33d867d0f4e)))) (q (q (q (w 0x19f41d889690d16 0x16e4563404f8d0e 0xc44422864104de 0x1a32031c4ab0a52) (w 0x191c219806312da 0xee4348897b134e 0x1a045ba804f0d16 0xedc343867b114e)) (q (w 0x1264095848e80c7 0x278c13985af0a7e 0x6f449884df1282 0x1aec42086410bde) (w 0x10b433a822b0c7e 0x1a3429484610036 0xe4434286790cda 0x1a1c33d897b0596))) (q (q (w 0x18c344804f0d16 0x2fda027c3b90d22 0x19ec0278063876e 0x1c6212804f8d0e) (w 0x66a03ac4d3158d 0x206027867b0d0e 0x19ac10d85150035 0x19dc00a8673011a)) (q (w 0x2f65bb807b0cea 0x35e1728a650681 0x1c406b8863114d 0x204027867b0d0e) (w 0x19ec343889a80e3 0x13c2148071009e 0x1a32038cbd3009f 0x1c603882b3107e))))))) (q (q (q (q (q (q (w 0x544e7859b0d11 0x19ec343807112fe 0x19f4115804f0cfe 0x2ea038c3910d1a) (w 0x8ec55340d7811a 0xf9c46740fb80ca 0x1e4549411d87ca 0x6a0abc9350283)) (q (w 0x55e0ab867f069a 0x10440a083830cfd 0x14cc42d89ab0b8e 0x1a0c49a815716ea) (w 0x1ec4020801682af 0x5fc4ab40178646 0x2aa40b1820c8083 0x55c340416b8352))) (q (q (w 0xe8c3e241998cee 0xe141c3834d0d02 0x18e031819a834f 0x101c0cd88a714c1) (w 0x576210815c8367 0x94412986c70ed5 0x73637e8456837f 0x31a0f7c1df03a9)) (q (w 0x5429341f38b92 0x1d211dc583044b 0x15ac13c85a914aa 0xb0420981330ada) (w 0x4ce00a863f0bde 0x91e3a980a50d41 0x1d92129c0151315 0x1ac063425d8a4a)))) (q (q (q (w 0x98e00a861884c3 0x92213cc43314d9 0x541214249802a 0xa1600a841e8487) (w 0x13ea143c0150835 0x5427e42a5802a 0xb7600a84b8859b 0x1072172c015096d)) (q (w 0x5412242f5802a 0xbee00a84ba848b 0x26a217fc0151109 0x542d14309802a) (w 0xc5600a84088617 0x18fa18dc015105d 0x5431e431f802a 0xc9e00a885a8647))) (q (q (w 0x1b2a1a0c0150c81 0x542d5434b802a 0xd9e00a8868869f 0x20ca1bac01513cd) (w 0x543784387802a 0xeae00a883c874f 0x234a1e1c0151501 0x5444143c5802a)) (q (w 0xf7e00a882a8793 0x15e2107c015041d 0x5459e43f1802a 0x30600a80c087eb) (w 0x2a9a091c0150245 0x5427b4409802a 0x19600a80648823 0x27e220dc0150a29))))) (q (q (q (q (w 0x545d5441d802a 0x108600a89a2883f 0x15d2218c0150d75 0x5404a444d802a) (w 0x113e00a89aa812b 0x30ea229c0151835 0x5447f4467802a 0x39600a80e488fb)) (q (w 0x1952241c0150b81 0x542bf448b802a 0x12a600a859a893f 0x15ea209c0150825) (w 0x5441344b1802a 0x12de00a85928967 0xbaa25cc0150e09 0x540dd42eb802a))) (q (q (w 0x12ee00a88148377 0x160225ec0151195 0x542c544bf802a 0xdee00a837a8983) (w 0x13d2265c0150c89 0x5431d44d3802a 0xbb600a82ec89eb 0xa8227bc0150dd1)) (q (w 0x5430a42a1802a 0x13ee00a87a889f3 0x1362118c0150461 0x5410844d9802a) (w 0x13f600a88aa8423 0xb7a054c0150151 0x544a742df802a 0x11600a80448a2b)))) (q (q (q (w 0x3ea03ac01500e9 0x217c3a54015802a 0x1efc096822e81f7 0x302228bc73f0f82) (w 0x86c1bd451d8156 0x149e0f3837a8a4b 0x260c7818b0011 0xa1a0c5c06f0179)) (q (w 0x2aa20c7c8370bca 0x5dc4b745298476 0x100a299c22d01ca 0x14cc046806f0a52) (w 0x14ce2f580d9045a 0x7620a2c14501c9 0x19d40d4823b17c6 0x1bc55181e70cde))) (q (q (w 0x98a11dc07b10ce 0x14cc361854f8352 0x1ec4338aa30476 0xd042168bc48477) (w 0x5460a88aca8a67 0x1d1a1acc3590525 0x1d622aac7490756 0x15760d4826303d2)) (q (w 0x8ac00d87c50e46 0xe3c012455f8e7e 0x7d4166839106fe 0x136c26f834312f2) (w 0x7740d881a100ba 0x6c2168759113e 0x1eda1bfc26f0f7e 0x238c1c884150852)))))) (q (q (q (q (q (w 0xc141bf81df059a 0x2cbc17d829901b2 0x118424c849713c6 0x2f9c3de8b13085a) (w 0x1efc2198177183a 0xd0441d89090f82 0xc7c40c83230c3a 0x1cfc115801b0f8a)) (q (w 0x11845a08b2e86ff 0x1efc1bf88d50f7a 0x1f141a0883b0f82 0x157c39f822b0036) (w 0x7740d084ca86ff 0x157c3ac851701b2 0x15dc3df837f1472 0x68639f822b044a))) (q (q (w 0x278c14c84df12f1 0x3ac06e8b2b092e 0x2c4c10c8217085a 0x77c09082530f7a) (w 0x145c0bf80d90342 0x10cc3ac837f1472 0x15dc2d087c10f7e 0xd0441d8909044a)) (q (w 0x6c3e2831f1032 0x2cba090c73f0456 0x145c51c41a188c2 0x77606c80f70eb2) (w 0xa66115854f0035 0x7843ac437f8e7e 0x49411b820c882b 0x1cfc0bb816d0eb2)))) (q (q (q (w 0x158c00780e889bf 0x137c17284990a72 0x117c2658061082a 0x76406c810908ae) (w 0x1b54219844706fe 0x6a43e087bf0f72 0x242411285470b06 0x1cfc115801b0682)) (q (w 0x27ac483847e81d3 0x1424285845f0566 0xd0441d81210f7e 0x3a43de805d09ba) (w 0x8ac191861d0352 0x160c0f7801b0e7e 0x8ac00d81a9044a 0x174422d40e98e7e))) (q (q (w 0x7be115824906ea 0x1edc35380430cb5 0xdfe385809d014e 0x77c0ff868103de) (w 0x1eec02e84dd0a12 0x1cfc3b987b90daa 0x6c216875909da 0x1eec1bf405d8f7e)) (q (w 0xdfe34087590ee6 0x25041248bc306f5 0xdfa20ac22b0682 0xd1c2d6445b80da) (w 0x1dd41dc82cb004a 0xd841f583ee89bf 0x1edc4ea838705a6 0x14fc2c381f909be))))) (q (q (q (q (w 0x298c09d855b0186 0xf0c28b8061030a 0x227c1c884dd01b2 0x10540ef850d0a12) (w 0x29f402e81a508b6 0x1eec22f846508c6 0x1dcc3dc86d50ee2 0x1d6409084ed0f82)) (q (w 0x1efc21680e90e46 0x8942bb83670b32 0x8ac00d83230c3a 0x3342ac405d8e7e) (w 0x11b408380e685a7 0xdfc09d83750492 0x7f40ff8a630d02 0x4c169889f03be))) (q (q (w 0x174597844b01b2 0x10b41a085991076 0x1b5400d844706ce 0x8ac3e087bf0f72) (w 0x1c8c3ac81210e7e 0x5dc5df405d81d2 0x1cfc11580e508da 0xdfc0ef87590f82)) (q (w 0x484074872303fe 0x208c1e38a3881cf 0xdfc07381dd01ee 0x4843e081df03fe) (w 0x1ef407487230eb2 0x22bc1a040e780ba 0x1c8c39f822b03ba 0xd8602e87bd01d2)))) (q (q (q (w 0xe441c584b70049 0x117444f826f1612 0x1743de80e706c2 0x8ac09080e90e46) (w 0xc9a02ec4330e7e 0x9bc14685c712a6 0x6c1c8843308ba 0x1dba073c05d004a)) (q (w 0x171c50940e98566 0xf0c26a87a70c42 0xd861a687471292 0xf0c26c81a91299) (w 0x13a41b0889f0456 0xd8600d834d09ba 0xe2e1a6895d064d 0x941c8801b00ba))) (q (q (w 0x1d1c4f58716878f 0xc5c1e343ef8e92 0x3a423f80cd113e 0x39c1b085090566) (w 0x336012839100ba 0x23042e284ad144d 0x102c160838104ee 0x1d243a587471292)) (q (w 0x115c1e3822b0f4e 0x941a680cd15de 0xe4402e801b0866 0x39e18c8be8819b) (w 0x2be41c3837507ca 0x8942d080ab13aa 0x1ec3958761062f 0x1dfc34487e90f96)))))))) (q (q (q (q (q (q (q (w 0x1743a386e30faa 0x2b341dc83c10722 0x18dc39a4361819a 0x77c00d87190703) (w 0x1ec566831f111e 0x24cc14543c7819a 0x2bda205c2250b42 0x1043924415894e)) (q (w 0x1d044ce81fd1472 0xbbc57440418f9a 0x1045cf81c5038e 0x9b42058a4b082a) (w 0x77c3bb87c90f9e 0x55a020c2250aee 0x2ae43f741578156 0x5cc51c846d0e96))) (q (q (w 0x8541f1851f092a 0x3941bd830902ee 0xd841e3804102ae 0x17400d83411282) (w 0xee41e083bd0722 0x140c57781df0766 0x2e7a020c0cd159a 0x8120e2c85102ae)) (q (w 0x2a3a0e3c7190352 0x137404681c702ae 0x2f2a177c8950036 0xf1e0ab836180f2) (w 0x1d84205c9eb0e31 0x117c0748a39078e 0x24cc2f782ef0a12 0x202c03d822b063e)))) (q (q (q (w 0xe4402e801b112a 0x25ca074c3b90782 0x17743aa83d7002e 0xd9c297826d0612) (w 0x1cd43b287530eb6 0xc5c39542ef985a 0x1f543bf86890fd2 0x2b1418443c78dc6)) (q (w 0x1a7c18b44158e82 0x19ac34986990d56 0x154218bc3e910b2 0x2be40f3817702e6) (w 0x116e0a0831f111e 0x116a231c62509c9 0x29ea22dc01b0352 0x1cbc297871f00f2))) (q (q (w 0xf1c182831708b6 0xe4402e83870612 0x6a40f7431790ce 0x17cc38386830e4a) (w 0xc5c3e786d90f8e 0x168418f89110036 0x19420f7c867044a 0x14bc4ac873b002e)) (q (w 0x1d2c3a0841504da 0xc9c44381ef0e72 0x3a4177807b10ce 0xecc2768041154a) (w 0x3341de83c10772 0x102c3b140178722 0x14bc39d40418ec2 0x5a074c74b0e82))))) (q (q (q (q (w 0x5e21980cd1566 0x2aba066c1a90995 0xbbe34c81ef811a 0x193a18bc3f707a1) (w 0x1c8a1dec09b134e 0x148c1c8830907d2 0xdea1e0c699014a 0xeec0278521077a)) (q (w 0xf0439283b907ee 0x1c5c34c821b0a46 0x1484052837a877b 0x25ec53a88210e4a) (w 0x86c291871d0e52 0x1c641de87170d32 0xf06297872e877b 0x193a1e3c343036d))) (q (q (w 0xe2c39143d1873e 0xef402885230722 0x102e1c58050877b 0x102a22dc5c3063d) (w 0x148c391890b00f2 0x147a205c391077a 0x27c392447f90aa 0x1ca452588a70d32)) (q (w 0x2ac38c44a78e3a 0xef61de801a896f 0x1a6404d864f10c6 0x129c25b872507f6) (w 0xf4439244a78ce6 0x1c7439480a50142 0x12de25383d18e32 0xbba26fc06f00a1)))) (q (q (q (w 0x1a62177c4a7096e 0x14f20f7c1ef07a2 0x1a6404f8725077a 0x7bc339871d0e52) (w 0xf46205801a813f 0x2ac39284a7986a 0x7be0f786730e32 0xef4212409f813e)) (q (w 0x7bc34c80a30e4a 0x27e177809f0c9e 0x28e1fc8843156d 0x7be3a08ac50791) (w 0x13f2177c305082d 0x554286865303be 0xc3c266819513c2 0x32c06883c9060a))) (q (q (w 0x8942d0847b01a6 0x133439084f6877b 0x190a25bc47b0946 0x5ac121433b8676) (w 0x73c1ee870303d2 0x8342c185a1045a 0xc6a0b5c1a90a8e 0x98c0d4874f0e7a)) (q (w 0x119c2a14243845a 0x54c28f83e30972 0x144251846b032a 0x34c0cd82428973) (w 0xcd40ca84c88487 0xd5c1368af7094a 0xcd625180d301a2 0x13363b489270d6d)))))) (q (q (q (q (q (w 0x1d6a27ec1a905d5 0x10c439e839b02d6 0x28cc263845f044a 0x14428f814d042a) (w 0x128c0ca822d039e 0x105c09e8740829b 0x28cc56a814e827b 0x4f41ee8a8d06d2)) (q (w 0x1324182814d07c6 0x129426681950642 0x14425180cb15ee 0x34c0cd822d039e) (w 0x137425c824309ba 0x73c069819b0486 0x22ec28f413d845a 0x2bdc11382b3055a))) (q (q (w 0x53606888470946 0xc5c13682b31175 0x53e069880506e2 0x54c263845f0861) (w 0x534266814f0a3e 0x34409e8391108e 0xf7209ec22d0946 0x1e0c10a83f11286)) (q (w 0x1ddc0568240829f 0x1dac0df8709065e 0x53c28f83e30696 0x1ce41ab834d0352) (w 0x97c3b987830ea6 0x144068813d000e 0x4f6251822d039e 0x23e400380a10481)))) (q (q (q (w 0x263419e814f91e6 0x53c136416b866e 0x54c0ac414f87ee 0x4f609e801a82b3) (w 0x267c1d6809d0eb5 0x133403781991266 0x2840064243844e 0x2c3a986a1067a)) (q (w 0x90c03184c9000e 0x34c1138153045a 0x23e428f42438946 0xc6c04e84dd055b) (w 0x20412d822d0ea6 0x1e3c12a83910776 0x90c25180d300c6 0xefc2244081827a))) (q (q (w 0x53404c83fd1496 0x3440ca8155094a 0x7ca04cc4a301a6 0xa3c56e815580de) (w 0x34428f884715b6 0x1294147815483e7 0x10cc19a81f307fa 0x2645e3846b0b6e)) (q (w 0x1bc0ab40998946 0x2643b987770ea6 0x20609e82430102 0x128c0ca803b1005) (w 0xec04684a48077 0x24ec2cf806b018e 0x167c49d81b30102 0xbba04cc08101a6))))) (q (q (q (q (w 0x12940f4815907ae 0x34c0d984cd119a 0x24ec2cf822d044e 0x26412180510102) (w 0x18dc00d4081839e 0x8b41128583112a 0x1a6c05287408133 0x106c00d413d8e6a)) (q (w 0x5561138215027a 0x5663b981b306fd 0x10a4212825f02d5 0x19ea0f9c3cd0366) (w 0x90e3a986a1013a 0x283417183f302d5 0x5540b5c1f30486 0x55604080d3044e))) (q (q (w 0x66449980830131 0xec1304083845a 0xee0aa84a50106 0xee01d82470eed) (w 0xfc3b58b5b02bd 0x9044a081950642 0x1e04056842d0682 0x1d443c187770ea6)) (q (w 0x6c25580070ee6 0x11ec19d403f8946 0x982041c4a30552 0x14740cc8099811a) (w 0x55401d803f0106 0x126a0afc081045a 0x20c0af875b0132 0x554116803b007e)))) (q (q (q (w 0xd3c028403b8102 0xee43a881bf0f02 0xfec2128a0d0722 0x6c01d815902d6) (w 0x73c2558081045a 0x6a42eb403b81a6 0x1e0439c842d063e 0x8b425587510f06)) (q (w 0x263423f8ae6807f 0x147c26e84e7007e 0x128c00d80d307f6 0x255c3e54081844e) (w 0xe1c2bb87410f9a 0x6341ee8279044a 0x11fc30b830502ee 0x32c0e7839109fe))) (q (q (w 0xfc273822d0076 0x128c00d851f09ba 0x20e5328358807f 0x1d2439f84b10e8d) (w 0x20c02884d90352 0x20e18282f3039e 0x32c572818d1709 0x1e9454283ee8133)) (q (w 0x63422f805107ba 0x13142f7891106b2 0x20c18f805f0992 0xfc00282f30132) (w 0x147c26e84e70866 0x128c00d822d039e 0x1d6a02fc081044e 0x1425184b7077a))))))) (q (q (q (q (q (q (w 0x1dcc4d687828197 0xc8c46c80cb1496 0x204116803b01a6 0x32e002805f07c6) (w 0x18d4137844900a1 0x1edc3e687cb00ea 0xf8c1a083c90b72 0x27ca0aac00507fa)) (q (w 0x32c18281550a26 0x204116803b039e 0xc243bb40cb80be 0xc242e18b6682ab) (w 0xe440aa8a75063e 0x17c1f183ff0196 0x34c00d822d0102 0xfec0aa405f8076))) (q (q (w 0x534423851f07c6 0xec25180d10722 0x20602f8227045a 0x23ec1a6834b1639) (w 0x2c3b98783023e 0xefc4f440cb800e 0xf8c0658a4a823f 0x47c040822d01a6)) (q (w 0x98a065c4a30866 0x6a408fc22d16d6 0x13ac1828074829b 0x1cd42da87490e76) (w 0x281411681cf029a 0x5342ae873e829b 0x2fd4317414d845a 0x13ac19f83050e82)))) (q (q (q (w 0x13f439a85b50cea 0x34c0e7834d09ea 0x97c26e822d0076 0x147c02f80d106ae) (w 0xdf425182270196 0x1edc1cd862e82ab 0x7a42758305186a 0x8b401d81550eb2)) (q (w 0x32c28f84dd0102 0x5320aac4a3044e 0x554028838f04de 0x1374040803b039e) (w 0x17c068835706de 0x128c11380cb0a3e 0x1441a682ea8103 0x1f143a781a9023e))) (q (q (w 0x32c28f84dd0102 0x89c11684a3039e 0x255c3f6408180be 0x255c3b040cb8e9e) (w 0xbb406586e10e6a 0x5dc11285a10aee 0x2044cd85b707ba 0x17c01d81cf045a)) (q (w 0x2060f0822280bf 0x105202fc05f0035 0x1cea065c74f0e7a 0x47e3aa86a30a4a) (w 0xf740a6c0cd0e69 0x73c0bb818d028a 0x5143ac4155845a 0x1174137807502ce))))) (q (q (q (q (w 0x86c454414581b2 0x1ac43b187490916 0x5b406c852882b3 0x84c1ee8125031a) (w 0x56411681cf019a 0x6c0d4803b00be 0x57c2c6832282bf 0x57e0e78521045a)) (q (w 0x5141ef806300a1 0x131c182845f03de 0x1cec0aa85b70992 0x10cc11684a301a6) (w 0x6c0e7852102b2 0x1ce43a7803b00be 0x2e720a2c15f0cea 0x1ce40a2880d158a))) (q (q (w 0x17c01d815f0e9e 0xc140f74145845a 0x16d40d984f70992 0x34c0e787390e6a) (w 0x8b402f803b0946 0x59c5544155828a 0x8b411280e50b06 0x6cc1fa875a82bf)) (q (w 0x59e3a987590d3a 0x6cc3e282df0fa5 0x57c49d81e90856 0xec06981cf02ce) (w 0x51400d822d00be 0x3341ee414582aa 0x73c0b3c18d02bf 0x1324182814482d7)))) (q (q (q (w 0x6c251815502d6 0x5144918158828b 0x51600d805f0076 0x1d8c3a4821b0835) (w 0x55600d805f0d62 0x147c00284dd0105 0x99c19886df007e 0x10cc0a28099045a)) (q (w 0x128c26481cf0036 0x20e0928482807f 0x6c0af801b02e2 0x6c0b38155039e) (w 0x13920aac155039e 0x14fc31285fb03a2 0x57e0f081e50ab6 0x139c1f9897f0b49))) (q (q (w 0xfc16f826d0e82 0x11ac2648215060a 0x24440af84f706f6 0x1d1c4a4831f0bde) (w 0x1a6c3a186c10e7e 0x2640aa87390e6a 0x6c219814509da 0x4ec06981cf0956)) (q (w 0x8b402f803b0946 0xfe0bd82c68077 0x1a0202fc39b1125 0x2d9a04ccb7508ce) (w 0x1eda0a2c6010156 0x264115839d08ce 0x5561fd83e3004a 0x8ac0aa845b0289)))))) (q (q (q (q (q (w 0xfec1f180250132 0x260204cc3fb112a 0x55604c8145811a 0x6640aa80ab06c1) (w 0x251204cc3fb0132 0x2d343ad41558156 0x1d8a0aac19902aa 0x59e1a68c2d0696)) (q (w 0xf8c0b383010ea9 0x2b64153897b004a 0x1d6404d865310c6 0x1d7c34e867711e6) (w 0x5541fb83f30486 0x27435641678132 0x2d54024416b8d0e 0x5ac29e82b515b2))) (q (q (w 0x229c1bb81550486 0xfcc1fb816702d6 0x12604c824302aa 0x214442780a11271) (w 0x59e233805c8133 0x101c03788b5004a 0xf8c04c80cf029e 0x26625283f30092)) (q (w 0x9420383e302cd 0x1b404f822d00de 0x2641f980d5029e 0x94a04cc049094a) (w 0x1cd43a580db08fa 0x75c2b78345123e 0x2d40d181a90356 0x160c30885c71222)))) (q (q (q (w 0xc9c18f82630b42 0x2d63fe8225062a 0xabc05a88c51471 0x1b404f820709da) (w 0x22d403580c70056 0x1bc158806903be 0xf2c43f8407060a 0x4ec0a7825b052e)) (q (w 0x12404c80d101a6 0xf0a034c4a507e6 0x74a04cc34706d6 0x120c11c8125150e) (w 0x163418f888f128e 0x40a05ac1a90646 0x1c92068c2650882 0x53e04f871f0782))) (q (q (w 0x1a0c34083e908cd 0x244418f41678cd6 0x1b6c056889682d7 0x8646034195801a) (w 0x34621f80d08333 0x16420d9cb070f29 0x7244c241bf82fa 0x6440c687b513e6)) (q (w 0x74614084008323 0x7f40fd8b7317c9 0x8cc19340d181a2 0x7ce1c587ba83df) (w 0x1b4a0fdc22b0e89 0x7ec0f9420788ce 0x33c06a80d30da6 0xab20f9cbb10722))))) (q (q (q (q (w 0x111413282150436 0x7cc3f042278886 0x30d403683d483e7 0x147a119c26b04ca) (w 0x8cc114846707c6 0x1eec0fd8443088a 0x33c06987e10da6 0x7ce03d81f301aa)) (q (w 0x33c42882270835 0x7cc39480d301aa 0x22da0f9c7e10e8a 0x13e4030422780d6) (w 0x8ce3ec822983f6 0x64c32f80ad0b1d 0x21441198b4302ee 0x7ec06980d5019e))) (q (q (w 0x89a056c1f30f92 0xc141e48049011a 0x147c35683e31176 0x99405682150436) (w 0x11041358269088a 0x33c428877d0886 0x1f240fd80d301aa 0x2b63a2801b03e6)) (q (w 0x89e0f4839b0ce1 0x10fc43d807d0129 0x2b40f987c90882 0x33c03781c48467) (w 0x7160f980d301aa 0x2aac3f2826f11cd 0xe443cc8bb10892 0x9ac0e2830915be)))) (q (q (q (w 0xc7c2f781f30f92 0x81c0fd80ad0fba 0x7ec1b385dd07c6 0x81e06980d5019e) (w 0x21ec38085950129 0x7cc3e48441087e 0x106c39441f3815a 0x81c28f821503e6)) (q (w 0x111422187450fb2 0x2b402e801b06fa 0x2414119893683e7 0x1eac0e2824503be) (w 0x81c28f821503e6 0x110c22283670b32 0x34c06a80cf10a2 0x17400d874503f6))) (q (q (w 0x113a0e2c0ad0fb2 0x14e4162853506a6 0x1f5c21680dd0826 0x147c22b83e3001e) (w 0x85410b821901b2 0x5fc09682290812 0x1743ec81c500c2 0x10d4222843f0036)) (q (w 0x1de436e84430882 0x34c06a80cf10a2 0x1d1405687dd03f6 0x1d2c236873480c3) (w 0xbcc3d381ee815b 0x34e1708174819f 0x8e33b80230ed1 0x33a06ac07b06b5))))))))) (q (q (q (q (q (q (q (q (w 0x99c0d740cf8686 0x35403f82c9035f 0xe241c6844880ff 0x13ba03fc1c100fe) (w 0x1fe03f806f035e 0xe34028826f019d 0x1fe03f830301aa 0x228a067c06104d9)) (q (w 0x18445340d580c2 0x706030897a835f 0x2e2a0e2c0611089 0x1844bf41f380c2) (w 0x81e0308a7483f7 0xb8a114c06112d9 0x1841e7423380c2 0x90e0308ad88483))) (q (q (w 0xfe2123c061168d 0x1844c8425f80c2 0x99603084ce84c3 0x172a134c061122d) (w 0x1841b6426b80c2 0x9e6030853c84db 0x66a147c06117b1 0x18419f419b80c2)) (q (w 0xab603084728553 0x2782158c061073d 0x18419442b380c2 0xb1e03086e4856b) (w 0x214a164c06115d5 0x18438a42e380c2 0xc0e030871085df 0x10a18bc0610ee9)))) (q (q (q (w 0x1842d9404380c2 0xc8603089848637 0x2582194c0611691 0x18414f433180c2) (w 0xcd60308a0c853f 0xbc2031c06100c5 0x1841bc42f180c2 0xcee030850e866f)) (q (w 0x28a004c0610011 0x1840c840a380c2 0x646066801a80c3 0x281219fc12500c9) (w 0x93c49e407f80fe 0x1bda0b5c16b049a 0x1ec4103424f877e 0x5aa1a3c07f0512))) (q (q (w 0x5ae00d87370456 0x5ae0b5807b0e35 0x1db21abc33b0845 0x934125816b03de) (w 0x29ba0b5c7370456 0xbac131838b09ba 0x93603b853a8497 0xbd2175c5110ead)) (q (w 0x5ec27142f5860e 0x14fa183c14702fe 0xdec1508179036a 0x79c57c821104c6) (w 0x702055c16b0156 0x27424541b5934e 0xc542cc88b28543 0x2d4436143598c0a))))) (q (q (q (q (w 0x10b422880d900ee 0x30b443587490036 0x1c5c03d802504ee 0xd6e3d3822d0456) (w 0x8ac3a0889510e9 0x54c0ae82ae86d7 0xdac119835b0902 0x1ce41c285c51076)) (q (w 0x1ec0128277116a 0x1e9c116822b0e2e 0x1cfc160810a82a7 0x10941f187490036) (w 0x54c1c88baf0e82 0x1c5c03d80250f4e 0x42e45a822d0456 0x66c39f849f0e81))) (q (q (w 0x140457b84030036 0x132426383050a0a 0x1d2c0c684a308d6 0x1ce4616886b0216) (w 0x8b438b807b004a 0x42e11588b50cea 0x8b411589930e2d 0x21da0a9cc2d10d6)) (q (w 0x227c39f80d9069a 0x9dc08587490036 0x1e9c33281530e8e 0x8ac38b807b004a) (w 0x2e3c00d410b845a 0x54c3a487470e7e 0x1c5c03d80250f4e 0x29fc1c8822d0456)))) (q (q (q (w 0x8b411587170216 0x6c40f86ec8217 0x1b0c01a88ef0e8e 0x1e9c0368afb00ee) (w 0x1c5c39f807b004a 0x8ac616886b045a 0x3b454a410b8216 0x30b4435822d0e2e)) (q (w 0x612076c22b0216 0x24b4371410b83fa 0x1eb205bc0b1016e 0x3b419341539062) (w 0x616076822482bb 0xa120c6c0ed0629 0x3b41c341fd873a 0x47414d8074844b))) (q (q (w 0x4760b580ed081e 0x3b43b280fb06f5 0x8b607682628457 0x1fba131c0ed0a4d) (w 0x3b41844285885a 0xc260768466855f 0x5a218ac0ed13b5 0x3b4124416981da)) (q (w 0xc9e076852c8493 0x75a0eac0ed03a9 0x3b412241d781da 0xd6e076886c848b) (w 0x7620e9c0ed03a5 0x5ac49041d981da 0xdb607689b686d7 0xc7a185c0ed0615)))))) (q (q (q (q (q (w 0x3b4191431f81da 0xd0607683408647 0xe521a5c0ed0695 0x5ac24e436f82d6) (w 0x9660b5825886e3 0x233a1bcc16b0b59 0x5ac2d7437f82d6 0x60b58000870f)) (q (w 0x247a1a7c0ed069d 0x3b41d5438982d6 0xe5607683c2871b 0x21021cfc0ed0791) (w 0x3b45c443ab81da 0xef60768b988777 0x48a1dfc0ed0b1d 0x3b4204412381da))) (q (q (w 0xf0e0b583ea8783 0xf260b580ed0839 0x2f021e5c0ed1125 0x3b421843cf81da) (w 0xf76076852e87ab 0x7a075c0ed01d5 0x3b460f401f82d6 0xfae0768bb687bf)) (q (w 0xa2a072c0ed01c9 0x3b42be428b81da 0xfde07684a887e7 0x15021d7c16b075d) (w 0x3b420943f982d6 0xffe07684b087fb 0x12ea0ddc0ed0375 0x3b425e440781da)))) (q (q (q (w 0x103e07684c08813 0x39a1bdc0ed06f5 0x5ac04b40e782d6 0x104e0768918812f) (w 0xbb220bc0ed09a5 0x3b423642ed81da 0x108e07684fa883b 0x842215c0ed09b1)) (q (w 0x1ca108c16b01da 0x3b4054407381da 0xb7e07682de8153 0x11200ac0ed0029) (w 0x4ca022c16b01da 0x1d2099c16b01da 0x3b428a407581da 0x94e076825282d7))) (q (q (w 0x89a08fc0ed023d 0x3b402f422781da 0x7be07681ee80bf 0xe2a218c0ed0a9d) (w 0x3b405a438b81da 0x10560768414816b 0x59a074c0ed01d1 0x3b4299416781da)) (q (w 0x10fe0768554886b 0x32a0c7c0ed031d 0x3b40a740cb81da 0x2660768098829f) (w 0x92a056c0ed0159 0x3b4175424b81da 0x2ae07680aa85d7 0x3b60c2858303ad))))) (q (q (q (q (w 0xcd20abc40d02ad 0x6b42654335866e 0x110649286b6866f 0x15ca0cfcc1d033d) (w 0x16841df82450312 0x290c51c4245830a 0x2cbc41d83408887 0x11260ef837a888b)) (q (w 0x1844088821708f9 0x63403980e5077e 0x574268895c889f 0x7b60f68417045a) (w 0x7a415284d103a9 0x105e2e3815c854b 0x57a18dc31b084d 0x10b410c883b1222))) (q (q (w 0xefc1a0831f01ca 0x1bac3ed87ef0dc2 0x119e48a876288b7 0x306200cc0191831) (w 0x1b0a235c08d00d6 0x30dc09c40838106 0x94405f80830e3a 0x10d2041c01b0176)) (q (w 0x22c43b54045808a 0x7c43c141398176 0x49400d83411282 0x1b5c04185b10272) (w 0xa8c2b240838176 0xc9c12484750372 0x27ca05dc5990bba 0x1ed209cc2e7040e)))) (q (q (q (w 0xb9e2b082e7040e 0xb9c2b081c90271 0x7262e883868273 0x84a0cbc19707d9) (w 0x52405d42e788f2 0x75a16ec2fb05ba 0x6a40ec432781c2 0x11b62c180e107db)) (q (w 0x6d613c82610369 0x1a72130c46d0309 0x26e1bb86530136 0x5cc0ba81190565) (w 0xace03781548233 0xaca236c39100fd 0x55c4c0447386c2 0x234239806f1522))) (q (q (w 0x46c01441578566 0x13a014c05500ae 0x29c39a40558136 0x1bc02a40578ca2) (w 0x34053818a80ab 0x1540468079112e 0x28cc51c405582ae 0x27461885e68237)) (q (w 0x1bc02780791302 0x27414789388317 0x225c06480c7018a 0x13e027825500f2) (w 0x300c1e583d90b61 0x20b40c0825704a2 0xe441dc83b10382 0xcf41998339009e))))))) (q (q (q (q (q (q (w 0x55c03c806f0316 0x70413c404f80aa 0x154027800b0666 0xf401440c582ae) (w 0x28c421483b70382 0x13c062800b00f2 0x10c2014c15700aa 0x28e201ec41b0472)) (q (w 0x14fc1c3404f94ae 0x3160c98a3880ab 0x2ddc07081e701d9 0x306407e8a390b62) (w 0x32603c80bf0d7e 0x165c5bb80ab0dad 0x51406486cf015e 0x1e4046807b0d7e))) (q (q (w 0x2a640eb40ab9472 0x6140f38af90b06 0x514055806f0282 0xd8404686bf0106) (w 0x25f203cc07b00f2 0x294041c6b100d6 0x29620687631016 0x2ae11289b507a9)) (q (w 0xe32057c1731471 0x5a2064c00f0022 0xf7a076c10d0212 0x86417f40fd8432) (w 0x170c15283828213 0x462086c819111e 0x3640eb414181ee 0x170c1c58602828b)))) (q (q (q (w 0x8dc4a34157863e 0x6060798be682d3 0x62e3cd83dd0fd1 0x7ba0e0c3190449) (w 0xf2439941ef86a2 0xdea11bc72b0e4e 0xc341ff42558436 0x1f143fb87ed0fe6)) (q (w 0x12cc3d1428f8f46 0x5c451c42a595be 0xa860fb82a082e3 0xefa159c46d0049) (w 0x237a0b2c4bf02ca 0xc741ad42ff860a 0x1fc012431d8312 0x2912199c3910736))) (q (q (w 0x2ec17d433987f6 0x26ec51c40bb861a 0xd6e51f8ac686a3 0xd8621c843b05c9) (w 0x95625382550d31 0x28e205dc6110175 0x42405d41818302 0x30dc51c40bb8b32)) (q (w 0x12cc15287f68213 0x23bc01c8a42854b 0xb644d78a468073 0x10e421d855285b3) (w 0xec6095820c871b 0xede058822f0dd5 0x23a194c3291471 0x14643d1407d80fa))))) (q (q (q (q (w 0xbd21e4c08f0f8a 0x30c29f83790786 0xe941b842f5843e 0xc341ee8adf080a) (w 0x34c51c4371871a 0x6a40f481d481a7 0xc7c447872b03ab 0xea4167827c871b)) (q (w 0x8940b583bd06ba 0x5ae1798305056a 0x82c24784b507f9 0x14fc306862909ca) (w 0xc7c48882170432 0x4ac0a3848e84fb 0x43c0838444828f 0x10b41bd80e504fa))) (q (q (w 0x1abc1548688820f 0x10d4018848c821f 0x91c597849508d2 0x1d243a1817301b2) (w 0xc616381b102c2 0xa42087c781021d 0x1a4c355842d025a 0xeaa0b9c6b10d5e)) (q (w 0x125c28f836f09ba 0x9406183fb092a 0x19b43448925138a 0x1a2c34680bd0d0a) (w 0x6c614d8386817b 0x13cc012807d038d 0x177439a82af0966 0x7dc115407d831a)))) (q (q (q (w 0x165451c422b8d1a 0x1fb40b787c48523 0x19441588674856b 0x8f417d42c78e72) (w 0x109c1c883050796 0x8f623083fb186a 0xaac3da80611225 0x11c40a582db11c2)) (q (w 0x64c53e8b8485b7 0x308c15581970642 0xecc610419388e2 0x11c40c9826b0296) (w 0x139c067414b8ac2 0x50653f81408327 0x227a0cbc43310f5 0x50653f80f70282))) (q (q (w 0x1cea0c3c1870491 0x7940c34249918e 0x9ae0a884c8830f 0xb6e219814b05b5) (w 0x52a17dc85d0a0d 0x128c500414b8866 0x184200820115ca 0x11c420582810f6a)) (q (w 0x41c0a3815e80c3 0xb741df435d885a 0x28a216ec18d0c22 0xa4e14985490686) (w 0x1ac21aec35d08b5 0xecc400436f825a 0xeae458844700fe 0x7121decb830f45)))))) (q (q (q (q (q (w 0xf0e12b825b04a2 0x1f320f6c1ed0ce9 0xea40e040a5814a 0x11413d836a8383) (w 0x10fc23281ab0346 0x1d0c07083ef03b2 0x1d2438b87470d82 0x11618f85ef111e)) (q (w 0x1d1c39f816f0e75 0xc6a20bc4170803 0x42a5431b8656 0x12cc1594001809a) (w 0xace0ae8887055e 0x29ca00cc0191529 0xd400c442780de 0x6941094035803a))) (q (q (w 0xe220d2c1850a8e 0x126416281a5066e 0x1c9c4a684350926 0x84e39583230bfa) (w 0x16c2037c06f080d 0x5bc01242c580d6 0xf940e0891c866f 0x1e8c216846107ce)) (q (w 0x1e6c3cb87930f3e 0xbea1c4c31f0bde 0xd521e3c4ed078e 0xf1c26e839506b6) (w 0xdfc12c85bd0c4a 0xd941678293052e 0x3a41248adf0722 0x16ec3a1874b1292)))) (q (q (q (w 0xc7c488815d110e 0xd561be83230bfa 0x291c16180c903dd 0x9dc5018adf0732) (w 0x1d0c3a3874b01d2 0x2dc0ae88870b76 0x53a0f7c31f0bde 0x1fc40842c385ae)) (q (w 0x1164328435b8722 0xbea1cac74b158a 0x29cc05443c78686 0xf9e33a86510e76) (w 0xfb21adc35b1605 0x6142c180cd12be 0x10941f1830887db 0xe440ab44078722))) (q (q (w 0x99444682688873 0xf641c742298452 0x2bec0f6874e84cb 0x23405f8bf283db) (w 0x3d607a8a38871f 0x28e207cc0f91471 0x3dc51c417582ea 0x10ee0b0863081ef)) (q (w 0x28e209ac1351471 0x2a6c51c4295852a 0x11664cd8a38888b 0x28e20b6c16d1471) (w 0x16fc51c4247848e 0x11b643d8a3888d3 0x3fa239cb3b1471 0x5845c240ff82c2))))) (q (q (q (q (w 0x11ee0b08ba288f3 0x28e223ec161138d 0x2b5451c40ef81de 0x12064b78a3888ff) (w 0xb8a247ca5b1471 0x58420442e382c2 0x44e0b081128813 0x28e2211c1610845)) (q (w 0x263c51c401d803a 0xda61b48a388927 0x73224dca411471 0x11c51c416182c2) (w 0x2d605a8a38808f 0x28e20c7c18f1471 0x8ec51c41cd93e2 0x260048a388477))) (q (q (w 0x28e224eca951471 0x46451c419f833e 0x11ae2358a388233 0x28e20cbc1971471) (w 0x50451c410b8216 0xc60188a388283 0x28e201cc0391471 0xd451c40198032)) (q (w 0x1860308a38806b 0x92a24fc0290049 0x1143a5424b869a 0x12960358898808b) (w 0x142a049c093041d 0x1420c9c4770326 0x83e1c8839d00fe 0x1d2a1f5c17707d5)))) (q (q (q (w 0x17e3a0874700be 0x8b60d481e90459 0x39406c8177015d 0x11de0c285831552) (w 0x142254c0e103b1 0x1d0402f83cb084e 0x16d43a7874b0e8e 0x514057405f839e)) (q (w 0xf2e0bb8583028b 0x9e2213c07917e9 0x29a442e44b18722 0x512259c50d0a16) (w 0x6142c180e502ee 0x10f421b84d6828b 0x85c06d8c06886f 0x1b8c0d482191552))) (q (q (w 0x36e12983270e8e 0x301a129c3b90965 0x83405981270952 0x36c11c81e503c2) (w 0x76206dc1a9086e 0x49e07081850b06 0x4f644a84a50279 0x19d221ec16f0eb1)) (q (w 0x5140ef81e70e1e 0x2f5432844a98e72 0x100c34d83cd0142 0x86406f853e896b) (w 0x79c13183751552 0x160c0c685990422 0xc7c4888437030a 0xe6c1c540df8352)))))))) (q (q (q (q (q (q (w 0x8463b4875b0eb2 0x19dc131c08d11a1 0xf741fa83ad0d3a 0x1d9445f87550eb2) (w 0x177a1fac7690eb6 0x98c37f44b780d6 0x12ee4b886a68973 0x14320ebc54503ad)) (q (w 0xb920c9c2410326 0x5fc16e42e582fe 0x1cd43a5873b0492 0x7840cc44bd8d82) (w 0x66620e823f030e 0x1ed410182010641 0x12d2120c5610482 0x28e39c87350146))) (q (q (w 0x1cec0f7835500a1 0x7be3a08749039e 0xefc07282df0101 0x126422584af095a) (w 0x494170843504de 0x73c0f7873f003a 0x1d0c360831f0bde 0x17c3a489490e8e)) (q (w 0x16643a581870e82 0xd200ec735031a 0xdc43f3405f839e 0x1f343f787f30f3a) (w 0x2060c686110bba 0x1be03782a500a1 0xf1a0f7c38d0fd9 0x11d426d84dd0722)))) (q (q (q (w 0x1d540ce81c7104a 0x17743ad83f50eca 0xa9618f8911031a 0x1f141d7827300e9) (w 0xc3421884f303ce 0x6342ee838908ea 0x135c26d8363086e 0xb3c0d4831f1222)) (q (w 0x7bc21683230bfa 0x89c14742e1839e 0x51c41c422785c2 0x1e7c35c84e1080a) (w 0xb3c11387f708b6 0x17bc0c685dd00de 0x136c1b183230bfa 0x73c0f7842d09ae))) (q (q (w 0x1be0d4831f1222 0x20403788cd0861 0x20c345406f839e 0x1f9c3df80df003e) (w 0x1f3437387ef0f3a 0xc7c48881a9086e 0x7c03c86a28103 0x10dc2f686cd0f26)) (q (w 0x189a041c31f1222 0x144272839906f2 0xb3c21882fb03c2 0x20c23a8adf0722) (w 0x135c1a1836309ba 0x17740e7842d09b6 0x10dc19185fd031a 0x13b418f89110352))))) (q (q (q (q (w 0x1d41f281b08107 0xc3456f85d108a6 0x1e6c05d87bd03c2 0x20c37184310316) (w 0x6a421b818d0bba 0x204276831f1222 0x1bac1ae87e88107 0x10dc19185fd0bde)) (q (w 0x2ee18f89110352 0x1374218870705f5 0x136c26b80510686 0x1f2c3db85f311d6) (w 0x13b404080bb0106 0x73c02f82a500de 0x740d4831f1222 0x244401e8824803b))) (q (q (w 0x1be0d48029063e 0x1fa200ec01d027a 0xb40994081850a 0x136c26b836306a6) (w 0x12640f8831f1222 0x17f4160848d092e 0xb42b440838646 0x123424c80830346)) (q (w 0x17c39d81f10582 0x1d1c3a183230bfa 0x61c39f87491292 0x1cd40c685990e96) (w 0x20e1dc82fa805b 0x1ae4270827300a9 0xd8c041876913c6 0x137424c84970686)))) (q (q (q (w 0x71c209882509b6 0x1d943aa8763033a 0x17bc0e786c50ec2 0xc7c48881a9086e) (w 0x260c10a829e80ab 0x248c176837b02b2 0x1e0c0c68599039e 0x30d40ef815881bf)) (q (w 0x142099c3b90966 0x1efc06f813302de 0x171c0e7879d0fce 0xc7c48881a902ba) (w 0x8b427240df80aa 0x61c21b855b0c4a 0x2444216818d0b32 0x86410b81a9063e))) (q (q (w 0x1b540f886cc8267 0x4cc20d41478166 0x17f40e781ef028e 0x117c44541338646) (w 0x10c422581df1206 0x1442f688eb04ee 0x135c1a184dd0106 0x17bc0e7842d09b6)) (q (w 0x20e0d4831f1222 0x109447883e30695 0x94c3448051079a 0x1e6c3de81df03ce) (w 0x37c09980830862 0x6a418f8911039e 0x74016805f00aa 0x1fbc0ea80ba8107)))))) (q (q (q (q (q (w 0x6142c180550106 0xb602f802d003a 0x15639a81a91049 0x1ce405180d503d9) (w 0x2d402fc49f0052 0xc7c488802900aa 0x20c03784168107 0x76016849f003a)) (q (w 0xdac2ad81ab08c5 0x784117813f0192 0x38423084650a62 0x1d2439a874b015a) (w 0x1d0c3a3894907de 0x6342cc81cf0d82 0x24442f781850aee 0x2bc2016c01d063e))) (q (q (w 0x6740208957095e 0x73c3b087650ec6 0x6a409387e68083 0xb4066801d005a) (w 0x10439a402d803a 0xc7c2f781850aee 0x10600e83230bfa 0x11600e81cf0089)) (q (w 0x1f9c06d81e9064d 0x160c0c685990fde 0xc7c48881850a8e 0x127c0228041003a) (w 0x127c02280cd005a 0x14200ec01d005a 0xb61fa8abb0422 0x1063a980d50dfd)))) (q (q (q (w 0x2704137834304c9 0x194c160831105ee 0x1d8c3a981b50242 0x10417587550eca) (w 0x7421981cf005a 0x17542dd87350352 0x92c3ac402d82ba 0x73c24283ab00a2)) (q (w 0x122424140418352 0xa8c14d85530ffe 0x5742dd818d0c22 0xb0402e40458eca) (w 0x172037c4471442 0x169c03780838496 0xd9416c804506fe 0x1d5445f847515be))) (q (q (w 0x6a43ae875b0082 0x16ec0c686110bba 0x1092020c76502ba 0x1d4c1da83b9035e) (w 0x20c02840418082 0x10cc0e7802d0082 0x1d8c39a81a9003a 0x24c1848758805b)) (q (w 0xc2c33b82630d3a 0x127c39a81a90ed2 0x127c0d480828083 0x10639a802d0082) (w 0x1040e785b50289 0x1be219823a808b 0x205a041c01d0082 0x2b141ca83db0576))))) (q (q (q (q (w 0xb72049c74108d6 0x1cec12483f90ba2 0x64c165809301d2 0x79c02e8675069a) (w 0x1440a281df03c2 0x111c0e787410106 0x6342ee8041003a 0x1d0c360815d0baa)) (q (w 0x114276874b0e72 0x11602080450952 0x24a410d84b70d6d 0x20e21881e90836) (w 0x174037824b00a1 0x11404181a9039e 0x1cfa022c01d0082 0x4f402f873b0a32))) (q (q (w 0x5742ea849f0e92 0x106020803d00bf 0x2cc1db4045808a 0x80c386853e80df) (w 0xe2c1c883f90da2 0x12f417180510e7e 0x99c3a186c1088e 0x1ce40ef81930596)) (q (w 0x16643a588570b6a 0x1d02049c735031a 0x1ce40c98093141e 0x1d2c42b85b503be) (w 0x19d439a818d0b32 0x215c4618a0903c2 0x73c39a874b030e 0x6342cc801d0866)))) (q (q (q (w 0x5fc1764093808a 0x16640e780cd0fde 0x6643f740b3831a 0x6a421b818d0b32) (w 0x15dc037831f1222 0x2cc27680cd030a 0x11400e802d088e 0x7600d80410126)) (q (w 0x1fc14483b303e5 0x1061e586e0805b 0x234162823d0de9 0x284358404580d6) (w 0xffc32b40938cc6 0xffc35740b38cc2 0x127c05980a10d46 0xddc04589948167))) (q (w 0xdc57a408b8052 0x27ea05ac019006f 0x3141b480af0a42 0x743a98735039e) (w 0x4ac10e820c8177 0x6142c1838081b7 0xf5c159807c81bf 0xfb))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2877845207782699122694),(2,136905372663886),(4,810745249437671470),(6,79174099320848),(10,2398342467801598705697),(11,136905305563302),(12,13892665390),(13,114),(14,1966135),(15,279804675603064521460401061917),(16,127005874454574),(17,9150269655536751869999),(18,1753174),(19,1121514518809747513),(20,1761313),(22,136904701567183),(24,270913263334214616653508156870447595856054926784708652),(26,126457730220078),(27,123708950847627),(28,1040443126635085870),(29,16174653495),(30,517949695235383329),(31,32702437332454480851705718958408879864043574444066),(32,130870684378114211669458976),(33,1121520015293784209),(34,7464540821924836634452547003228193),(35,8597119600882812846126),(36,121506236358689),(39,132502292406318),(40,14362787926),(41,6494010602255776055430),(42,13651626560114825625655),(43,79168729784345),(44,111230030769542853118722102),(46,1966170),(47,63225811361825),(48,75264524642085771328012334),(49,132506252402882),(50,4027015210),(51,109411771653779054783848495),(52,995381289220464673),(55,1360219033223684131),(56,557138609578908577094145892376),(57,62129386946608),(58,481935193277063238),(60,15034146973),(62,512554328835742437471519449120),(63,127008090284239),(64,1080990362124550243),(65,1116955933869039671),(66,1085491219214647472),(67,1080977169931173935),(68,13577312602188029632529),(69,614090803336688152365532454945),(71,1035928528602734689),(73,702640713821069345),(74,9150666050926625734753),(75,386577386038335467288713041540026365902877),(76,517967839459205205),(77,702645114417455129),(79,12214255649),(81,1121520016165388321),(82,15033253921),(84,436897547668365329),(85,72844274430684240670031904),(86,1080895800164605984),(87,11812519982),(89,4665464287289489883380085676318753),(90,123708950847534),(91,1612415116274950179),(92,106663836205190),(93,93700901258279493160067118),(94,275392217588791350981230169411283249991058719542312984),(95,15234842758),(96,111234457600773039487164461),(97,14905419600110310195234),(98,132503030603822),(99,106664238858374),(100,63229100089351),(101,9150593984534682222624),(102,517972784979566639),(103,116561924391106),(104,75264155630656302309892268),(105,113812742389806),(106,123708951249049),(107,106664104796294),(109,11585037195888675889181),(111,63226214023223),(114,35737886392352),(115,2292159902540046377447467346436130),(117,544997684231667760),(118,1360118426701742121),(119,1121523315976249390),(121,127008761110697),(122,100616522227758),(123,127005875298350),(124,127004801294382),(125,131951865233469),(126,27586980878749665626088987342541916282733447168034),(127,8486331036855090610223),(128,1035927981128999046),(129,8560329705974331457736),(131,4036598235580089173314504023808665951700008992),(132,1040455772025577518),(133,136901479964718),(134,127243907144467899847548983),(135,8892366595144202551320),(137,75264524664630714949877807),(140,101716906524718),(141,132502560841774),(142,960673812940915499691307376719),(143,927827290380238880),(145,517972787932512298),(152,7600743172037384085561),(154,95119232557102),(155,11544125578),(156,9187564043225575891120),(158,15032860705),(160,1121523315305275438),(165,1121528813870235793),(166,517972785315110959),(167,8855446074959027961910),(168,1941675),(169,8486511197880870289497),(170,123155772538913),(171,1035941171711115351),(173,1121528813870096557),(174,428),(175,33801217360022313011377338762068873468206637219874),(176,8560329705972183736367),(178,2398346977998631338013),(179,8264843990134350864408),(180,94904919883651758609063985),(181,33068805254270961505160498141812225759252645675014),(182,96768433111086),(183,12618090917005437362255),(184,11812552750),(185,492767085770738369657108538836518147784732),(186,11409866798),(192,9150666051479267631150),(194,432),(198,413),(199,240188176162134633739417141280),(200,58827831959599),(201,9187518992384485949593),(202,1008885490630311969),(203,127558852468782),(205,132506252411074),(206,126451555524672),(207,8855261411430716538926),(208,108203325485551235583762470),(210,63225878454314),(211,12618689922695523131462),(217,8265105228602035347534),(218,123709488119953),(219,112443752355270242096283730),(221,7600761199081552543776),(223,292766414526455825),(224,544997683828957216),(226,9150666051479267770566),(228,2292159898610742275262346529480738),(230,1040455772629164078),(232,9187523510828996673688),(233,1396146674501828646),(235,188570002710566),(236,170427993702438),(238,11142914411437013393498),(248,109412029908202684592807978),(253,1121520016837673154),(254,12986944724889504055321),(258,126451622346802),(259,1121515618656944322),(260,1116999372497830022),(262,1414163272303001642),(263,8523328107238746955801),(265,313090019836924404433357042998722777399335),(273,247606446115881701997610811420),(274,53332220182560),(276,1085491219684409501),(277,72541305245642419192995872),(279,11142342363015744405542),(280,36574175444396339576037408),(281,136904298856642),(282,11142297321521979711530),(283,5030607089134016699139895255810080),(287,508942496047685664),(288,9187564043224837619865),(289,1013426478418247825),(290,74960116079530312219459616),(291,74962293209700666021568558),(294,12282208320),(295,9150670557827942711495),(298,68008792260932136484651040),(300,1805998431794724936),(302,108207716328559133046915136),(303,1121520016233611421),(304,517970585956311087),(305,10537345088),(308,1013431425616593053),(309,132505111232683),(310,9187514495932623872204),(314,56826586155609843855182518111602556934),(316,123709555228817),(318,4036598235580089173313597255656979784693776418),(319,14352026303791855362054),(320,136904701575337),(323,1585320401323098144),(325,11806925099258993901600),(326,12618090910408166268998),(328,12282028078),(329,61481845719324408449308839558192717922),(330,64685206127272410330783790),(332,3959881783),(336,11806461178467112427545),(340,1085491218274820249),(341,1121528813870252208),(342,8892371098751817236656),(343,53332488683552),(344,123708078497937),(346,103372308198005247086092367),(347,1008925627905581208),(348,9187564045975429062872),(353,74962256262181967859818550),(354,126454105981030),(355,123698950635536),(356,98967590600871),(358,1693419987324829752),(359,1630361895557636173),(361,1121528264047124661),(363,1116992769656299574),(365,1121528813870301390),(366,19940712101628038149493114681948389408),(367,436899197003243549),(370,13577312604388730609711),(371,7343089025934010249439671780597802),(373,14362984512),(375,136904298848450),(376,136904298741905),(378,32154151190583307593406650247561024454675923206173),(380,50033081278528),(383,127008023109713),(385,8892375600152152965314),(387,32946032782360415232712738),(394,11437526317883374034969),(395,9187523507529656582328),(397,16175079631),(398,124523824041332731275378705),(399,420),(400,9187564043223227007144),(401,416),(403,1396172513092231215),(404,9150670557824788332590),(408,1013424278791012509),(409,1040445321497026649),(410,1121528813467484317),(411,12618536779966422147151),(412,123708950945937),(413,1040455223813472463),(415,11476107323),(416,424),(418,24832032869),(419,1121523315238363330),(420,1558308699163549783),(421,481935743771099215),(423,4243215057748501389391),(424,127005874331694),(427,1040455223477928143),(428,74962256072953259752808480),(429,9150593980686123450457),(431,9187582063121241071810),(432,202317723639856),(435,3383355),(436,1085474173093027886),(438,7626978365443625745080110658355225),(439,702593980617285660),(441,616566985868110797346587410584),(442,11806208973589042167833),(443,702645114417717281),(444,1824012830304206920),(445,35738154893344),(449,188022394642514),(450,188022394642502),(451,1837523629186318408),(453,63228026224727),(455,9150666051477119934598),(463,53332488618016),(467,414381198463688751),(471,297135835857889432578000748568),(472,11585037196439035723821),(477,544988887132012576),(478,9150512885652033036366),(479,35738154827808),(480,26391433527334),(481,136355549864131),(482,292766414593589277),(484,57494141424794001620451750688401924183),(487,411078048925814595148352666896638757109794),(488,14564114486),(489,1540284404713701401),(490,66527433523256),(491,85768417288256),(492,9150666051479267909830),(494,508960090113040416),(495,411078048925822023393198867443441444667426),(496,190221619183690),(499,9150512885655724105786),(501,93463790362641),(502,1035891140173684783),(504,481918149437308975),(505,1020135437826175646525613670425),(507,56630755123279),(508,15052993577442018517068),(510,58830449360938),(511,3948067152569081397327),(512,12618608887589044412474),(513,702645109116059681),(515,1013373144184594519),(516,8855085709465080946720),(517,119309226369078),(519,508942496047562769),(520,206716307021912),(522,1008892084344012832),(524,9187564033879257505968),(525,63225945612343),(526,508942495779250208),(527,74962256289166179007397944),(528,3579078226249758539805),(529,8855085709464812511264),(531,1117015863427014714),(533,1035891693687857202),(535,194620672491619),(536,63225878478903),(537,227),(538,517973337956999210),(539,203417369485362),(540,1035947225132195927),(541,111226488611836796655501359),(542,12618090917005168861248),(543,1035891140911906854),(544,1116978479695863836),(545,11141201966),(546,106661890015278),(548,101709188136992),(550,292764765259038737),(551,19940712101622899919548793635284992032),(556,1117025214175485998),(563,4295352363),(564,1085494518152093742),(565,113809990819886),(566,1044962122311065646),(567,13282196226605859799080),(569,96768567074862),(571,34759015656393339046314016),(572,75264524642109965081051183),(573,8486331036855224827951),(574,1035925232282550319),(575,127005405274158),(576,11812298798),(577,63225878470698),(581,11806208973589243494429),(583,1044962122310950958),(585,8523413693231168675886),(589,1035927981262946350),(590,1359918),(591,704545),(594,10537345082),(595,123707273224246),(600,123708078432345),(604,1116992773682626610),(605,702640712747327521),(607,35738087669789),(613,58827831918639),(623,12215066710),(626,112443752355270242096021554),(636,58827899101231),(652,12765664871794137030735),(653,12766074740593524400182),(656,136351656902713),(661,15200626076826045120544),(667,1035945575932575878),(671,15089887040847405711394),(674,2810167),(675,3547451),(678,3318031),(683,3514653),(685,14794739135668052885538),(688,136905372786883),(691,3350823),(699,3547439),(705,3547447),(706,614054529363309102598229131288),(708,3350841),(712,292766414593564689),(720,3547457),(728,126453099315302),(730,136351656132665),(739,3514711),(742,34759864332729216101974071),(744,123616834470152191827386402),(746,3514715),(748,13318999609771288756258),(751,136349979033720),(753,131950657454192),(755,85771169087516),(759,3449191),(760,727942899128487870845396770822),(761,1035951067315855456),(763,9262121066),(766,3416427),(768,1540348728023121984),(775,9150666051476381581446),(777,3506223),(781,113259361861679),(783,8855446079355061403737),(789,131953677172760),(795,1396179110363332663),(812,136904298897592),(818,98967590600762),(823,83572145831960),(842,702645110793838625),(843,12618608887587433807959),(850,203417369329699),(871,113258959781966),(875,9262121050),(877,123154564431968),(880,544971292731113504),(890,136348703965304),(895,1116992773347082290),(900,13960241230),(903,1121520015294005401),(936,136904701403248),(962,1499222),(983,963853891262038105),(986,1121528813870317752),(1021,1639370194860736556),(1022,131951059410991),(1027,1035945575932051590),(1030,132506252337346),(1031,9150621011627119288416),(1037,299615645461891771489036132384),(1038,132506252337230),(1044,1121528812863414441),(1053,3481959),(1060,12281151512),(1062,9150620989088540139584),(1072,436884901942657053),(1074,126448535339046),(1079,873799495061913738),(1081,132506722082992),(1084,126458200187019),(1086,106664977424541),(1091,3514721),(1092,136348435415068),(1096,13429720619805338624043),(1099,9262121024),(1100,10537189434),(1102,1116976274834145337),(1103,101167352152230),(1111,3481903),(1112,1695939),(1116,41210936217151951820151936521968410656),(1118,67707557569739948162424879),(1119,1080977166776803392),(1124,9150593984536427307062),(1131,8302030243598126940214),(1134,9187564039927108223160),(1138,702619820348645435),(1140,886401642377635721902182555727),(1144,1035891143059628115),(1146,1035913683047817277),(1150,927827290380279867),(1152,927784408151613483),(1156,3481969),(1157,100066095317046),(1160,3449203),(1165,1040455773166624934),(1175,13960339651),(1176,1612345298024603689),(1183,977398780709625990),(1184,3481963),(1187,1414193508939948087),(1188,126451555524666),(1189,1121528813870399654),(1190,1035927977571672118),(1194,1035945575864393792),(1196,12987016787981636993041),(1201,1013424829015400495),(1202,109411734719758510718410799),(1205,508942495980429329),(1210,824212062485094428),(1211,100615784054812),(1220,136903694032953),(1231,9150593952648576835612),(1247,1116976276981891161),(1253,132506252337354),(1255,1121528813870391501),(1257,1121523865061089449),(1260,15101296721),(1265,13208413754460270772294),(1270,1121523315976364201),(1273,1121530463808970968),(1274,9187577558973266985127),(1278,8486322008206566809616),(1293,8486466158589753491595),(1298,136347495292971),(1307,114363101438023),(1309,66498742345067553988214924),(1314,123709823770769),(1320,131948911910955),(1326,127008761258150),(1342,136904768413877),(1343,136903694672053),(1355,1008859097048932395),(1364,11437499272096421175334),(1367,10268786742),(1368,1072111691360620170398830813226),(1373,9150666051479267893455),(1376,113259361812527),(1380,1013422628717961364),(1396,1121526065158389941),(1401,1085497267669303441),(1402,123708951314577),(1404,436884901674221593),(1405,1117010365533331514),(1406,9150269683578593550423),(1408,1117015863091470423),(1410,1080981022584717456),(1411,7896134288640320413774),(1414,1008923974476578905),(1424,8855364996965891448886),(1427,14564319433),(1430,927820697337643055),(1431,13208386729564038815782),(1447,9150666051479267508390),(1451,1121530463808970936),(1454,12618117945200271351833),(1462,136903225057464),(1468,12282052632),(1472,927840490828922958),(1478,79170139275311),(1483,100059182391339),(1490,12618608837559453409359),(1509,123155839500384),(1511,123154295685148),(1515,1040438178900009117),(1518,1085481321462112361),(1525,8486466127797655748697),(1530,1117015867252219962),(1532,132506252411025),(1533,132506252443793),(1542,131950724382748),(1553,1121528813870252205),(1562,15101264029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d5418783d7073d 0x194c3b480df00fa 0x12e40c285830176 0x1f639a81a9039e) (w 0x3640ec85450c01 0xa424f839b093a 0x1da439a81a900fa 0xbaa03ec01b0eb6)) (q (w 0x18e3a980d500c6 0x18c0e781a90dfd 0x6c00e873500fa 0x18e00d8763029a) (w 0x18c0c2805f0081 0x20c0e785b50e9e 0x2aa020c01b00c6 0x160c31b8741084e))) (q (q (w 0x743708177030a 0x23d202fc06303d2 0x160c0f4837b064e 0xbd434d407d830a) (w 0x47c31b86c10e86 0x2ac1d283a90666 0xdec02f828b00fa 0x1664309888703d2)) (q (w 0x740c28583031a 0x1b840bd817902ee 0x17e00d80630082 0x1d3a03ec4bf0d6d) (w 0x104041c7f3019a 0x6a02fc01b00be 0xa40318bf5021a 0xa6402f831f093e)))) (q (q (q (w 0x1d3a05dc06303d2 0x17c05280bb0322 0xc54163405f8082 0x29602f80410e8e) (w 0x2aa41fd8bfb13f9 0x160c25581cf02e6 0x6c19185fd030a 0x1134052848b042e)) (q (w 0x6342cc81e906f6 0x5ec0bc81850b06 0x10400e805f0dc2 0xab45fd40a580c6) (w 0x120a05dc7390ca2 0x6142c18aa902c6 0x5dc05280bb0036 0x17c02086e1089a))) (q (q (w 0x20c03181e9003a 0x19d2041c01b0082 0xfec1548bfb00ae 0x28416340578e72) (w 0x15e02b869b013a 0x7402f80830532 0x1fca050c06303d2 0x20c02b80a10322)) (q (w 0x74031804100be 0x17e0d182228083 0x36408081d3020a 0x5dc0a180af08e6) (w 0xec0e7837b01ca 0x7439a87430d82 0x6c031c1850b06 0x1cd4252867503ce))))) (q (q (q (q (w 0xf4c02840838122 0x171c332826f0272 0x574077845502ee 0x129433a843315f2) (w 0xec0e7808308e2 0x743a087350082 0xa742ec846e8107 0x40421f8b2f020a)) (q (w 0x5dc057847301b2 0xdec0728221043e 0x1b04276803b0956 0x1d1c39a87490e86) (w 0x10400d831f0bde 0x1942050c1cf003a 0x8841b483bf0306 0x2840f3815f0cea))) (q (q (w 0x17bc488801b1292 0x13b42558747063e 0x1ce43a186c10082 0x20c34d801d0e6a) (w 0x199427489f2814b 0x10cc20a80ef0722 0x7401d8083014a 0x5ec02f40838082)) (q (w 0xdec07281d30286 0x8d202fc1850b06 0xfa052c12902f2 0xdec072805f043e) (w 0x74255894902be 0x3843a186c109da 0x29418f89110bde 0x1d1c02081850aee)))) (q (q (q (w 0x6c01fc7490e6a 0x64c103837280bf 0x5842508281022a 0x11c422b811308f2) (w 0x17c05dc433014b 0x740e787390106 0x4ac241405f8082 0x7ac27286250ab6)) (q (w 0x98c33b863703c6 0x10dc0c2858309da 0x6a40ce87630d8a 0x20e020831f1222) (w 0x139431280db0ab5 0x1a7421881bd1262 0x8143b0819d0106 0x151c27686c50ec6))) (q (q (w 0x6a421b85ef030a 0x20e020831f1222 0xec40af40cd80be 0x1ac09b849a81b7) (w 0x1a2c43086b1011a 0xec0e787cd02d2 0x79c00e81850a8e 0x10b413e80da81bf)) (q (w 0x17f42f781850a8e 0x24440d484370646 0xb1206dc1e5063e 0x23d44a340e1811a) (w 0x12ac06d868901c2 0x1040c2854709da 0x36e23b81e7003a 0x2c606d80b103b1)))))) (q (q (q (q (q (w 0x6a4066847701be 0x6c02f81850b06 0x2aa40ef8b56819b 0x115c19080d909d2) (w 0x11c401d843301de 0x6142c180cd0036 0x336020801d00be 0x6c06683ed00bd)) (q (w 0x17c3a880ba80bf 0x7425581cf019a 0x75c1e9405f8082 0x1442e687410cea) (w 0xc0c57484a1040e 0xe4415381df0402 0xc8427489f316ae 0x115424780d904de))) (q (q (w 0x73c2198457014a 0x11c425587510076 0x18a05dc01d0082 0x1a6a01fc03f0142) (w 0x60c15483bf0442 0x79c0af82c70cea 0x1cd44a48747007e 0x12ac36087430e72)) (q (w 0x17bc02f84ed003a 0xfe020831f1222 0x52410640638862 0x18942ad812b086a) (w 0x6740de84e51262 0x1b143b182050ec2 0x10dc2f781850a8e 0x2392050c31f1222)))) (q (q (q (w 0x5a434583bf0552 0x2c40f381850a8e 0x6142c1805f003a 0xfc0d480630142) (w 0x1e0a058c04109da 0x28405886c901b6 0x13b401f81a900c6 0x86c1f840b18082)) (q (w 0x2c413087e7021e 0x6a403180a103ce 0x104276801d007e 0x74201fc01b00be) (w 0x11c44e781fb0482 0x73c02f803f0ea2 0x10400e803b0956 0x20c01fc13d0077))) (q (q (w 0xf601f803b007a 0x244402a843100ad 0x7401e8029063e 0x8e420d403f8076) (w 0x244402a8057007e 0x7401e8029063e 0x24fa01ec01b0076 0x1154406819b01f2)) (q (w 0x10cc05d8457014a 0x1d4401d8029039e 0x10401e84710956 0x5c200ec01b003a) (w 0x314042403b867e 0x2cc25d403d867a 0x198c053868a807f 0x2fc05c894a8083))))) (q (q (q (q (w 0x9bc0b5830080ab 0x1184225864f0026 0x1cb44a6831d0342 0x1cbc39287330e56) (w 0x63400e87190e4e 0xc8c2fe831f0bde 0x9bc06940139162 0x203c0d0844b01b2)) (q (w 0x1f2c3e985f30f9a 0x4c14880950f9e 0x4e00d831f0bde 0x232402bc38b0e45) (w 0x10cc0c08abb00a2 0x4e00d8013003a 0x201a028c0f70939 0x1dc03d805f90f2))) (q (q (w 0x11ac3394063806a 0x7c1c58699041e 0x1c9439187270d7a 0x7438c87170e5e) (w 0x18c009802d004a 0x4e00d806300a2 0x4c01488790031 0x74009809f00a2)) (q (w 0x6615086a68027 0xa4402f807b0069 0x1cbc05a8244803f 0x1c6425386990436) (w 0xb6009801d0e2e 0x1434327832d008d 0xefc0ef81770312 0x86c397840b04aa)))) (q (q (q (w 0x1c6400984a70d32 0x6c016801d0e2e 0x11e2198180805b 0xe409a8af5033d) (w 0x3dc0ba8443015e 0x4e0318013005a 0x18c0098051013d 0x102c0024013803a)) (q (w 0x10844858698805b 0x1c944648723069a 0x734205807f004a 0x741798013005a) (w 0xd5a016c433006a 0x4c205802d0656 0xb600d8035003a 0xaec2468495049d))) (q (q (w 0xd619589cb0602 0xa5200fc01f0059 0x297422180af0986 0x10cc236891b0073) (w 0xb400f80f70026 0x10cc01c846c803f 0xa4009806301ee 0x4e00e801f013e)) (q (w 0x82200fc0770129 0x1dc104402d811a 0xbc09182368073 0xc741c3804d074a) (w 0x125c2a687250382 0xb9429f80c301aa 0x85c10c85210c22 0x63423080e301ba))))))) (q (q (q (q (q (q (w 0xd640bf841d0782 0x2e5c399872b0e5a 0x1c9c38e809f0e5e 0x7438c87170d7a) (w 0x28da017c01305e6 0x278c0968123060a 0x17cc3e6817f01d6 0x1d043e787d30f96)) (q (w 0x4c18f85ef0eb6 0xbf4182843a809b 0x97415d826f15ea 0x1da40ce812d0246) (w 0x1cd43b287630ec2 0xc7c2f7818d0c22 0x227405640518026 0x7d40fb80bc80bf))) (q (q (w 0xf1410a82170432 0x18440bf823f083a 0x2d743464063831a 0x1b402f80630f82) (w 0x144012815d0b8e 0xbc03d8095009a 0xf14444405f8026 0x17c3a787f702fe)) (q (w 0x254009804d00a2 0x1360178077005e 0x9d424b82bf0921 0x9ec01583a30eb2) (w 0x1b401188970cee 0x1d74362807b004a 0x1da43b087630eca 0x17f40ae85c708ce)))) (q (q (q (w 0x1dc01780130646 0x1b444e4051805e 0x6a02fc74b083a 0xdc2fb404d809a) (w 0x1063e6806d0082 0x107a031c8990805 0x20e2ef808d0746 0x20c1bb803712ed)) (q (w 0x8e410d8849179e 0x127c036806309f2 0x4c02880950082 0xbc03b802f009a) (w 0xb7c04b8286805f 0x86c430848b07d2 0x16640ae88870aae 0xe1426f4037831a))) (q (q (w 0xc041f9826f0ce6 0x1ccc16b83bb060a 0x1360ae85c7031a 0xbc026831b0e49) (w 0x6a026c01d0e32 0xc8c2fe8035033a 0xbc426875b0ec6 0xdc35b4051809a)) (q (w 0x1bcc3e285df00c7 0x25e04787e30107 0x1d2401a89490035 0x1d3c0478741005e) (w 0xd602683230bfa 0x14dc15d81230035 0x1f343e5812d00f6 0x1ec0d380248143))))) (q (q (q (q (w 0xc0400d80d504de 0xbc45880a10656 0xd404b815d0b8e 0xd6009804d00a2) (w 0xd601a80770099 0x1b6a026c08f0de9 0x13440e805180ee 0xa404f807710f2)) (q (w 0xbcc00e802f006a 0x1cc16a8890805f 0x10bc26b84f105ca 0x14fc10585e90c1a) (w 0x18442bb8911079e 0xc7c10b821903ea 0x8fc20e818d030a 0x85c07e403582fe))) (q (q (w 0x61411f841d0aee 0x17c39a404d82fe 0x1fc02b802480bf 0x1ccc01783330816) (w 0x74392801b003a 0x15dc1c581dc80af 0x2aec5a78185004a 0xccc02b843301e6)) (q (w 0xbfc012407f805e 0xccc3ac838b044a 0xe2c0368680814b 0x1fc03d836d004a) (w 0xc140c285a1014a 0x15c0c6862d044a 0x1da203fc02f0666 0x1fc3a787e30106)))) (q (q (q (w 0x2f7203fc05700ee 0x3941ea865d02ee 0xd6c34181f7089a 0x4b402687cf00da) (w 0x1f1c36c87cd0eb6 0x7403f87410fa6 0x15c01784470026 0x1fe096804c80af)) (q (w 0x1b643e6875b0f9e 0x6a041c01d0f8e 0x5dc042405780ae 0x8fc39783c50656) (w 0x1c7425386990436 0x4c00e87190e2e 0x23405c408580ae 0x258c19d8a44814b))) (q (q (w 0x4c23383c10ffa 0x10cc0798b4f01b2 0x13431540b1805e 0x2ce3d783a3025a) (w 0x2d60e283250601 0x9bc146806d0165 0x1a9402f80b1016a 0x24440ee8345069a)) (q (w 0xc7c01285c70aee 0x2aec5a7815d030a 0x15c2238013003a 0x214017843301e6) (w 0x17e00d80570636 0x1e3c141833100f9 0x1fdc19583010656 0x1da43798a25009a)))))) (q (q (q (q (q (w 0x7402f874f0fc6 0x15c01784470026 0x17e036815480af 0x1dc1c7407d849a) (w 0x8241978708810b 0x17c04681950c1e 0x100a059c07705e6 0x214059873501aa)) (q (w 0x15c04f802f0786 0x8bc35940b5803a 0x2c4020812d097e 0x3cc5a780d9016a) (w 0x2cc20680770866 0x15dc01783c3010a 0x15c04f8013030a 0x27c059831b003a))) (q (q (w 0xbe00e802f00ae 0x129c34c821b047d 0x56c1af851e80af 0x21616484a31846) (w 0x135c4ac805b0001 0xe44097801109aa 0x274c117845109ba 0x11ec06c811713ea)) (q (w 0x221c17982d3113e 0x17bc0c2857702ba 0x4c017831f1222 0x2b40ef87491292) (w 0x1cd43a587470e82 0x4c00e86c10e2e 0xf04109872280b7 0x1cbc5cb872d02fe)))) (q (q (q (w 0x2b6009801d0e32 0x1b433b839d0c01 0x171c3ad807b004a 0x10ac3c240b182ba) (w 0x27d411784dd0416 0x8fc0ef889f01b2 0x15dc05682d3083a 0x2ce0178013030a)) (q (w 0x77c13e83071561 0x41c49882d1034a 0x1fbc040843507fa 0x2cc3ed87e914a2) (w 0x17bc2fe80b100de 0x61418f83230aee 0x16c056801309da 0x13202dc01b005e))) (q (q (w 0x1af4393872f172e 0x111c00e87190e2e 0x19da040c01300b6 0xe2c056c39d00da) (w 0x1d4c3ad8347004a 0x16c040805d0036 0x121c3fd40b1805e 0xb9426a80c101da)) (q (w 0x13742fc860b03f2 0x142c1bc858908be 0xe4c1ce83f90a1a 0xd341c583910732) (w 0x77c0dc807b004a 0x107411f852b06c2 0x13b4009801d02fe 0x15dc0c68611088e))))) (q (q (q (q (w 0xbc18f8911030a 0x178c25f8c0c8167 0x1dc059874b14a2 0x16c040805d0036) (w 0x1d02040c0130162 0x111c00980810106 0xf44002405b80b6 0x16c00e802f05e6)) (q (w 0xadc0ff886e8103 0x10641368a1b08fa 0x1ec1128305125e 0x2c9c1c880770026) (w 0xbc04082f3000a 0xc0c04240b180b6 0x15844a589ed14fa 0x2c9c21980b108e2))) (q (q (w 0x20402d82f3000a 0x158402a4005805e 0x20403b80a080ab 0x20600980050e82) (w 0x2160bb88bd0555 0x10cc4a580d90781 0x1f340968081010a 0x16c00287410eb6)) (q (w 0x1cba002c02f0026 0x7438c871700ae 0x16e3a982ee80af 0x20610d836f0099) (w 0x22c401782ef0009 0x2344ba8050800b 0x14602f807d0122 0x14203ec1ff0e1d)))) (q (q (q (w 0x1400e809f00b6 0xce4006405b805e 0x29c000802b0bce 0x86c0d68849001e) (w 0x4b427c84cb002a 0x15dc02d804100de 0x103403b82f3030a 0x7404f80510146)) (q (w 0x6c009802f000a 0x1404f8051103a 0x1c62000c01d05e6 0x17c2002c01d00f6) (w 0x219422585670192 0x14012895507f2 0x17f43b1819d059e 0xc8c1ee839f0bde))) (q (q (w 0x22fc0108761063e 0x1d743b287550e32 0xb0a002c001003a 0x7a006c001003a) (w 0x1ec00084330926 0xd0c013400d801a 0x18942e881b701ca 0xebc1c3825906ea)) (q (w 0x25341678293052e 0x1cbc39386bd09da 0xd941be872d0816 0x244438b83670b32) (w 0x7419185fd063e 0xa6c13f400f8002 0x17403a811d0022 0x53c1cf800f088e)))))))) (q (q (q (q (q (q (q (w 0x1cb438f8727001a 0x7400280011642 0x175428d400f86fa 0x74007802502ba) (w 0x4603d800f8002 0x4112806d160d 0x39449880c28027 0xdd404c80e706f2)) (q (w 0x1b40d9867d055e 0xc4c1698b810276 0x1e6c21680130632 0x1cec3ce86cd0f2e) (w 0x3c249810b000a 0x17bc0c685990866 0x40088025063e 0xffc3404005801a))) (q (q (w 0x124c0368b0d02a6 0xc3400080250866 0x1418683dd03fa 0x44012818d0bba) (w 0x187c1fb4005801e 0x43cf87e900da 0x3c002807b004a 0x362198492800b)) (q (w 0x4007807b000a 0x7403d8724800b 0x1a0c0fb82cc801f 0x1f4c407806d1602) (w 0x1f2c0b787b68023 0x5742e380010f2a 0x1c940078025001a 0x16000801d000a)))) (q (q (q (w 0x5fc20e898900e5 0x2c8411887330816 0x1cbc38c8001000a 0x3e03d800d803a) (w 0x4e00089010e75 0x43aa80ad07b9 0x560078025001a 0x4002806b1171)) (q (w 0x7e0068095002a 0x2fd41ce82190b09 0x8c403981110372 0xc3420e823f07ba) (w 0x3c012801d003e 0x7e002801502fe 0x1e5c026812d0069 0x7439d87a30d9a))) (q (q (w 0x1bcc16e40278002 0x9c186817f0462 0x54002801f088e 0x227c07880a4803f) (w 0x23f4013c2d308f6 0x77c000873b0ed6 0xae002823f083a 0xfe4232858903f1)) (q (w 0xf7403981fd05ba 0x8fc0dc852b061a 0x6343088361083a 0x4c1ef402f82fe) (w 0x1cec0158219088e 0x6e41b0806f005e 0x8fc44386110aee 0x184c0c68185083a))))) (q (q (q (q (w 0x540bf801f09da 0x1400e800f004a 0x3032007c00d0002 0x1dc2f187c1006e) (w 0x1bac3ed87650e96 0x1a0a006c00d001e 0x107439281f700da 0x1c943bb8026801f)) (q (w 0x111c0414015803a 0x1aa400787d3002a 0x107411f81df0436 0x343a0875b0f9e) (w 0x1600d801d000a 0x1cec00e80130099 0x3600087970d9a 0x1e12007c001010d))) (q (q (w 0x1c940c6862d0022 0x162008c75b003a 0xd9c230861104f2 0x1cbc205872b0e66) (w 0x1400e87170e3a 0x23a43b140158002 0x1d843b483411076 0x7e01280010eaa)) (q (w 0x1a5a013c07b0029 0x2e92015c793077a 0xac13b82b517d6 0x9c012806d034e) (w 0x54000815d0b8e 0x9e03d8336802b 0xefc0c482790c9d 0x129c20586990436)))) (q (q (q (w 0x7438c87170e3a 0x421e8754805f 0x1b5c0b786ce806b 0x14c16980088083) (w 0x1ec01280410066 0x5742e3806d00ee 0x2600a810b0002 0x2241c8898901c9)) (q (w 0x1cfc328834f0312 0x184400087350e76 0x2340204033831a 0x195c47e840e8083) (w 0x25ac32d404d8002 0x104026816f0d4e 0x94019803500ee 0x171c017800900f6))) (q (q (w 0x1400a800102ba 0x7403d872a8013 0xefc15e81c8805f 0xf841ba83970742) (w 0x10c34488f50706 0x1e0400e872b00da 0x1f5437187470ec2 0x6142d080010f36)) (q (w 0xce0ae85d50b8e 0x113c3f3827100e9 0xcc33081890622 0x13b4017802511e2) (w 0x1e6c37187470ec2 0x1400487bd0002 0x5bc3e04009802a 0x1ec0ae80250b8e)))))) (q (q (q (q (q (w 0x24397879f0fd2 0xe2004c001003a 0x2400d4015811a 0x16c41ff80248013) (w 0x17dc03d86d70d9e 0x23412f830500ee 0x15c004402f8002 0x15c0024033800a)) (q (w 0xe60008ac0806b 0x944aa82b10045 0x1d54025865300f6 0x2bec40d40238002) (w 0x1063a78747113a 0x8fc20e821b0881 0x1fda020c04100a7 0x23403680410456))) (q (q (w 0x8c03b820900f6 0x8e00280090066 0x106324804b0099 0x1d543b084b107ed) (w 0x13603d80250002 0x77c11986590485 0x5943594057883a 0x13402b874b01f6)) (q (w 0xcc00480050086 0x430d404d8046 0x28ec0e5850880b3 0x9a422f8ac905d2) (w 0x2c145b68073019e 0x16e12f870f060a 0x1401c821b0082 0x85421181df0ffa)))) (q (q (q (w 0x8c02680590812 0x13404380010012 0x6a011c0090002 0x1a8461a8391069e) (w 0x943b9823f0436 0x1e1c3b5878100f6 0xcc01187530e72 0x2600280010012)) (q (w 0x5dc2908481155d 0x1a6410d83bf06f6 0x7438c8717094e 0x11c0044023800a) (w 0x5c0a040238046 0x111200bc00901ee 0xefc0bb847f0902 0x1c5c25386990436))) (q (q (w 0x24002801d0e32 0xcc00b80228067 0xbaa011c035002f 0x186c019c001036a) (w 0xd60008017000a 0x1b444e8bd700a5 0x8c004841d03be 0x1a32020c017006a)) (q (w 0x234359806d0542 0x6342cc80770bc6 0x1043fb874b0eca 0x20411f40238046) (w 0xd04484817f06c2 0x15c02d800d171a 0x8fc20e821503be 0x7401a817f00de))))) (q (q (q (q (w 0x22bc0028009088e 0x400b80230682 0x1acc52884be801b 0x1d943a5800f0086) (w 0x1400b8023001a 0x42403f8782800b 0x1c743a987390f0e 0x95c12886c90ef6)) (q (w 0x740048447000a 0x1dc04a8010800b 0x2600e8005013e 0x9e41c88ba50055) (w 0x40ae85c7093e 0x74002809f00da 0x27a006c01b0012 0x74002800f80da))) (q (q (w 0x1b400a83768023 0xfc03489d8802f 0x242404580450126 0xa4000801f0682) (w 0x34004801b000a 0x1dc016805e8013 0x3600e8005013e 0xa413c893f07b1)) (q (w 0x3400080770866 0x74002809f0012 0x5e00b8020801b 0x1dc02c802d06ed) (w 0x7404f8009002e 0x26008800d000a 0x1acc036809d0d19 0x243b28077005a)))) (q (q (q (w 0x2600e8005013e 0x3600e8051013d 0x4634a84070715 0x1400482f10019) (w 0x74017809e802f 0x7e0048005001a 0x1dc04680c701a1 0xa4000887d003e)) (q (w 0x1400e809f0012 0xddc04d8676803f 0x5c03e801f0047 0x1404f8009001a) (w 0x14643c14009803a 0x1dcc00d815d0baa 0x1424f80010ed6 0xd441df40058012))) (q (q (w 0x21cc18b40098436 0x740108718802f 0x740cb8060803f 0xc82010c00508e2) (w 0x7ec41482b90946 0xae2388a7d139e 0x148433983ad0155 0x1400e87250e66)) (q (w 0x140a88328805f 0xd6002811b018a 0xba01fc0971099 0x141b480c5006a) (w 0xc3c16b83ba805f 0x1c9438f87330c9e 0x1b401ac001003a 0x3d409b81748083))))))) (q (q (q (q (q (q (w 0xfc1f340038006 0x1254123403f8002 0x494246817702da 0x7dc0f882c101ca) (w 0x17cc34187b70f9a 0x1d6c3ca87d30f96 0x11640208003007e 0x25040178035000a)) (q (w 0x1c8a001c0010682 0x25043968b9703e2 0x7438f872b0682 0xa84345402f8002) (w 0x1ac201fc7490d62 0x1a8a020c663037e 0x1fca021c657037e 0x1ec012808f0792))) (q (q (w 0x1dc00086130baa 0x25943e6402f805e 0x1d043ca87b70be6 0xbc00083411282) (w 0x1ec24940038006 0xfa40c7402f8866 0x19cc34c83ad0436 0x1c5c39287330e46)) (q (w 0x11fc06b804f01ee 0x7408d8369018a 0xd200fc01f000a 0xc000801f005e) (w 0x94464838a8007 0xdc34c8079003a 0x1af439387250e46 0x7e00e87190e2e)))) (q (q (q (w 0xf5c3ac82f9074d 0xbe00087350eaa 0x19201ac07b0195 0x4e000801311fa) (w 0x267c3368685006d 0x19aa022c3ad137e 0xfcc3368681006e 0x1141128411060a)) (q (w 0x634316800500da 0xb4001802f006a 0x1f12022c01f00ee 0x1143f186f300c6) (w 0x1dc016802f006a 0x12fa017c003003e 0x1d043ad86a9152e 0x1dc001802d005e))) (q (q (w 0xd341a54003803e 0x6d41588025007e 0x7e0028bfb07c6 0xcc000873b0e7e) (w 0x1c400f8018805b 0x12ac00082b10026 0xcc19e8429007a 0x140c68599005a)) (q (w 0xcf4214840b002a 0x66001801d000a 0x1f141a481b50049 0xf8c0ae85d50032) (w 0x66001800517f6 0x102c21288d70851 0x7e00284ab003a 0x1b3c2d88afd069d))))) (q (q (q (q (w 0x1dc04680250dae 0x1400082a90452 0x1ec175402d8006 0x60c018402f8002) (w 0x1d1c4a480e502ee 0x20ec0028651113a 0x47a018c3411282 0xd3a019c0010262)) (q (w 0x23d433586a70746 0x6342cc837b0916 0x146434040358066 0x1ec012803503ee) (w 0x166401f84590062 0xbc00c806d0066 0x140c6815d0baa 0xbe001801f005a))) (q (q (w 0x14017807b08d1 0xfaa017c003003e 0x1adc25f8591024a 0x1d3c001801f005a) (w 0x19a400087a30ed2 0x1ada016c019005e 0x1da401680150012 0xc00f802f0e9e)) (q (w 0xc00a801e8013 0x119c17387628007 0x439a87550eb2 0x12c25f8648803f) (w 0xb40968040805b 0xc00f80390086 0x5742a389410baa 0x6400081850682)))) (q (q (q (w 0x5404f40038012 0x27a004c01d0006 0x24001801d00be 0x740078002802b) (w 0x140248bfa801f 0x24001800f0046 0x744854003802a 0x3e03c80248013)) (q (w 0x55a004c06b0011 0xe74054864f0296 0x1c7c0048673001e 0xcd4000801d0e4a) (w 0xfda004c003000a 0x1b3c33785b1073a 0x94000808d001f 0x15200ac07b1796))) (q (q (w 0xcd40368015011a 0x1dc0048003000a 0x5dc01d40098012 0x27c34c821b077e) (w 0x5600e87190e2e 0x9aa00cc00900da 0x6ec182811b018a 0x40b3839d03fa)) (q (w 0x6342ee840d000a 0x1034006807b004a 0x7e00c8009002a 0x2bc06c85f308a1) (w 0xd041df883b02ee 0x1f2c012821b04ee 0x1d6c3a087950d52 0x54000800d00f6)))))) (q (q (q (q (q (w 0x5200fc01f0012 0x1e72016c00900f6 0x5c06c845f165e 0xefc0ef8177015e) (w 0x1d543cd88fd023e 0x1400480010e76 0x7c00183411076 0xbe00082ea802f)) (q (w 0x5742e380010801 0xce08386b08063 0x29fc46e81db0231 0x171c00b8ba50722) (w 0x14004801502ba 0x7c01680250006 0x5401e8022802b 0x640048005003e))) (q (q (w 0x1c8a00ac0030042 0x1a6439386bd006e 0x1c6404f87170012 0x2fe43924017803a) (w 0xefc0be864f002e 0x27c20586990436 0x1400e87190e2e 0x11ea00bc0150012)) (q (w 0x20a428580ff0386 0xcc3574019800a 0x6342cc848b0d56 0x1cea00fc3411282) (w 0x92009c0010026 0x400b807b0872 0x77c00f80308043 0x4c05b80210032)))) (q (q (q (w 0x20ec27680050956 0x1ec01780250682 0xc0048015002e 0x1f4008802e8027) (w 0x4c014849f001a 0x460048003002e 0x1a6410d84490f69 0x7438c87170816)) (q (w 0x416d4013800a 0x44009807b000a 0x32004c0030012 0x44004809f0056) (w 0x6c002801d0006 0x4036800e8007 0x1c005807b004a 0x1ddc001801d0e3a))) (q (q (w 0x7dc5bc40098006 0x1e3c22f839b07aa 0x9400485610206 0x96c12b800500f6) (w 0x1d4c00e871d0016 0x2600187770002 0x171c00e80270e39 0x43b5878102ba)) (q (w 0x3600d80030ee6 0x1254596817715e5 0x1e0c09680670782 0x3641a089410ee6) (w 0x24006810908ba 0x2c38e87390ed6 0xc12b800704a2 0xe8001000a))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h7 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1436,(R u63 Z2385 63),Z3806⟩,⟨Z565,Z1777,Z2697,(R Z3930 u109 109)⟩,⟨Z967,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3112,Z4022⟩,⟨Z1192,(R Z2191 u59 59),Z3578,Z4092⟩⟩,⟨⟨Z158,Z1514,Z2472,Z3840⟩,⟨Z791,(R u34 Z1811 34),(R u126 Z2793 126),Z3948⟩,⟨(R u82 Z1011 82),Z2040,(R u63 Z3235 63),Z4039⟩,⟨Z1235,Z2232,Z3619,(R Z4111 u121 121)⟩⟩,⟨⟨Z288,Z1627,(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨(R u18 Z890 18),Z1866,Z2901,(R Z3985 u93 93)⟩,⟨(R u18 Z1083 18),Z2060,Z3333,(R Z4056 u93 93)⟩,⟨(R u82 Z1319 82),Z2259,Z3718,(R Z4129 u109 109)⟩⟩,⟨⟨Z472,(R u98 Z1735 98),Z2652,Z3912⟩,⟨Z935,(R u98 Z1937 98),Z2969,Z4004⟩,⟨Z1129,(R u34 Z2122 34),Z3496,(R Z4073 u96 96)⟩,⟨Z1395,(R (R Z2302 u13 13) u61 61),Z3762,(R Z4148 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1446 u96 96),(R u63 Z2396 63),Z3813⟩,⟨(R Z590 u11 11),Z1789,Z2710,Z3934⟩,⟨(R u18 Z972 18),Z2016,(R (R Z3119 u123 123) u128 128),Z4026⟩,⟨Z1202,(R u75 Z2200 75),Z3587,(R Z4097 u121 121)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1547 u93 93) u96 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3849⟩,⟨Z795,(R u98 Z1828 98),(R Z2802 u117 117),Z3952⟩,⟨Z1027,Z2044,(R u63 Z3269 63),Z4043⟩,⟨Z1248,Z2240,Z3635,Z4116⟩⟩,⟨⟨(R Z298 u66 66),Z1631,Z2597,Z3896⟩,⟨(R u82 Z903 82),(R (R Z1903 u109 109) u117 117),(R (R Z2909 u119 119) u128 128),Z3990⟩,⟨(R u18 Z1094 18),Z2070,Z3341,(R (R Z4060 u93 93) u117 117)⟩,⟨(R u82 Z1329 82),Z2266,Z3724,Z4134⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1740 98),Z2656,Z3916⟩,⟨Z940,(R u98 Z1944 98),(R u126 Z3004 126),(R Z4008 u117 117)⟩,⟨(R Z1151 u55 55),(R u34 Z2132 34),Z3517,(R Z4077 u96 96)⟩,⟨Z1401,Z2333,Z3774,Z4154⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1471 u13 13) u61 61),Z2448,Z3826⟩,⟨Z671,Z1794,(R (R Z2724 u55 55) u61 61),Z3938⟩,⟨(R u18 Z985 18),Z2021,(R u126 (R u125 Z3208 125) 126),Z4030⟩,⟨Z1215,Z2223,Z3595,Z4103⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z1566 63),Z2512,Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),Z2875,(R Z3956 u117 117)⟩,⟨Z1043,Z2051,(R u63 Z3273 63),(R Z4047 u121 121)⟩,⟨Z1288,Z2250,Z3642,Z4120⟩⟩,⟨⟨Z395,(R u98 (R u65 Z1689 65) 98),(R (R Z2620 u55 55) u59 59),(R Z3902 u93 93)⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),Z2922,Z3995⟩,⟨(R u82 Z1109 82),Z2080,Z3434,(R Z4065 u96 96)⟩,⟨Z1343,Z2270,Z3737,(R Z4138 u121 121)⟩⟩,⟨⟨(R u75 Z546 75),Z1751,Z2678,Z3922⟩,⟨Z951,Z1955,Z3086,(R Z4012 u121 121)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2154 98),Z3539,(R Z4083 u109 109)⟩,⟨Z1407,(R Z2355 u62 62),Z3789,(R (R Z4159 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1502,Z2457,Z3831⟩,⟨(R Z723 u80 80),(R u34 Z1800 34),Z2757,Z3944⟩,⟨(R u82 Z1007 82),Z2028,(R u126 (R u125 Z3212 125) 126),(R Z4035 u96 96)⟩,⟨(R Z1229 u96 96),Z2228,Z3614,Z4107⟩⟩,⟨⟨(R u65 Z239 65),Z1618,(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,(R Z2883 u55 55),Z3981⟩,⟨(R (R Z1075 u93 93) u117 117),Z2055,Z3319,(R Z4052 u93 93)⟩,⟨(R u18 Z1299 18),Z2255,Z3684,(R Z4125 u109 109)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3907⟩,⟨Z917,(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3999⟩,⟨(R u82 Z1119 82),(R (R (R Z2115 u73 73) u109 109) u121 121),Z3488,(R (R Z4069 u96 96) u109 109)⟩,⟨(R (R Z1367 u11 11) u59 59),Z2281,Z3745,(R Z4144 u117 117)⟩⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z1765,Z2682,Z3926⟩,⟨Z962,Z1985,(R Z3093 u59 59),(R Z4018 u93 93)⟩,⟨Z1184,(R u98 Z2163 98),Z3572,Z4088⟩,⟨Z1418,Z2370,Z3799,(R Z4165 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1440,(R u63 Z2388 63),Z3808⟩,⟨Z584,Z1778,Z2699,Z3931⟩,⟨Z969,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3113,Z4023⟩,⟨Z1196,(R (R Z2193 u11 11) u59 59),Z3579,(R Z4094 u117 117)⟩⟩,⟨⟨Z159,(R Z1525 u62 62),(R (R Z2482 u111 111) u128 128),Z3842⟩,⟨Z792,(R u34 Z1813 34),(R u126 Z2794 126),Z3949⟩,⟨Z1021,Z2041,(R u63 Z3236 63),(R Z4040 u109 109)⟩,⟨Z1239,Z2233,Z3620,Z4112⟩⟩,⟨⟨Z293,Z1628,(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨(R u18 (R Z900 u2 2) 18),Z1868,Z2904,(R Z3986 u93 93)⟩,⟨(R u18 Z1087 18),Z2064,Z3335,(R Z4057 u93 93)⟩,⟨(R u82 Z1323 82),Z2261,Z3719,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨Z497,(R u98 Z1736 98),Z2653,(R Z3913 u117 117)⟩,⟨Z936,(R u98 Z1938 98),(R Z2990 u62 62),Z4005⟩,⟨Z1130,(R u34 Z2125 34),Z3498,(R (R Z4074 u96 96) u117 117)⟩,⟨Z1397,Z2329,Z3763,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1452,(R u63 Z2399 63),Z3816⟩,⟨(R Z617 u80 80),Z1790,Z2719,(R Z3935 u117 117)⟩,⟨(R u18 Z974 18),Z2018,(R (R Z3120 u123 123) u128 128),Z4027⟩,⟨Z1211,(R u75 Z2205 75),Z3589,(R Z4098 u121 121)⟩⟩,⟨⟨Z194,(R u63 Z1557 63),Z2488,Z3854⟩,⟨Z796,(R u98 Z1829 98),Z2859,Z3953⟩,⟨Z1032,Z2045,(R u63 Z3270 63),Z4044⟩,⟨Z1251,Z2241,Z3637,Z4117⟩⟩,⟨⟨(R u7 Z310 7),(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3899⟩,⟨(R u82 Z906 82),Z1905,(R (R Z2910 u119 119) u128 128),Z3992⟩,⟨(R u82 Z1103 82),Z2074,Z3384,(R Z4061 u93 93)⟩,⟨(R u82 Z1334 82),Z2267,Z3726,Z4135⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R u98 Z1742 98),Z2670,Z3918⟩,⟨Z941,(R u98 Z1948 98),(R Z3015 u121 121),Z4009⟩,⟨(R (R Z1176 u71 71) u95 95),(R u34 Z2134 34),Z3521,Z4080⟩,⟨Z1402,Z2342,Z3784,(R Z4155 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1473 u13 13) u61 61),Z2449,Z3828⟩,⟨Z687,Z1795,(R (R Z2726 u55 55) u61 61),Z3941⟩,⟨(R u82 Z997 82),Z2025,(R u126 (R u125 Z3209 125) 126),(R Z4031 u121 121)⟩,⟨Z1218,Z2224,Z3596,(R Z4104 u109 109)⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R u63 Z1568 63),(R (R Z2539 u117 117) u121 121),Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z2878,Z3957⟩,⟨Z1044,Z2052,(R u63 Z3274 63),Z4048⟩,⟨(R u18 Z1290 18),Z2252,Z3644,(R Z4121 u121 121)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R u98 (R u65 Z1692 65) 98),Z2630,(R Z3903 u96 96)⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),Z2932,Z3996⟩,⟨(R u82 Z1113 82),Z2083,Z3437,(R Z4066 u96 96)⟩,⟨(R Z1363 u59 59),Z2271,Z3738,Z4139⟩⟩,⟨⟨(R u75 Z547 75),Z1752,Z2679,Z3923⟩,⟨Z952,Z1958,Z3087,Z4013⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2157 98),Z3540,(R Z4084 u109 109)⟩,⟨Z1411,(R u126 Z2367 126),Z3791,(R Z4160 u117 117)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1503,Z2458,Z3832⟩,⟨Z788,(R u34 Z1801 34),Z2769,(R Z3945 u93 93)⟩,⟨(R u82 Z1008 82),Z2029,(R u126 (R u125 Z3213 125) 126),Z4036⟩,⟨(R Z1232 u96 96),Z2229,Z3616,Z4108⟩⟩,⟨⟨Z276,Z1620,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,(R Z2884 u55 55),Z3982⟩,⟨Z1076,Z2056,Z3325,(R Z4053 u93 93)⟩,⟨(R u18 Z1302 18),Z2256,Z3686,(R Z4126 u109 109)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1730 98),(R (R Z2645 u119 119) u123 123),(R Z3908 u109 109)⟩,⟨Z922,(R u34 Z1923 34),(R (R Z2938 u59 59) u61 61),Z4000⟩,⟨(R u82 Z1120 82),(R (R (R Z2116 u73 73) u109 109) u121 121),Z3489,(R Z4070 u96 96)⟩,⟨(R u75 Z1375 75),(R Z2297 u61 61),Z3756,Z4145⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z1766,Z2690,Z3927⟩,⟨Z963,(R (R Z2005 u111 111) u119 119),(R Z3094 u59 59),(R Z4019 u96 96)⟩,⟨Z1187,Z2166,Z3574,Z4089⟩,⟨Z1424,(R u126 Z2371 126),Z3800,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1441 u96 96),(R u63 Z2390 63),Z3809⟩,⟨Z585,Z1779,Z2706,Z3932⟩,⟨Z970,Z2011,Z3117,(R Z4024 u109 109)⟩,⟨Z1197,(R (R Z2195 u11 11) u59 59),Z3582,Z4095⟩⟩,⟨⟨Z173,(R u126 Z1545 126),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3847⟩,⟨Z793,(R u98 Z1826 98),Z2795,Z3950⟩,⟨Z1023,Z2042,(R u63 Z3246 63),Z4041⟩,⟨Z1242,Z2235,Z3632,(R Z4114 u109 109)⟩⟩,⟨⟨(R Z295 u66 66),Z1629,(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨(R u82 Z901 82),Z1872,(R (R Z2906 u119 119) u128 128),(R Z3987 u96 96)⟩,⟨(R u18 Z1088 18),Z2065,Z3337,(R Z4058 u93 93)⟩,⟨(R u82 Z1325 82),Z2262,Z3721,(R Z4131 u109 109)⟩⟩,⟨⟨Z504,(R u98 Z1737 98),Z2654,Z3914⟩,⟨Z937,(R u98 Z1942 98),(R Z2991 u62 62),Z4006⟩,⟨(R u7 Z1132 7),(R u34 Z2128 34),Z3500,(R Z4075 u96 96)⟩,⟨Z1399,Z2330,Z3764,Z4150⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z1469 u61 61),Z2435,Z3817⟩,⟨(R u79 (R u77 Z646 77) 79),Z1791,(R (R Z2721 u55 55) u61 61),Z3936⟩,⟨(R u18 Z981 18),Z2019,(R (R Z3122 u123 123) u128 128),Z4028⟩,⟨Z1212,(R u75 Z2211 75),Z3591,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u63 Z1560 63),Z2499,Z3858⟩,⟨Z797,(R u98 Z1836 98),Z2871,Z3954⟩,⟨Z1038,Z2046,(R u63 Z3271 63),(R Z4045 u117 117)⟩,⟨Z1254,Z2242,Z3639,Z4118⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3900⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R Z2911 u128 128),Z3993⟩,⟨(R u82 Z1107 82),Z2076,Z3388,(R (R Z4062 u93 93) u121 121)⟩,⟨Z1337,Z2268,Z3733,(R Z4136 u117 117)⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R u98 (R Z1745 u66 66) 98),Z2671,Z3920⟩,⟨Z948,(R u98 Z1949 98),Z3071,Z4010⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3524,Z4081⟩,⟨Z1404,Z2344,Z3786,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1500,Z2453,Z3829⟩,⟨(R Z694 u13 13),Z1796,Z2753,Z3942⟩,⟨(R u82 Z998 82),Z2026,(R u126 (R u125 Z3210 125) 126),Z4032⟩,⟨Z1224,Z2226,Z3602,Z4105⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R u63 Z1571 63),Z2541,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R Z2880 u55 55),(R Z3958 u121 121)⟩,⟨Z1052,Z2053,Z3317,(R (R Z4050 u93 93) u96 96)⟩,⟨(R u18 Z1293 18),Z2253,Z3682,Z4122⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2641 u119 119) u123 123),Z3905⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),(R Z3997 u109 109)⟩,⟨(R u82 Z1114 82),Z2086,Z3451,(R Z4067 u96 96)⟩,⟨(R (R Z1364 u11 11) u59 59),Z2273,Z3739,Z4141⟩⟩,⟨⟨(R u75 Z548 75),Z1754,Z2680,(R Z3924 u93 93)⟩,⟨Z960,Z1959,Z3091,Z4014⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2158 98),Z3542,Z4085⟩,⟨Z1412,Z2368,Z3794,(R Z4162 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1508,Z2459,Z3835⟩,⟨Z789,(R u34 Z1802 34),(R Z2778 u62 62),(R Z3946 u96 96)⟩,⟨(R u82 Z1009 82),Z2031,(R u126 Z3220 126),Z4037⟩,⟨(R Z1233 u96 96),Z2230,Z3617,(R Z4109 u117 117)⟩⟩,⟨⟨Z277,Z1623,(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),Z1854,Z2897,Z3983⟩,⟨(R u18 Z1077 18),Z2057,Z3327,(R Z4054 u93 93)⟩,⟨(R u18 Z1303 18),Z2257,Z3697,(R Z4127 u109 109)⟩⟩,⟨⟨Z460,(R u98 Z1731 98),(R (R Z2646 u119 119) u123 123),Z3909⟩,⟨Z924,(R u98 Z1932 98),Z2965,Z4002⟩,⟨(R u82 Z1121 82),Z2117,Z3493,(R Z4071 u96 96)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2299 u13 13) u61 61),Z3758,Z4146⟩⟩,⟨⟨(R u75 Z558 75),Z1768,Z2691,Z3928⟩,⟨Z964,(R (R Z2006 u71 71) u111 111),(R Z3096 u59 59),Z4020⟩,⟨Z1190,Z2170,Z3575,Z4090⟩,⟨Z1429,(R u126 Z2374 126),Z3803,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1442 u96 96),(R u63 Z2394 63),Z3810⟩,⟨(R Z588 u11 11),Z1780,Z2707,Z3933⟩,⟨(R u18 Z971 18),Z2013,(R (R Z3118 u123 123) u128 128),Z4025⟩,⟨Z1200,(R (R Z2196 u11 11) u59 59),Z3585,Z4096⟩⟩,⟨⟨(R Z188 u66 66),(R u126 Z1546 126),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3848⟩,⟨Z794,(R u98 Z1827 98),(R u126 Z2799 126),(R Z3951 u109 109)⟩,⟨Z1025,Z2043,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4042⟩,⟨Z1245,Z2236,Z3633,Z4115⟩⟩,⟨⟨(R Z296 u66 66),Z1630,Z2594,Z3895⟩,⟨(R u82 Z902 82),Z1882,(R (R Z2907 u119 119) u128 128),(R Z3988 u96 96)⟩,⟨(R u18 Z1089 18),Z2067,Z3339,(R Z4059 u93 93)⟩,⟨(R u82 Z1328 82),Z2265,Z3722,Z4133⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1739 98),Z2655,(R Z3915 u121 121)⟩,⟨Z938,(R u98 Z1943 98),(R u126 Z3003 126),(R Z4007 u117 117)⟩,⟨(R u7 Z1135 7),(R u34 Z2131 34),Z3506,(R (R Z4076 u96 96) u121 121)⟩,⟨Z1400,Z2331,Z3765,(R Z4153 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1470 u13 13) u61 61),Z2446,Z3823⟩,⟨(R (R (R u77 (R Z669 u73 73) 77) u93 93) u109 109),Z1792,(R (R Z2722 u55 55) u61 61),(R Z3937 u121 121)⟩,⟨(R u18 Z983 18),Z2020,(R Z3123 u128 128),(R Z4029 u117 117)⟩,⟨Z1214,(R (R Z2217 u111 111) u123 123),Z3593,Z4100⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u63 Z1562 63),Z2511,Z3860⟩,⟨Z830,(R u98 Z1837 98),Z2872,Z3955⟩,⟨Z1039,Z2047,(R u63 Z3272 63),Z4046⟩,⟨(R (R (R Z1286 u73 73) u93 93) u121 121),Z2247,Z3641,(R Z4119 u117 117)⟩⟩,⟨⟨Z379,(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨(R u82 Z909 82),(R u34 Z1910 34),Z2920,Z3994⟩,⟨(R u82 Z1108 82),Z2077,Z3397,(R Z4063 u93 93)⟩,⟨Z1341,Z2269,Z3735,Z4137⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z1746,Z2673,Z3921⟩,⟨Z950,(R u98 Z1950 98),Z3085,(R Z4011 u121 121)⟩,⟨(R (R Z1178 u71 71) u119 119),(R u98 Z2151 98),Z3536,Z4082⟩,⟨Z1406,(R Z2354 u62 62),Z3787,(R Z4158 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1501,Z2456,Z3830⟩,⟨(R Z695 u13 13),Z1799,Z2756,Z3943⟩,⟨(R u82 Z1000 82),Z2027,(R u126 (R u125 Z3211 125) 126),(R Z4034 u93 93)⟩,⟨Z1227,Z2227,Z3613,Z4106⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1617,(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R Z2881 u55 55),Z3959⟩,⟨(R (R Z1074 u93 93) u117 117),Z2054,Z3318,(R Z4051 u93 93)⟩,⟨(R u18 Z1297 18),Z2254,Z3683,(R Z4124 u109 109)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2642 u119 119) u123 123),Z3906⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61),(R Z3998 u109 109)⟩,⟨(R u82 Z1115 82),(R (R Z2112 u73 73) u109 109),Z3456,(R Z4068 u96 96)⟩,⟨(R (R Z1366 u11 11) u59 59),Z2275,Z3741,Z4142⟩⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z1763,Z2681,(R Z3925 u96 96)⟩,⟨Z961,(R Z1979 u55 55),(R Z3092 u59 59),Z4017⟩,⟨Z1182,(R u98 Z2160 98),Z3543,Z4086⟩,⟨Z1413,(R u126 Z2369 126),Z3795,Z4163⟩⟩⟩,⟨⟨⟨Z146,Z1512,Z2460,Z3837⟩,⟨Z790,(R u34 Z1810 34),(R Z2779 u62 62),Z3947⟩,⟨(R u82 Z1010 82),Z2039,(R (R u126 Z3229 126) u128 128),Z4038⟩,⟨(R Z1234 u96 96),Z2231,Z3618,Z4110⟩⟩,⟨⟨Z287,Z1626,(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,Z2898,Z3984⟩,⟨(R u18 Z1081 18),Z2059,Z3328,(R (R Z4055 u93 93) u109 109)⟩,⟨(R u18 Z1306 18),Z2258,Z3716,(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨Z471,(R u98 Z1732 98),Z2647,Z3911⟩,⟨Z926,(R u98 Z1936 98),Z2968,Z4003⟩,⟨Z1126,(R u34 Z2119 34),Z3495,(R Z4072 u96 96)⟩,⟨Z1394,(R (R Z2300 u13 13) u61 61),Z3760,(R Z4147 u121 121)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z1770,Z2696,Z3929⟩,⟨Z966,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3111,Z4021⟩,⟨Z1191,Z2172,Z3577,Z4091⟩,⟨Z1430,(R u126 Z2375 126),Z3805,Z1430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
