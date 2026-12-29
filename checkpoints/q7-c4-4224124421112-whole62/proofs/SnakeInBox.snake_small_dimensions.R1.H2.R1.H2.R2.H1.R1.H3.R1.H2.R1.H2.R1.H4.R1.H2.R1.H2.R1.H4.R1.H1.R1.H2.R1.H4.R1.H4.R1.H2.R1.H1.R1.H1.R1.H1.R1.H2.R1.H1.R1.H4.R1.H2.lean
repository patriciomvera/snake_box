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
private def s2260485 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1414164371881812010) (lf 127558852591782) (lf 117657945423896)) (node (lf 116560313417877) (lf 99135754527527676485877768) (lf 13724904574675183108148) (lf 12214288438)) (node (lf 88859811120682653817520134) (lf 132506252353737) (lf 3309861) (lf 15033172058)) (node (lf 11879702697) (lf 136904298930329) (lf 3309929) (lf 11879702697))) (node (node (lf 13745036271623) (lf 12617973936) (lf 136905372803241) (lf 10469720092)) (node (lf 14563877001) (lf 113813212455051) (lf 136904835801273) (lf 13825065018)) (node (lf 7046897705) (lf 102157552558725185994768402) (lf 3440955) (lf 868453)) (node (lf 63225475784723) (lf 123709890863261) (lf 3178869) (lf 63225475784723))) (node (node (lf 24740957888523) (lf 1646787) (lf 16175177933) (lf 13825761358)) (node (lf 18143888220177) (lf 15906611405) (lf 1056831) (lf 1597530)) (node (lf 58827831861259) (lf 16443416725) (lf 3359055) (lf 136355548954736)) (node (lf 16443187381) (lf 106390194929471084095471648) (lf 3408255) (lf 16443187381))) (node (node (lf 1140957193) (lf 98531217821732469624815622) (lf 132506789224625) (lf 16644333688)) (node (lf 1482915) (lf 53331750412305) (lf 3383707) (lf 13825253454)) (node (lf 1433647) (lf 66526426882073) (lf 3539291) (lf 1433647)) (node (lf 12416639157) (lf 1876195) (lf 123154966773776) (lf 12416639157)))) (node (node (node (lf 1335435) (lf 33539064438813) (lf 62129454243913) (lf 15369175064)) (node (lf 14429659271) (lf 13490512009) (lf 136905641074869) (lf 117659958689846)) (node (lf 100617059360903) (lf 8855378520966094717072) (lf 3408175) (lf 868442)) (node (lf 11879686289) (lf 12765570287955625001034) (lf 3244397) (lf 11879686289))) (node (node (lf 84122371432583) (lf 1507504) (lf 9150634525732254580904) (lf 10469851164)) (node (lf 1286283) (lf 6241755211) (lf 136904768684216) (lf 827450)) (node (lf 12416589993) (lf 14228807874) (lf 3350935) (lf 933989)) (node (lf 63225878437907) (lf 6510338139) (lf 3252619) (lf 63225878437907))) (node (node (lf 95118293082253) (lf 1876169) (lf 1974385) (lf 1335386)) (node (lf 1297089471455658000) (lf 5436465227) (lf 8658034785) (lf 1876163)) (node (lf 1417261) (lf 1540282755513507922) (lf 3490127) (lf 1417261)) (node (lf 9002857885867424759956) (lf 15101296856) (lf 3539327) (lf 9002857885867424759956))) (node (node (lf 114358941221000) (lf 127008023109831) (lf 132506722107568) (lf 13087653934)) (node (lf 1482925) (lf 62128917192777) (lf 3522833) (lf 131955220676686)) (node (lf 11142112670088899674150) (lf 66526963769369) (lf 3473761) (lf 11142112670088899674150)) (node (lf 16711622839) (lf 1892455) (lf 131951059927056) (lf 16711622839)))) (node (node (node (lf 319495) (lf 1548461) (lf 108807456308923179341512744) (lf 10201481240)) (node (lf 1761463) (lf 15638143177) (lf 66528306077753) (lf 15369420854)) (node (lf 6715398561535624495238) (lf 63227757764691) (lf 3359031) (lf 15033213024)) (node (lf 16174686377) (lf 1810525) (lf 3375473) (lf 16174686377))) (node (node (lf 1138699) (lf 614467) (lf 1630362445917470762) (lf 11677319203)) (node (lf 10478164982626875768844) (lf 7315628109) (lf 2007229) (lf 16107044922)) (node (lf 15637881001) (lf 6241853525) (lf 3227973) (lf 15435907174)) (node (lf 7852171315) (lf 6376087631) (lf 3473785) (lf 7852171315))) (node (node (lf 5301739531) (lf 1630279) (lf 70926084153393) (lf 15435874339)) (node (lf 811043) (lf 114363102478534) (lf 3195139) (lf 16107724912)) (node (lf 7315365933) (lf 14564384967) (lf 3424599) (lf 7315365933)) (node (lf 1396149973103861798) (lf 106993846205060452603936802) (lf 95667175669776) (lf 1396149973103861798))) (node (node (lf 15944596496403) (lf 8486466154191170060422) (lf 64329148424243) (lf 123156980039726)) (node (lf 1368103) (lf 114912858316945) (lf 3473689) (lf 123159664394326)) (node (lf 11812593834) (lf 136904298930391) (lf 3162467) (lf 11812593834)) (node (lf 16711622837) (lf 1612345848116297766) (lf 10200834072) (lf 16711622837)))) (node (node (node (lf 13355786375) (lf 4228341815) (lf 132506789404873) (lf 100066027552796)) (node (lf 10330573015638421438472) (lf 58829979639883) (lf 13872528070709319761976) (lf 12214747190)) (node (lf 3288670247) (lf 63228026216531) (lf 3506487) (lf 131956428636256)) (node (lf 1466419) (lf 51133398229021) (lf 3506545) (lf 1466419))) (node (node (lf 1400971) (lf 1663171) (lf 62129722712141) (lf 475171)) (node (lf 14832345229) (lf 13758980237) (lf 16443482301) (lf 13826023502)) (node (lf 58827831877675) (lf 16443449557) (lf 3162439) (lf 16107044970)) (node (lf 7852236853) (lf 53332555735073) (lf 3219847) (lf 7852236853))) (node (node (lf 5301985291) (lf 47834057990151) (lf 13577380161131920359472) (lf 16107462768)) (node (lf 1859747) (lf 1712209) (lf 3449251) (lf 16644595832)) (node (lf 11879686285) (lf 48934106603545) (lf 3391835) (lf 11879686285)) (node (lf 1515577) (lf 827491) (lf 13087408144) (lf 1515577))) (node (node (lf 99516339658901) (lf 7047028807) (lf 1666395090623021106) (lf 11677810734)) (node (lf 56628540203047) (lf 123709085573265) (lf 3522845) (lf 14362165334)) (node (lf 26941189365777) (lf 136904298930389) (lf 3424615) (lf 26941189365777)) (node (lf 9150418326558640242840) (lf 127558852821190) (lf 10201022488) (lf 9150418326558640242840))))) (node (node (node (node (lf 1138823) (lf 1414163272303001642) (lf 127008761233574) (lf 10201284632)) (node (lf 1253511) (lf 14027399367) (lf 13724918087123332661300) (lf 12214362166)) (node (lf 100617059377319) (lf 123709085524113) (lf 3326245) (lf 827482)) (node (lf 97318524493969) (lf 9150593986187843240136) (lf 3391851) (lf 97318524493969))) (node (node (lf 22541666230281) (lf 12617973936) (lf 136904835670185) (lf 123155772080156)) (node (lf 14564139161) (lf 112163810721930) (lf 136905574121688) (lf 14362001466)) (node (lf 11879653543) (lf 102158438002440724053245970) (lf 3473723) (lf 1876074)) (node (lf 32439284424723) (lf 15101304989) (lf 3277173) (lf 32439284424723))) (node (node (lf 24740957921293) (lf 1679555) (lf 16175177901) (lf 14362001443)) (node (lf 53328528777241) (lf 14832738445) (lf 778303) (lf 15033983072)) (node (lf 96218878664843) (lf 9003002018649834406036) (lf 3408207) (lf 16643981426)) (node (lf 12685058197) (lf 106390194929471083827036192) (lf 3441023) (lf 12685058197))) (node (node (lf 82209907429036952849055752) (lf 118211393167559) (lf 132506990739664) (lf 100067235512366)) (node (lf 1417385) (lf 62127843434513) (lf 3227913) (lf 15369617486)) (node (lf 26941189349415) (lf 53332287332377) (lf 3318163) (lf 26941189349415)) (node (lf 136901614297269) (lf 1908965) (lf 9664503824) (lf 136901614297269)))) (node (node (node (lf 1597579) (lf 12685058205) (lf 62129454243881) (lf 126454038577176)) (node (lf 14429905049) (lf 14564335817) (lf 1117027413064843444) (lf 12214550582)) (node (lf 127005875364007) (lf 8855446076609772716176) (lf 3440943) (lf 16107044954)) (node (lf 16174686381) (lf 1558297154291458130) (lf 3309933) (lf 16174686381))) (node (node (lf 110512261243017) (lf 12617973936) (lf 9150666052578913616040) (lf 131951865233436)) (node (lf 1278090) (lf 7315497035) (lf 1121530463204868280) (lf 1876026)) (node (lf 11879653513) (lf 14363025602) (lf 3547567) (lf 1876082)) (node (lf 12081062050) (lf 6510338135) (lf 3375481) (lf 12081062050))) (node (node (lf 918828891648401546) (lf 1745101) (lf 70926084186217) (lf 15033172003)) (node (lf 319523) (lf 5436465223) (lf 8657969249) (lf 15436636262)) (node (lf 3288703019) (lf 1540282755513507910) (lf 3162451) (lf 3288703019)) (node (lf 1499191) (lf 15101296848) (lf 83572547584016) (lf 1499191))) (node (node (lf 114361021636748) (lf 127007486173319) (lf 1085497268139327664) (lf 113261375242286)) (node (lf 1876141) (lf 62128917192721) (lf 3227925) (lf 13825359950)) (node (lf 96768768688294) (lf 123709622509781) (lf 3490145) (lf 96768768688294)) (node (lf 136901614297257) (lf 57731273482311) (lf 9664610320) (lf 136901614297257)))) (node (node (node (lf 581639) (lf 1548445) (lf 108807751456828358694338600) (lf 136349643374616)) (node (lf 117659959230598) (lf 14564270217) (lf 70926621024313) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 47834460741651) (lf 3408183) (lf 15369764960)) (node (lf 132503030800529) (lf 53332555817045) (lf 3441009) (lf 132503030800529))) (node (node (lf 352267) (lf 680003) (lf 1630362445917274154) (lf 11678277678)) (node (lf 10478164998020239958036) (lf 100344827939109294114947084) (lf 1941725) (lf 933946)) (node (lf 1400875) (lf 14832804051) (lf 3260741) (lf 131956831289446)) (node (lf 4094107701) (lf 6376054863) (lf 3506553) (lf 4094107701))) (node (node (lf 3154255879) (lf 47834058006599) (lf 13577380161132188991568) (lf 15436374118)) (node (lf 1368227) (lf 13960339658) (lf 3293443) (lf 933955)) (node (lf 11879686315) (lf 14430134471) (lf 3490135) (lf 11879686315)) (node (lf 1396149973036711974) (lf 106994141352965631956762658) (lf 100065222246416) (lf 1396149973036711974))) (node (node (lf 29139004497941) (lf 1646665) (lf 1666395641519816786) (lf 11677769774)) (node (lf 30239724216359) (lf 123709085573321) (lf 3490073) (lf 14362124374)) (node (lf 11812593830) (lf 123709622509721) (lf 3309923) (lf 11812593830)) (node (lf 12416524441) (lf 1612345848116068390) (lf 10939990040) (lf 12416524441)))) (node (node (node (lf 1368199) (lf 4228341807) (lf 132506789404841) (lf 10469457948)) (node (lf 10330573028833030774804) (lf 50033081278475) (lf 136905641238745) (lf 136351656640566)) (node (lf 3825541159) (lf 50033618214931) (lf 3522871) (lf 15033319520)) (node (lf 32439284441139) (lf 15101305045) (lf 3539313) (lf 32439284441139))) (node (node (lf 1663115) (lf 1728707) (lf 62129722712109) (lf 1335354)) (node (lf 14832607389) (lf 14832771277) (lf 15906611389) (lf 14362001475)) (node (lf 32438747488267) (lf 14564368533) (lf 3211591) (lf 933994)) (node (lf 12685058227) (lf 70925010313249) (lf 3416479) (lf 12685058227))) (node (node (lf 5301985287) (lf 56630151012359) (lf 132507057856721) (lf 933923)) (node (lf 10773348927599370633250) (lf 53331750412365) (lf 3482023) (lf 117661569302606)) (node (lf 15906250925) (lf 53332287348809) (lf 3440987) (lf 15906250925)) (node (lf 31339772813337) (lf 860261) (lf 113259361976336) (lf 31339772813337))) (node (node (lf 117110136348821) (lf 7047094345) (lf 2007157) (lf 131953073193006)) (node (lf 56628003266567) (lf 132505178595473) (lf 3244321) (lf 131955757547606)) (node (lf 62125695688721) (lf 123709622493337) (lf 3457383) (lf 62125695688721)) (node (lf 33539064487979) (lf 127558852821158) (lf 10201096216) (lf 33539064487979))))) (node (node (node (node (lf 1335431) (lf 1414164371814629418) (lf 1908841) (lf 123155503644696)) (node (lf 1499289) (lf 14564270279) (lf 16712114389) (lf 13087719478)) (node (lf 127005338443943) (lf 132506252353681) (lf 3162407) (lf 1876058)) (node (lf 11879702673) (lf 9150562459341049888920) (lf 3457387) (lf 11879702673))) (node (node (lf 40133852274697) (lf 1540280) (lf 9150666052579048063144) (lf 15369207836)) (node (lf 119309428007061) (lf 1679437) (lf 136905574121656) (lf 737338)) (node (lf 12416524455) (lf 102158438020455122562727954) (lf 3506491) (lf 16107044965)) (node (lf 63225878470707) (lf 14832803997) (lf 3309941) (lf 63225878470707))) (node (node (lf 42333143965709) (lf 1679561) (lf 15906480301) (lf 14362632278)) (node (lf 53328528777233) (lf 15906480269) (lf 210015311609918) (lf 1876035)) (node (lf 94569476931722) (lf 1761367) (lf 3440975) (lf 94569476931722)) (node (lf 16443220149) (lf 123709890961617) (lf 3473791) (lf 16443220149))) (node (node (lf 114910844559501) (lf 127007486189767) (lf 132506990739632) (lf 11677417518)) (node (lf 1482921) (lf 62128917192781) (lf 3211535) (lf 126457662455886)) (node (lf 3288719403) (lf 66526963769417) (lf 3375457) (lf 3288719403)) (node (lf 12416639145) (lf 1941733) (lf 15369109520) (lf 12416639145)))) (node (node (node (lf 106663500660870) (lf 1548469) (lf 66528037642313) (lf 10201415704)) (node (lf 1499271) (lf 15638077641) (lf 2039929) (lf 123157516910646)) (node (lf 127005338427527) (lf 1728595) (lf 3457327) (lf 933978)) (node (lf 132503030833297) (lf 1558297154291458122) (lf 3342701) (lf 132503030833297))) (node (node (lf 900812294115631238) (lf 1597507) (lf 59930565173323) (lf 10469916700)) (node (lf 1286173) (lf 6241787981) (lf 2007277) (lf 15435874362)) (node (lf 15637815465) (lf 1744981) (lf 3178821) (lf 16643981413)) (node (lf 12215279778) (lf 6510338127) (lf 3424633) (lf 12215279778))) (node (node (lf 918828892453707914) (lf 1876181) (lf 62129722695761) (lf 15033720928)) (node (lf 352291) (lf 12322848423588720623686) (lf 3162371) (lf 1597546)) (node (lf 7315234859) (lf 1540282755446358086) (lf 3359063) (lf 7315234859)) (node (lf 11437260579666835947558) (lf 15101264080) (lf 85771570872336) (lf 11437260579666835947558))) (node (node (lf 114361021636744) (lf 7896134315035445444742) (lf 64329148555347) (lf 117659421818926)) (node (lf 1876149) (lf 123709085573325) (lf 3375385) (lf 136353267253326)) (node (lf 96768768688294) (lf 136903762043093) (lf 3514795) (lf 96768768688294)) (node (lf 136901614297241) (lf 57731273252903) (lf 136349106503696) (lf 136901614297241)))) (node (node (node (lf 4765048839) (lf 12685058205) (lf 108807751488355205353373736) (lf 10940022812)) (node (lf 1253401) (lf 1663051) (lf 13872528070710125199448) (lf 12214681654)) (node (lf 8486322021408760414342) (lf 63228026200147) (lf 3424567) (lf 126458870415456)) (node (lf 16174686353) (lf 53332555817037) (lf 3457393) (lf 16174686353))) (node (node (lf 614411) (lf 811075) (lf 1630361895557480490) (lf 12214255651)) (node (lf 10478164998020239958028) (lf 14027432139) (lf 1941693) (lf 16643981370)) (node (lf 32438747504683) (lf 16443416787) (lf 3293509) (lf 15435972710)) (node (lf 3825639445) (lf 1843297) (lf 3539321) (lf 3825639445))) (node (node (lf 5301739527) (lf 56630151028807) (lf 13577380161132188991536) (lf 1335402)) (node (lf 1400995) (lf 13960339654) (lf 3326211) (lf 1597554)) (node (lf 12684992683) (lf 118761685926086) (lf 3539287) (lf 12684992683)) (node (lf 12416639143) (lf 125359560868002) (lf 9664151568) (lf 12416639143))) (node (node (lf 46731190542357) (lf 5436416071) (lf 1666395641519816754) (lf 15369355310)) (node (lf 56628003282983) (lf 132505178595529) (lf 3522841) (lf 15369683030)) (node (lf 11745444006) (lf 136903762043081) (lf 3359079) (lf 11745444006)) (node (lf 16711622825) (lf 1612345298024710182) (lf 95667712540696) (lf 16711622825)))) (node (node (node (lf 1630343) (lf 4228309039) (lf 136904835915977) (lf 13087506460)) (node (lf 10330573028832560971784) (lf 58829174300683) (lf 136905641238713) (lf 548922)) (node (lf 7046766631) (lf 63227757748243) (lf 3359035) (lf 136354475212896)) (node (lf 63225610018867) (lf 123709890928797) (lf 3391859) (lf 63225610018867))) (node (node (lf 13624500363) (lf 1859779) (lf 62129722466349) (lf 1335363)) (node (lf 121508719730837) (lf 15906513101) (lf 134156258083004) (lf 14362894422)) (node (lf 58827831894059) (lf 16443482325) (lf 3490121) (lf 16643981418)) (node (lf 12685090997) (lf 106390194929471084095537232) (lf 3359103) (lf 12685090997))) (node (node (lf 1216014781417340934) (lf 56630687883271) (lf 132507057856689) (lf 1335410)) (node (lf 1384611) (lf 53331750412361) (lf 3514795) (lf 13825163342)) (node (lf 12684992653) (lf 66526963769431) (lf 3473755) (lf 12684992653)) (node (lf 66524279136281) (lf 893029) (lf 117657408552976) (lf 66524279136281))) (node (node (lf 116558702772373) (lf 7047159881) (lf 66528306159701) (lf 11677876270)) (node (lf 56628540137479) (lf 132506252353741) (lf 3178789) (lf 14362230870)) (node (lf 11879702701) (lf 136904298930377) (lf 3211625) (lf 11879702701)) (node (lf 11584834534455804051498) (lf 1044962122311188646) (lf 13087473688) (lf 11584834534455804051498))))) (node (node (node (node (lf 1597575) (lf 1548349) (lf 66528037642343) (lf 10201374744)) (node (lf 1761433) (lf 15638012103) (lf 16712114357) (lf 113261912113206)) (node (lf 127005875314855) (lf 8265082710607389065360) (lf 3211559) (lf 15435874394)) (node (lf 16174686383) (lf 51133398278219) (lf 3178861) (lf 16174686383))) (node (node (lf 9740205152083120300038) (lf 1540272) (lf 8855486620552901755048) (lf 126454307012636)) (node (lf 972878684850651272) (lf 5436448843) (lf 136905573990584) (lf 15033172026)) (node (lf 15637749927) (lf 117661972979906) (lf 3522875) (lf 16108003440)) (node (lf 63225610002451) (lf 14832738461) (lf 3342709) (lf 63225610002451))) (node (node (lf 95117487743115) (lf 1745097) (lf 1080994217999302828) (lf 737315)) (node (lf 53328528744465) (lf 1695823) (lf 8658034801) (lf 1597541)) (node (lf 95668988559498) (lf 12617996333166656897094) (lf 3457359) (lf 95668988559498)) (node (lf 16443154581) (lf 123709823844560) (lf 3506559) (lf 16443154581))) (node (node (lf 96766755176584) (lf 127008023060679) (lf 132506990543024) (lf 11677491246)) (node (lf 1876137) (lf 62127843418129) (lf 3457297) (lf 13825294414)) (node (lf 3154468903) (lf 53332287234073) (lf 3440993) (lf 3154468903)) (node (lf 12416639129) (lf 2007269) (lf 9664544784) (lf 12416639129)))) (node (node (node (lf 1105927) (lf 12684992669) (lf 66528037642281) (lf 131951596797976)) (node (lf 1761415) (lf 14027399305) (lf 66528306077785) (lf 12214640694)) (node (lf 127005875298439) (lf 50033618231379) (lf 3522863) (lf 16643981402)) (node (lf 11879653521) (lf 1558297154224275530) (lf 3285391) (lf 11879653521))) (node (node (lf 900812294652502150) (lf 581699) (lf 1630362445917470794) (lf 136349911810076)) (node (lf 10478020867438799912972) (lf 7315529805) (lf 2007261) (lf 868410)) (node (lf 12416524425) (lf 7852433491) (lf 3195205) (lf 16644874360)) (node (lf 1482805) (lf 6376087639) (lf 3449251) (lf 1482805))) (node (node (lf 3154255883) (lf 1026937276964864194) (lf 62129722695729) (lf 1335397)) (node (lf 417827) (lf 114363102478534) (lf 3187075) (lf 16107044931)) (node (lf 7315267629) (lf 14564384979) (lf 3408215) (lf 7315267629)) (node (lf 1396149973103861810) (lf 63229100089443) (lf 10939924496) (lf 1396149973103861810))) (node (node (lf 5570453523) (lf 8486430125394151096454) (lf 64329148555315) (lf 11677679662)) (node (lf 1026919682631073954) (lf 132505178595533) (lf 3408153) (lf 14362034262)) (node (lf 96768768688294) (lf 123709622509769) (lf 3539297) (lf 96768768688294)) (node (lf 12416622745) (lf 1612345848116297798) (lf 85772107743256) (lf 12416622745)))) (node (node (node (lf 1122439) (lf 12684992669) (lf 136905372803303) (lf 95667980976156)) (node (lf 48932092911641) (lf 50033081294923) (lf 13872528070710125068344) (lf 131953610063926)) (node (lf 1384489) (lf 63227623530515) (lf 3473719) (lf 15033253984)) (node (lf 8855234388183685070992) (lf 53332555816989) (lf 3482023) (lf 8855234388183685070992))) (node (node (lf 1155211) (lf 1630403) (lf 1941613) (lf 12215148598)) (node (lf 12684861581) (lf 14832738507) (lf 1810621) (lf 13825065027)) (node (lf 58827026571307) (lf 14832836821) (lf 3342661) (lf 136354877866086)) (node (lf 7852204085) (lf 53332555800657) (lf 3187075) (lf 7852204085))) (node (node (lf 5301985297) (lf 56630687948871) (lf 13577380161132188794928) (lf 16107044899)) (node (lf 1466531) (lf 13893189830) (lf 3350935) (lf 16643981379)) (node (lf 12685025453) (lf 1777753) (lf 3359067) (lf 12685025453)) (node (lf 101167352135846) (lf 1876069) (lf 9664225296) (lf 101167352135846))) (node (node (lf 10182981059645553156114) (lf 5973286983) (lf 1666395641519685682) (lf 126455514972206)) (node (lf 30239724199943) (lf 132506252353743) (lf 3391773) (lf 126458199326806)) (node (lf 1450033) (lf 136903762043033) (lf 3408231) (lf 1450033)) (node (lf 16711622809) (lf 128108608413863) (lf 100065759117336) (lf 16711622809)))) (node (node (node (lf 13356032135) (lf 12685090993) (lf 136904835915945) (lf 117658213859356)) (node (lf 10330573028833030774792) (lf 58829979607051) (lf 136905641107641) (lf 1597498)) (node (lf 7046832169) (lf 63228026183699) (lf 3391803) (lf 15436914790)) (node (lf 63225878454323) (lf 15101305037) (lf 3424627) (lf 63225878454323))) (node (node (lf 15944059559947) (lf 11953940565911115726914) (lf 13429734148748914294828) (lf 1597603)) (node (lf 990895282651824268) (lf 14027432077) (lf 1056863) (lf 737347)) (node (lf 58827026554891) (lf 14832803989) (lf 3375437) (lf 16107061360)) (node (lf 12416622741) (lf 106390194929471084095537184) (lf 3383707) (lf 12416622741))) (node (node (lf 1187857) (lf 98530627489893313900199942) (lf 132507057660081) (lf 16643981347)) (node (lf 1417379) (lf 62128917192783) (lf 3547567) (lf 123159127523406)) (node (lf 15906349229) (lf 53332287348761) (lf 3490139) (lf 15906349229)) (node (lf 66524279021593) (lf 958565) (lf 9664413712) (lf 66524279021593))) (node (node (lf 116560313385109) (lf 7047028745) (lf 66528306159669) (lf 136351119769646)) (node (lf 88859811084653856798556166) (lf 123709085556881) (lf 3260709) (lf 136353804124246)) (node (lf 132503030849709) (lf 123709622395033) (lf 3228009) (lf 132503030849709)) (node (lf 1414164371881812018) (lf 1044962122311188646) (lf 113259898847256) (lf 1414164371881812018))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d162f0817b0ce1 0x1d1e16f83ad0599 0x15d23a4c28b049d 0x16bc28545758b7e) (w 0x182a3a6c5790e97 0x1d3e39b871506d2 0x164a3a8c5af0b59 0x159a3a9c5ad0b5e)) (q (w 0x16b61e185ad0b5e 0x101c24a4755892e 0x13842de84c48eaf 0x1d662df856489c3) (w 0x15943adc5bf0b79 0x1d7e1e1875d898a 0x140228ec5bf0a39 0x8fc06d85350ac6))) (q (q (w 0x1d8e26d857a8ec3 0x1d6c2d5476587ea 0x1d5c3b3c4c50eb7 0x1dae12882d68ed3) (w 0x1d223b6c1270855 0xb523b7c2d5056a 0x16fc2c84771856a 0x1dce26284590b7a)) (q (w 0x5a23bac2a1049d 0xb6416a477781f2 0x1c2c1cb862a8ef3 0x1df62e384c48ef7) (w 0x1dfe26284df0b91 0xd1c3c0c25105a9 0xbac06383c28f07 0xea41d586ee8f0b)))) (q (q (q (w 0x1bc41d787008f0f 0x1dbc16b47878f0e 0x1e2606b800c8edf 0x1e2e14383f70851) (w 0x3ba275c5a909d5 0xdfc1e6478d83de 0x1e4617b83cc8f1f 0x1e4e35e86450019)) (q (w 0x151a3cac56d0ad5 0x64411445478b2e 0x1e6618083cc8f2f 0x14522a4c56d0a91) (w 0x16fc2ab44d989b2 0x2fa3cdc5650aaf 0x147a3cec3a30426 0x1924006451f8b76))) (q (q (w 0x1b0c00646498d82 0x18ec006464d8c9a 0x1e86054879f8d3e 0xe7c1cd82f3049d) (w 0xb3a3d1c3c9079a 0x170c26247a584d2 0x1e9e17683ca8b87 0xdec3d4c24f073e)) (q (w 0x146a3d5c7a306fe 0xe6c127477f8efe 0x1e323d7c39f0f5b 0xecc377478d83e6) (w 0x136c28643b38762 0x1ec6176824e8a1b 0x1ece37a83af0e09 0x1462288c5bf0a21))))) (q (q (q (q (w 0x16bc2a844dd89ba 0x15362df854c8a33 0x154634286370019 0x143a31bc5970b89) (w 0x14642a2450f89be 0x1ed60a181708a8b 0x8443dbc17d044d 0x1a241ae869a8f73)) (q (w 0x4b425247bb8d1a 0x1efe0be80ee8f7b 0x1e3410e817d0cc9 0x18ee31d86ab0d02) (w 0x191637a864501dd 0x140a3c6c52d047d 0x1efa26bc0db09ae 0x147c28945038302))) (q (q (w 0x74c3e0c1ff0f7f 0x61c08581728f87 0x15062df85408f8b 0x15622dfc3010f5d) (w 0x1f262a787c78b76 0xc641a687cb8716 0x1f3e13482d48f9b 0x1eba3e8c26305a9)) (q (w 0xbdc18086b90dc6 0x1a442df86968fa7 0x132c38e45bf8d0a 0x132434d47d5898e) (w 0x1d2c28a47d78d1a 0x1d2e0c582268a2b 0x35c0eb47d98422 0x2f404047db81a6)))) (q (q (q (w 0x9c205ec1c3067e 0x6ec0eb41c3846e 0x9c63ed810b0a06 0x100a19fc10b02e9) (w 0xfca281c237047a 0x19a400643f3880e 0x190400647db8c66 0xf3c38b46418d72)) (q (w 0x1c5426487368fbb 0x44e06981128fbf 0x119c232828d0851 0x40c0c081728fc3) (w 0x171e2b685c68fc7 0x1f5438c84c90e81 0xf8c1f384a48fab 0xa2c14884688fcb))) (q (q (w 0x165626d85948fcf 0x1fa6336835d0cfd 0xc2e123824b0615 0x7e23a9c7530931) (w 0x167a3f5c0e301d2 0x10dc232459f8b5e 0x1a2c07c87068fdb 0x1fc62dd85128fdf)) (q (w 0x323f9c5ab0931 0xa543b547f5811e 0x1b7c1d887008ed7 0x1fe62db84cc8fef) (w 0x1fee06d800109fa 0x125a09bc137027e 0xda424b413f88fa 0x1ffe2dd859c8ffb)))))) (q (q (q (q (q (w 0x133626784cd0001 0x15da267c2830385 0x133c16945778a3e 0x54c0a244cf85ae) (w 0x200e2dd85089003 0x201635a813d0cfd 0x1fdc1d483ad0db9 0x201e17a824e8fef)) (q (w 0x1ff226fc4df0a4d 0x3e41fa452783ba 0x136e26d85168ffb 0x7323a9c75308b1) (w 0x69423c47bf8f7e 0x202e19c848a9013 0x16122cec8030b39 0x48c0b845858b2e))) (q (q (w 0x136e26d857a9007 0x160a406c13d0865 0x203e28985838b76 0x111a408c18f00cd) (w 0x60c0b9445f88be 0x1c541d487068307 0x152e2db854a9027 0x1b6400648158a5a)) (q (w 0x206607881d0902f 0xb5240dc4050945 0x70425e426584ca 0x15e62d78578903b) (w 0xf222d7c26905ad 0xe40b8481f86d6 0x208e19b824e9043 0x118c233812d0851)))) (q (q (q (w 0x209e19c824e904b 0x20a61b5836f049d 0x93a415c51502d1 0x1fc42ac482d86fa) (w 0x1fc601d82d28ab3 0x109a417c4050951 0x20c625184a70262 0x5d2419c12d0951)) (q (w 0x161421948358072 0x20e614282d4906f 0xb423d8c2f30f61 0xbdc167483b85f2) (w 0x20fe11b82d6907b 0x210632483af0f25 0x17ce2fe85f30019 0x1c1241fc239107d))) (q (q (w 0x89a421c6e30762 0x211e1148845837a 0x212607280e9032e 0x8fc00087f90a59) (w 0x1c401280210a5b 0x30404d809f00ea 0x212e3d783ca8ff3 0x1fea426c1bb0449)) (q (w 0x1c3a427c19b0346 0x32428c6ed0762 0xec432040dd81ba 0x4a40fc48538c92) (w 0x93a42ac227044a 0xec434348578602 0xec430148598d16 0xaec1e4485b8bfe))))) (q (q (q (q (w 0x92c1c2885d879a 0xebc36d485f848a 0x1292430c3b30dba 0x55c1124863880a) (w 0xa2c1e448658452 0xebc35248678796 0x20ac0e948698d46 0x19b41d7866e9057)) (q (w 0x1bec1d7870a90d7 0x21be142826c90db 0x1662438c2eb0785 0x4c425348738ada) (w 0x6140b848758946 0x21e617f83ca90ef 0x1d6e262875b092d 0x170243dc75d077d))) (q (q (w 0x13141c4887d8f8e 0x8c0ef809e90ff 0xe2c2ac81ce9103 0x156610c8319034a) (w 0x220e14b829b0a59 0x221614682830801 0xba443c19108c9 0x14b200cc0190512)) (q (w 0x93a144c31b061e 0x11a218dc37f06f6 0xde4416437f880a 0x215e17e8856905b) (w 0x101c1b485ad0931 0x200e40181748b5b 0xefa444c29505a5 0x15aa445c38b0f36)))) (q (q (q (w 0x1dfc0e7456b90e6 0x73c26e85528eff 0x30c054861689bb 0x22360c7822890e7) (w 0x154a447c2130449 0x13122e3c4c50b8e 0x14dc11f45c18b82 0x4be09782288a6f)) (q (w 0x15ee26286370af5 0x18de33d840707de 0x128a448c08b0be9 0x1d641de489388b6) (w 0x15b42a945bd8b7a 0x1d6616c82cc8aa7 0x81444ac4df0b91 0x14ac28d4897898a))) (q (q (w 0x22660ee877e8a37 0xb5a44dc01d06a9 0x764114489d803a 0x22860988228913f) (w 0xd52451c51b03a5 0x20c2137c89b04de 0xdc41e3489b86e2 0x75c00d8112914b)) (q (w 0x22a63cd83c0914f 0xb0616082bd078d 0x120429a85630b49 0x101c1f748ab847e) (w 0xfec09284a8915b 0x21c2fa48af883e 0x107c08383fa9163 0x14c6298823e9167))))))) (q (q (q (q (q (q (w 0xfe41fd801f04d9 0xfe43b68402916b 0x22de20b84a28edb 0x18ce33486330fe9) (w 0x8fa3fac127084d 0x171426245358a6a 0xfd408e84148b8b 0x16f426248b987de)) (q (w 0x205640a823e8b7b 0x13122afc56d0abd 0x1da433d4895912a 0x18de31b86769177) (w 0xef245dc8bb0ced 0x86433248bd8ef2 0x225644a81fe917f 0xe2a3aec75d0781))) (q (q (w 0xf3243ec4c510fa 0xb32460c3cb066e 0x95c3a348c384ae 0x231e1348354918b) (w 0x6aa464c1e9094d 0x34c08841ab81ae 0xc9e11d83268223 0xf52245c3e70915)) (q (w 0x8dc13643d581b2 0xca611d832884db 0xcaa0a2c0d50289 0x34c08a432b8476) (w 0x35e06b81ac822b 0x51a0d6c3e30f15 0x8e4151414781aa 0x111e1f284468547)))) (q (q (q (w 0x109a212c3e30849 0xf8c215442787c6 0x10a61f184288857 0x20023c5c3e71015) (w 0x8dc437480181aa 0x1d5e26387569017 0x1202208c3db0821 0x8bc130448187be)) (q (w 0x104e1ed841284c3 0x120a20ac3db0829 0xf7421f43df87be 0xc961198324887f) (w 0xc8a190c2330641 0x32c08043238466 0x3fe06580fe8203 0xf4a12fc22f04bd))) (q (q (w 0x3441e843d381a2 0x120e0f3868087a3 0x117a293c4c90a4d 0x132c3c2445f87ca) (w 0x18ee0f3863a8f0b 0x21c2330c661102d 0x87c13848178996 0x1f0e10c87c284e3)) (q (w 0x220a066c0cd026d 0x8cc14441378462 0x21be1d4888a8513 0x22d6c4c90b59) (w 0x135400044d389a6 0x6268800089ab 0x36a268c4fd01b5 0x140406d44fd89fe))))) (q (q (q (q (w 0x13fe297823e81b7 0xa0211fc533047d 0x14fc15942818a7a 0x13162e484c48567) (w 0x139a27bc5bb09ed 0x15b427944e78b2e 0xa062b6828089e7 0x13d2274c52b09d1)) (q (w 0x14ac27c44f58a56 0x14062db857089f3 0x1412295c5b70a71 0x16e400045058b6e) (w 0x13fe2dc84fe8003 0x15fa271c5a909c5 0x16a4298452f8b52 0x13f62c784fc8a63))) (q (q (w 0x134a11fc58f047d 0x158c29a44d38ac6 0x135629484d48a67 0x32069c0d30019) (w 0x36400640e181c2 0x35606a800c81b3 0x3206fc0df0019 0x193c00645298c7a)) (q (w 0x14e6329800c8a6b 0x3229ec65d0019 0x1854006453f8cb2 0x15b632a800c8ac7) (w 0x3ba006c5cf0019 0x240774005800a 0x3be31f80ee8013 0xf421e9c23507a5)))) (q (q (q (w 0xf641e943d1846a 0xf461ec83d087a7 0x6b21eac3e107a9 0x8f406c41ad824e) (w 0x8b6116852881b3 0x3ba294c6c70a69 0xaf422f40ef8d92 0x14d6365853888bf)) (q (w 0x14fa29cc6d50a79 0x18742b1453d8da2 0x158e366856c8a7f 0x1562006c5d90019) (w 0x9441674559875e 0x15c614c88c28adb 0x198a2bfc0a90fb5 0x165e10c858f83d2))) (q (q (w 0x16a600480050f11 0x22722dbc29910fd 0x110441245b98546 0x1df42af838c8b77) (w 0x17122e7c2990b93 0x75411446158b0a 0x18fe10782268c7b 0xe32327c2f70795)) (q (w 0x21433146538532 0x2400287da8cab 0x7cc0f7818b0cb3 0x197633a8225044e) (w 0x198c048808510bd 0x154c1a446c78432 0x19d43d646c98efa 0x81c11347ad8cd2)))))) (q (q (q (q (q (w 0x944166487182ee 0x1f263e4834890ff 0xc641c548838716 0x22760ec82249117) (w 0x19d40f881f50cb1 0x232e0bb889e9187 0xd522cbc5970cc9 0x2336186838710fe)) (q (w 0x88a467c7ad0791 0x15341a448d183b2 0x235618c86c891a7 0x4da46bc66d06ae) (w 0x11ec239413784a6 0x236e299858091b3 0xe3a044c0890fb5 0xd5c33c82990f92))) (q (q (w 0x233c1b5866d0632 0x19f43348675049e 0xc641a447c98cd6 0x116246fc66d11bb) (w 0x764248822902ee 0x8940ab819691c3 0x41c0ea88e38452 0x1014203867707f6)) (q (w 0x1262472c67b0cfe 0x12542c885ab11c2 0x239446988e18b56 0xf5433282190cc6) (w 0xc6416c83570cfe 0x93c467836b0cda 0xbe433e86690cea 0xf2c3e482f70cf6)))) (q (q (q (w 0x81c11247c98f5a 0xc643e486c891a7 0xdac33683570cfa 0x19a433a824f119e) (w 0x1f260dd81aa8d93 0x21aa364c6c90cdd 0x19d412783c906d6 0x1b2636487ad0cd2)) (q (w 0x93c3648379119d 0x12a2364c6690cea 0x217436447ad83d2 0x239627a87f8919f) (w 0x1b1e36486c70cc9 0x1db433b840711c1 0x13842a482cd04a2 0xbf414c867b0efa))) (q (q (w 0xf2c33c83d505b2 0xe7c33f86750cd2 0x19bc33586c70d92 0xd5217ec8cf06ae) (w 0x233e12886c7861a 0x10d4217814d087d 0x196633a865891cf 0x19b2191c8150645)) (q (w 0x4c130481591aa 0x16f2474c74704c3 0x48420845bd85be 0xf3c236875b092a) (w 0x162447385c30ea2 0xc5427f85310afa 0x17042c182990b6e 0xa641e7842e8823))))) (q (q (q (q (w 0x22c22bec4370cf2 0xe9c12748eb86d2 0x23ac3f443a5874a 0x114a476c67f074f) (w 0x10bc474874707d6 0x13842c185490b22 0x16321f5c5c10efa 0xc7c296458d89ae)) (q (w 0x10e40a0838f062a 0xf3c12a8453086a 0x4c3b68677080e 0x19ec16f874704a2) (w 0x18c433386730cea 0x982477c2990cfe 0xedc27f82cd0a76 0x48c234436586ca))) (q (q (w 0xb3420d82d907f6 0xd5403d82510cb2 0xc341c7407b8686 0x19b43f488d48687) (w 0xe5c30b834300f6 0x15f412786770b9e 0x12b425984410886 0x165447782990cea)) (q (w 0x160c3be85490b8a 0xf5433285c10f8e 0x1ee33e86790cd2 0xa641db88cd071d) (w 0x119c0ca85d08b9f 0xb34466c2d905c2 0xa641a1835504a2 0x1df42a485c10f8e)))) (q (q (q (w 0xc641c743438cde 0xd0a479c66d11e3 0x17142ca88ef00f6 0xf542c1877d0a92) (w 0x17043e388f30cd2 0x19f433286790532 0x22743ad407b8cde 0x12d4217838f08da)) (q (w 0x160c3e38679086e 0xd0e1ab867d0b82 0xef416e82db0821 0x104610984bc85b7) (w 0xafc23148f58672 0x71c24a80bf080a 0xd5c25e847b0f16 0x185c47a824f0426))) (q (q (w 0xd0c16d8391072e 0x23bc224807b06ae 0x160c2a487950b2a 0x1df42e287510f8e) (w 0x199414c85c30b82 0x19a433e867907aa 0x19c433386730cea 0x1ee337866b0cfe)) (q (w 0x16f21a1c3b5058e 0xe3a1d3c67f074e 0x10d401984d5063e 0x1d1c1b2825b079e) (w 0x18c41ae86790532 0x17042c1855f0a92 0x199c33983950a6e 0x19fc3be834304e6)))))))) (q (q (q (q (q (q (q (w 0x36a019c3a70726 0xfc422c847f0232 0x10ec20383cf0eae 0x15e416f83eb11d2) (w 0x17142ca85c30ea2 0xcc33c829911ba 0xe4c27f85330a76 0xd0c13983a7072a)) (q (w 0x19cc3be85490aa6 0xce33f86310cce 0x99c08cc32906a9 0x99c20c83f88653) (w 0x23b416d86788687 0x199c339877d0f2a 0x44216dc0330cfe 0x654113408b8116))) (q (q (w 0x174430b821306cb 0x19e21d3c0c70186 0x1df42a4855f0b9e 0xfae3f4835705b6) (w 0xf5433b834300f5 0xed416386690afa 0xd0e109865c80f7 0x17d41d388cd0785)) (q (w 0x1df43ca807b0686 0x15f61ea83f880f7 0x154c2c1807b11bd 0xe5c30b877d0b82) (w 0xfac019867b05b6 0x1ee13082cc8067 0xb32019c0330cf9 0x19ba130c2ad0552)))) (q (q (q (w 0x1bc19040338066 0x8a2156c47508e6 0xaa421742db832a 0x14bc2c442a98562) (w 0xfae128834a8643 0xfea297c8eb0cfd 0xf2a2e7c403050e 0x95c1a3465d90ae)) (q (w 0x89405e80a68eaf 0x207e40f865c817b 0x233612382830231 0xf32194c2470651) (w 0x219c17e48e9919a 0x23b618c887c85fb 0x23b4336836f11d1 0xbf41c887af0cde))) (q (q (w 0x19c416386750cd2 0x29a019c67d0066 0x5dc3f640818102 0x1fb623d84a485fb) (w 0x1aa209c8db0825 0x7c088415d82ba 0x129a474c3fb07f2 0x93a477c1d906ae)) (q (w 0x22d21b6c37506da 0x8a21bac3f9050a 0xaec3a448f583ee 0x7dc2544749866e) (w 0x104e08f841291ef 0x6c09281d50221 0x78c25248f987fe 0x167c23948fb890e))))) (q (q (q (q (w 0x23b433e48fd8b86 0x23fe457865891db 0x2406123824b0d91 0x85610a82170cb1) (w 0x85425e84850231 0xe5c30b88f10cda 0x240e128867d0722 0x1d1c2298437071a)) (q (w 0x105c20f867b05be 0x101433882990066 0x157c2a484e10b22 0x241633786790efa) (w 0xe3c0a0831f09a9 0xe541c985370cca 0x10d431886670ce6 0x50436385b68283))) (q (q (w 0x95c12d82550cda 0x19dc1e783ef04a2 0x157c2bc8583120a 0x19f43be85c30b82) (w 0x19c433786790532 0x110c47f431f880a 0x114c13c841289ab 0x19ec16f874708ae)) (q (w 0x199c339843709aa 0x21fa209c3e9091a 0x135623183f905b2 0x944481812507fd) (w 0x104c26a867b0e8e 0xe5425184a9090e 0x6942c743ff8726 0x128c254847b08ea)))) (q (q (q (w 0xffc33b83cf0cca 0x16442a4855f0b3e 0x19f4270877d0b86 0x19e414c866907aa) (w 0xc7c01986710cde 0xffe26a867a863f 0x19e414c831f0b91 0x464336431f8cde)) (q (w 0xf22209c25104ae 0x19a433a84d58f5e 0xcc20e831f0b1f 0x1df42af88f08b6f) (w 0x19e433782990cfa 0x9443ac88a490ff 0x19b419488f90f5e 0x19d43be854910fe))) (q (q (w 0x19e414c866907aa 0xc7c2db84a90cde 0xc8421f45b78066 0xabc226814d1172) (w 0xfbc217843504f6 0x15242bc8583059a 0x104c3be85c30b82 0x24042db8677079e)) (q (w 0x19cc33c8299063e 0x19f43378033091a 0xabe10a84bc84f7 0xe441cb84370c2e) (w 0x164416f85bd08a6 0x105c20f84e10cf6 0xd5c33784050936 0xffa18fc03304f6)))))) (q (q (q (q (q (w 0x94432c8747088a 0xdb447d83f91166 0x9ec01986750cd2 0xc863be8549063e) (w 0x154c13d835711bd 0xffe33e866f0efa 0xb3433d82d908d1 0x23a412881230e8e)) (q (w 0xffc19083f907f6 0x19a41ea877d0a92 0xa6433c431f863e 0xc7e338866f063e) (w 0xefc2de83a70cf5 0xffe18c87568643 0x13842b283210ce1 0xffc33683770bea))) (q (q (w 0xc7c33b877d0aa6 0x9ec33e866f06ae 0x9540a043218066 0x96e1e7829904b6) (w 0xfd416e80110281 0xf3c190825b059a 0x15e42c186790532 0x170c2e085490abe)) (q (w 0x19c418f86770efa 0x235a12dc67d0cde 0x9ec019825b06e2 0x23a2019c66f0cfa) (w 0x1404268425b915e 0x156c28c878284f7 0xc7e13483f885bb 0x21ec190c8730c65)))) (q (q (q (w 0xd5c33883770bea 0x19bc1ab867d102a 0x19dc1e783ee8827 0xb3c3d2855b84a2) (w 0x231c2ad83548b6f 0x1224253455b861a 0x18ce24288308913 0x16dc14a855b0711)) (q (w 0x19640a484d68ab7 0x198c20481eb0a6e 0x118c0cf81a50cf6 0x199c33984ad0cca) (w 0xa9424384050c62 0x11d4127811d062a 0x94413183f508e6 0x121433b8119079e))) (q (q (w 0x128c254831f08f6 0x19e41ea855b080a 0xcc33586750cd2 0x167c2bc877d0abe) (w 0x18ca08ec67d0b86 0x3f433141eb848e 0xf0419088b081fb 0x47416c84e10aca)) (q (w 0xf7a08ec6710826 0xc5623984790362 0x47608e88ed0cd9 0x7b625481ed04b5) (w 0x115a08ec11d0cdd 0x3142e8425b8ad6 0xda404485f48827 0xcc3e7866a8113))))) (q (q (q (q (w 0xc0488110895b 0x100c09382d70546 0x474134876d05de 0xf5418f84ad051a) (w 0x19a433a80330cd6 0x17d4001808a895b 0xe22044c3690112 0xb4c18c829505ba)) (q (w 0x22e33780330cd6 0x155c1a3876b0711 0xb641de85650a9a 0x19ac33783190116) (w 0x1fa433e866d0066 0x22e08e8671095a 0x13fc00a853b04bd 0xba4172847d07e2))) (q (q (w 0x19ec31b88bb080e 0x19dc01986670ce6 0x10ba16ec5c30af2 0x2094256c4371112) (w 0xb7433a82d504c6 0xf3c019866b077a 0x17042c184e10aca 0x23ac1a2867f0cee)) (q (w 0xef2131c67d0cfe 0x159413182d911d6 0x10c2131c67f09c2 0x36c21d84550296) (w 0x12641f885330236 0xba4172847d08fe 0x19cc33d88bb080e 0x16441e786310cce)))) (q (q (q (w 0x170c2bc84e10b56 0x52e33b85c10b06 0x19b43f483eb1179 0x1594019866b04c6) (w 0x19e43be855309c2 0xb7627f853a84c7 0x474338808b04c5 0x84410686588117)) (q (w 0x98e0f48224823b 0x892190c3211121 0xadc41143eb83ee 0x14ee0ec81cc89ff) (w 0xe0a2adc2ef100d 0xb5a1c1c2450496 0x106c44345b78076 0x3141a186168c67))) (q (q (w 0xc7a1a1c3a70bea 0x106c04443a7882e 0x226134831f0806 0xb5a3a3c2510ef1) (w 0x22433f475784d6 0x1de41e14089874e 0x1d6613582d4874f 0x19ac2708565074d)) (q (w 0x19ac33882690066 0xfba1d3c66d0066 0x50422683f1002a 0x52c18a8387085e) (w 0x1df42af8677079e 0x15e42e087ff0b06 0xba429985a50b86 0xe4c33386730cf6))))))) (q (q (q (q (q (q (w 0x19e40458671072a 0x19c427085650786 0x101425684628297 0xb6416a825107de) (w 0x15942c185790786 0xf3c27085c10b86 0xe9c33b814b0cf2 0x19ac338866f0cfa)) (q (w 0x754253414b8066 0x1db4093801b0222 0xfe40448119066a 0x9a446383290806) (w 0x3f2044c3570cea 0x11cc1c381410122 0x101413e84a308f6 0x18dc1f783f50cfe))) (q (q (w 0xf3c1ab808b0ce2 0x1ffc2c1877d0abe 0x19dc2e185790b82 0x101c3638314866b) (w 0x169412f801507e2 0x9dc3c685330a56 0x19cc33d833504a2 0x22c1c983950cce)) (q (w 0xd5c019866d0ce2 0x15e42e087ff079e 0xaba13bc6770b86 0x14bc24288751126) (w 0xb5417782f5049e 0x185c1c886750cd2 0xabe1ab866f072e 0x123c239838711cd)))) (q (q (q (w 0x14cc2c0858b1172 0xabc12883ef04fa 0x1ffc2bc82770892 0xf3c2e085c30b06) (w 0x19e41ea80890cee 0x19cc334866d0296 0xe54019866b0cce 0x22c337867d0726)) (q (w 0xa443b640898ce2 0xec151414b87f2 0x19f446a866e84ef 0x10b41c742af8112) (w 0x157c3ff8453062a 0x13843be85c10b22 0x19c404583930cf6 0x7b420b84050cf2))) (q (q (w 0x7b633e866907aa 0xf3c2e087ff0629 0x16940f686770cf2 0xd6c1af85330bea) (w 0xd5c1db835d0fd2 0x2241a28319055e 0x19cc33783950726 0x19f404586710cce)) (q (w 0x205c2b584588113 0x9a447941ed85d6 0x157c16982d5052a 0x19bc019866b0efa) (w 0xa8c3ab42af8cfa 0xcd617880a90fb6 0x122c32c815b0979 0x89c0fb81ef03e6))))) (q (q (q (q (w 0x31c2fa8213044a 0xe4419a85d10616 0x19bc1cb8617055e 0x19ac33880890116) (w 0xc8407e42af8066 0xc64204866d0282 0x9441c783ef07ea 0x19ec16982d5052a)) (q (w 0x170c2bc877d0abe 0x19e41e785c10b06 0x19c4044808b0cee 0x1f6a07ec0330cd6) (w 0x3f417880a90b72 0x19bc1cb86170cfa 0xcc335808b0ce2 0xc641a340fd855e))) (q (q (w 0x19fc20384588283 0x89411381f702ee 0x174406385f50426 0x19dc270859101fa) (w 0x185c04483b9055e 0x19c4045866f072e 0x1d9c24c40fd8cf6 0x12f40e380be855f)) (q (w 0x6340c982150cb2 0xa8c22082b908ce 0x3f417d82d30fe2 0xe4433783970c2e) (w 0x19c4019866b0116 0x22407e83430ba2 0x1ec441c40898ce2 0x3f61be884a8117)))) (q (q (q (w 0x19a433a89010f51 0x20e404480330cd6 0x19ac04489010f62 0xf3433486750066) (w 0xcc33589010f62 0xce04486690cea 0x892044c29505a1 0x4b4250818d823a)) (q (w 0x8920c9c46708c6 0x71e22184b51186 0x19ec264867f0326 0x121c25341938996) (w 0x19640c988c3042b 0x119c231812d0316 0x19ec264867f038e 0x121c25542b98996))) (q (q (w 0x110c0c888c30cb2 0x88a17dc46308d2 0x11842508421023a 0x196424384bc8617) (w 0x1194443818b023a 0x19d433487490616 0x474113430b838e 0x230a190c4610842)) (q (w 0xc8423284a90316 0x19fc15c81c70616 0x19c4265867b0992 0xc8624384a48573) (w 0x19a407ec0fd0799 0x131c33f82b90cea 0x4b411443358066 0x128424d84bd023a)))))) (q (q (q (q (q (w 0xffc2a285708687 0x19e41ea88b50cee 0x19f4336866b0cd2 0x1d2415e8343068f) (w 0xd5c145882d06e2 0xd0e16c86750cd2 0x19ec263867f0b1e 0x12bc1e443878066)) (q (w 0xcc263867f0946 0xcd41a18387051a 0x19bc33d84c70cfe 0x212a19ac0330572) (w 0xd0e33a86690522 0xd0c23184b30795 0xcd401982b9079a 0x12f4450811c8687))) (q (q (w 0xdac1a3846108b6 0xe6c16c83570672 0xc0433a866910ae 0xd0c42b839b0792) (w 0x19bc33a8669066a 0x80215cc0330572 0xc2c0c9433589be 0x132c33d84c90cfe)) (q (w 0x230c10a86588327 0x71c21084670316 0x47425e42fb85f6 0xfba0e3c1c710ea) (w 0xd5412881cf09b6 0xc2c2ac866c8617 0x7a41e78663034a 0x19e4332840503b2)))) (q (q (q (w 0xe4425184a70cfa 0x22dc33b81c70666 0xbbc17a824f090a 0x19fc33d819305f6) (w 0x19d433484c90996 0x64e15c866f0066 0xdf441687af0f4d 0xae433a8669038f)) (q (w 0x19ea17ac1930ce2 0x19fc15c84c70c9e 0x64c338803305ea 0x19ec17b88390f5e) (w 0x19a417a867f098e 0x19c415c80330cea 0x19a433a87a30326 0xce0c986710572))) (q (q (w 0x12a20c9c2ed1059 0x12e411342b983ea 0xbee0e0822485eb 0x96e175825b102d) (w 0x75a185c1c50949 0x2342bf43438356 0x10aa1a3c2190cc6 0x12621c3c291025a)) (q (w 0x77e260840f03be 0x1304174840d08b1 0xe9e04385f685d3 0xed434d87bb06d2) (w 0xee60c28172876f 0xbc616b82f10545 0x93a1ffc0a90aa1 0x15421cec3a1073a))))) (q (q (q (q (w 0x5b2216c6910012 0x142164453830e 0x1de03b809c885b 0x276401811502e9) (w 0x11ce0a083190f95 0x5d2247c18702e5 0x125224dc1731002 0x15343f944958ea2)) (q (w 0xad615a82a28943 0xf2a216c6910859 0x7cc11444ad85f2 0x892297c18f09b7) (w 0x15ae105854583de 0x8922bfc1890c7d 0x4ac00c45818416 0x10b200cc06900d6))) (q (q (w 0x4522c5c20f0416 0x15c343458f824e 0x18de082816c8b4b 0x18fe34b82e30ba5) (w 0x193e12887cd0d31 0x10141ab88f7076d 0x1b1e2658459077a 0x155c2ca856505be)) (q (w 0x1a1c14c838d0aba 0x5c40bb864f05ae 0x15422aec3970752 0x5dc363464f8fe2) (w 0x13842b288f50b22 0x18642ae86630436 0xffc01d80390d02 0xd7c2fb80830aa2)))) (q (q (q (w 0x1a622aec4cb076e 0xef42b2854d11ba 0x157634a84cb0aba 0x1b1e0f781f30859) (w 0x8023abc0f102e9 0x10dc2184767840e 0x38c0bf87e08ed7 0x1de6047864c82ff)) (q (w 0xc3c1c01b0935 0x45407181448f4b 0x27401c849b013a 0xb5c15a82d48f4f) (w 0x5d401c849a856b 0xb5c134809c8f53 0x19343e5c03b0072 0x1fdc3c387a50122))) (q (q (w 0x35406981748f4b 0x2443e586488f9b 0xea43fb86ef011e 0x19221d5c7a50756) (w 0x1fdc13485b7011e 0x49c08847a58f0e 0x1e1a3e7c3f90806 0x1d9c11347db8122)) (q (w 0x596261817702ca 0x5940b4813d0e11 0x143428f86a50986 0x7640e885170a26) (w 0x1f8633780f90986 0x81c3e181a50e19 0x3e435287e1044a 0x1e9440987db0d16))))))))) (q (q (q (q (q (q (q (q (w 0x1c6a3d2c3ab0cde 0x89410387c3034a 0x1f863d283a90d4e 0x1c5c09e816502d1) (w 0x145c289850d0a3e 0x1a9c3f081d903a2 0xea433880f90986 0x1c5a0b2c3ab0f4a)) (q (w 0x16dc3bc43ab827a 0xea43c387f704d2 0x59434647878f4a 0xea43c388130fb6) (w 0xeac35341658f4a 0x1e1e3df81fe8757 0x1f3a3d2c2690805 0x3d43fd47bf84d2))) (q (q (w 0x5ec2ea40f581f6 0x5a402980cc81f7 0x1f9439747db8986 0x8bc16e825e8fc3) (w 0xb763ff847684bf 0x73223bc50f02d1 0xc7c38f47e9834a 0x1fea3f9c3e107c6)) (q (w 0x1d823fbc23507b2 0x1cfa403c47d08fe 0x2343c9481385d6 0x208e0018092902b) (w 0x1e260eb808d0f11 0xfea425c0f90e29 0x3c40b44873882e 0xdfe16c837e90ff)))) (q (q (q (w 0x218416a801d1081 0x71e0e387a29083 0x64168488982ca 0xb0e41682b70586) (w 0x210417685b90c91 0xb460b283af10c2 0x5941e481930795 0x133421e84d08b73)) (q (w 0x84039807108ae 0x1fe404f809b05ce 0xbcc0e142e7897e 0x1fe60b282d305ae) (w 0x1ec422c833d1035 0x1c3c2dc83cd05b2 0x59425f835706c2 0x21841d786c10f66))) (q (q (w 0x7a40c984a89037 0xe6c3b384bc9083 0x125c23d8709027a 0x101421b88410e1e) (w 0x1ec4434845908ae 0x16cc41187f105b2 0xb9c27684f30a3a 0x59426184bf1036)) (q (w 0x1afc32387030f66 0xb4404a80310d82 0x5ec06083af10c2 0x4283810085cf) (w 0x1cc03880210fb6 0xd8404d809f0e12 0xebc35f86470e06 0xcf425340218182))))) (q (q (q (q (w 0x16e40f480738326 0x1ec41f480210e1e 0xec3f881cb0ff2 0x166c28784f51046) (w 0x1b043d9816505ce 0xb4404a80310006 0x860bd83af10c2 0x20b2039c0730f61)) (q (w 0x1cc1e682d30542 0x21843d981650b72 0xa86091834280e7 0x8a447182e781ca) (w 0x1cc38781dd0d16 0x1b04224802103b2 0x17c1688161075e 0xcdc14287748043))) (q (q (w 0xb541e683cb05a6 0x1262039c16505ee 0x220420784f30b66 0x7640f4870f06c2) (w 0x208c47183af097e 0x17c0608021022e 0x1b04039886d02c2 0x218416880950f66)) (q (w 0x6441d4021875e 0xdc01085df05f2 0xebc0b280950076 0x1eaa00cc86105a2) (w 0x21840b280218d82 0xebc00c86030f66 0x6405486208033 0x8200cc3af05a2)))) (q (q (q (w 0x21840b287b3075e 0x208c19f81c28043 0x1ce00185b70072 0x1cc324801d0569) (w 0xebc00c886b0042 0x66430816505e6 0xb543f8801d0c91 0x6643083af0032)) (q (w 0x8601f80430ff5 0x116201fc3cf08e9 0x212c346409585c6 0xe5c454838c8387) (w 0x17aa168c4c30982 0x1429c4507830a 0x122d9c72b0012 0x16ca35fc18102fa))) (q (q (w 0x1e7a3b3c18102fa 0x1dd63558009000a 0x1f6e2a882190f3d 0x1fe635282190d15) (w 0x198a3fdc21d117d 0x79c3fd84830436 0x206e0aa81708907 0x5b241dc2270906)) (q (w 0x2400280d501a6 0xc64437416d81de 0x79c41d86c69083 0x1dd440d82269077) (w 0x7bc241883b0432 0x5f4331448383e6 0x79c10c821b0d8e 0x9b2241c4830c76)))))) (q (q (q (q (q (w 0x944201426d8b9e 0x5fe221817e8c77 0x4a441dc12502e5 0x4a4092816a9097) (w 0xb8417586e890d3 0x13040bd825a90d7 0x30c2fa486d8986 0x215c234486f8c2e)) (q (w 0x16b617585ac9123 0x16b2449c0570d41 0x19dc338867b018e 0x16b633f85f50ba2) (w 0x22963ba82190859 0x5ac0a1808f0fb5 0x7c40fa88a502fa 0xe5c30d48a98122))) (q (q (w 0x5f43da48b18d4e 0x22a400d88a50fb6 0x22a604881f103ea 0x1fec2cb821b0d01) (w 0x15f2454c0911152 0x15f63428351070e 0x21741e683290611 0x23942b7457d8afa)) (q (w 0xda41688785052e 0x1a1c171857d0d1a 0x1a0c26181150b5e 0x1a5c34d86350d1e) (w 0x5d430c85d30182 0x5c43fc8187030a 0xc401c803b10d2 0x76404783ff0fb6)))) (q (q (q (w 0x198c45484830bee 0xc610c80910436 0x5cc092884503f1 0x22a404886810ff6) (w 0x1d82168c4830062 0x1acc21c843b027e 0x1d4417481df0d5e 0x96c2b485670b2a)) (q (w 0x7e435881af0f0a 0xb440bb8129030e 0x1a740ec84c30982 0x1a043fd86390d52) (w 0x22a435a83690122 0x4fe24180310bf2 0xc0435684070d61 0xf241e687af0652))) (q (q (w 0x12f2168c6ab0d3e 0xf2c0fc82bd037a 0x20a41fd87af024a 0x1a7c16883d506de) (w 0xaf620286b50d56 0x61c40f839b1121 0x1ab420386b105d3 0x125c202847b057a)) (q (w 0x120c0ec84c10932 0x22a435a86ab0d3e 0x24401886810ff6 0x7043c582d08afb) (w 0x1ac420386ad057a 0x1aac34f840505d2 0xa6416642bd8d6a 0x94435082e3059b))))) (q (q (q (q (w 0x1abc1ea83f9063e 0xb4634f84c30ff2 0x3c404788350fb5 0x1fec35783cf07e2) (w 0x1ab435985750d02 0x1fec17486b105a2 0x150434f86ab0d02 0x10ac1c3832885a3)) (q (w 0x6f41138187084a 0xaf4168813103f2 0x1a043fd88a90906 0x16ac168c0910062) (w 0xc409f86a70afa 0xf3446687ae85d3 0x1a9c17483570792 0xc4355869f027e))) (q (q (w 0xf241ab8498827f 0xaf416883a30b56 0x22a435a81d90982 0x30430d86810ff6) (w 0x17e409f80c70d4e 0x4fe04880310906 0xe841e582bf017d 0x23c410879e857b)) (q (w 0x1fec09f85d5030a 0xc604880310d02 0x4fe0f881f50009 0x179a15fc0570ba5) (w 0x130c44142d180ae 0xe861e7869285d3 0xa2614d82970511 0x3ba14bc10d02e9)))) (q (q (q (w 0x7d411444258302 0xbfc181824e8a83 0x1e1600d81728afb 0x129425382910fe9) (w 0x1fe616f83c08feb 0x49609281230455 0x121c25e81bd0949 0x1fee148842a8457)) (q (w 0xfea422c13d0861 0x85c25e4869883e 0x7a40eb4217874a 0xf3c3b285c49107) (w 0x172610d85c88ecb 0x22a635a83610bf1 0x22ce34d83610bed 0x7c4216817d05e9))) (q (q (w 0xa3425484a303ea 0x10b217ac3cd0792 0x21d425381f10f72 0xf2417a824f067a) (w 0xbd6342869110ba 0x71409681570859 0x129c25482250452 0x1a341af86890062)) (q (w 0x86c331835705ea 0xa3421548758432 0x55c106842c916b 0xc411282290302) (w 0x17dc43a88b30d12 0x21d610c821b0cc6 0x5ae11481d502d5 0x5ac0c381850611))))))) (q (q (q (q (q (q (w 0x205403988b38072 0x1cc3e648b78122 0x2ec05548b9907e 0xf3404688b91166) (w 0x2ee1ab83c910ba 0x22ce2f983610cc1 0x7a41848073011a 0x89c1128187030a)) (q (w 0x21d404888b70176 0x1ce1ab885d079a 0x89205dc14302d5 0x5ae0f08143841a) (w 0x1afc00488b30c89 0x894114815702d6 0x5f405d48b78492 0x22cc3c940bb8012))) (q (q (w 0x22dc0f0808d0176 0x92414680910f5a 0x21d41ab83cd00e6 0x22de069878880e7) (w 0x55c35f80ef0012 0x129c1128229038a 0x181245cc1e90fca 0x1c7245dc35d06c2)) (q (w 0x22ee45d861306be 0x180245ec0910dfd 0x24445fc6f106d2 0x1cc45c88bb117a) (w 0x8a2039c87506ae 0x1f8c03948bd83ca 0x22fc37f407390ea 0xa1c13748bb9176)))) (q (q (q (w 0xd7c30648bf86aa 0xd7c38d48c38e2e 0x84411148d58c22 0x111c25e48d782fa) (w 0x19b246fc24b0736 0x19fc1b088e58122 0xf34127828d0f5a 0x19a41ab890110ba)) (q (w 0xd7c47246698cea 0x1cc2fa86690ce2 0x1ce10d84c110ea 0x10b40e284a7076d) (w 0x8941ab80850d1a 0x120c114817d0302 0x1cc10c821b0caa 0x614147802c876f))) (q (q (w 0xf2411480bd0302 0x19542418083079a 0x86410d8357076e 0xc6c3cc407380e6) (w 0x49c0b943b7848a 0x158a32ac12d024f 0x7c4391813f0012 0x12a445d466983ea)) (q (w 0x20fc32044a986ae 0x62c21647ad81a6 0x63c216485d8322 0x101c34948758312) (w 0x239e41483cc91cb 0x215e42b857d032d 0xf52475c0830aa1 0xd1400c43d5847a))))) (q (q (q (q (w 0x117e0ad845e8033 0x1b1a40ac0911029 0x8e427f46c783ce 0x23ae04288ea89ff) (w 0x5fa46ec3af11b9 0xec42b8417f81d6 0x233614588cc8ae3 0x1fda476c28b1071)) (q (w 0x132c3fc47f781a2 0xc8e11983228ff3 0x1fd20f5c24d03d5 0x3ac10b424d8fca) (w 0x1da62638768842f 0x96a2dec4cb0b79 0x32c07a425b8996 0x16b60b285ac81eb))) (q (q (w 0x16a23fac4c711c1 0xebc0a045a981de 0x1fe61d687f88283 0x11ca1d6c3ad0b79) (w 0x6c04943af875e 0xc411481730906 0x16f60c384738452 0x1a6c470c1f10641)) (q (w 0x43400e840091e3 0x101c34980310126 0x50c24181f10d36 0x60422c88a5080a) (w 0x1a5c239817702fa 0x86c33184c10b7a 0x50a479c5910432 0x60445288f78906)))) (q (q (q (w 0x86410d866302fa 0x60410688a491f3 0x86c331817d11ff 0x157434549018432) (w 0x70434484bd0722 0x10dc48082250062 0x23e42fb80c704b6 0x6042e98697114a)) (q (w 0x5dc0c2818702fa 0x86c33180730986 0x86c33184730432 0x96e10c868d0432) (w 0xf2c3c682a50611 0x941c8807510ce 0x13e403180b5015e 0x1a52012c0c109d2))) (q (q (w 0x942cd84570876 0x130426880210412 0x5dc34786350d06 0x61c34b81850ba6) (w 0x5f40c088a5035e 0x86410d8663058e 0x1014478402184b6 0x166c2da845903be)) (q (w 0x1a5c0bb80730982 0x5f40c088a5030e 0x9610c821b0cc6 0x94c344837105e9) (w 0x2543c685990502 0x114090869b00ea 0x18c04f88810132 0x8c01284e909ea)))))) (q (q (q (q (q (w 0x1cc26084cd0042 0x5dc34786350d06 0x15412d81870d2e 0x6142e980c100a2) (w 0x8610c821b0cc6 0x8c01284f50131 0x198c0c285d300e6 0x2ba011c2190436)) (q (w 0x26c03081d911a6 0x30427a84f90132 0x22940ec8142804b 0x86c331817d0302) (w 0x207411240518432 0x2c40578391040e 0x14404d84ef09ee 0x5f40c088a500c2))) (q (q (w 0x198c0c285d30182 0x10dc03982190436 0x1034189853280a3 0x7c4344869b0692) (w 0x1a0c03984c30062 0x22940c386970d1e 0x86c331817d0302 0x10c06d81430432)) (q (w 0x13c42738063008a 0x115c22c80510132 0x1c401180250b36 0x1cc26080c10042) (w 0x23cc2a6868f0c6a 0x1a5c0c285d302ee 0x60445281af030e 0x86410d866302fa)))) (q (q (q (w 0x217c025879c8043 0x894047813f037e 0x1a4410583ff0152 0x5f40c088a5030a) (w 0x8e10c821b0cc6 0x96c01180210c31 0x2aa010c2190bee 0x208c3c140239046)) (q (w 0x86c33183450126 0x1f2c3ed40258432 0x1a1c0128689011e 0x86410d86630042) (w 0x5f40c088a511ee 0x11cc10c821b0cc6 0x8610c821b0cc6 0xfc2012c3971081))) (q (q (w 0x10e43b04043879e 0x5d401e8800808b 0xb64169817300a3 0x6140c3863e80ab) (w 0x154343806188e6 0x8410c821b0cc6 0x198c030802080ab 0x193a030c2190436)) (q (w 0x18434382d5003e 0x8416c821900aa 0x15610682228043 0x1863f1816d03c2) (w 0x5ca031c82d1191 0x19fa038c0210c7a 0x2660ec81e90932 0x26e0f281e10cb1))))) (q (q (q (q (w 0x8a411381e50239 0x1c6038821b0042 0x2be1f183e508c9 0x34a058c10b0499) (w 0x10aa05ac00901de 0xd2a0efc3fb0b9e 0x130412b84070942 0xe5c2ef42198986)) (q (w 0x94e0ec88d2849b 0x17d40da80750ec1 0x174406280850166 0x84c08e8617031e) (w 0x199c3398631044a 0x8421c843b03b2 0x94c10d856f09f2 0x165422b840f081a))) (q (q (w 0xef403881770ad2 0x19e403984c10986 0x86c33e40758436 0x8240a682028167) (w 0x2cc23f847109ae 0xe3419782ab0a6e 0x19cc31884c30716 0x185c337821b0cce)) (q (w 0x15942ab856f09be 0x115c2b38751092e 0x130c1de85690b2a 0x1304038817700e6) (w 0x11fc02240b38436 0x52433e867908fa 0x125c059888f0136 0x84207840d00ea)))) (q (q (q (w 0x86c33386730c62 0x165422b85670ea2 0x1cc26183bd0ad2 0x1d6260807102ee) (w 0x23ec1a181070319 0x86c03a867f0b2e 0x89203ac4050042 0x624059c11d0136)) (q (w 0xbac2e881b5831e 0x26c17381968407 0x86c01080710892 0x120c1a0807e8413) (w 0xe5c30b888f017e 0x56c1c884bd0cde 0x824074815702b2 0x841018075036a))) (q (q (w 0xfe203ac21b00e2 0x19f41d7825107aa 0x1b2443383910cde 0x7a4018866d10be) (w 0x1cc0ab82250906 0x19c4202802100e2 0x1d610d84c100ea 0x1c408e820d0541)) (q (w 0x1fe10d82250042 0x1d410d80210136 0x644059802080eb 0x1c403a867b0316) (w 0x80c22c40758436 0x1c40bb80210982 0x262059c0750436 0x86c01080730982)))))))) (q (q (q (q (q (q (q (w 0xf0c0da84128133 0x80c05985990f2a 0x1cc26184c10cf6 0x2ce10d80710042) (w 0xa142db82a3059d 0x217c16c86c9079a 0x25433884590cd6 0x174433d80b30b2a)) (q (w 0x2640c4818b0b62 0x120c0f4809b0062 0x1c40bb84c100fe 0x86c30b80750042) (w 0x63203ac21b068e 0x1c40c5809b0322 0xe32059c21b0042 0x19ac1e682850112))) (q (q (w 0x116404a839105b2 0x1b242ab859510ce 0x26442f85ab0b62 0x62420385d10b5a) (w 0x7a404d80310cfe 0x130403f81d90906 0x1c40bb80210986 0x2cc33d80750cee)) (q (w 0x34a03ac21b0cde 0x1f3203fc7890212 0x25641f8089811a 0x190204cc08d0019) (w 0x2641718095011a 0x1c40c280750042 0xb8c2f2409580ea 0xb4c0b580bb0dc6)))) (q (q (q (w 0x61416c80210076 0x1c403a80950302 0x26624a8592812b 0x3bc35f80090f99) (w 0x1162059c17d0302 0x5dc03984c10132 0x14d204cc09500e2 0x6040be86bf0012)) (q (w 0x1cc26087528177 0x42604a807102ee 0x47638f81e10175 0x6d600280090cc1) (w 0x7840f482038e5e 0x100a104c12902fa 0x824010421b84da 0x1932104c07500e2))) (q (q (w 0xba41c883970796 0x14e429f88150632 0x3bc32483090b02 0x1c1208243107e) (w 0x1124010807300fe 0x6040be81850412 0x89212dc07100ea 0x24190842704e2)) (q (w 0x60412d817d0fca 0x1d4224820900e2 0xa44185426d8042 0x2413688b9044a) (w 0x5f410480210fca 0x96c03880750302 0x24104814284db 0x96c0be826d0e5e))))) (q (q (q (q (w 0x82603880750302 0x1eb423685b70dd5 0x3c4046825707e2 0x9441a485750042) (w 0x130c2c8854d0696 0x1ce104809900e6 0x26638f81430165 0x1d4038810b00e6)) (q (w 0x262039c02103aa 0x8240398099880e 0x75403a80710216 0x26422c40738042) (w 0x2540bb84c100e6 0x1d4038810b0412 0x1912039c02103aa 0x2440ea80730286))) (q (q (w 0x1d40c0817d0042 0x21340eb407380e2 0x84104810903b2 0x20d403f409580e6) (w 0x6040be809501de 0x4240ec807100ea 0x25603980210412 0x5f438f884d0011)) (q (w 0x1c408e81d70302 0x1d4046853500e6 0x82404a84070042 0x2541ea81de812b) (w 0x824246818100e6 0x1ce03a80710892 0x14f403f81e10d7d 0x10d203fc1870e4e)))) (q (q (q (w 0xb642b840958532 0x1fc003853c8133 0x1c403a81870042 0x5ac004407f80e6) (w 0x5f40c0872700fe 0x1d40388021030e 0x2406c402180e6 0x88a038c3e1000a)) (q (w 0x2372039c1f50302 0xbac3aa407586c2 0x1fe26184c106d2 0x2f2084c1810c6d) (w 0x47611483c90256 0x17e2095c1a5039d 0xdc41e642098042 0x182400485f284b7))) (q (q (w 0x158a136c609000a 0x9c63918009000a 0x1902140c00501a9 0xb9e3718009000a) (w 0xcc174c0210cc9 0xc4e20b88e885eb 0xc8623a859d02d1 0xfc423a84050fd9)) (q (w 0xf3c07c87630b3e 0x7f429a85230a42 0x840b0813d0626 0x19621a3c1a50396) (w 0x81c138834708a6 0x1c42d980d50eea 0x1f84004800501a6 0x83410880ef091a)))))) (q (q (q (q (q (w 0x75c2164347844a 0x16a400280d3068e 0x3bc24687e10012 0xd1e112820d0422) (w 0x1a021d7c8930ba9 0x17521e1c021043a 0x6442a0441380ae 0x7321a3c34708a7)) (q (w 0x11ce07c8845101e 0x11ca24ac45d044d 0x11ce0d2821d079e 0x1054155832f11b5) (w 0x11e423a8279023e 0x5a41f883f5086a 0x14341e7813d08e6 0x1ffc28b85850ec6))) (q (q (w 0x3e40d281cd0a26 0x12863348415843a 0x14d4273c5b30eea 0x12342248529045a) (w 0x7d40f4842d03b2 0x16ca116c34703e2 0x76424684490942 0x7c40fa81e9085a)) (q (w 0x1b1438f86ab068e 0x7c4116800507ae 0x1c7a116c34703ea 0x241eb86c509ce) (w 0x7642468449045a 0x7c40fa81e9085a 0x7a40b08313068e 0xd1c0f881f500e2)))) (q (q (q (w 0xc4e057816c845b 0x7c41168659030e 0x8b63ec834703ea 0xd1e2f580570dd5) (w 0xf5e340813d0d29 0x1e5406283970781 0x2fc264877d0a7e 0x12c00686490cc2)) (q (w 0xd040b280210c9a 0x1dd400480050496 0x7043c5848b0792 0x6540c582d907ce) (w 0x221c2328463097a 0x13243ae44a1845a 0x1a6c20a873689cf 0x1cb40da81e111d2))) (q (q (w 0x1d0c35a86d70e7a 0x6d60ec83d50892 0x11cc42287d70c29 0x21ea274c3cf02ca) (w 0x17e4277c4c906d2 0x21ea278c1650d4e 0x59438a874f0fbe 0x1c6c277861089eb)) (q (w 0x13bc30644f782ca 0x13d427b84e90e2e 0x13c61e1816509e2 0x1dd42d984e90a69) (w 0x7bc004800504e2 0xf5447483c309e2 0x59417a81b503b2 0x193401084ee89e3))))) (q (q (q (q (w 0x9b400480050eea 0x6d427881e703c2 0x1922277c16505ea 0x1429f864d072e) (w 0x13a431344f18012 0x22c41cb862d0c52 0x11cc34544f58786 0x1c2438686a50e0e)) (q (w 0x1a34239871489ef 0x22c427a87170e36 0x13c40f088e909ee 0x59417a81d907aa) (w 0x24002864c89e3 0x30430281ef09eb 0x3227bc5e10c46 0x24002853f018a))) (q (q (w 0x31406185ca89f3 0x189c274861a8a53 0xf0c294862d0c52 0x13e40f781e111d2) (w 0xf5427884ef09ee 0x13be0b282f503b2 0x13c605f80370095 0x193442284c90c29)) (q (w 0x841fd8535079e 0x3bc3ba85b301a6 0x6fc004800504e2 0xbd40da84ef09e2) (w 0x61c22f83cb02ca 0xf941ea8129032a 0x13243af44ef886e 0x1c6c274871489ef)))) (q (q (q (w 0x1fa2274c6a70e2e 0x13bc11344f98042 0x8b425084430882 0x128625a84648883) (w 0x2400644ef843e 0xb9c1248057001b 0x2441fd84cf060e 0xaec13b808d03aa)) (q (w 0xda426483bc860f 0x13d638984f48aaf 0x1792183c3b5060d 0xc043e987af00ae) (w 0x3bc18384f50abb 0x221c1ea81e10136 0x11940c58187032a 0x13bc22084b308c6))) (q (q (w 0x2400285348137 0x5a407c83078e3e 0x13d426485c50a1a 0x229409e855d02ca) (w 0x3bc3ba86590406 0x13e22aec42d04e2 0x18442fb860b01f2 0x146c3ca85570bf2)) (q (w 0x6d426484c50efa 0xed40b282f50786 0x145427c41b583b2 0x1c5409e80f902d2) (w 0x1c6c34686a70e2e 0x15643cf45158786 0x46432485390f26 0x1ebc00382370016))))))) (q (q (q (q (q (w 0xc041e2839b0b7e 0x19c2180c3910892 0x7bc0da83010a2a 0x26c474855d01da) (w 0x6540c3818b05b2 0x221c232846302ee 0x13bc22083910966 0x26e1ea822d03b2)) (q (w 0x8427482fd0a29 0x128411141b58d4e 0x124c1f843018136 0x142c28685790b8a) (w 0xf3c07c81b502d2 0x1c6c34681650e2a 0x1c5c09e80210e3a 0xf540b088e90d4e))) (q (q (w 0xfc20dac16505ea 0x15e423a84f90922 0x142428587ff09b2 0x6941e780f902d2) (w 0x1a2c3878707027a 0xf0c384870d0d4a 0x179400480aa8883 0x118c17b82e700ae)) (q (w 0x894109820d096a 0x62c0c3818d032a 0x6d404d83010322 0x61c0c88177045a) (w 0x1f24112418d8602 0xc040c88187114e 0xd441ba41b58136 0x12dc23183c905ee)))) (q (q (q (w 0x8dc04d8225096a 0x6d60da83d507f2 0x6340da814309e9 0xc040c581910136) (w 0x1bac46e86da831b 0x21404884cf0952 0xa5414c83fb011a 0x157c0b4838d01e2)) (q (w 0x148c292850d0aa6 0x6d609e802102ca 0x6d41bac8d30401 0x6d609e8021076a) (w 0x664287887f03ad 0x18bc2648897098a 0xed40b281b5072e 0x13120dac13d0042))) (q (q (w 0x6943a1447788ee 0x171410287d70992 0x594284850d0a3e 0x1cda249c021076a) (w 0xdd2250c69b01f2 0x128426485c10a3e 0x6d4474849302d2 0x841da8165027a)) (q (w 0x6d40a18270836b 0x6440bb83d5045a 0xed40b282f50316 0x223c1808187031a) (w 0x50c3ba41b58136 0xc040c58191036a 0x66444b41b58136 0x3c41fd8441114e))))) (q (w 0x1324262850f02d2 0x1a94387813d0042 0xf5411681b50e12 0xbd40c881770136) (w 0x61c0c683b502ca 0x9b8602 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1026919682631073927),(4,1026919682631073931),(6,68915413320611902946066448),(12,778327),(16,516155),(17,117659959263384),(18,316947410253449497213042688029),(24,14429921343),(25,95663820357678),(31,13651113095330943262770),(33,13208386729564038815782),(34,153825742750172195952898288667683769876514),(40,111612309921958),(42,12349513904),(48,1026921332167008428),(49,75264635309063060177043639),(56,124806650757288),(57,136901815558313),(58,12618117945200271351833),(59,46528578015425499835378630977015398408),(61,6775131975356348764950071230414920),(63,2454458798286699685742532838498321),(64,65289816507438526236926088),(68,106664910250122),(69,68917073730264713521602754),(74,13355924648408021327914),(76,100953017158786137765634127),(77,1974504),(78,1035927981598785670),(87,16175112368),(88,75264635363083714307678375),(89,125356406612143),(90,8412526040113757872262),(93,8486529193589360418918),(94,995414277253963912),(102,2170465435547780508135207559380998),(105,106663836205190),(106,106664104640646),(107,1491123),(108,15234842758),(109,14905419600110310195234),(110,106663970422918),(111,106664238858374),(112,106664775729286),(119,107214464712872),(122,2089335797133173826439968242941962),(125,648580472641036335),(126,1121521666642018498),(127,10847144907794660253702),(128,10847144912192706764806),(132,127005338452137),(136,819750800968704134),(137,1035923583082487942),(138,1035927981128999046),(140,118761685942470),(142,1013428675763576985),(146,12617851047),(147,128104917229737),(149,11437499273745889951799),(151,11812544649),(155,16617195862012337906097615151594356742),(159,1121521663957368967),(160,12618090910408166268998),(161,1507509),(162,11544125578),(163,11678343306),(165,74962256293719262833090758),(174,936852638154465425),(178,1835103),(181,1499317),(182,8412526042313250930856),(191,1117025214175502509),(193,96218610188433),(201,75264044999737504878420162),(213,1474739),(214,136355079839911),(225,8486511180284925698087),(227,1121521666642010306),(239,9150666051479267508390),(245,1121528264047395029),(246,2596428235151942711924780267995153),(257,1116991675178483832),(260,10201063448),(266,136903694680245),(267,9003074067446503940253),(268,299615645461891783585207672888),(269,8523413693231168536710),(277,1121526065158389941),(278,2040049),(287,14794739153262386675778),(294,648571678896660496),(297,499769),(301,136904298914000),(303,247614002861602096447494873094),(304,12322848430735546228806),(305,16711647415),(306,127007553347785),(310,810742502202212376),(311,69521204589670402503540930),(312,98967590600810),(315,1671371),(317,13097638680886774136866),(320,68915929865476964667949194),(324,2028466291749516073564784185065478),(331,127005338452103),(336,828762948831158441),(337,13691871370),(340,1630361895557636173),(342,916177787583101432530488442964),(343,38690090808160015501213752),(345,124523344331401877609070604),(346,13893157002),(348,136904768684201),(350,1013422628717961364),(351,819734302320672815),(352,130307229155533),(353,41376846315334957961766277215939657873),(358,100949253964441708053258310),(360,79171951386671),(365,16174743697),(366,1878064824006098994),(371,927840490828922958),(372,11677458478),(376,941366134862651530),(378,11677712430),(381,16443211957),(382,132506721296433),(387,1035926881885814886),(389,1121523863249158325),(393,8892141388229699272872),(394,112443752355270242096283730),(397,8412728726838417309849),(399,1044962122311327951),(400,2353044269853599608671035514503206),(401,282280555275775397087943393298),(402,12470512453668838203410),(403,14363033811),(404,127008090284233),(405,1753299),(410,1950092727538901034),(415,127005875364010),(417,101167352152230),(419,113259362271279),(434,16174776465),(438,9187505488733838868674),(447,132502963167313),(449,1117015867454570701),(451,1117024664621359281),(462,8412728729037172129949),(464,8486321992267675230262),(466,1026942224498704541),(467,118209714241560),(469,123151745146923),(470,4169401060405654708286),(471,113259361812527),(473,14362075215),(475,8892357587951592947865),(476,11745411217),(481,12214329391),(488,194620672491619),(489,194621209362531),(490,227),(491,100059182391339),(495,1675405039931916340),(501,16711647385),(505,13208413754460270542886),(511,100066095317046),(520,134156258082973),(521,79170139275311),(522,163354646046384696539016463816118745096239),(530,878300895263449260),(531,1080992019110232232),(532,1117020816129196200),(533,1117024664621220008),(534,819754099772031030),(543,1639371844329504812),(547,131957301805228),(553,16712081577),(559,15906513073),(569,284758853980834193189330411567),(571,38689094494803559316799526),(576,1675403390463148084),(577,12416393279),(580,1121515068766748853),(581,136355885252788),(583,16174669990),(586,132507057856700),(589,11745411210),(592,9150620988537844391975),(598,123709823770769),(610,237503102304318),(614,14351864145614343323654),(615,1035945575932575878),(616,14315123789751604543522),(617,14942159955973048975366),(618,1026944424595751106),(619,15089887040847405711394),(620,3449143),(621,11812544665),(622,1544768760807088178),(623,3547451),(624,227057741840446),(625,3252489),(627,36573585135081780064796704),(629,3252501),(632,66498447197157976588845200),(633,3514649),(634,1008905284121591904),(635,36573585135079581041541152),(636,11437499272096421175334),(638,14794739135668052885538),(639,1026942225639629000),(640,3187043),(641,15503745190),(642,3186983),(643,97318524043280),(646,3481903),(647,3547439),(648,3383607),(650,69521499588894111922782255),(652,3449175),(653,3547447),(654,3383611),(655,3416379),(659,13872496542762679066649),(660,684626314707345437),(661,3187015),(662,2028448957264014187361744988487686),(663,11342651537),(664,14647165200672710262850),(665,14942313105852063088706),(666,126453099315302),(667,15052993570294320398402),(668,9262121074),(669,11437814525719537401894),(670,131950657454192),(671,85771169087516),(672,16711549097),(674,12617949337),(675,3481935),(676,3514703),(677,3187027),(678,3383639),(680,100064820248630),(681,3514711),(684,34760011924705550136705079),(685,8892357580805304344770),(687,3514715),(689,9262121066),(693,12147990681),(694,114363102478407),(696,100949254004974105169363023),(698,3383655),(699,2941243),(700,3449191),(701,197370927890494),(702,8412728724089973784721),(703,11611119761),(704,12349513885),(705,3416427),(706,3481963),(709,851280396406726710),(710,13466573562360965169186),(711,1049465169229701254),(714,3481969),(719,3449203),(722,927841582420713489),(724,1026919683100868776),(727,127008023109834),(729,98967590600818),(731,13893157003),(732,9187505490382569357407),(733,74962293182703809416765640),(734,132503366393919),(736,228707009282110),(737,230906032537662),(738,233105055793214),(739,188574834868286),(740,38689094629935189449990191),(793,132506990731433),(797,127008760971335),(802,963869287847886934),(804,9262121050),(806,123154564431968),(809,12765628835850359627855),(810,15637799081),(814,8892357587952868163778),(816,136348703965304),(820,136901614207082),(863,1026919682966675591),(867,101716369547318),(930,8264925050529462878257),(931,13892198471),(932,1026942225639678146),(933,16174776493),(934,2941231),(939,11745443879),(940,127007553347719),(941,38690090862203211029659704),(942,38689205319407381120532512),(943,38689205319405182097276960),(945,3481959),(946,316947410622438425180156444710),(947,98967926202482),(948,36574286196931022201487422),(949,1630433364417462314),(950,74962256293719262832951494),(951,8412692695292820635842),(952,113813212455110),(953,38689795660254835611516976),(954,98967590600762),(955,91277699689437103546294314),(956,123159731847264),(957,1080949679992873053),(958,235304079048766),(959,4722789855323237048370),(960,13960339527),(962,11812593799),(963,18740564079058765385973798),(964,873799495061913738),(965,136355885293748),(966,14315123807345938333762),(967,123709018415257),(968,132506252411087),(969,117657006293078),(970,3514721),(971,16174743721),(972,132506252411081),(973,2892123),(975,9262121018),(976,10537189434),(977,1026944424595808450),(978,1040455773166624934),(979,126456052441222),(980,1433766),(981,1026944423991722137),(983,1026944424931295426),(984,8412728724089973891266),(985,15369683039),(986,96768768712843),(987,12617900205),(988,1433773),(989,9150593984536427307062),(990,1121530459983323305),(991,69823804979453883109982342),(992,1400653572999700530),(993,270248416926646310),(994,132506654793903),(995,3416411),(998,106664373076102),(999,8523413684433464967302),(1000,118211460325577),(1001,1085491220087185486),(1002,136355549806721),(1003,1117015865105063990),(1004,1974445),(1006,1008869545362612320),(1007,1117019166458519654),(1008,15369437304),(1009,12282355881),(1010,16711983288),(1011,132505715417264),(1013,1116994424628682904),(1015,1035927975893524519),(1016,13960339595),(1017,125908511481958),(1018,15200662114420969373776),(1019,29922832695026112912244742),(1020,12987016787981905813536),(1021,1117024664621359272),(1022,13208332681418425950255),(1023,3416435),(1025,11745444009),(1026,1116988373153439787),(1027,20106946762926914808466907235166257186),(1028,13651108582383788974135),(1029,977398780709625990),(1030,13355929156954310008879),(1032,92918464479368),(1033,1080926589241925649),(1034,12282052694),(1035,106389641527148872540094481),(1036,1396207697866981431),(1037,103915661418669),(1039,8892357587952868188354),(1040,11812593803),(1041,117659959230603),(1042,74962293209726508034818248),(1043,9039931536143424225474),(1044,8412728726839155589314),(1045,18740379571081233060675622),(1046,9187505493132019597506),(1047,136903694680169),(1048,75264635363109006095352008),(1049,1121515066820534441),(1051,1914089222441615402),(1052,119310971953353),(1053,101716638163113),(1054,1085491219147604166),(1055,1695939),(1057,15369617503),(1058,13355929156955920621615),(1059,1482928),(1060,131953543463056),(1061,12416573609),(1063,16616688732438838669006218255830958086),(1064,136353267253343),(1065,113258959781983),(1066,1116996073896181912),(1067,4624946526731039330177480918401192),(1068,113261912252470),(1069,113259898986520),(1070,1085467577835462710),(1071,1117016417008984216),(1072,14362984543),(1073,136905573728361),(1074,1507501),(1075,15101296841),(1076,1121523315976249510),(1077,1080977166776803345),(1078,279807093454690238819551412241),(1079,6420169582762187407393),(1080,499761),(1081,1121528813870399654),(1082,819754100107386934),(1083,11745443985),(1084,123709823754385),(1085,38689205319407381657403424),(1086,4722789871818260496446),(1089,136901480038566),(1090,127007620407462),(1091,132506990739625),(1092,1121521665433944159),(1093,12765664864647378591831),(1094,12349415569),(1095,1507485),(1096,72846340947976033335263408),(1098,4722789855323505516594),(1099,4722789855323438333994),(1100,38690090763106424826773529),(1101,616567892894588977933727752392),(1102,1540153),(1103,1441849),(1104,15637807273),(1105,1950092727203282982),(1106,819754099772031039),(1107,8486331036855090659496),(1108,1116976276444995642),(1109,289712427268365160154757873716),(1110,13208413754460270772294),(1111,1121523315976634537),(1112,1008892084679827514),(1113,9150269683578593550423),(1114,1117024664621293736),(1115,873799495061684358),(1117,1117015867252736089),(1118,12282364073),(1119,70428415467721786926940354),(1120,15101239504),(1121,1008889886528970839),(1122,100949475365906288218857546),(1123,1040450275608510671),(1124,136905573990583),(1125,466993),(1126,14430118089),(1127,118761684885575),(1128,12617908281),(1130,1008889887065841751),(1131,12349464749),(1132,1666466560019808338),(1134,1540294300586934359),(1135,9003092095590183960748),(1136,16712007861),(1137,1080965077316993168),(1138,8486321995566612815926),(1139,8412728725739174199490),(1140,8560329705972183711912),(1141,10268786742),(1142,14564319433),(1143,136905572950073),(1146,16711549081),(1149,136904768413877),(1150,38689906390261073732845630),(1151,6973689012312916459583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2260485,get4 s2260485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2260485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d20c6c0211129 0x144409541b58252 0xf9c1f184a28603 0x110607c873086eb) (w 0x1a82249c185044d 0x62411344a98042 0x13a60548792896b 0x4060b480110201)) (q (w 0x13be1fd865503bd 0x40626885050201 0x139a285c57b07e1 0x16142184511872e) (w 0x155e01084e08a4b 0x13122aec10510d1 0xbe41e64335866a 0xc0601083008acf))) (q (q (w 0x274001801f0569 0x1f04095401f82ea 0xad607881d282eb 0x19122b4c187044d) (w 0x89c114820f03e6 0x4140b9456f8ad6 0x6040be86448af7 0x129a2b7c56f0ad6)) (q (w 0x7c42c0459383e2 0x16662be83cc8b2f 0xe2a2cdc8bb0eb5 0xcbc1ef459d872e) (w 0xf7e0b2859a865f 0x15f22cdc3cb02c9 0x16b61e483cb06f6 0x2aa2d8c1a50319)))) (q (q (q (w 0x16c437e45b58fe2 0x144628886ee8b7f 0x12f427882c5017d 0x83444781c1037e) (w 0x187c06285108b9f 0xbac0b286ff0b9e 0x139a288c5dd0de2 0x842b78601018e)) (q (w 0x15be1c885dd05d6 0x187c062802109cd 0x177417581650722 0x14442b786f10df6) (w 0x191401081650de2 0x1bec0c2817d0302 0x12f2273c6ff030e 0x1dfa288c3cb08be))) (q (q (w 0x15be01086fd034a 0x15bc43082f30b69 0x70428883a30f5e 0x834273889d044a) (w 0x5f437d8645098e 0x1af437a81870302 0x139e37f86890d46 0x19122b7c84b0451)) (q (w 0x8a411382111076 0x892273c4e7108e 0x5f4322820d03e2 0xe5c3ae45b58302) (w 0x150432245cf8042 0x16d4113820d0422 0x84432244e789ce 0x7d421184aa8b6b))))) (q (q (q (q (w 0x83410884b90c8a 0x1bd435e87af06fa 0x164e24385928847 0x21122e8c0f903a1) (w 0x8410045f387a6 0x3dc079884e8403 0x89209dc1350276 0x843c3453b8a76)) (q (w 0x185627f82d28beb 0x11e230bc0570db5 0x169c1e88475065e 0xcbe26884d70a02) (w 0x223a1e8c20d0b69 0x16fc351447583b2 0x1324280c1650d12 0x14022d3c6f10dfe))) (q (q (w 0x169c11686fb0996 0x23440e845018de2 0x7ee0fd816902ee 0x131428d889d09f1) (w 0x81c01086ff0992 0x16d645184c48b4f 0x169c11686fb0996 0x8407c86fd034a)) (q (w 0x139c33686890d46 0x169e28086f102ca 0x143c28d820703f5 0x8437f84c9098a) (w 0x19b40b286f10a02 0x14ec351868909ce 0x146c28082070d12 0x1bc437f84c9098a)))) (q (q (q (w 0x7ee351802102ca 0x225a29dc021112d 0x1bf40d280210992 0x1a8c37f81fb02ce) (w 0x594273866d0d12 0x69437e41fb8de2 0x842da45bf8d12 0x16fc44b45b58996)) (q (w 0x6cc09546278042 0x189c09e8135065e 0x16fc37e85b501e6 0x170426287ff0a36) (w 0x1a8c01086430de6 0x123428081650d12 0x132c273866d0b4e 0x1bc40fd822d0df6))) (q (q (w 0x6ce18283ca826b 0x17720fdc5bf0d45 0x21c40b4432f80ae 0x1be20b4c02103fa) (w 0x143428f8169027a 0x840e685170a26 0x1dfa0b4c66d0d12 0x1bd43d586db0766)) (q (w 0x5d20e6c0210d7a 0x5d637e86890042 0xf3414882850801 0x14443d7839b10ae) (w 0x1fac09486450382 0x5d41038225044e 0x3c407c86f7039a 0x1a2435e86f502d2)))))) (q (q (q (q (q (w 0x17d434441698cda 0x1e644768616839b 0x17740e085110f5e 0x4a40c581950c8a) (w 0x5d41038225044e 0x1bd40b484c70df6 0x5a637f866d0d7a 0x6340c884c70df5)) (q (w 0x8a410383d110c2 0x77430087ab113a 0x1bfc0fd816903b2 0x1a2435186bd0dea) (w 0xf220b4c13509ce 0x7ee2888175893e 0x63c197c32f0db5 0xf242a083b38326))) (q (q (w 0x1bd407e842307a2 0x22143d745018d7a 0x1404113822503f6 0x73407880f90dee) (w 0x1af437a80fd034a 0xcba0e6c6fd0d12 0x19143d7818905e6 0x8940f881f503f6)) (q (w 0x3f40e68207044e 0xf220e6c6bd0dea 0x89421183d10766 0x3f40e681d90452) (w 0x1a8c35e86f502d2 0x4d609a84e70cda 0x7f20b4c13d0201 0xf3c23c41cd827a)))) (q (q (q (w 0x109c14884a683f7 0x10fa197c8fb090e 0xd0424543b38b1a 0x101c3b94341817e) (w 0xcd601083348847 0x139e0dd81bd03ad 0x2182280c2991019 0x144e35e86f51112)) (q (w 0xf2c17f882d0791 0xbfc18187ae85ff 0x284034451781fa 0x1636181878e8143) (w 0x79432283d10969 0xf422d3c13503c2 0x169c1128229031e 0x176c16f85e88b4f))) (q (q (w 0x44428145b590d6 0x241404503800e 0x48c474428181de 0x17d616f875e8b7f) (w 0x1400480d303ad 0x41e083834283af 0x8f611e823707f1 0x1d743e382a70719)) (q (w 0x32153c3950b82 0x1214253400d800a 0x75e2d481d6890b 0x1f3a30bc8050e79) (w 0xfd2313c007046e 0x1429f43f584ae 0x1429e462f8012 0x2a42b146318012))))) (q (q (q (q (w 0x18ee078863a8c6f 0x1192188c3110a59 0x54c140452d82be 0x18f607c804282a7) (w 0x18fe39c822d0e79 0x1c2320c35d0eb5 0x80a321c211041a 0x1ce2327c211041a)) (q (w 0x151232cc6b1027a 0x3bc0eb4667841a 0x3ee07d86b083af 0x88a1e1c3c305e9) (w 0x14324466b8316 0x1c9c318466d8012 0x19b6382866c8c63 0x852337c3690d69))) (q (q (w 0x179400641e383c6 0x17bc06385cc801b 0x30c31745298a52 0x84425a467384da) (w 0x19be33785f8896b 0x1e5a33bc18f0a81 0x30c312467983ca 0xd0a339c67304da)) (q (w 0x1f842d444e789ce 0x1bac17085ea8b53 0x52c194876c8cf7 0x19fe1f482690fe6) (w 0xfe2083c0e5020d 0x794083468987c6 0x19ae108866a8d8b 0x24077800501a5)))) (q (q (q (w 0x1b8e20382ae8d93 0x9a42d782390edd 0x1bce45886a48de3 0x1bd600e83511015) (w 0x8a20adc15b032d 0x6ac45346f78542 0x1bfe09683fa8357 0x18aa317c6250c5d)) (q (w 0x1be22e6c5cd05d6 0xd7c351462b9186 0xd7c30f47058bf2 0x43c3c445ef8bde) (w 0xec267410f916e 0x62c2968226899f 0x1ac147802e8a5b 0x84157402f80ce))) (q (q (w 0x1e7c29e874f880e 0x1d2a330c5350cc2 0x15c376474b841e 0xadc13b47518bda) (w 0x7fe01081fe856f 0x7f2102c0210409 0x1c7c05d41fd8042 0xb361d882cc8177)) (q (w 0xeda1d4c3a90b39 0x7cc08e43b78482 0x1fe063807e823b 0xeca09dc0cf0275) (w 0x132c0f643b387ba 0xf76067884e83db 0xeda1e1c4c30785 0x8409543b78492))))))) (q (q (q (q (q (q (w 0x130e1d886528257 0x14a20e6c0210399 0x24087459d810a 0xbac126410f81de) (w 0x21ec3af877b0b9a 0x16cc012862e849b 0x7b2012c66d0c8a 0x1ad42ea817b080e)) (q (w 0x8408386b10d5a 0x201a2e6c24d004a 0x52421c840d081e 0x5ec43681ed00fe) (w 0x1ad42ea85f90eea 0x1a7435986390d52 0x1fe01086af0d62 0x920f6c44308cd))) (q (q (w 0x8a444785cd031e 0x961128211041a 0xed401280851175 0x9c409e8334804b) (w 0x63c2ce44398eea 0x19ca221c229111e 0x8440128443010a 0x964478225041a)) (q (w 0x5641a0c3410979 0x84c113819702b6 0x1fc43d8391049a 0x11bc102407f82c2) (w 0x113426f8583108a 0x4f426285c10ebe 0x9c40108641055e 0x18c43ba82030b66)))) (q (q (q (w 0x22ec03f85a7096a 0x31c2fc407f876a 0xb4c2da424d8baa 0xe4415b83bd05b2) (w 0x8427085650682 0x65c0ad8159049a 0xade2948213044e 0x2a406981df0cc1)) (q (w 0x23425a80ef0ce6 0x79c45d807f056e 0x940ec81e503c2 0x961da816107aa) (w 0x81c10681910871 0x1fe112866b0452 0x8415784050135 0x7940ec87750406))) (q (q (w 0x1fc0f388bb03c2 0x943ec83b5004a 0x48c08781aa804b 0x8a410682110686) (w 0x940f487e504c6 0x63c45e402582c2 0x43e0ad822680ff 0x238a012c0910049)) (q (w 0x2a43264107820e 0xf3446083848357 0xd0642f8309056f 0x1d603a80210b8d) (w 0x21f21c2c8a90d45 0xc6c1e644438042 0x11be1bd865c889b 0x11622cec839056d))))) (q (q (q (q (w 0x14d416c87690922 0xadc45986610a7a 0x90400586bd0db2 0x1b6a15bc4e10b22) (w 0x1c1a248c6dd1116 0x14f61a588dd04ae 0x183430580990c05 0x1d441ab8361079a)) (q (w 0x5ac37b40998a7a 0x89410382110872 0x101c0b445b582d6 0x1c5c23f850d081e) (w 0x5241ef85c5055e 0x1a9c27a88bb0042 0x192c388871b0e32 0x1d433641698e3a))) (q (q (w 0x191403ac26d0eea 0x23721efc2030b66 0x101c24c85ab0a9a 0x153601086b50d66) (w 0x153435681d503bd 0x1a8c35888a90d4a 0x7940f381d90042 0x1e2c288454d87aa)) (q (w 0xa142db45c78792 0x26424845b78f46 0x37c2db87ae8133 0xe440468099056e) (w 0x17142a385c10f8e 0x6242a685c30a32 0x5a42e383df01d6 0x89c0e5802502ee)))) (q (q (q (w 0x7640f3816b03ca 0x16dc36d40998b6a 0x205437c87af0986 0x77c04c86bd0dde) (w 0x17043e3839103aa 0xf7c1ea80eb0a9a 0x940bb81690b8e 0x5ac0f282270396)) (q (w 0x2662da81d903ce 0xe6c3d7808b0f45 0x62404c86d5068e 0x5a42e383df01d6) (w 0x7940f3822702ee 0x72c01285b503b2 0x1d42d9408b82d6 0x22c108864f07a2))) (q (q (w 0x5ac2da81e503ce 0xc64221877480eb 0x89c2e383910cda 0x1f642d9802509ea) (w 0x10e2045c16b0cf2 0x19e4322808b040e 0x1d60b580750fb2 0x8441a181230d91)) (q (w 0x7a43f282630452 0xf3203ac16b00ea 0x42c0ef408b8b3a 0x1a8c1ae86a68133) (w 0x61c423831281bf 0x1eda0b4c67905ea 0x5412f42b7841e 0x24403a401587e2)))))) (q (q (q (q (q (w 0x101c285431385ea 0x80c07883cf0042 0x16cc13887750c62 0x5ac11480bb0686) (w 0x2ee18988d70fc6 0x80c18383610e9d 0x9b432287750c62 0x7840f381e50f72)) (q (w 0x2ee18980bb03b2 0x8a206fc0df0d69 0x1e6c26141e18302 0x2ea0f3c3970ff2) (w 0x2bc03040bb8122 0x2ec189818702fe 0xf543f1809880c3 0x207a04cc0610626))) (q (q (w 0x13d407780bb8f5e 0x9403a816b0fb2 0x10641f186c505ea 0x1f1403080990136) (w 0x802030c0610132 0x20fc3e64075829a 0x5fe18c81fa8133 0x92c17785bb049d)) (q (w 0x80617085d483f7 0xc42136c3cf0129 0xec437242ef863a 0xec437443118e0e) (w 0x1ed400443138e16 0x8e4167431d8166 0x8dc1aa42cf846e 0x23426743558476)))) (q (q (q (w 0xf4400c881487a3 0x24443043d18122 0x118a1e8c3d107bf 0x1a9221cc3e307ca) (w 0x52a221c6a10762 0x214045414b8d12 0xdf430a446382ca 0x1ecc1e683cb08c6)) (q (w 0x118e048886102ca 0xfea248c3c902c9 0x41c45a81d507aa 0xbe401c833f0d8a) (w 0xbdc1e886bd0b72 0x1ecc1ef846302ca 0x6440a80910032 0x1ecc17986bd0f5e))) (q (q (w 0x2440b2846307be 0x1b6412741078032 0x7561b8836f0e5e 0xf46003800b10a5) (w 0xf7e0b288430f5e 0xd842ff44638b36 0xf341a882d48a17 0x4d2231c46302ca)) (q (w 0x118c28cc1070032 0x34c06e81de88c7 0x34e3ac80d90eb2 0x37637583b10e19) (w 0x118c430836f0799 0x118c3e883b182ca 0x118c0b2878f0116 0x56402643b18762))))) (q (q (q (q (w 0x144a026c06900da 0x5941e683710032 0x23341ef406d8762 0x5920acc06d10c2) (w 0xf444218861103e 0x52e1a8814a8763 0xc4420383010fe9 0xf241ab84430296)) (q (w 0xb640ee83d501ba 0x41c42c886100da 0x5641d8831310a2 0xdcc1e440dd82ca) (w 0x21840b280dd10b6 0xdc41e440dd82b2 0x564430816501ba 0x5ec0b9867481bb))) (q (q (w 0x15d42c8845902ee 0x4641e78251115a 0xc7c20381150e56 0x1fcc39187270bca) (w 0xf8407383e30e5e 0xf1404787a30736 0xbdc16c8107097e 0x20fc036816505f2)) (q (w 0x14740ff414b81ba 0x101c3fa81a5040e 0x1c9c39586ab097a 0xf9c1f286910fe6) (w 0xd5c1b5882903aa 0x41c41f814b0922 0x37417b82ed05b2 0x52e28c806d02ca)))) (q (q (q (w 0xccc19e88c71135 0x1ec41e4837106ea 0xbdc179883f06ea 0x52c1b880dd00da) (w 0x41c00c813502ca 0x1b628d812a8033 0x138206ec8cd0f5d 0xd942e941078032)) (q (w 0x1f1c261414b8b16 0x59618183cc82b3 0x155a0ffc3751061 0x20cc2a043018032) (w 0x643ae430383ea 0xc4e0c085408623 0xe2a0f0c1f303c1 0x23a2199c7c70032))) (q (q (w 0xcf61f080e707c6 0xd4637684c70dd1 0xdce39e84c70e71 0xe2e38784c70e15) (w 0xec636f84c90dd9 0xf4627a84c90405 0x4f430b84c90e2d 0x1c021efc01905ea)) (q (w 0x1cca1f0c70f0992 0x1eba1f2c737098e 0x7742e8444386de 0x124600c887c88c7) (w 0x170a25fc0870bf1 0x212442a44e18032 0x146600c877e8a27 0xe321dfc019077d)))))))) (q (q (q (q (q (q (q (w 0x641c4438d8032 0xf0600c83c08713 0xd2a1dec0190779 0x641a6434b8032) (w 0xd2600c8348869b 0x21ea1c7c019071d 0x6440b451d8032 0x155e00c88988a9b)) (q (w 0x13122bac0190eb5 0x642e044c58032 0x167600c877c8b37 0x1ea2dac0190b89) (w 0x6429d407b8032 0x98600c82608a77 0x1d7a019c0190065 0x642e445b78032))) (q (q (w 0x16ee00c87648b73 0x1da22e0c01911f9 0x6417a45c38032 0x63600c818c85eb) (w 0x173a27bc01909ed 0x6423b45c58032 0xa9e00c82a688ef 0x16c219ac0190669)) (q (w 0x6401245b18032 0x171e00c86e2804b 0x5a229ec0190a79 0x6415741698032) (w 0x18600c8060855f 0x108a2e4c0190be9 0x8b439f40198032 0xd1c33e44238996)))) (q (q (q (w 0x1d2c2cb85b28b9b 0x108415c45cf88a6 0x12260f884888843 0xd222e8c5530695) (w 0x5b226ec4c109ba 0xca0b6c1f503e2 0x23c29c416f82de 0xf5420145f58152)) (q (w 0xf0415884568c2b 0xac617285650b22 0xb9604180a90a71 0x18be2ce87950779) (w 0x14e2320c4c906ba 0x185439a46458106 0xd943a1873f0b8e 0x12d410981d9027e))) (q (q (w 0x17ac39583bb111e 0x1bf446a8611018e 0x1d621ddc3b50bea 0x6fc39a80bf00ca) (w 0x89c3a188550b8e 0x223c25a81d9027e 0x1bac1b2873f0e56 0xd9439f84cb075a)) (q (w 0xed42fa86fd11aa 0x16ca032c6b30042 0x83c10580b71022 0x1a416c862e816f) (w 0x19439f80b90996 0x841dd80b706ca 0x7437e86b311aa 0x17d4046801b002e))))) (q (q (q (q (w 0x31c2f583b50a72 0x19605486450c22 0x23d416c86410e85 0x199c2d9406980d6) (w 0x840348189031e 0x1c3401b83970d66 0x17ac04386450dfa 0x18b406180c50c22)) (q (w 0x7bc2d9406580ca 0x22342d9406983e6 0x1da05cc57f0b02 0x10341a48027061e) (w 0x13cc2a981a3081e 0x131c2ce8519055e 0x21541b0873f035e 0x1a6405b874306ca))) (q (q (w 0x23400b813f0042 0x1c3429c86b3001e 0x2e40ec85f50dfa 0x13ec2bf84e309d6) (w 0x19439580c90152 0x3e02f80ad0c22 0xf2a00bc2890719 0x9e032871b0746)) (q (w 0x13c43c2820b0165 0x2a4044833b0126 0xadc3a482ed0f62 0x165c18985b280ef) (w 0x1dc1a040b7856e 0x1c6c05b85f50516 0x9c224800f00ca 0x100203bc72b0daa)))) (q (q (q (w 0x6c00e8735080a 0x77429c8019055e 0x131c03080a90d32 0xb641ab86110e86) (w 0x1dc33e817b004e 0xd1a05bc00f0bd6 0x9c032871b0326 0x1dc33e872b0daa)) (q (w 0x843594027801e 0x9e01380b700ef 0x217c19d821309e1 0x1b54395881f0cba) (w 0x9c39f85cf0e96 0xe8c00780650e36 0xf22007c0650e36 0x1c6c00780278746))) (q (q (w 0x96400b400f80ca 0x154c2af834b0692 0x1bf438680770b3a 0xe443d7844304e6) (w 0x1cac1e683cb06ae 0x1c6c32d87290daa 0x10f4159401780ca 0xc94020829b0732)) (q (w 0x152c26684fd047e 0x16842d1825900de 0x6c4240834b0692 0x15d42a9840f081a) (w 0x155c2ce8107055e 0x1bf434c807703ba 0xde41b5874300c2 0xcb41cd83c906ae)))))) (q (q (q (q (q (w 0x1cac00b82d90afa 0x196c36987290daa 0x3042f580650e36 0x1bac308800f0c5a) (w 0x131c28b8742802f 0x19438d86d50e56 0x1bc441180d28083 0x1dc0ee85c70e6a)) (q (w 0x1cac3a180610d32 0xd5c22486110daa 0x159c25688c10586 0x1cac020801705f2) (w 0x17ac032871b0daa 0x1844007862d0182 0x10625d846a802f 0x16ca037c2290262))) (q (q (w 0xd94423806f02ba 0x1cfc0ca83050366 0x18b406085eb002e 0x19438d8611001e) (w 0x12d43dc85cc801f 0x28c36a872b0f46 0x219400780650e36 0x1d9c0c785cc802f)) (q (w 0x1cac3d5820d0b66 0x1a411282290daa 0x3c032871b002e 0x5e09e853a801f) (w 0x19626484230e85 0x1242037c10b0805 0xc641c740b78632 0x3260d286b08173)))) (q (q (q (w 0xc82069c24b04ed 0x64e26080f9034a 0x8f20d8c1a509b9 0x54403a41b3882e) (w 0x5461cf83ca80eb 0x128a11ec3910711 0x59426a4289895e 0xace199854e8537)) (q (w 0x1352161c3550d79 0x212c01942ed8f32 0xd32187c1d9082a 0x76428c43138632) (w 0x116408385908643 0xcb62a9834c864b 0x16d216ec2dd0b35 0x13a430f4333906e))) (q (q (w 0xc40a81348683 0x18040608340869b 0xd342d385dd010a 0x106c2344085826a) (w 0xc2e0de830a8683 0xf021a6c5850b69 0x16343d7438985d6 0xe5c1c6438f8b5a)) (q (w 0xe6c20c88908733 0x61c0b843bb8f5e 0x10062a4859c8783 0xcca201c1dd0ae9) (w 0x8434043338532 0x10662008570881b 0x89c112812902a5 0x108e2e8859c82a7))))) (q (q (q (q (w 0xa1427f443d84ae 0xeca235c2d305aa 0x11ac2b344818556 0xd361a68434895f) (w 0x1312235c46b0795 0x69429d44bb9146 0x11ae235879089ab 0x16ca26ec3010d65)) (q (w 0x89c11281290382 0x1b940bf86da89c7 0x13a636e86eb0dce 0xc4a275c7dd0e29) (w 0xfc384431384ae 0xde61bc8484807f 0x11e0018047005d 0x8a2242c86f0ce1))) (q (q (w 0x1f840eb44f1830a 0x1a9a279c48d03d2 0xf7e30b83df0992 0x1ae21d8c22d0761) (w 0xdd42cc42cf859e 0x16bc333809289f7 0x208401c80b3013a 0x20fc0e5801d0f9a)) (q (w 0x7601086ab05ae 0x1e7a04ec35f0695 0x8401d81cb8036 0x840e5403b80a2) (w 0xec0b8803d02e6 0x87433284a9003a 0x71c350401d8042 0x1f8401086a70d3e)))) (q (q (q (w 0x130403081e9091a 0xba420684c1004a 0x74206403b803a 0xe419f84ce803b) (w 0x20fc04680910112 0x84350801d0076 0x139c25880b0803b 0xee03081e90446)) (q (w 0x7a401ec4e704c5 0x121c059405180c2 0x7a43f280510162 0xb5a01dc03b00c2) (w 0x55c13140518ee2 0x7a43f28123016a 0x7a4114801b00c2 0x7a4471408980c2))) (q (q (w 0xc92046c0e500c2 0x10141fb82d505b2 0x98c423830b02ee 0x12bc25640b180c2) (w 0x234058871905f2 0x1f9404480e50226 0xcc012806103d2 0x55c05a40898036)) (q (w 0xf2046c07f0452 0xf603081e90112 0x238a044c1570b51 0x222058c2290246) (w 0x98c114807f0376 0x632044c1e9091a 0xf43508263040e 0x664030801d0076))))))) (q (q (q (q (q (q (w 0x2d40588882816b 0x2d601d806103d2 0x1b6c1c880b70db9 0x18c1b888790dd6) (w 0x55c17381c51192 0x2d4131822900fe 0x9401e86b90dbe 0x7a43f2803b0066)) (q (w 0x98a012c01d00c2 0x7a43f2816b011a 0x72419d807c8077 0xf6243820d042a) (w 0xee441801b0075 0x18e31884c70405 0x1f603f816b096a 0x9403e80890075))) (q (q (w 0xec08180b08077 0x794072834303ca 0xf14221808a80ff 0x1eac0b5878b0a22) (w 0x844044c2270f46 0x5ac39386d10c62 0x1b64044408d8faa 0x234263872f0c9e)) (q (w 0x1fc01283510faa 0x1fc01d88e2804b 0xd0a01dc02503d2 0x2260f4810b02d6) (w 0x235c044832f03ad 0x7a43f2807f0076 0x13242f64025804a 0x5ac1e8403b8bc2)))) (q (q (q (w 0x1fe11686790fb2 0x226012822d00c2 0x1e8c1e588ed0f5d 0xb3c046c2f70872) (w 0x226012808905ee 0x19e43ec816b05cd 0x882012c089004a 0x752044c18f03e6)) (q (w 0x8743bb40b586d6 0x42e26583888207 0x11a089c4cb0561 0x10e4412404781c6) (w 0x6661aa826e8247 0x720ddc355117d 0x131c00c41c98432 0x72e11982ee8033))) (q (q (w 0xc3a01ec1f10079 0x131c2e341d58042 0x79626585c883af 0x120fdc24303f5) (w 0x1f52002c1f303de 0x17a203fc06100fe 0x2aa10cc5ed098e 0xd940358213006e)) (q (w 0x1fc03e8305032a 0x15c0b5800c80d7 0x19e4035802502d2 0x1ee4031400d8fb2) (w 0x15c0b580330fc6 0x1304035800d0432 0x1ad2006c061004a 0xa82012c6b1098e))))) (q (q (q (q (w 0x186072800d03d2 0x5ac03084f30019 0x219400681e90452 0x1092006c00d03d2) (w 0xb643ac406182fa 0x1f606385b680d7 0x1560c281f100a9 0x4d2015c02b0101)) (q (w 0xb7c358407f801a 0xc6c01587ae8103 0xe8c07280e703e6 0x12f2015c39f0736) (w 0x1184213416982ea 0xb04223416b851a 0xb0c0ec855882eb 0x78c10a86850d3e))) (q (q (w 0x2c36080ef0a72 0x78e1c887af000e 0x7a624e821f0979 0xf8c07780b310ad) (w 0x8541bc83c7025a 0x4b41f181e303d2 0x11439e41e3883a 0x102c204865f0dae)) (q (w 0x116422b83db080e 0x343dc87ce808b 0x10741278007046e 0xf241cf839b01d6) (w 0x5ac1e641e987aa 0x1bf20f4c0e303d2 0x156434242158232 0x7a414442198d82)))) (q (q (q (w 0xd5406e41e98792 0x3761e483cd01d6 0x88612b83cf1159 0xe8c312861d0f5d) (w 0x1aac34f87ae84c7 0x89c0f4885484df 0xa2600680e90422 0xd02150c13d0669)) (q (w 0x84c42a42b18322 0x195401942c1801a 0x1ce40bf8732859f 0xba637d873f0e16) (w 0x1c2437782210e0d 0x22d41e642ef8e1e 0x541f7430b8ff6 0xc6415988dc802b))) (q (q (w 0x48408d83f08567 0x1abc1e786ac8243 0xc961d08694861f 0x40a197c35d0b6d) (w 0xfac2fb433b827a 0x4ec19a433f801a 0xb8403e413b831a 0xd062a9834880fb)) (q (w 0x18fa1a1c55b05a9 0x43427743798992 0x6c618c81b08713 0x1c6364807110e5) (w 0xe863d2801b0f7d 0xf0a0aec15d044d 0x7c40a943c7801a 0x2bc0b681711036)))))) (q (q (q (q (q (w 0xbdc23540af8452 0x1dc26241538e56 0xbde0c7834682db 0x1943a181c70e35) (w 0xfbe36a872b098e 0x54e03281530e35 0x8a42d981310135 0x6541a343f7908e)) (q (w 0x19f40a987d907ee 0x4761c0811c82a7 0x16cc1f782f70a81 0x1d0c33e820d0422) (w 0xbde0a9873f098e 0x16cc1f784b5068d 0xbdc11281f503e2 0x54c39f84c70e86))) (q (q (w 0x15cc2f941538cfa 0x68c1ee84d300ea 0x3dc079804f0a76 0x1b4c32d84770676) (w 0x4f400686990e52 0x16140b684df0a1e 0xa8217bc0770b6a 0x5dc1a3c227040e)) (q (w 0x1e9404542f785ee 0x1d43fb408b85f2 0x1bac199809500b2 0x8942a281f10116) (w 0x14ec15081a3040e 0x3dc0798735035e 0x11dc19d85b301e2 0xd1c0bb818f0312)))) (q (q (q (w 0x3434c82f70bd6 0xf54359813d0e1a 0x16140b684df0a1e 0x1462045c0770b6a) (w 0x4ec0e8409584a6 0x89c114820703b2 0x1cea07bc4c50a36 0x22e0a9867d0116)) (q (w 0x108a09dc3990c59 0x1d0c1ae84f70e8e 0x5b603b800f045a 0x18b43a181f7111d) (w 0x171446a82f786ba 0xbe638d82eb0a9a 0x3e427b806b0e69 0x7443a188d50126))) (q (q (w 0x8940ec81f100d2 0x3dc0c785b3041a 0x1cfc17c85eb096a 0x13143ca851b02da) (w 0x1dc39486d30b3a 0x1acc00686990cfa 0x22c38d81530e1a 0x1ae1a286eb001e)) (q (w 0xa9c00b81a30645 0x16742af87290752 0x17d431640f780ee 0xd9c1b180f702db) (w 0x184437e800d0d32 0x5b207bc70d001e 0x1cec07b851d072e 0x1bf4043800f00ee))))) (q (q (q (q (w 0x1acc33e806b0e1a 0x1ae045871b02a6 0xe5c2dc82c90b89 0x1bf400785f50c5a) (w 0x27416585b681ef 0x16742a9861111aa 0x5b638d80f700ee 0x1cfc25a806905b5)) (q (w 0xa9e16382df0cf6 0xa9c2e282f70b6d 0x1ac07b800f02da 0x1c340a9808b0e36) (w 0x1ae359867d00ee 0x130a045c2070669 0xd741a540f78722 0x7740e8415384ae))) (q (q (w 0x5c4410814482db 0x61c42385b2854f 0x26c09387b900d6 0x1442164c06b030e) (w 0x6040be85b3041a 0x83427142db80d6 0x1ac0c0817d0b66 0x1bac17982d285ef)) (q (w 0x157c1c684c3052a 0x7c43a184c70b3a 0x1c341c887af044a 0x1b5439582f705b6) (w 0x5f42d9820d00ee 0x1cfc39d806b0302 0x103c06d42db8592 0x1d411585330e86)))) (q (q (q (w 0x115c202827d086e 0x137c1c8833108b2 0x16dc18885910226 0x19417584dd098a) (w 0x1b4c32d82db0e36 0xb2439f80770e52 0x16cc0d7850702ee 0x36e035818102fa)) (q (w 0x1cfc1f7808b044e 0x5c4035408b8592 0x141c0c388128457 0x7ac08c427d80d6) (w 0xb3403d825107d2 0x22c375407b8532 0x1acc115813300f6 0x1bf43a1878d0a56))) (q (q (w 0x184446a836906ce 0xe5c316873b05ca 0xed439486d3072a 0xcc41ab85b50a8e) (w 0x19403b85b70622 0x1ee3868449001e 0x18441ae80870df9 0x1dc2db874306d2)) (q (w 0x1cfa045c00f00ca 0x20ba03dc07b0592 0x1cfc2d9845903e2 0x1ac0c3817d0302) (w 0x16dc1ab81070b22 0x5dc007806500ee 0x1c3203dc08b00f6 0xa542d9857f0276))))))))) (q (q (q (q (q (q (q (q (w 0x17ac02a82d30cee 0x1cfc16f82eb0dd6 0x166c3e3806b045a 0x1ec16c806500ee) (w 0xd940af85b280ab 0x1cfc233867b108e 0xb6413e86eb05be 0x1cfc234865500f6)) (q (w 0xb6403586eb05be 0x108a045c07b04fa 0x1cd413486fd06ba 0x6b4234873f07e6) (w 0x5cc16a80f104a2 0x194270857900d6 0x1d0c13e82d900ee 0x156045807b00aa))) (q (q (w 0xca40ba81e30855 0xdc41c3406581ba 0x36c359406580ca 0xf2438d400f801e) (w 0x1ebc37a807b80aa 0x1cac18f83f904ce 0x1c6c37e83d50daa 0xdc43fd408b80aa)) (q (w 0xca43d7807a81b7 0x49c06d872b0daa 0x1bf4045806b001e 0x207a03dc0550e36) (w 0x1b54395807b0776 0x3c37e80550e36 0x1ac4108538801f 0x1ac0b9806b021a)))) (q (q (q (w 0x5f40a185b280f7 0x22e035807b0302 0x20641fe40db83b2 0x108c26282510a36) (w 0x1d0c1858361098e 0x22c03481f10c22 0x1a6439f85b301b6 0x340c3818102fa)) (q (w 0x1ac02a871b00ee 0x3e03d83d5001e 0x1c6c36a872b0f5d 0x138c25e406980aa) (w 0x5f42d9820d0f5e 0x1b54395845f0302 0x1ee02a871b00d6 0x211c3dc884b0b65))) (q (q (w 0x1baa045c06b0452 0x1ec04540db887a 0x1c6c03483ca80f7 0x852034c07b00aa) (w 0x3c39a870d0ae2 0x1524123873b00f7 0xa2c16c80770b3a 0x1a417986eb0506)) (q (w 0x36a045c0550e36 0xd5c14286fd05aa 0x1cd403b83cd11ce 0x15438d8245001e) (w 0x1a4045872b0daa 0x1cfc0c387e6801f 0xf3407e8743098e 0x1c6c03586d50e56))))) (q (q (q (q (w 0x5642a1406b80aa 0x219c1c8870d00f6 0xbcc14582830dd6 0x91c007806b05b2) (w 0x15438d873b00d2 0x68418b8478801f 0x161c2c484cd0a62 0x47c227843f0766)) (q (w 0x9e401a8013029e 0x16d43b1804308ee 0xd34155859b0ffe 0x15b44564055879e) (w 0x7426385b50ec6 0x18242fe85ff0f62 0x1a61b8861306d6 0x5ba035c60903f5))) (q (q (w 0x9d4022817702c6 0x10bc099814d01e2 0x541a683f1115a 0xa542c887630b0a) (w 0x41c2da847f08fa 0x131c20385c300d2 0x3c1e7806b0c1e 0xd5c1a286070c16)) (q (w 0xa941b8861306de 0x17f42ff801d1052 0xdac378860d0c12 0xb3200ac6090bfe) (w 0x1db42da82510a8e 0x11622484c705c6 0xf54022881f0c1d 0x184c41488790b96)))) (q (q (q (w 0x82400a860d06e2 0x18242fe87af0c06 0xf54022406986de 0x10ec09c8430808b) (w 0x22b412a853709ae 0x6dc090847d0b0a 0xabc2e185b50af2 0xf3c2fc802109c2)) (q (w 0x183c2638407001e 0xd5c30385fb0be2 0x18242fe8829054a 0x1a430580150c1a) (w 0x2ea00ac3710c26 0x17f400a806986de 0x1ae1e480158c12 0xbb203bc4010599))) (q (q (w 0x1ee00a85fd0c12 0x22e15d88cd0611 0x1ac04581650f5d 0x1ec00a85fd0c12) (w 0x17f430487a280d7 0x541e6806b002a 0x184c116860e802b 0x16c2035c4c90996)) (q (w 0x17dc00781a5012a 0x1ac2fc800d0412 0x1a3204ac60500f7 0x181205dc6970996) (w 0x34289406b80d6 0x196426583aa81b7 0x37617a83df045a 0x1ce2086c4cb06f1)))))) (q (q (q (q (q (w 0x1a4176411f845a 0x1a40d8813480d3 0x1c8c36682ed06ae 0x1a540ee810d0e2e) (w 0x4860078709001a 0xedc17687af08dd 0x47c30b81210c1a 0x1c8c36681610d5e)) (q (w 0x48639c810d0e2e 0x834138818f05a1 0x1b9c1148865044a 0x11241b98723038e) (w 0x49e08687170d9a 0x89c0ad83c502d1 0x19a410884b50512 0x3f40b0812703ea))) (q (q (w 0x1b3422483730e46 0x49e08687170242 0xe3c1e4802b11c5 0xdcc09381f70702) (w 0x43438b81210892 0x4860b086cd0e46 0x104a06ec16101b9 0x23435083cb060a)) (q (w 0x3401141278d3e 0xd940ca80408273 0x1ebc1e282910826 0x23417686a1024e) (w 0x4f4355869f004a 0x15f420940418242 0x49e355869f0736 0x1a8409382ff0825)))) (q (q (q (w 0x1aac02081c701fa 0x374090813d0d3e 0x1a5c263869a8083 0x43438b40dd801a) (w 0x40c3a6863c821b 0x20aa093c8630243 0x132435a413b8982 0x232c27c41438d4e)) (q (w 0x148428684d90206 0x3e40d281fd0a46 0x8e441e86b8829b 0x566176814f846e) (w 0x11340ac84430271 0x1f4c1d1839f029e 0x26a0acc7d30872 0x104409c415f87c6))) (q (q (w 0x19741bd833908b6 0x57c03482ed0796 0x53e04d8159029e 0x694021857703f9) (w 0x1b0c26486d882b3 0x81c0ac800e82c7 0x88c3ef81c30286 0x1f5c20281310836)) (q (w 0x26c0c8800d045a 0x53c08680410992 0x5d620d809a82df 0x148c23285850ed5) (w 0x81c0ac81fd080a 0xf3c0d281d50446 0x43400781910892 0x1cb436b800d0fae))))) (q (q (q (q (w 0x1f7c2508143045a 0x104006816f02ea 0x12f20b7c22d029e 0x7b20bac2fb092a) (w 0x193c0ba83d10316 0x89a0bac09b045a 0x26c0ba81a188c2 0x5bc0a7822d0c9e)) (q (w 0x91c143834282eb 0x7bc1e841ad8852 0x6de11682250fb2 0x1ac45d81dd0361) (w 0x6c600681350fae 0x1f640eac20d07a1 0x7520dbc22d036e 0xe840d841d58422))) (q (q (w 0x1c0400783d5035a 0x13240db81430136 0x340af816f02ea 0x53c0b183b102c2) (w 0x6b417e416f845a 0x774389851508e6 0x343eb810d0992 0x6dc03583b102c6)) (q (w 0x58e116814f0fbe 0x76411181770275 0x58c36b872d082a 0x23c3df87df01f2) (w 0x434224804102c2 0x1f5c0d281d50762 0xf54006822d029e 0x4d445d82b28277)))) (q (q (q (w 0xe4409d83e1001a 0x53c0db822d02de 0x8b40a7800f0286 0x53e259816e8277) (w 0x221c09884b70445 0x5bc09d8191029e 0x4ee0c882268263 0x3c006814d0fad)) (q (w 0x50c10386330fbe 0x4ee11680410276 0x148c2c2850107c1 0x81c0a181a503fa) (w 0x89c006822d0fae 0x64409d8437001e 0x4ee08681310082 0x15c11381950075))) (q (q (w 0x4c4116813b03aa 0x89c22e809a8077 0x4ee0d0809a8263 0xa4409185030f5d) (w 0x26c116800d079a 0x4ec01d81610872 0xec09d83cb0262 0x207c1bd81388247)) (q (w 0x3bc0af83c90cba 0x84c108820d096e 0x26a01dc03b0246 0xee01d81911142) (w 0x48e35884cb0d4d 0x4c631884cb09e9 0x4c209dc189031e 0x49a09dc13b0a82))))))) (q (q (q (q (q (q (w 0x10540c981d908f6 0x10d421882310896 0x48428483db0b06 0x4862468103079e) (w 0x49e38a84cb0e65 0x8120a1c5bf07f5 0x7640e7414f8a3e 0x69411284c102bf)) (q (w 0x136401d800f0246 0x48c0d282050a42 0x58e01d800f0082 0xe8c0b7c3710271) (w 0x56c0cb84bd03d2 0x1ef20bac03b02c2 0x65a0bac17503ea 0x894094849f03d2))) (q (q (w 0xec0b183eb02ea 0x864137417582c2 0xdc41be882d026a 0x3ac0f48391073e) (w 0x4a40ad819702d2 0x86a0adc00d03b2 0x4fc36481c700ca 0x484183833d0286)) (q (w 0x8940f880ef0eea 0x58c0ba8189031e 0x340bb800f07aa 0x89c01d804102c2) (w 0x89c0ad822480cb 0xe7c3d7882d02ca 0xec39186cd02c2 0x4fe032810d001e)))) (q (q (q (w 0x89c11282ff02b5 0x1c8c086800f027e 0xec0b080650d9a 0x8940ad800e80cb) (w 0x1a1405d8517044e 0x58400680650d22 0x71c2d240658076 0x1a1405d85170ba6)) (q (w 0x2ee01d800d0d22 0x4fe1e4838102dd 0xa3409c81f70955 0x12e43d7808b078a) (w 0x71c07e8213027e 0x1c7a07ec0650076 0x5ec0078121067a 0x1c8c39386ab0bca))) (q (q (w 0xec0208161001a 0xfec365413f8176 0x15040a680b1025a 0x3f434f80ef03ea) (w 0x81c01d804102c2 0x4fc1ea800f0176 0x2c60328211041a 0x130420f82b507f5)) (q (w 0x76c24040fd834a 0x105421a843102f2 0x3f409383cf0242 0x195c39286cf0bd2) (w 0x434246803b0082 0x3f40934117822e 0x45c26587450242 0x43401d804102c2))))) (q (q (q (q (w 0x4840bb84da81fb 0x43401d8041024e 0x107c0a184da821b 0x136407e806b021a) (w 0x7f429185210b0a 0x2c40918131034a 0x584006800f07aa 0x844103803b0082)) (q (w 0x1ae05d8065041a 0x834108803b0275 0x562058c06b00ca 0x3f607c812108a2) (w 0x1b44366869f0d96 0x1c7a086c03b0082 0x1c8c39386ab01fa 0xec020810d0a2e))) (q (q (w 0x1ac05d8065040e 0x189c28b40658162 0x341ea8065067a 0x3c058806b02c2) (w 0x39c075806280cb 0x1bfc1f2406b81da 0x76407880f90452 0x148426c812b03a6)) (q (w 0xf5402084c1040a 0x3740078025034a 0x40a058c03b00ca 0x81c284822702ee) (w 0xf940d2814d029e 0x58400688e9004a 0x3c1ea80dd0082 0xec03287d50616)))) (q (q (q (w 0x834031403b8162 0xdc40cc40418422 0x136a032c23b0482 0x7c409840b18322) (w 0x81c3e140bb83ea 0xcc2b487d481fb 0x1ec2081c4c10076 0xa641a882d3107e)) (q (w 0x1582035c06b052a 0xe44035838d00da 0x7640e088df0a22 0x60403180dd044a) (w 0xdcc012810302fa 0x89c0c3838b001e 0x96260803b0066 0xd5c1b888dd0269))) (q (q (w 0xec3dc803280c7 0x2ec112406b8982 0x1b6012822d00d6 0x144433683910565) (w 0xd5c1b8849f026a 0x23341ba87ae8177 0xe443368559026a 0x1dd405d83c9079a)) (q (w 0x7c400780ef085a 0x1ac113822503b2 0xcc039800d00da 0x9601284c10076) (w 0x71c1b8821b02d5 0xf2c25286c90d7e 0x12dc25887e50792 0x190c0208061043e)))))) (q (q (q (q (q (w 0xcc0c381810262 0x83410884c10076 0x3c407e4041804a 0xcc0208173034a) (w 0x3c01284c10076 0x1860c0856e8083 0x941068211085a 0x130401d8033001a)) (q (w 0x1843ba40418082 0x94108820d0082 0x96260803b0066 0x343438875057d) (w 0x10601284c48077 0x18601283210449 0x12ea035c0250a31 0x87426a81a502ce))) (q (q (w 0xf7400b406d804a 0x37609e847701e6 0x178c2eb85e70baa 0x5dc02b805900b6) (w 0xec10e81890292 0x1a8202cc02501d2 0x1b8435b821d01ba 0x176c02780530dce)) (q (w 0x5240bb8059004a 0xee074803b0312 0xefa027c3d511d1 0x9424b4053804a) (w 0x16e012849880b3 0xef206ec02508a9 0x9422c40e9804a 0x3f6012851c81df)))) (q (q (q (w 0x1382081c025020d 0x942cd4107804a 0x45e012859c821b 0xc02090c0250b69) (w 0x942db4123804a 0x4c601285ba824f 0xc4209dc0250b81 0x940c6413f804a)) (q (w 0x53601284768287 0xaba0a7c0250b61 0x942484159804a 0x2de01280b682b7) (w 0x10f20b1c02509a9 0x941a64167804a 0x5ae012841882d3 0x5a0b7c02505b9))) (q (q (w 0x942014017804a 0x5e601282a082eb 0xcba03ec02500f9 0x9402a417b804a) (w 0x96012807680ab 0x1e7c03bc1a500d5 0x4841e78524831b 0x1abc09886ac8323)) (q (w 0x7340dc816e8327 0x65e02084df033e 0x77c1fd812d0445 0xf540e687ef040e) (w 0x8402084df0e12 0x1a94007868b034a 0x199c336412d81e2 0xcc46b81730302))))) (q (q (q (q (w 0x7740788603025a 0x69403581d303b2 0x1c3c020851b0d16 0x343528021001e) (w 0x10e2038042825b 0x1a940108077001d 0x6bc46b866c8343 0x83433641ad83b2)) (q (w 0x7640bb88d70446 0x141400880fe8363 0x6c406e843b09a2 0x107c00b8033035a) (w 0x3c408d83fb080a 0xf541f481a103a6 0x1c2c38487030c8e 0x10428d81a5025a))) (q (q (w 0x8400781210b2a 0xb3c21340dd8d4a 0x129c20282910c7a 0x1d8c0968709094a) (w 0x1c1c01f847b0242 0x4343ff81a501ba 0x57c00786a50042 0x3c0d280410a36)) (q (w 0x1a2a01fc6a50042 0x45a01fc03f001a 0x1a0206ec3190682 0x3fe35786ad0c7a) (w 0x10b430c8445042d 0x4b604781aa8237 0x57e35386f301f9 0x1ac435381e50d41)))) (q (q (q (w 0xe443b80328343 0x69401080ab002e 0x30c30d86190c52 0xed40078529012a) (w 0x69400b41ab801a 0x6ae04381aa835b 0xe5c0d580b700fd 0x84345800f0c32)) (q (w 0x103c08041ab8d02 0xf5c0cb850f0203 0xbd4020815903ae 0x21740a482b70d2e) (w 0x1a3c007856b0d8e 0x76434080210c6a 0x1014027419782ee 0x124c0eb81590d26))) (q (q (w 0x31c0a585d30d2e 0x1eec18c81970bee 0x84345800f00fe 0x7641da869b0d02) (w 0x84c11282270252 0x2a404785508297 0x640cf8100832f 0x5c287859501de)) (q (w 0x10409082eb07ae 0xadc34b85d305ea 0x1a6c42e88750292 0x17dc19f856b0d8e) (w 0x8431a868f001e 0x660bb82130d02 0x174c43a81f10295 0x89c00c80c7032e)))))))) (q (q (q (q (q (q (q (w 0x660d58213044a 0x40630c80a911d5 0x174c0ca80a30451 0x30c06286970bee) (w 0xd5c20680fd075a 0x110c18d80228147 0x1a1c051868d073e 0xe4434886850c32)) (q (w 0x22b423685c28047 0x7ec345869702b6 0x1a441288285049e 0xcdc1ab83910d0a) (w 0x1a4c08385790d36 0x1a143a482d48147 0x9a41c141498d22 0xa14051824f0f5e))) (q (q (w 0x1a4434280230292 0x3f2011c40d066e 0xdc42fb868d0186 0xd5c1c8802306ee) (w 0x1a2a011c619081a 0x10341ab80fd072e 0x1fd402288e48147 0x1ec43438695007e)) (q (w 0x19741e5869705b2 0xdac1b7840d06ae 0x1a041b881230d36 0x20a401188790ba6) (w 0x28a011c6850d22 0x1864011868d0186 0xfe18683148047 0x1a2a011c023074d)))) (q (q (q (w 0x4d4206835701ba 0x37409a40238046 0x103434583ff011e 0x60a022c3570046) (w 0x30c34640a3820a 0x1a441d287af0c32 0x23c09a41058d0a 0xe4416c864107fe)) (q (w 0xeb413286868247 0xda40eb86930246 0x21d434b85970d36 0x84c113836503b2) (w 0x30c2e98619111e 0x4141c8840d018e 0x526011800e8247 0x186406085d302ca))) (q (q (w 0x414091868d0746 0x83443a41058bee 0x12d43638229044a 0x89c01d86628247) (w 0x199c21682110f72 0x31434687ab0056 0x1a1434881230ba6 0xae0828101020a)) (q (w 0x30c34681490535 0x17dc34286910c32 0xb14223403b8246 0x7040df84bd017e) (w 0x223c113836510ea 0x3a080c213096a 0x402082c027008a 0xb0201dc03b0056))))) (q (q (q (q (w 0xaf424f81c1014a 0x29610983c90a22 0xcfc2b5848b0235 0x84c05686850bee) (w 0x2b612582450252 0x2b406380a50d19 0x223c01d85d30056 0x1442052c213044e)) (q (w 0x84c43383c9104e 0x1a3400c8694815b 0x84c11380a5015a 0x6601586850d22) (w 0x31434681490791 0xec2e980190c32 0x20c01640198056 0x7dc1e680bd051e))) (q (q (w 0x3ba015c11d0702 0x1bcc09f402d905e 0x4cc0b1403b8d4e 0x2b601086ac814b) (w 0x160028029014d 0xa60f781f30011 0x29e00681250221 0x2f610480b70c05)) (q (w 0x1ac06e81a50d49 0x40612686a681df 0x3401083c30926 0x4ac1af86a68223) (w 0x10428d847501de 0x3410980190222 0xe441d18085017a 0x3be04b80dc817b)))) (q (q (q (w 0x764054808f0319 0x3400c888f0062 0x208c02640bd817a 0xa6c2be82931052) (w 0xe6c00680bd0f5e 0x25c159404d873e 0x2ec0ff40978ab2 0x8941b28855009e)) (q (w 0x50c10382270926 0xf9c1f18775034a 0x64076824901ce 0x2aa027c4b5001a) (w 0x2f4027804d0016 0x18840608602809b 0x25c2ea404f8bbe 0x3040068019010a))) (q (q (w 0x2ee46688e6812f 0x17942ec87af012e 0x13c1cf83910182 0xe7c05d4097817a) (w 0x98c05e861d0c4a 0x3bc03540bb812e 0x21430d8021034a 0x3400c80970176)) (q (w 0x25e05e804d009e 0x82400a80b70109 0xe44026804f012e 0x764035404d817a) (w 0x1861068060809f 0x19a04bc00d0032 0x19cc0c78067825e 0x186c01081a5012e)))))) (q (q (q (q (q (w 0x64047853f006e 0x2ee06184b5001a 0x19cc095818f113d 0x6942aa80970a36) (w 0x17bc30d88dd0042 0x30c31080bb010a 0x2f425a800d0032 0x63c0278228812f)) (q (w 0x13c03084f4809f 0x643538021034a 0x13404b84b5001a 0x640368484809f) (w 0x13c04a4061801a 0x304311404f809a 0x13c29485e10c0a 0x1752026c0bd009a))) (q (q (w 0x13d2027c61b018a 0x167c0834095841a 0x1a9c38281a0812f 0x2f619681168177) (w 0x3ac07380ed1149 0x53c129812a81cf 0x146c355800f0d22 0x39e00680e70082)) (q (w 0x76163801d0179 0x72075c0910655 0x92c193401d861a 0x3ac41182a301db) (w 0xd3c1a9811881df 0x9da069c0d301de 0x34e069808701da 0xd4c09a82510039)))) (q (q (q (w 0x7606982d701d6 0x1e8a069c0e70f55 0x39c3d740eb81ce 0x3be073882881db) (w 0xdb2004c0e70011 0x39c32e411181ce 0x46e07387488233 0xa02059c0e70165)) (q (w 0x39c18e411d81ce 0x49607384428247 0xa6a094c0e70739 0x39c176412f81ce) (w 0x52607388e68287 0x1b220a5c0e7071d 0x39c0e3415b81ce 0x1c6073807082c7))) (q (q (w 0x145a034c0e700d1 0x39c002416581ce 0xa60738028800b 0x92c12281290231) (w 0x6b400740e78486 0x1c5c0c380330233 0x1a9c006868d0042 0x3408c868c8307)) (q (w 0x5e2019c0210066 0xcc38b418d840e 0xcc3ec82a68067 0x512019c1830d4e) (w 0x1ea20a2c1710f72 0x8408384d91032 0x5c6006868d0d4e 0x8a411281810129))))) (q (q (q (q (w 0x5c60b881d911ae 0x202200ec01d118d 0x25e04b8233046a 0x7413480510221) (w 0x1a74010809680a3 0x2443414097801e 0x2f435d4097812e 0x84119822f012e)) (q (w 0x11ec47740978d3a 0x4460b7806b01ba 0x4720b7c36901f9 0xe4c455411d82aa) (w 0x3ba0aac097072a 0x61c153418390f2 0xf0c00685bc832f 0x60445241ab801a))) (q (q (w 0x89447f82288363 0xf1c0dbc8d7001a 0x5f40d840318062 0x22920bec00d0786) (w 0x341e185410f72 0x120c0fc41b182fa 0x38e00680e311ae 0x7740e4857b0159)) (q (w 0x229426d85f9070a 0x5f40d886b501c6 0x6ac35883c3026a 0x3401080310d02) (w 0xf541c4809281c7 0x17e40ee81c9015a 0xe1409a86b50d02 0xc4358800d0786)))) (q (q (q (w 0x6da010c1ab0042 0xc600683c30906 0xc401081f1036d 0x8600683c301c6) (w 0x16a018c7050d4d 0xfd432840ad880e 0x45a065c0cb01a2 0x8402040d18042)) (q (w 0x38e01081028083 0x1aa081c021024d 0x8407e406b8042 0x2de01080b681fb) (w 0x52208bc02108c5 0x840e8412782a2 0x54601081d28293 0xeb2066c0970199))) (q (q (w 0x84083417d8042 0x436010810c820f 0x8fa090c0210241 0x25c3c641ab812e) (w 0x604b80008363 0x4c207ac09701e9 0x8409d41318042 0x4fe010813e8277)) (q (w 0x75a0a6c0210299 0x840ac41b78042 0x6e601081e482b3 0x5a20b3c02102cd) (w 0x840b541698042 0x5d6010817482d7 0x15203ec02100f9 0x9202ac0970042))))))) (q (q (q (w 0x840bd40258042 0x2ee01080ba812f 0x1da05ec0210179 0x8406e40778042) (w 0x57e010815e81bb 0x6420bdc0210341 0x840c941918042 0xee010803a8327)) (q (w 0x4420b6c02102d9 0x840b741118042 0x5be006858a8043 0x4fa0d0c1a9002d) (w 0x126c17a41a985b2 0x3442388340838f 0x5d60ee817500d6 0x17fa0e4c55301a1))) (q (q (w 0x2620e6c6ed03ba 0x2943cf40998036 0x1a140378146839f 0x35411b80d9039e) (w 0x1540c8406f801e 0x35441f86b881b3 0x161413686cc828f 0x51c099800f0242)) (q (w 0x354324806f0a6a 0x326064869680df 0xb140258365088d 0x70405480bf097a) (w 0x84c16087eb037e 0x3c006804d111e 0x1360d281508097 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769933346462318598),(2,7969768143101006848135),(4,98967590600843),(6,183),(7,114),(10,123709487775768),(11,58827831918639),(12,12214255649),(14,127008090284239),(15,1035941725963935914),(16,544988887400054809),(17,977381185167450166),(18,481935193277063238),(19,15101264029),(20,101716369547403),(21,1121520017105690768),(22,111230362855973273595412528),(23,6494010602255776055430),(24,1008923974476439610),(25,16175071328),(29,1008892083807141920),(30,1121495824964223128),(31,112443752765100558107033684),(32,432),(33,108203325485551235583762470),(34,119309226369078),(35,792728652374745227),(37,136349979181089),(38,1396179110363324454),(39,702640713217032225),(40,1121523315238363330),(41,1585320401323098144),(42,19109863487005265641663488428377161762),(44,1693419988130136120),(45,1693419987324829752),(48,67706266068001997179019297),(49,103372345069028727178813531),(50,9187514500331140137155),(51,96768365830284),(52,132506252402882),(53,3758546994),(54,63225878470703),(55,11476746374),(56,9187564043223227007144),(57,136901815558313),(58,172630640910381),(59,63225878478903),(61,10201341976),(62,436897547668365329),(63,1753174),(64,1080917242319331386),(66,14362001441),(68,103365435662481),(69,8855432569109761081488),(70,132506252337346),(74,1008910231923916896),(75,544988887064903712),(76,113811198894218),(77,1974504),(78,1540284404713701401),(80,977395478617530508),(81,127005338443921),(82,94015962177591),(83,103365771321478),(86,13872496541113814548536),(87,136905372336303),(88,16174620825),(89,12081045679),(90,1013429227600052344),(91,63228093358167),(92,1558308699096408138),(93,72543814282106352517464096),(94,5839142982),(100,1080963973845483571),(101,1612415116274950179),(102,264949393471234821048244518918),(104,428),(105,123708951249049),(107,1491123),(108,2332742054721878693805620354924578),(109,9150666027836277719184),(110,63228026224727),(111,1117015867252219962),(112,106664775729286),(113,413),(115,132506252320925),(116,1585320401323098192),(117,123709555335362),(118,123709890822338),(119,1013429227600052418),(122,255045873156951779398740230154),(123,1558366974286454863),(125,1080943079298834479),(126,53332488683552),(127,108207347177501578609770543),(128,1008889889078853665),(129,53332220182560),(130,123707273224246),(131,420),(132,127005338452137),(133,12987016787981905428497),(134,416),(135,8855504611858042912912),(136,75259875432023019672231986),(137,15200626076826045120544),(138,1035927981128999046),(139,11437526317883374034969),(140,58827831959599),(141,121510599205058),(142,103915929821352),(143,16711024746),(145,98967791927435),(146,1013431426757615810),(147,123709488234690),(148,1013431425616593053),(149,1396179110363332663),(150,123159732002912),(151,123709555228817),(152,517972787932479526),(154,14362787926),(155,16617195862012337906097615151594356742),(156,14362575000),(157,63779392733266),(159,53332488618016),(160,12618090910408166268998),(161,132506252411074),(162,11812593802),(164,170428060852262),(165,123708078497937),(166,26391433527334),(167,63225945612343),(168,170427993702438),(169,12618117938603604238415),(170,289712427268423716297037643828),(172,66527433523256),(173,98967590600871),(174,114361021866129),(175,1008892084344012832),(177,136904298848450),(178,136904298741905),(179,56630755123279),(180,58830449360938),(181,3948067152569081397327),(182,1396182408629633049),(183,103915124400182),(184,15033819232),(186,4464630028179209642009),(188,58827899101231),(189,8855446074952719482912),(190,508960090381549647),(191,111829881547431942942285874),(193,8302025744398761345169),(198,103911029956655),(200,517973337956999210),(201,1035891140911906854),(203,16174669996),(204,8486475169637500305608),(208,517972784979501075),(212,114905475416096),(213,1805998431794724936),(214,517972784979566639),(216,1747451636638908488),(217,136905372786883),(218,8264974609920868843616),(219,544997684231733304),(220,508960090113040416),(221,8597218685024632193230),(225,8486511180284925698087),(227,11141201966),(228,343),(229,2332724718724998253256490438705158),(230,9150512885651294593079),(239,9150666051479267508390),(240,11745435801),(243,34156102444244244965359645),(255,9187577558973267247304),(256,648571678091763770),(257,1116991675178483832),(258,172627285393450),(269,8523413693231168536710),(272,886401642377635721902182555727),(278,2040049),(286,1558366973212639306),(297,499769),(301,136904298914000),(303,247614002861602096447494873094),(304,1504253408134668358),(310,109412029908202684592807978),(312,98967590600810),(317,13097638680886774136866),(331,127005338452103),(340,1630361895557636173),(342,916177787583101432530488442964),(344,132506654998697),(348,136904768684201),(352,136351522726040),(353,14497112150),(358,12322906976431257542726),(371,927840490828922958),(372,13651671604913836523570),(375,886440030015614491292758392911),(376,941366134862651530),(378,1425454),(385,16711876777),(387,1035926881885814886),(391,126451555524666),(393,12618090917005437362255),(402,1035927977571672118),(413,91277847448039477437923375),(420,188022394642514),(426,14497276099),(434,16174776465),(447,132502963167313),(450,1117010365533331514),(460,1558298803491651613),(468,1558298803491717149),(471,113259361812527),(476,11745411217),(480,16174669994),(489,194621209362531),(490,227),(491,100059182391339),(511,100066095317046),(528,136905372663977),(544,1035886192102858791),(553,16712081577),(580,136903694917813),(583,16174669990),(585,12617900177),(602,1417361),(607,14428880920),(609,1558304301117038671),(620,3449143),(623,3547451),(628,13651626560120932646962),(629,1035951067315855456),(631,9150666051479267565734),(632,12349464721),(637,9187491977384999534737),(645,7600743172038122463310),(647,3547439),(653,3547447),(659,13872496542762679066649),(662,16175136941),(663,11342651537),(666,126453099315302),(670,12618608837559453409359),(676,3514703),(677,3187027),(680,100064820248630),(681,3514711),(686,1121523315976298665),(687,3514715),(689,9262121066),(693,12147990681),(700,3449191),(703,11611119761),(705,3416427),(711,1049465169229701254),(713,16711876789),(715,16711590045),(719,3449203),(789,1008923974476578905),(795,10537189482),(797,127008760193063),(799,8053981290),(819,1482905),(823,1116976276981882938),(831,9150666051479267893455),(867,101716369547318),(889,123155772055610),(898,963853889651286074),(933,16174653597),(939,11745443879),(940,127007553347719),(954,98967590600762),(956,123159731847264),(960,13960339527),(970,3514721),(975,9262121018),(976,10537189434),(978,1040455773166624934),(979,126456052441222),(980,1433766),(987,12617900205),(988,1433773),(989,9150593984536427307062),(999,8523413684433464967302),(1004,1974445),(1016,13960339595),(1020,12987016787981905813536),(1022,13208332681418425950255),(1023,3416435),(1025,11745444009),(1041,117659959230603),(1055,1695939),(1058,13355929156955920621615),(1059,1482928),(1061,12416573609),(1074,1507501),(1075,15101296841),(1083,11745443985),(1094,12349415569),(1095,1507485),(1111,1121523315976634537),(1112,1008892084679827514),(1122,100949475365906288218857546),(1126,14430118089),(1127,118761684885575),(1128,12617908281),(1132,1666466560019808338),(1136,16712007861),(1137,1080965077316993168),(1146,16711549081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2260485 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1aa06ac4f105e9 0x1ae0d2814f04a6 0x1e8430d4121801e 0x3400c808f0242) (w 0x3e402641478186 0x1ee0a3807a829f 0x4b200ac0150c09 0x184007412d80f6)) (q (w 0xbc0c2807b0d4e 0x188c06085e101ca 0x892030c07b002a 0x18425a8227036a) (w 0x3042f08037011e 0x1ec00a812d0c46 0x63c0c4809480c3 0x254033802e812b))) (q (q (w 0x1784047803700c2 0x5409686230182 0xbe03d877900f6 0xde09781250305) (w 0x6405581210f41 0xda030c08f001a 0x18601780610016 0x4842ea80c10c35)) (q (w 0x3400c80a900cf 0x256030807b002a 0x2aa072c1dd036d 0x30430e4095812a) (w 0xdc402540ab8bb2 0x36a025c02f06aa 0xdc407780e70426 0x254025802702c2)))) (q (q (q (w 0xb0a013c061005e 0x1861218345016a 0x21da025c04b0155 0x256005800700de) (w 0xbd403d80150096 0x3841604027804e 0x12e0548371011e 0xf241e688cd0251)) (q (w 0x1ec00a80670096 0xbc013800d0032 0x21c0178027006e 0x2440908550802b) (w 0x9e054808f0f3e 0xc3ac826b05e1 0x83c2978270805f 0x15ac138404b8416))) (q (q (w 0x12602580890092 0x1643280050c6d 0x2fc002811b0141 0x1b34432827100f2) (w 0x16024804b0112 0x140f7857f04e1 0x3a002c04b0112 0x18ac042870901ba)) (q (w 0x1600283b5002a 0xe443dc810f0979 0x11ec39c82eb01d2 0xd7402c820f0e96) (w 0x7cc0f7873d04e2 0x16ac44781d903ee 0x344071860d0f2a 0x21400285e7018e))))) (q (q (q (q (w 0x22341384005802a 0xa633384b50052 0x3142f380c30c1a 0x20c2b180050c52) (w 0x1431480c30c1a 0x1c241cb813f000b 0x20c01485628093 0x199c3ec82708053)) (q (w 0xbac39c804b8162 0xa42f380050206 0x23d40bb802c8053 0x714138402d83ee) (w 0x55c11284a70606 0x1cf40fb88f5044a 0xd5c04386f906ba 0xdfc0ac40298052))) (q (q (w 0x1431f81dd0206 0xa4306800d0d2a 0xbac39c81870e72 0x18a410984930bce) (w 0x1407e8103072e 0x61c05740598e12 0x1edc13840678e7a 0x18a4109859300e6)) (q (w 0x1cf437382df0092 0x18341b480670e72 0x19e02c83570052 0x6c2c782b90229) (w 0x164c059401b801a 0x19c00e801b02e6 0xd5c31583690e7a 0xa430683b500b2)))) (q (q (q (w 0x14636680508037 0x3e4357804d001d 0x10428d86950e62 0x34028801b05ea) (w 0xb643c0809c8037 0x1406881030aa6 0x6c31586f90c1a 0x47a00dc3b50052)) (q (w 0x141da862b0372 0x14600d86e70052 0x1fe41ab84210e71 0x1594373800501fa) (w 0x18fa02cc01b01c6 0x165c31483970ff2 0x1c240718565091a 0x19e002801b0dce))) (q (q (w 0x9c42f3818b02b9 0x16416c82e10e72 0x15941cb80490ff2 0x6c373870901c6) (w 0x18a200dc067000a 0x6e028801b004e 0x9e31480290582 0x16c13f807702a9)) (q (w 0x16ac04f80530a4e 0x1c2407184ed0aca 0x1a540ee80050e42 0x6c39e8369001a) (w 0x9c0d780290c1a 0x8439e40278d5e 0x14014860d0036 0x141cb8708800b)))))) (q (q (q (q (q (w 0x5cc17a4005804e 0x4400981308037 0x1ffc06482e88027 0x154c29e4021821a) (w 0x37c0bd402781a2 0x1260e580bc8053 0x1cdc39e82df02d5 0x146376870f0e82)) (q (w 0x14e1ab801d01bd 0x1a8202cc8cf0599 0x6ec251405b8102 0x7fc18688d880cf) (w 0x5bc11240738332 0x142c376407783ee 0x1ee0ba85f880f3 0x2061e588670611))) (q (q (w 0x522002c0050e2d 0xcec07c817711a2 0x2460f083068113 0x33204ec1e105cd) (w 0x69c0ce80d904ba 0x3fc0a881930816 0x1ab431c86a901f2 0x15e426c86af0d02)) (q (w 0x1e4056409f820e 0x1ba437286ed039a 0x1a9418986a080f3 0x2ae0e480a18d5a) (w 0x1ad2056c16d0d69 0x1ab435885f901ca 0x17400084e4815f 0x1760c281448003)))) (q (q (q (w 0x63c0c4820d0ee9 0x48a059c229044a 0x174249884b037a 0x6a202ec2f501aa) (w 0x1e7c3d087f11162 0x52407c86ad005e 0x1a9c35280b303b2 0x2d602e80410a36)) (q (w 0xf641e9807504f5 0x3cc01a81690866 0x5dc0a680110002 0x68c10382270112) (w 0x5c0bc80cf0336 0x17405a81ad027a 0x137c28d850f058e 0x17c08685830082))) (q (q (w 0x2643d44001800a 0x5e02a87fc8023 0x57c333803d00a5 0xe440181230f4e) (w 0x1ac00880030152 0x19ba001c00d01ae 0x26c3584035810e 0x101435686b50086)) (q (w 0xf617a800d01fe 0x4c1c9809f04bd 0x3ec358810b0226 0xfb413c803d045a) (w 0xc3c07f86ad0ffa 0x1e5407182c7001a 0x1aa4083857901a2 0xbd40d685d50d4a))))) (q (q (q (q (w 0x1d6405387a4807b 0x37416c821300fe 0x1a94353810302be 0x1c140fb88e28087) (w 0x14c00e88af045a 0xf5401e804306ae 0xbd400281ad0d4e 0x600780010006)) (q (w 0xe00f80390021 0x5340bb818d044d 0x67c102401f827a 0x3d201cc04109be) (w 0x1dc2fb403d8342 0x1eec1af8619115e 0x1fc18c80dd0752 0x1a3402283d5003a))) (q (q (w 0x76068855f001a 0xa7c01c80750079 0x7c020816909be 0x1a4c34783250322) (w 0xbd41eb800f001a 0x1a0434580050006 0x1a2a01cc001001a 0x40068039003a)) (q (w 0x53c3cf4001801e 0x19bc0bd401d8a6a 0x14b447080708073 0xe201ec453082e) (w 0x10e0358039810e 0x6941ae802709d1 0x10c03f802900a2 0x9e00081070b3e)))) (q (q (q (w 0x19a021c06b0d41 0xab201fc48d007e 0xfc23d813b00b2 0x6c40d5854b0b46) (w 0xcc4154807304e6 0x5ec02d87f906ae 0x152435486b1061e 0x41c2cf80d10f2a)) (q (w 0x1ac1a2810d0b06 0x400280270086 0x1a840d284e8804f 0x12201fc1070b3e) (w 0xd6c130829d0026 0x5ec12b88c50ff2 0x152435486ad0d62 0x15e406580d10f2a))) (q (q (w 0x1fc01f806b020e 0x4e0008005004e 0x70c09e80171089 0x5c438a84eb05ea) (w 0x3438886a70c96 0x160c0838579000a 0xa2009c013021a 0x3c427740178072)) (q (w 0xf540d6804d05ea 0x4c00b80410a36 0xea009c001000a 0x2ea00bc08f0f42) (w 0x16c1ab8017005a 0x38c2c886b102f6 0xbd407887a8802f 0x146c00281ad009a))))))) (q (q (q (q (q (q (w 0x400980170082 0x5c40d682f48027 0x4e00280130d4e 0x40a00bc19705e9) (w 0x1ff41658033006a 0x9b409983c105ea 0x41c2bc80050d4a 0x1ab4350810d0b06)) (q (w 0x54c03f4027861e 0x1a8435686b5004e 0x9e01980d10aa6 0x13417a80f1091d) (w 0x140138029835a 0x89a013c0410a36 0x61c1e08847023a 0x9e1168026805b))) (q (q (w 0x1dd201ac7d9032d 0xb642fc82b10cce 0x1fc06f809702ea 0xe63ec803d0d6a) (w 0x211c01281950401 0x106c3e7877504a2 0xe404d86a5011e 0x1a8401a800d0fb2)) (q (w 0x9c01983d5000a 0x14020851b0052 0x272009c0130002 0x199c04840258cce) (w 0x4e009800e804f 0x7a014c189008d 0xce17a801f81f2 0x199c0168775060e)))) (q (q (q (w 0x1fa016c7d90162 0x18641ff80b9011e 0x157c34581e70532 0x1a5c002868701a2) (w 0x1f201ac00d0d1a 0xd942fb85d306d2 0x186444782130d8e 0x157c34582990732)) (q (w 0x8b43ec869b01a2 0x14343868d006a 0x3c00680010026 0x180c0ee812a8003) (w 0xf0417a40138e1e 0x1a7c0a583ae806b 0x9e3dc80268073 0x34c041800b0039))) (q (q (w 0x6b4220804c803b 0x3aa01dc0410a36 0xec34f80af06ae 0xbd4020851b003a) (w 0x76007800d0006 0x9413882210405 0xeba012c7b903c2 0x94013403f8076)) (q (w 0xbd401d8038804b 0x21c03f8021004a 0x3408385790cce 0x23340764025803a) (w 0x2943ab4027824e 0xd5c0578039809a 0x94020851b0792 0x101c07f4027804e))))) (q (q (q (q (w 0xec35886ad0d6a 0x10e0838579001a 0x1b3404a80f70101 0x11612186c10d72) (w 0xd5c1e48391016d 0x1e417783190692 0x114013807f0042 0x154c012804305ea)) (q (w 0x38c2d580d10abe 0x7400681070af2 0x86000801d801e 0xdc012c08b0791) (w 0x9e032825b06e2 0xae1c0802b0791 0xfc17a80390141 0x5940b1802700fe))) (q (q (w 0x10428d80d10aa6 0x5fc03f4027801e 0x1b0403086cd034a 0x3c013869f0d96) (w 0x8424681070b3e 0x13405640218002 0xfe0c282f48073 0x961b8802504b5)) (q (w 0x1832023c1670d41 0x7c025873d022e 0xbd4020851b008e 0x3a023c7d9032e) (w 0xbd402386ad0076 0x2341ab807f032e 0x1f64000814300d2 0xcc366403b8042)))) (q (q (q (w 0x1a7c365806f0782 0x8401d80070016 0x1ad2010c021045a 0x1fc1c2803380f6) (w 0x1260c082f48077 0xbd2028c7b905e9 0x28c17a40538aba 0x16614b82f480ab)) (q (w 0xbd202dc7a905e9 0xee417a405d8212 0x4600882f480bf 0xbd2001c00305e9) (w 0x2c0374045808a 0x540424007800e 0x208c33380088017 0x442004c015001a))) (q (q (w 0x1ac05540618632 0x4001800b001e 0xb401d4003801a 0xb600781ad0086) (w 0x400a80050006 0x6b404f86b08087 0x10c006822d001e 0x400580050006)) (q (w 0x13c04187a08007 0x1440ad40438202 0x15401f805f108e 0x15602186a6807f) (w 0x6c0248009038d 0x3c028804d01e2 0xfc02a80410a36 0x1a92004c0010006)))))) (q (q (q (q (q (w 0x37c00dc00b01ba 0x240028015035a 0xc201fc00f0002 0x223c0d6801b03ee) (w 0xfc0028015001e 0x24a00dc0010012 0x10c05981f7005e 0xfc00a800d0d4e)) (q (w 0x1408c80030002 0x7dc382402f8012 0x13c37980b302fa 0x5435386b10d42) (w 0x401f8003007a 0x1408c802f0036 0x6400040038012 0x502000c00d0006))) (q (q (w 0xec009804d0c76 0x3ac33f8357026a 0x340698163011a 0x146c068855307aa) (w 0x4010800f0082 0x2a409c4003907e 0x5d430640058022 0xcc0d6873d0013)) (q (w 0x3ac0028357001e 0x400a816301a6 0xe41f80030016 0x12243ba80290f3d) (w 0xdc4012808f09f6 0x4dc11e40058002 0x9641ac81a70792 0x2f41a4806100c6)))) (q (q (q (w 0x17e400281350632 0x18e435486a50d42 0x154c0008003001a 0x2002c0d10abe) (w 0xb43984011803a 0x50c1ab8047002e 0x400180110fb2 0x2e010800b002a)) (q (w 0x1b2c00f80350089 0x2c003869f0d9a 0x4068855f0006 0xe425f81348017) (w 0x157c02d80f10172 0x34020851b01a2 0x1a8435786a50532 0xdc01d40118006))) (q (q (w 0x4402b85d50296 0x3c00186a10002 0x2c02e81de8023 0x3c4036800b87aa) (w 0x10428d804d014a 0x22009c00f0022 0x440d6873d0096 0x1a40a1813506ae)) (q (w 0x4c3ec8017001e 0x2a004c001001a 0x6b40788051002e 0x1a7c366800f009a) (w 0x10428d8009000e 0x1402b80528013 0xac00186a10baa 0x594013800f07aa))))) (q (q (q (w 0x1c22002c0010012 0x16410d400b80c2 0x294078800b035a 0x146c00281a5009a) (w 0xf540128041026a 0xc0b28027001e 0x8b40048001001a 0x6b402240058012)) (q (w 0x1b3434f8003001e 0x400280d10abe 0x1b2c00f80348007 0x1a7c36680030366) (w 0xe0048005000e 0x3ac34584c30d0d 0x1a1401183c90722 0x3c0068695020a))) (w 0x400180d10abe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s2260485 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1471 u13 13) u61 61),(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨(R (R Z510 u66 66) u73 73),Z1824,(R Z2990 u62 62),(R Z4034 u93 93)⟩,⟨Z941,Z2054,Z3495,(R Z4124 u109 109)⟩,⟨(R u96 Z1213 96),Z2268,Z3799,(R u96 Z1213 96)⟩⟩,⟨⟨Z146,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2691,(R Z3951 u109 109)⟩,⟨(R u75 Z600 75),Z1882,Z3117,(R Z4053 u93 93)⟩,⟨(R u18 Z985 18),Z2086,Z3593,(R Z4143 u117 117)⟩,⟨Z1245,Z2370,Z3842,Z1245⟩⟩,⟨⟨Z255,(R u98 Z1730 98),(R u126 Z2793 126),Z3994⟩,⟨Z788,(R u98 Z1948 98),(R u63 Z3236 63),(R Z4084 u109 109)⟩,⟨Z1043,(R u98 Z2163 98),Z3680,Z4163⟩,⟨(R u82 Z1329 82),Z2459,Z3882,(R u82 Z1329 82)⟩⟩,⟨⟨(R u7 Z354 7),Z1770,Z2904,Z4014⟩,⟨(R u82 Z903 82),Z2020,Z3341,Z4106⟩,⟨Z1129,Z2233,Z3741,Z1129⟩,⟨(R u96 Z1421 96),(R u98 (R u82 Z2577 82) 98),Z3909,(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1508,Z2653,Z3933⟩,⟨(R u75 Z547 75),(R u98 Z1829 98),Z3007,Z4039⟩,⟨Z960,Z2060,Z3538,(R (R Z4128 u109 109) u117 117)⟩,⟨(R u96 Z1222 96),(R Z2297 u61 61),Z3813,(R u96 Z1222 96)⟩⟩,⟨⟨Z172,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2697,(R Z3956 u117 117)⟩,⟨(R u79 (R u77 Z646 77) 79),(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),(R Z4057 u93 93)⟩,⟨(R u82 Z1007 82),(R (R (R Z2115 u73 73) u109 109) u121 121),Z3613,(R Z4147 u121 121)⟩,⟨Z1254,(R u63 Z2385 63),Z3854,Z1254⟩⟩,⟨⟨Z287,(R u98 Z1737 98),Z2859,(R Z3998 u109 109)⟩,⟨(R (R Z801 u15 15) u32 32),(R u7 Z1962 7),(R u63 Z3270 63),Z4090⟩,⟨Z1076,(R (R Z2193 u11 11) u59 59),Z3686,Z1076⟩,⟨Z1337,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3886,Z1337⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1789,(R (R Z2910 u119 119) u128 128),Z4021⟩,⟨(R u82 Z910 82),Z2028,Z3399,Z4110⟩,⟨(R Z1151 u55 55),Z2242,Z3761,(R Z1151 u55 55)⟩,⟨(R u96 Z1427 96),Z2594,Z3914,(R u96 Z1427 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u126 (R u96 Z1541 96) 126),Z2670,(R Z3937 u121 121)⟩,⟨(R u79 (R u75 Z557 75) 79),(R u98 Z1839 98),Z3086,Z4043⟩,⟨Z964,Z2067,Z3572,Z4133⟩,⟨(R u96 Z1226 96),Z2329,Z3826,(R u96 Z1226 96)⟩⟩,⟨⟨Z194,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3981⟩,⟨(R Z693 u13 13),(R u34 Z1922 34),(R u126 (R u125 Z3210 125) 126),(R Z4061 u93 93)⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3635,(R Z4153 u117 117)⟩,⟨(R u18 Z1297 18),(R u63 Z2396 63),Z3862,(R u18 Z1297 18)⟩⟩,⟨⟨(R u7 Z304 7),Z1746,Z2877,Z4005⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2006 u71 71) u111 111),Z3319,Z4096⟩,⟨(R u18 Z1094 18),(R u75 Z2205 75),Z3719,(R u18 Z1094 18)⟩,⟨(R (R Z1366 u11 11) u59 59),Z2511,Z3900,(R (R Z1366 u11 11) u59 59)⟩⟩,⟨⟨Z460,Z1796,Z2922,Z4025⟩,⟨Z917,Z2041,Z3436,Z4115⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2255,Z3765,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1433 96),(R (R Z2616 u55 55) u59 59),Z3920,(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z1566 63),Z2679,Z3944⟩,⟨(R Z587 u11 11),Z1866,(R Z3096 u59 59),(R Z4047 u121 121)⟩,⟨(R u18 Z971 18),Z2076,Z3578,Z4137⟩,⟨Z1235,Z2338,Z3831,Z1235⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R u98 (R u65 Z1692 65) 98),Z2756,(R Z3985 u93 93)⟩,⟨(R u77 Z706 77),(R u98 Z1938 98),(R u126 Z3222 126),Z4080⟩,⟨Z1032,(R u98 Z2157 98),Z3642,(R Z4158 u117 117)⟩,⟨(R u18 Z1306 18),Z2450,Z3868,(R u18 Z1306 18)⟩⟩,⟨⟨(R u7 Z316 7),Z1764,(R Z2884 u55 55),Z4010⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,Z3333,Z4100⟩,⟨(R u82 Z1114 82),Z2227,Z3735,(R u82 Z1114 82)⟩,⟨Z1394,(R u34 (R u18 Z2551 18) 34),Z3905,Z1394⟩⟩,⟨⟨Z497,(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),(R Z4029 u117 117)⟩,⟨Z935,Z2046,Z3458,(R Z4119 u117 117)⟩,⟨Z1185,Z2261,Z3787,Z1185⟩,⟨Z1444,(R (R Z2641 u119 119) u123 123),(R Z3924 u93 93),Z1444⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1472 u13 13) u61 61),(R (R Z2646 u119 119) u123 123),(R Z3930 u109 109)⟩,⟨(R u79 (R u75 Z543 75) 79),(R u98 Z1826 98),(R Z2991 u62 62),Z4036⟩,⟨Z948,Z2055,Z3496,(R Z4125 u109 109)⟩,⟨Z1214,Z2270,Z3803,Z1214⟩⟩,⟨⟨Z158,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2693,Z3952⟩,⟨(R u75 Z601 75),(R (R Z1903 u109 109) u117 117),(R (R Z3118 u123 123) u128 128),(R Z4054 u93 93)⟩,⟨(R u82 Z997 82),Z2088,Z3594,(R Z4144 u117 117)⟩,⟨Z1247,(R u126 Z2371 126),Z3847,Z1247⟩⟩,⟨⟨Z261,(R u98 Z1731 98),(R u126 Z2794 126),Z3995⟩,⟨Z790,(R u98 Z1949 98),(R u63 Z3246 63),Z4086⟩,⟨Z1052,Z2166,Z3682,(R Z4165 u121 121)⟩,⟨(R u82 Z1331 82),Z2460,Z3883,(R u82 Z1331 82)⟩⟩,⟨⟨Z379,Z1777,(R (R Z2906 u119 119) u128 128),Z4017⟩,⟨(R u82 Z906 82),Z2021,Z3353,Z4107⟩,⟨Z1130,Z2236,Z3756,Z1130⟩,⟨Z1424,(R u98 (R u82 Z2583 82) 98),Z3910,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1538 96),Z2654,Z3934⟩,⟨(R u75 Z548 75),(R u98 Z1836 98),(R Z3015 u121 121),(R Z4040 u109 109)⟩,⟨Z961,Z2063,Z3539,(R Z4129 u109 109)⟩,⟨(R u96 Z1223 96),(R (R Z2299 u13 13) u61 61),Z3816,(R u96 Z1223 96)⟩⟩,⟨⟨Z187,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2699,Z3957⟩,⟨(R (R (R u77 (R Z669 u73 73) 77) u93 93) u109 109),(R u34 Z1911 34),(R Z3123 u128 128),(R Z4058 u93 93)⟩,⟨(R u82 Z1008 82),(R (R (R Z2116 u73 73) u109 109) u121 121),Z3620,(R Z4148 u121 121)⟩,⟨(R (R (R Z1286 u73 73) u93 93) u121 121),(R u63 Z2388 63),Z3858,(R (R (R Z1286 u73 73) u93 93) u121 121)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1739 98),Z2870,Z3999⟩,⟨(R u18 (R u1 Z833 1) 18),(R u7 Z1965 7),(R u63 Z3272 63),Z4092⟩,⟨(R u18 Z1077 18),(R (R Z2195 u11 11) u59 59),Z3697,(R u18 Z1077 18)⟩,⟨Z1341,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3895,Z1341⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z1791,(R Z2911 u128 128),Z4022⟩,⟨(R u82 Z912 82),Z2031,Z3415,(R Z4111 u121 121)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2250,Z3762,(R (R Z1176 u71 71) u95 95)⟩,⟨Z1429,Z2597,(R Z3915 u121 121),Z1429⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 (R u96 Z1542 96) 126),Z2671,Z3938⟩,⟨(R u75 (R Z562 u73 73) 75),(R u98 Z1840 98),Z3089,Z4044⟩,⟨Z966,Z2068,Z3574,Z4134⟩,⟨Z1227,Z2330,Z3828,Z1227⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3982⟩,⟨(R Z694 u13 13),Z1929,(R u126 (R u125 Z3211 125) 126),(R (R Z4062 u93 93) u121 121)⟩,⟨Z1023,(R u98 Z2148 98),Z3637,Z4154⟩,⟨(R u18 Z1299 18),(R u63 Z2399 63),Z3863,(R u18 Z1299 18)⟩⟩,⟨⟨(R u7 Z306 7),Z1751,(R Z2880 u55 55),Z4006⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3325,(R Z4097 u121 121)⟩,⟨(R u82 Z1103 82),(R u75 Z2211 75),Z3722,(R u82 Z1103 82)⟩,⟨(R (R Z1367 u11 11) u59 59),Z2512,Z3901,(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨Z471,Z1799,(R (R Z2933 u59 59) u61 61),Z4026⟩,⟨Z922,Z2042,Z3437,Z4116⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2256,Z3773,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1437 96),(R (R Z2619 u55 55) u59 59),Z3921,(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R u63 Z1568 63),Z2680,(R Z3945 u93 93)⟩,⟨(R Z588 u11 11),Z1867,Z3111,Z4048⟩,⟨(R u18 Z972 18),Z2077,Z3579,(R Z4138 u121 121)⟩,⟨Z1236,(R u126 Z2367 126),Z3832,Z1236⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u98 (R u65 Z1694 65) 98),Z2757,(R Z3986 u93 93)⟩,⟨(R u77 Z707 77),(R u98 Z1942 98),(R u126 Z3223 126),Z4081⟩,⟨Z1037,(R u98 Z2158 98),Z3644,(R (R Z4159 u117 117) u121 121)⟩,⟨(R u82 Z1319 82),Z2451,Z3875,(R u82 Z1319 82)⟩⟩,⟨⟨(R u7 Z319 7),Z1765,Z2897,(R Z4011 u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2013,Z3335,Z4103⟩,⟨(R u82 Z1115 82),Z2228,Z3737,(R u82 Z1115 82)⟩,⟨Z1397,(R u34 (R u18 Z2557 18) 34),Z3906,Z1397⟩⟩,⟨⟨Z504,(R u34 Z1811 34),Z2965,Z4030⟩,⟨Z936,Z2047,Z3471,Z4120⟩,⟨Z1192,Z2262,Z3789,Z1192⟩,⟨Z1452,(R (R Z2642 u119 119) u123 123),Z3926,Z1452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1473 u13 13) u61 61),Z2647,Z3931⟩,⟨(R u79 (R u75 Z544 75) 79),(R u98 Z1827 98),(R u126 Z3003 126),Z4037⟩,⟨Z950,Z2057,Z3498,(R Z4126 u109 109)⟩,⟨(R u96 Z1216 96),Z2273,Z3806,(R u96 Z1216 96)⟩⟩,⟨⟨Z159,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2695,Z3954⟩,⟨Z607,Z1905,(R (R Z3119 u123 123) u128 128),(R (R Z4055 u93 93) u109 109)⟩,⟨(R u82 Z998 82),Z2089,Z3595,Z4145⟩,⟨Z1248,(R u126 Z2374 126),Z3848,Z1248⟩⟩,⟨⟨Z262,(R u98 Z1735 98),(R u126 Z2799 126),Z3996⟩,⟨Z792,(R u98 Z1950 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4088⟩,⟨(R (R Z1074 u93 93) u117 117),Z2170,Z3683,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u82 Z1332 82),Z2472,Z3884,(R u82 Z1332 82)⟩⟩,⟨⟨Z395,Z1778,(R (R Z2907 u119 119) u128 128),(R Z4018 u93 93)⟩,⟨(R u82 Z907 82),Z2025,Z3384,Z4108⟩,⟨(R u7 Z1132 7),Z2240,Z3758,(R u7 Z1132 7)⟩,⟨(R u96 Z1425 96),(R u98 (R u82 Z2586 82) 98),Z3911,(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R u126 (R u96 Z1539 96) 126),Z2664,(R Z3935 u117 117)⟩,⟨(R u79 (R u75 Z555 75) 79),(R u98 Z1837 98),Z3071,Z4041⟩,⟨Z962,Z2064,Z3540,(R (R Z4130 u109 109) u121 121)⟩,⟨Z1224,(R (R Z2300 u13 13) u61 61),Z3817,Z1224⟩⟩,⟨⟨(R Z190 u66 66),Z1659,Z2706,(R Z3958 u121 121)⟩,⟨Z671,(R u34 Z1916 34),(R u126 (R u125 Z3208 125) 126),(R Z4059 u93 93)⟩,⟨(R u82 Z1009 82),Z2117,Z3632,Z4149⟩,⟨(R (R (R Z1287 u73 73) u93 93) u121 121),(R u63 Z2390 63),Z3860,(R (R (R Z1287 u73 73) u93 93) u121 121)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1742 98),Z2871,Z4000⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1979 u55 55),Z3317,(R Z4094 u117 117)⟩,⟨(R u18 Z1083 18),(R (R Z2196 u11 11) u59 59),Z3716,(R u18 Z1083 18)⟩,⟨(R Z1363 u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3896,(R Z1363 u59 59)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z1794,Z2920,Z4023⟩,⟨(R u82 Z914 82),Z2039,Z3432,Z4112⟩,⟨(R (R Z1177 u95 95) u119 119),Z2252,Z3763,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1430,Z2604,Z3916,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 Z1545 126),Z2673,Z3942⟩,⟨Z565,Z1852,(R Z3092 u59 59),(R Z4045 u117 117)⟩,⟨Z967,Z2070,Z3575,Z4135⟩,⟨(R u96 Z1228 96),Z2331,Z3829,(R u96 Z1228 96)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3983⟩,⟨(R Z695 u13 13),(R u98 Z1932 98),(R u126 (R u125 Z3212 125) 126),(R Z4063 u93 93)⟩,⟨Z1025,(R u98 Z2151 98),Z3639,(R Z4155 u121 121)⟩,⟨(R u18 Z1302 18),Z2435,Z3864,(R u18 Z1302 18)⟩⟩,⟨⟨(R u7 Z307 7),Z1752,(R Z2881 u55 55),(R Z4008 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3327,(R Z4098 u121 121)⟩,⟨(R u82 Z1107 82),(R (R Z2217 u111 111) u123 123),Z3724,(R u82 Z1107 82)⟩,⟨(R u75 Z1375 75),(R (R Z2539 u117 117) u121 121),(R Z3902 u93 93),(R u75 Z1375 75)⟩⟩,⟨⟨Z472,(R u34 Z1800 34),(R (R Z2934 u59 59) u61 61),Z4027⟩,⟨Z924,Z2043,Z3439,Z4117⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2257,Z3784,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1438 96),(R (R Z2620 u55 55) u59 59),Z3922,(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u63 Z1571 63),Z2681,Z3948⟩,⟨(R Z589 u11 11),Z1868,Z3112,(R Z4051 u93 93)⟩,⟨(R u18 Z974 18),Z2080,Z3589,Z4139⟩,⟨Z1239,Z2368,Z3835,Z1239⟩⟩,⟨⟨(R u65 Z239 65),(R u98 (R u65 Z1695 65) 98),Z2769,Z3991⟩,⟨Z716,(R u98 Z1943 98),(R (R u126 Z3229 126) u128 128),Z4082⟩,⟨Z1038,(R u98 Z2160 98),Z3658,(R Z4160 u117 117)⟩,⟨(R u82 Z1325 82),Z2456,Z3880,(R u82 Z1325 82)⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),Z1766,Z2898,(R Z4012 u121 121)⟩,⟨(R u82 Z901 82),Z2016,Z3337,(R Z4104 u109 109)⟩,⟨(R u82 Z1119 82),Z2229,Z3738,(R u82 Z1119 82)⟩,⟨Z1404,(R u34 (R u18 Z2560 18) 34),Z3907,Z1404⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u34 Z1813 34),Z2968,(R Z4031 u121 121)⟩,⟨Z937,Z2051,Z3488,(R Z4121 u121 121)⟩,⟨(R u96 Z1210 96),Z2266,Z3794,(R u96 Z1210 96)⟩,⟨(R Z1469 u61 61),(R Z2643 u119 119),Z3927,(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1500,Z2652,Z3932⟩,⟨(R u79 (R u75 Z545 75) 79),(R u98 Z1828 98),(R u126 Z3004 126),Z4038⟩,⟨Z952,Z2059,Z3500,(R Z4127 u109 109)⟩,⟨(R u96 Z1217 96),Z2281,Z3810,(R u96 Z1217 96)⟩⟩,⟨⟨(R Z164 u2 2),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2696,Z3955⟩,⟨(R Z617 u80 80),(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128),(R Z4056 u93 93)⟩,⟨(R u82 Z1000 82),(R (R Z2112 u73 73) u109 109),Z3596,Z4146⟩,⟨Z1251,(R u126 Z2375 126),Z3849,Z1251⟩⟩,⟨⟨Z276,(R u98 Z1736 98),(R Z2802 u117 117),(R Z3997 u109 109)⟩,⟨Z795,Z1958,(R u63 Z3269 63),Z4089⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z2191 u59 59),Z3684,(R (R Z1075 u93 93) u117 117)⟩,⟨(R u82 Z1334 82),(R (R Z2482 u111 111) u128 128),Z3885,(R u82 Z1334 82)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1780,(R (R Z2909 u119 119) u128 128),Z4020⟩,⟨(R u82 Z909 82),Z2027,Z3395,(R Z4109 u117 117)⟩,⟨(R u7 Z1141 7),Z2241,Z3760,(R u7 Z1141 7)⟩,⟨(R u96 Z1426 96),(R u98 (R u82 Z2587 82) 98),(R Z3913 u117 117),(R u96 Z1426 96)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1540 96),Z2665,Z3936⟩,⟨(R u79 (R u75 Z556 75) 79),(R u98 Z1838 98),Z3085,Z4042⟩,⟨Z963,Z2065,Z3543,(R Z4131 u109 109)⟩,⟨(R u96 Z1225 96),(R (R Z2302 u13 13) u61 61),Z3823,(R u96 Z1225 96)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3959⟩,⟨(R Z692 u13 13),(R u34 Z1917 34),(R u126 (R u125 Z3209 125) 126),(R (R Z4060 u93 93) u117 117)⟩,⟨(R u82 Z1010 82),(R u34 Z2125 34),Z3633,Z4150⟩,⟨Z1288,(R u63 Z2394 63),Z3861,Z1288⟩⟩,⟨⟨(R u7 Z303 7),(R u98 (R Z1745 u66 66) 98),Z2872,Z4003⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2005 u111 111) u119 119),Z3318,Z4095⟩,⟨(R u18 Z1089 18),(R u75 Z2200 75),Z3718,(R u18 Z1089 18)⟩,⟨(R (R Z1364 u11 11) u59 59),Z2499,Z3899,(R (R Z1364 u11 11) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),Z1795,Z2921,(R Z4024 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2040,Z3433,(R Z4114 u109 109)⟩,⟨(R (R Z1178 u71 71) u119 119),Z2254,Z3764,(R (R Z1178 u71 71) u119 119)⟩,⟨(R u96 Z1432 96),(R (R Z2615 u55 55) u59 59),Z3918,(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R u126 Z1546 126),Z2678,Z3943⟩,⟨Z584,Z1854,(R Z3094 u59 59),Z4046⟩,⟨Z970,Z2074,Z3577,(R Z4136 u117 117)⟩,⟨Z1231,Z2333,Z3830,Z1231⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R u98 (R u65 Z1689 65) 98),Z2753,Z3984⟩,⟨(R u77 Z705 77),(R u98 Z1936 98),(R u126 (R u125 Z3213 125) 126),Z4079⟩,⟨Z1027,(R u98 Z2154 98),Z3641,Z4156⟩,⟨(R u18 Z1303 18),Z2446,Z3866,(R u18 Z1303 18)⟩⟩,⟨⟨(R u7 Z310 7),Z1763,(R Z2883 u55 55),Z4009⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3328,Z4099⟩,⟨(R u82 Z1113 82),Z2223,Z3733,(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2541,Z3904,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z484 u2 2),(R u34 Z1801 34),(R (R Z2935 u59 59) u61 61),Z4028⟩,⟨Z934,Z2045,Z3452,Z4118⟩,⟨Z1182,Z2259,Z3786,Z1182⟩,⟨(R u96 Z1439 96),Z2630,Z3923,(R u96 Z1439 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1643 96),Z2682,Z3950⟩,⟨(R Z590 u11 11),Z1872,Z3113,(R Z4052 u93 93)⟩,⟨(R u18 Z983 18),Z2083,Z3591,Z4142⟩,⟨Z1242,(R u126 Z2369 126),Z3837,Z1242⟩⟩,⟨⟨Z249,(R u34 (R Z1729 u2 2) 34),(R Z2779 u62 62),Z3992⟩,⟨(R Z723 u80 80),(R u98 Z1944 98),(R u63 Z3235 63),(R Z4083 u109 109)⟩,⟨Z1039,(R u98 Z2161 98),Z3671,(R Z4162 u121 121)⟩,⟨(R u82 Z1328 82),Z2458,Z3881,(R u82 Z1328 82)⟩⟩,⟨⟨Z353,Z1768,Z2901,Z4013⟩,⟨(R u82 Z902 82),Z2019,Z3339,Z4105⟩,⟨(R u82 Z1120 82),Z2230,Z3739,(R u82 Z1120 82)⟩,⟨Z1414,(R u34 (R u18 Z2561 18) 34),(R Z3908 u109 109),Z1414⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u34 Z1815 34),Z2969,Z4032⟩,⟨Z940,Z2052,Z3493,Z4122⟩,⟨Z1212,Z2267,Z3795,Z1212⟩,⟨(R (R Z1470 u13 13) u61 61),(R Z2644 u123 123),Z3928,(R (R Z1470 u13 13) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
