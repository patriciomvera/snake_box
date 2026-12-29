import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s1142521 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14564270279) (lf 3440943) (lf 141838208024582)) (node (lf 32437673615371) (lf 14564368595) (lf 3416479) (lf 32437673615371)) (node (lf 1400875) (lf 15101264080) (lf 1400875) (lf 1400875)) (node (lf 1396149973103820822) (lf 2007157) (lf 1396149973103820822) (lf 1396149973103820822))) (node (node (lf 11476885643) (lf 1053962173263995018) (lf 3309885) (lf 11476885643)) (node (lf 8043618171440365453450) (lf 119311240331416) (lf 131951059927056) (lf 8043618171440365453450)) (node (lf 15906250925) (lf 1044962122311188646) (lf 15906250925) (lf 15906250925)) (node (lf 11584834534455804051482) (lf 1693423835615526968) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 5301985311) (lf 13960339654) (lf 3162467) (lf 5301985311)) (node (lf 1302682) (lf 68725987057693) (lf 1425454) (lf 1302682)) (node (lf 62125695672337) (lf 129207851638955) (lf 62125695672337) (lf 62125695672337)) (node (lf 12685107357) (lf 210015311609918) (lf 12685107357) (lf 12685107357))) (node (node (lf 1677910035) (lf 132505178595473) (lf 3359091) (lf 1677910035)) (node (lf 3154452519) (lf 9298154428528259072156) (lf 131956428636256) (lf 3154452519)) (node (lf 3959840787) (lf 13577380161132188991568) (lf 3959840787) (lf 3959840787)) (node (lf 12617973936) (lf 3547567) (lf 12617973936) (lf 12617973936)))) (node (node (node (lf 1105927) (lf 15638143177) (lf 3359031) (lf 1105927)) (node (lf 87421711769739) (lf 14832836821) (lf 3383707) (lf 87421711769739)) (node (lf 10994736874783114616842) (lf 194621209395299) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 466997) (lf 8389566517) (lf 466997) (lf 466997))) (node (node (lf 24740957921293) (lf 14832738507) (lf 3293509) (lf 24740957921293)) (node (lf 846763051944411276) (lf 121510733439131) (lf 1245208) (lf 846763051944411276)) (node (lf 3154468903) (lf 7047274537) (lf 3154468903) (lf 3154468903)) (node (lf 102816351084699) (lf 14020102025498824900700) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 114358941221000) (lf 53331750412305) (lf 3359079) (lf 114358941221000)) (node (lf 18144022470673) (lf 139103322218715) (lf 126457662455886) (lf 18144022470673)) (node (lf 11879702697) (lf 129207784521898) (lf 11879702697) (lf 11879702697)) (node (lf 12685058205) (lf 1056881) (lf 12685058205) (lf 12685058205))) (node (node (lf 10256524826167014998022) (lf 123709085524113) (lf 3309941) (lf 10256524826167014998022)) (node (lf 127005338443943) (lf 6376087631) (lf 127005338443943) (lf 127005338443943)) (node (lf 133052988022930) (lf 132507057856689) (lf 133052988022930) (lf 133052988022930)) (node (lf 178126521466952) (lf 3522845) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 11208417415) (lf 12175328513094859710474) (lf 3506487) (lf 11208417415)) (node (lf 102814874558603) (lf 1777753) (lf 3506559) (lf 102814874558603)) (node (lf 1053937981860438154) (lf 16242262243) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12416524441) (lf 139104664330421) (lf 12416524441) (lf 12416524441))) (node (node (lf 3154255879) (lf 15906513101) (lf 3391835) (lf 3154255879)) (node (lf 990895282651824268) (lf 120960977617050) (lf 138548666662936) (lf 990895282651824268)) (node (lf 11812593834) (lf 132506789404841) (lf 11812593834) (lf 11812593834)) (node (lf 1548349) (lf 139104127525053) (lf 1548349) (lf 1548349))) (node (node (lf 10403111059) (lf 62128917192721) (lf 3391851) (lf 10403111059)) (node (lf 53328528777241) (lf 139103322218709) (lf 1785946) (lf 53328528777241)) (node (lf 16174686381) (lf 68727060930605) (lf 16174686381) (lf 16174686381)) (node (lf 16980091037) (lf 3187075) (lf 16980091037) (lf 16980091037))) (node (node (lf 1253401) (lf 63228026183699) (lf 3408249) (lf 1253401)) (node (lf 7046832169) (lf 106390194929471084095537184) (lf 7046832169) (lf 7046832169)) (node (lf 12685090997) (lf 132506990543024) (lf 12685090997) (lf 12685090997)) (node (lf 14228750536) (lf 3522847) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 352267) (lf 129207314800843) (lf 3440955) (lf 352267)) (node (lf 102815008776331) (lf 6510288921) (lf 86871082516496) (lf 102815008776331)) (node (lf 12684992683) (lf 1612345848116068390) (lf 12684992683) (lf 12684992683)) (node (lf 33539064487963) (lf 1982694) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 3154370571) (lf 5436465227) (lf 3440993) (lf 3154370571)) (node (lf 6375596055) (lf 68725987057755) (lf 95668115193886) (lf 6375596055)) (node (lf 26941189365777) (lf 1630362445917470794) (lf 26941189365777) (lf 26941189365777)) (node (lf 68723570860061) (lf 139104060407996) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 15944596496403) (lf 123709085573321) (lf 3441009) (lf 15944596496403)) (node (lf 1417385) (lf 139103322218653) (lf 1966192) (lf 1417385)) (node (lf 8855234388183685070992) (lf 1080994218401956012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 516155) (lf 3416479) (lf 516155) (lf 516155))) (node (node (lf 32437673631771) (lf 133055135768722) (lf 3539321) (lf 32437673631771)) (node (lf 12416589993) (lf 123709890961617) (lf 12416589993) (lf 12416589993)) (node (lf 16443220149) (lf 1666395641519685682) (lf 16443220149) (lf 16443220149)) (node (lf 127007486173319) (lf 3326245) (lf 127007486173319) (lf 127007486173319))))) (node (node (node (node (lf 1138823) (lf 15638012103) (lf 3457327) (lf 1138823)) (node (lf 50031738740763) (lf 14832804051) (lf 3441021) (lf 50031738740763)) (node (lf 32438747504683) (lf 1859683) (lf 32438747504683) (lf 32438747504683)) (node (lf 1396149973103722518) (lf 8389566579) (lf 1396149973103722518) (lf 1396149973103722518))) (node (node (lf 13624369291) (lf 5436448843) (lf 3350935) (lf 13624369291)) (node (lf 85837127663781805736280084) (lf 52233044189267) (lf 85772107743256) (lf 85837127663781805736280084)) (node (lf 15906349229) (lf 1908841) (lf 15906349229) (lf 15906349229)) (node (lf 11584834534455803985946) (lf 2072701) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 82209907429036952849055752) (lf 13893189830) (lf 3260771) (lf 82209907429036952849055752)) (node (lf 1302678) (lf 68725718556701) (lf 1523770) (lf 1302678)) (node (lf 11216124826914660876304) (lf 129758144512202) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16980091067) (lf 1056893) (lf 16980091067) (lf 16980091067))) (node (node (lf 2080579607) (lf 132506252353741) (lf 3391859) (lf 2080579607)) (node (lf 6912548903) (lf 6510338139) (lf 138553498501216) (lf 6912548903)) (node (lf 7718002739) (lf 13577380161132188991536) (lf 7718002739) (lf 7718002739)) (node (lf 1540280) (lf 3383707) (lf 1540280) (lf 1540280)))) (node (node (node (lf 188423) (lf 14564270217) (lf 3408183) (lf 188423)) (node (lf 102815008792731) (lf 16443449557) (lf 3408255) (lf 102815008792731)) (node (lf 102816082665643) (lf 133606435250403) (lf 102816082665643) (lf 102816082665643)) (node (lf 466985) (lf 13724936101522781667380) (lf 466985) (lf 466985))) (node (node (lf 918828891648401546) (lf 15906480331) (lf 3342661) (lf 918828891648401546)) (node (lf 990895282651873428) (lf 121510733373595) (lf 119856968712216) (lf 990895282651873428)) (node (lf 11142112670088899674150) (lf 7584161865) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 103366643826858) (lf 14020102025498824900668) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 114361021636744) (lf 62127843434513) (lf 3424615) (lf 114361021636744)) (node (lf 18144022437905) (lf 123709890977949) (lf 131955220676686) (lf 18144022437905)) (node (lf 11879702673) (lf 1941613) (lf 11879702673) (lf 11879702673)) (node (lf 16980091061) (lf 1056865) (lf 16980091061) (lf 16980091061))) (node (node (lf 87421443301523) (lf 132506252353681) (lf 3342709) (lf 87421443301523)) (node (lf 127005338427527) (lf 6376087583) (lf 127005338427527) (lf 127005338427527)) (node (lf 1482805) (lf 132507057660081) (lf 1482805) (lf 1482805)) (node (lf 1679561) (lf 3359007) (lf 1679561) (lf 1679561)))) (node (node (node (lf 13355901063) (lf 120410416455883) (lf 3522871) (lf 13355901063)) (node (lf 120409073885339) (lf 6510288981) (lf 3539327) (lf 120409073885339)) (node (lf 1053944578930204810) (lf 1892455) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 101716906541208) (lf 138554908754100) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 3154370577) (lf 15906611405) (lf 3490139) (lf 3154370577)) (node (lf 1302559) (lf 120960977551514) (lf 1277980) (lf 1302559)) (node (lf 11812593830) (lf 128108541313192) (lf 11812593830) (lf 11812593830)) (node (lf 68723570860085) (lf 139104597410012) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 14161207443) (lf 123709085573325) (lf 3285391) (lf 14161207443)) (node (lf 53328528777233) (lf 123709890928797) (lf 1835104) (lf 53328528777233)) (node (lf 11879653521) (lf 139104396091627) (lf 11879653521) (lf 11879653521)) (node (lf 139100905971869) (lf 3293443) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 828746454143238280) (lf 133605361361107) (lf 3424633) (lf 828746454143238280)) (node (lf 11879653543) (lf 106390194929471084095471648) (lf 11879653543) (lf 11879653543)) (node (lf 12416622741) (lf 132506722107568) (lf 12416622741) (lf 12416622741)) (node (lf 1630279) (lf 3178789) (lf 1630279) (lf 1630279)))) (node (node (node (lf 614411) (lf 120410416439435) (lf 3473723) (lf 614411)) (node (lf 120407194820747) (lf 5973286937) (lf 113259361976336) (lf 120407194820747)) (node (lf 11611234445) (lf 1612345298024710182) (lf 11611234445) (lf 11611234445)) (node (lf 33539064422427) (lf 1693423836420964440) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 5301985291) (lf 114912858300615) (lf 3490145) (lf 5301985291)) (node (lf 86441664369572614550798358) (lf 53332555816989) (lf 113260301500446) (lf 86441664369572614550798358)) (node (lf 62125695688749) (lf 1630362445917274154) (lf 62125695688749) (lf 62125695688749)) (node (lf 11658900734476825231388) (lf 1056863) (lf 11658900734476825231388) (lf 11658900734476825231388))) (node (node (lf 29139004497941) (lf 132505178595529) (lf 3457393) (lf 29139004497941)) (node (lf 1482925) (lf 139103053717661) (lf 1982578) (lf 1482925)) (node (lf 1466419) (lf 1135037413930401964) (lf 1466419) (lf 1466419)) (node (lf 516143) (lf 3449251) (lf 516143) (lf 516143))) (node (node (lf 32437539397651) (lf 1744981) (lf 3187075) (lf 32437539397651)) (node (lf 15637815465) (lf 123709823844560) (lf 15637815465) (lf 15637815465)) (node (lf 16443154581) (lf 16309313747) (lf 16443154581) (lf 16443154581)) (node (lf 126457260597382) (lf 3326251) (lf 126457260597382) (lf 126457260597382))))) (node (node (node (node (lf 1204363) (lf 14564335817) (lf 3522863) (lf 1204363)) (node (lf 50031738707987) (lf 16443416787) (lf 3539325) (lf 50031738707987)) (node (lf 32438747488267) (lf 63229100089443) (lf 32438747488267) (lf 32438747488267)) (node (lf 1396149972701069334) (lf 7852679221) (lf 1396149972701069334) (lf 1396149972701069334))) (node (node (lf 13624500363) (lf 5167996941) (lf 3547567) (lf 13624500363)) (node (lf 85837127663781805736280076) (lf 12765570287955625000986) (lf 86871619387416) (lf 85837127663781805736280076)) (node (lf 15906218125) (lf 7584161895) (lf 15906218125) (lf 15906218125)) (node (lf 11584834533905444192282) (lf 68727329235005) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 114910844559501) (lf 1712209) (lf 3309923) (lf 114910844559501)) (node (lf 10671571094) (lf 123709890978005) (lf 1687630) (lf 10671571094)) (node (lf 11879702701) (lf 129758144512170) (lf 11879702701) (lf 11879702701)) (node (lf 139100906021045) (lf 8658067569) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 2080563219) (lf 123709085556881) (lf 3424627) (lf 2080563219)) (node (lf 3154436103) (lf 6510338127) (lf 3154436103) (lf 3154436103)) (node (lf 133603213615283) (lf 13577380161132188794928) (lf 133603213615283) (lf 133603213615283)) (node (lf 1540272) (lf 3522833) (lf 1540272) (lf 1540272)))) (node (node (node (lf 581639) (lf 1663051) (lf 3424567) (lf 581639)) (node (lf 120407194837147) (lf 14564368533) (lf 3441023) (lf 120407194837147)) (node (lf 129205167055019) (lf 15705358563) (lf 129205167055019) (lf 129205167055019)) (node (lf 466969) (lf 139104664576213) (lf 466969) (lf 466969))) (node (node (lf 918828892453707914) (lf 13758980237) (lf 3342667) (lf 918828892453707914)) (node (lf 990895282651873420) (lf 120410684874907) (lf 128653061865496) (lf 990895282651873420)) (node (lf 96768768688294) (lf 7584161833) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643826842) (lf 14020102025498824769596) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1812127763) (lf 62127843418129) (lf 3457383) (lf 1812127763)) (node (lf 53328528793625) (lf 139103053766869) (lf 133054732320846) (lf 53328528793625)) (node (lf 16174686383) (lf 68727060930667) (lf 16174686383) (lf 16174686383)) (node (lf 12684992669) (lf 8657969249) (lf 12684992669) (lf 12684992669))) (node (node (lf 87421443301511) (lf 8855378520966094717072) (lf 3252619) (lf 87421443301511)) (node (lf 126455112851590) (lf 6375989279) (lf 126455112851590) (lf 126455112851590)) (node (lf 12416622771) (lf 132506990739664) (lf 12416622771) (lf 12416622771)) (node (lf 1745097) (lf 3440927) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13356032135) (lf 129206509478091) (lf 3359035) (lf 13356032135)) (node (lf 102815008776339) (lf 5973385241) (lf 83572547584016) (lf 102815008776339)) (node (lf 4094042157) (lf 57731273482279) (lf 4094042157) (lf 4094042157)) (node (lf 1531963) (lf 134706416484532) (lf 1531963) (lf 1531963))) (node (node (lf 5301854225) (lf 14832738445) (lf 3318163) (lf 5301854225)) (node (lf 2080595991) (lf 120410617757850) (lf 123155772080156) (lf 2080595991)) (node (lf 11745444006) (lf 131957033337000) (lf 11745444006) (lf 11745444006)) (node (lf 33539064438813) (lf 139104597409980) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 12013756563) (lf 132505178595533) (lf 3375473) (lf 12013756563)) (node (lf 53328528744465) (lf 139103322218701) (lf 1884262) (lf 53328528744465)) (node (lf 16174686377) (lf 139104396091597) (lf 16174686377) (lf 16174686377)) (node (lf 139100905906333) (lf 3326211) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 7969822186296669536392) (lf 133605361344659) (lf 3449251) (lf 7969822186296669536392)) (node (lf 12416524455) (lf 106390194929471083827036192) (lf 12416524455) (lf 12416524455)) (node (lf 16443187381) (lf 1990771) (lf 16443187381) (lf 16443187381)) (node (lf 127007486189767) (lf 3227941) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 10403029131) (lf 129206509461643) (lf 3506491) (lf 10403029131)) (node (lf 120409073901723) (lf 123709622493337) (lf 1179664) (lf 120409073901723)) (node (lf 15906218155) (lf 15504007367) (lf 15906218155) (lf 15906218155)) (node (lf 32439015923739) (lf 1693423836420964408) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 3154370567) (lf 114363102478534) (lf 3514795) (lf 3154370567)) (node (lf 10671571094) (lf 68725718605853) (lf 1294366) (lf 10671571094)) (node (lf 62125695688745) (lf 130307900334251) (lf 62125695688745) (lf 62125695688745)) (node (lf 12685107381) (lf 1056831) (lf 12685107381) (lf 12685107381))) (node (node (lf 99516339626131) (lf 132506252353743) (lf 3506545) (lf 99516339626131)) (node (lf 12081004712) (lf 139103053652125) (lf 2064508) (lf 12081004712)) (node (lf 3959857203) (lf 1135039063399170220) (lf 3959857203) (lf 3959857203)) (node (lf 516127) (lf 3482023) (lf 516127) (lf 516127))) (node (node (lf 50031738724379) (lf 6241853525) (lf 3375485) (lf 50031738724379)) (node (lf 12416524425) (lf 15101296856) (lf 12416524425) (lf 12416524425)) (node (lf 3825524759) (lf 16309313715) (lf 3825524759) (lf 3825524759)) (node (lf 7047159881) (lf 3359023) (lf 7047159881) (lf 7047159881))))) (node (node (node (node (lf 9799024774) (lf 15638077641) (lf 3244337) (lf 9799024774)) (node (lf 87421711769747) (lf 14295916693) (lf 3359103) (lf 87421711769747)) (node (lf 58827831894059) (lf 194620672491619) (lf 58827831894059) (lf 58827831894059)) (node (lf 1515577) (lf 8389566549) (lf 1515577) (lf 1515577))) (node (node (lf 15944059559947) (lf 14027432139) (lf 3178821) (lf 15944059559947)) (node (lf 121506572230797) (lf 12765570287955624935450) (lf 113259898847256) (lf 121506572230797)) (node (lf 1433647) (lf 7047274569) (lf 1433647) (lf 1433647)) (node (lf 103916399583387) (lf 68726792364093) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 96766755176584) (lf 62128917192783) (lf 3342691) (lf 96766755176584)) (node (lf 18144022470681) (lf 123709890977997) (lf 123159127523406) (lf 18144022470681)) (node (lf 132503030849709) (lf 129758144315562) (lf 132503030849709) (lf 132503030849709)) (node (lf 139100906021021) (lf 8658067553) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 2080563207) (lf 132506252353737) (lf 3277173) (lf 2080563207)) (node (lf 6912598055) (lf 6510338079) (lf 6912598055) (lf 6912598055)) (node (lf 133603213598867) (lf 13577380161131920359472) (lf 133603213598867) (lf 133603213598867)) (node (lf 1507504) (lf 3162391) (lf 1507504) (lf 1507504)))) (node (node (node (lf 11208302727) (lf 58829979639883) (lf 3473719) (lf 11208302727)) (node (lf 102814874558611) (lf 16443482325) (lf 3473791) (lf 102814874558611)) (node (lf 129204361715851) (lf 16242229475) (lf 129204361715851) (lf 129204361715851)) (node (lf 12416622745) (lf 139104664576181) (lf 12416622745) (lf 12416622745))) (node (node (lf 3154255883) (lf 14832771277) (lf 3359067) (lf 3154255883)) (node (lf 8117414155484147122316) (lf 120960977617098) (lf 131951596797976) (lf 8117414155484147122316)) (node (lf 96768768688294) (lf 132506789404873) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643761306) (lf 14020102025498287898684) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 5570256915) (lf 62127843385361) (lf 3359083) (lf 5570256915)) (node (lf 18143888220177) (lf 139103053766861) (lf 138552290541646) (lf 18143888220177)) (node (lf 11879686289) (lf 68727060930637) (lf 11879686289) (lf 11879686289)) (node (lf 16980091053) (lf 3162371) (lf 16980091053) (lf 16980091053))) (node (node (lf 83573018345606) (lf 1728595) (lf 3375481) (lf 83573018345606)) (node (lf 1384489) (lf 1843297) (lf 1384489) (lf 1384489)) (node (lf 12685058227) (lf 132506990739632) (lf 12685058227) (lf 12685058227)) (node (lf 1745101) (lf 3490079) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1122313) (lf 129207314784459) (lf 3391803) (lf 1122313)) (node (lf 120407194820755) (lf 6510288969) (lf 85771570872336) (lf 120407194820755)) (node (lf 11879686315) (lf 1612345848116297766) (lf 11879686315) (lf 11879686315)) (node (lf 33539064487979) (lf 1990887) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 5301985297) (lf 15906480269) (lf 3375457) (lf 5301985297)) (node (lf 6375596059) (lf 1810525) (lf 131951865233436) (lf 6375596059)) (node (lf 1450033) (lf 1925227) (lf 1450033) (lf 1450033)) (node (lf 68723570860077) (lf 139104597278908) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 14161240211) (lf 114912858316945) (lf 3408241) (lf 14161240211)) (node (lf 160532187676712) (lf 123709890863261) (lf 1917034) (lf 160532187676712)) (node (lf 16174686353) (lf 139104396091565) (lf 16174686353) (lf 16174686353)) (node (lf 9298010295745849426076) (lf 3350935) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 1269787) (lf 119860996235410) (lf 3473785) (lf 1269787)) (node (lf 15637749927) (lf 106390194929469984315408416) (lf 15637749927) (lf 15637749927)) (node (lf 12685058197) (lf 1666395641519816754) (lf 12685058197) (lf 12685058197)) (node (lf 113812943986823) (lf 3309861) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 13624254603) (lf 1053955576194228362) (lf 3522875) (lf 13624254603)) (node (lf 120409073868947) (lf 123709622395033) (lf 123154966773776) (lf 120409073868947)) (node (lf 12685025453) (lf 15503777959) (lf 12685025453) (lf 12685025453)) (node (lf 11584834534455804051498) (lf 1693423836420833336) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 5301985287) (lf 13960339658) (lf 3539297) (lf 5301985287)) (node (lf 10671571094) (lf 68725987057741) (lf 102266258800686) (lf 10671571094)) (node (lf 62125695688721) (lf 130307900137643) (lf 62125695688721) (lf 62125695688721)) (node (lf 12685107373) (lf 778303) (lf 12685107373) (lf 12685107373))) (node (node (lf 1237015) (lf 123709085573265) (lf 3539313) (lf 1237015)) (node (lf 1368103) (lf 8265136760400524181660) (lf 123159932829786) (lf 1368103)) (node (lf 7717953587) (lf 1974385) (lf 7717953587) (lf 7717953587)) (node (lf 12685090993) (lf 3514795) (lf 12685090993) (lf 12685090993))) (node (node (lf 32437673615379) (lf 7852466261) (lf 3391869) (lf 32437673615379)) (node (lf 15637881001) (lf 15101296848) (lf 15637881001) (lf 15637881001)) (node (lf 1396149973103820838) (lf 1099011914909499570) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 14027399367) (lf 3408175) (lf 14027399367) (lf 14027399367))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fa272c20503e1 0x122422444e7848a 0xfae24483ea89d3 0x8fa275c4750801) (w 0x11d4239425784ae 0x11cc23a845889db 0xff624483fc89df 0xbd423984750871)) (q (w 0xe6a278c39f0873 0xfac21b439b864a 0xf8c24383c087d7 0xf6c239839e89e7) (w 0x13d6244843688e7 0x10dc27bc489090d 0x13ee17a84f98782 0x10dc27ec4890829))) (q (q (w 0x10a421a83f689ff 0x1132280c1e901ae 0x13dc237444d87ba 0xe72281c3c109ef) (w 0x864157450588de 0x142611384e48a0f 0x121c285c48908a9 0x14361f083f0890f)) (q (w 0xf02287c10d0269 0xf8424944918922 0xfc61f885118782 0x302289c1f30481) (w 0x30a28ac0c300a2 0xb8c268451780da 0x6cc1d5451989a6 0xd8a28dc3c30712)))) (q (q (q (w 0xd3419283a109de 0x51c098451d8786 0x147e1a9836c828f 0xbf417f82810a11) (w 0x372284c2b30562 0x9741804521831e 0x14961f1847c8a47 0xc02293c43d0875)) (q (w 0xf6c206452984ce 0xfae1f582f287b7 0x10dc217c489085d 0x10761ef841c8a57) (w 0x10ca296c481082d 0x9640f8441d883a 0xc0416a82d10a5f 0xb1c297453185fa))) (q (q (w 0x123624683c08a5f 0x7c416a825305fd 0x14ce298829f053a 0x7c2288c5110825) (w 0x148229ac2d505a2 0xba426845218322 0x100e1ee84028a6f 0x60a29cc2e509a5)) (q (w 0x94c0f8453b830e 0x131417684bc8a7b 0x14fe04d800685db 0xba617484d1012e) (w 0xfb22a0c4890811 0xf8420243ed87b6 0x73c0a281e4880b 0xb3e16781f08a87))))) (q (q (q (q (w 0xfba2a2c48108fd 0x52406e43df87be 0x130c26081bd07df 0x2640604547823e) (w 0x76c0a284be8a93 0x109c0f4454b8a42 0x15360c880dc884f 0xf5e06b83d707f1)) (q (w 0x2fa1fcc0530561 0x154604a854f80d6 0x7822a9c09d0189 0x14b42054555829a) (w 0x15660c281a10aaf 0x1032218c4810861 0x5440f2440d89d6 0xbac26844eb839e))) (q (q (w 0x86c157455b897a 0x134c17384bc8abb 0xdbc103833285cf 0x8241b9455f86e2) (w 0xf7422d4561840a 0x137a22dc36707bb 0x12d625a84e3057a 0x5d40c980f903c9)) (q (w 0x11bc244844e89bf 0xd8427783a08ac7 0x1b4035853e89df 0x64a29fc0c30182) (w 0x11922b2c0d901b6 0x142c227446588ea 0x142e2448460889f 0xdcc1b7823106b5)))) (q (q (q (w 0x118c240840a8acf 0x118629284608ad3 0xcea292c17103ad 0x302227c365089e) (w 0xb94262456b813a 0x13541cb84da8adb 0xd3419284ee8adf 0x13fc17b44ef8776)) (q (w 0x41c0dc82450346 0x90426082c101a2 0x4d426b84b30986 0x1c08980130022) (w 0x27404d808d0aca 0x30c060805100ee 0xb9c2b683bf0776 0x6b227fc4d30532))) (q (q (w 0x12a22b6c16d02e2 0x1464173853f09fe 0x42c09844ff89ba 0x15ce0b185588ae3) (w 0xf3a2bac0f901b9 0x35c00083f308f6 0x15e614c839e8aef 0x602231c48108c5)) (q (w 0x15a61df83770ad2 0x15bc2bdc38309b9 0x15fe0d883aa8afb 0xf3e1e883cf0001) (w 0x120a0fdc1ff03f5 0xeb40c6829908e6 0xf4626e83bb0afa 0x60a239c08d0181)))))) (q (q (q (q (q (w 0x514089457d831a 0xb9a2c0c133026a 0x15cc26d45838182 0x5bc260837f01ce) (w 0x44c0eb813502f2 0x79c121811f055a 0x17c009801103c6 0x1c04e8077077e)) (q (w 0x13740dc809b012e 0x115a089c4730966 0x44c061416f8a8a 0xb041e88313061a) (w 0x13740dc853f0952 0x27426184730966 0x13fc26984c50b06 0x44e28c82e70a72))) (q (q (w 0x312156c1b103c5 0x8fa1e8c09707f2 0x86c0fdc24303f6 0x13fe07384c087f3) (w 0x96c0f8453f8ade 0xefc0b181a48ae7 0xf861f0841e8b0b 0xeb220fc3830759)) (q (w 0xe0c1dd82c10372 0xb9c23984b309ba 0x10541f1847d0a32 0x15e60c68578882b) (w 0xa0c05f805304f1 0x160a2c3c2b50566 0x40420a858500ee 0x86404e8586882b)))) (q (q (q (w 0x44c28c84c50986 0x3122c3c2e705ca 0x162e0c1858980be 0x10561ba84150b0d) (w 0xd740f8825b047d 0xdec1a1811d0466 0x86415a82b304e6 0x4c06143438226)) (q (w 0x8404b80070486 0x131426d82190686 0x105417382e50226 0xc3c1a444158a32) (w 0xc6a266c4cd0432 0x4d422484c101ce 0x11f40f9801507c6 0x1c0dc83af0486))) (q (q (w 0x26c15b84c30966 0xabc04e8097011a 0xc0c1bd834b056a 0x131410c8349068e) (w 0xc4c28c84cd09ba 0xb9408983bb0ade 0x90a0f9c41505ce 0x8641a4830f063a)) (q (w 0x10541728113098a 0x7ce28c81f306ea 0x90a172c1010345 0x4c29c84c70432) (w 0x25c04d80070226 0xb9c06181f30a32 0x9e41a184c6863b 0x7cc06280530a72))))) (q (q (q (q (w 0xc7415a82b30506 0xdec13c43438a32 0xa0c1a180530692 0x146408982b50566) (w 0x31618e82e7018a 0x31410c8539098d 0x31608981f30a32 0x1464089c2190989)) (q (w 0xc941d041f38a72 0xd0e1a98344863b 0x4c21bdc38106ed 0x70c0d54415821a) (w 0xc941288366899b 0x16362ab817e8b0f 0xb3a2c7c18d0951 0x14e426242cf859a))) (q (q (w 0x164600980068a73 0x25c2c882430a71 0xb9c06080c30136 0xe520f9c51903e6) (w 0xe041db45938516 0x11bc17b8579056e 0xac217bc299086e 0x155c0cf4595813e)) (q (w 0x46408f81308b2f 0x166e07981308b33 0x4d4079801101d9 0x8409a40f38262) (w 0x58c0d0459d8b02 0x26c2c880c28b3f 0x90c17383d10566 0x31416785190a72)))) (q (q (q (w 0x90c11f81ff0a32 0x4406145a18a72 0x16960e183b68b47 0xd622d3c1c30769) (w 0x15ac17345a986d6 0x1ac00345ab8a32 0x160429f45ad80da 0x15f40c080df02c6)) (q (w 0x90412282f68a7f 0x3141dd859105ef 0x86c2d684a909a6 0xb9c2d085190a72) (w 0x15e22c8c40907c6 0xcec1a583b50702 0x10241f1846f0776 0xcee20583d908a2))) (q (q (w 0x130407981f505ed 0xb3c19d8101020e 0x3141dd859107a2 0x7cc26b84d3041a) (w 0x16b425485ab0986 0x168428c85390436 0x31620483e305ce 0x68a17bc18d0a7d)) (q (w 0x3141ec81b1082e 0x130408382f70816 0x12cc00880d10b02 0x1dc04b808d000e) (w 0x17c2d684a90b06 0x168410d82e7077e 0x135c26985190a72 0x30c2d584c303e6))))))) (q (q (q (q (q (q (w 0xf840cf408d85ce 0x7ce073817e818b 0x14ba10dc28f0771 0xbde18082e7858a) (w 0xeec18e433b85fa 0xf461a683ae863b 0x112a1ecc34d06c9 0xb1c0f843e388ea)) (q (w 0x112e14481f0882f 0x60c206c40d0255 0x11d610081f088a3 0x60228cc2c5082d) (w 0x8c11f452f8aae 0x43e08781348a73 0xc04100c2010481 0x14f612c853c8a7f))) (q (q (w 0x14ba2c0c25d02b1 0x14be1df858502c6 0x160e0f3817103c9 0x16160ae81610aed) (w 0x7940f180f90325 0x99e13381f08b23 0x1686180822f05f9 0x16ae0f581ef0542)) (q (w 0xbf22d6c5370989 0xeca2d7c2ff040a 0x81c18045b18516 0x134403e84b28b67) (w 0xbd612882f480fb 0x8f22dac43d08b9 0xb241db423d8432 0x16e60a581308b6f)))) (q (q (q (w 0xe7a2ddc26505fd 0x13de1c183c109ee 0x122a178c4f905e1 0x8c10f44318862) (w 0xce210fc2b1055e 0xa740f84339869a 0x98c133429f853e 0xa6421c83a084c7)) (q (w 0xae41534267864a 0x166e2cd81348873 0x8441ea84230859 0x16d421d42118002) (w 0x10ee04580c0885b 0x2ea288c5110301 0xfb40c043f187e2 0x7440f143ed8176))) (q (q (w 0x122e24583c083a3 0xbc223fc47f0902 0x10ac0f444818572 0x102627a84088857) (w 0x122422a84e706c1 0x97411f44498892 0x139e12283008913 0x69427ac3e10925)) (q (w 0x61c0f345b58782 0x104e21284128b7b 0xbf22dfc24506c1 0x61c1ce45c18a6a) (w 0x171607f81e68b87 0x7822e3c18703c5 0x14ac17945c9830e 0x121e24383c08a57))))) (q (q (q (q (w 0xaba2e5c21d047d 0x30a2e6c217058e 0x20c15345cf80be 0x7a621481e88ba3) (w 0x10ca214c48f0781 0x13d41e04433887a 0x123e0ee84b8887b 0x68225cc1d9097d)) (q (w 0xb441d9443d887a 0xbca27ac38d097f 0x9141b344f989f2 0xf0421882a48ba7) (w 0xbfc1448300854b 0x17560e081ac8863 0x5542e245d78116 0xe6e1e4839a8bb3))) (q (q (w 0x10e22bcc3cb0af1 0xf3417a443985c6 0x15f60ec857c85eb 0x12022acc1d90ab1) (w 0xf2c13342e385c6 0xf4e1e9800084cf 0x35a000c3d50001 0xfd406b43d587e6)) (q (w 0x35e1fb80d687e7 0xf921e0c4930781 0x10941f443e5884a 0xfd623d844087d3) (w 0xfca1f3c47b07cd 0x114c22143f388da 0xf4e21a83d287ef 0xfea0f4c43503d1)))) (q (q (q (w 0x108c00043fb8846 0x108e11885a88003 0x1402171c3c705c5 0x442193c3270652) (w 0x121c1b244258042 0x1106109823e886b 0x2aa221c0770181 0xd6a229c1c10116)) (q (w 0x11b61b683730242 0x11ee1db812306b1 0x121c1b04481897e 0x14e0298276890f) (w 0x6440c7815101b9 0x1622249c1e303ca 0x70c1dc44bf80ee 0x16a61a684348b13))) (q (q (w 0x79222ec43308b9 0x2b60e080ad008a 0xeda2edc52103c5 0x58c1f64285850a) (w 0xe6c2b1833887db 0xaca182c383060a 0x3ec2e24339813a 0xd441a785008ac7)) (q (w 0x78c08f8158869f 0x6fc0f2411f83ce 0x11ec1d9450182a2 0x5e60bc839488f7) (w 0xee22e2c13703c9 0x7c20bcc3b302f2 0x16c216dc2db05ba 0xea216ec1790512)))))) (q (q (q (q (q (w 0x55c0f243b3869a 0xab60c382ac8b63 0xeca2eec15301b9 0x70c0d743b38706) (w 0xfae1f580ba8bbf 0x9e6159805704f1 0x7bc16382170b9a 0x7ac197846c842f)) (q (w 0xac41378378865f 0xa2411784e48b9b 0x9e613c82ae89cb 0x6ac0d7805502d1) (w 0x74c0ea80dc8bc3 0x756232848c83a7 0x7c22f1c0630175 0xd5c1da45e5845e))) (q (q (w 0x17a610c823e8bcf 0x17ae283828104f1 0x9e22f6c2810a0d 0x10b41b242138426) (w 0x17b614485ec885b 0x17be0e781cb01b9 0x17c619480e3062d 0x5fa225c2290895)) (q (w 0x27c15a45f3830e 0x85412b409f84ea 0x95e115836c842b 0x11b212ac2550ae5) (w 0x80c236425784ae 0x88c10842038482 0x7bc1aa81788423 0x88e0f7835882f3)))) (q (q (q (w 0x372236c1f70481 0x140c1d04573839a 0x17d61c783b68a07 0x17de1cb830d06fd) (w 0x78a2fcc38f0769 0x10b417a45fb82ea 0x3ec19a442d84a2 0xe1c1a742098412)) (q (w 0x8b401545fd8712 0xc2e1858348845b 0x4c22ffc1b9075d 0xd3a300c1a30202) (w 0x7c2195c32b065a 0x68a16bc2d705a6 0x25c2a7460380ee 0x153e10c85ea812f))) (q (q (w 0x8fa20bc289082d 0xa0402946058442 0x90c113822080a7 0x97c17f42218482) (w 0x181e0c881e6844f 0x724304c18f03c5 0x18360b381ac8c17 0x8fc120822908e9)) (q (w 0x8a618082270862 0x3b223ac1c903c5 0x3a4097431f863e 0x6bc02a81aa81d3) (w 0x183e06f813480ab 0xdda308c2cf0561 0x6342b4461382c6 0xa0c2f243838706))))) (q (q (q (q (w 0x4c2159c2b50566 0xefc22842b5829a 0x179608283d288a3 0xaca2c6c58d0341) (w 0x7fe121823f03fe 0x1856106834b068d 0x5fa30bc4050255 0x96c101461982c6)) (q (w 0xb3414286108407 0x6cc0cf428583da 0x8a2166c1d902ba 0x15da114c08d04be) (w 0xd62013c0270052 0xedc0d5811d05aa 0x8ac1a44029876a 0x10424c411d868a))) (q (q (w 0xcc24d42d5806e 0xd9a16ac2d50976 0x3141e044998496 0xaec29582a6818b) (w 0x162225dc3bf077a 0x372295c34b056e 0x186e0a48611828a 0x37225cc1db0971)) (q (w 0x63c0f2861d837e 0x4c225cc4b90322 0x12e406e81e50232 0x1a08cc191031e) (w 0x83c25d44b98132 0x12e628b84b88c3f 0x1842310c5510182 0x184608c8191031e)))) (q (q (q (w 0x6ba247c1db091d 0x45c2a8848f0972 0x152c308848f01ba 0x63c08c81df03b2) (w 0x2640d741198322 0xed4147839483bf 0x3d4099448f8772 0x12ea25cc0f901eb)) (q (w 0x6aa124c20f0492 0xa0c13b44bb82e2 0x86e10d839484ef 0x12ea2a5c1a70259) (w 0x86c1c944bb82da 0xdbe1a9836e8437 0x16ca1c9c59d0181 0x7940a683350412))) (q (q (w 0x82607f819302e2 0x69e09881a703c9 0x6b2123c2470c3d 0xb820b4c56d02d2) (w 0x13022d0c2fd0b42 0x6f430e45b383b6 0x152e2a581e48c23 0x46430ec1bd03c5)) (q (w 0x5240a284af01ba 0x11741b244af829a 0x83c1a6824b054e 0x88425684a708bb) (w 0x12bc24a8135021a 0xaf42a581370296 0x128c25880130022 0x30c03b809d0956)))))))) (q (q (q (q (q (q (q (w 0xefc1de80c10a2e 0xd6224ac5b30006 0xed408684a38466 0x129e0ba84bb076e) (w 0x78c0a681450c36 0x30c00881c30a96 0x12562d984950182 0x79c255c61d0c35)) (q (w 0x77408cc4a50232 0x16ca24ac5b3092a 0x1a08cc1dd0232 0x12b62a884a58a92) (w 0x462257c0950181 0x4642578495094a 0x2ac11a802a892b 0x10ec08c40a98152))) (q (q (w 0x168c2874119892a 0x2642d984d7000e 0x12d422e42358182 0x131c270849f09c6) (w 0x92222ec3bf077a 0x92c227424981a2 0xc82107c3bd041e 0x147426483970622)) (q (w 0x131c1048029099e 0xefc1de842d041e 0x4dc19b811900e2 0x78c0c385b3029a) (w 0xc441908398877b 0xd341da84dc885b 0x9b21dec3bd0696 0x16ac18085a103da)))) (q (q (q (w 0x14c2fb40298052 0x1c41048029085a 0x16cc0a6814b0232 0x924270402983c6) (w 0xef2029c4b70996 0x82608c80d50532 0x131c1da834b041d 0x464029820908ba)) (q (w 0x16cc0a6814b026e 0x1284068824680a7 0x14c24b849f0936 0x4d408084d10052) (w 0x30c00980110442 0x26403b843b0232 0x8d419b80c1013a 0x5d40b6814d0296))) (q (q (w 0x16cc30d81bd03c6 0xa62d980c1034e 0xa408c807100dd 0xb82014c4af0186) (w 0x14e2d781eb03da 0xdfc08683970619 0x1c6306805700aa 0xeda014c0290979)) (q (w 0xa208cc3b50946 0x129c0f1402983ba 0xaa413b41a7837a 0x7c2107c37f0413) (w 0xb7a11ac26504d2 0xb6c1178535059e 0xc941b1422f851e 0x9260e181e0848f))))) (q (q (q (q (w 0x7b60f68263065d 0x8be1da822f0771 0x121a132c4250ad9 0xe2a136c3c5069a) (w 0x43c1c9427788d6 0x81e10383348553 0xa6626982990951 0xb5216dc4610755)) (q (w 0x4ca16ac25d04d6 0x7ac10140f781ee 0xb8606385e28407 0x1422197c20b0091) (w 0x8d40ac43358596 0xe440f8439384c6 0x108e0908422877b 0xc7a00fc01f0459))) (q (q (w 0xbac2e84015802a 0xbae1e283d8845b 0xf4218fc3c3083d 0x81410043d1878a) (w 0x69e06d81a68403 0x1c2102c3c309ed 0xf241d9407182ce 0x17404380a882cf)) (q (w 0xd6a02ec0050392 0x37c09940a983d6 0xd6e223830883d7 0x75a054c0a90665) (w 0x112c17f41d78b32 0xd1408e835c8667 0xc10e81fa823b 0x7ee2bd84da8007)))) (q (q (q (w 0xb20a3c10b028d 0x86c2f3421d846e 0x186c0f2421b86ae 0xd5e0a28570846f) (w 0x28c02c805b004d 0x6f42ee4027814a 0x1660f181e7037e 0xe5202dc16f05d5)) (q (w 0x28e08c848f0446 0xc7a052c25109e1 0x159a0b7c4570a8a 0x9411f40a98152) (w 0xf0c23f831e804b 0xd7612e83728447 0x3a6086814901d1 0xdda1cac1630301))) (q (q (w 0x7140d642db85b6 0x18e03184a8838b 0xaa1d9c3cb09f1 0x7605880ab003a) (w 0x1862015c3cb09f5 0x185c1e040ab83b2 0x107e130837287b3 0x10b60ec83c50851)) (q (w 0x5fa21ec1d90879 0x612206c0e7081a 0x112e0ec804d02c2 0x104c1ce83150155) (w 0x76427983c108de 0x113e0a581e4862b 0x11b20a7c14f03c9 0x92c2d4445d8a7a)))))) (q (q (q (q (q (w 0x18c1f64461878a 0x3ac19043ed83b2 0x127401984bc81d7 0x1312236c4c108d7) (w 0x144c18c42e985d2 0xc9e15f83268633 0x11fe0c5818907ad 0x1a243c0410979)) (q (w 0x8e02a823f0046 0x1a24ac1fb0739 0x7ec309408f811e 0xe9c179449789b6) (w 0xb0425943a786ca 0x126e0d881c107a2 0x134224fc06307e1 0xcfc11f41ff83fe))) (q (q (w 0x13440418438867f 0xdca250c20d0432 0x8642ad44a384d6 0x97c18044a585da) (w 0xbf41698234894f 0x20c21e42358602 0x12c625e84d10ab6 0x304079807705c9)) (q (w 0x174a079c1d90186 0x5426c8241064a 0x4c42cd8137029a 0xf740d18101026a) (w 0xf0c1e0842907c2 0x16e2172c08303b2 0xd40d1849d0202 0x13141e183c107c2)))) (q (q (q (w 0x135404181d905ca 0x182c11b42e5872e 0xf0c11bc3f100c6 0x6e4259808303b2) (w 0x156c172c2e50362 0x127225ac4bd09a2 0x5340a584d90b0e 0x76430044b7826e)) (q (w 0x79c0e6854c898f 0x15f20e6c60b03ca 0x734254806303d6 0x12dc26380790966) (w 0xf741e083e10826 0x12ca0f5c1d90852 0x132603b8079066a 0x3c0f1817700e5))) (q (q (w 0x186c09a80ed031e 0x17c03181010292 0x13241f881a3098e 0xf041f081eb09a6) (w 0xf0c1cb84d503b2 0x130c25a84bd001f 0x16ac0b9801c80e7 0xb2c30581c908ea)) (q (w 0x7ae129844082ef 0x17f2220c29f0675 0x60c1b1829b01c6 0x102c22b831d073a) (w 0x38e19283bb08e2 0x904207824508b5 0x4d406f80150afa 0x38c29681a30202))))) (q (q (q (q (w 0x5340a484d9064a 0x561dd81d9026e 0x37c0d185570af9 0x76409881330202) (w 0x4be06f812e8267 0x12a403180150265 0x132426a81eb0882 0x1cc04682ed072e)) (q (w 0x5626184b5097a 0xa642bc83a505e1 0x134c25b81cd0952 0x1234276842907ba) (w 0x132411b40738786 0x7642b783c300e6 0x6e425981b106ea 0x5dc0c940738986))) (q (q (w 0x78c2208149028a 0xb2c0f5822703ca 0x12cc039808d05da 0x12d400a81b10372) (w 0x3a00ac4bd0986 0x130c17284d100e6 0x156c0f58440801f 0x12a4007808d05da)) (q (w 0x3e25e8015031a 0x7340f385990a49 0xf0c258401583ca 0x734305861a80e7) (w 0xf142aa84d883d7 0x18c1f683f1030e 0x6c40dc84b303d6 0x13442ad808300e6)))) (q (q (q (w 0x1ce0b184bd03b2 0xd4421583fb0211 0x67c13e82bf03fa 0x13e4175836706ca) (w 0x2041ee83e109f6 0x10f421683c104a2 0xf140ec808d09a6 0x7bc16382128213)) (q (w 0x84e0c6839483fb 0x7f422084a900c6 0x10f420c82ed07b6 0xf1408484c90342) (w 0x5340a584d9093a 0x58c09381d9026e 0x130c26d84bd00e6 0x18c09781848213))) (q (q (w 0x12cc0cf81eb0202 0xf0403c841307c2 0x23426983c7087a 0x4be26d816303b2) (w 0x4ca11bc3c30879 0x7f422084a900c6 0x4bc264823705da 0x12f403981630212)) (q (w 0xe9a084c4c309b6 0x124412883dd0a4e 0x76404684d3085a 0x127406e8177078a) (w 0x5240a5814509b2 0x6e42598137029a 0x1cc08481b103ca 0x15ca039c4c309b6))))))) (q (q (q (q (q (q (w 0x79c25c81098392 0x3c039412f83ca 0x12a430584b2801f 0x127406e80cb0192) (w 0x1ce0a4814b028a 0x3c03983a30029 0x13242684015897a 0x3d408441338106)) (q (w 0x5425480c70966 0x12f403981e503ce 0xb0427c400f801e 0x5604684d304a2) (w 0x764245852d01e5 0x8405041c9878a 0x4d60608515026a 0x4d404b82a9000d))) (q (q (w 0x182c1cb851701da 0x5240a280dd001e 0x23414c802a812f 0xae269825109a6) (w 0x3cc02f852d01c5 0x4dc0c681c90186 0x53426c839709aa 0x3c04b84a903b2)) (q (w 0xf7421640e38986 0x117426285ad0932 0x3b6169806f03e2 0xc9400e80c308e6) (w 0x12cc0b9805d0b56 0x38c0d881b903c6 0x764015839709aa 0x52c24e81370986)))) (q (q (q (w 0xf140a4814501ba 0x25c007814d09b2 0x1c06f810e81c7 0x17c03581b90ab2) (w 0x145c06184b300ee 0x292035c60b0182 0x52052c4d30532 0x17c2ac4015878a)) (q (w 0x1ac2ce80c301be 0x12cc0dc84430182 0x16b2035c4c30c16 0xb4c28881f108ba) (w 0x11cc00e805f00de 0x61c0b985ab0186 0x374084847500ba 0x10641ed821281e7))) (q (q (w 0x30402f80770342 0x3cc25981b90186 0x76403584a90056 0x3740a5849d001e) (w 0x13641e28149028a 0x38c26d8163029a 0x4bc0eb402b8986 0x1ae2c181e50746)) (q (w 0x3b400e402b8056 0x16ac0bb80c3064a 0x11d402e81730ade 0x35425984d30212) (w 0x130c04b84a9019e 0x127409b802b001e 0x5240a280dd0296 0xdd40a684d9078a))))) (q (q (q (q (w 0x1564010860e803b 0x145403b805f000e 0x6e428b80c10186 0x134a04bc60b0966) (w 0x33c06a84b301e6 0x58c04b849d0952 0x3741e2801d09b6 0x5240a5814509b2)) (q (w 0x3c26181d9029a 0x1342007c06b0056 0x19c1e7401d866a 0x5140b680dc8057) (w 0x1ae0f281e30292 0x144204bc39709a9 0xa7a071c1d90332 0x17d406e40ed8462))) (q (q (w 0xac426840f383a6 0x1dc041826f021f 0x13f428581a106f2 0x1dc2e6412f83b2) (w 0x12c4245843d08c6 0xb242ad413583b2 0x10741164177811a 0xf3c00c801b034a)) (q (w 0x76405d806500ce 0x7642cf40198106 0xaac29c80a08393 0x8fc06180c100a2) (w 0xbd4204839483a7 0x18c14c84db031a 0x7640f580f30952 0x53426c81450292)))) (q (q (q (w 0x234039814b093a 0x89421340f389a6 0x5c00c82a70086 0x1d428683e5085e) (w 0xbcc02f843f086e 0x1e40ec82bb07d6 0xd40898358802f 0xd626882790456)) (q (w 0xa5c1498163002e 0x13c405284db0522 0xe3c1c8817b02ea 0xf241db83b90702) (w 0x13642698251011a 0x640da83d4802f 0x10fc21b850d025e 0xd40b182bb05e6))) (q (q (w 0xe3c1c8818b09b6 0xedc1dc80170702 0xf2409b80f30966 0x52406e81cb02d6) (w 0x9440468073028a 0x13640a5849d09a6 0xadc1d94017829a 0x2342698251002e)) (q (w 0x13640a5849d03b2 0x17ea00bc073029a 0x660e583b70396 0xd60a2814901ba) (w 0xb2403e8609093d 0x5c01a817705b2 0xf240ec84bd00e6 0x3740e5814d09b2)))))) (q (q (q (q (q (w 0xeca00bc1450292 0x7640f584a901aa 0xd615b849d04a2 0x12cc06981d90765) (w 0x1274128808d056e 0x6401a84d309b2 0x52406e808d09a6 0x53426c814b028a)) (q (w 0x92c29f84c48033 0xed41a58435048a 0x74a01ac1d909b2 0x14d401a85ad04b2) (w 0x5d42db83b705b2 0x72c00b801903c6 0x136406e849d0792 0x5340a4814b028a))) (q (q (w 0x3c26e84c3026e 0x73c07a80dc802f 0x13742c181e703ca 0x1312007c017001e) (w 0x112c21e40178082 0x7641e0841302c2 0x111c08280008033 0xc1c0cf80e5009a)) (q (w 0x58c05583950392 0xd60ec84db092e 0xdc42b0823303e1 0x1ce019849c8087) (w 0x1d60ec859702fd 0x15da03cc1570939 0x29603280670316 0x7fa069c157083d)))) (q (q (q (w 0x7640d180770106 0xc5c1c383268107 0x39c1d583af0a36 0xd2426a834b0606) (w 0x404081830b068e 0x5c1e384a10106 0xf8424884330982 0xf8c279847d0782)) (q (w 0x134c1e3808d091a 0x4aa00bc1d909ba 0x135407380838b8a 0x3c26084c303b2) (w 0x614052817e81ab 0x3540738105032e 0x13040ec839709aa 0x6cc0db81b1001e))) (q (q (w 0x5fa06ac4c309ba 0x5a079c18b01c2 0x104c202800f01aa 0x134c1e3808d0782) (w 0x5e26181d909ba 0x4dc05a85bd0305 0xe5c26a80e70256 0x135c08381d90346)) (q (w 0x41c0ec808281ab 0x5842da40838362 0x20a03fc1d900fe 0xf3c1ea808381c2) (w 0x6dc03f8039007a 0x135c08382cd01aa 0x101400784c1002e 0xf1c1e083e10826))))) (q (q (q (q (w 0x76404684dd09a6 0x2d40c240178986 0x394070857681ab 0x67c04081b701aa) (w 0x104c166807f0b6a 0x2060ec83c107c2 0x76411182b70269 0xc54052818481ab)) (q (w 0x7641e0841301ce 0x38405540a582c6 0xc1c223847f07ae 0xcdc06a81b3014a) (w 0x4140ec83c10826 0x12f40b180810206 0x35608384d6814b 0x125c0b18081014a))) (q (q (w 0x119400b84db03f6 0x3c26081d9091a 0xf1c04684bd0986 0xc5a00bc4dd09a6) (w 0x111c1ea830901e2 0xe401e8001079e 0x2aa089c0e70256 0x97c24e412f8b8e)) (q (w 0x13042528033047e 0x14b424582ed097a 0x3c00b84dd0786 0x136209ac4c303b2) (w 0xadc20b83d10406 0x127412f84a705fe 0x156c09a84d70066 0x14b423e848b05da)))) (q (q (q (w 0x13040ec81a309fa 0x12f400b8133001e 0x4d626e83c30986 0x130419b81130add) (w 0x4d40d981b706ea 0xf8c1e0840500fe 0x3c26e83c3091a 0x1fe26184bd03b2)) (q (w 0xe401e80830b09 0x16d4202807f09ae 0x3c26081d90782 0x6dc1e184bd0266) (w 0x5c26184dd026a 0xbfc12f807280ff 0xbb42ad82cb00e7 0x4d40dc84b300fe))) (q (q (w 0x137400784c10986 0x18a03fc017097a 0x129c10a8183053e 0x1614262849d0316) (w 0xf402080330252 0x40c0828133087a 0xf04209810709ae 0xaa041c1d90786)) (q (w 0x4a40c2402b80ca 0x65c07983d50056 0xf0420980830366 0x40c08283c303b2) (w 0xc9422483168057 0xd2c073848909b2 0xd241a384d50606 0xac17684a50616))))))))) (q (q (q (q (q (q (q (q (w 0x1fc080810709ae 0x12f426e84c10786 0xae261800f002e 0x161203fc309062d) (w 0x40c08280e501c2 0xbfc163829e8107 0x63412f84a70952 0x2dc019852f093a)) (q (w 0x204176855b0172 0x58c25e84dd0786 0xccc11f408189b6 0x29423284968227) (w 0xf0c26d81d9091a 0xbf2052c1fb09ba 0x6e425982cb0bd6 0xd241a5830305b6))) (q (q (w 0xbb42ad84a5068e 0x13741e181fb014a 0x135c08084db02c6 0xac2608081020e) (w 0x5e00784c3002e 0x38421c801b0b09 0x11cc09584d101ca 0x6dc0f284b3026e)) (q (w 0x6940d181b10372 0x14b424884330886 0x2341e084050916 0xae0ec84d3078e) (w 0x135402f80e70309 0x1dc0ce8397017e 0xf1c04683c10826 0xeba040c1d909a6)))) (q (q (q (w 0x10cc15c84390c2a 0xf1c24585450922 0x63403684a8814b 0x14404d8183000e) (w 0x14606180c100be 0x78a052c1d90149 0x2940d881970be6 0x204094805109a2)) (q (w 0xac080810709ae 0x13040ec83c10826 0x23400b84c3001e 0xae26e84d3078e) (w 0x4ac28880e500d1 0xf5409b818707ce 0x6c40db81e503c6 0x122c29682cd033e))) (q (q (w 0x1a60ec83c1080a 0x88c15b82b9021d 0x1dc02780690336 0xf0420980f30166) (w 0x58c26983c7011a 0xc1a034c26f03b2 0xf540c383f5062a 0x40c0d881b303c6)) (q (w 0x1a42da81c9020e 0x125c1bc80f30af2 0x14b4231841308de 0x58c24583c109e6) (w 0x76401584db03f6 0x5c261800f0982 0x137426983c7011a 0x76408380c48057))))) (q (q (q (q (w 0x3bc004858480d3 0x2060438109000e 0x111c00683090635 0x62c23f8585001b) (w 0x764061805f0306 0x20c1cb84d5010f 0x68c08381050206 0x10f4296841307c6)) (q (w 0x76424583c1091a 0x5c22183c306ea 0x130c00784c109ba 0x17c0c381808107) (w 0x4e406181e7010e 0xf6c095802f026e 0x106c20c8403089a 0x21e07381d90346))) (q (q (w 0x78c2b285810481 0x204036801303ca 0x1614050800701de 0x30c06085150006) (w 0xac24e84c30062 0xe00784c1002e 0xc040c5cf0ab1 0x127404381050206)) (q (w 0x110c1ba85ad0452 0x39c04183370986 0x130400b839709aa 0xf6c0284003801e) (w 0x39c0ec81a30832 0x21e09e85fc8107 0x17c2050c1d90b19 0x5842c2800106b6)))) (q (q (q (w 0x1564004844d0003 0x17c04d8007081e 0x30c060851500a2 0x20c082810303b2) (w 0xe5c26a80e70006 0x5c2218375066e 0xe261800f0982 0x30c0f3805f0a75)) (q (w 0x39c041c12b026e 0x106420183db0ade 0x135c08381a30836 0x130c0ec84430006) (w 0x3c260801706ea 0xf6c2e781828007 0x8a42c0409b8802 0x4c2d685650482))) (q (q (w 0x22400383c100da 0x30428a84730826 0x4ac0cb817f0186 0xe5c26a80e70136) (w 0x4dc2e384c103b2 0x6c40f281e301f2 0x26e073856e8113 0xc0dc80890965)) (q (w 0xac26184dd0786 0x180a001c00f002e 0x20c20580c10a5a 0x1312044c10703b2) (w 0xc4c1cc40a5806e 0x58c2218080818b 0x13c2bb408189b6 0xde408281030312)))))) (q (q (q (q (q (w 0x118c209819f006a 0x122c1e0843d0a5a 0x136c0b181d900d2 0x3940fd84dd0786) (w 0x74259403581c2 0x7603b807b010a 0xa4414f858f073d 0x134417e8217009f)) (q (w 0xde418f82a3056e 0x13f4276846508fa 0x135c22181c90832 0x2161e184db02c6) (w 0x98c1cf829d0b1d 0xbf417f84d90522 0xc7c1d582b7069a 0x106427e84ed08fa))) (q (q (w 0x58c0ec8107033e 0x21401a41098786 0x136c06281090102 0x136201ac1fb09ba) (w 0x16b414883250a46 0xf04239839f073a 0x2ac2a0841308de 0x1362040c1d901ce)) (q (w 0xf5c169832d04c6 0xa4422382fd0602 0xe7c1ce8107060e 0x118c23781a5092e) (w 0x110c20585410a5a 0x6dc0b181d90156 0x6e425980810366 0xf0c0fd81b10b8e)))) (q (q (q (w 0x16d2042c4dd09b6 0xc1c0838511097e 0x58c0ec81d5092e 0x2ae26e83c309b6) (w 0xc1c08384430a5d 0x2ac061805f0ad2 0x21407083d7088e 0x6cc2e384b30102)) (q (w 0xd40d881b9036e 0x58c26e83c303f6 0x5c015800309b6 0xe00784c10986) (w 0x5e06b800b07a5 0x2d4015c0bd0979 0x37201ac07700be 0x7840e581cf0c0e))) (q (q (w 0x60c0c3818d0952 0x68c0958137006a 0x21607381d90103 0x2c0c1847f0019) (w 0x21408281030002 0x202000c0e703b2 0x5a006c1d9020e 0x61408281030312)) (q (w 0x7640cf80f302fe 0x58c000401781ce 0x104c1f1800d002e 0x123400c852d080a) (w 0x764073848b0782 0x5e01a8184801b 0x661e5800d012d 0x5e0ec8163002d))))) (q (q (q (q (w 0x35c183838506ed 0x61c0e84081888a 0x1ec02684b30a22 0x5c072808107a6) (w 0x67c07981050206 0x136c0b181c900d2 0x14b423184130032 0x764006848b0782)) (q (w 0xc00784c10986 0x5e26983cb011a 0x6601c80510979 0xc9426c815506dd) (w 0xd4c2fc404d8646 0x13426c85ef01ba 0x119c1c5404d864a 0xe84184829307ee))) (q (q (w 0x1461e58317073a 0x13426c815106dd 0x142026c323064a 0x1612028c4ed07c6) (w 0x7640c180190016 0xf401c83d280d3 0x4ac08a847e8073 0x7640ae819700a2)) (q (w 0x39c18b8309088e 0x40c095403d87c6 0xf2028c1d9022a 0xdd41d18337009a) (w 0xa0c0e682de807b 0xedc1da837f0466 0xe741d083810532 0x50a03dc4d30796)))) (q (q (q (w 0xfcc2c28407005e 0x2c03d83250652 0x56c07381d90306 0xe2a017c13702ba) (w 0xe741d084690526 0x1a400c80f107a6 0x17240c1802f0016 0x4ac09b803d061a)) (q (w 0x7640ae8161032e 0xdd418981b10746 0x14427684d30796 0x13403f400b81ce) (w 0x16d200cc375066e 0x135c083802f806a 0x61423f84470032 0xf8c028800b02fe))) (q (q (w 0xf0424684050826 0x134c04681d90796 0x5c00184c301ce 0x4ba005c00f0982) (w 0x7641e583c10826 0x2c26d80198362 0x3c26084c301ce 0x2e00b84d3011a)) (q (w 0x5c00580190add 0x66261808d09a6 0xf2c0ec8163005d 0xbc15680e2805f) (w 0xf2c0ec81630b6a 0x6404b812909b6 0x23400784c10986 0x2e005801709a6))))))) (q (q (q (q (q (q (w 0x14d200bc35306e1 0xc0417f804b0416 0xbe13582fe8033 0xaa01ec0630979) (w 0x60c03b813300be 0x100429683db0346 0x60a015c1d907fe 0x14b420981a3006a)) (q (w 0xd60ec848b0782 0xd4c00b84f504c5 0xfc01d85848097 0x127400c825f098a) (w 0x136409d813f027a 0xac09581370096 0x660b184db03b2 0x37201dc00d0add))) (q (q (w 0x5440aa85ef0bf2 0x201fc3530096 0xff42a084fd09d2 0xa44180400182c6) (w 0x12e1b3831d048a 0x134000845508de 0x136c26b803f09b2 0x9fc13b406982c6)) (q (w 0x4f418e839d07ae 0x134000806908de 0xec01f84d90ade 0x135c04d80190206) (w 0x58c26d815d0746 0x68c2ab81828003 0xd425e80b70172 0x41c0ec802b0112)))) (q (q (q (w 0xbb40bb80728033 0x404d8018806b 0x10c4021400182c6 0x131424e84a7044e) (w 0x12f416a80410066 0xac0958089026e 0x10a00cc10703b2 0x39c04b402b8512)) (q (w 0xfc26b80190067 0x136c00083c909b2 0xe406b400182c6 0x4ac041813d097a) (w 0x764202841300a2 0xf24026804a8033 0x15bc01dc03f09b2 0x11e41e085c509b6))) (q (q (w 0xf2404d801908be 0x136c0ec803f09b2 0x14cc26240198362 0x12f4020c04100c6) (w 0x101420981830106 0x14f414882fa8087 0x16dc1c0838d073e 0x12e176855b02ee)) (q (w 0xedc1bf8057041d 0xc940a884d880af 0xe041c7839d01ba 0x114402f80bf00ae) (w 0xe5c09b80f9061a 0x12c0f181e50ade 0x136c02184790782 0x6c426d81d90066))))) (q (q (q (q (w 0x58400081970032 0x10e0ad816302ba 0xb8401c84210375 0x104420183df00a2) (w 0x12a40318183081e 0x15c2c5403983b2 0x64c200838f07b6 0xc3409b80f90256)) (q (w 0x12f40f1839703ca 0x124c1d181d90072 0xf2426c809b0362 0x65c00c80430776) (w 0x5740ad80010332 0x60b184db02c2 0x54c00cc0370939 0x61c2e381e70bde))) (q (q (w 0x6342548533098a 0x130426180010073 0x60058003001e 0x10e1ba809b00e9) (w 0xd1417e83b103c9 0xec1818291026e 0x11342378317063a 0x5fc207854107ba)) (q (w 0x1354073800d009a 0xfc26c83c9072e 0x10c080810709ae 0x5fa006c03903b2) (w 0x352019c1d90066 0x4dc073812b0076 0x11bc1e081e50ade 0x150420983dd0806)))) (q (q (q (w 0xdd40ec8033081e 0x1352019c00d0362 0x7941cb8137081a 0x136401f84d7020e) (w 0x6c40ec80330792 0x340d885c7001a 0xc00784c10986 0x202006c0010016)) (q (w 0x3cc0bf83d301ce 0x19408381050206 0x16d4231841300ce 0x76424583c10a22) (w 0xd601a84bc8067 0xf6c01cc0410301 0x4cc0ec81c90832 0xdea01dc4db097a))) (q (q (w 0xd4c1a183b50606 0x694080810709ae 0xfe0ec852d08c6 0x6c401f840b0071) (w 0xcc1e484d90076 0x76425e8133006a 0x1b4174403389b6 0x8a42d640358a66)) (q (w 0x159426f81590b6e 0x3e406180c1006a 0x6c401f81e303ca 0x104c1e084430142) (w 0x13040ec817f0816 0xbf407682dc806b 0x144201cc2c905fe 0x131401c85370b9e)))))) (q (q (q (q (q (w 0x60201dc1d90a66 0xfe20c83db0b9e 0x10601981d9033e 0x604040806107a5) (w 0x722021c3db08ca 0x40c02184190886 0x7640208107020a 0x106254803309b6)) (q (w 0x14442da80610bc9 0x8042d6404383b2 0x6d418080d70086 0xb4425984430726) (w 0x16dc1db82d90a6a 0x3e406e816b02ea 0x6c40f181e50aca 0x38401d84a90082))) (q (q (w 0x136c01a80e701ca 0x28201ac4c10066 0x741e9403b8886 0x41c08281030102) (w 0x102c2968463033e 0x1dc05f805f0302 0xfc0d0401d83b2 0x39c07280e1003a)) (q (w 0xcc26d81d90076 0x804052401d8982 0x5d41db85350a52 0x5440ab80dd093a) (w 0x6c40f181e501f2 0xd41e484d9003a 0xf2426c401d8982 0x17bc2d6843d02aa)))) (q (q (q (w 0x79c01c807d0362 0x12a429981d10b8e 0x3400e8187031a 0xc00784c30002) (w 0x5c41da40018016 0x42c2b3400382ea 0x36048808e8017 0x372007c32b06cd)) (q (w 0x73c10d401d822e 0x36c0e581188067 0xe60df814e806b 0xee26e81fb0759) (w 0x140a019c0db0065 0xcc42b3403f864a 0x3e00783648083 0x172021c1250439))) (q (q (w 0xf24123404b81b6 0x1461688480809b 0x9a007c3c3001d 0xe340284027819e) (w 0x15e1e285a880a3 0xb3c1db81790779 0xc0421882a080bb 0x16e02d816680c3)) (q (w 0xd3a031c3dd001d 0x2a42af40658536 0x1a612781e880cf 0x1b62b380f700cd) (w 0x1ce1c382c30751 0x1a606b824d00d1 0xe741b3808706c1 0x1d61808245064a))))) (q (q (q (q (w 0x16fa03dc2730a79 0x83423b823f07ba 0xeec14883050736 0x16da03ec325069a) (w 0xb7406d81230b26 0x153c1ac407f8592 0x7f416482dd00fe 0xbfc046407f811a)) (q (w 0x136409f849c8103 0xeac156839e8107 0x115c22c854509da 0x3ac26040858776) (w 0xbac1b080830646 0x21426c834d0776 0x20e14884d9069a 0x20c26a807d09b5))) (q (q (w 0x8ec0008595000e 0x914140855d055e 0x14f412e84d904be 0x1374176808d0102) (w 0xbf426b831103f6 0x17b417e407d811a 0xbb404680810a7a 0x1fc298407d80fa)) (q (w 0x1f4176808104ba 0xbb203ec55b011a 0x163c277407f847e 0x136414f839709aa) (w 0x204122825d04a6 0xbb403e808d0522 0x23417e84dd09ae 0x94c028853c8107)))) (q (q (q (w 0x20c176808104ba 0x1fa028c07d011a 0xbb4252850700f6 0x156c03e808d00a2) (w 0x23416584b280a3 0xbdc028407b80a2 0x13a03ec08d05da 0x13b419d808d0776)) (q (w 0x13641a683a90906 0x7d411e84d703da 0xadc1dd839903f6 0xbb417382c909ba) (w 0x14416282c703e2 0xf40c0404f811a 0xa7c254407f82b6 0x234163818d00fa))) (q (q (w 0xfe4003407d80a2 0xb1c0f882ed03ee 0x2060468051058a 0x2042ff809f0985) (w 0xb2426e82b70776 0x13c03d8051011a 0x110403f837e8107 0x104c276839d0702)) (q (w 0xefc1dd84850906 0x14404682ed058e 0x80a03ec07d009e 0xb1c0f882ed0592) (w 0x1fe0468051058a 0x6c4155860d0985 0x1f41e880830bfe 0xadc1dd808104ea)))))))) (q (q (q (q (q (q (q (w 0x1354192830d00f6 0x13641a6804f072e 0xb2426e84d700fe 0xb9c1208051011a) (w 0x17a404682ed00a2 0x234176805105ce 0x9cc10f404f8ab6 0x146417f405183de)) (q (w 0xc0203dc5ad011a 0x1ee03d808d0226 0x16b403d853f0119 0x1f62b5804e80f7) (w 0x1ee03d807f8002 0x114a040c2fd0119 0xaf417e84b3051a 0x184202dc05b056e))) (q (q (w 0x79c0f284c101ea 0x13640008137027e 0x23412f849d04ba 0x15bc02d808380f6) (w 0x42688245009e 0x14f412e84d909ae 0x137403d808d0b5a 0x13040c381f280b7)) (q (w 0x6c40ad806b03c6 0xa0c14783d106fe 0x1472042c3bf056e 0xbf4148829f0b1e) (w 0x104c2a28083010a 0xc341b0845f08ae 0x16c18983250732 0x9141dd84dd069a)))) (q (q (q (w 0x97426c84d704a6 0x1ec04685ad0a7a 0x11ec145808080b7 0x94c29e805b0a6a) (w 0x2342d6825904ba 0x16b202dc07f00f6 0x13a03ec00100fa 0x1454027407f8a92)) (q (w 0x60c28784fe810b 0x1c061805f0022 0xd9c22f8413010a 0x9141df83bb0106) (w 0x16c2b7832500fe 0x97426c8375009e 0x12a40c6807b011a 0x1a041c00100fa))) (q (q (w 0x403f804f095e 0x3c0d8816e810b 0xe0c0ad815f0356 0x1ec12283030682) (w 0x158c103408780b6 0x130409f80870642 0x44259850f057a 0x30c21d824300be)) (q (w 0x12a41cc808503f2 0x1374268808309b6 0x13c12f849d09b2 0x974000853d04f6) (w 0x1ec02d807d011a 0x27410c82b28023 0x1f412c80010022 0x16c03d804f011a))))) (q (q (q (q (w 0x154403f80068023 0x13c00885170002 0x96429a80808023 0x44046807d00f6) (w 0x13c14585a4809f 0x44000853d0a6a 0x1ec046807d04b2 0xc02027c4f30023)) (q (w 0x4427c405b84d2 0x59408580dc80f7 0x10606c804080fb 0x1f60d7807d0359) (w 0xa9203fc0110919 0x5941f740818022 0x20e08684cd0262 0x2ea013c3e9004d))) (q (q (w 0x4415340858022 0x22600882f2810f 0x99a046c0110409 0x441e0408f8022) (w 0x25e00884908123 0xfc204dc0110851 0x4427d409f8022 0x2a6008826c8143)) (q (w 0x1182055c0110445 0x4402b40b58022 0x2de00883d880af 0x212008c011007d) (w 0x534260403f8a1a 0xbe40538048810b 0xbfc02280b08093 0xb5c1058048808b)))) (q (q (q (w 0xae0aa802a8093 0x1812053c04f08f9 0x12ec2f04025804a 0x16e02d85c08163) (w 0x8ba05cc077013d 0x104c04840bb86a6 0x31603581aa817b 0x35606786090951)) (q (w 0x9ac017802b0601 0x64425480d109a6 0x79c0e080dd0966 0x55c01c85b10b06) (w 0x9ec031402b8002 0x1840f8809b048a 0x13742d583c900a6 0x14d4021832e805f))) (q (q (w 0x16c1db854909ca 0xac26c802f076a 0x160c09b816b0052 0x15ac0f18175031e) (w 0x421d8001037a 0x11402482348057 0x12f406384b30ada 0x12a42c181730056)) (q (w 0x40de81e3031e 0x12f4045856c8057 0x134c06880cd0966 0x78c0c784a90056) (w 0x12f2015c001037a 0x70425980c70182 0x79c0c884a903ca 0xe401580dd02a6)))))) (q (q (q (q (q (w 0xb4023402f8002 0x12f42d5802f0132 0x12a406880c709a6 0x7040c880fd0966) (w 0x3740a981e503ce 0xae00080390056 0xac28b81eb08d9 0x32428b84bc805b)) (q (w 0xac24e802d0966 0x12f421d8000805b 0x12a406780cb0966 0xb6015849d005a) (w 0xb42a881df000d 0x340d7402f8002 0xbc25e80c90966 0xac24e8591003a))) (q (q (w 0x78c07c8001005a 0x12c037402f83ca 0x32c00684bd017e 0x63c06a84a90966) (w 0xac24e81e3005e 0x12a2006c001005a 0x32406784bd095a 0x400681c10966)) (q (w 0x36016802b093a 0x1372015c61103c5 0x54c015402d8b12 0x242015c1e70002) (w 0x9e1e282bd004e 0x12a401381c309b9 0x6c407784d10a2e 0x26404e84b3000e)))) (q (q (q (w 0x14540f1811f00ee 0x11ac01880c10876 0x13041af8059093a 0x222013c5b30002) (w 0xe4290402f84a2 0x27c03b856c8063 0xe40a983c901ba 0x70c2d9800d03ca)) (q (w 0x40138031007a 0x2cc260846b0166 0x12f431080008063 0xcf410740438062) (w 0x15b42d28035012a 0x5b400184bb02ea 0x40e1835f0b22 0x6c11c8210808b))) (q (q (w 0x70c0f2401b86ca 0xf74138801a808f 0x10cc04d8081010e 0x1c2688009012e) (w 0x25404e82b7066e 0x169401a80770132 0xc0ba856d0696 0x2c402380f9003a)) (q (w 0xd7c1e4804509b6 0x171402180270b66 0x40e18031097a 0x6e05e817e8013) (w 0x13042d985c5016d 0xc600484dd078a 0x130401c862108d5 0xd601385210002))))) (q (q (q (q (w 0x4dc0b584e7001d 0xa6414a81e50b22 0x9c0c3808d0522 0xf7426d80350952) (w 0x16cc26a83970136 0x39c00484dd078a 0xc6018800f8982 0x16cc0d5815b0035)) (q (w 0x13741e28027030e 0x40400780010012 0xa6c03a400f8062 0x13b400882910532) (w 0xf1404d83dd00fe 0xeac13e80648023 0x7ec01d808d02be 0x4426a839709b6))) (q (q (w 0x13c209847d02fe 0x61c26085b30122 0x6c400484dd078a 0x1484254861101de) (w 0x9c000800f037e 0xa4417e82988023 0x136c055808d056e 0x4407384d5072e)) (q (w 0x3c0d881bf0a42 0x61c26085b30002 0x2600484dd004e 0x40f585d70079) (w 0x8c4046802c801f 0xbf417f8291053e 0x150c0d380a28023 0xadc008401b8386)))) (q (q (q (w 0xd7c00d84dd02ce 0x1272008c37509ae 0x3400a849b089e 0x14ac1b2401b89a6) (w 0x52c24e8251005e 0x42c2908249026e 0x134c00d84dd099a 0x12cc061803d0022)) (q (w 0x60c0ad805f001e 0x24006800102fe 0x26c1ee807f07b6 0x11f426b80970a4e) (w 0x12ac000400f809e 0x24007818703ce 0x9e0148000801f 0x41e48029001d))) (q (q (w 0x150c0d38574801f 0x1374014c1e303ca 0xd7c0068015005b 0x113c004401585de) (w 0x7840c3808e805f 0x1f2018c00d0292 0xf425e80310172 0x12cc0f5843b0952)) (q (w 0xbc24e8251002a 0x136c1cb84d5001a 0x3c01380010012 0x29c24d4015879a) (w 0xf3400a81c309ba 0x5601384d70002 0x16ec02885af03e1 0xc94054402f844e))))))) (q (q (w 0xf4415b82ff048a 0x13741e2804f08fa 0x135426b81b10386 0x9c00084db072e) (w 0xc600a84d3001e 0x914038820f05fd 0x137400e805702ea 0x6b40d580f9026e)) (q (w 0x1ac0f181e50052 0x9c00a84d30062 0x3c26d8397061a 0x4004835f09ae) (w 0x1f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,186),(1,139104060121269),(4,1425521),(5,623994626214584604382704558251),(6,33),(7,15704399910),(8,63143076440760299871347686409473867832),(11,1139543212648169648),(12,9664323631),(13,7707870303048973601884905566355485),(15,111611974123661),(17,62871780418786778531717254),(18,8634058125577939419307),(19,63),(20,1139542659738067119),(21,1507473),(22,1080967277212721276),(23,8966171585845470650513),(25,139104463233197),(30,10604445719),(31,15975159608603635302422),(32,9298244509318174343337),(35,16980074672),(38,1657386792527913008),(39,27717009470),(42,103366643761299),(44,12550865041),(46,76473487400244890865991861),(51,76171219020333934464827560),(52,34155253821937817462571025),(53,12617932975),(54,76171219020333934464852140),(56,9003105586046356021395),(57,14020102025498287841309),(60,16174686224),(61,4722803382616404246560),(65,9335147005211651203244),(66,16174686254),(72,28992077886),(77,28455206974),(79,4722645723640808816662),(80,4722803380417380991008),(82,13824811025),(84,4612194984016132833342),(86,8117508747569197695121),(88,1089974476467544234),(90,37783101309046415067316241),(91,4722645732437975711782),(93,9335137998013873062076),(98,103366643802282),(105,132506722099345),(116,1058472918575866025),(140,9335151511563211866284),(142,9298240006267967209642),(163,132503701938349),(180,8929070911222122234002),(226,1139513522210095258),(245,11745337497),(253,16913416309),(260,121510196109458),(272,1053962173465280650),(279,1139540462124204220),(292,139100771778736),(298,132505379938511),(299,9298244509318241714379),(306,70729060363004822636822699),(322,1139531116543705242),(332,15033630809),(346,16174669994),(369,4612122917624927993888),(396,13208805619304965660710),(412,990912328102273183),(415,1067482318263410859),(427,12550791341),(430,1085495068646301872),(488,14020088508102268911676),(494,3481969),(521,3547447),(522,129205167063215),(529,130307833077937),(530,1053937981860438171),(550,3481959),(551,12617900177),(565,10604380207),(579,10603847727),(583,1139543762470928564),(586,13873086583585177927736),(589,114854926574891491186794593),(593,1085495068646047889),(605,102816753819818),(614,139100771729578),(629,16980517037),(640,16174768301),(642,1855553423006302264),(647,129205167055014),(655,1139543212648366288),(656,12416549017),(675,103915727568942),(681,120409073901718),(682,132503769120943),(694,102816753819802),(695,933990),(703,14020376746725965987948),(705,1482928),(722,139104597278907),(723,139104597409979),(729,1425471),(734,1441849),(737,1693455173307760744),(741,129206576603275),(746,102816283861146),(748,16175145129),(749,12617875609),(751,139100771664026),(752,1089974476467503274),(763,1099011915446370482),(776,12685107368),(781,12081045679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1142521,get4 s1142521 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1142521 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xdf40d585470261 0xd7c0ca8083023a 0x3c1ab810d024e 0xc3a00ac0010012) (w 0x70c308811d01d2 0x540628357021a 0x241af800f021a 0x143c004400f8002)) (q (w 0x5600780df0002 0xe7401e803f08f1 0x5240f081870a42 0xe3c1e4832501ba) (w 0xd7c00681190702 0xe5c26a84bd03ba 0x40d5810b002a 0x176c01e401d8012))) (q (q (w 0x7426e83c5013e 0x2400681ab0216 0x7625e81dd0002 0x6a40b2861b0259) (w 0x37c0008009003a 0xb200ec077001e 0x7ac25980110036 0x27c23e803d02fa)) (q (w 0x7426d83c9009e 0xd7c00684bd03ba 0x135c00780010012 0x1312007c077002a) (w 0x127409b84dd016a 0x113c0f280290442 0x27426b835f0026 0x30c04a8099000e)))) (q (q (q (w 0x3c0008015004e 0x1ac0d6400f8012 0x260048001001e 0x134054814100d1) (w 0xbc26a849d064a 0x7ec1c484d1072e 0x1cc26982b7057a 0x11f424d83d10756)) (q (w 0x9c04d804f07ba 0x12cc07783c5069a 0x70c0e0861109ba 0x5426b80090362) (w 0x53402340098002 0x3e000800909b2 0x2426c83690261 0xd141b584148023))) (q (q (w 0x53426c4013821a 0x4c1b940158012 0x4341a280150022 0x4600484d90002) (w 0x1412009c0150261 0x160c06e401b809e 0x4c08580150082 0x2426c80010022)) (q (w 0x42c0364011801e 0x415a814d021a 0x44007800909b2 0xc440868012801f) (w 0x2007c001001e 0x148414c40118bc2 0x2b2009c2490066 0xb0426884b30126))))) (q (q (q (q (w 0x55c00984dd0572 0x134c03d80a1056e 0x1364006800104d6 0x3c12285b30012) (w 0x3c26084c50032 0x7619c846a8033 0x2ec11784230025 0xaec26e84b3038e)) (q (w 0x974269825b0572 0x9e04e846a8027 0xa600081c30509 0x7c06d811b0021) (w 0xb0425981c1015e 0xa415884dd050e 0x4c268801d004e 0x403d80a1056e))) (q (q (w 0x3c26085b3001a 0x134c1308255048a 0x2426c801904ba 0x4e01b80788023) (w 0x130400484d9002e 0x61c24a4017801e 0x15fa00cc61103c2 0x6407f81e103f6)) (q (w 0xd2c1b984dd0646 0x11bc009801986e2 0x1364000804f08fa 0x13042d980170012) (w 0x5e00884c5001e 0x1304004801309b1 0x2426c8019001e 0x13c23e846f0022)))) (q (q (q (w 0x400784c50b66 0x3fc13281928033 0xdcc12485210162 0x4c00ec1c30066) (w 0x2426c80010032 0x130426280170022 0x4411f8013801e 0x4400484d904ae)) (q (w 0x8c2ef4017866e 0x7d40fc805d004a 0x70c06e83990482 0x41b9812102aa) (w 0x2426c836d06aa 0x440098337002e 0x1c19f8054802f 0x172c1cc824103f2))) (q (q (w 0x11f40fd83ab0362 0x135c28f804f09ba 0x3c2d98001002e 0x13641b6834b0026) (w 0x6a003c0110012 0xc8c00785b303f6 0xcc430881e1030e 0x400484d9000e)) (q (w 0x5c1a9801c802f 0x2426c800106e2 0x78a00bc011001e 0x66027846f0b86) (w 0x641c085a703f5 0x4308801706d2 0xcc4191800f0b66 0x5e00484d9000e)))))) (q (q (q (q (q (w 0x4c04d844d0631 0x135407380070646 0x16cc2608011002e 0xd4c2124007801e) (w 0x78c00184bb0ada 0x13740e18033001e 0x2426c80010786 0x840b44003800e)) (q (w 0x55408881e1000a 0x123c06e85e106a6 0x137401981c30006 0x400780070786) (w 0x2001c00909b2 0x2426c8155008e 0x13ac26c400581ba 0x1c410440078012))) (q (q (w 0x841a981110bee 0x13340e285a70b4a 0x1c0028165071e 0xc00484d90386) (w 0x176430840058002 0x1e000800909b2 0x3fc086839700cd 0x5342aa81470262)) (q (w 0xc00484d90b66 0x3e00380050002 0x2da008c00703c9 0x6ac080856f01ce) (w 0x544009c0dd02ca 0x13741e1800306ea 0x400484d9000a 0x3ec09b800f000e)))) (q (q (q (w 0x136400880850022 0x184400940078012 0xc1ba815502a2 0x136400284dd0786) (w 0x16cc09b80010012 0x5fa007c0150982 0xf0c04884130b7a 0x76c007800509ba)) (q (w 0x242008c15b01ce 0x76c00284dd0786 0x560c380588027 0x134200bc5010a41) (w 0x121c14c82e30aa6 0x60c02f802b002e 0x3406984c5002a 0x1426e800909b2))) (q (q (w 0xbbc07381db000e 0x9c2ea40158002 0xae416084d10966 0x541b9824500f6) (w 0xf0c00680130826 0x2426c800509ba 0x76c00780070002 0x4e1ae80a4801b)) (q (w 0x4400684a309a5 0x2426c8007001e 0x54009849c802b 0x1364008800d09a6) (w 0x15bc00780070012 0x4c2001c00306ea 0x1400384150016 0x1304007800909b2))))) (w 0x10006 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h7 h43 h55 h59 h60 h61 h80 h91 h95 h96 h107 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u27 := (R (R (R Z4039 u43 43) u91 91) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have good : Claims4 f s1142521 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1827 98),Z3539,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z632,(R u98 Z2145 98),Z3875,Z632⟩,⟨Z1023,(R (R (R Z2486 u80 80) u111 111) u128 128),Z1023,Z1023⟩,⟨(R (R u27 Z1364 27) u59 59),Z2965,(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1903 u97 97),Z3603,(R u65 Z237 65)⟩,⟨Z669,(R (R Z2273 u107 107) u124 124),Z3914,Z669⟩,⟨(R u82 Z1115 82),(R Z2643 u119 119),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1470 u61 61),(R u60 (R Z3096 u59 59) 60),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u7 Z320 7),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3765,(R u7 Z320 7)⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),Z2345,(R (R Z4023 u43 43) u107 107),(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111)⟩,⟨Z1198,Z2745,Z1198,Z1198⟩,⟨(R u96 Z1529 96),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R u27 Z515 27),Z2047,Z3833,(R u27 Z515 27)⟩,⟨(R u27 Z922 27),Z2380,Z4137,(R u27 Z922 27)⟩,⟨(R u27 Z1247 27),(R Z2880 u55 55),(R u27 Z1247 27),(R u27 Z1247 27)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3339,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1839 98),Z3572,Z88⟩,⟨Z646,(R u98 Z2154 98),Z3881,Z646⟩,⟨(R Z1046 u17 17),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u60 (R u27 Z1398 27) 60),(R u60 Z2978 60),(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩⟩,⟨⟨Z261,(R u98 Z1936 98),Z3639,Z261⟩,⟨(R Z718 u80 80),Z2309,(R (R Z3929 u43 43) u107 107),(R Z718 u80 80)⟩,⟨(R u7 Z1141 7),(R u60 Z2656 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1490,(R Z3198 u61 61),Z1490,Z1490⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z2020,Z3784,(R (R Z401 u71 71) u80 80)⟩,⟨Z779,Z2358,Z4108,Z779⟩,⟨(R u96 Z1213 96),(R (R Z2752 u119 119) u125 125),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 Z1538 96),(R u63 (R u60 Z3269 60) 63),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R Z534 u43 43),Z2055,Z3848,(R Z534 u43 43)⟩,⟨Z950,(R u63 Z2396 63),Z950,Z950⟩,⟨(R (R Z1285 u81 81) u91 91),Z2898,(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3458,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1875 u33 33),Z3578,(R u65 Z128 65)⟩,⟨Z652,Z2223,Z3885,Z652⟩,⟨(R Z1072 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u96 Z1437 96),Z3010,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u7 Z306 7),(R u98 Z1943 98),Z3735,(R u7 Z306 7)⟩,⟨(R Z723 u80 80),(R (R Z2325 u111 111) u125 125),Z3939,(R Z723 u80 80)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2680,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1500,Z3223,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z443 65),Z2031,Z3803,(R u65 Z443 65)⟩,⟨Z790,Z2367,(R (R Z4114 u43 43) u107 107),Z790⟩,⟨(R u96 Z1223 96),Z2768,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u96 Z1542 96),Z3318,(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z565,Z2083,Z3859,Z565⟩,⟨(R u18 Z983 18),Z2458,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1325 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3467,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z1892,Z3593,(R u7 (R u1 Z206 1) 7)⟩,⟨Z658,(R u60 Z2242 60),Z3897,Z658⟩,⟨(R u82 Z1107 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1453,(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124),Z1453,Z1453⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1962 7),Z3760,(R u7 Z314 7)⟩,⟨(R u7 Z742 7),Z2332,Z3963,(R u7 Z742 7)⟩,⟨Z1185,(R (R Z2721 u55 55) u61 61),Z1185,Z1185⟩,⟨Z1510,(R (R Z3227 u125 125) u128 128),Z1510,Z1510⟩⟩,⟨⟨Z460,Z2042,Z3828,Z460⟩,⟨(R u82 Z906 82),Z2371,(R (R Z4120 u43 43) u107 107),(R u82 Z906 82)⟩,⟨Z1231,(R Z2802 u114 114),Z1231,Z1231⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3331,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩,⟨⟨Z621,(R (R Z2114 u97 97) u107 107),Z3864,Z621⟩,⟨(R u82 Z1007 82),Z2472,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1791,Z3496,Z1791,Z1791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1828 98),Z3540,(R u65 Z24 65)⟩,⟨Z634,(R u98 Z2148 98),Z3876,Z634⟩,⟨Z1025,Z2488,Z1025,Z1025⟩,⟨(R (R u27 Z1366 27) u59 59),(R u60 Z2966 60),(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1906 34),Z3613,(R u65 Z238 65)⟩,⟨Z694,Z2277,Z3918,Z694⟩,⟨(R u82 Z1120 82),Z2647,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1471 u61 61),Z3177,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z379,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3771,Z379⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z2348,(R (R Z4054 u43 43) u107 107),(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111)⟩,⟨(R Z1208 u32 32),(R (R Z2747 u119 119) u125 125),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u96 Z1530 96),(R u63 (R u60 Z3265 60) 63),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R u27 Z518 27),Z2051,Z3835,(R u27 Z518 27)⟩,⟨(R u27 Z926 27),(R u63 Z2385 63),Z4140,(R u27 Z926 27)⟩,⟨(R u27 Z1248 27),(R Z2881 u55 55),(R u27 Z1248 27),(R u27 Z1248 27)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3341,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u98 Z1840 98),Z3574,(R u7 (R u1 Z99 1) 7)⟩,⟨Z647,(R u98 Z2157 98),Z3882,Z647⟩,⟨Z1051,Z2525,Z1051,Z1051⟩,⟨(R u60 (R u27 Z1403 27) 60),(R Z2990 u50 50),(R u60 (R u27 Z1403 27) 60),(R u60 (R u27 Z1403 27) 60)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1937 98),Z3641,(R Z296 u66 66)⟩,⟨(R Z720 u80 80),Z2311,Z3930,(R Z720 u80 80)⟩,⟨(R Z1151 u55 55),(R u60 Z2664 60),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3199 u61 61),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z2021,Z3787,(R (R Z404 u71 71) u80 80)⟩,⟨Z782,Z2359,Z4110,Z782⟩,⟨(R u96 Z1216 96),Z2753,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1539 96),(R u63 (R u60 Z3270 60) 63),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z539,Z2057,Z3849,Z539⟩,⟨Z962,(R u63 Z2398 63),Z962,Z962⟩,⟨Z1288,Z2901,Z1288,Z1288⟩,⟨(R u98 Z1735 98),Z3460,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1880,Z3579,(R u65 Z129 65)⟩,⟨Z654,(R u60 Z2235 60),Z3886,Z654⟩,⟨(R Z1074 u81 81),Z2594,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z3013 u114 114) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩⟩,⟨⟨(R u7 Z308 7),(R u98 Z1948 98),Z3739,(R u7 Z308 7)⟩,⟨Z724,(R (R Z2326 u111 111) u125 125),(R (R Z3950 u43 43) u107 107),Z724⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2697 u114 114) u124 124),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1507,(R (R Z3224 u125 125) u128 128),Z1507,Z1507⟩⟩,⟨⟨(R u65 Z447 65),Z2039,Z3823,(R u65 Z447 65)⟩,⟨Z792,Z2368,(R (R Z4115 u43 43) u107 107),Z792⟩,⟨(R u96 Z1225 96),Z2781,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1545,Z3325,Z1545,Z1545⟩⟩,⟨⟨(R Z612 u80 80),Z2096,Z3860,(R Z612 u80 80)⟩,⟨(R u82 Z997 82),Z2459,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1328 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1746,Z3488,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z1893,Z3594,(R u7 (R u1 Z207 1) 7)⟩,⟨Z659,(R u60 Z2243 60),Z3906,Z659⟩,⟨(R u82 Z1108 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1455,(R u60 (R Z3092 u59 59) 60),Z1455,Z1455⟩⟩,⟨⟨(R u7 Z316 7),Z1985,Z3762,(R u7 Z316 7)⟩,⟨Z747,Z2333,Z3969,Z747⟩,⟨Z1186,(R (R Z2724 u55 55) u61 61),Z1186,Z1186⟩,⟨(R Z1526 u32 32),(R u63 Z3235 63),(R Z1526 u32 32),(R Z1526 u32 32)⟩⟩,⟨⟨Z471,Z2043,Z3829,Z471⟩,⟨(R u82 Z910 82),Z2374,(R (R Z4121 u43 43) u107 107),(R u82 Z910 82)⟩,⟨Z1235,(R Z2804 u114 114),Z1235,Z1235⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3333,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩⟩,⟨⟨Z624,Z2117,Z3866,Z624⟩,⟨(R u82 Z1009 82),(R (R Z2482 u111 111) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1334 82),(R u123 Z2952 123),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R Z1796 u97 97) u107 107),Z3525,(R (R Z1796 u97 97) u107 107),(R (R Z1796 u97 97) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1836 98),Z3543,(R u65 Z28 65)⟩,⟨Z637,(R u98 Z2151 98),Z3879,Z637⟩,⟨Z1037,Z2499,Z1037,Z1037⟩,⟨(R (R u27 Z1367 27) u59 59),(R u60 Z2969 60),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1912 34),Z3620,(R u65 Z239 65)⟩,⟨Z695,(R Z2299 u61 61),Z3919,Z695⟩,⟨(R u82 Z1121 82),(R u60 Z2652 60),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z1473 u61 61),Z3196,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨Z395,Z2011,Z3773,Z395⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2356,(R (R Z4103 u43 43) u107 107),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u96 Z1210 96),(R (R Z2748 u119 119) u125 125),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1533,(R u63 Z3266 63),Z1533,Z1533⟩⟩,⟨⟨(R u27 Z524 27),Z2052,Z3837,(R u27 Z524 27)⟩,⟨(R u27 Z934 27),(R u63 Z2390 63),(R u27 Z934 27),(R u27 Z934 27)⟩,⟨Z1268,(R Z2883 u55 55),Z1268,Z1268⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3399,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1852,Z3575,(R u7 (R u1 Z101 1) 7)⟩,⟨Z648,(R u98 Z2158 98),Z3883,Z648⟩,⟨Z1064,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1064,Z1064⟩,⟨(R u60 (R u27 Z1404 27) 60),Z2997,(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1938 98),Z3670,(R Z298 u66 66)⟩,⟨(R Z721 u80 80),Z2320,Z3935,(R Z721 u80 80)⟩,⟨(R (R Z1176 u71 71) u95 95),(R u60 Z2665 60),(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3200 u61 61),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z417 1),Z2027,Z3789,(R u1 Z417 1)⟩,⟨Z784,Z2361,Z4111,Z784⟩,⟨(R u96 Z1217 96),Z2755,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u96 Z1540 96),(R u63 Z3272 63),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z543,Z2060,Z3854,Z543⟩,⟨(R (R Z967 u81 81) u91 91),(R u63 Z2402 63),(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R u82 Z1316 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1736 98),Z3463,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1881,Z3589,(R u65 Z130 65)⟩,⟨Z656,(R u60 Z2239 60),Z3895,Z656⟩,⟨(R u18 Z1087 18),Z2598,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1447,(R (R Z3015 u114 114) u124 124),Z1447,Z1447⟩⟩,⟨⟨(R u7 Z309 7),(R u98 Z1949 98),Z3756,(R u7 Z309 7)⟩,⟨(R u7 Z735 7),(R (R Z2328 u111 111) u125 125),Z3952,(R u7 Z735 7)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2699 u114 114) u124 124),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1508,(R (R Z3225 u125 125) u128 128),Z1508,Z1508⟩⟩,⟨⟨(R u65 Z449 65),Z2040,Z3826,(R u65 Z449 65)⟩,⟨Z795,Z2369,(R (R Z4118 u43 43) u107 107),Z795⟩,⟨(R u96 Z1226 96),Z2793,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1546,Z3327,Z1546,Z1546⟩⟩,⟨⟨Z615,Z2109,Z3861,Z615⟩,⟨(R u82 Z998 82),Z2460,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),Z2912,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1778,Z3491,Z1778,Z1778⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z1894,Z3595,(R u65 Z225 65)⟩,⟨Z660,Z2262,(R (R Z3907 u43 43) u107 107),Z660⟩,⟨(R u82 Z1109 82),(R u123 Z2634 123),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1464,(R u60 (R Z3093 u59 59) 60),Z1464,Z1464⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z2005 u111 111) u119 119),Z3763,(R u7 Z317 7)⟩,⟨(R (R (R Z771 u71 71) u80 80) u95 95),Z2339,(R (R Z3970 u43 43) u107 107),(R (R (R Z771 u71 71) u80 80) u95 95)⟩,⟨Z1189,Z2733,Z1189,Z1189⟩,⟨(R u96 Z1527 96),(R u63 Z3236 63),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z491,Z2045,Z3831,Z491⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2375,(R (R Z4123 u43 43) u107 107),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u27 Z1236 27),(R Z2805 u114 114),(R u27 Z1236 27),(R u27 Z1236 27)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z3335,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩⟩,⟨⟨Z628,(R u34 Z2128 34),Z3873,Z628⟩,⟨(R u82 Z1010 82),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u27 Z1349 27),(R u123 Z2953 123),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u34 Z1813 34),Z3536,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1837 98),Z3547,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z645,(R u98 Z2152 98),Z3880,Z645⟩,⟨Z1038,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1038,Z1038⟩,⟨Z1394,(R u60 Z2977 60),Z1394,Z1394⟩⟩,⟨⟨Z249,(R u98 Z1932 98),Z3632,Z249⟩,⟨Z706,(R Z2300 u61 61),Z3928,Z706⟩,⟨Z1129,(R u60 Z2655 60),Z1129,Z1129⟩,⟨Z1481,Z3197,Z1481,Z1481⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z2019,Z3774,(R (R Z400 u71 71) u80 80)⟩,⟨Z778,Z2357,Z4105,Z778⟩,⟨Z1212,(R (R Z2750 u119 119) u125 125),Z1212,Z1212⟩,⟨Z1536,(R u63 Z3267 63),Z1536,Z1536⟩⟩,⟨⟨(R u27 Z529 27),Z2054,Z3847,(R u27 Z529 27)⟩,⟨(R u27 Z935 27),(R u63 Z2392 63),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1280,(R Z2884 u55 55),Z1280,Z1280⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3422,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1866,Z3577,(R u65 Z117 65)⟩,⟨Z650,(R u98 Z2160 98),Z3884,Z650⟩,⟨Z1065,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1065,Z1065⟩,⟨(R u96 Z1432 96),Z2998,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R u7 Z303 7),(R u98 Z1942 98),Z3733,(R u7 Z303 7)⟩,⟨Z722,(R (R Z2323 u111 111) u125 125),Z3936,Z722⟩,⟨(R (R Z1177 u95 95) u119 119),Z2679,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3201 u61 61),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z424 1),Z2030,Z3801,(R u1 Z424 1)⟩,⟨Z788,Z2363,Z4113,Z788⟩,⟨(R u96 Z1222 96),Z2767,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1541 96),Z3317,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z2064,Z3858,(R (R Z562 u91 91) u107 107)⟩,⟨Z970,Z2435,Z970,Z970⟩,⟨(R u82 Z1319 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1739 98),Z3465,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨Z141,Z1886,Z3591,Z141⟩,⟨Z657,(R u60 Z2240 60),Z3896,Z657⟩,⟨(R u82 Z1103 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1452,(R u127 (R u123 Z3055 123) 127),Z1452,Z1452⟩⟩,⟨⟨(R u7 Z310 7),(R u98 Z1950 98),Z3758,(R u7 Z310 7)⟩,⟨(R u7 Z739 7),Z2329,Z3957,(R u7 Z739 7)⟩,⟨Z1182,Z2700,Z1182,Z1182⟩,⟨Z1509,(R (R Z3226 u125 125) u128 128),Z1509,Z1509⟩⟩,⟨⟨(R u65 Z450 65),Z2041,Z3827,(R u65 Z450 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2370,(R (R Z4119 u43 43) u107 107),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1228 96),Z2794,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1551,Z3328,Z1551,Z1551⟩⟩,⟨⟨Z618,(R (R Z2112 u97 97) u107 107),Z3862,Z618⟩,⟨(R u82 Z1000 82),Z2461,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1779,Z3495,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z1901 u97 97),Z3596,(R u65 Z227 65)⟩,⟨Z663,Z2267,Z3909,Z663⟩,⟨(R u82 Z1113 82),(R u123 Z2640 123),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1469 u61 61),(R u60 (R Z3094 u59 59) 60),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u7 Z319 7),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3764,(R u7 Z319 7)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2343,Z4018,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1192,Z2736,Z1192,Z1192⟩,⟨(R u96 Z1528 96),(R u63 Z3246 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z512,Z2046,Z3832,Z512⟩,⟨Z917,Z2377,Z4124,Z917⟩,⟨(R u27 Z1239 27),Z2859,(R u27 Z1239 27),(R u27 Z1239 27)⟩,⟨(R u96 Z1643 96),Z3337,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨Z630,(R u34 Z2131 34),Z3874,Z630⟩,⟨(R u82 Z1011 82),(R (R (R Z2485 u80 80) u111 111) u128 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z2963 u125 125),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R u98 Z1826 98),Z3538,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
