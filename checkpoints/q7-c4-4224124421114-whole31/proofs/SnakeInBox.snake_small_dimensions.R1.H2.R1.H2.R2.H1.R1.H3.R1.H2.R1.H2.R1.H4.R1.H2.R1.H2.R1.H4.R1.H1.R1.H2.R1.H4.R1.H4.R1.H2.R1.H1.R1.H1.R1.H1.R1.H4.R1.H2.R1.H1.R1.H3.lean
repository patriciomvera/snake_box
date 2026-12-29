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
private def s2401082 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3539327) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 99135754527527676485877768) (lf 1049465172316979368)) (node (node (lf 2080514055) (lf 128653464518686) (lf 2080514055) (lf 2080514055)) (lf 1417261) (lf 62128917192783) (lf 13724904574675183108148)) (node (node (lf 30238650343447) (lf 14631329882) (lf 30238650343447) (lf 30238650343447)) (lf 1089973376486105250) (lf 1540282755513368598) (lf 3359007)) (node (lf 120407194820755) (lf 12685107357) (lf 6510338127) (lf 3473751))) (node (node (node (lf 319495) (lf 128652524994576) (lf 319495) (lf 319495)) (lf 56628003266567) (lf 58829979607051) (lf 1941613)) (node (node (lf 1140957193) (lf 15033720928) (lf 1140957193) (lf 1140957193)) (lf 15906218125) (lf 123709085556881) (lf 16443482301)) (node (node (lf 83573018345606) (lf 15369617486) (lf 83573018345606) (lf 83573018345606)) (lf 12416622741) (lf 123709622395033) (lf 3309867)) (node (lf 51131384569877) (lf 12617973936) (lf 123709823844560) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 128653061865496) (lf 92918464454791) (lf 92918464454791)) (lf 7046897705) (lf 7315497035) (lf 62129722695729)) (node (node (lf 1812127763) (lf 11677769774) (lf 1812127763) (lf 1812127763)) (lf 62125695688721) (lf 6107586579) (lf 3187075)) (node (node (lf 828746454143238280) (lf 131956428636256) (lf 828746454143238280) (lf 828746454143238280)) (lf 1515577) (lf 120960977617098) (lf 3473723)) (node (lf 1302559) (lf 1646787) (lf 893029) (lf 3457387))) (node (node (node (lf 11476770955) (lf 128653330300956) (lf 11476770955) (lf 11476770955)) (lf 58827831861259) (lf 44535523139655) (lf 64329148424243)) (node (node (lf 7748434236364146507923) (lf 16107044918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686353) (lf 7852433429) (lf 3244303)) (node (lf 32437673615371) (lf 103916399648923) (lf 123709890977949) (lf 3424585)) (node (lf 53328528793625) (lf 6912794631) (lf 15504007367) (lf 3342709)))) (node (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (lf 1417385) (lf 13490512009) (lf 1630362445917470794)) (node (node (lf 5301854225) (lf 11678277678) (lf 5301854225) (lf 5301854225)) (lf 4094042157) (lf 62128917192777) (lf 1103514964915290292)) (node (node (lf 3691192343) (lf 1876163) (lf 3691192343) (lf 3691192343)) (lf 3825639475) (lf 729173) (lf 3522847)) (node (lf 120409073868947) (lf 1548461) (lf 6376087583) (lf 3391835))) (node (node (node (lf 10134560903) (lf 86871619387416) (lf 10134560903) (lf 10134560903)) (lf 96218610196615) (lf 129206509478091) (lf 13429720636300764741676)) (node (node (lf 82209907429036952849055752) (lf 15704342563) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11142112670088899674150) (lf 132505178546321) (lf 16376365244)) (node (node (lf 48932092911641) (lf 133054732320846) (lf 48932092911641) (lf 48932092911641)) (lf 16443154581) (lf 51133398278219) (lf 3522863)) (node (lf 85837127663781805736280076) (lf 12617973936) (lf 123709823844560) (lf 3342691))) (node (node (node (lf 110511187435657) (lf 10469269532) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 100344827939109294114947084) (lf 13577380161131920359472)) (node (node (lf 5570256915) (lf 131953073193006) (lf 5570256915) (lf 5570256915)) (lf 11879702697) (lf 133605361361107) (lf 3293443)) (node (node (lf 972878684850651272) (lf 15704342629) (lf 972878684850651272) (lf 972878684850651272)) (lf 3825541145) (lf 1810525) (lf 3309885)) (node (lf 2080595991) (lf 1745097) (lf 1941733) (lf 3285391))) (node (node (node (lf 13624500363) (lf 10940039198) (lf 13624500363) (lf 13624500363)) (lf 96218878664843) (lf 12322848423588720623686) (lf 1666395090623021106)) (node (node (lf 46731190542357) (lf 113262180548666) (lf 46731190542357) (lf 46731190542357)) (lf 63225878454323) (lf 14295916693) (lf 3227925)) (node (lf 50031738707979) (lf 103366643826842) (lf 121510733389981) (lf 3359055)) (node (lf 53328528777233) (lf 127007083520135) (lf 1908841) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 9664225296) (lf 1335443) (lf 1335443)) (lf 1876141) (lf 15638143177) (lf 130307900334283)) (node (node (lf 5301985291) (lf 12483584058) (lf 5301985291) (lf 5301985291)) (lf 12684992683) (lf 114912858316945) (lf 7852466233)) (node (node (lf 30238650327047) (lf 15705071722) (lf 30238650327047) (lf 30238650327047)) (lf 7852204085) (lf 729161) (lf 3227941)) (node (lf 8043618172539944263826) (lf 4228341815) (lf 1843297) (lf 3539291))) (node (node (node (lf 13355901063) (lf 102264782405656) (lf 13355901063) (lf 13355901063)) (lf 783718705347707014) (lf 129206509461643) (lf 132507057873069)) (node (node (lf 96766755176584) (lf 16241680498) (lf 96766755176584) (lf 96766755176584)) (lf 11812593834) (lf 8855446076609772716176) (lf 1056863)) (node (node (lf 84628054252200188107210760) (lf 126458467762266) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638441930775) (lf 12765570287955625001034) (lf 3408183)) (node (lf 121506572230797) (lf 811075) (lf 106994141352965631956762658) (lf 3457383))) (node (node (node (lf 900812294652502150) (lf 102265050841116) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 13758980237) (lf 132506789224625)) (node (node (lf 12013707411) (lf 1597494) (lf 12013707411) (lf 12013707411)) (lf 16174686383) (lf 1089987672217763986) (lf 3449251)) (node (node (lf 50029859676187) (lf 16241279077) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 51133398294557) (lf 3195205)) (node (lf 10671571094) (lf 1876181) (lf 1612345848116297798) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 10603749406) (lf 24740957921293) (lf 24740957921293)) (lf 129205167055019) (lf 13960339658) (lf 134706483716307)) (node (node (lf 117108257235091) (lf 15369453626) (lf 117108257235091) (lf 117108257235091)) (lf 63225610002451) (lf 16443482325) (lf 3424537)) (node (lf 102815008792731) (lf 33539064504349) (lf 15101305037) (lf 3490127)) (node (lf 319523) (lf 1646665) (lf 7047274569) (lf 3219847)))) (node (node (node (node (lf 73735) (lf 123154966773776) (lf 73735) (lf 73735)) (lf 30239724216359) (lf 50033081294923) (lf 129758144512202)) (node (node (lf 5301985311) (lf 13825761358) (lf 5301985311) (lf 5301985311)) (lf 11879686285) (lf 132506252353743) (lf 1693423836420833336)) (node (node (lf 87421443301523) (lf 16241942642) (lf 87421443301523) (lf 87421443301523)) (lf 12685058227) (lf 6510288969) (lf 3211559)) (node (lf 1286173) (lf 4228309023) (lf 106390194929471084095537184) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 3825541159) (lf 8634058123378647646346) (lf 16175177901)) (node (node (lf 114361021636744) (lf 13087653934) (lf 114361021636744) (lf 114361021636744)) (lf 26941189365777) (lf 5704933395) (lf 1056881)) (node (node (lf 119307280507017) (lf 15033213024) (lf 119307280507017) (lf 119307280507017)) (lf 11437260579666835947558) (lf 121510733439179) (lf 3522871)) (node (lf 990878240020267148) (lf 1859779) (lf 8929260084949279064226) (lf 3342697))) (node (node (node (lf 2885902347) (lf 123155772080156) (lf 2885902347) (lf 2885902347)) (lf 32438747504683) (lf 15906611405) (lf 132506722107568)) (node (node (lf 14161207443) (lf 827446) (lf 14161207443) (lf 14161207443)) (lf 132503030833297) (lf 7852433491) (lf 3383707)) (node (node (lf 50029725442059) (lf 133056342933606) (lf 50029725442059) (lf 50029725442059)) (lf 11584834534455804051482) (lf 12839352759550854397980) (lf 3342661)) (node (lf 18144022470681) (lf 6912811079) (lf 15638257891) (lf 3424627))) (node (node (node (lf 918828891648401546) (lf 123155906297886) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913991695816810658) (lf 53331750412365) (lf 1099011914909499570)) (node (node (lf 117110136348821) (lf 133053390143546) (lf 117110136348821) (lf 117110136348821)) (lf 102816485367955) (lf 5973270551) (lf 3244315)) (node (lf 102814874558603) (lf 12685107373) (lf 14832738461) (lf 3342675)) (node (lf 1368227) (lf 5973352521) (lf 108807456308923179341512744) (lf 3408255))))) (node (node (node (node (node (lf 1138823) (lf 83572547584016) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 14027399367) (lf 1080992018976014504)) (node (node (lf 3154255879) (lf 131951999451166) (lf 3154255879) (lf 3154255879)) (lf 3288703019) (lf 53331750412305) (lf 16443662549)) (node (node (lf 2080579607) (lf 15033172035) (lf 2080579607) (lf 2080579607)) (lf 1089970077883973778) (lf 1540282755110715414) (lf 3408159)) (node (lf 102815008776331) (lf 12685058205) (lf 6510338079) (lf 3490135))) (node (node (node (lf 581639) (lf 131951059927056) (lf 581639) (lf 581639)) (lf 56628540137479) (lf 99739700883462732043010058) (lf 62129722712141)) (node (node (lf 3288604689) (lf 1876131) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 132505178579089) (lf 15906611389)) (node (node (lf 86871620378758) (lf 126457662455886) (lf 86871620378758) (lf 86871620378758)) (lf 16443187381) (lf 123159866671304) (lf 3408175)) (node (lf 85835946946058649289785356) (lf 1540280) (lf 15101296856) (lf 3539297))) (node (node (node (lf 110510650499207) (lf 131951596797976) (lf 110510650499207) (lf 110510650499207)) (lf 11879653543) (lf 6241787981) (lf 13577380161132188991568)) (node (node (lf 3422740499) (lf 15369355310) (lf 3422740499) (lf 3422740499)) (lf 11879702701) (lf 7718199315) (lf 3195139)) (node (node (lf 972861642219094152) (lf 133055940280416) (lf 972861642219094152) (lf 972861642219094152)) (lf 3825655861) (lf 120960977617050) (lf 3506491)) (node (lf 18144022454295) (lf 1679555) (lf 958565) (lf 3178861))) (node (node (node (lf 13624254603) (lf 131951865233436) (lf 13624254603) (lf 13624254603)) (lf 90067113590792198824411146) (lf 5436465227) (lf 1666395641519816786)) (node (node (lf 1220629) (lf 16241279030) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 14564368595) (lf 3457297)) (node (lf 50029859659787) (lf 103916399583387) (lf 14832853205) (lf 3244363)) (node (lf 53328528793617) (lf 98531217785703672605851654) (lf 15504007335) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 95667175669776) (lf 1204363) (lf 1204363)) (lf 1482921) (lf 14564335817) (lf 1630362445917470762)) (node (node (lf 5301985297) (lf 442403) (lf 5301985297) (lf 5301985297)) (lf 7315267629) (lf 62128917192721) (lf 1990887)) (node (node (lf 30238650327059) (lf 15435874371) (lf 30238650327059) (lf 30238650327059)) (lf 4094074931) (lf 6510288969) (lf 3244321)) (node (lf 120409073868939) (lf 1548445) (lf 778319) (lf 3440987))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 129207314784459) (lf 13429734148748914294828)) (node (node (lf 97316510998665) (lf 15704809578) (lf 97316510998665) (lf 97316510998665)) (lf 97318524510375) (lf 132506252353681) (lf 15839494332)) (node (node (lf 84628054144109948558278664) (lf 123159932829786) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 9002857885867424759956) (lf 51133398278171) (lf 3162419)) (node (lf 103914386186389) (lf 581699) (lf 1859683) (lf 3359079))) (node (node (node (lf 110512261177481) (lf 10940022812) (lf 110512261177481) (lf 110512261177481)) (lf 12416589993) (lf 14027432139) (lf 132507057856721)) (node (node (lf 5570453523) (lf 133052584837166) (lf 5570453523) (lf 5570453523)) (lf 97318524493969) (lf 120410819158163) (lf 3326211)) (node (node (lf 1269787) (lf 15705350250) (lf 1269787) (lf 1269787)) (lf 12416622745) (lf 53332555817045) (lf 3350935)) (node (lf 86441664369572614550798358) (lf 1876169) (lf 2007269) (lf 3375473))) (node (node (node (lf 909820593553113227) (lf 95668115193886) (lf 909820593553113227) (lf 909820593553113227)) (lf 129204361732267) (lf 114912858300615) (lf 16443662563)) (node (node (lf 10182981059645284720658) (lf 119859250413626) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 63225475784723) (lf 14832836821) (lf 3277077)) (node (lf 85232590957988797898440714) (lf 103366643761306) (lf 14832853149) (lf 3408207)) (node (lf 53328528744465) (lf 127007486173319) (lf 7584161895) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (lf 1876149) (lf 14564270217) (lf 130307900334251)) (node (node (lf 3154370567) (lf 1597475) (lf 3154370567) (lf 3154370567)) (lf 11611234445) (lf 123709085573321) (lf 8657903705)) (node (node (lf 2080563207) (lf 16107044931) (lf 2080563207) (lf 2080563207)) (lf 4094074901) (lf 729113) (lf 3260709)) (node (lf 8043618172539944263818) (lf 4228341807) (lf 53332555800657) (lf 3244381))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (lf 1035920284480454790) (lf 129207314768011) (lf 15906726093)) (node (node (lf 114358941221000) (lf 11677384750) (lf 114358941221000) (lf 114358941221000)) (lf 11812593830) (lf 1728595) (lf 1056831)) (node (node (lf 84122774184073) (lf 128657491050586) (lf 84122774184073) (lf 84122774184073)) (lf 31339772698647) (lf 12765570287955625000986) (lf 3424567)) (node (lf 103914386137229) (lf 1630403) (lf 106994141370980030466244642) (lf 3506535))) (node (node (node (lf 221195) (lf 13087506460) (lf 221195) (lf 221195)) (lf 15637881001) (lf 14832771277) (lf 132506990739664)) (node (node (lf 14161191059) (lf 13825065014) (lf 14161191059) (lf 14161191059)) (lf 132503030849681) (lf 1744981) (lf 3482023)) (node (node (lf 32437539397651) (lf 16242221170) (lf 32437539397651) (lf 32437539397651)) (lf 33539064487963) (lf 51133398229021) (lf 3227973)) (node (lf 1302682) (lf 1026937276964864194) (lf 1612345848116297766) (lf 3506545))) (node (node (node (lf 42333143965709) (lf 13087522846) (lf 42333143965709) (lf 42333143965709)) (lf 129204361715851) (lf 13960339654) (lf 16309313747)) (node (node (lf 99516339626131) (lf 126456320278586) (lf 99516339626131) (lf 99516339626131)) (lf 63225878437907) (lf 14832803989) (lf 3473689)) (node (lf 120407194837147) (lf 33539064438813) (lf 123709890863261) (lf 3539279)) (node (lf 352291) (lf 5436416071) (lf 7047274537) (lf 3416479)))) (node (node (node (node (lf 2617319431) (lf 9664503824) (lf 2617319431) (lf 2617319431)) (lf 56628003282983) (lf 58829979623499) (lf 129758144512170)) (node (node (lf 9961593097067841011718) (lf 14630469667) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 15906250925) (lf 123709085573265) (lf 1693423835615526968)) (node (node (lf 87421443301511) (lf 119860592590926) (lf 87421443301511) (lf 87421443301511)) (lf 12148170901) (lf 53332287234073) (lf 3260711)) (node (lf 33537319477275) (lf 4228243487) (lf 106390194929471084095471648) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 10201374744) (lf 40133852274697) (lf 40133852274697)) (lf 2751782921) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 936845489248239752) (lf 113261375242286) (lf 936845489248239752) (lf 936845489248239752)) (lf 62125695688749) (lf 63228026200147) (lf 1056865)) (node (node (lf 119309428007063) (lf 15369764960) (lf 119309428007063) (lf 119309428007063)) (lf 11437260579666835947542) (lf 121510733439131) (lf 3359035)) (node (lf 990895282651873428) (lf 630857) (lf 8929278099347788546210) (lf 3359083))) (node (node (node (lf 5033385995) (lf 10469810204) (lf 5033385995) (lf 5033385995)) (lf 58827831877675) (lf 14832738445) (lf 1085497268139327664)) (node (node (lf 12013756563) (lf 1876022) (lf 12013756563) (lf 12013756563)) (lf 11879653521) (lf 5704933397) (lf 3211529)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455803985946) (lf 123709890978005) (lf 3162439)) (node (lf 18144022470673) (lf 6912860231) (lf 15638257863) (lf 3178869))) (node (node (node (lf 918828892453707914) (lf 10604027934) (lf 918828892453707914) (lf 918828892453707914)) (lf 8633859947400709554314) (lf 62127843434573) (lf 2007157)) (node (node (lf 954862087519248530) (lf 13825065027) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213615283) (lf 5570617367) (lf 3391773)) (node (lf 120407060603019) (lf 12685107357) (lf 8265136760400524181660) (lf 3359063)) (node (lf 1400995) (lf 7047094345) (lf 132506789404873) (lf 3441023))))) (node (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 14564270279) (lf 1925227)) (node (node (lf 5301739527) (lf 133051511095326) (lf 5301739527) (lf 5301739527)) (lf 4094009387) (lf 62127843434513) (lf 16443662517)) (node (node (lf 30238247673863) (lf 15033983072) (lf 30238247673863) (lf 30238247673863)) (lf 1089973376418857106) (lf 1777753) (lf 3440927)) (node (lf 120407194820747) (lf 1548469) (lf 778331) (lf 3539287))) (node (node (node (lf 2617434119) (lf 133050571571216) (lf 2617434119) (lf 2617434119)) (lf 88858040197222780681601030) (lf 99740291179273090748661770) (lf 62129722712109)) (node (node (lf 5436088337) (lf 15435874339) (lf 5436088337) (lf 5436088337)) (lf 3288719399) (lf 132506252353737) (lf 16376496348)) (node (node (lf 86871553228934) (lf 128656685744206) (lf 86871553228934) (lf 86871553228934)) (lf 12685058197) (lf 119311240331416) (lf 3440943)) (node (lf 85837127537679366701088780) (lf 1540272) (lf 15101296848) (lf 3162467))) (node (node (node (lf 92919001325703) (lf 133051108442136) (lf 92919001325703) (lf 92919001325703)) (lf 12416524455) (lf 7315529805) (lf 13577380161132188991536)) (node (node (lf 5570224147) (lf 126455514972206) (lf 5570224147) (lf 5570224147)) (lf 97318524526737) (lf 63228026183699) (lf 3227907)) (node (node (lf 972878684850667668) (lf 15435874405) (lf 972878684850667668) (lf 972878684850667668)) (lf 3825655849) (lf 120960977551514) (lf 3522875)) (node (lf 2214846491) (lf 1745091) (lf 1876195) (lf 3244397))) (node (node (node (lf 11476885643) (lf 133051376877596) (lf 11476885643) (lf 11476885643)) (lf 90068884478223274941366282) (lf 5436465223) (lf 1666395641519816754)) (node (node (lf 15944596496403) (lf 12482797626) (lf 15944596496403) (lf 15944596496403)) (lf 1466419) (lf 14832804051) (lf 3522833)) (node (lf 50031738740763) (lf 102816351084699) (lf 121510733455517) (lf 3342667)) (node (lf 18143888220177) (lf 127007486189767) (lf 15503777959) (lf 3375481)))) (node (node (node (node (lf 1335435) (lf 9664118800) (lf 1335435) (lf 1335435)) (lf 1876137) (lf 15638077641) (lf 1630362445917274154)) (node (node (lf 3154370571) (lf 1335350) (lf 3154370571) (lf 3154370571)) (lf 7315365933) (lf 123709085573325) (lf 1982694)) (node (node (lf 2080563219) (lf 15436636262) (lf 2080563219) (lf 2080563219)) (lf 7852171315) (lf 794713) (lf 3293473)) (node (lf 6862900449933387776138) (lf 12685058205) (lf 778271) (lf 3473755))) (node (node (node (lf 13355786375) (lf 95667712540696) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 129207314800843) (lf 16175177963)) (node (node (lf 114908697043081) (lf 16107462768) (lf 114908697043081) (lf 114908697043081)) (lf 96768768688294) (lf 8265082710607389065360) (lf 134156258083004)) (node (node (lf 84628054252200188107210772) (lf 14630559834) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772796967) (lf 51133398212635) (lf 3309875)) (node (lf 121506572230805) (lf 614467) (lf 63229100089443) (lf 3408231))) (node (node (node (lf 110512261243017) (lf 95667980976156) (lf 110512261243017) (lf 110512261243017)) (lf 11879653513) (lf 14832738507) (lf 132507057856689)) (node (node (lf 10134659219) (lf 12482723894) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 133605361344659) (lf 3350935)) (node (node (lf 17044376608779) (lf 16107044965) (lf 17044376608779) (lf 17044376608779)) (lf 12416524441) (lf 53332555817037) (lf 3547567)) (node (lf 10671571094) (lf 1745101) (lf 1892455) (lf 3441009))) (node (node (node (lf 15944059559947) (lf 10603642910) (lf 15944059559947) (lf 15944059559947)) (lf 129205167038635) (lf 114363102478534) (lf 16443662547)) (node (node (lf 10182981059645553156114) (lf 123157785346106) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 32439284424723) (lf 16443449557) (lf 3375385)) (node (lf 87421711769747) (lf 102816283967642) (lf 15101305045) (lf 3440975)) (node (lf 10625473221738958618640) (lf 927851487757353094) (lf 62129454243913) (lf 3539321)))) (node (node (node (node (lf 873787397950750854) (lf 113259361976336) (lf 873787397950750854) (lf 873787397950750854)) (lf 1026919682631073954) (lf 15638012041) (lf 130307900137643)) (node (node (lf 5301854215) (lf 1597603) (lf 5301854215) (lf 5301854215)) (lf 15906218155) (lf 132505178595529) (lf 1693423836420964440)) (node (node (lf 3691241495) (lf 16107724912) (lf 3691241495) (lf 3691241495)) (lf 7852236853) (lf 6510288981) (lf 3309861)) (node (lf 8043618171440365453450) (lf 4228341791) (lf 53332555800609) (lf 3342685))) (node (node (node (lf 891803995751907463) (lf 113259898847256) (lf 891803995751907463) (lf 891803995751907463)) (lf 1384489) (lf 8043708269824413548682) (lf 15906726061)) (node (node (lf 936845489248239752) (lf 102266258800686) (lf 936845489248239752) (lf 936845489248239752)) (lf 11745444006) (lf 6107603027) (lf 778303)) (node (node (lf 101715094462613) (lf 131956025983066) (lf 101715094462613) (lf 101715094462613)) (lf 30239992635415) (lf 12765570287955624935450) (lf 3473719)) (node (lf 121508719730837) (lf 1663171) (lf 133606435250403) (lf 3539303))) (node (node (node (lf 352267) (lf 113260167282716) (lf 352267) (lf 352267)) (lf 15637749897) (lf 15906513101) (lf 132506990739632)) (node (node (lf 10403111059) (lf 14630469686) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 5973385299) (lf 3514795)) (node (node (lf 50029725442067) (lf 128658296356966) (lf 50029725442067) (lf 50029725442067)) (lf 32439015923739) (lf 53332555767837) (lf 3260741)) (node (lf 1302678) (lf 1630279) (lf 1612345848116068390) (lf 3539313))) (node (node (node (lf 86321394720907) (lf 113260301500446) (lf 86321394720907) (lf 86321394720907)) (lf 129205167022219) (lf 13893189830) (lf 16309313715)) (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 3490073)) (node (lf 102814874558611) (lf 1423171020843745308) (lf 15101304989) (lf 3162451)) (node (lf 417827) (lf 5973286983) (lf 7584161865) (lf 3359103)))) (node (node (node (node (lf 4764803079) (lf 15369109520) (lf 4764803079) (lf 4764803079)) (lf 30239724199943) (lf 58829979639883) (lf 129758144315562)) (node (node (lf 9961593105863934033926) (lf 14631067738) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 12684992653) (lf 132505178595473) (lf 16443613405)) (node (node (lf 711652314142883974) (lf 123159127523406) (lf 711652314142883974) (lf 711652314142883974)) (lf 16443154611) (lf 6510288921) (lf 3309863)) (node (lf 51129237069845) (lf 12685090993) (lf 106390194929471083827036192) (lf 3473761))) (node (node (node (lf 9740205152083120300038) (lf 15369175064) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825606697) (lf 5436448843) (lf 1974385)) (node (node (lf 1812111379) (lf 119858445107246) (lf 1812111379) (lf 1812111379)) (lf 26941189333009) (lf 63227623530515) (lf 8657969249)) (node (node (lf 119309428007061) (lf 126458870415456) (lf 119309428007061) (lf 119309428007061)) (lf 11437260579666835849238) (lf 121510733373595) (lf 3391803)) (node (lf 990895282651873420) (lf 696397) (lf 827491) (lf 3391851))) (node (node (node (lf 5033517067) (lf 15369207836) (lf 5033517067) (lf 5033517067)) (lf 32438747488267) (lf 15906480269) (lf 1990771)) (node (node (lf 14161240211) (lf 15435874358) (lf 14161240211) (lf 14161240211)) (lf 16174686377) (lf 7852499029) (lf 3227913)) (node (node (lf 32437673615379) (lf 133056611369066) (lf 32437673615379) (lf 32437673615379)) (lf 11584834533905444192282) (lf 123709890977997) (lf 3211591)) (node (lf 53328528793629) (lf 5302181895) (lf 15638257831) (lf 3277173))) (node (node (node (lf 3154255883) (lf 15369224222) (lf 3154255883) (lf 3154255883)) (lf 8633913990596238000266) (lf 44535523155985) (lf 7852679253)) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (lf 133603213598867) (lf 1540282755513466950) (lf 3490077)) (node (lf 120409073885339) (lf 1548475) (lf 6510338139) (lf 3408215)) (node (lf 1466531) (lf 5436416009) (lf 132506789404841) (lf 3473791))))) (node (node (node (node (node (lf 1335431) (lf 86871082516496) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 15638012103) (lf 59930565173291)) (node (node (lf 3154370577) (lf 11677319203) (lf 3154370577) (lf 3154370577)) (lf 7315234859) (lf 62128917192781) (lf 16443416757)) (node (node (lf 1677910023) (lf 1597541) (lf 1677910023) (lf 1677910023)) (lf 1482805) (lf 6510288981) (lf 3490079)) (node (lf 120409073901723) (lf 12684992669) (lf 6376087631) (lf 3359067))) (node (node (node (lf 4764917767) (lf 85772107743256) (lf 4764917767) (lf 4764917767)) (lf 88859811084653856798556166) (lf 120410416455883) (lf 62129722466349)) (node (node (lf 5436219409) (lf 15436374118) (lf 5436219409) (lf 5436219409)) (lf 3154468903) (lf 123709085524113) (lf 16376496316)) (node (node (lf 1253401) (lf 131955220676686) (lf 1253401) (lf 1253401)) (lf 16443220149) (lf 1794139) (lf 3457327)) (node (lf 85837127663781805736280084) (lf 1507504) (lf 15101264080) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 86871887822876) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 7315628109) (lf 13577380161132188794928)) (node (node (lf 3422773267) (lf 128654538260526) (lf 3422773267) (lf 3422773267)) (lf 132503030849709) (lf 102158438020455122562727954) (lf 3260675)) (node (node (lf 972878684850667656) (lf 15436914790) (lf 972878684850667656) (lf 972878684850667656)) (lf 3825655833) (lf 120410617757850) (lf 3244349)) (node (lf 2214846487) (lf 1679561) (lf 1908965) (lf 3342701))) (node (node (node (lf 13624369291) (lf 10603487262) (lf 13624369291) (lf 13624369291)) (lf 102816082665643) (lf 5302214727) (lf 1666395641519685682)) (node (node (lf 29139004497941) (lf 13087752250) (lf 29139004497941) (lf 29139004497941)) (lf 32439284441139) (lf 16443416787) (lf 3178773)) (node (lf 50031738707987) (lf 103366643826858) (lf 14832853197) (lf 3375437)) (node (lf 53328528777241) (lf 113812943986823) (lf 1044962122311188646) (lf 3424633)))) (node (node (node (node (lf 1597579) (lf 102264245534736) (lf 1597579) (lf 1597579)) (lf 1482925) (lf 14027399305) (lf 1630361895557480490)) (node (node (lf 5301854219) (lf 12482723875) (lf 5301854219) (lf 5301854219)) (lf 11879686315) (lf 132505178595533) (lf 7852597305)) (node (node (lf 3691175955) (lf 15704342595) (lf 3691175955) (lf 3691175955)) (lf 4094107701) (lf 6510288921) (lf 3178789)) (node (lf 8043492070650799079562) (lf 12684992669) (lf 6375989279) (lf 3490139))) (node (node (node (lf 11208417415) (lf 10200989720) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 120410416439435) (lf 132507057873101)) (node (node (lf 114910844559501) (lf 16241279011) (lf 114910844559501) (lf 114910844559501)) (lf 96768768688294) (lf 8855378520966094717072) (lf 134156258083004)) (node (node (lf 84628054252196339615170568) (lf 15369715802) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 31339772796951) (lf 50033349713947) (lf 3359031)) (node (lf 103914386186381) (lf 680003) (lf 106993846205060452603936802) (lf 3424615))) (node (node (node (lf 900812294115631238) (lf 10469425180) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 15906480331) (lf 132507057660081)) (node (node (lf 10403094675) (lf 548918) (lf 10403094675) (lf 10403094675)) (lf 11879702673) (lf 981901281160872082) (lf 3416479)) (node (node (lf 32437673631771) (lf 16108003440) (lf 32437673631771) (lf 32437673631771)) (lf 101716906541208) (lf 53332555816989) (lf 3178821)) (node (lf 10671571094) (lf 1876173) (lf 57731273252903) (lf 3457393))) (node (node (node (lf 24740957888523) (lf 102265185058846) (lf 24740957888523) (lf 24740957888523)) (lf 102816082649227) (lf 114363102478534) (lf 16443662515)) (node (node (lf 86321931657363) (lf 12483076154) (lf 86321931657363) (lf 86321931657363)) (lf 63225878470707) (lf 14564368533) (lf 3408153)) (node (lf 87421711769739) (lf 1548349) (lf 123709890928797) (lf 3457359)) (node (lf 10625756950164884652048) (lf 1035937878814244998) (lf 62129454243881) (lf 3187075)))) (node (node (node (node (lf 1105927) (lf 119856431841296) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 1663051) (lf 129207851638955)) (node (node (lf 5301985287) (lf 13825064995) (lf 5301985287) (lf 5301985287)) (lf 12685025453) (lf 114912858284177) (lf 1693423836420964408)) (node (node (lf 3691175943) (lf 16241279043) (lf 3691175943) (lf 3691175943)) (lf 12416622771) (lf 53332287332377) (lf 3326245)) (node (lf 8043618172539877081226) (lf 4228309039) (lf 106390194929471084095537232) (lf 3318163))) (node (node (node (lf 13745036271623) (lf 119856968712216) (lf 13745036271623) (lf 13745036271623)) (lf 3288670247) (lf 8634004080183119200394) (lf 16175177933)) (node (node (lf 114361021636748) (lf 11677491246) (lf 114361021636748) (lf 114361021636748)) (lf 1450033) (lf 7718215763) (lf 210015311609918)) (node (node (lf 101715094462601) (lf 133055537627226) (lf 101715094462601) (lf 101715094462601)) (lf 34638307581975) (lf 12765570287405265141786) (lf 3506487)) (node (lf 846763051944411276) (lf 1728707) (lf 8634112179769926238370) (lf 3211625))) (node (node (node (lf 614411) (lf 119857237147676) (lf 614411) (lf 614411)) (lf 1400875) (lf 14027432077) (lf 132506990543024)) (node (node (lf 12013723795) (lf 15033172022) (lf 12013723795) (lf 12013723795)) (lf 16174686381) (lf 6241820755) (lf 3547567)) (node (node (lf 32437539397643) (lf 131956831289446) (lf 32437539397643) (lf 32437539397643)) (lf 11584834534455804051498) (lf 53332555702301) (lf 3293509)) (node (lf 10671571094) (lf 5302198343) (lf 1612345298024710182) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 119857371365406) (lf 95118293082253) (lf 95118293082253)) (lf 6862972516324592599178) (lf 1712209) (lf 16309182643)) (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (lf 92487031319405306755432466) (lf 5973368855) (lf 3522841)) (node (lf 120407060603027) (lf 12685107381) (lf 14832803997) (lf 3277139)) (node (lf 811043) (lf 7047028807) (lf 7584161833) (lf 3383707)))) (node (node (node (node (lf 188423) (lf 126453501706256) (lf 188423) (lf 188423)) (lf 56628540203047) (lf 50033081278475) (lf 129207784521898)) (node (node (lf 1187857) (lf 15033172003) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 132506252353741) (lf 16443613373)) (node (node (lf 86871620378770) (lf 13825253454) (lf 86871620378770) (lf 86871620378770)) (lf 12685090997) (lf 123709622493337) (lf 3326247)) (node (lf 51131384569883) (lf 12617973936) (lf 123709890961617) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 7046832169) (lf 6241755211) (lf 62129722695761)) (node (node (lf 3422724115) (lf 123156980039726) (lf 3422724115) (lf 3422724115)) (lf 62125695688745) (lf 7718264915) (lf 3162371)) (node (node (lf 119309428007049) (lf 128657893703776) (lf 119309428007049) (lf 119309428007049)) (lf 11437260579116744491030) (lf 120410684874907) (lf 3440955)) (node (lf 990895282651824268) (lf 11953940565911115726914) (lf 860261) (lf 3441003))) (node (node (node (lf 10403029131) (lf 126454307012636) (lf 10403029131) (lf 10403029131)) (lf 58827831894059) (lf 1695823) (lf 64329148555347)) (node (node (lf 14161436819) (lf 15704342582) (lf 14161436819) (lf 14161436819)) (lf 132503030800529) (lf 6241820693) (lf 3211535)) (node (node (lf 50029859659795) (lf 133057014022256) (lf 50029859659795) (lf 50029859659795)) (lf 103916399648939) (lf 15101305051) (lf 3342663)) (node (lf 18144022437905) (lf 56630151012359) (lf 128108608413863) (lf 3309941))) (node (node (node (lf 5301739531) (lf 126454441230366) (lf 5301739531) (lf 5301739531)) (lf 8633913991695749628042) (lf 53331750412361) (lf 7852679221)) (node (node (lf 30238247673875) (lf 14630469699) (lf 30238247673875) (lf 30238247673875)) (lf 837768498751226002) (lf 1540282755513466902) (lf 3522845)) (node (lf 102815008776339) (lf 12685107373) (lf 794719) (lf 3424599)) (node (lf 1859747) (lf 7047028745) (lf 132506789159081) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x258640c82c1117d 0x11a24b1c5c10c51 0xf4a4b2c4810b02 0x11dc23849678816) (w 0x11d4201847092d3 0x25b6043881e92d7 0x1c024b7c7f70f55 0x1fa439247018fee)) (q (w 0x25ce2f5893c92e3 0x25d64a0851d1085 0xda24bbc49108e1 0x1fa43f349798296) (w 0x25f60b288ec92f7 0x1f9c4bfc7e90f35 0x1a644c1c59d1303 0x261e2f58694930b))) (q (q (w 0x2626498816511e5 0x1ada4c5c7010f31 0x1f9236cc6d90fea 0x1fdc3cc498d8fee) (w 0x26463fb87f4931f 0x16744c9c6b70f32 0x265e4b787e4932b 0x207a39dc7f70e75)) (q (w 0x201a4ccc9570916 0x1c524cdc8830916 0xefc10087570f2e 0x267e36987b0933b) (w 0x26443f249a18bae 0x261c4d1c6b71323 0x26364c6872e934b 0x18624d3c42d0a81)))) (q (q (q (w 0x11d24d4c3b50772 0x112c4b349ab87aa 0x11ca4d7c473135b 0x1fdc3e549b18896) (w 0x19244dac7f51367 0x125c1e949b78d6e 0x103c01a44978922 0x26ee36b87089373)) (q (w 0x18a43a987e30f89 0x9c415a4629877e 0x26fe10f82a8937b 0x218a4e0c47708e5) (w 0x74a4e1c9350a9e 0x1ffc35b49c582da 0x1adc36b8800938f 0x11ca384c7091393))) (q (q (w 0x3540e949cb87aa 0x7524e7c1d5139b 0x161449549d18236 0x26bc23a49d38afe) (w 0x7f417e8014935f 0x275e24d847293ab 0x1c3c395c7ef0e55 0x18024ecc20105ea)) (q (w 0x1422efc4070bbe 0x26cc3d549db8056 0xb1c15849dd8c86 0xbfa4f0c26b13bf) (w 0xa5435349e3862e 0x18b432949e58522 0x1ba63f186e893cf 0x26b24f4c38b0379))))) (q (q (q (q (w 0x150c2d185a509c6 0x18b430c49eb8a8a 0x27be1a5821493db 0x1d524f8c5210b4d) (w 0x169a4f9c6eb0f92 0x1e843cf49f58932 0x1dbe3e8876e93ef 0x1dc24fcc4a50b4d)) (q (w 0x1b4439949fb8f42 0x27fe2c2887693fb 0x52500c39110dd 0x1e1a501c17702f6) (w 0x6fa3c3c7990fee 0x1d0a502c5750716 0x1fcc39e4a078daa 0x1e3a504c7030e7b))) (q (q (w 0x280c4754a07940e 0x52505c8e71122 0x5e444ec901113a 0x5e6505817d02ea) (w 0x282e45089050029 0x283647388910029 0x3aa507c16d02de 0xf4a075c3bf13e6)) (q (w 0x15c42b689f38926 0x27ca508c5a30b4e 0x1fec35b49f38aba 0x15c424685a49427) (w 0x148428f8a1587a6 0x272439c4a179422 0x28662b683d29393 0xa6c1d24a1b8ae2)))) (q (q (q (w 0x27ba50ec3890d56 0x109c2a249ef869a 0x285c48d4a1f8ace 0x1c9a510c901125e) (w 0x2c0c847278da6 0x12341e941918326 0x288e2c688748327 0x289600780130319)) (q (w 0x2352511c58b1445 0x16144974a278b0a 0x228e45180149453 0x604515c1850029) (w 0xed41db8540945b 0x1cbe3fb872e945f 0x1a64518c98d0679 0x1b5439b4a3391ae))) (q (q (w 0x28de383833d146b 0x28e62e485cb0d49 0x157c2d28541135a 0x28f63f4877e9477) (w 0x29062808a3f8e0a 0x1f94521c7f70ef5 0x291e4fe8704948b 0x52524c0d50249)) (q (w 0x1ff2525c8d1111a 0x1b5c3944a4d8fa2 0x293e51e876c8e53 0xe92134c2690561) (w 0x294e1c48a518586 0x235a52ac56707a5 0x290c3cc4a578a1a 0x1b5636a870694b3)))))) (q (q (q (q (q (w 0x22cc1bb82c90429 0xa5c46688db111a 0x296e0c181d28e0f 0x234446d8a1711a5) (w 0x297e161821494bb 0x27aa510c55f1441 0xde44f74a619472 0x223646688db111a)) (q (w 0x27bc1cb82c31169 0x224644888f1119a 0xd9a531c74f077d 0x1a9a532c1fb03fa) (w 0x27bc533c5c90b96 0xe241d24a6594ca 0x804366871694d3 0x1c5e06c85428d9b))) (q (q (w 0x5fc535c11903a1 0x16342bf887894db 0x297e1648a5e94df 0xde41d0828f06cd) (w 0x29ce1be836894e3 0x75a53ac57f11d9 0x5fc00a4a778306 0xb441d04a798306)) (q (w 0x29f639e873094f7 0x186a53fc33f06b2 0x1fdc3b44a818b6a 0x2a162528a1a9507) (w 0x1df4543c7f30f11 0x2a2e3d785d49513 0x129447e89211435 0x2a144704a8d8932)))) (q (q (q (w 0x2a2a542c8d111b6 0x1aec43c46d18da2 0x2a3e35d88d69517 0x22fc10a8a5f14d1) (w 0x1cca52fc8a11276 0xb5c1d2473392e2 0x3ea548c38912e3 0x2a4e19284f3036a)) (q (w 0xfba54ac58d10d5 0x163443e4a978766 0x2a4e0668a929533 0x15024ffc58d13fd) (w 0x17ac2ea4a9b885e 0x5254fc883153b 0x3ea550c8891172 0x6b606784f3035a))) (q (q (w 0x226647e88990029 0x24f2551c5ad1101 0x9bc1584aa58d76 0x19542068600954f) (w 0x1e843ff4aa98cae 0x1ae435d89408fff 0x102c20886589557 0x1f3e36987ce955b)) (q (w 0x2abe1a7824b0749 0x1fdc3dd4ab18646 0x46c08c8a2a9567 0x11ca515c1d503a6) (w 0x83c1a74ab587d6 0xadc1594ab78412 0x2aee3f487d89573 0x1eea030c0610161))))) (q (q (q (q (w 0x188432a47bb9366 0x235410f8930957b 0x2b063f98730957f 0x1832561c7e50d35) (w 0x1f923ddc6470f76 0x61c0e9473b8e76 0xc5c18f8368958b 0x2b2613382b0958f)) (q (w 0xda41b6829104f5 0x2b363f786be9597 0x2b3e10080010e1e 0x1a62568c67d0d31) (w 0x1fcc3eb4ad38a3a 0x2b5627780fa8faf 0x182256bc413009d 0x1afc0004ad9882e))) (q (q (w 0x100c54b46bf8d82 0xc00581208d83 0x2b760b981d295b7 0xcf256fc73d0f59) (w 0xb0c13e4ae1868e 0x75a571c2b3056a 0xdbc1d14ae595b6 0x2ba6018847295cf)) (q (w 0x1c5e0c0871703ad 0x282a572c18515c9 0x263434d4aeb8302 0x1b04238498d867a) (w 0x282c21786c188ea 0x9f2576c1190236 0x7ec15a4aef851e 0x2b8e5718af183f2)))) (q (q (q (w 0xd72579c49507a5 0x1d1257ac6b505de 0xd1c56946d78dae 0x2b4e06c81d08e8b) (w 0x175a57bc0fd03ad 0x178423a4af9843e 0x7fc2e285b895f7 0x194033861e8b73)) (q (w 0x2bfe216847495fb 0x195432b840d0959 0x2c0e2bf891c9603 0x2c162c589d3085a) (w 0x2c1e24582c10c91 0x186a584c5eb0d35 0x26cc3b44b0b8c5a 0x2c3633d86a49367))) (q (q (w 0xd9a587c2710561 0xbbc4764b1186fa 0x2c561b786a89627 0x18b43524b178cf6) (w 0x2c6e17786689633 0x295258ec06503a5 0x2c7e2a08a558ac6 0x282a581c58b1605)) (q (w 0x2c0a590c0310afe 0x6140c08b2108ea 0x2c1453781d303aa 0x13b43444b0593a6) (w 0x2c9618e86a89647 0x2c3633186211619 0x2c9e45f858310d5 0x1aa2594c0871031))))))) (q (q (q (q (q (q (w 0x2cb62a48b2b8cf6 0xe8a597c1890a85 0x1f443e04b319562 0x1a9259ac7411667) (w 0xac259bc6ab064e 0xac259cc2950536 0x1aac59dc291052e 0x90c1584b3d9672)) (q (w 0x90c0178232967f 0xad2121c2b1056a 0x2d0e5718b4180ca 0x1aa25a2c3270d11) (w 0xd625a3c67b070a 0x2bc45504b4985de 0x97c3064b4b802a 0x183459a835a969b))) (q (q (w 0x1fcc3de4b4f84be 0x1a9a5a9c73116a3 0x13242a04b558cf6 0x19b43524b578ac6) (w 0xf4c2b384550a82 0x2cd43054b5996ae 0x22fc2d6825f06b6 0xdbc3108b43127a)) (q (w 0x1aa4352803307d6 0x61c273801514ea 0x1514268814b030a 0x29544a185410e2e) (w 0x228449d893f16b2 0x11c41d984030afe 0x29bc58286b508ea 0x29ba59acb0313a6)))) (q (q (q (w 0xc6417f4b5983aa 0x1a0c5adc6a90cf2 0x1c5c5908b5896bb 0x274c581842f14de) (w 0x2d741e94b21966a 0x109c0eb89b90a7e 0xed42178717002a 0x1ef430649b988e6)) (q (w 0x1cc435286cf0c42 0xd1c519833d0cf6 0x3f457688390a26 0x22fc12f821f1372) (w 0x29bc35a86b115c6 0x274c581842f082e 0x16dc46b8b21127e 0xed44508b051276))) (q (q (w 0x15fc345893d166a 0xbc0ea46cf94ea 0x1c5c00a86cf0f7b 0x2c0c4e9842f14de) (w 0x15fc59a83b51142 0x125459e863a8d9f 0x19b41e98acb0d4a 0x61c2a184c90cee)) (q (w 0xed45378b050d9e 0x274c59a842f084e 0x2c84239893b1142 0x1aa233bcb030afe) (w 0x134427386cf86fa 0x26e638b81870a86 0x1d041ab82ef11ad 0x97c30687c10da6))))) (q (q (q (q (w 0x18ec32782b1117e 0xdbc310829f04fa 0x105c35a86a90d4a 0x274c59a842f084e) (w 0x2c1449f893b1142 0x29d45818b2108e6 0x2bb627384d09467 0x1b4c3a08af511ad)) (q (w 0x22fc12f860d0f82 0x193c13e82b10da7 0x10bc20b86210c72 0x22844e98b03166a) (w 0x1f0653a8b05127e 0xb7432a85fd0d19 0x1f043558389042a 0x2bb42a1814b1276))) (q (q (w 0x11cc4dc8a330d0e 0xed445087171642 0x29bc4e98b03166a 0x1f062bf86771286) (w 0x10457ac2db0161 0x109c1c4807b042a 0x29bc38b80151276 0x274c581842f1142)) (q (w 0x1b4a450cb35076a 0x1aac310863b1672 0x1a1c3e084b11142 0x24fc49d84170792) (w 0x150c0b9814b14ea 0x11cc4dc8a3315da 0x2c1458184271642 0x1c5c33b857f1286)))) (q (q (q (w 0x29bc4e98b35076a 0x18ec10786888da7 0x2c0c4e98b35084e 0x1aaa3e0cb051276) (w 0xf4c24a87c1168a 0x250c4dc8a330da6 0x29bc59084730cee 0x2c0c59a8427076a)) (q (w 0x19de2bf893b13a6 0x19dc369c53d03a5 0x19de4e98a6f166a 0x1a9a3e0c49508e5) (w 0x193c31d48a186fa 0xb2e16582b29373 0x1efa4e9c6210d55 0xd5a3dfc7d90fd2))) (q (q (w 0x17ec32947d98dae 0x29be27886aa9467 0x29d61da83b70a8d 0x27ca3bac7ef0ee9) (w 0x168c2d389f38ab6 0x2c1624c85a09607 0x2b2a590c42d0a8d 0x191a565c36d03f6)) (q (w 0x1ac45844b35856e 0x2ce610b833c8d63 0x1aba59ec3e508e5 0x1fa43d74b458646) (w 0x2d762ae83d296b3 0xac25afc4eb07a5 0x93c3004b6180ca 0xf4a5b1c6530cae)))))) (q (q (q (q (q (w 0x10141e94b6589da 0x2b06560878896cf 0x2d725b4c4e507a5 0x2c343044b5d8ab6) (w 0x2dae0338470961b 0x18325b6c2730569 0x10142394b6f9666 0x64a5b9c5a716e3)) (q (w 0xecc23a41938926 0x2dde24c846c96eb 0x525bcc5851139 0xe9a415c8331056) (w 0xed45ba4b7b856e 0xe9c18f83a496eb 0x82c10782e316fb 0x4566874e96ff))) (q (q (w 0xc641d1474f877e 0x2b3a566c9e305fe 0x525c0c2e705da 0x92c1a742038406) (w 0xf4a5c1c3a50746 0x6140e94b85894a 0x169c22985a2970f 0xf1c1e685251713)) (q (w 0x162c2c2891a9717 0x2e3e06a81d4971b 0x22625c8c58b1241 0xa5c1d14b938b16) (w 0x1cec3584b95874e 0x169420585a28e77 0x1a925ccc55f172f 0x138c2a04b9b89da)))) (q (q (q (w 0x2e7e2c588fc973b 0x23aa5d0c58b1175 0x16144984ba38b0a 0x2e9e2c288bc974b) (w 0x24d25d4c585106d 0x17142db4bab8b0a 0x83402583d28b6f 0x2eb620283ec8097)) (q (w 0x1f4a5d7c48b0b39 0x10b423647d38f42 0x2ece2af86a89763 0x2ed645980871019) (w 0x16625dbc2cf0561 0x11342a14bb99316 0x40c0e54bbb8a8e 0x1fcc3814bbd8b1a))) (q (q (w 0x2f0625085a4977f 0x264635b89910d31 0x1fe25e1c9930b31 0x1adc2988bc5950e) (w 0xe41a48130978f 0x14cc560833a9793 0x2b061c884bf05de 0x2f2e20c841f0e9d)) (q (w 0x53c5de8a0906b5 0x150403384369413 0x61c1b44bcd8a86 0x151c30b836c979f) (w 0xb7432a4bd1830e 0xb4204805097a7 0x29642ce4bd584a2 0xe540e54bd78a02))))) (q (q (q (q (w 0x2efc3c44bd982ca 0x1e242318534977f 0x118e2c487f90fe6 0x1e2626084b50e9d) (w 0x2f6e290851f07a5 0x2e125eec5e90cb1 0x54429a4b85893e 0x262c2ce4bdf883a)) (q (w 0xe540a781ca97c3 0x14744c1869a97c7 0x209a5f2c5eb1307 0xad25f3c80303b6) (w 0x105c2384b3f967e 0x14cc3c3859897d3 0x1b2c3a5876497d7 0x1862212c001084a))) (q (q (w 0x1f4c3cf4bed8c66 0x17b424486428fa7 0x2fc60b881d297df 0x1e0a4e4c9c90675) (w 0x2fce19d8a35946a 0x72a5fac0891015 0x291c19d4bf78e12 0x1ae431688c8948f)) (q (w 0x1dfc4bf859897f3 0x2f865f081ca92ff 0x72a5fdc4810c85 0x29061cc81151482) (w 0xe9a5fec47f0b39 0x7744264bff85b6 0x1e9c2d985d09803 0x30161c583a29807)))) (q (q (q (w 0x1ffe35b87ff0f05 0x1c245ec4c078a02 0x1fe63fc86b69813 0x302e2a783811099) (w 0xefa606c5490d52 0x30040e547598eb2 0x1662607c14b02fa 0x30062a485651802)) (q (w 0x301e08a8399180d 0x1ec2608c3991165 0x17ac2e886b7149a 0x11dc2d04a4d9192) (w 0x1a6a609c7cb0c86 0x23242f585d1132e 0x12642384c15918a 0x27764ee85d0982f))) (q (q (w 0xfbe45c83ef08e9 0x263e3fa898f0b2d 0x30662f5848113b9 0x140260dc7a10f05) (w 0x1fa40ea877f01fa 0x161c35b8c1d8ff6 0x308613a89d4983f 0x187c60f8391116a)) (q (w 0x301c43588b90cf2 0x21aa611c5871166 0x161c1ed8c07183e 0x22d453c836c983f) (w 0x184c60f8c258722 0x301c4358c230cea 0x222428686831166 0x307e1ed85871172)))))))) (q (q (q (q (q (q (q (w 0x1f2c32184770b4d 0x17ac2e887ab0fee 0x13c42d147ab8a0a 0x2c13b4c2389da) (w 0x1aa418c835f05fe 0x19e430f82951436 0xe8c35185a2984f 0xd041a3882d0a3e)) (q (w 0x222461385ab182a 0x30a645988b91186 0x9dc615cafd03a5 0x308633c861f1842) (w 0x2f2c2d3847708d1 0x174441685f10a3e 0x1ebc0878109022e 0x1dc43c187e90a02))) (q (q (w 0x271c35b87a10ff6 0x134c4608887116e 0x184c612858707b6 0x21ac61085ab0cea) (w 0x308c6148631180e 0x307c45f83db0b0e 0x22f41f788bb1172 0x1ebe44488b3118a)) (q (w 0x232461385ab0f55 0x188445c88c31112 0x1fee36b88008f57 0x2f2a610c6b706ba) (w 0x11a428180950982 0x118c3d087710f06 0xe640a886b7138e 0x230444388b7022a)))) (q (q (q (w 0xe9a231c3db0b0e 0x18c42d3864f13de 0x20b42d184f10f56 0x22fc3d785050a26) (w 0xfbc45d83db183e 0x23144618889117a 0x30044c581ca87df 0x22cc28681150732)) (q (w 0x213445f8b2703ba 0x52c501886b0ab6 0xfbc2a38a2d0a82 0x22fa1f7c8b91112) (w 0x74c435464f8b46 0x22ec1ed8c070ee3 0xe9a3d7cafd0862 0x1a6c15b89ef8682))) (q (q (w 0x280e3e587e50c8a 0x28b61c8837d1169 0x1fd4593c8b30d6e 0x17ac5018c1f8fee) (w 0x13ac31686a91192 0x21aa501c8c50c42 0x21340ee8c2583a2 0xe442a485771786)) (q (w 0x34406b88b509ea 0x222400a89d501b6 0x19e445987af1172 0x2e9c46288bf1406) (w 0x1ebe1f786110d06 0x74a39cc74d0e71 0xe4443588b514f2 0x22cc45c88890732))))) (q (q (q (q (w 0x4241a389c89407 0x1fdc28f8c1294f3 0x2c9c53c87f5105a 0x1aa446485eb1166) (w 0x1ebc5018a1b0c5a 0x22e446286211186 0x1a0c33c82e5174e 0x168a3d7c3ef0c22)) (q (w 0x143445f87f59436 0x22e446187af0a0a 0x150c06d86788f5f 0x10cc00a85630d06) (w 0x22241f786110f5e 0xd0434b43ef9172 0x11d41ea89dc8f5f 0x280e2f5847108ee))) (q (q (w 0x280c45d83db1831 0x22ea609c8bf1192 0x1f443c04c1988e2 0x1f4c2cb4c2d8a02) (w 0x120460c4c2f8c86 0x9dc6068c2f08ee 0x17ac2d5861f052a 0x188444488c91826)) (q (w 0x304e45f8003118a 0xe9260cc11b0399 0x1ec05b4c3185ba 0x14343168c129867) (w 0x22fc1f78683174e 0x7544354c13917a 0x11cc1ea8031180e 0x2d6a61ac8b308ee)))) (q (q (q (w 0x30364448549181a 0x232461a85eb185d 0xe9a61ac8c50c42 0xb7432c8c3784a6) (w 0x30343168c349873 0x14346098611086a 0xc1e688b9117e 0x22f41f78683000a)) (q (w 0x11d445d4c0d974e 0x231461483d507b6 0x304e3168c0d0d06 0x280c45d83db0f55) (w 0x22244648c270b56 0x231431088b91186 0x1eae6098c0d0d06 0x213423189d110d5))) (q (q (w 0x22ec2d185490ade 0x144441687ab182e 0x134c60985050a26 0x22f41f788b3118a) (w 0xd041d14463981a 0x280e1a083a08f57 0x22e44618a1b0d9d 0xc6450d86a89827)) (q (w 0x230c4448c1305fe 0x184433c80051172 0xfbc3418c0d08c6 0x190a606cb5708c7) (w 0x26ce24089651366 0x190c609c4770b49 0x309e3bd87f70f96 0x1402614c5050b45)))))) (q (q (q (q (q (w 0x2d6a613c115184e 0x30a4613886b030e 0x26cc45f855b0a86 0x188444488c90bd6) (w 0x22ec1ed8ba11166 0x300460785429367 0x1fdc3f487990e0a 0x454280877b0efe)) (q (w 0x25fc280477f8732 0x2134416810903ce 0x150c2a485651832 0x22cc3bf886b030e) (w 0x21ac515882c8eff 0x22d41c88c0714f2 0x22e4444850d0efe 0xb741d0477f9166))) (q (q (w 0x1cdc19d83411457 0x45428087830f42 0xd8410a886b0732 0x230c44482fb030e) (w 0x20b21b0c2e51166 0xc6c53c84f50a3e 0xd8445a82ff0722 0x22fc2ad85431852)) (q (w 0xf6c4d986310efe 0x19e445d8ba105ca 0x303420b8611085a 0x14459868308c6) (w 0x1a2c44488c507de 0xd8639c833e8637 0xf4a18dcbf90635 0x230c45c831b0c66)))) (q (q (q (w 0xfbe3c3859a8637 0x21aa231c1150395 0x1ada3bfc8b5030e 0x1e5c3ef4783936a) (w 0x26ce1df86810eae 0x1a5434d84870622 0x1f2c3f28bef0c86 0x17424dac5eb0d7a)) (q (w 0x28f427f4b5b8bd6 0x1d4c1df4c018f36 0x303621884708ea7 0x14343548c1f1369) (w 0x2fe431088c1116e 0x2e9c32788c51192 0x134c26484e309ca 0x22e4461863307a6))) (q (q (w 0x1a2c18d866d0cba 0x105c30e431b8c5a 0xe643bf464f84ae 0x10a4238477f8722) (w 0x5941ae49b58326 0x26d64da83d297f3 0x303e215855d0a81 0x1b242f687971805)) (q (w 0x130400f80010f12 0x259427e8501083e 0x1fdc3d987690ef6 0x165c3cf87990f42) (w 0x17b624083db0afe 0x3072601c0fd03a9 0x59429a4c1987b6 0x140452c8596983b))))) (q (q (q (q (w 0x1d5e3ab83be983f 0x1ada314c28b0c51 0x263c35b47fd8ffa 0x130425a8bca931f) (w 0x11a427e85f1004a 0x1da43bd85d10bae 0x1e643d087f70f66 0x1aec2cb8c1f0f3e)) (q (w 0x1e843c7402587b6 0x1dee0c585468ed3 0x23223c7c7fb0d6d 0x2934462479f934a) (w 0x1e7e3cf88c48fef 0x22d23fdcc1110d5 0x158c3524a4d8722 0x186403484349823))) (q (q (w 0x52c0eb4c278c36 0x1e3e3c78358986b 0x30ee4628b5b1191 0x15fc4d3855b117d) (w 0x15b43524c3d974e 0x22fc620c683187f 0x12ac5fa4c438d76 0x31162a486a497eb)) (q (w 0x230444388b7004a 0x311e08a88b2804b 0xe82624c9930b35 0xc6c61f4c4b86de) (w 0x1ec41988c2c989b 0x14ca198cc3b182a 0x169a3d8c6b7178a 0x269a616c5a509d6)))) (q (q (q (w 0x16ac0124c3b8ab6 0x22e445d8c270902 0x12c42394c4f8a4e 0x28b44594c518062) (w 0x9da629c7f7145b 0x19e403489e506be 0xd7e353861b0c32 0x56c5938bc50a69)) (q (w 0x11d420b837d116a 0xd7c2d58c5307aa 0x1a942bb8549109a 0x22244648c4f0d4e) (w 0x14341e688c50636 0xda21afcc4d117e 0xb7461b4b2786f6 0x854626cbd3178b))) (q (q (w 0xd7c3538389070a 0xd7e18d88c31112 0x2314444c3db0fed 0x314e06b81d0989f) (w 0xc6c1af8c111179 0x30a422985a686bf 0x112c2d24c558a0a 0x16ac30c8c57889a)) (q (w 0x21aa198c8b30662 0xf6c35b8c071832 0x286c3524c19918a 0x31541988c1898b3) (w 0x231445d83db1166 0x31565c28b628663 0xf4c18d89b50662 0xcc646188b906be))))))) (q (q (q (q (q (q (w 0x10a423884530d49 0x22dc62285ed1176 0x10ec30288c1110e 0x22ea2f6c8c51192) (w 0x16ac22984711112 0x2eec30c85410efe 0x23142f688bd0856 0x16ac01288bc8bdb)) (q (w 0x114c45d86190a82 0x2d8c23b848f0896 0xcc445f850d0bda 0x22e4461835f07a6) (w 0x22cc462831b0cba 0x2e8461e89b4804b 0xcc645c88c30cee 0xf4a1afc3db08d1))) (q (q (w 0x22e44618c2318ae 0xcc4012866b0c32 0xf6c4b245ed8636 0x259634183d29113) (w 0x1db444488bb0852 0x230c4c387e70fd2 0x1f9e20b867b1172 0x23245b1844b12c9)) (q (w 0x17b445f850d0fce 0x230c012866b0c32 0xcc4462831b1172 0x232462a88be804b) (w 0x9435c86bb1886 0x1a2c18d88b91186 0xcc63ff84fc804b 0x276a2dcc3b90b71)))) (q (q (q (w 0x7fc2db4247848e 0x8c60fc82308b6f 0x1a22267c3b7099d 0x7fc2dd45ed8b96) (w 0xfb61d983ec8b77 0x9da181c1fd0605 0x7ec13c427783f6 0x9f60fd827c84f3)) (q (w 0x10d213dc1fb04f5 0xedc2684435876a 0x8ce0fc823289a3 0x177a182c1fd0609) (w 0x7f418045df8b8e 0xbfe0fe82fe8603 0x10e213fc1fb04fd 0x172431d4439876a))) (q (q (w 0x10de1da84368c77 0x180a344c3b51359 0x171c30046038b8e 0x1f9e0fe89e28c03) (w 0x2c8a444c3b715d9 0x7ec57749658b96 0x26d61d98bac935b 0x9923bfc3970efd)) (q (w 0x1ae44c3426583e6 0x17e62df85f8930f 0x108a340c5c30d01 0x7d417b4423875a) (w 0xbd60fa82f485ef 0x18aa112c1f10449 0xebc263462b8b82 0x98e0f98262898f))))) (q (q (q (q (w 0xf8a113c1f1044d 0x7dc2d843e38756 0x16be0fb85ae8b63 0x1d122d9c1f70b65) (w 0x17244dc47458d76 0x276e2c48bd89373 0x90a4f1c37d14c9 0x7f4566424395e2)) (q (w 0x2b3635e8bae94cb 0x2762231c39908c5 0xeb421249d983ea 0x29fe1c88a7e884b) (w 0x2f2a576c57f17ad 0xe545044aef875a 0x1e261d787889413 0x2f82578c57f183d))) (q (q (w 0x1af46174b238b06 0x2ebe2be8bea975b 0x25e5c6bb17c9 0x1b2c00046c98d92) (w 0x1b0e36180008d97 0x2362c6c50001 0x1c3c10040018d8e 0x1c3e38882008d8f)) (q (w 0x802388c7130401 0x1d441df42018e2a 0xefe3aa83be8e27 0x1122200c7610801) (w 0x200435b44498ece 0x1bee3f986fa8d6f 0x1002378c7e90de1 0x1f4437144018fd2)))) (q (q (q (w 0x1bd63d086f48dc7 0x1b9237ec7a10df9 0x1d3437b46e58e9a 0x1bfe3a686fe8def) (w 0x1d6a38ac7ef0f49 0x1fc4361474d8fde 0x1c4e3f887128d87 0x1b1236ec7e30db9)) (q (w 0x1f8c38746c58fc6 0x1d463f187528e1f 0x238dc7c90e35 0x1f2438840018f92) (w 0xefe3e483be8e23 0x1b22386c7970e19 0x1e5c3ab46c98f2e 0x1c7e3a5871e8ea7))) (q (q (w 0x52365c74b0d95 0x81c00a41f983f2 0x7fe0ff8014840f 0x520fdc1fb0029) (w 0x81400a41fd83fa 0x1d2e4348014840b 0x523aac8a70029 0x22b400a47579162)) (q (w 0x1d8642580148eb7 0x523b3c8ab0029 0x1c10a40159012 0x360068214800f) (w 0x852008c0110429 0xec42d84215912a 0x16be1d885ae8b63 0x16c22d9c3b10b65)))))) (q (q (q (q (q (w 0x16f42d745b18b7a 0x16ce2de85b28b5f 0x16da3cbc9091145 0x17142dd47a18772) (w 0x177e12485de8b77 0x8520ffc3b903fd 0x11544dc42159212 0x1d2e439874a8f4b)) (q (w 0x1d5a3aac90d0ea9 0x24543ad47579232 0x1d8642987608eb7 0x523b3c9110ecd) (w 0x163423140159026 0x1f260ec8a0888c7 0x2b023e8c58d180d 0x138c2d147e38b0a))) (q (q (w 0x140a3f7c4e50fd3 0x2a1c51e85370392 0x31623f8c7f91426 0xc6c46188b90cda) (w 0x10741af47f3804a 0x3162400c8bb06bf 0x22e42f586430c42 0x126440048099186)) (q (w 0x1c0fe484b88ee 0x20244644869801a 0x225623b849f1013 0x200623b848d1001) (w 0x2f1a451ca870ff1 0x22445d48a7883a 0x2672455c86b1016 0x9ea2f9c5f10be6)))) (q (q (q (w 0x1940c748ad80ca 0x1b2439648b186d2 0x1a6452284fe9213 0x26e62138470933b) (w 0x127c504c6b91191 0x2b060a581d2948b 0x231c23b884b1011 0x20265d388bd0fe6)) (q (w 0x286645c88c31431 0x2f1e1bd81710375 0x168c45a84ed0d9d 0x230c1e988b30722) (w 0x168a5ebca191172 0xb9453c4bd989da 0x138c28f8679105a 0x1dbc5ec88090b42))) (q (q (w 0x2f5c36c87fd0f96 0x22cc46285b71432 0x2e9c45c88c307a6 0x12cc33c48098fe6) (w 0x10741ac853705ca 0x1dac45d86d7150e 0x30b442584990ee6 0xe2c45a884d02b6)) (q (w 0x1a0c354836f06fa 0x1acc35c88c91436 0x231c45e8ba71012 0xf4c3f985b7118a) (w 0xbfa3b5c8b91186 0x19e41c2837d01b6 0x150c34186a90ee7 0xf4c3b584c90ab6))))) (q (q (q (q (w 0x1fcc45c85b71186 0x230c45c8a1a8ed7 0x140419b85d49013 0x17ac1ed8a3d16b2) (w 0x200446488bb0eda 0x1694282849f091a 0x118a19bc8b31712 0x20042d2476d82a2)) (q (w 0x202419b87fd0ede 0x22f45d3876b118a 0x2d8a19bc7f3118e 0x1ae446487f38c6e) (w 0x20063b588c3148a 0x230c45c877f13d5 0x1e0c44a48099166 0x12342a08ba10cda))) (q (q (w 0x16942ae88090896 0x1dac40083370aba 0x2b044354337918a 0x271c3b48bdf0a6a) (w 0xa7c31d476b883a 0x30fc400c6a90f07 0xf741eb874e9013 0x22560b781d29097)) (q (w 0x1ea2522c3870749 0x15cc5e04bd78d96 0x2f86365877897b3 0x3400880071541) (w 0xd341a582d717cb 0x2fae46183a3074a 0x652603c14b15ed 0xdf43554c1f800a)))) (q (q (q (w 0x30be1a08c4a9847 0xcda61fc44b0a81 0x12642d243378d16 0x31161b783a49887) (w 0x14cc625ca8909fd 0x2676084899c98ab 0x315e0018a9708e5 0x2bc1d24c5b8872)) (q (w 0xe8a62ec37b037a 0x188459a4c5f93c6 0x318627386a8966b 0x14da631c2b71405) (w 0x42427f4c65950e 0x31a650c85a298cf 0x14da635cc0309fd 0xd1c4ce4c6d80a6))) (q (q (w 0x1aa2637c8b3133b 0x41c5674a2d945a 0x17dc02e82830186 0xd6c1ac853709fe) (w 0x2a1c60d86470c86 0x1fe44e387cb0e7a 0x213445a815b0db2 0x22dc460838b06fa)) (q (w 0x31bc33f88c9110e 0x1a94310836f097e 0x30b423b8a2d0d52 0x20b427685051432) (w 0x230c1e98c690a3e 0x17619b88cb1172 0x28b23dcc6cb0f71 0x230c1e984ed1432))))))))) (q (q (q (q (q (q (q (q (w 0x31943fc4a2d9172 0x213445a841d02b6 0x18b41c5837d118e 0x126445d86a50d52) (w 0x12fc2768a19185a 0x232c45c88c307a6 0x1746348a2d066e 0x28b65eb85ae80bb)) (q (w 0x138c2a1877f1165 0x22e446183d318d2 0x1dfe02e88bd1432 0x2bfa4d5c9ab09f9) (w 0x14fc2384bd787aa 0x1540118ace98cb 0x17dc17982e90506 0x191c1ac835b08d2))) (q (q (w 0x1f2c36b89fb0c86 0x22d436c86b7138e 0x1a941b7837d0c42 0x221c45b88c11766) (w 0x105c45d8c131192 0xa0e2a1814b0a82 0x29e25dec1df1779 0x61c45a88b305de)) (q (w 0x202c5de8c1390d6 0x1adc4dd85a50936 0xa0e2a1814b0506 0x22ec2d28bf51825) (w 0x20b41418c430a86 0x31a4271851f09da 0xf4c02e88bd0efe 0x232c50c88b91186)))) (q (q (q (w 0x93c61b405d866e 0xbc34685e70c06 0x169424c846b03aa 0xa0e5d08a95066e) (w 0x2a82235cae903a9 0x2a6c0c085bb0506 0x2e842a08543187a 0x168c2718ba7152a)) (q (w 0x230c1e9833700ba 0x31aa02eca191172 0x1922141c78b147a 0xd0434783a7056e) (w 0xe8c14b82e28d1f 0x1a3c34d477f874e 0x1f9434a87cb0fca 0x6140c08aa08d1f))) (q (q (w 0xb5c1bc83a49433 0x1b2c3af83e2952b 0x200640086a48ebf 0x17b25d0c3270d55) (w 0xadc1d24bbd864e 0x22d41c888b297eb 0x1a945de86aa9827 0x30f602a8788977b)) (q (w 0x18aa634c44d0c31 0x31ae3078609050e 0x1aaa5f2c8c317c9 0x22ca605c5491816) (w 0x22ec465868b1832 0x2bbc63686ca9833 0x31be1c586aa98db 0x12044c74c718c42))))) (q (q (q (q (w 0x17e612085f898e7 0x16b432f89910d2a 0x31ac63aca1312f6 0x1c4c3a887b70f8a) (w 0x2d4420e88a70976 0x43c63644bb8ff2 0xf5c1ee87591166 0x230425f84fd09fe)) (q (w 0x152c2a68887116e 0x1fe45438a13147a 0x195a635c8bb117e 0x231c636c62d05c2) (w 0x11e424184bb1016 0x27dc2cb847708fe 0x232445b88c1138e 0x22fc60c8c6b18e6))) (q (q (w 0xf4a25dc8bd1176 0x2f9260cc5770af2 0x31ae1c283a7069a 0x12ee45f850d0975) (w 0x2e6a63bc6cd0f8d 0xb645f24b9b89d6 0x2e6c5de4c7985be 0x164422f84ba98f7)) (q (w 0xb841d244bb8a4e 0x213463fc38b18fb 0x32060f581e71016 0x2f92641c5af0cc9) (w 0x194a642c34d0696 0x1952643c4070806 0x1402644c657081a 0x1862645c3dd003e)))) (q (q (q (w 0xc4434045b58b6a 0xea2646c6950d36 0x1a2c46243a98716 0x1a2c4654c8f9196) (w 0x18b430688c69923 0x23c3654c938c42 0x18dc5e64c958eb2 0x325e22f88b90c5a)) (q (w 0x8ec00c83330449 0x17c420085d50d36 0x230438d83bf08fe 0x8ee4bd8b59116e) (w 0x22f2199c34115cd 0x13f42598549192e 0x10061ed8a13147a 0x1c6e221843f08d1))) (q (q (w 0x194c32a8c790959 0x17a45de83c9079a 0x1a9433d83270d2a 0x7c36543278d56) (w 0xc9a63cc46900ae 0x1ddc2638c998cba 0x314200871b0476 0x27ec27e850109ae)) (q (w 0x284c4e38a3d12f6 0x12ec2c8845f07b6 0x2f9211dc50d0a92 0x17a42fe8695168e) (w 0x202c2a482e10cb2 0x2d1e19788b28803 0x135c568866709fe 0x18e42004c9b8cfa)))))) (q (q (q (q (q (w 0x11dc509897b118a 0x140406284c68803 0x120c2004c9d89fa 0x22ca200c23b0a1a) (w 0x31ac5f54c9f821e 0x20b40f4880b05c2 0x130c63c4c6b9902 0x1d441eb84fd0a02)) (q (w 0xf5e2ac87930f2a 0x22dc4608c8f1936 0x25ec55d8a3d110e 0x18e463589fb1426) (w 0x1e564e389f70b3a 0x1ee626187b918e9 0x71c4358173039d 0x326e27f8c7581fa))) (q (q (w 0x182402a8c8f0f72 0xeec21f8c8b1926 0x231c635884d0f2a 0x221c45b86390c5a) (w 0x284c51e863d117a 0x167431087f916a2 0x1de23cac9c713ee 0x140406284c718f2)) (q (w 0x10043ca47b989fa 0x100611d850d0976 0x323a3cacadd10d5 0x15242c8845f1932) (w 0x284c4bd823b0a1a 0x17e434c423b8802 0x100638987b70d2a 0x17e61c282db17c9)))) (q (q (q (w 0x202c50e83a3074e 0xadc1d4471383d2 0x21341eb84470c8e 0x22dc46083410e26) (w 0x1ede2408549110e 0x80441682811909 0xf5c3a981e70e26 0x152444388b71182)) (q (w 0x198419d88b287af 0x155c4268c7509fe 0x32642fa83d69933 0x264434d867f0bee) (w 0x1adc39c88bd0f6e 0x27ec509897b147a 0x27dc2ce87fd0f9e 0x23246488481138e))) (q (q (w 0xf5e25d850d0476 0x15663a887930ab1 0x1ee21ebc3d71189 0x261c3fb84fd0cbe) (w 0x22dc1eb85cd07b6 0x120428684bb110e 0x27ec509897b147a 0xf5e11d88c9138e)) (q (w 0x213232fcb470ccd 0xf5c2aa84d71936 0x271c51e89f70b3a 0x8ec46484811426) (w 0x8ee25d88bd0a1a 0xf5e317842b0c31 0x20b23c9c2e1074d 0x1ede0f38713190a))))) (q (q (q (q (w 0x190c32484470c51 0xe0445a46298bd6 0x19ec36586a904c2 0x22dc46084010eb2) (w 0x197c5684401910e 0x183464f84010cfa 0x13fc1ed83dd08c2 0x2f3442684b309fa)) (q (w 0x18e431b88c718d6 0x11e419386210c5a 0x2d444fb859708fe 0x2f0c51e8abb12f6) (w 0x22e450987f9138e 0x12ec45e859108be 0x197411d8c731192 0x31ac16c8a68864f))) (q (q (w 0x120c405856b109a 0x271c5e189f70b2e 0x232425d88bd064e 0x213216cc23b18e6) (w 0x1a92193c71318ea 0xd044c8867b192e 0x13f428084b3064e 0x28f45e18c8f07b6)) (q (w 0xc9e63988c91426 0x2134635838917d5 0x320441683270ad6 0x31cc46482d91786) (w 0x143411d84bb117a 0xb661be836a8477 0xc0a193cc010b31 0xdb41b584018632)))) (q (q (q (w 0x258c1de8c8c88c3 0xc4436687c70fc2 0x261c34d828b047a 0x1e6c3e7897b0c92) (w 0x17ac2cb8bad0f3a 0x102c20889e6877b 0x1f7c4bd8c8c8977 0x152c31487530f9a)) (q (w 0xef62f583bd0a9a 0x197e2a280dd09a1 0xf342ae842b181e 0x1c4e5c285a48cfb) (w 0x14023cec3db09f9 0x184c33c47e187b6 0x51c54981488fef 0xf345de4a938746))) (q (q (w 0x2e5c2d2805d08aa 0x2eb625d89f8968f 0x140c28483dd15dd 0x21ac0e880fd09fe) (w 0x14c40a5815102aa 0x1fe451e8a870a66 0x221c46084bf1426 0x157c42688bd07e2)) (q (w 0x2d1c2a48a1b0aea 0x8ec45f88c31172 0x10dc2a241559196 0x134400580dd168f) (w 0x17ec2dc4c01979a 0x309e31689e7184e 0x74446280fd0fc1 0x2f7c0a5886b0d16))))))) (q (q (q (q (q (q (w 0x1fe451e8a870a6a 0x1414463841d1426 0x21342a489f9175a 0x2e5c2af88bd0aea) (w 0x8ec45f8155066e 0x10643e189628fc3 0xf6c2d984690e2a 0x23140aa865d189e)) (q (w 0x17ac32186490516 0x11dc3b5868b118a 0x15d442685490b4e 0xcdc5cb855f117a) (w 0x1dbc11d88bf02aa 0x1f8446487fd0f9e 0x41c38f822497bf 0x14043d48349068e))) (q (q (w 0xf6c2d9869b0baa 0x1a2c4628c4f0bd6 0x28f40aa865d0c0a 0x2324509897b16b2) (w 0x8943b588c6844b 0x2f7c2828521105a 0x22f42ba884d0a92 0x55419b8b970abe)) (q (w 0x5563f0823b117e 0x51c0a480cd01f5 0x3ee15b8abc819b 0x8962b4856507a5) (w 0x1dc211dc29d016d 0x2c322b4c84d02e6 0x150c2a284b3082e 0x1dae50e87b68e3f)))) (q (q (q (w 0x1dc6275845312cd 0x15023dbc62f0ca5 0x10ac5f6465f8cbe 0xdac06d83028fc3) (w 0x1a242d2496786ce 0xe3c3554b0d8cbe 0xf3402e4bdf8c6a 0x2e144f3405d8792)) (q (w 0x31ae1c78be4989f 0x2f7c4264c75871a 0x1962647c5490a9e 0x12fc3ce4c9188ee) (w 0x1ede5c287b68f3b 0x72a3cec7ff0f39 0x113c2a047ff8202 0x114c1e94c9788b2))) (q (q (w 0x326e03b80b09933 0x1b1a64fc6390d4d 0x10b42384ca18e2a 0x269c271865e9947) (w 0x70c0a58c24994b 0x1da427f853301fa 0x15a44354c259836 0x269a2b4c1e103ce)) (q (w 0x30945e14ca789c6 0x197a612c4bf138e 0x10a41e94ca9884e 0xeee1dd83e29957) (w 0x1a9a656c29504ed 0x143c6334caf8c6a 0x32c61e68ca898cf 0xf8a659c7d30c8d))))) (q (q (q (q (w 0x9e27f84fd004e 0x32d61e986331779 0x18b425d8b9b0a45 0x329e2758ca6996f) (w 0x26ae4d384b31355 0x10b44d38c650a89 0x26ae21689aa9973 0x2f924c0c9810b31)) (q (w 0xb542fc4cbb870a 0x32ea2fcc3a70746 0xf242bd4cbb8712 0x32fe1be8c5e997b) (w 0xcea4b4c42d12d1 0xd042fc4cc18cc2 0x17e664285f89987 0x17dc33f82010502))) (q (q (w 0x2b4434d86990ea6 0x121c244880b1986 0x15a42cb882d0916 0x2f0c3cc87e5117a) (w 0x230446486d9184a 0x32ea612c887116e 0xd041d18c859872 0x32166428bea998b)) (q (w 0x165c6408477105a 0x232c61289930b32 0x11ca4c9c8bf0a1a 0x11345af4c25880e) (w 0xcc61ea8330998f 0xe8c1d282d513c5 0x311c43549e386fa 0x25da623c0fd03aa)))) (q (q (q (w 0x123c57949778852 0x12ec5cd83d295e7 0xf3429144bb8c5a 0x19c0e94523878e) (w 0x276a665c4751993 0xc6417f4ccd822a 0x33462fe8bd2999f 0x2da2669c49d08e5)) (q (w 0x19cc3528619089a 0x22e4012831b0cda 0xf54280431b9186 0x1f945218473188e) (w 0x122c4058cc30d36 0x14340aa88bb08ee 0x1a2c46288c90bd6 0x2f0a339c50d131e))) (q (q (w 0xe2c5f5498f8a1a 0x320441681e9109a 0x202c24e8c8496d3 0x263c640882d16d2) (w 0x55445d89930ce6 0x1d4c3ef4673917e 0x264e1ea89c0931f 0x16743cc8a431355)) (q (w 0x152465c8477117e 0x26ae0aa88bb0ce6 0x1672642c4cb0a85 0x32e636c87991382) (w 0x186430d843104ed 0x302e3168c8f1816 0x13f2647c5eb0ba5 0x1e6460d859d1326)))))) (q (q (q (q (q (w 0x55445d86d9138e 0x22f446584bf117e 0xf3431b8bbc99ab 0x22fc2868cd4977b) (w 0x335e23b899499ab 0x21ac50c83eb1971 0x22fc459870908c6 0x152425985430296)) (q (w 0x33540aa88bb0ce6 0x55423988ba8e13 0x22fc66b87090662 0x2322198c8bf0a1a) (w 0x17442f4863f0ca6 0x11dc239862107aa 0x2d445ac859d0c12 0x1b643fc8a130f32))) (q (q (w 0x269c20b88c70b5a 0x19cc2a488bf0a82 0x231466a81551176 0x3192384c8cb0662) (w 0x1f5c2ce871f08ee 0x1b643fc879916a2 0x335238fc8c70b5a 0x22fc384871f1356)) (q (w 0x22ec66a86730a92 0x232c19888c502aa 0xcc428688be8663 0x1a9422a87828663) (w 0x12544f347098d52 0x19c463a80250bfe 0x302c3168b190d56 0x962a7884d0a92)))) (q (q (q (w 0x16cc66189cb1829 0x11dc24587151016 0x23141f883bd14c6 0x94464868b0636) (w 0x221c45b88c10c0a 0xcc432e81551176 0x19cc45e854b0a9a 0x1fcc1e94025917e)) (q (w 0x315c1e684388637 0x1e7a1dec4710636 0x330c34d471f8cf6 0x1e0e56685eb1016) (w 0x14a408b8c3d1925 0xf5464384fd0a02 0x23241de83f108e6 0x2d442ce84770f06))) (q (q (w 0x1fe460d89f712f6 0x22cc46289c71426 0x230c45c80250d16 0x55445d88871182) (w 0x19cc45e854d0662 0x9645f850d117e 0x15021dec3cd0c75 0x1e0e2138a1f18ca)) (q (w 0x1e0a3cfc68b0661 0x1dcc2a1478388aa 0x2a841f384728ee7 0x31941e98545085e) (w 0x22e43b984c9099a 0x55445d87831186 0x22fc66b86a50d52 0x22e42db86730a92))))) (q (q (q (q (w 0x1e7c01283311356 0x943cf871e804b 0x19ec66289908e3f 0x1c7c579871f004a) (w 0x230c45c80250d06 0x9619881551176 0x2b34198c7d30c91 0x1434012471f8916)) (q (w 0x30e46354025917e 0x1e523b9cbeb0706 0x13fa3c1c80b03c6 0x1e7e6238795897e) (w 0xe8c1d2834d05c5 0x7ac4168a1d0716 0x306c3cf47d39016 0x22f44658595138e))) (q (q (w 0x1e7e45f80250ce6 0x17e64168a1d0bf1 0x1a6a3f9c4bf09f9 0x17ac66188879346) (w 0x22fc33980250b2a 0x1f4c464868b118a 0x213401285490f3e 0x22fc33988bd0a9e)) (q (w 0x32043b9882c8f3f 0x153c426879f093a 0x55445d8673117a 0x2da440588bf004a) (w 0x1dce45f80250f3e 0x943b985690bf1 0x1e0c45f86730a92 0x22fc3b9876b109a)))) (q (q (q (w 0x9601286730a92 0xcf22b4ca0706b5 0x286c65a45f98212 0x1dae50d85a48ce7) (w 0x55445d805d1429 0x2dc401288b91186 0x22ec012805d0326 0x169c45c88c302aa)) (q (w 0x22e4461805d0326 0x9601281551176 0x9202ec6bb117d 0x10443b541559412) (w 0x1aa23b5c8c31172 0x312c29847738d0a 0x1a2c2db86788f07 0x12cc25f88cb0f3f))) (q (q (w 0xc5c45981090f06 0x16942a4869d0746 0x2f6c65d8be5105a 0x18dc31c82dd083a) (w 0x279c3298659118e 0x230c45c85050ed6 0x1e0e34286a68ed7 0x22ec45e876b0b4d)) (q (w 0x1dae0aa802500ba 0x22429b828310d5 0x213445a841d02b6 0x12ec1c5837d118e) (w 0x141427684bf0d52 0x2e142b6849f1176 0x12ac40588c31172 0x168c25283371196)))))))) (q (q (q (q (q (q (q (w 0x5543b58b850ada 0x17445e88c31172 0x1b5c1ad405d804a 0xa0e39c833c82ab) (w 0x923b5c1090fc5 0x310c46447d38d76 0x22fc012805d0d72 0x12645b88a1b0fa6)) (q (w 0x230c45c86b91192 0x1f4c45f805d004a 0x17445c88c31422 0x2f3202ec7d3117e) (w 0x18dc31683d309c6 0x202e06f84d08fc7 0x174426c55f0b49 0x31ea45dc7d3117e))) (q (q (w 0x230c45c83370fc6 0x22ec2058a090abe 0x17401287d3117e 0x23242af8c42866f) (w 0xcdc35d86b9117e 0x168a19bc05d004a 0xcdc02e87d38abe 0x9601286bb117e)) (q (w 0x1a9a02ec3230745 0xc8c35343378536 0x122c6598acc8fc7 0x22ee12786029173) (w 0xd2434d48c18822 0x14ca1a4c6b30bee 0x5b452548c382b6 0x231e138836c918b)))) (q (q (q (w 0xaca464c08b1165 0x124421c49a3859e 0x95c158449188ea 0x23160b788c49357) (w 0x21b2503c09911a5 0x12742384a098132 0x5740b086ca942b 0x15cc2b783d29433)) (q (w 0x2fae0c3854696d3 0x292a605c0891019 0x305646d8011001a 0x2eba61ec56d0d55) (w 0x1c60a4c478a9e 0x4be076812e982b 0x234a2eec5dd055d 0xb4c1584c4b8112))) (q (q (w 0x3196138836a98af 0x133a635c18114d5 0x8cc15a4c7589c6 0x15c2124c81967e) (w 0x324e16882b2884b 0x1502652c42d1949 0xaca659c54501ba 0x138c2a14cb585a6)) (q (w 0x19e43464cb989d6 0x290c56145b78b6e 0x11d422584389587 0x15243544cbb88e6) (w 0x60c0bf8a4a9987 0x186c2278434998b 0x263c6464cd58c3e 0x305646d8c14931f))))) (q (q (q (q (w 0xe9a66bc49b0b49 0x336e16d8cd9869a 0xe0c66ec34b0745 0x291616a8a4499bf) (w 0x2d9a17ec2fd06d1 0x2d9e2388473089a 0x169c66b8ce1985a 0x33961c183a299c7)) (q (w 0x1752673c5e50465 0x6fa4cbc69b132e 0x482067c1bd019e 0x25ec4c34ce98062) (w 0x33b611582ae99d7 0x33be1bc83771829 0x33c61b580db06cd 0x6e40dd829d00f1))) (q (q (w 0x2384242880c99e7 0x3545b58a4a99eb 0xd2c1a68c1499ef 0x33ee1f283d299f3) (w 0x11ec23484410c85 0x25bc3e587b313f6 0x25be168865688f7 0x150a67ec1e9108d)) (q (w 0x28c43584cff94aa 0xb1c55446b1843e 0x112c2564a318412 0x340e06b81fc9a03) (w 0x151c2a284e51931 0x341e1428ace9a0b 0xac2684c26f08c1 0x7e415a4d0b85a2)))) (q (q (q (w 0x6145754d0d83f6 0x343e12583a295d7 0x32b430c4d1185c6 0x100c6824cad8c3e) (w 0x1d52682c47508e2 0x12cc3344d13843e 0x88410d8ace9a2b 0x346617786669a2f)) (q (w 0x199a258c4530961 0x1ca415446678fae 0x347617783389a37 0x1eb268fc08b1031) (w 0x122c4af4d2196a2 0x34960c08ad29a47 0x349e0b9856b0a89 0x1dec26884e50a89))) (q (q (w 0x96412e8ace8ef7 0xd6407380bd006e 0x4b45e4813106ae 0x1cdc39886f50e7a) (w 0x139426840378676 0x34a610f893c81cf 0x33fa3e0c3e70f81 0x33fa695c3d30992)) (q (w 0x29d41e4856318c2 0x2f7623b8bdc98c3 0x168c2d3856f0325 0x46408d889c99ff) (w 0xc406a8b789a5b 0x2e340ea81d308e6 0x36c0eb4d2f93fe 0x338e24d8ce29a63)))))) (q (q (q (q (q (w 0x285c33b4d338cee 0x34d65148b8d1202 0x28a4003801116f1 0x34de0ca81d296f3) (w 0x24dc34586b11749 0x2eac1a3803705de 0xe142828b7905ba 0x19dc35a8ba31422)) (q (w 0xdbc47f889b125a 0x215c5d481e5052e 0x2e344808d33102e 0x1ad43584b799452) (w 0x4241be8b788d63 0xe9c6028d351752 0x2de62c28a270746 0x338633b877119c1))) (q (q (w 0x12640c9863b1735 0x2e2c55b8ce10b4a 0x28a433b8a171422 0x13ac5b34ce1971a) (w 0x24046704b678ee2 0x794177803699c3 0xdbc1be88571746 0x13b427786a9140a)) (q (w 0x19dc35a81930b3e 0x226c4968b8d1452 0x34bc282890111fe 0x1ac45d2868b126e) (w 0x42425d80791756 0x2ea45c58ab70a0a 0x205c6708a171422 0x28a433b8a271a66)))) (q (q (q (w 0xd042c28901171a 0x101c54b403796f2 0x23fe56d81d48d63 0xde4ff8037024e) (w 0x20da5bcc405152d 0xde2c280371a6a 0x2a5c670c5e50569 0x34b408d8ccb00ca)) (q (w 0xdc5d381d303aa 0x19dc249858513fe 0x1cec1ad4493971a 0x179c1a3836f174a) (w 0x141427788c1037e 0x34dc03c856f0b46 0x9c413586171746 0xacc23a8cbb04ae))) (q (q (w 0x289c0178031056a 0x124c5d488ff113a 0x74c06a814b0d6a 0x27fc01b8ba703aa) (w 0x24040c9848d0936 0x12645d58a290b0a 0x227201bcb8d0cee 0xdc2398b6b0062)) (q (w 0x16140ea81d301aa 0x2b3a01bcb8d13fe 0x18ea036c06d00e2 0x1aa41b382950ae2) (w 0x113c30f44938d4e 0x22c411473b8c36 0x26440348c1924e 0x21c40a48ff8116))))) (q (q (q (q (w 0x1922513c8ff10ea 0xe5c4364acf890a 0x26443c4ba38736 0x2e9e69488d6974b) (w 0x21525d4c11509fd 0x2eae4748875029e 0x23dc441814f10c5 0x34be318861a9a53)) (q (w 0x1ada5fdc6bd17f5 0xfbc29a47d98fb2 0xfbe35a86b30a9e 0x98e13186c90e41) (w 0x1d5a699c2cf1049 0x34d64a9800d000e 0x34e616482c3000d 0x34ee16482c31a69))) (q (q (w 0x3400381fb055d 0x3400381f9042a 0x340038a0c9a7b 0x7e41574d3f91e2) (w 0x85469e4d4183f6 0x23ac1c888d49a7b 0x2806500886c9a87 0x22ca526c3971499)) (q (w 0x2236526888d0726 0x351600389d110f9 0x351455382151a81 0x21f2553cc150732) (w 0xe64553801114da 0x14345d74aa7982a 0xd2c5648aa69a83 0xe5c5f24aa7869a)))) (q (q (q (w 0x2a9c1d28cef06f2 0xe92553c34d0696 0x2332446caa7111a 0xac26a2c399072a) (w 0xe9467c8d478522 0x351c1d24d49911a 0x35360088d3e9a97 0x35241c888f11a96)) (q (w 0xd341a58aa7111a 0x33e416188b2911b 0xd9a553c3910726 0x7f60c181fb03fa) (w 0x7f26a4c41d07dd 0x85453681d313a2 0x443a541fd8586 0x7f443e8d39001a))) (q (q (w 0xd2c1618c150732 0x2a9c448839d069a 0x2e8c3fd41fd911a 0x352e33786a68ff7) (w 0xdac0c189d11541 0x2f941478a6d0ff6 0x27446624aa18ff6 0xe5c67c828f06d6)) (q (w 0x22440fe87fb1542 0xd2c446839d154e 0x60c1b541fd869a 0x22466a28a00911b) (w 0x1d2a550c0111a79 0x4443e8007001a 0x13c42f64aa790fa 0xaca5f2c6ab0d4e))))))) (q (q (q (q (q (q (w 0x353e1258d3d848a 0xfbe20e848307dd 0xd9a4c0c9810d31 0x9141574d51863e) (w 0x12fc6a04d538496 0xdfc4b34d418d66 0x355e27284ce9aab 0xa54537ca6f0bd9)) (q (w 0xd8c1564d5993ca 0xad41358ae29ab7 0x354618b8d509abb 0x357e241848b124d) (w 0x23a25e5c48b1795 0x7ac5e54d618116 0x34fc1c88c149ac7 0x23b42a788509a7f))) (q (q (w 0x30541c888f09acb 0x18b432a4d678022 0x35ae3d485b09ad3 0x74a6b6c41d08d1) (w 0x115c0df4d6f9686 0x9f26b8c5730b4a 0x35ce0e98d5300ca 0x35d615883630749)) (q (w 0x10da6a4c4811a91 0x256a6bbc5471776 0x2554420893f1796 0x35e60c3836a9797) (w 0x23526bdc08b1019 0x235a45ec8bd072e 0x31526bec8bf072e 0xe5c4714c558d6a)))) (q (q (q (w 0x12cc25f86791196 0x35fc30986a69aff 0x330c62a4d81917a 0x22f441685131b02) (w 0x14d42f88aee905b 0x1df44cf8a870ba2 0x234c1ed85010f02 0x238c2da847511ba)) (q (w 0x13042d586130c2e 0x31546bf84bf096a 0x222c41785131986 0x9ec416839711b2) (w 0x52c56d80fd0d6a 0xc400b8187117a 0x2b1c1b380d50242 0x7f410783170646))) (q (q (w 0x16d40fe8aae8b6b 0x17c64bf87948b6b 0x7523bec5ad11b9 0x1ea2dac7fb0b6a) (w 0x115e05880b908ae 0x5022dac37d0b69 0x46c022814715aa 0x51e1be83a2808b)) (q (w 0x356c1d245b58b6a 0x1fee1bb83a28f03 0x20b620f84190f11 0x9c445ec4590c75) (w 0x25fe6a886a90d4e 0xb0c69c8aaf8646 0xdf43c083a305a2 0x27440ea883d005e))))) (q (q (q (q (w 0xe9a3c0c5b503a6 0xaca383c3a30e0e 0x7f43834ad58452 0xa8c1a88c55905e) (w 0x8bc15a4cc38b6a 0x21f43fd8d389ab7 0x360656a8aa69aff 0x20a40fe8d7f074d)) (q (w 0x16d43c08cc30732 0x330e0fe83a68f03 0xb2416187fb154d 0x16d441481fd1986) (w 0x1fec1cc8c548ff7 0x1fee2da82a306a2 0x343262ac2c90429 0xb241618377042a))) (q (q (w 0x16d452d83a70746 0x74a536c1fd14da 0x296c4154cc382fe 0x330c3c087fb14da) (w 0xe6460a47818ff6 0x116c03c47fb954e 0x26f222dc1b70376 0x9c430f4a5b8f7a)) (q (w 0x35fe01789bc94db 0x7fc30f83b51a19 0x257252dc27114b6 0x153c6a08bcb0d16) (w 0x24fa5e5c6b50b22 0x2ac41a08bcb0926 0x1e040f281270746 0xacc16782d11042)))) (q (q (q (w 0xbc15a836306ca 0x21843b3893303aa 0x52c5f885b514b6 0xd8e0e981870306) (w 0x1a9a1b2c1e707dd 0x119c30643ef8c42 0x1f2c5218ab30a02 0x121428983ef0c8e)) (q (w 0x296e40b89351236 0x1acc20e84850f75 0x1eec249891c8f77 0x181435a86b31172) (w 0xfbc2da82d1056e 0x16d4168849287df 0x249c1b289408927 0x14741f7436590c6))) (q (q (w 0x1eea1f7c78103d6 0xfbc48e86a70c42 0xb4415b878106ca 0x79c6a443658b6a) (w 0x201440c88151046 0x95c52d849306ca 0xc40178cbb056a 0x1ad435981d501fa)) (q (w 0x60c0a58bf10f02 0xd8c30281d3030e 0xc5c16882cf056e 0x34e41bb83a30646) (w 0xd3c0a343638b6a 0xd8c1098781024e 0x74c6ba85b50592 0x49c09041478b6a)))))) (q (q (q (q (q (w 0x1aa20a3c1470f02 0x51c0ea43639662 0x2b4c6bb41479986 0xacc2da43658016) (w 0xddc3fd83a7048a 0xfbe0a383a506f2 0x124e35388bd0d51 0xe8c13887818646)) (q (w 0xb243fd837719e2 0x16d41f782c305a2 0xd4438343ef828e 0x1eee1cc85b50546) (w 0x25fa45ec5491851 0xc8c10785b505a2 0xddc1d283770f76 0xe9469e8cee8f77))) (q (q (w 0xd4438383990b6a 0x1c1e1cc85b50546 0x1c1c16182c90ff5 0x1c1e0a385b50f76) (w 0x1eee1bb8aaf0745 0x25fe33c853b1aad 0xb0c16487bb0ff5 0x296e0a385b505a2)) (q (w 0x7ea557c22f0565 0x21cc133826f1b02 0x296c1d283770562 0x16d40a383ef0e0e) (w 0x128425383d2828f 0x128601782b287df 0xb1e16682c7154d 0x34ba166c4f11931)))) (q (q (q (w 0xf3425645b584d6 0x296e240859a895b 0x50a559c5eb0c89 0x293c2344ad38092) (w 0xdf41d04a4f89fa 0x18b45d08b189663 0x1a9c16686aa9743 0x2f2e31686a6859b)) (q (w 0xf4a614c41d0a69 0x5f42a14c998952 0x34be1c686a899df 0x182a69ec4110c05) (w 0x144c4ce4d4184be 0x352624d8470933b 0x26862d689a10ff9 0x20ba6bac5131061))) (q (q (w 0x360e1c88d818a26 0x20e26c2c40d0c05 0x20a26c3c50d0a26 0xf342574d898a3a) (w 0x6140fc4d8b8792 0x143c4204d8d8302 0x143c4a14d8f927e 0xe241d04d91908a)) (q (w 0x95c1564d938586 0x36561c88a56855b 0xb3c027c40f009d 0x168c1d38a930592) (w 0x22cc0fe89d10b4e 0xe441c985051b2a 0x9ac1584d839b06 0x360c1ca8a009b2b))))) (q (q (q (q (w 0x9cc158439586a2 0xf1c5ed89f89403 0xb7416b8aa69b07 0x36662558a269b2f) (w 0x1a2c4424d9b8932 0x367e12482b29b3b 0x7643ff4da1849e 0x15244e986468fff)) (q (w 0x120436c8c730f96 0xb7416b8c1493a7 0x238424088d29b47 0x369e031807a9b4b) (w 0x36a616a82db1829 0x21b26d5c56113d5 0xfbc1714dad976a 0x312c4064daf970a))) (q (q (w 0x46408d8a4a9897 0x1e41c181be9b63 0x22cc1598d5d1a72 0x35761a888db0726) (w 0x1e922ddc3b90b75 0x1c1c6a247a58536 0x339e0198ce68e0f 0x3042663c3b5198d)) (q (w 0x162460e4c118d06 0x21a600888688b13 0x1e525d4c58d1751 0x359c69f47958b0a) (w 0xd7e2c3835e983b 0x2f3252dc6bd14b5 0x161c3ce4d3f945e 0x98e0f982628f3b)))) (q (q (q (w 0x1eea630c3d118c1 0x82c02247bb841e 0xd960c08364808b 0x322a4d2c6b91349) (w 0x1af46394c8b8b16 0x309e1e08c2698e7 0x345a45cc6bd1171 0x16fc2f94d1783e2)) (q (w 0x293e2c58a4e8be7 0x1fc2600ca2f1801 0x1ae4347458f8b1e 0x1fc62c089d28d1f) (w 0x47e08f80050245 0x186430d80690869 0x21a610a88688247 0x319a4e9c6bd17dd))) (q (q (w 0x16143f9457f8afe 0x296e2c08a5a8fe7 0x3422518c2111461 0x140224bef8016) (w 0x319e2c08c72808b 0x309a453c587114d 0x1ae43144c27878e 0x1fc635e87f08c53)) (q (w 0x272639c2950c75 0x10e204ec6c50dc2 0x3532370c0670a7a 0x140c64d0991e2) (w 0x157c6594d458006 0x359e2f5868e9a9b 0xe143f1c7e30745 0x191c60e8db38c42)))))))))) (w 0x1acc15b82c30592 0xe441c988b30f96 0xdb586a2 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,95663820357678),(19,846849518089057878094476066888),(27,1785951),(34,6789163014883785252999),(37,7822338328240803946633),(39,941344690761965702),(46,16443211957),(48,792727552393306248),(54,16616688715103144019930474951534026758),(78,193138595101796551330933850118),(102,65289816507438526236926088),(103,990895282651816076),(115,133055739748498),(117,2028448957264014187371640995880978),(125,132506721296433),(143,10604445847),(145,8707921672962785788108),(151,381162111102365694651421744963710412275720),(163,1531967),(170,15975159623998677270554),(188,707150362641645626),(200,981886983952629915),(201,8412728724089973891266),(214,121508115734677),(252,873790146729820294),(253,873792345753075846),(254,12416393279),(255,124804368777350),(256,14905419600110310195234),(257,873791246241448070),(258,873793445264703622),(259,873797843311214726),(266,107214464712872),(274,8412710713539151020189),(275,10847144907794660253702),(280,95668787273862),(281,126455112851590),(285,936852638154465425),(289,126455582638231),(291,109962371203209),(305,163425616307353245215308726278),(306,10994736874783114616842),(308,96768768712843),(315,837765199746654346),(316,1053944579064430763),(317,1053937981860438154),(318,1053944578930204810),(319,1053944579064422538),(321,15975159621799385546774),(342,96768768655403),(355,8892141388779454971934),(357,96218610188433),(358,8707890138418337300668),(364,12550750362),(378,11289920813158069854226),(379,11289920815357093109778),(382,1094478076094660755),(383,102266662445202),(384,133053390684339),(385,133052988022930),(386,133053390676114),(397,72846267160992591403090114),(403,316941969976585270538791026710),(408,13023977838920633810992),(409,499769),(411,134153036505261),(420,13872460498570215497753),(431,12322906983029065515087),(432,15975159621249294188566),(433,14765490328),(434,1053962723153666195),(458,5973205051),(468,12349472925),(477,12027736546106740891654),(478,1080994218402029740),(479,14794739153262386675778),(491,1085496717980950733),(497,12027736546106405347334),(502,113263121064070),(503,8412728724089973784721),(512,133053592002706),(529,12175256455500821782538),(530,32039412254177977467813894),(538,981897982156300426),(539,1053955576194228362),(540,1053962173263995018),(548,124523344331401877609070604),(555,6494028618853308776584),(557,56825859908998741122744458),(560,1089973925570625682),(561,1288059732145463322),(565,114363102126215),(573,888879638002563292213115723846),(584,70730204169238078947467402),(585,1099010266178748588),(587,8412670175645416308881),(592,96768768532615),(598,8265100726655300206736),(600,8855446083207178027152),(605,8892389114799325806786),(611,12470512453668838203410),(615,119860996235410),(616,133055135768722),(657,15034163405),(684,247616118703174372530829410332),(692,12802319643320634392602),(703,1540284404378034201),(708,12765561280205473407007),(711,316940156145075436333457457183),(727,194620672491619),(728,194621209362531),(729,194621209395299),(730,1085496717980590253),(731,9003065076740997529778),(732,16242229475),(733,16242262243),(750,1049465718582927530),(751,15637995687),(758,134706416484532),(760,2596433184796368979650289248501782),(761,259998541189180248672323338274),(764,11437260579666835849241),(768,128108541313192),(769,131957033337000),(788,61146779980865764650456421484267634754),(789,1639371844329504812),(797,1080994218401956012),(807,129758143275051),(815,1089992070801293514),(819,1878064824006098994),(825,73148683083344132886298818),(827,1835103),(830,1090000317541212365),(832,1675403390463148084),(836,1026940026280878283),(839,1855545175863656528),(856,128108541304966),(859,237503102304318),(863,14351864145614343323654),(864,126457730384006),(865,14499438098204019736582),(866,14647012050793696149510),(867,14315123789751604543522),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,16376365243),(872,1896072624640409638),(873,121510733373599),(874,3514655),(875,3547451),(876,227057741840446),(878,3252489),(880,1053963822531436699),(881,3481873),(882,3547409),(884,3252501),(888,3449113),(890,3514649),(891,3547417),(893,3416349),(894,3514653),(895,3547421),(896,3383583),(899,516127),(900,1099010266179010769),(902,3318049),(903,14647165183078376472610),(904,14794739135668052885538),(905,8892357587952868163778),(906,3187043),(907,120960977199251),(909,12322848430735546228806),(911,2596428235151942711924780267995153),(915,3481903),(916,3547439),(917,3186995),(919,3383607),(921,2548015),(924,3547447),(925,129207784546474),(926,3416379),(930,1693417238075727897),(933,711649014735487006),(934,3187015),(935,2028448957264014187361744988487686),(936,14647165200672710262850),(937,14942313105852063088706),(938,1035908187906162790),(939,1089951383434608754),(940,15052993570294320398402),(941,1080944184179867760),(943,2068998919981883390543564107759622),(944,702641815480746012),(947,1053922586415644778),(948,3514715),(949,284754017687061764280986845209),(950,10551947467966671740957),(951,3481935),(952,1026942225639678146),(953,133605428265141),(954,3187027),(957,73148092670419289255329931),(958,1035891143395270710),(959,1080965077316993168),(960,8855491101059899105452),(961,133606502006965),(963,2892123),(964,247615513981974117185715519494),(967,38689094494810157191938074),(969,16174743697),(970,1540294300586934294),(971,125903880405126),(974,38689869442725882091921470),(975,9003105611336667119794),(976,15705358563),(978,130307833077937),(981,1540153),(983,1693455173307760744),(984,38689094629935189986885658),(987,596758131887771846590951170242),(988,3813882065134348640283395877810807422956617762),(989,131953946173615),(990,11208482951),(991,3039595),(992,132505044328583),(996,2213875024314985848857),(999,3481969),(1000,576509135513116703),(1001,15101288664),(1003,3416435),(1004,38689094494810157191938090),(1008,129207784661197),(1009,15839232181),(1011,102266997989522),(1012,123709823819987),(1015,15101239507),(1016,56823682922945777238523952),(1017,1540294300586934342),(1018,1026944424595751106),(1019,73753441181594520896553131),(1020,228707009282110),(1021,810742502202261567),(1022,233105055793214),(1023,708130114515642441191771029529),(1024,1099010266179010764),(1028,73753330487613782870368460),(1029,133055135768755),(1045,684627416971264024),(1046,247615513981987629636415406086),(1061,2028448958170856148560897942634506),(1062,15101288656),(1076,1026919683100868776),(1091,4722834908913844338744),(1092,134706416476306),(1094,846779545692659851),(1096,12483543103),(1098,10671595659),(1100,927821796849270862),(1102,981864992377716826),(1104,16376496315),(1105,190773858123838),(1107,38689574245281106435366974),(1109,927837191354318894),(1110,1053937981860438171),(1112,539798683541831705747122258066),(1116,279807093454717274161278091281),(1117,131957033337009),(1118,15100256345),(1120,1080977169931173935),(1121,104575551798932480008347677),(1122,716158662817660982),(1123,1058448728716075162),(1124,95662813659153),(1151,86871082917935),(1156,11326598117525976858630),(1200,8264925050529462878257),(1201,1639370194860736556),(1202,134706416525492),(1203,1089974476467503274),(1204,129207314800721),(1205,13893189833),(1206,1035907085977903135),(1207,132506990543023),(1208,16174776493),(1209,1035951067181686880),(1210,1080987066072694873),(1211,129206509478033),(1212,103366643826715),(1213,3449209),(1214,8264979067335235330075),(1215,73753441132047226266411154),(1216,316947712484917913868309037088),(1217,316944085707459063381567471641),(1218,316947712484917911668748910624),(1219,1693417239149863000),(1220,8486484160886587252763),(1221,2892063),(1222,316944085375273541672513093654),(1223,62476312232602078158415057810591645762),(1224,4722888952109372784696),(1225,13892198471),(1226,38689205319405182097276960),(1227,38689463614354610006196262),(1228,8855473062466563088465),(1229,8855148803293056737310),(1230,4722888952108970074137),(1231,3481959),(1232,316947410622438425180156444710),(1233,11745411217),(1234,4280153588489666625598),(1235,1058466873409683663),(1236,15839617219),(1237,11812593707),(1238,1053944579265749130),(1239,8412692695292820635842),(1240,113813212455110),(1241,289712427268365160154757873716),(1242,119310837670022),(1243,38689795660254835611516976),(1244,120410483581133),(1245,3547423),(1246,129205167055014),(1247,91277699689437103546294314),(1248,13893156945),(1249,8855419025868775497821),(1250,10671595667),(1251,235304079048766),(1252,38689094494807957900247062),(1253,13960339527),(1254,10671546515),(1255,1302675),(1256,10671562887),(1257,13577312604388663763017),(1258,8965991420966902775942),(1259,123708951281809),(1260,282280554095039643588122443794),(1261,10551947470165694996502),(1262,316946806196426614562297086022),(1263,132502896615594),(1264,132506923163821),(1265,12550611089),(1266,16375980203),(1267,132506923630800),(1268,120956816408716),(1269,8412728728488691384474),(1270,132506923581642),(1271,1441849),(1272,123709018415257),(1273,68917073748282960456048834),(1274,132506252411087),(1275,3514721),(1276,132506252411081),(1277,3514703),(1278,3449143),(1279,14631026783),(1280,129204428857483),(1281,12617908281),(1282,123705595429004),(1283,113253321924639),(1284,86866720636975),(1285,1008886590141939808),(1286,837749804301860922),(1287,6862904954082770862138),(1288,1026944424595808450),(1289,230906032537662),(1290,132505044336785),(1291,1026944423991722137),(1292,123615100291544634567647238),(1293,1026944424931295426),(1294,1802413),(1295,120410416455834),(1296,1013431422461624398),(1297,13825720415),(1298,878304192523108507),(1299,113260302041135),(1300,15369715807),(1301,132503769120937),(1302,262474119589653374185372729350),(1303,14765744323),(1304,1085497268004839597),(1305,1085497268072218825),(1306,2810167),(1307,10588710352276196474902),(1308,1876188),(1309,8302021240798932779202),(1310,3449175),(1311,2810143),(1312,28413003703182971120115738),(1313,3383639),(1314,11611119761),(1315,10588710352276196573206),(1316,86871821705350),(1317,80273610948662),(1318,102266258841655),(1319,3246996296128092782662),(1320,12617900205),(1321,1433773),(1322,1026942225773822146),(1323,15033114678),(1324,2892119),(1325,12987016787981905813536),(1326,123705326420022),(1327,1008905283852566574),(1328,1013430877135847578),(1329,14315123807345938333762),(1330,12483715218),(1331,1876156),(1332,1441965),(1333,87421510426771),(1334,1058470170803527855),(1335,1103514965451964596),(1336,102816686686381),(1337,12550815898),(1338,14698438810),(1339,102815008735371),(1340,4722789855323169898521),(1341,132503769120943),(1342,2580791),(1343,18136064257745605194104854),(1344,1094504467595583658),(1345,3383631),(1346,1013431426219900982),(1347,3416411),(1348,2842967),(1349,123155906568222),(1350,1085491220087185486),(1351,15033442358),(1352,1974445),(1353,995414277253963912),(1354,16174768301),(1355,126457260597382),(1356,15369224287),(1357,990912328639307915),(1358,1612350795918393382),(1359,108207716004290062392279070),(1360,8412526042313250930856),(1361,8633787858466026315806),(1362,126458870636646),(1363,810742502202261534),(1364,8892393619499202773160),(1365,16107962497),(1366,132505715417264),(1367,127005405601927),(1368,134702792384664),(1369,13577380161132188983344),(1370,127007553347719),(1371,12416557208),(1372,11745411121),(1373,3449203),(1374,132506721845357),(1375,1035947767102824487),(1376,1302555),(1377,1544805047912300600),(1378,14698373279),(1379,102816753819802),(1380,102816149790893),(1381,8633918497494601515146),(1382,106389641527148872540094481),(1383,111225898279992691517685777),(1384,13872528067409711112248),(1385,7969898747490334834833),(1386,96768768680071),(1387,977373487780929670),(1388,1630414672786972770),(1389,10201784459),(1390,14698143901),(1391,2941243),(1392,11437260579115939078166),(1393,1053944579131490442),(1394,120407194796171),(1395,1507389),(1396,114363102060679),(1397,8265127720761850642528),(1398,38689205292379185615208470),(1399,2028466290842674116885172300431366),(1400,38689205310397982842601494),(1401,8892357580805304344770),(1402,92918464479368),(1403,10671570967),(1404,13208332681418425950255),(1405,127008828416202),(1406,129207784136843),(1407,129207314800838),(1408,72846488503903778604712080),(1409,8412728727938734350530),(1410,1085491220020134095),(1411,111225898279992692725637137),(1412,13872528066311206142008),(1413,132506923581610),(1414,73148424815413553761296596),(1415,129205167063215),(1416,12550815914),(1417,8264979077780931534899),(1418,16376365117),(1419,14764908605),(1420,134156593750236),(1421,13651108582383788974135),(1422,11476918411),(1423,8412701701392228221122),(1424,1058466323049865370),(1425,2596388616234354967852985130106902),(1426,120958897004723),(1427,102816283861146),(1428,1008885487811026975),(1429,14765490293),(1430,12617424989),(1431,990912328639144083),(1432,12550865072),(1433,3481963),(1434,13577871088677286715472),(1435,15839494325),(1436,11437733460926311882774),(1437,12685009069),(1438,127007553347785),(1439,11745444009),(1440,96218408771723),(1441,1053944579131490459),(1442,1062970470956474549),(1443,70730278001249820706291850),(1444,94904919870141509616984090),(1445,873778601320824878),(1446,13355929156954310008879),(1447,267427389981714209783853473818),(1448,3416427),(1449,2974007),(1450,15839232117),(1451,133605361361098),(1452,3449191),(1453,1612350795918622790),(1454,8412728729038447247554),(1455,8412710712439907877058),(1456,96768768565387),(1457,8892393619499203035336),(1458,9039931536143424225474),(1459,1026942225639661762),(1460,8412728729037172129949),(1461,114363102093451),(1462,129204361674891),(1463,1914089222441615402),(1464,119310971953353),(1465,123709018464457),(1466,1695939),(1467,1085491219147604166),(1468,126458401448070),(1469,1507377),(1470,1482928),(1471,131953543463056),(1472,16616688732438838669006218255830958086),(1473,12617941144),(1474,8892357587952331268290),(1475,14698143883),(1476,15101264077),(1477,15101173912),(1478,14631419999),(1479,10671579283),(1480,15369617503),(1481,927821796849270879),(1482,1507501),(1483,15101296841),(1484,15101288649),(1485,15839469781),(1486,990912329109119178),(1487,13826023519),(1488,132506923532469),(1489,10603716655),(1490,1008893184392683567),(1491,1035951066040360999),(1492,1540279456575709215),(1493,7600896314770914394139),(1494,132506923573449),(1495,316941969902793790644325449754),(1496,1058466322915647686),(1497,134155519877308),(1498,95667175735327),(1499,11745443985),(1500,86745150360733360006561824),(1501,120410617782426),(1502,133057081999565),(1503,2842911),(1504,123709823754385),(1505,38689205319407381657403424),(1506,16175145129),(1507,990894733030301844),(1508,84628054184646193696653329),(1509,134156593750204),(1510,70730278001252019864174786),(1511,986391685037965471),(1512,71032767710572707816292511),(1513,132506990739625),(1514,109413823348873),(1515,129207314800711),(1516,123708816728209),(1517,8412728726838417309849),(1518,132502963167313),(1519,129207381631133),(1520,12507189738243388162054),(1521,86441664356061815668711446),(1522,133056746193076),(1523,5756068777307792465944),(1524,13960339531),(1525,986403780672577695),(1526,129207784546506),(1527,1089973925906169995),(1528,12550660253),(1529,12654745688531666354198),(1530,1540145),(1531,38689094494794762149904406),(1532,94904034426425421198606367),(1533,13577312604388730871887),(1534,871548476862227118711013711904),(1535,12349415569),(1536,73148646153823889913397452),(1537,1302551),(1538,1507485),(1539,10670530583),(1540,316941063171404971189557518358),(1541,79170139242527),(1542,129206576603275),(1543,1058469622188753101),(1544,133606502260949),(1545,102266258841646),(1546,98967590600758),(1547,132506252337354),(1548,1026942224498704541),(1549,3514711),(1550,837768498281513023),(1551,8043618171440365387911),(1552,38689094494809606832078874),(1553,15839494331),(1554,128107064975561),(1555,73148904475794366233428169),(1556,104576031423286146071388186),(1557,129207784169611),(1558,15101239504),(1559,11811659833),(1560,16174776489),(1561,62871669684270893469147274),(1562,10671538203),(1563,15637807273),(1564,16174940329),(1565,8670983144970466771151),(1566,129757473317052),(1567,990912328639324365),(1568,133606502310101),(1569,132506252443855),(1570,1441853),(1571,316941969865886788396133883930),(1572,38689205319407381120532512),(1573,113259361779743),(1574,16175169705),(1575,72846451646456524242059458),(1576,594278926340751841986398519431),(1577,98416962257043),(1578,878300895263449260),(1579,132502896590993),(1580,9003074082841747325122),(1581,579425459663903088503338655944),(1582,8117508747569197695121),(1583,103366643777689),(1584,120410818969754),(1585,12616933425),(1586,1058449279075868826),(1587,4169401060405654708286),(1588,1062978719844114637),(1589,120407194804371),(1590,132506923434129),(1591,15839494301),(1592,14765236333),(1593,1080994218401956011),(1594,119861331779730),(1595,13466573562360965169186),(1596,67963555842068352477073370509482319890),(1597,133056746455257),(1598,16174776465),(1599,16174522513),(1600,126455582638214),(1601,111838699131638170830815282),(1602,990912328840200339),(1603,132506990485703),(1604,132506990485680),(1605,188022394576903),(1606,113652751997889413775032404),(1607,1612350795918622758),(1608,132506721845329),(1609,16174669990),(1610,16617053865335653605904364094353457158),(1611,130306826453197),(1612,72846193301957052991029393),(1613,792728652710289544),(1614,846853145309238580850943754310),(1615,134156593365165),(1616,13097638680886774136866),(1617,129207314809039),(1618,8929282598548832723151),(1619,1058466323519676623),(1620,8929215044004196507853),(1621,71032804572534009650282690),(1622,8670987639222433071242),(1623,134156190711981),(1624,1089992070801252557),(1625,120960977551507),(1626,132502896558225),(1627,132506923565273),(1628,120411087610010),(1629,1053962173465280650),(1630,8265136760399987286172),(1631,12550766745),(1632,767558189680284468151704805398),(1633,12550660243),(1634,842260551895662646),(1635,1026942225639629000),(1636,13624402059),(1637,113812742332555),(1638,10551947470167238508575),(1639,103916332540050),(1640,132506990731433),(1641,132505044304017),(1642,8670987648019868237962),(1643,123709823770769),(1644,11812544665),(1645,11342651537),(1646,12617949337),(1647,12147990681),(1648,127006949105834),(1649,1026944423991722129),(1650,12349513885),(1651,13356040359),(1652,109411608748178),(1653,1896079222381535320),(1654,1040428282691272873),(1655,990912328639144093),(1656,103366643761299),(1657,66498447057536491931697290),(1658,1080943080842584118),(1659,7674777865008324853814),(1660,101716369547318),(1661,69823878752919380542677186),(1662,5829873742162616893457),(1663,8412728726288862822557),(1664,8265082710607321956496),(1665,873796744135131270),(1666,8412701699742960730266),(1667,16616688737389691836617105506075492358),(1668,837768498281513018),(1669,16174669994),(1670,873794544776331398),(1671,12617916585),(1672,8855283929428987838608),(1673,69518621698681120282239015),(1674,1666447868322136114),(1675,2089335797133173826439968242941962),(1676,13651113095329265180727),(1677,15975159617400802197542),(1678,93695994050526330485137446),(1679,1008885487811289135),(1680,2974055),(1681,8929305058264664907793),(1682,120410684514451),(1683,120410080534685),(1684,8855274911783164182555),(1685,73450656243286815922471066),(1686,8043496572600890507354),(1687,134155184021661),(1688,98416962224275),(1689,1089968428347703312),(1690,8929034874177625145458),(1691,8043618173089700003978),(1692,1026919682966675591),(1693,8929034876926873976946),(1694,131957033476264),(1695,8634067138824709456076),(1696,13355929156955920621615),(1697,119859250413631),(1698,837756402579759239),(1699,103915661418669),(1700,123708951314577),(1701,133606502006963),(1702,123709756620947),(1703,12416573609),(1704,102816753819818),(1705,101716571013289),(1706,1089973926241869994),(1707,121510666330258),(1708,1089974475997683883),(1709,127005338452103),(1710,299482381571587115316610211007032868692022),(1711,1080977166776803345),(1712,927843781712404497),(1713,34155954870293303012827153),(1714,8264979100320718872634),(1715,1855545175796547664),(1716,132506923630768),(1717,224308023312483),(1718,100949253964441708053258310),(1719,1053944579131490463),(1720,1013422628717961364),(1721,70729023469513376548593823),(1722,102264782659642),(1723,8634062630277010899082),(1724,986391685037899935),(1725,79170139242543),(1726,123156980039743),(1727,1058448728514551943),(1728,10201276470),(1729,8892357587951592947865),(1730,131957033410728),(1731,15033630809),(1732,711652310518538270),(1733,1080981022584717456),(1734,8080547694432385982598),(1735,1053965468308422745),(1736,1089994265327452249),(1737,12349464749),(1738,129204428857517),(1739,1085466478122352670),(1740,8892344068356953063471),(1741,1085491219281461295),(1742,127004197142558),(1743,128104917229737),(1744,15637799081),(1745,132503232192566),(1746,1080977166776803382),(1747,918845935957803149),(1748,98967925956662),(1749,8412728727937257545882),(1750,95668115996726),(1751,4624946526731039330177480918401192),(1752,716156463526002742),(1753,1482861),(1754,15200914315998491303995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401082,get4 s2401082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc0fe802f0241 0x36d44704db7874e 0xe4c4598db705a2 0x7540e980d50722) (w 0x36da6dac3511122 0x22440ea81d301aa 0x36e61c283a29b6f 0xb2460e8dbb83fa)) (q (w 0xe441c988b30586 0xe1460e4dbd86a2 0xb0c6e0c2c91b7f 0xe441a883931166) (w 0x7ac45c86210fc6 0x238460e8dbd105e 0xb4416182c9101a 0xe5435a82b7059e))) (q (q (w 0xe441a883931166 0xd441c988b31b6e 0x22e61c888d70722 0xe0c079816d08b5) (w 0x10ec25740f38016 0x3a45cb85a514c6 0x6a40d1803b0a92 0x79437286ff0152)) (q (w 0x1f546d986468077 0x1b1c03683730076 0x236444588cf0d66 0x2384167880d056e) (w 0xb2460e830705a2 0x74c0a5845f0586 0x22e41c883931166 0xd2201dc3511122)))) (q (q (q (w 0xb4447083950fda 0x1b61c883931166 0xec03686f71791 0x222c46783950d7e) (w 0x21444881d501fa 0xb3c40681e500fe 0xe441c988b306a2 0x1b437b812a8077)) (q (w 0xb3c40683950072 0xe61c883931166 0x2841a08ae70345 0x1bdc37f812b025a) (w 0xd046dc406d83ca 0x22cc16182c9183a 0x3a61a883910726 0x15241b78b450745))) (q (q (w 0x1bbc37d81a50346 0x307405080e9025a 0x20340f282c30592 0xe441c988b3059e) (w 0x286310839506a2 0x13fc2fa84b90ea5 0x236446783950d6a 0xe4c45982d111c2)) (q (w 0x1cc03882010722 0x4ac37986e30152 0x1f5432386490142 0xec072803900da) (w 0x222c1ca86b303ca 0xadc6da8a4311b2 0xb4447082cf101a 0xb0c1648c1d060e))))) (q (q (q (q (w 0x74c0a581d501fa 0x22441c883931166 0x1e4502403986a2 0x5bc1d183211716) (w 0xb2460e82cf0706 0xe441c988b30586 0xee1a8889103a6 0x22e401d8039109d)) (q (w 0x357201cc391105e 0x64c0ca80f90ade 0x11d42398ae3085a 0x2b6c5c583d5005e) (w 0xe5435a85010242 0xb2460e82cf11b6 0xe4c4598b750586 0x3f44e781d30722))) (q (q (w 0x234c1a8889103aa 0x36d452183910072 0xb2460e8dbb1172 0xe441c988b30586) (w 0xe4c4598db706a2 0x150a01cc39106a2 0x16b42e9403b8a92 0x1c60018c1e80db)) (q (w 0x1692039c42d1a09 0x235c050c5a716ce 0xb4440688e10916 0x236c5ba82b3059e) (w 0xb4467a40a988ee 0x234c15980e5859e 0xe441c988b30152 0x3946db40a98072)))) (q (q (q (w 0xd441c988b30072 0x33dc0e940e58722 0x234c239803303aa 0xd4444880a901ca) (w 0xe601c84770722 0x1854034829504f9 0x39623882b10153 0x1752074c27d0561)) (q (w 0x85c15940f987b6 0x84414a8aa88257 0x172432a41a38562 0x1a436041a58b8e) (w 0x17ac56185008353 0xd2635a86b307b6 0x2a9a1c8ccc70b49 0x1a413b4393870a))) (q (q (w 0x1e221cac61b0c32 0x105c237443b87b2 0x12e62168ae288b7 0x1b8e40c84851239) (w 0x3432372c42d12d5 0x34e4377c00d0022 0x1bce16182c9042a 0x1bee00184310d81)) (q (w 0x1bfe4a187951255 0x21ba3eac2d1161d 0x1c1c3f6c039028e 0x1acc24189829123) (w 0x117403d48b98d6a 0x22ae51388aa9307 0x1aaa502cd9b0cad 0x12fc3314ac38c72)))))) (q (q (q (q (q (w 0x18e45378c9e8cc7 0x2d161618ac8961f 0x1c006801103fd 0x440fc4bc98b8a) (w 0x307e2f5869683f3 0x1e0264fc2db154d 0x144c3ca4781841e 0x2f941de85ec99eb)) (q (w 0xb0440343bd8926 0xee259803a99ef 0x21d2676c2c919d9 0xf6c3dc4d5d87b6) (w 0x168c1268a928f73 0x4244c64db3874e 0xcea4c6c3470a26 0x51c4184db585de))) (q (q (w 0x169c33b4dbb8072 0x370e2c588349b7b 0x20f400680111055 0x1d9a415c83d000e) (w 0x252c008800d000e 0x4400381fa9b8b 0x3400388989b8f 0x21d2490c9210022)) (q (w 0x87c4694dc9810e 0x304c0124dcb9246 0x37360a788569827 0x16b46a087bf0cc9) (w 0xc36047bf85de 0x2d3e01c8b4e9b9f 0x23326b0cd61101d 0x203a6e8c039072e)))) (q (q (q (w 0x5946e64dd38116 0x35045a983389b9b 0xbbc1cb85ad043e 0x37560d28aa096a7) (w 0x24a2156c2170559 0x237a6ebc8250116 0x31226ecc8cd04be 0x14745e14ddb8d76)) (q (w 0x19dc4a188450d76 0x282c2a7889c9bbb 0x440038ddf8ec2 0x1c5054de1801a) (w 0x526f1c00d0022 0x200a6f2c76103d2 0x1e26f3c1e903ce 0x37a60df81bb00be))) (q (q (w 0x34726f5c6bb1329 0xc0744d1d8072 0x56c0b2884681d3 0x37be0a888509bdb) (w 0x37c608a8103105d 0x37ce0ef81e11031 0x378a6fac00d0029 0x1c3aa4de39276)) (q (w 0x251e4a3800d0022 0x87c15487331a39 0x23b449f893d04be 0x1cce6e8894311ae) (w 0x183269ac0111a69 0x1ada6fbc621082e 0x21c4424d1b9a36 0x19626fdc8251bf3))))) (q (q (q (q (w 0x4544664dfd893a 0x380608a833c9bff 0x341e15480551a0d 0x1e3a701c14f0ffd) (w 0x11d448e478f8072 0x2cfe1388b3e9c0b 0xd268fcd1f1239 0x2e9448e403587aa)) (q (w 0x381e176833e974b 0x346237fcc1b0dfd 0x2bcc4f34d19897e 0x382e08c81d49c13) (w 0xe92706c21f12a9 0x51c4744e0f859e 0x13b42924e118072 0x385616a83a49c27))) (q (q (w 0x14d270bc4050b4d 0x1bc43cd45698ad2 0x1e6e149827c8de3 0x187a4e5c9cb0ba9) (w 0x14645fe4e198866 0xd141a186cc97fb 0x386e20b85888d9b 0x182a535c16d14d5)) (q (w 0x1b343ac460b9666 0x387e1178ae29c3b 0x1b6260bc42d182d 0x55435b4e218072) (w 0x321e643847282ab 0x27fa55ec5e91579 0x169a711ca23085a 0x15bc1f74e258936)))) (q (q (q (w 0x2f6c713c5a70b46 0xcc65d4bd997b2 0x38a615a8c810006 0xaca715c2d10749) (w 0xc846f44e2d8456 0x26e624689b89c5f 0x32a2718cbdb1605 0x195a654c3cd0aba)) (q (w 0x44435f40e581ca 0x38ce2468bda8223 0x196271ac5fd1ad1 0xac56b4e3795e6) (w 0xc7c19281450282 0x2b5e6448a54864b 0x2f6a71cc0490171 0x153c4614e3b88aa))) (q (q (w 0x2d2601c8b489c7b 0x168c2d2851f07dd 0x3906177878e9c7f 0x11c21b9c3730d8d) (w 0x1aa2258c96b0962 0x39161d08e438646 0x307a723cd4f074d 0x153c6244c1f8d72)) (q (w 0x17a46fe4e498072 0x2ab422c83d29c97 0x16c46a04e4d8cae 0x392e1708e4a9c9f) (w 0x320a728c2e11bf9 0x86419c4c838cf6 0x72419f4339868a 0x44608581109ca7))))))) (q (q (q (q (q (q (w 0x97410e82191701 0xe442384e5584b2 0xe412f87d88723 0x8c2d985d68fb3) (w 0x3966601833c9caf 0x1c542d74e5b93fa 0x19fc3324e5d8d8e 0x19fe3d382010b5e)) (q (w 0x1b2272fc3411809 0x1aa2730c093011a 0x18b432b4e638d06 0x399e25585a49ccb) (w 0x3932734c5050b4d 0x3744bf4e4d89d6 0x38ec63d497f8cf2 0x38ee2af85a50b46))) (q (q (w 0x39ae30f80651a09 0xd5a251c4a31931 0xc7c3534c9984be 0x16b43344e6d8646) (w 0x31de63b862a9cdf 0x12a62fd84a90cb1 0x183a4dbc5eb136d 0x39c62d687f916a2)) (q (w 0xf4a739c5610b49 0x10745a64e758bfe 0x2fa65f4860c969b 0xbda09cc1390165) (w 0x17f46fe49099212 0x2b261628ac89bfb 0x5ae36286f902d5 0x85c15282b30049)))) (q (q (q (w 0x31c48442a5856e 0x291c23146f983ea 0x291e16282b09213 0x201273bc3db15f1) (w 0x12044114e79810e 0x20926afcd5f102a 0x281c4364e7b8112 0x37c408488289cfb)) (q (w 0x3a0604c88849cff 0x371e10a800d1b8d 0x2ee2741c0871049 0x32aa3b6c76d0a9e) (w 0x1aaa5dcc619076a 0x14ac27f4cab8c6e 0x271c5e18bf71836 0x34d64a98d349d0b))) (q (q (w 0x220a743c4811329 0xcc452d4e898132 0x15543ac43318902 0x2644374e8b8aae) (w 0x2eac5fb4e8d91d2 0x21c4074e8f8132 0x3a4e04c88e89d23 0x1a52561c38f1585)) (q (w 0x1aaa34ac5c30b7e 0x9b44b34e958c5a 0x2a1c21e853484db 0x3a5e2a687f91892) (w 0x63a74cc0770379 0x37d20c7c003000a 0x21a26fac0070022 0x5944664e9b863a))))) (q (q (q (q (w 0x3a7e1da8cac9d3b 0x6e21c7c38f1d31 0x6ea74cc56501ee 0x37f21c6c0f5071a) (w 0x11c0a042df85be 0x2a0c52187b89bfb 0x3e610f80f88f73 0x1d82541c3db0bad)) (q (w 0x3a8600680070022 0x3400380110eb5 0xbbc25f86689d47 0x3a9e0b787669d4b) (w 0x3a7e1dc800f1d3d 0x3aa60b381690d91 0x1d3a755c36f0d4d 0x10ec28044b7896e))) (q (q (w 0x97c5fc443b89fe 0x3ab61478dc697f3 0x7744284eaf849e 0x3ace10f806c9d63) (w 0x21da75ac389161d 0xb6c6844eb78132 0x3aee045881e9d73 0x3e275bceb71235)) (q (w 0xe145e44ebd8bd6 0x3b0616e8ebf8712 0x3b0e0ee81e31009 0x3b1610783850925) (w 0x220a744ce89124d 0x78c4074cf799ee 0x3b261c28cdc9d8f 0x3b2e105820f05c5)))) (q (q (q (w 0x33f67618cfd100d 0x3b3649382c11029 0x3b3e0a38dd11825 0xe52768c1dd17c5) (w 0x76c42c4ed38b92 0xed421982029dab 0x1db60ee876c9daf 0x3a1276cc3791c29)) (q (w 0x2272742c50f0206 0x3b6e008800d000e 0x3b760f081dd104d 0x3b7441481e7108d) (w 0x3b7e3168cd09dbb 0x3a3a751c94f1d45 0xf6c4ab4e8f9746 0x3b8e28e88349dc3))) (q (q (w 0x200a76dc92f1db5 0x166c77184830a3a 0x371c5884ee38b32 0x3b9e40e8df49dcb) (w 0x379c41381eb1009 0x20ac0f38ea09bcf 0x3bae1c48e149dd3 0x3bb616a82e11d45)) (q (w 0x20a2777c0871039 0x200a778c1e303d6 0x3bc6778880703c2 0x3bce41a81e710a9) (w 0x319c42181e710c5 0x79c42e4ef39de6 0x248a774cee91056 0x20d440a89271ac6)))))) (q (q (q (q (q (w 0x3bd616a839e9ac7 0x3b6a77bc3831a69 0x263a77cc3870706 0x1224221897b09ba) (w 0x2f0c50985eb134a 0x83c75a498f9bd6 0x3bee31683949d6b 0x32b277eceb50b72)) (q (w 0x31844054eff8df6 0x5f42b58cef06d2 0x3a344ed8eb69017 0x205c0b2880e99df) (w 0x289a75bc1cb010e 0x120c4124f0188e6 0x1c0fc4f039252 0x2c920fcc00d042a))) (q (q (w 0xcdc2494b25870a 0x32be1c48cae866f 0x26ba782c5eb110d 0x29bc65749af876a) (w 0x23aa31ac3890c6a 0xb7432b4a6f9aca 0x207466f8df49e0f 0xb8a6fac1e31d86)) (q (w 0x26bc23a4ec38536 0x3c260238af4935f 0x32b2583c5eb160d 0x276c42b4f0b885a) (w 0xe1464f4f0d97c6 0x327e1d183a70712 0x3bd2750c85d1d41 0x22c4914ef586f2)))) (q (q (q (w 0x3c4628788309e1f 0x9da789c50f104d 0x19c3604f15963a 0x2dc20780509e2f) (w 0xe1c4b840518162 0x1b8622686e092e3 0x3bb2150c2a11305 0xe41ac498385b6)) (q (w 0xd6e01c835a86b3 0xd5a1aec03906b9 0xc7c3c043578072 0x35b62c38d6c8f03) (w 0x3b4271ec57d1c79 0x83c31a45838b06 0x1ede1e787b68c6b 0x3ca3ffc3990ffd))) (q (q (w 0xf046c140f3841e 0x36ce1a68db29b07 0x2ff2701c3991c05 0x1ae455945818b02) (w 0xc9610583249567 0x2aa2583c6b9160d 0x15b44044aa9834a 0x2c3e1078b0e9013)) (q (w 0x15a245cc1eb1171 0x7d472a45698072 0x16362c68a4097fb 0x31da3b6c57d0ed9) (w 0xe461045c18b82 0x261635d89849483 0x1c7a610c5cb1c11 0x7d45c0471f8d7a))))) (q (q (q (q (w 0x55601c81549703 0x202a2bec57d0be1 0x8246b945f18702 0x31de1cd8e529017) (w 0x1ee221dc5850875 0x1ad476745858b16 0x1ede1e187b68d6b 0x38023dcc3cb1b05)) (q (w 0xe46da4d738732 0x160635d85809b07 0x30a219cc3970671 0xe464c45878b0e) (w 0x202634188089853 0x2fe2198c6bd0661 0x6947264bf98072 0x12b61e484ac9933))) (q (q (w 0x134427283cd168d 0xa546e344d19aee 0x36d64348ee4968f 0x20c2623c15b188d) (w 0x2492700c80f03d6 0x9ea704c8210116 0x2c1c49a4e4d851e 0xe92729c931102e)) (q (w 0x357443f4e559d86 0x3a460a78e909abb 0x1492761c10317c5 0x12bc767c5a7185a) (w 0x77c41b4ed19716 0x2012772c877102e 0x2f9c414480583be 0x220c0ec886297cf)))) (q (q (q (w 0xde41bb8d349ddb 0x3c6e344865e9e33 0x169a78ec1d917c5 0x15741f78f1f97b6) (w 0xe7a2adce3f0ab6 0x7644024f218706 0x366c2d2480597ce 0x3c8e28f87129b37)) (q (w 0x2dc47674f258b46 0x168c4b286a896e3 0x3ca62af8a609e4f 0x27625b8cb710b4d) (w 0x24c24ecc30b0982 0x23b2795c85f02b6 0x2244914f2d8a1a 0x144c41f4f2f903e))) (q (q (w 0x33ae2868cea9e63 0x33f440c8ed510f1 0x169c02781489dab 0x217c761887e809f) (w 0x2942761c8f3107e 0x3bb44214a51870e 0x25864b089409ddb 0x3652799c1d910b1)) (q (w 0x7944034d958586 0x20164028be7108e 0x2f9e1b7825706ad 0x250279ac50d1bc5) (w 0x2244074f378a1a 0x3cee16483a69e73 0x161a79ec4810d1d 0x56c2a78a5b0f0e)))))))) (q (q (q (q (q (q (q (w 0x3cfe10b8ae28f0f 0x3d066f68dcd10ed 0x217a7a1c15b0b0d 0x3c9a7a2c87f17c6) (w 0x1aaa793c5750716 0xe2c2d283a50f4a 0x78c5664f478aea 0x3d2e16d839e9e93)) (q (w 0x1427a6c0690561 0x15f2149c2b10526 0x2dd4686457d8a9e 0x1ab631086ac9e9f) (w 0x246a7a8c2510171 0xc9a7a9c8e91812 0x151c2a284b30a92 0x3d56023800c864f))) (q (q (w 0x150a70cc2731c31 0x7dc3344f578ad6 0x18843064f5983ea 0x39be25f8e6e9eb7) (w 0x3bec5858291161d 0x2c2c1488efa961f 0x2b5e3518ad69ebb 0x12da7afcaf308e5)) (q (w 0x13240c944b78986 0xf1c3198c589ec3 0x17141088ed298b3 0x1e5e5c387969da7) (w 0x9a637982690019 0x1dee005818b0ef5 0x3d8e1d983b508d9 0x83c14f89651765)))) (q (q (q (w 0x18ea4b2c55f18f6 0x157c63d8965194a 0x3212652c6771952 0x113c32f4c858302) (w 0x17243294ca9879a 0x169433b45c78b8e 0x10bc5b585449ecb 0x34fc21985409ecf)) (q (w 0x3dae61f8bcc9ed3 0x3db607e83411b05 0x2a6424c8ca51421 0x19dc5118f65145e) (w 0x11c45114ca593fe 0x123440481929edf 0x288c7b28f718932 0x329451786771472))) (q (q (w 0x269c7b08f6e9ecb 0x3d945118a991c46 0x27fc6528677145e 0x2a662af86769447) (w 0x20324ffc9ff1446 0x162c4694a239192 0xf342648d3e994b 0x3d865ae85a49c47)) (q (w 0x2e3433b8b91173e 0x3d9628988349723 0x19dc1c8c3910b4d 0x28a41c84f6f9722) (w 0x28821c8cb910cee 0x14942d28b9108be 0x149c33b8dbd07a2 0x19da1c8cf6f0722))))) (q (q (q (q (w 0x28865c6839116e6 0x2cc05c829900f5 0x2dce2c589289453 0x28841c88b990ced) (w 0x288612283a68723 0x2b8c13e820919cd 0x2e662d186769723 0x4840ea4dbd89da)) (q (w 0x10e423a4f6f939e 0x3dd65c389fe9ee7 0x15147ba844b086d 0x1d5a7bac0370722) (w 0x2a6401b4f77970e 0x138c4e885249533 0x6145c98b99172e 0x19dc7b58f750302))) (q (q (w 0x2a6401b839113fe 0x27443cb4b93973e 0xbc2f3479798d6 0x20046de8192973f) (w 0x123424c8a39145e 0xe4433b8a991726 0x18b40914a99806e 0x28b61d88a2c9727)) (q (w 0xe4458c86831709 0x2a642af8a39145e 0x333c33c4dbd8cee 0x13245ab86111766) (w 0x6042928c410d06 0x2e5c2d189eb030e 0x157c51c8a2f13fe 0x2d5e33b8a99171a)))) (q (q (q (w 0x23a46c18a7d1691 0xd1c2c5810906de 0x52c0c384ed1766 0x2e5c2d189eb07a6) (w 0x32946e18b730cfa 0x157c51c8a2f13fe 0x2d5c33b8a99171a 0x31643388bec8b17)) (q (w 0x362c2578a3b0d12 0x2d5c71f8b970b46 0x28e451783911b7a 0x19dc54c8b8d0abe) (w 0x27fc71d858a93ff 0x2e342af8a2f1472 0x329c5cc458b8cee 0x157c5178a390326))) (q (q (w 0xe4454c858b006e 0xe4636c80378cee 0xdc6048089102d 0x14ca2c5c0371ea6) (w 0x2efc33bc03702ca 0x37cc43c46d993b6 0x228a4ffcef11072 0x27e45b448a3806e)) (q (w 0x2a661b78c7c94fb 0x169a5abcc370ca9 0x35c3f34b73894e 0x2e661488f14971b) (w 0x31225dfc0371c41 0x120449a4bed806e 0xd3479d4c499236 0xdc51b81ca994b)))))) (q (q (q (q (q (w 0x36f63168c88946f 0x220a65ec3c71979 0x249a6e1c8750902 0x1ae44ad4e218d72) (w 0x3d4e35c89349e77 0x378a7b5c6bb1239 0xb7416b8f758d76 0x3dee35c88829ef3)) (q (w 0x24fa7bec1db0029 0x304c12f8f7f8d76 0x24aa7c0c03706a2 0x1ae44ab4f838d76) (w 0x294c66d8ea09f0b 0x383c4ff4f879d92 0x3e2e6f683589f13 0x304a7c6cc7d13fd))) (q (q (w 0x76441a4f8f9ac2 0x87c4064f9190aa 0xdc7c74f93903e 0x1bbe00386ee9f1f) (w 0x284a7cacda10c05 0x358c48e4a13806e 0x2dfc5c14d63806e 0xdf44588b1096ff)) (q (w 0x1ec601b87b09163 0x26027cbc38b1c1d 0xdc0e54981806e 0x13f601b84fc8397) (w 0x16622cec0370b39 0xdc29a4599806e 0x14ce01b85328a6b 0x166a298c0370a61)))) (q (q (q (w 0xdc2cb459b806e 0x140601b85008b2f 0x13fa281c0370a05 0xdc29b44ff806e) (w 0x11a601b84688a6f 0x2b325e1c0371785 0xdc5f14acd806e 0x272601b89c897c7)) (q (w 0x264253cc03714f1 0xdc35b4991806e 0x1fe601b87f88d6f 0x1ff24e3c037138d) (w 0xdc4ce47fd806e 0x31e601b8c78933b 0x3272520c0371481 0xdc5fb4c9d806e))) (q (q (w 0x1c6e01b871a97ef 0x9a012c0370049 0xdc4ca4027806e 0x11ee01b847a932b) (w 0x2682461c0371185 0xdc4c249a1806e 0x269601b89a4930b 0x304a3ffc0370ffd)) (q (w 0xdc38f4c13806e 0x1e3e01b878e8e3f 0x380a2b4c0370ad1 0xdc6f54e03806e) (w 0x376e01b8dda9bd7 0x39223ecc0370fb1 0xdc7384e49806e 0x346e01b8d1a9ce3))))) (q (q (q (q (w 0x3a5a152c0370549 0xdc0aa4e97806e 0x3b8e01b8ee282ab 0x3902742c0371d09) (w 0xdc4c74e41806e 0x3c1601b8f04931f 0x3ada786c0371e19 0xdc7614eb7806e)) (q (w 0x3c7601b8f1c9d87 0x3a3a443c037110d 0xdc7434e8f806e 0x26de01b89b69d0f) (w 0xc9a604c0371811 0xdc7a44327806e 0xde01b8f449e93 0x11f403f80850f11))) (q (q (w 0x56437c407f86be 0x11c42278c5a810b 0x232a0acc4990cae 0x2094442847d810e) (w 0x3d161258d3498b7 0x232a7cccdd71195 0x306c2804f9b8132 0x21b27cfc7b31f3b)) (q (w 0x13fa7d0cdf11cfe 0x1be25f9c6b317e6 0x2640124fa3812a 0x3e9e0ad85689f4b) (w 0x1e1251fca3f0a05 0x26443942838506 0x3eae5128a749f53 0x39da7d4cfa911f9)))) (q (q (q (w 0x217a7cfc3db1f3e 0x20fc479887f0f92 0x1c0c54385328f93 0x3ebe0e98a269f5b) (w 0x37be0e589db1bdd 0x145e28b851b0eb1 0x146e04c89d71251 0x191a7d8cc990b4d)) (q (w 0x1e643e5859b088e 0x15342cd4fb3890e 0x2c44124fb588f2 0x3d161478f449f6f) (w 0x3ee626b80c90e9d 0x2f626f80bd0e9d 0x34d226fc17103a1 0x27dc2cb4fbb84a6))) (q (q (w 0x1aec2868fbd938e 0x46c08c87569f7f 0xe2c7218b829f83 0x15247e2cc051f87) (w 0x6fc0578ab49f8f 0x2e0c782832112b2 0x257c6028341074a 0x1af4633892918fa)) (q (w 0x16446c88c7d12be 0x74c0b888f90072 0x6bc57a8d34815f 0x3ef257ac3870706) (w 0x6c435e80b308ee 0x2bd463e80af12be 0x23e46c880391f8e 0x1d5c0e9802902e2))))))) (q (q (q (q (q (q (w 0x21140f588250b22 0x2be4e688951f82 0x2dc7dec4771f7d 0xb6c7648d349f8f) (w 0x23e401c8fc705aa 0x24dc0c1805f0a9e 0x20947e08b8703a6 0x21940f381e9108a)) (q (w 0xb6c69a40af815e 0x4d407a80b1172a 0xc52441338266 0x29261a58d34826b) (w 0x1dc416a82db0292 0x4cc05980b1037e 0x34d27e3c91912a6 0x1dc16d8fc999be))) (q (q (w 0xd345244fcb90ca 0x1dc7e5839f1f9b 0x1d5c0148af51f8e 0x209442280d5026a) (w 0x3014432413590ca 0x3f1e43280771f9a 0xe1c1c18f091a69 0x21947e38133036e)) (q (w 0x7744228825026a 0x2bc44281e103c6 0x4ce5ff8d34815f 0x4d65228fcd01ea) (w 0x5040db80471ded 0x4d65228fcd026a 0x6cc77bcf4b1a69 0x34d20d9cfcd01ea)))) (q (q (q (w 0x50402380ab1e42 0x29147e681350366 0x78c0ee882510ca 0x2ae05781d1110a) (w 0x3f340a080471f91 0x6ac07a8ef6826b 0x2ea09acfcd026a 0x4d20d5c1430ee2)) (q (w 0x37f469a4135948a 0x209409a88648367 0x2ac05781e303ba 0x4d60ea88848157) (w 0x4d2055c0af0156 0x2bc055884503c2 0x291467281328157 0xf425a812e815f))) (q (q (w 0xbb42fb85f509fe 0x272444386f51836 0x257c18386b9138e 0x2bd463e8b830a26) (w 0x5c014803911c6 0x2fc449b875711f2 0xd040e98add139e 0x1ba40ea80fd015e)) (q (w 0x7bc44a870b0dba 0x66442280ab110a 0x6c40594017813e 0x2da4209859f015f) (w 0x24a47078f9a825f 0x7be055894319ae 0xe0c57a82511a69 0x250c713812f03de))))) (q (q (q (q (w 0x4be4a989190156 0x3843e880350ead 0xe0c69a8301048a 0x6e40dd8075015a) (w 0xfbc62e84ef09c6 0x1ae447185050b4a 0x250c4a989191c4e 0x146c46540358156)) (q (w 0x104c20280b9059e 0x4bc01a859f16d2 0x5c0e0811f156e 0x246405589431c4e) (w 0x104c767401792a6 0x257c17084ab0172 0x2ac4a18e27002e 0x5e60289531232))) (q (q (w 0x250c01ac5750b49 0xe0c37940758156 0x13bc0908de90942 0x12340c989cf03aa) (w 0x102c7688a510ee2 0x77c44280ab1286 0x18f44228017104a 0x2b64a9891900ea)) (q (w 0x1f2c32386211735 0x11dc29286b90722 0x232c16080750816 0x2b600b8825015a) (w 0x13bc01c8bc711f1 0x1dc42058525015a 0x221448c895300ea 0x211400b882503be)))) (q (q (q (w 0x13bc1c58de880eb 0x24644a987131716 0x250c03a895f12e2 0x3262056c0170156) (w 0x332c3ab412f85ba 0xb444658dd70f82 0x4bc69a80f316fa 0x2b42cf8b69080a)) (q (w 0x254c03a895f12e2 0x221405589431232 0x211400b882503be 0x2ac2ba8942802f) (w 0xe40a388f880eb 0x5c03a85a2815b 0x21200bc0ab1286 0xf74416853502b6))) (q (q (w 0x1da4186850109fe 0x29e44e389911836 0x238c05683470212 0x286c2af83f1126e) (w 0x169c2d285050a92 0x245c4a8891912a6 0x21140558943115e 0x112203ac01710ca)) (q (w 0x1bc20f85530c4e 0x1afc38883bf098e 0x1f741ee80cb0eea 0x1a0428084ff0fb6) (w 0x306c2fb85f5061a 0x271c1c888871322 0x2b41a3810914f2 0x15b42d1850511c6)))))) (q (q (q (q (q (w 0x1d423b83ef09a6 0x245c4a8891912a6 0x20940558943115e 0x211400b886503ca) (w 0x254c35c8ce31252 0x209405589431232 0x211400b886503ca 0x1d6351865a80df)) (q (w 0x4bc042c23b1a69 0x399c63e8b7d0b4e 0x1bc4af82e10956 0x5c43281e5104a) (w 0x2ac4a18919108a 0x232c2388dd6802f 0x116432b82e105a2 0x169c2d28bdb198e))) (q (q (w 0x250c3dc891912a6 0x13a037c0170156 0x3e62027c1450236 0xb5c1d2829113be) (w 0x22146d9804f1f9a 0x2da4279886503b6 0x1264412851f0b46 0x1ee403784ab170a)) (q (w 0x2ac4a1891912a6 0x294c7cc404f802e 0x24644a98a111dd6 0x2ac4a181d50276) (w 0x3e62037cb95002e 0xe1469a8d3b05b6 0xe9c48c8953142e 0x250c0378fcd0746)))) (q (q (q (w 0x75400b81190156 0x16942468dd680df 0x76c43281b501e7 0x20945ed88cb0282) (w 0xb6c6d982c9049a 0x221400b891912a6 0x250c1d183a700de 0xe1469a412f8156)) (q (w 0xe8c14b812f036b 0x76c432412f874e 0xe7416a8d71104a 0x24644a98bdb1f9a) (w 0x5c09e80ab1286 0x20940d58e3e8373 0xa741c3886503b6 0x4f409f81b9074a))) (q (q (w 0x2ac4a1891912a6 0x4bc7e6806f110a 0x386c035413f802e 0x271c01f87570ed2) (w 0x24dc0c8814301c2 0xfbc5ae84f309ca 0x21940ed8825094e 0xa441c388f90602)) (q (w 0x24644a98379053a 0x375a035c549110a 0x76c432856f0326 0xb0c16a88cb104a) (w 0x168c2d3806b074a 0xd2c7e686b9027e 0x24644a9812f03fa 0x257c00b80ab1286))))) (q (q (q (q (w 0x13e0378885009e 0xb0c16a8e831195 0x5c7e6806f110a 0x21940ed8fb680d7) (w 0x1ac1d2829d070e 0x221400b8fcd026e 0x6d2027c04f00de 0x21940ed882505b6)) (q (w 0xe8c14b806f110a 0x3ca035c04f074e 0xb245ed88cb0ae6 0x2f6466f8d351b66) (w 0xe9c1d1829700d6 0x250c48c8953009e 0x2dca00bc0170156 0x3f040ea404f8a42))) (q (q (w 0x1be12f8a4080d7 0x2ae20584051761 0x3ce35e8ba31d09 0x1ec2097c6bb1645) (w 0x28d42804137897e 0x1edc2fe831a827f 0x50e1e383cd093e 0x14da0c8ce75189d)) (q (w 0xc7c35441b5897e 0x7be22684348373 0xa8211dc9e10ddd 0x18e23880b500c6) (w 0x6a613e80030351 0x23da14ecd5112cd 0xa0c27f43dd85de 0x1a43bd42838212)))) (q (q (q (w 0xa1c1ad441f84f6 0x157c600428d851a 0x134e2b88bbc8893 0x169228dc2ef17e5) (w 0x15d42d1456f87de 0x189e177833e8ae7 0x1fd236ecb730fe9 0x18b469f46e993f2)) (q (w 0x26a4488470b8c6e 0x9e620f82788e23 0x107e1e98a551909 0x23aa3bdc14b17ed) (w 0xb323dbcf0d1bde 0x3dca3edc62d1352 0x112c09147dd8006 0x9ac52341238c32))) (q (q (w 0x1fd660d850284d7 0x1fe24efc7390d6d 0x7dc30746678cce 0x119c28149e183e6) (w 0x5443ff44678a6e 0x27e61bd8e0e8fff 0x1ff2523c49d0cad 0x2da47924af596de)) (q (w 0x17f432c4b238f72 0x21dc3c3888096df 0x21d443788791106 0x2ccc3fe4787908e) (w 0x11cc2138cfa9747 0x166a5d8c49708e2 0x13c50d459b8916 0x356414e4bc79c7e))))))))) (q (q (q (q (q (q (q (q (w 0x31761be83a497e7 0x1672642c9df0679 0x153c29a4ce38902 0x34ee1be8bce99f7) (w 0xf4a6f7c34d0741 0x335c5e08e23172e 0x37f62f189bc9783 0x264270dc9fb138d)) (q (w 0x1ebc1d14e23868e 0x22b23d7c3910fca 0x39b46a88ac70c5a 0x2bd620e8af49ceb) (w 0x22b61b488ad06cd 0x139429d80dd099d 0x14ee10f8d1a81bb 0x3a0e25f841d0a6d))) (q (q (w 0x3a1646a88d311be 0x3a0c4424ef791c6 0x3a0e43a88771102 0x2ea46c186911a31) (w 0x28f43c88739022a 0x1e2e25f878b1576 0x3d1c1c585751d29 0xb441708a228f23)) (q (w 0x385c50d4a23874a 0x234c70bcf6308e6 0x2a3c46d8a851446 0x2a3a542c6b911c2) (w 0x2a1435c88e11886 0x2a1451188d2950b 0x35a2511c6b911c2 0x3052542c8e1186e)))) (q (q (q (w 0xe146d1838916ae 0x2d5e35c88e11446 0x56c5a78e471825 0x23343c8884f083a) (w 0x2e123c8c62111be 0x28bc5e688db0fd2 0xdf4469879111aa 0x2d5c31b86a306de)) (q (w 0x368c1c48c15150a 0x1ae44708a23070a 0x2ab429247e9951e 0x2f343f485a109c6) (w 0x234c3c888d5145e 0x2a1466c837d06de 0xe146d18389182a 0x1ae44708637151e))) (q (q (w 0x16865118b570d46 0x32e4459814b169d 0xf4c0ac82b3082e 0x2ab45b7824908e2) (w 0x2c1424c8f630cb2 0x188431b86a30b42 0x305454288df16ae 0xe141c488cd1b46)) (q (w 0x2384511836f06fa 0x56646d8a8f0d72 0x92601c81471199 0x31426a80570e9d) (w 0x1da474b88c30b12 0x53c5fb89c7003e 0xfe65f68bc307f2 0x1686283850b0eb1))))) (q (q (q (q (w 0x1d3e35c8b0911b9 0x3ab21afce1b06bd 0x1d661d283a30496 0x90a3c8c15b0a69) (w 0x1fa61378bef0d16 0x179a511ccc503a5 0x1e52542c68b0b76 0x2966287859d14b2)) (q (w 0x179c3288da11b09 0x12e60c384b88ca3 0xd040ac8d811e09 0x19444708ce511ba) (w 0x185c1688d39032a 0x11d425c8cbb04e2 0x12845748249056a 0x236c08d802f0062))) (q (q (w 0x7540e980050006 0x2ab66708c808973 0x11c455680691721 0x2c745c84b0588e6) (w 0x2c2625c8a23155a 0x292c21c86d30e2d 0x2c2423a844b1996 0x112e25c8a23160a)) (q (w 0x11d421889cf1495 0x1b4e22584b9155a 0x1b4c1398b8f1495 0x112e0e984b90896) (w 0x3bda25cc15b19f5 0x1a2c57e81591146 0x19415a82430bc6 0x74c0ea814b030a)))) (q (q (q (w 0x292c22588cd0072 0x1fa453b46d3939e 0x273c52586d3198a 0xe142af83628da7) (w 0x34e416887bb032a 0xc46d811b0942 0x7540e986d3000a 0x1b4e7ce89c686c7)) (q (w 0x5646c0871787b6 0x284a3f4c68b11ba 0x238c67a8a3d02b2 0x75441780fd0fd2) (w 0x23140b989d111aa 0x92422588d303a6 0x5644e3436386c6 0x20bc67a8c1b0492))) (q (q (w 0xb4c74388e08fd3 0x20bc0f384a10a3a 0x3546d8884f1496 0x74c5c381d515ba) (w 0x235c0ac844b11a6 0x2652451c24906c6 0x2034241824902b2 0x235c22588d31146)) (q (w 0x2b744274a2386c6 0x29de1b188d703d2 0x31ac4e88b871495 0x288c28e8b05905e) (w 0x235c451880d14ee 0x153c09b48a386c6 0x74c0a588c5109e 0xd8c46b815913a2)))))) (q (q (q (q (q (w 0x288e45188d50492 0x23545118c030fd1 0xf1c03d47e99146 0xbc30080b509be) (w 0x196452582290056 0x315c169826f0566 0x120440688e11592 0x112c46984770906)) (q (w 0x238c345836311ae 0x213a015ccc30fd2 0x564578854f17e2 0x295c46b88d51806) (w 0x1a2c46e83db06c6 0x1fa422588d311c6 0x234a015cac50056 0x23740ac844b0e2e))) (q (q (w 0x1fa44718a570d16 0xac466803906c6 0x12945ae402b9806 0xd8e3c484fc84df) (w 0x11c42398405198d 0x12961bb8ea28897 0x238a26fcba30c1d 0x16923f4c8850b1a)) (q (w 0x162442848a38896 0x23da511c84710ae 0x308a53bc93502ca 0x1b8421c844f889e) (w 0x11342274ac580ce 0x1a416c444f8872 0x150a16ccac5089e 0x19bc33683690d42)))) (q (q (q (w 0xd861b086b6889f 0x27941b5853d0d51 0xd9a16cc2d90cde 0x84410782d90eb2) (w 0x14242888e1c85b3 0x1a9c33d89a50d2e 0x1f94599860d0c46 0x2aac4b983910ffa)) (q (w 0xa3c14a8aa91282 0xa0410482570522 0x235c49c889f1206 0x24fc01c868b127a) (w 0x25cc5aa8696852b 0x14ea288c68b1282 0x144451888bf04be 0x1eac46b82b70536))) (q (q (w 0x1a2c49e83910fca 0x21e2288c039127e 0x87c6b9833d1806 0x1ce428882b1117e) (w 0xa5401c88d70d6e 0x24f447687ab082e 0xb5c55445118d16 0x1a2c1048aab0c72)) (q (w 0xafc0298b808a77 0x2a7468d815507c2 0x250412f821f0fb2 0xa7c1588aa9117e) (w 0x14445ac836f052e 0x23b401c82951426 0x24e448182810412 0x1a2c49e88d7082e))))) (q (q (q (q (w 0xb6214ac53b127e 0x21e214ac29506f2 0xcfc07e8115039a 0x52c01282af042e) (w 0x1adc72087d90e72 0x2aaa0e6c2ef0072 0xa6c5f242d99d6a 0x83c14a838914d2)) (q (w 0x14461078be4852b 0xa6c288466f8cba 0x3812288c65d052e 0x175c73b869787aa) (w 0x235c3fe821f133e 0x250c345853b127a 0x2502288c2950a22 0x26fc3038ab305ae))) (q (q (w 0x19bc4a1868b127a 0xadc3fe87cf0e4e 0x144446b829b052e 0x144649f88bf1afa) (w 0xb0c288853b05b1 0x235a303c3a50a23 0x144416c893f039a 0x181c148836f0cba)) (q (w 0xb661078d54839b 0x7360e688ed0cba 0x14440e682910749 0x3e434b8a9c839b) (w 0x35f410f87fd133e 0xe43d74607917e 0x2794133867b11da 0x25cc30382b10522)))) (q (q (q (w 0x235c29d8511052a 0x7344a1868b127a 0x250431c8aa884cf 0x7344a1868b04ce) (w 0x29020e6c5110412 0xfa42f3426785de 0x14461a38802852b 0x181e2808a351b05)) (q (w 0x1e8445086131621 0x19be345866b0cea 0x20c447c810914b1 0x243a33ac8eb11da) (w 0x1a5e1d683b10c12 0x140428184d5098d 0x12c20580b48f5f 0x296c4a1440b87a6))) (q (q (w 0x257412f8d1a93cb 0x228c4fa4a3591f2 0x27d61cc87ec9147 0x3022534c42d1cd5) (w 0x34d2562c0390202 0xe941d1824b0646 0x10602080b09593 0x2bc6732824f13cd)) (q (w 0xdac6028ac70eb1 0xe920b8c1710702 0xdae2b683ef1a22 0x5040a2841316bd) (w 0x147c29086728703 0x9d613a888c9613 0x13c40f787c11771 0x18b43558bcb0c32))))))) (q (q (q (q (q (q (w 0x1764627427584ea 0x18b413a8c3d0b72 0x10e02180b284eb 0x1c423e0c7711931) (w 0x39bc491488d8c5a 0x2c7648d8929124a 0x21fc49e81e1107d 0x2f0c01d84fe96ab)) (q (w 0x369a01dca13147a 0x1b8c4a0445188a2 0x1aec4c046e39abe 0x2d5e01c8c089303) (w 0x3e045afc6bb11d9 0x2e4616783a6971f 0xc468680651559 0x2dd40e981d501aa))) (q (q (w 0x4242804aad88ea 0x1fb25dcc50f1747 0x1ef45064aad955a 0x302601c843117cb) (w 0x754033802f1419 0x38ba611c03903a6 0x74c0ca8ce50706 0x1a44d6842d0852)) (q (w 0x1bcc1618c23056a 0x273c01c82cf11e2 0x179c2f588f28853 0x2ba423b86490bd2) (w 0x75430b87cf0062 0x302429a82b50f1a 0x19c37088eb141a 0x273c0e9814b0a7a)))) (q (q (q (w 0xb4447b84290a92 0xe420b86b3056e 0xacc01c8be48853 0x273c21482b100d2) (w 0x38443f68aad028e 0x10a40a388b48853 0x10a61248039072e 0x10a2370c0031e2d)) (q (w 0x26c423a44298e0e 0x26b635c8ea2916b 0x228a4d8cc031ef5 0x2ca2556c4990b8e) (w 0x1aec40c4b298d76 0x12642e380a097cb 0x30262b38cb08143 0x261a611c18b0ead))) (q (q (w 0xb6431d49878a1a 0x6246114c3798e6 0x308e28685988313 0x2c32621c50d0b39) (w 0x11ca586c5a309da 0x2d1a62bc3e7092e 0x15242cc4b478b92 0x326616d8dee98e7)) (q (w 0x2ef2404c3cd1011 0xe5c4df4cb98ace 0x166e35e859a937f 0x338a612c40d1849) (w 0x22e42144cc38d7a 0x31661e78c589173 0x3da222cc4591951 0x1af47d94a9b9536))))) (q (q (q (q (w 0x33161bd8c5e9953 0x1f02663ca751b55 0x171c5b141a5834a 0xb3653382cc8f83) (w 0x3ada1a4c3490851 0x704677439b8736 0xe661cc8a3696c7 0x50a0c8c20d0321)) (q (w 0x8543774143879e 0x28de1078e748ddf 0x3ca4dbc6b9136d 0xebc7dc40f38382) (w 0x102e106840a9997 0x315a25bc3af096d 0x8241494c578792 0xdfe1bf8bf28527))) (q (q (w 0x31621fcc03907f1 0x1ae47824bf38786 0x50e1e1814298b3 0x3a1a534c00f14d1) (w 0x78407946bd8d7a 0x315e1e58c5681e7 0xdfa149c2c50525 0xd2c00342c5841e)) (q (w 0x1e64639437f869a 0x113e227867898e7 0x1e7e3cf83b90cf1 0xda4367866f12fd) (w 0x14344c0466f86fa 0x1aac31c88ac99c3 0x33be66f875899c7 0x2162538cab714e1)))) (q (q (q (w 0x7346f14cfb82b6 0x196e2ff865a9a23 0x35560e086b91a51 0x2f326afc6b91045) (w 0x1c4c24f84e30976 0x2f364268a2f1472 0x15462a985510ea5 0x2a9a2a9c3850ee5)) (q (w 0x2a723b9cee70112 0x35f6441887f1aba 0x369e1be8a671b69 0x15b41d285ed066d) (w 0x218a6d8ca1d0712 0x1ae447b4db58d72 0x38165138c129bdf 0x23b262ac2c318a9))) (q (q (w 0x3ccc41c4e11932a 0x32945aa4e1d9dba 0x195c75786529c5f 0x18be39d862f0246) (w 0x1cee41b810111a9 0x20e41a381011391 0x6ea735c8d710f2 0xdec5c14e7586de)) (q (w 0x246c0b288e89d0f 0x2b1441a4e9590ea 0x3abe0a8884e9d5b 0xe8275bc3090df1) (w 0xfe259ac6ab166a 0x18bc5c943f98a9e 0x234c75688e88c5f 0x3e8a48dc8751236)))))) (q (q (q (q (q (w 0x2b145fb89c902c6 0x1a146974ac58202 0x13f61ed84fc9a5f 0x39e2a280e70a8d) (w 0x3ab64ff8cdf1da9 0x2d1e30c8b470c3d 0x265277bc4771569 0xaac3284f0583d6)) (q (w 0x3b8449342ab8c2e 0x13602680cc9dc3 0x13fc46e8109107d 0x120447b4f0989fa) (w 0x46c0c282069e1b 0x27fa78bc1d503a6 0x144c38b4f21994a 0x3d827a5cfa11e67))) (q (q (w 0x1fb47a54f61809e 0x2e5c5b24f4b9052 0x11ca5b2c5750ae6 0x52c09b4f698bbe) (w 0x21cc43e8a1a9ee7 0x21cc7be87609f03 0x3df6004800f0026 0x21f440e81db10b9)) (q (w 0x3e664028f7d142e 0x84422882cf016d 0x126c6a48e250896 0x254a6a4c5751f32) (w 0x390425982e50cf2 0xdbc47887b10f1e 0x369c60a87fb0d72 0x24bc4a781511c1e)))) (q (q (q (w 0x172c108887d10ba 0x152410985c5041a 0x2a823fdc55f0aea 0xe1452982cf194a) (w 0xfbc7a8494f9c1e 0xe144a788331056 0x383c1678b9114a6 0x253e3fd81d90ada)) (q (w 0x3e6e2ba8853178d 0x40c3838db51e65 0x215442f8f9b104e 0x1fec6a48575129e) (w 0x2f1c7bd8f4a929f 0x21fc6a4887510e6 0x3a823fdc7fb129e 0x2a9c773894f83b6))) (q (q (w 0x20145298ca51d92 0x286a3fdc5750ff6 0x8341a68bdb009a 0x15c42b685750416) (w 0x15d47cc88aa809b 0x36043a747fb8ff6 0x2d6a3a7c34119f2 0x24826a4c3db0b5a)) (q (w 0x37b442847738ee6 0x214c50d4ded82a2 0x286a799c57510ba 0x357a7ccc8f111ce) (w 0x23aa7cdceeb1522 0x8526e6cdcd1bda 0x12c05c4ded99b6 0x3eb40e5404b85b6))))) (q (q (q (q (w 0x245c56288449f3b 0x312a562c8e3126e 0x5527d1cbf7022a 0xb745b74fad84be) (w 0x2d2458b8d189f67 0x2e0a58bc7d70e7a 0x31040c84d198716 0x3a7446a41918c5a)) (q (w 0x256c73789569d3b 0x35244984935926a 0x36142d34e6f9266 0x144c4144d3d9a7a) (w 0x6e619181b89f6f 0x12fc3ca8a891185 0x381e0878e069f73 0x290c3978cc109fd))) (q (q (w 0x1f4e5ed87d28e5f 0x10f621e84450c11 0x90612082390ba5 0x23ca222c5771cc5) (w 0x237a660c8f50b5a 0x14344ca477d8efa 0x3f0612f89be9cc7 0x2ae65380ab07a5)) (q (w 0x2e4a653c3fd0179 0xcf2634c62d18d2 0x1ea4366888709f2 0x1ff44cf85d30b66) (w 0x251a7e3c6b70e72 0x5527e4c24b0696 0x19da5fec78f17fa 0x279a33bc4bf0f16)))) (q (q (q (w 0x120c782478b8fb6 0x3c160a5803a93cf 0x13246a28225134d 0x14da7e5c3c900e6) (w 0x25427e7c4bf02ca 0x170c2de892d0cc6 0x271c4ca86fe8cc7 0x310e621893c8dff)) (q (w 0x3c1a7e8cc1b09fd 0x3c1e1068c1115e6 0x3f4e06c80d51641 0x105620a82550c05) (w 0x168a544ca890a65 0x146a719c5a51c66 0x2b8c012451b897e 0xe0c1c380109fab))) (q (q (w 0x293652682489faf 0x8ca7ecca511a11 0x288616782b31442 0xde41364fdb800a) (w 0x10a136cfcd0696 0x1aa47658a1b06d6 0x5fc3ab895304ea 0x2e2c03d832304e2)) (q (w 0x24645f8826d1e8a 0xa741d2828f0306 0x126445140438746 0x5fc629426d92a6) (w 0x2b46ee42758606 0x228e18b83a2853b 0x29e213ac27506ee 0x316a1bbc8e3015a)))))))) (q (q (q (q (q (q (q (w 0x3b647e6427584ea 0x316c77a81b298b7 0x4ce77a81328367 0xb6c1288e8708ad) (w 0x6cc0998ed91a6a 0x35c17c80d104ea 0x10041d141338016 0x4ce0998303062e)) (q (w 0x375a0d9c0ad0d6d 0x2ffc78c427585b6 0x209476c8fcd0746 0x115a17cc8cb010e) (w 0x60c035406180c2 0x1ae17c888503a6 0x2b42c88d911785 0x153c69d893685f3))) (q (q (w 0x10045f888648803 0xbe635d801705f2 0xdf40218e4d0749 0x60c0c381331622) (w 0x4cc17c894303a6 0x25e45fb404380d6 0x26ec3ff886506f6 0x40409980ad0d6e)) (q (w 0x10c442801711c6 0x60e49b806b108a 0x6243678c5714a9 0xdf45398eeb1592) (w 0x1ae40c1891912a6 0x21c412895f0266 0x10c44280991252 0x2f5405c40439196)))) (q (q (q (w 0x21120c4c473074e 0x5f459342f98a3a 0x10060998a7286f7 0x72c3ffc9bb0365) (w 0x76405688e30202 0x1ac4228187110a 0x4cc0c1837b10ca 0x1ba2035c4010296)) (q (w 0x134c45681838976 0x1aec4a1837d1d6a 0x254c099804300d6 0x9b44a140439232) (w 0x152463d406b8d76 0xdbc5a78fa70c42 0x74c4424133874a 0x25e656486a88803))) (q (q (w 0x2c9e1c589710aea 0x1ba409982e11bad 0x24644a9841d04be 0x21940ad806b1252) (w 0x23e435d8943164e 0x3afc61e406b926e 0x16e42ec8cd1189e 0x1ac4ae862d161e)) (q (w 0x250c465891912a6 0x257a035c0430d76 0x393a035c06b0d72 0x2e04364828d0f4e) (w 0x74c0a58a4105da 0x864043807d110a 0x22bc68d8fc1043a 0x97c4718951122e))))) (q (q (q (q (w 0x2ccc0d986d70e52 0x1002099c0ad0ffa 0x2dc2200c14b02ca 0x2ff419e4b278936) (w 0xe941d3836f0682 0x111c2fa8788969f 0x191c32485350a6e 0x11d44af84170582)) (q (w 0x2ba401884770932 0x273c0ea88950eae 0x22bc6eb808300fa 0x37ec412893712a2) (w 0x1ff43e789c70ed2 0x1ac49b8401015a 0x111e465804311f2 0xd1c1b78bfd0bf1))) (q (q (w 0x3b2c50b88451706 0x254c4a8891704da 0x56c46588e31232 0x10c47c844710ca) (w 0x1ac35b8739126e 0x2ff472c426d815a 0xe941d3836f0682 0x56c4718951122e)) (q (w 0x1ce449b88f910ca 0x37ec13680ad0d6e 0x111c465804300d6 0x2d3a136c8cb1bae) (w 0xcf2223c6b70e72 0x2ff412c8b81068a 0x1adc39c81550f1e 0x245c4a880ad11c6)))) (q (q (q (w 0xdbc66e81208bf3 0xb6c16a8d350bf2 0x273c0ea8071088e 0x300c04b809103a6) (w 0x238c0568951122e 0x24dc47c886502b6 0x26409a45f99d02 0x1b0c36d413581fa)) (q (w 0x17d42fb84c1007a 0xd0444384ff0262 0x339400b8505108a 0x257c69a8e2719be) (w 0x25c04882e105b6 0x254448b88af088e 0x27c471891912a6 0x4d45228c1b0dea))) (q (q (w 0x17e420080ad138e 0x335a01ec93711f2 0x4d624d8e250896 0x254c136803d1252) (w 0xf603580431196 0x2b400b811517ed 0x2214035816511c6 0x9b649b804311f2)) (q (w 0x14346f589930da5 0x2b322fbc0ad002e 0x30122fcc9430a1a 0x153c4328a911f9a) (w 0x17dc0848c23108a 0x271c4fb801711c6 0x3bdc4ac45f7815a 0x3644090821f1bd6)))))) (q (q (q (q (q (w 0xe8c1a08fcd067a 0x111c16d8d35070a 0x74c07e814b01aa 0x17e44128eeb03aa) (w 0x27dc39c85f712be 0x254448b89c70d6e 0x23e447188cb015a 0x250c03589370086)) (q (w 0x24a41368017007a 0x2ee4232899484db 0x306c47188451b22 0x17de4a180ad138e) (w 0x257c7758fcd0f25 0x398c22f84811e06 0x250c13680170bee 0xf6056806b007a))) (q (q (w 0xe9c1c282751a69 0x232c50e8fcd0746 0x2fb44ca82f90a92 0x2b435d801708be) (w 0xb847a883a680d7 0xb8463e8b7d010a 0x11dc2408f0312be 0x3c92035c45f00d6)) (q (w 0x3c6a042c7b916ba 0x169471f85a31b16 0x9b64a98919010a 0x9b45ae804f1bad) (w 0x9b64a9891908be 0x42416d86b9088d 0x11644af8d35095e 0x1a940a58bcd070a)))) (q (q (q (w 0x28744f585a31766 0x157c586884d172e 0x24644a98951122e 0x117c47c88e3015a) (w 0x1ac4a1826d108a 0x1ae4658043007a 0x2bfa136ca691e15 0x9d613685b90bc2)) (q (w 0x1ac494804312a6 0x1ae409942f9807a 0x4ce4ae88f90582 0x1ddc4c884d9098d) (w 0x1f40008d910afe 0x28d4176832d043a 0x238c48b88af06ee 0x284c51e88f9024e))) (q (q (w 0xb0605689430d76 0x21941ae819f06ad 0x20c03e8add1702 0x1cf416082bd0572) (w 0x250c14e86bb0ff2 0x238c0568951122e 0x257412f81270a4e 0x4cc4af80a111f2)) (q (w 0x221417c80171232 0xf402188cb08fa 0x34d2099c06b1252 0xb5416d8ac91d8a) (w 0x1cf41ad844706de 0x74c3fc80fd0296 0x254448b86b903aa 0x257412f88e3015a))))) (q (q (q (q (w 0x29144bc429d92be 0x53c432856b0716 0x221408086b917ee 0x238c056895f053a) (w 0x2ccc5f442b9802e 0x157c66b42bd8ffa 0x3eea160c6bb1286 0x31f472887930706)) (q (w 0x21940398a450572 0x254c0e58e030296 0x5c47180ad1232 0x127417081888573) (w 0x23e446582f9053a 0x49c03589290086 0xae20c4c133104a 0x62444281010ffe))) (q (q (w 0x232c09988250582 0xf402188f911c6 0x250a099c06b1252 0x2b423b849b1cc6) (w 0x4547828bf68313 0x3d9c3ab8c6b110a 0x250c2868c230a92 0x254c0c48f61156a)) (q (w 0x271c4fb80171232 0x211416088e3015a 0xf403589290266 0xe9c7758fcc8313) (w 0x6244ac89bf056e 0x25740d9825f0e52 0x232c4a982c104ea 0x24a402188f911c6)))) (q (q (q (w 0x4cc422803d00d6 0x27446358f768087 0x211401e88cb1bf2 0xf602188250266) (w 0x14da021cfb10b49 0x1da40af8bf7018a 0x1434280406b938e 0x22543ab40c587b6)) (q (w 0x2922099c9d114d6 0xf465283a314a6 0xcc44a1418986de 0x11c42f48d3d1252) (w 0x184c30a86510bce 0x33a4017868d056a 0x5c4af803d0eae 0x7542a489cf056e))) (q (q (w 0x92c55886a90d4e 0x6241b783a3074a 0x6ce2f185b88313 0x6245b681d315fa) (w 0x2bf40eb4189807a 0xc64085e315b6 0x1be213ac27316da 0x194214ec01906a6)) (q (w 0x356c55a84750c2e 0xae655783eb045e 0xcec02983130539 0x1ce4231812d0262) (w 0x2b448b89bb0dee 0x22144718115002e 0x24644a98a16853b 0x52c21683268583))))))) (q (q (q (q (q (q (w 0x5c056812f0dfe 0xf543e842f99286 0x143417c847708e6 0x45435c82c11286) (w 0x2b428686bc8583 0x250c5e38e7a85f3 0x254c160892905f2 0x257c47180171232)) (q (w 0xa72160c189110a 0x1adc47183470a26 0xb0442286b9015a 0xf214ec18912be) (w 0x35446342c197de 0x35fc48c87571a06 0xb0616082f9807a 0xb0457e81b31379))) (q (q (w 0x150a0d9c03d05f2 0xb4419b42c18abe 0xdf452983a51592 0x27920d9c1b3007a) (w 0x1e642a185490abe 0x27344428bbf158a 0x5c056833b05ce 0xd1c0d988f901fa)) (q (w 0x36406a8929108a 0x277a17cc0ad13be 0x1282189c6b9015a 0x221408e80891a66) (w 0x2b040aa411d807a 0x4740c482b504ae 0x18f40d988f9007a 0xc571411d8d72)))) (q (q (q (w 0x47c7bb832d807a 0xcf410b82f9023a 0x3f435c89290626 0x6cc0568845068e) (w 0x85c1968120823b 0x95c2008154865b 0x22141968189056a 0xb9c08e8937158a)) (q (w 0xc4c19e833b042e 0xf4056892905f2 0x6cc47c80fd002e 0x21141a386b90c7a) (w 0x6262898ba2823b 0xd6a0d9cad71631 0x4740ea42f9988a 0xc4e6de87da823b))) (q (q (w 0xcb664482cd0cad 0xcc6260810d08cd 0xf469982d11a45 0x11d40348cba86a7) (w 0xdde54e895880d3 0x1aec00b80ad1cc5 0xf542f28376888f 0x24a41598473042e)) (q (w 0xdde23b803d0902 0x2df463e829f1a69 0x12044af86571e06 0x111c23b83531252) (w 0x12044af86591b42 0xd4c23b803d1252 0xddc4af4467888e 0xacc23985df0cb2))))) (q (q (q (q (w 0x1aec5098b59007a 0x111c1a98477015a 0x3da4159435388ce 0xc4c73243778cb2) (w 0x14044c9859c8627 0x1c143808a3d0f32 0x24644a98672888f 0xd4c4a183cd078e)) (q (w 0xad415582b288cf 0xf5410b847508e6 0x3dbc44287e90732 0x285c4228109002e) (w 0x250c47189531232 0x144c1a3803d06a6 0x24644a98a17108a 0x10041a9894311c6))) (q (q (w 0xaae47c803d0572 0x4ce4af81330239 0x3aa200c11d11c5 0x14cc0d38419096a) (w 0x12bc2a483f10a6a 0x2f1c58485a70b46 0x254448b8401024e 0x250c00b891912a6)) (q (w 0x271c3b486fd06a6 0x2b44af86b91252 0xb9c471813310ca 0x2214560878f05da) (w 0xaac4e386d5199a 0x119c47c8017015a 0x238c14e895f0d72 0x254c3e9811c81d7)))) (q (q (q (w 0x4761a989431232 0x221408a877b13d5 0x2b448c8953023a 0x250c2af86b9002e) (w 0x2bec534401786a6 0xae42168d4d0eae 0x238c0758937002e 0x250c01e895308ce)) (q (w 0x29b200bc95f06a6 0x47601e80eb9bfa 0x33c4099cb3f1e31 0xae408e84310eae) (w 0x47601e801704e2 0x4ce01e8133002d 0xc745928bb303dd 0x31941b3896700ce))) (q (q (w 0x250c01e82710266 0x3ac08e801706a6 0x60a00bc017007a 0x38d469a406789a6) (w 0x2cec00b803d05a2 0x5c01e82d116fa 0x5c4a9831281d7 0x5c01e82d101d6)) (q (w 0x3ae0d28a7c802f 0x34d208ec2b30079 0x2df408e822b1a8e 0x34d208ec03d074a) (w 0x47416482c31b72 0x60e1a08133807a 0xf5439c8b390bcd 0x144c35c86d30d6e)))))) (q (q (q (q (w 0x3f344228d3d0212 0x238c4af81830266 0x2b416882c90586 0x16ec01e83531286) (w 0x1eba00bc11d002e 0x5c346403d8ef2 0xbac25e8668802f 0x1f0c3e286bf0ea2)) (q (w 0x8fc320862b0b82 0xfdc02b80230516 0x1ff44cf806d1a36 0x137c22087f90fae) (w 0x386c6b640ad8b5a 0x4ce3108b4c823b 0x60e68e82ad06ad 0x7ea0d3c68b002d))) (q (q (w 0x14ca0b6c16f02da 0x1a9a0f7c59509ee 0x1e341b78b330266 0x97c20e85870ad2) (w 0x14c404b8aee8267 0x8fe28585070b2a 0x9c62a5854d14c5 0x8fc28180c103dd)) (q (w 0x165a0f7c3db09fa 0x27a211fc54d08f2 0x1eec6d3429d8ad6 0xe9416882c90586) (w 0xed453642ab86fa 0x37ac43c42ad8772 0x1aec41c42eb8fda 0xb641078d5886a7)))) (q (q (q (w 0x352c1b342d986fa 0x299c1d287590536 0xb6616c820f06fa 0x2dfa1b3cd1f117d) (w 0x19bc346440186fa 0xe8c5c18323062e 0xbec337441986fa 0x28dc6d342fb8d0a)) (q (w 0xb8472883a104a6 0x10b413c446786fa 0x23540c38d79064e 0x213c34580170afa) (w 0xaac1be8a6702e2 0x1aec20c8d8105b2 0x20340f58dad04f3 0x11f6469882f0556))) (w 0x22b41de831d0925 0x63b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1982578),(18,11677450286),(19,103375185313602399072010312),(21,11745353782),(26,15101198493),(27,708171221535739103332985470998),(28,516155),(29,542264285573855104045215383574),(30,123323051687098433394622482),(32,792726452881686663),(33,1085491219214647472),(34,6789163014883785252999),(37,7822356348138549485713),(38,1013431425213735065),(39,123708548259985),(40,6494010602255776055430),(46,16443211957),(48,6494028627100384239752),(49,71636529590043332133920904),(51,8929309628393538199746),(52,1053962173465280683),(53,38688983868390008162607123),(54,13208386729564038815782),(55,4722848400468722704410),(56,981886983818403975),(57,8670996655768946098330),(58,8892375600151548895408),(63,55497439296893703018429273100930793489),(66,8892357587952800907417),(78,193138595101796551330933850118),(80,132506252337346),(84,130305752514731),(85,71032804604064704868483266),(86,11693295539877031347768708930210036045678702280738),(87,8154397715624180719752),(94,16617236399593237087901235419493253126),(98,1540287703919747094),(102,65289816507438526236926088),(103,990895282651816076),(110,14832787611),(114,8892267506062434107567),(115,1089991519904153746),(116,8633913992795529773191),(117,72846193360510444545376413),(121,4169401059853147037721),(124,13208337187767436369967),(125,132506721296433),(136,117570471175457090184601610),(142,38689574240771459292643390),(143,10604445847),(145,8707921672962785812686),(149,11812593703),(151,240186966941153587736965496854),(153,604147081331551046044513329178),(154,125359426756753),(155,4722884447410435112986),(156,8006823760835212615820),(159,170979964272662),(161,1085496717913727145),(163,1531967),(170,576493741612023834),(172,1056822),(181,1825580289944514897476308764278790),(182,7158106903557298151558),(184,125356876226717),(188,707150362641645626),(193,52178486817342868605389232924977979442),(196,188021186420761),(199,981871590655615111),(200,73451135930701871549268137),(201,8412728724089973891266),(209,8892366568211067805864),(210,1085489020795371696),(211,1892466),(212,8634112168222302503083),(213,37887480772766443021092091777892057224),(214,121508115734677),(217,604187585622894011326622310576),(218,1558308699096301594),(220,14765465781),(229,10551816850933027127318),(230,128657894252640),(247,471007622404734445090665026573716829782049),(252,1026919682631073959),(253,873792345753075846),(254,12416393279),(255,124804368777350),(256,14905419600110310195234),(257,873791246241448070),(258,873793445264703622),(259,873797843311214726),(266,107214464712872),(274,8412710713539151020189),(275,10847144907794660253702),(280,95668787273862),(281,126455112851590),(285,72846451628423431014703272),(287,106390194929469434559586381),(288,1612345298024603689),(289,126455582638231),(291,109962371203209),(292,516150),(305,163425616307353245215308726278),(306,10994736874783114616842),(307,4722884429266077171738),(308,1026919682832400523),(309,129204361732241),(310,71032804635591001771557038),(311,72846193360510446223368386),(312,117269494288334069109948482),(314,1058442130371051659),(315,837765199746654346),(316,512563699412963633635090759702),(317,1053937981860438154),(318,1053944578930204810),(319,1053944579064422538),(321,26599393576803897123848217),(326,1414190210337841178),(329,788225052747374726),(330,8560329705973458714759),(334,120407060594828),(336,130302598029450),(338,4161151015),(341,1532079),(342,129205704024239),(348,1058472919918043271),(350,62871780148527365951569962),(352,123709756686490),(354,133053457834157),(355,8892141388779454971934),(357,96218610188433),(358,1062964424447901884),(364,1532077),(367,1085494517682217105),(373,8264852962146884255774),(378,11289920813158069854226),(379,11289920815357093109778),(380,1414227043977347098),(381,16308986037),(382,1094478076094660755),(383,102266662445202),(384,133053390684339),(385,133052988022930),(386,133053390676114),(393,1085496718114914480),(397,72846267160992591403090114),(398,73148867577786125102989484),(402,6973684503214254375056),(403,542278793643060787966204182550),(406,1085497265589026992),(408,104584701379482839825989651),(409,499769),(411,1099010266178748593),(412,1396146124410445865),(420,4169428079802717765654),(425,123155503915032),(427,1414163272303001642),(428,1414163272303001626),(429,1414163272302936090),(430,1414162721943142426),(431,38689574294820702202224702),(432,4722645736286467702806),(433,56826525286097205055880275287808753670),(434,1053962723153666195),(435,1008919577906774112),(437,4868342873544546790715152374546604),(441,960671695881713977011655163933),(443,1085481873298555055),(445,120409074057373),(447,1026922431410020487),(448,564567458592812495182448738452),(454,990891434361176217),(455,990887036314665105),(456,27717009470),(457,851274898848595998),(458,8707921672960638042284),(460,16926990787607296603275286),(461,708167595791243854139286085654),(468,12349472925),(477,12027736546106740891654),(479,14794739153262386675778),(491,1085496717980950733),(494,8855274888140710928435),(497,12027736546106405347334),(502,113263121064070),(503,8412728724089973784721),(508,21269676413706892252499262635289862173),(512,1080966726584303760),(517,537330057645439991822052106380),(522,16108036233),(524,15436570776),(527,68916852310782435908640915),(529,12175256455500821782538),(530,32039412254177977467813894),(532,639039),(538,981897982156300426),(539,1053955576194228362),(540,1053962173263995018),(541,56826586155609843855132955425151991814),(542,1630361895557537869),(546,133604958503069),(547,86748065085910243562749974),(548,73148646176341888050249932),(549,1026942225639669967),(551,73450582456313818746601626),(552,111611974221965),(555,6494028618853308776584),(556,133056813555917),(557,114363102445643),(560,1089973925570625682),(561,1288059732145463322),(563,8892262991466885120145),(564,1504246261309063238),(565,114363102126215),(573,108505815185859775874834502),(574,56522890525753999511437334),(584,70730204169238078947467402),(585,1099010266178748588),(587,8412670175645416308881),(592,96768768532615),(593,8892357580805304238225),(594,8855288438526039097456),(596,1085494517279621265),(598,1008923428546789520),(600,8855446083207043825808),(603,284756435243629658348332335110),(604,12765583798203610259485),(605,8892389114799325806786),(611,12470512453668838203410),(615,119860996235410),(616,73148646149313139567640714),(623,4722848421910810181674),(638,1540287703315791951),(639,188022394601494),(640,188022394503190),(641,188021991850006),(648,684626312023171088),(651,123314123386405014953541657),(653,319423290110645802134445416470),(657,15034163405),(664,1558296054712647754),(665,1558296054712647706),(666,1558296054712582170),(667,1558295504352788506),(669,133605696577665),(680,122407429003680743806222365),(681,16309256373),(684,247616118703174372530829410332),(685,8412728727937257513105),(695,8412728728488221622417),(697,15101264029),(703,1540284404378034201),(704,1585320400450560032),(705,10551974491763392094230),(706,68623707732133950399822338586617331746),(707,12765628834750780792858),(708,12765561280205473407007),(709,36225641522074530447049402923450884118),(710,3246942239185514520602),(711,316940156145075436333457457183),(715,12987084341976316444752),(716,12987084341976316444704),(717,12987016787981905428497),(718,12987084341976047943712),(720,15052993577442018426946),(727,194620672491619),(728,194621209362531),(729,194621209395299),(730,1085496717980590253),(731,9003065076740997529778),(732,16242229475),(733,16242262243),(739,16175112400),(750,1049465718582927530),(758,134706416484532),(760,133055605334173),(761,259998541189180248672323338274),(768,128108541313192),(769,131957033337000),(771,34759864256161974921388054),(773,1914089222441812010),(787,93695994050526330417889302),(788,61146779980865764650456421484267634754),(791,72846451628441025751138484),(794,16242270381),(797,1080994218401956012),(807,129758143275051),(813,8892393607402762928297),(815,1089992070801293514),(817,203425893269605),(819,4722888963653842223154),(826,40213690672043000916939711014775480352),(827,4243165518150653894687),(830,1090000317541212365),(831,67133518563449852033142546417290903586),(832,1675403390463148084),(836,1026940026280878283),(839,1855545175863656528),(842,206716776783960),(843,199027308986435),(854,134155184078957),(856,128108541304966),(858,1425471),(859,28992077886),(862,4169401058206027333664),(863,14351864145614343323654),(864,126457730384006),(865,14499438098204019736582),(866,14647012050793696149510),(867,14315123789751604543522),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887043596923011106),(871,16376365243),(872,1896072624640409638),(873,576509135513174038),(874,3514655),(875,3547451),(876,27808651527885493341773846),(878,1026944424595701905),(880,126457729998987),(881,1080987069696835665),(882,129207314800841),(884,1085492869623120066),(887,1026919682832433320),(888,2892057),(889,125356406612143),(890,3514649),(891,3547417),(892,282270278373146871828672757766),(893,129208052998283),(895,4908897787112484024799301120294934),(896,3383583),(899,516127),(900,1099010266179010769),(901,8892398117600668303566),(902,3318049),(903,14647165183078376472610),(904,15839289450),(905,8892357587952868163778),(906,3187043),(907,4722830402015078105110),(909,1504253408134668358),(911,34155991763778151360233489),(915,3481903),(916,3547439),(917,3186995),(919,1022573837773095322779061248022),(921,4908922549543589407472398033616943),(924,3547447),(925,981868287690530839),(926,3416379),(930,1693417238075727897),(933,711649014735487006),(934,3187015),(935,13872987473060247248950),(936,14647165200672710262850),(937,14942313105852063088706),(938,1035908187906162790),(940,125356943507627),(941,1080944184179867760),(943,2068998919981883390543564107759622),(944,702641815480746012),(947,1053922586415644778),(948,3514715),(949,284754017687061764280986845209),(950,38689205305894381537189917),(951,3481935),(952,1026942225639678146),(953,7600869300870537527440),(954,3187027),(958,1053968764360220726),(959,1080965077316993168),(960,131957100322997),(961,133606502006965),(963,39881586512057762335909090680954421278),(965,8892389116999087227068),(967,576493741612089370),(968,12765561280205473407005),(969,16174743697),(970,1540294300586934294),(971,125908779524249),(973,1053944578862850186),(974,38689869442725882091921470),(975,1099011915446370482),(976,15705358563),(978,130307833077937),(981,1540153),(983,103375628089504462335557650),(984,4722780864068645797914),(987,708167595791297905581151739926),(988,132506252288153),(989,131953946173615),(990,11208482951),(991,287236849716500806075570118703),(992,1085497268005109960),(996,569508638951760779114038394922),(999,3481969),(1000,576509135513116703),(1002,132506923262127),(1003,3416435),(1004,4722848401019082522671),(1006,8634058125027982229639),(1008,129207784661197),(1009,15839232181),(1011,102266997989522),(1014,10603716638),(1015,15101239507),(1016,56823682922945777238523952),(1017,1540294300586934342),(1018,235850747658262),(1019,73753441181594520896553131),(1020,27918336062),(1021,72544035692583079673724961),(1022,28455206974),(1024,1099010266179010764),(1026,711654513233231905),(1028,1094506666551681237),(1029,8633913997743332073631),(1045,810742502202212376),(1046,247615513981987629636415406086),(1061,2028448958170856148560897942634506),(1062,15101288656),(1076,1026919683100868776),(1091,576517932814155832),(1092,134706416476306),(1094,132506923327594),(1096,1294399),(1098,10671595659),(1100,927821796849270862),(1102,981864992377716826),(1104,16376496315),(1105,12617949363),(1107,38689574245281106435366974),(1109,113261375897744),(1110,8633923006042299809964),(1112,8043622687134822138002),(1114,13893214406),(1116,3837359651133816250385),(1117,131957033337009),(1118,15100256345),(1120,1080977169931173935),(1121,12765561280206010277917),(1122,716158662817660982),(1123,1058448728716075162),(1124,95662813659153),(1151,86871082917935),(1156,153521491862228804579623125014),(1165,539804123671036400991067553824),(1168,927840490828922958),(1178,916148173254470455440685531186),(1187,1035926881885814886),(1191,54408008319310170467590161),(1200,8855446057364291846193),(1201,1639370194860736556),(1202,1089994819580403885),(1203,1089974476467503274),(1204,129207314800721),(1205,13893189833),(1206,1035907085977903135),(1207,132506990543023),(1208,16174653597),(1209,1035951067181686880),(1210,1080987066072694873),(1211,129206509478033),(1213,3449209),(1214,8264979067335235330075),(1215,9003105606939358675099),(1216,4280081524847911829536),(1217,98967925956720),(1218,4280081522648351703072),(1219,1693417239149863009),(1220,8486484160886587252763),(1221,2892063),(1222,4722834891319443505177),(1223,21269960407059052665025974068289454112),(1224,576524529883922488),(1227,38689463614354610006196262),(1228,8855473062466563088465),(1229,8855148803293056737310),(1230,576524529481211929),(1231,3481959),(1232,38689869460746876463071270),(1233,11745411217),(1234,522479686094880830),(1235,1058466873409683663),(1236,15839617219),(1237,11812593707),(1238,1080962878159519873),(1239,1026940026280861894),(1240,131950052622359),(1241,289712427268365160154757873716),(1242,119310837670022),(1243,508963388110913584),(1244,123709756661965),(1245,3547423),(1246,129205167055014),(1247,11142297321521979711530),(1248,13893156945),(1249,8855419025868775497821),(1250,10671595667),(1251,28723642430),(1252,4722645736836559159318),(1253,13208805619304965660710),(1255,1302675),(1256,10671562887),(1257,13577312604388663763017),(1258,8965991420966902775942),(1259,123708951281809),(1260,2312442310330272334883283488047144),(1261,10551947470165694996502),(1262,316946806196426614562297086022),(1263,20871905342),(1264,199018785882147),(1265,12550611089),(1267,38689205292378635322466321),(1269,8412728728488691384474),(1270,132506923581642),(1271,1441849),(1272,123709018415257),(1273,68917073748282960456048834),(1274,10603716663),(1275,3514721),(1276,102816082534545),(1277,3514703),(1278,3449143),(1279,1008893188151312417),(1280,129204428857483),(1281,12617908281),(1282,8892393616746933895215),(1283,113253321924639),(1284,86866720636975),(1285,1008886590141939808),(1286,837749804301860922),(1287,6862904954082770862138),(1288,1026944424595808450),(1289,28186771518),(1290,132505044336785),(1291,1026944423991722137),(1292,123615100291544634567647238),(1293,1026944424931295426),(1294,1802413),(1295,120410416455834),(1296,126455582433414),(1297,856720400505552597449374777372),(1298,878304192523108507),(1299,113260302041135),(1300,7674764354758795935880),(1301,132503769120937),(1302,32040297801453765893636102),(1303,14765744323),(1304,1085497268004839597),(1305,1085497268072218825),(1307,1085470326950109358),(1308,1876188),(1309,8302021240798932779202),(1310,3449175),(1311,157785422086166),(1312,576493191252230170),(1313,3383639),(1314,11611119761),(1315,1085497266461343889),(1317,80273610948662),(1318,12483674175),(1319,3246996296128092782662),(1320,11745468573),(1321,1433773),(1322,1026942225773822146),(1323,15033114678),(1324,316947410253449492811305132054),(1325,12987016787981905813536),(1326,123705326420022),(1327,1008905283852566574),(1328,1013430877135847578),(1329,14315123807345938333762),(1330,12483715218),(1331,1876156),(1332,8670996659618042208395),(1333,87421711753363),(1335,8265123232005697019962),(1336,102816283992216),(1337,12550815898),(1338,14698438810),(1339,8855419042361449373723),(1340,576494840855281689),(1341,132503769120943),(1343,18136064257745605194104854),(1344,1094504467595583658),(1345,1612345298024783910),(1346,1053969871657287846),(1347,3416411),(1348,1544785255830536218),(1349,123155906568222),(1350,1085491220087185486),(1351,15033442358),(1352,1974445),(1353,995414277253963912),(1354,16174768301),(1355,126457260597382),(1356,16174424125),(1357,990912328639283339),(1358,1612350795918393382),(1359,108207716004290062392279070),(1360,8412526042313250930856),(1361,8633787858466026315806),(1362,126458870636646),(1363,810742502202261534),(1364,1085497268004847784),(1365,16107962497),(1366,16175079631),(1367,127005405601927),(1368,134702792384664),(1369,1657386792527913008),(1370,127007553347719),(1371,12416557208),(1372,11745411121),(1373,3449203),(1374,132502963200105),(1375,1035947767102824487),(1376,1302555),(1377,132505916514461),(1379,102816753819802),(1381,8633918497494601515146),(1382,12987016787981636993041),(1383,111225898279992691517685777),(1384,13872528067409711112248),(1385,7969898747490334834833),(1386,96768768680071),(1387,72846193342494946524373168),(1388,1630414672786972770),(1389,10201784459),(1390,14698143901),(1391,2941243),(1392,11437260579115939078166),(1393,1053944579131490442),(1394,120407194796171),(1395,1507389),(1396,114363102060679),(1397,8265127720761850642528),(1398,38689205292379185615208470),(1399,2028466290842674116885172300431366),(1400,132506923434153),(1401,8892357580805304344770),(1402,38689611206323248063561770),(1403,10671570967),(1404,13208332681418425950255),(1407,129207314800838),(1408,72846488503903778604712080),(1409,8412728727938734350530),(1410,120407193993240),(1411,13577312601639481630737),(1412,73148683083344133221793945),(1413,132506923581610),(1414,9039994592586930815195),(1415,8929309628393403662510),(1416,12550815914),(1417,8264979077780931534899),(1418,16376365117),(1419,126038633780181512552374298),(1420,134156593750236),(1421,13651108582383788974135),(1422,916148777717380262761379512370),(1423,8412701701392228221122),(1424,1058466323049865370),(1425,8892357587951122882713),(1427,123708950904977),(1428,1008885490025619487),(1429,14765490293),(1430,12617424989),(1431,990912328639144083),(1432,12550865072),(1433,3481963),(1434,111229292818716209881948240),(1435,15839494325),(1436,11437733460926311882774),(1437,12685009069),(1438,127007553347785),(1440,96218408771723),(1441,1053944579131490459),(1442,12550791341),(1443,1058470170803470504),(1444,11585073225236054728730),(1445,873778601320824878),(1446,109411771653779054783848495),(1448,3416427),(1449,284758853980834193189330411567),(1450,8486511167094544711713),(1451,4722776342873476685846),(1452,3449191),(1453,1612350795918622790),(1454,8412728729038447247554),(1455,123157785616442),(1456,96768768565387),(1457,708167596529302768272017711126),(1458,9039931540541470687389),(1459,1026942225639661762),(1460,8412728729037172129949),(1461,114363102093451),(1462,129204361674891),(1463,1085494517749383337),(1464,123709018464408),(1465,123709555286161),(1466,1695939),(1467,1085491219147604166),(1468,126458401448070),(1469,1507377),(1470,1482928),(1471,1080967276340117648),(1472,2028404386284037923462673126735878),(1473,12617941144),(1474,8892357587952331268290),(1475,14698143883),(1476,15101264077),(1477,15101173912),(1478,102266997989527),(1479,8634085135078860529707),(1480,12349464721),(1481,8892389113699881304268),(1482,1507501),(1483,15101296841),(1484,851282595832750239),(1485,15839469781),(1486,990912329109119178),(1487,8560329705973257265287),(1488,132506923532469),(1490,1008919576832639023),(1491,1035951066040360999),(1492,1540279456575709215),(1493,7600896314770914394139),(1494,132506923573449),(1495,316941969902793790644325449754),(1496,69823878784447326914625681),(1497,134155519877308),(1498,95667175735327),(1499,11745443985),(1501,120410617782426),(1502,133057081999565),(1503,27717009467),(1504,601709589665870997896386068625),(1505,4722803382616941117472),(1506,16175145129),(1507,1026944423118971025),(1508,124806650757288),(1509,134156593750204),(1510,8892344074405139914958),(1511,986391685037965471),(1512,71032767710572707816292511),(1513,132506990739625),(1515,129207314800711),(1516,8412728714190879137937),(1517,8412728726838417309849),(1518,132502963167313),(1519,129207381631133),(1520,12507189738243388162054),(1521,10551803340134145040406),(1522,123154967044112),(1523,1414234198319259698),(1525,986403780672577695),(1528,12550660253),(1529,134156191015117),(1530,1540145),(1531,4722645723640808816662),(1532,94904624852840169098043423),(1533,13577312604388730871887),(1535,12349415569),(1536,73148646153823889913397452),(1537,1302551),(1538,1507485),(1539,10670530583),(1540,133055605498061),(1541,79170139242527),(1542,129206576603275),(1543,1058469622188753101),(1544,133606502260949),(1545,12483674158),(1546,98967590600758),(1547,1085496717913841871),(1548,1026942224498704541),(1549,3514711),(1550,837768498281513023),(1551,1693417239149862968),(1552,74055598840513034964295874),(1553,1585337444088905760),(1554,15638061257),(1555,73148904475794366233428169),(1556,11585037196439035723823),(1557,129207784169611),(1558,15101239504),(1559,11811659833),(1560,16174776489),(1561,62871669684270893469147274),(1562,10671538203),(1563,8929305125893824938171),(1564,16174940329),(1565,8670983144970466771151),(1566,129757473317052),(1567,990912328639324365),(1568,133606502310101),(1569,106393958637237965888815136),(1571,316941969865886788397945847837),(1572,8855419053355559501905),(1573,113259361779743),(1574,16175169705),(1576,594278926340751841986398519431),(1577,98416962257043),(1578,107214464753839),(1580,508963388647784504),(1582,1532080),(1583,103366643777689),(1584,120410818969754),(1585,12616933425),(1586,1058449279075868826),(1587,4169401060405654708286),(1588,8892389113700082729166),(1589,120407194804371),(1590,132506923434129),(1591,15839494301),(1592,14765236333),(1593,15201112482629573869600),(1594,119861331779730),(1595,93693780387187691532574747),(1596,8296332496021207130562548075782162),(1597,133056746455257),(1598,16174776465),(1599,16174522513),(1600,126455582638214),(1601,111838699712602522761609266),(1602,4722645736836559061014),(1603,1085497266528706761),(1604,132506990485680),(1605,188022394576903),(1606,113652751997889413775032404),(1607,1612350795918622758),(1608,132506721845329),(1609,16174669990),(1610,16617053865335653605904364094353457158),(1611,130306826453197),(1612,103365435662481),(1613,792728652710289544),(1614,103375628089504463544025158),(1615,101165674143774),(1616,13097638680886774136866),(1617,129207314809039),(1618,11745435801),(1619,136128400686889749762659555718424179056646),(1620,15200626076826045120544),(1621,132505916776636),(1622,8670987639222433071242),(1623,16376488109),(1624,1089992070801252557),(1625,120960977551507),(1626,132502896558225),(1627,132506923565273),(1628,133057081991373),(1629,1053962173465280650),(1630,1008927827197239452),(1631,12550766745),(1632,8634112156672665083962),(1633,12987016787981637378080),(1634,102815881207961),(1635,1026944424796725402),(1636,13624402059),(1637,2028471242300489109506482273075206),(1638,10551947470167238508575),(1639,103916332540050),(1640,132506990731433),(1641,132505044304017),(1642,8670987648019868237962),(1643,123709823770769),(1644,11812544665),(1645,11342651537),(1646,12617949337),(1647,12147990681),(1648,522470889263398944),(1649,72846414698903188511539374),(1650,12349513885),(1651,13356040359),(1652,109411608748178),(1653,1896079222381535329),(1654,127005338452137),(1655,1026924080610386073),(1656,103366643761299),(1657,66498447057536491931697290),(1658,1540294300586418198),(1659,8855148803289835233310),(1660,101716369547318),(1661,8264843959346414444571),(1662,711654512695975969),(1663,8412728726288862822557),(1664,8265082710607321956496),(1665,873796744135131270),(1666,8412701699742960730266),(1667,27586958531725566733702461551460960173513735553030),(1668,837768498281513018),(1669,16174669994),(1670,873794544776331398),(1671,12617916585),(1672,1053965470187978848),(1673,69518621698681120282239015),(1674,1666447868322136114),(1675,2089335797133173826439968242941962),(1676,12080881816),(1677,4722645732437975711782),(1678,11437499272096421175334),(1680,2974055),(1682,120410684514451),(1683,120410080534685),(1684,8855274911783164182555),(1685,73450656243286815922471066),(1686,8043496572600890507354),(1687,133605428207773),(1688,98416962224275),(1691,8043618173089700003978),(1692,1026919682966675591),(1694,131957033541800),(1695,8634067138824709456076),(1696,13355929156955920621615),(1697,119859250413631),(1698,837756402579759239),(1700,13208386732862775025743),(1703,12416573609),(1704,102816753819818),(1705,101716571013289),(1706,8855274910681839951899),(1707,121510666330258),(1709,127005338452103),(1710,1035941174596657182),(1711,131951060066320),(1712,927843787483856943),(1713,594280740356679543246790705208),(1714,8264979100320718872634),(1715,1855545175796547664),(1716,132506923630768),(1717,224308023312483),(1719,1053944579131490463),(1720,1013422628717961364),(1721,1396146674501730335),(1722,102264782659642),(1723,8634062630277010899082),(1725,79170139242543),(1726,108207716328605866317365278),(1728,10201276470),(1729,11437499272096421175318),(1730,131957033410728),(1731,15033630809),(1732,711652310518538270),(1733,1080981022584717456),(1734,8080547694432385982598),(1735,1053965468308422745),(1737,12349464749),(1738,15772016813),(1739,1085466478122352670),(1740,8892344068356953063471),(1741,1085491220019658799),(1742,127004197142558),(1743,128104917229737),(1744,15637799081),(1745,132503232192566),(1746,1080977166776803382),(1747,102816418201768),(1748,98967925956662),(1749,8412728727937257545882),(1751,4624946526731039330177480918401192),(1752,8929305124243953320109),(1753,123709555024025),(1754,131951865372700),(1755,102266393976895),(1757,10201063448),(1758,132506923376816),(1759,851282595698507839),(1760,6973707026711425941567),(1761,8855364983771751915550),(1762,1053941280395296874),(1763,1026919682631098536),(1764,927828389891792913),(1765,1035941169227751463),(1766,8043618172539943247899),(1767,126457730384011),(1768,12482764847),(1769,837748700830187567),(1770,8892141388229699272872),(1772,1053944571010342955),(1773,436899746759032864),(1775,67707889381477186628796509),(1776,564568365803622983227350941789),(1777,1008905284121591904),(1778,47153494062834282639663137),(1779,702645114417979425),(1780,66498447197157976588845200),(1781,436897547735777312),(1782,878300894927724689),(1783,131953878638650),(1784,10200801303),(1785,1008885483583037465),(1786,51990009038567735256424479),(1787,1630433370859986986),(1791,102258473951255),(1792,6862873421734660751393),(1794,927843789497942160),(1795,11437260581316103290899),(1796,1053955572166901807),(1797,10671562899),(1798,8634112112688173015079),(1799,12617900177),(1800,554653357373225287032911642656),(1801,134704738664600),(1802,12617883793),(1803,1026944424931360975),(1804,1058470171944280203),(1806,8264852999535111446559),(1807,8634116660276319305863),(1808,131955220815950),(1809,4722888948809093013529),(1810,123709555335313),(1811,8412728726287990104209),(1812,8634112174271025766570),(1813,16174776495),(1814,127005405601961),(1815,69521499557409053551149089),(1816,68917073739269163795890329),(1817,8412728728487886078105),(1819,72846340947968886174138544),(1820,936859235224068241),(1821,8929251076100220010649),(1822,12765583798204147130397),(1824,4722884429816101527578),(1825,120958897037493),(1826,120958897004720),(1827,11812593833),(1828,38689205305889983759122461),(1829,132505043869801),(1830,1053939631262097546),(1832,132506722099345),(1833,911196412949700897872745807919),(1834,8855504611858042912912),(1835,108211921663782136047779847),(1836,11437697432129292918822),(1837,15532874616492813377574),(1838,262474119626695491017844785186),(1839,1286201),(1840,14942159963120948469778),(1841,576514083986587680),(1842,132506923434160),(1843,132506252443793),(1844,15101198425),(1845,67705675754164044549308466),(1846,15839207605),(1847,886435798775263854489156403279),(1848,38689869460746876731506730),(1849,123709756670109),(1850,990878240020267069),(1851,13208332681419029930031),(1852,702640709861367836),(1854,113260301303855),(1855,86871619592215),(1857,856727655831627959770401718298),(1858,104580717454789895864631322),(1860,1080977170870698031),(1861,123314123386407213708361757),(1862,927843788423381039),(1863,4178636939805184104210838994542614),(1864,6862837339606898417691),(1865,927843781712404511),(1866,8043708259925788049435),(1867,38689205305888334693007386),(1868,8080633257327412322444),(1869,1103507265045233832),(1870,981886976972283931),(1871,129205704016046),(1872,810742502202245148),(1873,1080962878159519856),(1874,13651108582384392953911),(1875,70728027219221609805037674),(1876,122407096840672632358789126),(1877,16376496189),(1878,1008905832937685025),(1879,702611573272993819),(1880,6862891410292029530143),(1881,108203104088588605979025455),(1882,16242319533),(1883,282270278373169389826809610246),(1884,6862999540671202861114),(1885,1035907085978165295),(1886,13208377720164082704431),(1887,15235260584),(1888,132506386407601),(1889,708171222568765808353030750240),(1890,134156526633141),(1891,6862837367096501084191),(1892,1482905),(1893,1080963428250927248),(1894,8855364976073895190575),(1895,123709018407064),(1896,8855450578559863816336),(1897,129207985717422),(1898,1008893188419747873),(1899,8670956114573656211590),(1901,981883686357368922),(1902,711654513232846881),(1903,132506923622569),(1904,1080990368231456839),(1905,871572052945076654060780355616),(1906,8043492068451037167649),(1907,810742502202146832),(1908,54408008319310178454085665),(1909,1417361),(1910,8855148809893817745441),(1911,125903745441823),(1912,711652313672720417),(1913,4868288383326301690489291560960033),(1916,981888633891168346),(1917,8892389113697733558444),(1918,8929309628393672097966),(1919,71032878422560699204452526),(1920,936857584748593199),(1923,73451135935202172843081897),(1924,12618608857900418482255),(1926,8855274878243026100282),(1927,1035941170838364177),(1928,837753100084912186),(1929,702645111263797276),(1930,837765199746654367),(1931,8080547702128967360658),(1934,10551803339584254976022),(1935,8412728721890614984857),(1936,8264929567876005888033),(1937,72846193360509896333213849),(1939,133056007930013),(1940,123709756555418),(1941,8486484144393913065499),(1942,123157785288762),(1943,1035941173657387039),(1944,126454038577241),(1945,123709890822172),(1946,1008905284121591897),(1947,131956428636249),(1948,837748700830187551),(1949,131957099864170),(1950,15200626080675678322767),(1951,1053944579131260967),(1952,981871590654828571),(1953,104576031414278396255363101),(1955,15705317533),(1956,12987016787981636984849),(1957,5829855744811235663902),(1958,111612242813067),(1959,932341339932147846),(1961,131956026122330),(1962,68915413320603656676008073),(1963,120410617389210),(1964,203417369329699),(1965,1630433364417265706),(1966,8892389113697934983342),(1967,8892357580805170053314),(1969,13960339651),(1970,113259898937422),(1973,123159127793742),(1974,11437814574651831443511),(1976,73450877644759642559602882),(1977,5719067186830357782590),(1978,1008905284121591937),(1980,1085490667579646081),(1981,131951999590430),(1982,878288799226003489),(1983,128657893892202),(1984,1013431425616298014),(1985,123159933100122),(1986,131956831428710),(1987,788215706965647388),(1988,8264988117969696653345),(1989,94906506713487256108621874),(1990,8892339553209232326689),(1991,927843789497827386),(1992,7600761203478323535903),(1993,1035907082286850064),(1994,131957033337007),(1995,11745337489),(1996,1013431425616527418),(1997,11610890256),(1998,227808473316451472254693490710),(1999,31133455813275349930074134),(2000,10604445719),(2001,62264992948941470159855642),(2002,95662813724703),(2004,113262785183791),(2005,986395533261389980),(2006,4722848401019082498074),(2007,113260033605679),(2009,132506654998697),(2010,106390194929469433955590176),(2011,86871619870750),(2012,34760011924706099892297750),(2014,114905475416126),(2015,53332488618046),(2016,91277847448039477437923375),(2017,120958695481496),(2018,14765236376),(2019,1427402879079656398792414215965632327298891810),(2020,8486335537155780321382),(2021,40380067302790532244005400549629608071),(2023,12765664862996902928415),(2024,235851150409750),(2025,1058466322848080019),(2026,8633913987295487705134),(2027,1026924630164873363),(2028,6862999539571422896186),(2029,126455582449809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c0a584470395 0x2354345831d085a 0xdf413c886d01e6 0x10a441788b31b02) (w 0x119c47086bb0832 0xaac16c88d308fa 0x21b40b8884e81e7 0x299c07981e103ce)) (q (w 0x1002079c82f06fa 0x235c46882ab0142 0x235213cc8d301e6 0x15242af8ac71ee6) (w 0x9e466b83a31706 0x235c3458159002e 0x10a420c837d01e6 0x7547d040f391a6))) (q (q (w 0x3cc13cc0fd02b3 0xc7635d859c81e7 0x203407982ab1191 0x23540c38a08877b) (w 0x1b3c35c8549026e 0xc8c47080170296 0x2e0c63e82fb158e 0x3cc1be81470746)) (q (w 0x3ce1de82ab1166 0x19ec3978c730d9d 0x12fc2898836877b 0x3e72200c5010a06) (w 0x17a434d44478a92 0x1c1410b85e712f6 0x1634231839907aa 0xef44c044679c3a)))) (q (q (q (w 0x20a443c884703ce 0x17c45e78fa108ce 0xd040a380f30832 0x52c17d8017062e) (w 0x1941d28e4d0c26 0x15247368d51158e 0x2aac6c383230d9e 0xdf41d18b83146e)) (q (w 0x4dc43b43bd8556 0x7546748b9e88fb 0x15ec30183c503f6 0x299c0b8817f197a) (w 0x18cc3678a370496 0x1941d28e4d0c26 0x39b46a88323158e 0xf161be83a31706))) (q (q (w 0x179c20a8d85015d 0xadc68d8024815f 0xa5460c4415874a 0x2bc1d985db03f6) (w 0x119c0ba8415042e 0xef41e28fa108fa 0x10645338d871556 0x92c1a0814701e6)) (q (w 0x2dfc17d801704ae 0x3934309814b146e 0x2b1c03283a50556 0x1b3c2a48e6d1aa2) (w 0xdf41d18b830646 0x2dcc1f289b4815f 0x4c1188a1b0bce 0x106453388b1031e))))) (q (q (q (q (w 0x39343098b7f062e 0x39b46a88ac700ca 0xc8c5d986cf0aea 0x28dc1d2824b1a7a) (w 0xaac1be83a31706 0xfa40fd40f3815e 0x8c20bac3b31436 0x5fc0ba85e70f7a)) (q (w 0x184c0578d3d01e6 0x39b40328e4d0d9e 0x92c51b8323158e 0xe8c1d28b831aa2) (w 0xaac1be8a670832 0x2be1be82d918be 0x3ce73c8e9117ed 0x14140bac1090a35))) (q (q (w 0x24fc4a589110dd2 0x5fe46f83470d76 0x284374855f1799 0x24440bf8933031f) (w 0x5fe35d893f1296 0x87c1ed813f0679 0x1414084868b12aa 0x5c05086e9124a)) (q (w 0x237c359834702fe 0x1aec49f894b1222 0x1ba450d8f22827f 0x23d409f88410f72) (w 0x1aec49f894b1222 0x3cea09fc0af12b6 0x2e3a09fc13f0c7a 0x12ac6e9417f8546)))) (q (q (q (w 0x239c05088e90b4a 0x75406a8120852b 0x1d2038c1d300e2 0x374c03acc7d05c2) (w 0xa5450d859f0822 0x37bc05086e911d2 0x4fc12f88f111ce 0x22c773413f815e)) (q (w 0x35441258da6852b 0x2a541be83a3074a 0x95c09f817f1556 0x5fe35c88e0827f) (w 0x3a6a16ccaf7067d 0x299c43442fb8b96 0xb7416b83a3062e 0x2e3469887e6877b))) (q (q (w 0x26b40438f9a878b 0x3dec1d183170496 0x2bc1e243bd877a 0xef61d283bd0746) (w 0xfa62ea8d210c19 0xfbc2d285710095 0x45410f8a7e882b 0x5fc6f78d551f0a)) (q (w 0x36c34581d11ef6 0xe2c667830101ae 0xc641b782e506fa 0x3bbc0084419877a) (w 0x11f616e82e11b2e 0x35c0e88d9b0831 0xef41be8ccf01b6 0x12f43518a04897b)))))) (q (q (q (q (q (w 0xc6420c838908fa 0x333c06d80d703a2 0x3c0206bc3bd06fa 0xc6c05a84f516f2) (w 0x954351869f0542 0x2dbc32c86570bfe 0x37c068847d041a 0x3dd400280130016)) (q (w 0xdf41c58389199e 0x2d606b83bd0632 0x21c7b5849d17c9 0x35c05a8a8b0132) (w 0x2a9410f82d8816b 0xd5c39f89fd0d16 0xc045478b5f01b6 0xb94359837d199e))) (q (q (w 0x2aac05a831906de 0x2d609f83bd01ae 0x3463598e5b0e7d 0xecc1da8b7711f9) (w 0x372206dc6e901af 0x694170881500e2 0x3c7c05080db015e 0x15d42af857101ae)) (q (w 0x36e54685c7151a 0x1c20d2cd990b49 0x1ba40c780af17b6 0x169424f81a51e8e) (w 0x36c51c80d70142 0xe1434386a881af 0x18e431b8f7507a6 0xa5c7ba40db9472)))) (q (q (q (w 0x6963558657166e 0x3ecc0d28b3d01b5 0x2ca454541a59ec6 0xb8472242a181ae) (w 0x18a16cc2a1070a 0x3dd41298255180a 0x291c24e863905b2 0x3dac15082e11ca2)) (q (w 0xf541f4406381ae 0x87c2388473082e 0x3ecc2f48621154a 0x3dfc09f86590cae) (w 0xb7406b8f6b151e 0x1b456f835684ab 0x1aec48242a185de 0x5c34186a485b3))) (q (q (w 0x2e9c5af836f0542 0x192c59883a1154a 0x2a3c2f482530bfa 0x12cc14143bd85ba) (w 0x2d4c00b879f1b0e 0x1acc1be869f16be 0xd4c5478f7f016a 0x5a141c62101ae)) (q (w 0x1aa45af868316a6 0x2a945d38283115a 0xd1c10480b50546 0x18845478cd906a6) (w 0xf4c35d83bd0caa 0x12542478a3905b2 0x3dac09f8f7f04aa 0x80a141c2dd01ae))))) (q (q (q (q (w 0x107c5728a85045a 0x146c303892b07aa 0x2bc6c3810916be 0xef4141868b002e) (w 0x3dfc09f86bb068e 0x18c66c8353151e 0x28e416c83d305ba 0x3dac12a8495091e)) (q (w 0xdf4456406381ae 0x1efc0d28aa4845b 0x36c00b867b092a 0x2cdc2a986a90c42) (w 0x3dfc0e68f75070a 0x35c7b582d9151e 0x3d7a06dc6bb00c6 0x69630083c9080e))) (q (q (w 0xe8c548834b1ee9 0x4241a3851a84ab 0xa0e54783531b0e 0x2a441dec3851ee9) (w 0xe241de425584aa 0x338c06d8b5e877b 0x2d41518063077a 0x69407d406381ae)) (q (w 0xd1c49d873316a6 0xb645478f7f0d76 0xd4412a83531ed6 0x36e06b8aa50cba) (w 0x179a07dc65d0d19 0x2ad42fd83e50462 0x30245338af307a6 0x36c1418f830ac6)))) (q (q (q (w 0x3dac151865d0b76 0x9541de806305b2 0x318c19e40db81ae 0x1e143948739137e) (w 0x1a142db84b309fe 0x14ec10f81091eea 0x1acc3458aa51b0e 0xb6454780b5027e)) (q (w 0x35c12a8353077a 0x2d7c53888ac834b 0x9540d2801701b6 0x35c1de80b50546) (w 0x29545798b3c81b7 0x139471b41a58ac6 0x1a741d085b704a6 0x8c616e820d0d46))) (q (q (w 0x2bcc27884e50b6d 0xb6434582310cae 0x2d7a118c2dd041a 0x2cc410f836f0542) (w 0x17a41298aa5059a 0x2f4c66886571912 0x95616e82d9151e 0x6946c381751f05)) (q (w 0x2d7c5a98353154a 0xe844568341069a 0x3dfc12a86210d46 0x83410482d9151e) (w 0x36c118801705ba 0x2d406b8f6b00c6 0x2f92031c2a3027e 0x35e16c84a30116))))))) (q (q (q (q (q (q (w 0x19e45a684c91f05 0xc6c3d6868316a2 0x19642f485ff01f2 0xb7410682d9151e) (w 0x10747c140db8b9a 0x361c25984c9149e 0x12b43418cdb0cf2 0xf6c06d847701ae)) (q (w 0x3dfc031845f016a 0x1e846268621041a 0x30c41be8b5f0b9a 0x35c3458aa481af) (w 0x9445c3845681af 0x22c5458be5074e 0x2ccc5a68f830132 0x2d7c17783570e82))) (q (q (w 0x2a3c1b7837d0716 0x5c1d282dd0412 0xb74626862101ae 0x35e7bf8063027e) (w 0x22c1d282e117c9 0x18c06b83bd01b7 0x21c0e98aa681af 0x3b9c008800d032a)) (q (w 0x2bc1d282e105ae 0x1aac3c1855f0aea 0x3747d7417594ce 0xa5434285530f3e) (w 0x5d431c80b505c2 0xe94031845f01ae 0x4ce0ad813281bb 0x214c13d8b1111ce)))) (q (q (q (w 0xa8c00789111202 0x18a0bac063016a 0x337403841a591fe 0xa543d281a5006a) (w 0x18e415180b5115a 0x18c06b83a505c2 0x2ecc3438448834b 0xe941708295034a)) (q (w 0x18c22f86390c6e 0x17b20d2c0dd01ae 0x35c61e86a70fc6 0x1c206ec1a501ba) (w 0x168c389818f0a3e 0x85451c8099154e 0x1a840998eda834b 0x3a840d285490abe))) (q (q (w 0xe241c28dc51a12 0x18c06e837d0716 0x2e1432d406381ae 0x1a8435181751436) (w 0x35c2a4855f0ada 0x18c16e820d0412 0x336403840dd8716 0x18c06b8d9b05ba)) (q (w 0x4ce06e838b06fa 0x3740998a2f031d 0x35e031820d01ae 0xe9206ec55f145d) (w 0x18e03182dd01ae 0x3d4c2af80dd13d5 0x35e555814b02b6 0x4ce6af808b1c41))))) (q (q (q (q (w 0x26b20bac05d1359 0x696109820d0422 0xd046b989b10679 0x27f44df82b7074e) (w 0xd6c3a0873f0e4e 0x69409f86b301ae 0x3d1c6da80af1bde 0x1a2c7c2821f1556)) (q (w 0xe92118c06302fe 0x8c41b782559a1e 0x1a147624283802e 0x106c2f985d4852b) (w 0x7d41d784b509f6 0xd742998535067a 0x1cf454389fd16b2 0x87c4df87230e4a))) (q (q (w 0x157c1a08f851ea6 0x1dfc34582b70a92 0x8c41b883a5143a 0x4fc15186b301ae) (w 0xa046f78f3b02fe 0xa544d68eeb0712 0x18c55581a5015e 0x8c47a38db48463)) (q (w 0xa0c00b80631556 0x26409a8e208463 0x69455580871abe 0x285c710413580c6) (w 0x179c04583b319d2 0x3e1416d824f1abe 0xd0410b821f074e 0x1cfc4fe8d83067e)))) (q (q (q (w 0x7540a580fd06ba 0x4fc35989cf03a6 0xbbc32e85bb034a 0x2d4104822d1bde) (w 0x2aac0bf82310546 0x18c09a8f7b00c6 0x5d41918db0816b 0xe9419b8aab0746)) (q (w 0xe241c289ac826b 0x8c432e8134827f 0x18e03180b5027e 0x32b205ac9cf1a6d) (w 0x1ae442141358546 0x16e45c28a32845b 0x2e843c18c3d1436 0x2bc4218efb0c5a))) (q (q (w 0x83c15188330d72 0x8c61c280630426 0x286c5c28c87184d 0x26a43c18c3d0abe) (w 0x18c109862d1742 0x12cc7e84283870a 0xc5c19e86790e6e 0xa8635983a30682)) (q (w 0x18442388f9f1c41 0x1a2c7c282a10b56 0x3ee400b86850f06 0x141405781091bde) (w 0x3d4c6d78db516e6 0x157c2b685751436 0x18c109820f0a92 0x3b2c0bf8231070a)))))) (q (q (q (q (q (w 0xa865be82a30506 0x168c5cb8e130d51 0x2452150c3850542 0xa8614182a10d72) (w 0x181435c888d1229 0xb842558042859b 0x36d47348fb88087 0x15242ba836b0212)) (q (w 0x2ecc35480171ea6 0xb3415181750d16 0x8c409f8213041e 0x87c7c280af1bde) (w 0xa0c03182a102fe 0x8c409f8b828463 0x2f246d38efa8507 0xc4a150c0630546))) (q (q (w 0xa8410882d70712 0x8c611880630506 0x8c2141c549162d 0xd1c19d425584aa) (w 0xbbc39f810913fa 0x1a2c06b80171692 0x2bc6f7820d0d66 0x36d41b7817f045a)) (q (w 0x8c476f82550716 0xd1c1cc425580c6 0xa860bf821f03b2 0x395a18dc34702fd) (w 0x4c21a9c6c70e2a 0x174c2eb8693003a 0x1b1c5c087150b66 0x1bd435c894d1226)))) (q (q (q (w 0xcf439a8737133e 0x18c30286b30636 0xb9c0fa821f046a 0x96412e817f05de) (w 0x1cd44cf8e76803b 0x19e419e8e210b56 0x1a0c271834119ae 0x105436e83a70ada)) (q (w 0x83416686b305b6 0x3e1410f80630462 0x26fa11ac17f04aa 0x344393834116f6) (w 0x79400e835b0e82 0xa847bd82351abe 0x29fc17282ef002e 0x5fc12a8f85043e))) (q (q (w 0xdf46f780d706de 0x82c68c8db51706 0x3dea00ec231041a 0x7407e810103aa) (w 0xdf477e401d82fe 0xb740a183130322 0x7411640d1841a 0xb34118825501a2)) (q (w 0x4ca00ec0630546 0x740d28bc7142e 0x1c4a068c063059a 0x3b4c50d86e91736) (w 0xa8c31680af0f72 0x18c06882cd003a 0x34616e8cd8803b 0x2c5a06bc2e1148d))))) (q (q (q (q (w 0x45435984bf088e 0x4ce666870302ca 0xf4c22685d913d9 0x2f2c27882d90f16) (w 0xef43168a670d56 0x740318aab1dbe 0x308406d8f6a834b 0x2f2c27881a50bf6)) (q (w 0xb6476f83bd0d56 0x7455580630c5a 0x14f429a8f8281b7 0x1c8c5398a870296) (w 0xb744df82fb072a 0x2f2c2a482b705ae 0xa8c53386ab0626 0x36c552862d151e))) (q (q (w 0x27b420b8b0b04ae 0x696031801d1556 0xa8c0d2837d1eb9 0x69600e8aab00c6) (w 0x82e00e86bb10b1 0x56c1ad864f0a69 0xb642a48ad71f06 0xdbc0578b5f0b8a)) (q (w 0x1da43da86d705ba 0x2f4c2f485d30f66 0x2aac031862d1d7e 0x6942d58a8f043e) (w 0xe2c10580db154a 0x22c7b5420b803a 0x1a0c2518af317ca 0x3afc578820b1632)))) (q (q (q (w 0x74555806305b2 0x36c0d285b90b8a 0xc4c3c18f788417 0x6942e285b90416) (w 0x74555862d01b6 0x38ac012401d80c6 0x18e55586b3003a 0x36e19187f70f05)) (q (w 0xb0c16487bb1359 0x7401283a505a2 0x1e041d141a58d66 0xb4416182c9135a) (w 0x1acc00e8025074a 0xb0c16481748417 0x7401283a505a2 0x36c15a41758d66))) (q (q (w 0x12cc10b8133002e 0x5fc08086d90732 0x8b40f2820b0a92 0x56c1678d5f1d92) (w 0x37bc35485751b6a 0x5d45d98f53034a 0xe8c18b834100c6 0xb0c16882c9135a)) (q (w 0x1acc00e8025074a 0x3dec13a80b481b7 0x2ecc354857501b6 0x26b4764820b02ea) (w 0x69403182c30592 0x7401283a505a2 0x19ac00b40638d66 0xb44164813e81b7)))))))) (q (q (q (q (q (q (q (w 0x18c359801d004a 0x4fa0bac3a70267 0x1acc00e80251baa 0x18e03183850712) (w 0x4cc0318d4f02e9 0x76359801d004a 0x391a031c2c91c59 0x36a46bd41338592)) (q (w 0x7435b413f91a6 0xcfc0bfc73902eb 0x82e6fa8aa6834b 0x1d3a116c15f0661) (w 0xb6c4074231956e 0xe244748d090116 0x385475c423586fa 0x8d4474808b101e))) (q (q (w 0x300c4e44235815e 0x95600e83a30682 0x99c17782a706c1 0x8d213ac01d072e) (w 0x22c6e5423586a2 0x83c11a42a19f26 0x2e04560806e859b 0xb5e12f8d1b0432)) (q (w 0x204441082cd101e 0x22c04880971036 0xb545138281056e 0x74107813f072e) (w 0x289c16b88e8812f 0x249448f88fb072e 0x7440a807d0106 0xa0415b8097046a)))) (q (q (q (w 0x1f6107813f05aa 0xe8c07e83411909 0xa5c54082a103aa 0x4fc03e8a27072e) (w 0xa6c16a828f041e 0x3f413a4097803a 0x8d60e981d50296 0x25c00b8967101e)) (q (w 0x4fc14b828f0116 0x25e16a8a27041e 0x5c4b3823511d1 0xcf2166ca27041e) (w 0xb3454082a10f56 0xe5c4ef42cd872e 0xb5e00e820f027e 0xa6c16b8c030599))) (q (q (w 0x83c09f8297051e 0xb5404b807d144e 0x25e6358f1680fb 0x14747118b2d1785) (w 0x19e400b4297803a 0xb3632e85ec8537 0x16ea16bc9d5002d 0x19c400b42d98cba)) (q (w 0xc0e32e8302862f 0x5a18dc01d0b31 0x7434c43318d06 0xdae00e869a86c3) (w 0x5a1cac4c9002d 0x743234399899a 0xfa600e8642877b 0x165a20ac01d0c89))))) (q (q (q (q (w 0x19b400b4419803a 0xc1632e83048837 0x1922180c65d0601 0x1974444441f803a) (w 0x112632e85b8888f 0x2bb223ec01d15a1 0x745e1448f803a 0x12b600e89c8892b)) (q (w 0x277225ec01d14f1 0x310400b44c9803a 0x134e00e8bae899b 0x5a28dc01d0fa1) (w 0x742c7451f9012 0xe4600e83908a67 0x284a29dc01d1321 0x743fc453d803a))) (q (q (w 0x15f600e89c68ad3 0x229a2c6c01d0ff9 0x74646458f803a 0x165e00e899c8b2b) (w 0x5a2ccc01d1481 0x745fb459d9822 0x16e632e8c008b6f 0x19f22ddc65d0cbd)) (q (w 0x743ce45c18cba 0x175632e8c7a8b8f 0x2ef22ecc01d177d 0x34ac00b45db8cba) (w 0x118632e84608bbf 0x5a23dc01d08f5 0x744d045e392fe 0xbf617e80168bdb)))) (q (q (q (w 0x26322f8c01d159d 0x743c745f3803a 0x17e632e8e3a8bef 0x39222fdc01d0fb1) (w 0x7473845fd803a 0x180e00e8d1a8bff 0x1a52303c01d0ed9 0x7474b4615803a)) (q (w 0x55600e81548c57 0x265a31cc01d1dc5 0x747204641803a 0x191600e898e8c87) (w 0x311a31ac65d0c69 0x197475a4647803a 0x192e00e88868c93 0x2c3a327c01d1d1d))) (q (q (w 0x745ab46518cba 0xc9e00e83268cab 0x32e222cc65d08b1 0x19744b2465b8cba) (w 0x19ae32e8f268cbf 0x162a336c01d0f61 0x747da458b803a 0x4de00e81368cdf)) (q (w 0x5a268c65d09a1 0x2f0400b46718f3e 0x99e00e82668ce7 0x19d600e865d0ce9) (w 0xb1233cc01d14b1 0x7438b42c58cba 0x137e00e84de8cfb 0x3a0a341c01d15e9)))))) (q (q (q (q (q (w 0x741fc46858cba 0x1a1e32e8cb087f3 0x308a1afc01d06bd 0x7401d468b803a) (w 0x1a3632e8c368077 0x2c72349c01d0da5 0x197460446958cba 0x1a6e32e8b0c8d33)) (q (w 0x384234fc65d1611 0x7433346b3803a 0x113e22780168ccf 0x3e8a073c65d01cd) (w 0x64400b46b7803a 0x154e2a980168323 0x3d2a35ccd2f002d 0x7403746bb803a))) (q (q (w 0x1b4e00e8e2280df 0x246a36cc01d1cd5 0x7459a46db803a 0x111622280168dfb) (w 0x3eb2381cf07002d 0x746214705803a 0x198e32e86628e2b 0x279a38bcf71002d)) (q (w 0x3f2c00b4723803a 0x7432e86fe8e4b 0xaf600e82bc8dff 0x3f1a035c01d00d5) (w 0x19740334727803a 0x197600e8e6280cf 0x472056c01d0159 0x7411f411d803a)))) (q (q (q (w 0x119e00e8466847f 0x5a00ec01d01e5 0xa5400b40f38f06 0xdf471587ba802f) (w 0xc1398c80852b 0x1cd617784ac8e67 0x182a341c68311a5 0x24aa305c58d0b5a)) (q (w 0x1a0c46f473f8a1a 0x23d42f688f28d07 0x21e44cd83bc8e83 0x2a8c6a0474f9106) (w 0x199a3abc87f1102 0x1b5c1748c29062a 0x17ac036431582ea 0x23cc75988cc8edb))) (q (q (w 0x29bc24a477991ea 0x1af4474477b91da 0x22023bfc8f711da 0x1ba3c1c86103ba) (w 0x19ec29d478985de 0x56c09b478b8ce2 0x1e3e05788cc8f1b 0x23823cec25709bd)) (q (w 0x36a4205479f8d7a 0x18ec2288b37182a 0x3bac468880109da 0x2ac40084ed0b76) (w 0x2b34469880d0d0e 0x234446d863d0d7a 0x153c46a85490492 0x1962205c505109e))))) (q (q (q (q (w 0x1df401282d10bba 0x2a430686091bb2 0x177631088df082e 0x177431ecb9d0b75) (w 0x924057858d1666 0x102c4708cb70baa 0x153c46a85490b22 0x141418e8477109e)) (q (w 0x17761c887988817 0x21b2205c2490816 0x1a1e0ee81e7160a 0x213c2a788d50816) (w 0x141434384948817 0x1a1e2058249109e 0xf3421585670b75 0x23543c6878e8857))) (q (q (w 0x924427840b0d0e 0x285c34f8e848817 0x2bc466815b04f2 0x15f460d87690f2a) (w 0x141446888db11aa 0x102c46b8249109e 0x11645ed815884f3 0x157c46888db0baa)) (q (w 0x3f420588d704f2 0xadc0208c1482b3 0x30ec6c583bd070a 0x11dc5d9880111c2) (w 0x213434d818f1476 0x3c7443681811496 0x12cc46685431536 0x1b5460d84ff015e)))) (q (q (q (w 0x20bc1c8857d0f96 0x1144310845917b6 0x234446d865f0baa 0x18f4124884f0a0a) (w 0x102c46b82790abe 0x23c25b404182b2 0x1a6c1c58bb282b3 0x15f460d879511aa)) (q (w 0x141446d8df11122 0x9e6020857510da 0x9e45e38e331895 0x234446d886d0aea) (w 0x300c27f42798082 0x14142be84bf1836 0x10456e88d50492 0x28f429e427984f2))) (q (q (w 0x6d2228c7950817 0x2cac29d445980ae 0x14141c583a30682 0x8ac16544b78082) (w 0x213c0f388d68457 0x234446d8c191436 0x14ee2a48fbc8597 0x14ec6338b3d11a5)) (q (w 0x238428e8c5911ba 0x30141c58c7d0682 0x7ac0f3880d109e 0x14ee16585490492) (w 0xe8c0d387e50461 0x305447083850722 0x104208804b00ea 0x20347758b7307de))))))) (q (q (q (q (q (q (w 0x235c2ba884f03ca 0xb2c1e383c90a76 0x92446888db105e 0xe8c1c28da880eb) (w 0x3bac67c82cb874e 0xe9403e88b28823 0x3b2460a838914a6 0x7a446b8a17009a)) (q (w 0x234446d8411101a 0x122c7df407d80ea 0x301467c8a9111c2 0x235c03a85490492) (w 0x14ee03e884f0aea 0xd2c67c8da91935 0x2034024838b0746 0x1f44278c190a76))) (q (q (w 0x1d646888db00ea 0x13241e285ab0535 0x36a41ed85eb074e 0x18840d3855311ba) (w 0x13b427184cd015e 0x234c47084770082 0x399c2d286dd0ade 0x79c43688d719ae)) (q (w 0x234446d884f03b2 0x1f6208882f00ea 0x36a21e2c45d0c75 0xe2c60283a51c86) (w 0x1aa203ec07d00ea 0x3462208c38b16ca 0x1aa46b88323027a 0x33e209ec38b0b46)))) (q (q (q (w 0x235a22ec82f143a 0x1d422e81eb027a 0x4f6602807d101a 0x104446b81eb08b9) (w 0x234446d8c05027a 0x4f603e880d00ea 0xe9c652813f1165 0x3b2450e8cf9182a)) (q (w 0x7a441788d71c66 0x203409e884f03ca 0x234446d807500fa 0x1f600180b480eb) (w 0x36aa09ec8c503a5 0x27e4466413f82e6 0x40c04c89db004a 0x359c46e441180ea))) (q (q (w 0x9e40d382490722 0x360423b84ab11c2 0x236c4688e2717b2 0x2bbc61a853488bb) (w 0x12d426080fd020e 0x1044784867d10da 0x1b54417888b11b2 0x9242be87691836)) (q (w 0x26bc469410791ba 0x360446d81a7020e 0xfc4202856111aa 0x30b42d285491d9e) (w 0x2f64713827908ba 0x1112083c8db11a2 0xd413c81930716 0xd646888db0ae6))))) (q (q (q (q (w 0x224459802b10d9 0x203401a88d30116 0x18cc5ed4035820e 0x168c7a38b830d56) (w 0x1632083c5750716 0x11dc20c4249933e 0x11767e0893c8823 0x174a264c4bf0ccd)) (q (w 0x181c43744ed8492 0x214447588ed1e5a 0x15be796877a8a77 0x16ee6b98d1d10dd) (w 0x24aa2eac1150b6d 0x152437e460799f6 0x18f62c68ddb0f9e 0x23ca32fc2d10625))) (q (q (w 0x1062343c039015e 0x3b0477d4487890e 0x423bdcd691796 0x4c1c0834b069a) (w 0x6dc06a8a670f1f 0x31fc4ff807901de 0x2c2bc838b1522 0x21f40ee885c8f57)) (q (w 0x12405d47ad9276 0x2ee17084a307a6 0x336c0d3862d1551 0x21443d8c6770ce2) (w 0x1468180d9015e 0x1ece170800b0026 0x215c3d980f10f1d 0x1ec05d84f10ac6)))) (q (q (q (w 0x1ece00580130a92 0xb8431b84530cad 0x2bc3d8853a88a7 0x158c495878f1a06) (w 0x77407884e509e2 0x152470e87b30176 0x1eb41708013000a 0x2c76a845300f6)) (q (w 0x18de3d580751522 0x367466d86011ad1 0x14ec2868fb90ce2 0x21dc07e8d03015e) (w 0x139427885630f1e 0x3b7405d83c901e2 0x1ec31b8879108e 0x1d454887ad08a6))) (q (q (w 0x2c3d58ed505c2 0x2ee2a480050026 0x13961bf803f0291 0x13c61a5834d0019) (w 0xe7c0a483851ea9 0x13cc272874b09e2 0x38e41e944eb89d6 0x21e476e84eb0946)) (q (w 0xb843d680bb10e6 0x114e5488ed508a6 0x1d82275c4f1074d 0x115a279ca0b03ba) (w 0x387427584f3007e 0x1eb41708a9108a6 0x52229c0bb1daa 0x1a00aca0b03c6)))))) (q (q (q (q (q (w 0x3d400a837f1456 0x65c63e8079036e 0xe2c2bc856b0176 0x65e5488453198a) (w 0xe2c0cb84f10745 0x3e320cbca9108a6 0x65c29dc4530716 0x180666f8d96832f)) (q (w 0x13ac1cf837f0e95 0xe2c29d8a910c02 0x2ee22980bb032e 0x2ec0cbc38b14cd) (w 0x65c3d640bb88a6 0xcdc19182cc832f 0xe2c2bb83a50746 0x329455344538176))) (q (q (w 0x14ee5288f8909d7 0x2a9c522899b1f7d 0x5c6028d19069a 0x1d44fa854908a6) (w 0x143462c44538176 0x27d41d183410aef 0x367443f838b00ea 0x3ab429d46019106)) (q (w 0x14ee1c5886b1c1e 0x1c34754808303d9 0x219c43885af0f4e 0x3bfc43a40838c0a) (w 0x105c04185cd03de 0x3a942bf85310b56 0x15244378137097e 0x21dc433887b0332)))) (q (q (q (w 0x15f43b48c1b0546 0x2bc4fa853d1576 0x2ec22986010a76 0x92041c56b00ea) (w 0xe2c0b28f8904ea 0x15d42b5892b11da 0x19dc42841ed8382 0x3ee441b41ef90ae)) (q (w 0x14140f781d91062 0x1d408a880516e6 0x7be0e080af1c3a 0x3ccc50d81d91065) (w 0x38742af854903de 0x76442e41ef8382 0x19b20f7c1ef107a 0x20dc41884bf02ca))) (q (q (w 0x2bc7d081ed03c2 0x7bc2b580750e0e 0x12b20f6c5490382 0x36ec41b8137180e) (w 0x3d3a0f7c83105de 0xd040f742b98572 0x20f40b88c0500ea 0xbbc47541ef9052)) (q (w 0x23b2229c4ad08a2 0x1ad470785319c02 0x143c476453b8072 0x1ce472f84531b06) (w 0x1d4084853b02ea 0x15ac0f7838b015e 0x7be2a481ed0aea 0x73a29dc12908a1))))) (q (q (q (q (w 0x28a40598adb00be 0x286c36e83ef0826 0x15c42b681ef00bf 0x1dac0948fb8839f) (w 0x17da094c15b0212 0x34240ad82ef1d56 0x172c2e4885d1b4e 0x1d40f78213041a)) (q (w 0x4a47cc44139dd6 0x20cc03a8549015e 0x104c0e783c110a6 0x240402f41cf83de) (w 0x15b40f781cf125e 0x20da02fc5710abe 0x73e40b885703ca 0x1d40578129101d))) (q (q (w 0x157c0e7854903ca 0x14ec256441383de 0x214401c82ef0212 0x73c03a8413015e) (w 0x104e0f7855f00be 0x209c057878d1061 0x17c0e784131b76 0x17e2af81ef0a92)) (q (w 0x211c057812910dd 0x157c02f882910ee 0x1d40f781ed0a92 0x4a676e887880bf) (w 0xe8c0e7c3410959 0x14ee03a8413870a 0x12c24b84a31de5 0xe4177853b1dd2)))) (q (q (q (w 0x2bc789810910a2 0x79c429885d00ea 0x3bac2a483c9078e 0xb6c4f745af83de) (w 0x14ec39c8ee91b06 0x1e5401c82ef0f0a 0x2bc789810910a2 0x214c2d78a5510ae)) (q (w 0x3bac03a81e710ba 0x73c1d3453b83de 0x104c6f141cf85b6 0x23b401c82ef039e) (w 0x3bac03a80af0212 0x1e320e7c05f0a76 0x361c20844139b76 0x3ba43a1804b13ee))) (q (q (w 0x1d41b783851692 0x9566dd82548823 0x159c12a8ac10821 0xbbc20988370ac6) (w 0x20e441380af1062 0x152477581cf1066 0x7bc02f812900ea 0x79442c41cf83da)) (q (w 0x7b66f388191072 0x17e0f7805f039e 0x73e0e989d115d5 0xe40e7878d1255) (w 0x17c2a480af11da 0x7a475041cf90b2 0x190c6b041ef9dce 0x379400787710896))))))))) (q (q (q (q (q (q (q (q (w 0x52c0d681410232 0x93454981d31826 0x7bc1068045194a 0xdbc1c4837d070a) (w 0x1d402f83a3074e 0x203a0a0ced5039e 0x20820d6c85103d2 0xbbc037886103d2)) (q (w 0x304c0e9814b035a 0x7bc5298635058a 0x73c0a0834d0696 0x50602f8ed500ea) (w 0xe2431a83370749 0x1e3447341cf9522 0x1524026890110a6 0x34220f7c55f00be))) (q (q (w 0xb340e781ef046a 0x17c0a0856d1d92 0x1e320f7c075072e 0x3b6c7508d09183a) (w 0x15240f78c13194a 0x15b476482cd039e 0x32fc02f81410abe 0x17c76482cd039e)) (q (w 0x2a120e7c1410ada 0x1ce42dd8635042e 0x33405781750682 0x1fec2068403081e) (w 0x2a4450d8bdb1e3e 0x15b402f820f0422 0x27d47be81410ae2 0x34220f7c1cf00ea)))) (q (q (q (w 0xd2c5538edb0cee 0x152420780af1526 0x17c7be804d0abe 0x167c0f781cf00ea) (w 0x76c40e41ef8282 0x9367998a1b1f02 0x9341e581ef1e3d 0x5042b881cf1efa)) (q (w 0xdbc533414180be 0x369c68481510c86 0x2f1c1098211125e 0x3ccc03a855f009a) (w 0x3e62026c05f009e 0x13448080af0cee 0x157c0278f8100ea 0x1360a0805f0a92))) (q (q (w 0x3c00984f310e5 0x2a243ca404f8012 0xe146f14151897e 0x383c5298ca5039f) (w 0x22fc0e3827483df 0x774476814f03de 0x9d20f7c9e300ea 0x71e0e3824d838a)) (q (w 0x21440e38f871825 0x7be4f1807503de 0x383c5298ca50725 0x334344804a84ab) (w 0x11c2b185670c3a 0x21dc12b8881069a 0x3e2c1ab85fb154e 0xdbc1c486a3070a))))) (q (q (q (q (w 0x327a023c9e310de 0x50402681ef0696 0x3bac55340cd80be 0x1b5c0238c99019a) (w 0xbbc12a802502ea 0x13c4f181ef10de 0x1343d6807513ea 0x13f2023c14100be)) (q (w 0x290c240858509b2 0x23442ad8c0a809b 0x44c64a404f91b6 0x19742c08479021a) (w 0x1d4467888b11b2 0x33601c857d13ee 0x33434584d709f9 0x306c2c8807514ae))) (q (q (w 0x237401c857d13ee 0x235a066c8cd034e 0x7047d080cd009e 0x9e25f8026809f) (w 0x233446d81711121 0x12da066c0410072 0x235c06684950a92 0x33603a850504f2)) (q (w 0xc020b8cda10ddd 0x1e7c46b41ef8632 0x1e32162c07511a6 0x3a8476d8d091bc2) (w 0xc660848d82859b 0x14f219bc5490c71 0xbbc0c143939576 0x1ec1e382468307)))) (q (q (q (w 0xacc149805108ae 0x11946f54051955e 0xa4e3fa857c848f 0xc72208c6b50049) (w 0x10a447685310906 0xcaa209c039101e 0x179c30983851cda 0x12841178d5b0de6)) (q (w 0x283418280e303aa 0x6141ea867b025a 0x26142f486f70302 0x22e43d18675091e) (w 0x203c29884130906 0x4246ba842911e2 0x23b44668831068e 0x5b402840e38072))) (q (q (w 0x8ac5578a010562 0x157c6a14051859e 0x3b445cb854902a2 0x35d40a5842908be) (w 0xe446688310212 0x23c402880e300ce 0x2832028c03911ce 0xe8a033c181030a)) (q (w 0x1440fe8ca51b7e 0x1460578c1303a6 0x83410981471839 0x2bc47840e38422) (w 0x157c51c41518f1a 0xc1655c841e82db 0x15241e581511e65 0x5b4071892f1472)))))) (q (q (q (q (q (w 0x17dc172829a82a3 0x23c4461815b0966 0x5442b48a87015e 0xdbc2a4892f01c6) (w 0x1a9c51c8f3302da 0x17242e583cb0b8a 0x3ba43cb819682a3 0x24ec108820d0426)) (q (w 0x172c353838b0af6 0xf4451c81510b92 0x3cd424a416d879e 0x24ec108820d0426) (w 0x28e42a4816d02a2 0xdbc0c140e381c6 0x158451741518682 0x3c7c402416d944a))) (q (q (w 0x102c27f418381c6 0xa4a106c50d032f 0xf54259845f0852 0x22d4718421181fa) (w 0x494018811f076e 0xc0a109c0e301b2 0x1184565827b041e 0x2bc0438fd484f7)) (q (w 0x10a428688791032 0x65c017800308be 0x12cc07e845f0852 0x494018821315fe) (w 0x2d1413d430381b2 0x3cb4071800309ca 0x295c0a483411b06 0x5d460d873909fe)))) (q (q (q (w 0x138c27483950afa 0x117c2148303092e 0x47c25983b701fa 0x2ba41098aff0052) (w 0x49401884750a7e 0x3b52109c0e301b2 0x34a42db427b99e6 0x355c1db8e328607)) (q (w 0x38c08f821301b2 0xf341e4812518a2 0xcae06c8213099e 0x1f721e4c50d09fd) (w 0x4941958b190062 0x133c27383cd1aae 0x1392195c0d90426 0x139c27480e3195e))) (q (q (w 0xc26783cd0872 0x47c195803108ea 0x364092821318ea 0xcae0f188168427) (w 0x20c200ac0150e95 0x64a1e5c86f03c2 0xf3e07183b70fde 0x169c2d28b5d18e9)) (q (w 0x3641db812113e2 0x4861e78ae901c6 0xf361e68427099d 0x117c2148d87032d) (w 0xf3e09084b301fa 0x65a1e8c53f03a5 0x81410182071e6a 0x3f422f84290862))))) (q (q (q (q (w 0x48406c84b3076e 0x48610983cf0236 0x84c1e68cc90871 0x84c1e8812101b2) (w 0x48410884748243 0xbbc76388ec8243 0xe6c03a821f067e 0x27f42be86d512da)) (q (w 0x87c31341978a7a 0x65c43f886d10de 0x2a820cbc53d13fa 0x180a103c0e314a2) (w 0x38c1e942118542 0xf360718a108427 0x2c0a1e7c0e31435 0x38c52a43d181c6))) (q (q (w 0x64e071819287a7 0x2f6a205c0e31709 0x38c008441381c6 0x36071800c8023) (w 0x12ea003c0e3000d 0x38c389443181c6 0x112e07187708873 0x2d9a112c0e30449)) (q (w 0x38c682445781c6 0x119607185de88c3 0x285a23cc0e3163d 0x38c69c448f81c6) (w 0xfbe07183ee896f 0x2bca25dc0e313e5 0x38c55044cf81c6 0x136607186f289af)))) (q (q (q (w 0x3782273c0e31b5d 0x38c2fc44f381c6 0x14fe0718bd88a77 0x9a22b6c0e31b8d) (w 0x38c5ae426981c6 0x15ee0718b688ae3 0x128a11dc0e30475 0x38c0d544a381c6)) (q (w 0x161607186ee8357 0x2c8a2cfc0e30dd1 0x38c33945af81c6 0x17160718cc68b77) (w 0x2f1a2e4c0e30eb1 0x38c1c045cb81c6 0x125e07184968703 0x29a2137c0e304dd))) (q (q (w 0x38c0fc45df81c6 0x17e60718cee83f3 0x1a6a300c0e31b55 0x38c34f461381c6) (w 0xdfe071837e8c4f 0x1ca31bc0e31761 0x38c317407381c6 0x18e60718e168c5f)) (q (w 0x38ca338c0e31fad 0x38c042467381c6 0x19d60718716810b 0x6ca136c0e304d9) (w 0x38c39241b381c6 0x2ae07180aa8cef 0x63a2adc0e30ab5 0x38c075418f81c6))))))) (q (q (q (q (q (q (w 0xc4e071831281d7 0x389a344c0e31e3d 0x38c09f469b81c6 0x1a7e0718cfe827f) (w 0x197a083c0e3020d 0x38c272465f81c6 0x13c607184f089cb 0xb320b8c0e302e1)) (q (w 0x15e465540e381c6 0x3d40db42cd8716 0x1a8e17781a68af3 0x2e9c0d38ac10f11) (w 0xb44012825f0c06 0x235c01c893f056e 0xdc41b946dd91da 0x55c0a985fb0d7e))) (q (q (w 0x86410e878905de 0x227c5d381a706e3 0x9446b89391206 0x181c17c43738072) (w 0x2b8217cc19904be 0x25c6f146e98212 0x734374883919b2 0xe449f890505f2)) (q (w 0x52c382409791ae 0xdcc04b42f986de 0x14f44fe8025127e 0x25e01c81750dae) (w 0x25c42c838b0749 0xe9c6a784d6812f 0x2bdc59c437396fa 0xac413e8b610566)))) (q (q (q (w 0xd040e6853d13fa 0x23b404b88d70072 0x25e36e83a70dba 0x7361588a5304f9) (w 0x27f45a182171cb1 0x235c47680390a7a 0x73a155c1d30556 0x364c1d383a30592)) (q (w 0xaac36ec341039f 0x5c14a8b128557 0x27d41a586d911ae 0x378a14ac2ab11ae) (w 0xa5468842ab94a6 0x31720e7c1cf1a9e 0x353c155429585a2 0x73c1688b7d074e))) (q (q (w 0x3245f084c6839f 0xf6c33e829309aa 0x3262db8053012a 0x110c0968ca70261) (w 0x173c0d3887e8557 0x1ba40c48cf50c96 0x1ce44148fa1068e 0x1fb42be8c1b02ea)) (q (w 0x2e841638e64898f 0xc6c23b899b0a92 0x19e2163c50d063a 0x197226ac8291f42) (w 0x131a2e7c8791336 0x337c27544c79f6e 0x26ac26f44eb94a2 0x19e601c83b1075a))))) (q (q (q (q (w 0xb446528cdf040d 0x8940bb81ba840f 0xebc1d88b1a8377 0xe40d383938726) (w 0xebc05788e4875f 0x87c12485d6875f 0x1bba379c8b70ddf 0x1c1e48583b10756)) (q (w 0x14f45ac812b0bad 0x242c16883b10756 0xec41d586f3075e 0x22da379c3af1216) (w 0xe41cb88e50faa 0x19e447246f38de6 0x1bcc48782d1052a 0x22dc1cb86ee852b))) (q (q (w 0xeac1d7890b052a 0x2d6c48542958762 0x9241d883ab034e 0x9261248b5a8cf3) (w 0x239445b83970725 0x69c38346ef815e 0xe5e45b83970dde 0x244c1d883ab0491)) (q (w 0x242c22f8429052a 0xe4e01c83928493 0x244c1c980390cf1 0x1a5a1c9c8e5052a) (w 0x11a410b863f137a 0x1dbc59985d10bae 0xeac29e858d16b2 0x242c1cb83b1075a)))) (q (q (q (w 0x92447d82951226 0xebc1c981470726 0x64c2394249919e 0xe4e2518656852b) (w 0x1f1a1cbc5610b51 0x6321d5c9630d9a 0x920c6c5451966 0x17c24a43ad9d12)) (q (w 0x12521d7c5491b12 0xa442b643b18a3a 0x128e66584fe8523 0xcfc6b980531d6d) (w 0x9244dd873908c6 0x15342a589b28b53 0xf5428d45d18492 0x14d423b845a8c7f))) (q (q (w 0x57c011875e88b7 0x16dc149850b00a6 0x195e12484bf08a2 0x1ad40a382d11b6d) (w 0x1a5e1648c1c8cf3 0x364c1d18dc1074d 0xb3c2f8880e8d6b 0xe447b8429056e)) (q (w 0x3b2441845f18cf2 0x23343e58a430312 0x144214868707b6 0xe46e88891041e) (w 0x17ac2f84429815e 0x19e401c88f70852 0x224410780510d0e 0xe940578a4d1ba2)))))) (q (q (q (q (q (w 0x4241a44429870a 0x33644188d75068e 0x14460e86870592 0x29346e888910c6a) (w 0x2bc466867911ee 0x1a5a028c4290072 0xd3a214ca4d0586 0x17c61048d9303fa)) (q (w 0x4241a48e2d0d0d 0x33644188d75068e 0x293421485f1183a 0x2bc466867911ee) (w 0x1443c044298072 0x293435a86790852 0x7f435a4051815e 0x274403341fd949a))) (q (q (w 0x35d41a4442983a6 0x4241a0867911ee 0x7f441888cd0d6a 0x1440d386870072) (w 0x2e8201cc147149a 0x17ac1b5405198d2 0x5fe01c817e828f 0x7c40fb8a831149)) (q (w 0xd2601c85dc83fb 0xc72276c03909d9 0xe432e45dd8a1a 0x197601c857c8be3) (w 0xe420bac03902e9 0x143c18e43918072 0x1a1e01c8dea8cf3 0x11fc047811104e1)))) (q (q (q (w 0xe41248deb092a 0x9c41fa811c8d2f 0x1ad612480390b26 0x212a028c0510c5d) (w 0x16b43ce462f8492 0xbf601c82fd19e2 0x2502366c0391211 0x1bbe2a4855f0d16)) (q (w 0x1752379c4971819 0x23840c088830296 0x156c41147078072 0x3bb40ee81db1282) (w 0x1c1c386c8631106 0x5de0bb81810026 0x1c340f085611281 0x291475147079106))) (q (q (w 0x3bc0a4834b069a 0x1dc0d547138092 0xd3409d89831d46 0x260c1d3413b8696) (w 0x124389813b19be 0xea09dc01301de 0xe444181150e0e 0x208c0f1803a8357)) (q (w 0x8940d588430276 0xe640bb85430026 0x3cdc4a08883022a 0x262c345413b8072) (w 0x4ec431870d17c6 0x150c2a480131282 0x45447b839902ee 0x1c34181413b9106))))) (q (q (q (q (w 0xe444181150ac2 0x5dc2a180130276 0xd24345413b8732 0x23844e7813a8357) (w 0x2c845e883ac8277 0x1416b844f118e 0x5dc1cc813b0026 0x1e82181c0390016)) (q (w 0xb5c181844f034e 0xe6409d8013000a 0x12b2002c00b02ee 0x91c349413b8072) (w 0x228c18042478072 0x255a0f7c00503de 0x256c20b806305fa 0x2eec34688a080c7))) (q (q (w 0x37c0bb8b2103de 0x314c74442d7800a 0xbf601c8177004a 0x3cda180c0af03dd) (w 0x2ea428183d5052a 0x45400984b30996 0xc0e29c8460852b 0x85c20685e712ad)) (q (w 0x19a419f84730b5a 0xa4c3eb89fd07aa 0x12cc08a85690a7a 0x256c06c81d71106) (w 0x5dc009807305b2 0x84c4708039000a 0xd262658013084e 0x250413d8f370639)))) (q (q (q (w 0x290c23b81930f32 0x18dc1f2829508e6 0xdb412b85ff12ae 0xd2447082ef11ee) (w 0x2c20b84270426 0x220c06f80d30996 0x256c18180d903ae 0x140bb801300e6)) (q (w 0x4c18185450072 0x3d5c69440d382ee 0xa560bb81d284f7 0x94470878904f6) (w 0x34c590895b000a 0x9ee01c88f702ee 0x3f457182170349 0x34c590800b03ae))) (q (q (w 0x23dc177827b02ee 0x12181c039000a 0x210c08088f70e6a 0x34c0f780e101de) (w 0xe4181888302ee 0x3840778843068e 0x3860f780d302ee 0x47e0708303023d)) (q (w 0x7be1d18ca50ce1 0x47e13d8341023e 0x1cd213dc5610ce5 0x1407080fd023e) (w 0x150a070c03911ee 0x118c38087990dde 0x220c070870d1a52 0x5dc06980130606)))))))) (q (q (q (q (q (q (w 0x18c17d40e191c2 0x2cbc59082d70d42 0x2d140bb80d30a8e 0x3840bb8a7301c2) (w 0x2c1808aca80c7 0x34c590806301c2 0x34e17e806382ee 0x37c0698c651aed)) (q (w 0xda40bb800b00c6 0x18c74440d382ee 0x35da06fc17703a6 0x2c06f8025118e) (w 0x37e01c817700c6 0x1292070c0391f49 0x208a069c0d306f2 0x3a2404480250456))) (q (q (w 0x34c01c8883124e 0x238408a85031dc2 0x306c06f84b31106 0x349401c80630afa) (w 0x3ca2069c30101be 0x12f206fc1770026 0x784123411f8072 0x249c42189750206)) (q (w 0x92081c9411106 0x9601c8e8903de 0xe7a0bbc36f06ad 0x218a0f7c2af17ce) (w 0x1b541a08583004a 0x40c4a0857d095a 0x23dc177806301be 0x220c08a800501a6)))) (q (q (q (w 0xd2c75140058072 0x144704025869a 0x14842bd4005852a 0x34e01c849480c7) (w 0x1ba206fc039026d 0xa6a081c039043e 0x18c33941379562 0xe42ea40638d3e)) (q (w 0xabe01c85b6852b 0x72a154c0390551 0xe419d41cb8072 0xbee01c833c85af) (w 0x4ba17ec039067d 0xe4299412f8072 0xc0e01c8c668603 0x15a219dc0390a79))) (q (q (w 0xe42c6433d8072 0xd2601c858e867f 0x21b4c2490d89 0x92436440018492) (w 0xde612486ca86db 0x15621ccc2490c51 0x9243a843ad8492 0xefe12483be881b)) (q (w 0x298a227c2490ea5 0x92435f44958492 0x12b612486c2894b 0x171a25ec24918f1) (w 0x92450c45338072 0x98e12482628a73 0x17b229ec2491a2d 0xe43f845598072))))) (q (q (q (q (w 0x15ee01c8dda8ad3 0x17ca2bec0391349 0x92468345838072 0x924730458d8072) (w 0x44612481108b1f 0x17fa2dbc2491701 0xe430145c78072 0x17b61248e8a8bab)) (q (w 0xa920b5c24902d5 0xe431542a58072 0x17fe12486f88be7 0x1912301c2491d51) (w 0x3162314c2490072 0xe4325462b8072 0x192e01c86bc8c8b 0x19b2346c039136d))) (q (q (w 0xe42c5466d8072 0x1a8601c87b68b17 0x145a35ec0391f7d 0x92405e45178492) (w 0x19f601c867c817b 0x137a2d0c2490b41 0x9241fc44df8072 0xd7e01c835e87f3)) (q (w 0x154201dc0390075 0xe434945518492 0x276124809c8d27 0x199a359c0390d65) (w 0xe435b46678072 0x1afe01c872e8d6f 0x1b62361c0390da5 0xe470346c58072)))) (q (q (q (w 0x1b2e01c87228d93 0xaf2369c0390dfd 0xe403542bd8072 0x1b6601c872680d7) (w 0x2b200ec0390039 0x9c2056c2490072 0xe408e42718492 0xa5e01c8296823b)) (q (w 0x65a071c03901c5 0xe410841978072 0x15de01c85768423 0xa4a106c0390419) (w 0xe439a42938072 0x114e01c84528ddf 0x18f2228c03908a1 0xe43bf463d8072))) (q (q (w 0x1bfe01c878c8df3 0x1e2a305c0390c15 0xe43a047078072 0x69601c81a48e1b) (w 0xc52341c0390d05 0xe42b743158072 0xb1601c82c48adf 0xdc2026c2490099)) (q (w 0xe437443718492 0x92401c80c88dd3 0x92612482aa8193 0xeba155c0390b9d) (w 0xe41d843af8072 0x16a601c85a88763 0x195a264c0390991 0xb9409d40398072)))))) (q (q (q (q (q (w 0x195e0e08e1c8b9f 0x63a389c1c11b99 0x195c094418f81ba 0x195e06e8a3a8253) (w 0xfe229dc0dd0a75 0x70432743f983ba 0xd461a8858a8c9f 0xde2179c2f300dd)) (q (w 0x11822c5c01f021a 0x373a38bc00f085e 0x8241194723885e 0x17945a084608413) (w 0xc3608475001e 0x28fc2314233885e 0x11dc2bd45e5822a 0x12ec2ae81828e4b))) (q (q (w 0x1e2440741838ac2 0x10440438bb51042 0x77424d88ec8abb 0x9d40438851101e) (w 0x5ec238818b0296 0x1d408a82330822 0x1c8a0bdc717085e 0x345423c4727834e)) (q (w 0x220455d85df0b56 0x1cbe3c482ef0676 0x1d4393817b10de 0x52c1198411001e) (w 0x10bc4b581850316 0x3c397417b8e2e 0x25ac0a582330822 0x614437842f10da)))) (q (q (q (w 0x1c8c0d387170316 0x233458a81548e5f 0x12cc22385e51bb2 0x2c007847907a6) (w 0x25ac0a582330822 0x1cbc0bd847507aa 0x1c5c0c58727085e 0x5ec2f085de82f7)) (q (w 0x5ee217872308ea 0x11f417884a50929 0xa1c131418b85ae 0x1b44cf833e8467) (w 0x10be38d85a084c7 0x111e08784f9097a 0x115e1e8845714c1 0x4ec32e86611fa1))) (q (q (w 0x11f61a381090d86 0x177e1f984431995 0x17961ab805906b1 0xff400c854d0179) (w 0x4c4096831b063a 0x14c39b86f513ee 0x4040f082d70d9a 0x640b18248817b)) (q (w 0x4c40e5831b063a 0x78437a86d513ee 0x198426940198202 0xefc17b81630a9a) (w 0x1b9c375872b094a 0x6c05f84e101da 0x784098812d07fe 0x62c2ff40bf861a))))) (q (q (q (q (w 0x58c010854d07f6 0x1e8c0e5831b063a 0x2fc37686f70e02 0x1d141b582fb061a) (w 0x2f400c87eb0e6e 0x6628e81e10202 0x2f640f81eb107d 0x6dc2f186110961)) (q (w 0x20d205fc89500f2 0x94c1a740ed868e 0xb441d38b7d0cb2 0x3bc456e8de682c7) (w 0x3d3a0c5c839059e 0x34410542498f7a 0x16444ff897119be 0xd2c1a68ee68417))) (q (q (w 0x12cc11289a685af 0xe1c1c18ee6844b 0xefe7ca85e685ef 0x2d1a15cc9cf0571) (w 0x75c43944b19792 0x99a0ebc0fd022a 0xbf40eb84d38296 0xbbc12b821702fe)) (q (w 0x193430c417f83f6 0xefc2f38ae30566 0x5fc1da83b30782 0x292c0d381fb03fe) (w 0x32b413f417f941a 0xed40ff817f03af 0x9fe057817f83f6 0x10442ea82b718b9)))) (q (q (q (w 0x95c5258411043e 0xed40eb827f0eaa 0x1d6a0ebc1ff03f6 0x2dd447e43bf9d7a) (w 0x141c57744e183f6 0x12fc11683010a16 0x1da460d83db0a66 0x82457143018cba)) (q (w 0x300c062420984fa 0x19f445e85868a0f 0x7540e980fd0296 0x1da444e82ad0ece) (w 0x13840fd81d70cba 0x17e2156c27f0eaa 0x52c0ca815506de 0xf6c0c4883303a6))) (q (q (w 0x197460d82571496 0x9fc3aa84e103f6 0x99a156c2ad141a 0x314505450b9582) (w 0x138432e8c1b055a 0xab6601827f0eaa 0x204c0eb827f1441 0x7ec156874b0112)) (w 0x2ad89c2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(2,131956093378672),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,67705675727151245697269793),(11,131957100290162),(12,16617317566365621263935386220306333721),(14,56220806644775441016283158),(18,1080965626938466416),(19,846849518568709254457613467720),(21,11745353782),(26,15100780598),(27,708171221535739103332985470998),(28,2332729673507765100705650724560918),(29,8080367511959618453526),(30,123323051687098433394622482),(32,119307481538614),(33,132506252230801),(34,6789163014883785252999),(35,995382389537398817),(37,7822356348138549485713),(38,68623768606604394096035635098511073314),(39,66195551326150159122030615),(40,1085496717980942542),(46,16443211957),(47,121506236358689),(48,6494028627100384239752),(49,1013423728632242329),(51,8080511661237051899962),(52,1053962173465280683),(53,409868250168680467),(54,13208386729564038815782),(55,481917599077490714),(56,981886984019738776),(57,1058466322848432282),(58,442401),(62,981886984019738759),(63,55497439296893703018429273100930793489),(65,67708000070954872702509086),(66,1085491219952844953),(75,8892384608998594437216),(78,23575750736072334194589702),(80,132506252337346),(84,130305752514731),(85,8670956122272788218050),(86,19109863487005265641663488428377161762),(87,187),(90,981886984019738762),(93,1085490670330953761),(94,8486186900221437157409),(95,12254373960559955087875172556066847569956777475165241195233394),(98,1540287703919747094),(100,282281462117691515710375976982),(102,14563565622),(103,990895282651816076),(104,16174620825),(105,53332488683552),(107,132506990534801),(109,16443531378),(110,15101288643),(111,63228093358106),(112,11677589535),(113,554663030920018898366984585331),(114,8892267506062434107567),(115,986399379404505203),(116,8633913992795529773191),(117,8892344074953217671325),(118,927825091356991543),(121,129754990026866),(124,13208337187767436369967),(125,1884275),(129,1396172513025056793),(131,123708078719133),(136,14351814606019314769930),(142,481935193277063238),(143,3691397145),(144,14161666199),(145,8707921672962785812686),(148,1008893188419813409),(149,11812593703),(151,29319698112917294823981078),(153,1433769),(154,8670987639222432776239),(155,68312057287515953100423282),(156,8006823760835212615820),(157,30790016974870),(158,87421711597622),(159,1013430325702025373),(160,995381289220464673),(161,1085496717913727145),(163,1693415589211209784),(168,6369444195499552513718124802433079),(170,32989308600346),(172,2332724717515924859689271587758086),(177,132505111224472),(181,222846737750257574251306500102),(182,8302021228702559617179),(184,128105185665196),(186,432),(187,1414234190802993194),(188,707150362641645626),(189,14698537099),(191,8523233525602546958470),(193,557139818910561088037389991969),(196,188021186420761),(197,67707926369556870079979544),(198,66499000662538279307149450),(199,16175079643),(200,72846451614918130630205554),(201,1013426478418354370),(203,4665508871870804117311646257766422),(209,8892366568211067805864),(210,30239925518358),(211,1892466),(212,8634112168222302503083),(213,6510313504),(214,6862891436133170233377),(217,73753367385602229636931760),(218,1558308699096301594),(220,14765465781),(221,66196068195332123476000915),(227,4243016879570935881759),(229,1288047087694594070),(230,1053944579198673034),(231,128657894269024),(235,783720353205665926),(246,1008892088639684641),(247,94907466034297268154622002),(252,98967590600871),(253,873792345753075846),(254,196828017057827),(255,124804368777350),(256,14905419600110310195234),(257,873791246241448070),(258,873793445264703622),(259,132502896484505),(260,70730646787495462549143686),(261,8892042298590455668769),(262,6510231574),(264,8486430094597690875946),(265,116561924391106),(266,107214464712872),(274,71032472508618835846471763),(275,10847144907794660253702),(277,127005338443921),(278,12766687180112651345939),(280,13872987473058905071670),(281,32945368614000418885812230),(282,716135566630379567),(285,8892389096105144869032),(287,12986944727089064566861),(288,1612345298024603689),(289,126455582638231),(291,436897547668422678),(292,7637740268270436630666),(294,34758794277445106743369750),(298,788216806477275166),(305,517972787999858726),(306,10994736874783114616842),(307,517946396431958042),(308,98967791927435),(309,129204361732241),(310,8670987648569691291822),(311,8892344074954895663298),(312,14315123814493904920648),(314,4243016879570935824406),(315,837765199746654346),(316,123709621690422),(317,8302021235300166246553),(318,1053944578930204810),(319,1040425531965784198),(321,126034759864846841744384026),(326,1414190210337841178),(328,103915929821352),(329,5503500310),(330,30238717501466),(331,846730059950850073),(333,1099002567986659442),(334,120407060594828),(336,1035941173656936487),(338,401447),(340,1360113478899417126),(341,8855446048568198299678),(342,981878736809967750),(343,17594266632214),(348,8671010159968610672778),(350,936862529195171882),(352,123709756686490),(354,1080987069696376886),(355,871580818505882146703812067358),(357,12349218870),(358,16174915741),(363,833260499332366352),(364,15705333875),(367,1085494517682217105),(373,8264852962146884255774),(377,4243233054552072863763),(378,11289920813158069854226),(379,851272699087028240),(380,851265548905308207),(381,1396146674501730326),(382,1396146124410372118),(383,102266662445202),(384,2332732150294759455677591220117510),(385,508960090381549647),(386,13577591859452069085264),(393,132506923270320),(394,4243233067197262110767),(395,134705409843314),(396,11437499272096421175321),(397,1585320401323098144),(398,1585320401054597152),(402,6973684503214254375056),(403,66196141802114400808861718),(405,8043428987816059871263),(406,1085497265589026992),(408,16443416690),(409,499769),(411,106393626514793042782461984),(412,1396146124410445865),(413,420),(414,416),(415,424),(420,481935743771099215),(424,65894057876106442438860822),(425,487303293079914278590975320297710477918215),(427,1414163272303001642),(428,1414163272303001626),(429,1414163272302936090),(430,1414162721943142426),(431,481941791085035599),(432,206715971371064),(433,56826525286097205055880275287808753670),(434,1053962723153666195),(435,1008919577906774112),(436,1787947744971800582),(437,206715166064696),(438,1823976541990764550),(440,2332742053813671624023010051375133),(441,11812593836),(443,1085481873298555055),(444,1841990940500246534),(445,120409074057373),(447,101716369547399),(448,66800678679089828448092308),(454,990891434361176217),(455,990887036314665105),(456,413),(457,8892393609601316421777),(458,120410819158130),(459,1013430327178821789),(460,7464206540633027911432668638216264),(461,708167595791243854139286085654),(468,12349472925),(469,269902968788123807254502015010),(470,30226576990133590396829724),(471,8154172532891348377630),(472,53332488224793),(477,12027736546106740891654),(478,1657386792527724592),(479,7261696893457039315142356471570479),(482,1080994218401693837),(484,188022998581270),(485,6862900447730471485473),(486,123709555335362),(487,123709890822338),(488,1013430327178813634),(489,121510733349058),(491,1085496717980950733),(494,8855274888140710928435),(497,12027736546106405347334),(500,1657386792527921232),(502,113263121064070),(503,1013426478418247825),(508,30226724568576032986357789),(512,12618554814706701877270),(517,1085491219483205826),(518,1787984033285242952),(520,1425454),(521,1013429226861772953),(522,1657386792527921200),(524,1585320401323098192),(525,16443400306),(527,1657386792259289136),(529,12175256455500821782538),(530,32039412254177977467813894),(532,986390583647084602),(533,129207314784371),(535,1010260021052593840892802621510),(536,1085496717376848066),(538,981897982156300426),(539,1053955576194228362),(540,1085491220020101314),(541,56826586155609843855132955425151991814),(542,1630361895557537869),(546,117110606110834),(547,55497297305169081291326929475465396247),(548,15436898419),(549,121510599205058),(551,1824012830304206920),(552,63228026224662),(553,65893319875755049392463894),(555,1013430326574727322),(556,1558308699095908363),(557,104579721240475249228259354),(558,6125857220424669676987534625079343),(560,986402131405193370),(561,1288059732145463322),(562,8080592748572950347890),(563,2576043722911572390196602441432775893786509334),(564,1504246261309063238),(565,114363102126215),(572,986403780672684226),(573,13245271208861257801798),(574,63227824627737),(579,12987016787981905887309),(583,123708951249049),(584,70730204169238078947467402),(585,1099010266178748588),(586,1747451636638908488),(587,954878033860771985),(592,96768768532615),(593,465522895184273123025074393872189741940742),(594,1751918947952836614),(596,1085494517279621265),(598,1769933346462318598),(600,1058456975187476648),(603,98967926202503),(604,12765583798203610259485),(605,8302030249097497796802),(606,1012735900393213761052850970642),(611,711652310115606558),(612,63779392675890),(614,129757473316978),(615,1085484072456282306),(616,70730241049186286936604787),(617,698121168120897578),(618,391234995838513558926961934366),(619,810744701695393960),(620,12081045679),(623,58830449360938),(624,770195809891303502),(626,7969768143101006848135),(627,557137098458473517507625189544),(629,788216806745776158),(630,57181517660198),(632,101716369547403),(633,67707889489577873350295645),(638,1540287703315791951),(639,188022394601494),(640,188022394503190),(641,188021991850006),(643,1540318490648125519),(645,716135566630379562),(648,684626312023171088),(651,15052993577442018426905),(653,48383209693215),(655,1080992568530608242),(657,15034163405),(664,8264979098125117898785),(666,1558296054712582170),(667,1558295504352788506),(668,15089702383366206349318),(669,123709756219507),(670,255045873156951779398740230154),(671,1013416579323601041),(680,14942313110800872046621),(681,14765432946),(684,517972787932479526),(685,1013430325701976209),(686,70729023419956734390951962),(692,6936484731804904448048),(694,98967590625448),(695,8265123232005696733216),(696,1013431426891710658),(697,15101264029),(699,62129319977016),(700,6936791009569344266380),(701,53332488618016),(702,63779258556504),(703,1540284404378034201),(704,1585320400450560032),(705,57178295943193),(706,98967791960232),(707,12765628834750780792858),(708,12765561280205473407007),(709,1841990941372768266),(710,411077715827796721407849408258558233034758),(711,1823983689890258962),(714,13873626945170107465812),(715,63777177788441),(716,32438948806682),(717,12987016787981905428497),(718,129757070663794),(719,132506252411074),(720,1837523630058840140),(724,8782565626241584057686447997763590),(727,1085491218274820249),(728,194621209362531),(729,194621209395299),(730,1085496717980590253),(731,247605841542286926641138581510),(732,70730278001253119375802483),(733,70730462473201303583596658),(736,1058469622188712051),(738,123709756252314),(739,517972787932512298),(740,12617941163),(741,123708078497937),(743,98410049232918),(744,289712427268423716297037643828),(746,26391433527334),(748,3383355),(749,132505916776563),(750,193520556703776),(751,2028471242300673572443619741220870),(754,1414163272303001611),(758,15052993577442286829597),(760,6510215200),(761,436899196801646618),(763,32989308665882),(764,103365569912985),(765,481918149437308975),(766,3579078221850168524829),(767,34456525915544701768908806),(768,1013430325702008986),(769,14942272559708702466054),(771,8265123215508995792923),(773,517973337956999210),(777,1103505618529640563),(778,25233760344),(787,8670983143869679607923),(788,34458555287103333548621856),(789,62129319903288),(791,247613398214215838445227622410),(794,15772000371),(795,8523382166934332653713),(796,123709890887887),(797,1080994218401956012),(798,6936804496175144763424),(799,109407312994335),(800,3837386686476415598630),(801,517946946456313882),(802,6980042808),(803,29319808829438023770046493),(804,16174653555),(805,508960090113040416),(807,62266542601536204991356950),(808,8892389113697733558387),(810,409860003831472150),(811,1013430327245963474),(813,132505849667699),(814,428),(815,132506923270319),(817,203424281813093),(819,63779392602162),(821,123707139006579),(822,50583642456090),(823,12986944727088460570656),(824,103915124400275),(825,1013430876330541209),(826,8634089651325086744690),(827,4766908538978287266514122071662706),(828,1585320400517333017),(830,56630755057686),(831,67133518563449852033142546417290903586),(832,1675403390463148084),(833,8634004027399043727402),(834,856725237389638850566653460506),(835,53332220182560),(836,1013424279059447961),(837,193520556802080),(838,62129319837744),(839,1855545175863656528),(841,5906153494),(842,916146359718113031114648567858),(843,16617317566374689056132723329823137815),(844,120410416455795),(845,1013428676434567313),(847,1013428677307285661),(848,86446239720617418101612566),(849,126997552881715),(854,134155184078957),(856,128108541304966),(857,8264979062936450842656),(858,960673812940915499691307376719),(859,927820690223259674),(860,120958427046002),(861,711652310921109534),(862,6510313552),(863,124825907931286049741266966),(864,126457730384006),(865,63777580441625),(866,1008893188150919218),(867,14315123789751604543522),(868,1396148323769171987),(869,436897547668365329),(870,16926990841650492131721238),(871,16376365243),(872,1896072624640409638),(873,67707889196797712176250902),(874,3514655),(875,3547451),(876,18943649132875699966826963452874244130),(877,65894058065312060667445280),(878,123157047148601),(880,126457729998987),(881,1080987069696835665),(882,129207314800841),(884,170427993604121),(887,517946396499173398),(888,2892057),(889,8670924591576965587083),(890,3514649),(892,72543814246066556087255072),(893,129208052998283),(894,13577794533534693466192),(895,517964540789874717),(897,72846488481386329552527474),(898,481918149437284378),(899,8634022080282003963960),(900,1099010266179010769),(901,8892398117600668303566),(902,70730646787462470421659686),(903,14647165183078376472610),(904,15839289450),(905,981886983817388059),(906,12987543778957967622176),(909,1504253408134668358),(911,34155991763778151360233489),(914,114905475416096),(916,3547439),(921,129208052736139),(924,3547447),(925,981868287690530839),(926,3416379),(927,123159932780633),(930,1693417238075727897),(933,711649014735487006),(934,3187015),(935,911196412728069753011326812190),(938,1035908187906162790),(939,7342811701979354568379362254905374),(941,1080944184179867760),(947,1053922586415644778),(948,3514715),(950,13208386732862775025702),(951,3481935),(953,7600869300870537527440),(954,3187027),(956,886435798775119739300476305455),(957,73753367385609375925518508),(958,1053968764360220726),(961,8633787881006215995425),(963,39881586512057762335909090680954421278),(964,4243233054552609906714),(968,12765561280205473407005),(969,16174743697),(970,1540294300586934294),(973,1053944578862850186),(976,15705358563),(978,130307833077937),(983,103375628089504462335557650),(992,1085497268005109960),(996,569508638951760779114038394922),(1003,3416435),(1008,129207784661197),(1009,15839232181),(1017,1540294300586934342),(1024,1099010266179010764),(1026,711654513233231905),(1029,8633913997743332073631),(1045,810742502202212376),(1046,247615513981987629636415406086),(1062,15101288656),(1098,10671595659),(1100,927821796849270862),(1109,113261375897744),(1114,13893214406),(1117,131957033337009),(1120,1080977169931173935),(1121,12765561280206010277917),(1151,86871082917935),(1168,927840490828922958),(1178,916148173254470455440685531186),(1187,1035926881885814886),(1191,54408008319310170467590161),(1200,8855446057364291846193),(1204,129207314800721),(1207,132506990543023),(1208,16174653597),(1209,1035951067181686880),(1211,129206509478033),(1214,8264979067335235330075),(1219,1693417239149863009),(1220,8486484160886587252763),(1221,2892063),(1228,8855473062466563088465),(1229,8855148803293056737310),(1233,11745411217),(1235,1058466873409683663),(1236,15839617219),(1244,123709756661965),(1245,3547423),(1247,11142297321521979711530),(1248,13893156945),(1249,8855419025868775497821),(1250,10671595667),(1253,13208805619304965660710),(1255,1302675),(1256,10671562887),(1257,13577312604388663763017),(1259,123708951281809),(1260,2312442310330272334883283488047144),(1264,199018785882147),(1271,1441849),(1272,123709018415257),(1275,3514721),(1277,3514703),(1278,3449143),(1281,12617908281),(1283,113253321924639),(1285,1008886590141939808),(1286,837749804301860922),(1287,6862904954082770862138),(1290,132505044336785),(1294,1802413),(1295,120410416455834),(1296,126455582433414),(1297,856720400505552597449374777372),(1299,113260302041135),(1300,7674764354758795935880),(1302,32040297801453765893636102),(1303,14765744323),(1304,1085497268004839597),(1310,3449175),(1314,11611119761),(1315,1085497266461343889),(1317,80273610948662),(1320,11745468573),(1321,1433773),(1323,15033114678),(1325,12987016787981905813536),(1326,123705326420022),(1327,1008905283852566574),(1328,1013430877135847578),(1330,12483715218),(1333,87421711753363),(1335,8265123232005697019962),(1338,14698438810),(1339,8855419042361449373723),(1341,132503769120943),(1346,1053969871657287846),(1347,3416411),(1352,1974445),(1353,995414277253963912),(1355,126457260597382),(1356,16174424125),(1358,1612350795918393382),(1359,108207716004290062392279070),(1361,8633787858466026315806),(1363,810742502202261534),(1364,1085497268004847784),(1366,16175079631),(1368,134702792384664),(1369,1657386792527913008),(1370,127007553347719),(1373,3449203),(1374,132502963200105),(1375,1035947767102824487),(1376,1302555),(1377,132505916514461),(1385,7969898747490334834833),(1386,96768768680071),(1388,1630414672786972770),(1390,14698143901),(1393,1053944579131490442),(1395,1507389),(1396,114363102060679),(1399,2028466290842674116885172300431366),(1404,13208332681418425950255),(1407,129207314800838),(1408,72846488503903778604712080),(1411,13577312601639481630737),(1413,132506923581610),(1419,126038633780181512552374298),(1420,134156593750236),(1424,1058466323049865370),(1427,123708950904977),(1431,990912328639144083),(1435,15839494325),(1437,12685009069),(1441,1053944579131490459),(1444,11585073225236054728730),(1445,873778601320824878),(1446,109411771653779054783848495),(1448,3416427),(1450,8486511167094544711713),(1452,3449191),(1453,1612350795918622790),(1456,96768768565387),(1457,708167596529302768272017711126),(1461,114363102093451),(1462,129204361674891),(1464,123709018464408),(1465,123709555286161),(1466,1695939),(1467,1085491219147604166),(1469,1507377),(1470,1482928),(1471,1080967276340117648),(1473,12617941144),(1475,14698143883),(1476,15101264077),(1477,15101173912),(1480,12349464721),(1481,8892389113699881304268),(1482,1507501),(1483,15101296841),(1484,851282595832750239),(1485,15839469781),(1488,132506923532469),(1490,1008919576832639023),(1491,1035951066040360999),(1492,1540279456575709215),(1493,7600896314770914394139),(1494,132506923573449),(1498,95667175735327),(1499,11745443985),(1506,16175145129),(1508,124806650757288),(1509,134156593750204),(1513,132506990739625),(1515,129207314800711),(1518,132502963167313),(1519,129207381631133),(1521,10551803340134145040406),(1525,986403780672577695),(1528,12550660253),(1529,134156191015117),(1530,1540145),(1532,94904624852840169098043423),(1533,13577312604388730871887),(1535,12349415569),(1537,1302551),(1538,1507485),(1543,1058469622188753101),(1546,98967590600758),(1547,1085496717913841871),(1549,3514711),(1551,1693417239149862968),(1554,15638061257),(1556,11585037196439035723823),(1557,129207784169611),(1559,11811659833),(1561,62871669684270893469147274),(1564,16174940329),(1567,990912328639324365),(1572,8855419053355559501905),(1573,113259361779743),(1574,16175169705),(1578,107214464753839),(1584,120410818969754),(1589,120407194804371),(1590,132506923434129),(1591,15839494301),(1592,14765236333),(1595,93693780387187691532574747),(1598,16174776465),(1600,126455582638214),(1601,111838699712602522761609266),(1605,188022394576903),(1607,1612350795918622758),(1608,132506721845329),(1609,16174669990),(1611,130306826453197),(1612,103365435662481),(1613,792728652710289544),(1614,103375628089504463544025158),(1616,13097638680886774136866),(1617,129207314809039),(1618,11745435801),(1620,15200626076826045120544),(1622,8670987639222433071242),(1623,16376488109),(1626,132502896558225),(1629,1053962173465280650),(1632,8634112156672665083962),(1633,12987016787981637378080),(1641,132505044304017),(1642,8670987648019868237962),(1643,123709823770769),(1645,11342651537),(1646,12617949337),(1647,12147990681),(1648,522470889263398944),(1650,12349513885),(1651,13356040359),(1652,109411608748178),(1653,1896079222381535329),(1654,127005338452137),(1657,66498447057536491931697290),(1659,8855148803289835233310),(1660,101716369547318),(1662,711654512695975969),(1664,8265082710607321956496),(1668,837768498281513018),(1669,16174669994),(1670,873794544776331398),(1673,69518621698681120282239015),(1676,12080881816),(1678,11437499272096421175334),(1683,120410080534685),(1684,8855274911783164182555),(1686,8043496572600890507354),(1694,131957033541800),(1695,8634067138824709456076),(1696,13355929156955920621615),(1698,837756402579759239),(1700,13208386732862775025743),(1703,12416573609),(1705,101716571013289),(1709,127005338452103),(1710,1035941174596657182),(1712,927843787483856943),(1713,594280740356679543246790705208),(1714,8264979100320718872634),(1716,132506923630768),(1717,224308023312483),(1719,1053944579131490463),(1722,102264782659642),(1726,108207716328605866317365278),(1729,11437499272096421175318),(1731,15033630809),(1732,711652310518538270),(1734,8080547694432385982598),(1735,1053965468308422745),(1738,15772016813),(1739,1085466478122352670),(1742,127004197142558),(1743,128104917229737),(1745,132503232192566),(1746,1080977166776803382),(1748,98967925956662),(1753,123709555024025),(1758,132506923376816),(1761,8855364983771751915550),(1762,1053941280395296874),(1765,1035941169227751463),(1772,1053944571010342955),(1775,67707889381477186628796509),(1777,1008905284121591904),(1778,47153494062834282639663137),(1779,702645114417979425),(1780,66498447197157976588845200),(1782,878300894927724689),(1784,10200801303),(1785,1008885483583037465),(1786,51990009038567735256424479),(1787,1630433370859986986),(1791,102258473951255),(1794,927843789497942160),(1796,1053955572166901807),(1797,10671562899),(1798,8634112112688173015079),(1799,12617900177),(1801,134704738664600),(1802,12617883793),(1804,1058470171944280203),(1807,8634116660276319305863),(1810,123709555335313),(1812,8634112174271025766570),(1815,69521499557409053551149089),(1822,12765583798204147130397),(1829,132505043869801),(1832,132506722099345),(1833,911196412949700897872745807919),(1834,8855504611858042912912),(1838,262474119626695491017844785186),(1839,1286201),(1842,132506923434160),(1843,132506252443793),(1847,886435798775263854489156403279),(1849,123709756670109),(1850,990878240020267069),(1851,13208332681419029930031),(1854,113260301303855),(1855,86871619592215),(1860,1080977170870698031),(1862,927843788423381039),(1865,927843781712404511),(1866,8043708259925788049435),(1868,8080633257327412322444),(1870,981886976972283931),(1871,129205704016046),(1873,1080962878159519856),(1874,13651108582384392953911),(1875,70728027219221609805037674),(1878,1008905832937685025),(1879,702611573272993819),(1880,6862891410292029530143),(1885,1035907085978165295),(1886,13208377720164082704431),(1887,15235260584),(1889,708171222568765808353030750240),(1892,1482905),(1894,8855364976073895190575),(1896,8855450578559863816336),(1898,1008893188419747873),(1899,8670956114573656211590),(1901,981883686357368922),(1903,132506923622569),(1904,1080990368231456839),(1906,8043492068451037167649),(1907,810742502202146832),(1909,1417361),(1916,981888633891168346),(1917,8892389113697733558444),(1924,12618608857900418482255),(1926,8855274878243026100282),(1927,1035941170838364177),(1928,837753100084912186),(1930,837765199746654367),(1936,8264929567876005888033),(1941,8486484144393913065499),(1942,123157785288762),(1943,1035941173657387039),(1944,126454038577241),(1945,123709890822172),(1946,1008905284121591897),(1948,837748700830187551),(1950,15200626080675678322767),(1951,1053944579131260967),(1952,981871590654828571),(1953,104576031414278396255363101),(1955,15705317533),(1956,12987016787981636984849),(1958,111612242813067),(1959,932341339932147846),(1963,120410617389210),(1964,203417369329699),(1965,1630433364417265706),(1966,8892389113697934983342),(1970,113259898937422),(1974,11437814574651831443511),(1991,927843789497827386),(1992,7600761203478323535903),(1993,1035907082286850064),(1995,11745337489),(2000,10604445719),(2004,113262785183791),(2005,986395533261389980),(2009,132506654998697),(2016,91277847448039477437923375),(2017,120958695481496),(2018,14765236376),(2020,8486335537155780321382),(2023,12765664862996902928415),(2025,1058466322848080019),(2028,6862999539571422896186),(2029,126455582449809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c0448a211025 0x7ec13f81d709c2 0x5b60b68a7489c3 0x99c4d4869d0535) (w 0x16641728a4b0412 0x95c53a8a2f0296 0x13845f58a0d03fe 0x75c15683b5076e)) (q (w 0x3eaa0ebc1fb04fe 0x142a0fdca2f0ad6 0x3b840c4420984ae 0x157c2a9427f9086) (w 0xb961ee88e0855b 0x1aaa1eec01303ad 0xc8c55344e18a92 0x31c41de43238496))) (q (q (w 0x15242a787cb108e 0x220c6e1857b0722 0xd1c08086cc8a17 0x1294138453385de) (w 0x14b4234802307ea 0x34a234c08f02be 0x12522a6c4950a2a 0x23c08886970a2a)) (q (w 0x178e1b786428b33 0xb0c67e8df509d5 0x186665283a5059e 0x135a326ceb110dd) (w 0xd1c32246619676 0x1a7602f8fc48d2f 0x220a366cc031b05 0x191431585e91ca2)))) (q (q (q (w 0x1bae5c884108dcf 0xbbc32183330275 0x71e0e380748667 0x199425285c30d8d) (w 0x7cc177825904ba 0x1bde1a3862a8b87 0x55412c825d0b6d 0x1c060ba86d706b2)) (q (w 0x4c00481d7176d 0x4cc17b4717801e 0x6965d381a48267 0x291a13ac2751d19) (w 0x3b7c22446318c62 0x1e0c49f47239df6 0x1cae0e384108e4f 0x250444181dd10c5))) (q (q (w 0x3674559887e8e5f 0x1cd61c280f30c42 0x1d0619c8e5d0cc9 0x1e003800d0029) (w 0x172200ac20b1da9 0x125c238420b9732 0x1d0e7a086428b93 0xcea2f1c14b0bc5)) (q (w 0x1242368c6d90da2 0xfae0018ab507d6 0xe0c1c38cdb1b89 0x1dc66f8dc48923) (w 0x11ca03bc4911932 0x4e40ea88810c7e 0x3a9c092413991be 0x13965ca84e5028a))))) (q (q (q (q (w 0x112c09c83031249 0x6fc2a484e50a0a 0xb8407a895b036e 0x24445ca839f1b8a) (w 0x3d603b84911932 0x3d41a58a451b89 0x371207ac4911932 0x4e664c834b1c2a)) (q (w 0x4e41c085230289 0x3bc06781b701aa 0x2444248807701ea 0x271444040778b22) (w 0x33e03b884103c2 0xe743d280f31b89 0x2c4059824b05aa 0x2cc01481d48167))) (q (q (w 0x11440e9816f0ece 0x22040678add1266 0x363c46f810903c2 0x301403b88410b22) (w 0x74c0d88fc48053 0x1dc42081e11102 0x395435740298052 0x122c20c854914a6)) (q (w 0xe1c4b8867b12b6 0xd2c6e2850d06c2 0x1f946028341069a 0x19741c8884113ee) (w 0xa6014882103d6 0x3bac2788bff1b89 0x79c42080779d92 0xa443081e91042)))) (q (q (q (w 0x33e70587668167 0x79c42089d10166 0xa601488610f06 0x1de4e88077019d) (w 0x3447648a911b89 0x122c01485f08167 0x1dc41080b312b6 0x33e09081d480ef)) (q (w 0xa4057865511e9 0x1dc44088df022a 0xa415740f59266 0x237c03b8881022a) (w 0x12543a683e28273 0x6c60a5803a82df 0x237c08a80290272 0x143407a80771102))) (q (q (w 0x1ce479f82fc80ef 0x3d3407340f582ea 0x255416881a716c2 0xa4325867d12b6) (w 0x5ec492800b0a1a 0x237c03b88410212 0x208424586868273 0xa416882cf12b6)) (q (w 0x1a1c5ee8644836f 0x22020f5c95b037f 0x52c0c088f50a66 0x23d2125c543165e) (w 0x1e1436787391b06 0xd1c2cb857f0cf6 0x237c03b88410212 0x5f423388808703)))))) (q (q (q (q (q (w 0x1d9c1178b43030e 0x12cc2a1824b0296 0x4e401485910702 0x69c16c8109068e) (w 0x237c03b88410a1a 0x338435f87988273 0x69c09c85490636 0x4241a3850d0052)) (q (w 0x4e646f80771082 0xac46cf81a30351 0x6dc2bb81ea82fb 0x1434014813912aa) (w 0x237c03b8841068e 0xa41a381be8273 0x256c03b884111be 0x2084245895b05a2))) (q (q (w 0x153c430838b1c1e 0x24cc01480d30d0e 0x346209cc50d0272 0xeb20c3c86100ee) (w 0x1d141fe844309ba 0x1f94098831d0636 0x14741a386ed0f32 0xa44a485270722)) (q (w 0x68e46f80771082 0xdac1ff86ef0ba1 0x1f94098831b0e8a 0x24cc1c886ed0f32) (w 0xd1c01489490346 0x1dc420851d11be 0x22020c3c187060e 0x22a4499801917e2)))) (q (q (q (w 0x210446f83471292 0x6647a886100ee 0x23d400c85cf06f5 0x1dc4208347030e) (w 0x237c084886111be 0xd6a00cc0771082 0x23d41b7815704ba 0x1cf41bc86cf052e)) (q (w 0xfec33d85490bda 0x1b0c32280d3067a 0xa44a488a90d0e 0x14741a381390822) (w 0x237c07f81050032 0x4ea07fc0771082 0x113c3ef8681061a 0xc743788130820b))) (q (q (w 0x191408283fb07fe 0x210407f851d068e 0x252401488df00ee 0x1b0c00c85570aaa) (w 0x237c03b88410a3a 0x1dc420851d01a6 0xec442041058052 0x2d2209cc02900ee)) (q (w 0x1cf4096819d0342 0x360c39b87310dea 0x23d41be8296830f 0x3fc0828139030e) (w 0x21041a3851d0032 0x6601488df00ee 0x1562014c15f055d 0x137a03bc0210046))))) (q (q (q (q (w 0xbf202cc05900b6 0x8e4154405b85de 0x13e425e40ff847a 0x22c2084105821a) (w 0x57e38982ae8273 0x5c20c3c56b10b1 0x23720b8cd69070a 0x3abc157419d8cfa)) (q (w 0x209a0d0c03511aa 0x68e2a4854f1f8a 0x8c02984430945 0xabc0698c1b07e6) (w 0x1b4c495865d0d26 0x6de228889b125a 0x1a1c48f88970bbd 0x14c011824701a6))) (q (q (w 0x197460d84ff055e 0x19f460d891d0a02 0x91c49e41eb8cba 0x9c20f5c1eb1246) (w 0x1fcc1f980270e9a 0x197406986871836 0x32743ba8494804f 0x8f6084867c845f)) (q (w 0x1a1a123c67d1239 0x56427e424b88ee 0x28f43b7871b08fe 0xcfc06986870226) (w 0x5661ed867d0676 0xa5e113836d0e39 0x6d2183c97d1255 0x19743b485f3084a)))) (q (q (q (w 0x1c6404784ac861b 0x360c17e8345044e 0xc6e0ba873905de 0x4c1da81d70c3d) (w 0x7ae28681ea863b 0x166a02dc11500b5 0xcfe252809d04e2 0xe42f9858b0b41)) (q (w 0x10bc52d436b804e 0xb9449a4105820a 0x1a1a172c33d0fae 0x1414228437b8912) (w 0x3a7422c836a86fb 0x3d6432e876911ae 0xdae25f833d0fae 0x4542318039060d))) (q (q (w 0x1f5c3318f5906d6 0x12fc32e833d0daa 0xb1652b82c48073 0x1a1b5cf2d0df1) (w 0x143431440078022 0xe1e4cc87148703 0x18a21cec331099d 0xe4a1d6c8dd11b2)) (q (w 0x13c46942d385a6 0x295c0ce43b1822a 0xde43d4419d91a6 0xac420843e38b66) (w 0x213c1fc88d487e7 0xfe646c888b119a 0x16042cc43fb91ae 0x27dc33788ef119a))))))) (q (q (q (q (q (q (w 0x4921fec8ed0cba 0x5240a2803f01b2 0xbd42c7872c81b3 0x2b0c35c8d08824b) (w 0xc2c06181248293 0xbd601a884e824b 0xfd4011850902dd 0x10fc04c829308a2)) (q (w 0x12fc32e87690a6e 0xdb4390416f81be 0x12042bd426584ca 0xc2e47488ed11ee) (w 0xaba1fac36f0e09 0x143408a81b18362 0x184c384884c87ff 0x213220cc55f031e))) (q (q (w 0x10fc212442f8cea 0x7c06f8fcf021a 0x145428c8398884b 0xe44185864b0f96) (w 0x23dc474848111de 0x10f431183e88617 0xfa62a5840c8733 0x642206c2b50821)) (q (w 0x11a452d41438286 0x3d5c42c41918902 0x157c0c3443d8582 0x1aac18b8f5c830f) (w 0x235a21fc62d1632 0x172c40f444b806a 0x1502227c93d107e 0xf4c2058d01087e)))) (q (q (q (w 0x16746de8e650726 0x330c4ab443f8c5a 0x177222cc50d018a 0x52c193446792d2) (w 0xde401e43278396 0x254281808f0196 0x14141cb403d9836 0x12cc1ca84ff07de)) (q (w 0x15840a581c30a86 0x2fcc18b87e08197 0xc5e22d86bc8387 0x1f2c3e6804d19d5) (w 0x70c607404d8a1a 0xe5e78688e88387 0xf7c035808f0949 0x4742bd841d0d6a))) (q (q (w 0x23a41cb88f50d0e 0x1ae477888f11e6 0x2c2c77d828f0625 0x16840ac411d9eba) (w 0x324082864a82b3 0x23cc47b839707b6 0x27ec1c8879911de 0xcec5ac81fd0cba)) (q (w 0x18b43f08b00820b 0x200464b86a4851f 0x1994334867b0966 0x360c1a08b908627) (w 0xe5e19d89fd06a2 0x23ac407837d0d35 0x1044044839711ce 0x118c5b186a11d2a))))) (q (q (q (q (w 0x197436a81c1022a 0x168c5b983ce86fb 0xf7e13c88d11896 0xa5a1bec1a706fa) (w 0x3b214bc23903e2 0x3ea404c8a270ab6 0x8e42568719044e 0x57402d81f10042)) (q (w 0xcec15789fd00a6 0x4540e082ef0276 0x20c46ba847c87df 0x203c234c55b08b7) (w 0xfbc47488e70112 0x15c21f7c37d0b9a 0x312c244c5a316e6 0xdf41f7827911a2))) (q (q (w 0xfbe0a5860086fb 0x7040b682af0c9e 0xdf61be81a68923 0xc6a24ac1cf0821) (w 0x3a540ae889b0042 0xabc32a8b6305fa 0x27f432e86d50382 0x135a251c2ef0676)) (q (w 0x329452982cf1d92 0x173408a84a2897b 0x9c42a644a3834e 0x23c1fe8029094a) (w 0x23a42c0866f012a 0x23bc44788ed11d6 0xdf41c887990946 0x128e707841087fb)))) (q (q (q (w 0xfec04c838b1896 0xff61be83fd11a6 0x57417e81f10635 0xabc04c89fd012a) (w 0xc6e2e682ef0676 0xbec1a384bd1061 0x203c16782b3042e 0x2644fe80890822)) (q (w 0xc6e08a831b0676 0x15ac64c838d1241 0xa041138a270716 0x129425686c70e32) (w 0xd141a180ed0042 0x14c0a5815d1756 0x454157813b05fa 0x225c177833b13fa))) (q (q (w 0x70418d891f11d2 0x89e0d383fd0b9a 0xbf20d8c50d0361 0xbbc6c1815d052e) (w 0x33e427480d88503 0x192463685b91a7e 0x120c2a4880d0bb6 0x3e842f8868b08ee)) (q (w 0x3341fe81c1058a 0xdf446b83910f32 0x213a06cc22711a6 0x2f8c2088c4b1f2e) (w 0x197436a80d90132 0x69c11388cd11a6 0x11f4140883081b3 0x1a7c20085050046)))))) (q (q (q (q (q (w 0x27f432e8c1b00c6 0x89e38980530676 0xabc183850d036d 0x10041ea89d6836f) (w 0x6dc11380630736 0x1b5460d871316ea 0x3642e6865d055e 0x270434341b7822a)) (q (w 0x19cc25d8638844f 0xbbc10b86e91062 0x1cc0e780f515c6 0xabc4fe814b16ea) (w 0x89a140c17b0676 0xbbc79682978c7e 0x52c5ba807301ea 0xc6e2c8817b055e))) (q (q (w 0xa02193c98b064d 0x4540db80d90636 0x159407b8e748503 0x18dc2fd86c510b2) (w 0x206449f82ef029e 0x52c03981c111da 0x14141e840f796ea 0x2ea425982c08637)) (q (w 0x52c5ba80f70636 0x19741578c1b010e 0x104408a81b701b2 0x143414b40f78502) (w 0xe207bc0f701b2 0x51201cc8d514ba 0x13d433d83610682 0xf9410984cb01e2)))) (q (q (q (w 0x11c42398a4b084e 0x5ec06688d1156a 0x17c4345854908ee 0xe41e888d714ae) (w 0x17340e080fd1f42 0x1f943cc88d108be 0x36406688cd0bb2 0xf54113403981ee)) (q (w 0xd446b8a570d26 0x233401c8be3109e 0x3dc06c865d0daa 0x6c42254039834e) (w 0xabc74e814f109e 0x195446a40cd919a 0x3c660283f881b3 0x278426f83791ad5))) (q (q (w 0x3de19e8b5104be 0x10b4233850d064d 0x361c1038858828b 0x12642d78b70836f) (w 0x4540e28332844f 0x1c9a140c03900ea 0xe8c1b7838b1852 0x7041778d830682)) (q (w 0x1b5c19d89fd022a 0x18ea14bc07502ea 0xe2c40786ab148a 0x23b432681e30ad6) (w 0xe40e08699052e 0x12fc39f42978832 0x4541ea863f0526 0xe9c61288ba8583))))) (q (q (q (q (w 0x360c10b83410bce 0xb6616c811500b6 0xc6e4758f2d08a1 0x27f408a82c105b2) (w 0xb0601c80750676 0xf541d9848f0801 0x197460d8115064f 0x141434f434380ea)) (q (w 0x23ac0b784510e26 0xd0c16c816f91ce 0x2aec14b86630582 0x4542e6833b13fa) (w 0xa5e208803900ea 0xc4459085c309a5 0x87410c84b30986 0x2aec02d86690cca))) (q (q (w 0xbbc19d813b13fa 0x18fc57f42c1822a 0xf4216cc0751e5a 0xb62055c5c10156) (w 0x16ac05580750582 0x104401c826d0772 0x59477c4297852e 0xe8c199824f0e26)) (q (w 0x16c10b85e7074e 0xcec4fe8d830682 0x93e01c8075022a 0xc6c160c1c70071) (w 0xc4601c8075022a 0xc9e32e8c1b064d 0x198c18882c102dd 0x4542e6833b1576)))) (q (q (q (w 0x104414b803900ea 0xb0c756800682df 0xe9c14bc2c9059e 0x4ec188c3410583) (w 0x1d408a81c105de 0xd160b780390687 0xb3c74c879b0561 0x387c40781790c6e)) (q (w 0xb641e5864d03c6 0x7041a288e711da 0x5ec293816f0072 0x29d40238a6082f3) (w 0x704199814b0b8a 0x1062023c075022a 0x5e402388e70156 0xc446c140478072))) (q (q (w 0x70419d89fd0636 0x2ae01c8075022a 0x329400382cf09ad 0x5ba0bcca5119be) (w 0x3b92055c0470156 0x5941dc8b9100c6 0xccc12783410e26 0x4540e083271b06)) (q (w 0xcec4fe80ab02de 0x5be01c8075008e 0x1144127c5050799 0x4540b788e711d6) (w 0x2ac023803900ea 0x335c24d8638808f 0x337c65282148157 0x21420b7ca5100c6)))))))) (q (q (q (q (q (q (q (w 0x77c0ed883100c6 0x9d210ac8e7101e 0x1d408a81c1038a 0x199a023c0470072) (w 0x12f440742758cf6 0xd0c47681e30796 0x11c20880390382 0xc4623e883085b3)) (q (w 0xc9e473846900e9 0xd0e2d28b97095d 0x21446528cdf1fb1 0x76e0ef81db1062) (w 0x1a6c2a4871301bd 0x114c47585050b46 0x203c5c88341064e 0x104414088e703b6))) (q (q (w 0x1d408a82d9008e 0x93420840478072 0x70409d83410582 0xe403a82ef022a) (w 0x3bc33881ba849b 0x127416f8ab5141a 0xb8425488e702f6 0x10440f1880f1d26)) (q (w 0x23b432683cb02f2 0x70401c8047049a 0x6ec22888ea8377 0x9347968075022a) (w 0xb440f741bb8072 0x16c10b81c70822 0x4ec4fe86d70682 0xbbc08a833b02ea)))) (q (q (q (w 0x12ac739405b80ea 0x77c0ec880f10a2 0x93647380851062 0x45422885050b3d) (w 0x93447588e700ea 0xe414080470376 0x6bc1bf839e8073 0x11e01f80b11936)) (q (w 0x2c60b2832b060d 0xbf41a0821703dd 0x1b5c19d89fd0276 0x30bc1ad41af82ea) (w 0xac410b825705f6 0xcec4fe81150566 0x6ee03a81750dae 0x289a01cc039034d))) (q (q (w 0x336c68441ef9532 0x203c126ca4519be 0xa0632683cb03c6 0x3e4216cc1c11c09) (w 0x77c41542df8132 0xc9e52883830266 0x31ba00cc019127d 0x1024237432b8ad6)) (q (w 0xf4c2b384971452 0x2034195818d0ac6 0x183c0438621082e 0x97c46e877d0c16) (w 0xe40fd833d16a2 0x18ea0fdc17b0382 0x15ac195881f071e 0x87c50f885f010e))))) (q (q (q (q (w 0x1e2463b814b029e 0xcec4fe81fb05de 0x372a0fdc0190072 0xbbc3c48c770132) (w 0xcec4fe81fb140e 0x1d220fdc0390032 0x30c174837506da 0x1c141468093011a)) (q (w 0x182c0cc865517f2 0x222c1fd88d51d3a 0x5d436b825f11ba 0x31da061c039038e) (w 0x1e245fc8345957e 0x1b5c0fd80c305de 0xe419d817513fa 0xe0447040c38032))) (q (q (w 0x237446c88d703f7 0xd6e01c84110186 0x15ac1958df70a89 0xafc15d85b686c3) (w 0x87c17e8d29057f 0xd8442f885b1f82 0x2f8c0a581610126 0x7041ad811508c6)) (q (w 0x1b54208801904be 0x1ca419d89fd0cba 0xe419e8b5102ea 0xadc50182fa86fb) (w 0x108a1c7cfc1043e 0x1d7407b87af0776 0x12b41c787770ec6 0xbb41b7800106d2)))) (q (q (q (w 0x1c14049808d03ea 0x4540e2809900de 0x27f4394837d00ea 0x197419d81751836) (w 0x104406180190a4e 0x31dc04982be8003 0x29dc7e0821f125a 0x27f44c4816502c2)) (q (w 0x118c0ba87290676 0xe41ad865d0daa 0x600084110032 0x7746a0862506e9) (w 0x1d2449e89570b62 0x2d442c7838f0f4e 0xbb41b789fd0e52 0x5d419e81f505ce))) (q (q (w 0x45403787050676 0x30c0008075038a 0x600c80390822 0x3d22061c1c90199) (w 0xe2c707880d14ae 0xe443cc814f109e 0x15242d080d286b7 0xdbc02b86ab06f2)) (q (w 0x5542e386210882 0x13ec5ad43698c16 0x1c7c04e437d8cd2 0xe6411b81590b42) (w 0xba436385ef04c6 0x96c252837906fa 0x1f2c086836904c2 0xcec55d8b590722)))))) (q (q (q (q (q (w 0xabc00f833d16a2 0xe446e82a30efa 0xd6c1c0888b11b2 0x237400081cf0032) (w 0x56647088d90072 0x8e11180231539 0x1bf433d8341183d 0x122c2cd85490d52)) (q (w 0x1c4c1c58e0f102e 0x5941ff898914ee 0xe443f287cb0f32 0x32944a342378072) (w 0x217c66f8a5104b7 0x98e652892084c3 0x197436a823708c5 0x56600081cf02b2))) (q (q (w 0x8de0e0826116a9 0x15da130c1150665 0xd6e0e082c10682 0x1cbc4218a510049) (w 0x7840e0835b0582 0x5640e781dd046e 0x2372000c0390002 0x9d20acc03907fe)) (q (w 0x262213ac6a90966 0xe449e803902b2 0xcec5ac802282b3 0x15142168c4a8047) (w 0x213c1c5856b1c1e 0x40a7814b07fe 0x3b6c1a6873a86b7 0x15241a081b91b06)))) (q (q (q (w 0x205c245859b0c7a 0x29dc389838b1c1e 0x5946ca835b11aa 0xcec4fe83910f32) (w 0x295c1d641b98002 0x24b41c0435b91c2 0x6e41ad83ff14ee 0x6e60ac81650072)) (q (w 0x61c21e838b04e9 0x216446b814b05de 0x1cc48e4187829e 0x61c08a80c904eb) (w 0x241446b889f060e 0x5940a580010372 0xa14132415982b2 0x99c08581f300aa))) (q (q (w 0x3ea02ac01f0c86 0x119c1d8410b8072 0xe4415781878f32 0x6e600081590216) (w 0x6e4132c29511ad 0xc0418641b982b2 0x222c46b88d5021a 0x7c02a88dd11b2)) (q (w 0x43028039055e 0x1560dc81590546 0x7ea0dcc1590529 0x6e40fdc8dd11b2) (w 0x235a02ac0550072 0x5641578055022a 0x269c20d86a880ab 0xbf20acc56b0716))))) (q (q (q (q (w 0x1b1a0dcc0991b96 0x5941a242858672 0xe419d89fd0822 0xafc4df430185de) (w 0x247c493830d86aa 0x24c03981b91246 0x58453a81150132 0x1ca419d89fd0296)) (q (w 0x1b54231833982ea 0x24c18643458cba 0x2afc49681c905fa 0x5940b0898914ee) (w 0x5d4394833b13fa 0x7dc1f1430d8072 0xd14186846283ef 0x197436a84110002))) (q (q (w 0xc321a2c03900aa 0x39f2186c0390672 0x10440e08e9d04da 0xda628c837a8673) (w 0x234c136842511a9 0x1da419c8099055e 0x104430284490cba 0x119a19cc88b0072)) (q (w 0x234c1bdc3910f32 0xce41ad404f809e 0x402a834511ae 0x2f5c2eb40558072) (w 0x1c03c85788673 0xb3c0c58ed505ee 0x365403a81af0592 0x1c0a58260800f)))) (q (q (q (w 0x4540e08e190fc2 0xbbc22481e103c6 0x8da003c72b00ea 0x397c2bb418b83ba) (w 0x62c0628855124e 0x45432e8c1b03ba 0x89414940c580ea 0x2bfc36083d51a8a)) (q (w 0x10b45ba80730dca 0x4540e080c50317 0x401c805500ea 0x7760e28054818b) (w 0x372c36481f7191d 0x27f40e08e891246 0x24c04c833b16b2 0x10440c58225811a))) (q (q (w 0x18140e08007018a 0x1d408a80390002 0x1b74208400780aa 0x1d408a81c71b06) (w 0x6ba062c33b13fa 0x22401e8819059e 0x197444f811507b6 0x11dc0198304807b)) (q (w 0x10b46518aff0d82 0x1d44b9803d123a 0xe443e5893d0a4e 0x2e940fb83388067) (w 0x2e9c1768093011a 0x3140198411034a 0x24f44a0833b16b2 0x430281c1000e))))))) (q (q (q (q (q (q (w 0x15403a81150072 0x6bc16780b0800f 0xbbc0e3841104c2 0x1540038075022a) (w 0x55461782fa8067 0xac41598257042e 0xa5c01ec33b13fa 0x2c603a81150382)) (q (w 0x1f7c13885f50b29 0x12d418b858f094a 0x146c27f83d50982 0x22944ab89310a1a) (w 0x306c1c887e5128a 0x234049865d0ed2 0x1632062c075022a 0x1c042db818b8512))) (q (q (w 0x7dc27682410b7e 0xbec36481f505ce 0x234062821f05fa 0x2c420882250126) (w 0x2d64394803303ba 0x181419d817513fa 0x1d408a80390002 0x107a058c055000e)) (q (w 0xb3c4b98819014a 0x1f2c03a803d056e 0x9042db40a58722 0xbec2ea81f704b2) (w 0x24c04682bf05da 0x29420881a5174e 0xcec01989fd16b2 0x24e449e8941060e)))) (q (q (q (w 0x430280070162 0x15403a81150072 0x135c1a681288003 0x383c1608b7d0716) (w 0x19dc54b4007859e 0x2dd43728aff0426 0x15609582fc8067 0x29601c811503d5)) (q (w 0xd0453d8b3b0351 0xac4159821705f6 0xb4419d89fd014a 0x29600081150072) (w 0x213c1038fa10199 0x17c2058c1c1029e 0x316168817d1922 0x203404488d30072))) (q (q (w 0xdda052c001014a 0x2af4305412b893a 0x6be1a087928353 0x32d410b81dd85f6) (w 0x45411bc33b13fa 0x2df45298c1484c3 0xb440e08fa119b6 0x29413080b1055e)) (q (w 0x6c41cd40a58002 0x104432e86d50392 0x2c632e86d508c6 0x2640e081b11d29) (w 0x188415e41b18392 0x97c0d8849d148e 0x1b54058846305c2 0x2ed2058c4110cba))))) (q (q (q (q (w 0x7040368e7d1c96 0x26421141b18822 0x5940b085390eca 0x237430584411116) (w 0x234a130c03904be 0x98404c855d01ae 0x18845ac81b10442 0x1df4305833b09be)) (q (w 0x2c446e841104be 0x2c406140d78072 0x1c1409282ae8187 0x35c061812580de) (w 0x29420880b11116 0x152052c0010032 0x1a1a02ac33b13fa 0xddc03984770e7e))) (q (q (w 0x29408a81eb16ea 0x52c01c800105a2 0xe2c32f40b182ca 0x2c605882948187) (w 0x67206bc1af037d 0x213c1038fa1028a 0xe40e0814f1d3a 0x5160588001014a)) (q (w 0x3e8467c817114f5 0x5c66ca82d10382 0x19f423b80e511a5 0x51452b8171025e) (w 0xe416880b111ba 0x2afa058c001014a 0x10440dc82fd04da 0x59419d89fd0392)))) (q (q (q (w 0xa12072c2ef0892 0xc3c1d082e11036 0x4441538d1d0682 0x97412c836f010e) (w 0x99c32189fd03e6 0x420882ef0676 0xe405280b101ca 0x2c405280e5055e)) (q (w 0x392c2e940e58072 0x262474a8abf102e 0xe403981ea8223 0x21c0fb8111025f) (w 0x70419d8b590126 0x52c04c86050072 0x10440b2816102ba 0x2c407281151d3e))) (q (q (w 0x4541578001014a 0x446224811c81cb 0x3a740978391030d 0x39408888d10296) (w 0x29401c80010162 0x33e41708630825f 0x13c04380f1101a 0x26415788d31f42)) (q (w 0x10440728111025e 0xe40e080a50162 0x97c1b0404f8002 0x73c19e841116a2) (w 0xc1c0a788590032 0x9d2052c04f0296 0x24141038d870cfa 0x235c08a8039127a)))))) (q (q (q (q (q (w 0x104404c82748163 0xc1c42c80a50162 0x2414000814b029e 0x13c13240a5809e) (w 0x402d804f814a 0x2df46a7866080b7 0x70416882c1074a 0x248c20b8a14814b)) (q (w 0x2341c780f7103e 0x264176836f0126 0x1ca40e2806f0e0a 0x104419d817513fa) (w 0xe40008019014a 0x13c0f18075022a 0x19f441a40b180b6 0x3c841a6812b1b0e))) (q (q (w 0x36545be84d71c5e 0x4540e082d10582 0x71402740e580ea 0xe7c1b7870081e3) (w 0xbec0fb83410482 0x247c6e582e10d92 0x2d644fe8a271246 0xfc54b40f78676)) (q (w 0x394423980b9080e 0x2d5440f82e1093a 0x8040c58700807f 0x904276858f0b7e) (w 0xbec0fb81f505ce 0xfc10f86c905fa 0x264049808d01ee 0x5d44fe8b590e52)))) (q (q (q (w 0x1d408a81c10676 0x39420880f1007f 0x78402d80b10c0a 0x13c000803903c6) (w 0xe3c1b7815480b7 0x27f4394825f038a 0x73c19d81750822 0x24f403a81150032)) (q (w 0x6dc09582468163 0xb440728df303b2 0x3de49e8075022a 0x6941778087007d) (w 0x181407880f70822 0x1d408a805b0162 0x60008039009e 0xb4c0d980db051d))) (q (q (w 0x18b42ce82d10cbe 0x18241788232807f 0x12cc20b866909be 0x23ac2a485430a8a) (w 0x2334474806b14b6 0x2aec1c8879911da 0x23dc19e8b510676 0x23cc47a80771982)) (q (w 0x17b2027c0390002 0x1c34036859b07ee 0x85c04e837902d6 0x5ec07a8ae305e2) (w 0x1e6444788ef0a4e 0xa8c19d8b590722 0x23d403b8cc100b2 0x9c202dc45f11e6))))) (q (q (q (q (w 0x12947a4859b0a32 0x16c4758029013a 0x72403b804f08be 0x223c4778cc100b2) (w 0x23d447688cd11e6 0x23dc01c83910f32 0x13e0a582a30002 0x41202cc0011bfd)) (q (w 0x23bc474864b0322 0x27ec1c88799111e 0xe0202dc8f70cba 0x23b447988ef009e) (w 0x13e00088f70072 0x40278dff055d 0x2d643b688f4809f 0x23cc466821f0676))) (q (q (w 0xc242ff406b8072 0xbec049808d00ef 0x2c602c82af05fa 0x13c208821f00d6) (w 0xcec4fe88cd11e6 0x13e00088f70072 0x7041e5824d0c99 0x23b402781e3101e)) (q (w 0x87c058404f8002 0xcec4fe88cd11e6 0xbea035c0390002 0x85c040807780ee) (w 0x14c11b82b3101e 0xb4402c82af00aa 0x27f4466806b0822 0x15602780010676)))) (q (q (q (w 0x21c2f48e51101d 0xe40e087791d1a 0x95c0d4806c80d7 0xb4415982b1042e) (w 0x23cc02a806b0822 0x419d8b5911ea 0xbea02ac04f0072 0xb8410f806b93de)) (q (w 0x29408a880f0822 0x27f4027805503c6 0x233401c88f30676 0xbf2027c00111da) (w 0x14c10f809300ee 0x8c1b4833e80ab 0x1cc475802900aa 0x52c02d805308be))) (q (q (w 0x1e644fe8059055e 0x239c47b83910676 0xe4479888f11de 0x13c00088ed119a) (w 0x16a41f0851a8047 0xb4415982171e5a 0xabc4fe80550822 0xe4479833b02ea)) (q (w 0x1640118001119a 0xf642e884868047 0x23ac54e89870876 0x3a344bb80331e5a) (w 0xbec184808d0126 0x223c477821f05fa 0x4540e0804f11e6 0x8c0f1880f119a))))))))) (q (q (q (q (q (q (q (q (w 0x1f943cc88f711da 0x27f432e8c1b0722 0xe4000833b16b2 0x10446ca800680b7) (w 0x203c0e0804f00b6 0x4476802303c6 0xcec4fe81dc800f 0x39402dc411043e)) (q (w 0x78408a880f000e 0xe4479802303c6 0x13c00088ed119a 0xe0c2fc8830800f) (w 0x32a426c8f490a2e 0xacc15a809d06f2 0x23bc10b8223054a 0x233401c88f3111e))) (q (q (w 0xa8c3cc800111da 0x8c72f82fa8047 0x1b5435088eb0052 0x52c47380730cba) (w 0xabc029845f009e 0xcec4fe88f70722 0x8e02c8001119a 0xbec12683471061)) (q (w 0x8c208821f032e 0x239c0e080730d42 0x1c02788cd11e6 0xcec4fe865d0daa) (w 0x402c82af0296 0x23b4479830b0072 0xe4000804f0c0a 0x40e088ed0502)))) (q (q (q (w 0x29bc216818c8047 0x9cc23b857b0a92 0xb4410382b106ee 0x13c01188ed0382) (w 0x446681011062 0x1c224804f023a 0x8ea003c0390046 0x2244078cdb16fa)) (q (w 0x8c02788e705a2 0x23a446681011062 0x23a40708001000e 0x1aa003c001000e) (w 0x233416882b3042e 0x1c19d89fd0046 0x17a44e540078002 0x21c4078e51093a))) (q (q (w 0x1c208821f1d1a 0x23cc0e0833b16b2 0x8c00088cd0072 0x45402d880e800f) (w 0x78c32683cb02f2 0x23cc0e08023000e 0x447688cd0072 0x1ce402a81ca8003)) (q (w 0x1bdc41840079376 0x1a840318d750047 0x37fc157814b00e6 0x233447988e70002) (w 0xa601c865d0daa 0x365456a831f09ad 0x28845c882cf1c1e 0x224208880f009f))))) (q (q (q (q (w 0xe401488e90132 0xce4dc80328053 0x57a014c02911ed 0x704019405582de) (w 0xce000810b0072 0x4547d088d1091d 0x15402cc0010382 0x1bda02ac0010066)) (q (w 0x29dc4c488370a26 0x33402dc2af0caa 0xe4019805900aa 0x12ec34440558052) (w 0xd40c689b91f42 0x40b6817b022a 0xc34157406d8382 0x36402a84110052))) (q (q (w 0xce014803300b2 0xcc000811507bd 0x23c0fb8b5a80ab 0x44c086833b16b2) (w 0x237447088d307b6 0xcc3028055022a 0x2b9c1ab40558072 0xd0410b82b504ae)) (q (w 0x27f41778d8305fa 0x1660ba86d70676 0xabc208814f05ea 0x32203bc0010922) (w 0x23e42a808d9092 0x42ad85c51e5e 0xe4157814b0a4e 0x18040478ec28127)))) (q (q (q (w 0x1b540a5814f0126 0x149c01c865d055e 0x1dc0e0800102da 0x3a741cb830080ef) (w 0xcc02a8077055e 0x226c064408f8052 0xabc32a89891d2a 0x23c049c0390382)) (q (w 0xa4019805500ee 0xec4216806c8053 0x156308829a8067 0x248c0768f65028d) (w 0x1ae4083406d924e 0x12ac05b408f8aea 0x3864300880f00f6 0x52c04482d10b6a))) (q (q (w 0x45404c82af0822 0x5b460b88cd11d2 0x11241eb81c10002 0x37c203dc0290072) (w 0x305c03d8077010a 0x704000802902da 0x23cc06488e880f7 0x305c2938039111e)) (q (w 0x1ec01980010052 0x305c03d803300ee 0x2019c0290002 0x14203bc029155a) (w 0x1dc01980390892 0x3c18e407b8052 0x3ac733409d8012 0x224208880f05a2)))))) (q (q (q (q (q (w 0x45436a80070d42 0x23cc474865d02ea 0x24a003c0390002 0xcc0148007022a) (w 0x1ada003c07b00ee 0x474e80290086 0x1e00380770066 0x1c014c3b90139)) (q (w 0x1414244880e800f 0x23cc474867d0112 0xe403a81150002 0x87c37488308067) (w 0x1ee247880480ef 0x24e0e080ab011e 0x27bc421862b107d 0xc9c09982c903be))) (q (q (w 0x1c0858092813b 0x32c3e440938002 0x19f46a9825702aa 0x141418f836f09ae) (w 0x2e4470782cf00da 0x40e0855b0912 0x306c0198075022a 0xe41c887e50cba)) (q (w 0xd2c4a782d6814b 0x103c4028a93194a 0x168c5c484af0ac2 0x2012058c1c10b4e) (w 0x303c1a184130ac2 0x2c428284ff0966 0x40e08d95014a 0x306c0858075022a)))) (q (q (q (w 0x29600380930cba 0x156c058c09900d9 0xe443f280750002 0x2de0e08a270072) (w 0x1c05b80a50821 0x2a45e940a58126 0x94c6a983950a82 0x2df426b840b04de)) (q (w 0xb446ca8163074e 0x289a042c001010a 0x29404284110086 0x24c08580010382) (w 0x13e01c804e810b 0x2bba052c1db101d 0x162404484b51036 0xfc42a480950cda))) (q (q (w 0xd0c0b2822d03fa 0x2e2c772806d1da2 0x19743b48c1b0382 0xcec5ac83910fca) (w 0x90c19282b4812b 0x33741b7815504ae 0x23c389803d09b2 0x402780a5012a)) (q (w 0x42c0038075022a 0x13e0498039010a 0xe443f2853f0161 0x7041128e8c810b) (w 0x24c08580750c0a 0x1042003c039000e 0xdca003c007009e 0x22ac00382d11b2a))))) (q (q (q (q (w 0x70404980070086 0x33ca003c0290002 0x13e27782af0296 0x5ec0558115091a) (w 0x15842d285a30326 0x45433e40938002 0x168c282809311d2 0xe447980010ac2)) (q (w 0x189456c4093919a 0x9041ea820108ea 0xdb42ff8cc10e1a 0xc245c8880f0102) (w 0x2b8c10b82fb0682 0x3d415780c7029a 0x5d439c817b022a 0xcf45a8833b16b2))) (q (q (w 0xe4479888f11de 0x20600388f5119a 0xb3c5108a5301d1 0x23a4044880f0153) (w 0x23dc04988510102 0xaba040c0070072 0x401a811507de 0xabc0a584568127)) (q (w 0x3e82058c001022a 0x213c4dc8be30826 0x1b540e083d10162 0x24c04080010cba) (w 0xdc0468baa8163 0x4541578be300b2 0x197436a85270382 0x2c404980810072)))) (q (q (q (w 0xdc0548c4a806f 0xde00380390162 0x2944277809d1bd1 0x104c2d288050326) (w 0xf444dc81830a0a 0x16ea02cc1c10156 0x2e4470782cf02a2 0xd0a040c6d70e72)) (q (w 0x2ea42598081187e 0x5d42d185a50a0a 0xcc2af865d1836 0x401b807500b2) (w 0x1492019c0070072 0x2e5c66b8b8b009e 0x158413d869f022a 0xde0bd8001006a))) (q (q (w 0x7600080ab0039 0x213c13c814f0249 0x37fc08a888b11be 0x1c00083d1003a) (w 0x760198411006e 0x410a81c7085d 0x146c1ea89d7000e 0x7403a83d10a0a)) (q (w 0x7601984110002 0x104400081150921 0x1044503801d0066 0x7405b801d0066) (w 0x40c780330822 0x23cc01188f6803b 0x1a40018c808047 0x144417d40039976))))))) (q (q (q (q (q (q (w 0xc20880871f26 0x146c39c83d5164e 0x1a7c08a850502ea 0x74000803500c6) (w 0x3e82001c0070072 0x704157829514ba 0x74389845f0002 0x76441b40078006)) (q (w 0x113429a8a230826 0x146c1ea846f082e 0x389466b85050a92 0x7438981c10936) (w 0x432e876900ea 0x704001800700f6 0x16c01140038002 0x14fc34d8fa10a0a))) (q (q (w 0x401a801d0382 0x45401a40078072 0x3ce474a40338002 0x1c01981cb06a2) (w 0x1b54001801d0382 0x26240dd40078cba 0x104433e8023059e 0x1a6c042806d0a0a)) (q (w 0x1f94001801d0a7e 0x1c08a80390722 0x3e3a019c001006a 0x337c3b94037814a) (w 0xb6404a8a51194a 0xd40038033006e 0xe400e80010382 0x1c4c14a40078006)))) (q (q (q (w 0x3e82019c01d000e 0x70401981a10b96 0x312a01bc01d0002 0xce00180370066) (w 0xd3c12880611aa5 0x383c1678a53063e 0x172c16f84111722 0x401980070006)) (q (w 0x3b245298772806f 0x20147028039994a 0xc0038033006e 0x15d473340038382) (w 0x1b6c1a88f38800f 0xf405240338382 0xde513841105a2 0x1c1138033038a))) (q (q (w 0x70401a85af022a 0x1e001801d0002 0xce00180430001 0x2ab400387130d6d) (w 0xcc000801d0006 0x45402180368067 0x704556803300ea 0x1c38980030002)) (q (w 0xe5ba8001803a 0x2242088bb71025 0x2400981d70132 0xc47e4007801e) (w 0x1b7a000c001000e 0x7c001c09b095a 0x21bc43b8169000f 0x3f406081d110ce))))) (q (q (q (q (w 0x52c04f845f0002 0xaec1a982be803b 0xbbc1aa89bf01fe 0x87c17d82fd0612) (w 0x220c7cb81690822 0x219c437887f10ee 0x1ca400081d310f6 0xcec5ac81750e72)) (q (w 0x74c437401f8296 0x127463640338002 0x3d0400e8605003e 0x52c0e9803300e6) (w 0x45c5168ea4803b 0x874001401f8b9a 0x3e5c208801f05fa 0x21dc7a0816702d2))) (q (q (w 0x746ce82ef00e6 0x2aec0ba87390c0a 0x117c04f80330676 0x40a581d310ce) (w 0xde16781cc803b 0x1e02980c1000d 0x87c7e082b700d6 0x5ec01b803d8822)) (q (w 0x219c22f809f0066 0x74c000887f1102 0x3e5c01e404f8296 0x1ca443f804f1e82) (w 0x27c01981750e72 0x74440886708be 0xf60a581d30002 0xd82003c45f000d)))) (q (q (q (w 0x13e12f833d16a2 0x1b5c614836f18c1 0xdc20886370d46 0x2204019817502f6) (w 0x14e0a581d30002 0x1e0008867000d 0xbec15b83410751 0x1c001821d0552)) (q (w 0x5a47cb841104be 0x14c43b8f4102ce 0x1ca400e8881007a 0x27c01981750e72) (w 0x52c0e9886708be 0x91467340078002 0xb3c15986eb15fe 0x178443f401d8546))) (q (q (w 0x104413685ab15f2 0xf54000833b16b2 0x11e200ecaff003a 0x740ea81210dca) (w 0x9142c2401d885a 0xacc13586eb16fa 0xfa2019c2a3059e 0x18843a3853513a6)) (q (w 0x187c30d8375082e 0x95c12c830f1106 0x190c1338d1d023a 0x87c437887b0892) (w 0xf6000887f0822 0xf9c56980ef0e95 0x11cc1098fa1080a 0x1bcc24b80fd12ee)))))) (q (q (q (q (q (w 0x6641c5803d088a 0x5d439c865d0ed2 0x401983910f96 0x153c27b80d2807b) (w 0x1da401e88471c7a 0x42f9886f0cba 0x1c00e887710f2 0x1cd4553403d8002)) (q (w 0xadc17082db1106 0x14e1c58b95073e 0x11b463683d5153d 0x12e42fe841708ee) (w 0x19743b48053108e 0xcec5ac83910f96 0xbf417d82ef0682 0x1ce443f821f007a))) (q (q (w 0x21dc43c886f02ea 0x40198411003a 0x7e087801e807b 0x1d04348864706e9) (w 0xc3c387874705de 0xc3c100836d098a 0xbf46c1821d0472 0x99c12c825d003e)) (q (w 0x17346ce864305de 0x1ce40198411007a 0x181419d8abb02ea 0x21e4437886710f6) (w 0x1c000801d10ee 0x339437d8194803f 0xe9c16d82d51a12 0x23cc10f82fb0682)))) (q (q (q (w 0x74c0ea80d501fa 0x69a01ec0330822 0x5d439c803d0636 0x7c0ea80fd003a) (w 0xbec5748d1280a7 0x30142228341092e 0x20da02cc0fd0716 0x16e55f8d2d0dd2)) (q (w 0x1bec030c0590329 0x10440298333034e 0x1c0ba87390066 0x75406a80fd003a) (w 0x1b9a00ec01f03a6 0x21fc1c7832f0a1a 0x21bc0ba87390e52 0x1c141b781a70002))) (q (q (w 0x21bc43c878900de 0x104400c80070002 0x7e00e817b006e 0xc478889c10d65) (w 0xce47680670236 0xe8c1c78fc91561 0xdbc14d8e15074a 0x1e8401987890e0a)) (q (w 0x640ba87390e52 0x3f40bd80370822 0x60453281d50242 0x3c44125403383a6) (w 0x23b4033811b156a 0x74c01981a70f12 0xdc208801f03aa 0x7400c800702f6))))) (q (q (q (q (w 0x353c18f8268803f 0x104437580371c1e 0xcd45fa82a88067 0x3d6c270403784be) (w 0x21e4106868b0a52 0x27dc000801910ee 0xdc19e8b510cba 0x97c037870506de)) (q (w 0x5d4394800110de 0x342201bc0330032 0xe8c16d82d5070a 0x35943924053874e) (w 0xfac5068a0f16d6 0xd0417d821f11e6 0x1ce447688eb00a6 0x35407e803302ea))) (q (q (w 0x3282029c1d503a6 0x18342de85b1051a 0xc10c805709be 0xe3c15b85d50042) (w 0xb9c176836f074a 0x97c037870503ea 0x75407e80530f12 0x400f8033006e)) (q (w 0x1b5c39c872908be 0x27c19e8b5102ea 0xe00e8019000e 0x188423b896f1335) (w 0x105c2a486090af6 0x19a425985470a86 0xcf45a8833b1576 0x47c7648828800f)))) (q (q (q (w 0x2a8c43f8ced154e 0x1044529827d000e 0x443782ef02f6 0xaa4053857a800f) (w 0xd844238371033e 0x1ca4003825f1852 0xcf45a881750dae 0x52c403886710f6)) (q (w 0x21e4000886f05de 0xde2003c0190002 0xec0ab8153022e 0x1a2c28688470bda) (w 0x10445298079053a 0x21ec0bd865d13ee 0x287c000886f10ce 0x29c2f8401d8296))) (q (q (w 0x201c00fc87f1f82 0x860d3800110de 0x287c23283f1003a 0x1c0a581750e52) (w 0x443c837b0032 0x3b246c440078006 0xb244cd8aa70d0e 0xdbc1d282d10586)) (q (w 0x763c486430822 0x11dc168817d0cb1 0x21fc1c085f11106 0x443d8411034e) (w 0x740ba87290042 0x21e41bd8019000e 0x1e001800110de 0x11d4674811b1e9d)))))))) (q (q (q (q (w 0x8620881d5139e 0xde0c08fd303a1 0x27440ea8ce915fd 0xa8c136803703fe) (w 0x860bd842d0042 0x74c4e782491685 0x20c44e08678806f 0x19c4e881d50062)) (q (w 0x33c28687068077 0x1c141b783a30682 0x104432e89f70076 0x52c0bd8021006e) (w 0x1172029c18114ca 0x15e476809712c2 0x19744fb803b03a5 0x7447b683a28077))) (q (q (w 0x1e24614814b06de 0xec476406385de 0x5d436b873900c6 0x8401b84110032) (w 0x14c0e9403b82f6 0x1c01d80210032 0x104401d81a700ae 0x1c0108019006e)) (q (w 0xc0ba872902f6 0xdbc32f899a800f 0x21dc42387430bfa 0x30c4cd84d48077) (w 0x21dc437803b09d6 0x31c201dc0010822 0x15ec1de88470a92 0x266c4418cf70bfa)))) (q (q (q (w 0x6aa029c3910f96 0x19243918ebf09c2 0x21bc029862d023a 0xa8c000887710f2) (w 0x400388790076 0xb1c208403b8006 0x1dea034c00110f2 0x174c2f48653073a)) (q (w 0x18b408e8a910b56 0x21bc19d8b5900a6 0x367443f821f0546 0x27dc01d80690002) (w 0x1c43b88790cba 0x1ab201dc0030002 0xb44191874f075e 0xe2c1d283a3056e))) (q (q (w 0x104452884eb10f2 0x2b457c40698002 0x21fc3ab85ad043e 0xcf45a8833b16b2) (w 0x1ae12f886710f6 0x199c306867b0d59 0x2d442a4852b0a5a 0xdbc12f81ab067a)) (q (w 0x5d436b82ef1852 0x3d04034800110de 0x21bc1c887cb003a 0x64000887710f2) (w 0x3b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,67707483724266341560410144),(2,131956093378672),(3,67707926504675306543439904),(6,98967590600843),(8,98967590600851),(10,8892339536715617935393),(11,131957100290162),(12,15705309290),(14,4746638510285410799007435262976032),(15,411099317750258146059101597772328565194769),(16,1058466322848366751),(17,72544035516904756356792375),(18,1080965626938466416),(19,284757040333823350210204123168),(20,1925315),(21,11745353782),(25,128655343886382),(26,15100780598),(27,8634008573885262585994),(28,927837741110206608),(29,581899525947852995545021210656),(30,51512351772440660383805878400885145655),(31,596758131592583398568383340658),(32,119307481538614),(33,132506252230801),(34,6789163014883785252999),(35,6493961064309679333511),(37,7822356348138549485713),(38,913634207547897744559365021730),(39,8080381054095857246255),(40,1085496717980942542),(41,4868169537453723666251163212447774),(42,73753219811644692762083442),(43,3367731067493410691907533251989767137664622639),(44,3456928599947523417481043944749812624466042927),(45,6288116495442413020082247230218287),(46,16443211957),(47,121506236358689),(48,231990551394260555583938303870883347218702289204600879),(49,777520042288821534622306721839),(51,8080511661237051899962),(53,4746653347429375261962515408871454),(54,113647882516871697201217591),(55,481917599077490714),(56,981886984019738776),(58,442401),(59,93698613893532953094840367),(62,981886984019738759),(63,55497439296893703018429273100930793489),(65,67708000070954872702509086),(71,123708078530674),(75,8892384608998594437216),(80,132506252337346),(87,187),(89,132506855874666),(90,981886984019738762),(93,1085490670330953761),(94,8486186900221437157409),(95,12254373960559955087875172556066847569956777475165241195233394),(97,132506923163805),(98,596757829582435369603683852320),(103,14161666207),(104,16174620825),(105,53332488683552),(107,8892123356783524380704),(109,16443531378),(110,15101288643),(111,63228093358106),(113,554663030920018898366984585331),(115,986399379404505203),(118,927825091356991543),(121,129754990026866),(124,13208337187767436369967),(125,1884275),(129,1396172513025056793),(131,123708078719133),(142,1085496717980680366),(143,3691397145),(144,14161666199),(145,8707921672962785812686),(148,1008893188419813409),(154,8670987639222432776239),(155,68312057287515953100423282),(156,11677589521),(157,30790016974870),(158,87421711597622),(159,1013430325702025373),(160,995381289220464673),(161,8892389113148514574450),(164,72845898036935740183429178),(172,1058466322848129138),(177,132505111224472),(186,432),(187,1414234190802993194),(189,14698537099),(191,8523233525602546958470),(196,188021186420761),(198,66499000662538279307149450),(199,16175079643),(209,684600475916132376),(211,1892466),(213,6510313504),(214,6862891436133170233377),(218,1558308699096301594),(225,1058469622188712050),(231,128657894269024),(235,94018043199622),(246,1008892088639684641),(247,1085480770497650735),(251,4206335084793312657414),(252,98967590600871),(253,8855473045973552775200),(254,196828017057827),(255,124804368777350),(256,14905419600110310195234),(257,873791246241448070),(258,873793445264703622),(260,770202955172765751),(261,837768498415755423),(264,8486430094597690875946),(265,116561924391106),(277,127005338443921),(279,6936866365004294652354585824919622),(280,13872987473058905071670),(282,716135566630379567),(286,463919145432834073),(287,12986944727089064566861),(295,123708951248985),(298,788216806477275166),(301,8486313018058131841126),(305,7600869302520073363534),(307,517946396431958042),(315,837765199746654346),(318,1053944578930204810),(319,103372013050147349216493623),(321,126034759864846841744384026),(326,1414190210337841178),(328,103915929821352),(333,1099002567986659442),(334,120407060594828),(336,1035941173656936487),(341,8855446048568198299678),(342,123709756448882),(348,8671010159968610672778),(352,1008907483346092065),(354,131956429406262),(357,12349218870),(358,16174915741),(370,72544183289052020098359408),(373,8264852962146884255774),(377,4243233054552072863763),(380,851265548905308207),(381,1396146674501730326),(382,1396146124410372118),(383,102266662445202),(385,508960090381549647),(392,6862873405791138168887),(393,916148173254425419994167525426),(394,4243233067197262110767),(396,11437499272096421175321),(397,8265123232002945269782),(405,15839486109),(406,1085497265589026992),(408,16443416690),(409,517946396431826966),(411,106393626514793042782461984),(413,420),(414,416),(417,8855450586256848289936),(420,481935743771099215),(427,1414163272303001642),(428,1414163272303001626),(429,72544035688020652079890464),(430,1414162721943142426),(431,481941791085035599),(433,56826525286097205055880275287808753670),(434,1053962723153666195),(435,1008919577906774112),(437,8855446074959296151584),(438,1823976541990764550),(441,11812593836),(447,101716369547399),(448,4206366612195231146016),(451,871582331692595750674073657376),(454,990891434361176217),(456,413),(457,8892393609601316421777),(468,12349472925),(469,269902968788123807254502015010),(478,1657386792527724592),(479,7261696893457039315142356471570479),(482,1080994218401693837),(484,188022998581270),(486,123709555335362),(487,123709890822338),(494,107213860454534),(502,113263121064070),(505,11812552750),(506,851239157404917786),(518,11409866798),(520,1425454),(521,1013429226861772953),(522,1657386792527921200),(524,128657961738355),(525,16443400306),(527,1657386792259289136),(532,986390583647084602),(533,129207314784371),(535,8634089656822644883570),(536,1085496717376848066),(538,981897982156300426),(539,1053955576194228362),(540,1085491220020101314),(543,4888642612494806257160399902589042),(546,117110606110834),(547,55497297305169081291326929475465396247),(548,15436898419),(551,8486376028315639283728),(552,63228026224662),(556,871613159669957800949916631062),(557,837753101292617783),(560,986402131405193370),(565,114363102126215),(573,13245271208861257801798),(574,63227824627737),(583,123708951249049),(585,1099010266178748588),(586,128657893621806),(587,954878033860771985),(592,96768768532615),(593,12617654318),(600,1058456975187476648),(603,98967926202503),(604,12765583798203610259485),(611,711652310115606558),(612,63779392675890),(614,129757473316978),(615,1085484072456282306),(616,70730241049186286936604787),(619,810744701695393960),(620,12081045679),(623,58830449360938),(627,557137098458473517507625189544),(630,57181517660198),(632,101716369547403),(633,67707889489577873350295645),(638,1540287703315791951),(643,1540318490648125519),(645,594273484366300711841150795806),(655,1080992568530608242),(664,8264979098125117898785),(666,1558296054712582170),(669,123709756219507),(670,255045873156951779398740230154),(680,14942313110800872046621),(681,14765432946),(692,6936484731804904448048),(694,98967590625448),(695,8265123232005696733216),(697,15101264029),(699,62129319977016),(701,53332488618016),(702,63779258556504),(704,1585320400450560032),(705,57178295943193),(706,98967791960232),(707,12765628834750780792858),(719,132506252411074),(733,70730462473201303583596658),(740,954876934013599889),(741,123708078497937),(746,26391433527334),(748,3383355),(750,193520556703776),(753,851265549442179127),(754,1414163272303001611),(760,6510215200),(763,32989308665882),(765,481918149437308975),(769,14942272559708702466054),(771,8265123215508995792923),(773,517973337956999210),(777,1103505618529640563),(778,25233760344),(780,6936763988521268289569),(787,8670983143869679607923),(788,34458555287103333548621856),(791,247613398214215838445227622410),(794,15772000371),(800,3837386686476415598630),(801,517946946456313882),(802,6980042808),(805,508960090113040416),(808,8892389113697733558387),(811,1013430327245963474),(813,132505849667699),(814,428),(815,132506923270319),(817,203424281813093),(821,123707139006579),(826,8634089651325086744690),(830,56630755057686),(831,67133518563449852033142546417290903586),(832,1675403390463148084),(833,8634004027399043727402),(834,856725237389638850566653460506),(835,53332220182560),(837,193520556802080),(838,62129319837744),(839,1855545175863656528),(842,916146359718113031114648567858),(843,57180510674969),(846,86321864269857),(856,128108541304966),(861,711652310921109534),(862,6510313552),(864,126457730384006),(865,63777580441625),(868,1396148323769171987),(869,436897547668365329),(870,11437697461266552389687),(872,2312457169540490718598010230849570),(875,3547451),(880,126457729998987),(881,1080987069696835665),(884,170427993604121),(885,12349218862),(890,3514649),(893,129208052998283),(895,517964540789874717),(897,72846488481386329552527474),(898,481918149437284378),(901,8892398117600668303566),(904,15839289450),(906,12987543778957967622176),(907,13087662225),(913,72846451439261251011944563),(916,3547439),(921,129208052736139),(924,3547447),(938,1035908187906162790),(941,1080944184179867760),(947,1053922586415644778),(948,3514715),(956,886435798775119739300476305455),(957,73753367385609375925518508),(958,1053968764360220726),(963,39881586512057762335909090680954421278),(964,4243233054552609906714),(968,12765561280205473407005),(970,1540294300586934294),(976,15705358563),(992,1085497268005109960),(1009,15839232181),(1017,1540294300586934342),(1029,8633913997743332073631),(1045,810742502202212376),(1046,247615513981987629636415406086),(1062,15101288656),(1098,10671595659),(1100,927821796849270862),(1114,13893214406),(1120,1080977169931173935),(1121,12765561280206010277917),(1151,86871082917935),(1168,927840490828922958),(1187,1035926881885814886),(1200,8855446057364291846193),(1209,1035951067181686880),(1228,8855473062466563088465),(1233,11745411217),(1247,11142297321521979711530),(1249,8855419025868775497821),(1255,1302675),(1256,10671562887),(1260,2312442310330272334883283488047144),(1272,123709018415257),(1275,3514721),(1277,3514703),(1285,1008886590141939808),(1286,837749804301860922),(1294,1802413),(1300,7674764354758795935880),(1304,1085497268004839597),(1310,3449175),(1317,80273610948662),(1321,1433773),(1323,15033114678),(1325,12987016787981905813536),(1327,1008905283852566574),(1328,1013430877135847578),(1330,12483715218),(1333,87421711753363),(1346,1053969871657287846),(1347,3416411),(1352,1974445),(1358,1612350795918393382),(1363,810742502202261534),(1364,1085497268004847784),(1366,16175079631),(1368,134702792384664),(1369,1657386792527913008),(1373,3449203),(1375,1035947767102824487),(1376,1302555),(1390,14698143901),(1407,129207314800838),(1411,13577312601639481630737),(1419,126038633780181512552374298),(1435,15839494325),(1445,873778601320824878),(1446,109411771653779054783848495),(1448,3416427),(1452,3449191),(1462,129204361674891),(1464,123709018464408),(1465,123709555286161),(1466,1695939),(1467,1085491219147604166),(1469,1507377),(1470,1482928),(1471,1080967276340117648),(1473,12617941144),(1475,14698143883),(1476,15101264077),(1477,15101173912),(1481,8892389113699881304268),(1483,15101296841),(1485,15839469781),(1488,132506923532469),(1491,1035951066040360999),(1494,132506923573449),(1506,16175145129),(1508,124806650757288),(1509,134156593750204),(1519,129207381631133),(1529,134156191015117),(1533,13577312604388730871887),(1537,1302551),(1538,1507485),(1546,98967590600758),(1549,3514711),(1556,11585037196439035723823),(1557,129207784169611),(1561,62871669684270893469147274),(1564,16174940329),(1572,8855419053355559501905),(1574,16175169705),(1578,107214464753839),(1589,120407194804371),(1598,16174776465),(1601,111838699712602522761609266),(1605,188022394576903),(1609,16174669990),(1618,11745435801),(1622,8670987639222433071242),(1623,16376488109),(1641,132505044304017),(1642,8670987648019868237962),(1645,11342651537),(1647,12147990681),(1650,12349513885),(1652,109411608748178),(1654,127005338452137),(1660,101716369547318),(1662,711654512695975969),(1668,837768498281513018),(1669,16174669994),(1670,873794544776331398),(1676,12080881816),(1678,11437499272096421175334),(1683,120410080534685),(1694,131957033541800),(1695,8634067138824709456076),(1700,13208386732862775025743),(1709,127005338452103),(1710,1035941174596657182),(1712,927843787483856943),(1713,594280740356679543246790705208),(1719,1053944579131490463),(1722,102264782659642),(1726,108207716328605866317365278),(1729,11437499272096421175318),(1731,15033630809),(1734,8080547694432385982598),(1738,15772016813),(1739,1085466478122352670),(1742,127004197142558),(1745,132503232192566),(1746,1080977166776803382),(1748,98967925956662),(1753,123709555024025),(1761,8855364983771751915550),(1762,1053941280395296874),(1765,1035941169227751463),(1772,1053944571010342955),(1775,67707889381477186628796509),(1777,1008905284121591904),(1778,47153494062834282639663137),(1779,702645114417979425),(1780,66498447197157976588845200),(1782,878300894927724689),(1796,1053955572166901807),(1798,8634112112688173015079),(1801,134704738664600),(1812,8634112174271025766570),(1832,132506722099345),(1833,911196412949700897872745807919),(1839,1286201),(1842,132506923434160),(1847,886435798775263854489156403279),(1851,13208332681419029930031),(1855,86871619592215),(1873,1080962878159519856),(1874,13651108582384392953911),(1885,1035907085978165295),(1886,13208377720164082704431),(1887,15235260584),(1892,1482905),(1894,8855364976073895190575),(1896,8855450578559863816336),(1898,1008893188419747873),(1899,8670956114573656211590),(1901,981883686357368922),(1903,132506923622569),(1907,810742502202146832),(1909,1417361),(1924,12618608857900418482255),(1927,1035941170838364177),(1930,837765199746654367),(1941,8486484144393913065499),(1942,123157785288762),(1944,126454038577241),(1945,123709890822172),(1946,1008905284121591897),(1950,15200626080675678322767),(1952,981871590654828571),(1953,104576031414278396255363101),(1955,15705317533),(1959,932341339932147846),(2009,132506654998697),(2016,91277847448039477437923375),(2017,120958695481496),(2018,14765236376),(2029,126455582449809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2401082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x21e40d380c50555 0x21ba034c4110002 0x1114267401f803e 0x211c553838b1f66) (w 0x6ac2a4854f0aa6 0x1ca40298a91003e 0x201c43b886f02ea 0x29c7e0401f8002)) (q (w 0x7400f806880a7 0x443c803b0032 0xc6a00ec0070006 0x75407e833301fa) (w 0x74200fc1d30296 0xd0407e83a30bc6 0xee1778d1d05fa 0x7e003801f0039))) (q (q (w 0x3cc19088b5017d 0xe2c0618ab11f8a 0x128425b8031180a 0x2994686819513a2) (w 0x273c6ca873303aa 0x3012034c1a703a6 0x68c4e18bdf004a 0x40c30a86290a92)) (q (w 0x19744fb850d0d16 0xe443f281750e72 0xe443e58e531332 0x3afc3534025834e) (w 0x30e408e862d01b6 0x10442f88477004a 0x26fc14386d0804b 0x25044b089731566)))) (q (q (q (w 0xe443e581750e52 0x24f444f89390822 0x2a440688de280e7 0x40c41c8ec900e6) (w 0x1044012893d174e 0xc0ba873900d2 0x740d38605000e 0x1b8401b4025803e)) (q (w 0x397c0ca406983a6 0x1b8407e80d505f6 0xe1a03dc1d303aa 0x52203dc07b043e) (w 0x30e42798ee700a6 0x17c42a484770aa6 0x19744fb8a910d16 0x14e20881750e52))) (q (q (w 0x152461c8553128d 0x14c38a868b08ee 0x19744fb807b1522 0x104400c81750e72) (w 0x74003800300d2 0x104402b801f004a 0x5d439481a700d2 0x6400f801d0006)) (q (w 0x19401b4003804a 0x62003c1d31c52 0xe9200ec41100ae 0x175415b81d305f2) (w 0x1ccc7a7401f84be 0xb441b94025939e 0x75202bc65100a7 0x19601282d10942))))) (q (q (q (q (w 0x1774525847708d5 0x27dc0bd81d30302 0x235c000886d0cba 0x4f442740698006) (w 0x233465684170972 0x1ee000886d0056 0x20bc07e850f0f29 0x30ac03d89d103aa)) (q (w 0x443688d50892 0x1da460d88d706b6 0x14bc1ae407b8cba 0x5d436b82e9062a) (w 0x14f430182f28103 0x108404080858402 0x1df4305860f0c4a 0xcf45a8888b11b2))) (q (q (w 0x7ec46e82210436 0x1c2088dd9003e 0x235c466807b0032 0x238446a800110da) (w 0x21e52b802680f7 0x69c2e688d711b2 0x1ee03d88d508be 0x235c46c845f010d)) (q (w 0x368c73240878b9a 0x17742a484771742 0x235c32e89f70d16 0x2b04146408980f6) (w 0x1b5c2108081010a 0x5d426f821b0442 0x23643be860b003e 0x3052040c8dd1116)))) (q (q (q (w 0x152423b85531872 0x27dc548868b0bba 0x20403d88d70cba 0x6400384111bb2) (w 0x21b446688d50112 0x1ee00180690002 0x1a403d808711a9 0xe03d81a70006)) (q (w 0x143ad89d11085 0x31ac4e88754800b 0x283410f803a80d3 0x2b7442f407b8eaa) (w 0x15e54880568103 0x216105820f1e29 0x87c795408799aa 0x2366e185f08113))) (q (q (w 0x1e9c64140938002 0x9741b7836d0d52 0xccc1338359021e 0xcec55d81750dae) (w 0x2b04199409585de 0x24c1b581d501fa 0x3b5c30e40998006 0x30141de80450c42)) (q (w 0xd340428b7b0dc6 0x3b246f18ca519b6 0x18d408f883918d6 0xbbc4a0800110f2) (w 0x26447685d90f96 0x1745e5409b8006 0x3b7c02b8ebf1792 0x10cc07340579522)))))) (q (q (q (q (q (w 0x26a005c00b030a 0x18ba02ec0fb00ae 0x2c5c3f9816902ce 0x110c2c9854b004e) (w 0x197460d833d1892 0x198c0f885f10a92 0x1ce455d868b0076 0x19740ba833b13ee)) (q (w 0x1734000808d06d6 0x32946158086804f 0x3b247528de30b56 0x47c19d88391576) (w 0xbbc01388791256 0xc000863506d6 0x3352013c05d01f6 0x15c013405d9856))) (q (q (w 0x178c268402781f6 0x2e1c529849306ca 0x1a5420886650cf6 0x248c17780630b5a) (w 0x5d436b873911d2 0x35ba02bc33b1576 0x18c01d8411042e 0x5d436b87390032)) (q (w 0x73c0318410810f 0x1b5c04c887911da 0x6400081750e72 0x14c208408d804e) (w 0x21bc548806b0133 0x26e00c806b8002 0x306c474850711e5 0x27604d80970cba)))) (q (q (q (w 0xec20882171925 0x26c04e809f80c6 0x5d436b87390032 0x2df414883a48137) (w 0x30a204ec2d11a16 0x1b5c029841103de 0x21bc17781751522 0x3422052c0190002)) (q (w 0x11dc4188fb31d92 0x2a4479685f108fa 0x27c04d80a5012e 0x640ba87390dae) (w 0x9c001809b814a 0x24c43c4027811a 0x35a046c0010006 0xbac241880705c2))) (q (q (w 0x3afc5e5409390f2 0x24a04fc0db05ba 0x21e443a808d0a1a 0xe02046c0030002) (w 0x249c48f8923004e 0x300c22c40938006 0x29632e89f71836 0x297a046c093011a)) (q (w 0x20e47648093994a 0xf6c07c81890822 0x25044b9891d127a 0xcec60d8b59011a) (w 0x98a046c0030cba 0x85c4d140a79d92 0x20d407685831ac6 0x248c2f58d95014e))))) (q (q (q (q (w 0x3b2412d40a9924e 0x24e15180928157 0xd9c7758cdb1bc5 0x232049cec90126) (w 0x472046c027034e 0xfe01f843f013e 0x36c5e58c4d1d7d 0xfe316803f00a2)) (q (w 0x21473b85ab00b9 0xfc04640518822 0x249a02ec0270006 0x294491891f0702) (w 0xadc2854085834e 0x21dc3c3838b074a 0x2a9a042c0850002 0x1aec068809f9d92))) (q (q (w 0x296000887510fe 0x58c41a81030821 0x15242a9892101a2 0x248c2f8868b08ee) (w 0x5d439c865d13ee 0x10da056c1a71522 0x30146938fc509e2 0x7a058c2cd0ad6)) (q (w 0x2fe20880b7843e 0x3b2404e8d09128e 0x1f0204eca9101a2 0x15243858d3f078e) (w 0x1a1c06984b308ee 0x2b404e8d871e12 0x64052865d1836 0x292056c1a71522)))) (q (q (q (w 0x372c00f40c1834e 0x22438240c391d2 0x2e0c2b7836f003e 0x58c2a98fc50822) (w 0x1a1c06984770a92 0x2b4060809d1b0e 0x2260d38a910032 0x25e000809710f1)) (q (w 0x9c02e808d0112 0x365c19640278006 0xb1202ec38b01e6 0x3052046c0270006) (w 0x19443918ebf0fc6 0x2a44316803f0056 0xc046800110da 0x295c343408d804e))) (q (q (w 0xe2c61940ad91ae 0x203463e82e1170e 0x2b454884770906 0x2b646988d70cb6) (w 0x20bc406851d0d95 0x30141c58cf918fa 0x235420e84b9109e 0x2a4432e8769015a)) (q (w 0x234c46b88cd058a 0x23400c800110da 0x17c2056c003004e 0x8ba060c8d71b4a) (w 0xf6c34585550aae 0x149c0588a57109e 0x306c46e8a9111b2 0x69c32e89f70b02))))))) (q (q (q (q (q (q (w 0x234c060800110da 0xcdc7e240b191ae 0x30141c58cf918fa 0x235420e84b9109e) (w 0x19743b489f70162 0x234c46b88cd1522 0x23405680c10032 0x360a001c0270006)) (q (w 0xadc1d38341088e 0x27ec39c87cb077a 0x19740ba83910af6 0x239c48388930c96) (w 0xa013c8fd0902 0xca46f4408d8052 0x294c16786af18aa 0x1044310838b074a))) (q (q (w 0x34fc03180271bbe 0x4c00783b70012 0x5d436b87390786 0x2dd447e8a5b0a92) (w 0x21cc32e89f7120a 0x23400c88e70002 0x212013c003122a 0x15241e183b71a7e)) (q (w 0x24145ba88fd14b6 0x2454046865d13ee 0xa013c0270006 0x23404d408596ea) (w 0x222046c085004e 0x9c042808d0c3e 0x4c1da890503ae 0xc1dc8009001e)))) (q (q (q (w 0x20dc1a38318804f 0x95c0bb865e810b 0xbbc224861b023a 0x342c20840898c5a) (w 0x26e1ed8188811b 0xf3441485050d2d 0x1042056c873091e 0x172c403808b0072)) (q (w 0x1aec000887510e6 0x21fc2f580ad10ea 0xe600088830002 0x2b647385cb1ac1) (w 0x2c660285751f85 0x2d203ec07d0049 0x845ba808f0df6 0x1502060c0fb0072))) (q (q (w 0x384c5cd84e300aa 0x70c17f84130426 0x168c5cb8a610302 0x15606e855f055a) (w 0x294c39984350961 0x3b343468926818b 0x11dc062841100a2 0x3b242d38b891b66)) (q (w 0x169406d812280a3 0x104c1e78bf30c66 0x2d642e580510a42 0xe402a80c10676) (w 0x75c66a405181f6 0xee4004800f0026 0x31e52980aa818b 0x14440f89230272))))) (q (q (q (q (w 0xe402a80c50b96 0x32601380fb0182 0x9fa05ac7330169 0x2d4208821f153a) (w 0x1f945ac806d07b6 0x19741c8833b1836 0x14d42a887de816b 0x6c26d882d0d02)) (q (w 0x4c40968f090dd2 0x306c3b487390bea 0x5d417386450dea 0x47c1a386c30cba) (w 0x3cac4918f310212 0x22944a2883f1262 0x2d4479895710be 0x154062808f0192))) (q (q (w 0x9c07d80390182 0x37420c842e8037 0x3c009807a818b 0xea03dc48f13a2) (w 0x1b5c39c80631c1a 0x93c01140c982ea 0x1ce403d80c911ce 0x314003841102ea)) (q (w 0x19d45b8407b8072 0x1ee03d8b75091e 0x32940538d491b89 0x2b2065c0c714a6) (w 0xb9406584110192 0x1ec19d8b591d92 0x2552065c0390832 0x17ac3bc40cd8b0e)))) (q (q (q (w 0x2d6406488f711e6 0x1e4479940d38676 0x1c5c1a1841d0a92 0x239c48088fd1222) (w 0x218206bc3c10786 0x15cc2a486ff0692 0x3c242828d750b46 0xb940368e6f097e)) (q (w 0x197460d84190196 0xcec5ac83910fca 0x106c35240cb80f6 0x2e5c32b821308aa) (w 0x3742af884d0b46 0x12141af40d98a3e 0x37147518ee71db6 0x294c65280c7014e))) (q (q (w 0xa8400f8e08814f 0x2b60538411015a 0x2b47758ded0b95 0x8e6ba8022815b) (w 0x230a070c1891081 0x209c41b880300fe 0xf6c07081891076 0x24c479580cc80ff)) (q (w 0x141411e882a819b 0x1fc5b984a70096 0xfc45cb8549019a 0x26c486404b8426) (w 0x7f4011804b1066 0x2e0c5c5806d0712 0x3d1c06c804b815a 0x1ec065851f002e)))))) (q (q (q (q (q (w 0x306c3b487e516b2 0x19741c8833b13f6 0x6e01380390036 0xc4a03fc28301bd) (w 0x3af4474409b85de 0x842056c8f711e6 0xf8476681f704ba 0x17ac54e80f909da)) (q (w 0x87c364833b16b2 0x37e46081750e72 0x39dc33e811703ed 0x17ac42140e18122) (w 0x35243aa40e58206 0x274400288990ece 0x49c19d8b59170e 0xb3c20840e798d6))) (q (q (w 0x15e6a4805681d3 0x2eb4218849f0f81 0x2202075c62d0b3e 0x292035c00100d6) (w 0x9c00d8a910142 0x274084883081db 0x3be47488f50cfa 0x2cc078c1031081)) (q (w 0x5d439c80ef016e 0x3ce54880530822 0x33426685490871 0x3245a6808f0c42) (w 0x23cc498892312aa 0x2d44029841101e6 0x141432e833d0ed2 0x3b42cf818f0142)))) (q (q (q (w 0x6c548802701d6 0x342c05f891080a7 0x3740eb8b771726 0xf0c43988e7121a) (w 0xecc0078013076a 0x402983b90012 0x3c2009c01b004e 0x1ce410f8077003e)) (q (w 0x47c414401b82ea 0x443782ef0a76 0x189c2b98f4080a7 0x21dc19e84c700fe) (w 0x46ce886f00a6 0x1de20c81a680a7 0x19aa05fc48f098d 0x47c7a0882919be))) (q (q (w 0x19743b482ef0d0a 0x1dc43b80bf034e 0x1c205fc00110de 0x8424780b18162) (w 0xdbc32183108193 0x184c35485050296 0x157c29d85a314c2 0x3466a40cd834e)) (q (w 0x3b246d98bc90ada 0x47c413400d8c4e 0xbbc042807f02b6 0x5d419e873908b6) (w 0x18d400680b080ff 0x3606680c9034e 0x9da042c2290821 0xb2420840c98546))))) (q (q (q (q (w 0x3b615182e2819b 0x1042078cb6d0821 0x202c20840f59462 0x3fe26b841081ef) (w 0x139a080c4d90821 0x128420841058546 0x42e151811c8213 0x1042086ca530821)) (q (w 0x3294208410f8b0a 0xae01584108223 0x1042089cd5b0821 0xa8c5bf41159fb6) (w 0x47612a8410822f 0x1042091c2a30ef5 0x1ccc20841258456 0x4b667684108257))) (q (q (w 0x1042097c6190821 0x365420841318572 0x76151801c8267 0x1042039c2a300e5) (w 0x268c20840a98152 0xde01b84108273 0x1042012c0250821 0xb042084007800e)) (q (w 0x1960328410827b 0x1042055c0ab0821 0x31c208407d80fa 0x35e06b8410818f) (w 0xf72053c0a70821 0x12c2004c009001e 0x33f47648cdb1dd6 0x3ec21681590252)))) (q (q (q (w 0x3e013800110f2 0x3e4320847b0755 0x4a467e811d043e 0x107c310828b0656) (w 0x35746e1804d17f6 0x21ec433800f10ea 0x220c2f5850d0c0a 0x21e407d852710fe)) (q (w 0x211a007c0270002 0x105425c82b70752 0x186c09a8621082e 0x13b437d85ab0192) (w 0x4f4657821f1afa 0x2d6454383410cf6 0xcf42bb857d0f96 0x3c43b83910676))) (q (q (w 0x21fc43788830bd6 0x9c00088790a1a 0x365c1c98cfc801f 0x1a9459b805d0662) (w 0x21bc31680bb0112 0x3c0ba86d710e6 0x3e013800110f2 0xd0409e8b7b1f81)) (q (w 0x21fc43c88830aee 0x9c0ba87291102 0x136000886f001e 0x201c0c680470d81) (w 0x20a4051841708c2 0x97c7e081030c1a 0x5ec38186210132 0x220443f887310de)))))))) (q (q (q (q (q (q (q (w 0x2d440ba87390e52 0x154c5538d97067a 0x2ec0528a910002 0x3c026806b1522) (w 0xcc00a4047804e 0x3d200ac00110f2 0x21e404c812f053e 0xb435840338002)) (q (w 0x12746698e510172 0x3f0415b80a3100e 0x1ca4440887f002a 0x4437800f02ea) (w 0xd8a00ac04d004e 0x322c019847f0122 0x357435d823f06be 0x11c43b801510ea))) (q (q (w 0x21ec433850d009a 0x1e64440887f10f2 0x9c19d8a3d0722 0x4da007c001001e) (w 0xe0c5328ce501f6 0x2bfc23a807d0c2e 0x424018840d0202 0x940ea89d1005e)) (q (w 0x5600789cf019e 0x1ce4583803d101d 0x841c881750f96 0x9647988ed001e) (w 0xb653588951419 0x9600a802511ed 0x16420b8ddf0a69 0x1b040a5811900b6)))) (q (q (q (w 0x27440e981d50df6 0x81407683a4805f 0x29ac44a838b0406 0x4646f2403193a2) (w 0xbc01886fb03aa 0x5d439c8b7513a2 0x182017c33d150e 0x74c0ea86fb01aa)) (q (w 0xe2c6f340338042 0xcc039802f022e 0xec0108b750c0a 0x5d439c8025043e) (w 0x96013800f002a 0x207c01881e910bd 0x24f4019802f817a 0x3c5ba802501f6))) (q (q (w 0x9c00a81750e72 0x2141c280fe802b 0x4e425180e91b1a 0x46c6c3402583a6) (w 0x3f4019cb4b0cfa 0xf60e981d50302 0x24f4023c0c70179 0x9601e8025009b)) (q (w 0x454251838b0329 0x354019403d83a6 0x1340e981d501fa 0x3c0138025007a) (w 0xce2b58fc4804b 0xa4012403d83da 0x5409581330152 0x336c1df8920804b))))) (q (q (q (q (w 0x2e1c6358ec913a2 0x384036404d9dd6 0xec364804d1b0e 0x1f9439c8b59015a) (w 0x3c1c881750676 0xec06f404d843e 0x87c0ba8d610e72 0x1814007804d00b3)) (q (w 0x1a2026c025002a 0xcc42f405b970e 0x16c019c83f03ce 0x9c026893d00b7) (w 0xe4479e404d801e 0x3cd475189210bd6 0x3bac764809319b6 0x1b407280f880bb))) (q (q (w 0xcec3f2873916b2 0x162035c39102ea 0x166007806b00ba 0xe2c1d282b70ad1) (w 0x1434181854f10be 0x24f44ab89311246 0x1814012804d00b2 0xe0c0874015802a)) (q (w 0x128c3758195048a 0x4cc0e981150272 0x2f1475f40258256 0x42c06d8bcb0246) (w 0x1c4407d803f00ca 0x18140078a910c5a 0x79c41f4015802a 0x5ec01b403f90be)))) (q (q (q (w 0x16b404d4007800e 0x39c019802300be 0xfca011c33b1576 0x17ac055403381d2) (w 0x4440028f350d1e 0xcc01e86e3024e 0x9f41c88023002e 0x125400c810d0132)) (q (w 0x3c5c38015000e 0x27446f24005804e 0x15b401940239bce 0x128c375838501ee) (w 0x15c1724033821a 0x379a01ec33b16b2 0xf400b80a71f8a 0x1b8c35e8549008e))) (q (q (w 0x1c24a80190066 0x9c0868099000a 0x33a2002c00f002a 0x11cc51482130092) (w 0xcc42e48497084e 0x2b745c38b750536 0x75409081d30302 0x74c0c08a6501f6)) (q (w 0x16c5d340078f42 0x1400c801f016e 0xce0138015001e 0x2b479680ef11e5) (w 0x1c19d8b590066 0x1e00a8005001e 0xce63589d11419 0xf60bd801b016e)))))) (q (q (q (q (q (w 0x5ec01e80690179 0x22c05b880e807b 0x207c0f48080808f 0x7401e80c3008e) (w 0x9c00381750e52 0x5400c8005001e 0x2dd43708060800f 0x75406a81750e72)) (q (w 0x27422d403d83a6 0x1b5c39c806301a6 0xc40d6404982ea 0x2dd4017801b016e) (w 0x27400d80bc805f 0x1ca401e801d005e 0x14003804902ea 0x9c00780150032))) (q (q (w 0x12e468c885e803b 0x2e9c4a3841d19b6 0x5c00f80b7157e 0x2a1c19d8b59015a) (w 0x740618049067a 0x540038019000a 0xfa003c00f1dd6 0x31f404e838b0036)) (q (w 0x3c0138007012e 0x1e00a8019000a 0x30c00380471d75 0x64002800f003a) (w 0x27440164005802a 0x27a003c531035a 0x4ec73f810d0222 0x21bc09e834105de)))) (q (q (q (w 0x140d380270002 0x2df408681f8801f 0x5609280e90272 0xa72003c00711d9) (w 0x31ac011401b82e6 0x10ac03c801b1bce 0x7fc66a401b821a 0x2744764801102fe)) (q (w 0x4608681310222 0x6c008869d1bcd 0x85c0788015034e 0x69c0ba87390076) (w 0x140078015000e 0x31ac008401b804e 0x47c41c89d11416 0xec10b80f10036))) (q (q (w 0x1c17781750e72 0x69c013800f002a 0x21c0d34011800a 0x3c00a80070022) (w 0x3b52003c027000a 0x2a9c66d834d180a 0x18d408f88291d92 0x367443782ef004e)) (q (w 0x13a007c001000a 0xf12008c8470296 0x1abc1d28d970532 0x20c33d838d037a) (w 0x211c00888770992 0x52c414836f0336 0xbbc3c4847d0bf6 0x69c43c850d0032))))) (q (q (q (q (w 0x9c003886f001e 0x116a007c0050002 0x17da005c00b0066 0x46177836f1582) (w 0xe8c00ac3410d99 0x5d439c800b0022 0x2e0078005034e 0x336c1a68c050359)) (q (w 0x23b422d8ec91a12 0x546024011804e 0x130c1e48606802b 0x96407e867f06da) (w 0x52c1ab85e503a2 0x5041d1809506de 0x3b240718cdb069a 0x87410c801500fe))) (q (q (w 0x44177803b03e2 0x181400385cd0c6a 0x28f40ba86d70e72 0x69c19d8abb0cc6) (w 0x9c005800f000a 0x23ac60184508017 0x18c796845b0852 0x3c0ba87390dae)) (q (w 0x69c003800b0032 0x23440014005800a 0x2fc001c00500ea 0xdc44a8070800b) (w 0x28402980c0800f 0x2e00088730006 0xa4050800d0181 0x1ea005c00b0006)))) (q (q (q (w 0x2c00180a1017e 0x4623e8840801f 0x14140d3831100c6 0x2841e6800700f6) (w 0x1b5c39c80c5091e 0x3c001800b02ea 0x3ac01c400796ea 0x14c001400b8006)) (q (w 0x144063400b8016 0x79441f400f8006 0x3c05a881f10be 0x1540478007004a) (w 0xc009800b01f6 0x144787844e801f 0xc0038591024e 0x1540478071001e))) (q (q (w 0x3ac001800b01f6 0x34001400f8006 0x2e014800b001e 0x147c06c81070095) (w 0x1c01c80cb002e 0x306c4fd83910fca 0xcec5ac865d0ed2 0x2c2006c0030016)) (q (w 0x2940798955013a 0x2a440c7859f0a0a 0xc0058007001a 0x2dc04680d6801b) (w 0x21cc488890d01ba 0x1c006800911ce 0x2c000865d0ed2 0xdfc022400d8006))))))) (q (q (q (q (q (w 0x287476880671a12 0x4fc2dd8a61172e 0xc20c855f055a 0x74c0a581b4801f) (w 0x23ac20e865d0ed2 0x1c474800b11ea 0x14003800f034e 0x32007c00b001a)) (q (w 0x4e001800b00ee 0xfb420189f100fd 0x44c69e8a851e8e 0xc0068007025a) (w 0x85c11a80158016 0x5d439c803b0412 0x3c005800d000a 0x1600681a70026))) (q (q (w 0xc02188ff0131 0x443a80051522 0x3446844007800e 0x69c548845b1d92) (w 0x42007c005001a 0x141400780630166 0x1c04c81a70b3e 0x1b5c39c80051522)) (q (w 0x34001800b02ea 0x43404c8014800b 0x69c01d8063042e 0x239c439891101ba) (w 0x1b5c39c80050012 0xc005800102ea 0x123c0384005801a 0xc01a88d10042)))) (q (q (q (w 0x1e002800110da 0x20342e582310595 0x234c1c8808b0fca 0x2384468802b000e) (w 0xc002800110da 0x2344020859e800f 0x260028003006a 0x13343e081051551)) (q (w 0x2a443168143175a 0x234400380090056 0x14001800110da 0x23547a188d2800f) (w 0x168c2a48419079a 0xd442788d10082 0x3dc1d3400991be 0x5c0868c15019a))) (q (q (w 0x21b432e87690012 0xc00288cd0002 0x56c1fa400b800e 0x31424788d51706) (w 0x237c01a884f11a2 0x36a411883a6801b 0x234c045880d0b96 0x234400b800b001a)) (q (w 0x1da400483910fca 0xc46680070cba 0x2762005c00511c2 0x13f40378705051a) (w 0x7c10d815b0d06 0x26446a85051bb2 0x2334548818f0b3e 0xd442788d111b2))))) (q (q (w 0x237c001800110da 0x5d436b865d1836 0x2c556800511a6 0x1c32e87690012) (w 0x1446e8003119a 0x157c37f88d48003 0x1042d18549109e 0x44668035034e)) (w 0x578003000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h7 h43 h55 h59 h60 h61 h80 h91 h95 h96 h107 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401082 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3886,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),Z1824,(R Z2697 u124 124)⟩,⟨⟨(R u7 Z305 7),Z3976,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1076,Z2019,(R Z2990 u62 62)⟩,⟨⟨Z518,Z4084,Z518,Z518⟩,(R Z1283 u91 91),(R (R u43 Z2195 43) u59 59),Z3460⟩,⟨Z657,(R u126 Z1536 126),(R u63 Z2390 63),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z936,Z1872,Z2753⟩,⟨⟨(R u7 Z354 7),Z4000,(R u7 Z354 7),(R u7 Z354 7)⟩,(R u82 Z1121 82),Z2052,(R u126 Z3222 126)⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z4107,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,(R u82 Z1328 82),Z2267,Z3524⟩,⟨Z690,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2482 u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨Z173,Z3935,Z173,Z173⟩,(R u18 Z985 18),(R u34 Z1911 34),Z2872⟩,⟨⟨(R u1 Z417 1),Z4026,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1192,(R u43 Z2077 43),Z3318⟩,⟨⟨(R Z612 u80 80),Z4137,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1394,(R (R Z2323 u111 111) u125 125),Z3594⟩,⟨Z724,(R u98 Z1730 98),(R u34 (R u18 Z2560 18) 34),Z3806⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3956,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1043,Z1959,Z2922⟩,⟨⟨Z455,(R Z4046 u91 91),Z455,Z455⟩,(R u96 Z1228 96),(R u34 Z2137 34),Z3385⟩,⟨Z632,Z1479,Z2359,Z3654⟩,⟨Z784,(R u43 Z1766 43),(R u123 Z2634 123),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3899,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z906 82),(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u7 Z309 7),Z3982,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u18 Z1087 18),Z2028,(R Z3015 u124 124)⟩,⟨⟨(R u43 Z522 43),Z4090,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u18 Z1290 18),(R u60 (R u43 Z2226 43) 60),Z3467⟩,⟨Z663,(R u126 (R u96 Z1541 96) 126),(R u63 Z2398 63),Z3735⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3919,(R u65 Z116 65),(R u65 Z116 65)⟩,Z949,Z1881,(R Z2778 u62 62)⟩,⟨⟨Z379,Z4007,Z379,Z379⟩,(R Z1151 u55 55),Z2056,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z584,Z4111,Z584,Z584⟩,(R u82 Z1334 82),Z2281,Z3543⟩,⟨Z695,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2487 u80 80) u128 128),Z3774⟩⟩,⟨⟨⟨Z185,Z3941,Z185,Z185⟩,(R u82 Z1000 82),Z1929,(R Z2884 u55 55)⟩,⟨⟨(R u1 Z424 1),Z4030,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1213 96),Z2096,Z3325⟩,⟨⟨(R Z617 u80 80),Z4143,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u60 Z1414 60),Z2329,Z3603⟩,⟨(R u7 Z735 7),(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3823⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3962,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1052,(R Z1979 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z472,Z4053,Z472,Z472⟩,Z1242,(R u98 Z2152 98),Z3415⟩,⟨Z638,(R (R Z1496 u95 95) u125 125),Z2364,Z3680⟩,⟨Z792,Z1782,Z2647,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z912 82),(R u98 Z1839 98),Z2732⟩,⟨⟨(R u7 Z316 7),Z3986,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u82 Z1107 82),Z2041,(R u60 Z3087 60)⟩,⟨⟨Z529,Z4094,Z529,Z529⟩,(R u18 Z1303 18),(R u60 (R u43 Z2231 43) 60),Z3491⟩,⟨Z667,(R u63 Z1566 63),Z2435,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3924,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z964 u91 91),Z1894,Z2783⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z4012,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2063,(R u63 Z3235 63)⟩,⟨⟨Z590,Z4127,Z590,Z590⟩,Z1347,(R Z2297 u61 61),Z3574⟩,⟨Z706,(R u34 (R u1 Z1669 1) 34),Z2512,Z3789⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3945,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),(R u98 Z1938 98),Z2904⟩,⟨⟨(R u65 Z440 65),(R Z4037 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1217 96),(R Z2114 u107 107),Z3333⟩,⟨⟨Z622,Z4147,Z622,Z622⟩,Z1447,Z2336,Z3633⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨Z261,Z3967,Z261,Z261⟩,Z1064,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2946⟩,⟨⟨Z489,Z4058,Z489,Z489⟩,Z1251,(R u98 Z2160 98),Z3434⟩,⟨Z647,Z1506,(R u126 Z2369 126),Z3686⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R u60 Z2655 60),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z922,Z1854,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u7 Z320 7),Z3994,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u82 Z1114 82),Z2045,(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨Z539,Z4098,Z539,Z539⟩,(R u82 Z1319 82),(R u60 Z2240 60),Z3500⟩,⟨Z671,(R u63 Z1572 63),Z2458,Z3758⟩⟩,⟨⟨⟨Z158,Z3931,Z158,Z158⟩,(R u18 Z972 18),Z1903,(R u126 Z2794 126)⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z4021,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,Z1185,(R u43 Z2068 43),(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨Z600,Z4133,Z600,Z600⟩,(R Z1363 u59 59),Z2307,Z3579⟩,⟨(R Z719 u80 80),(R u98 (R u65 Z1695 65) 98),Z2538,Z3800⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3952,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1025,(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4042 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1224,(R u34 Z2125 34),Z3341⟩,⟨⟨Z627,Z4155,Z627,Z627⟩,(R Z1470 u61 61),(R Z2354 u62 62),Z3641⟩,⟨Z778,(R u43 Z1754 43),(R u123 Z2622 123),Z3837⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3972,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1071,Z2013,(R Z2963 u125 125)⟩,⟨⟨Z504,Z4062,Z504,Z504⟩,Z1267,(R u43 Z2179 43),Z3445⟩,⟨Z652,(R u96 Z1528 96),(R u126 Z2375 126),Z3706⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2670,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3895,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),(R u98 Z1826 98),(R Z2699 u124 124)⟩,⟨⟨(R u7 Z306 7),Z3977,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u18 Z1077 18),Z2020,(R u126 Z2997 126)⟩,⟨⟨(R u43 Z519 43),Z4085,(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1285 u91 91),(R (R u43 Z2196 43) u59 59),Z3462⟩,⟨Z658,(R u96 Z1538 96),(R u63 Z2392 63),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z937,Z1874,Z2756⟩,⟨⟨(R u7 Z361 7),Z4004,(R u7 Z361 7),(R u7 Z361 7)⟩,Z1129,Z2053,(R u126 Z3223 126)⟩,⟨⟨(R (R Z563 u91 91) u107 107),Z4108,(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,(R u82 Z1329 82),(R (R Z2270 u107 107) u124 124),Z3538⟩,⟨Z692,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3764⟩⟩,⟨⟨⟨Z174,Z3936,Z174,Z174⟩,(R u82 Z997 82),(R u34 Z1916 34),(R Z2880 u55 55)⟩,⟨⟨(R u1 Z420 1),Z4027,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1210 96),(R u43 Z2080 43),Z3319⟩,⟨⟨(R Z613 u80 80),Z4138,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u60 Z1398 60),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨Z725,(R u98 Z1731 98),(R u34 (R u18 Z2561 18) 34),Z3810⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3957,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1044,(R u7 Z1962 7),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z459,(R Z4047 u91 91),Z459,Z459⟩,Z1231,(R u98 Z2145 98),Z3395⟩,⟨Z633,Z1481,(R u126 Z2361 126),Z3665⟩,⟨Z786,Z1769,(R u123 Z2635 123),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3900,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z907 82),(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u7 Z310 7),(R Z3983 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1089 18),Z2031,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z524,Z4091,Z524,Z524⟩,(R u18 Z1293 18),(R u43 Z2228 43),Z3471⟩,⟨Z664,(R u126 (R u96 Z1542 96) 126),(R u63 (R u43 Z2399 43) 63),Z3737⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,Z950,Z1886,(R Z2779 u62 62)⟩,⟨⟨Z391,Z4008,Z391,Z391⟩,Z1156,Z2057,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z587,Z4124,Z587,Z587⟩,Z1337,Z2283,Z3553⟩,⟨Z703,(R u34 (R u1 Z1663 1) 34),Z2488,Z3784⟩⟩,⟨⟨⟨Z186,Z3942,Z186,Z186⟩,(R u82 Z1007 82),(R u98 Z1932 98),Z2897⟩,⟨⟨(R u1 Z426 1),Z4031,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1214,Z2097,Z3327⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,(R u96 Z1432 96),Z2330,Z3613⟩,⟨Z747,(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3826⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3963,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1053,Z1985,(R u123 Z2940 123)⟩,⟨⟨(R Z483 u2 2),Z4055,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1245,(R u98 Z2154 98),Z3417⟩,⟨Z643,(R (R Z1497 u95 95) u125 125),(R u126 Z2365 126),Z3682⟩,⟨Z795,Z1791,(R u60 Z2652 60),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z914 82),(R u98 Z1840 98),Z2733⟩,⟨⟨(R u7 Z317 7),Z3990,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u82 Z1108 82),Z2042,(R u60 Z3088 60)⟩,⟨⟨(R u43 Z530 43),Z4095,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u18 Z1305 18),(R u60 (R u43 Z2233 43) 60),Z3493⟩,⟨Z668,(R u63 Z1568 63),Z2446,Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3927,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z967 u91 91),Z1898,(R u126 Z2787 126)⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R Z4017 u91 91),(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2064,(R u63 Z3236 63)⟩,⟨⟨Z593,Z4128,Z593,Z593⟩,Z1349,(R Z2299 u61 61),Z3575⟩,⟨Z714,(R u98 (R u65 Z1689 65) 98),Z2513,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3948,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1011 82),(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4038 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1218,Z2117,Z3335⟩,⟨⟨Z624,Z4148,Z624,Z624⟩,Z1453,Z2338,Z3635⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),(R (R Z2616 u55 55) u59 59),Z3831⟩⟩,⟨⟨⟨Z262,Z3968,Z262,Z262⟩,Z1065,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u123 Z2952 123)⟩,⟨⟨Z491,Z4059,Z491,Z491⟩,Z1254,(R u98 Z2161 98),Z3436⟩,⟨Z648,Z1508,Z2370,Z3688⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R u60 Z2656 60),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3910,(R u1 Z91 1),(R u1 Z91 1)⟩,Z924,Z1860,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u7 Z322 7),Z3997,(R u7 Z322 7),(R u7 Z322 7)⟩,(R u82 Z1115 82),Z2046,(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨Z543,Z4104,Z543,Z543⟩,(R u82 Z1322 82),Z2241,Z3503⟩,⟨Z674,(R u63 Z1573 63),Z2459,Z3760⟩⟩,⟨⟨⟨Z159,Z3932,Z159,Z159⟩,(R u18 Z973 18),Z1905,Z2802⟩,⟨⟨(R Z405 u80 80),Z4022,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1186,Z2070,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨Z601,Z4134,Z601,Z601⟩,(R Z1364 u59 59),Z2309,Z3589⟩,⟨(R Z720 u80 80),(R u34 Z1719 34),Z2539,Z3801⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3953,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1032,(R u98 Z1949 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4043 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1225 96),(R u34 Z2126 34),Z3352⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R Z1471 u61 61),Z2356,Z3642⟩,⟨Z779,(R u43 Z1763 43),(R u123 Z2628 123),Z3842⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3973,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1072,Z2014,Z2965⟩,⟨⟨(R Z510 u66 66),Z4079,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1268,(R u43 Z2185 43),Z3452⟩,⟨Z653,(R u96 Z1529 96),Z2377,Z3716⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2679,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),(R u98 Z1827 98),Z2700⟩,⟨⟨(R u7 Z307 7),Z3978,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u18 Z1081 18),Z2021,(R u126 Z2998 126)⟩,⟨⟨Z520,Z4086,Z520,Z520⟩,(R Z1287 u91 91),Z2223,Z3463⟩,⟨Z659,(R u126 (R u96 Z1539 96) 126),(R u63 (R u43 Z2394 43) 63),Z3724⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3915,(R u1 Z102 1),(R u1 Z102 1)⟩,Z938,Z1875,Z2757⟩,⟨⟨(R u7 Z362 7),Z4005,(R u7 Z362 7),(R u7 Z362 7)⟩,(R u7 Z1135 7),Z2054,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z4109,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R u82 Z1331 82),(R (R Z2273 u107 107) u124 124),Z3539⟩,⟨Z693,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3765⟩⟩,⟨⟨⟨Z175,Z3937,Z175,Z175⟩,(R u82 Z998 82),(R u34 Z1917 34),(R Z2881 u55 55)⟩,⟨⟨(R u1 Z421 1),Z4028,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1211,Z2083,Z3321⟩,⟨⟨(R Z614 u80 80),Z4141,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u60 Z1403 60),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨(R u7 Z726 7),(R u98 Z1732 98),(R u98 (R u82 Z2577 82) 98),Z3813⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3958,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1046,(R u7 Z1965 7),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z460,Z4051,Z460,Z460⟩,Z1235,(R u98 Z2148 98),Z3399⟩,⟨Z634,Z1490,Z2362,Z3670⟩,⟨Z788,Z1778,(R u123 Z2640 123),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3901 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z909 82),(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u7 Z314 7),(R Z3984 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u18 Z1094 18),Z2039,(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124)⟩,⟨⟨(R u43 Z525 43),Z4092,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u18 Z1297 18),(R u60 (R u43 Z2229 43) 60),Z3473⟩,⟨Z665,(R u126 Z1545 126),(R u63 (R u43 Z2401 43) 63),Z3738⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3922,(R u65 Z118 65),(R u65 Z118 65)⟩,Z953,Z1892,(R u126 Z2781 126)⟩,⟨⟨Z392,Z4010,Z392,Z392⟩,(R (R Z1176 u71 71) u95 95),Z2059,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z588,Z4125,Z588,Z588⟩,Z1343,Z2285,Z3560⟩,⟨Z704,(R u34 (R u1 Z1666 1) 34),Z2499,Z3786⟩⟩,⟨⟨⟨Z187,Z3943,Z187,Z187⟩,(R u82 Z1008 82),(R u98 Z1936 98),Z2898⟩,⟨⟨(R u65 Z434 65),(R Z4034 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1215,Z2109,Z3328⟩,⟨⟨Z620,Z4145,Z620,Z620⟩,(R u96 Z1437 96),Z2331,Z3620⟩,⟨(R (R (R Z771 u71 71) u80 80) u95 95),(R u98 Z1739 98),Z2594,Z3828⟩⟩,⟨⟨⟨Z249,(R Z3964 u91 91),Z249,Z249⟩,Z1058,(R (R Z2005 u111 111) u119 119),(R u123 Z2941 123)⟩,⟨⟨(R Z484 u2 2),Z4056,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1247,(R u98 Z2157 98),Z3432⟩,⟨Z645,(R (R Z1499 u95 95) u125 125),(R u126 Z2367 126),Z3683⟩,⟨(R Z798 u32 32),(R Z1794 u107 107),Z2653,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3906,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z2736⟩,⟨⟨(R u7 Z318 7),Z3992,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1109 82),Z2043,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨(R u43 Z531 43),Z4096,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u18 Z1306 18),(R u60 Z2235 60),Z3495⟩,⟨Z669,(R u63 Z1569 63),Z2448,Z3749⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3928,(R Z139 u71 71),(R Z139 u71 71)⟩,Z970,Z1900,(R u126 Z2788 126)⟩,⟨⟨(R Z402 u71 71),Z4018,(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u43 Z2065 43),(R u63 Z3246 63)⟩,⟨⟨Z594,Z4129,Z594,Z594⟩,Z1355,(R Z2300 u61 61),Z3577⟩,⟨Z716,(R u98 (R u65 Z1692 65) 98),Z2525,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3949,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1012 82),(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4040 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1222 96),(R u34 Z2119 34),Z3337⟩,⟨⟨Z625,Z4153,Z625,Z625⟩,Z1464,Z2342,Z3637⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z1746,(R (R Z2619 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨Z275,Z3969,Z275,Z275⟩,Z1069,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u123 Z2953 123)⟩,⟨⟨Z497,Z4060,Z497,Z497⟩,Z1259,Z2166,Z3437⟩,⟨Z650,(R (R Z1526 u32 32) u62 62),(R u126 Z2371 126),Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R u60 Z2664 60),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3911,(R u1 Z92 1),(R u1 Z92 1)⟩,Z934,Z1866,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u7 Z323 7),Z3998,(R u7 Z323 7),(R u7 Z323 7)⟩,(R u82 Z1119 82),Z2047,(R u126 Z3220 126)⟩,⟨⟨(R Z559 u91 91),Z4105,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u82 Z1323 82),(R u60 Z2242 60),Z3505⟩,⟨Z678,(R u96 Z1643 96),Z2460,Z3761⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3933,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z981 18),(R u34 Z1906 34),Z2859⟩,⟨⟨(R u1 Z411 1),Z4024,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1188,Z2074,(R u63 Z3272 63)⟩,⟨⟨Z607,Z4135,Z607,Z607⟩,(R Z1366 u59 59),Z2311,Z3591⟩,⟨(R Z721 u80 80),(R u34 Z1723 34),(R u34 (R u18 Z2551 18) 34),Z3803⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3954,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1037,(R u98 Z1950 98),Z2912⟩,⟨⟨(R u65 Z450 65),(R Z4044 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1226 96),(R u34 Z2134 34),Z3353⟩,⟨⟨Z630,Z4159,Z630,Z630⟩,(R Z1473 u61 61),Z2357,Z3644⟩,⟨Z781,(R u43 Z1764 43),(R u123 Z2629 123),Z3847⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3974,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1074,Z2015,(R u60 Z2968 60)⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,Z1280,(R (R u43 Z2191 43) u59 59),Z3456⟩,⟨Z654,(R u126 (R u96 Z1530 96) 126),(R u63 Z2385 63),Z3718⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),Z2680,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),(R u98 Z1828 98),Z2707⟩,⟨⟨(R u7 Z308 7),Z3981,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u18 Z1083 18),Z2025,(R u126 Z3010 126)⟩,⟨⟨(R u43 Z521 43),Z4089,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1288,(R u43 Z2224 43),Z3465⟩,⟨Z660,(R u96 Z1540 96),(R u63 Z2396 63),Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3918,(R u1 Z103 1),(R u1 Z103 1)⟩,Z940,Z1880,Z2769⟩,⟨⟨(R u7 Z363 7),Z4006,(R u7 Z363 7),(R u7 Z363 7)⟩,(R u7 Z1141 7),Z2055,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z565,Z4110,Z565,Z565⟩,(R u82 Z1332 82),Z2276,Z3540⟩,⟨Z694,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3773⟩⟩,⟨⟨⟨Z184,Z3940,Z184,Z184⟩,(R u82 Z999 82),(R u34 Z1922 34),(R Z2883 u55 55)⟩,⟨⟨(R u1 Z423 1),Z4029,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1212,Z2089,Z3323⟩,⟨⟨(R Z616 u80 80),Z4142,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u60 Z1404 60),(R (R Z2328 u111 111) u125 125),Z3601⟩,⟨(R u7 Z729 7),(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3817⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3961,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1051,(R u7 Z1971 7),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z471,Z4052,Z471,Z471⟩,Z1236,(R u98 Z2151 98),Z3412⟩,⟨Z637,(R (R Z1495 u95 95) u125 125),(R u126 Z2363 126),Z3671⟩,⟨Z790,Z1779,(R Z2643 u119 119),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3902,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z910 82),(R u98 Z1838 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u7 Z315 7),Z3985,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1103 82),Z2040,(R u60 Z3086 60)⟩,⟨⟨(R u43 Z528 43),Z4093,(R u43 Z528 43),(R u43 Z528 43)⟩,(R u18 Z1299 18),(R u43 Z2230 43),Z3488⟩,⟨Z666,(R u126 Z1546 126),(R u63 Z2402 63),Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3923 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,Z962,Z1893,Z2782⟩,⟨⟨Z395,Z4011,Z395,Z395⟩,(R (R Z1177 u95 95) u119 119),Z2060,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z589,Z4126,Z589,Z589⟩,Z1344,Z2294,Z3572⟩,⟨Z705,(R u34 (R u1 Z1668 1) 34),Z2511,Z3787⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3944 u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R u98 Z1937 98),Z2901⟩,⟨⟨(R u65 Z437 65),(R Z4036 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1216 96),(R Z2112 u107 107),Z3331⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,(R (R Z1444 u91 91) u124 124),Z2333,Z3632⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R u98 Z1740 98),Z2604,Z3829⟩⟩,⟨⟨⟨Z255,Z3965,Z255,Z255⟩,Z1063,(R (R Z2006 u71 71) u111 111),(R u123 Z2942 123)⟩,⟨⟨Z486,Z4057,Z486,Z486⟩,Z1248,(R u98 Z2158 98),Z3433⟩,⟨Z646,Z1500,Z2368,Z3684⟩,⟨(R Z801 u32 32),(R Z1796 u107 107),Z2654,Z3866⟩⟩⟩,⟨⟨⟨⟨Z88,Z3908,Z88,Z88⟩,Z917,Z1852,Z2745⟩,⟨⟨(R u7 Z319 7),Z3993,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u82 Z1113 82),Z2044,(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨(R u43 Z532 43),Z4097,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u82 Z1316 82),Z2236,Z3496⟩,⟨Z670,(R u63 Z1571 63),Z2456,Z3756⟩⟩,⟨⟨⟨Z146,Z3930,Z146,Z146⟩,(R u18 Z971 18),Z1901,(R u126 Z2793 126)⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z4020,(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,Z1182,(R u43 Z2067 43),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,Z1358,(R Z2302 u61 61),Z3578⟩,⟨(R Z718 u80 80),(R u98 (R u65 Z1694 65) 98),Z2537,Z3794⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3951,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1023,(R u98 Z1944 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4041 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1223 96),(R u34 Z2122 34),Z3339⟩,⟨⟨Z626,Z4154,Z626,Z626⟩,(R Z1469 u61 61),Z2344,Z3639⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u43 Z1751 43),(R (R Z2620 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨Z287,Z3971,Z287,Z287⟩,Z1070,Z2011,(R u123 Z2954 123)⟩,⟨⟨Z498,Z4061,Z498,Z498⟩,Z1260,(R u43 Z2174 43),Z3439⟩,⟨Z651,(R u96 Z1527 96),(R u126 Z2374 126),Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R u60 Z2665 60),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z935,Z1867,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z353,Z3999,Z353,Z353⟩,(R u82 Z1120 82),Z2051,(R u126 Z3221 126)⟩,⟨⟨(R (R Z561 u91 91) u107 107),Z4106,(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,(R u82 Z1325 82),Z2262,Z3506⟩,⟨Z681,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2472,Z3762⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,(R u18 Z983 18),(R u34 Z1910 34),Z2871⟩,⟨⟨(R u1 Z414 1),Z4025,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1189,(R u43 Z2076 43),Z3317⟩,⟨⟨Z611,Z4136,Z611,Z611⟩,(R Z1367 u59 59),Z2320,Z3593⟩,⟨(R Z723 u80 80),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3805⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3955,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1038,Z1958,Z2920⟩,⟨⟨(R u65 Z452 65),(R Z4045 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1227,(R u34 Z2135 34),Z3384⟩,⟨⟨Z631,Z4162,Z631,Z631⟩,Z1478,(R u126 Z2358 126),Z3651⟩,⟨Z782,Z1765,Z2630,Z3848⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3975,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1075,Z2016,(R u60 Z2969 60)⟩,⟨⟨Z515,Z4083,Z515,Z515⟩,(R Z1282 u91 91),(R (R u43 Z2193 43) u59 59),Z3458⟩,⟨Z656,(R u126 Z1535 126),(R u63 (R u43 Z2388 43) 63),Z3719⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1815 34),Z2692,Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
