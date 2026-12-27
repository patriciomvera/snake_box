import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2400873 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11677876270) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3020251149) (lf 8265082710607389065360) (lf 208914457788476)) (node (node (lf 114909770817677) (lf 16107044954) (lf 114909770817677) (lf 114909770817677)) (lf 12685058227) (lf 103971162662587912732344344) (lf 3522881)) (node (lf 7969822190145161576596) (lf 175925887434800) (lf 12986944728738600517664) (lf 3342709)) (node (lf 352291) (lf 50033081278475) (lf 15235375275) (lf 10469457948))) (node (node (node (lf 2617434119) (lf 1597498) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 117661905731730) (lf 3244303)) (node (node (lf 5570256915) (lf 131956831289446) (lf 5570256915) (lf 5570256915)) (lf 101717107859607) (lf 136904298930329) (lf 3162451)) (node (lf 50031738707979) (lf 1745091) (lf 1876069) (lf 3359103)) (node (lf 1876141) (lf 14832771277) (lf 1657386792527921232) (lf 12214255646))) (node (node (node (lf 1138699) (lf 15033172035) (lf 1138699) (lf 1138699)) (lf 3288670225) (lf 1761367) (lf 3326245)) (node (lf 17044108140563) (lf 8120639513) (lf 6510321755) (lf 3375457)) (node (lf 18144022454295) (lf 98531217821732469624815622) (lf 128108608413863) (lf 117657408552976)) (node (lf 8486285992611741450374) (lf 13960339654) (lf 1666395641519685682) (lf 12214255651))) (node (node (node (lf 918828892453707914) (lf 15369617486) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284424723) (lf 1777753) (lf 3424567)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 121510263619740) (lf 3309929)) (node (lf 2214830105) (lf 7047028807) (lf 132506789404873) (lf 13087473688)) (node (lf 15637881001) (lf 132505178595533) (lf 66527500640313) (lf 16107462768)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 63227757764691) (lf 3195139)) (node (node (lf 936836693155217544) (lf 15369764960) (lf 936836693155217544) (lf 936836693155217544)) (lf 12416622741) (lf 119311441764505) (lf 3227973)) (node (lf 1269787) (lf 581699) (lf 123709890961569) (lf 3424633)) (node (lf 1400995) (lf 13893197963) (lf 7584194637) (lf 117658213859356))) (node (node (node (lf 11208417415) (lf 15033172026) (lf 11208417415) (lf 11208417415)) (lf 96768768688294) (lf 6241853525) (lf 3391773)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 101167352037526) (lf 9150562459341049888920) (lf 3424599)) (node (lf 10403070090) (lf 1745101) (lf 958565) (lf 3473791)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 132507057660081) (lf 13825064990))) (node (node (node (lf 2885902347) (lf 1876163) (lf 2885902347) (lf 2885902347)) (lf 97318524526737) (lf 12617996333166656897046) (lf 3244331)) (node (lf 47832447000599) (lf 101717107875993) (lf 6241869853) (lf 3514795)) (node (lf 10551960966121102983190) (lf 127008023060679) (lf 127008761233574) (lf 126453501706256)) (node (lf 3825606697) (lf 62127843434573) (lf 66528306159701) (lf 1597603))) (node (node (node (lf 5301854225) (lf 136353267253326) (lf 5301854225) (lf 5301854225)) (lf 92487031301390908245950482) (lf 66526963769431) (lf 3211577)) (node (lf 963870385950048390) (lf 4094124061) (lf 6510338127) (lf 3285391)) (node (lf 2214797329) (lf 14027399367) (lf 136905372803273) (lf 123155503644696)) (node (lf 32438747504683) (lf 114912858284177) (lf 1693419987324829752) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 63227757748243) (lf 3326211)) (node (node (lf 7674638256168252833928) (lf 136354475212896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 136903762043081) (lf 3211591)) (node (lf 32437539397643) (lf 1630403) (lf 123709823844512) (lf 3187075)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 16175177901) (lf 15369207836))) (node (node (node (lf 84122371432583) (lf 16107044922) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 14832804051) (lf 3440927)) (node (lf 14161436819) (lf 3825655849) (lf 51133398212635) (lf 3342681)) (node (lf 121508719730843) (lf 1630279) (lf 2007269) (lf 85771570872336)) (node (lf 100617059377319) (lf 5436465223) (lf 1085497268139327664) (lf 827422))) (node (node (node (lf 11476885643) (lf 933955) (lf 11476885643) (lf 11476885643)) (lf 132503030849681) (lf 119311441748119) (lf 3457327)) (node (lf 30238650327047) (lf 136901614182553) (lf 53332555702301) (lf 3260771)) (node (lf 2214846493) (lf 127007486173319) (lf 62129454243881) (lf 85772107743256)) (node (lf 11879653543) (lf 53331750412305) (lf 8121131093) (lf 737315))) (node (node (node (lf 5301985291) (lf 15369683030) (lf 5301985291) (lf 5301985291)) (lf 3825639475) (lf 66526426882073) (lf 3506491)) (node (lf 84628054252200188107210760) (lf 4094009373) (lf 6376087583) (lf 3457393)) (node (lf 87046200935750735069642768) (lf 14564335817) (lf 9150666052578913616040) (lf 131951596797976)) (node (lf 96218878664843) (lf 132506252353741) (lf 1121530463204868280) (lf 113261375242286)))) (node (node (node (node (lf 73735) (lf 131953610063926) (lf 73735) (lf 73735)) (lf 8707709976289488486540) (lf 102158438020455122562727954) (lf 3514795)) (node (node (lf 1812127763) (lf 933989) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828646) (lf 123709622493337) (lf 3342667)) (node (lf 32437673615371) (lf 630857) (lf 1859683) (lf 3416479)) (node (lf 1417385) (lf 14027432139) (lf 62129722695761) (lf 136349911810076))) (node (node (node (lf 92919001391241) (lf 14362001475) (lf 92919001391241) (lf 92919001391241)) (lf 7583703087) (lf 16443449557) (lf 3178789)) (node (lf 117108525703317) (lf 3825639449) (lf 12765570287405265141786) (lf 3490139)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 100617059360903) (lf 114363102478534) (lf 64329148424243) (lf 933918))) (node (node (node (lf 86321394720907) (lf 117661569302606) (lf 86321394720907) (lf 86321394720907)) (lf 1080961228892078224) (lf 972895731106496662) (lf 3277107)) (node (lf 100615582834835) (lf 11584825526706189451290) (lf 105180088500219139439820828) (lf 3424615)) (node (lf 53328528793625) (lf 8486466154191170060422) (lf 66528037642281) (lf 95667712540696)) (node (lf 12416589993) (lf 62128917192721) (lf 134705476960436) (lf 1876003))) (node (node (node (lf 5301985311) (lf 15033172058) (lf 5301985311) (lf 5301985311)) (lf 4094107701) (lf 66526963769417) (lf 3408193)) (node (lf 119307280507017) (lf 4094107697) (lf 53332555800657) (lf 3391859)) (node (lf 123705863905425) (lf 15638012041) (lf 1941675) (lf 10469269532)) (node (lf 783720904639398026) (lf 123709085524113) (lf 7315628093) (lf 11677769774))))) (node (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 8855378520966094717072) (lf 3129438)) (node (node (lf 114910844559501) (lf 933978) (lf 114910844559501) (lf 114910844559501)) (lf 12148170901) (lf 103972048106303450790821912) (lf 3547567)) (node (lf 7969822186296669536392) (lf 175925887434784) (lf 12986944728738600452128) (lf 3252619)) (node (lf 417827) (lf 12175202411205714526218) (lf 1663147) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 13825065018) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417126) (lf 1744981) (lf 3490073)) (node (node (lf 5570453523) (lf 15435972710) (lf 5570453523) (lf 5570453523)) (lf 828762948696850582) (lf 136903761928345) (lf 3342675)) (node (lf 85232590831888008332066826) (lf 1679561) (lf 827491) (lf 3383707)) (node (lf 1876149) (lf 15906513101) (lf 1657386792527921200) (lf 475166))) (node (node (node (lf 221195) (lf 15033983072) (lf 221195) (lf 221195)) (lf 7583703081) (lf 48934106587159) (lf 3211559)) (node (lf 17044108140551) (lf 94300641405253634983526424) (lf 53332555816989) (lf 3408225)) (node (lf 2214846491) (lf 118211393167559) (lf 127558852821190) (lf 9664413712)) (node (lf 8486322021408760414342) (lf 13893189830) (lf 1666395090623021106) (lf 12215148598))) (node (node (node (lf 2080514059) (lf 126457662455886) (lf 2080514059) (lf 2080514059)) (lf 63225878470707) (lf 53332287348821) (lf 3473719)) (node (lf 118209782145171) (lf 1548349) (lf 53332690034767) (lf 3342697)) (node (lf 2214830097) (lf 5973352521) (lf 132506789404841) (lf 113259898847256)) (node (lf 15637749897) (lf 114912858316945) (lf 1693419988130267224) (lf 933923)))) (node (node (node (node (lf 1204363) (lf 113261912113206) (lf 1204363) (lf 1204363)) (lf 7315234829) (lf 63228026200147) (lf 3227907)) (node (node (lf 936845489248239752) (lf 126458870415456) (lf 936845489248239752) (lf 936845489248239752)) (lf 16443187381) (lf 123709622509769) (lf 3293509)) (node (lf 32437673631771) (lf 614467) (lf 123709890896033) (lf 3449251)) (node (lf 1466531) (lf 1679437) (lf 7584194605) (lf 10469720092))) (node (node (node (lf 13355901063) (lf 827450) (lf 13355901063) (lf 13355901063)) (lf 11812593834) (lf 7852466261) (lf 3522845)) (node (node (lf 14161207443) (lf 16643981426) (lf 14161207443) (lf 14161207443)) (lf 100617260679318) (lf 9150593986187708924056) (lf 3490135)) (node (lf 1286173) (lf 1876173) (lf 1876195) (lf 3506559)) (node (lf 56628540203047) (lf 1695823) (lf 132506789224625) (lf 14362001438))) (node (node (node (lf 5033385995) (lf 15436636262) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 12617996333166656798742) (lf 3309867)) (node (lf 30238650327059) (lf 136901614297257) (lf 6510321749) (lf 3539297)) (node (lf 1318945) (lf 118210990497927) (lf 1908841) (lf 131951059927056)) (node (lf 3288670217) (lf 53331750412361) (lf 66528306159669) (lf 13825064995))) (node (node (node (lf 5301985297) (lf 14362034262) (lf 5301985297) (lf 5301985297)) (lf 100617462112403) (lf 53332287348761) (lf 3359035)) (node (lf 1253401) (lf 499771) (lf 6510338079) (lf 3375473)) (node (lf 53328528744465) (lf 14564270279) (lf 136905372803241) (lf 10201374744)) (node (lf 32438747488267) (lf 132506252353743) (lf 136905574121688) (lf 11677417518)))) (node (node (node (node (lf 1597587) (lf 12214640694) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 63228026183699) (lf 3350935)) (node (node (lf 1204243) (lf 15436914790) (lf 1204243) (lf 1204243)) (lf 31339772796967) (lf 119311441666201) (lf 3342663)) (node (lf 50031738724379) (lf 1663171) (lf 123709823778976) (lf 3219847)) (node (lf 1384611) (lf 6241787981) (lf 132507057627309) (lf 126454307012636))) (node (node (node (lf 110510650499207) (lf 933946) (lf 110510650499207) (lf 110510650499207)) (lf 3288719405) (lf 16443416787) (lf 3490079)) (node (lf 86321931657363) (lf 3825655833) (lf 12765570287955625001034) (lf 3359067)) (node (lf 121506572181645) (lf 47834058006599) (lf 1892455) (lf 9663922192)) (node (lf 127005338443943) (lf 5302214727) (lf 132506990543024) (lf 1875998))) (node (node (node (lf 13624369291) (lf 1597554) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 119311441649815) (lf 3522863)) (node (lf 47830836371463) (lf 833265998702641304) (lf 6510321693) (lf 3309923)) (node (lf 53328528793629) (lf 127008023044231) (lf 66527500755017) (lf 10200793112)) (node (lf 12416524455) (lf 62127843434513) (lf 8121131061) (lf 1335386))) (node (node (node (lf 3154370567) (lf 131955757547606) (lf 3154370567) (lf 3154370567)) (lf 4094074931) (lf 66526963769429) (lf 3522875)) (node (lf 84122774184073) (lf 499757) (lf 6376054815) (lf 3482023)) (node (lf 88521223381137) (lf 15638077641) (lf 1941731) (lf 10201481240)) (node (lf 11745468587) (lf 123709085556881) (lf 136904768684216) (lf 117659421818926)))) (node (node (node (node (lf 188423) (lf 12214747190) (lf 188423) (lf 188423)) (lf 1433647) (lf 118211795902611) (lf 3547567)) (node (node (lf 3422740499) (lf 1876082) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828630) (lf 136903762026649) (lf 3457359)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 13060754226330580041762) (lf 3441021)) (node (lf 1482921) (lf 14832738507) (lf 62129722695729) (lf 286750))) (node (node (node (lf 110511187435657) (lf 14362894422) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688721) (lf 16443482325) (lf 3195173)) (node (lf 954862087250813074) (lf 8120639541) (lf 1810525) (lf 3539291)) (node (lf 8117414157133615939724) (lf 47834057990151) (lf 1612345848116297766) (lf 9664151568)) (node (lf 127005875364007) (lf 114363102478534) (lf 63228563054643) (lf 16643981342))) (node (node (node (lf 95118293082253) (lf 13825163342) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 118761685926038) (lf 3309875)) (node (lf 118207768879251) (lf 1414163272303001642) (lf 123709890928797) (lf 3457383)) (node (lf 2214846481) (lf 1646665) (lf 108807456308923179341512744) (lf 100065759117336)) (node (lf 11879653513) (lf 101553310987325458780586000) (lf 2039929) (lf 15435874339))) (node (node (node (lf 9961593105863934033926) (lf 827482) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 7852204085) (lf 53332287234073) (lf 3440961)) (node (lf 119307280490633) (lf 4094107681) (lf 53332555800609) (lf 3424627)) (node (lf 88521156264080) (lf 8560262142083443769480) (lf 15906463915) (lf 10940022812)) (node (lf 1417261) (lf 132505178546321) (lf 208914994790492) (lf 15369355310))))) (node (node (node (node (node (lf 1204359) (lf 12214288438) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 1728595) (lf 3162371)) (node (node (lf 114910844690577) (lf 16643981402) (lf 114910844690577) (lf 114910844690577)) (lf 16443154611) (lf 123709622509781) (lf 3178821)) (node (lf 7969822190145161576584) (lf 175925887369248) (lf 12986944728738332016672) (lf 3375481)) (node (lf 811043) (lf 12175256454401242972170) (lf 129757540335786) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 14362001466) (lf 4765048839) (lf 4765048839)) (lf 96768768688294) (lf 5973385299) (lf 3522841)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 101167352135846) (lf 9150593986187843240136) (lf 3359063)) (node (lf 10470252690) (lf 1745097) (lf 860261) (lf 3408255)) (node (lf 1026919682631073954) (lf 14027432077) (lf 1657386792527724592) (lf 548894))) (node (node (node (lf 352267) (lf 1876035) (lf 352267) (lf 352267)) (lf 7583703057) (lf 47834326425623) (lf 3309863)) (node (lf 30238650343447) (lf 101717107974297) (lf 6241869909) (lf 3440993)) (node (lf 2214846487) (lf 127007486189767) (lf 127558852821158) (lf 123154966773776)) (node (lf 3288670247) (lf 1712209) (lf 2007157) (lf 475171))) (node (node (node (lf 2080514055) (lf 131955220676686) (lf 2080514055) (lf 2080514055)) (lf 63225878437907) (lf 66526426882133) (lf 3506487)) (node (lf 118209782145159) (lf 4094124085) (lf 6510338139) (lf 3244397)) (node (lf 53328528777233) (lf 7047094345) (lf 136904835915977) (lf 117657945423896)) (node (lf 8560118009301034123400) (lf 123709085573321) (lf 1693419988130267192) (lf 1335410)))) (node (node (node (node (lf 1335435) (lf 117659958689846) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 63228026216531) (lf 3260675)) (node (node (lf 936845490254913676) (lf 131956428636256) (lf 936845490254913676) (lf 936845490254913676)) (lf 16443220149) (lf 136904298930391) (lf 3342661)) (node (lf 50029859676187) (lf 680003) (lf 123709622460577) (lf 3473785)) (node (lf 1859747) (lf 5436448843) (lf 13429734148748914294828) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 1876026) (lf 13356032135) (lf 13356032135)) (lf 11812593830) (lf 7852499029) (lf 3359007)) (node (lf 12013756563) (lf 1515577) (lf 51133398278219) (lf 3539287)) (node (lf 85837127663781805736280084) (lf 1876181) (lf 1908965) (lf 3539327)) (node (lf 88858040197222780681601030) (lf 44535523139655) (lf 132506990739664) (lf 737310))) (node (node (node (lf 10403029131) (lf 16107044931) (lf 10403029131) (lf 10403029131)) (lf 97318524493969) (lf 12617996332616565440534) (lf 3326251)) (node (lf 47830836371475) (lf 136901614297241) (lf 53332555767837) (lf 3162467)) (node (lf 18144022470681) (lf 127008023109831) (lf 66528037642343) (lf 9664610320)) (node (lf 7046832169) (lf 62127843434569) (lf 7852679253) (lf 14362001443))) (node (node (node (lf 3154370571) (lf 123159664394326) (lf 3154370571) (lf 3154370571)) (lf 98968060313746) (lf 66526426882121) (lf 3391803)) (node (lf 48932092846103) (lf 4094124061) (lf 6376087639) (lf 3408241)) (node (lf 6509830169) (lf 15638012103) (lf 8855486620552901755048) (lf 15369175064)) (node (lf 10994466657705893576714) (lf 123709085573265) (lf 136905574121656) (lf 11677491246)))) (node (node (node (node (lf 873787397950750854) (lf 15369420854) (lf 873787397950750854) (lf 873787397950750854)) (lf 12684992653) (lf 102157552558725185994768402) (lf 3449251)) (node (node (lf 1812111379) (lf 16107044965) (lf 1812111379) (lf 1812111379)) (lf 31339772796951) (lf 136903762043033) (lf 3162443)) (node (lf 32437673615379) (lf 1728707) (lf 123709555343520) (lf 3375485)) (node (lf 1417379) (lf 7315529805) (lf 1080994217999302828) (lf 131951865233436))) (node (node (node (lf 92919001325703) (lf 16643981370) (lf 92919001325703) (lf 92919001325703)) (lf 3288719401) (lf 14295916693) (lf 3522847)) (node (lf 99516339626131) (lf 8120639543) (lf 12765570287955625000986) (lf 3391835)) (node (lf 6936696433977169445004) (lf 56630151028807) (lf 57731273482311) (lf 10939924496)) (node (lf 100616656707719) (lf 12322848423588720623686) (lf 132506722107568) (lf 15435874334))) (node (node (node (lf 13624500363) (lf 16643981379) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 118211661586583) (lf 3211569)) (node (lf 47832447049751) (lf 1116994424494424216) (lf 6241820701) (lf 3342691)) (node (lf 18144022437905) (lf 7896134315035445444742) (lf 66527500754985) (lf 10200834072)) (node (lf 11342766217) (lf 62128917192781) (lf 112434528969722038816768052) (lf 15033172003))) (node (node (node (lf 5301854215) (lf 14362230870) (lf 5301854215) (lf 5301854215)) (lf 3557187605) (lf 53332287332377) (lf 3350935)) (node (lf 119307280507029) (lf 499741) (lf 6375989279) (lf 3539313)) (node (lf 123705863938201) (lf 14027399305) (lf 15906660523) (lf 136349643374616)) (node (lf 11611234443) (lf 132505178579089) (lf 7852630109) (lf 11677679662)))) (node (node (node (node (lf 319495) (lf 136351656640566) (lf 319495) (lf 319495)) (lf 26941189349415) (lf 117661972979906) (lf 3383707)) (node (node (lf 5570224147) (lf 16643981413) (lf 5570224147) (lf 5570224147)) (lf 1396146674501730326) (lf 136904298930377) (lf 3490127)) (node (lf 50031738740763) (lf 1646787) (lf 13060808269526108487714) (lf 3473789)) (node (lf 1876137) (lf 15906480331) (lf 62129722499121) (lf 1335326))) (node (node (node (lf 900812294115631238) (lf 737347) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288702993) (lf 14832803989) (lf 3227941)) (node (lf 954862087519248530) (lf 3825541145) (lf 53332555817045) (lf 3244381)) (node (lf 8117414155484147122316) (lf 98530627489893313900199942) (lf 1612345848116068390) (lf 13087408144)) (node (lf 127005875298439) (lf 114363102478534) (lf 1666395641519816786) (lf 11677319203))) (node (node (node (lf 112710479126669) (lf 123159127523406) (lf 112710479126669) (lf 112710479126669)) (lf 32439284441139) (lf 118761685827734) (lf 3359031)) (node (lf 100615582834823) (lf 1414163272303001626) (lf 123709890863261) (lf 3178857)) (node (lf 53328528793617) (lf 5436416071) (lf 108807751456828358694338600) (lf 10201022488)) (node (lf 15637815465) (lf 101553901283135817486237712) (lf 66528306077753) (lf 15436374118))) (node (node (node (lf 1187857) (lf 1876058) (lf 1187857) (lf 1187857)) (lf 4094074901) (lf 66526963769369) (lf 3473729)) (node (lf 6789122479188201341064) (lf 4094042145) (lf 53332555735073) (lf 3539315)) (node (lf 123156108083344) (lf 1663051) (lf 1859787) (lf 95667980976156)) (node (lf 3288703019) (lf 132506252353681) (lf 208914994790460) (lf 126455514972206))))) (node (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 50033618231379) (lf 3187075)) (node (node (lf 792721505079361672) (lf 15033213024) (lf 792721505079361672) (lf 792721505079361672)) (lf 12685090997) (lf 136903762043093) (lf 3195205)) (node (lf 7969822190145161560200) (lf 175925618933792) (lf 123709890961617) (lf 3408249)) (node (lf 1368227) (lf 13893214411) (lf 1941613) (lf 113260167282716))) (node (node (node (lf 11208302727) (lf 737338) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 6241820755) (lf 3162395)) (node (node (lf 10403111059) (lf 16107061360) (lf 10403111059) (lf 10403111059)) (lf 101167352135830) (lf 8265118743802991411352) (lf 3408215)) (node (lf 10470252682) (lf 1876169) (lf 893029) (lf 3441023)) (node (lf 1368103) (lf 15906611405) (lf 1657386792259289136) (lf 1597470))) (node (node (node (lf 614411) (lf 1597541) (lf 614411) (lf 614411)) (lf 91882494582086001678942224) (lf 12617996333166656897094) (lf 3162411)) (node (lf 47830836387863) (lf 136901614297269) (lf 6241869901) (lf 3490145)) (node (lf 2080595991) (lf 113812943986823) (lf 127558852591782) (lf 15369109520)) (node (lf 3825541159) (lf 53331750412365) (lf 8121131123) (lf 1335354))) (node (node (node (lf 3154370577) (lf 13825359950) (lf 3154370577) (lf 3154370577)) (lf 92484965266054652776169490) (lf 53332287348809) (lf 3522871)) (node (lf 819738705199775878) (lf 4094124077) (lf 6510338135) (lf 3309933)) (node (lf 6509830173) (lf 7047159881) (lf 136904835915945) (lf 10201284632)) (node (lf 1400875) (lf 132505178595529) (lf 1693419988130136120) (lf 16643981347)))) (node (node (node (node (lf 1597579) (lf 12214550582) (lf 1597579) (lf 1597579)) (lf 12685025453) (lf 50033618214931) (lf 3293443)) (node (node (lf 936845490254913672) (lf 15033319520) (lf 936845490254913672) (lf 936845490254913672)) (lf 16443154581) (lf 123709622509721) (lf 3162439)) (node (lf 32437539397651) (lf 811075) (lf 123709823844560) (lf 3539321)) (node (lf 368681) (lf 6241755211) (lf 16175177933) (lf 10469810204))) (node (node (node (lf 891803995751907463) (lf 15435874362) (lf 891803995751907463) (lf 891803995751907463)) (lf 11745444006) (lf 14564368595) (lf 3408159)) (node (lf 14161240211) (lf 3825655861) (lf 51133398278171) (lf 3211609)) (node (lf 85837127663781805736280076) (lf 1026937276964864194) (lf 1941733) (lf 83572547584016)) (node (lf 88859811084653856798556166) (lf 5436465227) (lf 132506990739632) (lf 15033171998))) (node (node (node (lf 13624254603) (lf 16107724912) (lf 13624254603) (lf 13624254603)) (lf 132503030849705) (lf 119311441748167) (lf 3440943)) (node (lf 47832446984211) (lf 136901614280857) (lf 6510321741) (lf 3228003)) (node (lf 18144022470673) (lf 118211393151111) (lf 62129454243913) (lf 136349106503696)) (node (lf 7046897705) (lf 62128917192783) (lf 7852679221) (lf 14362632278))) (node (node (node (lf 5301854219) (lf 14362124374) (lf 5301854219) (lf 5301854219)) (lf 1482805) (lf 48934106505241) (lf 3440955)) (node (lf 84628054252200188107210772) (lf 499765) (lf 6376087631) (lf 3441009)) (node (lf 6509830161) (lf 13490512009) (lf 9150634525732254580904) (lf 126454038577176)) (node (lf 10994520700901422022666) (lf 132505178595473) (lf 136905573990584) (lf 13087653934)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 102158438002440724053245970) (lf 3482023)) (node (node (lf 3422724115) (lf 16108003440) (lf 3422724115) (lf 3422724115)) (lf 30239992635415) (lf 136904298930389) (lf 3195211)) (node (lf 50029859659795) (lf 1859779) (lf 1013430876934635680) (lf 3391869)) (node (lf 1482915) (lf 7315628109) (lf 1974385) (lf 10469916700))) (node (node (node (lf 110511187370119) (lf 13826023502) (lf 110511187370119) (lf 110511187370119)) (lf 3288719377) (lf 14832836821) (lf 3293473)) (node (lf 99516339658901) (lf 66524279136281) (lf 12765570287955624935450) (lf 3440987)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 57731273482279) (lf 95667175669776)) (node (lf 127005875314855) (lf 114912858300615) (lf 1085497268139327664) (lf 16107044894))) (node (node (node (lf 909820593553113227) (lf 16644595832) (lf 909820593553113227) (lf 909820593553113227)) (lf 1080961229026328744) (lf 118761685926086) (lf 3162419)) (node (lf 47832446984199) (lf 33539064487963) (lf 6241755165) (lf 3359079)) (node (lf 2214846489) (lf 8486430125394151096454) (lf 66528037642313) (lf 10939990040)) (node (lf 15637749927) (lf 62128917192777) (lf 136905641074869) (lf 15033720928))) (node (node (node (lf 5301985287) (lf 136353804124246) (lf 5301985287) (lf 5301985287)) (lf 7852171315) (lf 66526426865689) (lf 3375425)) (node (lf 101715631349911) (lf 12685050028) (lf 1843297) (lf 3359091)) (node (lf 123705863938193) (lf 15638143177) (lf 1941707) (lf 10469228572)) (node (lf 11745452171) (lf 132506252353737) (lf 7852499005) (lf 123156980039726)))) (node (node (node (node (lf 581639) (lf 548922) (lf 581639) (lf 581639)) (lf 3288719403) (lf 116562394103954) (lf 3162383)) (node (node (lf 3422773267) (lf 16644874360) (lf 3422773267) (lf 3422773267)) (lf 1396146124410372118) (lf 123709622395033) (lf 3244369)) (node (lf 50031738707987) (lf 1679555) (lf 1035953273856082082) (lf 3539325)) (node (lf 1482925) (lf 13758980237) (lf 62129454063665) (lf 11677319198))) (node (node (node (lf 900812294652502150) (lf 1597530) (lf 900812294652502150) (lf 900812294652502150)) (lf 7583703085) (lf 16443416725) (lf 3309861)) (node (lf 1237015) (lf 8120639529) (lf 53332555817037) (lf 3318163)) (node (lf 8117414157133615890572) (lf 98531217785703672605851654) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 6715398561535624495238) (lf 13960339658) (lf 1666395641519816754) (lf 11678277678))) (node (node (node (lf 918828891648401546) (lf 13825253454) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878454323) (lf 118211594469526) (lf 3408183)) (node (lf 118207768879239) (lf 1414163272302936090) (lf 123160135106764) (lf 3211625)) (node (lf 6509830175) (lf 5973286983) (lf 136905372803303) (lf 10201096216)) (node (lf 12416524425) (lf 123709085573325) (lf 66528305946681) (lf 16107044899))) (node (node (node (lf 114908697043081) (lf 15435874394) (lf 114908697043081) (lf 114908697043081)) (lf 12416622771) (lf 66526426767385) (lf 3506497)) (node (lf 7969714099905612644488) (lf 3825606689) (lf 12986944728738600517712) (lf 3309941)) (node (lf 319523) (lf 50033081294923) (lf 1859755) (lf 100066027552796)) (node (lf 4094009387) (lf 8855446076609906966728) (lf 208914994659388) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22b612282390e6d 0x21a427183cf0769 0x138e4548891110a 0x22be1e784e90769) (w 0x22c6184830f0a71 0x14ee0bf81850a75 0x169a459c371065d 0x1c8c31648b5915a)) (q (w 0x52445bc6770c5b 0x193e385864e9173 0x22ee445854d1121 0x19da45ec47d0edd) (w 0x11f43b848bf8e46 0x522460c8a9111a 0x13940af88c3823a 0x231644287bb106a))) (q (q (w 0x1a02463c3e3077d 0x232618386818c36 0x22f645288bd1115 0x19ec465c70b0e11) (w 0x233608e88288cf7 0x1b12467c493065d 0x15342f146c58e16 0x21fc08e882e91a3)) (q (w 0x235631686c091a7 0x235e30e87210c05 0x1c8246cc7230d81 0x180c36088db8e46) (w 0x19aa46fc50511bb 0x1afc31f466b8e46 0x238618d81910d16 0x1c12471c6170db5)))) (q (q (q (w 0x239630188db91b6 0xcc41e148e791a2 0x23ae0eb857091d3 0xf04476c3991165) (w 0x23c61cc83c091df 0x1c84479c7230dd5 0x23de30185a711eb 0x23e61f183e9065d)) (q (w 0x88a47dc61b0c69 0x8e418348fd8356 0x2406395860291ff 0x240e301861b0e59) (w 0xba43ca46358c6a 0x241e19883c0920b 0x242618182e90f15 0xf0a485c0df08b9))) (q (q (w 0x153445a48ef91de 0x139427587ac916b 0x21e427887ae921b 0x56c3a2490d921a) (w 0x17842d3490f82be 0x1bac18385051223 0x195a489c6770d82 0x64413486390e22)) (q (w 0x245615a82988caf 0x245e1b685410add 0x16ba48cc2eb0601 0x117248dc5b50746) (w 0x1b5a48ec36906e2 0xf8419746d791e6 0x8aa479c36906ae 0x19da48fc1f30496))))) (q (q (q (q (w 0xfac2d649218cd6 0x249638186889247 0x136626c831b0d7a 0x17ca35ec1bb0a89) (w 0x1c643614927892a 0xfac28a49298e2e 0x20ec3e780149257 0x187630e8714925b)) (q (w 0x1b1a497c2c901f9 0x24c633f86c78d92 0x145234dc6f30d35 0x1b2434e46f387ee) (w 0x24ce30a86608d3b 0x19e249ac8d50a05 0xc1449bc7170e32 0x24ee27687ac9273))) (q (q (w 0x1b04359c7230d65 0x24fe30c8670927b 0x18bc336c7190cd9 0x24fe49f86b89283) (w 0x1f4e41f87d30029 0x524a1c6b30e29 0x523ebc7d71086 0xee23e3c8210f8e)) (q (w 0x1c9c3014945869a 0x240e48186668e4f 0x1942467c489119d 0x2c09246518c2e) (w 0xf7c1974125824e 0x1976391865c824f 0x19da4a3c67b0bcd 0x252e14e89498cba)))) (q (q (q (w 0x18c44a6c70b0d51 0x254639186a4929f 0x52318c9330c61 0x194a3e1c8090f86) (w 0x6ec15546538c36 0x255638c871692a7 0x17ba30cc6190c65 0x22fc3524633892a)) (q (w 0x204415a88908d4b 0x19a4389863a92af 0xb3415346698322 0x21c43e781a492b3) (w 0x256e342831a8f9f 0x184e0c886130c81 0xaaa320c9310609 0x117a4aec1870316))) (q (q (w 0x197a4afc311062a 0x6ec11649618cda 0x259638c86b492c7 0xd341e046a78d4e) (w 0x25a61a183c092cf 0xd62327c64f0cc1 0x24ec3d543598622 0x13cc278886a8cc3)) (q (w 0x6ec11746618cc2 0xc1445f87209277 0x25ae17a88bf8c06 0x25b63cb82e91065) (w 0x15224b7c2f50ef9 0x22124b8c311062e 0x14f24b9c7bb09e2 0x19a416149758a9a)))))) (q (q (q (q (q (w 0x1fbc00a42c3913a 0x257400a46698f7e 0x106c22d47bf92be 0x7024bbc48912bb) (w 0xdcc2b741c1830e 0x9b24bcc5b30b5e 0x42c3c9497b850a 0x1caa4bec82f0f6a)) (q (w 0x14c42f6472b8d92 0xddc2da497f8a5a 0x185c378498186e2 0x1e3426488789307) (w 0x14bc1d18594930b 0x261e11b83068b2b 0x1bea4c4c2310459 0x19be33786fb8e16))) (q (q (w 0x19dc4c5c7230ded 0x263e1a783c0931b 0x26462ff89370605 0x197e37c87190cbd) (w 0xdea30ec61d0ded 0x185438d46f783c2 0x1c1a30ac7090bfe 0x248416e470792aa)) (q (w 0x1c4430247098606 0x64400086391327 0x265e2e387ba932b 0xa8a37cc7190df1) (w 0x1814000499984b6 0xda41ac46058c0e 0x266e4aa86ec8c0f 0x17024cec02b0781)))) (q (q (q (w 0x2686131899f8b8e 0x181e1e18607077d 0x268e15982b50ee9 0x19ca4d2c3e7065d) (w 0x171c2ff461b8c36 0x634295851e8ce7 0x269e33587148a3f 0xf0a4d4c6170cc5)) (q (w 0x185c33e49ab8712 0x258414c46178de2 0x258615a88568de3 0x1b6a0e8c1d10455) (w 0x98c16e46db9352 0x26b630d82da9353 0x1a824d7c5870b59 0x1c4434a46a18e22))) (q (q (w 0x26c61f5850e8d2b 0x26ce3ff82370e95 0x26ca4dac21b0472 0x96c15349b3915a) (w 0x26e61a283c0936f 0x116c1a18485065d 0xd0c22e49bb88be 0x1c2c36c49bd8916)) (q (w 0x1c2e1a683c28db3 0x116c4dfc437065d 0x9624e0c3a1123a 0x7742b749c3833e) (w 0xcba2b7c5ad0b66 0x117a4e2c4850916 0x193c11149c7869e 0x1274197464f853a))))) (q (q (q (q (w 0x272e218832e9393 0x17ac2f9828b0bb1 0x14f436d829c939b 0x273e2a585f28db7) (w 0x17ac2f781e10ad9 0x169c36b853c93a3 0x274e0fb822e8daf 0x14544eac36b0781)) (q (w 0x49e1f2812693af 0x7024ecc3eb0771 0x276e15582a703a6 0x1d5e3b087570029) (w 0xc6c00089930d09 0x97413089948d0b 0x116c218851084bb 0x64e0c980149327))) (q (q (w 0x27324eec3f7065d 0x14424efc5eb0a62 0x14424f0c5150742 0x14024f1c51306e2) (w 0xf6428246418c82 0x242e467890a93cb 0x279e27980c70291 0x18ba4f4c26b054d)) (q (w 0x236c2f349eb8e32 0x27b62e388db8c06 0x1c924f7c8dd0a01 0x180c25989f192ca) (w 0x1a124f9c4e50982 0x116a4fac37f0702 0xbd418149f7891a 0x251e4a3830293f3)))) (q (q (q (w 0x143c28881770805 0x16d24fdc329064a 0x27ac35a49fd8abe 0x47425b88c30d6b) (w 0xc6c492869e93d7 0x101c34243db87b6 0x12641974407881e 0x152c2da4925893e)) (q (w 0xc1c2f489ff8462 0x125c4e44a018582 0x27761f889dc9393 0x23b419783a30b09) (w 0x23542824a0386e2 0x2816085814891ab 0x12da503c34d08bd 0x7441174a098982))) (q (q (w 0x282e1be83be83a3 0xe0c30886750d31 0x240c14d4a0d8002 0x283e03487369207) (w 0xa6a508c6350291 0x1b142804a138c62 0x23540a446a98d52 0x23561e785a08d8b)) (q (w 0x141250ac1590f3d 0x1cac3554a178796 0x2866225872b8c06 0x180a31ac6351185) (w 0x134c4f747258e4a 0x1c5c38c87249437 0xaa250ec5fb0e2f 0x27ba50fc1b50592))))))) (q (q (q (q (q (q (w 0x1a3418d4a218982 0x286606a8a188d1b 0xefa511c9370c01 0x236427f4a2587d6) (w 0x1b2435548d98e42 0x289e0bc85148d57 0x28a639b80690f3d 0x186c3964a2b82f2)) (q (w 0x28be30182e1145b 0xf02333c6830ccd 0xac22d4a3187d6 0xff45144a3388ae) (w 0x28de17682dc946b 0xf0a51cc3bf0fe1 0xd5c22b4a3b8056 0xac1544a3d9466))) (q (q (w 0xb2c2f94a3f805a 0x290e1e785a49483 0x143a522c48d13a1 0xa40e04a47891a) (w 0x522524c2a5054e 0x23d43014a4b81aa 0x29360bc875891eb 0xa9a527c54d0a71)) (q (w 0x74c2f94a518156 0x1e7a529c5670a8a 0x6dc2a24a5582be 0x1a26344831a94af) (w 0x266e2d0899b0bf5 0x150c2a2802d06a9 0x296e1a8854894b3 0x23ae2a188eb0a91)))) (q (q (q (w 0xefa52ec55f0bd5 0xf145054a5f8712 0x298e1c383be94c3 0x57c2814a65824e) (w 0x180c39087230d82 0x299419747218982 0x299e0eb856c8e47 0x3741534a698be6)) (q (w 0x17142ff4a6b859a 0x29be0bb873694db 0x29c628783f31451 0x1d621dec3310779) (w 0x1184250844b018e 0x29d608e84b694e7 0xf141e98a6f0a2d 0x117c07084aa94df))) (q (q (w 0x1a2c18d44ab88ae 0xb040b083028d17 0x1ca6394860294ef 0x29e61c383e1077d) (w 0xcba53dc48d1479 0x23643014a7d94f2 0x29fe51487f091b3 0x180a35cc6c90d71)) (q (w 0x239c3ff4a2d945a 0x28b416e4a818ffa 0x2a0e1fe8a0e945b 0x12d246ec8dd0a05) (w 0x14524f8c60313e2 0x22ba542c513086e 0xd3422b48af8672 0x269e4d385fe950f))))) (q (q (q (q (w 0x22d2544c55f0b59 0x147a45ac3c507da 0x62c136451f862e 0x6fe0c381be84db) (w 0xd522ecc5310bb1 0xc5420f43558622 0x7e60c481f8883f 0x108220ec3150839)) (q (w 0x61c0e14421862a 0x245e29689168387 0x23b21abc31106ad 0x14b42b648ed8626) (w 0x15c629685708adb 0x7b24bdc18b12f5 0x14942ad41ed8302 0xd0618483408ab7))) (q (q (w 0xe0a1c2c30b0709 0x6040f743838616 0x1576292855c83df 0x9a22eac5290ba9) (w 0x60c13342698306 0x6b60bf81ac84cf 0x10622c6c5270b19 0xc3420a4419861a)) (q (w 0x105e1868416882b 0xcfa0d7c17f035d 0xc2419e433f8612 0x146e0c2851a867b) (w 0x25da28ec1850a39 0x13c4461497781b6 0x287e06e8a1e9187 0x23ca504c4e51411)))) (q (q (q (w 0x60c32b48f38622 0xb0e3f382c28caf 0x27ea4e0c95f1381 0xc2c50649fb89b6) (w 0x26ee4af89ba941b 0x28824fac30b13e9 0xc342034a8b89ca 0x1b1627586c4880f)) (q (w 0x230a539c4f314e5 0x183c0004a8d82aa 0x184630880008c1f 0x2304c6090001) (w 0x1834000460b8c16 0x183631c81908003 0x64231cc63b0321 0x18fc0c8463b8c7a))) (q (q (w 0xc6e343831a8323 0x18a2301c72d0c05 0x1b2431146298e32 0x189634186248c47) (w 0x1b32315c6830c55 0x1c44347463d8e22 0x187e388861e8c7f 0x191a313c7110c4d)) (q (w 0x1c4c34b46478e22 0x182638986088d07 0xc6a31cc7130c71 0x1c0c367431b8e26) (w 0x182e381860a8d0f 0x1a2231dc7030c75 0x1ba436846898e06 0x637480008d1f)))))) (q (q (q (q (q (w 0x183a31bc6bf0c6d 0x1afc345460f8d7e 0x193633a864c8d17 0x52308c6750c21) (w 0x65c00a4187830e 0x6360c68014832f 0x520c4c1890029 0x65400a418b8316)) (q (w 0x19d63ce8014832b 0x5234bc7dd0029 0x1f8400a46bf8fca 0x1b363bd80148d93) (w 0x52367c7e90029 0x1c0d240158e6a 0x3600681a4800f 0x692008c0110349))) (q (q (w 0xc3c28d41a58f92 0x1476187851c8a37 0x147228dc5230a35 0x75c48b451d8a46) (w 0x63618b818c8da3 0x19d20d2c8490349 0x212c34b46758f4e 0x1afe42986be8d2f)) (q (w 0x1b32364c84f0d91 0x215c36746cd8f0a 0x5639e80148d9f 0x27aa374c4f31495) (w 0x13cc50c470389e2 0x11b4232868a8e23 0x12e40a3844c8e27 0x1c943938965129a)))) (q (q (q (w 0x1cb60898a368e33 0x179239ac4f10f3d 0x1c142d185fd05f2 0x1c9446b898312aa) (w 0x9c0e0477b8e52 0x34003818a8f3b 0x1e7c08e89e68f93 0x1f760a581750eb2)) (q (w 0x1f8617589b30609 0xc0a3f2c7350fe9 0x44c3be47e985d2 0x212625d84dd096a) (w 0x1c9248bc2c113f1 0xd8c47049eb92ca 0x28de16083069433 0x154e2a9855511c1))) (q (q (w 0x155600280ab13b5 0xc12525c8d70ced 0x1cac2244a8f8d02 0x2a4e06686109523) (w 0xc1254ac2f30c25 0x12da54bc8ad12de 0x132408986011286 0xccc3424a9985da)) (q (w 0x8c41824a9b8676 0x2a7e1cd83be953b 0x283a511ca230609 0xaa2507c77d02ee) (w 0x184436a4aa1837a 0xfcc0bb85129547 0x292c1834aa589ba 0x2aa633b8304954f))))) (q (q (q (q (w 0x17a2555c1c90cad 0x8c42a583070cf6 0x19a2556c5b30b5a 0x19a60068011000e) (w 0x29fe1f983df14fd 0x16cc35d8231151d 0x4743cf4a8f8b0e 0x161c1188a22955f)) (q (w 0x288e2af85ad0b6a 0x12d2558c41313e9 0x1c5c2ff4ab39286 0x292e5258302956b) (w 0x17fa55bc5870b65 0x2ace17681131566 0x12d255cc2b70bc9 0x2aee2ff872d0b72))) (q (q (w 0x1c9438a866d12ca 0x2af608982ed11ae 0x1df44008abf8fd6 0x2b0e2dc85fe9583) (w 0x1fd426d84bb1581 0x1cd43f787fb065e 0x1a9418347358fea 0x11c416080c70892)) (q (w 0x5d445687590f3e 0x17fa352c14b02ee 0x171c26482f51272 0x1a0448b87589273) (w 0x17fc456871f02f2 0x171c26482f51272 0x32422449178296 0x2b1616089ec9583)))) (q (q (q (w 0x2a463cf80c71521 0x132417a86150bcd 0x1a2c37046158b8e 0x2a462308a908dc3) (w 0x1b9a563c0cd13e9 0x824564c58d0d16 0x18e436f855a9597 0x2a8e551851a8dbf)) (q (w 0x1df2566c15513cd 0x5dc5144acf922e 0xb0430a877d1453 0x1856515875908e2) (w 0x1e7c508810d141d 0x116c05f87f10296 0x18563f886150fe6 0x1ffc20686a5159d))) (q (q (w 0x1ff447a88b48d4b 0x1ffc35287f3150e 0x143c28886151362 0x1ffc4fd8ace8c2b) (w 0x14443cf87f11506 0xcbc39a88030a1e 0x1a9640087ef0ff6 0x19406083911419)) (q (w 0x230c25c85fd00c6 0x1d6431686b312aa 0xc140ba86770cf2 0x245c08e82eb0efa) (w 0x52c3de87eb0b8e 0x1cdc1d585110f3e 0x1ffc28783ed115a 0x185420286a51362)))))))) (q (q (q (q (q (q (q (w 0x1fd439a88011006 0x1a962648ab28c2b 0x22d62c5858911c1 0x11844018ac51001) (w 0xcbc30a84990eb2 0x17f230ac7ef0ff6 0x1f9430a48f592aa 0x17bc15689f88c2b)) (q (w 0x1844349833e941f 0x2a0e202845a9457 0x27ec3be84c9157d 0x1fec19784971002) (w 0x1df2559c6150fde 0x17142f747dd8fba 0x2aca55fc5ff055a 0x125c28787f1146a))) (q (q (w 0x1cd43f787fb065e 0xbac45f4a358c2a 0x2b3e0a588ad1567 0x2aee26481131575) (w 0xfb43f58acf0ffd 0xc1c30b85a6959f 0x28d44d88ace8c2f 0x125c39a850f0a22)) (q (w 0x18543f787fb065e 0x12d239ac7e50fea 0x1cd251ac10d0992 0x2c42aa4acf93c2) (w 0x22b451b87588aab 0x28de0bb814b02ea 0x245c301877d0d02 0x24e61188938922f)))) (q (q (q (w 0xe9c26e85b30efa 0x245c3ff83f10a1e 0x1fd439a8acf0296 0x1faa48bc8011006) (w 0x171c3f9840d0d4a 0x29fc39a4acf9002 0x1374567877c94ff 0x29fe39a8a7f0a26)) (q (w 0x2b162478ac50eb1 0x1184400880314fe 0x19a253fc9170fea 0xeb427f46698ff6) (w 0x259436384470966 0x1c9c3928901129a 0xd0600f8340875b 0x156a46cc3cf11b1))) (q (q (w 0x10341d6455b839e 0x2b3e1298668875b 0x15642d381c90bc9 0x17942a6851a95a3) (w 0x64413982790b7e 0x162434586d315a2 0x11cc2fd85ff0b16 0x232c4aa898308f2)) (q (w 0x1c9439488d90df6 0x13041e785c70e4e 0x1fe43f687bd1006 0x115c055841e91b3) (w 0x8242c64ad188ba 0x1b942e385fb0bfe 0x295428183c70d12 0x1c944aa87ed0ff2))))) (q (q (q (q (w 0x2956401847308f2 0x2952569c6e50b19 0x295648086c711b2 0x178c2fd854b135d) (w 0x255439388cb0b8e 0x1b1c27f83c50e4a 0x1ffc4018a551202 0x236640084c111b2)) (q (w 0x11721a0c3410769 0xe3c1da49af81c2 0x6c3084a558726 0x150a56ac3b5008e) (w 0x156c2f34ad78662 0x28c20a455b8bc6 0xe12051c5bf0b7a 0x22220ac3b5008e))) (q (q (w 0xbac2fe4ad9873e 0x2b76198845c95b7 0x1402371c6130dc5 0x23643fa49299252) (w 0x2b7e01c81e491b3 0x2b862a4836d0a89 0x5221a9c35308b9 0x19dc1834935926a)) (q (w 0x2b964ee851295c7 0x170425a82d70bfd 0x1c9437d896512aa 0x29fc4f184bb0e4e) (w 0x1034352877d1452 0x200c40085c70fea 0x1fac3f988d90fee 0x90c15f891885af)))) (q (q (q (w 0x2b9e2c385b69453 0x111a574c0d313e9 0x177c2ff4aeb8672 0x12cc08b8ae895db) (w 0x29da577c4b5089a 0x2a5a53bc77d12de 0x1cde39b877d02c6 0x1cde39b8a771499)) (q (w 0x22d415f82430601 0x18042ff85d30ba2 0x1cde51b87368ba3 0xf261e485890b41) (w 0x28de57284850a21 0x1cd2526c4611589 0xfde28783f707e2 0xfdc3ff87370a21))) (q (q (w 0xb5c3018681149a 0x200c40088d90fee 0xc941b48ad094ef 0x29fc24586f2952f) (w 0xc941a48ad094ff 0x8c42a58ae6958b 0x255418385e50bf6 0x1c9c39286811196)) (q (w 0x5d43ac82c10c06 0x245c191832509c2 0x29fc0a585090a16 0x171c46c87f705ae) (w 0x245e25d88031002 0x137430a8a970a29 0x255439b85ff12de 0x180c3928a4d0d02)))))) (q (q (q (q (q (w 0x29dc25d89170ffe 0xb5c40188010b8e 0x2a0a16bc8d90fee 0x10142e04615817e) (w 0x236628d85bc8e6f 0x17fc15685c50bd9 0x1b0c34089550606 0x288c1e285030d96)) (q (w 0x18ec32481ec8d87 0x1b0e2af86c28c93 0x157248bc2650b81 0xb40df46e18dc2) (w 0x9b24b7c5450a86 0x288e15582a904fe 0xab4526c4610bdd 0x23b253bc30313de))) (q (q (w 0x2b3c20048ed885e 0x29fe2d785ad03b2 0x2a5e20880cd0899 0xcba567c569065d) (w 0x13fa573c491090e 0x2962578c4cb08c6 0xcba579c54306d6 0x1b1257ac4a30936)) (q (w 0xa142f646c5818e 0x2be621d89cc95ef 0x22ca57dc55f14ba 0x2732459c4370742) (w 0x16b257ec3250ad2 0x15944e64aff8b1e 0x2c0e17583029603 0x2c1622e85410551)))) (q (q (q (w 0x1912583c2eb0609 0x22a0d6c1ad0c1e 0xdcc4e6406180c2 0x184434c4b09864a) (w 0x2a5c20a806f00ea 0x1bec2de4a978672 0x2b542264b0b8e4e 0x27d43ff833b079e)) (q (w 0x170c2e2809f14ba 0x1ef4299851b0b7a 0x1a2c369868d081a 0x2c363f687f906fe) (w 0x12d2587c54b0a79 0x1aac35c86fb161a 0x240439389f30d3a 0x10341d6846708c6))) (q (q (w 0x1fd4260880105ae 0x294c3344b0d8fee 0xca453f85730b22 0x29744e685f30bae) (w 0x1e7a334c7fb0abe 0x1ffc1e78a538e42 0x2c343f98ac50cd2 0x1fdc3fa82d70756)) (q (w 0x118c577879e8cd3 0x10341d6833908ce 0x1ae435587bd0ff2 0x29fe40087f51202) (w 0x10143ff8afd1479 0x47439084b5079e 0x1ae453f87f30f3e 0x1fac33487fd1202))))) (q (q (q (q (w 0xeac3fd87ef0982 0x19a63fb87f505ae 0xfda390c0390209 0x240435c87eb1092) (w 0x19a43fd8afd0e6a 0x1fd4400840d05ae 0xc94194873487ef 0x113404d8ad49093)) (q (w 0x1b4c36a868b0666 0xa5c1c081ac94ff 0xed404d81c50042 0x146c19c844d0a7a) (w 0x17d42de85c114fe 0x1df453785a70b42 0x1fe425d84c50992 0xf2420687bd0fda))) (q (q (w 0x6b600d844c8137 0x27843f58abd0fb9 0x26c30c8b010e6a 0x1aac39386d90df6) (w 0x235c37589010d3a 0x21243fd89cd0a96 0x19a416b83f70ffe 0x1e7a14bc8010fea)) (q (w 0x1ff419c844d028e 0x1bec04d84b5052e 0x1a7435586b90db2 0x235c48087270dd6) (w 0xfdc4e687ff0a96 0x19a442482d70ff6 0x26e3fa8801081a 0x29ec1ab8005083d)))) (q (q (q (w 0xdb442487ef0abe 0xf2625d8a70852f 0xfde1cc839b148d 0x2af43be8aa50fc1) (w 0x200446b86770fd6 0xeac14b89e10296 0x27341b687350792 0x1fcc4248ad10ff6)) (q (w 0x1fd433482d70136 0x15b40cd85d88137 0xf261be84b8852f 0x2a2a334c40b1561) (w 0x1fcc24a8759142a 0x118440082d7075a 0xeb63fa84c10136 0x1fda3dec14b0111))) (q (q (w 0x103457543ad875a 0x1f864ee8afe8fbb 0x10342508a910eb1 0xb5c1d6848d0fe6) (w 0x26e3fa88010136 0x1b0a16bc72b0fb9 0x37455043ad85d6 0x1fe602d80868fdb)) (q (w 0x147628e863d0c19 0x2aea3fec37d0779 0x1ff425947ff85da 0x1ff64a886b3088e) (w 0x28e250ac58f065d 0xd342a14a398136 0x1a4c18c833e94df 0x12c04c8611141a))))))) (q (q (q (q (q (q (w 0x111c25984b50046 0x2abc504404b8892 0x1ae43f58a3906fa 0x175c2f743199202) (w 0x91c31c86549473 0x29ee219832e94e3 0x1fdc18c83c514a5 0x256c34a83828633)) (q (w 0x1a562358ac08707 0x1fd23fbc2430c25 0xab42f843198632 0x111c011833e94a7) (w 0x103402540238892 0xc941a18ad08097 0x2a4618d869094ff 0x1ff23fbc23f0fed))) (q (q (w 0x9c432b47fd881a 0x2a861e289668caf 0x1bfe34586ff0ba9 0xee2557c39b137d) (w 0xe1c4634ab186da 0x25141ce85ac918f 0xefa55dc3e10abe 0xe1c1dc4abd873a)) (q (w 0x26961f089a49583 0x230a575c1d90b69 0xe6c4e54aef81aa 0x2544359804a9397) (w 0x99a025c5010d82 0x6f452d4aff8cb2 0x6f41a8854694b7 0xd461a883c09603)))) (q (q (q (w 0x26aa586c42f083d 0x2ac5434b11869a 0x281a589c34d08ba 0x23aa58ac0af014e) (w 0x178a58bc54306ee 0xb442f94b198e0a 0x167c1834b1b8ace 0x232c33b85050bd2)) (q (w 0x240439388d70d8e 0x2c7e2068448963b 0x17a2590c40d088d 0x171c54048e591ca) (w 0x2c962e389469647 0x171c1a68aad1501 0x118440184a90582 0x1cd41ce88010eb2))) (q (q (w 0x49c1df83c106d6 0x1fbc3fd83191092 0x29ca540c09b0fe2 0x2a0424687f30e56) (w 0x212409383c10662 0x1fec04d87f10632 0x52c0ba879f0fde 0x2124093850f0a26)) (q (w 0x1fec04d87f10632 0x49c4eb4a738fde 0x1fec04d87f11092 0x29cc26e87350fde) (w 0x1a9c22649d78632 0x1c0c3f54a818966 0xdf41a187f3018e 0x212409383bf0782))))) (q (q (q (q (w 0x1fbc3fd809b0fe2 0x1e7c3ac83190e6a 0x1fd44eb814b02ea 0xc6453984bb09ba) (w 0xcc43958b208e6b 0x15bc591472b8782 0x49c246834d1006 0x26c3f883191092)) (q (w 0x1e7e23087ef0ff6 0x28723f5ca9f09c1 0x171c1e0879f0b0e 0x49c246848b1006) (w 0x26c3f883191092 0x1fd426487ef0ff6 0x1fca3bec7350efa 0x49c230877d0e56))) (q (q (w 0x26c3f883191092 0x1cae3fa87ef0ff6 0x49c39587eb0a1d 0x1fc43f787fb1092) (w 0x200439a83190136 0xc6612d82a48137 0xb7a395c43b065d 0xe9c2d647358c36)) (q (w 0x2a7c197477d865e 0x1fae2af85428f3f 0x17623f7c3df1391 0xa342f647f18872) (w 0xe7e1cf805e851b 0x61a3fac1130969 0x11723fdc0290156 0x191c0f74849869e)))) (q (q (q (w 0x123c22e46478c1a 0xbd4269864093af 0x2ab6160881c94e7 0xb7c591c1e70455) (w 0x117421788ee964f 0x22d2594c9c7069e 0x202a595c5570ab2 0x1a41234b2d80f2)) (q (w 0x1842123c6390caa 0xc0a32ac1150232 0x17fa597c2bb05de 0x9ee177830304f6) (w 0x2cc611982350c19 0x2cce08b811b0c1d 0x2cd626e84db065d 0xae41814b378a1e))) (q (q (w 0x8d40c84b3985ca 0xba45544b3b8466 0x343e14aa991ae 0x2cf600388150022) (w 0x8aa59fc0691015 0x16a41154b4184a2 0x7440e1822e8b53 0x2d160238a0c9687)) (q (w 0x27225a3c02d045d 0x8b25a4c4970fc2 0x1a9c2234b4b84a2 0x205459e46a78972) (w 0x2d361f68512967b 0x29609d80a5027d 0x89a5a7c1d70385 0x5943bb4b518366)))))) (q (q (q (q (q (w 0x69c118822882cb 0x2d561a783ba96a7 0x274257ccaf90bd5 0x169214bc9cd052e) (w 0x1fec22e49cd8b0e 0x16ac1154b5788ae 0x252e4a583068b57 0x11725acc0a90315)) (q (w 0xd5a476c3c111da 0x2d6e22f845b06d6 0x8ba5aec1bb0551 0x1825afc189030e) (w 0x1545a14061833e 0x2d861e083bf069a 0x6fa4a5c2b31295 0x6fe2a1854903ae))) (q (q (w 0x117255ecabd0add 0x2d8e1a789c7085e 0x22345b2c3ef0e89 0xb725b3c239046e) (w 0xd342a446f18de2 0x74c13682a696d3 0x2dae51181c10336 0xcf25b6c2630b81)) (q (w 0x170219ec3091522 0x98c14c4a918df2 0x14b4537889296df 0x23b45034b718a56) (w 0x151a476c34d0e16 0xdb422e4a07869a 0x118456e4b7386ee 0x2dd62e385e495bb)))) (q (q (q (w 0x16925bbc237160d 0x1c1c2fe4b79878a 0x2dee0d5888a8e0f 0x49a5bec55f0a89) (w 0x28525bfc51509b6 0x1fbc2894a159302 0xd625c0c90d0a22 0x15a42d64b8386da)) (q (w 0x1d2c03487b6970b 0x1cec03487a2970f 0x1ac03c87329713 0x1ea4033873e80d7) (w 0xf4c2d3406b80d6 0x2e2e03c87ae87a7 0x11225bdcb7b1021 0x1e43d54b8d81aa))) (q (q (w 0x1ea40858786971f 0x42c3ca4b919046 0x180a5c9c8310f6e 0x1afa4d6c2eb135a) (w 0x1afe44d800d000e 0x1f1a5cac7b30021 0x2e5e416800d000e 0x1ecc00680070ce9)) (q (w 0x61c1134b95972a 0x69400680070312 0x2e5e0088b969733 0x17925ccc0111731) (w 0x2b841aa47078e0e 0x2e6e01b80fe86ab 0x8b25cec1f3045d 0x1d9a5cfc1d903a6))))) (q (q (q (q (w 0x16d25d0c88508fa 0x106c1974ba393ba 0x1304269878a974b 0x1aa63548b1e89a7) (w 0x1386191832509c1 0x278a269c4d31309 0xfe4197498589c2 0xa411649e387e6)) (q (w 0x2ea628f8584974f 0x17b42f7837714cd 0x10e41928a689757 0x2862534cbab0bb2) (w 0x8140e482790726 0x168c2fe85fb0b42 0x2eb619484009433 0x168a5d7c3cf0a05))) (q (q (w 0x2e525d8c2390a9a 0x3fa5d9c25304aa 0x157c2d74bb58076 0x2ee61fd832e976f) (w 0xd5a464c2311191 0x2eee20f8ad1000a 0x15125dec4c10f59 0xfb41df4bbf8ace)) (q (w 0x2f0e2f987ba9783 0x2f1641a84710eb9 0x2f1e14280b104d9 0x16ae1b985ab0ad9) (w 0x2f2619283290805 0x24b25e5c2850549 0xdb451e47bf8f7e 0x2a4136492d88ae)))) (q (q (q (w 0xefa5e6c2a9054a 0xdd401e4bcf824e 0x2f4e07087aa97a3 0x1bca5eac1f70455) (w 0x1aa379c323124a 0x28525ebc3eb07fa 0x28562f985ed0872 0x75e0ee81d70459)) (q (w 0x7765c185ab0781 0xcb429684a70bd5 0x1b822d5c3270a62 0x1b8629283090666) (w 0x1eba01ec36f0079 0x243e487873302de 0x2e0e40c83cf1015 0x1ce25ecc9c50a29))) (q (q (w 0xc543fd4b3f967e 0xe7e027839e8ff7 0x2aba533c52d14cd 0xc544e54aaf8626) (w 0x29d62788a749397 0x2e123e4c0110f91 0x13cc5c643e787ce 0x2c7e2768b1e89e7)) (q (w 0x2bc251ac4f11469 0x13bc3ee4af189ce 0x2bf61938afc8fbb 0x242a5c2c4eb1201) (w 0x14a437f490b8012 0xe0e18583828dff 0x2d8216bc4ef05ad 0x25fc5d54b618006))))))))) (q (q (q (q (q (q (q (q (w 0x29ce0b38a72971b 0x22d2370c3390dc1 0x13b435348b58a4e 0x2a062768a808d4f) (w 0x2ca2595c5251655 0x14942a94b298012 0x1c6627a87188aa7 0x12a54bc4f5152d)) (q (w 0x6943e4404b89ca 0x139e27386948f93 0x29fa34ac4ed1641 0x13a45d74b218922) (w 0x7460e881dc9757 0x1ea0eec4ed0ff9 0x2e5a3fec60b0c42 0x6e45114b97905a))) (q (q (w 0x2f6e1288ba2975f 0xefc5eec583045d 0xb42a08b4e97bf 0x2d3e19c853c8a83) (w 0x8aa5f0c1a70459 0xa041534be38b06 0x9b400281c097cb 0x14b429785ae97cf)) (q (w 0x2fae1ab845c97d3 0x25e60dd81b112f1 0xefc198837d0d4d 0x151457085708d4f) (w 0x10c4201850e8ae3 0x1572570c3250652 0x157c2f6455d8dc6 0x2fb619b84068dc7)))) (q (q (q (w 0xa9a5f7c0b7027d 0x22aa5f8c5ed050a 0x2d7a5f9c8a30a9a 0x1b3a5fac00d0022) (w 0x227c003800d0022 0xd561aa854897ef 0x2fe600183890c0d 0x21b24e6c9831399)) (q (w 0x2fee4478879163e 0x89a5fec5c710e9 0x250c2ff4bff83e6 0xde401f4943946a) (w 0x300607082a686f3 0x16f25e9cbd30ea5 0x171c44d4c03881a 0x171c35f4c05913e))) (q (q (w 0x1c00680110d9e 0x440c646bf980a 0x30162958007001a 0x61a2b8c1bb0ae1) (w 0x10cc2ec4c078022 0x302e2e388a69813 0xa5a606c5c71039 0xdcc5584c0f8876)) (q (w 0x15342f24ab18ada 0x304e3fb868c9823 0x26fa60ac1b90459 0x116c22f895f06d6) (w 0xdcc1b885f2937f 0x30660708752982f 0x8b260dc23b0e65 0x38c1534c1d8362))))) (q (q (q (q (w 0x30860dd82a4983f 0x19ca611c055077d 0x1c5c339461d8c3a 0x30961f585b48e2f) (w 0x17ca613c3390f51 0x178a614c5ed0fe2 0x30ae45a8b2b08da 0x1d4a616c2630535)) (q (w 0x622617c76709e2 0xa92618c011000e 0x42c3c54c3384d6 0x25be2af896e986b) (w 0x1d9261ac11d1869 0x1b6a61bc0d5018a 0x11f44f746db8356 0x30e648688290eba))) (q (q (w 0x4fc09c804d00bd 0x44c08e87769877 0x13bc27887a8987b 0x31060868780987f) (w 0x1d743d180c71049 0x1d6c063880c9887 0x5643a24c37986e 0x3400a4c4582aa)) (q (w 0x440038696988f 0x1e8a34bc893001a 0x1ee2624c73b00ce 0x16d2625c74d00ce) (w 0x35414e4c4d87de 0x2e2e5c5885c989f 0x16c2628c2390609 0x55c1814c5387de)))) (q (q (q (w 0x98414f4c558566 0xb7402481ec84c3 0x1aac5fd4c5785b6 0x2db62068b6c97f7) (w 0x17aa526c5c51499 0x95a62cc5310a5a 0x316e046808903b6 0x31763b781570f69)) (q (w 0x250a553c2b5154d 0x4ea4a1c2f50992 0x1b9c2c64c5f8976 0x3186265868a8dcf) (w 0x2a52631c4fb0bfd 0x1140f74a9585de 0x241e483853c83df 0x1a320f7c1ef0445))) (q (q (w 0x17f2632c4cf0996 0x11e450b4c67952a 0x31862678c60942f 0x178a634c0dd0551) (w 0x840d74c6b86ca 0x2e3e5c7885898db 0x17762d185dd0bf9 0x19e2637c4c10a05)) (q (w 0x46430248f591ea 0x31ce25085ee98e3 0x13ac63ac2eb1495 0x6cc5df4c7782be) (w 0x2b4e31d8ad2977f 0x292a39ac7350c05 0x8aa525c4eb02be 0xfb428a4c798462)))))) (q (q (q (q (q (w 0x144426d89e298f7 0x2a944928c7d8a2a 0x1d063a0878918ff 0x21b2640c4bb1361) (w 0x57c0ad81510e82 0x1d9441d88710296 0x474516474182ae 0x98c3d5886b0cc2)) (q (w 0x2094175880d10ea 0x203612283d28ecb 0x2c9a63cc1e718f1 0xf646374c838c36) (w 0x32164f1851498df 0x2492643c0d10c09 0x130449a4c8987be 0x3a2645c4eb023a))) (q (q (w 0xf5460940e98166 0x320e64186ca991b 0x1cda647c4c30fe9 0x15a45d147378b8a) (w 0x32464f185169747 0x324e57284970a21 0x1444289849913c5 0x325e1318a2c992b)) (q (w 0x326633b866b1351 0x237264dcbe10539 0x8e45594c9d8986 0x180c3408a76993f) (w 0x163c1fa8a8894ef 0x26041d3832e9943 0x45463849818b66 0x321a651c60d18e3)))) (q (q (q (w 0x2abc1df4c878196 0x329e4e48514994b 0x32a626d84dd024e 0x144c28a84dd1391) (w 0x32b60af87aa9957 0x64428d85cb0b7d 0x1b43074caf8da6 0x7a41114cb180e6)) (q (w 0x32d661b87aa9967 0x143a4c0c4371301 0x31dc4124cb788c2 0x1c5a63bc7ab10da) (w 0x31ac46f4cb98982 0x81c3098c6508f2 0x2acc38287150bfa 0x57c175871711ae))) (q (q (w 0x24343e6886f1072 0x21d443b882510da 0xafc15d8bfd0f56 0x120a3e6c87718ee) (w 0x21ca5fec31b0d5e 0x164c5674c6b993e 0x2ee22c9c5b30b6a 0x164e2c98acf87ea)) (q (w 0xb7c16d809f0cad 0x195e5368a76813f 0xe1419a83cb0769 0x315a19ac6990d1a) (w 0x1304435438584be 0x243446b87150cae 0x1f3441282eb10da 0x2e341428a688caf))))) (q (q (q (q (w 0x21b465686568f9b 0x7860f08a568caf 0x14f252bc03b0205 0xfec2da4a6d834e) (w 0x8e445f43fb8ac2 0x23de2a688f68ac3 0xb342b284a30be5 0x21ac08e8b2694ef)) (q (w 0xa1c1524b278f56 0x8c44b142818502 0x16cc2bb8a24971b 0x8c45934bb987d6) (w 0xbac3018ab30c36 0x2e3a593c661104a 0x195c55982311772 0x195e59387f3104a))) (q (q (w 0x2e3e1f681771955 0x2c9c3f9865718d5 0x2f3232bc661104a 0x272428847f38362) (w 0x2ee60bc8c94964f 0x195c3a0c7410f55 0x136c4ee8caa8caf 0x285650a85ae98d7)) (q (w 0x267a63bc5c70f2d 0x13044424c95881a 0xc0c2fb85e6995b 0xe5430045e78e0a) (w 0x32ee1578b3b0d16 0x69c110822d0135 0x284c37442218462 0x13042ff4a1381aa)))) (q (q (q (w 0x32fe124822a997b 0x2eda660c2af0c19 0x1d2a10bc217041e 0x1a43a64cc380ce) (w 0x103451a4cc590ce 0x33262b38546998f 0x21a2665c07910cd 0x19dc4c34ccd80f2)) (q (w 0xddc253498791ae 0x129e2f785ed086e 0x16d255ac4c11569 0x333e1f7856b04aa) (w 0x1d6a596cb2d0f41 0x1d4a4d1c9a3155a 0x2ab62208c370192 0x30c2126c24d1839))) (q (q (w 0x1d3260ec1a5001a 0x110c25a4c3180ce 0xe3c5064cd18d72 0x1a46348833e99a7) (w 0x284266ac3310d29 0x33464f7890119a2 0x1ce266bc3cf11bd 0x1eda66cc74f056a)) (q (w 0x8e45214cdb80f2 0x61e0c382a49487 0x1a3266ec3a10801 0x1d0a266c4d1099a) (w 0xab42f944d180ce 0x338608e8cd099bf 0x338e41180790f45 0x1cd2672c1b71799))))))) (q (q (q (q (q (q (w 0x4741758ab3043e 0x14a429285e299cf 0xab412d8c0099d3 0x33b62af85f299d7) (w 0x21ae43580d5101d 0x17ec2ff83951595 0xc5c18885429597 0x119c1eb88de99df)) (q (w 0x33ce02e808899e3 0x259467ac38d096d 0x33de25f872511ba 0x311e0038011188d) (w 0x33e600180050251 0x201210cc2e30431 0x17409b4cfb823a 0x33fe05b80fc99fb))) (q (q (w 0x61a680c0670029 0xb2439041878316 0x2418881be8e43 0x2dc08041bf862e) (w 0x341602c80889a07 0x341e06e80d90ce9 0x19a625b86690969 0x2fda684c3390a7d)) (q (w 0x40259ecb3d056a 0x4fa685c49b0172 0x59c5544d0d8172 0x343e2c78a889553) (w 0x344623383cb11bd 0x344e131840d0b85 0x21ec3e8883d11c1 0x7560ea879c9a2b)))) (q (q (q (w 0x85617b8215026d 0x47e08f81210c1d 0x112a3cec4090d09 0x2a2a5f6c44917da) (w 0x1cc0368bed028a 0x2fb6393894d08d2 0x27bc27f814319e9 0x1b044b28bed097e)) (q (w 0x2fb623488d70e4a 0x343a66ac46119a9 0x17cc24d8af5134a 0x12d224dc2cd0abe) (w 0x33d62068b1f0282 0x2192687c20d1839 0x1e43da4cdb99b6 0x304441a4d1790c6))) (q (q (w 0x1cc268cc82f1062 0x1eda68dc15302ba 0x5943994c1b9836 0x53c3c641659a36) (w 0x330e66187b6829f 0x346e0af816d0ea5 0x4400680070fa5 0x11f441a4d1d90fa)) (q (w 0x311e3a38c469a3f 0x279a68fcd1f0eb9 0x1d1a690c7631722 0x5ac3a94d2380ce) (w 0x564397415d82ba 0x2ea0acc15d0e66 0x2ee09a813b087a 0x57658f894f1185))))) (q (q (q (q (w 0x5ae15084550a91 0x19c3a1811d0e75 0x3940c64d258292 0x15f43854d2781c6) (w 0x34ae4f688a69a53 0x34b663b88d10f25 0x2dc458b8ac511d5 0x2daa475c533069a)) (q (w 0x15562aa8a23005a 0x22a258bc19b19c9 0x10cc5684ce59a56 0x1172695c34d150e) (w 0x1c6034d2f869a 0x2392603c00d034a 0xc4c4774d318a9a 0x3644f448ef8786))) (q (q (w 0x25fc5348bcc93d3 0x70601681c09a67 0x29265248be71799 0x2f9e50288c30f15) (w 0x21ce3b8846b10e5 0x34d63ae846b1049 0x1e263a8846b0f11 0xde269bc5c711cd)) (q (w 0xa4455641e383c6 0x2ab62728c8e86f3 0x2fc23f0c32b0fc1 0xc743794bf1858e) (w 0x285e2748a168de7 0x2c22637c4e518dd 0xa1c5f24b09864e 0x1576292855c97cb)))) (q (q (q (w 0x2b22570c42f15c1 0x149c5694ac98a4e 0x2e8e1928ba295a7 0x24d263fc17318fd) (w 0x60c12e44eb89d6 0x164e0d0859284bb 0x29a2354c4e50d51 0x25fc3e6493592fe)) (q (w 0x13b62768cf48f9b 0x1f8250acbe91429 0xc9c379431f863e 0xdc61b88b088de7) (w 0x26023f0c31d1745 0x94c2c9498197d2 0x13962728ab48b27 0xcd2277c4ef0cd1))) (q (q (w 0xc945d6433589d2 0x214434a883889d3 0x186c16e43098612 0x80c16d46698d76) (w 0x29a661387b49073 0x281255ac0690ec5 0x2a142544b09818e 0x13243c044a98a2a)) (q (w 0x12645724a85904e 0x275425444998a22 0x2c7c19c887e93ab 0x275428a4ae58896) (w 0x2094234882893ab 0x60008afe904b 0x2bfe47289ed17e5 0x5943a2814f0f5d)))))) (q (q (q (q (q (w 0x59625d8672829f 0x12aa57fcaff19c9 0x2382255c3110642 0x2a322a7c5510a9e) (w 0x1cc43bb85e501da 0x34b463b87510f16 0x2a36542867291c3 0x28623f9c19b0fe5)) (q (w 0x1a43dc4a19916a 0xbb408582dc9747 0x278c4e28992975b 0x2a0a4c9c3f312be) (w 0xd345184a8388c2 0xc4418983c297e7 0x31de69087a8984f 0x1cea412c8251069))) (q (q (w 0x33964118c8f80d2 0x33d63a980690e5d 0x348661e8c350f59 0x12ae18e83150955) (w 0x20c44178d371065 0x1dcc2a68b749a5b 0x11f445e88c10e0a 0x88a45ecaff11ae)) (q (w 0x34dc3b942238472 0x230616087710ede 0x22f20b6c16d0eb9 0x165245ec4f71182) (w 0x8ac5d483bf0426 0x13922cac1f70712 0x2e843b982eb0b8e 0x22f645e847d1a3e)))) (q (q (q (w 0x57c3da8d370f71 0x34de0af87b69183 0x17f23dfc0e10f7d 0xbac55985c70b3a) (w 0xb9c45f4d399146 0x1a2c34681910fee 0x22c429d88e7085a 0xf5c6748d390a9a)) (q (w 0x1b6415f82bb07aa 0x237c4f787050e2a 0x230446b872715fe 0x34dc45f48b19a5a) (w 0x178c2fe8553040e 0x1c5415d84cf0996 0x235c57f87170e0a 0x302c450884d0fbe))) (q (q (w 0x32f2460c2eb114e 0x2302494c4c11252 0x20ca458cd2d1162 0x2bfe18188c185d6) (w 0x1702696c5df0b8e 0x17064198d1919d6 0x13942ff84cf1a29 0x2acc51482eb047e)) (q (w 0x11cc5978d2d0b82 0x118422d840508f2 0x19dc234865701c2 0x1be446b87150e0a) (w 0x2c451145c18e4a 0x171c6314ceb8556 0x20bc45185c105d6 0x1c9c38a86d912ea))))) (q (q (q (q (w 0x69c22e833111ae 0x384230845b19d6 0x22c445e84690cae 0xbac27288808b83) (w 0x17062e088311816 0x216a458c2c10ee5 0x3f245ec8230c6a 0x195a07ec0b302e6)) (q (w 0x302e230846908b6 0x2e8230fc61f12b5 0x3843a98d1f1186 0x187c03d4c63817e) (w 0x28445e9461f87ae 0x1efc3ab4bd3817e 0x34660b981348f7f 0x64c0cb80eb05a9))) (q (q (w 0x12ac16ac7bf030e 0x57c3bb44ab8882 0x57c33a47bf82ce 0x34e60af87a89a5b) (w 0x320a69dc15f0f69 0x327c4014c838462 0x34f62e088351152 0xf5c21282711825)) (q (w 0xc0c4f78cf7145a 0x2aa40898c9d155a 0x235c33b82e90986 0xb0a261c9010d72) (w 0x27942d380ed0aa2 0x279637586c107b2 0x182c1be809d0971 0x1ec02c862100ae)))) (q (q (q (w 0x28bc0f389e50e9e 0x2fc00d82a704b6 0xeac3dd88c5023a 0x10469e821b0522) (w 0x1e6448086b90c32 0x215444e88850986 0x22fc17282e70fce 0x235c33b8307055a)) (q (w 0x170441a88a9114a 0x12fc25e854e80af 0x21a41e78bab0b4e 0x22fc17382e500ae) (w 0x1b0444e88550fce 0x22a445288d70dd6 0x15e2e08885106a 0x7c431d826f17ed))) (q (q (w 0x1ec126822b0c42 0x86c44e87e70756 0x22ba03dc74f0082 0x240434e8d11158e) (w 0x235c3608bab097a 0x24741b7808a83e3 0x7c432b845d06ae 0x1ec4348cd708c2)) (q (w 0x1eec46280bf0036 0x8fc121874f00b2 0x1e6402b8231048a 0x21543f388850986) (w 0x240430c8d3d113a 0x170445488a5106a 0x1ee1ec861e80af 0xdf425c840d1155)))))))) (q (q (q (q (q (q (q (w 0x21dc3dd811d0c0e 0x20d444289010d72 0x6b44fa408b8b82 0x22bc5d58463095a) (w 0x21a466b8d110672 0x22743f388850116 0x21dc02b86cf0126 0x1aac34e88d70d82)) (q (w 0x170445488a51202 0x27bc54184b48117 0x14e20d6c9010d72 0xb942dd86130aa2) (w 0x1cd4517841705ce 0x11c02286a10972 0x1ec346895b067a 0x1b6448086b907ae))) (q (q (w 0x2d1425c407b8e4e 0x237c230845b080a 0x6c0d684bd00f6 0x240431a8cf70d72) (w 0x24c44e88550fce 0x1ee08e80e30882 0x86c1d587bb110a 0x1d44fa41f19152)) (q (w 0xd5c3dd84e306b6 0x10a44428ad10662 0x335c5d5841b08c2 0x1a740f8886916b6) (w 0x38c46b89010d82 0x15c36780930116 0x1f9c27b8d3d106a 0x170445488a5113a)))) (q (q (q (w 0x284405f81ac80af 0x33425e86848117 0x1eec4628ce101a6 0x21543f3888519ee) (w 0x18640208109113a 0x21dc41a8cf11202 0x42404587ba83e3 0x2214454805703e2)) (q (w 0x170444284c10b82 0x7c666888768117 0x28bc20682e504d1 0x11c02284b90e6a) (w 0x1a2c346865b0c22 0x23140f880d3097a 0x33c430c86b90f76 0x1f9c43b890119ee))) (q (q (w 0x24c084889d10aa 0x276a0f8c885106a 0x22c36780a7015a 0x1ea134c0570b82) (w 0xeac3dd82690436 0xa4444281f116b6 0x2bc05388a51152 0x20d402b808b0d9e)) (q (w 0x57c3dd40578b82 0x15e2e0805700f7 0x107c192842f17d5 0x60c0c285c28117) (w 0xcdc3468611014f 0x2c7c34a80d3019a 0x345c3ee87a9081a 0x10434a83310782))))) (q (q (q (q (w 0x1f8c5f687b88307 0xc2437d81831146 0xf1425f84bd0d56 0x232c674890111be) (w 0x195c23489ef0e4e 0x4743a941838136 0x3845008bd30eba 0x235c33b87271196)) (q (w 0x2dac46f83c50882 0x2daa0f8c00b00ae 0x60c0f8847d18c6 0x60e00589010c32) (w 0x4e2045c08b16b5 0x11a451041f182fa 0x16a42c242698cae 0xc260fb8389077e))) (q (q (w 0x11f43b982eb1971 0x22c0708a8b1a3e 0x147c0c182690612 0x2a2a0c1c00b00ae) (w 0x1554605426988d2 0x11f432b8c6308ba 0x1864545846108d2 0x9a432b43379202)) (q (w 0x92c2c885b084d3 0x347c47982c5172e 0xab463a433d905a 0x307c0d886d1067a) (w 0x117420d80b119d6 0x38c54584611816 0x60c27b82690956 0x154a0c1c057066e)))) (q (q (q (w 0x2cbc2f185fd040e 0x132c2e382eb1566 0x235c38a87050cee 0x6c646f89ef0726) (w 0x11e426782bf1a29 0xc0c2fe820708e6 0x2acc0d88b2f0e2e 0x1f4441e85c705d6)) (q (w 0x21fc46b87150cee 0x60e0c188271106 0xf020d8c0b114a1 0xdbc0814269934a) (w 0x5f461d433786d6 0xdbe46486ca867b 0x6b219bc33706b1 0xbac27241ad8982))) (q (q (w 0x1eb43dc87a3132e 0x297a0c1c18302be 0x9445ea435987de 0x10be0af87b2882f) (w 0x333223ec4110f39 0x15c033874f06b2 0x200c0c186cf0f76 0x10341e444ab8306)) (q (w 0x1b3a1e4c8770c0e 0x1d3a184c51f0612 0xc244348069082e 0x15c25586cf0f76) (w 0x1ae41e443098306 0x1eec41a8b85023a 0xf260c188851156 0x474071815f0359)))))) (q (q (q (q (q (w 0x221418483c9106a 0x11320d6c1830f76 0xce4231871915d2 0x1aac20682d71a22) (w 0xbac41a43c99202 0x2d6c0d882ad1496 0x21a41e4887701c6 0x22743f388ab035a)) (q (w 0x24c3dd815f114a 0x6b60c188850612 0x30fc3d684f510b5 0xf260ab87628613) (w 0x105e0048bcf1219 0x12ae43f84f10f69 0x1984256c0e51651 0x13c443e44c38612))) (q (q (w 0x130e26184e38f66 0x145b1841f138d 0x19d427887d289eb 0x220427887b68a73) (w 0x153416086168a9f 0x4c5d289ba8aa3 0x13c43a14553937a 0x16a62468c588aab)) (q (w 0x17ec38e89831761 0x17062458a7e8b63 0x182e44184f10f71 0xee618883130771) (w 0x185e18a831108ad 0x14e230fc2ed0f0d 0x2712310c00f0026 0x1984486848514ca)))) (q (q (q (w 0x130c31084e30612 0x8c411589b28c77 0x1b464d583088cb7 0x1654368845516d5) (w 0x49c330841b0a72 0x2434184863b0a1e 0x1b4627184c30c42 0x153c11d85551835)) (q (w 0x16543f285510477 0x143c1f683c50956 0x2434288814b0612 0x30bc26180e30a72) (w 0x18ec368845b01c2 0x32922a8c6610a9e 0xefa2aac90d0a0e 0x161c2d8463b9396))) (q (q (w 0xe242ca8ba90fca 0x116c07185391846 0x12ec2aa85c70c76 0x24342e084c30aa2) (w 0xc242a784e30c16 0x23822d8c6610956 0x232c624867305da 0x1bb437788fb12aa)) (q (w 0x1f9411d85a70dea 0x38c07085390b2a 0x49c21884db08b6 0x15542d883c507da) (w 0x12ac2a685510976 0x170430584e30a9e 0x188448686610612 0x27345d444db8986))))) (q (q (q (q (w 0x23fc0fa867d0aa3 0xb2c3f288ad001a 0x153c6998595055a 0x52c1f683c50bae) (w 0x291c22b83b71702 0x116c07185390876 0x291431082970866 0x123427183090b82)) (q (w 0x198448684db12e6 0xdc4201400d8986 0xcbc1fb83be83eb 0x122c55e89c487ef) (w 0x3448683eb091a 0x130c31084e30cc2 0x38c52f853889b7 0x26c42e0863b08b6))) (q (q (w 0x130c33084e309b6 0x36006890d07d6 0x136e296852f0b59 0xd5a006c00d0611) (w 0x6345b4455586da 0x6361a68b1316ae 0xc2433089670019 0x24341f583088b63)) (q (w 0x5ac2f7463b8b62 0x11746948a8711d6 0xd3431089c51a56 0x18ec29984c316e2) (w 0x16c418483df001a 0x2c5a006c661121a 0x26342de416b83c2 0x130e33789a883c3)))) (q (q (q (w 0x203a2d8c6811231 0x18ee00687a109e2 0x19be18983871389 0xe24337898f0319) (w 0x24344758945062e 0x243433783be8cfb 0x1b4618484e30cc2 0x13c641384f10f45)) (q (w 0x1b4648686d10a1d 0x19bc4e284170c41 0xc24330890d090a 0x152c55c441789c6) (w 0x2d5c4858547185e 0xd3431d84e30a72 0x198430b83091626 0x262c3828b11082e))) (q (q (w 0x2a1c28c84050b7a 0x25cc305866111d6 0x18ea29cc4170612 0x2fc64d4547856a) (w 0x154e48683df0aa6 0x154c0c48ba716c5 0x2ea42ca8617024e 0x1f945f1890d07d6)) (q (w 0x169c2c382310476 0x1c3433389830b42 0x19842a385e50e1e 0x153420b863b09c6) (w 0xfb41ef85390956 0x25cc30585c7078a 0x243436883eb0a9e 0x3dc07344178612))))))) (q (q (q (q (q (q (w 0x2da422e85ef0052 0x341a68d2b1626 0x1984486848d0612 0x14e618486611a52) (w 0x1f940d5823b0dad 0xc242a58ab103ae 0x75e255854f0c76 0x193c33181e70aa1)) (q (w 0x18ec0d5823b053a 0x307211dc4ab0a9e 0x1f945a181f3173e 0x75c2f982ad0476) (w 0x243424684e3001a 0x2fc19883b70cc2 0x175c4dd84571466 0x49c29c89d10866))) (q (q (w 0xf141f683df0c2e 0x291c1b885111362 0x19844868417091a 0x18820ebc4e30612) (w 0xde465a423b8012 0x25141c4818c86f3 0x25142b743b7931e 0x13c220bc39b074e)) (q (w 0x1c7c29cc667185a 0x15bc05f85870bf6 0x10c41db89bf0a8e 0xfac20b832f138a) (w 0x171c31d86610976 0x24340eb84e30476 0x1eb220bc30912e6 0xa6c17080c5187a)))) (q (q (q (w 0x1c3c15b86670c36 0x118424788d1185e 0xb8631d8661121a 0x262c14d8615133d) (w 0x179438787050cce 0x79c13182e10a8e 0xe9c26e8ba909e2 0x171c31d86610736)) (q (w 0x12ac2a6890d03ae 0x14e438742e18a9e 0x18ec278c5470bca 0xcbc21889bf017e) (w 0x19f4255854d05c2 0x75c271823b0b8e 0x170420b854f12e6 0x182c48686610612))) (q (q (w 0x12ac2a684f085c3 0x10c44e08a87017e 0x153c1708507024e 0x24342e085c7082e) (w 0x138c184866103ae 0x182c4b9823b0c76 0x105e21d879e85c3 0x7e2278cc0f13a1)) (q (w 0xe6c1d385851846 0x10ec2ec832f033e 0x2fc19886da83f3 0xcbc218845b08ae) (w 0x7e42f782ad153e 0x147c255863b0fca 0x2be42a58309076e 0x8ec33082e1091a))))) (q (q (q (q (w 0x7e648681d709c6 0x5ec169825100c1 0x3dc07381e30016 0x10c421d845b0bde) (w 0x15ac0fc8a9f065e 0x75c28a800d15f2 0x263c11d84e3166e 0x2434170848d0612)) (q (w 0x105c4e8400b8cc2 0xc240eb83b70016 0x1984246823b09c6 0xc2453f890d05c2) (w 0x198448682e1091a 0x10ec54389d08017 0xfac1f281270862 0x8ec170848d0016))) (q (q (w 0x75c330830909c6 0xd2c22c400b921a 0x674169897e801b 0x203440c40618346) (w 0x75e2af8af281ef 0x235a0f1c30f1545 0x2c55941f98016 0x56c0a887308477)) (q (w 0x18d4034874285c3 0x3143b643098016 0xc2445e430f902a 0x47425a43098016) (w 0x5dc647439b8016 0x230c35a839a876f 0x1da462287ae882f 0x34e442e415982b2)))) (q (q (q (w 0x12ae0af87ac88b3 0x1e2a271c00b13d5 0x1d42283c7ad02a2 0x2c4f7453982ae) (w 0x315406288b88a8f 0xc9426f454f8016 0x8c411d45518646 0x168612889628aa7)) (q (w 0x27bc525895515d9 0x21e22e0c00b0e4a 0xe9c2b744ab8956 0x15ac68e43a78742) (w 0x182e2b58a408bf7 0x2742310c2cd1801 0x2c46e463b98b2 0x14e60a885388c9f))) (q (q (w 0x327a330c7151979 0xf3c44046638016 0xfe4513466f90b6 0x1ea40ad873e8cfb) (w 0x1b5e1a5890a8da3 0x1efc3c681510f5d 0xfee12883fa8db7 0x1bb605980db01fd)) (q (w 0x1bbe3d483cf0f6d 0xc1a37acc3d05b9 0x2c45f470d9346 0x1d4c0b087768e1f) (w 0xb043b347198a72 0xd4e5d383528e3b 0x1cfe414815f0f45 0x14523cec00717e9)))))) (q (q (q (q (q (w 0x6cc664479f891e 0x10c421b8a3c8367 0x1c9e00587268f7f 0x1eca3eec00b154d) (w 0x1cca3f2c79102a2 0x58e170877702c6 0x2242170c6870dc9 0x57c3d0407b80f6)) (q (w 0x2c4f846879022 0x28f43df8bba8dcb 0xc1c5a9829c9007 0x1c2242ac6810cce) (w 0x2d7415582ad04b6 0x2c0a442ab8376 0x111e00584468293 0x1402282c00b0a09))) (q (q (w 0x2c25b45018016 0x12d600584b4896f 0x140a259c00b0965 0x2c27f45038016) (w 0x112e005844a89ff 0x1122226c00b0899 0x2c25c44498016 0x1c2600589128973)) (q (w 0x25aa1dac00b0769 0x2c32048778016 0x22b600589ec8c83 0x240a457c00b1409) (w 0x2c35248b98016 0x22f600588da8d4b 0x180a3bdc00b0ef5 0x2c39246038016)))) (q (q (q (w 0x22fe00589008e4b 0x1052394c00b0e51 0x2c1a044158016 0x23160058ad48683) (w 0x2842464c00b145d 0x2c3ff48d78016 0x236e0058a988fff 0xeb246ec00b14a9)) (q (w 0x2c36143ad8016 0x26e005809a8d87 0x237a011c00b0045 0x2c4d648df8016) (w 0x23ae0058a7291c3 0x2c2a3fac00b0fe9 0x2c47348f38016 0x23fe0058a1c91cf))) (q (q (w 0x28b238bc00b0e2d 0x2c67049018016 0x88600582209207 0x1cd2486c00b19ed) (w 0x2c67347358016 0x158600585609227 0x34c24a2c00b192d 0x2c57249678016)) (q (w 0x25ce0058be692d7 0x2c224c6c00b1a49 0x2c47249ad8016 0x26f60058a1a91cb) (w 0x261a0c1c00b0305 0x2c49449878016 0x15e00580569253 0x2c724e0c00b19ad))))) (q (q (q (q (w 0x2c47b49c78016 0x18d6005863491ef 0x26a005c00b0359 0x2e8c3a641ad8456) (w 0x2746355844a939b 0xde661b83790f41 0x75e3f5831103ad 0x26a3f5ca3f0781)) (q (w 0x253c22649e580f2 0x20dc03c87a6929f 0x1fd649f87f493d7 0x24fe0a488c31881) (w 0x26a4f6ccc50f71 0xa2c60442298452 0x4da4f7ca5d19da 0x11ec34649f180b2))) (q (q (w 0xa2c169447588ea 0x11ee32a847485a7 0x281611889630135 0x17ba508c30518a2) (w 0x145250dc2c71796 0x9ac60f4a1d9302 0x2576071895c9443 0x1bac28183970b49)) (q (w 0x2122513c3d50d82 0x15a453d484981ca 0x140a516c5f30bde 0x15b2517c3c7097e) (w 0x9143a64a4196e6 0xb1c5e586e294a3 0x109c050868494ab 0x158c1648ade884f)))) (q (q (q (w 0x84c4fe41b7836e 0x16445db42139512 0x15760e7855c8ac7 0x30407780950291) (w 0xdb453382a8812b 0x1254166845d0be6 0x299e0af87b886db 0x11a445f86c709fd)) (q (w 0x29ee041813e94e7 0x1c5231bc6370321 0x174253fc60103f2 0x180c0fc86810e2a) (w 0x56c3dc45d185d6 0x31fc3cb4a838e9a 0x214c44d87b902a2 0x299e5418a67111e))) (q (q (w 0x222541c1f90ced 0x24254cc13f01f6 0x24602e813701f6 0x1ee254fc1e70e69) (w 0x299c3b98aa382ae 0x2a9e492851694cf 0x1522554c2050c25 0x103437245498376)) (q (w 0x2ac620684b8955b 0x12e2261c4c316d9 0x2d2452e46b58d6a 0x247c3ce4ab38abe) (w 0x29f61f38a7c923f 0xb7a55cc55f19dd 0x1bc255ec2090406 0x1d427746f184c6)))))))))) (q (q (q (q (q (q (w 0x20ee30b883a89df 0x113220ecbbb0839 0x2962563c4b9028e 0x2b7e2af8ad599de) (w 0x41c082802901d1 0xb4401c892703ca 0xa62b5860b04aa 0x12d201cc1f915c5)) (q (w 0x103422640e9881a 0xb46156803883cb 0x182e4b9893f104d 0x252a4b9ca830605) (w 0x153a4a5c0c502ae 0x7e4375454f82ae 0x150a572c5a715c7 0x112252cca5906d2))) (q (q (w 0x2442574c471018e 0x244639480391306 0x279a576c1f3197d 0x1aac2264af382ae) (w 0x2c2e0a887869613 0x1c92589c2390071 0xecc2264a919522 0xfbc2d943b38972)) (q (w 0x2ca611b870e963b 0x12623dec0310f79 0x24ba24cc6f3166a 0x25ca01ac03501ba) (w 0x2cc09b492f855a 0x2f621e80bc96a7 0x17ca146c2870519 0x140a169c5eb05a6)))) (q (q (q (w 0x127c33e443d87b2 0x7360e686de8cfb 0x193a24cc1750931 0x177c5b646df8982) (w 0x199c06a84f3185a 0x1adc37d894d0d76 0x119c34646b7881a 0x1c1450046bb88c6)) (q (w 0xba439a4a018cee 0x9143874b578226 0x1a962e386a496e7 0xce44e8c9d1117d) (w 0x81413e89949703 0x25407781cb0032 0x29fa00cc0f1060e 0x171c47f409585d6))) (q (q (w 0xf041b58aae81df 0x123440140f1877e 0x5443f441cb948e 0x1e540a887b6840b) (w 0x6600c830284fb 0xdae07180e50d91 0x1eb2364c15110ed 0x21de34a844b10d6)) (q (w 0x144a4cac2b51069 0x64c12b40f181e2 0x2abc5a64257832a 0x141c4844a7f893e) (w 0x29fc63d4909904e 0x2e160a8879894ff 0x20c253fca7f1781 0x2b4a5cfc881023a))))) (q (q (q (q (w 0x25045d64ba5872e 0x2d461278b50974f 0x252661689491605 0x10621bbc3770ad9) (w 0x1066225844d084a 0x175253ec58f14f9 0xbac04a85fd085a 0x18322eac1f90e2a)) (q (w 0x51c64382dd05ca 0x22e46388cc09763 0x186c12e8bb111ae 0x81c5d2425d8c06) (w 0x1bc03a825c974b 0xc1418382e70562 0x24aa5d8c1f90cee 0xe6456c40f181e2))) (q (q (w 0x2b665d188668733 0x206a5d1c1731769 0x27ec1ff4bb58376 0x2de61228b789777) (w 0x2f2e16482c51a39 0x22253dc08514f5 0x22cc4c040338066 0x1edc1e987329303)) (q (w 0x1da40ab87ae87a7 0x24dc65e4bcf9a36 0x5dc5934937860a 0x792593cb35154a) (w 0x21cc4464bd38672 0x17bc219841e90e7 0x2ef43d74b0d961a 0x10be217888897cf)))) (q (q (q (w 0x2fae0a58087121d 0x1da25f6c3a50775 0xb342d54bf5818e 0x130420b45ab92fe) (w 0x250437a4bf7881a 0x1e343d78879135a 0x21b6414876910da 0x2fc153825b1201)) (q (w 0x218441b832e9813 0x3212607c3f907da 0x13044814c1398b2 0xd961b2855c9837) (w 0x157616684a10be5 0x17ca60ecab9109d 0x23c41e14c239392 0x2e9e5d388ae91e3))) (q (q (w 0xcba617c109026d 0x136c0784c3b91e2 0x7041e040f187d6 0x16e62dc8cbc8383) (w 0x1ea2604cc0911ad 0x11ac47543c98792 0x1d163a2872f0e62 0x1412475c4690a01)) (q (w 0x15ac2da4c3f88d2 0x6d416482a29883 0x6d40e042a381ba 0xc7e194831e8593) (w 0x303a4dcc3e51371 0xc9c3f04c0f87e6 0x5360a689ac8fc3 0x6da4d6c2c513d1)))))) (q (q (q (q (q (w 0xc8c36b41b784aa 0x1b5e55c8ab284ab 0x26024f4c17914fd 0x136c2b7498197d2) (w 0x28f630b8a3c8adf 0x24b253fcc5915f1 0x2ae424d492d8c2e 0x1efe19287be8937)) (q (w 0x29621d3c323074d 0x6943ce4a5999de 0x19260c08648834b 0x28b2058c0b108b5) (w 0x14940e6479d862a 0x200e30b8802839b 0x109a014c1730051 0x5cc0484427861a))) (q (q (w 0x21de22088768123 0x2eea23ec30d08f9 0x316414b4a2d864a 0x13c662c84f0852f) (w 0x60a559c2f91975 0xc9c12a41838bb6 0x1efe19087be84ab 0x2c2195c32b074d)) (q (w 0xca451640a98152 0xdb6070836c8163 0x25d21d3c2b50f41 0x1eec3db87b514d2) (w 0x32543dd4a2d8f56 0x42462f4af98f5a 0x1d9a5ddc4b90966 0x1414281846b0982)))) (q (q (q (w 0x5b60b68828988b 0x12d2624c2b312e5 0x31440744b5880a 0x13409f40c58ece) (w 0x4e2026c129024a 0xb0441a4125842a 0x47441142158eba 0x216a628c7a910b6)) (q (w 0x317e03c8ce31226 0x1eea631cbe70c9d 0x26544024c75874e 0x206415a88a8932b) (w 0x1ed460887ba990b 0x326e61e8734992f 0x1cca64ec2b51605 0x315264fc7b7048a))) (q (q (w 0x233c3764c558cee 0x318e63187ae994b 0x32d617582f50f01 0x216a026c04d0271) (w 0xce422341398982 0xe361c683829973 0x30840dd89d316b1 0x122c2874b5996ba)) (q (w 0x1cac2874cbb8ade 0xc7c36b8b491372 0x254a395c55f07d6 0x146428f85c304b6) (w 0x330626d8498997f 0x1df621b88b30ef9 0x3102662c3cf1061 0x152c5364c41849e))))) (q (q (q (q (w 0x62e4e9818a94db 0x140428283cb18c9 0x9ec103860c9993 0xc1418181c90c02) (w 0x33460fe8648999b 0x335e16e82db0092 0x33863a982c10f75 0x1362134c34304d1)) (q (w 0xfe45934343872e 0x19f45574ce79956 0x2abe5e08c7b1772 0xfb44f183fd0161) (w 0x2a965528bd9138a 0x2c7c5ecc6ab117d 0x157c3be8afa98f7 0x3841668b0499d3))) (q (q (w 0x15062a083c0960b 0x1c944b287ff0f45 0x1eb40fc87150f72 0x2cd43bb86030c36) (w 0x31ca678c7b30f4e 0x24bc2f74cf7859a 0x180c3408a0e925f 0x34461e08866941f)) (q (w 0xa26082828901fd 0x209c0868c3d0f01 0x11c4500410d986a 0x30f60ad8738986b) (w 0x203a68ac15b0e85 0x29a40f24cfb99f6 0x16920f2c7ad0f72 0x11c43a94d178472)))) (q (q (q (w 0x57c4894d1b8f76 0x1fb616687ec9a3b 0x80404b82751555 0x4bc0968303060a) (w 0x1d4204bc62b0d02 0x32cc306412d8582 0x80615782b11662 0x27f2130c0cf04c1)) (q (w 0x29f213acbb70746 0x11a446f462b8652 0x269e4d382de94fb 0x26d61f683eb1369) (w 0x1d2e3a5815b0f6d 0x1e82555c2cd18d1 0x1d1c24c4c3d987a 0x55c0ad872f0e7a))) (w 0xe8f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1117019163707097185),(6,7969961829224621981831),(8,1026919682631073939),(10,657604719695413264),(12,29233222134314316329596796922178171858345584148490),(17,846849518089030855946956030024),(20,75264524574524632911257745),(25,7674750846158937096327),(26,6752269527285920596103),(28,3758489632),(30,896308694488260742),(37,156546838408199490898281799097936335093792),(38,8117414157133615890578),(43,9150666050926625734753),(48,136904567079064),(53,13825605679),(61,136354475212833),(69,8486470661086043586694),(72,4462667441652123926058495919726737),(74,7248511035),(75,589388003034474113238029023974359000391706),(77,1425454),(79,52174511276858908223245567086349860904),(81,916177787583101432530488442964),(82,8117414157133615882380),(83,203417369329699),(84,118761685672083),(88,8855410050012112601245),(93,465519862336850895076083253388),(94,995394484165582994),(98,819738701105192983),(116,12765664863547799822362),(119,66528171884636),(120,132506252337312),(123,111230030661413576745861137),(126,55616380669045303061651592),(134,10469236763),(143,122407096840672632358789126),(146,8117378128336596975764),(147,8412728724089973891266),(150,702645112874147868),(156,113256207982670),(164,1288047087694594070),(166,10551929455767118389273),(167,123155772473377),(172,123155504037921),(174,284753715345052498618726211606),(177,10470162465),(178,1711489362556772412),(181,127008761110697),(182,123155503333409),(193,1035928528602734689),(195,7158165463545855164550),(196,873792345753075846),(197,7158142941151014043782),(198,69823436044572409723961478),(200,14905419600110310195234),(201,873791246241448070),(202,873793445264703622),(203,873797843311214726),(210,1026919682832433320),(214,11812552750),(215,10847144907794660253702),(216,116010826260627),(217,1121523314097250473),(219,8892371075658583056529),(223,127006680727726),(224,8486439136440018600103),(225,1035927981128999046),(229,616563661100750439529527705794),(230,277330306866150144393750085666),(232,70428415458710187276583046),(234,126455515504777),(235,75264524642109967430238414),(238,1022601344229814078840305811543),(240,1445719259778662482),(241,3763581666092763922438),(242,12618608887587164897302),(246,1342097980676988938),(247,91284893901607603404111910),(248,554663635456612089288302166160),(250,9187559527530716823696),(252,413),(256,7870322672225898957079418149060642),(258,1441184320109928477),(265,1121528813870252205),(266,136349642866745),(267,1121528813870096557),(268,8707655931444491026493),(272,401447),(273,1360149213027319846),(276,96768433111086),(285,3959816224),(291,18611220377559431438428876180721778719),(294,100617059377297),(298,118210990121095),(299,72542707310811151143616646),(302,136123914096138964260731154650880609959942),(304,11437373171306787553299),(307,11289668611578937106450),(308,72846193315469501341966530),(310,12081062034),(314,1121528813870227632),(317,1711543786435682336),(318,131951865233441),(320,103916131229862),(324,7969808679346279465096),(326,136904768463029),(331,9187559539076260069576),(337,824256599686324359),(341,571983612963129055019895357466),(353,614054529363309102598229131288),(356,69520909405721580577022087),(360,12415533088),(361,9187523502580377649304),(362,614083246406513842272831848534),(363,4243215057748501389391),(368,2990435),(388,7600707109152417374230),(391,1031424380426772503),(396,101167352037427),(397,14499591248083033849922),(399,132506722246861),(405,1117025214175879373),(410,555396320173131399113672140928788847935498),(411,569517102945257196904988704902),(414,4543804506497413293108400376414352),(415,12027736546106405347334),(416,827042477460455760500823244872),(417,2211030263823540322784191168659484),(424,127007553347719),(425,8523368657782637453447),(426,8523413693231168536710),(427,1035941177416278150),(428,132505043869835),(434,297137347494756763937762803746),(437,8855405529915917942896),(438,9187559539076192723097),(439,194075681030176),(440,16711819465),(443,1080992019110371496),(444,117659959230487),(449,30226244894692669982834698),(450,777516413887801487880154890284),(454,30226244908204568376573962),(460,923349534779777160),(461,12765561280206010277919),(463,111611974123661),(467,100063678767134),(470,75264524642039040540368928),(473,856757873700759480692629520406),(474,1504246261309063238),(475,8301759999026269732895),(476,13960339651),(478,114363102478407),(484,113259898847265),(489,111230030490276790905733150),(493,2028478670243140771177216585777168),(499,1121528814205788361),(507,5050884559977190477120289860288706),(509,1085494517279613073),(515,2028466291749516060052333485178886),(522,100957481194278136622710854),(523,27808651527885493341773846),(524,846853145309220564801958363154),(526,8486475167988299972808),(527,14228807826),(528,14363025554),(531,2028471242300489109506482273075206),(535,15369764897),(542,12987016787981905428497),(547,1540279456911474758),(548,1540279456911474710),(549,1540279456911376406),(550,1540278906820018198),(556,123159127375905),(570,123314123386405014953541657),(573,136129065463146919050731739747913897811974),(574,2332724718724998253256490438705158),(588,8892357587951122882713),(589,75264524642111066270523545),(595,75264635291046463315312792),(596,74961702814824861019668632),(597,15033122849),(598,1026938926433493127),(601,1558296054712647754),(602,1558361475721682970),(603,1558296054712582170),(604,1558295504352788506),(609,287236849089221411937397956634),(614,123314123386407213708361757),(616,79170877382687),(617,15033663581),(620,2028478672963555933725056765018140),(621,16175112400),(624,14832705692),(625,347),(626,63778184716348),(627,12618009843415447429145),(628,1008923428546789520),(629,29319845686869884500394006),(630,7018560508610361091499881717309471),(631,57491443542417847953778846112267100186),(632,9187559539076595646664),(633,12617969311018801094687),(634,118211392749703),(639,1585320401323098192),(640,1585320401323098144),(641,1585320401323032608),(642,1585320401054597152),(643,10469720097),(653,23757373539),(654,34458075653716626754568226),(655,1884387),(668,85772107784223),(669,196819561537571),(672,1049453076279640231),(675,53332488683552),(676,1040455772025577647),(679,270246216292581401),(680,15034196169),(681,11878752288),(682,1049465170840576134),(685,931039717331005828323848421448),(686,1121523865665069209),(688,62126433886240),(689,1121528813869990061),(694,1080992019110232232),(695,9150670557827942711496),(696,74962256293718160435437736),(710,1639371844329504812),(713,9187564032778806075537),(714,1080990368299081867),(720,1085494516071653521),(724,136904567431383),(725,1121522216330772663),(728,238048227295280),(732,114852196051425921998487603),(736,4464548965583128100895),(744,299615645351229325294250188834),(746,13724918085474601885748),(748,16443408564),(750,940945655496914586780666634288),(755,124531165881500667216330784),(765,9187564044322738634842),(769,432),(770,14351864145614343323654),(771,1035945575932575878),(772,14499438098204019736582),(773,1288115257482666006),(774,14315123789751604543522),(775,14942159955973048975366),(776,15089733908562725388294),(777,15089887040847405711394),(778,118761684885527),(779,14497276099),(780,3514655),(781,3547451),(782,1670901989926207548),(783,927827290380279867),(784,1121514516997619865),(785,3514649),(786,3547417),(787,3186971),(788,3416349),(789,9187564041575771775170),(790,3383583),(792,2547999),(793,1121530462063755417),(794,409860003831472150),(795,10662668463157113323554),(796,14499591230488700059682),(797,9187577558973267247304),(798,3187043),(799,3187015),(800,3579082729847909646368),(803,247605539200120032794440384522),(804,30225064158939170161885194),(806,3350827),(807,53332488618016),(808,3481903),(809,3547439),(810,123615100291544634567647238),(811,1753174),(813,131952805019697),(814,3383607),(815,3039543),(816,1855546824661360700),(817,62126366777376),(819,3547447),(820,1562782060006227994),(821,3383611),(822,3416379),(823,1080977166776877137),(825,1711434386572542012),(826,80273610948638),(829,3088705),(830,123708548259985),(832,3547457),(833,3219787),(834,2028448957264014187361744988487686),(835,123157516566561),(836,14647165200672710262850),(837,14942313105852063088706),(838,15052993570294320398402),(839,3285347),(840,14462706763836066160646),(842,12618090910408166268998),(843,1035926881885814886),(845,3481935),(846,3514703),(848,3187027),(850,4464630029828141572125),(851,515045625596097268704669745178),(852,284755528881373903497283764246),(853,3514711),(857,3383643),(858,1292583126337929242),(859,859166961513258265664530341919),(860,3514715),(861,123314123386405015691821122),(862,1044962122311065775),(863,1116991675178483829),(865,75264524642039040540377120),(866,240186967199489069562191888409),(867,3514721),(868,3221479453),(870,702641815480746012),(871,1116972981198831736),(872,113259361976353),(875,9187577559523090268385),(876,3449191),(877,15033663521),(879,53332421509152),(880,297137346941367964621597106216),(881,1121530463808970936),(882,50583642456090),(883,1819515829424324652),(884,10551929453568162258970),(886,65289927079803932852248712),(887,1080977166776803358),(888,34758831188952601950732314),(889,1085491218744606873),(890,11585257889863274291250),(891,65289669010057027776749704),(892,3416435),(893,3449203),(895,297140974714950986839901093940),(897,27808651491856696322809878),(899,4464634542775094181944),(900,124523824041332732282142752),(901,127008023109834),(902,11807033199947459985440),(903,4026925088),(904,396364600662482975),(905,122408203798455938494070850),(907,66528171753532),(908,10470228001),(910,83571004620857),(912,65288746528717261354746001),(913,8412728724089839616194),(914,416),(915,420),(916,424),(917,75264524642111067478679746),(918,1414180314733232157),(922,32989308600346),(923,1666466566462398514),(927,15032860705),(928,14362001441),(930,67705601967196545200029712),(931,8892344039765488967711),(933,131951059927073),(939,684627416971264024),(946,14362787926),(957,544999334170427496),(958,72846340947973834647601346),(964,7895909108658951888924),(974,75264524628593670587252920),(975,1013428127618302105),(990,7674534665130150518817),(991,1035949424760234190),(993,819735405792378934),(995,80273610948666),(996,1026919683100868776),(998,9187559539074112315559),(999,963869287847886934),(1001,80273610948698),(1003,1008886590141939808),(1006,66524144861216),(1008,1121528813467541680),(1010,15369207841),(1012,1441184320109936669),(1013,936862534296068231),(1014,1121523313090437255),(1015,75264044999737504878420162),(1016,16443449524),(1017,101167352111273),(1018,11621863147636018077725),(1019,15089945614031377539106),(1020,6494033124652764766344),(1021,116009685147786),(1022,193138595101796551330933850118),(1023,114860719424482289627127837),(1025,8486497688185728516296),(1030,1657386792259280913),(1042,1117015867252219962),(1052,11585046203638290464813),(1053,14497112150),(1060,972895730905047175),(1066,130872677099352133174820886),(1077,963870381855465495),(1078,554661820887268496736979927072),(1081,8855446079355061403737),(1083,12618392664777339625542),(1110,66528171720760),(1111,10551803340134145040406),(1112,83571004817465),(1113,1026942225639678146),(1114,279807395206457740615961870370),(1115,2629919),(1116,30790016974870),(1117,9150621011627119288416),(1118,66528238829624),(1119,428),(1120,933949),(1121,10551947470165694996502),(1122,8296332496021207130562548075782162),(1123,13893214353),(1124,32438948806682),(1125,3449209),(1126,1008859099196284955),(1127,8412692696941886718105),(1128,13872496542763753201752),(1129,126450682552347),(1130,13577312604388730871887),(1131,17594266632214),(1132,13652184952592550117458),(1133,486438792501616669),(1134,1504253408134668358),(1135,53332220182560),(1136,3959832618),(1137,3481959),(1138,66527433523256),(1139,544999334170386520),(1140,13893189703),(1141,12987052816778924843040),(1142,1040456872678252694),(1143,1026940026280861894),(1144,13893214406),(1145,63779392733266),(1146,176479401771068),(1147,544997684231667760),(1148,8412670175645416308881),(1149,3547423),(1150,11142297321521979711530),(1151,7785513052),(1152,32989308665882),(1153,29319845736439718850330655),(1154,1080949679992578107),(1155,13208805619304965660710),(1156,175932330164280),(1157,8412683683694915035271),(1158,436899196801646618),(1159,15033565217),(1160,4464621021529240895520),(1161,409860004838113311),(1162,1396182408629731366),(1163,13651113095329265180691),(1164,175925820325936),(1165,132506722082992),(1166,118211527385238),(1167,8892357570907753275560),(1168,2629947),(1169,1085497268139466959),(1170,8412728726838417309849),(1171,1121523864993988761),(1172,4280081524298156048416),(1173,1085491219751624864),(1174,8597218685024632193230),(1175,1121530462129848352),(1176,2892097),(1177,3449143),(1178,9187559539074112323751),(1179,4280081524296276901920),(1180,6530692400876118867997),(1181,127005875364010),(1182,2892123),(1183,10552240221733660123158),(1184,2580767),(1185,522467590057222173),(1186,517946946456313882),(1187,4464634531777025081376),(1188,4243016880121228558358),(1189,247724370334834713),(1190,3449175),(1191,1292580927314640918),(1192,3383639),(1193,1040432131183337622),(1194,3416445),(1195,1117015865104793657),(1196,1121496924475826326),(1197,14315123807345938333762),(1198,972895731307700371),(1199,14430003350),(1200,136352528539703),(1201,127005875372207),(1202,3416411),(1203,544997684231733304),(1204,118211460325577),(1205,103371643597287042329468950),(1206,10469916733),(1207,75264524642109965081100456),(1208,15503745190),(1209,4026990624),(1210,13208413754460270542886),(1211,118211795427475),(1212,614091105974070521880817033383),(1213,16443138194),(1214,126454307012635),(1215,16711983288),(1216,1085489020795371696),(1217,3481969),(1218,123708548317340),(1219,30789479956497),(1220,11745411121),(1221,3383667),(1222,10552186154348875866134),(1223,118211460325511),(1224,522468138336845856),(1225,68917073721255861844885649),(1226,136351656132665),(1227,136347294523422),(1228,828762947891413043),(1229,4280153591239116816464),(1230,114363102060679),(1231,1666398390298755122),(1232,13651135613327402033207),(1233,136351656902713),(1234,8892357580805304344770),(1235,4280058989255642660890),(1236,11585073225236054728730),(1237,13893157003),(1238,100617461899411),(1239,972895730301067417),(1240,1085491220020134095),(1241,131953073455153),(1242,1013424829015400495),(1243,101167351906355),(1244,127008694198473),(1245,68917073721256414755258518),(1246,53332219789341),(1247,8412710711340798935190),(1248,508960090113040416),(1249,1080963428250878096),(1250,8412728726839155589314),(1251,4464621025927824343072),(1252,9187505493132019597506),(1253,1026942225236975816),(1254,9664610383),(1255,136903694680169),(1256,48384350666774),(1257,11745411211),(1258,74961702814824861489430680),(1259,1013428126947156118),(1260,1085491219147604166),(1261,8486326530506415587462),(1262,8892357587952331268290),(1263,136904768684244),(1264,123709555318944),(1265,8412728724089973784721),(1266,11677589535),(1267,10551929440923711389721),(1268,1026944423991386257),(1269,13826023471),(1270,13825605746),(1271,1121528813870317779),(1272,66496823744058005491163275),(1273,53332421525578),(1274,2028466290842674116885172300431366),(1275,1121520016703504534),(1276,175925618802717),(1277,8855450584058294812829),(1278,1121528813870252208),(1279,132505110650929),(1280,124528251687765581851000857),(1281,68917110623752861074866346),(1282,127005874331694),(1283,1044962121573064870),(1284,1558298803491651610),(1285,13960339531),(1286,23576857725373137717116934),(1287,1121530462129618973),(1288,11806956639300933353504),(1289,26296202859679909463449626),(1290,9187564043773922443440),(1291,12987052816778052313120),(1292,284383374390356128959444418741978210379772631227629602),(1293,1121515066753458342),(1294,72846082662024456953004192),(1295,100616656593031),(1296,968375087236817043),(1297,100616455241874),(1298,132506252337354),(1299,15200626076826045120544),(1300,1441218408795824169),(1301,2068998919981883390543564107759622),(1302,886440030384621484793053626398),(1303,12986944727088460570656),(1304,132506252337350),(1305,118761685926023),(1306,1558295504352436253),(1307,72846193360509896198996128),(1308,1121515068766748853),(1309,113813010702471),(1310,8486475169637500305608),(1311,109413756493959),(1312,8855486620552029077654),(1313,13577312604388260962351),(1314,616567892894588977933727752392),(1315,1121520017039089872),(1316,8486331036855224877224),(1317,53330340937759),(1318,136901546647641),(1319,13208413754460270772294),(1320,79172488536113),(1321,1121530463204868153),(1322,9187564043223428407462),(1323,65289410679054060817121425),(1324,8560329705974331482318),(1325,1040455772629557383),(1326,1121530463808970968),(1327,13960339595),(1328,13892198475),(1329,13960339661),(1330,8412728724089839657154),(1331,933921),(1332,1035941169831927838),(1333,1121496924475826311),(1334,1612416770911297606),(1335,1044962122311327951),(1336,2271877479334687806636249575604240),(1337,544988887400505424),(1338,12765561280205473407007),(1339,1121523314298642585),(1340,16174932173),(1341,66498631664601462463430801),(1342,544988887064903712),(1343,136904768725208),(1344,27808651550416138681237526),(1345,321),(1346,10469744698),(1347,1040450275608510671),(1348,1121528814205984976),(1349,53332421574688),(1350,14020228124089300516922),(1351,12803125869021149757472),(1352,63779392602162),(1353,1012661248707141040212998701062),(1354,1842027227269890082),(1355,3813882065300684681442640847924237334619635743),(1356,4462667441651496664702395689869452),(1357,16617114724944771795730637837180223498),(1358,175933739204640),(1359,94012271190042),(1360,127008023109713),(1361,7650680857),(1362,68917073721247615507734673),(1363,564568668108990981562980106393),(1364,123616354679158742884614178),(1365,1121496923670519943),(1366,517964540790104090),(1367,68917073685218818488737937),(1368,12765664862997775466522),(1369,4237277715955412646778460564567175162835099682),(1370,927825088202604561),(1371,132505111232621),(1372,136905372786883),(1373,9187564043225576104141),(1374,1414190210337841178),(1375,14020647011079904788537),(1376,114363102503110),(1377,14020043460559512240179),(1378,127008090284233),(1379,856757873700759480692294336543),(1380,33853944717761840547381292),(1381,7707602885330361681725441530462274),(1382,10551929440373620023313),(1383,8892357580805304238225),(1384,118761685942470),(1385,33853944681719847509622818),(1386,8560329705974331457736),(1387,127558852821063),(1388,13825359889),(1389,208914994790459),(1390,118207567044679),(1391,75264524642109967228846280),(1392,8855450582408893153424),(1393,369),(1394,62129386946608),(1395,9187505488733838868674),(1396,12618117929806504124441),(1397,1085495067505270953),(1398,11745468561),(1399,86441553801713007995387935),(1400,1585320400987529296),(1401,1288077324264357913),(1402,9187505488733100589209),(1403,1121523862913589427),(1404,13651707570480413556766),(1405,9187564043226448634072),(1406,136905372664009),(1407,175929511313440),(1408,1044962121035997319),(1409,175925820325920),(1410,75264229494199290384801945),(1411,175925820260384),(1412,1932092074401251350),(1413,927827290380050463),(1414,136903359135890),(1415,1612416766616059942),(1416,127008023109771),(1417,62126165450784),(1418,1040449725315375251),(1419,127005942538409),(1420,1855549574715605080),(1421,1121523315305160857),(1422,1085497266461343889),(1423,12618090910408166268950),(1424,136903627759817),(1425,11812593707),(1426,4464630028177397710880),(1427,75264044999728158022541457),(1428,32988503212049),(1429,299615645683329272013247643682),(1430,113261911916591),(1431,175929981050912),(1432,14315123789751940145186),(1433,122407096840658888262115334),(1434,8412728729037172129949),(1435,68917073725758914401157277),(1436,1441184319908610073),(1437,14905419600110645796898),(1438,9150404814659709632569),(1439,927841588460568607),(1440,132502896590993),(1441,1035927981598785670),(1442,2878034390304338100230),(1443,109413152407687),(1444,75264524646614667106132162),(1445,132502896558225),(1446,1013430876330262673),(1447,13208337187767973437478),(1448,1085494515534741673),(1449,66496823744058005826723980),(1450,968388282987135111),(1451,50031738830877),(1452,8523269561548874834054),(1453,8486470663288824971398),(1454,1040432681274695830),(1455,873794544776331398),(1456,7933036814229268979851),(1457,968391031765778567),(1458,8892339564757392293904),(1459,8265082711149895884847),(1460,1040455773166624934),(1461,8486326528305781686406),(1462,111829918476942290041921591),(1463,11437499272096421175334),(1464,125908511481958),(1465,62126433763345),(1466,1693419988063158328),(1467,1441184319505956881),(1468,1657439569421631505),(1469,8486511180284925698087),(1470,1121528813870399654),(1471,564568668145920500156685615261),(1472,463919145969901590),(1473,8855364996965891448886),(1474,1116978477548183583),(1475,131951059927119),(1476,9664323642),(1477,123159127523375),(1478,127005875363889),(1479,75264044999732006313238673),(1480,113260167282715),(1481,131951865233435),(1482,98967590600734),(1483,98967590600762),(1484,8412526042313250930856),(1485,65289410570967669760229511),(1486,11745468582),(1487,131948911779867),(1488,1116976276981891161),(1489,65289410557456870878118033),(1490,33853944758281041510465570),(1491,2176940998273362272278),(1492,129757808771242),(1493,12987016787981905813536),(1494,1414162721943052317),(1495,824254949143756935),(1496,2028436574840827119644608366379039),(1497,1085466478122246174),(1498,1040427732398129206),(1499,1121528814205984944),(1500,8412728728487013326993),(1501,856711332602670283501880361034),(1502,6510321694),(1503,1121523315976298665),(1504,123708951314577),(1505,1044953873154768926),(1506,1116976276444995642),(1507,16443400371),(1508,1080981022584717456),(1509,833266547921461338),(1510,101167352152230),(1511,15033630753),(1512,941344690761965702),(1513,103367400792108542871592982),(1514,11812593803),(1515,132506252353583),(1516,343),(1517,596757225045819665082477830289),(1518,13624533158),(1519,114363102257318),(1520,11812593703),(1521,13624541359),(1522,103916131229846),(1523,15033147422),(1524,16175112368),(1525,1008903082950590497),(1526,932357836365152397),(1527,66497856869815823421874316),(1528,1121523862846480534),(1529,1085494518890553551),(1530,8264825944947636297751),(1531,284755528844462385004745580566),(1532,126458200187019),(1533,15828315339213513621526),(1534,2434136767347830231678982132613144),(1535,96768768712870),(1536,968375087236792473),(1537,13651113095330339184727),(1538,124806650757288),(1539,1026919682631073959),(1540,55617339480852335115362330),(1541,945838393240854617),(1542,1116992770998689846),(1543,1013426478417846350),(1544,13872496542763753201720),(1545,75263934278737916188688529),(1546,100617126535303),(1547,136903225057464),(1548,968374535332282392),(1549,3579078225698459222047),(1550,136904701403248),(1551,968375087236792467),(1552,1040432681274720431),(1553,75264192587205291147804856),(1554,1085495068646301872),(1555,1695939),(1556,136904768422068),(1557,511804786775567017320404041085301027045410),(1558,11437499272096421175318),(1559,8117288054694178029595),(1560,79172487995423),(1561,828762948898177171),(1562,124528251687765581783891993),(1563,963870386016215063),(1564,8264825958691867410464),(1565,8412670174545434951874),(1566,100065222246433),(1567,12987052816778589241376),(1568,1121528812326477993),(1569,117657945194519),(1570,12987192428367037726752),(1571,810742502202146832),(1572,32989040082969),(1573,9664610351),(1574,1085495067438088337),(1575,11437373169657520111647),(1576,13825064987),(1577,8892393620597305114769),(1578,1855516035516719129),(1579,94911671369464737698267180),(1580,16711983320),(1581,72543223806133317556904076),(1582,126454038577185),(1583,113252852039711),(1584,14942313113000029519938),(1585,123150671282206),(1586,15052993577442286829634),(1587,123626685103568789487026210),(1589,616566985757479887344309108893),(1590,10847144907794660253719),(1591,12987016787981838319633),(1592,117570471193471488694116358),(1593,1121530462734844057),(1594,136351656124446),(1595,86445796863649464919375904),(1596,11744452651),(1597,517963990832963606),(1598,68917073725751215135105169),(1599,8412728714190879137937),(1600,1085491219751624797),(1601,13024189478963041935386),(1602,1117024661197946937),(1603,117570471175457090184601610),(1604,68917073730263064254103705),(1605,29319808793396580555415574),(1606,18777373921608059924081185396179214370),(1607,79170139275295),(1608,564568668109027014758045581457),(1609,75264524628598618993475744),(1610,13651135613328006242354),(1611,113648177664727395913367582),(1612,11843327642267988451354),(1613,702611573675876394),(1614,1441218405171912736),(1615,131951059410974),(1616,1121528813870227601),(1617,16616688732437931716369072554770653190),(1618,4624921765511848427887129443590280),(1619,75264044999732556740444320),(1620,616563056637867653262143127709),(1621,75264044999732556069077149),(1622,136347495702621),(1623,67133518578307852587661242631723483170),(1624,14942159963120948469778),(1626,1278013),(1627,123709823778905),(1628,12618036865563303231567),(1629,614091105974079552172769075408),(1630,1711431636585504828),(1631,111834013960417611940257874),(1632,8892344067806391935129),(1633,131951059927087),(1634,1080917242319331386),(1635,12765664862997775114269),(1636,1010265461218782103974638534688),(1637,113257348456479),(1638,960756330244685100811729256480),(1639,1121528812259319953),(1640,30225064172451068555624458),(1641,28110403335904291960471558),(1642,12618550336945597931607),(1643,6368924221690545833409223779008552),(1644,1116992772810154000),(1645,131955220676655),(1646,8265136755452319170704),(1647,136904768684089),(1648,136349642858526),(1649,13824901167),(1650,113259361812511),(1651,75264044999724857205956753),(1652,75264524642111067210186946),(1653,116010759012502),(1654,1121528813870317752),(1655,15571148995),(1656,123709890822174),(1657,7674768860558251925640),(1658,83572548034584),(1659,1121530462734835865),(1660,1269895),(1661,100059182260251),(1662,66498483964537087903039633),(1663,55617266144289887205113992),(1664,5387097863744825712671),(1665,65288783476248604570755222),(1666,7674566196924947456136),(1667,824242854582894622),(1668,13208332681419566997542),(1669,75263491412736369298186390),(1670,66498779238544706291048588),(1671,1026919682966642856),(1672,114362497777742),(1673,111829881506892948957519927),(1674,79170877267999),(1675,1657386792527724591),(1676,56825306493165181198278796),(1677,1116976276444995614),(1678,436899195593809951),(1679,1116976276981882938),(1680,10469466139),(1681,125903745441823),(1683,1022435325195247754),(1686,657601420891791393),(1687,1040450275608486038),(1690,963853889651286074),(1691,131948912320545),(1693,126450683093025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400873,get4 s2400873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a620686b70735 0x2db2659cb110319 0x10345634b6d8b8e 0x349608e84b8958f) (w 0x1b45494d29881a 0xb044b34a9391ae 0x2264601886e9a57 0x21be294852310f6)) (q (w 0x300e3a18c950e9d 0x325a64acd150f59 0x1fbc2884c97932e 0x2fea68accab1952) (w 0x1eea5fdc8bf11be 0x3ba698c77502ae 0x34ec45d4d338982 0x1ec11c8ae511ee))) (q (q (w 0x1edc0af888c9a73 0x16ac0034d399a72 0x21b269ec1b9173a 0x34fe2698cb50c82) (w 0x32d469f8b7310e5 0x17a3a2c6570e8a 0x1d1405d839f17da 0x5f412d82f719f2)) (q (w 0x93c12682a5147e 0x2e740028d3d03b2 0x6e411682310006 0x2bdc152405f979e) (w 0x2ee0dc805f058e 0x20e04280830269 0x160450d8a5b06ed 0x8bc12c80830776)))) (q (q (q (w 0x28fc140819b045a 0x6e416382a50506 0x2d2c25381f08107 0xa141408b9d0106) (w 0x6e467c82a50506 0x1d4a041c05f058e 0x1e242358d35174e 0x20c65a8d3f10da)) (q (w 0x8b411886570176 0x96c15480bf179e 0x6e402f82c7054a 0xcba02fc1b91556) (w 0x40c60b85ef087e 0x70447885ab15ea 0x17c16680dd0012 0x9c01681b5037a))) (q (q (w 0x198c44640279556 0x31c4579402d9052 0x20e59c8b310f6e 0x213444a87df1062) (w 0x186434082390ee2 0x5c45f86030072 0x2ee15680858136 0x7c646f83c50fd5)) (q (w 0x96601388291a6a 0x18343d78c7113cd 0x2ce415e856105ce 0x221c3ea8769111a) (w 0x1a32140c0171082 0x1d543af87531526 0x21cc2358a270ed6 0xa0e0fc846308ce))))) (q (q (q (q (w 0x1d7c3a986550d75 0xa0c513876b0eaa 0x7c40fc887308d6 0x26c32b801705f2) (w 0x20a0f8c02700be 0x1dc442688950fbe 0x180c34085610e1e 0x21414081f10107)) (q (w 0x9c32b801704b2 0x17c04d88bf0c32 0x195c05d86030d02 0x2c02042c05f004e) (w 0x1b143b840bb8abe 0x13d20f8c7b7111a 0x96652d80031a4e 0x1edc4398b9f03e1))) (q (q (w 0x26cc5728cc283e3 0x692140c54b0136 0x6f411781f31436 0xa04580852d0ace) (w 0x14b400487ef07da 0x6f61e280bb1602 0x2b920f8c1f10cad 0x2f3c04d81f10472)) (q (w 0xf140de805f004e 0x2ec12c8b010a96 0x25ec53540bb86a2 0x6f600282cd18e6) (w 0x2c0c0f8c8b71185 0x31c230815c84b3 0x316443e889b02ae 0x576416876d0f66)))) (q (q (q (w 0x339a140c005175d 0x1864086898d02ee 0x28ea141c8bf11ae 0x6e411782810b06) (w 0x125c6408094850b 0x1f842d987230b0e 0x2c1c0418231136a 0x186400b800905d6)) (q (w 0x5743018681117e 0xa1404d81bd0cae 0x310c14187a28107 0x195c0ae80090106) (w 0x20e142809b037a 0x20c0a58d150e31 0x6f4004865702ba 0x20c24688488107))) (q (q (w 0xb2c0e08a228107 0x20c02f80050176 0xb24154415d933a 0x17c05d899d02ba) (w 0x244c43f40bb8106 0x12b405d415d8f6a 0xab41b740bb89b6 0x25fc5f48bcf0a0a)) (q (w 0x118457384951112 0xf1404180091092 0x2ca20dec0bb07c2 0x11ac39781c185d6) (w 0x8ea141c6571a6a 0xa0c142c82916ce 0x237c142428387de 0x9c04d8bcf0506)))))) (q (q (q (q (q (w 0x2ec1e281bd00be 0x1a045bb405f8106 0x6f607284f48177 0x17e02f8083010a) (w 0xc1c18182310431 0x9c24a8848810b 0x9e041805f179e 0x242c47c839916a9)) (q (w 0x10bc018834f0012 0x17e06e8b630296 0x29ea041c2c519fd 0x23e405c80ff086e) (w 0x1fe402d820f0112 0x2e41a384a48433 0x6d401a8721005e 0x10bc0418219000e))) (q (q (w 0x243c018805f0db6 0x37401380090296 0xd1c01b837a805f 0xbe0178bce806b) (w 0x264c67881510f21 0x52c33e85150a22 0x1b6c38c848f02c6 0x17e38c80e1006f)) (q (w 0x1b6c0dac9e902c5 0x6d210cc7e50e32 0x1ddc36d85390f22 0x167404a41b58f0e) (w 0x270a141c23b0c9e 0x244446f419b8336 0x177c27242858472 0x25ca164c9730a8e)))) (q (q (q (w 0x1a042f34347996a 0x17f21b7c6ad12a2 0x28621bbc3010b36 0xdee15d82bf0bc2) (w 0x3ba1ccc0dd0501 0x7e436084ff0b32 0x1e3c2cc8c66873f 0x2aa21ddc1cf0ef2)) (q (w 0xf862fe85a504f2 0x2cac21bc271195d 0x31841dd83e10b16 0x178c0e7855718ca) (w 0x1e0c3bc878f11ce 0x1c1437584cb0b8e 0x1c9c37d81f90e2a 0xeec23c837a8777))) (q (q (w 0x1e3c0fc86eb0e2a 0x132c2e387830ef2 0xf8645687988777 0x1c9c37d851b0145) (w 0x1a840fc87051822 0x11e4630895b0da6 0x133c1dd83e108d2 0x1e0c3c784c10996)) (q (w 0x28e3c687990b8e 0x15645958273195d 0x162c2e385e51822 0x1bec2c4868b06f6) (w 0x1c5c07786eb0e2a 0x1de43c781f90e4e 0x7e438285c70f06 0x1e343cc847308f2))))) (q (q (q (q (w 0xe7c58c42738146 0x1e34051827303f2 0x1c5a051c7990b8e 0x1e02139c799196a) (w 0x5e439882450476 0x2de4398439f8296 0x1e143c88bb90a26 0x7e437584bb0bf2)) (q (w 0x131459543bb873e 0x22b42f182bb0f16 0xeec2fe851108c2 0x1c1425d87830ef2) (w 0x9cc1cf81f90e2a 0xe7e3cc85c70146 0x1184288814b068d 0x1e641cf812d115a))) (q (q (w 0x28e13984bb0146 0x4b62898c890a21 0x9ce6038c0516f9 0x17ca1a3c48d0a29) (w 0x30ea1cfc56b15d6 0x12ca1ddc34d16e2 0x1c042ea43e1927a 0x194638446b8fee)) (q (w 0x5dc55244978292 0x129e0bb89cc894b 0x328a256c17714a1 0x31c5c045679672) (w 0x118443a88a30ad7 0xff42878a4713fa 0x22ac3b987b902f6 0x129c3cb89f90582)))) (q (q (q (w 0x8c40a588a70976 0x5ee3b986030d02 0x1a32253c2f9013d 0x151c46f84bd0796) (w 0x22fc3638a2f08ea 0x8d415e80388b33 0x175650e85128b57 0x200444189131065)) (q (w 0x177e3dc87731546 0x312c03c89e910cd 0x177c400889b0f72 0x23b41b680568bc3) (w 0x33440d887509ea 0x45c46b80bf0196 0x1784533888f1136 0x95a065c8830bbe))) (q (q (w 0x41c04780350166 0xcbc2a3803b08c2 0x17402c8423097a 0xf5c2a58c5b0d1a) (w 0x1e5c68b85a302e6 0x21440fd82f10412 0x177c429889b1132 0x1ca44c185610b2e)) (q (w 0x223c11c81f9144e 0x299c4008b13055a 0x34740f740358bc2 0x194401a8191038e) (w 0x158413c888f0e52 0x1b430888831626 0x32c658864b00e6 0x21442cb807910ce))))))) (q (q (q (q (q (q (w 0x22642f08a670472 0x256a01ac7e31002 0x2b9446f842306ce 0x181401a83c511f2) (w 0x1b403988670196 0x8e40fc8a2700f2 0x226442887e30b2e 0x223c40088531136)) (q (w 0x223a01ac5e114ce 0x20ca065c5e10982 0xdf444180cb14ea 0xfbc45f86b9077e) (w 0x20046658035114e 0x32e1be8a08806b 0x1ee440080351861 0x41e4b1881a806b))) (q (q (w 0x8ec4b98231056a 0x71e41982eb006a 0xbb401a8a9f0455 0x20cc3cb87b90216) (w 0x7bc0a5855283df 0xbac39a42579066 0x103c06683b285e3 0x79c178883286cf)) (q (w 0x9fe13f895286db 0xad41d9ca6715fd 0x193c2608882881f 0x2c1c41944f594ce) (w 0x299c2efc1f90cee 0xf141e78d108bc3 0x17e6110853c8bcf 0x17841188be10069)))) (q (q (q (w 0x228c39386d9120e 0xf142da854b13fa 0x1a862f0823109ea 0x13d435083b110cd) (w 0x16d4451854b0bf2 0xf1439386d913fa 0x17e62f0823109ea 0x1a860dc81bb0305)) (q (w 0x1a8440d82b515fd 0x19dc01a8231045a 0x17842fc88ab03f2 0x19dc20745f994ce) (w 0x1a84116440f83f2 0x20cc0e3846a8d43 0x6ec1d9881b055e 0x8b40d3853d1146))) (q (q (w 0x16742cf85e70662 0x178411885f9114e 0x299c01a88990fc6 0x7e433b87270db2) (w 0x1504116446b89ea 0xdb411544f58b6a 0xf7c560453d806a 0x8c4533823a87bf)) (q (w 0xadc08345419066 0x246c455854b11ca 0x123c4e2848d0ee6 0x1504429889b08c2) (w 0xd443a846b111e 0x1d344d88ad8820f 0x223c083850f07fa 0x44c29e410788d6))))) (q (q (q (q (w 0x2b1459a87971066 0x226c08389811106 0x21d4235888f10a6 0x182c3dc41078a82) (w 0x22fc4c98619017e 0x32cc5628b350806 0x22cc1d0850b06a6 0x299c01a88531136)) (q (w 0x150443a846b111e 0x71c45542b7820e 0x299c28a8353891a 0xadc43a846b111e) (w 0x95c5628b368a17 0x214c44d850b0a12 0xadc43a846b111e 0x223c12b8510856f))) (q (q (w 0x1442284c2b708d6 0x299c419823b095a 0x41c453846b111e 0x21d41a98509056e) (w 0x41e235888f14ce 0x71a15bca6510cd 0xbc20e3c8ab14ce 0xccc2038121008a)) (q (w 0x3244e884490676 0x253444188990fc6 0xbac50843338e4e 0x19dc199881b06a7) (w 0xadc0838a6703f2 0x11840e384a10ee6 0xca441988531136 0xade235888f0716)))) (q (q (q (w 0xcce12b84ad0475 0x223c53382b713c2 0x2b3215bc83308d6 0x1ee433b811d0c5a) (w 0x5d4583874d0ee6 0x299c12b84ad02ee 0x101e419846b111e 0xdc4197843b125d)) (q (w 0xbac20385110a2a 0x226c4e4883314ce 0x220c235888f10a6 0x71c45382b7020e) (w 0x299c2a981ee838f 0x7c458341ef9066 0x31c4198a671106 0x12643b981070f72))) (q (q (w 0x223c0e3889b03de 0x89a083c85308d6 0x1dcc1b6854f176a 0xbac3dc88530932) (w 0xd40e381070462 0x223c0f788331136 0x474441410788d6 0x41e41987b9020e)) (q (w 0x214c44d8b3512d9 0x2b620e3c46b111e 0x2a7455b41ef87d6 0x299c25d81c70c02) (w 0xfe41f289ec83e3 0x20ca113c46b111e 0x11ac4478a670666 0x31543dc42b7914e)))))) (q (q (q (q (q (w 0x12640fc82eb0ee6 0x214c44d883304ae 0xcce15b846b111e 0xccc653840f1155) (w 0x11ac4478323044e 0x2d5a113c89b10a6 0x220c3cb870f18f2 0x226c2888b35038e)) (q (w 0x223c533803510a6 0x5d412b433388d6 0x1284419833306db 0x11ac44782b30ee6) (w 0xecc20788ab044e 0x1dca113c1f90cee 0x226c23089251402 0x11ac4478a6710a6))) (q (q (w 0x22ac69587728667 0x214c44d89c9124a 0x41c451846b111e 0x25c16e43b388c2) (w 0x20cc4b6811316ae 0x180c30d8a671132 0x1ee204bc797044e 0x23044b943f98ad6)) (q (w 0x5ec433440794ce 0x161c1ce8601077e 0x165c11882f90b66 0x7e438a84070942) (w 0xadc429889b1392 0x177c235888f0a26 0xdb43b9417b94ce 0xadc2308a671402)))) (q (q (q (w 0x22ac235888f0a26 0x71a0bdc1f902f6 0x7e438783330646 0x26041188a671156) (w 0x1c3a15bc85302f6 0x8c415b849d038e 0x5ec53388531302 0x220a0e3c46b111e)) (q (w 0x229c1d984dd012e 0x223c0bd84bb038e 0x9142ef409788d6 0x229c1d983f30e9a) (w 0x25c235888f14ce 0x21d41fc877282f7 0xfc451b8867124a 0x1434459817b07d6))) (q (q (w 0x214c44d8461012e 0x41c451846b111e 0xff40f7874c812f 0x22c2083c46b111e) (w 0x20cc12b8b030932 0x19dc53388531136 0x25c083851503f2 0x2bf4455846b111e)) (q (w 0x7e438a867703e2 0x223c04b81070a1e 0x15a453f409788d6 0x2c0c59184a6820f) (w 0x8c411f82431066 0x299c01a88990bc2 0x180c30d81f90cee 0xd61138097114e))))) (q (q (q (q (w 0x239a04bc21705ed 0x11843ba80350b8e 0x32ea0bdc48d0ede 0x1dc44ee832b0b1e) (w 0x1d844e2848d02f6 0x1c120bdc4850eda 0xd42e385e303f2 0x152c246877508c2)) (q (w 0x1db43b089c5063e 0x102c31e88d8838f 0x171c1048b2b0c1a 0x131454a868c83df) (w 0x1d5413c81ef01de 0x1c9c37d876b0ebe 0x10da0f7c557039e 0x13142c58b2b0d16))) (q (q (w 0x1d540f785ff0bfa 0x1c542e3876b0ebe 0x73c39386fb03f2 0x1c142f187670aae) (w 0xd42e388ad03f2 0x1d844e2838b08c2 0x1dd40bd85330eda 0x5ee0e38771091a)) (q (w 0x1d620e3c0690ea5 0x2a3c25b41ef80f2 0xbac26488db0226 0x7c617687168227) (w 0x33d2113c32504d1 0x1c5c01a425787fa 0x12ec3ae82eb0eea 0xaec56985fc84d3)))) (q (q (q (w 0x8f412084c70e2a 0x7e438b870f12e6 0xd439787670b8e 0x1444287814b07fa) (w 0x1dd43ae82eb04d2 0x9062cb817b0eaa 0x1d8c1208257148d 0x1cbc5ed81ee84af)) (q (w 0x1d8c3b0876d156a 0x200c3df85690ea6 0x7be120817b04ae 0x89e3b0876d044d) (w 0x52c4d8843b141d 0x1d441fb817b1256 0x26c41f58227166a 0x1d843b6824103de))) (q (q (w 0x10c456841ef82f6 0x3ba113c50f08ae 0x52c49c42418b0e 0x95c12085b284af) (w 0x1d9c01a8afb0eea 0x89c1a48b350ea2 0x1db428785150976 0x5ee3b0817b03de)) (q (w 0x7bc5f981c70ec5 0x5ee0bd83fd0e5e 0x1d420e3c25b1841 0x1cbc60484a50216) (w 0x1d843b68305048a 0x7be3a9817b0ee2 0x89e122815b0475 0xab44a281ef0eb5)))))))) (q (q (q (q (q (q (q (w 0x1d4438c82050216 0x19dc113872f094a 0x1d843b682eb03f2 0xd43a9817b0ee2) (w 0x179417f85a682f7 0x5ee0bd875c83df 0x8161758abf1605 0xe840fa42418976)) (q (w 0x25142578a9083eb 0x95e2e382630e2e 0x12da134c2511899 0x256a15bc3b509fa) (w 0xb6a176c4bd097e 0xbe61318b6f043a 0x20da18fcbc708b5 0xc96188831313b2))) (q (q (w 0xc74195c48d1479 0x136c4e44333862a 0xd261f5892b14c6 0x20c4482827d0e1d) (w 0x1b9438a8ac286db 0x23921cec1f91202 0xece1e685a705fe 0xeca1e6ccf11771)) (q (w 0xece0fc86eb0aae 0xaec15f88b50bb9 0x1a343fb83f78602 0x1e9c37983cc87f3) (w 0x58c3f2814b079b 0x103e0ad8748880f 0x2b4a21bc9190f45 0x88448c446b840e)))) (q (q (q (w 0x1ccc0ab872e893b 0x5a40ad8752894f 0x89c4134169894e 0x10342e388f2894f) (w 0x47417582dc895b 0x131c2c488fe897f 0x46c1c084b889bb 0xd9e08b83668703)) (q (w 0x72413182af19ad 0x14261258bfe89fb 0xc12285cb0f0be5 0x183417382d903fa) (w 0x1a0415882af052a 0x241441842958c36 0x128e2518a5685b3 0x18840708495063d))) (q (q (w 0x107a18fc2cd0c66 0x1fd4396450d95c2 0x190464185008a1f 0x19dc32e8c2c8a03) (w 0x15064d180388a7b 0x22122a7c2631171 0x2b6a2a9c87908d2 0x1c542c3856b8b8e)) (q (w 0x4a409d459d83f2 0xd942d140a5814a 0x33ac22d43658b4a 0x16d61eb8c8c8b4b) (w 0x20422efc1530f41 0x22b44de89a3091e 0x178640e877f08c2 0x1dfc23081671379))))) (q (q (q (q (w 0x5ec0b085e082cf 0x59c408848d091e 0x12841bc45e18efe 0x1aac58f880e86f3) (w 0x1d9423085e7917e 0x177c4de45f98bc2 0xde43bf84611022 0x16da1bcc5e10bf2)) (q (w 0x166c2c3881907e2 0xbd436485fd0462 0x22b217ac9250a96 0x11841bc881d1346) (w 0x59c40887a105ea 0xde440e8c0d0bc6 0x1dfc0fc87050e2a 0x59e2308809102a))) (q (q (w 0x146a17ac06f08f9 0x162c2ad43798c7a 0x17f41bc86dd0c1a 0x1a3c28d437985d6) (w 0x14d41bc82670cb2 0x11141b0899f11e6 0x1bec38a87c11026 0x1c142f181cf0e4e)) (q (w 0x22b415d85c703f2 0x1d92133c0cd08c2 0x2a5438b437990ee 0x1124204868d09b2) (w 0xde41b08267163e 0x123c49287650716 0x205440387c11026 0x13dc0b3812b1012)))) (q (q (q (w 0x73c45f86ab0f42 0x171c0fc87050bc6 0x17f20b3c461115a 0x99e2e386730686) (w 0x176c45681671345 0x30dc2f3416788c2 0x207424684a10eca 0x59e3d0846102ce)) (q (w 0xc021a1c0471561 0x5443d043019506 0x31fc34343618efe 0xd861b08809102a) (w 0xde605c81331921 0x2a9a107c20f05ed 0xec59a805d00fe 0xbde1b08c3c80ff))) (q (q (w 0x174492837901fd 0x1d6c0ab87a086c3 0x5dc63e437985ee 0xe2c0b380348717) (w 0x25ca222c8151012 0x20141bc84d985d6 0x111459f45359346 0x14446548b3e8ab7)) (q (w 0x1e844048815088a 0x2dfc28845b782ce 0x205407b880b0bbf 0x7e42a686eb1012) (w 0x111439c40f79032 0x59c2db881d01ee 0x89c40240f7902e 0x1e8407b81770e72)))))) (q (q (q (q (q (w 0x273c2d340f79032 0x150401c86eb055a 0x26c459f454183f2 0x289440545b78f42) (w 0x20122f0c7a100d2 0x1784407837d14ea 0x1ce43d088bf0d72 0x11140b385b70976)) (q (w 0x156c3d040f781ee 0x9141bc85408ab7 0xf140b3851102ea 0xfac40c83ed0e72) (w 0x20242ad83e5166a 0x26e459b4541902a 0x3dc0b38809102a 0x1e8207bc55b0a82))) (q (q (w 0x20642228739044e 0x15a41694445900a 0xb4e24c8b37073e 0xfac169862b1391) (w 0x202440a84450ab6 0x177c24f8b3485a7 0x205429a8175025a 0xb4e2ad82d31012)) (q (w 0x3c0098d2d1085 0x92c4b744458012 0x2a420ccc199176e 0x2dbc3d14535881a) (w 0x19ec1814541989e 0xa622adc2b50bca 0x329214cc29b18da 0x54c36645b78026)))) (q (q (q (w 0x2d242a841538fae 0x2a2c40745518efa 0xde423081671022 0x102421688f282cf) (w 0x8e2068022885b 0xc9e193852d15a9 0x27d22f0c2cf172d 0x18745b645e788ce)) (q (w 0xc9e29583268bf3 0x33b452e828b04e5 0x2232127c24f0496 0xec446f461d9626) (w 0x188615a83028763 0x1632319cb09117d 0x2bf2170c51b05c2 0x2a420ebcadf03ae))) (q (q (w 0x10344a28aad0bee 0x24c4475458d84c6 0x230c41645f78c42 0xbac416463d8c5a) (w 0x31c31e86770606 0x1db415687cf02ae 0x14c467b897f0b52 0x6840ce8b9510fa)) (q (w 0x14b4491463d8346 0xff426d46418a5e 0x19044308069188e 0x136e0d081a3033a) (w 0x16ec1fc835f149d 0x12dc26388e70816 0x2ea41be86bf0972 0x21143ec852f0a42))))) (q (q (q (q (w 0x68c0ce81a10d2e 0x1b6426d8897113e 0x1c944aa89650e4e 0x7e433b87291306) (w 0x79c01a890104be 0x20b408e82eb0e6a 0x68431e8b9510fa 0x2fa21fcc1a3033a)) (q (w 0xff43cf440b8462 0x1f940ab87470eda 0x6840ce8b950296 0x1e460744db8346) (w 0x1af404d832d1a46 0xd2196c52b0a5a 0xcc41df837d158e 0x218453785430f9e))) (q (q (w 0x25344b2832d00f2 0x1af404d87270e4a 0x14b42958b9507f2 0x21f40d081a3033a) (w 0xab42f88b3c865b 0x1c444998461189e 0x67429685310e4e 0x1f3c40a81a10346)) (q (w 0x6840d1819d14de 0x14b42a281a7065a 0x47437843f98a56 0x21f4416803505d6) (w 0xfe419385a9167a 0x20540d081a3033a 0x14b41968545034e 0x14b42958ad70a56)))) (q (q (q (w 0x2fc4eb830e864f 0x6742d48b3d053a 0xc3e40a81a10346 0x68c156897f1679) (w 0x31620cec1a1033a 0x180a030c0610942 0xc9c44941a18cce 0x102c26d87dc8347)) (q (w 0xc9e030889f102a 0xc9c44b89750345 0xc3c19887270db2 0x6740d08c4f10e2) (w 0xcb440a8061113e 0x67424e882c80c3 0xcb40fc867700c2 0xab460440618f66))) (q (q (w 0x6864988306833b 0x8c4030842f0475 0x2f320d1c82d17d2 0x11a44e3430f855a) (w 0x3941404327856a 0x21f2196c05701cb 0x18444482830982 0x10bc0d18897105a)) (q (w 0x34b43eb406180c2 0xfe605584208347 0x140a205c8e90899 0xe2433a43e187c2) (w 0xfe405584511092 0x10861fc84550786 0x52217c11d0d69 0x21241e180670712))))))) (q (q (q (q (q (q (w 0x1276055842108a2 0x1cec217c42f1185 0x10d409344db8e86 0x12ec5dd813d02fa) (w 0xc5425c84b3021a 0x5f62718061080a 0x52415e80650acd 0x180c34088fb060e)) (q (w 0x21ec3b3882705ce 0xb8c0be883d0fa2 0x5a4387417d82d2 0x136c1e0804f02fa) (w 0x154029822b0462 0x1144424831516be 0x5a424e809b0156 0x10841e1837d01c2))) (q (q (w 0xdaa0bec0bf080a 0x2d7c1f7809b1626 0x212418a82ad0782 0x1d5c0ab80ab08a2) (w 0x114442484210156 0x2f3a1b5c17d01c2 0x2c4c41844218a2a 0x18ec005861c893b)) (q (w 0x2c4404d8bcf0866 0xfb447c83ef07d2 0x212418a83c1045e 0xa8415680e108a2) (w 0x154030836b02fa 0x61a005c3c306d6 0x1144424800b1356 0x2e1fc80ab062a)))) (q (q (q (w 0x13e0278053026d 0x14e43c842f1051 0x195c19884050c65 0x2e0058455017e) (w 0xf8202ac17313e1 0x26741e183c506fa 0x5f6260802b8056 0x1ebc3d68bbd0055)) (q (w 0x130420b87c68057 0x37c33a87d70fa6 0xfe40558405017e 0x1d9c23d88268543) (w 0x133c41e87d110f6 0x235c32788df02fa 0x2fc0298017017e 0xf0c1be898f078a))) (q (q (w 0xa84073802b08aa 0x10141fc80ab0016 0xe6c17186688057 0x1f1c026811d04c6) (w 0x1f5c3e981530982 0x10d420280df0cea 0x10c401583790296 0xd4228845515a2)) (q (w 0x2f3c055800b07f2 0xfe422a89ab0056 0x14e68086748057 0x13e0a5804f0db5) (w 0x26c59e814b10a9 0x14c31d85110c06 0x6540cb818d0f86 0x2ac05f81890326))))) (q (q (q (q (w 0xfac1f684510016 0x10cc1e183e51396 0xc5401583c1024e 0x14e03083f908aa) (w 0x2da2055cbdd0785 0x5a438641538afa 0x7e433b83ed136a 0x2ac04d8153148a)) (q (w 0xfac219805301be 0xf041e183e5024e 0x115400583150ff6 0x26ac030802b07f2) (w 0x23ba005c3f908aa 0xae03084530912 0x107a029c0610949 0x18419740ab8652))) (q (q (w 0x54e03088ce824f 0x242a0bec0611375 0x1844e2418d80c2 0x6560308a028327) (w 0x23ba0cbc06113b9 0x18452242a180c2 0xdae03089c8865f 0x421f0c0611249)) (q (w 0x184003401180c2 0xf960308afa800f 0x22ca1fcc06115cd 0x18457a441780c2) (w 0x11460308b48885f 0x23b2229c061166d 0x1843e4445580c2 0x129603089e288f7)))) (q (q (q (w 0x2e6226dc0611349 0x1844bc44e380c2 0x14ae03089be8a43 0x2ee2296c0611951) (w 0x184655452f80c2 0x15160308c7e8a63 0x2cd224dc0610935 0x18448f456780c2)) (q (w 0x16a603086d68afb 0x6922ddc061159d 0x1843ce41a580c2 0x126603084988be3) (w 0x343a30ec06113d1 0x18447c463d80c2 0x19660308b8e8c83 0x1df2334c061164d))) (q (q (w 0x184611468780c2 0x1a3e030872a8d17 0x2aba34bc06119cd 0x18431546b580c2) (w 0x1afe0308ce88c57 0x4b2139c06104e5 0x184649412d80c2 0xf3603083cc8d8b)) (q (w 0x31aa364c061194d 0x18403f46cd80c2 0xd86030836080ff 0x177a1c5c0610715) (w 0x1842db45df80c2 0x154603085508b6f 0xc12030c061049d 0x2c697424f993e)))))) (q (q (q (q (q (w 0x1b761fc86d7950e 0x13f458346f19576 0x349227ec2eb1606 0xc2e3d2830d0616) (w 0x1b5a0ffc1ff0c8d 0x1ae4185430d891a 0xf7c0c9430b917e 0x207c185883c87bf)) (q (w 0x191e23082048617 0x349c2f482ad16b9 0x281c23089ab0a96 0x6ec5b4834d0dae) (w 0x1a044c483068bd3 0x1b5c24282a08de7 0x22dc18142a1869a 0x2bcc42c44858292))) (q (q (w 0x56c01c47018ec6 0x175c093470d848a 0x1c6402981688e23 0x263a391cbcf0e43) (w 0x18d443c472b87de 0x14aa396c5471052 0x112226fc4df0862 0x55c3b0452b884e)) (q (w 0x327c1e947318f4e 0x5bc0d0843c87a7 0x5860b087e88343 0xc2c03b80710c09) (w 0x1d2605f84548e8b 0xc2c2cc85ab0c25 0x45c00f8a2a8b33 0x235c31984670086)))) (q (q (q (w 0x16ae185840d18f6 0x12e402188dd0d09 0x11b423289f50966 0x1f6a342c30b081a) (w 0x5fe0bf81851a12 0x2a6a0c2c19d12e5 0x30cc5e6419d8616 0xa6c31881488e9b)) (q (w 0x57c2a2888c8537 0x18c63db884f0e96 0x5d437681df0201 0x1b9a0efc0b3091e) (w 0xe44023820b0c1e 0x4bc300809d0036 0x25540a48a35096e 0x19e431686b30c52))) (q (q (w 0x4be18584c90cee 0x20c41b6821f0e69 0x86c4ed420b85b2 0xc0c0e4809e85b3) (w 0x27e340861b060a 0x2e9a1b6c3b113a1 0x1fc1b043b181aa 0xd8629e87e880ff)) (q (w 0x177c096849f0acd 0xbac0c2449f82ea 0x2e7c131829a8a7b 0x189400c45df9062) (w 0x1ab4031868111f6 0xf72312c30b163e 0x321c34f806f00c6 0xc2c25e82ed0d12))))) (q (q (q (q (w 0x18a6185871287bb 0x1842307c30b0c1d 0xc2c4ad46118616 0x1a36185868c8d13) (w 0x181218dc30b0635 0xc2c30446058616 0x1a7e18588c48c13 0x2a5a356c30b0dfd)) (q (w 0xc2c59946e78616 0x12e185804a8dff 0x2b2232ac30b0ca9 0xc2c61547138616) (w 0x1d5e1858c608ea3 0xcd23acc30b18c9 0xc2c64343358616 0x1d8e1858c708ebf))) (q (q (w 0x2aca266c30b0999 0xc2c565476d8616 0x47e185811e8ee7 0x174223ac30b08e9) (w 0xc2c12e45d18616 0x66185801884bb 0xf6a3bcc30b1761 0xc2c5fe43db8616)) (q (w 0x1aee18586ba8efb 0x16d23c1c30b0ff9 0xc2c66445b58616 0xdee185837a8f0b) (w 0x125a000c30b0001 0xc2c17644978616 0xfde18583f685db 0x72a133c30b04cd)))) (q (q (q (w 0x1b3436241cb8666 0x5560aa86248617 0x70639981c10f45 0x189600d80cd0c21) (w 0x1b36487874702c5 0x1c623a3c10b0e69 0x52c36d81630d6a 0x3544a786e88d6b)) (q (w 0x259c56e89748f0f 0x1e360dd8a548f13 0x1e3e1ae8393084d 0x24623c8cc9f086d) (w 0x346c67088e513fe 0x1e5e0fc86770f76 0x1cba0f2c1e50f55 0x1bfc413472f818e))) (q (q (w 0x52415e82f30322 0x20ac3e287a30eba 0x1c3c01c82790476 0x8c400b860311f6) (w 0xa0406e80bf045a 0xab418c40178372 0x55c3ae891911c2 0x10da13cc1f90cee)) (q (w 0x7e433b827919c2 0x52c0b487190d2e 0x8bc0f38009002e 0xa0406e822d0462) (w 0x2e4c10540178372 0xb6c02482dc8373 0x22342a287708093 0x9f43a5815f02ae))))))))) (q (q (q (q (q (q (q (q (w 0xc12105c7b7109e 0x115432b42799932 0x284c140c0bf04fb 0x2e7c41882630bbe) (w 0xc660228648857b 0x9ca2efc2cd0201 0xa652e80290bae 0x1c2a354c4c10d51)) (q (w 0x12ec556470b8626 0x185c24780e68f3b 0x2fc5e940e792be 0x1f1c08e82f08f4b) (w 0x6243d387d303ce 0x2d7404d41898026 0x11842a58bc285e3 0x27045728709055a))) (q (q (w 0x16fa384c1f90072 0x157c50a45378a6e 0x9fc5ae47b39572 0x26a4490862084ff) (w 0x1f260e685e48f87 0x1b9402384131419 0x1ae43e581391412 0x1d40004413917e)) (q (w 0x13ba000c06f0c6a 0xbb21eec8d707ba 0xed400f835f0c0a 0xed603781170962) (w 0xf1c1e583cf07b9 0x29c21eec8bf0d72 0x245417282e7038a 0x26a0e2c6210fba)))) (q (q (q (w 0xb8c4a247cf9716 0x1f66124890e8faf 0x1f8e06f80310511 0x28a3f2c71700f5) (w 0x1fae2ed87170992 0x1e52073c01301cd 0xac36b40a38146 0x37c5cd402b88aa)) (q (w 0xe9404347958926 0xd2c37b4087811e 0x17402d8127000e 0x1454487408f8012) (w 0x159a1a5c14b0f7a 0x2f3c0b485170066 0xce004814b0696 0x1e521a5c14b0841))) (q (q (w 0x2428b85670266 0x3fc05c808e8267 0x243c01887e3020a 0xcc1a580df0266) (w 0x145436d40338296 0x222a019c14b0066 0xc4679408f9a76 0x123c0a986db121e)) (q (w 0x1c8c01980090296 0x159c28840338012 0x5a44878163091e 0xcc1ba80090296) (w 0x4ce0298718820b 0x240828031179e 0xd2e0048720820b 0x8b411781d90c79))))) (q (q (q (q (w 0x159c20f800c83b3 0x2400280b90a22 0xd2c24780df01fe 0x1442006c1050296) (w 0xa2407f800d017a 0x52c1a580df091e 0x49a006c105000a 0x1412a8a330156)) (q (w 0x52c06f80ff0172 0x3436d8bcf020a 0x83c04340ab8012 0x52c0948137016e) (w 0x243c1d286db020a 0x1401984170006 0x2f3c00480ab02a6 0x54c1d280a5001a))) (q (q (w 0x2f3c36d80ab082e 0xc0048033001a 0x2dc10740038296 0x3602c80550276) (w 0xfa019c4610dad 0xfe044808d03b6 0x1452043c2eb0e2d 0x2d0404d40a58296)) (q (w 0x2f600780528157 0x1e8a06fcd211289 0x37c07fc78102a2 0xd465a805f06f2) (w 0x37a05ec0bd00bf 0x257416a4105996a 0x110425281930d2e 0x4a61f980030296)))) (q (q (q (w 0x4a4398848f0c2d 0xc07380528253 0x17e05e805f0252 0x36c37681df17a1) (w 0x2f624780030296 0x5633a815b0029 0x52c073c9e10805 0x153a094c91d091e)) (q (w 0xd409dc94505f6 0x1cec08e8129017e 0x3c24c8c9502b6 0x58c00180bd002a) (w 0x1eea094c05f02d2 0x12ec0fa835b0ba2 0x1e8c4f085110806 0x52c09487b10f36))) (q (q (w 0x3c24c874b091e 0x58c00180bd002a 0x39a094c05f02d2 0x4a41bc80e1123a) (w 0x2f400a800f0932 0x17c0b48163091e 0x107a02fc0030296 0xca41d083a516a6)) (q (w 0x2e402a81a281cf 0x39c09384df12ba 0x243c36d80030296 0x2f9a02acbcf01c2) (w 0x27bc03d871700f2 0xca449d83ff0136 0x2bc0d1841f00a2 0x1cfc175803500aa)))))) (q (q (q (q (q (w 0xc1ab831108b2 0x146227805f06d2 0xbfc26287d507ed 0x139434086eb0e2a) (w 0x180c0fc88ad0e2e 0xbac2e3820b0766 0x12542dd807b006a 0x14422d84610912)) (q (w 0x1cfc4878bcf01c2 0xc4402f84590956 0x1ec12b803480a3 0x95a02acbcf092a) (w 0x12ac39f803505d6 0x1644014412986f2 0xa61d1812707fe 0xa2c026820f176d))) (q (q (w 0x29fc2f580b90162 0x2f3c0a589df124e 0x153a058c05f0db6 0x157c3188ae505fe) (w 0x36c01a80b10a96 0x1ec01483c5017e 0xde417580550252 0xd5c39f84ab00a2)) (q (w 0x243c18883690006 0xa602f8bcf0db6 0x2c607380af083d 0x116c4f783ff0652) (w 0x52c094807b0052 0xc1ab86db179e 0xde4175805506d2 0x17c39f84ab00a2)))) (q (q (q (w 0x52c058845e8053 0x2f3c0a984890db6 0xc041188bea80a3 0xde402682b505c6) (w 0x3e407080db01ea 0xa436d814b00a2 0xe9420b849500f6 0x14602f8bcf02a6)) (q (w 0x2fc2188c2f0275 0xd40a5845d08ae 0x14456840558172 0x154014805f088a) (w 0x1b6c00181a300b2 0x26bc1bc873f121e 0x2f3c014844500a2 0x36c22e405580be))) (q (q (w 0x2f3c014805100aa 0x1742014c05f088a 0x153447284fb08f2 0x1ec403d805718ea) (w 0x23c69b815f0f36 0x13942e2863a80a3 0x12ac001805105d6 0x3842ef40518dae)) (q (w 0xbac01a894505ee 0x47436d80b90296 0xd7c4ba4055979e 0x89435881a70902) (w 0x239413b81e70fee 0xbf417f89010e6a 0x26c2d381ef0462 0x15403d8d391176))))) (q (q (q (q (w 0x1c9c37587050db2 0x1ebc446811d03f2 0x23c02887d5110e 0x19040a984230dae) (w 0x3ac1f183ef07d2 0x243c39f84ab088a 0xa41e28441179e 0x54007849e80a3)) (q (w 0xfb40b48163017a 0xa6001802900a2 0x52c0b4879f121d 0x15601480a480a3) (w 0x17e2b7857b1681 0x25d40d3802917bd 0xf04198805f0416 0x14439386d9077e))) (q (q (w 0x154047807b0052 0x29605489da80bf 0xab40d58b6f0069 0x2cc052810106f2) (w 0x26c001814b01b6 0x2c652f81a2814b 0x180c333805f014a 0x1cfc36d80290006)) (q (w 0x68a02fc055011e 0xc8c01d8d050b6e 0x15436d805f014b 0xa402880030296) (w 0x2f6463812680bf 0x14422284930912 0x17e02f848f0052 0x17c5e787310265)))) (q (q (q (w 0xfa028c02900a2 0xfe245819300ba 0x17e5e787310e41 0x17c014814b0f3d) (w 0xc0a580a481cf 0x29648786db0052 0x26bc20289a106f1 0xc0528357147a)) (q (w 0x14439286f900be 0x146073873f00f6 0x124c473856f0c61 0x15ac2c3805108c2) (w 0x1b6c02f80290b8e 0x7e438a807b0e7e 0x14601a80e7011e 0x4042c982cf0021))) (q (q (w 0x125406d80b312ee 0x2c842788ccf0162 0x111448786db0006 0x52c1a38bcf092a) (w 0xab42a7837880bf 0x22c2f980bf01c2 0xec56885b70aaa 0x17c40187bf0646)) (q (w 0x243c36d8003006a 0x52c1a38bcf092a 0x2c34496892680bf 0x3841bc854f055a) (w 0x1254001808b017e 0x2d6c5d1841c814b 0x29406d80b312ee 0x125448786db0006))))))) (q (q (q (q (q (q (w 0x2bc67e40a5979e 0x2cc4bb845b024e 0x2c8405880e781b6 0x243c36d8003014a) (w 0x17c5e78495088a 0x1440a583470e7e 0x83c04640518052 0x23602c804d00bf)) (q (w 0x17a028c0510069 0x4040578135050e 0x36c014814b08b6 0x21c03d40a58166) (w 0x17401a80a5092a 0x4c2b381270e7e 0x2e8a052c4bb12ee 0xadc5c540b18926))) (q (q (w 0x3ae45f869d0d72 0x254c07ac94506f1 0xea41be80eb0136 0x116419880350b3a) (w 0x1cfc255807b08be 0x2bc0568b1505c6 0x4fc24784950212 0x29402e80e7026e)) (q (w 0xa40a580b1024e 0x1444bb80db0026 0xf437640a58166 0x243c24781df13ae) (w 0x36c001814b014a 0x3d201bc0db006e 0x4743f28a7f160a 0x1cfc17584bb0956)))) (q (q (q (w 0x29602a8051006a 0x173c11c82430c91 0x139457288e10406 0x2c141bc8263012a) (w 0xbac25d8a7f0a96 0x1afc69b86ef0f62 0x2943d7871700f6 0x104255873f05d6)) (q (w 0x12ec00180370346 0x20ec36b8035158a 0x10602a80510882 0x107c68280f308b5) (w 0xa1c04640518172 0x107c05c8101009a 0xa40a580e108b6 0x1540d1890f0db6))) (q (q (w 0x2360208003006e 0x4dc02681090fad 0x1cfc014814b00a2 0xc01b81a300b2) (w 0x10402a890f0db6 0x26a020c08d06f2 0x10401a405184a2 0x1b6c0a58a988083)) (q (w 0x12ec043408d921e 0xd4247849500f6 0x16439f8029011a 0x1b6c00180370346) (w 0x21e020848f121e 0x25540b2800d0121 0x243c36d814b0e4a 0x16402783a8801b))))) (q (q (q (q (w 0x32027c90f0db6 0xd42ce804f0262 0x21c171808901f6 0x68c093807b00b2) (w 0x1b6c487873f088a 0x123c2448493092a 0xc0a580370082 0xfc02a400d8052)) (q (w 0x2f3c398871902d2 0xc0a58029001a 0x3620289f28007 0x31d2014c3770bc9) (w 0x1ab201bccd902b6 0xb2413d83cb0856 0x1b7c5458cbd073a 0x255448682eb0982))) (q (q (w 0xfe0fc86770e4a 0x8040f4829305b5 0xabc17d87450c1a 0x1b92020c6530562) (w 0x1412027c8d70c2a 0x1d6435d844b06ba 0x18fc19f4055899e 0x1d432a40878d12)) (q (w 0xab4198850a8113 0x2fc005829d08ae 0x236116809a8017 0x26a048c24b0135) (w 0xbac59240a58366 0x10c1c9852a815f 0x151c355835d003e 0x21e445f89d111ae)))) (q (q (q (w 0x31ec3e8887b17f6 0x217c3e5878e8163 0x7c1b6854711be 0x1aac22488d70086) (w 0x184402a40eb917e 0x12bc3e8887b10f2 0x28402186c70e5a 0x112c00f88d70892)) (q (w 0x112a050c8bf0d56 0x2e04355885d01d6 0xdb444540eb917e 0x209a075c0eb10c6) (w 0x2d4413940f38d52 0x8c31f82ec81eb 0x237c355869506ba 0x1eb2011c8bf0a8e))) (q (q (w 0x1eac3da87a905ae 0x3ac53489d081f3 0x3ee079882881d7 0x32e2094cc410135) (w 0x1a6c46e83cb05ea 0x151c46f80d3129a 0xce45c087270e52 0x2d7413f81d88263)) (q (w 0x233443c41338376 0x4de1678d02826b 0x9a20a9c16b0ae1 0x237437341658abe) (w 0x5ae5d583cf0672 0x64e41388251515 0x18143c182ed0879 0x7665f382828367)))))) (q (q (q (q (q (w 0x16ac48686250d75 0x4c440540238046 0x35440980d50f82 0x218c4e088a083b7) (w 0x1b640bf813083bf 0x76c0ef41318e4e 0x129c3a140eb81d6 0x19dc27e41db8f5a)) (q (w 0x77e392866d03f2 0x1dfa0fac6090d21 0x806169880f198e 0x145a101c66303bd) (w 0x18cc23081410f3a 0x22fc355814b0d2a 0x159c28b420f881a 0x1f0c169877e844b))) (q (q (w 0x130a116c2eb0d4a 0xd0c011424b8b8e 0x22fc35c881119f6 0x103439286f9014e) (w 0x1ba42d5813484ab 0x21bc053825501aa 0x22fc39286190df2 0x109a12ac765081a)) (q (w 0xa74282835d004a 0x1974363844b09e6 0x19fc1b784cf0232 0x32742fb84850cee) (w 0x20a2012c2b505d6 0x11a401242578476 0x27e119809e804b 0x9a632783af096d)))) (q (q (q (w 0x58213bc0bf0265 0x9dc46b41618582 0x118407085a484ef 0x64c2608a8b1872) (w 0x4d40dd811d106a 0x2e3411d419384ee 0x1f220c9c193104e 0x2cbc01c8a1705e6)) (q (w 0x265441a86210b8e 0x4d408e8cfb0f8a 0x180c34088bf0d8e 0x9a213fc1f90e0a) (w 0x327440842698982 0x9fc13488291122 0x1c944b285970a66 0x9fe0c986030d02))) (q (q (w 0x203c13180690389 0x1f4443d8827110a 0x1a042cb819304fe 0x64e10d86030cce) (w 0x15ac2568abd05c1 0x103408e84b906fe 0x1d04255873f00f6 0x165c29981930006)) (q (w 0x1c944aa89650cda 0x716239868c8327 0x64e01a819313c9 0x73213fc0530cad) (w 0x22b42f282f308fe 0x1d7410a89730072 0x171c0fc87050f8a 0x32d454641cd906a))))) (q (q (q (q (w 0x255459781cd0932 0x20d430187250d02 0x64c2cb85331042 0x207417589a8850f) (w 0x7244098cd08513 0x37c64d897304be 0x19b465a86f50e1e 0x327416942938e4a)) (q (w 0x7e433b80790526 0x26c099828900de 0x1c9403c80bf0cda 0x64c143811d0c6a) (w 0x12ec23084ec850f 0x144c28a89650d56 0x1b341fe8725117e 0xa1c0a580030e82))) (q (q (w 0x2fc15542878326 0xa1e14380348527 0x22e448484990189 0x20fc4078263056a) (w 0x3163018681104e 0x43424c871d1605 0x1a04413883f04ee 0x1d9a14ec9e50c06)) (q (w 0x20fc28381570932 0xaac14e80c48557 0x434149860a818b 0xade1568b02853b) (w 0xa1c44280c50069 0x33ac60540c58326 0x12fc15681c68327 0x230c317866d04b2)))) (q (q (q (w 0x96617587c2838f 0x4741758293038d 0x2e841608b24838f 0x62a143c8850ece) (w 0x2f2c1cc8c210e9a 0xa720c5c1bb107e 0x18b44aa82670256 0x19dc33c847f08ee)) (q (w 0xa1c1608b03128e 0x171c175818b0ece 0x209c43d81bb0a12 0xaac255418b910a) (w 0x2ac40538cd28527 0x195c2068aad019a 0x2fc036807308aa 0x1c9431a86b90df2))) (q (q (w 0xefa14ec11d117e 0x29c1be802316ca 0x195c437840d1562 0x2fc036806708aa) (w 0x1c9431a89650df2 0x26a164c11d0a66 0x314413b82d598be 0x17a441242e1818a)) (q (w 0x47409a88351516 0xbb60fc870504ee 0xe5423982090e25 0x2a2c6998cbd06c6) (w 0x20d441485c70dbe 0x2554176809b0592 0xb8406285970e4a 0x20d459781cc8413)))))))) (q (q (q (q (q (q (w 0x9dc086811d093e 0x180c34085970a66 0x1cec30e875c839b 0x20d40338ae90593) (w 0x26c14e88bf0d56 0x2fcc32b840d039a 0xb840628209064a 0x8260198656839b)) (q (w 0x208c4348c9d1015 0x20d44ca88ac853b 0xbb63a4863485c3 0xbd636b846105c2) (w 0x2bbc3c0849f1789 0xc941008a3509e6 0xbd432b8255081a 0x18643558681053a))) (q (q (w 0x1c9445f860312ca 0x7360628533039a 0x26a100c6a70781 0xa7648981c7838e) (w 0x18644618aef0501 0x47440e82890ce2 0x7360e680348503 0xa260868cb50909)) (q (w 0x2fcc43c802b050d 0x2c1c33d85e2850f 0x16cc2d682310a96 0x27fc2f142f58b8e) (w 0x1c6c34088cb160e 0xbd42c385fd0e3e 0x154c17ac5c705d6 0xbac44282870cae)))) (q (q (q (w 0x2ec36542f7904e 0xf141f78c3f0e86 0x26c442887905ee 0x209c17582870cae) (w 0x1d9c30e84d08177 0x2ec1f582f508e2 0xbac44282870cae 0x2ee0c5809b104e)) (q (w 0x27e301809f0475 0x31442d80bb0069 0xcc43540bb839a 0x216c1758949164a) (w 0x203c15a8827018a 0xce0e688850176 0x28c443c8aa10a09 0x62e36b834d08c2))) (q (q (w 0x28c435183310831 0x45400e88790caa 0x21ac3748c4f004a 0x2544363818b0cae) (w 0x19dc33f862d0cba 0x203c15a8033193a 0x216c41388850176 0x3140e687d110f6)) (q (w 0x116424c8b0a804b 0x1d72019c3c9106e 0x3a205dc73f0932 0x1c1438986b3098e) (w 0x314c2a58b750e0e 0x440fd859104a6 0x119408082ad058a 0x171c2cb846108da))))) (q (q (q (q (w 0x68c059820101b2 0xfbc1a8814b06b2 0x6dc0018741081a 0x3a6175807b179e) (w 0x474074849913a9 0xc0a581570176 0x1b341f783b90526 0x9406280330432)) (q (w 0xbac12540bb806a 0x1d0439f807b026a 0x31a2074c15f0006 0x144c698875d0976) (w 0x52c0ab80e90c3a 0xfbc14980030e82 0xde406280330d9a 0x9601a80250176))) (q (q (w 0x1a7404d83b504ed 0x270445f82850c9e 0x20d44148831079e 0x209c41587c51046) (w 0x31613b809a8177 0x6ec0c940e980f2 0x2e8404d865701c2 0xf3c4e0828514fa)) (q (w 0x216c442888110f2 0x62e03c81c68203 0x9405d829d0201 0x20c41e786de8177) (w 0x1832080c8231052 0xb9402282430ebe 0x23243bc863505ce 0x207445482631202)))) (q (q (q (w 0x64e08e889d0fce 0x39c20f84350099 0x1360b9845b158a 0x47445f86b904d1) (w 0x21a412c880a81cf 0x40408e80e7036f 0x972073c0250176 0x3443ee806f0486)) (q (w 0x98c3e1829b05ce 0x1f544438891111a 0x39c42e881112ae 0x2ec0128101023a) (w 0x2fc171804c81a3 0x242432b87430976 0x11845d088b912e6 0xc9c34082450c9e))) (q (q (w 0xf3c4e08263056a 0x21e440786030fba 0x216c41388851102 0x9405d80d1107e) (w 0x16fc28c8152809b 0xa4403c80010136 0x2cbc0a380e9022e 0x1a0437c80e90b8e)) (q (w 0x208c41a86030e4a 0x614e80250f8a 0xd0407784b111ad 0x167c2cd86290ebe) (w 0x64430686930aae 0xbbc54a84dd0bca 0x1c1403782e10b8e 0x25cc34e823f0486)))))) (q (q (q (q (q (w 0x20c445f87dd03f2 0x208c41a8805132a 0x206205dc82b0f8a 0x405d811d04b2) (w 0x1faa068c533004a 0x344175894501ee 0x405d811d0326 0x6dc2998025009a)) (q (w 0x14cc00080bb023a 0xd4c4134001804a 0x13630186811102 0x1a040268c9d101d) (w 0x441388850c06 0x347c00c4001804a 0x195c015875d042a 0x20ac1d585330b56))) (q (q (w 0x22fc30c86230f8a 0x46c0a386030d02 0x115401186568033 0x235c04d80bf00da) (w 0xeac299801904ee 0x6641487c51056 0x6ec4b1819b1799 0x19c386809b055a)) (q (w 0x24ea011c8310e76 0xae5e081530b02 0x26c589861d0429 0x6441880230056) (w 0x660008025104e 0x118423486d70cad 0x180c34083528047 0x2ee0bb8b4c809b)))) (q (q (q (w 0x2202068c29d0031 0x9400c80d1009a 0x206464282bc8033 0x34600c8001004a) (w 0x20d44ca89c71051 0x95436b846105da 0x6400083ab0a66 0x8244e340e781a2)) (q (w 0x21e44078327056a 0x9407388851102 0x20d2073c0190002 0xd341ef40ef8502) (w 0x12ec05d40f78dae 0x3543c38a81021a 0xdf41988657081a 0xfb45e083c10542))) (q (q (w 0x20144ca870d0e76 0x400c80e701a2 0x195c206822c8177 0x3bc05d811d0542) (w 0x2ee07380190002 0xad4150886b1291 0x2ec4138885101e 0x6000801901ce)) (q (w 0x6600080250415 0x10b405f819d0c65 0x1d040a98519197e 0x1f543e780bb8006) (w 0x4ea068c15f110e 0xdfc068837901aa 0x1be41b384b90702 0x1c9455686ab0d72))))) (w 0x12ac09a840d117e 0x1d0401284590e7e 0x346000800302be 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019708898672671),(1,1761313),(3,98967590600839),(5,59489240974911546821687636308655530022),(6,116004987035722),(8,98967590600851),(10,657604719695413281),(11,123707340480647),(12,1117019708899328031),(17,1040445321497026649),(18,136355616972831),(19,136903090692231),(20,940948080690393990574039859256),(21,614090803558134679882155024529),(22,1080987062314065952),(23,1008920128266493985),(25,1085480765128712223),(26,114),(27,1116992772810154017),(28,3758489632),(30,896308694488260742),(31,3579078221300412710938),(32,589421233734336549391709442841101262397458),(36,1414163272303001611),(37,19109721485375914416294164928947044384),(38,1040432126820311072),(39,65289926773522866186215450),(40,132503030603822),(41,1013428126678753425),(42,8276094731444385803449840840212502),(43,9150666050926625734753),(47,7674696813959531602060),(48,9187564043225642967215),(53,13825605679),(61,136354475212833),(63,557131656484337686070839877773),(65,55315034689386229911437448),(66,96722773211589328304013344),(67,252569994259112268749202841606),(68,15089792469102850465819),(69,8486470661086043586694),(70,11812519982),(71,126458870415393),(72,132503030833198),(74,7248511035),(75,1121528813870096564),(77,1425454),(79,282280554316432099319497441312),(80,8264537709619991273494),(81,1117024659453141020),(82,1121523314097201198),(83,203417369329699),(84,118761685672083),(85,132502560841774),(87,4464630028177330602016),(88,554661819374347247366963453974),(93,18581741551931537688568146104773568667428946214075494922600458),(94,954876933879382161),(98,8523219946076536823834),(101,1558357078010716186),(104,9150625515232987865119),(111,702624767815409719),(114,118209782341767),(116,8523219964218478682138),(117,326709292092749578780713339725052121448479),(120,132506252337312),(121,34760196378635488282804246),(122,75264524642084675843883178),(123,1040455223410811074),(124,8486466157484066930718),(125,67704089045920786837405718),(126,55616380669045303061651592),(127,10469457953),(130,85769624969271),(131,1121528813199229129),(134,10469236763),(137,72845454887184322930147357),(143,14942272559708702466054),(146,8117378128336596975764),(147,116561924391106),(148,1121528812326428718),(150,8302025738899793641625),(151,6510930808846262289930285534650394),(152,38217637610966626105426624176464330783),(153,127005875363990),(154,123151745015835),(155,75263602079690012673384598),(156,113256207982670),(157,4243016879569996300310),(164,1288047087694594070),(166,10551929455767118389273),(167,123155772473377),(169,9150666051479267631279),(170,156546505979496182316982617608320452837393),(172,123155504037921),(174,1035883993348038688),(176,1441218405171699737),(177,10470162465),(178,9187564043225038971025),(179,119309226369078),(180,10201727009),(181,32156849903345165088018794460827794744876292374559),(182,123155503333409),(189,123709487775768),(190,8302003222551797006486),(191,1612415116274950179),(193,1035928528602734689),(194,6751778579393078878234),(195,7158165463545855164550),(196,107213860454534),(197,69822218000946813294870559),(198,968386083359498375),(200,14905419600110310195234),(202,8338905718998116614314),(203,1085491219483205826),(204,75264524664630714949877933),(205,131953543487632),(206,2028456387322359838346022978994186),(208,4169401060403506970641),(209,1008886590141939745),(210,98967791960232),(214,11812552750),(215,10847144907794660253702),(216,116010826260627),(217,32154296149512646684405254918941967258340066148358),(218,85767141728284),(220,131951865233455),(222,118211393020039),(223,127006680727726),(224,79167991578654),(225,1035927981128999046),(226,123314898163171308555829320),(229,75264118786712700137881800),(232,70428415458710187276583046),(234,126455515504777),(235,9187564043226314358990),(236,8264650305110045622302),(237,9664602202),(238,1022601344229814078840305811543),(239,4243201529355218305056),(240,1445719259778662482),(241,3763581666092763922438),(242,12618608891993197363222),(246,1342097980676988938),(247,931042135182645058132087799841),(248,544998783004925981),(250,252563344724350982228952563718),(252,413),(255,247606446115881701447854997514),(256,62871779981883183280570394),(257,4243260098690631000096),(258,114859759901112006355673120),(261,16107044897),(263,557135886064202096774431907871),(265,1121528813870252205),(266,136349642866745),(267,1121528813870096557),(272,401447),(273,1360149213027319846),(274,68010047283621420279791773),(275,62126366646289),(276,96768433111086),(285,3959816224),(288,114859759901114763456241696),(291,18611220377559431438428876180721778719),(294,100617059377297),(295,11806997150253545947166),(298,4543789644565156320741616764846111),(299,123151745155104),(300,4464630012234143367194),(302,16616546745664767841152858179516841990),(304,11437373171306787553299),(307,63140784256101981538360194239906152476),(310,12081062034),(313,9187564043223227007144),(314,1121528813870227632),(316,34758831188952051725107226),(317,1711543786435682336),(318,127007485771862),(319,1013416579323535446),(321,508960090381312032),(322,4464621025927287398432),(324,702592330343112726),(326,136904768463029),(330,71952335094390630085134960507564015639),(331,9187559539076260069576),(332,767611684168065468537604784168),(333,16926990841650492131721238),(337,824256599686324359),(341,1085491211294482463),(347,175934276067360),(353,614054529363309102598229131288),(356,1013423719504347152),(360,12415533088),(361,123707273224246),(362,113261374865439),(363,4243215057748501389391),(364,8486326530504804843567),(376,1040432681274490926),(378,72845455022314853686009888),(380,6369444173129812637842476311650351),(384,4026990640),(388,7600707109152417374230),(389,9187564039925631549597),(390,1121523315909517519),(391,100617394896953),(396,3689583027214254170152),(397,1769969634775760968),(399,136903627563161),(402,132506252238926),(405,75264118786712700272099528),(406,74962256289208513494114401),(407,75264635363109005894017224),(409,9187514500331140137155),(410,67797402364884203993368181265721294858),(411,569517102945257196904988704902),(414,4543804506497413293108400376414352),(419,1121520016703488160),(420,9187564039926504243360),(426,8523413693231168536710),(428,132505043869835),(432,34758794281953104350126102),(434,61146921975065661993044060364001869858),(435,104584701379487241093767187),(437,1121520016837673154),(440,16711819465),(444,12214255649),(445,517290344662091368881293461737021832110114),(448,12765556771658379026443),(449,30226244894692669982834698),(450,777516413887801487880154890284),(453,1013428676434567313),(454,30226244908204568376573962),(460,100617059246215),(461,12765561280206010277919),(462,4243165518150721036314),(463,1121528812863619241),(467,100063678767134),(470,75264524642039040540368928),(472,26296313540144351720759325),(473,4464621020979418177569),(475,8301759999026269732895),(476,13960339651),(477,69823399137573463825858662),(478,114363102478407),(486,8892344041415361306654),(489,13577884581332616077342),(493,247617025176164644919093821456),(494,156546506101198065766588267816342144671770),(496,1013429226861772953),(498,1121528813870358744),(499,1121528814205788361),(507,63145794518835847095676069033267298338),(508,1121515618656944322),(509,1085494517279613073),(515,8892344039216337133598),(517,12618505302596712546326),(519,1035907085977788447),(521,510066056381968814599009681414),(522,100957481194278136622710854),(523,121510599205058),(534,517967839459205205),(535,1121515617918664857),(539,175925618933790),(546,15033983009),(547,1540279456911474758),(550,1540278906820018198),(552,9187564043776003088578),(553,8302007725051442905245),(556,123159127375905),(565,33853944681719847845167138),(570,15052993577442018426905),(573,98968060395688),(574,2332724718724998253256490438705158),(587,963203790936997240536834424849),(588,1085491218274820249),(589,9187564043225039036569),(590,1080895800164605984),(591,1013423728632242329),(593,75263048690874751508447377),(596,74961702814824861019668632),(597,15033122849),(598,544998783407841367),(601,1558296054712647754),(602,1558361475721682970),(604,1558295504352788506),(607,1414180314733232159),(614,15052993577442286829597),(617,15033663581),(620,3959881760),(621,1085484072456282306),(622,63779258458189),(624,14832705692),(625,810744701695393960),(626,63778184716348),(627,12618009843415447429145),(628,1008923428546789520),(629,29319845686869884500394006),(631,57491443542417847953778846112267100186),(632,9187559539076595646664),(634,8892267506062165672111),(639,1585320401323098192),(640,433308333595606010291254722586),(641,1585320401323032608),(643,10469720097),(644,132502896615590),(646,8855450581309045489808),(647,3394610782212584783901),(653,23757373539),(654,34458075653716626754568226),(655,1884387),(656,74962293209700666021634215),(662,75263934301253165546471581),(663,1013430875457790097),(664,9187491972985744785565),(666,522480784801194034),(667,111829918476949987696984103),(668,85772107784223),(669,196819561537571),(670,824191169549557786),(672,11437499287489583964198),(674,1013416579323601041),(675,53332488683552),(676,1040455772025577647),(679,517946396499173398),(680,9187564043775734653122),(685,4464634540573118095392),(686,1121523865665069209),(688,62126433886240),(689,1121528813869990061),(694,1080992019110232232),(702,1085474174905213096),(710,4243161012352003268634),(714,1080990368299081867),(716,16617317566371967976878387134537662489),(720,1085494516071653521),(724,1121530463808970977),(728,238048227295280),(730,279804675603033005058632851490),(732,114852196051425921998487603),(733,1085484072456175761),(736,4464548965583128100895),(744,36574175457913735997775906),(746,8892344067806392090784),(748,16443408564),(750,940945655496914586780666634288),(752,9187311809207695777850),(755,136129065503743931046839593349617379590150),(760,9187564034978970435768),(764,299616249518986732075791900727),(765,9187564044322738634842),(769,432),(770,1751918947952836614),(771,1035945575932575878),(772,1769933346462318598),(773,1288115257482666006),(774,14315123789751604543522),(775,1823976541990764550),(776,1841990940500246534),(777,15089887040847405711394),(780,3514655),(781,3547451),(782,123708950913169),(783,927827290380279867),(787,3186971),(788,14942407690241203429452),(789,1121528812259614914),(790,3383583),(793,47834259308566),(794,409860003831472150),(795,10662668463157113323554),(796,14499591230488700059682),(798,98967926169768),(800,954878033860771985),(803,114859759901043836433424416),(804,30225064158939170161885194),(806,3350827),(807,53332488618016),(808,3481903),(809,3547439),(811,1753174),(812,9187491972435988947089),(813,131952805019697),(814,3383607),(815,3039543),(816,1855546824661360700),(817,62126366777376),(819,3547447),(820,9187491968587698249873),(821,3383611),(822,3416379),(823,1080977166776877137),(825,1711434386572542012),(830,123708548259985),(832,3547457),(833,3219787),(834,31608697296444705490859237808514012121835503763462),(835,8892375600152152965314),(836,1747451636638908488),(837,9187523507529656582328),(838,1837523629186318408),(839,9187564043226247192770),(842,12618090910408166268998),(843,9187491965286881665169),(845,3481935),(846,3514703),(847,1012735900393213761052850970642),(848,824255500577087585),(850,4464630029828141572125),(853,3514711),(857,3383643),(858,113812473872417),(859,859166961513258265664530341919),(860,3514715),(861,15052993577442018517068),(862,1044962122311065775),(863,9187564043225978699970),(865,75264524642039040540377120),(866,9187564039927376658592),(867,3514721),(868,9187491972986416152736),(870,132500815093791),(871,1116972981198831736),(872,113259361976353),(875,127008090284239),(876,3449191),(877,15033663521),(878,9187518998432672481474),(879,53332421509152),(880,297137346941367964621597106216),(881,1121530463808970936),(883,465561775549399985527666119131376627499039),(884,10551929453568162258970),(887,1080977166776803358),(888,9187564043225576104130),(889,1950154857059385376),(892,3416435),(893,3449203),(895,14942272545964605792262),(896,86446092236734625036361754),(897,27808651491856696322809878),(899,4464634542775094181944),(900,34155733432794977958887454),(901,127008023109827),(902,62126165319697),(903,4026925088),(904,9187582042779671871669),(905,4132561611054912176172),(907,66528171753532),(908,10470228001),(914,416),(915,420),(916,424),(917,1085485721588998279),(919,5608458764584881414160),(920,13087473697),(922,32989308600346),(923,1666466566462398514),(927,15032860705),(928,14362001441),(931,270248416054075421),(934,101167352037523),(936,62476170260689333168994633920605913122),(939,1824012831176761416),(943,14351814606019314769930),(945,14351832620417824284678),(946,14362787926),(950,517245814935963457858698758852144938737698),(953,940869492838178916226250186824),(956,247611886318976968973818789919),(957,544999334170427496),(958,297135835857889432578000748568),(962,123323420558933362301591584),(964,886430053425704782943010357286),(966,9187564043223428407471),(968,1441283831818027038),(971,74962293083582828051390494),(978,103368729011731642826022991),(985,1121528813870055600),(993,36574249064727902658232346),(995,80273610948666),(998,9187559539074112315559),(1001,80273610948698),(1004,1008903635055517729),(1008,1121528813467541680),(1012,1441184320109936669),(1014,1121523313090437255),(1016,16443449524),(1017,101167352111273),(1020,6494033124652764766344),(1023,114860719424482289627127837),(1030,1657386792259280913),(1052,11585046203638290464813),(1079,24832032869),(1110,66528171720760),(1111,10551803340134145040406),(1116,30790016974870),(1118,66528238829624),(1119,428),(1123,13893214353),(1128,13872496542763753201752),(1129,126450682552347),(1130,13577312604388730871887),(1131,17594266632214),(1135,53332220182560),(1136,3959832618),(1137,3481959),(1138,66527433523256),(1139,544999334170386520),(1141,12987052816778924843040),(1145,63779392733266),(1146,176479401771068),(1147,544997684231667760),(1149,3547423),(1150,11142297321521979711530),(1152,32989308665882),(1153,29319845736439718850330655),(1154,1080949679992578107),(1158,436899196801646618),(1159,15033565217),(1161,409860004838113311),(1162,1396182408629731366),(1163,13651113095329265180691),(1164,175925820325936),(1165,132506722082992),(1172,4280081524298156048416),(1173,1085491219751624864),(1174,8597218685024632193230),(1178,9187559539074112323751),(1179,4280081524296276901920),(1181,127005875364010),(1183,10552240221733660123158),(1184,2580767),(1185,522467590057222173),(1186,517946946456313882),(1188,4243016880121228558358),(1189,247724370334834713),(1192,3383639),(1194,3416445),(1195,1117015865104793657),(1196,1121496924475826326),(1198,972895731307700371),(1200,136352528539703),(1202,3416411),(1203,544997684231733304),(1204,118211460325577),(1205,103371643597287042329468950),(1208,15503745190),(1209,4026990624),(1210,13208413754460270542886),(1211,118211795427475),(1214,126454307012635),(1218,123708548317340),(1219,30789479956497),(1221,3383667),(1223,118211460325511),(1224,522468138336845856),(1226,136351656132665),(1227,136347294523422),(1228,828762947891413043),(1229,4280153591239116816464),(1231,1666398390298755122),(1235,4280058989255642660890),(1236,11585073225236054728730),(1238,100617461899411),(1239,972895730301067417),(1240,1085491220020134095),(1243,101167351906355),(1244,127008694198473),(1256,48384350666774),(1257,11745411211),(1263,136904768684244),(1264,123709555318944),(1266,11677589535),(1267,10551929440923711389721),(1269,13826023471),(1271,1121528813870317779),(1273,53332421525578),(1275,1121520016703504534),(1277,8855450584058294812829),(1278,1121528813870252208),(1282,127005874331694),(1285,13960339531),(1288,11806956639300933353504),(1291,12987052816778052313120),(1295,100616656593031),(1296,968375087236817043),(1299,15200626076826045120544),(1300,1441218408795824169),(1302,886440030384621484793053626398),(1303,12986944727088460570656),(1308,1121515068766748853),(1310,8486475169637500305608),(1312,8855486620552029077654),(1313,13577312604388260962351),(1315,1121520017039089872),(1316,8486331036855224877224),(1317,53330340937759),(1318,136901546647641),(1321,1121530463204868153),(1324,8560329705974331482318),(1326,1121530463808970968),(1327,13960339595),(1328,13892198475),(1329,13960339661),(1332,1035941169831927838),(1334,1612416770911297606),(1336,2271877479334687806636249575604240),(1337,544988887400505424),(1339,1121523314298642585),(1340,16174932173),(1342,544988887064903712),(1343,136904768725208),(1345,321),(1346,10469744698),(1348,1121528814205984976),(1349,53332421574688),(1366,517964540790104090),(1368,12765664862997775466522),(1372,136905372786883),(1376,114363102503110),(1384,118761685942470),(1385,33853944681719847509622818),(1393,369),(1394,62129386946608),(1398,11745468561),(1399,86441553801713007995387935),(1400,1585320400987529296),(1401,1288077324264357913),(1404,13651707570480413556766),(1406,136905372664009),(1409,175925820325920),(1411,175925820260384),(1417,62126165450784),(1419,127005942538409),(1421,1121523315305160857),(1422,1085497266461343889),(1424,136903627759817),(1430,113261911916591),(1431,175929981050912),(1436,1441184319908610073),(1437,14905419600110645796898),(1441,1035927981598785670),(1442,2878034390304338100230),(1443,109413152407687),(1446,1013430876330262673),(1447,13208337187767973437478),(1452,8523269561548874834054),(1453,8486470663288824971398),(1455,873794544776331398),(1456,7933036814229268979851),(1461,8486326528305781686406),(1463,11437499272096421175334),(1467,1441184319505956881),(1469,8486511180284925698087),(1473,8855364996965891448886),(1474,1116978477548183583),(1475,131951059927119),(1476,9664323642),(1477,123159127523375),(1480,113260167282715),(1483,98967590600762),(1487,131948911779867),(1490,33853944758281041510465570),(1494,1414162721943052317),(1497,1085466478122246174),(1499,1121528814205984944),(1502,6510321694),(1503,1121523315976298665),(1504,123708951314577),(1508,1080981022584717456),(1511,15033630753),(1513,103367400792108542871592982),(1514,11812593803),(1515,132506252353583),(1516,343),(1521,13624541359),(1522,103916131229846),(1523,15033147422),(1527,66497856869815823421874316),(1528,1121523862846480534),(1529,1085494518890553551),(1530,8264825944947636297751),(1531,284755528844462385004745580566),(1532,126458200187019),(1536,968375087236792473),(1537,111834788547995332696752144),(1538,124806650757288),(1540,55617339480852335115362330),(1544,13872496542763753201720),(1545,75263934278737916188688529),(1546,100617126535303),(1547,136903225057464),(1548,968374535332282392),(1549,3579078225698459222047),(1550,136904701403248),(1551,968375087236792467),(1554,1085495068646301872),(1555,1695939),(1556,136904768422068),(1558,11437499272096421175318),(1559,8117288054694178029595),(1562,124528251687765581783891993),(1569,117657945194519),(1570,12987192428367037726752),(1572,32989040082969),(1574,1085495067438088337),(1576,13825064987),(1579,94911671369464737698267180),(1581,72543223806133317556904076),(1582,126454038577185),(1583,113252852039711),(1585,123150671282206),(1591,12987016787981838319633),(1593,1121530462734844057),(1594,136351656124446),(1595,86445796863649464919375904),(1597,517963990832963606),(1605,29319808793396580555415574),(1607,79170139275295),(1610,9664413729),(1611,113648177664726846157553694),(1614,1441218405171912736),(1615,131951059410974),(1616,1121528813870227601),(1622,136347495702621),(1626,1278013),(1627,123709823778905),(1630,1711431636585504828),(1632,8892344067806391935129),(1634,1080917242319331386),(1638,960756330244685100811729256480),(1639,1121528812259319953),(1642,12618550336945597931607),(1643,6368924221690545833409223779008552),(1645,131955220676655),(1646,8265136755452319170704),(1647,136904768684089),(1648,136349642858526),(1649,13824901167),(1650,113259361812511),(1653,116010759012502),(1654,1121528813870317752),(1655,15571148995),(1656,123709890822174),(1659,1121530462734835865),(1661,100059182260251),(1667,824242854582894622),(1669,75263491412736369298186390),(1670,66498779238544706291048588),(1673,111829881506892948957519927),(1676,56825306493165181198278796),(1677,1116976276444995614),(1680,10469466139),(1684,104576326557677776622018591),(1688,136349643374625),(1690,963853889651286074),(1692,74962256289213454383177761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400873 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a4307833b0d29 0xd9c1c0851b0da6 0x1ae42e384ad09ba 0x208c41a88bf0d56) (w 0x39e206882b0f8a 0xd9c1c080bb13c9 0x1be405386ab0da2 0x1ae425c838f0e4a)) (q (w 0x1d04556840d117e 0x34c205dc11d0006 0x3be42b8b850a8a 0x4060a985190959) (w 0xd7c00f8465010d 0xe3c03c863318f6 0x103445f86b90972 0x40404d8145155a))) (q (q (w 0x21bc05d80ef010f 0x47401287250df2 0x1d0400c80d101ce 0x2ee29980010006) (w 0x141c64a85450ecd 0x40ab80bb107e 0x47409d40bb81a2 0xc3a080d501ce)) (q (w 0x221415a854e81a3 0xde406a80d1104e 0x1d0429980190176 0x21a00cc0010006) (w 0x21e00187410a66 0x2ee0af888700f6 0x19941be86ab0815 0x35435b8c2d0972)))) (q (q (q (w 0x103405d837912ae 0x1cfc03d84ab026a 0xc0af8741004a 0x83a05dc0190002) (w 0x21c3a783ed077a 0x1be425c886f06fa 0x103445f87250d72 0xb2408e80030e82)) (q (w 0x56c0ab80190176 0x300a012c0250002 0x1d0401b8c2d0cbe 0xde1bc82630006) (w 0xf0423083450449 0xdc1f683b90402 0x3540da82c9023a 0x52c206802506f2))) (q (q (w 0x55c0a8815b0e82 0x641d580010006 0x18743b340258176 0x6405d8025192a) (w 0x26a000c00102ae 0x401a40198266 0x149429385a28003 0x2fc06a827c804b)) (q (w 0x11b423283da806f 0xf1c2678502810f 0x184c23a87848177 0x192a068c0bb0572) (w 0x245a073c1ed0c1e 0x1a3446b809d0b92 0x183430987630c0a 0x1cc03682e70df2))))) (q (q (q (q (w 0xaec15f83d507ae 0x2c4c14285610e4a 0x3be0a9809a813b 0x90c037807504b9) (w 0x153a03ac779047e 0x4061bc895701aa 0x10b4099c25f0ea1 0x7e438285c70b7e)) (q (w 0x26a09dc7270df6 0x27443241538a92 0x27603c885f0f96 0x55e292852711a9) (w 0xc39f81010e81 0x6ec3a681868203 0x64e2d0809a830f 0x217440880751119))) (q (q (w 0x6d641487d5110e 0x5a2044c08911ad 0x6de0a5849f169a 0x195a0e3c2e90e8d) (w 0x2e409e41cd94fa 0x7b60de81828173 0x6c40d382ad0f11 0x3945ad808b19d6)) (q (w 0x3341c78b448363 0x80600d8aad1a52 0x1a820d0c2450341 0x77a104c09b04a2) (w 0xafc5d2420f80f2 0x8ec59785ff0bfa 0x22442e382eb1606 0xe7210cc8290faa)))) (q (q (q (w 0xbac4428cad023a 0x11e43b94225906a 0x130436f8a8b08e6 0x171c41381f90e2a) (w 0x1f44569422d9056 0x139415f84cf040e 0x2c0c59785c10bfa 0x19dc2e382eb0476)) (q (w 0x89411681f90e2a 0x7e433b87150432 0x16e41cd42198b2e 0x19ac3598955097e) (w 0x89617586770cf2 0x7f459782bf0c91 0x8944c88813008a 0x130449b8259134e))) (q (q (w 0x244c17585c7023a 0x11e41bd85e4845b 0x1bac382871508e6 0x15342e381f911ce) (w 0x1f1441a8831105e 0x305402b424b9056 0x8ec04d881d0462 0x227445486630406)) (q (w 0x21fc473888084b3 0x27404d425d9252 0x40c1832d037a 0x2204101880e813b) (w 0x195c04e822d10f6 0x171c175825d08d2 0x4125800104b2 0x300432b409d8432)))))) (q (q (q (q (q (w 0x1d443b4825b037b 0xab415d82c119ae 0x1c1430d82430852 0x8ec38b89731022) (w 0x1dec2ad81f90c06 0x171c473854d05d6 0x2244445888d005a 0x27441487d5110e)) (q (w 0x15204ec0010432 0x1563098657018e 0x31e3c984990edd 0x30c06080630c1d) (w 0x6443068a71092e 0x30e42580c68183 0x71a063c5790455 0x99407342198632))) (q (q (w 0x87c0fe80450036 0x71c4578bad0302 0x180c30d88bf0c32 0xb7c0fe80c081cf) (w 0x22fc30c811d1226 0x72417586030c36 0x19dc59c8b030476 0x1dd4442821f83f2)) (q (w 0x8ec07387990932 0x22743f38857106a 0x3094672422b8b2e 0x8c4230854b0716) (w 0xe445685e5196a 0x1c1404e821512e6 0x8b641081f90b8e 0x17f415f84d708d5)))) (q (q (q (w 0x1e044b9870f0e2e 0x1f141168499196a 0x171c38a85971042 0x19dc04e822b165e) (w 0x152c29d422d83f2 0xe5c06185af15a6 0x39c1608587040e 0x1c5c2fe82310392)) (q (w 0x8b4175823b1606 0x1b6411585c7165e 0x7e439386770e2a 0x30e04e85970002) (w 0x161c115c8f50605 0x92e65b82f4845b 0x3060e482b90181 0x195c4f3811d1109))) (q (q (w 0xae466b825b183e 0x180c30d8835113a 0x1b3c4b982ad0392 0x26c00b823117aa) (w 0x240425d8c2e84b3 0x2cc12f827b00fe 0x9643ba82c301b2 0x5dc00b8bd50d9e)) (q (w 0x39c0ef80a3103a 0x198c04d8857113a 0x1c5433b82270e9e 0x25cc0e4823103f2) (w 0x20d411d823f05d6 0x1fe45f86191152 0x25d44cf81a71331 0x26bc22d8331080a))))) (q (q (q (q (w 0x644314865701c2 0x85415f85890b16 0x1dec59782ad132a 0x1c1436c86fb0bca) (w 0x1c9c2a684610cee 0x20bc41888e703f2 0x8562e3882b0f8a 0x23440c886290cad)) (q (w 0x1dc43aa876f02f6 0x96c31481bc844f 0x166c0c88cd70bc6 0xbac45087db0cc6) (w 0x2b4a12cc2070a4e 0x1d440de425d8fbe 0x335c29d842904b6 0x974331854d11a2))) (q (q (w 0x39c05182d304b2 0x186c39386d90e0a 0xad415681c90c06 0xe5c29389730576) (w 0x1c542fe82070e2e 0x1fc2e382eb03f2 0xe5c10382270476 0xaec16085fd0a4e)) (q (w 0x1c5c38287150392 0x171c0fc823b12e6 0x27403f821505d6 0x26a03fc0010186) (w 0x25a4093409d845e 0x1fc01a40a38c82 0x30e5ea809a80ff 0x13045458461009d)))) (q (q (q (w 0x1e040978302809f 0x1c0a097c7c5196a 0x6f62608c8b14c2 0xd9c5e980d30d09) (w 0x1aac34e82d70672 0x181a103c8bf0d72 0x81c22c802f0006 0x22fc35c8ab106fa)) (q (w 0x1ec000808f0202 0x1d040af88870faa 0x12ac09a807f0006 0x221203dc07f02be) (w 0x99a080c8a517a6 0x234c5e9882705d6 0x25ac080846d08ca 0x5443a0814118a2))) (q (q (w 0x1aac0fc871502be 0x1c9c37d886f117e 0x5145e941018006 0x1d04452888510d2) (w 0x50600188bf0d56 0x212c3c9854518b9 0x1ec0a2c151081e 0xdea0a8c00100fe)) (q (w 0x239c608846d08ca 0x81c15588810b8e 0x1bac3a0817f02a2 0x1b640fc87150e0a) (w 0xc39386fb10de 0x403f807b0282 0x1dec514813282a3 0x171c4cf84c50a9a))))))) (q (q (q (q (q (q (w 0xcc2068aad10ca 0x208c42d88630f96 0x1d04080814102a2 0x1bec0fc87050cee) (w 0x403f80030e4e 0x7bc2c480868203 0xbac2e385fd11ce 0x4ce0a1807e810f)) (q (w 0x215c5c2849f1a61 0x4b40db85388283 0x2d3439e412d8296 0x52c55684bb025a) (w 0x4b60ad80030e82 0xaac440854d010d 0x5040a2812d104e 0x21bc08083ab0266))) (q (q (w 0x1bac38287150df6 0xc3a081f90e4e 0x1fc0af815b0002 0xeca03dc03500f6) (w 0x1fe001874108da 0xa615d85d30051 0x118411888df04ad 0x13a409389df04ea)) (q (w 0x2ae42af83c506e2 0x1fc4147833c810f 0x17cc3718551085e 0x1c3c15682e3196a) (w 0x2a24118858f0072 0x157c043821313fa 0xb52043c07b1572 0x4f2080c9fd04a2)))) (q (q (q (w 0x25c08481250102 0xa2c21f88d70c16 0x116c6768a5d017e 0x22fc30c848713de) (w 0x2ae41b886bf0b76 0xbac413408180f6 0x25cc2de840d012f 0x33b452e82ad0b8a)) (q (w 0x2fd2096c7270df6 0x118421780a111be 0x195c52c8519025a 0x4041e283f50102) (w 0x1ec55c855f010e 0x22541ee4081806a 0x19bc5cf88650fbe 0x2865718156810f))) (q (q (w 0x4063e88075101d 0x4b61e7818b1061 0x4e417582251421 0x4b4099c8651046) (w 0x62c43c412d8cde 0xc1a09cc82910ba 0x4cc42d413d8486 0x284436f80968267)) (q (w 0x7e40748677173e 0x25e09c812d0266 0x186c4118263097d 0x19bc0438603079e) (w 0xbac4a240879706 0x3a65cf88311032 0x12d2096c6df104d 0x59c360845b0d66))))) (q (q (q (q (w 0x251432b8503017e 0x47460d84c11916 0x28417581010267 0xbac09940a1825a) (w 0x3a409680a110b6 0x20404b81b5010e 0x21e66288228103 0x216c40780751101)) (q (w 0x105203ac7d110f6 0x1a0c18d809786be 0x406158813c8143 0x28f2099c0810069) (w 0x2f4c32b83af001a 0x118445f86ab0dbe 0x13bc57e81471516 0x2a2c35c83cb08c2))) (q (q (w 0x208c26088bf0dbe 0x3641587c5105e 0x47417584c10739 0x4cc01a807b001a) (w 0x30418f87668273 0x1f4441385970436 0x288427140c190f6 0x3945ea81fb0fa6)) (q (w 0xab411887f30182 0x22fc30c885b13ca 0x19dc4138b030476 0x13e410240c183f2) (w 0x195c09886e708c2 0x21ec3e888270182 0x1aac34e87150cee 0x7e436080bb117e)))) (q (q (q (w 0x4cc03d885b10fe 0x1b7a060c0350272 0x4740274131810e 0x4f606081310273) (w 0x67430886bb0d29 0x11c00d80cd0402 0x34a431a890d097a 0x1aac098811d1206)) (q (w 0x1bec05388bf0d72 0x1bec437840d0e4e 0x30409e86570e4e 0xd7c34f8088808f) (w 0x4540688483066a 0x90c11f86af0232 0x2c0c05d80a1030a 0x1f442ed82eb0476))) (q (q (w 0x237c327842910f6 0x19dc0b588bf0d3a 0x1aac34e81f90d82 0x216c44087d1117e) (w 0x11c413887f0cde 0xd4060807b0266 0x2bb412681a4808f 0x4d429e88288113)) (q (w 0x344134047808e 0x216c107880e801b 0xfc20940a190f6 0x18d408e801b121a) (w 0x4b2006c00d0142 0x179c405403f810e 0x3ac23180cd014e 0x21bc20680d51562)))))) (q (q (q (q (q (w 0x47409c801b0cae 0x3401f80750c6a 0x22fc39386b90df6 0xd4023813300f6) (w 0x1d7c14a8b02801b 0x180c31a867700de 0x21e409a881103f2 0x20a43ea888710ba)) (q (w 0xf92006c047001a 0x1eca00dc6bf0922 0x2c1c5818231055a 0x2bf2023c1f90cee) (w 0xb2c3f940758922 0x17141168bb6810f 0x297403082eb055a 0xeea050c16719da))) (q (q (w 0x309c29986d7090e 0x2fdc40740a79642 0x2ae437840bb9022 0x346264850e8183) (w 0x3ae1e18b471685 0xefa08cc3ef09e9 0x1ce41f7880f0196 0x33ec03c80671016)) (q (w 0x208a065c8bf0d72 0x4c6417882717a6 0x47441f413397b2 0x35c0f18d128273) (w 0x50620689f2827b 0x209c39d8c6f1061 0x51628d85c28287 0x17920a3ca8b0f59)))) (q (q (q (w 0x98c2e38b6f0a6e 0x1b144c28cf082a3 0x7dc04d41578616 0x5fe0f9809a82d7) (w 0x26a0c5c1bb0135 0x274c04d419d8492 0x6d610d8b6a834b 0x26a0ddcb610135)) (q (w 0x148404d41e396be 0x7ce49d809a83df 0x26a0e8c1d10135 0x86c62d41f78d7a) (w 0x80610d8a4883f7 0x26a102c5950135 0x86c0ea420797c6 0x83e5df809a83ab))) (q (q (w 0x26a10ac3fb0135 0x2d6404d42278afa 0x8be1cc809a845b 0x26a124c5090135) (w 0x18404d424d8a02 0x946379809a80c3 0x26a12bc78d0135 0x1f6404d416582ca)) (q (w 0x5e00b809a84b3 0x26a07ac0f50135 0x86c0df40c7818e 0x46608c809a837f) (w 0x26a044c0890135 0x6c404d4087810e 0x61e0c3809a8363 0x26a075c0eb0135))))) (q (q (q (q (w 0x39404d402b8056 0x26e050809a81cb 0x286004800f0311 0x22b20c4c0030e81) (w 0x344c01a421b88d2 0x47c0c8425d8a32 0x26442fc8188823f 0x99e17587ad17ce)) (q (w 0x183a134c2310119 0x984020427581ae 0x199c0a8803484ef 0x7e430186f90e0a) (w 0xa4463a87b50e4a 0x1eea0a8c07b0f46 0x24b20a8c15100f6 0x9ee2f985ef0e6e))) (q (q (w 0x1034319801f0365 0x2c44138467022e 0x20c437480d50086 0x1f1441587a31052) (w 0x180c47d81f90d82 0x7e14887650756 0x20bc47e804503fd 0x148c2df40438f8a)) (q (w 0x6ac2a040458a52 0x2dba058c189011e 0xabc02141b384ee 0x127411c85610202) (w 0x7e433b882b1062 0x9ea021c6030ca6 0x108c2da4101891a 0x1cec463812d0146)))) (q (q (q (w 0x292c01c870d05de 0x7fe410882b0f8a 0x28c54584230ef9 0x209c1eb83d5118e) (w 0x7fc159812d0286 0x1e8c006801f0882 0x20a4410882b0bb6 0x20c40a888bf0d8e)) (q (w 0x28e02281de803f 0x77e13187270df6 0x3a43db401f803e 0x10c074c2910cc6) (w 0x7fe33187b68087 0x161200fc043003d 0x2540f3837d0b0e 0x1ebc5f388e113e6))) (q (q (w 0x12ac206858d023a 0x1cfc13bc2630312 0x7c13ec51f04f7 0x1b542088144803f) (w 0x516309860d0c0a 0x5ea140c1770d2d 0x24fc38681750566 0x5f41f680bf0e76)) (q (w 0xca42198511148e 0x2c84197829709e2 0x20c445f8619091a 0xacc3864175904e) (w 0x196424f873b0eba 0x5d43b280d5127e 0x208400f8291104e 0x54441888bf0c32)))))))) (q (q (q (q (q (q (q (w 0x14441b884f082eb 0x1cea0bec48d068e 0x1c3c3ae824502f2 0xa161db8cb51892) (w 0x5f43b280d50265 0x1e8c0ba8823050a 0x54400f82911062 0x1a5c39d413383be)) (q (w 0x20843d180ff02b6 0x14b40db40ff8296 0x4e43d3415b8296 0x251406f815b02eb) (w 0x7c0bec0ff05d6 0x294a0dbc13302a2 0x33c43c885c506e6 0x65408e85350a22))) (q (q (w 0x1a5c29881db1792 0x5d60ba81f90cee 0x23844a280df03ce 0x3fc13181b705d6) (w 0x54400f851f0416 0x4ce09981890296 0x4540f240438086 0x6046288041019e)) (q (w 0xbac4708301128a 0x3fc131823902fa 0x186c00f820b10de 0x1bec45f86ab0c06) (w 0xc0a881330e4e 0x220200fc0430312 0xd2021c6631226 0x2b4c04a401f803e)))) (q (q (q (w 0x4ce06d8136822b 0xf20cac2b304a1 0x4cc568810302e6 0x1d744bb82cf01b6) (w 0x1f1c5cb80b5032a 0x263c0e181bb0492 0x1184301804f021a 0xf1409488271516)) (q (w 0x20a414887a3025a 0xe3201ec01f02a2 0x1ba423189f30236 0xf4027c765081a) (w 0x209c0968a8b06c6 0xa4441588290f46 0xf630188fb0756 0x116c3e3841b0179))) (q (q (w 0x199c590800b0e56 0x208439386d90c06 0x11841ac882f0356 0x54400f88271516) (w 0x4b45458363009e 0xf4033873b104e 0xa4441588290f46 0x2e30188fb0756)) (q (w 0x13941b185cd0ed9 0x1ebc5de8c631516 0x4ac313875f0246 0x60414f860d0132) (w 0xabc4a280df0092 0x23840d58233046a 0x57411d8b0305d6 0x2c131804503be))))) (q (q (q (q (w 0x199c0fc87150cee 0x1c9c37d86030c36 0x13043238a8a8017 0xf60fc87150cee) (w 0x632005c00b0069 0x5ac075404f869e 0x19ac41c40998712 0x13c0f140b58e26)) (q (w 0x250425f404f92ee 0x175c2fd40bd95de 0x1d9c21785ef0be6 0x32407d40db8642) (w 0xa443b2875d1a6a 0x14408c40eb9052 0x20a40a0882681f7 0xd413e800a8207))) (q (q (w 0x35430c860a8017 0x13844d48cf10ce2 0x4bc41341199a42 0x2fc4fb411b821a) (w 0x98c08c829b0eca 0x10c42f782ad0236 0x49c65a810d0876 0xa4457e8cf108a6)) (q (w 0x52c1b589b10b2e 0xeac1928a790d92 0x54400f800b07d6 0x52c1a4400b806a) (w 0x1e8a08cc3ab064a 0x2c0ef811b801a 0x2522091c51f04f6 0xd2064c2b30192)))) (q (q (q (w 0xf43d641238246 0x46c00687af007b 0xa7a094c1510016 0x87459d826104ea) (w 0x8ec157818103d6 0x98c0228b0311c2 0x180c33381f90cee 0x982095c7270df6)) (q (w 0x11643cd80410356 0x186c33380b1011e 0x98c02281890c06 0x57c39f87270df6) (w 0x106094800b0246 0x221c42e8b7b0365 0x62402088290faa 0x186c33382910252))) (q (q (w 0xd400581230c06 0x72c1fe8b888083 0x1e8a058c82300ea 0x2c43b2813101aa) (w 0x104005801f0522 0x48e0a888bf0d56 0x1bec09182630145 0xadc08040a38e4e)) (q (w 0x1c9c37d81f90cee 0x40409587648203 0x48c148804104c6 0xd40a8800b0146) (w 0x10407f81508017 0x40608280a38016 0xc2c41f84bf0f4d 0x186c05182630202)))))) (q (q (q (q (q (w 0x104005814b0c06 0x2e01a801f02a2 0x80a00fc0010f45 0x43db87a30f62) (w 0xb9c02440418016 0x6bc32186090c72 0x33c2ac85cb0a82 0x22f4336866701ae)) (q (w 0x1c9430188b911ca 0x265c13340a384c6 0x110c4cf41018f76 0x1c9445c80a30df2) (w 0x1e6c14883a70312 0x1edc3d182630f62 0x2c00085330f76 0xe9c08040418082))) (q (q (w 0x2d2051c2910f76 0x19dc214847f072e 0xbac057822b1322 0x12643a98997193a) (w 0x2d613187bb0b2e 0x192c14c818f18ad 0x2454010860f0c8a 0x444087865d0cd6)) (q (w 0x1fa41b087c30cee 0x14cc05a877705d2 0x2d6131879b0f76 0x5a41fe82150951) (w 0x58a080c0030296 0x52c0808499079a 0xe9c3d180a3016a 0x2c00082910f76)))) (q (q (q (w 0x152c38340418082 0x161c67785c705d6 0x258441088570b0a 0x10418b83130142) (w 0xbe448c40418016 0xbac34086670c36 0x7e00f800a8147 0x1bf433580490279)) (q (w 0x25240518677019e 0x2d617582631606 0xa7a067c76d0a05 0x51206bc0d70352) (w 0x28c301410583d2 0x41488c75021f 0x7e00f80410016 0x1b0438a80cf0609))) (q (q (w 0x7a408f40418cee 0x19ac06b82db05ba 0x7c3dc40cf8cba 0x202000c00b0002) (w 0x7e000800b014e 0x2060528cd51635 0x1c42052c66310c9 0x14420040a78aca)) (q (w 0x4465448bb706e2 0x12aa08fc73f0235 0x77c091c27704ba 0x17ba094c7270df6) (w 0x2e5c16785f3014e 0x139c3ae842f0102 0x209c36e8765081a 0x414888211052))))) (q (q (q (q (w 0x1c2c36e40818016 0xc4c0508584814f 0x1aac04040a1862e 0x29c3b288bf0252) (w 0x20600582910002 0x77c01fc03f1051 0x622094c081014f 0x48e39386fb0246)) (q (w 0x204094812b823e 0x13ac03286fe8103 0xbcc0c887a3006e 0xabc1588681060a) (w 0xf640d082450d96 0x209c39d84c10286 0x1f1441588311052 0x231c0ef80378016))) (q (q (w 0x204463890f0102 0x19409580a680cb 0x1e8c00f825480cb 0x2c2998291104e) (w 0x220200fc3ab01d2 0x1c9c37d80450406 0x33c020408184c6 0x2d423382af0562)) (q (w 0xbac131804b08c6 0x48c39f40418982 0x1240c081048097 0xbec15782b105b6) (w 0x1bec06b8045021e 0x180c39386670c36 0x7a022c2630312 0xabc08a401f8096)))) (q (q (q (w 0x13043ef81e9046a 0x28bc470823b0146 0x98c05280810cc6 0x1b04301802d007e) (w 0x12c016c01f03f2 0x2c6c2f0403f80ca 0x18ac075842f19da 0x401f8ab90182)) (q (w 0x243c0ef80498016 0x401f800b02ca 0x1960ef811f0097 0x2fba040c4c10759) (w 0xe940ac814f051a 0x2ac07a837119ba 0x15cc2bf8a890222 0x1940a5800303ae))) (q (q (w 0x2c01f855f0096 0xb3c139404b8002 0x2ae42178ced1636 0x1dac3aa804080cb) (w 0x19406487670ed2 0x30431580490eca 0x2ae429982910756 0x12c0058001007e)) (q (w 0x1ebc48988788083 0x33b42f0875c8093 0xf142308599073e 0x193c2a382ef05e6) (w 0x209c41184c10d86 0x11c3e2882b1052 0xfc000800b0082 0x328439d40418096))))))) (q (q (q (q (q (q (w 0x20a40b6816f00ca 0x28c29980448147 0x2c01f804b0082 0x6740d6403f8002) (w 0x77c01f817f006e 0x1a040424037803e 0x140c67686cb055a 0x209c07584c1085e)) (q (w 0x30431585911052 0x84410983c51572 0x401b8563041a 0x134a020c03f0016) (w 0xeb404087670172 0x1146898878808b 0x9e433b81091316 0x10417580c9160e))) (q (q (w 0x8443b286bf0a32 0xdc426d81990462 0x16442b182170182 0xa4401b8ab90426) (w 0xde01f800b0002 0x10634c80970d19 0xb601b802d014d 0x13a42ec82d10dc5)) (q (w 0x84c2b1823104a6 0x2c0008037005a 0x6b2016c03f033e 0xb401f817f04b2) (w 0x564686814e806f 0x136c1f782110d7e 0x84c2b1821706e2 0xa4401b81bf003e)))) (q (q (q (w 0x52c01f800b0002 0x4ac016401f805a 0x250c3c0401f803e 0x1d74639849f0b8a) (w 0x208400082ad0566 0x113408b81f4805b 0x19dc31689510292 0x11bc183801d00c6)) (q (w 0x1d7412281551296 0xa24334849f0e76 0xeac29980d5005a 0x208441587c51372) (w 0xc343b28827081a 0xa440058001003e 0x1e2a00ec8310f46 0xec441f8767093e))) (q (q (w 0x3443bb402d817a 0x1e9c3a9840d093e 0x1d94064802d0f5a 0x2c000801f061a) (w 0x7600e82630522 0x52016c15b0d69 0x3c00983131782 0x72004c02d0012)) (q (w 0x3e000801f02fa 0x2c0078ab90d1d 0x3332007c01f0002 0x32d4542860b0ebe) (w 0x1bc034873b0d2e 0xa1433b871511f6 0x208c3d181f90c06 0x43e2882b1062))))) (q (q (q (q (w 0x77c009c00f003e 0x20841018c1c802b 0x76000800b108e 0x7400a80e90025) (w 0x74c2ba82288027 0x158c5db8273041e 0x1e8c03c8ced00c2 0xa2c00780471046)) (q (w 0x157c55c845119da 0x4c000801f0b52 0x1a5c64a40138016 0x37c0ba831704ba) (w 0x1bec17581e71352 0x180c39388e10c36 0x3fc131820b0296 0x4c0c48001003e))) (q (q (w 0x29fc362400f801e 0x3c55c855f08a2 0x400f80130296 0x21e2000c0350016) (w 0x1ec4cb400b897e 0x4e175824e801f 0x1cfc3d180ff00f5 0x762508514802b)) (q (w 0x175200fc7a702ad 0x58a01bc3fd00a2 0x1eba01fc1010932 0x1163db87a303b2) (w 0x204440784c10505 0x12e00088051032 0x8b2030c07b0089 0x3384037c2f101ba)))) (q (q (q (w 0x307c69a4081855a 0x2244d682c704d6 0x209c0a187c71516 0x2160fc86c1004e) (w 0xab40bf865b0071 0x2fc461480890022 0x9c61381e301c6 0x461028b210ada)) (q (w 0x9bc4d685b51889 0x8ec14180890996 0x34a444087d103b6 0x195c437860706fa) (w 0x21461381e30022 0x1144b286f90d82 0x21c013872503f2 0x2160258061040a))) (q (q (w 0x20a43d781350a79 0x12e01a804b010a 0x1e8436b8255101d 0x14cc1d5800102ce) (w 0xb1c0c340858096 0x7cc046816b0c7a 0x25e0c58971010e 0x1840258085004e)) (q (w 0x26b4044404b806a 0xbc4878bcf0346 0xde4001806197f2 0x8b2042c0010096) (w 0x243c5e78089058a 0x28e0c58971005e 0x12c042800106f2 0xba4073870e8097)))))) (q (q (q (q (q (w 0x862042c001100a 0x25cc0fe824304e2 0xba40e3870f1202 0x204c40280a58216) (w 0x12c169877f1032 0x29e00087a10002 0x78c04489ad19c1 0x5c1028013192e)) (q (w 0x180c34087b70f4e 0x1e8c02581f90e0a 0xe2055c0a700f6 0xdac11881d119be) (w 0x181c1c382070b06 0x12c04380170022 0xd40558c27014e 0x1314236837a8023))) (q (q (w 0x12cc0078c9711a2 0x6241be87ad081a 0x1bac3d8879b0f76 0x1ed40fc87150e0a) (w 0x2ae45f86b900f6 0x2f040b1849f02d1 0x1ec3d387b70156 0xd402580110012)) (q (w 0x4c20681e08023 0x1e8c01585190f5a 0x1ec01a80ef001e 0x25c402580f70cae) (w 0x25c00880a70316 0x44053804b002e 0xab42d886fc812f 0x327c28c822d0b7a)))) (q (q (q (w 0xac077800f081a 0x2403d80350f5a 0x6240258017002a 0x25c1bc818b12e2) (w 0x2c0a008c0110002 0x894126875b01da 0x49c0de84c1009e 0xbac03a880f19f6)) (q (w 0x202400887a100f6 0x5e0008811100a 0x181435987151999 0x34c031839b044a) (w 0x2ec20684c1019a 0x1f0400b8657101e 0xbac07d87391026 0x201400887a114f2))) (q (q (w 0xd404c80011022 0x203c5058112802f 0x441f5877f100a 0x5e000801705a6) (w 0x2014008809b0069 0x1e8200bc0170002 0x5e000801700f6 0x7b432b8469028d)) (q (w 0xae03d87bb002e 0x2644670849909c1 0xbac12584bb19e2 0xac3d783eb001e) (w 0x1ec3dd87a30f4e 0x28e4093402b8022 0x49a025c07507f2 0x13e03a83f912ba))))) (q (q (q (q (w 0x17b42f98439024d 0x160c2bb81d107ce 0x89c163804b0c0e 0x21c53c8027184e) (w 0xd400b80110056 0x12ec4d88be68057 0xbac057899108c2 0x1eec3d1800f0102)) (q (w 0x4403d818b12e2 0x158a025c0170056 0x21c031c2730122 0xac008804b04ae) (w 0x1eba00bc035002e 0x5a2015c02f0306 0xdc4958a6307c2 0x1eec3d3802b07d6))) (q (q (w 0x5c1bc80110296 0x28a017c07b0002 0x62c4b88193007e 0x5c1bc8011005e) (w 0x464030402f8002 0xde401780110006 0x18a01fc001002e 0xbc043803f04ae)) (q (w 0x400b83790022 0xde433188188023 0x5e0088001100a 0x1ec3db86630f45) (w 0xefa01fc011005f 0x23dc1e280350156 0x1edc3dd87b50472 0xfe008803f00f6)))) (q (q (q (w 0x12e03d80010f41 0x261c61a827f0e65 0x1eec24c8ce10ea6 0x1cca030c1f900f6) (w 0xc143a982370c3a 0x1843bb82e902c2 0x1eec0088c2707d6 0x1ec0fc86770f46)) (q (w 0x195c5de88ea80c3 0x22fc36387bb03da 0x1843d780010f42 0xaa030c07b007e) (w 0xfc03d87bb01e2 0x403083790296 0x1ebc01181468057 0xfe03d802b0f76))) (q (q (w 0x1a9468d8cc10eed 0x195c3d6840d05ea 0x1edc3d383eb17e6 0x1eec3d187b90cc6) (w 0xfc03d80110056 0x1c5c2628750807f 0xbac0148a290bfa 0x1c1438a87ad001e)) (q (w 0x1e8c3dd81f90cee 0x1ee401f81890f36 0x774330406180f6 0x1eb45de800f05d6) (w 0x243c3d783ef0046 0xfc0c487a30f76 0x1843db802b0f72 0x1c54339402380f6))))))))) (q (q (q (q (q (q (q (w 0x1eb425d82eb03ba 0xfac495851308c2 0x1ee403087b70046 0x52c03d87a30f76) (w 0x42011c03f0312 0xd2015c0010196 0xb4c3bf8379010a 0x5c000802b1022)) (q (w 0x1a2200bc0010f42 0x24c4f98605084a 0x297c1df87c706fa 0x2a2c36f8363078a) (w 0x1cc036882b0f8a 0x209c11c81f9144e 0x9c41887a31052 0xae0088023002e))) (q (q (w 0x11401fc0430021 0x196465a402b8056 0x8e4033870f0e76 0x8c41088310f46) (w 0xac01f80438022 0xac008804303fe 0x190456081268057 0x2cc685803b066e)) (q (w 0x2fe40d180d901fa 0x1b6c001814b004e 0x2f3c166890f088a 0x161428c88f28077) (w 0x34a42c385f506fa 0x97c0f381e906ca 0x2ab418089650dd6 0x1c940fc89010e6a)))) (q (q (q (w 0x4d43ea888d0472 0x14cc2ed801102be 0x62425582eb081a 0x5c011803b0e7e) (w 0x119c27f403f8056 0x1b1c090838307ae 0x22fc55685cd0722 0x2ef427289f3012a)) (q (w 0xfc3d887b70f5e 0x6241d5840d05d6 0xd401584ab0e7e 0x26011802b0012) (w 0x9c07180a905b1 0xefc1be81028057 0xd643e3802b0cae 0x19c1e284610e76))) (q (q (w 0x20a441386df1516 0x240088017004e 0x173c02a403f8046 0x18042fe804f01b6) (w 0x161c2c78591024e 0x313458e87d30ad2 0x21ec156874306b2 0x8dc11982350fa2)) (q (w 0x255435586c70462 0x8ec024891312e6 0x5c0138725117e 0x8c0048011184e) (w 0xfe01f804385d6 0x20a46218d3501e5 0x5c24d80430cae 0x8c004803f0182))))) (q (q (q (q (w 0xf4011403f806a 0xfe01f87af0f46 0x182a015c48d0055 0xac1a48c4302ee) (w 0x1cec30e83590f8e 0x9c301806711f6 0x5c004803f184e 0x26c2013c0110046)) (q (w 0x19dc315836b0482 0x309c39281f912aa 0x9c0118009007e 0xfc0118c270d1e) (w 0x1f8433440278012 0x1ffc11887330eee 0x186c5838b7712ca 0x1eb433b87150e4a))) (q (q (w 0xae61381f90c06 0xd2021c2eb013d 0x9c3d180110056 0x46011803f0012) (w 0xa3c02e828d027d 0x1b8c343806504e6 0x157c1098a7719da 0xb341f78ccf0076)) (q (w 0x5c5e786db121e 0x52c0118009184e 0x309c008802d0022 0x19341c240098046) (w 0x90c11f80410c26 0x1a6c3368429099e 0x237c327823b0dbe 0xbac1e787290e4a)))) (q (q (q (w 0x1ec43d487b70f5e 0x2408d800d0f36 0x8e43844011806a 0x1edc3d787a9079e) (w 0x460048011001a 0xce4342826515f1 0x195c51680f90042 0x1e6c3d681b103ca)) (q (w 0x1c9437c89650f62 0x1aac39488e30d36 0x1ea43dd804b117e 0x1edc00487a30f6a) (w 0x14c3bb401780f6 0x2fc0f28c1902c2 0x1aac4068733002e 0x22fc2a686770dd6))) (q (q (w 0x1e9c3d487b703f2 0x443da87bb0f46 0x5e025807b0012 0x8616980a50efd) (w 0x440288130f42 0x22c20d89de8047 0x123404389f71482 0x2400b802301ca)) (q (w 0x1ffc3d640278022 0xae30587a30eee 0x27ec286892d13bd 0xccc246802b00a6) (w 0x2fc07180090022 0x23ec30d86b9004e 0x7e430188bf0e2a 0x9e00880170046)))))) (q (q (q (q (q (w 0xb344ac87cd0551 0x195c09880bf1886 0xae00488bf0d56 0x15b44f3855d0ec1) (w 0x612016c31d0272 0xa0401dcd21196a 0x180c47d8011005a 0xa043ff8776805b)) (q (w 0xb43d3803f8f5a 0x195c0088023010e 0x7e438a86030c36 0x5c01388bf0d72) (w 0x76c08e853c805b 0x8c015802d0026 0x9c30186810022 0xa044824013802e))) (q (q (w 0x21945cf8b87030a 0x206442788310f6e 0x2400880010026 0x8440c4013802e) (w 0x440288130f42 0x346c4b340178022 0x14ba010c7bb19c2 0x843d3867d19e2)) (q (w 0x4e00980348043 0x8e00080091659 0x1aa013c00919c5 0x2466d402b8502) (w 0xbe0178012805b 0x4c020c00900d5 0x1e430f8560808b 0x4402282810372)))) (q (q (q (w 0x4c0178009004e 0xba40158776808b 0x9c02287b70ac2 0x4c0048011005e) (w 0x4e009800913d6 0x1e843db804d0f45 0xbe009807b0002 0x4600882811969)) (q (w 0x8c40cd830f0071 0x4c00b818b011a 0x7e433b8a110022 0x46009802f002e) (w 0x5c0098b9f0189 0x9a008c0110f6e 0xb400882390476 0x198c0a940118022))) (q (q (w 0x208442783170622 0x400980111012 0xc404180888023 0x52c000837901ba) (w 0x243c37780571a72 0xde43d78bcf0db6 0x1ec00480110002 0x1ed401081888027)) (q (w 0x4e009801100f6 0x7e400986eb07a5 0x1ed42a680090f52 0x62009c07b0f76) (w 0x69400083791a0e 0x2f3c00083790316 0x146409d40178022 0x11f422383310a86))))) (q (q (q (q (w 0x152c2ac807100ee 0x8e45218ae5072e 0x29cc37586ab002e 0x1ee40fc88bf00fe) (w 0x1ea43d8879b0f46 0x1ebc23480090dde 0x1ec3dd80110312 0x28141bc40178026)) (q (w 0x10241fb40218002 0x8400785bd05d6 0x1e6c0c480ef0a32 0x1eec03f800106f2) (w 0x1c5437586770f52 0x1c9c37d87a303f2 0x1ec00480130f72 0x162c31b40138022))) (q (q (w 0xb042ee84d502e2 0x1744514802907ee 0x4c11c843705d6 0x19dc37587050e2a) (w 0x443dd81f900fe 0x1ea43d8879b0f46 0x13dc03e800900f6 0x1ac0094017802e)) (q (w 0x1ec3db8009002e 0x12ac3d289588027 0xb340b5809d0f9a 0x5e0c4808f179e) (w 0x68c3a689ad1269 0x1aac1668459002e 0x4c1178009117e 0x445e7800106f2)))) (q (q (q (w 0x2f4c2554017806a 0x41bc81b5017e 0x22fc355800908b2 0x802010c189011e) (w 0x3740188a1f0106 0x9e00083790296 0x1d3406c81d501f9 0xb3436d80270042)) (q (w 0x440008379179e 0x5e01a80170026 0x33dc297843b1825 0x8634b87190942) (w 0xde4009814b002e 0x49a00bc0010022 0xb345e48c1713c2 0x58c0b485310942))) (q (q (w 0x4c0a58009121e 0x9e000801106f2 0xb34013806f002d 0x40088379179e) (w 0x103425540298026 0xa9428c825b0b86 0xb34001800906aa 0xde45e787ed0312)) (q (w 0x105c0fd402d8002 0x2f9405b8137027e 0x52c153826d033e 0x40088379059a) (w 0x11f2017c0590026 0x1b8431989d108ce 0x2bc45728589039e 0x1e403b86ef1486))))))) (q (q (q (q (q (q (w 0x8e401289191716 0x176c0d1802f017e 0x1bac36086770db6 0xde45e787ed03f2) (w 0x88c0f581810002 0x1c9c37d802d034e 0x1ca43288027002e 0x4c10584590312)) (q (w 0x4439f80290012 0x4941d0805e804b 0x2b4093805b1a32 0x342c15384a308f6) (w 0x9406c80b3135a 0x5c58b86db0296 0xde45e782cd004e 0xd400980010022))) (q (q (w 0x4c0a580270042 0x4e000801106f2 0x12ec4cd85870141 0x14442e2854b078a) (w 0x128467b855d0a2a 0x11143d3873100f6 0x400883790296 0x1a008c013109e)) (q (w 0x445d982a30ff2 0x374041800504da 0x1600087a10062 0xbac33987571675) (w 0x60a003c23b165e 0x1ebc00087a1000a 0x1ec3dd80110932 0x1ec0c987a0800b)))) (q (q (q (w 0x1a009c0110002 0x1b1c33b8715142e 0x1eec00988bf03f2 0x1ea43d8879b0f46) (w 0x1424c87af0012 0x1ec3dc801100f6 0x338426c87a2800b 0x1362002c07b000a)) (q (w 0x1e8c002817319c2 0x8bc0c1400580f6 0x1eec00087a10f5e 0x1e008849900f6) (w 0x8c404680c703dd 0x440038ce10072 0x10403d80010f42 0x38400c4007800a))) (q (q (w 0xf440e680010f42 0x1ea43dd84990f5e 0x4400287330012 0xc1a009c00700f6) (w 0x43d0818b04d2 0x1c0098ce11506 0x24002806b00f6 0x1e0bc83cc800b)) (q (w 0x2b4a009c2090f5e 0x3c0f885fd09ae 0x8f439289550b2e 0x1e8467080130e66) (w 0xaec38780110002 0xba44b982bf0f36 0xd403d87bb0f46 0x3e03d80050eee))))) (q (q (q (q (w 0x193c2a383c70389 0x1c3d78a17099a 0x8dc11987330c26 0x1c3c36382bb057e) (w 0x1eec00888bf12e6 0x1e8c17487b10f36 0x3384004807b0f52 0x143bb82e912e6)) (q (w 0x1603d800f0f46 0x445e7803702d1 0x1264203400f8296 0x5a41fe87968027) (w 0x2f9c38b4017979e 0x86a00cc07b0f76 0x6243d7801905f6 0x1ec3dc807b0f76))) (q (q (w 0x1403d80110026 0x1e8c0028189002e 0x32002c01100f6 0x9c412340138012) (w 0x1c3c48081fd0392 0x42c17481c712e6 0x1f04409880b0efe 0x165c0048001100a)) (q (w 0x2d3c41740178022 0x25f200cc0091046 0x646048b91169e 0x1ca438788e30442) (w 0x152c65a86570012 0x5c166855d063e 0x1400980110932 0x640048c5e8033)))) (q (q (q (w 0x416980168033 0x87c42d40178026 0x2441187cb10be 0x72a010c0110b2e) (w 0x440048a47020e 0x2fc0454025891a 0x2574072873b0612 0xa04012819700d2)) (q (w 0x9624680110012 0x1400880090161 0x84012803b0026 0x4c00b801902f6) (w 0x5343ad4017800a 0x440282d30efe 0x246288700804b 0xa6536808c804f))) (q (q (w 0x182a016c72f0611 0x146218c8f0502 0xa04086402f8032 0xbac0348185005a) (w 0x23ec0128027005e 0x6400280090c06 0x5c012c6570026 0x5ec03c8020802f)) (q (w 0x5e00980170032 0x1864004802b18ed 0x6603c8005117e 0x1e8a00bc0170049) (w 0x8600b8005007a 0xcac15683f10be1 0x4403a8b030396 0x843d7848d0f46)))))) (q (q (q (q (q (w 0x2400b81f90cee 0x246c3454025800a 0x2c0c11882ad0052 0x29a43da87a30476) (w 0x238c0fc86770cae 0x1ebc00480250e52 0x1400880170042 0x2ddc01f8732804f)) (q (w 0x7e438a86770f46 0x1c944b286030c36 0x5c01087af000a 0x147429f4029804e) (w 0x8cc11a821d1672 0x1c11d80430ea6 0x1ebc01380290382 0x1ca433b88e30042))) (q (q (w 0x9432b8a6903f2 0x1e8c3cd87b10f6a 0x440048001002e 0x21c1248c04800f) (w 0x5e0fb82570316 0x44000809b1009 0x5e008855f002e 0x6432b40218046)) (q (w 0x6c5eb8a468033 0x140038013002e 0x842ae80190022 0x1c002855f002e) (w 0x4e01a80130022 0x1400380470021 0x26da003c0130f46 0x30c0d1800b01b2)))) (q (q (q (w 0x443668051002a 0x57c0008379059a 0xdc11786030c36 0x41bc814b001e) (w 0x4400386cd000a 0x1c03c80328017 0x2e004800b0022 0x12ac07c8a4d1979)) (q (w 0x240fc87150006 0xde45e782cd0f5e 0x2c3d182eb0002 0x2c00f8005000e) (w 0x1c0a580050022 0x2dc02e813e8007 0x30a435f842f051a 0x1b6c1668a7719da))) (q (q (w 0x1c1bc814b179e 0x44001855f0002 0x11441f24001800a 0x1c0a580010d8a) (w 0x4400180050abe 0x243c366801e8003 0xd2001c14b0022 0x1400380030002)) (q (w 0x111400687a68003 0x72001c0010012 0x1cf43b083fd02f2 0x195c47d806915e6) (w 0x1ec09c832b0c06 0x444108315063a 0x2400088370006 0x1e9a001c0010f4e))))) (q (w 0x440018ab900f6 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h31 h32 h55 h59 h61 h62 h79 h95 h96 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400873 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4031 u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1082 18),Z2059,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z394,(R Z4129 u109 109),Z394,Z394⟩,(R u82 Z1319 82),Z2245,Z3619⟩,⟨Z614,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2458 u64 64),Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,(R u117 Z2745 117),(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4052 u93 93),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u7 Z1135 7),(R (R Z2116 u109 109) u121 121),Z3385⟩,⟨⟨(R u1 Z424 1),Z4154,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1375,Z2268,Z3697⟩,⟨Z638,(R u98 Z1732 98),Z2541,Z3880⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),(R (R Z2880 u55 55) u64 64),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z194,Z4085,Z194,Z194⟩,(R u32 Z1199 32),Z2170,Z3496⟩,⟨Z513,(R u32 Z1413 32),(R u62 Z2332 62),Z3758⟩,⟨Z725,Z1770,Z2630,Z3907⟩,⟨Z966,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4107,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1247,Z2223,Z3575⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),(R (R Z2380 u109 109) u126 126),Z3799⟩,⟨(R u32 Z789 32),(R u34 Z1802 34),Z2679,Z3927⟩,⟨(R u82 Z1011 82),Z2040,Z3091,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1094 18),Z2067,Z3319⟩,⟨⟨(R Z401 u71 71),Z4134,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1328 82),Z2253,Z3635⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),Z2474,Z3860⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 Z1894 117),(R u62 Z2767 62),Z3950⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4056 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1178 u71 71) u119 119),(R u34 Z2128 34),Z3452⟩,⟨⟨(R u65 Z446 65),Z4163,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1392 u95 95) u123 123),Z2273,Z3719⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨Z934,Z1955,Z2901,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4090,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1211,(R Z2193 u59 59),Z3521⟩,⟨Z522,Z1428,(R u62 Z2339 62),Z3763⟩,⟨(R Z747 u31 31),Z1780,(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨(R u18 Z981 18),Z2014,Z2968,Z3992⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4112,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1259,Z2229,Z3582⟩,⟨(R Z564 u79 79),(R u32 Z1503 32),(R u63 Z2390 63),Z3823⟩,⟨(R u32 Z794 32),(R u98 Z1826 98),Z2690,Z3931⟩,⟨Z1025,Z2044,(R (R Z3096 u59 59) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),Z2080,Z3327⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,Z1341,Z2257,Z3644⟩,⟨Z626,(R u98 (R u65 Z1689 65) 98),(R (R Z2484 u111 111) u128 128),Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),(R u117 Z2783 117),Z3954⟩⟩,⟨⟨⟨Z172,(R Z4061 u93 93),Z172,Z172⟩,Z1182,(R u98 Z2148 98),Z3463⟩,⟨(R u65 Z452 65),(R u32 Z1399 32),Z2285,Z3732⟩,⟨Z707,Z1746,(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨Z948,(R u7 Z1965 7),(R Z2908 u119 119),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4097 u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1218,Z2200,Z3540⟩,⟨Z529,Z1440,Z2344,Z3771⟩,⟨(R u32 Z780 32),Z1791,Z2654,Z3918⟩,⟨(R u82 Z997 82),Z2020,(R u62 Z2977 62),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4117,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u18 Z1290 18),Z2233,Z3595⟩,⟨Z590,(R u32 Z1514 32),(R u63 Z2398 63),Z3829⟩,⟨Z799,(R u98 Z1836 98),Z2699,Z3936⟩,⟨Z1052,Z2051,(R Z3121 u123 123),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4046,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1126,Z2089,Z3337⟩,⟨⟨(R u1 Z417 1),(R Z4147 u121 121),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1363 u31 31) u59 59),Z2262,Z3670⟩,⟨Z632,(R u34 Z1719 34),Z2488,Z3875⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),Z2871,Z3959⟩⟩,⟨⟨⟨Z184,Z4081,Z184,Z184⟩,(R u32 Z1191 32),(R u98 Z2157 98),Z3488⟩,⟨Z498,(R u32 Z1406 32),(R Z2302 u61 61),Z3739⟩,⟨Z720,Z1763,(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨Z960,(R (R Z2005 u111 111) u119 119),Z2922,(R (R Z3978 u79 79) u121 121)⟩⟩,⟨⟨⟨Z275,Z4103,Z275,Z275⟩,(R Z1234 u96 96),(R Z2218 u111 111),Z3559⟩,⟨Z541,(R Z1468 u31 31),Z2351,Z3787⟩,⟨Z784,Z1796,Z2665,Z3922⟩,⟨(R u82 Z1007 82),Z2031,(R (R Z3016 u121 121) u126 126),Z4002⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4124 u109 109),(R u7 Z320 7),(R u7 Z320 7)⟩,(R u18 Z1299 18),Z2240,Z3615⟩,⟨Z600,(R u32 Z1617 32),Z2446,Z3835⟩,⟨Z821,(R u98 Z1841 98),(R u125 (R u117 Z2735 117) 125),Z3941⟩,⟨(R Z1070 u93 93),Z2055,(R u62 Z3197 62),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),Z2060,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z395,(R (R Z4130 u109 109) u121 121),Z395,Z395⟩,(R u82 Z1322 82),Z2247,Z3620⟩,⟨Z615,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2459 u64 64),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1875 u53 53),(R u125 (R u117 Z2746 117) 125),Z3947⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4053 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3437⟩,⟨⟨(R u1 Z426 1),(R Z4155 u121 121),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1388 u95 95),Z2269,Z3706⟩,⟨Z640,(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R (R Z2881 u55 55) u64 64),(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4086,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u32 Z1200 32),Z2174,Z3500⟩,⟨Z517,Z1418,Z2333,Z3759⟩,⟨(R u7 Z726 7),Z1777,(R (R Z2641 u119 119) u123 123),(R Z3908 u109 109)⟩,⟨Z967,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4108,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1248,Z2224,Z3577⟩,⟨Z554,Z1500,Z2384,Z3800⟩,⟨(R u32 Z791 32),(R u34 Z1810 34),Z2680,Z3928⟩,⟨(R u82 Z1012 82),Z2041,(R (R Z3092 u59 59) u64 64),(R Z4011 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4038,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1095 18),Z2070,Z3321⟩,⟨⟨(R Z402 u71 71),Z4135,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1329 82),Z2254,Z3639⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),Z2476,Z3861⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R u62 Z2768 62),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4057 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2131 34),Z3458⟩,⟨⟨(R u65 Z447 65),(R Z4165 u121 121),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1393 u95 95) u123 123),Z2275,Z3722⟩,⟨Z671,(R u98 Z1740 98),(R u98 (R u82 Z2577 82) 98),Z3885⟩,⟨Z935,Z1958,Z2904,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4092,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,(R Z2195 u59 59),Z3524⟩,⟨Z524,Z1429,(R u62 Z2341 62),Z3764⟩,⟨Z777,Z1781,Z2647,Z3914⟩,⟨(R u18 Z982 18),Z2016,Z2969,Z3993⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4114 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1264,Z2230,Z3589⟩,⟨Z565,(R u62 (R u32 Z1504 32) 62),(R u63 Z2392 63),Z3826⟩,⟨Z795,(R u98 Z1827 98),Z2691,Z3932⟩,⟨Z1037,Z2045,(R (R Z3118 u123 123) u128 128),(R Z4018 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1115 82),Z2083,Z3328⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,Z1343,Z2258,Z3651⟩,⟨Z628,(R u98 (R u65 Z1692 65) 98),(R (R Z2485 u111 111) u128 128),Z3868⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),Z2795,Z3955⟩⟩,⟨⟨⟨Z174,(R (R Z4062 u93 93) u121 121),Z174,Z174⟩,(R u32 Z1184 32),(R u98 Z2151 98),Z3465⟩,⟨Z486,(R u32 Z1400 32),(R Z2297 u61 61),Z3733⟩,⟨Z715,Z1751,Z2594,(R Z3897 u79 79)⟩,⟨Z950,(R u7 Z1971 7),(R (R Z2909 u119 119) u128 128),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4098 u121 121),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2205,Z3543⟩,⟨Z530,(R Z1441 u96 96),(R u62 Z2345 62),Z3773⟩,⟨Z781,Z1792,Z2655,(R Z3919 u79 79)⟩,⟨(R u82 Z998 82),Z2021,(R u62 Z2978 62),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4120,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u18 Z1293 18),Z2235,Z3596⟩,⟨Z593,(R u62 (R u32 Z1515 32) 62),(R u63 Z2401 63),Z3830⟩,⟨Z814,(R u98 Z1837 98),(R u125 (R u117 Z2731 117) 125),(R Z3937 u121 121)⟩,⟨(R u117 Z1053 117),Z2052,(R (R Z3122 u123 123) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4047 u121 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,Z2094,Z3339⟩,⟨⟨(R u1 Z420 1),(R Z4148 u121 121),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1364 u31 31) u59 59),Z2265,Z3684⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),(R Z2511 u53 53),Z3876⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z2872,(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z185,Z4082,Z185,Z185⟩,Z1192,(R u98 Z2160 98),Z3489⟩,⟨(R Z509 u66 66),(R u32 Z1407 32),Z2329,Z3741⟩,⟨Z721,Z1764,(R (R Z2616 u55 55) u59 59),(R Z3902 u93 93)⟩,⟨Z961,(R (R Z2006 u71 71) u111 111),Z2932,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z287,(R Z4104 u109 109),Z287,Z287⟩,Z1235,(R (R Z2219 u111 111) u123 123),Z3560⟩,⟨Z542,(R (R Z1469 u31 31) u61 61),Z2368,Z3789⟩,⟨(R u32 Z785 32),Z1799,Z2670,Z3923⟩,⟨(R u82 Z1008 82),Z2033,Z3071,Z4005⟩⟩,⟨⟨⟨(R u7 Z323 7),(R Z4125 u109 109),(R u7 Z323 7),(R u7 Z323 7)⟩,(R u18 Z1303 18),Z2241,Z3616⟩,⟨Z606,(R u32 Z1618 32),Z2448,Z3837⟩,⟨(R (R Z824 u79 79) u96 96),Z1850,(R u117 Z2736 117),Z3942⟩,⟨Z1076,Z2056,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4034 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z2064,Z3317⟩,⟨⟨Z399,(R Z4131 u109 109),Z399,Z399⟩,(R u82 Z1323 82),Z2250,Z3632⟩,⟨Z616,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2460 u64 64),Z3858⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1877 u53 53),(R (R u117 Z2749 117) u119 119),Z3948⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4054 u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1176 u71 71) u95 95),(R u34 Z2119 34),Z3439⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1389 u95 95) u123 123),Z2270,Z3716⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1944 98),(R (R Z2883 u55 55) u64 64),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4088,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u32 Z1202 32),Z2185,Z3505⟩,⟨Z518,Z1423,(R u62 Z2335 62),Z3760⟩,⟨(R u7 Z729 7),Z1778,(R (R Z2642 u119 119) u123 123),Z3909⟩,⟨(R u18 Z971 18),Z2011,Z2965,(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4110,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1254,Z2226,Z3578⟩,⟨Z558,(R u32 Z1501 32),(R u63 Z2385 63),Z3813⟩,⟨Z792,(R u34 Z1811 34),Z2681,Z3929⟩,⟨Z1021,Z2042,(R (R Z3093 u59 59) u64 64),(R Z4012 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4039,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),Z2076,Z3323⟩,⟨⟨(R Z403 u71 71),Z4137,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1332 82),Z2255,Z3641⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),Z2479,Z3862⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R Z2776 u53 53),Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4058 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2134 34),Z3460⟩,⟨(R u65 Z449 65),Z1394,Z2281,Z3724⟩,⟨Z694,(R u98 Z1742 98),(R u98 (R u82 Z2583 82) 98),Z3886⟩,⟨Z938,Z1959,(R (R Z2906 u119 119) u128 128),(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4095,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1214,(R Z2196 u59 59),Z3525⟩,⟨Z525,Z1430,Z2342,Z3765⟩,⟨Z778,Z1789,Z2652,(R Z3915 u121 121)⟩,⟨(R u18 Z983 18),Z2017,(R u62 Z2971 62),Z3995⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4115,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1286 u93 93) u121 121),Z2231,Z3591⟩,⟨Z575,(R u62 Z1510 62),(R u63 Z2394 63),Z3827⟩,⟨(R u32 Z796 32),(R u98 Z1828 98),Z2696,Z3933⟩,⟨(R Z1046 u53 53),Z2046,(R (R Z3119 u123 123) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4043,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1119 82),Z2086,Z3333⟩,⟨⟨(R u1 Z411 1),Z4145,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1344,Z2259,Z3661⟩,⟨Z630,(R u98 (R u65 Z1694 65) 98),(R (R Z2486 u111 111) u128 128),Z3873⟩,⟨(R u82 Z902 82),(R u34 Z1917 34),(R Z2805 u126 126),Z3957⟩⟩,⟨⟨⟨Z175,(R Z4063 u93 93),Z175,Z175⟩,(R u32 Z1187 32),(R u98 Z2152 98),Z3467⟩,⟨Z491,(R u32 Z1401 32),(R Z2299 u61 61),Z3735⟩,⟨Z718,Z1752,Z2597,Z3899⟩,⟨Z951,(R Z1979 u55 55),(R (R Z2910 u119 119) u128 128),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4099,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,Z2211,Z3546⟩,⟨Z531,(R Z1446 u96 96),(R u62 Z2348 62),Z3774⟩,⟨Z782,Z1794,Z2656,Z3920⟩,⟨(R u82 Z999 82),Z2025,Z2989,Z3999⟩⟩,⟨⟨⟨(R u7 Z318 7),(R Z4121 u121 121),(R u7 Z318 7),(R u7 Z318 7)⟩,(R u18 Z1296 18),Z2236,Z3613⟩,⟨Z595,(R u62 (R u32 Z1516 32) 62),(R u63 Z2402 63),Z3832⟩,⟨Z816,(R u98 Z1838 98),(R u117 Z2733 117),Z3938⟩,⟨(R u117 Z1059 117),Z2053,(R u62 Z3194 62),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1130,(R (R Z2111 u109 109) u121 121),Z3341⟩,⟨⟨(R u1 Z421 1),Z4149,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1366 u31 31) u59 59),Z2266,Z3686⟩,⟨Z634,(R u98 Z1730 98),(R Z2513 u53 53),Z3877⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),Z2875,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4083 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1196 32),(R u98 Z2161 98),Z3491⟩,⟨(R Z510 u66 66),(R u32 Z1411 32),Z2330,Z3745⟩,⟨Z722,Z1768,(R (R Z2619 u55 55) u59 59),Z3905⟩,⟨Z963,(R (R Z2007 u71 71) u119 119),(R (R Z2933 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨Z288,Z4105,Z288,Z288⟩,Z1236,(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨Z546,(R (R Z1470 u31 31) u61 61),Z2370,Z3793⟩,⟨Z786,(R u34 Z1800 34),Z2671,(R Z3924 u93 93)⟩,⟨(R u82 Z1009 82),Z2034,Z3086,Z4006⟩⟩,⟨⟨⟨Z353,(R Z4126 u109 109),Z353,Z353⟩,(R u18 Z1305 18),Z2242,Z3617⟩,⟨Z612,(R u32 Z1620 32),Z2450,Z3841⟩,⟨(R (R Z828 u79 79) u96 96),Z1852,(R u125 (R u117 Z2743 117) 125),Z3943⟩,⟨(R u18 Z1077 18),Z2057,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),Z2065,Z3318⟩,⟨⟨(R Z400 u71 71),Z4133,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u82 Z1325 82),Z2252,Z3633⟩,⟨Z617,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2472,Z3859⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 Z1881 117),Z2753,Z3949⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4055 u93 93) u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3441⟩,⟨⟨(R u65 Z443 65),(R Z4162 u121 121),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1390 u95 95) u123 123),Z2271,Z3718⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u98 Z1737 98),(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨Z917,(R u98 Z1948 98),(R (R Z2884 u55 55) u64 64),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4089,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1205,(R Z2191 u59 59),Z3517⟩,⟨Z519,Z1424,(R u62 Z2337 62),Z3762⟩,⟨(R u7 Z735 7),Z1779,(R (R Z2645 u119 119) u123 123),Z3911⟩,⟨(R u18 Z972 18),Z2013,(R u62 Z2966 62),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4111 u121 121),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1256,Z2228,Z3579⟩,⟨(R Z559 u79 79),(R u32 Z1502 32),(R u63 Z2388 63),Z3816⟩,⟨(R u32 Z793 32),(R u34 Z1813 34),Z2682,(R Z3930 u109 109)⟩,⟨Z1023,Z2043,(R (R Z3094 u59 59) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4040 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1113 82),Z2077,Z3325⟩,⟨⟨(R Z404 u71 71),(R Z4138 u121 121),(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1334 82),Z2256,Z3642⟩,⟨Z624,(R u34 (R u1 Z1669 1) 34),(R (R Z2482 u111 111) u128 128),Z3864⟩,⟨(R u18 Z890 18),(R u34 Z1910 34),(R u117 Z2782 117),Z3953⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4059 u93 93),(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2145 98),Z3462⟩,⟨(R u65 Z450 65),(R u32 Z1395 32),Z2283,Z3726⟩,⟨Z695,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨Z940,(R u7 Z1962 7),(R (R Z2907 u119 119) u128 128),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4096,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1215,Z2198,Z3539⟩,⟨Z528,Z1436,(R u62 Z2343 62),Z3769⟩,⟨Z779,Z1790,Z2653,Z3916⟩,⟨(R u18 Z985 18),Z2019,(R u62 Z2972 62),Z3996⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4116,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1288,Z2232,Z3593⟩,⟨Z588,(R u62 (R u32 Z1513 32) 62),(R u63 Z2396 63),Z3828⟩,⟨(R u32 Z797 32),(R u98 Z1829 98),Z2697,Z3934⟩,⟨(R Z1048 u53 53),Z2047,(R (R Z3120 u123 123) u128 128),Z4021⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u82 Z1120 82),Z2088,Z3335⟩,⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1355,Z2261,Z3663⟩,⟨Z631,(R u98 (R u65 Z1695 65) 98),(R Z2487 u128 128),Z3874⟩,⟨(R u82 Z903 82),(R u34 Z1922 34),Z2859,(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z176,Z4080,Z176,Z176⟩,(R u32 Z1190 32),(R u98 Z2154 98),Z3473⟩,⟨Z497,Z1404,(R Z2300 u61 61),Z3737⟩,⟨Z719,Z1754,Z2598,Z3900⟩,⟨Z952,Z1985,(R Z2911 u128 128),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4100,(R Z244 u71 71),(R Z244 u71 71)⟩,(R Z1230 u96 96),(R (R Z2217 u111 111) u123 123),Z3553⟩,⟨Z532,Z1453,(R u62 Z2349 62),Z3784⟩,⟨(R u32 Z783 32),Z1795,Z2664,Z3921⟩,⟨(R u82 Z1000 82),Z2028,Z3007,Z4000⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4122,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u18 Z1297 18),Z2239,Z3614⟩,⟨Z597,(R (R (R Z1548 u93 93) u96 96) u126 126),Z2435,Z3833⟩,⟨Z818,(R u98 Z1839 98),(R u125 (R u117 Z2734 117) 125),(R Z3940 u79 79)⟩,⟨(R u117 Z1065 117),Z2054,(R u62 Z3196 62),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4051 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1132 7),(R (R Z2115 u109 109) u121 121),Z3382⟩,⟨⟨(R u1 Z423 1),Z4150,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1367 u31 31) u59 59),Z2267,Z3691⟩,⟨Z637,(R u98 Z1731 98),(R Z2538 u121 121),Z3879⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z2878,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4084 u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1197 32),(R u98 Z2163 98),Z3495⟩,⟨Z512,(R u32 Z1412 32),Z2331,Z3756⟩,⟨Z723,Z1769,(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨Z964,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4106,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1242,(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨Z547,(R (R Z1471 u31 31) u61 61),(R (R Z2376 u109 109) u126 126),Z3794⟩,⟨(R u32 Z787 32),(R u34 Z1801 34),Z2678,Z3926⟩,⟨(R u82 Z1010 82),Z2039,Z3087,Z4009⟩⟩,⟨⟨⟨Z392,(R Z4127 u109 109),Z392,Z392⟩,(R u82 Z1316 82),Z2243,Z3618⟩,⟨Z613,(R u32 Z1623 32),(R Z2456 u64 64),Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R u125 (R u117 Z2744 117) 125),Z3944⟩,⟨(R u18 Z1081 18),Z2058,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
