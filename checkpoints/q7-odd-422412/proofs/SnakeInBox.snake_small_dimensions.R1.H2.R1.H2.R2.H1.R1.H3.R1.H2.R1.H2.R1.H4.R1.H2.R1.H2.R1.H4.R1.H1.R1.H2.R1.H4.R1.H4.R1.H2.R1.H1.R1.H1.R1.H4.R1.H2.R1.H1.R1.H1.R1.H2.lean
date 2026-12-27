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
private def s2575691 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117658213859356) (lf 90119) (lf 90119)) (lf 12416524425) (lf 62128917192781) (lf 134706483716275)) (node (node (lf 385031) (lf 12482797626) (lf 385031) (lf 385031)) (lf 92487031319405306755432466) (lf 66526426882133) (lf 1949918)) (node (node (lf 101715631349911) (lf 131956831289446) (lf 101715631349911) (lf 101715631349911)) (lf 4094124059) (lf 123709890928797) (lf 3473729)) (node (lf 53328528777233) (lf 56630687948871) (lf 136905372803273) (lf 3342709))) (node (node (node (lf 188423) (lf 1597475) (lf 188423) (lf 188423)) (lf 4094042157) (lf 47834460741651) (lf 139104933028083)) (node (node (lf 5570224147) (lf 12885729344) (lf 5570224147) (lf 5570224147)) (lf 93091568025198314593337364) (lf 136904298930391) (lf 3424537)) (node (lf 3959660571) (lf 35738222026781) (lf 1585320401054597152) (lf 3359055)) (node (lf 1008911880453062800) (lf 5973352521) (lf 15235375275) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 16643981347) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622125) (lf 6241853525) (lf 136905641238745)) (node (node (lf 117108525703317) (lf 16107724912) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558581) (lf 14967087315) (lf 3260709)) (node (lf 85835946946058649289785356) (lf 1441187618913452080) (lf 958565) (lf 3440993)) (node (lf 56628540203047) (lf 1679563) (lf 138554573168844) (lf 126453501706256))) (node (node (node (lf 13624500363) (lf 136351119769646) (lf 13624500363) (lf 13624500363)) (lf 132503030849681) (lf 48934106488855) (lf 8389501021)) (node (node (lf 118207768879251) (lf 14362124374) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719513) (lf 68725987057749) (lf 3277107)) (node (lf 157232310468630) (lf 1630403) (lf 1908841) (lf 3342697)) (node (lf 8486285992611741450374) (lf 14832771277) (lf 1657386792259289136) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 132506252353741) (lf 134156727894194)) (node (node (lf 97317584773261) (lf 123157785346106) (lf 97317584773261) (lf 97317584773261)) (lf 133603213598867) (lf 53332287348761) (lf 3227907)) (node (node (lf 119309428007063) (lf 133057014022256) (lf 119309428007063) (lf 119309428007063)) (lf 103916399648939) (lf 139103053717661) (lf 3178821)) (node (lf 88521223381137) (lf 98531217821732469624815622) (lf 1080992019110232232) (lf 3449251))) (node (node (node (lf 10134560903) (lf 1335374) (lf 10134560903) (lf 10134560903)) (lf 26941189349415) (lf 133605092925651) (lf 138555110105330)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 1396146674501730326) (lf 136903762043033) (lf 3277083)) (node (lf 102814874558611) (lf 68723839311917) (lf 1013431976714764496) (lf 3539279)) (node (lf 417827) (lf 14564270279) (lf 129757540335786) (lf 9663963152))) (node (node (node (lf 900812294115631238) (lf 100067235512366) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622097) (lf 7852433429) (lf 136905574121656)) (node (node (lf 1677910035) (lf 16644595832) (lf 1677910035) (lf 1677910035)) (lf 66524816023607) (lf 14832787611) (lf 3211559)) (node (lf 103914386186381) (lf 106115557171377) (lf 1612345848116068390) (lf 3539297)) (node (lf 88859811120682653817520134) (lf 1679437) (lf 1958119) (lf 138548129792016))) (node (node (node (lf 112710479093899) (lf 12214362166) (lf 112710479093899) (lf 112710479093899)) (lf 132504104607889) (lf 1540278906820018198) (lf 68727329235005)) (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297241) (lf 68725987057693) (lf 3359031)) (node (lf 4362346525) (lf 696397) (lf 66527500755017) (lf 3285391)) (node (lf 7046766631) (lf 14832738445) (lf 1085498367919587504) (lf 133051108442136)))) (node (node (node (node (lf 1597579) (lf 11677319203) (lf 1597579) (lf 1597579)) (lf 102816082649227) (lf 123709085524113) (lf 2007157)) (node (node (lf 936845489248239752) (lf 133053390143546) (lf 936845489248239752) (lf 936845489248239752)) (lf 1089973376418857106) (lf 53332287332377) (lf 3326211)) (node (node (lf 7969714099905612644488) (lf 138554706460786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366643826858) (lf 15101321431) (lf 3342661)) (node (lf 123705863938193) (lf 127008023044231) (lf 16040960203) (lf 3187075))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 14430134419) (lf 2039929)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 100617327796375) (lf 136904298930377) (lf 3408159)) (node (lf 12550643867) (lf 139100906021021) (lf 1013430876934635680) (lf 3424599)) (node (lf 1466531) (lf 15638077641) (lf 68727060930605) (lf 102264245534736))) (node (node (node (lf 221195) (lf 13087653934) (lf 221195) (lf 221195)) (lf 62126769446953) (lf 14832836821) (lf 1024115)) (node (node (lf 3691175955) (lf 15033172046) (lf 3691175955) (lf 3691175955)) (lf 35737953542169) (lf 14966939803) (lf 3162411)) (node (lf 121508719730837) (lf 106115490054304) (lf 131407143526567) (lf 3309923)) (node (lf 100616656707719) (lf 7315529805) (lf 62129722695761) (lf 95667712540696))) (node (node (node (lf 139275) (lf 123157516910646) (lf 139275) (lf 139275)) (lf 1466419) (lf 119311441649815) (lf 139104664395965)) (node (node (lf 963870385950048390) (lf 133055940280416) (lf 963870385950048390) (lf 963870385950048390)) (lf 136901614182553) (lf 16980386013) (lf 3522871)) (node (lf 6509830169) (lf 1745091) (lf 108807456308923179341512744) (lf 3457393)) (node (lf 7046897705) (lf 1504246261309063238) (lf 7852679267) (lf 10940022812)))) (node (node (node (node (lf 1105927) (lf 12482723875) (lf 1105927) (lf 1105927)) (lf 837765199679471754) (lf 1008921229187940496) (lf 68727597867093)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 123709622509781) (lf 3514795)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 53332555800609) (lf 3244363)) (node (lf 123708011454617) (lf 1646665) (lf 15906463915) (lf 3309947))) (node (node (node (lf 92918464454791) (lf 16107044899) (lf 92918464454791) (lf 92918464454791)) (lf 130853696299178) (lf 1744981) (lf 1693419988130267224)) (node (node (lf 7748434236364146507923) (lf 1597541) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828762948696850582) (lf 9150593986187843240136) (lf 3522847)) (node (lf 1286173) (lf 138551351550108) (lf 1089997568896155810) (lf 3244381)) (node (lf 1384611) (lf 15638012041) (lf 16980517101) (lf 9664315408))) (node (node (node (lf 11476770955) (lf 11677769774) (lf 11476770955) (lf 11476770955)) (lf 97318524493969) (lf 14832803989) (lf 2072701)) (node (node (lf 5838659591) (lf 16241279054) (lf 5838659591) (lf 5838659591)) (lf 66524816023593) (lf 122060556288154) (lf 3457327)) (node (lf 8117414155484147122316) (lf 581699) (lf 8781695141208057757862) (lf 3457383)) (node (lf 127005875364007) (lf 14027432139) (lf 1657386792527921232) (lf 10201096216))) (node (node (node (lf 5301985297) (lf 133053121708086) (lf 5301985297) (lf 5301985297)) (lf 32439284424723) (lf 999917878962077846) (lf 139104597278908)) (node (node (lf 84628054252200188107210760) (lf 16107044965) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1116998273120665752) (lf 16980353229) (lf 3350935)) (node (lf 18143888220177) (lf 116561924391106) (lf 132506789404873) (lf 3359091)) (node (lf 15637749927) (lf 53331750412361) (lf 7718330451) (lf 105563585773596))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155772080156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 62128917192777) (lf 134706483585203)) (node (node (lf 647175) (lf 13087752250) (lf 647175) (lf 647175)) (lf 102816619585683) (lf 48934106603545) (lf 3162371)) (node (node (lf 119307817394327) (lf 133056342933606) (lf 119307817394327) (lf 119307817394327)) (lf 3959840811) (lf 139103322218701) (lf 3506497)) (node (lf 53330676293661) (lf 47834057990151) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 319495) (lf 1335363) (lf 319495) (lf 319495)) (lf 7315267629) (lf 63227757748243) (lf 136905641320661)) (node (node (lf 3422773267) (lf 126456722931776) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 123709622509721) (lf 3490073)) (node (lf 3959644179) (lf 68723839311931) (lf 12986944727638820388896) (lf 3440975)) (node (lf 1335331) (lf 5436416009) (lf 130857723248842) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 16644333688) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688749) (lf 7852466261) (lf 136905641107641)) (node (node (lf 116558434312338) (lf 16241279043) (lf 116558434312338) (lf 116558434312338)) (lf 66524279136309) (lf 14967087307) (lf 3309861)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 1892455) (lf 3473761)) (node (lf 56628003266567) (lf 13758980235) (lf 1974511) (lf 131951059927056))) (node (node (node (lf 42334217805837) (lf 138550143057966) (lf 42334217805837) (lf 42334217805837)) (lf 106114751733905) (lf 1540279456911474758) (lf 8389500989)) (node (node (lf 100615582834823) (lf 126458199326806) (lf 100615582834823) (lf 100615582834823)) (lf 136902151184567) (lf 53332555767837) (lf 3309875)) (node (lf 1318945) (lf 1663171) (lf 66528037642343) (lf 3244397)) (node (lf 8486322021408760414342) (lf 15906513101) (lf 132507057856721) (lf 10201374744)))) (node (node (node (node (lf 1597575) (lf 133051376877596) (lf 1597575) (lf 1597575)) (lf 32438747504683) (lf 123709085556881) (lf 134156727763122)) (node (node (lf 114910844559501) (lf 12483076154) (lf 114910844559501) (lf 114910844559501)) (lf 837769598262853778) (lf 66526426882121) (lf 3260675)) (node (node (lf 119307817394325) (lf 136355548954736) (lf 119307817394325) (lf 119307817394325)) (lf 103916399648923) (lf 139103053652125) (lf 3227973)) (node (lf 106113677893785) (lf 127008023060679) (lf 1117020816129196200) (lf 3473785))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 118211795902611) (lf 136355885498580)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 1396146124410372118) (lf 136904298930389) (lf 3326235)) (node (lf 10537361555) (lf 68723839311901) (lf 1013431976714764448) (lf 3277139)) (node (lf 811043) (lf 15638012103) (lf 130857051963562) (lf 10939924496))) (node (node (node (lf 1138699) (lf 102266258800686) (lf 1138699) (lf 1138699)) (lf 62126769446959) (lf 14564368595) (lf 136905573990584)) (node (node (lf 3691192343) (lf 16912449603) (lf 3691192343) (lf 3691192343)) (lf 31339772715033) (lf 14832722075) (lf 3227943)) (node (lf 121508719763613) (lf 106115557105825) (lf 1612345298024710182) (lf 3162467)) (node (lf 100617059377319) (lf 6241755211) (lf 1958063) (lf 85772107743256))) (node (node (node (lf 112710479126669) (lf 13087719478) (lf 112710479126669) (lf 112710479126669)) (lf 864788446912512144) (lf 119311441748167) (lf 14020088509751603462204)) (node (node (lf 118209782145159) (lf 138552827412566) (lf 118209782145159) (lf 118209782145159)) (lf 106115288604825) (lf 12839492372788570325020) (lf 3424567)) (node (lf 6509830173) (lf 11953940565911115726914) (lf 66527500754985) (lf 3375473)) (node (lf 3825606697) (lf 15906480269) (lf 1085498367919390896) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 11678277678) (lf 1335443) (lf 1335443)) (lf 12550791339) (lf 132505178546321) (lf 68727597867123)) (node (node (lf 936845490254913676) (lf 136351925076026) (lf 936845490254913676) (lf 936845490254913676)) (lf 3825639475) (lf 66526963769417) (lf 3350935)) (node (node (lf 7969822190145161576596) (lf 138555109113976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366643826842) (lf 1827031) (lf 3162439)) (node (lf 123708011454621) (lf 963880284776317062) (lf 16040960171) (lf 3219847))) (node (node (node (lf 891803995751907463) (lf 1335397) (lf 891803995751907463) (lf 891803995751907463)) (lf 96768768688294) (lf 133605092909203) (lf 66528306077785)) (node (node (lf 12013756563) (lf 14362894422) (lf 12013756563) (lf 12013756563)) (lf 828762948696850582) (lf 123709622395033) (lf 3440927)) (node (lf 12550627475) (lf 139101174472861) (lf 1859683) (lf 3473751)) (node (lf 1859747) (lf 14027399305) (lf 62129722466349) (lf 105562780467216))) (node (node (node (lf 352267) (lf 11677581358) (lf 352267) (lf 352267)) (lf 62126769446929) (lf 16443449557) (lf 1024059)) (node (node (lf 5838659603) (lf 827470) (lf 5838659603) (lf 5838659603)) (lf 66524816023605) (lf 14161633435) (lf 3309867)) (node (lf 8117288054694580748428) (lf 106115489988768) (lf 127008828350631) (lf 3342691)) (node (lf 127005875314855) (lf 5436448781) (lf 62129722695729) (lf 100065759117336))) (node (node (node (lf 139271) (lf 12214640694) (lf 139271) (lf 139271)) (lf 32439284441139) (lf 999917878962176198) (lf 139104127525053)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (lf 864792845495894168) (lf 15101304989) (lf 3211577)) (node (lf 4362346513) (lf 1679561) (lf 108807751456828358694338600) (lf 3482023)) (node (lf 11879653543) (lf 1712209) (lf 7852679251) (lf 95667980976156)))) (node (node (node (node (lf 73735) (lf 12483584058) (lf 73735) (lf 73735)) (lf 4094009387) (lf 1080978823225868432) (lf 68727597867061)) (node (node (lf 1812111379) (lf 12885540928) (lf 1812111379) (lf 1812111379)) (lf 7852204085) (lf 136903762043093) (lf 3547567)) (node (lf 1269787) (lf 1548349) (lf 1585320401323098192) (lf 3293515)) (node (lf 123708011454609) (lf 5436416071) (lf 16040878283) (lf 3342715))) (node (node (node (lf 110510650499207) (lf 16107462768) (lf 110510650499207) (lf 110510650499207)) (lf 130853696299174) (lf 5973385299) (lf 1693419988130267192)) (node (node (lf 46732801187861) (lf 15435874371) (lf 46732801187861) (lf 46732801187861)) (lf 101167352037526) (lf 8265118743802991411352) (lf 3178789)) (node (lf 33537051025429) (lf 1581121) (lf 827491) (lf 3318163)) (node (lf 1376418) (lf 8560262142083443769480) (lf 16175177933) (lf 117657408552976))) (node (node (node (lf 13624254603) (lf 126455514972206) (lf 13624254603) (lf 13624254603)) (lf 132503030849705) (lf 16443416725) (lf 8389566573)) (node (node (lf 5838921751) (lf 16643981390) (lf 5838921751) (lf 5838921751)) (lf 66524816023577) (lf 120960373571738) (lf 3506479)) (node (lf 8117414157133615890572) (lf 614467) (lf 1044962122311188646) (lf 3506535)) (node (lf 127005338427527) (lf 14832738507) (lf 1657386792527921200) (lf 13087473688))) (node (node (node (lf 385035) (lf 136351656640566) (lf 385035) (lf 385035)) (lf 63225878470707) (lf 999917328870719638) (lf 139104060407996)) (node (node (lf 84122774184073) (lf 16241279077) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 14832738461) (lf 3375425)) (node (lf 35736342732825) (lf 1630279) (lf 132506789404841) (lf 3178869)) (node (lf 12416589993) (lf 62128917192783) (lf 7718199347) (lf 10469531676))))) (node (node (node (node (node (lf 1138823) (lf 10469810204) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 53331750363153) (lf 133605898215603)) (node (node (lf 647215) (lf 12482887738) (lf 647215) (lf 647215)) (lf 133603213631667) (lf 53332287348809) (lf 3187075)) (node (node (lf 101715094462601) (lf 136354877866086) (lf 101715094462601) (lf 101715094462601)) (lf 3959840795) (lf 123709890863261) (lf 3522881)) (node (lf 53328528744465) (lf 56630151012359) (lf 132506789159081) (lf 3375481))) (node (node (node (lf 581639) (lf 1597603) (lf 581639) (lf 581639)) (lf 7315365933) (lf 12470512450370236071954) (lf 139104664576213)) (node (node (lf 5570256915) (lf 131954281152576) (lf 5570256915) (lf 5570256915)) (lf 1396146674501828646) (lf 136903762043081) (lf 3522841)) (node (lf 3959644171) (lf 68723839311925) (lf 123710025179345) (lf 3457359)) (node (lf 319523) (lf 7047159881) (lf 130857723248810) (lf 83572547584016))) (node (node (node (lf 110512261177481) (lf 16912449571) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622121) (lf 7852499029) (lf 136904835801273)) (node (node (lf 116558702747794) (lf 16241942642) (lf 116558702747794) (lf 116558702747794)) (lf 35737953558569) (lf 14967087259) (lf 3326245)) (node (lf 88521223397525) (lf 1441187618913386528) (lf 1612345848116297798) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 13758980235) (lf 16175194343) (lf 133050571571216))) (node (node (node (lf 86321394720907) (lf 102266795671606) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607913) (lf 1540279456911474710) (lf 8389369917)) (node (node (lf 118207768879239) (lf 131955757547606) (lf 118207768879239) (lf 118207768879239)) (lf 101717107875993) (lf 68725987057741) (lf 3326259)) (node (lf 2214830105) (lf 1728707) (lf 62129454243913) (lf 3309933)) (node (lf 1384489) (lf 14027432077) (lf 132507057856689) (lf 126454038577176)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 10994466657705893576714) (lf 132505178579089) (lf 1099011914909499570)) (node (node (lf 792721505079361672) (lf 126456320278586) (lf 792721505079361672) (lf 792721505079361672)) (lf 1089973376620322978) (lf 66526426882073) (lf 3285391)) (node (node (lf 119309428007061) (lf 138554572243056) (lf 119309428007061) (lf 119309428007061)) (lf 103916399583387) (lf 9298167940976408625308) (lf 3260741)) (node (lf 123705863938201) (lf 118210990497927) (lf 1117024664621220008) (lf 3506553))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 3154468903) (lf 16309199059) (lf 138554908754132)) (node (node (lf 10403111059) (lf 639043) (lf 10403111059) (lf 10403111059)) (lf 101717107957927) (lf 123709622493337) (lf 3391773)) (node (lf 102814874558603) (lf 106115557187741) (lf 1013431976714698912) (lf 3342675)) (node (lf 1368227) (lf 13490512009) (lf 1941613) (lf 95667175669776))) (node (node (node (lf 106507) (lf 105564793733166) (lf 106507) (lf 106507)) (lf 62125695688721) (lf 14832804051) (lf 1121530463204868280)) (node (node (lf 5838675991) (lf 16913031292) (lf 5838675991) (lf 5838675991)) (lf 66524279136297) (lf 14967005387) (lf 3309863)) (node (lf 103914386137229) (lf 869298094524989600) (lf 128108608643271) (lf 3228003)) (node (lf 96218610196615) (lf 7315497035) (lf 16040911023) (lf 10200834072))) (node (node (node (lf 112159850864778) (lf 12214452278) (lf 112159850864778) (lf 112159850864778)) (lf 1080969475564880040) (lf 119311441748119) (lf 139104664527069)) (node (node (lf 819738705199775878) (lf 126458870415456) (lf 819738705199775878) (lf 819738705199775878)) (lf 136902151184553) (lf 15101305045) (lf 3473719)) (node (lf 2214797329) (lf 1646787) (lf 66528037642313) (lf 3408241)) (node (lf 3288670217) (lf 5436465223) (lf 1085498367650955440) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 12214255651) (lf 1597587) (lf 1597587)) (lf 11745452171) (lf 132506252353681) (lf 66528306159701)) (node (node (lf 936845490254913672) (lf 138550948364346) (lf 936845490254913672) (lf 936845490254913672)) (lf 4094074931) (lf 53332287234073) (lf 3449251)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 1843297) (lf 3342663)) (node (lf 106113677861009) (lf 1035937878814244998) (lf 15906660555) (lf 3244411))) (node (node (node (lf 9740205152083120300038) (lf 15435874339) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1071953480082866342) (lf 16309182611) (lf 66528306077753)) (node (node (lf 14161240211) (lf 15033172035) (lf 14161240211) (lf 14161240211)) (lf 101167352135846) (lf 136904298930329) (lf 3473695)) (node (lf 12550627467) (lf 105565801365660) (lf 13060808269526108487714) (lf 3490135)) (node (lf 434221) (lf 15638143177) (lf 13429734148748914294828) (lf 9664225296))) (node (node (node (lf 614411) (lf 117659421818926) (lf 614411) (lf 614411)) (lf 91880723694654925561987088) (lf 14564368533) (lf 942139)) (node (node (lf 47832446984211) (lf 15435874382) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119897) (lf 122060556353738) (lf 3359023)) (node (lf 8117414157133615939732) (lf 106115221553312) (lf 1071984270166999238) (lf 3359079)) (node (lf 127004935774343) (lf 7315628109) (lf 62129722499121) (lf 102264782405656))) (node (node (node (lf 385041) (lf 126456051843126) (lf 385041) (lf 385041)) (lf 30240126951443) (lf 8191327264458147414166) (lf 139104597410012)) (node (node (lf 31338296188951) (lf 138553498501216) (lf 31338296188951) (lf 31338296188951)) (lf 1116998273120780456) (lf 16980353237) (lf 3359035)) (node (lf 6509830161) (lf 1745097) (lf 108807751488355205353373736) (lf 3506545)) (node (lf 12416524455) (lf 53331750412365) (lf 7852679219) (lf 100066027552796)))) (node (node (node (node (lf 2617319431) (lf 12885426211) (lf 2617319431) (lf 2617319431)) (lf 3020251149) (lf 1728595) (lf 112434528969722038816768052)) (node (node (lf 3422724115) (lf 117660629778496) (lf 3422724115) (lf 3422724115)) (lf 4094074901) (lf 119311441764505) (lf 3211529)) (node (lf 1946378259) (lf 35738222026805) (lf 1585320401323098144) (lf 3342667)) (node (lf 1008894837687255184) (lf 7047028807) (lf 16040878251) (lf 3375485))) (node (node (node (lf 92919001325703) (lf 16241279011) (lf 92919001325703) (lf 92919001325703)) (lf 130853629149350) (lf 6241820755) (lf 1693419988130136120)) (node (node (lf 10182981059645284720658) (lf 15436636262) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 100617260679318) (lf 9150562459341049888920) (lf 3195173)) (node (lf 51131384569883) (lf 35738222010417) (lf 860261) (lf 3375457)) (node (lf 1368103) (lf 1663051) (lf 16980484301) (lf 123154966773776))) (node (node (node (lf 11476885643) (lf 131953073193006) (lf 11476885643) (lf 11476885643)) (lf 106114751783057) (lf 9003002018649834406036) (lf 8389566557)) (node (node (lf 47832446984199) (lf 16912449614) (lf 47832446984199) (lf 47832446984199)) (lf 94298575369917379513745432) (lf 122059885199514) (lf 3522863)) (node (lf 270359) (lf 680003) (lf 1071984270166769830) (lf 3539303)) (node (lf 127005875298439) (lf 15906480331) (lf 13577312604388730732592) (lf 10201186328))) (node (node (node (lf 647179) (lf 138550679928886) (lf 647179) (lf 647179)) (lf 63225610002451) (lf 1777753) (lf 1139544861982818492)) (node (node (lf 101715094462613) (lf 16643981413) (lf 101715094462613) (lf 101715094462613)) (lf 4094124083) (lf 16980353181) (lf 3408193)) (node (lf 53328528777241) (lf 47834058006599) (lf 136904835915977) (lf 3277173)) (node (lf 11879653513) (lf 53331750412305) (lf 13651113095330339110962) (lf 13087506460))))) (node (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 62128917192721) (lf 134156727894226)) (node (node (lf 3288604689) (lf 117660227125306) (lf 3288604689) (lf 3288604689)) (lf 133602945163411) (lf 66526963769431) (lf 3195139)) (node (node (lf 119307280507017) (lf 138553901154406) (lf 119307280507017) (lf 119307280507017)) (lf 11584825526706189451290) (lf 139103322218653) (lf 3547567)) (node (lf 53330676293657) (lf 98530627489893313900199942) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 4765048839) (lf 639011) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 14430150867) (lf 139104933028053)) (node (node (lf 10134659219) (lf 133053792796736) (lf 10134659219) (lf 10134659219)) (lf 1396146674501828630) (lf 119311441666201) (lf 3244315)) (node (lf 10404224881745549475850) (lf 35738221912093) (lf 123709890896033) (lf 3490127)) (node (lf 352291) (lf 14027399367) (lf 130857723052202) (lf 85771570872336))) (node (node (node (lf 110512261243017) (lf 16912769148) (lf 110512261243017) (lf 110512261243017)) (lf 62125695688745) (lf 6241820693) (lf 136905574121688)) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 14832787659) (lf 3162407)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 1612345848116297766) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 1663115) (lf 16175194287) (lf 136349106503696))) (node (node (node (lf 112709673787531) (lf 105565330604086) (lf 112709673787531) (lf 112709673787531)) (lf 132503030800529) (lf 1540279456911376406) (lf 68727329366109)) (node (node (lf 118209782161559) (lf 133055269191766) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297257) (lf 53332555702301) (lf 3424565)) (node (lf 2214830097) (lf 1859779) (lf 62129454243881) (lf 3342701)) (node (lf 3825541159) (lf 15906611405) (lf 1085498367919587536) (lf 131951596797976)))) (node (node (node (node (lf 1335435) (lf 138548935098396) (lf 1335435) (lf 1335435)) (lf 10994520700901422022666) (lf 132506252353737) (lf 133605831098546)) (node (node (lf 936836693155217544) (lf 131953878499386) (lf 936836693155217544) (lf 936836693155217544)) (lf 1089971177395601554) (lf 66526963769429) (lf 3293443)) (node (node (lf 6789122479188201341064) (lf 136355683172466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 102816351084699) (lf 1843423) (lf 3293509)) (node (lf 106113677893777) (lf 127007083520135) (lf 16040960227) (lf 3539321))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 1360113478899417126) (lf 16309215443) (lf 138555110105300)) (node (node (lf 12013723795) (lf 1597518) (lf 12013723795) (lf 12013723795)) (lf 101717107957911) (lf 136903762026649) (lf 3359007)) (node (lf 10537361547) (lf 139101174472891) (lf 1013431976446263456) (lf 3359063)) (node (lf 1400995) (lf 14564335817) (lf 68727060930637) (lf 100065222246416))) (node (node (node (lf 2885787659) (lf 11677491246) (lf 2885787659) (lf 2885787659)) (lf 62126769446957) (lf 16443416787) (lf 136904768684216)) (node (node (lf 47832447000599) (lf 14362001486) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 14967005339) (lf 3326247)) (node (lf 121506572181645) (lf 106115490054320) (lf 128108608643239) (lf 3260771)) (node (lf 127005338443943) (lf 6241787981) (lf 1974385) (lf 10939990040))) (node (node (node (lf 112160656171146) (lf 117659958689846) (lf 112160656171146) (lf 112160656171146)) (lf 1080961229026295952) (lf 122610110881943) (lf 139104664527037)) (node (node (lf 963853893275631750) (lf 131956428636256) (lf 963853893275631750) (lf 963853893275631750)) (lf 136902151184537) (lf 15101305037) (lf 3506487)) (node (lf 4362346521) (lf 1679555) (lf 66528037642281) (lf 3441009)) (node (lf 7046832169) (lf 5302214727) (lf 1990771) (lf 10469269532)))) (node (node (node (node (lf 873787397950750854) (lf 12215148598) (lf 873787397950750854) (lf 873787397950750854)) (lf 12550758539) (lf 1080987069898653896) (lf 66528306159669)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187605) (lf 66526963769369) (lf 3482023)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 53332555800657) (lf 3162443)) (node (lf 123705863905425) (lf 1035945575395639430) (lf 15906660523) (lf 3277179))) (node (node (node (lf 84122371432583) (lf 15436374118) (lf 84122371432583) (lf 84122371432583)) (lf 1071953480082866342) (lf 8929188018558074372242) (lf 66527500640313)) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (lf 101167352135830) (lf 136903761928345) (lf 3490079)) (node (lf 837755303000948874) (lf 138551150198940) (lf 16309346531) (lf 3539287)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 13429788191944442740780) (lf 13087408144))) (node (node (node (lf 10403029131) (lf 123156980039726) (lf 10403029131) (lf 10403029131)) (lf 106114751783081) (lf 16443482325) (lf 207816020082746)) (node (node (lf 3691175943) (lf 16107044942) (lf 3691175943) (lf 3691175943)) (lf 35737953443865) (lf 122060556353690) (lf 3440943)) (node (lf 8117414157133615939724) (lf 1597507) (lf 1071984270166999206) (lf 3424615)) (node (lf 100617059360903) (lf 100344827939109294114947084) (lf 62129454063665) (lf 105563317338136))) (node (node (node (lf 647185) (lf 131953610063926) (lf 647185) (lf 647185)) (lf 63225610018867) (lf 999917878962176150) (lf 139104597409980)) (node (node (lf 84628054252200188107210772) (lf 15435874405) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1116994424628641944) (lf 14832803997) (lf 3391803)) (node (lf 6510092321) (lf 1745101) (lf 136905372803303) (lf 3539313)) (node (lf 11342766217) (lf 62127843434573) (lf 64329148424243) (lf 102265050841116)))) (node (node (node (node (lf 4764803079) (lf 12886237248) (lf 4764803079) (lf 4764803079)) (lf 7315234859) (lf 63227757764691) (lf 112434676543674628493180980)) (node (node (lf 5570207763) (lf 123158187999296) (lf 5570207763) (lf 5570207763)) (lf 7852236853) (lf 123709622509769) (lf 3178773)) (node (lf 1946378251) (lf 35738222026797) (lf 1585320401323032608) (lf 3391821)) (node (lf 1008911880453062808) (lf 4899528713) (lf 16040681643) (lf 3391869))) (node (node (node (lf 110511187370119) (lf 16241680498) (lf 110511187370119) (lf 110511187370119)) (lf 1450033) (lf 7852433491) (lf 1693419987324829752)) (node (node (lf 86321931657363) (lf 16107044931) (lf 86321931657363) (lf 86321931657363)) (lf 1515577) (lf 9150593986187708924056) (lf 3227941)) (node (lf 51131384569877) (lf 35737953509409) (lf 893029) (lf 3408225)) (node (lf 30239724199943) (lf 1486229663507824650) (lf 139104396091597) (lf 9664503824))) (node (node (node (lf 13624369291) (lf 133052584837166) (lf 13624369291) (lf 13624369291)) (lf 132504104607919) (lf 1761367) (lf 8389566525)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 1810525) (lf 3309873)) (node (lf 221207) (lf 811075) (lf 1071983720075411622) (lf 3309929)) (node (lf 6715398561535624495238) (lf 13758980237) (lf 1657386792527724592) (lf 117657945423896))) (node (node (node (lf 5301985291) (lf 105565599039546) (lf 5301985291) (lf 5301985291)) (lf 92487031301390908245950482) (lf 53332287348821) (lf 1958111)) (node (node (lf 119307280507029) (lf 16912449637) (lf 119307280507029) (lf 119307280507029)) (lf 4094124075) (lf 139103322218709) (lf 3440961)) (node (lf 35736342732817) (lf 56630151028807) (lf 136904835915945) (lf 3309941)) (node (lf 15637815465) (lf 62127843434513) (lf 134706483716307) (lf 10469621788))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16da48ac42f08e5 0x94c42649178a7e 0x92c3d94919849a 0xfc248cc9190f5a) (w 0xebc1bc491b87f6 0x247e48c85e0923b 0x1aba490c7a30ea9 0x248e37d86af8f46)) (q (w 0x158c479492582c2 0x1e8c37d492791da 0x23bc24b87e69253 0x1a6c382492b9216) (w 0xc4a496c3470e0b 0x1e243c3492f8236 0x18ec499c6ff1263 0x24de3c4876e926b))) (q (q (w 0x14dc2aa49398f0e 0x24f625383789277 0x1d0249fc7a30da9 0x250e3c389418f12) (w 0x251e31e89458a42 0x18e24a4c1770a41 0x1abc39e494b8ac6 0x253e3d18784929b)) (q (w 0x1e1e34a87870c79 0x1e124a8c7a30e79 0x252c2a289539242 0x1e8c37a49558ac6) (w 0x240420387c08deb 0x1c3c39d86c292af 0x1d624acc36b036e 0x7d415b495b8d2e)))) (q (q (q (w 0x24a436a495d857a 0x24a64a786e88dab 0x257e1b183670b45 0x24724b0c1f90b19) (w 0x1e8c3b5496387b2 0x259e4a1863c92cb 0x1d8a4b4c69b0d71 0x16dc35f87638f06)) (q (w 0x1d8c385496b836e 0x8f22dbc36b0b6e 0x70411747638426 0x38c0eb82ba92db) (w 0x25c62ff85a292df 0xd1a4b9c11b0629 0x37c15b49758496 0x25e6072847892ef))) (q (q (w 0x25ee48081d310ed 0x1ef248fc563123d 0x17824bec17702e6 0x1dac1a385210c6e) (w 0x5a31bc6fb0e7a 0xa924bfc1b10512 0xebc23c49818592 0x25943aa4983874e)) (q (w 0xc6c49749858bb2 0x261e37a86fa925f 0x55a4c4c5b90bcd 0x112c4b141578666) (w 0x136426b852b0a5a 0x7642ab498b8a1e 0x263e2e28577131b 0x168a4c8c6210c15))))) (q (q (q (q (w 0xcb444a49938b72 0xcc443f49959156 0x191a4cac9950666 0xcc418949978b02) (w 0x22cc41680169333 0x26763a387449337 0x268628f899f8e06 0xd524d1c7730e49)) (q (w 0x103c29749a584ca 0x1c9e3a38726934f 0x147a34ac6950dd5 0x4bc00b46eb929a) (w 0x1e8437b49a98256 0x26864d083448def 0x26ae42388cd002d 0x207e44c881f002d))) (q (q (w 0x26b641888b7002d 0x206e441881b002d 0x140e28184ff06f1 0x24f24d7c2eb0375) (w 0x1a5c36c493d893a 0x4400a81368db3 0xd8c1b284d49363 0x26d63d186e89367)) (q (w 0x1bea4dbc9330c79 0x26ee15489b9936a 0xaa44dec6990ddd 0x258c26a49bf8d6e) (w 0x270628784f10a5a 0x1acc4e1c7890e61 0x1cba4e3c467138b 0x272e3c289c98f46)))) (q (q (q (w 0x1a5435949cd88ce 0x21ac40b8016939f 0x1a6e34d86dc902f 0x23a236ec9c30e45) (w 0x274644e886f0592 0x21ea4e9c4f906f1 0x2756438886f090e 0x1e7a4ebc9c90e79)) (q (w 0x1a6435b479f8f42 0x1ade0fc81ba8d33 0x21c444f82c911e5 0xcbc42389ae93b3) (w 0xa0434686e093b7 0x20b40dd468d8d82 0x20b6384836a8d83 0x26bc0d781b10621))) (q (q (w 0x211e42381ba93bb 0x1a4e0db86930d89 0x192a362c2110479 0x144434049df8c42) (w 0x278e09a831493c3 0x1ade0d686b70c9d 0xc424f2c32f0625 0xd124f3c31300ba)) (q (w 0x10c423b49e9933e 0x6b40d882bc93d7 0x27be109823493db 0x27c61b0836508f5) (w 0x18224f9c2130b4d 0x14dc2d249f58c42 0x27e60ec823a93ef 0x1cf44fdc7a30e41)))))) (q (q (q (q (q (w 0x241c2bb890c93fb 0x2806310864693ff 0x6ea501c5bf0bd5 0x256c39948319062) (w 0x11640a880c4940b 0x1e243914151814e 0x7642e6855c940f 0x282e0ec823c9413)) (q (w 0x28364468321100d 0x283e3f9832b10c5 0x28461b083670abd 0x5a509c67f0d89) (w 0x5a50ac81310a2 0x5a4f6c9f113da 0x8e2414c8af1052 0x10ac23b4a178422))) (q (q (w 0x6b40f0442b893a 0x17a41d8858a83c3 0x95c11d4a198bd6 0x4844034a1b8396) (w 0xa0c15b4a1d911a 0xed42f64a1f81be 0x1a5c3b84a21875e 0x215424388609447)) (q (w 0x289e03a8856944b 0x1de2514c0590119 0x9c418847798f46 0x148a515c31b0412) (w 0x80c1dd45239286 0x28be3c88682945b 0x28c60db80030d76 0x18f2519c5610c75)))) (q (q (q (w 0x125c31e46158c2a 0x115622a80c4946b 0xa51bc3b70091 0x18fa341c6850d06) (w 0x1faa342c2a91252 0x213251cc2c70592 0x28f64248a3b8592 0x28d251fc2cf0c79)) (q (w 0x125c2918a35859e 0x29060e0854a8a47 0x1bb229cc1b30a71 0x17c2d54a438d2e) (w 0x158c31f4a4580ba 0x29262dc85a4948f 0x1c024b2c9650e41 0x184433a46978d2e))) (q (q (w 0x293610982389497 0xd1c34bc6970ee1 0x184418d86788ee3 0x29462dc8674949f) (w 0x13544e9c4f513a5 0x4cc21884dc94a7 0x295e229862a94ab 0xd0c52cc9b9054d)) (q (w 0x24f4070847494b7 0x16b45254a5d802a 0x2986264831494bf 0x19e2531c0750f79) (w 0x135a532c4df0c22 0x7cc11c4a678266 0x290e521875894d3 0x10da535c4df14bd))))) (q (q (q (q (w 0x98c0464a6d889e 0x29c612c809094df 0x29ce18d85ad0cf5 0x137253ac4570cf5) (w 0x151253bc36306ca 0x1e4438b4a798ac2 0x29ee30988dc8e2f 0x1f0a53ec32f0cf1)) (q (w 0x89c125885d0492 0x2a0616788a894ff 0x1d5a541c42f09b9 0x13bc1bc4a858f12) (w 0xb4018847a950f 0x2a2e22883789513 0x162a4a7c94f0e41 0x162e2f385eb03fe))) (q (q (w 0xde2546c45306f1 0xde2547c453076e 0xde2548c499093e 0x13b45434a938962) (w 0x2a5e246863c952b 0x162254cc2710631 0x2a6e323864b0406 0x78254ec3c709b9)) (q (w 0x2a8615b8a9f83ea 0x1f3c00b4aa3857a 0x1a5415347cf8fb6 0xc5178708954b) (w 0x182c46c4a2f86d6 0x9cc13c8a30954f 0x2aae338862e9553 0xbda0dcc1b9002d)))) (q (q (q (w 0xbde1a9835103f6 0xaf2207c40f06f1 0xf842954aad850a 0xddc25e8aaf8a5e) (w 0xa1418c4ab186e6 0x14b41d7852a9567 0x2ade2298674956b 0xde255cc5870c8d)) (q (w 0xea41c94045808a 0x27a64f4851c9577 0x1dd255ec4070a41 0x10bc23b4abf8e8e) (w 0x13e41e084d89583 0x25e649e89789587 0x135c562c4570c0d 0x122428e4ac7885a))) (q (q (w 0x2b2e27886789593 0x2b3632382030c95 0x2b3e23d83a908ed 0x242346c68d036d) (w 0x27da568c3e107d2 0x271423249f78b92 0x16543034ad382c2 0x253428e4ad58cea)) (q (w 0x46c26f816115af 0x10bc2898a8309aa 0x13741ed84d695b3 0x2cc185813695b7) (w 0x2b7e066816095bb 0x14b2570c2850c1d 0x181a571c19b0816 0xcac1a14ae58a6e))))))) (q (q (q (q (q (q (w 0x2ba6301862a95cf 0x106a4dbc9b70685 0xdd4294852b0322 0x184431c4aeb86ee) (w 0x2bb62aa86070ac2 0x1482577c2650bd1 0xd42578c46713ae 0x159c0e24af38316)) (q (w 0xde257ac54b0a8a 0x17b257bc4b3095a 0xd1c31f823f0ac2 0x12ac5494af985b6) (w 0x1026204840e9527 0x582207c94d0a41 0x251431f4afb8242 0x271a4a2c563092e))) (q (q (w 0x2bf656f80cd0912 0x2bfe3d281670f95 0x168a534ca690479 0x2afc3a24b018b7a) (w 0x159420185d8957f 0x1944217885e9607 0x2c1e1e385aa960b 0xa2a584c5370cfe)) (q (w 0x14dc584860f042e 0xfc2585c00d1026 0x1cd24fec52113fa 0x2c3615389bd937a) (w 0xa9a587c0770f59 0x273c1534b1184e2 0x6ea589c161139f 0xafc1534b15959a)))) (q (q (q (w 0x1d6c2a285610c92 0x119c39a87470dde 0x2c661388849162f 0x2c6425780cf0fa1) (w 0x11f424d88550702 0x181c3058533162a 0x216c42488130c46 0x1cc44a0851c9633)) (q (w 0x36c3f9846702d6 0x137c27b8381144a 0x143c26d885510ae 0x216c4298b190a26) (w 0x2b7a4a0c8491616 0x28d258dc74912d2 0x103c0b04b1d8c22 0x188c24d8b14881f))) (q (q (w 0x2c861fd85d8963f 0x12bc3e880cf162d 0x182c1388b1508fa 0x212442d88130c46) (w 0x271e4e38160962f 0x2c9608d8b2381b6 0x204c0b589a90fe5 0x289459289a990a2)) (q (w 0x143c42b4b2590aa 0xe0458b8b25164f 0x14cc424851310aa 0x19fc4a0805d0b56) (w 0x2506585885b10a6 0x155a585c2171565 0x17040e98b178af6 0x14dc30386250376))))) (q (q (q (q (w 0x2c9633f83771026 0xd52594c3f90a41 0x218a595c1bb04c6 0x136c27a8b2d8ca6) (w 0x782598c84b165f 0x5ac3f94b3383e6 0x25045858b30966b 0x2ce6066840e966f)) (q (w 0x1f4459dc17115f9 0x2c5454984af10ae 0xddc42888130c46 0x2c9442d83810236) (w 0x15140f481c4967b 0x1cd43a3875b0a96 0x1b34396842508c6 0x1a3c348873b0df2))) (q (q (w 0x213c06c80d30006 0x46c02589c71022 0x289442a88530702 0xa8c21c85ef164e) (w 0x19fc02e85ab0a66 0x2c9a025cb2510b6 0x214c59e804b1352 0x25042898855166e)) (q (w 0x25060b887d08097 0xc62025c3c70095 0x2cc44bf860f0b2e 0x194c42549a990a2) (w 0x18944318133164b 0x5c4d480b30c16 0x26a640988510096 0x218c307897f1649)))) (q (q (q (w 0x21442ca86070c4a 0x1fca025c04b1352 0xb8c59549a98662 0x6140c387ad109a) (w 0x2bf2595c81302c6 0x215c59584db0236 0x2c6442a88530702 0x12bc22887d110a6)) (q (w 0x188c58f8b151526 0x216c1bb88511026 0x74417282ba962b 0x1f4407181bb1633) (w 0x2bca595c171163f 0x2443d64b31865a 0x2ab40e881ba966f 0x1c46388836a967b))) (q (q (w 0xce259fc1130fa1 0xad409881bb05be 0xb418883190c4a 0xa1459e85970c16) (w 0x18945964b3d95c2 0x46c57e8b1e9683 0x2cac4258813165e 0xe044098849167a)) (q (w 0x58258fc85310aa 0x2cae08d8131166a 0x137c27b8b350a39 0x2cf61998af2965f) (w 0x1f444268863135e 0x4dc0b881770ca6 0x46c59581611096 0x1cf43598b2f09b6)))))) (q (q (q (q (q (w 0x1cbc39887a30f12 0x289458f80db08ce 0xe0400380051026 0x144c593885310aa) (w 0x2c5642d804b162a 0x181c5708b411095 0x13a419687f2963f 0x1e7431e866b147a)) (q (w 0xc6c39787a30f0a 0xa2c06d831508ce 0xe045128b1f1092 0x134442a885710a6) (w 0x218443185130a1e 0x183c30886230c4a 0x2c542ca85990c0e 0x1c2d6881310b6))) (q (q (w 0x75458b479d8096 0x155a58ac1bb0b82 0x189458a4b178062 0x1e741bb85370c0e) (w 0x12e409867f0096 0x1f423cec2db1099 0x254c31f4b1581ce 0x216c42e85630a8a)) (q (w 0x1ba64a886e892a7 0x5c458fc2a70a3a 0x26142a24b2f8196 0x2d062f18646930b) (w 0x181c5a1c58f0d01 0x33c0c38af0968b 0x158c1fd8984968f 0x2d2e3a387349693)))) (q (q (q (w 0x106a5a6c21712fd 0x14a42958b4f832e 0x65c2974b518b86 0xa2c006821896a7) (w 0x26be4d7835496ab 0x1a025abc94d02c1 0x24e42ec4b598b22 0x21742b1894b16b7)) (q (w 0x1c145734b5d90b6 0x1c1c3784b5f8e92 0x11cc01784768de3 0x2d8e1c0885296c3) (w 0x12c26a84571689 0x21741fd8b5c968b 0x12c5ac8b4496bb 0x119c3b987328097))) (q (q (w 0x176455f851a968b 0x2d9e187821896cb 0xaaa5b4c265069d 0xe542394b6b8de2) (w 0x24c3d64b6d96c2 0x177c0438163047e 0x2dbe173864e810f 0x7825b8c4a11535)) (q (w 0x2dce15a82b7005a 0x152c23e8b450eb1 0xadc0de86b7018e 0x2d160dd82e7056a) (w 0x16ac5b3c05d16cd 0x4c43f94b758c1e 0x194c0b5884b16ef 0x2de608d80db081e))))) (q (q (q (q (w 0x2de442482851649 0x215c3008a9b08fa 0x15844c24b7b90aa 0x1f44178864f16fb) (w 0x21245bc847d0912 0x21845bd8b450376 0xfec5ba85331692 0x215442b88530702)) (q (w 0x136c33f85130a1e 0xf742d6881309aa 0x16f4431885d07ce 0x12c1bc85bb10b6) (w 0x2d345aa4b7590a2 0x15542ab803103a6 0x16ac0dd862f0afe 0x14dc2e486070c1e))) (q (q (w 0xde41ee85bd16ea 0x12e42888130096 0x2cfa5aac44f1535 0x170c34040f581ea) (w 0x1dac0438520967f 0x118c39787a30e7a 0x14d45be408787f6 0x1cec17887510c9e)) (q (w 0x1f441b5870f0376 0x2dd6242848908fe 0x2bd45bcc0db02c1 0x1d1c383875b0d72) (w 0x5ac28f87450e92 0x5c3f9801909d2 0x194c42581350262 0x1cec3a886cd0a6a)))) (q (q (q (w 0x121423f836b0e1e 0x214c1fd8381010e 0x21644098811109e 0x10d420e85ad0bde) (w 0xf24217885510b6 0x16ec42e83eb07c6 0xf9c1ee84d90236 0x10b41bc85bd10c6)) (q (w 0x1ae642b88510096 0xde41f383e30a51 0x2b7a57ac4290942 0x1e2435984d90236) (w 0x12d423187d10e62 0x14b4294816308fa 0x215420e83e707c6 0x2a4c5aa4b7b8b22))) (q (q (w 0x2d8c5bd4b5586f2 0x2bd45aa868110aa 0x216c428804b0d72 0x11345a0852895eb) (w 0x16ec1bc8a93089e 0x1ae4025885115ea 0x2d06582886295eb 0x1cc41ff89370bb9)) (q (w 0x65c23187ad1232 0x215425e83810332 0x14a4429847d1682 0x12c20e85ad0a5a) (w 0x16f41bb88610ac6 0x1f422eec3e307ce 0x1e443844937832e 0x1ae2384c36b0e96)))))))) (q (q (q (q (q (q (q (w 0x216c57a885d0bba 0x1ae621683788bbb 0x2cfc02588510bba 0xde42de8b408bbb) (w 0x2bd602588510852 0x21c23e8b751449 0xfac42983fb0702 0x204442783c907c6)) (q (w 0x16b42f788591026 0x217442d804b083a 0x214435c8af510aa 0x158c2a24af58096) (w 0x2d8e0fd82ba9683 0x17762ee8af5164d 0x1eb43e88269135d 0x5dc0ba8171109a))) (q (q (w 0x11924d7c81302c6 0x1ae257ac7411386 0x21442ee8b758b76 0x172434045dd8096) (w 0x193a5bfc5dd16f7 0x2e062bf855703ea 0x13625c1c1d30aad 0xf741f385ab16ce)) (q (w 0x172429b842d06f2 0x1c2e385836a96cf 0x2e163c1848508fe 0xdec2aa857f0375) (w 0x14dc20e85ad010e 0x204c02585dd0b92 0x11f45c081ba970f 0x214c1f183eb170e)))) (q (q (q (w 0x143c42a837910ae 0x204c5bf842f085a 0x172429b804b10a2 0xe4a5bfc85d0bba) (w 0x2e1e2aa85570062 0x25862aa89610abd 0xf8c1f5808710a5 0x10b442a8a2506f2)) (q (w 0x10742d68851085e 0x25841bd885d0096 0x177429b85c916fe 0x2e263178608810f) (w 0x143c1bc8b670b7a 0x2dfc0438857085a 0x14dc02588511026 0x12c4288b750bba))) (q (q (w 0x21e50783428097 0x25022eec6210ce9 0x2144409801701c2 0x11ec0638ad896cf) (w 0x21445b6847d072a 0x2dfe573884c96eb 0x31c0658aad1091 0x194c544884b15b2)) (q (w 0x21445b6847d16ea 0x2db425487d102fa 0x274c3f9886310a2 0xde41e084d509f6) (w 0x12845b64ad990a2 0x144c4288ad910ae 0x2cac0b586ea95b3 0xfec329884b01b6))))) (q (q (q (q (w 0x137c27d87f310a6 0xde456d83c109aa 0x212442a885d10a2 0xf0427784d496eb) (w 0x2dd45c6c8571717 0x2dd656c885106f2 0x218c5c7c9d30bb9 0x12c4288b751723)) (q (w 0x2e4e0fc858896eb 0x1f4417480e3056d 0xa1400b816b15fa 0x194c42581350266) (w 0x2b6c08d88551026 0x214c1c0885106f2 0xf0426a84fb0fe6 0x2b6442a885106f2))) (q (q (w 0xde45c68b7510b6 0x12c4288b9110a2 0x2dd606687d095fb 0x275c28d4b8d88ce) (w 0x5d412a4b9588ce 0x1dac28f85e102ee 0x1d542d887a30e7a 0x193c2b08545130a)) (q (w 0x1cec0f282f10dbe 0xdac3e8870f0376 0x11f4242848908fe 0x2164409884f172a) (w 0x136a12ac85b10ba 0x95426f84e916ee 0xfec06d86531096 0x95642d838110ba)))) (q (q (q (w 0x212459282851689 0x214c299838104aa 0x143c1e088570b46 0x21441bc83c91026) (w 0x216c0258ad910aa 0x12c5c88afd0cfe 0x39c25f425590a2 0xdaa36fc47308f6)) (q (w 0x1cec1bf870f8e1e 0x6dc29986c30a8a 0x186430d81eb0c0e 0x252c31f85e10c22) (w 0x1d1c3c6875b0eea 0x2d9428d85b10e8a 0x13521bfc3fb0ac6 0xdfc26f89858782))) (q (q (w 0x215c4298b6d08fa 0x216c42c8811109e 0x217442883790792 0x1f4256cc25510c2) (w 0x18bc3034afd85b6 0xde45c58ad8964b 0x28941bf4ad990a2 0x137c277885710a6)) (q (w 0x213c56c83c109aa 0xf2442d88591022 0x218442e885106f2 0x137c33a4ad984aa) (w 0x18443d1873d0a36 0x158c2a289550eaa 0x2d1642e83fb10b6 0x252c525c4df1495)))))) (q (q (q (q (q (w 0x2dde39e87850a36 0x2e4616d817b0685 0x218c5cbc3c114a5 0x2b66428837915b2) (w 0x123c5ccc2230b6d 0x2ddc2ec85e10926 0x158c42c884f0ed6 0x250c31c4b7790c6)) (q (w 0x137c308851b1737 0x14725cec67b0cee 0x199c28d4b9f82d6 0x1d543d1873d16ee) (w 0xfec2a28b4912aa 0x214c51285330702 0x143c1e088570b46 0x2b6433f851310aa))) (q (q (w 0x217412a88610ac6 0xde41e4885b0096 0x7a42ba425590a2 0x1f420f4c5450a96) (w 0x11f424b847701c2 0x2dde2068b0e95b3 0x204c2f385830375 0x2e862e1885316ee)) (q (w 0x2e842c58b7710a5 0x21441bc82550b86 0xd1442642558096 0x213413487ac96ef) (w 0x13525d0c17702ea 0x166c54d8ba388a2 0x4d426e4ba58b86 0x2ea627a85dc974f)))) (q (q (q (w 0x188c3038ba50d01 0x5c45784ba584aa 0x2eb63e88bab819a 0x2a6c1fd847d095e) (w 0x2ebe42d838110ba 0x1d1c2f3875b14f1 0x119c578873507e6 0x12bc3e880cd02e2)) (q (w 0x36c153473588fa 0x212c142884914f3 0x1dcc37682710ca6 0x158415f85450eb2) (w 0x2ebc39a86470c96 0x215442b88530702 0x2ea4289850f10c6 0x182c2998ba50cfe))) (q (q (w 0x216c02586230c0e 0x170c2c5473584aa 0x246c4a7894a974b 0xafc06380f4929f) (w 0x1e14399863d08ce 0x1c940b187a30ee6 0xfcc1f889fd0e42 0x253c42e85c30b16)) (q (w 0x2db442a8a250702 0x214426a83bd10a6 0x216c39a88610096 0x115c22d84530c22) (w 0x21445b640f584aa 0x3344e686388e4b 0x1f441c08563091a 0x170c5a8885310ba))))) (q (q (q (q (w 0x215c39288550d02 0x1cd4430837701ea 0x115c229861110b6 0x16bc5b240f584aa) (w 0x27362cd84d48e4b 0x95434084510c0e 0xfec28d4b5181ea 0x137c2768857144a)) (q (w 0x1d543d1873d09aa 0x21542b183810a8a 0x166c4298b6d10ba 0x95442d88510b86) (w 0x181c299873510c2 0x19d207acb5101ea 0x3d43404b5189ea 0x2d7e5af851c81eb))) (q (q (w 0x2ea642d8b4110b9 0x158c1bf83fb0e49 0x28f416d8b1486ff 0x24cc1a14725909a) (w 0x199c4aa4b158c7e 0xdfe1c0837f1692 0x2ea448d8a070ead 0x13fc33a475790ba)) (q (w 0x105458744ff8c4a 0xdfc5a2886292ab 0x2164408884f10ba 0x216c1c086070a66) (w 0x2d1633a8862940f 0x14844a8c9510ea9 0x17a42b089af0a8a 0x99c0dd4b4990b6)))) (q (q (q (w 0xfcc20c8b499692 0x215c5128a070b16 0x204c42983810a1e 0x19fc430885b06ee) (w 0x3d4303853310aa 0x281e02582550e6a 0x253c29983bd0b45 0x27f21bfc38106fe)) (q (w 0x2ebe2d183bd135e 0x14cc5a44bb18cfe 0x162c1f984191762 0x214c1c0837f10ba) (w 0x21644098811109e 0x215c512867f10b6 0x184431288630a1e 0x218407a8855140e))) (q (q (w 0x1cd4025825506ee 0x14ba07ac0f50a26 0x252a12ac52d08a2 0x1d143a3878d0cb6) (w 0x19d21bfcb650a36 0xf8426a465b8a06 0x1d161c0891a8e6b 0x1a02503c3090431)) (q (w 0xf041bc4b498a1e 0x3d42e48b489763 0x28942b086389767 0x2ed64308851170e) (w 0x11dc5b080af002d 0x1e8c3c28bb50a26 0x204c429891b0e42 0xdec42e83bd10a2))))))) (q (q (q (q (q (q (w 0x6ea390c06112c2 0x1a042898b870af6 0x188c390881310a2 0x181c308885708a6) (w 0x14dc2d189f70c1e 0x2ecc07a85c90096 0x14dc2d188511762 0x3d607a85c90096)) (q (w 0x21445438721885a 0x102c0cc891e9027 0x14a429587d107e6 0x1ccc231847d091a) (w 0x1d643d187730ed6 0x21541c08ba90eaa 0x1c841bc8813085e 0x214c33f885b083a))) (q (q (w 0x217442880f50a66 0x5940b047218b86 0x212c09887f3019a 0x136408d87558ca6) (w 0x1cc43c486b309de 0x21543e8838108c6 0x2dc45aa847d096a 0x218c39088611536)) (q (w 0x21442ff859b0cb6 0x216c07a841d0096 0x1c862e188530cfe 0xc623acc9cb08c5) (w 0xb6c4db47738236 0x2d5616383469027 0xc3c32d8b2d1095 0xad2596c8510c06)))) (q (q (q (w 0x2c3a5b8c2b7005a 0x2ece27785290816 0x12d443187550fa1 0x1acc4a588610c42) (w 0x1cc43d187890f0a 0x2ecc23e84630e5e 0x46c59686090c22 0xf0427785a909b2)) (q (w 0x10b442a83790702 0x10740258851085e 0x214c33f885b01ea 0x1c8639085c310ba) (w 0x31229cc3670a71 0x6c4148472f8156 0x77e0d681de8523 0xe4a1cbc361072d))) (q (q (w 0x6c4147439386c2 0x8660d78218851f 0x78a21bc365086d 0xd841ca41e3835a) (w 0xa360d8828c872b 0x258a145c1b10515 0x144c541473186c6 0x1e8e1b28a6c8eab)) (q (w 0x2aaa4b1c3611575 0x6c45034a6d88ae 0x8360d3820c940f 0x187a2b8c53d0ae1) (w 0xd641c4461f8a82 0xefe1ad83be8713 0x15ca0d3c1a7041d 0x14f42ba420f8a7a))))) (q (q (q (q (w 0x15d62a0861c8ae7 0x9fa140c1a90501 0x6940e2427f8352 0x16d629f85b4838b) (w 0x722212c35d0849 0x6940e341c9834a 0xe1e1ac8386838f 0x10aa29ac1ab0a69)) (q (w 0x38c58c442b81c2 0x276e4ed89dc8c3b 0x2d1a541c50115d5 0x1a3c0014aab8912) (w 0x1a4634880028d1f 0xa343c6870005 0x1a2c00146898d12 0x1a2e35d81b68007))) (q (q (w 0x6da35dc6bd036d 0x1b0c0db46bd8d7e 0xa8637382a0836f 0xf5a1b5c70d06d5) (w 0x1e5432b43d78e3e 0x1b0e3cb86568d7f 0x195a373c7990cad 0x1e8435646578f36)) (q (w 0xf5e3d083d68d5b 0xa82350c7890d41 0x1d1c35142a18f12 0x1a9638386a48d47) (w 0x1c4a383c7910e95 0x1e44363470d8f22 0x1b463c886d08d8f 0x1aea343c7930d0d)))) (q (q (q (w 0x1e0c3a646bb8f26 0x1b2e3c186ca8e27 0x1af2344c7830d11 0x1e0c38546bd8f06) (w 0x1c7e3b4874e8e17 0xdaa001c7690005 0x1cec38d436b8ed2 0x1a3e39d868e8e37)) (q (w 0x1aaa387c73b0e1d 0x1be436746ab8df2 0x1b9637c86e48d9f 0x5a348c6f90d21) (w 0x6cc00b41ad835a 0x68e0d180168367 0x5a0d7c1af002d 0x208c00b41b18362))) (q (q (w 0x1cee41980168df3 0x5a3a3c837002d 0x20ec00b474b907e 0x1d3e3f880168e9b) (w 0x5a3b4c843002d 0x240dd40178f56 0x3e00781ba8013 0x6ea009c0130375)) (q (w 0xd7c29a41bb904a 0x113c57445358a76 0x6ce1b381b28a77 0x1be20d1c8210345) (w 0x22e439d46f986ae 0x1d1e45e87468e77 0x1d323a5c8c50e95 0x1ff43a7474d9182)))))) (q (q (q (q (q (w 0x1da646487688e9f 0x277200bc7b7002d 0x28142a24783865e 0x3d442886b88f13) (w 0x122c240870e8d73 0x122e3ac894a8903 0x168a390c7211691 0x2dec39047598782)) (q (w 0xabc14547218a1e 0x1e4e19e863a8f23 0x1e5600780090361 0xd1a3cbc3210685) (w 0x2c4551479985b6 0x1c141a2479b800e 0x1eae0cd8b0e8f43 0x11923f8c68f0dc5))) (q (q (w 0xa9a410c63d1396 0x113456248238de2 0x1824227860e904b 0x20de2e286809067) (w 0xd12194c3290d25 0xaea41dc919141e 0x1a443a9483f83ba 0x22e60c8852c9087)) (q (w 0x18fa4eec5050816 0x2b161a38abb9266 0x17ac2f3823f0ac2 0x2bae348872c95d3) (w 0x3c00980091429 0x2cb60de855c9633 0x19ea5a3c1dd1429 0xc6c4db4bb3865e)))) (q (q (q (w 0xad25dac67b0c22 0x107426b4bb783e6 0x2b4a5dcc4650236 0xe4423d4bbb819a) (w 0x2efe1bd83f0977b 0x2082043c705010d 0x13b41bc4821819e 0xbb458c4bc190a2)) (q (w 0x248e49183429787 0x25962ec896507e1 0x19e25e2c5ad0b45 0x2efc2394bc7889e) (w 0x2f262d685d8977f 0x1d7a410c2cf1041 0x293c31e4bcb8e1e 0x272438287850686))) (q (q (w 0x1c3c3b24bcd8e6e 0x2d3c3e845b58b6a 0x2b450a4b4f891a 0x17c5e7c47716c2) (w 0x109c5e8c4d509ae 0x143c428837917a7 0x17cc3c34bd59782 0x1e1e56f8bbb0d66)) (q (w 0x119439b8bcd010d 0x1e1c08d84d7083a 0x21343e880cd05b6 0x106c541819b032e) (w 0x1c8442f885106f2 0x2f5442a8b4f02c6 0x2f04287852b0a52 0x2554429408790c2))))) (q (q (q (q (w 0x195442549558a52 0x2f044aa8086969f 0xcbc5a740878a1e 0x2d3e32888631596) (w 0x46c16d816f0f0d 0x2f545a7884c97ab 0x2d3e23e850f09ae 0x1f425eac65110c5)) (q (w 0x12b42298855169e 0xde404384990896 0x217c4308bc110a2 0x39450a40878e42) (w 0xccc0aa4a5d94ba 0x16bc4ac4b4f8fe6 0x8fc2f049598b62 0x18fc15f863506aa))) (q (q (w 0x1e1431c876b0f0a 0x2f5e18d83509783 0x2c625ecc50f0a55 0x2f763138bdb959a) (w 0x135a5efc11b02c1 0x2f525f0cadf0236 0xde404384ab17ba 0x21e390885f10a2)) (q (w 0x8625eac6270ce9 0x184c5a24be3861a 0x2dc3cd4b458c22 0x24643cc87d08f37) (w 0x58c0c9818d109a 0x9c418947998322 0x15842f34be58236 0x2fa6315867497cf)))) (q (q (q (w 0x1f4419982e106a1 0x2fae0bb8171109a 0xe225f6c18313d1 0x20c5174bef804a) (w 0x7c60f8857097e3 0xde22b8c3431099 0x19ec285c5090a16 0x5dc3f9884d0666)) (q (w 0x2c625f9c85102d6 0x2fde1aa8bf585d6 0x17840bb823f109a 0x2fe61fd85630a3e) (w 0x2ada5fdc0a50d21 0x99c58c4ab788a2 0x2ffe55b8be897fb 0x18ea600c1870685))) (q (q (w 0x300e2b785e103d6 0xd4a602c5790aa9 0x1fcc1998c0784d2 0x6140be884d0f5a) (w 0x1fca604c163030e 0x2fae0b1816b17d6 0x302e1d583a70bcd 0x30362f583b10bd1)) (q (w 0x24ea5f7cbef07e1 0x9a42f6493b8b92 0x304629b8b24981f 0x304e1c1802108cd) (w 0x172460ac5370b45 0x18fc14d861e982f 0x1f43484c198c72 0xfe41fa8c1b8e22))))))))) (q (q (q (q (q (q (q (q (w 0xf3c1e583f0983b 0x17a45fe8418983f 0xdd41bb85c30bce 0x184431c856117d2) (w 0x152a610c8610cea 0x843484c23838a 0x1092612c3f100aa 0x309e23184670142)) (q (w 0x21343d6826917ed 0x1f440b181830302 0x30943964bf79812 0x118c23380a1084a) (w 0x12c2bc893a8143 0x15ec605893a9853 0x18941e08b1906f2 0x21442dc8675182a))) (q (q (w 0xe641b54c2b8b8a 0x309c20e872b01ea 0x217c427885908c6 0x30b61c78a148e57) (w 0x1eb2617c93b086a 0xff42f58bfd97fa 0x2fdc2904c3187e6 0x1c2c39c84eb1862)) (q (w 0x2fde431884f10b2 0x44408982011631 0x1f441be8467018e 0xfe429081631812) (w 0xf3c5f985209813 0x27244ce8c0917ee 0x116c1ba87850f1a 0x19d45f48c2108a6)))) (q (q (q (w 0x137c28a88630b72 0x18f222dca2510aa 0x136a0f8c63903e2 0x199c31c4bf78b2a) (w 0x98c58c46678bb2 0x60442687ad06aa 0x13aa604c1630306 0x2f3a275c70b0e72)) (q (w 0x135c1e383c1127a 0x1ce6289885109aa 0x1a023acc5bb0eb1 0x114c5e94c318a26) (w 0x144c2dc8a5117d2 0x30d613483549867 0x1541df4c37831e 0xf7c0474c3987e2))) (q (q (w 0x21345fa87d09877 0x2fd60c1817d1812 0x25024c4c5c31311 0x2ef25b3cb6701ca) (w 0xf545cc4bbd81d6 0x158c5ccc5d90bc2 0xf1c5f184d69813 0x19ec2d185a5089e)) (q (w 0x170c2dc8a5117d2 0x213c42c8c0910ba 0x14e443184df10c2 0x10bc5e84be38a86) (w 0xf0435c4bd18a26 0x30a42bc8c15187b 0x23c3d64c3f9276 0x28541fe816300b2))))) (q (q (q (q (w 0xe9c1c7851b0a3a 0x270c0258741075a 0x131c2318c150b56 0xdec29b841d086a) (w 0x310e1f4808e9883 0x31163aa812f0a19 0xd0c623c99f0a39 0x30441ba80f49893)) (q (w 0x24ec1da84729897 0x3112626c0f50716 0x3d41e3837306ea 0x297423a4c45885e) (w 0x1ce41c589d294bb 0x1ce6289885108e6 0x2b02627c12f0ea9 0xdf460d4c5181ce))) (q (q (w 0x6420789fd01a6 0x285427184e702d6 0x46c09881330fe6 0x135426b83bd078e) (w 0x2044427885909be 0x2d1e50f8b4698a7 0x212c54ec1351539 0x2d1c2ae4c558caa)) (q (w 0x18f431c82bf0ac2 0x1584596898098af 0x28f431e863f0bea 0xf1c26c4b2d9092) (w 0x2cb262dc13518b3 0x252a596c84d0b92 0x272449884630be6 0x2ea262ec73d0e82)))) (q (q (q (w 0x122c39985f112b6 0x146c629841d08c6 0x2cfc42e83fb18ba 0x21845bd885b0702) (w 0x19544258a2510aa 0x15ec58c4c5390be 0x2fa262fc3f31312 0x19fc26f845b0872)) (q (w 0x217c32888630b72 0x15740f98b1888b7 0x274c2bc8c0d1816 0x146c3a089311842) (w 0x21442dc8c5f08b6 0x19444318a250a2a 0x116e629867f10be 0x1fcc197878315e5))) (q (q (w 0x14844a4816b109a 0x74c02082069843 0x158411f891905ca 0xcbc2ec85df1632) (w 0x18445a286790b5a 0x1954425865110c6 0x4d41e384da968b 0x212c5a28c5698bf)) (q (w 0x166418a4c618caa 0xcbc595867b09b6 0x31844248b2d01b6 0x212c62f865110c6) (w 0x309438e4c618caa 0x108c632cc3918c7 0xdec2318467183e 0x2724511893118c2)))))) (q (q (q (q (q (w 0x1d044b486f113f6 0x30843a4873d0e86 0x218c408884f09be 0xfec32a884b0ca2) (w 0xafc5a382ba98cf 0x36c2f988490c7a 0xdec5ca8463018e 0x19544258c5f18c2)) (q (w 0x27243a486f112d2 0x24c43a18a230e7a 0x15525a3c51b0e82 0x176418a85610b2e) (w 0xada630c5ad0ce6 0x281c0638b1905ca 0x18442f9867708ca 0x85c328886318ae))) (q (q (w 0x19da634c6551096 0x31a4596832f0c56 0x218c4308c610b4e 0x217c32a884b0ca2) (w 0xadc3978114965b 0x17cc424863d057e 0x2e5423180c701b6 0x2cb41bd83a9075a)) (q (w 0x274c27e84c3098a 0x288c4988b4709ea 0x1d0c3a086f11392 0x319c28d87490e7a) (w 0x289442a886110a2 0x19fc42f865110c6 0x116c42e83fb18a6 0x18c2d983d6875b)))) (q (q (q (w 0xb54093868b09ce 0x300c31e882d0d52 0x108c20f86830006 0x11941f780510be6) (w 0x1d044e48a231262 0xe0c39e87430e7e 0x2bc4207852106fa 0xfec32a80cd02e2)) (q (w 0x14cc13885fc80c7 0x315c10b85ab0632 0x36c1bd8849168a 0x288c498846508c6) (w 0x1d0c3a089c90ef2 0x13342678c210e7a 0x1f441d6841d0982 0x116c42e83fb00c6))) (q (q (w 0x2184408884f10b2 0x19444318a2510aa 0x19fc42f86551096 0x130c5f442d598a6) (w 0x16e42c585a306ea 0x19fc1f983fb10ba 0x16e45d743ad8a72 0x317461087d087af)) (q (w 0xeb41eb885d00c6 0xb5442d85390702 0x213c42c8c530cfe 0x289442a88611022) (w 0x1954425865110c6 0x2cac26b406390be 0x272406d8465083a 0xb563a4873d12d2))))) (q (q (q (q (w 0x11921d6c6cd038d 0x85c61643d78be6 0x14dc60a85ab0096 0x30b435c43ef8b92) (w 0x212c1f783c1078e 0x218c6258653086a 0xfbe2e48c3f1856 0x305402583730b81)) (q (w 0x272c31c445b8b92 0x146c06d865d08ca 0x15840ee884905aa 0x28541c7893b0abe) (w 0x13341e083c70d72 0x107421a884b08b6 0x21844318c4b0ca6 0x172429b8a2510aa))) (q (q (w 0x18c1f7885d07f6 0x162e1c7855e85ab 0x162a2d9c5611275 0xa1c50a858b83ba) (w 0x21322fec5c90a6e 0x25240b1816b169e 0xdec57646a98a42 0x1d044fd89311236)) (q (w 0x136c1de86a90e7a 0xfec2e480b30156 0x136a354c5370c1e 0x17f458483c700ba) (w 0x3d430786a90516 0xdec2d945fd8a6e 0x272451184630bb2 0x1fca2d9c73d0e86)))) (q (q (q (w 0x58c0b5884d02ae 0x1642d985211292 0x30542d585ad0432 0x17f420e84cd099e) (w 0xfec2e4853716f6 0x1e3c0de8b6a80b3 0xe3c06d8aed0abe 0x317c138897f1092)) (q (w 0x214407a860f15c2 0x25020abc5c90a6e 0x16b42d985211842 0x55c20e84cd182a) (w 0xfec2e4805916f6 0x21841f7885d05aa 0x1660318a2510aa 0x310460a8c2908b5))) (q (q (w 0x289442a8c4b098e 0x155a0abc4df0b92 0x1a0216ac55f0756 0x181c3368c150986) (w 0x2d921c7c5370b92 0x16b42b0885d07f6 0x310460a893b187e 0x137c0ab838f098e)) (q (w 0x289442a85c900b2 0x25a40b0405980c6 0x5dc5e64157818e 0xc521f7c84d147a) (w 0x259c28d45b3865e 0x184415a83fb057e 0x20dc305855110ba 0x17f6340828515c2))))))) (q (q (q (q (q (q (w 0x1aa630586710625 0x253a3bccaf50a39 0x170c42e8ad50c22 0x250642d83bd0d02) (w 0x21744c485851631 0xefa2c2c3f307f6 0x28438e807d06d2 0x34c4fd89c9184a)) (q (w 0x27f42908af10e7a 0x21742b18bc0929f 0x36c23389af1392 0x2fac0bb8849109a) (w 0x3d42c2894f02c6 0x213c425865310c6 0x216c1c085ef1022 0x25041ba862e92cf))) (q (q (w 0x2184142860b01ea 0x250459188489283 0x46c09887f302d6 0x216c1c084d709aa) (w 0x2894031805912ce 0x253a4a0c86110aa 0xdd43178beb0b0a 0x213c142860b01ea)) (q (w 0x216c1c085ef1022 0x2894031805912ce 0x15124a7c86110aa 0x2c94299859517ce) (w 0x19ea4e5c0f506ea 0xfbc1978ad58b72 0xfc442e83f31396 0x2cac26d83bd0e8a)))) (q (q (q (w 0x1ccc4b489a312b6 0x212406d84670e6e 0x259c4a0867f129e 0xe040318a2510c2) (w 0xfbe42a805910b6 0x284231843f1295 0x1d044fd89c91262 0xe041fd851b0e7a)) (q (w 0x29b409883129283 0xdcc1ba860b0a1a 0x194c42580f5050a 0x2cfc42e494f90c6) (w 0x216c26f89679282 0x215451285ef00b2 0x18c427881110c2 0xc845f64aed87de))) (q (q (w 0x2c261328b1895eb 0x303411f8af5109a 0x17b2595c5c30b72 0x151428e85611742) (w 0x2c944ad87410a66 0xdd439989c307e6 0x36c07a8467172a 0x215428a894f1092)) (q (w 0x119a596c4df144a 0xa144e4884901b6 0x212c28e86a90e7a 0x13f43f98b2b02d6) (w 0x19fc2628b2d13a6 0x137c4a0885d15da 0x2044427885107de 0x18c2f78a2510c2))))) (q (q (q (q (w 0x215402c885b0702 0xc642d08b8887df 0x2e7a354c28509b2 0x2bb609887f309d2) (w 0xd040b1823f0129 0x28f431e865f0686 0x1e1439b8705109a 0x63c0374b2d9392)) (q (w 0x2cb413480950122 0xfcc1fe87ad0076 0x1d141f886b910ba 0x136435483bd0782) (w 0x10b44308c5b142a 0x1ccc4d18063086a 0x218c329884b15da 0x107423189c30e82))) (q (q (w 0x16442d838107de 0x179a354ca2510aa 0x26bc2b0852107e6 0x14cc2cb8ba90a8a) (w 0xa1431783190c12 0x2cb633f885b10c2 0x1eb451e8561181d 0xfcc1fe863d0c72)) (q (w 0x1d0428e85210cba 0x26bc4e487851386 0x250251ec67f10c2 0x21741fd85630cce) (w 0x2bb43548b2d147a 0x213c43186531096 0x10b42f788611022 0x1ccc511895b00c6)))) (q (q (q (w 0x27243c289c30e82 0x28941f7841d08c6 0x215402c885b0702 0x1ae42c283f08ccf) (w 0xe0426c8ac3077a 0x16e44b88a508b0b 0x1c6c61c46a98b86 0x250429a8c1f0ea2)) (q (w 0x1aa442e8ba907f6 0x2044427858509a6 0x1ccc4ad89a30bde 0x216c1c0841d08c6) (w 0x14cc5e285d889a7 0x21745d483fb0ac6 0x19fc266885b0d52 0x18c430866709a6))) (q (q (w 0x118c3998a2312b6 0xe0451283ef083a 0x134e42a805910b6 0x134c26f84c112cd) (w 0x17bc02c885b07de 0x2184408884f00c6 0x11ea02cca2510aa 0x27f4207837b018e)) (q (w 0x4c41de87f302d6 0x144c26b84d50236 0xcc459a852080c7 0x18443ba8679133a) (w 0x2fa42d68b5d0bb2 0x217442d856307f6 0x18c2138b7b10c2 0x212c619885d07f6)))))) (q (q (q (q (q (w 0x194443185130caa 0x147a1f7c05910be 0x27ec3a1876b17c6 0x11d41bd83f11346) (w 0x1fcc50a816b01ca 0x4c409983bd10b6 0xfec26b84d50e72 0x144c62d8c3310ba)) (q (w 0xe4423c447590c6 0x1616147831889a7 0x16f41bc838d08f1 0x11f4328886310a2) (w 0x19544258c5b142a 0x3945f4885f0a26 0x11d42188427142a 0x124c24784970fa2))) (q (q (w 0x212c62d83ef08fa 0x217c328865510c6 0xfbe02c851310c2 0x217423ac3fb081d) (w 0x11ec4c480c716ce 0x3d41d483af076a 0x46c23e865310c6 0x1abc39e8aec8ccf)) (q (w 0x31c4c4816110c6 0xed41fd847b10ba 0x3d403183a9075e 0x5ac08d8bd108fa) (w 0x10bc26b81310fe6 0xc2c33d40638a26 0x199c031884a8d53 0x2f4426b84d500be)))) (q (q (q (w 0x16428983ef085e 0xfbe605847280c7 0x170c59585b908fa 0x3062333c65310c6) (w 0x1d9c3c0891706d2 0x88c0f5829b0d26 0x24c42f0894b0c7e 0x2d943a187411446)) (q (w 0x5823b3c5630a36 0x4840b586eb8dd6 0x1d9c23e8477018e 0x1fcc333885d07f6) (w 0xe3c4e984fd10b6 0x194c42f8863085e 0x204442c88510caa 0x26221c7c4df0a26))) (q (q (w 0x2cfa333c3af076a 0x259e02c89418a26 0x1b1c1978a3b0389 0x7ac1c2868b173a) (w 0x2ea42a382230b5a 0x185c2f085d90c7e 0x216c4a585630be2 0x218c408885916f6)) (q (w 0x24c442e83fb0ca2 0x1d0c3a089211446 0xfec0f5c51b0e7a 0x58c5fc438590ba) (w 0x27ec3a1876b0a3e 0x13741de891b1346 0xdec1c68a150266 0x1f4439c885b14ba))))) (q (q (q (q (w 0x31541c2847d092e 0xfec32888630a26 0x137c0f5438590ba 0x7ae42e83fb10be) (w 0x285230bc6f11621 0x16b42d4821712f2 0x216c29c85630bb2 0x1d0c511885116f6)) (q (w 0x1ce626f8bf50a3e 0x85c2b18bc90b51 0xe2c50a885b0a72 0x1d0c5118739071a) (w 0x125c3e88bf50a3e 0xe1421884c703d6 0x1fcc4b3885d07f6 0x218c4e984f909fa))) (q (q (w 0x144c428885f0ca2 0x18c1c7884b09be 0xc620f5c86100b2 0x179a1c2c38d12fe) (w 0xe1423983af076a 0x4c43aa85a10b2a 0xdcc1ba8b250a1a 0x214407a85c3188a)) (q (w 0x1ce621785130a2a 0x170c2dc866707dd 0x212416782a687df 0x274a4b3c271050a) (w 0x144c428873907de 0xb3c4a24739885e 0x11ec2538b670fa2 0xef43ab837b08e6)))) (q (q (q (w 0x143429981310eaa 0xdcc1ba885b164a 0x212407a8c4d188a 0x144c28a8861129e) (w 0x1d5e42e83fb085e 0x148c42d85fd1091 0x259c30586111296 0x1d040be86f11262)) (q (w 0x31c28d87d10e92 0x11cc23d847d094e 0x1d9a291c3fb09be 0x216c1fd881110b2) (w 0xf1c3aa45fd90ba 0x17f456c8a15026a 0x1fcc291838d0716 0x1d5c32c89d309fa))) (q (q (w 0x17bc217873910ba 0x137c1c7884b03d6 0x2184428851300c6 0x24d41a1405980b2) (w 0x7ae096831480c7 0xe3e26c80b5086d 0xddc27783c11716 0x102429645238a1e)) (q (w 0x11f42598b8c8bfb 0x1d5e1c084628e73 0x21323b3c41d08c5 0x283c5c8483b9076) (w 0x5fc41d49358fe6 0x20ee3d687f3109a 0x213441d8935126d 0x253e49d885a926f)))))))) (q (q (q (q (q (q (q (w 0x10441d883a7123e 0x24da4b3c72107e6 0x143c59f47998f32 0x304249bc05910ae) (w 0x24d24b8c45b098e 0x18fc3e8878f0e0a 0x247a49ac47d0966 0xfcc208883b0d2e)) (q (w 0x12cc57e89349077 0x216c2b1883b0a5e 0x218455a84f312e2 0x217439083750a1e) (w 0x30bc608483b909a 0x27243b34a3b86ea 0x4c43c284d70ecf 0x1f4416d89350c7e))) (q (q (w 0x24d6287847d0966 0x14cc3c287671649 0x216c2b189530c7e 0x168a3b3c86110ba) (w 0x20ec42f49538b82 0x16442b88630ca2 0x54408c483b926e 0x2c3a0a8c351022e)) (q (w 0x143c2978a3d8822 0x2c6252ec05910ae 0xd544248285176e 0x21843b382bf059e) (w 0x297423e84b30fa2 0x2ad44b8885b0702 0x194c42588551076 0x217c39083750a1e)))) (q (q (q (w 0x16442b88630ca2 0xed42944767926e 0x143c4308a3b12ce 0x104448f483b8e42) (w 0x158c49a852907e6 0x215441d885b0702 0x2134328885f0e42 0x1d9c3cc87011446)) (q (w 0x316c430893710ba 0x212c02c88570a1e 0x176241dc8630ca6 0x252a48fc3f70b5e) (w 0x247c240872b0c32 0x158c5d485350ea2 0x20ec4b8885b0702 0x272449089311446))) (q (q (w 0x1e6437d86ff0e02 0x2154430884f10b2 0x194442f872106ea 0x217402c885710c6) (w 0x1d9c3d58767126e 0x217a240c05910ae 0x2f4230cc8630ca2 0x120430c8721093e)) (q (w 0x11ca3b3c05910ae 0x127c28883a7160a 0x1444431852f0e42 0x120430c8721093e) (w 0x2f3a41dc05910ae 0x1d544258935826a 0x170c49089cb0ca6 0x1c94573885b0df6))))) (q (q (q (q (w 0x11dc3f9837b0716 0x218421784f308e6 0x127c426851110c6 0x58c24086190e42) (w 0x215c3b3883b0a4e 0xe2c5d4452780b2 0x2c94239853306f6 0x24841ba8861085e)) (q (w 0x149c42e87990df6 0x1864390849f1076 0x215c240851110c2 0x1eac41d448180b2) (w 0x120602c88570902 0x21c1f1837717d1 0x12042788ab50a5a 0x2fa2293c05910ae))) (q (q (w 0xddc24086198b7a 0x1c9602c8857010e 0x215c3b3ca3d0a51 0x1e1a3ccc72500b2) (w 0xb6c5e680cd1772 0x1f442408163109a 0x16442b87250966 0x2184293879908fa)) (q (w 0x16442b87ab10be 0x1d9a293c8550a4e 0x215c3928527093e 0x215c24084f100b2) (w 0x16442b850f00b2 0x1c842788ab48a4f 0x120402c88570a4e 0x1e1e14282b48e4b)))) (q (q (q (w 0x3123ccc5791311 0x29e08b8119014e 0x16442b850f0e49 0x20ee02c8b268e4b) (w 0x255249bca4f0685 0x1c84240883b0cce 0x20ee02c88570a4e 0x215c2938a3d0e41)) (q (w 0x215c287852900b2 0x66c3ce495580b2 0x1dc3c287ad0c7e 0x158c1c087391392) (w 0x1c9441d885d08fa 0x1f4424f885510c2 0x149c39089550966 0xed44a7805910ae))) (q (q (w 0x149c39089550752 0x215c278805910ae 0xd0a02cc48100b2 0x13dc1bc4481857e) (w 0xf9c2e044f789f6 0x2dda392c5a30a4f 0x16046068aef047e 0xc6c1e083791632)) (q (w 0x294433d85a30c4e 0x1ce642885b90b86 0x30e43cec7171059 0x12141c083cb1077) (w 0x255622083fb0e8a 0xf1c5fa89a90431 0x170c33d85a30b4a 0x16044c449678b72)))))) (q (q (q (q (q (w 0x25c61f983fb10ba 0xd3a107cbcb041d 0x9a42f549a985c6 0x155401881de9397) (w 0xa4415e4a3b8aae 0x297623e864a949f 0x11a256cc6730629 0x3072576c42301a6)) (q (w 0x2bb423183f1083e 0xde257ec3811826 0x86224dc4a50936 0x2c3e2d58b0580ba) (w 0x28541c5843108e5 0x21441e083c706f2 0x138423f851a9623 0x15541d48b86964f))) (q (q (w 0x2cb625783789657 0x5c459c4b35896e 0x12bc26d87d10236 0xd5259cc47d0896) (w 0x1f45f84b4585de 0xe045768afd08fe 0x247257ec3f507f2 0x2efa48ec45107c2)) (q (w 0x2c625a3c3bd098e 0x17a43278b4f83f6 0x2d762e485b90aee 0x15721c7c38f09a9) (w 0x134c1c8857d005a 0x21441e08b1106f2 0xbc458c44d38b92 0x15845b3c64f1623)))) (q (q (q (w 0x122424287d11732 0x216428f85210882 0x2dea5bbc659109e 0x2e3642a8b898a26) (w 0x2bbc3a487a11099 0x8fc1f98b190a42 0x17a42f38bf30636 0x16e42bb86670cf6)) (q (w 0x1ce25c8c47d0b92 0xbbc327473992ce 0x2e66191834292cf 0x177c1d281ef041d) (w 0x4ac26b41ef8bb2 0x1c9c57e83f0841f 0x19ea1d2c3811696 0x1d7c0f44afd8666))) (q (q (w 0xf0458041e98e1e 0x13640998a149603 0x144c269839118b6 0x21341bd8aab10aa) (w 0x2f0c3e888490aba 0x193c17882e703ea 0x21741fd8b190afe 0x134e2e48bdd16ba)) (q (w 0x1f444248489165d 0x9c458c82f105ce 0xafc5bd84c50626 0x19c45c6805909be) (w 0x274c2be864f0c8e 0x134e02c885109a6 0x168c38183bd0749 0x21642dc85c30e72))))) (q (q (q (q (w 0x1ce602c8811109e 0x268c3ba874316ed 0x213c42c8745074a 0x21221d2c3fb1022) (w 0xb9c42687d11556 0x2c02555cbc305e2 0x161c1c783790cfe 0x2f741d2864f077a)) (q (w 0xfec555885f10a2 0x2421d2c8550702 0xe9442e4b2f80de 0x216c42f85390e72) (w 0x215c58c885509a6 0x265457943a580b2 0x5dc3f987d1109a 0x2aac1d2816b02e2))) (q (q (w 0xe0439c885d07f6 0x14e442d885f10aa 0x212c58c885709a6 0x16a21d2c05910c6) (w 0x2b0c2de867b061a 0x2cc14749958782 0x19bc579c311062a 0x2343d64b5d8b26)) (q (w 0x1bc5bbc19f00ee 0x30c45ae867b0662 0xbc417381fb0402 0xde42c3864f1786) (w 0x2f4c5668c5b132a 0x214458c83a50a26 0x212c269853900b2 0x217c32888630caa)))) (q (q (q (w 0x176442e43a590ae 0x2c625c6c5610b02 0x2e343278aab9556 0x1a4438e8c39079a) (w 0xfc4576807d0106 0x216c408884f0702 0x1cf44e489fb09a6 0x5ac28f87431446)) (q (w 0x274c4b884fd0fe6 0x2e7626f805910a2 0x85c03b806f166d 0x16b42f085a9047e) (w 0xee41d88b8d10ba 0x2cde02c85610b02 0xbc40fd820116ed 0x85c58c8bc300de))) (q (q (w 0x191c327866d0b52 0x21542898b47166e 0x1d0c4fd8a23173a 0x1fcc0b5851f0e7a) (w 0x274c27c84fd12e2 0x134c29c83a509be 0x1954425885710a2 0x16442f865110c6)) (q (w 0x103c3378972874b 0x7d40b880cd0c92 0xea425b855d0fa2 0x16542cb8b3906f2) (w 0x172423e88510b7a 0x2cba269cb190afe 0xf041e38731151e 0x36c15b884892e7))))))) (q (q (q (w 0x107421b84650162 0x169c186830909b6 0xd1411f891912e6 0x1d2439e87051392) (w 0xcc442681771292 0x2adc321831b065e 0xfec26986750cf6 0x2e442bf885d1656)) (q (w 0x2c6423e88510b92 0x2652269c85500b2 0x2cb44b9cb010cfe 0xfec5d587d1096e) (w 0x14e41c0873910ba 0x214442a84d310b6 0x134e23e805910be 0x1a0439cc5c90a71))) (q (q (w 0x144c24d899592e6 0x134e02c885109a6 0xaac42481d31631 0x216c2e4855d037a) (w 0x272423283810bf6 0x1cf40668bab0de2 0x146c3e888550e92 0xea425b83b5094a)) (q (w 0x134c26f89d312e2 0x218c42583a508fa 0x214442b86510caa 0x1c721d2c85f00b2) (w 0x1f404184d38d22 0x2a3e1c08aed1872 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1376391),(7,1376395),(9,1376403),(11,657604719695413264),(34,7822338328240803946633),(37,1094505015002120238),(44,136351119433774),(49,36574286156377732552261664),(67,1013422079767593006),(80,465561775529080436816030842123767861755938),(83,65289816507427531120648328),(122,1094490171595145262),(168,66801121396443998319747208),(171,238054401114138),(209,80273610948643),(211,1342104577746755594),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(219,14905419600110310195234),(220,873791246241448070),(221,1597608),(226,10846928735012546469894),(227,10847144907794660253702),(228,10847144912192706764806),(239,819750800968704134),(240,1035923583082487942),(241,1035927981128999046),(244,487304290122605574901487301315249060757570),(245,846779545692643467),(247,500915584819737903048603529145222177587266),(248,931039717331005828323848421448),(262,1342097980676988938),(263,999920077649453203),(268,102266259726474),(298,1013431976244936864),(319,11289920813158069854226),(320,11289920815357093109778),(325,102266796662930),(326,133053390700723),(327,133053122240658),(328,133053390676114),(336,127243722429311588778786836),(362,1071983720075436198),(379,9150454358654328242328),(404,1012672734756945604285477224482),(437,14794739153262386675778),(447,2535600816101957655824631878844496),(450,4929157908660113740114984573288586),(451,12027664488512367419398),(452,12027736550504451858438),(455,8929224051753341321418),(457,117661167575174),(458,126457260597382),(459,126458200121478),(466,1089994266803560494),(470,14905428604010761609222),(479,181424519471114),(491,12618099930801560543254),(503,9335137990867450216649),(516,1085491219483205826),(519,3579064711049474424854),(530,1522279351851835410),(533,999917329071677587),(539,1089988771796639890),(554,119307481817234),(557,76171292834332378567917614),(570,34155733468823773904060438),(576,1441253589946695712),(581,299616552525258930575983132742),(589,1121515618656944322),(617,12212041833064035336198),(629,307039356319737415769300418588),(635,121509458231453),(639,1139544312227045589),(641,1139534415615557826),(645,1139532215182966941),(657,133056008208589),(659,138554573168861),(666,23757471843),(668,16242229475),(669,136355885244595),(696,96721149902553962714087456),(697,13282196226605859799080),(698,13724918087124272185396),(706,8929066404872709161106),(709,8781690634857973473415),(729,1139516821147566234),(730,277331515718236839119298248748),(731,307042076661085965716877230124),(750,1139547611231781084),(766,72846082666534654858248352),(778,13872496542212319518776),(779,1950157048700657686),(780,9335169527060293648589),(782,100616656593031),(783,13724936101522781667380),(795,1020099166546597742856454406176),(811,224308694499386),(813,9335151509363584729282),(819,139104395927753),(833,14351864145614343323654),(834,36573843362457421347078166),(835,14499438098204019736582),(836,14647012050793696149510),(837,14315123789751604543522),(838,2312442300355490579888528234397714),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(842,3449143),(843,3023169),(844,3514655),(845,3547439),(848,3449113),(849,3514649),(850,3547417),(852,9335115471767922434203),(853,3350811),(854,3416349),(855,3383583),(859,136903694680231),(860,1094486873060261934),(861,14499591230488700059682),(862,14647165183078376472610),(863,217711624732730),(864,14362673238),(865,219910647988282),(866,1071959527396786315),(867,3186983),(869,3252519),(871,3350823),(872,3186987),(874,2629935),(876,3481903),(878,2810191),(879,5030592245946530158944270576828599),(882,3350835),(883,222109671243834),(884,2892087),(885,3579082725447983906838),(888,3547447),(890,3383611),(891,3416379),(892,80273610948675),(898,3547457),(899,3187043),(900,13097638698481107927106),(901,14647165200672710262850),(902,3187015),(903,14942313105852063088706),(904,15052993570294320398402),(905,3252579),(907,3187019),(909,3318091),(911,3285347),(912,1094498417932353582),(914,9298240007917235052746),(915,3514703),(917,6937014922040175475158881365704750),(919,116560246309013),(920,119311240405195),(922,999914580024598730),(924,16242303203),(925,80273610948709),(930,100949475365906288218857546),(931,1035908187906162790),(933,1089951383434608754),(934,1080944184179867760),(935,702641815480746012),(938,133605092835482),(939,12618036865563303231567),(940,132507124908237),(945,130854434496678),(947,557140121178950016088113012782),(948,1116972981198831736),(952,1661864000386105376),(953,102816283967515),(956,29319845722928921511723030),(961,1139516821147689113),(963,1094477526137757862),(964,1544791853705740358),(968,837771247530205330),(969,113643491678315715876069425),(970,106664641757330),(971,11806208973589243494429),(972,1139543212379734217),(973,1035943925054292115),(974,12212194982943049449538),(975,3416445),(976,1950094376806252576),(977,1103514963975757970),(981,8301904123565697523758),(999,684627416971264024),(1016,11326598117525976858630),(1033,36574286084320138514137113),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1040,36574286084332234618626073),(1041,1950089428668399638),(1042,133605831188693),(1044,80273610948686),(1046,14315123807345938333762),(1048,15033761888),(1049,133605831123122),(1051,16175128798),(1053,6774572421017909044438524787998786),(1055,1040432681274491015),(1057,13097485548602093813766),(1059,16912810108),(1116,8302034753246813462673),(1162,1094496769738989766),(1163,1639378441399271468),(1164,864786795631353905),(1165,12322934001327489499206),(1166,121510599205058),(1167,13577366650333038239821),(1168,3383655),(1169,1292568831210225696),(1170,176473763954710),(1171,9150621011627119288416),(1172,3088695),(1173,9150666047626010296409),(1174,1950094376537817120),(1175,102816283074587),(1176,3449209),(1177,3088705),(1178,549710667370013842463515697198),(1179,96723400612527874823880736),(1180,3088753),(1181,133606233923782),(1182,977399330331181209),(1183,3383599),(1184,1974487),(1185,3088737),(1186,299615645461932312132019552281),(1187,36574286124865180886564896),(1188,1585320401054597185),(1189,13872496542763753201752),(1190,2892063),(1191,8966162563799720968238),(1192,2941281),(1193,9298240007917234913482),(1194,55497560991351325149857787163791974466),(1195,8855473062466563088465),(1196,20771479616325677961960456857401491490),(1197,3481959),(1198,100617260703894),(1199,15973843139),(1200,74962256325246109491986630),(1201,119311374540934),(1202,34156139369251542462447686),(1203,1121523865061171353),(1204,3547423),(1205,307042076661049923723839471650),(1206,11142297321521979711530),(1207,828762948495417479),(1208,626472922927048227063234945070),(1209,1139534965304303803),(1210,11806425149669892284448),(1211,828762948696744083),(1212,67103316007406802958491783),(1213,8855198355534348337206),(1214,123154966519841),(1215,8965991420966902775942),(1216,11437526296992653131814),(1217,999917328803635350),(1218,122060556353741),(1219,2629947),(1220,139104396050640),(1221,1013430875457847450),(1222,8781695141208057634991),(1223,9187564043226314105007),(1224,1139547611231568050),(1225,1139543212849643722),(1226,9335142494467413090491),(1227,1121530463808848073),(1228,1139513522008596634),(1229,963850593868234838),(1230,3514721),(1231,2892097),(1232,29319845686888028388589600),(1233,3481935),(1234,1085473625417785504),(1235,8892344075504450085024),(1236,1121502422705299632),(1237,1134987379708313724),(1238,1008886590141939808),(1239,1085463174217842721),(1240,107214867234971),(1241,14899970243),(1242,3383607),(1243,36574286084320138514333728),(1244,2629943),(1245,1445686270402805782),(1246,2810167),(1247,1292563883072208918),(1248,76472860102856146064785568),(1249,3449175),(1250,2810143),(1251,3247018808625516986390),(1252,3383639),(1253,8892402629995650359441),(1254,1076485120411271378),(1255,1292563883072307222),(1256,9150548936445525671993),(1257,139103053611202),(1258,9150593984536427307062),(1259,2892119),(1260,9150593972441799458873),(1261,869297544836096124),(1262,1013431975707648145),(1263,1139547611231617208),(1264,15973753047),(1265,103366643761291),(1266,1139516821147631770),(1267,103366643826827),(1268,29319845722916825407553568),(1269,999917878961684627),(1270,67103315912804819283296390),(1271,1071959527463968934),(1272,122060220686486),(1273,1071986467243778223),(1274,1139547611231699122),(1275,133606502359210),(1276,1071983717189550255),(1277,3383631),(1278,29319698112943136233275424),(1279,9298280537558256320614),(1280,1139547611231748312),(1281,9335137999663073435824),(1282,2941271),(1283,851278747542053002),(1284,1044962120432017583),(1285,1071983717189542058),(1286,8486340029205837258813),(1287,9297942725251046023214),(1288,130857387450534),(1289,1004405532986228875),(1290,783706608773414958),(1291,1071959527463968907),(1292,74962293218737005958398120),(1293,1071962826468614313),(1294,1035930179346415643),(1295,842274297670213779),(1296,1085498366644265136),(1297,3481969),(1298,9150548926544216793134),(1299,123156980039697),(1300,6494024117452704669832),(1301,102808431255595),(1302,65289669010057027776749704),(1303,2028448957264014187361744988487686),(1304,2028404384168011861222355525255174),(1305,1693481561117065272),(1306,13872496542762679066649),(1307,977373487780929670),(1308,1116976274834137143),(1309,71939646596776408078729384),(1310,8301976196004014841902),(1311,13872496542762075086873),(1312,13208332681418425950255),(1313,2941239),(1314,130857051578507),(1315,13872496541113814548536),(1316,1139543212849643690),(1317,139104059564125),(1318,130854434504879),(1319,8929061901822569136274),(1320,139104597450972),(1321,9335052415876587913410),(1322,999917328333758611),(1323,136355885498585),(1324,1445686270402904086),(1325,19647258430258388293386262),(1326,136905573728345),(1327,139102985822317),(1328,995411528743608490),(1329,123154966773807),(1330,139100838338653),(1331,999920077649698963),(1332,130853629149353),(1333,139096073543773),(1334,136355885326525),(1335,7121204408759574691976),(1336,7674633757516427788424),(1337,139102985756733),(1338,1139545411738575036),(1339,14899765402),(1340,1396163716999209010),(1341,1134973634403524686),(1342,1139544860908855483),(1343,1080943079768596527),(1344,9150449786876590481433),(1345,8855450587357031080093),(1346,3449191),(1347,1013431426421948610),(1348,999917328870465671),(1349,995414828352340162),(1350,1103501219409232066),(1351,56831271429370115310145690368423247906),(1352,1013429227600052418),(1353,1121520016837673154),(1354,123709890822338),(1355,13872496542762007986201),(1356,102815746965555),(1357,9187577558973267247304),(1358,122059885076619),(1359,1035929630799093894),(1360,69519986937908557633470598),(1361,8486326530506415587462),(1362,1896046233139953686),(1363,1098993769745629262),(1364,16616688732438838669006218255830958086),(1365,616550058803180388147998015534),(1366,1094477526070509718),(1367,1013431976446238880),(1368,74961702850856956909060248),(1369,1094477526070542490),(1370,1013431976714641568),(1371,139104060383445),(1372,1121530462131003561),(1373,1445722007819452472),(1374,12987016787981636993041),(1375,3023201),(1376,1094496769738989718),(1377,139103120760986),(1378,36573843362462369216593952),(1379,1094498969164882074),(1380,12986944727638752886809),(1381,139104597319868),(1382,136905573990569),(1383,999917328870744214),(1384,995408229403074696),(1385,3247018815222586753046),(1386,139104395952316),(1387,1292586425544015904),(1388,9335119975917305544858),(1389,122059885224090),(1390,851278746333962378),(1391,1288077324331466777),(1392,1094498968359362743),(1393,8302034753246612430993),(1394,134156727935186),(1395,11806479192865420607517),(1396,4888650045273050160963861810184224),(1397,12507189738243388162054),(1399,8892402629997260972201),(1400,29319698144468883111936022),(1401,1089974476467519658),(1402,29319845722916825340444701),(1403,1013429226861772953),(1404,62480206769723252257225476491819876377),(1405,1288061931168702486),(1406,1139540462862344349),(1407,702645114417455128),(1408,139104194674893),(1409,13577312604388663763017),(1410,102266259726491),(1411,130857051701387),(1412,1085473624948064302),(1413,1094477526070411403),(1414,1544765462205054998),(1415,8781668103664690380955),(1416,1121498023719018542),(1417,2066283061724913549334),(1418,36573843362462369485094944),(1419,8781695141208057766023),(1420,11678318638),(1421,1589818499365290009),(1422,13873054991865252077593),(1423,240188176162094098593387642902),(1424,13577312604388730871887),(1425,3247018808627060539418),(1426,9298276039463033012434),(1427,12987070831177098764368),(1428,12986944725439193096224),(1429,71939646596776410427867330),(1432,869297544769020057),(1433,1035925232752582790),(1434,1121515617918664857),(1437,436896997308579865),(1438,1139516820946133145),(1439,1974494),(1440,13208413754460270772294),(1441,15906660574),(1442,1121502421899804825),(1443,827011049780056411862068756559),(1444,1949921),(1445,3514711),(1446,8965991420966903046278),(1447,101716705263662),(1448,139104597410005),(1449,8302034751047790174353),(1450,11806208971389683367961),(1451,194065949999126),(1452,15906619595),(1453,1697919189174255696),(1454,76473598085223930349969590),(1455,309514329667067985549920043037),(1456,999917878962176135),(1457,824256049930616982),(1458,34156139369260889183813712),(1459,9187523502579840655406),(1460,1085473625686343849),(1461,1950088878576943126),(1462,69521425955105635693035714),(1463,1121523865061089449),(1464,101167352135815),(1465,8486331036855090659496),(1466,783709903885025303),(1468,1288077325875019802),(1469,1892574),(1470,70424098443158198967468102),(1471,792339660002014796529583521821),(1472,9187550532427432263849),(1473,8781695141208057634985),(1474,119989577382464785461379138),(1475,71939646596776410226426050),(1476,1892567),(1477,123709958013133),(1479,9335174031210750476482),(1481,1080992019110232231),(1482,29319845722928921377816598),(1483,9335052415876789240002),(1484,11806479192865622130720),(1485,1589837196700745816),(1489,999918428583772362),(1490,9150670557827942711496),(1491,999914579554689163),(1493,3579064714900986707993),(1494,430849076431522406474520772654),(1496,116561857282242),(1497,1139540462862344379),(1498,5132056291677862923232846442594336),(1501,3247018815222586753049),(1502,8523395679382683443335),(1507,1139531666299707580),(1510,849303339624973870246088081440),(1511,549710667370013835315414908974),(1512,8966108530502549225518),(1514,1139547610761887957),(1515,106115221422141),(1516,123709823844512),(1517,1121530462130782254),(1519,157240564908054),(1520,86446387447722085613568025),(1522,103366642786331),(1524,9335169527061367455956),(1527,827042477460455760500823244872),(1531,1067477921022230682),(1533,123615727512368337815420934),(1534,1085464828652666896),(1535,9335169527061367455961),(1536,11806353092076122865689),(1538,8892402627248079315142),(1539,1085473625686147217),(1540,500916249596007452038377671161135122415682),(1541,1085498367919333575),(1542,1085498367919333552),(1543,8892402627796627103889),(1546,1094505567174320330),(1547,133606502359242),(1548,931043344219167655751412547668),(1549,2028448958170856153064497570004998),(1551,1504253408134668358),(1553,7261830577983853547571568783458310),(1554,8296332496021207130562548075782162),(1555,103375628089503363965288518),(1560,1949911),(1562,1085473625417711761),(1563,1085473625417687185),(1564,12323911273100780077126),(1565,7674768884197953249416),(1566,1094486323304448046),(1569,8154397742012795330696),(1570,623995230308510006020228079662),(1571,1445708812874612768),(1572,29319845722916825407619104),(1575,1094492920508293259),(1576,8966117537701804040345),(1580,122060555894923),(1581,122060556165259),(1583,120960373448843),(1585,6775144348107096136484854834585618),(1586,6774522901905032740218755923238930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575691,get4 s2575691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a44ca8a3d010d 0x1954431884b09e2 0xe94287885f0ca2 0x2a4c250852295db) (w 0x16442883a515da 0x2bb614182bc874b 0x193a596c57f16dd 0x160c2f48b2f83f6)) (q (w 0x21a59bc5b90b86 0x2122043c37506ee 0xb9c17887d1019e 0x2dde0b1808e9673) (w 0x3d25c6c02f12c5 0x17241d48b2b08d6 0x11ae428893b0a6e 0x144c07a83ab08e5))) (q (q (w 0x30f422d4b91885e 0x10d43074b9d8afa 0x21440258b8e973f 0x2ea64cf85209743) (w 0x13525d7c0cb02c1 0x17725dbc3e707ba 0x38c41f4bb989f2 0x144c5db849a907f)) (q (w 0xa141894bbf885e 0x10bc25280f49783 0x30e25e1c3a500b2 0x170c38d885d07f6) (w 0x14cc29a85a30ea2 0x1ccc4d1895b0a8a 0x305c42d838108c6 0x1ae420e83c90782)))) (q (q (q (w 0xed42f780f50096 0xe9423e88570ac2 0x2eb2025cbc310aa 0x1ae623e80f5096e) (w 0x198461c8b030f39 0x1d1428d8b270796 0x270c4d18a230e82 0x1ae420e84630e66)) (q (w 0x215c427885907f6 0x11ac42d838108fa 0x21541d280590096 0x12dc5ba46b99786) (w 0x118c233841d01ea 0x26bc290479d88fa 0x17b25bac47d135f 0x2dd41f983fd17fa))) (q (q (w 0x170c3ce89c30e82 0x216c1c086b910ba 0xe9442b805908d6 0x12e0258bc310aa) (w 0x218a35ccb270141 0x12945d0404b8096 0x1e761d2804b00b2 0x11ac42d83811555)) (q (w 0x2e841da89710c92 0x188442b879d10aa 0x12e1d2804b00b2 0x11ae24d8bbf1771) (w 0x1e761bd8381129d 0x1cac38c84850e15 0x213c42c879d1872 0x145c395470b8bde))))) (q (q (q (q (w 0x145e2f7879d0e16 0x30e4231842118c5 0x16bc4fd89c90e56 0x146c5ca8b650e7a) (w 0x1c2e1fd8811109e 0x1dd44ce81770a3d 0x213c42c883b123e 0x1c2c23f848507f6)) (q (w 0x1c2429a494f8702 0x2a143b58545123e 0x19aa384c72313f6 0x147c308816317ae) (w 0xbbc4ce879f0c96 0x247c42687750eda 0x1c2441d894f0b5e 0x121423f84890fa2))) (q (q (w 0x2e7442d83810e16 0x213c42c85cf07f6 0x21542b088630bde 0x160c58c47099722) (w 0x26744aa86b88e17 0x1dac3ba89fb1392 0x216c33083810bb2 0x21745ce83fb0e12)) (q (w 0x15845c888550e16 0x17bc408884f10b2 0x16841c246b990c6 0x2f3c4bf87550c1e) (w 0x31145b080f508e6 0x21445e8842f0a26 0x108426983be81eb 0x118c02a802106d2)))) (q (q (q (w 0x27ec4e4891b0142 0xfec28d8b950e7a 0x12245b387d08043 0x20442f7879d0042) (w 0x212c07a8855109e 0x215c35c88630ca6 0xe1602c83a50096 0x134e5ca8b391631)) (q (w 0x1c262e18b4f0bd9 0x134c2448b110fa1 0x2174327870907e6 0x3d442a879d070a) (w 0x1ae443186531096 0x1641d288570096 0x2c0c22d885a81eb 0x288c48d883b077a))) (q (q (w 0x173c42788591346 0x1e1c424438587f6 0x6f434982bf0582 0x159c2a5824f0686) (w 0x177c0f78535109a 0x1dac3a889670bb2 0x1c4438787d1150a 0x122428c872313f6)) (q (w 0x1ccc3958517090a 0x21641fd83850e02 0x17bc3188811109e 0x198433286531096) (w 0x21543ce84e509c2 0x218c07a84df17a2 0x16442b804b0d72 0x1d044d741ef874a)))))) (q (q (q (q (q (w 0x15c21c2c72b1386 0x1f4439489670e0a 0x121424485191076 0xafc38483f3070a) (w 0x1e740f7885d0c9e 0x13842728bd110aa 0x1ae407a84df0cca 0x17bc427885910c6)) (q (w 0x12c42b8059074a 0x12c3108bda81eb 0x12e02c80f5074a 0x2c6207ac28516e5) (w 0x1641d287210b0e 0x120c51741ef8096 0x1524028811d0046 0x27244908adf08ce))) (q (q (w 0x1d521c2c0cd0d5e 0x1bec4fd8b47126a 0x1eac0b1884d15ce 0x13cc1d387f30a5e) (w 0x12c42178bd1122a 0x116e28782bf0e42 0x1a4405d82750541 0x159c01186bd038a)) (q (w 0x1b2c29a85450a96 0x20ec38c871d0e26 0x19ac2d785b11872 0x2b9c37e86ff0f3e) (w 0x1fcc3d5884d141e 0x14bc294816309e6 0x17bc408884f10b2 0xafc32386110732)))) (q (q (q (w 0x24842878b7b10b6 0x1e744fd83f100aa 0x194c425845b10aa 0x12c39084b10c9e) (w 0xe940f7886300b2 0xe940258721147a 0x1fcc3d58b7e8177 0x14bc294816309e6)) (q (w 0x1bec51e850f057e 0x12c40f7864f0176 0x218c02c83a50e42 0x47442140bb8096) (w 0x584011853500a2 0xdec06385490a8a 0x17bc217891508ee 0x21543ce838484eb))) (q (q (w 0x1e7c33585d104ea 0x1bec37e86af1242 0x1f444268a0f15ce 0x13cc0cb819b0fe6) (w 0x14bc29487ad02c6 0x2ec1f983f707fe 0xafc2878b7b10b6 0x7bc323864f0c22)) (q (w 0xe64408884f10b2 0x12c1d287210962 0x193a05dc86300b2 0x217420485810e12) (w 0x12c404388510176 0x16402583a50e42 0x137c2878766810f 0x12c39084b1010e))))) (q (q (q (q (w 0x1a2a043c059074a 0x14a205dc5350e0e 0x191c1d881ef89e2 0xe9439084b10c42) (w 0x166043804b00b2 0x12e02c850f0095 0xde202cc1ff0b11 0x189c54d40878b76)) (q (w 0x113c1bc427586ea 0x274c5ea83788543 0xe9655f85de870b 0x12e222dc61906f1) (w 0x120e2dc8667156e 0x1a4a25cc9430a39 0xc42269c24f04a2 0x17dc1534517865e))) (q (q (w 0x159e0c783508a33 0x15c6387877f0ae9 0x2a2a2bac42f0c0d 0x15842ae45af87b6) (w 0xcbc4ed83508b63 0x17de09a8b0a8ba3 0x186621980e908ed 0x137235cc6230c0d)) (q (w 0xde235ec4350266 0x1b2e2dc8667156e 0x119a384c2890631 0xc2c26b470b86f6) (w 0x189421686790c1a 0x12e02588528e43 0x1482395c70f0efd 0x1db62ec8767957e)))) (q (q (q (w 0x83a3bac4870a41 0x2e6c290420f886a 0xddc2df8be88f3b 0x15fc178864e8f57) (w 0x204655f85e08fa3 0x1782421c407157a 0x184c4db484b8ac6 0x116e281845a90a3)) (q (w 0x21661bc83e70bcd 0x193a42dc0b7086d 0x19042f3485d85da 0xd3a431c5bf0cea) (w 0x114c316491f847e 0x2af24a1c649126b 0x18221d2c407074a 0xf7c036494f8a6e))) (q (q (w 0x258629b896092ab 0xc524b8c2170629 0x13a45af49af8422 0xcac27489e8941f) (w 0x2aae16d887a947b 0x21da581c2130631 0x14dc2d54b1184a6 0x2ce63298864964f)) (q (w 0x31225a3c08510d9 0x21225a7c49705b6 0x4943484b5f810a 0x168411e4b658246) (w 0x1414280837896cf 0xc74168834296eb 0x280e2068a0285a3 0x2dfe1208245036d))))))) (q (q (q (q (q (q (w 0x205a5c8c0770f5d 0x1a4a5cdc013001e 0x4c418a4b9d85b2 0x2e6e0048b9a9743) (w 0x2eb6229844b0c0d 0x21b25dcc3310cf5 0x98411c4bbf80ee 0x2f1610983149787)) (q (w 0x1cda5e4c5371759 0x275c4a44bcb8f42 0x2a1e2288a86979f 0x2f4626c80b509a9) (w 0x155a5e9c2610475 0x137c28e4bd5839e 0x1cae3958c1897af 0x2f6e13182eb06a9))) (q (q (w 0x2b125eec2890625 0x252a562c24b0ac6 0x158c1bf4be39262 0x2f9e1fd886c86ff) (w 0xde25f4c5c11829 0x17245e48b2b076a 0x25fc5cf4beb8a6e 0x8d25f6c86b102e)) (q (w 0x2cc1884bf1839e 0x1cf428e4bf3862a 0x2fe61758b9a97eb 0x1dfc14086530c3d) (w 0x17623bfc2990dc6 0x1c9c1fb83f1079a 0xf36490876b0eb6 0x1944444828511e1)))) (q (q (q (w 0x8fc11b4bfd8ca6 0x274c26b4237837a 0x30463168a9a9807 0x157c2b081bd0d09) (w 0xf6420c4c138aaa 0xde422884d6982b 0x307615883189833 0x6c24ddc9bb068d)) (q (w 0xa2c3074c21815e 0x11dc1d483949853 0x30b62188c2b88f6 0x28c2617c42f0c1d) (w 0x10bc614421b8436 0x306656d8c189867 0x8f261ec1d90575 0x26ea61fc1af035a))) (q (q (w 0x7e40ef49bb858e 0x16aa0efc5550abe 0x13f43ff4c418432 0x312e27e8800988b) (w 0xada626c38b06f1 0x293c0f081f50522 0xaac1048a9898a7 0x2a6649f89b5045e)) (q (w 0x2d52368c6d10d15 0x1b541174b558496 0xed41d584788dab 0x2e8e2cd8ba298ab) (w 0x1ee262bc5c31881 0x19c43164c5d8122 0x13641f385a898c3 0x113426c4c638782))))) (q (q (q (q (w 0x252a633cba7086e 0x113421b4c69891a 0x31b60e088ec98d7 0x31be1bc842d1805) (w 0xdd427a8bc71805 0x15dc2ab4bc794ee 0x31c60de822e9807 0x16a2043ca21010d)) (q (w 0x19d433b84c70612 0x29863398a6098e7 0x31d62d5867f09b1 0x31de2c884cd0d01) (w 0x298433c830b18e9 0x1a04260867894c3 0x31dc53085930612 0x181c05b828b18e6))) (q (q (w 0x16aa530c6210c12 0x1ec2639c5a507ba 0x1ee263ac88500ee 0x24463bc08500ea) (w 0x31ee1ff85e098f3 0x21c23b6c3fb0ed9 0x36c2324c6d98da 0x227c0ba87b298fb)) (q (w 0x3206042804a98ff 0x1ffa641c08510a9 0x2022642c8850242 0x23d2643c88f0242) (w 0x1472644c8890ca6 0x31dc0254c8b89d2 0x323e125889a991b 0x32462ec85db07f6)))) (q (q (q (w 0x1512649c0851135 0x272449084630bf2 0x1a3c36945f98702 0x1f1412e88a6992b) (w 0x3c004874a992f 0x326e12b80089933 0x206a64ec2570f29 0x8d264fc00f0012)) (q (w 0x3c00481af035a 0x4c64f4ca18376 0x32860098ca0993f 0x8f2651c013103d) (w 0x3c6514ca58b9a 0x20cc3174ca38012 0x172c11c4ca78c12 0x32ae2e382349953))) (q (q (w 0xbd225cc4b90c79 0x1372656c1f5055a 0xb541c94caf816e 0x32ce29b855e9963) (w 0x32d645183811139 0x8d265bc5370aad 0x18aa65cc1fb03ea 0xfc0884a7594ea)) (q (w 0x7ec0fa823a9977 0x18a653a8628997b 0x29d61fe840711ad 0x32fe0c284071289) (w 0x78a660c5b90bd1 0xf940ad4cc383ea 0x30aa0adc5050a5a 0xff42904cc58866)))))) (q (q (q (q (q (w 0x33262e4855c998f 0x2362665c0790f5d 0x188433b4a7b94f6 0x333e1c0886c999b) (w 0x23404a83e500dd 0x334e0e6823a99a3 0x25266ac1db0479 0x172c3b14cd78082)) (q (w 0x336610985aa8ec7 0x32e266dc02d0ec5 0xbb41aa4cdd8426 0x32ae1098caa99bf) (w 0x61624b81850749 0xe9623b8b6101d9 0xc52670c1db0475 0x7341194ce38672))) (q (q (w 0x10441bc4ce584b2 0x178c20b440b8816 0x8ea2f1c3e30762 0x3084673c67f005a) (w 0x19ea674c2bb056a 0xed45c94ceb93a6 0x13625c9c6490c96 0x147a676c3c7025e)) (q (w 0x158c2ed4cef87f6 0xfc2679c24b19e3 0x2e8236ec4630dba 0xcbc1a74cf58662) (w 0xd1453985de99ef 0x1d0c3828a2314e7 0x4da67cc5210e92 0xbb467b4cfb80be)))) (q (q (q (w 0x33fe204852899fb 0x19da680c9d30cf1 0x104c1bc4d038b72 0x24b611f892c9a0b) (w 0x24ea683c13109ad 0x155a684c3b50752 0x8ec10c4d0b8afe 0x208624688209a1b)) (q (w 0x1702687c4df0cf5 0x289442b4c7398e6 0x224c24687d4944b 0x21ec24687d29a23) (w 0x3456171864e9a27 0x345e243848d0fc1 0x345c3f5848911e5 0x237c24b87de9a33))) (q (q (w 0x180c05b82909a37 0xdd41bb841a9a3b 0x346468d88e89a3f 0x1f7424488ce9a43) (w 0x27b64f6899a9a47 0x2db2505c5cd1415 0x23c2692c4730756 0xa42693c7e90912)) (q (w 0x34a615d82b5015e 0x122695c5cb0d01 0x85411c40498766 0x34be1f5806c9a5b) (w 0x34c61b98af7134d 0x193c3248453010d 0x34ce0fc823a810f 0x5945d74d3583fe))))) (q (q (q (q (w 0x11cc1d5864e975f 0x11f43278d209a6f 0x34ee26f84d69a73 0x21da69ec5bd0cf5) (w 0x98c5cd4d3f97ce 0x350e279898a9a83 0x1eba6a2ca910a5d 0xfec2904bbf977e)) (q (w 0xc840c189a09a8f 0x2a1e24f8a869343 0x35261b983770975 0x2552630c45718c1) (w 0x144c48a405b80b6 0x1d662e18758922b 0x2fe24aac5cb13e5 0x25f463f49f385c2))) (q (q (w 0x2f6e0ca8bda92fb 0x16ba5fccd171a35 0x18945a845af86c6 0x1e56009879496a3) (w 0x2fc23bfc5f50efd 0x170c6604bf18b9a 0x33062e58d2c98ff 0x25e268bc4a51a6d)) (q (w 0x15042b849798016 0x2eae2448baa8ae3 0x256251ec1831479 0x13d439049598a7e) (w 0x306653b8c188e43 0x1e525c5c50f1715 0x13e44b947958376 0x2fa62e48be892e7)))) (q (q (q (w 0x25825a7c187169d 0x97c58449618b92 0x265627c89949613 0x346e47a816b101d) (w 0x4de0028007026d 0xe4a696c4210e1d 0x2c5e49d8537162e 0x71269bcca11631)) (q (w 0xff43e44d4b804e 0xff43ff4d4d91ba 0x6f411d4d4f8f4e 0x2c626a9c5491aa3) (w 0xe044834b1985be 0x72c50c4d5591ba 0x6b26abc5c703b2 0xb542c64d598376))) (q (q (w 0xdec5044d5b8aae 0x35762e6823a9413 0x357e48385631225 0x168c6b0c0610431) (w 0x305a6b2c5a51ac7 0x34a24fbc9f71ac2 0xffc4684d6183e6 0x31cc2d24d678f7a)) (q (w 0x240c2b1890e98e7 0x3c0098c3e9ad3 0x95c0dd8c9b1ad7 0x3c00987689937) (w 0x32c42af4d6d8012 0x35be22784769963 0x17a26b8c0ad01d9 0x143c26c4d739a6a)))))))) (q (q (q (q (q (q (q (w 0x35de1f5806e9aeb 0x329a6bcc0ad0625 0x2d6c31d4d7b850a 0x3d40f9878696b7) (w 0x3c00981b29afb 0x4c0d64d7f8012 0x113e227862c9b03 0xbb46c1c257069d)) (q (w 0x344e689886e9b0b 0x18ea608c4571821 0x32bc1894d878ac6 0x84c6544caf8266) (w 0xd2e1a582389953 0xd9c1b1836f12a5 0x36262178b6092a7 0x47e08f811d0d21))) (q (q (w 0x2f0a6c5c13109b1 0x282c29c4bc38b8e 0x363e3ca83189b1b 0x1ce62d387390b51) (w 0xc426c8c2630f29 0xb415b4d93850a 0xada6cac2850f0e 0xb40e88d978f2a)) (q (w 0x366e0eb823a9b33 0x2a2a314c6290ced 0x11dc23d89f10752 0x189c228864a9517) (w 0xec41d7864e9b3b 0x368625a80ee9b3f 0xa143164da38942 0x369e2e585aa9b4b)))) (q (q (q (w 0x8ea6d4c1ff1ab5 0x76415a4dab8396 0x34ee20e8d3a9b5b 0xadc15d81d30f29) (w 0x36c6184834e9b5f 0x136a6d9c1d31961 0x158c2a34db58b42 0x250e4a18d149b6f)) (q (w 0x193a050c3810141 0x54249ac649126a 0x6641aa852b03fa 0x36e60cc835482a3) (w 0xb3c24680cf0d09 0x36ee13d82a68d0b 0x35fa6deccb91afd 0x144c1c94dbf85ce))) (q (q (w 0x17403087549b83 0x3c00987ce9b87 0x72c15d4dc58012 0x240d74dc785ca) (w 0x7d40dd8dc98026 0x329a6e5c2bd056e 0xb8c16f8dcd9afe 0x374600488289b9f)) (q (w 0x21b26e9c013001e 0x5a6eac8d50382 0x3c0048dd300f2 0xd3c1348b090026) (w 0x195464f4b0996d2 0x27d464c832f16d3 0x2c240098d7f0f2a 0x375e31086489613))))) (q (q (q (q (w 0x2c24132858318fd 0x376620683789613 0x376e3a586551035 0x6bc6eec5c31491) (w 0x2c2417681bb1afe 0x378619786769bbf 0x2c2417680091bbd 0x4c58482ed001e)) (q (w 0x32826efcb0905da 0x19544814de38b8e 0x32c3ef4de5911a 0x3344434de781b6) (w 0x3344374de98faa 0x1ef26f3cde70fa6 0x5a6f5c16d02e2 0x4c64c4ded801e))) (q (q (w 0x21ec0e089049bdf 0x2b6c54584d69be3 0x24526f9c513085e 0x24521d5c3ab076a) (w 0x34926fac3a7075e 0x16bc41289150a9a 0x29dc3aa83ab06f2 0x10bc28984d715b6)) (q (w 0x153606d82a88757 0x86e11780530435 0x33ca6fbc121175d 0x8f23b8c24b0ee2) (w 0x84c5344df983e6 0x37f604288d09bf7 0xd12521ca430a8d 0x5bc1a14dff8496)))) (q (q (q (w 0x33944184e01858e 0x38166fe88569c07 0x381e47a865111e1 0x2292372c6e50f01) (w 0x9b248cca7f1232 0x7f41364a7f83f6 0x1f92049c093011e 0x9741a94e0982de)) (q (w 0xd941b88b249c17 0xbc46e94e0d86ce 0x25cc2e58b049c1f 0x182a2d4c5a30b52) (w 0x29645aa4b05850a 0x114c25e4e11858e 0x170c2dc89ca9c27 0x385603a87ba9397))) (q (q (w 0xb6c6004e1790aa 0xc9619283289803 0x2ea194c21319e9 0x147a05dc655063e) (w 0x1c4470cc4011812 0x1c3a70dc48f0926 0x17c429a87511c32 0x18fc31d848f0926)) (q (w 0x1c0c4988a23133a 0x158c1a186ff0e02 0x1e022f8c2d3063a 0xa7c30f875189a6) (w 0xd0c31f863b091e 0x139427087109c33 0x2ca62498b289c3b 0x26364c681d91b51)))))) (q (q (q (q (q (w 0x72611780230391 0x1d8a48bc21f122d 0xc745ce4da9837a 0x92c1a28975063e) (w 0x155c69a8d5a973b 0xb3416186929c3f 0xb3604288ce8587 0x151a349c2d506f1)) (q (w 0x7643b14e218382 0x38961fd88ce9c47 0x288c2ef86610a3d 0x389e381899d0e02) (w 0x1b3c3b289170391 0x123c1ea87110e1e 0x148428f856f0ada 0x288c4ce85e10bbe))) (q (q (w 0xe1a0e4c7010e06 0x10d4533456f810a 0x2d046a585468ecb 0x35442a349178ac6) (w 0x16de1ea85b69a97 0x245c31f86cf1c35 0x24844988a23133a 0x1bec37f87010e06)) (q (w 0x1b1c48b46cf8ac6 0xc743c2868b1242 0x93c36783431c32 0x1b3e2b182510496) (w 0x26743b58e1b0a41 0x1b1c48b875b1242 0x1b3c16984d30d16 0x1a2e128824b049e)))) (q (q (q (w 0x252363c6911c39 0x10d430546cf8312 0x386e25a864a9c33 0x172c29b81cf1a15) (w 0x387603b88ce9a17 0x1b02714cd0b0d81 0x8fc11c4e2b84b6 0x16ec1e085a69c5b)) (q (w 0x14ac280840a9c5f 0x277457b85018a5e 0x237c3dd88011c63 0x58c0bb817302d2) (w 0x38ce0b787df1166 0xaaa63dc25318f5 0x194c4434e35837a 0xd5417586c09c6f))) (q (q (w 0x171c3404e398316 0x38f60e7823a9c77 0x38e471fc2570d81 0xb1c52c8e009c73) (w 0x296643787df1bce 0x94c6eb858311c9 0xd0c1a282bf13a2 0x15ec63f4e41913a)) (q (w 0x124c1ea84ea9c87 0x147c55e85df0882 0x288c4ce840711d2 0x1c0438188e51bae) (w 0xd1412d81ff03f6 0x2384458831b0d82 0x110611f813911d6 0x177c28f85ad1a1d))))) (q (q (q (q (w 0x1c043818a23133a 0x28ce3088a329a1f 0x62470ece1d0f75 0x157401780f09c8b) (w 0x45c08c85cd017e 0x26dc2b1847d11c6 0xffc4674e478c76 0x252428388de87ff)) (q (w 0x17842d686330cea 0x391c30883ff0bbe 0x1c0c4988a23133a 0x274472086ff0e02) (w 0x23946eb87bb11d2 0x7ec12c81f303fa 0xc6c360825b03fe 0x177a319c23f113a))) (q (q (w 0x1c043dd8a2307fe 0x2744360834704b2 0x19e433d86210b5a 0x13f41ffc89d047e) (w 0x23ac3198e2b11ca 0x171c6b94e419c6e 0x391e57b852a9ae7 0x38dc47585b91ae5)) (q (w 0x173471e4d738d82 0x24c431d856311c6 0x23a44e883430dfe 0x23ac33a85dd0c22) (w 0x238a724c89d1c6e 0x38942ec8563129e 0x27441a187011446 0x375a4a7c89d11d2)))) (q (q (q (w 0x391a699c2f11a66 0x237c723c5bd0a1e 0x19bc2e58d33129e 0xc6c4598e490b5a) (w 0x239471b88eb0d82 0x13f47228e411ae6 0x23aa4a7ce3711d6 0x23ac27e8e3715aa)) (q (w 0x14dc16a4d339c6e 0x17626b9c8e3039e 0x18ec3c58a231c4a 0x16f41bc8d730ac6) (w 0x1e2e46f85ad1166 0x188447486c10c4a 0x19e4472867b0c22 0x2d6a720ce3711d6))) (q (q (w 0x35cc298856307e6 0x22cc2de837915ee 0x1b043128e410b5a 0x19ec308862111d2) (w 0x38dc475867911ca 0x19e431089d10b96 0x34cc27e8e3711d6 0x38dc4758e45129e)) (q (w 0x1b0412c8e1c929f 0x34ce2de865a96b7 0x19cc6b9cc0d13a5 0x268671289a09c83) (w 0x3872722c94f0669 0x16e46b94e49832e 0x35ce45985c715aa 0x27442e5878b0d81))))))) (q (q (q (q (q (q (w 0x1844310862511d2 0x182a3c5c6790cf6 0x1e2c3408e4b8982 0x2674712851e9c9b) (w 0x18844e883430e06 0x1e2c26f88df1c9a 0x172c44e88010642 0x39246b9cd7311ca)) (q (w 0x253c71b88eb1c8a 0x391a724cb5b110e 0x35cc278867b1166 0x253c5ad8e491c8a) (w 0x253e71b88eb110e 0x1b0412c84410f75 0x1e2c472444191be 0xbf4411478b95aa))) (q (q (w 0x18844748a350f1e 0x237c3ef886f0c22 0x1abc182816096b7 0xd0c37d8a591ae7) (w 0x21bc3ef82c71bce 0x1acc17e8aa494b3 0x29641808aa582c2 0x1f7c6f3886f058e)) (q (w 0x253e443889d129e 0x28ba52cc3e315ed 0x19544734e4587a6 0x193a724c8871c8f) (w 0xbc42df8583166a 0x393e4a78e489c9b 0x227447584410f15 0x2b541ff88e48883)))) (q (q (q (w 0x391c220818d0c66 0x111c05e43ff91d6 0x6d410e81430282 0x1a3c34f86d3041a) (w 0x34406b80530d06 0x2004090830715f6 0x1abc37a86ad07fe 0x22c41a286fb0dfa)) (q (w 0x2274113886f1056 0x14e138823f01e6 0x26d44c085cb1aa1 0x23a44e883430df6) (w 0x2f6138889d10de 0x1b0456685bd1669 0x392405e86210bba 0x393c02988eb1166))) (q (q (w 0x34ba029c8871c6e 0x2ac0aa81590312 0x3474614800d0166 0xa3433c867b0c02) (w 0x14c18d83211002 0x38dc47588871c9e 0x253c4734053913a 0x21bc443827104f6)) (q (w 0x379c1638a5a817b 0x34ba0a0c7df10de 0x5540ac8b5b0322 0x30a400680b30156) (w 0x19e433d86011a3a 0xb1c6f388eb129e 0x200418d886f0fbe 0x14c44e81410642))))) (q (q (q (q (w 0x14e4438e37017a 0x391a0a0c50f09ad 0x3252029c88700a6 0x2bec10680d101ae) (w 0xc1c0a1821d009e 0x1bf435786f50d5a 0x2cd2027c1210df6 0x22cc310864b09f2)) (q (w 0xd0c15f89d11c8e 0x13f4400804f113a 0x89c437882b1162 0xc84625404f89be) (w 0x296a027c89d009e 0xb1c27e88010642 0x14c02787df1bce 0x23ac4378887017a))) (q (q (w 0x237a027c89d1c6e 0x13c0bb8e330a1e 0x2fc0aa404f913a 0x17f4255852a80a7) (w 0x35e3088a50817b 0x14ac29684ad0815 0x8363108678836b 0x238a10ec5c71979)) (q (w 0x8744728cbf1aba 0xafc3dd86c103ea 0xd4c1a787df031e 0x38dc47583331c72) (w 0x9ee02788df11d2 0x38721ffc3fb1289 0x1b041758355032a 0x1a546a882a88883)))) (q (q (q (w 0x379c1678df70d66 0x9ec40084410fbe 0x34ac71f867f10de 0x143c4748887009e) (w 0x2e4c11a427b9a56 0x17743108d0b0b2e 0x19fc32a88e714c2 0x377c36082ed1a56)) (q (w 0x38dc475827b1c7e 0x274a220c04f110e 0x239c4ef8dd7076a 0x22cc36082ed0caa) (w 0x23ac027827b0882 0x15ca027c8871c6e 0x9ee2a3854b073a 0x17ac51083e706f1))) (q (q (w 0x11060af82aa873b 0x269a13dc53504f5 0x141454945739526 0x23aa282c52d0a5e) (w 0x292a319c8870ca6 0xb3442a46838b72 0x2982027c04f0d3f 0x2d446ec46d38a6e)) (q (w 0x1e2e2f58c0d0deb 0x21be040807b0d1d 0x19e24a2c0b70515 0x170c2f5494f8c4a) (w 0x189434949818b72 0x22e2349c5c90a6e 0x11441ce49a7882a 0x14ac52c8bfe873b)))))) (q (q (q (q (q (w 0x386a4e8c4f10a5a 0x14dc6584a4b85de 0x2b5617386c094b3 0x1b3a5adc40d1a09) (w 0x33046744c4b806e 0x8743604c959aae 0x16e47158c94843b 0x87402788b3167e)) (q (w 0x13a10ec63311ca 0x1d641c24c9595aa 0x75c009899a9a0b 0x31fc660858319d2) (w 0x13c4598b3f1c56 0x18cc10e88e5192a 0x33a629b8e46843b 0x245a68ec0df1335))) (q (q (w 0xc7c35d80bb0d92 0xd1c1a282d905a6 0x178449087770e0a 0x20ac4708e250c6e) (w 0x158c02782a3110e 0x1d4c2f884d28c6f 0x1954712868b0a6a 0x238445888e30c6e)) (q (w 0x13c15188871056 0x33a44c645f191d2 0x237c44385f113f2 0x19642e7804f10aa) (w 0x215410e8633113a 0x375c1da80588be3 0x221c723805993be 0xed428546378b9e)))) (q (q (q (w 0x1a2e4ef8dd7041a 0x18dc11d81cb0d81 0x34a231bcc95009e 0x325431b81d91c52) (w 0x215410e85f1009e 0x7ec360421d8c66 0x18ec341851e8be3 0x1bfc3818931133a)) (q (w 0x1584675831b0686 0x260463f8c0d07e6 0x23a445985b90be2 0x38942f045f1857e) (w 0x23a447185630c6f 0x25d43808a230496 0xafc46f85f111ca 0x1a0e1018b828be3))) (q (q (w 0x391c02785370d82 0x38522f8c8870be2 0x1b2610e86c104ce 0x18941bc840d1c29) (w 0x33ac19a850b14a2 0x22cc3648981181a 0x1b2610e86330b72 0x1b2429c8d631491)) (q (w 0x18cc2dc821d044e 0x215672186c08d93 0x358248bc5b913ed 0x89c48b804f0be2) (w 0x87436488550d82 0x18da364c89d0c66 0xc6c1a287011446 0x87444e824b11be))))) (q (q (q (q (w 0x268440046378ac6 0x19ec42ac4df09fa 0x124c2b7491791be 0x13f40e18e2519f2) (w 0x2ec400822f1682 0xd1438a832105fe 0x1c1434d8921173a 0x1dc43bb876b05a6)) (q (w 0x18dc48b85ad19e6 0x20ac125826d03ca 0x23a4471888711c2 0x227446f863311ca) (w 0x9b6364821d044e 0x1eea249c1bd0a91 0x81c03c83b10d9e 0x15140de81c3070e))) (q (q (w 0xbfc05d8801045e 0xd1402387150642 0x1a6c49087df173a 0xb6c16983990e0a) (w 0x1dc41bc87770ed6 0x16b42de862519e6 0x79442a867b0cf2 0x239c45986c10c6e)) (q (w 0x2384415824b0caa 0x18cc10e8563110e 0x238c136889d11be 0x239431985f111d2) (w 0x11e10e889d0d92 0x1bec49f8e250391 0x13c15188e11162 0x16f434940bb8a86)))) (q (q (q (w 0x2004285867b0cf2 0x2ec1a2831b0642 0x22cc36081d305aa 0x14dc1258659110e) (w 0x391c47288e9009e 0x237c44386c9008e 0x11e10e8633113a 0x18ec31f84430c3d)) (q (w 0x15e420985ec8177 0x11f456a89de8387 0x177418d84df13d2 0x391c2dc804f199a) (w 0x10341c241c9910e 0x9244c08c0d0f76 0x22cc2dc81c9047e 0x16b42ee41c991be))) (q (q (w 0x15844f485db09be 0x9b64ef8dd708fa 0x13c32a88e715aa 0xd143808a2311ca) (w 0x92c46f88870636 0x227402381c911ca 0x239a16ac633043a 0x1c0432a8a2304da)) (q (w 0x1a2c72342ff868a 0x2b5417f83211002 0x13c46f88871166 0xb540e488e50496) (w 0x87444e8633008e 0x7260bb88de808f 0xba42be84b70c9d 0x22740e48046843b))))))))) (q (q (q (q (q (q (q (q (w 0x233c2e58c82808f 0x22e2023c04705ab 0xa1c5cf42ff89e6 0x1a042878046870f) (w 0x158c3c98cf0808f 0x15be0e58d288733 0x6d22f8ca930a55 0xb540234197832e)) (q (w 0x189c2c8838e808f 0xb5632888e6836b 0x1b02043c0870bd1 0x18de027804705be) (w 0x18dc1aa82630d81 0xb241a14637808e 0x1a4e455887d0d17 0xa02364c2c90fe9))) (q (q (w 0x1dc44d46cf8fe2 0x1dc632e89b68e2b 0x1e141a186690c79 0x1fc65268c8c8f27) (w 0xc543a4831b0f41 0x21b41fe82130a42 0x1e864338131047e 0x1cc5bc8bfb18f9)) (q (w 0x22b4413871100e2 0x111427283fd080a 0x18f428e85210a7a 0x2724498899d0c7e) (w 0x1bec37f87030d5e 0x1e8438a82c9068e 0x1dc46e4071847e 0x1cc0388c8c80e7)))) (q (q (q (w 0x101603b88da80e3 0x121c202407180e2 0x6840b187f100e2 0x101603b882880e3) (w 0x8ec11c81d70422 0x1e8650f8c770096 0x4b411d81cb1b1d 0x1d402547f18422)) (q (w 0x7ae10881ea9057 0xff446b825b1ba5 0x101242acabd0a42 0x10164b78a1f03d6) (w 0x328c40f81f30d89 0x1c14202831b068a 0x8fc50f88550e92 0x37e46c7440592de))) (q (q (w 0x20aa362c211025a 0x229a202c7a1080a 0x4b46c747a18ca2 0x8ec3b481cb0422) (w 0x2156243882b1b36 0x287c4b786c50ed1 0x101424388551056 0x58c0d08071143e)) (q (w 0xd0c334851c90ab 0x1bec39e86698c7a 0x22e635986af1262 0x267437d87850cd1) (w 0x1532334c6ef136a 0x186c14048e19aa2 0xc6c3708851136e 0x9c405183130006))))) (q (q (q (q (w 0xa9c08d80510046 0x19a406d8b790a9a 0xbec3d782c91172 0x1f243d487b502c6) (w 0x5a001c4870f66 0x1eb230dcd9b0fe2 0x186e30d86e198ee 0x287c4b786c5002d)) (q (w 0x287c0d0861b0dc2 0x21543e380030c37 0x1b860fd82f48d8b 0xe03880030f8d) (w 0x2400781ad0579 0x1c63ca81bb0026 0x147c24383fd11b5 0x40403847ad8a3a))) (q (q (w 0x1b1400187f185ca 0x1b1617280708007 0xd0a428c2591499 0x1bec5bc851d027a) (w 0x1bbc4da8699133a 0x2de45f282a690ab 0xb2445c866911c7 0x121c19c8b9b01b6)) (q (w 0x263619c8312922f 0x175c11f85ed1219 0x1bec31f83470ac2 0x1acc35783f31262) (w 0x14822ebc161081e 0x27244ce846707da 0x1a4c46e86fb0e06 0x175c08d83130636)))) (q (q (q (w 0x36c42a82a704e2 0x245c43e880f0592 0x2932349c48710a2 0x244c51e8917847e) (w 0x194420085709343 0x1e7c4ce866b0a3e 0x242c37e870312b2 0x231c11f8261068a)) (q (w 0xb141608a4d1082 0x244c19584e910f6 0x20344d0847f090a 0x58c00181890d26) (w 0x242c67788da9343 0x26d44ce88e104c2 0x268457386fb0e06 0x244c406887b09d2))) (q (q (w 0xc0c481630d26 0x14dc21c8b249343 0x32d43288425114e 0x9408f889b0e5a) (w 0x31f4233811d083a 0x1cf44b489c916f2 0x13a406d851d0e92 0x22a43fc8867090e)) (q (w 0x117c40e88971156 0x1a24353812693ef 0x1a9e03d80a30d13 0x5843fd87ef037e) (w 0x19a4507854d054e 0x2d1c16480db1172 0x21446e41bf890e 0x293617d81bf1493)))))) (q (q (q (q (q (w 0x25a45bc811d10dd 0x1474160874916fe 0x2e0e2748a3d141e 0x29345cec08511b5) (w 0x58c4fb89a10096 0xc624d0c0030312 0x8f40e58795026a 0x2e7e3a78a4d8422)) (q (w 0x2f964c682851931 0x31c15b830f0471 0x72c5f2811b02c2 0x1d244b486510476) (w 0x13a451e851d047e 0x2e7e4b78a1f173e 0x121c5cf8a4d1355 0x2f7a526c96f143e))) (q (q (w 0xc643578b9f818e 0xd143ca86fb056e 0x8f411c81cb047e 0x20343b4832b0422) (w 0x287c4b78a4d1226 0x2f96328880a949b 0x1ffa5fdc98d050a 0x29340258c83810a)) (q (w 0xce44b8874a992b 0xa14674c7950c3a 0x2dfa67cc98d143e 0x20f447d88c30d1e) (w 0x31c06982b7050a 0x46c0b0807b0102 0x1d244b4865119f2 0x28f4507851d05a6)))) (q (q (q (w 0x29340258c9509d2 0x10745824c95890e 0x34be10b8ce299f3 0x32545268a490095) (w 0x365458581ac949b 0x243a64ac8c90f0e 0x287c64a8d5d8ca2 0x58c0c48a4d1226)) (q (w 0x358609a81ac992b 0x357446487871b2a 0x58c5268913192a 0x1e8264aca1f0312) (w 0x2e7c4c647a1850a 0x1d244b487a1056e 0x1fe427484870a3a 0x2e7e64a88a91156))) (q (q (w 0xc0c481631342 0x1fcc37088e09343 0x19a417d81bf0fea 0x1fce15f8487141e) (w 0x18f25fdca0f17f5 0x1c1449883430cbe 0x325615f87490e82 0x1ffc03e83f90d8d)) (q (w 0x34c64a851d0a42 0x2fec08d816101b2 0x1fec40287ef0fe6 0x121c15f8a0f1172) (w 0x229c2678b048d8f 0x24c431e86110c26 0x1e8428e898d0e82 0x1b1c3fc89f709d2))))) (q (q (q (q (w 0x2632363c487057e 0x1fce153811b04e2 0xafc06d88550bae 0x175e40788ab090e) (w 0x1b1c2eb86c510f9 0x1b844708a248baf 0xafc22f887b173a 0xf4c0268a2e8d8f)) (q (w 0x5840a180d901a6 0x3574142898d0236 0x1ab44ce851f0d8e 0x121423f86af136a) (w 0x283c37d86fd0e06 0x203457384e90656 0x23f442088a91226 0xafc08085d7118e))) (q (q (w 0x58c00181891342 0x1ef403b88d08007 0x2de2363c003009b 0x1bec35789b50fe6) (w 0x21c44ec80db15ce 0x1b8647a889f1006 0x1fce47a8bfd1319 0xadc07181351359)) (q (w 0x238647a8bfd143e 0x1fcc47082e51061 0xc36381890dc2 0x1aac396400382c6) (w 0x49e0528425024e 0x1aae1ac835d08d1 0x12a363c2130095 0x8fc0de822b0476)))) (q (q (q (w 0x6a405186ce8dc3 0x1fce3b1804a8d9f 0x16d2363cc770d8d 0x147c11185d507a2) (w 0x1b1c18c45b58cd6 0x23862c185ec8bab 0x1b1c63b8a690095 0xc522eac5d50f2a)) (q (w 0x11f45fa49a18d8e 0x4c40c485d4944b 0x36c4e78b788bab 0x18042c18c72939f) (w 0x1e52534c64b0c9e 0x192408182bb03f2 0x225fdc2e90c96 0x188c3974c958c3a))) (q (q (w 0x2dfa6b1c64b022a 0x1c3c52d83450582 0x199440287ef0fea 0x14741cd84e909c2) (w 0x270c37d873d08ce 0x2b4c35986af06ba 0x21da5bfc161081e 0x28f42d3824b0b76)) (q (w 0xf245bf80db0fea 0x12c534847d166a 0x9c408d879519ca 0x2cc14784d1061e) (w 0x6cc2d54b7f8016 0x1344059830f16fe 0x17540d08163026a 0xce41884b7f8006))))))) (q (q (q (q (q (q (w 0x376619587fe9b37 0xcac3318c911011 0x19ac29f85b49bf3 0x12c6fc83450b6b) (w 0x15840ff858319ce 0x121423f864f022a 0x1cf4355851d08fa 0x1e7c4e18a230df6)) (q (w 0x1ac435986b50d5e 0x3202673c0db16f2 0x339c4368df98426 0x2902673c0370012) (w 0x201c5428e158702 0x84c29b86b30096 0x13a43fa87ff16f2 0x188c062853319ce))) (q (q (w 0x183c30581b30c22 0x339e2c18086900f 0xfec4848e1d84ce 0x36c00586eb1932) (w 0x21e43a588d909d2 0x4cc40386511016 0x46c6cd805d099e 0x684001816316fe)) (q (w 0x10408a48078baa 0x11f44ff864e96ff 0x358a64cc51d19de 0x155c2af8641005e) (w 0x11d44ff4d638c02 0x358c325864908fa 0x8f402581c1120e 0x9c418782ab037a)))) (q (q (q (w 0x7a223ac0370236 0xfe41fa847f0702 0x1bac28e8cef1932 0x7a647f88cb0c62) (w 0xbec242870f0dcd 0x27fa64cc8ff1196 0x103c23383fb0702 0x211a4ffc64f1932)) (q (w 0xdec6aa855d03aa 0x27fc23e864108ce 0x14cc0f484e309ce 0x17bc23a860f0c16) (w 0x270c34a80db101e 0x1abc39e86b3150a 0x7a646e811b16f2 0xa3c46e8df91b35))) (q (q (w 0x133c09989ab03d2 0x58c403887d026a 0x7a62ea81a10006 0x273c1388d7f0c1d) (w 0x34c03e8e4488eb 0x26740b081430a3e 0x1bf438186af0d5a 0x64242847f0df6)) (q (w 0x13a41958a0f15ce 0x21a43fa881710da 0x11d437ec873102a 0x46c09a84cf0266) (w 0x1bec5738be488eb 0x4cc37e8b790d5e 0x211c08d8475026a 0x58c0f482bf05e2))))) (q (q (q (q (w 0xde20f4c5d50006 0x1b845b544758792 0x11f428e89e90e92 0x201e12c8cd28dfb) (w 0x27fe18d8df90629 0x12c5b5c21319c5 0x32663ff8be5810a 0x121423f85710b69)) (q (w 0x1aac1a2851d07a6 0x270c37d873d0286 0x1acc35786ad0f3e 0x36c5bc86eb0d62) (w 0x18442da41438656 0x11f4242847f0c96 0x1cf435583450a3a 0x1abc3cf89c30df6))) (q (q (w 0x2ec21e9c6b10d66 0x136c1b187950b0e 0x192c32786230c06 0x326419586fd131a) (w 0x15c606d898d04e2 0x15c43288be511b1 0x15c42748c988ae3 0xc2ea81e902c6)) (q (w 0x2e6c1098ce48b6b 0xa2440b80850096 0x21e44c686039a5e 0x7a42da886d0ca2) (w 0x26322dac5d50342 0xc2da82f10f2a 0x23722dac1e90baa 0xfe457846ad97ca)))) (q (q (q (w 0x1ab21bec37d090a 0x7a62ea81e90b6a 0x1d3a2dac2851319 0x1d2a37ec80b1b2a) (w 0xba450f8285192a 0x58427483d299cb 0xcac67282b7018e 0x58c08d81350dfa)) (q (w 0x1bf632882e9143e 0x1bf42da8ce91319 0x16d61748a1f0ca2 0xadc07181351355) (w 0x1bf62da82e9143e 0x16ac4d5883f0a71 0xa14187813509a2 0x16d41748a1f0dfa))) (q (q (w 0x26ac30e87948dfb 0x16d437e898d1a5e 0x17540f482e9143e 0x1c543d941e98006) (w 0x12a2eac1890b6b 0x297423346fd9926 0xafc65a86011386 0x273c59385ab0d66)) (q (w 0x46c18784d102c2 0x9c444d80db08be 0x29765f2889a8e2b 0x290402547158e2a) (w 0x2a1410988a3196a 0x1acc6cd85330a6e 0x46c26781610c1e 0x229c38a898d1136)))))) (q (q (q (q (q (w 0x219c2ea80db0ca2 0x22ac001816308be 0x7e465144cf83d2 0xadc15a81030c9e) (w 0x22ac00187a105d2 0x134001c1e9099e 0x133e1098bc283d3 0x338c09a8e0312fd)) (q (w 0x84c32888f1116e 0x84c6cd85d591ea 0x62446880850096 0xc52001c00303d2) (w 0x326c11d41e98696 0x36c15581bd0697 0x121c3e3471584e2 0x1eb63d6851d0f43))) (q (q (w 0x2f964068d4f0ee9 0x13a44898d4d0ee9 0x1ffa3d6c7ad17ca 0x1f225f2c7a700ee) (w 0x2f94274807380e6 0x33961328ce697cb 0x29d43dc83fb0f85 0x339e2c1879494eb)) (q (w 0x147453a847d12ce 0x1c545df4ce98a3e 0x1e5238ac7490de2 0x1484109847d14d2) (w 0x33a42748d4f1016 0x194463b804b0e2a 0x238238ac07305de 0x160c69b48e184ca)))) (q (q (q (w 0x29d423e825f12ce 0x1dca4b3c51f0a3a 0x25a45df8b790d8e 0x31dc02589670e92) (w 0x62c0b1871517ca 0x121c56b4715832a 0x46c0f4804a8ee7 0x58c5bc8c770d8e)) (q (w 0x1eb43a48969177e 0x6540c5871502c6 0x236403b87c483d3 0x1c5614286510d8f) (w 0x1ce0f4819500e6 0x19443a549678006 0x1ada56bc9ab14d3 0x259c15b82b50206))) (q (q (w 0x259e00181e905c2 0x12c50d8c9b1941 0x1c5638a87c900ea 0xc6450d82111ab1) (w 0x58463b811b0096 0xad43d6874912d2 0x38c5f2c2b7018e 0x58c4b38715056e)) (q (w 0xb8450f81950316 0x654026800303d2 0x15fc2ae40038006 0x259e03b88d88e2b) (w 0x6840a581471341 0x1ba415349a18006 0x121c1648b1e8dd3 0x22ac43e891301b6))))) (q (q (q (q (w 0x161c22b8474963f 0x24327864b0e22 0x2d3423e848508fe 0x22bc08f8b8319c6) (w 0x204456882711a6 0xcac1e98b79010a 0x36c26284df1932 0x11d604288d887a7)) (q (w 0x13145b5804b07a6 0xf4e2628a5d0ca2 0xf4c43c860310d9 0x62426281630ca2) (w 0x131435680031342 0x180e00189a10312 0xbec0df86930095 0x21446b641bf93ee))) (q (q (w 0x2c7c0df8b9d0096 0x58c4d081890c06 0x6fe138800309be 0x180e0a581470625) (w 0x180e30184c51319 0x1e520dfc003037e 0xc30181bf05e2 0x1ab603a87a08d27)) (q (w 0x8ec4ce804b0a3a 0x1e8606d82a70dde 0x1c146558b11068d 0x147463b87490096) (w 0x1e8443387af13aa 0x137c0b1845f0312 0x32b413882bf0006 0x6fc34982f503f6)))) (q (q (q (w 0x214428804a8f43 0x1e840d085d711b6 0x6fc080816305ea 0x6fe00186030d26) (w 0x2fec17ac4571b49 0x1012349c003037e 0x7ac00b8769090e 0x101430d41eb92de)) (q (w 0x1ab40c481bf02c6 0x52c0c481eb0096 0x1fc40b18003037e 0x7ae0df82830d26) (w 0x6840df8163173d 0x244a202c69303d6 0x101408085d71aba 0x7ac0df828502c6))) (q (q (w 0x40600186030d26 0x1adc5f2407380e6 0xadc15a810301c6 0x7a41708a1f00e6) (w 0x58c080818b032a 0x1ef41098a2680e7 0x52c0c48147062a 0x215a080c00300e6)) (q (w 0x68446885d5010a 0xc301810100e6 0xc0ca804c8007 0x33c52d400380e6) (w 0xed425d4073858e 0x406325864908a2 0x160c2c3895306f1 0x52e13385ec828f)))))))) (q (q (q (q (q (q (q (w 0x1f4a0dfc08511ad 0x1f5a0f4ca391556 0x1fb20f5ca391502 0x29434444058ca2) (w 0x175e32887e88bab 0x6da301c65108e9 0x2143ee42d785ae 0x1a4e12c8daa8c37)) (q (w 0x1ab60e58b630475 0x372235bc651108d 0x1b23d0c1bb001e 0x3405f81590b7a) (w 0x1b6106867b051e 0xa3c39780af0229 0xbc456689df0c4e 0x452428c7950082))) (q (q (w 0x176a42bc04105e2 0x299428e46978d2e 0x1c0c498899d0c7a 0xc9c0db49538dfe) (w 0x25d41a282d905a6 0x99c3ca49a18496 0x289e2dc890a93ef 0x19fc38286e1068d)) (q (w 0x1b1636282b694bb 0xcc4098806d0625 0x832036c1a109fa 0x1c144e983450636) (w 0x176c3b68777115e 0x277c2b0847d096e 0x92c31085ad0c92 0x2a0604288ae94cb)))) (q (q (q (w 0x6242de8851166a 0x2aae33f80030096 0x214430383671669 0x18842ee84c109f2) (w 0x274c1e084da9623 0x2dc42884b7166a 0x2c4414780150266 0xc03681891556)) (q (w 0x383c32448518cfe 0x177c64883fb0ac2 0x92c1a287011446 0x178c0ff80909557) (w 0x2c4617880410c9e 0x205c3a383811645 0x2c1b088af0aaa 0x2c4423e8b350c82))) (q (q (w 0x4cc6bb86790f42 0x279c2cb811b098a 0x16f433f83110626 0x19bc55581be93cf) (w 0x16b42dc89e70636 0x12c036818902c6 0x2aae428867f0006 0x2c4633d84c50625)) (q (w 0x2c7e3108e4b0bb9 0x19fc2c182670bd1 0x2dae0428dd2969b 0x1c2a5c1c1bf169a) (w 0x1f442bf855d08fa 0x8bc0de81c111aa 0x2de408d83190412 0x19fc4368dd301b6))))) (q (q (q (q (w 0x1abc49f89c9010a 0x1c2e12583450df6 0x19fc6bf87a10b49 0xc6c3858b82973f) (w 0x58c4288aab1622 0x19fc001804b00da 0x12c6fe804b1926 0x1c2e7268b4c80db)) (q (w 0x21463e382c90f5d 0x14ec555c59909b5 0x4c433c83130cf6 0x33d429dc4fd0662) (w 0x17ec3088aa69623 0x1e3c63e863d083a 0xa9c52e82710e6e 0xb2424388550552))) (q (q (w 0x21b446d87ff01b6 0x58c52ec08510ab 0x12c6498b110096 0x19fc001806d1bfa) (w 0x1e8c555406d8096 0x4c433c820d0cf6 0x2a9e67a84fd0662 0x16f41bc85871ba5)) (q (w 0x22bc327864b0c4e 0x6b409a84da969b 0x10dc1ee879503a2 0x2cd415b82bb13a6) (w 0x2d3408184b7095e 0x287c22f816314ca 0x235a081c8af05d2 0x12c0818b4d8b72)))) (q (q (q (w 0x2e0e3d184da8207 0x40e02580850205 0x85c5f2c3c70b4d 0x19fc6e9861d1052) (w 0x2f925fdc2e9143e 0x6b415a4c918cfe 0x32ae004800f1933 0x12c081808517f5)) (q (w 0x1b46fe804b1926 0x40e33f80030096 0x6e25fdc7950625 0x1e546cc862b06e2) (w 0x32b615b82bb050a 0x38c671c0851051 0x131409a8679195a 0x85c4144cad943e))) (q (q (w 0x187469bc08519d3 0x12c656831517f6 0x2dc46714bfb943e 0xc62656c1350616) (w 0xa146ca8d379a6e 0x14e45834d59943e 0x11926aec67f1b5e 0x235c20e824b1796)) (q (w 0x324433985b918be 0x18744148d5d018e 0x287c46d8dd3090e 0xc240428bcb8636) (w 0x32460b1867f0006 0x35646488b711a6d 0xc0258bfb195a 0x12c6498a1f0cfe)))))) (q (q (q (q (q (w 0x12c6fe806d0206 0x2c82001c06d0fe2 0x324a036ccef157e 0x204467741038496) (w 0x267c4ba47f187f6 0x144c166481199de 0x1e543d08318933f 0x12c001899e9923)) (q (w 0x139c27187108007 0x1b163ca86c4933f 0x32b629985611c41 0x237269bc0851109) (w 0x35760428d598ca6 0x32b446a4d639a6e 0x1b4c53082bf0c92 0x1bec46c83430c42))) (q (q (w 0x1acc3578655150a 0x2143ff832115f6 0x358c69b8b4701b6 0x32340c4804b02c6) (w 0x3122656c003008e 0x37f2624c4870592 0x32340c4804714ba 0xc0258163195a)) (q (w 0x12a52ec04b1926 0x12a656c0031a6e 0x16fc5c74d5d9aba 0x9b425b8b3511ae) (w 0x288c32a88d913be 0x1ffc19083450e02 0x9b604282e9115e 0x277c2dc84b7171d)))) (q (q (q (w 0x22bc46b865511b2 0x624136824b010a 0x12c0b18d5d191a 0x38146568a5d05d2) (w 0x9ae0ff826a84db 0x1cb44cf839b184d 0xc846414a5d8d22 0x34c32a8a5c9907)) (q (w 0x2bd457d894909c6 0x209c46987ff090e 0x21403d88db115a 0x1abc4e4899d0102) (w 0x320c1a286fb0e06 0x23642dc878a94bb 0x235c329865511ba 0x8fc33f8085115e))) (q (q (w 0x320e4c088d68f17 0x14f62a0853d0c71 0x62452e824b0f15 0x12c0b18d37191a) (w 0x37f41368003008e 0x104c37a40038096 0xc37e426d8b72 0x15dc32740038a26)) (q (w 0x1bd63d083108a83 0x1e2e1b383610aa9 0x25d44dcc9b90a99 0x175463e4cad82ee) (w 0x1cf44b489c916f2 0x2e7a2eac51d0e92 0x1ac0474d5d8b72 0x8bc51583449b37))))) (q (q (q (q (w 0x1a5436c86fb0556 0x28ae35986b50d5e 0xc9c1a28a990df5 0x46c08e886f036e) (w 0xb041628a2b16f2 0x92c06d8177195a 0x5dc4dc8346823b 0x1dc633287709457)) (q (w 0x25404683e5028d 0x193c32581ff0c46 0x2f3c63e41478cfe 0x136c047841d07e6) (w 0x2cd427b83c100d6 0x1040a3847d096e 0xafc32888d91ba6 0x2a6646e88af0262))) (q (q (w 0x103411f8e2711ad 0x23c046834307e6 0x2cd42ea806b0cca 0x374c020814708fa) (w 0x2a6432888d91c1e 0xbec0bb808100f6 0x22bc09c8827115a 0x2a9a0a3c8cf11ba)) (q (w 0x51c19884fd00a6 0xf4c4c640538262 0xb040a1811b0ae2 0x18c40bb867f057e) (w 0x26320a1c65109d2 0x9c43578b790236 0x50c1a18a5b0df6 0x36c0bb88dd0656)))) (q (q (q (w 0x279a0a1c7ff10da 0xc6c106867b051e 0x2de435786fb068a 0x5dc08d84c50266) (w 0x1c3d1414790da 0x274c1e0896309b6 0x12dc59a86490aba 0x235436987d10afe)) (q (w 0x235c08e81bd0382 0x22b433f8dd30e16 0x233c43688d3104e 0xf8c049411d915e) (w 0x2cd45c783eb0b7e 0x235a049c9df096e 0x51c1258dd30e16 0x1ffc4578143023a))) (q (q (w 0x21b40018c8d00a6 0x14e707804b119e 0x476457870b1ba5 0x2de415380810d4d) (w 0x2c4446e88b90cd2 0x215424382c90272 0x21b406d805311b6 0x12c46788ad104e)) (q (w 0x232029c2fb02ee 0xc643d0804103e6 0x50e03282850f0e 0x20a40a1865111b1) (w 0x23740988a1f192a 0x51e1728dd28287 0xa0c55341438286 0x50c1988b110626))))))) (q (q (q (q (w 0x4cc41441438262 0x299458f432b826a 0xf0c5c143d3850a 0x7fc4e984170c92) (w 0x1036047808d1b3e 0x2cd45968275014d 0x1041e9840d00ce 0x34bc08e88d71ba6)) (q (w 0x287c414832b115e 0x32340298143192a 0x19e001804b02ee 0x1e1c18c81f31451) (w 0x33a45e540a7850a 0x2fec6e98041014e 0x20a403388db149a 0x3254195867f143e))) (q (q (w 0x323402988cf0286 0x51c001804b02ee 0x37b2029cc8100a6 0x136a033c0090026) (w 0xdc41b1836f0a1a 0x194c44740a786ca 0x3564442411d921a 0x192a0a3c0530287)) (q (w 0x195446c43d38c4e 0x195404988d8881b 0x221463b8e0f115e 0x14c0258003028e) (w 0x25da001c04b010a 0x9ac2f340938166 0x34a20a3c67f0bd6 0x9ae32789df03f2)))) (q (q (q (w 0x376a2b8c7951955 0x16fe0058011002a 0xaea2eac1b11931 0x358c025466983ee) (w 0x1c2e4a983468d4f 0x10042018d2d10dd 0xc040bb8ad3081e 0xc84622867a90ab)) (q (w 0x2e7402548b98636 0x34c42a8b4c92a7 0x234c41388ad10de 0x22e438582d9036e) (w 0x5dc18d831f063a 0x1c2e4698827090e 0x158442ac93b11a9 0x118c31c894b06f6))) (w 0x100c275843d088a 0xf3c46988ad090e 0x9d7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5050874655852376300691940791033921),(4,1376391),(7,1376395),(9,1376403),(11,657604719695413264),(16,18943791092408439989870880025708347426),(34,7822338328240803946633),(35,117660630597718),(36,941344690761965702),(37,1425454),(38,15033565280),(39,117660227911766),(41,4543811937160111195942552710422593),(44,76473745663680668939780273),(45,13624279181),(49,36574286156377732552261664),(51,11275468816),(54,34156139369260889183739936),(56,12282298518),(57,26296534923593984359268377),(67,75264524673638461812965552),(73,828762947153240211),(80,465561775529117575319551556915063255744546),(83,1135030264487182490),(93,931043344219167655751412285492),(94,75264524615086170843922592),(107,139104395952245),(122,73450729886136926427529384),(128,75264635291046463315312792),(129,105560699969583),(142,138554572750960),(143,15089733908563463725062),(147,34457485285851971472023562),(155,102265051635847),(160,123709823795354),(161,16912957518),(163,72846488499401277683646608),(165,8892402627796626907281),(168,68010268680575252851663001),(171,238054401114138),(173,68010268631032906560807060),(194,36574175493945280184918033),(203,8302034753245873905809),(209,80273610948643),(211,1342104577746755594),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(218,5132066197919072488653884682371286),(219,14905419600110310195234),(220,873791246241448070),(221,1597608),(223,16107044911),(225,8892402627246401388689),(226,10846928735012546469894),(227,10847144907794660253702),(228,1008923970047057953),(239,71939609680754869359984774),(240,1035923583082487942),(241,1035927981128999046),(244,1116992773347090489),(245,1116998270905163831),(247,1139534415682797776),(248,931039717331005828323848421448),(262,1139547611231649980),(263,1094496770006950035),(268,102266259726474),(269,3367548648892260790728930442054176270729756678),(270,1121523314298642585),(283,1071952929990516775),(298,1013431976244936864),(309,76473745542053789099810985),(310,9335147008511662637201),(314,9335174029561080512725),(317,7302553929377092452842147573727270),(319,11289920813158069854226),(320,11289920815357093109778),(325,102266796662930),(326,133053390700723),(327,133053122240658),(328,133053390676114),(336,1103497920874348738),(353,123617129618052973334986786),(358,14362001455),(360,11806208973589042167833),(362,133055269281878),(363,1000285777286411091199117246489),(378,9298262516566905512115),(379,9150454358654328242328),(383,1013431975908974737),(402,123617277192009961460531234),(404,139100771704989),(405,102814740168782),(421,130854837149862),(437,14794739153262386675778),(446,3579060206902842753046),(447,309521583996816496009782427728),(450,9335174027360312295618),(451,133605830877331),(452,12027736550504451858438),(455,8929224051753341321418),(457,117661167575174),(458,126457260597382),(459,126458200121478),(460,7627097171416228316220263823319101),(462,72846562277375322143342768),(466,67103352950441142543122578),(469,133606300901530),(470,14905428604010761609222),(479,181424519471114),(486,13245271208861257801798),(489,1139547609419653304),(491,12618099930801560543254),(503,9335137990867450216649),(511,299615645461932311582263738393),(514,138548666589208),(516,1085491219483205826),(517,1013426478418247825),(518,16240984123),(519,3579064711049474424854),(530,1522279351851835410),(533,999917329071677587),(539,1089988771796639890),(544,1396146124410372123),(551,138554908754131),(554,119307481817234),(557,76473708765680674348269762),(565,9335174031209475530946),(570,16241279023),(576,1441253589946695712),(577,9335169526510806311126),(581,299616552525258930575983132742),(585,1612380482799722566),(589,1121515618656944322),(604,36574286124867380446691360),(615,132503701938321),(617,123616834470152191827386402),(629,4193005643979520684800050618859940236176769052),(635,121509458231453),(639,1139544312227045589),(640,68010268680575800996765841),(641,1139534415615557826),(642,75263934305757314929655965),(645,1139532215182966941),(651,1139516821147631786),(652,93696068076206599713513494),(657,133056008208589),(659,138554573168861),(666,23757471843),(668,16242229475),(669,1139547057717338269),(670,206716307021912),(672,1121528813870317752),(678,1396163716999208998),(691,869298094524833937),(695,8929061902373466005673),(696,873799495061930130),(697,616566985646785902757790892192),(698,134156727894231),(706,8929066404872709161106),(709,8781690634857973473415),(724,9335115475067665465499),(727,121510599155912),(728,1071983718196101225),(729,1139516821147566234),(730,12886081600),(731,307042076661126502511570075692),(735,16241942714),(744,9334921798840191492220),(746,7158165463545855164550),(747,133051108532248),(750,1139547611231781084),(753,130307766091985),(760,75263934305763912670789792),(763,133603213631627),(764,124825834094778407486939215),(766,72846082666534654858248352),(769,16241369135),(778,13872496542212319518776),(779,1950157048700657686),(780,8966117537701804040339),(781,10200932376),(782,100616656593031),(783,13724936101522781667380),(788,1139547061408858300),(793,138552827920470),(795,963872585577275478),(811,224308694499386),(813,9335151509363584729282),(819,139104395927753),(820,828762948092739721),(833,8781690634856899731625),(834,4464580488031405129753),(835,14499438098204019736582),(836,163425615864559321056148537350),(837,11806461178467179749408),(838,2312442300355490579888528234397714),(839,14942159955973048975366),(840,15089733908562725388294),(841,1071957328373555345),(842,3449143),(843,1445717610041507888),(844,3514655),(845,3547439),(847,14362722390),(848,3449113),(849,3514649),(850,3547417),(851,16912957614),(852,9335115471767922434203),(853,188022327369750),(854,1071957328373555350),(855,3383583),(859,16912810099),(860,1121529913046376658),(861,14499591230488700059682),(862,1094496768799236243),(863,217711624732730),(864,14362673238),(865,219910647988282),(866,100616589484182),(867,16241524850),(868,6715317470896962609180),(869,1139543211440177346),(871,282270278373146871828672757766),(872,11031603344631304355874),(873,1139547611231740086),(874,1445681871819456550),(876,3481903),(878,26599578134329822517215302),(879,5030592245946530158944270576828599),(880,15972311079),(882,3055923),(883,222109671243834),(884,1589801458478759958),(885,3579082725447983906838),(888,3547447),(890,103366643826856),(891,3416379),(892,80273610948675),(894,12886327360),(898,3547457),(899,3187043),(900,1094477525197996179),(901,42039289778446670968629430427285061679),(902,3187015),(903,14942313105852063088706),(904,15052993570294320398402),(905,3252579),(906,9187550532425552830630),(907,3187019),(909,3318091),(911,3285347),(912,9335147000266197999803),(914,9298240007917235052746),(915,3514703),(917,511805285337479959051515661745160391819330),(919,116560246309013),(920,119311240405195),(922,999914580024598730),(924,133056746307754),(925,80273610948709),(930,100949475365906288218857546),(931,1035908187906162790),(933,1089951383434608754),(934,1080944184179867760),(935,702641815480746012),(936,112736502093620529255030818),(938,133605092835482),(939,12618036865563303231567),(940,16175087821),(945,12550791334),(946,1094496770007195795),(947,1661881594719895584),(948,1116972981198831736),(950,34156139369260888915304480),(952,37783396393906147640672288),(953,10588976087196683132960),(954,12987052816778589241376),(956,29319845722928921511723030),(959,1819518576525467666),(961,1139516821147689113),(963,1094477526137757862),(964,1544791853705740358),(965,130857454854339),(968,837771247530205330),(969,8357145076113027251948350610014240),(970,1466536),(971,11806208973589243494429),(972,1139543212379734217),(973,1035943925054292115),(974,36574286156395326617550880),(975,3416445),(976,1401000),(977,1103514963975757970),(981,9335169527061703000269),(982,871585959133831136440144814112),(999,684627416971264024),(1000,1121523315305160857),(1016,34155991763780352463994912),(1017,12550717486),(1027,1071952929924194439),(1032,279803768724178326555694850080),(1033,36574286084320138514137113),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1040,4464634531228745654297),(1041,1950089428668399638),(1042,133605831188693),(1044,80273610948686),(1045,1425425),(1046,14315123807345938333762),(1048,15033761888),(1049,133605831123122),(1051,16175128798),(1053,6774572421017909044438524787998786),(1055,1040432681274515591),(1057,34155991763778151360233489),(1059,16912810108),(1061,13577348635934461657136),(1064,9150404794861318774800),(1066,1094502266088243278),(1067,75263602025642968384438417),(1068,596759038582105025218346549442),(1069,1089988771796639923),(1070,1121523865061171369),(1073,626472924403076050965243756749),(1079,1823994136123162642),(1136,9187564047073396924585),(1137,6288255135660902064955986379276310),(1162,133605160050886),(1163,130854434496561),(1164,8855301942176215605295),(1165,12322934001327489499206),(1166,121510599205058),(1167,106115490054193),(1168,3383655),(1169,1292568831210225696),(1170,176473763954710),(1171,9150621011627119288416),(1172,3088695),(1173,9150666047626010296409),(1174,1950155949793017888),(1175,102816283074587),(1176,3449209),(1177,3088705),(1178,1135044011537268920),(1179,96723400612527874823880736),(1180,3088753),(1181,133606233923782),(1182,977399330331181209),(1183,3383599),(1184,1974487),(1185,76171514204269011489194167),(1186,116010960470195),(1187,36574286124865180886564896),(1188,1585320401054597185),(1189,13872496542763753201752),(1190,2892063),(1191,1139544311153205436),(1192,2941281),(1193,16644423800),(1194,129755929600175),(1195,8855473062466563088465),(1196,2535581007851665260734022372622370),(1197,3481959),(1198,100617260703894),(1199,15973843139),(1200,9150679567226287751366),(1201,119311374540934),(1202,34156139369251542462447686),(1203,16241278993),(1204,3547423),(1205,307042076661049923723839471650),(1206,11142297321521979711530),(1207,828762948495417479),(1208,103366643630219),(1209,139103389196475),(1210,11806425149669892284448),(1212,8191322754810400415879),(1213,8855198355534348337206),(1214,123158188392481),(1215,8965991420966902775942),(1216,139104395854000),(1217,999917328803635350),(1218,122060556353741),(1219,2629947),(1220,139104396050640),(1221,1013430875457847450),(1223,9187564043226314105007),(1224,1139547611231568050),(1225,1139543212849643722),(1226,1139543761531543739),(1227,1121530463808848073),(1228,1139513522008596634),(1229,963850593868234838),(1230,3514721),(1231,123314123386407213708361757),(1232,67132504457827065467285634022837059613),(1233,3481935),(1234,1085473625417785504),(1235,8892344075504718160017),(1236,1121502422705299632),(1237,1134987379708313724),(1238,1008886590141939808),(1239,846779546028163211),(1240,107214867234971),(1241,14899970243),(1242,3383607),(1243,36574286084320138514333728),(1244,1445703312900284454),(1245,19647073926779507122053142),(1246,2810167),(1247,1292563883072208918),(1248,76472860102856146064785568),(1249,3449175),(1250,2810143),(1251,3247018808625516986390),(1252,3383639),(1253,1139543210836107409),(1254,1076485120411271378),(1255,3209985700644520198170),(1256,626472622208456089758181097625),(1257,139103053611202),(1258,9150593984536427307062),(1259,2892119),(1260,9150593972441799458873),(1261,869297544836096124),(1262,1013431975707648145),(1263,1139547611231617208),(1264,15973753047),(1265,103366643761291),(1266,1139516821147631770),(1268,29319845722916825407553568),(1269,999917878961684627),(1270,67102135172563114608607318),(1271,1071959527463968934),(1272,122060220686486),(1273,106115288473654),(1274,1139547611231699122),(1275,132503165083793),(1276,1071983717189550255),(1277,3383631),(1278,29319698112943136233275424),(1279,102814672609341),(1280,1139547611231748312),(1281,9335137999662871871633),(1282,2941271),(1283,851278747542053002),(1284,1044962119425318983),(1285,127005875364010),(1286,8486340029205837258813),(1287,37782510927659966457446429),(1288,130857387450534),(1289,1004405532986228875),(1290,783706608773414958),(1291,1071959527463968907),(1292,74962293218737005958398120),(1293,1071962826468614313),(1294,1035930179346415643),(1295,842274297670213779),(1296,1085498366644265136),(1297,3481969),(1298,1855602349998571552),(1299,1139547061072363632),(1301,29319661151888348744646694),(1302,65289669010057027776749704),(1303,2028448957264014187361744988487686),(1304,2028404384168011861222355525255174),(1305,1693488165703065656),(1306,13872496542762679066649),(1307,977373487780929670),(1308,1116976274834137143),(1309,71939646596776408078729384),(1310,4612122915974116933661),(1311,13872496542762075086873),(1312,13208332681418425950255),(1313,1400676665629884454),(1314,130857051578507),(1315,13872496541113814548536),(1316,16912449583),(1317,1121530462734917785),(1319,8929061901822569136274),(1320,139104597450972),(1321,9335052415876587913410),(1322,999917328333758611),(1323,136355885498585),(1324,8966189603542111928454),(1325,19647258430258388293386262),(1326,5030423848317532455674684388007968),(1327,139102985822317),(1328,1139547611231699126),(1329,123154966773807),(1331,999920077649698963),(1332,1089951383434608765),(1333,139096073543773),(1334,136355885326525),(1335,7121204408759574691976),(1336,7674633757516427788424),(1337,7464719092241632526356994136080416),(1338,131951059804241),(1339,14899765402),(1340,1396163716999209010),(1341,1135040155125456974),(1342,1139544860908855483),(1343,1080969476101775534),(1344,1597487),(1345,8855450587357031080093),(1346,3449191),(1347,1013431426757615810),(1348,999917328870465671),(1349,8191349782456284315798),(1350,1103501219409232066),(1351,56831271429370115310145690368423247906),(1352,1013429227600052418),(1353,1121520016837673154),(1354,123709890822338),(1355,13872496542762007986201),(1357,9187577558973267247304),(1358,122059885076619),(1359,1035929630799093894),(1360,69519986937908557633470598),(1361,8486326530506415587462),(1362,18438295717155610491568150),(1364,16616688732438838669006218255830958086),(1365,1067474072060125338),(1366,1094477526070509718),(1367,1013431976446238880),(1368,74961702850856956909060248),(1369,1094477526070542490),(1370,1013431976714641568),(1371,139104060383445),(1372,1121530462131003561),(1373,1445722007819452472),(1374,12987016787981636993041),(1375,3023201),(1376,1094496769738989718),(1377,139103120760986),(1378,299615645461891771489036132384),(1379,1094498969164882074),(1380,12986944727638752886809),(1381,139104597319868),(1382,136905573990569),(1383,999917328870744214),(1384,995408229403074696),(1385,3247018815222586753046),(1386,1121513967376064598),(1387,1135040156803350662),(1388,9335119975917305544858),(1389,122059885224090),(1390,851278746333962378),(1391,1288077324331466777),(1392,1094498968359362743),(1393,8302034753246612430993),(1394,134156727935186),(1395,11806479192865420607517),(1396,4888650045273050160963861810184224),(1397,12507189738243388162054),(1398,842273746773524627),(1399,8892402629997260972201),(1400,29319698144468883111936022),(1401,1089974476467519658),(1402,29319845722916825340444701),(1403,1013429226861772953),(1404,62480206769723252257225476491819876377),(1405,1288061931168702486),(1406,1139540462862344349),(1407,702645114417455128),(1408,139104194674893),(1409,102816284008602),(1410,1099011913835569335),(1411,130857051701387),(1412,1139547611097211064),(1413,1094477526070411403),(1414,1544765462205054998),(1415,8781668103664690380955),(1416,139104865443997),(1417,2066283061724913549334),(1418,36573843362462369485094944),(1419,8966189604093008986312),(1420,869296445190422574),(1421,1589818499365290009),(1422,13873054991865252077593),(1424,13577312604388730871887),(1425,3247018808627060539418),(1426,9298276039463033012434),(1427,1094505566838538410),(1428,12987052816778052313120),(1429,71939646596776410427867330),(1430,1121523315305275561),(1431,1121523865061040297),(1432,869297544769020057),(1433,1035925232752582790),(1434,1121515617918664857),(1435,1139547611097399465),(1436,102266796220470),(1437,436896997308579865),(1438,1139516820946133145),(1439,1974494),(1440,13208413754460270772294),(1441,15906660574),(1442,1121502421899804825),(1443,12214255663),(1444,1949921),(1445,3514711),(1447,4464548965583463874585),(1448,139104530301141),(1449,8302034751047790174353),(1450,96718234826095207838384153),(1451,194065949999126),(1452,15906619595),(1453,1085484072456175761),(1454,76473598085223930349969590),(1455,100067235717174),(1456,999917878962176135),(1457,824256049930616982),(1458,15089733922307694616582),(1459,1071981519508463782),(1460,12483625075),(1461,1376303),(1462,69521425955105635693035714),(1463,1121523865061089449),(1464,101167352135815),(1465,8486331036855090659496),(1466,1013431425616593053),(1467,936828446482432033),(1468,1288077325875019802),(1469,1892574),(1470,70424098443158198967468102),(1471,65288783422201560281809041),(1472,9187550532427432263849),(1474,119989577382464785461379138),(1475,71939646596776410226426050),(1476,1892567),(1477,15101214925),(1478,119311374540951),(1479,9335174031210750476482),(1480,100065222451254),(1481,9187577558973266985127),(1482,29319845722928921377816598),(1483,9335052415876789240002),(1484,11806479192865622130720),(1485,12215189558),(1486,16643981359),(1487,15839518888),(1488,103366643761309),(1489,8818566106408933826770),(1490,9150670557827942711496),(1491,999914579554689163),(1492,1445708812606111776),(1493,436896997980028953),(1494,133605831155925),(1495,1288059731944095769),(1496,116561857282242),(1497,1139540462862344379),(1498,5132056291677862923232846442594336),(1499,130307027779789),(1500,1139540462862295197),(1501,3247018815222586753049),(1502,8523395679382683443335),(1503,12214992950),(1504,1094478076094898330),(1505,132502896590993),(1506,103366643802266),(1507,1139532765811146906),(1508,133606166700245),(1510,849303339624973870246088081440),(1511,1544788004408262721),(1512,122060556288147),(1513,1085498363825406097),(1514,8781695141208057569449),(1515,1585388571379564576),(1516,123709823844512),(1517,106114214731921),(1518,1094478076094660755),(1519,157240564908054),(1520,86446387447722085613568025),(1521,15532703509397612847192),(1522,130857722790027),(1523,819717261098623030),(1524,9298253519815964197066),(1525,8966158070648139251906),(1526,73450582312183234219262006),(1527,827042477460455760500823244872),(1528,1040428282691272873),(1529,103366643761299),(1530,1855536378965327904),(1531,1067477921022230682),(1532,1008923974476701785),(1534,1008906933858443360),(1535,9335169527061367455961),(1536,11806461196059701379097),(1537,9187564047074940698790),(1538,8892402627248079315142),(1539,1085473625686147217),(1540,500916249596007452038377671161135122415682),(1541,1085498367919333575),(1542,1085498367919333552),(1543,8892402627796627103889),(1544,5111783788315420822729688700616904),(1545,4827785482278861670450123736801302),(1546,1008921229120831632),(1547,133606502359242),(1548,999918428382363802),(1549,2028448958170856153064497570004998),(1550,6899906535768877908119),(1551,1504253408134668358),(1552,873796744135131270),(1553,7261830577983853547571568783458310),(1554,8296332496021207130562548075782162),(1555,103375628089503363965288518),(1556,8966135548799832473746),(1557,8486502191235264069766),(1558,8486502191231237513350),(1559,133605831139506),(1560,1949911),(1561,8966135551548611543186),(1562,1085473625417711761),(1563,1085473625417687185),(1564,12323911273100780077126),(1565,7674768884197953249416),(1566,1040432681274695830),(1567,8781523973630522900614),(1568,8781668103664690380938),(1569,8154397742012795330696),(1571,1445708812874612768),(1572,299610809352780439751368302624),(1573,7674638254519522304135),(1574,8523364152535621886146),(1575,1094492920508293259),(1576,8966117537701804040345),(1577,599232499111764944048062873734),(1578,1049460773398061206),(1579,8892348568106947690634),(1580,122060555894923),(1581,122060556165259),(1582,7674638245172532068368),(1583,120960373448843),(1584,134706416558269),(1585,1017935575335125146),(1586,6774522901905032740218755923238930),(1587,599230082293228958457462407307),(1588,113643491678320666228744217),(1589,1089992620221554834),(1590,8486511180284925698087),(1591,76473524208156399027896474),(1592,1360178899908419626),(1593,1135039063466459306),(1594,12483428410),(1595,1179695),(1596,936845488912662575),(1597,13577312602188029632529),(1598,1540279456911474743),(1599,139104396050608),(1600,1425487),(1601,1139525066746101838),(1602,102265051004955),(1603,1080966175620202523),(1604,138553499009120),(1605,12987070831177165439005),(1606,1425552),(1607,864753256096997423),(1608,12550733978),(1609,12885426223),(1610,12282175623),(1611,8929021365024385925136),(1613,130854837166255),(1614,7158205993745558921362),(1615,12483625018),(1616,130853696299176),(1617,12886278208),(1618,127005338452134),(1619,1135043461848514738),(1620,12550799535),(1623,999910180568653971),(1624,8781690634858845749382),(1625,1094505566838505638),(1626,8486466149785069477952),(1627,1094505566905884838),(1628,1071958427885191337),(1629,65289410570967669760229511),(1630,130854300278953),(1631,36574175471427282584936465),(1632,11812593803),(1633,1035929631335964806),(1634,73450730043779953600913542),(1635,12986944725439192760337),(1636,127558852591782),(1637,819734302320672815),(1638,1139547611231781052),(1639,819711762869313590),(1640,6493974575657780330632),(1641,1071953480082858119),(1642,1071983716652630151),(1643,7674638261117061898385),(1644,1071980969685639343),(1645,102816082485383),(1646,1071959528067948713),(1647,1121502421899878560),(1648,1071983716719779975),(1649,80273610948655),(1650,75264524673617571024928937),(1651,136905372803251),(1653,1139540461520175292),(1654,122060555919499),(1655,12987016787981905813536),(1656,13577348635934797389872),(1657,111225640025577860217970735),(1658,139100771664029),(1659,1139516821147680944),(1660,1099011912292032595),(1661,914332989407846546),(1662,9335174003719671251113),(1663,72846082666534655126831298),(1664,1139544859566686396),(1665,139104597450940),(1666,76473745654671270393479362),(1667,999920077649698973),(1668,133606166700233),(1669,1121529913381609641),(1670,8781487945384937701514),(1671,794833976715789493584905240608),(1672,9150422813659485626426),(1673,9150548930945954291766),(1674,1121523865061171383),(1675,9187478466036227449016),(1676,1117015863091470423),(1677,1135030261869674529),(1678,64684283546847403920375894),(1679,131955691233424),(1680,1117015867252736089),(1681,963853889651286094),(1682,70428415494743934782554306),(1683,8929233021562488823895),(1684,1089973376754573478),(1685,1818799),(1688,72846082666524208289546393),(1689,9335151503314928599234),(1690,130857521504425),(1691,12482723887),(1692,8560298174177856389209),(1693,122056126210131),(1694,139102986543292),(1695,1080963972637270070),(1696,869294795520090166),(1697,1013416579524960410),(1698,68010268676079900903882912),(1699,12987016787981637378080),(1700,1008925627905581208),(1701,108207642298418145547575394),(1702,1134986279256858705),(1703,702640713217220636),(1704,130853696299047),(1705,108207642298418145547575366),(1706,1135033558256771143),(1707,74962293209700666021634215),(1708,16912072763),(1709,74962256325246109491724454),(1710,139104395976872),(1711,9298276032309361516649),(1712,7158178965549248299142),(1713,16912957487),(1714,1071986468854382766),(1715,1008885488952279121),(1716,9150675058121249792105),(1717,1071963375687499910),(1718,16644374648),(1719,9039904513996642492566),(1720,819740354534367366),(1721,1860019085119848470),(1722,123709823729818),(1723,130302598029450),(1724,846779546229465235),(1725,9298276039463032807607),(1726,73450729886136926427553966),(1727,1859752),(1728,873790697894920326),(1729,869298094524981417),(1730,1121502422705234089),(1731,13872496542763753201720),(1732,1094496769738989703),(1733,999920077112828061),(1734,1089995916675768490),(1735,102815747080346),(1736,106114886017169),(1737,1094478076094898346),(1738,1094477526137757831),(1739,101167352053910),(1740,101167352045703),(1741,7674768860558251925640),(1742,1139547609755197624),(1743,136903225057464),(1744,75263934283242612441890950),(1745,9187491977930661314694),(1746,9298262511619103187123),(1747,124258371362986),(1748,12550791207),(1749,1071957328440713385),(1750,1040432681274720431),(1751,127005942538390),(1752,7121285486749288890539),(1753,71939609680763665520074886),(1754,1022438075786420378),(1755,13208413754460270772262),(1756,1013416031379914905),(1757,11437499272096421175318),(1758,1071981518300504234),(1759,136904432885943),(1760,122608969900166),(1761,133605092581515),(1762,11275534360),(1763,824254950418882710),(1765,824256599820517514),(1766,1135043461848121512),(1767,9298253493974353764530),(1768,92368775757902),(1769,1376334),(1770,1035927975088218151),(1771,1139547611231748280),(1772,702630266581557309),(1773,1089973374204067974),(1774,139104396001450),(1775,139104932995265),(1776,1139544861982597307),(1777,132502963740840),(1778,133056343523430),(1779,117659959230487),(1780,963872585039691799),(1781,123154966257689),(1783,16241721458),(1784,9150620988537844391975),(1785,133605092442262),(1786,133605092892873),(1787,1288061932712206361),(1788,12550758479),(1789,130854434496681),(1790,15033172015),(1791,11806425149670160719904),(1792,1441187618913443865),(1794,15033811040),(1795,138554707279968),(1796,1035911484024561697),(1797,869298093920878737),(1798,138555110088899),(1799,136901614051406),(1800,279794095952431733781381193750),(1801,9150688561780017922200),(1802,108202661326189092844003375),(1803,117659422294102),(1804,134156727500947),(1805,1121530462734844057),(1806,75264524673617570420826257),(1807,74962256325246109491781798),(1809,127006143865007),(1814,130853629149233),(1815,132507124736170),(1816,68010268581477917295583377),(1817,999916770792316961),(1818,1396207697397170198),(1820,7896075754493575372886),(1821,16175055023),(1822,1071983716719780009),(1824,76473450493247043673759920),(1825,1139543212379472041),(1827,133055268962363),(1828,133055269781590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e45cf8267028d 0xfcc27588d71906 0x2724498899d1292 0x1bec37f870311b2) (w 0x1c2c1a289e90caa 0x4e432984871ab2 0x2140bb804b14ba 0x9b464141478096)) (q (w 0x194c46e865511b2 0x8fc45788d70f72 0x51c04282490496 0x11c0018d3712a6) (w 0xe289804b00a6 0x3812029c67f1405 0x19404740038006 0x19fc29b8db2828f))) (q (q (w 0x9b66d2864a8493 0x19fc10181f50aad 0x155e020810e89d7 0x282385ccef10ed) (w 0x18fa050c9fb1392 0x152a45cc2c9090e 0x60c50749778702 0x1b26364880c931b)) (q (w 0x279e43682c911b5 0x1d3a501c0c10231 0x283e00780090026 0x1d32514c67f1c39) (w 0x293600780090026 0x2724050843d08c5 0x158c01085e10ed6 0x861c0848707f6)))) (q (q (q (w 0x182252ec67f1ac9 0x315a4a2c607128a 0x29961b3801106c6 0x1a42334c669022d) (w 0x1fe29a875300fe 0x1bf254cc58706f1 0x107426d40038006 0x107e20f8a2e954f)) (q (w 0x1fe258fc4d10631 0x195443f4b4d82d6 0x2f2e329887e9707 0x35fa5fdc26318ed) (w 0x5d43d34c4584ca 0x194c4894c8382d6 0x1e546e64c999126 0x6ec00985709957))) (q (q (w 0x30d60ca8c348ae3 0x2bea656c0790095 0x194c4234ce982d6 0x194c4884d2d993e) (w 0x19444484d2f8caa 0x1f22697cd2f112a 0x62c1a94da580ee 0x2dac0254db3865a)) (q (w 0x37245ed8c769b93 0x200a001c0030096 0x37c0d64dc982ce 0x2dc615b82b516e2) (w 0x37361b183c70371 0x19e26f6c0f10229 0x5c43eb4e038202 0x5c46e24e1d82ee))))) (q (q (q (q (w 0x15fc6eb8d289c43 0x98c2b84e2583a6 0x26a41a88e27833a 0x8a611485da9353) (w 0x38a60b8816b0f95 0x21525ebc73d17ad 0x138c39585610ac6 0x24c439e88d91592)) (q (w 0x100c200865506f6 0x103c59d86b30d5e 0x1ffc46d8c8519d2 0x21444288d3115a) (w 0x32cc4804855819a 0xdec1c0890912f6 0x223c6438b3b0caa 0xa8c33f885511ae))) (q (q (w 0x89c0018d210c36 0x26024bdc2cd0a2a 0x18945284e2b84ca 0x29744e983790a72) (w 0x104c72185b914ca 0xd540ce80531c56 0xc32c897b04ca 0x2dac1978515044e)) (q (w 0xd44713834e80a7 0x1454113800300a6 0x151c2d6822880a7 0x158429983070bba) (w 0x1884303827109be 0x23644c8851d1bae 0x1bdc5428a230e7a 0x1ad43578655083a)))) (q (q (q (w 0x2bec5dd86b10d66 0x235c3ff8c8511aa 0xc30d80cd110a 0x2402114c515044e) (w 0x214114497b8702 0x9ac712847d059a 0x2c2418d832f0ae2 0xc02989a900a6)) (q (w 0x235a029c515044e 0x1e5437a422990aa 0x1bd616f8b6a84d7 0x125c46d405380a6) (w 0x26a604288558fba 0xc714851300a5 0x224a029c515044e 0x63c63b4a5d892e))) (q (q (w 0x14c19986f506a2 0x1e8428b40539926 0x158c45145178f2a 0x1fb424b89129613) (w 0x297652e87d49c4f 0x3482715c513119d 0x2b7a71bc5150a26 0x237271fc7dd190a)) (q (w 0x214722c7ff09d2 0x2022726c51d1c97 0x348a727c90d09d2 0x2fec1a74e51810a) (w 0x23aa5fdcb6b05be 0x38aa729c7ed0912 0x58404287dd019a 0x348c722851c9cab)))))) (q (q (q (q (q (w 0x39663288dee9caf 0x337a470c67f11c1 0xd5272dc263031e 0x397e1318e5d831e) (w 0x39865b582df18ee 0xfec1f988e11c9d 0x238672b851d0a42 0x19ac11785d30a8d)) (q (w 0x235430882090a66 0x74c5c983190c1e 0x1e1c142841d037a 0x235c46c80cd08ca) (w 0x194404287dd119e 0x29c6728e4b1492 0x24843cf8e550236 0x1cfc34d89691392))) (q (q (w 0x19fc47087490e7a 0xb7c18d82270006 0x14545b58e61066e 0x144c728851317f6) (w 0x29e28a82270006 0x29c71b8e611c99 0x174e28a82270006 0xc64653859715dd)) (q (w 0x23643c3828503f2 0x19fc328808505be 0x395408d8a49014e 0xcdc2e9874912d2) (w 0xc5fd8b6b1cc2 0x36da335c515044e 0x74c65388d50a66 0x23643c38285037a)))) (q (q (q (w 0x194404288db11ae 0x1cf44908a490cd6 0x398419b82df0ba6 0x29e0538bfb16d6) (w 0x147c42a83fb1255 0x1e922e9c5150a3a 0x397c335c17502e2 0x2dac16f80a71c52)) (q (w 0x29e28a82270006 0x235239fccab1bdd 0x236c3dc88d7197e 0x2f2c455479f8fba) (w 0x14c0538c9291c3 0xcdc61b8c7680a7 0xccc2b340a7869e 0x35fc3ca89f48acf))) (q (q (w 0x2eb42c384ba93eb 0x2b82577cdd713be 0x2b43848bfb8b3a 0x74c384c0ef0f36) (w 0x1e1c6ca8681056e 0x195469b4c37850a 0x2dea23ac4751957 0x359265fc33b00a6)) (q (w 0x292269bc5c30b72 0x10745fd46038c06 0x364c189811b1776 0x12240b882850d02) (w 0x36445b94db7865e 0x181c2ca84d49c6f 0x188420e81010cea 0x21464282291776))))) (q (q (q (q (w 0x117c0b880f30a2a 0x31dc2b386590912 0x358c5b582df167e 0x8a623a833b00a6) (w 0xcec0298227186d 0x2dac16f845f01e6 0x216a23ac6030452 0x13f46838313178e)) (q (w 0xd44131819d0262 0x11d41978db719ee 0x117c5b582df0452 0x3cc19d80530a2a) (w 0x2dec3ca8b728453 0x11ec0188c2a88eb 0x25342e9485b8576 0x135408d84df02c2))) (q (q (w 0x21464245d389ba 0x2c925ddc161129b 0x115c26a4db7975a 0x329c305859b0c5e) (w 0x13dc4e68bac9c97 0x30ac09b838d097e 0xabc6f9847b08ee 0x1a047068b7b1c96)) (q (w 0x14c23a49cd885e 0x273223ac2270676 0x11d431982e30a2a 0x8a4079833b00a6) (w 0xb7c13280a688eb 0x18ce11482cc814f 0xe543578a251229 0x46c26f8d1702c2)))) (q (q (q (w 0x37343aa84d50ba6 0x216c06380eb01d2 0xb7c1cac42f16f6 0x18cc19d8053139b) (w 0x5c40798475014e 0x220c32988cc814f 0x3d44e68c3688eb 0xa146e78b3f16f6)) (q (w 0xcec0298227014e 0x211a053c17101e6 0x194c71340f59cb2 0xff43e2463394ba) (w 0xb5447549cd91b2 0x2434328890885ab 0x14841fd8e44944b 0x194446e4a5d8a3a))) (q (q (w 0xc46294c3791b2 0x180a527c79b149e 0xfec51240a7814e 0x19444754c37986e) (w 0x345e10b85aa98a7 0x373e3ca80091545 0x2cfa725c42f10b5 0x3602726c33b00a6)) (q (w 0x360600781bb0012 0x174c26b805f1841 0x27d421789b316e6 0x137c07580c7072a) (w 0x2eec357873d0a3a 0x89c1668c770ace 0xe56063833b00a6 0x10bc617859b0ba5))))))) (q (q (q (q (q (q (w 0x31c0b880f3059a 0x3cc1ca82e3055e 0x1a04726822902e2 0x32fc053833b00a6) (w 0x14c72582cc872b 0xe5465f82290676 0x11ec1d484be9c9b 0x89c6e744bf88ee)) (q (w 0x32fc72682df072a 0x373e17189a8872b 0x373c23e89df1351 0xe5605380f3072a) (w 0x373426c80570121 0x2dcc0fb81f3035a 0xfcc4d98291056a 0x1cf428e852109be))) (q (q (w 0x31dc2b38bbb0d5e 0x89c06380eb01d2 0xa425ddc33b00a6 0x2eec15b885b0f36) (w 0xcee113833b00a6 0xb7c3cdcb691bdd 0xa4219dce490676 0x7e40f08b73000e)) (q (w 0x26a41718d151a52 0x3cc113833b08fa 0xe54053822902e2 0x35bc3154229997e) (w 0x98c71b429194ae 0xcee1138cf718ee 0x32fc19d82df0a2d 0xaec0f987948677)))) (q (q (q (w 0x8a21caccf7056e 0x1cf2053c0a70676 0x8a61fd85210bf2 0xcee3ea86530fd9) (w 0x258a2fcc6530f61 0x19a238c02f08e2 0x84483462b82ea 0x232c486891311ba)) (q (w 0x186a010c653108a 0x1dc3e340a7814e 0x98c6e9485b91b6 0x21463b819506aa) (w 0x210a053c0a705c2 0x31ac54e424d849a 0x132c39c496398b6 0x35342748d4e96e7))) (q (q (w 0x1f54244888689d3 0x12fc5d18bac9777 0x36225d1c42f1b12 0x89c48c4cbf8a26) (w 0x2c9e2e48b269233 0x1ab20e1c5c50385 0x172458b46ad8cfe 0x34560578d78962f)) (q (w 0x542694c36d1a61 0x172c6de415185d6 0x27e62e689f89a63 0x258a6b7c67f0475) (w 0x14fc2db4963801a 0x16de0c48e308a7f 0x2aa26bcc2e71c49 0xb8c4a141a98352))))) (q (q (q (q (w 0x274628789d09287 0x34ba395c53d0e55 0x16f42d4496392c6 0x235453d894a8b53) (w 0x2e8c6154a7b91ae 0x19544444aa9885e 0x362624687a49747 0x36f644683811109)) (q (w 0x1ec26e7c19b18ed 0x38c63e28e258caa 0x1fa471bc6550fa9 0x393e0538dfc9c9b) (w 0x181a728c0cd15f5 0x95425e4e5586ca 0x344444342558a5e 0x395e0b687a69a23))) (q (q (w 0x202272cc165101d 0xcb45d04e5f82ca 0x102c57b852e9743 0x39860cb84ed09de) (w 0x2bfe57f81651cad 0x17f629584ad0bf9 0x22c272bcba311e1 0x6b465846ab8d56)) (q (w 0x6ec004800f0026 0x235463487dc9963 0x14b2634c8d711b6 0x24e44a54e6389e2) (w 0x172c4f7493999e2 0xa0c0d849ef8396 0x221c24388889ccb 0x39a6695804a9ccf)))) (q (q (q (w 0x3d2735c9f90095 0x121c5f14e6d85be 0x320c6e487bc97c7 0x16962e585a49907) (w 0x22326e4c6531125 0x23aa737c9070ca6 0x1192738c8f5090e 0x1f9a443c8871bd2)) (q (w 0x19444864e5f9cbe 0x39d632889129ce7 0x373e0538dcf1bf9 0x1b7a73bc1651005) (w 0x1f0236fc36106e2 0x1dc3e14e7980ee 0x2e2c5488b6c9cf7 0x21446a4e7d885e))) (q (q (w 0x3a0621784d49cff 0x2daa6e7cdcf0095 0x373c1aa8c7704c6 0x5945074b6b8096) (w 0x1bd45b54dcf9b8a 0x195444646f58096 0x3a0e32a888e96d7 0x242c472848711dd)) (q (w 0x3a1e32a88929d0b 0x391c7334e89921e 0x391e72b8e89090e 0x1caa744c25706a9) (w 0x34ac37a472b9262 0x3a2e0ba8abc8deb 0x8c615a82310621 0x1b7e1b683650dbd)))))) (q (q (q (q (q (w 0x8c2746ca170ba9 0xf1c2e942318f2a 0x370c11c4e8f885e 0x3a4e0d78c729d23) (w 0x3a43058453097d 0x3a562198619050e 0x2b124f5c0e913d5 0x1d343e78e9785b6)) (q (w 0x258c74cc747103e 0x207c16d87ce9d37 0x29a64b18a689d3b 0x2540488065033d) (w 0x3a860fb81e09d3f 0x14546908e9b0095 0x3a6e37a8e1d0dea 0x1d04498808514f5))) (q (q (w 0x2c453384df0a3a 0x40e081822e9d47 0x24c44ce8d4714f5 0x6f408186d70db6) (w 0xc641048ea30566 0xa0c37a8a250266 0x14546908e9b0096 0x18fa36dc6f51c3a)) (q (w 0x1c1449889751612 0x29ee29087490e82 0x12c5128c371c3a 0x1bd469786db057e) (w 0x26aa36dc5151a42 0x2c0a4b1c96314d2 0x1b6c4b182830266 0x21fc0c387d48db7)))) (q (q (q (w 0x1b6e36d8d2e92c7 0x29a61428aa11559 0x1b6c34085cb0e12 0x27246ac88868e13) (w 0x137c28e873d010a 0xf1c26e84d9083a 0x1c2402585151a42 0x297458d861a910f)) (q (w 0x11c28a8d21025e 0x474443811b0096 0x31a2443c6f50e12 0x14743a08931010a) (w 0x182c30884d709be 0x38fa550c287086a 0x29743a4808512d2 0x221c74c8aa10256))) (q (q (w 0x1bd4023804b023a 0x145469086db0e12 0x1b6e37a8e1d1a56 0x85c39c8c630b81) (w 0x1c2629c8135078e 0x221e14180e91545 0x297602587091d31 0x297424b85d71c4d)) (q (w 0x387436d86f5110e 0x3a62443c6f51a56 0x17dc3e74a5d8bee 0x3a540258a5d092e) (w 0x221c3408e1d0b96 0x221e36d86f50a2a 0x2aa41e380c70ba5 0x30c42178e951d32))))) (q (q (q (q (w 0x1b6c69786f50a2a 0x1bd470e88870096 0x174e44386331a56 0x18ce50f8a9f15d9) (w 0x18ca36dc70915ad 0x174c36d863381be 0x19744f446db9a56 0x6cc6bd465d8cbe)) (q (w 0x1a042e586330bee 0x34bc319c5d30db6 0x198c33089e88db7 0x194c32e888d1272) (w 0x39c01080468cbb 0x11a384c8950dea 0x17bc37a80211c96 0x225456282bf0e12))) (q (q (w 0x92c2f7865d120e 0x1b6c37a804b11c2 0x23840bb86330ba6 0x47469586f50c66) (w 0x314402340218c66 0x1b6c010847d090e 0x8637a85d30c66 0x2dfa2e9c3c718cd)) (q (w 0x1bd437e463385ca 0x93416d87a48cbb 0x29ea36dc563158a 0x1b6c3f2895705b6) (w 0x2b1416d861a8db7 0x137c62d47099cfe 0x25c2443c24b13d2 0x197402588870636)))) (q (q (q (w 0x137c0588a66910f 0xbe4100809491c3 0x2384159819f14fe 0x8bc29081bd07e6) (w 0x1bec381893f133a 0xcc436d834513d2 0xc6418982090636 0x1bd44438e990506)) (q (w 0x197412580210a2a 0x4cc74c46db8096 0x12c37a86db026a 0x1bd470e804b1352) (w 0x174e00685d28db7 0x23864a58a5f19e5 0xc541898283035d 0x14841fd88d49273))) (q (q (w 0x288c4ce88e112af 0x1c0438184df1262 0xc6c1a289e90dfe 0x844438a771272) (w 0x221e025865d0496 0x111438748e1826a 0x1cf44a589a10a3a 0x100420189310df6)) (q (w 0x58420786b30d5e 0x1d2c114882892e3 0x25c40638a6913da 0x68c37c874f0ac6) (w 0x4cc09887470e76 0x1974443811b11c2 0x39c16641a38096 0x19a431981a08453)))))))) (q (q (q (q (q (q (q (w 0x109c397800f05ca 0xc6467a85d308ee 0x1bd41148a69042e 0x1b6c010804b0a2a) (w 0x6860d1848708fa 0x31c2114c0e71a39 0xb9437d82b3127e 0xc6c10487a1068a)) (q (w 0x5414189390632 0x92c0d0822913da 0x121c36d804b0cba 0x4cc4f641a18346) (w 0x121c0d081350452 0x19740bb86db0346 0x68e0df804a8343 0x1b541a241a18342))) (q (q (w 0x4d4099874c8567 0x324c4d48708859b 0x1de2172c04b0dea 0x137426c841d09be) (w 0x11c24383c70ba7 0x1bd406382e501ce 0x1d9c2f042e58342 0x13f457a87fe8c67)) (q (w 0x22141e384d909be 0x158c125863307f6 0x103620688848cd3 0x11dc23c842f149d) (w 0x11f4243804708f3 0x27a2334c04b0cd2 0x1b5626f84fd141a 0xb9464986691cfd)))) (q (q (q (w 0x68402580210dea 0x1fe427e8c5885cb 0x1bd4172817702d6 0x62408742e58042) (w 0x37c4144669817e 0x6c40d682b88db7 0xeec08580948e13 0x10c0f081f91666)) (q (w 0x31bc15c83970172 0x2b0c6f98287086a 0x22143dc865511b2 0x29dc3ee86db0e12) (w 0xafc16d83f307f6 0x92c562824d0c66 0x1e6a05cc04b0ac6 0x1f3c0dc82291be6))) (q (q (w 0x125c02386df13d6 0x1bd405c847d090e 0x186402340b98a2a 0x135c36a847d090e) (w 0x1d1c32a8903086a 0x8437a80b9111a 0x197412582e50342 0x2e632e81770096)) (q (w 0xb72085c3fb1135 0x1aec43786f30192 0xa6c1238243036e 0x1e7453d8633081e) (w 0x207445088970216 0x1f5a0f0c8a30ac6 0x121c24b804718a2 0x195445381e108fa))))) (q (q (q (q (w 0x21fc08d804b0546 0x121c23b804683c3 0x4bc3fc429b88fa 0x2d3215cc1e102d6) (w 0x78415c881f0256 0x1f644b887ca83c3 0x2b1416d87e30f9a 0x1abc5eb84d48573)) (q (w 0x11c5698161083a 0x1bd406382b901ce 0x2ccc75080908573 0xfec15c87b90576) (w 0x93431982bf07e6 0x92c08d8563158a 0x784097805700be 0x2e437a804b0342))) (q (q (w 0x3932126c04b1cfe 0x11e406380e71d1e 0x11f42438497008e 0x93637a81a1049a) (w 0x1bfa15cc0ad1051 0x2bd41a284e30e56 0x22b43ff86550642 0x1c2216ec563110a)) (q (w 0xb7409584fd1366 0xfec20084030572 0x158c5628633057e 0x12c73f824b0cb2) (w 0x2b411487ce8573 0x2d42178dda85bb 0x125c02382dd0536 0x78412682b9090e)))) (q (q (q (w 0x1bd401081a10172 0x1bd405c81e102ee 0x1a02010c1a30342 0x165433d40b98b36) (w 0x78615887628343 0x2c1a126c7510175 0xae62e5829b842a 0xc62010cd2b0041)) (q (w 0x221216ec2130506 0x5dc5a642e58caa 0x11e627e84d6872f 0x24e230cc1771145) (w 0x28dc087465d8662 0x5dc40f46bb8226 0x1b6e27e880c8dab 0x845ce8d2b10c1))) (q (q (w 0x16ac1b181b08043 0xb7616e82130632 0x1f1236fc25b1b55 0x72c11a46f39786) (w 0x1cae2e3825b0e13 0x24e236fc5c70dbd 0x32d444d472f935e 0x35543298dbc8e77)) (q (w 0x2cc05a860e8ea3 0x1de659f80208ecf 0x1f8e43f8655114d 0x1f7220fc423083d) (w 0x7ec3d0442382de 0x221e11d823d10c3 0x34ca470c13102b1 0x161c5b7493986e6)))))) (q (q (q (q (q (w 0x3409a8c6692e3 0xd941b084729343 0xddc1ee838e9353 0x26be0748c2c87bb) (w 0x27ae1e1813509b1 0x2a6a4f6c3c709a9 0x10bc5c54a0d9822 0x28de24c845b1522)) (q (w 0x3a4a527c48d0fb9 0x1bc0474a5d8366 0x24544d48c4c94f7 0x2a7e1d384729537) (w 0xd9c1b280151851 0x2aa60f588669543 0x22aa556c0770f4d 0x5a43d34ad78ca6))) (q (q (w 0x37ac3f04aed82e6 0x18ac418466b8cd6 0x1fe40b287d695eb 0x2c260b787ca960f) (w 0x226258dc2cf1825 0x32c4924b3382de 0x1dc3d94b4d9c02 0x2f0e208852e96ff)) (q (w 0x211a3c8c0af0f21 0x5a45844bd797b6 0x30461758e889613 0x2d4a616c18b1afe) (w 0x5cc3dc4b538822 0xe344bc4c379136 0x31361f085e692f3 0xe5c44f81691005)))) (q (q (q (w 0x26fe4df816098a3 0x4420e1c2610385 0x303262cc0bf01c2 0x2bea606c5b90b86) (w 0x5a190c3211246 0x66c5e1492382ce 0x58c705866a9787 0x208e6b9882298c7)) (q (w 0x140a633c7490e7a 0x98c66f4c69893e 0x2c1e5848b0698e3 0x22aa584cdd911b9) (w 0x35aa66fc80f02d2 0x73c38a4cf38012 0x311c5aa47158b9a 0x235c43687dd030e))) (q (q (w 0x31da623c8d11136 0x26746774ad195a2 0x34ce10881ae9a3b 0x2db26acc5111a55) (w 0x21da226c44d08a2 0xd1a6b5c9010382 0x5dc4794d7b9c5a 0x376e0bb88709bb3)) (q (w 0x33aa3cfc79f11a1 0x7ec02c4deb8b72 0x170c2c185e680b3 0x2f0402e8d929c03) (w 0xd1c11b82a89783 0xaea11bc7050de2 0x19fc03881cb1972 0x221e443804a80e3))))) (q (q (q (q (w 0x217a42ec58310b9 0x395242fc8d9010a 0x1e242314e2786ce 0x38b64e284688f13) (w 0x1c424d8c9b114ed 0x2baa248c491092a 0x8fc73544958106 0x14ba575c3451bfe)) (q (w 0xee4327439d873a 0x192c2c082a08773 0x307411942a18c9e 0xd1a60ec211026a) (w 0x144c4d74d0f9a1e 0x363e0988d8e935f 0x28ba2b7c1fb0add 0x28ba052c43d014a))) (q (q (w 0x582223c4470136 0x26e06480f70136 0xd54064c2eb1bdd 0x54c48e8118945f) (w 0x44448e80969c97 0x39ae279852c9cab 0x37ea744c3e30e71 0x3a3e0258dfb8b96)) (q (w 0x2a5a5d4c3fb1751 0x1abc49886fb126e 0x126a49bc2db0d66 0xfec46c4e938782) (w 0x16a41bc4e958a42 0x144c26a84d9084e 0xa0274cc8c513a6 0x239a140c61f0dca)))) (q (q (q (w 0x282c481461f8a26 0x1cf44e484670702 0x242412d89ee8dcb 0x148440583fb1b1e) (w 0x3343728e9b9916 0x84c47887e91a4e 0x34bc1098e9a9d43 0x115c62f4e9b8cb2)) (q (w 0x287c3d1874b0c5a 0x243c174864b12de 0x144c473847d090e 0x1d2c29c829a88af) (w 0x19fc4b78a1f187a 0xb8457388a68c5b 0x363c405862d057e 0x1b9438280c71b8e))) (q (q (w 0x3a8422b8e9b0e92 0x144c10988d911ce 0x115e28a86591a5e 0x19fc316ccb91bdd) (w 0x363414d4ae78426 0x2b9c4b78a1f0e96 0x1c3a14dc2130cfe 0xdf456484e709c6)) (q (w 0x1fa469380cd0dca 0x1b9c473880b0536 0x230c47d851319ea 0xbec22b89110a2a) (w 0x325c6d9429b8426 0x5d43f4880b114e 0xa6c0b8816b02ee 0xa6e28788d911e2))))))) (q (q (q (q (q (q (w 0x37bc22bc67f1b55 0x1b942b78dee8dcb 0x2b418c429b8536 0x5b43eb456f8506) (w 0xa0c2b782b68dcb 0x1d2e4eb84668dcf 0x157a50fc61119f1 0x14c44f4ae783b2)) (q (w 0x193c6cf84ba80a7 0x17a412d81fb0006 0x221a62fc67f0b06 0x2cba443c67f010a) (w 0x160c2f385e90a4a 0xbc43d045258cfe 0x363656687a099f3 0x39a2554c1e91551))) (q (q (w 0x6442954d8f810a 0x34ac6564dab8a0e 0x34ac0e0804a9b67 0x22ce4d488b29cd3) (w 0x341274dc5c312bd 0x2cdc6e94d058b72 0x16e44af8cea966f 0x28041018dd299d7)) (q (w 0x32c1544ea193be 0x92c11786d70d2a 0x82410988531baa 0x1f744368655110a) (w 0x5ec06589ba8daf 0x33d46ea824b0ffe 0x1f7436b85a510a6 0x195444282bf1c1e)))) (q (q (q (w 0x2dbc327886d11b2 0x235c44d8dd30b0e 0x25cc4578385166e 0x3a8446c8655110a) (w 0x274c55c8dd2870b 0xde236bc8af0cda 0x189c1478dd312e2 0xc445f986d70cf2)) (q (w 0x26ea36bc973115e 0x22124b8c0cb02de 0x3a8446c86550dae 0x19bc5668dd28daf) (w 0x363236bc3850dae 0x25c43ee49bb8cde 0x3754340850f0006 0xde42c38b6f10da))) (q (q (w 0x22bc33c86270f42 0x19b46c64ab990a6 0x214c12589bb1572 0xe1436b85930426) (w 0x236432a888512e6 0x2cdc46b889b1d42 0x28041018d7e870b 0xe161c2853913be)) (q (w 0x2cba36bc5cd0471 0x84c36b8dd30afe 0x3a8446c8655110a 0x311c24488d08daf) (w 0x25ce3ee84df09e2 0x26ee33d859715e5 0x272470885fb08d1 0xd043ff86fb02f6))))) (q (q (q (q (w 0x25cc4dd831b0662 0x235c12588cf019e 0x236432a88851136 0xde24b9c7dd10da) (w 0x25cc289838b132a 0xafc0fa855d06f6 0x1f44566864f0c4e 0x374c2bf8b2d1702)) (q (w 0x3a8446c8655110a 0xe1436b88530b92 0x2d321c2c8af166e 0xe9c2aa438b82de) (w 0x279c44d4555970e 0x123406684648daf 0x25ce33f8e1e90a7 0x2b7a1a5c67f0695))) (q (q (w 0xd0c49789bb82de 0x24be0b7870512d2 0x32024f3c19306a5 0x360a55cc67f0472) (w 0x8c41a74b2d85be 0x19fc50d4231965a 0x2ab60cd8aac965f 0x2d3615d8b8d0c9d)) (q (w 0x8fc1258ca90095 0x18de0b18636970f 0xbac40081650fbd 0x98c1a98355065a) (w 0x18de0b186370d82 0x18dc44e850f1c65 0x2dde01b8b76971b 0x18dc44e8b8d0391)))) (q (q (q (w 0x227471c8e168393 0x18de0e487bb02e6 0x1eec31b81671001 0x5b43ef46378392) (w 0x7260e487bb0c6e 0x18de6948b750bf9 0x20062bd85c50bd9 0x12ea22cc4590189)) (q (w 0x8ac1544b8d8006 0x32960e78ca48457 0x1d8a6c1c50f0005 0x8e402786c103e6) (w 0x13e33f804f0426 0x277a6c6c24b12e1 0x2dc1474e0f966a 0x2d4e2598b529c23))) (q (q (w 0x34aa281c1970a06 0x35ea027c69f009e 0x255234fc2130b96 0xe624aac5bd0782) (w 0x37721ccc6110b5a 0x171c71e4d7b8426 0x18de0c686369c2f 0x38ce53e84c90c15)) (q (w 0x38e618984c90c1d 0x362a71ec5c71a69 0x2a542954ea18782 0x21ec52388749d47) (w 0x1bec3c28af89d4b 0x10fc2f98c2695f3 0xd42613c72d08c6 0x1482430c35310c2)))))) (q (q (q (q (q (w 0x19544324ea78912 0xda42108c649d53 0x27ec4e480a108c6 0x10861c085210e7a) (w 0x6c110829d1461 0xd1c04d80f703da 0x127c51b422181f2 0x135467d84d6853b)) (q (w 0x1d8c0e58a4c9463 0x8861108342946f 0x227a492c9250685 0x92c1174c659c3a) (w 0xd60f68034845f 0x2cda0f6c67f1941 0x10ec2124b378d96 0x202a67dc46708d2))) (q (q (w 0xf6461d4eab8242 0xd440fd8dee9877 0x34ac42f4ead86a6 0x3ac627e8d8a9d5f) (w 0x105a759c03f0229 0x7fc4c44eb59506 0x363c4424eb79302 0x3abc75dc6551d73)) (q (w 0x25e61b989789d7b 0x3afe283818d0a59 0x1782114c0e30451 0x30346754ec19ad2) (w 0x172c48b4ceb8b86 0x3b0e1eb8a96922f 0x2082762c6110971 0xaa22fdc5f50bf6)))) (q (q (q (w 0xec0474821858e 0x3b260ca80969d8f 0x35dc03783c10e71 0x128470d80ee9d97) (w 0xdd41da826c9c37 0x9b614289350b12 0x2e3266cc5cb19b1 0x2852237c46f1b42)) (q (w 0xac450ac76319c6 0x4c40aa4da18506 0x23c037833109fa 0xcc427e88e09d9b) (w 0x98c766819f0112 0xdcc103804b18ee 0x24d400483b51b3e 0xa41588285076a))) (q (q (w 0xdd406182af03c2 0x2261418da101c6 0x22432785870011 0x2262878da1055e) (w 0x3192061cd9106a9 0x38743f088e182de 0x58c33580c318cb 0x38760f08c808187)) (q (w 0x7fc03a8ecb18b9 0x340432483090662 0x1e541bc84170c4e 0x194446e8b011a0a) (w 0x19fc014800b11b2 0x14e4157850f0112 0x12c6d08e1d050a 0xbd4080408983c2))))) (q (q (q (q (w 0x33242bf8d7e83c3 0xac433f80890abe 0x192a044cda1005e 0xbd622784370896) (w 0x23448c8a750bc1 0x289435a8ecb1446 0x9b40ff819f02c2 0xa406380a70b92)) (q (w 0x24d42b086810186 0x135c187811b1a0e 0x784142828305ea 0xabc6d080e301d6) (w 0x30e0448b3f0112 0x19d20f0c4890f49 0x135c26c87a30b22 0xc542cf84dc889f))) (q (q (w 0x36740808671086e 0x19b45b9444f889e 0x6d433c466d8202 0xc2c187866d0cf6) (w 0x1a0406181b5889e 0x38c1578283050a 0x30e6d0808901d6 0x381a227c5d70fd9)) (q (w 0x1a02061c0c3050a 0xabc14180c3036a 0x3ac14280e30112 0x30e15887f31b42) (w 0x6d664e8db10465 0xc2c2c38a9509ad 0xd3c3ca894305ea 0xabc00580eb19ee)))) (q (q (q (w 0x368404480c30506 0x6d464645d7850a 0xac46d082830016 0x6d62eb82af1b22) (w 0x2dd44ee81910be1 0x17c651b81a28baf 0x9d41bc8d9f03dd 0x9d6291800b1526)) (q (w 0x148a336c3d91d11 0x30c1428da101d6 0x1bf412585f08ce3 0x6d415887630096) (w 0xb545f0844e8fe7 0x17c42f0877712d2 0x2c1c29483f30fe6 0x2a4c1bc8a83141a))) (q (q (w 0x9b42b085870ce2 0x2dec13a893505ea 0x38c0058283050a 0xabc061808901d6) (w 0x22459f8da1036a 0x30e2e28c028113 0x14e41e286cb0a81 0x85c6ee85b90e72)) (q (w 0xabc0448011050a 0x126c59a80ee836b 0x6d4673893484eb 0x27aa0dac2af050a) (w 0x193c324827518c2 0x1cbc60e879503fe 0xa0c14281350a26 0xabc0448011000a))))))))) (q (q (q (q (q (q (q (q (w 0xa0c044800501de 0x4d439742d58096 0x12c0448011000a 0x8f433f8ada85eb) (w 0xac4044830b0422 0x193c32482750f46 0x14141828503fe 0x3c16a80e70022)) (q (w 0x12c17a8089055e 0x22410882b10466 0x13e469e40e78096 0x846008800504ea) (w 0x19ec2de8a990f29 0x192c313864f0022 0xabc14180890422 0x7fc1028c788467))) (q (q (w 0x8145688378847b 0x8cc00781ff0b0e 0x844325864f0c4e 0xabc04480110506) (w 0x11b45d3421181ce 0xac62bf87948467 0x178c158823d04d9 0xc5402f80570e72)) (q (w 0xa141088935042e 0x6d407382af0112 0x6d664788d680af 0x846142860301cd) (w 0x15c18780611ae9 0x13c404489e30112 0x268202bc0570422 0xed41ed846f0466)))) (q (q (q (w 0x192c324827508a2 0x186008800518c2 0x316c001851301dd 0xf1439c4233800a) (w 0x89c0308232847b 0xabc07380570506 0xf4a030c2850112 0x386c32540e78956)) (q (w 0x161c11e83788467 0x8cc3378da30c9e 0x184108800f01ce 0xa0c14280570612) (w 0x2240088005055e 0x29d46b388ee80af 0x58c046897c80c3 0x29c5fe88f48113))) (q (q (w 0x2c440ce40e78096 0xd3c1ca8d9100ae 0x2cb416f800306a2 0x298a108c32f0f2a) (w 0x8ce1a780a71b22 0x8c611982310095 0x19fc07a82570e11 0x8c418480e7050a)) (q (w 0x84c2d240e78422 0xa1473680e681eb 0x72c2b840e78422 0x844727804a8423) (w 0xc42108c0e7056a 0xb7c0f687a10692 0x20c40538b1883db 0x84407381ed05be))))) (q (q (q (q (w 0x7b633f8c3081cf 0x318c2b882bf1d89 0x15c417081ed1a42 0x2cb433b867b09be) (w 0x846260860683db 0x19fc65083490ae1 0x7b60f68231965e 0x293403381851b89)) (q (w 0x8fc12f825d05c2 0x16b433f8ca10ae2 0x6160f68231165a 0x6160c28b2f1ad9) (w 0x15c20f6cb2f1061 0x2cbc696423185c6 0x39e0f680e7030a 0x19fc0738a1b0461))) (q (q (w 0x12c0538e0501cf 0x7d43d040a781ce 0x61612e835481cf 0x33c23341ed8336) (w 0x29a119c4890463 0xaea053c6f50a1e 0x38e433d405780ae 0x9b620e8ad2847b)) (q (w 0x2b82073c0e71565 0x9d60d781b306ca 0x2fea157cd931a2a 0xaf2158c56f0162) (w 0x39e14282b701ce 0x1d9c2e5855114d1 0x1c15882bd01ce 0x7d46bf42b1850a)))) (q (q (q (w 0xb5614282bd056e 0xadc15e81f50011 0x1a041588d61050a 0x2b841b282bd01ce) (w 0x9d216ac28505aa 0x20a213acab31616 0x9d434081350562 0x214a13ac6810562)) (q (w 0x12344e489b7143e 0x5bc1a088db0df6 0x1f74467824b05ce 0x29c46b889b1ba6) (w 0x172c6ca804b057e 0xc6c13a80e301d6 0x9d616a8681167e 0x167465385930479))) (q (q (w 0x374c6c9828505ce 0x9d45e082af1b2a 0x3aca11ec68105aa 0x385a13ac2e9166a) (w 0x67c04b42d584b6 0xb86243894a85bf 0x193a08ac3b90229 0x17b2171c2f11a6a)) (q (w 0x121c28e42f58b8e 0xd2613085ec8683 0xf5a02bc0570569 0x160c17a43959392) (w 0xee6287850285eb 0x7460e882e700ad 0x32021e2c455022d 0x2f0415743d39ade)))))) (q (q (q (q (q (w 0x10d421780ee855f 0x2064440868887af 0xc04028801b0276 0xd0c04d80f901ee) (w 0x1cdc38289690d4a 0x3340b78ad308ca 0xec425985288277 0x143c6d68002889f)) (q (w 0x11be23c8c5088ab 0x382a255c9750095 0xbac1a644b38666 0x59c3d9450384c6) (w 0x3a022a8caed0ff2 0x1884303456f8a26 0x16762e48cb68b27 0x140a079c0f311c1))) (q (q (w 0x5947284503832a 0x171627c87aa8b4b 0x33822f8c007135d 0x143c73146038b9a) (w 0x1bd62e18e2e8ce3 0xf72384c5cd17a9 0x26a45b643dd87ce 0x1e8e3c58b2a8e5f)) (q (w 0x16a23f9c9a91a49 0xbb467245a98782 0x246675b8d5c91c3 0x113216ec5cb05b9) (w 0x1e2c2aa444d86ea 0x24d60dd8cf28aab 0x3512150c3650541 0x170c67949438a22)))) (q (q (q (w 0x14962928c5e9343 0x107a052c35d0149 0xdd475a441f86ba 0x9d61b68274935f) (w 0x2dba4f1c5111cf9 0xb9c15d855b08e2 0x1de2238c57f03a6 0xdbc49c455b8c62)) (q (w 0x11361b8844c8ef3 0xa7249cc5131535 0xddc4d7429d8942 0x9d60718274935f) (w 0x224f5c4a9197d 0x1443444a0d85d6 0x289612c8c809437 0xa0253aca6d0c15))) (q (q (w 0xa9c14c8449013a 0x33c1678a3f01ee 0x1cdc37886a5091a 0x1dfa140c9c90f0a) (w 0x2f3423242998e1e 0x27604e82988893 0xa661978e330625 0x4ea541c4870971)) (q (w 0x514062413b891a 0x2a660c9852a828b 0x151254dc07700cd 0x27f2559c9210ea2) (w 0x258c4444ad18912 0x38a473b87e092c7 0x1f5416d889295db 0x1c240ff8bf09617))))) (q (q (q (q (w 0x10cc144860e8e13 0x2c660f98b628867 0x22a2595c2930d9d 0xb244854b2d9bb2) (w 0x3232597c877114a 0xffc4524b6384ae 0x226c45188a90fae 0x114c3174b6d913e)) (q (w 0x2dce1648b988c5f 0x2e6612c867f19a5 0x3162334c0e10cd1 0x94c6874bc1927a) (w 0x27bc0fd878697ab 0x96c22b47878396 0x236c42a8e9693df 0x215646a88d70fba))) (q (q (w 0xffa5f0c0851d1d 0x1a7c6404bf1859e 0x2ff612d879497f7 0x296a601c2891c31) (w 0x31ac26e4c1d8592 0x1e842d54c5d89b2 0xaac4de846898bf 0x25ee4bd88d6937b)) (q (w 0x2eaa631c0db10e9 0x395c7268c6b87f6 0x323e4628a93166a 0x58c0bb8c11114d) (w 0x1e6c00180db15e2 0x12ec72b838f07f6 0xddc29183c109f2 0x11f46978c8f06e6)))) (q (q (q (w 0x1c543cd4c8f88be 0x143c1b98377171a 0x1a3c16583ac996f 0x4943788a790556) (w 0x2143a483050246 0x39340b88d47081e 0x36c1fd8cb7166a 0x240c5bd850f1cae)) (q (w 0x323c1bd83810706 0x230c462847d08be 0x3a62165c891107a 0x126c25285390782) (w 0xeb6462851316f6 0x13e443185250f35 0x170c36585b906ee 0x34bc1d688c5167e))) (q (q (w 0xe3c14d8002991f 0x148c1e084f90976 0x3202669c37306ee 0x10845784ce18536) (w 0x33845bd8de50702 0x395c72683fb030e 0x229c6698a93166a 0x24241658879014e)) (q (w 0x20f41d68c8f1c92 0x11f469788c51186 0x16f410c87388597 0x1c5449a43ad8782) (w 0xe04042888d0096 0x39341fd8bab06f6 0x34bc3658b35111e 0xb2c32a867f1106))))))) (q (q (q (q (q (q (w 0x143c72b85131c92 0x1dc71842cb9d7a 0x1e6c65b83931732 0xddc5808b8d0a72) (w 0x144c28782cb06e6 0x10346978ebd0cfe 0x17469583ac8597 0x34bc2de87391586)) (q (w 0x1468643ad8782 0x7d40fd8cc90726 0x2c0429c857f0c9e 0x1e6c1d6867f0a26) (w 0xdcc1e085bd0e72 0x193a1c9c2cb1a5e 0x189c1bc8587197a 0xb2c697879b159a))) (q (q (w 0xb2e33f85bf0726 0x71a1c9cc810819 0x29e415586cd03ce 0xe041c186f10d1e) (w 0x1d2409283050246 0x36c290840f15e2 0x71e32a883d1186 0x79e75e82cb0725)) (q (w 0x2802165c40717a9 0xdcc1b681e70d96 0x2ce443e43838b02 0x104c0a58d2c8727) (w 0x21620a5c5c30b02 0xeb62e18451123a 0x188c28683e71899 0xeb43238a9509ee)))) (q (q (q (w 0x34b21d6c5c303ce 0x1e221d6c3ad0b06 0x13a203ce6f0ea2 0x274a023c047014e) (w 0x79c206c6211c4e 0x1c566bf85928827 0x1e263108acd13e9 0x2d0c530479b83ce)) (q (w 0x129408089f505ce 0x79c310879b096e 0x79c66684f10826 0x216617889f48f37) (w 0x27d417684fd0669 0x1e6e3cd8a0183ce 0x1e6c6eb83b513bd 0x1f22209c1e70826))) (q (q (w 0x34ac353479b8bf2 0x23fc329888a9673 0x14dc2a28e6e97ab 0x61c56b4c4d8a66) (w 0x22924b1c33b12c6 0x129448a410b8216 0xdec49d8751008e 0xf1c6274c8f83ce)) (q (w 0xd1433185de989f 0x1c94299854b0dc2 0x2484511891b077a 0x1cf43a1870513f6) (w 0xfec0bb8cef0e92 0x137c44a888f10fe 0x32de1fd811c8dc3 0x11a209c4131671))))) (q (q (q (q (w 0x33261bd8751122a 0x34b2669cdb30285 0x39bc66486e11cb6 0x130c33f814b17d2) (w 0xdd428680770f62 0x50c2878c8906e6 0x2b22370c1e70826 0x1d440b8874b8e96)) (q (w 0x12dc684833b1bd2 0x11c26f86e108fa 0x143c64481e70a26 0xaec1c946e18826) (w 0x119c0de80c701b6 0x39bc3a88cf90a96 0x169c2d18c170a66 0x1cf41f389c91242))) (q (q (w 0x114425d851d06f2 0x11c33f84df08fa 0x5ac26181e70a26 0x220c37084f70fee) (w 0xf9e209850f1912 0x192c300c60118bd 0xc17482b71b8e 0x31c06d8de90726)) (q (w 0x79c28980470cfe 0x25446774c178a1e 0x15844478725189a 0x137c0f3864f075a) (w 0x5ac0a184c30cfe 0x220c37084f70fee 0xf9c209850f1912 0x33861788d2c92a3)))) (q (q (q (w 0x11c19d8bbb0e95 0x144c26f895119c2 0x1b8427b87f702d6 0x305c2878c891106) (w 0xf9e20984c307ce 0x2c5c29b85770e49 0x130c37083e70ea2 0x104c28980470cfe)) (q (w 0x14dc10843e783ce 0x79c20983e70c42 0x104c28980471b7a 0x1f5442c8e0e8dc3) (w 0x221444783fb1756 0x13e420688890706 0x144c02386e109e2 0x79c1f388830826))) (q (q (w 0x1884566871487cf 0x25c65c8c8c8dc3 0x346668d770b2e 0xa2c5008059033e) (w 0x40438a82ed1b7e 0x1b8448e8b35076e 0x389c289867f0a6e 0x13f427886210422)) (q (w 0x2644206838309f2 0x25e0f384130982 0x35341fd814b1219 0x194c19d84bb1756) (w 0x143c644814307ce 0x11c2608ae50ea2 0x104c04b81e70a26 0x2acc5fa410188a2)))))) (q (q (q (q (q (w 0x192427d85611a36 0x11f40808ce1166a 0x11d4289804709be 0x143c64483e70ca6) (w 0x2b9473782110a66 0x25c20984c103ce 0x2acc0b88bf48203 0x33842b0833b1ca6)) (q (w 0x39bc080864b0c8e 0x137c1088ae50a66 0x194c0f38513008e 0x143c64484c107ce) (w 0x24ea080c0970826 0xdec3a884f70afa 0x27246748467101e 0x14743a4873d12d2))) (q (q (w 0xcec72980cd02e2 0x79c289804709be 0x32241f3865308ea 0x84604b84130a1e) (w 0xe0e29b8b8118bd 0x25c23a85810759 0x146c5c28718876f 0xf3439e87271872)) (q (w 0x14cc6268ab30eb6 0xedc08e872507f6 0x1d44670864f0ac2 0x19fc26f83831cde) (w 0x232c5ea8513008e 0x50c26183e70ca6 0x25c209850f1912 0x1baa1dbc21103ce)))) (q (q (q (w 0x39bc09083fb0842 0x2c5c4078d1b023a 0x11f432084fb075a 0x8441db8b35096e) (w 0x143c0a18c890202 0x25c23a88cb108a 0x144c02383e70ca6 0x79c2f784df0826)) (q (w 0xef43008648812f 0x246c17482b71b8e 0x31c06d89fb0726 0x19fc28d8b950e7a) (w 0xfec5d5833b0006 0x79c28980470286 0x1802080c50f1912 0x36c1c982b71b8e))) (q (q (w 0x144c023867f018e 0x8460f3850f0006 0x20ec1a584e11155 0x15142a58565037a) (w 0xd6c38c87130a6a 0x268c4ad891b1872 0x2bc423381770e66 0x2cd41e483c10422)) (q (w 0x11d45ea85ef0c86 0x2eac19d800308fa 0x144c023814307f6 0x8462878c8903ce) (w 0x4041088ce10c91 0x32241fd8bab0676 0x143c02381430ea2 0x406737847d0a26))))) (q (q (q (q (w 0x1cf44e4875108c5 0x30444be42118a42 0x17e46a6434b82c6 0x1cf41a5852100ee) (w 0xe4c06d84671392 0x50c644896f1732 0x36141cb8b22875b 0x4ac04983370726)) (q (w 0x25c21a84db0236 0x79c685875105e2 0xfec5be40939a5a 0x1bd42d6811d0202) (w 0xae410a85330b4e 0x1d441d680930372 0x2e340a18d0b1cde 0x12dc23e81e70cfe))) (q (q (w 0x32242548047095e 0x11d459a83c1096a 0x842049cd2d05e2 0x361408e839707f6) (w 0x85419b81430dea 0x135420e804719da 0x79c68583c1012e 0x9644be42119a5a)) (q (w 0x101c2b082071936 0x148438c87130a6a 0x27244d1873d1872 0x50c3a887570e66) (w 0x73473785cb1912 0xbc41e485ef007a 0x25c1e084d5083a 0xbd21cbc1e71a16)))) (q (q (q (w 0xfec08e82f584b6 0x6e41cb83f30286 0x322402384750422 0x25c1e08bd11a5a) (w 0xe5e2dd8e008423 0x11f404982110d4d 0x11d459a84b50952 0x162462687588127)) (q (w 0x172c35342118ac2 0xede2878b38875b 0x26821f3c11b1675 0xfcc1fd811d1c02) (w 0xf9c26d85951756 0x1ae464481430676 0x12ec5e48751085a 0x11d4049845f076e))) (q (q (w 0x50c64081e7012e 0x34240808d2a8127 0x12c04981e7076a 0xbd469641019ac6) (w 0x358c0258101023a 0x15ba049c093075e 0x79c04980471d26 0x183a049c475012e)) (q (w 0x135c61080ad0366 0x10bc5b083c708ee 0x45a080c5130ade 0x2b4201fc03f028a) (w 0x32da0a2c33b12c6 0x14a43cd8c890296 0x25c1f883f31b66 0xede0a183bd0126)))))))) (q (q (q (q (q (q (q (w 0x32240a183bd0289 0x38c174803e828b 0x52c08e403f84ea 0x52e1fe83fb0f36) (w 0x4040238c89028a 0x79c04b84750126 0xab401941458286 0xecc1d38d9f0f22)) (q (w 0x25c04981450a52 0x15f46474033814e 0x24c08080470ea2 0x9d60f3809708ea) (w 0xde40d8803f0066 0x2e435c860f1852 0xf040f384750126 0xce04b84d7078e))) (q (q (w 0x1dc294840b0f35 0x11c19d8b3b1912 0x46c0a184750202 0x3324059860b0c46) (w 0x135c01987670a6e 0xfe0f38093012e 0x24c01f82e90229 0x188c1bc80a9015a)) (q (w 0x135c01980b30c16 0xf0423a81e7012e 0x2a14734854a807f 0x39bc29983b70e46) (w 0xde43b385371992 0xf04059860b0c46 0x135c019803f0726 0x79c04b84750126)))) (q (q (q (w 0x270c06684688067 0x40402383b70e46 0x9d420e80970126 0x79c019842d06f2) (w 0xfe19d83c108ea 0x39bc054c5610925 0xba410e864f0576 0xd7c03f40b98126)) (q (w 0x2dec7378e150356 0x35406e8d2b0096 0x11a406380b90726 0xedc39189c3150a) (w 0x10b41bc8275007e 0x11c2f78033083a 0x25c23a80930202 0xce0a183c103ce))) (q (q (w 0x143c0a282ed1a59 0x24c019864f04ea 0xfe049864f19c2 0xfe01f85871a59) (w 0x2d2c066848908cd 0x1514174875b0676 0x39bc66485610516 0x182c32586470156)) (q (w 0x188c22e85330a6e 0x322401f83790d72 0xf04019850f099a 0x11d40498101008e) (w 0xde2019c1e7012e 0x160c2bb842d0422 0x1ccc08e84db12b6 0x2cec23383fb0236))))) (q (q (q (q (w 0xcc0a180cd1756 0x24c08080470912 0x32240f3809708ea 0x31ac0a1403f8676) (w 0x322401f8581023a 0x11d40498101008e 0xfe19d81e7012e 0x1fe3fb8653101d)) (q (w 0x11c0a1814b1755 0x25c23a80930202 0x188c1bc40b983ce 0x170c2f386470b76) (w 0x79c1f983fb023a 0x2eac0a1809308ea 0x11c644803f0172 0x25c23a80930202))) (q (q (w 0x1e6a01fc33b03ce 0x1354216840b19a6 0x24c01f850f0a52 0xcc0f3809708ea) (w 0x157c0ed81ae807f 0x14dc5938a45161e 0x13645e88cc90b92 0x24c01f837b0066)) (q (w 0x2e60f3809708ea 0x2e433f83830ea1 0x24c0808047007e 0xcc0f3809708ea) (w 0x33e415085c0807f 0x1dc538879a8173 0xf8c1f58d2d007a 0xeb42d18c410172)))) (q (q (q (w 0xcc26a803f0126 0x192a05cc143012e 0xcc26a85ff0126 0x2e467c81e7012e) (w 0xd6c41d40b9807e 0x34b206ac3f10796 0x24c0f385ff159a 0x37604b803309aa)) (q (w 0x37408acda70d4d 0x34b205cc0330172 0x2f4423a80b90372 0x3c05cc0970066) (w 0x81415a8dec81bb 0x17fc302864d03f2 0x374062811505e2 0x2e40028ced00ba))) (q (q (w 0x136426a8bd1085a 0x25c23a80930202 0xce01f803303ce 0xc33f809305c5) (w 0x34b4019850f007e 0xa2c05984da8067 0x178c0a48c78807f 0xfc053833509b6)) (q (w 0x165c4c882350096 0x12ec577844b0b2a 0x19140ff81f9040a 0x144c33f820d076a) (w 0x17742de8a93166a 0x389c04b89f5159a 0x1760f380330c42 0x29842ca803f1321)))))) (q (q (q (q (q (w 0x1746eb85dd05ce 0x79c019809713ea 0x1c141a18c92807f 0x31946f384650e6e) (w 0x8d4025803f083a 0xbb41738a610b2e 0x375c15f81fb03ea 0x16f459a8a9300ba)) (q (w 0x389c106831b0bba 0x11f428980470cfe 0x188404b89f5159a 0x9b201fc1e70066) (w 0x13546328de70236 0x2cc4c8405d89b2 0x165402e4093816a 0xfc17682e714c2))) (q (q (w 0x11c5498b3508fa 0x17742de8acd0936 0x25c0f386211c4e 0x2d0c577405d8066) (w 0x2cd424d8a9300ba 0xfc3108e27159a 0x79c01985dd0b7a 0x79c01989f5012e)) (q (w 0x31f46678c628067 0x236a01fc46508c6 0x177c1fd88d519e2 0x351c4eb875680bb) (w 0x2d60cc89d0812f 0x11f42438cbf008d 0x3161a5866a8173 0x2c1a06ec50f1a55)))) (q (q (q (w 0x350a08ac32f0662 0x10442eb41458262 0x2a54296414b8a0a 0x26ba0f3c50f16a6) (w 0x2a32102c40b082a 0x8362838dab156a 0x27744a18a910409 0x54491874e840b)) (q (w 0x22a2108c00b0022 0x87645288a31096 0x6ea13aca9b1ba5 0x11404a42a197b6) (w 0x1884566404584c6 0xad634f84aa855b 0xbb63fe81691131 0x2c8a178c48d15f1))) (q (q (w 0x73c4b9434b92f6 0xe9e13288008707 0x324c3d986930095 0xccc17b43ad90ce) (w 0x5cc3d743b5814e 0x34d402543b790ce 0x15a1f3c67f010a 0x5a440443eb83a6)) (q (w 0x1046211889a881b 0x58406386ad1ad9 0x104e40688930242 0x21ec5bc8513008d) (w 0x203444981210826 0x144c662441392a6 0x371c3624423800e 0x124e430831488bb))))) (q (q (q (q (w 0x27244da851908c9 0x12be29b87668957 0x11da260c6831ab5 0x10a62898429093a) (w 0x202a261c509129d 0x171436545059bee 0x15966d4887e8a37 0xaa46dd80231435)) (q (w 0x1a9437881610136 0x322c31e878f12d2 0xfcc4c488ab0c26 0x125c40e88970a42) (w 0x15de065851501e6 0x1bc41548dbb0ac9 0x15dc08545658196 0x1e3c290863f0ac2))) (q (q (w 0x22a424b85650e92 0x14540798aa910ce 0x262408545658fae 0x18fc30985611156) (w 0xfcc24b878f146a 0xe8e1d184468aef 0x3dc154802300f6 0x1a94378816101f2)) (q (w 0x14741e7857712d2 0x207444b88a10a42 0x32c28a80f3092e 0x1854437877e8047) (w 0x24c404d82a7146a 0x1d044b486a50de2 0x159402580230e92 0x207444b80f30196)))) (q (q (q (w 0x22a43eb84970a2a 0x32ca011caa910ce 0x25fc58140f38b92 0x15965a98a94888f) (w 0xa643ca805919f9 0x5cc3e142998c42 0x18dc3724577914a 0x18da2c0c8990f66)) (q (w 0x5bc0b987a50f6e 0x34241bc45818b02 0x305439a45899792 0x10666fa842f0832) (w 0x1faa2d1c48708c5 0x2aec4ba45a782de 0x8ea2e0c2db091a 0x175e3c785c5925a))) (q (q (w 0x118a2f1cbf91025 0x5a43a745e79392 0x2d4c75145f9903e 0xdec11946018a1e) (w 0x18566db8b608c27 0xaea320c1db1c3d 0x1e4a260c1dd0982 0x190e39b89c90e0a)) (q (w 0xc52322cba912e9 0x135c614857514da 0x29d2326c42f0a26 0x2a7c39746838516) (w 0x1b162e68ae68d4f 0x21c43f0868511e5 0x8160c882048dc3 0x279a064c0c9069d))))))) (q (q (q (q (w 0x172c63946e58666 0x172c66a46f58426 0x121c64547158426 0x1c9606d88e68e33) (w 0x111420184010139 0x28d428e852101ee 0x2a4a04ec2cf092e 0x17f2200c52b15c6)) (q (w 0x11162878d29152a 0x2f427785731529 0x63c75640bd8a1e 0x2ed452845738666) (w 0x137c3b889110b72 0xe761ce852c8bfb 0x148e57b84a30a45 0x119a397c14f0231))) (q (q (w 0x224239ac381090e 0xcf4126474b978a 0x25aa126c8fb107a 0x178416c83d187a2) (w 0xc7412683470bb6 0x93647d883d063e 0xaa218ec5c717a5 0x12341184791859e)) (q (w 0x12367208a508463 0x217a3c9c4cb0cf5 0x200663f8def1c7a 0x217c400825b1bdd) (w 0x3aba400c6531222 0xb24409c8790536 0xcc487885f0596 0x2af2165c90905f6)))) (q (q (q (w 0x1c0c289899d1c8e 0xb2c18d83451d7a 0x229c11f890911e2 0xcc42f82590f8a) (w 0x143c75e42cb85f6 0x194c48882fb0596 0x37ba165cdef1002 0xb2e42f82cb04ae)) (q (w 0xada425c033121d 0x14143f4485985d2 0x220e17d80328a0b 0x23645f88b4911e1) (w 0x240c441890f0b96 0x248e42f88011212 0x172c5bc8c3111cd 0x324453492d90be))) (q (w 0x1bec183824d0636 0x1abc37b89311446 0x24b435886b30d6a 0x35a416589230fd2) (w 0x20044848883121e 0x32642f88130ca6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123160269013145),(4,1376391),(7,1376395),(9,1376403),(11,657604719695413264),(16,74962256289212361784475745),(17,74960485185570016083058752),(25,2039994),(26,9740205157030922625030),(31,12618608874393092939858),(34,524949448326766583789735116945),(35,14362820694),(36,941344690761965702),(37,1425454),(38,15033565280),(39,14362787926),(41,8265145753304180457519),(43,1121499123901980838),(44,76473745663680668939722921),(45,13624279181),(46,111230326025496487961305136),(48,131956428898385),(49,36574286156377732552261664),(51,11275468816),(54,34156139369260889183739936),(56,1004403333963006102),(57,26296534923593984359268377),(63,138550948626460),(67,75264524673638461812965552),(68,8265006132916753858593),(73,1139547611231117459),(75,279805582297415733729571758112),(77,86448526675474819022266387),(78,34349213789567517784506732326188045038432171532310),(80,68623707732133345900019043124610875426),(82,2028471242300489109506482273075206),(83,1581239),(84,1612416770911297606),(90,76473708765680673140252825),(92,8965955363578688839769),(93,931043344219167655751412285492),(94,1121528813467484320),(97,1121528813870399654),(98,1008902535140999201),(100,599232496454875282903123886106),(106,826974172819597133426425659462),(107,139104395952245),(110,1843375),(115,1094477526070411414),(121,133606166544550),(122,129757540212911),(128,1094495670227361986),(129,11142698173774585741350),(133,1080969470195408960),(138,1139514622124163105),(142,138554572750960),(143,15089733908563463725062),(147,34457485285851971472023562),(155,102265051635847),(157,56219515116004346255835161),(160,123709823795354),(161,16912957518),(162,1013416581336924317),(163,7674566196924947456136),(165,75263934305749616066535569),(168,8302034751046783672473),(171,238054401114138),(173,68010268631032906560807060),(194,869295894897623185),(203,8302034753245873905809),(208,1139535515060101308),(209,16107552880),(211,1342104577746755594),(212,2028404386284037923462673126735878),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(218,1080969468920078383),(219,14905419600110310195234),(220,873791246241448070),(221,1597608),(223,16107044911),(225,1085494517279613073),(226,10846928735012546469894),(227,40211114484129003370009701627025801248),(228,14362001441),(232,1121499123834757255),(239,71939609680754869359984774),(240,5608458770086332391440),(241,1035927981128999046),(243,8301971688555157856401),(244,1116992773347090489),(245,1116998270905163831),(246,1013416031379906705),(247,1139534415682797776),(248,931039717331005828323848421448),(258,8302034750497094869137),(262,5132056288353391080125960614551697),(263,1094496770006950035),(264,107212853870625),(268,102266259726474),(269,3367548648892260790728930442054176270729756678),(270,911198831170329078187952701488),(272,29233222134314316329596799643072931738253458063370),(276,824242854582894678),(277,11437233557518913232918),(279,11142342363015744405542),(280,12618117929805699014681),(281,12618009843414642122777),(283,8782872670736649928469865226829846),(286,1094496767792570446),(292,73450766941771153106346118),(298,614086269754220192650973413528),(309,12617998504),(310,7784922363703542890518),(314,1376400),(317,7302553929377092452842147573727270),(319,11289920813158069854226),(320,6957173539756478022558477596229657),(325,102266796662930),(326,133053390700723),(327,133053122240658),(328,9150688575524450263190),(332,76473745663680668939854011),(333,1089993717652512882),(334,1139534415347245250),(336,107215336972433),(342,1139547611231617193),(343,8965964399369407094918),(344,1094506113641406611),(345,19647258394225192691089440),(346,11806758442431200821280),(348,15168037003),(353,123617129618052973334986786),(357,1089968424253612064),(358,1080966725309087856),(360,11806208973589042167833),(362,132506654728361),(363,1000285777286411091199117246489),(366,68311208714765065155330182),(367,4543774792309250191219802957250696),(368,113643491678320666228826199),(369,9187550524177672118425),(370,12483190862),(374,107215269888033),(376,8356949515742184425547256006180889),(378,1121528812326477993),(379,9150454358654328242328),(383,1013431975908974737),(398,132502896558225),(400,2398342472748729868310),(402,123617277192009961460531234),(404,139100771704989),(405,102814740168782),(413,138550948593688),(416,12987052816778924843040),(420,8892402627796626956433),(421,594280736224077410239720456218),(437,14794739153262386675778),(446,3579060206902842753046),(447,309521583996816496009782427728),(449,74962256293718163119792297),(450,1139547609419481166),(451,133605830877331),(452,12027736550504451858438),(453,292766964819116057),(455,8929224051753341321418),(457,138550948839478),(458,15237537589268316872726),(459,1121528812326723753),(460,7627097208897392872371151748735037),(462,596759038323855109586077221024),(465,136128400686889749762659555718424179056646),(466,67103352950441142543122578),(467,1085494517749522601),(469,133606300901530),(470,8781514963127229661200),(474,9335169500118231785624),(475,864791193677381665),(476,1139534413803233425),(479,181424519471114),(482,455610297245877810543606251656),(486,13245271208861257801798),(488,307042076661072441721976324130),(489,122607359017039),(491,1094490718129545350),(494,1090001416851472589),(499,128108071297103),(501,9187518983037966016681),(503,9335137990867450216649),(511,299615645461932311582263738393),(512,616562149832817967101484728465),(514,138548666589208),(515,623991299897116723389880000594),(516,1085491219483205826),(517,1013426478418247825),(518,1080949679992610849),(519,3579064711049474424854),(520,105563317452833),(521,86447346691911527884062752),(524,8966126548199593877648),(527,2332724718724998253256490438705158),(528,155185875094005305429377127046687840534551),(529,1094501167717859475),(530,1522279351851835410),(532,1094492921246458006),(533,999917329071677587),(537,1094498968694907027),(539,1089988771796639890),(544,1396146124410372123),(546,1085491218274844825),(547,73449401720558669591036038),(548,42041297796418856933272514776873041942),(550,1035949974918717653),(551,8597196170325365694617),(554,8523400165938068603033),(555,1004403334030155945),(556,121506505072786),(557,76473708765680674348269762),(558,100617059246230),(565,9335174031209475530946),(567,76472823231884896062619681),(568,1121523315976364201),(570,16913031354),(572,1139532765609566362),(576,1441253589946695712),(577,9335169526510806311126),(581,299616552525258930575983132742),(582,76473561187231630662017200),(584,123314123386405014953541657),(585,869298094726185114),(586,12507248302631803830282),(589,1121515618656944322),(597,1022573837773095336522956595222),(599,133606166192275),(601,9334921792243121758353),(604,36574286124867380446691360),(607,614085967522769794793001386134),(608,614090803816416128957213229191),(609,1139544310683238557),(615,132503701938321),(617,123616834470152191827386402),(628,9297861653862831333457),(629,1040455773703315625),(635,121509458231453),(639,1139544312227045589),(640,68010268680575800996765841),(641,869298093518168209),(642,86447125029222773818875959),(645,1139532215182966941),(651,139101174456488),(652,93696068076206599713513494),(653,9335169527061702975682),(657,1089994819445997721),(658,616566986052618781477324857513),(659,138554573168861),(666,23757471843),(668,16242229475),(669,1139547057717338269),(670,206716307021912),(671,37480722217142522764345388),(672,1121528813870317752),(678,1396163716999208998),(680,105563586428961),(682,8781695141208057888977),(683,55616823422429918951276689),(685,8486502173637977514081),(690,8302034753795629719697),(691,1139516820946133137),(695,133605428486346),(696,12349530280),(697,9335142478520266137714),(698,134156727894231),(699,1080969473349779489),(704,72846082666519258004062241),(706,8929066404872709161106),(708,1094501717608333506),(709,8781690634857973473415),(713,1139547611231699154),(718,133606233923750),(721,12618117935304398225478),(722,1288077326143430681),(723,1116976278525190177),(724,139103389196443),(727,121510599155912),(728,1071983718196101225),(729,1139516821147566234),(730,12886081600),(731,8302034738949739716753),(735,16241942714),(736,299615645498780756036223762457),(738,130875001411683892525989920),(744,9334921798840191492220),(745,549706433878633453079281008662),(746,7158165463545855164550),(747,113950039937079084080103456),(750,1139547611231781084),(753,4543789635498434097596882393235481),(755,1860035030454779974),(760,126458267099283),(763,133603213631627),(764,7084252366119948566561),(765,4464630027627306311705),(766,4908939847756852115762222721335328),(768,8302007717352176820369),(769,127005405601927),(777,12618469216075332902937),(778,623996742166783320956839018631),(779,1950157048700657686),(780,1035933474257379361),(781,10200932376),(782,100616656593031),(783,133055873171542),(788,1139547061408858300),(789,92368641204257),(790,8929296090103308173426),(791,138555110105305),(793,34155991763778153507848224),(795,8892344075502973329561),(800,74962256325246109491781767),(801,849264650346164774728439889952),(802,279803768576604373966018437152),(806,614091710067986900375898898578),(811,224308694499386),(813,9335151509363584729282),(814,626456299680560257235109888134),(819,139104395927753),(820,64986551913254707258335368),(821,123155504037921),(822,133054934393002),(824,139103322112160),(833,614091709883496945490031198354),(834,4464580488031405129753),(835,14499438098204019736582),(836,163425615864559321056148537350),(837,11806461178467179749408),(838,2312442300355490579888528234397714),(839,14942159955973048975366),(840,15089733908562725388294),(841,1071957328373555345),(842,3449143),(843,1445717610041507888),(844,3514655),(845,3547439),(847,11806758476516061282336),(848,3449113),(849,3514649),(850,3547417),(851,8486502191785355919569),(852,9335115471767922434203),(853,188030850195478),(854,1004403333962997910),(855,3383583),(859,16912810099),(860,1121529913046376658),(861,455612715245090992391564951686),(862,1094496768799236243),(863,217711624732730),(864,14362673238),(865,219910647988282),(866,1040455772025577647),(867,16241524850),(868,9150404801458388541468),(869,1139543211440177346),(871,282270278373146871828672757766),(872,11031603344631304355874),(873,1139547611231740086),(874,7084207325725359611937),(875,1116998272918601785),(876,3481903),(877,1139547059998621724),(878,26599578134329822517215302),(879,132503433502889),(880,614085966046746482738434072614),(882,1139534413736312989),(883,842274297670353043),(884,1589801458478759958),(885,3579082725447983906838),(888,3547447),(889,8929309595404296142864),(890,1135039062660833455),(892,80273610948675),(894,12886327360),(898,3547457),(899,3187043),(900,1040455770481967273),(901,871582329921136333856434470944),(902,3187015),(903,14942313105852063088706),(904,15052993570294320398402),(905,3252579),(906,127006143799431),(907,3187019),(908,106390084357094681826557981),(909,3318091),(911,3285347),(912,9335147000266197999803),(914,1089988765218693143),(915,3514703),(917,1085468127255675049),(919,547234786147519752868272906376),(920,119311240405195),(922,103367622153040725921095702),(924,133056746307754),(925,1035945574924869696),(927,138555109474418),(930,100949475365906288218857546),(931,1035908187906162790),(933,8929070904622971764794),(934,1080944184179867760),(935,702641815480746012),(936,1135033562417520711),(938,133605092835482),(939,12618036865563303231567),(940,16175087821),(945,12550791334),(946,1094496770007195795),(947,133605830647955),(948,1116972981198831736),(950,34156139369260888915304480),(952,37783396393906147640672288),(953,10588976087196683132960),(954,12987052816778589241376),(956,139104597319885),(959,1819518576525467666),(961,1139516821147689113),(963,1094477526070583465),(964,139104933011672),(965,130857454854339),(968,11437526291493953937430),(969,1139540461721452699),(970,1466536),(971,11806208973589243494429),(972,1139543212379734217),(973,138550948528144),(974,36574286156395326617550880),(975,614090803521236657895920746552),(976,1401000),(977,8781695141208057913558),(981,9335169527061703000269),(982,871585959133831136440144814112),(999,684627416971264024),(1000,1121523315305160857),(1009,133053793386560),(1016,34155991763780352463994912),(1017,8597218688323234226386),(1024,133057081131067),(1027,1071952929924194439),(1032,279803768724178326555694850080),(1035,819735405792378934),(1037,837749804301860922),(1039,864771402066083904),(1040,11437274089914821189654),(1041,130881457249631660283265046),(1042,133605831188693),(1044,80273610948686),(1045,1425425),(1046,14315123807345938333762),(1048,15033761888),(1049,133605831123122),(1051,16175128798),(1053,6774572421017909044438524787998786),(1055,1040432681274515591),(1057,34155991763778151360233489),(1059,16912810108),(1061,133053390192754),(1064,9150404794861318774800),(1065,1540297598853333017),(1066,5030631862443314122602504318738464),(1067,75263602025642968384438417),(1068,1121496924475826326),(1069,16644178040),(1070,1121528812863496361),(1071,16241770610),(1072,106115489947808),(1073,626472924403076050965243756749),(1079,1823994136123162642),(1089,2039867),(1091,122607962996815),(1113,122060287795286),(1116,113643491624268673533354039),(1136,9187564047072457400489),(1137,6288255135660902064955986379276310),(1162,133605160050886),(1163,12550791217),(1164,139104395976912),(1165,12322934001327489499206),(1166,121510599205058),(1167,106115490054193),(1168,3383655),(1170,2398346976348357214230),(1171,9150621011627119288416),(1172,3088695),(1173,9150666047626010296409),(1175,130873119857255742324539417),(1176,3449209),(1177,3088705),(1178,15973343400),(1179,710654055225011278907630157849),(1180,8966158070098450612428),(1181,133606233923782),(1182,977399330331181209),(1183,3383599),(1184,1974487),(1186,1099011914909302966),(1187,36574286124865180886564896),(1188,1585320401054597185),(1189,13872496542763753201752),(1190,102265050751003),(1194,139101979762863),(1195,106393958137324113264050208),(1196,2535581007851665260734022372622370),(1197,3481959),(1198,100617260703894),(1199,15973843139),(1200,9150679567226287751366),(1202,34156139369251542462447686),(1203,16241278993),(1204,3547423),(1206,11142297321521979711530),(1207,828762948495417479),(1208,292764215570382873),(1209,74962256293718163119792294),(1210,11806425149669892284448),(1211,13208332681419566997542),(1212,999917328266371207),(1213,1080990361923018823),(1214,123158188392481),(1215,8965991420966902775942),(1216,139104395854000),(1217,999917328803635350),(1218,122060556353741),(1219,2629947),(1220,139104396050640),(1221,1013430875457847450),(1222,4612122915974116999197),(1223,9187564043226314105007),(1224,1139547611231568050),(1225,1139543212849643722),(1226,1139543761531543739),(1227,1121530463808848073),(1228,1139513522008596634),(1229,963850593868234838),(1230,3514721),(1231,123314123386407213708361757),(1232,132504171700392),(1233,3481935),(1234,1085473625417785504),(1235,8892344075504718160017),(1236,122060287959235),(1237,1134987379708313724),(1238,1008886590141939808),(1240,122058878435484),(1241,14899970243),(1242,3383607),(1243,36574286084320138514333728),(1244,1445703312900284454),(1245,1288077326546059289),(1246,26297162157928486757777430),(1247,2066283055127843782678),(1248,76472860102856146064785568),(1249,3449175),(1250,2810143),(1251,3247018808625516986390),(1252,3383639),(1253,1139543210836107409),(1254,1089950282312065105),(1255,3209985700644520198170),(1257,139103053611202),(1258,9150593984536427307062),(1259,2892119),(1260,9150593972441799458873),(1261,869297544836096124),(1262,1013431975707648145),(1263,1139547611231617208),(1264,15973753047),(1265,8966153571446625468610),(1266,1139516821147631770),(1268,29319845722916825407553568),(1269,1121529912307687559),(1270,122060556353675),(1271,1085490118025142441),(1272,122060220686486),(1273,106115288473654),(1275,132503165083793),(1276,127005875372207),(1277,3383631),(1278,29319698112943136233275424),(1279,102814672609341),(1281,65289853400915678606860424),(1282,2941271),(1283,851278747542053002),(1284,1044962119425318983),(1285,127005875364010),(1286,106115288473735),(1287,11275567132),(1288,130857387450534),(1289,1004405532986228875),(1290,842264399582412934),(1291,1071959527463968907),(1292,74962293218737005958398120),(1293,19949415999091713996111878),(1294,1035930179346415643),(1295,1094477526070108243),(1296,1085498366644265136),(1297,3481969),(1298,97318121644111),(1299,1139547061072363632),(1300,75264524606063576010268817),(1301,29319661151888348744646694),(1302,65289669010057027776749704),(1303,8929093423171267403890),(1304,8191345276106266869906),(1305,1693488165703065656),(1306,13872496542762679066649),(1307,1080966727188471920),(1308,1116976274834137143),(1309,71939646596776408078729384),(1310,4612122915974116933661),(1311,13872496542762075086873),(1312,13208332681418425950255),(1313,1400676665629884454),(1315,13872496541113814548536),(1316,16912449583),(1317,1121530462734917785),(1318,16107503728),(1319,684613669787197518),(1320,139104597450972),(1321,9335052415876587913410),(1322,999917328333758611),(1323,136355885498585),(1324,8966189603542111928454),(1325,19647258430258388293386262),(1326,76171182144840392332361862),(1327,139102985822317),(1328,1139547611231699126),(1329,123154966773807),(1330,132504238899374),(1331,999920077649698963),(1332,73450729886136376067539078),(1333,139096073543773),(1334,136355885326525),(1335,7121204408759574691976),(1337,7464719092241632526356994136080416),(1339,14899765402),(1340,1396163716999209010),(1341,62871669612204502599942280),(1342,1139544860908855483),(1343,1080969476101775534),(1344,1597487),(1345,36574286124867380379582496),(1346,3449191),(1347,1013431426757615810),(1348,999917328870465671),(1349,8191349782456284315798),(1351,56831271429370115310145690368423247906),(1352,1013429227600052418),(1353,1121520016837673154),(1354,123709890822338),(1355,13872496542762007986201),(1356,8302034753247350628509),(1358,122059885076619),(1360,133603750527158),(1361,8486326530506415587462),(1362,18438295717155610491568150),(1363,120959836307539),(1364,1116998272919207993),(1365,1067474072060125338),(1366,8301904116418536398876),(1367,1013431976446238880),(1368,74961702850856956909060248),(1370,1013431976714641568),(1371,139104060383445),(1372,122607359049807),(1375,3023201),(1376,1094496769738989718),(1377,139103120760986),(1378,299615645461891771489036132384),(1379,1094498969164882074),(1380,12986944727638752886809),(1381,139104597319868),(1382,136905573990569),(1383,999917328870744214),(1385,3247018815222586753046),(1386,1121513967376064598),(1387,138551350526011),(1388,9335119975917305544858),(1389,122059885224090),(1390,851278746333962378),(1391,1288077324331466777),(1392,1094498968359362743),(1393,8302034753246612430993),(1394,134156727935186),(1396,4888650045273050160963861810184224),(1397,96722588789153246367678496),(1398,123155772538913),(1400,29319698144468883111936022),(1401,1089974476467519658),(1402,123156577779745),(1403,1013429226861772953),(1405,1288061931168702486),(1406,1139540462862344349),(1407,85772108693537),(1408,139104194674893),(1409,102816284008602),(1410,1099011913835569335),(1411,105563586494497),(1412,1134992873239355453),(1413,9150422813657874776121),(1414,1544765462205054998),(1416,139104865443997),(1417,2066283061724913549334),(1418,36573843362462369485094944),(1419,1094502268303753416),(1420,100617193595030),(1421,4827785482278861670450123669446678),(1422,13873054991865252077593),(1423,1004414329884655786),(1424,13577312604388730871887),(1425,3247018808627060539418),(1426,9298276039463033012434),(1427,133606166577322),(1428,12987052816778052313120),(1429,282270278373169389826809610246),(1430,1117015865776078881),(1431,9150666030035837517881),(1432,869297544769020057),(1433,107215268880409),(1434,1121515617918664857),(1435,9335174030109091315790),(1436,16913252538),(1437,436896997308579865),(1438,1139516820946133145),(1439,1974494),(1440,13208413754460270772294),(1442,1121502421899804825),(1443,12214255663),(1445,3514711),(1446,75264192524140601371189414),(1447,4464548965583463874585),(1448,139104530301141),(1450,96718234826095207838384153),(1451,194065949999126),(1452,15906619595),(1453,1085484072456175761),(1454,76473598085223930349969590),(1455,100067235717174),(1457,106114751733904),(1458,15089733922307694616582),(1459,1071981519508463782),(1460,12483625075),(1461,126456320385126),(1462,5030631862445970881631764957560864),(1463,1121523865061089449),(1464,7158165463548002771082),(1465,96718677800160054364004384),(1466,1013431425616593053),(1467,7674534665130150518817),(1468,1288077325875019802),(1469,1892574),(1471,105562780590144),(1472,9187550532427432263849),(1473,105565599457344),(1475,102811921031217),(1476,1892567),(1477,15101214925),(1479,9335174031210750476482),(1480,100065222451254),(1481,9187577558973266985127),(1482,29319845722928921377816598),(1483,9335052415876789240002),(1484,1004398935513636999),(1485,12215189558),(1486,16643981359),(1487,15839518888),(1488,106115422830749),(1489,123157785501792),(1490,9150670557827942711496),(1491,999914579554689163),(1493,436896997980028953),(1494,133605831155925),(1495,1288059731944095769),(1496,116561857282242),(1497,1139540462862344379),(1499,130307027779789),(1500,1139540462862295197),(1502,8523395679382683443335),(1503,12214992950),(1504,532375879267571227156150378632),(1505,8302034751047320739985),(1506,103366643802266),(1507,1139532765811146906),(1508,133606166700245),(1509,105565599539264),(1510,849303339624973870246088081440),(1511,1544788004408262721),(1513,1085498363825406097),(1514,16912957541),(1515,1135013219238289532),(1516,123709823844512),(1517,106114214731921),(1518,1094478076094660755),(1519,157240564908054),(1520,12550742095),(1521,127243907148985244444270679),(1522,130857722790027),(1523,819717261098623030),(1524,9298253519815964197066),(1525,8966158070648139251906),(1526,73450582312183234219262006),(1527,827042477460455760500823244872),(1529,103366643761299),(1531,1067477921022230682),(1533,11806758423739503149088),(1534,132503165083823),(1535,9335169527061367455961),(1536,11806461196059701379097),(1537,134156727574675),(1538,8892402627248079315142),(1539,1085473625686147217),(1540,500916249596007452038377671161135122415682),(1541,1085498367919333575),(1542,139104395796656),(1543,8892402627796627103889),(1544,869290946692645017),(1545,4827785482278861670450123736801302),(1546,1008921229120831632),(1548,999918428382363802),(1549,2028448958170856153064497570004998),(1550,36572404390318332344270870),(1551,1504253408134668358),(1552,873796744135131270),(1553,7261830577983853547571568783458310),(1554,8296332496021207130562548075782162),(1555,15054083459546891345990),(1556,8966135548799832473746),(1557,8486502191235264069766),(1558,1022423230030520473),(1559,133605831139506),(1560,1949911),(1561,8966135551548611543186),(1562,1085473625417654417),(1563,105562780581921),(1564,12323911273100780077126),(1565,923349534779777160),(1566,1040432681274695830),(1567,8781523973630522900614),(1569,8154397742012795330696),(1570,132506386440369),(1571,4868332960049155393053252580393007),(1572,299610809352780439751368302624),(1573,7674638254519522304135),(1575,133605092466827),(1576,123158188490785),(1577,138552827338838),(1578,1049460773398061206),(1579,8892348568106947690634),(1580,65289927079803932852248712),(1581,122060556165259),(1582,8929224048454000656530),(1583,130857051963560),(1584,134706416558269),(1586,123158188458017),(1587,13023667059206975127574),(1588,9335065932723790733506),(1590,8486511180284925698087),(1591,76473524208156399027896474),(1592,1121502421430042769),(1594,12483428410),(1595,1179695),(1597,13577312602188029632529),(1598,1540279456911474743),(1599,139104396050608),(1600,1425487),(1601,123155772473377),(1602,102265051004955),(1603,1080966175620202523),(1604,138553499009120),(1605,12987070831177165439005),(1606,1425552),(1608,12550733978),(1609,12885426223),(1610,12282175623),(1611,8929021365024385925136),(1612,138555109621880),(1614,7158205993745558921362),(1615,12483625018),(1616,130853696299176),(1617,12886278208),(1618,127005338452137),(1619,1135043461848514738),(1620,12550799535),(1621,12483190831),(1622,11677589521),(1623,999910180568653971),(1624,1071983720075542696),(1626,8486466149785069477952),(1629,65289410570967669760229511),(1630,130854300278953),(1631,133605160050823),(1632,11812593803),(1633,1035929631335964806),(1635,12986944725439192760337),(1637,819734302320672815),(1640,6493974575657780330632),(1643,7674638261117061898385),(1644,124258371461295),(1645,102816082485383),(1646,1071959528067948713),(1647,1135012669683630113),(1649,80273610948655),(1652,1288082823701569558),(1653,139104395690160),(1654,122060555919499),(1655,12987016787981905813536),(1656,13577348635934797389872),(1658,139100771664029),(1661,103375628089502813068115986),(1662,9335174003719671251113),(1663,72846082666534655126831298),(1665,139104597450940),(1667,999920077649698973),(1672,9150548933144977547322),(1673,9150548930945954291766),(1674,103366643605651),(1675,1071980969685639307),(1676,1117015863091470423),(1677,1135030261869674529),(1678,15827815375333176762400),(1679,131955691233424),(1680,1117015867252736089),(1681,963853889651286094),(1683,8929233021562488823895),(1685,1818799),(1686,16912957608),(1687,16913416378),(1688,124806986326186),(1689,7158178969948368552070),(1690,130857521504425),(1691,1139543212044009646),(1692,8560298174177856389209),(1693,122056126210131),(1695,1080963972637270070),(1696,869294795520090166),(1697,1013416579524960410),(1699,12987016787981637378080),(1700,1008925627905581208),(1701,108207642298418145547575394),(1702,1134986279256858705),(1703,702640713217220636),(1704,130853696299047),(1705,108207642298418145547575366),(1706,1135033558256771143),(1707,74962293209700666021634215),(1708,15101255855),(1709,74962256325246109491724454),(1710,139104395976872),(1711,9298276032309361516649),(1713,16912957487),(1714,1071986468854382766),(1716,9150675058121249792105),(1717,8855473083357954695207),(1718,16644374648),(1720,819740354534367366),(1721,1860019085119848470),(1724,9335174024610325127337),(1725,1139543212044017839),(1726,73450729886136926427553966),(1727,1859752),(1728,1376423),(1729,14966702233),(1731,13872496542763753201720),(1732,5608458783280471924752),(1733,999920077112828061),(1734,4169256924873861939225),(1735,1818703),(1738,1094477526137757831),(1739,101167352053910),(1740,101167352045703),(1741,7674768860558251925640),(1743,136903225057464),(1746,138548129792079),(1750,1040432681274720431),(1751,127005942538390),(1754,1022438075786420378),(1756,1013416031379914905),(1759,136904432885943),(1760,122608969900166),(1761,133605092581515),(1762,11275534360),(1763,824254950418882710),(1764,136351925117048),(1765,824256599820517514),(1766,111611772813446),(1767,92369446961185),(1768,92368775757902),(1769,1376334),(1770,1035927975088218151),(1773,1008906376451637281),(1774,139104396001450),(1775,139104932995265),(1776,1139544861982597307),(1777,132502963740840),(1779,117659959230487),(1781,1139543210299244732),(1783,16241721458),(1784,9150620988537844391975),(1785,133605092442262),(1786,133605092892873),(1788,12550758479),(1789,12550791337),(1790,15033172015),(1791,11806425149670160719904),(1793,626472924513693461712236642456),(1794,15033811040),(1796,1035911484024561697),(1797,869298093920878737),(1798,138555110088899),(1800,133055068422323),(1801,9150688561780017922200),(1802,108202661326189092844003375),(1808,92369178075169),(1809,127006143865007),(1810,102264246001680),(1811,16376553667),(1812,85772108308513),(1813,14965981262),(1814,1292580927314640918),(1818,1396207697397170198),(1819,102264782872600),(1821,16175055023),(1823,86445058993886516537311264),(1825,1139543212379472041),(1826,1134992874514653262),(1827,9150675054829426393177),(1829,34730016632954332886450009156426498184),(1833,9298122867041077305433),(1834,36723858606824665919647665611294736520),(1836,1134992876326101017),(1837,1121502421430018193),(1838,869295894964707473),(1839,1080949682677350433),(1840,8302034738949941043345),(1842,7158178974346951868550),(1843,8265105217604838694970),(1845,1013431975908999325),(1847,138553901662310),(1848,9298167937122211668057),(1849,138554572169328),(1850,138555109081203),(1852,126453501706319),(1853,131951059927119),(1855,15435874351),(1857,131953878524016),(1858,9150666047630171045977),(1859,136351925076083),(1861,1585329197751664657),(1862,4827693862928411581504646276071558),(1864,8966189594743468843147),(1866,106394400863691529234612256),(1867,299615645461891771488432029721),(1869,16175169731),(1870,58034047809302028981575737),(1871,554660008826812765283393036424),(1872,999920077314154653),(1874,931005871429744064899861381174),(1875,12986944724889504055321),(1876,102266796138550),(1877,1089956879381520411),(1879,16242163826),(1880,1139532765072941213),(1883,139104395853993),(1884,14899691578),(1885,14899691635),(1886,16242163898),(1887,9335065933272942092441),(1888,911198831244116011604052148272),(1889,7627032798534148470356282938957846),(1891,7674750846158937096327),(1892,62871263855890825760309384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575691 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217c43c829b1d79 0xe6c1b5424d85f6 0x14d47608b4107ee 0x1df43c0870709a6) (w 0x18ec05d84430ef6 0x24844988a230c7e 0xd0c37d86ff0e02 0x23ec461883d0592)) (q (w 0xfde4878d691206 0x1dec38385351a95 0x172c4988a850176 0x144c75e46b190be) (w 0x30e237bc38111ce 0x2d041e6836b0742 0x1c6c38385350dee 0x110c3bf877b0efa))) (q (q (w 0x23ec461863b0176 0x354c42f40bb8e46 0x35a442f85cb0dee 0x200448482cb1106) (w 0x248417d890311b2 0xbec35880bb0f0a 0x236448182cb0ca6 0x24244418d69121e)) (q (w 0x32413c82731002 0x2d437285048177 0x25a44ce8d4711e2 0x2ec31f878f0f1a) (w 0x35a41658911118a 0x9cc1fb88a7121e 0x236444180c905fa 0x2d632988011212)))) (q (q (q (w 0xd543f481950d8d 0x229c05a82bf059e 0x2424329827307ee 0x243c46c82cb1002) (w 0x93406482fd1106 0x144c3928878816b 0x2d205dc85f0536 0x2de443c823b03b2)) (q (w 0x3a5205ac2cb10be 0x1abc39e80331c8e 0x23c433f845f016a 0x224440089090a1e) (w 0x217c10482130c3e 0x217c6528dee816b 0x19fc316885e8193 0x2ae42f28908849b))) (q (q (w 0xef423e87450c9e 0x16ac07a890f1646 0x240c29c87350702 0x270c4d1824d0192) (w 0x58446c86b30d6a 0x217c14d80bb10f2 0x2d428788f10cfe 0x121c42540c98c3e)) (q (w 0x1dc37940f59a8e 0x2ec0b0424d90be 0x2422139c74912d2 0x9cc46c824d01ea) (w 0x2d4064851311ce 0x28ba05ac50f11e2 0x5d43f488a7192e 0x217c0b1817102ee))))) (q (q (q (q (w 0xc1460e890e8193 0x21e444880330602 0x229c42f829b1952 0x32405a8189145e) (w 0x2d40af850f11e2 0x1f1428788f10192 0x484654889081eb 0x2d442f80f51016)) (q (w 0x259c28788f10192 0x1f1412c8dee81eb 0x93642f88d900ee 0xc043a540f581ea) (w 0x9ce18d811b10be 0x2242093c051024d 0x15cc45342cb9d56 0x71c4058073139a))) (q (q (w 0x2f144488121060a 0x21e447388d91a4e 0x217c113829b0a26 0x23c406480b50236) (w 0x9cc07a87e90a1e 0x143c47880c9016a 0xcc1388b02838f 0x21e406582c714b6)) (q (w 0x2d408d885f08ae 0x1fa428788f10192 0x9366f7824d01ea 0x242443c809d054d) (w 0x26d449886a1133a 0x1c0c2fe829b0176 0xb6c24b86fb0dfe 0x9344878c01169e)))) (q (q (q (w 0x32442f88fb1186 0x3d43f4850f11e2 0xb2a04ec1c70636 0x274453832f0666) (w 0x23c406480b5038e 0x236204ecd2f0a1e 0x3abc6f7809d17c2 0x2d60c58c10813b)) (q (w 0xe245f78001077d 0x20b441d870d0e2e 0x2ca424784e71812 0x288c4ce85210a3e) (w 0x1bec380870313f6 0x29c649400187f6 0x29c71187e28177 0x328a064c0a7109a))) (q (q (w 0x29c2ce89f903fe 0x29c42680c903b2 0x36b45fe89f88193 0x71e2e48a5881eb) (w 0x2a520ffca1b02c1 0x141c295424d9bea 0x18ec19f85e084e7 0x14446c787dc8537)) (q (w 0x199c55b84bc8597 0x1d645f542fd8b72 0x3cc04e433f8a6e 0xdae530809c81e7) (w 0x2721c4c1770fc1 0x98c71043a1985e 0xfde0b1833306a6 0xbdc221ce5b1c41)))))) (q (q (q (q (q (w 0xe243eb8163014e 0xcb419d44578fc2 0xe243eb83f708ae 0x1f84714866b0fc2) (w 0x32a412b851687ef 0xd9c1b18cd888af 0x141638a81b0891f 0x15ce31e892914f1)) (q (w 0x377c05386d30531 0x13c427e819c8533 0x218428b8cfd04c6 0xcbc14c80a715e6) (w 0x4c4287819c8bcb 0x2ecc1898599071e 0x2bcc4308a7d0c4e 0x98c1978299014e))) (q (q (w 0x17f62f2851719fa 0x17f4708830f1555 0xa642f28bb315e6 0x2eca14cc32f014e) (w 0xc3e0538a7d16ba 0xbda2f2c4571919 0xcbc05385e50336 0x29c17b45fd8532)) (q (w 0x18b614c832f0c3f 0x23b447785630dc1 0x379a31dc8f318da 0xd44b646b1814e) (w 0x16cc34382090d3a 0x26fc08d805100ea 0x119404f839f003e 0x2d2c07b80f908ce)))) (q (q (q (w 0x1bb437786d90d46 0x21c43f082cf0552 0x31b4476882f116a 0x18b4025816311e6) (w 0x13c2fe82991a42 0xd63588457014e 0x47c4ce899f0a39 0x15a415489bf0dde)) (q (w 0x1a1416780810ffe 0x22b441388d3031e 0x37543dc88d511b6 0x3484316804b02c6) (w 0x29c02785fd0532 0x1d401a86b108ae 0x115c64084570096 0xd622b804b0c36))) (q (q (w 0x115c04fcb470095 0x2bc201ac0a7006a 0x21b21cfc38107fa 0x29c4248085014e) (w 0x1bc4471456988ae 0xdec233873712d2 0x2bcc31485970ab2 0x7d410185c90b3a)) (q (w 0xcbc131834f057e 0x34846f38517014e 0x29c14c804f0336 0x31dc0b18569006a) (w 0x187a01ac4570096 0xd619780350532 0x1e0c1a881950bc9 0xb2a01ac035065e))))) (q (q (q (q (w 0x502101cde70196 0x183c04e429989e2 0x143c27889b28ab3 0x17963c588bc8ad3) (w 0xe7613484150739 0x332a2fec9910139 0x183e053886d1a82 0x512316cdfb1ad9)) (q (w 0x108c04e46878326 0x1a7625186008847 0x15440b1850f1cc1 0x1b1e62886b1960e) (w 0x154444c83b915ad 0x1a72370cc51160e 0x1a7622f85111166 0x2c1c62882ed0c01))) (q (q (w 0x79a372c1630aa2 0x1b9425682ed0816 0x3144583855102c6 0x47c1be899e895b) (w 0x1082372c08302be 0x31c35689a10216 0x226444b881d0bde 0x1ab644d8513113a)) (q (w 0x1ecc08584cf10fd 0x271c03b8af10242 0x1fe444d873b0d5a 0x12b4289889f113a) (w 0x14c06488a30096 0x19fc1718ca28d5b 0x122445487d70006 0x1cea171c47d090e)))) (q (q (q (w 0x4844e3837b1276 0x19fc69a8dfb10fe 0x1bf46518513113a 0x1fe4356886701b6) (w 0xb8c2568513113a 0x143c289889d113e 0x125624a8cfa85c7 0x145471484430cd5)) (q (w 0x1ab612e8b448887 0x1bb633f82591269 0x1e92370c6e110fd 0x2a5a379c17302de) (w 0x1cdc3c78853143e 0x1bde04e8285125e 0x272217c42f0139 0x181c04e46098c12))) (q (q (w 0x182e305809c8c0f 0x272306c60d0139 0x25fc04e45378a6e 0x1816302809c8e03) (w 0xa3a2ffc5ff0139 0x188404e428f8bde 0x1896312809c8c43 0x10da216c42d0139)) (q (w 0x10d404e44378bde 0xa16142809c886b 0x272146c5ef0519 0xa2404e46238c46) (w 0xa1e143809c8513 0x14e2383c7550139 0x17bc52b45398bde 0x1c56570809c8e1b))))))) (q (q (q (q (q (q (w 0x27238bcac70139 0x177404e471b964a 0x13fe27f809c8bbb 0x272392c93b0139) (w 0x20cc04e474b904a 0x1dee5a8809c8eab 0x2723bec9150139 0x17bc1c7446b88d6)) (q (w 0x1dfe2f78994871f 0x116a35ec6bd0139 0x17bc5ff445b8bde 0x1e0e2f787aa8f03) (w 0x2723c5c9610139 0x2f2404e478d975a 0x1c86390809c8f57 0x272107c20f0139))) (q (q (w 0x2fa404e47c59866 0x1fa6637809c8fc7 0x31823fccbed0139 0x2f7404e48018bde) (w 0x204e653809c9017 0x272412cb170139 0x15d404e482d997e 0x20be6be809c8aeb)) (q (w 0x272419cd950139 0x17bc314483b9c1a 0x20f6582809c8c53 0x272425cc290139) (w 0x2e3c04e484d9b86 0xeae1d5809c90bf 0x27243ccdf50139 0x17bc39c48839be6)))) (q (q (q (w 0x22464ef809c8e73 0x272369c6d30139 0x1d9404e48a7964e 0x22f62f78af28ecb) (w 0x272461c9450139 0x17bc14842498492 0x2316572809c8523 0x27246cc5ef1a5d)) (q (w 0x29a404e48e393c6 0xe1e1c3809c91cf 0x2721eec5ef07b9 0x17bc72348f19d22) (w 0x1d9e3b3809c91f7 0x2722b7c56f0139 0x2a8404e49039272 0x16602c809c9213))) (q (q (w 0x2722c9c5930139 0x167404e490f9c4e 0x8f611e809c8b3b 0x272073c0e70139) (w 0x17bc33642af855e 0x16162f785848cdb 0x272488c9eb0139 0xf5c04e42b18562)) (q (w 0x1ae635c809c87af 0x27248ac5ef18b9 0x40404e40938126 0xab6156809c8203) (w 0x27205cc0b90139 0x10cc04e4923989e 0x24a6601809c8867 0x2722dfc5ef0b7d))))) (q (q (q (q (w 0x130c04e47878f0e 0x12be257809c8987 0x2722c4c5890139 0x17bc29146838d06) (w 0x1e263c4809c8a47 0x272223c4470139 0x2b0404e45f78bee 0x10a6214809c925b)) (q (w 0x384220cc4190139 0x185404e492f8bde 0x1936326809c8c2b 0x27228dc5ef0a35) (w 0x93404e41c7838e 0xcfe19f809c849b 0x272187c5ef061d 0x21443d9409d85c6))) (q (q (w 0x15962b2819685c7 0x17be4058d330629 0x61249cc259001d 0xfec4fe4185832a) (w 0x250e328887c9277 0x2516435849b09f2 0x2aa4408869f0095 0x247c3f8494f90ce)) (q (w 0x21d47528563057e 0x21b44a7832f16f6 0x13e436584a710ee 0x144c382893113a6) (w 0x137c28e87490e82 0x31a4438887b08fa 0x174443347f190d6 0x58c0be81830fa6)))) (q (q (q (w 0x196463488710fe2 0x1fd44a2894310d6 0x250c3868a7c8fe3 0x24f248fc7f10e1b) (w 0x194443e886b12aa 0x21c4000886c928b 0x146c14e869f10ee 0x117c435886910e6)) (q (w 0x5a4328887d10f6 0x219c4a281e90fea 0x255443e4001923e 0x21ac000849b0ca2) (w 0x126c289877e8003 0x250a28dc94310d6 0x21ac24f849908b6 0x1b2c43b445b8a36))) (q (q (w 0x21ac49e87d31d2e 0x247e433887b08fa 0x92c2b18be70c65 0x21f448f878310ee) (w 0x1c3443381830ca2 0x2e2443a845b10e2 0x4025851b10f6 0x3aa43fa847d0fe2)) (q (w 0x401a8ea88003 0x1454000848288b7 0x1b2c2e188628a37 0x137c43588770a36) (w 0x146e23e852107e6 0x11f428d8d4710d9 0xc9c2b6853e8a37 0x2e1c1a285e10bbe)))))) (q (q (q (q (q (w 0x120c43b886d07f6 0x145432c886910f6 0xc9e01a886709c6 0x120e1fd8b8714e5) (w 0xddc1e08525071d 0x21dc36583970b76 0xc9c5cd886d0906 0x288c432803510ce)) (q (w 0x1d243a187050caa 0x137c000886b0a36 0xc9e3fa816b0fea 0x2fcc43a81350a09) (w 0xc6c2b18311178a 0x288c43589e90bc2 0x84c23e851d0e86 0xfec042804b122e))) (q (q (w 0x1b2c59a887710f6 0x219c0c18ea910d6 0xc463fa832708b6 0xddc1e084f9071d) (w 0x2f8408d8c9086ef 0xc443e9838f95be 0x40278ea912aa 0x60c28e874912d2)) (q (w 0x11f43fa845b10ce 0x21b4640886d064e 0xc9e1dc87ae8623 0x21c443585231bcd) (w 0x5021cbc0010622 0x24dc224841d17be 0xd44338aa902f6 0x21ec278804f1d52)))) (q (q (q (w 0x1e041ee8af70fa6 0x13c43fa847d10d6 0x418888710a1e 0xddc549417b872e) (w 0xc44438850f02f6 0x64a1800110d6 0x2a4c75d83dd1771 0x4283886b0942)) (q (w 0x5ee328887d0a1e 0x2f1c21b80b7062d 0x362c14e8d070b32 0x3aec3c083310262) (w 0x21ac0bd850f0a0e 0x6328887d0002 0x105a0bdc14d0119 0xde408084990d96))) (q (q (w 0xc462b7887907b2 0x5f41bbc4fd0fe9 0x5f4278887082fb 0xc9c438417d8fa6) (w 0xc9e435816b02ce 0xd420bec37702fa 0x376c433833313e6 0xdde43583b902c6)) (q (w 0xc9e1bb83270fe9 0xc9c3e981650fe9 0xccc106867886ef 0x21c4433850f13ba) (w 0x1f4c1bb817102de 0x5f40b1886b064e 0x2bdc086815a841b 0x21c45ec83510a1e))))) (q (q (q (q (w 0x5b40ba83330fa6 0x5f40b1886b076e 0x2122086c20d0f5e 0x2e6c6dc8c110c1e) (w 0x1f4c438886713e6 0x1fd40bc818102fe 0x58c10687af021a 0x56e2878196821b)) (q (w 0x59c3e988710f5e 0x1fd4435816502d6 0x1fd40b5887082f3 0x21ac48e860082fb) (w 0x1f4c0b387af02c6 0x1ebc0bc81e702ca 0x21ac0b287d302ce 0x5e63fa816302fa))) (q (q (w 0x5f657b872f0a61 0x5fe6ed8d4110cd 0x5fa0c0cddb10cd 0x23c04a806b02fa) (w 0x5f60bc816310d6 0x58c6ed835510cd 0x280c205408b8116 0x21ac1f2808b15ee)) (q (w 0x5fa045c17902c6 0x5f4045808d0b6e 0x22e0bc816310d6 0x27cc43385b71bb5) (w 0x22e045817910d6 0x2efc04580411735 0x58c6088b9a8117 0x143c04580030302)))) (q (q (q (w 0x5bc433408b8116 0xe4a0bec08b0fa6 0x434435817d0d0e 0x5c4438410d82f2) (w 0x22e086808b0fa6 0x4364338aa90441 0x341a0bcc1910a01 0x5e4205844b123a)) (q (w 0x3a920bec86b0a1e 0x219c55483431266 0x130c18d83330f56 0x102c43b817d0726) (w 0x16dc689808b082a 0x410281910296 0x39ac435850f02f2 0x2bda000c1910a1e))) (q (q (w 0x2a6417b867b0b7a 0x141c28781930666 0x3afc1f1867a82fb 0x2efa0bfc50f0662) (w 0x14dc37a40018002 0x63c19684928303 0x79e08d8aa6831f 0x3012106c51308e5)) (q (w 0xb2403142f79816 0x31fc6228d3680c7 0x4436a88b6864f 0x545e043778016) (w 0xede175800e872f 0xf664d6816b0e9d 0xf764d68175002d 0xf8e27e84f115d9)))))))) (q (q (q (q (q (q (q (w 0xf6221bc6550fed 0xf660058011002a 0x2e8a224c6590ba1 0x10dc0b1844902d6) (w 0x13c462881630892 0xa6423743e387c6 0x37fc1258696886f 0x14cc30885748897)) (q (w 0xdec43a8b411296 0x1a0a22dc77d1206 0x182c6f08677015e 0x252c3b686110b5a) (w 0x3a944368aa90ac6 0x116c2c4893d10ea 0x10bc54583ef10ee 0x21ac4e984f509f2))) (q (q (w 0x1d04498873d1242 0x21ec04584df0a3a 0x28421f875688b7 0x220a21fc9c907f6) (w 0x11be1d08767015e 0x27dc04844738f8a 0xfec1fe88770f5e 0x2edc3548ada8907)) (q (w 0x1284548871b09de 0x1e341d0842f0a26 0x15bc5ac867a8927 0x11cc26b83a10616) (w 0x322a24cc42f0a26 0x46c24c887d16ae 0x22c68384d70fea 0x10bc289847b018e)))) (q (q (q (w 0x1df4249887108fa 0x205a24cc86b08e6 0x2b6c24d882d153a 0xa24217851310d6) (w 0x67a250c4730742 0x2efc04780911a82 0x584063847b0056 0x147439e86af0116)) (q (w 0xfa4416891108fa 0x4d428687f907c2 0x1c6c250811b0262 0x11cc21785130116) (w 0x23e3a584df0a2a 0x13e43a481571515 0x124c438808f0a3a 0x4d43fc882d08fa))) (q (q (w 0x10bc289886b0116 0x116a047c4df08e6 0x21c4289882d08fa 0x1d2c250871b09e2) (w 0x21343264157885e 0xa242508157102e 0x23a0abc4730742 0x27f2047c1570236)) (q (w 0x21b443883df0906 0x1e34249873106f2 0x20b41c6802b08fa 0xef409a837b0ff2) (w 0x23c2b784d70932 0x21ac04583a108e6 0x27a047c42f0a26 0x10bc0abca890ec6))))) (q (q (q (q (w 0x2e9443b43a18a26 0x126c4fe83f307f6 0x238c1e0859510e2 0xdec1c6839110da) (w 0x144c435808b08f6 0x15bc1de808f085e 0xe4a1efc82d08fa 0x21b46a388770d96)) (q (w 0x11f42b7886b0782 0x28c40008871105a 0x584357873d000e 0xf7c063808b0742) (w 0x144c21784d70236 0xea42298bb08743 0x2cc23d892d0c16 0x17c1d08817015a))) (q (q (w 0x144c435856f09ae 0x55c0d9405f885e 0x1c1c1c986bd026a 0x10bc28989d30b5e) (w 0x55e435805f011e 0x114409c845b0a19 0x11f44358a8710e2 0x17c0ab8373094a)) (q (w 0xdfc43a41398a26 0x1fd427e887d0b12 0x21c41fd84df0272 0x11f4436886b150e) (w 0x129443d805f06e6 0x116c1c9413982ae 0x11f44358a8710e2 0x144c02f8157094a)))) (q (q (q (w 0x4e609c887682af 0x1443d78c0f0219 0x31c3e9816100ee 0xeac441849b127a) (w 0x205443984cb07b6 0x25a4382891d10d2 0x21c428e87490d4a 0x11f4045886b150e)) (q (w 0x170c436805f09be 0x2f4c424410d8272 0x1dc54487af168e 0x43435e8ba70366) (w 0x21b409c85c302ae 0x436047842f0a26 0x13c44c4870b10e1 0x1abc39e865310fa))) (q (q (w 0x248c43287f515f6 0x22c0568817153a 0x31c416805f09be 0x1a9c3f9886d125a) (w 0x144c086808f0a6e 0x1a442484139885e 0x14741fa808300fa 0x1abc4d1873d07e2)) (q (w 0x13f41c941578d6a 0x111c4328afb0fea 0x21cc0ab80851092 0x137c0458869102a) (w 0x21b4063837b00be 0x1f4c04c83bd0efa 0xf1c04781b301c2 0x24b443581390e0e)))))) (q (q (q (q (q (w 0x23e086882d0a26 0x21442484470725 0xf1c047887109e2 0x17c43581390e0e) (w 0x17e436810d105a 0x23e43585651721 0x275204fc5cb013d 0x2054210810d8066)) (q (w 0x17c027808b10d2 0x179a09cc3fb0a2a 0x33bc1b5873d13aa 0xda41e587e3084a) (w 0x1c7439683bf0792 0x246c61283bd00aa 0x13c0458869102a 0xfec2e7851500be))) (q (q (w 0x4346a340558a6e 0x21d402a89fb0e7a 0x145402f808b0272 0x15040fa8b9a80ab) (w 0x36460d40c38186 0x1e6443e410d81a6 0x43421c84e106f2 0x2ca429083cf07e6)) (q (w 0x21a440a88730682 0x17c027886b0116 0xde2086c5370eb2 0x1d642dc877b05ee) (w 0xdd441241398a6e 0x4e431c871b0ac2 0x118c20e88c50c22 0x1cf43a089c91262)))) (q (q (q (w 0x30c43d89d5021a 0x13c4358537067e 0x265a061c51500be 0x16e442f86210cce) (w 0x1ebc1308b5e821b 0x10841f983fd1302 0x21d41c9810d13aa 0x145402a88770186)) (q (w 0x21ac0458869102a 0x17c02780d3013e 0x21c4287808e80ab 0x15602f8de700aa) (w 0x23e28784f1089d 0x231430484350515 0x21c41fd879d0c22 0x1b4c43d878b011e))) (q (q (w 0x379c04588770726 0x1c942b0853708c2 0x17c027838110ea 0x1d52047c05506f6) (w 0x1d642bc83790f2a 0x3cc39281f9011e 0xdec1c088750a6e 0x17c027886b00aa)) (q (w 0x23e69a893480ab 0x19fc1b6858d0bc9 0x284410a8c3e813f 0xf601e810e8187) (w 0x3220abcd2311a1 0x7843de428b80a6 0xb9c6df8cb083c3 0x69e10f81a685ef))))) (q (q (q (q (w 0xcfe28784f31a0d 0xee21b4c32d06a5 0x5407743738ad2 0x143c17f437f8016) (w 0xe8636a89ac85ff 0x244a1d4c52f18c9 0x2f3c23243ab9ce2 0xf260b887d4877f)) (q (w 0x154c4de82710c11 0x32321e5c1bd06f6 0x62c00783db9822 0xf7c1318ec887bf) (w 0x1a40978e4b001e 0x3fc0848107127a 0x3b40c580f10022 0xd52034c0a7000a))) (q (q (w 0x4140c580ff83fa 0x3c053800501da 0x4141db8118820b 0x29c00280ed0316) (w 0x140c5b1406980d2 0x3f40c5834d001e 0x29c00280ed00d2 0x3b40c583da81fb)) (q (w 0x29bc00780a7000a 0x3ec07e800f029a 0x14076818b00d2 0xbac4d24069814e) (w 0x3f624d83a481f7 0x2792082c0cf0f21 0x36c190410784e2 0xe8c07c410982d2)))) (q (q (q (w 0xd1a097c3cf01ee 0x4bc35187030456 0x209c03d8081058e 0x58444d88ad11a6) (w 0x26d435780cb010a 0x1aaa0a6c51d0a42 0x182a0fec8b101b6 0x2d46f1422b94da)) (q (w 0x1aaa190c25f016b 0xb544d0434d8a26 0x21442743a386ae 0xe8e45683a3079f) (w 0x1a2c11f831b19d5 0x18a1edc2c9068e 0x158418d850b01ae 0x16e42f48ceb181a))) (q (q (w 0x97c1a3889680c7 0xfcc2b085ed047e 0x1cf43c285210c7e 0x118c39b89c90e0a) (w 0xf7e1ae8359090e 0xfcc2b083490f69 0x256c1f8854500ee 0x36c35587331346)) (q (w 0x22c41af835b06b2 0x232a1a4c3a31176 0x1d8c4c488810ca6 0x15140de83f30ac2) (w 0x268c4ad83f10a96 0xd7c1ad83590e66 0x170c1a488ac8747 0xfa601988c68693))))))) (q (q (q (q (q (q (w 0xd262e18c310691 0x109642780851159 0xee43ec43498692 0x5bc223c7b5116a) (w 0x113e1ab817302ee 0x168a228cc310069 0x7f222dc35d06b2 0xcc4638b41140a)) (q (w 0xd2445f835f06b2 0x13c4548810088c3 0x1c9c48d88b51716 0x2d04230875b085e) (w 0xcc32988c71196 0xd6c1ac88810caa 0x22fc45d835f06ae 0x1092230c8ad0692))) (q (q (w 0x172c61844839ab2 0x124e3b184248923 0x1c8c542854b037a 0xd6424188b51236) (w 0x22fc45d835f06b6 0x120e23088ad0692 0x120e2418b4b03f9 0x152c0de849308c1)) (q (w 0xd641af84830eb6 0x246c22344619176 0x8dc4d182c700ee 0x36c22787370e66) (w 0x22c422b889703fa 0x22fc1ab835b06b2 0x109423085cd0692 0x194446584611712)))) (q (q (q (w 0x109432a88810426 0x36046ad4237915a 0x60410986d30e12 0x7ba223c5370b9a) (w 0xfc445a83f30a1e 0x22b41ad83591236 0x7f42c487331346 0x194c46584731602)) (q (w 0xd5c29b84471102 0x17341a488bf0546 0x7be2308237084a 0x33fa0fec0dd0849) (w 0xdd428784f10cce 0x231c0638858846f 0x122424386ab0fb2 0xfec39186dd1386))) (q (q (w 0xd741ad83591236 0x22b445881ef10d2 0x22d40f78869050a 0x121c1f4434983fa) (w 0xd6c1ac83fb0dba 0x22d41a488ad06ba 0xd2645f88b103fa 0x11c437c83c718bd)) (q (w 0x2ef42e48537070e 0x7bc434842f0a26 0x220467487fa86af 0x1be406385f71246) (w 0x144c0fe88b51856 0x7bc43485f1085e 0x1f640c3893a86eb 0xd64416891108fa))))) (q (q (q (q (w 0x21a4053889706b6 0xd240fe88b503de 0xdd41a44187917e 0x22d448d872912d2) (w 0xd6445f835b03fa 0x61e1a48357030e 0x1be442683c7114d 0x22ec5de8537070e)) (q (w 0x2a140c388c71682 0xd6c1ac891b0e46 0x22d40f7886906be 0x10bc28988bf03fa) (w 0x25040c3c8ad0692 0xd5e59f81868693 0xd7e2d5872b1afd 0x21a41af89ef0f41))) (q (q (w 0x263a1afc67f03de 0xa1c37c43758a6e 0x1f64174885912de 0x118c3558489018e) (w 0xd7c45d83c70746 0x22b41ae835906ea 0x7bc4348357084a 0x22c40c381fd116a)) (q (w 0x171c1ef43578692 0x22ec1d188ac86bb 0x61c1ae82bf01ea 0xd24458845b02ee) (w 0x29c44b81fd116a 0x3d621281ef10d2 0x3d607a8357118d 0x22b428983a30d55)))) (q (q (q (w 0x270c1a641879176 0x61c45f891b0e46 0x22d41ad8359115a 0x22041098070830f) (w 0x3d40f788690caa 0x1c62128187018e 0x1c44568d2b079d 0x3d432a88811c46)) (q (w 0x22b41e781ef10d2 0x4cc0d6407183fa 0x75c15c848f05ba 0x1f541dc8ba281eb) (w 0x46c54789bb07f6 0x16fc46c86551032 0x1c9c3ae8969079a 0x31ec712875b1696))) (q (q (w 0xe042a489210ed6 0xcc7438563037a 0x1074429418780e2 0x19541dc82990faa) (w 0xcc74385bf11b2 0x1cd46128c2683df 0x2e8c47d83fb05c2 0x31ec712818703de)) (q (w 0x1c9c5a5876b0f0a 0xe042a4875b1242 0x17c474380470ac6 0xcc172887f0132) (w 0x75c07a88191036 0xae40538655037a 0x61e03885430a72 0x158c04b85f30f39)))))) (q (q (q (q (q (w 0x23ec0bb81ef87f6 0x3a1c32a887f1746 0xb9406e80470066 0x61c3b18491014e) (w 0x14b431b841a830f 0x143c55a83b902fe 0x17240ef417f8a0e 0x1ecc5e9810a83fb)) (q (w 0x228c65a839f15e2 0x1bb455c42dd9136 0xd365ad85ea8693 0x19f21abc5110409) (w 0x221acc4530a12 0x26ec46741d183a2 0x28dc447435b8fba 0xd7e03b8e2486bb))) (q (q (w 0x388c63a437585ca 0x3d43b143a38caa 0xe8c29c837501eb 0x19540c3835c8747) (w 0x355c11d43cd96d6 0xf3c130835e879f 0xb9446c83cd0b72 0x172c29c80f50066)) (q (w 0x20dc16a8b9e86bf 0x1bb411d43cf8b72 0xe8c0ec85cb16f6 0x32ac025435f86be) (w 0x2e7a1afc35f0747 0x14c21efc5b91c86 0x5c447a43e989e6 0x111e3288a48884b)))) (q (q (q (w 0x111c0258dfb0d6d 0x102c298444f91b2 0x14742fa86e888a7 0xb3c06581710972) (w 0x116e0428c4688af 0xe8a230c4c71515 0x2141c243a38922 0xc3c33a82910936)) (q (w 0x1a04230804b0b22 0xe8c22785131a56 0x145a148c3c106c6 0x29ec048819f04c6) (w 0x3752048c06f18ee 0x21442a4461810a 0x33640ed853888c7 0x172c2478763187e))) (q (q (w 0xde42138a5283b7 0xeec548809088e3 0x31544bc838d0076 0x11c463b800b1306) (w 0x76c025800b0efe 0xe8c1488eb114aa 0x12c6718513089e 0xe8c1488a5503b6)) (q (w 0x6b450a41db8a26 0xeee24b84568523 0x3aa471b84df1746 0x3a407084d70532) (w 0x3a1c40d8431015a 0x113c28986550066 0x29542cf831881d3 0x2a04414832b1842))))) (q (q (q (q (w 0x30c42e5804b010a 0x3a60ed851301d2 0x375422081070205 0x1bc404286eb11ae) (w 0xfcc28f87490d36 0x13c41f18dfd0122 0x167c75884d909be 0x1c06385850412)) (q (w 0x12c5a380e50052 0x76c07480eb19b6 0x144c3bf85c90b86 0x24741d24103889e) (w 0x4c427884c90122 0x29fc3278462820f 0x105c04683b1075e 0x31dc6fe8091033e))) (q (q (w 0x2465838c9300de 0x83429484270815 0x41c1878091053a 0x17243bf81030262) (w 0x1c22785130b86 0x39401480eb0016 0xbc66d804b18ee 0x1ce2014c1db01d2)) (q (w 0x30c2017c5bd0782 0xa62898ebb0052 0x4d462d8ad90e71 0xa41e383a3042e) (w 0x24d2014c44f0a26 0x1bca048c5cb1bf6 0x3a66328b07040a 0xaac2a680511655)))) (q (q (q (w 0x1c44b486f116f2 0x41e33f8cdc8207 0x1eca0edc7a31701 0xa7637987d702da) (w 0xdda187cb330fb5 0xaec6f343a3802a 0x2d342ae4427818e 0x15fc33f82e703a6)) (q (w 0x23841b884ba8883 0x19fc132885d1442 0x107413885fc86e3 0x27244da8465054e) (w 0x11c665687c888af 0x1572241c5371701 0x2724233837b1a6a 0x36c0e7867f0e7a))) (q (q (w 0x125e29b88128927 0x109224ccae31521 0x8143e444258a1e 0x39640b8816d11ea) (w 0x2e2c548416d919a 0x1822102c42f0202 0x6f429b859d1466 0x24c415382a904e2)) (q (w 0x10bc23d42a78d2a 0x3772250c5130722 0x25dc41a44c7842e 0x1320d2c1a50356) (w 0x4e450c44c98a1e 0x1562265c67f0b72 0x356c0d684350f2a 0x14dc320809f0572))))))))) (q (q (q (q (q (q (q (q (w 0x271a04fc67f0a86 0x121c1c081210842 0x1f043d887a90f4e 0x6b6038807710b6) (w 0x94c43680a71135 0x158c207884301b6 0x1ee446d88d7090e 0x11c0d688d5190a)) (q (w 0x143c0308c830a26 0x14dc1c1809e89c3 0x1324287800309c2 0xe0e243885a813f) (w 0x6b204fc375013d 0x1edc712879b0272 0x143c641867f00ee 0x144c02384c9013e))) (q (q (w 0x389409c879a835b 0x1e6a1bac7b70cfe 0x1ebc0638dc71aba 0x1f041c08b23138e) (w 0xff43d8812106ea 0x216c24381ad1a9e 0xc6418513008e 0x6b604f84c90a1e)) (q (w 0x36c4368dc71ba5 0x144c0238375818e 0x374a270c50f0006 0x13d63d684ef9d6e) (w 0x13840b086af0e7a 0x27c2878c8307e6 0x11c26481ad190a 0xdd4207409f8a26)))) (q (q (q (w 0x321446d8487013e 0x320c2898047035a 0xcc264850f0006 0x320c753804c813f) (w 0x6b628980470a1e 0x18402683fd09e9 0x320c02381ad07e6 0x6b6289850f0066)) (q (w 0x1d244b480771c7d 0x143c04f8c83008e 0x331c3ee43758a26 0x34841ba81ad0fc2) (w 0x143c64185130066 0x35c0f841ad813e 0xfec02387c70e6a 0x1d7c019840f07f2))) (q (q (w 0x137c27484e30e1e 0x24c44e1873d0a3a 0x1abc03083f907ea 0x3342d2840f0d66) (w 0x1ec43df87a70242 0x1ef43dc81e10f4a 0x143c641809f035a 0x35e0388513008e)) (q (w 0xc7c041868f05ad 0x48c09282d10442 0x103c04280c915d6 0x1fdc3f787f5019a) (w 0x1c142898047100a 0x14843a486a512d2 0x65435640c980e2 0x2dbc0fc8056835b))))) (q (q (q (q (w 0x2c0c0d141e185ce 0xb41c880f283e3 0x804089402d8942 0x2fc251818d18b2) (w 0x80612e88a48227 0x3a0a168c97b1675 0x89c55142d78266 0xaf40fa8d8086eb)) (q (w 0x2ce05980ad056e 0x12521fac0ad0845 0x270c46b897b00fa 0x239406d8b790d66) (w 0x46c41c809907ea 0x1c416b80b310ee 0x2ce28785648133 0x5ac0b388ef0f86))) (q (q (w 0x26416bc8091cbe 0x3a0c257812b002a 0x5c425c40998266 0x2a1c48588ef059e) (w 0x4ce26f847d094a 0x242c477892b0971 0x137c042804b01ba 0xff63f3890b059e)) (q (w 0xb5c0b884f311dd 0x125401983fc892b 0x1f9c305861111ae 0x5444180e1015e) (w 0xff621a809909ae 0x10d404c84790239 0xb5c3b98afa8943 0x5447784a11012)))) (q (q (q (w 0x10d404c84d709be 0x239406d890b111e 0xa6408e43fd87fa 0x21dc21a809907fa) (w 0x14dc01043fd8066 0x4742fe84f111de 0x2641c384d7000e 0xff621a83fd050e)) (q (w 0x54003870103e1 0xff6006809907fa 0x1c040f8c09903e1 0x128600a8007001a) (w 0x2932252ca6d1b69 0x1f9c59e80d717b6 0x242c15f8b2f059e 0xa1c43b857310ee))) (q (q (w 0x3a1448588e504e2 0xff428785130066 0x12be250811d0c22 0x12c3f38c2d165d) (w 0x385451f863d1012 0x25a44ad878519d2 0x1cd439b87331392 0x14cc48582a301b6)) (q (w 0xb6c5b887e68993 0x22940068015057e 0x2fdc33d44e1814e 0x26dc541831b09be) (w 0x29c452817709c2 0x14dc48084c910ee 0x26430884af0ab2 0x23bc47288d7086a)))))) (q (q (q (q (q (w 0x3a14485811d111e 0x143c28984a10066 0x18d42a244af87fa 0x1ccc378895b14f2) (w 0x36c26487350e6e 0x14cc480897b10ee 0x181c4628271050e 0x242c74284af0c16)) (q (w 0x23bc250888f0066 0x144c28788d711ca 0x39ca1fec43507fa 0xa3428983fd006a) (w 0xa3615183fd165e 0x1e1463e85f30c79 0x29e437789b51696 0xff44858e85051a))) (q (q (w 0x144c472850f04e2 0x8cc1f68ea6851b 0x26745a587e70886 0x12c6548e828943) (w 0x5dc1a38085047e 0x143c47788d707fa 0x239453c89b50df6 0x6b473d44af8a26)) (q (w 0x12bc45284a11b06 0x23bc46b8a790dde 0x6b628988e50a1e 0x1f0c12e8d351941) (w 0xba250cc8100ee 0x1f9c6c18e730426 0x235c25088a5058e 0xa340d683fd0cfe)))) (q (q (q (w 0x1f9c59a8e8304e2 0x192425088a5058e 0xa340d682bf0c96 0x19fc13883fd002a) (w 0x3994741402f91ae 0x541fe802f10ee 0xff2017c007001a 0xa41fe41ad9d06)) (q (w 0x242c59a8856851b 0x29340398c490fce 0x128643b88bd0636 0x128418485990ced) (w 0x137c26e8adb04e2 0x229414c88ef0306 0x1f0c73984791012 0xd4695804b00f2))) (q (q (w 0x235c14688e51ce6 0xbc0d68a670506 0x1c0558c21016e 0xff404c800d002a) (w 0x1e60708a8a805f 0x2ae04c8bc50345 0x12c03b83490f85 0x200426b88d7037e)) (q (w 0x7c405b802f0612 0x3a0c1fe80990156 0x704082402f87fa 0x2ae15886808133) (w 0x367c311840b0835 0xbbc525852f155e 0x11da05bc199096a 0x1c4347410581c2))))) (q (q (q (q (w 0x68e03886908307 0x25620d6c0710e21 0x1c45b241f180e2 0x47e038811e851b) (w 0x21ba10dc0710435 0x1c40d442b180e2 0xbbe03886888353 0x2821fec0710d9d)) (q (w 0x1c411040a180e2 0x108603884208443 0x1b920ffc07103fd 0x1c421f447780e2) (w 0x1c6038812e887f 0x12c2e68c9d142d 0xa241c881b1010a 0x2e9a097c8d71182))) (q (q (w 0x230449e846d0786 0x213409783188787 0xf0c217820d059a 0x29c289800d01da) (w 0x836017874c825f 0x213418c412f825e 0x29321e1c20d059a 0x1134286893d02a2)) (q (w 0x135c56d80ed0b66 0x1a421782cd109a 0x4bc1e1820d0512 0x4be05385131182) (w 0x4be09782cd1105 0x15bc0a8c3e11885 0x1dc3e181951876 0x235c41688c1127a)))) (q (q (q (w 0x144c217847b0056 0x19e431284be8057 0x243426f832f08d6 0x230428a8c8b0a3a) (w 0x20b423e842f0a26 0x238c477420d825e 0x2ebc357873d041a 0x11ec1c8802b0fce)) (q (w 0x21dc28988c1159e 0xae097842f014e 0x83624f8a950409 0xe46097882d1182) (w 0x11ac33c8b1d1215 0x147448684df065e 0x1cf41c888ef1916 0x1f9c35986af1262))) (q (q (w 0xac06380e502c2 0x202441682d708fa 0x4bc05388771182 0x182a015c1310236) (w 0x147430887490c2e 0x242c24a82cf0266 0x2a1c07e87e711de 0x31c07284df0b5e)) (q (w 0x220c26b8adb08fa 0xac217882d09ba 0x29c43b812f000e 0x582015c5131182) (w 0x25a4352822100a2 0x147451c87490e0a 0x137c07e88770fce 0x2b6c06380eb01ca))))))) (q (q (q (q (q (q (w 0x20e447c888309ae 0xbc21785131182 0x3f60bb882d08fa 0x1cf407b813f0a39) (w 0x2ebc35986af0d42 0x5dc16380cb0716 0xa1407582bc825f 0x26345cb890c8267)) (q (w 0x25e4488893d165e 0x4c4404812f0fce 0x229446080fd0236 0x20b423e88ef0056) (w 0x10bc544813310ee 0x172c47840fd8a26 0x1f0c042804b1272 0x3f43a688d700ee))) (q (q (w 0xce42f740fd805e 0x20b446b80850096 0x230426b8299150e 0x10bc07e833f0a26) (w 0x834416402b8056 0x3f4460802b059a 0x3f62878ab48057 0x24b2029c0a700a5)) (q (w 0x29c145412f8a26 0x1a600680688267 0x295209fc569046d 0x15a44e0420d8a26) (w 0x9262898248846f 0x1062145c5cd0c81 0x43426542bd8a26 0x25f42c08550821b)))) (q (q (q (w 0xb5e41587bc859b 0xce606d8e2d16f1 0xe2e3cd81751911 0x34b213ec27d0555) (w 0xe4617d80c71b8e 0xfec08e89ef0e7d 0x143c47a839115e2 0x19546c18513008e)) (q (w 0x39c43f688dd05f6 0x29c455863105b6 0x119a1c8c5130a1e 0x244c17889c907da) (w 0xcc178c3f3019a 0x19fc46e83fb121a 0x394c05388ab02ee 0x244a1e1c0470fda))) (q (q (w 0x1a9411082db0066 0x1d24092870512d2 0x3341e18949081e 0x211447f87ed1ca6) (w 0x22ac0bb82fb008e 0x16c42f043c3814e 0x2eac11f8a2306f6 0x351c1fd83d30e86)) (q (w 0x24464043d38cfe 0x23741f6c03307c3 0x1d240ec85c48833 0x5dc5d58ea71aaa) (w 0xd72226c0a71156 0xb6c22683fb05e2 0x23ac33f87ed0786 0x22ac0bb891311ba))))) (q (q (q (q (w 0x282461342f1814e 0xa7c26985611abe 0x251c1a183470c7e 0x22ac489884511fe) (w 0xc0444a429f814e 0x31c610840f1426 0x7645758c3d08aa 0xa7c15f896f119a)) (q (w 0x1cf44e487411262 0xfec6a387490e0a 0x320417888eb02ee 0xeac46e80a71156) (w 0x144c28788f50832 0xb840f7843e853f 0x1d04498829f120e 0x23ac4228d470e7a))) (q (q (w 0x10641d5891311ba 0x29c45581770a26 0x34b214fc50f11ea 0x18442f9860b050a) (w 0xafc6cb43c3883a 0x23d41d582f11b8e 0x143c46e84191902 0x1f40d1444d8a26)) (q (w 0x307c21e83f9035a 0xf0c2268a83128e 0x31c06c80d31b8e 0x27ec4e487350eae) (w 0x5dc489884511fe 0x29c4558c8105e2 0x23d420c83ab11ba 0x23ac6aa89070a1e)))) (q (q (q (w 0x37c74640d98a26 0xe44226896f112a 0x17b42b0863f057e 0x14841f98d4d04c2) (w 0x19fc466873d0f0a 0x320417881771226 0xeac46e80a71156 0x243428788f50832)) (q (w 0x144c4758d55053e 0x2f4c3e440d981b2 0x3640ec88dd00ee 0x19fc640829f121a) (w 0x153c2eb40d991ba 0x37042b08c131172 0x9840e186030bda 0xeac33f83f31a9a))) (q (q (w 0x5dc28988eb01b6 0x21f4164850f11ea 0x70e20c891301b2 0x1cf43a084ab054d) (w 0x70c14fc521128e 0x244c47a81770592 0x36c28784190756 0x144c47580d910fa)) (q (w 0x21f406d829e8387 0x276c19b429f91d6 0x353461a8195180e 0x14842498ca085e3) (w 0x19fc1908d1b05e2 0x97c475887d11ea 0x1a140de831c85e3 0xfcc6a685ed0ac2)))))) (q (q (q (q (q (w 0x1fb40b882cf053e 0x70c455825f05e2 0x244c47a88eb0cfe 0x143c28984190756) (w 0x22aa0e1c0d910fa 0x5dc3e487ed17ae 0xbc647a817502e2 0x22ac3f681851b49)) (q (w 0xa7c15f82c9059e 0x32040e1890d07f6 0xeac48988f511ba 0x36443e85130832) (w 0x17b20c2c50f05e2 0x12c130831d0152 0xfec4ad890d010a 0x2bc439987c907e6))) (q (q (w 0x241c6aa873500ee 0x21f406d82f1030a 0x106448983ab01b2 0x143c47588dd11ea) (w 0x135a054c67f0a26 0xb3c03840d9885e 0x70e2198472830b 0x23414fc263108d)) (q (w 0x1f24455803700d6 0x23d468d817502ee 0x128c557431d82c6 0x58c288816d0fda) (w 0xe460208012866f 0x58c18e808d1356 0x1f2403581710fda 0xc7668d88f502ea)))) (q (q (q (w 0x5dc18e829f1155 0xcdc47a81750f92 0xbc628882f0853f 0x337c0bb817911e9) (w 0x1fb449e8bd71156 0x233414f82f102da 0x23d42798a98863b 0x5cc0ba880f1156)) (q (w 0x24f418e87c902ce 0xa7c178816d0fda 0xfcc4fe416d919a 0x20cc15782b6853f) (w 0x146431e42af850a 0x16dc3f342f18592 0x15dc0bb816f11de 0xc7645288c1081a))) (q (q (w 0x26742328d3b0a39 0xcde37d87031392 0x26c233801f03fd 0x1a8c34c8b4b01f2) (w 0x7e0658a790dde 0x3e404d801b05dd 0xb3c3ee401b80a2 0x143c29641ff91b6)) (q (w 0x80613082008787 0x19ac0b180fb0c55 0x304403340fb8a2a 0xfe60bb887e80cf) (w 0x317a206c1771155 0x84c0fe44199afe 0x10ce48481ae83fb 0x862226c5bf035d))))) (q (q (q (q (w 0x6cc22684330d8a 0x6ea10cc1af06c2 0xd842e4855f03a6 0x7f20e9c1af0366) (w 0x8640d783610366 0x128c07641d383a6 0x12a0fec9f11352 0x123c10cc1af1502)) (q (w 0x15a445b4361835e 0x194c46685930042 0x206c1b281b31212 0xd842e58c570b7e) (w 0x6bc1b181b30cfe 0x144c0fe443383a6 0x113645781ae83fb 0xc840f1841719ad))) (q (q (w 0x29c12e87db0476 0x26b41ec837702e2 0x78e0b1836f06da 0x9740f68cc30475) (w 0x15a423a41ed814e 0xbb21b7c1e30643 0xdbc0f1833f03da 0x15bc4cd41e386ca)) (q (w 0x1b43b684df090e 0x26b42d6874d0ac6 0xc844af89931192 0xd842df84750066) (w 0x6cc03b87b703c6 0x86421981af06c6 0x1b60e98747089a 0x6be4d984fd1361)))) (q (q (q (w 0x2f920e9c76b0bb1 0x32c58941e3842a 0xb9c1f541ed859e 0x97431542159af2) (w 0xbb60b18c1106a6 0x3aea0c7c131031d 0x5c41fb433f85f6 0xb2c3f043618a2a)) (q (w 0xd9632a84728597 0x13f42b781a108e5 0xbec19f8c890666 0x22220d0c0a70a26) (w 0xd840b181a106d2 0x2c00a81fc8343 0x29c0d0801586ae 0x20c405380148343))) (q (q (w 0x561b081a104c6 0x6862e485371475 0x2bb40b287fd1529 0x7f600a83610596) (w 0xcfe289849f1785 0x7f428984990a55 0xcfc0b181650ffa 0xd84165801515da)) (q (w 0x56248804b18ee 0x144c25184f30a55 0xb2e328880e83fb 0x128c297824d0a55) (w 0x13c422743618a26 0x14ac0fe821106c2 0x144c0b180150946 0x58c00a84a30d3a)))))))) (q (q (q (q (q (q (w 0x39403481b88423 0xd840bd810e86c3 0x140c02082eb0cd2 0x58c00a82a104c6) (w 0xd92135c26b02f7 0x9ac6bf8c9f014e 0xccc696426b82f6 0x5ee0bd826b065a)) (q (w 0x2f6c507816b1061 0x5ee0bd8211002a 0x394506803d0011 0x38403483dc807b) (w 0x8440bd8c83002a 0x9ae1758af480d3 0x9ac35d80ff021d 0x540b1803d00d2))) (q (q (w 0x32ea01ec21102f6 0x20c2034c4a701ca 0xf7207fc26501f6 0xb5a087c009001e) (w 0x5407f80b501f6 0x2d6108817b1906 0x3ee47a81750f91 0x320c59886590715)) (q (w 0x99600a821102f6 0x2fc13282eb021d 0x5ec6418015007a 0x5ec531403d8422) (w 0x314418410f8422 0x8440bd810f0096 0xd4c175826e818b 0xbb405a816306a2)))) (q (q (q (w 0x3ec6418333018a 0x54108817b007a 0x6cc0d88812802b 0x2541f2808c807b) (w 0x241c68a2c811b 0x2d6005806b06f2 0x144c5bb852f12f9 0x2dd2062c01502c6)) (q (w 0x319414e85311d8e 0x2c00a8163018a 0x58c28983a8818b 0x53c03440fb802a) (w 0x1a6005853116ea 0x45c08880c10169 0x394034897d006e 0x540b180c501f6))) (q (q (w 0x1a42978c5080d3 0x1a600a81630a26 0x222205ac61911d9 0xdc6cd40c587f2) (w 0x128c49e8c5112fa 0x1a4005801502c6 0x2c1c1ab829c80d3 0x540348c6501f7)) (q (w 0x2dd429540698016 0xa744be85510946 0x2c00a81630a26 0x2c1a087c0690766) (w 0x43c01b8c6506ae 0x3ea087c00b002a 0x7f40a7c00b002a 0x1164295417b82c6))))) (q (q (q (q (w 0x394251811102f6 0x1c0b18513029e 0x19b4416414f821e 0x23408b81fb0f42) (w 0x444060897906f2 0x3144632810f01ca 0x25f428980690016 0x2360a78163002a)) (q (w 0x127428987311b15 0x3144034800b123a 0x540a78c65011a 0x30475d856e8183) (w 0x23448e849d0e62 0x2c034814f18ca 0x5b2005c0150a26 0x34218812b086e))) (q (q (w 0x3600a8c510a26 0xde2034c40d11e9 0x23628989f1159e 0x122060c01106ad) (w 0x58c0708c590226 0x207a024c4a30016 0x22a200bc01702e6 0xc3c07d410f8b4e)) (q (w 0x44600a8c6501f7 0x12a089c0e10845 0x13cc080411784c2 0x144c22f84ad1166) (w 0x44608884a3002a 0x194c00689230741 0x3aec2568111018a 0x3600580150a26)))) (q (q (q (w 0xe840218879028d 0x36456d807909ee 0x58c2898131085e 0x25f46288c650016) (w 0x10e00680150746 0x113a03cc3150019 0x4b402180790662 0x85c006801518a2)) (q (w 0x7ec72a4043801a 0x54c00980410cd2 0xe8409480e1017e 0x3400581630086) (w 0xe8c4be8c5118ca 0xe441cb4043802a 0x10c032806b0742 0x58c6328c5112fa))) (q (q (w 0x14ba021c00b002a 0x22cc0b1842b0816 0x196251851308be 0x22cc03281790bf1) (w 0x2c00a851308be 0x14ba032c0430946 0x1942a880170092 0x540b185130946)) (q (w 0x5407d80430016 0x10c060800b8086 0x30da00bc015095a 0x5e00a801716fe) (w 0x3a40bf83b90aa1 0x3400a81630a26 0x5c00580110086 0x14ac227824c801b)))))) (q (q (q (w 0x5c07484a30a5e 0x440b18513002a 0x2e00680430016 0x361f9899d1d4d) (w 0xf9c0258cbd1a71 0x46289867f010a 0x1b0200ac7dd1b8a 0x1224027804703c2)) (q (w 0x11f42898d21002a 0x234200bc831002b 0x4600a80170022 0x4200ac67f0905) (w 0x27fc5a740118a1e 0xd2200bc4df098a 0x1dc02587bb0426 0x144c7158047010a))) (q (q (w 0x1265038dca8087 0x12a032c9191215 0x224c035c0850c5a 0x30632a807991b6) (w 0x2b2454183950e79 0x24c44e18ec281c3 0x3a437f8bfa81d3 0x1ffa07dc01105b6)) (q (w 0xd6c58880e1027a 0x4461a180fb11a2 0xd7c07486ff0d66 0x4409980c105b6) (w 0x4a632880a90a26 0x1cd407084df1799 0xb945c18b6b1616 0x38632a80111746)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123707273224246),(1,123160269013145),(4,1376391),(5,1761313),(6,15828247720897068400665),(7,1376395),(8,14966521945),(9,1376403),(10,9187519002831322685554),(11,552188057572440583320812134425),(13,389329552522401737349772282900702803730454),(15,14623272666887563845214524553954557977),(16,74962256289212361784475745),(17,74960485185570016083058752),(20,1761395),(21,1080982120619196528),(22,127008022519922),(23,16107331696),(25,2039994),(26,139102583791803),(30,76171477094560799264915570),(31,12618608874393092939858),(33,1826902),(34,524949448326766583789735116945),(35,14362820694),(36,6973693514263007772810),(37,1425454),(38,15033565280),(39,14362787926),(41,1008928924358934575),(42,6863008513229599457303),(43,1121499123901980838),(44,76473745650164368942637170),(45,13624279181),(46,111230326025496487961305136),(47,118209714733110),(48,131956428898385),(49,42041724016730542629208435547957551136),(50,9335169516614127124592),(51,7121231430357875818512),(52,1135030264285593633),(53,136351992184911),(54,94018043199622),(56,25577393817150391245278141298661327990851740188678),(57,26296534923593984359268377),(60,16643981370),(63,138550948626460),(67,75264524673638461812965552),(68,8265006132916753858593),(69,12214255649),(70,968390482211733654),(71,15973818543),(72,1532079),(73,1139547605325471858),(75,279805582297415733729571758112),(76,93696215596118192817561625),(77,86448526675474819022266387),(78,1004408280489803840),(79,1004404981955240080),(80,8376917447770183825685918350172194),(82,2028471242300489109506482273075206),(83,1581239),(84,16913260668),(85,999901933895573618),(89,123708078497937),(90,1035951072483262497),(91,616566683415330993602401869938),(92,6862796847897752903769),(93,12281446447),(94,1121528813467484320),(96,16643981427),(97,71939609451056443883143302),(98,1008911882129981473),(100,21102916675250550273294475860781056622566180093977),(106,826974172819597133426425659462),(107,122608030023824),(108,999920077984972914),(110,1843375),(112,189339731933565097295572563453583662475641456783728662),(115,842273745968218226),(116,1042382087327481035550517043222),(121,127006881923186),(122,124257364795567),(125,303562945081104457822247645995200153853974),(126,123709823721632),(127,8892339555959286399009),(128,990910679707304050),(129,8782565635006407006921444038983686),(130,8191327264458147045523),(131,1004405533657391273),(132,3210026235240592629789),(133,1080969470195408960),(134,76473450425678204648095858),(135,1116998270905679905),(136,1078515532968248373654947359239653403716426270582893430478896722288662),(137,1035946122064060530),(138,1139514622124163105),(139,132503030603822),(142,138554572750960),(143,1841990941238583302),(147,4206235996808101986331),(148,337598493987761172990957738097449455788054),(151,118761685434482),(153,1040454674191671360),(155,102265051635847),(156,9335137999664616849522),(157,56219515116004346255835161),(159,139104395993289),(160,123709823795354),(161,16912957518),(162,1013416581336924317),(165,75263934305749616066535569),(166,8377506734127815199003250736234521),(168,995408228329332872),(171,1008923974476439630),(173,1013430875457790097),(188,8302034751046850683025),(190,76473708689102436977524893),(192,9298240004066326732914),(193,1823976541990764550),(194,209531928449054416897175884165599798392596960473333766),(195,824254946794676327),(199,106115422724241),(203,8302034753245873905809),(208,8560329681782390980722),(209,1841990940500246534),(210,1612415116274950179),(211,1342132616232787978),(212,247605841542286926641138581510),(214,1837523629186318408),(215,139103120679098),(217,124804368777350),(218,1080969468920078383),(219,14905419600110310195234),(220,873791246241448070),(221,1597608),(223,16107044911),(225,1017931725500735602),(226,10846928735012546469894),(227,1040449172807925874),(228,14362001441),(232,136901748514951),(233,1855545176132223056),(237,75264413966151874183348393),(239,71939609680754869359984774),(241,130857722830987),(243,120959835725851),(244,1116992773347090489),(245,1116998270905163831),(246,4464359791307155259417),(247,2454456322406842629050850762940448),(248,309519165997517732022256468002),(255,1116976275706552375),(256,797233351043711040),(257,1013409981917487127),(258,1013430876867412082),(262,118211057508499),(263,999920074092601458),(266,1139547610426040489),(268,783720353205665926),(269,411077715827796721407849408258558233034758),(270,911198831170329078187952701488),(272,3568508561317665567577431767834423961730596874),(276,824242854582894678),(277,9150580471538992431218),(279,11142342363015744405542),(280,12618117929805699014681),(281,12618009843414642122777),(283,9335065930524431892640),(286,999901933895303246),(292,8523400165387372904562),(298,614086269754220192650973413528),(310,7784922363703542890518),(313,9335065933273478987933),(314,1376400),(317,7302553929377092452842147573727270),(318,11437499269896189689875),(319,11289920813158069854226),(320,6957173539756478022558477596229657),(322,102816619585650),(323,100617327632498),(324,102816350888050),(325,9150666051479267565703),(326,1842004685469474822),(327,100067571810419),(328,873801141846098054),(332,139103322128538),(333,7627097171416228316218063256559649),(334,105563317993505),(335,63169953139574876915941408),(339,127247965455200005283831830),(342,1139547609419292786),(343,846779546632380530),(344,222654259019794),(345,19647258394225192691089440),(346,11806758442431200821280),(348,15168037003),(350,1008924528057909362),(353,123617129618052973334986786),(357,138548935024668),(358,1085489568873054241),(360,72544035183608147294240793),(362,132506654728361),(366,2654101773963454960448725250444047206068781078),(367,4543774792309250191219802957250696),(368,113643491678320666228826199),(369,9150449851753615007760),(370,12483190862),(375,17530678889124769464139782),(376,7626953570371634206016490975977494),(378,1121528812326477993),(379,9187550532426626703543),(382,9335169526510336524440),(383,123709018054801),(392,9335043411426581954674),(398,1080985969245421601),(400,15101092026),(402,123617277192009961460531234),(403,9335137996363531763886),(404,139100771704989),(405,102814740168782),(411,794824606286236820655181135894),(412,3210102802481504583706),(413,138550948593688),(415,1013428127148810385),(416,12987052816778924843040),(421,594280736224077410239720456218),(422,72846562344926566835159185),(427,1013428126678753425),(428,9335115470120399896733),(429,10552501464050239545370),(430,1080964527627829306),(437,1139547610090487922),(440,616566985609896923707020222616),(441,139103321661585),(442,8486326530504804843567),(446,3579060206902842753046),(447,117660831645847),(449,1116971878935371863),(450,1139547609419481166),(451,124257096065138),(452,1008889883777048600),(455,10552379831126239477785),(457,138550948839478),(460,7627097208897392872371151748735037),(462,596759038323855101889428586641),(463,255044967790932804960025493521),(464,8265006116423945207841),(465,123158390112289),(466,67103352950441142543122578),(467,1085494517749522601),(469,9298276029016866521177),(470,8781514963127229661200),(474,9335169500118231785624),(475,106115288473739),(476,1139534413803233425),(477,4464630033127347511321),(479,29319698144469983294922774),(481,123709823778976),(482,455610297245877810543606251656),(484,837753100084658209),(485,4949479931739378680936744920473622),(486,8855473085561743728755),(487,139104396042415),(488,307042076661072441721976324130),(489,38385981766661308928817048544245710873),(491,950343094393421938),(493,96723400707105666021908512),(495,1139543212379857072),(496,1531983),(497,1139532212229529633),(500,1013428677374115997),(502,2039887),(503,9335137990867450216649),(506,1035946122198278258),(510,34456525915544701768908806),(511,299615645461932311582263738393),(512,616562149832817967101484728465),(514,138548666589208),(515,623991299897116723389880000594),(516,1085491219483205826),(517,1013426478418247825),(519,3579064711049474424854),(520,105563317452833),(521,86447346691911527884062752),(524,15973564584),(527,2332724718724998253256490438705158),(528,18943588268311194510422012576793886743),(530,1135029709965631513),(531,963871486468358167),(532,968391028141899890),(534,14295916658),(535,14430134386),(538,14161174642),(539,9335052415875916447777),(543,68623768606604394096035633998932336674),(544,9187519002831188582569),(545,1121502420288675873),(546,1085491218274844825),(547,16912375855),(548,1139516821147484313),(549,34156139369243294849949728),(551,2064499),(552,139104194404539),(553,68010194893609404044935313),(555,8377261639227856812533385364168726),(557,594278925787250414191070871599),(558,100617059246230),(560,126456051392551),(561,614090803520912368480878452768),(565,9335174016915689980018),(567,124259243548786),(568,1135002773273673807),(569,1017931725769457778),(570,16913031354),(571,2028481148843523801480073740263451),(572,1139532765609566362),(576,1441253589946695712),(581,299616552525258930575983132742),(582,76473561187231630662017200),(583,13087760559),(587,1135043461042815090),(589,1121515618656944322),(594,74962440743135703331070106),(598,12886179873),(601,9334921792243121758353),(604,36574286124867380446691360),(608,614090803816416128957213229191),(609,1139527816330846322),(611,1139543212044017803),(615,132503701938321),(617,123616834470152191827386402),(629,1040455773703315625),(631,139104395853902),(635,121509458231453),(639,1139540463198052466),(641,869298093518168209),(651,139101174456488),(659,138554573168861),(666,23757471843),(667,15504007282),(668,15436898419),(669,1139547057717338269),(670,206716307021912),(678,1396163716999208998),(680,105563586428961),(682,8781695141208057888977),(683,55616823422429918951276689),(684,124258908258418),(685,8486502173637977514081),(691,1139516820946133137),(695,120960709116018),(696,12349530280),(698,134155586953330),(708,1040450824625995890),(709,8781690634857973473415),(718,127558852329586),(724,139103389196443),(730,12886081600),(731,8302034738949739716753),(736,299615645498780756036223762457),(738,130875001411683892525989920),(745,549706433878633453079281008662),(746,7158165463545855164550),(750,1139547610761887858),(753,4543789635498434097596882393235481),(763,102816619257970),(765,4464630027627306311705),(767,134705409843314),(770,124808731189362),(774,1099002567986659442),(777,12618469216075332902937),(778,623996741539576004203577925746),(781,10200932376),(782,100616656593031),(783,1116998823077740696),(784,139104933027954),(785,136905641074802),(786,139104664330354),(788,1139547061005811827),(791,138555110105305),(797,5030631862445970836595770831593519),(801,849264650346164774728439889952),(802,279803768576604373966018437152),(811,224308694499386),(813,9335151509363584729282),(814,626456299680560257235109888134),(821,123155504037921),(824,139103322112160),(834,4464580488031405129753),(837,11806461178467179749408),(838,2312442300355490579888528234397714),(841,1071957328373555345),(842,3449143),(844,3514655),(847,11806758476516061282336),(848,3449113),(849,3514649),(850,3547417),(855,3383583),(856,1013416581672435745),(860,1121520566325100658),(863,217711624732730),(865,219910647988282),(867,106665514074145),(868,9150404801458388541468),(869,1139543211440177346),(872,11031603344631304355874),(873,1139547610426032242),(875,1116998272918601785),(876,3481903),(877,1139547059998621724),(879,132503433502889),(880,864793393506025505),(883,842274297670353043),(888,3547447),(891,463044887513605116125365338137),(894,12886327360),(898,3547457),(899,118211057238130),(905,3252579),(906,1017928977057505394),(907,1017935575871864946),(908,106390084357094681826557981),(911,3285347),(912,9335070436872905252978),(920,119311240405195),(922,103367622153040725921095702),(924,129755929460851),(925,1035945574924869696),(930,100949475365906288218857546),(934,1080944184179867760),(936,1135033562417520711),(939,12618036865563303231567),(946,999920076105867378),(947,124255217016946),(948,1116972981198831736),(952,37783396393906147640672288),(954,12987052816778589241376),(956,139104597319885),(957,139104060350578),(963,842273747377660018),(964,139104932790386),(969,1139540461721452699),(970,1466536),(971,11806208973589243494429),(973,138550948528144),(975,614090803521236657895920746552),(976,1401000),(977,8781695141208057913558),(999,684627416971264024),(1000,1121523315305160857),(1012,76472749363838310507823218),(1017,8597218688323234226386),(1024,134705007009907),(1027,1071952929924194439),(1029,846779544618819698),(1032,279803768724178326555694850080),(1033,1135043460707270770),(1039,864771402066083904),(1040,11437274089914821189654),(1041,130881457249631660283265046),(1046,118761685311602),(1047,69520134538887693547716722),(1048,15033761888),(1049,842274297670066290),(1051,16175128798),(1053,138555109695602),(1054,1098993770350174322),(1055,1040432681274515591),(1059,16912810108),(1061,8338874179505261527154),(1064,9150404794861318774800),(1066,5030631862443314122602504318738464),(1068,1121496924475826326),(1069,16644178040),(1071,9335174027360043810930),(1072,106115489947808),(1089,118207835979890),(1091,122607962996815),(1096,1139547609419415666),(1121,1099002566376079474),(1122,134155922456690),(1132,16912957555),(1137,8486515702033475453042),(1139,69520134534379144305754226),(1149,9150593984536695955545),(1156,107214867447922),(1159,16376160370),(1160,1121514514984001650),(1162,8191318250108308570227),(1164,139104395976912),(1166,121510599205058),(1168,3383655),(1170,2398346976348357214230),(1171,9150621011627119288416),(1172,134152969150578),(1175,116010692010099),(1176,3449209),(1178,15973343400),(1179,710654055225011278907630157849),(1182,977399330331181209),(1183,3383599),(1184,1974487),(1187,36574286124865180886564896),(1190,102265050751003),(1194,139101979762863),(1195,106393958137324113264050208),(1197,3481959),(1198,100617260703894),(1202,34156139369251542462447686),(1204,3547423),(1206,11142297321521979711530),(1208,292764215570382873),(1209,74962256293718163119792294),(1210,11806425149669892284448),(1212,999917328266371207),(1213,1080990361923018823),(1214,123158188392481),(1216,139104395854000),(1218,122060556353741),(1219,2629947),(1221,1013430875457847450),(1222,4612122915974116999197),(1225,1139543212849643722),(1228,1139513522008596634),(1230,3514721),(1233,3481935),(1235,8892344075504718160017),(1238,1008886590141939808),(1242,3383607),(1244,1445703312900284454),(1247,2066283055127843782678),(1249,3449175),(1250,2810143),(1251,3247018808625516986390),(1252,3383639),(1253,1139543210836107409),(1255,3209985700644520198170),(1257,139103053611202),(1259,2892119),(1260,9150593972441799458873),(1264,15973753047),(1266,1139516821147631770),(1268,29319845722916825407553568),(1270,122060556353675),(1272,122060220686486),(1277,3383631),(1285,127005875364010),(1286,106115288473735),(1294,1035930179346415643),(1297,3481969),(1298,97318121644111),(1299,1139547061072363632),(1300,75264524606063576010268817),(1301,29319661151888348744646694),(1304,8191345276106266869906),(1306,13872496542762679066649),(1310,4612122915974116933661),(1311,13872496542762075086873),(1312,13208332681418425950255),(1313,1400676665629884454),(1315,13872496541113814548536),(1316,16912449583),(1318,16107503728),(1319,684613669787197518),(1320,139104597450972),(1321,9335052415876587913410),(1325,19647258430258388293386262),(1326,76171182144840392332361862),(1327,139102985822317),(1330,132504238899374),(1331,999920077649698963),(1333,139096073543773),(1339,14899765402),(1344,1597487),(1345,36574286124867380379582496),(1346,3449191),(1353,1121520016837673154),(1354,123709890822338),(1358,122059885076619),(1362,18438295717155610491568150),(1364,1116998272919207993),(1366,8301904116418536398876),(1368,74961702850856956909060248),(1370,1013431976714641568),(1375,3023201),(1377,139103120760986),(1378,299615645461891771489036132384),(1380,12986944727638752886809),(1381,139104597319868),(1382,136905573990569),(1383,999917328870744214),(1385,3247018815222586753046),(1386,1121513967376064598),(1390,851278746333962378),(1391,1288077324331466777),(1396,4888650045273050160963861810184224),(1398,123155772538913),(1400,29319698144468883111936022),(1402,123156577779745),(1403,1013429226861772953),(1406,1139540462862344349),(1407,85772108693537),(1408,139104194674893),(1409,102816284008602),(1411,105563586494497),(1412,1134992873239355453),(1414,1544765462205054998),(1418,36573843362462369485094944),(1420,100617193595030),(1421,4827785482278861670450123669446678),(1423,1004414329884655786),(1424,13577312604388730871887),(1425,3247018808627060539418),(1430,1117015865776078881),(1431,9150666030035837517881),(1434,1121515617918664857),(1435,9335174030109091315790),(1436,16913252538),(1439,1974494),(1443,12214255663),(1445,3514711),(1447,4464548965583463874585),(1450,96718234826095207838384153),(1453,1085484072456175761),(1459,1071981519508463782),(1460,12483625075),(1462,5030631862445970881631764957560864),(1465,96718677800160054364004384),(1468,1288077325875019802),(1469,1892574),(1473,105565599457344),(1476,1892567),(1477,15101214925),(1481,9187577558973266985127),(1482,29319845722928921377816598),(1483,9335052415876789240002),(1484,1004398935513636999),(1485,12215189558),(1486,16643981359),(1488,106115422830749),(1489,123157785501792),(1490,9150670557827942711496),(1493,436896997980028953),(1496,116561857282242),(1503,12214992950),(1505,8302034751047320739985),(1509,105565599539264),(1510,849303339624973870246088081440),(1514,16912957541),(1517,106114214731921),(1520,12550742095),(1521,127243907148985244444270679),(1542,139104395796656),(1544,869290946692645017),(1545,4827785482278861670450123736801302),(1546,1008921229120831632),(1548,999918428382363802),(1550,36572404390318332344270870),(1552,873796744135131270),(1553,7261830577983853547571568783458310),(1557,8486502191235264069766),(1563,105562780581921),(1564,12323911273100780077126),(1566,1040432681274695830),(1570,132506386440369),(1572,299610809352780439751368302624),(1573,7674638254519522304135),(1576,123158188490785),(1577,138552827338838),(1581,122060556165259),(1583,130857051963560),(1586,123158188458017),(1587,13023667059206975127574),(1590,8486511180284925698087),(1592,1121502421430042769),(1594,12483428410),(1595,1179695),(1598,1540279456911474743),(1599,139104396050608),(1600,1425487),(1601,123155772473377),(1602,102265051004955),(1603,1080966175620202523),(1604,138553499009120),(1606,1425552),(1609,12885426223),(1610,12282175623),(1612,138555109621880),(1616,130853696299176),(1617,12886278208),(1618,127005338452137),(1620,12550799535),(1623,999910180568653971),(1624,1071983720075542696),(1632,11812593803),(1640,6493974575657780330632),(1649,80273610948655),(1653,139104395690160),(1654,122060555919499),(1655,12987016787981905813536),(1656,13577348635934797389872),(1658,139100771664029),(1663,72846082666534655126831298),(1665,139104597450940),(1672,9150548933144977547322),(1674,103366643605651),(1675,1071980969685639307),(1676,1117015863091470423),(1678,15827815375333176762400),(1679,131955691233424),(1680,1117015867252736089),(1685,1818799),(1688,124806986326186),(1691,1139543212044009646),(1695,1080963972637270070),(1697,1013416579524960410),(1699,12987016787981637378080),(1700,1008925627905581208),(1704,130853696299047),(1706,1135033558256771143),(1711,9298276032309361516649),(1713,16912957487),(1714,1071986468854382766),(1717,8855473083357954695207),(1720,819740354534367366),(1721,1860019085119848470),(1725,1139543212044017839),(1727,1859752),(1728,1376423),(1731,13872496542763753201720),(1732,5608458783280471924752),(1734,4169256924873861939225),(1735,1818703),(1740,101167352045703),(1743,136903225057464),(1746,138548129792079),(1751,127005942538390),(1763,824254950418882710),(1764,136351925117048),(1766,111611772813446),(1767,92369446961185),(1768,92368775757902),(1769,1376334),(1770,1035927975088218151),(1774,139104396001450),(1776,1139544861982597307),(1779,117659959230487),(1781,1139543210299244732),(1784,9150620988537844391975),(1788,12550758479),(1789,12550791337),(1790,15033172015),(1791,11806425149670160719904),(1793,626472924513693461712236642456),(1794,15033811040),(1796,1035911484024561697),(1797,869298093920878737),(1801,9150688561780017922200),(1809,127006143865007),(1818,1396207697397170198),(1819,102264782872600),(1821,16175055023),(1826,1134992874514653262),(1837,1121502421430018193),(1838,869295894964707473),(1842,7158178974346951868550),(1843,8265105217604838694970),(1847,138553901662310),(1849,138554572169328),(1850,138555109081203),(1852,126453501706319),(1855,15435874351),(1859,136351925076083),(1861,1585329197751664657),(1869,16175169731),(1870,58034047809302028981575737),(1871,554660008826812765283393036424),(1872,999920077314154653),(1875,12986944724889504055321),(1876,102266796138550),(1883,139104395853993),(1884,14899691578),(1885,14899691635)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575691 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c1f984ef10a9 0x1bfc3a0869f1d4e 0xb6c07d80e911a2 0x2a4008865500f2) (w 0x35ec08540fb8ca2 0x14c39d804b1756 0x1e407080fb113e 0x29c28981290a72)) (q (w 0x38632880a90caa 0x35ec6ee80490c51 0x382024c5b9098e 0x7b2070c043019a) (w 0xeec167801f08ee 0x3aa440c888b0bf6 0x3ee32a8ba305ca 0x444011c023113d))) (q (q (w 0x2aa407486ff0d66 0x2a406080fb006a 0x3840278de70ca2 0x2e8a060c5130022) (w 0x195421280350792 0x144c0608c650ca2 0x25a435282208183 0x103c3a481250e0a)) (q (w 0x1c428e40e19d4e 0x2ba4006870280e3 0x3633f85b907b6 0x3602074c271003d) (w 0x1428981c70492 0x44616d86f681f7 0x4a6042828b0095 0x3ec09c83870ed2)))) (q (q (q (w 0x236c464867f0a6e 0x242c130810c825b 0x216c02583fb0d26 0x24141c080851756) (w 0x236c464867f025a 0x436060851311d2 0x224c08686530151 0x1ae03588da821b)) (q (w 0x4f4093410d821a 0x10f44b48adf0602 0x18f42f184b90f1e 0x4ec20e88c50c22) (w 0x144c099812785b6 0x13f4528412d8022 0x2d6c4a380d70c22 0x3a6c3bd8ae907e6))) (q (q (w 0x38209ec67f0b72 0xfec44688f7106a 0x51e06682db07fe 0x321c23384fd1799) (w 0x33416d897b05a2 0x12c3498dd2829f 0x53c0a3879f10aa 0xb6c09e812d0cfe)) (q (w 0x44060810d0086 0x1dc1d68d8082a7 0x226c02580cd05ba 0x144c33f815300a6) (w 0x4b405382a30022 0x4b6060810d0086 0x1dc45a7865f1505 0x2a45e5815385b6))))) (q (q (q (q (w 0x4340538011025a 0x244025412d8086 0x4b4088805302db 0x10e021810d0182) (w 0x18944d6858b06f1 0x3ec46283871602 0x14e45b867f0a6e 0x484086c4fd1005)) (q (w 0x237c23389c7179a 0x14c476412d8a26 0x4ec20e812d0702 0x33408888891912) (w 0x237c060801111a2 0x227c47982db0a26 0x29c63280a70086 0x8cc1828b0c8087))) (q (q (w 0x2c6c359837b16f2 0x33c33f8537054e 0x208c3c24053859e 0x97c19341118f1e) (w 0x5ee29b8c128277 0xaa428e801d0309 0x1a94378873d01f2 0x2eac39b89c9024a)) (q (w 0x5ea00ec2331646 0x1c6400d40f98cfe 0x1bbc3518699133a 0x8ca0bdc099137e) (w 0x204c1bd8271161a 0xb3c067853701f2 0x4f41fd814e819f 0x7a41c980e1024e)))) (q (q (q (w 0x379c02780c10022 0x21ec43988150a26 0x5fe021886d10ca 0x4840648567177d) (w 0x4e443b83fb081e 0x21b443289090cfe 0xfec4e588768193 0xe7c5d587af07e6)) (q (w 0x13ac5cd41858702 0x61443a85370192 0x21b4060817f10ce 0x144c0278de70726) (w 0x2a2064c0110086 0x194c1f983fb00ca 0x210444988db01c2 0x444523406591fa))) (q (q (w 0x53c0a3888511aa 0x2a40068513024e 0x7a4032801102a6 0x379c02780c10022) (w 0x19606480430a26 0x6f43788d730555 0x351c1e987490e7a 0x236c33f81391216)) (q (w 0x242a070c6530152 0x1f1c1f983fb1396 0x24141c0839f1756 0x236c32980a901c2) (w 0x184a070c8a91126 0xb3c02980f90502 0x21fc39d801c80a7 0x49e167881d1142)))))) (q (q (q (q (q (w 0x221414087351119 0x340c09d848c828f 0x25ec41c801c8277 0x158c4ab401d859e) (w 0x158409d801d18ce 0x28fc29e863f0c22 0x14c09381470222 0x196416785130cfe)) (q (w 0x1cdc352801a803b 0x1d041198b230e32 0x3e4153837b0d66 0x1c200dc653059e) (w 0x1f404186a50e7a 0x2c8c5d587371392 0x206400d87510466 0x2a40a18bd50ca6))) (q (q (w 0x19407082cf003a 0x144c6f3804f0022 0x32402180c11212 0x2a449b838e8037) (w 0x13c008801702a6 0x5e436887b0a26 0x2e6c2bd8555074d 0x320200ec5130cfe)) (q (w 0x21b429b801d0302 0x32a200ec513006a 0x1ebc02583fb0402 0xe041cf80851756) (w 0x5c433801d10ea 0x379c436801b0182 0x442898043009e 0x1964029806a802f)))) (q (q (q (w 0x263442080e8803b 0x7405480cf092e 0x118c025405385f6 0x54c054800d0122) (w 0x440f4805300f2 0x144c6f3804f0182 0x5c00d82fb0086 0x304008801c801b)) (q (w 0x10c2898de7009e 0x1aa00ec0170036 0x304008801d019e 0x6c0218513009e) (w 0x1cec119401d802e 0xbec32c80350502 0xb3c6ea817a80a7 0xf840b688d5104e))) (q (q (w 0x7403c80530152 0x13c0608011001a 0xbec02185131bce 0xf2a006c0170036) (w 0x3e4462859d083a 0x4b409d889e802f 0x23b4493838111de 0x18fc3088561002e)) (q (w 0x22246448111147e 0xb3c46888b70cfe 0x21c446883e111e6 0x3040088de7001a) (w 0x362898043009e 0x63c644401782e2 0x3194576866b076a 0x36006801702c6))))) (q (q (q (q (w 0x3200bc9c50461 0x34c44b9400d8a1e 0x6e1e781d90426 0x1a544e182f108c9) (w 0xf8471b401d9262 0x2602021c00d0fba 0xfec3f38085022e 0xe7c57887a507e6)) (q (w 0x4a43e740538702 0x14dc09c80fb070e 0x4433f80530fca 0x1f7428987df0fb6) (w 0x196006850f0fc2 0x20f405684a50dcd 0xadc1eb87cf0e2a 0xa140068833055e))) (q (q (w 0x275c39a406b8bee 0x125c3b887e50a3a 0xcec142806b057e 0x1fac00880650152) (w 0x1f843ee85130fbe 0x10c006850f0712 0x1d046a387e680cb 0x14c3f282a70272)) (q (w 0xf8419d40718fb6 0x1f4c554807100f3 0x4433f804300ca 0x1f7428987df0fd6) (w 0x1f5c28783890fc2 0x373468b4043801a 0x1e5414185391cca 0x109c15b8daf1b32)))) (q (q (q (w 0x144c6f380c70cfe 0xf7c58c82f880cb 0x6c02586450fce 0xe243f087dd0022) (w 0x379c06387d70a1e 0x38dc03282bf0a26 0x6e00687db0086 0x14e40f780490fcd)) (q (w 0x4471b801b0fca 0x1f843ee87eb0fbe 0x343eb850f0712 0x144c0218de7018e) (w 0x3ec0ee8e9c8037 0xfec48c87e68093 0x1243f2842107e6 0xafc21382b7050e))) (q (q (w 0x1fac3ef87cd0022 0x143c1c487e10fba 0x379c063800d0fae 0x12600d85130086) (w 0x3ec1c384c10f9d 0x1f6c33f85370272 0x257417c4065801a 0x4409e828500d6)) (q (w 0x143c1c487e10fd6 0x379c063800d0fae 0x12400d85130086 0x1cf421f894680e3) (w 0x1c43f38d4707f6 0x6c02480650fca 0x1f7c3f587cd0022 0x143c1c487e10fba))))))) (q (q (q (q (q (q (w 0x379c063800d0fae 0x101200dc5130086 0x1ac19d4049801a 0x144c6f38049057e) (w 0x4c40734065801a 0x1944c687cb0676 0x379c00d80a90092 0x143c3f08043018e)) (q (w 0x343eb85130022 0x35cc71a89728037 0x1d2439e804b0de2 0x4e43f38d47010a) (w 0x14c3f28e370a6e 0x1f6c008867f1bce 0x1f8405387d30fbe 0x6c01a87d50a1e))) (q (q (w 0x343ee800d0a26 0x143c1da8aec8087 0x1e400d804302c6 0x3600687dd001a) (w 0xbdc2b8401b8066 0x10e10a85130cfe 0x2f842b88d81110d 0x3a7c32e819e8093)) (q (w 0x31dc1bc83af012a 0x2e4c0f981f70c4e 0x61c173804b00ae 0x235c19588d51ba6) (w 0x352436581d10086 0x3402488af070a 0x10e287801b0a26 0x10c024c6510151)))) (q (q (q (w 0x1c0c4ce814c8087 0x37ec0258b550df6 0x352459b88d71ba6 0x22bc44d886d070a) (w 0x143c008851307c2 0x2f844684053801a 0x6c02980659062 0x6e02480430a1e)) (q (w 0xadc0778df90dcd 0xa140068ad503a2 0x144c467804f008e 0x10b435c40438036) (w 0x6ec009829080a7 0x3401985f703a2 0xbc12582b28027 0x3bc37380870412))) (q (q (w 0x6f437e81f906fe 0x12c473882f0636 0x1e1c0e882af00ae 0x4c22082e70066) (w 0x6c00685130cfe 0x1e8458f8c5e8027 0x15e33f8d7f0f2a 0x235c22b86fb0569)) (q (w 0x226c4368b37058e 0x1e241f0890f1a92 0x4401985130c42 0x10c06680130a1e) (w 0x21b2035c01b001a 0x1e8c00a407187c2 0x144c33f857f0a6e 0x28a417a8c8c802b))))) (q (q (q (q (w 0x188c25d836d1b3e 0x144c2c186490c9e 0x7046c64079801a 0x4c41388b030096) (w 0x23543ff88d7003e 0x263403c83e1104e 0xbec2878011058e 0x1e6054800d002a)) (q (w 0x3da03ec3e11135 0x28c34686a3052e 0x15344df82410dde 0x209c6ea801f12e2) (w 0x41c025808511a6 0x1c41638079131a 0x1f40f2806b0152 0x33417d8057002a))) (q (q (w 0x10c00680130066 0xcc03280110036 0xaa2009c00d0a1e 0x319200dc5c5037a) (w 0xca009c0130a1e 0x7e289800d006a 0x12600980438092 0x124019801500ad)) (q (w 0xd40544015801a 0x375408140498ca2 0x24423380250096 0x963a4873d1392) (w 0x14847228e5b00c1 0x1c41f080251592 0x144c027801106e2 0x340198013014e)))) (q (q (q (w 0x194c006803300ae 0x144c0538de70086 0x4c00a801f0152 0x441f688d08023) (w 0x20c2008c50f001a 0x110c576866b1cb6 0x143c0088013001a 0x341f687dc8023)) (q (w 0x37c061400d8022 0xafc505883f187a 0x764006867f0b8a 0x3471180028023) (w 0x3404880028027 0x7e28988fb002b 0x144c0278013008d 0x351c0088748804b))) (q (q (w 0x4c1ae8ba305ca 0x340018133079e 0x4632880a90caa 0x1d041ed8d47111d) (w 0x3a1c5c1801d0dfe 0x2a41f086551d52 0x24417240138ca2 0x32945cd40138026)) (q (w 0x4c06d8ea90426 0x36c00e86fe8027 0x276443888890d3e 0x4400988f3113e) (w 0x195400f800d0006 0x1f4449a4011804a 0x123c0548955166a 0x19fc00880330ca2)))))) (q (q (q (q (q (w 0x312008c00d0006 0x194432a80a90652 0xc008801398a2 0x79c1df4011801a) (w 0x8a422e401d881e 0x7e289804f001a 0xc32a809118e9 0xef414f4025801a)) (q (w 0xe0446c89931302 0x223444988851cce 0x144c15c801f0cfe 0x222400680030a72) (w 0x4413084cf0caa 0x7e012800d0006 0x3400180f50799 0x7bc44740258a72))) (q (q (w 0x223444988851cce 0x13c00680030122 0x144c008801f004a 0x4404888888023) (w 0x4632a800d0006 0xc00880910065 0x201c3a64011801a 0x7e33f802f149a)) (q (w 0x4400680130005 0x2f6c65040118a1e 0x4e33f809f04ba 0x32c2012c011001a) (w 0x2da2021c5130cfe 0x44012818b1822 0x44024800d0006 0x200a008c50f0a26)))) (q (q (q (w 0x9643889d90212 0x29200dc6f10035 0xaa4290839b004e 0x26d44ce846718fa) (w 0x1c0c32184e5024a 0x2dcc62489250df6 0x6a013c2c90646 0x9841a6401b8cfe)) (q (w 0x10a02bc67f0093 0x15a021c0110a6e 0xb544b940578ef6 0xc0e780110a6e) (w 0x10e0198043001a 0x1e5420c84cd0ab1 0x196008867f1afe 0x964660806d0469))) (q (q (w 0x1ae00680030cfe 0x16d403083830039 0x13f4026801d92fa 0x37c6e6806b01ae) (w 0x187436f81cb018e 0x3400180651b8e 0x72036c513008e 0x1ac0f18c890a4e)) (q (w 0x31c06f8a5d1b9a 0x371c30e86df0396 0x19fc036883b00ca 0x11c00680030022) (w 0x23c63f406b8a26 0x34001867f04b6 0x154436406d80ca 0x94c171407181b6))))) (q (q (q (q (w 0x216a03cc3450686 0x1f6381899d0eea 0xc6c03e80790b69 0x16c01780bf02b2) (w 0x1c400e84d11b9a 0x144c0238011001a 0x18406b897d00d6 0x13345b3884a805f)) (q (w 0xbc00e8007039a 0x34001867f00e2 0x1940358513008e 0x1b400880d709fa) (w 0x16e402b401d809a 0xbe00680030022 0x136677834111b5 0x104c64287351439))) (q (q (w 0x11c008807102c2 0x27243a489690a26 0x1d9c26d40578e7a 0x4421a85990b2e) (w 0x13426f867b0472 0x144c023867f00ae 0x33040dc802f003e 0x745cc890904b2)) (q (w 0x44256800d0006 0x10c0358065066a 0x7c0128888803f 0x144c0238011013a) (w 0x1cc408c401f80d6 0x1dec11d809503ea 0xc12c80110cfe 0x9600681890082)))) (q (q (q (w 0x4433785951185 0x55421a84db004a 0x6e409580bf0312 0x4448482591982) (w 0x34001801d1732 0x7c035806509fa 0x236c2438026803b 0x7e4698827110a)) (q (w 0x6c39b87351cdd 0x340018dc90592 0x7c0548513008e 0x2f2c0548513008e) (w 0x11c00880710726 0x2a403580430a26 0x194c0624011803a 0x322400e80a90022))) (q (q (w 0x16f442f4011803a 0x4200dc4b7166a 0xa008c0150066 0x4e008800d0026) (w 0xc0c58c1100c9 0x540098011001a 0x14d40d187528007 0xe2878002801b)) (q (w 0xc41b40119a56 0x560018b7a8027 0x226c46d83db10d9 0x7e0018b3e803b) (w 0x363a012c2310fad 0x4402540278006 0x10e0018680805f 0xde429483b10aa9)))))))) (q (q (q (q (q (q (q (w 0x17242788b010b12 0x1bfa02bc0030a6e 0x10541e1405b854e 0x1860018163059a) (w 0x1361a0804d1215 0x20ea032c883008d 0x31da035c003035e 0xc75d406d8166)) (q (w 0x48436d84d880fb 0x269a043c0030236 0x8941e8408f8006 0xb6419e8cf10bc2) (w 0x37aa048c56305a6 0x19e204ac13f066a 0x27618d867b0732 0x64420580fd04a9))) (q (q (w 0xc28383b906ae 0x28e0018e3a813f 0x200a052c3db00bd 0x2a6001829908f2) (w 0x3ae2056c4f10219 0x3ac2ad40bf8006 0x57c57840c18006 0x3592061c48707f6)) (q (w 0x13f423c86750bfe 0x173c4068a270b86 0x30444140c58006 0xd140af83368193) (w 0x1fa2066c0030236 0x33e0018ac3181a 0x32402380cd047e 0x46c53b855b0172)))) (q (q (q (w 0x34da06bc0030602 0x2b406fca510bfe 0x28c06280d70152 0x211a062c1210236) (w 0xafc2b081bd040e 0x24841a185450a96 0x1d2439e823f0e0a 0x13dc1a089e90076)) (q (w 0x214611403b89be 0x101c399856b12b6 0xec26b841d0eae 0x1e6c3a986cd0a6a) (w 0x1dc14681830ea2 0x32400c80b9008e 0x49408d8a770ab6 0x241c15183010246))) (q (q (w 0x50c090880f108a 0x23c238403b8006 0xec47a84f31c76 0x314489880f0286) (w 0xaea01dc0030242 0x1ca407187050902 0x23cc04b87451a32 0x11c3b481d701ba)) (q (w 0x364107841d0096 0xf1c27e8479010a 0x203446d890b077a 0x48408d8905010e) (w 0x30a043c0030602 0x287464288090702 0xfec0af83be811f 0x152c16c81c4812f))))) (q (q (q (q (w 0x1c144ad8343010a 0x1b3439b87330a6a 0xa340c187570ea6 0x25c41c890112f6) (w 0x33204bc123024a 0xb4c16c81b7049e 0x209c2b18183162a 0x25c46b88d511a6)) (q (w 0x11c0478479083a 0x156c06480b90032 0x48c09281210236 0x1f72047c0030546) (w 0x350c02585c1031a 0x1ffc4688d2b0ac6 0x11c01388d711aa 0x21c04780a9085e))) (q (q (w 0xc04090811b14ee 0x5401d8b390006 0xee00180bf00fa 0x19606380db00c9) (w 0x1b243fa808794b6 0x96c1308274811f 0x13f423c80cf01be 0x21a04bc00314ee)) (q (w 0x21e48983930592 0x1ccc47989a30e89 0xe043e3846906e6 0x36c46d87eb00ee) (w 0x2414485887b00e6 0x34fc3ba4073877a 0x2724382873d0d16 0xfe243803f0e6e)))) (q (q (q (w 0x1c460e800110e1 0x10740238073007e 0x11e404b84d901b2 0xec047808709fa) (w 0x2fc09083050602 0xc03e80150236 0x1f941dc87c08077 0x18c19a407391da)) (q (w 0x18e2e5826119d6 0x2e92043caa51249 0x23e00185b907de 0x1f2204bc4f10409) (w 0xd6404640a98166 0xc6c51883c10b2a 0xfd434589d314a6 0x11cc441812f159e))) (q (q (w 0xc0d7842f00be 0x305406f84d48187 0x26041a689d30812 0x16e43bd85c3181a) (w 0x99c6e940c58006 0x12c0428c77018a 0x32603e806b0146 0x10a44bc8b970119)) (q (w 0x236c42a80210182 0x4402580851bfa 0x236001842f012e 0x288c37d80910689) (w 0xc1a060c6b50d5e 0xc7c1058dff130e 0xac437181b704fe 0xb64060816101a6)))))) (q (q (q (q (q (w 0x8405c8ac505a6 0x17043ee83731bfa 0x44025824b18ee 0x235446988270ac6) (w 0x11c01388db11ae 0x2fc03582a3011a 0xec00a80c90006 0x1ae0018b3900fa)) (q (w 0x21442d80490095 0x6bc2dc85c30ef6 0x252024c00300fa 0x21d439a88710002) (w 0x270c0d783db00e2 0x1bec05280470d66 0xc00a807d0d5e 0x25615e808e811b))) (q (q (w 0x11c031842f012e 0x6bc00a807100aa 0x214025800300fa 0xec024808d02c2) (w 0x274c188404980d6 0xc2178acf011e 0x18e038804680ab 0xc06381af00aa)) (q (w 0x7437d86af02c2 0xec03e80150092 0x137c080401d80d6 0x1266a38cef08fa) (w 0x1fac02acb971279 0x31c065812f159e 0x1243a4896902c2 0x25c217890b11e6)))) (q (q (q (w 0x124447408d8006 0x30c06380871112 0x6bc04b86fb0e7a 0x23e001805f0592) (w 0x30ac529803116cd 0x5840638acf08f6 0x172c046808f0d5e 0x17c23980850096)) (q (w 0xc600181af085e 0x1341be83fb01a9 0x214421d837311e6 0x1dc19c8b2303d6) (w 0x242c43d8381010e 0x5447e89051126 0x1ad44d1801d00d6 0xec0b086af0e7a))) (q (q (w 0x1cd46a38900811b 0x2764043408f890e 0x1e2052c88910e2 0x21dc3e9809d032e) (w 0x134a03cc00310ea 0x222c4478657052a 0x1a2c04389cf068e 0x13c449b80790592)) (q (w 0x694046808f014a 0x2a1451186fb0e7a 0x1ad435789311386 0x11c03881610d66) (w 0x1ac01d80150062 0xc00e807d035e 0x2b3c02a87dc803b 0x21c06380cb025e))))) (q (q (q (q (w 0x10bc02f82c9110a 0x21a018c003035e 0x21b444286d700e2 0x236c018804700fa) (w 0x1f4035803b003a 0x1d243828796803b 0x137c27d851d00fe 0x24f447a83c10ade)) (q (w 0x1fb4097847d0946 0x31c06d80cb008e 0x233443e82c9010e 0x1ac00e88951226) (w 0x2fa00ec07d0076 0x33fa00ec01d0ca6 0x10bc04a403189fe 0x156649802e8077))) (q (q (w 0x2b3c471401d803a 0xc72035c003085e 0x350c35840798006 0x21e0018163035e) (w 0x16e475b877b16b5 0x31945128c4a811b 0x184414d409592fa 0x16b4498876b0cea)) (q (w 0xfc44b2872313f6 0x176452f829a813b 0x1ccc4e48a230f0a 0xef426a841d08d2) (w 0x57404a83f3013a 0x2c0e488d10702 0x33b41d08b2d016a 0x2344778927041e)))) (q (q (q (w 0x12b40b480ad1062 0x3aec64483a312fa 0xc00a801d02ee 0x1ce0398e6e812b) (w 0x2963bc85ff0b51 0x9cc68f8379046e 0x1e6c33880fd010e 0x12b4279832102c6)) (q (w 0x27205ac0031d76 0x158c1c084d5077a 0xfcc0878411085a 0x19c41b9809f00f2) (w 0x13cc00581c902c6 0xcea03cc003095a 0x18405a80790b6e 0x1cc75d84ad09e6))) (q (q (w 0x5bc0bb80950642 0xc00a801d02e6 0x22640468ca280e7 0x1dbc21f8be280f3) (w 0x10da046c4870ed6 0x18440a4848b083a 0x2c0e486750cf6 0x16b4044800309fa)) (q (w 0x23410e85d9047e 0x1e4452810b0ac6 0x83c676881f006e 0x3aec329806909fa) (w 0x21fc40e889b0e76 0x319400a88a30dc2 0x22a444f848712fa 0x7400581c900e6))))))) (q (q (q (q (q (q (w 0x2945c540698006 0x2842d681d280f3 0x1e41bc843909fe 0x21c13983f308fa) (w 0x194c455867101fa 0x18445285631d76 0x7240b1889b09e6 0x21fc40e88990016)) (q (w 0x1b8400a88a31152 0xc034801d00e6 0xb141288346803b 0x1a659a87dc80c3) (w 0x188423587f30c8d 0x2a52039c003085e 0x350a03cc52b1786 0x66c03c40878326))) (q (q (w 0xc4c240798006 0x1e940c580668113 0x2560cc844480cf 0x362204eca4f11b5) (w 0x2bd2050c85b00ee 0x58c1aa825704ba 0x2bd412e8ca0814b 0x2a5205ac1631822)) (q (w 0xc03c84010962 0x14b455a841a8173 0x13f457e40c18006 0x91c12181a88187) (w 0x326439a81428193 0x25b2066c0331cde 0x6ac00640c98192 0xaac2b18a42801b)))) (q (q (q (w 0x23546ea88db001a 0xcc0428081037e 0x494091815f060a 0x30c3f640cf8caa) (w 0x15bc0448595127a 0x30aa06ac42f09ee 0x35656780d5026e 0x194239842f025e)) (q (w 0x27c40658015014e 0xc06d8047018e 0x3752032c6530caa 0x322024cd6b0092) (w 0x6fc18188d511a6 0xaac042808100f6 0x1a5432a80490193 0x1cf435a86d90d66))) (q (q (w 0x195448481610d5e 0x37c40478dd48093 0x1acc4e186950192 0x1abc39e86b50db2) (w 0x12c024804702c2 0x9e400640498066 0xaac2a3808100f6 0x23b44778c6d124e)) (q (w 0x1a5454280490caa 0x33c03281610d66 0x54008804b014e 0x440258b470066) (w 0x19c641400d814e 0x3264259880c8093 0xbac57640658066 0x382c05283331942))))) (q (q (q (q (w 0x1c72033c25d02c6 0x88c61c863f0586 0x2e541ea89a30f0a 0x2c8439989c90bc2) (w 0x50c233808d07f6 0x2f5473784870ea2 0x19c08e88451abe 0x5ac0b8804900ca)) (q (w 0x72406d816302ea 0xcc053808b0016 0x19aa024c0150b96 0x1246448067016a) (w 0x194c64680498b96 0x3742032c00d0caa 0xccc1078ced0a06 0x358c3ee87ff09fa))) (q (q (w 0x5c403280850006 0x194c024804b02d6 0x12c6fe800d0caa 0x3432a86530092) (w 0x1260018e3b001b 0x358c2dc80c31299 0x32c06a40658096 0x4bc02f8473085e)) (q (w 0x31c00a80a71106 0x18c32a86530006 0x312031c655014e 0x546b1803b04d2) (w 0x299402580330caa 0x3114062403b801a 0xec02380cd1a6e 0x1acc4e18655002a)))) (q (q (q (w 0x194532806302c2 0x381201dc00d0092 0x3fa031c00d0146 0x19546b180c504d2) (w 0x299402580630076 0xff2006c00d0092 0x20415582a90526 0x2fa01dc0510382)) (q (w 0xec0b0400d801a 0x34da01dc9690de2 0x4629c88d90022 0x11a024cd510205) (w 0x31c190807100d6 0x1460068015014e 0xcfc02580750f35 0x5447180971a56))) (q (q (w 0x3419080bf0caa 0x5f43a840638006 0x14ac08d847d1646 0x29c0c984f3010e) (w 0x341908033002a 0x2ab44c540658006 0x484642807f015a 0x3419085150236)) (q (w 0x9b45c5406780ca 0xc29580c108fa 0x13c46d2814280d7 0x194c0cc80b300d6) (w 0x11c033800d0642 0x2fc32a805100c6 0x2b742ca860c80d7 0x196c21689ed09aa)))))) (q (q (q (q (q (w 0x2ad470984bd1596 0xc278898b0a56 0x7fc04e8a4680e3 0x21e46b88d511b6) (w 0x39e41c080a1138d 0x24c404380710336 0xcea043c1610d66 0x21c64c87510462)) (q (w 0x58435989c300d6 0x18c023806500ce 0x19540288033002a 0x18e0068321017e) (w 0x1dc23e80790f5d 0x11c0908381138e 0x4436805f0fea 0x29c190806310ea))) (q (q (w 0x1954028800d002a 0x29c0be4001817e 0x400a801080c7 0x20c12f80488023) (w 0x214233804b0e6e 0x22344428d110702 0x1260238033002a 0x13c42dc82fd0061)) (q (w 0x5c0b040318006 0xe4c023804900ce 0xc464c87510676 0x14404a8941008e) (w 0x170c0068015014e 0x4600880330002 0xd9c1b1899308e9 0x600085c30022)))) (q (q (q (w 0x32008c0030739 0x18c6b1401781ba 0xcea023c00d0066 0x11c038807f02ca) (w 0x40058163001a 0x12c036807d0066 0x34190800d002e 0xc21881048003)) (q (w 0x1cdc3788098801b 0x11e001847a802f 0x1372024c00309b1 0xc558404b8006) (w 0x18e0018ac280a3 0x316a032c0030e2d 0xc39040678006 0x1c60018a6680d7))) (q (q (w 0x294a03bc0031831 0xc1d2407d8006 0x21e0018c2a80ff 0x32ba046c0031539) (w 0xc3b2408f8006 0x266001855a812b 0x174a010c0030041 0xc4bc409d8006)) (q (w 0x28e001823c8143 0x52a052c0031229 0xc30a40ad8006 0x2d600184368167) (w 0x3a8205fc00302f1 0xc05540c18006 0xe00180b68157 0x239a05bc22703bd))))) (q (q (q (q (w 0x89c10c40c3844e 0x32611381a0818b 0x31da066c00b0391 0x31c02340cf8772) (w 0x24841548a4106f6 0x9206ac1c1136a 0x15fc0ed40258e76 0x36254800c81af)) (q (w 0x601980010039 0x200ec0991359 0x1144000403385f6 0x366014804e8133) (w 0x206ec53b0001 0x85c00040df9742 0x39e09a800081c3 0x2074c1310001))) (q (q (w 0xcb400040eb8616 0x3de18a800081eb 0x207cc3170001 0xcc400040fb8626) (w 0x3fe18c800081fb 0x2080c2850001 0xa240004105865e 0x4261848000820f)) (q (w 0x2085c30d0001 0xcc35f406780ce 0x44601986c2821b 0x2035c06b0001) (w 0x202c000407180e2 0x46667a8000822f 0x2046c08d0001 0x23c000411d9a2a)))) (q (q (q (w 0x4866f08000811f 0xbba04ac0950001 0xcac00041238066 0x30e0618000824b) (w 0x2051c0a30001 0x51400041278a2e 0x45608a80008253 0x2095c9290001)) (q (w 0x17dc000412d93ca 0xd601a80008263 0x2099c033034d 0x30400041358892) (w 0x4de73280008183 0x209cc1d10001 0xa44000413b841a 0x40e0198102827b))) (q (q (w 0x2055c0ab0001 0x2664000402b8056 0x60c78000827f 0xf2019c0330075) (w 0xee21781c30166 0x50200ec01d0ed1 0x1b5a059c4ed085a 0x1bc42a681030106)) (q (w 0xc57f408381b6 0x58c09484ad0172 0x9601288a88007 0x154205cc1290d61) (w 0x4fc1f18b0702b6 0x4a64dc83428207 0x25621a822b0129 0x24bc0578007010d))))))))) (q (q (q (q (q (q (q (w 0x111c0968035051e 0x6542ab4007805e 0x161c03b40af85d6 0x1c44008649159a) (w 0x1de0818c5080e3 0x28605280a10189 0x37f4649803f11b5 0x215201fc04f004e)) (q (w 0x2aa40118dfd1022 0x274c01f813b0142 0x12c024841d09be 0x1dc07080430b3e) (w 0xbc18d810901fa 0x10c2cf80488047 0x362011c02309e2 0x35ac4528b2f0252))) (q (q (w 0x3f403b802310ee 0x8e017831b0212 0xa3c04785990c51 0x8e003802301f6) (w 0x113a01fc461045d 0x21436b40238046 0x24fc37d89750093 0xbc0038055007e)) (q (w 0x324a01fc02f037e 0x2342025c02f000e 0x1b5c3ee8a2b06e6 0x8b4042804f1b1a) (w 0xfc0038c770052 0x2d1c017804b0496 0xfe01781bf005e 0xfc05a892f01fd)))) (q (q (q (w 0x8e2278023000e 0x363404280690709 0x1c230802f00c6 0x1e017804b0046) (w 0x1e0038b47005d 0x8e10f86d10265 0x1c01fc1bf005d 0x9dc16082a4800f)) (q (w 0xbc00384468097 0x34413e4007803e 0x1a66388dd280c7 0xd203bc1950269) (w 0x42c3c9408f8052 0x170c6ee85b91326 0x12c031821a8143 0x209c6ff824b00c2))) (q (q (w 0x6fc6498dd511a6 0x1b6437d80850102 0x1acc35a86af0d2a 0x46c017804f16f2) (w 0x1c22780a1011e 0xbc5a380290a72 0x38439c404b802a 0x37408c4061878e)) (q (w 0x68c0698ad280c7 0x100c0d6841f023e 0x1343ba84e709c6 0x2ec017404d890e) (w 0x3da050c04b011f 0x19c07380610ce6 0xb9c038406181c2 0x374c092811d0162))))) (q (q (q (q (w 0x4e40178085027a 0x4e409b83750096 0x54025802f00c2 0x18601786511492) (w 0x227c44e848703dd 0x228c452889b1152 0x17453582e080cf 0x1d243bb878f0a3a)) (q (w 0x2afc026405d890e 0x1c146ff807b0122 0x121c00c8ac500ba 0x236c46787ff0042) (w 0x2354469882711a2 0x1964017824b004e 0x6fc053806700c6 0xa400a804b005e))) (q (q (w 0x7bc47a401980c2 0x314c48388dd0756 0x643288e731cea 0x6600a802900c2) (w 0x158c2e080cf0fb9 0x9c46a88db119e 0xa400a802f0142 0xbc0df801900c2)) (q (w 0x2fa00cc01f089e 0x3d4430402188fa 0x5ac6fe402981be 0x2a43f6404b8596) (w 0x1760bb8dfc809b 0x12e00580350095 0x5940b386510099 0xbc074804b0596)))) (q (q (q (w 0x2c01a8015000e 0x3a4363404b8032 0x12c00a80070032 0x172025c08f000f) (w 0x640b1804b0172 0x1e0178007014e 0x375200cc5a101f1 0xacc3818c6d1a3a)) (q (w 0x1f72025c24b1bfe 0x3fa026cdd51042 0x6cc070808d0c0a 0x1c310836b0256) (w 0x18663b802e80bb 0x17404980e70365 0x116a02ec00706d6 0xbcc26f82ad08fa))) (q (q (w 0xbc3108e030cf2 0x247416f4067800e 0x35242c7806f0bba 0x1e2402c80390086) (w 0xdac03380fd1afe 0x1c369807300c2 0x30a02cc05d000a 0x2ac039813901de)) (q (w 0x176003802f002a 0x19e44882ad05e5 0x19c02c8d490d95 0x1c02e86d300e6) (w 0x1643bc8a9280b3 0x1c310805d00ce 0x11bc04a801880b3 0x220c04680ed1842)))))) (q (q (q (q (q (w 0x164003842f0e0e 0x136042804c8033 0x1c441805f018e 0x25d437d89b5005e) (w 0xbc00c802d16da 0xac63280591552 0x10bc0434019800e 0x640038b891ae2)) (q (w 0x14d406a8e7e8033 0x10bc02f810d0e26 0x25d437d8007005e 0xac00c802d16da) (w 0x1645548659000e 0x2d1a00cc02f18ca 0xdec23387370106 0x14dc0e380b7037a))) (q (q (w 0x13c003802f0b92 0x215432281be805b 0x31945548b6d0c76 0x21431f88da80bb) (w 0xdec23389c90f0a 0x7542ce80f30ac2 0x348402e802d0012 0xbc00c804f1bce)) (q (w 0x319402c8aa9000e 0x1dec5ad8ae88033 0x1d404287b911b6 0x16e44a08d211926) (w 0xbc63280190b86 0x6602c8aa9000e 0x14dc035809700ad 0x37546c6402d800e)))) (q (q (q (w 0x1c04b4057810a 0x1345a3405d8032 0x6fc4ba86fb136a 0x27a026caa91926) (w 0x12b414e81150986 0xc40264067800e 0xb402e8de700ce 0x164003802f0032)) (q (w 0x1c04280a28033 0x6600c802d805e 0xd6c04d898d0245 0x209c3ee815711ba) (w 0x2146fe86af0d42 0x1bec37f807b0102 0x21b2018c1bf12ea 0x13601387dd058e))) (q (q (w 0x640178c930062 0xc600f8c651712 0x32462f857d1761 0x1724017805301ae) (w 0x25d2029c0070a6e 0x235c43688db00b6 0x1c0178055004e 0x1942c4845280b3)) (q (w 0xa7407484f30182 0x1c29b8163095a 0x16c009805880b7 0x379c01880531552) (w 0x15c43640139712 0x4c64980850fba 0xc6003802b005e 0x1d4c3b08a3504f5))))) (q (q (q (q (w 0x1bec1a183250cbe 0x26d4122875d0f1e 0x32c15489710066 0x21b46ea88d511ba) (w 0x234c41388d10fba 0x173c0178007004e 0x324c6328031009a 0xc601780190026)) (q (w 0x4a43a486651591 0x375446a88dd0066 0x21446887dd10da 0x379c026802f000e) (w 0x31946498031009e 0xc60098019005e 0x10541a182ff1611 0x6d44da87b90df6))) (q (q (w 0x80c4b882a900ea 0x9c3ee886d1baa 0xc402a802f0032 0x6602a804d0026) (w 0x1f5c45180170049 0x2d2c0108466802f 0x7041c082a90dde 0x2aa408780171c12)) (q (w 0xa742088de7015a 0x2c06684ad0116 0x4c018801902c6 0x187a009c02d005e) (w 0x39fc0174017820a 0x4842c785748033 0x2e72010c0350132 0x9606a87851b0e)))) (q (q (q (w 0xafc1a78263024d 0x640108611004a 0x1c7c29a8017033a 0xbc031842f0222) (w 0x7c01581050cb2 0x2642e4803500e6 0xbc5a38013000e 0xd200bc013014e)) (q (w 0x5c0038013012e 0x1c1c2cd846e802f 0x4bc416807f1ae2 0x1c2178013014e) (w 0x9628e8dfc8043 0x1c06580330e92 0x22426f861b005e 0x64010847d0936))) (q (q (w 0x10c0178015085e 0xbc0538b47000e 0x9c46d402d8026 0xcc3ae85470ac6) (w 0xbc0e080070196 0x6401d85330c36 0x5c053842f011a 0x7c015802f002a)) (q (w 0x17c01680070026 0xae00980a7000e 0x2b243dc80011c89 0x55c01987491d16) (w 0x9c46b88d511a2 0x29c0278007005e 0x2d1c017861b0026 0x379c00b802f003e))))))) (q (q (q (q (q (w 0x5400980a70056 0x238c24f8020802f 0x5c00a800713c2 0x31dc0cd80688043) (w 0x4c00b802f004e 0x66c2e180108057 0x1a142b18c7711ae 0x9c6ea88d511b6)) (q (w 0xac0278017005e 0x5400980a70042 0xbc5a3802f0c36 0x3342008c013014e) (w 0x4335401784c6 0x6009801115da 0xc0088163017a 0xe0008011000e))) (q (q (w 0x14420580451b9d 0xa457f800b0006 0x4c000801102c6 0x35fc01c80168043) (w 0x234075860d0366 0x84095842d0166 0xd4001861f0c5e 0xa457f80790016)) (q (w 0x44000800702c6 0x1c3c440018026 0xe00080070036 0x10bc006808d19c5) (w 0x1c000802f1222 0x362308a2a8017 0x92c3ff8a3d11b9 0x112a008cc93010a)))) (q (q (q (w 0x209c46e8b0903e2 0xb043278561010a 0x11fc00682bf058a 0x324c008824b090a) (w 0x4e0178dfd037e 0x27408d80110695 0x4c23e8b350782 0x401780db1bfa)) (q (w 0x54001800b009e 0x12a008c02f168e 0x176c33086630046 0x2374019807b0eee) (w 0x9c46a88d3104e 0xb14160864f0ac2 0x154125800d057e 0x13c0018007005e))) (q (q (w 0x2c0178dfd002a 0xe005804f01b6 0xfa005c4fb0181 0x440058b350006) (w 0xe0178b470002 0x4c405580e30ba9 0x4080885905d2 0x7c0014011800e)) (q (w 0x20b467140038022 0x1c217808d005e 0x1d6c4ce80248023 0x394023837b1482) (w 0x137c01d803d0a66 0x129c1e0808900fa 0x64008847d127a 0x1c2178113011a))))) (q (q (q (q (w 0x5401780030002 0x92c024800c8027 0x13c0178dfd00aa 0xc00a8013007e) (w 0x3552009c02f168e 0x18f42338ceb0cbe 0x8fc18d87370f1e 0x340948033090e)) (q (w 0x1b5c6ea88d511b6 0x1c0178c93004e 0x4c4a0804f01b6 0xbc6fe80150006) (w 0x72006c02f168e 0x3409880ab192a 0x400380150006 0xbc03680008007))) (q (q (w 0x37f401740038006 0x36001805502ee 0xfa42058085186d 0x3a400580b315ee) (w 0x40068163005e 0xe0038003095a 0xc000807700c1 0x2bc07a83c48017)) (q (w 0x3c1db85030082 0x29c00380f1007a 0x360008003032a 0xc0ca802700d1) (w 0x544044400f8002 0xf40088037127a 0x1c2178113011a 0xc0ca80150016)))) (q (q (w 0x45a008c00f0002 0x1e0038107012a 0x241318e5d19a1 0x6540028037141a) (w 0x32000c0010006 0x492001c001000e 0xc0178001010a 0x31dc005800f0022)) (w 0x178a81005e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h59 h61 h79 h86 h90 h95 h103 h109 h114 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2575691 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3950,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1010 82),Z2025,Z2947⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z4051,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,Z1260,Z2226,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z597,Z4154,Z597,Z597⟩,(R u61 Z1457 61),Z2368,Z3617⟩,⟨Z792,Z1763,Z2690,Z3849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3990,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1087 18),Z2068,Z2992⟩,⟨⟨(R u1 Z421 1),Z4071,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1311,Z2255,Z3434⟩,⟨(R u15 Z621 15),Z1503,(R (R Z2460 u47 47) u64 64),Z3680⟩,⟨(R Z827 u79 79),(R u34 Z1810 34),(R u117 Z2745 117),Z3875⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,Z1184,(R u34 Z2128 34),Z3111⟩,⟨⟨Z498,Z4096,Z498,Z498⟩,Z1395,(R u109 Z2303 109),Z3493⟩,⟨Z692,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3760⟩,⟨Z935,(R u117 (R u109 Z1886 109) 117),(R (R Z2805 u86 86) u114 114),Z3912⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4032,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1218,Z2179,(R u61 Z3185 61)⟩,⟨⟨Z542,Z4116,Z542,Z542⟩,Z1426,Z2341,Z3559⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),Z2647,Z3800⟩,⟨Z966,(R u98 Z1942 98),(R (R Z2884 u55 55) u64 64),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,Z2051,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z393,Z4056,Z393,Z393⟩,Z1280,Z2230,Z3321⟩,⟨⟨Z601,Z4162,Z601,Z601⟩,Z1478,Z2374,Z3632⟩,⟨Z814,Z1770,(R Z2696 u114 114),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3994 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1130,Z2093,(R (R Z3013 u90 90) u114 114)⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1366 u31 31) u59 59),Z2259,Z3446⟩,⟨Z650,Z1515,(R Z2482 u128 128),Z3688⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),(R (R u117 Z2751 117) u125 125),Z3898⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4017,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1190,(R u34 Z2137 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z513 15),Z4100,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1401,(R u109 Z2309 109),Z3500⟩,⟨Z705,Z1643,(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨Z941,Z1905,(R u127 (R u117 Z2843 117) 127),Z3917⟩⟩,⟨⟨⟨Z282,Z4036,Z282,Z282⟩,Z1228,(R (R Z2196 u47 47) u59 59),Z3196⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,Z1430,Z2345,Z3572⟩,⟨(R u15 Z780 15),(R u34 Z1723 34),Z2655,Z3823⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),(R Z2907 u128 128),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3981,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1063,Z2055,Z2965⟩,⟨⟨(R Z402 u71 71),Z4062,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1286 u90 90),Z2236,Z3327⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,(R (R Z1495 u95 95) u125 125),(R u127 Z2414 127),Z3641⟩,⟨Z818,Z1792,(R u117 Z2729 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,(R u109 Z2103 109),Z3071⟩,⟨⟨(R u65 Z447 65),Z4081,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1381,Z2266,Z3462⟩,⟨(R u109 Z654 109),Z1536,(R Z2487 u128 128),Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z2768,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4021,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1200,(R u98 Z2154 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u15 Z524 15),(R Z4105 u103 103),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1406,(R u109 Z2317 109),Z3517⟩,⟨Z716,(R (R Z1655 u95 95) u128 128),Z2633,Z3773⟩,⟨Z951,(R u34 Z1917 34),Z2871,Z3922⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z4041,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,Z1235,Z2205,Z3222⟩,⟨⟨(R Z564 u79 79),Z4138,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1440,(R u109 Z2358 109),Z3579⟩,⟨(R u15 Z784 15),(R u98 Z1732 98),Z2670,Z3829⟩,⟨(R u18 Z985 18),(R (R Z1979 u47 47) u55 55),(R u61 Z2917 61),Z3942⟩⟩⟩,⟨⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R Z1070 u86 86),(R Z2059 u103 103),Z2977⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,(R u18 Z1297 18),Z2250,Z3337⟩,⟨Z617,(R (R Z1499 u95 95) u125 125),Z2448,Z3665⟩,⟨Z822,Z1799,(R u117 Z2736 117),Z3871⟩⟩,⟨⟨⟨Z173,Z4009,Z173,Z173⟩,(R (R Z1179 u71 71) u95 95),Z2117,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,(R Z1391 u123 123),Z2270,Z3467⟩,⟨Z671,(R (R Z1552 u86 86) u90 90),(R Z2538 u114 114),Z3745⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),(R u117 Z2781 117),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4026,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1214,(R u98 Z2161 98),Z3177⟩,⟨⟨(R u15 Z530 15),(R Z4111 u103 103),(R u15 Z530 15),(R u15 Z530 15)⟩,Z1412,(R (R u109 Z2326 109) u125 125),Z3540⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),Z2643,Z3789⟩,⟨Z961,(R u98 Z1932 98),(R (R Z2880 u55 55) u64 64),Z3926⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4047,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1247,(R Z2221 u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z590,Z4145,Z590,Z590⟩,(R Z1446 u90 90),(R u109 Z2363 109),Z3613⟩,⟨Z788,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2679,Z3833⟩,⟨(R u82 Z1000 82),Z2016,(R u61 Z2929 61),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3952,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),Z2028,Z2948⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z4052,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,Z1273,Z2227,Z3317⟩,⟨⟨Z598,Z4155,Z598,Z598⟩,(R u61 Z1465 61),Z2369,Z3618⟩,⟨Z793,Z1764,Z2691,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3991,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1089 18),Z2080,Z2994⟩,⟨⟨(R u1 Z423 1),Z4073,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1341,Z2256,Z3437⟩,⟨(R u15 Z630 15),Z1504,(R Z2461 u64 64),Z3683⟩,⟨Z830,(R u34 Z1812 34),(R (R u117 Z2747 117) u125 125),Z3881⟩⟩,⟨⟨⟨Z185,Z4014,Z185,Z185⟩,Z1186,(R u34 Z2131 34),Z3113⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4097,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1398,(R u109 Z2304 109),Z3495⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),Z2594,Z3761⟩,⟨Z936,(R u109 Z1887 109),(R u127 (R u117 Z2834 117) 127),Z3914⟩⟩,⟨⟨⟨Z267,Z4033,Z267,Z267⟩,Z1225,(R (R Z2191 u47 47) u59 59),(R u61 Z3186 61)⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,Z1427,Z2342,Z3560⟩,⟨Z777,(R u98 (R u65 Z1692 65) 98),Z2652,Z3813⟩,⟨Z967,(R u98 Z1943 98),Z2897,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3958,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1025,Z2052,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z395,Z4057,Z395,Z395⟩,(R Z1282 u90 90),Z2231,Z3323⟩,⟨⟨Z604,Z4163,Z604,Z604⟩,Z1479,Z2375,Z3635⟩,⟨Z815,Z1780,(R Z2697 u114 114),Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u7 Z1135 7),Z2094,(R (R Z3015 u90 90) u114 114)⟩,⟨⟨(R u65 Z440 65),Z4078,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1367 u31 31) u59 59),Z2261,Z3449⟩,⟨(R u109 Z651 109),Z1516,(R Z2484 u128 128),Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R (R u117 Z2752 117) u125 125),Z3899⟩⟩,⟨⟨⟨Z194,Z4018,Z194,Z194⟩,Z1191,(R u98 Z2145 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u15 Z518 15),Z4101,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1402,(R u109 Z2311 109),Z3501⟩,⟨Z713,Z1646,(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨Z948,(R u34 Z1910 34),(R u127 (R u117 Z2847 117) 127),Z3918⟩⟩,⟨⟨⟨Z288,Z4037,Z288,Z288⟩,(R Z1229 u86 86),Z2198,(R Z3203 u64 64)⟩,⟨⟨Z558,Z4123,Z558,Z558⟩,Z1437,(R Z2354 u45 45),Z3575⟩,⟨(R u15 Z781 15),(R u34 (R Z1729 u2 2) 34),Z2656,Z3826⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R Z2909 u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u117 Z1064 117),Z2056,Z2966⟩,⟨⟨(R Z403 u71 71),Z4063,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u18 Z1290 18),Z2240,Z3328⟩,⟨⟨Z614,Z4167,Z614,Z614⟩,(R (R Z1496 u95 95) u125 125),(R u127 (R u109 Z2420 109) 127),Z3642⟩,⟨Z819,(R Z1794 u103 103),(R u117 Z2730 117),Z3868⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4003,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R Z1176 u71 71) u95 95),Z2106,Z3085⟩,⟨⟨(R u65 Z449 65),Z4082,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1388 u95 95),Z2267,Z3463⟩,⟨(R u109 Z663 109),Z1542,Z2488,Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),Z2769,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4022 u103 103),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1202,(R u98 Z2157 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u15 Z525 15),(R Z4106 u103 103),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1407,(R u109 Z2320 109),Z3524⟩,⟨Z719,(R (R Z1656 u95 95) u128 128),Z2636,Z3774⟩,⟨Z952,(R u34 Z1918 34),Z2872,Z3923⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z4042,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,Z1236,(R Z2217 u123 123),Z3223⟩,⟨⟨Z565,Z4139,Z565,Z565⟩,(R Z1441 u90 90),(R u109 Z2359 109),Z3582⟩,⟨(R u15 Z785 15),(R u98 Z1735 98),Z2671,Z3830⟩,⟨(R u82 Z997 82),Z2011,(R u61 Z2918 61),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z1081 18),(R Z2060 u103 103),Z2978⟩,⟨⟨(R u1 Z411 1),(R Z4067 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1303 18),Z2252,Z3339⟩,⟨Z618,Z1500,(R (R Z2456 u47 47) u64 64),Z3668⟩,⟨Z823,(R u34 Z1800 34),(R u117 Z2738 117),Z3872⟩⟩,⟨⟨⟨Z174,Z4010,Z174,Z174⟩,(R (R Z1180 u71 71) u95 95),(R u34 Z2119 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z478,Z4091,Z478,Z478⟩,(R (R Z1392 u95 95) u123 123),Z2271,Z3488⟩,⟨Z677,Z1606,(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90) u114 114),Z1850,(R u117 Z2782 117),Z3907⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4028,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1215,(R u98 Z2163 98),(R u61 Z3182 61)⟩,⟨⟨(R u15 Z531 15),(R Z4112 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1413,(R (R u109 Z2327 109) u125 125),Z3542⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3791⟩,⟨Z962,(R u98 Z1936 98),(R (R Z2881 u55 55) u64 64),Z3927⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4048,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1248,(R Z2222 u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z593,Z4147,Z593,Z593⟩,Z1447,(R u109 Z2364 109),Z3614⟩,⟨Z789,Z1746,Z2680,Z3842⟩,⟨(R u82 Z1007 82),Z2019,(R u61 Z2931 61),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3953,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),Z2029,Z2958⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R Z4053 u103 103),(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,Z1274,Z2228,Z3318⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,(R u61 Z1466 61),Z2370,Z3619⟩,⟨Z795,Z1765,Z2692,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3992,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1094 18),(R Z2089 u45 45),Z2997⟩,⟨⟨(R u1 Z424 1),Z4075,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1363 u31 31) u59 59),Z2257,Z3439⟩,⟨(R u15 Z632 15),Z1513,Z2466,Z3684⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),(R (R u117 Z2748 117) u125 125),Z3895⟩⟩,⟨⟨⟨Z186,Z4015,Z186,Z186⟩,Z1187,(R u34 Z2134 34),Z3117⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4098,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1399,(R u109 Z2306 109),Z3496⟩,⟨Z698,(R (R Z1630 u31 31) u64 64),(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨Z938,(R u117 Z1888 117),(R u127 Z2837 127),Z3915⟩⟩,⟨⟨⟨Z275,Z4034,Z275,Z275⟩,Z1226,(R (R Z2193 u47 47) u59 59),(R u61 Z3187 61)⟩,⟨⟨Z547,Z4120,Z547,Z547⟩,Z1428,Z2343,Z3561⟩,⟨(R u15 Z778 15),(R u98 (R u65 Z1694 65) 98),Z2653,Z3816⟩,⟨Z970,(R u98 Z1944 98),Z2898,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u53 53),Z2053,(R Z2963 u125 125)⟩,⟨⟨(R Z400 u71 71),Z4059,(R Z400 u71 71),(R Z400 u71 71)⟩,(R Z1283 u90 90),Z2233,Z3324⟩,⟨⟨Z607,Z4164,Z607,Z607⟩,Z1481,Z2381,Z3637⟩,⟨Z816,Z1781,(R Z2699 u114 114),Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3996,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u7 Z1141 7),(R u109 Z2096 109),(R (R Z3016 u90 90) u114 114)⟩,⟨⟨(R u65 Z443 65),(R Z4079 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1369,Z2262,Z3452⟩,⟨Z652,Z1529,(R Z2485 u128 128),Z3706⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),Z2753,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4019,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1192,(R u98 Z2148 98),(R Z3121 u123 123)⟩,⟨⟨(R u15 Z519 15),Z4102,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1403,(R u109 Z2313 109),Z3505⟩,⟨Z714,(R Z1653 u95 95),Z2623,Z3769⟩,⟨Z949,(R u34 Z1911 34),(R u127 Z2850 127),Z3920⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R Z4038 u103 103),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R Z1230 u86 86),Z2200,Z3220⟩,⟨⟨(R Z559 u79 79),Z4135,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1438,(R u109 Z2356 109),Z3577⟩,⟨(R u15 Z782 15),(R u98 Z1730 98),Z2664,Z3827⟩,⟨(R u18 Z982 18),(R u7 Z1965 7),(R Z2910 u128 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u117 Z1065 117),Z2057,Z2968⟩,⟨⟨(R Z404 u71 71),Z4064,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u18 Z1293 18),Z2241,Z3333⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),Z2435,Z3651⟩,⟨Z820,(R Z1795 u103 103),(R u117 Z2732 117),Z3869⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4005,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1177 u95 95),(R u109 Z2109 109),Z3086⟩,⟨⟨(R u65 Z450 65),Z4085,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1389 u95 95) u123 123),Z2268,Z3464⟩,⟨(R u109 Z664 109),(R (R Z1547 u86 86) u90 90),(R Z2513 u53 53),Z3722⟩,⟨(R u18 Z894 18),(R u98 Z1839 98),(R Z2776 u53 53),Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4023,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1203,(R u98 Z2158 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z528,(R Z4108 u103 103),Z528,Z528⟩,Z1410,(R (R u109 Z2323 109) u125 125),Z3536⟩,⟨Z720,(R (R Z1657 u95 95) u128 128),(R Z2641 u123 123),Z3784⟩,⟨Z953,(R u34 Z1922 34),Z2875,Z3924⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z4044,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,Z1238,Z2218,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z571,Z4140,Z571,Z571⟩,(R Z1442 u90 90),(R u109 Z2361 109),Z3589⟩,⟨(R u15 Z786 15),(R u98 Z1736 98),Z2673,Z3831⟩,⟨(R u82 Z998 82),Z2013,(R u61 Z2919 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3987,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1082 18),Z2064,Z2989⟩,⟨⟨(R u1 Z414 1),Z4068,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1305 18),Z2253,Z3352⟩,⟨(R u15 Z619 15),Z1501,(R (R Z2458 u47 47) u64 64),Z3670⟩,⟨(R Z825 u79 79),(R u34 Z1802 34),(R u117 Z2739 117),Z3873⟩⟩,⟨⟨⟨Z175,Z4011,Z175,Z175⟩,(R (R Z1181 u71 71) u95 95),(R u34 Z2122 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4092,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1393 u95 95) u123 123),Z2273,Z3489⟩,⟨Z681,Z1617,(R u34 (R u18 Z2557 18) 34),Z3758⟩,⟨Z917,Z1852,(R u117 Z2787 117),Z3909⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4030,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1216,Z2166,(R u61 Z3183 61)⟩,⟨⟨Z532,(R Z4113 u103 103),Z532,Z532⟩,Z1415,(R (R u109 Z2328 109) u125 125),Z3543⟩,⟨(R u15 (R u7 Z729 7) 15),(R u34 (R u1 Z1668 1) 34),(R Z2645 u123 123),Z3792⟩,⟨Z963,(R u98 Z1937 98),(R Z2882 u55 55),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4049,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,Z1251,Z2223,(R Z3228 u125 125)⟩,⟨⟨Z594,Z4149,Z594,Z594⟩,(R u61 Z1454 61),(R u109 Z2365 109),Z3615⟩,⟨Z790,Z1751,Z2681,Z3847⟩,⟨(R u82 Z1008 82),Z2020,(R Z2936 u59 59),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z2031,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u7 Z361 7),Z4054,(R u7 Z361 7),(R u7 Z361 7)⟩,Z1277,Z2229,Z3319⟩,⟨⟨Z600,Z4157,Z600,Z600⟩,(R Z1468 u31 31),Z2371,Z3620⟩,⟨Z796,Z1768,Z2693,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3993 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u109 Z2091 109),Z3003⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1364 u31 31) u59 59),Z2258,Z3445⟩,⟨(R Z643 u45 45),Z1514,Z2476,Z3686⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R (R u117 Z2750 117) u125 125),Z3896⟩⟩,⟨⟨⟨Z187,Z4016,Z187,Z187⟩,Z1189,(R u34 Z2135 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,Z1400,(R u109 Z2307 109),Z3498⟩,⟨Z701,(R (R Z1631 u31 31) u64 64),(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨Z940,(R u117 (R u109 Z1898 109) 117),(R u127 Z2841 127),Z3916⟩⟩,⟨⟨⟨Z277,Z4035,Z277,Z277⟩,Z1227,(R (R Z2195 u47 47) u59 59),Z3194⟩,⟨⟨Z548,Z4121,Z548,Z548⟩,Z1429,Z2344,Z3566⟩,⟨(R u15 Z779 15),(R u98 (R u65 Z1695 65) 98),Z2654,Z3817⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R Z2906 u128 128),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3960,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1048 u53 53),Z2054,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z401 u71 71),Z4061,(R Z401 u71 71),(R Z401 u71 71)⟩,(R Z1285 u90 90),Z2235,Z3325⟩,⟨⟨Z612,Z4165,Z612,Z612⟩,Z1490,(R u127 (R u109 Z2411 109) 127),Z3639⟩,⟨Z817,Z1782,(R u117 Z2727 117),Z3864⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1151 u31 31) u55 55),(R u109 Z2102 109),(R (R Z3017 u90 90) u114 114)⟩,⟨⟨(R u65 Z446 65),(R Z4080 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1370,Z2265,Z3460⟩,⟨(R u109 Z653 109),Z1530,(R Z2486 u128 128),Z3716⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),Z2767,Z3901⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1197,(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z522,(R Z4103 u103 103),Z522,Z522⟩,Z1404,(R u109 Z2315 109),Z3506⟩,⟨Z715,(R (R Z1654 u95 95) u128 128),Z2624,Z3771⟩,⟨Z950,(R u34 Z1916 34),Z2859,Z3921⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4039,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R Z1231 u86 86),Z2203,Z3221⟩,⟨⟨(R Z560 u79 79),Z4137,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1439,(R u109 Z2357 109),Z3578⟩,⟨(R u15 Z783 15),(R u98 Z1731 98),Z2665,Z3828⟩,⟨(R u18 Z983 18),(R u7 Z1971 7),Z2912,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3984,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u117 Z1069 117),(R Z2058 u103 103),Z2969⟩,⟨⟨Z405,Z4065,Z405,Z405⟩,(R u18 Z1296 18),Z2242,Z3335⟩,⟨Z616,(R Z1498 u125 125),Z2446,Z3661⟩,⟨Z821,(R Z1798 u103 103),(R u117 Z2733 117),Z3870⟩⟩,⟨⟨⟨Z172,Z4006,Z172,Z172⟩,(R Z1178 u71 71),Z2114,Z3091⟩,⟨⟨(R u65 Z452 65),Z4086,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1390 u95 95) u123 123),Z2269,Z3465⟩,⟨(R Z665 u79 79),(R (R Z1551 u86 86) u90 90),(R u117 Z2525 117),Z3724⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R Z2778 u53 53),Z3905⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4025,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1213,(R u98 Z2160 98),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨(R u15 Z529 15),(R Z4110 u103 103),(R u15 Z529 15),(R u15 Z529 15)⟩,Z1411,(R (R u109 Z2325 109) u125 125),Z3539⟩,⟨Z721,Z1659,(R Z2642 u123 123),Z3787⟩,⟨Z960,Z1929,Z2878,Z3925⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),Z4046,(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,Z1239,(R Z2219 u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z588,Z4141,Z588,Z588⟩,(R Z1444 u90 90),(R u109 Z2362 109),Z3591⟩,⟨(R u15 Z787 15),(R u98 Z1739 98),Z2678,Z3832⟩,⟨(R u82 Z999 82),Z2014,Z2922,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3988,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1083 18),Z2067,Z2990⟩,⟨⟨(R u1 Z415 1),Z4070,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1306 18),Z2254,Z3412⟩,⟨(R u15 Z620 15),Z1502,(R (R Z2459 u47 47) u64 64),Z3672⟩,⟨(R Z826 u79 79),(R u34 Z1803 34),(R u117 Z2742 117),Z3874⟩⟩,⟨⟨⟨Z176,Z4012,Z176,Z176⟩,Z1182,(R u34 Z2125 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z486,Z4095,Z486,Z486⟩,Z1394,Z2275,Z3491⟩,⟨Z690,Z1623,(R u34 (R u18 Z2560 18) 34),Z3759⟩,⟨Z934,(R (R Z1877 u45 45) u53 53),Z2793,Z3910⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4031,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1217,Z2170,(R u61 Z3184 61)⟩,⟨⟨Z541,Z4115,Z541,Z541⟩,Z1425,Z2329,Z3550⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 (R u1 Z1669 1) 34),(R Z2646 u123 123),Z3799⟩,⟨Z964,(R u98 Z1938 98),(R (R Z2883 u55 55) u64 64),Z3929⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4050,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1259,Z2224,(R u127 Z3260 127)⟩,⟨⟨Z595,Z4151,Z595,Z595⟩,(R u61 Z1456 61),Z2367,Z3616⟩,⟨Z791,Z1752,Z2682,Z3848⟩,⟨(R u82 Z1009 82),Z2021,Z2946,(R Z3949 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
