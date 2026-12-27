import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2568235 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362632278) (lf 90119) (lf 90119)) (lf 1482925) (lf 6241787981) (lf 16712114419)) (node (node (lf 2080497675) (lf 15369683030) (lf 2080497675) (lf 2080497675)) (lf 8781442908838841073806) (lf 16443482325) (lf 3522847)) (node (lf 47830836371463) (lf 30239992635415) (lf 1810589) (lf 3539287)) (node (lf 10478164982626875818004) (lf 1482909) (lf 15906660555) (lf 9664462864))) (node (node (node (lf 2617434119) (lf 11677491246) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 183623811153934) (lf 1693419987324829752)) (node (node (lf 44531361898509) (lf 16643981413) (lf 44531361898509) (lf 44531361898509)) (lf 97318524526737) (lf 972895731106496662) (lf 3522863)) (node (lf 100615985488007) (lf 66524279136309) (lf 1876069) (lf 3359079)) (node (lf 999887088878043286) (lf 1679561) (lf 16175177933) (lf 117657945423896))) (node (node (node (lf 110510650499207) (lf 126456051843126) (lf 110510650499207) (lf 110510650499207)) (lf 11745468587) (lf 131955422757008) (lf 3162371)) (node (lf 3422724115) (lf 63225878470707) (lf 66526963769369) (lf 3408193)) (node (lf 119309428072601) (lf 106115288719513) (lf 128108608643271) (lf 3506545)) (node (lf 35736342732825) (lf 127008023044231) (lf 1657386792527921232) (lf 10469769244))) (node (node (node (lf 11476787339) (lf 12885688384) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 1744981) (lf 3522833)) (node (lf 10182981059645284720658) (lf 8929061900174174208146) (lf 14967005387) (lf 3244363)) (node (lf 10671595675) (lf 12550824091) (lf 62129454243881) (lf 3244411)) (node (lf 864779649745649816) (lf 14564335817) (lf 7718330451) (lf 10604027934)))) (node (node (node (node (lf 1204359) (lf 1876131) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 100344827939109294114947084) (lf 16443662517)) (node (node (lf 3154239495) (lf 136353804124246) (lf 3154239495) (lf 3154239495)) (lf 1450033) (lf 48934106488855) (lf 3309861)) (node (lf 87421443301523) (lf 1396146124410372118) (lf 1826975) (lf 3375457)) (node (lf 1302559) (lf 175926222979120) (lf 16040878251) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 15369355310) (lf 10134560903) (lf 10134560903)) (lf 1035927981061849222) (lf 6510223437) (lf 136905574121656)) (node (node (lf 114908697059465) (lf 136354877866086) (lf 114908697059465) (lf 114908697059465)) (lf 132503030849681) (lf 53332287348821) (lf 3326259)) (node (lf 6715326495144419672198) (lf 31339772715033) (lf 958565) (lf 3539303)) (node (lf 1318945) (lf 1876181) (lf 16175177933) (lf 131951596797976))) (node (node (node (lf 1138699) (lf 105565599039546) (lf 1138699) (lf 1138699)) (lf 12550791339) (lf 47834460741651) (lf 3285391)) (node (lf 3422773267) (lf 102816619602099) (lf 119311441666201) (lf 3522881)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 128108608413863) (lf 3277173)) (node (lf 53330676293661) (lf 1646665) (lf 132507057856689) (lf 131951865233436))) (node (node (node (lf 13624500363) (lf 131954281152576) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 6241853525) (lf 3490073)) (node (lf 1237015) (lf 7852204085) (lf 122060556353738) (lf 3359055)) (node (lf 10537361547) (lf 12953542829) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 352291) (lf 14564270217) (lf 134706483716307) (lf 133051511095326)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 56628003266567) (lf 13758980237) (lf 16443416757)) (node (node (lf 87420906365063) (lf 16107044960) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688745) (lf 1540279456911376406) (lf 3309863)) (node (lf 100615985504407) (lf 100617327796375) (lf 1585320401323098144) (lf 3490145)) (node (lf 10551681742394114621454) (lf 12953526449) (lf 130857723248810) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 136351119769646) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 6510223377) (lf 25368084538)) (node (lf 6493974569610265067656) (lf 132504104607889) (lf 53332287348761) (lf 3506487)) (node (lf 1253401) (lf 66524279119897) (lf 2007269) (lf 3309933)) (node (lf 53328528793629) (lf 6912811079) (lf 1974511) (lf 10469269532))) (node (node (node (lf 1812062219) (lf 12483076154) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 133605092925651) (lf 3449251)) (node (lf 12013723795) (lf 133603213615283) (lf 1117012018962530504) (lf 3227973)) (node (lf 17044376608779) (lf 1116998273120780468) (lf 1071984270166999238) (lf 3375481)) (node (lf 53330676293649) (lf 5436416009) (lf 1085498367919390896) (lf 10940039198))) (node (node (node (lf 24740957921293) (lf 786499) (lf 24740957921293) (lf 24740957921293)) (lf 26941189316623) (lf 6241820693) (lf 3391773)) (node (lf 30238650343447) (lf 16443154611) (lf 122059885199514) (lf 3539279)) (node (lf 102815008776331) (lf 12550774941) (lf 136904835915977) (lf 9663963152)) (node (lf 1400995) (lf 5167996939) (lf 134156727894226) (lf 12214255651)))) (node (node (node (node (lf 4764803079) (lf 16644333688) (lf 4764803079) (lf 4764803079)) (lf 88859811120682653817520134) (lf 15906480269) (lf 66527500640313)) (node (node (lf 96217938911367) (lf 16107044965) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446957) (lf 122609976533143) (lf 3359023)) (node (lf 118209782161559) (lf 101167352037526) (lf 1859683) (lf 3228003)) (node (lf 1288046537603203086) (lf 680003) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32438747488267) (lf 132505178579089) (lf 1941725)) (node (lf 7674638256168252850312) (lf 1080969475564863632) (lf 53332287332377) (lf 3391803)) (node (lf 101715631349911) (lf 94300641405253634983526424) (lf 1612345848116297766) (lf 3408241)) (node (lf 35736342749201) (lf 98531217821732469624815622) (lf 1958063) (lf 102265050841116))) (node (node (node (lf 5033517067) (lf 133053390143546) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 14430134419) (lf 3383707)) (node (lf 14161436819) (lf 133602945163411) (lf 14967087307) (lf 3162439)) (node (lf 10404224881745549475850) (lf 3959840795) (lf 1071983720075411622) (lf 3506553)) (node (lf 106113677910169) (lf 14027399367) (lf 7852679267) (lf 105563719991326))) (node (node (node (lf 25840603766799) (lf 16241279043) (lf 25840603766799) (lf 25840603766799)) (lf 1360112928808026126) (lf 16443416787) (lf 3408159)) (node (lf 30238650327059) (lf 1482901) (lf 1567303803253391388) (lf 3359063)) (node (lf 12550627467) (lf 1581237) (lf 1117020816129425608) (lf 102264245534736)) (node (lf 434221) (lf 1679437) (lf 2007157) (lf 12885426211))))) (node (node (node (node (node (lf 155659) (lf 786467) (lf 155659) (lf 155659)) (lf 1876141) (lf 7315628109) (lf 136905641320661)) (node (node (lf 3154239499) (lf 126458199326806) (lf 3154239499) (lf 3154239499)) (lf 1071953480082866318) (lf 16443416725) (lf 3178789)) (node (lf 47832447049751) (lf 1396146674501828646) (lf 14832803997) (lf 3244381)) (node (lf 10478164982626875817996) (lf 1417373) (lf 15906660523) (lf 9664503824))) (node (node (node (lf 4764917767) (lf 117659421818926) (lf 4764917767) (lf 4764917767)) (lf 819750800901554310) (lf 183623811121166) (lf 136905641238745)) (node (node (lf 82209907429036952849072140) (lf 16644874360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030849709) (lf 999917878962077846) (lf 3162419)) (node (lf 118208171532423) (lf 35737953558569) (lf 827491) (lf 3424615)) (node (lf 999887088878043278) (lf 1745097) (lf 16175177901) (lf 10201333784))) (node (node (node (lf 110511187370119) (lf 131953610063926) (lf 110511187370119) (lf 110511187370119)) (lf 12550774955) (lf 131955422724240) (lf 3187075)) (node (lf 5570207763) (lf 63225610002451) (lf 136903762043093) (lf 3440961)) (node (lf 6789122479188201341064) (lf 136902151184567) (lf 128108608643239) (lf 3539313)) (node (lf 53328528777241) (lf 117661167575174) (lf 1657386792527921200) (lf 10469810204))) (node (node (node (lf 13624270987) (lf 12885729344) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 5973385299) (lf 3178773)) (node (lf 99516339658901) (lf 1482805) (lf 14967005339) (lf 3293515)) (node (lf 102814874558611) (lf 12550758555) (lf 66527500754985) (lf 3277179)) (node (lf 864779649745649808) (lf 15638077641) (lf 7718330419) (lf 15369224222)))) (node (node (node (node (lf 1335431) (lf 15435874339) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 14027432139) (lf 134706483601589)) (node (node (lf 3154370575) (lf 827488) (lf 3154370575) (lf 3154370575)) (lf 35737416622125) (lf 47834326425623) (lf 3326245)) (node (lf 100615582834835) (lf 101717107957927) (lf 14967038111) (lf 3408225)) (node (lf 18144022454295) (lf 175926222979104) (lf 16040681643) (lf 133050571571216))) (node (node (node (lf 11208302727) (lf 126455514972206) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 7583965261) (lf 136905573990584)) (node (node (lf 97316510998665) (lf 133057014022256) (lf 97316510998665) (lf 97316510998665)) (lf 106114751766673) (lf 66526426882133) (lf 3359031)) (node (lf 7895918115861830975622) (lf 66524279136297) (lf 1876195) (lf 3211625)) (node (lf 18144022470681) (lf 125358554317000) (lf 16175177901) (lf 133051108442136))) (node (node (node (lf 1006739467) (lf 12482797626) (lf 1006739467) (lf 1006739467)) (lf 11745452171) (lf 63227757748243) (lf 3293443)) (node (lf 5570453523) (lf 100617462112403) (lf 136903762043033) (lf 3547567)) (node (lf 7969822190145161576584) (lf 136901614280857) (lf 131407143526599) (lf 3309941)) (node (lf 35736342700049) (lf 5436416071) (lf 132506789224625) (lf 133051376877596))) (node (node (node (lf 7453250302387237781643) (lf 133053792796736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417357) (lf 7852466261) (lf 3522841)) (node (lf 17044108140563) (lf 12416622771) (lf 122060556353690) (lf 3440975)) (node (lf 12550643867) (lf 1581243) (lf 108807751488355205353373736) (lf 83572547584016)) (node (lf 417827) (lf 15638012041) (lf 134706483716275) (lf 136350046027806)))) (node (node (node (node (lf 89070240874630) (lf 16241279011) (lf 89070240874630) (lf 89070240874630)) (lf 56628540137479) (lf 14832771277) (lf 9150688575524852891828)) (node (node (lf 96216999387271) (lf 16241279072) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622097) (lf 1540278906820018198) (lf 3326247)) (node (lf 118208171548823) (lf 828762948696850582) (lf 1585320401323032608) (lf 3514795)) (node (lf 1288047087694594070) (lf 106115221553312) (lf 130857723052202) (lf 10200834072))) (node (node (node (lf 11208417415) (lf 102266795671606) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 7583965201) (lf 16443613405)) (node (lf 7674566190327676371080) (lf 864788446912544912) (lf 66526426882121) (lf 3522871)) (node (lf 48932092846089) (lf 66524816023593) (lf 1892455) (lf 3342701)) (node (lf 18144022437905) (lf 6912925767) (lf 16175194343) (lf 10940022812))) (node (node (node (lf 2885804043) (lf 15369453626) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 118211795902611) (lf 3482023)) (node (lf 14161207443) (lf 133602810945683) (lf 977398781112287384) (lf 3260741)) (node (lf 32437673631771) (lf 1116998273120764056) (lf 1071984270166999206) (lf 3424633)) (node (lf 88521357631641) (lf 7047159881) (lf 1085498367650955440) (lf 95668115193886))) (node (node (node (lf 42334217805837) (lf 1876035) (lf 42334217805837) (lf 42334217805837)) (lf 1360113478899417126) (lf 7852433429) (lf 3440925)) (node (lf 47830836387863) (lf 1515701) (lf 1810525) (lf 3162451)) (node (lf 10671579275) (lf 1532077) (lf 136905372803273) (lf 10939924496)) (node (lf 1466531) (lf 1486229663507824650) (lf 134156727894194) (lf 12215148598)))) (node (node (node (node (lf 1543626759) (lf 100067235512366) (lf 1543626759) (lf 1543626759)) (lf 100617059360903) (lf 5436432455) (lf 1693419988130267224)) (node (node (lf 711647915559436422) (lf 16108003440) (lf 711647915559436422) (lf 711647915559436422)) (lf 62126769446953) (lf 999917878962176198) (lf 3440943)) (node (lf 100615985488019) (lf 100617260679318) (lf 13060808269526108487714) (lf 3260771)) (node (lf 88521357615255) (lf 811075) (lf 62129722466349) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 12214599734) (lf 1122313) (lf 1122313)) (lf 10994466657705893576714) (lf 132505178546321) (lf 16376496348)) (node (lf 7674638256168252833928) (lf 1466419) (lf 66526426865689) (lf 3522875)) (node (lf 119307817394327) (lf 106115288719541) (lf 1612345848116068390) (lf 3441009)) (node (lf 53328528793617) (lf 127008023060679) (lf 16040911023) (lf 105563585773596))) (node (node (node (lf 80396297311661228071944203) (lf 136351925076026) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7315234829) (lf 133605092909203) (lf 3326217)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 14967087259) (lf 3457353)) (node (lf 87421711769747) (lf 3959775259) (lf 1908841) (lf 3539321)) (node (lf 106113677910161) (lf 14564270279) (lf 7852679251) (lf 10603749406))) (node (node (node (lf 2080514063) (lf 16643981379) (lf 2080514063) (lf 2080514063)) (lf 96218744414351) (lf 14832836821) (lf 3440927)) (node (lf 47830836371475) (lf 2007221) (lf 1810645) (lf 3424599)) (node (lf 6862900449933387776138) (lf 12953428125) (lf 1117024664621449416) (lf 105562780467216)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 66528306159701) (lf 12886237248))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335392) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876149) (lf 6241755149) (lf 136905641320629)) (node (node (lf 25840603750407) (lf 131955757547606) (lf 25840603750407) (lf 25840603750407)) (lf 1071953480082833550) (lf 1761367) (lf 3195173)) (node (lf 47832446984199) (lf 1396146674501828630) (lf 14832738461) (lf 3293533)) (node (lf 10537361557) (lf 864793395117523100) (lf 15906463915) (lf 15369109520))) (node (node (node (lf 4765048839) (lf 11677728814) (lf 4765048839) (lf 4765048839)) (lf 1035927981531652258) (lf 183623408467982) (lf 136905641238713)) (node (node (lf 82209907429036952849072136) (lf 131956831289446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783057) (lf 999917328870719638) (lf 3277107)) (node (lf 118209782210711) (lf 35737953558553) (lf 860261) (lf 3457383)) (node (lf 999887088878010510) (lf 1876169) (lf 1941709) (lf 15369175064))) (node (node (node (lf 110511187435657) (lf 133053121708086) (lf 110511187435657) (lf 110511187435657)) (lf 11611234443) (lf 1728595) (lf 3227907)) (node (lf 1812127763) (lf 92487031301390908245950482) (lf 119311441764505) (lf 3473729)) (node (lf 7969714099905612644488) (lf 136901614297241) (lf 131407277777095) (lf 3359091)) (node (lf 35736342732817) (lf 126457260597382) (lf 1657386792527724592) (lf 15369207836))) (node (node (node (lf 11476885643) (lf 15369502784) (lf 11476885643) (lf 11476885643)) (lf 1450157) (lf 6241820755) (lf 3326229)) (node (lf 954862087519248530) (lf 3825639475) (lf 14966939803) (lf 3342667)) (node (lf 10537361555) (lf 102816283967642) (lf 66528037642313) (lf 3342715)) (node (lf 864779649611399312) (lf 14027399305) (lf 7718199347) (lf 126454441230366)))) (node (node (node (node (lf 1204363) (lf 15436374118) (lf 1204363) (lf 1204363)) (lf 56628540153895) (lf 14832738507) (lf 16712114389)) (node (node (lf 87420906365067) (lf 1876064) (lf 87420906365067) (lf 87420906365067)) (lf 62125695688749) (lf 1540279456911474758) (lf 3162407)) (node (lf 118207768879251) (lf 101717107957911) (lf 53332555735073) (lf 3440993)) (node (lf 18144022454287) (lf 175926222913568) (lf 15235375275) (lf 136349106503696))) (node (node (node (lf 10134610055) (lf 131953073193006) (lf 10134610055) (lf 10134610055)) (lf 2751782921) (lf 6510223433) (lf 136904768684216)) (node (node (lf 114910844559501) (lf 136355548954736) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607917) (lf 53332287348809) (lf 3424567)) (node (lf 7896026202252887867526) (lf 66524279136281) (lf 1908965) (lf 3309929)) (node (lf 18144022470673) (lf 1630279) (lf 132507057627309) (lf 136349643374616))) (node (node (node (lf 1812045835) (lf 117660227125306) (lf 1812045835) (lf 1812045835)) (lf 12550758539) (lf 12470512450370236071954) (lf 3326211)) (node (lf 12013707411) (lf 133602945179827) (lf 136903762026649) (lf 3178821)) (node (lf 1269787) (lf 136902151184537) (lf 131407143526567) (lf 3342709)) (node (lf 53328528744465) (lf 4899528713) (lf 1085498367919587536) (lf 136349911810076))) (node (node (node (lf 15944059559947) (lf 136352327729216) (lf 15944059559947) (lf 15944059559947)) (lf 1941677) (lf 5973385237) (lf 3244315)) (node (lf 47830433718291) (lf 1482931) (lf 122060556288154) (lf 3457359)) (node (lf 102815008776339) (lf 12550840477) (lf 136905372803303) (lf 85771570872336)) (node (lf 811043) (lf 8560262142083443769480) (lf 134706483585203) (lf 11677319203)))) (node (node (node (node (lf 1105927) (lf 16241680498) (lf 1105927) (lf 1105927)) (lf 88858040197222780681601030) (lf 15906513101) (lf 2039929)) (node (node (lf 96217938927759) (lf 16643981408) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446959) (lf 119311441748167) (lf 3162411)) (node (lf 100615582834823) (lf 101167352135846) (lf 1585320401054597152) (lf 3539297)) (node (lf 1288047087694594062) (lf 581699) (lf 129757540335786) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 105565330604086) (lf 13355901063) (lf 13355901063)) (lf 7046897705) (lf 62128917192781) (lf 2007277)) (node (lf 7674638247921714299016) (lf 1080969475564880044) (lf 66526426882073) (lf 3211577)) (node (lf 84628054252200188107210772) (lf 66524816023577) (lf 57731273252903) (lf 3285391)) (node (lf 35736342749209) (lf 5839052807) (lf 16175194287) (lf 95667980976156))) (node (node (node (lf 5033287691) (lf 126456320278586) (lf 5033287691) (lf 5033287691)) (lf 3020251149) (lf 16309199059) (lf 3514795)) (node (lf 12013756563) (lf 102816619585683) (lf 1117012018828214424) (lf 3293509)) (node (lf 32437673615379) (lf 1531963) (lf 1044962122311188646) (lf 3449251)) (node (lf 88521357631633) (lf 5973286921) (lf 1085497268139327664) (lf 100066161770526))) (node (node (node (lf 918828892453707914) (lf 15435874371) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899417102) (lf 14564368595) (lf 3522845)) (node (lf 47830433718279) (lf 12416622741) (lf 53332555767837) (lf 3293523)) (node (lf 12550660251) (lf 1532061) (lf 1117024664621465828) (lf 95667175669776)) (node (lf 1859747) (lf 1679563) (lf 134156727763122) (lf 12482723875)))) (node (node (node (node (lf 2617368583) (lf 102266258800686) (lf 2617368583) (lf 2617368583)) (lf 127005875364007) (lf 5033746447) (lf 1693419988130267192)) (node (node (lf 783705509597364358) (lf 16241279077) (lf 783705509597364358) (lf 783705509597364358)) (lf 62126769446929) (lf 8191327264458147414166) (lf 3457327)) (node (lf 118208171532435) (lf 1515577) (lf 16309346531) (lf 3309923)) (node (lf 720663361889681550) (lf 696397) (lf 1639370194458083372) (lf 105563317338136))) (node (node (node (lf 9740205152083657170950) (lf 12214640694) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 10994520700901422022666) (lf 131955422757064) (lf 1958111)) (node (lf 1204243) (lf 32439284441139) (lf 66526963769417) (lf 3350935)) (node (lf 101715631349909) (lf 101717107974297) (lf 1612345298024710182) (lf 3457393)) (node (lf 53330676293663) (lf 118210990497927) (lf 1974385) (lf 10469531676))) (node (node (node (lf 11476770955) (lf 12885450816) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 16309182611) (lf 3391755)) (node (lf 15944596496403) (lf 6863008549520194945170) (lf 14832787659) (lf 3162443)) (node (lf 87421711769739) (lf 1414162721943142426) (lf 66528037642343) (lf 3187075)) (node (lf 88521223381137) (lf 15638012103) (lf 7852679219) (lf 117658348077086))) (node (node (node (lf 3154255887) (lf 14362083414) (lf 3154255887) (lf 3154255887)) (lf 131403384971407) (lf 16443449557) (lf 3473695)) (node (lf 47832446984211) (lf 1499191) (lf 14832803997) (lf 3473751)) (node (lf 1286173) (lf 1581229) (lf 16040960227) (lf 9664225296)) (node (lf 1417379) (lf 6241755211) (lf 66528306159669) (lf 1335363))))) (node (node (node (node (node (lf 1138823) (lf 1876003) (lf 1138823) (lf 1138823)) (lf 125356406571170) (lf 7315496973) (lf 16443662549)) (node (node (lf 2080497671) (lf 133055269191766) (lf 2080497671) (lf 2080497671)) (lf 1071952929991475342) (lf 48934106587159) (lf 3260709)) (node (lf 84023517438318590189256710) (lf 1396146674501730326) (lf 1827031) (lf 3318163)) (node (lf 10805813397) (lf 1581121) (lf 16040878283) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 11677769774) (lf 9597689991) (lf 9597689991)) (lf 1035923583015338118) (lf 1712209) (lf 136905574121688)) (node (node (lf 97316511015049) (lf 133056342933606) (lf 97316511015049) (lf 97316511015049)) (lf 132504104607919) (lf 1777753) (lf 3309875)) (node (lf 118209782145159) (lf 66524816023607) (lf 893029) (lf 3506535)) (node (lf 999886538786652302) (lf 1745101) (lf 1941677) (lf 126454038577176))) (node (node (node (lf 109960827576454) (lf 136351656640566) (lf 109960827576454) (lf 109960827576454)) (lf 102816082649227) (lf 63227757764691) (lf 3260675)) (node (lf 5570224147) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3506497)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 131407277777063) (lf 3178869)) (node (lf 53328528777233) (lf 126458200121478) (lf 1657386792259289136) (lf 126454307012636))) (node (node (node (lf 13624369291) (lf 126456722931776) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 7852433491) (lf 3162391)) (node (lf 954862087519273109) (lf 7852171315) (lf 14161633435) (lf 3391821)) (node (lf 102814874558603) (lf 12953542837) (lf 66528037642281) (lf 3416479)) (node (lf 319523) (lf 15638143177) (lf 13651113095330339110962) (lf 131951999451166)))) (node (node (node (node (lf 1335435) (lf 16107044899) (lf 1335435) (lf 1335435)) (lf 56628540203047) (lf 15906480331) (lf 16712114357)) (node (node (lf 96216999387275) (lf 15435874400) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622121) (lf 1540279456911474710) (lf 3211559)) (node (lf 87421443301511) (lf 101717107859607) (lf 1585320401323098192) (lf 3473761)) (node (lf 17044242358287) (lf 1441187618644951072) (lf 130857723248842) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 133052584837166) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 7584096337) (lf 942139)) (node (node (lf 97317584773257) (lf 136355683172466) (lf 97317584773257) (lf 97317584773257)) (lf 132503030833297) (lf 66526963769431) (lf 3473719)) (node (lf 7896026205551422750854) (lf 66524816023605) (lf 1941733) (lf 3244397)) (node (lf 35736342749213) (lf 5839069255) (lf 15906480301) (lf 86871887822876))) (node (node (node (lf 2885787659) (lf 12483035194) (lf 2885787659) (lf 2885787659)) (lf 6862972516324592599178) (lf 14430150867) (lf 3350935)) (node (lf 10403111059) (lf 102816485367955) (lf 136903761928345) (lf 3195205)) (node (lf 17044376608787) (lf 864792845495992472) (lf 127008828350631) (lf 3252619)) (node (lf 53330676293657) (lf 5973352521) (lf 1085498367919587504) (lf 10603487262))) (node (node (node (lf 42334217674763) (lf 14362001475) (lf 42334217674763) (lf 42334217674763)) (lf 1433647) (lf 7852499029) (lf 3277083)) (node (lf 17044108140551) (lf 12148170901) (lf 120960373571738) (lf 3490127)) (node (lf 10671579283) (lf 1532085) (lf 132506789404873) (lf 86871082516496)) (node (lf 1368227) (lf 1663051) (lf 133605898215603) (lf 11678277678)))) (node (node (node (node (lf 2617319431) (lf 16643981347) (lf 2617319431) (lf 2617319431)) (lf 88859811084653856798556166) (lf 15906611405) (lf 66528306077753)) (node (node (lf 96217938911371) (lf 15436914790) (lf 96217938911371) (lf 96217938911371)) (lf 62125695688721) (lf 119311441649815) (lf 3309867)) (node (lf 118207768879239) (lf 101167352135830) (lf 12986944727638820388896) (lf 3162467)) (node (lf 1288047087694561294) (lf 614467) (lf 130857051963562) (lf 95667712540696))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 62128917192721) (lf 2007261)) (node (lf 7674638256168252850316) (lf 1080961229026328720) (lf 66526963769429) (lf 3359035)) (node (lf 84628054252200188107210760) (lf 94298575369917379513745432) (lf 1612345848116297798) (lf 3375473)) (node (lf 53328528793625) (lf 6912794631) (lf 1958119) (lf 100066027552796))) (node (node (node (lf 2885902347) (lf 131953878499386) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 16309215443) (lf 3547567)) (node (lf 14161240211) (lf 133603213631667) (lf 14967087315) (lf 3342661)) (node (lf 32437673615371) (lf 3959840811) (lf 1071984270166769830) (lf 3473785)) (node (lf 88521357598865) (lf 99135754527527676485877768) (lf 1990771) (lf 102265185058846))) (node (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (lf 1360113478899384334) (lf 14832804051) (lf 3359007)) (node (lf 47832447000599) (lf 16443187381) (lf 53332555702301) (lf 3342675)) (node (lf 12550627475) (lf 12953493661) (lf 1080992019110461640) (lf 100065222246416)) (node (lf 434217) (lf 1663115) (lf 133605831098546) (lf 12483584058)))) (node (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (lf 127005338427527) (lf 183623811153990) (lf 1693419988130136120)) (node (node (lf 783713206178758790) (lf 16242221170) (lf 783713206178758790) (lf 783713206178758790)) (lf 106114751783085) (lf 999917878962176150) (lf 3506479)) (node (lf 118209782145171) (lf 35737953558581) (lf 1089997568963535010) (lf 3342691)) (node (lf 8191075032088930599054) (lf 11953940565911115726914) (lf 1974509) (lf 10201096216))) (node (node (node (lf 84122371432583) (lf 15369420854) (lf 84122371432583) (lf 84122371432583)) (lf 96218878664843) (lf 114912656949392) (lf 1949918)) (node (lf 1812111379) (lf 32439284424723) (lf 53332287234073) (lf 3375425)) (node (lf 119307817394325) (lf 136901614297269) (lf 131407277777123) (lf 3482023)) (node (lf 18143888220177) (lf 127007083520135) (lf 62129454063665) (lf 117658213859356))) (node (node (node (lf 10403045515) (lf 117660629778496) (lf 10403045515) (lf 10403045515)) (lf 1417387) (lf 1089988771796639890) (lf 3457297)) (node (lf 29139004497941) (lf 8929043885775664726162) (lf 14832787611) (lf 3195211)) (node (lf 102815008792731) (lf 12550824107) (lf 62129454243913) (lf 3219847)) (node (lf 106113677861009) (lf 13490512009) (lf 64329148424243) (lf 10603986974))) (node (node (node (lf 25840603750411) (lf 14362124374) (lf 25840603750411) (lf 25840603750411)) (lf 1071953480082866342) (lf 14564368533) (lf 3490079)) (node (lf 30238650327047) (lf 31339772796951) (lf 1810637) (lf 3490135)) (node (lf 10477894764999764770828) (lf 1581213) (lf 16040960203) (lf 117657408552976)) (node (lf 1482915) (lf 7315497035) (lf 13724904574675183108148) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1672458c4570935 0xa7440f48b38a4e 0xa543bd48b5852e 0x107a45ac8b50eea) (w 0xf841d548b7885e 0x22ee45a85c69173 0x1afc45ec7690e41 0x23063b48676917f)) (q (w 0x23160c988c38d7e 0x1c8c463c7550d35 0x223c2ae88949193 0x233626087a69197) (w 0x1da435f48cf8aba 0x224426087a891a3 0x195c36448d3915a 0x19ea46ac38f0d93))) (q (q (w 0x223a46bc7230eaa 0x1b1a466c8a9119a 0x236633f838f0caa 0x1b0c46dc7550ea5) (w 0x237e28e855091bb 0x1a62470c4c90755 0x1d5438648e38ed2 0x14543a9c75311cb)) (q (w 0x1452474c61f11cf 0x157430d48eb837a 0x23be460870891db 0x1da43a848f1832e) (w 0x23d63b4870891e7 0x14dc47bc8bd0ea1 0x1ada47cc55d11da 0x10dc3c346b78ed2)))) (q (q (q (w 0x10dc3b748fb914a 0x194c39248fd8fce 0x1a66468869891ff 0xc5a468c8f30d55) (w 0x115c2744901863a 0x24163b487369207 0x1a02483c7530c3d 0x1d3c39746818cae)) (q (w 0x16761cf859d0da2 0x9ca484c249050d 0x86c18c490b841e 0x17a42c7490d822a) (w 0x244614a838e921f 0x244e34e873f0cf9 0x22ea48ac1170945 0x6e43c048bb8aba))) (q (q (w 0x18642e34917837a 0x1cdc1c789198a2a 0x4a48dc6bf0e12 0x1a8a48ec1f305b6) (w 0xb1434186a38eba 0x4940d342c583f6 0x24861938302923f 0x248e14885670b85)) (q (w 0x24961ec83e10945 0x249e14180630b25 0x9e4494c9130329 0x24b635f838a9257) (w 0x24be0db80f1032d 0x1732498c2eb05b9 0x8742a949338b3e 0x18b249ac5b30ada))))) (q (q (q (q (w 0x18042fa49378996 0x24ee2cf858e9273 0x24f61c688c3032d 0x69249fc5730c4d) (w 0x44c0d049418226 0x20e24a1c7d31046 0x25160d081110226 0x1c424a3c8010025)) (q (w 0x252e36389498e26 0x1cfc376494d8a26 0x1bbe38986ee8ddb 0xde4103494f8d3e) (w 0x254e32886ac92a3 0x4a4aac8ef0a25 0x1ae24abc16502d2 0x25341c646b98ece))) (q (q (w 0x1fee3fd801292b3 0x4a4adc8050025 0x131447047f78fee 0x257610e827e91c3) (w 0x1a724afc94b0719 0x1b1413b869d8ca6 0x80c102838492c3 0x2026404801292c7)) (q (w 0x25960b781730025 0x187a4b3c7690d55 0x259c35f496991ba 0x25b632a86b092d7) (w 0x18ea4b7c67f060e 0x1bea4b8c52f0a62 0x25d633d89738eaa 0x1da437c49778922)))) (q (q (q (w 0x19ea4bdc75112f3 0x195c3a1497d92a6 0x25b4184497f8b8e 0x33c09749818cfe) (w 0x26163f980129307 0x1baa4c3c6570d41 0x108c248898992e6 0x20e419388889317)) (q (w 0x87418d498d90be 0x264627f83aa931f 0x20ec41c84af108d 0x26564bc87089327) (w 0x225232ac6550cfd 0x19fe41d8861064e 0x7ec35a875f0d09 0x6464bb8190932f))) (q (q (w 0x1a1c16386490d49 0x220440082068c93 0x2006366839e8d4b 0x193e0fd864f0d15) (w 0x5b4345c1090341 0x266e300862a9333 0x14ac4cec5310be5 0x1fcc4cc8012933f)) (q (w 0x5d40d347f39066 0x268e22c849e9343 0x26960f781f30635 0x17ca4d3c2490b25) (w 0x14742c849a98c02 0x25864b0838c9357 0x4a4d6c16f0341 0x1da437449af82de)))))) (q (q (q (q (q (w 0x108c4d9c7091363 0x26de391853a936b 0x19f24dcc6010c4d 0x26f621189bb8dda) (w 0x1742328c651136d 0xdf410349b78b52 0x1ab2402c805111a 0x25dc0cb46ad918e)) (q (w 0x26fe3f18881118f 0x155a4e0c7550dd5 0xa1a4e1c21d0b76 0x157429d49c5843a) (w 0x272646c8196938f 0xce645089970671 0x4a4cbc7ef0025 0x262c42f49a5934a))) (q (q (w 0x272e17780e49317 0x273629585310be1 0x273e13b8913032d 0x114e2628453093d) (w 0x15e2113c1ef044d 0x27462e885cf07c6 0x21543f281530f8d 0x14b4298862893a7)) (q (w 0x42c16a831693ab 0x2766329873c93af 0x276e41184af1061 0x277612f826d0b25) (w 0x6823a2c7690e89 0x278608989df83a6 0x4a28bc7530a2d 0x9e24f1c123023a)))) (q (q (q (w 0x1d7432046ad8d5a 0x7ec002868313cb 0x27a62ad861c93cf 0x187a2fdc5fb0c3d) (w 0xa242e849eb8982 0x27be35f838c93db 0x27c613a86990719 0x190632186410009)) (q (w 0x190e32c86ab0609 0x188232cc16f12b5 0x1eb24f9c30711a2 0x8924fac325064e) (w 0xc9c40f422583de 0x13aa4fcc81b13ef 0x195c35d49fb82ea 0x1aee196861e8caf))) (q (q (w 0x145c4f5c32d13d5 0x3a40d345178982 0x27fe107853c93fb 0x147e0fa852b0a3d) (w 0x165a500c6530d5d 0x1e8a501c06500ce 0xbf433f832d03b2 0x18c2cb4a05912a)) (q (w 0xc9c1c74a0780c2 0x10dc14b85c69413 0x28362ae86209417 0x1ba2507c59f0b21) (w 0x194c3624905920a 0x28462fc863a8ca7 0x18ea329c6530e79 0xc9c3ec473d8b3e))))) (q (q (q (q (w 0x264627d89909427 0x11642784a1589d2 0x11f43094a1782ee 0x25ae4b583049433) (w 0x43424e4a1b8716 0x5dc2754a1d91c2 0x288617d863a943f 0x288e12f82650505)) (q (w 0x117a392ca010e49 0x15bc2e64a0188f2 0x289e0ba8364944b 0x14da379c75d0de5) (w 0x1d7436e4a298ab6 0x20b414987888dbb 0x28b613782951457 0x21b2515c8b51455))) (q (q (w 0x115c2784a2f865a 0x28ce3aa87229463 0x28d601980370949 0x1ba251bc47b0755) (w 0x15e42e646e991e6 0x23ce13283848af3 0xc7419683191069 0x28ee17683849473)) (q (w 0xd9251ec4b50c3d 0x1c941834a3f8576 0x156c31647258a76 0x290e2bb86269483) (w 0x1a82522c3f709e1 0x89c18d46a192fe 0x1e563ca801292ff 0x1b32523c2f30725)))) (q (q (q (w 0x27961cf800513ca 0x68a524c2ed05b9 0x14642f94a4b811a 0x293e16b831a949b) (w 0xe4a528c2d706c9 0x11f431d4a5384ca 0x295e4af851094ab 0x1d0252cc4370a29)) (q (w 0x115c24f4a5b8e26 0x13fc1fa84ec94bb 0x2456470891494bf 0x13ac240c4810be1) (w 0x12c42884a6188aa 0x12941ed849e94c7 0x192632481fa94cb 0x22aa533c2e70bba))) (q (q (w 0x26aa534c62f08ae 0x25d424749ab8b6e 0x16042f84a6b8326 0x10342754a6d8c76) (w 0x3cc0c94a6f89e2 0x29ce16b85f694e3 0x155a53ac2cb062d 0x17c253bc3e307b2)) (q (w 0x25f40cb4a798a3a 0x25a41c54a7b860a 0x156c2fc861a92d3 0xd9253ec5510be2) (w 0x29fe0ba84f10b1a 0x10bc21089b30a1d 0x18f42b685d29503 0x12444ca85149507))))))) (q (q (q (q (q (q (w 0x2a1e2ad85d2950b 0x654544c8ef0a29 0x2a3603d84311517 0x1882547c1530325) (w 0x239e2ae84c111ce 0x29c407984b112ed 0x1dac0d6878e9523 0x2a562d2858e9527)) (q (w 0x1c4254bc1d70349 0x5840d1471194b6 0x2a661fb859694b7 0xb7254dc51d0c7a) (w 0x17c42fb824d0c16 0x343f7851d1536 0x12842628796953b 0x2542262c0e901e2))) (q (q (w 0x6724a8c63d13ba 0x107a54fc08d03ae 0x1bfa550c5151366 0x2a8e182896d92da) (w 0xc12552c9bb032d 0x2a9e0c9897d92fa 0x290c17585a3040d 0xc741824aa98c56)) (q (w 0x1c9c29b855b0c52 0x124437f87130d62 0x2ab615d881b1557 0x2ab426680f70f2d) (w 0x129c26188230766 0x17c42fa85191552 0x206c41487ef0c06 0x23942884aad9056)))) (q (q (q (w 0x1ed424881b10df6 0x13f41d989db0206 0x208c41287d309e6 0x2ab4283850909de) (w 0x239640d8a9d1056 0x2ab62478975032d 0x17d2557ca890325 0x2ac630184c31552)) (q (w 0x1574559c42f0b81 0x1da439b859f105a 0x207a33bc5990cee 0x64c0de895192a2) (w 0x131455888310cee 0x1fbc28587d3104a 0x2aaa262c82b1052 0x129c266879701ee))) (q (q (w 0x180c2fa82bb1552 0x206c41588290fde 0x2aae4bb81928cef 0x5cc3e98ab58206) (w 0x5743da4ab7829a 0x2ae60db81c30fa6 0x1fbc0d889570f69 0x255c0b987d292af)) (q (w 0x209441189db156e 0x131441183b30cee 0x165c28c814d1036 0xf1431e88e500ca) (w 0x2ac2262ca9d1056 0x294233bc60314f2 0x181c2f848e5849a 0x1452558c51d153b))))) (q (q (q (q (w 0x181c2fa4ab7885a 0x2af627d84ee9577 0x1ed255fc1b10f69 0x6c4560c81f06fe) (w 0x1f4a562c1bd1587 0x1e5c55c89651522 0x17d455484cd104a 0x53441487ef0c06)) (q (w 0x2596558882b0766 0x14f429b822f0429 0x123437f87130e4e 0x1af434886f7089a) (w 0x14325864d0e0e 0x1fb4410810101f6 0x53402487d31556 0x276c0b988230766))) (q (q (w 0xbf423085d7104a 0x18f403285970a32 0x2542117cab11056 0x1f4c0ae87b50392) (w 0x209441487ef12ae 0x208c55e8965045e 0x1e5a117c4c50a0e 0x160454e44c5836e)) (q (w 0x2aea117c22f0b03 0x8bc0098abd01aa 0x2542117c5810fde 0x254641487ef039e) (w 0x13bc3e9814d1521 0xecc41289510a12 0x133423d87971046 0x180c33b85f51552)))) (q (q (q (w 0x19de41588290fde 0x10a436bc6d7073d 0x255e4ee820692a3 0xb3431e88290fde) (w 0x259640d86070bea 0x5340b58abf0325 0x13f455f85109553 0xdfc40f44fd89e6)) (q (w 0x2aa40c9817b037a 0x19ec27e84ef029a 0x1bec3b487550e12 0x1f4c08184910df2) (w 0x1c4ed89650a12 0x209441183b30012 0x20ac11786770a0e 0x165a117cab10b02))) (q (q (w 0x23d435544fd8a32 0x19de38986fe8b03 0x127a355c6cb0d65 0x18fa359c49b006a) (w 0x8bc30385f10afa 0x1704388850e845f 0x1be635583088afb 0x1bee35983c50935)) (q (w 0x89a37fc42f0b89 0x1d5618a83170066 0x8bc4b2c5a50755 0x40c0c9422f9052) (w 0x1c5c3ae86cc9553 0x11541d546cd873e 0x8be11788290b4a 0x123a558c55d0a6d)))))) (q (q (q (q (q (w 0xc6a55cc70d12e6 0xe7a55dc559006a 0xdc1e146d18da2 0x2afe2a88abd8aa6) (w 0x189a563c57b0aa1 0x180431d4ac98ada 0x131626287d29597 0x1fbc00989e3021a)) (q (w 0xeac1fa8a14959b 0x26445654acf9052 0x2b4e117882915a3 0x2b5624889950a1d) (w 0x17c236ac6d5073d 0x18ea56bc5f90a32 0x1da4384850f09e6 0x14dc47c87210bf2))) (q (q (w 0x20b4217882b0aba 0x2b662798a1091f3 0x1c243a8850f11da 0x2b7612c859c95b7) (w 0x17042e384bd096e 0x209c410873715b6 0x1d4c30d4adb8aba 0x1c843b48ada95bf)) (q (w 0x14641d9842f0a6e 0x208c1fa88250b1e 0x1574567863d0a0e 0x8bc4168ad31062) (w 0x20a41d583f91056 0x127c086879687f3 0x4a3b4c4a70982 0x278c0d2815b0122)))) (q (q (q (w 0x1f4c3da877502ba 0x6f40e481d11286 0x278e24287ef0352 0x17d420682ed12ad) (w 0x255e2d886011596 0xfe4567c5b10c7d 0x2b864d9851295b7 0x2b9603d8ae38842)) (q (w 0x255e41487ef12ad 0x1ec573c9b50a29 0x12bc1d987750376 0x20943e984270872) (w 0x141c28485791046 0x16c44ab883115b6 0x8bc41483ab07f2 0xe3440f43f99056))) (q (q (w 0x207c158877492af 0x13a256dc1bd0376 0x5e42784ae988f6 0x2bb627d8aca95d7) (w 0xc12577c37d103d 0x8bc5764af18206 0x16c42bc4aed87f2 0x22dc37488ec95e7)) (q (w 0x2bd630383f88dd3 0xfe4117847b0c75 0x276c47c4af795ea 0x17c428c8831104a) (w 0x20ac41183b30b62 0x2bd4576822f0df6 0x18ea57ac63f15ee 0x2ac44164af789f6))))) (q (q (q (q (w 0x23741c54af99056 0x27043914afb8c42 0x17c428c88f88e47 0x1c8247cc82b0766) (w 0x20a44e8472191ea 0xb34081881a91eb 0xabc56d8207150a 0x10fc28487d311ea)) (q (w 0x276c47c8579084e 0x20a43f783b3104a 0x18f4418882b074e 0x2bb457a85f51046) (w 0xfe4303822f07f2 0x20a456d89d087f3 0x2bd428383f891eb 0x23e620984e887f3))) (q (q (w 0x93a4e0c3b3116d 0x1a4576c35f04be 0x163c3f789ab0bee 0xfe42db822f0a3a) (w 0x1fbe4bd848c87f3 0x65257ac33512d1 0xc941c74afd80f6 0xc5c019831495ff)) (q (w 0x1ec4de81949603 0x33606689ca937b 0x88a170c1f305c1 0x14c4309422383de) (w 0xb7e0f982de8c27 0x8a2127c1f1049d 0x7cc16e422983de 0x15d6296857485bb)))) (q (q (q (w 0x15ea4e5c52d0aed 0x7cc498457b8a5a 0x28c62838a309263 0x2862515c3871455) (w 0x7cc5764a198a62 0x8ee0f4823a95db 0x17fa2b4c5250ad1 0xe541dc45ff8a52)) (q (w 0xfce1cb83f28773 0x15aa11ec1e90479 0x7ac163456b8a4a 0x8560f38214858f) (w 0x862226c3990899 0x79c10b421983ce 0x146e0f6851a842f 0x26ba229c10d08a5))) (q (q (w 0x7cc52449af9032 0xb160f582c49493 0x28e219cc8170671 0x14a45334a39866a) (w 0x192e325800494cf 0x12326c64d0009 0x191c00246458c8a 0x16e32e805a800b)) (q (w 0x7ea323c68303f5 0x1a1c0fd465d8d0a 0x7ee34481fa8d07 0xe7a342c6cf073d) (w 0x1b6c1eb439f8da6 0x1026373840887af 0x18c2343c7610c61 0x1d9431846898ec6)))))))) (q (q (q (q (q (q (q (w 0x19c63b386708c63 0x102202dc76700b5 0x1cfc32f44098ece 0xf5e39f83d68cbf) (w 0x1982334c7130cd1 0x1b2c33546618d96 0x19d636586748cd7 0x1b62365c75d0e2d)) (q (w 0x1d7433346cf8eba 0x1a363ae868c8ccf 0x1b7a34ac75d0d29 0x1d7c32e46d38ebe) (w 0x1a163af86848cbb 0x191236cc74f0e31 0x1d3c36846458e9e 0x1b6e39a871a8da3))) (q (q (w 0x1a0a002c7350009 0x1cd41cf46838e6a 0x1b7e38386e2873f 0x1c12371c7070de9) (w 0x1c1c32546e78e0e 0x1b5638386d48c97 0x199232dc6bd0cb5 0x1af434946658d7a)) (q (w 0x1aa635e86a88d27 0x4a326c6bd0c99 0x7fc00941ef83de 0x7d60fa801283ff) (w 0x4a0f8c1f10025 0x7f400941f383e6 0x1af63fe801283fb 0x4a37ac7d10025)))) (q (q (q (w 0x20540094705901a 0x1c4e40880128e0f 0x4a38bc7b30025 0x1dcc00947199032) (w 0x2e00582068027 0x81a007c00f040d 0xe6c28d40118022 0x7ac53342078a46)) (q (w 0x148e0dd8a8c8a37 0x23b238dc1b71521 0x88416e47358fde 0x3c00581f28e7f) (w 0x24069897e8e9f 0x1d7e364838c8ebb 0xe343b0c6530b89 0x1a9e32586a68ec7))) (q (q (w 0x1d9630f897b091d 0x10923b3c6ab0609 0x11dc24047739312 0x17cc23c85f68903) (w 0x1f464dd81948f67 0x16cc31f47ef884a 0x40407d864c8ffb 0x180c564480d832e)) (q (w 0x20464ec85c48c07 0x20561c788dd0c41 0x17442e682890ab6 0x4400589969033) (w 0x8242ab48dd801e 0x1f463e8842094cf 0xc5a526c2bb1499 0x265a546c2d90236))))) (q (q (q (q (w 0x11142474a918442 0x2c0e1e084a49593 0x1d92582c6c90715 0x16642c7476581ee) (w 0x2c2607484a2960f 0x1702585c0f7091d 0xbc0f74b0d8b32 0x1d961968764961f)) (q (w 0x1c02588c6d50e59 0x2440d24b13960a 0x2c5e0ba84ec962b 0x6461d9807b0321) (w 0x127c35980cf132d 0x33c03389969633 0x127c35984e909d6 0x265a58ec44f1637))) (q (q (w 0x171a50eca1d022e 0xc7430b83930512 0xe4c13282b6963f 0x1d4458f8620856f) (w 0x2c7e3a8861b0e6e 0xfbc590c14d09d9 0x2c96306863a9647 0x171a593c363049d)) (q (w 0x14da329c38f0ca6 0x3643ae4b298766 0x2cae17d86128ebb 0x18ea596c0310949) (w 0x20a446e4b2b9656 0x2cbe0e48a5691bb 0xee2598c26511b9 0x8d42b4401f803e)))) (q (q (q (w 0x140c28283aa9667 0x14161bc88dc8a07 0x144c4f1881f06fa 0x11ec52a49e3885e) (w 0x2cd615788dc94ab 0x187259bc1cf0715 0x2ce62b385c70462 0x2b0259dc56f0aa1)) (q (w 0x1732560c1cf0386 0x173a59ec3dd07b2 0x128a59fc5d107c6 0x7c20f4b418226) (w 0x16dc46f401f8842 0x2d0e15885d291bf 0x16dc5a2c51d0b1d 0x188417485fe968f))) (q (q (w 0x181c22885f09693 0x2d265a4861a9697 0xb345a6c6090be5 0x10041fe841e969f) (w 0x173c59a843e96a3 0xe8c1d385b10b9a 0xbec30d855b1656 0x2cd6418863b0bf2)) (q (w 0x107c02a801b0c99 0xac44ab4b538846 0x31c22649578512 0x207a5aac48d0922) (w 0x2d660e48b578a0a 0x31c2268b530ded 0x237a5adc48d0922 0x23725aec22f0ade)))))) (q (q (q (q (q (w 0x18ec4d5825f05f6 0x11541fc4b5f8b3e 0x1dd25b0c8290756 0x10c428685d112ae) (w 0x2bbc5ac450d884e 0x143428a89578392 0x209c368870309f2 0x9942e7450d9042)) (q (w 0xec1eb88dd0ab6 0xebc24880e9028a 0x14540d48ac10f2e 0x584275403b885a) (w 0x145456287d30a12 0x143427b84010f6a 0x1b244bc89490076 0x1d6c3a887570eb2))) (q (q (w 0xbec23e848308f2 0x167c31d8b2b166a 0xee4ed882309e6 0xf5e30d8b330c3d) (w 0x1436368870309f1 0xfdc1fa88e11631 0x141c41484e909d6 0x16841fa858e9583)) (q (w 0x2cac23e8b1c9633 0x2c76283859f0e7a 0x108c20f805507e5 0x104620880b29667) (w 0x1312499c5b11265 0x13165668123022e 0x2b72566c1271605 0x15742e085c70806)))) (q (q (q (w 0xfdc59384ea95bb 0x163c2c8847904be 0x16c42cf873d1656 0x20844138add105a) (w 0x14cc28f84f31062 0x141c22b8b1a9607 0x99452b8b569637 0xfd45b04b278512)) (q (w 0x237c5ae856f168a 0x184059877496af 0x265c21881a900ba 0xf641df850f0a22) (w 0x25cc117870d07be 0x13742468b450b2e 0xeb428e844508ba 0x24cc2b7899080bb))) (q (q (w 0x252c288422f8e7a 0x1c525aec38b16b3 0x97c1274b63960a 0x287650e849c96cb) (w 0x126c56083bb1321 0x1ed2560c5071052 0x5a4518495792ae 0x2da608c8a5c96cf)) (q (w 0x1b5c0ca80810c99 0x1c5407d83af0d02 0x5428a8aaf1542 0x265c27a84f70362) (w 0x5d40bb87b50fa6 0xfbc1fb814d02d6 0x209c27984e909d6 0x2a425b5c7ed1042))))) (q (q (q (q (w 0x5e45224a9193ae 0x2db6317881d148b 0xc742ad8a910aad 0x18fa5b7c61f0c36) (w 0x299c4904b718b6e 0x187c31085dd0ab6 0x13b24fcc81b13f2 0x2dce0bc8a6787ee)) (q (w 0x27e640f85b713f1 0x236c24685db11d9 0x2dd6384870d12f2 0x1bf42ec88ff15f1) (w 0x2dac222848d0e6a 0x20b42178b750a1e 0x2dc441583b3159e 0x20744ed88231062))) (q (q (w 0x2caa39ac82f0c5e 0xabc4c888dd0c22 0x24cc2e887750ade 0x20a42138431045e) (w 0x2caa117c59f0c7a 0x18f4279803b08c2 0x2b6c593403b8b3e 0x236c59a8991167e)) (q (w 0x8bc01d850f0e1a 0x18f44ed88290b3e 0xee39a85090fa6 0x8be475836b103d) (w 0x169c3bac36f11b9 0x2846317881d1422 0x2b6e0bc83f709dd 0x18bc40e8a1116dd)))) (q (q (q (w 0x2c9c1b589f8964f 0x27e6317881d15b6 0x2c9e5998b530dc9 0x12342488b510896) (w 0x25e446d89f9075a 0x1c2438686ab1362 0x2084279822f0e2a 0x10bc317881d0fda)) (q (w 0xc745488318966b 0x40c2ed881b0c3e 0xeb456a848d01d2 0x18bc40e8adb13f2) (w 0x1c244bc87150d56 0x27e6287870d11b6 0x18bc40e82430ee9 0x136441786390b26))) (q (q (w 0x208c4188b3513f2 0x1f4c31e882f13b6 0x20b421787350a12 0x166c20449f98076) (w 0x56432384f700e6 0x187c400866f0662 0x111c32080051672 0x107402885db0896)) (q (w 0x276446d8197091e 0x1c2c386868112f2 0xed438a87090e1e 0x2a145578515075e) (w 0x10bc31780f3036e 0x146415d85e6800b 0x2dbc126859706ca 0x40c1d6881b1422))))))) (q (q (q (q (q (q (w 0x1d1446d848f091a 0x8bc384870d12f2 0x111426b84e109c6 0x10bc002879713f2) (w 0x2084413803b105a 0x276c41188310fda 0x18f4417862f103a 0x1639a85090fa6)) (q (w 0x163c1d184d91655 0x10bc416859f0af2 0x147c31e8829084e 0x163c1f78aa08077) (w 0x8ba039c59f11ea 0xec039882d16ea 0x14415851f0766 0x1cd431e85090fa6))) (q (q (w 0x20744ed88231062 0x85a002c82f0c5e 0x176c247403b8d22 0xcc61df855880e7) (w 0xcc2204c55b11bd 0xb644cb83318442 0x2b0a20ec5b70a3a 0x29f22f3c51511d6)) (q (w 0x26c446d88b7075a 0xfbc2f387090e1a 0x10bc2db80d509de 0x13ba337c51d0bee) (w 0x107454d83f700ca 0x17c4178866f05ba 0x1f4c28e83f90bee 0xeb4204441d8a12)))) (q (q (q (w 0x25e44ec848d0b82 0x179c204c7090e1e 0x11142708b450b32 0x2dc428487d3083a) (w 0x1be220ec42f0b6e 0x29f42ac875b0412 0x247440d83bf0206 0x17dc5398adb0576)) (q (w 0x179e2db851d07f2 0x2d142cc8409045d 0x1f4c2f3844509c2 0x16dc20e8b710a12) (w 0x20c45af882d085e 0x8be00289db1046 0x10262ac83dd0aa5 0x18cc5a284d90c7d))) (q (q (w 0x107628e85b70be2 0x156c416842f0af9 0x2d1446f8b570b32 0x13cc20e84dd00ba) (w 0x276c41185b7045e 0x1a040c9405d800a 0x241c287422f81d2 0x17e418a842f063a)) (q (w 0x1ff42fa854d105a 0x179e31f82d714e6 0x1442337c6370be9 0x17e437446f99572) (w 0x18fc2d8882d14da 0x1ba641584e907de 0x1cf459f86091661 0x1c2e217882d0b3e))))) (q (q (q (q (w 0x1b94040839d07e5 0x2d4c0a6819516b6 0x13bc34089b112f2 0xfbc38a870901f6) (w 0x1cd65508515150a 0x1cd23a2c55d163d 0x14243e9870b158a 0x20841fc86e90c7a)) (q (w 0x20ac1d985d70fda 0x208c4ed800500ba 0x119c47646e99062 0x25e446d8b5b091a) (w 0x143c384870d1362 0x141239ac3b3085e 0xa24597881f055a 0xab62d8859f167e))) (q (q (w 0x1ed2282ca291265 0x20b44c88501055a 0x1ba447ac4f30e6a 0x20c43f688211052) (w 0x20ac00285d713b6 0x2d0a374c82300ba 0x16c438549078ab6 0x2d844e0841f105a)) (q (w 0xecc2768a5f07de 0x167c487873c8e17 0x1b7c599490f8b62 0x1cd41038b510e3a) (w 0x243c4168af9085e 0x1fb4410870b09ce 0x1bf447f86ed0bae 0x20ac1d98445091a)))) (q (q (q (w 0x146458385c089cf 0x20b457c842f0aba 0x18f4270882b121e 0x23fc002883109ce) (w 0x111424686fd13b2 0x20ac1d989db0dd2 0x20ac47a882300ba 0x20a400285d700ba)) (q (w 0x208c41887ed1042 0x3a4252400593b6 0x6c45508aaf075a 0x5d41f787b50fa6) (w 0x13ac274814d02d6 0x255c28a405d8a0e 0x17043a0894906ea 0x15742178b2b0b32))) (q (q (w 0x2dc4418882d1056 0x20b4217805d089e 0x141c317881d163a 0x144a02ec005105e) (w 0x26c438787371606 0x12741d6841f0dda 0x1f4c4cb81b1022e 0x5dc1f7882b0f6a)) (q (w 0x13a4560816b02ea 0x2c74416842f09d6 0x128a24ec50716e6 0xbb416f44e78782) (w 0x128a385c3650dd3 0x16941d58735877a 0x2dcc4cb84a71052 0x20bc283862f103a)))))) (q (q (q (q (q (w 0x113c4cb81171656 0x13043cb849d08b2 0x17425384bd096e 0x20bc317881d16e6) (w 0x17600285071062 0x10bc0918aaf0fa5 0x33c262882d132e 0xf9c252893301d2)) (q (w 0x129c1fc83db07c2 0x13ac2748067029a 0x141c02e84571636 0x2cf424d405d800a) (w 0xab42cf84a7093b 0xe745a442ad8b62 0x193c399874d1166 0x188412c823105d2))) (q (q (w 0x276446d85c711da 0x143c2be870f0e1a 0x25540c944c58aba 0x1f4c0a981b10afb) (w 0x127c3cb80e90226 0x10bc26284a70982 0x20ac3da82ad105a 0x115c20e89910a02)) (q (w 0x209c414862f105e 0xab627985070fda 0x10761f083e71265 0x14399c507159d) (w 0xdac4fb821491eb 0x8c41db86470d1a 0x188457c853904b2 0x17642fe85c70b82)))) (q (q (q (w 0x2dc441588ed0aba 0x20b421787ed104e 0x1c3445e89d911b6 0x96628787090e1e) (w 0x28721dbc82d085e 0x1c3c4f145fd9052 0x13c41f788b70dda 0xeb41de899702ee)) (q (w 0x129c26087970bfa 0x20b42838b6d076e 0x20bc2798258876f 0x250a12cc82d085e) (w 0x265a2fec1a90362 0x16642ca824d122a 0x20ac28f855d0b82 0x1c3c4ec882916e2))) (q (q (w 0x13cc24285fd0a26 0x157458685949287 0x265c415851f049a 0x27644a183bd0776) (w 0x1e5c2fe85130e1e 0x137426f82590982 0x20b421783b708b2 0x13fc28087b511ea)) (q (w 0x1214414882f1322 0xab440e84f30a0e 0x966418800500ba 0x16c42cf841d0939) (w 0x206c1968304876f 0x264224ec2bb05ae 0x115c2838829076e 0x20ac2f3881a89bf))))) (q (q (q (q (w 0x17d42fc88ed0a2e 0x70c35588db093a 0x143c3cb87150e1a 0x129425384c901d2) (w 0x127621784f30936 0x10bc3f688270989 0x28c2262c82d1056 0x265c0bc851787ee)) (q (w 0xef41dd84c50ed2 0x264428087b5093a 0x175c22b84df105a 0x13cc156881d04b2) (w 0x20c4414850700ba 0x35c22f4005800a 0x35418b405d89da 0xab61d9848c84b3))) (q (q (w 0xc5224ec4450919 0x1441244c585ae 0x137e18e838a800b 0x20022f3c2b10725) (w 0x1da659985fd8dba 0x10bc41685731265 0xdc1114827884e 0xb8247ac5530aa2)) (q (w 0x250e18d831905d6 0xeaa4aac6390b29 0x15cc1d5495787ea 0x131c26183aa932f) (w 0x278e032824e93b7 0x27de2a883db157d 0x133626784cd0755 0x22e24fcc6e507e5)))) (q (q (q (w 0x13a245cc47b0826 0xbcc46e405d80ba 0x28762838b709423 0x18a2514c16509d5) (w 0x2a52536c60f067e 0xdcc3ba4a7d87ea 0x16941b185948eeb 0x18fa548c3f514be)) (q (w 0x1dd440e4a958a0e 0x2a123bac82f0c5e 0x2a4240ec1b701e6 0x147a548ca7d0c7a) (w 0x2a4431f8a9b8b6e 0x2b0632686e49573 0x1282561c2d50635 0x18ac18c84790a92))) (q (q (w 0x2b161a281190c5a 0x24ca57cc33f0c55 0xe0c46e4b038ab6 0x12541fc4b0d8702) (w 0x14742db83db13ee 0xf7424d43f991be 0x27de3028af8892b 0x207a57cc45d0bed)) (q (w 0x23743da837d0392 0x64a3dac2f3161a 0x103c2744b0d81e2 0x13fc5654417882e) (w 0x115c28389db082e 0x2c761a2862a882f 0x115c28384951321 0x17d224ac8291636))))))))) (q (q (q (q (q (q (q (q (w 0x2b4a414c60505a2 0x2c6e3ba8005098e 0x2d6c372839d1665 0x3b44d8897916a6) (w 0x3b62878ad50e12 0x13cc56585a71421 0x20ac1d980ed1423 0x209c3cb862907f2)) (q (w 0x208c56984cf07ce 0x175c3f688211636 0x1430084a7104a 0x1b3410340ed8eea) (w 0x112456083f287f3 0x123402a801b073a 0x25e445b842316b6 0x143c56a87091362))) (q (q (w 0x14240d146cd885e 0xe2c57788dc8fdb 0x1c5436487b505e6 0xe2a413c31d0a1e) (w 0x207c18e87b5129a 0x209c2588797069a 0x209421784951046 0x3b430086270c56)) (q (w 0x2b4a24ac0050eea 0x3b430086270ae6 0x2b2a3cbc0050eea 0x11544c883ab0b52) (w 0x12543cb882c8f6b 0x3b4300862b1422 0x191a002c0050eea 0x98c12740ed8d96)))) (q (q (q (w 0xe8c3068a42892b 0x1e5e30683aa8eeb 0xeaa413c4b11615 0x2032415c991164a) (w 0x1712406c19502a2 0x2954268482d8e22 0x1442268c59f083a 0xa6c32747538ea6)) (q (w 0x83429c494d8532 0x177c18245638ac6 0x284608181968bbf 0x24ca521c4271605) (w 0x115c2f84ac1884e 0x2bbe2068a3695a7 0x2392585c55b0aad 0x47c24f4b1b82f2))) (q (q (w 0x29541d54b1f88b6 0x1c5252ac59f083a 0xb6c1b248d591aa 0x2cc636a874a964b) (w 0x145259ac7110a29 0x11745144b39895e 0x15441f38ac69453 0x2b7e56f85149687)) (q (w 0x2cae1d385a91655 0x10dc52c87110b8d 0x2d064708b40968b 0x6825abc15b033d) (w 0x183c3154b5f8236 0x18ec45c862696c3 0x18ec31185cc96d7 0x20b452c4b6d8b52))))) (q (q (q (q (w 0x4440d2482d886e 0x2dd628e85f296df 0xada5bbc5190a71 0x29e0a581a5014e) (w 0x7ba563c51d158d 0x69a5bcc03301a6 0x72441d4b7b8246 0x2dfe19a884696fb)) (q (w 0x165a5c0c24906c9 0xa941424b838a3a 0x1edc0e3883a970b 0x2e261268364970f) (w 0x2e2e260833516b9 0x19325c6c69904e9 0x191a5c7c15502ae 0xa1a5c8c28b051e))) (q (q (w 0x10e44db4b938b1a 0xa2c14781fa936f 0x2e5e0ba84f0972b 0x26125ccc2ed06c9) (w 0x2c41f8011001e 0x11f423a85f09737 0xa0a5cfc51d173b 0x4240d34ba18546)) (q (w 0x26544754ba382de 0x2e9652a8842932b 0x2e9e27680d709d1 0xa12463c0f3118d) (w 0x26cc2104ba98552 0x2cc65988b489757 0x20525a4c83f1735 0x14ea40ac2950aba)))) (q (q (q (w 0x23b247bc62111ee 0x247457c4b9b91b6 0x76c1c94bad930a 0x2ec613285d0975f) (w 0x17fa5d9c3471691 0x17023a5c2e70e96 0x1bbc215841f07fe 0x2ed645e87370e4e)) (q (w 0x13aa5dbc1c70f5d 0x82413b4bb99322 0x128a5dec9871777 0x27ca5dfc49b16f2) (w 0x15442ac855b0412 0x2f0623d84ea8aa3 0x9da5e1c2a313a1 0x102c21f46a18d42))) (q (q (w 0x2f065e083aa978b 0x129424f83db1771 0x2f261888364978f 0xb725e5c0d103e5) (w 0x2f362fb85f105e2 0xf124d6c11d1359 0x129424f83c587b6 0x17da5e8c459179f)) (q (w 0xbc42fb4bd388ae 0x17da5eac4570be2 0x2f5622b8bd505ba 0x2f025ebc2470e15) (w 0x87418c4bc194de 0x7c40f7828697b3 0x5060a081e497b7 0xe32111c2230ab1)))))) (q (q (q (q (q (w 0x5cc32c4bdd838a 0x2f7e28087c08cb3 0x12562cb84950b1d 0x68a5f0c11d0341) (w 0xeec1d54be382e6 0x2f9e113894297cb 0x28fa5f4c2970ef1 0x2fae1398309046e)) (q (w 0x191a5f6c9d51145 0xb041814bef8d2a 0x2bfe14a8afe97e3 0x128a5f9c69904e5) (w 0xc0a5fac3e707ba 0x2ba25fbc6bf12ce 0xc41e24ae98b0e 0x250a1e2c4a5093e))) (q (q (w 0x15625fccbe7005e 0x2f025fdc02f0062 0x2f06252849f0776 0x2ff60b0850109d9) (w 0x2ffe090811b128d 0x2bac22f847709d9 0x1c006812c95d7 0x30065ff81a6825b)) (q (w 0xc6418a81211795 0x11de23b845e9807 0x2ee2602c20f111d 0x154a603c3ab08aa) (w 0x1dc0d34c098ada 0x2a1e2138a869817 0x279a2a4c549044d 0xb72036c06d00e2)))) (q (q (q (w 0x1034176859506be 0x1652038c5a50c76 0x103631d84dd06be 0x279e2cb863d09d9) (w 0x30362bf84e10c7d 0xd7c31c836113cd 0x18a4498840d181a 0x36403883ab07ce)) (q (w 0x2e7430085f30be2 0x14bc20682dc80e3 0x17c406c8071040a 0x1d3a038c6010be6) (w 0x24c4175852d06e6 0x364038862b0c4e 0x1c630085f30be2 0x10362c8840f0b2d))) (q (q (w 0x1dba207c4331379 0x108a498c07d0116 0x10cc2e349e78766 0x3016602883a981b) (w 0x10bc5d5cbab0a29 0x3046081848e981f 0x21843ec81bb0ef5 0x1f9c0a987c89827)) (q (w 0x168c2c84c1590ae 0x40c53d4c178b62 0x306e21784209833 0x307645283b30849) (w 0x2704328c6510dd5 0x22c3ec4c1f8766 0x12342f085369843 0x17861d98979117a))))) (q (q (q (q (w 0x21aa611c64b0d2d 0x1c1a612c78b054a 0x309e44f800f0016 0x1fda614c29f0015) (w 0x30ae429800f0016 0x43c616c0990349 0x1a2e0b7868a985f 0x2c0f881ef04fd)) (q (w 0x17c5874c31801e 0x30aa587c28304fe 0x446184c2b8022 0x2c00786f49863) (w 0x30ce3f180110fc6 0x2c00780110ff5 0x45418d4c3590ca 0x2643fd4c378436))) (q (q (w 0x30ee2da827e9873 0x187a61cc0971871 0x5c43fd47538ea6 0x10241e14c3d82da) (w 0x310628e8558987f 0x310e43383b310bd 0x2c52622c51d0aa5 0xeb42ac4c4783ae)) (q (w 0x312e45e85389893 0x18ea626c9b30a29 0x35418d4c4f84da 0x314e120828698a3) (w 0x2f0e2d585b51785 0x90462ac5a70b21 0x16dc2ab4c578b72 0x5c40b6895a8aaf)))) (q (q (q (w 0x70c3dc4c59909e 0x31762dd863e98b7 0x317e0e6843711cd 0x2f3a630c9b10841) (w 0x167c2e74c638b76 0x319e0ad8be098cb 0x2f82634c45b179d 0x4a5f0c50b02da)) (q (w 0x31ae04c8095012e 0x31b60918099034d 0x1452637c1251349 0x3641b24c718862) (w 0x23404889a498e7 0xc40d34c75824a 0x2f2c04e81a698ef 0x142c0918c7698f3))) (q (q (w 0x31ee0318a3098ef 0x165a484c5b91211 0x14b455f4c7d8492 0x1acc0944c7f874a) (w 0x87c1424c81893e 0x23c37a4c8397f6 0x2fdc1c44c858126 0xb40198284990f)) (q (w 0xc545e5863d1913 0xa8c6194c8b8632 0x2e862dc8ba0991b 0x147c647c241182d) (w 0xb2e16c82cb0022 0x18a431583e70aed 0xfdc0b484ec8aef 0xf5400b803c9923))))))) (q (q (q (q (q (q (w 0x11041d08442807b 0x1106217851287ab 0x107a221c2af1865 0x1452649c48d1312) (w 0xbec39e495f92be 0x28962d98a24992b 0x325e2b685b30b9d 0x99464cc5b1167d)) (q (w 0x16c44ee4c9b8b56 0x5ea64ecc9b178a 0x13a45dc8c9f80ce 0x1f743c8850708a6) (w 0x156c56f84af0982 0x17e43f587e30b9e 0x16c427d863b08f2 0x1f7c1d581c91056))) (q (q (w 0x1ebc3ec8c9d0872 0xdcc1c1826506fa 0x16ac3f184271936 0x22e645c893288a7) (w 0x1fa2560cac10a29 0xbcc3154c9b8c5e 0x30cc650c60f193b 0x2644311873c9947)) (q (w 0x329665187e30ae6 0x329465187e31171 0x30cc307873c9173 0x10ec1d548b99172) (w 0xf9c1ed88de9947 0xeac22a8a9c994b 0x2f062838bc0953b 0x90447a83dd0786)))) (q (q (q (w 0xb6406a80d11866 0x1f8c00480d905a6 0x2a721e1c51d0b6e 0xf0c37a83bf07ea) (w 0xf0e034851d0fc6 0x255c1df845d0de9 0x1a41e185f70f66 0x1bd21e1c51d0fc6)) (q (w 0x9da653c45d07ee 0x18d42f84ca9929e 0xf0c2c883bf194e 0x103454e851d0b6e) (w 0x14743f185b70786 0x259428e8b4a8787 0x10361e18b470fc6 0x103455f859f0af5))) (q (q (w 0xf0c5a3851d0b6e 0x30cc5a788f4881b 0x165c5a382630496 0x16dc20683dd0786) (w 0x18cc27748f58a3a 0x11742f885f701aa 0x1d9625a87648c67 0xefc47a86330de9)) (q (w 0x14741e18b47081a 0x169c12f89aa877f 0x1c42f982cd1866 0xefc1e1c51d0c02) (w 0x88c5a78c32877f 0x16dc003824b048a 0x93a206c3bf0a3a 0x36416886f5043e))))) (q (q (q (q (w 0xb4630485f10be6 0x16dc2ac82631866 0x18ce20683bf0a3a 0x14742ac820105a1) (w 0xb462db840d077e 0x88a39fc73f0de9 0x156439f800905b2 0x10341208af90e7f)) (q (w 0x16dc1688c330486 0x174247ac3bf0a3a 0x10dc3ef445388a6 0x9cc47187370b8e) (w 0x2fec05a876f052e 0x23d41f183eb0dea 0x180422987e70af6 0x90c3e9873f0be6))) (q (q (w 0x30cc12e82610482 0x8dc206863305a2 0x16dc2ac82090ab6 0x9861df88df0a3a) (w 0x193c25d874d0bfd 0x248c310861d051a 0x259c4ec87510b86 0x1e4419683030d5e)) (q (w 0x9bc11180330292 0x156410487e10f9e 0x87c65342d18faa 0xbac17782d10fa6) (w 0x17c42f982bb059a 0x30cc1f582e30c12 0x1fac3f3857b1686 0x1f8c1e1859f0b4e)))) (q (q (q (w 0x237c2ac855b0bae 0x16442cc8597077e 0x9862db851d04c2 0x18b2168c3430629) (w 0x12bc5f642ef8686 0x12d43d143bf911a 0x12c444a43c3895e 0x1e82206c3c30f5a)) (q (w 0x1e4225dc87d0982 0x31445af46338982 0x364170473f8236 0x22222f6c2f10bda) (w 0x27123e9c40d0976 0xf7437d48f58b76 0x12c444949238936 0x18413f49658f56))) (q (q (w 0xc5406882e0938b 0x16e431f4b438632 0x329e257886c98a3 0xa12493c24b124d) (w 0x9843f449c5938a 0x2c360d58b0c9957 0x189a656c0f3032d 0x14c41d4852d09a6)) (q (w 0x7443ef4caf874a 0x210a48bc9170ede 0x8dc2c94cb1885e 0x32d61558b489967) (w 0x256265bc5010f6d 0x141c45849598392 0x2c662d88b189163 0x2ffa4d3c5b9134d)))))) (q (q (q (q (q (w 0x142c48f4bff824a 0x2ece1a08bb2923f 0x2ff2609c9171825 0xf0c25d4bfd8a12) (w 0xf6116803c8787 0x2e8a116c60715ed 0x142452d44bb8a12 0x26b628589ac94b7)) (q (w 0x1d2a3a7c0110e9d 0x43c623474b8bba 0x1a2e284868a95ef 0x2e825d1c2031785) (w 0x16c46324ba18482 0x29fe2848a7e9787 0x318a600c91f1801 0x16e44934c478c7a))) (q (q (w 0x1dd61d48774924f 0x2d0240ec4b11039 0x27542bb4b418a16 0x130e2618ac48aef) (w 0x2e2a562c00d17ad 0x16dc5634b8b839e 0x10c403e8422958f 0x214c6154bd78766)) (q (w 0x2cb60168b2c9857 0x318e003800902f5 0x13aa4fec07713f9 0x147455e4c6589e6) (w 0x105421f4abd91be 0x85265cc5d30b9e 0x10c43b64025804a 0x32f61d9853a9977)))) (q (q (q (w 0x18fa65fc11b14e9 0x14bc2e74cc18a12 0x14543ef4cc38a5a 0x16d410e89d0998b) (w 0x33260168318998f 0x15da665c6010c51 0x56c5af4ccd8c02 0x15de10e8576999f)) (q (w 0xb6461a823f03f9 0x70c3dd423f859a 0x154c204857a99a3 0xecc21784228aa7) (w 0x32fe65f80108af7 0x96608d825916bd 0x682669c3791865 0x1a41274cd58222))) (q (q (w 0x33662c88cd78b1e 0x32fc601821b03dd 0x336e17d8628997f 0xc5266ec4330f01) (w 0x15de16686050aee 0x337e453855d115d 0x1c62670c01117b5 0x228c005800f0022)) (q (w 0x30fe61f855899c7 0x127a229c5ab08a5 0x33c0944ce588f2 0x33a61208c3a99cf) (w 0x7d2675c119062d 0x14ac005800f0022 0x33be164874e99db 0x1e2a678c01103dd))))) (q (q (q (q (w 0x37c0364cf38866 0x1b60c1818101ba 0x193206ec4570d65 0x193206fc151029e) (w 0x5ac27640ef81de 0x33de33b849299eb 0x16d467cc2a90505 0xd941b88cee99f7)) (q (w 0x33f6049828686e3 0x2a6e2c98a9b0b29 0xc5a67fc2ab19dd 0x340616b84c50066) (w 0xcc681ccef062d 0x12941ed8a369a0b 0xbc6644a37893e 0x341e10d82869993))) (q (q (w 0xc5a684c5b90b2d 0x87418a4d0b823e 0x31962228c649a1b 0x2c3a687c1270631) (w 0xecc5ad4d1182ee 0x12d407b89f296b7 0xb0418249f3865a 0x34561798cec9a27)) (q (w 0x345e03280691461 0x1e9400780110f29 0x320a3d2c7a50016 0x23044f74d198c7a) (w 0x9d434c838893df 0x4400581f08d33 0x347618b82f31a37 0x30aa464c8c904ed)))) (q (q (q (w 0x309c1b58d1f8c5e 0x44676874f1352 0xde41be861517da 0x15ae588856a9a43) (w 0x283a588c4390755 0x33b40f88d238b62 0x348a692cd210692 0xd246768355049e)) (q (w 0x214a127c26f1a42 0x3494005824f06d6 0x2f0a127cd210692 0x3c429c52d0722) (w 0x93e6908349049e 0xd2412788530021 0x330c618424f9a42 0x93c46e82a70b6a))) (q (q (w 0x93e1be8d210692 0x21541a4c62f114d 0x20cc317884490a7 0x40c07887a091bb) (w 0x1c9610787249a4b 0x3c008800b12b5 0x71c0e1876a9a4f 0x1f5c079884c9a53)) (q (w 0x3cc41c4d2b8f36 0x1e02692cd250f32 0x4a696c1b3036e 0x22346934d2f801e) (w 0x4400587049a4f 0x309a698c897001e 0x253c2104d338022 0x83c454494f84ea)))))))) (q (q (q (q (q (q (q (w 0x115c5e34d35908e 0xf9c4584bc78a0e 0xf844584d3787ba 0x15044914d3987b2) (w 0xeac57784811162 0x13ac5378a311a6e 0x23c2240c4570a0e 0x1092577c4410116)) (q (w 0x34f61d98d3b8116 0x293269fc103060d 0x187449085390bf2 0x293646d89531466) (w 0x9ca62ac24318a9 0xb40d04d41846e 0x351614a838c9a87 0x351e19281b50715))) (q (q (w 0x273a6a4c2bf0611 0x1aac69f4d4b8116 0x353e2798c949a9b 0x141c3ef810310f9) (w 0x1aa43a64d518a12 0xf9405480468d53 0x14c42968626808f 0x28b445a88688153)) (q (w 0x2de15a80b69aa7 0x165454885b913c5 0xb5c2fa49e38b1e 0xc944b58afe9aab) (w 0x33e604a8cf89aaf 0x17426acc20106a5 0x356e2d8859f0562 0x144a59bc335166d)))) (q (q (q (w 0x10d621a8d5d95ba 0x357e25b84bd0dae 0x81c38e84350da9 0x187425b84bd0bb2) (w 0x236c4ec89490c42 0xe2c36186c50d8e 0x2ada21ac32f0aba 0x45418c45d9897a)) (q (w 0x8742a9471d8442 0x9d400e8218956f 0x95c4594d6184e6 0x1b5434987311ac2) (w 0x159425b84030dae 0x171428a85130ace 0x1b1c4ec89490b8e 0x117450f45658d8a))) (q (q (w 0x68e04a81a28e63 0x157455880250a71 0x1676201859c804b 0x357a6b0c24b0505) (w 0x252401286210d26 0x1b1c45e88db13b2 0x157435f86c30d8a 0x1a4e14d82950716)) (q (w 0x252439b8d5f0a29 0x1a340128727117a 0x1a4c197894d0c8e 0x9614d82950532) (w 0x292a346cbfb187d 0x55c320469382ba 0x358e2b686289abf 0x1a926b2c1530f7d))))) (q (q (q (q (w 0xfd42c94d678546 0x6f443e4d698b42 0x35b614e8c0c9ad7 0x35be084815b0339) (w 0x1a926b8c2090611 0x1dc1424d7386f6 0x35de2da863e9aeb 0x35ce3df83771ae5)) (q (w 0x3494192896b1a8d 0xeaa4b5c8390f42 0x10e421d84cd0c06 0xe0c35246039506) (w 0x17e44f44a838702 0x15745ba888293d3 0x1b144ec842f0b82 0x217c444898d0716))) (q (q (w 0x35e62d284cc96eb 0x78a6bdc4b70dad 0x10bc4754d7d8552 0x3a40a48d7f894e) (w 0x1b1c4608949151e 0x2bc1c6887d0d7e 0xbe46be88850572 0x217c132838505e6)) (q (w 0xa2442687dd0f7e 0x2844ac40af9506 0xe3436086710306 0x1afc46081951a9e) (w 0x21340a9887d071a 0x1f74154877f0512 0x3a46bf81468143 0x1afc460887d151e)))) (q (q (q (w 0x22141c686c71292 0xe1417982f90142 0x1efc057828904ca 0x213442f87dd1506) (w 0xf9c28e89ca8143 0x26a41a58ccb0c56 0x16641368b75070a 0x220a057c8850c76)) (q (w 0x25244d5842f1aba 0x12dc36286c713b2 0x25a41c5825f097a 0x18d4444898d070a) (w 0x21bc2fc86010c12 0x2dd643e885f10fe 0x60a6a7c42f12b1 0x19d432081950096))) (q (q (w 0x1c5407c80ff0d02 0x191c21785130afa 0x21bc6a7829b0532 0xb8c0a987ff10fe) (w 0x2cfc4c8404b9072 0x19d626b85f48afb 0x17426bec02f0451 0x13342cf873d0826)) (q (w 0xc744c686010c56 0x15f464a44139102 0x1dc51183850b3e 0xe2c35f88c1032a) (w 0x54c44085b50826 0x104e42f884d0f7e 0xbc114867518b9 0xe1412f8a2304fe)))))) (q (q (q (q (q (w 0x16e405784f30096 0x21f4209888516ea 0x12e42687bf10be 0x12a057c8c10329) (w 0x12e05087dd1506 0x28646083590325 0x2c3446086bf1a8d 0x1e8454187bf02a6)) (q (w 0x217c41c884d0096 0x28435f404b8fba 0x34944b58d470827 0x221a4b5c8390f42) (w 0x183c3524b758c5e 0x36062cf8c969aff 0x12c6c1cb751099 0x361e2d586a49b0b))) (q (q (w 0x60c0bf847101c1 0x1a5c11d81f904aa 0x14c320864b0cc6 0x2a3c0ca80f901fe) (w 0x2a0c3df815306ba 0x1b0446086b70ce2 0x1ffc437838d0d7e 0x1f7442f826f1072)) (q (w 0x14e15d82890262 0x82411b85b90501 0x654490835d00ee 0x1afc46089670d6e) (w 0x20e4444898d0716 0x28ea0fcc15310be 0x2dd40fc8acb04da 0xaec3ee8a830f7e)))) (q (q (q (w 0x14e4268d8500a6 0xaec160804b110d 0x1f72025c839109a 0x2134029885f12d6) (w 0x3e407f8c2280a7 0x9540278a8f0476 0x1adc338835d0306 0x54c35f86c11182)) (q (w 0x18ac27f84cc809f 0x26345ba88810c02 0x13c42f838b063a 0x1ffc43785010f7e) (w 0x13cc3ee826f1072 0x34941928a1a809f 0x12c029804f0f42 0x1f7442f8839109a))) (q (q (w 0x12e42f87dd1ad6 0x296c6178063128d 0x3302027cbfd0d16 0x12e02580538b72) (w 0x1cf2027c1d3009d 0x72443e40f98bf2 0x8ee1bc86a483f3 0x8ea12ac42f11cd)) (q (w 0x12e025823b86fa 0x41c01182070a79 0xafc5c886cb0cce 0xc0c1838bf1057a) (w 0x15c43164023841e 0x81c11985388cc7 0x1934320871f0c8e 0x9cc13c807f010a))))) (q (q (q (q (w 0x5546af4233841e 0x8cc14582728d2f 0x248415e82bf06ae 0x1afc4718967117a) (w 0x83c0de838b0c5e 0x25ae2cf8ad88467 0x8c4428b8b13d6 0x22f446d8273052a)) (q (w 0x1afc36188e312ce 0x21f44378233041e 0x301a011c87f0ffe 0x16c40b08b3f14be) (w 0x72444287bf0b3e 0xe241c58289052a 0x248251dc5091102 0x1afc011896706ae))) (q (q (w 0x1f7431788871476 0x21bc444898d0466 0x217c43e87ff10fe 0x24aa011c839041e) (w 0x208c3ee81bd0116 0x8ce42f887d0096 0x22143da85731785 0x24ae4408289052a)) (q (w 0x28ec2ad831d1995 0x238c51986bf0a72 0x8cc49582730d36 0xaec1ac83570bea) (w 0x180441c820f10fa 0x18bc44380710a32 0x12c411885f0046 0x15cc568492b909a)))) (q (q (q (w 0xa54442859f1786 0x2b4256cc8810512 0x2fc626784cd0b4a 0xc74192899b0f42) (w 0x221c4958ad9190e 0x220410780230c5e 0x12c4118839109a 0x199c083402390be)) (q (w 0xc1c4f58b910036 0x259c46d827304f2 0x28ec35f86c311c6 0x17cc11985f90312) (w 0xaf415f835906ae 0x20e43ff887f0576 0x147443e804b1046 0x263431788871106))) (q (q (w 0x213442f80231112 0x28ec0de87dc8037 0x6c49041078716 0x41c35f89671072) (w 0x2634444862f110e 0x12c411887d10be 0x102454e401b909a 0x147453e801b0412)) (q (w 0x220431788870b6e 0x6e0118883109a 0x221c025c51d00e1 0x8c441801b0c5e) (w 0x14240d3401b909a 0x16cc53b8a248047 0x2cfc1168b10820f 0x167c2d882338ba2))))))) (q (q (q (q (q (q (w 0x6e11d801a8ccf 0x662490c28904ed 0x1fc325492b8116 0x36416e4a3b810a) (w 0x2a7628481a494ef 0x2b662cf85b10ba1 0x9d2588cd250fb9 0x147461f4c239226)) (q (w 0x357e19f86a4990f 0x164a6b5c2410b25 0x265a6c2c25d04d2 0x16b62e885d30b5a) (w 0x16b44cbc4391945 0x238c5dd83188b5b 0xe3449e86bf01d2 0x2cfc5e285929777))) (q (q (w 0x9042d18cf90ba2 0x27146448bca9947 0x322610e8bd9062a 0xa8c1208cc71875) (w 0xb3430486749877 0x30ec3528c9516ea 0x21344408acf0b3e 0x271464546758036)) (q (w 0x19d633a88849877 0x252428984f3189d 0x1894213838b0d8e 0x359c6c385cf0ba2) (w 0x6c18e833f1abe 0x129c59787be998f 0x15cc31584f30a06 0x359c536860f192a)))) (q (q (q (w 0x359e00d88810512 0x147c6c3cb191055 0x3a455784a71336 0x1efc1658153062e) (w 0x322c10d8a83128e 0x2b644938b3f084e 0x2b3c2cf8d671912 0x331c00d884d1102)) (q (w 0x328c65f42cb910a 0x22042cf8d67124e 0xb2c3ee801b10fa 0x21f44428675198e) (w 0x99435242cb90be 0x1a92541c2f30ceb 0x14745ba4c8b867a 0x32fe08589469947))) (q (q (w 0x331e2e3875f0e85 0x36262ae8d67885e 0x81c38f84351299 0x3624317842f004a) (w 0x1ffc43f886f1106 0x222400d82fd109a 0x946518ab6804b 0x6c411887d109a)) (q (w 0x208c165885f0b7a 0x164c26c8aca804b 0x9fa21ac5a70482 0x10d428f821d04ca) (w 0x357c2d382410b22 0x2dd255bc01b0c7e 0x2adc2de884d199a 0x15dc21a86a49947))))) (q (q (q (q (w 0xbb45a144358c7e 0x328c10e8d0d086a 0x10d600d85bd156e 0x183c4e583e70c55) (w 0x129c520457794da 0xb2c21a80249483 0x13cc39e40259046 0x18744b585128597)) (q (w 0x1b0c36388db1292 0x2f0c213855b0716 0xc744448a8315b2 0x157421785c6886b) (w 0x276414a88891106 0x10d444289110d8a 0x26aa4b5c31d10fa 0x154c2d382091a82))) (q (q (w 0xbcc5ba851d0d4a 0x244435f88e312d6 0xc7421a8885052a 0x1d5221ac87d109a) (w 0x283a4b5c01b059a 0x8044b5851f19ae 0x167c42f843504de 0x19d44e8496b804a)) (q (w 0x25ae4b5859f1102 0x1a62c7806916c9 0x2892541c51d169d 0x2a0c5ba4a258876) (w 0x1a9255bc01b109a 0x328e2cf89ab04be 0x97c50785431685 0x328c33a8bc30d4a)))) (q (q (q (w 0x10d400d896b156e 0x21f221ac85f004a 0x9442f82951ace 0x221444488830aba) (w 0x10bc2b24675886a 0x21fc43786bf11c6 0xe34299801b05fa 0x19d44428889052a)) (q (w 0x9442f887d086a 0x188423585fe886b 0x10ec2e945658c3a 0x99456c443b8ade) (w 0x266c2898d5f084e 0x295c36384a71292 0x6c56584f3071a 0x19d64268b750b3e))) (q (q (w 0x2cfc3bf84391055 0x19d4144829315b2 0x19d643e88810b3e 0x170c27985991595) (w 0x332c253855b14ae 0x13cc220496b9336 0x169c651cacb156f 0x18bc443896b1abe)) (q (w 0x1b144ec88850036 0x21341c686c71292 0x19d4442829510fa 0x96012885f086a) (w 0x18bc4ec896b110d 0x251a21ac38d0d8a 0x25140d28af700be 0x19d608882fd199e)))))) (q (q (q (q (q (w 0x21f40de8cc10fb9 0x15c4267862c928b 0x2514012496b868a 0x1574663402590be) (w 0xa542db88831112 0x221421785b91046 0x328c44349458b62 0x357c31789490b4e)) (q (w 0x21341c684350d8e 0x221414a89450036 0x21f42dc85b11046 0x1dfa21ac02510be) (w 0x1f743df87a10cea 0x6f40e481cf03a2 0x9431e84350352 0x9642f801b10fa))) (q (q (w 0x9221ac2d915f1 0xc9c1c546758476 0x25161498a569047 0xb1a57cc3270f6d) (w 0xa4c50446a78d4e 0x1b1c4a48c709413 0x23c647885149947 0xc6a61dc21b1875)) (q (w 0x44005800f03de 0x23c4c24cc799de 0x3ec0a8864a99af 0x35060cb81950202) (w 0x566322866d02b1 0x9e2336c08b1421 0x359e0cb89139226 0xd9410480e9046e)))) (q (q (q (w 0x26d26c4c315062e 0x26d61d785d9085a 0x124a6c5c4310eed 0x1a9a6c6c3950732) (w 0x24f2353c1eb0192 0xecc4ff4d8f80f2 0x33f61248cfc9b23 0x1eba6c9c5ef00e1)) (q (w 0x13343154d958a12 0x366610489089b2f 0xebc256842d1509 0x82402b82789b37) (w 0x363e1498d8e9b3b 0x1e226cfc0771421 0x31226d0c431085e 0x8dc27e4c498a3a))) (q (q (w 0x34f413c853d07de 0xc1227ec20f0766 0xf9c26945818b02 0x11ee315862908f6) (w 0x1f526d1c2a10505 0x2dfc3cc4da58116 0x28bc3ce4b7f93ea 0x3dc3c84a2f93ea)) (q (w 0x305a6d3c4851a4a 0x22c0cb4c178486 0x346a6d5c0f31b53 0xd2c3154d1b801e) (w 0xdbc6934dad8c1e 0x312c3844daf86e6 0x36c6157874e9897 0x22b26d9c2930ebd))))) (q (q (q (q (w 0xcf46634db58b3e 0x273444f4db7862e 0x36ee1fa84ee9b73 0xe3436289d90dfd) (w 0xc746cb4dbd852a 0x284446086bf0716 0x18d46de88430116 0x14bc2cc859f0b4a)) (q (w 0x34ca6dfc0050352 0x346c2c84d33913e 0x25c26e0c63d19da 0x33b46e0858f09b2) (w 0x18f46df836f06e6 0xdcc1b78c349b7f 0x37161b98c349b87 0x36fe6d78dbf1b85))) (q (q (w 0x371e14a842f12bd 0xdcc6194dc98fce 0x27c26dfcdbf06de 0x2b626e5c29300fa) (w 0x14246df4dcd884e 0x211c33687ea9b7f 0x10bc408867c9b9f 0x20464568dcf052a)) (q (w 0x1afc4608aa91b91 0x372625783270716 0x37246e7cdc71085 0x37262578509029a) (w 0x23046e3866d0fcd 0x12bc193838b0d7e 0x373e2578dcf1ba3 0x20462cc85091022)))) (q (q (q (w 0x109c2e9866d0885 0x252431085150ab6 0x1b0c36388c111b6 0x18f4193838b0d7e) (w 0x167c408466d895e 0xa5449e4811800a 0x1fac456808b0206 0x13cc5ac4dd3908e)) (q (w 0x373c6e94b598716 0xdbc6714dcf8a12 0xdbc3364dd386e6 0xdcc1b78b488cdb) (w 0x373c6e9866d1bab 0x375e28480050352 0x17fc59881f70ad1 0x1d2439583d70bb6))) (q (q (w 0x10bc214839f0d0a 0x145428884650766 0x25cc3848c110922 0x12bc33d88c111b6) (w 0x20d40818a11136a 0x21743ec8c2110da 0x140d48dd710c6 0x230449641f78a12)) (q (w 0x19fc0458a110ad3 0x7dc3ef88611076 0x36fc284837503c6 0x1bfa0fbc0050352) (w 0xfdc2c94685852a 0x171c52085149b7f 0x1b1436389d91292 0x290614a842f071a)))))))))) (q (q (q (w 0x3c6ebc1ef0629 0xdcc6778dd98016 0xd144eb89d506de 0x7d42cb4ddb83ee) (w 0x13941b183611602 0x36226eec63d02f2 0x14bc2c84d898116 0xdcc31e8cc719da)) (q (w 0x225a6efc35f06de 0xefc4df8c3f0766 0x30cc6778ced0116 0xefe18884850c7a) (w 0x14246ef80e9022a 0x225e0d4836f06e6 0xd946c4824d0de9 0x6a46ee88971602))) (w 0x7dc4eb8509000a 0x112f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(5,125356406571143),(7,125356406571147),(8,125356406571155),(9,657604719695413264),(13,117660227911766),(15,100957333674372041076719688),(17,87421510402190),(18,117660630597718),(29,14905428604010761609222),(30,1188999232510689289),(35,114908562792582),(37,136905507004598),(39,67103278983292823385874518),(41,1433759),(45,126033247002113479417102347),(46,8929224051753341321418),(52,8781713152855103619243),(54,3166841946425577551089311086220187494791651334),(56,136905506963638),(57,12618099930801560543254),(80,15237276345301798739990),(83,326707962702462331201356305528479584297110),(84,16711983320),(87,1860004240370647054),(91,4868293345967603203088656224075916),(102,116560246309013),(110,1094496769738989703),(111,123615100178952994481725446),(118,13097638680886774136866),(119,1012654900665982928595003260938),(124,16175038581),(131,1085497268072161446),(150,963870386017198219),(160,8006751720834031911056),(172,163425615864559321056148537350),(200,255042247670697459528776204305),(209,8191142586633432547473),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(251,552179292860523139173266432087),(252,963817603619627037),(253,14905419600110310195234),(254,95117554827398),(255,99515601338502),(259,23757471843),(266,10846928735012546469894),(267,10847144907794660253702),(268,10847144912192706764806),(273,71939609680754869359984774),(274,126456052433063),(275,126455515504774),(276,126456052375686),(278,16309387477),(279,1950141653927059482),(281,73451135944218719355797649),(285,14362878038),(286,1342104577746755594),(287,601696894284350887331099623488),(295,16712081601),(298,36574175471427282584993817),(300,8191183131674529751187),(304,133606166216734),(342,1540287703315832914),(347,8855306451275415290000),(354,282280554095039643588122443794),(355,11289920815357093109778),(357,16376537181),(360,1121502422369714342),(366,837769598330101906),(367,1089971177462849682),(368,1089973376486105234),(375,1121523865061171383),(408,8781690634857973473415),(412,614054529363309102598229131288),(420,133056342835259),(440,8412557571358597554330),(463,14794739153262386675778),(475,1085489570417098953),(476,12027736550504451858438),(479,166885494296197151385344763382030417813695569869406230),(481,117657945710681),(482,8486502191235264069775),(490,16107839632),(491,931039717331005828323848421448),(505,181424519471114),(508,34458075653734221088358466),(516,1071983720075436198),(518,136349643120727),(519,4169279430226541232145),(520,62871706699349633019265160),(521,11843075435739241242646),(523,1121529913180627159),(526,16175014089),(538,133605830877331),(541,8892402627246401388689),(544,1585329197751697440),(545,8892141388778314014750),(550,1522279351851835410),(553,8892402597007952429086),(571,1089992620221554834),(573,9187577548526832779416),(576,1094502817858248858),(586,8781668103664690380938),(590,1540347076943732806),(605,87421443268750),(609,9187518998433074962585),(610,1094477526137757862),(614,1121521666105114777),(616,136355616858326),(623,175934276116512),(627,8523395679932774531207),(638,59489727883970323585424843395913998350),(641,125359158263965),(642,13208954238642357551174),(646,30226576963107594317611036),(651,133605092442251),(653,4316799350066922192914),(655,16242229475),(657,436897544447148049),(676,1049448126262599814),(680,4827785482278861670450123736801302),(681,9150666055327894225062),(683,127558852591782),(689,13208413748962376736809),(690,113652751966364216383176756),(692,157784281120800),(693,2434166482744992868098160277864488),(698,136355549880550),(699,9187559539074112348341),(700,614091106047893552814687387848),(701,12322934004627232448526),(702,8892402629996992766128),(704,1589801458478759958),(718,32946918352194336587268140),(726,616566986126428274668372074641),(748,1585333595798052896),(751,93696068076206599713513494),(752,15237528576022754820183),(755,1085473625417711761),(758,134704335896755),(765,13872496542212319518776),(766,12212194982943049449538),(767,1675403390463148084),(769,5050921703014662684863250532868241),(777,1117027414004367540),(792,27381350458),(793,5829855740962542395422),(800,14351864145614343323654),(801,1860017436120989718),(802,14647012050793696149510),(803,14315123789751604543522),(804,2312442300355490579888528234397714),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,1508763056686546982),(809,34155991687204313848217632),(810,3514655),(811,3547451),(812,87421577379936),(813,3350793),(814,14499591230488700059682),(815,3481873),(816,3547409),(817,1121523315305423032),(818,3350805),(819,1094507215904440465),(820,3514649),(821,3547417),(822,2687543359368142946893433852921251856805912608),(823,133605495554226),(824,3416349),(826,14362820694),(827,3514711),(831,1116998272918749241),(832,3547423),(833,14794739135668052885538),(834,13577312604388260847663),(835,26576044090),(836,26844479546),(837,87971601784979),(838,8781690634858845749391),(841,8191075032089131884683),(842,3186987),(843,117570471193471488694116358),(844,2398328957552807985166),(846,3481903),(848,34155991687194967395319822),(849,3186995),(850,117659825176662),(851,282270278373146871828672757766),(852,3055923),(853,3547447),(854,1400645325454360590),(857,999917878962176135),(859,3383611),(860,3416379),(861,13872496542762075086873),(862,80273610948675),(868,3547457),(869,3187043),(870,2312474498585014647201034555375650),(871,3187015),(872,14647165200672710262850),(873,3219787),(874,14942313105852063088706),(875,15052993570294320398402),(876,3252579),(877,3285347),(878,3187019),(879,3318091),(881,3318099),(883,3318109),(884,133053122240658),(886,3481935),(887,3514703),(889,3187027),(890,711649014735487006),(892,29319845722928921511723030),(893,8486502191785355919560),(895,1657386792527863856),(898,1035908187906162790),(899,1089951383434608754),(901,8929066404872709161106),(904,3023201),(905,1080944184179867760),(907,702641815480746012),(908,1116972981198831736),(909,3579060201952221806617),(910,1040432681274515591),(912,2941281),(913,2941263),(914,31435871654542306642878486),(920,1094496770007195795),(921,1974487),(922,8191327264457543041159),(926,16376537308),(927,8191178618729053544595),(930,1020120928945452853645846184016),(933,222109201236019),(935,125356406628524),(937,36574286124867380446691360),(938,1035929081647349934),(942,1035943925054292115),(943,238048629882912),(944,1445717610041311280),(945,4169450593402942259232),(946,4464634531228745654297),(947,1950089428668399638),(948,826974172487537723501651214402),(953,188571210792974),(954,1121528264047395029),(970,684627416971264024),(971,1121531012692148424),(978,98967590469656),(985,133605831123122),(986,9187573055923261432008),(1000,2951812335760220307470),(1001,136353804386393),(1014,87971601793166),(1015,2730433392477196206094),(1017,4503145590547870250863577975439414),(1019,837749804301860922),(1021,864771402066083904),(1022,16175128798),(1024,14315123807345938333762),(1026,12953485408),(1028,125903880405126),(1030,8296213655892576140887563882962958),(1032,5030624432688565377427294585888800),(1034,299615645461891771489036132384),(1036,4888650045273050160963861810184224),(1038,3579060207452397232153),(1041,1441218405574565920),(1043,12618009843415447429145),(1044,1121529911972421813),(1045,1121526064889823432),(1046,34156139337730741036646417),(1065,133056343523430),(1099,552179292860532146372521173079),(1112,133605160050886),(1113,200118431744044),(1114,864786795631353905),(1115,1504264404458881094),(1116,1121528809910419486),(1117,911181903773496907051444265040),(1118,3383655),(1119,2941249),(1120,3383583),(1121,2629919),(1122,1445673074652561430),(1123,26599578080260235488075790),(1124,1616818657659502606),(1125,1117019159009239136),(1126,1117019161626460249),(1127,69518842983037269615321177),(1128,3088695),(1129,1117024659184681049),(1130,1589806406348177440),(1131,2941215),(1132,1292568830941724704),(1133,3449209),(1134,133053390700598),(1135,133606233923782),(1136,1026940026482163865),(1137,3383599),(1138,1094477526070411403),(1139,299615645461932312132019552281),(1140,36574286124865180886564896),(1141,12986944725439260139551),(1142,13872496542763753201752),(1143,2892063),(1144,29319698112917294823948302),(1145,864793395117564060),(1146,1040432130981970062),(1147,36573843430029008950460454),(1148,999914580024598730),(1149,8855473062466563088465),(1150,8855148803293056737310),(1151,3481959),(1152,100617260548153),(1153,1094496770007425226),(1154,3023183),(1155,8892402614601480544361),(1156,102816082608270),(1157,11142297321521979711530),(1158,828762948495417479),(1159,1094507215367856330),(1160,11806425149669892284448),(1161,1292558934397468686),(1162,68916963040788673358667911),(1163,86871082803233),(1164,7464798280505647068122456495882272),(1165,1020099166546597742856454406176),(1166,1094477525801844870),(1167,968374535870169230),(1168,1360184397399375886),(1169,8597218688323234226386),(1170,999917328803635350),(1171,129754184671371),(1172,1364608281359892494),(1173,1288055334031802390),(1174,226503757856800),(1175,10551974489564368805902),(1176,86871082655759),(1177,16175136976),(1178,9187564043226314105007),(1179,1121523864993988761),(1180,136905506832562),(1181,132507124908234),(1182,2398292919958622093326),(1183,1121530463808848073),(1184,8191322730618527359118),(1185,8929061901822569136274),(1186,29319845722916824535007249),(1187,963850593868234838),(1188,3514721),(1189,2892097),(1190,123616834470152191827386402),(1191,2951812344557387202574),(1192,123314123386402266510065730),(1193,3449143),(1194,124259646652586),(1195,125358554308808),(1196,3579082725450198679581),(1197,80273610948704),(1198,8781690611216795689130),(1199,3579064711051689197600),(1200,2398292928205429145614),(1201,125906967806108),(1202,1089954680358510679),(1203,3383607),(1204,4464634531777360625696),(1205,1121523314298642585),(1206,2810167),(1207,1292563883072208918),(1208,1876188),(1209,3449175),(1210,2810143),(1211,1292581477405999126),(1212,3383639),(1213,3088727),(1214,1292563883072307222),(1215,8486326530506415587462),(1216,1292563332980850710),(1217,7896026205551691227270),(1218,819735405792378934),(1219,3547439),(1220,2810191),(1221,529896368500471543287483908110),(1222,9150548936445525671993),(1223,1040432131183337622),(1224,15302631624),(1225,1117010367546597430),(1226,12654903332112488210463),(1227,1085492868750647441),(1228,8191196629828960985235),(1229,136905506881720),(1230,133606032556210),(1231,16309330098),(1232,999901932284985486),(1233,999917878961684627),(1234,824241204979908742),(1235,129755929600175),(1236,136905506963634),(1237,133606502359210),(1238,118208238706835),(1239,9150301218122102784120),(1240,3383631),(1241,2892111),(1242,4464548962835221446670),(1243,1085498365838753937),(1244,136905507012824),(1245,2744607),(1246,2951794321361710825489),(1248,12322934004627232448586),(1249,1044962120432017583),(1250,1071953480082833547),(1251,13208413754460270542886),(1252,19647110820264355939139598),(1253,131957033582792),(1254,16309330130),(1255,14508844000472858901004302),(1256,74962293218737005958824112),(1257,8486340030308973068315),(1258,16711983288),(1259,842274297670213779),(1260,3481969),(1261,1121521666105204940),(1262,15973564589),(1263,8191070527389791625366),(1264,8191322730068637335705),(1265,8707881129020193341595),(1266,2028448957264014187361744988487686),(1267,1504258906229702670),(1268,1693488165703065656),(1269,13872496542762679066649),(1270,1085498367919390769),(1271,157784281055264),(1272,2398292928205697581070),(1273,4464580488031405129753),(1274,1116976274834137143),(1275,1121529912375042229),(1276,224305472954378),(1277,999920077649698975),(1278,999886538785611791),(1279,13208332681418425950255),(1280,1103514963975757970),(1281,130857051578507),(1282,9150310227517561577527),(1283,130857051480203),(1284,96718529974000387191210001),(1285,13577312602189237444625),(1286,13872496541113814548536),(1287,132507124908202),(1288,10551929453568162258958),(1289,7084261359569871495198),(1290,1026942774925672648),(1291,999917328333758611),(1292,1117027414004408500),(1293,2398328961401299927062),(1294,1892567),(1295,999920077649698963),(1296,15839494325),(1297,130853629173902),(1298,1085497268072161425),(1299,102816283967647),(1300,1094496770006950035),(1301,1080959577744744497),(1302,1080943079768596527),(1303,1116998270905163831),(1304,133605092835482),(1305,3449191),(1306,999917328870465671),(1307,68916963067816319242567830),(1308,7084297404314104045593),(1309,122406174417886809864421391),(1310,13872496542762007986201),(1311,102815746965555),(1312,75262421181789879809728544),(1313,16174096465),(1314,122059885076619),(1315,106115020226720),(1316,102266796662930),(1317,8191075032088930558091),(1318,8539496118570289373311757392994342),(1319,1094477526070509718),(1320,1094477526070542490),(1321,106115221528736),(1322,132506453745868),(1323,3579082729848245190688),(1324,12987016787981636993041),(1325,87971601817742),(1326,1094496769738989718),(1327,14899847322),(1328,1094498969164882074),(1329,12986944727638752886809),(1330,999917328870744214),(1331,122060555894923),(1332,1080982122229792827),(1333,26599578134303431016529942),(1334,136904768413877),(1335,122059885224090),(1336,10551929440923711389721),(1337,1094498968359362743),(1338,828762948898046099),(1339,950361788171845811),(1340,134156727935186),(1341,16926990841650492131688462),(1342,15973761229),(1343,1022432576684834975),(1344,4169401060405654667278),(1345,133606166421685),(1346,29319698144468883111936022),(1347,1085498363892015185),(1348,1292586425275514912),(1349,29319698112917294823981070),(1350,1094475876803010707),(1351,10551803340134145040406),(1352,15168282811),(1353,5756068777307792465944),(1354,1949911),(1355,8191070525190499868814),(1356,130857051701387),(1357,133056746307754),(1358,87971601760398),(1359,5866758253904959512715),(1360,3579064711052293357600),(1361,1544765462205054998),(1362,1508723469435715598),(1363,16926990841650492131721238),(1364,10551929453568162258970),(1365,26599578080260235488083990),(1366,26599578134303431016497166),(1367,29319698112917294823981078),(1368,13208413754460270772294),(1369,1657386792527921249),(1370,26599578080272879938953242),(1371,1585388572453380128),(1372,133055806808251),(1373,71939609680746622754275463),(1374,8966189604093008986312),(1375,8781695141208057888968),(1376,12987593322951579729952),(1377,842273746773524627),(1378,8929066404873044705419),(1379,74962367014717751138255046),(1380,1540347076943732758),(1381,136905507045596),(1382,8523395679382683443335),(1383,1974494),(1384,1121529913717588168),(1385,134156727894231),(1386,29319845722928921377816598),(1387,133604756594787),(1388,16174940336),(1389,120960373448843),(1390,61146942257473754413815136910865662018),(1391,36574286156395326617550880),(1392,1508759207657734176),(1393,3579082725450802528270),(1394,29319845686892974311727121),(1395,3579064711052024610830),(1396,8818566106408933826770),(1397,599230082293228958457462407307),(1398,98417969029258),(1399,34155733486820580227538966),(1400,11437373169657520209951),(1401,74962293209726508034818248),(1402,4464634531777360429081),(1403,999886538719502471),(1404,6715317470896962609180),(1405,4464580488581832179744),(1406,1288047087694594065),(1407,96718234826095207838384153),(1408,101167352135815),(1409,16174940265),(1410,238048629948448),(1411,130857051963501),(1412,999917878962077719),(1413,1071983718196101225),(1414,10551785325185745502233),(1415,8781442908838840983698),(1416,7896026205551489368087),(1417,188570606698528),(1418,8191075032088662122631),(1419,999920077112828063),(1420,16175087821),(1421,133603213631627),(1422,1121530462130856089),(1423,8966117537701804040339),(1424,122060556288027),(1425,122060555247643),(1426,1094477525197996179),(1427,826968127563246703680042491922),(1428,1612345848116297815),(1429,1117025764669882573),(1430,999917328870269063),(1431,3579082729848245190685),(1432,62476170255734852596722090179832643650),(1433,1504383700329660486),(1434,1661881594719895584),(1435,1441218407722131481),(1436,12987052816778589241376),(1437,8892402627248079315142),(1438,1085498367919333575),(1439,1085498367919333552),(1440,8412683683694915084441),(1441,8929061902373466046630),(1442,34155991763778151360233489),(1443,133606502359242),(1444,100067639132214),(1445,133605831139541),(1446,133605830860978),(1447,133605830877365),(1448,183624683593798),(1449,1012735900393173226457181380626),(1450,103375628089503363965288518),(1451,67101286662874168734933134),(1452,8153897778126350909472),(1453,56831271426894235268499945912483201058),(1454,3579082729848245256224),(1455,8191178615430451511443),(1456,136903694680245),(1457,194068164837408),(1458,102266259726474),(1459,1094492920508293259),(1460,8966117537701804040345),(1461,9187577556774378307793),(1462,75264524673631866286899405),(1463,8191178615430451503246),(1464,1892574),(1465,122060556165259),(1466,133055268962363),(1467,1612413468148555814),(1468,116009685147786),(1469,8191322730068435910791),(1470,819690869933482013),(1471,1116992773347090489),(1472,102816284008602),(1473,1094505566838538410),(1474,8781519470032237764750),(1475,819740897712545809),(1476,102816283836555),(1477,544988887400325145),(1478,1445681871819456526),(1479,123615100291544634567647238),(1480,117269494144196338226946082),(1481,8781672607813335302286),(1482,122105197422654854925770786),(1483,999914579554689183),(1484,102816485294234),(1485,15532703509397612847192),(1486,133605831155925),(1487,133606166700245),(1488,132502896615566),(1489,1117025214175502509),(1490,8412692690893095698486),(1491,122060556288147),(1492,8892402596457726746766),(1493,3579064711052293046286),(1494,73450582312183234219262006),(1495,869295894964723857),(1496,1085498367919390893),(1497,869296444452053046),(1498,1616854395612930118),(1499,5829873742162616893457),(1500,1026942774925656218),(1501,455617245211560238652647006222),(1502,1950150451093954574),(1503,8191327264457341853834),(1504,8523422700980447428758),(1505,16175136944),(1506,114912589840528),(1507,1094500068206264470),(1508,6899906535768877908119),(1509,98416425255046),(1510,8966135548799832473746),(1511,8486502191235264069766),(1512,8486502191231237513350),(1513,133605831139506),(1514,8966135551548611543186),(1515,12322888965331752443921),(1516,1040432681274695830),(1517,8781438389294415822982),(1518,1441187618107924497),(1519,14831845404),(1520,968376734960574611),(1521,999887088877944971),(1522,8523422700980582056135),(1523,599232499111764944048062873734),(1524,6862837375892594237487),(1525,6288294749438710112992674367979542),(1526,15369437304),(1527,11031603344631304355874),(1528,1121529913180627097),(1529,1445681871819456550),(1530,1049460773398061206),(1531,1445686270402904102),(1532,599232499111764944048062873743),(1533,1071983720074961031),(1534,13557293213),(1535,824246153117778006),(1536,67102135213099909569921110),(1537,828762947891486858),(1538,1035927976296177703),(1539,8966144562597365088410),(1540,9187564047074940698790),(1541,999886538786652175),(1542,1657386792259026961),(1543,4169401058205691543566),(1544,12617969311018801094687),(1545,105563720646689),(1546,8855274911783164182555),(1547,132506319282349),(1548,26296202859679909463449614),(1549,1504264404458881038),(1550,100954161410866409458188302),(1551,34155991790804699544371238),(1552,864777994169081871),(1553,1292559484488859662),(1554,8929021365024385925136),(1555,1089970077414080626),(1556,8412584591307564245127),(1557,102266662387770),(1558,8191142586633432514695),(1559,8191142586633432539271),(1560,8781677098768646135980),(1561,98967590518814),(1562,105565197271104),(1563,824256600088977543),(1564,7084337941660231131200),(1565,71939314343690258917744775),(1566,7084391984856363483200),(1567,8781690634858845749382),(1568,1094505566838505638),(1569,1035945574924869696),(1570,1094505566905884838),(1571,8818512056613516525702),(1572,1094505566838243399),(1573,1589827849979445286),(1574,1508759207389298720),(1575,16376365229),(1576,1818799),(1577,1071952930192801934),(1578,130857051840685),(1579,15168037037),(1580,716157561896435770),(1581,6862891410292029530137),(1582,15503966383),(1583,36574175471427282584936465),(1584,227054520451086),(1585,837756402579759239),(1586,122056126210131),(1587,8191322730618527391891),(1588,73450730043779953600913542),(1589,788217355763310608),(1590,8191322738864864575623),(1591,7932924197847889428614),(1592,1585320401054203921),(1593,950362337122140307),(1594,7932924197847889485967),(1595,968383331963191431),(1596,549699483293319691374515273862),(1597,1094492917286953099),(1598,1071980969685639343),(1599,1071983720276967638),(1600,549710667370013839713662861458),(1601,8781690634856295686279),(1602,6457072074813548388382),(1603,8966189603542111928454),(1604,8781690611767021273263),(1605,7896039730095609552982),(1606,8892141388779454971934),(1607,132506319184045),(1608,122060555919499),(1609,3247018815225808371782),(1610,16175038645),(1611,1121528814205984944),(1612,132506990485680),(1613,133051510644766),(1614,136905573990581),(1615,7490215850328657715346),(1616,16711876789),(1617,1445708812605718545),(1618,133606166700233),(1619,9150449805020680085568),(1620,1508732266602610702),(1621,127004197142558),(1622,10551929440923711381518),(1623,136904567341208),(1624,1080963972637270070),(1625,130857723052075),(1626,7121262966551994310710),(1627,121508249124892),(1628,8892402627796090093712),(1629,702640713217220636),(1630,1612345848116207654),(1631,64684283546847403920375894),(1632,1949855),(1633,132507124932784),(1634,12987219445016529469470),(1635,8412557571359268765846),(1636,101167351849095),(1637,136905507012792),(1638,1121529913986039992),(1639,8191178615430451536019),(1640,7084252339176946802713),(1641,106114416099358),(1642,8191178615430451511449),(1643,55012581810496695578968118),(1644,8781713152855103619244),(1645,136904768422069),(1646,79172421288017),(1647,9150675058121249792105),(1648,589328374113175135752700379270),(1649,136351522848888),(1650,9039904513996642492566),(1651,6715326496793754263686),(1652,1085464278965002406),(1653,968375087236792473),(1654,15235186860),(1655,1026923531660058796),(1656,8412526040113690525830),(1657,1089950282312196177),(1658,999920077112828061),(1659,1932092074401251350),(1660,8892402596457995296913),(1661,1085463728873414798),(1662,8781492448434473541767),(1663,68915893003520062491336849),(1664,1094477526137757831),(1665,8412557571909225906326),(1666,68915671629080378624761991),(1667,8781474434036232470663),(1668,124258371362986),(1669,968375087236792467),(1670,1040432681274720431),(1671,968375087236694151),(1672,8781492448984833540251),(1673,11437499272096421175318),(1674,15235227820),(1675,133605092581515),(1676,8523413698176957669511),(1677,125356406571179),(1678,68915524028100143802925194),(1679,102266662387827),(1680,16711688376),(1681,16175087786),(1682,963870386016215063),(1683,12081004640),(1684,684626314707345437),(1685,7896044219949998620695),(1686,79167052046361),(1687,68915413320599808318160912),(1688,126455918198886),(1689,133052987965554),(1690,9150620988537844391975),(1691,133606300901577),(1692,133605092892873),(1693,1504242962169978911),(1694,12322888959833321889823),(1695,11437373169657520111647),(1696,8215084017477969459191774877818894),(1697,8191075032088930541703),(1698,1441214007527989280),(1699,1441187618577702937),(1700,11437247068317056942099),(1701,1771099121151472033814),(1702,15975272211790069809183),(1703,4169401060404110950429),(1704,122601989398551),(1705,8855301942176215605295),(1706,1099011913835569335),(1707,279794095952431733781381193750),(1708,1116998273120706712),(1709,132505111371921),(1710,4103816254209124942977068627367949285114527776),(1711,9187442420744721891414),(1712,1071953480082636939),(1713,1121530463808970936),(1714,7895909072372517560347),(1715,14206428078128464511811598),(1716,132507124736170),(1717,1071986467243679917),(1718,1657386792259166225),(1719,5903674262249740066958),(1720,1396207697397170198),(1721,117660696887324),(1722,1071953480082833423),(1723,16175055023),(1724,1121526614645743769),(1725,1010195645752699359689353789506),(1726,126456052375695),(1727,1121531011752362070),(1728,136905372786864),(1729,133055269781590),(1730,130855441146029),(1731,9187564045975227744456),(1732,463045192032744552131226501151),(1733,819734303528853558),(1734,188022327369750),(1735,2398288416358994722833),(1736,13208332681419566800943),(1737,1121529912039489715),(1738,122606015725596),(1739,9187577552374452387993),(1740,102816082411559),(1741,436896997509955606),(1742,11142585547498675355659),(1743,10552181672741024563231),(1744,131951059804241),(1745,8781438404139701903502),(1746,819741997224288271),(1747,6715326495140123959319),(1748,1288055334098952214),(1749,10551929449170115747865),(1750,136903694655641),(1751,1532000),(1752,8892357563211104788625),(1753,1950094375933706257),(1754,136355347628144),(1755,68915671624574030218207382),(1756,15369650290),(1757,120960373596314),(1758,4169450602748791087136),(1759,130857722790027),(1760,1062974871351754924),(1761,12886433856),(1762,105565667098688),(1763,4169401058205087686688),(1764,39881363301546115149556201823932899360),(1765,292759817121169425),(1766,16174678097),(1767,5030631860328800742926273638424608),(1768,4868169530502400185455946020282400),(1769,16644530296),(1770,12550848566),(1771,6789226075723257692294),(1772,68915560944110687875334290),(1773,616561544262954885579357233239),(1774,8228090131172130250898),(1775,1004405533523206294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568235,get4 s2568235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30d44b884af16b1 0xdcc6d78cc719c6 0x225c18e8139067a 0x4e60d481f71bb6) (w 0x7de22087111565 0x2442388c2951841 0xd9244bc4411296 0x2e524dfc74f1a36)) (q (w 0xdcc3524b598daa 0x141c6f0c36f1bb7 0x35ee2148d7a9bc7 0x379627b84f50dad) (w 0x37942898d7b0a21 0x6542ec80ff01be 0x1b1c4608949032e 0x1efc045838b0d7e))) (q (q (w 0x20e4444898d0fba 0x21fc3ff887d10be 0x378a41cc00510de 0x13cc28941398272) (w 0x35ee28481e2931b 0x2ef638a8bbd0631 0x544010864d1bc9 0x65413b85d9018a)) (q (w 0x1b1c46088e31292 0x22c1c6893d0d7e 0x36de6778db69bc7 0x2b626f3c1031b1d) (w 0xa4c4f74de99b0a 0x24c441987791422 0x12c3c34deb8312 0x1bb46c7878b09fa)))) (q (q (q (w 0x19f43178a330d3a 0x18f40818a110cf6 0x210a6f6c1891262 0x2b2c39e85991b7a) (w 0x37b431788450c02 0x37b441d4def8a02 0x78c6f7cdeb1bde 0x37c601281a90312)) (q (w 0x1f9a6f9c5090fad 0x2b2c45c85991b7a 0x140431787e90706 0x37cc0d4850903c6) (w 0x37d609c80051be2 0x37d46fbc5090fbd 0x37c609c80051be2 0x279a464c8c90a75))) (q (q (w 0x2542654c20f1952 0x379428885130952 0xa2c147831f0c9e 0x1afc384893d0716) (w 0x40c5088d9b1182 0x212c42887b90116 0x37d641987d70fea 0x19ec519863d09f9)) (q (w 0x284433e86ed0d3a 0x10e42664df98116 0x229c21ccad91336 0x36044554dfb914a) (w 0x37e46c0cdfb0096 0xa2414a831d13aa 0x230435f893d0716 0x40c0458a110c5e))))) (q (q (q (q (w 0x1f9c22988b89bf3 0x37ee31e8289052a 0x1c43f285191b21 0x1afc3f488bd0096) (w 0x37e46fd838d0c5e 0x2b6421389e69bf3 0x210c41f862f1b02 0xe2c1448295063a)) (q (w 0x230437686bf071a 0x36060a981950cfa 0x37e43ea87b70116 0x77400281a91bea) (w 0x37e44274dfd83ae 0x140d48dfd1076 0x4e40128df103ae 0x363c411878c9be3))) (q (q (w 0x40c50888c10d7e 0x372a6fec1891262 0x1ddc4c9852306b6 0x6a46f58dfd1076) (w 0x328c5044dcb804a 0x1fac3b787df095e 0x1f52504c1a90a12 0x372c5048ca38a12)) (q (w 0x37c409c8025000a 0x12bc1938b5c9413 0x3044065851a9b97 0xa3c46d89730c3e) (w 0x272460c867b0516 0x22c25783271422 0x22ba065c10310b6 0x146e4568db50466)))) (q (q (q (w 0xe2c18e832717da 0x24f435f8289052a 0x22c508862f1182 0x3046081863d0196) (w 0x22c60c80a11259 0x40c608867f109e 0xa2c3278de4925b 0xe342888333065e)) (q (w 0x230435f87090716 0x22c0a989b5032a 0x20cc42389930f6e 0x20f43f888371076) (w 0x1442496c025125a 0x17e46e889490596 0xc9c1c589690d8e 0x1fac3ef87d5095e))) (q (q (w 0x28240ee81d7125a 0x9400281a91be2 0x13f443342cb8272 0x1a743768a098096) (w 0x19ec33e886b1466 0x20d431e8a110c5e 0x306628487d89823 0x30460d4807d1822)) (q (w 0x1a042848a110fb1 0x10c403e85150e2a 0x6a4608886d095e 0x1dec4248835000a) (w 0x4e41658861004a 0x18bc504886a9823 0x19ec519863d1842 0x2aa433e86ed0d3a)))))) (q (q (q (q (q (w 0x28263ec883502a6 0x10bc1eb80f910d1 0x13d436a872d0766 0x144420083cb09e6) (w 0x21b42578ab5155e 0x40c42e88631412 0x2304384867b11b6 0x20d43dd81531552)) (q (w 0x30440ee81d70fb2 0x6a416588611092 0xb2e09c8025000a 0x129c09d8bbd11d5) (w 0x36b41c18c2a9413 0xd140c481e31412 0xb2c03e84310526 0x1f5c09c80050ef2))) (q (q (w 0x2542504c1390a12 0x19543778423101a 0x9dc6a5869f0912 0x254625484ad0116) (w 0xa2414a85ad10ad 0x2d0c1048c2b12a2 0x18ac4cd8dad0c1a 0x2754002863d094e)) (q (w 0x214442587f5068a 0x14442168de492a3 0x19544a4880d11d6 0x3046363838c977b) (w 0x2d0c42a82091979 0x266c6d6855b0ada 0x21526e8c3450c5a 0x358c2ad85f116ee)))) (q (q (q (w 0x27543008ccb0f6a 0x283c2b6851e8f6b 0x9e411b87b51786 0x4ec26783190412) (w 0xa2414a88571ba2 0x2ef434f87271822 0xd140d4863d12a2 0x1ee4428884b0fea)) (q (w 0x75c3eb808b03ba 0x4e40128a09000a 0xe0c3a747b58596 0x18b46d6856d0eaa) (w 0x2eea504c34513aa 0x1d3a5bbc1891262 0x32e43118c4f0702 0x282409d84cf062e))) (q (q (w 0x14045bb82891456 0x27540d4863d03c6 0xb2c0028189068a 0xd140458bba9413) (w 0x167c2678ad096ef 0x313c3a74cb99336 0xc5c28882cd09e6 0x2304253813b0e12)) (q (w 0x22ac0ca899b0c02 0xd144ea81a9182a 0x2db46cb413b8312 0x23ac288842709e6) (w 0x18f44cd8601094e 0x2db61a289d50352 0x325c21389e7114d 0x1c245b6859f15b2))))) (q (q (q (q (w 0x2db633e88c10dda 0x6540a98cb90f95 0x22c317813b16da 0x7745bb8289052a) (w 0x9400281a91412 0xb2c1a289d50272 0x156c5a2413b8f6a 0x28264cd8ccb094e)) (q (w 0x1804504873d0fcd 0x1dbc6fd87e90a02 0x18bc28481a903c6 0xb2c3da813b068a) (w 0xabc22947b5800a 0x75c52087e71172 0x6a431e813b0f6a 0x4ee1658345000a))) (q (q (w 0x6a43c082931775 0x18bc21c88928f6b 0x2eec14482951122 0x140d4808b0f6a) (w 0x213c165834513aa 0x4ec6fb81390276 0x1afc1ad80ae8277 0x3502057c38d13e2)) (q (w 0x36cc38a44398d02 0x6a43bc843111d6 0x144421c87148f6b 0xcbc5ca864f1bca) (w 0xe34145828f0716 0x7743dc8bbd0d8e 0x12bc04589b50f6a 0x216c3fa884b10a2)))) (q (q (q (w 0x2ba21cc0250352 0x62449887b58352 0x156c2138ade9173 0x1cf45e18ad90bf2) (w 0x28ac3c684af0a02 0x78c45c82890526 0x10e40c480250352 0x78e09c80050276)) (q (w 0x8ca057c08b015d 0x8b44ab42338b3e 0x22bc6da8593167e 0xb941ae862f046e) (w 0x1ae435f838b0672 0x54c0ca86791182 0x18f445187cd115a 0x22e656c87c88673))) (q (q (w 0x1bcc36a839516a9 0x186a379cb91172a 0xd72504c5290a4a 0x1bcc0f481eb02a6) (w 0x26d445c84f51412 0x23ac19784270802 0x1afc384838b0a22 0x230435c88db12e6)) (q (w 0xa5414486790cf6 0xcbc5b141eb895e 0x1a5c2138b9111d6 0x1ef43e187b11172) (w 0x65c0ca810102a6 0xce4257862f03d6 0xa54145828f0116 0x78c0ee80af0512))))))) (q (q (q (q (q (q (w 0x140d481310872 0xb2c17e8139004a 0x22c3da41e38276 0x18bc119889283d7) (w 0xa5414988910f02 0x223442781eb0512 0x4e4002863d03c6 0x12bc218895e83c7)) (q (w 0x6a40e987eb0ede 0x9409d81e31af6 0x290c59841eb8272 0x371c2ec85150fce) (w 0x13dc27a88db1292 0x295c31786c30d8e 0x1f6c3f084af071a 0x7740eb87af0fd6))) (q (q (w 0x78c6f981a903d6 0x4e400280250276 0x7ae284876e8277 0x1fa219cc22d0755) (w 0x1f8c3f3862f0cce 0xa5414981eb03ae 0x146f9813b0512 0x78c6fb81e30272)) (q (w 0x78e5f8899a8277 0xb2c1a2862f10d6 0x4e409d884910ca 0x824624886683d7) (w 0x26c413c8bd70846 0x1c54384886b130e 0x148c28a835b0c5e 0xb2e257863d0862)))) (q (q (q (w 0x2cc421ccb0310d1 0x13dc27a8427085e 0x236c38485110a2a 0x654317867b1182) (w 0x1dec0ee87bb02a6 0x12bc61089b50596 0x6a40c481eb10da 0x21744318025000a)) (q (w 0x4e409d884910c2 0xc6209cc13b1832 0x9dc1c78209063a 0x230434e86bf0277) (w 0x141c09c41dd8cfa 0x7ae2b6862c8273 0x3702165c5a719d9 0x199e2cf8ad9055e))) (q (q (w 0x10642d48415016d 0x133c2668ad10b5e 0x11fc06640b79336 0x3a066c14b0286) (w 0xdcc6db441586de 0x379c3c64419822a 0x5622d7c1bd108e 0x1afc460819500ae)) (q (w 0x24f41c6810101f6 0x34ba34bc1bd13e2 0x6523d8c00b0022 0x1ed60de814d0ad2) (w 0xdcc3e1cced0b2d 0x13941b1863d06de 0xdbc1b989be9173 0x22e64ea88b912bf))))) (q (q (q (q (w 0x28444dfc83f12bd 0x6f41c586bf1182 0x22c45c831d0f6a 0x1d3a3dacde1000a) (w 0x208c2d748b985e2 0x16be46086bf037a 0x14045814d032a 0x264c2914a41837a)) (q (w 0x29060a68a410eee 0x6246e7866d1ba5 0x27b2336c1bd000a 0x37246f184271022) (w 0x264c423851111d6 0x20f43f888370f6e 0x23043848a410cda 0x6f431e814d032a))) (q (q (w 0x1ed41ba80050116 0x6f42d78a109023 0x25122d7c0050116 0x264c42382931bc6) (w 0x1fc441b87b70eee 0x6f400285af107a 0x16bc33689be8b5f 0x20e43da83751022)) (q (w 0xdd40de81890f6a 0xc6401580cc8b5f 0x1c4a066c1151602 0x195460882951276) (w 0x5e4272819503ea 0x275c0de863d029a 0xd144ea80cd12be 0xdd4002808b0272)))) (q (q (q (w 0x5dc6ee466d8b5e 0x65446086bf09be 0x1404581bd029a 0x377c07483be8f6b) (w 0x3346c482c906e6 0xefe00281bd0312 0x12bc408cbbd0d8d 0x148440388730f8a)) (q (w 0xdcc4af8ce30716 0x1ed41df831d067a 0x22c0de81390cda 0xefe2d78375000a) (w 0x14866c482c91bb5 0x5e40bb8419128d 0x6f429044199102 0xdcc64544198832))) (q (q (w 0x142d783bf0832 0x52c005812e877f 0x18ac30683ab008a 0x18bc3fb412f899a) (w 0x18bc38344198e0e 0x16be0de8dee8a43 0xe0c615862f184d 0x59427182dd1272)) (q (w 0x33b44d4466d8702 0x1ed422f8dba8f6b 0xe0416e812f074e 0x624280838312e2) (w 0xe0c4b883810022 0xb04383412f8a02 0x2c0818a7b1352 0x33b4008874f001e)))))) (q (q (q (q (q (w 0x4bc18e8c2b1692 0x16bc1c0866d0706 0x4e4045850112e2 0xefc01281bd000a) (w 0x25ac3a78754825f 0x50a2d7c34513aa 0xc440a540e381c6 0xeac4b583eb0eaa)) (q (w 0x1334316862b0c1a 0x1e5a0a1c34513aa 0x13346d6862b0b5e 0x37622d7c34513aa) (w 0xd144ea866d8e9e 0x7cc6eb47978022 0xd144ea87968f6b 0x4be09783830702))) (q (q (w 0x363c29184891379 0x1edc3bb8d8b02a6 0x1eda3cbc1bd1bda 0x37d43cb8df91b02) (w 0x6f400281890116 0x1e5e09783bf004a 0x325c56882271685 0x18f410085ab167e)) (q (w 0xbec1c2483993aa 0x16bc27f85a90c76 0x28ac2d4c3451072 0x6f40028b770512) (w 0xa542d488568b5f 0x25445de8c110512 0x212c42887b90116 0x142d781bd0fea)))) (q (q (q (w 0x313c17183848b5f 0x10b427984f50de6 0x1c2447585110852 0x19ec46084a712e6) (w 0x203c0ca86011336 0x30543e488ab1132 0x16a414a81bd0312 0x2ddc144808b0c5e)) (q (w 0x1e5c1a280cd0b5e 0x6f40028139025e 0x20ca066c3bf004a 0x286a065c1bd0196) (w 0x22c49e412f8826 0x146a209c103037a 0x4bc1c5451b8c7a 0xa54317851b064e))) (q (q (w 0x37f408184130512 0x32545a4412f837a 0x371c42183830827 0x25c40978993037a) (w 0x9400280cb0a02 0x37f41498776825f 0x4bc49680cb015e 0x32e01281bd000a)) (q (w 0x12bc34b88110719 0x212c42881bd0116 0x3674325412f8fea 0x3a408080fb0632) (w 0x261c3408195032e 0x156c237861a8b53 0x109c21485d30daa 0x1c543ad851111d6))))) (q (q (q (q (w 0xc741978b950b52 0x22c4da84af0c7a 0x23aa2d7c289037a 0x236c4a48621150e) (w 0x16bc1c586c30d8e 0x4bc144829510ae 0x212c428885b095e 0x4be0de863d0fea)) (q (w 0x16be00281bd015d 0xa24451862f0a35 0x14149878d052a 0x146e002812f0b5e) (w 0x1a5e214846f0a19 0x11bc24683b307ad 0x10a46f284f908ca 0x1c543ad88eb0a22))) (q (q (w 0x1b9c2d4872b0e02 0xcbc5ca865d0c9e 0xa2c14a84af063a 0x6f404589b5051e) (w 0x23ac34b85108517 0x25a43638949177a 0x26d4257828b0716 0x204a145c1bd0116)) (q (w 0x201c3b8880f0466 0x373455042338c7a 0xa3e1ca839710ee 0x149444c8dcd15bd) (w 0x8cc147828b0a52 0xa2414a82930c5e 0x4bc28d84af0b5e 0xefc01280cd0196)))) (q (q (q (w 0x1282065c1bd000a 0x52c2f6802b0a92 0x24dc675862b0632 0x33608c84cb068a) (w 0x652097c63d136d 0x7760ee89f106b6 0x1d52065c5070195 0x19fa119c2c9067a)) (q (w 0x13f41c5888f0c06 0x1a7437686bf1122 0x1e0414482951466 0x24f433d867d1182) (w 0x20ec0818a111b1e 0xa2e045888d0c7a 0xc22147c0cb1b5d 0xa2c44943bf8d5a))) (q (q (w 0xd5c321428b8c5e 0x11be1c486990d7e 0x19fc4cd8d791595 0xce2250c88d063a) (w 0xce6097859f167e 0x11bc14482951122 0x245c3e085010942 0x20ec081828b035e)) (q (w 0x224c44681890c7a 0x24f2145c08b0c5e 0x7760ee846f81d2 0xa4c44883390f01) (w 0x223431e8289052a 0x128404581dc8943 0x349a0eec62f1126 0x1f04250c3830702)))))))) (q (q (q (q (q (q (q (w 0x213c14581dd035e 0x32c002887d051e 0x110442140cb8a0e 0x7240e8876c83bb) (w 0xa3e5eb88a88517 0x18aa28dc10b0de9 0x2d6a294c34b0c0a 0x32f22a4c9b112f2)) (q (w 0x12bc31045a9841e 0xecc29e45af864e 0x43c048819c8bdb 0x32a2321c7130c07) (w 0x193e3b789310862 0x1a5e1c6894b0881 0x30ca34ccaf90f99 0x32c1b9836f0a12))) (q (q (w 0x2c00887168d5b 0x1ab46f946e7801e 0xe0461546ad8196 0x57454f46f38706) (w 0x2c00887128e57 0x11942464797801e 0x171c39b89790a92 0x12bc217855d0d9a)) (q (w 0x1dc05b46cd8766 0x261c1c48277063a 0x193c6c887290d92 0x1c43f28519041e) (w 0x1f5431787e904c2 0x1ab41aa80250fc6 0x4e406580051bf6 0x18bc0f187e8816f)))) (q (q (q (w 0x1ab43f180b7068a 0xe0461940b78196 0x994229464f8706 0x2cbc2798c95070a) (w 0x1b343f3864f0f5e 0x1f6c3e783550c7a 0x1fa413087e5095e 0x1f9c19c876e8c9f)) (q (w 0x193c14482950526 0x2dc3f5862f0fd2 0x32c002863d0fc6 0x2de3568355004a) (w 0x1a631e80690b21 0xce62f88a770be5 0x2de2838509016d 0x2de05b80cb1bed))) (q (q (w 0x15b42cf8b6b1265 0x193e025886a8197 0x13f2356ccf70d61 0x13f63ec863d1842) (w 0x21a2403c63d18a9 0x165c50783ef1836 0x201c61a48118c7a 0x36b431788491073)) (q (w 0x219403884cd10d6 0x1bb447f84fc90e7 0x13f638086fd130e 0x21ce31e8a7d10e5) (w 0x266c394831d1a99 0x21cc28c851f1b22 0x124425384af10da 0x83c4308c4309fa))))) (q (q (q (q (w 0x1f64081848510ce 0x141c42f44fd906a 0x207c28484fd10e7 0xabc3bd44fd816e) (w 0x18f421384310ba2 0x82449080b8922f 0x88c2ac8bfb0056 0x109c218877b0c7a)) (q (w 0x207c2128421075a 0x21241b788388057 0x2dc27e864f0c5e 0x18bc6e188488c9f) (w 0x13f4327851d10d6 0x167c434464f816e 0x10bc21c861a9073 0x123c28a85db084e))) (q (q (w 0x230446d89730e12 0x12bc0d88a110cf6 0xdd442f87bb0206 0x21b431788490a0e) (w 0x14742cf80688873 0xefc10485529243 0x18f40cc835b06b2 0x217c081881f1842)) (q (w 0x1432496c7d90a0e 0xebc0d8846507fa 0x124401585150a1e 0x1a743768709091e) (w 0x19ec33e88c112e6 0x2484434842f125a 0x147442e886306aa 0x141c42f84af0206)))) (q (q (q (w 0x207c610843910d6 0x218443688350fb2 0xac20d8514875f 0x1a7437687090922) (w 0x19ec33e88c112e6 0xdd43dd81b1101a 0x12bc1d788490c62 0x1474283885f0206)) (q (w 0x21743fc843910d6 0x30843ec883510c2 0x4e4327886d103e 0xae27e80b70a12) (w 0x27921d7c5091841 0x20e42c7441b888e 0x21241198dc48873 0x2dc015886b0c5e))) (q (q (w 0x111e2f586288467 0x2dc1a2886503c5 0xfdc21c41e38056 0x42c4c587fb085e) (w 0x10e631e80e9022a 0x1bb413c82371021 0xf940a544fd8d3a 0x21a42ad841d1266)) (q (w 0x181c476861b0756 0x123422285f10bf2 0x82427e87570dfa 0x18f453e84390632) (w 0x219c1d9848510ca 0x141443443e5895e 0x1bf4213842f11fe 0xecc24284911316)))))) (q (q (q (q (q (w 0x2b64434443990ce 0x279c1448427085e 0x1c9c4c386ef04ee 0xc64104853d0e52) (w 0xf9428c843901d2 0xf9625788670766 0x279c558891710d1 0x10e61d986ed11fe)) (q (w 0x97c31d84d90b25 0x10e43ab861f0bf2 0xd542d380690a32 0x10e625788670c7a) (w 0x277427ec4e506c9 0x10e442482d70486 0xf9418e833d186a 0x21b443081390c7a))) (q (q (w 0xac11981e3075e 0x2dc43980b7103e 0x8ce0d887ba83c7 0x340c4eb838301c9) (w 0x4640668dad028e 0x3361a284c30996 0x18f453e8143187d 0x30d20a3c3450e3a)) (q (w 0x2f2c1fb89dd05da 0x1c7431e8319062a 0x277461a43af868a 0x50c2a183f514da) (w 0x33431e8147075e 0x78c09c80b710ca 0x16ac48b40cd8056 0x2b2209cc42f10d2)))) (q (q (q (w 0x18e433d8adb12e6 0x3a40d88a9b032e 0x340c3dd83f7049a 0x275c1b983750ff6) (w 0x219438e862f1092 0x12bc43581e30056 0x2184066886d10be 0x207c2848c210fb2)) (q (w 0x18bc42440cd816e 0xcf461a83730287 0x2dc435802b019a 0x169c03440cd8a0e) (w 0x14745418c35100e 0x78c066802b016e 0x2de0b387fa8057 0x1ee2066c25d1a35))) (q (q (w 0x279c3f241478362 0x9760a9819483c7 0x33b21d7c55d0b51 0x1db21f2c37d06f2) (w 0x338a21cc1b10376 0x1f72261c37d06f2 0x1a044d8819503c6 0x2d320f1c7150e12)) (q (w 0x4433644cb85da 0x179e0ef85e68a0b 0x10e621c8bb70edd 0x215a30dc08b0fad) (w 0xf94034464f97d2 0xce4290466d8b3e 0x18d40058011001e 0xf9461580690a5e))))) (q (q (q (q (w 0x9861308c9a8673 0xce2290c1b1151d 0xdac015837906fa 0x6b43e043398056) (w 0x1a42978504835b 0x1a61be837907ca 0xc54580810b03dd 0x54c3b64757862e)) (q (w 0x204660a82970ef2 0xac19c834100d1 0x245e6b2884c9073 0x2afc2c8835f0ea9) (w 0xe94296852f152a 0xd9c1b4850519da 0xce41a088390c7a 0x2f5c452402b8056))) (q (q (w 0xdf41bc85048673 0x1ea40e7886886bf 0x6f40db879c86d3 0x6f40e787909073) (w 0x24b61c08c349243 0x24de0db81b10f1d 0x24dc3c881c30f5d 0x1e5e44d8796928b)) (q (w 0x25466d5842f1511 0x22c21781531515 0x25ae3c787a90f36 0x1a6137836b00d1) (w 0x262e42b862f1155 0x231c4dac3b31149 0x14524dbc08b12a2 0x26f6045842f03c6)))) (q (q (q (w 0x1e944a8866d0f2d 0x1f4c1b5837d0476 0xcec1a1826f0056 0x30ca034c50700d2) (w 0x1f5a336c33b06fa 0x9c429d49519936 0x1f8c336835e84e3 0x9bc015894500d2)) (q (w 0xd7e260885a80d3 0x1a2336c55d1689 0x36ac439406986fe 0x27b638a8681137f) (w 0x10bc2798c9510d1 0x21ca507c5150a22 0x4e44f685150962 0x9bc01588390f3a))) (q (q (w 0x23043848a0e8273 0xac3ce8839137e 0x21ce03487d904de 0x21b44dfc33f16c1) (w 0x1e7443984a70982 0x30d4137802b00d2 0x1a603487d90272 0x1db209cc7850f61)) (q (w 0x1e16694878f039a 0x1ec63d281c30dcd 0x219a034c50900d1 0xd7c3cd48738aba) (w 0xaac158879686bf 0x27b61ad82788557 0x1444289842f11a5 0x6ec0e68790941f))))))) (q (q (q (q (q (q (w 0x1dbc0db876a9483 0x70c3e44a419482 0x70c3e24a6d8f52 0x22223d8c7b10f4a) (w 0x1d3a147c78d051e 0x36844784a8797da 0x1d3c4d44a9f9262 0x313c1bc83e5157f)) (q (w 0xf945ce4ac98c02 0x332c4cd83e709a6 0xe1c0348b7095b7 0x2c061d988c695f3) (w 0x6dc57c8acf136d 0x2c0e1c380690962 0x26de25881b7136d 0x2d562d8859f19b1))) (q (q (w 0x2db63fe837d0a3e 0x29ca5bbc08b1601 0xdc5e74b918b12 0x283a5dbc319094a) (w 0x534279819311de 0x15342fb4bbb89d2 0x14fc22342d185a2 0xbbc2a288b0888f)) (q (w 0xc4424b855485df 0x111c56982ef0c46 0x13c2168c45705a2 0x10c43c542ef9776) (w 0x125e0458c0e888f 0x14fe4a182211349 0x1d744a1803717cd 0x129c24f84a30a8b)))) (q (q (q (w 0x188e21788f08aab 0x2eee44288f18116 0x2ef6384843118c1 0x2f9e3a7800b12fd) (w 0x2b3a5f4c457176d 0x33c25f8c38700d2 0xb8260cc00f0016 0xb4418c4c2786f2)) (q (w 0xb46665854715b6 0xbbc27580671795 0x152c5a584d48a8f 0x152e24f84a507b6) (w 0x2b2422b85470ea9 0x13cc4b8812701d2 0x230438485110a8f 0x1a41378bbb1b52))) (q (q (w 0xbba5a5c0e9070e 0x2eec22b8bd30b0e 0xc3407481b70262 0x6dc0988b4b0686) (w 0x1a431f8bf11606 0x245a5a5caf9070e 0x10bc28a81e306fe 0x1a45f488850116)) (q (w 0x29a442b4bbb870e 0x2c0c0db8bba9893 0x2eee5a58af917e2 0x127c25283db09a9) (w 0x221412a888889ab 0xe0c6314c619106 0x27345e78bc717ce 0xe1c0348be788ae))))) (q (q (q (q (w 0x318419d8b4b04de 0x2be45dd831d0686 0x2d2e0db8b0317e2 0x1f4c2a3c54715dd) (w 0x1a4137899b11a6 0x2eee07484a7070e 0x130e5dd83430985 0x129c4cd8be90fa5)) (q (w 0xd0c5f387d29777 0x1a41378bbb0676 0x130457c84c3070e 0x2fc40db81311696) (w 0x47c61387548987 0x1d746134b4b84de 0x1a45a58317176e 0x34ca5a5c26f070e))) (q (q (w 0x309e1be8be79a3e 0x31866c18b4b0676 0x89c3aa800905c1 0x18bc4574b439686) (w 0x130c5818c609917 0x339430944c395f2 0xdac26146139432 0x28662798b728987)) (q (w 0x1d563aa82cd1865 0x2512581c3431a41 0xdec4a24c6186fe 0x9bc1be8754992f) (w 0x1f9a3aac4c315f2 0x30cc64b8acf04aa 0x1a43aa831d0676 0x2c0c3f58131070e)))) (q (q (q (w 0x326c2618af90fca 0x1c22261c4c30fae 0x1d5621785150bc2 0x29d2261c36b0985) (w 0x15745054a758216 0x2c0e31787aa9417 0x24dc4cd84a712d5 0x2fc41bf84c30f22)) (q (w 0x2eec0748546992f 0x9bc5b8896b0fa6 0x1e4449b838700d2 0x130c5f887a906fe) (w 0x130c3cd8b03192e 0xcec1be87a48a8f 0x333219dc4c30a8e 0x4645f444c38682))) (q (q (w 0x15c44c88ac88a8f 0x130e1a08ccb0986 0xeb444484a71161 0x1c2421189e70a2a) (w 0x65433e88c10dda 0x2dc4454808b085e 0x54c3e681b1115a 0x2b3c261885b0f9a)) (q (w 0xcec1a0837f17da 0x313249bc38700d2 0x10bc155496b895e 0x1c241c9851506f2) (w 0x36a454f88c103be 0x78c4c389ec8557 0x1d3a4f6c5150e2a 0x10bc0ef889b14a6)))))) (q (q (q (q (q (w 0xb3410489ed1b42 0xaac07483170632 0x2fc419d83410116 0x276456e42ab95f2) (w 0x78c0ca84410cfa 0x21fc441842f0116 0x12bc48b888510de 0xdfc15584b7097a)) (q (w 0xaae57c8bf1126e 0x279a2a3c3410a8d 0x2154426842f12d6 0x151c15588570c36) (w 0x24dc19d838700d2 0x2d12155caf917e2 0xde43734547852e 0x6a40d88a530f8a))) (q (q (w 0xd041bf82ab122f 0xde454342ab8676 0x22c2bd493794a6 0x15ea4f6c8ab114e) (w 0x18bc42b88550c36 0x204413b457b93da 0x24dc0ef8931032a 0x3a418b83190412)) (q (w 0xd044c386811b52 0x1bc42bd8d829023 0xaac5f88af91022 0xd045a5837f0676) (w 0x204657c833b0556 0x2d2a49bcc8b10b5 0xaac57c833b0682 0x54c25789bc93db)))) (q (q (q (w 0x18bc45587cb110e 0x12bc626857a937b 0x26f442b884d085e 0x2db457c837f13da) (w 0xe1c03482ab1022 0xd041bf891704de 0xdf466942ab8676 0x9d2155c2ab0677)) (q (w 0x1f14373457b9252 0xaae1b582aa8dcf 0x20463d484b11109 0x300a48bc08d17c5) (w 0x2c52494c7b50442 0x27345e349bd8242 0x2e724e6c45702e6 0x115c06e84d515d2))) (q (q (w 0x24113873e93db 0x294e0b78b5e8e7f 0x49439f8bf90349 0x2a7e03e878c950f) (w 0x372023c027008d 0x9bc6a940dd8a0e 0x120629684809593 0x369a574c5b71705)) (q (w 0xdd43794af985fa 0x2c0e2da8cf88de7 0x35ba21dc5b30875 0x18f461d4b4583a6) (w 0x1a4e0ea86929697 0x2af248bc509122d 0x16ec6444abd8b6e 0x274666189d09707))))) (q (q (q (q (w 0x16725cec25f1a39 0x80c2d6459d8a4e 0x2a1e2858a868b5b 0x1b2598ca091661) (w 0x142c4a0406d837e 0x33f25ddc1d91283 0xabc2d64be38b72 0x278e2d289e28b5b)) (q (w 0x279a5f4c4310841 0x46c0f84bf18862 0x7cc1b24bf98242 0x1c5c0e187949807) (w 0x98e1318d1a9877 0x216c3bc82970cd9 0x229a336c85710aa 0x1e2c45588af1416))) (q (q (w 0x1454387862f13b2 0x2db45b8866d1b42 0xdac1c3806904de 0x29a5b6c1db0352) (w 0xe4c25387d30222 0xde41b58c26814f 0xecc13886cc984f 0x1dc43c3855d13ce)) (q (w 0x36843bf87890efa 0x2214505888284e3 0x8dc1f285948d9b 0x1f4210827507de) (w 0x261c14b882d0b32 0x145438489b10e2a 0xa3c13886cd0672 0x1c3c4d888bd13b2)))) (q (q (q (w 0x2b3c6d085150e12 0x6a42eb87d316e2 0xe1c03481d903b6 0x2b6a2cac2ab184e) (w 0xaac0ec85950686 0x1b4c3474595984e 0xed410c823907e6 0x108c13b827507fe)) (q (w 0x29a10cc07d0842 0x862053c7d30682 0x282c2a3882d0ace 0x9c43668339052e) (w 0x26c445e89d9051e 0x1c54384870f130e 0x8666d0866d0a2a 0xadc1a0837f0f09))) (q (q (w 0xdac2eb82fd0432 0x309c56780a716e2 0xe1c03482ab0b2a 0xc74506421984de) (w 0x236c48b87b50e0a 0x1ec211cc5150e1a 0x245c3da834106fe 0x1e5c39f842f0472)) (q (w 0x8644de837d19c6 0x9bc5b88acf014e 0xde41c380690556 0xb4466640a78b2a) (w 0x93c4ea84c30433 0x309c31f80a70686 0xaaa053c38700d2 0x2dc41b5855516da))))))))) (q (q (q (q (q (q (q (q (w 0xaac092838700d2 0x2f3a11cc26f014e 0x18fc11c845713da 0x4941c3806916e2) (w 0x8e615581d9014e 0x2400680d518f1 0xd0c18b836b05c2 0x9c60ed8379024a)) (q (w 0x93c13882190c7d 0x9bc0ec82390686 0xaac053838700d2 0x13541d480108433) (w 0x96406b837d0682 0xde41b58a870a7e 0x4940d081a500be 0x96466489a48473))) (q (q (w 0x4940d081a500be 0xa3e22b8b2c84e3 0x6840d2805f134a 0x152c39f42b7824a) (w 0x8e431f82b708b6 0xd0c1388341024a 0xaac053821904e2 0x29e1c3826f00d2)) (q (w 0x279a10cc62f109d 0x1f9211cc5c7120a 0xdac10c42718766 0xade31787788557) (w 0x18bc3cd42d18f16 0x2a3a19cc7ab05c3 0x1bb44f3434181e6 0x130e349895a8687)))) (q (q (q (w 0x1e420d9c1b30ed9 0x6ac0d944d59526 0x86444941b389aa 0x152e21989e68a7f) (w 0x20122aacd8d10dd 0x159e1bc80a7814e 0x213a2cac2d503e5 0x2e6a336c84d095e)) (q (w 0x6b43ef468f895e 0x16420d6c4390f02 0xd043f244398b72 0x220c42a87a70f8e) (w 0x25240cb8cc48d9b 0x1b4e3ad87590d02 0x2c2239fc1ab0f81 0x90414147b1875a))) (q (q (w 0x20161bc8804909b 0x1dba2b3c5670009 0x6cc26a87af037e 0x135662885668367) (w 0x1a9467184af1a4d 0x27b631788548acf 0x2242505c62f10ad 0x2a1e4568885095e)) (q (w 0x19b2549c62f10b5 0x14fc49b84af16ea 0x2c26336885a95b7 0x29625b6c2d51a15) (w 0xfdc1774b758376 0x2c3c63d42ef88ae 0x35825cdcd170506 0x47c4d14c79811e))))) (q (q (q (q (w 0x322e19a88149913 0x1c143fd87130f2a 0x1fec19a8794992f 0x20e449087d89937) (w 0x7360e6877a9973 0x1c46139871104f1 0x236c48888730c41 0x145438a870d0d92)) (q (w 0x30e40e88c6a90e7 0x21240e7879a997b 0x33161138a4e9987 0x25fa669c1d516bd) (w 0x2b0a672c2d5023e 0x33de0858cf1844e 0x33524ccc1d71331 0x6f43e487e702be))) (q (q (w 0x25454b4cf98392 0x33f63498712952f 0xd9220ac3730829 0x2baa685c24702f2) (w 0x4943fd88e507ee 0x2bba68ecc3d0236 0x3a43ec80051432 0x26dc42f4d218ff6)) (q (w 0x34743ec8d21023e 0x2a6a4dbc0050f3a 0x9345b983f70c72 0x34764db87fb198a) (w 0x3474672875510bd 0x15744db8cc510d6 0x1d563ce84c110ce 0x1d540e183750f75)))) (q (q (q (w 0x10543fd47558f3a 0x2da4dbc86519ee 0x1f640d887bb02c6 0x26dc3aa40b7987a) (w 0xcd43b5475589aa 0x26de2ae88150a8e 0x1e9c47d833510e5 0x23040cb48fb936e)) (q (w 0xa54217808b1236 0xcd468ec791136f 0x1f92690c0e9102a 0x295a690cd21136e) (w 0x1d5400282951432 0x13cc0698a1e9433 0x34a41a983129a53 0x1afc47182730412))) (q (q (w 0xdbc11b838d14ae 0x286464b82d506ca 0x143aa829509aa 0x5e40bb8c968627) (w 0xc4e00284d50626 0x13043e981251a39 0xdd40f24a1981d2 0x325e0d381a1011a)) (q (w 0x22c21189b11235 0xa5464b8791085e 0x1f4c25183ad0982 0x1e5450c8179094e) (w 0xc4c26087d319ca 0xc4e3aa800509aa 0x7240e783750f1d 0x27c2189c7550626)))))) (q (q (q (q (q (w 0x325e1b28a19846e 0x2524694c42f0a29 0x371c3aa4d2f8d8e 0x1afc6a24d41800a) (w 0x26dc3ee4d4d9182 0x26de07481190222 0x105429783f71535 0x144db8cc5049a)) (q (w 0x350425783130eaa 0x32fe08c8cbe936f 0xdbc44083731a35 0x269416a8ce506ca) (w 0x12bc18989b7197e 0x5dc4d249b79a82 0x12bc4db8179197e 0x1eba4dbc3131a82))) (q (q (w 0x6a41898cd506ea 0x1d544db81bd0392 0x5c40b387ae8627 0x146e088851a9a83) (w 0x354e0b6815f0e2d 0x354c3d781630de9 0x7240de83131a82 0x1052189c755136e)) (q (w 0x18ea3aac3131136 0x13cc2fc84ed0b0a 0x26de19a8b8b12d2 0x1ea25f9cbf30719) (w 0xd9454389b719ee 0x1d5438982d519ca 0x1d5618984d510d2 0x26de0bc81770e25)))) (q (q (q (w 0xda23aac3130eaa 0x21a43aa81a919f2 0x2a12189c4d50626 0x94074842f1886) (w 0x13cc5334755824a 0xcd43c78cf7965e 0x1f1a67cc295102a 0x23ec3498cf919ee)) (q (w 0x4943e98755052a 0x1d56189800509aa 0x1f642608c210c45 0x3472311c0e90f3a) (w 0x188c69080e90982 0x3a400284d50eaa 0x111427986f88c47 0x12bc1fb84f109da))) (q (q (w 0x3a43118119004a 0x219a311c31309aa 0x1b244ec88bb071a 0x13cc28987150e1e) (w 0x18c45a8da109da 0x1be626a81a7011a 0x78a3aacb350b8d 0x14443dd842f02a6)) (q (w 0x13b427985011842 0x18bc43583f7178e 0x21aa0f1c7d910ca 0x945e388bb8c5e) (w 0x219442481e3095e 0xa54217875483c7 0x115c2a248fb8aba 0x942a2c49f0946))))) (q (q (q (q (w 0x1447d84a7095e 0x295e2798a56966b 0x13b424bc3ef092d 0xd2267bc29514ae) (w 0x12bc012849f08ae 0x21543f28cf7094e 0x188c37c81e3166a 0x78e189800509aa)) (q (w 0xd2666a8a4b0ed5 0x292c0e6c1cd0f39 0x299a311c1a919aa 0x6c43dd86f98a02) (w 0x1eba311c6230fb2 0x6f40e783490df2 0x6a431181c903a2 0x21aa0f1c4d503c6))) (q (q (w 0x239c18e862f151a 0x2740eb842f0f3a 0x21245af811b034e 0x268a1a4c4d50ff6) (w 0x1304012879d0232 0x21aa311c4a7095e 0xfbc31784f108ba 0xd243118c21181e)) (q (w 0x13543fd8849000a 0x188e1c1892c8693 0x1f640d886f98f76 0x1fec1a481a916be) (w 0x78c18984d510ce 0x24b647d80048693 0x7fc65f8bc717cd 0x32243ca880903fa)))) (q (q (q (w 0x129c25784c1004a 0x92404c4d5125a 0x295c25384af163e 0x18bc453845d09d6) (w 0x135440488550e0a 0xd2414a81e30626 0x146c0d04809800a 0x28a228dc7950dea)) (q (w 0x1ebc5af89510a02 0x6f40e7851b16be 0xd2440481a90392 0xcda0f1c31303c6) (w 0x65451d86b501d6 0xa3434081fb0cba 0x2abc38a82e90522 0x145456f88730eaa))) (q (q (w 0x1fe4431885d085e 0x1e720fdc8670aba 0x12bc260802516d2 0x5cc3ec81fb094e) (w 0x1417e862f10d6 0x920fdc849029a 0xa3625384af093e 0x17d42fc842f15bd)) (q (w 0x35c146862f10d6 0x7ec3fd80d5019e 0x7ee433855d1092 0x1eec08881c30f39) (w 0x17c0d4815d034a 0x6c40b487ba8523 0xa460fd82910fb2 0x594119c2330fb1))))))) (q (q (q (q (q (q (w 0x7ec14887fb02de 0x1418988fb03f7 0x652148c1e309aa 0xe3435f88c10116) (w 0x53414887e505d3 0xc4c0fd8173052a 0xa460f184d5000a 0x4643c882ef0671)) (q (w 0x942a2833781d2 0xa4425384af0982 0x135418981e302e6 0x2e9c24b87e48523) (w 0x23ec3828a5702de 0x26921a4c005052a 0x1e5224bc16f17fe 0x106228dc0cf197e))) (q (q (w 0x146c14680d708ae 0xd2425784c1004a 0xc4c0f181fb0522 0x4443c7429189aa) (w 0x5a43d7434982ba 0x17c1a481a48833 0x5bc38b43498832 0x5943d7441982c2)) (q (w 0x73c1a484190dea 0xa440d481c9037a 0xc4c26a81e303f6 0x1c244bc82ac83c7) (w 0x1114279851103f7 0x13c42768025150e 0x18bc45583f71462 0x2294189885709aa)))) (q (q (q (w 0x13d45ac429183c6 0xba447585110852 0x1c2444c8877101e 0xd2604581951182) (w 0x2a1c19b8c49179d 0x2cdc2ec832f0692 0x230435f87090716 0x1f9c3e4808b032a)) (q (w 0xa440a6817302d2 0x78c26a8869000a 0x161c31f41698626 0xb6422e85f709e2) (w 0x1c4c42b862f1156 0x17e448089688523 0xa3431788ab0bea 0xa4406a80cf01ae))) (q (q (w 0x135443481690e26 0x5a60f1831310ae 0x1e243f38ccf19f9 0x7240e881bd0f92) (w 0x78c43481690352 0x92c54c416989aa 0x31440b441e38b72 0xa3622885f482d3)) (q (w 0xa4612482d506c9 0xc4e0e481bd0f5d 0x140427542338466 0xd260de86f4866f) (w 0x58e11980b702c6 0x247a1a4c3490ff5 0x14043e64419812e 0x146e2dc8c7888a3))))) (q (q (q (q (w 0xa7414a878d1062 0x1f3421789590512 0xfdc27684f30a02 0x2d444fc454590da) (w 0xecc22089c10c9a 0x1b1c4d889490106 0x2fcc1c682110d7e 0x205c4188295192e)) (q (w 0x2f444488a910f6 0xa441b282370e32 0x21b42a2871905aa 0x8460b488ad09aa) (w 0xfbc22089b31381 0x117427584f109e6 0x151438c8211126e 0x5a445488ad1112))) (q (q (w 0x228c20a421189aa 0x151428b89368a8b 0x15161488ce48a2f 0x47c2a28bc7126d) (w 0x228c10885170e32 0x5c438c421182d2 0x5e438c451782da 0x1516108816902ee)) (q (w 0x279c32ec6ef1821 0xe3235ac2950116 0x824144853d117e 0x342414382830a32) (w 0xecc35a88310b72 0x1ad64548889085e 0x28dc074811905dd 0x115c50a84e90742)))) (q (q (q (w 0x1940b987eb0d6a 0x22b4451806700be 0xba2177c4d510da 0x314441842e9852a) (w 0x1fac26a886d05d2 0x151449b82ef135e 0x5a44568211029a 0x333c34987188423)) (q (w 0x6f43e6878d0fd6 0x8440d481c903a2 0x5a626a816910da 0x300a108c24d1a45) (w 0x5a2174c2910492 0x97c69142ef959e 0x33ec3c5454596aa 0x15f631c857c8d6b))) (q (q (w 0x125a404c17d0709 0x13a224bc48502e6 0x17da418c44509e6 0x1daa439c0d501ae) (w 0x354a45fc1d1039e 0x2de05b81710392 0x58e119816702c5 0x21220b3c1c90e2d)) (q (w 0x71c3bd48bb9176 0x2192145c28b0f76 0x106a3f1c7e3037a 0x47c5e3441b8896) (w 0x1f9c64587908897 0x250c0ba891e91f7 0x49c004821b0132 0xa36303828c9203)))))) (q (q (q (q (q (w 0x24b6006817915d5 0x13b422c80631349 0x49424b8bcf034e 0xc6c0888352892f) (w 0x7fc0f781f30f6a 0x14b429785cc83e7 0x173608f8bd083ff 0x2c424d1c459143d)) (q (w 0x17e44b449b395f2 0x287e0918b1493f3 0x1ea252bc113152d 0x299a54cc7890396) (w 0x99c03a4a6782e6 0x22c2059c0b30172 0x5c438940b997ca 0xf6424d426782da))) (q (q (w 0x52c17a80e495d7 0x97c54d40e5828a 0x28bc41a414b93c6 0xc401684a293c7) (w 0x6e40d7876c95f3 0x1e8c69687de9623 0x1ec4974a419482 0x2c7e0918bca962b)) (q (w 0x231259ac32d0aa1 0x144a5accd4701e2 0x72c3c04b69977a 0x256a0e5c8bf0f46) (w 0x83418348bf839e 0x1f4009420d8656 0xddc1bd8cec977b 0x2f961de891497a3)))) (q (q (q (w 0x21843e081af0fbd 0x25bc0c94c038466 0x10ee154843a9823 0x1264cc59f1931) (w 0x10bc3f34cf798a2 0x1cd6093873499f3 0x218267ec2950711 0x1d9a0e6c1cb039a)) (q (w 0x1c5438487678142 0x34865bf838e9a3b 0x295a572c43115c9 0xabc6154a578a16) (w 0x278628589e0855f 0x26ec4974d4182be 0x358634987949aa7 0x2b926b1c9490881))) (q (q (w 0xc9c5264ae58376 0x35960dc8afc949b 0x35be452820f1085 0x1a824b7c96f1b51) (w 0x1dec564843300fa 0x3c44b74d7990d2 0x1f240e488909af7 0x22cc36c872e9b03)) (q (w 0x1464625472f840e 0x312e21e80b49167 0xa0255fcced157d 0xc1c14480770412) (w 0x1a04355838f032e 0xbcc18b4d898d92 0x341a663ccc719de 0xa0c0024d07805a))))) (q (q (q (q (w 0x34944d987d49b17 0x349610783be9367 0x124a6c7c08b118d 0xecc2494d9792ea) (w 0x1ec55289e69b3b 0x221c45588a719e6 0x65a552c7e90f16 0x10bc4494cf380f6)) (q (w 0x1ec63d884229b4f 0x12e625c84bf0dad 0x1225fc2f7069d 0xe2c18e82891706) (w 0x6526d9c38d1a8a 0x36ee0a98bdd1186 0x108a6e1c1e10161 0x26ec60d4dc98116))) (q (q (w 0x2fd65fa89ca9b9b 0xdc22e6c5070b99 0x2543c5437182d6 0x308e61181969b9f) (w 0x3746003800d0255 0x11c623880bf13c9 0x31401080570c99 0x36a40ca827704ea)) (q (w 0x8604588c111c6 0x64a02bc5ab1761 0x2fe0758135017e 0x31636489870275) (w 0x2bdc0d0815b0e0d 0x234383413b8e56 0x4ec3c5472b8122 0x1eac0e487cb03a2)))) (q (q (q (w 0x6a40de87e9039e 0x43c34987068277 0x1f2c3c5813b0212 0x7240e887e90f56) (w 0x1c1a09dc1bd039e 0x21aa4f2c10f0212 0x374e09d8bb186fe 0x1eac3c5891713c9)) (q (w 0x374c3e581c3038e 0xd1c69949e58352 0x6c41bf87ca868f 0x27946ebc7e91ba7) (w 0x375a4f2c13b10d6 0x4ec43581a90342 0x374c4354dd793ca 0x5bc395413b8276))) (q (q (w 0x5843e581c70f16 0x375c09d87e9034a 0x2e2209dc9e50352 0x4ec449417182e2) (w 0x1cae19a85688277 0x6524f2cd2f1221 0xe0469949ef93de 0x16940a54b898706)) (q (w 0x13a4276844f0756 0x52e44f89910a0e 0x15ea308c6110c75 0x4ec54d82371642) (w 0x18c2590c59907de 0x8413a819506b6 0x1d0c39b89870d02 0x204c43c8b210b8a)))))))) (q (q (q (q (q (q (q (w 0x2b9a590c4210276 0xac3d54ae7885e 0x1aa41634d2f839e 0x7640d046a98bfe) (w 0x19ec4a98d3e9ba7 0x3766015863e9baf 0x25942578dad115d 0x221a4b2c893094e)) (q (w 0xdbc6994dad8a0e 0x2ec43e54ddd86e6 0x377e0d881bd1763 0x1eaa6f1c3791a65) (w 0x229c53a83b30e36 0xbcc5a58b830e0e 0x2594291878b18f2 0x141c443863d1a66))) (q (q (w 0x2e243e581531126 0x377428487e910b2 0x10e410e851e9697 0x2d2c12085a704fe) (w 0x148c6124b4b8c7a 0x14043e58153165e 0x3092597c28909e6 0x1d044a488eb16ea)) (q (w 0x22ac2cc842f0b8a 0x25945978c951442 0x2d2c14482651a66 0x142444387e91126) (w 0x23ae6ee88590a0e 0x123a4b2cd2f1125 0x33c1b24b2f92f2 0xb5418b8b4b85aa)))) (q (q (q (w 0xa460bb829096eb 0x10825c4ca23001d 0x10c45b44c25920a 0x31e6034886096d3) (w 0x34be091811d0ff5 0x2aea6f3c33d062d 0x66255dc63d0442 0x9ac05d4deb9b2e)) (q (w 0x2c67040bb84ca 0x2e865d08ce1801e 0x147a6f6c2f31a35 0xa1c00246638cc6) (w 0x18a61f386289bdf 0x37c63ce80f71069 0x189a4f1cb7f13c5 0x5343e84df39246))) (q (q (w 0x37d62748bb907de 0xfbc6fbc14d0fdd 0x361a6fcc4e91772 0xe2c4304d878b3e) (w 0x1e140e588609bf7 0x2d660da8b589bfb 0x123a6ffc2950ca5 0x1712700c4b501e6)) (q (w 0x18f42a94e03853a 0x368e1208da29c0b 0x1092703c1b51609 0x122e37781990916) (w 0xbee17d82ed0be9 0x38263c780f319e5 0x9fa32ec1c50cb9 0x251a2e5c5cb0a86))))) (q (q (q (q (w 0xac57b86931332 0x8ec0fc885e9c17 0x251c1b68b8883f3 0x18f40ce8b45021e) (w 0x382c0af804f012a 0x73c0de87a10fba 0x217c0fc87bf10fa 0x6a4440823b004a)) (q (w 0x217c0e38d72804b 0x9443e877f03a2 0x13e46c8194804b 0x18841c785bf0a29) (w 0x230446d86bf0e12 0xbcc66d415f8cf6 0x7e601584d2833b 0x8ee31384bf0c59))) (q (q (w 0xa54488808b1719 0x12fe2dd8cc086db 0x16fe1418d7d04fd 0x22064c386ab17d5) (w 0xb7a46cc29512c1 0x10dc2894b4581b2 0x16941fa89a6971b 0x10e4331882a934f)) (q (w 0x198c31a862a8cc7 0x2fae2ad8d6c8c6b 0x348a00dcde10035 0x196c6f24cdb8492) (w 0x12a425686d68cb7 0x211c50688408daf 0x119c2ed85fe941b 0x14526b6c74d091a)))) (q (q (q (w 0x8a41434d738962 0x378631788329afb 0x2c9a705c2a915b1 0x1524246839d0892) (w 0x145438489b112f2 0x327c27544498766 0x6bc1c54b2789d2 0x38361b98796993f)) (q (w 0x23c15c4e0f86de 0xe2a4e2c9c5050e 0x6f444848c5918a 0x47c09387129c23) (w 0x216c19388489c27 0x20e641c88609c2b 0x274270bc6e902e1 0xa541394e198b56))) (q (q (w 0x124c231844c84e7 0x11044494e1b8922 0x13cc6a286c71292 0x387e0a987ca9c3b) (w 0x388636e804907e5 0x652711c295015d 0x30942e24d4d9a9a 0x104620584108b8b)) (q (w 0x2f9a612c24919f5 0x33ee1ba83830702 0x324267ac50119e9 0x10c0a44c918a02) (w 0xabe1578ad88087 0x1bca712c08b19ed 0xe845f24e278c5e 0x1a5e14a86969c53)))))) (q (q (q (q (q (w 0x22c3af86f11641 0x45465f4b218276 0x38ae66f85c6997f 0x35322bdc2370af5) (w 0x325e14a8c97029a 0x14541e6865b0079 0x9dc21180a50a26 0x238c4d8865f1292)) (q (w 0x10c435f86c50d8e 0xf360398a3c807b 0x196e2ee85e50ec9 0x1afc2f28979104d) (w 0x28423b2caff1aae 0x14da413c1031b2e 0x108c216842907f2 0x1d3a1fcc6ed11fe))) (q (q (w 0x16e463e4aff8546 0x3324188890898fb 0x1e8a6abc30d0b2a 0x223c3ef887d1602) (w 0x147c62a800a9603 0xb5c1f385571c5b 0x275431e80350622 0x155e1648595061a)) (q (w 0x155c31685711c59 0xc344ea863d05ae 0x363a2abc2c90b2a 0xe4a6c7c3b3036e) (w 0x6d441c4cff99fe 0x32e43d187df1073 0x6a45208cff1c5b 0xeac25387749483)))) (q (q (q (w 0x1f7c0458a7d1602 0x22945bb88849603 0x129c6e387e70f52 0x1a453e83ab0eea) (w 0x146c3863d1602 0x275452085571aae 0x147c1868121022a 0x1a616b8595024e)) (q (w 0x1a42ac837319d9 0xd418882c90c7a 0x12c43b540698b2a 0x28042bf863a8623) (w 0x11ea2abc4eb09da 0x18fc1b085570c6e 0x45418682d505ae 0x1a62ca8069024e))) (q (q (w 0x27ea2abc5b31811 0x204444849fb8a12 0x275420a80689483 0x26ec69d4069861a) (w 0x1f8c446430d9b52 0x368466e88908fc7 0x27561ba8c029377 0x17c221cc2490871)) (q (w 0x18dc6768b0189ae 0x14125bbc37906fa 0xe4631e8c310722 0xe444b88b7717cd) (w 0xe461b5837d06f2 0x9fa5bbc2cd1bcd 0x29c0024c098482 0x108a053c3790722))))) (q (q (q (q (w 0x3dc24843918866 0x32b26abc4b119ff 0x1db43c787bf00f2 0x65c695825d0f5e) (w 0x1ebe034831880f3 0x97c6f68ced1339 0x267617982d714a2 0xe2c4368a3d0f39)) (q (w 0x19ec46088db0d7e 0x2d2c0698b90995b 0xb5c4ce83169697 0x16e42a68cc4933b) (w 0x2d2c18d899d10e6 0x2caa2a6c2d70012 0x12bc4764b2b89fe 0x2e460458c969697))) (q (q (w 0x14425fbcbf71221 0x1ebc18a4d87895e 0x1ce4bc80728f5f 0x36861d1844f1771) (w 0x35726f3c2891279 0x276c39a4d5d885e 0x1046e14e2f8756 0x1acc22783ab17ca)) (q (w 0x14bc1314be595f2 0x117422b812a84c7 0x38c65318dfa9b87 0x3cc0da8b13091d) (w 0x29e05384d49c67 0x135630384550be9 0x145888a2b12c1 0x2c4619b8c029457)))) (q (q (q (w 0x294a591cb230849 0x141c6444a538a12 0x240e28389029913 0x2c5a71ac6010be1) (w 0x16dc6224b178a12 0x268e28389a2988b 0xd0241cc1311071 0xcf453a41ab8356)) (q (w 0x29d60048ce48683 0x1732669c15b19a5 0x259409d45cd8012 0x33962d88d6892cb) (w 0x33c25cbc509172d 0x16c46f44cf18012 0xea61d48da09ad3 0x36ea0ffc1ff0af1))) (q (q (w 0x16cc2e54579835e 0x125e28384968b97 0x106a5d0c5b11741 0x3470b441b8732) (w 0x1a5e0de86969b43 0x37d201ec07d0079 0x16e41414dbb9322 0x18541774de98492)) (q (w 0x385e1d28e289beb 0x15da1d4c5070751 0x345cd4577867e 0x2e2604b8b889737) (w 0x284201ec1c70079 0x120acc15900a2 0x3043544e298116 0x4d418282e708e6))))))) (q (q (q (q (w 0x12d407b832d0d76 0x1d4438086ab0cd6 0x5844ef447392f2 0x129c59746a98a12) (w 0x12bc3a949df8d7e 0x38ce25a8e32965f 0x38de1b9836f19d9 0x65a71ccd290fbd)) (q (w 0x284c3ea4dcd9b9a 0x36760818d9c9427 0x126bac2891ae9 0x213603b808b109a) (w 0x38ee09c807b1865 0x279a71ec07d0f11 0x213a328c3b30ca2 0x1cfc3d14cc39986))) (q (q (w 0xcd442d473f928a 0x9042df4e3f8f36 0x24006809a9c83 0x1a9e17286a69c87) (w 0x20ca509ca130fd5 0xc9c4564e159c2a 0x239a722c84310d2 0x95443448e7866a)) (q (w 0x2184433886d0f3a 0x1f9447d87ea9c8f 0x39261368aca91f7 0x33762108c1b19b9) (w 0x33cc42682a10ef1 0x146a725c63d032e 0x22c3ef4e4d8542 0x394604587e69c9f)))) (q (q (w 0x1e02729c32d04a9 0x286a696cd2d19e6 0x7544de4e55864e 0x13b423b84f09caf) (w 0x163c131859688ef 0x108c39189c684c7 0x5cc0b787fa8b1f 0x1ab635683088b2f)) (w 0xcf41a0890d0f69 0x1cb3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1425454),(5,125356406571143),(7,125356406571147),(8,125356406571155),(9,657604719695413264),(13,14362787926),(15,100957333674372041076719688),(16,1022662087549966119252370128927),(17,87421510402190),(18,14362001441),(21,14966702233),(29,14905428604010761609222),(30,6510901100098929594213157218484241),(33,65289410679054060817121415),(35,14026924169),(37,136905507004598),(39,19647110820264355939172366),(41,1433759),(43,132507124760749),(45,126033247002113479417102347),(46,8929224051753341321418),(52,1121499123834839191),(54,386577386038278509654456906192164514570246),(56,136905506963638),(57,15237537589268316872726),(60,389318588379360271187041030474994725150734),(80,15237276345301798739990),(83,1581239),(84,16711983320),(87,2398342468351690014751),(89,515044717463179285298995609736),(91,58035339139943329654644769),(92,73450766964290252902662348),(93,936843840987472008),(95,708186330525489717430808944659),(98,1072111387911702669827462397966),(101,1121530463808970980),(102,125356406612139),(110,133605160050823),(111,123615100178952994481725446),(113,55617266144289887205113992),(114,534854175943384603354314457224),(118,13097638680886774136866),(119,1012654900665982928595003260938),(124,16175038581),(131,1085497268072161446),(150,963870386017198219),(151,1085490119501545617),(156,98967590404112),(157,133055806062625),(160,8006751720834031911056),(161,105565599457344),(163,6862891410292029530143),(165,8929242063402266329202),(172,3189124992620875076991142087282901426303549446),(175,710614156725252678529719926816),(177,58035339135439730027274273),(179,47153494035810483368894497),(180,74962256289212361784475745),(184,102816283877515),(200,255042247670697459528776204305),(206,16712007861),(209,8191142586633432547473),(213,10551929455767118389273),(214,86871888756769),(217,711654513233231905),(229,83572547919905),(230,105563317993505),(238,106394327382951212628754464),(241,15168037003),(245,1121528813870317752),(247,91819019944070),(248,94018043199622),(249,74960485190077466081837190),(250,124804368777350),(251,4169450606599229636640),(252,8228225255655572308142),(253,1589827299216908370),(254,95117554827398),(255,74962293218737005958660296),(259,23757471843),(262,11437526317883373985814),(264,132506319282315),(266,10846928735012546469894),(267,10847144907794660253702),(268,12483190880),(273,71939609680754869359984774),(274,126456052433063),(275,126455515504774),(276,126456052375686),(278,16309387477),(279,1950141653927059482),(281,864778000343506977),(284,34155991790799201516257294),(285,9187523502581048852632),(286,1342104577746755594),(287,601696894284350887331099623488),(295,16712081601),(298,36574175471427282584993817),(300,8191183131674529751187),(302,10551803340134145040398),(304,127004196691998),(305,130857051963572),(307,8855279415932480438384),(312,1035914781552861214),(313,11142342363015744405542),(325,864776900026572833),(326,133605092925618),(327,1094496769671291015),(328,102816619552915),(341,12952952928),(342,1540287703315832914),(343,8892267494517159108666),(347,102264246001680),(354,282280554095039643588122443794),(355,11289920815357093109778),(357,15906660532),(360,133053390389264),(366,837769598330101906),(367,1089971177462849682),(368,102264782872600),(372,6899906538516784431238),(375,9150621010532305518689),(381,16309174453),(390,2730433400723600564246),(392,5608458770086332391440),(393,711654509541597217),(408,8781690634857973473415),(411,122059884830874),(412,133053390454808),(413,12953305118),(416,100617461899411),(417,1914086472320417806),(419,8929093428119875035250),(420,58034269170230913495998497),(431,9150422813660022513722),(436,8855301930079440609313),(438,34154552733070276901994527),(440,1026923531659985053),(456,1504264402646474766),(463,14794739153262386675778),(468,14430150810),(471,108203325476538537428312111),(475,1085489570417098953),(476,12027736550504451858438),(479,16624574905800796888285198),(481,117657945710681),(482,8486502191235264069775),(486,7627032798534148470356282938957846),(490,16107839632),(491,931039717331005828323848421448),(498,1859777),(505,181424519471114),(508,70617549728291133739442964034258223118),(516,1071983720075436198),(518,136349643120727),(519,4169279430226541232145),(520,7564079388915934544008),(521,1085488468690567222),(522,15302353035),(523,1121529913180627159),(524,7932924206644854997131),(525,2332724718724998253256490438705158),(526,16175014089),(538,133605830877331),(540,129757540212911),(541,1085494517279613073),(544,1585329197751697440),(545,8892141388778314014750),(547,1089950282312065105),(548,18943588268311194510422005429968306199),(549,8966144558747664728211),(550,1522279351851835410),(552,136354273886236),(553,8892402597007952429086),(567,5571209470626490474510),(568,16617236399593237087901235419493253126),(569,849263441162063704976221536281),(571,8929224048454000656530),(573,9187577548526832779416),(576,133606300901530),(581,1062238995113066030127984623630),(586,8781668103664690380938),(587,8486493184034197463174),(590,1540347076943732806),(592,1286240),(604,123314123386405014953541657),(605,87421443268750),(607,15503581343),(609,67101249760372774411485280),(610,1094477526137757862),(613,16309305525),(614,1121521666105114777),(616,136355616858326),(618,16309199026),(623,175934276116512),(627,8523395679932774531207),(638,1004414329884655786),(641,125359158263965),(642,1026921882392625324),(646,30226576963107594317611036),(651,9150427321111833264248),(653,96768768483467),(655,16242229475),(656,10551974491763392094230),(657,436897544447148049),(660,1121529912375025817),(671,16241868896),(674,132506319274158),(675,34155991763778151293124625),(676,8376917447770183825685918350065698),(677,12322934004626560786446),(678,1094506113641406611),(680,4827785482278861670450123736801302),(681,9150666055327894225062),(682,188030850195478),(683,1121528813870399654),(689,13208413748962376736809),(690,113652751966364216383176756),(691,1117010367413059673),(692,157784281120800),(693,2434166482744992868098160277864488),(698,136355549880550),(699,1121528264047124661),(700,19647221500728248306376718),(701,51683349887643250088689678),(702,1085498367382626480),(704,1589801458478759958),(711,36574175471417937675730958),(714,842273747645841542),(715,864778550032515136),(718,4021809089018348453932),(724,13208337187767973240879),(726,9187564047073665196177),(727,113643491624268673533354039),(735,8781686107067412504746),(738,4169450593403546238990),(741,72846377854976078946623658),(742,126458267099283),(748,1585333595798052896),(751,93696068076206599713513494),(752,15237528576022754820183),(755,1085473625417654417),(758,1612345298024849446),(765,13872496542212319518776),(766,12212194982943049449538),(767,1675403390463148084),(769,5903674260600472608903),(776,129757137772725),(777,74962440810696296556298390),(781,837756396002205711),(785,12886188096),(788,1121530462198112440),(792,27381350458),(793,5829855740962542395422),(794,616567287988894249258436649130),(800,14351864145614343323654),(801,4868174493749455839422537333293168),(802,14647012050793696149510),(803,14315123789751604543522),(804,2312442300355490579888528234397714),(805,14942159955973048975366),(806,15089733908562725388294),(807,8855274904080005603375),(808,3837386685927330725902),(809,34155991687204313848217632),(810,3514655),(811,3547451),(812,87421577379936),(813,4464630027627306311705),(814,1508741612518481937),(815,3481873),(816,3547409),(817,5050919225623316105066331657068714),(818,3350805),(819,8892357586852550967441),(820,3514649),(821,3547417),(822,963872582959571002),(823,133605495554226),(824,3416349),(826,14362820694),(827,3514711),(831,1116998272918749241),(832,3547423),(833,14794739135668052885538),(834,13577312604388260847663),(835,26576044090),(836,26844479546),(837,87971601784979),(838,8781690634858845749391),(839,127243907148985244444270679),(841,999886538987937931),(842,3186987),(843,4169401060404110942239),(844,9150404801458388541468),(846,3481903),(848,34155991687194967395319822),(849,3186995),(850,117659825176662),(851,282270278373169389826809610246),(852,87421711753366),(853,3547447),(854,26297162157928486757777430),(857,999917878962176135),(858,73148904205551995882192912),(859,3383611),(860,3416379),(861,13872496542762075086873),(862,80273610948675),(868,3547457),(869,3187043),(870,5801338663746843266007961497813024),(871,3187015),(872,14647165200672710262850),(873,113947088066166841755746318),(874,14942313105852063088706),(875,123314123386405015691821122),(876,3252579),(877,3285347),(878,3187019),(879,3318091),(881,3318099),(883,98967590502428),(884,133053122240658),(886,3481935),(887,3514703),(889,1286202),(890,711649014735487006),(892,12885426204),(893,8486502191785355919560),(895,1657386792527863856),(898,1035908187906162790),(899,1089951383434608754),(901,8929066404872709161106),(904,91280983642259673844105254),(905,1080944184179867760),(907,702641815480746012),(908,1116972981198831736),(909,3579060201952221806617),(910,1040432681274515591),(912,2941281),(913,2941263),(914,31435871654542306642878486),(917,1292599617871151129),(919,513470287548350508),(920,1094496770007195795),(921,1974487),(922,8191327264457543311495),(926,16376537308),(927,711654513232322591),(930,1020120928945452853645846184016),(933,222109201236019),(935,125356406628524),(937,36574286124867380446691360),(938,34155991763778153507848224),(939,828762948696744074),(942,1035943925054292115),(943,238048629882912),(944,1445717610041311280),(945,4169450593402942259232),(946,19109944591880042468014977448323260438),(947,1072180897788982561040507330582),(948,826974172487537723501651214402),(953,188571210792974),(954,1121528264047395029),(962,702645114417979425),(970,684627416971264024),(971,131953476337776),(978,98967590469656),(983,1121499123901980838),(984,100953497265085985509793806),(985,133605831123122),(986,828762946549137542),(993,1071967774069588138),(1000,2951812335760220307470),(1001,136353804386393),(1009,125906967576609),(1014,87971601793166),(1015,2730433392477196206094),(1017,4503145590547870250863577975439414),(1019,837749804301860922),(1021,864771402066083904),(1022,16175128798),(1024,14315123807345938333762),(1026,1581152),(1027,124259780747437),(1028,864793395117522973),(1030,8296213655892576140887563882962958),(1032,8855401009271242760281),(1034,299615645461891771489036132384),(1036,4888650045273050160963861810184224),(1038,3579060207452397232153),(1041,1441218405574565920),(1043,26297162157928485549760526),(1044,1121529911972421813),(1045,1121526064889823432),(1046,34156139337730741036646417),(1048,122059347435603),(1052,105555331112985),(1062,1071953479947509775),(1065,133056343523430),(1081,133605830647955),(1088,1072112596985051201050039861270),(1099,34155733486830477442932768),(1112,133605160050886),(1113,1589895470011703334),(1114,864786795631353905),(1115,1504264404458881094),(1116,134705476690092),(1117,133053793386560),(1118,3383655),(1119,5387070839943407607833),(1120,3383583),(1121,2629919),(1122,2398328948755641090070),(1123,26599578080260235488075790),(1124,31435871654537908059422734),(1125,1117019159009239136),(1126,1117019161626460249),(1127,69518842983037269615321177),(1128,3088695),(1129,1117024659184681049),(1130,1589806406348177440),(1131,2941215),(1132,4169256920475211399182),(1133,3449209),(1134,133053390700598),(1135,133606233923782),(1136,1026940026482163865),(1137,3383599),(1138,1094477526070411403),(1139,299615645461932312132623532057),(1140,36574286124865180886564896),(1141,1089993717652512882),(1142,13872496542763753201752),(1143,2892063),(1144,34155733468806181718056982),(1145,864793395117564060),(1146,1040432130981970062),(1147,36573843430029008950460454),(1148,999914580024598730),(1149,41210936217137444710276021427191939102),(1150,8855148803293056737310),(1151,3481959),(1152,8929192506212366934151),(1153,133605428486346),(1154,3023183),(1155,8892402614601480544361),(1156,102816082608270),(1157,11142297321521979711530),(1158,828762948495417479),(1159,1094507215367856330),(1160,11806425149669892284448),(1161,1292558934397468686),(1162,68916963040788673358667911),(1163,87971601719435),(1164,7464798280505647068122456495882272),(1165,1020099166546597742856454406176),(1166,1094477525801844870),(1167,968374535870169230),(1168,711652310518341665),(1169,8597218688323234226386),(1170,999917328803635350),(1171,129754184671371),(1172,8523224525001234464906),(1173,1288055334031802390),(1174,8929224048454000926859),(1175,10551974489564368805902),(1176,86871082655759),(1177,16175136976),(1178,9187564043226314105007),(1179,136355683713144),(1180,136905506832562),(1181,132507124908234),(1182,2398292919958622093326),(1183,1121530463808848073),(1184,968361891486441614),(1185,8929061901822569136274),(1186,711654513232846881),(1187,963850593868234838),(1188,3514721),(1189,2892097),(1190,123616834470152191827386402),(1191,2951812344557387202574),(1192,133053390503966),(1193,3449143),(1194,124259646652586),(1195,125358554308808),(1196,3579082725450198679581),(1197,80273610948704),(1198,8781690611216795689130),(1199,15302353050),(1200,2398292928205429145614),(1201,125906967806108),(1202,1089966774986219553),(1203,3383607),(1204,4464634531777360625696),(1205,12359863518272464486432),(1206,2810167),(1207,16926990828142991851642902),(1208,1876188),(1209,3449175),(1210,2810143),(1211,1292581477405999126),(1212,3383639),(1213,3088727),(1214,1292563883072307222),(1215,8486326530506415587462),(1216,1292563332980850710),(1217,7896026205551691227270),(1218,819735405792378934),(1219,3547439),(1220,2810191),(1221,133057014612080),(1222,1585388571379499040),(1223,1040432131183337622),(1224,15302631624),(1225,1117010367546597430),(1226,12654903332112488210463),(1227,1085492868750647441),(1228,8191196629278802469009),(1229,136905506881720),(1230,1094477526070411414),(1231,16309330098),(1232,999901932284985486),(1233,120960708993171),(1234,824241204979908742),(1235,13758849199),(1236,136905506963634),(1237,133606502359210),(1238,118208238706835),(1239,9150301218122102784120),(1240,3383631),(1241,963870386419859479),(1242,1080990361923018823),(1243,1080966725309087856),(1244,136905507012824),(1245,16107307089),(1246,8191178615430451437703),(1247,136903694672053),(1248,12322934004627232448586),(1249,1044962120432017583),(1250,594283157027587551196142157963),(1251,13208413754460270542886),(1252,19647110820264355939139598),(1253,131957033582792),(1254,1094492917622554763),(1255,14508844000472858901004302),(1256,9150670558927857172656),(1257,8486340030308973068315),(1258,105565666918433),(1259,842274297670213779),(1260,3481969),(1261,1121521666105204940),(1262,15973564589),(1263,1445774783236685846),(1264,968361341596418201),(1265,1116998272919207993),(1266,34155733468816078933450784),(1267,1504258906229702670),(1268,1693488165703065656),(1269,13872496542762679066649),(1270,126456320385126),(1271,2398292919958622126094),(1272,2398292928205697581070),(1273,4464580488031405129753),(1274,1116976274834137143),(1275,1121529912375042229),(1276,9039449580055466278944),(1277,120960373448863),(1278,999886538785611791),(1279,13208332681418425950255),(1280,1103514963975757970),(1281,130857051578507),(1282,9150310227517561577527),(1283,130857051480203),(1284,206716307021912),(1285,131953878524016),(1286,931005871429744064899861381174),(1287,106394622792095407274688544),(1288,10551929453568162258958),(1289,9150449851754554531870),(1290,1026942774925672648),(1291,999917328333758611),(1292,6309079233575879180302),(1293,2398328961401299927062),(1294,1892567),(1295,8191322730618527293575),(1296,15839494325),(1297,130853629173902),(1298,1085497268072161425),(1299,102816283967647),(1300,1094496770006950035),(1301,594263812886168473401079095310),(1302,1080943079768596527),(1303,1116998270905163831),(1304,133605092835482),(1305,3449191),(1306,999917328870465671),(1307,68916963067816319242567830),(1308,7084297404314104045593),(1309,122406174417886809864421391),(1310,13872496542762007986201),(1311,102815746965555),(1312,1080981568514555993),(1313,16174096465),(1314,122059885076619),(1315,106115020226720),(1316,102266796662930),(1317,8191075032088930558091),(1318,1042418959786412277015595376678),(1319,1094477526070509718),(1320,1094477526070542490),(1321,100616052662419),(1322,132506453745868),(1323,968370137823649937),(1324,12987016787981636993041),(1325,87971601817742),(1326,1094496769738989718),(1327,14899847322),(1328,1094498969164882074),(1329,12986944727638752886809),(1330,999917328870744214),(1331,122060555935883),(1332,1080982122229792827),(1333,26599578134303431016529942),(1334,8855139800492855271457),(1335,122059885224090),(1336,10551929440923711389721),(1337,1094498968359362743),(1338,8486470650642897944723),(1339,950361788171845811),(1340,134156727935186),(1341,16926990841650492131688462),(1342,15973761229),(1343,1022432576684834975),(1344,4169401060405654667278),(1345,133606166421685),(1346,29319698144468883111936022),(1347,1117024663345430617),(1348,1292586425275514912),(1349,29319698112917294823981070),(1350,1094475876803010707),(1351,10551803340134145040406),(1352,15168282811),(1353,136351925076083),(1354,1949911),(1355,8191142586083274047633),(1356,8855121781696299016225),(1357,133056746307754),(1358,87971601760398),(1359,1116971880478531599),(1360,3579064711052293357600),(1361,1544765462205054998),(1362,4908937404823691771079825236951062),(1363,16926990841650492131721238),(1364,10551929453568162258970),(1365,26599578080260235488083990),(1366,26599578134303431016497166),(1367,29319698112917294823981078),(1368,13208413754460270772294),(1369,1657386792527921249),(1370,26599578080272879938953242),(1371,1585388572453380128),(1372,133055806808251),(1373,8523413698177427456135),(1374,1094502268303753416),(1375,1121529913180324012),(1376,12987593322951579729952),(1377,842273746773524627),(1378,8929066404873044705419),(1379,74962367014717751138255046),(1380,1080969473349263407),(1381,136905507045596),(1382,8523395679382683443335),(1383,1974494),(1384,1121529913717588168),(1385,134156727894231),(1386,29319845722928921377816598),(1387,133604756594787),(1388,16174940336),(1389,1117025762857664601),(1390,61146942257473754413815136910865662018),(1391,36574286156395326617550880),(1392,1508759207657734176),(1393,3579082725450802528270),(1394,436899746356125713),(1395,4169401058205423108110),(1396,133606166577322),(1397,8191327264458147504329),(1398,98417969029258),(1399,34155733486820580227538966),(1400,11437373169657520209951),(1401,74962293209726508034818248),(1402,4464634531777360429081),(1403,999886538719502471),(1404,999917878961627271),(1405,4464580488581832179744),(1406,1288047087694594065),(1407,8892357563211104788655),(1408,1099011914909606109),(1409,1085463728873529489),(1410,238048629948448),(1411,130857051963501),(1412,1117010367815032890),(1413,1071983718196101225),(1414,10551785325185745502233),(1415,8781442908838840983698),(1416,8191300230212509450273),(1417,188570606698528),(1418,10551974489564368805905),(1419,120959836577951),(1420,16175087821),(1421,133603213631627),(1422,1121530462130856089),(1423,968372336846889098),(1424,40213650112153791666925102116257521695),(1425,12323424961306233626638),(1426,1094477525197996179),(1427,67103500501862538332569746),(1428,1612345848116297815),(1429,136355684163789),(1430,999917328870269063),(1431,36574286124867380379582496),(1432,7626485626920758319577906935300162),(1433,1504383700329660486),(1434,4827785482278861670450123669446678),(1435,1441218407722131481),(1436,12987052816778589241376),(1437,8892402627248079315142),(1438,1085498367919333575),(1439,1085498367919333552),(1440,8412683683694915084441),(1441,73148498426729669506531502),(1442,1089987120515678387),(1443,133606502359242),(1444,100067639132214),(1445,113643491678320666228826199),(1446,133605830860978),(1447,133605830877365),(1448,183624683593798),(1449,1012735900393173226457181380626),(1450,1085491767493902508),(1451,67101286662874168734933134),(1452,292764214429433881),(1453,56831271426894235268499945912483201058),(1454,3579082729848245256224),(1455,8191178615430451511443),(1456,136903694680245),(1457,194068164837408),(1458,102266259726474),(1459,1094492920508293259),(1460,3579082722149448949774),(1461,9187577556774378307793),(1462,968376736571383955),(1463,8191178615430451503246),(1464,1892574),(1465,122060556165259),(1466,842274297670353043),(1467,1094475326912929942),(1468,116009685147786),(1469,8191322730068435910791),(1470,819690869933482013),(1471,1116992773347090489),(1472,102816284008602),(1473,1040432681274704047),(1474,8781519470032237764750),(1475,819740897712545809),(1476,8781677098768578896011),(1477,544988887400325145),(1478,12987016787981905428497),(1479,123615100291544634567647238),(1480,56523849616816649693036575),(1481,8781672607813335302286),(1482,122105197422654854925770786),(1483,115462278439071),(1484,102816485294234),(1485,8966189594743468843147),(1486,8412539554211376054410),(1487,133606166700245),(1488,1085492866602885262),(1489,1117025214175502509),(1490,8412692690893095698486),(1491,122060556288147),(1492,8892402596457726746766),(1493,3579064711052293046286),(1494,73450582312183234219262006),(1495,869295894964723857),(1496,133048557895708),(1497,869296444452053046),(1498,1616854395612930118),(1499,69521425950599285541626006),(1500,1026942774925656218),(1501,968380033428299918),(1502,5387097863744825712655),(1503,8191327264457341853834),(1504,8523422700980447428758),(1505,16175136944),(1506,114912589840528),(1507,1094500068206264470),(1508,6899906535768877908119),(1509,98416425255046),(1510,8966135548799832473746),(1511,8486502191235264069766),(1512,15235293341),(1513,133605831139506),(1514,8966135551548611543186),(1515,12322888965331752443921),(1516,1040432681274695830),(1517,8781438389294415822982),(1518,1441187618107924497),(1519,14831845404),(1520,968376734960574611),(1521,842269348726972551),(1522,2542587159267833940885711999019474726203523207),(1523,133053390684332),(1524,1504255606821888014),(1525,1657452763560812561),(1526,15369437304),(1527,11031603344631304355874),(1528,12322888965331752198158),(1529,2398292928205697630240),(1530,8855486620552499224726),(1531,279794095989347741577211330592),(1532,824252750724522122),(1533,1071983720074961031),(1534,13557293213),(1535,824246153117778006),(1536,67102135213099909569921110),(1537,105563720744993),(1538,1035927976296177703),(1539,8966144562597365088410),(1540,1071953480082890918),(1541,999886538786652175),(1542,1657386792259026961),(1543,4169401058205691543566),(1544,16926990787607296603275286),(1545,105563720646689),(1546,8855274911783164182555),(1547,132506319282349),(1548,125356406571175),(1549,1504264404458881038),(1550,100954161410866409458188302),(1551,34155991790804699544371238),(1552,864777994169081871),(1553,14508844018487257410486286),(1554,1085470326278725774),(1555,1982657),(1556,8412584591307564245127),(1557,102266662387770),(1558,8191142586633432514695),(1559,8191142586633432539271),(1560,8781677098768646135980),(1561,98967590518814),(1562,105565197271104),(1563,824256600088977543),(1564,7084337941660231131200),(1565,47153715432770366409023521),(1566,7084391984856363483200),(1567,8781690634858845749382),(1568,1094505566838505638),(1569,1035945574924869696),(1570,133606233923750),(1571,8818512056613516525702),(1572,1080982122230399088),(1573,594272881453273220781851115656),(1574,1508759207389298720),(1575,16376365229),(1576,1818799),(1577,1071952930192801934),(1578,130857051840685),(1579,15168037037),(1580,716157561896435770),(1581,6862891410292029530137),(1582,15503966383),(1583,36574175471427282584936465),(1584,869281599702442017),(1585,837756402579759239),(1586,122056126210131),(1587,8191322730618527391891),(1588,73450730043779953600913542),(1589,788217355763310608),(1590,8191322738864864575623),(1591,7932924197847889428614),(1592,1585320401054203921),(1593,950362337122140307),(1594,7932924197847889485967),(1595,968383331963191431),(1596,1004408282301333551),(1597,1094492917286953099),(1598,124258371461295),(1599,1071983720276967638),(1600,549710667370013839713662861458),(1601,8781690634856295686279),(1602,6457072074813548388382),(1603,8966189603542111928454),(1604,118761685704851),(1605,299615645461891771488432029721),(1606,8892141388779454971934),(1607,132506319184045),(1608,14899454091),(1609,3247018815225808371782),(1610,16175038645),(1611,463043376060961994285355622414),(1612,16174882992),(1613,58034047809302028981575737),(1614,136905573990581),(1615,1441187618644811805),(1616,16711876789),(1617,122607760752670),(1618,133606166700233),(1619,9150449805020680085568),(1620,31133049948863736691679246),(1621,127004197142558),(1622,710652543034858720026270564384),(1623,136904567341208),(1624,1080963972637270070),(1625,130857723052075),(1626,7121262966551994310710),(1627,121508249124892),(1628,864778000075071521),(1629,702640713217220636),(1630,58034896418080613427060769),(1631,824242854582894678),(1632,1949855),(1633,864793393237540897),(1634,73450729886136376067539078),(1635,1026923531660001430),(1636,101167351849095),(1637,136905507012792),(1638,1121529913986039992),(1639,8191178615430451536019),(1640,7084252339176946802713),(1641,8191178614880561422481),(1642,8191178615430451511449),(1643,55012581810496695578968118),(1644,8781713152855103619244),(1645,132506319282351),(1646,1504281447962853390),(1647,9150675058121249792105),(1648,8781677098768579002510),(1649,136351522848888),(1650,16174915754),(1651,6715326496793754263686),(1652,1085464278965002406),(1653,968375087236792473),(1654,15235186860),(1655,1026923531660058796),(1656,8486344547653704138899),(1657,1288047087694561297),(1658,122059348205725),(1659,1818670),(1660,1080950778497736734),(1661,1982621),(1662,1441214007528063023),(1663,12617969311017995788313),(1664,1094477526137757831),(1665,8412557571909225906326),(1666,68915671629080378624761991),(1667,8781474434036232544391),(1668,124258371362986),(1669,102816284008587),(1670,1040432681274720431),(1671,968375087236694151),(1672,8781492448984833540251),(1673,11437499272096421175318),(1674,15235227820),(1675,133605092581515),(1676,8523413698176957669511),(1677,125356406571179),(1678,106689880549023540245159958),(1679,102266662387827),(1680,96723215973969593341706272),(1681,16175087786),(1682,31131869222130632009891854),(1683,12081004640),(1684,1585329197751664672),(1685,7896044219949998620695),(1686,10552186181286843588630),(1687,7932964730244871307328),(1688,126455918198886),(1689,133052987965554),(1690,9150620988537844391975),(1691,133606300901577),(1692,133605092892873),(1693,1504242962169978911),(1694,12322888959833321889823),(1695,11437373169657520111647),(1696,968376734893449369),(1697,8191075032088930541703),(1698,1441214007527989280),(1699,1441187618577702937),(1700,11437247068317056942099),(1701,1771099121151472033814),(1702,34154552692529633180205070),(1703,4169401060404110950429),(1704,122601989398551),(1705,12359755408787904864270),(1706,1099011913835569335),(1707,12618009843414642122777),(1708,1116998273120706712),(1709,132505111371921),(1710,500954132593887322140755447676751084797984),(1711,9187442420744721891414),(1712,549693438037000790127145959448),(1713,1932106369059225632),(1714,1288065229636452369),(1715,14206428078128464511811598),(1716,132505111445677),(1717,1071986467243679917),(1718,123323051700608133906350132),(1719,8855473083357954695207),(1720,1396207697397170198),(1721,12986944724889504055321),(1722,1071952929722081295),(1723,16175055023),(1724,72542633375177580191539238),(1725,16926990828142991851642905),(1726,71939572589095693147291782),(1727,1121531011752362070),(1728,1080949679992610849),(1729,133055269781590),(1730,130855441146029),(1731,12987052816778924843040),(1732,71949292918674636214025135938190172182),(1733,1071953479747092526),(1734,188022327369750),(1735,31133418919791600020480025),(1736,13208332681419566800943),(1737,1121529912039489715),(1738,122606015725596),(1739,1292580927314640918),(1740,102816082411559),(1741,436896997509955606),(1742,12618036865013211652127),(1743,10552181672741024563231),(1744,1089973926375973003),(1745,1071952930192629902),(1746,819741997224288271),(1747,133048558297169),(1748,1288055334098952214),(1749,10551929449170115747865),(1750,133055873171542),(1751,1532000),(1752,8892357563211104788625),(1753,11806956639300933394464),(1754,136355347628144),(1755,8412557571358731739286),(1756,15369650290),(1757,564567761045655292139295465486),(1758,4169450602748791087136),(1759,130857722790027),(1760,1062974871351754924),(1761,8966067966215837638790),(1762,105565667098688),(1763,4169401058205087686688),(1764,1504246260704862239),(1765,36573585126071831024295968),(1766,34155733405747540530479118),(1767,8929012349030984728592),(1768,963857191877664907),(1769,8191223650876633850006),(1770,12550848566),(1771,10588822942266880737311),(1772,15973335193),(1773,117660295004246),(1774,16241877106),(1775,1089933788496273439),(1776,102266796138550),(1777,133053860380786),(1778,123314123386407213708361757),(1779,6530440153663226953742),(1780,102816149790862),(1781,26297162157915291007500302),(1782,125356742115499),(1783,1071950180943773742),(1784,7084369463005371957271),(1785,75264635318068610969821394),(1786,8486502173637977514081),(1787,5718823967707441127438),(1788,4624939101508692177576001653694478),(1789,1441257440317734944),(1790,864776900563828769),(1791,34155991687204313848209440),(1792,12618117929806504124441),(1793,13577312604387119996945),(1794,9150666051479267958950),(1795,1950094376537677849),(1796,708148856186404516949664170001),(1797,132505111224465),(1798,131953946165360),(1799,16107659376),(1800,1080925487582421023),(1801,8855405529915917942896),(1802,9150449853955188408377),(1803,999917328266371207),(1804,9150670558927454077101),(1805,103375628089502813068115986),(1806,73148166061038128981205024),(1807,8928926755893415239707),(1808,213864340357195),(1809,4169256927072885145631),(1810,14898421775),(1811,1286259),(1812,11677196303),(1813,911198831244116011604052148272),(1814,105563720712225),(1815,616563056527160169971571941511),(1816,871606508806440987165660020761),(1817,36573216146142265327476761),(1818,136905506963666),(1819,1859771),(1820,12987219458760961687582),(1821,810742501531058191),(1822,1080943082922696719),(1823,9150422813657874776121),(1824,8781686107067412504749),(1825,86871284777103),(1826,9150666030035837517881),(1827,614090803521092542702476001312),(1828,136905506914477),(1829,5801321324123406772512197364146198),(1830,96218878451851),(1831,86867861430287),(1832,1080950779504091151),(1833,36574175471427282517884953),(1834,4464404830053416042518),(1835,8191178614880561406087),(1836,824258249356419210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568235 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x396e42081030fc9 0x2f9a72ec2f317cd 0x34a272fc2050406 0x142409d4e618e12) (w 0x207407b8951150a 0x133429f8339085e 0x2f9a731c4a71cbe 0x2a6c5108e6584be)) (q (w 0x399e1fa85a509fe 0x27745f34e639cc6 0xfd42d284ff1442 0xea735c5b71cd3) (w 0x2bc4184864b0652 0xd640aa81570d56 0x34a455788f10e2a 0x39ac2668339036e))) (q (q (w 0x254429f8103085e 0xed44538b710a12 0x129c72f8e630766 0xee42c881310f2) (w 0x131c28f83f50295 0x52e2838b7113b6 0x7e4194c24117cd 0xe9c67284ff1442)) (q (w 0x2b3c52a841d0b3e 0xaa0fcce5f0296 0x13fc269805d11d6 0xe9e1d083a707ea) (w 0x2544731ce230009 0x21ac42c850911d6 0x11245424e6b814e 0x39ac5b888530766)))) (q (q (q (w 0x14fc19c842f039e 0x29c43583a7099a 0x360c455803b108a 0x21e4409814b03f2) (w 0x106a01dc4a71cbe 0x22404183ff0abe 0x270415685e10d0a 0x3144429800513ce)) (q (w 0x21443fa84a716e2 0x26c4217803b0c5e 0x1c3c4ec870912f2 0xec31780a71092) (w 0x97c67d83848297 0x169427f8a9b1442 0x330c69441f987ea 0x276c6c184a70296))) (q (q (w 0x18bc05381f9099a 0x295442b8e5f0076 0x397c05381f90a7e 0x33da0a5c03b0c5e) (w 0xce466180f70eca 0x13346c1853f10ae 0x21240fc89db14aa 0x237401d862f1cbe)) (q (w 0x2dc442a41f98296 0x215c2178a850766 0x16944ed43a7849e 0x11d4032805d1536) (w 0x1761fb84e909da 0xfd42d28b651535 0x3dc0e183a687ff 0x276c2668d830672))))) (q (q (q (q (w 0x52c46e84a71cbe 0x18bc67d87b903f2 0x1741ff414b8076 0x52c29f405d89fe) (w 0x17672f8c5100ba 0xc9441982ed1a19 0xde4424838b063a 0x65c725807719c2)) (q (w 0x1c5400286c90d02 0xecc69488f110aa 0x34ac217881d036e 0x295426688570672) (w 0x1f5c31e84a71cbe 0x360c01d862f0a12 0x39a402e853f0a0e 0xffa01dc05d0c7a))) (q (q (w 0x2a6c52f806518a2 0x262a02ec3f50b4a 0x109c21882d10cce 0x23c446087090a2a) (w 0x12c407981b71b56 0x397c002802b0672 0x141c6c1850912a2 0x351c5d840658a7e)) (q (w 0x2abc38a81530d92 0x22ac2178d290297 0x2c520fcc62f0cce 0x254416884471512) (w 0x14521d3c53f0a12 0xe9c0fc84270296 0x397c31788eb11ba 0x254407980650a7e)))) (q (q (q (w 0x52e2838d830a12 0x1c543408e4b17cd 0x14fc28489510a2a 0xabc16841f980ca) (w 0xabe217843110ae 0x3cc0a581f9084e 0x141c6c1850912a2 0xabc29f414b8a7e)) (q (w 0x14142d38662855f 0x109c15743a7868a 0x199c45541f983f2 0x85a157c42f088e) (w 0x2bc418486910456 0xecc1da86ab0c96 0x1c540ab835902aa 0x40c28a8aaf150a))) (q (q (w 0x85e317881310f2 0x18bc10b8427055d 0xe9c46e810303f2 0xec72f814b0672) (w 0x360c28489511cce 0x194137853f0a0e 0x21241bf87b88297 0x6f40d88ddf0c5e)) (q (w 0x7e629f850912a2 0xec72f834d0c69 0x169c5f342179cce 0x399c01d8e5f0cc6) (w 0x1bc460d88568457 0x3042157c8491b12 0x82453d82af06b2 0x9fc5e1884d07de)))))) (q (q (q (q (q (w 0x313c13289dd0c4a 0x85c115831d17ce 0xce41d388dd0206 0x399c72f814b0962) (w 0x360c28489510c7a 0x1940fc853f0a0e 0x194194803b1942 0x34220a5c03b1942)) (q (w 0x1941948a9b0596 0xec650814b09b2 0x52e01d8ca080cb 0x18aa0fcc5e5091d) (w 0x20ac30685a71cba 0x399c01d8e5f0756 0xd142588338842f 0x83c38488dd0a1e))) (q (q (w 0x360c4e08c1f1362 0x13cc1f784dd0936 0x97c627862b1536 0x10bc2d380650076) (w 0x25444988a2a8457 0x9ac0918be51af2 0x11640fe826506fa 0x307c00d892317ea)) (q (w 0xfdc5a188dd041e 0x33ec72f8a9b07de 0x214c29f855b1316 0x2f9c62b80050b4e) (w 0x2d416842af8a3e 0xaba165c07700fa 0x14115862504be 0x147c4298be718ae)))) (q (q (q (w 0x14fc10b857107ba 0x194733803b0ab6 0x225a10bc98b0296 0x8ae3dc88490392) (w 0xabe09d8e1d10d5 0x33ec157862f0455 0x3992115c53f09e6 0x1945b842af8296)) (q (w 0x22d41658ca885a3 0x2bdc132826b1376 0xec115823b164e 0x85c4c5806519f6) (w 0x315c002885311ba 0x360c1ef83d90a3e 0xb441e3800908be 0x2f9c2d3882b0746))) (q (q (w 0xdf472f8e670296 0x34ea115c14b17ce 0xc1c4a886af0dda 0x116424f80e9023a) (w 0xeb411583bd03fa 0x399c41580650076 0x2a6c1fb83ef1cbe 0x1410785a7055e)) (q (w 0x52c5f3851f18ae 0x8ae168885311ba 0x7f41be81170475 0x8ee251849b08b2) (w 0xb2e1f789c10a7d 0x4ec1a6891110d5 0x364407b85e30672 0x1aac51983070606))))) (q (q (q (q (w 0xb2c37886eb0d92 0x83c115823b1b06 0x147c4298c57000a 0x19401d88dd05a2) (w 0x2a6c1fb82171316 0x52c5f385a7055e 0x33f445d422b863a 0x322439a81fc8477)) (q (w 0x2dc442982cb1b06 0x1411d86bf1362 0xec11580a718a2 0x399c415898b00ca) (w 0xabc54d83f71cbe 0xc740a58be70b4e 0xee10b803b0c5a 0x167c41588f3167d))) (q (q (w 0x52c01d824f0b62 0xee72f8e6719f6 0xe8401d8a551371 0x2b4a032c573074a) (w 0x26420a5c9910a56 0x194127850112c6 0x2fb41a6838480cb 0x52c1028203195e)) (q (w 0x180430a85011322 0x7f6541804a8297 0x1210bc19d1396 0x52c01d422b8b72) (w 0x24e41758cec8297 0x3dc3d3423b9c6a 0x93e156848f1082 0xabe1798abf0075)))) (q (q (q (w 0x1b401c80910f01 0x13c42b0814d0cb2 0x14642c3830b0a6e 0x3a407a8e351272) (w 0xecc1568491088a 0x2dc43ef888f0c7e 0x21c440188910356 0x144442787c11116)) (q (w 0x25e445e86711292 0x1afc36086c71182 0xfa41ed84a70076 0x1242036c4c70cea) (w 0x310c07ac42f0892 0x1c245b8897910ce 0x38c4434885d0ff2 0x175c036838b1bf6))) (q (q (w 0x19d4253831d0076 0x2ec6fe406d898e 0x2d743d142cb8352 0xd3c165806d0f3a) (w 0xfa4157838306fa 0x13cc25384cf07c2 0xc740a583a500ca 0x225c002406d85e6)) (q (w 0x1ea43ce87a318a2 0x170c215872e85a3 0xecc14a8dff0a6e 0x22444478c51000a) (w 0x22f44ec894914c6 0xe2c35f86c50d8e 0xec4dc855b0bae 0x310c4bc80f48607))))))) (q (q (q (q (q (q (w 0x219c53184b10e12 0x21a442e88610ff2 0x175c16582d10606 0x15c418e806509e6) (w 0xe0c12883eb07c6 0xe941798abf06fa 0x26e40a58d370cea 0x14da07ac03b00da)) (q (w 0x146462184410e42 0x21a4430886700e2 0xec4dc855b09e6 0x26d403b83f88597) (w 0x2d444c8877114a 0x144c25489bb085e 0x2ca444740b58a22 0x1b1c45e8949016a))) (q (q (w 0xb2c1c586bf0d8a 0x26e42ad84f30bae 0xec03885190cea 0x21840e28780816b) (w 0x2ec145c28b0f82 0x3d41a280b50352 0x15c418e80651a6e 0xe0c4dc83eb07c6)) (q (w 0x2afc1be826b04ca 0x52c1d282f300da 0xf9c4cd40658076 0x52c0328ccb00db) (w 0x10bc43440658076 0x2ee1fb8b66816b 0x266a07ac42f10ad 0xabc23d414b8476)))) (q (q (q (w 0x18f44ee814b099a 0x1804580852b0a0e 0x19426b84d909fe 0x147413140658076) (w 0x33c0fa85f68297 0xfdc24f84eb1796 0x141c48184570d66 0xff41cb87688477)) (q (w 0x1b410b426b883e 0x167c55f82f3033a 0x1947248acb12e2 0x32a4452403b8076) (w 0x12341d98e5a80cb 0x7ec694406d891e 0x7ee12589c4833b 0x1faa0e9c1d314b5))) (q (q (w 0x331210bc791066a 0x37433a42af9a02 0x1f7a165c4a7095e 0x157411c42d1928a) (w 0xecc08187248473 0x1f414b8ca88607 0xca632a848a8617 0x18f403b808b1b15)) (q (w 0x1f9c0d787c88673 0xd3e2198e02869b 0x173c2e885cb0b21 0x2ddc67143858c7a) (w 0x1eb43c689371b46 0x141c44481ab15fa 0x1dc0a9819301d2 0x18f43e6885b04ba))))) (q (q (q (q (w 0x2aa42838674874f 0x216c0a983a7108e 0x216c12e8e290f9a 0x72444a43a78f9a) (w 0x22540e8878c876b 0x242838c6887b3 0x4f417a835287bb 0x46c0538b5f01b6)) (q (w 0x3f46a4413d951a 0x259c2ef848e85eb 0x15e442743df92f2 0xf863e087df10c2) (w 0x266c05482f3157d 0xf8e28e88728153 0xeec6528bbf0811 0xf9e2db851d0a0e))) (q (q (w 0x1e3c3d181c90f39 0xfe60e087c087d3 0x10c403d83430cf9 0x2cac52a434399e6) (w 0x1dc6cc884887ff 0x20e42608ac08837 0xc1c689841a88f7 0x3c434086ab125e)) (q (w 0x156c23d80b48837 0x1c543ad85150c42 0x20d443684c10836 0x106e3ce883913c6) (w 0x156c23dc9330169 0x109c260875b0c42 0xf461e884708917 0x4d4183801d00fe)))) (q (q (q (w 0x1aac4978193026e 0x100424586810cd6 0x217443185150a22 0x3c441c84c10ff2) (w 0x17ec51d874a803b 0x24bc05f830513d6 0x1a0433586ab11b6 0x1400e87150e1a)) (q (w 0x217441c80f10836 0x21b43ce84c10ff2 0x1fea00ec9e3106a 0x37b220dc10d022e) (w 0x33bc1b244718486 0x18c3fd448b90ca 0x9b40a08a9b15f2 0x2194677824306e2))) (q (q (w 0xc6c4ce850b0342 0x4945618c750632 0x9b454d4371923e 0x247c03080630916) (w 0xd92245c125133a 0x1fec5b682d508e2 0x21941b8802f0916 0xacc56c4371923e)) (q (w 0x310c2cf8a248567 0x11c660d842510d2 0xec41485ad157d 0x361c05a886d0b62) (w 0x11c44d887090a26 0x12144328b690ef6 0x115c59685968917 0x272282c5091462)))))) (q (q (q (q (q (w 0x1842ac8bfb04f6 0x310c2db8ae90a3a 0xa2a282c3ad0a0a 0x26c4384851317fa) (w 0x13cc03b85050846 0x1416430877b0862 0xfbc5b485010515 0x13cc03b877b0a0a)) (q (w 0x29fc2fb450590c2 0x36c464c453f923a 0x217c2578a8110d2 0x219416980d1178e) (w 0x11c43918d908abf 0x34bc5e3447190be 0x147443384710ac3 0x4f441a85f70a32))) (q (q (w 0xec43689910abe 0x117427883ef0a7e 0x2543fd8597000a 0x21942828091011a) (w 0x218428484f300ee 0x11c64328560827b 0xea282c5b70ab1 0x8e441a886d133a)) (q (w 0x21a456484330616 0x219c567853f8ef6 0xbc01880910a0a 0x30e43fd8005005a) (w 0x1dc09e84eb08ba 0x1cf2282c85f0a12 0x142409e84eb0bd2 0x141428e88670a7e)))) (q (q (q (w 0x14016800700ee 0x141642f80910132 0x219c29fc5b71881 0x165c63d84708abf) (w 0x11c62848457165a 0x1424031813d09d9 0x117409e84ea8ac3 0x142428285610ff6)) (q (w 0x25ac5f4450588e2 0xfbc430828b0862 0x1586436877b10be 0x2b2421982390abd) (w 0x1584274890f10d2 0x143bd886d027a 0xc404c80910076 0x165c0ba8161005e))) (q (q (w 0x1424238885f0a0a 0x22c442f413d80ee 0x1bb454589e7094e 0xa3a238c1950cfa) (w 0x35a4005428f8a0e 0x361c436803b1052 0x141643284e909e6 0x20d44368a4f0075)) (q (w 0x11141568827095e 0xfbc3ce802b0a0a 0x24c0028d3d0e36 0x109c05a84310ef6) (w 0x25cc376870908e2 0x65433d867d1182 0x4f43ec802d00ee 0xa3c621886710be))))) (q (q (q (q (w 0x141601780310a7e 0x1b5c1f987730559 0xec653455f8dca 0x279c3758973055a) (w 0x2e3c0ab855f0852 0x209c41a8a4f1092 0x157e3fc885d10c6 0x1c240cb84870a21)) (q (w 0x109437889b10d02 0x13c427583ef09e6 0x2f8c3bd4561888a 0x1e741a1803b0056) (w 0x12bc258848710da 0x10c462689e6890f 0x1e7401580930ef6 0x157c2b08487118e))) (q (q (w 0x5403b8505029a 0x217c09e87d9005a 0x14fc1478c4310ce 0x121e430802f0062) (w 0x1a043768b230331 0x141624887010dfa 0x279c01d84d10169 0x218442f86fd0dda)) (q (w 0x2d2c56b8ab089a3 0x1c9c4368a5510d2 0xfd419484cd0eb2 0xab422284e907de) (w 0x62c41a8a4f09a2 0x219425385050206 0x310c430886710be 0x11140c284ea8317)))) (q (q (q (w 0x2a20c2c4af055a 0x217c0c2886d0706 0x514601886110ce 0x304c049802b0316) (w 0xa3c71681a90fb2 0xbc01380310a7e 0x121c09e8077005a 0xfbc48784e8804f)) (q (w 0x1bb44f38425016a 0x219c42f80270dfa 0x24c0158c4310c2 0xa3c2438e2d1826) (w 0xbc018813d0a7e 0x121c601850100ee 0x5943fd4027827a 0x24745c0414580be))) (q (q (w 0x9c0a28336830b 0x117464887fa828b 0x279a0a2c027028a 0x19f41f986ed07f6) (w 0x300c0a9825d0fde 0x3ec080864d0dca 0x1fe442e81531bd6 0x209a080c7bb0fb2)) (q (w 0x212452888351806 0x13c42228c430202 0x1dc024806100c6 0x14cc242813d0fb2) (w 0x8cc2454049828a 0xfbc43084fb1322 0x117427584f109e6 0x219403b80490ff6)))))))) (q (q (q (q (q (q (q (w 0x1260a2813d004e 0x13cc4308d8710d9 0xfbc3848ba70076 0x212412e87ef1182) (w 0x1f6403b8c431806 0x1fec3dd8533090a 0x53402f87fb02ee 0x4f401381450092)) (q (w 0xac705877a8093 0x1e742138431016a 0x21840a9871b08e2 0x40624285331886) (w 0x279c2ad842708f5 0x81c51986ed0a6e 0x203436d867b0cfa 0x1fe442e86310d12))) (q (q (w 0x40424285331886 0x175c03b87bb1806 0xf1c430813d0fb2 0x121429980270092) (w 0x169c61a40498c46 0x27c178827b1356 0x117453c85f7187e 0x16dc28e8a070ff6)) (q (w 0x9c242804910ce 0xf8c5e34049827a 0x281c5e987fb01a2 0x9c43285b70a3a) (w 0xf12080c04910be 0x9c02f87fb019e 0x12442f84570a0e 0x32e43a941018202)))) (q (q (q (w 0x21b44f188610982 0x1e742fa803b0bf2 0x106c5e581850896 0x18c279809f0ff6) (w 0x4045e38a3109d6 0x12442f850708ae 0x1260138865027a 0xeaa04fce490151)) (q (w 0x23e2054cb9f194a 0x34e422b843f178a 0x14246a18a5a8203 0x29c63c413d82c2) (w 0x62e257848c828b 0x220c4548b39111d 0x9ee64587a28467 0x38a178ce110fcd))) (q (q (w 0xa543aa40e3867a 0xf0e1e18af48653 0x355a1fdc9790919 0x245c38b441b875a) (w 0x112e10f8552887f 0x2b4a238c2210aa5 0x115c28384eb0c6e 0x121e524866e88f7)) (q (w 0x5760ae808d033d 0x91e5c482471731 0x155a245c1131ba5 0x1bea268cc1919da) (w 0x7540ae450595d6 0x155e2858c6682bb 0x22522afc9051819 0x158641d87a313e6))))) (q (q (q (q (w 0x15e63a586e30899 0x25f22d6cb71114d 0x170e0788b0d065a 0x1c1a2f0c103110d) (w 0x16dc65945e58d16 0x111c28a45fb8b32 0xd1c39985e715b6 0x16b21a3c03b06fa)) (q (w 0x34a422084b715ba 0x17641a388ab085e 0x19f446089d90e12 0x33ec45787cb04ba) (w 0x216444e88790076 0x2794417413b8276 0x309c4358335039e 0x27e439e43478982))) (q (q (w 0xd1c4558b8b09e6 0x1eac0e783350982 0xea1a3cc2710d6 0xd1e1a388af1bba) (w 0x224a2d6c509159d 0x13cc5904347868e 0xac449842f0d2e 0x309c4358295068e)) (q (w 0x8dc61145e7905e 0x183656c8d230512 0x18561d984af0921 0x18962d88dd9068d) (w 0x2b8a2f3c5e71156 0x13c427583ef09e6 0x1c244c684e88c57 0x6543e888c107de)))) (q (q (q (w 0xaca31ac62b029a 0xaca331cad904ca 0x245c2f242b380ae 0xd1c01581d715ee) (w 0xf522f2c5e70fd2 0x14321eac5e50c4a 0x100c23483d3007a 0x1d8c5c685c714b2)) (q (w 0x252433188ab086e 0xe3436286c713b2 0x21e42f2878b0526 0xd1c098882f113a) (w 0x309c43589651126 0x18642b5403d87aa 0xf2098c23507a6 0x2f2c5c0423598a2))) (q (q (w 0xf561c6886a868f 0x100e019802d1211 0x224a286c32d060d 0xa9c1ea456b9a52) (w 0x12d467f43d58512 0x15f62be873c896b 0xb1410d80bd0e0d 0xe2c1ae8327108a)) (q (w 0x14e439486c90cae 0xa6414d871f040e 0xf444e8813129a 0xf5401e429b8412) (w 0x315c12f85ca87ab 0x264464a89d11a66 0x227c5e18ad91932 0xec2cf803d0b6a)))))) (q (q (q (q (q (w 0x1f2c22389588b97 0x325427985011126 0xaa4151886b1a66 0xf42e58289054e) (w 0x304070444786aa 0x130412d866502fe 0x1764694859d1bca 0x1b0436386711292)) (q (w 0xe343b1835d09ea 0x1adc1c087cb12b2 0x22ac44e88791236 0x22bc171886b088e) (w 0x369c44983550076 0xa2469984471156 0x23ac11a40c184ca 0xa7c6f140e1908a))) (q (q (w 0x22ba060c03d0182 0xd1418b417f8076 0x17961aa803a84b7 0x16e45548a95110d) (w 0x33043f445e7807a 0x179e01e85b90bce 0x179c33c86b906b9 0x1c1a070c03d01c2)) (q (w 0x1e2c05e82850126 0xa7414c82c50536 0xe2c1c68231065e 0x337c45380c1113a) (w 0x111c45585e5115e 0x147c0f185b901c2 0xf442280a710d6 0xa6e56d8d288533)))) (q (q (q (w 0xcd43d58ceb1126 0x29c43588af063a 0x25346d38e2a858b 0x11ac17385ff0e9a) (w 0x252416286210c3a 0x1b1436388db13b2 0x29c43582990d86 0xd5444e8813108a)) (q (w 0x22ac2f288af19be 0xa6607082bb088e 0x2ac421583cb073d 0x1b2c4a682071c56) (w 0x11ac3a387490e9a 0x2764310861d0aca 0x1b0c36288bd11b6 0x204c193838b0d7e))) (q (q (w 0x337c453889d10f2 0x16c39c42c5915e 0x10ac2cd83f10b82 0x190436a807700de) (w 0x84c1d88683050a 0x14e455885630412 0x1d1c3a486cb040e 0x18742b2846b0e96)) (q (w 0x21e440988db1466 0x16e01e85b9113a 0x2b743e584070305 0x1b542158cfb0b82) (w 0x1cec44e88790762 0xf3c599406f8ce6 0x1bc5588bb5073e 0x1d2436f86cb040e))))) (q (q (q (q (w 0x1594235874b0e8e 0x1bac44e88790c3a 0x1fa41c88dce80df 0xc04142819300ee) (w 0x60e01e853b0412 0x227443c8d5d1125 0xec439d870d115e 0x16e433d86eb0306)) (q (w 0x179466f80e1007a 0x229c22388ab0182 0x11a423681808307 0x22f467d87cb0306) (w 0x16c339806f0ea2 0x337c45788a70182 0xaf422388ab0bca 0x15aa02dc0e1057e))) (q (q (w 0x16c31087591292 0x22ac2f288af19be 0x1ec09d405b888e 0x2a9444987e90a0e) (w 0x1eac0ef81d90f16 0xc7419682ff0726 0xaf4162886b00b6 0x30422388ab06aa)) (q (w 0xa6407085e5115e 0x141c2f0884480b7 0x16a037c03d11d6 0x1dc4228285043a) (w 0x30401e81951552 0x1c2401d829a80b7 0x18f4242805b1182 0x216422388ab1126)))) (q (q (q (w 0xf411b82491b5a 0x34a4257817e80b7 0x2bf403b86b48183 0x172a070c03d032a) (w 0x38446086bf07aa 0x1a04037819281c3 0x304455413b8e2a 0x141c443813b01c2)) (q (w 0x16e449805b1bba 0x10141f984a90bf9 0x10842898515009a 0x197c37687090146) (w 0x1ec679867d1182 0xbb45c0404d8862 0xe0470f88588147 0x224c6ef805b06de))) (q (q (w 0x3734455405b9a66 0x27742df83ef070a 0x224c6ef88eb00de 0x1dc136825f04ca) (w 0xf402d863d1446 0x16e175898e807b 0x8d401e85090fd1 0x7c00083f2807b)) (q (w 0x1da436786dd0772 0x12dc27b8add1002 0x252428a85130bb2 0x1b1436389b113b2) (w 0xae2000c42f0d7e 0x345200fc26506ce 0x1bdc70d406f84ca 0x29c61e83708183))))))) (q (q (q (q (q (q (w 0x9fc0378d0c81c3 0x33ba037c5bb043a 0x16ec13f886504ca 0x4ee0538249043a) (w 0x33c6838a030ff5 0x4ec4c78b8100de 0x1be2dd80a70492 0x270c6bb84991ba1)) (q (w 0xae461a85c9067a 0x263c05385931b0a 0x16ec686821d04fe 0x1fec47a8063011e) (w 0x4ee05388f51872 0x5fe00682a10135 0x30d417b85f51175 0x4ec08d80d302fe))) (q (q (w 0x16ec10e88f504fe 0x263c68680a700de 0xbdc53c88ba8277 0x92c3fd80d31a36) (w 0x1bc432813b0482 0x4ee686898f014e 0x4ec01a853f1175 0x1bc10e80a7131e)) (q (w 0x9fc641823e806b 0x4ee2dd821d014e 0x33461a82691355 0x219428e82cd0276) (w 0x1bc45d8035014e 0xe4201ac0a7103e 0xb3457f406f8abe 0x321a066cd0d1706)))) (q (q (q (w 0x5640c9413b8b6e 0x254c51f830882b3 0xf20bfc2770d36 0x142449041818a7e) (w 0x155c3ca41838f46 0x572109c693143e 0x333c6b0415d825a 0x1c401e4235937a)) (q (w 0x1e54069833680e3 0x72c11a815d027a 0x24840b081a90342 0xe1c1f481830f46) (w 0x24841f481830426 0x1e8c0d483870396 0x60e5e9803c82bb 0x72e0ae837f0f39))) (q (q (w 0x245c50f89ad0f29 0x141c0e589450f0a 0x1dda0e5c7a30352 0x1ec3c6421380f6) (w 0x8fe4d88dc8846b 0x2bc2134c6f10845 0x2242136c61f11a2 0x223c41d87810616)) (q (w 0x158214cc9bb104a 0x301444788910aba 0x3dc421429b912a 0x10c454242b98f52) (w 0xf7c38442bd8766 0x9da162c8e90a2a 0x254c1058d3f0462 0x82e33e869d0cf6))))) (q (q (q (q (w 0x210c3c4807d00c9 0x142c1e281a680cb 0xb9e29888b88463 0xf203cc1b300f1) (w 0x182401e41b38bee 0xbfe49c803c85d7 0xc2a180c9db16c1 0xdcc671430b8866)) (q (w 0x27ba1aec2491732 0x30a40dcc86d0372 0x390c5878289003e 0x228c03b87eb0136) (w 0xd7402f814d0b72 0x145a00fc78d0492 0x5dc38c43678132 0xd9c02f801f0126))) (q (q (w 0xaa4688401f86ba 0x7c1ae82490b72 0xa2415381b886e3 0xdc43c68e43161e) (w 0x5342dc8077003e 0xd741b387eb0492 0x6e6592803c803f 0x37921b3c3dd0079)) (q (w 0x21c0c780df1b36 0x2e8405a844886e3 0x3a4079879d16ee 0x219442e87f90bae) (w 0x21221c3c50710be 0x54c3bd80b5184a 0xe1c5558343150a 0x217c3dd8c430092)))) (q (q (q (w 0x300c3ec850710c2 0x31e401a8867000a 0x1e741a2899a870f 0x129c25784b110da) (w 0x141c430885f070e 0xd0c02588668727 0x141c42f88350206 0x1dec6d18c34873f)) (q (w 0x14a431e8049073e 0x21b43ce802b073f 0x218425384af0962 0x141c42f83931806) (w 0xa2402643b98fb2 0x368c55782830ef6 0x2e8461a80b50482 0x2194431885d0c7a))) (q (q (w 0x54c0518848809b 0x182c1d540a3829a 0x2d4222843b14f2 0x2abc535877b1886) (w 0x13405185231556 0x217c6cd804910ca 0x109c30642838a0e 0x1c2443385150a3a)) (q (w 0x1e7446088691b1e 0xac6108da911e2 0x40c1dc8283000a 0x300c4308393106a) (w 0x141c42f87bb0fb2 0x16845a388668507 0x23c43ce88691b1e 0x217c3ec80050056)))))) (q (q (q (q (q (w 0x4ba1c9c50710c2 0x2abc3bd80b50552 0xe4c02680a30a46 0x40c02483f51b36) (w 0x217c3dd8387106a 0x1f6428388610506 0x2e844e5404d9806 0xe7c0a583450c5a)) (q (w 0x219431e804907ea 0x1e7401585290742 0x129c25784b110da 0x1f646018861009a) (w 0x136141850710be 0x1c5414286811b3d 0x18f44788d29000a 0x5743ce40a38206))) (q (q (w 0x18f41508ce0825f 0xa0e31e895c8297 0xe1e42b8ab110a9 0x1de2151c2a319d1) (w 0xe4e30d807d03b6 0x1faa1cfc9ab0079 0x115c01e43a18c66 0xb36166803c8773)) (q (w 0xf2169c2d30079 0x17cc01e43c58c0a 0xf3e2f8803c8797 0xf21eac5f50079) (w 0x247401e43dd8a3a 0xfc62f5803c87d3 0xf2202c5ef0079 0x175c16f44078bd2)))) (q (q (q (w 0x10ae300803c85bf 0xf221dc6070079 0x175c22f444788aa 0x115e22e803c88ab) (w 0xf222dc45b0079 0xb6c01e42d785ae 0xb6616c803c85b7 0x280222eca310079)) (q (w 0x175c28f445f8bae 0x11b6539803c88d7 0xf224cca610079 0x2b2c01e451791ca) (w 0x147e46f803c8a3b 0xf2294c7b30079 0x2d1c01e422d845a 0x157e458803c8a7f))) (q (q (w 0x2ae220bc4170079 0x27dc01e45618bae 0x1596563803c8ac7 0xf22b5ca290079) (w 0x175c4a1459b97aa 0x1706603803c8b43 0xf22e4c5d71589 0x26a401e45cb975a)) (q (w 0x179655e803c8bc3 0xf206ec0dd0079 0x340401e45e795a6 0x1316262803c8bd3) (w 0xf22f5cb4d0079 0x20a401e45ef9aaa 0x17ce5e6803c8be3 0xf22facd170079))))) (q (q (q (q (w 0x120401e45f795a2 0x17f669c803c8903 0x2a6a2ffcbc70079 0x266c01e46018bae) (w 0x181e541803c8c0b 0xf2304cb4f0079 0x2ba401e404b8096 0x1836398803c8c17)) (q (w 0x184a265c4cb0079 0x29e401e46138bae 0x1876666803c8c33 0xf2312c9cd0079) (w 0x10d401e462d998a 0xa36146803c886b 0x2542319c5d71655 0x175c48046578bae))) (q (q (w 0x198e5cd803c8cbf 0x24b2332c5d715b5 0x21cc01e466f8bae 0x19ce481803c8ce3) (w 0xf233cc5d70dd1 0x293401e40b98172 0x1a5e6c9803c8d0b 0xf234dca510079)) (q (w 0x26e401e46af9c6a 0x1ad6622803c8d67 0x368217dc2fb0079 0x2c0401e46b78bae) (w 0x1b064ce803c8d73 0xf2365c5d70e15 0x135401e454d8a9a 0x1b3e6e1803c89ab)))) (q (q (q (w 0x11da36bc99f0079 0x175c02e44778bae 0x1b76724803c80bb 0xf211dc23b0079) (w 0x2ec01e42cb8596 0xabe157803c8177 0xf236fc5d71cbd 0xf8c01e43e787ce)) (q (w 0x2a6054803c87c7 0xf2024c0490079 0x27c01e4487890e 0x6160c2803c813f) (w 0xf2371cb1b0079 0x40401e46e994ba 0x1bee2eb8b448203 0xffa23dc47b0079))) (q (q (w 0x9c01e43ff8bae 0xa3e147803c804f 0xf2066c0cd0079 0x2ddc01e413b8276) (w 0x136026803c8baf 0x242a01ec1fd0079 0x56c14541fd84ae 0x142c0ba8c6c82b7)) (q (w 0x1c2e0f886ca8e0f 0x1c5e12486cb0309 0x11fc0c382f901cd 0x36e24f80db027e) (w 0x18fc13e8c73188d 0xb6c22d80da81cf 0x36e285811d17c2 0x39a09fcc6f1309))))))))) (q (q (q (q (q (q (q (q (w 0x142c08e81a70e0e 0x39e383813f02ea 0x317423586390871 0x1c1c28581851346) (w 0x39c17e871702ea 0x91a073c1750e0e 0x17241dc8db90b72 0x39e0ba80e70832)) (q (w 0x2f0209fc2a1001d 0x35f20c3c16f08b2 0x16e400380970496 0x9f64c08198848f) (w 0x2a8216dca1f0985 0xdac41a4419885e 0x11fe283856088b7 0x130e3178dd51065))) (q (q (w 0x17266d584b11511 0x102c11d8a550879 0x20ea205c6730bfa 0x32d221ec7b70386) (w 0xdf45d98baf06f2 0x1c1e0d8883a8bfb 0x1c5e1c183811691 0x1c1c41a85fd0fa9)) (q (w 0x17f638b87b716fa 0x10f62fe843d0f31 0xdfc41a81cf1075 0x10f621e85fd0f32) (w 0xdfc41a81d11075 0x1ddc5c3843d0eee 0x16c470c443d887a 0x16ac12f839f04ca)))) (q (q (q (w 0x15cc5b585d48bfb 0x10ac27f82651056 0x16ac10185fd0dba 0x17f61b9803a8bab) (w 0x151236ec1c9109d 0x17f41b9846b1746 0x2c0c60147078baa 0x14246bb47178516)) (q (w 0x5244f18cac8e37 0x318c4c1801b1422 0x126c2298077008e 0xe1438d82811772) (w 0xbf410083510e2e 0x15c1c1837306fa 0x16442a1854107fe 0x120c2fc85cf04be))) (q (q (w 0x2cfc31983ab08f2 0x1c1c2d985ab0afa 0x17542fe82650406 0x36a40158cac808f) (w 0x17e422981030c7e 0x80c38385b30afa 0x11c00285fd04ca 0xbf400d8cc106fa)) (q (w 0x126a023c7070b66 0x18bc70a40578a0e 0x3304601414985fa 0x11e402b8149008e) (w 0xffc2a0857d0756 0x16cc59f85cf0b22 0xe0c132825f0e0e 0xdf42fe863306e6))))) (q (q (q (q (w 0x11e2d582030baa 0x52643683b50f99 0x1ee212fc3d910d9 0x2cea140c8490dba) (w 0xf945aa4351967a 0x256c0dd8012870b 0xed608b895a8027 0x1fea1ecc1890e7d)) (q (w 0x142c2ab8693143e 0xfe60e783f888a7 0x4bc1fc8cd110c1 0x1ee223cc50107f3) (w 0x70c1b584838c5e 0x11e224dc4790a02 0x256a155c49b0556 0x142c50f8917135a))) (q (q (w 0xaac1b582e08937 0x6fc3e042ab88f2 0x11e63c287810f46 0xdf409c81c70dcd) (w 0xdac0d882188a83 0xdac32b836b0906 0x7243e344839806 0x37122a1c88f10ce)) (q (w 0x24540f2459185e6 0x253c1f78bfd08ee 0x2194365823714be 0x9c28481750342) (w 0x2b24018802d00ee 0x10cc61c881f0b7a 0xc62013c0910ef6 0xb401780270b22)))) (q (q (q (w 0x384337869a804f 0x182a018cc3d028a 0x30f403080630d96 0x1fec03180610062) (w 0x10ce61c881f004e 0x1b2c5e7869710d9 0x142c2ae80e906ca 0x83c42f8d7902fe)) (q (w 0x20d421988670616 0x1843bd8ac90062 0x1fec61e808d00c6 0x16f461c881f004e) (w 0x17e42f3402780ee 0x210455888ed0a32 0x20fc2af80b9075a 0xdac06884868063))) (q (q (w 0x278c47685f907aa 0x2a44708841141a 0x28dc1db88430062 0x264427d84ff0772) (w 0x236c38488bd107e 0x10f427985110e1a 0x119c1564031908e 0x1864bc842f0a92)) (q (w 0x60c33880d10bfd 0xd840c140638b36 0x141c41f806309d6 0x8bc51b40b98772) (w 0x20ec28884ff0e2a 0x172c3ea80dd094e 0x141c21e817902ea 0x13cc41f80630772)))))) (q (q (q (q (q (w 0x2e605c847b029a 0x20ec550842f1749 0x10f425283ad07ea 0xfbc1dc8507107e) (w 0x5fe06e84a70ce6 0x20fc1fa8d291749 0x20ec06e84a70ce6 0x1f540c988c10e12)) (q (w 0x5fc074843d0246 0x141c1dc84eb029a 0xf6c23e895682ff 0x35425286e907aa) (w 0x19c0bf8985019e 0x141c41f867309d6 0x20fc4c880678772 0x129c018883a82ff))) (q (q (w 0x141c033817f098e 0x5fe5478cb68063 0x1c2449981dd1075 0x1f543db8a8f1182) (w 0x29140b980bb1066 0x13cc21e80cf130a 0x1ba407480dd00ce 0x2e41ee85051246)) (q (w 0x7761dc85070062 0x21c040864d0971 0x107c21285110852 0x19f446086ed0e12) (w 0x6140bf8832845f 0x20f41178da91036 0x13cc21e88370fe2 0x157c07483ad00ce)))) (q (q (q (w 0x4343cc80bd07de 0x2e40fa811d0faa 0x1ba40ee845d07ee 0x20ec01880dd0a0e) (w 0x19e01d89928063 0xecc045883b15ce 0x16e442088431036 0x6c21e85b70b62)) (q (w 0x1fc403384488173 0xc400d843d106e 0x264c1fd417f885e 0x113422080710e12) (w 0x1bdc1f9839d07fa 0x108c5a980550dca 0x10f441b87f1116e 0xf7421780310036))) (q (q (w 0x1c240338d2883bb 0x5fc42081dd1362 0xeaa033c031087a 0x2c642cf822d06a2) (w 0x77641f817f87ba 0x24fa117c4650559 0x167c2fb842b083a 0x20d4057881a8617)) (q (w 0x1ddc14482b10552 0x1124213843115b2 0x774420830b1326 0x20dc3f880671086) (w 0x2e4419883f087a 0x20ec018801b01f6 0xf2c22b8a4880cf 0x10bc56f85f90c32))))) (q (q (q (q (w 0x210c02588471076 0x156c1ee8489087a 0x6c1d988410a3e 0x12e03383ad0062) (w 0xb9c0048c8f0445 0x111c29486190be6 0x12c58c856f0756 0xecc42083dd0a3e)) (q (w 0x6c41f8067075a 0x2102025c0310172 0x6c41f83b302fe 0x3512033c0310172) (w 0x32f44ad40af8d92 0x302204bc0970132 0x2e610e8c310c7a 0x2f6a0b3c1670ff5))) (q (q (w 0x14ac63f41dd8496 0xd4663c80348563 0x2e2188c3110f01 0x1205cc63d0562) (w 0x5cc3fb42b1897e 0x95c11e436182de 0xf6e28489a0873b 0x1bcc2798d4f0f89)) (q (w 0x80c1028c3512e2 0x10e40028295111a 0x30d4297852b06aa 0xfee44d8203040a) (w 0x1f8c1f78bfd0f89 0xecc0ce8c930392 0x11142f2842f1a62 0x179c6dc86a50ace)))) (q (q (q (w 0x14ac1fd803b0dbe 0x30d42968531074a 0x226c4468203040a 0x1cf426c8ace874b) (w 0x14ac10285b104c6 0x36e21d2c3a50a62 0x347c10286d714ee 0x80c1d280a706d6)) (q (w 0xd244ad4203840a 0xd264bd8620840b 0x123a1a9c2f306a5 0x4c37a43a5932a) (w 0x7600e87d88027 0xfee3eb81b70f35 0x153c35682bb0795 0xcda20ec209075a))) (q (q (w 0xdec61844338772 0x3202226c2030b6a 0xeaa23dc20313b6 0x80c47043ab8406) (w 0x1226101899088fb 0x4225cc2031229 0x80c00740118406 0x2e101800a801f)) (q (w 0x276a25fc2031055 0x80c20b44c78406 0x13ee1018502882f 0x1592266c2030999) (w 0x80c5a044ff8406 0x1416101874e8a07 0x285228fc2030b81 0x80c5dc45298406))))))) (q (q (q (q (q (q (w 0x14b61018c308a57 0x3412297c20319dd 0x80c51b45318406 0x153e1018b9c8a93) (w 0x17da2afc2031a05 0x80c2ff45658406 0x16461018dc08adf 0x199a2cdc20312bd)) (q (w 0x80c68d45ab8406 0x32e10180ca8b83 0x2bca20ac2030829 0x80c5d045cf8406) (w 0x179610189968bab 0x37e22f3c203198d 0x80c67045f78406 0x199e1018dba8bff))) (q (q (w 0x38ba337c2031831 0x80c6db46718406 0x2a610180a88d4b 0x15f2268c20309a1) (w 0x80c1ff457d8406 0x52e101814a87ff 0xc02066c2030199 0x80c09f43018406)) (q (w 0x61e1018186827f 0x18a205c2030815 0x80c0bf40638406 0x80e101830a82ff) (w 0x3372185c0f70a19 0xf52286c78100f6 0x230c54746ad8bf2 0x1b5e0d78103193e)))) (q (q (q (w 0x100409a83d1026d 0x32546468ad887a3 0x144421388fd09e6 0x1eba36ec4af0a2a) (w 0xcfe100833f0a62 0x1b7e43781030aa9 0xf52372c1bd10e1 0x12bc43846f38c6e)) (q (w 0xddc153844c8def 0x1752226c1bd10ba 0x21bc41380770702 0xe641ca844d0a0e) (w 0x37a4425444d90e2 0x1df434082a9151e 0x363403b807b0e02 0xe641ca8103104e))) (q (q (w 0x1754283886e8bab 0x21c422687bd0362 0x34ec6a9879e889b 0x1134410802b0116) (w 0x2b3c1cb839510e2 0x11342d687da889b 0xa9c1c7885c889b 0x109c2ad85d30512)) (q (w 0x1c243a885150c42 0x123438089790d92 0x174e1cc8395095e 0x23fc20f8a430a6d) (w 0x15542eac6fd0dda 0x1c1e1cd8397072a 0xe6c1cb83950ba9 0x1c5e01d887a8bab))))) (q (q (q (q (w 0x27fa0ffcb3d03fd 0x34ea38dc39b072a 0x1c864d88397072a 0x21dc14a86e50719) (w 0x208439086bf089a 0x9da372c85d0fb6 0x1ca44c3888113fa 0x2dc443a820f0e36)) (q (w 0xa54372850902ea 0x2084226887710ba 0x1c863648cfc8dcb 0x1bbc391c8b710e1) (w 0x1c6c398c7270e5f 0x1c8e37687228e37 0x21d2372c36b0dc9 0xe5403183dd0e36))) (q (q (w 0x21dc41082fd072e 0x212c31786e5089a 0x1bdc246471b8dca 0x1bde4378399072a) (w 0x1bdc391c7230df9 0xe5438d803b10f6 0x1b942268877072e 0xe641ca818a8dcb)) (q (w 0x21ec3988ab08317 0xe6c1cb83950076 0x1bde226887710ea 0x1b9238dc5b91529) (w 0x2b82398c50718a2 0x1ef445b842f0392 0xe54279850110e2 0xe543974735872e)))) (q (q (q (w 0x1cbe2268877072e 0x26435e816d0309 0x25cc36f87db048e 0x242403b84250dd6) (w 0x1bdc37282fd072e 0x1c9c29e82090e62 0x21d41ca839b0e5e 0x2f8c00886bc82db)) (q (w 0x16641b7834f0efa 0x10e40f185b918aa 0xdac42e816d08d6 0x1c9c3a0853d0412) (w 0xe5443a86f70e5e 0x1b9422688770736 0x1f6c39186de82db 0x21dc1cb83950562))) (q (q (w 0x1b940b6826f089a 0x1b940b685bb152a 0x6161fa849482db 0x1e7c43d80e904b5) (w 0x25cc25884af0aaa 0x22dc21786eb1926 0x20dc1cc8397072a 0x20dc16b886f02da)) (q (w 0x1c5a158c87102da 0xe542178c93095e 0x21c41588399072e 0x27a158c87710de) (w 0x29c42e84170e6a 0x21dc158816d106e 0x17d41fb860a813f 0x2b341ee84350d7a)))))) (q (q (q (q (q (w 0x27c43d8ab110ea 0xe5445b86eb1466 0x5b441b839b072e 0xee4283887710e2) (w 0xac6399809f8562 0x27a1a7c50914cd 0x2b3c04f444d8b5a 0x168e2d18d6a892b)) (q (w 0x18f42d185c10f86 0x1e7c079830c8b47 0xe5c1ca88210056 0x21d42ea82ac8b5b) (w 0xe642b1803d094e 0xac4437816d106e 0xf7449a403d813e 0x243416c86bc8ac7))) (q (q (w 0x3a43cf834504b6 0x175424685550962 0x158c2d1887507ee 0x16b41cc8395007a) (w 0x29c42e81bd092a 0x27c438816d106e 0xac4437844d0fb6 0x12562da85d2807b)) (q (w 0xc7406685d510e9 0x62c0de809f092a 0x11343ed82b110de 0x20dc053885d10e2) (w 0x34ec410409f82da 0x62c37e86ed013e 0xac44378397072a 0x27e438844d0fb6)))) (q (q (q (w 0xf604f803d10f5 0xa740528133071d 0x5b441b80a710ba 0x109437886610d92) (w 0x125a04fc397072a 0x20dc04f88770ffa 0x129c57c850b02da 0x10c45b48aa109e6)) (q (w 0x1e7c0d481d50efa 0x247c4f081a100ee 0x4942858397072a 0x27e0b0816d106e) (w 0x1094052c07714b5 0x1bf43be86ed03aa 0xe54649848d0862 0x27c4378399072e))) (q (q (w 0x4ce08886a8819b 0x20dc06684b10f3e 0x21c404f886f02da 0x10645678876813f) (w 0x7241cb83950a12 0x5b441b80a710ba 0x14142358c16819b 0x20dc164803d03d6)) (q (w 0xd3c494418b82da 0x14f4289887509e6 0x1bac4d88a330e12 0x62c43b88b7085e) (w 0x20dc1cd8397072a 0x82401d89d702da 0x4441a2825b0632 0x12bc258887b0f3e))))) (q (q (q (q (w 0x21740e480cd094e 0x3360b68837014e 0x28b445b865d0ef9 0x247c410887718ea) (w 0x5d416a80e7159e 0xe5c1ca862f1096 0x20dc01e80a710ba 0x334437850b02da)) (q (w 0x27e438809f0f7a 0x289c1b783730b81 0x27c01e862f1096 0x21d42838706813f) (w 0x25cc2838554819b 0x33443b88b70dd6 0x3364388397072a 0x18bc42588070bcd))) (q (q (w 0x3a401e816d106e 0x33601e846b019a 0x6f428385ad10dd 0x29c42e809f0fb6) (w 0x62e438816d106e 0x78c20182910d79 0x18bc425830d1042 0x6f41cb839501d2)) (q (w 0x29c42e809f0fb6 0x11ac438816d106e 0xa5443b41c9807a 0x1bc456781eb818a) (w 0x3144410808b1a76 0x1f6c0de8397072a 0x20dc053885d013e 0x724066887102da)))) (q (q (q (w 0xe3c6ba8196819b 0x1df20e4c6c90d02 0x10c403b88771752 0xe5420f8425116e) (w 0xa243af4291872e 0x924148827f0de2 0x27c3ed81bd043a 0x16dc43880a710ba)) (q (w 0xf4317884b019a 0x7aa01ec16d106e 0x22c3fe86f101d2 0x20840c58d3b061a) (w 0x1f6c0de80cd007a 0xe5c1ca8871013e 0x5b441b80a710ba 0xba40bb81ee807b))) (q (q (w 0x35b204fc21b03c6 0x10bc5a5861516a6 0x19dc3a882190cca 0xb8c39388bd0dde) (w 0x157468f83b30a76 0x17345498c570cea 0x1fd43fb803b017a 0x18bc104821b013e)) (q (w 0xf4299846b03c6 0x6742ed8ade819b 0x142432b81bd02db 0x864332842f02d2) (w 0x29c42485330b7a 0xec549855d0c5e 0x18bc3fb85cd0cea 0x15740b6418b8a66)))))))) (q (q (q (q (q (q (w 0x31ac52d416d885e 0x6f40e882810cae 0x864332816d0352 0xec549862f1092) (w 0x1c6c05380090cea 0x14cc23581e30316 0x300c6fb87de8317 0x24c04a83b305d2)) (q (w 0x171421789bb10fa 0x16641f780770512 0x2a54484837504fe 0x62c124843918fa) (w 0x16f42dc81e3019a 0x336053853308d6 0x2d2060c64d0181 0xaf4542877b1752))) (q (q (w 0x3ba0c5c8671886 0x52a075c03d01d6 0x3be03b83391732 0x334c72b86930ff5) (w 0x9fe2f285d083d7 0x334148ce0f10ad 0x1642158c9ed0c5e 0x41c1d584890c22)) (q (w 0xa8c2cf86330ffa 0xdbc2c84107843a 0x25ba151c59f06e6 0x1602164c1b5064a) (w 0xb563a985110bba 0xb8e19680f1036e 0x69a174c17516f5 0x5d409181a78122)))) (q (q (q (w 0xe562838c0a8673 0x15141ff84e708d5 0x24421cbc03b0a0e 0x2a4c10c82810002) (w 0x18bc3dc88510076 0x2bdc71f803d0286 0x282c03e81430ef2 0x121400283970726)) (q (w 0xe541b08e270076 0x1dc0d2862f1342 0x394c17043938a0e 0x87c52b839793da) (w 0xa2414e82850ef2 0x16e40a18e15071e 0x1ee4000865f1bc2 0x121431788511c4e))) (q (q (w 0xa1601e803b1526 0xa1462e8bbb072d 0x197c6f0803b1526 0x2684317884f0a0e) (w 0xa1628381a50352 0xe4c1428acf10ad 0x18bc4d0839506c2 0x5ea142c0770a0e)) (q (w 0x15220bdc4ed174e 0x186c002438f89ba 0xa141c9c71b0c5e 0xe5e04586f4872b) (w 0x131c25f84a3077a 0x268c1b7863b0c26 0x18fc1c780050afe 0xe54142850718a2))))) (q (q (q (q (w 0xdac0f0438f87ea 0x2ce03b89310166 0x11aa1ccc08b11f5 0x24245ed8c7d043e) (w 0x113c294439b8b72 0x10405943bd8756 0xef449889251c2e 0xe6c00282850ac2)) (q (w 0xe3c67a8077142e 0x141cb8507072a 0xe541c78a170736 0x10603b8507050a) (w 0xb8a1c7c1750e15 0x13cc10c82e38982 0x13ac6f087d705c2 0x33c08f811d021a))) (q (q (w 0xec54987f708b2 0xd9208fc5070c5e 0x5dc50b80d10b16 0x1bd4637838e872b) (w 0x16e4002808b072a 0x104283811f152a 0x83c1b58710823f 0x261c04587e70fca)) (q (w 0x2cc21385130e2a 0x13b427984831c9e 0x1b2c11b858b19ea 0x369408b80290012) (w 0x49c0918403000a 0x16dc2d88041023e 0x2c2059c5070ac2 0x24c403b81e1056a)))) (q (q (q (w 0x5ac1b9836b00ea 0x141c2d885610166 0x100c00281170052 0x2a54020811f0246) (w 0x193416185c28053 0xb8a058c03d01be 0x2c4427803d1bca 0x297c04083ab0792)) (q (w 0x1f5c17087b90752 0x21447138c631bc2 0xa401d8a930fea 0x540938123022e) (w 0x141c3178041023e 0x8641af82d48053 0x13cc1558de1065a 0xd3c48f80e905c2))) (q (q (w 0xe4c0b982850226 0x1dc317803b1526 0x18e430040418052 0x104058c24d16e6) (w 0xa6283802907ee 0x9245118b990bfd 0x14435340418b72 0x2aa450883091a7e)) (q (w 0x14601e86810d56 0x2ce07483191365 0x47e0e888d51719 0xf7435a89e90795) (w 0xc1418382bb0412 0x2a20f0c95311b6 0xf7428386e914fa 0x2b3c27f40a98b6e)))))) (q (q (q (w 0xf9c0c0822100e2 0xf7428380070782 0x2240418640850b 0x7545ab42b5807a) (w 0xb0e1f78baa83ab 0x130472985471035 0xa7403742d58aba 0xcfe19f800a80df)) (q (w 0x39021afc2eb0c31 0x202a132c63d04ca 0xe3e0f381ed0bda 0x1e43ef8bd70edd) (w 0x1401589310d9a 0x1e628386750a12 0x1ec144880507c1 0xe4e28487810fbe))) (q (q (w 0x18f42cf817f13a1 0x17ac16981ee872b 0x112c2ac81e304c6 0x8cc1d683ef07ba) (w 0x26ec207850d0a96 0x8641c983951122 0x19f446086ed0e12 0xec0a9807b15fa)) (q (w 0x1f7c42787c10f02 0x6b428386750c7a 0xb9a1c9c02b0a12 0x115c1e781b318ae) (w 0x112c0f1855303de 0x2a2a173c63d07ba 0xe5e45489d3095e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6510953098417537457938056631025693),(2,1425454),(5,12081004679),(7,12081004683),(8,12081004691),(9,5829828732011913723937),(13,14362787926),(14,614076294640216613692354863168),(15,1116995523670302840),(16,1022662087549966119252370128927),(17,87421510402190),(18,14362001441),(19,58035339139938382456430656),(20,14429347855),(21,14966702233),(24,118209714733110),(26,127005874454574),(29,2039994),(30,67),(32,102816082509966),(33,65289410679054060817121415),(35,16174653495),(36,105562713768000),(37,6863008513227921547287),(38,8228112634874803667008),(39,19647110820264355939172366),(40,71946777681972486200700469567958466566),(41,1433759),(43,118761685926086),(45,8523229028602338467990),(46,122059549524083),(48,68623768606604394096035633998932230178),(49,1017931725769457778),(50,4868347812305910135883642096189487),(51,72844643640294636838633503),(52,1121499123834839191),(54,103371643899066700337438802),(55,4169432573506874384398),(56,136904365752434),(57,15237537589268316872726),(60,6775032978843591872578874906902560),(75,7084337941660231131169),(79,1017916332405285031),(80,15237276345301798739990),(81,37055800497625021427403315961544310815),(82,87971601817615),(83,1581239),(84,127008022642802),(87,1950120765420855328),(88,999910180501151859),(89,7896035217149193814039),(90,1080969470195408960),(91,58035339139943329654644769),(92,69823694294472646951567535),(93,118208037216370),(95,708186330525489717430808944659),(96,56826809229922695329688857869463666694),(98,1072111387911702669827462397966),(101,136905574195431),(102,824254946794676327),(109,7932942212246935855218),(110,118761685311602),(111,123615100178952994481725446),(112,7932942225441410826304),(113,55315034689386229911437448),(114,534854175943384603354314457224),(115,118210050777247),(117,15089589791725851959306),(118,13097638680886774136866),(119,552177781260472708926049345551),(122,1080966171660525626),(124,16175038581),(128,999917328803168370),(131,9150670555076009255027),(143,34155733486830477442940945),(150,963870386017198219),(151,105563317084184),(152,277330306792439746886575341625),(153,100615985537177),(156,98967590404112),(157,1040449172807925874),(158,87971601817735),(159,810745251450986635),(160,8006751720834031911056),(161,105565599457344),(162,122607827943471),(163,6862891410292029530143),(164,1116998271174115361),(165,8228058602125911007374),(172,3189124992620875076991142087282901425968005126),(173,7084265881867237064737),(174,83567246057496),(175,710614156725252678529719926816),(177,58035339135439730027274273),(179,58034195383254618657792033),(180,74962256289212361784475745),(182,299616250293804031866558930976),(184,102816283877515),(189,67103500465833741313605770),(191,132507124949106),(192,127006881923186),(193,124259243802738),(194,8781668105313957822602),(195,1040449722094108819),(197,21742401732308623035995970852385151286266600620054),(200,255042247670697459528776204305),(206,34155954870290006558785568),(209,8191142586633432547473),(211,8191070525740255682695),(213,10551929455767118389273),(214,86871888756769),(217,124258908258418),(220,842266599142613106),(228,8782872670736502354517274006904854),(229,118207700803608),(230,105563317993505),(233,87421711753358),(234,67101249760374973569048718),(238,8781438403038579638406),(240,127247965455200005283831830),(241,15168037003),(245,67102467362582377184501824),(247,91819019944070),(248,94018043199622),(249,74960485190077466081837190),(250,124804368777350),(251,4169450606599229636640),(252,12618090908758831423510),(253,72544330691844183495590027),(254,91277921235013572783104045),(255,74962293218737005958660295),(257,16712081522),(258,7084261373319203307553),(259,23757471843),(261,86743637538542289527496718),(262,11437526317883373985814),(264,132506319282315),(265,819734300642762767),(266,10846928735012546469894),(267,9150296712868308394014),(268,12483190880),(273,71939609680754869359984774),(274,126456052433063),(275,126455515504774),(276,126456052375686),(277,1957934),(278,15839436914),(279,12618036868312149450837),(280,8486470663285670887574),(281,106394622747093496196890656),(282,1116971880478400527),(284,36574175471421786637598734),(285,120960776331378),(286,1342104577746755594),(287,1860030631267131423),(291,1035927981598695563),(295,103371643899063401802555474),(298,36574175471427282584993817),(300,8191183131674529751187),(301,1121496924475826326),(302,10551803340134145040398),(303,1116998270368808993),(304,127004196691998),(305,130857051963572),(306,1035950522056958125),(307,8855279415932480438384),(308,237499880882190),(309,100948995705517228201410630),(310,299616551602849651702133833759),(312,1035914781552861214),(313,11142342363015744405542),(317,3083225875400515832252913238269984),(318,16624574865262352122691598),(319,8892402629995918655633),(320,864793393505976353),(321,8523400165387843002538),(322,127008022519922),(325,105563586428961),(326,118211795632242),(327,118207097659506),(328,16107044922),(332,72544035498902456233623639),(333,614090803521047506708350033967),(337,16175063227),(341,121506236358689),(342,1540287703315832914),(343,69520134538887693346193522),(344,8855473085561743728755),(345,8892402614601413673104),(346,1751926095852224527),(347,102264246001680),(348,8855256894083166822423),(350,31133418919791599013773329),(353,7489814991473813487630),(354,20106906153538239719257918478580187158),(355,11289920815357093109778),(356,19647073922275907427573782),(357,6862796847897752903769),(358,100617462112370),(360,711654513232322590),(361,99517816004722),(362,3691829387572450800921345603608593),(363,102816619585650),(364,100617327632498),(365,549710363109187390622621900896),(366,837769598330101906),(367,819754100241612915),(368,102264782872600),(369,36574249231379230812790809),(371,9150666051479066239090),(372,8191322745461934243975),(373,16443154546),(375,9150621010532305518689),(376,1080950779504238625),(378,11437373171306787553299),(381,14094344306),(383,136903291977842),(384,1121514518406955189),(385,31435871731103500308176927),(389,11437526309087280939033),(390,2730433400723600564246),(392,684626314170916880),(393,711654509541597217),(404,279805884528870633537433624608),(408,8781690634857973473415),(411,122059884830874),(412,8191322745461934268551),(413,12953305118),(415,1121499123834781831),(416,100617461899411),(417,31133418915257762749530129),(419,6899870498174692049030),(420,1544801199621603384),(422,8855148809891133005857),(423,14765252747),(424,1040454122355482688),(425,136352328261784),(430,1116995523670392952),(431,127007687352434),(432,837756952268292154),(435,1035946121862733938),(436,8855301930079440609313),(438,34154552733070276901994527),(440,136129065544303792145280353598866085601295),(450,1085473625552044204),(451,886437612163849164542370693178),(455,196828017123363),(456,1504264402646474766),(457,8228085612177326735456),(458,1117025213705748594),(459,2765605495303120441921609823886758133046173710),(460,41210936217137444710276021427191939087),(462,1342132616232787978),(463,129757875617906),(464,9150296712870456139806),(466,240186967199498103152007438358),(467,708176664100139236426242064415),(469,14228750536),(471,108203325476538537428312111),(474,7932789085461021802592),(475,1085489570417098953),(476,14430134386),(479,16624574905800796888285198),(481,64683139704580399499051033),(482,136905640812658),(486,7627032798534148470356282938957846),(487,134155586912370),(488,209530010150096005081521412084636491548285924710367238),(490,134154512908402),(491,931039717331005828323848421448),(492,85772107784223),(493,102815008735374),(494,15504007282),(495,1022573837773095336522956595222),(497,127003996086386),(498,1859777),(500,842271545871089778),(504,134705409581170),(505,181424519471114),(508,105563586494497),(509,6862900447730471485473),(513,102816082485383),(514,124808731189362),(515,134705409843314),(516,1071983720075436198),(517,120960709173362),(518,136349643120727),(520,7564079388915934544008),(521,1085488468690567222),(522,1532043),(523,136903762042994),(524,4169401058205691854880),(525,12618469216075332902937),(526,4949479931739378680936744920473622),(533,16712114290),(537,999917325313589362),(538,124257096065138),(541,16443416690),(542,12214255649),(543,48362899551842422576168988),(544,1585329197751697440),(545,8892141388778314014750),(547,14295916658),(548,18943588268311194510422005429968306199),(549,74962256325246109491781767),(552,136354273886236),(553,64986847074673984699244608),(554,963886882650996851),(555,14161174642),(557,102816551534646),(558,118211057238130),(559,1103499570611110003),(565,15436898419),(566,1017928977057505394),(567,5571209470626490474510),(568,74962256325246109491847303),(569,849263441162063704976221536281),(571,8191318250108308570227),(572,85772108693537),(573,5050869701674220000036587079663762),(574,119311441690777),(575,118211258835059),(576,128107534303346),(579,8154406738768166010994),(580,1810632),(581,8191322748760469225625),(588,1017935575871864946),(589,968361891486376032),(590,1540347076943732806),(592,1286240),(602,12618117929805699014681),(604,8191322754810400415879),(605,87421443268750),(607,136905037021384),(609,12214755382),(610,842274297670320242),(611,136903762043084),(613,15168086130),(614,136903761952921),(616,1121528813870022828),(618,14295646322),(623,175934276116512),(637,14832697501),(638,1004414329884655786),(641,968386083359547545),(642,12081062060),(651,842273745968128114),(653,96768768483467),(654,136905037152370),(655,999911280885317746),(656,10551974491763392094230),(657,436897544447148049),(660,122059885199560),(661,122059885183130),(662,1071955679173271724),(663,102816619585708),(664,6899911046515666509959),(671,129757875880050),(672,7121253946156385050657),(673,1035933477881298977),(674,132506319274158),(678,1076463127560872050),(679,824256599820517514),(680,4827785482278861670450123736801302),(683,968361891486474387),(687,842274297670369430),(690,136905036988530),(691,1117010367413059673),(692,157784281120800),(693,999920074092601458),(695,118207835979890),(698,136355549880550),(699,1121528264047124661),(700,4317051569790614134802),(701,51683349887643250088689678),(702,134156593774768),(711,36574175471417937675730958),(712,129757338828972),(714,842273747645841542),(715,864778550032515136),(717,1532058),(718,4021809089018348453932),(720,6863013045421294633075),(724,13208337187767973240879),(725,1085490119702904977),(727,113643491624268673533354039),(735,8781686107067412504746),(736,12081004715),(737,36572035410387666330664985),(740,29319661219437393809235993),(741,68311208710241123220471862),(743,9150670557827942711496),(747,824258247879999602),(748,1585333595798052896),(751,93696068076206599713513494),(752,136904365719666),(754,132505379938449),(755,102816619528342),(756,842274297670066290),(759,1098993770350174322),(760,1121511768487010418),(761,8338874179505261527154),(762,118208976740466),(763,549711876111320916028360482830),(765,127007149891627),(766,2039981),(767,1071955679106138254),(768,129755929460851),(769,5903674260600472608903),(770,136903694680178),(771,127005875413106),(772,124257096343666),(773,127007150391410),(774,999920076105867378),(778,12618117938603604238358),(780,134155922456690),(781,837756396002205711),(782,1121528264047132786),(785,12886188096),(786,968361341126533234),(788,1121530462198112440),(789,67103131314730551505846286),(790,69520134534379144305754226),(792,27381350458),(794,67103131058016023675658254),(800,14351864145614343323654),(801,4868174493749455839422537333293168),(802,14647012050793696149510),(803,14315123789751604543522),(804,2312442300355490579888528234397714),(805,14942159955973048975366),(806,15089733908562725388294),(807,8855274904080005603375),(808,3837386685927330725902),(809,34155991687204313848217632),(810,3514655),(811,102265185525790),(812,87421577379936),(813,4464630027627306311705),(817,8781618549774399660146),(818,1117010367815245913),(819,67103131521886785294819342),(820,3514649),(821,3547417),(822,963872582959571002),(823,12081004711),(824,75263823593769874975285383),(825,120960709116018),(826,14362820694),(827,3514711),(828,100067571810419),(831,1116998272918749241),(832,3547423),(833,14794739135668052885538),(834,1042382087290659613793833115686),(835,26576044090),(836,26844479546),(837,87971601784979),(838,8781690634858845749391),(839,127243907148985244444270679),(841,999886538987937931),(842,3186987),(843,1121512317907263602),(844,9150404801458388541468),(845,842273747041992818),(846,3481903),(848,34155991687194967395319822),(849,3186995),(850,842273747176202390),(852,87421711753366),(853,3547447),(854,115460667252850),(855,136904365981810),(857,136904768684146),(858,127558852329586),(859,842273196547858547),(860,1099002568859426930),(861,13872496542762075086873),(864,842273745968218226),(868,3547457),(869,6899902032168378056819),(871,7785237651419573567602),(872,14647165200672710262850),(873,113947088066166841755746318),(874,14942313105852063088706),(875,26296534919090934823247901),(876,3252579),(877,3285347),(878,7139841507257020954385614962425886),(881,102816619257970),(883,98967590502428),(884,999917878961684594),(886,3481935),(887,3514703),(889,121510129188978),(890,711649014735487006),(892,12885426204),(893,950359589014364275),(895,1657386792527863856),(898,1035908187906162790),(905,1080944184179867760),(908,1116972981198831736),(909,1761455),(910,1040432681274515591),(912,1950120765420929071),(914,31435871654542306642878486),(917,1292599617871151129),(921,1974487),(926,16376537308),(930,1020120928945452853645846184016),(937,36574286124867380446691360),(938,34155991763778153507848224),(939,828762948696744074),(942,1035943925054292115),(943,238048629882912),(944,1445717610041311280),(947,1072180897788982561040507330582),(948,826974172487537723501651214402),(954,1121528264047395029),(962,702645114417979425),(970,684627416971264024),(971,131953476337776),(978,98967590469656),(983,1121499123901980838),(984,100953497265085985509793806),(986,828762946549137542),(1000,2951812335760220307470),(1001,136353804386393),(1014,87971601793166),(1015,2730433392477196206094),(1017,4503145590547870250863577975439414),(1019,837749804301860922),(1021,864771402066083904),(1022,16175128798),(1024,14315123807345938333762),(1026,1581152),(1027,124259780747437),(1028,864793395117522973),(1032,8855401009271242760281),(1034,299615645461891771489036132384),(1036,4888650045273050160963861810184224),(1038,3579060207452397232153),(1041,1441218405574565920),(1043,26297162157928485549760526),(1046,34156139337730741036646417),(1048,122059347435603),(1113,1589895470011703334),(1118,3383655),(1119,5387070839943407607833),(1120,3383583),(1121,2629919),(1122,2398328948755641090070),(1123,26599578080260235488075790),(1124,31435871654537908059422734),(1125,1117019159009239136),(1126,1117019161626460249),(1127,69518842983037269615321177),(1129,1117024659184681049),(1131,2941215),(1132,4169256920475211399182),(1133,3449209),(1137,3383599),(1139,299615645461932312132623532057),(1140,36574286124865180886564896),(1143,2892063),(1144,34155733468806181718056982),(1146,1040432130981970062),(1147,36573843430029008950460454),(1151,3481959),(1155,8892402614601480544361),(1156,102816082608270),(1157,11142297321521979711530),(1158,828762948495417479),(1160,11806425149669892284448),(1161,1292558934397468686),(1163,87971601719435),(1164,7464798280505647068122456495882272),(1171,129754184671371),(1173,1288055334031802390),(1177,16175136976),(1181,132507124908234),(1182,2398292919958622093326),(1184,968361891486441614),(1187,963850593868234838),(1188,3514721),(1189,2892097),(1191,2951812344557387202574),(1193,3449143),(1194,124259646652586),(1197,80273610948704),(1200,2398292928205429145614),(1203,3383607),(1204,4464634531777360625696),(1206,2810167),(1207,16926990828142991851642902),(1209,3449175),(1210,2810143),(1211,1292581477405999126),(1212,3383639),(1215,8486326530506415587462),(1219,3547439),(1220,2810191),(1225,1117010367546597430),(1228,8191196629278802469009),(1234,824241204979908742),(1235,13758849199),(1238,118208238706835),(1239,9150301218122102784120),(1240,3383631),(1241,963870386419859479),(1242,1080990361923018823),(1243,1080966725309087856),(1245,16107307089),(1246,8191178615430451437703),(1247,136903694672053),(1248,12322934004627232448586),(1249,1044962120432017583),(1251,13208413754460270542886),(1252,19647110820264355939139598),(1255,14508844000472858901004302),(1256,9150670558927857172656),(1257,8486340030308973068315),(1258,105565666918433),(1260,3481969),(1263,1445774783236685846),(1265,1116998272919207993),(1267,1504258906229702670),(1269,13872496542762679066649),(1270,126456320385126),(1272,2398292928205697581070),(1274,1116976274834137143),(1277,120960373448863),(1279,13208332681418425950255),(1282,9150310227517561577527),(1284,206716307021912),(1285,131953878524016),(1287,106394622792095407274688544),(1288,10551929453568162258958),(1289,9150449851754554531870),(1292,6309079233575879180302),(1293,2398328961401299927062),(1294,1892567),(1295,8191322730618527293575),(1296,15839494325),(1298,1085497268072161425),(1299,102816283967647),(1303,1116998270905163831),(1305,3449191),(1306,999917328870465671),(1308,7084297404314104045593),(1310,13872496542762007986201),(1312,1080981568514555993),(1314,122059885076619),(1315,106115020226720),(1316,102266796662930),(1317,8191075032088930558091),(1321,100616052662419),(1325,87971601817742),(1327,14899847322),(1329,12986944727638752886809),(1330,999917328870744214),(1332,1080982122229792827),(1334,8855139800492855271457),(1335,122059885224090),(1336,10551929440923711389721),(1338,8486470650642897944723),(1341,16926990841650492131688462),(1342,15973761229),(1346,29319698144468883111936022),(1347,1117024663345430617),(1348,1292586425275514912),(1349,29319698112917294823981070),(1351,10551803340134145040406),(1352,15168282811),(1353,136351925076083),(1354,1949911),(1355,8191142586083274047633),(1356,8855121781696299016225),(1358,87971601760398),(1359,1116971880478531599),(1360,3579064711052293357600),(1361,1544765462205054998),(1363,16926990841650492131721238),(1364,10551929453568162258970),(1365,26599578080260235488083990),(1366,26599578134303431016497166),(1367,29319698112917294823981078),(1369,1657386792527921249),(1370,26599578080272879938953242),(1371,1585388572453380128),(1373,8523413698177427456135),(1377,842273746773524627),(1380,1080969473349263407),(1383,1974494),(1386,29319845722928921377816598),(1388,16174940336),(1390,61146942257473754413815136910865662018),(1394,436899746356125713),(1395,4169401058205423108110),(1398,98417969029258),(1399,34155733486820580227538966),(1400,11437373169657520209951),(1403,999886538719502471),(1404,999917878961627271),(1405,4464580488581832179744),(1410,238048629948448),(1411,130857051963501),(1412,1117010367815032890),(1413,1071983718196101225),(1416,8191300230212509450273),(1417,188570606698528),(1419,120959836577951),(1422,1121530462130856089),(1423,968372336846889098),(1431,36574286124867380379582496),(1432,7626485626920758319577906935300162),(1433,1504383700329660486),(1434,4827785482278861670450123669446678),(1435,1441218407722131481),(1436,12987052816778589241376),(1445,113643491678320666228826199),(1448,183624683593798),(1452,292764214429433881),(1453,56831271426894235268499945912483201058),(1455,8191178615430451511443),(1457,194068164837408),(1463,8191178615430451503246),(1464,1892574),(1465,122060556165259),(1466,842274297670353043),(1468,116009685147786),(1471,1116992773347090489),(1472,102816284008602),(1473,1040432681274704047),(1474,8781519470032237764750),(1477,544988887400325145),(1479,123615100291544634567647238),(1480,56523849616816649693036575),(1481,8781672607813335302286),(1482,122105197422654854925770786),(1483,115462278439071),(1484,102816485294234),(1489,1117025214175502509),(1493,3579064711052293046286),(1498,1616854395612930118),(1499,69521425950599285541626006),(1502,5387097863744825712655),(1505,16175136944),(1506,114912589840528),(1508,6899906535768877908119),(1509,98416425255046),(1511,8486502191235264069766),(1512,15235293341),(1515,12322888965331752443921),(1516,1040432681274695830),(1517,8781438389294415822982),(1518,1441187618107924497),(1519,14831845404),(1520,968376734960574611),(1521,842269348726972551),(1525,1657452763560812561),(1527,11031603344631304355874),(1528,12322888965331752198158),(1529,2398292928205697630240),(1530,8855486620552499224726),(1531,279794095989347741577211330592),(1532,824252750724522122),(1534,13557293213),(1535,824246153117778006),(1536,67102135213099909569921110),(1537,105563720744993),(1538,1035927976296177703),(1543,4169401058205691543566),(1545,105563720646689),(1546,8855274911783164182555),(1550,100954161410866409458188302),(1551,34155991790804699544371238),(1552,864777994169081871),(1557,102266662387770),(1558,8191142586633432514695),(1559,8191142586633432539271),(1561,98967590518814),(1562,105565197271104),(1563,824256600088977543),(1565,47153715432770366409023521),(1567,8781690634858845749382),(1569,1035945574924869696),(1572,1080982122230399088),(1573,594272881453273220781851115656),(1575,16376365229),(1576,1818799),(1577,1071952930192801934),(1578,130857051840685),(1579,15168037037),(1580,716157561896435770),(1581,6862891410292029530137),(1582,15503966383),(1583,36574175471427282584936465),(1584,869281599702442017),(1585,837756402579759239),(1586,122056126210131),(1592,1585320401054203921),(1595,968383331963191431),(1598,124258371461295),(1602,6457072074813548388382),(1610,16175038645),(1611,463043376060961994285355622414),(1612,16174882992),(1613,58034047809302028981575737),(1614,136905573990581),(1615,1441187618644811805),(1616,16711876789),(1617,122607760752670),(1620,31133049948863736691679246),(1621,127004197142558),(1624,1080963972637270070),(1629,702640713217220636),(1631,824242854582894678),(1636,101167351849095),(1641,8191178614880561422481),(1642,8191178615430451511449),(1643,55012581810496695578968118),(1644,8781713152855103619244),(1645,132506319282351),(1646,1504281447962853390),(1649,136351522848888),(1650,16174915754),(1651,6715326496793754263686),(1654,15235186860),(1656,8486344547653704138899),(1657,1288047087694561297),(1659,1818670),(1660,1080950778497736734),(1667,8781474434036232544391),(1669,102816284008587),(1670,1040432681274720431),(1671,968375087236694151),(1674,15235227820),(1676,8523413698176957669511),(1678,106689880549023540245159958),(1679,102266662387827),(1680,96723215973969593341706272),(1681,16175087786),(1682,31131869222130632009891854),(1683,12081004640),(1684,1585329197751664672),(1685,7896044219949998620695),(1686,10552186181286843588630),(1688,126455918198886),(1690,9150620988537844391975),(1693,1504242962169978911),(1694,12322888959833321889823),(1696,968376734893449369),(1698,1441214007527989280),(1701,1771099121151472033814),(1702,34154552692529633180205070),(1704,122601989398551),(1707,12618009843414642122777),(1708,1116998273120706712),(1709,132505111371921),(1711,9187442420744721891414),(1713,1932106369059225632),(1714,1288065229636452369),(1715,14206428078128464511811598),(1719,8855473083357954695207),(1720,1396207697397170198),(1721,12986944724889504055321),(1723,16175055023),(1724,72542633375177580191539238),(1725,16926990828142991851642905),(1727,1121531011752362070),(1728,1080949679992610849),(1731,12987052816778924843040),(1735,31133418919791600020480025),(1736,13208332681419566800943),(1738,122606015725596),(1739,1292580927314640918),(1741,436896997509955606),(1742,12618036865013211652127),(1745,1071952930192629902),(1746,819741997224288271),(1748,1288055334098952214),(1749,10551929449170115747865),(1751,1532000),(1753,11806956639300933394464),(1754,136355347628144),(1758,4169450602748791087136),(1759,130857722790027),(1763,4169401058205087686688),(1764,1504246260704862239),(1765,36573585126071831024295968),(1766,34155733405747540530479118),(1768,963857191877664907),(1771,10588822942266880737311),(1773,117660295004246),(1776,102266796138550),(1779,6530440153663226953742),(1780,102816149790862),(1783,1071950180943773742),(1784,7084369463005371957271),(1785,75264635318068610969821394),(1786,8486502173637977514081),(1789,1441257440317734944),(1792,12618117929806504124441),(1794,9150666051479267958950),(1795,1950094376537677849),(1796,708148856186404516949664170001),(1798,131953946165360),(1799,16107659376),(1801,8855405529915917942896),(1802,9150449853955188408377),(1803,999917328266371207),(1808,213864340357195),(1809,4169256927072885145631),(1810,14898421775),(1811,1286259),(1814,105563720712225),(1817,36573216146142265327476761),(1819,1859771),(1820,12987219458760961687582),(1821,810742501531058191),(1822,1080943082922696719),(1823,9150422813657874776121),(1824,8781686107067412504749),(1825,86871284777103),(1826,9150666030035837517881),(1827,614090803521092542702476001312),(1830,96218878451851),(1831,86867861430287),(1832,1080950779504091151),(1833,36574175471427282517884953),(1834,4464404830053416042518),(1836,824258249356419210),(1840,1855545175393894432),(1841,6419975880146904416287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568235 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a043848b39074d 0xe5a1cdc6f11362 0x1124555439793ce 0x1db425783b302a6) (w 0x8d43c387790ee2 0xe9e01e839700f6 0x6b428386750736 0xaf21d4c9bb0a12)) (q (w 0x1dbc25783bd8892 0xea43f287eb0f9e 0x14240d685070cea 0xb9c1d4c03d1376) (w 0xada173c3930056 0xf0632b839700f6 0xf2660a85230f11 0x37844e18beb0069))) (q (q (w 0x1ec1c88a11075a 0x1a044ec83c9056e 0x9bc28a87150e1e 0x26ec1e086570cca) (w 0x195c1cd8675035a 0x14240d685070cea 0xb9c4dd83930056 0x2a4c2cf853e85cf)) (q (w 0xe6c1cb87d107de 0x1e3411a81530862 0x19d442d87eb0f9a 0xe4c28481ad0a0e) (w 0x8740c0439185ce 0x3782033c3ad00ce 0xe5c2118067020e 0x26c438a86811422)))) (q (q (q (w 0x19e25785150e12 0x1ec15b817f074d 0x145438489b100ce 0xef43f24067895e) (w 0x195c3e7876f1956 0x19e01e84af00ce 0xac28481ad0c7a 0x19d41c8839305ce)) (q (w 0xadc0bf41818a0e 0x2e8c2c843978c7a 0x3a415b85d70b3e 0xecc55a8aab0eee) (w 0x1dbc0a983970f0e 0x60465d84310ef2 0x141c33a8391095e 0xe4c0158509035a))) (q (q (w 0x36520c0c03b05ce 0x97469542e79c12 0x35ca1c8c07b19e6 0xe4e3ef87910862) (w 0xe5e43083351bf5 0xaec16086ad1479 0x29c41d85c3065a 0x1b4c35f8445072e)) (q (w 0x1ec0a988c1155a 0x213c3e08d2d112a 0x3cc01d87d31ae6 0x14240d681810726) (w 0x5fa160c5070cea 0x54c0c8888f0432 0x19d4079884f0f82 0xe4c16084311376))))) (q (q (q (q (w 0x14240d686750c7a 0x141c0c0803b0fa6 0xea403380788323 0x1fac218862f04c2) (w 0xb9c1c887df0fae 0x1c5438486811362 0x14240d686750c7a 0x19e28381810076)) (q (w 0x19c0c88c710f45 0x6b4283803b0fa6 0xf5a033c1810a12 0x19d43c6861501f2) (w 0xec557842d085e 0x13cc27a86d50e5a 0x236c4b987090a22 0x23044dd842d0852))) (q (q (w 0x3cc0d58aaf0cf6 0x1dbc3c1876d02a6 0x1e04188876b0ef2 0x14240d6818100ce) (w 0x19e01e85070cea 0x1edc2e48db30069 0x1b2428386751b2a 0x251a01ac5150e2a)) (q (w 0xfa42e58183086a 0x1dc0a6804080f3 0x224207cca111552 0x2f220c8c4f31b0e) (w 0x6ae5058179049a 0x231430e83351159 0x21a40da8517029a 0x5a44484261814e)))) (q (q (q (w 0xc3c0d582610076 0x384c09380e90a0e 0x4643d481250fce 0xcd460a88c48357) (w 0x6d401d88ad0176 0x2312130c8690fce 0x131428b831d029a 0x6d470980e904c2)) (q (w 0x29c43481250fce 0x2c208cc1190f52 0x6aa058ca0b07ee 0x141c058811916e2) (w 0x202427c40b19c26 0xc645c587031ab2 0x2a8421684290da2 0xa343d48369059a))) (q (q (w 0xfd41d5847d08c2 0xeb401b889107de 0x12945e784a70a52 0x312445686e914ca) (w 0x226450e8e0f0076 0x2c405388690a0e 0x383c50540b1807a 0x3c416440b18162)) (q (w 0x1f9c0d888908233 0xfd429441ab8f92 0x9860bb8a0a836b 0x33c004826f12fd) (w 0x35943c4428d81aa 0x230412e80771b46 0xbdc3378c9f0d7e 0x16e418b831b063a)))))) (q (q (q (q (q (w 0x1212ec0a710d2 0x5341ea825d051a 0x1f9c06b80d5019e 0xd343e4817710ae) (w 0x5940b780a710d2 0xd9a06ac1771416 0x21c06040d7819e 0x19ec4b989b50102)) (q (w 0x35c44281031552 0x1f9c0a6880f017a 0x98406a884302de 0x185444840bd807a) (w 0xd9c44240c18206 0x25cc01d88ad0182 0x53405e81950cf6 0x5bc3f38177019e))) (q (q (w 0x98406a8843114a 0xf8c0b2816f0356 0x1d4a05ec1771416 0x13cc456889111a6) (w 0x3063d488ad065a 0x3563f381b71121 0x17e406a82ff0181 0x43406887a907aa)) (q (w 0x2f4275856f023a 0x2f419b40c188ae 0x23bc6c340d188ae 0x3443e481ab151e) (w 0x2f427584f31122 0x40c456885708ae 0x34606088850fce 0x355c03b84bb0f51)))) (q (q (q (w 0xfbc5b889b5183a 0x221405e845709e2 0x1c244bc89b10182 0x2f427584f31b0e) (w 0x344456888508ae 0xec42180c11122 0xcdc53688908183 0x34422b80bd0d16)) (q (w 0xec17e80c10352 0xf740b440c19086 0x10d400482ff1122 0x30622b80c105b2) (w 0x13ac06083e90de5 0x115c05e800d0012 0x18dc2c684ee8183 0x6cc0dc83d501a3))) (q (q (w 0x2f4006800907d2 0x315c3cb40d588ae 0x22b419687a90056 0xfc4421826d1086) (w 0x1f9c44282bb05b2 0xec54388ad0a12 0xbac2fc80c10a0e 0x2f4472240d781aa)) (q (w 0x1d44290861f0f92 0x185438089790d02 0x6ae45682fd0206 0xc7419a87570f51) (w 0x25a40538869001a 0x210c0538869037a 0x6cc1ee88a50356 0x221422b85f901ae))))) (q (q (q (q (w 0x215c28487e71122 0x35401d8a87115a 0x14da06bc0c10a0e 0x1aac47f8af10c2e) (w 0x6ac30a87010dfa 0x22944da88430206 0x186415d82d90a32 0x2a1c06b83d5079e)) (q (w 0x35442b803b115a 0x142444288910fce 0x30622b80c10a0e 0x8741508e4318a5) (w 0x30205cc63d0172 0xb3c70640d59416 0x90c3cb40d581aa 0x2f406a836506de))) (q (q (w 0x3561b78796817b 0x30606080bd1415 0x284206bc20f0615 0x18fa0d5c8231186) (w 0xf432241b78a9a 0x98601e864a84bb 0x2b72136c03d0c99 0xf4368428d807a)) (q (w 0xaee01e86d48543 0x1902160c03d1001 0xf43b442c9807a 0xbde01e8b8e85cf) (w 0x37a17fc03d1661 0xf45ad40df807a 0xc4601e859c861f 0x1122010c03d0041)))) (q (q (q (w 0xf4098434d807a 0x601e80008263 0xdc20acc03d02b1 0xf40304369807a) (w 0xf601e83d080c3 0x15ba1b8c0c10e25 0x27d45b14391936e 0x13cc23d88430a22)) (q (w 0x13ac5378127022e 0x3041dc85070ade 0x6f40c480dd094e 0xb5c093831a822f) (w 0x6d60da847c8637 0x5345ac87a91c2e 0x22441b58869022e 0x28d418d884301ba))) (q (q (w 0x1f9a08bc5070772 0x141c147811705d2 0x22b426386b2822f 0x21a408987a91716) (w 0x1204537889106d6 0xee427584f30722 0xba608b89b70a0e 0x2e6409f85b90cc5)) (q (w 0x15c1d6830d000a 0x4a4572847d0f12 0x1a6c17487e705e2 0x3a42fa83ef09e6) (w 0x1c4c27884eb14de 0x224408b89b70722 0xee41b588690a0e 0xd5433a40578182))))))) (q (q (q (q (q (q (w 0x4fe28386e8822f 0xb42174c0a706a1 0x29c52442d187b2 0xc362dc8da285e3) (w 0x4c218dc50b143d 0x2dc0b141318a4a 0x58e05381ea816f 0x7ca0f5c5b91c81)) (q (w 0x12c46c741f3814e 0xe462dd844a86a3 0x7ea080c5070201 0x80c1ca41fb8b72) (w 0x40c6cb8aa88727 0xeb458585c6872b 0x1c3c40e828913b2 0x18f4694842f0146))) (q (q (w 0xe5e1dc84ea8147 0xb0201ec32d0079 0xfc20842c98592 0xe9e2138aa08737) (w 0xea6149807d04e9 0x187a1dec1030685 0x2f621e0c3270bbe 0x274c0ca43c98806)) (q (w 0xf2e21282710766 0x25242478c650a21 0xf3e35f86c712f2 0x2fc248801902b1) (w 0x19a432a8677026e 0x660788af10d62 0x2fe1bb837b0271 0x17ca0acc509152d)))) (q (q (q (w 0x4240ea43d187ba 0x21240de87d683ab 0xf661548bc287af 0x18d21f0cced04c5) (w 0x12c446343e7885e 0x12bc54443f18766 0x1ea44da84b487ff 0x103e1258dbe8807)) (q (w 0x2a9a0c3c11d030d 0x2f62208c32d01e2 0x109c545405b80b6 0x15b4154878c883f) (w 0x10e64e18b830522 0x4e2224c63d0a59 0xed209cc4490552 0x51c3eb43b5821a))) (q (q (w 0xc6c4d6843e828f 0x6a4630837f0f0a 0xb6a0e5c1cb0386 0x256a16dc5570a0e) (w 0xd545f08c591496 0x1e0221fc31b0a0e 0xdfc3e081bf0936 0x6fe0e587a30352)) (q (w 0x6fc0e5c37f05a1 0x30cc0d88d26837f 0xde41bf837d0dce 0x2c007801285a3) (w 0x4e1dd83aa801f 0xeee1d683b90949 0x272224c47d027d 0x250402f85b9051e))))) (q (q (q (q (w 0x6fc283848b0352 0x272225c2d1152a 0x122c4a0805f0016 0xb441bc837d0a0e) (w 0x347a226c1a9037e 0x112c22680e706fa 0x60a073c2d106f2 0x7d43fb82dd0c5e)) (q (w 0xc6c1b5837d0022 0x17c053837901ce 0xb4424581a91282 0xa2a073c1bf0a0e) (w 0x48c04880e70d52 0x1e1c0e8888e8123 0x2440d2418390ce 0x24609181a90a0e))) (q (q (w 0x39c0d4831b0399 0xe6c23e40918122 0x6a43398e2d1826 0xa3c06e809101ce) (w 0x13ec2648e2c834b 0x39c60180dd034a 0x2446018e270122 0x39c716409181ce)) (q (w 0x6fe1eb884e834b 0x141c22c81651621 0x19620b2c0e71806 0x1f5a147c16102ce) (w 0xd9a0d7c7b9035e 0xaa4002410d821a 0x584713843285a3 0x39c28381a507f2)))) (q (q (q (w 0x15bc312828e834b 0x24407381a9135a 0xa020d2c1a50226 0x39c0d28e270c5e) (w 0x18bc0d78142834b 0x2ec10241af9c4e 0x6940d78c0302ca 0x275205dc09101ce)) (q (w 0x6820b2c0bb01ce 0xa2c089843f016e 0x39c0d4850707f2 0x24605d81650122) (w 0x73416d81cf08a5 0x5940488d41025e 0x2460d480e70176 0x110205bcb1f144d))) (q (q (w 0x47424f40bb851a 0xdac01d40e788b2 0x109c4a48d7282cb 0x141c2fe87d2834b) (w 0x141c3e9860f0f4a 0x328462787a4840b 0x11ac58381f6851b 0x12242b985711482)) (q (w 0x156c31e82ab09b2 0x81414684f30c4e 0x129c28387d30f46 0x141c01d87d283ef) (w 0xa3c71b86b8851f 0x814253828d03ee 0x32720fbc5070fa6 0x26fc00d4205878a)))))) (q (q (q (q (q (w 0x12c433a8ddb0a0e 0x129c28387d303ee 0x7dc6d7828e83ef 0xa366d4800483ef) (w 0x1dfc0a6824901dd 0x33cc0c98197000a 0x1f7433a85691b52 0xa3e19a85090a0e)) (q (w 0xa3c07485e70ce9 0x141c44480a710be 0x336c576854e8557 0xaaa108c2111a46) (w 0xaae283867506e6 0x1c5400286811b55 0x13cc26d8a6306ba 0x16aa16dc5090fd6))) (q (q (w 0x22b421c82b31442 0xeb421384311b6a 0x1c242488d731a52 0x18f433d88c112e6) (w 0xd72159c62f014e 0x36ac5388005029a 0xb741a982b285bb 0x22543f5885b05b6)) (q (w 0x18bc053850903ee 0x2cbc03987088567 0x25cc1e6407394c6 0x1b0c1c542db91b6) (w 0xacc18dc33505b6 0x25da159c1f705d2 0x216c45482dd0766 0x2c4c30a43678fd6)))) (q (q (q (w 0x8640a189ed1c7e 0xc6c1b3439b8c5e 0xc6e0fb85090c5e 0x1440e8cdb0169) (w 0x21843ec81451886 0x11ac1b3839b0636 0x142428381f70566 0x157a159c62f014e)) (q (w 0x34ac1b980a706a6 0xaac31782b301d2 0xc12155c5090a0e 0x278c4a9897303f2) (w 0x211c16e836b0cf6 0x26cc00d87eb10b6 0xda453d41f98c5e 0xb8c19680190822))) (q (q (w 0x195c3fa88510cb6 0x6631782191bc2 0x1b0c1c5801d10c1 0x641b589e305b6) (w 0xaac00d89b303f2 0x66284850703ee 0x18bc1b583fb0431 0x6628480191c5a)) (q (w 0x206200ecb631ae5 0x69436341f9884e 0x18f42cf88231032 0x169c122839e834b) (w 0x141c303813b0cde 0xd345424245800e 0x1c543648b368557 0x11142f742b39ae6))))) (q (q (q (q (w 0x1d6c7008a3d0bf2 0xb6e19a8e070e02 0xb8e47883910009 0x5fc21a88ad0e32) (w 0x1fac31e83dd048a 0xaa41c9431b8a12 0x1421788ad06d3 0xfc41a8881d046a)) (q (w 0x3cc18d88a90766 0x141c44485090fd6 0x1e211ac01903ee 0xb5c17e83dd1576) (w 0x1e628386750dc6 0x20640408151083d 0x18c4147859f01d6 0x19d431e83750f7e))) (q (q (w 0x141c3ee87ff022e 0x95444283350a12 0x640fb80791106 0x141c053885f066a) (w 0x17e41e14079846a 0xcd471984450c32 0x141c1748cab01d7 0x17e4280873c822f)) (q (w 0x109c2f288e900ce 0x18f42cf822d1032 0xcd4217801c851f 0xe4e58984908637) (w 0xe6e0798335136a 0x142408b831b8636 0x8d403c8335051e 0x1f921cfc1f70032)))) (q (q (q (w 0xe7c3f38cf911ce 0x45c0fb8335051e 0x64284823500f2 0x62c1c0866e873f) (w 0x124002838301e6 0xe7c0a2804d0fb2 0x29c0fb85070c7a 0x142411a8079022e)) (q (w 0x109c15941178032 0x9543f3859f1032 0xcd416d8cab0fca 0x1020c5c5090c7a) (w 0x134024800502d6 0x7dc08b818b028a 0x8d428480a70032 0xcc41d5407980f2))) (q (q (w 0x10d453e843b12b6 0x18f41ee82450c32 0x141c1c9887c822f 0xecc08b888e828b) (w 0x3cc7198445028a 0x640fb85090fbe 0x225419a850710fa 0x1e6053807910c2)) (q (w 0x29c08bc5091c59 0xd64551407980f2 0x19ec1d68aa91aae 0x18f41ee81e1166a) (w 0x1d420c5c32d01ee 0xe1211ac75b0ece 0x154212ac047054e 0x5c01e42b387ba)))))))) (q (q (q (q (q (q (q (w 0x1c2409b83070a22 0x25e40ab866b0d56 0x355c55a881d0e02 0xf631e82b2802f) (w 0x3ac147842f0735 0x640fb8b7f003a 0x328c42385070036 0xdfc01a413780f2)) (q (w 0x210c2178aaf02a6 0x328c419863d02fe 0x10bc6ad8842806b 0xaf440e8777084e) (w 0xd442042b38766 0x6409b88350566 0x6c28489b31946 0xd60fb80790a0e))) (q (q (w 0xe043c685ab1159 0x1f342138431085e 0x216c3f586d7003a 0x3ac18d401d8a12) (w 0x3ae0fb81a50a0e 0x32ac1388cf91509 0x2dfc00e81a501d6 0x26cc00d801903ee)) (q (w 0xd403c85070a12 0x1aac0508308803b 0x28c38a87090412 0x18f40bf88ad1a52) (w 0x22b2051c5090fd6 0x1e34213842f1ab6 0x22a41d982bd103a 0x21b442d87eb0146)))) (q (q (q (w 0x11cc20d40a38a12 0x3ae196818b007a 0x218c4248c43002d 0x215209bc32d0ff2) (w 0x15f20c5c4730c2a 0x203c00b425584aa 0x34a200bc32d136a 0x17e412a80171a3a)) (q (w 0x62c11a86bb1412 0x141c31e80eb026e 0x356c3b74017865a 0x2a1415e842719f2) (w 0x32ac13887d90fca 0x740518509002e 0x14244d9801b03ee 0xd403c80190a0e))) (q (q (w 0x760a6859a802f 0x6c395803594e2 0x116c65188470a0e 0x37a2051c079002e) (w 0x398445641378296 0x3ac16e817f1182 0xe6400240eb8c7a 0x100c0af80f91422)) (q (w 0x3ac1b38473034a 0x6c00c81f716fe 0x1e428385091366 0x52e051801706aa) (w 0x6c00c81f701d5 0x1e428385091366 0x355a075c0a3002e 0xd541b584731886))))) (q (q (q (q (w 0x7dc0a580eb06ce 0x14244d9801b0032 0x5c1aa80790a0e 0x11cc6ab40eb8146) (w 0x3ac3f58cab04e2 0x141c284801b0032 0x28c00b835500f2 0x1ad4222841c802f)) (q (w 0x218201ec03d0c32 0xecc448814504aa 0x156c01e888f1196 0x8d435d86210bf2) (w 0x14243ef863d109e 0xa3201ec895065a 0x14d444740a381f2 0x784310830b096a))) (q (q (w 0xcb446d895312e6 0x1f7c051803c81d7 0x2254075867b0a12 0x14244d980171076) (w 0x1e400d801903ee 0x72c71640178a0e 0x2f2a00bc0170a12 0x1ea200ccd0d0792)) (q (w 0x14478803d8546 0x141c2af8dd10032 0x5743d1879103ee 0xdbc2d5401985c2) (w 0x1ea4542876b084e 0x1e9c0b683b3057a 0x141c3d087ad03ee 0x381203cc01705c2)))) (q (q (q (w 0xdcc083821d1a2a 0x5162b48da881d7 0x6418e80eb000a 0x1e44170837300f2) (w 0x6600b815d0f46 0x254c4b983c1091d 0x28c33d807991b6 0x643cc414b85c2)) (q (w 0x141c3d081f70296 0x5c0ae87910f5a 0x36a41688ad88033 0x109c21786810f52) (w 0xaf454287010ed6 0x1e520a5c3b30c2a 0x91421a87a905c6 0x52c3d383dd02fe))) (q (q (w 0x141c3d081f70c7a 0x57e00b87a30f5a 0x17bc06780d116e9 0xc5c367879508da) (w 0x1b8c16b80170bd2 0x5740af8790819f 0x1ea2068c019002e 0x7840bf870d1a52)) (q (w 0x1e644f1814b0f4e 0x7dc31e801901a2 0x1e4428387a10f5a 0x5c3ce815d0f46) (w 0x26cc074855e8033 0x371c01e40d18a0e 0x1e8c0fb80eb000a 0x141c4d9879d02ba)))))) (q (q (q (q (q (w 0x64170837301a2 0x8443d4403d802e 0xf43d3846b02da 0x1eb43d081f705c2) (w 0x5c3ce815d0f46 0x141c00c89b301d2 0x9141108c9a807b 0x1dac2d587a881a3)) (q (w 0xd342138431085e 0xb3416c80d10f4e 0x7dc18e80b3062e 0x1e8c3d687a10f26) (w 0x3a400b879d02ba 0xf428380191366 0x10d423887948167 0x18f41ee817f048a))) (q (q (w 0xd4c06740d1802e 0x1e8c3d681f7051e 0x26cc00b879d02ba 0x2cc01e85070032) (w 0x1c2403088e8819f 0x33c3d48d29085e 0xf405980d10f4e 0x1e843d6879303ee)) (q (w 0x5c3ce815d0f46 0x142428380191366 0x2846b88e048033 0x34a438a87090d56) (w 0xb841ee817f0f52 0x1e444d9814b0f4e 0x1eb40fb863d0a12 0x1e8c05387990f42)))) (q (q (q (w 0x141c00c836b0f36 0x14240e54017802e 0x32a00bc019002e 0x141c33a83731afe) (w 0x10bc00e8aae8033 0x19d40fb8019110a 0x66283887d002e 0x19d400d8d5f0abd)) (q (w 0x1ebc66d8226803b 0x5c1b98d5f067e 0x11ac28386750036 0x23c40668004807b) (w 0x64441803d110a 0x141c43e801b03ee 0x5c1b9801c8033 0x6407485070cea))) (q (q (w 0x7601d80168033 0xdbc2688d2901a9 0x230438481f70bfa 0x34c201ec017006a) (w 0x12441b7803d0766 0x7dc01a867b12e6 0x349c00b85fd01e6 0x7400b85fd06de)) (q (w 0xbcc31440198032 0x8142f8847509a6 0xd600b8507078a 0x14142e084fd04c5) (w 0x6401a863d19da 0xec1b980170076 0xdbc00e4019802e 0x30cc2fe8016803b))))) (q (q (q (q (w 0x45c00c801d0a12 0x640b280168033 0x29c14f81ea8033 0x642fe87a4806b) (w 0x77200bc01d002e 0x23d438e8bd90216 0x65c0e48077063a 0x6610e80170c7a)) (q (w 0x41c54380011b65 0x21fc42f887d0f7e 0x19941ba801b1112 0x7600b802b0a0e) (w 0xa0c03b80e91bcd 0x92417488f50bce 0xf61b980170056 0x5dc0bc821f03dd))) (q (q (w 0x28600f835d1212 0x230435f867f0715 0xf44c980b381f2 0x141c33280170056) (w 0x28425787df10c2 0xac2838665003a 0x1f7200ec509002e 0x141c00d8675007a)) (q (w 0x2e461540cb8a12 0x64074805b0b42 0x86469487150d02 0x874083803d0522) (w 0x5c015850705d2 0x208a00cc62f0a12 0x2a4c0a180790d86 0x325409c403d9bc2)))) (q (q (q (w 0x391402dc43109e6 0xe2c69485151b0e 0x84a05cc6bf0e12 0x65c051814d01de) (w 0x2d2051c2490326 0x2e428a8d8700b6 0xdcc05188c10e12 0x130a01ec03d0142)) (q (w 0x1b0a01ec03d0206 0x20ec1c5810300f2 0xf444a88610cfe 0x7400b802b0032) (w 0x14bc18a40198196 0x195c1b9821d01d6 0xf643f3403d8a12 0x16bc69486dd0ab6))) (q (q (w 0x1b0c36388db1292 0xf450987d50716 0x643f587d90fbe 0x5c015801d0196) (w 0x19bc34640198a12 0x133465085ff19da 0x6401d85fd134e 0x5c01585070c7a)) (q (w 0x18bc1ba81be8033 0x6628480191806 0x141c00d85690145 0xf62d28a20803b) (w 0x141c33a8cbf0d49 0x16e283801b002e 0x1a94683809b1211 0x39646158249013e))))))) (q (q (q (q (q (q (w 0x2860f180170c7a 0x215441983bd0ef1 0x10472186ca8173 0x32e1248c7d09ca) (w 0x2840c4846b0172 0x11ac0f1805b0312 0x11ac00b802b18ae 0x32a05cc0190c5e)) (q (w 0x5c015884f0142 0x5c0158ba30c5e 0x6405c818908d6 0x2244465806e8143) (w 0x1e041d9807b0142 0x2e443e8861111e 0xe9a037c0190a0e 0xecc49d8ad907de))) (q (q (w 0x18f442a885b0cda 0x141c0f18ba300b6 0x213c00b802b08d6 0x11ac1548cdb0c5e) (w 0x1bc00b802b0032 0x13945f1834680b7 0x201c63e809f0d4a 0xac15881e3002e)) (q (w 0x215a03dc46b002e 0x215442d866d02da 0x1dc60780bc813f 0xd7402086cb095e) (w 0x92463e83ef09ca 0x11ac00b802b013e 0x1bc02d807b0036 0x20ea020c5070032)))) (q (q (q (w 0x104430884f0166 0xac283807b0036 0x16c0378019002e 0x84c5f840418c5e) (w 0xec020405b8eee 0xdbc2828b808083 0x1be4038c7d09ca 0x11ac00b802b0082)) (q (w 0x142432b40418032 0x5c015806f0082 0x6fa00cc01908d6 0x64317850913aa) (w 0x291c1be852c8033 0x18f40c082a503be 0x1be00c80170083 0x1ee005866f187d))) (q (q (w 0x1ea007c011001d 0x347a008c5070c7a 0x64037837706f6 0x641b580170056) (w 0x9fa037c4cb0033 0xaa468c407b8552 0x115c30581f10722 0xf741af81e309c2)) (q (w 0x60400b802b0032 0x4204fc03b002e 0xac00c83dd18ae 0xe0404f80a1802e) (w 0xaa44e8409f8142 0x2ce31e80a18b3e 0x2ac1f689df0719 0xa2403583ab015a))))) (q (q (q (q (w 0x92c22284e30b4a 0xfdc207808f0a36 0x3a426a83d5078e 0x1824175890d03ea) (w 0xcf41a085d7059a 0xac00c85070c7a 0x13840d9406b802e 0x18f4676850507c2)) (q (w 0x26c41e5408f8032 0xc741c586bf1182 0x7d41f782d90eae 0x39342c980770126) (w 0x90462b85a7061a 0x2cc2ba806b011e 0x18f40c08c03009a 0x142400b802b0032))) (q (q (w 0x1ae04f85070cea 0x2ae1c08383011d 0xd0c3c6406b80d6 0x2ac03340ad9152) (w 0x2ce081804a80cf 0x5c015801906d1 0x115c16983d48173 0xbac03781fb03ea)) (q (w 0x5c01580190402 0x5c132802a817b 0x23c11480bc8197 0x135c17d40bd8196) (w 0x6403580cb011e 0x25e403640cd813e 0x10c1c684a70d7e 0xeac2228b790512)))) (q (q (q (w 0xf5417c85bf050e 0xbcc176858309aa 0xac31e8a21007a 0x641758509002e) (w 0x1c065808f00de 0x1424601804d019a 0x2f404985070cea 0x27c03580190172)) (q (w 0xe0403380170056 0x27c03580cb011e 0x13342d28564807b 0x6400b8605099e) (w 0xf400b83450087 0x10c1a5808e809b 0x134021c0170196 0x1a6a01ec09f007a))) (q (q (w 0x7d40f8846d09c6 0x5dc360404d8032 0x342c61b804d0216 0x5c015801905ae) (w 0x201c2658010809b 0x33ca008c01907ba 0x335a033c43107fe 0x4da035c1370126)) (q (w 0x4401e401f803e 0x18544ba80a28023 0x13400d80170056 0x1c2459c406f8a0e) (w 0x16c3bb89b10862 0x1ac0bb81b880b7 0xac00c824906de 0x211c420805b002e)))))) (q (q (q (q (q (w 0xf402685070036 0x1bc3c3405b8022 0x13400d80ad00ce 0x6ac024406b8a0e) (w 0x1ac09b801f00ee 0x5c015801906de 0x6c02d81030022 0x66283803d009a)) (q (w 0x156c213893319f1 0x236c4a486211672 0x14241c586c30d8e 0x141c026801b095e) (w 0x643ec87eb1426 0x6601e804d0a12 0x20ec33f8d510039 0xac00c88610fbe))) (q (q (w 0xf40268509002e 0x4402680428033 0x14244ea8019007a 0x375c5084011807a) (w 0x5c020802a8033 0x441b580ab0022 0x81c136871e8023 0x7600887fc802f)) (q (w 0x2dc200fc011159d 0x12d43ce402b8022 0x122464a8c2a807b 0x1062cf8047144a) (w 0x1b1c00089491671 0x16dc0bf4001885e 0x136008863e8087 0x126422383e307a1)))) (q (q (q (w 0x213a02dc01107ba 0x22b2035c85b1b0e 0x2aca037cd870882 0x3172047c5250a4e) (w 0x3fc0cb40938022 0x28e2b78674813f 0x2ae0f38273101d 0x1514056c01118a1)) (q (w 0x2f601580b988d6 0x5340a9845109d9 0x8242d040cb8022 0x45430d82950d42) (w 0xac46fa80050012 0x239c3cd855d0312 0x4442b8855085e 0x3344118832819b))) (q (q (w 0x2a4c71387b90002 0xac05e885710a2 0x33614e811e817b 0x2f2067ca870939) (w 0x2f60a182190c5e 0xc2068c0111aed 0xcdc3e040d59046 0x49c6fa40eb8022)) (q (w 0x21c6e640ef8022 0xedc343885704ba 0x213c3dc8151029e 0xcdc29580e907de) (w 0x5341dc856f08ba 0x18c2079c0110fea 0x543fa87b901be 0x34ea06fc0111bea))))) (q (q (q (q (w 0x11141f782ad1312 0x37c280833709da 0x19d41d9814d095e 0x344002885501e6) (w 0x2f442d884f0022 0x63c54240df8056 0x3e6257842f15ce 0xecc06f8857109e)) (q (w 0x216c079867510aa 0x208a06fc02b017a 0x4408184af079e 0x20cc33a885b109e) (w 0x53405e80f301be 0x18ec2038cd881bf 0x16c428083370706 0x442de87cd1b6a))) (q (q (w 0x3fe077856e81e7 0xe344f8818f079d 0x147a083c011029a 0x42e0088a5f1932) (w 0x3fc33a81070512 0xd6c0a68df50596 0x41e00880d1000a 0x45e39e84070a89)) (q (w 0x3cc08380eb17be 0x3ae0a9814d01a2 0x45436484df0631 0x6744e0840d0de2) (w 0x19d438c821b112a 0xe5c2b58445000a 0xfdc28083371c46 0x32c3e688ad07de)))) (q (q (q (w 0x440a9814d1152 0x1f241d980f88197 0xe92079c18913a6 0x41e607842f031e) (w 0x34f429e83330429 0x1b2437688ff0716 0x1a4438086fd040e 0xbdc13082ad0e3e)) (q (w 0x41c40788a5136a 0x11141f7815502ae 0x3cc280833709da 0x3fc16580150cea) (w 0xbf40a9814d1bea 0x388c44840f38022 0x32c07980ad000a 0x37c05e802b01d6))) (q (q (w 0x3a408180a28197 0x1a643db8a1b0147 0xaa471d893c81d7 0x42c08b80b30512) (w 0xe041cb83830cea 0x440c48501066e 0x225437689c081e7 0x40c1d984930dfa)) (q (w 0xfbc45488ad108e 0x208c6588b3881ff 0x1c044bc86c90e12 0x20ea083c4af00da) (w 0x3fc08380b31caa 0x13b41cb84450cea 0x3ac280833701e6 0x37c0a983590196))))))))) (q (q (q (q (q (q (q (q (w 0x2f40158189029a 0x252405d40cb8022 0x1b1c25b84bd13b2 0x15744118afb0d8a) (w 0xa7432940bb885e 0x7fa075c43701bf 0x2b400240f38b3e 0x2862dc80a081ff)) (q (w 0x442cf83b70b9d 0x41c2138666820f 0x213a08fc011076e 0xeb42fb413781de) (w 0x4dc53284a50912 0x216c06880050116 0xf9a09cc0110772 0x1064427414b8022))) (q (q (w 0x129c29483ad07de 0x4dc09f8a65094a 0x216c1dc813910ae 0xa242bd41378022) (w 0x167c2d88ad90b26 0xfbc3768dc9084e 0x22c0ca87ef0cfa 0x19d41d980d1000a)) (q (w 0x1a2209cc855026e 0x28cc1c382070db6 0x2aaa0a7c1950cf6 0x1a1c12e8b0901f6) (w 0x20404386750fea 0x19d41d98139029e 0x20642d8855026e 0x12245e2811709d1)))) (q (q (q (w 0x16c464c8ad904fe 0x45e008859f045a 0x230435f838d0512 0x22c05e80d1032a) (w 0x4de06580d1000a 0x4e605880ad1cc5 0x444568d4d19ed 0xfbc06784e8829f)) (q (w 0x388c0c889b5183a 0x19d40a780ad000a 0x1bb433d89730272 0x65446087090cfa) (w 0x4471240cf8022 0xac09b8081019e 0xab2040c0bd0196 0x37d41658d871062))) (q (q (w 0xee408f40cf8022 0xee40808106823f 0x41c244840a8203 0x4e600883b914ca) (w 0x3a409c80b30ce9 0x22b40a588948273 0x65446086bf01aa 0x13cc11d414f8772)) (q (w 0x5566948441094e 0x4fc53281b50f59 0x1a040c980e901e2 0x22b444a81550e2a) (w 0x3520abc0110772 0xdc5c940d58d7e 0x29942528bcf0a52 0x354460819301d2))))) (q (q (q (q (w 0x22c00285b902ae 0xc4031814f00ee 0x9aa01bc0110772 0x22540378d9b085e) (w 0xecc1ca8ab508c6 0x228445488ad108e 0x1bb409b80810056 0x64c46087090cfa)) (q (w 0x34a445240d58196 0x23120a7c4af0c2a 0x1c2406a814f0cfe 0x64c33d88c112e6) (w 0xac01b86750166 0x4dc05e80810196 0x10941f780ce806f 0x23044b986ed0e12))) (q (q (w 0x1be2040c67b0cfa 0x202065c84902a6 0x47c0ca86751886 0x21b406880050116) (w 0xdc065802b10ce 0x2a5433a4081817a 0x64c33d89730c2a 0x16c406580810272)) (q (w 0x2f4015886710da 0x3e2040c03710c2 0x1eec21986751886 0x44424814d02a6) (w 0x52c61080fe8197 0x21a405e81890772 0xd3455740d5806e 0x35433a40f9895e)))) (q (q (q (w 0x21a405a80cb01f2 0x21b43fc80bd0102 0xdc430802b10ce 0x6242508c02806f) (w 0x1a3a040c037037a 0x12bc39b873b00c2 0x6243118c02817b 0x27a01bc0370102)) (q (w 0x3440024081810e 0x1a043d88196810f 0x4438489b10e2a 0x108c1d882a0813f) (w 0x19f41f986ed0dc2 0x17fa065c1971b9a 0xec01b40d1861a 0x3462dc80d081ab))) (q (q (w 0xee421584171be5 0x113c00940f98022 0x17423e849f0946 0x3c433a862f0f36) (w 0x4e00880e90206 0x3d42188041056d 0xb04710817a8083 0x13cc27b84f507de)) (q (w 0x176402085130842 0x19f446086ed0e12 0x24c0028da90c36 0x214442d8e270f72) (w 0x62410c80130c5e 0x2a433a40138022 0x10600980e90206 0x2a613c83570611)))))) (q (q (q (q (q (w 0x30fc1d580070309 0x18c05482090812 0x29c2db83dd00b6 0xf740314007800a) (w 0x241c17f40a9814e 0x109c07a84650b66 0x2ce424784010ef2 0x19d4584806b00ce)) (q (w 0x216c42785d90152 0x25cc34e8709000e 0x19f446088db12a6 0x146d4808b0cf6) (w 0xec02080130126 0x4e0538de1000f 0x10605380070096 0x10c00288f11085))) (q (q (w 0x20ec4c980410126 0x29c00380130062 0x389c0a340078076 0x1c3178189109e) (w 0x3c152852c8027 0xefa007c37b06ee 0x40c0c6835906b6 0x244a020c091004a)) (q (w 0x10e13e819906ae 0x824020804b8116 0x16c53e83ab0812 0x244012843d0206) (w 0x16dc1ee8005000e 0x4462e80a70026 0x213c1bf81468027 0x1e00980070312)))) (q (q (q (w 0x28a009c1ed002d 0x1c240aa4017829a 0x65c69288c1114a 0x1c240a740418116) (w 0x19ec46088a912e6 0x19d40458a111a4a 0x5c1ac803b0082 0x3492020c62f06b6)) (q (w 0x5c020888f1c9e 0x18bc0c4835906b6 0xdfc6318bce802f 0x1c0c480a30772) (w 0x44081867501d2 0x5546b740418c5e 0x2304384862f0096 0x53c69a405b8326))) (q (q (w 0x1c2433d89730096 0x16c33a81931182 0x4a02dc03b000a 0x14e4042807f057e) (w 0x301446580430612 0x16c317888f1122 0x64c33d89531466 0x1405380170082)) (q (w 0x4e01d8007015a 0x19d44c980b311e1 0x4c41d88430062 0x2b4002862f0076) (w 0x2fc0d64013814e 0x6a4523852c802f 0xd400b8041854a 0x6ec00381890b72))))) (q (q (q (q (w 0xdfc4e940178026 0x62400b80051a4a 0x2440128103000e 0x4c0c680a7087a) (w 0x1200bc35b06b2 0x5c44780ad1a4a 0x1c0c6835906b6 0x10f404880250206)) (q (w 0x6b200bc0a70026 0x16e401a8041001e 0x1f1a020c0070312 0x19e003805b86fe) (w 0x6c4033820f0095 0x10f404880250206 0x1040028017014e 0x393c021404b8026))) (q (q (w 0x104002804b180a 0x9421e8103002e 0x62405380130122 0x318c04d4013800e) (w 0x249c2ff807b0216 0x167c1bf8379045a 0x2e8c15385b10312 0x18bc00bc03b000e)) (q (w 0x5342b740438026 0x10c1f285448097 0x11407240138026 0x113c32783ab03be) (w 0x52c350847d08b2 0x389c01480f500ba 0x216c42b855d109e 0x2b4002820f0076)))) (q (q (q (w 0x19d4074800710aa 0x20cc078879b0206 0x10e0088013014e 0x3d430d83bb0b1d) (w 0x3a408186750086 0xec42d884f0312 0x2b4002820f10ae 0x4c42a80a71066)) (q (w 0x32a021c011000e 0x373423483fd00b2 0x186c57788f11ace 0x21440c4804301ea) (w 0x141078857109e 0x21540538833015a 0x12021c0070026 0x1bf43768dc90082))) (q (q (w 0x215407a86150766 0x40c01d885b000e 0x29c4198091004a 0x106009884f0086) (w 0x167c2a282a713a1 0x10e2d8803b08d6 0x9e411b8ce50891 0x186c0ca867d0d3a)) (q (w 0x12c6bb8005041e 0x3c433a879b0086 0x21540c480e90206 0x1040538833000e) (w 0x5a021c0110026 0x5e00380410172 0xc2411e8003058d 0x191c4a986950d46))))))) (q (q (q (q (q (q (w 0x94c190832b0cf6 0x352c4b78da91ace 0x5c002820f0c36 0x21440c480430172) (w 0x20cc00388550fea 0x4c01d885b014e 0xb9432440038082 0xc2418382530192)) (q (w 0x9e413b892b041a 0x1c044c386810d56 0x14107861b0c2a 0x51c00781031c4e) (w 0x16c40018091004a 0x21543fa88510312 0x213c0538833000e 0x104009803b10b6))) (q (q (w 0x1e1a484b48007 0x178435780d905e1 0x4e0018656801f 0x11041d9808f04d5) (w 0x5e25684a9085e 0x3043898c2f0f51 0xde468f40418022 0x2545c2404386fa)) (q (w 0x5cc1fb8476808b 0x30ca025c011001a 0x22cc0314059806a 0x12bc155405d82aa) (w 0x174033c67504e2 0x164002820f00d7 0x29c3e7855d06f2 0x33e43f38cab0fca)))) (q (q (q (w 0xec3f540598006 0xc02187df00b2 0x19ca02cc011159e 0x26b454a8587090e) (w 0x1ee05380630772 0x18625780611695 0x15e203fc3791a61 0x119c09a83050186)) (q (w 0xe3c030807e810b 0x1c2438688bd11b6 0x1e2203fc4af1a52 0x30b401982bd008a) (w 0x2294020871301ee 0xd42dc807f0182 0x4425780a7048e 0xde41be8d308067))) (q (q (w 0x22f446d838f00c2 0x12bc69487090e1a 0x1c0435580d6806b 0x2bdc20187a90083) (w 0xaac4dd89170e26 0x30440788a5136a 0x12bc0198005006a 0x10c02c807b0cea)) (q (w 0xdf42b340338022 0x19d41d982ab06f2 0x205c456842f00f6 0x10c02c80331152) (w 0xf940074033900a 0x2dc40218033001f 0x1c4a019c01f0022 0x26ec2178af7122e))))) (q (q (q (q (w 0x157403540358022 0x32ac3f280a70f9e 0x10e0018cf90fce 0x11605380331bc1) (w 0xecc155800f1325 0x20ec3f880310cea 0x1145b880a71082 0x29c019883b1962)) (q (w 0x27b2007c01f0022 0x2a4c1968c5f16e2 0x215c3cd87790076 0x76c0ec862f0022) (w 0x4e10c800f0026 0x142dc8a9500cd 0x1fac3f28043041e 0x4c00187cf19f2))) (q (q (w 0x14a40cd8a648067 0xee454a858709e2 0xaaa021c01100c6 0x2144f540458766) (w 0x1e9c454832d01ee 0x236c1c78045049e 0x19ac3558979117a 0x145438a87090e1a)) (q (w 0x10c02cc6750fa6 0x76c4dd81d9014e 0xec009800f0066 0x1c6c00240338056) (w 0x1f4c1d9800680c3 0x1e8c05380430cea 0x1f7c502889503b2 0x2244465888f0006)))) (q (q (q (w 0xcc01d801116e2 0x445678013001e 0xce00884a28027 0x13c2021c0110949) (w 0x4427440678022 0x1ee00881a080d7 0x13aa03fc011033d 0x443f940858022)) (q (w 0x24e0088a34811f 0x297a04dc0110971 0x445b940a38022 0x2b60088b5e8153) (w 0x3002059c0110ad5 0x4429440bf8022 0x3260088c2e8187 0x2bda065c011179d))) (q (q (w 0x4452240d98022 0x3c6008825881cb 0x2eda085c0110c19 0x44349411f8022) (w 0x4de00889bc826b 0x5a209cc0111be9 0x4466a41478022 0x54e0088cd2829f)) (q (w 0x2be20abc0111331 0x4470b415f8022 0x5a600881a282cb 0x2fd20bdc01105dd) (w 0x44338417f8022 0x61600884768303 0x2dba0c4c0110c55 0x4431a418b8022)))))) (q (q (q (q (q (w 0x58e0088162831b 0x29920c7c0110671 0x440d341938022 0x66e00881b68333) (w 0xf3a0cec01103a9 0x44073419f8022 0x35c2ae87a88023 0x39e2ae840281af)) (q (w 0x120d0c26f0449 0x9bc04e40998132 0x25604a8004813b 0x1d720d1c26f044d) (w 0x2f6c00241a584de 0x6b61378222834f 0x18b2064c0c90009 0x9bc53a41b184de))) (q (q (w 0x6d61378cf08367 0x120dbc26f0a89 0x564002416982d2 0x6e6642800482b3) (w 0xa620ddc26f055d 0x91c00241bd84de 0x25e04b8004837f 0xb520e4c6dd0009)) (q (w 0x14c00241cb84de 0x45e137811680a7 0x12068c0d10009 0x24401240058142) (w 0x286001833a804b 0x11e20eac3790a81 0xebc38941dd86fe 0x245c34580d90e32)))) (q (q (q (w 0x22f401a874483bf 0x77c38c87130ace 0x1a2c1bc80d9100a 0x2b5201ac37d122e) (w 0x1ec04280e909e6 0x2a042c45702de 0x10bc0428c3b06f2 0x941bf8a6d0766)) (q (w 0x5be1be81a9122e 0x18bc7138c5b05c1 0xd43e9829b02de 0x9404881a9014e) (w 0x1c6201ac0a10026 0x5be5de87130b1e 0xecc0b7813d03a9 0x6a4345820f004a))) (q (q (w 0xfdc5fe81d4827b 0x26ec0de81dd027a 0x4c01280a7006a 0x1c1201ac0ff0142) (w 0x4f648b868b01b2 0x5be3d381c300b5 0x4f43c381c700b5 0x6a401a888f02de)) (q (w 0xec00f80a10026 0x17ec42040138056 0xa5c0e5882d04ea 0x261c03e8bab07de) (w 0x10c426085150e2a 0x7c4214035887a 0x3fc0ec8799006a 0x10f400781db0eee))))) (q (q (q (q (w 0x4c41d80030faa 0xec4234003814e 0xe00980a70006 0x143c012822f061d) (w 0x26c44bc89491a52 0x157431087510eb2 0x12bc01280ba801f 0x1f9c32b8cf9001e)) (q (w 0x1fac3ef87e10f9e 0xdc50987d90fca 0x195a009c2fd0006 0x9fa01ac003006e) (w 0xc4c60983810886 0x167c2d887d90fbe 0x4040e4801a80b7 0x1b1c4a487df000a))) (q (q (w 0x167c116805b1046 0x1f6417e8013006a 0x1600180370fd6 0x2a5428c8d910035) (w 0x1afc45e8005036e 0xbf4116805b1046 0xd42cf85b10fb2 0xdc3f587e50026)) (q (w 0xc0a140058006 0x75c1b081688027 0x3ac17082b701b2 0xa040008e531222) (w 0x215c2ae8e270f72 0xc428884f10aa 0x143178013064e 0x1b0a01ac0b91526)))) (q (q (q (w 0x385442489110d0a 0x216c2ae800305fa 0x2a5442f405b841e 0x12ec3fd82cb008a) (w 0x2d4729879d0092 0x1fe4433886110d2 0x12bc57d40a18006 0xc9c17e8a950036)) (q (w 0x8ca05dc55d0173 0x2ec217806116c6 0x6fc01a80a1064e 0x2ee002822b05fa) (w 0x69c25d87d315f5 0x26ec06f878081d7 0x1e8c3e9800681bf 0x364075400790fa))) (q (q (w 0xecc06f8007012a 0x223c4658a9510fa 0x6fc05083270176 0x1401a822b05fa) (w 0x37bc2c680c28177 0x18c09180930326 0x26442b822b14d2 0x36458980e68127)) (q (w 0x24c00d80451376 0x229438980b90596 0x2ec448880f0182 0x6fc01a80a1064e) (w 0x24e115800505fa 0x2a741fc810f02cd 0x12bc0248a5b010a 0xc43080b51886)))))))) (q (q (q (q (q (w 0x21601280910352 0x3243458097034d 0x6a400181cf02ba 0x1ec0ac815a812f) (w 0x1c064895b0212 0x223c44888cb0766 0x940428327012e 0xc04981a90122)) (q (w 0x1417e81bf006a 0x18402c40078456 0x115c0c480770976 0x225421789af0e32) (w 0x1401a81bf115a 0xb9a042c00705fa 0x33435f84f71362 0x3643e6878d0716))) (q (q (w 0x11425484ad03a6 0x18400d80590766 0xc43680850132 0x225421788a1102e) (w 0x1401a88a9115a 0x62202cc00705fa 0x1c6422b84bb00ee 0x5c00d4061935e)) (q (w 0x252428a808582aa 0x1b1436389b113b2 0x1f3414e8bdd0d7e 0x26406c81d30f1a) (w 0xd402c89f500c2 0x21b400282fd037e 0x225421788a90006 0x57202cc007115a)))) (q (q (q (w 0x5240e7809503a6 0x21b444a805904be 0x1e0028003000e 0x217c02cc4af0089) (w 0x2d42ae820f00ba 0x1fe4433886110d2 0x2fda02ec2fd0006 0x83c02d890b06ae)) (q (w 0x244435f88e3052a 0x10bc0aa823280b7 0x2444363894900b6 0x1ca2030c007006a) (w 0x14641d689ff160a 0x29a403181230086 0x304389885705fa 0x35c4b6840280c7))) (q (q (w 0x23dc4dd80d9114a 0x18c00d83b3008a 0x203c19387130596 0xbf46b788a50182) (w 0x11746e5801a80c7 0x5cc1a783f709e6 0xc9c002806100c6 0xbf4003803500ba)) (q (w 0x223c02d889080c3 0xd402e832700c2 0x974370405b800e 0x1aac3778b3305ea) (w 0x2243948727176a 0x307c32889c700aa 0x2d4621855d041e 0x1fe4433886110d2))))) (q (q (q (q (w 0x1d6a02ac0031092 0xc9c2ae85af0e42 0x2cc301870480bb 0x150c2808161069e) (w 0x1860d480030306 0x14040b0834f0c85 0x1740608d810f12 0x7440e7815d00c2)) (q (w 0x9402a81a9000a 0xd4003805b0122 0x12ac25982c880bb 0x3f40828083176a) (w 0x1c9446485a911ee 0x301446582950766 0x200c445888f1122 0x9402a832700ba))) (q (q (w 0x1c17e805b0122 0x1d0c0428d2880ab 0xbf43af86f10e2a 0x21b445682951152) (w 0x180c38c405b8006 0x6742808161069e 0x73c654815d00ee 0x6a4012825f0292)) (q (w 0x22a4217829500b6 0x1544368895115a 0xd40028003000e 0x12bc0fc8b38800f) (w 0x16e043800680ab 0x4041dc85e5020d 0xb0202ec59f045a 0xab46c382b508ca)))) (q (q (w 0x10a4216827705ea 0x261c35586771292 0x12bc3948727008a 0xa2402e801b1b22) (w 0x21b4430820f022e 0x21243fc886310ce 0x146401a82fd0006 0x18e003805b036e)) (q (w 0x10e1d680e90085 0x216003803500b9 0x6c02a8d91111d 0x1b1c45e8949010a) (w 0xbf441183270d7e 0x6dc28c859f0b62 0x216031800700b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,97020761645101568965738525),(1,1581242),(2,1117019163908620343),(3,1117024664419778615),(5,12081004679),(7,2454453846526764058290300494741538),(8,118761685508243),(9,12483190848),(11,7464798344880946989632405809848352),(12,26296202859673312393682958),(13,14362787926),(14,1974503),(15,241),(16,124836680528061379620634655),(17,87421510402190),(18,704545),(19,58035339139938382456430656),(20,14429347855),(21,231),(24,118209714733110),(25,118761685827734),(26,1117019163908268087),(27,136352328269855),(29,2039994),(30,846809020918896792027456340023),(32,103669853607938883508887577),(33,118211593429015),(34,282281462375986494279235420192),(35,16174653495),(36,105562713768000),(37,117658415620211),(38,238),(39,19647110820264355939172366),(40,71946777681972486200700469567958466566),(41,1302574),(42,58490920464581568248086918747870658592),(43,1080982120619196528),(44,299615947693387219639214555168),(45,1117019163907776558),(46,1117025214175830130),(48,69520097532793058541486113),(49,9150620990733109616672),(50,4868347812305910135883642096189487),(51,14094516378),(52,1121499123834839191),(53,14765670602),(54,103371643899066700337438802),(55,106394622792065170369339424),(56,136904365752434),(57,20106906153539448682002546451022028822),(60,1042382087327481035551121268758),(61,87971601793174),(63,720663361889681550),(64,1288059732145463303),(66,9150620990736934821920),(71,450658537199416747288189943862),(72,1761313),(77,968386083359498375),(78,648596970684858415),(79,106695673542748769691623438),(81,1679514),(82,87971601817615),(83,1581239),(84,14765482123),(85,11142914320168420458531),(86,824246703410593939),(87,1950120765420855328),(88,131955825238128),(90,1080969470195408960),(91,7932942218294585385098),(94,913636323205020597603118276642),(95,6752224487990373728342),(96,16107331696),(97,14094516424),(98,1072111387911702669827462397966),(101,1035946125889290374),(103,3925396699438739902853580730893532985593356320),(104,98965778448430),(106,12886425631),(108,87421443252359),(109,7932942212246935855218),(110,118761685311602),(112,7932942225441410826304),(113,55315034689386229911437448),(114,14094393483),(118,13097638680886774136866),(119,8486470648441726771297),(120,828762947488833683),(121,9150670558927454339271),(122,1080966171660525626),(124,136904634458226),(127,46),(133,120958829617266),(134,1035946122064060530),(139,1085469776589766703),(140,2398324453402820730905),(143,8486470663287348846742),(150,963870386017198219),(151,105563317084184),(152,4132543599405718667321),(153,100615985537177),(154,87421711687819),(155,824246703410520199),(156,1035928528602734689),(157,1040449172807925874),(159,118761685434482),(160,8006751720834031911056),(162,2398328957002045448214),(163,9150666050926625734753),(164,1116998271174115361),(165,7748141471044366229518),(167,824246703410593945),(169,824246153520504977),(171,842260551761551505),(174,83567246057496),(175,118761685377159),(177,824246153520488512),(178,118210990121095),(182,299616250293804031866558930976),(184,102816283877515),(189,1117019163707097185),(191,1080992019110355094),(192,9187446939189165613191),(193,1035933477075992609),(194,963881381267652723),(195,127008022716563),(197,824246703410585742),(198,7748069404104479465486),(199,968376734893351047),(200,106394327558604793578184736),(204,716157013214765191),(205,102816619323506),(207,97021979058146242017361942),(208,126456052375599),(209,126455045472303),(210,1035943925054070831),(213,36573216069575572493426702),(214,71939609680754869359657007),(215,864793393640661025),(216,69520134534365949092315183),(217,8486470650642897723439),(218,8486344547652093501487),(219,132506319274031),(220,5829828732562004361246),(221,69520134538887691735285807),(222,72544035498885960337907759),(230,105563317993505),(248,94018043199622),(249,9150409306712719835270),(254,91277921235013572783104045),(257,16712081522),(259,23757471843),(261,86743637538542289527496718),(267,9150296712868308394014),(268,12483190880),(278,15839436914),(280,8486470663285670887574),(284,36574175471421786637598734),(285,120960776331378),(287,1860030631267131423),(301,1121496924475826326),(304,1823976541990764550),(307,8855279415932480438384),(308,237499880882190),(312,1035914781552861214),(313,11142342363015744405542),(317,3083225875400515832252913238269984),(318,16624574865262352122691598),(319,8892402629995918655633),(322,127008022519922),(325,105563586428961),(333,614090803521047506708350033967),(342,1540287703315832914),(346,1751926095852224527),(348,8855256894083166822423),(349,1824012830304206920),(352,1747451636638908488),(353,7489814991473813487630),(354,20106906153538239719257918478580187158),(357,6862796847897752903769),(363,102816619585650),(367,819754100241612915),(384,1121514518406955189),(385,31435871731103500308176927),(392,490943492311810092),(404,279805884528870633537433624608),(415,1121499123834781831),(423,14765252747),(424,3800466176179932749849),(438,34154552733070276901994527),(440,131950657454192),(462,1342132616232787978),(464,9150296712870456139806),(468,1360122824748253201),(469,14228750536),(474,968358042658750560),(476,14430134386),(493,102815008735374),(494,15504007282),(495,1022573837773095336522956595222),(500,842271545871089778),(504,31133418915257762749554702),(508,105563586494497),(514,124808731189362),(518,136349643120727),(521,1085488468690567222),(522,1532043),(542,12214255649),(544,1585329197751697440),(554,963886882650996851),(555,14161174642),(559,1103499570611110003),(565,15436898419),(567,5571209470626490474510),(569,849263441162063704976221536281),(574,119311441690777),(575,118211258835059),(602,12618117929805699014681),(605,87421443268750),(607,136905037021384),(611,136903762043084),(613,15168086130),(641,968386083359547545),(642,12081062060),(654,136905037152370),(663,102816619585708),(664,6899911046515666509959),(695,118207835979890),(699,1121528264047124661),(711,36574175471417937675730958),(714,842273747645841542),(715,864778550032515136),(724,13208337187767973240879),(736,12081004715),(743,9150670557827942711496),(748,1585333595798052896),(754,132505379938449),(756,842274297670066290),(768,129755929460851),(778,12618117938603604238358),(792,27381350458),(809,34155991687204313848217632),(812,87421577379936),(818,1117010367815245913),(823,12081004711),(826,14362820694),(827,3514711),(828,100067571810419),(831,1116998272918749241),(832,3547423),(833,14794739135668052885538),(834,1042382087290659613793833115686),(835,26576044090),(836,26844479546),(843,1121512317907263602),(845,842273747041992818),(846,3481903),(852,87421711753366),(853,3547447),(858,127558852329586),(859,842273196547858547),(864,842273745968218226),(868,3547457),(869,6899902032168378056819),(876,3252579),(881,102816619257970),(887,3514703),(889,121510129188978),(890,711649014735487006),(893,950359589014364275),(895,1657386792527863856),(898,1035908187906162790),(905,1080944184179867760),(908,1116972981198831736),(921,1974487),(938,34155991763778153507848224),(943,238048629882912),(944,1445717610041311280),(954,1121528264047395029),(971,131953476337776),(983,1121499123901980838),(986,828762946549137542),(1001,136353804386393),(1014,87971601793166),(1021,864771402066083904),(1032,8855401009271242760281),(1034,299615645461891771489036132384),(1036,4888650045273050160963861810184224),(1041,1441218405574565920),(1043,26297162157928485549760526),(1118,3383655),(1119,5387070839943407607833),(1120,3383583),(1125,1117019159009239136),(1126,1117019161626460249),(1127,69518842983037269615321177),(1131,2941215),(1132,4169256920475211399182),(1137,3383599),(1140,36574286124865180886564896),(1157,11142297321521979711530),(1160,11806425149669892284448),(1164,7464798280505647068122456495882272),(1177,16175136976),(1188,3514721),(1189,2892097),(1191,2951812344557387202574),(1193,3449143),(1194,124259646652586),(1197,80273610948704),(1200,2398292928205429145614),(1203,3383607),(1207,16926990828142991851642902),(1209,3449175),(1210,2810143),(1212,3383639),(1225,1117010367546597430),(1234,824241204979908742),(1241,963870386419859479),(1242,1080990361923018823),(1245,16107307089),(1251,13208413754460270542886),(1252,19647110820264355939139598),(1255,14508844000472858901004302),(1260,3481969),(1265,1116998272919207993),(1272,2398292928205697581070),(1277,120960373448863),(1279,13208332681418425950255),(1285,131953878524016),(1287,106394622792095407274688544),(1288,10551929453568162258958),(1289,9150449851754554531870),(1292,6309079233575879180302),(1294,1892567),(1299,102816283967647),(1303,1116998270905163831),(1305,3449191),(1308,7084297404314104045593),(1321,100616052662419),(1346,29319698144468883111936022),(1347,1117024663345430617),(1352,15168282811),(1353,136351925076083),(1356,8855121781696299016225),(1359,1116971880478531599),(1364,10551929453568162258970),(1371,1585388572453380128),(1377,842273746773524627),(1380,1080969473349263407),(1395,4169401058205423108110),(1399,34155733486820580227538966),(1419,120959836577951),(1422,1121530462130856089),(1434,4827785482278861670450123669446678),(1435,1441218407722131481),(1436,12987052816778589241376),(1448,183624683593798),(1480,56523849616816649693036575),(1482,122105197422654854925770786),(1483,115462278439071),(1484,102816485294234),(1502,5387097863744825712655),(1509,98416425255046),(1515,12322888965331752443921),(1527,11031603344631304355874),(1529,2398292928205697630240),(1531,279794095989347741577211330592),(1532,824252750724522122),(1535,824246153117778006),(1537,105563720744993),(1538,1035927976296177703),(1545,105563720646689),(1552,864777994169081871),(1561,98967590518814),(1562,105565197271104),(1569,1035945574924869696),(1573,594272881453273220781851115656),(1578,130857051840685),(1595,968383331963191431),(1611,463043376060961994285355622414),(1620,31133049948863736691679246),(1621,127004197142558),(1624,1080963972637270070),(1636,101167351849095),(1646,1504281447962853390),(1649,136351522848888),(1651,6715326496793754263686),(1660,1080950778497736734),(1671,968375087236694151),(1680,96723215973969593341706272),(1681,16175087786),(1684,1585329197751664672),(1690,9150620988537844391975),(1694,12322888959833321889823),(1698,1441214007527989280),(1701,1771099121151472033814),(1707,12618009843414642122777),(1713,1932106369059225632),(1715,14206428078128464511811598),(1719,8855473083357954695207),(1724,72542633375177580191539238),(1725,16926990828142991851642905),(1731,12987052816778924843040),(1736,13208332681419566800943),(1741,436896997509955606),(1742,12618036865013211652127),(1746,819741997224288271),(1748,1288055334098952214),(1758,4169450602748791087136),(1763,4169401058205087686688),(1776,102266796138550),(1784,7084369463005371957271),(1811,1286259),(1814,105563720712225),(1819,1859771),(1820,12987219458760961687582),(1822,1080943082922696719),(1826,9150666030035837517881),(1827,614090803521092542702476001312),(1831,86867861430287),(1832,1080950779504091151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568235 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6c3af87291b21 0x22a408b805d0512 0xd417e8063010a 0x1c02d81b70a32) (w 0x165c1f5803880bb 0x24cc07985cf0342 0x12411685e500fe 0x2f5c30a877b01d2)) (q (w 0x364439386ef0cee 0xc433886d10c2 0x167c01a800505fa 0x16c0db85190b62) (w 0x17401281a9000e 0x12636483888073 0x941448d910e52 0x5740308117064e))) (q (q (w 0x1860db8519039e 0x45c39482890091 0xc9c030888f1b22 0x6dc28c8035000a) (w 0x174012800700b6 0xe0467140058072 0x11c02e80050292 0x27fa002c003000e)) (q (w 0x259c45e83070086 0x310c01e4007841e 0xe606a87d6806b 0x1aa002c03b0009) (w 0x12a4098403d888a 0x1601580048087 0x11e411894b00a9 0x4b2024c0f700f1)))) (q (q (q (w 0x156c35a405b83ae 0xc01c405d8412 0x252455b851c8073 0x35146de86c70b32) (w 0x1f643ef87e700c3 0x1ae0028de080c7 0x224444787d304f5 0x256c09a87c080ff)) (q (w 0x5ec4304085839a 0xc06a87d4810f 0x18bc01c4089800a 0xc06a87d88073) (w 0x157416587548127 0x1f9c21787eb028e 0x32ac14a80630fca 0x24c06a87e70fbe))) (q (q (w 0xc07f80390112 0x2442029c0530073 0x438a87431232 0x214407a87b9018a) (w 0x2a4c3178e270052 0x4940298013052a 0x601d806b0072 0x12ea031c0c504d1)) (q (w 0x19946e3406b813a 0xec009800100a6 0x36459b87a88003 0x4505401390d2) (w 0x1e0403e80628003 0x14e44882951376 0xc2000c0010431 0xc7408f407d800a))))) (q (q (q (q (w 0x1fe416583b9001e 0x2d4436800310ce 0x2260a381250006 0x49409f84a71b8d) (w 0xe4000807d0112 0x1f600080f901fe 0x210402280611325 0xc41a87f11962)) (q (w 0x19d407f8001000a 0x164436406180fa 0xc3fc80b510ce 0x1f4c06c8a9e80b3) (w 0x157440b4089895e 0x18c04480450652 0x10bc14a81210766 0x22a42578dc6808b))) (q (q (w 0x40a38059008a 0x18403e867501fe 0x116015803b0072 0x4c5648e3d0189) (w 0x48400188690d92 0xb02009c0051086 0x31c2328425056a 0x1bc24683ef16a2)) (q (w 0x2a1c4da80cf0c2a 0x1c542ec80b10cea 0x51c00986f10e02 0x22644078039114a) (w 0x3fc00080051086 0xec0158045115a 0x129c18e88148027 0x1161dc813f023e)))) (q (q (q (w 0x3640eb8659029d 0x19d403f83b300a6 0x22440018861008a 0x4002883b0072) (w 0x4c44a80ff111e 0x494088807e8003 0x20ec01c88950002 0xc0098861000a)) (q (w 0x6015803b01fe 0x38c00481b901a1 0x1421e8115007e 0x6bc05e40138352) (w 0x51c00982950b8e 0x38b46018c1319f2 0x1421e80250fbe 0x15743ec87cf0002))) (q (q (w 0xc01b87eb0fca 0xc0d78caa8027 0x4c00180370002 0x54c09a81f28027) (w 0x17c52981f28073 0xc1fc814f0316 0x4c0d481370072 0x1160028001087a)) (q (w 0xc14581330399 0x4c0028001087a 0x7043d44013808a 0xe404687c90316) (w 0x3040d481370e26 0x71435487c88073 0xe454c87890222 0xdc00988690fce)))))) (q (q (q (q (q (w 0x14000843d0006 0x17c3da40018076 0xd140a7818b01e2 0x58c0e780848007) (w 0x4bc1fc817d02a6 0xe0d481370006 0x2e52002c13912b5 0x4d445f40138576)) (q (w 0x6a40e6812f026e 0x19c0d28184806f 0x600f80008073 0xdac000403b86aa) (w 0x14e1ba8000808b 0x202cc2cf0001 0x90c000405f86de 0x1be126800080c3))) (q (q (w 0x203ec3e90001 0x5dc000407f82f2 0x2260b58000810b 0x2049c1750001) (w 0xb5c000409586ca 0x2661b98000812f 0x23a050c3630001 0x2a4000408f8076)) (q (w 0x2ce01d86868153 0x18c205cc03b0d11 0x2a4400040bb8076 0x31e5618000817b) (w 0x2064c52f0001 0x14c400040cd81ca 0x3460858000819f 0x206ac1b10001)))) (q (q (q (w 0x6d400040d78366 0x38e0ab800081bf 0x2072c2670001 0x5c400040e78d36) (w 0x3c64fd800081d7 0x2079cb170001 0x2e5c00040f58d6e 0x3f671b800081ef)) (q (w 0x2080cc550001 0x1a400041058f5e 0x41e360800080d3 0x2084c6cb0001) (w 0xec239410b992e 0x47e5c88000822f 0x2092c1bb0001 0x384000412d8dc6))) (q (q (w 0x4c65cc800081c3 0x2099ca270001 0xec1ce41358bd2 0x4f623f8000826f) (w 0x206dc0db0001 0x16540004027804e 0x51e19f80008287 0x20a4c18f0001)) (q (w 0xec028415387b6 0x1460cd80008077 0x202bc0570001 0x2dc0004155882a) (w 0xf61f7803c8003 0x33e450984af001d 0x1f9c3e787e50fd6 0x1fac6ce88a8801f))))) (q (q (q (q (w 0x6c0368993095e 0x16002871880db 0x34a205bc0531805 0x45c25a4017802e) (w 0xde01b83f882af 0xea0accbf90045 0x21b201dc1030102 0x4c42824035806a)) (q (w 0x342040c0950132 0x20d2068c4570de6 0x308462187d9104e 0x10bc2c741318036) (w 0x11f40198861075a 0x25bc3ce801b01d2 0x20d41078d7b0606 0x30d20adc55d01fe))) (q (q (w 0x27c20aec0450132 0x57414a82370116 0x3fa0b0c08101fe 0x5c3ef416391b2) (w 0x238c37789490e6e 0x3fc14a890b0d3e 0x178c45e89fe82cf 0x83c4888bf70d7e)) (q (w 0x95c5f7813682d3 0xc8c3ef8dbd026f 0x9c40b38169063e 0x58c01480830036) (w 0x1f843f287d5041e 0x3fc0ae81610f9e 0x574030879682bb 0x2dc0ae80c10212)))) (q (q (q (w 0x5fa0aec01f008a 0xc74313830701d2 0x5863078301098e 0x348a0aec05f02b9) (w 0x351461040a18142 0x26c51741639ca2 0x219c33c811e8137 0x11404280ff114a)) (q (w 0x59e235815d0142 0x83c13e85e31b21 0x28cc08180ff02ce 0x5740a68aa90cf6) (w 0x2aa446086bf02c6 0x284022814d01fe 0x312a0b1c46b02ba 0x11f401f816502be))) (q (q (w 0x21a438981190f52 0xfe07f8ac90512 0x2f405081610015 0x26a08cc09908d6) (w 0x21b44e3815b075a 0xfc14a87fb0232 0x83c13b809900ea 0x254c519869d02ce)) (q (w 0xa40ca867b0cfa 0x28405e81630036 0x224042807f008a 0x5740a6846b01fe) (w 0xa541078960807f 0x1d8203ac0ff0fb2 0xa541398d45026e 0x252439b801680ff))))))) (q (q (q (q (q (q (w 0x1fc34f88e30dde 0xc8c18f87df19f2 0x20c00d827102d2 0x2843f380750052) (w 0x1f9410780450fb2 0x3fc01f87cf0fc2 0x28200bc15d08d6 0xb7c085403f88d6)) (q (w 0x369407f884300be 0xfc0428045106a 0x57407f80170faa 0x7a405587f8802f) (w 0x5e0158016807f 0x180203ac4a71c71 0x104a03fc3f700de 0x2a2041cd8709e6))) (q (q (w 0x60422087fb09e6 0x634263844f013e 0x308443080b5027a 0xac06b80a710d2) (w 0x2692042c01701fe 0x1a43ba818102aa 0x2c409e810b098e 0x21407f80d70052)) (q (w 0x28e2034c0170056 0x391c3ce831d019e 0x52c22783ab02ca 0x21b4430813901de) (w 0x18e403f4085814e 0x324085407f8152 0xa404c813d010a 0xac00b806901fe)))) (q (q (q (w 0x2c72034c0170162 0x69422f879d094e 0x310c0a583f115ce 0x21a4610886110be) (w 0x3fa042c0a710ce 0x5c0a38143023e 0x21404c814706e2 0x5c03480ff00fe)) (q (w 0x12bc0b640858056 0x21b4430885f0113 0x47a04dc86710d2 0x26c07f80990192) (w 0x64401e409f814e 0x1c0438a8d3d055a 0xcbc1c5403d8de2 0x2845ca875e8143))) (q (q (w 0x65407d815104c2 0xf436486811b52 0x22943e48371002a 0x39444568885150e) (w 0x26c04f8899101e 0x29c07f805300fe 0x214034802b002e 0x34a42538032802b)) (q (w 0x3140318715075a 0x35c01486f5024e 0xce05387d9052a 0xf62bb80991865) (w 0x1f7401e80890fd5 0x3fc00b807f0066 0x33e43f3802b0fca 0x7c00a87df002a))))) (q (q (q (q (w 0x36a44ba8614802b 0xce0538086802f 0x41200ac0b70029 0x11400a403d868a) (w 0x18e0f88108802b 0x6c0a484c70022 0x2692008c0150126 0x445ff819901be)) (q (w 0x4600a809301fe 0x1fb403d802d0139 0x8c63b809c80d3 0x21607f81130a06) (w 0xf405f8cc90345 0x794042801b068a 0x1fc015801100d2 0x3fc04980530146))) (q (q (w 0x48c0cc4011802a 0x2d42588a84807b 0x2184621879d1be2 0x358c6024085890a) (w 0x2fcc27980878d8e 0x4cc0788237071a 0x3fc14a8bcb01a6 0x26e50c81328113)) (q (w 0x3dc040858b0099 0x16414a809b0df6 0x22401180770136 0x3040718085052a) (w 0xac00880ff00c6 0x2fca02cc01501ea 0x20614a8d45010e 0x2044192819f0715)))) (q (q (q (w 0x20444887a91086 0xe8c22a80f109e6 0x21411b8585097e 0x364084818501d2) (w 0x28c02c80090332 0x44242801501fe 0x16600a80930056 0x18c02984bb03c9)) (q (w 0x3fc00a8069013a 0x18402f85c080d3 0x3d403480090212 0x540498059002a) (w 0x50c2c5809480b3 0xe607f807f0072 0x24c01c8099028d 0x12140158059009a))) (q (q (w 0x1fb2008c0150022 0xe6046802300b6 0x18a02cc02710d1 0xa2c1fc803901c6) (w 0x1fb4016809100a6 0xb600a81a900f6 0xc0e6405b8022 0x24c03d805b0222)) (q (w 0xe00881a9002a 0x4600a80f500c5 0x4740c384590461 0xf7c474405b802a) (w 0x1a40718df113c6 0x21b459c84af0e12 0x544308835016a 0x371a030c00d0006)))))) (q (q (q (q (q (w 0x38c0354063881a 0x1243d1400d801a 0x18c36188951076 0x18414a840d1a42) (w 0x5400680c10006 0x16c00d404981fe 0xb12008c0110092 0x43c00d87d313c6)) (q (w 0x9c01180e90246 0x218441a80b510da 0x26a013c00910d2 0x5407f80290cf2) (w 0x1dc4a740498012 0x36408789bb0046 0x16e013829500c6 0x364074840d00f1))) (q (q (w 0xea403b87810046 0x1afc36188e304ea 0x225433f883b1222 0x6c0c283ef00b6) (w 0x9c07f82950092 0x2408482370006 0x12202dc0150022 0x9c07f803d1592)) (q (w 0xf600a80030022 0x13d469080a10025 0x366c039819f09ee 0x203c44c82b90f52) (w 0x38f44a74013915a 0x4c06c8ac91376 0x2a1c1f780530f92 0x391401e801b030a)))) (q (q (q (w 0x42411b805b1122 0x44013800901fe 0x5404980150006 0x17c04c866e8023) (w 0x12c0f9811b018e 0x44001801501c2 0x1fc0a1809a8027 0x9e00a80ff0052)) (q (w 0x26c099807702b1 0x3fc013804b0286 0x1fc3894027802a 0x3fc01382950182) (w 0x502009c0130022 0xbc0af8d0f00a6 0x2bc3788420804f 0x24013818507de))) (q (q (w 0x8c03b819900f6 0x1640cc89bb0242 0xa600481210046 0x9c54382c30309) (w 0x22444dd80770012 0x8c03d81990052 0x5407f80130242 0x5404980110006)) (q (w 0xc049802c8007 0xdc02c4009802a 0x6a43f680ad029e 0xc00a80930012) (w 0x1c2001c045003e 0x46001800981fa 0x3e40a3812b01a9 0x3fc015809900a2))))) (q (q (q (q (w 0x2600180090006 0x3340948bcb01a1 0x4e00183b90ade 0x37405d802100e9) (w 0xfc07f82950006 0x1afc36388e31292 0x4c1428e471222 0x38b400489e301fe)) (q (w 0x32a009c00300ae 0xc50e8ce70772 0x843f240138026 0x2ec36c8207000e) (w 0x3fc1dc80310166 0x1afc471803f0006 0xa1472382951222 0x278c00180570026))) (q (q (w 0x1e07f8e2d0012 0x1a0401d8da5032d 0x8241d684910e02 0xf74655813b035a) (w 0x6c00180ff0b6e 0x210c6b780188027 0xa6c6e387e71ca2 0x5671689e31c8e)) (q (w 0x4c26581010015 0x1f4c00a85b707ba 0x3fc003801b1366 0x1e71680090006) (w 0x21843ce835110cd 0x45c6ab40138fb2 0x1f7c3ea82710fd6 0x7400981450f22)))) (q (q (q (w 0x1c399801b1366 0x278c00180ff1c5a 0xc7409a40078012 0x371a009c0331c8e) (w 0x39a00ac7df0742 0xdb40278237029a 0xa5400180150116 0x22c237401581fe)) (q (w 0x5418e8217024a 0x5600180ff052a 0x1ea444283f11149 0x15c3f38e511122) (w 0x3fc7168013002a 0x1c00f802b0006 0x10401a40078012 0x3e2004c79d10ce))) (q (q (w 0x391a009c0030056 0x278c048801f0056 0xac04240138026 0xc10180130036) (w 0x5402983f8802b 0xc1c02e8620802b 0x1c044bc86ab0ea2 0xf7459a83ad1aae)) (q (w 0x21b400484b10b6e 0x6c6f8801513c6 0x3fc00188610026 0x1fb2004c8350f3a) (w 0x41a009c0590b2e 0x2fe408340158126 0xc04b80930266 0x7627980f28033)))))))) (q (q (q (q (q (w 0x25c00380eb0031 0x2600180090033 0x33409181f10001 0x24c1dc80db0ade) (w 0x19c34b81328003 0x1c42c385890126 0x73c0974021809a 0x1c00180208047)) (q (w 0xc440fe8846800f 0x233423483d3119e 0x10bc6e386ff0ca6 0x1afc4718295141e) (w 0x1b1c4a486c513b2 0x232c34240219222 0x20ec602888f112a 0xac010800301fe))) (q (q (w 0x15c04889110d86 0x278c00480ff0006 0x55c4564027800e 0x8442187a9136a) (w 0x8c07f829b0006 0x2407f802b0536 0x9c00d800713c6 0x1e0018019003e)) (q (w 0x1f543ef80470fd5 0x11400340098b3e 0x60018000800f 0xed42798aef0de9) (w 0xa544e7401981d2 0x21846028e4f1122 0x22c4e440218fbe 0x284446b89fe8047)))) (q (q (q (w 0x1f9c72889b5114a 0x4c4222814a804f 0x3b2014c0ff1842 0x25bc1038253063e) (w 0x28441058d671a96 0x35bc44c80270206 0x1f9c4348e51101e 0x1ed2013c0ff0006)) (q (w 0xd140968051022a 0xc003809704b6 0x6411d402d8022 0x1c07f813f01ba) (w 0x6600183b9019a 0x11f426483f50185 0xee402b810d0032 0x6601580070006))) (q (q (w 0x8c1938d351a95 0x40c0108029052a 0x1f7a010c01b01fe 0x6c0138021001e) (w 0xb401580030032 0x32c411c801a801f 0x210c4208da5052a 0x20d441d8031108e)) (q (w 0xac00180ff001e 0x5c433400f805a 0x6ac454401790da 0x10c24840198116) (w 0x83c1d985a912de 0x11140c684290032 0x19ec4b98a3300da 0x40c07f808b1b52))))) (q (q (q (q (w 0x16f407f80170036 0x3c399801b0206 0x25ba00bc02b005a 0x40c00b867f180a) (w 0x3c399801b01fe 0x2200bc02b005a 0x16c400b87d91426 0xb400787330036)) (q (w 0x1c24213823e8013 0x1dda00bc0551032 0x3fc144829304fe 0x1a0c12880828033) (w 0x643af80b90e2a 0x8b400b8333065e 0x16c400180ff0b3e 0x21041d9883d0fe2))) (q (q (w 0x20d441d88471326 0x1ccc00d80090faa 0x26007802d0056 0x4d419e80990015) (w 0x240968051000a 0x1c001802b005a 0x21a42ae8d78800b 0x1605b80048013)) (q (w 0x337428983ef0039 0x2e05786f10e2a 0x36407280390e25 0x4002400f8182) (w 0x1dc2178ca88003 0xe43f68705011e 0x38c06c81d701fe 0xe44ad801b000e)))) (q (q (q (w 0x3c00982950126 0x75c06c80e30002 0xac002800701fe 0x21b41078008801f) (w 0x26a004c83510ce 0x340018bbd00fa 0x2552006c0ff000e 0xfdc1a7806f080a)) (q (w 0x2a009c0eb019a 0x34087815300ee 0x1c00180ff0026 0x244dd8ac9000a) (w 0x44000801b037a 0x194015800f01fe 0x2b244dd80010036 0x601580ff001e))) (q (w 0xa2c4dd80a51951 0x10f400781831592 0x3fc00081a9004a 0x600f802b000a) (w 0x1400081110029 0x2280070006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h39 h55 h59 h61 h84 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2568235 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3996,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z910 82),(R u34 Z1916 34),(R u126 Z2992 126)⟩,⟨⟨(R u39 Z315 39),Z4117,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1178,(R u98 Z2160 98),Z3467⟩,⟨Z530,Z1355,(R u126 (R u109 Z2365 109) 126),Z3724⟩,⟨(R Z694 u30 30),(R u126 (R u94 Z1545 94) 126),(R u117 Z2732 117),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4020,(R u1 Z102 1),(R u1 Z102 1)⟩,Z963,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z357,Z4149,Z357,Z357⟩,Z1211,(R Z2220 u123 123),Z3543⟩,⟨Z555,Z1398,Z2541,Z3784⟩,⟨(R Z773 u95 95),(R u98 Z1735 98),(R u117 Z2782 117),Z3929⟩⟩,⟨⟨⟨Z174,Z4044,Z174,Z174⟩,(R u117 Z1053 117),(R (R Z2061 u103 103) u112 112),Z3317⟩,⟨(R u1 Z414 1),Z1248,Z2242,Z3615⟩,⟨Z610,Z1426,Z2623,Z3831⟩,⟨Z789,Z1792,(R (R Z2880 u55 55) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4070 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),Z2117,Z3399⟩,⟨(R Z483 u2 2),Z1286,(R u109 Z2313 109),Z3665⟩,⟨(R u109 Z648 109),(R u94 Z1479 94),Z2654,Z3869⟩,⟨(R Z826 u112 112),(R u98 Z1836 98),(R u61 Z2929 61),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,Z1929,(R u126 Z2998 126)⟩,⟨⟨(R u39 Z319 39),Z4122,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1182,Z2179,Z3495⟩,⟨Z539,(R (R Z1367 u31 31) u59 59),(R u127 (R u109 Z2424 109) 127),Z3758⟩,⟨Z724,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u117 Z2739 117),Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4027,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z967 u84 84),(R u39 Z2013 39),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z386,Z4156,Z386,Z386⟩,Z1218,Z2224,Z3561⟩,⟨Z559,Z1402,(R u34 (R u18 Z2561 18) 34),Z3792⟩,⟨Z777,(R u98 Z1742 98),(R u126 Z2793 126),Z3936⟩⟩,⟨⟨⟨Z194,Z4050,Z194,Z194⟩,(R u117 Z1064 117),Z2068,Z3324⟩,⟨(R u1 Z423 1),Z1262,Z2258,Z3619⟩,⟨Z615,Z1433,Z2630,Z3847⟩,⟨Z793,Z1799,Z2898,Z3957⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4075,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),(R u34 Z2128 34),Z3437⟩,⟨Z512,(R u18 Z1303 18),(R (R u109 Z2323 109) u125 125),Z3680⟩,⟨(R u109 Z653 109),(R u94 Z1528 94),Z2670,Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z2946,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,(R u98 Z1938 98),(R u126 Z3010 126)⟩,⟨⟨Z331,(R Z4137 u112 112),Z331,Z331⟩,Z1189,(R (R Z2195 u47 47) u59 59),Z3505⟩,⟨Z544,Z1381,(R (R Z2458 u47 47) u64 64),Z3762⟩,⟨(R Z746 u47 47),(R u94 Z1643 94),(R (R u117 Z2748 117) u125 125),Z3919⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R u39 Z2020 39),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨Z400,Z1228,Z2230,Z3578⟩,⟨Z565,Z1410,(R u98 (R u82 Z2587 82) 98),Z3816⟩,⟨Z781,(R u39 Z1752 39),(R u127 (R u117 Z2834 117) 127),Z3941⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4057,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,Z2093,Z3333⟩,⟨(R u65 Z446 65),Z1268,(R Z2270 u112 112),Z3635⟩,⟨Z620,(R Z1442 u84 84),(R Z2641 u123 123),Z3858⟩,⟨Z797,(R u34 Z1812 34),(R Z2909 u128 128),Z3962⟩⟩,⟨⟨⟨Z261,(R Z4085 u112 112),Z261,Z261⟩,Z1135,(R u34 Z2135 34),Z3452⟩,⟨Z518,(R u82 Z1323 82),(R (R u109 Z2328 109) u125 125),Z3688⟩,⟨Z658,(R u94 Z1534 94),Z2681,Z3898⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1856 39),(R (R Z2959 u123 123) u125 125),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4014,(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,(R u98 Z1950 98),Z3091⟩,⟨⟨Z343,Z4145,Z343,Z343⟩,Z1197,Z2214,Z3536⟩,⟨Z548,(R (R Z1392 u95 95) u123 123),Z2488,Z3769⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2753,Z3923⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,Z1037,Z2053,(R u126 (R u94 Z3223 94) 126)⟩,⟨Z404,(R Z1234 u84 84),Z2236,Z3591⟩,⟨Z597,Z1418,(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨Z785,Z1770,(R u127 (R u117 Z2847 117) 127),Z3945⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4062,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),(R u109 Z2103 109),Z3341⟩,⟨(R u65 Z452 65),Z1277,(R u109 Z2304 109),Z3642⟩,⟨(R Z643 u45 45),(R u61 Z1466 61),(R Z2646 u123 123),Z3863⟩,⟨Z809,(R u98 Z1826 98),(R u61 Z2917 61),Z3966⟩⟩,⟨⟨⟨Z308,Z4097,Z308,Z308⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),Z3462⟩,⟨Z524,(R u94 (R u82 Z1331 82) 94),(R (R Z2354 u45 45) u62 62),Z3716⟩,⟨(R u109 Z664 109),(R u126 (R u94 Z1539 94) 126),(R Z2697 u84 84),Z3902⟩,⟨(R u18 Z894 18),Z1905,Z2965,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3999 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z912 82),(R u34 Z1922 34),Z2994⟩,⟨⟨(R u39 Z316 39),Z4118,(R u39 Z316 39),(R u39 Z316 39)⟩,(R Z1179 u95 95),(R u98 Z2163 98),Z3488⟩,⟨Z531,(R (R Z1363 u31 31) u59 59),(R u126 Z2374 126),Z3745⟩,⟨(R Z695 u30 30),(R u126 (R u94 Z1546 94) 126),(R u117 Z2733 117),Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4023,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z964 u84 84),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3111⟩,⟨⟨Z377,Z4150,Z377,Z377⟩,Z1212,(R Z2221 u123 123),Z3553⟩,⟨Z556,Z1399,(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R Z774 u95 95),(R u98 Z1736 98),(R u117 Z2783 117),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z176,Z4046,Z176,Z176⟩,(R u117 Z1058 117),(R (R Z2062 u103 103) u112 112),Z3318⟩,⟨(R u1 Z415 1),Z1251,Z2252,Z3616⟩,⟨Z612,Z1427,Z2624,Z3832⟩,⟨Z790,(R (R Z1794 u97 97) u103 103),(R (R Z2881 u55 55) u64 64),Z3953⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4071,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),(R u34 Z2119 34),Z3412⟩,⟨Z497,Z1288,(R u109 Z2315 109),Z3668⟩,⟨Z650,(R u94 Z1481 94),Z2656,Z3870⟩,⟨(R Z827 u112 112),(R u98 Z1837 98),(R u61 Z2930 61),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u98 Z1932 98),Z3001⟩,⟨⟨(R u39 Z320 39),(R Z4133 u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1184,Z2185,Z3496⟩,⟨Z541,Z1369,(R u127 Z2427 127),Z3759⟩,⟨Z725,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u117 Z2742 117),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),(R u39 Z2014 39),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z391,Z4162,Z391,Z391⟩,Z1222,Z2226,Z3572⟩,⟨Z560,Z1403,(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2794 126),Z3937⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4051,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u117 Z1065 117),Z2080,Z3325⟩,⟨(R u1 Z426 1),Z1264,Z2259,Z3620⟩,⟨Z616,Z1436,Z2632,Z3848⟩,⟨Z794,(R u34 Z1800 34),Z2904,Z3958⟩⟩,⟨⟨⟨Z244,Z4076,Z244,Z244⟩,(R u94 (R u82 Z1119 82) 94),(R u34 Z2131 34),Z3439⟩,⟨Z513,(R u82 Z1316 82),(R (R u109 Z2325 109) u125 125),Z3683⟩,⟨(R u109 Z654 109),(R u126 (R u94 Z1530 94) 126),Z2673,Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2947,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4011,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z937,(R u98 Z1942 98),Z3015⟩,⟨⟨Z332,(R Z4138 u112 112),Z332,Z332⟩,Z1190,(R (R Z2196 u47 47) u59 59),Z3506⟩,⟨Z545,(R Z1388 u95 95),(R (R Z2459 u47 47) u64 64),Z3763⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1657 u95 95) u128 128),(R (R u117 Z2750 117) u125 125),Z3920⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),(R u39 Z2021 39),(R u126 Z3220 126)⟩,⟨Z401,(R Z1229 u84 84),Z2231,Z3579⟩,⟨Z585,Z1412,Z2594,Z3817⟩,⟨Z782,(R u39 Z1763 39),(R u127 Z2837 127),Z3942⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4058,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),Z2094,Z3335⟩,⟨(R u65 Z447 65),Z1271,(R Z2271 u112 112),Z3637⟩,⟨Z621,(R Z1446 u84 84),(R Z2642 u123 123),Z3860⟩,⟨Z804,(R u34 Z1813 34),(R Z2910 u128 128),Z3963⟩⟩,⟨⟨⟨Z267,Z4088,Z267,Z267⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2137 34),Z3454⟩,⟨Z519,(R u94 (R u82 Z1325 82) 94),Z2329,Z3697⟩,⟨(R u109 Z659 109),(R u126 (R u94 Z1535 94) 126),Z2690,Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1877 u45 45) u53 53),(R (R Z2960 u123 123) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4017,(R u1 Z99 1),(R u1 Z99 1)⟩,Z960,(R u39 Z1959 39),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z348 u103 103),Z4146,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1200,(R Z2217 u123 123),Z3539⟩,⟨Z550,(R (R Z1393 u95 95) u123 123),(R Z2513 u53 53),Z3771⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),Z2769,Z3924⟩⟩,⟨⟨⟨Z141,(R Z4041 u112 112),Z141,Z141⟩,(R Z1046 u53 53),Z2056,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z405,Z1235,Z2239,Z3596⟩,⟨Z598,Z1421,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z786,Z1780,(R u127 Z2850 127),Z3946⟩⟩,⟨⟨⟨Z218,Z4063,Z218,Z218⟩,(R u18 Z1095 18),Z2106,Z3359⟩,⟨Z455,Z1280,(R u109 Z2306 109),Z3656⟩,⟨Z645,(R u61 Z1467 61),Z2647,Z3864⟩,⟨Z811,(R u98 Z1827 98),(R u61 Z2918 61),Z3967⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4099,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1167,(R u98 Z2154 98),Z3463⟩,⟨Z525,(R u94 (R u82 Z1332 82) 94),(R u126 (R u109 Z2361 109) 126),Z3719⟩,⟨Z665,(R u94 Z1540 94),(R Z2699 u84 84),Z3903⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),Z2968,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4000 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z914 82),(R u34 Z1923 34),Z2995⟩,⟨⟨Z317,Z4120,Z317,Z317⟩,(R Z1180 u95 95),Z2170,Z3489⟩,⟨Z532,(R (R Z1364 u31 31) u59 59),(R u126 Z2375 126),Z3747⟩,⟨(R u94 Z703 94),(R u94 Z1547 94),(R u117 Z2736 117),Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4025 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z965 u84 84),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3112⟩,⟨⟨Z378,Z4154,Z378,Z378⟩,Z1216,(R Z2222 u123 123),Z3559⟩,⟨Z557,Z1400,(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨(R Z775 u95 95),(R u98 Z1737 98),(R u126 (R u117 Z2787 117) 126),Z3933⟩⟩,⟨⟨⟨Z185,Z4047,Z185,Z185⟩,(R u117 Z1059 117),Z2064,Z3321⟩,⟨(R u1 Z417 1),Z1259,Z2253,Z3617⟩,⟨Z613,Z1430,Z2626,Z3833⟩,⟨Z791,(R (R Z1795 u97 97) u103 103),(R (R Z2883 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4072,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u34 Z2122 34),Z3420⟩,⟨(R Z510 u66 66),(R u18 Z1290 18),(R u109 Z2317 109),Z3670⟩,⟨(R u109 Z651 109),(R (R Z1499 u95 95) u125 125),Z2664,Z3872⟩,⟨(R Z829 u112 112),(R u98 Z1838 98),(R u61 Z2931 61),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,Z926,(R u98 Z1936 98),(R u126 Z3003 126)⟩,⟨⟨Z328,(R Z4134 u112 112),Z328,Z328⟩,Z1186,(R (R Z2191 u47 47) u59 59),Z3498⟩,⟨Z542,Z1370,Z2450,Z3760⟩,⟨Z726,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u117 Z2745 117),Z3916⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z973 18),(R u39 Z2016 39),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z395,Z4163,Z395,Z395⟩,Z1223,Z2228,Z3575⟩,⟨Z562,Z1404,(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨Z779,Z1746,Z2795,Z3938⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4054,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u117 Z1069 117),(R Z2089 u45 45),Z3327⟩,⟨(R u65 Z440 65),Z1265,Z2265,Z3632⟩,⟨Z618,Z1439,Z2633,Z3849⟩,⟨Z795,(R u34 Z1803 34),(R Z2906 u128 128),Z3959⟩⟩,⟨⟨⟨Z249,Z4077,Z249,Z249⟩,(R u94 (R u82 Z1120 82) 94),(R u34 Z2132 34),Z3445⟩,⟨Z516,(R u94 (R u82 Z1319 82) 94),(R (R u109 Z2326 109) u125 125),Z3684⟩,⟨Z656,(R u94 Z1532 94),Z2678,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z2948,Z3981⟩⟩⟩,⟨⟨⟨⟨Z88,Z4012,Z88,Z88⟩,Z938,(R u98 Z1943 98),Z3071⟩,⟨⟨Z334,(R Z4139 u112 112),Z334,Z334⟩,Z1191,Z2198,Z3517⟩,⟨Z546,(R (R Z1389 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3764⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R (R u117 Z2751 117) u125 125),Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4035,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z985 18),Z2025,(R u126 (R u94 Z3221 94) 126)⟩,⟨Z402,(R Z1230 u84 84),Z2233,Z3582⟩,⟨Z588,Z1413,Z2604,Z3823⟩,⟨Z783,(R u39 Z1764 39),(R u127 Z2841 127),Z3943⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4059,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1082 18),(R u109 Z2096 109),Z3337⟩,⟨(R u65 Z449 65),Z1273,(R Z2275 u112 112),Z3639⟩,⟨Z630,Z1447,(R Z2644 u123 123),Z3861⟩,⟨Z805,(R u34 Z1814 34),(R Z2911 u128 128),Z3964⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4091,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),Z3458⟩,⟨Z521,(R u82 Z1328 82),Z2342,Z3704⟩,⟨(R u109 Z660 109),(R u126 (R u94 Z1536 94) 126),(R Z2695 u84 84),Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),(R u117 (R u109 Z1886 109) 117),(R (R Z2961 u123 123) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4018,(R u1 Z100 1),(R u1 Z100 1)⟩,Z961,(R u39 Z1971 39),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z349 u103 103),Z4147,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1202,Z2218,Z3540⟩,⟨Z551,Z1394,(R u117 Z2525 117),Z3773⟩,⟨(R Z771 u95 95),(R u34 Z1723 34),(R (R Z2778 u53 53) u62 62),Z3925⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4042,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1048 u53 53),(R (R Z2058 u103 103) u112 112),(R u127 Z3260 127)⟩,⟨Z406,Z1236,Z2240,Z3613⟩,⟨Z603,Z1423,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨Z787,Z1781,Z2859,Z3947⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4065,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),(R u109 Z2109 109),Z3363⟩,⟨Z460,Z1282,(R u109 Z2307 109),Z3661⟩,⟨Z646,(R (R Z1468 u30 30) u31 31),Z2652,Z3866⟩,⟨Z814,(R u98 Z1828 98),(R u61 Z2919 61),Z3970⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z4115 u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1171,(R u98 Z2157 98),Z3464⟩,⟨Z528,Z1341,(R u109 Z2362 109),Z3721⟩,⟨Z671,(R u126 (R u94 Z1541 94) 126),(R u117 Z2727 117),Z3904⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),Z2969,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u82 (R Z916 u66 66) 82) u84 84),(R u34 Z1924 34),(R u126 Z2997 126)⟩,⟨⟨(R u39 Z318 39),Z4121,(R u39 Z318 39),(R u39 Z318 39)⟩,(R Z1181 u95 95),Z2174,Z3493⟩,⟨Z534,(R (R Z1366 u31 31) u59 59),(R u127 (R u109 Z2420 109) 127),Z3756⟩,⟨(R u94 Z709 94),Z1606,(R u117 Z2738 117),Z3912⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z966 u84 84),Z2011,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z385,Z4155,Z385,Z385⟩,Z1217,Z2223,Z3560⟩,⟨Z558,Z1401,(R u34 (R u18 Z2560 18) 34),Z3791⟩,⟨(R Z776 u95 95),(R u98 Z1739 98),(R u126 (R u117 Z2788 117) 126),Z3934⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4048,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1063,Z2067,Z3323⟩,⟨(R u1 Z421 1),Z1260,Z2257,Z3618⟩,⟨Z614,Z1432,Z2627,Z3842⟩,⟨Z792,(R (R Z1798 u97 97) u103 103),(R (R Z2884 u55 55) u64 64),Z3955⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4073,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),(R u34 Z2125 34),Z3422⟩,⟨(R Z511 u66 66),(R u18 Z1297 18),(R u109 Z2320 109),Z3672⟩,⟨Z652,(R u94 Z1527 94),Z2665,Z3875⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R Z2936 u59 59),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4009,(R u65 Z29 65),(R u65 Z29 65)⟩,Z935,(R u98 Z1937 98),(R u126 Z3004 126)⟩,⟨⟨Z329,(R Z4135 u112 112),Z329,Z329⟩,Z1187,(R (R Z2193 u47 47) u59 59),Z3500⟩,⟨Z543,Z1375,(R (R Z2456 u47 47) u64 64),Z3761⟩,⟨Z735,(R (R Z1631 u31 31) u64 64),(R (R u117 Z2747 117) u125 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4031,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),(R u39 Z2019 39),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z396,Z4165,Z396,Z396⟩,Z1224,Z2229,Z3577⟩,⟨Z564,Z1407,(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨Z780,(R u39 Z1751 39),(R u126 Z2799 126),Z3940⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4056 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1070,(R u109 Z2091 109),Z3328⟩,⟨(R u65 Z443 65),Z1267,Z2269,Z3633⟩,⟨Z619,(R Z1441 u84 84),Z2636,Z3854⟩,⟨Z796,(R u34 Z1810 34),(R Z2907 u128 128),Z3961⟩⟩,⟨⟨⟨Z257,Z4081,Z257,Z257⟩,Z1129,(R u34 Z2134 34),Z3446⟩,⟨Z517,(R u82 Z1322 82),(R (R u109 Z2327 109) u125 125),Z3686⟩,⟨(R u109 Z657 109),(R u126 (R u94 Z1533 94) 126),Z2679,Z3897⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z2958,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4013,(R u1 Z91 1),(R u1 Z91 1)⟩,Z940,(R u98 Z1948 98),Z3086⟩,⟨⟨Z340,Z4142,Z340,Z340⟩,Z1192,Z2205,Z3524⟩,⟨Z547,(R (R Z1390 u95 95) u123 123),(R Z2461 u64 64),Z3765⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R u117 Z2752 117) u125 125),Z3922⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,Z2031,(R u126 (R u94 Z3222 94) 126)⟩,⟨Z403,(R Z1231 u84 84),Z2235,Z3589⟩,⟨Z590,Z1415,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨Z784,(R u39 Z1765 39),(R u127 (R u117 Z2843 117) 127),Z3944⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4061,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R u109 Z2102 109),Z3339⟩,⟨(R u65 Z450 65),Z1274,(R u109 Z2303 109),Z3641⟩,⟨Z632,(R u61 Z1465 61),(R Z2645 u123 123),Z3862⟩,⟨Z808,Z1824,Z2912,Z3965⟩⟩,⟨⟨⟨Z300,Z4095,Z300,Z300⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),Z3460⟩,⟨Z522,(R u82 Z1329 82),Z2344,Z3706⟩,⟨(R u109 Z663 109),(R u94 Z1538 94),(R Z2696 u84 84),Z3901⟩,⟨(R u18 Z891 18),(R u117 (R u109 Z1898 109) 117),(R (R Z2964 u123 123) u125 125),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4019,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z352 u103 103),Z4148,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1210,(R Z2219 u123 123),Z3542⟩,⟨Z554,Z1395,(R Z2538 u97 97),Z3774⟩,⟨Z772,(R u34 (R Z1729 u2 2) 34),(R u126 (R u117 Z2781 117) 126),Z3926⟩⟩,⟨⟨⟨Z172,Z4043,Z172,Z172⟩,Z1052,(R (R Z2059 u103 103) u112 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z411 1),Z1247,Z2241,Z3614⟩,⟨Z604,Z1424,Z2621,Z3830⟩,⟨Z788,Z1782,Z2878,Z3950⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4068,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u94 (R u82 Z1107 82) 94),(R Z2114 u97 97),Z3395⟩,⟨Z471,Z1285,(R u109 Z2309 109),Z3663⟩,⟨Z647,(R u94 Z1478 94),Z2653,Z3868⟩,⟨Z820,(R u98 Z1829 98),Z2922,(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z314,Z4116,Z314,Z314⟩,(R Z1177 u95 95),(R u98 Z2158 98),Z3465⟩,⟨Z529,Z1344,(R u126 (R u109 Z2363 109) 126),Z3722⟩,⟨(R Z692 u30 30),(R u126 (R u94 Z1542 94) 126),(R u117 Z2729 117),Z3907⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),(R Z2990 u62 62),Z3995⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
