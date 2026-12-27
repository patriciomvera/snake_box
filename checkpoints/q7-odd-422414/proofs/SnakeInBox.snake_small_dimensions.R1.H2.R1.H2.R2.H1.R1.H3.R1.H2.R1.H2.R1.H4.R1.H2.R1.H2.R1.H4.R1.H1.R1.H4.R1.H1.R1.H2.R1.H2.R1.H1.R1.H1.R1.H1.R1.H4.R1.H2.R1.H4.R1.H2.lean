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
private def s2568235 : Store4 := (node (node (node (node (node (lf 90119) (lf 100617059360903) (lf 1744981) (lf 3260709)) (node (lf 112160656171146) (lf 16174686353) (lf 14966939803) (lf 3539287)) (node (lf 116558702772373) (lf 3959840795) (lf 16040960227) (lf 105562780467216)) (node (lf 12550660251) (lf 1663051) (lf 16712114389) (lf 11677728814))) (node (node (lf 9597689991) (lf 1400875) (lf 14564368533) (lf 3277107)) (node (lf 87420906365063) (lf 133053122240658) (lf 14832738461) (lf 3342691)) (node (lf 118207768879251) (lf 175926222979120) (lf 1639370194458083372) (lf 10201096216)) (node (lf 8117288054694580748428) (lf 14027432139) (lf 136904768684216) (lf 105565599039546))) (node (node (lf 10268778631) (lf 26941189349415) (lf 8191327264458147414166) (lf 3408193)) (node (lf 114909770817679) (lf 101717107957911) (lf 958565) (lf 3441009)) (node (lf 7896026202252887867526) (lf 6912811079) (lf 1657386792527724592) (lf 10469810204)) (node (lf 88521357631633) (lf 1712209) (lf 3326211) (lf 136352327729216))) (node (node (lf 9597722763) (lf 35737416622125) (lf 103972048106303450790821912) (lf 3244363)) (node (lf 82814444134824463330082835) (lf 66524279119897) (lf 66528037642343) (lf 3539321)) (node (lf 7969822190145161560200) (lf 4899528713) (lf 13651113095330339110962) (lf 133051511095326)) (node (lf 434221) (lf 131955422724240) (lf 3293463) (lf 16643981408)))) (node (node (node (lf 1204359) (lf 1035927981531652230) (lf 6241853525) (lf 3211559)) (node (lf 25840603766799) (lf 32439284441139) (lf 122060556288154) (lf 3318163)) (node (lf 30238650343447) (lf 12550824091) (lf 15906463915) (lf 9664503824)) (node (lf 1286173) (lf 13758980235) (lf 66528306077753) (lf 133052584837166))) (node (node (lf 10134610055) (lf 10994520700901422022666) (lf 9003002018649834406036) (lf 3359031)) (node (lf 96217938911367) (lf 7852204085) (lf 1585320401323098192) (lf 3506535)) (node (lf 100615582834823) (lf 581699) (lf 16175177933) (lf 131951596797976)) (node (lf 157232243359766) (lf 14832771277) (lf 2007277) (lf 12483076154))) (node (node (lf 13490069641) (lf 1360113478899384334) (lf 999917328870719638) (lf 3522881)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 1612345848116297766) (lf 3539313)) (node (lf 10330573028832560988168) (lf 98531217821732469624815622) (lf 1085498367919587536) (lf 136349911810076)) (node (lf 88521223381137) (lf 7583965257) (lf 3514795) (lf 16107044931))) (node (node (lf 10403045515) (lf 62126769446959) (lf 119311441666201) (lf 3359055)) (node (lf 14161191059) (lf 12953526455) (lf 13282196222757368004680) (lf 3244411)) (node (lf 32437673631771) (lf 5973286921) (lf 133605898215603) (lf 12482723875)) (node (lf 56628540203047) (lf 63227757748243) (lf 3244315) (lf 16643981413)))) (node (node (node (lf 2617319431) (lf 1908903) (lf 6241820693) (lf 3309867)) (node (lf 2080497675) (lf 92487031301390908245950482) (lf 53332555767837) (lf 3473761)) (node (lf 47830836371475) (lf 1532061) (lf 15235375275) (lf 136349106503696)) (node (lf 1279072873654468620) (lf 5436448843) (lf 1693419988130136120) (lf 12214362166))) (node (node (lf 13355901063) (lf 12550758539) (lf 1540279456911474758) (lf 3506487)) (node (lf 783713206245908614) (lf 31339772796951) (lf 1585320401323098192) (lf 3309929)) (node (lf 118208171532435) (lf 696397) (lf 1958119) (lf 10469269532)) (node (lf 88521357615255) (lf 8707854109071898132620) (lf 1958111) (lf 136351925076026))) (node (node (lf 2885787659) (lf 131403384971407) (lf 66526963769431) (lf 3227973)) (node (lf 1204243) (lf 1515577) (lf 131407143526567) (lf 3309941)) (node (lf 119307817394325) (lf 127008023044231) (lf 1990771) (lf 102265185058846)) (node (lf 725166411895472272) (lf 62128917192781) (lf 3326217) (lf 14362124374))) (node (node (lf 13624369291) (lf 12953460911) (lf 1117012018962530504) (lf 3539279)) (node (lf 12013756563) (lf 16711622839) (lf 16175145191) (lf 3383707)) (node (lf 10671595675) (lf 13490512009) (lf 133605831098546) (lf 16107044899)) (node (lf 10847144907794593103878) (lf 133605092925651) (lf 3359007) (lf 133057014022256)))) (node (node (node (lf 4764852231) (lf 1515657) (lf 16443416787) (lf 3457327)) (node (lf 3154239495) (lf 133602945163411) (lf 1810637) (lf 3162467)) (node (lf 47832447049751) (lf 175926222979120) (lf 129757540335786) (lf 95667712540696)) (node (lf 10537361549) (lf 7315628109) (lf 136904835801273) (lf 126456051843126))) (node (node (lf 1188989885655097350) (lf 7315234859) (lf 119311441748167) (lf 3391803)) (node (lf 10035389090457605750796) (lf 1396146674501828630) (lf 16242229475) (lf 3342701)) (node (lf 118209782210711) (lf 1745101) (lf 62129454063665) (lf 105563585773596)) (node (lf 999887088878043278) (lf 183623811153990) (lf 3227907) (lf 12885729344))) (node (node (lf 2885902347) (lf 1071953480082866318) (lf 53332287332377) (lf 3162439)) (node (lf 1812127763) (lf 66524816023607) (lf 8781695141208057757862) (lf 3424633)) (node (lf 7969714099905612644488) (lf 1646665) (lf 64329148424243) (lf 10603986974)) (node (lf 319523) (lf 132505178546321) (lf 3522833) (lf 136353804124246))) (node (node (lf 42334217805837) (lf 132504104607919) (lf 14967087307) (lf 3359063)) (node (lf 29139004497941) (lf 136902151184537) (lf 16712081641) (lf 9663963152)) (node (lf 102815008776339) (lf 15638143177) (lf 13724904574675183108148) (lf 102266258800686)) (node (lf 15503581351) (lf 14430134419) (lf 3490079) (lf 15503581351))))) (node (node (node (node (lf 155659) (lf 127005875364007) (lf 5973385299) (lf 3309861)) (node (lf 1171471) (lf 132504104607889) (lf 14161633435) (lf 3211609)) (node (lf 1237015) (lf 3959775259) (lf 16040960203) (lf 9664225296)) (node (lf 12550627475) (lf 5167996939) (lf 136355885498580) (lf 11677769774))) (node (node (lf 10134560903) (lf 32438747504683) (lf 16443482325) (lf 3309875)) (node (lf 96216999387271) (lf 133053390676114) (lf 1827031) (lf 3359079)) (node (lf 87421443301511) (lf 12953526433) (lf 1974509) (lf 117657945423896)) (node (lf 1302559) (lf 14832738507) (lf 942139) (lf 12482797626))) (node (node (lf 13490004103) (lf 26941189316623) (lf 999917878962176150) (lf 3440961)) (node (lf 114909770817677) (lf 101717107859607) (lf 1892455) (lf 3457393)) (node (lf 7896026205551422750854) (lf 6912925767) (lf 1657386792259289136) (lf 126454307012636)) (node (lf 88521357598865) (lf 6510223437) (lf 3350935) (lf 14362001475))) (node (node (lf 10403029131) (lf 26941189365777) (lf 136903762043093) (lf 3293515)) (node (lf 10134659219) (lf 66524816023577) (lf 62129454243913) (lf 3162491)) (node (lf 1269787) (lf 5973352521) (lf 134706483716307) (lf 136350046027806)) (node (lf 1315106070263595042) (lf 1728595) (lf 3424537) (lf 15435874405)))) (node (node (node (lf 1204363) (lf 1450151) (lf 7852466261) (lf 3309863)) (node (lf 2080514063) (lf 32439284424723) (lf 120960373571738) (lf 3375457)) (node (lf 47830836387863) (lf 12550758555) (lf 16040878283) (lf 126453501706256)) (node (lf 51129237069837) (lf 13758980235) (lf 66527500640313) (lf 136351119769646))) (node (node (lf 11208351879) (lf 102816082649227) (lf 1761367) (lf 3408183)) (node (lf 711647915559436422) (lf 7852171285) (lf 193520556802136) (lf 3539303)) (node (lf 118207768879239) (lf 614467) (lf 1974511) (lf 133051108442136)) (node (lf 157232243359758) (lf 15906513101) (lf 2007261) (lf 126456320278586))) (node (node (lf 13490135177) (lf 1360112928808026126) (lf 1777753) (lf 3547567)) (node (lf 7674638256168252850316) (lf 101167352135830) (lf 1612345848116068390) (lf 3359091)) (node (lf 119307280507029) (lf 127008023060679) (lf 1085498367919587504) (lf 10603487262)) (node (lf 106113677893785) (lf 7584096337) (lf 3547567) (lf 16241279043))) (node (node (lf 11476787339) (lf 62125695688721) (lf 136903762043033) (lf 3440975)) (node (lf 10403111059) (lf 106115288719513) (lf 13282196226605860028488) (lf 3277179)) (node (lf 32437673615379) (lf 14027399367) (lf 134156727894226) (lf 12885426211)) (node (lf 56628003266567) (lf 12470512451469814947906) (lf 3277083) (lf 131956831289446)))) (node (node (node (lf 4764803079) (lf 1515697) (lf 7852433429) (lf 3359023)) (node (lf 3154239499) (lf 92487031319405306755432466) (lf 53332555702301) (lf 3490145)) (node (lf 47832446984211) (lf 1581213) (lf 130857723248842) (lf 85772107743256)) (node (lf 10805813403) (lf 6241755211) (lf 1693419987324829752) (lf 117659958689846))) (node (node (lf 13356032135) (lf 102266259726474) (lf 1540279456911474710) (lf 3522871)) (node (lf 783713206178758790) (lf 31339772698647) (lf 1859683) (lf 3342697)) (node (lf 118209782145171) (lf 11953940565911115726914) (lf 1958063) (lf 95667980976156)) (node (lf 122606352326807) (lf 5436432455) (lf 1949918) (lf 12885450816))) (node (node (lf 1812062219) (lf 792729753094504590) (lf 53332287348761) (lf 3260741)) (node (lf 1812111379) (lf 35737953558581) (lf 127008828350631) (lf 3342709)) (node (lf 119307280490633) (lf 117661167575174) (lf 7852679267) (lf 105563719991326)) (node (lf 864779649745649816) (lf 62128917192777) (lf 3391755) (lf 126458199326806))) (node (node (lf 13624500363) (lf 11879702673) (lf 977398781112287384) (lf 3162451)) (node (lf 14161240211) (lf 136901614297241) (lf 136904835915977) (lf 83572547584016)) (node (lf 10537361555) (lf 14564335817) (lf 2007157) (lf 16241279011)) (node (lf 10847144912192639614982) (lf 16309199059) (lf 3408159) (lf 136355548954736)))) (node (node (node (lf 2617434119) (lf 1908921) (lf 14295916693) (lf 3506479)) (node (lf 3154370575) (lf 133603213598867) (lf 14832738461) (lf 3228003)) (node (lf 84023517438318590189256710) (lf 175926222979120) (lf 130857051963562) (lf 100065759117336)) (node (lf 10805813397) (lf 6241755149) (lf 136905574121688) (lf 131953610063926))) (node (node (lf 84122371432583) (lf 3288702989) (lf 119311441748119) (lf 3522875)) (node (lf 10035389090457605750792) (lf 1396146674501730326) (lf 827491) (lf 3285391)) (node (lf 118209782145159) (lf 14228750536) (lf 1657386792527921232) (lf 10469531676)) (node (lf 999887088878010510) (lf 183623811153934) (lf 3260675) (lf 126456722931776))) (node (node (lf 5033385995) (lf 1071953480082833550) (lf 66526963769417) (lf 3211591)) (node (lf 5570224147) (lf 66524279136281) (lf 1071984270166769830) (lf 3449251)) (node (lf 7969822190145161576596) (lf 5436416071) (lf 7718330451) (lf 10604027934)) (node (lf 352291) (lf 131955422757064) (lf 3391763) (lf 15435874400))) (node (node (lf 112710479093899) (lf 132503030849681) (lf 14832787659) (lf 3424599)) (node (lf 10182981059645284720658) (lf 16711622809) (lf 16175145161) (lf 95667175669776)) (node (lf 10671579283) (lf 14564270217) (lf 16712114419) (lf 105564793733166)) (node (lf 12282290311) (lf 133605092909203) (lf 3522847) (lf 12282290311))))) (node (node (node (node (lf 9518817198302440800262) (lf 127005338427527) (lf 6241820755) (lf 3326245)) (node (lf 25839664226315) (lf 1080969475564880016) (lf 122060556353738) (lf 3244381)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 15906660555) (lf 117657408552976)) (node (lf 12550627467) (lf 1486229663507824650) (lf 2039929) (lf 126455514972206))) (node (node (lf 11208302727) (lf 32438747488267) (lf 14832803989) (lf 3326259)) (node (lf 96217938927759) (lf 3825639475) (lf 1826975) (lf 3424615)) (node (lf 100615985504407) (lf 12953460897) (lf 16175177933) (lf 10201333784)) (node (lf 17044242358287) (lf 15906480331) (lf 25368084538) (lf 117660227125306))) (node (node (lf 10268844169) (lf 1360113478899417126) (lf 972895731106496662) (lf 3473729)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 57731273252903) (lf 3482023)) (node (lf 1253401) (lf 5839052807) (lf 132507057856721) (lf 131951865233436)) (node (lf 106113677910169) (lf 7583965261) (lf 3449251) (lf 786499))) (node (node (lf 11476770955) (lf 62125695688749) (lf 119311441764505) (lf 3342667)) (node (lf 10403094675) (lf 11511056563710617616408) (lf 66528037642313) (lf 3187075)) (node (lf 17044376608787) (lf 5436416009) (lf 134706483716275) (lf 11677319203)) (node (lf 1368103) (lf 63227757764691) (lf 3490073) (lf 16107044965)))) (node (node (node (lf 9799024774) (lf 1515687) (lf 5973385237) (lf 3326247)) (node (lf 3154255887) (lf 63225878470707) (lf 122059885199514) (lf 3408225)) (node (lf 47832447000599) (lf 102816283967642) (lf 16040878251) (lf 131951059927056)) (node (lf 1279038238836817932) (lf 1663115) (lf 1693419988130267224) (lf 102266795671606))) (node (node (lf 13355835527) (lf 12550791339) (lf 48934106587159) (lf 3424567)) (node (lf 783705509597364358) (lf 11363716797751741530132) (lf 193520556802128) (lf 3178857)) (node (lf 118209782161559) (lf 680003) (lf 16175194343) (lf 136349643374616)) (node (lf 157232243326990) (lf 15906611405) (lf 1941725) (lf 131953878499386))) (node (node (lf 1138699) (lf 97318524477583) (lf 53332287348821) (lf 3178821)) (node (lf 7674638256168252850312) (lf 101167352037526) (lf 1612345298024710182) (lf 3178869)) (node (lf 88520954929289) (lf 118210990497927) (lf 1085498367919390896) (lf 95668115193886)) (node (lf 106113677893777) (lf 6510223377) (lf 3383707) (lf 16643981379))) (node (node (lf 13624270987) (lf 62126769446957) (lf 136903762026649) (lf 3457359)) (node (lf 12013723795) (lf 136902151184567) (lf 136905372803303) (lf 3342715)) (node (lf 32437673615371) (lf 14564270279) (lf 134156727894194) (lf 14362001443)) (node (lf 56628540137479) (lf 12470512450370236071954) (lf 3391773) (lf 133056342933606)))) (node (node (node (lf 1543626759) (lf 1450121) (lf 14564368595) (lf 3408175)) (node (lf 25840603750407) (lf 102816619585683) (lf 1567303803253391388) (lf 3514795)) (node (lf 30238650327047) (lf 12886425756) (lf 130857723248810) (lf 86871619387416)) (node (lf 10537361557) (lf 7315497035) (lf 136905641238745) (lf 12214599734))) (node (node (lf 7305658333200028598407) (lf 3288703019) (lf 1540279456911376406) (lf 3211577)) (node (lf 1187857) (lf 30239992635415) (lf 13060808269526108487714) (lf 3244397)) (node (lf 100615985488007) (lf 1679561) (lf 16040911023) (lf 100066027552796)) (node (lf 122606218043535) (lf 5436399631) (lf 3162371) (lf 117660629778496))) (node (node (lf 2885804043) (lf 1071953480082866342) (lf 66526426882073) (lf 3293509)) (node (lf 3422724115) (lf 66524279136309) (lf 1071984270166999238) (lf 3252619)) (node (lf 119309428072601) (lf 126457260597382) (lf 7852679251) (lf 10603749406)) (node (lf 864779649745649808) (lf 62128917192721) (lf 3457297) (lf 131955757547606))) (node (node (lf 7453250302387237781643) (lf 16174686383) (lf 1117012018828214424) (lf 3293523)) (node (lf 14161436819) (lf 12953526425) (lf 16712016103) (lf 85771570872336)) (node (lf 10537361547) (lf 15638077641) (lf 66528306159701) (lf 16643981347)) (node (lf 12282355879) (lf 14295916691) (lf 3440927) (lf 136355683172466)))) (node (node (node (lf 4764917767) (lf 1908873) (lf 14832836821) (lf 3522863)) (node (lf 87420906365067) (lf 102266796662930) (lf 1810589) (lf 3260771)) (node (lf 87421443301523) (lf 21475369016) (lf 1941613) (lf 102264782405656)) (node (lf 10805813389) (lf 7315496973) (lf 136905574121656) (lf 133053121708086))) (node (node (lf 9731907719) (lf 7315267629) (lf 122610110881943) (lf 3350935)) (node (lf 88520417992841) (lf 1396146124410372118) (lf 860261) (lf 3375473)) (node (lf 6715326495144419672198) (lf 1630279) (lf 1657386792527921200) (lf 117658213859356)) (node (lf 999886538786652302) (lf 183623811121166) (lf 3285391) (lf 131954281152576))) (node (node (lf 5033517067) (lf 1071952929991475342) (lf 53332287234073) (lf 3162443)) (node (lf 3422773267) (lf 35737953542169) (lf 1071983720075411622) (lf 3473785)) (node (lf 7969822186296669536392) (lf 5973286983) (lf 7718330419) (lf 126454441230366)) (node (lf 417827) (lf 114912656949392) (lf 3178773) (lf 16107044960))) (node (node (lf 112710479126669) (lf 12953460881) (lf 14967005387) (lf 3473751)) (node (lf 86321931657363) (lf 1531963) (lf 16712016073) (lf 100065222246416)) (node (lf 102815008776331) (lf 15638012041) (lf 136905641320661) (lf 11677491246)) (node (lf 15503646887) (lf 16309182611) (lf 3178789) (lf 15503646887))))) (node (node (node (node (lf 1138823) (lf 127005875298439) (lf 7852433491) (lf 3162407)) (node (lf 1140973575) (lf 1466419) (lf 122060556353690) (lf 3293533)) (node (lf 17044108140551) (lf 12550824107) (lf 15906660523) (lf 9664462864)) (node (lf 6862900449933387776138) (lf 1679563) (lf 66528306077785) (lf 131953073193006))) (node (node (lf 13355786375) (lf 10994466657705893576714) (lf 16443416725) (lf 3375413)) (node (lf 96217938911371) (lf 7852171315) (lf 14967038111) (lf 3457383)) (node (lf 118208171548823) (lf 106115221553312) (lf 1941709) (lf 126454038577176)) (node (lf 1288046537603203086) (lf 13758980237) (lf 16443613405) (lf 12483035194))) (node (node (lf 110511187435657) (lf 1360113478899417102) (lf 999917878962077846) (lf 3506497)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 1612345848116297798) (lf 3506545)) (node (lf 10330573028832560988180) (lf 6912794631) (lf 132507057856689) (lf 133051376877596)) (node (lf 106113677910161) (lf 6510223433) (lf 3482023) (lf 15435874371))) (node (node (lf 13624254603) (lf 35737416622097) (lf 136903762043081) (lf 3391821)) (node (lf 12013707411) (lf 11511308765289750364184) (lf 13282160193960349040712) (lf 3219847)) (node (lf 17044376608779) (lf 7047159881) (lf 134706483585203) (lf 12214255651)) (node (lf 30239724199943) (lf 47834460741651) (lf 3522841) (lf 16241279077)))) (node (node (node (lf 1105927) (lf 1368201) (lf 7852499029) (lf 3162411)) (node (lf 25840603750411) (lf 63225610002451) (lf 1810525) (lf 3440993)) (node (lf 30238650327059) (lf 1581243) (lf 16040681643) (lf 133050571571216)) (node (lf 1279072873654468628) (lf 1679437) (lf 1693419988130267192) (lf 105565330604086))) (node (node (lf 11208417415) (lf 11745452171) (lf 48934106488855) (lf 3473719)) (node (lf 783713206245908618) (lf 1499191) (lf 193520556769360) (lf 3211625)) (node (lf 100615985488019) (lf 811075) (lf 16175194287) (lf 86871887822876)) (node (lf 1288046537603203086) (lf 15906480269) (lf 16376496348) (lf 133053390143546))) (node (node (lf 1812045835) (lf 96218744414351) (lf 53332287348809) (lf 3195205)) (node (lf 7674638256168252833928) (lf 100617260679318) (lf 128108608643271) (lf 3277173)) (node (lf 119307817394327) (lf 127007083520135) (lf 1085498367650955440) (lf 100066161770526)) (node (lf 106113677861009) (lf 7583965201) (lf 3211529) (lf 14362083414))) (node (node (lf 11476885643) (lf 62126769446929) (lf 136903761928345) (lf 3490127)) (node (lf 14161207443) (lf 12416639129) (lf 132506789404873) (lf 3416479)) (node (lf 10404224881745549475850) (lf 15638012103) (lf 134156727763122) (lf 15435874339)) (node (lf 10846928735012479320070) (lf 14430150867) (lf 3440925) (lf 136354877866086)))) (node (node (node (lf 2617368583) (lf 1908913) (lf 14832804051) (lf 3440943)) (node (lf 2080497671) (lf 133603213631667) (lf 1810645) (lf 3539297)) (node (lf 47830836371463) (lf 1581121) (lf 130857723052202) (lf 10200834072)) (node (lf 121506572230805) (lf 6241787981) (lf 136905641107641) (lf 12214640694))) (node (node (lf 1122313) (lf 3020251149) (lf 1540278906820018198) (lf 3359035)) (node (lf 10035389073414974177288) (lf 1396146674501828646) (lf 16309346531) (lf 3309933)) (node (lf 118208171532423) (lf 1745097) (lf 1974385) (lf 102265050841116)) (node (lf 999887088878043286) (lf 5033746447) (lf 3187075) (lf 12885688384))) (node (node (lf 5033287691) (lf 8781442908838841073806) (lf 66526963769429) (lf 3342661)) (node (lf 5570207763) (lf 35737953558553) (lf 1071984270166999206) (lf 3375481)) (node (lf 6789122479188201341064) (lf 126458200121478) (lf 7852679219) (lf 117658348077086)) (node (lf 864779649611399312) (lf 132505178579089) (lf 3490065) (lf 133055269191766))) (node (node (lf 42334217674763) (lf 106114751783057) (lf 14967087315) (lf 3342675)) (node (lf 7748434236364146507923) (lf 16711688377) (lf 136905372803273) (lf 86871082516496)) (node (lf 12550643867) (lf 14027399305) (lf 66528306159669) (lf 100067235512366)) (node (lf 11745419399) (lf 16309215443) (lf 3473695) (lf 11745419399)))) (node (node (node (lf 4765048839) (lf 1044936280432230536) (lf 16443449557) (lf 3162419)) (node (lf 96216999387275) (lf 133053390700723) (lf 14832803997) (lf 3309923)) (node (lf 100615582834835) (lf 21475369008) (lf 62129722466349) (lf 105563317338136)) (node (lf 14832378013) (lf 100344827939109294114947084) (lf 136905573990584) (lf 136351656640566))) (node (node (lf 110510650499207) (lf 1433647) (lf 999917878962176198) (lf 3375425)) (node (lf 97317584773263) (lf 101717107957927) (lf 893029) (lf 3408241)) (node (lf 7895918115861830975622) (lf 5839069255) (lf 13577312604388730732592) (lf 10469769244)) (node (lf 88521357631641) (lf 183623408467982) (lf 3293443) (lf 133053792796736))) (node (node (lf 80396297311661228071944203) (lf 1450033) (lf 66526963769369) (lf 3195211)) (node (lf 5570453523) (lf 66524816023605) (lf 1908841) (lf 3506553)) (node (lf 7969822190145161576584) (lf 7047028807) (lf 7718199347) (lf 131951999451166)) (node (lf 811043) (lf 131955422757008) (lf 3162391) (lf 16241279072))) (node (node (lf 112159850864778) (lf 16174817457) (lf 14967005339) (lf 3490135)) (node (lf 116558702747794) (lf 3959840811) (lf 1117024664621465800) (lf 102264245534736)) (node (lf 10671579275) (lf 8560262142083443769480) (lf 16443662549) (lf 117659421818926)) (node (lf 15503515783) (lf 1089988771796639890) (lf 3195173) (lf 15503515783))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e023fbc3f7087d 0x14823fcc70704d6 0x9bc3bd47fb897e 0x9a438047fd84d6) (w 0xee23fec7fd0df6 0xdcc19d47ff8796 0x200e13787109003 0x1a8a402c7fd0a85)) (q (w 0x202631f88078de2 0x18fc405c6f10be1 0x185a407c1a9101b 0x13843f048118db6) (w 0x117c39348138fb6 0x18fa40bc4e1102b 0x117c39448198de2 0x192240dc7f30fba))) (q (q (w 0x207619086498b96 0x207e35286db0be9 0x20563f788150fb5 0x17e419085c90c8d) (w 0x208e36d86d89043 0x209e2c788258c86 0xdcc23a48298642 0x16442e586e09057)) (q (w 0x12dc26a482d8bf6 0x20c6234833a905f 0x1a3a419c6f10c25 0x1b6636c88358db6) (w 0x20e62c88837895e 0x1a2a41dc4e10b19 0x20fe0d6883d9016 0x1a2a420c6f10dad)))) (q (q (q (w 0x201c36b48438de2 0x138441d84c7108b 0x18de3788636908f 0x21263f583d50e15) (w 0x212e3af83d50ded 0x78c32a86890c05 0x171c353484d8666 0x214610682ca909f)) (q (w 0x20643094853859e 0x215642086289033 0x121242bc2d10595 0xe84400485987ee) (w 0x217637886bc90b7 0x17ea42fc6d90b21 0x1b5435a45fb8b96 0x148619985210ca2))) (q (q (w 0x9722ebc6950bad 0x7a412246b5845a 0x218e2b1851290c3 0x17da432c2690641) (w 0x1d42433c6190d8a 0x111a434c74d045a 0x7f43cd486b8256 0x1384402486d8fd6)) (q (w 0x12bc2c58542900b 0x1a2c35e832110df 0xa6c00648718c7e 0x187e372861e90e7) (w 0xa460f182910bfa 0xada43ac1390379 0xdcc223487785b2 0x1b428b487986d6))))) (q (q (q (q (w 0x219c0d5487b84b2 0xc7243fc24b10fb 0x184c2e688818c7e 0x184e08481ac8b9b) (w 0x1522441c1cb0f6d 0x80c26b48858a46 0x222623585a0910f 0x144a445c57b0add)) (q (w 0x20340d6488d8a46 0x1e82448c31f111f 0x166a449c3130622 0x49c0dd489589ee) (w 0x22661778156912f 0x191c44dc6950d25 0x19b244fc4ad113b 0x9fc193466d8d8a))) (q (q (w 0x19be34a866e9143 0x171431648a38c36 0x229641e84ac8b8b 0x229e0b981750019) (w 0xc7a31cc6ef0c71 0x1194418489f913e 0x22a610182549063 0x1862455c89d063d)) (q (w 0x191412486198b8e 0x5ec0bf800c915b 0x22c63788628915f 0x1642459c8550575) (w 0x22c431f48b5904a 0x18c245cc2bb116f 0x17e415d88bb8b92 0x22fe36d867a917b)))) (q (q (q (w 0x230e21a88c18bea 0x1b5c462c6f10cf1 0x232642e85f0918f 0x1b22465c5c50be9) (w 0xaf2466c5430b96 0x1872467c5f91176 0x22fc33548d18b96 0x23561de843511a7)) (q (w 0x1ed43c982d90fb1 0x236624c833a91af 0x1e543c984510f3d 0x2376462868a91b7) (w 0x1f822e4c5c90bf1 0x17e63ca87b705b2 0x78c31a86e70bfd 0x2386138877e91bf))) (q (q (w 0x69a471c17d0019 0x16f431041a79186 0xcca2dec6010526 0x170c30246218c9a) (w 0x4740db45c383c6 0x167a472c1790c0b 0x6040de48e78af6 0x23ae1fc844291d3)) (q (w 0x145a476c22d04a9 0x12dc28a48ef845a 0x23ce456831e91e3 0x3247ac17b036d) (w 0x1bc433448f782f6 0xef447dc68b11f3 0x23fe2bd859a91fb 0xef4480c66d0bed)))))) (q (q (q (q (q (w 0x2416294854c9207 0x6b2316c8110c59 0x1b6c33548119186 0x242646a8756920f) (w 0x242e101853509b5 0x132a486c20304b9 0x20840d6490f89c2 0x242448181ac9223)) (q (w 0x1fa446f82e69213 0x10940cb80fe85cf 0x23543da40e581ca 0x109624d81a0832f) (w 0x6b224dc22b04b1 0x1d0a46ac24910ce 0x237e3d5875d02d2 0x244e08f82950595))) (q (q (w 0x1e2a48ac5c70d85 0xc8248bc77f08a2 0x1bc4365491984ce 0x246e1f7833a8d97) (w 0x32258c6d90961 0x247e09b891d8262 0x16d2316c62d0495 0x142fe89218dca)) (q (w 0x137c2c7492383c6 0x15d62ba8590924b 0x3fa493c45f0b21 0x18fc18f49298842) (w 0x91c40c831e9257 0x16dc2da8004925b 0xaec42a85928b6b 0xb5c16c872c8b6f)))) (q (q (q (w 0x24c616c877a925f 0x60424349338eee 0x172e2e5863a926b 0x249a31dc2db0b21) (w 0x117c258892785b6 0x24de08181bc8963 0x18ba49cc1e90999 0x714392493b8b8e)) (q (w 0x1f8415785f905b6 0x15341ba83dc927b 0x1b428d493f8a96 0xb64190494180d6) (w 0xf5413585429287 0x251e2708592928b 0x19a24a4c5230a29 0x171c322485d90ba))) (q (q (w 0x252e2b985ae8b8f 0x16ba2e3c5c70d85 0xb643a946c38a46 0x1bc03581b8929b) (w 0x236624b88d8929f 0xfe42464951890a 0x107c2c149538306 0x255e45b82b892ab)) (q (w 0x4842204959863a 0x60c243495b9062 0x257e105825892bb 0x1c8a353c93b0d4d) (w 0xabc46b82db038a 0x258620c83fe9277 0x15224b1c1f909b1 0x604186496589de))))) (q (q (q (q (w 0x19ce372867292cf 0x19724b4c4df098d 0x153c3de465d8dca 0x1e1c133870c92d7) (w 0x25be11f826912db 0x1f024b6c7fd12d9 0xfdc246497185b6 0x25d636d86a492e7)) (q (w 0x1122459c8b30b1d 0xcea4bbc02f0066 0x21043344979883a 0x152410b854c8cd3) (w 0x107c1bd833a9083 0xb6c166878e92f7 0x11542c8497d85a2 0x2606143830c92ff))) (q (q (w 0x1a9e26586a70575 0x167a4c1c4df0b41 0x9724c2c59b0436 0xe342464987845e) (w 0x1876466861c9313 0xccc00289210c99 0xa2414589228c9b 0x2486259856c919b)) (q (w 0xc324c5c297059d 0x107c2d7498d852e 0x264627e859a931f 0xd4a4c9c0490675) (w 0x22ac255499586da 0x26661ea84ae932f 0x110a4cdc6950d8d 0xe1c244499d87ee)))) (q (q (q (w 0x20c4435499f8932 0x108e211856a90d7 0x12aa4d0c3f3090e 0x119c2cd49a388a6) (w 0xdb422149a589fa 0x16f40f149a78892 0x1fc22dec2a70aae 0x23c24d4c5a307ee)) (q (w 0x230421948f18a62 0x14142b549ab8352 0xe8c24349ad8b5e 0xc240c349af891a) (w 0x42c0d449b181e2 0x26d614b85709367 0x6b24dbc4b70ad5 0xc724dcc2b91196))) (q (q (w 0x15cc2c648b5916a 0x26ee26a856b09be 0x60424685110619 0x26fe13f854a937b) (w 0xeec4e0c8fb0951 0x13b42a749c38796 0x12ba4e3c5b1138b 0x272e21a89c991ba)) (q (w 0x12ba4e6c4df0a9d 0x27460d589cf907a 0x6a24e9c08b079a 0x20dc2c949d582d2) (w 0x230a41bc4e108be 0x275e4d9810b08a6 0x144a4afc95f04b9 0x70c0dd49d98a4e))))))) (q (q (q (q (q (q (w 0x1a4e4cd869293b7 0x146a4cdc1710371 0x12dc2d889dd871a 0x15c4118829c93bf) (w 0x278600584b713be 0x42422284650e31 0x23ec1dc44458206 0x22ec33f4465895e)) (q (w 0x6b24f1c2b91177 0x232c15c49e59202 0xae24f3c1a91197 0x131c26f859d05a2) (w 0x19fc34a86310d52 0xa1c3bb89e9886a 0x11b4086871893d7 0x118c3bf834313d6))) (q (q (w 0x15bc25989850896 0x1e143bb857d0ad6 0x19ec41a84aa93d7 0x245c08c8435106b) (w 0x1e043a6848f0686 0x128c252848b0efe 0x1ddc4f0878513d6 0x10cc46081ac93d7)) (q (w 0x27be4e781a893db 0x27c62be84631309 0x13844f9c3cb0a75 0x1bc435e85230f0e) (w 0x1e2c0d4851d0be2 0x1d343c0844513e2 0x27a2222c785094e 0x112c2368719021a)))) (q (q (q (w 0x15f42b78287130a 0x6a22f8c7770f0a 0x27d608c89e99186 0x245c0b1817f0e9a) (w 0xd0c2f887810efe 0x58c3bb84450efe 0x27ac037851b0966 0x27843c283550b62)) (q (w 0x17c6118898c888b 0x27860fe84f109ad 0x12dc4f5c57f0ad5 0x27e61e384ae93ef) (w 0xc9a4fdc57f0add 0x125c24549fd84fa 0x280608589ee93ff 0x1c6445789d70e99))) (q (q (w 0x15f44c2846d0f02 0x27dc3c2834302c6 0x1aa40f784cc9407 0xfb4218867f0d2a) (w 0x1a2431e860b0cee 0x44400285bf0b82 0x27a43b2877d022e 0xd0c0b1804d0e9a)) (q (w 0x1e0448b817f0efe 0x12cc15784010aa2 0x1e142d8806f0a36 0x1dfc4ff8a0313ee) (w 0x27aa222c4450946 0x11162228a038a0a 0x344ff80f113f5 0x275a222ca03088a))))) (q (q (q (q (w 0x1294245874d02c6 0x1c643bf83430f02 0x27c44c2846d083a 0xb324f8c7850afa) (w 0x4a40fd89fb85de 0x1bea503c719140b 0x195c1994a098192 0x281a505c3c30caf)) (q (w 0x1d344ff816313ae 0x1dfc1a18777094a 0x281e0b181a893ff 0x122a506c48f0955) (w 0x1a2c2fa8a0d140e 0x19e433d86f10db6 0x12943a68119086a 0x1dfc1a1891713fe))) (q (q (w 0x11144f884a30f02 0x11164fb8a030f0a 0x18a233cc4b30a35 0x4344e546299086) (w 0x19fe34a867e8cf7 0x18ca4f8c2f5064d 0xc422146338c96 0x14042d949f7887e)) (q (w 0x11142bf856b13ff 0x14ec34984a8888b 0x1ffc42e853a9407 0x18cc15e4a078796) (w 0x27dc1aa843e941b 0x28461e58540941f 0x1114509c5270675 0x285608c81a8888b)))) (q (q (q (w 0x15e432a86890da1 0xfcc19d4a178666 0x111622285271433 0xb3250dc4e1098d) (w 0x22fc2194a1d8426 0xc41674a1f8d1e 0x8342d04a2189ba 0x135a511c4f509ae)) (q (w 0x289e27a8a2583fa 0xd4a328c6510665 0x28a626a84d70066 0x1354515c21109b9) (w 0x28be276859a945b 0x2542518c57b0b5d 0x28d619d8a33870e 0x111451bc8d91461))) (q (q (w 0x10d446e84a89473 0x195632a833291bb 0x1a2c254848f0b5d 0x211c35185730de2) (w 0xf2c3c284e1098e 0x123c4a548478f0e 0x1b5c254883b1477 0x8f42904a3d8d16)) (q (w 0x150c22d8457147f 0x1df435e8a3d0a76 0x163251ec4e10f06 0x1bc451e4a418db2) (w 0xd0c1e584c70d46 0xe1c3c085130966 0x28d42d884a30efe 0x1e1c51c878b09c2)))))) (q (q (q (q (q (w 0xcec1c78785088a 0x110c0908718871f 0x32378c44b08be 0x13e42a44a358142) (w 0x14ac51883a9147b 0x291629585b29487 0x23ec2564a47871e 0x22c525c3bb1493)) (q (w 0x293e47e84ae949b 0x11441a186fb0116 0x1e043a683c107ae 0x128c25288410efe) (w 0x14ac521878b148e 0x1e14222833b071e 0x290e18f877a871f 0x1232523c41d0909))) (q (q (w 0x125c5184a51830a 0x27064e087fe94a7 0x294a52ac1190571 0x20ea529c38f088a) (w 0xe3a334c7ff0cd2 0x10742d74a578afe 0x296652b838f088a 0x1e2c3c08917108d)) (q (w 0xd0c295856b0966 0x111450787850efe 0x16cc52c8a5714a6 0x296624b85ae94af) (w 0x296e3c28a1b0f0d 0x29762c988250639 0x211a352c9070d49 0x1e141a1856b0966)))) (q (q (q (w 0x12bc42186a2908f 0x1e142a584df098e 0x21041e083dd0502 0xd0c3c08917108e) (w 0x16c43c587850672 0x295c2b584b30efe 0x15fc222838f14a6 0xe3e52b84a3071e)) (q (w 0x123c1a183cb1381 0x1a8e24684870702 0x1ffa421c3a90909 0xc1c11948478686) (w 0x27061e084ae920f 0x23c42b88073120d 0x14c422284b70a26 0x1a40dd438f871e))) (q (q (w 0x231c2184a53836e 0x297e17188b494af 0xef2530c08b0355 0xb5c1904a63867a) (w 0xb2c01782c894cb 0x22c48181aa94cf 0x29a607380fe9207 0x25b24b9c4a312e5)) (q (w 0x76c113496d862e 0x139e25e84e6844f 0xd222bcc4c10af1 0xcac1c243498652) (w 0x8a60ed8228870b 0x13aa274c4bd09d1 0x77414944eb897a 0x7be0ec81ee8527))))) (q (q (q (q (w 0xfaa1f6c32d07d9 0x7640f943eb865a 0x7c60ec81f083e7 0x261a25ac1df0969) (w 0x24ec3ec4987814e 0xa460ee82909277 0x25f2173c77505cd 0x13042de497d85c6)) (q (w 0x29ae229867a8b7b 0x122dfc5bf0009 0x16e400245c18b82 0x162dd80048b73) (w 0x38202fc5d300bd 0x17f40f140e18bb6 0x174e2ff81e28b77 0x78a2edc60103c5))) (q (q (w 0x189c15641e38c06 0x17f63278332855b 0xe7a199c6530665 0x1ba42d2439f8cce) (w 0x180637585a48bff 0x1692301c6ed0b49 0x1bbc2f645a58dc6 0x17e377805e8bdb)) (q (w 0xe7a070c6ef01c1 0x1b6c2f1439f8dde 0x175636285d48bc7 0x17622f2c6950bc9) (w 0x192c2f345d98c96 0x189e37286988bcf 0x177a325c6e50cb1 0x1b9430345df8dca)))) (q (q (q (w 0x183e372860e8c0f 0x197a2d2c6e50b49 0x1b9c2e9464f8dce 0x17f637385fc8ba7) (w 0x16e2329c6d50d35 0x1b5432845b98daa 0x196635d869c8ca3 0x176a002c6bb0009)) (q (w 0x1aec19945db8d76 0x178634485e08667 0x19d232fc6890cc5 0x1a2434346638d12) (w 0x16fe34485be8ccf 0x174232ac6890ca9 0x18f430645d18c7a 0x189631e86248c1b))) (q (q (w 0x12d22e0c63d0b81 0x261a25ac4bb065e 0x7742de44bb8a66 0x18f652b883a8b7b) (w 0xc7a33ac0ef10a5 0x171c2a046878c92 0x188a34ac31f0d13 0x231c21946238b7e)) (q (w 0x18cc15c46998b22 0x1a7646983be8d37 0x15c2211c4170845 0x6aa35dc56d0832) (w 0x1b561df86c59202 0x170236dc52d0b65 0x1b8e0d681170222 0x15022bec57d145d)))))))) (q (q (q (q (q (q (q (w 0x170435046e5922a 0xc8441285928dcf 0x152412f84df0dd3 0x79426d46eb8a9a) (w 0x1b1636283ba8ddb 0x2482377c08b079e 0x4bc1654825850e 0x81c00649218532)) (q (w 0x28be1f18432930f 0x112252bc10b1355 0xd1c1de4a6d86a2 0xcf41dc4087810e) (w 0x29c6324831c94df 0x144a34cc10d0d31 0xa344f34a738a3a 0x29be537843e93cf))) (q (q (w 0x10ca53ac103088d 0x147429d4a77821a 0x29ee015800c94f3 0x1ac234cc2db0d31) (w 0x29c43404a7d8caa 0x2a0605081ba94ff 0x69a541c1810911 0x320d3c3430116)) (q (w 0x110c4fb8a8581d6 0x3ac038800c950f 0x110c4fb8485090e 0x32545c3ef1513) (w 0x256e4ad8a8d8256 0x2612547c1030375 0x58c2434a918b02 0x2a560b184889527)))) (q (q (q (w 0x8ca54bc5810b5d 0x171c2a14a998616 0x3d433a45c78642 0x2a6e01684488ceb) (w 0xd2254ec5830b5d 0x25c32640198032 0x127c250833a953f 0x27ee0fe89fa893f)) (q (w 0x2a744c7c41d131d 0x2a8e27784d49543 0x2a961b7836b0a91 0x2a9e2a683750a95) (w 0xee2554c127088d 0x20ba00cc3bb0032 0xa0c2a7482f8a62 0x10d400a83be9557))) (q (q (w 0x12dc2894aad868a 0x15e2558c531155f 0x15aa559c5930552 0x16321f8c57f07e2) (w 0xe4c1dc4ab39566 0xa041ee4ab5872e 0xce429585490a96 0x163426f8a9d066e)) (q (w 0x2ade3c585af0ae6 0xee402b80150b81 0xa0c5214ab9877a 0x36c1f64abb84be) (w 0x19da55ec431086a 0x10d406d83ed1572 0x13bc4174abf8862 0x2a944174445888a))))) (q (q (q (q (w 0x15fc1c3833b09e2 0x14b429185af155e 0xcec1f9838e9583 0x153455d86fa9587) (w 0x226c25783c1079a 0x2adc37086df0c92 0x2aee48b848f0a46 0x122a562c4e70b19)) (q (w 0x1a1424a4ac78a0a 0x20c45434ac98ca2 0x1214243838d070e 0xe1c2894a878946) (w 0x107c5454acb8a4a 0x128c29186c3153a 0xee402b8384959b 0x14ac4424acf877a))) (q (q (w 0x29b609d8a6c910b 0x28fa568c0010691 0x28fe29d85430732 0x2a642434ad389c2) (w 0x144c28a8419071a 0x14ac29186c3153a 0x1df43c18ad30f0e 0x130c25c848f0f16)) (q (w 0x128c1fb8a889533 0x265c4df877a9513 0x170c3594ad584be 0x2abc1c38ac295af) (w 0x1116417844509de 0xcf41f188350861 0xc7444e84aa906b 0x2b6e538869695b3)))) (q (q (q (w 0x23624adc95b0881 0x128c21f8a870696 0x2b760ba8972950f 0x170256fc12d1339) (w 0x17ec32b81ab0122 0x119434b8111067e 0x124c00784af13de 0x1ccc3a6800d0922)) (q (w 0x58c0bb81810306 0x12142438381071a 0x1d943be8783091e 0x2b8e489898695c3) (w 0x1de44c4c1851311 0x2b8c26d4ae58b46 0x16442c682d109be 0x2ba629885b295cf))) (q (q (w 0x155c26f86ed10ed 0x1ddc49985910b26 0x24ce1c684888ddb 0x14c43764aeb830a) (w 0x155441d46ed8ef6 0x1a3c46288230862 0x213c52d4aed8d16 0x10c431e867d0aa6)) (q (w 0x2bb42548ae107c6 0xd0c52287870796 0x1dfc3c58ae90f0a 0x1e242d18779122e) (w 0xf0427888848c7b 0x2aee2d88aba95c3 0x23642778ad5154d 0x12a43478823156e)))))) (q (q (q (q (q (w 0x245c2918ae11576 0x87a277c63d0b62 0x1ff417781fd008a 0x14ec2a084df04be) (w 0x1de44a5851d061e 0xe34245494b8b46 0x252c5734ab7830a 0x1bb255dc5a30ef2)) (q (w 0x2adc55d86ed861e 0x199255dc5a30ef2 0xfa456acacf1572 0xcf42188435156a) (w 0x231448a88231576 0x1a44347863311f2 0x123c25786970d16 0x2b861e587650efa))) (q (q (w 0x16441688ae30599 0x40c08c85550eee 0x2aec19e88dd0862 0x18cc2d18779156e) (w 0x245434588c50d2e 0x12a434788230d22 0x40c17782ca9577 0x2b9c2aa8433120e)) (q (w 0x1bb42d187790462 0x1de43c585ad0a2e 0x572376c7890b46 0xb441658ae394d2) (w 0x4642aa87770b22 0xdc446e84310206 0x11e4376833d06da 0x2aec24b88d9093a)))) (q (q (q (w 0x1a3c31988c51046 0x2b8425486970d16 0x1e2448b877f0f16 0x18f4252874d0b62) (w 0x1bb627787870796 0x124c03c851f073d 0x17ac170816f0b76 0x16d400285910c42)) (q (w 0x14c2aa83e907ca 0x208c0d68433076e 0x1a3434785fb118a 0xcfc1a286970d16) (w 0x42c4e589ef095e 0x1582002c3cb0b46 0x146c18684b3050e 0x1ddc4a58ae70462))) (q (q (w 0x10cc2188119067a 0x231436589151046 0x12bc34586910d1e 0xf8c23b847d08fe) (w 0xf2c00287190dda 0x1df43c184ef0f0e 0x245c3bf878b0eca 0x16c43c485a30ef2)) (q (w 0x1631e84a50e9a 0xf2c3c385231081 0x119203cc5b10782 0xb8629185130702) (w 0xb843c38aed095d 0x1e1425c834300f2 0x1e2c31e85b1000a 0x163c489170efe))))) (q (q (q (q (w 0x10ca03cc60b03e1 0xd3c26e41f18aaa 0xe7e26f882e85c3 0x34170c20705c1) (w 0xede29884b70532 0x208c3ff833d1375 0x12bc345868f11f2 0x14c4078848b0702)) (q (w 0x13be25b85710796 0x277c1c6806f0915 0x15c4277829d076e 0xe7a1dbc4b7071e) (w 0x2454218853b067a 0x12bc3458691118a 0xf8c23e8aaf0a3a 0x14c457483b7073f))) (q (q (w 0x79450643b78796 0x4644dd84dd0dc2 0xa1c4398777069e 0xe3c2b889b5156e) (w 0x1d341cf8531096e 0x14c41db8ae9094a 0x1e2c56087870796 0xe7e00289170efe)) (q (w 0xede26e836f09ad 0x169c55784790b65 0x11e625b85310ad6 0x137c3c383cb1405) (w 0x2abc41784450a3a 0x123c23c847b106a 0x245c3bf8531073e 0x17ec0d4439f800a)))) (q (q (q (w 0x217c25444458206 0x15cc16483cb05a2 0x1b6c2b784d10f0e 0x13462d98297136a) (w 0x12aa277c5ab0add 0x15cc3344561943e 0x16cc2958787135a 0x17ae3c284850702)) (q (w 0xf2c3c384fb1109 0xcc41c2463d8782 0x6ac55f86650122 0x23e44628ab902c6) (w 0x1a2c088848b0bf6 0x12bc4e583810d2e 0x12943a6863d08ca 0x1d943be838f0bd6))) (q (q (w 0xe7c3c283430aa2 0x1e2c3bf8917000a 0x10c4203883a8bd7 0x23e44628823157e) (w 0xf2c254868b0d1e 0x9fc3bd46698686 0x148c553825f132e 0x25a4442468d8a56)) (q (w 0x1e1c34688d88d97 0x17ac376c48f0cd2 0x245c3c587650efa 0xe7c3c280050aa2) (w 0x137c55545eb8efe 0x2b0c31e83b8906b 0xd0c244899f0702 0x148c43186c28c7b))))))) (q (q (q (q (q (q (w 0x197c567485f8a56 0x19a425a8ab50d3e 0x217c3c38a5b0796 0x1d943be863d0906) (w 0x19f4427866d0aa2 0x1e141a183e30862 0x19a6048864c8c7b 0x13842598a730a75)) (q (w 0x217c3c38a5b0796 0x18f42d8847d0f0a 0x245442780050f16 0x17ac1f184310cfa) (w 0xe7c3c28343122e 0xe7c3c286ed0efe 0x1d943be80050aa2 0x1648b877f0f16))) (q (q (w 0x27bc19e81030891 0x6041c0874d08ca 0x128c243848502c6 0x1b1c44d84ae873f) (w 0x147431ec53b0bd7 0x1e1427083cb153a 0xfbc574878b0f0e 0x2b343c383cb073e)) (q (w 0x1e2425185a30ef2 0x2a64256439f800a 0x19b447c86910d7a 0x4ac220833d0772) (w 0x60c1c08785001a 0xf2c2438485150e 0x128c5758acd0f0e 0x1bb61a884468883)))) (q (q (q (w 0x111a431c2a10619 0x149c19d8917869a 0x1de4575800d0896 0x2a743c484a30b46) (w 0xfe41f7800d0256 0x115c22f87190882 0x2bac1cf844b08b6 0x1e2c3c485a30ef2)) (q (w 0x1d321cfc0050946 0x341e5813713de 0x221408180eb0f0e 0xdb41b983790892) (w 0x1c40b1844b071e 0xfdc5448487090a 0xe7e00284a3073e 0x112c220caa5087d))) (q (q (w 0x1a36295868d0a46 0x1b4c3fd83311565 0x8f415485c30d72 0x208c2a1883b0b26) (w 0x280c348868f122a 0x6a235cc4e10952 0x1d340b488a5914a 0x110c38c8103024e)) (q (w 0xf2c35c844b08be 0x1e14399868d0f0e 0xfdc23c88d9093a 0x1d943c185a30f12) (w 0x221223cc48f0946 0x2912346c37306f2 0x252e00287338946 0x181c187893103dd))))) (q (q (q (q (w 0x132411e83470b76 0x150c29d859314b6 0x20ec27085530aee 0x1d943c18ae90f0a) (w 0x245441187870796 0x1a2c348868f100e 0x1e1c1e5823d8952 0xe0452487fe8aef)) (q (w 0xd340068183091a 0x117c38c895b067a 0x128c57285770896 0x8f22bbc7870796) (w 0x1e1c1e58789091e 0x8c4435800c847b 0x138429d851d0a32 0x245457487850972))) (q (q (w 0x24c624784ad0d22 0x8c42708a790a31 0xd2c00687850972 0x1a4448a8931069a) (w 0x8f422f8719095a 0xf2c2bb83f908f6 0x236424c894b0f0e 0x1de424784a30f12)) (q (w 0x1e2c002839f08f2 0x148c3468440847b 0xb6c15c44418a56 0x15de14382970eee) (w 0xfdc251844111b1 0x1e1426887769263 0x15bc2b9883b0962 0x1a3c31988230aee)))) (q (q (q (w 0x40c25487190d2e 0x10fc224844b08d2 0x1ae2258c3cb091e 0x1e141e587650f06) (w 0xe344b944d18f0e 0x1bc400681850aef 0x12c41a6834b09a2 0xfdc498878711b2)) (q (w 0x11e43bc823d0aa2 0x1e2c251839f091e 0x209c18e4005800a 0x122407983fe847b) (w 0x11e607882ca873f 0x10c2258c3430861 0xa5c16444d187c6 0x58407180fe8d73))) (q (q (w 0x143c040e382be 0x1bc6168831c800b 0x290a413c283064d 0x13dc55389bf04be) (w 0x144c2c083870676 0x24c6291852b0d86 0x2b3c4a5c65d0c41 0x1e1c27b888492b7)) (q (w 0x13a24b4c3c10796 0xa8c16749ad94fa 0x4e423389169377 0x341ff82a10676) (w 0xc342d780f50b02 0x12242d9850f0a06 0x6044cf8aeb090e 0x1a8a4efc005094a)))))) (q (q (q (q (q (w 0x110a351c34309a2 0x129457289f7123a 0x111c0418a62923b 0x16b428c4a03837a) (w 0x4dc0068231141b 0x247423d83f91406 0x168c3bc8181094a 0x6f408e83fe923b)) (q (w 0x114c041848d0e32 0x211c35183bd0702 0x23e4252877f0686 0x119c48e46a3918a) (w 0x16cc29587870d46 0x2ba425c87850302 0x125c25285a30ef2 0x23e43c488d912d2))) (q (q (w 0x1a8c34584ac8d47 0x277c24788d912d2 0x143a685a30ef2 0xcea351c7810f12) (w 0x44421b491d870e 0xf0c33449df87d2 0xee41df83e5078e 0xd0c55689df0862)) (q (w 0x119c231833a8cd3 0x287e037823288c7 0x341a583f9087d 0x290e1c3838d0676) (w 0x296e26a836d1451 0x11bc539c46d0675 0x1c640b18a0094f3 0x112c20a846d0916)))) (q (q (q (w 0xf8c5498a1488db 0x2a1e17c83269403 0xefc2268091153d 0xf1c1a189df0cd2) (w 0x19941c246698786 0x10741d488009527 0xe0423d8a6e8753 0x152c10985a09003)) (q (w 0x14c429184ed14df 0xe7e1cf84849533 0xd44279802f09b5 0xe1c521833b0dda) (w 0xbec2d04a438a62 0x1c6451f84df153f 0x12bc2048453089e 0x28fe3be8783095a))) (q (q (w 0x1dea555c4a315d1 0x12bc4df86970d0e 0x152c2a4825f0782 0x112c298852309da) (w 0xbe617c85a0955b 0xee2557c173090d 0xd0c33f866f0cd2 0x27661c389d88cd3)) (q (w 0x122455dc1830019 0x128c521835115d6 0x136c19e8a6b0efe 0xbc410687190eee) (w 0xf2c27a85a105f6 0x14c45488a990f0e 0x13cc2d5859a9487 0x290e0028a4311b2))))) (q (q (q (q (w 0x144c32383810cd1 0x1e0c291852b1262 0x24c600287650efa 0x19b43638691147d) (w 0x1df43c188470cd2 0x1dda334c3cb0eca 0xbec178871914d6 0xcec2d889d88f07)) (q (w 0x16841c084fd073e 0x1e0c3c48a910cd2 0x1e1c3bf83430796 0x1e143c484b91262) (w 0x143c0877f1486 0xc2c28c46698ef2 0x28fe1c3899f0a4e 0x1bea54cc4a30b65))) (q (q (w 0x1bee041808b018a 0x74c37d888f0639 0x1ddc08483110102 0x84c10c877b0e32) (w 0xb4417b82fb05e2 0x28fc19d84fd0b42 0x19a42518a8b15d6 0x290c25c80050346)) (q (w 0x1e043c485a30ef2 0x13dc29d87868cd3 0x1e0c2d0488f89be 0x19945678395111e) (w 0x277c04880970b82 0x1df41a183b9077a 0x23e452187850eca 0x1a4448a868b118a)))) (q (q (q (w 0x1446c8969095a 0x2045044765891e 0x6b411880830116 0x150c081851904be) (w 0x223c3c384470a3a 0x13dc1b7837d06ea 0x184a1bec00509be 0x1c640e987770df6)) (q (w 0xbec17882130432 0x146411882f70102 0xdf42cd85a10b4e 0x1d943bf84a31002) (w 0x1a442fd88f9122a 0x25a425686970d16 0x123c46c8499093a 0x1e0452184b90cd2))) (q (q (w 0x168c3bc86a30346 0x16721bec0050f12 0xdb426d820d0b52 0x149c282846d0676) (w 0x322236c4f50a62 0xeec4bd80810106 0xe041c3838d10b6 0x46416587768cd3)) (q (w 0xf8c1ff843301de 0x145c18583070916 0xc7c12f87fd0cd2 0x1a2c32488f9118a) (w 0xc443bd84af0d2e 0x16bc4c78597061e 0x1e1c52d83cb08da 0x112c2988aad09ea))))))))) (q (q (q (q (q (q (q (q (w 0x272a236c77f000a 0x16c451f45978216 0x11bc539866993b2 0x1e1c1e585970e32) (w 0x1e1425c83431262 0x143c4877f08da 0x14c425c446d8896 0x19a43b2c5b30df7)) (q (w 0x11b425184630f0f 0x7f43bb446d800a 0x14c426d81e5057a 0x10cc1a1855f0f0a) (w 0x42c2cb8633118a 0x1c643bf86970d16 0x11bc1bc84670952 0x123c46c896906da))) (q (q (w 0x1de41be844b08da 0x143c086a30b46 0x1704332437d8f12 0x1a8e14a82ce88db) (w 0x29ba38cc2f10b41 0x1de6291852b09f2 0x2212400c04502bd 0xc44ca488f89be)) (q (w 0x296c21c838e9263 0x20bc25b853106da 0x25ee1fe8570871f 0x12124efc1090351) (w 0x28c2504c3ad074a 0x128c2318a090932 0xbcc2cf4a0987ee 0x142338a38947f)))) (q (q (q (w 0xd0c3c14a4386fa 0x25a42ce838f0f0a 0x290c3bf8a3906f2 0xdf4002857b0f02) (w 0xf9c2368384871f 0x10c402b80150662 0x23143ff83bd157e 0x12a446e868b11f2)) (q (w 0x12940dc446d8796 0xcec2948a308953 0x26123c1c3f311b2 0xdf41c787858af6) (w 0x189c2dd4005800a 0x29da1c7c4b506fb 0x2a5c19d48dd88a6 0x59c371496991b2))) (q (q (w 0x1a4c2a046e38356 0x290e24f84889473 0x148c346898f08e1 0x1b6636c84aa94df) (w 0xae2539c26d0b85 0x4640d645598ab2 0x2a2e1e0888e94ef 0x15aa54bc3c11109)) (q (w 0xe8c4bc4aad87ee 0x2b0e26f84da9583 0x110a566c1850be1 0xcea570c3fb0266) (w 0x263e291868d131e 0x26fa40ec81d0d2d 0xa6c18649bf89e2 0x2b9e32a86d095cb))))) (q (q (q (q (w 0x121a576c451095d 0xff45574aef87ea 0x290652084ae955f 0x2bc619c85291539) (w 0x150a54fc4f5153d 0x1a4e1ea89990d26 0x150a554c8311551 0x4bc0db4af389c2)) (q (w 0x16bc1d4859a95eb 0x2be61a1890295ef 0x152257dc2f70b41 0x2bf629485af0b2a) (w 0x28e61ea8a391331 0x132257fc4b70ad9 0x8540af4b018966 0x2c162fc858e9607))) (q (q (w 0x2c1e01780ef0019 0x1e7a584c1370379 0x1a5c2564b0b85c6 0x2c3e116830c961b) (w 0x96a588c4b70a35 0x8c41864b1384ee 0x117c1718ad8962b 0x2c6640c8246962f)) (q (w 0x2c6e0b5816d0b81 0x97258ec2610b75 0xf5c4824b1f8a22 0x2c8613081e2920b) (w 0x2c8e245816313a5 0x2c9620f84150ad5 0x2c92593c0a304b5 0x4740de4b29896e)))) (q (q (q (w 0x263c3cd4b2b82f6 0x12240798484965b 0x20460858810965f 0xeea598c27b04b5) (w 0x2b9c5594b3391f6 0x2b9e13e89f09567 0x1ba613484e10dd1 0x21162c988450995)) (q (w 0x2cd6006887312f5 0x95259bc1c7064d 0x1a2c2554b3983f2 0x1fe03f81a09677) (w 0x1b4615386d10af1 0xf141dc83950a75 0x201c35e86a90cde 0x2cfe46c8486967b))) (q (q (w 0x23445a0c1e50491 0x10fc58384469687 0x137c0f285b6960f 0x121a26ac4d509ba) (w 0x18741244b45883a 0x2d1e1d083dc8c3b 0x2cfa5a2cb450675 0x2d26224844306da)) (q (w 0xc825a5c2c50619 0x3b400648b99172 0x2d3e14e8570969b 0xd5247ac13111e9) (w 0x11242218b5186da 0x2d561fb857096a7 0x218a5abc3f7169d 0x26bc5a24b598456)))))) (q (q (q (q (q (w 0x2d6e10182cc968b 0x22e20aac15503ad 0x127439f48b985ae 0x2d7e119851a96bb) (w 0x1cf25b0c131036d 0x5fc0dc4b63893a 0x2d9e1a5833a96cb 0x26ec10682a30595)) (q (w 0x2dae13586fe96d3 0x2db615e82211301 0x183c2dd4b6f848a 0x2dce14682b696e3) (w 0x912532c26914c9 0x22c415b48199032 0x142c5234b758c7e 0x110c0168b50948f))) (q (q (w 0xb426e4b518892 0xd2c5a24b778056 0x6f21a5c4490886 0x12225bcc17b01de) (w 0x325bdc171093a 0x12225bec135025e 0x2dfe52883ff082e 0x506003800b0281)) (q (w 0x248a5c0cb7d0379 0x2d325c1c223044a 0x2e1616682c9026a 0x1f6a20bc41707fd) (w 0xfcc59f4b8783d2 0x7941224b898676 0x2e3604181bc9717 0x14624e6c3c11399)))) (q (q (q (w 0x2e3e2d7847b060e 0x2e4628d85b10911 0x2e4e281847d0b65 0xc1c2d683091721) (w 0x3d414e8b8f1726 0x2e3e2bd856d0ad6 0x2e4628a83a50a35 0x1bda5c9c3cf1205)) (q (w 0xef25cac08d0136 0xf3c2a14b978686 0x18f61e5863c9733 0x12ba5cdcb870f29) (w 0x2e761e58b339666 0x1d125cfc1190865 0x2e863d6875f02d2 0x16725d1c1091221))) (q (q (w 0xd0c5034ba58426 0x1d5c3af875d0eb2 0x2e9e08c89b8940f 0xefa5d4c3cb0775) (w 0x1d4a5d5c7eb0686 0x156c2634bad8136 0xd0c46288070862 0x2ebe2df86108ab7)) (q (w 0x48c5d8c0a90375 0x18160bd86049767 0x96412a806914f5 0x80409482ce94f7) (w 0x2ede054800c976b 0x6f25dcc52f04a9 0x2eda08ec11d02f2 0x1b642c84bbb814e))))) (q (q (q (q (w 0x2ef60bc88e28db3 0x13725dfc3b706a5 0xd0c3da4bc1896e 0x12dc26b4bc38f76) (w 0x84c1068254978b 0x2a060e18a80978f 0x13225e4c33d09b9 0x23ec2574bcb900e)) (q (w 0x2f3e29884da979b 0x20da5e8c5350b65 0x23e41dd4bd387aa 0x2f5e29a8b5297ab) (w 0x2d4a5ecc5230a95 0x5e45b04bdb87f6 0x2a40de4b61894e 0xb3a5efc13717bb))) (q (q (w 0xf342574be18402 0x2f9607a830c97c7 0x6f251ac09d1469 0x2b40de4be7805a) (w 0x4dc5f34be9969a 0x1b44b94be7894e 0x57c494815697d7 0x1ad2494c1230082)) (q (w 0x8b428d46b58a66 0x2fbe1168bc697db 0x28e25f8c2f7064d 0x27dc09e4bf388be) (w 0x7dc5934bf58886 0x28c04f800c964f 0x7dc051825297ef 0x2dd418d4bf984e6)))) (q (q (q (w 0xdd42a283da97f7 0xbc12d45458756 0x2d342d88bfd8052 0x16725ffc2cd0592) (w 0x5d42444c018422 0x4401c4c03871a 0xcd41f04c0586d2 0xf2c25643df87be)) (q (w 0x15962b284b887c3 0x301e21888d30771 0xe2455c8ab095d 0x12bc1de83690026) (w 0x25921b4c3cd0176 0x14b42a549658a5a 0x14ac5534c0989da 0x303654b84ae9817))) (q (q (w 0x152a607c6471136 0x303c18f825f0a56 0x303e27c844b0a46 0x1d64607830f0ea5) (w 0x168c3b04c0f8ef2 0x303c3a8857b1823 0x16543614c0f930a 0x165660784f711b2)) (q (w 0xf0422588ab0eb1 0x221412f827f0ea6 0xc74168859c9827 0x305625786970c92) (w 0x30543a982f70b39 0x14a419d87590b02 0xf042258c130a96 0x303c295888506e6))))))) (q (q (q (q (q (q (w 0xf6419d45958b2a 0xde41b6882e981f 0x305627a84d69827 0x27ae19d83f313d5) (w 0xd4c1a5c4a30695 0x14c411981f9076e 0x3c40768073096e 0x27aa60bc00901ea)) (q (w 0x305c006834f070e 0x305e1838073096e 0x24741a783fd0019 0x1cc60b85710d76) (w 0xe340064c17896e 0x92260dc3fd1833 0x16a42b54c1d9146 0x305c28a834f1836))) (q (q (w 0x2e444f584b70a62 0x305e25b8531182e 0x2ac450984b707e1 0xf1455943f1982e) (w 0x245436b853b0792 0x1154218867d118a 0xf8c20d815d0e2a 0x15fc3af856b0436)) (q (w 0x284c2008b290a46 0xd4c26f80270062 0x1d541f887571452 0x12dc29885510eb6) (w 0x2ac428e8763067a 0x97c0644027982e 0xf261258245172a 0x2e541de83cd0eb1)))) (q (q (q (w 0x19bc10580c90dee 0x1943a683c90c36 0x88419e8941045e 0xdc41b58c170a36) (w 0x14c401383b703ca 0x169c24543c9896e 0xff42b5857101e2 0x106e22a869887e3)) (q (w 0xd3c1e483f10019 0x12dc60b8ab1004e 0x14c45138b8e804f 0x28aa013c027096e) (w 0xd3e41784b70a62 0x16843b14027804e 0xb221e4c44b08a2 0xbb42d043f185da))) (q (q (w 0x114422a87248b4f 0x1cb422987e08d33 0x117c391474d8d32 0x117c38a4a138f9e) (w 0x28a61748326944f 0x159e2b380f50545 0x28ae3a68a130fb1 0x283a486c5351219)) (q (w 0x1f7a60bc43f06de 0x95260dc72b08a6 0x3b41514c1f80d6 0x16ca610c2cd0592) (w 0x11443e04c238a66 0x21ee117887a984b 0x1d8260fcc1f04b5 0x84412d4c27804e))))) (q (q (q (q (w 0xdbc2d04c29842e 0x42c0d64c2b887e 0x30be1a189ca985b 0x12f4194833f1359) (w 0x30c61e5879a935b 0x145a033c0670101 0x127439a4c338442 0x26c1e589d0986b)) (q (w 0xcd419c8472986f 0x1fde25187f69873 0x23ba565c52b1595 0x129c43a48ef8a66) (w 0x2dee2528b7a90eb 0x284a61dc1cf15cd 0x14b44df46998d32 0x284e2bf8a58937f))) (q (q (w 0x266a52cc4a51655 0x129c47a499b894a 0x1b462ab86d091eb 0x2ce2595c4a516f1) (w 0x48c5404b398a6a 0x181625286049503 0x2f825bcc52b17b1 0x12944de4bd98276)) (q (w 0x2f5e2d88bd6937b 0x30aa43dc53310f5 0x114c2cb4be188ce 0x2aa62538aa88b2f) (w 0x280a4d6c3431359 0x1c0584a03894e 0x2c5ac40af815e 0x24a600489288163)))) (q (q (q (w 0xd0c1e6808d0779 0x2a6e0148a9a96b3 0x30ae0038009030d 0x121a49bc083126d) (w 0xeac1ee4c3d891e 0x7ba61fc54f0a96 0xf3437a401f803e 0x310e1a184ca9883)) (q (w 0x1d62622c4a50b65 0xa41664c47895e 0x312e2bd859c9893 0xef2626c57b1801) (w 0x2bd2627c3430796 0x6da23cc12f08f2 0x1cc1194c51824a 0x145462ac51318a7))) (q (q (w 0x23c46298ab098af 0x13a656b84e891e3 0x1c1a56bc20b1841 0x16743b14c53879e) (w 0x1fd262cc4df09c2 0x137262dc7ed09c2 0x10642214bbf977e 0x317e075813c98bb)) (q (w 0xb2a630c3af0101 0x141c2a54c63825a 0x319e1e7870e98cb 0x1702634c3f713ed) (w 0x1702635c16702ca 0x5dc2444107820e 0x31be33f843698db 0x31c6297827b04b1)))))) (q (q (q (q (q (w 0x1462639c0a304b9 0xb2a37dc5170df6 0x31d614b86b9005e 0x110c224836d12f1) (w 0x31260158c4892f3 0x31de1ba83730b41 0x146a63cc20104b9 0x9ac37b4c7b8a66)) (q (w 0x31fe09982ca98fb 0x30f2640c2030591 0x7f41664c3d87c6 0x32160fe8bbe9907) (w 0x29ea643c13b0599 0xd0c55f4c898306 0x115408685b6957f 0xa3415c45b785b6))) (q (q (w 0x1bc03989729917 0x3236405892a80e7 0x323e17781f50599 0x2de2275ca7d09d5) (w 0xcea53ec27f09f2 0x14ac4a44c9187ae 0x32562d187ec9927 0x168c3ce4c978f56)) (q (w 0x4243914c998f1a 0x7a43534c9b8232 0x1d4408587a48d4f 0x42c3c94c9d8e3a) (w 0xeea64dcc9b0e36 0x1fba64fc2471146 0x2d22650c79f03d2 0x1fda5a4c4a307ee)))) (q (q (q (w 0x1fda651c36f06f2 0x305a652c36b06e6 0x2b0421187f7099e 0x26bc4b98ca30676) (w 0x108e1fb84a3090e 0x133e1f0809b107d 0xefa416c82d13bd 0x328e1a18ac18136)) (q (w 0x277a653c1190575 0x206418d4ca982d2 0x163c2a984c89957 0x13242b98824995b) (w 0x17144ba858f10ee 0x9a418f48259046 0x32c616b831c995f 0xaf2659c1fb0599))) (q (q (w 0x32de06c8cb58516 0x235257dc4f515f5 0x18cc6534cb98136 0x1d6408c87ce9977) (w 0x1b4a65ec4a50946 0x1ff43de46258c4a 0x8540634cbf92de 0x14cc50f4cc18196)) (q (w 0x287e28985190cd2 0x2992661c2970add 0x1532662c2d712ae 0x331e29585230506) (w 0x279e3c98c9b13cd 0x12b2664c2e30639 0x33361e88ccb95a6 0x333e22b845b0cae))))) (q (q (q (q (w 0x12d434f8ccd0ca9 0x163c22b845b0aa6 0x208c48a889b0b26 0xc7432186450c8e) (w 0x27e22a9c2df09c2 0x4a416649f988b6 0x15446104ccd840e 0x334e10b888699a3)) (q (w 0x914123801703e5 0x1fee11c87fa99ab 0x170a66bcc2909ad 0x1fec66a4cd985aa) (w 0x195c32a860d0d6e 0x12b427284570732 0x226c2a18541095e 0x1ade3228647122a))) (q (q (w 0x6e23fdc3fd12b9 0x7c2644cd5814a 0x148200fc4e11436 0x8bc12c45218732) (w 0x164c3068cce99b7 0x208c48a889b003e 0x190c3228647100e 0x9a418e84e10c7e)) (q (w 0x1af466784ae8c1b 0x7c35488071136 0xb7c53985bb0c0e 0x7e134826d0c1a) (w 0x2efa24dc09f0935 0xff42b7460796ee 0x333e0b685b48c1b 0x305266ec4ed0b39)))) (q (q (q (w 0x305629984b703f2 0x145a66fc1690e79 0x2e62670c525070e 0x79415e4ce384de) (w 0x339e29785b299cb 0x33a613881cb13e1 0x326c16b89571961 0x33ae3c989578e46)) (q (w 0xcea676c1150b69 0xf5c1ec8a790afa 0x13e43ea457d938e 0xb4446b826f1896) (w 0x271e3da831d063e 0x2b22677c4f116f1 0x1504204845b0732 0xf543ec84ad1332))) (q (q (w 0x1f5462589151136 0x85c10986450c8e 0x1f443e1831f04ea 0x1ed4678c25f0312) (w 0x33d62b9892499e7 0x16bc2a587d911ae 0x14bc2918cf79462 0xd9c2048ac899f3)) (q (w 0x15042a184ad0732 0x1f5413783d51332 0x208c48a889b19f2 0x271c32186450c8e) (w 0x6243e887c3033e 0x1f3c3828cf30f6a 0xc40a1419f8392 0x58429a80fd09b6)))))))) (q (q (q (q (q (q (q (w 0x138422587d302be 0x1f3a0a1c58f116a 0x12bc3e74cf387aa 0x50c67985430b0e) (w 0x191c41189151136 0x235c4e386430c8a 0x1f5462587050fb2 0x84c139820b042a)) (q (w 0x97c3da8275042e 0x57c5fe80aa8287 0x307c19d847107ae 0x844614821d0afe) (w 0x2a9c2d78a310436 0x148c297854d0a96 0x127c2d68aa688e3 0x2f12238c52f08e2))) (q (q (w 0x13843e9853503f2 0x190c411858f09be 0x15cc3ec88d7063a 0x161e3da85af1462) (w 0x13844e3caff0fa5 0x191448a83cb0a76 0x1ed43ec88d7063a 0x33ee2938a7895ff)) (q (w 0x2bfc3e74cfd930a 0x161c28e85a919fa 0x67c0a184710faa 0x115c32b4143893a) (w 0x50e0a18314833f 0x15ba238caa711b1 0x202c0d5447788ee 0x9cc678870499ff)))) (q (q (q (w 0x202c4ef4cf18f9e 0x1cf40b483190c7e 0xb5c3ab825f19e2 0x83462543198f26) (w 0x14cc57f825b1852 0x1f542c3851d0b52 0x6b4041849d19f2 0x18fc321880b1046)) (q (w 0x326c3da87cf063a 0x1e4c3da872305ae 0x202c18081a88b0f 0x1d5c18c858695ff) (w 0x1e943da81430e46 0x202c31f8cb08633 0x5a467cc9df0b0f 0x50c39183190e7a))) (q (q (w 0x1d5c3da87930f4a 0xc6657f863e8287 0x1c8c64d8ceb1962 0x168c3eb4ceb8f26) (w 0x340e2918c089a03 0x1682682cd010f49 0xbec29484f914f2 0x341e0a18d048a53)) (q (w 0x33c66808cf10f69 0x6440c6841101f5 0x184411381e1046e 0x1542da85bf0bba) (w 0x27540d5810f022a 0x33c439e8169060a 0x190440586370bda 0x1db43e1831f0c7e))))) (q (q (q (q (w 0x1d5c3da823f0f26 0x156143825f028a 0x14245d48cf70fa9 0x96c12a87cf0106) (w 0x3d4078848b0702 0x21dc29981e5053a 0x190c45888f91046 0x1f6446b831d0c7e)) (q (w 0x3ee14387b50f26 0x3ec2bd8cfd1461 0x1e9468380551a0a 0xa340a187d680ab) (w 0x3ee3c987a5050e 0x1543da8ceb0ead 0x4545d740558f4a 0x1444ea8227021e))) (q (q (w 0x17b41828191046e 0x18fc320880b0c6e 0x126453c414382d2 0x235c680857b0b3e) (w 0x50c3da831d05a2 0x1db43e1849d0e7a 0x123c3ab823f0f26 0x1e9407d805512ae)) (q (w 0x1563ab87b50f26 0x15407dc5331889 0x50e2b986c280ab 0x1520c6c21b16f1) (w 0x7144f841e18626 0x8de1e58836844f 0x2d8a238c52f08e1 0x12ac34b85fb1952)))) (q (q (q (w 0x123c3c987231456 0x8ec05b45dd8f9e 0x21c1b48cd90072 0x26fc26f87d30b1e) (w 0x1b0c2b985a90a96 0x22c1e6876d0fa2 0x17d441189d308b6 0x1a2c2fb866d0baa)) (q (w 0xe1201cca611016 0x1bbc4818ad315a2 0x173c33080390faa 0x17f432886570cb6) (w 0x245434584ad0926 0x116c22b85f71016 0x1c141e689d314c2 0x51417a8327039e))) (q (q (w 0x5a42d887d10f86 0xa1c4e340398f4a 0x164c15c87d509c2 0x15cc41185c50d86) (w 0x279c41685f50fae 0x28ac64d82db1952 0x1cf40b480390e46 0x308c138879303c2)) (q (w 0x1f643e787a500aa 0x21e25287568073 0x298201ccc230072 0x17ec53040b782d2) (w 0x1c141ea84ad0d2e 0xbd43ea8327039e 0x5a424785ad08e2 0x17743d28ce90e7a)))))) (q (q (q (q (q (w 0x1e9402a803904e2 0xe661180870f9e 0x15ec2838c0104a9 0x168c3eb8b8f1462) (w 0x9c417b8c230b62 0x21e02a87a50072 0x239c625837911b1 0x21c17b85a30fae)) (q (w 0xe63d280550072 0x46c00e84b50999 0xa2c58e86270bbe 0xadc15d8b730512) (w 0x13cc2d0405583d2 0x7864118924810f 0x248a11dc2b30359 0x7a4125808f012a))) (q (q (w 0x173e0b58cce88e3 0x1c8a2eec10f19d9 0xaec00682db0246 0x6e408180eb02fe) (w 0x922308c4a50376 0x91231bc25f0106 0xa2c17f847104c2 0x20cc45888770512)) (q (w 0x11c60f4831d0c7e 0x249c320c5231475 0x9a402a87d5162e 0x22c44038823048a) (w 0x7a431f86431066 0x1db43e787c308e2 0xbfc43b40558fa2 0xc7431f80551162)))) (q (q (q (w 0x7a43da87d911ae 0x26c43f40558f26 0x11c601c877f0eae 0x1f543c184f716f1) (w 0x312a32dc25f04d2 0x132418e84df05a2 0x185c41989750c7e 0xbfc2b7865b048a)) (q (w 0x15ec3c981e9050e 0x168c3eb8b8f0966 0xe43bf87b500aa 0x13dc51b465b8f4a) (w 0x9a43ea852316f2 0x149c51b44f784be 0x1c8c416c46f14f2 0x2fec16882d711ce))) (q (q (w 0x168c3eb865b09ee 0x1e4c3d281e900aa 0x1563da80390efe 0x2c7400a85df0235) (w 0x91412582bb124e 0x190c41988b11046 0x15cc0d1831d0c7e 0xc0417f856d08e2)) (q (w 0x1f4414382890516 0xe43bf87930eda 0x1f5c3e984b70f9e 0x1543ec88d70b46) (w 0x1e4c43b87a50f6a 0x1f6418e863f1162 0x27aa238c7b511ae 0x11c427bc1e5076e))))) (q (q (q (q (w 0x1f5c29884b713b2 0x1543e987a50b46 0x177e25b8b8e88e3 0x1f4c23885a30fae) (w 0x1d5a02ac7a500aa 0xc4c39e8169044e 0x11c625281bc844f 0x58c08181a50eae)) (q (w 0x284c648465b8106 0x14ac43bc54d154e 0x1f54382887f8a46 0x98e12f826504c6) (w 0x1d5c38281c70c21 0x216041808f010a 0x91400a8263119a 0x1db43e887c30496))) (q (q (w 0x2de2491c1e90fb2 0x13843ea892584fe 0x74373495789be 0x1b9e26484cb096a) (w 0x115c32c86cf0af1 0x13242c78593096a 0x279e4118975138f 0x248e0f489230575)) (q (w 0x22c442786d7138d 0x279c30b89230c5e 0xa240f487d70fb2 0x1d5c49d86109247) (w 0x21413188cd012a 0x1f0c12582450106 0x279e3ec876d0fa2 0xc4c30289290019)))) (q (q (q (w 0x2140d787571276 0x1a7c1a385bf009a 0x172426484cb096a 0x279c30b861b12ea) (w 0xa2c0f4876d0f86 0x1c8c15882d10602 0x255c17f892305b6 0x1f3c02a85a30fae)) (q (w 0x1f643d280390efe 0x98c1c749238f26 0x186442782450992 0xa2417f89230c5e) (w 0x1e4c0f4876d0fa2 0x1f5c4ab80390efe 0x1543ec87a50b46 0x91412f8226871f))) (q (q (w 0xa742b64227860a 0x1db43e186e701a2 0x7a426484b30fae 0x248e01c877f0f26) (w 0x248c1a380e10b7d 0xfac11382250606 0x115c155869f0cc6 0x271c25a85731456)) (q (w 0x1324265858f0b26 0x186442786390dae 0xadc317862b1162 0x7a43e7876d0f86) (w 0x255c01c877f0f26 0x1543ec87a50b46 0x196c18240e1871e 0x1aac31985cb057a))))))) (q (q (q (q (q (q (w 0x336435084b50992 0x1f44125824504c6 0x89e0f487d70eda 0x1a7c0b685e10235) (w 0x32dc00e84b50dce 0xc1415e84c90996 0x185c31c85c512ea 0x1db43e182270c2a)) (q (w 0xc9a00ec2db03d2 0x1d5c49d86110c6e 0x234431982bd0bba 0x1a8425a84c90d56) (w 0x8941118cd90b76 0x38416882d5003a 0x1f0c0f48957071e 0x1dfc3c9876d0fa2))) (q (q (w 0x168c3ec80550072 0x54466401d8f4a 0x1f443e182bb010a 0x73c06640158eda) (w 0x9ac1b8836b0e0a 0x137c2738723105e 0x22c436b858f124e 0x98c2e186b3002a)) (q (w 0x92c122808304be 0x1f4c3bf876d0fa2 0x561ac87930512 0x57c0ae81cb01fd) (w 0x40c417837105ea 0x249c15d84df0e46 0x185c41185c50b1e 0xcec6098793002a)))) (q (q (q (w 0x1f4c25b853113b2 0x21604c877e802b 0x98c04280931199 0x1f443e1824b048a) (w 0x1dfc3c987a50eda 0x26c0d740858072 0xac4042861b0b92 0x1aec2b983fd002a)) (q (w 0xc0417f856d0ae2 0xe43bf8793050e 0x31143ab84b70f9e 0x168c3eb87d30a62) (w 0x1dfa00ac0550f4a 0xb542dd40858136 0x18cc0d782b70bba 0x1f545d486710bf6))) (q (q (w 0xc0c58889490702 0x92c1318221044a 0x1db43e887c30492 0x1f5c25b85310f9e) (w 0xc4c39e40e18b46 0x43c5c1830502d2 0xadc15e82d5022a 0x185430b86390b8a)) (q (w 0x1f443e1801501c2 0x1f643bf87930eda 0x14c46228757010a 0x1e9400e87d300aa) (w 0x12dc4ec84f70072 0x1f5c00e87d30a62 0x16fa00ac7a50b46 0x27ca00ec095011e))))) (q (q (q (q (w 0x28dc403851d0d7a 0x312c26f83790992 0x1f4c0f482f711ce 0x1f5c5c785df0966) (w 0x5453e87d50b46 0xe43bf87930f4a 0xa7200ac0550f9e 0x14ac2a6403981ea)) (q (w 0x326c3ab40558a46 0x38625b8bbe810b 0x46e2fe868308c1 0xb32111c3d7181d) (w 0x18fc08188331682 0x145a113c31f1122 0x98e2a68aa7168e 0xb2460f8bfd1699))) (q (q (w 0x2ffa1a3c20316b6 0x6321b8c1f510f6 0x9d41b8418d84ea 0x5452283718a46) (w 0xfae60f8bfe871f 0xe3e3ea818d071d 0x25a2230c2f10029 0xbbc39144f79596)) (q (w 0xb4400a83cb106e 0x17763ec87cf0fa6 0x221c2f0c4b71a01 0x543d285dd0436) (w 0x184608f800c8bbb 0x17763bf85dd071d 0x18562a186870d91 0x18be270862b8796)))) (q (q (q (w 0x12d4350855314e5 0x18bc2d183cb003e 0x1db43e887c30fa6 0x1f6400a82af0f4a) (w 0xd1c2f08cd2803f 0x1dfc3e787a5003e 0xe3c3da85dd002a 0x85c625401f8efe)) (q (w 0x154e3d28d01071f 0x2ffa2eec1f504b5 0x17742d9894103ea 0x15ec60083ea8bc3) (w 0x16cc2a985e10972 0x30822a9c461002a 0x11842a98203182a 0x112c4c14461802a))) (q (q (w 0x1dfc230801e8aa7 0x118624786c2803f 0x226c2c786410959 0xc7432186471046) (w 0x1545bc83c109be 0x178616887d90426 0x1f4c27083cb0a85 0x191448a82690fb2)) (q (w 0x1f3c2f087d510ca 0x86c51245e185a2 0x340400a84b70c5f 0xeea2f0c7a50bc2) (w 0x115c5648393011a 0x226c25684af08b6 0x62431f864711f2 0x1f443e18315063e)))))) (q (q (q (q (q (w 0x18de1e087b50f9e 0xa0410b8705110a 0x18da320c01f04be 0xcec1eb870504ce) (w 0xc5424f86c30afe 0x1f643208055154e 0x18de00f85230f6a 0x18dc25c8c551291)) (q (w 0x18de291801f047e 0x23c2320c3d912c9 0x178456b465b8a46 0x33bc11f865b002a) (w 0x17863da801f0c6e 0x1ed4134862b0f9d 0x1f643e984e1003e 0x1ada315c5e10faa))) (q (q (w 0x1f0c31f88330796 0x130c00a82af0fa2 0x1f543ec8269063e 0x1ed43e785e10c56) (w 0x102c2bc45e1803e 0x239a315c58f0b26 0x123c4cb844b05e2 0x340429180151462)) (q (w 0xf5c4b446378f4a 0x15455387050cb7 0x148c31b825f04ce 0x147451846378f9e) (w 0x137c4cb853d091e 0x14f64738c4b0896 0x14f2341c48f07c1 0x542d187d705e2)))) (q (q (q (w 0xc7c32289150faa 0x1f5413487cf0f4a 0x7c3da85e10c6e 0x245429e87d6803f) (w 0x14f618f86450b46 0xbcc279846f0b41 0x1f64270861489e7 0x1dfc13485310fa6)) (q (w 0x14ac3ea83cb0a66 0x1e94178853c8bc3 0x1f5413485e1002a 0x1f3c299852b0efe) (w 0x25ea00fc01f0f6a 0x7d4610453d8532 0x185616c831c8bc3 0x1cd231bc267132d))) (q (q (w 0x188c149469f85b2 0x1ace13389428c47 0x1ade323889b17c5 0x16fa35dc83f095d) (w 0x6ac08b811102ce 0x17a40b746e7835a 0x26c53b416f8b72 0x20be433824a8bd3)) (q (w 0x40c110883f835a 0xb24165830d03ca 0x27e41e388fc90cf 0x13e43cd4887867e) (w 0x23c61e686fc919b 0x23f6194832d086d 0x794121825b0009 0x188a491c25f0106))))) (q (q (w 0x2cea06ec1dd01ba 0x134424546238896 0x11943458381118a 0x224448493b895e) (w 0x255e1a189389287 0x5ba4b2c04502b9 0x31ca4bdc091012e 0x15a45c74983845a)) (w 0x279e252872e938f 0x4f5ca790b3d 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(10,117660227911766),(12,100957333674372041076719688),(14,122406174417886809864421391),(15,117660630597718),(19,133606166216734),(28,116010960470195),(42,16174940336),(47,126033247002113479417102347),(51,112163810410637),(57,133605092581515),(60,1819510327638024198),(63,544755278406032920444406988938),(66,7896026205551489368087),(67,1121523315305423032),(87,95668115996815),(88,8929066404873044705419),(91,1288061931101593617),(110,282270278373146871828672757766),(112,8966189603542111928454),(113,65289816507427531120648328),(114,14832328853),(125,1433759),(131,1012654900665982928595003260938),(141,2434136767347830231678982132613144),(142,8191196629278802469006),(160,963870386017198219),(161,16175038581),(170,8006751720834031911056),(183,163425615864559321056148537350),(198,16174751919),(203,529896368500471543287483908110),(207,1010195645752699359689353789506),(211,31133086873863885886242833),(240,1896143544348737592),(241,1819509228529090594),(247,1324087980348203014),(248,12618099930801560543254),(249,1324114369164140550),(273,132505379938449),(275,55617339503364286944894990),(276,1342104577746755594),(283,4464621029226963206169),(285,10551794345579810906126),(286,544999333566095416),(305,8892402629993502687376),(328,34458075451054643992690706),(329,11289920815357093109778),(342,15200639565083328266260),(368,8781690634857973473415),(371,74957828291419568188260376),(380,1121523865061171353),(396,1445687919401754646),(409,14794739153262386675778),(419,8781690611767021273263),(420,12027736550504451858438),(421,1040449725516693654),(423,16309346502),(436,7140235206648326674794321335689230),(440,1085490118092316847),(446,1598832846787936290),(450,181424519471114),(455,136905506619569),(463,8929224051753341321418),(468,14832836817),(475,1071983720075436198),(484,70124486651089690659840030),(495,16107839632),(496,193521630584924),(501,71939314343690258917744806),(502,1522279351851835410),(504,1121502422369714342),(523,1089992620221554834),(525,4464634531228745654297),(529,133606300901530),(530,7563885732483294199948),(544,1085489570417098953),(546,238054401105946),(560,16376537181),(561,136903762043084),(562,436897547735875654),(566,2312474498585014647201034555375650),(568,87421510402190),(571,1099011914708263090),(572,8191183131674529751187),(589,8781492448984833335435),(591,14832697501),(596,87971601793166),(600,1540287703315832914),(602,23757471843),(605,96218408804491),(615,4169401060402902851606),(616,1540347076943732806),(618,4827785482278861670450123736801302),(627,1621357445551800392),(628,297137347494842340577020051490),(629,297139463225707137219013705794),(631,133605495554226),(633,1121523314298642585),(635,1121528814205944008),(656,32946918352194336587268140),(660,136905372835993),(670,133605830877331),(674,15906709713),(681,136901546549337),(684,93696068076206599713513494),(685,15237528576022754820183),(688,3579082729849721864214),(690,134705611301043),(691,134704335896755),(698,13872496542212319518776),(699,133605092442251),(700,1675403390463148084),(702,616567590700032063271412637841),(707,157784281112601),(714,136905372188702),(715,3579060207452397232153),(722,26106282042),(723,1121523865061171383),(730,14351864145614343323654),(731,4464580488031405129753),(732,14647012050793696149510),(733,1747451634491162658),(734,526953045662466066),(735,14942159955973048975366),(736,15089733908562725388294),(737,1842027226665943074),(738,3449143),(739,4169432579004432842800),(740,3514655),(741,3547451),(742,20334518328),(743,117570471193471488694116358),(744,3350793),(745,1769969632628015138),(746,3481873),(747,3514641),(748,3547409),(749,1805998429646979106),(750,1071957328440713358),(751,136905507004598),(752,1089973376754573487),(753,3449113),(754,3514649),(755,3547417),(756,1288077325875142687),(757,202866405605456),(758,3416349),(760,1094477526070411403),(764,1116998272918749241),(765,3547423),(766,14499591248083033849922),(767,26576044090),(768,26844479546),(769,27381350458),(770,87971601784979),(771,8781690634858845749391),(774,134156727500947),(775,3186987),(776,824242854582894726),(777,1288059732078305294),(778,175929981149239),(780,3481903),(782,34155991687194967395319822),(783,3186995),(784,14315123807345938333762),(785,226513958740060),(786,3055923),(787,3187043),(788,2892087),(789,113652751966364216383176756),(790,1400645325454360590),(791,1071983720075305143),(793,3547447),(795,3579082729848245182481),(796,3416379),(797,13872496542762075086873),(798,508966138500882520),(800,1085497268072161425),(804,3547457),(805,3187015),(806,2028448957264014187361744988487686),(807,3219787),(808,14647165200672710262850),(809,3252579),(810,14942313105852063088706),(811,15052993570294320398402),(812,3285347),(813,9187564045973952462993),(814,3187019),(815,3318091),(817,3318099),(819,3318109),(820,15168282811),(822,3481935),(823,3514703),(825,3187027),(826,14161469587),(828,130855441088611),(829,29319698144468883112124441),(831,3514711),(833,193528878473313),(835,29058670640),(836,1445717610041311280),(838,16175014089),(841,4169432588351825117201),(842,508966136890007600),(844,117657945710681),(845,1950089428668399638),(846,188571210792974),(847,6715317470896962609180),(849,842273746773524627),(850,2941263),(851,31435871654542306642878486),(857,11806461178466844139537),(858,102816082608270),(859,176478126538769),(860,1094477526137757862),(861,3579064711049407283214),(865,16376537308),(866,360328654200455182),(869,13208954238642357551174),(872,222109201236019),(874,333304857412976654),(876,4464634536726975152184),(877,16175128798),(881,1012721393541574235948121825294),(882,1914091971287842864),(883,1002817873227291193748928831502),(884,36574175471422335386845231),(885,596759038729620380977033912376),(886,8523395679932774531207),(887,508947441903681553),(888,21476352065),(893,133056746307754),(908,136904768684215),(921,1974487),(934,136349643120727),(946,16242204894),(956,16712081624),(961,1121529914052993224),(962,16712098008),(963,133055806808251),(1019,133605160050886),(1020,783705507583754289),(1021,1094496770007195795),(1022,864786795631353905),(1023,1504264404458881094),(1024,7969822190145161576593),(1025,9150233644884560453681),(1026,911181903773496907051444265040),(1027,3383655),(1028,2941249),(1029,3383583),(1030,2629919),(1031,176473696845846),(1032,3247018808625449869326),(1033,1117019159009239136),(1034,1117019161626460249),(1035,69518842983037269615321177),(1036,1445681871819456550),(1037,1117024659184681049),(1038,194068164837424),(1039,2941215),(1040,157784281120816),(1041,3449209),(1042,8539496118570289373311757392994342),(1043,1085473625417711761),(1044,4464634540573453647920),(1045,1117012018828288152),(1046,136905506889881),(1047,1292558934397468686),(1048,119311441690777),(1049,3383599),(1050,8892402614601480544361),(1051,36574175471427284195803161),(1052,4464634536726706651192),(1053,13872496542763753201752),(1054,2892063),(1055,1734183115005848895502),(1056,132507124990160),(1057,999914580024598730),(1058,36573843430029008950460454),(1059,12322934004627232448586),(1060,8855473062466563088465),(1061,8855148803293056737310),(1062,247613398103517356856889933858),(1063,3481959),(1064,100617260687510),(1065,12282380438),(1066,3088695),(1067,100617260548153),(1068,1094496770007425226),(1069,119311240405195),(1070,3023183),(1071,1094507215367856330),(1072,11142297321521979711530),(1073,8929066404872709161106),(1074,1441214007528063023),(1075,463045192032744552131226492942),(1076,770202401591640094),(1077,8191322754810400415879),(1078,1080955727306866742),(1079,911230258850786995620417052720),(1080,124523824041332732282282032),(1081,1094477525801844870),(1082,968374535870169230),(1083,8966203118190761214097),(1084,999917328803635350),(1085,129754184671371),(1086,166578092195854),(1087,133606837452945),(1088,27649384504),(1089,725165861937872960),(1090,16175136976),(1091,544988887064846350),(1092,1121523864993988761),(1093,136905506832562),(1094,132507124908234),(1095,16174940265),(1096,292760366138703886),(1097,10536615994),(1098,1121530463808848073),(1099,8191322730618527359118),(1100,6752228991040782237832),(1101,3514721),(1102,2892097),(1103,436899746759057456),(1104,132504104665248),(1105,2744623),(1106,3579082725447916797974),(1107,10537361542),(1108,8781690611216795689130),(1109,436897547735801904),(1110,1445681871819423758),(1111,10671579270),(1112,3383607),(1113,36574286156372784414244886),(1114,544999332492353592),(1115,2629943),(1116,2398324453952576495638),(1117,2810167),(1118,1292563883072208918),(1119,3449175),(1120,2810143),(1121,1292581477405999126),(1122,3383639),(1123,3088727),(1124,3023135),(1125,1292563883072307222),(1126,1121524412534620214),(1127,1292563332980850710),(1128,3547439),(1129,2810191),(1130,1771099121151404851214),(1131,9150548936445525671993),(1132,1810632),(1133,1117010367546597430),(1134,12618009843415447429145),(1135,8486340030308973068315),(1136,963876435008340014),(1137,842260551895761030),(1138,8191196629828960985235),(1139,136905506881720),(1140,999901932284985486),(1141,999917878961684627),(1142,1071959527463968934),(1143,129755929600175),(1144,819734303528853558),(1145,292760367212576782),(1146,118208238706835),(1147,87421577412742),(1148,3383631),(1149,2892111),(1150,188022327369750),(1151,136905507012824),(1152,2744607),(1153,360326455177199633),(1154,1085498365838753937),(1155,98417969029258),(1156,64683360916870705436606478),(1157,1044962120432017583),(1158,1040432130981970062),(1159,13208413754460270542886),(1160,2398328957551734079502),(1161,842274297670213779),(1162,3481969),(1163,8191327264457543041159),(1164,1441187618644942865),(1165,118211661627592),(1166,14228742344),(1167,118208171532426),(1168,1094475876803010707),(1169,130845172359183),(1170,16175136961),(1171,13872496542762679066649),(1172,6789122482487138918535),(1173,27649384496),(1174,292760367212609550),(1175,1116976274834137143),(1176,119311374540951),(1177,122060555894923),(1178,999920077649698975),(1179,999886538785611791),(1180,13208332681418425950255),(1181,66496602112876855356424262),(1182,9150310227517561577527),(1183,8892402629995381784720),(1184,130857051480203),(1185,2398292928204959301649),(1186,13577312602189237444625),(1187,13872496541113814548536),(1188,132507124908202),(1189,12212194982943049449538),(1190,7084261359569871495198),(1191,999893136259145867),(1192,122059885199560),(1193,999917328333758611),(1194,136355885498585),(1195,13208332681419566800943),(1196,292764765796057110),(1197,826974172487537723501651214402),(1198,999920077649698963),(1199,130853629149326),(1200,1103514963975757970),(1201,8781695141208057757871),(1202,7969822186296669536401),(1203,102816283967647),(1204,136905037021384),(1205,71939646493174924548374592),(1206,1080959577744744497),(1207,1080943079768596527),(1208,9150449786876590481433),(1209,133605092835482),(1210,3449191),(1211,999917328870465671),(1212,8191349782456284315798),(1213,163425615864572832405390508047),(1214,7084297404314104045593),(1215,13872496542762007986201),(1216,102815746965555),(1217,8781492448434473541767),(1218,16712106200),(1219,1040432130444902538),(1220,122059885076619),(1221,1094477526070509718),(1222,1094477526070542490),(1223,16175014092),(1224,136905573990601),(1225,116561923940489),(1226,119311374540934),(1227,436899747295928368),(1228,1585329197751664657),(1229,87971601817742),(1230,1094496769738989718),(1231,14899847322),(1232,1094498969164882074),(1233,1585320401323089945),(1234,136905573982409),(1235,999917328870744214),(1236,1080982122229792827),(1237,3247018815222519644182),(1238,4427691503485559865415),(1239,122059885224090),(1240,806231205188165770),(1241,1288077324264357913),(1242,1094498968359362743),(1243,134156727935186),(1244,2066283061724846407694),(1245,8929061901822569136274),(1246,1022432576684834975),(1247,132506990731457),(1248,193528073035864),(1249,4169401060405654667278),(1250,9187564047074940551344),(1251,1121529912039489715),(1252,188572754444368),(1253,3579064714900986707990),(1254,1085498363892015185),(1255,157786428866640),(1256,3579064711049407315982),(1257,436897544447148049),(1258,1288061931101593622),(1259,3579060201952221806617),(1260,15973761229),(1261,8191070525190499868814),(1262,130857051701387),(1263,1288059732078313497),(1264,1085498367583994039),(1265,1544765462205054998),(1266,184170278207502),(1267,122606015725596),(1268,3247018808625449877526),(1269,1121530461325557913),(1270,3247018815222519611406),(1271,3579064711049407315990),(1272,106114684551321),(1273,1657386792527921249),(1274,3247018808627060531226),(1275,999917878962176135),(1276,193522167455817),(1277,127005875183766),(1278,106115221422225),(1279,15906660574),(1280,86446387447654465380212767),(1281,100953275899622720009322576),(1282,12282175623),(1283,594280739987528464798545690654),(1284,136905506889943),(1285,123314123386402266510065730),(1286,124259646652586),(1287,8486502191785355919560),(1288,1657386792527863856),(1289,16309387477),(1290,1288077325875011610),(1291,289712427268365160154757873716),(1292,133604824416456),(1293,13208413754460270772294),(1294,100617193570454),(1295,1062973770632347803),(1296,71939609680746622754275463),(1297,1121527164602958040),(1299,5829855740962542395422),(1300,106115154444448),(1301,136353804386393),(1302,130857387704518),(1303,1540347076943732758),(1304,136905507045596),(1305,122059885224136),(1306,87420973490319),(1307,136905507045576),(1308,4169450602750334599185),(1310,1121528814340243664),(1311,1121530462130856089),(1312,4464634540575601393744),(1313,999910181373714586),(1314,1974494),(1315,8818566106408933826770),(1316,184174707966032),(1317,436899746759131150),(1318,3579082725450802520081),(1319,436897547735842830),(1320,999914579554689163),(1321,999887088878010507),(1322,11437373169657520209951),(1323,3247018815222519644185),(1324,87421443268750),(1325,8781695141208057913558),(1326,544992735422586936),(1327,544999332492353561),(1328,157232243359761),(1329,183631797157902),(1330,11806425149669825175577),(1331,101167352135815),(1332,116560246309013),(1333,3579060207452397428761),(1334,8523395679382683443335),(1335,136355616858326),(1336,29058670648),(1337,123616834470152191827386402),(1338,999917878962077719),(1339,1288077325875011598),(1340,136903761952921),(1341,8781442908838840983698),(1342,16712081601),(1343,23018872888),(1344,999886538719502471),(1345,999920077112828063),(1346,85222285721734),(1347,1121502421899804825),(1348,133605428494551),(1349,16174096465),(1350,968358042658816138),(1351,999887088877944855),(1352,16711876821),(1353,224305472954378),(1354,122060556288027),(1355,16175136849),(1356,1949911),(1357,999917328870269063),(1358,1117025764334338260),(1359,136904701575321),(1360,1117025764334338265),(1361,8892402627248079315142),(1362,1085498367919333575),(1363,1085498367919333552),(1364,968386083359547545),(1365,1892567),(1366,134156727894231),(1367,1094496770006950035),(1368,133606502359242),(1369,62476170255734852596722090179832643650),(1370,183624683593798),(1371,120960373448843),(1372,1012735900393173226457181380626),(1373,102814740201606),(1374,103375628089503363965288518),(1375,56831271426894235268499945912483201058),(1376,1504242962169978911),(1377,1071983718196101225),(1378,931039717331005828323848421448),(1379,1067477921022230682),(1380,30226576963107594317611036),(1381,16175087821),(1382,133603213631627),(1383,1504383700329660486),(1385,61146942257473754413815136910865662018),(1386,826968127563246703680042491922),(1387,1089973376754573489),(1388,436899747295928376),(1389,23689961528),(1390,1094492920508293259),(1391,8966117537701804040345),(1392,8966117537701804040339),(1393,534854176828931903333271257224),(1394,1094477525197996179),(1395,106113610752145),(1396,1892574),(1397,122060556165259),(1398,1585333595798167632),(1399,999920077850755219),(1400,1117025764669882573),(1401,13577348635934461657136),(1402,8191178615430451511443),(1403,1121530463473434833),(1404,3800421136334294564881),(1405,136904701575361),(1406,75264524673631866286899405),(1407,1860019085119840278),(1408,1612413468148555814),(1409,7969822199491480199318),(1410,931005870027791519697861410912),(1411,8191327264457341853834),(1412,8191322730068435910791),(1413,9150404751430072582169),(1414,237501021913168),(1415,102816284008602),(1416,1094505566838538410),(1417,8781519470032237764750),(1418,102816283836555),(1419,544988887400325145),(1420,1445681871819456526),(1421,123615100291544634567647238),(1422,117269494144196338226946082),(1423,8781672607813335302286),(1424,122105197422654854925770786),(1425,66498668621096019569139729),(1426,133605831155925),(1427,1071953480082661511),(1428,133606166700245),(1429,116009148244110),(1430,977393281540161590),(1431,122060556288147),(1432,8892402596457726746766),(1433,436897547735875598),(1434,1094498966815457414),(1435,869295894964723857),(1436,127005405601962),(1438,1616854395612930118),(1439,122059885183130),(1441,1950150451093954574),(1442,999918428382363802),(1443,114912589840528),(1444,133605092442262),(1445,6899906535768877908119),(1446,98416425255046),(1447,8966135548799832473746),(1448,8486502191235264069775),(1449,8486502191235264069766),(1450,133605831139506),(1451,8966135551548611543186),(1452,12322888965331752443921),(1453,1040432681274695830),(1454,14831845404),(1455,8781668103664690380938),(1456,968376734960574611),(1458,999887088877944971),(1459,1040449725651321031),(1460,1089973376687194258),(1461,6862837375892594237487),(1462,93698650796001910482845718),(1463,6288294749438710112992674367979542),(1464,1346631267655188514),(1466,1445686270402904102),(1467,1071983720074961031),(1468,16175136944),(1469,13557293213),(1470,100615985488010),(1471,599230082293228958457462407307),(1472,8191178614880360054922),(1473,2028404386283927224983282201542662),(1474,828762947891486858),(1475,1035880694544719911),(1476,1094496768933560474),(1477,1360178899908419626),(1478,999886538786652175),(1479,136905506963638),(1480,130857051988138),(1481,508945242880426001),(1482,86871082655759),(1483,1504258906229702670),(1484,1657386792259026961),(1485,1035927976296177703),(1486,508960090112999438),(1487,12617969311018801094687),(1488,8855274911783164182555),(1489,19647110851798349423779854),(1490,136905574121649),(1491,3209985700644520189966),(1492,1504264404458881038),(1493,100954161410866409458188302),(1494,864777994169081871),(1496,8191142586633432514695),(1497,8191142586633432539271),(1498,824256600088977543),(1499,788217355763310730),(1500,1085464278964977830),(1501,96217938935951),(1502,102815008776326),(1503,8781690634858845749382),(1504,1094505566838505638),(1505,1035945574924869696),(1506,1094505566905884838),(1507,130854300278954),(1508,1071983720075149383),(1509,1860043827621675046),(1510,184174707933264),(1511,127558852591782),(1512,15503966383),(1513,36574175471427282584936465),(1514,227054520451086),(1515,8818512056613516525702),(1516,968374537145409671),(1517,73450730043779953600913542),(1518,8191142586083341156487),(1519,8191322738864864575623),(1520,9187478466036227449016),(1521,193520556769297),(1522,950362337122140307),(1523,968383331963191431),(1524,549699483293319691374515273862),(1525,1094492917286953099),(1526,1071980969685639343),(1527,130854434578607),(1528,136902151110816),(1529,36574175493945280184918033),(1530,549710667370013839713662861458),(1531,96217066512527),(1532,96218677125255),(1533,2398328961401300058150),(1536,136905573728423),(1537,122060555919499),(1538,1188999232510689289),(1539,3247018815225808371782),(1540,1121528814205984944),(1541,132506990485680),(1542,1585399575555612760),(1544,133051510644766),(1545,133606166700233),(1547,8597218688323234226386),(1548,13624295558),(1549,1089954680358510679),(1550,1508732266602610702),(1552,1089973376754573478),(1553,1818799),(1554,9150449805020680085568),(1555,127004197142558),(1556,130857521504398),(1557,837756402579759239),(1558,1288077324264349710),(1559,3800466176732373319702),(1560,1080963972637270070),(1561,130857723052075),(1562,121508249124892),(1563,4169401058203879596058),(1564,119311374590104),(1565,12953264273),(1566,122056126210131),(1567,8892402627796090093712),(1568,702640713217220636),(1569,1612345848116207654),(1570,1949855),(1571,1585353936159244318),(1572,101167351849095),(1573,136905507012792),(1574,136905506619559),(1575,12322934004627232448526),(1576,8191178615430451511449),(1577,79172421288017),(1579,1071986468854382766),(1580,73751264109942375350853662),(1581,9150675058121249792105),(1582,9039904513996642492566),(1583,6715326496793754263686),(1584,130302598029450),(1585,968375087236792473),(1586,8892402627797902033067),(1587,1089950282312196177),(1588,1094496769738989703),(1589,123615100178952994481725446),(1590,999920077112828061),(1591,1932092074401251350),(1592,1085463728873414798),(1594,1094477526137757831),(1595,136903225057464),(1596,8781474434036232470663),(1597,124258371362986),(1598,5829819707764255350814),(1599,968375087236792467),(1600,1040432681274720431),(1601,127005942538390),(1602,8781690634858845888646),(1603,968375087236694151),(1604,8781492448984833540251),(1605,11437499272096421175318),(1606,19260776496),(1607,100617059246230),(1609,16175087786),(1610,133056342835259),(1611,133056343523430),(1612,133053390700598),(1613,963870386016215063),(1614,7896044219949998620695),(1615,2951812344557387202574),(1616,9150620988537844391975),(1617,12322888959833321889823),(1618,133605092892873),(1619,11437373169657520111647),(1621,2398328957552807985190),(1622,931039112868091513011654033446),(1623,175929444278319),(1624,175926222970905),(1625,101167351906439),(1626,11437247068317056942099),(1628,216198623187427350),(1629,15975272211790069809183),(1630,122601989398551),(1631,8855301942176215605295),(1632,936836693155233932),(1633,1099011913835569335),(1634,34154552728568326877552662),(1635,132505111371921),(1636,175929981149209),(1637,500954132593887322140755447676751621718082),(1638,1040432681274515591),(1640,837770698042949747),(1642,8191142586633432547473),(1643,8781690634856228503694),(1645,1071953480082636939),(1646,1121530463808970936),(1647,7895909072372517560347),(1648,132507124736170),(1649,1657386792259166225),(1650,1396207697397170198),(1651,16175055023),(1652,106114617417881),(1655,16175128752),(1657,963832448436281361),(1658,1693488165703065656),(1660,292764214429433881),(1661,136905104236697),(1663,227051231723534),(1664,133055268962363),(1665,136905372786864),(1666,133055269781590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568235,get4 s2568235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec512c4fd0b41 0x2b460f286b49477 0x272a59dc273164d 0x2d0619f844f078e) (w 0x2d8e0f280590495 0x12b45b9c83d14ed 0x33925d7c3cd0116 0x99c4a14bfd8b8a)) (q (w 0x2ff65fe85f49287 0x29da57dc44b15f5 0x31045764bff8106 0xf2c3864c0f8e92) (w 0x12dc5e44c15879a 0x307e21783bc9793 0x13341c082210cf1 0x7a41a18ca30496))) (q (q (w 0x315627a84da8cf3 0x2562314c6290571 0x11ca639c2d7021a 0x167c2ce841d06f2) (w 0x3246140854e883b 0x26c3a74ca989f2 0x24bc585871a996f 0x24bc4b8871e9617)) (q (w 0x326c086871492e3 0x26c0d64ccf8856 0x177266cc10b19a7 0x287412d45dd84e6) (w 0x3b40ae4ceb83ea 0x239c2c082a114d2 0x33b602282fb130a 0x114678c2fb02b9)))) (q (q (q (w 0x2f2e5e5868a99ef 0x1fca67ec2670d0d 0x9a43ee4d078a46 0x342e18881d49a13) (w 0x149c686ca7919d9 0x12646864d0f8392 0xe1c2454d0d9462 0x11bc53c88d91a23)) (q (w 0xa840c180f519da 0x342c0e48d0f1a1a 0x191448a8a1099db 0x27aa686c269063e) (w 0x202c31f831d05a2 0x34343cd809b14ee 0x147429185270b52 0x11dc5184d0f800a))) (q (q (w 0xa042a544778af6 0x12ba689c5b109f2 0xf2c0d683bd085e 0x202c47c889b0136) (w 0x9a418f863f0c8e 0x7942af82bc885f 0x13d4225821f173e 0x1fac1688045153e)) (q (w 0x19b431f8679063a 0x171445f89750c32 0x17d42fb880b04be 0x1fc408c8a771122) (w 0x344c04d85b10f36 0x33b46878477085e 0x1eea676c0051a16 0x149c33c8a79153e))))) (q (q (q (q (w 0x18642fa89750b62 0x1e3c53b85f70cda 0x112c54f4d0f975a 0x19e41e587bb095e) (w 0x1a2c6878d130f7a 0x202c4ba86190cda 0x1e3c53b85f50bee 0x146858ced175a)) (q (w 0x2a7c3ed4ced8b62 0x25d4293867914f2 0x17dc33686190bea 0x16c404d879514ee) (w 0xc7c6898d089a1f 0x29dc405863f1a1e 0x33b43db87950136 0x22aa676c0051a16))) (q (q (w 0x1d7c684c2690796 0x12bc26f83c89a1f 0x245444d8d158a86 0xf2c18f86450c8e) (w 0x16543af82fb04d2 0x1467687590ea6 0x99c046892c99db 0x34661e080549a2f)) (q (w 0x344a676c4a519d9 0xb6437e45298a52 0x17a43b14d1b8e22 0x1b942fb4d1d8f3e) (w 0x1fcc68e82690796 0x347e684879a8dcb 0x202c68485e90ebd 0x114416c831d0c7e)))) (q (q (q (w 0x347e2288d1f0bd3 0x1b9628e84a50dca 0x12bc26f83c11921 0x191c411889b0b26) (w 0x16c416c831d0c86 0x148c3724c9188a2 0x9a444846e5800a 0x1d8c3f9809b0232)) (q (w 0x347e2528d1f0f3e 0xf042788b970fdd 0x224412f854d0a96 0x26c08c85f70cda) (w 0x16c43cf87631a3a 0x23e45cb4d1d894a 0x13c425787990d16 0x34862a6854b0782))) (q (q (w 0x32443a7809b0502 0x1b9468f8d1d08a2 0x348e25280050b62 0x2b142aa84e71565) (w 0xf2c1e185fd0d5e 0x12bc25584050686 0x22fc3458b9f086a 0x11442fa880b1046)) (q (w 0x1e3c08c8a77110e 0x1ecc3a98bad0f82 0x12940028d230f72 0x348e40588808bfb) (w 0x1e542fc809b14ee 0x7542fe87590f6e 0x1467684a50622 0x33b61348a108bfb)))))) (q (q (q (q (q (w 0x53c692c2110599 0x16a42cf859d1a4f 0xe3428b4d2985e6 0x150c2a984ae9a57) (w 0x191432389151136 0x154e13483cb063e 0x6141848a670019 0x34be2d88d2a9a5b)) (q (w 0x219c1838a05001a 0x244c3af809b1a5a 0x154c6898d3185e6 0x344e00282f31a52) (w 0x32ce17981291965 0x112c26f863d0f79 0x16a42cf859d0a52 0x34ba694c2f30a3a))) (q (q (w 0x340c28867060e 0x1d4c5d68d291966 0x1417989131a26 0x1f7413482269967) (w 0x1d643db809b0a52 0xbcc18881d51966 0x32ce25280050bfa 0x30ba689c09b10cd)) (q (w 0x7f4064875d0782 0x1144032806b0416 0x5346898763001a 0x31d4165830d0206) (w 0x19648982970d72 0x16c464184b913b9 0x12e460c851a985f 0x16c41668a0503fa)))) (q (q (q (w 0x1fb2694c3071226 0x10d421983430aaa 0x1fca699c4510b1a 0x34ce25c8d331292) (w 0x1fcc22881f10b19 0x137c69984f10fe2 0x9a441188bf043e 0x6b444885f504be)) (q (w 0x148c6874d338136 0x1d8c00684511a5e 0x53409482c51a66 0x12941838d290206) (w 0x3269ac9130b62 0x34d4533830d0462 0x12940028d2d00ca 0xd4c26d4d359226))) (q (q (w 0x18f40fe833709be 0x122c3de84b907fe 0x14742d685230a36 0xc1c0068d2f071a) (w 0x34b46898065140a 0x34d43a987c108a2 0xc440ea80050856 0x244c25285b11966)) (q (w 0x148c69740658bfa 0x40c44882690fba 0x30be14b8307185e 0x34b45028d13001a) (w 0x1943ac87b70136 0x12942fe80051226 0x2eb2032c5fd05de 0x109c53445fd84d2))))) (q (q (q (q (w 0xf8444e8864884f 0x246411d82489967 0x99c32488d10bf6 0x46e1ae811a8477) (w 0x342a697c6551641 0x8ec5864d0b894a 0x128c3e74b0d879a 0x137c26d87d29a6b)) (q (w 0x150c0f281e9067a 0x23e448a8249077a 0xc7c31f86451066 0x14a43ea83cb04d2) (w 0x1ed43c987570136 0x70c2518d378b62 0xf0c0cf4d399a6a 0x12b42558c6b033f))) (q (q (w 0x202c44d81ab13f2 0x195a69dc63f0c8e 0x12aa69ec4930922 0x31ac69e84ad033e) (w 0x6b40d589f9022a 0x18fc323880b1136 0x1d5c39e809b063a 0x1ed43c987d911ae)) (q (w 0x1f0c3e8876d0f9e 0x34e4251819f800a 0x1468581c90386 0x123c2564d3980ca) (w 0x350625281d49a7f 0x350e29485530fa9 0x19400287cf0f6a 0x128c6858d3905e6)))) (q (q (q (w 0x1a5c5a182cc9a8b 0x20cc00d82489687 0xc7c448863f1a76 0xe3403a4d3b8136) (w 0xc1c02a80c30182 0x244c006818510ce 0x9a43ea82ef140a 0x1f0c69d807584be)) (q (w 0x72439e876d0fa2 0x140e187570136 0x6c2e08d3c8187 0x9244fc80d902ce) (w 0x202c419889b0356 0xc7c448863f0c8e 0x30c03a88678136 0x70c39e87570136))) (q (q (w 0x1ed43ec8d0b0392 0x1f0c3e8876d0f9e 0x351403280051a72 0x4644a140658946) (w 0x29dc1338c8c80eb 0x68c5ca878d0dfe 0x19e42ef870a8187 0x186433689430e1e)) (q (w 0x17d42fb85a312ea 0x2e542d8811914ee 0x34343cd4d0b8346 0x15ec51886c30a3a) (w 0x127468585a30f3a 0x34e468587949a73 0x68c0ea8d0b8186 0x12943a84d39803e))))))) (q (q (q (q (q (q (w 0x1474686875e9a8b 0x168c3b08a310b2a 0x351425281d5093a 0x351e03280051a72) (w 0x351c6a4c4a50eb1 0x34e603280051a72 0x30760f48c1d172d 0x12ac256844d1415)) (q (w 0x98416985c31a7a 0x18fc3458891063a 0x46453b8b411016 0x1e8c3d487370136) (w 0x282e3c687510ed2 0x17d44ba85b10cf1 0x29dc2fb866d0c32 0xf5c53c4d478136))) (q (q (w 0x1fb41ebc05511ce 0x340c3f84d4b8fd6 0x351c6a5cd4b0bbe 0xc7412f826905a2) (w 0x168c405863f1122 0x351e08c809b14ee 0x9a46a6c5950ebd 0x1d7425989569a9f)) (q (w 0x1d8440385df171e 0x353c18f85a30c7e 0xf045cb4d479a8e 0x168c6a580551aa3) (w 0x97c13482d10f36 0x19b431f831f063a 0x5a40d585f71016 0x351c3a787350136)))) (q (q (q (w 0x70c0e480051416 0x1e546a387a69417 0x34e40e180051416 0x1c42505c065003e) (w 0x202c31f89430c2a 0x68c5ca811914ee 0x274c1818d169a73 0x34e43ca86fd11b6)) (q (w 0x1aca061c01f0186 0x1bdc3ac84510d6e 0x1ade25286b38ec6 0x1adc6a3c4a50e9d) (w 0x19400f80050186 0xb6456c40c39416 0x37c2de46b788a2 0x208c45f8591173e))) (q (q (w 0x24445d385f504c2 0x26c22882d914ee 0x1fd206fc1190f62 0x16f63f98d0710ee) (w 0x97c134831d05b2 0x168c40588910c7e 0x16c406f809b14ee 0x2bfc4404d4b8232)) (q (w 0x17e43d3809b174e 0x34f26a5c1191a96 0x12ac16f82610b86 0x18fc345831d063e) (w 0x5a444381ab1016 0x1e7c46d87350136 0x1d9c3c887950f1a 0x352e00f8d4b0f2e))))) (q (q (q (q (w 0x17a444d84610955 0xc7445a86470ae6 0x1d643a7845105b2 0x7240e18d4b0ec6) (w 0x7c0028a0b0186 0x19e43dd40c380ca 0x186433684618bbe 0x17d42fb87bf12ea)) (q (w 0x1e3c2d88a770b46 0x354e25287529417 0x1d4a505c08d1416 0x1a5c2fd84a514ee) (w 0x11441e6808d095e 0x1e3c0028a0b0f82 0x1edc00f87010f42 0x1efa505c0650186))) (q (q (w 0x16c45d685a308c2 0x19b430c85f512ea 0x1e3c0b48a150bee 0x50c3de44618ea6) (w 0x1ac41a183cb158a 0xd6c24784910caa 0x27d44f784ab072e 0x1ee423087c108a2)) (q (w 0x17d441181190f66 0x5a450a880b0d16 0x70c3a9878f0e72 0x1edc3d08a0b0392) (w 0x19400f80050186 0x53c5a184ae8187 0x84461044618896 0x16842cf857b1417)))) (q (q (q (w 0x99c17984611687 0x1bfc061808d079a 0x2d0a230c065000a 0x34f26aac2f30896) (w 0x1b8c25784ab078e 0xc7a6abc5c91136 0x7946214d598c8e 0x137c2768c210f56)) (q (w 0x356e17985a111ce 0x137c2b58b010f55 0x15ec625878319ba 0x252427684b88f07) (w 0x92c110878316f2 0x53c23782cd03ca 0x97c13487ad1ab6 0x355c30d86a91ab2))) (q (q (w 0x1da417985b11aaa 0x72439b87a90f46 0x140e187510136 0x30c032801f08c2) (w 0xbcc27c85a088c3 0x68c5ca82268f07 0x11bc27c8c3e9603 0x2c0412f896d0f06)) (q (w 0x1e0e00282f30b62 0x26c1134b018186 0x28da6aac2f319bb 0x356e473852308de) (w 0x1fc44738d271895 0x2bf44f54d2785e6 0x12bc25583c1091e 0x16c4473857b0896)))))) (q (q (q (q (q (w 0x2e5c3f649eb85e6 0x148c02a8c090782 0x202c336868b13d6 0x356c3a349eb8bee) (w 0x349c4f581ab02d2 0x97c134809b0b46 0x1458081c91aaa 0x30c1798065003e)) (q (w 0x137c34949eb88c2 0x2c064738c4b0896 0x15ec58086c30ebd 0x1bdc6a78761093a) (w 0xbcc2d184a503aa 0x14061846113d6 0x2c062a98d4c88c3 0x144f584610386))) (q (q (w 0x89a230c0c305e6 0x1f7a4f5c70704ce 0x9a43ee85a307ae 0x26c4f5822704be) (w 0x1e9c06182f3000a 0x11846a4806508c2 0xf5e0fe8c20844f 0x24b431f830319fd)) (q (w 0x17ec3734461863e 0x12bc67e86968dcf 0x1a5a4f5c6ff079a 0x170c69e84ab0dce) (w 0x98418e82df1642 0x1cdc6ab8647063e 0x26c44389eb0392 0x1da43d187a908a2)))) (q (q (q (w 0x1182373c01f0f62 0x29024f5c1a3172a 0x1542b984df0782 0x114424e86c316f2) (w 0x97c133896d0e22 0x68c00f81d513d6 0x19400282270dce 0x118604d846093d7)) (q (w 0x247243bc52310ed 0x341c28b8aa71426 0xc142d182210fea 0x18fc18e82e7054a) (w 0x6ac2f9880b0c72 0x16c43a487f302d2 0x302602a874485cf 0x19cc32a83291579))) (q (q (w 0x1632339cb1d1642 0xc1255ec4c1097a 0x19cc0ed81dd02d2 0x221c6048491157a) (w 0x12bc16f83c1072e 0x18fc345831d0956 0x202c31c8823117e 0x9a412f85f30bea)) (q (w 0xb7c56d41dd88a2 0x173c1e08b1d095e 0x1cec3a087311812 0x6b40d5811702d2) (w 0xb9c22885a303ba 0x97c13482610136 0x1b9c4f581c908c2 0x19400f8005028a))))) (q (q (q (q (w 0x77611380c3055e 0x1c1c2d188770fbd 0x97c13482670fba 0x16c40ee87a708c2) (w 0x22aa0eec065000a 0x1d8c37b8451079a 0x89c0ee8d41037e 0x2aca173c065003e)) (q (w 0x27e4257875f1516 0x1244411889b1a12 0x168c32186470926 0x1d6c228831f132e) (w 0x70c39787630eaa 0x7746a282e70392 0x194002801f044e 0xb9e25286f6844f))) (q (q (w 0x1d822e7ca130675 0x70c3af85a310fe 0x97c134826705ce 0x1940028d45044e) (w 0x7760ee8d4903ba 0x1efc113c82d11cd 0x1e8406182f30b46 0x1eea061c06503ba)) (q (w 0x2d641de81e51792 0x1efc46888f90496 0xc0c2d186970d16 0x16c41e689d3095e) (w 0x223c3de42e788a2 0xf041e58ab30ce7 0x12ac25784930922 0x17d440588230d16)))) (q (q (q (w 0x1ce40b481ab0b46 0x221c17387010392 0x30c3e08451175a 0x1ee400f80050346) (w 0x7743d087b70f66 0x1960ee8d5300ca 0x30e2d8852304c5 0xc840f282d10599)) (q (w 0x186431f81dd8492 0x192131c5f71016 0x13b42d040658946 0x1b9e45b8ca685cf) (w 0x28dc1d783ab1981 0xeae473846f14f2 0x46e1de811b095d 0x1d63cf80750e21))) (q (q (w 0x87c27a84f90fd5 0x92a1d7c1e503d2 0x97c13483af16da 0x171430c863f063e) (w 0x29dc2fa85f71016 0x1640b747318232 0x44431f880b0356 0x24b4448831f022e)) (q (w 0x97c061896c8e77 0x18fc185831f0e83 0x26c0b181ab1016 0xdec61f482d800a) (w 0x1bf427c87310b42 0x16c412f826712da 0x23c460f8d5690ff 0x23e43cb87910e6a)))))))) (q (q (q (q (q (q (q (w 0x18fc32381db0232 0x21fc18f892d1122 0xbec002809b105a 0x124c248811a905b) (w 0x8ec58686710d2e 0x1c143c9873d079a 0x51441687c30fa2 0x161418880050136)) (q (w 0x1d1429186fa8237 0x34f402881908477 0x78c2e1828f0b7e 0x3c29487e50fe2) (w 0x1f245a082bd03b6 0xb4c1d7824b0a52 0x34294879b0232 0x9a4130888b0476))) (q (q (w 0xc2c18f831d04be 0x186431f80450612 0x17dc40585ed0b8a 0x60c0d585f30bea) (w 0x58c23f81850902 0x46c18880050136 0x23341408b7880a3 0x114398842f0f36)) (q (w 0x46c002809b00a2 0x68c08d8d3705f6 0x185403a4051800a 0x347203ac80b0c7e) (w 0x143728d1f1922 0x26c03a8a768237 0x219c31b4075800a 0x1bf446d879f04ce)))) (q (q (q (w 0x1e5c3b387910e6a 0x348203ac00500ea 0x1b9418f8d1f04be 0x1cd446d8d570c8e) (w 0x46c3cb87670f22 0x1404d85b100ea 0x1440cf80510622 0x32028c3110346)) (q (w 0x1e0c0284075830a 0x16a467d859e8237 0x154c2948d31033f 0x68c00282f30236) (w 0x60c696411b80a2 0x6ac405863f0de2 0x8ee002809b02c6 0x344c183874119b9))) (q (q (w 0x11469943af800a 0xc1c6948103058a 0x16c46898297075e 0x355c32343af800a) (w 0x8ec17783ae885f 0x6aa08dc0510236 0x172425680b90316 0x33f46ac86970bae)) (q (w 0x8ee04d8267079a 0xbcc11d8d430e09 0x2814006423b8e7a 0x11fe0c28183075f) (w 0x5822a9c8671a75 0x148c2d78aa1084e 0x15402283d911b2 0x97c23f8d13052e))))) (q (q (q (q (w 0x99c38282690faa 0x1cf411d87d90aa6 0xbbc3e187d10eda 0x19418880510236) (w 0x13f419d4051800a 0x46e2d0859f0b02 0x16c428b423b94f2 0x11fe17d823a884f)) (q (w 0x120411984270a4e 0x85c067442782ea 0x239c23b854502a6 0xffc68841539896) (w 0xce403e842502a6 0x54e24e829d0476 0x11403e8a7902c1 0x12740a980fd0342))) (q (q (w 0x194685842705f6 0x1f6028801f000a 0xa8a0a9c2f30475 0x52c16582cd189a) (w 0x2814006807b0342 0x1ee25082f31686 0x47c166820f02ad 0x3203dc07b01fa)) (q (w 0x83c166414b82e6 0x229c179807a8343 0x19403e8153140a 0x1ee028831500a2) (w 0x256203ec0df0f19 0x26c44840df8632 0x16c42de41538232 0xb6406f831c8477)))) (q (q (q (w 0x97c13485a30476 0x37e69c811902a6 0xb7c08b81111705 0x15cc45a8891125a) (w 0x1e5c684879b0d86 0x1e7c46d87910ece 0x21dc3ce41538136 0x99c3cd86fd0b46)) (q (w 0x37c0a9825f04d2 0x142d8807d093a 0x99c37e40df803e 0x352c03e84611a72) (w 0x1f600f800501be 0x114439d842f063d 0x1da43d187a90136 0xb345b185be81bf))) (q (q (w 0x6b408181170222 0x54e46885fb0356 0x195426f840f0b19 0x12bc1e083c30a9e) (w 0x54c34b86e10956 0x16c416882df1642 0x97c04d888708a2 0x164c4e684ae8633)) (q (w 0x190c32388231136 0x9a43d68319063a 0x1ec422880df04be 0x16c43b487a30f52) (w 0xc66230800481bf 0x9a412f85a30475 0xc6400282670e22 0x2b2211dc00501be)))))) (q (q (q (q (q (w 0x2b12212c3c3081e 0x101420784310686 0x12ac1e18d3d092a 0x1a0434b86e1095e) (w 0x170c33381530d5e 0xb4416f8b210ba6 0x221c130826908a2 0x109425541538136)) (q (w 0x226c6ab8425895e 0x54c18e88b50c8e 0x54e04d888708a2 0x1be43b888770ee5) (w 0x346423244278b62 0x10be194832b0f92 0x12f43f28d191481 0x109c21781530982))) (q (q (w 0x97c13482670b46 0x37c11d84510632 0x14400f807b00fa 0xbbc4004051800a) (w 0xbcc692888880f7 0xcac36a407d825a 0x16c448240df8652 0x24b418181aa82a7)) (q (w 0x128c028423b84c6 0x1f6c2be85f880a3 0x18fc3ee8679063a 0x9a44ba86190cda) (w 0x17dc405870704be 0x29dc4a188910bea 0x26c2d887950232 0xc7429485f884c7)))) (q (q (q (w 0x1c1c134863f0fba 0x29dc4a188911016 0xc6604d87950232 0x346968c2f1a25) (w 0xc641778a051226 0x1443e780050136 0x109e31682bc8633 0x98e2d182630fbd)) (q (w 0x54c2918aa70b9d 0x11de0818890885f 0x10bc383423b8476 0x97c13482670fba) (w 0x26c11d44a18b62 0x8ee2d187df0942 0x12862d884b71909 0xc643d3823b04c5))) (q (q (w 0x128c02880050f9e 0x8ee1f0879a80a3 0x1fba131c5b10c0d 0x231455f431996b2) (w 0x7a462144c191f2 0xb6422885928a53 0x15f61a184cc8aa7 0x1bdc5ca83cd1839)) (q (w 0xc7c44e83e08b7b 0x175e34f87488b9f 0x245444d82fb1a29 0x17a432286470ec6) (w 0x1d3c3af83cb063e 0x16522f4c4a50eae 0x324435945ed894a 0x12943ab874f0ec6))))) (q (q (q (q (w 0x142f485ed0c0f 0x114456c45e980a2 0x9a4252875e8bdb 0x18de2528d4e8c5b) (w 0x33c066806118c1 0x18dc30346678a9a 0x14400285e90c5a 0xbbc58045e98946)) (q (w 0xa0402286668c0f 0xf341e586f70ebe 0x191c44d84af0782 0x1d72316c5b1063e) (w 0x236449d834319de 0x199c1e083d91a5a 0x99c3af86f7008a 0x1144316825f04d2))) (q (q (w 0xbbc48986070ec6 0x129418885b10eae 0x17a40328051000a 0x17a625180511a8a) (w 0x1dc43f287c91099 0x130420284308c0f 0x11b42a186bd118a 0xd0c22883cb09c2)) (q (w 0xb4404183aa88db 0x1924468831b0492 0x7a42de89570d56 0x9c5c7875d0966) (w 0x7c3a785a30ec2 0x146a785e905fa 0x1d821d5c06500a2 0xeac17985a3044e)))) (q (q (q (w 0x2fea1d5c0510bd2 0x2de412f8cab05fe 0x211426f84e10ebe 0x9c3ae81e90686) (w 0x1d3c16c85a30ec2 0x3062316c76308a2 0x229c165848b023e 0xbbc50285650ac6)) (q (w 0x16c424e8c570d86 0x1d7c18a8523004e 0x1d543a582fd08da 0x15963b080270eba) (w 0x99c3af842f0ded 0x1d842b2825f04d2 0xeac3b1862d0b46 0x7c02880050b62))) (q (q (w 0x315a1d5c5e905fa 0xe42b6442f8b62 0x12941d540398ad6 0xf0406543ab8946) (w 0xeac0288d488197 0xeae27c8c4a80a3 0x22120d0c1a102bd 0x1596276852315ee)) (q (w 0x19e22f4cc6f0c61 0x18b63a985b1175a 0x25241c08ba90f79 0x18b231bc5b10a36) (w 0x19f4468866d109e 0x276423f462d8d02 0xb4465d447f8b62 0x12e44ab88e70d56))))))) (q (q (q (q (q (q (w 0x11443e0847f0966 0x2f0c31684350896 0x10ac3dd81e90f6e 0x11fe3c787530232) (w 0x11fc316c4a30f69 0x11fe028877b094a 0xefc19e85b11459 0x1a7e1f1848a8cf3)) (q (w 0x112c26d833d1211 0x221454f820b0782 0x1abe2d884ed16f2 0x2a7c22589cf14ed) (w 0x46435787bd0796 0x1e3c3db84a30f6a 0x12945d6847f0ea6 0x1ef2357c0510ef6))) (q (q (w 0x19cc2c646b38a46 0x12bc2aa83c10796 0x208c45f868b0866 0x114453b85f51016) (w 0x1f0425187b50232 0x12dc291842e8ce7 0x1dec5d68a768dcb 0x273c3a984a30f6a)) (q (w 0xbf437287bd0796 0x1efc25187b508a2 0x1d4c3bd8bad0ce6 0x1b963db87c10f1e) (w 0x10d433c83b3095d 0x202c45f866d0d16 0x1ce437185f50bee 0x1b943d086030622)))) (q (q (q (w 0x128c3da811908a2 0x1dac33987bf096e 0x1d4c3c787b70f66 0x1abc3e0877b175a) (w 0x11fe23f8051094a 0x1932339c4a51759 0x1acc28943e587ca 0x3411889dc8cf3)) (q (w 0x1e841778a051226 0x12e43df85b10b46 0x89a357c05108fe 0x19e2359c47f05e6) (w 0x65c00683cb071a 0x16c40818129023e 0x92c11086368cf3 0x57a31bc6190cda))) (q (q (w 0x137c346888506ee 0x20ec2c6833b0f7a 0xf8c2b585730afe 0x18dc36e867d0862) (w 0x276433c82cd03ca 0x1eec1a1842b0b62 0x1b2c3de415f88a2 0x19f41e083cb109e)) (q (w 0xd0c2158435032e 0x1543de43778f76 0x2e5c12f83c10796 0x1aa4468866f0492) (w 0xb340f284cd0d56 0x57c25983770206 0xbbc22887bb0686 0x19cc3e087b700ca))))) (q (q (q (q (w 0x1dec23f86af0d66 0x196028862d00a2 0xd4c0fe85b118a9 0xbcc66684f300fa) (w 0x28ba03ec47f00ca 0x16b42fa8ab7117e 0x8c408186fb035a 0x244c0068c83071a)) (q (w 0x11fc66685a30f42 0x1ed422887bf00ca 0x1d4c3db807d0f82 0x1443bd84a5175a) (w 0x1f62d187a080a3 0x128c23f82ef00a1 0x16c46668c8480a3 0x19402884b708fe))) (q (q (w 0x27ea028c47f05de 0x19423f8051025a 0x1965cb875c80a3 0x1bfa0afc1690355) (w 0x38a1bbc7ab16b2 0x136c1a98995066e 0x24a410a82170416 0x71425385b1064e)) (q (w 0x85617a88a081c7 0xc9c10b820b09ad 0x1d5a23fc5b105ea 0x23e40d584f380ca) (w 0x163634b868b0bf6 0x6ac31bcc7d0ebd 0x19ce46885fb0492 0x19e60968ae318c5)))) (q (q (q (w 0x209a357c3810915 0x26c3a846b3839e 0xc9c10582cc8d97 0x1b7617581c5024a) (w 0x1d62372cb6b0f59 0x72c0e2873f016e 0x85610a8050816f 0x1d0a071c31301c5)) (q (w 0x142398c735183a 0x12dc3a3473b95ce 0x5439885a308fe 0xc9c12f84a3172a) (w 0x1cc60138c1088ff 0x1d3c2dec5bd0eba 0x2f3c17c8ca08e83 0x12bc19e844b08a2))) (q (q (w 0x19b43458249077a 0xbe62fb880b0c32 0x5417c815f0e81 0x97c23f84a3172a) (w 0x85c2528313182a 0x29da23fc3270416 0x1d44251801505f2 0x305412f847f0f1a)) (q (w 0x82c10b84a5172a 0x1410a873b064e 0x30743ed42f980a2 0x97c25380e3002a) (w 0x2b9c383808d0f2a 0x2e1c12440e3864e 0x17dc19e8619179e 0x1d640b481ab1206)))))) (q (q (q (q (q (w 0x314c383808d01c6 0x1cfc57382170416 0xbe43ca87a70fba 0x854193825f0626) (w 0x122a071c051000a 0x1b0c578806f0ac6 0x144446c83dd0466 0x16c40618055154e)) (q (w 0x30e291842f14fa 0x38c0e78215864a 0x18dc2de42f980a2 0x274a23fc74f0ea2) (w 0x10bc0b484b915f6 0x89c0cf87470e1e 0x1cd45b98c0e833f 0x1fcc1358b98844f))) (q (q (w 0x102422889ad0e22 0xef425684af0726 0x2454336868b0776 0x5a40d585f71016) (w 0x142d1819f044e 0x17441b4419f982a 0x19b434582279a7a 0x17dc4058b410baa)) (q (w 0x29dc08c826b175e 0x1ea437f87370f5a 0x5140cf878d0f46 0x72c00a847f000a) (w 0xbe400281c5172a 0x128c02880e3039e 0x2f3c26f853e833f 0xcf428b87db0a3a)))) (q (q (q (w 0xe0411081e503d2 0x1bbc12382491206 0x8543ee87f918a6 0x5a42fb89150c32) (w 0x1cfc3838759016e 0x2e540cf87950f4e 0x38c0e581cf038a 0xbd402880050b62)) (q (w 0x2de028830f00a2 0x38e1658a670c21 0x9ac37f81690de9 0x337c3d2419f9742) (w 0x149c50c856e8397 0x146c28b84b90b52 0x6b427942158b62 0x92c30d85c90cde))) (q (q (w 0xdfc60c82150442 0x79410881fd06ae 0x40c08f814f029a 0x128c50282cb0592) (w 0x1d8c2288692842b 0x18dc3af86f70eae 0x12fc4f987e485f3 0xe4c1c286610ca2)) (q (w 0x67c1b4c0df0776 0xda223fcc15172a 0x102423f85431742 0x19b434584ad095e) (w 0x6b42fb880b122a 0xd645a6804d05f2 0x2d0c10f84df09fe 0x40c0a7814d0942))))) (q (q (q (q (w 0x2e5450282cd1842 0x228c032414d982a 0x2e5431b87570492 0x198425e865085f3) (w 0xe4c1ae838508fe 0x2e5406f83bb077a 0x12bc204819f182a 0x92c1dd805d095a)) (q (w 0x17dc33886c90c32 0x67c0d586730b1a 0x37e60a82f9172a 0x6ac0e58b9711bd) (w 0x92430d85c90cde 0x7940fe82f901be 0x2e5460a8215029a 0x1f7a06fc3df0946))) (q (q (w 0xd0c3ed85a30942 0x1cfc62981691206 0x1d643ee87070f9e 0xc9c06180df0f4e) (w 0x128c61d8a0505d6 0x2dc36e80050626 0x11b43b140c380a2 0x1d543af87570eba)) (q (w 0x2d643f540df8e96 0x150438687d5029b 0x91c11085170a3a 0x17dc48a86190cda) (w 0x16c460a80df035a 0x5a457c4215972a 0x1f3c39f87db18a6 0x1e9c3ac87dd0e0e)))) (q (q (q (w 0x12846258c19042a 0x3084081811f0aa2 0x9fc10b820b059a 0x128c18980c304be) (w 0x1b7461d8a0505d6 0xc3c02880b7000a 0x53c166405180a2 0x13d46258c20816f)) (q (w 0xf2c4e740c383fa 0x2f043f5421599b2 0xcf41a187f110da 0x1eb45d089d70b46) (w 0x274217cc5b1042a 0x1c7404d83cb02d2 0xbe21aec7130e52 0x144515835d055e))) (q (q (w 0x72c61b42f9847e 0x14451582f90faa 0x9fc02a42f9847e 0x12e42bf86c286d3) (w 0x148c21788d90676 0x54c1b483d919de 0xda613f832703a2 0xc3c11f805105f2)) (q (w 0x1eb42d187f085f3 0x13ce1a187ea88ff 0x85604d82151022 0x13fe11f805106ba) (w 0x26c1e5858d095d 0x112c27f87d50396 0x29f41878b430186 0xbe625182e905f2))))))))) (q (q (q (q (q (q (q (q (w 0x132a27fcc110ea1 0xd0c27082438486 0x9c3ae806501be 0x168c47c88070ec2) (w 0x1d7c1e584af0d16 0x9e3ab87630ea2 0x117c174830f06d2 0x14417c87150ec6)) (q (w 0x28da032c4a3047e 0x13f44f980df8a3a 0x24543b08c4b09be 0xf2c25786910b46) (w 0x29f45a1875f0896 0xba4187875100ca 0x117c3d8406585f2 0xda6270869285f3))) (q (q (w 0x18b2032c31300c9 0x16f62fd853f99b2 0x16c41e083cb12d5 0xcec2008ac88c6f) (w 0xa0431b815309f6 0xf341e387bd0e02 0x12bc25583c30796 0x18b20a9c7b90f66)) (q (w 0x1a5c0a984fb88a6 0x1d4c38f81890b7a 0x54e11f805100ca 0x199a27dc4fb095d) (w 0x1c041408637043a 0xf041e583cd0f7a 0x202c34584fb0b62 0x1c7c0a981d30a7e)))) (q (q (q (w 0x8fc02880650ea6 0x13843dd4065894a 0xbe617c871c82a7 0x73613e81cd064d) (w 0x206a27dc3030495 0x14fe25584ad0796 0x1f622dec2e91141 0x1aea18cc7110632)) (q (w 0x11ca316cb95182a 0x312c4738b2509fa 0xc5c0328ae88c6f 0x19ce1a188108ccf) (w 0x114c3338a450429 0x85236ec31700ca 0x148c62b421588a6 0x1b6c25c873b8a56))) (q (q (w 0x1e0e04d86728e83 0x12e2400c50d1369 0xcc5a9482787ae 0x14fa416c2cd0892) (w 0x58c24781a9107a 0x1fda426c48d090a 0x6a41aa880b0c46 0x21340b1848f17c2)) (q (w 0x4cc60c8973090a 0x2ba441681030276 0xf34387462387ee 0x21b604d8b9c90cf) (w 0x110c43bc67516d1 0xf2c35d487f8896 0x1f54443c09b0d77 0x1a2c1e68bd4911f))))) (q (q (q (q (w 0x22ae118851a9143 0x291245bc3f71059 0x223a466c31700ca 0x40c18b80650c46) (w 0x2d54285884c91e3 0x40c0a2888f07ee 0x51447882ed0582 0x1942d988cd0dba)) (q (w 0xc4c0e5488f862e 0x26c1e584af0b1a 0xc5c03288b70faa 0x24164d487ac91e3) (w 0x199c46686dd11e1 0xdb423a488f911e 0x223a478c4430892 0x188c515488f85d2))) (q (q (w 0xc5c03288e70c47 0x51444782e90896 0x18c064488f919a 0x3460c848900d2) (w 0xa8c164820f0416 0x12ac257848f0782 0x18b4669880b0d16 0x194081813b0266)) (q (w 0x19d4151493b862e 0x19449d82cb105a 0x3414174893b862e 0x169e50585a69287) (w 0xbe44a4c5a30fe9 0x25ac17685a692d7 0x5144a1844b08be 0x199c44788cd0dba)))) (q (q (q (w 0x255462e85828dbb 0x1b7618786dc911f 0x18f24a1c48f15d5 0x3164225837901be) (w 0x1d7c2bd8c4b11ce 0x30443ae82ed14fa 0x37e36e87510cce 0x58c26482410609)) (q (w 0x123425982870a86 0x15bc2e58807122a 0x1a2c3488c190ad6 0x4cc09d85730d2e) (w 0xf2c4168a41095e 0x117c3a8802707ee 0x194522875f09c2 0x1d8c333875d062e))) (q (q (w 0x304417486dd01be 0x1a2a06fc6dd0ea2 0x9061e584af0ab6 0x251206fc30f01bd) (w 0x3d45b446dd89c2 0x25160968c630886 0xd724aac5a30e55 0x37c38a88e70896)) (q (w 0xd724b5c8cd0626 0x1c5418b80650c46 0x25ac06f88cd0626 0xba406f871d12aa) (w 0x313405b8a8681bf 0x2de17588e7071e 0x1fda1aec12d116d 0x12bc19e87d90896)))))) (q (q (q (q (q (w 0x19b434583bd172e 0xf2c0d585f71016 0x1fcc57487ef0136 0x2dc3d8874902d2) (w 0x19406f8313148a 0x11445e64623862e 0x25560e789fc916f 0x234427d462d8c5a)) (q (w 0x13ee25786970b1a 0x79427d89551829 0x26c3168103059a 0x199c46680df05d6) (w 0x17dc48a8ad289f7 0x26c2c681ab07c2 0x1f0c3e887d30796 0x116c22881cb0faa))) (q (q (w 0x188c18984fb08ae 0xd720e5c667119a 0x22dc5cb435d85d6 0x1b2c3d587a50796) (w 0x1941ae81cb0f5a 0x233431180df062e 0x9ac34941cb8cce 0x188e105832689f7)) (q (w 0x1fc43f6809b189d 0x1eac3658c4e8c5b 0x18b631685a30f5a 0x2e540d5819f0491) (w 0xb340f28623039e 0x23442fd8cd30206 0x18b4682419f85d6 0x2334333819f0ce2)))) (q (q (q (w 0x67e18980df0396 0x67c4a2844b1275 0x2334175831700ca 0x67e33380df0396) (w 0x1d5a0e5c9490f61 0x188e3b1845106ba 0x2914311835d004d 0x37c18b8065016e)) (q (w 0x67c27f819f0cce 0x37e10b84d6804f 0x9a0cfc87d048d 0x114c3ea4027861e) (w 0xddc3d2435d8e52 0x135e4a7823286ef 0x2e12311c09d16c9 0x2c92316c00d040e))) (q (q (w 0xfdc63488f1148e 0x1a4e04687108ccf 0x31a243ec08d0e1d 0x8fc65f48cd8946) (w 0x251629689e09277 0x333a4a4c5311621 0x16c4675494f855e 0x188e252862292ab)) (q (w 0xd1a4b5c533178d 0x16c41f543478a6a 0x13a625e84e887d7 0x2d0a290c4bf0a41) (w 0xbc4061499585e2 0x26b655e8ab28187 0x71444bc4a7112d 0x260e2998982936b))))) (q (q (q (q (w 0xeea4e6c527143d 0xf345cb49e1879a 0x27ee0368b7e93d7 0x1ec437f826b06d1) (w 0x1fb24fec7ad0f56 0x1c3c3f887f50dba 0x12bc34885a3122a 0x1d0457489fd182a)) (q (w 0xc3c18b8065047e 0x7145158741838e 0x4945814a0b804e 0x2866193844b1456) (w 0x282c193830f15ad 0x2d643f64a0b85d2 0xddc68285a30e1e 0x112c257868b11f2))) (q (q (w 0x71c57485a7182a 0xc3c013831700ca 0xdde5058a7d05da 0xddc1768ad7064d) (w 0x11b21bbc30f1416 0x13845cb83430486 0x1c3438186f90e16 0x1f4a121cc150e0a)) (q (w 0x87a236c7d50dba 0x92405d81e5006e 0x13ec13584df011a 0x12bc34b85d911a2) (w 0x11b40a68323064a 0x201c48a83190486 0x12bc345869111f2 0x28ac5748a45182a)))) (q (q (q (w 0x1940e281c70aa2 0xde0138377062e 0x107431b85011461 0xdc17685a78af6) (w 0xddc2d98027038a 0x182201bc31700ca 0x7cc11283850c9e 0x9241238395068a)) (q (w 0x7ce04683bb077a 0x89651582eb1431 0x28e2175c27d1451 0x53413586dd03e6) (w 0x245418c824308da 0x1a4446888f9100e 0x27f425786970d16 0xc3c2a882af182a))) (q (q (w 0xddc522822515d2 0xc5c0328027006e 0xc9a0a6c03705d6 0xdc0a682ed071e) (w 0x1d04013403786ee 0xc5c032830f10fe 0x53601b80270272 0x7ce1fb866716a5)) (q (w 0x19457485b3029a 0x71401b8139062e 0x3c45f4414d804e 0xc3c15180090016) (w 0x71c09c82ed0596 0x53417682cd189a 0x4e418b8065047e 0x320a6c027006e))))))) (q (q (q (q (q (q (w 0x6ec03484791892 0x2a6a112c139036e 0xba4112424387ee 0x1940138037029a) (w 0x168c3d34027862e 0x150c42e8b96806f 0x204c18cc08d029b 0x1fe45748c530fb6)) (q (w 0x1f721bbc707047e 0x71c3e78377148a 0xd0c3ae4377804e 0x11e6013875888db) (w 0xc3c01b437786ee 0x1bfa304c0270fbe 0x199e387864f8b46 0x1cac3a0c5a30e39))) (q (q (w 0x27f657487da90ff 0x1f3c51588110e49 0x1cfc0b489029417 0x73c441870718a6) (w 0x26c1a187a71416 0x29144fe87dd061e 0xddc01383170f9e 0xdde08589d4862f)) (q (w 0x182405b85a70b65 0x2e5a05bc31705da 0xdc3ef43178cda 0x2e5a304c0270b4f) (w 0x23f43e14883879e 0x314c18c870691fb 0x1f3c3ee89fd1026 0xba4175832704be)))) (q (q (q (w 0x16f457480b7004e 0x14cc47640b7816e 0xa5400642eb83ea 0x1e9422887a68633) (w 0x145629985148b7b 0x1c9c3a183770eb9 0x311a3a1c7d30f56 0x1b7c2fd889b035a)) (q (w 0xcf453a47a58dc2 0x240e13e8c5291db 0x17821ebc2e907ad 0x182400249fd85d2) (w 0x7140f94609861e 0x3220f9c0b70272 0x1a40318ca50092 0x3460c897312a2))) (q (q (w 0x4b409d813303a2 0xc8c0f983f7105a 0x1405b8313064a 0x2982024c6090b66) (w 0x5a42a187071192 0x1cfc481881304fa 0x97c3d387dd0eb2 0x9c11283270626)) (q (w 0xc3c00280b70092 0x1eaa024cc2305d2 0xda437b40638b46 0x122205bc7630eb2) (w 0x168c3d641d18b5a 0x1f5422887dc83e7 0x168c3d842258fe6 0x114468085bc8647))))) (q (q (q (q (w 0x1ec2192c5a70396 0x9c419343698b7a 0x2ba452280488c13 0x232614a8c7e8093) (w 0x21361fb838d1099 0x1cc12c8a7b17d5 0x282e04f8cda9207 0x1ba250cc13311d5)) (q (w 0x6740644a1f85c6 0x17f4125419d819a 0x54c2c945fd848a 0x1a3c324882310ca) (w 0x262a0a9c4af0d2e 0x214a514c29710a2 0x1a8a517c2950266 0x291e08f8913041a))) (q (q (w 0x276a472c1c311c9 0x21443514a67814a 0x6141864851852a 0xe345bf4aa78456) (w 0x3455fc5f11567 0x2b5e5de812f0272 0x1d4c0028943099d 0x1ed256cc00d0206)) (q (w 0x1d4c56c8133042a 0x856002871f15ae 0xe3456bc5ad0df5 0x34514823115d6) (w 0x9043da4ad9842a 0x28a43df8ad9145e 0x117c3dd84e1042a 0x280c3da42158e3e)))) (q (q (q (w 0x1af4225845111f2 0x1c041ea86dd09f6 0x2ef40928c510386 0x2afa120c7bb09c2) (w 0x4b408f800d030a 0xe0428e86fa9407 0x34118886d0c7a 0x28a452387bb09c2)) (q (w 0x1412087531406 0xe6c0c58ac89407 0x226c0d580b9095a 0x1b2436385fb0bb2) (w 0x1c0404483d50dba 0x1ee43d980050ffa 0x176617789648317 0x11403d81c90cf1))) (q (q (w 0x110c0c583ef05de 0x115c22d87b5025a 0x1d4c501844b08a2 0x8543dd80050482) (w 0xb8c379407b8092 0x62e27086e909f6 0x1c9c42482e302a5 0x202c0d6418b8316)) (q (w 0x9a41e5809b10e2 0xb8c120c715042b 0x1d7236ec1030dd2 0x265a36ec6dd042a) (w 0x1ec00282691286 0x123c077895c9093 0x84c10c80cc92cb 0x25940de82c703a6)))))) (q (q (q (q (q (w 0x91425781e50782 0x191c04188331136 0xc7c4cb892d0c7e 0xc3411083110316) (w 0x124424800d052a 0x62e002807b04d2 0x62c424c1851575 0x28ac09c82408317)) (q (w 0x75a4b2c10308be 0x6dc04e8a038622 0x23e44384abf837a 0x1c541e5809b077a) (w 0xcf422f8269157e 0x6142258a2b088e 0x28ac517800d12ca 0x1ec00280490316))) (q (q (w 0x21c6110892c8317 0x2c5594965861a 0x2afe09685f11567 0x226c56cc3cb095d) (w 0x1ea573c64715c7 0x32ba57bc0051a12 0x2bee4058af98c7e 0x4b409282150ead)) (q (w 0x2b5c24442158206 0x2b5e0de806d00d6 0xbbc0d085d903a9 0x2acc22183ef14d2) (w 0x2b5c118830d0622 0x1402482151452 0x1144225818b00f6 0x20cc5c541a195ee)))) (q (q (q (w 0xc7c177863f058e 0x3414a830d0442 0x1ec13481a10c22 0x1ee424818b000a) (w 0x1ef43948943162d 0x20c20c5c07b0092 0x2d4c1f78679133e 0x2acc166820f0622)) (q (w 0x62c55f82ef1452 0x122428485ae8317 0x22d424785730343 0xc7a0eac2e3162e) (w 0x291c394420f9032 0x28bc186822503aa 0x1ef40c5800d052a 0x1ee424807b0092))) (q (q (w 0x40c1e58bc31395 0x24ca0c5c139003e 0x62c1348997091e 0x1402481391456) (w 0x2eb435d418b80f6 0x40c38f875308be 0x40c22f824083ab 0x1240c581d50dba)) (q (w 0x15820c5c103000a 0x123424483e3091e 0x7c228838d03ab 0x124081818b025a) (w 0xc7c3dd418b80f6 0x1a443248915100a 0x122424784ad0d2e 0x27403687fd182a))))) (q (q (q (q (w 0x150a10ac049037a 0x5a42c642418bd6 0x2eb425587390796 0x2d24244848f093a) (w 0x1d4c2d187bf071a 0x15862d187be858f 0xb1c228801f1692 0xf2c12042c78f42)) (q (w 0x21da2c6c4e104d2 0x7c2ecc44307ee 0x142c6844b08a2 0x19e624789968bd7) (w 0x122435dc38110d9 0x325236ec2690cf2 0x114400f844307ee 0x1eac3ae86dd0896))) (q (q (w 0x62c10a82c70bd6 0x62e03d80050092 0xb442d189210f7d 0x70c1e5871f106e) (w 0x2bd409781bd015a 0x856024800d0f42 0x7c38f812d11d5 0xb1e225845108be)) (q (w 0x168c24683fd0f7d 0xb1c5d68b9d0702 0x343d08005042a 0x1ec02487bb0092) (w 0x163400242158316 0x7c50c800c858f 0x124163844b08a2 0x1144570801e858f)))) (q (q (q (w 0xff424386790896 0x1eac00685a30fda 0x62c03d8049058e 0x62e002821504d2) (w 0x7431a810505c9 0x17ec0f185d30356 0x27bc34b82a904ca 0x12bc52081530482)) (q (w 0x1dac3dc87b30796 0x1c7a0a9c7bb09c2 0x114422f801f15be 0x5fc3a981530896) (w 0x1415785a30f7e 0x7a0a9c7a102c6 0x78e22584510886 0x15bc2b983cb1481))) (q (q (w 0x3cc0f185a30f7e 0x54c00680f101d6 0x54e3dd84e10f42 0x124002807b0b1a) (w 0x26c0d542158316 0x99618f863f1016 0x9a40b182150eba 0x1403d815302fe)) (q (w 0x21fa10ac18b0092 0x40c0968715109a 0x117c00f85d90553 0x5fc10a844b08a2) (w 0x856024807b0316 0x5ec59786bb0eb9 0x9a42c6800d0cf2 0x3cc00642c7800a)))))))) (q (q (q (q (q (q (w 0x8541638a8503c6 0x12403d818b02a6 0x1a2c46284b082a7 0xf8c24784ab0317) (w 0x1234244801f044a 0x168c3f8838d12e6 0x1fac03d87ad0092 0x1244697421582a6)) (q (w 0x99425784ab0786 0x1a2c3f287c90ee2 0xb1e04d81ab1016 0x894154890516a5) (w 0x33244fc82df058e 0x202c31f868b063a 0x1d7c3a2809b0356 0x8540b1817f02ea))) (q (q (w 0x54c02487bd000a 0x142c2d9417580f6 0xa641fe8571091a 0x343d685a30fe2) (w 0x15cc42b88b4842b 0x78c2d187f10ade 0x85407880eb01e6 0x1243de8175001a)) (q (w 0x1ee0a9807b0f5a 0x54e299822f13b9 0xc3203dcc2300f5 0x121a0bac22d052a) (w 0x7d412941e3893a 0xaa624e8748842b 0x1e2c163c5331415 0x97c13782690e22)))) (q (q (q (w 0x122424783cb113e 0x2a4a172c7c1071a 0xf8442385c1156a 0x23e444d80930686) (w 0xc7c0f5863f0c8e 0x1e2c1348965041e 0x1f643f787cd0eea 0xc34110800d01a2)) (q (w 0xb94006829502ea 0x1ec3f980490f82 0xf8447d884683d7 0x121c246848f0702) (w 0x340f581cb07fa 0x1fbc3f987d905ca 0x8520f5c04900f6 0x1c443c5809f0456))) (q (q (w 0xc7c12f826f04d2 0x123c1f086970c92 0x15dc0e5421595d6 0x2d240e54215842a) (w 0x8540068133145e 0x1ec3e087f303d6 0x85642481eb8092 0x2e5c172c66f1ab1)) (q (w 0xc7a2bbc2690136 0x79412f84cd1012 0x31ec12e82590966 0xd0c2bb878b0a66) (w 0x15de3f787d90796 0x25e4081812d1099 0xfdc4a88485066a 0x1bc0bf87630aee))))) (q (q (q (q (w 0x1f043f9807100d2 0x9a413245778092 0x994611878a84cb 0x23dc3b180490f82) (w 0x58c10a81cb0aee 0x1ee03d87f303d6 0x320f5c2311925 0x20c063421582ea)) (q (w 0x174e522807a8aef 0x9522eccc710e1d 0x17ae297827503ea 0x121231ac1890629) (w 0x15c233cc3e3091e 0x1e8235dc0f101e6 0xfa41f245618ac2 0xfa60998b4887cb))) (q (q (w 0x1b763af8a1f0e29 0x2a44dd818110e9 0x1e2e09d80090402 0x1ff6005818516fd) (w 0x1222402c17b15dd 0xd521c4c389030a 0x9a4456435586de 0xfe44ae436f90ca)) (q (w 0x2164a780849013 0x299a40cc5731169 0x5fc499484d824e 0x21de04080c690af) (w 0x10fa44fcb670fed 0x3fc0ac48fb86d6 0x24ce4b8878e81ff 0x250e0168029088d)))) (q (q (q (w 0x12b24a7c2db09a9 0xf3404688a19142 0x282e27c871893bb 0x21aa304c2f50c11) (w 0x148c6054a19869a 0x299e6118004948f 0x245a534c3cb0ebd 0x2bfc34d49178276)) (q (w 0x2a1634b868b0d37 0x2932549cb0b0641 0x129c4264a4d879a 0x2afe4808612909b) (w 0x2b5e29a81f918a9 0xf8256fc10919a5 0xb644124ae19136 0x1fac0f4879a904b))) (q (q (w 0x22f645e8cd295df 0x2bd6045826f1221 0x20922f1c5e30c85 0x187257bc64309c2) (w 0x1c0449d83cf011a 0x42445e4b018f7a 0x276e09389da9607 0x322586c4b31795)) (q (w 0x84c1c74b1187b6 0x28f62958a3c871f 0x2c760fa8bc70599 0xa412e4b258b62) (w 0x2d0e14a82c5001a 0x125b1c02918f1 0x97c65c4b6584b2 0x326c042874e96d3)))))) (q (q (q (w 0x109e0f48426810b 0x10da5b5c8c1086d 0x841bf4b6d8686 0x8445dc4021805a) (w 0x22c4f28b9686ff 0x1f5c3f887ed18ce 0x6b24f2c7610e1e 0xf2c3ef4b738116)) (q (w 0x23b647683bc96ff 0x2e0e045826f1121 0x2e1622c845d0cad 0xb4412f83470009) (w 0x2e1e18f8caf063a 0x17ec166810316e5 0x2e6430e86c903ca 0x26c1de4b8b8136))) (q (w 0x6145a58252975f 0x24045d44bc98456 0x2f5610985e09797 0x4fa5f0c0a50e1d) (w 0x19325f4c0070016 0x51a208c41101a6 0x27122f1c8650bc6 0x64d8a5a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1425454),(10,117660227911766),(12,100957333674372041076719688),(14,122406174417886809864421391),(15,117660630597718),(16,8560262142083443318919),(19,106115153797167),(27,12483190880),(28,1099011914909302966),(36,136354341593271),(40,14966702233),(42,16174940336),(47,126033247002113479417102347),(49,126456320385126),(50,1004403328727646255),(51,112163810410637),(57,133605092581515),(58,102814740267142),(60,1819510327638024198),(61,74962256289212361784475745),(62,105565599457344),(63,544755278406032920444406988938),(66,963870386419859479),(67,1121523315305423032),(87,95668115996815),(88,8929066404873044705419),(91,614066017368594650819365044254),(97,136904701329591),(101,6493974569610265067601),(110,282270278373146871828672757766),(111,1071983720075239590),(112,8966189603542111928454),(113,828762948696744074),(114,14832328853),(125,1433759),(127,534854175943384603354314457224),(131,1012654900665982928595003260938),(141,136903694844088),(142,8191196629278802469006),(160,963870386017198219),(161,16175038581),(165,86322065784966),(166,34155991790799201516257294),(169,15168037003),(170,8006751720834031911056),(175,1288061931101593614),(183,163425615864559321056148537350),(186,842273747377537171),(197,1589827299216908370),(198,16174751919),(203,529896368500471543287483908110),(206,7674638254518985408648),(207,1771099123350428139534),(208,1099000369634435226),(211,31133086873863885886242833),(229,136355683713144),(230,106115221397649),(232,130307027714202),(234,67102836166825372690341910),(238,792372905794208187097280798734),(240,1896143544348737592),(241,122059884830874),(245,132506319282315),(247,1324087980348203014),(248,12618099930801560543254),(249,131953878524016),(263,292760367212609574),(266,6899906538516784431238),(273,132505379938449),(274,1117024663345430617),(275,32156760615971851342098072645891680506615393558542),(276,1342104577746755594),(283,4464621029226963206169),(285,12987588791864161697846),(286,544999333566095416),(288,4169432588351825379376),(289,1094496769671291015),(305,8523413698179507732623),(306,508942495175139354),(328,34458075451054643992690706),(329,11289920815357093109778),(340,136354273886236),(342,15200639565083328266260),(355,96768768483467),(368,8781690634857973473415),(370,22482001968),(371,1121528813870317752),(373,102816619561135),(380,9150422813660022513722),(395,1914086472320417806),(396,842273747645841542),(401,136351925076083),(402,1117025762857664601),(409,14794739153262386675778),(419,1040432681274704047),(420,12027736550504451858438),(421,1040449725516693654),(423,16309346502),(426,128108541304966),(430,8855401009271242760281),(436,1117010367815032890),(439,4169256925423617753102),(440,1085490118092316847),(443,10551929455767118389273),(446,1598832846787936290),(447,1085495615113519274),(450,181424519471114),(452,999920077314154635),(455,16712097969),(463,8929224051753341321418),(468,14832836817),(469,136905507086520),(471,100615582793866),(475,1071983720075436198),(484,70124486651089690659840030),(491,1089998116370202807),(495,16107839632),(496,193521630584924),(498,19109680895795185690677187267669344262),(500,1094492919233200275),(501,8228076619823022727334),(502,1522279351851835410),(504,1121502422369714342),(520,16617236399593237087901235419493253126),(523,1089992620221554834),(525,4464634531228745654297),(526,9187577548526832779416),(529,133606300901530),(530,871545152426917153721452871708),(531,31131869222130632009891854),(535,1062973771840176302),(544,1085489570417098953),(546,238054401105946),(560,292766414593712159),(561,136903762043084),(562,436897547735875654),(566,1035914781552861214),(568,87421510402190),(571,680079281082327054),(572,869295344000032798),(575,133057014612080),(589,8781492448984833335435),(591,14832697501),(592,8966158073946673963142),(596,87971601793166),(600,1540287703315832914),(602,23757471843),(605,96218408804491),(608,8376917447770183825685918350065698),(615,4169401060402902851606),(616,1540347076943732806),(618,4827785482278861670450123736801302),(619,8191192133926720372895),(627,1621357445551800392),(628,36271648864101102147436578),(629,297139463225707137219013705794),(631,133605495554226),(633,1080990361923018823),(635,1121528814205944008),(637,4169432588351825109009),(639,133053390503966),(650,129757540114602),(656,4021809089018348453932),(660,13208337187767973240879),(670,133605830877331),(671,12987624852550708895836),(674,15906709713),(681,113643491624268673533354039),(684,93696068076206599713513494),(685,15237528576022754820183),(688,133053793386560),(690,136905574195431),(691,134704335896755),(698,13872496542212319518776),(699,7674566190327542120463),(700,1675403390463148084),(702,1612345298024849446),(707,157784281112601),(710,36574175471427284732747823),(714,136905372188702),(715,3579060207452397232153),(722,26106282042),(723,16241868896),(730,14351864145614343323654),(731,4464580488031405129753),(732,14647012050793696149510),(733,1747451634491162658),(734,963872582959571002),(735,14942159955973048975366),(736,15089733908562725388294),(737,1842027226665943074),(738,3449143),(739,4169432579004432842800),(740,3514655),(741,3547451),(742,20334518328),(743,508960090381361200),(744,3350793),(745,9150621010532305518689),(746,3481873),(747,9150404801458388541468),(748,73148904205551995882192912),(749,1805998429646979106),(750,1071957328373358734),(751,136905507004598),(752,1089973376754573487),(753,279801047644856420970621222932),(754,3514649),(755,3547417),(756,1400667318371532822),(757,132503433502890),(758,4464548965584940310584),(760,1094477526070411403),(764,1116998272918749241),(765,3547423),(766,91280983642259673844105254),(767,26576044090),(768,26844479546),(769,27381350458),(770,87971601784979),(771,72539681625894416395173932),(772,106114617442457),(774,134156727500947),(775,3186987),(776,824242854582894726),(777,1288059732078305294),(778,175929981149239),(780,3481903),(782,34155991687194967395319822),(783,3186995),(784,14315123807345938333762),(785,87971601719435),(786,3055923),(787,3187043),(788,1589801458478759958),(789,113652751966364216383176756),(790,8523224525001234464906),(791,1071983720075305143),(793,3547447),(794,12886425629),(795,9187573047675984478360),(796,3416379),(797,13872496542762075086873),(798,508966138500882520),(800,1085497268072161425),(804,3547457),(805,3187015),(806,1121528813870252208),(807,102264246001680),(808,14647165200672710262850),(809,3252579),(810,14942313105852063088706),(811,15052993570294320398402),(812,3285347),(813,9187564045973952462993),(814,3187019),(815,3318091),(817,3318099),(819,133053390389264),(820,15168282811),(822,3481935),(823,3514703),(825,3800425643782212624398),(826,14161469587),(828,122059347435603),(829,29319698144468883112124441),(831,3514711),(833,193528878473313),(835,29058670640),(836,1445717610041311280),(838,16175014089),(841,1116971880478531599),(842,508966136890007600),(844,117657945710681),(845,130881457249631660283256854),(846,188571210792974),(847,120959836307539),(849,842273746773524627),(850,2941263),(851,31435871654542306642878486),(855,120960373178443),(857,1085473625417654417),(858,102816082608270),(859,4464548965584940310583),(860,1094477526137757862),(861,133605830647955),(865,16376537308),(866,360328654200455182),(869,837756396002205711),(872,222109201236019),(874,333304857412976654),(876,4464634536726975152184),(877,16175128798),(878,4868169539872460803255099275468830),(881,1012721393541574235948121825294),(882,8855274904080005603375),(883,11843201539279130247199),(884,36574175471422335386845231),(885,596759038729620380977033912376),(886,8523395679932774531207),(887,508947441903681553),(888,21476352065),(893,133056746307754),(908,136904768684215),(920,127004196691998),(921,1974487),(925,132506319274158),(928,102264782872600),(929,708171223601909578370112487526),(934,136349643120727),(946,16242204894),(956,16712081624),(961,3800425643783286415385),(962,16712098008),(963,133055806808251),(965,8929192506212366934151),(978,13909556648702006968334),(1019,133605160050886),(1020,783705507583754289),(1021,1094496770007195795),(1022,8929224048454000926859),(1023,1504264404458881094),(1024,8966194095595055407275),(1025,9150233644884560453681),(1026,999920077850796179),(1027,3383655),(1028,999920077985243283),(1029,3383583),(1030,2629919),(1031,176473696845846),(1032,3247018808625449869326),(1033,1117019159009239136),(1034,1117019161626460249),(1035,69518842983037269615321177),(1036,1103448435065364536),(1037,1117024659184681049),(1038,194068164837424),(1039,2941215),(1040,157784281120816),(1041,3449209),(1042,1042418959786412277015595376678),(1043,1089995916877168823),(1044,4464634540573453647920),(1045,1117012018828288152),(1046,69521425950599285541626006),(1047,1292558934397468686),(1048,119311441690777),(1049,3383599),(1050,8892402614601480544361),(1051,36574175471427284195803161),(1052,4464634536726706651192),(1053,13872496542763753201752),(1054,2892063),(1055,1734183115005848895502),(1056,132507124990160),(1057,999914580024598730),(1058,36573843430029008950460454),(1059,12322934004627232448586),(1060,12550627462),(1061,8855148803293056737310),(1062,968370137823649937),(1063,3481959),(1064,102816619348115),(1065,12282380438),(1066,3088695),(1067,122060555935883),(1068,1094496770007425226),(1069,119311240405195),(1070,3023183),(1071,1094507215367856330),(1072,11142297321521979711530),(1073,8929066404872709161106),(1074,1441214007528063023),(1075,1089950282312065105),(1076,770202401591640094),(1077,8191322754810400415879),(1078,4169401058205691666463),(1079,911230258850786995620417052720),(1080,770151273629868046),(1081,1094477525801844870),(1082,968374535870169230),(1083,515044717463179285298995609736),(1084,999917328803635350),(1085,129754184671371),(1086,1089950282311655439),(1087,133053390454808),(1088,27649384504),(1089,12322934004626560786446),(1090,16175136976),(1091,4169401058203879596054),(1092,1121523864993988761),(1093,136905506832562),(1094,132507124908234),(1095,9150688575524450263190),(1096,292760366138703886),(1097,10536615994),(1098,1121530463808848073),(1099,968361891486441614),(1100,6752228991040782237832),(1101,3514721),(1102,2892097),(1103,8966158070098450612428),(1104,3579082725450802405390),(1105,2744623),(1106,3579082725447916797974),(1107,10537361542),(1108,8781690611216795689130),(1109,1071980969685639307),(1110,1445681871819423758),(1111,10671579270),(1112,3383607),(1113,36574286156372784414244886),(1114,544999332492353592),(1115,1508772402132869200),(1116,2398324453952576495638),(1117,2810167),(1118,2066283060076048801814),(1119,3449175),(1120,2810143),(1121,1292581477405999126),(1122,3383639),(1123,3088727),(1124,968376736571383955),(1125,1292563883072307222),(1126,133605160050823),(1127,1292563332980850710),(1128,3547439),(1129,2810191),(1130,1771099121151404851214),(1131,9150548936445525671993),(1132,1810632),(1133,1117010367546597430),(1134,12618009843415447429145),(1135,8486340030308973068315),(1136,963876435008340014),(1137,842260551895761030),(1138,8191196629278802469009),(1139,136905506881720),(1140,999901932284985486),(1141,999917878961684627),(1142,100953497265085985509793806),(1143,129755929600175),(1144,74961592138866218084008086),(1145,292760367212576782),(1146,118208238706835),(1147,87421577412742),(1148,3383631),(1149,8191327264458147504329),(1150,188030850195478),(1151,136905507012824),(1152,2744607),(1153,73451025160138496763117707),(1154,1080982122230399088),(1155,98417969029258),(1156,64683360916870705436606478),(1157,1044962120432017583),(1158,1040432130981970062),(1159,13208413754460270542886),(1160,2398328957551734079502),(1161,842274297670213779),(1162,3481969),(1163,8191327264457543311495),(1164,1441187618644942865),(1165,118211661627592),(1166,14228742344),(1167,118208171532426),(1168,1094475876803010707),(1169,130845172359183),(1170,16175136961),(1171,13872496542762679066649),(1172,6789122482487138918535),(1173,27649384496),(1174,292760367212609550),(1175,1116976274834137143),(1176,119311374540951),(1177,9150449851754151936057),(1178,999920077649698975),(1179,999886538785611791),(1180,13208332681418425950255),(1181,1080969473349263407),(1182,9150310227517561577527),(1183,8892402629995381784720),(1184,130857051480203),(1185,999917878961627271),(1186,132506655146167),(1187,13872496541113814548536),(1188,133606166577322),(1189,12212194982943049449538),(1190,7084261359569871495198),(1191,4827785482278861670450123669446678),(1192,122059885199560),(1193,999917328333758611),(1194,1004403333962842254),(1195,13208332681419566800943),(1196,292764765796057110),(1197,826974172487537723501651214402),(1198,999920077649698963),(1199,130853629149326),(1200,1103514963975757970),(1201,8781695141208057757871),(1202,56523849801464234482458638),(1203,102816283967647),(1204,136905037021384),(1205,12416573610),(1206,1080959577744744497),(1207,1080943079768596527),(1208,1116998270905163831),(1209,133605092835482),(1210,3449191),(1211,999917328870465671),(1212,8191349782456284315798),(1213,163425615864572832405390508047),(1214,7084297404314104045593),(1215,13872496542762007986201),(1216,102815746965555),(1217,842269348726972551),(1218,16712106200),(1219,1040432130444902538),(1220,122059885076619),(1221,1094477526070509718),(1222,1094477526070542490),(1223,16175014092),(1224,136905573990601),(1225,116561923940489),(1226,136903694696631),(1227,436899747295928368),(1228,1585329197751664657),(1229,87971601817742),(1230,1094496769738989718),(1231,14899847322),(1232,1094498969164882074),(1233,1585320401323089945),(1234,136905573982409),(1235,999917328870744214),(1236,1080982122229792827),(1237,3247018815222519644182),(1238,7626485626920758319577906935300162),(1239,122059885224090),(1240,806231205188165770),(1241,1288077324264357913),(1242,968380033428299918),(1243,134156727935186),(1244,2066283061724846407694),(1245,8929061901822569136274),(1246,1022432576684834975),(1247,132506990731457),(1248,193528073035864),(1249,4169401060405654667278),(1251,1121529912039489715),(1252,188572754444368),(1253,3579064714900986707990),(1254,124258572910747),(1255,157786428866640),(1256,3579064711049407315982),(1257,436897544447148049),(1258,1288061931101593622),(1259,3579060201952221806617),(1260,15973761229),(1261,8191322730068368826510),(1262,436899746356256785),(1263,1288059732078313497),(1264,1504255606821888014),(1265,1544765462205054998),(1266,599235523049767061899392729110),(1267,122606015725596),(1268,3247018808625449877526),(1269,12322888965331752198158),(1270,3247018815222519611406),(1271,3579064711049407315990),(1272,106114684551321),(1273,1657386792527921249),(1274,3247018808627060531226),(1275,999917878962176135),(1276,193522167455817),(1277,599230082293161386320573096075),(1278,1089977225179488431),(1279,15906660574),(1280,86446387447654465380212767),(1281,864793943598104720),(1282,12282175623),(1283,594280739987528464798545690654),(1284,136905506889943),(1285,136905372663991),(1286,124259646652586),(1287,8486502191785355919560),(1288,1657386792527863856),(1289,16309387477),(1290,1288077325875011610),(1291,289712427268365160154757873716),(1292,8191322754810601742471),(1293,13208413754460270772294),(1294,100617193570454),(1295,36574175471422335386771481),(1296,71939609680746622754275463),(1297,1121527164602958040),(1298,136903694819512),(1299,5829855740962542395422),(1300,133603213631638),(1301,136353804386393),(1302,130857387704518),(1303,118210050842771),(1304,136905507045596),(1305,122059885224136),(1306,87420973490319),(1307,136905507045576),(1308,4169450602750334599185),(1309,1121515068699803832),(1310,136905372827856),(1311,1121530462130856089),(1312,4464634540575601393744),(1313,999910181373714586),(1314,1974494),(1315,16174882992),(1316,184174707966032),(1317,436899746759131150),(1318,436899746356125713),(1319,436897547735842830),(1320,999914579554689163),(1321,999887088878010507),(1322,11437373169657520209951),(1323,3247018815222519644185),(1324,87421443268750),(1325,8781695141208057913558),(1326,544992735422586936),(1327,544999332492353561),(1328,157232243359761),(1329,183631797157902),(1330,11806425149669825175577),(1331,1818670),(1332,1080950778497736734),(1333,3579060207452397428761),(1334,8523395679382683443335),(1335,136355616858326),(1336,29058670648),(1337,123616834470152191827386402),(1338,999917878962077719),(1339,1288077325875011598),(1340,136903761952921),(1341,8781442908838840983698),(1342,16712081601),(1343,23018872888),(1344,999886538719502471),(1345,999920077112828063),(1346,13023667059206975119382),(1347,1121502421899804825),(1348,133605428494551),(1349,16174096465),(1350,968358042658816138),(1351,999887088877944855),(1352,16711876821),(1353,11807033199947460124720),(1354,122060556288027),(1355,16175136849),(1356,1949911),(1357,999917328870269063),(1358,1117025764334338260),(1359,136904701575321),(1360,1117025764334338265),(1361,8892402627248079315142),(1362,1085498367919333575),(1363,102816284008587),(1364,968386083359547545),(1365,1892567),(1366,134156727894231),(1367,1094496770006950035),(1368,133606502359242),(1369,8929224048452994023563),(1370,183624683593798),(1371,120960373448843),(1372,1012735900393173226457181380626),(1373,102814740201606),(1374,206716307021912),(1375,1508736113819459598),(1376,1504242962169978911),(1377,1071983718196101225),(1378,931039717331005828323848421448),(1379,1067477921022230682),(1380,30226576963107594317611036),(1381,16175087821),(1382,133603213631627),(1383,1504383700329660486),(1384,102816082411559),(1385,61146942257473754413815136910865662018),(1386,826968127563246703680042491922),(1387,136904701427887),(1388,193521630584920),(1389,23689961528),(1390,1094492920508293259),(1391,1288059733152096281),(1392,235852828254300),(1393,235852828254296),(1394,1094477525197996179),(1395,176479200354392),(1396,1892574),(1397,122060556165259),(1398,1585333595798167632),(1399,8855473083357954695207),(1400,1117025764669882573),(1401,13577348635934461657136),(1402,4169256925422543880209),(1403,794830951929376754432416866342),(1404,226506979156015),(1405,157787502420015),(1406,75264524673631866286899405),(1407,1860019085119840278),(1408,72542633375177580191539238),(1409,2066283060076048801817),(1410,931005870027791519697861410912),(1411,8191327264457341853834),(1412,8191322730068435910791),(1413,1116992773347090489),(1414,1589895470011703334),(1415,102816284008602),(1416,594272881453273220781851115656),(1417,8781519470032237764750),(1418,102816283836555),(1419,544988887400325145),(1420,1445681871819456526),(1421,123615100291544634567647238),(1422,1071957328373563542),(1423,8781672607813335302286),(1424,122105197422654854925770786),(1425,66498668621096019569139729),(1426,1004403333963006102),(1427,1071953480082661511),(1428,133606166700245),(1429,116009148244110),(1430,977393281540161590),(1431,122060556288147),(1432,8892402596457726746766),(1433,436897547735875598),(1434,1094498966815457414),(1435,869295894964723857),(1436,127005405601962),(1437,130853628944519),(1438,1616854395612930118),(1439,122059885183130),(1440,53332153016342),(1441,589315982734222566295573029002),(1442,999918428382363802),(1443,114912589840528),(1444,133605092442262),(1445,6899906535768877908119),(1446,98416425255046),(1447,8966135548799832473746),(1448,8486502191235264069775),(1449,8486502191235264069766),(1450,133605831139506),(1451,8966135551548611543186),(1452,12322888965331752443921),(1453,1040432681274695830),(1454,14831845404),(1455,8781668103664690380938),(1456,968376734960574611),(1457,8781474434036232544391),(1458,1071953479747092526),(1459,1040449725651321031),(1460,797162975118221334),(1461,1292580927314640918),(1462,1540287703248683030),(1463,6288294749438710112992674367979542),(1464,1346631267655188514),(1465,157232243326993),(1466,1445686270402904102),(1467,1071983720074961031),(1468,16175136944),(1469,13557293213),(1470,100615985488010),(1471,133048558297169),(1472,8191178614880360054922),(1473,508942494101323793),(1474,123314123386405014953541657),(1475,1441278886633414721),(1476,1094496768933560474),(1477,3732416487282277494381874711355409),(1478,999886538786652175),(1479,136905506963638),(1480,130857051988138),(1481,508945242880426001),(1482,86871082655759),(1483,1504258906229702670),(1484,1657386792259026961),(1485,1035927976296177703),(1486,508960090112999438),(1487,12617969311018801094687),(1488,8855274911783164182555),(1489,19647110851798349423779854),(1490,136905574121649),(1491,3209985700644520189966),(1492,1504264404458881038),(1493,100954161410866409458188302),(1494,864777994169081871),(1495,1504246260704862239),(1496,8191142586633432514695),(1497,8191142586633432539271),(1498,824256600088977543),(1499,788217355763310730),(1500,1085464278964977830),(1501,96217938935951),(1502,102815008776326),(1503,8781690634858845749382),(1504,1094505566838505638),(1505,1035945574924869696),(1506,1094505566905884838),(1507,130854300278954),(1508,56524034368044643432644747),(1509,1292595221972467726),(1510,184174707933264),(1511,127558852591782),(1512,15503966383),(1513,36574175471427282584936465),(1514,1089973376687415471),(1515,8818512056613516525702),(1516,968374537145409671),(1517,73450730043779953600913542),(1518,8191142586083341156487),(1519,8191322738864864575623),(1520,8929012349030984728592),(1521,193520556769297),(1522,950362337122140307),(1523,968383331963191431),(1524,963857191877664907),(1525,1094492917286953099),(1526,1071980969685639343),(1527,130854434578607),(1528,136902151110816),(1529,36574175493945280184918033),(1530,549710667370013839713662861458),(1531,96217066512527),(1532,96218677125255),(1534,1292624905967648790),(1535,1288108114348269599),(1536,136905573728423),(1537,122060555919499),(1538,1188999232510689289),(1539,3247018815225808371782),(1542,1585399575555612760),(1545,133606166700233),(1546,131951059804241),(1547,8597218688323234226386),(1548,13624295558),(1549,1089954680358510679),(1550,31133049948863736691679246),(1552,1089973376754573478),(1553,1818799),(1554,9150449805020680085568),(1555,127004197142558),(1556,130857521504398),(1557,837756402579759239),(1558,1288077324264349710),(1560,1080963972637270070),(1561,130857723052075),(1562,121508249124892),(1564,119311374590104),(1565,12953264273),(1566,122056126210131),(1568,702640713217220636),(1570,1949855),(1572,101167351849095),(1573,136905507012792),(1574,136905506619559),(1575,12322934004627232448526),(1576,8191178615430451511449),(1577,79172421288017),(1579,1071986468854382766),(1581,9150675058121249792105),(1583,6715326496793754263686),(1585,968375087236792473),(1586,8892402627797902033067),(1589,123615100178952994481725446),(1590,999920077112828061),(1593,391848905400533017),(1594,1094477526137757831),(1595,136903225057464),(1597,124258371362986),(1600,1040432681274720431),(1601,127005942538390),(1603,968375087236694151),(1604,8781492448984833540251),(1605,11437499272096421175318),(1606,19260776496),(1607,100617059246230),(1609,16175087786),(1611,133056343523430),(1612,133053390700598),(1614,7896044219949998620695),(1615,2951812344557387202574),(1616,9150620988537844391975),(1617,12322888959833321889823),(1618,133605092892873),(1619,11437373169657520111647),(1620,1121528814340014225),(1622,931039112868091513011654033446),(1623,175929444278319),(1624,175926222970905),(1625,4169401060404111015983),(1626,11437247068317056942099),(1627,819741997224288271),(1628,216198623187427350),(1630,122601989398551),(1633,1099011913835569335),(1634,34154552728568326877552662),(1635,132505111371921),(1636,175929981149209),(1637,500954132593887322140755447676751621718082),(1640,837770698042949747),(1641,157233317142550),(1642,8191142586633432547473),(1643,8781690634856228503694),(1644,1288077325338140697),(1648,132507124736170),(1649,1657386792259166225),(1650,1396207697397170198),(1651,16175055023),(1652,106114617417881),(1654,13577312604388260847663),(1655,16175128752),(1656,9187451410349575798920),(1657,963832448436281361),(1658,1693488165703065656),(1659,9187451410349575798929),(1660,292764214429433881),(1665,136905372786864),(1666,133055269781590),(1667,136355347628144),(1668,508960090112925743),(1670,508966138030858287),(1671,72541378784902589429702686),(1675,35737282363409),(1677,9150404794861318774800),(1681,19260776504),(1685,130857722790027),(1690,14966063190),(1694,123314123386407213708361757),(1695,193528878342224),(1699,122607760752670),(1704,1504317181419773966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568235 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36400d80590b81 0x334c0d58249048e 0x6e04d880b1066 0x366004867516a5) (w 0x4140a380d30351 0x192446881dc81a7 0x27161c68b7a83bb 0x2c525fdc3130f7d)) (q (w 0x11243eb4b1582fa 0x1fb2604c1031366 0x1f5c01a8847040a 0x302439588310076) (w 0x40c19e85fb11f2 0x27bc23286970d16 0xf2c0418005095e 0x1c3c3ef8b9d10da))) (q (q (w 0x1d8436187f10dde 0xe040b18171001a 0x112c4a881e302e6 0x105420f8339066e) (w 0x1fd45738cc88ddf 0x20c4231872b0fbe 0x2e345ce4c098896 0x30241ff80ef0fbe)) (q (w 0x263c3f883130f7e 0x5c41c0838703c6 0x302e377844b16f6 0x242c3ce8a01173d) (w 0xd0c2fd88c50fda 0x12bc23286970d16 0x1fc443683cb000a 0xcec4c7836d06f2)))) (q (q (q (w 0x1bbc1c0844b070e 0x1f7c3eb8c0b0ec2 0x28061718d2290db 0x208c44d84250b21) (w 0xb8c18e86430c8e 0x112c0c487cb0fce 0xcec1ac87f50fbe 0xe94418872b0dde)) (q (w 0xe965fd886d1542 0x21b41d2838708c5 0x10965738864874b 0x263c39587f105c6) (w 0x6aa436c44b1062 0xe946364aa1991a 0x1f7c43687f495cf 0x149c37d486d88c6))) (q (q (w 0x21b63c4823310da 0x30264c78c090fe1 0x86c10e81571055 0x6540cc83b115ae) (w 0x12e410284db0326 0x14cc604852713b2 0x3418987bf10da 0xe7c244843b0872)) (q (w 0xe945738485165e 0x285a1d2cc030dde 0x139420782ab07a2 0x164c2c884af0956) (w 0x190c32388231136 0xaae17188650bc6 0x12241f789cd0675 0x139646c84a3090a))))) (q (q (q (q (w 0xe5432b801b1255 0xeec2a1854106be 0x19c42008b7f175e 0x9a404d86870d92) (w 0xd7e3f387cb0ee6 0x1bec1108a95033d 0x180a2f1c51d0702 0x6c12381ab0606)) (q (w 0x1b2435e88d10bf6 0x1dcc3e585e30a82 0xf2c52745e38776 0x15e431282928ddf) (w 0x16962d286208c4b 0x329a436c1c5036d 0x16ca495c5f50b8a 0x8b43d749cd80a2))) (q (q (w 0x293e25187d6942f 0x40c44881b50ec1 0x9c435a87bf0106 0x2c9417581f504be) (w 0x28040d641b5845a 0x20c39587f50216 0x178412d82ef05e2 0x16c44fe87bf03ea)) (q (w 0x12943b084a30fae 0x6d60da8bd5036a 0x1ad24fec4a51565 0x3ac1864a958402) (w 0x60c0ba4ab3852a 0x2f56115895e95cf 0xb2a42ec85d0775 0xf344504c0985e2)))) (q (q (q (w 0x302e03287b69143 0x2882607ca0911cd 0x6ba510c5b1040e 0x31dc2394c1196d6) (w 0x9d410980510b42 0x307e2d884f90a96 0x1f6a32dc3d90cb5 0x16c419e834309b6)) (q (w 0x13e45d2854e985f 0x2cac1ff4ba58b62 0x21e04384b8986f 0x92a61fc25d0009) (w 0x4343c748a39146 0x2c2c4994c438e3e 0x65e5e181969267 0x1b122cdcc170b35))) (q (q (w 0x121459f838102c6 0x31560b186d4988f 0x121459f8c598702 0x13de29184f698bb) (w 0x201619d88d91009 0xfaa630c31d0f6d 0x10ca633c2f103ea 0x1502634c4550216)) (q (w 0x98c66b4c6f84de 0x58c58742638b62 0x1c4c0858b7298e3 0x31f619e8bce98f3) (w 0x9d43ea8ba90f9d 0x12341c0853304aa 0x20c18680f5094a 0x1ed418f863f11f2)))))) (q (q (q (q (q (w 0x2a4006801f02f2 0x14cc12a4c7f814e 0x2400580ab04e6 0xb3449885a0990b) (w 0x323625687ce9263 0x9d459c4c918782 0x226264dc22d192b 0x6aa44cc0410252)) (q (w 0x14b42a748219042 0x14e42574cab89e2 0x18fc34585930642 0x14e62fa880b1046) (w 0x23fc5d2844b1381 0xb41a949c18af6 0x32ee0288472974b 0x9a4432809b1631))) (q (q (w 0x20c53184da9633 0x14d459c825d042e 0x14d46224a6383f2 0x1c8c04282aa997f) (w 0x1f443e780511456 0x1ed43bf87d90f86 0x177c2a884a5061e 0x2ce2155c01515d2)) (q (w 0xaac11681f901be 0x37e00a84b70a62 0x235c2708cf30b8d 0x1ed413787b50fb2) (w 0x2f1c13882171896 0x16c43e982730e0a 0xaae00a80df045a 0x235c3ec8af70639)))) (q (q (q (w 0x1e4c1878c4d0f6a 0x95410681e50fa6 0x16c400a822d0556 0x26c3ab40df81be) (w 0x2bde3bf84a50557 0x1c8c45c810311d1 0x6e245cc2690106 0x4740e18a8111c6)) (q (w 0x4740468704823b 0x1dfc3c981e91172 0x47600a8af70106 0x6e6468863316dd) (w 0x5408e830f0f69 0x23ca08ec77f0556 0x7a43da82ab84d2 0x54187877f0f26))) (q (q (w 0x1294574411d823a 0x5245cc11d0fa6 0xb5c48848e3861e 0x1d5c3c98723010a) (w 0x2dbe07a82a095ef 0x47608e8ae90fa5 0x1dfc028809b15ed 0x9a445c811d0eae)) (q (w 0x4763bf88e30f6a 0x308a45cc3d50959 0x2bde08e87d701be 0x23be293838711dd) (w 0x21e28a808712d1 0x29e404385a90b3d 0x154408e822d11de 0xb5c39188d705a2))))) (q (q (q (q (w 0x2bdc00a87b50f26 0x2bde26f8ce2810f 0x22063da80871101 0x82c0d580830d69) (w 0x58c0c08c890eae 0x8b42998287161e 0x220440588b1056e 0x21c00a811d0f26)) (q (w 0x1d5a043c015061e 0x238412a42b78356 0x47411f822d0a66 0x220604381e5002a) (w 0x32140d582a118e1 0x18fc63f880b0eae 0x84c10b8c4b063e 0x1ad404188810f6a))) (q (q (w 0x54116825504be 0x474299808703ca 0xa8463f8c8491c3 0x95412f86b51102) (w 0x21c0f28015045a 0x1d5a638c11d0a66 0x1a40d5800d0152 0x20c1508b0f02c6)) (q (w 0x202c04381e50d6a 0x238446b831d0c7e 0x5408e88810f6a 0x58c0bc82b698ff) (w 0xadc6388b0e856f 0x79435a808318fe 0xc7431f880b010e 0x22043da88e111ae)))) (q (q (q (w 0x16ca043c015023a 0x474299808701be 0x37e1168c92810f 0x96c26c836b1749) (w 0x14bc27881f91956 0x1f5406f8014823b 0x326c25c42b7810e 0x21c3ea8015056e)) (q (w 0x1ab43258018856f 0x16442c7836709ce 0x123c646436b8702 0x235c1b585730d86) (w 0x23e4411889b0fb2 0x18fc32186470ef2 0xf041d0831f131e 0x26fc442825f0f6a))) (q (q (w 0x12e426184f119de 0x21c3ea85230df6 0x97c26f882886d7 0x1c1226cc54d0a92) (w 0x33bc3da82811a2e 0x21c3ea82b70efe 0xc3c1b582210972 0x784321436b802a)) (q (w 0x14451588b483c3 0x106459f87d911ae 0x1c1411183d90cb6 0x15cc3da830b1a2e) (w 0x1dfc00a86c3061e 0x88404387d50a46 0x1f3c4ee870487b3 0xf6424784970446))))))) (q (q (q (q (q (q (w 0x324c29185130702 0xadc3bf80870faa 0x85c44242b786d6 0x21c3ea836b80aa) (w 0x21c3ea852b056e 0x1f3c56d89c0856f 0x13e46738c4b05a2 0x1b0c3ea43d98f6a)) (q (w 0x32442a644e7810e 0x226c273848f0b5a 0xf6446b831d0c8e 0x14bc47187b5056e) (w 0xf6604387d504ea 0x235c2a581e10639 0x15cc2bd85a90fb2 0x1f54297827507b2))) (q (q (w 0x238c3da82b7010e 0xf662e88d3c83c3 0x99c2568927044d 0x1c143e7808d13f2) (w 0x23e441185d51136 0x191432383c10446 0x1cf426c863f0c86 0x1f4418885a9063a)) (q (w 0x1f6446b85730f86 0x1f543c9857b0afe 0x1ed400a82b7010e 0x560f0877f11c6) (w 0x1f3c25683c11081 0x226c361848f0b5a 0x21c3ea831d0c8e 0x235a0f0c8e30f6a)))) (q (q (q (w 0x540f082d10756 0x238c15b80870faa 0x5604387d50a56 0x21e226844f0cad) (w 0x7863cf89470f31 0x1e32113c453095d 0x9ec02a42b78b46 0xcc41f38ad48757)) (q (w 0x23e446284c10862 0xf9e1a184af0d16 0x1366299822d1639 0xc72175c21305d5) (w 0xbac16444e7901e 0xbac100807485d7 0x1d626c8ab3061a 0x29c3de88910ebd))) (q (q (w 0x2d0c041825f04e2 0xb14299825d04aa 0x8b426c810300ea 0x4cc09d800c80eb) (w 0x1ec416c87a085d7 0x15261508b1489b3 0xfb2122c2690489 0x174621a84370806)) (q (w 0xe1232bc1690e8d 0x118232dc65d009a 0x2bec0d546ad84d2 0x150642e85408eff) (w 0x308c3c4809b1751 0x229422c8ac90726 0x19b43f387cb13de 0x29d41e581a90bee))))) (q (q (q (q (w 0xd641a68a190e56 0x149c0c483ef0676 0x1f7c0b185230fe2 0x267c19d4793874a) (w 0x9bc0458540901f 0x1ab43c48bf90e1e 0x142418987af0f7e 0xe042d783110a3a)) (q (w 0x1fc41e586c30fe2 0xfd400684190d86 0xe3424f87df1486 0x121a414c80f1486) (w 0x7dc12e4841893e 0x140c68687890152 0x1efc2d7851d0a12 0x3436187f10626))) (q (q (w 0x2dec19c88050fbe 0x203c20c88290ec2 0x1d844e2849f1082 0x31b2407c8411052) (w 0x12746014829893a 0x31ec1af87889083 0x1d9437d85230fe2 0xc4c3df879307fe)) (q (w 0x12245bd87610df6 0x12742428b2f001a 0xd7c611823286bf 0xe9424189f686bf) (w 0x1ab45fd4765893a 0x1fc43d78c230f12 0x21763b08793948a 0x246c1a68447026e)))) (q (q (q (w 0x12741d2876503c6 0x78a1afc35f070e 0xd7c006817307f2 0x6dc0e080ac86bf) (w 0x308c3c98761186e 0xcdc1ff80ef0012 0x7060f1835f101e 0x7060e0817110b9)) (q (w 0x15041afc09b14cd 0x97c4a883810796 0xe9629187ad0a3a 0x95e05181f704ad) (w 0xcf41a18a2d0f55 0xc942d383cb180e 0x141428189851a0a 0xf8c20a83ef0702))) (q (q (w 0x1eb424e81e30912 0xf406747658a46 0xe944e983db0cce 0x112c2d385230672) (w 0x58c24e84830852 0x1d940b884ff114e 0x40c0208158874b 0xc9452b89ab10fe)) (q (w 0xfbc4c280419a0a 0xe9424283e3082a 0x6540c9819909fe 0x1d940b188a702e2) (w 0x1021d2c49d0b52 0x1061f1841507de 0xb44171816110fd 0x10a62148573116a)))))) (q (q (q (q (q (w 0x1eb41ed85771739 0x199c01e8429131e 0xc92214c33913a6 0x72c214844b13ee) (w 0x1042d389510702 0x6540c9819909fe 0x224c0b188a702e2 0xce424e83a512d2)) (q (w 0x78c20c85ae8083 0x168c24e83a50082 0x4ac0ab40418382 0x2f3c43f821d0436) (w 0x1e3425c8cf906a2 0x14cc5ec81f713b2 0x1bec27f82a30466 0x5cc0ca8193073e))) (q (q (w 0xe1c0b188a702e2 0x10419d8527133e 0x7042d1849d1126 0x8cc24186fa8083) (w 0x1e3409d8bd90892 0x28641a6887f19f2 0x1eb20abc163066a 0x1b2c13286c5152e)) (q (w 0x2a7427e8a6704cb 0x21fa1d2c4ff066e 0xe041d2415982b2 0x58c19b8157073e) (w 0x33e443f415789fe 0xa8c0ab43a58f1a 0x104453817102e6 0x7042d18893093a)))) (q (q (q (w 0x5c667c878c82af 0xffc50c8bd90749 0xa8e19b83350012 0x1e341b98cf902b1) (w 0x1b1404185dd033a 0x9cc52387ad0796 0x3bc074807f1326 0x1429982a3001a)) (q (w 0x2a742b384fd04ca 0x78c19b83350b5e 0x68c0ab84890702 0x224c24e80410b4e) (w 0x5c203fc1c10b46 0xbc416641598bba 0x5c667c878d03ea 0x21fc0258a7919e1))) (q (q (w 0xa8c00680ef02e2 0x159c27e8265000a 0x1fc0cd85af153a 0x224c0208337066a) (w 0x55c244838103c6 0x68c0e085a3093a 0x3bc074815c80ff 0x29e417d888907fe)) (q (w 0x13f419b83350096 0xa3c4bd81ac8097 0xb5c31f89591016 0x3a62d18cb10212) (w 0x1eb4068897b1739 0x119c34685a707fe 0x3a43c687190896 0x2a7427e804b10fe))))) (q (q (q (q (w 0xcdc2d187690f46 0x332444e84ae82bb 0x5c60e5887f05f2 0xcd40068a1907fd) (w 0x57403f419d866e 0x78c44980410312 0x12740ab84890702 0x2a7203fc1c10b46)) (q (w 0xd20aec3370096 0x118c5838943026e 0x341ff8043069a 0x2372021c337066a) (w 0x169c3c682d114fe 0x1eb2132c7190b42 0x112c34685a71a12 0x21fc611800504ca))) (q (q (w 0x10c1fc8d0509fa 0xf8c4498337153a 0x78c03f84ff02ba 0x7042d1804102ae) (w 0x1fe2d48043893a 0x13a20abc3351431 0xc7413682d905a6 0x18fc42389f3063e)) (q (w 0x17dc40589150cda 0x34141cf8a150702 0x64c44c878d02ae 0x1da40b188a7032a) (w 0x12742d38359066e 0x258c3d5415d9126 0x119426f84e1067a 0x672132c3cb0c7a)))) (q (q (q (w 0x14132832507f2 0x141428181cb1a1a 0x78c244804b0702 0x127444985a702ba) (w 0x148c3d6851d0082 0x5760e085a30086 0x5c42ba83971591 0x1e8c3d482f9162e)) (q (w 0xc7432188230b46 0x169c43f81cb05c6 0x5c61ac8189134a 0x17744d980e90f19) (w 0x1b2c31f80051016 0x1e8c448831f0106 0x3a62d181a30ed2 0x1e8c041897b02b1))) (q (q (w 0x1c643c641598ed2 0x10cc65884fd0896 0x280445f863f0396 0x5640d685f51016) (w 0x229c06881e307c6 0x9a40028257001a 0x2e0c33380e904be 0xe7c64e85090a06)) (q (w 0x62444981711a0a 0x1eb40208337093a 0x7042d180430a46 0x57443f81a300fe) (w 0x199c13785408083 0x1fe4af80a50106 0xf2c03f8d0d0009 0x142428188930b4e)))))))) (q (q (q (q (q (q (q (w 0x10427f8b7b0702 0x10c28e85230f5a 0x173a020c1c10b46 0xb5c5d1404384d2) (w 0x1a1c33885e280ff 0x82c35a40e98136 0x566116853304b2 0x150a0aec1290c21)) (q (w 0x8840cf417198b6 0x6761e283848313 0x9a44b281630efd 0xd841ec8c04833f) (w 0xef405d84ad095e 0x23e42ea889b0492 0x18fc32286471066 0x7c44bf40bb879a))) (q (q (w 0x155c2af841a8383 0x157c46288dc8397 0x95e5328cc50c7e 0x24620cec19d1581) (w 0x9961338089115a 0xa8e35586e11959 0xd8608c8b6b14ed 0x1ad21d2c53317d9)) (q (w 0xb0418c8c49058a 0x31c188808087b3 0x31c18881d2818f 0x19cc39240c784fa) (w 0x9f63ed87590f9e 0x9f444280270509 0x140638b95000a 0x31dc19a8c49043e)))) (q (q (q (w 0xde45e783790896 0x8c09d8135058a 0x4a416083d90062 0x31e1608a250632) (w 0x9f419d844b1521 0xa163ac809b13b2 0x1ca43f587830fa9 0x2a442258d090ebe)) (q (w 0xa1403289d90676 0xf6400284f70b62 0x12e409a8129018e 0x19614b83190276) (w 0xb1403284f5179d 0x1bca018c3190062 0x140c2d7406588a6 0x31e243848912c2))) (q (q (w 0xc2406385ab0839 0xb0414a82970b66 0xc64018813b0252 0x19e1d380668063) (w 0xb9a063c22b0bd5 0x1bec25c838b131e 0xa5c1188c930a46 0x4fa142c2c10062)) (q (w 0x24d2173c46314f2 0xd743ee438b894a 0x4e40be89fc874f 0x26420bec031052e) (w 0x294446c85ab0876 0x614251806d0912 0x16ac1c443d98062 0x85c2d0859d05ce))))) (q (q (q (q (w 0xa5425183d91792 0xb040be8031000e 0x5f40188007027e 0x26ba1c4c005052a) (w 0xc24115825d0b62 0xec21ecc2c50062 0x16a41ec806d00c2 0xf7c17389610b56)) (q (w 0x85c13985a10b3a 0xa140038295052e 0xc41608389025a 0x94a030c17d000a) (w 0xc240308c6713f6 0x4b41628295052e 0x14018822b0712 0x144251813e80c3))) (q (q (w 0xe8c1d686fa8457 0x1c2d5859f05ce 0x1c1158aea850b 0x18411f8307050a) (w 0xa54160803102fa 0x24045604031852e 0x26c3ae406199a6 0x305462987dc82fb)) (q (w 0xb061168514850b 0x9c40fa82e907d5 0xb9e0e28326858b 0xe26105838f1841) (w 0x26c42b48ac71461 0x15ec5f48637083a 0xb3461081b3087a 0x2654162805107e2)))) (q (q (q (w 0xc3c1c48313064e 0x209c21741b385da 0x6cc6008c4d0b52 0x6ce176830f058a) (w 0x9f419e81fd1781 0x28ac3e784350136 0x169c2fa84a3117e 0x9c23c85b10352)) (q (w 0x129418780050366 0x34d21d1c2c500a2 0x14439283a30216 0xba40e6873f02d2) (w 0x9c3d384a508f2 0x73618782c5000a 0x204426f81fd185d 0x28ac3e78b8b04fa))) (q (q (w 0x1c1c04484a318a6 0x1f7417481cd0ff2 0x11e402880270e4a 0xb1400281b3094a) (w 0xf5c25b8944839b 0x28ac13e830f039a 0x11e404d84a300a2 0xb1400281b3094a)) (q (w 0x7361628005004e 0x10d213ec3cf0779 0xba622982c5821a 0x1c4c39e80891859) (w 0x32740af872f0dea 0xc41664089835a 0xeb617683f10747 0xec655980ef1001)))))) (q (q (q (q (q (w 0x28a21ebc20d059d 0x16a428c43b18762 0x1c7c52b87b487b3 0x126457843f18ea6) (w 0x106e0e980ce8833 0x67a20ec4511075 0x2dd443244298136 0x10ee297854e885f)) (q (w 0x153a21ec4510955 0xe8c164447984f6 0x7c646281f08593 0xe8e19b83ef167d) (w 0x10ea274c25f1121 0xf2c665443b89f2 0xcec231891689ef 0x7ec17882c889f3))) (q (q (w 0x8ae252822a8a33 0x159e0858a7f0865 0x2162024c1cd0091 0x129454141cd8946) (w 0x173e2988bc48aef 0x276a2f1c4a31011 0x14ac6704611894e 0x47613a811c8c7b)) (q (w 0x15221f2c32d07c9 0x23405d45498016 0x19ce46c8c468177 0x1c4e116853304b1) (w 0xe8a2c2c5850ba5 0x2c48143a38946 0x36609980d88e5f 0x20123b2c0a717a9)))) (q (q (q (w 0x14c53b4793894a 0x26c00247f982de 0x20160918bdc9003 0xa9c20980d50c49) (w 0xb6c31d81470572 0x18cc2f38455021a 0x35646286d70d02 0x104e05481f704a5)) (q (w 0x1b62312c6550da1 0x11542b3480988a2 0x203e56c87588acf 0x1d3a413cbcb0359) (w 0x17b43ac4859929a 0x4645b645ed8ea6 0x30606083dc90bb 0xc9c02482ed0711))) (q (q (w 0x1c321c4c04905da 0x303c31b4881811a 0x22242808a369113 0x239c62585b306f2) (w 0x53c02482ed1842 0xbb41668c2111ce 0x53e02483ad0712 0x53c0138c4d0b4d)) (q (w 0xbb418781b3000a 0x1240d98c230092 0x1261a18060804f 0x53e38e82e30f61) (w 0x2aa0d9c20b1439 0x372176c0090016 0x204c58240dd854a 0x1d8a152c7dd0fc2))))) (q (q (q (q (w 0x13643c6438990b2 0x1ef416c87f2875b 0xb8c41b44d98f36 0x1c7c11b87bc906f) (w 0x22263db87bb0f82 0x22663ac8b190fb9 0x1b763ae86dd0ec5 0x22961dd8ba918a5)) (q (w 0x229e3af826f0ded 0x22b613985b1164d 0x1d7a46bc09b0eb1 0x20c0ac48dd8136) (w 0x6b4471c00511c3 0x246616d82369207 0x183248dcb730e0d 0xb644ac460d8536))) (q (q (w 0x122420b848c926b 0x25162e987b6882f 0x251e1de86a5121d 0x1d722f4c5e90579) (w 0xc524a6c7990232 0x1a2c56c496385ee 0x21fc1e5867a92f7 0x19ee2258a790b4e)) (q (w 0x129427f81191395 0x12642d3839f0796 0x112c33d8339070e 0x2b5c65d467b8856) (w 0x1e24c9c3350672 0x5b431982bd0b7e 0x221c34b830102d6 0x4641e58ad913de)))) (q (q (q (w 0x2ba425284ff0b4e 0x19ec1a183450fda 0x1ebc3b987cb0896 0x12e41c384e480f3) (w 0x128c574846308ce 0x126460f8afc868b 0x14ac4c785230672 0x12272c345148a)) (q (w 0x6d427f867b8d5a 0x9c3df87af094a 0xd0c1f389ca9357 0xf2c4d58ae9192e) (w 0x1fc403c879d0b4e 0x1dcc1a284e51a0a 0xf9203cc44b0f96 0x264049839509c6))) (q (q (w 0x211c258855b19da 0x308c64b8005172e 0x1ea43b4844b15d2 0x23e41e580790b46) (w 0x1a4448a868b118a 0x1e42d180270f42 0x1bc0208314868b 0xe1c293899f0df6)) (q (w 0x112c1a28ad8872b 0x9c1ca84631a0a 0xe542d3898f0f5a 0xd1603c85a3004e) (w 0x21fc086825714cd 0x29e468285a70f5a 0x1e841ca8463131e 0xd1464c80790b46))))))) (q (q (q (q (q (q (w 0xd0c57487aa84af 0x29f43d683cb1396 0x12746018040872b 0x1bec29384628083) (w 0x122420a806f073e 0x1bea1f2c38d090a 0x138e1c385270466 0x341443f810d0729)) (q (w 0x3264225846314f2 0x1e42d18257068a 0x12641f284e284af 0xd1412b85a6868b) (w 0x2b5c00242579846 0xd0c44387ab068b 0x32741e58597067a 0x263c53c87ad10fe))) (q (q (w 0x168c25287510896 0x169c2518d0500f2 0x2c8c333439584ae 0xd4c00488ad07fe) (w 0x276465d84b91326 0xcd419c83870932 0x128c3a885a7072a 0x168c12b85b1094a)) (q (w 0x138a03cc44b00f2 0x1bec4cf806f1846 0x8ca037c3870a4e 0xd4c003802d04b6) (w 0x16841068213179e 0x128c4ec84b909ea 0x149c37d806f0b62 0x8ce03c8335070e)))) (q (q (q (w 0xcf41a18ad7192d 0x96c22980831022 0xbec106821310fe 0x160419d84fd0b42) (w 0x16c41198079130a 0x128c68284a509fe 0xdac23f42578b4e 0x202c34584af0782)) (q (w 0x114c0858cd9110e 0x13fc002805110fe 0x169c2518d05094a 0x157c219425784ae) (w 0x16044b1859e866b 0x10411980790676 0x258a119c4fd04ae 0x8cc2d082570082))) (q (q (w 0x9c00a407980f2 0x14cc002401f803e 0x1e6408687268467 0xc5212bc4b10866) (w 0x239a1a9c2f7093a 0x23641a98c4b06f2 0xf2c3de435380f2 0xf961c68adc872b)) (q (w 0x10ea23fc3cb0f59 0x149451e443b84ea 0xe4c195895a89c7 0x3c424544e58772) (w 0x13cc484455b853a 0xa1449d8b950d2a 0x15140cc80290192 0x40c252848b0456))))) (q (q (q (q (w 0xa6460582cd062a 0x954002855b004e 0x105428285071116 0x84410e84730c6e) (w 0xde42cc821709ea 0x128c00f85b10a3a 0x149c53c85230896 0x15ec1a989851462)) (q (w 0x156c44540c980f2 0x28c41788b8f0a0a 0x1e41a980c91896 0xe545d681968333) (w 0x1a04324831d0f6e 0xf8c25280850866 0x141c12a80050332 0xbdc17885cf171e))) (q (q (w 0x312c1688213041a 0x148c2938a790192 0x128c00f85b11462 0x15ec1a989850896) (w 0x29fc1f840c980f2 0x2140b183e30866 0x6665bd8489090a 0x3ce07980f11115)) (q (w 0xc545c785050331 0x32416882f705e2 0x118c00f8a790896 0x15ec5188527130a) (w 0x18da0ccc35300f2 0x29e4231819913fe 0x149c064857b130a 0x1e61a980791462)))) (q (q (q (w 0x2532064cc1d0fd5 0x66621984310686 0x266a0c5c18b15b1 0xb8c3b141bf837e) (w 0x233400f421d8e2a 0x532115c44b08a2 0x464353414d89c2 0x9ac60e42f78686)) (q (w 0x2bcc3e04353811a 0x240a1bcc7bd0f76 0x26c5b243f199b2 0x98a20ac5b10106) (w 0x1774002447383f2 0x1e3c5d687010a0f 0x7f416445458106 0x166613a8cee8ab7))) (q (q (w 0x25522d3c3cf18dd 0x20c0b481a90206 0x17763a487b102be 0x1e7c50a84a3003d) (w 0x1d243d881690bba 0x1d243d8815f1002 0x242518bda8bbb 0x248409783d68c6f)) (q (w 0x44e0898cb487af 0x231445885590865 0x1a9e25b86ba8ccf 0xf3404583170bed) (w 0x10644c7431796e6 0x20c56887a09003 0x240e22f8c0c90ff 0x184c15d8c8b10fd)))))) (q (q (q (q (q (w 0x21fe08485fb0c66 0x164c26f89030729 0x21fc34b86e1095e 0x24cc3c787c108be) (w 0x22141ca487f8e3e 0x1b842c984df1207 0x1042484c3c108be 0x5c047836586ca)) (q (w 0x6a40a481470576 0x17ec2f386330c26 0x12bc25583971212 0x117c3b587b30f72) (w 0x7436840178212 0x34c15c89270aea 0x179c31988230c26 0x5c34b868f0bf6))) (q (q (w 0x1ecc084887f000a 0x1f0438f845f0ed6 0x2a3200bc9330f1e 0x26944a2401d8242) (w 0x16ac15f88d91906 0x129c09c8577061a 0xafe43a806d0056 0x129c0db82ef1405)) (q (w 0x4e43518a35059a 0x1ac15f441190ea 0x232215fc41110ea 0xac15f800d041a) (w 0x190215fc8750822 0xefc3de8bc30a46 0x1e143e044119752 0x1a2c255843d0896)))) (q (q (q (w 0x2284380841111f2 0x2a6c45745758856 0x1906252897307ee 0x13745bb824f0159) (w 0x14c44a484b700d6 0x190619e86411786 0x20c3208a490779 0x1edc38083cd091e)) (q (w 0x19041c088a08c83 0x1edc24780830e02 0x21cc4de85708c83 0x1ef41408a4690ff) (w 0x2d243da84511386 0x1a944ab48a181da 0x2d22208c7b50822 0x1eec20886a5923e))) (q (q (w 0x1e3c2b884b3096e 0x1f0446c88a107ae 0x12341c0887f00f2 0x34457800507fa) (w 0x1904050809d014a 0x1edc252848f0106 0x104629884dc87af 0x1e3c3e08a2900f1)) (q (w 0x24ec1e78353029a 0x2914320c7010f7a 0xb405084110f76 0x3400280290056) (w 0xf5c24383fd1776 0x10463da84a50106 0xf5c24385630d85 0x12dc3dd8641094a))))) (q (q (q (q (w 0xa400380830822 0x1ed405080a9000a 0x19062988bc08823 0x2fac352487f8f76) (w 0x12941fb8a9b115e 0x1b41eb84888d4b 0xf5c24348a1894a 0x1044450800d07fa)) (q (w 0x2782208c6a5094a 0xe043db83cd116e 0x22863e087010f6a 0x24ec1e7814d10fd) (w 0x2284242885f0f7a 0x1438087c107ae 0xb405480a100f2 0x104445781810056))) (q (q (w 0x20c25286a50f6a 0x112c3fb87b487af 0x17dc33689d1172e 0x128c12144118356) (w 0x112c0728cf68487 0x123c21e84ab0f82 0x1e2072c48d090a 0x11443c787c11316)) (q (w 0x3941f184b106c2 0x275c1c0871f00a2 0x1c0405180051946 0x19b43458411079a) (w 0x17d42fb880b117e 0x1d4c01480830356 0x2f0c3dd87b507ae 0xac01686410486)))) (q (q (q (w 0xe1434e84b081cb 0x3092043c665010e 0x19ac45f84b100f2 0x5b404383c3172e) (w 0x1e3c4c587a11636 0x1dac3d987b906c2 0x6b421684aa810f 0x19c447c85fb0d16)) (q (w 0x121c1c0848f077e 0x1c0234ec3e3091a 0xc5c03c80511306 0x114c21687c10e3e) (w 0x2f345cb442d88a2 0x1440518701079a 0x1a7421688110e3e 0x20c0728163010e))) (q (q (w 0xf5c3a98029001e 0x90c5e187bb0f6a 0x1edc015802d0c82 0x396034814a810f) (w 0x78a0a5c873161d 0x32072c08701ca 0x21c07283fd1082 0x19b41c88b9681cb)) (q (w 0x57c36a85f7070a 0x45c2e0866502d2 0x1ecc0b48c110222 0x45e39c87530ed6) (w 0x26341c8c3610f1d 0xf8c5e181170f42 0x134035806d091a 0x10ac1eb87530106))))))))) (q (q (q (q (q (q (q (q (w 0x2362026c0e50986 0x123c1c087b70aea 0x341fe8487091a 0x1360438083009a) (w 0x123c3db843d0f81 0xe043458b2f00f2 0x1e840af86d51016 0x10ac3a980831786)) (q (w 0x60c00687390986 0x1340b18069001a 0x1361eb808701ca 0xe5402883ab0e01) (w 0x104438f83c1079a 0x2f0c3db816913ae 0x240a072c42b0986 0x131c5cb84df0782))) (q (q (w 0x17dc25a89750cda 0x180437186590bea 0x2f0c3b587b30c06 0x1ce4072842b0986) (w 0xf5c3a985510106 0x21c02683570f6e 0x65a026c42b0986 0x1ef41b583c107ce)) (q (w 0x1e43e084510dde 0x1544041889305fa 0x2f0c3db876b0f66 0x136026842b0986) (w 0x25045df81f90165 0x1343dd8531096e 0x1361eb80870856 0x3407686a71691)))) (q (q (q (w 0x14c425b894116aa 0x39602687b5010e 0x1a400680eb16a1 0x1ed41fb84a3010e) (w 0x1b62072c0e5009a 0x1f0449987b708be 0x1c7c2b780790ae6 0x745a6814b07d2)) (q (w 0x1b424780b3001a 0x3945a48973090e 0x1343da84a307ee 0xcea026c08707ae) (w 0x210a072cb291826 0x32941fb83dd168e 0x65e0138c0a822f 0x10c21abc1d310ed))) (q (q (w 0x2bb43ed43ab88a2 0xb321ebc7d30fde 0x287c39243dd8436 0x1046134824087d3) (w 0x10c2216c69914bd 0xcf41744575918a 0x2ddc1028cd68d3b 0x81c31782cc8d4b)) (q (w 0x121c2d58aac840f 0x13ba317c3f70946 0x49c436429d853a 0x1b8e47d8a0e89df) (w 0x5d425d8bb70d69 0x93463e83bc82eb 0x16dc3f0424d8106 0xfb225dc7950e4a))))) (q (q (q (q (w 0x1fb22dbc6d10cc6 0xb6c465466395d2 0x1f5a420c10913be 0xf4431248438232) (w 0x12ac257840f07a6 0x321e9c45f124e 0x14c4619440f8c0a 0x316c12386258a3a)) (q (w 0x21b63fa826b17e6 0x21b443fca450fe1 0x208c4f085930702 0x1a2c34788d111f2) (w 0x117c16d84af0d2e 0x1c3c433887d0e56 0x9c3ce81c7038a 0x1e43fa84a50f12))) (q (q (w 0x5fc0e8486d861e 0x24a460c800d0df6 0x1294020860505ea 0x21fc48c866283a3) (w 0x21b426b81d10e56 0x1e7425280790fea 0x219a0e8c30f004e 0x12bc3f883c1198e)) (q (w 0x1a2c3fa845f110e 0x424309880b00f2 0x135e04d80270f3a 0x1acc1928867095d) (w 0x1ace03c82f50e66 0xf8422b8ad30cc5 0x1acc3f883cb15b2 0x202c48a868b13f2)))) (q (q (q (w 0x1fd43a3815f0bee 0x1f9c3e580790082 0x1cac02886638f5e 0x7443b0809b09ae) (w 0x7463ef8789061e 0x1efc17184250f11 0x1b0a212c45f03a2 0x2c5c26bc48f1032)) (q (w 0xb8c22f84250fe2 0x10960e887bf0e56 0x1f5c2528cd90ec1 0x1e242958a990b66) (w 0x20662e186028d67 0x17ec3598caf0fe1 0x1e2425586970c92 0x1e22359c1d10f7e))) (q (q (w 0x21fc0e887bf195e 0xf442d2486d8c92 0x1a5c2568a450fe2 0x11743eb84a310da) (w 0xbf435984591836 0x1cac3f387cb00f2 0x20621e8c4250fea 0x7941078d0d0472)) (q (w 0x1dcc16882dd0592 0x9a403c82fd0fce 0x1ace3c481d10f7e 0x226c56c844b0e31) (w 0x21942e3864709be 0x1e240e887bf04d2 0x1932359c6b30796 0x2f3c1e081e516d2)))))) (q (q (q (q (q (w 0x1a2c19e84ed095e 0x1e0c40588110fda 0x114c0858cd90136 0x2a6425287d70ec2) (w 0x1acc3f88a450a56 0x340c3f6464d8f12 0x22f403f81e904be 0x128c3b080850136)) (q (w 0x1e7416b8789094a 0x7443df872b0c9a 0x1ace21287f5148a 0xe6422c845d0b49) (w 0x1f9c3e58ced15b2 0x226c3c481d10f7e 0x29943228647122a 0x19343ce86b30fe2))) (q (q (w 0x1fd41e8807905fa 0x1efc3958789084a 0x129452243d183a2 0xf461e887de884b) (w 0xf2c021848f01d1 0x9a41e880510fbe 0x10e3c481d10f7e 0x3a61a184510869)) (q (w 0x116629589cd07a1 0x292a021c0430fe2 0x12342438381091e 0x1a2c69f848488bb) (w 0x6ac362880b0702 0x103a2d2c45d02c6 0x1440e18a810c46 0x10e021876107a2)))) (q (q (q (w 0x103e021845907bd 0x10241b380bb1591 0x22e42a189990732 0xdac3f883d50d2a) (w 0x191432389151136 0x10c3878267063e 0x5143c487e70f96 0x7443df87df07a2)) (q (w 0x162c2754043881e 0x308c02140bb86ce 0x7465a68b0e828b 0x1ad21ccc31f0f7d) (w 0xaea1e8c02f0052 0x2b643ef440f85b6 0x97c13c839888b3 0xb1622a82c48733))) (q (q (w 0xa4410080d10019 0xc7418282d90f3a 0x132435586490b96 0x29cc13686a1096a) (w 0x79402187e70ee6 0xe661cc804288ab 0x63461480c1064d 0x10c297805516f2)) (q (w 0x1b143b040c1948e 0x10428984a50702 0x13c418a80830972 0x304021852f1852) (w 0x148c5bc80550782 0x9d4060c0790832 0x51220cc2fd0086 0x2662275c79d036a))))) (q (q (q (q (w 0x191c251889b064a 0x1f7c18a831f0082 0x1c3c3df825f0fe2 0xbf403c804304e6) (w 0x144e02182710832 0xb2a2c5c0790fe9 0xbf403c45cb85e6 0x285454c87d68c9b)) (q (w 0x1d82359c0430a66 0x10c29986b3188a 0x17cc31c83048d67 0xc1602184eb0d66) (w 0x34412d80a30019 0x9b414884550e1e 0xc7418f82df04de 0x316c3f685130fce))) (q (q (w 0x10643f8864d0fea 0x12e40a98533060a 0x10c3ce80270f7e 0x11561928ad88523) (w 0xb8c3958c630fbe 0x9c3df87f505a2 0x29cc5bf817089d7 0x102c15385790da6)) (q (w 0x226c27585930b1e 0x19143238823122a 0x9c3df82910c86 0xbf43f387730f3a) (w 0x1fc432687f518b6 0xa4618282870832 0x286c1e2835b0665 0x189c53984b502e2)))) (q (q (q (w 0x102c36686cf0da6 0x24542c9858f0c56 0x190c32288071046 0x1dcc16c831d0c7e) (w 0x316c3f687e70f96 0x17c35f41718fea 0xf1428f83830a76 0x16d432a808300ee)) (q (w 0x7b41a085db04b6 0x12d42648a1b03ca 0x1b4436686cf0c4e 0x25d42c7862b0816) (w 0x1f9c3e587731046 0x64202fc0430a66 0x14ec5698747073a 0x195425183c50082))) (q (q (w 0x1f2c1a183410fae 0x1de2f786c10fce 0x2cf41998363159d 0x189c25a80771436) (w 0x1b4436686cf0cbe 0x1f2c2c7862b0816 0x2f8203bc66b0fce 0x6a4041876104fa)) (q (w 0x132c0f282b504b6 0x13dc3ef41918086 0x1a3c3fa87e70f96 0x19ac0c883410d82) (w 0xc1402185330bea 0x1fc4289864d18b6 0x63a0f6c7ed0832 0x1d1c0f68409081a))))))) (q (q (q (q (q (q (w 0xd0c3eb84a30082 0x1dc36b88070322 0x17c2fa866b0bde 0x1fd43f6851305fa) (w 0x10643f8864d18b6 0xa2c14480430a66 0x226c22c405f860a 0x316c02f85930dbe)) (q (w 0x10643f8864d0fea 0x128c045866280bf 0x1c3c4f287df0ec2 0xc9c39581cf038a) (w 0x17c16882db0562 0xbf414481710f7e 0x1fd428984190fe2 0x17e14883050c9a))) (q (q (w 0x6d425188430f39 0x80c02f40778086 0x2854041879d04b6 0x17e28980430356) (w 0x202c345807908a9 0x1f7c2d8842b00be 0x293c3d784190fe2 0x17e0218221045a)) (q (w 0x298a0b8cc950085 0x646021818f8796 0x5c60c881710fe1 0x6462d88bc70085) (w 0x168420a85470fe1 0xe0422586d5108e 0x146c16087f513ea 0x1fb425c80e90686)))) (q (q (q (w 0x22fc336819102e2 0x1e740d485f50bee 0x16c402181b500ee 0x5c6527805f0fbe) (w 0x7b656c84510b15 0x6ac53080830bb1 0xe6406042898086 0x306144880b0c7e)) (q (w 0x1a5c2fd80770351 0x3040f687f08513 0x5c425187d70512 0x1eba02fc7df00be) (w 0xaf41438301161e 0x6d42fa879d0b8a 0x20c0f28077035a 0x16c4021825904aa))) (q (q (w 0x1fd2060c05f02c6 0x8b431f80790c2a 0x6b41f5880b0f3a 0x5c60218083049e) (w 0x1e418089350fe9 0x6d4389879d0f5e 0x1efc06081710086 0x1dc02f81c913e2)) (q (w 0x26e41808a168183 0x8345e3825b0106 0xb4403b82ef0f3a 0x17c2d880430182) (w 0x8b40c840c18e1e 0x17c0b487af0086 0xa1c5fe81ac82e3 0x8b4587808304aa))))) (q (q (q (q (w 0x1e7408c81918e26 0x58c456800d1226 0x1f5c2d880430936 0x17c0b487af0946) (w 0x1c3c060874702e2 0xe14226894a8183 0x12bc02d839302e3 0x19b434583bb095a)) (q (w 0x22c5b985f71016 0x1dc3eb88671682 0x1f2c06080b50946 0x16e3ef805f0fce) (w 0x12bc027839b02e1 0x1a2c05c83bb095a 0x17dc40585d50cda 0x13e1e6808b16e6))) (q (q (w 0x2d0402782730e1d 0x1f2c25180770fae 0x1f7c02f80430fce 0x16e02d804f84be) (w 0x2c3a05ac6570f5d 0xb5c4ac8079050e 0x10c633879d0212 0x16c395805f02c6)) (q (w 0xf4c15c404f809e 0x208c44d87f10f3a 0x135c0da80771162 0x117c31f86430c8e) (w 0x1fd46648b1705c6 0x10c3f387cb009e 0x10e02d872b0fbe 0x1efc18783130169)))) (q (q (q (w 0x3192021c05f0086 0x16c408e8c9509e2 0x9e4173404f84ea 0x10c252876080b7) (w 0x41c24043828a 0x192c32e83490032 0x124c569862112b6 0x12bc25689f908ae)) (q (w 0x191c47c89151136 0x61e5863f0c8a 0xafa00cc6770ba1 0x320202fc027177a) (w 0x84c12a407792d6 0x2d611682030a6a 0xf3c5b9890114c5 0x40c006809f0e02))) (q (q (w 0x1d4c05a8b5b1892 0x80c35a82951776 0x9c1168c950f7a 0x93203bc22d00ee) (w 0xd1a05acb9909be 0x80c2e782170436 0x9c3bd80770ac2 0x2e613a834680ef)) (q (w 0x6a2060c53101c1 0x260415e40e18ff2 0x47612486170b8a 0x10a0a2c6410085) (w 0x2d540214171971e 0x7b604586fc836b 0xef210dc08b0e21 0x215452a424d8ce2)))))) (q (q (q (q (q (w 0xd4c3ee424f8b22 0x1e043ed87950e0e 0x138425d4289850a 0x1f845cd87db0fba) (w 0x1ca4086879a8523 0xd0c1e689ca854f 0x12bc333868a8563 0x23406442b59072)) (q (w 0x6f2064c79b0e1a 0x10a173c4a716a2 0x7fc00643058ae2 0xd1e44580428667) (w 0x46a1a4c283166d 0xf3c1a9411b88c6 0x245433680b486a7 0x6cc08181ad0bee))) (q (q (w 0x20c06387f3079e 0x1d8c04f871104be 0x25cc3ec40b5814e 0x1fcc5c180c78232) (w 0x9c413a87110f82 0x97412a809f00da 0x26343cf87650ec6 0x31c4678b72813f)) (q (w 0x1d943b1830d050e 0x96403681e50f3e 0x2634105849b0e22 0x1fca04fc533013e) (w 0x94c5dc80a31006 0x2d243ec40c784be 0xa4448811906b7 0x7dc12980c70106)))) (q (q (q (w 0xd6a129c98d0f3e 0x86c0d68a770206 0xc7c31f8bf91016 0x1e7c3b1825304be) (w 0x94e18787c1131a 0x25621adc2710825 0x6f440281031266 0x1f04054895f0b62)) (q (w 0x21cc129835b0f3e 0x26341868287013e 0x1a5428e8514813f 0x2a540518711079e) (w 0x1f042f580c70fe6 0x12e415080270402 0x642063c009013e 0x2ac3ec811904e6))) (q (q (w 0xe2c2f181590ec6 0x12e428a85330b5a 0xa543cf80f5013e 0x12e40a980c7001a) (w 0xa8204fc30d013e 0x2ac17683d116b6 0x129422e87e0818f 0xc34063817516de)) (q (w 0x14cc5e381590106 0xf3c0fc82170b9e 0x9cc3888c950fe6 0x31e116809f1672) (w 0x173c06380b50161 0x56459c81f9042e 0x1f0204fc22d013e 0x29ec12f82711542))))) (q (q (q (q (w 0x14cc041876305da 0x2c6116809f02c6 0x2aea05ac0a91779 0x2d403480b10146) (w 0x2b9402140b1813e 0x31e31b8042816b 0x6946358b411a79 0x17ec5ff4175812e)) (q (w 0x2b64002869704b6 0x64608c85b1110e 0x22a2129c277150d 0x286c3d542718b62) (w 0xbbc1b842778f5a 0x2340e386fe86b7 0x289c3b143638d96 0xe0e1fb804286e3))) (q (q (w 0x10a1ccc56d0085 0x15bc021439b8ad6 0xf1625b8042873b 0x10a1e9c5510b05) (w 0x15a402143eb90e6 0x102e2b1804287ef 0x10a150c5510541 0x15fc021440d8af6)) (q (w 0xfce1f980428827 0x10a1ffc55107fd 0xfec02143fd87fa 0xa5e14b804287f7) (w 0x10a14fc551053d 0xa64021429b8536 0x10664b980428533 0x12e222ac55112c1)))) (q (q (q (w 0x268402144598aa2 0x12de2f880428937 0x10a25cca310085 0x284c02144bb9316) (w 0x135e55880428997 0x10a275c7f70085 0x15441cf44f19412 0x13de42f8042873f)) (q (w 0x2bc2289c5510f0d 0xd3c02145158aa2 0x146e5578042869f 0x26ea28fcb570085) (w 0x2e24021453b8aa2 0x158659a80428a8f 0x10a2b1c8cd0085 0x31d40214569955a))) (q (q (w 0x15b635c80428ad7 0x10a2b7ccc30085 0x1cc0214571969e 0x15e651b804280e7) (w 0x10a211c4230085 0x2d24021457b994a 0x160e2a886fa8aff 0x10a2c5c8e70085)) (q (w 0x2524021458f8bbe 0x17563fd80428ba3 0x10a01cc0390085 0x154444744a18942) (w 0x176e4db80428bb3 0x17822efcc4d0085 0x28a402145e18aa2 0x14f629e80428bd7)))))))) (q (q (q (q (q (q (w 0x1e2a27fc55109fd 0x1cbc02145ef8aa2 0xc962a883248be3 0x10a2f9c5510ff9) (w 0x73402146278d76 0x18ae44f8042839b 0x10a31bc8250085 0xe3c0214639938e)) (q (w 0x19064c68042871f 0x10a325c8ff0085 0x15442a445cf8b9e 0x12e2a8804a8a93) (w 0x10a326c55110c5 0x154420b43b18762 0x1be2a8806e882f 0x10a079c0f30085))) (q (q (w 0x2a2402146578f0a 0x1062a880408cbb 0x10a115c22b0085 0x183402143e587ca) (w 0x197e35380428c1b 0x10a072c0e50085 0xa74021404d809a 0x52e0a58042853b)) (q (w 0x10a331cacd0085 0x45c0214695933a 0x1a9e2a88b6e822f 0x2002317c62f0085) (w 0x21c02145518aa2 0x90e1218042810f 0x1c02021c0c10085 0x8e443040c19a36)))) (q (q (q (w 0x10e41bd80348d67 0x2f7a01ac8f108ea 0x40221cc4a70302 0x3dc0a884210336) (w 0x2f945eb40f78886 0x3da080c5b304a2 0x4c45b0829b07f6 0x10e408040f7894e)) (q (w 0x6042538131037a 0x1d92080c439001a 0xd2a080c1010a66 0x257a0a8c17b07f2) (w 0x29e29980a7045e 0x11920cdc8cf035d 0x126423142518796 0x1e3c499831c8537))) (q (q (w 0x192446c8469061e 0x112c24784ab0d2e 0xc3c3c743fb8f2a 0xa6e14d83fa8843) (w 0x1e521fdc8ef1061 0x154418e879b0002 0x1e7c21587910f2e 0x1e3c1fd8b0b0e6a)) (q (w 0x23bc23143fb861e 0x128c28943fb87f6 0x2cb223ac4630873 0x112c418871b143e) (w 0x1e6a35cc78f0f3e 0x1e3c35c85150b1a 0x2aac3cc8795061e 0xfec00284750f3e))))) (q (q (q (q (w 0xa6e15b844b0536 0x29ba1fdc30f056d 0x14ac57e44758536 0x123c3cd8475131e) (w 0x2b6422584af0782 0xcfc69e44758896 0xb7c04185c30dde 0x14cc18e822d04b2)) (q (w 0x97c134826d000a 0x1e7c537879b063e 0x112c3c887670f2e 0x9b6187878f002a) (w 0x2ce40418b970f31 0x14299822d04b2 0xc7c12cc25f04d2 0x307c1cf433f8796))) (q (q (w 0x138c2928339070e 0x9b419f879b131e 0x168c3c6830f0f1e 0x1a5c345864911f2) (w 0x123c14d801508ea 0x112c4cb426d8e6a 0x263c3cd83cb04b2 0xadc255868b11f2)) (q (w 0x1e3c225829b002a 0xe7a12cc26d07f6 0xce619c83870932 0x96219fc29b04b2) (w 0x1c6a12cc2b711de 0x964002805119b2 0x1a5c2fd833f1a8e 0xa6c00a844b0956)))) (q (q (q (w 0x273a12cc79504da 0xf6a136ccd908a6 0x15ec1d0865d131e 0x58c34f429b839a) (w 0xe7e251843e867f 0x8f21d0caa51545 0x2f3c1bc423d85b2 0x23e435e83dd0a32)) (q (w 0xafc20b83810776 0x20c25d81970302 0x24ec015802d0052 0xf3c5dd877b0a6e) (w 0x75a15fc0a10e02 0xe045bd841710d6 0x1934110899f193e 0x21c2528181036e))) (q (q (w 0x24ec01680290106 0xf3c5dd877b0a6e 0xb615f80a10e02 0x65c02f85f30c81) (w 0x19342e84087977a 0x21c5de806b00da 0xb4006806d00d6 0x1f0215fcbbb0ef6)) (q (w 0xc343268b530c72 0x47425384e10206 0xd4c0f487b51602 0x21c3c782bf0f76) (w 0x1b403587011276 0xb40068bbd013a 0x20c29b8bbb0ef6 0x12cc2b98568805b)))))) (q (q (q (q (w 0xcf43cc8a1b1076 0xa72035c4eb0c56 0x15cc1ce830f01da 0x1e640f089331076) (w 0x1e6c03580e51062 0x12641c189790882 0x1a2c40388d9092e 0x123c255868f1046)) (q (w 0x101c258406b8f3e 0x1b646283cb0982 0x6d431380ed0afd 0xc240da40878a3e) (w 0xe0c2518087090e 0x1a5c2228978823b 0x112c3ca84ab0932 0x6042b0874f0ac6))) (q (q (w 0x21c1c184a3030a 0x4743178163091e 0x11941e58b2c823b 0x112419e83870f2a) (w 0x7341c083830946 0x2cb20dac5630896 0x112c0e6838715b2 0x202c34587950ac6)) (q (w 0x40c09b874f0352 0xe0c2438163036a 0x107c48e41b58946 0x112434a839d06da) (w 0x6d400680eb01e2 0x128c0e6848700e2 0x6d646c80718706 0x119c225806b0f29)))) (q (q (w 0x1ae2518071036a 0x1e520dac9d51869 0x202c34588850476 0x1e343a7873513aa) (w 0x344c4817f07ca 0x158c038848f01d6 0x1b8c60b86950206 0x128c035811d078a)) (w 0x17045c2411d8706 0x12ac1e180970122 0x19b434583b9077e 0xf0c5f71016))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,794794079396672052970954178589),(2,1425454),(10,14362787926),(11,614076294640189571752417296415),(12,123323051687096784127180818),(13,124836680609126723541549087),(14,118207768879242),(15,14362820694),(16,8560262142083443318919),(19,1581239),(22,58035339139938382456430656),(24,1121499123834839191),(26,41210571101595367365678629146781139079),(27,12483190880),(28,1099002566376079474),(32,122058274218099),(33,1040449172807925874),(36,3800421133036833464342),(37,1121512319182119027),(38,105562713768000),(39,1085494518756327599),(40,14966702233),(42,16174940336),(45,8892199939422901493913),(47,7932942225441410826304),(48,333304858486759446),(49,126456320385126),(50,5608458770086332391440),(51,13624377485),(53,977399328854130742),(54,68623768606604394096035633998932230178),(55,122059549524083),(56,990910127736242230),(57,118208976740466),(58,1080966727188471920),(59,127005874454574),(60,2039994),(61,74962256289212361784475745),(62,105565599457344),(63,2398324453952106733582),(66,963870386419859479),(67,1017931725769457778),(68,47524241745527376853886844540404621326),(79,1116995523670392952),(83,11745353867),(87,95668115996815),(88,1116995523670302840),(90,842266599142613106),(91,614066017368594650819365044254),(92,1085494516138827951),(93,277330306792439746886575341625),(96,9150449851753615007760),(97,136904701329591),(99,1035946121862733938),(100,4868347812305910135883642096189487),(101,6493974569610265067601),(105,86448526675474818955157523),(106,103669853657478479611355161),(108,1035949974515802259),(110,282270278373169389826809610246),(111,132506319282351),(112,389297484450790414671770269821276755476486),(113,828762948696744074),(114,127008157302898),(116,12618117938603604238358),(121,136899600736370),(123,7932942212246935855218),(125,1433759),(127,534854175943384603354314457224),(128,118210050777247),(131,1012654900665982928595003260938),(137,11437373171306787553299),(139,999917328803168370),(141,136903627735224),(142,968373985845592118),(160,963870386017198219),(161,16175038581),(162,127006881923186),(165,6899870498173819601010),(166,36574175471421786637598734),(167,9150422813657874776121),(168,1040449722094108819),(169,15168037003),(170,8006751720834031911056),(171,999917328266371207),(172,12550791310),(174,100615582834826),(175,1288061931101593614),(183,163425615864559321056148537350),(184,136904365752434),(186,16617317571326146502109417614034034703),(190,1035914782559297551),(196,6309002671831384277006),(197,4169428084752198066258),(198,16174751919),(199,12323465468970579927137),(200,4523413146682741873462318842961951),(203,122607827943471),(204,103371643899066700337438802),(205,16624574865262352122691598),(206,827043686792081221253765259274),(207,56523849616816649693028366),(208,1099000369634435226),(211,31133086873863885886242833),(217,12282372246),(218,86446350383014137011888150),(220,1072112596985051201050039861270),(223,87421711753358),(224,7627032798534148470356282938957846),(229,4464630027627306311705),(230,120960709116018),(232,6899870498174692049030),(234,67102836166825372690341910),(238,130872972157190267312922638),(240,390660774542806202393516392310616478654482),(241,122059884830874),(245,132506319282315),(246,819734300642762767),(247,1324087980348203014),(248,15237537589268316872726),(249,131953878524016),(259,8781690634856765243527),(263,292760367212609574),(266,6899906538516784431238),(269,1116971880478400527),(270,9150296712868308394014),(273,132505379938449),(274,1117024663345430617),(275,1585320400987488281),(276,1342104577746755594),(277,6862796847897752903769),(281,1957934),(283,4464621029226963206169),(286,544999333566095415),(288,4169432588351825379376),(289,118207097659506),(290,11142342363015744405542),(294,237499880882190),(295,299616551602849651702133833759),(296,508960090112999494),(297,9187347839653445312657),(299,103371643899063401802555474),(300,977381185167450166),(305,8523413698179507806374),(306,2398328957002448101393),(310,3579060207450853728281),(312,8523400165387843002538),(315,886437612163849164542370693178),(318,1504264402646474766),(322,16107307089),(324,72544035498902456233623639),(328,614090803521047506708350033967),(329,11289920815357093109778),(331,102816619585650),(332,100617327632498),(333,120960709173362),(334,8154406738768166010994),(335,102266796662899),(336,100067571810419),(337,130568453148416927244681254),(338,931005871798895162593184219232),(339,8855256894083166822423),(340,136354273886236),(341,508942495175196686),(342,15200639565083328266260),(344,3800466176732372844561),(346,2454456317570585903229726376779798),(347,102266796138550),(352,129757540212911),(354,12618117929805699014681),(355,96768768483467),(356,1121499123901980838),(368,8781690634857973473415),(370,22482001968),(371,8486470663285670887574),(372,12618009843414642122777),(373,118209782145162),(374,86871284777103),(379,31435871731103500308176927),(380,9150422813660022513722),(386,124258908258418),(395,3800466176178858934289),(396,842273747645841542),(401,136351925076083),(402,1117010367815245913),(409,127004801384586),(410,12618090908758831423510),(412,122060153659507),(415,120959835725851),(418,136904701427758),(419,136903291977842),(420,1085473625417703569),(421,1040449725516693654),(423,15503769714),(425,4169428079252425007121),(426,128108541304966),(427,34564065977383691047795050085079924872),(429,1085490118025142425),(430,8855401009271242760281),(431,14898421775),(432,3210102802481504575502),(433,7121280970497156571151),(434,136128400686889749762659555718424179056646),(436,1117010367815032890),(437,1974480),(439,4169256925423617753102),(440,9150296712870456139806),(443,10551929455767118389273),(446,1598832846787936290),(447,1085495615113519274),(449,14430134386),(450,181424519471114),(452,9150449851754554531870),(453,120960373448863),(455,16711557234),(456,475423984420481293670821388302),(458,1080969470195408960),(460,134155586650226),(461,134155586912370),(462,134154512908402),(463,118761685926086),(464,8892402629997194133705),(465,14430150810),(466,124258371461295),(467,1080981568514555993),(468,14832836817),(469,12618117935304398225478),(470,9150449853955188408377),(471,100615582793866),(472,1076463127560872050),(475,1071983720075436198),(482,15504007282),(484,70124486651089690659840030),(488,102816082485383),(489,136355885252723),(491,12987624847057311547472),(492,134705342660778),(495,16107839632),(496,193521630584924),(498,118208037216370),(499,2312449739784081361135498709712919),(500,376370346118227030304310698031),(501,842271545871089778),(502,1522279351851835410),(504,10552379831123018194966),(505,14295916658),(507,124808731189362),(510,14161174642),(511,963886882650996851),(517,134705409843314),(518,16712114290),(519,11437526291493953937430),(520,34155991763778153507987503),(521,16443416690),(522,1004399485335625743),(523,8191318250108308570227),(524,118211057238130),(525,4219216619733198971022679922016392),(526,113643491678320666228826199),(528,102816551534646),(529,128107534303346),(530,1974431),(531,31131869222130632009891854),(532,6899883986427813683231),(534,7895891077219287048217),(535,34154552733074675485499430),(540,118211258835059),(541,136905372598447),(542,1585333595798208599),(544,1085489570417098953),(554,1103499570611110003),(556,15436898419),(558,8191300209317694275598),(560,292766414593712159),(561,136903762043084),(562,436897547735875654),(566,1035914781552861214),(568,87421510402190),(569,1040455773703553199),(571,680079281082327054),(572,8892402627796626956433),(575,1080966171660525626),(589,1017935575871864946),(591,14832697501),(592,8523400182430742659186),(596,87971601793166),(600,1540287703315832914),(602,23757471843),(603,842273745968128114),(604,136905037152370),(613,15839436914),(615,4169401060402902851606),(616,1540347076943732806),(618,4827785482278861670450123736801302),(619,129757875880050),(620,9150666030035837517881),(626,100948995705517228201410630),(627,292764764185247766),(628,797172870253035534),(629,118761685827698),(631,8191322748760469225625),(632,136903762042994),(633,1080990361923018823),(635,1085488470636970098),(636,75263823593769874975285383),(637,4169432588351825109009),(639,102265185525790),(643,1071957326360068142),(649,122059549532275),(652,136901748514951),(653,999920074092601458),(656,4021809089018348453932),(660,13208337187767973240879),(668,86744892178375571109584952),(669,6863013045421294633075),(670,124257096065138),(671,12987624852550708895836),(672,4169450593403546238990),(674,71938170528398669483474959),(675,999911280885317746),(676,842273196547858547),(680,136355616858227),(681,113643491624268673533354039),(684,93696068076206599713513494),(685,1121523313359126711),(688,1017916329385050226),(689,118761685311602),(690,136905574195431),(691,36573216146142265327476761),(693,842274297670066290),(694,842274297670320242),(695,1098993770350174322),(696,8338874179505261527154),(698,1860035030454779974),(699,120959836577951),(700,136905036988530),(702,1612345298024849446),(703,118207835979890),(705,129755929460851),(706,8486502173637977514081),(707,157784281112601),(709,136903694680178),(711,136904701296754),(714,136905372188702),(715,3579060207452397232153),(716,16175128751),(717,75264635318068610969821394),(722,8191300177980471631886),(723,1657386792527601681),(730,14351864145614343323654),(731,4317051569790614134802),(732,14647012050793696149510),(733,1747451634491162658),(734,963872582959571002),(735,14942159955973048975366),(736,15089733908562725388294),(738,3449143),(739,4169432579004432842800),(740,3514655),(741,1121496924475826326),(742,20334518328),(743,127558852329586),(744,127007150391410),(745,9150621010532305518689),(746,999920076105867378),(747,9150404801458388541468),(748,9150688564528863690867),(749,134155922456690),(750,86447346691911527884062751),(751,136901547057266),(752,837770698043023475),(753,120960708993171),(754,3514649),(755,3547417),(756,26297162157928486757777430),(757,102816619348082),(758,58034269057615630889844766),(759,7932924206644854841459),(760,8781618549774399660146),(764,1116998272918749241),(765,3547423),(766,91280983642259673844105254),(767,26576044090),(768,26844479546),(769,27381350458),(770,87971601784979),(771,72539681625894416395173932),(772,106114617442457),(774,134152969150578),(775,3186987),(776,968361341327909006),(777,1288059732078305294),(778,175929981149239),(780,3481903),(782,34155991687194967395319822),(783,3186995),(784,14315123807345938333762),(785,87971601719435),(786,127007149891627),(788,1589801458478759958),(790,8523224525001234464906),(793,3547447),(794,12886425629),(795,1042382087290659613793833115686),(796,1121512317907263602),(797,13872496542762075086873),(798,16174915754),(800,842273747041992818),(804,3547457),(805,136904768684146),(806,6899902032168378056819),(807,102264246001680),(808,14647165200672710262850),(809,3252579),(810,14942313105852063088706),(811,16711876722),(812,3285347),(813,213864340357195),(814,120960776331378),(815,127003996086386),(817,102816619257970),(819,1022573837773095336522956595222),(820,15168282811),(822,3481935),(823,3514703),(825,8191300234605320462350),(826,14161469587),(828,122059347435603),(829,783688461931995167),(831,3514711),(833,193528878473313),(835,29058670640),(836,1445717610041311280),(838,16175014089),(841,1116971880478531599),(842,999917878961684594),(844,117657945710681),(845,130881457249631660283256854),(846,12618469216075332902937),(849,842273746773524627),(850,1071983720075223175),(851,116010692010099),(854,508942495980576799),(855,120960373178443),(857,91277921235013572783104045),(858,102816082608270),(859,4464548965584940310583),(865,16376537308),(866,360328654200455182),(869,837756396002205711),(874,333304857412976654),(876,4464634536726975152184),(877,16175128798),(878,5030631862443535731234865896874014),(882,8855274904080005603375),(883,11843201539279130247199),(884,36574175471422335386845231),(885,596759038729620380977033912376),(886,8523395679932774531207),(887,508960090112966670),(888,21476352065),(905,102816149790862),(908,136904768684215),(920,127004196691998),(921,1974487),(925,132506319274158),(928,102264782872600),(929,708171223601909578370112487526),(934,136349643120727),(956,16712081624),(959,4169256920474741587982),(961,3800425643783286415385),(969,112163609108627),(978,13909556648702006968334),(1023,1504264404458881094),(1027,3383655),(1028,4464634536726975143992),(1029,3383583),(1030,2629919),(1031,1585353937837031454),(1032,3247018808625449869326),(1033,1117019159009239136),(1034,1117019161626460249),(1035,69518842983037269615321177),(1037,1117024659184681049),(1038,194068164837424),(1039,2941215),(1040,2398328957551734112270),(1041,3449209),(1043,4169401050506224386062),(1044,122059348205725),(1045,1117012018828288152),(1046,69521425950599285541626006),(1047,1292558934397468686),(1048,119311441690777),(1049,3383599),(1050,8892402614601480544361),(1051,36574175471427284195876889),(1052,4464634536726706651192),(1054,2892063),(1055,1734183115005848895502),(1056,4464359791307088150553),(1058,36573843430029008950460454),(1059,12322934004627232448586),(1060,12550627462),(1061,8855148803293056737310),(1062,968370137823649937),(1063,3481959),(1064,102816619348115),(1065,12282380438),(1067,122060555935883),(1068,7084369466306188484638),(1069,119311240405195),(1070,12618036865013211652127),(1072,11142297321521979711530),(1074,1441214007528063023),(1076,770202401591640094),(1077,8191322754810400415879),(1079,911230258850786995620417052720),(1080,770151273629868046),(1082,968374535870169230),(1083,515044717463179285298995609736),(1084,999917328803635350),(1085,129754184671371),(1088,1080943082922696719),(1089,12322934004626560786446),(1090,16175136976),(1091,4169401058203879596054),(1092,74962256289195867029110840),(1094,132507124908234),(1096,292760366138703886),(1098,1121530463808848073),(1099,968361891486441614),(1100,72541378780386344814633002),(1101,3514721),(1102,2892097),(1105,1508731716511252494),(1106,1504281447962853390),(1107,8855148803290908991518),(1109,1071980969685639307),(1110,122607291736199),(1111,10671579270),(1112,3383607),(1113,36574286156372784414244886),(1114,544999332492353592),(1116,1585329197751697425),(1117,2810167),(1118,2066283060076048801814),(1119,3449175),(1120,2810143),(1121,1292581477405999126),(1122,3383639),(1123,3088727),(1128,3547439),(1129,2810191),(1130,1771099121151404851214),(1131,86867861430287),(1132,1810632),(1133,1117010367546597430),(1134,1080950779504091151),(1135,8486340030308973068315),(1136,12550791183),(1137,12549734415),(1138,8191196629278802469009),(1140,999901932284985486),(1141,999917878961684627),(1142,100953497265085985509793806),(1143,13758849199),(1145,292760367212576782),(1146,118208238706835),(1147,87421577412742),(1148,3383631),(1150,188030850195478),(1154,1080982122230399088),(1155,98417969029258),(1157,1044962120432017583),(1158,1040432130981970062),(1159,13208413754460270542886),(1160,2398328957551734079502),(1161,842274297670213779),(1162,3481969),(1163,8191327264457543311495),(1164,4464621029226963197977),(1165,1288108664707866646),(1169,130845172359183),(1170,16175136961),(1171,13872496542762679066649),(1172,6789122482487138918535),(1173,10588822942266880737311),(1174,292760367212609550),(1175,1116976274834137143),(1176,75264192524140601371189414),(1177,1116998272919207993),(1178,544971292731129878),(1179,999886538785611791),(1180,13208332681418425950255),(1181,1080969473349263407),(1182,9150310227517561577527),(1183,8892402629995381784720),(1185,999917878961627271),(1187,36574175471417937675730958),(1191,4827785482278861670450123669446678),(1192,122059885199560),(1193,999917328333758611),(1195,13208332681419566800943),(1196,292764765796057110),(1197,826974172487537723501651214402),(1198,999920077649698963),(1202,56523849801464234482458638),(1203,102816283967647),(1204,136905037021384),(1205,12416573610),(1206,1080959577744744497),(1207,1080943079768596527),(1208,1116998270905163831),(1210,3449191),(1211,999917328870465671),(1212,8191349782456284315798),(1213,226506979418200),(1214,7084297404314104045593),(1215,13872496542762007986201),(1217,842269348726972551),(1218,16712106200),(1219,1040432130444902538),(1220,122059885076619),(1223,16175014092),(1224,136905573990601),(1226,136903694696631),(1231,14899847322),(1233,1585320401323089945),(1235,999917328870744214),(1236,1080982122229792827),(1238,7626485626920758319577906935300162),(1239,122059885224090),(1240,806231205188165770),(1241,1288077324264357913),(1242,968380033428299918),(1244,2066283061724846407694),(1252,188572754444368),(1253,3579064714900986707990),(1255,157786428866640),(1256,3579064711049407315982),(1257,436897544447148049),(1258,1288061931101593622),(1260,15973761229),(1262,436899746356256785),(1265,1544765462205054998),(1267,122606015725596),(1268,3247018808625449877526),(1269,12322888965331752198158),(1270,3247018815222519611406),(1271,3579064711049407315990),(1273,1657386792527921249),(1274,3247018808627060531226),(1275,999917878962176135),(1276,193522167455817),(1280,157788039290905),(1282,12282175623),(1283,594280739987528464798545690654),(1285,136905372663991),(1286,124259646652586),(1288,1657386792527863856),(1290,1288077325875011610),(1293,13208413754460270772294),(1296,8523413698177427456135),(1297,1121527164602958040),(1301,136353804386393),(1302,130857387704518),(1303,118210050842771),(1305,122059885224136),(1306,87420973490319),(1308,4169450602750334599185),(1309,1121515068699803832),(1310,136905372827856),(1311,1121530462130856089),(1312,4464634540575601393744),(1314,1974494),(1315,16174882992),(1318,436899746356125713),(1321,999887088878010507),(1322,11437373169657520209951),(1324,87421443268750),(1325,8781695141208057913558),(1326,544992735422586936),(1328,157232243359761),(1330,11806425149669825175577),(1331,1818670),(1332,1080950778497736734),(1333,3579060207452397428761),(1334,8523395679382683443335),(1335,136355616858326),(1336,29058670648),(1339,1288077325875011598),(1340,136903761952921),(1343,23018872888),(1344,999886538719502471),(1346,13023667059206975119382),(1349,16174096465),(1351,999887088877944855),(1352,16711876821),(1353,11807033199947460124720),(1356,1949911),(1359,136904701575321),(1363,102816284008587),(1364,968386083359547545),(1365,1892567),(1370,183624683593798),(1371,120960373448843),(1372,1012735900393173226457181380626),(1374,206716307021912),(1375,1508736113819459598),(1376,1504242962169978911),(1377,1071983718196101225),(1378,931039717331005828323848421448),(1380,30226576963107594317611036),(1381,16175087821),(1385,61146942257473754413815136910865662018),(1388,193521630584920),(1389,23689961528),(1391,1288059733152096281),(1392,235852828254300),(1393,235852828254296),(1395,102816619552915),(1396,1892574),(1397,122060556165259),(1398,1585333595798167632),(1399,8855473083357954695207),(1402,4169256925422543880209),(1403,1657452763560812561),(1404,226506979156015),(1407,1860019085119840278),(1408,72542633375177580191539238),(1409,2066283060076048801817),(1412,8191322730068435910791),(1413,1116992773347090489),(1414,1589895470011703334),(1415,102816284008602),(1416,594272881453273220781851115656),(1417,8781519470032237764750),(1418,102816283877515),(1419,544988887400325145),(1420,4169256925423617785887),(1421,123615100291544634567647238),(1423,8781672607813335302286),(1424,122105197422654854925770786),(1426,1004403333963006102),(1429,116009148244110),(1431,122060556288147),(1432,8892402596457726746766),(1433,436897547735875598),(1437,130853628944519),(1439,122059885183130),(1440,53332153016342),(1442,999918428382363802),(1443,114912589840528),(1445,6899906535768877908119),(1446,98416425255046),(1448,8486502191235264069775),(1449,8486502191235264069766),(1452,12322888965331752443921),(1453,1040432681274695830),(1454,14831845404),(1455,8781668103664690380938),(1457,8781474434036232544391),(1459,1040449725651321031),(1461,1292580927314640918),(1464,1346631267655188514),(1465,157232243326993),(1468,16175136944),(1470,100615985488010),(1472,8191178614880360054922),(1473,508942494101323793),(1475,1441278886633414721),(1478,999886538786652175),(1480,130857051988138),(1481,508945242880426001),(1482,86871082655759),(1483,1504258906229702670),(1485,1035927976296177703),(1486,508960090112999438),(1487,12617969311018801094687),(1488,8855274911783164182555),(1491,3209985700644520189966),(1493,100954161410866409458188302),(1494,864777994169081871),(1495,1504246260704862239),(1496,8191142586633432514695),(1497,8191142586633432539271),(1498,824256600088977543),(1503,8781690634858845749382),(1505,1035945574924869696),(1512,15503966383),(1513,36574175471427282584936465),(1521,193520556769297),(1523,968383331963191431),(1524,963857191877664907),(1527,130854434578607),(1528,136902151110816),(1530,549710667370013839713662861458),(1531,96217066512527),(1539,3247018815225808371782),(1540,136901480038550),(1541,1004408282301333551),(1546,131951059804241),(1548,13624295558),(1551,75264524664626316098306257),(1553,1818799),(1555,127004197142558),(1556,130857521504398),(1557,837756402579759239),(1560,1080963972637270070),(1564,119311374590104),(1565,12953264273),(1566,122056126210131),(1567,1071950180943773742),(1568,702640713217220636),(1569,7084369463005371957271),(1575,12322934004627232448526),(1576,8191178615430451511449),(1578,698098628870529038),(1579,1071986468854382766),(1580,914315941205237774),(1582,67103500501870229007360014),(1583,6715326496793754263686),(1584,175934746132536),(1587,1121518915044114607),(1588,12618117929806504124441),(1589,123615100178952994481725446),(1593,391848905400533017),(1596,86443952171191957568323601),(1600,1040432681274720431),(1601,127005942538390),(1603,968375087236694151),(1607,100617059246230),(1609,16175087786),(1614,7896044219949998620695),(1615,2951812344557387202574),(1616,9150620988537844391975),(1617,12322888959833321889823),(1619,11437373169657520111647),(1620,1121528814340014225),(1621,132506654998704),(1623,175929444278319),(1625,4169401060404111015983),(1627,819741997224288271),(1628,216198623187427350),(1630,122601989398551),(1631,15503581343),(1635,132505111371921),(1636,175929981149209),(1640,837770698042949747),(1641,157233317142550),(1642,8191142586633432547473),(1644,1288077325338140697),(1650,1396207697397170198),(1651,16175055023),(1652,106114617417881),(1655,16175128752),(1658,1693488165703065656),(1659,9187451410349575798929),(1660,292764214429433881),(1667,136355347628144),(1668,508960090112925743),(1670,508966138030858287),(1671,72541378784902589429702686),(1681,19260776504),(1685,130857722790027),(1694,123314123386407213708361757),(1699,122607760752670),(1704,1504317181419773966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568235 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ddc0a581b50f19 0x1d9c3cb81e119a6 0xcf4038848f0f22 0x3441c084eb0206) (w 0x4c43a781210e36 0x47420c838d001a 0x1ac2b184a30d2a 0x1e446d406b8f2a)) (q (w 0x26c3ca86ef00e3 0x1e643cd87770686 0x54298852b0a66 0x1d9c03883e6823b) (w 0xf2c03580150f22 0x1a2c46d8574836b 0xe4c1f683e102e2 0x199433b83850662))) (q (q (w 0x1ffc1de8ab900ae 0x1ac00a87910ece 0x2b6202bc3c50796 0x15c47c868b00e2) (w 0x15e03581b50f32 0x148c26583a10675 0x2252038c3c51596 0x148c2bc840d0d1a)) (q (w 0x1e3c2308776836b 0x1bf412f828304f6 0xf9c1e083cd00aa 0x1c43cc81b511b6) (w 0x1e443b380570f36 0x54088811d0f1a 0x1e6202bc79500d6 0x15c19e8343069e)))) (q (q (q (w 0x32ba02bc06b002a 0xc4415b411d8c92 0x302c03b41e184b2 0x19603287068477) (w 0x8a212cccbf0009 0x129447442838472 0xc264638592857f 0x1d4a198c9c90865)) (q (w 0xa1c1cc4017802e 0x79419e84d30bd2 0xde61c181e286db 0x103a1d0c46317e9) (w 0x15cc1ce43cf821a 0xfb62fc8a5487bb 0x2e6c1fdc2d71605 0x1e5439287b70eb2))) (q (q (w 0x51c1b28148881f 0x9d402a4365872e 0x114425783c11096 0x1f0c08c88fc883f) (w 0x11162d5839c887f 0x13a230c4510f89 0x2afc39044758946 0x1df4028809b1582)) (q (w 0x125e195832908ea 0x137c24f81430479 0x8f6291854b148e 0x1d5224bc4971489) (w 0x1eca24bc497084a 0x127e12f82790642 0x164c1e084df0a9e 0x192434586d7095e))))) (q (q (q (q (w 0x11442188681118a 0x1c0a25dc32d0652 0x22c1e084df08f2 0x213c1df83b9098e) (w 0x46447e867d0cda 0x1f0c197832b0652 0x131a23cc4970f8e 0x19b442783b91516)) (q (w 0xca447e84c18cfa 0x1302269c32f0656 0x1306197832b0652 0x1f14228843b0f99) (w 0xca419684c10862 0x137c24f8b788877 0x19ac3248975098e 0x10ec1e083b90ce2))) (q (q (w 0xcbc19583290f86 0x339a21dc4970f8e 0x1e43e6449f8946 0x14ac54c843a89c7) (w 0x13ae1e0836a8877 0x1aa4337832b0772 0xca419781e9099a 0x125c3e3843b0efa)) (q (w 0xee41e687c48877 0x9ec35487030cde 0xca426f837f098e 0x125c3e3832f0656) (w 0x127c47e437f845a 0x19ac4ba84cd0566 0xdfc44283c10772 0xcbc19583290982)))) (q (q (q (w 0xace24b87c70876 0x70c0288a8f11f9 0xd243d9437f8c22 0x1c0c1bf872105ae) (w 0x2b04041808d0eaa 0x19bc168832b077e 0x7a426686a90cfe 0x1f1c194832f0efa)) (q (w 0xace159843b092e 0x1d521a4c2d909c5 0x2a64390847900b6 0x1ecc03c87cd05b6) (w 0x10ec168852b0692 0x331c381405b8566 0xee41df83c1011a 0xd243d9832b0652))) (q (q (w 0x7a426686a90cde 0x10ec159805b0efa 0x125c3e3832f0652 0xcbc194893880b7) (w 0xcac1948ac08567 0x32bc3e4434991f2 0x1df41a4863f00b6 0x9221a4c7b30eaa)) (q (w 0x1aac46881b9126e 0x2ba43e381e90566 0x9a41a484a50302 0x1df402d87c90f66) (w 0xd263ff87c48373 0x10ee354837f8cde 0x19b41a442b38566 0x6e618781b88693)))))) (q (q (q (q (q (w 0x21c1e282b30f8d 0x1df4157832b0652 0x168c0dc805b0f92 0x10c2159c1b90f46) (w 0x1f0c196832908c2 0xd261a4867c88c3 0xacc03c87cd08c2 0x16c3e4832b0652)) (q (w 0xca41d541b98372 0x10ec50d42b3865a 0xcac19480790f9a 0x16c3e487c7065e) (w 0x10ee2998a988757 0x11862518c230371 0x1f24195832906fd 0x5e40a5437f80b6))) (q (q (w 0x1d5405380a9001a 0xefc33588bf087e 0x6e419586b50106 0x13340f284610756) (w 0xca4197837f0d52 0x9cc381414b8f8e 0x8b428e82550b4e 0x52c22c82c10a66)) (q (w 0x13340f2830f0f66 0xeac1bf86a90d8e 0x1f2419783290f8e 0x10fa0a5c1b900b6) (w 0xca412c87550692 0x8fc02d87c90656 0x14d454c81b90296 0x2d7a02dc1b90296)))) (q (q (q (w 0x40c2e5414b870e 0x114447e87210f9a 0x19ac60388bf08a6 0xcac19487ff0796) (w 0x1f0c02d8791065a 0x1f1402d8791052e 0x301c22884e282f3 0xcb419583290796)) (q (w 0x1f243e187c502f2 0x6e6278865682f3 0xe342e8425982f2 0xf1429e800d00e6) (w 0x1f3450d87c714da 0x1ffc335897504b2 0x1e44197832b0652 0x128c3e487c500b6))) (q (q (w 0x1ccc0bcc1790706 0xcb6252885684b3 0x5e21a4c42502f1 0x9d4633437f948a) (w 0x1821d5c05b0f22 0x1df402887210216 0xeac212c32b0652 0xd243aa817906fe)) (q (w 0x12ea1bfc2590f86 0x13043e343ab8a5e 0x5e41d582d10172 0x1f1412c87c30566) (w 0x1df205cc05b0f22 0x19f433680b91582 0x1f0c19583290566 0x1f141a4875504b2))))) (q (q (q (q (w 0x2e41bf87cc8173 0x94452287c88173 0x5e61958329094a 0x96602d8a0b0f21) (w 0x1f1c247832d0c59 0x25d434584cd095a 0x1ffc1e5866b11f2 0xcac19482590f92)) (q (w 0x244c02d8791065e 0xbcc16681e500f2 0x114c3e68721024a 0x1e440bc844b08a2) (w 0xb943ff417980b6 0x1df43e48a3512de 0xa540808a4510ea 0xca42d187a30302))) (q (q (w 0x2e401387b30656 0x1f0c253805b0f22 0x4e442987c502f2 0x16c3c881790f86) (w 0x128c26941018f8a 0x128c47e41798f8e 0x1f243ff866b117e 0x1f14195832902f2)) (q (w 0x1e8c1168b2482f3 0x2e402d87910b46 0x1f0a0bcc1790206 0x4043aa84a3084a) (w 0x320bcc17904b3 0x54c1e882b395ce 0x168c3d180610efa 0x1d5419583290206)))) (q (q (q (w 0x116402d87910202 0x9a43e442e58172 0x19c452282f383ba 0x308c3be809b1582) (w 0x4043aa832b0652 0x16c3c880270f66 0x1c0a0bcc2e502f2 0xf3404187c91662)) (q (w 0xca41dc83bf0ffe 0x97c34342e58656 0x8b417282550ce2 0x1f1401387b30406) (w 0x168c3d181790a62 0x2e602d87910172 0x1b6c338810305e5 0x96456080610136))) (q (q (w 0x1d540bc80b90efa 0x1ecc19583290202 0x16e02d8791004e 0x2e610081530565) (w 0x4060c585551481 0x138401b83250796 0x5e600f80790646 0x4061e584e10201)) (q (w 0x1d620bcc43b02f1 0x2941a1821518aa 0xf2c14287cf0146 0xe04041825f0a82) (w 0x2a6435a82550a3a 0x5e411682c1074a 0x14dc299815303ea 0x1eda051c4c308b2))))))) (q (q (q (q (q (q (w 0x170400c4179861e 0x16c08281068033 0x41e1398414820b 0x1eb2101c2230a99) (w 0x18c2d180a300ea 0xb7407c82ac842b 0x157c20286071592 0xf0c1e389ed0aaa)) (q (w 0x1f7425784ab0216 0x1f941d387d50e52 0x8fc028868b19de 0x4cc1a540f980b6) (w 0x2b7a06cc0d907f2 0x155c31442598b0e 0x424156c6d90956 0x60458442b385b6))) (q (q (w 0x28605081bc85bb 0x2e320dec181026e 0x1bb422c42e58946 0x1e4251873b0aa2) (w 0xdc000886485e7 0x1cdc3d480790646 0x53c02d807d0b46 0x23403e86ff1502)) (q (w 0x14179836303e6 0x22bc02080790856 0x6ec2d188e905ca 0x1d020ddc4a30106) (w 0x2134179c0631232 0x9bc12d86ff040a 0x1f41d6832104be 0x42f782b70a66)))) (q (q (q (w 0x168c3d480410e6e 0x128c03c83230856 0x26d4179432980b6 0x1e4191832917a2) (w 0x1e9c25185ef056e 0xbce25188e90b46 0x6ec1798a450f59 0x168c47482e5115e)) (q (w 0x61a0ddc0830946 0x25e20c3c489165e 0x1b2c00242e588f6 0x6ec179c43b0b46) (w 0x111c1a6800c8653 0x16bc2ec846312d2 0x16cc17285030bc6 0xb961c383290946))) (q (q (w 0x2e5443b830f03a5 0x26c36e432b8106 0xe941028458865f 0xd5a1a4c6b5001a) (w 0x25421a5c86b1056 0xcaa1a6c33b07de 0x2e5443c8157007e 0x140dd8513069a)) (q (w 0x20a404189530692 0x34251832905ca 0x128c19482e512a6 0xcbc04d8370807f) (w 0xace22f82b285cb 0x1d443a0848f006e 0x4c40908487056e 0x341fc80eb0266))))) (q (q (q (q (w 0x128c2d180790646 0x3b4287830c8267 0x2a64006818312a6 0x4ce01f84a30266) (w 0x1d740f4830f0bf9 0x1a5c468809b0ebe 0x235c19583c1095a 0x143c4148489091e)) (q (w 0x8c004864d0442 0xf440028cb70256 0xfc099813b026e 0x128c28985310a56) (w 0x84c2d082e48653 0xf6c062837506e6 0x20c46b832b03a6 0xc3c5d68081172a))) (q (q (w 0x14c4289832902ee 0x4ac01184a30a56 0x4cc09b83d1000a 0xe1c2c14023807e) (w 0x8c54c40c58a4e 0x170414788408047 0xaca147c05b18d6 0xa3c3d3805b1a7a)) (q (w 0x267c048833b06b2 0x1d443a087370746 0x1ea40208c2b056e 0x8c03c83230ed2) (w 0x3c09d81370256 0x128c2d1803f0266 0xdc17c82ac8047 0x1d0424782b705b6)))) (q (q (q (w 0x49c19688750206 0xc8c179817f0376 0x8c04185a300f2 0x2bac2d68582807f) (w 0xe3401f81338462 0x372011c4a30046 0x29dc15e8ca700a6 0x16c2fd8633142a)) (q (w 0x14e2d88bee807f 0x37608182cd0109 0xbc40fe893109b5 0x288a0ddc4f50b62) (w 0x207445c428f878a 0x173c67a8398855b 0xaec14381e5078a 0xb962e288230572))) (q (q (w 0x128c34a89d901c9 0xd3a072c531078a 0x24c2da42f386a2 0x2cca04cc05b0132) (w 0x13ec3bb42f98702 0xca6270845f1232 0x1dba195c10303a9 0xd260ec81df0afa)) (q (w 0x2243ac8b590ded 0x140288b950e86 0x226251801f094a 0xcf41e281f909b9) (w 0xa145c9888307ae 0x19b404585b10fba 0x2984405868b0bee 0x35443ed434d8e0e)))))) (q (q (q (q (q (w 0x22c1a6804f06d6 0x1c1c53085f70cda 0x1cfc03c8169006e 0x128c00f87590f4e) (w 0x2742027c051094a 0xd363f788df08a2 0x17ec3458aed0bb9 0xd321a7c67111f2)) (q (w 0xf9c4f4434d972e 0x1bd4228834302d2 0x86c38586ff0df2 0xd4602d834d0116) (w 0x1294251801f069e 0xf9c1584357850a 0x1d2c37b845106b3 0x7c1ab875d0ec6))) (q (q (w 0x16c14284a50946 0xd5c1e2847286af 0xd8e02780510946 0xdce02882ef0bc1) (w 0x13fc1a6808b0c9d 0x2e844e9870c86eb 0x242c57b807686ff 0x9f453b833d056e)) (q (w 0x24541bf864f0116 0x12bc34b86910bf6 0xdd427f8325047e 0x13fc1a7801f050a) (w 0x14425284a3003e 0x9f61b18285009e 0xe04191852309ad 0xf341a7834d0d8a)))) (q (q (q (w 0x1d24388821b02d2 0x128c00f87b10ec6 0xd3e13e804f094a 0x1a2c47c85990699) (w 0xd421a6c451095e 0xd34045864f00e2 0x1144257868b11f2 0x309c1ac875c869b)) (q (w 0xd3427f874b0dee 0x16c41a6c05b08a2 0x13c13e8051094a 0xd46251801f069e) (w 0xd662d8864f00e1 0x27a437e8103191d 0xd64385834313ea 0xf3437f86f702d2))) (q (q (w 0xd3c22883511882 0x14425284a3003e 0x13e03c827d009e 0x327213ecc7913cd) (w 0x57e0458b7302be 0x1d6438a83cd044d 0x1edc1718c60869f 0xa341ee897e86a3)) (q (w 0x1e5442082db050e 0x18fc1f18351004e 0x5a440589ed0f4a 0x1cfc48d87e10116) (w 0x1e451582270f4e 0x1294027834f0216 0x1c2045c4a3003e 0x5a40d387db006e))))) (q (q (q (q (w 0x7c08587a70e7e 0xd3c04583cd050a 0x28ac252801f0b62 0x22e251804f00f2) (w 0x1cc41ab834d0111 0x1d443b183cd0b46 0x23e413e815f0eb2 0x16c434b868b0bf6)) (q (w 0x13c03c84a5003e 0x2f8c39240898946 0x1e451580890116 0x2b12044c04f0946) (w 0x7c38880e90286 0x1e44f783c70796 0x123c24886550d62 0x208c45f868b0956))) (q (q (w 0x202c14283c70786 0x42c1bb89ef0bea 0x1bdc38486f502d2 0x1c1c03286f30dfe) (w 0x7c252804f0112 0x1da027c05b0946 0x279c39a826d170e 0x1a5c32484a3003e)) (q (w 0x73c1294065895e 0x1c6410882c880ef 0x128c475408985e2 0x29da045c12108d6) (w 0xe9c0ea414391c2 0x57e3ee842b054e 0x69e247843d0fb9 0x7cc0c282311695)))) (q (q (q (w 0x177c17187f283ab 0x1ef425b816309ce 0x1ec3ee4211804e 0xb0c0ea821100f2) (w 0xbac09d81030946 0x4b439481390ebe 0xb8c5d084e683ab 0x1d7c03c87f307ca)) (q (w 0x58c27342118f7a 0x8442b684b705a2 0x4e43af82eb0206 0x4b439480270f7a) (w 0x7cc1c68132825b 0x4b457481d48267 0x4b617584a30266 0x18d424a41d58bd6))) (q (q (w 0xf0c3288b170d0a 0x10043948465078e 0xe041c3833b1062 0x112c4a8833d0fba) (w 0x1fcc34a89a70892 0x1f940ea8079120a 0x4b401387bd0946 0x31643af41d580b6)) (q (w 0xafc59f8951067a 0x8465a889a70892 0x204129c1bd0835 0x84c5998311182a) (w 0x55c225837b0fba 0xe1c19d8879122e 0x8c09680270702 0x7cc25181330632)))))))) (q (q (q (q (q (q (q (w 0x26c4244427d83aa 0x4cc13e88290aee 0x7cc011821107de 0x8460ea84a3025a) (w 0x2040ee825312d9 0x14fc1bd86970426 0x21e448b815708ce 0x127446c84990fba)) (q (w 0x1401387bd091e 0x2aac108421380ea 0x8c09682cd0426 0x7cc25181330632) (w 0x4cc18c81fb03aa 0x8460ea81f30946 0x88406284f90695 0x1734132824b0e1a))) (q (q (w 0xfbc22382bf0ebe 0x944bb80330056 0x4cc01180270f7a 0xc4403a80050946) (w 0xb2c16882cf03ca 0x4b40ea81f30422 0x340c180d8804b 0x7540f98133004a)) (q (w 0x60c0f940258946 0x3c4075885280eb 0x4b607580c681b3 0x13cc04880970031) (w 0x46450a85f5117e 0x1dc4068812d0faa 0x1e6c0bd875f02c6 0x6602d807501b2)))) (q (q (q (w 0x34608c80e90fb9 0x1fcc06880c70fa9 0x6ac2fa88bf00f2 0x60c07581630032) (w 0x1e6c3f5817b0ebe 0x7cc32f807501b2 0x206c36c40198306 0xb6c24787f30fba)) (q (w 0x15cc1a387290fe6 0x15fc09080ed073a 0x1d61fe8019090e 0x31e1fe801903c5) (w 0x1d144ea883d0879 0x121c24787dd018e 0x1fcc3d683fd0032 0x1d43ea875f0232))) (q (q (w 0x20c52c8728818f 0x2ba42798bab05d2 0x641fe848d0702 0x231447c80750faa) (w 0x121c247843d0d16 0x1fcc3ea83fd0032 0x1e6c03a87dd018e 0xf1403d407580f2)) (q (w 0x14f400483470fba 0x1d61fe80750532 0x121c03a83eb0889 0xff400c800b0012) (w 0x16ac288848a80eb 0xfac18280b5073a 0xff400c800b0012 0x34661d804e818f))))) (q (q (q (q (w 0x136416d87290626 0x1e6c127879b0fe6 0x1d7c3ea82870532 0x1e411287f3094a) (w 0x31c2b980750946 0x1ca467484d881b3 0x18ec2c88745000a 0x213c36b89d512ae)) (q (w 0x1a0433e88c50bf6 0x1fcc157811901d2 0x38c39440eb8966 0x1ef400582d105c6) (w 0x9c3de88b5004e 0xf143f580eb0f36 0xff42b980d9060a 0x12943af87dd0faa))) (q (q (w 0x1e411287f30f5a 0x36603a84a3018e 0x213c52a8589098d 0x3a4340867d0c66) (w 0x13cc3cd811901d6 0xa1c14c84b30fd6 0x3641ce839b0bb6 0x1eb403c87f3044a)) (q (w 0x1f543ee875f018e 0xff403a84a3094a 0x1364187829e80eb 0x1642063c2af00ea) (w 0x19fc36b8b9f0aaa 0x31c52a86311162 0xa1c03a87f3044a 0x128c3ea84a50ebe)))) (q (q (q (w 0xba41da8226818f 0x17243af87290c26 0x7ca06cc89b0cfe 0x97c04180050e26) (w 0x1d41908ba719a6 0x18fc31885c90232 0x12943af8a551162 0x1c32071c4a30faa)) (q (w 0x364028807716e6 0x18c42e480e30f7a 0x1d7c08c87dd14aa 0x1de25187d5094a) (w 0x31206cc30f03e5 0xb5c3948051045a 0x1dc03a80d90f7a 0x29e414f8287018e))) (q (q (w 0x3643de82d70e52 0x31c03b82d10b3e 0x3661438075055e 0x3643cd831903e5) (w 0x366004800b00ea 0x25e2071c1f300e9 0x2d344ae8019135e 0x36407a800b0012)) (q (w 0x29e467b40eb81c6 0x31cc35b87290fe6 0x123c4d782870f36 0x277438687bd0fba) (w 0xc3c3ee8c23000a 0x123c1c080eb0faa 0x38c4ae8295091a 0x39c5a680f501b2)))))) (q (q (q (q (q (w 0x36600c800b0012 0x1234186850f0b65 0x1612071c0d90032 0x39e35b879b15d2) (w 0x1fcc0258c0902bd 0x240d0847b01ce 0x1f5407780d900ea 0x267c1fa833b07f2)) (q (w 0x123c0d040e78032 0x36418687dd01ce 0x64071830f0f7a 0x202c07c84f281c7) (w 0x3364408825f04c2 0x1ca41d387bd12ca 0xc3c46e87d50ebe 0x38c25184a500a2))) (q (q (w 0x1d400c8b0f000a 0x32c13640e381b2 0x2594394825f1276 0x2cc46e81d300ce) (w 0x122c02887d50ebe 0x1ef424385e30716 0xc3c2d580050fba 0x240718b0f0622)) (q (w 0x1e6a033c0190016 0x144429872904b2 0x2ba43f540b3800a 0x12c394810b0092) (w 0xce4244833b0702 0x2c3c00287d50166 0x2bbc4518baa8093 0x302404182210702)))) (q (q (q (w 0x2cac4b3857715d2 0xfe43ea80ef094a 0xfd407183d30b56 0x64587800500ce) (w 0x1243af40b380ea 0x16ac1e987bd0166 0x1d400c80e3061e 0x19c1fa83f901de)) (q (w 0x168453c87288093 0x25a43de84fd05ae 0xb44062830f0b52 0x1e6c24380c700ee) (w 0x36418c83070b56 0x24024828701ea 0x6603a80190016 0xf3a024c07503e6))) (q (q (w 0x203453b406783d2 0xec42d940758c2a 0x2ce02d85b880ef 0x1702063c05b0b7d) (w 0x16c56940cb80b6 0x38e02d865081b3 0x1882073c05b0ca9 0x16c4ad40eb80b6)) (q (w 0x3d602d8b1a81db 0x31aa07cc05b1359 0x16c290412180b6 0x4ce02d816e825b) (w 0xf9a00dc05b0035 0x16c05d415f80b6 0x602d80008177 0x5d2070c05b01c1))))) (q (q (q (q (w 0x16c036416f80b6 0x16e02d836480db 0x15fa0bac0490019 0x24bc56d417b9092) (w 0x123c1d0879b0956 0x121c4d7813b0256 0x1241c184a30afe 0x4ae0d185630896)) (q (w 0x68614b813b059d 0x55c0eaca331061 0x4ac0b18cf90e52 0x158c3ee830f0f7a) (w 0xe0c4bb81a10f36 0xb743af412b8946 0x4ae25182430256 0x2c5c3f984630c95))) (q (q (w 0xc3c3de81270e52 0x5ec21189af0fba 0x128c1c18487091e 0x17c20d0c12b1092) (w 0x18400282730a66 0x20c4386839f067a 0x6843af813d149a 0x1cc1c0848f0c82)) (q (w 0x123424389af0206 0x4ac424817b001a 0x1241c184a30fba 0x1ce17e801e80c3) (w 0x8ea095c4a30d29 0x12f405d417b804e 0x68625189528177 0x1e0a108c4a30941)))) (q (q (q (w 0x14d4352421388a6 0x45e25181168477 0x2852121c10b07e1 0x1d8a127c11916d6) (w 0x150a129c3890bda 0x97c48a833d1586 0xf2c0c886910b2e 0x50a0c8c5b115b2)) (q (w 0x46421a86810bf6 0x9861c1848684b3 0x119202dc2db00b5 0x23412342658782) (w 0x46418b426d84ce 0xb642ac859084fb 0xa361e88b5a850f 0x226c2198c3d0955))) (q (q (w 0xa7e31f8647118a 0x34c21a801301c1 0x17942e4867f0292 0x4e0848a550c62) (w 0x2de2069c3c50ae1 0xf2c2d240e184f6 0xd0c22988108587 0xb7622889ce859f)) (q (w 0xbae39484f30589 0x542117c22f1a55 0xf044e841518262 0xc862d88ca8860b) (w 0x30e06182f10ab5 0x32aa19cc0891329 0xe0c224434b84ea 0x20c4095434d867a))))))) (q (q (q (q (q (q (w 0xbd41898928869f 0x13bc44b8069015a 0x9ec00240698946 0x82c10b84da86a3) (w 0x36606c83e08417 0x85e1fc81310885 0x89a1abc30f00f1 0x18521acc3c11136)) (q (w 0xd8e25786970c92 0xd9647780531475 0x1a9c15080f10d5d 0x1404d8429104e) (w 0x1c7c3bc83a706ca 0x1c540428079061e 0x160419c85ab094a 0x128c515844b081a))) (q (q (w 0x112c4c240f18e4a 0x3c62518a2b01e2 0xdd600a8089003d 0x128c51580f108a6) (w 0x299400243778896 0x1de431f83650fba 0x5e43ca880b0b02 0x1d6403c80890486)) (q (w 0xddc3e78985094a 0x3c42518a2b0896 0xa3e2d8828e81e3 0x41a1bbccd30009) (w 0x6b40028705045a 0x7c6918cd316e6 0xb8c25284a30eae 0x1cf4000886486f7)))) (q (q (q (w 0x33bc00283110faa 0x7c64181b300a6 0xb8c1bd81030fa2 0x128c3ec80270f6a) (w 0x37c483885286ff 0x1f540f5c1eb1926 0xdfc3e98459046e 0x1ed4171837b0206)) (q (w 0x128c3ec801f0f9e 0xdac3f9437f804e 0x89c56c83c10733 0x27a1cdc80b0d16) (w 0x33644d9800502c6 0x1d8c3d8839b073b 0x168c25280f10fc2 0x20240f8868a8737))) (q (q (w 0x22fc0e041f19346 0x190c18e41c19046 0xe6c1cfc2e30382 0x230a1cdc0f102f6) (w 0x1ec43f7839d0686 0x29fc07443a18ec6 0xdc03e8063029e 0xe7c1d0414f8b46)) (q (w 0xe7e07884a50b46 0x142cb80df0729 0x1edc3a981971786 0x11641d0814f073e) (w 0x129425180f10736 0x120a7c5a3004e 0x14c677839b9a1e 0x1d4c0788c830366))))) (q (q (q (q (w 0x1d7a1cfc4a5004e 0x11643ae810103d6 0x32743ac8763073e 0x168c0a781030216) (w 0x129407884a306fe 0x22fc19a82b8829f 0x17d449983358b8a 0x1ec43cf839d061e)) (q (w 0x168c04280150ec6 0x21040b789b886ff 0x72c15982db0026 0xadc27f87690f52) (w 0x1eda009c5a3006e 0x190c18e8017802e 0x4c18789330382 0x53c00a808506fe))) (q (q (w 0x4e25284a301e2 0x1baa0a7cadb044d 0xd64323416f8782 0x16c429186150dd6) (w 0x72e00382108383 0x272a105c33d0415 0x1924664421182be 0x15ba159c2270d2e)) (q (w 0x31a44bf857307c6 0xb8c53886810dc2 0x221c11d800486b3 0x14f43f9823b801a) (w 0x16c41e281cb00e2 0x86a1bfc4a50ec6 0xb3c10980830a0e 0x42c2d8837f0fde)))) (q (q (q (w 0x128c3ec84a50ec6 0x15821bfc01301e2 0x198c14b83c51442 0xc121cfc4a3003e) (w 0x414375809102ce 0x1cf4301837b0a46 0x1cc00f85b10622 0x129425187570eda)) (q (w 0x1f4c11b87d505c6 0xb8c00980f1073e 0xdfc25180270f6a 0x176c2b9842c80e7) (w 0x416171856707c6 0xc16251817b184e 0x13c2b9849d0d85 0x1bac1e082231072))) (q (q (w 0xdee2d885230996 0xe7e17183cb029d 0x13cc1d3ca7f0869 0xe7c1d5c10b05c6) (w 0xdec2528305073f 0x4c1bf807305c6 0x20dc3ae43b181e2 0xdec1d8875f14d2)) (q (w 0x1cc18280f105c6 0xec600984a506fe 0x42c40883170a89 0xec43a98bc30f76) (w 0xabc07884a30b62 0xdfc0398305004e 0xaca182c013094a 0x1d7c29186eb0782)))))) (q (q (q (q (q (w 0xd64613875d046e 0x8de25285b105c6 0x65c02681590009 0x4c0788305046e) (w 0x1ce039837f004e 0x104c00682e10675 0x72c2ed853d13b2 0x1f3a0cbc5b1078a)) (q (w 0x1f6a11bc4a3074e 0xf8c11b8343032e 0x12943ac810b0ace 0x128c3e7801301e2) (w 0x1cc3db87e105c6 0xc044f14073804e 0x17d419e8a1505d2 0x16c41e282e5129e))) (q (q (w 0x1b5a0cbc2db021a 0x1352159c6e10d36 0x4402d42e1878a 0x1a2c0a482bb0956) (w 0x23140b685e70c66 0xba44fa85970d02 0x16e2d882e08023 0x4141bd83cb0755)) (q (w 0x4c0788b0b029e 0x351c3cf84a3002a 0xc4c032414980e6 0x1e6c1e589ef02d2) (w 0x351c3c685b100e2 0xf2c663879a80cb 0xac42cb86fd0782 0x1943cc42e18686)))) (q (q (q (w 0x4c0a4878f05c2 0x5425280851a8e 0x19607880730946 0x53c1e083cb0731) (w 0x128c082839e8293 0x272a082c0f10382 0x414613846d14d2 0x3c458581490382)) (q (w 0x129404280150026 0x41603280730946 0x7943198aff0579 0x2b640c886970d16) (w 0x1d8c2d880710fe6 0x331c3f94149894a 0x165c38883c10796 0x5243f783430562))) (q (q (w 0x12943e087b10ec6 0x16c06a869c8293 0x420a7c2db032e 0x1dac3dc87a11786) (w 0x3a43d5419185b6 0x1dc4008419781aa 0x2b62008c2db09e6 0x137c4928011150a)) (q (w 0x65c1598abd0b26 0xb6c251814f0322 0x29a466386f68023 0x1d744e582b10782) (w 0x44613846d0ea6 0x3c40828149094a 0x128c2528085002a 0x4603280730026))))) (q (q (q (q (w 0x128c00a8a010485 0x442108d470f3e 0x9cc389406580e6 0x202c4bd87f2820b) (w 0x16c40a7839d00e2 0x29dc19780048293 0x70417585390286 0x2c2c0a483a101aa)) (q (w 0x21400a801301e2 0xbf403984a3094a 0x5220a7c0650022 0x21400a801301e2) (w 0x4403984a3094a 0x2f0c174414980ca 0x64617e830f01aa 0xe820cbcad909e5))) (q (q (w 0x3c40a781490322 0x129404280150026 0x4417e80730946 0x354174414980ca) (w 0x5243b18c2708da 0x128c25280150026 0x19400882fd00e6 0x173c1f1836c8023)) (q (w 0x1eda02dc05b0bb6 0xd0c3ee8237124a 0x137c02d87db1026 0xacc31d85930ae6) (w 0xb6c25287590f4e 0x50c1bb405b8fc2 0xb1426287da80cb 0x22fc1728593079e)))) (q (q (q (w 0x52616d88230b8a 0x12943ac806500b5 0x1e543f081490bea 0x3c425280850022) (w 0x128c03980150026 0x32041468b4c8023 0x33bc12f831e8027 0x221c40587290c7e)) (q (w 0x2fa4009800519a6 0x1c5407884a31906 0x272a009c7410e4a 0x4041a1872909d6) (w 0x1c8c39680f10e4e 0x25aa02dc0110946 0x348c6694073845a 0xb4403980050293))) (q (q (w 0x1c543a0805b0026 0x10ca009c0110e4a 0x208c2e288bf050e 0x1d0403285f500b7) (w 0x53c009871a829f 0x1cb4251872301e2 0x152009c0110e2a 0x17ec3948cd306a2)) (q (w 0x1a0437983c10796 0xd0c07482b11396 0x14f411d8728829f 0x1c9c1e280710396) (w 0x1c8c07885b1029e 0x44392872d0946 0x64600980110e2a 0x1c43478ad90e51))))))))) (q (q (q (q (q (q (q (q (w 0x24cc0a7872705ca 0x16c400981910e36 0x128c391872d01e2 0x4438f87250e2a) (w 0xc6460c88aa8027 0x320c0fd829508b2 0x40c2d880dd0596 0x33ba0c8c4a3010a)) (q (w 0x1468487290366 0x1c7c39280f100e6 0x64425180850206 0x1ce00880130e82) (w 0x116408081eb0e51 0x3c43a080730e4e 0x44392872d0e46 0x128c00980850206))) (q (q (w 0x7060e5898680e7 0xf041e5836b0e51 0xa640e0872702be 0x3c416880dd0596) (w 0x4439287230e2e 0x128c00980850206 0x81c00640dd80e6 0x16c41e281cb0a7a)) (q (w 0x3c42f5837a8383 0x4438f87250e5a 0x128c00980850206 0x20e20e5c0dd00e6) (w 0x2b641e5868b00da 0x70439381cb0e52 0x1c5c078807301ba 0x4439287230e5a)))) (q (q (q (w 0x128c00980850206 0x33941314013894a 0x1a2c002863315fe 0x1ca456c88870d2e) (w 0x1c9c3a083c500e2 0x129438a8085029e 0x1c8c39680f10b62 0x1c7439280270e36)) (q (w 0x442518013061e 0x128c00a81bb0023 0x19a44c780888027 0x128c00f80150022) (w 0x28c002407388b2 0x1f4c03987d5110e 0x1f3c00a80f10026 0xbc40c840138946))) (q (q (w 0x68c008801300e7 0x4e251801f002a 0x10d2044c0790021 0x202c45f868b032e) (w 0xce4121898f0bea 0x3c406184590cd2 0x224009810b0022 0x1e0c47188108147)) (q (w 0x28c06187db0686 0x4c00880f10112 0x136c02483328147 0x2b642d884f506d6) (w 0x1a2c11383c101e2 0x37600882431016 0x3745d585231479 0xf041da83b3156e))))) (q (q (q (q (w 0x2b641f1833d091e 0x10cc21a89a3044e 0x202c45f866d0d16 0x3c412185f50bee) (w 0x17d206ec0110216 0x1e5412182d7066a 0x28c04480dd02f2 0x4e07880130216)) (q (w 0xff42f58519027d 0x7c14b8011068e 0x4c0d184a3002a 0x1e42ef82c88113) (w 0x4c051c01105e2 0x22406e80788217 0x296c14740dd8022 0x128c2d884f5078a))) (q (q (w 0x141a18258829f 0x3743ca840f0fb6 0x1e400981a3029e 0x3c400880890216) (w 0x342419e83448027 0x1654534875f14d6 0x3c43ac81bb0e9e 0x129425187570022)) (q (w 0x22600984a50ea6 0x29a44e580730109 0x1d5c23680790b2a 0x4407884a50eb2) (w 0x1ce25180890026 0x16541c78c670735 0x12943ac801101e2 0x1cc00984a50ea6)))) (q (q (q (w 0x29a419086f680e7 0x21453582b10782 0x351c3ac875d08da 0x128c0398015094a) (w 0x224009801101e2 0x4c1ab80108027 0x148c2c08c1e8027 0x13b42518565110a)) (q (w 0x21403240738022 0x1a5c06185fb0e36 0x1cc3948ad900f2 0x1c8c392801101e2) (w 0x4c25287150946 0x2b2c4c7877880e7 0xe9400240898022 0x94437783810136))) (q (q (w 0xd0c03c80890e52 0x1c54039872708b2 0x1c8c00880f1094a 0x28c00987250946) (w 0x1a042fd80648113 0x1c6c042843500f2 0x1cc39383430112 0x4407884a50e2a)) (q (w 0x4600984a30e46 0x16641128001170d 0x1f443da87cf0e7a 0xc9418880150fb2) (w 0x4e00880510946 0x9c4041810309d1 0x8b40bd890d164a 0x32039c01100a2)))))) (q (q (q (q (q (w 0x1ad40c18185040a 0xc72044c0b1013e 0x50c405863f0bf2 0x14403988db0147) (w 0x1edc25183250022 0x4c04484510eb2 0x4402884a3064a 0x1cc3ab4013894a)) (q (w 0x12942518015003e 0x4403983728113 0x16c321861480e7 0x30e15b832300fa) (w 0x136406ec3c10695 0x1a2c18e8ad9095e 0x41c0f640f18c7e 0x41e11681ad00ca))) (q (q (w 0x3c425780dd0729 0x30c083880b0d16 0x11d40c7879a8187 0x108411680f111f2) (w 0x30e0618119056e 0xc7408c805b0c85 0x1f843db85f90f2a 0x4402880730186)) (q (w 0x272a039c0890026 0x9c453481030416 0x442d88599191e 0x12942d1823f10d2) (w 0x137c070875e8187 0x226c2a98ad9083e 0xc7432186471046 0x1d6406183890e9e)))) (q (q (q (w 0x22403987630ea6 0x129400880510026 0x23bc53c8a9e8027 0x44028801300f2) (w 0x5469181068027 0xcfc19840738946 0x574647408993de 0xbbc66840c38022)) (q (w 0x30c00a40dd8022 0x7d406e40c38946 0x2d8c05586b481bb 0x37411680b9191e) (w 0x3760a980110b62 0x1eac3c6827d0dfd 0x564176864c81c3 0x3c611683a50902))) (q (q (w 0x3740d1845901c2 0x11640a980c30346 0x4c2d1801100a2 0x1e9c06e80f081c3) (w 0x11642d1801100a2 0x37600980e10346 0x223402a838104c9 0x1eac3d885bd0686)) (q (w 0x128c0a980c30b62 0x1e9c008805108b2 0x116413d80df0b46 0x37400880510026) (w 0x12044c181d08187 0x441d280b9191e 0x44028821502a6 0x4043d640b988b2))))) (q (q (q (q (w 0x3863d587b10b7a 0x11440418b9d0031 0x120404f81590c9a 0x38411683a50702) (w 0x5422c801100a2 0x4c06e80c30172 0x28c3ca40198946 0x5400c87b70f4e)) (q (w 0x4402884a30172 0x168c06180dd0026 0x1bf40f689ea8033 0x12459d800c813f) (w 0x1e400c40a38b62 0x29e454883648173 0x6405c822d1722 0x116400880510b62))) (q (q (w 0x129427f40198026 0x14406f80b98032 0x30e00984590022 0x137c12880530791) (w 0x1d643ab875f08da 0xe0428e84a5140e 0x30c05c83a50582 0x4402884a30032)) (q (w 0x42009c01308b2 0x33a4009801981a2 0xc3c00880510026 0xd6c00840138026) (w 0x2e613d820280a7 0x16ba061c4cb0b62 0xf1413140d1893a 0x1440fc80130946)))) (q (q (q (w 0xb1c00640dd8022 0x37e008805104e6 0x3863f783170e21 0x2da044c08908a2) (w 0x1d743af88a708a2 0x22614280890ec6 0x2de38083170f75 0x1f72044c0890ea6)) (q (w 0x1edc3ac87071706 0x37c027849d0112 0x14c081811f1832 0x440288c8f140a) (w 0x374251801f094a 0x64c0ca815a80a7 0x13dc055848b0052 0x2de41178b471852))) (q (q (w 0x634291836b148e 0x128c2d88a6f04ea 0x1274252801100a2 0x15a06fc013009e) (w 0x9bc06040f18232 0x86a060c31f063a 0x202c44d81ad15da 0x2da085c63f0c8e)) (q (w 0x3064024810b0182 0x7c00980f10112 0x129402980dd0946 0x11441b140b7850a) (w 0x3063a987630e9e 0x95404184e90099 0x11f42b8851104ba 0x2dc044800903ee))))))) (q (q (q (q (q (q (w 0x1442d880c101e2 0x374251801f0022 0x13c24e84a500a6 0x13e06f82850026) (w 0x1c1c3ee80f115e9 0x13c3db87590bf2 0x7c252801301be 0x30a027c0530946)) (q (w 0x4402880130a46 0x83442d81608113 0x209c041825b019a 0x9cc00985b10996) (w 0x440e4804500a2 0x141401c40458702 0x11201cc0130b52 0x7c1e580c101e2))) (q (q (w 0x129404480a30946 0x3f41fe848b0072 0x9cc163800d02e6 0x14402788ad0026) (w 0xc54029849d0022 0xc6c49183be808b 0xd0c459864911f2 0x204c37086d701e2)) (q (w 0x1f6c3f087950bf2 0x11415287b70eb2 0xe0401c80d10ae6 0xc5424e81730916) (w 0xb1c051800d07fa 0x13c0448273115a 0x129400880510b62 0x14c06e84a3003e)))) (q (q (q (w 0x149c2bc40398026 0x162c022c46f14f2 0x4417d80130022 0x17aa01cc039009f) (w 0x2a9c5da800d023e 0x440288013052e 0xf3416e8b7280a7 0x28e5fb81048113)) (q (w 0x41a058c0b10209 0x4402880e91182 0x2de2518053002a 0x23e41e6868b15d9) (w 0x2d204fc09f0dfa 0x4c11680a30306 0x1e6404f801100a2 0x14c25180150f3e))) (q (q (w 0x1c2a04fc0dd0072 0x540708089016e 0x132051c4a300a6 0x414058808300ea) (w 0x4402880130146 0x5404f811901ba 0x4e251803900a6 0x137c1e0888514d1)) (q (w 0x208c44d859315da 0x129418e86430c8e 0x128c029801508a2 0x4c3a987630712) (w 0x4e01c8053094a 0x1e542fc8cbd00e5 0x14400987b70eb2 0xe402984a50022))))) (q (q (q (q (w 0x24ac53b4013809e 0x6600c80128073 0x4c0088ce900a1 0x46009830f0032) (w 0x4e25a80cb0d41 0x291200cc0110db5 0x44574404f8022 0x14e162871e80a3)) (q (w 0x2bb2039c28119dd 0xf2c32380011136 0x1c629880708003 0x34a04fc0110b65) (w 0xf1424d83f30cbe 0x10f43d340a38022 0xf843f940b18f62 0x12fc4f940b5887a))) (q (q (w 0x445e840b7897a 0x30e08a81ac8183 0x1dc2065c57f003d 0x308a066c1d9048a) (w 0x116439d80d18022 0x122206ec05101a7 0x440b181690552 0x18740f2853a81bf)) (q (w 0x2409486cb04d2 0x68c10a8585000a 0xf2c41b871d09c2 0x38600887ad0f56) (w 0x407086150f19 0x1ea419180410e6e 0x4402880dd0f5a 0x38613782ac81bb)))) (q (q (q (w 0x37207ec22509a1 0x37603e80370b46 0x1aa082c01119cd 0x78c39f41078c2a) (w 0x4ec2c2410b8022 0x25c41341158022 0x11042ff87ad0166 0x1e9c39b816702ca)) (q (w 0x78c59f81030702 0x58c1c1857f0832 0x180a08fc0110ed2 0x3c3b487370242) (w 0x2b02090c0110b0a 0xf8c1c084b111a6 0x48424e81e30912 0x7c1a1816308a2))) (q (q (w 0x41400287ab023e 0x3743d887a70022 0x6944e5412180a2 0x50e22883cb0dde) (w 0xd0c09087ad0f4e 0x1ec408f801f0f56 0x1852090c05101ba 0x4408c8451053e)) (q (w 0x1e3400f87b10f4e 0x58c06e811f0242 0x16bc2058c56823f 0x341c295849d03c6) (w 0x48600885370e92 0xa7a0a7c1150afd 0x58c18f892d034a 0x291c2a341538022)))))) (q (q (q (q (q (w 0x97c0acc011133e 0x8ac0a7801f02a6 0x1418181630b0a 0x1cea0a9c011020a) (w 0x2d740adc6c30816 0x41409081530216 0xb32085c16902c6 0x19c409486490de2)) (q (w 0x1f840c588470e9a 0x1400f800d0402 0x1ab4130851b07c6 0xe041c6849d03c6) (w 0x1fbc06f87490fe6 0x37e008816902c6 0x237c3a283430285 0x69419841218346))) (q (q (w 0x1332094cb9d0796 0x19b44278ca303de 0x1a84305867d096a 0x13cc07a80c70962) (w 0x5b409487710fd6 0x12241f1838102d6 0x7c090849d03c6 0x16140a7822b001e)) (q (w 0x44157816902c6 0x1435687dc81eb 0x42c06f80f501a2 0x37e08f80dd00a2) (w 0x32e08181190195 0x3d62eb873512b2 0x78c0ac827502b5 0x211a085c011093a)))) (q (q (q (w 0x10dc33e87e10cda 0x1fcc3cf81190686 0x2bb2090c3810fde 0x192434586151862) (w 0x11440cc8681118a 0x3c449a87948253 0xf8c00f81210252 0x78c085848904c2)) (q (w 0xc0406f80f5093a 0x68c0b1811f02d2 0x37e00880dd00a2 0x116c48a889b01b1) (w 0x2974322864708ae 0x3661e584e10c2a 0xf5407ac26f0b8d 0x4860688004823f))) (q (q (w 0x14cc13d823d0629 0xdac1e086728253 0x1e9a0a7c0110882 0xcf462e4153822a) (w 0x54c4d3844911b2 0x1ec408280050136 0xb0a0aec0110706 0x9443d341618022)) (q (w 0x112c4a8833d0702 0x54c09589a70892 0x1ec41c1815d0f5a 0x97c0c441538022) (w 0x148c29580550a2e 0xe043368baf0782 0x26c0d586d50bee 0x7c1a18105000a))))) (q (q (q (q (w 0x18020aec7ab02a6 0x25d413b84b50cb2 0x27a20b2c1ab0bea 0x17fc05983690222) (w 0x24404b801f0ed2 0x7c1a1815d02ca 0x2463d887ab02a6 0x23645a3815b0909)) (q (w 0x14ac52380550406 0x15600885230996 0x202c31f831f04be 0x26c06e81050356) (w 0x2ce06f8105000a 0x54e01280d10cf5 0x443f9877f14cd 0xe0407e848482b7))) (q (q (w 0x1ab40d384f31756 0x7c0ad80d1000a 0x19b42fa88bf02a6 0x6ac405868b0bee) (w 0x441af40fd8022 0x144059809101fa 0x12c2048c0dd01be 0x1614115843d0cf2)) (q (w 0xe0c0a740fd8022 0x45e08b836a829f 0x269c1b588d90535 0x7a0a9c0110706) (w 0x54e081815301e2 0x41c3f981610fc1 0xe0c0d5880b0c7e 0x112c247865c82b7)))) (q (q (q (w 0x1cb20aecad907c2 0x42409589a703aa 0x1a5c2fd81a90206 0xe0c3f987e102ba) (w 0x18fc08341658022 0x25440198b1e820f 0x40c4d3844916a6 0x594083880b0352)) (q (w 0x20c04d80050a66 0xe0c035808702b6 0xf2c27240338022 0x100c3f080b51682) (w 0x1e7c1a1824f13ea 0x1443f487ef0fe6 0x17dc33680b30122 0x37c0d4880b0d16))) (q (q (w 0x3a456c87ea820f 0x17e4273415b88a2 0x22fc345810702b6 0x3c40d485f51016) (w 0x37c0288033003e 0xce05980dd0122 0x1a2c1df838101f9 0x17dc40588bf0cda)) (q (w 0x42c39c40918bea 0x2ce3d0816302d2 0x6ac00f8bc30121 0x414002809b029e) (w 0x2cc02887bb0f82 0x7a048c0dd0066 0x17d445f80e91532 0x2cc04881530352)))))))) (q (q (q (q (q (w 0x1443dd87c10a56 0x24601987b701ba 0xde400f8bc30285 0x1e840b181690e72) (w 0x2eb409040b38022 0x3740d1838302c2 0x27ba06fc0330f7a 0x7a083c45102be)) (q (w 0xe54059810701be 0x1dac06e80910f7a 0x1edc02887bb0f82 0x25c06140338066) (w 0x25e08280048123 0x1a5c2fd88ed0359 0x2ce008868b11f2 0x19841de834101c5))) (q (q (w 0x209c2fb83850cda 0x1e401940c3835a 0x1034278859a81bb 0x24fa06fc0110706) (w 0x2d9a071c52313b2 0x20c4221844707de 0x7c2d1871d00de 0x4408181190212)) (q (w 0xf34039864e820b 0x196c0c3407388fe 0x124c248838101d6 0x1cc25683bb091e) (w 0x202c336868b13f2 0x1466986cb0bee 0x1ec402087370182 0xdc08285a30f52)))) (q (q (q (w 0x7a039c0110346 0x1cc081811901ca 0x92c17f82bc81cb 0xcec003814a820b) (w 0x4140f283b7177e 0x14c41e280a3010e 0x21a051c005004e 0x3e2082c027078a)) (q (w 0x11fc202852d106a 0x10cc1cb86ff0782 0xda4058808915da 0x1e9c4fc8105003e) (w 0x186434580a30f62 0x202c41185c5117e 0x334c04d85f50bee 0x39403980c1000a))) (q (q (w 0x9c15b807380f2 0x9c03980570113 0x14443879a80af 0x236c02b80c100e2) (w 0x1cc044806b0f2a 0x20ba02bc079004e 0x1c60cd81af05fe 0x77c00940738136)) (q (w 0x2260b180ca8027 0x202c3f5868b02b9 0x28e04d81ad084e 0x1fbc45f868b02b5) (w 0x29dc21385f51016 0x1e4051801f0136 0x168c18180890602 0x1f6c46b84268147))))) (q (q (w 0xc0418180890146 0x2d4a044c5a30346 0x32c1c183131856 0x7c08180570346) (w 0x28e2d180110232 0x168c039815d15dd 0x2c60d4880b0d16 0x22fc039815b1941)) (w 0x6a4405868b0bea 0x1e400280b1003e 0xe7 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11843354693005562617885),(2,1425454),(8,223),(9,513464784553852934),(10,14362787926),(11,74960485185573317101117504),(12,1974503),(13,15238852603523117629471),(14,118207768879242),(15,14362820694),(16,8560262142083443318919),(17,14429347855),(18,131955825238128),(19,1581239),(22,58035339139938382456430656),(24,1121499123834839191),(25,136352328269855),(26,41210571101595367365678629146781139079),(27,12483190880),(28,3209985700643714883598),(31,8782565635006407006921443971874822),(32,122058274218099),(33,1040449172807925874),(34,136903761535090),(36,16107331696),(37,1121512319182119027),(38,105562713768000),(39,241),(40,231),(41,846809020918896792027456340023),(42,1085469776590258290),(43,127006546542623),(45,1042382087327481035551121268758),(47,7932942225441410826304),(48,1080982120619196528),(49,126456320385126),(50,10552379831124628856854),(51,93696215596118192817561625),(52,64986884031213076791632016),(53,118209714733110),(54,8376924878735887951176224853385250),(55,122059549524083),(56,146093549099859670347962040334),(57,326709291321958590301548272191017981263894),(58,4464503914743111868430),(59,999901933895573618),(60,2039994),(61,74962256289212361784475745),(62,105565599457344),(63,2398324453952106733582),(66,963870386419859479),(67,1017931725769457778),(68,594280738954064911166817427483),(69,136903627317395),(72,157233854013447),(75,1974318),(76,1751926095852224527),(79,238),(80,8191070525740255682695),(81,7121280914421862096919),(83,11745353867),(87,95668115996815),(89,13024374211761324417038),(90,12987624852547017867351),(91,202317723639905),(92,8892402629995918647441),(93,4132543599405718667321),(97,153824745687191062400491398492737683701770),(98,13758709875),(99,1823976541990764550),(100,4868347812305910135883642096189487),(102,11142914320168420458531),(104,175),(105,132506587709555),(106,103669853657478479611355161),(108,299615645461945832277354676279),(110,12886425631),(111,136904634458226),(112,4169401060404111015953),(113,1085498367248040080),(115,1824012830304206920),(116,12618117938603604238358),(117,1747451636638908488),(118,100948995664982632263385158),(120,6863008513230136139799),(121,136899600736370),(122,4169432579004432842769),(123,7932942212246935855218),(125,1433759),(126,479174401786955554547556241564151975780439),(127,534854175943384603354314457224),(128,36574249303442874983710807),(137,11437373171306787553299),(138,8486470648441726771297),(139,132505580732530),(141,136903627735224),(142,238051851247663),(143,4169432588350281678865),(144,46),(148,596745134237871799779220529207),(149,118761685434482),(150,490943492311810092),(153,17530678889124769464139782),(160,963870386017198219),(162,127006881923186),(164,292764765259030550),(166,36574175471421786637598734),(168,127008022716563),(170,8006751720834031911056),(171,999917328266371207),(172,132502963568754),(174,1585385273985736801),(176,945818050664587278),(183,596759038729228549667041058872),(184,136904365752434),(186,131950657454192),(190,1035914782559297551),(198,16174751919),(204,103371643899066700337438802),(205,16624574865262352122691598),(206,827043686792081221253765259274),(207,56523849616816649693028366),(208,118211057508499),(211,12987588813306249216087),(217,12282372246),(218,16712081522),(220,16711868530),(222,8191322745461934268551),(223,87421711753358),(230,120960709116018),(238,130872972157190267312922638),(240,119309226369078),(248,2454456317570733481689763971014678),(249,131953878524016),(257,8892402629995918655633),(263,292760367212609574),(264,282281462375986494279235715106),(265,3800466176179932749849),(267,999917878961758355),(270,9150296712868308394014),(273,132505379938449),(274,1117024663345430617),(276,1342104577746755594),(277,6862796847897752903769),(281,1957934),(288,4169432588351825379376),(290,11142342363015744405542),(294,237499880882190),(297,74960485185573313074356254),(299,103371643899063401802555474),(310,1360122824748253201),(321,1342132616232787978),(322,16107307089),(324,72544035498902456233623639),(328,614090803521047506708350033967),(329,11289920815357093109778),(331,102816619585650),(334,8154406738768166010994),(335,97024488072050393146384406),(336,100067571810419),(337,130568453148416927244681254),(339,8855256894083166822423),(341,508942495175196686),(344,3800466176732372844561),(346,2454456317570585903229726376779798),(347,102266796138550),(351,102815008735374),(354,12618117929805699014681),(359,3800466176178858958862),(371,8486470663285670887574),(372,12618009843414642122777),(373,846823530906563873359207784503),(377,127008022519922),(379,31435871731103500308176927),(380,914284056576393230),(388,1544801199621603384),(396,842273747645841542),(401,136351925076083),(402,1117010367815245913),(404,450662767037652685659343888401),(405,67102836166855060108279895),(406,14765252747),(420,196828017123363),(422,999917324843499591),(423,968386080339574898),(425,4169428079252425007121),(426,128108541304966),(430,8855401009271242760281),(432,3210102802481504575502),(437,1974480),(439,4169256925423617753102),(440,9150296712870456139806),(442,136903694925910),(446,1598832846787936290),(449,14430134386),(452,9150449851754554531870),(453,120960373448863),(455,16711557234),(456,475423984420481293670821388302),(458,1080969470195408960),(465,14430150810),(468,14832836817),(470,9150449853955188408377),(471,100615582793866),(482,15504007282),(491,12987624847057311547472),(492,134705342660778),(495,16107839632),(496,193521630584924),(500,376370346118227030304310698031),(502,6288161053426657768778425201737759),(507,124808731189362),(509,2398324453402820730905),(510,14161174642),(511,963886882650996851),(518,16712114290),(520,34155991763778153507987503),(523,8191318250108308570227),(524,118211057238130),(525,4219216619733198971022679922016392),(526,113643491678320666228826199),(527,871562683991335565720900263966),(532,6899883986427813683231),(535,34154552733074675485499430),(540,118211258835059),(541,1761455),(542,1585333595798208599),(546,121510129188978),(554,1103499570611110003),(556,15436898419),(558,8191300209317694275598),(561,136903762043084),(566,1035914781552861214),(568,87421510402190),(571,680079281082327054),(575,1080966171660525626),(596,87971601793166),(600,1540287703315832914),(602,23757471843),(604,136905037152370),(613,15839436914),(615,4169401060402902851606),(620,9150666030035837517881),(626,100948995705517228201410630),(629,1974353),(633,1080990361923018823),(636,75263823593769874975285383),(639,102265185525790),(652,136901748514951),(660,13208337187767973240879),(671,12987624852550708895836),(676,842273196547858547),(689,118761685311602),(693,842274297670066290),(699,120959836577951),(703,118207835979890),(705,129755929460851),(706,8486502173637977514081),(711,136904701296754),(722,8191300177980471631886),(731,4317051569790614134802),(733,1747451634491162658),(738,3449143),(739,4169432579004432842800),(743,127558852329586),(745,9150621010532305518689),(746,999920076105867378),(755,3547417),(757,102816619348082),(764,1116998272918749241),(765,3547423),(766,91280983642259673844105254),(767,26576044090),(769,27381350458),(770,87971601784979),(772,106114617442457),(774,134152969150578),(775,3186987),(778,175929981149239),(780,3481903),(782,34155991687194967395319822),(783,3186995),(785,87971601719435),(786,127007149891627),(793,3547447),(795,1042382087290659613793833115686),(796,1121512317907263602),(797,13872496542762075086873),(798,16174915754),(800,842273747041992818),(804,3547457),(806,6899902032168378056819),(807,102264246001680),(809,3252579),(811,16711876722),(817,102816619257970),(819,1022573837773095336522956595222),(820,15168282811),(823,3514703),(826,14161469587),(831,3514711),(833,193528878473313),(835,29058670640),(836,1445717610041311280),(841,1116971880478531599),(844,117657945710681),(849,842273746773524627),(851,116010692010099),(857,91277921235013572783104045),(859,4464548965584940310583),(869,837756396002205711),(882,8855274904080005603375),(883,11843201539279130247199),(884,36574175471422335386845231),(887,508960090112966670),(908,136904768684215),(921,1974487),(925,132506319274158),(928,102264782872600),(934,136349643120727),(969,112163609108627),(1027,3383655),(1029,3383583),(1031,1585353937837031454),(1033,1117019159009239136),(1034,1117019161626460249),(1035,69518842983037269615321177),(1039,2941215),(1040,2398328957551734112270),(1041,3449209),(1043,4169401050506224386062),(1045,1117012018828288152),(1046,69521425950599285541626006),(1048,119311441690777),(1049,3383599),(1052,4464634536726706651192),(1055,1734183115005848895502),(1058,36573843430029008950460454),(1064,102816619348115),(1068,7084369466306188484638),(1070,12618036865013211652127),(1072,11142297321521979711530),(1074,1441214007528063023),(1077,8191322754810400415879),(1079,911230258850786995620417052720),(1080,770151273629868046),(1085,129754184671371),(1088,1080943082922696719),(1091,4169401058203879596054),(1092,74962256289195867029110840),(1096,292760366138703886),(1100,72541378780386344814633002),(1101,3514721),(1102,2892097),(1106,1504281447962853390),(1111,10671579270),(1112,3383607),(1117,2810167),(1118,2066283060076048801814),(1119,3449175),(1120,2810143),(1122,3383639),(1128,3547439),(1130,1771099121151404851214),(1131,86867861430287),(1132,1810632),(1133,1117010367546597430),(1134,1080950779504091151),(1138,8191196629278802469009),(1145,292760367212576782),(1146,118208238706835),(1147,87421577412742),(1148,3383631),(1159,13208413754460270542886),(1160,2398328957551734079502),(1162,3481969),(1164,4464621029226963197977),(1171,13872496542762679066649),(1172,6789122482487138918535),(1174,292760367212609550),(1175,1116976274834137143),(1177,1116998272919207993),(1180,13208332681418425950255),(1181,1080969473349263407),(1182,9150310227517561577527),(1185,999917878961627271),(1187,36574175471417937675730958),(1191,4827785482278861670450123669446678),(1192,122059885199560),(1195,13208332681419566800943),(1198,999920077649698963),(1203,102816283967647),(1204,136905037021384),(1208,1116998270905163831),(1210,3449191),(1211,999917328870465671),(1214,7084297404314104045593),(1218,16712106200),(1220,122059885076619),(1223,16175014092),(1224,136905573990601),(1231,14899847322),(1235,999917328870744214),(1236,1080982122229792827),(1253,3579064714900986707990),(1275,999917878962176135),(1276,193522167455817),(1282,12282175623),(1286,124259646652586),(1288,1657386792527863856),(1290,1288077325875011610),(1301,136353804386393),(1302,130857387704518),(1303,118210050842771),(1308,4169450602750334599185),(1311,1121530462130856089),(1314,1974494),(1321,999887088878010507),(1324,87421443268750),(1326,544992735422586936),(1332,1080950778497736734),(1336,29058670648),(1339,1288077325875011598),(1340,136903761952921),(1343,23018872888),(1344,999886538719502471),(1352,16711876821),(1353,11807033199947460124720),(1356,1949911),(1364,968386083359547545),(1365,1892567),(1370,183624683593798),(1388,193521630584920),(1389,23689961528),(1392,235852828254300),(1393,235852828254296),(1396,1892574),(1397,122060556165259),(1398,1585333595798167632),(1399,8855473083357954695207),(1404,226506979156015),(1408,72542633375177580191539238),(1409,2066283060076048801817),(1414,1589895470011703334),(1416,594272881453273220781851115656),(1417,8781519470032237764750),(1418,102816283877515),(1420,4169256925423617785887),(1424,122105197422654854925770786),(1433,436897547735875598),(1440,53332153016342),(1442,999918428382363802),(1446,98416425255046),(1449,8486502191235264069766),(1464,1346631267655188514),(1468,16175136944),(1470,100615985488010),(1472,8191178614880360054922),(1482,86871082655759),(1485,1035927976296177703),(1494,864777994169081871),(1496,8191142586633432514695),(1497,8191142586633432539271),(1505,1035945574924869696),(1513,36574175471427282584936465),(1523,968383331963191431),(1528,136902151110816),(1548,13624295558),(1555,127004197142558),(1556,130857521504398),(1557,837756402579759239),(1560,1080963972637270070),(1564,119311374590104),(1565,12953264273),(1567,1071950180943773742),(1569,7084369463005371957271),(1575,12322934004627232448526),(1576,8191178615430451511449),(1583,6715326496793754263686),(1603,968375087236694151),(1609,16175087786),(1615,2951812344557387202574),(1616,9150620988537844391975),(1617,12322888959833321889823),(1623,175929444278319),(1625,4169401060404111015983),(1627,819741997224288271),(1628,216198623187427350),(1636,175929981149209),(1641,157233317142550),(1642,8191142586633432547473),(1651,16175055023),(1668,508960090112925743),(1670,508966138030858287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568235 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x254047828b0025 0x204c03882bd0992 0x168c3ed87dd1736 0x17d42e2897500e6) (w 0x9c04480a30352 0x1e402b80d1000a 0x236c07888868027 0x1e543cd806b003e)) (q (w 0x142d180790026 0x2aa009c02701a2 0x30a405c81591856 0xc4c5bc84cb10f6) (w 0x9e429581a30a46 0x1ce00985a300e3 0x152044c1630afd 0x4c03985a304fe))) (q (q (w 0x73c02380fe8027 0xfe41f786e50676 0x1bc0b0861d1062 0x1e9c020802308fe) (w 0x1e43d887ad09c2 0x1eac068800503d2 0x46400f810300ae 0x9c3c681090e3a)) (q (w 0x251a023c0110026 0x11c23f86cb069a 0x68c0818119003e 0x1eb403c87b10f4e) (w 0x1e34068800503d2 0x15c00987ab004e 0x17406140478022 0x20fc41384090726)))) (q (q (q (w 0x11fc36584cf110e 0x1e9c3d481a3008e 0x34400281e90f5a 0x4c3d580270f1a) (w 0x30ec071404780ae 0x14ac22c873b04f2 0x88431e834e80bb 0x6ac2fb86190496)) (q (w 0x339c00281e90d96 0x7c38e805d0112 0x68c08181190212 0x9c3c680570f56) (w 0x1760088013008e 0x15c02380d300e1 0x8a4001829280df 0x1714307861f057a))) (q (q (w 0x8d416a85f50b76 0x32e445e8cd3107e 0x1bc00281e90d96 0x1ea40d1805d01a6) (w 0x1e3402b87ab0ed2 0x4c03c87b1004e 0xc241624003808e 0x1bfa023c2db0027)) (q (w 0xc9a02bc7ab06a6 0x17639d8279031a 0x1392037c00309fd 0xf2c1f08343016e) (w 0x1ca2038c44f089a 0x44024800d1766 0x15c034801e80e7 0x1d043048c3b000a))))) (q (q (q (q (w 0x18c0f983231232 0xdc03780790b46 0x2c4a02bc45900ba 0x44529405d814a) (w 0x2265d9800c80d3 0x105a02bc05100ad 0x44005817f071a 0x5745868086811f)) (q (w 0x11b42288210812b 0x2ae04a80a3803e 0x1c54304800503d2 0x9c3a5891909c2) (w 0x29a43af8c270eba 0x1e43b140b18006 0xc02b87590162 0x732058c011148a))) (q (q (w 0x23d454c850b053a 0x2de01380870706 0x1b6228806d0839 0x51c15c80d70b6d) (w 0x18ec16d80b9880e 0x3063938257021a 0x208c1a4806d0c12 0x179c31988c5100e)) (q (w 0x2b6434b868b0d1e 0x1c32061c451004e 0x2ec401782b100ba 0x1fac039800d021a) (w 0x29c29980c30092 0xcaa017c01108a2 0x3460c806902fe 0x181417a83131252)))) (q (q (q (w 0x1b406084510022 0x231440388230692 0x1a2c34785e70c66 0x11440138ad90d2e) (w 0x1a04319806680bb 0x2a04175872900d3 0x8441428623001a 0x1243b887eb09e6)) (q (w 0x1144017800500ba 0x15c05880b7003e 0x29c044402f8022 0x30ec388405d8022) (w 0x181402e800506a6 0x7c1a182111456 0x1dd43f983cb016e 0x15c058802f0fde))) (q (q (w 0x182461d8288805f 0x1a64023405d804e 0x7c1a1805d0e4a 0x1f6c3f08813016e) (w 0x2c402b802f0fba 0x11e1c78bf0805f 0x445748057005e 0x1384055402f809e)) (q (w 0x309c3ae80270e96 0x15e0018a690ebe 0x176013802f056d 0xd0c108804711b5) (w 0x1e543b3806b003e 0x17457480270f32 0x9c01787951862 0x18a017c04f0022)))))) (q (q (q (q (q (w 0xc8c16d8bd315d2 0x1eb438e86ff00f2 0x71c0e285a30022 0x11e01b802f00de) (w 0x142998a990145 0x1d8c3ae805703d2 0x11c001874b14d2 0x25440d889a680af)) (q (w 0xe0c54c850b091a 0x84202ec011010e 0x2e449340638686 0x1c9c3f782db021a) (w 0x208c1a4806304ae 0x179c31988c5100e 0x12bc34b868b0d1e 0x174036c01f1456))) (q (q (w 0x71c14281c5004e 0x1e4023802f00ae 0x10ec002405780a2 0x28ac1a1801280df) (w 0x1c94013805d003e 0x1d6449e87e1038a 0x1f7440987db0006 0x15c03c801115d2)) (q (w 0x445228047005e 0x15e0088446808f 0x122202ec0110891 0x4424640738022) (w 0x28e00884848113 0x6da055c0110885 0x444bb40b18022 0x2e6008886a816f)))) (q (q (q (w 0x27da060c011133d 0x4457540c38022 0x346008895c8197 0x2d1206bc0111701) (w 0x444a840e38022 0x3c60088b5281cb 0x262207cc0111501 0x442ea40ff8022)) (q (w 0x41e008882c820b 0x1ea085c0110b09 0x44628407b8022 0x51e00888e48287) (w 0x55a0a5c0111285 0x4466a414f8022 0x55e00885d282a7 0x105a0acc01109f1))) (q (q (w 0x44020415b8022 0x57e008845c8083 0xd20b2c0110b49 0x440de40358022) (w 0x5ae00889a682d3 0x1da050c0110141 0x4414f40778022 0x46008821682db)) (q (w 0x19e03384e10e51 0x8220b9c4e105d5 0x2a40024179847e 0x2b611f80ac8153) (w 0x2ba052c0a50009 0x8fc39d40af847e 0x54e0a9800482f7 0x120c3c23f0511))))) (q (q (q (q (w 0x107c00240a7814e 0x62e11f83288313 0x15207dc0fb0009 0x4a40024055847e) (w 0x91c3128798800b 0xe04135818b1472 0x1a5c468808d1666 0x4a61e6845f095e)) (q (w 0x1c6c094804f0f35 0x71c37e8121038a 0x1e54001874f005e 0x1e7a001c027008e) (w 0x11c013800300f2 0x164c57186de8007 0x3643af402f89c2 0x1d743b187590eb6))) (q (q (w 0xc01983890ea6 0xcc27f4047855e 0x62400a40d98006 0x226c3ac8005022e) (w 0x11c06c86150c8e 0xcc3b18753055e 0x255c00a40058006 0x140bd8a990966)) (q (w 0xabc30a863f100e 0x1d74023852b0ea6 0x1600180330ec6 0x54a019c00300f9) (w 0x193c07c81c3115e 0x2464432811f0e82 0x138402087370002 0x1ea43d387ab0f5a)))) (q (q (q (w 0x142d1803305b2 0x190a023c0d30646 0xeb43d088650c6e 0x1ec42708003055e) (w 0x2a643da407d83d2 0x2964006822b00c6 0xe5448c871f009a 0x1dac3dd87b70f7a)) (q (w 0x114452e404d8006 0xb641578a99002a 0xf5a06cc4e101a7 0x3641e5806f15b6) (w 0x29c023804d05b2 0x297206cc0050466 0x47e0068a591456 0x3d614280f50e0d))) (q (q (w 0x1f3c3928a2b0025 0x29407c811e8027 0x1f3c1a180f50026 0x3643ed88131532) (w 0x8cc053804d05b2 0x392009c005008e 0x2dc0b58c3f0a22 0x8cc4d48087026e)) (q (w 0x5ca052c0a90f5a 0x18c14280f914fe 0x34c11580a5002a 0x1dc402487eb001a) (w 0x13416c80130fba 0x1415780a7008e 0x1bc03640138466 0xff40af808314b2))))))) (q (q (q (q (q (q (w 0x1f841e588f7001a 0x1402380a70fe6 0x3b2026c013055e 0x38431f849311f2) (w 0x3e43a48711063a 0x18c226844f037e 0x1bc00a806d0686 0xc3e0804d0152)) (q (w 0x1f841e587e90eea 0x1402387ef0fe6 0x57a026c013055e 0x341fe8a590106) (w 0x1c400a406d91ee 0x226c257806f82ba 0x191432388f9122a 0x1c44137831f0c7e))) (q (q (w 0x134497806d01f2 0x1415780a7008e 0xf2c3f780030f82 0x4e00987f30fc2) (w 0x1ed4026c45100c5 0xe5427081e9012a 0x1dac3dd87b70f7a 0x10ba036c2af0006)) (q (w 0x7a403e886105fe 0x219431f883304d2 0xf2c0ae83d680fb 0x2194323889b00fa) (w 0x1aaa04ac013008e 0x12cc19e893914e2 0x26a4043813700ba 0x12400687ad055e)))) (q (q (q (w 0x19c45d82ea810f 0x211414280f90fd6 0x21c00a834300c6 0x1dc416c800d0456) (w 0xabc57787eb0092 0x106435b801480cf 0x5fc196838d091e 0xb64002809500ce)) (q (w 0xabc009804700da 0x1f6c03e87dc800b 0x11c03682d9000a 0x1bc56c40058026) (w 0x1a1c33886970d92 0x1fcc13487ef055e 0x143f080030f82 0x2bb2002c0470026))) (q (q (w 0x12009c45102de 0x88c1b54067812e 0x1b629184cb022e 0x10f404c840501d5) (w 0xf1c12481130962 0x18cc33f889b0786 0x1aac354806311a2 0x1b400a895708a2)) (q (w 0x1edc0f4805504be 0x1dac3dc87bb0f82 0x11c15780030f42 0x14033817b0966) (w 0xcf4081805c80df 0x14023806c80bb 0x4c4ab87da80fb 0x201c44d807d002a))))) (q (q (q (q (w 0x185416c863f0c8e 0x12cc291852b055e 0x1bc002806702f6 0x1a1c355895680fb) (w 0x154036825f002a 0xabc037807d0fde 0x19c0bd84b3008e 0x17449c4005800a)) (q (w 0x7a445888070576 0x14e5e18052808f 0x138443286490545 0x17606e875080ab) (w 0x28a002c0790009 0x113405d406787c6 0x16028800480db 0x4e30a889d0025))) (q (q (w 0x502037c10d00b5 0x137c2e7407d8386 0xc02e408783ca 0x25619e805680bb) (w 0x147444d86830971 0x25e6578d0d0c8e 0x28e3a987590ebe 0xfa2052c005056d)) (q (w 0x29e3ee87db1456 0x1d3a054c1570f6d 0x2de002800301ba 0x1d4a02ec5a300b9) (w 0x90205dc00301ba 0x1d8c03d84e10456 0x28c3ae875f0796 0x1d7c3ac8c2704d2)))) (q (q (q (w 0x17405b80bb01ba 0x3ec02ec0030242 0x1b244378864816f 0x1cdc0ee80010d2e) (w 0x10401187a908fe 0xcc13483230b46 0x29402e8139016e 0x774126404180f2)) (q (w 0x2ee0568a58814b 0x10405b83251a11 0x1ca2019c0790066 0x1063de80f91992) (w 0x292019c03303e5 0x9a41428707011a 0xcc01b408d8fba 0xde002806a8067))) (q (q (w 0xe0c01782d1020d 0x1f0400187bb0456 0x2de03d81390006 0x4e4095844b1a11) (w 0x1740198037016e 0xde01980df0242 0x1e64031809711b5 0xc3c787671862)) (q (w 0x7c0908033000a 0x1343e04097806e 0xc3b583950f76 0x28ac07c8692809b) (w 0x13843ba40b788a2 0x29405b80630822 0xf2c13481350686 0x1fbc2288d0880c7)))))) (q (q (q (q (q (w 0xcc03d804d00c6 0x25c01b801f0242 0xde028807900ba 0x10449d888103b9) (w 0x4d400187bd0c92 0x3aa020c0050f36 0x36c20283bf0132 0x2d42188381156a)) (q (w 0x89427980fd01d2 0x1a5c4fc8025003e 0x1ec02086710d02 0x1f943b8805d0fd6) (w 0x48401980050f36 0x1e402880370fe6 0x112c16886e8806f 0x1061c1812b020e))) (q (q (w 0x3e40e188af0285 0x7c0538343011a 0x1f7400187b70082 0xcc002879500ba) (w 0xdc3f081210fb6 0x4e409280a6803f 0x1e5402e87e1003e 0xc01b87b7000a)) (q (w 0xe02880790242 0x56a002c0e71641 0xa00fc0890cea 0xce17e8003809e) (w 0xa01bc30f0005 0x8c400140418622 0x1760c28002809b 0xa031c1830005)))) (q (q (q (w 0x604001407982ee 0x236186800280f7 0xa04bc2970005 0xc2c0014099860e) (w 0x2de0658002816b 0x180a065c0330bfd 0x19a400140d38066 0x346068800281b3)) (q (w 0xa06dc6a30005 0x41400140dd81fe 0x39e019813281c3 0xa075c5eb0005) (w 0x214400140ed945e 0x3ee0a3800281eb 0xa07ec6410005 0xe2c00140ff962a))) (q (q (w 0x41e2bb8002820b 0xa086c5490005 0x193400140318062 0x45e0cf80028227) (w 0xa06ac03301a9 0x1834001411f8852 0x4ce33180028253 0xa02fc05f0005)) (q (w 0x15ac001413992ce 0x50e01982828283 0xa0a3c4390005 0xb400140f781ee) (w 0x54e18c8002805b 0xa0abc5190005 0x5a4001415d8342 0x5a615f800282bf))))) (q (q (q (q (w 0xa019c033007d 0x184001403f80ee 0xe032800280c3 0xba032c38100cd) (w 0x1d743b1838908a2 0x21743f7402f8ebe 0x66446d84510ec6 0x1c456c4067802a)) (q (w 0x1de06a82c480e3 0xce08c80910065 0x1fca029c0530f81 0x2463cd87bd0c2a) (w 0xc720b5c3ed0f29 0x1114070416f8dce 0x13f407140e187fa 0x3442d5859d130a))) (q (q (w 0x38e134892c81a3 0x5ce0ad814f0019 0x5aa001c1190005 0x542e288bf00ce) (w 0x32bc001878e82d7 0x94c0b586430bea 0x32cc44c4003802a 0x5740b98933002e)) (q (w 0xf8c24788d90006 0x27c287808900e6 0xe0908221009a 0xd8200bc0e3002d) (w 0x47c04d878f1786 0x5a0b5c01504a6 0x5ac011815d02e6 0x157c039848f11b2)))) (q (q (q (w 0x13404f80030a1e 0xe09082210132 0x20cc00a80230495 0x1ef426c863f02de) (w 0x1d7c3cd8aef0122 0xdc11081210006 0x2f0c1c887528007 0x5f200bc015175a)) (q (w 0x1ce134824710c2 0x25d44188095121d 0x46430b871f002a 0x20fc2fe81030212) (w 0x1f043c78bad03d2 0x25609087530f76 0x1ce039883315f1 0x9a40398cb71259))) (q (q (w 0x48401b80c5012a 0x18fc04840738006 0x2bbc46e824b1066 0x1ce090803700e6) (w 0x1edc19e83cb128d 0x54081883100ae 0x2c0c17b88bd0e3e 0x1384090878f03d2)) (q (w 0x584353808c8123 0xdc3a98bad0f6e 0x1f6a04ac0030242 0x16407387e30002) (w 0x20840f481e7021e 0xb64432836f1222 0x6090826903b6 0x9a40008ca111e5)))))))) (q (q (q (q (q (q (q (w 0x254039809b0242 0x30c43ca40018242 0x1a1c27086c90a86 0x9a400087990f3e) (w 0x152000c121012a 0x1d3c3b1885903d2 0xdc04a80010eba 0x12408940018242)) (q (w 0x46a000c0030002 0xcea001c01505f6 0x29e41d180ab0096 0x42408c871f002a) (w 0x12e3c780c10206 0xaf42af811b002d 0x22f42fa82d10b8a 0x1e3c0f4804b19a6))) (q (q (w 0xdc09087530f76 0x24b2025c0c10002 0x12c13482210136 0x23cc09040558242) (w 0x1ce09082690136 0x22e00a808b0225 0x1c9c04581191121 0x1cc0f4809b00fe)) (q (w 0x12c134800100aa 0x38c09040558242 0xcf40ce83bc80e7 0x16400d80570cca) (w 0x2444410863f0206 0xb4402cc26910ca 0x1d9c09080150236 0x1fc627879480ff)))) (q (q (q (w 0x32dc343867100e6 0x402a879903c2 0x48402582690182 0x1ce155812080ab) (w 0x226c35e80710eb1 0x218430d88330cde 0x24e203fc12104d2 0x10bc31f855d100e)) (q (w 0x50a045c1e910ca 0x343404ac23916e2 0x1fc04582d30eb2 0x8c049801508da) (w 0x1d743a781e900e6 0x12c02a874b0eb6 0x464001404b8242 0x23741fd883f0e52))) (q (q (w 0x1e6c3af80010442 0x30401b87bd15de 0x124089804b0242 0x324a000c04f0096) (w 0x32bc5d64003816a 0x2e44b8404b91ba 0x1eec150811e80ab 0xdc03181210fd6)) (q (w 0x1ce22c80010006 0x7a40cd855d12ad 0x25d408c812100e6 0x40b18a150bea) (w 0x2854405863f0096 0xc01b81630242 0x2c42025c4590002 0x20c401d814f0296))))) (q (q (q (q (w 0x1ef400683fb0e52 0xee090893b04be 0xcec24183d91321 0x3642318a910186) (w 0xcf402a407f88b2 0x1fc3e0890f0122 0x20401d8269001a 0x7a4124824b0442)) (q (w 0x17dc4ba861900e6 0x5401181ab0bea 0xdc00180d90096 0x48403c806300ba) (w 0xee000816308b2 0x1d4c13481e911e5 0x254344404b8242 0x1561348245195e))) (q (q (w 0x19bc44d86bd00e1 0x29a402a861b1066 0x11b404582d30eb2 0x12c0118093002a) (w 0xdc3a980030ebe 0x1d2c3ad875d03d2 0x422c81210076 0xe22c80028077)) (q (w 0x4843cd82a1022d 0x18c01b878f196e 0x48401d874f0006 0x3343b540018002) (w 0x144000400383b6 0xee225880e8003 0x12e1c6804d0b05 0x2da02ac4eb15d9)))) (q (q (q (w 0x5641f0800d091e 0x59423183ef0166 0x2eb43db8395028e 0x48407680270f7a) (w 0xd5438c40718002 0xc4548805702b2 0x940a3811708c6 0x14403881210046)) (q (w 0x7ec4be40318002 0xcec0a788890e3e 0x42c08a816107de 0x1c601387c10f6e) (w 0x20ac01a80cf015d 0x58c0ec80590746 0x864410836f1632 0x321c0e9867105a2))) (q (q (w 0x7ec50281dd0366 0x9c00680810276 0x484134804101da 0x2dc2d6804a806b) (w 0x51c01a80708097 0x4018804b0046 0x96000802500a2 0x115438f844b147d)) (q (w 0x58416786ef0cea 0x2eb43db87b51786 0xc601387bb0f7a 0x55c0a9811f0241) (w 0xc40ab81750002 0x401281210096 0x1144080403180a2 0x1f043db87b5006b)))))) (q (q (q (q (q (w 0x1f8202cc7bb0f7a 0x28145158d09014e 0x484025811f02a6 0x192038c02700b2) (w 0x1a5c65184b1034e 0xc72032c6710d02 0x2c84343407385be 0x4440b380c700e6)) (q (w 0x19242fd8cd30356 0x1d140ba800f00ca 0x1fcc3ea82250fd6 0x1c43f2877111ba) (w 0x484020804b00b2 0x940288001004e 0x112c02b400f8062 0x29434b833d15b2))) (q (q (w 0x8c006813b03ba 0x9c3a9826901da 0x3d407780d0804b 0x55c00682f100c6) (w 0xd43b140318096 0x12c01287570062 0x1443ae81210002 0x1d640078a690ebe)) (q (w 0x3a2000c04f001e 0x2a2007ccd31182 0x440064025804e 0x400a815f08c6) (w 0x28407a800c8023 0x403d801116fa 0x2c401480ac8023 0x2f9c05640278952)))) (q (q (q (w 0x4840938aa908e2 0x9c0eb8a7906ea 0x104060804b0022 0x46000812100f6) (w 0x272a014c1370141 0x1c7c621839508a6 0xc621587b71786 0xd63238ae11735)) (q (w 0x88418f820f091e 0x2d340778139020a 0x4e202bc12104d2 0x32cc5cd405990e2) (w 0x13f410f88f305a2 0x1a9c082848f04d2 0x2f405f826900b2 0x15c23880b10106))) (q (q (w 0x12407d87930062 0x440908179001a 0x304000810d00a2 0x32bc01a820e80af) (w 0x5b418e403584d2 0x1ca43cd835d05ae 0x41424780350fba 0x14244b4833707fe)) (q (w 0x56c08180310442 0x2405080f90226 0x409080c100ae 0x1ec02880110856) (w 0x29640eb40358002 0x9c056800d0082 0x8202bc1210002 0x29e44b4847109fa))))) (q (q (q (q (w 0x56c0eb85090246 0x2408980410182 0x484086802700ae 0xf7c008842b0002) (w 0x86000807b006a 0x7c0a9850f0119 0x27c03d81570096 0x4008842b0042)) (q (w 0x11c403e84a88023 0xb43de401f813a 0x4086800c8043 0x5441fc82e6804f) (w 0x20e201ac0010262 0x3ec62189330cce 0x2bb4228868b00ae 0x1edc3c783950f82))) (q (q (w 0x15e00580110002 0x2ea031c74d1a11 0x1c92005c00b01f6 0x190c3f0879500de) (w 0x9a43a68a9300c6 0x2c024801100ae 0x5202bc1210002 0x9e0138057006a)) (q (w 0x5451589330569 0x11c408181370246 0x1e3c1ca87c1005a 0xb600487bd0f6e) (w 0x48401182a100b1 0x327a01ac0090002 0x48c14284710106 0xb4134806301f2)))) (q (q (q (w 0x40c3a6805a80af 0x20c383847101f2 0x190c419824704da 0x17e43ca88650c7e) (w 0x56c1c080570fc2 0x4841348035002a 0x44c1108011005a 0x15e00080270012)) (q (w 0x484014893b0069 0x40088027005a 0x2a4c03980048053 0x7c40b684930922) (w 0x1f9415387291682 0x327a002c7f30ee2 0x3e449d82851102 0xe040208745000a))) (q (q (w 0xa400a815b044a 0x88402b87dd09b2 0xb400481210226 0x1ec0008011004e) (w 0x7f406d40058002 0x17c047800d025e 0x1400880250002 0x12c0a98058804f)) (q (w 0x8e00081210046 0x54c02c808301ad 0x40908023011e 0x124025800c8047) (w 0x14090802304d2 0x1040aa4023804e 0x9e015814b190e 0xe0408e86710775))))))) (q (q (q (q (q (q (w 0x2c4004802702b6 0x4d423880830142 0x11c401080a1050a 0x56a010c009026a) (w 0x24013822505f2 0x843ee82850106 0x4d423880b10142 0x4400081210046)) (q (w 0x13c000807b000a 0xfdc0464001806e 0x4a4006804d01ba 0x16000840d02e2) (w 0x28c5ca893b1121 0x32004c0010242 0x400280f300ba 0x12e41d4841a800b))) (q (q (w 0x27c61c85010102 0x10432b838f007a 0x54018800902e2 0x42c780df010a) (w 0x3aa002c005000e 0xfc06f8157027e 0x263a003c00100a2 0x37c32b80051872)) (q (w 0x1600080070b1e 0x37409e8b4d01c1 0x1e00083830afe 0x158c069801b0075) (w 0xc09082690002 0x18fc32388331136 0x1c179888910ca 0x18400289330242)))) (q (q (q (w 0xe0c07840078002 0x1c0008aab18be 0x11c00d875c800f 0x32c0698653096a) (w 0x4090838300d6 0x219431f88330006 0x1c179888904d2 0x14499800100c2)) (q (w 0x32dc0d640038242 0x10d434085fb0066 0x10c51681e5067a 0x48429883c5184e) (w 0xe2003c0150002 0x1d7c46e879b15de 0x24cc44482911a12 0x1a042fd8cd28013))) (q (q (w 0x7fc0a2833d086a 0x28ac0048c27000e 0x4840018015010a 0x1eea001c0050002) (w 0x1d4c3db871f0426 0x1d8c06a82e8800f 0x1c543ac874f08da 0x21400c80070292)) (q (w 0x4840018733002a 0xe00289330002 0x9444482d10281 0x1d641b88d08800f) (w 0x8840b180fc8013 0x2404d8b191042 0x2609082690002 0x874075809b08ed))))) (q (q (q (q (w 0x409082690012 0x1f5416787ea8013 0x1d7c46e87dd0e52 0x484003800900c2) (w 0xc02780510002 0x1a40294003800a 0x6e2002c71f0f76 0x14444440078002)) (q (w 0x1e0038933009e 0x1c00a80510061 0x164a004c001036a 0x18cc36b82bb010e) (w 0xcf41748681118a 0x114c29883c5129e 0x2449987c1000a 0x1edc00380151886))) (q (q (w 0x1e3c38f81210002 0x45be80ea800b 0x262478106800f 0x25c00180ff000d) (w 0x160008005000f 0x15fc06e81370019 0x4603d838301ee 0x1ec04486390271)) (q (w 0x27c0b8850b0a1a 0x1e7a001c0030002 0xd9c40b812d0d66 0x28442e388150812) (w 0x9a429f83cb1a12 0x191448a863f1066 0x6643286471136 0x1f6c3f088130c6d)))) (q (q (q (w 0x409087951736 0x219432180510032 0x14090800100c2 0x1fca00dc0031266) (w 0x1e6c39484f300ee 0x48414880010032 0xc499800500a2 0x1c027801b002a)) (q (w 0x4c3b140038002 0x16291874f0eb2 0x42001c0370005 0x432b40078002) (w 0x460018001008a 0x235c3ee826911a9 0x4e3ac87b71736 0x24e200cc09b1221))) (q (q (w 0x13cc3f58a77103e 0x58200dc75f11ba 0x4845d6801707c6 0x8d4169837c802f) (w 0x20fc65c88bd096a 0x2bbc3f2801b0232 0x1d7c3de88dd0ee2 0x4aa00dc1210002)) (q (w 0xe0c06e8003003a 0xe1c072401d8002 0xe0c00e883108d2 0x32e200ec0030002) (w 0x9a400c82d91942 0x48408c8013002e 0xbc3ac4013802a 0x7400a801b0026)))))) (q (q (q (q (w 0x52009c01100a2 0x32dc1348c31029a 0x1ac3cf879b0f32 0x484009878f0f2a) (w 0x4e00880510002 0x3e3e0800f0f75 0x5e04d80750fdd 0x14a445e806d0869)) (q (w 0xf0c00b81e90686 0x25d403383e302ca 0x26c66985f5117e 0x3c00a81190242) (w 0x5408c85370242 0x14400880130e66 0x17e45cd88bc801f 0x540908119001e))) (q (q (w 0x14400880130e66 0x1d4c1c48004801f 0x1ccc00a852b001e 0x1bf2002c0110026) (w 0x48412f82670406 0x1a1c34b8054801f 0x429184cb001e 0x1e3c3ca879f0a56)) (q (w 0x443998015000a 0xfc1d740058026 0xc00080050266 0x1ef42708b00800b) (w 0x12b41c08008801f 0x4743388697114a 0x22bc00f800c8013 0x1e00380048027)))) (q (q (q (w 0xc07c80fb0026 0x7a40074013800a 0x3e3c787bb0f82 0x484001800b0019) (w 0x1341fb8a0c8017 0x3fc06e838d065a 0x5a40418008801b 0x484006800b0246)) (q (w 0xa1400280030002 0x1c00a8187001e 0x14400981210022 0xa1400380150192) (w 0x14409080131276 0x4940754007809e 0xc0008005000e 0x6e))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h39 h55 h59 h61 h84 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2568235 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z960,Z2117,Z3493⟩,⟨(R (R Z298 u66 66) u86 86),(R u84 Z1227 84),(R u109 Z2317 109),Z3724⟩,⟨(R (R Z511 u66 66) u90 90),(R u61 Z1466 61),(R u117 Z2727 117),Z3903⟩,⟨(R u109 Z660 109),Z1852,(R u126 Z3003 126),(R Z4025 u112 112)⟩⟩,⟨⟨(R u65 Z115 65),Z1023,(R u98 Z2158 98),Z3559⟩,⟨Z331,(R (R Z1285 u81 81) u90 90),(R u126 Z2375 126),Z3774⟩,⟨Z542,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2778 u53 53) u62 62),Z3926⟩,⟨Z719,(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),Z4050⟩⟩,⟨⟨(R u84 Z175 84),Z1130,Z2218,Z3615⟩,⟨Z388,Z1370,(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z562,(R u39 Z1752 39),(R (R Z2883 u55 55) u64 64),Z3953⟩,⟨Z805,Z2011,Z3327,Z4077⟩⟩,⟨⟨(R u65 Z221 65),Z1184,Z2247,Z3665⟩,⟨Z429,Z1410,Z2652,Z3864⟩,⟨Z617,(R u34 Z1803 34),(R Z2936 u59 59),Z3978⟩,⟨(R u18 Z894 18),(R (R Z2062 u103 103) u112 112),Z3428,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z969 u81 81),(R u34 Z2128 34),Z3500⟩,⟨Z308,Z1236,(R (R u109 Z2326 109) u125 125),Z3756⟩,⟨Z518,(R u94 Z1479 94),(R u117 Z2736 117),Z3910⟩,⟨Z671,(R u109 Z1887 109),Z3086,Z4031⟩⟩,⟨⟨(R u65 Z125 65),(R Z1048 u53 53),Z2166,Z3572⟩,⟨Z343,(R u18 Z1303 18),(R (R Z2456 u47 47) u64 64),Z3791⟩,⟨Z546,(R u34 (R u1 Z1663 1) 34),(R u126 Z2793 126),Z3936⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1942 98),(R u126 (R u94 Z3221 94) 126),Z4057⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1154 u31 31) u55 55),(R Z2222 u123 123),Z3619⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨(R Z590 u16 16),Z1770,(R Z2906 u128 128),Z3959⟩,⟨Z814,(R u39 Z2017 39),Z3337,Z4095⟩⟩,⟨⟨(R u65 Z231 65),Z1191,Z2258,Z3680⟩,⟨(R u65 Z441 65),(R u84 Z1425 84),(R Z2671 u20 20),Z3869⟩,⟨Z621,(R u34 Z1814 34),Z2958,Z3985⟩,⟨Z935,Z2080,Z3445,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u84 (R u82 Z1000 82) 84),(R u34 Z2135 34),Z3524⟩,⟨(R u39 Z315 39),Z1259,Z2342,Z3761⟩,⟨Z525,(R u126 (R u94 Z1536 94) 126),(R u117 Z2745 117),Z3916⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z129 65),(R u117 Z1069 117),(R (R Z2191 u47 47) u59 59),Z3578⟩,⟨(R Z351 u103 103),Z1344,(R (R Z2461 u16 16) u64 64),Z3799⟩,⟨Z551,(R u34 Z1723 34),(R u127 (R u117 Z2843 117) 127),Z3941⟩,⟨Z751,Z1955,(R u127 Z3260 127),Z4063⟩⟩,⟨⟨(R u1 Z200 1),Z1171,Z2229,Z3635⟩,⟨Z406,Z1394,Z2633,Z3848⟩,⟨Z604,Z1792,Z2912,Z3965⟩,⟨(R Z825 u112 112),Z2025,Z3359,Z4116⟩⟩,⟨⟨(R u65 Z238 65),(R u84 Z1213 84),(R Z2270 u112 112),Z3688⟩,⟨(R u65 Z449 65),(R u84 Z1429 84),(R u84 Z2680 84),Z3881⟩,⟨(R u109 Z648 109),(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125),Z4009⟩,⟨(R Z940 u20 20),Z2093,Z3460,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u84 (R u82 Z1010 82) 84),(R u98 Z2151 98),Z3540⟩,⟨(R u39 Z319 39),Z1277,(R u126 (R u109 Z2363 109) 126),Z3765⟩,⟨Z531,(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R u117 Z2751 117) u125 125),Z3922⟩,⟨(R u94 Z705 94),(R u34 Z1922 34),Z3117,Z4044⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u18 Z1083 18),Z2198,Z3591⟩,⟨(R Z377 u16 16),(R (R Z1364 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3817⟩,⟨Z557,(R u98 Z1739 98),Z2878,Z3946⟩,⟨(R Z774 u95 95),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3321,Z4071⟩⟩,⟨⟨(R u1 Z211 1),(R Z1179 u95 95),Z2236,Z3642⟩,⟨(R u1 Z417 1),Z1401,Z2643,Z3860⟩,⟨Z613,Z1799,Z2922,(R Z3972 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2056,Z3399,Z4122⟩⟩,⟨⟨Z267,Z1217,(R u109 Z2304 109),Z3716⟩,⟨Z471,Z1439,(R u84 Z2691 84),Z3898⟩,⟨Z656,(R u98 Z1839 98),(R Z2990 u62 62),Z4018⟩,⟨(R u84 Z950 84),(R u109 Z2103 109),Z3465,(R u84 Z950 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z961,(R u34 Z2119 34),Z3495⟩,⟨Z300,Z1228,(R u109 Z2320 109),Z3726⟩,⟨Z512,(R u61 Z1467 61),(R u117 Z2729 117),Z3904⟩,⟨(R u109 Z663 109),(R u39 Z1856 39),(R (R Z3015 u90 90) u114 114),Z4026⟩⟩,⟨⟨(R u65 Z116 65),Z1025,(R u98 Z2160 98),Z3560⟩,⟨Z332,(R (R Z1286 u81 81) u90 90),(R u127 (R u109 Z2420 109) 127),Z3784⟩,⟨Z543,(R u94 Z1644 94),(R u126 (R u117 Z2781 117) 126),Z3929⟩,⟨Z724,(R u98 Z1936 98),(R u63 (R u61 Z3137 61) 63),Z4051⟩⟩,⟨⟨(R u84 Z177 84),Z1135,(R Z2219 u123 123),Z3616⟩,⟨Z394,Z1375,Z2594,Z3829⟩,⟨Z564,(R u39 Z1763 39),(R (R Z2884 u55 55) u64 64),Z3955⟩,⟨Z808,(R u39 Z2013 39),Z3328,Z4081⟩⟩,⟨⟨(R u65 Z225 65),Z1185,Z2252,Z3668⟩,⟨(R u65 Z434 65),Z1413,Z2653,Z3865⟩,⟨Z618,(R u34 Z1810 34),Z2946,Z3979⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2064,Z3434,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 (R u82 Z997 82) 84),(R u34 Z2131 34),Z3505⟩,⟨(R u39 Z309 39),Z1247,(R (R u109 Z2327 109) u125 125),Z3758⟩,⟨Z519,(R u94 Z1481 94),(R u117 Z2738 117),Z3912⟩,⟨Z680,(R u117 Z1888 117),Z3091,Z4032⟩⟩,⟨⟨(R u65 Z126 65),Z1063,Z2170,Z3574⟩,⟨(R Z348 u103 103),(R u18 Z1308 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3792⟩,⟨Z547,(R u34 (R u1 Z1666 1) 34),(R u127 (R u117 Z2834 117) 127),Z3937⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1943 98),(R u126 (R u94 Z3222 94) 126),Z4059⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1155 u31 31) u55 55),Z2223,Z3620⟩,⟨Z403,(R (R Z1390 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨Z595,Z1780,(R Z2907 u128 128),Z3961⟩,⟨Z815,(R u39 Z2019 39),Z3339,Z4097⟩⟩,⟨⟨(R u65 Z232 65),Z1192,Z2259,Z3683⟩,⟨(R u65 Z443 65),Z1426,(R Z2673 u20 20),Z3870⟩,⟨Z630,(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z3987⟩,⟨Z936,(R Z2085 u45 45),Z3446,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u84 (R u82 Z1007 82) 84),(R u34 Z2137 34),Z3536⟩,⟨(R u39 Z316 39),Z1260,Z2344,Z3762⟩,⟨Z528,(R u126 (R u94 Z1542 94) 126),(R (R u117 Z2747 117) u125 125),Z3918⟩,⟨(R u94 Z700 94),(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1070 u81 81) u86 86),(R (R Z2193 u47 47) u59 59),Z3579⟩,⟨(R Z352 u103 103),Z1349,Z2488,Z3800⟩,⟨Z554,(R u34 (R Z1729 u2 2) 34),(R u127 (R u117 Z2847 117) 127),Z3943⟩,⟨Z757,(R u39 Z1959 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4065⟩⟩,⟨⟨(R u1 Z205 1),(R Z1176 u95 95),Z2230,Z3637⟩,⟨(R u1 Z411 1),Z1395,Z2636,Z3849⟩,⟨Z606,(R (R Z1794 u97 97) u103 103),(R u61 Z2917 61),Z3966⟩,⟨(R Z826 u112 112),Z2028,Z3363,Z4118⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1214 84),(R Z2271 u112 112),Z3697⟩,⟨(R u65 Z450 65),Z1430,Z2681,Z3895⟩,⟨(R u109 Z651 109),(R u98 Z1836 98),Z2965,Z4011⟩,⟨(R Z941 u20 20),(R u109 Z2096 109),Z3462,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u84 (R u82 Z1011 82) 84),(R u98 Z2152 98),Z3542⟩,⟨(R u39 Z320 39),Z1280,(R u109 Z2364 109),Z3769⟩,⟨Z534,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R u117 Z2752 117) u125 125),Z3923⟩,⟨(R u94 Z709 94),(R u34 Z1923 34),(R (R Z3118 u123 123) u128 128),Z4046⟩⟩,⟨⟨Z172,(R u18 Z1088 18),Z2200,Z3596⟩,⟨(R Z378 u16 16),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z558,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2880 u55 55) u64 64),Z3947⟩,⟨(R Z775 u95 95),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3323,Z4073⟩⟩,⟨⟨(R u1 Z212 1),(R Z1180 u95 95),Z2240,Z3644⟩,⟨(R u1 Z421 1),Z1404,(R Z2645 u123 123),Z3861⟩,⟨Z614,(R u34 Z1800 34),(R u61 Z2929 61),Z3973⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2058 u103 103) u112 112),Z3403,(R Z4135 u112 112)⟩⟩,⟨⟨Z282,Z1218,(R u109 Z2307 109),Z3719⟩,⟨(R Z483 u2 2),(R u84 Z1440 84),(R u84 Z2692 84),Z3900⟩,⟨(R u109 Z657 109),(R u98 Z1840 98),(R u126 Z2992 126),Z4019⟩,⟨(R u84 Z951 84),Z2106,Z3467,(R u84 Z951 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z962,(R u34 Z2122 34),Z3496⟩,⟨Z303,(R Z1232 u86 86),(R (R u109 Z2323 109) u125 125),Z3745⟩,⟨Z513,(R (R Z1468 u30 30) u31 31),(R u117 Z2732 117),Z3907⟩,⟨(R u109 Z664 109),(R (R Z1877 u45 45) u53 53),Z3071,Z4028⟩⟩,⟨⟨(R u65 Z117 65),Z1037,(R u98 Z2161 98),Z3561⟩,⟨Z334,(R u18 Z1290 18),(R u127 (R u109 Z2424 109) 127),Z3787⟩,⟨Z544,(R u94 Z1646 94),(R u117 Z2782 117),(R Z3931 u112 112)⟩,⟨Z735,(R u98 Z1937 98),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),Z4054⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1151 u31 31) u55 55),(R Z2220 u123 123),Z3617⟩,⟨Z400,Z1381,Z2604,Z3830⟩,⟨Z565,(R u39 Z1764 39),Z2897,Z3957⟩,⟨Z809,(R u39 Z2014 39),Z3333,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1186,Z2253,Z3670⟩,⟨(R u65 Z437 65),(R Z1415 u20 20),Z2664,Z3866⟩,⟨Z619,(R u34 Z1812 34),Z2947,Z3981⟩,⟨Z917,Z2067,Z3437,Z4145⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u84 (R u82 Z998 82) 84),(R u34 Z2132 34),Z3506⟩,⟨(R u39 Z310 39),Z1248,(R (R u109 Z2328 109) u125 125),Z3759⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),(R u117 Z2739 117),Z3914⟩,⟨(R (R Z692 u16 16) u30 30),(R u117 (R u109 Z1898 109) 117),(R (R Z3092 u59 59) u64 64),Z4034⟩⟩,⟨⟨(R u65 Z127 65),(R u117 Z1064 117),Z2174,Z3575⟩,⟨(R Z349 u103 103),(R Z1311 u30 30),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3793⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R u127 Z2837 127),Z3938⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1948 98),(R u126 (R u94 Z3223 94) 126),Z4061⟩⟩,⟨⟨Z194,Z1161,Z2224,Z3632⟩,⟨Z404,(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3842⟩,⟨Z596,Z1781,(R Z2909 u128 128),Z3963⟩,⟨Z817,(R u39 Z2020 39),Z3341,Z4099⟩⟩,⟨⟨(R u65 Z233 65),Z1197,Z2265,Z3684⟩,⟨(R u65 Z446 65),Z1427,Z2678,Z3872⟩,⟨Z632,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z3995⟩,⟨Z937,(R Z2089 u45 45),Z3452,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u84 (R u82 Z1008 82) 84),(R u98 Z2145 98),Z3538⟩,⟨Z317,Z1273,(R (R Z2354 u45 45) u62 62),Z3763⟩,⟨Z529,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R (R u117 Z2748 117) u125 125),Z3919⟩,⟨(R u94 Z703 94),(R u34 Z1911 34),Z3111,(R Z4041 u112 112)⟩⟩,⟨⟨Z139,(R u18 Z1077 18),(R (R Z2195 u47 47) u59 59),Z3582⟩,⟨Z353,Z1355,(R Z2513 u53 53),Z3813⟩,⟨Z555,(R u98 Z1735 98),(R u127 Z2850 127),Z3944⟩,⟨Z768,(R u39 Z1965 39),Z3317,Z4068⟩⟩,⟨⟨(R u1 Z206 1),(R Z1177 u95 95),Z2233,Z3639⟩,⟨(R u1 Z414 1),Z1398,(R Z2641 u123 123),Z3854⟩,⟨Z610,(R (R Z1795 u97 97) u103 103),(R u61 Z2918 61),Z3967⟩,⟨(R Z827 u112 112),Z2031,Z3395,Z4120⟩⟩,⟨⟨Z244,(R u84 Z1215 84),(R Z2275 u112 112),Z3704⟩,⟨(R u65 Z452 65),(R u84 Z1437 84),(R u84 Z2682 84),Z3896⟩,⟨(R u109 Z653 109),(R u98 Z1837 98),Z2968,Z4013⟩,⟨(R u84 Z948 84),(R u109 Z2097 109),Z3463,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u84 (R u82 Z1012 82) 84),(R u98 Z2154 98),Z3543⟩,⟨Z328,(R (R Z1282 u81 81) u90 90),(R u126 (R u109 Z2365 109) 126),Z3771⟩,⟨Z539,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z2753,Z3924⟩,⟨(R u94 Z711 94),(R u34 Z1924 34),(R (R Z3119 u123 123) u128 128),Z4047⟩⟩,⟨⟨(R u84 Z173 84),(R u18 Z1089 18),Z2203,Z3613⟩,⟨Z384,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨Z559,Z1746,(R (R Z2881 u55 55) u64 64),Z3950⟩,⟨(R Z776 u95 95),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3324,Z4075⟩⟩,⟨⟨(R u1 Z213 1),(R Z1181 u95 95),Z2241,Z3661⟩,⟨(R u1 Z423 1),Z1406,(R Z2646 u123 123),Z3862⟩,⟨Z615,(R u34 Z1801 34),(R u61 Z2930 61),Z3975⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2059 u103 103) u112 112),Z3412,(R Z4137 u112 112)⟩⟩,⟨⟨Z288,(R u84 Z1225 84),(R u109 Z2313 109),Z3721⟩,⟨Z486,Z1447,(R u84 Z2693 84),Z3901⟩,⟨Z658,(R u98 Z1841 98),Z2994,Z4020⟩,⟨(R u84 Z952 84),(R u109 Z2109 109),Z3488,(R u84 Z952 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z963,(R u34 Z2125 34),Z3498⟩,⟨(R u39 Z307 39),Z1235,(R (R u109 Z2325 109) u125 125),Z3747⟩,⟨Z517,(R u94 Z1478 94),(R u117 Z2733 117),(R Z3909 u112 112)⟩,⟨Z665,(R u117 (R u109 Z1886 109) 117),Z3085,Z4030⟩⟩,⟨⟨(R u65 Z118 65),(R Z1046 u53 53),(R u98 Z2163 98),Z3563⟩,⟨Z340,(R u18 Z1297 18),(R u127 Z2427 127),Z3789⟩,⟨Z545,(R (R Z1657 u95 95) u128 128),(R u126 (R u117 Z2787 117) 126),Z3934⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 Z1938 98),(R u126 Z3220 126),(R Z4056 u112 112)⟩⟩,⟨⟨Z185,(R (R Z1153 u31 31) u55 55),(R Z2221 u123 123),Z3618⟩,⟨Z401,(R Z1388 u95 95),(R (R Z2615 u55 55) u59 59),Z3831⟩,⟨(R Z588 u16 16),(R u39 Z1765 39),Z2898,Z3958⟩,⟨Z811,(R u39 Z2016 39),Z3335,Z4091⟩⟩,⟨⟨(R u65 Z227 65),Z1190,Z2257,Z3672⟩,⟨(R u65 Z440 65),(R Z1418 u20 20),(R Z2670 u20 20),Z3868⟩,⟨Z620,(R u34 Z1813 34),Z2948,Z3983⟩,⟨Z934,Z2068,Z3439,Z4147⟩⟩⟩,⟨⟨⟨Z88,(R u84 (R u82 Z999 82) 84),(R u34 Z2134 34),Z3517⟩,⟨Z314,Z1251,Z2329,Z3760⟩,⟨Z524,(R u126 (R u94 Z1530 94) 126),(R u117 Z2742 117),Z3915⟩,⟨(R (R Z694 u16 16) u30 30),Z1905,(R (R Z3093 u59 59) u64 64),Z4035⟩⟩,⟨⟨(R u65 Z128 65),(R u117 Z1065 117),Z2179,Z3577⟩,⟨(R Z350 u103 103),Z1341,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3794⟩,⟨Z550,(R u34 (R u1 Z1669 1) 34),(R u127 Z2841 127),Z3940⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1950 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4062⟩⟩,⟨⟨(R u1 Z199 1),Z1167,Z2228,Z3633⟩,⟨Z405,(R (R Z1393 u95 95) u123 123),Z2623,Z3847⟩,⟨Z598,Z1782,(R Z2910 u128 128),Z3964⟩,⟨Z820,(R u39 Z2021 39),Z3352,(R Z4115 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1202,Z2269,Z3686⟩,⟨(R u65 Z447 65),(R u84 Z1428 84),Z2679,Z3875⟩,⟨(R Z643 u45 45),(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z4005⟩,⟨(R Z938 u20 20),(R u109 Z2091 109),Z3454,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u84 (R u82 Z1009 82) 84),(R u98 Z2148 98),Z3539⟩,⟨(R u39 Z318 39),Z1274,(R u126 (R u109 Z2361 109) 126),Z3764⟩,⟨Z530,Z1606,(R (R u117 Z2750 117) u125 125),Z3920⟩,⟨Z704,(R u34 Z1916 34),Z3113,Z4042⟩⟩,⟨⟨Z141,(R u18 Z1082 18),(R (R Z2196 u47 47) u59 59),Z3589⟩,⟨(R Z375 u16 16),(R (R Z1363 u31 31) u59 59),(R u117 Z2525 117),Z3816⟩,⟨Z556,(R u98 Z1736 98),Z2859,Z3945⟩,⟨(R Z773 u95 95),(R u39 Z1971 39),Z3318,(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z207 1),Z1178,Z2235,Z3641⟩,⟨(R u1 Z415 1),Z1400,(R Z2642 u123 123),Z3858⟩,⟨Z612,(R (R Z1798 u97 97) u103 103),(R u61 Z2919 61),Z3970⟩,⟨(R Z829 u112 112),Z2053,Z3397,Z4121⟩⟩,⟨⟨Z257,Z1216,(R u109 Z2303 109),Z3706⟩,⟨Z455,(R u84 Z1438 84),Z2690,Z3897⟩,⟨(R u109 Z654 109),(R u98 Z1838 98),Z2969,Z4017⟩,⟨(R u84 Z949 84),(R u109 Z2102 109),Z3464,(R u84 Z949 84)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u84 Z1021 84),(R u98 Z2157 98),Z3553⟩,⟨Z329,(R (R Z1283 u81 81) u90 90),(R u126 Z2374 126),Z3773⟩,⟨Z541,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z2769,Z3925⟩,⟨(R u94 Z713 94),Z1929,(R (R Z3120 u123 123) u128 128),Z4048⟩⟩,⟨⟨Z174,Z1129,(R Z2217 u123 123),Z3614⟩,⟨Z387,Z1369,(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z560,(R u39 Z1751 39),(R Z2882 u55 55),(R Z3952 u112 112)⟩,⟨Z804,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3325,Z4076⟩⟩,⟨⟨Z218,Z1182,Z2242,Z3663⟩,⟨(R u1 Z426 1),Z1407,Z2647,Z3863⟩,⟨Z616,(R u34 Z1802 34),(R u61 Z2931 61),Z3977⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2061 u103 103) u112 112),Z3422,(R Z4138 u112 112)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u84 Z1226 84),(R u109 Z2315 109),Z3722⟩,⟨(R (R Z510 u66 66) u90 90),(R u61 Z1465 61),(R Z2694 u114 114),Z3902⟩,⟨(R u109 Z659 109),Z1850,(R u126 Z2997 126),Z4023⟩,⟨(R u84 Z953 84),(R Z2114 u97 97),Z3489,(R u84 Z953 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
