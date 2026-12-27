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
private def s2512431 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3959840811) (lf 3383707) (lf 9518817198302440800262)) (node (lf 14161191059) (lf 183623811121166) (lf 3506535) (lf 14161191059)) (node (lf 2080595991) (lf 14832787659) (lf 95668115193886) (lf 2080595991)) (node (lf 1360113478899417102) (lf 1941709) (lf 16643981408) (lf 1360113478899417102))) (node (node (lf 13356032135) (lf 12953518256) (lf 3457327) (lf 13356032135)) (node (lf 84023517438318590189256710) (lf 14430150867) (lf 3424633) (lf 84023517438318590189256710)) (node (lf 6509813785) (lf 14832738461) (lf 786467) (lf 6509813785)) (node (lf 11879702673) (lf 1085498367650955440) (lf 11879702673) (lf 11879702673))) (node (node (lf 112710479093899) (lf 118210990497927) (lf 3547567) (lf 112710479093899)) (node (lf 119307280507029) (lf 14564368533) (lf 117657408552976) (lf 119307280507029)) (node (lf 1315106070263595042) (lf 1612345848116068390) (lf 131953610063926) (lf 1315106070263595042)) (node (lf 133603213598867) (lf 16712114389) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 783705509597364358) (lf 1679563) (lf 3473751) (lf 783705509597364358)) (node (lf 102814874558603) (lf 53332287348761) (lf 131951596797976) (lf 102814874558603)) (node (lf 1908913) (lf 16712016073) (lf 136352327729216) (lf 1908913)) (node (lf 100617260679318) (lf 2007261) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 9799024774) (lf 12550824107) (lf 3359007) (lf 9799024774)) (node (lf 12013756563) (lf 7583965257) (lf 3342701) (lf 12013756563)) (node (lf 87421510402190) (lf 122060556353738) (lf 10603749406) (lf 87421510402190)) (node (lf 1071953480082866318) (lf 16175194287) (lf 136355683172466) (lf 1071953480082866318))) (node (node (lf 13490135177) (lf 811075) (lf 3359031) (lf 13490135177)) (node (lf 87421443301511) (lf 14430134419) (lf 3539321) (lf 87421443301511)) (node (lf 1946361873) (lf 1585320401323098192) (lf 117659421818926) (lf 1946361873)) (node (lf 12953460881) (lf 134706483716307) (lf 12953460881) (lf 12953460881))) (node (node (lf 25840603750411) (lf 126457260597382) (lf 3244363) (lf 25840603750411)) (node (lf 972878684850667656) (lf 1540279456911474758) (lf 133050571571216) (lf 972878684850667656)) (node (lf 12282355879) (lf 8781695141208057757862) (lf 12483035194) (lf 12282355879)) (node (lf 3825639475) (lf 1693419988130267192) (lf 3825639475) (lf 3825639475))) (node (node (lf 936828446616682632) (lf 6241755211) (lf 3375457) (lf 936828446616682632)) (node (lf 10671579283) (lf 66526963769417) (lf 95667980976156) (lf 10671579283)) (node (lf 32438747504683) (lf 15906660523) (lf 16107044931) (lf 32438747504683)) (node (lf 66524816023607) (lf 1949918) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 9597689991) (lf 12953542813) (lf 3522847) (lf 9597689991)) (node (lf 116558702747794) (lf 132505178579089) (lf 3457393) (lf 116558702747794)) (node (lf 122056462221454) (lf 122059885199514) (lf 126454441230366) (lf 122056462221454)) (node (lf 35737416622125) (lf 1657386792527921232) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 11476770955) (lf 1745097) (lf 3506487) (lf 11476770955)) (node (lf 118207768879239) (lf 5973385299) (lf 83572547584016) (lf 118207768879239)) (node (lf 6509797393) (lf 16242229475) (lf 131953073193006) (lf 6509797393)) (node (lf 1466419) (lf 134156727894194) (lf 1466419) (lf 1466419))) (node (node (lf 3154370575) (lf 15638012103) (lf 3440975) (lf 3154370575)) (node (lf 32437673615379) (lf 999917878962176198) (lf 95667712540696) (lf 32437673615379)) (node (lf 15503646887) (lf 66528037642343) (lf 136351925076026) (lf 15503646887)) (node (lf 31339772796951) (lf 136904835801273) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 936845489248239752) (lf 14832738507) (lf 3514795) (lf 936845489248239752)) (node (lf 12550627475) (lf 136903762043081) (lf 10469531676) (lf 12550627475)) (node (lf 11745452171) (lf 130857723248842) (lf 126458199326806) (lf 11745452171)) (node (lf 136902151184567) (lf 3285391) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 11208351879) (lf 12886425756) (lf 3162407) (lf 11208351879)) (node (lf 47832446984211) (lf 1728595) (lf 3309941) (lf 47832446984211)) (node (lf 4362330141) (lf 14832803997) (lf 11677319203) (lf 4362330141)) (node (lf 62126769446959) (lf 132507057856721) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11476885643) (lf 5839069255) (lf 3350935) (lf 11476885643)) (node (lf 100615985488007) (lf 16443416787) (lf 100065222246416) (lf 100615985488007)) (node (lf 6510092313) (lf 958565) (lf 105565330604086) (lf 6510092313)) (node (lf 92487031319405306755432466) (lf 66528306159669) (lf 92487031319405306755432466) (lf 92487031319405306755432466))) (node (node (lf 96216999387271) (lf 14027399305) (lf 3293523) (lf 96216999387271)) (node (lf 102815008792731) (lf 999917328870719638) (lf 10201096216) (lf 102815008792731)) (node (lf 1368201) (lf 16712016103) (lf 12885729344) (lf 1368201)) (node (lf 1396146124410372118) (lf 136904768684216) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 3422773267) (lf 14027432077) (lf 3342691) (lf 3422773267)) (node (lf 10537361557) (lf 136903761928345) (lf 131951865233436) (lf 10537361557)) (node (lf 7315267629) (lf 130857051963562) (lf 827488) (lf 7315267629)) (node (lf 12953526425) (lf 3449251) (lf 12953526425) (lf 12953526425))))) (node (node (node (node (lf 1138823) (lf 3959840795) (lf 3391763) (lf 1138823)) (node (lf 10403111059) (lf 183623408467982) (lf 3539303) (lf 10403111059)) (node (lf 2080595983) (lf 14832787611) (lf 100066161770526) (lf 2080595983)) (node (lf 1360113478899384334) (lf 16175177933) (lf 131956831289446) (lf 1360113478899384334))) (node (node (lf 84122371432583) (lf 581699) (lf 3506479) (lf 84122371432583)) (node (lf 87421443301523) (lf 133605092925651) (lf 3449251) (lf 87421443301523)) (node (lf 4362330129) (lf 1827031) (lf 102266258800686) (lf 4362330129)) (node (lf 16174686383) (lf 1990771) (lf 16174686383) (lf 16174686383))) (node (node (lf 112160656171146) (lf 127007083520135) (lf 3178821) (lf 112160656171146)) (node (lf 828746454143238280) (lf 16443482325) (lf 9664462864) (lf 828746454143238280)) (node (lf 1368103) (lf 1612345298024710182) (lf 105565599039546) (lf 1368103)) (node (lf 102266796662930) (lf 136355885498580) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 783713206178758790) (lf 1663115) (lf 3539287) (lf 783713206178758790)) (node (lf 10537361547) (lf 66526426882121) (lf 133051108442136) (lf 10537361547)) (node (lf 1908921) (lf 16040960227) (lf 14362001475) (lf 1908921)) (node (lf 1515577) (lf 1941725) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1105927) (lf 12550824091) (lf 3440927) (lf 1105927)) (node (lf 14161240211) (lf 7584096337) (lf 3285391) (lf 14161240211)) (node (lf 999886538786652302) (lf 122060556353690) (lf 117658348077086) (lf 999886538786652302)) (node (lf 1071953480082833550) (lf 1958119) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 1138699) (lf 696397) (lf 3408183) (lf 1138699)) (node (lf 100615985504407) (lf 16309182611) (lf 3187075) (lf 100615985504407)) (node (lf 4362313753) (lf 1859683) (lf 11677728814) (lf 4362313753)) (node (lf 16174817457) (lf 134706483716275) (lf 16174817457) (lf 16174817457))) (node (node (lf 3154239499) (lf 1646665) (lf 3293515) (lf 3154239499)) (node (lf 972878684850651272) (lf 1540279456911474710) (lf 136349106503696) (lf 972878684850651272)) (node (lf 11745419399) (lf 1071984270166769830) (lf 12483076154) (lf 11745419399)) (node (lf 7852204085) (lf 1693419988130136120) (lf 7852204085) (lf 7852204085))) (node (node (lf 7674638247921714299016) (lf 7315497035) (lf 3440993) (lf 7674638247921714299016)) (node (lf 102815008776331) (lf 66526963769369) (lf 100066027552796) (lf 102815008776331)) (node (lf 32438747488267) (lf 15906463915) (lf 16643981379) (lf 32438747488267)) (node (lf 66524279136281) (lf 3162371) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 10134560903) (lf 1581243) (lf 3178789) (lf 10134560903)) (node (lf 1237015) (lf 132505178546321) (lf 3482023) (lf 1237015)) (node (lf 999886538786652302) (lf 1810525) (lf 131951999451166) (lf 999886538786652302)) (node (lf 26941189365777) (lf 1657386792527921200) (lf 26941189365777) (lf 26941189365777))) (node (node (lf 10403045515) (lf 1745101) (lf 3522871) (lf 10403045515)) (node (lf 118209782161559) (lf 6241820755) (lf 85771570872336) (lf 118209782161559)) (node (lf 6510092317) (lf 827491) (lf 133052584837166) (lf 6510092317)) (node (lf 32439284441139) (lf 134156727763122) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 87420906365067) (lf 13490512009) (lf 3457359) (lf 87420906365067)) (node (lf 32437673615371) (lf 8191327264458147414166) (lf 100065759117336) (lf 32437673615371)) (node (lf 127005875298439) (lf 13282160193960349040712) (lf 12885450816) (lf 127005875298439)) (node (lf 1396146674501828646) (lf 136905574121688) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 1204243) (lf 15906480331) (lf 3162467) (lf 1204243)) (node (lf 12550627467) (lf 119311441666201) (lf 117658213859356) (lf 12550627467)) (node (lf 12550758539) (lf 130857723248810) (lf 131955757547606) (lf 12550758539)) (node (lf 12416639129) (lf 3293443) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 13355835527) (lf 1581121) (lf 3359023) (lf 13355835527)) (node (lf 30238650327047) (lf 47834460741651) (lf 3342709) (lf 30238650327047)) (node (lf 6509813789) (lf 1810637) (lf 12482723875) (lf 6509813789)) (node (lf 62125695688721) (lf 1085498367919587536) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13624369291) (lf 6912925767) (lf 3375425) (lf 13624369291)) (node (lf 118208171532423) (lf 14295916693) (lf 102264245534736) (lf 118208171532423)) (node (lf 6510092305) (lf 1892455) (lf 12214362166) (lf 6510092305)) (node (lf 102816619585683) (lf 13724904574675183108148) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 96217938927759) (lf 15638143177) (lf 3342675) (lf 96217938927759)) (node (lf 10671595675) (lf 1777753) (lf 117657945423896) (lf 10671595675)) (node (lf 1908903) (lf 136905372803273) (lf 126456722931776) (lf 1908903)) (node (lf 101167352135846) (lf 942139) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 82814444134824463330082835) (lf 15906480269) (lf 3359079) (lf 82814444134824463330082835)) (node (lf 10537361549) (lf 1117012018962530504) (lf 133051376877596) (lf 10537361549)) (node (lf 1433647) (lf 1941613) (lf 15435874400) (lf 1433647)) (node (lf 16711688377) (lf 3482023) (lf 16711688377) (lf 16711688377))))) (node (node (node (node (lf 1204359) (lf 3959775259) (lf 3162391) (lf 1204359)) (node (lf 12013723795) (lf 1712209) (lf 3342697) (lf 12013723795)) (node (lf 17044242358287) (lf 14967005387) (lf 102265185058846) (lf 17044242358287)) (node (lf 1360112928808026126) (lf 1974511) (lf 136354877866086) (lf 1360112928808026126))) (node (node (lf 10268778631) (lf 614467) (lf 3522863) (lf 10268778631)) (node (lf 100615582834835) (lf 16309199059) (lf 3473785) (lf 100615582834835)) (node (lf 6509813777) (lf 1826975) (lf 105564793733166) (lf 6509813777)) (node (lf 132504104607919) (lf 7852679267) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 1171471) (lf 127008023044231) (lf 3227973) (lf 1171471)) (node (lf 972861642219094152) (lf 1761367) (lf 126453501706256) (lf 972861642219094152)) (node (lf 56628540203047) (lf 1071984270166999238) (lf 12482797626) (lf 56628540203047)) (node (lf 133053122240658) (lf 66528306077753) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 114908697059469) (lf 1679437) (lf 3244381) (lf 114908697059469)) (node (lf 12550643867) (lf 66526426882073) (lf 136349643374616) (lf 12550643867)) (node (lf 1908873) (lf 16040960203) (lf 786499) (lf 1908873)) (node (lf 66524279136309) (lf 16376496348) (lf 66524279136309) (lf 66524279136309)))) (node (node (node (lf 1543626759) (lf 12550758555) (lf 3473695) (lf 1543626759)) (node (lf 14161436819) (lf 6510223377) (lf 3375473) (lf 14161436819)) (node (lf 122056462254230) (lf 122060556288154) (lf 10603986974) (lf 122056462254230)) (node (lf 1071952929991475342) (lf 1958063) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 5033287691) (lf 11953940565911115726914) (lf 3424567) (lf 5033287691)) (node (lf 118208171548823) (lf 1089988771796639890) (lf 3416479) (lf 118208171548823)) (node (lf 6509797401) (lf 13060808269526108487714) (lf 11677769774) (lf 6509797401)) (node (lf 16174686353) (lf 133605898215603) (lf 16174686353) (lf 16174686353))) (node (node (lf 25840603750407) (lf 14027399367) (lf 3342667) (lf 25840603750407)) (node (lf 1269787) (lf 1540279456911376406) (lf 85772107743256) (lf 1269787)) (node (lf 15503581351) (lf 1071983720075411622) (lf 126456320278586) (lf 15503581351)) (node (lf 7852171285) (lf 1693419987324829752) (lf 7852171285) (lf 7852171285))) (node (node (lf 936845489248256140) (lf 6241787981) (lf 3473761) (lf 936845489248256140)) (node (lf 10671579275) (lf 136903762043093) (lf 102265050841116) (lf 10671579275)) (node (lf 102816082649227) (lf 16040681643) (lf 14362083414) (lf 102816082649227)) (node (lf 12953526455) (lf 3187075) (lf 12953526455) (lf 12953526455)))) (node (node (node (lf 13355786375) (lf 1532061) (lf 3260709) (lf 13355786375)) (node (lf 47832447000599) (lf 131955422757064) (lf 3506545) (lf 47832447000599)) (node (lf 2080612377) (lf 1567303803253391388) (lf 133051511095326) (lf 2080612377)) (node (lf 62125695688749) (lf 1657386792527724592) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 11476787339) (lf 14228750536) (lf 3391803) (lf 11476787339)) (node (lf 100615985488019) (lf 7852433491) (lf 86871082516496) (lf 100615985488019)) (node (lf 4362280977) (lf 860261) (lf 136351119769646) (lf 4362280977)) (node (lf 32439284424723) (lf 133605831098546) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 96216999387275) (lf 14564335817) (lf 3490127) (lf 96216999387275)) (node (lf 87421711769747) (lf 999917878962176150) (lf 102264782405656) (lf 87421711769747)) (node (lf 1450151) (lf 132506789404873) (lf 117660629778496) (lf 1450151)) (node (lf 1396146674501828630) (lf 136905574121656) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 1812127763) (lf 13758980237) (lf 3260771) (lf 1812127763)) (node (lf 6862900449933387776138) (lf 136903762043033) (lf 10469769244) (lf 6862900449933387776138)) (node (lf 102266259726474) (lf 130857723052202) (lf 133055269191766) (lf 102266259726474)) (node (lf 16711622839) (lf 3326211) (lf 16711622839) (lf 16711622839)))) (node (node (node (lf 11208417415) (lf 4362543153) (lf 3408175) (lf 11208417415)) (node (lf 47832447049751) (lf 12470512451469814947906) (lf 3252619) (lf 47832447049751)) (node (lf 2080579601) (lf 1810589) (lf 12885426211) (lf 2080579601)) (node (lf 62126769446929) (lf 1085498367919587504) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 13624500363) (lf 6912794631) (lf 3440961) (lf 13624500363)) (node (lf 118209782210711) (lf 14832836821) (lf 105562780467216) (lf 118209782210711)) (node (lf 319523) (lf 1612345848116297798) (lf 117659958689846) (lf 319523)) (node (lf 133603213631667) (lf 16712114419) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 96217938911371) (lf 1663051) (lf 3359063) (lf 96217938911371)) (node (lf 102814874558611) (lf 66526426882133) (lf 10201333784) (lf 102814874558611)) (node (lf 1515697) (lf 16712081641) (lf 131954281152576) (lf 1515697)) (node (lf 101167352135830) (lf 16443613405) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10134659219) (lf 183623811153990) (lf 3424615) (lf 10134659219)) (node (lf 990878240020267148) (lf 977398781112287384) (lf 136349911810076) (lf 990878240020267148)) (node (lf 26941189316623) (lf 1639370194458083372) (lf 16107044960) (lf 26941189316623)) (node (lf 16711622809) (lf 3514795) (lf 16711622809) (lf 16711622809))))) (node (node (node (node (lf 1204363) (lf 1414162721943142426) (lf 3293463) (lf 1204363)) (node (lf 14161207443) (lf 7583965261) (lf 3244397) (lf 14161207443)) (node (lf 1288046537603203086) (lf 14161633435) (lf 105563719991326) (lf 1288046537603203086)) (node (lf 1071953480082866342) (lf 16175194343) (lf 136355548954736) (lf 1071953480082866342))) (node (node (lf 10268844169) (lf 680003) (lf 3277107) (lf 10268844169)) (node (lf 118207768879251) (lf 16309215443) (lf 3506553) (lf 118207768879251)) (node (lf 6510092319) (lf 14967038111) (lf 11677491246) (lf 6510092319)) (node (lf 132503030849681) (lf 7852679251) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 3154255887) (lf 117661167575174) (lf 3293509) (lf 3154255887)) (node (lf 7969822186296669536392) (lf 47834326425623) (lf 131951059927056) (lf 7969822186296669536392)) (node (lf 10846928735012479320070) (lf 1071984270166999206) (lf 117660227125306) (lf 10846928735012479320070)) (node (lf 133053390676114) (lf 1693419988130267224) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 792713258540826760) (lf 5436448843) (lf 3318163) (lf 792713258540826760)) (node (lf 102815008776339) (lf 66526963769429) (lf 86871887822876) (lf 102815008776339)) (node (lf 1400875) (lf 15906660555) (lf 15435874371) (lf 1400875)) (node (lf 35737953558553) (lf 1958111) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 4764917767) (lf 102816283967642) (lf 3490079) (lf 4764917767)) (node (lf 86321931657363) (lf 7583965201) (lf 3441009) (lf 86321931657363)) (node (lf 122056462254222) (lf 120960373571738) (lf 10604027934) (lf 122056462254222)) (node (lf 1450033) (lf 16040911023) (lf 1450033) (lf 1450033))) (node (node (lf 5033385995) (lf 1679561) (lf 3473719) (lf 5033385995)) (node (lf 100615582834823) (lf 1744981) (lf 3383707) (lf 100615582834823)) (node (lf 4362313745) (lf 16309346531) (lf 126455514972206) (lf 4362313745)) (node (lf 132504104607889) (lf 134156727894226) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 3154239495) (lf 14564270279) (lf 3359055) (lf 3154239495)) (node (lf 32437673631771) (lf 1540278906820018198) (lf 86871619387416) (lf 32437673631771)) (node (lf 12282290311) (lf 1908841) (lf 131953878499386) (lf 12282290311)) (node (lf 1499191) (lf 136905641238745) (lf 1499191) (lf 1499191))) (node (node (lf 936845489248256136) (lf 14027432139) (lf 3490145) (lf 936845489248256136)) (node (lf 12550660251) (lf 119311441764505) (lf 105563585773596) (lf 12550660251)) (node (lf 12550791339) (lf 15235375275) (lf 14362124374) (lf 12550791339)) (node (lf 106115288719513) (lf 3227907) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 10134610055) (lf 1581213) (lf 3326245) (lf 10134610055)) (node (lf 30238650327059) (lf 114912656949392) (lf 3277173) (lf 30238650327059)) (node (lf 2080612369) (lf 1810645) (lf 136350046027806) (lf 2080612369)) (node (lf 35737416622097) (lf 1657386792259289136) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13624270987) (lf 1630279) (lf 3522875) (lf 13624270987)) (node (lf 118208171532435) (lf 14564368595) (lf 95667175669776) (lf 118208171532435)) (node (lf 6509764625) (lf 893029) (lf 102266795671606) (lf 6509764625)) (node (lf 63225878470707) (lf 2007157) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 87420906365063) (lf 15638077641) (lf 3539279) (lf 87420906365063)) (node (lf 87421711769739) (lf 999917878962077846) (lf 105563317338136) (lf 87421711769739)) (node (lf 1515687) (lf 16175145191) (lf 12885688384) (lf 1515687)) (node (lf 1396146674501730326) (lf 136905573990584) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 5570224147) (lf 15906513101) (lf 3309923) (lf 5570224147)) (node (lf 86322065875085) (lf 136903762026649) (lf 126454307012636) (lf 86322065875085)) (node (lf 3288703019) (lf 129757540335786) (lf 136353804124246) (lf 3288703019)) (node (lf 136901614297241) (lf 3350935) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 13355901063) (lf 175926222979120) (lf 3440943) (lf 13355901063)) (node (lf 47832446984199) (lf 12470512450370236071954) (lf 3375481) (lf 47832446984199)) (node (lf 4362330137) (lf 14832803997) (lf 14362001443) (lf 4362330137)) (node (lf 12953460911) (lf 1085498367919390896) (lf 12953460911) (lf 12953460911))) (node (node (lf 86321394720907) (lf 127008023060679) (lf 3522881) (lf 86321394720907)) (node (lf 7896026202252887867526) (lf 16443449557) (lf 9664225296) (lf 7896026202252887867526)) (node (lf 811043) (lf 1612345848116297766) (lf 12214599734) (lf 811043)) (node (lf 133602945163411) (lf 16443662549) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 96217938911367) (lf 1486229663507824650) (lf 3424599) (lf 96217938911367)) (node (lf 10537361555) (lf 66526963769431) (lf 126454038577176) (lf 10537361555)) (node (lf 1450121) (lf 16175145161) (lf 133053792796736) (lf 1450121)) (node (lf 101167352037526) (lf 2007277) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10403094675) (lf 183623811153934) (lf 3457383) (lf 10403094675)) (node (lf 1302559) (lf 14967087307) (lf 10603487262) (lf 1302559)) (node (lf 1360113478899417126) (lf 1974509) (lf 16241279072) (lf 1360113478899417126)) (node (lf 1531963) (lf 3547567) (lf 1531963) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149219bc33706f9 0x12f22c5c19b033a 0x162e2c584b70332 0x11ea2c6c28b04f9) (w 0x12bc204458f895e 0x1646251841e8813 0xd442c0459388fa 0x12bc21d45958af6)) (q (w 0x10fe1ff843e8b2f 0xd12250c4a30941 0xbcc11a4599865e 0x1676257841a8b37) (w 0x127a2cfc351078d 0x163c24f45a1895e 0xd442cf833d0b47 0x169e1fd847e8b4b))) (q (q (w 0x106a2d4c15703b9 0x1684214441b8b2e 0x16ae15383088b2f 0x10422d6c4af0919) (w 0x1274243441187fe 0xdf6116837d088a 0xdc2243c16f0319 0x167424645af8752)) (q (w 0x1084249840c8b63 0x49c09184c28b67 0x16d60e080088247 0xe6a2dbc1e903a5) (w 0xbd41ec45b986fe 0x16ee1de83b285eb 0x16f610b82150a85 0x4322dfc0ad0221)))) (q (q (q (w 0x140429485c1815a 0x2ac056853c8b87 0x7cc06145c5821a 0x1726238846e8b8f) (w 0x882229c49308a5 0x11c422a44938356 0x10b22e5c42308ab 0x38c00445cd87f2)) (q (w 0x12b421a45cf81be 0x174610a8548886b 0x1082177c2ef0b35 0x3b4004442187f6) (w 0x12bc214459b81d2 0x17562cb81d68ba7 0x117a218c3fd0861 0x12bc22e445f8946))) (q (q (w 0x7622ebc49f08bb 0x30a218c40f0862 0x10922ecc1ef0156 0x117c228442587fe) (w 0x177614082cd0bb7 0x155429e81e90aed 0x178618d82348bbf 0x103a2f1c45d08d1)) (q (w 0x7a42c043fd87fa 0x22207c53f0aae 0xfc421345e581d6 0x8b20dcc4150372) (w 0xfdc20b43f18886 0x28c08643f78282 0xf5a20bc0e7082b 0xcbc1b94427877a))))) (q (q (q (q (w 0x179e074810c8887 0x113a2f4c0e90011 0x17b623485eb895e 0xfe61fc847d0681) (w 0x10b22f7c383073d 0x128c228442d8b22 0x17c61a883408b23 0x13da2eec5dd0aa9)) (q (w 0x17ce2a68511019e 0x6ee05281bb03b9 0x14d2248c3fb0921 0xe4a2fac52905be) (w 0x2dc00445b18b62 0x6122fcc0bb0bef 0x12ac1f5442d885a 0x17ee0a080010826))) (q (q (w 0x2422fec2eb0795 0xfac00042c18582 0x10a40ea43eb87da 0x165c1e643ed8802) (w 0x7a4292440183ae 0xffe1ff84368853 0x17f221bc1eb0795 0x24c08945fd83d6)) (q (w 0x18060a283428bff 0xde21fdc3fb085d 0xdca301c035006e 0x16b4227460586fe) (w 0x181e1db83e48b5b 0x141a304c37f07c9 0xc5c2f0460b83d2 0x602306c3090bc3)))) (q (q (q (w 0x29c16945b18b62 0xdec303460f85de 0x184e0aa81888c23 0xe6a1fdc3fb08fd) (w 0xd3c19e435586aa 0x14c40cb84c688ff 0xc4230ac17b0332 0x128c23e4617854e)) (q (w 0x17562ea83c88947 0xe7a227c5a1089d 0x83a2d0c39b02c2 0xfec0eb46198362) (w 0x58c1eb43fb8682 0x98c18843d387a6 0x6cc0da85fa8c37 0x187e029810e8c3b))) (q (q (w 0xf92310c1bd03c1 0x93c1234623857e 0x11c623884948c4b 0x189e18d82610619) (w 0xa9418582c3075d 0x6e60dc81408587 0xeba221c38b0885 0xc2a314c3e506ce)) (q (w 0xeba138c31104e2 0xdbc107462b865e 0xe72316c0ef0622 0x17b4194462f8356) (w 0x18c6145827f0bdb 0xdc20c6c6130319 0x11c423746138702 0x11c606d810e88df)))))) (q (q (q (q (q (w 0x422319c26306f1 0x46c274463580a6 0x140418cc3190c6f 0x18e6192830f0a56) (w 0x13a231dc28b0721 0x140231ec11b0b9e 0x18e4295863d01da 0x18f61df83ae8c73)) (q (w 0x88231fc3bf0765 0xc5c18746418352 0x149410b84e88c87 0x1342322c1270236) (w 0xd9c31e46478242 0x18fa31cc6390c93 0x18e400486430112 0x7cc0ef46398c92))) (q (q (w 0x53e057814f0c7f 0x149231bc0e50c6d 0x18dc07a8127042e 0xc942808319061e) (w 0x18e429580050006 0xcac1bc40f58c92 0x18de0fc82208633 0xb52219c4410865)) (q (w 0xfa2220c2d1003e 0xefc1d7836386c6 0x11bc19440f581ea 0x924168446f8722) (w 0xe0411a46398882 0x8d207ac0f50c87 0x3d607a8381054a 0x18da324c3510679)))) (q (q (q (w 0x149425b84d1035e 0x6be09381250242 0xd641a3815707b1 0xd640a883468c97) (w 0x1116222822c8c9b 0xd141a38021048d 0x193e0ad834c8043 0xef41f24651868a)) (q (w 0x191e32385008ca7 0x195600485f9014e 0x183611a82610c19 0x3d432bc5e10ca5) (w 0xb342f183288cb3 0x8b6223822c8bc7 0x111e1db832b075d 0x11a4194831307c9))) (q (q (w 0x169423d83b7095e 0xa2c2978351067a 0xc4c30345a58a62 0x11a424f83290b3e) (w 0xb9c0bc837c8c0f 0x181c1c8839705d2 0xd442968527091a 0xa2c19e847b095e)) (q (w 0x14ac1b8832b0476 0xf9c191852904c2 0x196429a83510c1a 0x99429780f50a62) (w 0x29c2684265846a 0xba616d82eb05aa 0x3541bec0570011 0x12dc06b85f90222))))) (q (q (q (q (w 0x4ec2e1850109d2 0x11ee16281270266 0x994257c38507d1 0xa4409284b68c0f) (w 0xc942d0852b0a02 0x8d413283850c0e 0xc5c329426581ea 0x17b62f6858c8b43)) (q (w 0x16820eac09d03a9 0x167a2d0c26501ea 0x992303c58d089e 0xaf41f2460d877e) (w 0x196e306826501ea 0x14d429585f50b49 0x8ec1c283af0656 0x3d431c852f0a52))) (q (q (w 0xfa432d860d0b42 0x18e618b83e48c1b 0x196e29786490a61 0x169223ec59108f9) (w 0x14bc11d83af0656 0xc940d785008b23 0x14d429585f50b22 0x3d42d0860d0a52)) (q (w 0x18341918265077e 0x8ec14585ec835f 0xc44185825d0626 0x164611d858c84cb) (w 0xed401e820902e9 0x3d419783710886 0xb2207ac1af0716 0x8dc14041af8bae)))) (q (q (q (w 0x168619186168887 0xeea19ac33506a5 0x89412f43398672 0x4f609e814684bf) (w 0xa720a3c227053d 0x4fc196429d844e 0xa7e1f98000827f 0x2196c3f50001)) (q (w 0x100c03d400187de 0x506209814080f7 0x11ca03dc4ad00f5 0x12ac20243538956) (w 0xfbe25584188777 0x1112000c49d0001 0x122c23a43f3893a 0x100e233840687eb))) (q (q (w 0x1162202c4670895 0x119c14f440788ce 0x8b6233822c853f 0x4fa196c4390659) (w 0x167a09fc3330452 0xae41da41af835e 0xcb423c43338762 0x6fc05a81dc8827)) (q (w 0xe442d6827c8833 0x11161bd83708873 0x22225c0570221 0x116616a84410106) (w 0xc2c041803b0011 0x119e16a84410612 0x183c239c0b10011 0x974066830c88eb))))))) (q (q (q (q (q (q (w 0x127600d82d88917 0x8d21e1c3c307c9 0x149218fc31f0642 0xe5c23d818f0c6e) (w 0x18fa23dc28b06a2 0xaf431144ab82a2 0x944126839a895b 0xe7c12b839c8737)) (q (w 0x16661c585988b4b 0xe2c2f6c32f06e1 0xf340e583388c1b 0xefc15183ae8c1f) (w 0x183e30783c68547 0x9b6136826904f9 0x9f4016800d0659 0x1dc0a3845b0502))) (q (q (w 0x3d203bc2c9059a 0x12da30bc235054a 0x4cc09885250c82 0xfcc23283148c47) (w 0x9841778458862b 0xc8c184830b04c6 0x9f4016825e87e7 0x9d403444598502)) (q (w 0x14940fc84d084eb 0x1196099812d0c46 0x191a2dcc3850b71 0x188e32a80bb0162) (w 0x119e19182a708cd 0x1782169c47505a5 0xc8c16883f3047e 0x119623284e887e7)))) (q (q (q (w 0x140223ac0e30b41 0x3bc274863f8236 0x396189830b01ca 0xf6c29180f30c35) (w 0x191e1c583e88c37 0x3cc32ac2630619 0xb241d3859e8cbb 0x11a4235845d0942)) (q (w 0xe942d3865a874f 0xa6416481af08c2 0xa2c1d3832901ca 0x14bc11d84af0a62) (w 0x17d429485350c8e 0x39629983db0a46 0x148c09382130a49 0x140429983db074f))) (q (q (w 0x1402072c0e5064a 0x191c322c3250c8a 0xd3412883468cbf 0x17b417f83e884a3) (w 0xcbc1c583af07ba 0x18a41db860685ff 0x9741f483850a62 0x16e22f6c52f0612)) (q (w 0xa14145853106be 0x8ec32285ec86bf 0x17d4072865f0a5e 0x167a2f6c5350a52) (w 0x128403b82c9056a 0x11a423585eb08ba 0x181e11d828b0652 0x169409981ab0a49))))) (q (q (q (q (w 0x16e2314c38506fe 0x18a4274447f88fe 0x181c29885e1063a 0x149c2f686458626) (w 0xe8c2fa85350a32 0x14a432f852f01ca 0x185c1af827c8bdb 0x8ec186862704ba)) (q (w 0xdfc2d7860886bf 0x101422c45af870a 0x181c09f826d08ee 0x16bc298865b0516) (w 0x1464293835f060e 0x11842d384530746 0x14bc11d82990592 0xcac222839084db))) (q (q (w 0x14c432d828b06a2 0xf9c182852f0b5e 0x169c072853504da 0xa6416484610922) (w 0x14bc11d85f50bda 0x14bc32285290cbe 0x149c07283a30cbe 0x17d429485350a32)) (q (w 0x148c10a846481cb 0xb5a136c53307b6 0x188c16c43078482 0xc2401d80f5049e) (w 0x9b415384670616 0xb4201dc0e50646 0x8ac30740f58736 0xfdc244849b066e)))) (q (q (q (w 0x167c1e681790396 0x11ac24884a1072e 0xd44194846f08da 0x1344056863e8397) (w 0x72c16d82eb05aa 0x13a431485310516 0xbfc2f0831d0a5e 0x14b41ed8533054e)) (q (w 0x9b618983230a32 0xbfe12a825b0b71 0xd7e0728323095d 0xfbc10984290279) (w 0xcfc0bc823d0282 0xe5c1c883cd0cb6 0x167c1a883a50772 0x146429686470a5e))) (q (q (w 0x124425085310516 0x11a4236846b0b1e 0x14c4145813d8652 0x17ac246847a8737) (w 0x3c4188825d0b1a 0xb4c11b82410012 0xbac26883f30a5e 0xc8c30d839b05b6)) (q (w 0xc4c09e40f18a62 0x4f6298828b0a66 0xbac268811b0b85 0xd7c0788303027a) (w 0x178418d831d09d2 0xc4c19182c50a66 0x39401d826d0a46 0xbfc07a40f18a6a)))))) (q (q (q (q (q (w 0xc8c2f0838506fe 0x4b426840f5854e 0x72a09ec2d105e6 0x14bc14585190a5a) (w 0x98c2d041cb8a62 0x72c174800901e6 0x13a409e8241047e 0xa9c07a85e1063a)) (q (w 0x9b429180f10746 0x14d4191803b0626 0x22c156403b81ca 0x2240ee40e5861a) (w 0x3ce11d82c881e3 0x24207ac2990591 0x1f606480cb00fa 0x16e201dc03b0a55))) (q (q (w 0xa14145853106b6 0x14a417084d08123 0x14c00480b70146 0x32e086810f002e) (w 0x8d405e82f1060d 0xf0400482ad038a 0xd9410783e5011a 0xc2c18683e906da)) (q (w 0xc9407786270cba 0x3d4132413d8076 0x17dc16a40f58476 0x716192861b0882) (w 0x44c16b80450885 0x5cc1f183768397 0xaa40e580bb0012 0x3bc19281c50602)))) (q (q (q (w 0xab20e2c3db0a46 0xc4426881130146 0xa0412e82e1008a 0x14a411d859101ea) (w 0x3d622e85eb064a 0x14c407a82f10389 0x14bc07783e9070a 0xf6c29186470662)) (q (w 0x17840488317064a 0x12da07ac5eb0a66 0x11a419481310196 0xc7404884e901ea) (w 0x3bc09e83130bc2 0x140419283db0a46 0x24629585330076 0x8d2065c2610469))) (q (q (w 0x5d207ac2f105da 0x93c010413d8072 0xbdc11a41c5868a 0x39418441cb85f2) (w 0x90606f830a81cb 0x1492132c2610c25 0x7f40fd84d10272 0xb461d3852a84db)) (q (w 0x189c1c0820d06ed 0xc8c1f4420d84c2 0x14cc1ed82d085a7 0xf9c10640918122) (w 0xe2c198420d84ca 0xb5e196844c85a3 0x16e2174c0270191 0x9b41ea42ed869e))))) (q (q (q (q (w 0xef4295865904b6 0x97a136c0910076 0x34115829b05ae 0xa0403b82c9005a) (w 0x11a42f5845d0b1a 0x8ae14583290bc6 0x194a14dc325021d 0xa942f082350706)) (q (w 0xbde1de83d285af 0xee01d809104da 0x24609f83530281 0xdfc17f84ad05f5) (w 0xbb614282ec84db 0xdfc17f84ad0469 0xc0e1ab862e85f7 0x12620e0c1c1041d))) (q (q (w 0xaac120422d845a 0xc1e1a883968483 0x44218bc0b50219 0x103c1e443458156) (w 0xdb606a800886bf 0x83a1cdc1330a7d 0xcbc1bc420f82de 0xe9e06b836c874b)) (q (w 0x13ac1dcc1310a7d 0x344069832c87df 0x6460c88140865b 0xeba1f9c2910bdd) (w 0x62a15fc2bf056e 0xcbc15f440580b2 0x8b6116860e8853 0xd02221c1a90c6d)))) (q (q (q (w 0x167a222c3cd0b46 0x5340c3444d8942 0x9f4135839088cb 0x12342408455050e) (w 0x4c4273426b8b1e 0x11ae2f0830a88cf 0xa5a15ec2bd0615 0xaf411a429784de)) (q (w 0xb54127846a857b 0x214004446d85b2 0x11ee0e183b488df 0x92224cc0b70bcd) (w 0xa9c1da4249849e 0x12b6153847a8937 0x13d2138c2710579 0x2dc08642bd863a))) (q (q (w 0x12de076810e816f 0x5fc0ec81670c31 0x6de0db81d289a3 0x74a274c41b02fd) (w 0x92228cc43b0ba6 0x92616c82d50036 0x148e00c801b0699 0xb6416a823f04e1)) (q (w 0x36c18e830c847f 0xc00380be84e3 0x5a40b585fa817f 0xb660a2857a85ab) (w 0x11ae11a82a508d5 0xf94180820906ed 0xde41f3830c8603 0xd9418283e88a57)))))))) (q (q (q (q (q (q (q (w 0xf8c105852a860b 0x70c18083050412 0xef41d883af011a 0xdcc13983788417) (w 0xc060cc85b084e7 0xc1602380510969 0x14fa1f1c23b0501 0x49425e42d985b2)) (q (w 0x9fa295c5570a0e 0x4cc273452d8516 0xfe61fc84508a5f 0x141a298c23b0b22) (w 0x17c088453380a2 0x3a420a45358152 0x17402f80088b47 0x170e07385e48b63))) (q (q (w 0xd322f2c251048d 0x8ec2aa45e7865e 0xe2c1a545ed8ab6 0x17d607380088bdf) (w 0x13b22fbc5c30a91 0xe3c1f445fb825a 0x183e1bf839c8c0f 0x2da309c0d5016d)) (q (w 0xdf205bc32701ce 0x9e4021437d80a6 0x1682021c06700de 0xb040614279806e) (w 0xb0605480250192 0x121a30bc15f0185 0x52c2024487871a 0x16402a8008880b)))) (q (q (q (w 0x146628c821e8c33 0x9dc12b83990529 0x5c00e818a84af 0x77c0ed846f07ce) (w 0xa560ad83d4803b 0xe6613180e30619 0xe4e0cc83510725 0x9f21d5c3ab0661)) (q (w 0xd522edc2c90bb6 0xe142d24355870e 0x188e10a852e8c37 0x143431182130a0d) (w 0x18a61ed85148c47 0xf4c3118505077a 0x17841e786088c47 0x14321e7c62306b6))) (q (q (w 0x12d4283862f8276 0xf5231fc1ad0356 0xf0409c850703f6 0x72c11a84cf0a1a) (w 0x95431f839d0706 0xf3c31183850b72 0xe0e149823484ab 0x93e12d824f0b31)) (q (w 0xf3e11a82a50c79 0x9441238323047d 0xcbc1c58175029a 0x2340448085007a) (w 0x9841e7423f800a 0xcbc11f80090486 0x22104c209007a 0xccc06582430556))))) (q (q (q (q (w 0xcbc01e8209076a 0x82613180088197 0x172c0c1423f8556 0x8fc1ef83ae8b97) (w 0xe2c06583730486 0x32c13983cf065e 0xa8a065c32f0716 0x32c3068643065e)) (q (w 0xa24143822c847f 0x1174248849f0722 0x133c17282c908c2 0x58c14c82bb018e) (w 0xdfc1df8513075e 0x7c32182af0852 0x84123834f002a 0x143c284823f0a16))) (q (q (w 0x8dc197838b0746 0x32c306837b0a2e 0xc140c7806a802b 0x143200fc18502fe) (w 0x12d41828281051a 0x108c22a815500d6 0x5c40188501003e 0xde40b382370c06)) (q (w 0x50c129824d0196 0xcbc1c5801504a2 0x2241ee830e803f 0x2415583af076a) (w 0x183400a8243003e 0x82a00ac32f0196 0x54197838b0c9a 0xcbc1c5864e802b)))) (q (q (q (w 0x137200ac0150b32 0x160200fc2df05ca 0x7e00f84e505c2 0x862b682eb09b5) (w 0x15da018c1ed0441 0x61a00fc01f0042 0x2140e34021806a 0xfa201ac1df03b6)) (q (w 0x840c5406b871a 0x32e00a85148043 0x8b60b0815b0315 0x48e091862f0969) (w 0x2211fc31d09d5 0x9ce05182438152 0x9c2143c1230a55 0xe1c1814271864a))) (q (q (w 0xa8e1df86388513 0x1262157c32508e1 0xe3c23242bb864e 0xc0e054844a85d7) (w 0x183a1eec3250b45 0xc943164429870a 0xb0600282c088cb 0x8ec14680470501)) (q (w 0x11c600b849c8503 0xd0224cc0450bfd 0xc941f4449d8476 0x140600b81de89cb) (w 0xa521eac3bd07a9 0x35418b4295877a 0x168e09684ee8a57 0x3c605a80f1062d)))))) (q (q (q (q (q (w 0x5d22ffc0ab0219 0xf61b98371007a 0xd32306c28f0985 0xda41ce45e58bca) (w 0xe76153844086d3 0xb461ba82d106ed 0x17921bac0190a01 0x8ec03b415182a2)) (q (w 0xb9404a840080ef 0x5240ef440183d6 0x106c10f444183e6 0x164c0c1441b8302) (w 0x6ac1ae84288a03 0x183e14882348b27 0x12c21fdc14507f5 0x130a311c131025a))) (q (q (w 0x11b208ec11d0242 0xa0a236c323054e 0x75a316c23b00a2 0x13a410f462f813a) (w 0x18e600b810c89d3 0x1d431ec1b503b1 0x18be219862e80eb 0x162e30a858b0ab9)) (q (w 0x1b6036815f00d1 0xddc106838d0279 0x35c004413d86e2 0x2bc0ef420d821e) (w 0x8b41a3415382a6 0xdde0f283f6845b 0x62220ac0d50829 0x148c2f2418982e2)))) (q (q (q (w 0x185606b861e8a47 0x42231fc1270ad9 0xfa2321c0a301aa 0x67c31b43e98712) (w 0x193609084db0c8b 0x72a327c09b07d5 0xf6c2ba46598702 0x142a32ec5470cb7)) (q (w 0x2231fc5550c7e 0xf741578535006e 0xe34272465f84e2 0x4cc2b646618c7e) (w 0x15b432686608cc7 0x1934192850a8c9b 0x4fc1a1464d80d6 0xd4c1dd80a1001e))) (q (q (w 0x6dc0d981b50322 0x6de0a281d303ae 0x136a1a9c0970c9d 0x75c00481eb0152) (w 0x43c049808301da 0x60a327c3250222 0x6da330c18f008a 0x174c2c7817f0272)) (q (w 0x49c0a2843b0b3a 0x6de2b7851f0ada 0x36c2d2862708d5 0x15cc279837f070a) (w 0x87c0c781990266 0x8042db446b864a 0x11ac21d81b70ba6 0x49c28583db0aea))))) (q (q (q (q (w 0x15542b685770bbe 0x142a0dbc53d028a 0xd6c2144665824e 0x63c0cc857305ae) (w 0xd3c0f183d485af 0x128c21d833f08d6 0xb5c0bf841f0b3a 0x6c410083b30c7e)) (q (w 0xef429e81450ada 0xf6c2ba820b0656 0x19342948555036e 0xd6c32b42d78a8e) (w 0x6642b9837f0852 0xe0432b435b831e 0x136c333c2f90396 0x14640f181e7084e))) (q (q (w 0xf6c2ba82d706b6 0x14f42a38145036e 0x6de2aa864d0a52 0x64400683bb0141) (w 0x5fc0c281d70bfa 0x10f42ce85d30942 0xedc07f846b0876 0x6d410083b10c7e)) (q (w 0x147c2b781b10366 0x15b432685290a7a 0xf6c2ba8571065e 0x15540db85770bbe) (w 0x11ac33241918a8e 0x14f40c885b683cf 0x15d40f3843b0ba6 0x15542ef857707b6)))) (q (q (q (w 0x151c32685290ada 0x50c12883ce8323 0xcbc132819103cf 0x151c1ed85750716) (w 0x82a0c8c1b70ae2 0xf6c2ba82d7865e 0x151c0db85710322 0x142c19281128323)) (q (w 0x1140668093020a 0x1694151860e819b 0x13041bf8385073e 0x63c0ca81930ae6) (w 0x44e327850a820b 0x1874024c0450092 0x6140bf800d020a 0x15dc28f856f0ac6))) (q (q (w 0x6ac2144193828a 0x6561a783510ae6 0xd0409f800f0825 0x125c19c41ab867e) (w 0xf3409f82e707ea 0x128c0dbc33f0792 0x64c0eb43398942 0x127c0db4193828a)) (q (w 0x64c21785d30b4e 0x15d42bb8339083e 0x44a0c9c1b3028a 0x124082861d009a) (w 0x158c0c2817f008a 0x1362bb851f0ade 0x85c1ee82c10011 0xac02481070a16))))))) (q (q (q (q (q (q (w 0x4fc23b823d053e 0x128c1fe833f0682 0x158c026841f0846 0x80c0da81450a3e) (w 0x7ac26d81d103c6 0x15d40ca82010326 0x14a42b6819107b6 0x14f42bb85470c9a)) (q (w 0xcfc08280908057 0x10bc21085a702fe 0x15bc0d982010056 0x14a429e81450a3e) (w 0xf6c2ba81950c9a 0xae0c885770a8e 0x1360bf818f0c6d 0x6ac03981c30761))) (q (q (w 0xcac2ba851f0ac6 0x14a429e8145067e 0x1ec14f40738c9a 0x5ac1028073047a) (w 0x11dc203829d009a 0xedc00f82e7039a 0xf241e681b7027e 0x169c24f833f0682)) (q (w 0x10bc21585d30842 0x15b428f856303a6 0x1934294853d028a 0x15dc2a383db032a) (w 0x81a026c02b0322 0x10cc1ff81d9019a 0x11e409f833f0906 0x6140bf810506ee)))) (q (q (q (w 0x5142ba851f0ade 0x34c20180a080e7 0x3c09f81ab08ee 0x76419f834100ea) (w 0x10d42e684a3040e 0x158c039841d083e 0x3e0f581450a3e 0x142c32786610441)) (q (w 0x109421981d906a6 0x11e409f833f0906 0x5ac0b483770282 0x1340f181e5001e) (w 0x158c0a281950056 0x14a429e851f0ade 0xf6c2bb81910c9a 0x3430e400f8a8e))) (q (q (w 0x15bc2b181d70092 0x1bc260400d8a3e 0x16640cd8253049a 0x127c1e4834f066a) (w 0xfdc242800d0ba6 0x5fc022818f020a 0x14a428f856f030a 0x92c29e81b30ae2)) (q (w 0x94c0fc80c8801b 0xd3c26d80930b32 0x17341e485fd03ae 0x14f4006841f0942) (w 0xe2c1328235049e 0x14a2006c571065e 0x12c30e402b809e 0x6140bf81050056))))) (q (q (q (q (w 0x151c28f856f0ac6 0xae32685290a7a 0xff4024c051020d 0x340e8802b0846) (w 0x8041d88333076e 0x14a429e81b10406 0x142c197856d0c9a 0x15d42b8838b09ca)) (q (w 0x360c8854707b6 0x502015c0510a51 0x41c0e9835303ca 0x14b422b84110866) (w 0xe94302825d0ae6 0x4140b3816b040a 0x15bc2b18183030a 0xcbc1c5856d0a3e))) (q (q (w 0x13ca026c3db0aea 0xb5410380cf042e 0x7640f2809b012e 0x107c21a85cd03a6) (w 0x158c006804d083a 0x14a429e851f0ade 0x1394285802b0aee 0x3c2b881910716)) (q (w 0x9940f3864d0a8e 0x3c2b8838b065e 0x362a383db0aea 0x163c1bd848d0c75) (w 0xd3c12d833f0cae 0x5140fd842707aa 0x82c16b832b0ae2 0x164c2b983db0aea)))) (q (q (q (w 0x14a429e8547001a 0x360c8856d0c9a 0x442007c08d0385 0xe141cf402b864a) (w 0xa441c1404d86fe 0x76010801c80e7 0x62a010c16107a9 0xa4c1aa40758292)) (q (w 0xc0c019800880f7 0x73c29585c50222 0x1394285408d8156 0x2462aa856d024e) (w 0x13cc26d808d0981 0x4cc09c813b0a16 0x15b404883e7024e 0x7b4046c555001a))) (q (q (w 0x2460468641001a 0xb3a04bc5b30309 0xea04dc223044e 0x1140a1817d0316) (w 0x8ec30040a1831e 0x33e0d08404819b 0x34e146828b098d 0xd0c12e81670631)) (q (w 0x51411d862d030a 0x44e1ac834a820b 0x141203ac1a100e9 0xc94286413f864a) (w 0x5a628083408283 0x5ae0a285cb07c5 0x5f60cc82550a25 0xf5c1de815b0069)))))) (q (q (q (q (q (w 0xa8c11a415b87b2 0x646333842682ff 0x1b20c9c16100dd 0x72c32b827b04ee) (w 0x8d2036c42705f2 0xf641eb83c106c2 0x6ae0fe81958396 0x71a0cac1f70329)) (q (w 0x3040ee81df052a 0x53c004804101fa 0x10619081f702b6 0x2940ef81590185) (w 0x22020c041011e 0x7dc02040c181be 0x1060ca814f0b9e 0xba20acc03f00cd))) (q (q (w 0xf9c1f9415b83e6 0x17420d9c235032b 0x10b40ec41b583fe 0x4640da84f4836f) (w 0x8041f641b5824e 0x71e10f841b0876 0x103c21386590ca5 0x16940bf41cd83c6)) (q (w 0x15f40bfc19506fe 0x7340e3818f0332 0x46409184f5063a 0x3fc1f3853f013a) (w 0x65602883db0afe 0x65c2be817f0985 0x71e1f3818f0332 0x7361f3832f02a1)))) (q (q (q (w 0x128c01e832b0c91 0x604180841f06f6 0xeb4187418187ce 0x76c237826306f2) (w 0x5a20e8c3e703be 0x6040b381d10286 0x6062bd85810b2a 0x6b42d282a30365)) (q (w 0x8ec0c0857d06fe 0x53c2e781cd0af6 0x13d4020831d03e6 0x6540e381190246) (w 0x15241ed857f00a2 0x3fc1f3856d036a 0x10619181270076 0x12ca091c3e70a45))) (q (q (w 0x1da0c0c1330276 0x12720cac5eb08ba 0xb7c1e641b3828a 0x15c08441b583d2) (w 0x5aa0e3c0090152 0x73625a8305051a 0x10410a83250a5d 0x18d209fc041027e)) (q (w 0xacc16441d181ae 0xe5c246845d032a 0xb7c14583510456 0x11403641d38476) (w 0x109410f818303c6 0x7340668483087e 0x82c288832b028a 0x140c1ed8515002a))))) (q (q (q (q (w 0x5f409f81ff011a 0x1452036c0410076 0x1b40fb83db0322 0x1462036c041027e) (w 0x10a40c784e90402 0x11141a783510a26 0x5428881450476 0x140c0f483db0a2a)) (q (w 0x8220bec51705be 0x173c0ee830f014a 0x7cc0a783ab0752 0xf9c18e803d0c12) (w 0x144c10c837f002a 0x142427f81ff03a6 0x5628a80150a22 0x65c289817f0969))) (q (q (w 0x145400a818f0332 0x1b428b817d07b6 0x234020803b07ce 0xf200ac13f03fe) (w 0x3c1d8406d87ce 0xc9400a400f875e 0x1040a040158646 0x14cc0824015802a)) (q (w 0x1572020c50707ce 0xde4302825d0a5a 0x169c020410587ce 0x118c230842508a6) (w 0xf9c13281aa8083 0x120c0f1862e827f 0xcac19880cd084e 0xb6c16f8561027e)))) (q (q (q (w 0x155c2f68041059a 0x274162855b028a 0x1552020c5390a0e 0xc94020813f8646) (w 0x1942020c0150a4a 0x506141823707ce 0xd641f381c50c95 0x13ba0bec0410646)) (q (w 0x65e2de817f8236 0x7162af81ab87b6 0x141c2ab817d065e 0x5f600a83250082) (w 0x5fa0e6c37f0ab9 0xdfc03641d3842a 0x5940c9406d865e 0xd1c091803d04ae))) (q (q (w 0x81410181b70286 0x14cc1f38107050e 0xc8c2aa809d0a4a 0xc520c9c1ff0a0e) (w 0x8e408d82b304d2 0xb2c16681410652 0x102422f845308d2 0xa2c0c9840b081a)) (q (w 0x15640ff806d0aba 0xb7c04e832f0aa6 0x6ac2af83230aaa 0x14e428385250a66) (w 0x155c0cb85570ac2 0x54192817d0a0e 0xc9429940418082 0x5060e6837080db))))))))) (q (q (q (q (q (q (q (q (w 0x6ec00481730c65 0xf6c2a181f3029e 0x104198855f07ce 0x7dc0c84173802a) (w 0x98c0a0417d8082 0x2942ee80090516 0x5061f38093015e 0x114c0c281670209)) (q (w 0x96406441058842 0x15741a782ff0b72 0xefc2cf83c7046a 0xb2414c83af076e) (w 0x50c08284a508c2 0xf9c132814103be 0xb7c2ad823b058a 0x169c23f855c820b))) (q (q (w 0x177423082850516 0x156c11d82c5059a 0xa2c026855c8283 0x60c1f1818f050a) (w 0x120c240842508aa 0x24c0ef81430686 0x8ec082832b0282 0x155c0f982df0ab6)) (q (w 0x5cc0be806d0ac2 0x4fc00a85250082 0x7142ab406d802a 0x5600a83250a0e) (w 0x542082c3db0a85 0xcbc02083e702a6 0x1040f9806d002a 0x5405984aa802b)))) (q (q (q (w 0x2200ac06d0082 0x46c276404181c2 0x1894118807c80db 0x5840aa834b048e) (w 0xf9c11082c102be 0x7e4249407d864e 0x46c09284b2827f 0x54605581de8283)) (q (w 0x5060a084670969 0x77a0a9c0510a09 0x2ac110815f82aa 0x4fc00a416783de) (w 0x1f610b807c827f 0x5020b9c4430029 0x540b98325042e 0x340b5857a82e7))) (q (q (w 0x14fc0c7832700fa 0x88422184c3008e 0x1f408b850c80fb 0x13d4221860d0986) (w 0x4fc10b81730afa 0x540fc80150076 0x13d203ec0150426 0x50428684c3022e)) (q (w 0x110c09fc217022f 0x5600a807d02ce 0x1f6093812109ad 0x59e0938139099d) (w 0x5ce090811b0999 0x5cc267812d09cd 0x5f61bf828882e7 0x14120c8c23b0b05))))) (q (q (q (q (w 0x4dc26041938c52 0x4dc259419789b6 0x133a0d5c623099a 0x12c20ddc125026e) (w 0x6ee0dd84b50242 0x13e20e2c1ed0925 0xbf20e6c4e1025a 0xf5421382bf06c2)) (q (w 0xe141bf803c83b7 0x7761ed8588807b 0x15420efc21702e5 0x19040a041dd83ba) (w 0x78e10b81df03de 0x112a0f2c053096d 0xc8c1ce40b98172 0x7ce0bd858a83cf))) (q (q (w 0x720f2c32503c9 0xc9c2df401d87ce 0x4f61c0813c83ef 0x542018c1a90061) (w 0x85c11081ab02aa 0x7bc10b81aa82a3 0x54601881e302a2 0xcc07883750011)) (q (w 0x3c605e810d0222 0x15220f1c2a708e1 0x16b41f141ef87b6 0x8260238207872e) (w 0x12ea115c23b0a21 0x135211cc4c907b6 0x92e271823d87b6 0x22127c6470af5)))) (q (q (q (w 0x7bc2bf42538c2a 0x26e04d856283df 0x165430682090985 0x63c2b6857d049e) (w 0x5440f680310442 0x15220e2c1c50c8e 0x1132104c54705be 0xe341b9424f85be)) (q (w 0x45608a84f484ab 0x472059c0b302bd 0x2cc28684dd0352 0x7140a880f10442) (w 0x2ce03581ed0076 0x15f2078c3db0a9d 0x5462c3857305be 0x77416f865b0411))) (q (q (w 0x67c110415f83de 0x62602a8188838b 0x77603e81670a0d 0x135209bc1370979) (w 0x1882104c5430272 0x4420dec1bd0b52 0x854277425780b6 0x141a12cc4d7025a)) (q (w 0x1020e9c5ff03a6 0x141c08d84ef01ba 0x2cc12c81d30b86 0x4e410a84cc8083) (w 0x139a0e9c0410266 0x4cc0e985ff042a 0x139a0e9c041024e 0x22075c0eb01c2)))))) (q (q (q (q (q (w 0x17d427380dd81ba 0x4cc09381d301d6 0x187c25840418082 0x4dc26b40eb8bfe) (w 0x74e2ff861f026f 0x13bc12cc31d0ca9 0x74e0e985070236 0x4e4075825909cd)) (q (w 0x74c099813b024e 0x9c2e340eb8166 0x29408d84ef011e 0xc5c0ee82870a0e) (w 0x74e07580b30012 0xc5c0c9831d0481 0x49c004831709ce 0x10407581d30266))) (q (q (w 0x2ac09684d68083 0xcc06b811109de 0x46c07184ee81d7 0x141a075c0eb0a0e) (w 0x3a406f817f82fe 0x1332075c0eb0012 0x139a0e9c0d70156 0x74c08840e381c6)) (q (w 0x139a071c0e30066 0x38c2f4800901be 0x3ac09981270272 0x94a020c0b30082) (w 0x49c27340e38a56 0xc2a075c17f0266 0x49c288417f863a 0x37407541d38ab6)))) (q (q (q (w 0x6261c6818881bb 0x22e044808b0769 0x96609d81390961 0x37607580e101b9) (w 0x60427781310979 0x60605d844a81c3 0x9a6263813509c1 0x143213bc0ed0ca9)) (q (w 0x4760dd84dd023a 0x96426e81350985 0x13d408c850c826b 0x186a075c0eb0aae) (w 0xa2c28941bb86fe 0x9ee0cc821e84b3 0x4de09a81370aad 0xa2606c83270b81))) (q (q (w 0x44e1c7814d0225 0xa3627c81330af9 0xa462c081270a2d 0xa4e29f81270a05) (w 0x6da010c15d0041 0xdb40864295828a 0x4ec26481d10606 0x4e4271813309f6)) (q (w 0x94a0e8c1270a2a 0x13240e880a30152 0x4ec28a84e309f6 0x74609381390266) (w 0x744129c2170abd 0x13240f28272853b 0x13ec096813109c6 0x85c27d429d853a))))) (q (q (q (q (w 0xafe28a829f8236 0xa760e8855f053a 0x7442af810d057d 0xa7c2af42bf853a) (w 0x3a41be41d183a2 0x36c27d81310992 0xafc0e885150222 0x8d20e8c57f053a)) (q (w 0xc2418682a1027a 0x13ea09ec5e10646 0x15fc08d812704a6 0x632129c3250a2a) (w 0x16b413f416d82da 0xa762f685dc84ff 0x8b214fc19d0729 0xa0a091c3e70246))) (q (q (w 0x8b622a8107058e 0x15b215fc1a305d5 0x13cc0fc84db025a 0x185420b8008858f) (w 0x1552165c0150606 0x84416342d58cc6 0x24604881a90442 0x5b400442c785aa)) (q (w 0xf9c08486430152 0xb2c06c865f00b6 0x4e409384db0a16 0x155416384f30ada) (w 0x832046c091011a 0x54092850b0c86 0x155409884f30c8a 0x15b40cb84c10276)))) (q (q (q (w 0x8440064091811a 0x24400480330bfe 0x142c3228015082a 0x155409884f3024a) (w 0x15b40cb84c10276 0x3e42ec4091811a 0x44406c8011001a 0x5404880a9021a)) (q (w 0x1554279850b0c8a 0x4ec0988197024a 0x3604684c10ada 0x9601280af0b8d) (w 0x1bc07b80170189 0xe82038c02300e2 0x3f2046c357070e 0x6c1234091811e))) (q (q (w 0x3de00a82fc81b3 0x13420b6c38f09c9 0x3620cbc4250866 0x2340c58349049a) (w 0x2361c48357029a 0x36602681610b71 0x155a0b0c3a70219 0xac40a3407d80fa)) (q (w 0xe520a3c2cd059e 0x9bc13a420d84fe 0x93618e83988423 0x8dc11d86510a99) (w 0x57c0f7828b0bb6 0xd9c1b283d30cba 0xa6415b82a104ba 0x153c18e817f061a))))))) (q (q (q (q (q (q (w 0x49c0f7415f86fe 0x9be06d8193046f 0x57e2de83df02be 0xf92137c26f0b79) (w 0x57c137817f0572 0x57e0e883db063a 0x5940b180b10185 0x47c12285ef0496)) (q (w 0xe340a582650662 0x394168819302ea 0x9842e780db01f2 0x57c11a83810c4e) (w 0x7441ed831d0b7a 0x7441ed826e8163 0xf6c11b85bc8187 0x204063414b83a2))) (q (q (w 0x7f417a82ad010e 0x8c411780290396 0xa611883c306c2 0x16f4125813903dd) (w 0x2c4061817f0052 0xa618e81d107b6 0x11411c819d0419 0x42a040c18d00b6)) (q (w 0x834104804504e6 0xa2c040803b0332 0xd9410b85bd03de 0x36c138825d06d6) (w 0xdfc2a7814b0326 0x7441ed802906f6 0x143408f807c8053 0x15f203ec1dd09ba)))) (q (q (q (w 0xa1a040c0d30c1a 0x854075406780ce 0x30e0b782548163 0x67c0a481ed0039) (w 0x5540108034803b 0x860f882130442 0x5419280310239 0x254166401d803a)) (q (w 0xd60ab81e08063 0xe8204ac2df0b3d 0x2ca063c35d0712 0x5fc075401d803a) (w 0x34e24582828167 0x23208fc3230b55 0x36c086408d8346 0x182c2814149864a))) (q (q (w 0x76010801c8297 0x8611d83f907c5 0x4560b9811509b9 0x15f42c0859506bd) (w 0x57e148856082ab 0x161a0a5c14b0a2d 0x58e2a0855d03d2 0x5960d083e70809)) (q (w 0x8620cec0510a19 0xc940e8419f83f6 0x7bc12581210326 0x19142af41e18396) (w 0xc9400a8193024e 0xc6c17e81ef01ca 0x784117823304c2 0x8cc08980f683c3))))) (q (q (q (q (w 0x4841254113845e 0x98409e41ed8396 0x191c07a82f10662 0xa209ec1e10646) (w 0x3d2014c31d0732 0xe407282d10702 0x98c184830d056e 0xe040ba82d081cb)) (q (w 0x4b412541e184c2 0xf6c01484ed0396 0x3940f041f1827a 0x7c40f740e58636) (w 0x1412072c06b01ca 0x4f41ed832503da 0x8e20f6c0e503de 0x44c1238165024a))) (q (q (w 0x8cc13280f70662 0x14140f781ed045e 0x3941f383250646 0x782072c13d07b6) (w 0xb44313803900d6 0x5d201cc2610702 0x91c001801b0316 0xf640ab815d0bde)) (q (w 0xc8c132833106b2 0xe04168803907ce 0xe6072822f04c2 0xf640fe81fb00f9) (w 0xf4c1e0823506c2 0x3de192803901ca 0x8d41e0819f07ad 0x3dc014803901ca)))) (q (q (q (w 0xa40cf403986c2 0x39401c83d901ee 0x7ec18e82188073 0x155c09784c281cb) (w 0x109a070c0e109ea 0x178407283d504b6 0xa2c2ae40e58072 0x44e131847481ef)) (q (w 0x31a092c645050d 0x22418740c78346 0xc9403e40898386 0x16ec044801d027b) (w 0xbf40ed82b706ce 0x72c191825b07a2 0x3941e986530702 0x4f2044c039077a))) (q (q (w 0x72c04483d503f6 0x3941e986530702 0x1f2044c039077a 0x864105836704e2) (w 0xf4c0e581fb03ea 0xe41de86530702 0xd8c0ed413d81ca 0xf4c0e580f5027a)) (q (w 0x194c1c08089077a 0x47201cc0e50072 0x5cc2864089824a 0x3d61a8820681cb) (w 0x11e023819b02d5 0x15742ad83070ac1 0x4961fe822c823b 0x160209ec28f053d)))))) (q (q (q (q (q (w 0x4ec26541578266 0x2d401a41738b02 0x26431e40358832 0x5d6197808a816b) (w 0x133426e813309ad 0x66e09584f48317 0x1ea053c0a708e5 0xa0c2ae85ed06fe)) (q (w 0xbdc2b0407b8a5a 0x70e18e80e0833f 0x76e2da84650769 0x18c42ae81ad0375) (w 0x214236855505be 0x1ec23e80cc83c3 0x17e4236407b8aaa 0xcbc2ad807b03db))) (q (q (w 0xd429c83b50656 0xe42b085e103c2 0xaac188825d03b6 0x16c004859b0076) (w 0x1140e1805700a6 0xd62ab83250626 0xe203dc38b0699 0x3d429c8561037a)) (q (w 0x15740f9828f008e 0x156c2578047897a 0x6400d805700f6 0x16c4004803b002e) (w 0x11401a830b0556 0x182203dc555064a 0xc9401a830b0752 0x1ec197855b008e)))) (q (q (q (w 0xec00b8003008a 0xe2aa805700be 0x7b2023c38b0bcd 0xa9c238859b04f2) (w 0xd4186407b864a 0xc2a07ac325006e 0x3d400482ab006a 0xe03d83250006)) (q (w 0x166c06d805701c1 0xc8c0f140038006 0x114c0698106806b 0xb3423184610822) (w 0xe413680f680f7 0x1554230845307c6 0x111c32440d38aae 0x158417d855d012a))) (q (q (w 0x4940e584a70902 0xa64184825d04c2 0x14e431080d301e6 0xb6c03d809d0202) (w 0x17b42ab855b0aaa 0xa6407c830a80f7 0x15540cf82df01e6 0x31407585570ab6)) (q (w 0xa1c02c801500f6 0x11c01a807d0a0e 0x5c00c80110036 0xc22008c003008a) (w 0xa0c07b825d0b5e 0x44230845307c6 0x17b42ab855b0aaa 0x1f41438059002a))))) (q (q (q (q (w 0x6c0018047006a 0x3ac18e80450032 0xcc06040118006 0x6e2da820e8033) (w 0x11e008801902fd 0x11c155824d0011 0xc07540478022 0x14e2023c04700b3)) (q (w 0xa74049809d0882 0x3f403280d901ee 0xe42b082df063a 0x154004801b011e) (w 0x64143807d002a 0xcec023855700b2 0xc2838011008a 0x5340314019858a))) (q (q (w 0xe2c19786030bca 0x4416280190ab6 0x5d423640198006 0x180c24d8009010a) (w 0x1554008838b065e 0x20c12440478032 0xc8c00880330012 0x11c00c8555054e)) (q (w 0x29c0ee85568023 0x4423685a1006e 0xe00180190aaa 0x36c1928639055d) (w 0x35c029810a8023 0xde19386128033 0x14fc26e84010b01 0x1561ee8008808f)))) (q (q (q (w 0xb3202cc325095d 0xc2031c23b05be 0xd5c1b4403185ca 0x68c1f3808d057e) (w 0x20e12981d080f7 0x2361e4821d072d 0x23e26e832502cd 0x18540c080370011)) (q (w 0x6605f8018806f 0x5fa053c0b901c5 0x640088009010e 0x36c0868135014e) (w 0x62c04784dd02ce 0x62c04780370436 0x137410d813502ce 0x6624d80828023))) (q (q (w 0x7940c082bb0011 0xf2c2cb81d4810f 0x15f41a88046811f 0x11e2c082d90af6) (w 0x20a053c3b50105 0x4426b40bf8382 0x31615380828183 0x20a069c3af0105)) (q (w 0xcbc04140d78766 0x3d62da808281c7 0x20a07ec3a90105 0xaac0414125854a) (w 0x59e0df8082826b 0x20a0c5c3a30661 0xa8c041419f8586 0x6f612080828347)))))))) (q (q (q (q (q (q (q (w 0x20a0dfc4ad0105 0x11ec04141c183ce 0x74632b80828387 0x20a0edc46d0105) (w 0x3c04141dd884e 0x7863158082801f 0x20a0c9c3a30325 0x47c041408b8116)) (q (w 0xa61d18028823f 0x20a089c1130105 0xc041417582ea 0x6e00d80828007) (w 0x38201ac0350105 0x5c40c6408381aa 0x41a02ec38d00ba 0x9cc0b040d58862))) (q (q (w 0x13ac096853e82c3 0x14fc096823e82e3 0xee425c418d89a6 0xe6c29c818d0886) (w 0xfc139418d847e 0x14e201fc10b00d2 0x22085c293042e 0x14c02b83a70122)) (q (w 0xe9a032c10f00ca 0xfa032c0650606 0xfe032806901f6 0xfc029805702c1) (w 0x6840ac8272807f 0xe9a032c05b0212 0xfc00a806502ca 0x9e0c6810b004e)))) (q (q (q (w 0x13ac1cd84430a71 0x5c42694027804e 0x4e429f403f804e 0x9c26982170a72) (w 0x4ec29f4027807e 0x9c25c82170a72 0x9e01384b907de 0x13f201fc1330a91)) (q (w 0x1582032c56102ae 0xfc276406982e6 0x3fc08a403f8a86 0xde19380368123) (w 0x155a084c1390335 0x30606081090b46 0x13d2043c327010d 0x6ac26184dd0252))) (q (q (w 0x156c09984f68213 0xad4079410b8af6 0x43e22e828b032a 0x64045808503b5) (w 0xacc0794019837e 0x22e0b6803a810b 0x135208ac5d70799 0x5fa0abc5050242)) (q (w 0x27404d40c5818a 0x49c2b2409b8ac6 0x58616f856482b3 0x136203dc32300f5) (w 0x159403d80150242 0x164284407b895e 0xbb419e405980f6 0x118422985a704fa))))) (q (q (q (q (w 0x1ee11482250446 0x159416f80c70ad5 0x88c113807b0592 0x12fc09d856480f7) (w 0x10a40d281a70aa6 0x1144251833d069e 0x158c03d828504fa 0x159c11482250446)) (q (w 0x1ee1c282d300b2 0x89413e828501b1 0x5141a1848108aa 0x1ec29382230452) (w 0x180202cc0590ace 0x142203dc2290446 0x60a063c55302b2 0x120c21281970932))) (q (q (w 0x191c2b3814500f6 0x664063832501de 0x149c02c85690aa6 0x48621f827a818f) (w 0x11540acc58d0ac9 0x1ec0b8c48102db 0x566229815880f7 0x159a063c213018d)) (q (w 0x88c00c80e300f6 0x15a429381cf044a 0x15141ed80c700b2 0x5841644019818e) (w 0x1ee2b182270446 0x1ec0acc15908c1 0x88c00c80390ad6 0x31c02c8569044a)))) (q (q (q (w 0x15ac0b886488033 0x8a411282230072 0x1ee02c85690ace 0x31e191806b0031) (w 0x15a4112822302d9 0x39c00d416180b2 0x142402e805f0012 0xa0c228845f0136)) (q (w 0x641128487008a 0xd0c0a180c700f6 0x88c11481610902 0x68425f401b8ace) (w 0x5bc1bd8187027a 0x6c0c580c3071a 0xd0c0a182130aa6 0x1ec0b08481092a))) (q (q (w 0x15a411482230ace 0x26a00dc01900b2 0x88c045850902b2 0x5ec02c8569044a) (w 0xe3c16980190036 0x9da00cc0190036 0x49c284401b864a 0x2f4193810c80b3)) (q (w 0x17e06d80190a76 0x114c1418045055d 0x89411182c908c2 0x1ee02f8563044e) (w 0x1364045c0ab0291 0x6429d807b05c2 0x17e2b2805f0ac6 0x14ec00e81330aa5)))))) (q (q (q (q (q (w 0x159402f84f10032 0x742a9856500b2 0xe7a00cc0190a76 0xddc244405980e6) (w 0xc9408b405f866e 0x144c08d857c80f7 0x37c074809b89f2 0x26c09a817f017b)) (q (w 0x5fc0e6857c8137 0x26c09a80bd07ba 0xf841b7830e8137 0x3d405380bf01ae) (w 0x4d405e8007000a 0x85c221807a800f 0x58c0f584e100f7 0x150404785410b0e))) (q (q (w 0x144c2b981b102ce 0xe40a88587064a 0x1c1db809b0646 0x13843228162811f) (w 0x33421b83cb0076 0x118422e85a7093e 0x161c0e7809d00c6 0x49c2ae40bd8656)) (q (w 0x160c05e8541003a 0xedc04780a701c6 0x144c2be8573026a 0x1c01c8151064a) (w 0xcf2047c09b0646 0x10cc2d381d5078a 0x2f4031846308c2 0x160c0c88541013a)))) (q (q (q (w 0x7840d881670656 0x54404780d701a6 0x144c00380390b0e 0xc8c19285730afa) (w 0x1572003c1350136 0x85427c857d0266 0x1e00380f10426 0xfc2000c0190001)) (q (w 0x641f5408f8032 0x29e00c832c8137 0x43a03bc01900ed 0x24407240198032) (w 0x2f619381808123 0x23a05fc5c301b9 0x8c108408f8136 0x30e19282568137))) (q (q (w 0x1412063c0e30385 0x222069c543024e 0x1b428240898342 0x85c04381aa80db) (w 0x187c00440d783be 0xc8c0ff80b70bee 0x21c26140b7817a 0x137410b84f50252)) (q (w 0x85c048408781ae 0x62a043c08701af 0x21a06ec03d02fa 0x185a072c13f0886) (w 0x1fe03f863703f2 0x1840fc82170581 0xc8c2e081f70066 0x21c322808701ca))))) (q (q (q (q (w 0x2f403f800880c3 0x7dc01980ad00c2 0x21c19180e50b82 0xcc0a480e08067) (w 0x15ea030c0bb00ae 0x1fe2ad84c50276 0x2ec19180610221 0xa1c04d82ee80c3)) (q (w 0x184019811f00fa 0x1f201ac0350382 0x70401a831f05e6 0xd6030803301d6) (w 0xa401980610161 0x18407580350646 0xcc03e40358066 0x21e0e9857a80c3))) (q (q (w 0x2ca04dc0d30a91 0x3ac19182a901be 0x46428240bb8066 0xe4c2ab40bd89da) (w 0x312069c3510c76 0x18406080db0052 0x76a030c0330646 0x18405680350b36)) (q (w 0xa41ed803e80c3 0x186019832300c2 0xa41ed80bd0209 0x2ec0898008817b) (w 0xc8c03080bd01d6 0x2c2030c0350066 0x43205dc0610066 0x38405680b7017e)))) (q (q (q (w 0xd401983230182 0x4da01ac0610176 0x2ec01a8289006e 0x97a019c03300c2) (w 0x1f201ac0010892 0x2201bc32501ae 0x1861f38007019e 0xf6c19280b10135)) (q (w 0x26e01b80150c8a 0x68c1f381a700b1 0x2de18e83e4815b 0x26c19180e30245) (w 0x2ee01b8015029a 0x540d081890011 0x53c0528287006e 0xc9401b80150882))) (q (q (w 0x2fe04e8026814b 0x2b2062c325050d 0xdc00a809b06fe 0xf7c1b3800e815b) (w 0x113c2c8400f8136 0x340af8087012a 0x2b405d80610646 0x2dc1db825d064a)) (q (w 0x37c09a830f001e 0x26c0d081890012 0xdc00a80c502ca 0x25610c80a5063a) (w 0x17ac10f80a10505 0x2fc11d85d5087e 0x103c2ca84a9093e 0x14342bd85810a7e))))))) (q (q (q (q (q (w 0xedc04a81550aae 0xc3c12e800f016e 0x4d410c831d01be 0x5940c480610012) (w 0xf9c06280ad0342 0x341928037002a 0x26c05280bb0646 0x72c1c081d0801f)) (q (w 0x26c01b81dd05f2 0x3e007803703fa 0x3e00783250161 0x3e007807b006d) (w 0x3c3234015895e 0x4940ba80c6806f 0x18600780e3033e 0xfa203dc00f00d5))) (q (q (w 0x3f401e4095801e 0x1ec01d409b8c12 0xa5c04d830880f7 0x6ec02680590bc2) (w 0x3c1bf81a3070a 0x99c0178034809b 0x1ca017c3e30506 0xd61bf80d90346)) (q (w 0x116c228845f028d 0x40c06880a7005e 0xcc006823b0202 0x5a405782d8805f) (w 0x57401d80c900a2 0x2cc038818f0342 0xb3416782db0532 0x8ec143807d0046)))) (q (q (q (w 0xcc00680ff010e 0x2240374071801e 0x41c02480450076 0x8c03884630822) (w 0x1be07f828700fa 0x3fc14c80f90165 0xdec0694071801e 0x11841db849107ca)) (q (w 0xb6c03880f3035e 0x94035815b0076 0xa1c03e8093017e 0x3ac0de83990012) (w 0xcc006823b01fe 0xedc0464025801e 0xdec250848d07ca 0x9f421c84510bd6))) (q (q (w 0xe44308808c80d7 0x118422e8491093e 0x9741848299059e 0x94037828500d6) (w 0xcc006823b005e 0x1524290815f010e 0x6f41cc80090016 0xaf401a857d0b2a)) (q (w 0x2f414380eb0232 0x3c01b812701fe 0x123c00c824e8017 0x2ca00cc2df091a) (w 0xedc07d81af0532 0xc74019800d07ca 0x63c1bd8067001e 0xd4400c811d0722))))) (q (q (q (q (w 0x8c01a855d01ee 0xc740de83990012 0x14742f680bd0006 0x1f401b855b01d6) (w 0x155c16f80ff050e 0xcc006800b0ac2 0x25401d400b801e 0x961c680748047)) (q (w 0x3fc2a4802900d9 0x6da017c3db001e 0x2740818203040a 0x25a033c033001a) (w 0x1ae06a81070402 0x50c033805180a2 0x184132823504a2 0xcc0068027013a))) (q (q (w 0xbc1c580e30076 0xbe0078607003a 0x3fc2a4821700d9 0x7e4048402f805e) (w 0x18607f81c5042e 0xec14a82170be5 0x27401780ff00c2 0x740138033001a)) (q (w 0x19e10282030206 0xbc037c21709ed 0x1c40a2805080e3 0xcc006809d0236) (w 0xec033801d004e 0x674035405180c2 0x18401d805105b2 0x34013809d00ce)))) (q (q (q (w 0xbc07f801d0066 0x1e40e481b880a3 0x1240ec81d702ee 0x104421981850306) (w 0x54c0318463084a 0x274014803b028a 0x3403681570c8a 0x146c2a580ff0066)) (q (w 0x7429b802f0a9a 0x14401c85510a92 0x454018402f801e 0x12601781928063) (w 0xc2a028c00f0219 0x3c0de4061801e 0x19e007853480c7 0x1852035c00f0605))) (q (w 0x3c05c406d801e 0x106007804080e3 0x14aa039c00f0bfd 0x3c0144075801e) (w 0x1e600783448053 0xea007c00f0179 0x5b80b6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787947744971800582),(1,105562713768000),(3,16107331696),(5,136352328269855),(6,1753174),(7,105565599809651),(8,10201079832),(10,241),(12,913636323205020597603118276642),(13,14765252747),(14,1581239),(15,136353804386393),(16,3837386685927330725902),(17,1974318),(18,100617059180686),(19,1490998),(20,12483534963),(21,10671538318),(23,12953534495),(24,299612924825390815511258259481),(25,215),(26,16174424178),(27,231),(28,2039994),(29,1425454),(30,132506319274158),(31,105565599793210),(32,136351723864161),(33,6493956555211755569288),(35,614090803521047506708350033967),(36,106115355623539),(38,1085469776590258290),(40,10671571094),(42,87421443195014),(44,8892402629995918655633),(45,87420906364974),(46,11745353867),(47,299614436425337644823962026018),(48,14765670554),(49,120956816351346),(50,136352328024184),(51,96217938993287),(52,136352327925880),(53,87421443252359),(54,87421711687819),(55,126456790040604),(56,100615985438855),(57,100615985512601),(58,100615985537171),(59,6937411062853300203674309803769890),(60,100615985504398),(61,46),(63,126456723275878),(64,16107307089),(65,864778550032621712),(66,12618036868312149450837),(69,100615985537177),(71,247613398103517339262421909510),(72,10604478616),(90,11437373171306787553299),(96,12886179992),(97,96217938968721),(101,127004197142558),(102,13208332681419566800943),(110,1085473625552044147),(112,12886179984),(117,12886196380),(123,1080969470195408960),(132,10470228112),(133,126456723374182),(144,1950120765420929071),(154,14161174642),(155,12886147216),(160,86871888756833),(164,10671595670),(165,9150449851754554531870),(180,31435871654537908059422734),(181,31133049948863736691679246),(201,102265185525790),(209,15839436914),(217,13208337187767973240879),(218,113643491624268673533354039),(227,5866758253904691077258),(230,1080949682677350497),(242,10671497355),(277,1035914781552861214),(286,102264782872600),(289,716156463526068362),(300,1080950778497736734),(308,1080947483117224001),(309,1616854395612930118),(320,12322888965331752443921),(323,12886196368),(326,131951865233473),(333,10671571086),(343,10671595662),(364,1035927976296177703),(494,10671562899),(509,31435871654542306642878486),(537,3547447),(543,3547457),(545,12953264273),(546,36573843430029008950460454),(554,3514703),(556,1504383700329660486),(558,3383639),(664,34155991790804699544371238),(714,1117019159009239136),(717,10671579270),(740,3514721),(753,29319845722928921377816598),(757,3383631),(758,1035945574924869696),(760,13208413754460270542886),(765,837755299107913753),(780,96217066512527),(795,12953452697),(797,1657386792527921249),(801,716158662683549838),(802,12953444505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2512431,get4 s2512431 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2512431 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xf2033c0670075 0x30c01d403d82f6 0x21e30c803a80fb 0xea044c6450075) (w 0x5ec06e405d80ba 0x1360bd804c811b 0x32012c0250075 0x9ac02f400d8066)) (q (w 0x2240a281b3088a 0xe5c0bc82170122 0x8ac12c80190c76 0x3416f850f09fe) (w 0x144428b851306a2 0xee017850d0092 0x504044808d0069 0xbc28682170122))) (q (q (w 0x422017c0390076 0xc4c2f1403b842e 0x3a402880610126 0x6a40214049826a) (w 0x2402b802b0026 0x73411d828b0092 0x4e0f2800d042e 0xf6c01485fb0479)) (q (w 0x110c00f80470026 0xbc0068033003a 0x1140c7816a8027 0x2a401580438c6e) (w 0x11e1ee800d0012 0x11c07680430535 0x4c040803b001a 0x22009c07b005e)))) (q (q (q (w 0xee0f283dd00d6 0x10e26f812d00dd 0xec262813100dd 0xbc009857b0086) (w 0x9c01b8039002a 0x21403b4013803a 0x11742e48329001a 0xf3424f84a70bd6)) (q (w 0xb7c006401d86a2 0x144c0c98259003a 0x144428b850d09fe 0x73c009800b0296) (w 0x4c0058192803b 0xa1c0d68058805f 0xdfc0d1837f070a 0x76009801d005e))) (q (q (w 0xf6c0098029007d 0x137400f80308053 0x90c060401f8ada 0xc15780490056) (w 0x155c07b85ed05be 0xe00680330026 0x4e4008806700a9 0x14403e80828057)) (q (w 0x7c03380090146 0x15ec2be85950476 0x3400181e90056 0x17401480130066) (w 0x16c1574003803a 0x4c001806900ca 0x42244003803a 0x10cc22a8459016a))))) (q (q (q (q (w 0x13c241848104d6 0x14c401085f1005a 0x3dc2f68351028a 0x14742ad85570aba) (w 0x12a2000c0130a86 0x7a41a881b50242 0x6c03181c6803f 0x1fc085831d01b6)) (q (w 0x6c0e340218026 0x131c00dc31d01b6 0x8400f8007051a 0x7409d81390022) (w 0xc019800d0002 0xb8c047401f8052 0x27c025826b05ba 0x5a40d984450132))) (q (q (w 0x16540cc823b07f6 0x15e42bd857d05b2 0x40f4801f0a42 0xc0e78033001a) (w 0x114321801a8003 0x19409c816b0022 0xa2c0cc800d00d2 0x15842c085870b0a)) (q (w 0x7400980030002 0x132001c0230003 0x115414084bd035a 0x156c2ab80cd0902) (w 0xf419580290026 0x6e00680010006 0x120c00fc43f043d 0x7a4006818f019a)))) (q (q (q (w 0x4e40088021009a 0x7a008c03d0656 0x3340268483031e 0x740f480110af6) (w 0xc01e832b0052 0xe00d800d0002 0x4001803500d1 0xdc01c80130052)) (q (w 0xe2cd80728003 0x9c00280870049 0x3c00c40058002 0x1040028199072e) (w 0x34286828704b2 0x141c27f8001004e 0x2c28b851106a2 0x3c06540058026))) (q (q (w 0x14009800b0026 0x1d40368008800b 0x4c00180c0801b 0x9c0028071001a) (w 0x22c09b40038002 0x4013801301c2 0x1382001c003000a 0x14c27c80790256)) (q (w 0x1c0388009001a 0x4bc0a484f8800b 0x1413484c70156 0x2c001855d0a26) (w 0xe400080270026 0xe1098001802a 0x2002c2150001 0x14075400181de)))))) (q (w 0x14c14d40078006 0x1407080c100aa 0x1c028829b002e 0x180070002) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h39 h55 h59 h61 h84 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2512431 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u61 Z1465 61),Z3341,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z441 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3791,(R u65 Z441 65)⟩,⟨(R u16 Z725 16),(R u109 Z2307 109),Z3963,(R u16 Z725 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u126 (R u117 Z2787 117) 126),(R Z4139 u112 112),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3540,(R u65 Z130 65)⟩,⟨Z534,(R u109 Z2091 109),Z3860,Z534⟩,⟨(R u16 Z784 16),(R u126 Z2375 126),(R Z3999 u112 112),(R u16 Z784 16)⟩,⟨(R u84 Z1214 84),(R Z2910 u128 128),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨Z282,Z1781,Z3620,Z282⟩,⟨Z595,(R u98 Z2158 98),Z3907,Z595⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R Z2619 u55 55) u59 59),Z4046,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1280,(R u126 Z3003 126),Z1280,Z1280⟩⟩,⟨⟨(R Z349 u103 103),(R u117 (R u109 Z1886 109) 117),Z3721,(R Z349 u103 103)⟩,⟨Z652,Z2230,Z3936,Z652⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u84 Z2693 84),Z4077,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u126 (R u94 Z3222 94) 126),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u94 Z1478 94),Z3460,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z449 65),(R u39 Z2017 39),Z3817,(R u65 Z449 65)⟩,⟨(R (R Z771 u80 80) u95 95),(R (R u109 Z2323 109) u125 125),Z3967,(R (R Z771 u80 80) u95 95)⟩,⟨(R Z1179 u95 95),(R u127 Z2841 127),Z4165,(R Z1179 u95 95)⟩⟩,⟨⟨(R u84 Z187 84),(R u34 (R u1 Z1669 1) 34),Z3572,(R u84 Z187 84)⟩,⟨Z543,(R u109 Z2103 109),Z3864,Z543⟩,⟨(R u16 Z788 16),(R (R Z2456 u47 47) u64 64),Z4023,(R u16 Z788 16)⟩,⟨(R u84 Z1225 84),Z2946,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨Z314,(R (R Z1795 u97 97) u103 103),Z3665,Z314⟩,⟨(R Z616 u80 80),(R (R Z2191 u47 47) u59 59),Z3915,(R Z616 u80 80)⟩,⟨(R u84 Z948 84),Z2643,(R Z4056 u112 112),(R u84 Z948 84)⟩,⟨(R u18 Z1290 18),(R (R Z3093 u59 59) u64 64),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z401 u80 80),(R u34 Z1910 34),Z3758,(R Z401 u80 80)⟩,⟨(R u109 Z657 109),Z2240,Z3943,(R u109 Z657 109)⟩,⟨Z1025,(R u117 Z2733 117),Z4095,Z1025⟩,⟨Z1401,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u94 Z1529 94),Z3467,(R u65 Z115 65)⟩,⟨(R (R Z510 u66 66) u90 90),Z2053,Z3829,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z775 u80 80) u95 95),(R (R u109 Z2328 109) u125 125),Z3975,(R (R Z775 u80 80) u95 95)⟩,⟨Z1184,(R (R Z2880 u55 55) u64 64),Z1184,Z1184⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1736 98),Z3578,(R u65 Z226 65)⟩,⟨Z547,(R u34 Z2119 34),Z3895,Z547⟩,⟨(R u16 Z792 16),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4030,(R u16 Z792 16)⟩,⟨Z1235,(R (R Z2960 u123 123) u125 125),Z1235,Z1235⟩⟩,⟨⟨(R u39 Z320 39),(R u98 Z1828 98),Z3683,(R u39 Z320 39)⟩,⟨Z630,(R Z2217 u123 123),Z3922,Z630⟩,⟨(R u84 Z952 84),Z2652,Z4063,(R u84 Z952 84)⟩,⟨Z1344,Z3117,Z1344,Z1344⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1936 98),Z3763,(R Z405 u80 80)⟩,⟨(R u109 Z663 109),Z2257,Z3947,(R u109 Z663 109)⟩,⟨(R u117 Z1065 117),(R (R u117 Z2747 117) u125 125),Z4118,(R u117 Z1065 117)⟩,⟨Z1427,Z3324,Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u94 (R (R Z1547 u86 86) u90 90) 94),Z3498,(R u65 Z126 65)⟩,⟨Z528,Z2064,Z3848,Z528⟩,⟨(R u16 Z780 16),(R u109 Z2362 109),Z3981,(R u16 Z780 16)⟩,⟨Z1191,Z2897,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z237 65),(R u39 Z1751 39),Z3613,(R u65 Z237 65)⟩,⟨Z555,(R u98 Z2151 98),Z3901,Z555⟩,⟨(R u16 Z796 16),(R u34 (R u18 Z2561 18) 34),Z4035,(R u16 Z796 16)⟩,⟨Z1260,Z2969,Z1260,Z1260⟩⟩,⟨⟨Z332,(R u98 Z1838 98),Z3704,Z332⟩,⟨Z647,(R Z2222 u123 123),Z3926,Z647⟩,⟨(R u84 (R u82 Z999 82) 84),(R u84 Z2682 84),Z4071,(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3122 u123 123) u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1944 98),Z3774,(R u1 Z423 1)⟩,⟨(R u94 Z703 94),Z2269,Z3957,(R u94 Z703 94)⟩,⟨(R u18 Z1089 18),(R (R u117 Z2752 117) u125 125),(R Z4133 u112 112),(R u18 Z1089 18)⟩,⟨(R u84 Z1437 84),Z3333,(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u61 Z1466 61),Z3403,(R u65 Z24 65)⟩,⟨(R u65 Z443 65),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3792,(R u65 Z443 65)⟩,⟨(R u16 Z726 16),(R u109 Z2309 109),Z3964,(R u16 Z726 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u126 Z2793 126),Z4154,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z172,(R u34 (R u1 Z1663 1) 34),Z3542,Z172⟩,⟨Z539,Z2093,Z3861,Z539⟩,⟨(R u16 Z785 16),(R u127 (R u109 Z2420 109) 127),Z4018,(R u16 Z785 16)⟩,⟨(R u84 Z1215 84),Z2912,(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1782,Z3632,(R (R Z298 u66 66) u86 86)⟩,⟨(R Z612 u80 80),(R u98 Z2160 98),(R Z3909 u112 112),(R Z612 u80 80)⟩,⟨Z917,(R (R Z2620 u55 55) u59 59),Z4050,Z917⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z3015 u90 90) u114 114),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R Z352 u103 103),(R u117 (R u109 Z1898 109) 117),Z3724,(R Z352 u103 103)⟩,⟨(R u109 Z653 109),Z2231,Z3937,(R u109 Z653 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u117 Z2727 117),Z4081,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1394,(R u126 (R u94 Z3223 94) 126),Z1394,Z1394⟩⟩⟩,⟨⟨⟨Z88,(R u94 Z1479 94),Z3463,Z88⟩,⟨(R u65 Z450 65),(R u39 Z2019 39),Z3823,(R u65 Z450 65)⟩,⟨(R Z772 u80 80),(R (R u109 Z2325 109) u125 125),Z3970,(R Z772 u80 80)⟩,⟨(R Z1180 u95 95),(R u127 (R u117 Z2843 117) 127),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨Z194,(R u34 Z1723 34),Z3574,Z194⟩,⟨Z544,(R u109 Z2109 109),Z3866,Z544⟩,⟨(R u16 Z789 16),Z2488,(R Z4025 u112 112),(R u16 Z789 16)⟩,⟨(R u84 Z1226 84),Z2947,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨(R u39 Z316 39),Z1799,Z3668,(R u39 Z316 39)⟩,⟨(R Z617 u80 80),(R (R Z2193 u47 47) u59 59),Z3916,(R Z617 u80 80)⟩,⟨(R u84 Z949 84),(R Z2645 u123 123),Z4057,(R u84 Z949 84)⟩,⟨(R u18 Z1303 18),(R (R Z3094 u59 59) u64 64),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z402,(R u34 Z1911 34),Z3760,Z402⟩,⟨Z658,Z2242,Z3944,Z658⟩,⟨Z1037,(R u117 Z2736 117),Z4099,Z1037⟩,⟨Z1404,Z3317,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 (R u94 Z1530 94) 126),Z3488,(R u65 Z116 65)⟩,⟨Z512,Z2056,Z3830,Z512⟩,⟨(R Z776 u95 95),Z2329,Z3977,(R Z776 u95 95)⟩,⟨Z1185,(R (R Z2881 u55 55) u64 64),Z1185,Z1185⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1739 98),Z3579,(R u65 Z231 65)⟩,⟨Z548,(R u34 Z2122 34),Z3896,Z548⟩,⟨(R u16 Z793 16),(R u34 (R u18 Z2551 18) 34),Z4031,(R u16 Z793 16)⟩,⟨Z1236,(R (R Z2961 u123 123) u125 125),Z1236,Z1236⟩⟩,⟨⟨Z328,(R u98 Z1829 98),Z3684,Z328⟩,⟨Z632,Z2218,Z3923,Z632⟩,⟨Z963,(R Z2670 u20 20),Z4065,Z963⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3118 u123 123) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z406,(R u98 Z1937 98),Z3765,Z406⟩,⟨(R u109 Z664 109),Z2258,Z3950,(R u109 Z664 109)⟩,⟨(R u117 Z1069 117),(R (R u117 Z2748 117) u125 125),Z4120,(R u117 Z1069 117)⟩,⟨(R u84 Z1428 84),Z3325,(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1606,Z3536,(R u65 Z127 65)⟩,⟨Z529,Z2068,Z3849,Z529⟩,⟨(R u16 Z781 16),(R u126 (R u109 Z2363 109) 126),Z3985,(R u16 Z781 16)⟩,⟨Z1192,(R Z2906 u128 128),Z1192,Z1192⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z1763 39),Z3614,(R u65 Z238 65)⟩,⟨Z556,(R u98 Z2152 98),Z3902,Z556⟩,⟨(R u16 Z797 16),Z2594,Z4036,(R u16 Z797 16)⟩,⟨Z1273,(R Z2990 u62 62),Z1273,Z1273⟩⟩,⟨⟨Z334,(R u98 Z1839 98),Z3706,Z334⟩,⟨(R u109 Z648 109),Z2223,Z3929,(R u109 Z648 109)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2690,Z4073,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u61 Z3137 61) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z429,(R u98 Z1950 98),Z3784,Z429⟩,⟨(R u94 Z705 94),(R Z2270 u112 112),Z3958,(R u94 Z705 94)⟩,⟨Z1129,Z2753,(R Z4135 u112 112),Z1129⟩,⟨(R u84 Z1438 84),Z3335,(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 Z1467 61),Z3422,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),Z2011,Z3800,(R u65 Z446 65)⟩,⟨Z735,(R u109 Z2313 109),Z3965,Z735⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 (R u117 Z2834 117) 127),Z4156,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u84 Z175 84),(R u34 (R u1 Z1666 1) 34),Z3543,(R u84 Z175 84)⟩,⟨Z541,(R u109 Z2096 109),Z3862,Z541⟩,⟨(R u16 Z786 16),(R u127 (R u109 Z2424 109) 127),Z4019,(R u16 Z786 16)⟩,⟨Z1217,(R u61 Z2917 61),Z1217,Z1217⟩⟩,⟨⟨Z300,Z1792,Z3635,Z300⟩,⟨(R Z613 u80 80),Z2170,Z3912,(R Z613 u80 80)⟩,⟨Z935,(R Z2641 u123 123),Z4051,Z935⟩,⟨(R (R Z1285 u81 81) u90 90),Z3086,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z383,Z1905,Z3745,Z383⟩,⟨(R u109 Z654 109),Z2233,Z3938,(R u109 Z654 109)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u117 Z2729 117),(R Z4085 u112 112),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1398,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1398,Z1398⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u94 Z1481 94),Z3464,(R u1 Z99 1)⟩,⟨(R u65 Z452 65),(R u39 Z2020 39),Z3826,(R u65 Z452 65)⟩,⟨(R (R Z773 u80 80) u95 95),(R (R u109 Z2326 109) u125 125),(R Z3972 u112 112),(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1181 u95 95),(R u127 (R u117 Z2847 117) 127),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 (R Z1729 u2 2) 34),Z3575,(R u1 Z207 1)⟩,⟨Z545,(R Z2114 u97 97),Z3875,Z545⟩,⟨(R u16 Z790 16),(R Z2513 u53 53),Z4026,(R u16 Z790 16)⟩,⟨(R u84 Z1227 84),Z2958,(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨Z317,(R u98 Z1826 98),Z3670,Z317⟩,⟨Z618,(R (R Z2195 u47 47) u59 59),Z3918,Z618⟩,⟨(R u84 Z950 84),(R Z2646 u123 123),Z4059,(R u84 Z950 84)⟩,⟨(R u18 Z1308 18),(R (R Z3096 u59 59) u64 64),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨(R Z403 u80 80),(R u34 Z1916 34),Z3761,(R Z403 u80 80)⟩,⟨(R u109 Z659 109),Z2252,Z3945,(R u109 Z659 109)⟩,⟨Z1063,(R u117 Z2742 117),(R Z4115 u112 112),Z1063⟩,⟨(R u84 Z1425 84),Z3318,(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 (R u94 Z1536 94) 126),Z3493,(R u65 Z118 65)⟩,⟨Z522,(R (R Z2058 u103 103) u112 112),Z3831,Z522⟩,⟨(R u16 Z778 16),(R (R Z2354 u45 45) u62 62),Z3978,(R u16 Z778 16)⟩,⟨Z1186,(R (R Z2883 u55 55) u64 64),Z1186,Z1186⟩⟩,⟨⟨(R u65 Z232 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3591,(R u65 Z232 65)⟩,⟨Z550,(R u34 Z2125 34),Z3897,Z550⟩,⟨(R u16 Z794 16),(R u34 (R u18 Z2557 18) 34),Z4032,(R u16 Z794 16)⟩,⟨Z1247,(R (R Z2964 u123 123) u125 125),Z1247,Z1247⟩⟩,⟨⟨Z329,(R u98 Z1836 98),Z3686,Z329⟩,⟨Z645,(R Z2219 u123 123),Z3924,Z645⟩,⟨(R u84 (R u82 Z997 82) 84),Z2679,Z4068,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3119 u123 123) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1938 98),Z3771,(R u1 Z417 1)⟩,⟨Z665,Z2259,(R Z3952 u112 112),Z665⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R u117 Z2750 117) u125 125),Z4121,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u84 Z1429 84),Z3327,(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u16 Z1623 16),Z3538,(R u65 Z128 65)⟩,⟨Z531,(R Z2085 u45 45),Z3854,Z531⟩,⟨(R u16 Z782 16),(R u126 (R u109 Z2365 109) 126),Z3987,(R u16 Z782 16)⟩,⟨Z1202,(R Z2907 u128 128),Z1202,Z1202⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z1765 39),Z3616,(R u65 Z239 65)⟩,⟨Z557,(R u98 Z2154 98),Z3903,Z557⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2615 u55 55) u59 59),Z4039,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1274,(R u126 Z2992 126),Z1274,Z1274⟩⟩,⟨⟨Z340,Z1852,Z3716,Z340⟩,⟨Z650,Z2226,(R Z3931 u112 112),Z650⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u84 Z2691 84),Z4075,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u126 Z3220 126),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3787,(R u65 Z434 65)⟩,⟨(R Z719 u80 80),(R Z2271 u112 112),Z3959,(R Z719 u80 80)⟩,⟨Z1135,(R (R Z2778 u53 53) u62 62),(R Z4137 u112 112),Z1135⟩,⟨(R u84 Z1440 84),Z3337,(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1468 u30 30) u31 31),Z3428,(R u65 Z28 65)⟩,⟨(R u65 Z447 65),(R u39 Z2014 39),Z3813,(R u65 Z447 65)⟩,⟨(R (R Z750 u31 31) u47 47),(R u109 Z2320 109),Z3966,(R (R Z750 u31 31) u47 47)⟩,⟨(R Z1177 u95 95),(R u127 Z2837 127),Z4163,(R Z1177 u95 95)⟩⟩,⟨⟨(R u84 Z184 84),(R u34 (R u1 Z1668 1) 34),Z3559,(R u84 Z184 84)⟩,⟨Z542,(R u109 Z2102 109),Z3863,Z542⟩,⟨(R u16 Z787 16),(R u127 Z2427 127),Z4020,(R u16 Z787 16)⟩,⟨Z1218,(R u61 Z2918 61),Z1218,Z1218⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1794 u97 97) u103 103),Z3639,(R u39 Z310 39)⟩,⟨Z615,Z2185,Z3914,Z615⟩,⟨(R Z938 u20 20),(R Z2642 u123 123),Z4054,(R Z938 u20 20)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z3092 u59 59) u64 64),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R Z400 u80 80),(R u34 Z1906 34),Z3756,(R Z400 u80 80)⟩,⟨Z656,Z2235,Z3940,Z656⟩,⟨Z1023,(R u117 Z2732 117),Z4091,Z1023⟩,⟨Z1400,(R u127 Z3260 127),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1499 u95 95) u125 125),Z3465,(R u1 Z103 1)⟩,⟨Z486,(R u39 Z2021 39),Z3828,Z486⟩,⟨(R (R Z774 u80 80) u95 95),(R (R u109 Z2327 109) u125 125),Z3973,(R (R Z774 u80 80) u95 95)⟩,⟨Z1182,(R u127 Z2850 127),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1735 98),Z3577,(R u1 Z212 1)⟩,⟨Z546,Z2117,Z3881,Z546⟩,⟨(R u16 Z791 16),(R u117 Z2525 117),Z4028,(R u16 Z791 16)⟩,⟨Z1228,(R (R Z2959 u123 123) u125 125),Z1228,Z1228⟩⟩,⟨⟨(R u39 Z319 39),(R u98 Z1827 98),Z3680,(R u39 Z319 39)⟩,⟨Z621,(R (R Z2196 u47 47) u59 59),Z3919,Z621⟩,⟨(R u84 Z951 84),Z2647,Z4061,(R u84 Z951 84)⟩,⟨Z1341,Z3111,Z1341,Z1341⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z1932 98),Z3762,(R Z404 u80 80)⟩,⟨(R u109 Z660 109),Z2253,Z3946,(R u109 Z660 109)⟩,⟨(R u117 Z1064 117),(R u117 Z2745 117),Z4116,(R u117 Z1064 117)⟩,⟨Z1426,Z3321,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 (R u94 Z1542 94) 126),Z3496,(R u65 Z125 65)⟩,⟨Z524,(R (R Z2059 u103 103) u112 112),Z3847,Z524⟩,⟨(R u16 Z779 16),(R u126 (R u109 Z2361 109) 126),Z3979,(R u16 Z779 16)⟩,⟨Z1190,(R (R Z2884 u55 55) u64 64),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z233 65),Z1746,Z3596,(R u65 Z233 65)⟩,⟨Z551,(R u98 Z2145 98),Z3900,Z551⟩,⟨(R u16 Z795 16),(R u34 (R u18 Z2560 18) 34),Z4034,(R u16 Z795 16)⟩,⟨Z1248,Z2965,Z1248,Z1248⟩⟩,⟨⟨Z331,(R u98 Z1837 98),Z3688,Z331⟩,⟨Z646,(R Z2221 u123 123),Z3925,Z646⟩,⟨(R u84 (R u82 Z998 82) 84),(R u84 Z2680 84),(R Z4070 u112 112),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3120 u123 123) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1943 98),Z3773,(R u1 Z421 1)⟩,⟨Z702,Z2265,Z3955,Z702⟩,⟨(R u18 Z1077 18),(R (R u117 Z2751 117) u125 125),Z4122,(R u18 Z1077 18)⟩,⟨Z1430,Z3328,Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1628 u30 30) u31 31) u64 64),Z3539,(R u65 Z129 65)⟩,⟨Z532,(R Z2089 u45 45),Z3858,Z532⟩,⟨(R u16 Z783 16),(R u126 Z2374 126),Z3995,(R u16 Z783 16)⟩,⟨(R u84 Z1213 84),(R Z2909 u128 128),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨Z275,Z1780,Z3619,Z275⟩,⟨Z562,(R u98 Z2157 98),Z3904,Z562⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2616 u55 55) u59 59),(R Z4041 u112 112),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1277,(R u126 Z2997 126),Z1277,Z1277⟩⟩,⟨⟨Z343,(R (R Z1877 u45 45) u53 53),Z3719,Z343⟩,⟨(R u109 Z651 109),Z2229,Z3934,(R u109 Z651 109)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u84 Z2692 84),Z4076,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u126 (R u94 Z3221 94) 126),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3789,(R u65 Z437 65)⟩,⟨Z724,(R u109 Z2304 109),Z3961,Z724⟩,⟨(R (R Z1151 u31 31) u55 55),(R u126 (R u117 Z2781 117) 126),(R Z4138 u112 112),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1447,Z3339,Z1447,Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
