import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2576964 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133053390143546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879702697) (lf 50033349713947) (lf 3211535)) (node (node (lf 10035389090457605734408) (lf 138555109113976) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 66524279136281) (lf 1612345848116068390) (lf 3408215)) (node (lf 1237135) (lf 1679555) (lf 68727060930637) (lf 3391869)) (node (lf 58827026554891) (lf 183623811153934) (lf 112434676543674628493180980) (lf 11677319203))) (node (node (node (lf 4764917767) (lf 16241279043) (lf 4764917767) (lf 4764917767)) (lf 102816619602099) (lf 999919527894007962) (lf 3162411)) (node (lf 7748434236364146507923) (lf 11584834534455803985946) (lf 1071983720075411622) (lf 3514795)) (node (lf 1482915) (lf 127008023060679) (lf 9298240007367613317292) (lf 12482723856)) (node (lf 8633913991695749628042) (lf 50033618231379) (lf 70926621122617) (lf 15435874339))) (node (node (node (lf 5033517067) (lf 15369715802) (lf 5033517067) (lf 5033517067)) (lf 7852171315) (lf 138553297944788) (lf 3522871)) (node (lf 14429905047) (lf 68723570860061) (lf 136905372803273) (lf 3457387)) (node (lf 96218610196615) (lf 1663051) (lf 132507192107185) (lf 11677319192)) (node (lf 15906218125) (lf 8929188018558074372242) (lf 139104664527069) (lf 117659421818926))) (node (node (node (lf 13691617421) (lf 16912449637) (lf 13691617421) (lf 13691617421)) (lf 11437233557518980268054) (lf 8929260084949279064226) (lf 3293509)) (node (lf 14698111123) (lf 12685090993) (lf 131407546245323) (lf 3473779)) (node (lf 7046832169) (lf 6241787981) (lf 1666395641519685682) (lf 1335324)) (node (lf 792729753094504590) (lf 122060220809366) (lf 1056889) (lf 15369420854)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 16174686377) (lf 1558295504352788506) (lf 3522835)) (node (lf 5570224147) (lf 12416639145) (lf 128108608643239) (lf 3359067)) (node (lf 122056126677134) (lf 1876169) (lf 139104396091627) (lf 3383707)) (node (lf 96218878664843) (lf 663629) (lf 136905641320629) (lf 12482723875))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 133603213615283) (lf 8389369947) (lf 3440943)) (node (lf 14228553877) (lf 103916399583387) (lf 62129454243881) (lf 3342691)) (node (lf 1482925) (lf 1035937878814244998) (lf 16040943847) (lf 14630469648)) (node (lf 7315234859) (lf 63227757748243) (lf 13872528070710125199416) (lf 16107044899))) (node (node (node (lf 10403045515) (lf 133055537627226) (lf 10403045515) (lf 10403045515)) (lf 93091568025198314593337364) (lf 1827035) (lf 3473723)) (node (lf 31337759301641) (lf 12685107381) (lf 9150634525732254580904) (lf 3309933)) (node (lf 100617059360903) (lf 6107521035) (lf 132507057856689) (lf 1597464)) (node (lf 26941189349391) (lf 761941) (lf 139104597410012) (lf 126455514972206))) (node (node (node (lf 25839664226311) (lf 133056342933606) (lf 25839664226311) (lf 25839664226311)) (lf 101717107957911) (lf 860261) (lf 3342663)) (node (lf 120409073868947) (lf 12617973936) (lf 131407411962027) (lf 3277173)) (node (lf 12416524455) (lf 15906480331) (lf 134156727894226) (lf 548892)) (node (lf 1071952929991475342) (lf 712789) (lf 3195139) (lf 133053121708086)))) (node (node (node (node (lf 1335443) (lf 1597541) (lf 1335443) (lf 1335443)) (lf 63225610018867) (lf 121510733373595) (lf 3391773)) (node (lf 82814444134824463330082835) (lf 16711622825) (lf 131407143526599) (lf 3490139)) (node (lf 811043) (lf 1026937276964864194) (lf 139104127639725) (lf 3506559)) (node (lf 102816082649227) (lf 7583965201) (lf 139104933028021) (lf 1597603))) (node (node (node (lf 9740205152083657170950) (lf 15369683030) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 133603213598867) (lf 6241820701) (lf 3309873)) (node (lf 47832447000599) (lf 103366643826842) (lf 66528037642281) (lf 3457383)) (node (lf 1368103) (lf 663625) (lf 1974385) (lf 15704342544)) (node (lf 7315234829) (lf 120410953392339) (lf 16712106168) (lf 16643981347))) (node (node (node (lf 13624369291) (lf 15704342629) (lf 13624369291) (lf 13624369291)) (lf 12685090997) (lf 193522637176912) (lf 3326269)) (node (lf 32437539397651) (lf 139100906021037) (lf 59930565173291) (lf 3408241)) (node (lf 6715398561535624495238) (lf 120410282221707) (lf 1085498367919390896) (lf 1875992)) (node (lf 11142112670088899641358) (lf 16443482325) (lf 1056831) (lf 136351119769646))) (node (node (node (lf 3154239495) (lf 133056611369066) (lf 3154239495) (lf 3154239495)) (lf 101167352135830) (lf 1908965) (lf 3408207)) (node (lf 51129237069837) (lf 680003) (lf 1062978719843958954) (lf 3375481)) (node (lf 15637881001) (lf 15906611405) (lf 133605831098546) (lf 827420)) (node (lf 26941189333009) (lf 8120885273) (lf 3326211) (lf 13087752250)))) (node (node (node (node (lf 1543577607) (lf 15704342595) (lf 1543577607) (lf 1543577607)) (lf 63225610002451) (lf 999920078253867210) (lf 3309861)) (node (lf 14161207443) (lf 33539064487963) (lf 1071984270166999206) (lf 3375457)) (node (lf 1859747) (lf 5839052807) (lf 9298240007368016167116) (lf 286736)) (node (lf 6862972516324592599178) (lf 14027423944) (lf 9150688575524852891828) (lf 14631067738))) (node (node (node (lf 2885804043) (lf 133055269191766) (lf 2885804043) (lf 2885804043)) (lf 8929061900174174208146) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 14429642899) (lf 33539064504349) (lf 132506789404873) (lf 3309929)) (node (lf 56628540203047) (lf 14027399367) (lf 13577380161132188794928) (lf 16912449552)) (node (lf 12685025453) (lf 120410953375891) (lf 14020102025498824900700) (lf 100067235512366))) (node (node (node (lf 15944059559947) (lf 16241279077) (lf 15944059559947) (lf 15944059559947)) (lf 1499191) (lf 106994141352965631956762658) (lf 3178821)) (node (lf 50031738724379) (lf 4228341815) (lf 1630362445917470762) (lf 3539313)) (node (lf 3288670247) (lf 1053962173196812426) (lf 64329148555347) (lf 16241279000)) (node (lf 131403519221927) (lf 1540278906820018198) (lf 8658067577) (lf 13087719478))) (node (node (node (lf 95667109314694) (lf 136355548954736) (lf 95667109314694) (lf 95667109314694)) (lf 31339772813337) (lf 57731273482311) (lf 3539279)) (node (lf 10478164998020038606868) (lf 1728707) (lf 62129722712141) (lf 3473785)) (node (lf 58827026571307) (lf 5436432399) (lf 66528306159669) (lf 16107044892)) (node (lf 62125695639569) (lf 598041) (lf 3514795) (lf 15369453626))))) (node (node (node (node (node (lf 1138823) (lf 136351925076026) (lf 1138823) (lf 1138823)) (lf 132503030849705) (lf 1558296054712647754) (lf 3457297)) (node (lf 1204243) (lf 11511308765289616048152) (lf 1612345298024710182) (lf 3424599)) (node (lf 1826967) (lf 1745091) (lf 68727060930605) (lf 3416479)) (node (lf 58827831861259) (lf 183623811121166) (lf 112434676557187076642734132) (lf 11678277678))) (node (node (node (lf 10134610055) (lf 16241942642) (lf 10134610055) (lf 10134610055)) (lf 100617462112403) (lf 1810525) (lf 3309867)) (node (lf 15944596496403) (lf 11584834533905444192282) (lf 1908841) (lf 3539297)) (node (lf 1417385) (lf 118210990497927) (lf 16175194347) (lf 548880)) (node (lf 1417261) (lf 63228026200147) (lf 8121131113) (lf 15436374118))) (node (node (node (lf 9597722763) (lf 126458467762266) (lf 9597722763) (lf 9597722763)) (lf 4094107701) (lf 138553297944780) (lf 3277113)) (node (lf 118209782145159) (lf 68723570810909) (lf 136905372803241) (lf 3506539)) (node (lf 127005338443943) (lf 6107537483) (lf 132507192074417) (lf 12214255640)) (node (lf 8707709976289488486540) (lf 8929206032956583854226) (lf 139104664527037) (lf 119858445107246))) (node (node (node (lf 1171471) (lf 16913309820) (lf 1171471) (lf 1171471)) (lf 11437260579666835849238) (lf 8929278099347788546210) (lf 3342661)) (node (lf 12550627467) (lf 1548473) (lf 131407546245291) (lf 3506547)) (node (lf 7046897705) (lf 7315628109) (lf 1666395090623021106) (lf 11677319196)) (node (lf 1071953480082866342) (lf 118211594469526) (lf 1056881) (lf 126456051843126)))) (node (node (node (node (lf 1204363) (lf 14630469699) (lf 1204363) (lf 1204363)) (lf 1080961229026328744) (lf 122610379350219) (lf 3277079)) (node (lf 3422773267) (lf 16711622839) (lf 131407277777095) (lf 3391835)) (node (lf 319523) (lf 1745101) (lf 132507057873101) (lf 3408255)) (node (lf 129204361732267) (lf 663625) (lf 139104664576213) (lf 12483584058))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (lf 102816619585683) (lf 6241869853) (lf 3457327)) (node (lf 1237015) (lf 102816351084699) (lf 66527500755017) (lf 3359079)) (node (lf 1876141) (lf 1646665) (lf 16040943791) (lf 827408)) (node (lf 4094042157) (lf 63228026183699) (lf 136905641238713) (lf 16107462768))) (node (node (node (lf 11476787339) (lf 136354072559706) (lf 11476787339) (lf 11476787339)) (lf 12416622771) (lf 1827031) (lf 3506491)) (node (lf 1677910025) (lf 12685107373) (lf 9150666052578913616040) (lf 3342701)) (node (lf 127005875364007) (lf 7181262859) (lf 132507057660081) (lf 14362001432)) (node (lf 34637770711055) (lf 7852499029) (lf 139104597409980) (lf 128654538260526))) (node (node (node (lf 1140973575) (lf 136354877866086) (lf 1140973575) (lf 1140973575)) (lf 100617327796375) (lf 893029) (lf 3162443)) (node (lf 120409073868939) (lf 1597507) (lf 1071986469458690250) (lf 3309941)) (node (lf 15637749927) (lf 14832771277) (lf 134156727894194) (lf 1597468)) (node (lf 1450033) (lf 712777) (lf 3227907) (lf 136351656640566)))) (node (node (node (node (lf 1597587) (lf 1876163) (lf 1597587) (lf 1597587)) (lf 63225878454323) (lf 122610245066955) (lf 3490077)) (node (lf 10403094675) (lf 1116994424628740264) (lf 131407143526567) (lf 3539291)) (node (lf 1368227) (lf 1630279) (lf 139104396091597) (lf 3539327)) (node (lf 129205167055019) (lf 7583965261) (lf 136905641074869) (lf 14362001443))) (node (node (node (lf 13423149193) (lf 126458199326806) (lf 13423149193) (lf 13423149193)) (lf 6863008549520194945170) (lf 8389369933) (lf 3162419)) (node (lf 47832446984199) (lf 103366643761306) (lf 108807751456828358694338600) (lf 3506535)) (node (lf 30239724216359) (lf 7047094345) (lf 62129722695729) (lf 16107044880)) (node (lf 11879686315) (lf 133605092925651) (lf 16712007864) (lf 16644333688))) (node (node (node (lf 13624500363) (lf 15705350250) (lf 13624500363) (lf 13624500363)) (lf 16443187381) (lf 1859683) (lf 3309887)) (node (lf 50029725442067) (lf 16980091061) (lf 59930564976683) (lf 3457393)) (node (lf 8486285992611741450374) (lf 129207314768011) (lf 1085498367650955440) (lf 15435874328)) (node (lf 11142112669538808283150) (lf 14832803989) (lf 25636634686) (lf 138550143057966))) (node (node (node (lf 9961448974183116652550) (lf 136355146301546) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 101167352037526) (lf 1941733) (lf 3440975)) (node (lf 51131384569883) (lf 811075) (lf 1071985919098699946) (lf 3408249)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 2007157) (lf 1875996)) (node (lf 62125695688745) (lf 991317) (lf 3350935) (lf 117660227125306)))) (node (node (node (node (lf 1543626759) (lf 15705071722) (lf 1543626759) (lf 1543626759)) (lf 63225878437907) (lf 999920078253867162) (lf 3326245)) (node (lf 12013756563) (lf 32439015923739) (lf 8781695141208057757862) (lf 3408225)) (node (lf 10773348927599370633250) (lf 6912794631) (lf 9298240007368016167084) (lf 1335312)) (node (lf 8633913991695816810658) (lf 16107839692) (lf 9298262528114529304756) (lf 1876003))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 1482805) (lf 139103053766869) (lf 3424567)) (node (lf 118209782145171) (lf 68723570860085) (lf 132506789404841) (lf 3342697)) (node (lf 56628540137479) (lf 15638012103) (lf 13577380161131920359472) (lf 229400)) (node (lf 15906250925) (lf 133605092909203) (lf 14020102025498824900668) (lf 102266258800686))) (node (node (node (lf 24740957921293) (lf 16242221170) (lf 24740957921293) (lf 24740957921293)) (lf 31339772796967) (lf 106994141370980030466244642) (lf 3195205)) (node (lf 50031738707979) (lf 4228341807) (lf 1630362445917274154) (lf 3359091)) (node (lf 3825541159) (lf 1679437) (lf 64329148424243) (lf 16643981336)) (node (lf 131403384971431) (lf 122609976631447) (lf 8658067569) (lf 117659958689846))) (node (node (node (lf 10035244958226898321416) (lf 138554572243056) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 66524279136309) (lf 56631493189671) (lf 3162451)) (node (lf 1269911) (lf 1859779) (lf 62129722712109) (lf 3187075)) (node (lf 58827831877675) (lf 5436399631) (lf 68727329415253) (lf 16241279004)) (node (lf 11215841098488869093392) (lf 991257) (lf 3547567) (lf 126456320278586))))) (node (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 16174686383) (lf 1558296054712647706) (lf 3490065)) (node (lf 1812127763) (lf 12416639157) (lf 131407277777123) (lf 3490135)) (node (lf 1826959) (lf 1679561) (lf 110016824868412175078228012) (lf 3506557)) (node (lf 90067113590792198824411146) (lf 183623408467982) (lf 139104933028083) (lf 12214255651))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 133602945179827) (lf 6241869909) (lf 3359023)) (node (lf 29139004497941) (lf 103916399648939) (lf 66528037642343) (lf 3162467)) (node (lf 1482921) (lf 127008023044231) (lf 16175194343) (lf 1597456)) (node (lf 3288703019) (lf 63228026216531) (lf 70926621024313) (lf 15704342563))) (node (node (node (lf 11476770955) (lf 128657491050586) (lf 11476770955) (lf 11476770955)) (lf 7852204085) (lf 138553297895628) (lf 3391803)) (node (lf 963870385950048390) (lf 11658617006051033448476) (lf 136904835670185) (lf 3539307)) (node (lf 100616656707719) (lf 7181279307) (lf 132507191877809) (lf 12482723864)) (node (lf 1433647) (lf 6241820755) (lf 139104664395965) (lf 11677769774))) (node (node (node (lf 25839664226315) (lf 128658296356966) (lf 25839664226315) (lf 25839664226315)) (lf 11437260579116744491030) (lf 1876069) (lf 3162439)) (node (lf 14698111115) (lf 1548465) (lf 130307900334251) (lf 3539315)) (node (lf 7046766601) (lf 14027432139) (lf 134706483716307) (lf 12214255644)) (node (lf 1071953480082866318) (lf 122060220711062) (lf 3162371) (lf 128655075131446)))) (node (node (node (node (lf 1335435) (lf 14631329882) (lf 1335435) (lf 1335435)) (lf 1466419) (lf 121510733439179) (lf 3293463)) (node (lf 5570256915) (lf 136901614297257) (lf 131407277777063) (lf 3440987)) (node (lf 352291) (lf 1876173) (lf 132507057873069) (lf 3441023)) (node (lf 102815948431499) (lf 925777) (lf 139104664576181) (lf 1597475))) (node (node (node (lf 13356032135) (lf 119861129461846) (lf 13356032135) (lf 13356032135)) (lf 133603213631667) (lf 68725718605853) (lf 3506479)) (node (lf 30238247673875) (lf 846779546229620890) (lf 66527500754985) (lf 3408231)) (node (lf 1876149) (lf 598087) (lf 16040911023) (lf 1875984)) (node (lf 7315267629) (lf 102157552558725185994768402) (lf 16712106216) (lf 16241279011))) (node (node (node (lf 13624270987) (lf 138553095848026) (lf 13624270987) (lf 13624270987)) (lf 12685058227) (lf 761937) (lf 3522875)) (node (lf 3825410071) (lf 16980091067) (lf 1925227) (lf 3285391)) (node (lf 127005338427527) (lf 99740291233316286277107722) (lf 1085498367919587536) (lf 14630469656)) (node (lf 11142112670088899674150) (lf 14832804051) (lf 139104597278908) (lf 131953073193006))) (node (node (node (lf 3154255887) (lf 138553901154406) (lf 3154255887) (lf 3154255887)) (lf 828762948696850582) (lf 958565) (lf 3244363)) (node (lf 981886983751221386) (lf 581699) (lf 1071986469458690218) (lf 3342709)) (node (lf 12416589993) (lf 15906513101) (lf 134156727763122) (lf 14362001436)) (node (lf 26941189365777) (lf 991319) (lf 3260675) (lf 138550679928886)))) (node (node (node (node (lf 873787397950750854) (lf 15435874371) (lf 873787397950750854) (lf 873787397950750854)) (lf 32439284424723) (lf 122610245066907) (lf 3178789)) (node (lf 10403111059) (lf 1531963) (lf 131407143297191) (lf 3244381)) (node (lf 1400995) (lf 6912811079) (lf 139104396091565) (lf 196624)) (node (lf 129204361715851) (lf 7583965257) (lf 139104664330421) (lf 14362632278))) (node (node (node (lf 1138699) (lf 128657222615126) (lf 1138699) (lf 1138699)) (lf 8929061901273753084066) (lf 6241755165) (lf 3326259)) (node (lf 10256777027746147745798) (lf 102816283967642) (lf 108807751488355205353373736) (lf 3539303)) (node (lf 56628540153895) (lf 860233) (lf 13577380161132188991568) (lf 16241278992)) (node (lf 12684992683) (lf 133605361361107) (lf 136905574121656) (lf 16912449571))) (node (node (node (lf 7453250302387237781643) (lf 16107044965) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16443220149) (lf 63229100089443) (lf 3350935)) (node (lf 32437539397643) (lf 16980091053) (lf 58830516477995) (lf 3482023)) (node (lf 8486322021408760414342) (lf 981896882577490058) (lf 1085497268139327664) (lf 15704342552)) (node (lf 97318524510375) (lf 1761367) (lf 1958111) (lf 102266795671606))) (node (node (node (lf 11745222795) (lf 138554169589866) (lf 11745222795) (lf 11745222795)) (lf 100617260679318) (lf 2007269) (lf 3457359)) (node (lf 51131384569869) (lf 1630403) (lf 1941613) (lf 3424633)) (node (lf 1400875) (lf 8707854109071898132620) (lf 68727597867123) (lf 15435874332)) (node (lf 62125695688721) (lf 696345) (lf 3449251) (lf 119859250413626)))) (node (node (node (node (lf 4764852231) (lf 16107044931) (lf 4764852231) (lf 4764852231)) (lf 92487031301390908245950482) (lf 999920078253801626) (lf 3162407)) (node (lf 14161240211) (lf 11584834534455804051498) (lf 1044962122311188646) (lf 3473761)) (node (lf 1384611) (lf 56630687883271) (lf 8855504637150434525356) (lf 11677319184)) (node (lf 8633859947400709554314) (lf 16107839688) (lf 9298276040562678857908) (lf 1335397))) (node (node (node (lf 2885902347) (lf 138552827412566) (lf 2885902347) (lf 2885902347)) (lf 3825639475) (lf 139103053766861) (lf 3473719)) (node (lf 12282159239) (lf 33539064438813) (lf 136904835915977) (lf 3359083)) (node (lf 88858040197222780681601030) (lf 13490512009) (lf 132507192107241) (lf 286744)) (node (lf 12684992653) (lf 133605361344659) (lf 14020102025498824769596) (lf 11677491246))) (node (node (node (lf 11543879818) (lf 16643981413) (lf 11543879818) (lf 11543879818)) (lf 11437260579666835947558) (lf 133606435250403) (lf 3227973)) (node (lf 10404224881745549475850) (lf 4228309039) (lf 1630361895557480490) (lf 3391859)) (node (lf 7046766631) (lf 6241755211) (lf 1666395641519816786) (lf 16912449560)) (node (lf 131403384971407) (lf 122060220809414) (lf 1056893) (lf 119858981978166))) (node (node (node (lf 10035389090457605750796) (lf 136355683172466) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 31339772715033) (lf 1612345848116297798) (lf 3277139)) (node (lf 1269903) (lf 11953940565911115726914) (lf 68726792478797) (lf 3219847)) (node (lf 32438747488267) (lf 5033746447) (lf 68727329415221) (lf 16643981340)) (node (lf 11879702701) (lf 12691900401952093700120) (lf 3383707) (lf 128655343566906))))) (node (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 16174686381) (lf 1558296054712582170) (lf 3522833)) (node (lf 3422740499) (lf 136901614297269) (lf 128108608643271) (lf 3211609)) (node (lf 14966513807) (lf 1745097) (lf 110016824881924623227781164) (lf 3359103)) (node (lf 102816082665643) (lf 1712209) (lf 136905641320661) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (lf 102816485367955) (lf 6241869901) (lf 3408175)) (node (lf 14228299922) (lf 103916399648923) (lf 62129454243913) (lf 3309923)) (node (lf 1876137) (lf 963880284776317062) (lf 16175194287) (lf 14362001424)) (node (lf 4094009387) (lf 50033618214931) (lf 8121032761) (lf 15704809578))) (node (node (node (lf 13624254603) (lf 131956025983066) (lf 13624254603) (lf 13624254603)) (lf 7852236853) (lf 14967070935) (lf 3440955)) (node (lf 31337759301653) (lf 11658900734476825231388) (lf 8855486620552901755048) (lf 3244397)) (node (lf 127005875314855) (lf 7181393995) (lf 132507057856721) (lf 548888)) (node (lf 26941189349415) (lf 7852433491) (lf 139104127525053) (lf 15369355310))) (node (node (node (lf 1140973579) (lf 131956831289446) (lf 1140973579) (lf 1140973579)) (lf 101717107957927) (lf 827491) (lf 3211591)) (node (lf 14698373275) (lf 1515697) (lf 131407411962059) (lf 3178869)) (node (lf 11879653543) (lf 14832738507) (lf 134706483585203) (lf 12482723868)) (node (lf 1071953480082833550) (lf 999917328870719638) (lf 3187075) (lf 131953610063926)))) (node (node (node (node (lf 1597579) (lf 1876035) (lf 1597579) (lf 1597579)) (lf 32439284441139) (lf 121510733439131) (lf 3244315)) (node (lf 5570453523) (lf 16711622837) (lf 128108608413863) (lf 3473755)) (node (lf 417827) (lf 1876181) (lf 139104127639757) (lf 3473791)) (node (lf 129205167038635) (lf 663569) (lf 139104933028053) (lf 1335363))) (node (node (node (lf 7305658333200028598407) (lf 14362124374) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 133602945163411) (lf 8389369941) (lf 3522863)) (node (lf 30238247673863) (lf 103366643826858) (lf 66528037642313) (lf 3424615)) (node (lf 1026919682631073954) (lf 7047028807) (lf 1080995317913796782) (lf 15435874320)) (node (lf 7315365933) (lf 102158438002440724053245970) (lf 136905574121656) (lf 16241680498))) (node (node (node (lf 11476885643) (lf 15436914790) (lf 11476885643) (lf 11476885643)) (lf 16443154611) (lf 8657805393) (lf 3277117)) (node (lf 1269787) (lf 139100906021045) (lf 59930565173323) (lf 3375473)) (node (lf 127005875298439) (lf 129207314784459) (lf 1085498367919587504) (lf 827416)) (node (lf 11142112670088899674126) (lf 16443416787) (lf 139104060407996) (lf 133052584837166))) (node (node (node (lf 3154239499) (lf 131957099724906) (lf 3154239499) (lf 3154239499)) (lf 101167352135846) (lf 1876195) (lf 3359055)) (node (lf 33537051025421) (lf 614467) (lf 1071986469458493610) (lf 3252619)) (node (lf 15637815465) (lf 14027432077) (lf 1099011914909499570) (lf 14630469660)) (node (lf 62125695688749) (lf 712729) (lf 3293443) (lf 12482797626)))) (node (node (node (node (lf 1105927) (lf 15436636262) (lf 1105927) (lf 1105927)) (lf 63225878470707) (lf 120410684874907) (lf 3260709)) (node (lf 12013723795) (lf 33539064487979) (lf 1071984270166999238) (lf 3318163)) (node (lf 1466531) (lf 6912925767) (lf 132507057627309) (lf 229392)) (node (lf 129205167022219) (lf 7583965201) (lf 9298276040563618513076) (lf 14630469667))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 8929043885775664726162) (lf 8389369885) (lf 3391797)) (node (lf 12282159251) (lf 1548349) (lf 136905372803303) (lf 3211625)) (node (lf 30239724199943) (lf 7047028745) (lf 13577380161132188991536) (lf 16643981328)) (node (lf 15906218155) (lf 133605361377491) (lf 2072701) (lf 16912769148))) (node (node (node (lf 1155085) (lf 16108003440) (lf 1155085) (lf 1155085)) (lf 9002857885867424759956) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 50029725442059) (lf 1135011022429913260) (lf 1630362445917470794) (lf 3506545)) (node (lf 1384489) (lf 1053954476615417994) (lf 1990771) (lf 16107044888)) (node (lf 131403519221931) (lf 5839151175) (lf 1949918) (lf 12214362166))) (node (node (node (lf 11745222791) (lf 133057014022256) (lf 11745222791) (lf 11745222791)) (lf 1515577) (lf 1892455) (lf 3490127)) (node (lf 10478164980977407000588) (lf 1663171) (lf 68727060930667) (lf 3449251)) (node (lf 32438747504683) (lf 5436432455) (lf 66528306159701) (lf 15704342556)) (node (lf 62125695672337) (lf 991305) (lf 3482023) (lf 12483076154)))) (node (node (node (node (lf 2617434119) (lf 16107724912) (lf 2617434119) (lf 2617434119)) (lf 92487031319405306755432466) (lf 990912328639266970) (lf 3309863)) (node (lf 14161436819) (lf 11584834534455804051482) (lf 1071984270166769830) (lf 3490145)) (node (lf 1417379) (lf 98531217821732469624815622) (lf 9298226494919463764140) (lf 12214255632)) (node (lf 8633913990596238000266) (lf 1728595) (lf 2039929) (lf 1876131))) (node (node (node (lf 5033385995) (lf 14630559834) (lf 5033385995) (lf 5033385995)) (lf 4094074931) (lf 121510666338508) (lf 3506487)) (node (lf 14429642887) (lf 68723570860077) (lf 136904835915945) (lf 3391851)) (node (lf 100617059377319) (lf 15638077641) (lf 132507192107217) (lf 1335320)) (node (lf 15906349229) (lf 8043744303020015894674) (lf 14020102025498287898684) (lf 13087653934))) (node (node (node (lf 13691363466) (lf 16644874360) (lf 13691363466) (lf 13691363466)) (lf 11437260579666835947542) (lf 8634112179769926238370) (lf 3260741)) (node (lf 12550627475) (lf 1432179320012849198) (lf 131407546245347) (lf 3424627)) (node (lf 3825606697) (lf 7315497035) (lf 1666395641519816754) (lf 286748)) (node (lf 131403384938639) (lf 999917328870719638) (lf 8658034801) (lf 12214640694))) (node (node (node (lf 10035389090457605750792) (lf 138554706460786) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 66524279136297) (lf 1612345848116297766) (lf 3293523)) (node (lf 1826971) (lf 1646787) (lf 68726792478765) (lf 3375485)) (node (lf 58827831894059) (lf 183623811153990) (lf 68727597867061) (lf 16912449564)) (node (lf 132503030849709) (lf 1794139) (lf 3326217) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1412441c3b707b9 0xe341bf488588d6 0xbb4179847c910f 0x222e18983dc9113) (w 0x18a2355c7090d55 0x223e357888d8dee 0x1294448c3fb0ea5 0x21e41fd87569127)) (q (w 0x2246448886a912b 0x189237ac6f70de9 0x1c1c2e946258e12 0x1c2438348978bfa) (w 0x1cba44cc5d30d32 0x1ac244dc867072e 0x227624186b18bee 0x227e38387090d9d))) (q (q (w 0x1b1a450c5d30a76 0xbf4282865d0dde 0x181635086048a0b 0x732363c19303d1) (w 0x189436748a38272 0x211c2158778914b 0x1c4638885d2914f 0x22a62e985fb0e25)) (q (w 0x22ae17b82fb09d5 0x1d2a456c17f039d 0x22c61f688af87f6 0x22ce08b82310029) (w 0x87430a86fb0c65 0x304084421d8236 0x22d6129859c8c67 0x17642bf82bb0b75)))) (q (q (q (w 0x7cc25885368577 0x15fe19c83e483e7 0x22de0f2804d09dd 0x12562eb849507c9) (w 0x172a45cc24b0465 0x153245dc1b5036e 0x16142b648bd8a12 0x1c04381869a917f)) (q (w 0x20243ca80149183 0x17f62fe86fe9187 0x19d2462c6a10d3d 0x1a8433b48c78daa) (w 0x18ea464c62d0cef 0x1c2434448cb8bea 0x1912466c6990d13 0x1e6400a48cf8e06))) (q (q (w 0x1a2437f4799901a 0x1edc415801491a3 0x1fc43c5801491a7 0xbf42f986628f17) (w 0x1c342e948d58c36 0x22a645486408e1b 0x5246bc5f70c55 0x39400a479f8f3e)) (q (w 0xbe420c48d981c2 0x11d42e448db85ee 0x1bdc34148dd88e6 0x14ec2fd86d88d07) (w 0x1f643c380148db3 0x18ac36a870e8f0f 0x237e0e8862b8ba6 0xc42470c5fb0c5d))))) (q (q (q (q (w 0x1c0c38048e3887a 0x239e0b5812e91cb 0x17e62fc869f08a1 0x1f041648201025d) (w 0x6e43f988310f2a 0x1f4c0fe812e91d3 0x1f4a475c8630f6e 0x4ba475c8eb0402)) (q (w 0xbf23cac8310f2a 0x11d42e548ed8cb2 0x1edc09748ef88e6 0x17cc30d47b790c6) (w 0x16142d845f38236 0x23c624a82748c37 0xb2c17481b3055d 0x11d42c488e691e7))) (q (q (w 0x239e08985b10b66 0x23d623784750ad5 0x42247bc2cd0561 0x45c13a48f981ce) (w 0x37c3cc48fb8226 0x78a47ec0e701c6 0x1d408448ff8326 0xf9a481c0e31203)) (q (w 0xba2482c2f505f2 0x233c31c4907840a 0x242e132829f1213 0x13b2486c5850ad5) (w 0x1c24337490f88ba 0xe0c488c6990cdf 0x1a2e381868a9227 0x12dc43d46818d02)))) (q (q (q (w 0x1abc240491590da 0x1f4c102887a922f 0x246e2c285ac9233 0x20ca2fac5f5122d) (w 0x1faa48bc837096e 0x223431d491d8bc2 0x22360a581e88c77 0x247e43483a51085)) (q (w 0x248617a82fb0941 0x248e3c187bf0029 0x23ee48288fb0029 0x15a2492c5e110d5) (w 0x792493c46f08ea 0x44c0a949298322 0x153c19f84c882a7 0x8040f3492b8aa2))) (q (q (w 0x178443c492d827e 0x884157492f8bc6 0x11d42d749318592 0x8ac138493388e2) (w 0x17de2fb86d2926b 0x24de3e083ed0fa1 0x24e60da81bf09dd 0xa4a35ec7090d79)) (q (w 0x1b7a49dc1230252 0x157c32386df8dee 0x24fe38486da927b 0x147a4a0c4f50a9d) (w 0x5c42a9854f06da 0x4e44214943824e 0x24fc36749458fba 0x1b743818638928f)))))) (q (q (q (q (q (w 0x17f62fe86da9293 0xac236dc4730a3d 0x1bca4a5c24b04a2 0x18ec12e46f391ca) (w 0x1bec2f2494d83a6 0x46c0008615129f 0x5e60bc818112a3 0x1b720c0c4a30b51)) (q (w 0x24fc37849538e06 0x1c0c356493f8abe 0x158c24189558dba 0x256615b85ba92af) (w 0x17962f385e50001 0x15822f3c8e50da1 0x242413246d18aea 0x189a4adc217053a))) (q (q (w 0x257e322895d8e06 0xba24b0c3cd0889 0x2596104896385ae 0x1f424b3c123024a) (w 0x106a4b4c80302fe 0x17ec326496b81ce 0x46423784608bf7 0x193621b85b888c3)) (q (w 0x25b6027805109e5 0x13b24b7c9490ac1 0x15cc2e449718a12 0x15cc15b85cc92e7) (w 0x25de1cb853a92eb 0x17224bcc90904b9 0x10ec471497b8a12 0x238e12785cc8877)))) (q (q (q (w 0x25ca36ec95d0db9 0x106a4b9c55d09ea 0x1b54360497d81d2 0x17224bfc6490d83) (w 0x7924c0c5cf04aa 0x7924c1c1b50372 0x85c14f498582ce 0x262638186be930f)) (q (w 0xa043a5498b8c72 0x263e14482e8931b 0x15324c8c5fb0539 0x4c424d49938972) (w 0x1afe4ae86be8937 0x10824aec3d10b9d 0x19ea4cac2f705f2 0x265e32c867b8df6))) (q (q (w 0x1732335c6fb0cd5 0x7ac29c4999859a 0x267627b85be9337 0x10824cfc0290211) (w 0x13dc29c49a1876e 0x1abe37b86ae9347 0x42237bc3670835 0x5bc26449a581c2)) (q (w 0x7324d3c54d0aa2 0x94c2cd49a98c76 0x7824d5c5ad0b66 0x1c0c33849ad836a) (w 0x25cc26b49af8c8a 0x128c2b985ac92e7 0x26ce25185b29363 0x16b42d88171098d))))) (q (q (q (q (w 0x26de0b785b2936b 0x10824dcc19503d1 0x1b6431749bb86a6 0x9c40b481528c5f) (w 0x1cfc00a46d984ea 0x253c32c473f8e92 0x117a32cc2fd0002 0x25423a4c52d0a56)) (q (w 0x16724a7c20f042a 0x524dec5c504aa 0x11d44d5411d823a 0x8b413a49bf8b5a) (w 0x270e25185ae9383 0xaca4e2c22d0569 0x235408d49c78596 0x27262c285c891ab))) (q (q (w 0x272e41680d90ed9 0x117a4d4c9a904c9 0xc2c221445f88de 0x1a8436b44418882) (w 0x27361db83e08887 0x273e21e834f0839 0x16c24e8c3d10ad1 0x243a4e9c5ad02e2)) (q (w 0x6c446a490f8a52 0x1bde37b84208363 0x9c24eac22d0ae1 0x1a2c38549d78446) (w 0x276e2e9840313b3 0x19624eec5dd0852 0x127a1a4c3430692 0xd5a4efc33f0672)))) (q (q (q (w 0x278620d841900a2 0x278e12785670b31 0xac228fc3710a3d 0x8242a749e581ce) (w 0x27a627b84d693cf 0x19624f5c4b70aa5 0xaba1d0c3a70742 0xd521d3c24f04aa)) (q (w 0x27b617b83110762 0x7a24f7c429080d 0x1a843714985930a 0x13aa4f8c6910aba) (w 0x110c34f49f38a1e 0x129c1ca85348887 0x1a7e1c68450872b 0xdfa4fac8a904bd))) (q (q (w 0x1c3c2e949f79222 0x19d633a86d50e1f 0x14d24fcc38f0e39 0x65c4e249fb871a) (w 0x27fe0b3815293fb 0x1d8a500c70b0ba5 0x1c0c3854a038856 0x16e4385c5d30e02)) (q (w 0x198e33182fc940b 0x1c4a342c6a10d09 0x281e2e982a30bf6 0x2362504c32907b9) (w 0x19023c1c7830f7e 0xa044fa46418cae 0xac1f048d98162 0xfbc3a0402b87ba))))))) (q (q (q (q (q (q (w 0x2836160829e9417 0xba2507c3990aa5 0x17743e94a118412 0x28260158a089427) (w 0x1c04381869b0d3d 0x285614685b28e03 0x9bc138802902a5 0x28664668450942f)) (q (w 0x1a742284a1b880a 0x14d4369c6d30daa 0x1eea50ec5e3071a 0x227c2e94a1f81ce) (w 0x288629185d6913f 0x9ba511c4a508f9 0x2641384a258512 0x12640b485b2944f))) (q (q (w 0x8942b54a29897e 0x14a42eb4a2b8b12 0x197632e82fc945b 0x16e2517c4370ec5) (w 0xc9a2f3c5350bce 0x28c624b8499005a 0x191632287031401 0x12dc2d64a338542)) (q (w 0x28de1458272946b 0x114250fc2d9143d 0x174c38387090d32 0x131a384c38d0e0f) (w 0x28ee2d98a3982d6 0x28f64da85730b79 0x1672330c66105f9 0x28fe2b48571049e)))) (q (q (q (w 0x12d20d6c1ad0a09 0x57623e848302ba 0x14161c0891108a1 0x148c488c4490bad) (w 0x265e4cb82fc9483 0x1082348c6a10d21 0x148c4d34a4381d6 0x291616c87ba934f)) (q (w 0x13b4275805306a9 0x1916322829e948f 0xba2524c4230e0d 0x27642024a4b856e) (w 0x5c417449d98ba6 0x293e18b837e949b 0x1532528c317110d 0x4c423f4a53896e))) (q (q (w 0x295e05f83e494ab 0x287c52cc28b0f71 0x296e03c8108943f 0x16c252ec3130705) (w 0xbec2304a5f8516 0x117e08c845e88c3 0x54211cc1170471 0xbe41df41518226)) (q (w 0x166623a8598877f 0x118a2cdc4750b35 0xbd419344638232 0x8de08b8236864f) (w 0x6621e1c2f90785 0x4540cd4199822a 0x67e08a819e8337 0xd520cec1150339))))) (q (q (q (q (w 0xbe41e0435585ee 0x55608981548783 0x165a194c2f50651 0x45c11a459788ea) (w 0x8ce08b8232846b 0x167245ac4751169 0x4540d0459d88ea 0x1476239851c8343)) (q (w 0xd621abc2f706ad 0x11c4263435985ee 0x132e23884ca898f 0x1462290c4730a41) (w 0x11cc28d451988e6 0x132623884c88a37 0x268245cc1171171 0x4643a449a1888e))) (q (q (w 0x278e23a89e28e93 0x16024dec3d11379 0xbb418f458188da 0xd36177834c863f) (w 0x12d2259c4690965 0x11b42c144b588d2 0x87e087821e8b07 0x141a09ec10b0279)) (q (w 0xbc41d6450788d6 0xebe17883ae875b 0x11620c2c10d0309 0x44422b44598222) (w 0x116e088845a88af 0x7ca4dcc0751371 0x263441d41f38bbe 0x876087821c94c3)))) (q (q (q (w 0x5e2485c2d91215 0xbbc1a44179821a 0xe8617883a08693 0x22f7c5ef0001) (w 0x17a400045f18be2 0x17ae2f580008bd3 0x242000c5ed0001 0x185408d40918c12)) (q (w 0x182630b811a8bdb 0x92208dc6190235 0x194c16f42498c6e 0x185632d82fc85bf) (w 0x174a17ec65f05f9 0x1c0c30845d38e26 0x92638182488c23 0x184a301c6d50c05))) (q (q (w 0x195c30346138d42 0x24632b80908c0f 0x199230bc6fb0d49 0x1bec30e46198df6) (w 0x188637d86208c3b 0x18522f4c6fd0bd1 0x1bbc2f546158dfa 0x18de377865c8bd7)) (q (w 0x1822000c6cd0001 0x1b3417e46098d9a 0x183634b860c85fb 0x17ba329c6970cfd) (w 0x1a5c33045ef8d2e 0x17fe32a85fe8caf 0x194231ac6550c69 0x19542f846518caa)))))) (q (q (q (q (q (w 0x44e08980148be3 0x52090c1210029 0x45400a41198232 0x45e08b8014822b) (w 0x5208fc11f0029 0x1e7400a46558f1e 0x19763d180148cb7 0x5232fc7af0029)) (q (w 0x1d8400a46618f56 0x19fe3d980148ccb 0x5234bc7a70029 0x1c09740158e36) (w 0x36006812e800f 0x4ba008c011025d 0xbcc22c412f8f22 0x115e179845688b3))) (q (q (w 0x116222dc2f308b5 0x119c22b445988ce 0x116e233845a88af 0x117a350c8130f3d) (w 0x11bc231445f85f6 0x1a96237874888c7 0x26f2366c3cf13c5 0xbec08c46d588ea)) (q (w 0x195617586548233 0x4ba32dc8110cb5 0x14ac4dc412f9026 0x197640b865c8ddf) (w 0x198232fc8230cbd 0x1dac3324661903e 0x19fe413867e8ccb 0x5234bc81b0d2d)))) (q (q (q (w 0xd1c52740158e4a 0x1bf634586708df7 0x2832381c2d914b1 0x9a445c471381b2) (w 0x1c9601383288e37 0x45a3a4c09f0ad5 0xefa3b0c00d000e 0x28023a4c5690e92)) (q (w 0xd1c4ed478f8d16 0x1e761b885508f23 0x12ae25584ad11a9 0x27fa256c5ab05d1) (w 0x1e7e138826f017a 0x1b623d1c04f0339 0x6723d3c0050132 0x1eae15a82b1036a))) (q (q (w 0x14e23d7c00b013a 0x190412f47b3913e 0x208e1e689d09027 0x26e62b583cf0ae1) (w 0x1b6a4dec5250bad 0x27462a685530376 0x27a44edc6c10e1d 0x14724f1c7cb0f9a)) (q (w 0x28d24ffc5cd037e 0x227c29a4a0d8b0e 0x11642f886a894b3 0x299633a838094c7) (w 0x248a533c04b0339 0x29a60068011000e 0x3b2535c0c107c9 0x2dc1384a6d800a))))) (q (q (q (q (w 0xb342e74a6f845e 0x1ece27b87b294e3 0x29ce067839f0835 0x29d6035831b0705) (w 0x100a53bc3ab0691 0xc4c1bf4a798dfa 0x29f647286ac94f7 0x1b5a53fc70b0b79)) (q (w 0xa445344a818d22 0xe12541c7c7051e 0x1c0c3dd4a85918e 0x266e27a899a8e07) (w 0x2a1e05e80b71245 0xba2544c1b70a41 0x940894a8b84ee 0x2a3e2b9855c951b))) (q (q (w 0x1aea35cc6570d71 0xc4c5354a918be2 0x2a4e32b86c894d7 0xd0454ac0e70839) (w 0xac04a8922952f 0x140446a4a9987c2 0x27fc2e44a9b8a06 0x28c254ec58f13ff)) (q (w 0xe7c1f04a9f896e 0x2a8e286854e9543 0x11f2552c5730b61 0x27c3d34aa7862e) (w 0x2aa612a85ce8f4f 0x100a555c2550b31 0xc4c1f349f193e2 0x172455585ce955b)))) (q (q (q (w 0xe7c22583dc9557 0x2ac61b384ea955f 0xb4c534c7c714d1 0xebe4cb83ae9567) (w 0x221c18fc01d063d 0x175a4cbc38d0702 0x2ade2928ab58896 0x19a255cc5231569)) (q (w 0xeac01b801d0be2 0x101c4438381132e 0x16a2334c38d0806 0x2aee258853b02be) (w 0xf7255ec4f70b71 0x100c55fc313073e 0xf0a561c8871583 0x2b161f283dd0132))) (q (q (w 0xc8429284b9092d 0x2b261fd8740958f 0xc8424b4acb8fa2 0x154419f854e959b) (w 0xe0418f837e959f 0x2b461bb847c863f 0x15a2569c45d09d5 0x15aa56ac58b0766)) (q (w 0xd741bf4ad78b1a 0xe642a64ad986c2 0xec00d85f095b7 0x26f256ec38306fe) (w 0x1a5421c4adf8892 0xe7c2b444398c6e 0x1a56224841c8c6f 0x157c2ae808f0759)))))))) (q (q (q (q (q (q (q (w 0x142c1a784ea811f 0x2b8e22385d695c3 0xe0c1bf803b0699 0x22f629188bc869b) (w 0x14d429d83630359 0xd7426b4ae5894a 0x15d455e4ae786c6 0x2bae1a9841c95d3)) (q (w 0x2bb6250833b0931 0x291a577c2cd0565 0x2b4e22e8ad306ce 0x8da578c32507c9) (w 0x2bd61598af3849a 0x2741e04af7856a 0x14cc2d44af9883a 0x1ebe04f87ae95f7))) (q (q (w 0x2bf615881b30f45 0x13cc275818f0a41 0xb2c0c782b295ff 0xc1c19c8ac49603) (w 0xc1c1908ac49607 0x2c1e1cf8560960b 0x9ba584c3570839 0x11245164b0b845a)) (q (w 0x13cc1b88a88961b 0x15cc2d74a8989d6 0x2c4605f8af0961f 0x27b4491832314ad) (w 0x28bc22849ed86a6 0x1f341c68711118a 0x1f32520c7d31482 0x279a52bca210e12)))) (q (q (q (w 0x6d41888a690982 0x13b42c78591069e 0x148c4bd85cf09d6 0x2c4e3e387bf0a12) (w 0x19ae1a6866b11d9 0x29441f5831706ba 0x27b258ac3c9071a 0x106c20e89cf0772)) (q (w 0x15824f6c4490f8e 0x19b42b985eb0436 0xe0c1a689b50076 0xe7c1898323110e) (w 0xac21a87bb07ca 0x5c3b180e7017e 0x2c543e089ed0f06 0x2c4c3e6838d08a2))) (q (q (w 0x1c4436f88c7118a 0x1f24230870d0e1e 0x1ef43e287c7161a 0x1f0c22487cf0f02) (w 0x22f200bcacb099a 0xe1c1c687cd0982 0x10ec38888c508a2 0x1efc52080170846)) (q (w 0x5e3e18acb0f8e 0xba21a6c6b90965 0x27e4228466d8516 0x1c444628a2f117b) (w 0x23042df49ed8fa6 0x10dc16084511183 0x54601681509483 0x10741cf834112e5))))) (q (q (q (q (w 0x54424b49738836 0x282c4cb41518932 0x1d8c21a88ed0c32 0x10741a08887065a) (w 0xf2423b87bd0f8a 0x11242eb85250f9a 0x92c11c49978f86 0x53c586c27504e6)) (q (w 0xcd446a4b13817a 0x13d429a853902c2 0xadc15e82b90b9e 0x2c4c3dc8217053e) (w 0x3843dd8763086a 0x265c06780e70f06 0xf242eb85250f9a 0x231c2fb88c508a2))) (q (q (w 0x28043878711119e 0x1f3c3c087bd0f8a 0x1f0219ac7c30892 0xb424183e5062e) (w 0x1ee405e82750262 0x157a4cbc20d042e 0x1eec4cb829f12ea 0x25cc06780e70f06)) (q (w 0x1abc36f88cf1312 0x1f2422a870d1402 0x11243e789f9066a 0x5c4f687c30f96) (w 0x1c4446288bc802f 0x5e00b8423066b 0x4241f2806314b9 0x22f626083108f07)))) (q (q (q (w 0x2b324cbc04f0331 0x13044d549f9897a 0x166c2d84acd860e 0x2be657c8418962b) (w 0xd3258bc25114d1 0xd3c4f9434d82c2 0x144416885ce93e7 0x164416785cc9633)) (q (w 0x173c15484f09637 0xaa61a789cf0a1e 0xabc159809b046d 0x2c7e27185c3163b) (w 0xaa64f985d50551 0x2be2590c52908c1 0x18840c24b238682 0x1b7c2ae46218bda))) (q (q (w 0x1a7c3e64b258e1a 0x5c2148a56964f 0xc4c4434a578fa6 0x2ca61cf840107ba) (w 0xc641c68add07b1 0x22c51a83490f9a 0x115c2ae85630ae6 0x198c1d2878108ee)) (q (w 0x1f141a186570d4e 0x128c24043198f7a 0x15cc00f85ad0687 0x13d404285b90692) (w 0x118418b84eb07b2 0xd0420283190f92 0x1a1434886af0dbe 0x1c344ee86ff0cee)))))) (q (q (q (q (q (w 0xfac1f488970e22 0x2b2c3c087c5074a 0x1f4c21484cd0f9e 0x7e52b85d5002e) (w 0x17dc2dc89b10a69 0x26c634d88e50d3a 0x1f0256ec2550b35 0x7e52b801f0896)) (q (w 0x2a6252bca2914d1 0xc6254cc405073e 0x101420183eb07d2 0x1a1434886df1406) (w 0xe94388870d0cee 0x13343e780171596 0x2cae2258a2c8633 0x285218cc3190f82))) (q (q (w 0x5b42d94b2d897e 0x148c597c4c30a9e 0x280c00b4b318a12 0x2cd62c88a689667) (w 0xd9c2a8897b0366 0x13ac52384ed06ca 0x1efc28485231662 0x225c34c8b33164e)) (q (w 0x2b2c00f831908c2 0x166a00fc01707fe 0x179a18cc4c7024a 0x278c1c684f70ab2) (w 0x10a43c883470f9a 0x179e3e587cf002e 0xc5401e84fd0cb1 0x11f426e84d70636)))) (q (q (q (w 0x179c25b87c908aa 0x1a44357898913de 0x1c3450083a30756 0x1ef43e287910e22) (w 0xd1c3e78acb0f02 0x128c00b84290f96 0x17542928a08807b 0x13d427b87cd15b6)) (q (w 0xc1c18585730b72 0x1bfc3e089ab0b5a 0x1e4444b839f074a 0x1f3c56587c70f7e) (w 0xf400b84290f96 0x19a201ec01f0fa6 0x280c3c883a5065a 0x11dc25b87cd110e))) (q (q (w 0xd1c56587810f7a 0x1f2c38886910cee 0x179e3e78017003e 0x1f045018aaf0f21) (w 0x115423e8313062e 0x1c3435785e70f92 0x5c00f87cb0f9e 0x112c59445e78946)) (q (w 0x295a32cc4070806 0xd32334c5250a2a 0x221c29c8535065e 0x13d433487cd071a) (w 0x11dc2cf87bd0f8a 0x125c1c38a7a869b 0x27e2334c5250a9a 0x1f323c0cb050baa))))) (q (q (q (q (w 0xd6c1a686590cd2 0xe8c3e087810622 0x1b3c33b8691074a 0x1f1c44b87110f22) (w 0x1efc23187cf07fe 0x5c00f87cb068e 0x16b42c8858f1666 0xf601e8acb0bce)) (q (w 0x83414d82b50f75 0x5d42d685730abe 0x262420384dd019e 0x1c3450086910dbe) (w 0xf43e484550e22 0x1f3c56585e71666 0x5c00f87cb068e 0x7e1d18a76802f))) (q (q (w 0xf6116818f055d 0x175a1a6c43b1391 0x6fc2e643a38a5e 0x19bc3448ac28bcf) (w 0x19a614585b28cb3 0x1e061b883690831 0xac23e2c36b0621 0x18dc3c849e3845a)) (q (w 0x27be34c869e8c6f 0x2c5a501c5150b95 0x108c4e485cd037e 0x16144e985b1066a) (w 0x5e565801713da 0x285a19ac2cb05d1 0x14a44fc49ed845a 0x115423e49f988ba)))) (q (q (q (w 0x295e2c985b0948f 0x29de183858f1369 0x15742b182410b05 0x29ee2c783108483) (w 0xc42557c5110b95 0xe5c2284a9d953a 0x2c162ba85bc9587 0x10fa559c2d51565)) (q (w 0x8f410e4b17860e 0xeec05d83e0843b 0xecc2c38568964f 0x2cce1dd83e09653) (w 0x279a59bc24d0465 0x8c415a4b398976 0x2cf634286e29677 0x2aae18585131555))) (q (q (w 0xf6259fc30b0a39 0x98a340c4030d02 0x8341374b418162 0x2d162c885b09687) (w 0x173c2e6851314f5 0x1efc26084c31566 0x16442da4a7b8f8e 0x2d1e1048a8314d2)) (q (w 0x2d262a685530a2a 0x15442e582071669 0x2a0c1744b359566 0x2acc59a85150a92) (w 0x1f4459acb490986 0x1f4c2f187cd0bc2 0xf441884b498bba 0x29ec559836b0b96))))))) (q (q (q (q (q (q (w 0x1efc19f85470986 0x16442e5433f8f8e 0x279c1038ab314d2 0x170c1744a7b8a9e) (w 0x2d2e28a8a830b6a 0x2d2419f8a7b0a96 0x178c3e685e10fa2 0x172a2a5c5dd0fa6)) (q (w 0x14f42a18ab3095a 0x81c5a344ad8986 0x1f025a3cb4b14f7 0x27c418883a51606) (w 0x2acc2e7842306d6 0x1f3c22a85b30522 0x16b42b985850b1e 0x12b453d8b470aaa))) (q (q (w 0x148c3e487cb068e 0x1f343e9854b0a4a 0x17842f185dd0fa2 0x27c63e187c70f7e) (w 0x172a581c58d0b99 0x19dc3614b498b1a 0x27c64f880169697 0x17342da82911565)) (q (w 0x2d1c2aa4b4d867e 0x12b659a84ad14f6 0x17743e887cd0fa6 0x2cd600b85e10bc6) (w 0x16ca509ca13002d 0x173c5598b4f8522 0x204a559c33f168e 0x15743dd86e5042e)))) (q (q (q (w 0x3ec1cf82370562 0x15fc1ee80ab0172 0x204e3dc87cf0672 0x115440983ef0f81) (w 0xa2c3e487cb0f9e 0x16142c885c504ee 0x1d0429285230ae6 0xcfc2eb85ad0b66)) (q (w 0x1f1c5098ab30876 0x1f3459a89f10f7e 0x1f4219fc0170bc6 0xcfe00b833f0bc2) (w 0xcfc00b85d50a95 0xcfe0dd85ca802f 0xadc2a5c1eb05d1 0x204e1a08a508f7f))) (q (q (w 0x8e24f8c2550b5d 0x284e1378273016e 0x2ace09281290415 0x17dc59ac38d0a75) (w 0x2d4606c8404968f 0x1a7c2e88b470d39 0x5c2e885b30946 0x2d1e1748acb03d6)) (q (w 0x1c042e88aa50b79 0x2d1c15b80170ba2 0x28bc3e987cd1596 0x2a643e147018fa6) (w 0x2c040678a1f01c6 0x112c4d884f70f96 0x1a6434483ef0f82 0x1d0438e839708a2))))) (q (q (q (q (w 0x5c2e887031506 0x1d041fd87d1145e 0x1c063e987cd0e02 0x287e01480990225) (w 0xaca517c42b0ec9 0xfec3a14a998322 0x1e25a3c7eb154b 0x64c15a4b53838a)) (q (w 0x2d5e16085be96ab 0x11425acc347080d 0x10dc3b24b5b871e 0x12bc2588a9a96bb) (w 0x2d860cb82b496bf 0xad25b1c0e70841 0x1e1a5b2c2b3049a 0x2d9e3f08011001a))) (q (q (w 0x78a5b4c38f0e3d 0x1c5b34b6b840a 0x2db60c982b296cf 0x2dbe20e809d0831) (w 0x13cc276836906a9 0x2d9e3f08b6696e3 0x5525b9c2310561 0x2d742284b7582d6)) (q (w 0x8a42c4856a96bb 0x2de60a181e296ef 0x2dee16582c916cd 0x2df6159809b055d) (w 0xb6c3f381f5039d 0x10ec20d4b7f82fe 0x2e0e09881d09703 0xc664d583191369)))) (q (q (q (w 0x8da4aac9550ab9 0x13d429c49ab849e 0x15744a48262970b 0x16b42d9857304ee) (w 0xf7450f83e49293 0x2e1e0db81e4943f 0x2e2609181ff1255 0x7425c5c8e1039d)) (q (w 0xd941cc462f8c5e 0x269605c89a4971b 0x1f125c7c097022d 0x1f16210841d079a) (w 0x15c42b4824f0465 0x2e4e27f85ba9723 0x15c25cac3b70ae1 0x2e5e1db8569049e))) (q (q (w 0x15c25ccc1a712a1 0x2e6e1db8b970466 0x9ca5cec19115ed 0x44c0f44b9f8296) (w 0x2e43cc4ba1822a 0x25e414f4ba3817e 0x257e4af829c92f3 0x1972190c3210621)) (q (w 0x8e41384ba58272 0x54c0928169174f 0xdc421f4ba9961a 0x1c825d5c5cd0b96) (w 0x24cc42f4bad83ea 0x2ec64a98560975f 0x9725d9c8e10399 0x93c2e54bb5842e)))))) (q (q (q (q (q (w 0xbcc2338950976f 0x2eee10383349773 0x1ab25dec33b07c9 0xb8c2d846ad9312) (w 0x2f062e28adc977f 0x74a5e1c1bf0a41 0x1b342e5495f92be 0x2f1615982b109c6)) (q (w 0x12825e3c04b0341 0x14da5e4c025004e 0x2640844bcb8946 0x2dc4614bcd81c2) (w 0xf3420e4bcf817a 0x3125e8ca430782 0x4225e9c0030016 0x4c45a14bd5979e))) (q (q (w 0x23842fd81cd053a 0x9bc05e8b8e97af 0x1bcc2dd4bd984e6 0x2f6e25b84988de7) (w 0x2f76091816712c5 0x9bc05e8153024a 0x70c0064bdf84e2 0x2f8e27b85ba97c3)) (q (w 0x16602c805b12a1 0x175a02dc4550abd 0x172a209c4e10826 0x11c43b0851105a2) (w 0x274c2d688b90496 0x15a417c809f0b62 0x13ca270c5850ad6 0xe0a1b4c4ed06d2)))) (q (q (q (w 0x18ac0e94be5862e 0x2f9e15282e88c57 0x1d8246fc13911bd 0x2fa61258b010522) (w 0x2fae291850d09d9 0x2fb6159805106a9 0xed427681bf09e6 0x1d840c783690622)) (q (w 0x16c445c89d30496 0x11c417c856b013e 0x1d221dac5690b5a 0x2fb2209c5690826) (w 0xed41838413076e 0xda427984ed037e 0x92c3b088b9031e 0x16b423889d30b62))) (q (q (w 0x15ac2b482f9013e 0x38c05f8116876b 0x104e45c81bf0566 0x2ef420982cb0385) (w 0x63c5f58529136a 0x16c412587611172 0x15a417c809f13a6 0x17542d684710ad6)) (q (w 0x2fb42784413876a 0x2fb60c781bb0372 0x704278804706a9 0xc141db8bed0826) (w 0x2fac1da8529136a 0x92c3b088b9031e 0xbe404f89d30b62 0x16b4238856b0ad2))))) (q (q (q (q (w 0x11c420b8be88383 0x104e04f88b905f2 0xaca20bc5e313f5 0x13c40df89fb81ce) (w 0xc1c0e087490826 0x2fac1da8529136a 0x92c2388761031e 0x16c44e985ad1172)) (q (w 0x15ac2b4809f05f2 0x13b45e182b28383 0x17d433943b586d2 0x174a209c31714a2) (w 0x286420345f59322 0x188a4c8c5d10856 0x197a0c2c1850bde 0x188e42d800d000e))) (q (q (w 0x286610081fd000d 0x2f0e10081fd0ec1 0x1e2a5f4c1b5033d 0x2fb63fc800d000e) (w 0x1e2a5f7c0e70569 0x1f725f8c78705b2 0x29125f9c7f505b2 0x14b40aa4a4585ba)) (q (w 0xe025fac1e503c2 0x2fde20386fd8dfa 0x1c08a811303c5 0x1b8a5fcc12f001a) (w 0x17544f046e3918a 0x78c0248a8c97f7 0x445f64a8d83ca 0x2ffe07182b297fb)))) (q (q (q (w 0x2fe2600cb7d1519 0x30041594bf98022 0xf0a601c1871803 0x1662602c40f079a) (w 0x16a2603c5cb07a2 0x1bcc2d4493f927e 0x1bce27b84a50ba2 0x22d25c4c5271711)) (q (w 0x78a604c56b1372 0xdb436d4c0b8a4e 0x2642606c54f0aa6 0x30461a38c0f871e) (w 0xe3c2824c1381b2 0xe3c1a38504982b 0x2bb41934c178ba2 0x306622e8498864f))) (q (q (w 0x78a60dc251055d 0x2c6260ec16d02d2 0x301e1688511180e 0x307e32b81f90235) (w 0xefa610c2d11639 0x1bdc1ab4c23879a 0x309e04f8c258842 0x14724aec95d0b31)) (q (w 0x172c0ce83710a4e 0x1722614c8bb0b9a 0x10ac60b45e78bce 0x2e2628a8b889857) (w 0x14ac0c5851109d9 0x61c4c182b2985b 0x30c6211841c985f 0x30ce3f28c170e3d))))))))) (q (q (q (q (q (q (q (q (w 0x306a61ac52b0bad 0x30443f24c1b8496 0x5b40b481e0986f 0x165e4ae85969873) (w 0x2576214842b0efd 0x1c843b38c110fe9 0x38c0728c3b8ffa 0x38461d4c3d819e)) (q (w 0x23f261dc0cf01be 0x1a5c332878b1822 0x33c61e8c3b002a 0x1b4e369853a9877) (w 0xf8261ec11304e9 0x30447d8c3f813a 0x1a942b54c418896 0x311618583989887))) (q (q (w 0x1d14623c3fb1005 0x1b62625c2db1893 0x313622580c1092a 0x1744202868913dd) (w 0x1df41fd873a93df 0x27be21589ee989f 0x314642583fb0e99 0x22544f7cc4f13de)) (q (w 0xe7c62681e50a4e 0x99c072804f019e 0x310402482e70516 0x314e22583e0989b) (w 0x1f2a626cc4d0182 0x1f0c3b1871d1822 0xa2c6258aca8ec7 0x315617381e09897)))) (q (q (q (w 0x1240278c4d1896 0x77c2eb40499882 0xf8404f82751883 0x18cc060807511f6) (w 0x1322024c44b0092 0x14b42eb4c4d977a 0x1260248c4a98af 0x1dc08489cd01d9)) (q (w 0x2b2c00280030896 0x3045868c4905b6 0x287a625c049000a 0x24146258c59805a) (w 0x12400180c10896 0x312e2b389b48093 0x422024c28b0091 0x112c001807701da))) (q (q (w 0x4240278c5498b7 0x112c62d8bf100ea 0x315622589cd0092 0x316e03b807517e1) (w 0xec460285cf0b35 0x6dc09583e1136a 0x14b4293852b033e 0x784171828f0bae)) (q (w 0x3945f8832305ce 0x1242258c5b0212 0x78402780ed07ca 0x112c62a810905ce) (w 0x2d9a62ac04918b6 0x31525f6cbed05b2 0x7840c48bf1017e 0xa4462d8bed03fa))))) (q (q (q (q (w 0x4225f8c049051e 0x30fe05c844b187e 0xb643fe8c170e41 0x10ac3b34c179866) (w 0x315416c8a2e98ab 0x7742eb4a2f982e 0x2fc42258c3f182f 0x2d9c16c87f898bb)) (q (w 0x28bc5f94c5f8022 0x78c29583e10772 0x7f461f8c5d00c6 0x112c5f880b918be) (w 0x28be024828f0522 0x2fcc06c842b1435 0x2da41f0839f0772 0x2e422585d10eca))) (q (q (w 0xb41f24bf185b2 0x316c5fa802918bb 0x7f4517844b17e2 0xa3c14882d916ce) (w 0x76c2eb4c618092 0x28bc2258c6118c7 0x318e2258c6298c3 0x318c2258c5d17e9)) (q (w 0x1241738a2f0522 0xa446318bf50052 0x28be02482e7145e 0x114434c866f0f05) (w 0xf841dc8bf30856 0x316c08080fd071e 0x17443b38721145e 0x28be0248c610896)))) (q (q (q (w 0x291438182db0fa9 0xe02517c049145e 0x14242a74c618cde 0x31961fd87ea98c7) (w 0x12416c8743145e 0x31a6354845898cf 0xd1c1bf4c6b8be6 0x31be1a3838098db)) (q (w 0x28be6338a2f1891 0x52633cc3917e9 0x2fd2638c07700ea 0x64461ccc3905ce) (w 0x28bc05f80c1002a 0xe344c84c7398e2 0x175c29383470e66 0x64c63ac7310896))) (q (q (w 0x39c3948717019e 0x7942958c7498ef 0xb9c394871718ee 0x31cc08480e7019e) (w 0x31ce5178c710896 0x4241718c170565 0x112c63980df0172 0x1dc0844c73945e)) (q (w 0x31de2258c75817e 0x31dc08a83b91849 0x64422580e7132a 0x305c0844c798326) (w 0x64463b81150172 0x1d5263dc44b145e 0x31fe4398c7d87f6 0x1f743f684371865)))))) (q (q (q (q (q (w 0x149c2a84c338eca 0x29c441584f7103e 0x1a6435e84db09ea 0x10fc1c7842b08a2) (w 0xbfc2e882e70732 0xd1c3b583010606 0x30447d476b901a 0x31ec3b5881a9903)) (q (w 0x31e40c9817518e6 0xa440034c7b945e 0xe7c0154c83851e 0xdfc338868b0812) (w 0xfec4254c85868e 0x321e420874d1906 0x31fa644c38f1909 0x321c64488531906))) (q (q (w 0x64c0c383e50626 0x1d9461b87dc990f 0x31cc2258c86986f 0x1a5a643ca2f18f2) (w 0x37c64381150ed6 0x31cc63d80cf01f6 0x31e40c9819102ea 0x14ac5b8476b945e)) (q (w 0x1d43198c3898e7 0x30e6225800301c6 0x23ec03b814903c1 0x78263dc44b0182) (w 0x112c004807718b2 0x1dac5178c3905ce 0x319c07e82b2990f 0xb9c1718c7b190e)))) (q (q (q (w 0x30e6517876b1872 0x319e61c80b918a5 0x37c633809f0569 0x1dae517876b1872) (w 0x127a371c6e30ac1 0xb745414c398a52 0xa44147828b16ce 0x1c7c0368c3298cf)) (q (w 0x2e452d4c3385ba 0x321e225800518f7 0xf94644c0270211 0x321c08a80bf1917) (w 0xbe422582b3031a 0x1f0c64287ca990f 0x16142aa83871866 0x3216145856b0b56))) (q (q (w 0x30145388c330ec5 0x117c2eb852f190a 0xa2c0c781b70556 0x1c7a619c0cf18ce) (w 0x1d8e3b182dd186e 0x28841578c4b046d 0xc8c5788c330ec6 0x37c1f2811f0626)) (q (w 0x321c06780fb01c6 0xa3c1458a2f0896 0xb9c3b58c670256 0xac23b1c2f905c6) (w 0xee41db8c33846e 0xa2c517876301ce 0x296a3b1c2e3051e 0x2fc6444a5b971e))))) (q (q (q (q (w 0x112c17a8a5b186f 0xacc158818d07ba 0x112c61b4c4b8896 0x319c6258a2e986f) (w 0x312e3b182e30ed6 0x312c633c0fb07c1 0xf823b1c44b0ec6 0xe12625c30b0786)) (q (w 0xfec4394a7994f2 0x29e41a38c7e990b 0x6341594a7992ba 0x24ec06088fb01c6) (w 0xb8c3b18a2f0896 0x30ce4a58c32990f 0xb743ee4c89876e 0x14c08a4c8d8f86))) (q (q (w 0x323e4ca842113f6 0x323414482850019 0x3222648c7991082 0x323c08a804b0c66) (w 0x23f4648899513f6 0x32263b58a2f0896 0x12c1f089c50785 0x34071830f0c66)) (q (w 0x304144828511f6 0xb745a34c8f8896 0x248c16e8786968f 0x324e1fd87d09923) (w 0x323c64acb471595 0x321c1718c8907fe 0x321e517876b0ec6 0x321c00580df18f5)))) (q (q (q (w 0x31ee3b58a2f0896 0x321e3b1876b1595 0x53c644c4e908bd 0x27042eb82af1812) (w 0x317413a4c8f845a 0x101264bc0bf0896 0x224c3a684171502 0xe3c50d489387f6)) (q (w 0x1744449884b0e6e 0x286e21b884c9127 0x313c44a88930856 0x257450d876e9127) (w 0x168c2b087589437 0xe3c39b4a8187f6 0x1a6424084511502 0x1a240e586b10dbe))) (q (q (w 0x29e4448868f0d1a 0x148c50d8c51080a 0xaac0e184f51126 0xf941898c37019e) (w 0x17c187800715e2 0xb9c2e88c4b0786 0xa1414480050006 0x2fc6478c97041a)) (q (w 0x112c3b18c87168e 0xe7c51782e318f6 0x72c0738c8a8397 0x112c5178c7b017e) (w 0x21cc60887368397 0x72c015468d8efa 0x112c2eb844b18f6 0x301436685cc8397))))))) (q (q (q (q (q (q (w 0x30dc01689c104ea 0x14225802b07ca 0x1d8c3b58c95017e 0x28bc0e58c7b05c6) (w 0x1d8e2a085ca8397 0x224e2258c811921 0x29e6291852508bd 0x1f32540c2370569)) (q (w 0x1f025a3c7e705ba 0x172a61bc7db05ba 0xfbc3a14c7b8b0a 0x320416e8a0a9903) (w 0x321e0e58a0b986e 0x1c7a645c4550fc5 0xb7438f4c8f80da 0xdc428e471d8e3a))) (q (q (w 0x17342e581931923 0x325e100812e992b 0x1b1a639c19318e5 0x64c27946c78a56) (w 0x326e60887789933 0x327618484711461 0x32462e58c910b99 0x2f265e4814d03cd)) (q (w 0x327e011802903cd 0x9cc1378b8f0baa 0xdac21d843e9943 0xc1c51d4ca387a2) (w 0x311251dc5b10b36 0xc141ce4c45860e 0x12c0cf439b8736 0x48c60e839d83ce)))) (q (q (q (w 0x14da652c16d02d2 0xb341744ca7894a 0x1424554897a9953 0x264e292899292f7) (w 0x2aa62e58ca30b9d 0x328e25b85250a9d 0x1322532c34714c9 0x32ae2a885550a4a)) (q (w 0x32a2656c7a31295 0x14242e54caf8522 0x32ce14885ae9963 0xca24aac95508f9) (w 0x32d61e18ac5000a 0x29662ed84f714b1 0x126265bc17f09b1 0xa2c19a4cb9897e))) (q (q (w 0x17742f088809977 0x32fe145826e997b 0x227622a889d0e1d 0x2d72340c3a50d01) (w 0x14ec3f686d7118a 0x1f9c5b383970b22 0x7ac100820503fa 0x4f423f4b5d8e3e)) (q (w 0x1b8418d86b1027b 0x1154609808f12aa 0x1f9433e861d073e 0x14ac17e88ed1412) (w 0xc443f485d706b6 0x131453b85850fc6 0xb5c0ab84c3097e 0x1f5c3ec87e116ce))))) (q (q (q (q (w 0x1d9416d87b90fbe 0x16cc25185730896 0x1f6c51785b104aa 0x316230ec2d9052a) (w 0x2fd40f0867d8006 0x48c0da8bf118b6 0x128c5ae82e90c3a 0x28bc22585b10b66)) (q (w 0xfbc1fc83f50fb6 0x1ee43ec85d10e3e 0x319416c829505b6 0x19fa16cc2d90e86) (w 0x175a30ec73f07e2 0x44c5ec47b98a4e 0xfb41f7875a8fb3 0x28be04f823892ab))) (q (q (w 0x12025aec24f0ace 0x22bc41d4bf1862e 0xa2c609c95517eb 0x330607f85d698b3) (w 0x22bc1f0839f13dd 0x1a364aa88950d1a 0x16f44f7c34710e9 0x1a6c34488e5080e)) (q (w 0x330e2e8869f0d32 0x330c3998c9b10dd 0x1d8415b82d51436 0x26c12782ff05d2) (w 0x15cc51c813f03b2 0x297c334827304e2 0x3ec346828b1266 0x149c29585d5019e)))) (q (q (q (w 0x93c137468d8a5a 0xb643468cc09937 0xf845ae82708d1b 0xa2c662ca5f1987) (w 0xfec1f7884b105a 0x1a343a680fb01fe 0x230a346c2d9052a 0xa2c41d4cc791f6)) (q (w 0x331c0a482730ed6 0x3ec07f80e101ca 0x1d2a664c3fb07de 0x9cc3b5828b12aa) (w 0x384072873f0292 0x22324aaccc901f6 0x2554346488d8a5a 0x17f42dd468d85b2))) (q (q (w 0xf7419d8a088bfb 0x1d41dc811292ab 0x18cc63b83e104e6 0x11240608049120a) (w 0x29f653e847e8093 0x1d62664c3ef0ea9 0x104c3ab4ccb87de 0x2902209c3ef0ea6)) (q (w 0x20f441b838f09ee 0x104c3b68727106a 0xb540de80550682 0x2dc12a8113001a) (w 0x76c4ca810905d2 0x14ac29381df03b2 0x4fc0a581490bae 0x297c22485d10262)))))) (q (q (q (q (q (w 0x304c49986690946 0xa5416c868d0092 0x16142c38444837b 0x2d7411c841b0dee) (w 0x9cc13780b7049e 0x304c52f8449037a 0xb6414a868d0092 0xa540248c130516)) (q (w 0x3162024c68d05b2 0x27c47d41bd8ed6 0x31dc1f0827100ea 0x77e060844b0c66) (w 0x104e0848c4104e5 0x26b617289ad05ad 0x8040fe812f1785 0x8e42c289ad05d2))) (q (q (w 0x15c24d6c26b049e 0xba44c1852b08be 0x239c2c381fd077e 0x241c4c18bf89883) (w 0x24cc51d82050a4e 0x1d4c18b868098ef 0x286c66583ef0e9a 0x1c9c4e58c0e8d03)) (q (w 0xd04340882d0eda 0xc14089806100aa 0xba451c81d505fe 0x31dc0948255120e) (w 0x2f4334813f0156 0x26b4137814b1882 0x2dc08082951266 0x77c6098a5f0826)))) (q (q (q (w 0x12416c81bd0d1a 0xb5400681128093 0x76451c82e905fe 0x1242c885d70a4e) (w 0x26b4137813f0296 0x104c05b80bd0202 0x19a452f8933052a 0x1a340de81df1826)) (q (w 0xb54174404985b2 0x8e4008806183fa 0xba2209c24f0b0a 0x31dc47381fd1306) (w 0x9c40a5824f0826 0x414081892d04e6 0x24cc52f80490baa 0xa540de81df1826))) (q (q (w 0x78a024c68d05b2 0xca41f241bd8096 0x3042258cc283bf 0x1f443e0870314be) (w 0x1243a083fb07de 0x12616d829505b2 0x79a16cc195116d 0x5ac0f341bd837a)) (q (w 0x37c663441382de 0x1a06060863301c6 0x1a5a346c4c31819 0x214c641800d0022) (w 0x16ca381c291051e 0x24d245bc3dd0676 0x1d44944935816e 0x37c11382b09253))))) (q (q (q (q (w 0x28e60718a98935b 0x303e17481d50565 0x31060738c731875 0x26b451c8119181e) (w 0x310263bc2950592 0xfbc4044c41852a 0x1cfc62081090896 0x304a641c1130232)) (q (w 0x33365ba8cc38b66 0x32760a18c9d17f1 0x50c5fc4ccd999a 0x3334667c46f08be) (w 0xb9416581e50326 0x42460785d50896 0x31dc00980df126a 0x175449449359906))) (q (q (w 0x38c51c810905ca 0x5542318c9c9473 0x4bc13388b30326 0x30bc15882b31296) (w 0x303e0b485d501fe 0x42406f81191881 0x1dac17382e3181e 0x16b23b5ca39126a)) (q (w 0x286a49ac47508e2 0x2d9a51cc4230836 0xc42607c209040e 0xbec2314c418b2a) (w 0x1a9617d86a488c7 0x30125e0c3d11781 0x11cc28f4c05813a 0x220e22388828a3f)))) (q (q (q (w 0x294a570c52315c1 0x3045e74a538a4a 0x18ce2258632979f 0x268a59cc5251671) (w 0x112c4d249a38bb6 0x1d860088760934b 0x2c125e6c4491799 0x176c4ce4b058bb2)) (q (w 0x2de62968b78933b 0x318a5c4c12b1711 0x317c5f64c638a46 0x2b361848acc97db) (w 0x2ee25eac63317a9 0x178c34f4bb98222 0x301e0948c068d3f 0x278216cc52b05b1))) (q (q (w 0x249c51f49e191b6 0xebe17883ae947f 0x2c4a53bc30f14ed 0x26543e24b13800a) (w 0x61608681848f8b 0x1a325fdc52b17f5 0x177c55d468d8246 0x2a6e2358a9a9577)) (q (w 0x12aa5afc46916bd 0x112c3c144ab88d2 0x26c62ed89b08f07 0xd5216dc2db17ad) (w 0x2f5e27584ed00a6 0xe523b0c12f0ec1 0x177c57443958bc6 0xaa621e82a895d3)))))))) (q (q (q (q (q (q (q (w 0x1a025cec00b1739 0x14a456946818896 0x29062ee8a4095a7 0x12b253dc20514f5) (w 0x177c57244ad969a 0x2d36036838295cb 0xba262fc317071e 0x24ec19a4c7784a6)) (q (w 0x2ff63fc8bfc9907 0x32764dc859d0ad5 0xe625f4cbe903c1 0x14b455a4ccd86da) (w 0x334e22a847e99a3 0x29b6084800314d9 0x2dd266ac93b05d1 0x29a2247c02d091e))) (q (q (w 0x154423881bf17f2 0xb4c1744cd78aa6 0xe3c39c4cd9850a 0x33761c7871699b7) (w 0x175a66fc1b7033d 0x6f466f4ce1820a 0xa141744cdf83c6 0x1b6a672cbf919c7)) (q (w 0x2dc4eb4ce7860a 0xc342388a0e93af 0x11cc5eb4a0f8612 0x29a2674c46f061a) (w 0x54a675c289050a 0x21b2676c239000a 0x8c1394cef862e 0x132667384c899e3)))) (q (q (q (w 0x1cca673c09d0ae1 0x2bb42654cf3871e 0x2dc08a44cb8932 0x33d64eb801095db) (w 0x33de43684a51101 0x662679c38d19e5 0x33e627684eb00a6 0x16ba170c2e10b95)) (q (w 0x150c2eb4cfb896e 0x2f45d34cfd8b5e 0x44a5d3c153000a 0x9c267fcbd90292) (w 0x1482680c5af049e 0x2e82681c4ed06d2 0x28640068d058022 0x341e0fe8201025e))) (q (q (w 0x286400680110cb9 0x19fa684c20103fa 0x217c003800d0022 0xc9e19384a09a17) (w 0x24125c2c5f71709 0x244618bcf0896 0x20e42ba883c9a1b 0x34460e582709a1f)) (q (w 0x2fe2689c3cf07c1 0x32ea68ac2cb0592 0x2541584d17840e 0x1e8e3d182b09a33) (w 0x346e16481291262 0x263a68ec50914e1 0x8b4604498f8412 0x32740a3845e9813))))) (q (q (q (q (w 0x34861d2855c9a3f 0x348e28a85971405 0x13dc22a8a7d0b75 0x15d44314a7d8ba2) (w 0x188a431c85f10b6 0x4433f88d30aea 0x34964318007001a 0x1464693c05f0385)) (q (w 0x78413382ae8a33 0x34008811884cf 0x1d82694c46f000e 0x440894d2b8442) (w 0x34be0fe83349a5b 0x21da698c3cf0b35 0x212a699c87b0aea 0x345269ac77d085a))) (q (q (w 0x7541744d37827e 0x14da69cc2c91262 0x1154252855f128e 0x69c31049478ba2) (w 0x34ee10082e8834f 0x12942d44d3d8522 0x64c2958c009a7f 0xbdc1808afe9a83)) (q (w 0xedc2b44aff85f6 0x35161db802a9a87 0x11826a3c5d11585 0xd4c5214d49828e) (w 0x352e2fb89a29487 0x2c862778b2109e1 0x1a7a6a6c22d055d 0xa413849b19362)))) (q (q (q (w 0x9c26a7c22d1616 0xa601481451a56 0x24fa6a8c5970b95 0x3534603493f8ba2) (w 0xefa603c2cb031e 0x2cfc2cc4d53881e 0x94c59fcc911aa2 0x355e2c785b09aab)) (q (w 0x166a678c02519e1 0x29f26acc22d0442 0x354253ec575094a 0x13b26adcb3f0376) (w 0x30326aecd030376 0x51c69544c98992 0x2c126afc27104e6 0x19a2582c5d90e16))) (q (q (w 0x8045bc4d618986 0xa4425f85b29ac7 0x358e0c98d629acb 0x157a6b3c21704bd) (w 0xa3c69445fd8bfa 0xac2659c5af1966 0x14c4d04d69859e 0x4439f4d6b809e)) (q (w 0x1d440038751001a 0x3400386968e7f 0x4526b6c8530022 0x32726b7c011000e) (w 0x35c614582891a52 0x4e423f86ad196d 0x172c2a485ae8d5b 0x5c02487ba9ae7)))))) (q (q (q (q (q (w 0x35ce6b982e88f77 0x542607c26f181d 0x1b740e64d75896e 0x115409c86dd8abe) (w 0x96410b8d750cba 0x44c69481eb181e 0x81c534817f025e 0x35b4157878b0092)) (q (w 0x1c311811512e2 0x1d840978011001a 0x11d42c285911a52 0x28444838d730ae6) (w 0x16ca508c2e9040e 0x28461748a110a86 0x74c241837d09b9 0x192446b86b10d82))) (q (q (w 0x115409c817f053a 0x148c534865d1ada 0x85c02485270a4a 0x157c2518b0e86fb) (w 0x4e435886df08fe 0x1974324864708aa 0x7140bf8d75053a 0x2c3e10b82590092)) (q (w 0x35b45878b6b14d1 0x2ff415b837d12e2 0x24343118115059a 0x1c0898d290ec2) (w 0x167c5d78011001a 0x284416982d5025e 0xdf41378b6686fb 0x1d8400880070226)))) (q (q (q (w 0x4bc2cf8baf001a 0xdf650882d305aa 0xdf61be84c30b65 0x1f52508c5850b5d) (w 0x2ff2587c04905ba 0x2fe415784ad0d5a 0x4bc08a84f505c6 0x1524251828b16ce)) (q (w 0x197422a853d0b56 0x44003865f096e 0x11cc3b0890d001a 0x142428a8d6d1a52) (w 0x12b61be8291051e 0x4e465b898b04b9 0x2ff466b82170d5b 0x13d413b82cd17da))) (q (q (w 0x14f42a4828b16ce 0x12dc32e84550a8e 0x3400880070cbe 0x34a42398761121a) (w 0xa3c28485151ada 0xa8a2a3c37d0522 0x2a0c0bf8cb712fe 0x1e6433280d917f2)) (q (w 0x2ff410b84ad0876 0x11542a382af17da 0x130425b853d0cba 0xa2c5b384f50a92) (w 0x14246b6812f022a 0x3400880070cbe 0x34a42398761121a 0xdf414782910a2a))))) (q (q (q (q (w 0x29a453d8c0a895b 0x3400381150226 0x11cc28a8011025e 0x12b41be8291051e) (w 0xb7422a86ac8a7b 0x14940a84547842e 0x25fe16682ae8d5b 0x1ab432e854717fa)) (q (w 0x454256853d038a 0x1c6b6890d0cbe 0x4bc00687610022 0x142428a8b671a52) (w 0xa3c13b847309ea 0x12b61be82910516 0x12d41af83c70d71 0x158c2af832f02c2))) (q (q (w 0x73423f848309ba 0x235c22a817f0a8e 0x254c31e86c10d62 0x4e410b825d0c72) (w 0x148c4b8453d85ba 0x1ae629e87030a8f 0x2434311897f17fa 0x45432d86550cba)) (q (w 0x9dc2cf8531022e 0x4bc694828b16ce 0x19561be828f0522 0x66448686b90c45) (w 0x167c29882951172 0x34a41458b6704ee 0x7141be828f0522 0x196e16685ca8333)))) (q (q (q (w 0x203c42781990ff2 0x1954003847508ca 0x12b41be8291051e 0x1c0c1708c628333) (w 0x22e448686230a7a 0x203c427865b17fa 0x3423a846508e2 0x9dc2cf85310332)) (q (w 0x34a41458b67095a 0x6661be828f0522 0xa440cc89350021 0x1ab20ccc37d051e) (w 0x7140cc82e1896e 0xa3c1488d290516 0x283c5fc419986fa 0x66453482050a4e))) (q (q (w 0x6661be8291051e 0xdf42a785ab1405 0x12b40cc82d5040e 0x149c64380168cab) (w 0x19561be828b0caa 0x15541b5858f087d 0xdf416a85cb0b56 0x1ae62568199040e)) (q (w 0x6341588c271865 0x175435c89fb01ce 0x172c2d5854f18c6 0x31ec103837d0516) (w 0x1ae6256819905aa 0x1ff20d0c1a11a4d 0x25242b08455042e 0x252603681d28e07))))))) (q (q (q (q (q (q (w 0x21c4400873502fe 0x18e446b89530e06 0x1c0e09c82630c7a 0x21a46b3821712dd) (w 0x2a4a381c7030ff6 0x13641a2850707ea 0x1b8446386c10702 0x5fc2aec4550aba)) (q (w 0x1f7c3f18c8f0e86 0x1f543f287e90fae 0x1084055839f0e06 0x14c402180470212) (w 0x11e1958387161e 0x1f8c647855d0e85 0x1f943f487d70fbe 0x1084055839f0e06))) (q (q (w 0x5d45e380530212 0x68c29880470386 0x14942ea8b0f038a 0xcac2aa83870a9e) (w 0xe6421f81a101ca 0x81c2aa836b038a 0x15cc2d5858f18c6 0xa2c13b85b70b96)) (q (w 0xb5463d820706fa 0x1ae432a84ad0332 0x12b40cc82d50b9e 0x6662f08706808f) (w 0x1e62256c3fb0eb1 0x2ed22aec6650856 0x67c0f246558092 0x55435cc003004a)))) (q (q (q (w 0x25be63787e48e07 0x19ca4c5c00d0029 0x1c32e46739196 0x280e427800d0022) (w 0xe02311c0110c45 0x174a464c1cf1192 0x149424c4a7b9766 0x2a4e22389cc9507)) (q (w 0x220a5b3c33b1105 0x121c4aa4b6b8672 0x2d9c18888231106 0x111c20d86f7132a) (w 0x176c3874bb3876e 0xe45cc4bb58092 0x19125ccc1d1039a 0x2e3c1f046458092))) (q (q (w 0x303e03b81e8978f 0x33fa613c22915ad 0x40c1384c8f816e 0xac2693c24f19af) (w 0x10c5f04d7381fe 0x13dc65b40438096 0xbe41818a3e97c3 0x6346a64a3f85f6)) (q (w 0x14ac4cb4d758596 0xaa627584f10552 0x265e2ed83910f65 0x30026bbc14103cd) (w 0x10bc32b4d798326 0x35f60df8c009af7 0x35fe219842f0cc5 0x28c26bdc4331af5))))) (q (q (q (q (w 0x22126c0c4970672 0x14ec29b83930352 0x9fc13d85f28353 0x21e043821e84ff) (w 0x9ba10fcd0f0b51 0x289c2b848859a56 0x1b0426c422f845e 0x360e2148450944f)) (q (w 0x26746c2c4370ed9 0x12444b4d87856e 0x32e60a18cb89b13 0x362e27b8a271769) (w 0x363610181ff0f29 0x25026c7c4ab08fd 0x1c2c2dd49418946 0x15c44dc83be9b23))) (q (q (w 0x10dc1c787069b27 0x101a6cbc76d1b2b 0x46a269c5bf09a6 0x4c40f04d999af6) (w 0x367621b87069b37 0x17dc5da4d9f872e 0x368e14785b09b43 0xe5c6c14da58b12)) (q (w 0x176c6cf4d838bb6 0x1db42ee8d949b3f 0x36563f980490e4e 0x369e126824b120d) (w 0x2dd20c0c5730301 0xa644fa4da9804a 0x4c460542998092 0x5842d44dab82ea)))) (q (q (q (w 0x36be2158b509b5b 0x2c1a6d8c3c70b05 0x281a583c41b0ae6 0x1244c340db81b6) (w 0x1b7c58385cc930f 0x191438680cf1396 0x16142e64b078092 0x36d610b86449b67)) (q (w 0x32926dbc2bd0bd9 0x32960b8852718c6 0x368a6dcc5df1a7d 0x7f43ca8da38b22) (w 0xe5c3834dbb8402 0x36fe21587069b7b 0x4ec1324dc18092 0x17c45bc80af1066))) (q (q (w 0xa7406a80d102ea 0x198c41c8217130e 0xfe41fa84350c36 0x1c3438388cf1196) (w 0x1e4c41788071402 0x1d2c39383970092 0xb543ca876d0522 0x20dc2f182b705a6)) (q (w 0x307c0404dc3808e 0xfd421a80f50572 0x2c1c065860307f2 0x201c4fa870f0e0e) (w 0x178c0248793105e 0x11c41b83970eda 0x3d66d98839042e 0x17540828b870b9d)))))) (q (q (q (q (q (w 0x1e543a581a301ea 0x34f413b828f0e4e 0x36ec3ed8dc305d2 0x1fcc6ca883d1826) (w 0x180e16a879481eb 0x1c9a583c4c50b69 0x1245c3c5e31b7a 0x3d42118047106e)) (q (w 0x1fcc6ca883d1826 0x307e2298cb681eb 0x11fc241832f0969 0x116e22d847e865f) (w 0x12d629489111395 0x20f26ddc4490835 0x10a42de4d959b2a 0x1240bf85f49b87))) (q (q (w 0x25e602489788beb 0x243441a820d0be9 0x128c23f845309c2 0x1abc09c85850b5e) (w 0x371602487db0e1a 0x36c62af8db10ac5 0x185c6e3c6ed08ae 0x13826e4c5ed0be6)) (q (w 0x1bc4a74dcb88ba 0x15ac0c084989b9b 0x36a0c0c52908ba 0x2241d685ef02fa) (w 0x254c2af85630aee 0x36e32980491402 0x272a0f6c1ed0e4d 0x33c05581090892)))) (q (q (q (w 0xb4c301457780c6 0x128c29b88368c07 0x243c24c897109ea 0x157a329c52908ba) (w 0x1a9c08d84570af2 0x25c603287268237 0x129441b820918c5 0x14245a449cb8946)) (q (w 0x272c41b86030f2a 0x81c63149cb894a 0x128c25289cb106e 0x25c400d894e9397) (w 0x1e4c417880704c6 0x1c43e04dcf8092 0x74c0e681ed1b9a 0x1243c9882f100e))) (q (q (w 0x3d43e087db0fe6 0x2434288845e83db 0x180c3ca820d18f6 0x9dc147829104ba) (w 0x190409c84771b8a 0x371602487db0ba6 0x7446e6c1f50e4d 0x261c6e8c2650aee)) (q (w 0x19046e28839042e 0x28042e988cf11c2 0x178c3ed80490272 0x32ca6e2c047106e) (w 0xb543018dd3897e 0x32dc27a8c7a8c07 0x37562c284530c06 0xc1c18588231539))))) (q (q (q (q (w 0x375e21d85cc953b 0x8cc50882d3097a 0x2a7404f87491172 0x19243608dd50ad2) (w 0x2024418820d053a 0x5fc2c280470092 0x1fcc6ca8dcb106a 0x37523a4c0f50f82)) (q (w 0x20d43a4890d13b6 0x20dc2f180491b96 0x36546e28833008e 0x2fd43f980f50f82) (w 0x23846e886448e93 0x1242f185d30c82 0x128c65949db842e 0x172c36485110352))) (q (q (w 0x15cc04686030bde 0x201c229855f0ac6 0x20dc2f185b70f26 0x2f2a0d4c835008e) (w 0x6a4276849909ea 0x276c0988137038e 0xa74294817502fa 0x233c4a986cf106a)) (q (w 0x280444b85f50c8a 0x20cc3a48839042e 0x1f6c3f980491b8a 0x20dc2f180f50f82) (w 0x6a66ca8bf5008e 0x1240d581770399 0x1bac1f985808c07 0x25c40b085ef0b52)))) (q (q (q (w 0x2a2c131801b1b9e 0xa5c0e981cd03d6 0x1e4c403820f042a 0x155c15b85b70092) (w 0x180c37a883b0bc2 0x272c22d45818272 0x74a22dc557099a 0x5fc322ca070aee)) (q (w 0x9fc354845b106a 0x180c2c0825d04ca 0x1c3447086410d5e 0x20bc41d85e10ba6) (w 0x116e09c80490f26 0x284414782910f29 0x1444229847f0946 0x27c119458189c2))) (q (q (w 0x24342b481290d93 0x160422f851d8a3a 0xdc42f1870d0d5e 0x161463d8db3106e) (w 0x1fcc024845b008e 0x11dc0d482b71b2a 0x3d43e087db0272 0x174c470864488b7)) (q (w 0x298432a45818092 0x20ec2f085d30c82 0x178c59a46458092 0x190c05682828e93) (w 0x1d2425486091732 0x90c09c81d10036 0x195413282770a96 0x238432086cf0c06)))))))))) (q (q (q (q (w 0x20dc2f185d3112e 0x85c322859f008e 0x201c09c845b1072 0x1fcc0248793105e) (w 0x365407a87c10fb6 0x7b2141c1a9056e 0x15ac2b985a902c2 0x83438686f508ba)) (q (w 0x238407a87c1039a 0x7b63f980490ba6 0x172c4a785731b59 0x32dc26e84f50076) (w 0x2d61fd80b488b7 0x116c22c86a70c1a 0x98c00d81ed106a 0x74c0e681eb1516))) (q (q (w 0x20bc4038215052e 0x28044c482b70f26 0x180c38686f50c82 0x20ec2f085d311c2) (w 0x20cc32288390092 0x3d43e081a90506 0x6e6ca87f30fb6 0x1f6c00d8a6104b9)) (q (w 0x20ec2f085d30c82 0x298a00dc7f30092 0x22b426d8cb70076 0x7b602481ab035e) (w 0x141c456857315f5 0x13d41af803b0b96 0x1b2c22c8cb709ba 0x253c2f685f30c2e)))) (q (w 0x96c0c0883503da 0x8341078215052e 0x1243c9882f100e 0x4c441982b70b6e) (w 0xee2ab8133026e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948624),(11,11677450286),(13,9150548933146990788646),(15,284756435538809090376894529542),(20,68915671629080378624761991),(21,122060220809351),(29,18883741299592651419810629795882025275446044448482276336328743),(30,8966176069101918019757),(33,584376614251204040031361687691),(35,16980582641),(36,516155),(44,16616688715103144019930474951534026758),(45,13651113095330943262770),(48,139100570378413),(67,11289920815357093109783),(71,916177787583101432530488442964),(72,130869245464505973024653331),(90,10256934687817966174214),(109,36995687607346961306974541890120417255659078344710),(122,963872587053916246),(137,873790146729820294),(138,873792345753075846),(139,873796743799586950),(140,124804368777350),(141,549957784193497929607120731413282958934050),(142,873791246241448070),(143,873793445264703622),(144,873797843311214726),(151,107214464712872),(158,7261830578286269596016752739024902),(168,71939646596776408078729384),(169,1035923583082487942),(170,1035927981128999046),(174,7302553858654636807934968194465862),(188,2170465435547780508135207559380998),(194,163425616307353245215308726278),(204,66526628151358),(205,1053944579064430763),(206,1053937981860438154),(207,1053944578930204810),(208,4787228084062333391904306187575434),(211,2028392006581302911773276692037642),(212,963872587053187132),(214,2515288693821595292415957181939761),(216,18112759891526742782501742838389424141),(222,1071953480082833547),(224,9187577560622870315190),(229,14429921343),(239,8486502191234592981126),(246,270908146584151625382408273254119118333900428742377478),(249,13577348635934796931113),(270,282280554205729115229634494482),(271,7626810005900735780738608136896568),(279,1094498966614499475),(281,837769598330101906),(282,1089973376620331187),(283,1089971177462849682),(284,1089973376486105234),(288,921139219441970303187357958226),(292,126034796609696959604080660),(307,465521978879489530049099808910),(319,123617129618052973334986786),(321,963872587053326422),(332,38687876996188294187540502),(340,5132034008455146133830219586699419),(349,14020088512500382261301),(364,1062978716488294539),(365,1072111691360620170398830813226),(367,1819488887966711854),(368,75264524642109965081100456),(382,14794739153262386675778),(396,623997044361407791260415721672),(399,100957333674372041076719688),(400,69823878766432928203858114),(403,8781690634858845749382),(404,126457260597382),(407,891425031574052344718489354278),(410,102816686669997),(415,1139544858761240749),(417,1612416766616059942),(420,247615514018863101733507317766),(422,626472924476854024459007885506),(426,119860459298954),(427,128656552321162),(428,128657491845258),(436,1071985919098724522),(446,139104932995256),(458,1657386792527913033),(461,1966289),(462,589330187723269991831885406374),(464,2028466291749516060052333485178886),(465,1080992568866226350),(467,134702725243050),(470,12470404365078758055954),(471,282280555275775397087943393298),(474,623994324130717185555184304282),(479,981902380739747986),(480,1089988771796639890),(481,1089990970819895442),(521,1071984816164249742),(523,202317723697256),(540,2515266406971510306941989988876316),(541,9335079443522806939842),(544,16913244378),(545,3023201),(555,194620672491619),(559,15705358563),(560,16242229475),(561,16242262243),(583,128106460790951),(586,1040453574143041686),(589,8781695141208057757735),(597,2454431560583041301546289728946210),(598,16241336434),(601,13282196222757367775272),(602,8671010163810927861787),(611,1080992019110232232),(612,41875712501565594377366083961204605096),(613,74962256325246109491724454),(617,63145347830456800377835441619514777626),(624,9335174031210683580598),(642,576511335207616526),(643,13429788193594314162220),(652,5111761502068765495178037701197962),(653,1135039063399415980),(654,344407132494868185225873499507691064082614),(655,1135037413930541228),(656,1135039063399170220),(670,163354646046384696539016463816118745096239),(675,1139543212648317098),(686,981864992377716829),(699,7895593805553047101455),(703,999917328803635350),(704,4340752593825596590796133644943383),(705,13724936103172250435636),(715,9150688575525389566132),(716,1117027414004367540),(717,1135041812513849524),(718,1135043461982617780),(745,28992077886),(754,14351864145614343323654),(755,139104597278893),(756,14499438098204019736582),(757,14647012050793696149510),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,4722848401019082522671),(763,3481969),(764,235853834846288),(765,3547451),(766,316950433269082905973854011442),(767,3350793),(769,11142108172536586280998),(770,3514641),(771,3547409),(772,14794739135668052885538),(776,3416349),(777,3514653),(778,14499591248083033849922),(780,3187015),(781,139104933011640),(782,1116972981198831703),(784,2028384577127457100133599765872650),(785,8929251051358054056050),(786,3383599),(789,4722645731887884320782),(791,2596428235151315378489095767769102),(793,118209782169742),(794,3350835),(795,604188189753312003772203622462),(797,2548015),(800,3547447),(806,14020102025498824900637),(808,3350845),(809,500937685872195551511750101697816060149808),(810,11437499272096421175334),(811,14942313105852063088706),(812,124829782197915237795717194),(813,139104597409979),(814,1035908187906162790),(815,1089951383434608754),(816,1080944184179867760),(817,15052993570294320398402),(818,80273610948636),(820,16712007863),(821,55497419007053436558229601451265015874),(822,136901815623856),(823,3383631),(825,2744631),(826,22482518078),(827,3514703),(829,3187027),(830,999917327796723847),(831,1116972981198831736),(832,7932942225440269975638),(833,3449175),(834,3514711),(836,3383643),(837,3416411),(838,76171514199768713148104873),(840,3514715),(842,120960977551514),(843,1053922586415644778),(847,23623245916),(848,125903880405126),(850,16040878255),(853,3383655),(854,72846340961487379959759016),(855,3449191),(856,3481959),(860,589330187723269991831885373575),(862,3383659),(863,2973999),(864,3481963),(867,1058448728514674830),(868,950361788171845811),(870,136355885244595),(872,13651153631026661179442),(873,4722875446808317394992),(874,136355885326525),(876,8486326530506415587462),(877,1135037413930401964),(878,2353044269853599608671035514503206),(879,3449203),(881,1589834447854387250),(887,129204361674891),(889,2535600817008984079946625629782072),(890,3449209),(891,999919527894032538),(893,12322906983029065572432),(894,190770636734478),(896,138554572652590),(897,39549279527957141547062042993867686055),(899,70374918848574),(900,70376328233022),(901,25569525822),(902,28186771518),(903,28455206974),(904,28723642430),(905,94905288935628472513347613),(909,837771247530205330),(910,100067235586064),(914,126457260597391),(927,98967590600728),(944,1026919683100868776),(945,9335151512113303224497),(949,56523739179593322934091839),(960,1067475172176052429),(961,1504320483377725520),(963,819735405792378934),(965,837749804301860922),(967,23287824446),(968,4722848418613416312894),(970,963869287847886934),(972,981864992377716826),(974,8892402621749313249456),(975,8486331036855090684078),(977,70729097265498520043225259),(979,1035943925054292115),(981,8633918497494601515146),(983,1053958323832209555),(985,38690238422652148112670768),(987,1135006073687965820),(988,16175055023),(989,12483674158),(991,12348530737),(994,68916963058805820916039834),(1004,7158165463545855164550),(1033,1504313883556110423),(1041,133605831188693),(1073,1135043461781430389),(1089,133605361377478),(1090,68915671629080378624770214),(1091,183626025746502),(1092,196819561537603),(1093,122060220809287),(1094,1040432130981970062),(1095,2941231),(1096,16644882534),(1097,7932883658303880609855),(1098,16644964464),(1099,27717009470),(1100,23690477630),(1101,131956831207505),(1102,38689869460746876463071270),(1103,24764219454),(1104,4722875446807511941168),(1105,91277699689437103546294314),(1106,3023151),(1107,131956025983069),(1108,20871905342),(1109,130857723322563),(1110,91277847263391892245962766),(1111,14362288214),(1112,1753209),(1113,8965991420966902775942),(1114,1135043461982617785),(1115,9187478466036227449016),(1116,837771247731761298),(1117,139104596893867),(1118,75264524651118265860980930),(1119,1139547611231568050),(1120,13023977845517972111420),(1121,963850593868234838),(1122,3514721),(1123,3481935),(1124,24181246789665060838260750),(1125,3449143),(1126,2892123),(1127,3416379),(1128,3121499),(1129,1134987379708313724),(1130,2028448957264014187371642338213922),(1131,3481903),(1132,38690090731581227435180057),(1133,122060556427459),(1134,16980418780),(1135,38689426536200734446575630),(1136,3547439),(1137,1139531664621740211),(1138,3416445),(1139,1121529910227468455),(1140,7896057741189812011054),(1141,1135006074023149614),(1142,14315123807345938333762),(1143,16980418748),(1144,8523395679380871463062),(1145,102816686686381),(1146,16309330098),(1147,139100771729562),(1148,999919526350078094),(1149,67103315912804819283296390),(1150,102814740168794),(1151,8781708627814328426662),(1152,999895334879674507),(1153,999901933358727307),(1154,122060220686486),(1155,132503769120943),(1156,2580791),(1157,18136064257745605194104854),(1158,1139547611231699122),(1159,1094504467595583658),(1160,1949915),(1161,194069171585038),(1162,9298280537558256320614),(1163,9187528005075795230806),(1164,1135004421198839854),(1165,139104933011688),(1166,136351656714294),(1167,8929260079443331440723),(1168,130857387450534),(1169,783706608773414958),(1170,136354877939814),(1171,16309330130),(1172,1071959527463968907),(1173,614091106047893552814687125672),(1174,1071957328373555342),(1175,16644964481),(1176,102816619602090),(1177,16711983288),(1178,2040037),(1179,136353804566574),(1180,1071985917487980717),(1181,136351858475181),(1182,1418697662014439474),(1183,299616552599050415966396022834),(1184,1085498363892047977),(1185,623994626362167563072124059817),(1186,8486484158686758821927),(1187,20106926480521241346459497879342301232),(1188,11142112669538808283153),(1189,102816753819802),(1190,153521491862228812826698629134),(1191,16616688732438838669006218255830958086),(1192,2028404384168011861222355525255174),(1193,3416435),(1194,8597218688323167076546),(1195,34760417784597621097512998),(1196,14020376746725965987948),(1197,284744949599716521441556217878),(1198,16912195675),(1199,153522700935622380045549748238),(1200,138553297887436),(1201,9297996783847455719596),(1202,76171218804135863852040361),(1203,1135039609732268201),(1204,9150422825756194070571),(1205,999920078253867195),(1206,1071985919098314891),(1207,100953939833753197487767566),(1209,61484137663793644405439341881795108962),(1210,139102985822269),(1211,13577380161131920097297),(1212,18136064262251954405949466),(1213,1139543212648267957),(1214,8191345281055680061587),(1215,139100771729578),(1216,139104060407989),(1217,1071960626908471438),(1218,1071952929991499918),(1219,11585073225236054728730),(1220,3416427),(1221,68915413320611903080284176),(1222,963836846482595895),(1223,132503769112745),(1224,3357667750071486357530),(1225,1085497268072218825),(1226,122060489121946),(1227,4612194984013313998865),(1228,139104597278907),(1229,13577871088677286715472),(1230,14020088508102268911676),(1231,999890936833097863),(1232,1094495120404332698),(1233,13577366650333239574576),(1234,120410952851598),(1235,614091105974102072920221810888),(1236,153521189446297461233054695446),(1237,1103514961828012178),(1238,103366643851411),(1239,2744635),(1240,9187041560790433497168),(1241,16711614569),(1242,9187577558973267345608),(1243,136901547139241),(1244,133605831123122),(1245,8670969634171382874251),(1246,16175128798),(1247,1135044011537268948),(1248,1094477526070509718),(1249,136905573728361),(1250,1094477526070542490),(1251,102815948423322),(1252,1139547611231781084),(1254,1094496769940316310),(1255,9335110969269954388122),(1256,76171219038350535755956428),(1257,16712106153),(1258,1094498968359362743),(1259,101167352160403),(1260,4722780864068645797914),(1262,562999986703908926),(1263,1071983718934585510),(1264,8634076146574324023500),(1265,1094478076094898330),(1266,120409141239986),(1267,1085498367919587497),(1268,13356005721448725102666),(1269,9187564047074940551344),(1270,73450729886136926427529384),(1271,1135035757280059467),(1272,1121523863249158325),(1273,9335124487216131956941),(1274,4722645736836559159318),(1275,194069171617862),(1276,9187573052624927908041),(1277,120409141239978),(1278,8966176068551893532811),(1279,9335151511563212128460),(1280,27918336062),(1281,1035926881885814886),(1282,4722929496601989447742),(1283,4722645738485490991130),(1284,8486502191235264479426),(1285,117659959410751),(1286,1121529914053157077),(1287,132507124932784),(1288,1139547611231748280),(1289,8929061902373466046630),(1290,136904768413865),(1291,8486331036855090659496),(1292,1026919682966675591),(1293,16913219677),(1294,62129655578716),(1295,8191322751511597211786),(1296,16175161566),(1297,13208413754460270772294),(1298,100617260703910),(1299,1914089222441812010),(1300,1121527164602957993),(1301,1121529913046130869),(1302,15772475614),(1303,1089987120784113843),(1304,71939646596776410226426050),(1305,4722645739035850784794),(1306,136905574195431),(1307,136901479940246),(1308,1135029165982171229),(1309,5111783787408652626005323712725159),(1310,63143380714055553733092859272174993468),(1311,138555110088899),(1312,563009332418404381),(1313,8670969634171383144587),(1314,102266258841655),(1315,13208386729564038815814),(1316,121504625459262),(1317,12349472829),(1318,128105722544297),(1319,1504258906229702730),(1320,1504264404861640778),(1321,1121528814205984976),(1322,1612380482799722594),(1323,136903493353653),(1324,4612194984016132833342),(1325,67102541131552519649050758),(1326,183631797157902),(1327,16712106167),(1328,1117010361103884343),(1330,4722848418062922137614),(1331,1053937981860438159),(1332,810743601982406702),(1333,122060220588103),(1334,8191336255710456561799),(1335,133603012305043),(1336,139104060407995),(1337,999920078252826651),(1338,1504258905759424519),(1339,1139547611030405333),(1340,16175194339),(1341,4722645732437975711782),(1342,2535600816706752625042968336105510),(1343,4722929496600915460156),(1344,73146911988722732079726738),(1345,1085495069049110694),(1346,233651187531790),(1347,824254399454986286),(1348,76171182144862937690120394),(1350,71938244396500788295458962),(1351,1666466560019808338),(1352,13318846477486608433158),(1353,133605361377430),(1354,999920078253801659),(1355,999920078253678667),(1356,846779546028163211),(1357,2535581007851665260734022372622370),(1359,616566986126441793166385938626),(1360,122060220317779),(1361,8892402629447505019053),(1362,12214804534),(1363,1612345848116297815),(1364,76473265980763713637466300),(1365,9335169527061703000269),(1366,999917328870326343),(1367,1139544861915447469),(1368,8781713157805590683853),(1369,131953543487662),(1370,1949911),(1371,16175128791),(1372,16175161559),(1373,113652604392412726822567977),(1374,114852675792886373922201692),(1375,122060219768903),(1376,104580274719358654180048967),(1377,1585337445162647569),(1378,8929224050653896802502),(1379,1085494518957662409),(1380,11677933614),(1381,16644423726),(1382,1135044011537342665),(1383,1085498367919333552),(1384,13208337187768711651403),(1385,73450951463264434129682626),(1386,1139544311555875029),(1387,1139544311555596466),(1388,183624683593798),(1389,8892402629997261062344),(1390,1135041812513849533),(1391,16175128795),(1392,1085496717980950733),(1393,15973703895),(1394,4103505916690493054526937070523963172245274690),(1395,1630361895557636173),(1396,114852565094406983399596124),(1397,8670969634721742667915),(1398,7158160953349493571718),(1399,139100771664026),(1400,1040453574142902407),(1401,1089975025887764626),(1402,73146911988722182323912850),(1403,8929066404872709161106),(1404,73148203431966121018425546),(1406,70729097265498520244568235),(1407,9298240007917838819515),(1408,129205167038618),(1409,1139544311153000629),(1410,4612231017210392854588),(1411,1121530461124231337),(1412,70730351792736861997449354),(1413,1094477526137757862),(1414,8929061901822569136274),(1415,102266795712559),(1416,127008492937351),(1417,1089998115900416135),(1418,9298280542511964815540),(1419,121510666272969),(1420,1139539913106481325),(1421,1139547609687875765),(1422,8929070911221921120426),(1423,5132056293491953151427970235547828),(1424,1090000867967975594),(1425,73148203431966121018425419),(1426,4722888963654916128830),(1427,1094496769671618707),(1428,1121529913046393045),(1429,15772475607),(1430,136904701305001),(1431,1121528814340243625),(1432,1139547611097555113),(1433,1094496769671348371),(1434,1657395039200673840),(1435,851282596369686674),(1436,132506990731433),(1437,1094477525197996179),(1438,3039575),(1439,626472622208523650349258932396),(1440,93694961032856553415557145),(1441,101167352037427),(1442,139104932528309),(1443,1080963977804906559),(1444,1139544312226742453),(1445,2974031),(1446,1504246260704862225),(1447,16712007849),(1448,12765561280206010277917),(1449,78624343506991),(1450,1058448728716075162),(1451,114852675792881974466011165),(1452,1558304301117038618),(1453,193522637176849),(1454,134704335896755),(1455,2535600816102142132265419658395682),(1456,1058448728715903115),(1457,999919527894007995),(1458,102816485294234),(1459,1094502817254269129),(1460,12214476854),(1461,1094495120404390089),(1462,1058449279075868826),(1463,999920078253801619),(1464,8781708649257623699594),(1465,1094478076094660755),(1466,1049465169229701254),(1467,1121529913046163637),(1468,1040428282691272873),(1469,851283146125410358),(1470,103366643761299),(1471,6125881966531734112003490744246286),(1472,626466576841461225469494444186),(1473,11142585555746422120462),(1474,15680799886141133815856),(1475,963832448838975550),(1476,9335169526511208620205),(1477,15975159617400802197518),(1478,14027415752),(1479,873796744135131270),(1480,8966135548799832473746),(1481,114852675792886373519163437),(1482,1094498968963571890),(1483,1094498968963571893),(1485,73450582456316567458594962),(1486,8929066404873044705419),(1487,1040432681274695830),(1488,71938244391981243870298246),(1489,981902926401323098),(1490,69518621698681120282239015),(1491,4908912632723615355678769680810151),(1492,599232499111764944048062873734),(1493,1139544860774793404),(1494,837731656990597167),(1495,15369437304),(1496,1878064824006098994),(1497,8966167083895043580058),(1498,233104854622267),(1499,1139540460714762419),(1500,29922832695026112912244742),(1501,132503702012077),(1502,1049460773398061206),(1503,16712106173),(1504,134706416558269),(1505,68915929865480813361356946),(1506,626472622097820655264481108122),(1507,67103316034426200692703366),(1508,8781690634856295686279),(1510,120410684416142),(1511,100615448510550),(1512,4908892835657731691631724427624587),(1513,117659959222411),(1514,8191178612130775646294),(1515,8781713157805590659276),(1516,873799495061913738),(1517,9187564047074940698790),(1518,9297996783847455662247),(1519,76170812975766242443280558),(1520,109412398870107956040917039),(1521,114852675792886373922201660),(1522,1504258906229702670),(1523,842274297401966763),(1524,579413066993516285054074077322),(1525,1085496717980573866),(1526,6863008549519725232191),(1527,120409074057386),(1528,1612345848116207654),(1529,981886985562701887),(1530,16644751446),(1531,3394610781114079592462),(1532,71939498793112749145948328),(1533,72241435275770306198257839),(1534,837768498281513018),(1535,103366643761291),(1536,71938244450550581296488618),(1537,71938244450550581296488621),(1538,133055739748507),(1539,9335169523209788121261),(1540,76171477315281164759933111),(1541,1085464278964977830),(1542,76171219038350535755694252),(1543,1071952929991475335),(1544,3948013093976497405969),(1545,2031830),(1546,576511334804496398),(1547,122057536135311),(1548,8966189605742343676070),(1549,102816753819818),(1550,1071958427885191337),(1551,13356465085861937504303),(1552,76473487157030168680571050),(1553,995415378779332754),(1554,8634076146023963771018),(1555,1139544311555645621),(1556,76473561178222231981219978),(1557,3948013093976497332238),(1558,1139539913509036205),(1559,8781492448434943377550),(1560,999919527356743773),(1561,73146948904731627220058258),(1562,15772401839),(1563,963870387493060671),(1564,1058473471284658342),(1565,1053927533948952634),(1566,58639654561363699512197254),(1567,14429610126),(1568,76473598022154291630325941),(1569,9003105614084372316335),(1570,1745105),(1571,136351924568089),(1572,16644522042),(1573,73148203422956722135941266),(1574,74961998034795331998515350),(1575,2031644),(1576,16644784218),(1577,14430126230),(1578,102260823253050),(1579,15503966383),(1580,14362812599),(1581,6863008546769201127487),(1582,999917325984645255),(1583,1504258906229432337),(1584,227054520451086),(1585,1139543212648366256),(1586,136351656099865),(1587,122060220809371),(1588,224308023312483),(1589,282281160255261575416230772770),(1590,1504261105521393734),(1591,1504261105521393678),(1592,96217066496016),(1593,8670987648018593210506),(1594,999917326521548935),(1595,134702792351920),(1596,986406528444915883),(1597,1139547611231781052),(1598,15704465514),(1599,16644915306),(1600,12214526006),(1601,1116995524140335277),(1602,136355146186777),(1603,101717040807999),(1604,131407076417707),(1605,8486321992267675230262),(1606,981884786002575423),(1607,7158165463547801428106),(1608,9335151511563211866284),(1609,136351119163417),(1610,626471413208682846405227020459),(1611,878300895263449260),(1612,8781708649256550097071),(1613,1103483076057931942),(1614,9298276039463032750258),(1615,1071953480082710663),(1616,552179897212756986745675104394),(1617,1121528814205984944),(1618,76473450259040070633119913),(1619,111225898316026438285582384),(1620,139100771778736),(1621,74962293209714411527602344),(1622,70729060363004822636822699),(1623,1139547607473193129),(1624,1139544862318485692),(1626,599232500440088165886258208968),(1627,13355929156955920621615),(1628,9187550532427431927977),(1629,1121499123834814637),(1630,16913465473),(1631,136901480038566),(1632,1949851),(1633,15571009720),(1634,75263823593755579981947030),(1635,67102135172563114608607318),(1636,15704342615),(1637,16241279063),(1638,15906513096),(1639,589330189235921020824535269543),(1640,15503909039),(1641,13208386729564038815782),(1642,1116996073896149165),(1643,122607896027314),(1644,139100503318704),(1645,16912449617),(1646,663580),(1647,71939831077705953421156518),(1648,1949839),(1649,103366375415984),(1650,589328374408359071930310295720),(1651,1094498966211616915),(1652,130857656164570),(1653,833266548055834670),(1654,599232499111751435999570624679),(1655,1135033558256771143),(1656,101167351849095),(1657,1966161),(1658,8412544060559849750675),(1659,9298276032309361516649),(1660,71939794188743396533059756),(1661,1121530463808970936),(1662,9187577559522485928113),(1663,7158165463547801387146),(1664,9187523484988258820246),(1665,76171182144862937689718954),(1666,39549157744366023161490262293113553030),(1667,8781677098768713244814),(1668,8486529193589360418918),(1669,1116991675178483832),(1670,878302542450212950),(1671,9298249001915302977622),(1672,968374537145204799),(1673,1103503968926605462),(1674,71939498833651193173369000),(1675,1121528810917257389),(1676,846779546229465235),(1677,8633918500243850543278),(1678,1139543212648267963),(1679,5111781311830583937523975525310631),(1680,13651113095330339184727),(1681,76473708765689468830515373),(1682,76171477310752275358351477),(1683,1103504516601798837),(1684,124806650757288),(1685,8412557571359201657000),(1686,564559297457987292910505246854),(1687,102816686661805),(1688,1135041812513841332),(1689,9298249016208954138736),(1690,1117012562744901725),(1691,589328374445270578324596711591),(1692,6899911046516270555303),(1693,103366442475689),(1694,136901815558313),(1695,113643749955257346237980728),(1696,8670843516337842946223),(1697,1099011914909573335),(1698,1094496769940316295),(1699,1585329197415915537),(1700,1089995916675719335),(1701,15680295474736128458800),(1702,1094478076094898346),(1703,1094477526137757831),(1704,9335169527061367193780),(1705,8154424767462272884882),(1706,5132063722038993922395282962063532),(1707,139104932765880),(1708,9298262511619103187123),(1709,626472622208523650349258932401),(1710,76171182144862937689759914),(1711,69823878640316744065187990),(1712,136905372393641),(1713,1058472918575866025),(1714,16711999657),(1715,93695994050526330485137430),(1716,1139513522210095258),(1717,1094495120404078731),(1718,1053941280395296874),(1719,68915929865476964667949194),(1720,76171292586608009307111596),(1721,122608164495538),(1722,1094477526070567051),(1723,8781442908838773768327),(1724,71939757110586773737963695),(1725,14942425704639981224002),(1726,589331094712832148128977494186),(1727,15053106169082238533698),(1728,71939646596776410226499778),(1729,1585335795895197713),(1730,117656133541974),(1731,114855848921102375919116374),(1732,27717009467),(1733,4612194984015730008106),(1734,8892294512816187367510),(1735,487304456093550977346198510397108112375842),(1736,4722929496601989201980),(1737,8966135553199758000274),(1738,138552827920470),(1739,7895782993025240121361),(1740,2535548816574497813501294384840738),(1741,792729753094307879),(1742,576529477149376541),(1743,563012079989268497),(1744,202868284858427),(1745,16980582581),(1746,16712097973),(1747,132503299317935),(1748,1049465169229701263),(1749,1085464278963937319),(1751,1558295504352665629),(1752,921139219441970303187357696050),(1753,1139547611231649980),(1754,4722884429816101527578),(1755,960671695881713977011655163933),(1756,13872496542763753201720),(1757,120960977617050),(1758,576522880884916241),(1759,576510785451704349),(1760,576510785451679773),(1761,14020102025498824761404),(1763,67798133153083089578344858618671038514),(1764,4125806661722910743014263376384913609589063714),(1765,9335174031210683621558),(1766,963832448436019247),(1769,9187577554025263235241),(1770,492770909187807293051647513219397157609519),(1771,76473561128674390548431036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576964,get4 s2576964 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576964 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c2d485330a0d 0xfc2e585f10ae6 0x32dc26e84f506be 0x3543b6403f8b6e) (w 0x17c4634803e8303 0x15dc04288ad03da 0x1243c9880704be 0xb1a01fc2b70302)) (q (w 0xfa0f6c64f01a2 0x281c25a8835131a 0x238450089891066 0x1c3437a85d30c82) (w 0x20d201fc5570092 0x5d40bf81c70ca6 0x2624419803b007e 0x1bd42e988e11402))) (q (q (w 0x12444b86cf0e1a 0x2d201dc1370262 0x359c04280010c16 0x174c3208793100e) (w 0x6044c680490bc2 0x85c02485e1140e 0x15e42f940019072 0x22422b85610d52)) (q (w 0x28044a9811b01b6 0x29844fa403f8092 0x5dc08d85ef007e 0x85c000817f02fa) (w 0x4dc099803b1072 0x178450089530036 0x1e4c41788071076 0x1f043ed87f30092)))) (q (q (q (w 0xa0c0d48d9501ea 0x24346ea88348003 0x83410b88391b96 0x375428e401b8fb6) (w 0x31ec6d9883506e2 0x1f043f98dcb0b0a 0x11c0d482b701ea 0xa0c41980011b2a)) (q (w 0xfe3548dc68077 0x17cc0af81631669 0x90c2c0817f007e 0x20bc301825d04ca) (w 0x238450089530f26 0x225c36785d30c82 0x73a01fc5e30092 0x21602485771b9a))) (q (q (w 0x20bc2f982bd0ed9 0xccc25940b58f26 0x6ac0d785390a6e 0x18240f68bb881b7) (w 0x1bb46d8818101b6 0xa6412180b50d76 0x1e4c4178a07010a 0x20dc2cf85b70fb6)) (q (w 0x174c4708953008e 0x262400d88970d9e 0x21641980491402 0x17c412180891acd) (w 0x157c2b084570d52 0x5f40bb8dc9048e 0x4dc099808502fe 0x6c01d8839007e))))) (q (q (q (q (w 0x174c4c489530c82 0x1e4c41788071402 0x16dc3ed87f30092 0xa0c2cf88330352) (w 0x20dc2f180f50f82 0x66ca8001008e 0x142400dc5230aa1 0x30e4231849c8077)) (q (w 0x185434383fc807f 0x154c28b88bc810b 0x2e0c13940b58aa2 0x3d60bf829c81b7) (w 0xa8414e808b0439 0x327c5c7408b8092 0x52c5cf826f037a 0x58e22a8d8a82bf))) (q (q (w 0x5f62d8824f1475 0x32920c0c2510b95 0x94c0c041a98406 0x6be0de8ca08303) (w 0xd520e3c4550ac5 0x1b41c041ed85b2 0x91e1128ad6843b 0x243a129c06d0e4d)) (q (w 0x262426e425b836a 0x94413742839402 0x4fc5094297849a 0x12dc1028a168533) (w 0x61c60642c78516 0x1c0068c3c8667 0xd7e695812f0022 0x16ca1fec3a513b1)))) (q (q (q (w 0x328a22cc311098a 0x1cda22dc1bf0372 0x1df224ecb5b07da 0xfb444044b387da) (w 0x127624e84b3086e 0x12ce19a81b3138d 0x29fa25ac4290e0d 0x346b745078852)) (q (w 0x11cc2e54517825e 0x14ce493885a8a3b 0x188a2a5c7a3055d 0x10d446a457790b6) (w 0x160603687348af3 0x9ba301ccf30e0d 0x1826003800d0226 0xc34187843f11b9))) (q (q (w 0x18361c686d28c17 0x10c621a84310cc5 0x179230bc42308a1 0xde42038403011a) (w 0x328a037c07100de 0x51c5094071999a 0x188e6a48a1286f3 0x19dc6d783d70705)) (q (w 0x190e313862d0d16 0x125a322c4b70b65 0x152a327c2fb05ea 0x34ac50b46538452) (w 0x346958d688d0f 0x1c008898a8d53 0x1b2e12787608d77 0x16cc30d816b1425)))))) (q (q (q (q (q (w 0x18263b086088e93 0xca23d1c96910e5 0x35642d848bd8006 0x17a62f48600921f) (w 0x3762f5860f01b9 0x17545b845eb811a 0x183e33b8c5e8c03 0x7e203801f0809)) (q (w 0xac24b4c13917e1 0x34a430049718452 0x18062248517001a 0x3400380110cc9) (w 0x1c00886609317 0xe942b1498d801a 0x207446a49cb842e 0x30324ecc7a910aa))) (q (q (w 0x21124edc54f037e 0x33e2530c8750852 0x298e2ea84ed036a 0x15a42b5809f1171) (w 0x15a4364856a94ff 0x182667a86089517 0x255e18b845512ad 0x116254ec4c50621)) (q (w 0x16242d74afb94ee 0xd0e1a185b2966b 0x145a468c8d10b71 0x2dc60b78b5b8366) (w 0x1d825c1c13919a5 0xb344778b3f0412 0x2e7e16a8d229733 0xac415a82cb0a2d)))) (q (q (q (w 0x1c9c6cb883c9797 0x21bc023887297e3 0x34fc4394c3990ea 0x200a61ec86510de) (w 0x31a63fd87ff1a7e 0x34a264fc2071a51 0x1cca650c2d505a6 0xb4c6484ca58a76)) (q (w 0x1d846c94cb38252 0x352612a856a999b 0x177443d4d59849a 0x5fc4374d6f8bc6) (w 0x4bc3044d958ffe 0x185e30b85ce8c13 0x257a6cbc16704e5 0x2eb43ff495f82fe))) (q (q (w 0x36b621b869e975b 0x1db441e8d9f0e4d 0xbdc1a9811c9b3f 0x371e22a8cb69b8b) (w 0x33326e7c20705d1 0x284a666c0111a52 0x37460a384bf1422 0x185a4c6c8571319)) (q (w 0x1c5230bc1bb19e6 0xe3c39b8dd587f6 0x7ac06d4dd988a2 0x19b206dc2e90206) (w 0x304c145837d0c2e 0x1e521bec44b05aa 0x22641be873f07de 0x11c609437d8896))))) (q (q (q (q (w 0xb4c6718ab30c2f 0x112c0e2837d1133 0x376e2258c5886fb 0x37763f983ef0e89) (w 0x112c6ed80ff0966 0x145c4bf4ddf8092 0x378e4778d2b1bc3 0x1246ef8bfd059a)) (q (w 0x226622581c51132 0xa2417481031b2d 0xb343a48c129b2f 0xdf409282891b2e) (w 0xb346ee437d8896 0xdf402488991b2e 0x1cb435d437d8896 0x1d741fd88808d77))) (q (q (w 0x111c6c2883c9133 0x10dc3be4ddf9436 0xb1c12786089bcb 0x297c3348933040e) (w 0x89422e8a16858f 0x10dc3bc4de79456 0x10a444c4de990f6 0xfbc41e4deb9bb2)) (q (w 0x37944404ded8eba 0x1cec6d687569bcb 0x20dc6ef869e9b5b 0x377e6f68dad07de) (w 0x22526f7c16f0cd1 0x297a6f8c451071a 0x37ce15b85bd0ae6 0x37ca6fac3ef0ea5)))) (q (q (q (w 0x37b4163866d0e16 0xa2c2248a1b0896 0x1ca2163c44b1826 0x7d40e84df380da) (w 0x37ce42387291be6 0x7ac0368cf31949 0x16f415b866d01b6 0x1a6c47085f711ca)) (q (w 0x377c2b986a30d3a 0x330c6f68a5f0946 0xb1c2248a1b0896 0x12cc6af40db8516) (w 0x304a163c10301fe 0x36e06d8ca58896 0x9cc138822d1475 0x4946b08103058e))) (q (q (w 0x304c6efc289024e 0x48c6cb82d71bef 0x36e22580db024a 0x1fca14bc2971425) (w 0x1246ee47f387de 0x36e06d844b1bf3 0x9cc259802902a5 0x24cc08180ff058e)) (q (w 0x304c0e280db0516 0x49416b40298896 0x365c2258df70246 0x33ca014c37d0052) (w 0x2ebc3b040db840e 0xdf63b0890c858f 0xf25cfc129173d 0x4943114df78596))))))) (q (q (q (q (q (q (w 0xc2c1e889e08c47 0x2d7452f48b5916a 0xa2c4de8a171bf7 0x37fe24686689bfb) (w 0x37f42978dfb197e 0x122c1ee4dfb8bae 0x37ac6284dfd8cd2 0xa143b08d709c03)) (q (w 0x5ac5ae85ae9c07 0x3816138827307c2 0x347e0928d1f1449 0x117a6b8c2851ae1) (w 0xa2c6048e078926 0x382611682711382 0x21d2705c38f0e69 0x21e2706c80502fe))) (q (q (w 0x21ac43987a302c6 0x58e401888110fa 0x1e9c586802d1751 0x383e1f083e51753) (w 0x371a1bcc12506f1 0x1cd439c872109ee 0x1a1a6e3c7310e66 0x384614589331a2e)) (q (w 0x4bc3ca867d02a5 0x285c5dd82730442 0x346e1108d1a8cfb 0x331a6ffcdff0bad) (w 0xacc115818d15e2 0xc1c58a4af18562 0x285c1108669098e 0xe3c6304b158516)))) (q (q (q (w 0xb546e74c618d32 0x15542bf8aa8998f 0x1b622bfc515040e 0x15fa36cc761000e) (w 0x29e412386d905aa 0x14940238c4d120a 0x1c696457f8bae 0x238a626c00d025e)) (q (w 0xcfc64848e385a6 0x2abe16a8aae867f 0x165e16a85110b2e 0x1644509816b174d) (w 0x1fd25d3c6690b62 0x344c2cc4d2d98aa 0xa246a781149a27 0x275428b82f90f4e))) (q (q (w 0x14bc6fb84e9048e 0x8b4158804f11de 0x34aa6a7c2cd1a9a 0x32a4138827302ce) (w 0x1b626e7c2cd11de 0x12ec6064df78512 0x385609182091c27 0x302270bcd611c21)) (q (w 0x82a70cc03d08be 0x5fc53d4e1b8376 0x387e25b86689c3b 0x388655982550cd9) (w 0x21e46f28dbd0e6d 0x7d444f89769b7b 0x24cc51d8a12913f 0xe5c0fa853a9c47))))) (q (q (q (q (w 0x33b45094e25894a 0x17d43984ced942e 0x17d44324e278e42 0x34cc02d4e298ff6) (w 0x2f8a715c87710de 0x21b443488650aea 0x13dc5024be390ce 0x346c2498c9c9c5b)) (q (w 0x28b41168b0b0bae 0x51c0b784989c5f 0x1a6424e8bf09c63 0x1dcc4c5449d912e) (w 0xd3c5448af89317 0x2eec3434a898616 0x14ba343c2cd11de 0xa44de4af99642))) (q (q (w 0x3046fd83e09c67 0x389c3078bf09c6b 0x83471a87111c52 0xb1c103866d056e) (w 0x28845ef82250b3e 0x183e71981c50052 0xc67880ed17a9 0xf8413983b702a6)) (q (w 0x54e53783d50182 0x38cc0e2860f093a 0x48c4b2449d8052 0x71471a87f28c1f) (w 0x89430780491442 0x311c0e2802917be 0x183c24e80490e8a 0x7147198bdf044a)))) (q (q (q (w 0x93c0148cfc893b 0x259c676824d05d2 0x313a307c1c517be 0x1a646ec8899086e) (w 0x12462447f3912e 0x183c537c7f312cb 0x20da24ece33093a 0x14ec307c75707de)) (q (w 0x16f415b82e903d6 0x1a7434d85f711ca 0x2d7407d8a3908a2 0x128c246826f04e6) (w 0x15cc0148ded1986 0x12346fd8dfc891b 0x28b42eb8cf30b62 0x71424e80291aca))) (q (q (w 0x1c5c1cb8778891b 0x2d764ce88468b7b 0x9ca5eaccc91069 0x123460980c1092a) (w 0x38140a9448d8052 0xfbc6d644958182 0x37b444b8bf10d32 0xa42468495093a)) (q (w 0x123424a8df9038a 0x9ca24ac029038a 0x894060815317ba 0xa424a8c1317be) (w 0x1db20a9c1c5091a 0x175a24ac73b07de 0xba25eec5290052 0x388c5ef8ab3049a)))))) (q (q (q (q (q (w 0xfec712871497bf 0x36f444888950bee 0x7145ee8bdf0e1e 0x25925eec153093a) (w 0x17dc29d84a30cd2 0xe5c0fa8d470d3a 0x1c843b387ff086e 0x371a5f8c049100a)) (q (w 0x22542fb86c11c4a 0x2f7c0b1870f1122 0x54c5f88bdd091a 0x2f620a9c1c5093a) (w 0x350a0b1c7d9029e 0x29ba246c3b7116a 0x380a0a9c1530516 0xa241458a3f023e))) (q (q (w 0x239c65f449d8d42 0x29e464e828b1a2e 0x8b42eb8a211a36 0x29be4de8e16916b) (w 0x35125ecc06d0e6d 0x3046884bdd888e 0x2ece2388bb297bf 0xa8214fc049053d)) (q (w 0x12415142a18092 0xa76024829c8547 0x1c4a16fc04905bd 0x3c68647138092) (w 0x22b602488ac97e3 0x1a02623c84f1a11 0x11c5cf468187aa 0x165e0948596973f)))) (q (q (q (w 0x3462664c2871a01 0x17743264d01812e 0x57e296815e8c9b 0x6ba653c5df194d) (w 0x177c71241af8baa 0x24ae507892a9a13 0x1882686c1291a45 0x4340d34621821a)) (q (w 0x333e3528cce834f 0x237a3a4c28d0e91 0xa346e848df85ba 0x281e0248a069a23) (w 0x2d24a7c10f129d 0x177428340b58256 0x28ce0248a328a0f 0x28ea61dc0491875))) (q (q (w 0x24cc0be4a3b9266 0x2fc60098bf082fb 0x370a68bc0491acd 0x12407a4d198bba) (w 0x18362f1860c81eb 0x3442691c1250e91 0xa1469c4d11824a 0x1ece2ed87b29a73)) (q (w 0x2a22154c50f0551 0xe3c1c04a8995c2 0x35161c78be495c3 0x13b415784730ec1) (w 0x29bc6094d679262 0x36b60e2802902a6 0x36f61b8836b0aa9 0x370e1d8841d088a))))) (q (q (q (q (w 0xf0c36d8c450aa9 0x4740268dc31896 0x8240b58c3b0d02 0x9cc33e83e1028a) (w 0x2f7c0e5822b1776 0x3045378e330fe6 0x71445a83d517e2 0x54c0148dad1442)) (q (w 0x19f64fe852e828b 0xac416588e71615 0x322464e46db845a 0xb242eb86db1c5e) (w 0x9c407d82b1056a 0x3ec70446db845a 0xb8c2eb803d0562 0xf611686db1ae2))) (q (q (w 0x1b6e6b28dff1109 0x26546e28bd10fb1 0x239451e8dec910b 0x221450d84510d36) (w 0x2dc297893519e6 0x19b413982b7017a 0x2c546f7816b098a 0x175c33484b30db6)) (q (w 0x54c0a2803d126a 0x1932262c1c50052 0x1edc692898b09ee 0x304a326cd6d131a) (w 0x2f457644c5898a 0x21e471588668cd3 0xf341858b088db7 0x1e21e0cc250782)))) (q (q (q (w 0x304a442c0050016 0xf4138827302fa 0x5140a980fb0052 0x304a01ec4c5038a) (w 0x3ec01e82731bfe 0x1cc201ec029098a 0x14ec29b839709ee 0xf662c803c898b)) (q (w 0xe8a45ac00d02c5 0x9cc4e3864d028e 0x12c110869b11ca 0x9c41158cf10226) (w 0xf545f880c104e6 0x30c470041478c66 0x44c02681471be2 0xf545f8863319e2))) (q (q (w 0x304138822b04e6 0x3f462e8680828f 0x107462548e78182 0x2c04590852106e2) (w 0x44c025804d028e 0x18cc1ea8bf119e2 0x9cc138822b11ce 0x37fc51d404b8182)) (q (w 0x9c413982210096 0x2bc4297404b8182 0xf5415985d714ce 0x1fca026c6330182) (w 0x71402581cb0516 0xf40a281530052 0x53c06f849c8097 0xb2c6ba8e190562)))))))) (q (q (q (q (q (q (q (w 0x27041388d710516 0xf4060804b045a 0x138c2eb403d82a6 0x8845cc8d510097) (w 0xa457782b10366 0xaba0a2c03d059a 0x35440dd819d1732 0x1c5a0a3c2cd1a36)) (q (w 0x373a0a9c7290856 0x3ec0718147180e 0xf465481c5028a 0x12cc4db8516828b) (w 0x32a416688ef15de 0xd9c0b18af8828f 0x173c6ab843f0602 0x37c6e781bb0366))) (q (q (w 0x51c07d80e701c6 0x51402385d71566 0xb3401481c51952 0x6dc28b4145807a) (w 0x51662c8144828f 0x19720b1c7611bc1 0x2aac62047f388aa 0x262e096843b0b9a)) (q (w 0x11c14583790745 0x4bc67a88b486f3 0x12470e8bd4916b 0xb5417481eb1bba) (w 0x284c6768131116a 0x304c1bc828b1266 0x714014803d028a 0xb4c5598ce286f3)))) (q (q (q (w 0xde45168ba6916b 0x51401481c5116a 0xf460980470516 0x364c2748e06828b) (w 0x3ec07380df04ea 0xb341168d4d0562 0x13a60e2852e86f3 0x186a26fc4df08bd)) (q (w 0x51460989fd8516 0x6cc0ce4145807a 0x13460283e0947b 0x22d40608d130b9a) (w 0x53c297404d859a 0xac402780df11f6 0x13411689c11a9a 0x23ee06082cd0bae))) (q (q (w 0x2706005809b14b5 0x23346f84a678472 0x29be628842b1b5e 0x2ea45898a6711e1) (w 0x2fc406083e507c2 0x51447d88b507aa 0x23c60e28029007a 0x10ac34486991bb1)) (q (w 0xe7c1db8c511b5e 0x23c46278c4907c2 0xf401481c511f6 0x373a478c1450182) (w 0x23bc6038a679bee 0x28b47078aab859a 0x30445a88f10052 0x2bb60e2803d028a))))) (q (q (q (q (w 0x1ca44258d09108d 0x29bc6244af19086 0x27341f0839f189e 0x23c45168aab15da) (w 0xf401481c5116a 0x299a478c1450182 0x3432533c2cd11de 0x26f453381230afe)) (q (w 0x288416688ef1a36 0x9c451783e094cf 0xb8c28e86d8945f 0x14766898a2f0512) (w 0x338c1388541176d 0x2e7c28e828505a6 0xa7a28eca670bae 0x36bc06c86930bf6))) (q (q (w 0xadc6278c4918a2 0x9c410685671756 0xedc1cf845f15aa 0x15fc23a8baa8d27) (w 0xedc349828905c6 0x117c28e8ad507c2 0x3044788a671442 0x714014803d028a)) (q (w 0x147601488f1137a 0x9cc6e788e70965 0x144e046938182 0xf545f886930472) (w 0x22d4060828b04e2 0x1474145861b008e 0x51401e8029038a 0x2e641448ca88053)))) (q (q (q (w 0x2bbc1588147036e 0x5161668d5111de 0x1cc228ec2f90ad1 0x1b660bf8d9503ea) (w 0x1d9a473c0d90efd 0x21c2478c7f5085a 0xb2468549c19642 0xb242bb4a6f8596)) (q (w 0x13dc6534aab8596 0xaec2338c6a95db 0x7ce27b8be103e6 0xc9a57cc1bf1a05) (w 0x1c00680110226 0x2d0c2fe4011825e 0x15d427b84550262 0x1f4c3e48a7d94fa))) (q (q (w 0x1f3400b87d10f96 0x14ac47f4b098f9e 0x8ac08b48ff827e 0x1dc28c82ad0602) (w 0x61c133807501fa 0x52c29684ca8a33 0x14ac0c98d668997 0x64c57f8c009627)) (q (w 0xb2c5344aff8a56 0x57a58ac7bb0592 0x2d0e0a5852d1242 0x13b2264c4c91255) (w 0x1ee43dd492b8a56 0x295652a826e9733 0x2e9e367820d0d56 0x115427b8537128e)))))) (q (q (q (q (q (w 0x1f3c3e584a50aea 0x5c3e887d30f92 0x7ac17380290f9a 0x1f265258b088a6f) (w 0x1cba3e6c0290e01 0x1a02525c86703ea 0x9cc67f814900ea 0x3045ef81cb0456)) (q (w 0x1932340c3d517e2 0x9c41398221027e 0x14643264b099a5e 0xa1414482e705c6) (w 0x225c37f80c11612 0x14663e68c130d02 0x17f62ba84550bf9 0x311c6b68aed1319))) (q (q (w 0x19360fe820103d6 0x2c2c0ed89311939 0x146460485d7045a 0x14663e68c3508be) (w 0x14de29b80290f91 0x23ac4c68da10c99 0x7f410081c517fa 0x251c5d38ca68c9b)) (q (w 0x15d422a84a509ee 0x20043ff87fd0ff6 0x1312340c049100a 0x225c3678891094a) (w 0x21b467b8cd2898b 0x4c4262887f10ea 0x88c36d80c1161a 0x19340f58c13041a)))) (q (q (q (w 0x1c343578a0112a6 0x30413842238a32 0x1a0429b8223098b 0x88e28c8c1303d6) (w 0x21cc39b8049132d 0x88c44088791006 0x1fea111c51903d6 0x20043ff87fd14fa)) (q (w 0x2ab424045378092 0x8e4098826b013e 0x131411cc24d1426 0x14dc38686af094a) (w 0x4c46c74481856e 0x84c592826f078a 0x13f427f8455041a 0x1b6c3ff8b050b76))) (q (q (w 0x1ea440e8d3310de 0x1abc5f1848110ee 0x280438686ff12a6 0xf1615b8537112e) (w 0x1c34357823914a9 0x33dc40284550092 0x21fc43d887510da 0x12a425388d48473)) (q (w 0x5ec14b813108fe 0x13642be857b15ce 0x1ac436085bb0b7e 0x2ed427b84550dfe) (w 0x21ac40188731b12 0x1ec4412885d10f2 0xadc11c83c510fa 0x88c609851905d2))))) (q (q (q (q (w 0x8e601487ba8447 0x10431043c58a32 0x135c26c8ca702b2 0x1aac35e85f708fe) (w 0x24fc37886f9047e 0x115437981a318d2 0x2ff42ba84a509ee 0x1ffc3fb87fd0ff6)) (q (w 0x10602488051002 0x1bc42d485750959 0x29ac5114159912e 0x56443f887508aa) (w 0x1c343578c13094a 0xa241e281c50082 0x88c13b8519050a 0x2352020c891112a))) (q (q (w 0x16ec57383cb0afa 0x129c3be82c116ae 0x217441287b10952 0x1bfc0d1845509ee) (w 0x5665da86c11b12 0x135c0ac8ad114b1 0x13dc22a86b10d82 0x21cc6858049176a)) (q (w 0x220443c886b1006 0xa14144804110fa 0x2592020c5190446 0xe5c2fc41598a32) (w 0x2672111c705086e 0x15cc6a182b71436 0x7ac17482b70b76 0xf1660984f7194e)))) (q (q (q (w 0x31f21e5c2250989 0x1b3c37f8899078a 0x10422f8159112e 0x7cc15f82da82b3) (w 0xf2c62341f382fe 0x155c0f581f3002e 0x210a0f9c0490f42 0x16ec2b98d430852)) (q (w 0x7cc17482b7133a 0x225c2fb86c10dfe 0x1245da84f70ba6 0x56443687fb10ca) (w 0x10428c845f1826 0x7ce2b98d4282b3 0x31220acc1591129 0x2d5c62742db8a32))) (q (q (w 0x15cc6a184f71436 0x225c37886ff0b52 0x117c60982db0092 0x12940ac82770082) (w 0xb6e448889918fa 0x10b406c84d31465 0x21ec160848d108e 0x1a2c44b86ff10de)) (q (w 0x1ffc3bc80491402 0x117c609815905b6 0x34d20acc0410a32 0xb045ab85bb03e6) (w 0x304c44b86ff0efa 0x21cc27b88030092 0x1040ac888110f2 0x8e2020c51908be))))))) (q (q (q (q (q (q (w 0x1060208519186a 0x57a0acc1250531 0x14b449082891c62 0x118c3e6814b0996) (w 0x12720afc041145a 0x2ec64e8d291aea 0x347c68d8e2f0186 0x175c116852d1c12)) (q (w 0xedc20c40bb945a 0x57c05d82388187 0x10462b8c130082 0x2ee01487d08083) (w 0x2ee05d80291591 0x2ea0afc69116b1 0x562020c0410f72 0xa449b40bb8512))) (q (q (w 0x564173869282b3 0xa246f141f38082 0x165c0f98ca919c6 0x1041668159009a) (w 0x1346a785d6809b 0xa14343404d8082 0xb344c78d0d1bc6 0x2f4533837882b3)) (q (w 0x13c17c87a7022a 0x353422f82b10ae2 0x56451085d7045a 0x13602082cd009a) (w 0x5140a380fd04cd 0x32a467182891aa2 0x9b20a2c2cd11de 0x34ac6b48d3901f6)))) (q (q (q (w 0xb9c0fe82011ab6 0x10416688ef028a 0x80447f4145809a 0x51416685971626) (w 0x516020804d08c2 0x8142938b8919c9 0x28946f14159931e 0x117c56b81db030e)) (q (w 0x30d42eb822d1a9a 0x23bc0268159028a 0x281a026c041059a 0x13411c414582fe) (w 0x76e1ce81e282b3 0x7ce3ca83ed1a15 0x291a133c28917f1 0xf943ac87550626))) (q (q (w 0x1abc1fd84a50182 0x1d1444880490e1a 0x5646098c3507f6 0x10d417e426d809a) (w 0xfe412087070dd2 0x1d6c1cf839707ea 0x3041f087370efa 0x28044a9885d104a)) (q (w 0x21cc40184550092 0x16dc136886b10fa 0x5646098c35009a 0x29d409e426d8082) (w 0x2aec04581fb09a2 0xadc30f86310b52 0x17242e786570ae6 0x14ec27a84f909f6))))) (q (q (q (q (w 0x37c41c684170846 0x17dc44487550e9e 0x23142fd86f50d5e 0x174c386870f0cee) (w 0xfdc3a280490e22 0x71412c83fb07e6 0x12940208557186a 0x2f0c0b987608117)) (q (w 0xbd40308b67067a 0xf84134826b0652 0x2e545ee8883124e 0x4f65938247076e) (w 0x212c1c68dc10ef9 0x2d62045c08b1006 0x364215869f119a 0x224409e808a82e7))) (q (q (w 0x30d422f804d04da 0x225402081591826 0x1343dc8158809b 0x28b447d8c12809b) (w 0x315c11c8041009a 0x10602689bd009a 0x22e13781d5055d 0x22a09ec1870a2d)) (q (w 0xf442b6408b9a56 0x1e9440c8a9a82b3 0xacc16886a883ab 0x7ec0c686a883f7) (w 0xac4115811483f7 0x37c332426d8566 0x37c330429981c6 0x10ac34f42db81c6)))) (q (q (q (w 0xde61d9856c867b 0xe7606f80e30cfd 0x77e1e1830703bd 0xf820e3c3a5038d) (w 0xd9c1aa41df83be 0xf1609f81e286ab 0x9b21e5c5270406 0x26c673426d9532)) (q (w 0x12360c882b48903 0xde224ec8b70621 0x3ac5e843798b16 0xd4420c44a78016) (w 0xbe417a83dc898b 0x11c4239854c85eb 0x13ee1dc897c89a3 0x47a262c4c513c1))) (q (q (w 0x13dc0ea44ff934a 0x146663c82b483ab 0x2baa29bc0b91665 0xbd4190457b81ca) (w 0x59c34643219106 0x15f617084b71506 0x2e42108c21112a1 0x165e17d82f90026)) (q (w 0x296052820f0491 0x83e237847309d5 0x21ea124c50917ad 0x21322ddc5df0bb2) (w 0x21322fcc87516b2 0x2d74422461f91ce 0x9c01183e48c43 0x17642ed8878804f)))))) (q (q (q (q (q (w 0xf9401383288c63 0x2e3a194c0c10c66 0x3184228464d817e 0x1ce2340c38f00da) (w 0x18aa10eccdb043a 0xdac3ce462b8272 0xdac1b889a68d0f 0x38b42d18a588d27)) (q (w 0xeec11945a3871a 0x1aae04b871a8d53 0x1b6e27b88d116b1 0x2c42379c9351369) (w 0x121c2b446f58896 0xa3c35446f98b5a 0x297c2d885690ad6 0x1c6e37c83dc8e0b))) (q (q (w 0x22023a7c4f71361 0x1b400a45bb8b76 0x1e445a887768f3b 0x3045c847a18092) (w 0x1e8229bc53707c2 0x1e860248a010d16 0x30407688bd07c9 0x1e4463f40ed8652)) (q (w 0x49c23881508653 0x23146f847a788de 0x25c2b847c98e22 0x2b3a444c3e11722) (w 0x10fa45ec5090a46 0x2b4c22e837115aa 0x23561828b1691a3 0xfcc20b81ad0a75)))) (q (q (q (w 0x1dd41fb838d094a 0x1df43b887690ef2 0x1c44367869116a2 0x22fa0d6c049112e) (w 0x8ca1edc3db0d56 0x2b545d582d301da 0x117c2b483bb0ad6 0x23542208295137a)) (q (w 0xf74248853681db 0x180e49786028a6f 0x3b607684230092 0x239e43985df10dd) (w 0x117c62186a90ad1 0x3142354cc570bae 0x29342aa47a18f42 0x178468548fb9956))) (q (q (w 0x23ec104820711ff 0x23542118aa90f42 0x175c53c8889073e 0x163436a85c108ea) (w 0x1e8614a844101da 0x1e844c780c10afd 0x3b436a84750f72 0x14dc50440ed8882)) (q (w 0xe7c1948c508a6f 0x124211892f0a6e 0x23542eb80ed052a 0xca62f087a281db) (w 0x17844254537852a 0x1e8610385548aff 0x37ca0d6c92f0359 0x210c09c8af1114a))))) (q (q (q (q (w 0x10fc1ad81ad0fba 0x2344504839f079a 0x1242118a2111aa 0x30d43dd84cd0b6e) (w 0x6b614a844101da 0x6b40208a21125d 0xf8a076c44b01da 0xc441e683dd07b6)) (q (w 0x117c1b884bd090e 0x34a46508aaf18f6 0x16b44e98705051e 0x3b42c2861b126a) (w 0x1a4a076c441052a 0x1e820d6c8d511a2 0x297c35443db8a2a 0xf8e2c280471966))) (q (q (w 0x30d2243cdd308bd 0x2fc42cb46938896 0x3b61ea829501da 0x1c7a2ddc6310b75) (w 0x1ee2318c72f0272 0x61c3b046a98896 0x48c70947a18452 0xf340ac48a58a4a)) (q (w 0x1ac2f541598622 0xe042018b59006e 0x114434c866f0d12 0xac201bc347071e) (w 0x1eaa2f5c2b30f42 0x14b465c47a19166 0x249e0c881149243 0x1f9a498c3cd1411)))) (q (q (q (w 0x18da49bc8670272 0x312231bc7fd08be 0x1214382493f81da 0x291431b85d70b5a) (w 0x16143fa842307c6 0x110402387ff0bc6 0x1f5449f844b01da 0x2eb430643e381da)) (q (w 0x6b43ff84a50ffe 0x24c461a843f0f76 0x235440187f90846 0x3b422088d10ff6) (w 0x1bca0d6c3e30896 0x11c31bc58511aa 0x11041f181ad1b96 0x1a7c32c8698835b))) (q (q (w 0x11021f1c3470896 0x1ee4301465991a2 0xcfc64147058846 0x180a468c2cd1922) (w 0x58a49fc9bd0846 0xdc447d8209040e 0x14bc613843f06d6 0x23bc2eb845f1262)) (q (w 0x24fc47dc441059a 0x1c1646a81ad0e0a 0x24bc6f88cf31225 0x1b46ea8bd89227) (w 0xf941898913127f 0xb345048bc501f6 0x5c46a89139442 0x108c3828659186a))))))))) (q (q (q (q (q (q (q (q (w 0x112c22081ad0bae 0x142455489a68cb3 0x75c654470591de 0x28242b381cb12fe) (w 0x315c3dc88d111aa 0x11040d685d70cb2 0x1f9416e87ca928f 0x23ec4de8b4707c6)) (q (w 0x108c4a38c8d11aa 0x2b2a1f1c1ad0cb2 0x14a461a88d51226 0x110421185d707c6) (w 0x186a1f1c44b035a 0x34a41be465982da 0xf34225871a86fb 0xb3446a8bab0de6))) (q (q (w 0xf8c2c281ad008e 0x1bf420141ad8882 0x178402043e3868e 0x3b40d6844b1006) (w 0x1ee446a88fa81db 0x3b4020892f137a 0x353a37ec44b035a 0x64c2eb8a21145a)) (q (w 0x1bf4225822d12fe 0x27f40d6844101da 0x10fa076c441035a 0x3b607683010606) (w 0x3b450489311969 0x34ac60d8270835b 0x3074139435f86be 0xd7e2ea835f027e)))) (q (q (q (w 0x9ac08b802303d1 0x11c43f40238456 0x1bf62f185dd10ee 0x295a38dc4c3169d) (w 0xbec28e48fb851e 0xbe019802e8a3b 0x93416382cb0465 0x894163403385d2)) (q (w 0x244e10280168467 0x5a4a3c2070169 0x934676499d8f72 0x5524d2ce11142e) (w 0xa3c5fc49a7804a 0x36a40f249b18522 0xa3c58e49b59816 0x1e524fecca9059a))) (q (q (w 0x32bc4fe828f030e 0x4f2511c83d1952 0x32bc4fe828f11de 0x198a09ecca9059a) (w 0x16c2522c3f507f2 0x14e2523c2871936 0x1a64367845106c6 0x109c22843638726)) (q (w 0xe5c03f43938712 0xa1c64d8cfa80ff 0x27ae29289ea949b 0x2d82529ca530376) (w 0x64c4c24a5581c6 0x1bf443e4a578a56 0x25415a4a5f8bc2 0x2646124a678456))))) (q (q (q (q (w 0x3253ec0e914d7 0x2a0e0c88c2f130a 0x1daa54cc28d04e1 0x14341da476b829a) (w 0xe9420443b59256 0x16c412885cc8813 0x2cf41ec4aad8b22 0x340038d049593)) (q (w 0x2b4e5df85cc95a3 0x129a56acc1b1639 0x1b72253c19d00a6 0x1b762e88139042e) (w 0x2bae25b85250c9d 0x128625083130709 0x116022805306e9 0x2d62576c48508bd))) (q (q (w 0x14c5404b098846 0x193c5184a818016 0x52586c4b71617 0x66a588c00f0026) (w 0x2cc4231419b894e 0x130c48d85251452 0x2c4e07181fa894f 0xf6258bc3a50809)) (q (w 0x22ac5544b27874a 0xd945eb4b318a12 0x7fc6014b3d89d6 0x341c0f34b4f8a4e) (w 0x1a141ec4b518baa 0x2d865d88a0096bb 0xba25b3c2891a75 0x22e6978b670116)))) (q (q (q (w 0x2d9e086811109b9 0x78a5c4c313007d 0x2a8c3ca4ba78912 0x36340f18b790912) (w 0xd1c57044898326 0x12ec29285529753 0x27c612889f09763 0x30025dac42b0ed9)) (q (w 0x2efe0c382cb03fa 0x1e5259ac28f1669 0x20242968bbf1aca 0xb241658794978b) (w 0x2f5e6d28bc497a3 0xba2514c5d51451 0x2f5c0ce4bdf851e 0x4a415882af009e))) (q (q (w 0x45bb845d0452 0x2027c0010592 0x96a5ebc04f178a 0x28b45148795037e) (w 0x176c6c8425b88ba 0x20f42b98be189ee 0xadc14882cd0b5e 0x20d41658795097e)) (q (w 0x45eb8c3704b6 0x28a4516425b809e 0x265c3934a2988ba 0x20f40f58997906a) (w 0x28441748c371452 0x425f8291178a 0x1eca514c25b009e 0x30dc6e68bd7871a)))))) (q (q (q (q (q (w 0x108c5c34be38f82 0x20d45f1883d1b66 0xca5c3cc3704b6 0xabc5be8d5d0b56) (w 0x372c0c781c102a2 0x45c3845d0a52 0x1e5412d859f0a62 0x13c5e2804f1452)) (q (w 0x2d42019cbf50002 0x297424f404f820a 0x2de40f4816f00c6 0xefa12dc1430a5a) (w 0x15c44dc809d082a 0x10561148d590562 0x4144948d771741 0x175400088090462))) (q (q (w 0x104c661449f8402 0x32744d88a29820a 0x8042ea8831093e 0x127e00084150246) (w 0x46548169009d 0x1054100849f1062 0x269c0f1404f8002 0x2efc3ca449f83ca)) (q (w 0x44048415009e 0x20245df404f8baa 0xaba4d3c0010baa 0x64c52ec2290592) (w 0x269c3ca4b518002 0x13c22f8b510402 0x1ac438749a78066 0x7925c3c47f16a3)))) (q (q (q (w 0x117c0c989a7020a 0x17540198001009e 0x269e12987c0809f 0x18bc0b283370061) (w 0x18b4302839700fe 0xc62f181f503a2 0xf2401885ff0cc5 0x114400c83370196)) (q (w 0xe5c1b1807f0c5e 0x1814403882f0bc6 0x744312862d118a 0x1f0409c872703ea) (w 0xcdc1e481b08033 0x14e4228807d02ca 0xe5c1b1807f0c5e 0x18b446286050bc6))) (q (q (w 0x7d40e886250d9e 0x20bc3c988070272 0x641318265047a 0x7d40e886291196) (w 0x1f6c09c89a70e4e 0x20ea00cc7c1186e 0x2d6c6b2803187f6 0xb343a58ab3163a)) (q (w 0xcc29888311952 0x367c00080191066 0x27c11b4019986e 0x6ec63d8ad480ff) (w 0x292453840cb8366 0x18dc6d941658002 0x6dc4fe89fb0066 0x32c2f1839702ca))))) (q (q (q (q (w 0xa4414787950e4e 0x14c400082cd17ea 0x972065c019186e 0x373453d41659152) (w 0x20f42ed87c1186e 0x1b446f41b18196 0x37343e0423d8e4e 0x145c0c78996866f)) (q (w 0x22c441d8291051e 0x20cc019833715aa 0x30dc41887db0272 0x32c41e80190f82) (w 0x6c60d880338002 0x1f6c157820d02c9 0x176c00c8277186e 0xcc00080cb107a))) (q (q (w 0x6417181b102ea 0xce21584068033 0x32e224833d1059 0xc20b2c2cd13c9) (w 0x6c63a58c910b22 0x10dc4d184431585 0x7f43ca81b1107a 0xa540f5820111d2)) (q (w 0x1db441a81c50a62 0x2b520d8c727072e 0x34f41478795030e 0x1a6c4728ae91076) (w 0x155c2f184371586 0xcde000801905d2 0x20d419b8a230061 0x6c4393874b0eda)))) (q (q (q (w 0x400c85570bc6 0x20f41118d868063 0x1c9c01881b1859a 0x20d400085e30eda) (w 0x39c608882c8063 0x20ec69e85eb019e 0x1d2c39381b107f6 0x20d441885d10eda)) (q (w 0x6c600080191072 0x39c4168bb50e0d 0x2fd44188d3d0bd6 0x20e439383970bc6) (w 0xc40d880010032 0x20f43858d868447 0x42f18223059a 0xc601881b1106a))) (q (q (w 0x64018804f1869 0x340c6b18460809f 0x2efc0c982cd17a2 0x30d20d8c8090a56) (w 0x7a2111cb6d01fe 0x6c411143378ed6 0x14c400c8031009e 0x10441aa40198002)) (q (w 0x2cfc69e85168063 0x13e0c38c91049e 0x6c609485911921 0x88e16783a70b95) (w 0x20dc45880471075 0x2b3454f42cf8032 0xb3c41d85271012 0x154a19ec019106e))))))) (q (q (q (q (q (q (w 0x6441b8527040a 0x101e5e88c0086c7 0x149c40480010a92 0xd8a221c019106e) (w 0x20dc29388091b02 0x81441b43638032 0x110c1b145ff8032 0x64c27685ff16f2)) (q (w 0x6441b85270002 0x153c6be8c0c86c7 0x2de45e844438a4e 0x440485ff1802) (w 0x189600c88370a4e 0x79a317c0df1519 0x225c07e80fb0ed6 0xac413b85a90de2))) (q (q (w 0x128c5e88da7120e 0x17fc4528c0d0f2a 0x343c1b18625030e 0x149c000833d0bb2) (w 0xb3c41e8019106e 0x30346708412867b 0x149c0c981870992 0x28821b1c2050b3e)) (q (w 0x7940918c0d020a 0x814293849f136a 0x20dc00083630c4b 0xd8e19e82cf0032) (w 0x1a344d88bd105d1 0x149c4188193030e 0xd8c41d8625040a 0xb3c00c88370002)))) (q (q (q (w 0x17fc203433d867a 0x118424481251012 0x64c00c88370a4e 0xcf6000833d08c6) (w 0x28b21b1c619063d 0x35441278d6901fe 0x142402382cd0cb6 0x6441b84630002)) (q (w 0xa3c322440788c2 0x6441b88af1076 0x2ce43ca448988c2 0x122458e818f09ca) (w 0x118c2308019106e 0x17646c844898002 0x359427a883b1a1e 0x122415b8bd11672))) (q (q (w 0x20dc19e8c370002 0x101c41e84610032 0xe1c6c28706880f 0x20dc30b883d0913) (w 0x126e24d883289cb 0xcf461b801909c9 0x7ac12981ce89cb 0x151c01d81750c2f)) (q (w 0x101c61b8019106e 0x20ea2a3c33d0f82 0xba413b828f043e 0x256210fc79517a2) (w 0x5c441d82e91a1e 0x20f4251821f0986 0x154427a8553043f 0x225c37f86f10c2e))))) (q (q (q (q (w 0x5d40c785d311c2 0x151c00c88370002 0x1f0461b85d311c2 0x87a30cc4e5067a) (w 0x126a10fc4f50a92 0xe1418981d111be 0x87c2a981eb04a6 0x2fac27984ed0682)) (q (w 0x238433b85470c32 0x174c38886f10dfe 0x20dc3ed8001112e 0x13942038c370032) (w 0x20b2129c33d0f82 0x20ec36883ab13f6 0x20cc0bc82e10432 0x74446f8133026e))) (q (q (w 0x2f440ba806d0476 0x82430b87270f2a 0x20bc00081eb040e 0x6441b87db100e) (w 0x174c47084071072 0x1f0461b870d0dbe 0x6dc58e4179867a 0x154410f8129037e)) (q (w 0x20dc41e81790aa6 0x1bc441a84e50032 0x30dc12988970dfe 0xa4a0bcc001067a) (w 0x32a456a8171195a 0xb345cf80470aa6 0x108c5ac882c8433 0x2bbc4cc80cf01ce)))) (q (q (q (w 0x185c3ca8175074e 0x5e45cf82190412 0x139400c88370002 0x1a442e988e1106a) (w 0x1f0461b82530e22 0x2d445c14179867a 0x8f210cc839106a 0x87e292883303d6)) (q (w 0xddc4168a491529 0x13d426b8341068e 0x1754000821f0aaa 0x4e441a889d08aa) (w 0x20cc10c84a31072 0x1b043ed87c10a4a 0x6441b85230e1e 0x8660bc833d186e))) (q (q (w 0x1f1457783070889 0x20b454a80e706d6 0xe040ba8341068e 0xe1c393806d0c56) (w 0x20d438886770432 0x175429285231066 0x20c43ed800102f2 0x1f0461b8019106e)) (q (w 0x178441d4179867a 0x20dc2ee883d008e 0x331a0bcc1790032 0x12046a942199276) (w 0xefa10fc2b10ae2 0x8f61e6840f013a 0x20dc5e884c31825 0x315a129c0010032)))))) (q (q (q (q (q (w 0x64c2f584c901fe 0x2d3c60081711362 0x30dc10289070a4e 0x6441b88311012) (w 0x94c167800102f2 0x2d41b781c2867b 0x1e54188818f0a1a 0x20c440485890b0e)) (q (w 0x114c5c340b58a46 0x17740bc80b50382 0x128c00082cf107a 0x1304261833d04a6) (w 0x245c3ed8139106e 0x2eea05ac0191826 0x15ac106825d04ee 0x2ddc3ca833d0fb6))) (q (q (w 0x20dc26181790002 0x16ac5dd436f8032 0x174c3ca864106de 0x4e405a845f16ee) (w 0x20f42ee81790fb6 0x130c19e8001059e 0x304c48b8837096e 0x117c5bb40b58032)) (q (w 0x149c5a78d790f2a 0x130c25b80b5002e 0x6441b88091826 0xcf4129800102f2) (w 0xdbe09c8a7a816b 0x20cc4de845d0829 0xabc2a5817506de 0x71410387950452)))) (q (q (q (w 0x20f42ee81790fb6 0x400c8837059e 0x5bc0f5833d04a6 0xcf405a8913016a) (w 0x1e5205ac019106e 0x8241038bd10ca6 0x40bc8019106e 0x117435642538bfe)) (q (w 0xabc0ba836f1066 0x81c5e887950452 0x17740bc87db0412 0x6441b82cf107a) (w 0x30dc0f580b50002 0x94e12985ff0f82 0x10a45708a971059 0x1c4438386770846))) (q (q (w 0x154c2ea806d071e 0x177439384890bba 0x6441b82cf107a 0xb7412980b50002) (w 0x35242a5433d8fb6 0x8a4094852314f2 0x149c19984428453 0x2d5449488b28667)) (q (w 0x149c0f280250c5e 0x2d419981931816 0x20dc4048179059e 0xcf43e082530032) (w 0x1b645d640018002 0x1bea00cc1d103a6 0xedc11b40258cea 0x11c3f640b58772))))) (q (q (q (q (w 0x94e2ee8d9c82f3 0x552019c0d90065 0x2812167c1e9130a 0x2acc174433d8aea) (w 0xdde2ea804086df 0x34ac4c6825104e1 0xefe165813f10ae 0xefc40f814904d9)) (q (w 0x99a136c14905b6 0x6be2ea81af177e 0x2f0c0d7892f0081 0x215c13682210456) (w 0x9d41368a37103e 0xb6c24641af84da 0x6bc05b80bd0cc2 0x99e0d78269016f))) (q (q (w 0x14b402682cd0b75 0x1d4011404d8baa 0x2dc135804d03d2 0x33fa011c1af103e) (w 0x207c533802317fe 0x19a2011c267035e 0x6bc40f80230322 0x6bc40f8c8e8047)) (q (w 0x9542d8404d84ce 0x4fc15681fb1476 0x99c0d7885704d6 0xc16d89c50046) (w 0x1340c88075111a 0x6e44db898c816f 0x9bc0f082210566 0x99c16d8075016e)))) (q (q (q (w 0x1340c880030046 0x29540cb8af4809b 0x6be36a841a816f 0x7ee0df85c70a3d) (w 0x281a133c6b112d1 0xa0439b426d842e 0x80c5bc426f8e2a 0xbcc26b881884eb)) (q (w 0x362440043bf85de 0x3a43d78c24880f 0x65c5ff44438016 0x10744b084208903) (w 0x131c183890e8913 0x7fc3b0448d8b66 0x7fe11083cb1816 0x1a5a24dc52b1931))) (q (q (w 0x139661a852d0fe6 0x13ce2f18029150d 0x13cc40f8aeb1c2d 0x158a279c22b022e) (w 0x2d8c3cc83a51592 0x14b4272865d062e 0xbe4055820d0bae 0x197c5e7811705ee)) (q (w 0x1396279822d0456 0x7a40f389b716b5 0x40427984e50baa 0x9a4110822b0d42) (w 0xfbc38a41e984d6 0x2f0c5f381e089cb 0x147e18b8b2689e7 0x7fa0f4c0bd03d1)))))))) (q (q (q (q (q (q (q (w 0x14945ed41ff8322 0x16e02d88448a8f 0x7fc70b45bb9092 0x191449981e904d6) (w 0x11244b541ff84d2 0x2bbc6b780288bff 0x88425987608c2f 0x18660f480e304d2)) (q (w 0x8ac08084f30745 0x3c13582690442 0x7a430c8b2d03fe 0x377c1668d968457) (w 0x9a449986190456 0x15841d285ba8457 0x2bbc30b87008747 0x9ac11581970dde))) (q (q (w 0x8ae0f480e303fe 0x12321e7c3cf0785 0x1d444681e102de 0x7fc13582690b66) (w 0xa20f4c1e90322 0xf3c2d841ff8bc6 0x9cc6af817c84d3 0x8b43b0828d1ac2)) (q (w 0x12ca0bec22b0442 0x1d82246cddb01fe 0x88416688ef1b2e 0x32f401e44f3891a) (w 0x21022ddc4f3007b 0x1b5c22388c51b06 0x213c252853b03e6 0x217c35d84cb072e)))) (q (q (q (w 0x22c100802308de 0x8842dd870111d6 0x7ac2798cbd091a 0xa4534408b85d2) (w 0xba4045898f040a 0x13cc65e848d0442 0x7ce2dd8aca8117 0x8141e58a0f1a29)) (q (w 0x7ce15285d503e6 0x213c6b684f70bf9 0x34a416384cb1a06 0x17543b087b70aee) (w 0x8041e242c7841a 0x8b42ea8023058e 0xa940f987cd0442 0x32f4246808b056e))) (q (q (w 0x64c495402389e6 0x342c1fd873e8117 0x123411080230512 0xa2c5d7817c8047) (w 0x123427980230b3e 0xa2c0beccd70047 0xb1e2f0802883e7 0x7cc42f83fb0ea1)) (q (w 0x342c1638cea83e7 0x2f2a163c289050a 0xa1414481f301fe 0x260a011c02302fa) (w 0x7f42ea82e9020a 0x7ce1c6860e82fb 0x5f6652828b02f9 0x9c412785b11949))))) (q (q (q (q (w 0x1822144c103050a 0x5f41e2c28b126a 0x41c139417d8512 0xa2c0be813f125a) (w 0x258a083c5d5194a 0x365a0bec28b0046 0x2ebc304817d05ca 0x284a0bec28b0b3e)) (q (w 0x24f2144c1670cb2 0x3654437829d08aa 0x178c37e87ff10ce 0x40c54c820d0052) (w 0x344402381070f76 0x8c14582e9056e 0x15cc2e1862314c6 0xa2417485b10c36))) (q (q (w 0x8c083860902fa 0x5f6145859f175e 0x1b4098864303a1 0x211c06d827303d6) (w 0x19b43998779106e 0xb5422584490206 0x17440ff8d6f0ffe 0x8c08387bb0052)) (q (w 0x112c6f641ff8516 0xa42ee81ff198e 0x8c3dd828b02fa 0xf43dd417d820e) (w 0x329201ec023020e 0x231c10e41ff82fa 0x187c1a385f90d1e 0x1774402884d10ea)))) (q (q (q (w 0x41c3dd8a1b0052 0xe944ab43cb8046 0x249442588731076 0x28c401485e114be) (w 0x118c46a85490606 0x89447185cb1756 0x9c4098820d049e 0x11c081844b04e6)) (q (w 0x17541e582d319b2 0xa1408380230f76 0x349c658422583fe 0x9c60ff828505a6) (w 0x338a1e5c1251bcd 0x11844d28cf90a92 0x17541e58cfb0b5e 0x349c1428129024a))) (q (q (w 0x8c1128271007a 0x11240ff8285020e 0x41c45a8d6e807b 0xe0a0ffc03d03fe) (w 0x252c28b42258722 0x26c4174427182d2 0xf2e0f28d15030e 0x102246c585067d)) (q (w 0x178439b44a5997a 0x346c516879e8997 0x336411082850046 0x32fc11582728443) (w 0x3b2279c28b050b 0x173c4f1821f081e 0x26e44ea82d10a2a 0x39c28c421f845a)))))) (q (q (q (q (q (w 0x14660948c20845b 0x154a2a4cc790781 0x4222ddc4c30a4e 0x11cc0a345fd9a02) (w 0x30e22380c2828f 0x2a52304c5850ad1 0x14a460c46178892 0x8a629382288c33)) (q (w 0x2faa27dc44709f5 0x149470a461f831e 0x189616e88a28c47 0x2b0a065c44b0195) (w 0x11245b1462b8bc6 0xb1e14582c68c5f 0x257a31bc2f5143d 0x2c53e46438092))) (q (q (w 0x196617a8a088ca7 0x2aa232ec2f512a9 0xd3c154466991de 0xd3e4f98a888553) (w 0x292347ce1f1c2d 0xc1c49840a58572 0x193e3278d808d77 0x2a02097c12f15a1)) (q (w 0x176c71646d980a2 0x6b617a81ac8ddf 0x2da37dc0e31505 0x24d418c40b78016) (w 0xed629583b48633 0x13a2d1c5e10b45 0x14ac0f2404f8326 0x9e405246fd8326)))) (q (q (q (w 0x1aee18186ba814b 0xcf2124c5230491 0xa1c5a2433d8bb2 0x17664738c3c850f) (w 0xc822bec5250af9 0x176c36d4321888e 0x1b6e03a86fa8bb7 0x7821dac1930769)) (q (w 0x15b20a0c0770282 0xb341588999047a 0x15962b283dc8df7 0x74a385c2bf1725) (w 0x1db626d876b8d7e 0x10401181070471 0x1df23ccc5e10f27 0x1ebe338868b0066))) (q (q (w 0xd1c2f08ae10e6d 0xd1c2f087af17b2 0x1f0601e87b88f5f 0x1154098876b196d) (w 0x1dae401887d1426 0x83462f89af0539 0x1dac1db856b1076 0xadc0fd85c313c2)) (q (w 0x144c28a82c705d2 0x14dc43585d109ea 0x1ebc42589bd08be 0x1044018a2110e6) (w 0x1cdc3e087d117b2 0x1dae01e84a519b2 0x3d4098820d1449 0x1f1647085fb03a6))))) (q (q (q (q (w 0x20ec06185c51a85 0x19e41c08c5f0682 0x342c17482b70f8a 0x14dc43585d1058e) (w 0x1ebc42589bd08be 0x1044018a2110e6 0xe3c3e087d117b2 0xf42528cd90e6e)) (q (w 0x3943198c128f8b 0x173c21e81a10086 0x1ebc425812305aa 0x1f043e88a2110e6) (w 0x3364020880310be 0x10e3b5803d094a 0xcbc53a80d51521 0x233c35786770542))) (q (q (w 0x86c31386290c5a 0x4c43be864303a6 0x21f450982b708aa 0x342c3e282e902ae) (w 0x209466c8043058e 0x21ac2e885310f62 0x1044018537137a 0xf42528a2110e6)) (q (w 0xe3c3e087d117b2 0x13d45db40438e6e 0x21f422a8cb70f3e 0x342c31382471312) (w 0xb9c1038209039e 0x2f6402181eb05ca 0x14dc3e8886b0ba2 0x117c43980411006)))) (q (q (q (w 0x26f425287c11442 0x117c10f4043807a 0x6861668d0d180e 0x1c14275841111a9) (w 0x1184291897b0a12 0x34ac4f68d1b1ad2 0x263c0d082c71a16 0x26f43e08043059a)) (q (w 0x209c42f803d094a 0x10c49787928087 0x22b448c40438f32 0xb4c58141a183d6) (w 0xb3447781628437 0x10c145828882c7 0xf14021421f824a 0x6ec63d8a2e848f))) (q (q (w 0x10c14580c10252 0x2ee30d80ba8513 0x6c2163c0430516 0x1b4399432f85a6) (w 0x10460268017078b 0x30d4163832f1319 0xa2c036801700c2 0x7fc39984110086)) (q (w 0x2ec12342c78ba2 0x2ee021828b00c2 0x10460218749048d 0xb5417482890c1d) (w 0x178c021828b0822 0x10c1458b4503fe 0xc4c1f3860e8513 0x29c41c1822b180a))))))) (q (q (q (w 0x6ec06d88f31a9a 0x8840b18b5b0966 0x744316867703fe 0x4c400b81eb02ce) (w 0xa140268ca9059a 0x167c5d782c70512 0x178c2e880430516 0x178c3bc404d9ade)) (q (w 0x7fe143804281b7 0x91a143cd4b0ff9 0x10c65d866d0592 0x32a402682388513) (w 0x32a405d80430516 0x2ee021828b19b2 0xa2c03081ff048d 0x8e405d821f0086))) (w 0x1ff809a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(6,1026919682631073931),(8,589329282578656984473988858024),(10,80273610948624),(11,11677450286),(12,747788327911460493904329359374),(13,1085497268340654256),(15,7017998479299053705291418459914246),(17,14966808759),(18,38689574294820702671994942),(19,122060220260487),(20,12281970735),(21,122060220809351),(23,60453596648080654648590471),(24,121509659238538),(25,1558295503815794717),(27,2596413376244472341471426259419153),(29,1139543212648169648),(30,16175063223),(31,1089998668676251814),(32,136354341511296),(33,2031799),(34,8707854109071897878667),(35,16980582641),(36,516155),(37,130307900293291),(38,16107626625),(39,5132048865246848480266614086164651),(44,16616688715103144019930474951534026758),(45,916146359274931756155043266610),(48,139100570378413),(55,7890714018136336801451453955981327),(56,9187564043225173393584),(63,1089987120515678387),(66,297135835747199956538173702168),(67,11289920815357093109783),(69,1062978719843836079),(71,916177787583101432530488442964),(72,130869245464505973024653331),(82,126034796605192810220724249),(90,8080642294215360282803),(91,8929282580404407320715),(93,139104328540336),(97,1094495670428688586),(101,1585389671964917789),(109,16107184156),(110,163425615864559321056148537350),(118,133605495619799),(122,11585037196439035723823),(131,14966775983),(137,873790146729820294),(138,873792345753075846),(139,873796743799586950),(140,124804368777350),(141,549957784193497929607120731413282958934050),(142,873791246241448070),(143,873793445264703622),(144,873797843311214726),(151,71939498793112199188775054),(158,76473745659147929032982703),(160,792729753094529159),(162,4722848400468722704410),(163,130304208887976),(168,71939646596776408078729384),(169,14630494224),(170,1035927981128999046),(172,73450656252294015177212082),(174,7302553858654636807934968194465862),(175,1932103070188789786),(177,1139513522142937256),(178,139102919286962),(185,508965587872342045),(188,1121528810581229622),(190,136904164434100),(192,139104060121269),(194,163425616307353245215308726278),(204,66526628151358),(205,599233709365912283562754015403),(206,1053937981860438154),(207,1053944578930204810),(208,747791952585711317703885021198),(211,247606446115881703097323814922),(212,9335137971074227364009),(214,8486502194534336356552),(215,74962440720622654405976218),(216,9335174029561348718773),(222,1071953480082833547),(224,9187577560622870315190),(227,111829881547431942942285874),(229,14429921343),(234,579393721486876025016562384936),(237,71939720181063231424790694),(239,599232500440088165882096926854),(244,76171513956544093009338519),(246,71335294308874647374266543),(249,16107880529),(253,130307833176253),(255,139104328564919),(263,130857656164554),(264,156546505472354227302322950545310788698118),(268,1139547061341307053),(269,139104530170037),(270,1504340822328950831),(272,1139513522344337582),(273,1139540460647653546),(274,1504264402646474766),(276,1094507216642728117),(277,1121499123834839191),(278,986406528444940463),(279,1094498966614499475),(281,73449032767664997121982584),(282,1089973376620331187),(283,1089971177462849682),(286,121510397894811),(288,921139219441970303187357958226),(291,100617394946216),(292,9335137998015014060236),(297,68724845953053),(301,12323465468970580385872),(307,15680200893645053157423),(308,9187568539678109270162),(310,4722884429266077171738),(311,136343267500048),(312,68915671633577930871070874),(314,1085494515534741673),(319,123617129618052973334986786),(321,4722848421910810181674),(322,1121499123901980838),(323,1052319762415772496972126568496),(324,102816619561128),(331,8929075414271926919334),(332,102814740168732),(334,1414163272303001642),(335,1414163272303001626),(336,1414163272302936090),(337,1414162721943142426),(340,76473229078273864857125019),(349,14020088512500382261301),(359,71939572589095693147291782),(364,1062978716488294539),(365,1080966725309087856),(367,222105577111598),(368,75264524642109965081100456),(378,14899929283),(382,14794739153262386675778),(396,76171514204273412018962632),(399,100957333674372041076719688),(400,73450766964291902170104012),(403,8781690634858845749382),(404,9150639005139001679915),(407,1139547611030438069),(409,623994626214584608231733461167),(410,102816686669997),(411,589329281065794262657540407359),(414,4612231017211466842174),(415,9335151511563211866289),(417,13208990254245236752422),(420,247615514018863101733507317766),(422,626472924476854024459007885506),(423,599234918771378773706835411149),(426,121510666264714),(427,128656552321162),(428,128657491845258),(431,564568062428483459448483168406),(433,117580358841978371581755464),(436,1071985919098724522),(439,1080967277011443886),(443,136355482361984),(444,1139544310817661106),(446,76473745663674068514472104),(457,193522637168717),(458,1657386792527913033),(461,1966289),(462,1116995522328051832),(464,2028466291749516060052333485178886),(465,7505090787060335931266263843266610),(467,134702725243050),(470,12470404365078758055954),(471,282280555275775397087943393298),(474,76170997623352613364146330),(479,199027308986435),(480,599233709365912283561411625098),(481,1089990970819895442),(482,131948911910927),(485,616566079062944014846301372558),(487,1103514964244193426),(493,1139543212446843053),(497,3948017612972844777486),(510,38689869393186286123597850),(515,1860119699494273138),(516,12765664862997775466522),(521,1071984816164249742),(522,8966135555948537143477),(523,202317723697256),(536,15052993575241854238749),(540,2515266406971510306941989988876316),(541,9335079443522806939842),(544,16913244378),(545,8634076146022420430995),(555,194620672491619),(556,75264044941183561890201769),(557,1121528813870096557),(559,15705358563),(560,16242229475),(561,16242262243),(576,129205234262155),(579,9187577555674530676905),(580,9298158932677105369242),(582,76473745663680669208248497),(583,128106460790951),(586,1753116),(589,1058470170803527855),(590,5050884559070496112410417289511096),(591,71939572589096243238879400),(592,100954087628456391711735822),(595,1139547611097522345),(597,2454431560583041301546289728946210),(598,16241336434),(602,576529477887721534),(610,8634076146574324023435),(611,1080992019110232232),(612,5111781311226268831380319266767016),(613,16644055056),(616,132507124932816),(617,63145347830456800377835441619514777626),(623,131407546204387),(624,9335174031210683580598),(626,712720),(628,1080995317913796655),(633,136901748514982),(637,990912328974688403),(639,66196621597646087418626182),(642,576511335207616526),(643,563013731203137596),(651,1026919682631098536),(652,9335142475223409205418),(653,1135039063399415980),(654,16376553667),(655,12618090917005437362198),(656,1135039063399170220),(665,15369650290),(670,163354646046384696539016463816118745096239),(675,1121528813870399654),(676,40213893506052532677422617753549947018),(677,8633923006042299809964),(686,981864992377716829),(690,9039999095636601004230),(699,1089970077414260850),(700,16617236419400277716548393958296010781),(701,1058467972988493963),(702,623997044324487282064853745838),(703,136354072633434),(704,133048557756431),(705,13724936103172250435636),(715,133603750527158),(716,1117027414004367540),(717,1135041812513849524),(718,1135043461982617780),(721,4612231016111888105534),(733,9187564030578574876841),(734,16106790940),(745,28992077886),(748,931005871798913197877985361976),(749,37783212016547850265255962),(754,14351864145614343323654),(755,139104597278893),(756,9998432544218889142278),(757,73450656103665879947215002),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,4722848401019082522671),(763,3481969),(764,104581381609640741120475162),(765,3547451),(766,8191201148271659737230),(767,120960977617083),(768,8670996657966157234344),(769,136355548725310),(770,3514641),(771,3547409),(772,1139547611231699154),(773,16980418778),(774,62129387044912),(775,16107880560),(776,3416349),(777,3514653),(778,14499591248083033849922),(779,120960977551547),(780,1094503917638443174),(781,139104933011640),(782,1116972981198831703),(783,1085496717980688557),(784,940906974040123966614305194044),(785,1135039612953878697),(786,11142297321521979711530),(789,193521630543889),(791,120410617757883),(792,1035927973007777808),(794,3350835),(795,999917328065159306),(797,2548015),(800,3547447),(801,32340979549720044529565710),(802,136905372786872),(806,968380584526274698),(807,8781695141208057888977),(808,3350845),(809,8634076146022420242579),(810,11437499272096421175334),(811,14942313105852063088706),(812,1035949974516023496),(813,139104597409979),(814,1049465171914449106),(815,1089951383434608754),(816,1080944184179867760),(817,15052993570294320398402),(818,80273610948636),(820,9335115465721481019580),(821,55497419007053436558229601451265015874),(822,136901815623856),(823,3383631),(825,2744631),(826,22482518078),(827,3514703),(829,3187027),(830,4929219817148016962072880534995083),(831,1116972981198831736),(832,576511334804742161),(833,3449175),(834,3514711),(835,1085498366912733360),(836,3383643),(837,3416411),(838,76171514199768713148104873),(839,1121528810917257390),(840,3514715),(841,15772344495),(842,120960977551514),(843,1053922586415644778),(847,23623245916),(848,125903880405126),(850,16040878255),(852,16174997679),(853,102266997989527),(854,72846340961487379959759016),(855,3449191),(856,3481959),(860,589330187723269991831885373575),(861,1035949974918717653),(862,3383659),(863,2973999),(864,3481963),(867,1058448728514674830),(868,950361788171845811),(869,1103507265045233832),(870,136355885244595),(872,13651153631026661179442),(873,4722875446808317394992),(874,136355885326525),(876,8929138465216331677835),(877,8781677102617205268619),(878,21436154476303134535663187721095340074),(879,3449203),(881,1589834447854387250),(887,4612208498113751253054),(889,1121530463741853896),(890,15503908999),(891,999919527894032538),(892,9187577560622601748679),(893,9335151513211137122482),(894,1058448728581857422),(896,138554572652590),(897,39549279527957141547062042993867686055),(899,70374918848574),(900,70376328233022),(901,114852675792886373519155245),(902,28186771518),(903,28455206974),(904,28723642430),(905,11585118278274758623261),(909,16712081577),(910,100067235586064),(914,126457260597391),(927,98967590600728),(935,9187041560790366388304),(944,1026919683100868776),(945,9335151512113303224497),(950,267427389981714202635886968846),(960,1067475172176052429),(961,1504320483377725520),(963,819735405792378934),(965,837749804301860922),(967,23287824446),(968,4722848418613416312894),(970,963869287847886934),(974,657601420891381775),(975,8486331036855090684078),(976,601709588411321238805166506118),(977,9150639005139001606187),(979,1071983720276607150),(981,8633918497494601515146),(983,9150166083741847871535),(985,4612194984014522073136),(987,1135006073687965820),(988,16175055023),(989,12483674158),(991,12348530737),(996,1117024657573904446),(998,1135039059775045760),(1004,7158165463545855164550),(1033,1504313883556110423),(1041,133605831188693),(1073,1135043461781430389),(1089,133605361377478),(1090,11678146703),(1091,183626025746502),(1092,73450582469827367951351990),(1093,122060220809287),(1095,2941231),(1096,16644882534),(1097,7932883658303880609855),(1098,16644964464),(1099,27717009470),(1100,16913465468),(1101,131956831207505),(1102,38689869460746876463071270),(1103,4722875446806303858705),(1104,4722875446807511941168),(1107,131956025983069),(1109,130857723322563),(1112,1753209),(1113,8965991420966902775942),(1115,9187478466036227449016),(1116,837771247731761298),(1117,139104596893867),(1118,1139543212648112304),(1119,1139547611231568050),(1120,13023977845517972111420),(1121,963850593868234838),(1122,3514721),(1123,3481935),(1124,24181246789665060838260750),(1125,3449143),(1126,2892123),(1127,3416379),(1128,76473708774696121416507574),(1129,1134987379708313724),(1130,14832845001),(1131,3481903),(1132,38690090731581227435180057),(1133,122060556427459),(1134,16980418780),(1135,4722830383871055749134),(1136,3547439),(1137,139102986346675),(1138,3416445),(1142,14315123807345938333762),(1143,16980418748),(1144,981886981737521210),(1145,102816686686381),(1146,16309330098),(1147,139100771729562),(1148,999919526350078094),(1149,16711852213),(1150,102814740168794),(1151,1116991675178483841),(1152,999895334879674507),(1153,999901933358727307),(1154,122060220686486),(1155,132503769120943),(1156,2580791),(1157,18136064257745605194104854),(1158,1139547611231699122),(1160,1949915),(1161,132503029923886),(1162,9298280537558256320614),(1165,139104933011688),(1166,136351656714294),(1167,8929260079443331440723),(1168,1121523315976298665),(1169,783706608773414958),(1170,136354877939814),(1171,7158178969948368552070),(1173,1062978719843737770),(1175,16644964481),(1177,16711983288),(1178,2040037),(1179,8855473083357954695207),(1180,1071985917487980717),(1181,136351858475181),(1183,16643383311),(1184,1085498363892047977),(1185,623994626362167563072124059817),(1186,8486484158686758821927),(1187,75264524673627467636293805),(1188,11142112669538808283153),(1189,102816753819802),(1190,153521491862228812826698629134),(1191,2028404386284037923462673126735878),(1192,2028404384168011861222355525255174),(1193,3416435),(1197,284744949599716521441556217878),(1198,16912195675),(1202,16644522047),(1203,1135039609732268201),(1204,13208337187767973240879),(1206,1071985919098314891),(1207,100953939833753197487767566),(1208,1094478076094881946),(1209,61484137663793644405439341881795108962),(1210,139102985822269),(1211,13577380161131920097297),(1212,18136064262251954405949466),(1213,1139543212648267957),(1214,8191345281055680061587),(1215,139100771729578),(1216,139104060407989),(1217,1071960626908471438),(1219,11585073225236054728730),(1220,3416427),(1221,5132063721132262569601880192155829),(1222,1080962878159519856),(1224,3357667750071486357530),(1225,1085497268072218825),(1226,122060489121946),(1228,139104597278907),(1229,13577871088677286715472),(1230,132506049822766),(1231,999890936833097863),(1232,1094495120404332698),(1233,13577366650333239574576),(1236,153521189446297461233054695446),(1237,1103514961828012178),(1238,103366643851411),(1240,75264413948112183550664876),(1241,16711614569),(1243,136901547139241),(1244,133605831123122),(1245,8670969634171382874251),(1246,16175128798),(1247,1135044011537268948),(1248,8929287092249566265450),(1249,136905573728361),(1250,1094477526070542490),(1251,102815948423322),(1252,1139547611231781084),(1253,111829881506892948957519927),(1254,1094496769940316310),(1255,9335110969269954388122),(1256,76171219038350535755956428),(1257,16712106153),(1259,101167352160403),(1260,594245071879327059109264850984),(1261,76171219038350535755800752),(1262,562999986703908926),(1263,1071983718934585510),(1264,8634076146574324023500),(1266,120409141239986),(1267,1085498367919587497),(1268,13356005721448725102666),(1269,1121528813870252208),(1271,1135035757280059467),(1272,136904768463029),(1274,4722645736836559159318),(1275,194069171617862),(1276,9187573052624927908041),(1277,120409141239978),(1278,76473745659147929032982698),(1279,9335151511563212128460),(1280,27918336062),(1281,1035926881885814886),(1282,4722929496601989447742),(1283,576493191252230170),(1285,117659959410751),(1286,1121529914053157077),(1287,132507124932784),(1288,1139547611231748280),(1289,8929061902373466046630),(1290,136904768413865),(1291,8486331036855090659496),(1292,1026919682966675591),(1293,16913219677),(1294,62129655578716),(1296,16175161566),(1299,1914089222441812010),(1300,8781654599462743826601),(1301,1121529913046130869),(1302,15772475614),(1305,576493741612023834),(1306,136905574195431),(1308,1135029165982171229),(1309,623997044361407791257462669479),(1310,1053939631262097546),(1311,138555110088899),(1312,563009332418404381),(1313,8670969634171383144587),(1314,1837523628649365529),(1315,136901480063142),(1317,1080990361251618863),(1318,9187564043223428407462),(1319,1504258906229702730),(1320,1504264404861640778),(1321,1121528813870252205),(1323,1058448728514699406),(1324,4612194984016132833342),(1325,67102541131552519649050758),(1326,133603213615274),(1327,16241401970),(1328,1135035763588415581),(1329,71335294344913888814252206),(1330,4722848418062922137614),(1333,70730351788197524685349002),(1334,8191336255710456561799),(1335,1116996623987441784),(1336,139104060407995),(1337,999920078252826651),(1338,1504258905759424519),(1339,1139547611030405333),(1341,4722645732437975711782),(1343,9003105606937009922230),(1346,233651187531790),(1349,9003105606937009897652),(1350,71938244396500788295458962),(1351,1666466560019808338),(1353,133605361377430),(1357,2535581007851665260734022372622370),(1358,75264229480686291741327529),(1360,122060220317779),(1361,8892402629447505019053),(1362,12214804534),(1363,1612345848116297815),(1365,1089975026223218802),(1366,139104932823221),(1367,139104597401773),(1368,8781713157805590683853),(1369,131953543487662),(1370,1949911),(1371,16175128791),(1372,16175161559),(1373,113652604392412726822567977),(1374,114852675792886373922201692),(1375,122060219768903),(1376,104580274719358654180048967),(1378,8929224050653896802502),(1379,1085494518957662409),(1382,1135044011537342665),(1383,1085498367919333552),(1385,139104933019868),(1386,8929070911222122463402),(1387,1139544311555596466),(1388,183624683593798),(1389,8892402629997261062344),(1390,1135041812513849533),(1391,16175128795),(1392,183623408033806),(1393,15973703895),(1394,4103505916690493054526937070523963172245274690),(1395,1630361895557636173),(1397,136905372786883),(1398,131407344902371),(1399,139100771664026),(1400,111230326070596813047152687),(1401,1089975025887764626),(1403,8929066404872709161106),(1404,623994324130726197704858771626),(1405,5132066196407472442720089462472873),(1406,70729097265498520244568235),(1407,76171182131326297667141807),(1408,129205167038618),(1410,4612231017210392854588),(1411,1121530461124231337),(1412,1558366974286454810),(1413,8781695141208057888968),(1414,75264524673637914204881096),(1415,102266795712559),(1416,13087326224),(1417,9335079424828693086347),(1418,103915527143470),(1419,12765664863547799822362),(1420,1139539913106481325),(1421,1139547609687875765),(1422,8929070911221921120426),(1423,5132056293491953151427970235547828),(1424,1090000867967975594),(1425,73148203431966121018425419),(1426,4722888963654916128830),(1428,1121529913046393045),(1429,15772475607),(1431,1121528814340243625),(1432,626470506440742850863264497852),(1433,1094496769671348371),(1434,136905507012789),(1435,851282596369686674),(1436,132506990731433),(1437,1094477525197996179),(1438,8781713157805590659281),(1440,93694961032856553415557145),(1441,1040432681274704047),(1442,139104932528309),(1443,1080963977804906559),(1444,1139544312226742453),(1445,2974031),(1446,1504246260704862225),(1449,78624343506991),(1450,1058448728716075162),(1451,114852675792881974466011165),(1452,1558304301117038618),(1453,1026919682966642856),(1454,1932092074401251350),(1455,2535600816102142132265419658395682),(1456,4722888963653842223154),(1458,102816485294234),(1459,199018785882147),(1460,12214476854),(1461,1094495120404390089),(1462,1058449279075868826),(1463,999920078253801619),(1464,1049464069583937707),(1465,1094478076094660755),(1466,1049465169229701254),(1467,1121529913046163637),(1469,851283146125410358),(1470,103366643761299),(1471,6125881966531734112003490744246286),(1472,626466576841461225469494444186),(1473,108203104088588605979025455),(1474,15680799886141133815856),(1476,1089998668675989575),(1477,15975159617400802197518),(1478,14027415752),(1479,873796744135131270),(1480,8966135548799832473746),(1482,1094498968963571890),(1483,1094498968963571893),(1484,132506050838574),(1485,73450582456316567458594962),(1486,8929066404873044705419),(1487,139104463233197),(1489,981902926401323098),(1490,69518621698681120282239015),(1491,71939683490265104851001514),(1492,1504261105520877582),(1493,1139544860774793404),(1494,1080966169043017775),(1495,15369437304),(1496,1085494517749383337),(1497,1094502817254269082),(1500,29922832695026112912244742),(1501,132503702012077),(1502,1049460773398061206),(1503,1071963376492863661),(1504,134706416558269),(1505,68915929865480813361356946),(1507,67103316034426200692703366),(1508,8781690634856295686279),(1510,120410684416142),(1513,117659959222411),(1514,15705227370),(1515,563012083009437744),(1516,136347495292943),(1518,133605361377415),(1519,136901815607472),(1520,4612208498113751007292),(1522,1504258906229702670),(1524,579413066993516285054074077322),(1525,1085496717980573866),(1526,6863008549519725232191),(1527,120409074057386),(1529,981886985562701887),(1531,3394610781114079592462),(1532,71939498793112749145948328),(1533,72241435275770306198257839),(1536,71938244450550581296488618),(1538,133055739748507),(1542,76171219038350535755694252),(1543,1071952929991475335),(1544,3948013093976497405969),(1545,2031830),(1546,576511334804496398),(1547,122057536135311),(1551,13356465085861937504303),(1553,995415378779332754),(1554,8634076146023963771018),(1556,76473561178222231981219978),(1557,3948013093976497332238),(1558,1139539913509036205),(1559,8781492448434943377550),(1561,73146948904731627220058258),(1562,15772401839),(1564,1053910490579599466),(1567,14429610126),(1569,9003105614084372316335),(1570,1745105),(1572,16644522042),(1574,1026919682631073959),(1575,2031644),(1576,16644784218),(1577,14430126230),(1578,102260823253050),(1579,15503966383),(1581,6863008546769201127487),(1583,1504258906229432337),(1585,1139543212648366256),(1586,136351656099865),(1587,122060220809371),(1590,1504261105521393734),(1591,1504261105521393678),(1592,96217066496016),(1593,8670987648018593210506),(1594,999917326521548935),(1595,134702792351920),(1596,986406528444915883),(1597,1139547611231781052),(1600,12214526006),(1602,136355146186777),(1603,101717040807999),(1605,8486321992267675230262),(1606,981884786002575423),(1608,9335151511563211866284),(1609,136351119163417),(1610,626471413208682846405227020459),(1611,878300895263449260),(1614,9298276039463032750258),(1615,1085492316847087784),(1616,139103456174248),(1617,1121528814205984944),(1618,2031839),(1620,139100771778736),(1621,74962293209714411527602344),(1623,1139547607473193129),(1625,1139544862251368629),(1630,16913465473),(1631,136901480038566),(1632,1949851),(1633,15571009720),(1634,75263823593755579981947030),(1635,139104395657389),(1636,1121523862846480534),(1637,16241279063),(1638,73450656238788712510881960),(1639,70730536080009972552138919),(1640,15503909039),(1641,13208386729564038815782),(1642,1116996073896149165),(1645,16912449617),(1646,663580),(1647,71939831077705953421156518),(1648,1949839),(1652,130857656164570),(1655,1135033558256771143),(1656,101167351849095),(1657,1966161),(1661,1121530463808970936),(1662,9187577559522485928113),(1664,103366643605651),(1665,76171182144862937689718954),(1667,8781677098768713244814),(1669,1116991675178483832),(1674,71939498833651193173369000),(1675,11437499272096421175318),(1676,1711436585662898236),(1678,1139543212648267963),(1680,13651113095330339184727),(1681,1139547607406141609),(1684,124806650757288),(1686,119859250438202),(1687,102816686661805),(1688,1135041812513841332),(1691,589328374445270578324596711591),(1694,136901815558313),(1695,113643749955257346237980728),(1696,8670843516337842946223),(1697,1099011914909573335),(1698,1504258906229186574),(1699,1585329197415915537),(1702,1094478076094898346),(1704,9335169527061367193780),(1706,5132063722038993922395282962063532),(1707,139104932765880),(1709,626472622208523650349258932401),(1710,76171182144862937689759914),(1713,1058472918575866025),(1714,16711999657),(1717,1094495120404078731),(1719,16913399937),(1721,122608164495538),(1725,14942425704639981224002),(1727,15053106169082238533698),(1729,1585335795895197713),(1732,27717009467),(1733,4612194984015730008106),(1737,8966135553199758000274),(1738,8855491099955487432747),(1740,2535548816574497813501294384840738),(1741,792729753094307879),(1745,16980582581),(1746,16712097973),(1747,132503299317935),(1749,1085464278963937319),(1751,1558295504352665629),(1752,921139219441970303187357696050),(1753,1139547611231649980),(1754,4722884429816101527578),(1755,960671695881713977011655163933),(1756,13872496542763753201720),(1757,120960977617050),(1758,1085495068377850032),(1759,576510785451704349),(1760,576510785451679773),(1764,4125806661722910743014263376384913609589063714),(1769,9187577554025263235241),(1771,76473561128674390548431036),(1772,193530690535516),(1774,14362820666),(1778,138555109081181),(1780,138554572144733),(1781,1585405623943561307),(1782,16913186940),(1784,1585403424383434844),(1785,91282754799894084226244646),(1786,15435874391),(1788,14362820671),(1792,1585405623944298624),(1797,16241279057),(1798,9298212957725321977899),(1805,1080994214576505000),(1807,136905372786871),(1808,9187582062569740214446),(1809,5111783787408652625982233968566452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576964 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59c2cf8baf1625 0x10c05d828b050a 0xa4491421f83fe 0x2df4026814f043e) (w 0x175c0ec822116b6 0x59c2cf8baf0046 0x2ec021828b050a 0xc20a7c1ff059a)) (q (w 0x53c2978b210902 0x2bbc6a681bb14e2 0x7641108b5b048e 0xb3401181670bae) (w 0x2ebc05d81ff050a 0x2ee021828b0b3e 0x53e05d804d0f99 0x7660a781071869))) (q (q (w 0x2ec1458a471c45 0x13cc0a7810718ae 0x2fa433641ff8086 0x33c40ec8a19043f) (w 0x13cc145859f175e 0x10c0a781ff1b4a 0x10c279821e83b3 0x8860fe8c96843f)) (q (w 0x1f641108101043d 0x7fc6d281d9186a 0xa2c65f8273012e 0x7660a781070086) (w 0x7fe021828b045d 0xe3410fc4f71481 0x198434b878b0cca 0x91c69781ff11a6)))) (q (q (q (w 0x2ec021828b1b4a 0x117c0ec8149027e 0x7fe0a7810718ae 0x275c08982ff0631) (w 0x2ec0ff8a3b0b26 0x41c62b828b0b62 0x53c0ec81490086 0x41e0a78107186a)) (q (w 0x17bc1d580d30809 0x1fd4337868914ea 0x1e243f787211002 0x12416f86990ece) (w 0xa4679870708a2 0x41c01a804d04b2 0x94a089c0bb1436 0x21b43fd889b0092))) (q (q (w 0x44e05d81130eea 0x10c14580c11989 0x33cc6fc87068293 0x36940be81491436) (w 0x2ec02680430226 0x37b412984948227 0x33cc6ee804902fb 0x44c22481490176)) (q (w 0xab417282888227 0x240c0c881e9027e 0x10c14582850176 0x4fe08380e30046) (w 0x388451d867d0bad 0x8c2d880e3027e 0x10c1458113050a 0x2f0a011c1070176))))) (q (q (q (q (w 0x32fc0a78b43148e 0x10c145859f175e 0x8c083800b001e 0x41c0a587cc820f) (w 0x8e02680bb0046 0x149c1028d37120d 0xa14011859f175e 0x10c34780430516)) (q (w 0x1b439c404d8046 0x8c3228a168177 0x30e2083c0430516 0x41c10686431442) (w 0xf4298859f12ce 0x201433682b7038a 0x11c14580bb009a 0xa2083c0430046))) (q (q (w 0x4c408381138bba 0x8c01e8a20820f 0xa2c70f879e827f 0x24520a4c0230086) (w 0x332452f84a319a6 0x21d40a4826b0466 0x714298828b0b3e 0x2ec0e886290d5e)) (q (w 0x81c10482470226 0x7ac0218023008e 0x288401485d10262 0xa6011803d020e) (w 0x30433b8c5f1079 0x68443687390c5a 0x284c1748a4d0176 0xa2c1398531052e)))) (q (q (q (w 0x11c0898875100a 0x8ca083c0430046 0xa2c2cf82070412 0xe0a0a4c0230086) (w 0x336c322883d19de 0x3d432488c70182 0x52433682b70176 0x201409f8875020e)) (q (w 0x13401180470226 0xa41398cbf041a 0x1345cc80430516 0x2a9a011c023007a) (w 0xe8c48f40298d62 0x2f9201ecb6112a6 0x1aac2b640438cee 0x37b4214874c809b))) (q (q (w 0x41e1ea845107de 0x792089c5870df1 0x2dc42a6413f9aba 0xda42858b3d0aa2) (w 0xeec11885708293 0x53e4f7884c8297 0x266c17441a18bba 0x52412441d98b9e)) (q (w 0x144c19c83988293 0x27220f4c54f0aa6 0xe020ffcdb3037e 0x8c00042219696) (w 0x8ce0318384845f 0x16ea11cc38d0ffd 0x28ac0e042038406 0x4642b842478b12)))))) (q (q (q (q (q (w 0xf8420d8b8f012a 0x30c1db802b06a6 0xbbc335426b8896 0x27d2139c37f06ba) (w 0xd1c4e042898156 0x1b45fb428b8682 0xb1e2c289d2852f 0x13544e542df86fa)) (q (w 0xa04011876485ff 0xc7409d848286d3 0xdfe4d080ec863b 0x1cea1d1c44b1665) (w 0x244c4f5436986d2 0x1a44476873700de 0xe241c583f507f6 0x1c8c3838711070e))) (q (q (w 0x1be38a87190e56 0x34c0d281c90309 0x136c4d1801d01ae 0x1af42fb8c6d16b2) (w 0x1a6434e866f0d12 0x1ccc67984f70d3e 0x6161a384370e46 0x34c0ae8455075d)) (q (w 0x1ac430a8b590d6e 0xfd41f783fb0d22 0x1c3c1c4838b06f6 0x1cbc38389dd0e22) (w 0x1c8c0c2853100de 0x10dc2ee82950e56 0x2b32037c715068e 0x112c445415d8aae)))) (q (q (q (w 0xfbc33b8727070a 0xe7c390806f0e22 0x10dc2ee84030066 0x17743c78715068e) (w 0x6143378c6e8067 0x33cc34f81730d32 0x1ca037c4370e66 0xe04636801d0bd2)) (q (w 0x35c06986990cde 0x1ce1a3899108a2 0x79439a8b7318e1 0x33c0ba8559056e) (w 0x135c26d85b90b7e 0x1af4472840316b2 0xd1c34c869b0d12 0x1c9c0e5890681af))) (q (q (w 0x37ac10183ef1a2a 0xe1c2a884f501ae 0x149c102871500e6 0x12416e871d0e42) (w 0x1cb4011871f0066 0x17742db87190e46 0x27aa019c06f086e 0x1f2037cca306da)) (q (w 0x1814462862b01e2 0x9441be4073872e 0x36cc30d82c7126a 0x3c63118c9e81af) (w 0x28120c2ca7f0b61 0x11543fd41a58bba 0x322c3f241c98ffa 0x2942b985e684a3))))) (q (q (q (q (w 0x1dec21885f30846 0xe5c315853903f2 0x1b3c50083950e6a 0x200420380490d32) (w 0x1fa443b875910d2 0x21643d6882114be 0x2eaa052c1a30a32 0x27c45c82b3081e)) (q (w 0x1614304890d079a 0x13d449d80a503fe 0x6fc0db851509be 0xf34207843e814b) (w 0x18921b6c5cd0ad2 0x22cc5aa439582fe 0x35e0ff80d68757 0x148c2848ab10491))) (q (q (w 0x926164897083ff 0xe645c6836b0831 0xa721b5cb6b076e 0x1bb42c144078bf6) (w 0x2164690882e881f 0x10462368467107e 0x30e201ec03d1401 0x6f220cc5e10bba)) (q (w 0x67c2d9800316ea 0x814346849f036a 0x1d920dec527120e 0x1d9c15f802304fe) (w 0xeb213fc75f0ee2 0x1d94368825f0112 0x6ac2f98023047e 0x23c22b8be10f66)))) (q (q (q (w 0x174c38686410dbe 0x1bc42d48d3f0962 0x23b4353867b112e 0xfdc2268d7f1af6) (w 0x10bc219836907da 0x1da43af877112ba 0x1df42ba85b70bbe 0x2d7c11f811a8357)) (q (w 0x177c2d48d3f0962 0xb1208dc5030aea 0x46c121827f052a 0x140433186570ca2) (w 0x2c1419e86df0a06 0x1da43af87710e1a 0x1bc42ba86ef0bbe 0x177c1f983f7112e))) (q (q (w 0x13b208dc1ab0efa 0x15cc68c41ab95f2 0x2fc05c867e847f 0x350c36a82b284ff) (w 0xedc225841b1722 0xce42b28ac6857f 0x149422589d10622 0x28d448d831113f2)) (q (w 0x1494507806f141a 0x151a162c4b715d6 0x16c219ccc4d1a52 0xecc2c383e1009a) (w 0xecc32c404d8896 0x46219ec44b060e 0x1bdc05f80b901ca 0xda622583b71526))))))) (q (q (q (q (q (q (w 0x112c188811307b9 0x41408183368227 0x40e2968193186a 0x320219bcb0f0f75) (w 0x21d6c02305ba 0xd221d9c02307ca 0xc5400f80d307ea 0x15200fc38f14ea)) (q (w 0x7d40cb807d00ae 0x2e405f87e71126 0xecc51080fb0202 0xc4c1d680010896) (w 0x1b41a0896f0706 0x1a8c30382dd0d02 0xe3c22886990cde 0x17441ff8a1b0e3a))) (q (q (w 0x15601183370b6e 0x15e1a38ac118d9 0x19bc3808a210f96 0x15422586990d12) (w 0x286c38e838f08a2 0x16dc01185d107fe 0x1d041f780230002 0x1243a2405580aa)) (q (w 0x40e02a810307de 0x37d20cbc2e51a29 0x1a4c02a41038206 0xece5c48382875b) (w 0x8c08183ad0001 0x112c05f8a6c8207 0xb3c0ca878a875b 0x8c0248c5b075a)))) (q (q (q (w 0x7c3a243ad8a56 0x1a6433786890706 0x10a42e88c1508a2 0xe3c02487f70f12) (w 0x1c841d188010ece 0xeb405c8c3f00c6 0x11dc02a804907fe 0x118200fcdf90206)) (q (w 0x814683813f14ba 0x4fe0c9852b0dfa 0x118407e82fb0755 0x4fc03a807718e6) (w 0x40c23b801f19d2 0x15429585b707fe 0x1240e58ddc803f 0xadc4608d468207))) (q (q (w 0x1d9c47882e90066 0x1542e883ff03fa 0x7c3fe84f70206 0xb5c69e43a38092) (w 0xba216bc02317da 0x23146a343ad93e2 0x7ac4d180330dae 0x7c3fe838d075a)) (q (w 0x40c1d182d70ece 0x23c402485b700aa 0x241a16bc04907fe 0x1ffc102852713b6) (w 0x15402485b705ae 0x6f216bc103003e 0x28720dec023096e 0x6f43ff84f711e2))))) (q (q (q (q (w 0xffc08182d70946 0x7c3fe80550b6e 0x21ca081c9650092 0x2f541fd81cb0b66) (w 0x58416181a6837b 0x7401c808d01ba 0xefc26d85390b7e 0x31bc5ac840316ce)) (q (w 0x1af42fb88e518da 0x1a7434d866f0d12 0x7142e880490d32 0xffc50d801f00aa) (w 0x11a42db853119e6 0x1a7c00ec4f7068e 0x286c00f84a3037a 0x287201cc3ff0b6e))) (q (q (w 0x16dc1ff8a1b09ee 0xb0c11f85b081bb 0x1a6c43981d511ca 0xfe450e81f90396) (w 0x351c30683fb07ea 0x3743bb873117aa 0xffc2db8a1b003e 0x7406e40398072)) (q (w 0x7c2e8875508a2 0x14c467983ff1436 0x200ec0390b6e 0x2ac05881090896) (w 0x7c01987308073 0x37622580568067 0x130c2938197120d 0x214c0de886f10e6)))) (q (q (q (w 0xfbc00081cb01ba 0x1a64344866f07f6 0xe3c01185d108a2 0xffc50d801d0066) (w 0x16dc02a801f0206 0x1c5c01b87768067 0x124019875f0ed2 0x16dc50d801f0ba2)) (q (w 0x2ad4000403387fe 0x1d6c0e588b0806f 0x104c0cb83cb120e 0x18c0f28187181a) (w 0x1cec61582050a4e 0x1d443aa87150eae 0x40c00f80550066 0xcca00fc01d0b6e))) (q (q (w 0x177425a4033840a 0xfe413c857880ab 0x1d6c3be87c90792 0x217441287b1125e) (w 0x2ac3c141a78fd6 0x1c3c4fa8c13118e 0x33840f241bd925e 0x69a0eac7a302ea)) (q (w 0x149c1c781bd04fa 0x21cc0bd804903aa 0x1e8c401829b019e 0x69e3ad80230fd6) (w 0x22042fb842303b1 0xe5c10f870f0e0e 0xb9c1728879125e 0x1243be81a7040a)))))) (q (q (q (q (q (w 0x1cdc3d188731006 0x43408884d8834f 0x6ac6ae8afe837b 0x303a0d5c1930a56) (w 0x38c08c41d5829a 0x2aac5be82b303aa 0x11840c9852b1ac6 0x332c41c41d58356)) (q (w 0xb743808c7903b3 0x7442480230fd2 0x200415a853110fe 0x200415882cd0092) (w 0xb743e741f98092 0xa9401187e9009e 0x124400853110b6 0x1244008aef03f2))) (q (q (w 0x27c2a48af6843f 0x1f3c0ea8b9d184a 0x112401187e905ba 0x87c43f801d1092) (w 0x124400853103f2 0x7ac5c2869c803b 0x2644174862b0516 0x1dec39a88490856)) (q (w 0x8c56a80e719e6 0xaac06785310ba2 0x740248801054e 0x21fc0c9897e83ab) (w 0x2124608801f10e2 0x1f3c073877b0e6a 0x75401187e905ba 0x124400801d019e)))) (q (q (q (w 0x1bf46088870803b 0x33c07380fd1092 0x1cd43bd80491002 0x1fa416e87cf040a) (w 0x75600e88770046 0x212411683ef1071 0x75447b887f003e 0x1fa416e87cf0eb2)) (q (w 0x7e602488010046 0x241c0e589b11825 0x149c42d82a5030e 0x12440081f9040a) (w 0x18ba10fc01d10ee 0x10dc60a88490682 0x79443f8063003e 0x1dec39a821f15de))) (q (q (w 0x8c1028da700fe 0x12440085d10a4e 0x7540fc801d10ee 0xb7401187e8803b) (w 0x76200ec01d0f9e 0x221408481d58896 0x8c11b80df012e 0x12b42d8887c83f3)) (q (w 0x7e60fc824f0496 0x21fa10fc01d0e11 0x10ac21b884902ca 0x7e452f821f0ef6) (w 0x347443f416590ee 0x31bc211842910e2 0x23142c08e0b08a2 0x7442487110cee))))) (q (q (q (q (w 0x279210fc1650f9e 0xfec43e871b1556 0x7e410f81650eb2 0x382c6e0416594be) (w 0x20044248a5f0ef6 0x3ec1f2416582ca 0x108c189841d1072 0x1c1c1c183411996)) (q (w 0x1cd4705858115c2 0x1f3c00e87110cee 0x5960b2844914be 0x106c1a084230a09) (w 0x30d40b241f98842 0x173c05285d6843f 0x1cd41cb87070846 0x8c0d8857700c2))) (q (q (w 0x11dc0b282b71a7a 0x14c410f801d10ee 0xa2e05f81d8847f 0xa2c32f80b903b1) (w 0xad4115804083b3 0x38c0058a5f15ee 0x1060b281d90322 0x76632f809514d5)) (q (w 0x21fc00e8e0b04a5 0xa2e1c682528457 0x8ae2db822b0ef5 0x154214dc8bd1661) (w 0xcce56782d78cd2 0x11c1d1c4ad10f9 0x76a1d6c22b10fe 0x1dea210c12302d6)))) (q (q (q (w 0x1a6411f8ccb0196 0x8ac43f8a5f112e 0xeb443b8869003a 0x32c52f8a328197) (w 0x1c1c215877a8197 0x782115ca5f003a 0x197c065802d02ea 0x59430b80e51002)) (q (w 0x18c5b7841d019e 0xc4c44383830682 0x1c1c211870f118e 0x21240ea8a5f003a) (w 0x11e420b40cb8456 0x8fe27c8ad915ce 0x34405182150121 0x1fa40ec80350bca))) (q (q (w 0x23b421c80c1017e 0x1eb4196831b010a 0x16dc1e488591042 0x200405588391092) (w 0x76201ac1d50082 0xd0420e80bf01ca 0xf741cf8035110e 0x174c41c80cb07ca)) (q (w 0x21a411f859f0846 0x8ac42485d70a5a 0x754383887102ca 0x1b3c38788c70d82) (w 0xd600e8a5f112e 0xd41ea8b2314a1 0x175c296886914ee 0x108c38788c702ca)))))))) (q (q (q (q (q (q (q (w 0x297c0ea801d0e0e 0xe8c11588490a62 0x21fc129877a806b 0x75410f801d006a) (w 0xd41d68876806b 0x14ec14789b2806b 0x7f410088770aee 0x225c3678165040a)) (q (w 0xd40f58a5f003a 0xea00ece0b0746 0x277c03840358536 0x1d7400f874c8077) (w 0x1c633a8c6c8083 0x17ec32a8dab0539 0x23b2042c2170c82 0xc42048c425084e))) (q (q (w 0x138400e404d809a 0x3065ca801c8147 0x178c3ad80470ead 0x29cc5b040cb8bc2) (w 0x1d720b2c21704da 0x1d320eac5dd0196 0x1a640738689162e 0x33c38a801d0c56)) (q (w 0x8566aa8c9083b3 0x3f403b88b311ed 0x58c2c686fa843f 0x23bc13881690556) (w 0x87c0f3422b859a 0x300455a81910456 0x87e16682e9177e 0x350464885851825)))) (q (q (q (w 0x1822115c527059a 0x266211fcdb3047a 0x24ea11ec23d0ace 0x8ac0c389c7047e) (w 0xb3417480230d4a 0x2430e421f843e 0x8c0008013001e 0x87c17d82f90c12)) (q (w 0x29742c68c94843f 0x81410081fd02c6 0x126a10fc2cd043e 0x126a115c2fb05ee) (w 0x2db4295896d0062 0x2db2018c999059a 0x1b1a11fc2cd01c6 0x8fc08b814d01fa))) (q (q (w 0x2df4115803108c2 0x32445b68193055e 0xc6102821f059a 0xac41d381d71981) (w 0x58c01882cd049e 0x3fc4a540318402 0x5a408281e6829b 0x149c3dc814d17f2)) (q (w 0x4f456a8193042a 0x23bc011803105d2 0x1462018c21f059a 0x8c10f8031030e) (w 0x4f62f187e68063 0x752065c3ef0195 0xe94371414d8162 0x32c01e8c8d08a2))))) (q (q (q (q (w 0x296c2ea844902a2 0x834002801319e6 0x7409188f71866 0x118c5cf818d0002) (w 0x35442d584230ae6 0xb340d982e90252 0x63c45d81b714e2 0xf601880230a32)) (q (w 0x1c1c5a383ef03b1 0x40658cf30002 0xf42118b9f0062 0x8c28c81b714e2) (w 0x6cc2c28cd4807b 0x32e16680231176 0x32a40dd8c7b1825 0xba0b4c2cd007a))) (q (q (w 0x235408c84910926 0x38c07e80fb0bae 0x2df409180ff13f6 0x1824557845f138e) (w 0x5a41498db30b0a 0x32c4e382af047a 0x8c0948123007a 0x24c053402f859a)) (q (w 0xa3c12b403d87a6 0x5b40b785b48127 0x24c053c163195e 0xf616682b1007a) (w 0x4941258e1b1951 0x11c32d803d014e 0x24e2248a5a807b 0x58c657816d136d)))) (q (q (q (w 0xbc018803d0b22 0xf62f188468063 0x32bc0b6816f1985 0xbc0188b1b02c6) (w 0x2c7c27183a6805f 0xc6011899914e2 0x29e3ab80b10fcd 0x88a017c02f1825)) (q (w 0x15040b1854b0556 0x5a616682090a46 0xca402385e31b29 0x178c20c416d8f76) (w 0x5b42ee8e0c8377 0x17743db416d838a 0xdb4576891a83af 0x161463d8db306e2))) (q (q (w 0x2bbc0d88b1d156a 0x35bc49782cd005e 0x5b40ba81d98046 0x87e2ee886c842b) (w 0x88e02385dd1051 0x1ce211ec5dd10c1 0xb240eb423f8bba 0x24742ee817884af)) (q (w 0x5a42eb41798046 0x112c0e28215040e 0x5d465e8aef005e 0x1b341f0416982da) (w 0x32a456a80ed1332 0x27ec22580fb02d2 0xb34017897f15de 0x5b40ba8023197a)))))) (q (q (q (q (q (w 0x18f41898a8482d3 0xba413b825d07ca 0x8342e882a701f6 0x1c6c0eb42718896) (w 0xa6e52e8047138e 0xa6c07381a104e1 0x26f410f813900da 0x8fc0b6817502f2)) (q (w 0x5a410a80470896 0xa9c56a82e884e3 0x271c0eb429b8046 0x1c6c14d82ab96ca) (w 0x11c0b6817504e2 0xaaa138c21502d2 0xe1214dc0470e36 0x1b418b825d0ce6))) (q (q (w 0x68413b821f0272 0x3fc07382e9137a 0x9c4000829b054e 0x5e401185d1041a) (w 0x11c11f816d02ea 0x2b820bcc21502d2 0xad403680e70342 0x8fc0b6817502f2)) (q (w 0x9c610a8169008e 0x19c434585dd0bf1 0x33c0738a1b04e2 0x11c0b68175056a) (w 0x9c60bc821502d2 0x37b212bc2cb04ad 0x8540b4804707aa 0x18c01c429b8bba)))) (q (q (q (w 0x93c67e42a784ca 0x5e4173820703ae 0x8c14d80010896 0xa6e10a8169008e) (w 0x33c66d81a1052d 0x213450d823f055a 0x17740b6817513f6 0x5a610a8169008e)) (q (w 0x8540bc82090535 0x5e6172827082db 0x5a60bc816d02d1 0x5b6312888f1705) (w 0x5e601185dd0fd9 0x5e210ac9c302d9 0x150c01b8271829a 0x99410a801d166a))) (q (q (w 0x189409c86291196 0x93c67d821f02f2 0x174465e81d7051e 0x8240f5820d0046) (w 0x1d8c2eb4215840e 0xe406780f6852f 0x1ec0408063089e 0x324063827d00b2)) (q (w 0x1ec43be80ad015e 0x754137882510ba 0x232c302825d0bc2 0x189c314862d0c22) (w 0x24740f585d1039a 0x16611d8023008e 0x16409c8ab71249 0x854023891d041a))))) (q (q (q (q (w 0x16601181690376 0x1ee011814d1239 0x23fc01180590002 0x5a40dd8215008e) (w 0x254202cc209040e 0xa8c15e80d501a2 0x73c31388cf01ea 0x1744099813717b2)) (q (w 0x1ec442e8825041a 0x26a2040c0471006 0x2043be40af8ba2 0x2474057823b0376) (w 0x5a41068023008e 0x23fc0f5802f0bc2 0x5a40dd8215008e 0x2adc02c8209040e))) (q (q (w 0x1640578139124a 0x6ec10a8047123a 0x7ac10681690046 0x20623a86ca80b3) (w 0x28f2057c0591add 0x2c744d580c98016 0x1234011833f0362 0x3d4559823481eb)) (q (w 0x714011892f091a 0xb5a02cc0af00b2 0x2f62057c3050a26 0x3de0e980f58bc2) (w 0x4e412e863d11ae 0x24742e88525124a 0x2ad4609414d8046 0x5a4023814d039b)))) (q (q (q (w 0x1641748277041a 0x2c46298000829b 0x1364362864104be 0x22e404f860908a6) (w 0x13d40a381d90d56 0x9dc10685d118f6 0x8c09e81bb0496 0x85649781d50522)) (q (w 0x1fc0178d0118a5 0x53410a8235046e 0xba412581690046 0x1b411f414d80b2) (w 0x17444a64215829a 0x149401d8a528477 0x8ec0988139043e 0x5e414881d7042a))) (q (q (w 0x9dc1258d6f197a 0x164106816905d2 0x1784401403b829a 0x5362ee880480b3) (w 0x182422f8dd31a51 0x2cdc11a809f0b0a 0x24bc6b782cd05aa 0x2a2a10ac24d0046)) (q (w 0x2ce427a85c3183e 0x190a11dc2cd0046 0x8ec4928139054e 0x192432386c11196) (w 0x16404d829d03aa 0x2cdc11a88ff123a 0x174416682d5008e 0x93415b820d0046))))))) (q (q (q (q (q (q (w 0x18c01c81d48477 0x8c2e8864304ca 0x188c22d81d684df 0x2424137429b997a) (w 0x2cdc0a6809b053a 0x5e415b820d0046 0x9bc38d825684df 0x5e414d821f0272)) (q (w 0x6ec10a823b197a 0xee0b4803b049a 0x213211dc71b1979 0x1b42ee8cdb07c6) (w 0x8fc0dd8b951436 0x93601d8571073e 0x934137c3ef0001 0x75423b845f0046))) (q (q (w 0x85c0368642854f 0x6ec11f82a7003a 0x5340bc8139056e 0xa6a12bc23b04ae) (w 0x95c10f84b713e2 0x2cd42314257997a 0xa6e01184b70afa 0x1b740a689e50341)) (q (w 0x137401d85af0ae6 0x6ec59a801d08aa 0x87c31286271312 0xba40f581c50536) (w 0x5e412b8cbd051e 0x369400e42a782d2 0xa9c251816d0557 0xba40f5829b043e)))) (q (q (q (w 0x6ec0b481c5051e 0xa9e12b8179197a 0x842156c03b0ad5 0x1a403280ad021e) (w 0x74c131825d00cb 0x7c435a88e10c82 0xab400e816d1706 0x88c13b85ab03aa)) (q (w 0x68c10382e9047e 0x117c10f81d70272 0x174425184b70986 0x8f465e81bb02d2) (w 0x1a6153825702f2 0x43e0dd81a109b9 0x98c12e81f100c9 0x2384320862503a6))) (q (q (w 0x5344f2810f0d8a 0x88c13b81d50a7a 0x4e422a82e9047e 0x75c10f81a3040e) (w 0x155c231871b0afa 0x5a40e280230ba2 0x8f40dd85310076 0x95c65e859f02f2)) (q (w 0x9340004065854e 0x5b60bc80230162 0x98c31e88d71291 0x8fc13b81d502da) (w 0x117c0eb820705d2 0x174423b81390476 0xa9c12b817902d2 0xc420b6c065003a))))) (q (q (q (q (w 0x98c09889df141a 0x75436280b10c82 0xba4000810f04ee 0x24442a9845300de) (w 0x2bac07882c5141e 0x5b410f85250afa 0x8c2e88065003a 0x5e465e8169038a)) (q (w 0x19603482a704ae 0x1732034c5710039 0x23fc18882d30b2a 0x237402385150a26) (w 0x2ce44c088fe80df 0x209a087c06f008e 0xb342a5416d8bc2 0xb5416988fe8343))) (q (q (w 0x88e5cf854a8423 0x354211dcab5005d 0x494023823d8aae 0x18b40218000847f) (w 0x1b421f81d306d6 0x15546de83870996 0xccc2ea82e902e2 0x742e785cb07a2)) (q (w 0x8240b685d1047e 0x247459c89250272 0x15fa021c023008e 0x33c00083411342) (w 0xa845f2838118de 0x189c31688cf0cee 0xe1c265806d03a6 0x8c48e81390ba2)))) (q (q (q (w 0x2ecc3d7857e82e3 0xa844b480cf0002 0x189c31488cf0d5e 0x3dc2518023123a) (w 0x8242e881710aaa 0x247459c89250272 0xb3402c82b70046 0x11c0b481bb0086)) (q (w 0x3d432140f780ca 0x8c48e8139042e 0x5c407b801c82e3 0x16415b8b39124a) (w 0x5a40dd8043059a 0x304a021c065008e 0x1db41a3857f172a 0xec0b485d101ea))) (q (q (w 0x4e402184f50376 0x8c0328047123a 0x15fa07bc47708be 0x136a0b8c3471222) (w 0x5c60b882218442 0x13d40dd816901ea 0x2ec41c385250086 0x19402380f7124a)) (q (w 0x8240f440f78412 0x74c35f84d883d3 0x8262e8813908aa 0x149425d81e9092d) (w 0x118c07a8209124a 0x10c27a80f7003a 0x11c48e81bb02d2 0x5c2021c02300ca)))))) (q (q (q (q (q (w 0x11c0dd8169070e 0x60414940f780ca 0x3dc2a2853f05d2 0x11c02182110046) (w 0x1ec1ec40f780ca 0x23fc2c6856f073e 0xc5c4b484a307b6 0x1abc2bf8b950002)) (q (w 0x7431483470d06 0x4e410481d30eda 0x5a42e8845f124a 0x8c48e81bb0076) (w 0x3dc03280470086 0x136422986ac80f7 0x7ac0e786271312 0x7142e884b90aa6))) (q (q (w 0x10c01181bb02d2 0x5c603d852501ee 0x1b0c09886770941 0x17441a384db0eda) (w 0x2e7c08741818a4a 0x118c0c0857f0876 0x5b40dd81690aae 0x5c40218065008e)) (q (w 0x3dc03d852509a2 0x23fc10380ae821f 0x5b44dc8ad70622 0x1ba0c0c0470422) (w 0x7ac65580af02b2 0x136436288e1039e 0x43c00e818108a6 0x1ec292817109a2)))) (q (q (q (w 0xec0b485d101ee 0x10c108816d0376 0x15fa037c065008e 0x6ec4c9898b1752) (w 0x23fc5a484cb02da 0x1ee0238211040e 0x15cc2a586dd00b1 0x1ec49284550b96)) (q (w 0x24740dd803b038a 0x73c31686770046 0x740b485d103d6 0x13d410388ff1692) (w 0x10c10880f500de 0x16203dc065008e 0x15cc2af82170a96 0xe1c46484cf0b96))) (q (q (w 0x254c5a4801d00f6 0x81c0e788ff0c4e 0x5a40e285d103d6 0x8c48e81bb0076) (w 0x84407a806f09ea 0x1ee03280470086 0x2e7c2e58c7711fd 0x2be2ab80470422)) (q (w 0x745a4821911fd 0x1bc27a807b015e 0x8c021821101ea 0x24ba021c065008e) (w 0x19617480430522 0x253c15180ef0539 0x2eaa037c34b00fa 0xde42c288bf076e))))) (q (q (q (q (w 0x1954053801d0002 0x4f449785d104c6 0x1bc464407b8046 0x1ec099813719e6) (w 0x18b446788cb0c0a 0x17440e786270c52 0x6ec13b803b02d2 0x21541748023027a)) (q (w 0x68c3998779103a 0x24bc0d88065131a 0x17c4522406f8086 0x2ee203ec34b068a) (w 0xa7426e80d50572 0x19c42fd89890546 0x2b403e8ae10cf2 0x8c09e85d104be))) (q (q (w 0x207442a87a903aa 0x31ec27a822080fb 0x85c4a7801d0696 0x34415c8950815b) (w 0xe04151829d0696 0x18f431c88c7119e 0x4dc67980ad00fa 0x4f40dd827702d2)) (q (w 0x21543d482e90046 0x1944c681a3103a 0x1ccc0f8892f0362 0x18ec03d40658086) (w 0x1ffc03780650032 0xec2e885e30ef2 0x66174804304ee 0x32c2e78c0518cd)))) (q (q (q (w 0x25fc47b854b036e 0xec0e28019005e 0x2bf44bf40198baa 0x1be2f187fe80cb) (w 0x2ac05883e10001 0x1ee011813d0baa 0x36c06a82bd1771 0x97c09981370486)) (q (w 0x4f431488cb04ca 0xa7415180230086 0x17440e78627119e 0x1ec0ea407d82d2) (w 0x15841cf808d00fa 0x1bc10b82a30abe 0x24bc09e848d003a 0x10c19f85730046))) (q (q (w 0x73c3138953119e 0x1940b485d103d6 0x660e2803b0032 0x6403dc0431add) (w 0x24345768a108033 0x2362f1898c80fb 0x292c25f8cf30765 0x4e446b88c7039e)) (q (w 0xa7432186490262 0xa4403e801d042e 0x6ec09e806f011a 0xec0b480230ba2) (w 0xb5416682b70086 0x6600c807b05a6 0x6600c8043125d 0x10c00c85e30789))))))))) (q (q (q (q (q (q (q (q (w 0xee2f188668033 0x10e06c89110079 0x7542eb844b04dd 0xa8a00cc0190046) (w 0x345c31c88cf0086 0x2eaa03dc0b1042e 0x22fc6d98911079a 0x36c03d801d0b0a)) (q (w 0x1614243837c80fb 0x178c40f40ad921a 0x32e2c68cb2815f 0x3be15c8213053d) (w 0xc4207ac24b05d1 0x11c6d288fb159a 0x43e147808c81ef 0x9940acc2670c79))) (q (q (w 0x5c62ee884c82d3 0x28820c0c5dd1055 0x2eec23082e914c6 0x75c2c382070a1a) (w 0x16ac26180f70622 0x640e284c1096e 0x3de23a80470302 0x6de29182071545)) (q (w 0x7a6148828f03ad 0x6407b81b70b66 0x85c0b440f7808e 0x8c00085d1029a) (w 0x5a602381790272 0x128c0b48d731441 0x191410f80190b66 0x7a4011800104e2)))) (q (q (q (w 0x9542c4801d008e 0x5a455c801882d3 0x5a602381d70102 0x16ac1b2893905d1) (w 0x148c10381b7128e 0x2cbc0b441f18616 0x148c07b850b03e2 0x3de02381810032)) (q (w 0x3dc02381e90b61 0xba40da8bea82d3 0x7c60b482070032 0x1acc0008677149d) (w 0x114c230847f009a 0x13bc1a0836503e2 0x8c5dd82e9036a 0x148c567812b0302))) (q (q (w 0x6c1c381b70946 0x81c651821f0272 0x5e400c81690a1a 0x2d04000404d808e) (w 0x288435a844b0c82 0x8c2e8845308fe 0x740ac86548303 0x53407b80230382)) (q (w 0x4e40ea81810c3e 0x328c0db84a3043e 0x640bc850d040e 0x13413b804702d2) (w 0x641ff8b3c81ef 0x7062238a2082b3 0x40e0815902e1 0x9dc0ea818101ee))))) (q (q (q (q (w 0x128c10f8139009a 0x14340db8ca30036 0x11c0bc8169040e 0x6e00c80230a46) (w 0x173c026c8d50359 0x646b78a2d05aa 0xa4408740f78036 0x184c21580f8821f)) (q (w 0x25e414f80c70c96 0x85c06d80d91216 0x32a4174806f056e 0x4e401e80f7021e) (w 0x646b78a2d0076 0x31e011801b027a 0x75207bc0ed1391 0x35bc07b801d018e))) (q (q (w 0x170c2d840c78036 0x31c288810f05d2 0x31e00d8d6f0032 0x2d142d9816f0119) (w 0x64288810f01f3 0x35ba0acc01b1ade 0x6c07cc10f01f2 0xf3c17388b682d3)) (q (w 0xd541b3800b0622 0x6cc2e7858f1642 0x5a409582d5155e 0x2bc063815901ee) (w 0x31e00d80191ade 0x31a07bc18f13f9 0x8c07b40c78896 0x47a07bcaaf0b0a)))) (q (q (q (w 0xf8405c80fb1376 0x254c2b0839f0056 0x1bc10b86550c72 0x15cc2c2801d01ee) (w 0xba413b810f155e 0xec09c8d6f015e 0x31c2238019145a 0x3de011801b027a)) (q (w 0x2bea0b4c2a9139d 0xd3423041719266 0x5c4182850f02d2 0xb4c087808d1266) (w 0x6c0578d6f05aa 0x31c2238019145a 0xac03c84fe82d3 0x6cc590840d06a6))) (q (q (w 0x5642e78c7b01f2 0x31c223816901ee 0x6c6b780af038a 0x178c30740c78032) (w 0x7200dc01b018e 0x329451040c785be 0x6600d8019125e 0x814293816d0665)) (q (w 0x174400c8017125e 0x5c6688c128037 0x337a07bc5d10032 0x6400b80230e06) (w 0xd407b823b0ba2 0x5c2938205141e 0x6c28a85d10032 0x149c11d401b925e)))))) (q (q (q (q (q (w 0x6a42e88019002e 0x5c49789070036 0x76200dc5d10032 0x174400c8017030e) (w 0x78407e8782806b 0x2ac05881310002 0x19044638d170caa 0x8c09e86e50dc2)) (q (w 0x174400c801703aa 0x404050811e81ef 0x2f240f2807501fa 0x11541cf803b0a5a) (w 0x2a407b855f0ac2 0x4a405785730b1e 0x7f4679806104ee 0x85c2e88019002e))) (q (q (w 0x2860118047027a 0x33cc030827701ed 0x174400c801703fa 0x1022054c01b008e) (w 0xf4348807b05fe 0xf946eb863f0002 0x12f408081050caa 0x127c0f28131091e)) (q (w 0x2bc09e804303c6 0x9dc09580db0376 0x11c05481d500c2 0x7f40118d3d0b5a) (w 0x6c2e88019002e 0x345c014863c8087 0xe7c1ee80010162 0x131c22a833b0ac6)))) (q (q (q (w 0x10c2ea852d0076 0x28405485ad0946 0x742318235042e 0x4a403781bb027a) (w 0x11c0ea806104ee 0x5c00d80231a7a 0x117a014c5d10032 0x61448d86a5174e)) (q (w 0x174400c80170046 0x7f400d80290b0a 0xa62e88019002e 0x18413b807d006d) (w 0x174400c801703aa 0x8c00d8047027a 0xa8c0678038806f 0x1b9432085fb1a2e))) (q (q (w 0xec2b984550abe 0xdc2968c2903ba 0x31ec00e8235042e 0xa40ba8189028e) (w 0x4a4030827703aa 0x174400c80171a7a 0x1bc0dd8023027a 0x232014c01b008e)) (q (w 0x5c69e80290362 0x6c02385d10032 0xcbc01a808c8053 0x6400b8d3d0052) (w 0xa600d80470ba2 0x14ac00d82e71361 0x23bc2e88019002e 0x34f404640358052))))) (q (q (q (q (w 0x11c2e88019002e 0x16c400d40378036 0xd400d80370b22 0x173c1b3805e8037) (w 0x14440e182d909de 0x14ac00d81fd0316 0x174400c80170052 0x16bc08284128037)) (q (w 0x1a1c5fc892f186a 0x14ac16982d5061a 0x17142e88019002e 0x2a72014c01b05c6) (w 0x30d201ac5af1aae 0x174400c8017020a 0x10e20585d6806f 0x5c00d85c703d9))) (q (q (w 0x17e01485d10032 0xb54107803517f1 0x171c45585c505a6 0x174400c80170a56) (w 0xa6014801b05c6 0x14ac014804300bd 0xa62e88019002e 0x23fc497841318c5)) (q (w 0x14ac00d82d305aa 0xd62e88019002e 0xd2014c0370052 0x33cc5f24035806e) (w 0x10e2e8895a806f 0x6400b844b1451 0x186c00e405f8ba2 0x26c402f8c3480f7)))) (q (q (q (w 0xa446e8bf9006a 0x14ac00d82d305aa 0xb942e88019002e 0xb9400d40298036) (w 0x2241228950806b 0x11a4010818302f6 0x6f41df85630abe 0x1b7c669848309b2)) (q (w 0x192432386b10d82 0xadc4c389791216 0x85c09884f502ae 0x50c49281bb08aa) (w 0x149c210854f19be 0xd401482cd125e 0x8442e88019002e 0x16940d340218036))) (q (q (w 0x1ac43608cd309b2 0x1154014801b059a 0x9142f9840e80bf 0x5ec1e3846d0b42) (w 0xa742b1855f021a 0x16dc02f86490dc2 0x17e22a801b056e 0x10041cf841f0afd)) (q (w 0x1b9426b85630682 0x33c02f80850d8a 0xadc10b84550042 0x7ec27a81570376) (w 0x337c0a189250262 0x24bc29384210a9e 0x5c01a8029059a 0x6c10885d10032))))))) (q (q (q (q (q (q (w 0x84545801c8043 0x153c66f8ccf0b86 0x24bc29382110842 0x6400b82d5006a) (w 0xb4c16680290ba2 0x160a010c01b0046 0x195c68b86eb04f2 0xc4c1f383150156)) (q (w 0x16bc1ad84a308fa 0x167c2db844b02e2 0x232c32486b1015e 0xf1c23682f1073e) (w 0x157c2b981d50ac6 0x115410b86470dbe 0x6ec23189210076 0x49c056801d130e))) (q (q (w 0x5c15b8029042a 0x23408785d10032 0xb4c16a8021008e 0xd2c26e405f8036) (w 0x36c437385e50306 0x242c68b810b04f2 0x418e83a90162 0x158c17881d500be)) (q (w 0x1ac436088cb0dbe 0x8c4c386490c8e 0x85c2cf82b70b6e 0x118c490803b08aa) (w 0x6ec2e88019002e 0x23409380ad003a 0x84023821505aa 0x17e014801b05a6)))) (q (q (q (w 0x36c40bd84070dc9 0x4ec2f286e70bda 0x167c15b85b70216 0xec22a821702ae) (w 0x6400b84631242 0x2b400e81bb0ba2 0x85416a808d024e 0x34406a802905a6)) (q (w 0x8402380db00be 0xc742f2407d8036 0x4340bd86b50bda 0x1f413280430c82) (w 0x115410b8157056e 0x5c23189210076 0x740dd85d10032 0xa410a8127015a))) (q (q (w 0x75405880d101aa 0x11c04680db00be 0x6c16982d50042 0x1f62f1881c8087) (w 0x254c4b98b070875 0x345c31e86390d82 0x43c2368043048a 0x248401d8455015e)) (q (w 0x174400c801708c6 0x49c056801d0376 0x11240678029042a 0x2c403e80d9007a) (w 0x23406d805f03aa 0xb4c16a8021008e 0x18c01b40438036 0xa74098817503c2))))) (q (q (q (q (w 0x19042fd88c704ca 0x85c15b86e50dc2 0x118c490803b003a 0xa410a8127015a) (w 0x2c42e88019002e 0x84023808d03aa 0xd400d82d305aa 0x157c2b98042806b)) (q (w 0xec22a8217006a 0x6400b84631242 0x2b400e81bb0ba2 0x85416a808d024e) (w 0x6c1698021008e 0xd4408e40358052 0x10f437b841d0772 0xd4000817118ea))) (q (q (w 0x33c06c803d0892 0x2b4231892100be 0x36c0468215024e 0x84023810f015e) (w 0x174400c80170046 0xa400d82d305aa 0x2474023813c8043 0x644ce40298046)) (q (w 0x8401440358ba2 0x84023806e8043 0x8402c801b059a 0x7200dc01b059a) (w 0x6c65e4021993a 0xee2b5801c8053 0x6400b82051add 0x35ba01ec01b0ba2)))) (q (q (q (w 0x41401a40438036 0xf4021852703ca 0xd62e88019002e 0x16c438d825503ad) (w 0xa400d81e905d2 0x6400b8043040a 0xf601a81b50ba2 0x254c23e83d70ac5)) (q (w 0x97c31e86390d62 0x128c13b81d50162 0x53410b85270a9e 0x87c22a8179030e) (w 0x34f414781471946 0x7a40c581bb040a 0x5c00d803d120e 0x10c01a85d10032))) (q (q (w 0x2afc2b140598052 0x18e4358895308fa 0x149c2a784a30c7a 0x5e40c3814d042e) (w 0x51c651821f08aa 0x6ec1028d3d051e 0xf448381e90316 0xd42e88019002e)) (q (w 0x8c02c80010896 0x17e00d80290086 0x4c41f2872503cd 0x17c68b825d0156) (w 0x85c02c80010896 0x2b3c13b81790046 0x7a40c3814d1946 0x34f414781470036)))))) (q (q (q (q (q (w 0x241c1028527006a 0x6400b8043007a 0x7202cc0290ba2 0x153c2d58059030a) (w 0x117c01181870a4e 0x328c00d81e90316 0x34f4483828f028e 0x5c1028035007a)) (q (w 0xa402185d10032 0x2d9442f86da8033 0x21cc532884a8037 0x2d40d740298032) (w 0x8046cd40359a86 0x174c320826514de 0xad410689c50fd6 0x240c05580750566))) (q (q (w 0xf600c801b0baa 0x2f4c00f82bf1095 0x240c01e82cd1102 0x17544e282b31676) (w 0x29ba00dc01b0d4a 0xf642f8a190282 0x260c0f085d5133d 0x22ca021c0770372)) (q (w 0x2d94159801b007a 0x42200dc827056a 0x1dc05e804306be 0x1400d885f15e6) (w 0x2df433f403d8566 0x314c41d4043807a 0x27c4138b8f038e 0x74435803d0cfe)))) (q (q (q (w 0x83438686df0036 0x112461240598032 0x21cc02c884b00bf 0x16601e867f013e) (w 0x108c2e385bf1101 0xe1418b883b09f6 0x6fc6858a5700c6 0x31cc045834109ea)) (q (w 0x19dc37f80590936 0x11844358711112e 0xf433f82270036 0x16600c8043056e) (w 0x16fc61284f50115 0x1a6c42588e50892 0x37944408dd9003e 0x10c15b8059059a))) (q (q (w 0x6c230867f013e 0x1b6a01ec019007a 0xf45b28b9d06ee 0xad400c885f0036) (w 0xacc1688d0a8037 0x209c5df403d96ca 0x10e00d8d0b0a5a 0xe44388867704b5)) (q (w 0x7c13a873710f2 0x6c5b2884b0086 0x10e00c88810326 0xf402184491869) (w 0x358c00d403d8326 0xe7201ec193007a 0xf601e804380ee 0x30941dc83ef1075))))) (q (q (q (q (w 0x1df43ad8c2b1096 0x1cdc4398063020a 0x1dc03a80430cfe 0x11243dc4059807a) (w 0x309404f8bee80df 0xbc0be407d8892 0xa42248c250772 0x10c33f8737071e)) (q (w 0xf4031807700ea 0x12ec666402980b2 0x117422584150c3e 0x10e0b38bb0807b) (w 0x2fcc02cc1031009 0x143423140858092 0x1c42044cb0d1946 0x64450408d8032))) (q (q (w 0x2a603687208143 0x2b658e80c9046d 0x18c2057c0190511 0xd0c39740bd80da) (w 0x1abc1bd8645017a 0x1c7438b870d04a6 0x8c0e2806d0176 0x2acc00c8047051e)) (q (w 0x32649f80bb838a 0x7206dc3b70039 0x15a400e40f78b1a 0x3f622e801c81f3) (w 0x166a080c5570b31 0x22cc00e41038aae 0x43e2ab84628217 0xf0a09dc557046d)))) (q (q (q (w 0x161400e413d8aae 0x5362c5801c8283 0x720abc3bd0039 0x159c00e41598776) (w 0x5a600c853482cf 0x8d20b6c01908a1 0x8c400e41798aae 0x60e4d0801c8303)) (q (w 0x26fa0c2c55708c1 0x644fa41898aae 0x6c64e4801c835f 0x2b120d9c01911b1) (w 0x6444b41b58aae 0x6e600c85d2836f 0x28020ddc0190e19 0x6438741bf8032))) (q (q (w 0x71e00c87908383 0x720eac019140d 0x2ca400e41d79046 0x78e441801c83b3) (w 0x720f3c0191b11 0x2e5c00e41e99736 0x7c62ab831883db 0x2bda0fdcb770039)) (q (w 0x155c5ce41fd8aae 0x83e2ab8adc8413 0x2272108c5571781 0x2dcc00e42138032) (w 0x86600c8b24842b 0x7210fc01912ed 0x310c00e4221921a 0x8d65ee801c8463)))))))) (q (q (q (q (q (w 0x1c1a11bcd430039 0x155c431423f8032 0x91651f801c8487 0x72126c5571ab5) (w 0x2a4c00e42559ad6 0x96e00c84d284af 0x7212fc0190be9 0x364c00e42679b66)) (q (w 0x9d600c8dc084e3 0x237a144c01914f5 0x646ec429f8032 0xa9e00c8df08547) (w 0x36d2154c5571639 0x6444f42ad8032 0xafe2ab8b9e857b 0x2d5a162c0191c01))) (q (q (w 0x155c1a742d18032 0x77e2ab81de85a7 0x7216bc0190d01 0x222400e40ed81da) (w 0x30e061801c85b3 0x2bca16fc5eb0039 0xc8400e42fb8aae 0xc562cb801c85ff)) (q (w 0xe4a18cc7a10039 0x641fe431b8032 0xfe2ab803e863b 0xf020cdc5570335) (w 0x182400e43218aae 0xcce28e801c8653 0x1b6219dc91b0039 0x155c4d5433f8aae)))) (q (q (q (w 0xd162ab8d308687 0x9b21a5c4150039 0x186400e426d8032 0xa0e00c8282869b) (w 0x13a114c2290039 0x155c05b404f8aae 0x9600c8024816f 0x9a2083c019020d)) (q (w 0x645b042698aae 0xd4e47a801c869f 0x1c2a1aac557079d 0x9ac00e435b8032) (w 0xd7e1bf801c84d7 0x7210dc21b0039 0x640a24247848e 0xd9600c8abc828b))) (q (q (w 0x72163c2c70039 0x92400e414b8296 0xd9e00c86d28493 0x1042089c1130039) (w 0x35c00e436b8aae 0xdb61d5801c81af 0x7e21b8c9cd0039 0x155c03f41f98032)) (q (w 0xcf619e801c80ff 0x36fa1b4c3690039 0x6403843778032 0x6600c816480e3) (w 0x88a018c5570061 0x32c00e41658aae 0xd601a801c8197 0x22200ec03d0039))))) (q (q (q (w 0x155c056403d8aae 0x2b622583e48113 0xc225802d0c6d 0xdd422c8006805b) (w 0x17428d81d903f6 0x1469782691266 0xd6429386a50012 0x8fa003c52b0006)) (q (w 0x286c22080070396 0xe6c2258c7501ce 0x782003c52719e6 0x34f450c8163030e) (w 0x1dc1668da311de 0x112c0158007005a 0x1a242028c50800f 0x2862016c2a70d32))) (q (q (w 0x2374654835501ee 0x72c0168a1b11a2 0x6b41f0839f000a 0x14b401183e50646) (w 0x33c293852b000e 0x112c63a80e7017e 0x17646368c50805b 0x3dc50c8ca904ee)) (q (w 0x234446e857306aa 0x8fc37886771436 0x6b401681b7011a 0xf941f083130646) (w 0x14b405f80050046 0x112c63a80e70a56 0x2ad4003852719e6 0xf)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(3,118210050777223),(6,1026919682631073931),(8,589329282578656984473988858024),(10,80273610948624),(11,11677450286),(12,4503239691820925187911339299233834),(13,74961887160650264221007992),(14,4888642616726969116158018606030962),(15,8389353535),(16,9298276030114096889970),(17,183),(18,3948067152569081397310),(19,122060220260487),(20,1116995523670302840),(21,122060220809351),(23,16980295867),(24,9335128990815356412019),(25,76171219020335035184537775),(26,337597663179689094363691467098743180050546),(27,1504334223850004494),(28,6715308475241908609047),(29,134155586650226),(30,5050916750347811115568139888599155),(31,1044962120431878259),(32,138553095348248),(33,1085494517749325991),(34,8707854109071897878667),(35,16980582641),(36,516155),(37,130307900293291),(38,1035949974918742231),(39,5132043909858438135867732259070067),(42,68725584298046),(43,856755460682743673243254349904),(44,1135009366786170938),(45,916146359274931756155043266610),(47,1053962723422060682),(48,139100570378413),(50,76473192013631337600000174),(52,124258908258418),(55,16175030447),(56,481935193276989502),(57,129661463334018364190367758),(61,139104932528242),(62,70730240963626690646532234),(63,950359589014364275),(64,134702188298408),(66,1135026965348532287),(67,11289920815357093109783),(68,4746549369233259674760114163007603),(69,1062978719843836079),(70,3506238),(71,916177787583101432530488442964),(72,14315123812294747291714),(73,66195846766841547768021126),(80,508963937866727472),(81,9335174026812032729202),(82,626469901940917013761809031282),(83,1080963973643952151),(84,102258474082319),(86,14430027926),(87,680077632351952946),(90,8080642294215360282803),(91,8670811987839701573747),(93,1121495824896221199),(94,1035927973007777807),(96,1017933926738837618),(97,990912328974811250),(99,9335174022960654942322),(100,99517680967695),(101,1139542662825025650),(107,139104932823154),(109,120410953375858),(110,104584406790039411524067408),(118,121510666362994),(119,11585073224685896048666),(120,76171219020334487643259057),(122,103366241181872),(124,134155586912370),(126,129208120270962),(128,1117027411990839411),(129,1135041810500321395),(131,1585405621929959504),(133,7158178972145177116786),(135,15705333875),(137,5050891988524120545103512388255858),(138,873792345753075846),(139,873796743799586950),(140,124804368777350),(141,9150148073742861320220),(142,873791246241448070),(143,873793445264703622),(144,873797843311214726),(151,71939498793112199188775054),(157,819754100241612915),(158,981901281160478835),(159,76170997641389552667320462),(160,139104933027954),(162,481917599077490714),(163,130304208887976),(164,626470506440742850864405495988),(165,1017931725836279922),(166,139104664330354),(167,1135035763588563019),(168,71939646596776408078729384),(169,14630494224),(170,1035927981128999046),(171,120410684416114),(172,118211661160562),(174,1135044011469906035),(175,1932103070188789786),(177,1139513522142937256),(178,626470506292957206549032714355),(179,134704335839346),(180,1657386792527921232),(182,23623073872),(184,626472924366146525223168966825),(185,508965587872342045),(188,837769598330101875),(190,138552827052094),(192,102816350888050),(193,986406529451376754),(194,15436898419),(196,1135044010866016371),(203,8781677103717186658472),(204,66526628151358),(205,579423041849184350846082965619),(206,1053937981860438154),(207,1053944578930204810),(208,9335106446426121814188),(210,563013732344234046),(211,9150639005135377096731),(212,9335137971074227364009),(213,9298240006267967332527),(215,279253966913945622),(216,1139547610761887858),(217,4464503913093844582425),(218,8191336271657536372851),(219,3383358),(220,3539006),(221,3440702),(222,199018853261347),(223,3407934),(224,3473470),(227,481935743771099198),(228,8634112156672665083962),(229,14429921343),(230,2031854),(234,32438948806682),(235,124259646742642),(236,1121520566459342962),(237,71939720181063231424790694),(239,569519521498012310903213572211),(241,120410953269362),(243,3383355),(244,68312389450507019835555954),(246,1017933926738862194),(248,76171514195260713998024819),(249,16107880529),(252,8191340772504491393038),(253,1121520564580032626),(254,6899902032168378056819),(255,9335137998015014084826),(257,1121528812326477993),(260,6899902034917157068915),(263,1135041810500395123),(264,134705007009907),(265,4243233078742872473638),(266,846779544618819698),(268,522480785270915134),(269,139102986346610),(270,1504340822328950831),(271,1657386792259026961),(272,1139547610090455154),(274,1504264402646474766),(276,1085498914386649202),(277,129205704024239),(278,986406528444940463),(279,1753174),(280,9003087574945777442930),(281,183628039012422),(282,120410952753266),(283,1099002568590942322),(284,131953878245434),(285,16980492475),(286,9335169523759611019379),(287,6174670910),(288,921139219441970303187357958226),(289,1135043460908097651),(290,138555109695602),(291,1121525514999603314),(292,102816485163122),(294,626472622134709627167352168563),(296,8634112154473641828406),(297,68724845953053),(298,986406527370879090),(299,120410952876146),(301,7708172341677700124820318760296474),(303,481918149437308975),(307,1139547609687883890),(308,9187460449436949430387),(309,8670960626972464005234),(310,517946396431958042),(311,14362787865),(312,8338910223695174844530),(313,6774587281134563412350251209130054),(314,50033148256285),(319,1117010915222438008),(321,481939041164967978),(322,1121499123901980838),(323,1052319762415772496972126568496),(324,279249568330498086),(325,68727060545565),(331,9335151512112162373809),(332,102814740168732),(333,76171514199766513923563694),(334,1414163272303001642),(335,463901001410535438),(336,1414163272302936090),(337,23624351836),(339,193530691453020),(340,6936818044912748806259),(341,16711590002),(342,517946946456313882),(349,14020088512500382261301),(350,508963936658645009),(351,139104395567219),(354,193530959954138),(355,139104932405362),(359,71939572589095693147291782),(360,14020088505352482938909),(361,589330491430671611160876916851),(363,50582501318673),(364,68312500130984656501129330),(365,1080966725309087856),(367,68915708536074926610923634),(368,75264524642109965081100456),(378,14899929283),(381,851280397144834163),(382,14794739153262386675778),(383,69823878784448976517693554),(394,107214867447922),(396,579414578187675272741955616882),(397,23623065677),(398,4243165518152533000218),(399,100957333674372041076719688),(400,579423041849184339849221587059),(403,8781690634858845749382),(404,1139547610090717298),(407,1139547611030438069),(409,16376160370),(410,102816686669997),(411,102266796621887),(412,75264524642111064458494120),(413,139104932921458),(414,126458267345010),(415,7490220367124035100787),(417,1103481976277581939),(418,1135041810433212531),(420,247615514018863101733507317766),(421,8338932741693915963506),(422,1058473471284396146),(423,522480784197009458),(425,15369388146),(427,128656552321162),(429,14020088509751536082989),(431,995413728706117746),(433,117580358841978371581755464),(434,14020088509751939129436),(435,508963938672181296),(436,1022437526366429298),(437,1666451723256750181),(438,581890458266250536891381235826),(439,1080967277011443886),(440,999919528229126258),(443,50033148280861),(458,91277847448039477437923375),(461,1966289),(464,2028466291749516060052333485178886),(471,282280555275775397087943393298),(474,76170997623352613364146330),(485,616566079062944014846301372558),(523,202317723697256),(541,9335079443522806939842),(545,8634076146022420430995),(559,15705358563),(576,129205234262155),(580,9298158932677105369242),(586,1753116),(590,5050884559070496112410417289511096),(591,71939572589096243238879400),(595,1139547611097522345),(597,2454431560583041301546289728946210),(610,8634076146574324023435),(612,5111781311226268831380319266767016),(623,131407546204387),(626,712720),(628,1080995317913796655),(643,563013731203137596),(651,1026919682631098536),(655,12618090917005437362198),(656,1135039063399170220),(665,15369650290),(677,8633923006042299809964),(686,981864992377716829),(701,1058467972988493963),(702,623997044324487282064853745838),(705,13724936103172250435636),(718,1135043461982617780),(721,4612231016111888105534),(734,16106790940),(749,37783212016547850265255962),(754,14351864145614343323654),(755,139104597278893),(761,15089887040847405711394),(763,3481969),(764,104581381609640741120475162),(765,3547451),(766,8191201148271659737230),(767,120960977617083),(768,8670996657966157234344),(769,136355548725310),(773,16980418778),(774,62129387044912),(775,16107880560),(778,14499591248083033849922),(779,120960977551547),(783,1085496717980688557),(784,940906974040123966614305194044),(785,1135039612953878697),(789,193521630543889),(791,120410617757883),(792,1035927973007777808),(794,3350835),(800,3547447),(802,136905372786872),(806,968380584526274698),(807,8781695141208057888977),(809,8634076146022420242579),(810,11437499272096421175334),(811,14942313105852063088706),(812,1035949974516023496),(813,139104597409979),(814,1049465171914449106),(816,1080944184179867760),(818,80273610948636),(821,55497419007053436558229601451265015874),(823,3383631),(827,3514703),(829,3187027),(834,3514711),(836,3383643),(840,3514715),(842,120960977551514),(843,1053922586415644778),(847,23623245916),(848,125903880405126),(850,16040878255),(852,16174997679),(855,3449191),(856,3481959),(860,589330187723269991831885373575),(861,1035949974918717653),(868,950361788171845811),(877,8781677102617205268619),(879,3449203),(889,1121530463741853896),(890,15503908999),(891,999919527894032538),(896,138554572652590),(905,11585118278274758623261),(909,16712081577),(910,100067235586064),(927,98967590600728),(935,9187041560790366388304),(944,1026919683100868776),(960,1067475172176052429),(961,1504320483377725520),(963,819735405792378934),(965,837749804301860922),(970,963869287847886934),(974,657601420891381775),(979,1071983720276607150),(981,8633918497494601515146),(987,1135006073687965820),(988,16175055023),(989,12483674158),(991,12348530737),(1033,1504313883556110423),(1090,11678146703),(1091,183626025746502),(1096,16644882534),(1098,16644964464),(1100,16913465468),(1107,131956025983069),(1115,9187478466036227449016),(1121,963850593868234838),(1122,3514721),(1123,3481935),(1125,3449143),(1126,2892123),(1129,1134987379708313724),(1130,14832845001),(1131,3481903),(1133,122060556427459),(1134,16980418780),(1136,3547439),(1137,139102986346675),(1138,3416445),(1142,14315123807345938333762),(1143,16980418748),(1145,102816686686381),(1147,139100771729562),(1148,999919526350078094),(1149,16711852213),(1150,102814740168794),(1152,999895334879674507),(1153,999901933358727307),(1154,122060220686486),(1155,132503769120943),(1160,1949915),(1171,7158178969948368552070),(1173,1062978719843737770),(1177,16711983288),(1178,2040037),(1179,8855473083357954695207),(1181,136351858475181),(1184,1085498363892047977),(1185,623994626362167563072124059817),(1186,8486484158686758821927),(1193,3416435),(1202,16644522047),(1203,1135039609732268201),(1206,1071985919098314891),(1210,139102985822269),(1213,1139543212648267957),(1214,8191345281055680061587),(1215,139100771729578),(1220,3416427),(1222,1080962878159519856),(1226,122060489121946),(1228,139104597278907),(1233,13577366650333239574576),(1238,103366643851411),(1240,75264413948112183550664876),(1246,16175128798),(1251,102815948423322),(1257,16712106153),(1260,594245071879327059109264850984),(1262,562999986703908926),(1264,8634076146574324023500),(1266,120409141239986),(1267,1085498367919587497),(1268,13356005721448725102666),(1275,194069171617862),(1277,120409141239978),(1279,9335151511563212128460),(1281,1035926881885814886),(1285,117659959410751),(1290,136904768413865),(1293,16913219677),(1296,16175161566),(1299,1914089222441812010),(1302,15772475614),(1308,1135029165982171229),(1313,8670969634171383144587),(1314,1837523628649365529),(1323,1058448728514699406),(1324,4612194984016132833342),(1328,1135035763588415581),(1336,139104060407995),(1339,1139547611030405333),(1350,71938244396500788295458962),(1351,1666466560019808338),(1357,2535581007851665260734022372622370),(1360,122060220317779),(1362,12214804534),(1366,139104932823221),(1369,131953543487662),(1373,113652604392412726822567977),(1375,122060219768903),(1385,139104933019868),(1389,8892402629997261062344),(1391,16175128795),(1392,183623408033806),(1393,15973703895),(1394,4103505916690493054526937070523963172245274690),(1395,1630361895557636173),(1397,136905372786883),(1399,139100771664026),(1400,111230326070596813047152687),(1408,129205167038618),(1412,1558366974286454810),(1413,8781695141208057888968),(1416,13087326224),(1418,103915527143470),(1420,1139539913106481325),(1429,15772475607),(1442,139104932528309),(1443,1080963977804906559),(1446,1504246260704862225),(1449,78624343506991),(1450,1058448728716075162),(1452,1558304301117038618),(1453,1026919682966642856),(1454,1932092074401251350),(1458,102816485294234),(1460,12214476854),(1462,1058449279075868826),(1466,1049465169229701254),(1469,851283146125410358),(1471,6125881966531734112003490744246286),(1472,626466576841461225469494444186),(1473,108203104088588605979025455),(1477,15975159617400802197518),(1479,873796744135131270),(1489,981902926401323098),(1490,69518621698681120282239015),(1492,1504261105520877582),(1493,1139544860774793404),(1494,1080966169043017775),(1501,132503702012077),(1502,1049460773398061206),(1503,1071963376492863661),(1507,67103316034426200692703366),(1510,120410684416142),(1513,117659959222411),(1514,15705227370),(1515,563012083009437744),(1519,136901815607472),(1520,4612208498113751007292),(1526,6863008549519725232191),(1527,120409074057386),(1529,981886985562701887),(1532,71939498793112749145948328),(1533,72241435275770306198257839),(1545,2031830),(1547,122057536135311),(1553,995415378779332754),(1554,8634076146023963771018),(1558,1139539913509036205),(1559,8781492448434943377550),(1562,15772401839),(1564,1053910490579599466),(1570,1745105),(1572,16644522042),(1575,2031644),(1576,16644784218),(1577,14430126230),(1578,102260823253050),(1579,15503966383),(1581,6863008546769201127487),(1586,136351656099865),(1590,1504261105521393734),(1593,8670987648018593210506),(1596,986406528444915883),(1602,136355146186777),(1603,101717040807999),(1609,136351119163417),(1616,139103456174248),(1617,1121528814205984944),(1618,2031839),(1620,139100771778736),(1625,1139544862251368629),(1635,139104395657389),(1640,15503909039),(1641,13208386729564038815782),(1645,16912449617),(1646,663580),(1657,1966161),(1665,76171182144862937689718954),(1667,8781677098768713244814),(1675,11437499272096421175318),(1681,1139547607406141609),(1684,124806650757288),(1686,119859250438202),(1694,136901815558313),(1696,8670843516337842946223),(1698,1504258906229186574),(1713,1058472918575866025),(1714,16711999657),(1729,1585335795895197713),(1733,4612194984015730008106),(1740,2535548816574497813501294384840738),(1751,1558295504352665629),(1755,960671695881713977011655163933),(1756,13872496542763753201720),(1757,120960977617050),(1764,4125806661722910743014263376384913609589063714),(1774,14362820666),(1780,138554572144733),(1782,16913186940),(1785,91282754799894084226244646),(1786,15435874391),(1788,14362820671),(1805,1080994214576505000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576964 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x464102897f0355 0x37c0718a8d022e 0xb611581930a56 0x1b6c6b1818506d9) (w 0x8ac5df846f1a52 0x64c0168b650a56 0x17451081aa80bb 0x112c0c9802d15de)) (q (w 0x48c4a1402d800e 0x4060808baa81ef 0x64402782f50215 0x2bbc16688ef11ee) (w 0x13e35480070896 0x64610a89270565 0x6b63ee801f0fd9 0x6b4020828104c1))) (q (q (w 0x180c16286a30c82 0x286c0f080ab0262 0xd400d80751206 0x8410682a50216) (w 0x6441728c5708be 0x1c2258249048a 0x13c354802d0046 0x7f4104807c8037)) (q (w 0xd6016802318f2 0x234a014c3fb0051 0x82405c8ba3003e 0x180c02080290212) (w 0x1c22580351436 0x6c02786a90046 0xa650d823e8037 0x211c31087bf1345)))) (q (q (q (w 0x3744264223803e 0x19bc0e580dd8446 0x1a742fb86990d12 0xa40b6869b11ca) (w 0x33cc01a8a1b005a 0x21d2111c6a9009e 0x88c122c845003e 0x33cc01680350052)) (q (w 0x91201ac6a9009e 0x1a242fb88e501ba 0x1a6434e869b0cde 0x13c6798a1b02da) (w 0x3760e5802d0d52 0x36c32683510939 0x8b412b89950306 0xcf40e5893301ba))) (q (q (w 0xd400d844b18ae 0xd4422285fe8037 0x26540c180db022e 0xa4003844b045a) (w 0x6c19e845f0296 0x33cc225803518ae 0x6e027802d0d52 0x7c216815f0119)) (q (w 0xc0c69e8100806b 0xaa40c381150a2e 0x13e16686a10046 0x48406ec0fb1209) (w 0x112c01a88d3009e 0x39c47e8299019e 0x1c071802d0d2e 0x372027c01b01be))))) (q (q (q (q (w 0x176a06ec01b0896 0xec4698573085a 0x374493811712fe 0x1a5c02787b905b6) (w 0x38c14c88fd0232 0xb400d80cf01be 0x3092003c0070896 0x2b8439c401b81b6)) (q (w 0x5641f0402d829e 0xa82027c44b0172 0x36421682c104b6 0x4061c7823e81bb) (w 0xc03a8195059d 0x115451341598a56 0x7c3e1415f8382 0x1fd20cac7d3002e))) (q (q (w 0x51202cc04900b2 0x36418e4145842e 0x8b635881c08447 0xd3a122c293198d) (w 0x11c122425b874a 0x916091812904b2 0x48c2938187093d 0x61e003802e8247)) (q (w 0x7a4060809704ad 0x2da44fb816c812f 0x108c1a081e30626 0x36c225841b0306) (w 0x60c07380968307 0x8d407087868307 0x112c061841b00a2 0x3943c3405181b6)))) (q (q (q (w 0x117c273835f012a 0x78c1b889110922 0x112c0c18051046a 0x7ac306860e80a3) (w 0xf5411f80850796 0x11c458540959436 0x112401441838612 0x128c04a402999e6)) (q (w 0xb741a187010b5e 0x6b416482b1135a 0x1754679802900b2 0x41401180010892) (w 0x494225893501fe 0x2d141478645051e 0xcdc11f4095851e 0x108c0a381e5024b))) (q (q (w 0xb8c14885cd0b96 0xbc01185b105ce 0x70c0c5812483d3 0x2c2c1b98d29021e) (w 0x108c46a85c1087e 0x34a4288810e8317 0x173c0a381e502a2 0xb8c2d582910316)) (q (w 0x163c017802305ce 0x341c70d418b83d2 0x70e2ea85c305d2 0x173c16a8ca10021) (w 0x492008c5d50386 0x108c10882e91a0e 0x7a40c58d650022 0x175404a804719e6)))))) (q (q (q (q (q (w 0x112430581050046 0x46652844b005e 0x51c6518cf3047d 0x341c61781e5010a) (w 0x24d46b28095025e 0x112c01185d51826 0x4450d80ff020a 0x81c01e41258892)) (q (w 0xf66b2833902ba 0xa20c5c2dd0359 0x1e9c2258095007a 0x4940ca818b0baa) (w 0x304c22480230022 0xa2c3ff40118896 0x88a014c8050ece 0x1cec3a687450856))) (q (q (w 0x2561c6823e807b 0x822092cd290305 0x23340b6418381c6 0x70e2968326835b) (w 0x7a629680110bad 0x70a103cbd31205 0x1dc6b18143021e 0x50c0928bf88287)) (q (w 0x3502092c2c90a5a 0x8c0fe41438456 0xc341848ada8387 0x23e2111c47308e2) (w 0x1b24299422b8892 0x215a130c12d06a6 0xa4e21185270d3e 0x13c442b88131405)))) (q (q (q (w 0x97c4298a21145a 0x11242eb8293002e 0x17ec463829d02ea 0x6e40e08699087e) (w 0x237410b81e7056e 0xc34237826111de 0x1fe43f08473061e 0x1e54011816317da)) (q (w 0xa86093812d0256 0x28b4278840d0cb1 0xa4c00b825f10a6 0x17ec14e81750bae) (w 0x11bc0f381b90d32 0x85c5f684730612 0x1fe401187e104c2 0x49c096812b02c6))) (q (q (w 0x23bc21f8447056e 0xa84186830f11ba 0x25421b87728527 0x4ac09382930f6e) (w 0x122204ac857025a 0x1124073820706ae 0x1f1c420808b000e 0xc3423782dd003e)) (q (w 0x1edc01187e108e6 0x4b409581270526 0xd6c6cc401f812a 0x90c2d182bb095e) (w 0x203c3cd846510be 0x2fb45eb81610dfe 0x1fe40f386cf082e 0x13dc011801f04c2))))) (q (q (q (q (w 0x4ac09382930f6e 0x25649a8857025a 0x9ec2d38a9b082d 0xfcc3f0880f0f36) (w 0x49c096812b0f6e 0x79c36786f11576 0x98414982430ff2 0x215c1c68023003e)) (q (w 0x58649a885f07ee 0x213c09885290931 0x19040b08db90caa 0x90c0f381b90de2) (w 0x254429893510be 0x7c3fc8bed04c2 0x49c237812d10ae 0x8c3f084710256))) (q (q (w 0x256111801f8526 0x1b42aa81eb053d 0xc34184872d0732 0x8c3f0847308e2) (w 0x4ac09385251406 0x25429387c7025a 0x2d74046401f803e 0x1d94215862a812b)) (q (w 0x49e3f3871f0fba 0x7ec06380a50cb5 0x29600f814100f6 0xa240dc80bd1715) (w 0x31e00f8310817b 0x32095c01f0875 0x7c3b0400d803e 0x58600f8b80825b)))) (q (q (q (w 0x18020fdc01f0a2d 0x7c16f4223803e 0x98600f82fe8487 0x26c2097c01f025d) (w 0x7c5ad4289803e 0xa7e00f83ca8527 0x44a0a4c01f0291 0x7c0cb4113803e)) (q (w 0x4fe00f813e832f 0x36da00ec01f0039 0x34412f85e50572 0x4dc0a2821701aa) (w 0x3dc264401f8266 0x35621180d681a3 0x15f4651829b01e1 0x201c1f8874681e3))) (q (q (w 0x271a099c9bd0896 0x3c4694814701fe 0x26f401981510536 0x209402384b70c46) (w 0x149412c82eb0266 0x5fc1414033899a 0x12417982ef0f76 0x8cc0f240f18fde)) (q (w 0x234141867702ea 0x1fbc02480f1040a 0xbcc17782ed0066 0x10c1a640338a4a) (w 0xd2c00e82230c9e 0x187c29289bd0892 0x2cac019881901fa 0x206200ec0331032))))))) (q (q (q (q (q (q (w 0x2062021c0331656 0x2092078c033145a 0x20a2099c24707da 0x202c099814913ba) (w 0x10c40380f10892 0x3f400e87ef0092 0x206429282f105de 0x44516401d8066)) (q (w 0x460198819003a 0x201c17882ed0129 0x740588746803b 0x120a00ec6a9100e) (w 0x743de8139045a 0x4440a82f305da 0x201c1f787468023 0xb743f787bd000e))) (q (q (w 0x46008801d8092 0x221a00ec01d0119 0x4440e82ef05da 0x1f5a008c01d0cee) (w 0x15ea008c0110046 0x11144f0401d8892 0xec435d841a8067 0x2c6471813a8087)) (q (w 0x295c6178b65025d 0x1d32078c52b0326 0x11c62440fd87de 0x1bc02c412f8092) (w 0x1c6c6094059825e 0x26f2037c059000e 0x3440f4824301fe 0x3460a185271276)))) (q (q (q (w 0xa7c09181051379 0x65c48380d10512 0x81402c818700de 0x65202cc0230a4e) (w 0x164643406f8316 0xb743a140d18046 0x16450541058e82 0x150c17441238046)) (q (w 0x8c0288b7b0312 0x20458a89e4825f 0x2eec09785b105ba 0xcdc073804301a2) (w 0x1bc29284490246 0x1faa021c02300b2 0xfec0218c9305ba 0x175c02c8023020a))) (q (q (w 0x8c02c806f0892 0x16411d83368087 0x2040b241238046 0x48c2918229052e) (w 0xb3465481630896 0x3445dd8043005e 0x10e0118059066e 0x20664982dd18c9)) (q (w 0x16402181050e36 0x16d463240438046 0x10dc1a283670946 0x7d43f6876503f2) (w 0x1c0407382dd00da 0x33cc0828337168e 0x166011871d0086 0x4ec0fc80630bf9))))) (q (q (q (q (w 0x16416688f7016a 0xcdc07381cb088e 0x2d6011804319e6 0x2d4068c2c906dd) (w 0x10c01183370396 0x67a091c007016b 0xee462d81e1008a 0x170c2e2816b0cba)) (q (w 0x16cc0b882011a7a 0x14ac1978bed13a6 0x33441cd896515c6 0x2d4223804300c2) (w 0x72c02487f10046 0x2fec57140458246 0x186107830b0762 0x182097c1cb0b61))) (q (q (w 0x1fc44b2812f0422 0x2d40918049008a 0x30d4143869c80c3 0x33cc3b384370d3e) (w 0x111c03082e903d6 0x20140e580430ffe 0x2d40918049008a 0x30d402b87fc808b)) (q (w 0x1a7c34c866f0d12 0x2fcc2258cf318aa 0x8c02483370ffe 0x19202bc0450086) (w 0x1c0e58ca90112 0xb340218023065e 0x134018406180ae 0x1142eb8061145a)))) (q (q (q (w 0x1c037403180ae 0x1342258030809b 0xc6011804500ae 0x8f4126804b0551) (w 0x112c0e58ca91566 0x13401882cd0086 0x1c011804500ae 0xbc6fc403180ae)) (q (w 0x315c19b40458062 0x1240188ddc8097 0x1f460b8bcc809b 0x81c073805f0642) (w 0xc42248023009a 0x614172812480af 0x6ac5b68b0101e2 0x39c022804300ae))) (q (q (w 0x16202bc04d0062 0x112402b8c8701a2 0x8c02680450086 0x1061f78040809b) (w 0xc40008045009a 0x244402040318046 0x14b40038001030e 0x10dc3a740418046)) (q (w 0x183c24a8ded17aa 0x10c67981871826 0x1dc02e4045800e 0x1140c381ab027e) (w 0x202020c0430082 0xc401781cb00f6 0x1160118041020a 0x1c0416e805104dd)))))) (q (q (q (q (q (w 0x414018804500de 0x10602080230086 0x8c02084490095 0x12e0208df8808b) (w 0xc422f80971bb9 0x1040118085008a 0x112419b8c350092 0x1160208023010a)) (q (w 0x8c407c8cb30d91 0x175c0a08c350d4a 0x1fc419b804312ca 0x10402280310092) (w 0x112c02540318046 0x7fc4bd40318062 0x10e6fa88328083 0xc40be838f09c9))) (q (q (w 0x126018808c808b 0x6da025c0310371 0xcb4038404d8062 0x44018844d0122) (w 0x28540b5828480af 0x1040a44059851a 0x229c16b87328083 0x211c4378347002e)) (q (w 0x24dc12e405d8062 0x30d41578017041a 0xc40c787e70596 0x3a4075866080c3) (w 0x6e223801a80cb 0x1be30780b904ad 0x94a038c031035d 0x16c443c407b8062)))) (q (q (q (w 0x1f9c3ab820d0366 0x1bc0bc824b106e 0x2e3c1f080230062 0x27c002800b0026) (w 0x4c5e3407d8892 0x112404f800b000a 0x2c00980928103 0x30940c98085800a)) (q (w 0x226070809f0016 0x612042c0e10109 0x224042892b1ac6 0x1bc580898d0a42) (w 0x2c61286f7044e 0x1f422480e1013e 0x1f6040807d005e 0x25f41e8802f0205))) (q (q (w 0x89c03e809f00de 0x38415880810892 0x1403c822a8103 0x2e430740858016) (w 0x17a042c1c5010a 0x2c042801716aa 0x219a042c03101c2 0x1403c81e9006e)) (q (w 0xee441b806f0016 0x2f34031808d0cee 0x17fa01bc031010a 0xdc04f807d0422) (w 0x58201bc06f0102 0x183c43d83b9116e 0xa0443c8cf304a6 0x1124070801304ee))))) (q (q (q (q (w 0xc401187e70eae 0x33cc1dc81f880f3 0x29c01c883700c6 0x1ffc07080791a2e) (w 0xdc0dd88cb0892 0x8c3f3875700de 0xc7201bc0310ef2 0x112c55040398062)) (q (w 0x1de4423860f1b5e 0x2e4018808d0d22 0x42201bc0370c1e 0x2e406f844b110a) (w 0x183c01b87ff000e 0x1be01881d0806f 0x74a03cc031039d 0xc4131407d8062))) (q (q (w 0x216018825c8103 0x6ea044c03104c9 0xc40df408d8062 0x24e01881c08123) (w 0x2b9204fc031038d 0x4417e40a78022 0x3460088656816b 0x1852070c01111d9)) (q (w 0x4433540e98022 0x3e60088a9a81d7 0x12aa00bc031002d 0xc452c41038022) (w 0x48e0188212820b 0x8fa092c0310431 0xc40d2412f8062 0x4de01881988267)))) (q (q (q (w 0x37ca09fc0310a0d 0xc415e41438062 0x5260088a44828f 0x920a8c03117c1) (w 0xc40be40258062 0x5ae018834e82c3 0x46a050c0310141 0xc4145411b8062)) (q (w 0x5e6018837682e3 0x62057c031015d 0xc405e40198062 0xa60188028817b) (w 0x252080c0310201 0xc402a40958062 0xf6018803c80ab 0x7a0afc03102bd))) (q (q (w 0xc412d40118022 0xba415b813e803f 0xb1c148857310f6 0x21c040403193a6) (w 0x2164ec8135010a 0x18d404282c30ef1 0x4fc09984fd0292 0xfd401187e710aa)) (q (w 0x10a4025864107f2 0x8340578bbc810b 0x15cc01d86f30b5a 0x117c052887b010a) (w 0x12c320806110de 0x8c3f3829510ce 0x175c3ab82770346 0x18619a860f0896)))))))) (q (q (q (q (q (q (q (w 0x1842968a2d00b9 0xffc307844b0bae 0x174018898c80bb 0x3fc1f040318556) (w 0xa4c159860f01f6 0x2634479816705ca 0x16c415585b302de 0x202018c03105ce)) (q (w 0x5c49b804b0c82 0x59c1ee405d8fce 0x16c44c6848b11e6 0x175c1558d650b66) (w 0x112c13b828110f2 0x2ac679878280c3 0xb6c02480710cee 0x1d5c01187e700c2))) (q (q (w 0xad2030c003041a 0x21e2032c06504aa 0x1f9c02e82810062 0x33cc02a405d8046) (w 0x19447b884710f6 0xdc33082db00c2 0x1c02e884680c3 0x2bbc35d844480bb)) (q (w 0x36c12a841b0dee 0x19843ab806100ba 0x2ac225803705b6 0x211c018889480bb) (w 0x17602e82570063 0xc602e82350061 0xcba02ec0df0429 0x1ae40ed4061808e)))) (q (q (q (w 0x20622582d880cb 0x592042cc2d0769 0x3dc4b34087859a 0x18c4091872e814b) (w 0x36c20d40af8e62 0x3fe0a5809681ef 0x48e66986b10125 0x9b209ac35d025d)) (q (w 0xfa41a4413f819e 0x209c1f688c28297 0x1e1c13683290182 0x11140ea820d0046) (w 0x1e2c4ca88db019e 0x4640ba862f0892 0xc0417b830305f2 0x4d41c040c1822a))) (q (q (w 0x4d602486770712 0x193202cc0591a45 0x46c3bc4165932a 0x45c010411b8efe) (w 0x27409e40218232 0x4f622583e6813b 0x596225816517dd 0x25a0b7c1791089)) (q (w 0x11ec443417d800e 0x2ac2b183410112 0x394480839f083a 0x10d4075418b898a) (w 0x2fc05687770626 0xf820c7c3ff10a2 0x1a5c0cac3b90172 0x1ff410b818b031e))))) (q (q (q (q (w 0x254c0248677000e 0x108c02586410122 0x21bc0be838d025e 0x315c3dc86a510ca) (w 0xfd401187e50bae 0x11243aa8bd507f2 0xe340b7877682fb 0x5f45ea86a910de)) (q (w 0x3dc030833e82fb 0x5c421188750d2a 0x1bd443786970d3e 0x13434c85d70a4a) (w 0x8c221877701ce 0x1865ea844b02fa 0x1ec0c5c38f0e61 0x18429785311872))) (q (q (w 0x5f42cf85d70eee 0x222030cbd50896 0x4e410b8655019a 0x1f9422f8865012e) (w 0x1ff45ea87550046 0x5c025864100c2 0x7bc6e440cd82fa 0x128c20b80a101f2)) (q (w 0x9dc13e82790b66 0x3dc05582171a2e 0x1bd434b80e50f06 0xfd41fc8423032a) (w 0x2b7c437838d0d3e 0x254c32080cd08ee 0x12c34c86cf0cee 0x1e9402680490122)))) (q (q (q (w 0x1d5401187e510a2 0x112c0be80170b3e 0x18603087fd17aa 0x1843bb818b02dd) (w 0x8ba030c755190a 0x112c0f940cd8896 0x108c09740f78a62 0x4bc215873a81f3)) (q (w 0x3de22480f70e9a 0x50407b82bf0c1d 0x3de2258ded1826 0x7a0b7c02f1bb9) (w 0x1d2c3a6816f042e 0x112c60980590e86 0x164407b873f0892 0x37b460985730282))) (q (q (w 0x179c39f401f8896 0x7ca02cc9d3155a 0x164211812f008e 0x112c6098ded003e) (w 0x1541c78714803f 0x7e224874d003e 0x7e00f83ef0199 0x4aa02ac3170085)) (q (w 0x16606b833b097a 0x5a066c0f1002d 0x7c4de40f18406 0x4ae00f8c3481ef) (w 0x31b20b7c01f1441 0x7c516417d957e 0x4ae09580168317 0x105a0c7c01f0bad)))))) (q (q (q (q (q (w 0x1ee20cbc46908d6 0x148c0204199803e 0xfcc1fb80a68083 0x1a7a0cfc6cf014f) (w 0x29e0cb838d014e 0x68e34f842304d5 0x4de026819f026d 0x5a627c836102d1)) (q (w 0x67e0cb81e70d9d 0x6d20d2c01f18ad 0x69400b41ab94ee 0xc141838260834b) (w 0x6ce32e85ac835f 0x2a3a061c4230185 0x7c32c86f3073e 0x27fc3c085c8836f))) (q (q (w 0x157c2b18573073e 0x1e946c587b48373 0xfa086c10d0222 0x89409884a30626) (w 0x2eb4390806f043e 0xd14379403f8ffe 0xc1c47d83e114ee 0x360c3ff4111803e)) (q (w 0x6ee3fa8721100a 0x1a7c18b819704e5 0x6fe1f583e9071a 0x199207cccf301f1) (w 0x706469866102e2 0x9020d9c01f0365 0x16b41cf84a3020a 0x23a0e3c59f0366)))) (q (q (q (w 0x71c2b9812502fa 0x38405a867b0dd2 0xf2457381b70656 0x1ffc0e482390d3e) (w 0x12446286770fee 0x2444c4808d0dbe 0xa9a092c01f07aa 0x36c1b489e10846)) (q (w 0x2f20bec01f012e 0x35409741c983d6 0x35409b87ea81ab 0x1ca206ac5b70fbe) (w 0x211a09bc7390e26 0x4dc1cb887b0e26 0x17ec2de81bb042e 0x124025812f118a))) (q (q (w 0x10dc16841379436 0xe5c39c81bb89ee 0x11ec13c86548397 0xe7c0b585630b06) (w 0x2d418986e907be 0x1d6c13f83f901d6 0x3144448801d014e 0x9d421a8a2d033e)) (q (w 0x313c6098895042e 0x19dc2db84cd1892 0x12c3208049118a 0x23436f804d0d9e) (w 0x33cc09783c90846 0x2fc05640a7803e 0x3ac0ca83130f16 0x377400e83f9086a))))) (q (q (q (q (w 0x34b43a2876718aa 0xf2421184cd0fee 0x4e403740eb803e 0x1c5c3ba806d03ea) (w 0x2e9404441398ef2 0x2b4a0e7c0ab017e 0xf841cf816b0ae6 0x30d40ca8017039e)) (q (w 0x74516804b0c82 0x6fc021416b803e 0xffc0b5822f0c1e 0x13436788c5099a) (w 0x3ac10b8a2d0846 0x4bc0248677014e 0x2d32021c01f19e6 0x29dc00b81b50626))) (q (q (w 0x7c0248677186a 0x8bc1f7803c81d7 0x28b4021815301d6 0x7c679812f014e) (w 0x46c0b88898807b 0xf9419181f08087 0x5c0e781c10222 0x28b42eb852b032a)) (q (w 0x108c6f4801d0086 0x4dc025812f0c82 0x7c014821702c2 0x6e200eccf3007a) (w 0x3cc12f403d803e 0x315c053c017028a 0x314401e84551122 0x313c44a821702e6)))) (q (q (q (w 0x23436f80611892 0x33cc00e812f0846 0x4946ee40eb803e 0x135409f841c8223) (w 0x3a4333831f0682 0x1dd43a9843507f2 0x19dc01e84551bea 0x108c04686df0092)) (q (w 0x3a600f82170792 0x125463683130355 0x6ca08dc01f0ede 0x8bc2b18573073e) (w 0x210c1f7845500b6 0x3a408d81730e9a 0x12433b8111042e 0x65c097808d0dbe))) (q (q (w 0xfa02dc04d0d9e 0x19dc62b80170152 0x1b3c02588e10092 0x6201fc01f009a) (w 0x5c0bf825f12ea 0x6600f821718ae 0x15c1f783f906c5 0x19dc3b7873b068e)) (q (w 0x50a02bc12f0092 0x1e5c62b80170022 0xfc00c805702e6 0x1840cb805b08ee) (w 0x134367804b11c2 0x33cc00e812f0846 0x3a2008c01f01d6 0x1ffc42a88a70032))))))) (q (q (q (q (q (q (w 0x4bc21180610022 0x622008ccf3003a 0x115425181b7060e 0x663bf8775020a) (w 0x157c3748573038d 0x21b41fc8455016a 0x6403d84350eba 0x5841e4808d0dbe)) (q (w 0x660978de90086 0x7dc0a482790be5 0x2840b4875d0e72 0x56c2d984a3020a) (w 0x2ac68b808904ee 0x1bd40e080e50f06 0x43402181950032 0x4dc6f48217033e))) (q (q (w 0x4bc008802902c2 0x12433b806119e6 0x134367804b0c82 0x68a008c01f003a) (w 0x23146098c51062a 0x312462782750092 0x22540088cf30046 0x137c07c81b08033)) (q (w 0x62c00c80a30bae 0x6600f80110046 0x4bc211826b1435 0xc5400c8cf302c2) (w 0x36ba00cc0110046 0x25c0408c51073e 0x5f4628401d9826 0x304c44a8c4f02e6)))) (q (q (q (w 0x8c02488c51892 0xfe00c80610022 0x10e11086c90651 0x117c2eb84850675) (w 0x6401180cb0086 0xfe00f8011007e 0x12546c180970edd 0x2132021c77f0e2e)) (q (w 0x9d40dd8161012e 0x10c02686ff0396 0x211a021c049118a 0x21ec06e860f012e) (w 0x1bfc01480430ef2 0x12c02686910bf6 0x15e011845f0092 0x5841a080c30edd))) (q (q (w 0x16f44f48d830c56 0x124462877f0e2e 0x78a02dc0911312 0x4bc50d89110922) (w 0x114c02d81cb02c2 0x1bfc01480230086 0x33cc03d4029809a 0x15c014877910f6)) (q (w 0x640308011007e 0x6600f8a210023 0x2502014c045045d 0xe545c1815f03d6) (w 0x374394403f82fe 0x40a021c7390e2e 0x69c091843504f6 0x224462783c902f6))))) (q (q (q (q (w 0xadc0de82ad053a 0x6a44f3890709ea 0x4c40aa8b750caa 0x8c10281db00ca) (w 0x17ec320824500c2 0xa8c04889890096 0x312410b8049118a 0x15e00c8011008e)) (q (w 0x97c01f80f30ee9 0x18402b8017028a 0x234357804b11c2 0x85c02488c50546) (w 0x6400880471892 0x15e00f8108807f 0x196202dc01f0ded 0x7c5214065803e))) (q (q (w 0x22600f8a388103 0x77a048c01f05a5 0x7c26240a1803e 0x2a600f89028147) (w 0x66a013c01f004d 0x7c32940b5803e 0x32e00f84428187 0xca015c01f0055)) (q (w 0x149c053401f803e 0xa8c030803f042e 0x313c6248049118a 0x7400c8011008e) (w 0x1243488c49189e 0x11c00c845f0046 0xe3c03d401d8022 0x201439087670067)))) (q (q (q (w 0x226421b82a2807f 0xe7c03240a7989e 0x125422a815d0ac6 0x336c09740dd8eea) (w 0x9b414e82c101e6 0x39610b804b0bf6 0x81401180a5093d 0x5d40bf80170a4e)) (q (w 0x85c07280dc814b 0x10a06ec08d0dbe 0x12c2fd8a1b0202 0x10e01f804d0dfe) (w 0x37402180970051 0x231401f80a7014a 0x117c00e80490d22 0x6403080110046))) (q (q (w 0x149402381cc803b 0x29a014c011003a 0x10a01fc049118a 0x149402486911222) (w 0x74008802900c2 0x14ac00b40118032 0x760c980168033 0x672014c077002d)) (q (w 0x1d400b4043838a 0x1de0ee801680eb 0x5a04bc1c50415 0x31cc00b40a58412) (w 0x3760e282e0814f 0x15f2054c0a9002d 0x66400b40e5838a 0x3ae0e287aa81d3)))))) (q (q (q (q (q (w 0x2d2079c1c50631 0x2db400b40b5838a 0x40e5aa80168203 0x152a042c085002d) (w 0x22c00b4105838a 0x32e0e280ca8117 0x21a084c36d002d 0x7140d04087838a)) (q (w 0x4464938016821b 0x5a08dc191002d 0x1c00b412382b2 0x4960c18016800f) (w 0x2a9200bc187002d 0x17ca098c0230022 0x1cc0bb85fb01de 0x2f402580d50292))) (q (q (w 0x12a40fa81350092 0x11c3f187e7028e 0x1b409887eb0316 0x1e143ea812b071e) (w 0x1d0c38f87650fbe 0x1ce00880230fca 0x1d9403980330fd9 0xce00880230e3e)) (q (w 0x90401e855b011d 0x11c375867b04a2 0x1fac06880e100a2 0xfec21184350002) (w 0x1b7c1fa83f907de 0x1d943ef808d025e 0xe3c01984cd0e86 0xffc01180110e3e)))) (q (q (q (w 0x1b45bf403d8b6e 0x23840c781a50a4a 0x1f5401e80230096 0x8c008871f0066) (w 0xf403d87ec807b 0x4438f838f0eca 0x6b45ac403d8046 0xf43ee80d90856)) (q (w 0x1d9438f8033071e 0x4601180110faa 0x35a019c4a701b9 0x45c01d403d9846) (w 0x63a023c3330232 0x35143a9406d89d2 0x147c3a940738e2a 0xf4194407b8e9a))) (q (q (w 0x29403f805e807b 0x23e0088b65056a 0x42068c2c90021 0x42c008401d803a) (w 0x35e073801081ab 0x4206cc0e30021 0xac400840dd81be 0x386166801081bf)) (q (w 0x42071c2cb0021 0x63400840e78302 0x42e47e801081df 0x4208ccb190021) (w 0x70c008413194e2 0x2960528010826b 0x4209bcaef0021 0x32a4008413f93f6))))) (q (q (q (q (w 0x5164e380108287 0x42053c0a70021 0x25fc00840818102 0x2a60548010828f) (w 0x420a4c2990021 0x3ac008415385b6 0x3ce079801081d7 0x42080c1010021)) (q (w 0x266400841038206 0x216042801082ab 0x42061c0c30021 0x41400841598c2e) (w 0x22e0458010820b 0x42065c0cb0021 0x120400840b7816e 0x57e317801082b7))) (q (q (w 0x420b4c1fd0021 0x924008416382c6 0x5ce47b801082d7 0x42084c1090021) (w 0x21c008402f805e 0x5de5b28010810f 0x420bdcbef0021 0x444008410d821a)) (q (w 0x46e08d80108223 0x42003c0070021 0x5c0084125824a 0x5f61158010802f) (w 0x42066c0cd0021 0x17400840318062 0x460b2801080bb 0x3fc0f6802b0041)))) (q (q (q (w 0x75c051402181b6 0x8dc06d80210b3a 0x25b4053402183da 0x294053402b8032) (w 0x29dc04e402b8056 0x614015409d98a6 0x11b423581328057 0x296530869e8147)) (q (w 0x1de5e68077031d 0x48c08480290199 0x3360038c12814f 0x33c0a480350215) (w 0x340c62280f081ff 0x36ec09685c7088a 0x24403f80850116 0x40c0808177030a))) (q (q (w 0x1c00c801d014e 0x17a00cc0d7019a 0x23c092811100ee 0x31200ec01901ae) (w 0x1de003817d0186 0x3540ab811102f5 0x7403b807500be 0x25200ec01901ae)) (q (w 0xe7c055800100aa 0xc014805f02fa 0x35c0038019003a 0x7601580a68033) (w 0x19dc02b806300e5 0x1c00083ef0092 0xac055807a8057 0x641f780490d0a))))))))) (q (q (q (q (q (q (w 0x292015c0070002 0xb401b857302a2 0x18c11082710076 0x1c054805701aa) (w 0xb608d82b701d2 0x314073809900d1 0x1a6433b802b005a 0x1c066804d0092)) (q (w 0xae00c801d08be 0x41a016c3ef00f5 0xb4074803d19e6 0x1401480570156) (w 0x12401586990d0a 0x33400e845f009a 0x7600c80070002 0x5c50d80390e99))) (q (q (w 0x33c00c800107de 0x4ba00bc007003a 0xf4014ca1b19e6 0x4ac22f801701d2) (w 0x37400c8007019a 0x4ea00bc023003a 0x5a00cc2fb01ea 0x10ac6284017834a)) (q (w 0x32ca00ec12f189e 0xae094810d049e 0xde04988d700f1 0x51a01dc0d117bd) (w 0x1f40f581750032 0x32400c403d80de 0x156043809b0276 0x640fd80e301bd)))) (q (q (q (w 0x5d401b81eb0076 0x2d201bc0cb026a 0x4540b4405f81de 0x2d4c5c7805680c7) (w 0x4a40214069802e 0x10e07581690276 0x2d4c03180b900ad 0x3aa037c0b7002e)) (q (w 0x41a034c01700d2 0x1ce00088c503e6 0x5240a9817111a5 0x39203ac0dd01b2) (w 0x41a019c0170066 0x100a03bc715071e 0xe2c1d284290296 0x1d0c3a6875d0166))) (q (q (w 0xfbc01681070e7a 0x12446286910d0a 0xe601c80fc805b 0x112037c02300dd) (w 0x8c022c001005e 0x5ca037c06f00f3 0xae011802b0276 0x359404b803b03f5)) (q (w 0x14c07c815880f7 0x14e011813500c6 0x3203dc0ef00f5 0x1ec0a280970076) (w 0x2314162407b9aca 0x14c034807b0092 0x3dc03780170056 0x5c274891080a7))))) (q (q (q (q (w 0x5c037802b0052 0x5d40e4402b80a6 0x5c04381370032 0x2ec01d40198046) (w 0xdc03180ef03f6 0xde0118017026a 0x1e7400a8ba91745 0x2f40f5803a802b)) (q (w 0x8c0ba80ef03f6 0xa3c13480648077 0x5401d8145001a 0x57438d80370142) (w 0x64024867700c2 0x5c029806f0056 0x14c0158019007e 0x2d4c02b401580de))) (q (q (w 0x5c00a800b0172 0x4d402f80628017 0x1da00ac023002e 0x1a64017801507de) (w 0x8c0058001009a 0xcc016401580de 0x32c609836b00e6 0x23436f80150106)) (q (w 0x2c01780010092 0x8c00b806f021e 0x2fc01380568017 0x33cc0b040158016) (w 0x10c00a816f005e 0x5c0058003000a 0x5bc03040038046 0x51c3db807501fe)))) (q (q (q (w 0x45408e8121023e 0xc06e80d9022e 0x10405f809c800b 0x1437a818501ae) (w 0x5e4578400b8006 0x4e4005804d0d9e 0x6140208cf3024e 0x12c4708049118a)) (q (w 0xc37a80d7002e 0xa2005c0050046 0x35c005801582de 0x2c244a2400b8006) (w 0x154043803d0162 0x12434880cf00da 0x66011804b11c2 0x2b4189838f015d))) (q (q (w 0x18400c8a1b025e 0x5c37a80bf0016 0xc06b80dd0046 0x286c01c4005800a) (w 0x35c002802f0002 0x60118003019e 0x304008400380b2 0x13c12b8081017e)) (q (w 0x7a002c0d701b6 0x2e06b80db00b6 0x35c09f82550035 0x1c40558c528023) (w 0x1734082820d02ce 0x660008017048a 0x4133800301d9 0x36c02d81128007)))))) (q (q (q (q (q (w 0x4f200dc001035e 0x47419180fb02ce 0x58c0638137028e 0x46428784e3029a) (w 0x173c0ad81550436 0x63c07080ed00ba 0x1400a8001000a 0x5603c80058002)) (q (w 0x6a001c0e10005 0x3bc0a2401b81ae 0x359437a80f3001a 0x36000816b002e) (w 0x5b200fc14f0439 0x1014394402799e6 0x4f44d1839f03ea 0x11c05f832519e6))) (q (q (w 0x23942fc83650ae6 0x1a7434d86890bee 0x36406e80270d32 0x18400b800d019e) (w 0x6c50d80f70062 0x5403c80030002 0x50411b8baa8007 0x2a006c1d901c2)) (q (w 0x34c1d7400b8002 0x1c5404f803507ea 0xcc41c783890e52 0x231c00f8cdd0146) (w 0xf540308093025e 0x340ec800b1436 0x5c001800108be 0xe0118045002a)))) (q (q (q (w 0x36c0708089054d 0x72005c0d70022 0x13434c800b19e6 0x3607b800b8002) (w 0x400880e10041 0x9dc0a140118046 0x38409880190a82 0x44076803f031e)) (q (w 0xc006845f0016 0xe03c8001002a 0x5c1a382d70e3d 0x1d9402887dd0856) (w 0x1403080230002 0xc3a1826f0006 0xe00480018046 0x2002c2f90001))) (q (q (w 0x4c0004009801e 0x3617b80008017 0x2007c78d0001 0x157409740119022) (w 0x240af8661071a 0x34002800b0006 0x19dc5708b108027 0x57c40683470092)) (q (w 0xc009816f1036 0x5600680050002 0xe2c1d0844d013d 0x209c5758817004a) (w 0x57c406831b07da 0x5bc40d8049118a 0x400780110026 0x52007c00d000a))))) (q (w 0x2c00180090f3a 0x1ac033800e8013 0x57c406834715c2 0x202402486771622) (w 0x5bc40d8009000e 0x1400180010026 0x1a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h44 h48 h55 h59 h61 h79 h80 h95 h96 h112 h123 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u108 := (R u44 Z2223 44)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576964 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4062,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 Z1213 96),Z2294,Z3384⟩,⟨⟨(R Z379 u16 16),Z4167,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1404,(R (R Z2619 u55 55) u59 59),Z3718⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1731 98),Z2767,Z3874⟩,⟨Z1039,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2990,Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4097,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1262,(R Z2328 u125 125),Z3517⟩,⟨Z455,(R Z1471 u61 61),(R Z2646 u123 123),Z3763⟩,⟨(R u82 Z903 82),Z1780,Z2805,(R Z3902 u72 72)⟩,⟨Z1075,Z2065,Z3084,Z4005⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4126,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1297 18),(R (R Z2378 u78 78) u112 112),Z3579⟩,⟨(R u79 Z557 79),Z1510,Z2690,Z3806⟩,⟨Z949,Z1852,Z2889,(R Z3922 u76 76)⟩,⟨(R u82 Z1121 82),Z2114,Z3220,Z4023⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z4151,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,(R Z1365 u59 59),Z2538,Z3639⟩,⟨(R u79 Z657 79),(R u96 Z1643 96),Z2729,Z3839⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),(R Z3942 u78 78)⟩,⟨(R Z1176 u95 95),(R (R Z2219 u108 108) u123 123),(R u63 (R u48 Z3270 48) 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1226 96),(R (R Z2302 u47 47) u61 61),Z3410⟩,⟨(R u1 Z421 1),(R u96 Z1425 96),Z2624,Z3733⟩,⟨(R (R u79 Z776 79) u95 95),(R u98 Z1737 98),Z2781,Z3881⟩,⟨Z1052,(R u48 (R u39 Z2013 39) 48),Z2995,Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1268,(R u48 Z2332 48),Z3539⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1481,Z2654,Z3774⟩,⟨(R u82 Z910 82),(R Z1795 u103 103),(R u127 Z2843 127),(R Z3908 u72 72)⟩,⟨(R u18 Z1083 18),Z2080,(R Z3093 u59 59),Z4009⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4130,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1311,(R u127 (R u79 Z2424 79) 127),Z3594⟩,⟨Z573,(R u96 Z1527 96),Z2697,Z3816⟩,⟨Z960,(R u39 Z1867 39),Z2898,(R Z3927 u76 76)⟩,⟨Z1132,(R u44 (R u34 Z2128 34) 44),(R (R Z3224 u125 125) u128 128),Z4028⟩⟩,⟨⟨⟨Z306,Z4155,Z306,Z306⟩,Z1370,(R u34 (R u18 Z2557 18) 34),Z3651⟩,⟨Z663,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2739,Z3847⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),(R Z3947 u78 78)⟩,⟨(R Z1181 u95 95),(R u48 (R u44 Z2224 44) 48),Z3319,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4089,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1239,Z2311,Z3452⟩,⟨Z429,(R u96 Z1438 96),Z2632,Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R Z1745 u66 66) 98),Z2788,Z3885⟩,⟨Z1063,(R u39 Z2021 39),Z3004,Z3992⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4117,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1280,(R u48 Z2342 48),Z3550⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),Z2665,Z3789⟩,⟨Z917,(R u44 (R u34 Z1810 34) 44),Z2859,(R Z3913 u72 72)⟩,⟨(R u18 Z1095 18),Z2091,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4143,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1325 82),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3604⟩,⟨Z624,Z1535,Z2707,Z3827⟩,⟨Z964,Z1887,(R Z2909 u128 128),(R Z3933 u76 76)⟩,⟨(R Z1154 u55 55),(R u98 Z2160 98),(R u63 Z3236 63),Z4032⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4159,(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3682⟩,⟨Z680,(R u34 (R u1 Z1668 1) 34),(R Z2751 u125 125),Z3858⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),(R Z3953 u78 78)⟩,⟨Z1188,(R u44 Z2233 44),Z3327,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4093,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1251,(R Z2323 u125 125),Z3495⟩,⟨(R u65 Z447 65),Z1453,(R Z2642 u123 123),Z3758⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1764 39),Z2800,(R Z3898 u72 72)⟩,⟨Z1070,(R (R (R Z2059 u72 72) u103 103) u112 112),Z3015,Z3998⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4121,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1286,Z2354,Z3574⟩,⟨(R u79 Z551 79),Z1506,Z2679,Z3799⟩,⟨Z935,(R u98 Z1826 98),(R Z2883 u55 55),(R Z3917 u72 72)⟩,⟨(R u82 Z1113 82),Z2103,(R Z3198 u61 61),Z4017⟩⟩,⟨⟨⟨Z249,Z4147,Z249,Z249⟩,Z1341,Z2512,Z3632⟩,⟨Z628,(R u63 Z1566 63),(R (R Z2722 u55 55) u61 61),Z3832⟩,⟨(R u18 Z971 18),(R Z1904 u103 103),Z2920,(R Z3937 u76 76)⟩,⟨Z1162,(R (R Z2196 u47 47) u59 59),(R u63 Z3265 63),Z4037⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z4163,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1397,Z2597,Z3688⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1694 65) 98),Z2756,Z3862⟩,⟨Z1027,(R u39 Z1962 39),Z2969,(R Z3957 u78 78)⟩,⟨Z1201,(R u48 (R u44 Z2241 44) 48),Z3337,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4063,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1215,(R (R Z2297 u47 47) u61 61),Z3395⟩,⟨Z406,(R Z1420 u32 32),(R (R Z2620 u55 55) u59 59),Z3719⟩,⟨(R u80 (R u79 Z757 79) 80),(R u98 Z1732 98),Z2768,Z3875⟩,⟨Z1043,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2991,Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4098,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1264,Z2329,Z3524⟩,⟨Z460,(R Z1473 u61 61),Z2647,Z3764⟩,⟨(R u82 Z906 82),Z1781,(R u127 Z2834 127),(R Z3904 u72 72)⟩,⟨Z1076,Z2070,(R u44 Z3085 44),Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4127,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1299 18),(R (R Z2379 u78 78) u112 112),Z3585⟩,⟨Z558,Z1519,Z2691,Z3808⟩,⟨Z950,(R u39 Z1854 39),Z2892,(R Z3923 u76 76)⟩,⟨Z1126,Z2115,Z3221,Z4024⟩⟩,⟨⟨⟨Z300,Z4152,Z300,Z300⟩,(R Z1366 u59 59),Z2539,Z3641⟩,⟨(R u79 Z658 79),(R u96 (R u80 Z1644 80) 96),Z2730,Z3840⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61),(R Z3943 u78 78)⟩,⟨(R Z1177 u95 95),(R (R Z2220 u108 108) u123 123),(R u63 (R u48 Z3272 48) 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4083,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1231 u72 72),Z2304,Z3427⟩,⟨(R u1 Z423 1),(R u96 Z1427 96),Z2626,Z3735⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2782,Z3882⟩,⟨Z1053,(R u48 (R u39 Z2016 39) 48),Z2997,Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4102,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1273,(R u48 Z2333 48),Z3540⟩,⟨Z512,Z1490,Z2655,Z3784⟩,⟨(R u82 Z912 82),Z1799,(R u127 Z2847 127),(R Z3910 u72 72)⟩,⟨(R u18 Z1087 18),Z2083,Z3112,Z4010⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4131,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1316 82),(R u127 (R u79 Z2427 79) 127),Z3595⟩,⟨(R u44 Z574 44),(R u96 Z1528 96),Z2699,Z3817⟩,⟨Z961,(R u39 Z1868 39),Z2901,(R Z3929 u76 76)⟩,⟨Z1146,(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128),Z4029⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4156,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1381,(R u34 (R u18 Z2560 18) 34),Z3661⟩,⟨Z664,Z1659,(R Z2747 u125 125),Z3848⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),(R Z3948 u78 78)⟩,⟨Z1182,(R u48 (R u44 Z2228 44) 48),Z3321,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1242,Z2313,Z3456⟩,⟨(R u65 Z437 65),(R Z1444 u76 76),Z2633,Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2793,Z3886⟩,⟨Z1064,(R u48 Z2025 48),Z3007,Z3995⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4118,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,Z1282,(R u48 Z2343 48),Z3553⟩,⟨Z532,(R (R Z1497 u95 95) u125 125),Z2671,Z3791⟩,⟨Z922,(R u34 Z1811 34),Z2872,(R Z3914 u72 72)⟩,⟨(R u82 Z1103 82),Z2093,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4144,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1329 82),Z2488,Z3611⟩,⟨Z625,(R u96 Z1539 96),Z2710,Z3829⟩,⟨Z966,Z1898,(R Z2910 u128 128),(R Z3934 u76 76)⟩,⟨(R Z1155 u55 55),(R u98 Z2161 98),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z4033⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4160,(R Z321 u15 15),(R Z321 u15 15)⟩,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3683⟩,⟨Z681,(R u34 (R u1 Z1669 1) 34),(R Z2752 u125 125),Z3859⟩,⟨Z1021,(R u98 Z1949 98),Z2965,(R Z3954 u78 78)⟩,⟨Z1189,(R u48 (R u44 Z2235 44) 48),Z3328,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4094,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1254,(R Z2325 u125 125),Z3496⟩,⟨(R u65 Z449 65),Z1464,Z2643,Z3759⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1765 39),Z2801,(R Z3899 u72 72)⟩,⟨Z1071,(R (R (R Z2061 u72 72) u103 103) u112 112),Z3016,Z4002⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1288,Z2361,Z3575⟩,⟨Z554,Z1507,Z2680,Z3800⟩,⟨Z937,(R u98 Z1828 98),(R Z2884 u55 55),(R (R Z3918 u76 76) u78 78)⟩,⟨(R u82 Z1115 82),Z2106,(R Z3199 u61 61),Z4018⟩⟩,⟨⟨⟨Z261,Z4148,Z261,Z261⟩,Z1343,Z2513,Z3633⟩,⟨Z638,(R u63 Z1568 63),(R (R Z2724 u55 55) u61 61),Z3833⟩,⟨(R u18 Z972 18),Z1905,Z2922,(R Z3938 u76 76)⟩,⟨Z1168,Z2209,(R u63 Z3266 63),Z4039⟩⟩,⟨⟨⟨(R Z374 u16 16),Z4164,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1398,Z2610,Z3697⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 (R u65 Z1695 65) 98),Z2757,Z3866⟩,⟨Z1032,(R u39 Z1965 39),Z2971,(R Z3958 u78 78)⟩,⟨(R Z1203 u32 32),(R u48 (R u44 Z2242 44) 48),Z3339,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1217 96),(R (R Z2299 u47 47) u61 61),Z3397⟩,⟨(R u1 Z417 1),(R u96 Z1421 96),Z2621,Z3722⟩,⟨(R u80 (R u79 Z759 79) 80),(R u98 Z1735 98),Z2778,Z3878⟩,⟨Z1044,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2992,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1265,(R u48 Z2330 48),Z3536⟩,⟨Z471,Z1478,Z2652,Z3765⟩,⟨(R u82 Z907 82),Z1792,(R u127 Z2837 127),(R Z3905 u72 72)⟩,⟨(R u18 Z1077 18),Z2076,Z3089,Z4007⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4128,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1303 18),(R (R Z2381 u78 78) u112 112),Z3591⟩,⟨(R Z562 u76 76),(R Z1521 u32 32),Z2693,Z3809⟩,⟨Z951,(R u39 Z1855 39),Z2895,(R Z3924 u76 76)⟩,⟨Z1129,(R u34 Z2122 34),Z3222,Z4026⟩⟩,⟨⟨⟨Z303,Z4153,Z303,Z303⟩,(R Z1367 u59 59),Z2541,Z3642⟩,⟨(R u79 Z659 79),(R u96 (R u80 Z1646 80) 96),Z2733,Z3841⟩,⟨(R u18 Z986 18),(R u98 Z1932 98),Z2946,(R Z3944 u78 78)⟩,⟨(R Z1179 u95 95),(R (R Z2221 u108 108) u123 123),Z3317,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4084,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1235,Z2307,Z3428⟩,⟨(R u1 Z424 1),Z1429,Z2627,Z3737⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),Z2783,Z3883⟩,⟨Z1057,(R u48 (R u39 Z2019 39) 48),Z2998,Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1274,Z2339,Z3542⟩,⟨Z515,(R Z1494 u95 95),Z2656,Z3786⟩,⟨(R u82 Z914 82),(R u44 (R u34 Z1801 34) 44),(R u127 Z2850 127),(R Z3911 u72 72)⟩,⟨(R u18 Z1089 18),Z2086,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4132,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1319 82),(R u48 (R u44 Z2446 44) 48),Z3596⟩,⟨(R u44 Z575 44),(R u96 Z1530 96),Z2700,Z3823⟩,⟨Z962,Z1877,(R Z2906 u128 128),(R Z3930 u76 76)⟩,⟨(R Z1151 u55 55),(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128),Z4030⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4157,(R u39 Z310 39),(R u39 Z310 39)⟩,(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),Z3665⟩,⟨(R Z669 u78 78),(R u34 (R u1 Z1663 1) 34),(R Z2748 u125 125),Z3849⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),(R Z3950 u78 78)⟩,⟨Z1185,(R u48 (R u44 Z2229 44) 48),Z3323,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4091,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1247,Z2315,Z3488⟩,⟨(R u65 Z443 65),Z1447,Z2639,Z3745⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1752 39),Z2794,(R (R Z3895 u72 72) u76 76)⟩,⟨Z1065,(R u48 Z2028 48),Z3010,Z3996⟩⟩,⟨⟨⟨Z194,Z4119,Z194,Z194⟩,Z1283,(R u48 Z2344 48),Z3561⟩,⟨(R Z534 u15 15),(R (R Z1499 u95 95) u125 125),Z2673,Z3792⟩,⟨Z926,(R u44 (R u34 Z1813 34) 44),(R Z2880 u55 55),(R Z3915 u72 72)⟩,⟨(R u82 Z1107 82),Z2096,(R (R Z3123 u108 108) u128 128),Z4015⟩⟩,⟨⟨⟨Z244,Z4145,Z244,Z244⟩,(R u82 Z1332 82),Z2499,Z3613⟩,⟨Z626,(R u96 Z1541 96),Z2719,Z3830⟩,⟨Z967,(R Z1900 u103 103),(R Z2911 u128 128),(R Z3935 u76 76)⟩,⟨Z1156,Z2170,(R u127 Z3260 127),Z4034⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4161,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3684⟩,⟨Z691,(R u98 (R u65 Z1689 65) 98),Z2753,Z3860⟩,⟨Z1023,Z1955,Z2966,(R Z3955 u78 78)⟩,⟨Z1192,(R u48 (R u44 Z2236 44) 48),Z3333,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4095,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1259,(R Z2326 u125 125),Z3498⟩,⟨(R u65 Z450 65),(R Z1469 u61 61),(R Z2644 u123 123),Z3761⟩,⟨(R u82 Z901 82),Z1766,Z2802,(R Z3900 u72 72)⟩,⟨Z1072,(R (R (R Z2062 u72 72) u103 103) u112 112),Z3017,Z4003⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4123,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1290 18),Z2363,Z3577⟩,⟨(R u79 Z555 79),Z1508,Z2681,Z3801⟩,⟨Z938,(R u98 Z1829 98),Z2886,(R Z3920 u76 76)⟩,⟨(R u82 Z1119 82),Z2109,(R Z3200 u61 61),Z4020⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4149,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R Z1363 u59 59),Z2525,Z3635⟩,⟨(R Z639 u15 15),(R u63 Z1571 63),(R (R Z2726 u55 55) u61 61),Z3835⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),(R Z3939 u76 76)⟩,⟨Z1171,(R (R Z2217 u108 108) u123 123),(R u63 (R u48 Z3267 48) 63),Z4040⟩⟩,⟨⟨⟨(R Z377 u16 16),Z4165,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1402,(R (R Z2615 u55 55) u59 59),Z3703⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 (R Z1729 u2 2) 34),Z2761,Z3868⟩,⟨Z1037,(R u39 Z1971 39),Z2972,(R Z3959 u78 78)⟩,⟨(R u96 Z1210 96),(R u44 Z2247 44),Z3341,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1223 96),(R (R Z2300 u47 47) u61 61),Z3399⟩,⟨(R u1 Z420 1),Z1424,Z2623,Z3726⟩,⟨(R u79 Z768 79),(R u98 Z1736 98),Z2779,Z3880⟩,⟨Z1051,Z2011,Z2994,Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1267,(R u48 Z2331 48),Z3538⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z1479,Z2653,Z3773⟩,⟨(R u82 Z909 82),(R Z1794 u103 103),(R u127 Z2841 127),(R Z3907 u72 72)⟩,⟨(R u18 Z1081 18),Z2077,(R u44 Z3091 44),Z4008⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4129,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1306 18),(R u127 Z2420 127),Z3593⟩,⟨Z568,(R Z1526 u32 32),Z2696,Z3813⟩,⟨Z952,(R u39 Z1866 39),Z2897,(R Z3926 u76 76)⟩,⟨Z1130,(R u34 Z2125 34),Z3223,Z4027⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4154,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1369,(R u34 (R u18 Z2551 18) 34),Z3644⟩,⟨(R u79 Z660 79),(R u96 (R u80 Z1649 80) 96),Z2738,Z3842⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2948,(R Z3945 u78 78)⟩,⟨(R Z1180 u95 95),(R Z2222 u123 123),Z3318,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4088,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1236,Z2309,Z3445⟩,⟨(R u1 Z426 1),(R u96 Z1433 96),Z2630,Z3738⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2787,Z3884⟩,⟨Z1058,(R u48 (R u39 Z2020 39) 48),Z3003,Z3991⟩⟩,⟨⟨⟨Z139,Z4116,Z139,Z139⟩,Z1277,(R u48 Z2341 48),Z3543⟩,⟨Z520,(R (R Z1495 u95 95) u125 125),Z2664,Z3787⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),(R Z2855 u103 103),(R Z3912 u72 72)⟩,⟨(R u18 Z1094 18),Z2088,(R (R Z3119 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4142,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1323 82),(R u48 Z2449 48),Z3602⟩,⟨Z618,Z1533,Z2706,Z3826⟩,⟨Z963,Z1886,(R Z2907 u128 128),(R Z3932 u76 76)⟩,⟨(R Z1153 u55 55),(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128),Z4031⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4158,(R u39 Z316 39),(R u39 Z316 39)⟩,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3680⟩,⟨Z679,(R u34 (R u1 Z1666 1) 34),(R Z2750 u125 125),Z3854⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),(R Z2963 u125 125),(R Z3951 u78 78)⟩,⟨Z1186,(R u48 (R u44 Z2230 44) 48),Z3325,Z4051⟩⟩⟩,⟨⟨⟨⟨Z88,Z4092,Z88,Z88⟩,Z1248,Z2320,Z3493⟩,⟨(R u65 Z446 65),Z1452,(R Z2641 u123 123),Z3756⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1763 39),Z2795,(R (R Z3896 u72 72) u78 78)⟩,⟨Z1069,(R u48 Z2031 48),Z3013,Z3997⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1285,(R u48 Z2345 48),Z3564⟩,⟨(R u79 Z550 79),Z1500,Z2678,Z3794⟩,⟨Z934,(R u34 Z1815 34),(R Z2881 u55 55),(R Z3916 u72 72)⟩,⟨(R u82 Z1109 82),Z2102,Z3177,Z4016⟩⟩,⟨⟨⟨Z247,Z4146,Z247,Z247⟩,Z1337,Z2511,Z3620⟩,⟨Z627,(R Z1551 u78 78),(R (R Z2721 u55 55) u61 61),Z3831⟩,⟨Z970,(R Z1901 u103 103),Z2912,(R Z3936 u76 76)⟩,⟨Z1159,(R u44 Z2172 44),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4036⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4162,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1394,Z2594,Z3686⟩,⟨(R Z693 u16 16),(R u98 (R u65 Z1692 65) 98),Z2755,Z3861⟩,⟨Z1025,(R u39 Z1959 39),Z2968,(R Z3956 u78 78)⟩,⟨Z1198,(R u48 (R u44 Z2240 44) 48),Z3335,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4096,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1260,(R Z2327 u125 125),Z3505⟩,⟨(R u65 Z452 65),(R Z1470 u61 61),(R Z2645 u123 123),Z3762⟩,⟨(R u82 Z902 82),Z1770,Z2804,(R Z3901 u72 72)⟩,⟨Z1074,Z2064,Z3071,Z4004⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4125,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1293 18),(R (R Z2377 u78 78) u112 112),Z3578⟩,⟨(R u79 Z556 79),Z1509,Z2682,Z3803⟩,⟨Z948,(R u98 Z1837 98),Z2888,(R Z3921 u76 76)⟩,⟨(R u82 Z1120 82),Z2112,(R Z3201 u61 61),Z4021⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4150,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R Z1364 u59 59),Z2537,Z3637⟩,⟨(R u79 Z656 79),(R (R Z1574 u15 15) u32 32),Z2727,Z3837⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),(R Z3941 u78 78)⟩,⟨Z1174,(R Z2218 u108 108),(R u63 Z3269 63),Z4042⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4166,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1403,(R (R Z2616 u55 55) u59 59),Z3704⟩,⟨(R u80 (R u79 Z754 79) 80),(R u98 Z1730 98),Z2762,Z3873⟩,⟨Z1038,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2978,(R Z3960 u78 78)⟩,⟨Z1212,Z2276,Z3359,Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
