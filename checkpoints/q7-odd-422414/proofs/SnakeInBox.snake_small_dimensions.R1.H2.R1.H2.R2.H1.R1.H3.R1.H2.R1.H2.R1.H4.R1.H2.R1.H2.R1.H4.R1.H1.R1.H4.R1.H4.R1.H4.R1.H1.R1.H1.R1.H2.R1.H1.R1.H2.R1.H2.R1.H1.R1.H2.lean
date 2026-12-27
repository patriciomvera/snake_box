import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2563650 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3288719405) (lf 128108608643271) (lf 141838208024582)) (node (lf 6493974569610265067656) (lf 101717107974297) (lf 3285391) (lf 6493974569610265067656)) (node (lf 6107127819) (lf 6107537483) (lf 1982578) (lf 6107127819)) (node (lf 127005875314855) (lf 16443449557) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 13355835527) (lf 100617462112403) (lf 58830449360938) (lf 13355835527)) (node (lf 12013723795) (lf 103366643826842) (lf 3162419) (lf 12013723795)) (node (lf 3394471143134332141580) (lf 7315496973) (lf 3394471143134332141580) (lf 3394471143134332141580)) (node (lf 12416589993) (lf 5973401685) (lf 12416589993) (lf 12416589993))) (node (node (lf 2885804043) (lf 4094074901) (lf 64329148424243) (lf 2885804043)) (node (lf 3691192343) (lf 4026990640) (lf 83572547584016) (lf 3691192343)) (node (lf 2147696662) (lf 114912656949392) (lf 2147696662) (lf 2147696662)) (node (lf 129205167022219) (lf 121510733439179) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 1171471) (lf 101717107957911) (lf 16443654324) (lf 1171471)) (node (lf 963870385950048390) (lf 117661167575174) (lf 1425454) (lf 963870385950048390)) (node (lf 1417385) (lf 133605361344659) (lf 1417385) (lf 1417385)) (node (lf 12684992653) (lf 995415378645057692) (lf 12684992653) (lf 12684992653)))) (node (node (node (lf 9799024774) (lf 97318524526737) (lf 127558852821158) (lf 9799024774)) (node (lf 1204243) (lf 1531963) (lf 3211543) (lf 1204243)) (node (lf 120407060603027) (lf 12175328519691929477130) (lf 120407060603027) (lf 120407060603027)) (node (lf 127005338427527) (lf 47834326425623) (lf 127005338427527) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 102816619585683) (lf 129758144512170) (lf 7305658333200028598407)) (node (lf 14161436819) (lf 4094124061) (lf 3178821) (lf 14161436819)) (node (lf 121508719730843) (lf 13758980237) (lf 121508719730843) (lf 121508719730843)) (node (lf 15637881001) (lf 119311441764505) (lf 15637881001) (lf 15637881001))) (node (node (lf 11476770955) (lf 16443154611) (lf 63228495937586) (lf 11476770955)) (node (lf 5838659591) (lf 178126521466952) (lf 126453501706256) (lf 5838659591)) (node (lf 1318945) (lf 50033618214931) (lf 1318945) (lf 1318945)) (node (lf 1417261) (lf 120410617757850) (lf 1417261) (lf 1417261))) (node (node (lf 3154239499) (lf 101167352135830) (lf 7785349176) (lf 3154239499)) (node (lf 101715094462601) (lf 7047159881) (lf 126456051843126) (lf 101715094462601)) (node (lf 1368103) (lf 1089990970819895442) (lf 1368103) (lf 1368103)) (node (lf 26941189349415) (lf 1777825) (lf 26941189349415) (lf 26941189349415)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 7047274537) (lf 2617434119)) (node (lf 5570224147) (lf 32989308665898) (lf 3227941) (lf 5570224147)) (node (lf 120409073868947) (lf 119860459298954) (lf 120409073868947) (lf 120409073868947)) (node (lf 1035927981128999046) (lf 47834259308566) (lf 1035927981128999046) (lf 1035927981128999046))) (node (node (lf 110511187370119) (lf 837769598330101906) (lf 7315742797) (lf 110511187370119)) (node (lf 99516339626131) (lf 499757) (lf 3318163) (lf 99516339626131)) (node (lf 6936696433977169445004) (lf 5033746447) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 10994736874783114616842) (lf 14564368537) (lf 10994736874783114616842) (lf 10994736874783114616842))) (node (node (lf 13624270987) (lf 12685058197) (lf 134156727763122) (lf 13624270987)) (node (lf 118207768879251) (lf 14228750536) (lf 117657945423896) (lf 118207768879251)) (node (lf 270361) (lf 133605092925651) (lf 270361) (lf 270361)) (node (lf 7315267629) (lf 6241869853) (lf 7315267629) (lf 7315267629))) (node (node (lf 122887) (lf 1515577) (lf 7785513020) (lf 122887)) (node (lf 7969822190145161576584) (lf 13490512009) (lf 126456320278586) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 6241820755) (lf 56628540203047) (lf 56628540203047)) (node (lf 26391433527310) (lf 194620672491619) (lf 26391433527310) (lf 26391433527310)))) (node (node (node (lf 11208302727) (lf 11289668611578937106450) (lf 1925227) (lf 11208302727)) (node (lf 10403094675) (lf 103916399648923) (lf 3162407) (lf 10403094675)) (node (lf 981886983818403978) (lf 5436448843) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 11879653543) (lf 118761685926038) (lf 11879653543) (lf 11879653543))) (node (node (lf 900812294115631238) (lf 3825639475) (lf 15906717900) (lf 900812294115631238)) (node (lf 954862087250813074) (lf 103916332548268) (lf 3285391) (lf 954862087250813074)) (node (lf 8117414157133615890572) (lf 4966629390) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129205167038635) (lf 50583642456138) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 86321394720907) (lf 30790016974886) (lf 7852679253) (lf 86321394720907)) (node (lf 118209782145171) (lf 5839052807) (lf 100066027552796) (lf 118209782145171)) (node (lf 10805813401) (lf 133604958691475) (lf 10805813401) (lf 10805813401)) (node (lf 15906218155) (lf 121510733455517) (lf 15906218155) (lf 15906218155))) (node (node (lf 96216999387271) (lf 3825655833) (lf 3187075) (lf 96216999387271)) (node (lf 6107144219) (lf 15638143177) (lf 1785946) (lf 6107144219)) (node (lf 100617059377319) (lf 14832804051) (lf 100617059377319) (lf 100617059377319)) (node (lf 96768768688270) (lf 16242262243) (lf 96768768688270) (lf 96768768688270))))) (node (node (node (node (lf 1138823) (lf 3288719401) (lf 128108608413863) (lf 1138823)) (node (lf 7674566190327676371080) (lf 101717107875993) (lf 3293443) (lf 7674566190327676371080)) (node (lf 6107389979) (lf 7181393995) (lf 6107389979) (lf 6107389979)) (node (lf 127004935774343) (lf 16443482325) (lf 127004935774343) (lf 127004935774343))) (node (node (lf 11208417415) (lf 133602945179827) (lf 130307900137643) (lf 11208417415)) (node (lf 14161207443) (lf 103366643761306) (lf 3277107) (lf 14161207443)) (node (lf 103914654638235) (lf 14027432139) (lf 103914654638235) (lf 103914654638235)) (node (lf 11879653513) (lf 5973401673) (lf 11879653513) (lf 11879653513))) (node (node (lf 2885902347) (lf 12416622771) (lf 63779392733266) (lf 2885902347)) (node (lf 5838675991) (lf 4026990624) (lf 85771570872336) (lf 5838675991)) (node (lf 2147696654) (lf 1728595) (lf 2147696654) (lf 2147696654)) (node (lf 837765199746654346) (lf 120960977617098) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 3154255887) (lf 101717107859607) (lf 16443408564) (lf 3154255887)) (node (lf 1253401) (lf 126457260597382) (lf 102266795671606) (lf 1253401)) (node (lf 1482921) (lf 1089990970954121427) (lf 1482921) (lf 1482921)) (node (lf 15906349229) (lf 1810649) (lf 15906349229) (lf 15906349229)))) (node (node (node (lf 1105927) (lf 97318524493969) (lf 127558852591782) (lf 1105927)) (node (lf 1812111379) (lf 33539064487979) (lf 3244315) (lf 1812111379)) (node (lf 102814874558603) (lf 129207314784459) (lf 102814874558603) (lf 102814874558603)) (node (lf 127005875298439) (lf 48384350765126) (lf 127005875298439) (lf 127005875298439))) (node (node (lf 84122371432583) (lf 133603213631667) (lf 129758144315562) (lf 84122371432583)) (node (lf 7748434236364146507923) (lf 499771) (lf 3342661) (lf 7748434236364146507923)) (node (lf 121506572181645) (lf 15906513101) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637749897) (lf 14564384969) (lf 15637749897) (lf 15637749897))) (node (node (lf 13624254603) (lf 12685090997) (lf 133605898215603) (lf 13624254603)) (node (lf 5838921751) (lf 1679561) (lf 1179664) (lf 5838921751)) (node (lf 2214830105) (lf 12470512451469814947858) (lf 2214830105) (lf 2214830105)) (node (lf 3288703019) (lf 1810525) (lf 3288703019) (lf 3288703019))) (node (node (lf 122891) (lf 828762948696850582) (lf 6980042808) (lf 122891)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 128655075131446) (lf 6789122479188201341064)) (node (lf 30239724216359) (lf 1089990970954113170) (lf 30239724216359) (lf 30239724216359)) (node (lf 26941189349391) (lf 120960776274080) (lf 26941189349391) (lf 26941189349391)))) (node (node (node (lf 4764917767) (lf 63225878454323) (lf 1621353597059530792) (lf 4764917767)) (node (lf 3422773267) (lf 32989308665882) (lf 3260709) (lf 3422773267)) (node (lf 120409073868939) (lf 128656552321162) (lf 120409073868939) (lf 120409073868939)) (node (lf 3825541159) (lf 119311441748119) (lf 3825541159) (lf 3825541159))) (node (node (lf 92919001391241) (lf 1089971177462849682) (lf 7315742765) (lf 92919001391241)) (node (lf 117108525670547) (lf 499741) (lf 3309923) (lf 117108525670547)) (node (lf 8117288054694580748428) (lf 5369315398) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 14564270233) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 11476885643) (lf 16443220149) (lf 133605831098546) (lf 11476885643)) (node (lf 100615582834823) (lf 1630279) (lf 119856968712216) (lf 100615582834823)) (node (lf 270353) (lf 118211795902611) (lf 270353) (lf 270353)) (node (lf 7315234829) (lf 14832853205) (lf 7315234829) (lf 7315234829))) (node (node (lf 3154239495) (lf 3825655833) (lf 7785381948) (lf 3154239495)) (node (lf 7969822190145161560200) (lf 14564335817) (lf 128655343566906) (lf 7969822190145161560200)) (node (lf 56628003266567) (lf 6241853525) (lf 56628003266567) (lf 56628003266567)) (node (lf 26391433494542) (lf 133606435250403) (lf 26391433494542) (lf 26391433494542)))) (node (node (node (lf 13355786375) (lf 11289920813158069854226) (lf 59380809351242) (lf 13355786375)) (node (lf 12013707411) (lf 103916399583387) (lf 3309863) (lf 12013707411)) (node (lf 981886983751221386) (lf 6241755211) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416524455) (lf 118761685827734) (lf 12416524455) (lf 12416524455))) (node (node (lf 900812294652502150) (lf 4094074931) (lf 15906717868) (lf 900812294652502150)) (node (lf 954862087519248530) (lf 103915929829532) (lf 3252619) (lf 954862087519248530)) (node (lf 2214813719) (lf 1712209) (lf 2214813719) (lf 2214813719)) (node (lf 102816082649227) (lf 50583642456090) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 112709673787531) (lf 30790016974870) (lf 958549) (lf 112709673787531)) (node (lf 118209782145159) (lf 127008023060679) (lf 102265050841116) (lf 118209782145159)) (node (lf 10805813393) (lf 133605361377491) (lf 10805813393) (lf 10805813393)) (node (lf 12685025453) (lf 121510733389981) (lf 12685025453) (lf 12685025453))) (node (node (lf 114908697059465) (lf 466997) (lf 3195139) (lf 114908697059465)) (node (lf 3959644179) (lf 15638012041) (lf 128658296356966) (lf 3959644179)) (node (lf 96218610196615) (lf 16443416787) (lf 96218610196615) (lf 96218610196615)) (node (lf 96768768655502) (lf 1892455) (lf 96768768655502) (lf 96768768655502))))) (node (node (node (node (lf 1204359) (lf 3288719377) (lf 127008828350631) (lf 1204359)) (node (lf 7674638256168252850316) (lf 101717040857256) (lf 3326211) (lf 7674638256168252850316)) (node (lf 85232590957988797898440714) (lf 6107521035) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 100617059360903) (lf 9003002018649834406036) (lf 100617059360903) (lf 100617059360903))) (node (node (lf 13355901063) (lf 102816485367955) (lf 129207851638955) (lf 13355901063)) (node (lf 12013756563) (lf 102816283967642) (lf 3309875) (lf 12013756563)) (node (lf 103914386186389) (lf 14832738507) (lf 103914386186389) (lf 103914386186389)) (node (lf 15637815465) (lf 5973401625) (lf 15637815465) (lf 15637815465))) (node (node (lf 5033385995) (lf 12685058227) (lf 63779392733234) (lf 5033385995)) (node (lf 47832447000599) (lf 4026925088) (lf 100065222246416) (lf 47832447000599)) (node (lf 2147663886) (lf 50033618231379) (lf 2147663886) (lf 2147663886)) (node (lf 1053937981860438154) (lf 120960977617050) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 139279) (lf 100617327796375) (lf 7785480280) (lf 139279)) (node (lf 3246879176145877778452) (lf 1646665) (lf 117659958689846) (lf 3246879176145877778452)) (node (lf 1482925) (lf 981902380739747986) (lf 1482925) (lf 1482925)) (node (lf 15906218125) (lf 1810641) (lf 15906218125) (lf 15906218125)))) (node (node (node (lf 1006706695) (lf 97318457409704) (lf 127008761233574) (lf 1006706695)) (node (lf 1812127763) (lf 33539064487963) (lf 3178789) (lf 1812127763)) (node (lf 120407060603019) (lf 120410282221707) (lf 120407060603019) (lf 120407060603019)) (node (lf 819750800968704134) (lf 48384350765078) (lf 819750800968704134) (lf 819750800968704134))) (node (node (lf 92918464454791) (lf 133602945163411) (lf 129207784521898) (lf 92918464454791)) (node (lf 86321931657363) (lf 4094124061) (lf 3244363) (lf 86321931657363)) (node (lf 121508719730837) (lf 15906611405) (lf 121508719730837) (lf 121508719730837)) (node (lf 1400875) (lf 14564384921) (lf 1400875) (lf 1400875))) (node (node (lf 10403045515) (lf 12416622741) (lf 134156727894226) (lf 10403045515)) (node (lf 84023517546404981246148614) (lf 1745097) (lf 100065759117336) (lf 84023517546404981246148614)) (node (lf 270365) (lf 12470512453668838203410) (lf 270365) (lf 270365)) (node (lf 4094009387) (lf 6241869909) (lf 4094009387) (lf 4094009387))) (node (node (lf 3154239499) (lf 101167352037526) (lf 7852630109) (lf 3154239499)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 1490998) (lf 7969714099905612644488)) (node (lf 56628540153895) (lf 1744981) (lf 56628540153895) (lf 56628540153895)) (node (lf 26941189316623) (lf 1859683) (lf 26941189316623) (lf 26941189316623)))) (node (node (node (lf 9597689991) (lf 63225878470707) (lf 128108541313192) (lf 9597689991)) (node (lf 5570256915) (lf 32989308600346) (lf 3309861) (lf 5570256915)) (node (lf 981870491076804746) (lf 128657491845258) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 3825606697) (lf 118211661586583) (lf 3825606697) (lf 3825606697))) (node (node (lf 110511187435657) (lf 1089973376486105234) (lf 1639370194860736556) (lf 110511187435657)) (node (lf 99516339658901) (lf 103916399665309) (lf 3342697) (lf 99516339658901)) (node (lf 8117414157133615939732) (lf 5369315342) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96218878664843) (lf 1794139) (lf 96218878664843) (lf 96218878664843))) (node (node (lf 13624369291) (lf 1499191) (lf 2007157) (lf 13624369291)) (node (lf 118207768879239) (lf 5839069255) (lf 128653061865496) (lf 118207768879239)) (node (lf 2214797329) (lf 133605361361107) (lf 2214797329) (lf 2214797329)) (node (lf 11879686315) (lf 14832853197) (lf 11879686315) (lf 11879686315))) (node (node (lf 385039) (lf 466999) (lf 7248511036) (lf 385039)) (node (lf 1269787) (lf 15638077641) (lf 1523770) (lf 1269787)) (node (lf 56628540137479) (lf 7852433429) (lf 56628540137479) (lf 56628540137479)) (node (lf 25841342136334) (lf 15705358563) (lf 25841342136334) (lf 25841342136334)))) (node (node (node (lf 10134610055) (lf 11289920815357093109778) (lf 59380809351210) (lf 10134610055)) (node (lf 14161191059) (lf 102816351084699) (lf 3244331) (lf 14161191059)) (node (lf 1286173) (lf 6241787981) (lf 1286173) (lf 1286173)) (node (lf 11342766217) (lf 118211594469526) (lf 11342766217) (lf 11342766217))) (node (node (lf 1138699) (lf 7852171315) (lf 15906472108) (lf 1138699)) (node (lf 1237015) (lf 4094107681) (lf 3187075) (lf 1237015)) (node (lf 2214780943) (lf 14027432081) (lf 2214780943) (lf 2214780943)) (node (lf 129205167055019) (lf 50583642390554) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 112710479126669) (lf 30790016876566) (lf 958517) (lf 112710479126669)) (node (lf 819738705199775878) (lf 118210990497927) (lf 119857237147676) (lf 819738705199775878)) (node (lf 10805780625) (lf 120410953375891) (lf 10805780625) (lf 10805780625)) (node (lf 11879686285) (lf 14832803997) (lf 11879686285) (lf 11879686285))) (node (node (lf 114908697043081) (lf 466985) (lf 3227907) (lf 114908697043081)) (node (lf 6107127827) (lf 8560262142083443769480) (lf 1884262) (lf 6107127827)) (node (lf 127005338443943) (lf 14295916693) (lf 127005338443943) (lf 127005338443943)) (node (lf 96218677297294) (lf 57181517660230) (lf 96218677297294) (lf 96218677297294))))) (node (node (node (node (lf 1204363) (lf 11215841098488869093392) (lf 127558852821190) (lf 1204363)) (node (lf 7674638256168252833928) (lf 101716906541208) (lf 3350935) (lf 7674638256168252833928)) (node (lf 102814874558611) (lf 58829979607051) (lf 102814874558611) (lf 102814874558611)) (node (lf 127005875364007) (lf 1761367) (lf 127005875364007) (lf 127005875364007))) (node (node (lf 13356032135) (lf 133603213615283) (lf 129758144512202) (lf 13356032135)) (node (lf 14161240211) (lf 1548349) (lf 3350935) (lf 14161240211)) (node (lf 103914386186381) (lf 15906480331) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416524425) (lf 14564384981) (lf 12416524425) (lf 12416524425))) (node (node (lf 10403029131) (lf 12148170901) (lf 63779392602162) (lf 10403029131)) (node (lf 5838659603) (lf 3758489632) (lf 102264245534736) (lf 5838659603)) (node (lf 1745010702) (lf 63228026216531) (lf 1745010702) (lf 1745010702)) (node (lf 1053944578930204810) (lf 120960977551514) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 3154255887) (lf 101167352135846) (lf 7785480248) (lf 3154255887)) (node (lf 3246879176145877778440) (lf 5973286983) (lf 119858981978166) (lf 3246879176145877778440)) (node (lf 12081004712) (lf 1089988771796639890) (lf 12081004712) (lf 12081004712)) (node (lf 1433647) (lf 1810593) (lf 1433647) (lf 1433647)))) (node (node (node (lf 1543626759) (lf 97318323159184) (lf 7047274569) (lf 1543626759)) (node (lf 3422740499) (lf 33539064422427) (lf 3195173) (lf 3422740499)) (node (lf 120409073885339) (lf 129207314768011) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035923583082487942) (lf 48384350666774) (lf 1035923583082487942) (lf 1035923583082487942))) (node (node (lf 110510650499207) (lf 133603213598867) (lf 1941613) (lf 110510650499207)) (node (lf 99516071190675) (lf 499765) (lf 3342675) (lf 99516071190675)) (node (lf 121508719730829) (lf 8707854109071898132620) (lf 121508719730829) (lf 121508719730829)) (node (lf 58827831894059) (lf 119311441666201) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 11476787339) (lf 16443187381) (lf 134156727894194) (lf 11476787339)) (node (lf 100615582834835) (lf 1745101) (lf 102264782405656) (lf 100615582834835)) (node (lf 2214797329) (lf 120410953392339) (lf 2214797329) (lf 2214797329)) (node (lf 4094042157) (lf 6241869901) (lf 4094042157) (lf 4094042157))) (node (node (lf 3154239495) (lf 100617260679318) (lf 7785513052) (lf 3154239495)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 119859250413626) (lf 7969822190145161576596)) (node (lf 30239724199943) (lf 5973385299) (lf 30239724199943) (lf 30239724199943)) (node (lf 26391433527334) (lf 63229100089443) (lf 26391433527334) (lf 26391433527334)))) (node (node (node (lf 10134560903) (lf 63225610002451) (lf 15638003880) (lf 10134560903)) (node (lf 5570453523) (lf 103916399648939) (lf 3326245) (lf 5570453523)) (node (lf 981886983818403986) (lf 1679437) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3288670217) (lf 118761685926086) (lf 3288670217) (lf 3288670217))) (node (node (lf 110512261243017) (lf 1482805) (lf 130307900154029) (lf 110512261243017)) (node (lf 117108525703317) (lf 103916399599773) (lf 3244397) (lf 117108525703317)) (node (lf 8117414157133615939724) (lf 5369282574) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 51133398278219) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 13624500363) (lf 31339772796951) (lf 958579) (lf 13624500363)) (node (lf 118209782161559) (lf 6912925767) (lf 1245208) (lf 118209782161559)) (node (lf 88521223381137) (lf 120410819158163) (lf 88521223381137) (lf 88521223381137)) (node (lf 12684992683) (lf 14832853149) (lf 12684992683) (lf 12684992683))) (node (node (lf 96216999387275) (lf 3825655849) (lf 3162371) (lf 96216999387275)) (node (lf 3959660571) (lf 14027399305) (lf 1753174) (lf 3959660571)) (node (lf 10847144912192706764806) (lf 14564368595) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 96768768688294) (lf 16242229475) (lf 96768768688294) (lf 96768768688294)))) (node (node (node (lf 11208351879) (lf 102816619602099) (lf 59380809154602) (lf 11208351879)) (node (lf 10403111059) (lf 103366643826858) (lf 3211569) (lf 10403111059)) (node (lf 3394471143134332141588) (lf 7315628109) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 15637749927) (lf 1777753) (lf 15637749927) (lf 15637749927))) (node (node (lf 1812062219) (lf 4094107701) (lf 1990771) (lf 1812062219)) (node (lf 1677910035) (lf 3825606689) (lf 3219847) (lf 1677910035)) (node (lf 1812127759) (lf 14027399313) (lf 1812127759) (lf 1812127759)) (node (lf 129204361715851) (lf 50033282596890) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 918828891648401546) (lf 30239925518358) (lf 134706483601589) (lf 918828891648401546)) (node (lf 963853893275631750) (lf 127008023044231) (lf 1277980) (lf 963853893275631750)) (node (lf 160532187676712) (lf 133605092909203) (lf 160532187676712) (lf 160532187676712)) (node (lf 15906250925) (lf 14832738461) (lf 15906250925) (lf 15906250925))) (node (node (lf 114910844559497) (lf 466969) (lf 3260675) (lf 114910844559497)) (node (lf 3959644171) (lf 1663051) (lf 1917034) (lf 3959644171)) (node (lf 100616656707719) (lf 14832836821) (lf 100616656707719) (lf 100616656707719)) (node (lf 1450033) (lf 56631426072614) (lf 1450033) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x502281c35b072d 0x3d415045058206 0x14261f984068a0f 0x105a285c3af05a1) (w 0x8b4134450d833e 0x6f40fe450f819e 0x144e11582688a23 0x137a28ac22b053d)) (q (w 0x2f413445178552 0x146e06a839a8a33 0x7c228ec1030285 0x624205451f835e) (w 0x148e11780088a43 0x1234250c4bd0941 0x96210dc15f0436 0xaac160452584ea))) (q (q (w 0x14a612784628a4f 0xe6a295c0190075 0x141a179c2eb05e6 0x61c2044507854e) (w 0x41c08580088a5b 0xb2424384aa8a5f 0xea428544ab892e 0x46400381168a17)) (q (w 0x4661088292822f 0x9ba0dac1b503f1 0x12042514531830e 0x125a240c493043a) (w 0xa7a243c15f090e 0xd741cc449380a6 0x14ce1f98428892f 0xb1229ac18703f9)))) (q (q (q (w 0xf6c09945378566 0xea41a983988a73 0x15421583f886a7 0x75c0f1842a8a77) (w 0x14fe10282c68a7b 0x126024804f0101 0x1506121824b0541 0x12342a1c4bd08ed)) (q (w 0x7d22a2c15f0002 0x11dc0004547835e 0x115c223447788f2 0x71e0ea81c6888f) (w 0x11e602980550859 0x152602780510859 0x7e22a5c1110789 0x7e22a6c1d703b6))) (q (q (w 0x854149454f8332 0x154e10581fa8aa3 0x13842aac2050995 0x15661ad83c88aaf) (w 0xe722adc3d505a1 0xb422aec023004e 0xc941e2455f86fe 0x158e0b2820e8ac3)) (q (w 0x15961d383ab05a1 0x156a2b3c37905a1 0x66c0c7456987a6 0x12a22b5c26f04d2) (w 0xb2616480010a86 0x9ba254c25308c5 0x8ac15245438456 0x12ae255815e8adb))))) (q (q (q (q (w 0xe622b7c2ed05c1 0x142c28d457186b6 0x15d61c1844c8ae7 0x57a2bbc355078a) (w 0x7e42ab44818902 0x74c255457983fe 0x9ec13e83750642 0x47c090847308ea)) (q (w 0x15841e4411f8586 0x74e11584528243 0x9a2190c40507ed 0x115c23443758442) (w 0xc0418282c888eb 0xacc07c811e8603 0x154189411f829a 0xb0a2b0c3c50786))) (q (q (w 0x1094152457b8566 0x6c178803a8afb 0xd241a282c88aff 0xecc1d882d0868b) (w 0xc0c07c83bc8763 0x924129829e8767 0x160e07b81408b03 0x21c04280150075)) (q (w 0x153e2a781fc8b0b 0x15b22c3c22b089d 0xa0c13645898382 0x32c1c7458b82fe) (w 0x163e17183968b1b 0x16461cb80250731 0x94136458f8b1e 0x165616b838a8b27)))) (q (q (q (w 0x9b22cbc0cb0281 0x28c13445998342 0x16760c084088b37 0x167e204802705c1) (w 0x143420645a1880e 0x94c150450d880e 0xc2c1ea83c284a7 0x10560cf84148b47)) (q (w 0x118a2d2c1030779 0x169e22684530492 0x96a2d4c1130791 0xe9c2c745ab8196) (w 0x109c02b83108b5b 0x1940a145af8852 0x14ae0ce852a8b63 0xd4a2d9c3830951))) (q (q (w 0x34c2c5435381a2 0x120e24180008b17 0x2242c4850001 0x11f4000447b88f6) (w 0x623f800088fb 0x57a23fc48d02bd 0x12440af448d891e 0x57e24a815e891f)) (q (w 0x11ea248c4bd0931 0x12fc246447b897e 0x11f625d847c891b 0x2247c4bb091d) (w 0x12c424140018972 0x121625384848907 0xce224ac0530a75 0x12661df8391027e)))))) (q (q (q (q (q (w 0xb0a253c303077d 0xc0c1dc44b18552 0x103c20884aa8973 0x14051856a8823) (w 0xa840eb81c48977 0x1c05381c5854a 0x129624184a4897b 0x114a25fc3790ae9)) (q (w 0x121a1bdc44f06f6 0xb5416444878562 0xf441d9453b85b2 0x12be24284ae8767) (w 0x10f22bac34308a1 0x16de21685b583b2 0x14622dcc01f0011 0x9e423445198422))) (q (q (w 0x16f616a83008b77 0xd0c1cc45bf85b2 0x12ee05484ba8b83 0x4e409b80990171) (w 0x1716010839c8b87 0xe6c1cb80a306d1 0x10d625b84348b8f 0x169a25bc2df0a35)) (q (w 0xfcc213451b87e6 0xc7418d83328b93 0x172e18783c68637 0xb6c1cb45cd821a) (w 0x172e08985ca8b9f 0xc3c1e380530859 0x103417784088ba3 0x175616f839a8ba7)))) (q (q (q (w 0xa9415182450465 0x176616e839a8baf 0xd9a2edc10b0545 0xc2c2d183c7014e) (w 0xb122eec2cf07aa 0x32418045df8556 0x47e1e8811e8bc3 0x171a25ec0a90979)) (q (w 0xf1a2f1c2cd05b6 0x8ac13345e58626 0xf6c1ec82d08bcf 0x10b419685b487b3) (w 0x12740d845b5884e 0x11b420d41b1891e 0x101c013818c8837 0x90c11a446d8812))) (q (q (w 0x70a24ec26f04da 0x109c216843700a6 0x17a606d85d4886f 0x168620382ed0b41) (w 0xf122f5c2ab0585 0x29411945ed8212 0x9ba2f7c29f0546 0x16522f8c0d90452)) (q (w 0xd8422945f3868e 0x17de06081408beb 0x70a2fcc22b0541 0x123424f45fb83b2) (w 0x115c2394207840e 0x127e1a1839c891b 0x86a2fec0cb0289 0xc942af42398472))))) (q (q (q (q (w 0xd7c06c83988bff 0x180e11782a48c03 0x8622b3c3250acd 0xd842f646058946) (w 0x18261bb83688c0f 0x182e20382f90a19 0xe2a306c3470719 0x148c150460f868e)) (q (w 0x184e10882668c23 0x185617c81a5082d 0x143202fc32900bd 0x59421e450d87e6) (w 0x28c004461788c6 0x6241fa46198046 0xa8a30dc1bd03f6 0xeb41cd461d8376))) (q (q (w 0x18860de82a48c3f 0xef2311c3f30859 0xabc16143bd8606 0x80c23f462584f6) (w 0x40424146278402 0xf74168462981fa 0x80c0af462b87be 0x914152462d8402)) (q (w 0xddc226462f8546 0x1e40fd46318702 0x18d60de82a28c67 0xc8231bc3f30c61) (w 0xdfc2ad4321887e 0x7ec0e381fc8ab7 0xf240de8312838f 0x108231cc2a50242)))) (q (q (q (w 0xc9c188463b8606 0xa8231ec42d0852 0x41c09a463f845e 0x26409c40b18162) (w 0xfcc2db4099826e 0xbe416845b78b92 0x16861f986370b42 0xa7a320c17d03ed)) (q (w 0xe6a321c2a3014a 0xf12322c3970c32 0xdfe09082d106fe 0x76c323c2450575) (w 0x192e304839a8c93 0x8c2326c0a10011 0x193e229844d0492 0xe741cc82ed05c5))) (q (q (w 0x114a329c35d0ca3 0x924229465586b6 0x1512124c35b089a 0x8c422941cd839a) (w 0x175a124c35b0492 0x61c136444d8376 0x10340cf818c8caf 0xcb421e418d880e)) (q (w 0x10b42fd8426865b 0x196617c840a8bf7 0x112232dc2db05a1 0x78c21e44498686) (w 0x7c010840c8cbb 0x198610884468cbf 0xe741cc82db06fd 0x198e16d839a86ff))))))) (q (q (q (q (q (q (w 0x1142332c37906cd 0xfbc22246678146 0x10a4193842c8cd3 0x19ae16b8336864f) (w 0xe32336c0750289 0xf541e3466f8196 0x3dc26f46718616 0x1974151467389ea)) (q (w 0xa4232ec3270852 0x1342dc46758556 0x190c2dcc1f903ee 0xdec29446778546) (w 0x174c1704679889e 0x19f61f9840c8cf7 0xa7a33fc3f30811 0x29c22846818496))) (q (q (w 0x6840cd81f68d07 0x1a1e1bc83648d0b 0x1a261e481210625 0x71a018c03101d9) (w 0xa8a345c1fd036e 0x1a02346c1b30a9a 0x90c13746818486 0x1a461af86508d1f)) (q (w 0x18f2349c18504dd 0x11542ba463d837a 0xb2c16683e08aeb 0x1a0e341863e87c3) (w 0x1a561cc859101b9 0xb420bdc17b0c65 0x7ea319c33d067e 0x109a34bc01d0046)))) (q (q (q (w 0x3b234cc42900ae 0x43c1e2469b806a 0x171c00282e28d3b 0xbe420b469f86d2) (w 0x1072351c1a90d43 0xbb4284441d835e 0x105c23646a585f2 0x1aa60d4826c8d4f)) (q (w 0x1aae170800506c9 0x1022356c67904d1 0xe942dd46a98d52 0x1ac613682308d5f) (w 0x163a1ffc3ef07fd 0x7da1cbc39705de 0x28411a46b3809e 0xe6a35ac26d04ce))) (q (q (w 0x1acc0fd46b785c6 0x6940cf81fa8d67 0x17de0a585f68d73 0x3ca194c329026d) (w 0xeac2ad46bb816a 0x17e025805e8ab7 0x1a4a058c2b50161 0x8bc341469381b6)) (q (w 0x1136003844c8d07 0x1af61bd8463089d 0x11ca2e2c01d0b89 0x9420546bf8566) (w 0x14241f9859e8d83 0x1b0e19183108b3f 0x16e2362c24504d1 0x174c20b46c780a6))))) (q (q (q (q (w 0x112c1fb46c98812 0x109c02b81c28d97 0xc9c21e41c38852 0x19ec20646cd8852) (w 0x1b3e04f81148cf7 0xa82368c09f01b9 0x35c13446d3813e 0x19e611586788dab)) (q (w 0x59a36bc3df0ac9 0x115c28046d9843e 0xa8c02a81148db7 0x6f433b46438c86) (w 0x1b7e1ad85908dbb 0x16a2370c10f078d 0xadc36c46e3861e 0x7f2372c2a50546))) (q (q (w 0x27c15246e780f2 0x179c01182688dd3 0xbb42af46eb8456 0x18322afc399073a) (w 0xb7c20546ed874a 0x7c00e826c8ddf 0x1b340ef84288de3 0x1bd606c82688de7)) (q (w 0x1b6237bc18704cd 0x1be6134826d0302 0x15d61dd857508e5 0x96a37dc1110b71) (w 0x1a140b34215842a 0x94c2c346818d02 0x14c02b855884a7 0x88611082668dfb)))) (q (q (q (w 0x1bfe00481910d65 0x134606580c109a1 0x134426680c309c9 0x4842af83c489a3) (w 0xbe428144e586b6 0x10041cb455f85de 0xb442ff84bf0a06 0xf1409085590abe)) (q (w 0x32c12e412186b6 0x7bc02081cc872f 0x1b2c152440183e6 0x16a408981c1085a) (w 0x9cc0a882c28ab3 0x17fe32686668b53 0x512333c2e90825 0x1ec01c46cb80c6))) (q (q (w 0x5c427d407b85ee 0xbde0f9851f09d6 0x21404181a30419 0x147e13a82c689f7) (w 0x2a4380c0a10731 0x7940ef80848e07 0x1c161e5813683cb 0x1602243c2af090d)) (q (w 0x179c35e86190382 0x161c11581d30a26 0x10fc35a45138cf2 0x89611282a08b03) (w 0x1ae43644619820e 0x8432646798812 0x1ae4359865704ce 0x103436481a50352)))))) (q (q (q (q (q (w 0x6d2296c52d030e 0x6a42c941b580ee 0x1024364840d0cf6 0x156618785588b27) (w 0x11da309c2710c25 0x123c21a467b81fe 0x114c1bd8364886b 0x1c1e03081fa891f)) (q (w 0x120a33dc0fb0cf5 0x1692034c06f00d2 0x77c21545a58606 0x24c11c41df83aa) (w 0x14d211cc2950522 0x6a42ce4291835a 0x1c261f784208b3b 0x916122824b04cd))) (q (q (w 0x17d2385c0690c59 0x129410e45f5845a 0x176e0dd85da894b 0xa8415281d70575) (w 0x11f424581048e1b 0x7b40fd84e0820b 0x7b60ff806102d2 0x412245c0930949)) (q (w 0x1b9a082c06b00e2 0x1940a244a5837a 0x6cc10481f88dcf 0x9d413f84cc8e1f) (w 0x1c46061866c899b 0x7c2389c17103e5 0x1312033c20500ce 0xacc26f471584ea)))) (q (q (q (w 0x1c6602681148e2f 0x1c6e26f80f909f1 0x9b235ac1810d69 0x7cc163816904e2) (w 0x1c7e07e82c88e3b 0x46a390c7170585 0x138a391c003000a 0x17409947258206)) (q (w 0x33624480cc8e4f 0x122614082230da9 0x1246313849102ed 0x4ca020c0410905) (w 0x103236ac2b903c2 0xc1c1df41838306 0x7540b343078202 0x1ca601180ec83ab))) (q (q (w 0x1cae27a81af09fd 0x144a396c2d709f9 0x742a1451387e6 0x1ad60b186b48e5f) (w 0x63a1bac0cf06e9 0x1b6c334418f804e 0x792334c50109fe 0xcae21d84390656)) (q (w 0x1ea21cc35b0b89 0xad430c407b802a 0x6d610481b48c33 0x94a369c0a10da5) (w 0x142ff4253843e 0x1b1612586c48bff 0x1bfa365c1530d95 0x19a427e46ff82c2))))) (q (q (q (q (w 0xde416785e48cd3 0x192a2f2c68906ce 0x59a2e2c5c50042 0x52c26f41d983b2) (w 0x192e0f186cc8297 0x1b22366c2290011 0x43024731830e 0x52e0a584d68c0b)) (q (w 0xb42399c35b0785 0x2f433645cf8b9e 0x1cde11486f48e6b 0x1bd239cc1b302cd) (w 0x36424b46f5845a 0xfd412986bc892f 0x1272129c22b0b12 0xa822c4c26f0152))) (q (q (w 0x3c020473b8d9a 0xddc35b404182be 0x7e20afc369059a 0x19422a4c5490de6) (w 0x6fc2a4415f82be 0x152625d8650837f 0x1cea192c3250621 0x2a42cd461d8c3a)) (q (w 0x94e12980088b37 0x114a10dc1cb0435 0x18ea328c0a5014e 0xe7c1cc46b787de) (w 0x1cf61bb83668e77 0x7ec0fe81a10e71 0x136e15984da8e7f 0x10de338830b086d)))) (q (q (q (w 0x58413586f90469 0x8d620b86a302c6 0xa92135c0050b89 0x7f427045c58376) (w 0x1be61d385288d47 0xf0a329c0d90ca5 0xdf4076430d861a 0xc3618685608e83)) (q (w 0x13822cec59d0d69 0x188427046b5837a 0x169c2b385b48e87 0x5c42924567897e) (w 0xb3c1aa85608a4b 0x13b429284fc8ac3 0xace159848c8a4b 0x2e2281c65b0a05))) (q (q (w 0x93405d4745813a 0x13e205dc0ed01e2 0x741cd47478776 0x53426147498042) (w 0x17043a344c382a6 0x53426e45c1817a 0x16962d284f889bb 0x7d208cc1190ae9)) (q (w 0xaac08c474782e2 0x46627c83cb0206 0x9de13b816d04b9 0x15ca2d2c5a509fd) (w 0x344076457385ba 0x36c2ec474b815a 0xe6c011818c8bb3 0x1d361f982db0ba6)))))))) (q (q (q (q (q (q (q (w 0x137c26b827f0af5 0x17040a0474f8296 0x1d3c1d683cb0e36 0x1d3e0a684de8b83) (w 0xde42d645c18b82 0x1d462aa81f08b5b 0x1ce23a3c0750e8d 0x1c0434a4739844e)) (q (w 0x18462ed86108e03 0x1ce615187390541 0x1d4e0c580db0a85 0x14c3aac1070011) (w 0x13fa3abc5150bf2 0x1d661a183cb0972 0xf7c1ee83e30b9e 0xb7c29045cf8b82))) (q (q (w 0xb7c0c4840c8a43 0x176c3aa8610881b 0x135c060866c8c23 0x173c27c475589da) (w 0x12fc3ac85a68b9f 0x12fe27c85cf07ea 0xa942e7c1bb0011 0x1a4c3ab81290eb3)) (q (w 0x46427a47578456 0x7fc15386768233 0x112c31e46778586 0x18442ed829f0b22) (w 0xdc07945db837a 0x1a043ab844b0e02 0x197430182a502ce 0x4a415a812d056e)))) (q (q (q (w 0x159416883e70bb6 0x6f42e083dd07be 0x1d3201bc119097e 0x4b61f985670dae) (w 0x6b41528129053d 0x5c403a821103ea 0x46427e84ed0a4a 0x12fc01b812d09c2)) (q (w 0x14bc12940378b82 0x1b5c31586010bb2 0x12fc2e080370a26 0x5c427640378232) (w 0x1d1c276411989fa 0x19dc163412989fa 0x17e40298514825b 0x163c2d6869e84a7))) (q (q (w 0x1b5c2f143e7806e 0x36400444bf8c56 0xb0a289c26f0d26 0x7f2292c65704e2) (w 0x8a41328009003a 0xf9e2b483e68acf 0x6422c7c1f909c1 0x190c2164191803e)) (q (w 0x7413545c1837a 0x176e02c813284d7 0xcda25fc3d7097d 0x3dc0a145e380ea) (w 0x19de08786e48c87 0x37e001800701bd 0x1a4e1b880950591 0x10c00881930399))))) (q (q (q (q (w 0x50c0f981f1011a 0x15220c9c23f028a 0x64c16241cd800a 0x22c0a04193858e) (w 0x51a045c0bf01ca 0x4bc04340bf80ea 0x7ce00386c6825f 0x1ba211fc1bd0a9d)) (q (w 0x61436645498452 0x7e22a7c26d04d2 0xd1c1dd469f8c92 0x1b9614082688d8f) (w 0x1c42199c33b0665 0x1c18846e982a2 0x13c438984e28e03 0xd1c1c842f785ee))) (q (q (w 0x5560aa853e8e8f 0xe3229fc2110b55 0xce23a6c3a50186 0x1c7a1c4c1470712) (w 0xf3c1e683bf060e 0x126425c82d905aa 0xe42183c3470606 0x12661df81470662)) (q (w 0x1c9a07cc0f90bed 0x59410643df87be 0x1d40a145f782c6 0x7e40c881f68e3f) (w 0x7e605482328323 0x129a240c23b0901 0x1c9e27384eb068e 0x15123abc2d7071d)))) (q (q (q (w 0x65c00681cf0482 0x39c163808b01ca 0x115c237400d828a 0x3960a684b08117) (w 0x1b640b3824b04d1 0x9c42bd40e782f2 0x137c14c814d04d2 0x19a20cbc0e7056e)) (q (w 0xb0c13882690422 0xfdc214874f054e 0x75c15b81970ada 0x39e0c380e703c6) (w 0x65e07381850c39 0xeec169849f09ed 0x13fc1e883ff0d8e 0x42c27c85c109be))) (q (q (w 0x5a405280090226 0x6140cb80f509fa 0x14540c383f70a02 0x6cc14f81b301ce) (w 0x1b6c35f424181ce 0x153c26f824f0d06 0x2408884f907a2 0x90436c81670926)) (q (w 0x14bc26f80e702f2 0x9b4073c185032e 0x1a140ed8166832f 0x39c120c24b03ee) (w 0x1872127c1970376 0x93c00181fd009a 0xb1a127c0e70376 0x11be0fb829983fe)))))) (q (q (q (q (q (w 0x1e4265815304e2 0x65c10f80e70e7e 0x124e12782290012 0x6f41fc865f0cd1) (w 0x87c108873f0926 0x65c12782290012 0x59a0cbc0e70a86 0x9ba10fc2810506)) (q (w 0xb0a073c0e7032e 0x50401f800d801a 0x5120cbc151028a 0x54405e873f00c2) (w 0x87c073826309ae 0x7f403b820e849f 0x83e0b181bb0d66 0x144c27b83a5032d))) (q (q (w 0x9c405e824f041e 0x135c073826104c6 0x90414f420f843e 0x98c130820f0366) (w 0x906133820f81ce 0x7fc127c14d0589 0x14bc26f82a70b72 0x15241528241030a)) (q (w 0x54c162424181ce 0x159c03b81ff0996 0x90413281fd03ee 0x159a120c0e7054e) (w 0xa8c13281fd009a 0x9060738241053e 0x13dc1d2827f032d 0x34c06d819789ae)))) (q (q (q (w 0x6ec05e82670c9a 0x98612080e7041e 0x240678737032d 0x6ec05e8261030a) (w 0x39e12080e7041e 0x65e06c80db0011 0x14da107c24f09bd 0xec41f54241829a)) (q (w 0x98608184f4849f 0x304282426389f2 0x124e0ab869a84cf 0x4c224fc0a50e31) (w 0xc9421344b1820e 0x151603a83388a27 0xb122a4c2d70e8d 0x2f40a0454f8e2e))) (q (q (w 0x170623c865c8acf 0x59a262c0650989 0x2230ec19b0a82 0x14641494669814a) (w 0x100c20a45198282 0x10561a1838a8807 0x9601380250a85 0x1872341c01f0e5d)) (q (w 0x9bc2fc856d03ae 0x10522fcc22b04d2 0x1c2ff441585ae 0xdd614083748bff) (w 0xf7a30ec0050ca5 0xb2c2b943df82b6 0x16b616685ac8ae7 0x19720e6c0d90399))))) (q (q (q (q (w 0xbe411a4653837a 0xbe61d686de846b 0xe5a2e2c1130b89 0x7fc383465d83da) (w 0xcce17f83328d37 0xefc1dc80f50e09 0xbbe17784028d67 0x16ba201c2730585)) (q (w 0x9d412d46bf887a 0x45c02381388e0b 0x1b5409a40478236 0x4e613f84ce822f) (w 0x642253c103094d 0x8bc22946d5836e 0x6642cc470786be 0x1c66026811a8b33))) (q (q (w 0x13b2397c27509c5 0xe04231473f84ea 0x1d1e13a85ea8703 0x2aa285c50b0e95) (w 0xaac26d475b81a2 0x11e023813489b7 0x19961e386650791 0x76621381d90859)) (q (w 0x109e1f586990a25 0x22216c0cb09d1 0xc3c1cc83c5013e 0x13a6399835b0b22) (w 0xe341c582d70859 0x6c60e581b08717 0x936078824d01d9 0x10b6151849f053d)))) (q (q (q (w 0xdaa192c0510649 0x2dc07683850146 0xe1639284e686d7 0x155426581530325) (w 0xc0c1c483be893f 0x14348451380ea 0x1a661f986508d23 0xe62354c6a90d91)) (q (w 0x18821d4c3510752 0x54c26547258a46 0x18dc35282d08e67 0xd5c1ec85ec8c6f) (w 0xf66015872886af 0x2e4352c251026d 0x64a394c00700b2 0x3b2031c20500c6))) (q (q (w 0x1cf41e2420586ee 0x1b6239ec3d707d6 0x1b66136826f0352 0x17e2102c37d0409) (w 0x74c24780a70146 0x191c31a41d38456 0x1a5c27046478c42 0x1d7603a85fc8d2f)) (q (w 0xcd23afc4db0585 0x158a3b0c3eb0676 0x62433c456382c6 0x62c354465f8cbe) (w 0x10240d486c88d53 0xbec0d584168813 0xb1c32e85fc8357 0x1c342a080ee85f7))))))) (q (q (q (q (q (q (w 0x1c3232ec0a7013a 0x2be32e80ab015e 0x10a232ec2750b55 0xfc422144298c96) (w 0x120c18084b308b2 0x1b721f8c3050606 0x11660de84290de6 0x3f40a08091077d)) (q (w 0xa36146825a8123 0x1442259c0c10282 0x972325c023003a 0x31c24c427984f2) (w 0x90c29840c78692 0x196032851c8487 0x6960d281990815 0xb0a1a4c1890949))) (q (q (w 0x1b9a146c141051a 0xab4246414f829e 0x12660e384e0855b 0x1402252c3690d29) (w 0x1954280467d8cfa 0x1a5606084d68cab 0x15a2229c4530a01 0x14022afc0370abe)) (q (w 0x1a4428046038c06 0xdec254863e8d23 0x1b761178651089e 0x83e27a8517041d) (w 0x6ac20b81a901e5 0x13260a984c88353 0x13e228bc0750669 0x170a183c4ff060e)))) (q (q (q (w 0x132a0eec1dd03b6 0x544260476380ca 0x115c22144c182a6 0xaac1494765868e) (w 0xc141df47678206 0x3f406343058202 0x3f62df8334818f 0x1402299c5330a01)) (q (w 0x88c280435b86b6 0x89e11385008447 0x140222fc45f0a01 0x1144280444f889e) (w 0xfce1f9850088a3 0xfe2291c5230a01 0x112c28043f9887e 0x8ce21f82328897))) (q (q (w 0x14021b4c43f06d1 0xd54280435186a2 0xd661ac850086ab 0xd9a1b1c43f06c5) (w 0xd842804367887e 0xd7e1af850086c3 0x1182115c22b0a01 0x8bc2804461887e)) (q (w 0x8b61168500845f 0xfda24ac43f0929 0x15dc28043f7887e 0x169e2d385008aef) (w 0x14022a1c5430a01 0x10fc2e3451b8a36 0x142628485008b7f 0x14021bdc37b0a01))))) (q (q (q (q (w 0x180428045c78b92 0x177621f85dc8b93 0x1402286c50d0a01 0x181c28046018c62) (w 0x92612485008c0f 0x140224ec43f0939 0x10fc22645b78b6e 0x16862d08500889b)) (q (w 0x1402318c63f0a01 0x167c280463f8d7a 0x1af636f85008b3f 0x140236dc43f0db5) (w 0x161c28046df8dd6 0x145628a85008b0f 0x14022f3c5e70a01 0x1bf4280464f8c9e))) (q (q (w 0x15d62ba85008dd7 0x14022b8c5710a01 0x139428041218242 0x17fe2ff850089cb) (w 0x1402247c48f0a01 0x1ab428046238c46 0x143e28785008d5b 0x1402244c4890a01)) (q (w 0x1bd428045f58bea 0x9ae21f826a8deb 0x57a2c4c43f0b11 0x10fc11a415f887e) (w 0x167621f859c846b 0x1402328c6510a01 0x1d4c2804037806e 0x184630885008dfb)))) (q (q (q (w 0x14022b0c5610a01 0x1ce4280425384a6 0x140e28185008e73 0x17922b6c56d0a01) (w 0x10fc2f745e5887e 0x19fe33f85008bdf 0x175a2fcc5f90a01 0x10fc30445d7887e)) (q (w 0x1a0e34185008c13 0x1992012c0250a01 0x13a42804665887e 0x1c1e383850089d3) (w 0x14021b5c43f06d5 0x18dc28046998d32 0x1cf621f873c8c6f 0x140217cc2f90a01))) (q (q (w 0xea428047258e4a 0x7e621f81f88753 0x14020e9c1d30a01 0x10fc25f44398872) (w 0x10fe21f84a4897f 0x1402252c55f0a01 0x18242ae45018dba 0x18c42e782a28abf)) (q (w 0x82c10481668c13 0x26408d81368dbb 0x1d4e1ef83b08237 0x4ac3b4c63307d5) (w 0x76c15c476b816e 0x1dbe12582848edb 0x18ac02e807d049d 0x1dac076407d806a)))))) (q (q (q (q (q (w 0x1142127c05d0762 0x1164236476b8422 0x1dce18586e08ee3 0x632154c2a90aa1) (w 0x196232dc0030cb6 0x28427242ed85da 0x92612486550ca2 0x1806300835b0b4d)) (q (w 0x59a32cc4550ed5 0x26c119476b8d72 0x91e1508135048e 0x1c721b1c37906c5) (w 0xd240044379817a 0x1dd613a82c28e3b 0x51a3bbc3d10d8d 0x14623bcc52703da))) (q (q (w 0xf5c34e451984e2 0x1df619d83ea8ef7 0x56402580550265 0x176e0ab85da80ab) (w 0xda1e0c3c10d0d 0x196c17b477f86d2 0x4c232dc4e107f2 0x31413c4131816a)) (q (w 0x254257834c818b 0xb5c3ab839106de 0x5140a0803f00e2 0x9e622a8450812b) (w 0xa9c15e853f0541 0x3f607e8336857b 0xcde163869b0289 0xb341a6c3650a35)))) (q (q (q (w 0xfcc305850d0c8a 0xdbe00280030cfa 0x105c16583110b6d 0x19f4284819f037e) (w 0xdbe1b783f3031a 0x14fe28682cd0a35 0x113a286c2cd0a19 0xd941cd82650c2e)) (q (w 0xc9c31b853f0a1a 0xdbc33e83f30a66 0xb2c2db4365800e 0xd9402b84170a1b) (w 0xd9633e8509033e 0xb2c0e983110bf5 0xfcc30584170c8a 0xdbc0c38509033e))) (q (q (w 0xd320cfc3650cfa 0xb4416d8311000e 0x67c1f983270c46 0x58420b859e83a7) (w 0xc170434d887a 0xc9c31183510622 0xfcc0e982cd033e 0x9943b8864e85c3)) (q (w 0x5841cc86c9082e 0x18dc299843d069a 0x74c1bd82cd064e 0x188c38082e107e6) (w 0x220e9c3f3064e 0x146c35582df06be 0x67c1f985af0596 0xb860e985c700ae))))) (q (q (q (q (w 0xfcc17082cf0b5d 0x108c16785b685c3 0x11b21b2c1d305c2 0xdbe1f981630446) (w 0xdbc0ec81810461 0x1ac20ecc3f30cfe 0xbbc20b840902c6 0x1a9a0ecc3f303b2)) (q (w 0x76431f86ad02c6 0xd7c00481bf0382 0x146c355839505be 0xb84211819f07e6) (w 0x14320cfc36503a6 0x6fe0e982e10846 0x67a0e9c16308c5 0x4040a1419f837e))) (q (q (w 0xad411241bf80d6 0x1dac15a873883b3 0x76c10642258d72 0x7fc16042318b0a) (w 0x543418087099a 0x43c085800904d6 0x58415c84fb020e 0x79c153823102c6)) (q (w 0x8c60ad805d0596 0x170c0b185f70b09 0xb2c0f3815b0462 0xb0a118c05d059e) (w 0x6840d380810982 0x1b7c0b382710506 0xad415b852f0d06 0x14541538123024e)))) (q (q (q (w 0x48e07384f48103 0x61c28880610285 0xb861eb83ea824f 0x7341ae80d906fd) (w 0xd3c2d683c481b3 0x1a34317816685df 0x1b5211fc1bd047e 0x168c2b2436582c2)) (q (w 0x198a1b7c35b09d2 0x67a1bdc2d10c6e 0xe5616f839d06b6 0x1026276874709e9) (w 0x18dc1bd83510731 0x1394334865486f7 0xdec193819f0dd6 0xe721bdc3f3072a))) (q (q (w 0x175416f860b0896 0x118e39f82c28847 0x11da236c0750325 0x13d2036c07300da) (w 0x7d40d6828b053e 0x23c11d862700da 0x97412c851f0422 0xa9c27681190e7e)) (q (w 0xb9c232406d88c6 0xb22039c40f07fa 0xee41df803f0636 0xe8c1d083010672) (w 0x1464161403f868e 0x886110858084b3 0xe5401182df0cf9 0x135c0a887548517))))))))) (q (q (q (q (q (q (q (q (w 0x3d40a881408593 0xb24270870f044a 0x3e426584df0816 0x1bf427682df029e) (w 0x7406a802309ae 0x12e2011c4f9017a 0xfb439f84690836 0x1bf427c83030c16)) (q (w 0x17541cf828b09fe 0xb7c011839d0686 0x1d2c0d380ee8047 0x3e605683ad02b2) (w 0x53e15b81b90bdd 0x220d3c1c10b81 0x190a112c1110226 0x13d4107829503d6))) (q (q (w 0x3d43a784db09be 0x7ae27081090222 0x27c134827101c9 0x137c08884f5014a) (w 0x10432140e58212 0x83c10981cb032a 0x50414982950ebe 0x1d3c26d84df09ea)) (q (w 0x13d407a82a88083 0x13b408484df0222 0x27c348420f81ca 0xaa62cb84f68427) (w 0x39427680f50426 0x396084874f041e 0x5043af82570525 0x14c427684db09ea)))) (q (q (q (w 0x29404f80f503d6 0x4243a780e50222 0x42639584e081cb 0xb1416181950471) (w 0x7ae07381c48223 0x19ca107c3d70e9d 0x2f4107814107ae 0xd8407283c509ca)) (q (w 0x1d3c0658582841f 0xf1427a83d709be 0x83c27b836101ca 0xaac22a8472841f) (w 0x84e1b0822d08a2 0x13d2107c20f09d9 0x3941e283cb0426 0x114a107c361041e))) (q (q (w 0x83c00285230afa 0x1c07283610792 0xd8407280070d12 0x84e25a8412841f) (w 0x8e626f874f0b05 0xf2c1eb82ad09bd 0x2a407284f5078a 0xdfc30e42ad841e)) (q (w 0xc6e3bd874e8603 0x1dec1e582b309bd 0x2a4156854b041e 0x1c11481ea855b) (w 0x106339804083d7 0x7be2a3870b03dd 0xa821b0c0c10429 0x4a21cac0e5055a))))) (q (q (q (q (w 0xdfc06c82a5035a 0x1c32094c1e701ca 0x13dc38884d7015a 0x2f405582510252) (w 0xc6c07283950cda 0x4a431c84e08253 0x17f2094c0e5000e 0x3b2128c4ed0e9e)) (q (w 0x39415d81570ea6 0xc6e019816102c6 0x135c24f809d0146 0x13841ca80750dd2) (w 0x4a41ae84f70c42 0xad4128437f81ca 0x13dc05183950d8a 0x138403a812906ba))) (q (q (w 0x59c0dc82a484a3 0x394310837f04a2 0x59415b870c86ff 0x10cc0e5841e87fb) (w 0x1b9c0ca82070662 0x153c0f3857b028a 0xad412884df0e9e 0xe541fe8167046e)) (q (w 0x13b4065839109fe 0x13dc1a1837f03d6 0x72e072812906ba 0x184265817d0aa5) (w 0x1d740a286e709c2 0x16a426b417d8196 0x72c0be87330636 0x13b406583910e5a)))) (q (q (q (w 0xe54153837f03d6 0x13dc04e80a30686 0xab4072812906ba 0x5f61f784fe8253) (w 0x30c27e83a50ead 0x1bdc13883368397 0x54427b80c3030e 0x72c27b41eb89ae)) (q (w 0x19b427081eb09ae 0xab426b80c302a2 0x92c2cd41cb89ee 0xf5c0558135022e) (w 0x22402080ad02b2 0xab4094820f01ca 0x1f412741eb819e 0x72e0f581ca846f))) (q (q (w 0x78411b805f078d 0x5641eb81350266 0x28c1e2405f815a 0x39411c83d700be) (w 0xd8202fc12909ea 0x28e26b84ed0e7e 0x72c27680cb00be 0x13dc107812909ea)) (q (w 0x1c0cb830080bf 0x72e02f835d01ca 0x28c3ad80ad0081 0x13d407280890396) (w 0xd74156820f0252 0x1b6c357404180be 0x28e0b880c480bf 0x100a062c33b01f9)))))) (q (q (q (q (q (w 0x18c40e5c151054e 0x54413341e1820e 0x10427c81e109ea 0xd7c1d6839883c3) (w 0xbea0f5c4f701a2 0x83e12a87330e7e 0x8e60f084d703d6 0x1d4c23480a704f1)) (q (w 0x149a127c0ad073e 0x14bc0a384f503da 0x98c3bc425181ea 0xdb4062426789ea) (w 0x17fc2d9852907d6 0xcc0f680f301da 0xadc15e81670582 0x94413386190c62))) (q (q (w 0x96c1cb8211049e 0x32c11c873f05f6 0x78426b80ad03d6 0x10427c8089000a) (w 0x1be4228408984aa 0x8b41af85c90dea 0x11441a1874c818b 0x13dc1d2846908aa)) (q (w 0x8b426b827f018a 0x13d2062c08909da 0x114405385f90bd6 0x22427680cf045a) (w 0x124c16841e1818a 0x29c1ac83df0ea6 0x784056873308a2 0x143c13880cf045a)))) (q (q (q (w 0x786062808909da 0x14f42a681090529 0x46c27a8311054e 0x1f403d80f50a5e) (w 0x3b405583eb0072 0xb3416783590706 0x1c00285290702 0xa0406780ad045a)) (q (w 0x143c10f81e10506 0x104062808909da 0x10403284f880f7 0x13d415585a880cb) (w 0x13d403284ca80fb 0x19603d815b0292 0x39c0d6806709c1 0x132c03281070ada))) (q (q (w 0x1822032c07b02b6 0x138400281070396 0x56c26584d70d96 0x56403284ed0d2a) (w 0x12cc2d4406780f6 0x13b4139806709ea 0x5240ac84d700ca 0x98c12c406580f6)) (q (w 0xaac27a804100cf 0x1bb426b407b89ea 0x10427c80bd019e 0xd8c099408980ca) (w 0x135c05682370156 0x18c265815b0e9a 0x13e41c383470112 0x41c11480e709c2))))) (q (q (q (q (w 0x18e032804100f6 0x56410f82b70269 0xa1a044c107015a 0x55426540ab8162) (w 0x22426b80ab02b6 0x1cdc0c084bf04e2 0x13dc0cb85f10ad6 0x8a407384e100c6)) (q (w 0x194003800500f6 0x11d439d84f680c7 0x1b0c1f5407b860e 0x1ec23a842b073e) (w 0x78c0eb826904e2 0x294053852f0572 0x1c00281330132 0x8dc05680650082))) (q (q (w 0x135c1ba8149019e 0x1ee031873302a2 0x1ec31583e30925 0x135c06780ad0e66) (w 0x19ba031c06302a2 0xd1c03184ed073e 0x1ee02084f900ca 0x18ca044c3e5025d)) (q (w 0x68404483eb06d6 0xadc0b3803301e6 0x8dc258408982b2 0x2960ac80ad0da6) (w 0x2240b380d101f1 0x76423080a5056e 0x2b40328041020e 0x98c15585508113)))) (q (q (q (w 0x13b4020808909ea 0x13da044c06500c6 0x22403dc3ad00f6 0x18c276820f0113) (w 0xe4178861e814b 0xe6068874b01f2 0x22403d80a509ee 0xa8203dc00502b2)) (q (w 0x91a044c7030396 0x29636b82c3054e 0x192055c05f09ed 0x135c03184ed00be) (w 0x224276405f80f6 0x54403e8107014a 0x13b402f84f70e7e 0x1ec26b806500c6))) (q (q (w 0x1f4083808880bf 0x13b403d84d707d2 0x135c055805f00c6 0x19403184ed00f6) (w 0x13e41e882b280bf 0x18e020805f09be 0x15d2032c27f0585 0x1c5c1e88463045a)) (q (w 0x137c38d80630e9e 0x17e02084f900be 0x97203dc0d10731 0x1f627684e10232) (w 0xb1c11d81cf040d 0x5b40a886e70b52 0x13f412e825b02e2 0x13b406084ed04e6))))))) (q (q (q (q (q (q (w 0x206040856c8113 0x63a052c0bd0289 0x9bc1cd856b02fe 0x8ac27081510e6a) (w 0x9a2044c08901ce 0x54416182710e6a 0x13840048253054e 0x39c11585c90bd2)) (q (w 0x2b611284e48157 0x1822058c0db04dd 0x14427085c50d3e 0x1af4004866d0dd6) (w 0x1041e483c50ab6 0xd6c3bd84df029a 0x31407a8140818b 0xd6c3bd84df029a))) (q (q (w 0xdbc1fa40c5817a 0xe74300855b05be 0xd6c06280ad0ae2 0x844060825a815b) (w 0x11542c3844f09da 0x9fc1cf83f508d2 0x3ce0a884d6818b 0x117422d82b10821)) (q (w 0x13f423584690586 0x159418b839f06f6 0xeb407984d704fe 0x94c06084ec81f3) (w 0xf416182a7001a 0x2b406280230012 0x135c13f839f00be 0x3607c83ad01e6)))) (q (q (q (w 0x173c09640898112 0x1d5427040c580be 0x2ac2768273018a 0x2b426b80890046) (w 0x1acc3904089801a 0x155c153805b02ba 0x1cfc28f82c3018a 0x16e02f800909da)) (q (w 0x122413784050c7d 0xb44181805b0456 0x13e41bd82db09fe 0xe641a883430736) (w 0x16e0568089001a 0xfac0ac811f09bd 0x16c17182e505e6 0xe6c05684f9006e))) (q (q (w 0x7ea02dc089001a 0x1b428f84e103fe 0x1d24012802709da 0xe6c056805b0046) (w 0x18cc3994025801a 0x16e01b814907d6 0x341cc8351004a 0x196412d400d815a)) (q (w 0xe7c1c9802588d2 0x14bc3ac4089817a 0x164419b874f00be 0x16a055c00d017a) (w 0x141c161405b815a 0x2ac1a8805b0282 0x96c108825d02d2 0x3405e873f0112))))) (q (q (q (q (w 0x122c1df405b89da 0x942348343047a 0x199c233402584b6 0x122c242823d096a) (w 0xc0c01280bf0126 0x67c00484ff007a 0x96c27c828900be 0x5bc03e802307f6)) (q (w 0x2f4056825d02d6 0x1384276873f001a 0x5440a2402380b6 0x35c27084d700ea) (w 0x3405e802301ce 0x8e3bf8686801b 0x53a012c16503b9 0x62c24e405b82ca))) (q (q (w 0xb1414781f080fb 0xd6c1e240898286 0x11a4220825a8157 0x1d8c27c40ad84ea) (w 0xc42062c73309ea 0x1b640ef84170596 0x7dc1fb840b0b32 0xc31e81bd0d06)) (q (w 0x31400e8021030a 0x19d409140c580f2 0x3e61438685035a 0x3e2084c1b708dd) (w 0x61408481670b16 0x1d8207cc21104e2 0x77c17f830b0762 0xf5c0b381b703ee)))) (q (q (q (w 0x52426084c30b16 0x1bc4137822301f2 0x1e400e8061030a 0x614002849d018a) (w 0x3d409340f9803a 0x130c22c82a307ee 0x1a140b3867703b6 0x1e406285630d06)) (q (w 0x61407c81bd03ee 0x6840b340c58de2 0x1a2c34781fb04da 0x144413681850006) (w 0x4e207cc185018a 0x7ec0ff82c70bbe 0x31428880f901a6 0x184c33a4109830a))) (q (q (w 0x4240a884cf0a4e 0x7ec0ff81fd035a 0x31428880f901a6 0x95c0a040c5830a) (w 0xfcc32740f98526 0x47e10885748213 0x3c2091c3cb0d8d 0xeb4070412781c2)) (q (w 0x38605a86bb01d6 0x195a096c2d70671 0x11ec066412f8486 0x6fc28e850500e2) (w 0x4d638f84e0819b 0xa2a09cc4570b75 0x1d041cc414f84d6 0x35401841558176)))))) (q (q (q (q (q (w 0x8c424c4031875e 0xeb42b2836f0982 0x157421c86bd0006 0xd6c3a7869d0156) (w 0x5663a786bd0dae 0xf5c2b485730295 0x2e4118853882b7 0x21c03c85f709c2)) (q (w 0x1741d380050106 0xeb40a584c10aca 0x5960a4815b07d6 0x5ae02e86a507bd) (w 0xe742c4813909d9 0x5ac087857f002e 0x14ac2c2802502ce 0x130402e8165005a))) (q (q (w 0xe9c1d585650296 0xfac1cf83ad09ae 0x4e60ad81590292 0x18aa0acc7490105) (w 0x56e0a483eb0ae6 0xfac315802f02b1 0x5660a4815b0982 0xbc17e843f0949)) (q (w 0xf7431585d905ba 0x140a484c107d6 0x4ac018402f8272 0x56401783eb0c56) (w 0xac0aa402f8292 0xbc0a584c301aa 0xeb4017c0050292 0x8c405c83de8063)))) (q (q (q (w 0x21c03c84e10bee 0x1b5c1d380050106 0xbc2b284c100ba 0x2e6018814b0292) (w 0x144418a832b065d 0x8340b3816b0e46 0x14ac00a8585004a 0x1b5c02e80b9005a)) (q (w 0x13041d383ab0aca 0x4e401780310296 0x1302012c0030292 0xb600b801b0c3e) (w 0xb431983a70735 0x5e012801b002e 0x75200dc5e309c1 0xb60fd81fd0342))) (q (q (w 0x1d2416980270036 0x934078833b0c3e 0x5c0a483ad01aa 0x2400bc0f3004a) (w 0x138403a865a804b 0x101c06b86ff0af2 0xbac179876d0572 0x2d41a0813705ea)) (q (w 0x15c02580510c66 0xf1c1a780550646 0x5c1d683eb061a 0x52408680ab07f2) (w 0xbe01283d70b9a 0x4cc394837d0619 0x173401784c100b2 0x5241eb8025021a))))) (q (q (q (q (w 0xeb403d40258e9e 0x17b2017c35d0296 0x941ae802f07ae 0x2140d1803a804b) (w 0x14d400d402f8106 0x35c1cd82d305c6 0xcc3b7401b802e 0x382018c0ef01da)) (q (w 0x7cc15c807f0496 0x2dc2ed8007036a 0x1382019c63307ba 0xc405e8033017e) (w 0x3d402680530036 0xf7405b80470bb6 0xcec01280170292 0x15943198007067e))) (q (q (w 0x6e3a780f3067a 0x2cc04f845f022d 0xe64326800908a2 0xdc319856506a2) (w 0xcf401280170292 0x22018c01b0e9e 0x6c018801700c6 0x9fc23a401b8e66)) (q (w 0x13d41e585a48063 0x524018839f07d6 0x4cc0b587448067 0x1741af802f0e32) (w 0xe9c1d585650b4e 0xfd4019803707d6 0x6c26b8025002e 0xce260814b0292)))) (q (q (q (w 0x1c6401dc7290265 0x12a42ff40478012 0xbc02386910132 0xe9c1d5856500ba) (w 0x9400b803707d6 0x13040a581490036 0xf2c217808a808f 0xc41cf83eb084e)) (q (w 0x135c019804707ee 0xc600d80250292 0x16d435f832503c9 0x22019c3eb084e) (w 0x12e041804780b2 0xbdc27080770011 0x184023808703fe 0x35c39980330096))) (q (q (w 0x16fc178850b02be 0xf9c2d682cb07c2 0x5c0a483ad07d6 0xfdc018801b004a) (w 0xdc1d683ea8067 0x940a480310066 0x12fc3a740318036 0x940a483eb006e)) (q (w 0xeb4019c0310036 0xee026803a808f 0xc5419781e30875 0x46c13f8475033e) (w 0x1b5c02e802f0076 0x15941cf83a70756 0x52c26084d70066 0x9400d8031008e)))))))) (q (q (q (q (q (q (q (w 0x18aa00dc0170292 0xfac07680af006a 0x18cc05380a9013a 0x52406883530732) (w 0x5c00483ad0036 0x130c01c8008804b 0x5c0a483ad004a 0xdf4319401781e6)) (q (w 0x8a012c3eb0266 0x8e01283d707ba 0x176c1f580b70c65 0xdc02785d6804b) (w 0xf9431580350106 0x1dec1cc80d7004a 0x52408580590046 0xeb400b80070036))) (q (q (w 0x5e21785ae800f 0x3ca00dc1530e29 0x1e3a78733000e 0x8e23e84ad0611) (w 0x9602180450841 0x1382017c6290c59 0x1a3427040318366 0xd632f84e08067)) (q (w 0xe3201cc23f09c1 0x1e4004403b815a 0x9c414c404380ee 0x12e2ce8730808f) (w 0xfaa026c0410011 0xe441cf813b0246 0x13e1a381490c1e 0x195a02ac5970e4d)))) (q (q (q (w 0x8241b2402d805a 0x1de06584ec80bb 0xe5a03fc72b03e9 0x4bc0164083857e) (w 0x2f4030802d830e 0x1492042c1410286 0x4d41558505017a 0x21427040878206)) (q (w 0x21c27a408b8e3e 0x2662a884ec810f 0x21c27a81030556 0x109429a408789f2) (w 0x11c41938016813b 0x1d9414a83ed035a 0x13e436d83070556 0x1c27b84f504c6))) (q (q (w 0x13a043c087002f 0x9d410a404f8676 0x98c04584088153 0x2be1f9852c815b) (w 0xaac03082910529 0x144c25384e10712 0x1c27b84ff0606 0x91409840b38206)) (q (w 0x1b74029805901be 0x7ec0e38535005a 0x67c059402d830e 0x13e4056808709ea) (w 0x1cfc133839680a7 0x1c27b84ed0196 0x12a029c0ad00a6 0x18403a84e1013a))))) (q (q (q (q (w 0x21e07a808a80b3 0x32433d827b0c4d 0x19b438f80890586 0x11e4090409d80ea) (w 0x1954132864d0cfe 0x2b61f9837b0516 0xf2c1eb84db0919 0x2cc04383c68167)) (q (w 0x17a4004408780a6 0xc2c1878565092e 0x882059c053010e 0x109400481f7008e) (w 0x11e0258187018a 0xcd40ab833b0e79 0x155c26f84d70082 0x22407a80f70186))) (q (q (w 0x11c270871f0cda 0xbfc05984f700b2 0x13d40298087061e 0xe6c07b8566808f) (w 0xf5c2ad82db09be 0x26202cc0530ad2 0x21e26f84db01ee 0xb7c1cc835d0011)) (q (w 0x2f434a861f075a 0x13b42e68275042a 0x13d402c8053010e 0x85c0824059808e) (w 0x5040a2825b023a 0x138c39780cb0ebe 0x32c0544087876a 0x16427b808709da)))) (q (q (q (w 0x146a023c053008e 0xfcc1e985b50782 0xd340b081c280b3 0xc2c0c585d30d92) (w 0x17d405685fb0012 0x1744043c0af07e6 0x14c05685f500b2 0x42202cc04707e6)) (q (w 0xfcc2bb83550d32 0x13b413a828c8133 0x92427b807709ea 0x14c023805907e6) (w 0xe341d0853a808f 0x3ec1e283430722 0x16605f80f501fe 0x1f2054c733008d))) (q (q (w 0x3cc023407d81a6 0xd5c03e8008815b 0xec41f5833f0c66 0x2a405683d70b9a) (w 0x17740a684df0292 0x1f60298047000e 0x13b400d8215098d 0x2be2668214815b)) (q (w 0xac1ec86c101d9 0x2dc1ab81a90012 0xec41f5833f0c66 0x13d405783d70b9a) (w 0x1f427680cb015a 0x137c0a984f70292 0x11c00385dd029a 0x197c21b407d80a6)))))) (q (q (q (q (q (w 0x2a431983eb0b42 0x52404380990012 0xf5c30385cd000e 0x14c023814d09be) (w 0x71a023c07d07e6 0x5da03ec53500ae 0x1bc03484010936 0x7ba034c089058a)) (q (w 0x9f413d80690922 0x10c0164069835e 0x1a40088546805b 0x50c07d84ff0bd6) (w 0x138427a866d00ea 0xfe412a83fb0096 0x156c2814011808e 0x22a021c3d307aa))) (q (q (w 0x14c2034c3d70ce6 0x1f42258061014a 0x14b407a83c7078a 0x442037c187010a) (w 0x224100872b0556 0x1bc27084f500ea 0x4412a804700d2 0x1d403f401180a6)) (q (w 0x5a42ce86c880d3 0xfe402584e100d2 0xb4399404b808e 0xb63a780070292) (w 0xa54218813b00b1 0x13fc395841d0556 0x138427a800709ee 0x1d3c1eb8607005a)))) (q (q (q (w 0x11c00880530096 0x1641f6859280b3 0xb4270806902d2 0x1d3c1eb8607000e) (w 0x11c02980110096 0x13d2016c4090023 0x32c276873f042a 0x44276800709ee)) (q (w 0x74c20b404b805a 0xb4c1a1840b08a2 0xe7c176858d0cde 0x5a4399863305c2) (w 0x158412d8211072e 0x1d3c1eb873f0196 0x1c27b84ed0096 0x44029802d0292))) (q (q (w 0x65421a4011808e 0x123418f82c304f6 0x115c155847103a2 0xdc4255402d8bbe) (w 0x13f41f7844300e6 0x11c418f81d1005a 0xb0c246819504f6 0x13d415584570bbe)) (q (w 0x88c372402d8022 0x12e257834a808f 0x6c2029c07909c1 0x177c2f5829504fa) (w 0x1c7c03584f50556 0x98c0a186250832 0x4040ba848a80b3 0x1cbc2cb83970b56))))) (q (q (q (q (w 0x4427884ef09c6 0xf340254069805a 0xc0c1de8091077e 0x5040a1800f00d6) (w 0x16427784f304c6 0x19a007c387005a 0xe12025c4f50556 0x33427340598e8e)) (q (w 0x50414980f9011e 0x17ac26680e300b2 0x12c1c3800f0556 0x19e3128068801f) (w 0x164034c59709d9 0x12c00784f700ce 0xc640228022801f 0x135a011c66b0672))) (q (q (w 0x3d427280d700ca 0x8e0648022808b 0x12e1da809509f9 0x88c23f81c902cd) (w 0x9b4134867b02f2 0x138402580bd0192 0x9c42ef8195013a 0x13dc15582c304f6)) (q (w 0x3c0168011008a 0x86a007c4f50556 0xa540ca827b011e 0x177c16181410526) (w 0x13d400782ab04aa 0x9dc240400f805a 0xb0c12d82b10126 0x3e0078408805b)))) (q (q (q (w 0x31c2a480c9007d 0x3a01fc5f305ae 0xe8c1a24017802e 0x4f4038806b0eae) (w 0x1c27b83bf025a 0xe441d185e0808b 0xf3402283b70b2a 0x13dc16b80c7079e)) (q (w 0x4427e4045800e 0xaac08f87668023 0x4413084f5008a 0x5e27c800f002e) (w 0xd0c17083330785 0xf5c1c78391073e 0xf0c1cf8414808b 0x4b419d82ff05c2))) (q (q (w 0xb5c022813d0cd6 0xf5c00384f70292 0x3c0a684df0022 0x62c377400f802e) (w 0x5e1d686948023 0x1ea022c2ff0e11 0x28c26b404b86ba 0x1960c484e080b3)) (q (w 0x1382033c1f709c1 0x82c270406f8376 0x1e60f384bc80e3 0x138203ec1e70975) (w 0x1134270407f8c36 0x21e0f3818c810b 0x1382044c64109c1 0x1a14270408f8b72))))))) (q (q (q (q (q (q (w 0x24e31e84e08123 0x138204ac51109c1 0x1a0427040998d72 0x28e37d84e0813b) (w 0x1382052c61109c1 0x79c0e240a98e72 0x2be20684e0815b 0x732059c52109c1)) (q (w 0x18d427040b583ce 0x2e632984e0816f 0x138205fc0e709c1 0x5ec27040c58322) (w 0x34639284e0819b 0x138206ac45909c1 0x192c27040d78c8e 0x38e1a484e081c3))) (q (q (w 0x1382073c5cf09c1 0x1c7427040ed8cf2 0x3de19b84e081df 0x138206cc1e701b1) (w 0x1c27b405d80ba 0x16602c84fc81f3 0x3da07dc1690d45 0x59a060c2730182)) (q (w 0x3ec12f40f78336 0x3fe0be84fc81f7 0x135a080c4870425 0x1f4332410384fe) (w 0xa2400741058792 0x2140fc86888213 0x436007862f054a 0x4a427e80450cc9)))) (q (q (q (w 0x89c0074045801e 0x45e15a800e8223 0x3a08dc1b9001d 0x1ad4007411d8382) (w 0x486291800e823f 0x3a089c113001d 0xa74007410f821e 0x42e085800e8247)) (q (w 0x3a083c107001d 0xa8c0074129853e 0x4b6150800e8257 0x872097c2a5001d) (w 0x42410c41318212 0x4d6115800e8267 0x3a018c031001d 0x8bc007406f80de))) (q (q (w 0x4e6114800e826f 0x3a0a5c297001d 0xa6c0074153856e 0x55e2a1800e82ab) (w 0x3a0acc5cb001d 0x1fc007407980f2 0x56e301800e80ff 0x3a042c085001d)) (q (w 0x25400740938126 0xce019800e812b 0x3a0b2c541001d 0x179c007416b8dc6) (w 0x5be2ac800e82db 0x3a04ec09d001d 0x29400740a38146 0x5d6297800e814b))))) (q (q (q (q (w 0x3a054c0a9001d 0x1b8400740ad815a 0x5e62f7800e82ef 0x3a05bc0b7001d) (w 0x2e4007417b8e86 0x5f633b800e8173 0x3a05fc0bf001d 0x175c007417f8bf2)) (q (w 0x61e216800e830b 0x3a0c4c707001d 0x42430240d181a2 0x35606a800e831b) (w 0x3a06bc0d7001d 0x38c00740e181c2 0x63e280800e81c7 0x3a0c8c62f001d))) (q (q (w 0x91c00740e781ce 0x3be077800e832b 0x3a0cbc77b001d 0xaf4007419b8ee6) (w 0x6a6366800e8343 0x3a040c081001d 0x16c00740398072 0x69e0d3800e80b7)) (q (w 0xb2006c00d001d 0x1cfc2cb80cb0212 0x332007c4ed09fa 0x1cb41c8402d80e2) (w 0x42608784de819b 0x9e013855f0c89 0x6be23182a70255 0x6c6276800d0551)))) (q (q (q (w 0x6ce27e86b709f1 0x9a0dac4790125 0x1840af86a30006 0x5040a184f7017a) (w 0xd1c27c400380aa 0x1de03b8144804f 0x24e0da80850125 0x6de36780e102e9)) (q (w 0x39a049c3f70125 0x2e408641b98082 0x4b205cc3f70372 0xd0c23182a70cc2) (w 0x140c2811f0d12 0xf12002c0850172 0x342042c3d306aa 0x16442d383f502d6))) (q (q (w 0x2141ad80ab0ab6 0x35422581968173 0x7c03381db01ae 0x5ec05b816f01a2) (w 0x59a00fc11f0072 0xcc2c786a30332 0x58406240338322 0xf1c1eb82bb0c92)) (q (w 0x4bc0c8803300a2 0x146254844e8073 0x2e4007c00f09ed 0x6cc27f4005800a) (w 0x1404981ad0173 0x1dc27b4005835e 0x1460a5805080ef 0x1400780050019)))))) (q (q (q (q (q (w 0x2ec1028590800b 0xeb4265802b02ba 0x5042d880bd0d2a 0x3e276859709ee) (w 0x3d408780e501ce 0x6b408f80b9000a 0xfdc37980a28057 0x13b415387748173)) (q (w 0x3d400780088177 0x1408780e50226 0xe640538002801f 0x50405e805509ee) (w 0x1a541d680f50126 0x154276814109ee 0x24c015800501ea 0x6740334003801e))) (q (q (w 0x158c15d400f8346 0x17403881668057 0x5400c809480bb 0x31603484f68033) (w 0x1407a80030361 0x2e421480b68007 0x1d3a002c11f07ee 0x1400f80b7821e)) (q (w 0x13b2002c0930006 0x5ec06582110e0a 0x7e00184ed01f2 0x59c07580710981) (w 0x45c0928153013a 0x17439940938292 0x23c04981290222 0x5d408380e10032)))) (q (q (q (w 0x47c002801f0e9e 0x1c02240058006 0xc08681ad09fe 0xc1c07c401f800a) (w 0x7e00f80050006 0x332022c2110cb9 0x7c05b80270196 0x7e00184ed01f2)) (q (w 0x1bc02883290625 0xfac1cf838a804f 0x4ac01c83130646 0x65c0bb8343004e) (w 0x3e40a4808507ae 0x7c002874f07ea 0xb40b340278006 0x123a016c03101ce))) (q (q (w 0x1c013818f008a 0xfd400184ed01f2 0x3ea013c01f000a 0x18424782110246) (w 0x43c08380cb028e 0x7c01380f50e9e 0x3e4276800507ea 0xe05f8003000e)) (q (w 0x160a180610d45 0xc00fc03501cd 0x2ec096402787f2 0x17c01687328063) (w 0x4b4018874f022e 0x47c0134031825e 0x3ac260402780be 0xb7c0d286968073))))) (q (q (q (q (w 0x1b9c38a40458846 0x1dc262813f0b56 0x16aa028c4f7018a 0x13dc02884ed0036) (w 0x4dc054802d008a 0x52c01381210222 0xc4108800300de 0x1d3a013c1af0037)) (q (w 0x4ac0c8816702a6 0xe2016c0270036 0x8cc038809b0142 0x58c0448091001e) (w 0xc0138149005a 0x49a016c01b0062 0x69426080210ade 0x224048800f00e2))) (q (q (w 0x1c3a7815302ce 0x4ac01980270292 0x6c016815b0222 0x1362007c0030062) (w 0x6e27584e70766 0xfe400180e5003d 0x50200fc11f001e 0x29c1cc84ed002e)) (q (w 0xc05780e7013e 0x47c1fc800f01ea 0x5c02a84f6802f 0x47c00780f5003e) (w 0xe5c0b480ec802f 0x32c0a3806104ea 0xc00b80f909da 0x47c1fc800f01ea)))) (q (q (q (w 0x2cc04c86a0802f 0xa200fc6bd0872 0x50405e814300c2 0x39400f80e6804f) (w 0x6ac013401f8006 0x9e03280b305be 0xeb426b80c10035 0x29c1cc839d080a)) (q (w 0x39c0528651013e 0x55407a801f004e 0x5c001811f001e 0x6e00780f5018a) (w 0x7e31d83ed091d 0x96c16082af0261 0x31c00082750946 0x1fc0ff806b09f2))) (q (q (w 0x41c052848f0016 0x51c030800702aa 0x3d409180f90196 0x1d3c00780b709da) (w 0x22000c0170036 0x3c00bc11301ca 0x9e0ed802a8037 0x38c013856302f1)) (q (w 0xc08780a30036 0xe7200dc001001e 0x9e0a080bd0892 0xa604f80a70739) (w 0x16fc1ce83ad0da1 0x125421e82cf06d2 0xa4047811503b6 0x6d407a80050642)))))))))) (q (q (q (w 0x6c007800102ea 0xae00780f5018a 0xc84034802709ed 0x4a40c38211012a) (w 0x407a81750056 0x3c00d81b507da 0x1840a78076804f 0x6c01380650d46)) (q (w 0x2200dc0010006 0xc0728113006a 0x9e00d83f9001e 0x7fc0ba824109bd) (w 0x13dc03080af0b1e 0x3d400180550286 0x9c1fc8001001e 0x24c0bc401b8036))) (q (q (w 0x3bc0db80190ac6 0x41c0858175011e 0x2200cc003021e 0x5c26e40278226) (w 0x3541f68765002f 0xc00c84c301c6 0x6c07c8001001e 0x137c3bb80168033)) (w 0xd407c80f502ea 0x3c001801907f2 0x178036 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12215214126),(1,1884206),(2,765703199205359642),(3,1761313),(6,1761394),(7,12215074862),(8,1044962121572868231),(11,12214755374),(15,539806541227473660982405586986),(17,2150190460839210843339838615339022),(18,58830448975883),(19,120406926311558),(20,118210788810899),(23,3357541635536950878214),(27,121510666362994),(29,517962341498150934),(31,63228831555671),(32,1794195),(33,1040453024656056434),(35,824258247879999602),(36,6494024117452704669832),(37,986407080079597715),(38,14697971846),(39,4243161012353479786529),(41,79724190687278),(44,1035911483017846831),(45,1058445979601313907),(47,147),(49,1204339),(50,127004801294382),(51,96768433111086),(54,126456051392544),(57,63778587426889),(60,128657021624367),(61,972895731106128019),(62,1035943925054070831),(64,100616723734642),(65,391843407439642657),(66,120410818691186),(67,8523413684433464639535),(69,127005874192410),(71,792727003308638254),(85,990912328974418034),(86,1053940179675463727),(88,968374537145335943),(90,1035946124077326383),(95,1499182),(98,117659958247450),(99,6107619347),(108,8080642278820318175279),(111,117657945956491),(114,14698111123),(121,1245217),(123,101716906573991),(124,704545),(126,3357699280767576850446),(127,128658296430691),(128,472934040799256616),(129,1245241),(130,569518614656015118688978886703),(131,10537361555),(132,14698111004),(135,14698127515),(137,14698111115),(139,12685058205),(140,126456051392551),(141,15772000427),(142,15771984011),(149,12617859226),(151,11946770586),(153,1378131176279400466),(154,12282388594),(156,12282388627),(171,100616455241842),(172,129207382007947),(175,69521278376613707965841523),(178,12416622746),(181,129207314825355),(182,101167352037490),(186,10537361542),(187,120960977551517),(190,986388935117963421),(191,100615649935474),(193,1040455772025462919),(194,819748601005752435),(196,124259243548786),(198,1992482575180009390086),(201,26391433445390),(202,66497856874319423049252979),(203,14698561693),(205,1058466873409642653),(207,129208120197234),(208,693602175464955937),(210,127006882013353),(211,15772434571),(212,100617327558790),(252,950359589014364275),(282,576949881779781130929118003315),(325,1058472920454586482),(356,12215058479),(368,986407079609893021),(375,1035948325248606362),(380,986406526162886770),(386,6107578379),(406,15906611372),(429,120410953375858),(431,118211661160562),(435,963886882650996851),(444,6751724529600480600078),(445,1058472920454709362),(459,47832514355238),(468,968391028141899890),(472,14564294809),(504,284757040001714394091854381062),(505,129208120270962),(508,15705333875),(511,517972787932479526),(547,7718191154),(566,3221610528),(570,7718240312),(577,222652312666118),(582,7718273084),(592,3186995),(603,1040450275608043655),(608,10201727009),(612,126453501706273),(616,117659959230487),(644,1058473471284658290),(649,481935193746563098),(651,5369315375),(667,3221487645),(669,3210111812980367835146),(674,4966629423),(682,9664077871),(689,12148154512),(690,14564384972),(699,1017933926604423282),(734,27506272508045244336586758),(748,972895730502393991),(754,70730241085215083955568755),(756,1040450275608289415),(773,127008761389254),(774,517963990832963606),(778,15638143153),(786,434208),(787,213308745850927),(788,222657211752454),(790,222104838873135),(793,14228791441),(795,1058472920589369458),(808,124255217016946),(818,8080637785666051260531),(821,56630687957006),(822,3154378774),(824,129207314784410),(836,1053962723422060682),(841,28110587807869520008265734),(849,93469629595694),(852,1040455771018674311),(877,958579),(905,463901001410535438),(911,3154378778),(912,10469441568),(918,15435751495),(927,1491001),(935,1277985),(936,79167991660558),(938,100065759060000),(942,47832447180832),(948,990910679505698961),(954,4026982432),(958,120960775880785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2563650,get4 s2563650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2563650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x194420280290189 0x5c0008067011e 0x5e00780f50006 0x137c00b81ff0a6d) (w 0x1200bc00f02ea 0x3c07a801700ca 0x3c2002c0030002 0x69420582850c2a)) (q (w 0x8400a84c10ac6 0x1943518053003a 0x1d3c0838175011e 0xc00780050292) (w 0x1b4000c0bf0002 0x46439f83968007 0x400180f909da 0x11a41748100800b))) (q (q (w 0x3e13a877508ce 0x1234238831f0d25 0x5604b818d0476 0x540b9801307fd) (w 0x11140a28143004a 0x115c007401380e6 0x5638f8000801f 0x5e187811d0855)) (q (w 0x42368203001d 0x3e276800507f6 0x36c2f482350021 0x4609c81a90316) (w 0x5c09581e30659 0x5e0ac8113023a 0x19b200cc0e501b1 0x2c200dc07506f2)))) (q (q (q (w 0x6400ec0090316 0x6600b80010022 0xa0c212817d0e41 0x1aa426b866504e2) (w 0x2f406180f504da 0x1d40c581450116 0x6427b8041009a 0x660078001002e)) (q (w 0x5940c0811b02cd 0x86134826f025e 0x82008c0110039 0x2f407a84450422) (w 0xfb436d866d0116 0x40318011034e 0x18940174011801e 0x19b404580c909f2))) (q (q (w 0x4427b801b8036 0x4600780010032 0xbbc2b285d905a1 0x1340a180f50ce2) (w 0x3c008801700ea 0x2c31440178002 0x189405e862d02be 0x13e40a281430326)) (q (w 0x3c05a801700ea 0x8a005c0110002 0x13dc27e803f0e5a 0x1d4336871f011a) (w 0x4420c80010016 0xeb408184748017 0x120a008c399073e 0x6c0648689007a))))) (q (q (q (q (w 0x111c1a1801109ee 0x18b431384a10266 0x2f407a808d0c4a 0x9540c981450e3e) (w 0x4c22140118002 0x4407f84fd0db6 0x3c12a807509fe 0x21a005c00b0002)) (q (w 0x4bc21281670306 0x16c08b82d303f2 0xd0c0bb81950722 0x137c087819707ae) (w 0x3e427680cb0292 0x3e005814d0002 0xee419a83cb0ef9 0xe4417382d907e2))) (q (q (w 0x1d427c8347018e 0xec1cf80010292 0x3c008c0f90196 0x3e1fd800b09da) (w 0x5dc2f280570309 0x43c0cb83d700f2 0x3c003800109be 0x13b4008800b029a)) (q (w 0xee2007c3fb0016 0x14ec2de80fd063a 0x3c002401185b2 0xb8419d8516800b) (w 0x5241c6839f001f 0x5dc17f81970686 0x4ba009c0f907ae 0xfe421283670272)))) (q (q (q (w 0xcec1f5860b06ee 0x5242a2833505a6 0x4c09e82ff000e 0x137c0cb83d702ee) (w 0x14005814d0212 0x1d3c00540178002 0xfc41b983b88033 0xe4417382d90022)) (q (w 0x3f2008c3470c1a 0xfc41e682d5009e 0x4ec06483bf0776 0xd1c06383050022) (w 0x5c07c83fb09f2 0x4600080750016 0xd9c17f8377001d 0x43c0cb810500fa))) (q (q (w 0x2c00381490032 0x160008011000a 0x3e427c803f09f9 0x160058011000a) (w 0x2e2aa873f058d 0xfcc1bd818901b9 0x3d40bf400f8516 0x43368143017a)) (q (w 0x460008075000a 0x1da200bc66d0001 0xf5c0cd85770c6e 0x5243a784c1021e) (w 0x5c002819f07e6 0x3e002800f09a2 0x13b200cc7550001 0x3c00c80f900b2)))))) (q (q (q (q (w 0x3e07980110002 0x3200cc2c90001 0x37c056400d800a 0x1409a800102fe) (w 0x135428984d28037 0x3e40a8814d0212 0x6c07a8001002a 0x360078019001a)) (q (w 0x3e00280430155 0x66a00ac75d0001 0x5427b401987b6 0x13dc00a84ec8037) (w 0x12c0b58008802b 0x1417c83ad06b6 0xa00ec015001a 0x76002801d033e))) (q (q (w 0x14006835f00f5 0x76008801c8043 0x3406780d30011 0x9a402380f68013) (w 0x47408d800902ae 0x3400281350102 0x1d433584c88047 0xbac19d86330a12)) (q (w 0xec416882e105ea 0x40878019010a 0x1d3c00680f90292 0x13f200cc005003a) (w 0x660028019033e 0x3e403a80830e25 0x13b4000801902e2 0x6600e874f0046)))) (q (q (q (w 0x5b407480490011 0x7c40b481ff02ae 0x34002800103ea 0x9c0074009835a) (w 0x341d684b70042 0x2f400b400f802a 0x5741f586330752 0x3c00683ad006e)) (q (w 0x6c000800b000a 0x1d3a001c00309da 0x2e00080030026 0xb0410881e9003d) (w 0x1cfc27f825b072e 0x64000800700be 0x3e427680cb0016 0x68427c80050006))) (q (q (w 0x32c005814701ea 0x1d400184ed01f2 0x1e00880038002 0x400180090ea1) (w 0x5243a78081035a 0x140008075000e 0x6 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h39 h55 h56 h59 h61 h62 h79 h95 h96 h112 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2563650 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1184 32),Z2623,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z400,Z1423,Z3324,Z400⟩,⟨(R u15 Z633 15),(R u39 Z1854 39),(R (R Z4162 u56 56) u120 120),(R u15 Z633 15)⟩,⟨Z952,(R u98 Z2157 98),Z952,Z952⟩⟩,⟨⟨(R u65 Z127 65),Z1264,(R (R (R Z2726 u55 55) u61 61) u181 181),(R u65 Z127 65)⟩,⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),Z3553,(R u65 Z446 65)⟩,⟨(R Z695 u142 142),(R u34 Z1924 34),(R Z695 u142 142),(R Z695 u142 142)⟩,⟨(R u82 Z1007 82),(R u60 Z2226 60),(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1305 18),Z2922,(R u1 Z206 1)⟩,⟨(R u15 Z518 15),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z3895,(R u15 Z518 15)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R Z2060 u103 103) u120 120),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1069,Z2307,Z1069,Z1069⟩⟩,⟨⟨Z300,Z1370,(R (R (R Z3013 u114 114) u124 124) u126 126),Z300⟩,⟨(R Z564 u79 79),(R (R Z1794 u97 97) u103 103),(R (R Z4030 u56 56) u120 120),(R Z564 u79 79)⟩,⟨(R u82 Z906 82),Z2109,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R Z2380 u126 126),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1211,(R (R Z2642 u119 119) u123 123),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z406,Z1447,Z3424,Z406⟩,⟨Z651,(R Z1877 u33 33),Z651,Z651⟩,⟨Z962,Z2185,Z962,Z962⟩⟩,⟨⟨Z139,Z1273,(R (R Z2748 u119 119) u125 125),Z139⟩,⟨(R u65 Z452 65),(R u32 Z1503 32),Z3632,(R u65 Z452 65)⟩,⟨Z707,(R u98 Z1938 98),Z707,Z707⟩,⟨(R u82 Z1011 82),Z2253,(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1323 82),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u65 Z226 65)⟩,⟨(R u15 Z530 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3912,(R u15 Z530 15)⟩,⟨Z777,Z2077,Z777,Z777⟩,⟨Z1076,(R (R Z2328 u111 111) u125 125),Z1076,Z1076⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1390 u95 95) u123 123),(R (R (R u60 (R Z3094 u59 59) 60) u64 64) u188 188),(R u15 Z314 15)⟩,⟨Z599,(R u34 Z1813 34),Z4044,Z599⟩,⟨Z917,(R Z2115 u97 97),Z917,Z917⟩,⟨Z1130,(R u128 (R u112 Z2480 112) 128),Z1130,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R u60 Z2656 60),(R u1 Z102 1)⟩,⟨(R u1 Z421 1),(R (R (R Z1469 u31 31) u61 61) u157 157),Z3491,(R u1 Z421 1)⟩,⟨Z663,(R (R Z1900 u97 97) u103 103),Z663,Z663⟩,⟨(R Z967 u81 81),(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z967 u81 81),(R Z967 u81 81)⟩⟩,⟨⟨Z176,(R Z1282 u81 81),(R u62 Z2761 62),Z176⟩,⟨Z491,(R u62 (R u32 Z1515 32) 62),Z3756,Z491⟩,⟨Z718,(R u39 Z1971 39),Z718,Z718⟩,⟨(R Z1046 u17 17),(R u112 Z2262 112),(R Z1046 u17 17),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),(R (R Z2961 u123 123) u125 125),(R u65 Z233 65)⟩,⟨Z542,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3929,Z542⟩,⟨(R u32 (R u15 Z783 15) 32),Z2093,(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u18 Z1089 18),(R u62 Z2339 62),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1394,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u39 (R u15 Z318 15) 39)⟩,⟨Z616,(R u98 Z1829 98),Z4059,Z616⟩,⟨Z935,(R u34 Z2122 34),Z935,Z935⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1256 u17 17),Z2700,(R u65 Z117 65)⟩,⟨(R u65 Z437 65),Z1479,Z3498,(R u65 Z437 65)⟩,⟨(R Z668 u79 79),(R u34 Z1906 34),(R Z668 u79 79),(R Z668 u79 79)⟩,⟨(R u82 Z997 82),(R (R Z2219 u111 111) u123 123),(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1290 18),(R (R (R Z2800 u114 114) u120 120) u126 126),(R Z190 u66 66)⟩,⟨(R Z509 u66 66),(R (R Z1548 u96 96) u126 126),Z3823,(R Z509 u66 66)⟩,⟨Z723,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z723,Z723⟩,⟨Z1058,(R (R (R Z2297 u47 47) u61 61) u173 173),Z1058,Z1058⟩⟩,⟨⟨Z275,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u62 Z2971 62),Z275⟩,⟨Z554,(R u39 Z1764 39),Z3944,Z554⟩,⟨(R u112 Z816 112),Z2100,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R u82 Z1109 82),Z2362,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z332,(R u60 Z1404 60),Z3318,Z332⟩,⟨(R u15 Z622 15),(R u98 Z1839 98),(R (R Z4129 u56 56) u120 120),(R u15 Z622 15)⟩,⟨Z948,(R u98 Z2148 98),Z948,Z948⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1187 32),Z2630,(R u65 Z24 65)⟩,⟨Z401,Z1428,Z3325,Z401⟩,⟨(R u15 Z634 15),(R u39 Z1866 39),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z953,(R u98 Z2160 98),Z953,Z953⟩⟩,⟨⟨(R u65 Z128 65),Z1265,Z2736,(R u65 Z128 65)⟩,⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),Z3559,(R u65 Z447 65)⟩,⟨Z700,(R u98 Z1932 98),Z700,Z700⟩,⟨(R u82 Z1008 82),(R u60 Z2231 60),(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u1 Z211 1)⟩,⟨(R u15 Z519 15),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z3896,(R u15 Z519 15)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z2064,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1070 u81 81),(R (R Z2323 u111 111) u125 125),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨(R u15 Z308 15),Z1375,(R (R (R Z3017 u114 114) u124 124) u126 126),(R u15 Z308 15)⟩,⟨Z565,(R (R Z1795 u97 97) u103 103),Z4034,Z565⟩,⟨(R u82 Z907 82),(R Z2111 u97 97),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R u128 (R u112 Z2473 112) 128),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨Z88,Z1214,(R (R Z2645 u119 119) u123 123),Z88⟩,⟨(R u1 Z411 1),Z1452,Z3445,(R u1 Z411 1)⟩,⟨Z652,Z1886,Z652,Z652⟩,⟨Z963,(R (R (R Z2191 u47 47) u59 59) u171 171),Z963,Z963⟩⟩,⟨⟨Z172,Z1274,(R (R Z2750 u119 119) u125 125),Z172⟩,⟨Z455,(R u62 (R u32 Z1504 32) 62),Z3641,Z455⟩,⟨Z715,(R u98 Z1943 98),Z715,Z715⟩,⟨(R u82 Z1012 82),(R u112 Z2254 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),Z2958,(R u65 Z227 65)⟩,⟨(R u15 Z531 15),(R u98 Z1735 98),(R (R Z3914 u56 56) u120 120),(R u15 Z531 15)⟩,⟨(R u15 Z778 15),(R Z2088 u33 33),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u18 Z1077 18),Z2329,(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z1391 u123 123),(R (R (R u60 (R Z3096 u59 59) 60) u64 64) u188 188),(R u39 (R u15 Z315 15) 39)⟩,⟨Z612,(R u98 Z1826 98),Z4045,Z612⟩,⟨Z922,(R Z2116 u97 97),Z922,Z922⟩,⟨Z1132,(R u112 (R Z2483 u111 111) 112),Z1132,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1242,(R (R Z2670 u50 50) u56 56),(R u1 Z103 1)⟩,⟨(R u1 Z423 1),(R (R (R Z1470 u31 31) u61 61) u157 157),Z3493,(R u1 Z423 1)⟩,⟨Z664,(R (R Z1901 u97 97) u103 103),Z664,Z664⟩,⟨(R u18 Z972 18),Z2200,(R u18 Z972 18),(R u18 Z972 18)⟩⟩,⟨⟨Z184,(R Z1285 u81 81),(R u62 Z2762 62),Z184⟩,⟨Z492,(R u62 (R u32 Z1516 32) 62),Z3773,Z492⟩,⟨Z719,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z719,Z719⟩,⟨Z1051,(R u112 Z2267 112),Z1051,Z1051⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),(R (R Z2964 u123 123) u125 125),(R u65 Z237 65)⟩,⟨Z546,Z1746,Z3930,Z546⟩,⟨(R u32 (R u15 Z785 15) 32),Z2094,(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u18 Z1095 18),(R u112 Z2356 112),(R u18 Z1095 18),(R u18 Z1095 18)⟩⟩,⟨⟨(R u39 Z319 39),(R u32 Z1400 32),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u39 Z319 39)⟩,⟨Z617,(R u98 Z1836 98),Z4060,Z617⟩,⟨Z936,(R u34 Z2128 34),Z936,Z936⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2525,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1259 u17 17),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u65 Z118 65)⟩,⟨(R u65 Z440 65),Z1481,Z3505,(R u65 Z440 65)⟩,⟨(R Z670 u79 79),(R u34 Z1910 34),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨(R u82 Z998 82),(R (R Z2221 u111 111) u123 123),(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1293 18),(R (R (R Z2801 u114 114) u120 120) u126 126),(R Z191 u66 66)⟩,⟨(R Z510 u66 66),(R (R Z1552 u96 96) u126 126),Z3854,(R Z510 u66 66)⟩,⟨(R u15 Z725 15),Z2011,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1063,(R (R (R Z2299 u47 47) u61 61) u173 173),Z1063,Z1063⟩⟩,⟨⟨Z277,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u62 (R u60 Z2977 60) 62),Z277⟩,⟨Z558,Z1780,Z3945,Z558⟩,⟨(R u112 Z818 112),Z2102,(R u112 Z818 112),(R u112 Z818 112)⟩,⟨(R u82 Z1113 82),Z2364,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z386,(R u60 (R u32 Z1407 32) 60),Z3319,Z386⟩,⟨(R u15 Z630 15),(R u98 Z1841 98),Z4153,(R u15 Z630 15)⟩,⟨Z949,(R u98 Z2151 98),Z949,Z949⟩,⟨(R (R Z1180 u95 95) u119 119),Z2594,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1190 32),Z2636,(R u65 Z25 65)⟩,⟨Z403,(R (R Z1442 u96 96) u124 124),Z3327,Z403⟩,⟨Z643,(R u39 Z1867 39),Z643,Z643⟩,⟨Z960,Z2166,Z960,Z960⟩⟩,⟨⟨(R u65 Z129 65),Z1267,Z2745,(R u65 Z129 65)⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z3560,(R u65 Z449 65)⟩,⟨Z703,(R u98 Z1936 98),Z703,Z703⟩,⟨(R u82 Z1009 82),(R u60 Z2233 60),(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u1 Z212 1)⟩,⟨Z522,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z3901,Z522⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2065,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1072 u81 81),(R (R Z2325 u111 111) u125 125),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1381,(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188),(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z588 u140 140),Z1799,Z4039,(R Z588 u140 140)⟩,⟨(R u82 Z910 82),(R Z2112 u97 97),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R u128 (R u112 Z2475 112) 128),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1230 u96 96) u120 120),(R (R Z2646 u119 119) u123 123),(R u1 Z89 1)⟩,⟨(R u1 Z417 1),Z1453,Z3488,(R u1 Z417 1)⟩,⟨Z653,Z1887,Z653,Z653⟩,⟨(R Z964 u81 81),(R (R (R Z2193 u47 47) u59 59) u171 171),(R Z964 u81 81),(R Z964 u81 81)⟩⟩,⟨⟨Z173,Z1277,(R (R Z2752 u119 119) u125 125),Z173⟩,⟨Z486,(R u62 Z1510 62),Z3665,Z486⟩,⟨Z716,(R u98 Z1948 98),Z716,Z716⟩,⟨Z1023,(R u112 Z2256 112),Z1023,Z1023⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),(R (R Z2959 u123 123) u125 125),(R u65 Z231 65)⟩,⟨Z536,(R u98 Z1736 98),Z3923,Z536⟩,⟨(R u32 (R u15 Z780 15) 32),(R Z2089 u33 33),(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u18 Z1081 18),(R u62 Z2335 62),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1392 u95 95) u123 123),(R u62 Z3194 62),(R u39 Z316 39)⟩,⟨Z613,(R u98 Z1827 98),(R (R Z4046 u56 56) u120 120),Z613⟩,⟨Z926,Z2117,Z926,Z926⟩,⟨Z1135,Z2488,Z1135,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1248,(R (R Z2696 u114 114) u120 120),(R u65 Z115 65)⟩,⟨(R u1 Z424 1),(R (R (R Z1471 u31 31) u61 61) u157 157),Z3495,(R u1 Z424 1)⟩,⟨(R Z666 u79 79),(R (R Z1904 u97 97) u103 103),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u18 Z981 18),Z2211,(R u18 Z981 18),(R u18 Z981 18)⟩⟩,⟨⟨Z185,(R Z1286 u81 81),(R (R Z2776 u50 50) u56 56),Z185⟩,⟨Z497,Z1532,Z3800,Z497⟩,⟨Z720,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z720,Z720⟩,⟨Z1052,Z2276,Z1052,Z1052⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2965,(R u65 Z238 65)⟩,⟨Z547,(R u39 Z1751 39),Z3935,Z547⟩,⟨(R u32 Z794 32),Z2096,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u82 Z1103 82),(R u112 Z2357 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u60 (R u32 Z1401 32) 60),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u39 (R u15 Z320 15) 39)⟩,⟨Z618,(R u98 Z1837 98),(R (R Z4061 u56 56) u120 120),Z618⟩,⟨Z937,(R u34 Z2137 34),Z937,Z937⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1260 u17 17),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u65 Z125 65)⟩,⟨(R u65 Z441 65),Z1490,Z3521,(R u65 Z441 65)⟩,⟨Z671,(R u34 Z1916 34),Z671,Z671⟩,⟨(R u82 Z999 82),(R (R Z2222 u111 111) u123 123),(R u82 Z999 82),(R u82 Z999 82)⟩⟩,⟨⟨Z194,(R u18 Z1297 18),(R (R (R Z2805 u114 114) u120 120) u126 126),Z194⟩,⟨Z512,(R u32 Z1618 32),Z3866,Z512⟩,⟨(R u15 Z729 15),(R u112 Z2052 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1064,(R (R (R Z2300 u47 47) u61 61) u173 173),Z1064,Z1064⟩⟩,⟨⟨Z288,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u62 (R u60 Z2978 60) 62),Z288⟩,⟨(R Z559 u79 79),Z1781,Z3951,(R Z559 u79 79)⟩,⟨(R u112 Z821 112),Z2103,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u82 Z1114 82),(R u112 Z2368 112),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨Z392,(R u60 (R u32 Z1412 32) 60),Z3321,Z392⟩,⟨(R u15 Z631 15),Z1850,(R (R Z4154 u56 56) u120 120),(R u15 Z631 15)⟩,⟨Z950,(R u98 Z2152 98),Z950,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1205 u56 56),(R (R Z2641 u119 119) u123 123),(R u65 Z28 65)⟩,⟨Z405,(R (R Z1446 u96 96) u124 124),Z3328,Z405⟩,⟨Z650,Z1872,Z650,Z650⟩,⟨Z961,Z2170,Z961,Z961⟩⟩,⟨⟨(R u65 Z130 65),Z1268,(R (R Z2747 u119 119) u125 125),(R u65 Z130 65)⟩,⟨(R u65 Z450 65),Z1500,Z3613,(R u65 Z450 65)⟩,⟨Z705,(R u98 Z1937 98),Z705,Z705⟩,⟨(R u82 Z1010 82),(R u112 Z2250 112),(R u82 Z1010 82),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z225 65)⟩,⟨(R u15 Z525 15),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z3902,(R u15 Z525 15)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2076,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1074 u81 81),(R (R Z2326 u111 111) u125 125),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1389 u95 95) u123 123),(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188),(R u39 Z310 39)⟩,⟨(R Z590 u140 140),(R u34 Z1801 34),Z4040,(R Z590 u140 140)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2114 u97 97),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1129,(R u128 (R u112 Z2477 112) 128),Z1129,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1234 u96 96) u120 120),(R u60 Z2655 60),(R u1 Z99 1)⟩,⟨(R u1 Z420 1),Z1455,Z3489,(R u1 Z420 1)⟩,⟨Z654,Z1898,Z654,Z654⟩,⟨(R Z966 u81 81),(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z966 u81 81),(R Z966 u81 81)⟩⟩,⟨⟨Z174,Z1280,Z2753,Z174⟩,⟨Z488,(R u62 (R u32 Z1513 32) 62),Z3706,Z488⟩,⟨Z717,Z1955,Z717,Z717⟩,⟨Z1038,Z2258,Z1038,Z1038⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R (R Z2960 u123 123) u125 125),(R u65 Z232 65)⟩,⟨Z541,(R u98 Z1739 98),Z3924,Z541⟩,⟨(R u15 Z782 15),Z2091,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u18 Z1087 18),(R u62 Z2337 62),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1393 u95 95) u123 123),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u15 Z317 15)⟩,⟨Z614,(R u98 Z1828 98),Z4055,Z614⟩,⟨Z934,(R u34 Z2119 34),Z934,Z934⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2499,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1251,(R (R (R Z2699 u114 114) u120 120) u124 124),(R u65 Z116 65)⟩,⟨(R u1 Z426 1),Z1478,Z3496,(R u1 Z426 1)⟩,⟨(R Z667 u79 79),Z1905,(R Z667 u79 79),(R Z667 u79 79)⟩,⟨(R u18 Z982 18),(R (R Z2217 u111 111) u123 123),(R u18 Z982 18),(R u18 Z982 18)⟩⟩,⟨⟨Z187,Z1288,Z2789,Z187⟩,⟨Z498,Z1534,Z3813,Z498⟩,⟨Z721,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z721,Z721⟩,⟨Z1053,Z2281,Z1053,Z1053⟩⟩,⟨⟨(R u65 Z239 65),Z1344,(R u62 (R u60 Z2966 60) 62),(R u65 Z239 65)⟩,⟨Z548,(R u39 Z1763 39),(R (R Z3936 u56 56) u120 120),Z548⟩,⟨Z814,Z2097,Z814,Z814⟩,⟨(R u82 Z1107 82),(R u112 Z2359 112),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z329,(R u60 Z1403 60),Z3317,Z329⟩,⟨(R u15 Z621 15),(R u98 Z1838 98),(R (R Z4120 u56 56) u120 120),(R u15 Z621 15)⟩,⟨(R Z941 u17 17),(R u98 Z2145 98),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1262,(R (R (R Z2724 u55 55) u61 61) u181 181),(R u65 Z126 65)⟩,⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),Z3546,(R u65 Z443 65)⟩,⟨(R Z694 u142 142),(R u34 Z1922 34),(R Z694 u142 142),(R Z694 u142 142)⟩,⟨(R u82 Z1000 82),Z2223,(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1299 18),Z2912,(R u1 Z205 1)⟩,⟨(R u15 Z513 15),(R u32 Z1623 32),Z3868,(R u15 Z513 15)⟩,⟨(R u15 Z735 15),(R u112 Z2055 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1065,(R (R (R Z2302 u47 47) u61 61) u173 173),Z1065,Z1065⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1367 u31 31) u59 59) u155 155),Z3001,(R Z296 u66 66)⟩,⟨(R Z560 u79 79),Z1792,(R (R Z3957 u56 56) u120 120),(R Z560 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2106,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),(R u112 Z2370 112),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z398,(R u60 (R u32 Z1413 32) 60),Z3323,Z398⟩,⟨(R u15 Z632 15),Z1852,(R (R Z4158 u56 56) u120 120),(R u15 Z632 15)⟩,⟨Z951,(R u98 Z2154 98),Z951,Z951⟩,⟨Z1182,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1182,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
