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
private def s2575824 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1876131) (lf 155655) (lf 155655)) (lf 8486285992611741450374) (lf 63228026216531) (lf 136905641238713)) (node (node (lf 918828892453707914) (lf 14362124374) (lf 918828892453707914) (lf 918828892453707914)) (lf 401449) (lf 66526963769369) (lf 3424567)) (node (lf 47830836371475) (lf 136901614297241) (lf 6376087583) (lf 3309929)) (node (lf 17044242358287) (lf 15638077641) (lf 1117020815994978472) (lf 10939990040))) (node (node (node (lf 2617434119) (lf 11677769774) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 8043744303020015894674) (lf 3195139)) (node (node (lf 79174434898054) (lf 128657893703776) (lf 79174434898054) (lf 79174434898054)) (lf 133603213615283) (lf 136903761928345) (lf 3260741)) (node (lf 1253401) (lf 175925618933792) (lf 15101272225) (lf 3359091)) (node (lf 88521223381137) (lf 129207314768011) (lf 893005) (lf 1277987))) (node (node (node (lf 92918464454791) (lf 133053121708086) (lf 92918464454791) (lf 92918464454791)) (lf 6862972516324592599178) (lf 14832803989) (lf 3359007)) (node (lf 1204243) (lf 31339772796967) (lf 120410684874907) (lf 3277139)) (node (lf 7969822190145161560200) (lf 1745101) (lf 1876195) (lf 3375485)) (node (lf 1384611) (lf 15906513101) (lf 1666395641519685682) (lf 286750))) (node (node (node (lf 9597722763) (lf 14631329882) (lf 9597722763) (lf 9597722763)) (lf 1360113478899384334) (lf 118761685926038) (lf 3309863)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 123709890977949) (lf 3318163)) (node (lf 981886983818403978) (lf 963880284776317062) (lf 1044962122311188646) (lf 10939924496)) (node (lf 56628003266567) (lf 6510223433) (lf 136905641320661) (lf 11677319203)))) (node (node (node (node (lf 1335431) (lf 15704809578) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 25840603766799) (lf 133055269191766) (lf 25840603766799) (lf 25840603766799)) (lf 97318457409704) (lf 136903762043093) (lf 3211577)) (node (lf 47832447049751) (lf 1116994424494424216) (lf 1843297) (lf 3441003)) (node (lf 10551960965571011592206) (lf 8560262142083443769480) (lf 1630362445917470762) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 133052584837166) (lf 10134560903) (lf 10134560903)) (lf 1342097980609806346) (lf 1744981) (lf 3293443)) (node (node (lf 82209907429036952849072140) (lf 15436914790) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133603213598867) (lf 51133398278219) (lf 3293511)) (node (lf 84122774184073) (lf 811075) (lf 106993846205060452603936802) (lf 3309941)) (node (lf 123156108116120) (lf 1679437) (lf 130307430383788) (lf 1523868))) (node (node (node (lf 92919001391241) (lf 14362820694) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 48934106587159) (lf 3490079)) (node (lf 3422773267) (lf 1396146674501828630) (lf 990912328639266970) (lf 3424599)) (node (lf 1270031589404983306) (lf 1630279) (lf 1892455) (lf 3473789)) (node (lf 1482921) (lf 15906480269) (lf 134706483585203) (lf 1523742))) (node (node (node (lf 10403045515) (lf 1597541) (lf 10403045515) (lf 10403045515)) (lf 96218744414351) (lf 53332287348821) (lf 3309867)) (node (lf 99516339658901) (lf 8120639543) (lf 123709890863261) (lf 3514795)) (node (lf 121506572230797) (lf 5436416071) (lf 8121032807) (lf 13087408144)) (node (lf 88859811120682653817520134) (lf 663569) (lf 1117027413064843444) (lf 1523747)))) (node (node (node (node (lf 1597579) (lf 16644333688) (lf 1597579) (lf 1597579)) (lf 11879653543) (lf 133605092925651) (lf 958557)) (node (node (lf 2080497675) (lf 15369715802) (lf 2080497675) (lf 2080497675)) (lf 1466419) (lf 123709622509721) (lf 3440961)) (node (lf 100615582834823) (lf 12550815898) (lf 12986944728738600517712) (lf 3285391)) (node (lf 53328528793625) (lf 7181393995) (lf 130307900137643) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (lf 129204361732267) (lf 7852466261) (lf 3482023)) (node (node (lf 114908697043081) (lf 16242221170) (lf 114908697043081) (lf 114908697043081)) (lf 12416622771) (lf 50033349713947) (lf 3244363)) (node (lf 119307280490633) (lf 1859779) (lf 8634112179769926238370) (lf 3408249)) (node (lf 352291) (lf 6241787981) (lf 202317388120144) (lf 14631010394))) (node (node (node (lf 1138699) (lf 1876154) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 12617996333166656897046) (lf 3326241)) (node (lf 12013707411) (lf 101717107957911) (lf 53332555817037) (lf 3178841)) (node (lf 102814874558603) (lf 6912925767) (lf 1612345848116297766) (lf 3408255)) (node (lf 1876149) (lf 5033746447) (lf 134156727763122) (lf 14630469662))) (node (node (node (lf 13624369291) (lf 15704342595) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 53332287348761) (lf 3457327)) (node (lf 1237015) (lf 8120639529) (lf 995415378645057692) (lf 3342691)) (node (lf 990879889489084564) (lf 7047094345) (lf 8121032777) (lf 15369109520)) (node (lf 100616656707719) (lf 123709085556881) (lf 1693419988130267224) (lf 14362001443)))) (node (node (node (node (lf 1105927) (lf 13087653934) (lf 1105927) (lf 1105927)) (lf 12416589993) (lf 133605361377491) (lf 2040033)) (node (node (lf 3154239495) (lf 136354072559706) (lf 3154239495) (lf 3154239495)) (lf 102816619602099) (lf 123709622493337) (lf 3547567)) (node (lf 118209782145159) (lf 466993) (lf 15101305049) (lf 3457393)) (node (lf 2214797329) (lf 99740291233316286277107722) (lf 129758144315562) (lf 128653061865496))) (node (node (node (lf 13356032135) (lf 12214640694) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 14295916693) (lf 3457297)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443187381) (lf 12765570287405265141786) (lf 3457359)) (node (lf 7969714099905612644488) (lf 1745091) (lf 827491) (lf 3506553)) (node (lf 1400995) (lf 14832738507) (lf 1990771) (lf 15436316774))) (node (node (node (lf 5033287691) (lf 16644522104) (lf 5033287691) (lf 5033287691)) (lf 26941189349415) (lf 119311441748119) (lf 3260709)) (node (lf 14161207443) (lf 101167352135846) (lf 6510321749) (lf 3391835)) (node (lf 120409073868939) (lf 127008023060679) (lf 128108608413863) (lf 3539327)) (node (lf 56628003282983) (lf 1504253957554880526) (lf 66528306159701) (lf 15435874334))) (node (node (node (lf 112709673787531) (lf 16643981379) (lf 112709673787531) (lf 112709673787531)) (lf 3288719401) (lf 53332287332377) (lf 3277107)) (node (lf 30238650343447) (lf 101717107974297) (lf 794719) (lf 3457383)) (node (lf 18144022454295) (lf 14564270279) (lf 136904835915945) (lf 136349106503696)) (node (lf 127005875364007) (lf 1728595) (lf 16712114409) (lf 15033172003))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874339) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 50033618214931) (lf 16712016089)) (node (node (lf 1171471) (lf 15369683030) (lf 1171471) (lf 1171471)) (lf 401425) (lf 103971162662587912732344344) (lf 3473719)) (node (lf 47832446984211) (lf 136901614280857) (lf 778327) (lf 3342697)) (node (lf 10551960966121102983190) (lf 14027399305) (lf 1925227) (lf 95667712540696))) (node (node (node (lf 4764917767) (lf 15369355310) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 8929188018558074372242) (lf 3227907)) (node (node (lf 95667109314694) (lf 133055940280416) (lf 95667109314694) (lf 95667109314694)) (lf 102816619585683) (lf 9150593986187843240136) (lf 3293509)) (node (lf 31338296188951) (lf 581699) (lf 1013430876934635680) (lf 3391859)) (node (lf 123705863938201) (lf 981896882577490058) (lf 130307900154029) (lf 1335452))) (node (node (node (lf 110510650499207) (lf 136351656640566) (lf 110510650499207) (lf 110510650499207)) (lf 8633859947400709554314) (lf 16443416725) (lf 3408159)) (node (lf 1812127763) (lf 31339772796951) (lf 120960977617098) (lf 3342675)) (node (lf 1269787) (lf 1876173) (lf 1908965) (lf 3391869)) (node (lf 1417379) (lf 14027432077) (lf 1666395090623021106) (lf 1335326))) (node (node (node (lf 10403029131) (lf 15033172035) (lf 10403029131) (lf 10403029131)) (lf 1360112928808026126) (lf 118761685827734) (lf 3326247)) (node (lf 86321931657363) (lf 1515577) (lf 121510733455517) (lf 3375457)) (node (lf 981886983751221386) (lf 1035937878814244998) (lf 127558852591782) (lf 95667175669776)) (node (lf 56628540137479) (lf 663625) (lf 136905641320629) (lf 11678277678)))) (node (node (node (node (lf 1597575) (lf 16241279011) (lf 1597575) (lf 1597575)) (lf 3825606697) (lf 102158438002440724053245970) (lf 1121530463204868280)) (node (node (lf 2080514063) (lf 136353804124246) (lf 2080514063) (lf 2080514063)) (lf 97318457409680) (lf 119311441764505) (lf 3350935)) (node (lf 84023517546404981246148614) (lf 102816351084699) (lf 53332555800657) (lf 3457387)) (node (lf 1318945) (lf 1663051) (lf 1630362445917274154) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 136351119769646) (lf 11208302727) (lf 11208302727)) (lf 1342130965958639626) (lf 5973385299) (lf 3326211)) (node (node (lf 82209907429036952849072136) (lf 15704342629) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 6863008549520194945170) (lf 51133398278171) (lf 3342663)) (node (lf 101715094462613) (lf 1630403) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 123156108116112) (lf 5436448843) (lf 7315726417) (lf 1278019))) (node (node (node (lf 110511187435657) (lf 14631256154) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 48934106488855) (lf 3522847)) (node (lf 5570256915) (lf 1396146674501730326) (lf 120410617757850) (lf 3473751)) (node (lf 1270064574753816586) (lf 5839069255) (lf 57731273482311) (lf 3539325)) (node (lf 1876137) (lf 8707854109071898132620) (lf 133605898215603) (lf 548894))) (node (node (node (lf 11476787339) (lf 1876163) (lf 11476787339) (lf 11476787339)) (lf 96768768688294) (lf 66526426882133) (lf 3326251)) (node (lf 117108525703317) (lf 66524279136297) (lf 1008927827197329612) (lf 3539297)) (node (lf 121506572181645) (lf 5973286983) (lf 7047274569) (lf 117657408552976)) (node (lf 100617059377319) (lf 6510223437) (lf 2039929) (lf 1523875)))) (node (node (node (node (lf 1335443) (lf 100067235512366) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 118211795902611) (lf 893021)) (node (node (lf 3154239499) (lf 126458467762266) (lf 3154239499) (lf 3154239499)) (lf 63225610002451) (lf 136903762043081) (lf 3473729)) (node (lf 118207768879239) (lf 12550750362) (lf 12986944728738600517664) (lf 3375473)) (node (lf 2214846481) (lf 6107521035) (lf 129207851638955) (lf 10201374744))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 14564368595) (lf 3514795)) (node (node (lf 114910844559501) (lf 16644874360) (lf 114910844559501) (lf 114910844559501)) (lf 12148170901) (lf 12765570287955625001034) (lf 3342667)) (node (lf 119309428007061) (lf 11953940565911115726914) (lf 8929260084949279064226) (lf 3424633)) (node (lf 417827) (lf 7315529805) (lf 202317388120112) (lf 15033663584))) (node (node (node (lf 1812045835) (lf 15436562534) (lf 1812045835) (lf 1812045835)) (lf 15906218125) (lf 12617996333166656798742) (lf 3178789)) (node (lf 14161191059) (lf 101717107859607) (lf 6510321755) (lf 3211609)) (node (lf 120407060603019) (lf 5839052807) (lf 1612345848116068390) (lf 3441023)) (node (lf 1026919682631073954) (lf 1504253957957566534) (lf 133605831098546) (lf 15033171998))) (node (node (node (lf 13624500363) (lf 15705071722) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 66526426882121) (lf 3506479)) (node (lf 17044108140563) (lf 8120639513) (lf 1008927826794610844) (lf 3359079)) (node (lf 990879889489084556) (lf 7047159881) (lf 8121032745) (lf 126453501706256)) (node (lf 127005875314855) (lf 123709085524113) (lf 1693419988130267192) (lf 14362632278)))) (node (node (node (node (lf 1543626759) (lf 117659421818926) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 120410953375891) (lf 2031840)) (node (node (lf 3154370575) (lf 15033213024) (lf 3154370575) (lf 3154370575)) (lf 100617462112403) (lf 136903762026649) (lf 3178821)) (node (lf 819738705199775878) (lf 466977) (lf 15101305041) (lf 3482023)) (node (lf 6509830169) (lf 129207314784459) (lf 129207784521898) (lf 133051108442136))) (node (node (node (lf 7305658333200028598407) (lf 15369420854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167055019) (lf 14832836821) (lf 3490065)) (node (node (lf 7674638256168252850316) (lf 133056611369066) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16443154581) (lf 121510733439179) (lf 3490127)) (node (lf 7969822190145161576596) (lf 1679561) (lf 860261) (lf 3539321)) (node (lf 1466531) (lf 15906480331) (lf 63228563054643) (lf 15704752234))) (node (node (node (lf 2885902347) (lf 14362001475) (lf 2885902347) (lf 2885902347)) (lf 26941189316623) (lf 118211661586583) (lf 3309861)) (node (lf 12013756563) (lf 101167352135830) (lf 6510321741) (lf 3473755)) (node (lf 837755303000948874) (lf 118210990497927) (lf 127008828350631) (lf 83572547584016)) (node (lf 56628540153895) (lf 1712209) (lf 7852679253) (lf 15704342558))) (node (node (node (lf 95118293082253) (lf 16644595832) (lf 95118293082253) (lf 95118293082253)) (lf 3288719377) (lf 66526426865689) (lf 3309875)) (node (lf 47830836387863) (lf 136901614297269) (lf 6510338079) (lf 3506535)) (node (lf 18144022454287) (lf 15638012103) (lf 136904835670185) (lf 10470227992)) (node (lf 127005338427527) (lf 50033618231379) (lf 16712114393) (lf 15033720928))))) (node (node (node (node (node (lf 1138823) (lf 15436374118) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 63227757748243) (lf 16712016057)) (node (node (lf 17043571204103) (lf 126458199326806) (lf 17043571204103) (lf 17043571204103)) (lf 97318524526737) (lf 103972048106303450790821912) (lf 3506487)) (node (lf 30238650327047) (lf 136901614182553) (lf 6376054815) (lf 3359083)) (node (lf 10551960966121102983182) (lf 15638143177) (lf 58830516477995) (lf 100065759117336))) (node (node (node (lf 4765048839) (lf 126455514972206) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 8929206032956583854226) (lf 3260675)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 9150593986187708924056) (lf 3342661)) (node (lf 48930482233367) (lf 614467) (lf 1859683) (lf 3424627)) (node (lf 123705863938193) (lf 1053954476615417994) (lf 130307833233612) (lf 11678220334))) (node (node (node (lf 92919001325703) (lf 1523779) (lf 92919001325703) (lf 92919001325703)) (lf 8633913990596238000266) (lf 1761367) (lf 3440927)) (node (lf 3422740499) (lf 31339772698647) (lf 120960977617050) (lf 3359063)) (node (lf 50029859659795) (lf 1876181) (lf 1941733) (lf 3416479)) (node (lf 1482915) (lf 15906611405) (lf 134706483716307) (lf 11677319198))) (node (node (node (lf 11476770955) (lf 15033983072) (lf 11476770955) (lf 11476770955)) (lf 97318524510375) (lf 118211594469526) (lf 3162411)) (node (lf 99516071190675) (lf 3825655849) (lf 121510733389981) (lf 3408225)) (node (lf 121506840682651) (lf 1035945575395639430) (lf 127008761233574) (lf 100065222246416)) (node (lf 88858040197222780681601030) (lf 794705) (lf 134706483601589) (lf 12214255651)))) (node (node (node (node (lf 1204363) (lf 16241680498) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 102158438020455122562727954) (lf 7852630109)) (node (node (lf 3154255887) (lf 123159932829786) (lf 3154255887) (lf 3154255887)) (lf 97318457376912) (lf 123709622509769) (lf 3375425)) (node (lf 100615582834835) (lf 102816283967642) (lf 53332555800609) (lf 3506539)) (node (lf 18144022437905) (lf 6107537483) (lf 1630361895557480490) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 12483739702) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 6241820755) (lf 3350935)) (node (node (lf 97316511015053) (lf 15705350250) (lf 97316511015053) (lf 97316511015053)) (lf 8929043885775664726162) (lf 51133398212635) (lf 3162443)) (node (lf 119307280507029) (lf 1663171) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 1335331) (lf 6241755211) (lf 7315726385) (lf 1597596))) (node (node (node (lf 900803498022609030) (lf 15033909344) (lf 900803498022609030) (lf 900803498022609030)) (lf 15906218155) (lf 47834326425623) (lf 3178785)) (node (lf 5570453523) (lf 1396146124410372118) (lf 1810525) (lf 3490135)) (node (lf 102814874558611) (lf 6912811079) (lf 57731273482279) (lf 3359103)) (node (lf 1482925) (lf 5436432455) (lf 134156727894226) (lf 1597470))) (node (node (node (lf 13624270987) (lf 15435874371) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 53332287348809) (lf 3359023)) (node (lf 954862087250813074) (lf 66524279136281) (lf 1008927827197329564) (lf 3162467)) (node (lf 720662262378037388) (lf 7047028807) (lf 7047274537) (lf 119856431841296)) (node (lf 96218610196615) (lf 6510223433) (lf 66528306077785) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 12483674158) (lf 1597587) (lf 1597587)) (lf 11342766217) (lf 133605361361107) (lf 208914994790492)) (node (node (lf 25840603750407) (lf 128657491050586) (lf 25840603750407) (lf 25840603750407)) (lf 1378131176212152338) (lf 119311441666201) (lf 3506497)) (node (lf 118209782161559) (lf 102816283967642) (lf 12986944728738600452128) (lf 3408241)) (node (lf 53328528793617) (lf 7181262859) (lf 129758144512202) (lf 15369175064))) (node (node (node (lf 11208417415) (lf 119858981978166) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 14832804051) (lf 3547567)) (node (node (lf 6493974569610265067656) (lf 128658296356966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443154611) (lf 12765570287955625000986) (lf 3359055)) (node (lf 119309428007049) (lf 1646787) (lf 8929278099347788546210) (lf 3449251)) (node (lf 811043) (lf 7315628109) (lf 202317387923504) (lf 1278053))) (node (node (node (lf 1812062219) (lf 15704997994) (lf 1812062219) (lf 1812062219)) (lf 1062946280693907596) (lf 12617996332616565440534) (lf 3195173)) (node (lf 10403111059) (lf 100617327796375) (lf 6241869909) (lf 3342681)) (node (lf 120409073885339) (lf 6912794631) (lf 1612345298024710182) (lf 3473791)) (node (lf 1368103) (lf 1504253957957566478) (lf 2007157) (lf 827422))) (node (node (node (lf 86321394720907) (lf 16241279043) (lf 86321394720907) (lf 86321394720907)) (lf 1450033) (lf 66526426882073) (lf 3522863)) (node (lf 30238247673875) (lf 66524279021593) (lf 6510338139) (lf 3408231)) (node (lf 990878240020267148) (lf 5973286921) (lf 108807751456828358694338600) (lf 128652524994576)) (node (lf 127004935774343) (lf 123159329734856) (lf 1693419988130136120) (lf 14630469667)))) (node (node (node (node (lf 2617368583) (lf 119858445107246) (lf 2617368583) (lf 2617368583)) (lf 15637815465) (lf 133605092909203) (lf 3162371)) (node (node (lf 96216999387275) (lf 15369764960) (lf 96216999387275) (lf 96216999387275)) (lf 133602945179827) (lf 123709622395033) (lf 3195205)) (node (lf 963853893275631750) (lf 401441) (lf 15101304993) (lf 3506545)) (node (lf 6509830161) (lf 120410282221707) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 129204361715851) (lf 16443449557) (lf 3211543)) (node (node (lf 7674638256168252850312) (lf 136355146301546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098979476296319124) (lf 121510733439131) (lf 3539279)) (node (lf 7969822186296669536392) (lf 1745097) (lf 893029) (lf 3187075)) (node (lf 1859747) (lf 13758980237) (lf 1666395641519816786) (lf 16241623154))) (node (node (node (lf 5033385995) (lf 14362894422) (lf 5033385995) (lf 5033385995)) (lf 1360113478899417126) (lf 118761685926086) (lf 3326245)) (node (lf 14161240211) (lf 828762948696850582) (lf 123709890978005) (lf 3490139)) (node (lf 981870491076804746) (lf 127007083520135) (lf 127558852821190) (lf 10470162448)) (node (lf 30239724199943) (lf 6510223437) (lf 8121131093) (lf 16241279006))) (node (node (node (lf 112710479126669) (lf 119861129461846) (lf 112710479126669) (lf 112710479126669)) (lf 401455) (lf 66526963769417) (lf 3359031)) (node (lf 47832447000599) (lf 101717107875993) (lf 6376087639) (lf 3539303)) (node (lf 18144022421519) (lf 13490512009) (lf 1117020816129425576) (lf 10200793112)) (node (lf 127005875298439) (lf 63227757764691) (lf 16712114361) (lf 1876003))))) (node (node (node (node (node (lf 1204359) (lf 15704342563) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 63228026183699) (lf 16711884985)) (node (node (lf 1140973575) (lf 128657222615126) (lf 1140973575) (lf 1140973575)) (lf 97318524493969) (lf 123709622509781) (lf 3522871)) (node (lf 47830836371463) (lf 1116994424628740264) (lf 778271) (lf 3391851)) (node (lf 10551960966121102950414) (lf 15638012041) (lf 1630362445917470794) (lf 12483493912))) (node (node (node (lf 9597689991) (lf 128654538260526) (lf 9597689991) (lf 9597689991)) (lf 58827026554891) (lf 8929206034056095482002) (lf 3285391)) (node (node (lf 26940249612303) (lf 15435874405) (lf 26940249612303) (lf 26940249612303)) (lf 133602945163411) (lf 1794139) (lf 3211591)) (node (lf 48932092911641) (lf 680003) (lf 63229100089443) (lf 3539315)) (node (lf 123705863905425) (lf 1053962173196812426) (lf 130307833233580) (lf 12215091254))) (node (node (node (lf 110511187370119) (lf 1597626) (lf 110511187370119) (lf 110511187370119)) (lf 8633913991695749628042) (lf 48934106587207) (lf 3473695)) (node (lf 5570224147) (lf 1396146674501828646) (lf 120960977551514) (lf 3408215)) (node (lf 50029859659787) (lf 1026937276964864194) (lf 2007269) (lf 3441021)) (node (lf 1417385) (lf 14832738445) (lf 134706483716275) (lf 12214255646))) (node (node (node (lf 13624254603) (lf 1876035) (lf 13624254603) (lf 13624254603)) (lf 97318524477583) (lf 1777753) (lf 3244331)) (node (lf 117108257235091) (lf 3825655833) (lf 123709890928797) (lf 3490145)) (node (lf 121506572230805) (lf 1646665) (lf 1908841) (lf 12483428368)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 1103514964915290292) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 16643981347) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 120410953392339) (lf 958573)) (node (node (lf 25840603750411) (lf 14630559834) (lf 25840603750411) (lf 25840603750411)) (lf 97318323159184) (lf 136904298930391) (lf 3408193)) (node (lf 118207768879251) (lf 12550815914) (lf 53332555735073) (lf 3539307)) (node (lf 2214846489) (lf 7181279307) (lf 130307900334283) (lf 119856968712216))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 6241853525) (lf 3449251)) (node (node (lf 114908697059469) (lf 16241279077) (lf 114908697059469) (lf 114908697059469)) (lf 8929061900174174208146) (lf 52232909905995) (lf 3195211)) (node (lf 101715094462601) (lf 1728707) (lf 133606435250403) (lf 3375481)) (node (lf 319523) (lf 7315497035) (lf 7047094321) (lf 14362574934))) (node (node (node (lf 900812294652502150) (lf 1523813) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 12617996333166656897094) (lf 3244321)) (node (lf 10403094675) (lf 101717107957927) (lf 53332555817045) (lf 3539287)) (node (lf 120407060603027) (lf 56630687899719) (lf 1612345848116297798) (lf 3383707)) (node (lf 1876141) (lf 5436399631) (lf 134156727894194) (lf 14362001438))) (node (node (node (lf 11476885643) (lf 15436636262) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 66526963769431) (lf 3440943)) (node (lf 954862087519248530) (lf 3825541145) (lf 1008927827197264028) (lf 3309923)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 66527500755017) (lf 123154966773776)) (node (lf 127005338443943) (lf 6510223377) (lf 66527500640313) (lf 1597603)))) (node (node (node (node (lf 873787397950750854) (lf 11677491246) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637749927) (lf 120410819158163) (lf 3129438)) (node (node (lf 2080497671) (lf 133055537627226) (lf 2080497671) (lf 2080497671)) (lf 1378164161560985618) (lf 136903762043033) (lf 3522881)) (node (lf 118209782145171) (lf 102816283967642) (lf 12986944728738332016672) (lf 3441009)) (node (lf 6509830175) (lf 58829979607051) (lf 129758144512170) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 129204227498123) (lf 16443416787) (lf 3383707)) (node (node (lf 7674566190327676371080) (lf 133056342933606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622741) (lf 12765570287955624935450) (lf 3440975)) (node (lf 6789122479188201341064) (lf 1679555) (lf 1876069) (lf 3473785)) (node (lf 1368227) (lf 14027432139) (lf 202317119488048) (lf 1876124))) (node (node (node (lf 2885804043) (lf 16241868914) (lf 2885804043) (lf 2885804043)) (lf 1433647) (lf 119311441748167) (lf 3227941)) (node (lf 12013723795) (lf 828762948696850582) (lf 6241869901) (lf 3359067)) (node (lf 120409073868947) (lf 98531217821732469624815622) (lf 128108608643271) (lf 3506559)) (node (lf 30239724216359) (lf 1504253957957533710) (lf 8121131123) (lf 1875998))) (node (node (node (lf 95117487743115) (lf 16241942642) (lf 95117487743115) (lf 95117487743115)) (lf 3288719401) (lf 66526963769429) (lf 3162419)) (node (lf 17044108140551) (lf 11511308765289750265880) (lf 6510338135) (lf 3424615)) (node (lf 990879889489035404) (lf 14027399367) (lf 136904835915977) (lf 133050571571216)) (node (lf 100617059360903) (lf 114912656949392) (lf 1693419987324829752) (lf 14631067738)))) (node (node (node (node (lf 4764852231) (lf 123156980039726) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 133605361344659) (lf 3187075)) (node (node (lf 96216999387271) (lf 126458870415456) (lf 96216999387271) (lf 96216999387271)) (lf 102816485367955) (lf 136904298930329) (lf 3227973)) (node (lf 963870385950048390) (lf 3825606689) (lf 15101272273) (lf 3539313)) (node (lf 10625756950164884619280) (lf 129206375243915) (lf 893035) (lf 1277982))) (node (node (node (lf 84122371432583) (lf 128655075131446) (lf 84122371432583) (lf 84122371432583)) (lf 129205167022219) (lf 16443482325) (lf 3244315)) (node (node (lf 7674638256168252833928) (lf 136355683172466) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1499191) (lf 121510733373595) (lf 3162451)) (node (lf 7969822190145161576584) (lf 1876169) (lf 958565) (lf 3219847)) (node (lf 160535408869410) (lf 14832771277) (lf 1666395641519816754) (lf 16644276344))) (node (node (node (lf 5033517067) (lf 14630469699) (lf 5033517067) (lf 5033517067)) (lf 1360113478899417102) (lf 972895731106496662) (lf 3162407)) (node (lf 14161436819) (lf 101167352037526) (lf 123709890977997) (lf 3539291)) (node (lf 981886983818403986) (lf 127008023044231) (lf 127558852821158) (lf 9663922192)) (node (lf 56628540203047) (lf 663629) (lf 13724918087124272316500) (lf 16643981342))) (node (node (node (lf 112711552868493) (lf 123159664394326) (lf 112711552868493) (lf 112711552868493)) (lf 3288719377) (lf 53332287234073) (lf 3408183)) (node (lf 30238650327059) (lf 136901614297257) (lf 778331) (lf 3211625)) (node (lf 52229017165847) (lf 14564335817) (lf 1049465172316979368) (lf 10200834072)) (node (lf 6715398561535624495238) (lf 63228026200147) (lf 136905641238745) (lf 1335397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8a460c41908b9 0xf4a461c28304fa 0x1182462c3e509f2 0x1542463c2db0b92) (w 0xd1a464c1af036a 0x230c2db48cb86fe 0x233e3a786f2919b 0x19ba320c74f0c81)) (q (w 0x15a445248d18e6a 0x1d3c34648d3913e 0x1a5e31a869691ab 0x192419086330d29) (w 0x23660a1831091af 0x1c5a46dc7350e65 0x1572399c7330e6a 0x12541a348dd8a5e))) (q (q (w 0x19b63a7866c91bf 0x13ec28b48e18e5e 0x15a42f848e3832e 0x239e32086e291cb) (w 0x23a631b874d0c2d 0x1b8a475c74f0e5d 0x1d3c3a648ed8e9e 0x185c478c6e311df)) (q (w 0x1cba47ac51711e7 0x18c437c48f7919e 0x1cba47dc55511f3 0x23fe30b88fd91de) (w 0x1602475c8eb0cf9 0x1d3c3894901842e 0x43415382da9207 0x241e31a864a920b)))) (q (q (q (w 0x18ee38e86e90c75 0x972484c23b04e5 0x894189490b83be 0x243e15282da921b) (w 0xc3a488c66d0e25 0x9f41904913854a 0x245e3ab8616922b 0x192c30b86350eb1)) (q (w 0x19c438d86469233 0x24761a4844e9237 0x1f1448fc23b0f91 0x15540ea82e09243) (w 0xcb419885949247 0x249e0898462924b 0x1dba466c5691199 0x16da494c1970326))) (q (q (w 0x7ec2b1492b8bde 0x6ec1548016925b 0x19de39e8676925f 0x17a2498c2e9058d) (w 0x15cc2d949338572 0xac027493584f2 0xddc1bf8462926f 0x24e648186f286ff)) (q (w 0x18c432388d90309 0xac4155493b8ce2 0x24fe0fc855e927b 0x250642e87f3002d) (w 0x1a544a1c6e90dcd 0x251e38d86b8928b 0x19cc35dc6e90d75 0x252631786808ce7))))) (q (q (q (q (w 0x5a4a5c8e70a29 0x1b5a4a6c14f02a6 0x253442546d78e9e 0x5a4a7c8470fd6) (w 0x5443fbc8610fee 0x253e4a78155029a 0x1fee3fd8865002d 0x1fae42387eb002d)) (q (w 0xccc4a8c62d0d49 0x1d4c30b49538cba 0x237e24588de92ab 0x255e27f850310f9) (w 0x57a4acc6310ce1 0x56a0afc161001a 0x1f3a0b0c011002a 0x5a4adc5070a06))) (q (q (w 0x25761a388019002 0x257e196832f0985 0x1b2233ec74f0cf9 0x1d3c36249618e6a) (w 0x19124b2c72f12c7 0x1f9c00b46459292 0x1c6c3aa47e79062 0x19c630b867112cf)) (q (w 0x18d433a496984c2 0x8be117826e8c6b 0x19d641982e91115 0x210a4b5c1f905c1) (w 0x25b641b883308de 0x1d0a4b7c9630dc5 0x18cc32449718e8a 0x192646a86c48c67)))) (q (q (q (w 0x25ce41b82e91149 0x196414b86270cf1 0x220c3f981d28c4f 0x25d634d83328fe7) (w 0x18b60df862d0cb9 0x19762a085470b9d 0x25de188806f061d 0xb824bcc41b08c1)) (q (w 0x11924bdc1b70376 0x16624bec32b065e 0x36c00b497f8476 0x260e29785969303) (w 0x1b8c4c2c74f0d69 0x26263a286d8930f 0x191a4c5c6f70aa5 0x18bc4c5498d928e))) (q (q (w 0x1a0646886808c5f 0x158a468c5070f89 0x7e4139498b83f2 0x22dc2008892931f) (w 0xcac19885649323 0x26562b485529327 0x61a4cbc5070fbd 0x206400b499991ae)) (q (w 0x25ec00b499b8fc6 0x149c3ed497b92fa 0x22824cfc7dd133b 0xacc07749a18a4e) (w 0x15042a385cc9347 0x269e11c826e934b 0x26a6130891b030d 0x26ae245841308c1)))))) (q (q (q (q (q (w 0x1d5a100c1b70401 0x24640c349ad8dd2 0x43415182da935f 0x26ce31887189363) (w 0x166429a49b58b6e 0x20aa4dbc01100e2 0x16a24dcc81b08de 0x1c124ddc5450782)) (q (w 0x26fe39789bd8e9e 0x16ca4e0c5070fa5 0x1cd439249c39222 0x19403580b48e4b) (w 0x271e3a78720938b 0x235438249c98d1a 0x71c0e683068e0b 0xcac197845e91ab))) (q (q (w 0x1c8c3a2867e88bf 0x272e10f83888cff 0x98a4e6c2b10621 0x1cf430e49cf8d02) (w 0x6fc001865313a3 0x17d2113c22713a7 0x175c3ef45d98bb2 0x275e3a2872293ab)) (q (w 0x1cba4e0c4f91381 0x19fc16449d9938e 0x7542aa467f8b7e 0x1c8c3a286f493b7) (w 0x1c8e17488bc8deb 0xa16bc29105ad 0x170230ec61f0c3a 0x23ac2fb461f8bae)))) (q (q (q (w 0x92412248eb8596 0xb9c174879c93bb 0x2786174881293bf 0x14ca4f1c1df0aa9) (w 0x1a0a299c1bd0a82 0x1c42cd46838c62 0x1b42cd49e580de 0xba419049e780d6)) (q (w 0x27ae2b485f693d3 0x16dc481c9030d69 0x18c6318869293db 0x1c624f7c22504e5) (w 0x16d419086318c62 0x27ce174887a93e3 0x1c2a4fac1570989 0x844137470b8e36))) (q (q (w 0x1a0e34186f893ef 0x97a383c7450e0d 0xcbc26549119222 0x1cf435f49f9865a) (w 0x1ab24fdc69b0d7f 0x159c2fb46ad8e7a 0xdf41bd822293fb 0x2806112831693ff)) (q (w 0x132a501c9630e25 0x167c2da4a058832 0x282639a86f6940f 0xd1a4e1c9c304c1) (w 0xe42324a0b89be 0x10ec1a34a0d806a 0x28461bc8460941f 0xa3a509c3b90989))))) (q (q (q (q (w 0x12341a34a15839a 0x1c842de4a17890e 0x10d41a346378c6e 0x286626e8a0a8e43) (w 0x17d250dc7450d8d 0x71c1454a1d88ea 0x1a0c165428b851a 0x1c2c2c5428d8aa6)) (q (w 0x244648885b48d07 0x287e16d82130401 0x1e0400b4a2185c2 0x274434d47818f16) (w 0x5a4e8c3330006 0x14942e741c18382 0x289615282e09447 0x6fa513c2a5062d))) (q (q (w 0x140c40d495392a6 0x206c27e881c9453 0x14c62a085309457 0xd82516c4f9103d) (w 0xd042774a2f86f2 0x1ba438e44ed89da 0x28c620c846089df 0x1732519c8df124d)) (q (w 0x10542628a35887e 0x14bc1a88824946f 0x284650884649473 0x2e2313c627037d) (w 0x132a51dc3bf078e 0xa942e94a139426 0x28fe2ad8532947b 0x190a520c29b05b5)))) (q (q (q (w 0x23f42fa46438e8a 0x29162eb8a438c2e 0x1d42523c8f30a25 0x185c2598a499312) (w 0x293627a84d31497 0x293e1c6839313a1 0x29461c083770ac5 0x131426180710749)) (q (w 0x29562cf858694a7 0x295e016837d009d 0x25be229896f0a2d 0x2742321c6430db1) (w 0x79236cc40307f6 0x29662aa854f0ada 0x296e24e8499068d 0x145a52ec2b5061d))) (q (q (w 0xf9c0c288e791ce 0x103c1d14a5f8116 0x13a530c32d068e 0x298e05f80bb004e) (w 0x9ca532c4d3096d 0xbcc2fb49f793ee 0x13bc3734a678f06 0x29a614085b289df)) (q (w 0x1b8432d81bf0ada 0x185421883330d46 0x173a535c7130e82 0xc7428a4a6d854a) (w 0x15ac1f685b094df 0x29ce1f285b494e3 0x28b2534c57314d1 0xf9428a4a758a12))))))) (q (q (q (q (q (q (w 0x29d63718a7514ef 0x174253cc5e10b01 0xb2253dc5d50522 0x239c0c146458c8a) (w 0x29f61f285b091cf 0x145a53fc23f144d 0x134c5234a8187c2 0x2a160c887829507)) (q (w 0x1b32543c1750f49 0x114c4d6c617135a 0x2a2e3a886169513 0x2a360f882fd05bd) (w 0x185c3a187450ea1 0x1a9419947518c2a 0x62c09d87828d4b 0x144c22982e30246))) (q (q (w 0x1cc437286c70bea 0x134c30a87430e8a 0x48e2ea843d0886 0x1d343a7872f11c9) (w 0x286c22946c78c2e 0x48c30a80f10e86 0x157a091c5d509a6 0x29e42ae86e58072)) (q (w 0x14bc2e685a9038e 0x71c2bf47318682 0x185c4b386f88e87 0x1d162b486f98a9e) (w 0x17da4b3c1150f05 0x20942b4854f11ee 0x13fc0cd8a8291ef 0x285c245881f0f06)))) (q (q (q (w 0x208c22e84671437 0x29d2547c3411032 0x65c269861711de 0x66c4b748ef8f8a) (w 0x29bc2da4a7581fa 0x1d343a786e30e26 0x16741f284d30c2e 0x23b42884a6f89fe)) (q (w 0x13fc30b84d30e9a 0x1d0c30548ed87ca 0x11c43c183010b52 0xd0441188ed08ce) (w 0x2a4630c881e8e87 0x24e42a74a6f94de 0x1ba43664a938b62 0x2a260848a88952b))) (q (q (w 0x13fc4098a978f8a 0xa9440a4a9986a2 0x48c2e88a991537 0x48e2ce84ff06a2) (w 0x185a54cc23f125d 0x2a7e38d8a9d8eaa 0x14943a2c7451049 0x1be2551c5cd1543)) (q (w 0x15a4126859b0a4a 0x2a961a088230b52 0x13345354aa789fe 0xf7c3b181a70a46) (w 0x1c4c2d883db07d2 0x15a42a786f30e9e 0x119c41087e1102e 0x20ac1a88aa68de7))))) (q (q (q (q (w 0x2a3c40d8a6f154f 0x209440e881906c6 0xaac0068240951f 0x2aae1b1845c9553) (w 0x1f8c40c894d0f49 0x2a1a4a6ca8f0996 0x20641d1806700e2 0x173421f84430682)) (q (w 0x26042624a8f8b1e 0x174c21f8a8f0742 0x163c40c87e30b9a 0x1a64343494d929a) (w 0x185c16487590d0f 0x2a3e07e82ed1303 0x134c52381910f89 0xdc2304aad8f06))) (q (q (w 0x208c50d4aaf88ba 0x119c55788190682 0xd445524a1b955e 0x2a9641285e11056) (w 0x20aa558c3010c15 0x209440f81230e86 0x286c40d8a2b154a 0x1d12091c81d129a)) (q (w 0x2ace415874386a2 0x14940918ab58c32 0x206c5158aa50b9a 0x20944a6881d1436) (w 0x204c1a88a968247 0x286c40d8a2b0246 0x48e412894d103a 0x1e0a54bc5e1154d)))) (q (q (q (w 0x20ac23a84730de6 0x173429283510c32 0x286c40d859d152e 0x23bc40f8825129a) (w 0x253450d8a2b0246 0x23f42f94123903a 0x48a379c9e10c2e 0x141a088190746)) (q (w 0x138c3d24123929a 0x1bca091c1230986 0x20ac51485691536 0x175421e85e1155e) (w 0x48c2c785cd0ba6 0x902091c94d104a 0xc3c40a458f8616 0x157c16a81fe929b))) (q (q (w 0x16a250dc52f14f2 0xd042308a1b038e 0x10f43f188230e62 0x48c29785cd0ba6) (w 0x29e41b0855c9437 0x286c2d4852f038e 0x208c39883411032 0x48e091852f0b9a)) (q (w 0x1d8a398caaf1555 0x29c0c582750176 0x29c453540a78106 0x1d3c37187130a22) (w 0x1f8440b86170e9a 0x117250dc8251042 0xf9450d4a7988ce 0xe401b82de9437)))))) (q (q (q (q (q (w 0x134c27a8a1a952f 0x48c1a383a90b3a 0x17a2552c8231032 0x2a9e41182b50c32) (w 0x119c1a884611035 0x1cbc37b85f70a9e 0x1d4c078874f0e6a 0x278430b89810e9a)) (q (w 0x20ac54d85691026 0x2a9c2e685250c32 0x207c27f88250522 0x1bca54dc123154a) (w 0x802379c5690baa 0xb6416d8aa7806a 0x17a40e486f31557 0x174430c882b1266))) (q (q (w 0x48c41284ff1536 0x1bce552881f1046 0xb6416d81c9154d 0x163e037858e9537) (w 0xeec37984c31039 0x20640918347078a 0x2a6455446f39046 0x15742af803903e6)) (q (w 0xad40e985e90af2 0x14bc2e685d30b36 0xd1c1dd85a30de6 0x206441187e30246) (w 0x1bce2ce8a1a8247 0x286e28a81970f89 0x16c4552ca9f0e31 0x16c4501844e954f)))) (q (q (q (w 0x23ba501c3e506a2 0x15a45014aa989ea 0x113a501c82b1372 0x2aa440f4ab786a2) (w 0x16d405383d69553 0x1b8c38986b70a2e 0x1b14364874f0e6a 0x29e1f284f7089e)) (q (w 0x1bc12081550f49 0x131c3f185c50b36 0xd1c1dd85a3078a 0x20744118819082a) (w 0x60a55cc1231552 0x192c3e28abb8212 0x185c28687590d32 0x50c27b88130de6))) (q (q (w 0xd4405383c5098e 0xf041e483bb0752 0x207c20c881b104a 0x10541a3859d07f2) (w 0x20640918aa9103a 0x119c55c8ab11046 0x2a4c2b384710f06 0x1a8c37086ef0a5a)) (q (w 0x29c23684690666 0x16e42c1881707f2 0xf941a888210fc2 0x207c1e083a90792) (w 0x208c40c8415068e 0x2aa440e84191036 0x280c2ce88250246 0x207420c881b09ee))))) (q (q (q (q (w 0xfe42ce881f1552 0x1864053c8250246 0x1a6647f85f68c97 0x119c248878305e6) (w 0x23fe0d387828de7 0x16cc2fb88c305e6 0x1e92501c7130e5e 0x2ac64618aa9834a)) (q (w 0x1d343a787130b66 0x13fc37985230c2e 0x20942b48419103a 0x1bb439e869a8de7) (w 0x1774296869b8666 0x16c4472854f07c6 0x1ba4389872f0df6 0x113c36286cd0e9e))) (q (q (w 0x2a4a362c3510ad2 0x1b841f486ef0a5a 0x1e0c0d386a30ec6 0x11ac23a85230666) (w 0xd44362846708e6 0xf04379881b1452 0x1f8440b83a9078a 0x16742c185b91042)) (q (w 0x15a4053812307f2 0x1b16412864b1056 0x1b3622789631405 0x1e0c379c1a30f49) (w 0xd4436684751573 0x28ac40d85690a46 0x10cc21a84150822 0x1b144118819068e)))) (q (q (q (w 0x2094053864b1056 0x29e2ce812307f2 0xe3429684730d35 0xd441e98a93089e) (w 0x1c6c3a786cb0d6a 0xf6c2d887190e26 0x2074515881b014e 0xd1c21484150822)) (q (w 0x1f8440b85690d8a 0x16e440c88231042 0x48c1fc859d0b06 0x29e412864b1056) (w 0x1d8a325c5690a9d 0x86416f469b834e 0x1b3606c82da8d8b 0x74a38cc38b0b35))) (q (q (w 0x10dc2f183470b46 0x34120859a9527 0xd1c21083bb0b46 0x2afe0f9855e957b) (w 0xa742e74ac18af2 0x163c2634ac38bc6 0xeec1e285a30b36 0x163e2978415068e)) (q (w 0x5a34fc69f0665 0x15e4037855f03ea 0xf14549859b098e 0x163c1a385cf0776) (w 0x29bc40e8415083e 0x48c40c88230fc6 0xd82537c0a70a5e 0x2a4e2ae855f0072)))))))) (q (q (q (q (q (q (q (w 0x2a4a562c1c70b02 0x24042b24ac78ace 0x8fc40a49018aba 0xd1c00b83bb0b36) (w 0x1f8c208841d06be 0x14bc09188191046 0x2b2e06f83109593 0x108455e8acd81ba)) (q (w 0x129c09188190fc6 0x208c29789011592 0x16a255eca6f014e 0x206455e8341158a) (w 0x208c29789011592 0x1b9255eca6f014e 0x1bc0e480170b02 0x173c2cd84c70bd2))) (q (q (w 0xd1c2c783bb078a 0x2af440e8415083e 0x208c3f18a6f1202 0x29c29781231032) (w 0x48e54287c4814f 0x20643f18017021e 0x29be47985108b1f 0x2064398846711d9)) (q (w 0x1424516861691db 0x144437386e90eae 0x28b439883e508ce 0x20741cd84c3099a) (w 0x20641a3850911da 0x123c39847579046 0x1d5e40c8757103e 0x1b64527810308a9)))) (q (q (q (w 0x1bbc296855503c6 0xe4c19986a30dc2 0x1444462846d08d2 0x1b8c36486f70d72) (w 0x1d543a787350e36 0xd4427b874d0ea6 0x205c0f1c61707ca 0xea42c188210fc2)) (q (w 0x20944118819068e 0x134c40d84f71026 0x2a1601f80b691db 0xe6c26184e50f49) (w 0x20641a388ed103a 0x1d5c2dc8a911046 0xe6c26f84c291db 0x1552564c81d157b))) (q (q (w 0x19842968a59003a 0xccc35186e10dde 0x14441eb846d08d2 0x1c6c37186f70d72) (w 0x1d4c3aa874f0e6a 0x20843f088170e9a 0x19861f2835109ee 0x185a52cc2170afd)) (q (w 0xea42c185b90cc2 0x206c27b82bf104a 0x13dc30b4acf89a6 0x130c26686611036) (w 0x16e4567881d0736 0x20641a383a90b06 0x20943ab881b1046 0x1742330c8ed057e))))) (q (q (q (q (w 0x19845484757853a 0x205c0f188128cc3 0x12920f1c8210fc2 0x23b622e8465022a) (w 0xd34351c6a30665 0x149432d854f0dc2 0x177410585cd037e 0x23942fb85b70baa)) (q (w 0x1ba439c86fb0e3a 0xf942b485110dce 0x20741cd84c28dcf 0x119c37384cd09a6) (w 0x205c40f8a2d0e62 0xea441288210fc2 0x20ac4118819068e 0xbcc3c1471d8cc2))) (q (q (w 0x2a4628086168e73 0xbb454888fd0bed 0x2b3e29285cc91fb 0x17342e982b50bd1) (w 0x20ac17988f695a3 0x23de4118ad10a4a 0x79419989510cc5 0x17dc2a885dd05ea)) (q (w 0x1cd439786f711ca 0x2a443a687530e9e 0x1f8440b87c511fa 0x149441585691042) (w 0xd341aa882315a2 0x1e0c564882511ee 0x1c7439884670922 0x208c40c83470752)))) (q (q (q (w 0xd4437c41e58cc2 0x2094415856909fa 0x208c3308ad10a4a 0x1b9a17ac1e51036) (w 0x137c40f8a291372 0x20741cd84c3099a 0x1f8440b81e505ea 0xd1c1d488251042)) (q (w 0x198441588231032 0xbd64fd833283cb 0x12243984661881a 0x1b72373c8190cc7) (w 0xe340f146dd8dd2 0x20541528351118a 0x207c26985830b72 0x185c3aa871b0d72))) (q (q (w 0x129c51588251036 0x17842e886e70c32 0x56426541e383ca 0x1ba618588148dcf) (w 0x1ae237cc5990996 0xd44462871d953e 0x17842e886f90716 0x207c331881b09ee)) (q (w 0x20640f1881d0c32 0x78e0f28825014e 0x2092331c1090591 0x206439846f98d8e) (w 0x23de24387308e9b 0x23f640c8a2d1452 0x78c40d8ab31049 0xe8a4a8c5cd0a4a)))))) (q (q (q (q (q (w 0x27ee2cb859500e6 0x209440c83511542 0x168426b8614945b 0xd040538a2c953f) (w 0x79425381e31056 0x206447b4a2d9036 0x237c5564ab383ca 0x2064411874d08ce)) (q (w 0x2acc40f81e50682 0xbcc4b3474d945a 0xd44551496793c2 0xf743304a2d904a) (w 0x153c1e980c70ade 0x1bdc35c8453089e 0x1d5439a871b0d92 0x15be30b83510ea6))) (q (q (w 0xf6c1f4869b0a45 0x1a6e38e83d28cc3 0xfa42918aa90ec5 0x20941a8869b07b6) (w 0x208440b856e8d37 0x20ac0f284290b72 0x1d34412838b03c6 0x174c37485968adf)) (q (w 0x207c4dc856f0a4a 0x130c262838b0d36 0x7940538951087e 0x206c3a6881d03c6) (w 0x15bc21e8a2c8adf 0x78c41581e51036 0x1e940aa881483c7 0x10ec34dc4c50adf)))) (q (q (q (w 0x20740f188190e62 0x79447e81e50e9a 0x2a44478851483c7 0x292425a41e589a6) (w 0xd441e946c98c2e 0x1c761a888c48def 0x5c1208aaf1589 0xe8c26280db0616)) (q (w 0x10f421f85e100e6 0x1f8c2e985cd0682 0x2b4239ac8191046 0x165441187350c32) (w 0x29c0f189830a5e 0x26e42b385f08e6b 0x1d3641588191526 0x28da3a9c0d7002d))) (q (q (w 0x20641d185d30dd2 0x16544c1834100e6 0x1ba60f180a70a5e 0x5c06d80d1150d) (w 0x1d3c397874d06be 0x24041a488c50d6a 0x1ad640c88230fc6 0x2a4c506875308c1)) (q (w 0x1ad42fd85f90abe 0x174c2e685d51032 0xd1c1dc83bd0fc6 0x208c39a881f0dd2) (w 0x1654039838b1032 0x29c0f189830a5e 0x17e6045818483c7 0x118c35c834907ad))))) (q (q (q (q (w 0x26bc3aa80f10e36 0xb9c19046b58c2e 0x20642e589fa8d73 0x20aa374c1e3014e) (w 0x209239ac6190e8a 0x1494515881b156a 0xd1c21b86e90b9e 0x1ba60f188191046)) (q (w 0x24da299c3310a65 0x3444d1474d842a 0x1d4e1958a3e8e9f 0xaba298c1bd0a61) (w 0x6dc0ff42af8376 0x1086197842083ff 0x14d22f3c5470bcd 0xcac1b24535837a))) (q (q (w 0xd86195836086cb 0x1092156c1bb0559 0x6e41204425865e 0x9160dc82448483) (w 0xe8a121c1b90485 0xcbc21143a3865a 0x109e19784268847 0xd8a101c1b70405)) (q (w 0x6ec15543638656 0x1d562a389328557 0x91a2f4c5470bd1 0xcb41d242478372) (w 0xe9e19683a6874b 0x15fa2bec5430af9 0x150c2c0457f8a86 0x16a62a285a88b03)))) (q (q (q (w 0x169a2d2c5450b49 0x6ec49e45a78a8a 0x23c60dc89dc8fc7 0xd5a47ec32b145d) (w 0xc941cc43578646 0x8ae0d8822a8733 0x177a2bac53b0ae9 0x6cc14b45df8a7e)) (q (w 0xa560d98294852f 0x1022206c3270819 0xc9c2054409864e 0x8a60d882288817) (w 0x79a0f4c1af03d1 0x6d429541e7835e 0x14a60da85288a57 0x26aa296c1b50a59))) (q (q (w 0x4445464933821e 0x24f627a8a64926f 0x89a4a8c1bd136d 0x13dc4b742278362) (w 0x268e1928a4e92df 0x2a0a4d5c50714bd 0xc9c36c49b789ea 0x239e27d88e68db3)) (q (w 0x29d20f2c4fb03c9 0x18a400149dd88e2 0x18ae31580028c53 0xa310c6210005) (w 0x189400146238c46 0x189632981be8007 0x6fa329c655037d 0x19640df46558cae))))))) (q (q (q (q (q (q (w 0x6fe32d81be8caf 0xcca32cc69d0665 0x1d6430b43338d42 0x18e638d86388c2f) (w 0x197a32dc73d0dd9 0x1cf4332465f8e7a 0x1a7639f86ae8ccb 0x194a310c73f0c41)) (q (w 0x1cfc32c46538e7e 0x188e39686228cb3 0x1a7a32ac72d0ca9 0x1c44001469f8e5a) (w 0x195e38886568007 0x1aa2199c7110665 0x1b8431446a18dc2 0x1a8e37086a28c53))) (q (q (w 0x19aa328c68b0ca1 0x1a2c315466b8d16 0x6de0db80168c57 0x5a0e2c1c5002d) (w 0x6b400b41bd837a 0x6e60dc8016835b 0x5a0ddc1bb002d 0x1ffc00b41c38386)) (q (w 0x1aa63e180168d17 0x5a357c805002d 0x1e8c00b46e1901a 0x1c4640880168ddb) (w 0x5a38dc809002d 0x240e940178ec2 0x3e00781d28013 0x74a009c01303a5)))) (q (q (q (w 0xca429541d38fde 0x14a619485288a57 0x14aa296c3290a59 0x14e4294452b8a72) (w 0x14b629c852c8a53 0x14c2396c86b1001 0x150429a473d8662 0x6f619881bc8a6b)) (q (w 0x1a2a0d6c7ed0359 0x21ac0e9468b90d2 0x1aa63e686a883a7 0x1b82357c86f0d5d) (w 0x1eb437646e190ee 0x1c4643d87108ddb 0x5a38dc8730e35 0x141455d40178ed2))) (q (q (w 0x1d6603789508e7f 0x2a220cac1951355 0x105437447618a0a 0x20640f183470822) (w 0x11ac35146e99046 0x1f0e22787a388e6 0x255429689610dde 0x208430c882b0e8a)) (q (w 0xfe42c185b9102e 0xd440f186e90752 0x1fbe4128a2b1036 0x1ffe1ed83f11199) (w 0x68c0ba82b301d9 0x12e429181430f4a 0x16541c583bd0772 0x13fc1a083f90b96))))) (q (q (q (q (w 0x201627487a49003 0x17cc307861114d5 0xd3423189670bee 0x173c29287450692) (w 0x1f8440b88211002 0x262447485690752 0x1ffc4aa88db1516 0x107427f8a9d1366)) (q (w 0x12445334745904a 0x236c3a2880188ce 0x13fc412856912aa 0x259c46389e08e8b) (w 0x1d142ea87550be6 0x15a44aa88db1002 0xd0441286191056 0x1ba40f184ff014e))) (q (q (w 0xf623a2c81d0fde 0x251c25c84550302 0x255454e898912c2 0x149439a47ef9516) (w 0x28e4514839b0b2a 0x10641cd881b0b2a 0x1ba40f180a70e8a 0xd1c20a83a28dd3)) (q (w 0x7f4155473580e6 0x6ec1af84208e8b 0xe40db480181be 0x904188855f01ba) (w 0x17a40e481cd0b02 0x186448088010b9e 0x206439a83410736 0x260c03981e31046)))) (q (q (q (w 0x1ba4053852f0b2a 0x1bde1c886f68dd3 0xb443f1473587b6 0x2a744a387348fc7) (w 0x202618c85f28e6b 0x23a44d9872f0b66 0x14043e2480d953a 0x17542b4859f101a)) (q (w 0x14c430c85cd1056 0x209c40e8819104a 0x1cd441348118dd2 0xd1c208881b0dd2) (w 0x1cd641288191046 0x16cc23a88ff1185 0x23a429189b31406 0x167c2b48735153a))) (q (q (w 0x206c51586191056 0x204421a84110866 0x1ba44138825103a 0x1cd640c8823068e) (w 0x1cd420a84dd14a5 0x1ba440c8823068e 0x204601582008e6b 0x231e00780090375)) (q (w 0x12e247fc4ff1039 0x262454549518722 0x28ae1c88a4a9357 0xc82516c36f12a5) (w 0x3645104a2f85e6 0x3741884a39800e 0x2926474868c947f 0x2a2c4c488d90969)))))) (q (q (q (q (q (w 0x293e55285b49497 0xb7a33dc6290cf5 0xb8c4f0896703aa 0xdbc1b485f70aa6) (w 0x37c31684210d4a 0x16c42d985cf0502 0x1cbc47c85d50bba 0x23a454e880d0e26)) (q (w 0x15a43f088171042 0x20ac568859f09fe 0x14c4411881d0c32 0x1ba441388251032) (w 0xda639a83a90682 0x25962fa896508a1 0x27863ff8a291549 0x1e8c52fc281037d))) (q (q (w 0x23a43898a030b66 0x280e3f088171042 0x2a542918467089d 0x28a41a889171406) (w 0x10642b4881b13c2 0x2b44415859f07f2 0xea41b484df0c32 0x14c441187350682)) (q (w 0x1ba441388251032 0x14c621a8a3486d3 0x1cd62e784370ba5 0xf644f0c98d0309) (w 0x29543858a9c9407 0x294c40e4a35904e 0x206451484ff0822 0x299e27387a494cb)))) (q (q (q (w 0x2a4c2ea85671019 0x206451a85250b9a 0x29d6413859f1056 0x204c2b382d50abd) (w 0xa440788981101a 0x149439a85cd0baa 0x29d42308967146a 0x20ac529881d0722)) (q (w 0xd1c533859f0c32 0x209c1b488191046 0x149451a4a838dd2 0xd243f787c4950f) (w 0x206c1c88a871202 0xfe420a8411103a 0x209c1b486191046 0xe4453a4a898dd2))) (q (q (w 0x294c541881d090e 0x1ba44138a671512 0x2064411834706d2 0x230c2da4a758c32) (w 0x20342b9862c9507 0x14ac2e686f10baa 0x16e43f088210a4a 0x29d45338a649513)) (q (w 0x206441183470dd2 0xf4c1a4890094cb 0x245c51a86bb0a4a 0xd2c4e84a759046) (w 0x15c44a94a8d86a6 0x2b3a551c5731523 0x14944804aa987f2 0x26f41e985870692))))) (q (q (q (q (w 0x230c2da8713130a 0x27c2556c3db07e2 0x1d8c46182f307d2 0x62c0d181a50f06) (w 0x201429189f18f4a 0x1864415859f155a 0x29941b488230722 0x2b1a402c6e9104e)) (q (w 0x37c2104aad8a4a 0x2ad60fe82de9567 0x247255dca490641 0x1494568890107f2) (w 0x2a541c88a55123b 0x206c54589170e0e 0x115c4804ac59046 0x208c51a85251512))) (q (q (w 0x20ac413859f0a92 0x186456288270722 0x119c532834106d2 0x20163748827100a) (w 0x158a544c62b0d85 0x2b161a4856703aa 0x16d2563c9190305 0x27841ea4ac987d2)) (q (w 0x288a4f0c08b07d2 0xe4453a4a238522 0x293e2cf8a4e94eb 0x209c1ed83f11186) (w 0x2532567ca650dd2 0x14942e58589044a 0xfe422783491202 0x2b4e2cf88230986)))) (q (q (q (w 0x2b4c1c5891d1469 0x2a2c383881b1046 0x24764138917152a 0x119c23a8ab90a45) (w 0xd041b4881b123a 0x2994402881d09be 0xda63748acf1056 0x130c568838b150d)) (q (w 0x1ba441183690832 0x201440e84df0682 0x11921b4c61914ca 0x23441b446e986be) (w 0x101e20389a286d3 0x201627f84b5096e 0xd1a48ec34907a5 0x299640c882314ce))) (q (q (w 0xf624b2c0fd12c9 0x240c1e94a67928e 0xa442e04ab98b62 0x2b3e5458a4b13ae) (w 0x3ec22886490641 0x1e0c3e2847505e6 0x62c0d281a31186 0x93438c8ab88c93)) (q (w 0xd444fd859d0b52 0x206441285330ad2 0x1bbc1a487c28e33 0x16f429285291202) (w 0x2a2c48b89d7152a 0x1d0454f47c38a92 0x208c38c88e90f86 0x160c25388171042))))))))) (q (q (q (q (q (q (q (q (w 0xda441485d70802 0x165238cc3db1056 0x1c642914a9f8b3a 0x19243d2471994ca) (w 0x20ac20087191573 0x117238cc3691052 0x24761fc84a9123a 0x27ec2d4824d1299)) (q (w 0x17042de82910a4a 0x17ca4a6c4a71032 0x18544b385a11546 0x25341fc891d08c2) (w 0x1cbc3a089d70d76 0x20844748a8b122e 0xd1c21487e1102e 0x20a42eb88191046))) (q (q (w 0x299429183db06d2 0x2a8e12685a8923b 0x247440d4ad38b36 0xc8248ec82b0e32) (w 0xfe423089671562 0x2a2c34689d7129a 0x24740c585d711d2 0x20a441587191036)) (q (w 0x2404412471986d2 0x2ac60788462923b 0x159c2b48a931049 0x29d44124ad5901a) (w 0x148c1ed880d0ad2 0xda441485d714ca 0x1c64413859f1056 0x1c64413859f13e2)))) (q (q (q (w 0x3f422847199056 0x2b5e01881b693e3 0x258c22880fb0f89 0xbcc2eb85f50e5e) (w 0x12643c184671056 0x1c64243881b0802 0x20a440c8823068e 0xbb44b2449986d2)) (q (w 0x25961a589a28e33 0x1a8c3804ad986a6 0x16f455685f08e03 0x23944df8a54955b) (w 0x266a4dfc5d70a4e 0x2b6e2308aaf01aa 0x208c1a483511239 0x2b762b784c6923b))) (q (q (w 0x149448e83d30716 0x1aec34d83f90b7a 0x175c4aa89170e4a 0xda441483db1056) (w 0x126440e8a650a46 0x354038899a923b 0x118455784c3098a 0x2ae2570c40f15bf)) (q (w 0x2474415869b07f2 0x208c1a38ae11036 0x126440e8a651032 0x2474219869a923b) (w 0x208c1a38499103a 0x28a224cca651032 0x28a234dc8ff15c2 0xd1c24c869b090e))))) (q (q (q (q (w 0x126653288191046 0x16c234dc5a112a5 0x186424c48ff8b3e 0xe2c0a184c6923b) (w 0xfe41c584c29453 0x258435d845507a6 0x1182532c955122e 0x18c42db4ab987f2)) (q (w 0x37c51c46318642 0x230c51787829473 0x28be0d2818b0346 0x50c571c2910621) (w 0x5cc06780ec95cb 0xcc2324ae782ee 0x1c9446d8aac95d3 0x1be640c86f912aa))) (q (q (w 0xd5a17ac2f50815 0x7542af4357803e 0x29be1f28a6e955b 0x1af2575c3f90965) (w 0x1a9c1ab4aed8d2e 0x142c32c83d507a6 0x82c2f946a788fa 0x1852577c5730b6e)) (q (w 0xf9450d4af18b3e 0xd241fc845c95e7 0x109257ac8c50966 0x2bde231845d01b2) (w 0x157257cc5250b7d 0x23cc50d4afb86b2 0xf541ab83d29437 0x249e1af892686af)))) (q (q (q (w 0x165257ec52f15a1 0x4542314aff8a5e 0xec41d683d29603 0x16400d862a9607) (w 0x1032582c3d707a6 0x2c1e2278453018e 0x31c2068b050d85 0xd2c584c44f08a6)) (q (w 0xe842634b0b87c2 0xcca587c153161b 0xfe436081e306ce 0x205c410844f160e) (w 0x10540f143339052 0x1b064118819068e 0x2be2161c2c30529 0x2a442f84af98522))) (q (q (w 0x255446d85d715de 0x17c2548ca9d1366 0x6fa588c5b10c1a 0x15c435187e11042) (w 0x136c26c8b110ae6 0x255446d88171042 0x26e41f28a9d1366 0x33420449b99056)) (q (w 0x2b6a204c5bf0b7a 0x13141d0839b11be 0x2c4641188190986 0x131c20d81531335) (w 0x44c2324b138986 0xf4c02c8398962b 0xef405b439987ae 0x1e0c0d088df162f)))))) (q (q (q (q (q (w 0x18ac23280f3005a 0x60c041809101e2 0xf8428786a5030a 0x2084411881907b6) (w 0x136426d87e1102e 0x1e0a287c0190f4a 0xf4c0c88349162a 0x6543b1850f0a2e)) (q (w 0x53c3e2899b15b6 0x13141c5814300e2 0x1e9426684190986 0x20a41f28a90832b) (w 0x208426d84d9032a 0x207441587e1102e 0x185c48389b911de 0x143e48b89430d76))) (q (q (w 0x48e2c781130245 0x2c4a2c7c1190dd1 0x2094353838b124e 0x11dc22288171042) (w 0x133423384810f06 0x28cc20d899a8d4f 0xe6c41188191622 0x44c58949278742)) (q (w 0xe641a48463124e 0x142c3538527104e 0x205c410869f0d62 0x12043c1847d08ee) (w 0x136c40e84cd08ce 0x1c9435d84090f4a 0x25d435f8955122e 0x205c41084db0bae)))) (q (q (q (w 0x11de23b847d088a 0x161a353c34908c5 0x26e21dac3b5075a 0x20ac28788ef08ee) (w 0x2b6e20c8ade88ef 0x119c56d84771051 0x207426689b90a1e 0x18b4381447791de)) (q (w 0x1c0e1cd86c08a1f 0x78a4dcc35908b9 0x2b7e4118afd067a 0x16fc20480cd1511) (w 0x11dc50d40cd8b7a 0x175c578447787ca 0x2c360ac8b0c9437 0x29c126833b0b51))) (q (q (w 0x2c462978aff0b36 0x2c4e263806f0b35 0xdec2af4b158742 0x1d5454d4b198aca) (w 0xee44fd4b1b8bd2 0x118a58ec52f15fe 0xd6c2314b1f86be 0x2c8e1ad83469643)) (q (w 0xb224a5c94b0305 0x5441894b258522 0xc82594c23f164f 0x3742114b2b8d1a) (w 0xe6c55e8b2d898e 0x148a597c34109be 0x1f0c23388250ffe 0x192454e89b30df2))))) (q (q (q (q (w 0x2084411891d0752 0x175c23b881f102e 0x207420085831056 0x1c944a646499036) (w 0x175c324833b12aa 0x20ac40d881d0802 0x1d0c41246498f4a 0x1d0e1fc8ad08df3)) (q (w 0x2b7c3e1c38b15d5 0x342104adf9622 0x14943a14aeb8746 0x2cc608389a28e87) (w 0x209c29a859f15a9 0x2b5641485d71032 0x100456784cd0c91 0x247456a8b2f103a))) (q (q (w 0x20a42eb88151036 0x192623b881f1056 0x127439cc7391489 0x111c1e94ad588ce) (w 0xff42618a910716 0x168429285bd07f2 0x230c41285b50aba 0xfcc1c08377119a)) (q (w 0x1f8440b882107b6 0x1c9440d8477103e 0x26cc48b86bb12aa 0x2a4641585d7153a) (w 0x2cce23a82f31489 0x1bcc56a8a910a45 0x20ac40d8b330f06 0x1e92548c477103e)))) (q (q (q (w 0x20a45488b3589c2 0x2a463248477103e 0x148c2cf83f31505 0x253426688270cc2) (w 0x2a4440e8401159e 0x2b5459987830de6 0x20a42eb86490676 0x206c23b881f1056)) (q (w 0x26cc4aa8725102a 0x196c2954649953a 0x209c1c88625146a 0x15a42b9882515be) (w 0x12743c182f30bee 0x20ac3f0882108ce 0x2a2c4c4895511b6 0x11dc40f83690b72))) (q (q (w 0x1bce2cf88268cc3 0x15724a6c8dd1049 0xe2c41288dd150e 0x15bc2fb84c70ad2) (w 0xde41c2878305e6 0x15be1b48467093a 0x20942da88dd0de5 0xe041bb88cd1186)) (q (w 0x1bce1b483db07e6 0xbcc33086111485 0x12742b78783103a 0x236c415852308ce) (w 0x11dc40f836912aa 0x28ac3a18a548adf 0x184654587070722 0x27ec330c2350b51))))))) (q (q (q (q (q (q (w 0x1be41d185250b36 0x18444138adf1652 0x13343d284e1103a 0x206c41588231032) (w 0xcec40a8a8b1312 0x207c3248369067a 0x28bc3d246f988ee 0x1bcc37c856f0e87)) (q (w 0x11dc40f882b0c92 0x2a744d986170d2e 0xe141c085228adf 0x166c33085948c93) (w 0xf7c2d085b08cc3 0x28be1cd8adc8df3 0xfe42ae85250b79 0xddc466845d104a))) (q (q (w 0x192429183db07e6 0x1d0c5178499142e 0x2a7434b87251366 0x208c40c861712aa) (w 0x175c23b881f0ade 0x1ce2324c82b1052 0xd5a39cc4670922 0x55435084c70716)) (q (w 0x15c41ed8815037e 0x148c3d285690ae6 0x1ce42cf8743101a 0x185c48b86970d76) (w 0x1f844108649104e 0x11dc40f856f088a 0x2cd441588290bae 0x2012324c477103e)))) (q (q (q (w 0x21c1ff84b10952 0xf5c1e985710b7a 0x16541a485b70a4a 0xedc57b87631186) (w 0x20841a083f10782 0xf6c40e88290fc2 0xcf41bb8af68d43 0x209453a88268ec7)) (q (w 0x1d8c48e87ff0d42 0x26cc3a1852307b6 0x1a5c39289890d76 0x2a2c48b8a9d0e72) (w 0x207c2b7861712aa 0x20ac41485d708ee 0x2bda350c649103a 0x27ea3b1c33d06b2))) (q (q (w 0x13a424c87630a66 0x185441387a50b3a 0x2a2c39c89711436 0x175c32486a1099a) (w 0x15bc41588191052 0x1bca24cc477103e 0x29243a14649954a 0x123441586490a46)) (q (w 0x207c2b7849906d2 0xd64550464988ee 0x10644608ad10692 0x123419e882b1046) (w 0xd6c4cd46a186d2 0x1bce2308463083a 0x17dc2f9860f14d5 0x2ca437c86f312ce))))) (q (q (q (q (w 0x2b7c41288150ad2 0x236c4c489b3104e 0x2a2c54e88e90c22 0x205c410882312aa) (w 0x13c426683670fc2 0x1a8440e833b067a 0x19241b4848d1056 0x11dc40f856f0932)) (q (w 0x12660788ab888ef 0x131a2b7c5290b79 0xa9416c4611874a 0x139427183468c93) (w 0x166c1e28aa289c7 0x23cc28a46a18b2a 0xe6435689748de7 0x11b41a883ad0e73))) (q (q (w 0x1d0e21783e50e3a 0x136c380c7010ae9 0x145c106837309b2 0x250c2d885b50a2a) (w 0x1ffe54e89171366 0x7fa402c9030b69 0x20562af855d0072 0xb8416f82b1055d)) (q (w 0x101408084549057 0x124c2448346919b 0x145c3a1851491e7 0xd4453283d702fa) (w 0x250c54e89470b06 0x187248ec3e5122e 0x204c4ba85c10526 0x145408c84790c1a)))) (q (q (q (w 0x106c091899b0a2e 0x1174231878307f2 0xd541a68091124e 0x64428b41238692) (w 0x64624b84670f06 0x166c2d1806f0481 0x111c2de49278b2a 0x196c35685290732)) (q (w 0x11a4236860d12ea 0x250c2d088e30a2a 0x245c3ff8725128e 0x65c1f28955153a) (w 0xd242bb855c8d5b 0xe2c1cd88c5068e 0x149406649678b2a 0x145426c860d12ce))) (q (q (w 0x250c2ce8091012e 0x1ffc35a8725128e 0x17ac4aa8a9d122e 0x2bea066c3e50a92) (w 0x46458f46b58aee 0x206457080cc92cf 0x1f8440b88211046 0x11dc40e87c51052)) (q (w 0x23ca066c81b103e 0x1ab440d80cd145e 0x20844118819032e 0x207c41485eb102e) (w 0x152440e85830f8a 0x11a428840cd88ee 0xde454946ad89b2 0x126c1a348238aba)))))) (q (q (q (q (q (w 0x208448e449b8942 0xf4a250c81d102e 0xe2c1d083d50246 0x48e3f088171042) (w 0x16c4352856d0c59 0x1f8440b882114e2 0x16740918594923b 0x145426c84db123a)) (q (w 0x251c4aa8725032e 0x245c4a18a9d1366 0xf940c883e51052 0x207c23b84a11036) (w 0x250c299881d0f8a 0x3360668825122e 0x48e21d83bf1195 0x245c4a181970a29))) (q (q (w 0x133440f83e50323 0x130a066c7c5019a 0x65c3ff44a1965a 0x15242f588171042) (w 0x232e10687008fff 0x28be2d885b506e6 0x1ffa524c14f0989 0x209c23b83e50b3e)) (q (w 0x1f84410862c8fff 0x13642ed861494cb 0x16c42b68a650d4a 0xf942cf838f14e2) (w 0x149c40b8821146a 0x209c47487410e26 0x207c41487ff104a 0xab2066c0cd0f8a)))) (q (q (q (w 0xe3e187831301b6 0x24404b862b0d65 0xd4446683d70732 0x28d633282288fff) (w 0xe542c48a658c4a 0x255439285bc94d7 0x2a0e045899894eb 0x23bc23b86190199)) (q (w 0xe2c54f40cd903e 0x2a4615182e0950f 0x12409f4a9f822e 0x11da551c3051543) (w 0x165a066c0cd0c32 0xffc2034ab98a4a 0x2ade2008ab6880f 0x2ada567c4d314dd))) (q (q (w 0x115c0f149ad935a 0x237429783791046 0x1c0c58848199032 0x107c2e947038aee) (w 0x261436b8af4956f 0x2ad60888ab495ab 0xb6256ec3bf068d 0xa941884adf83fa)) (q (w 0x119c567881e95c3 0x1aec0ca8a6e959f 0x23a448b86e30c66 0x2b3c40e8467103e) (w 0x14942ca4195819a 0x113c36588f90a9e 0xe6c57f882506a2 0x78c05386c107f2))))) (q (q (q (q (w 0xf9447f40a7903a 0x209c474871303c7 0x207c2b38385014e 0x206c0668acf08ce) (w 0x136458440a7832a 0x245c53786bb152a 0x205c360c3e506a2 0x119c40f85b90fc2)) (q (w 0x29c40c8825159e 0x29e0ca881b019a 0x1b2e2f182a10ba1 0x16d426d8b0b1195) (w 0x78c3608a6f0d5a 0x1c4c37183e50b3e 0x245c54a86bb11d2 0x206c05388271033))) (q (q (w 0x205c4108acf032a 0x3342dc85eb0fc2 0x29e233881f08ee 0x207a0cac8f90a9d) (w 0x2bcc40f48cb91de 0x2532477c8e90dc6 0x1b024a6c34906a2 0x209c38188250e86)) (q (w 0x1f8440b882103c6 0x23a4389881f0b72 0x2b6c40d89170d76 0x207423b88ef099a) (w 0x159c05380cd1196 0x1ac4236869e8d83 0x160c4a683990666 0xcce2dc88171042)))) (q (q (q (w 0x167c40c891d145d 0x20841f28333104e 0x16e42f587e1102e 0x2a5435d88e90e26) (w 0x207c26d84d9122e 0x23bc2668adb1036 0x334465881d08ee 0x2d2053c6c1014e)) (q (w 0x2acc2e740cd80f6 0x196c31243338b9a 0x29a381c52d0d83 0x902053c4770c32) (w 0x11c44f84477849a 0x1f8627184c68e87 0x18b2070c0e701c1 0x4240c340e78502))) (q (q (w 0x1a8c39485de902f 0x20661dc8a0e8e53 0x29fa40fc4310e51 0x45c230482182b2) (w 0x17842e64825883a 0x207e40f8614904f 0x232e20f81570995 0x128a477c41d08c1)) (q (w 0x1c82251c33b0682 0x19e414a47218772 0x253620f8a48923b 0x24024f8c4330849) (w 0x7fa517c55d070a 0x13bc2db4ab38422 0x2b6e2008450959f 0xc42579c401089d)))))))) (q (q (q (q (q (q (q (w 0x14942a84af5925e 0xf942db4afb83aa 0x1602585c9b31613 0x1a6a588c385043a) (w 0x14bc4804b2d8bba 0x17a40e685a89667 0xd406c81b6966b 0x2ce611c8312966f)) (q (w 0x20fa59dc1970f8d 0x2cf62ce859f0b32 0x118a59fc22504bd 0x8ec41f4b418922) (w 0x2d1617988429687 0x14525a3c23b062d 0x14bc2cd4b4989a6 0x2d362cf858a9697))) (q (q (w 0x2cf25a7c391096d 0x2cf6409859f1686 0x2d0e2b885730d35 0x18a25a8c5a10b69) (w 0xd1a5a9c145028e 0x1f9a5aac4e909ce 0x2d5e41d8013001e 0x99e01882671565)) (q (w 0x1732559c00916ad 0x9c25abc43d0866 0x8ec1894b59813e 0x2d762978b5696b7) (w 0x282a5afc5b90ea5 0x23c41394a0b8876 0x37426148f184e2 0xe442c64b61898e)))) (q (q (q (w 0x165c1dd83a296c7 0x2aca5b3c59b16cb 0xaa41884ab39076 0x2ec10d8a5696d3) (w 0x33c0bb4b6b816e 0x14bc56940cf82e6 0xe141a34ad395fe 0x208e2978b5d1046)) (q (w 0x2db615085e30b9d 0x29525b7c5ed0c29 0x36c1874aa99552 0x125c3c84b718626) (w 0x9ca5b9c2e712e6 0x7542b24b7583aa 0x1bd637a85bc96ef 0x2de622e8b3708c5))) (q (q (w 0x16f25bdc43b0989 0x16224ecc8e513b2 0x1c2c2d9855104b2 0x97a12cc9b311f2) (w 0x2dec1a34b7d8c6a 0x27c42314b7b9426 0x2e0606b81ba96ff 0x132c263843515b9)) (q (w 0x173415a82aa95bb 0xde41b14b838ba6 0x106c5c2c46508c2 0x2e2620c85d2970f) (w 0x10642e682b50ba5 0x2e2c15585d29717 0x7e416f4b8d8832 0x2e461888848971f))))) (q (q (q (q (w 0x2e4e0dc81b704e5 0x15742b2821703fd 0x2e5e0cd878e972b 0x16525b9cb73106d) (w 0x155223bc59b08ee 0xd641a34b998692 0x2e760ea8a509737 0x18925cfc5270b79)) (q (w 0x275c2e04ba18cca 0x2e9631a825c9747 0x182a35cc27d0d71 0x1a84263457f8afe) (w 0x1a9e23386a6974f 0x2ea601880330ac9 0x187a5d5c5d70be5 0xd645bd4bad8522))) (q (q (w 0x2dee4be846508c2 0x15925d7c35908c5 0x10d42634bb1806e 0x108a5d9c6e70846) (w 0x77c44f4bb5886a 0x2ee606c85d0976f 0x166a5ddc5270b7d 0x1d7a5dec5970776)) (q (w 0x29a5dfc08d0136 0xd441eb4bc191a2 0x2f161f485b69787 0x20da5e3c09b135d) (w 0xfa43b74bb7976e 0x2f2e08484509793 0x2f361cd84df098d 0xe8a5e7c0f91331)))) (q (q (q (w 0x29343e94bd180e2 0x2f4e1f283d4949b 0x2ef42cd84c117a1 0x18bc35b4bd18616) (w 0x17345e883128c5f 0x201446246b78b9e 0x166c2cb838b0b3a 0x18a4334480587ca)) (q (w 0x243704bd18452 0x1faa5eac8b1001e 0x2f5e428800f0012 0x240dc81b704d5) (w 0x2825ecc1d3001e 0x1a456b4bdb80d2 0x2f5a56bc26f04d6 0x2dc456b4bd78026))) (q (q (w 0x2f660098bd897bb 0x8b45eecbdd0625 0x1f343eb8bd917bf 0x2f8e1a887d897c3) (w 0x2f9625e84350849 0x1f5c004800f0d51 0x1d7a5f3c7d70026 0x4441704be987d2)) (q (w 0x1cd43aa4beb83ee 0xb3c1834bed8b9e 0xd825f7c2130562 0x14bc2b24bf19632) (w 0x2fd6297855e97e7 0x15925fbc0dd0ba1 0x10d42104bf98692 0x132c50983a497f7)))))) (q (q (q (q (q (w 0x11e023813897fb 0x2ffe139823111e1 0x9ca600c2b1061d 0x12043bd4c0383ee) (w 0xac417044818f7e 0x301e378852a980b 0xe441e94c098c5a 0x30361c883d49817)) (q (w 0x2ff2607c41d1709 0x299c36d4c118836 0xb82533c4b30692 0x134c3d84c1383ee) (w 0x305e293883c982b 0x2d405e83c30101 0xe4c1c686d89833 0x2d9e11d8b66871b))) (q (q (w 0x306e19d833d09e1 0x132a60ecc150f65 0x2da260fc1571596 0x167c3ed4bf797ee) (w 0x1184557811a9843 0x2ea40fd82709847 0x309e0f68b58984b 0x8b411c81b917ce)) (q (w 0x2740db4c298f9a 0x30a4137826b013e 0xfcc1a34c298f9a 0xd41384c2b87e2) (w 0x9345f34c2d805e 0x71c0e68be0985f 0xec45164be184a2 0x16cc30a85b10416)))) (q (q (q (w 0x165c03985948417 0x9c40358244945b 0x30c62b485b2848b 0x12c09c4c3384fa) (w 0xb0e06282c2986b 0xe4448b86bb07a9 0x1c40ad4c3789fe 0x30ee1d889529873)) (q (w 0x30f654587070b11 0x131261fc3910fa1 0x1bd42a74c4182aa 0x2bdc00383628deb) (w 0x167c5534c43884a 0x31161c28580954f 0x1f42304c609043e 0xde446e4c4789a6))) (q (q (w 0x15e42af4c49870a 0x31360ba879e9897 0xb7a627c5811029 0x20045684c51843e) (w 0xd1a629c3a30682 0x1f5c3e6839b146e 0xc2c1ae8c530a5e 0x1f5c3e687c9125e)) (q (w 0x1082629c0730a5e 0x1aa262ac361000e 0x315262bc35f083a 0x1aa262cc3470736) (w 0xcec1ae89fb083e 0x174c39a8c5718b2 0x1f342c8807318a6 0x1aa24fdc52f0fae))))) (q (q (q (q (w 0x2bae575841f0742 0x2012629c67304c1 0x2b4262dc7d304fa 0xcf41ac835d15d6) (w 0x14bc4fd8bbd0fae 0x35c5bd836098bb 0x16025bdc00701b6 0xd7c2d48a93038e)) (q (w 0xe8420a8b7b0d52 0x31741a387350b2e 0x1f343eb89fb177a 0x110c6264b7b8a5e) (w 0x1c41b084110b9a 0x2dec1d1800500ce 0x2ef462e83470a62 0x14bc3eb87cd13f6))) (q (q (w 0x2dee1a08ad293f7 0xa74626cbed05b5 0x31760e48581102a 0x7cc628cc510abd) (w 0x17a45f385cf0556 0x2dec568845b18ba 0x3411e823f06c2 0x2bfc12687d7000a)) (q (w 0x317629789fb0b36 0x1f5c62b8b7b15a1 0x2b4262fc9fb0a5e 0x317c5bd852f18aa) (w 0x2dee4fd87d718ba 0x1a7a62ec3410b51 0x113c358846b08e6 0x1c4c4c289630732)))) (q (q (q (w 0x2e43af83e90b62 0x1604568821d07f2 0xd1c1d483c90782 0x159c5d4802d18ba) (w 0x1f3c4ad8a9306c2 0x1f543e587d70f9a 0x16743ef83490b06 0x27ec2cd8aff049a)) (q (w 0x1ac65bd84a70a5e 0x1ac4502806f18bd 0x14bc4fd859b16f6 0x2efc13a80b88d63) (w 0xf5a5bdc26304ba 0x2e43af8bbf07d2 0x1f143388b7a98bb 0x8944f3823d00ca))) (q (q (w 0xdf41bb89fb0b36 0x2c640ea835912b6 0x2b424fdc52f0d62 0xb6c3e34c5f883e) (w 0x4f43be84750e32 0xfe406f8b3701a6 0xccc2ea8ad10eaa 0x256c4fd86a918be)) (q (w 0xd741be8b190f9e 0x1ac419e837906b2 0x14bc3eb87cd0fbe 0xd745758ad28d63) (w 0x1c6635885e10676 0x2ef457f8579185d 0x1c641a38c591526 0x14bc3eb87cd18ae))))))) (q (q (q (q (q (q (w 0x1c6635885e30bc2 0xe40f78a990481 0x1f345f385790abe 0xaaa4fdc6b10a5e) (w 0x8d43e44c2f85be 0x1f341a38bbd13f6 0x1ac42f185e10fae 0x1f224fdc52f0ba6)) (q (w 0x174c4fd835d125e 0x1c6629787cd0e32 0x4f454a87430ef9 0x186430189170fa6) (w 0xa7415882b30f8e 0x14bc2e683f90b9e 0x27ee30282de8e87 0x17342e780df0556))) (q (q (w 0x1ada62cc52f1526 0x1d0c5f38c59046a 0xb401b8a930af2 0x256c354835d0072) (w 0x173c62b80df0f9e 0x14bc3e687190b9a 0x186462d46b78d62 0x279c1a4826f0f8a)) (q (w 0x1adc11b859704a2 0x1f2238cc52f0d62 0x28b42d48bbd1532 0x1429787cd0e32) (w 0x19cc5bd47198d6e 0x1f14108821518ba 0x8f40328be71376 0x1d0e0ea8225049a)))) (q (q (q (w 0x2ef41a3835915d5 0x143eb87cd0b36 0x1c6439a85d30d6e 0x18644e049bb8a5e) (w 0x279c1a487431533 0x15e42af807315fe 0x1adc4dd823717ce 0x1ac438c85cf0bc6)) (q (w 0xcec56946b18a5e 0x173c2f186b78b02 0x8dc5ca8be7053a 0x85c0028073047a) (w 0x1ac446e852f0aca 0x37c0fd86a88e33 0x2db42e685cf0482 0x7ec12047438bc6))) (q (q (w 0x173c06f82a10d52 0x1d0c35b49bb8b9a 0x85c126859117ce 0x1ac446e852f0aca) (w 0x3d431346b78e32 0x97416582c704f2 0x17cc39d86350d0e 0x7ec3e387c505da)) (q (w 0x7543ea87c103fa 0x1df207ac7df044a 0xac51780f5027a 0x23742b385b9172a) (w 0x2cdc16d82bb0baa 0x1f343eb85e515a2 0x1d0c4dd82b50572 0x1ac42b28719039a))))) (q (q (q (q (w 0x2e5207ac91f0a5e 0x17a4003860105b6 0x8c421b85c90842 0x237410b80f517ce) (w 0x14bc3588565166e 0x1aa213cc7cd0e32 0x180606f85e58e8a 0xd1c1cd8b7904f1)) (q (w 0x1cd42f485770bfe 0x1f5c3e686010b9e 0x8d435b8aff0e32 0x159410b80f517ce) (w 0x9e635888dd0a5e 0x179400382a71729 0x9e42e945e58aca 0x2f9c11882350bca))) (q (q (w 0x159410b871901ea 0x3d635888dd0a5e 0x7340fc8be10555 0x2efc13f89c284f3) (w 0x17944f380b90ebe 0x15940ea88dd0ace 0x3d42cb859d0d62 0x2e822f2c7c50a5e)) (q (w 0xb1c02b822b05d6 0x18d4343825d04c2 0x1d7c13f85b30e3e 0x1f1c5ca8ba90172) (w 0x9e43e285e5054a 0xe1c2f485cf0522 0x1f7c2c0833d0702 0x159c2c187d50f82)))) (q (q (q (w 0x23742b2821703aa 0x9440e6859d0d62 0x165c5de85a904a6 0x293213cc52f01ea) (w 0xfe42cd838b0c32 0x17842e684150fa2 0x1ac446e8577068e 0x1f5c29780f5177a)) (q (w 0x2cca13cc2790f9a 0xd1a2f2c33d0bc2 0x17342f28ad10aee 0x23743eb87cd01be) (w 0x14bc07a8bbd0d62 0x15dc59a427984f2 0x9e42e78735068e 0x237407a8597177a))) (q (q (w 0x1f5c3e6852f0d62 0x66c1738aba81eb 0x149c47d8a9c84f3 0x210c23a87848bcb) (w 0x18061c085808bff 0x1ac623784750f21 0x1ac43ce84711149 0x154e1a885528d63)) (q (w 0x1ade19e834107ed 0x118238cc97b1281 0xdec398474381ba 0x1ac135474588ba) (w 0xb6406b82ae8f8b 0xd8c23148fb85be 0x114089813e923f 0x1f163e28270808b)))))) (q (w 0x9c24ddc0f50fb9 0x2e024e1c21d042e 0x293618883130472 0x2bae26684c51839) (w 0x14ec191834b0e01 0xe03 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(34,65289927187896921448718471),(35,65289410570967669760229511),(83,11677712430),(102,53199119357155448965939336),(103,990879889489027212),(112,64383048328715367900954771),(115,224856839168034),(122,133606435250206),(145,1026942225639678146),(175,119859250954395),(176,107214867234971),(200,436900847076114463),(202,1914087023150121030),(214,80273610948643),(219,873790146729820294),(220,873792345753075846),(221,873796743799586950),(222,124804368777350),(223,222108060024866),(224,873791246241448070),(225,873793445264703622),(226,873797843311214726),(233,107214464712872),(241,202317321011297),(242,436899197002973215),(243,10847144907794660253702),(244,10847144912192706764806),(255,819750800968704134),(256,1035923583082487942),(257,1035927981128999046),(261,517290344560659511102323449399971143950370),(275,264949393987743655112111964166),(276,163830319898634),(277,163834346430474),(279,792729753295634571),(288,837765199746654346),(289,1053937981860438154),(290,70729023428980979902275750),(291,1053944579064422538),(300,128452353312716612721983535),(307,100067437764751),(316,436900844592824345),(325,11879694480),(326,31435871654542306642804758),(330,168228903346194),(331,168232929878034),(341,837769598330101906),(342,1089971177462849682),(343,1089973376486105234),(353,168229104672791),(363,828762947891413043),(378,2312442308819152052944432278290450),(409,9003105606939157643476),(427,827042477460491792596444201032),(432,117661167575174),(433,126457260597382),(434,126458200121478),(436,1094498417932353582),(447,118211527385238),(454,247615514129579596624601300998),(455,1089973926376145066),(460,827043686533885362014318592070),(465,119860459298954),(466,128656552321162),(467,128657491845258),(474,1630361895557636173),(515,284756435538809090376894529542),(516,916177787583101432530488442964),(517,12470512451469814947858),(518,12470512453668838203410),(528,981902380739747986),(529,1089988771796639890),(530,1089990970819895442),(531,1089990970954113170),(559,118761685803158),(571,8670987639222433071242),(576,1116978479696191577),(588,118761684885527),(589,9187505488733100589209),(592,8929215044004330766538),(593,1117015867454570701),(625,8412710713539151020189),(630,123160135155868),(631,3023201),(647,198468560027682),(660,194620672491619),(661,194621209362531),(662,194621209395299),(664,133605831188693),(665,16242229475),(666,133056612294850),(681,1612345848116207654),(695,111838699131638170830815314),(698,13282196222757367775272),(702,136355080093864),(703,75264635318065311360942248),(704,136355079848104),(711,1040449725516931207),(722,15906717900),(723,15906717868),(724,15906472108),(748,13872496542212319518776),(751,1675405039932162132),(754,4243233078744483151910),(755,134706416484532),(756,136355885252788),(764,10551960966121102983185),(767,9150404799260976144438),(768,136355079921832),(772,15638143161),(776,8634067138824306376842),(779,3539038),(782,14351864145614343323654),(783,1666398390298755122),(784,14499438098204019736582),(785,14647012050793696149510),(786,213311967002658),(787,4206308036808745959442),(788,14942159955973048975366),(789,15089733908562725388294),(790,224856839094306),(791,1508763056686546982),(792,468418345470132256),(793,3514655),(794,3547439),(795,1860050425496748114),(796,3481873),(797,3023121),(800,3383583),(801,2842911),(802,1292563883072307222),(804,1094477526137757862),(805,1612355193965133894),(808,3350817),(809,216060746072098),(810,218259769327650),(811,220458792583202),(812,14499591248083033849922),(813,3187043),(814,16309330098),(815,3186983),(816,1058470170937868475),(817,11437373169657520209951),(818,3186987),(821,3350827),(822,3383599),(824,2482270),(825,2744623),(826,1117010367546572857),(827,3186995),(829,11326598117525976858630),(830,3383607),(831,35063091961344752762634262),(832,2548015),(833,1914089222441615402),(835,3547447),(837,80273610948709),(843,3547457),(844,544992735825428536),(845,32946918311655342468300834),(846,3219787),(847,14647165200672710262850),(848,129207784677578),(849,14942313105852063088706),(850,15052993570294320398402),(851,118207567044679),(852,80273610948638),(854,12986944728738264948816),(855,1035908187906162790),(856,1117015863091470423),(858,1121523315976626377),(859,14295900304),(860,1441182120482701337),(861,3514703),(863,3187027),(864,195170025144354),(866,824256049930616982),(867,544999333499224152),(868,423388948615282714),(869,1121529911972421813),(870,950360688727310483),(875,3383643),(876,2028466291749516060052333485178886),(878,3514715),(880,1089951383434608754),(882,1044962122311196807),(883,986403780672577675),(884,1040449725516660871),(886,85771705991302),(889,436900847076114464),(890,35063091988392191936053318),(891,100949254004975754705297488),(892,24696913997),(896,297137347494783800380544835624),(897,4206335085348504535074),(898,2974017),(899,3416427),(901,3481963),(904,1116972981198831736),(908,6752183951195412414550),(909,1053922586415644778),(910,1504258906900848714),(912,8412710709141305884866),(913,1117021357562339383),(914,3449203),(916,297140974715023048832254017602),(918,125903880405126),(920,8486475169637500256450),(921,3088753),(922,133605831123122),(924,454634856505791657618867499522093308493890),(926,15705358563),(927,10551929453568162258970),(929,972895727415115923),(930,8597218685024632193218),(934,109962371203209),(935,116560246309013),(936,63778922938460),(937,133056142303399),(938,136355885252793),(939,1099011913835536565),(940,8929287106547042967691),(944,396364600662482975),(945,8929264583050610270409),(960,684627416971264024),(977,122408203798455938494070850),(993,12766097270135124099163),(994,96768768655499),(1008,68916852301775236653883546),(1009,837771247530205330),(1011,819735405792378934),(1013,102264380407942),(1015,28413114460223453268590623),(1017,963869287847886934),(1019,981864992377716826),(1021,1008886590141939808),(1023,31243321878943707634565192200279116969665020313631),(1024,571994192429384540482069487754),(1026,8670987621624273485872),(1028,1693419988130267185),(1030,544999333834850398),(1032,1035923583082487945),(1034,8560329705972183711912),(1035,86441664482175249685929998),(1036,8412710712439840768194),(1039,63140763971218915807341201539184787522),(1040,8966176086144348250251),(1041,601709892008019875145216262338),(1042,1094493471136735379),(1043,1121529913046376658),(1045,8929061901822569136274),(1120,1094495120471548102),(1121,11678122033),(1122,183624952004678),(1123,68915929865480813025755282),(1124,196819561537571),(1125,1094495119531794579),(1126,103367400751573946060759059),(1127,3383655),(1128,11677720622),(1129,1117019166458323040),(1130,136351858475181),(1131,157783677075488),(1132,12550815771),(1133,3449209),(1134,1094503917638443206),(1135,8412692696941886718105),(1136,3088687),(1137,1585320401054597151),(1138,1693419988130259032),(1139,29319698112917294823981078),(1140,3383390),(1141,36573843362457421347078166),(1142,614085967264501865862003212471),(1143,1094493471136465043),(1144,8633913992245169733770),(1145,9187505488733838868674),(1146,436900846807679008),(1147,69521536631065378811347138),(1148,3481959),(1149,8929061902373466046630),(1150,119311374540934),(1151,202317321011280),(1152,9150625517433353994438),(1153,3023183),(1154,1094475876802961555),(1155,3547423),(1156,1058448728514674830),(1157,11142297321521979711530),(1158,12550619179),(1159,1094477526137757846),(1160,3984857034282886316046),(1161,133603213631658),(1162,175925618925600),(1163,3506270),(1164,2351198),(1165,2482463),(1166,219905949851666),(1167,8486475169636828758150),(1168,129204092256286),(1169,108205613165563492789141574),(1170,15839617219),(1171,71032730754029767500349595),(1172,123154966257695),(1173,13577348622738778431536),(1174,1044962120431952007),(1175,8965991420966902775942),(1176,1396182408629731366),(1177,118211795427475),(1178,1657391190573965353),(1179,100616656593031),(1180,3023207),(1181,91583030719784140222488590),(1182,1558298803491651610),(1183,1044962122311065775),(1184,963850593868234838),(1185,3514721),(1186,2892097),(1187,3481935),(1188,3449143),(1189,240188780772685932243049463830),(1190,1094495670428213395),(1191,86322065752154),(1192,12765628835850292445210),(1193,30226244885683271100596258),(1194,3440734),(1195,14631485535),(1196,3481903),(1197,1753183),(1198,64080595611984007657504902),(1199,14765744323),(1200,3449175),(1201,3383639),(1202,2028466291749552949036331521163270),(1203,1040450275608289415),(1204,423364756406321166),(1205,1040432131183337622),(1206,9150593984536427307062),(1207,29319698144468883111936022),(1208,3416445),(1209,1117015865104793657),(1210,14315123807345938333762),(1211,12550815883),(1212,986407080079573139),(1213,7932924192900087103622),(1214,14430003350),(1215,1062978718233223343),(1216,423369154989801494),(1217,1094504467595583658),(1218,3383631),(1219,2892111),(1220,3416411),(1221,1044962120432017583),(1222,2744607),(1223,1040432130981970062),(1224,8929260079443331440723),(1225,15503745190),(1226,1612355193964904486),(1227,16643981407),(1228,28411823012470417455759374),(1229,783706608773414958),(1230,1053905541636317214),(1231,1089999759597133854),(1232,8634085096041432768608),(1233,247615514018863101733507317766),(1234,16309330130),(1235,842269899086741643),(1236,232747236229651964539936358414),(1237,2842718),(1238,4243215059397970165847),(1239,423355959239426062),(1240,842274297670213779),(1241,3481969),(1242,233653200879664),(1243,53332421574688),(1244,1040450275608510665),(1245,129208119345182),(1246,3383659),(1247,4464630038625644118090),(1248,1835103),(1249,128104850071694),(1250,6494024117452704669832),(1251,3383667),(1252,3039553),(1253,65289669010057027776749704),(1254,102816753819802),(1255,1400645325454360590),(1256,2028448957264014187361744988487686),(1257,30225580640746137029001222),(1258,136347294523422),(1259,3416435),(1260,36574286205938221724663890),(1261,1612380482732572742),(1262,29319919505397767626743833),(1263,136349642858551),(1264,3468321169824087752721),(1265,13208332681418425950255),(1266,129207784136843),(1267,129207784038539),(1268,1441218404903419936),(1269,1693419987257720888),(1270,184175177629744),(1271,96218408665131),(1272,1089990971155439762),(1273,136352528539703),(1274,990912328639144083),(1275,96218677321870),(1276,14698438810),(1277,1121524412602171542),(1278,1693481561116835896),(1279,7416487435123968778406),(1280,102816283836459),(1281,28412487194336262801801230),(1282,1094495120404332698),(1283,202317320814640),(1284,3449191),(1285,68917073748282960992862402),(1286,118211594215559),(1287,8412710712439907877058),(1288,118211594494102),(1289,120410617782426),(1290,99517681959056),(1291,8412728726839155589314),(1292,8412728729038447247554),(1293,1711434386572664924),(1294,13872496542762007986201),(1295,69519986937908557633470598),(1296,8486326530506415587462),(1297,134156726853683),(1298,1094477526070509718),(1299,1094477526070542490),(1300,120960976511003),(1301,481936843349909586),(1302,129758144512139),(1303,9150625517433354133702),(1304,1094495120471548054),(1305,68916704736828746720551047),(1306,213858098962442),(1307,1094498968963555482),(1308,1035943925054292115),(1309,8154384215269987958920),(1310,1094498968359362743),(1311,116011027546259),(1312,828762948898046099),(1313,544999332895195192),(1314,544998783139381304),(1315,436900847076180000),(1316,990912328638898323),(1317,6899883975984265519186),(1318,7158178969947227742342),(1319,58830180974640),(1320,127007620407462),(1321,8634067138824709439682),(1322,199018786078794),(1323,109412682498185),(1324,1049465172316979367),(1325,8412728726838417309849),(1326,134702725243050),(1327,222108060098594),(1328,68916704768357243251392650),(1329,515043509127709532471063355532),(1330,3689556003966953996298),(1331,60147527928094857838018574),(1332,202318260568105),(1333,7342499703912845800508353765769250),(1334,1099011914909311159),(1335,53332622934104),(1336,1657384043413250121),(1337,202317388062768),(1338,522480785271013458),(1339,1585320401457348640),(1340,118211594469465),(1341,133604756594739),(1342,202317388120161),(1343,8966176068551893532811),(1344,12986944728738331959328),(1345,28411823012470417455759377),(1346,62870046267194771252543623),(1347,129207783759947),(1348,12507189738243388162054),(1349,3407966),(1350,2028456387322249135360833805762570),(1351,4464535452035131523097),(1352,842273746773524627),(1353,8560329705974331408578),(1354,3514711),(1355,109413756493959),(1356,2039903),(1357,8486331036855292018862),(1358,3473502),(1359,968376736504135827),(1360,65288783422205408773849233),(1361,75263602025646816876478609),(1362,3022942),(1363,58830852178000),(1364,13356541721272637874250),(1365,8486331036855090659496),(1366,127558852821031),(1367,118761685926023),(1368,118761685827607),(1369,819754099772031030),(1370,1040432681274515591),(1371,1094498968963268755),(1372,129758144053347),(1373,51680804995104),(1374,1058469622188753101),(1375,1044962122311065769),(1376,1121523315976364201),(1377,1121529913046130869),(1378,127000640020519),(1379,423355959239458838),(1380,202317387661329),(1381,116011027349651),(1382,14161502355),(1383,194070782279728),(1384,9150679560628882538706),(1385,1094503917571113162),(1386,1022603762376520149584294142026),(1387,7158129430352400441490),(1388,247615514129584100224161562642),(1389,103367400751576146292432918),(1390,68916852333301533960061082),(1391,1040432681274720391),(1392,133603213631642),(1393,12550619187),(1394,12549775387),(1395,66498742309027761852973196),(1396,968389378673074311),(1397,1008921775722152029),(1398,2744641),(1399,13873608934620693921833),(1400,208914994782300),(1401,103367400751576146292432966),(1402,8965991420965225054342),(1403,8929206035155875692742),(1404,1666456668710273139),(1405,1612413472376422503),(1406,74962366992199753001500882),(1407,1094504467595583690),(1408,972895730301067417),(1409,1504253958830006342),(1410,8296332500252484392701897606357010),(1411,6937420966373282454330931436748870),(1412,202317119627312),(1413,233653201018928),(1414,1058466873409495179),(1415,1058466873409249419),(1416,136355079987377),(1417,8670987649120252543115),(1418,1058470172011749515),(1419,62871706699349633019265160),(1420,127008761258150),(1421,74962440756647601322213550),(1422,73450951463264434129682626),(1423,1040450275608019079),(1424,972895730502123655),(1425,68916704772860842610278535),(1426,1396214294534086678),(1427,102815746990219),(1428,129205166907531),(1429,226503153811488),(1430,299616854609126362047215632418),(1431,8929282601297611768013),(1432,16617195862012337758510131421869432850),(1433,74962366992199753001402566),(1434,1117027413668823244),(1435,950366185211486346),(1436,102816082509963),(1437,100062068129825),(1438,7453326878971850571822),(1439,1360181098931675150),(1440,1013428126947156118),(1441,36574027906483543310090274),(1442,1116992766971658265),(1443,1058448728716075162),(1444,12986944728738533343264),(1445,1094503917571096746),(1446,199018785882154),(1447,12765628835850359627802),(1448,202315508850736),(1449,122407096840658888262115334),(1450,8412728729037172129949),(1451,133605831155925),(1452,792729752825897095),(1453,129205167055002),(1454,1094503917571219669),(1455,124807925784691),(1456,120960977551507),(1457,1630361895557619754),(1458,8670987648019666911370),(1459,8670987648018593210506),(1460,133603213394067),(1461,62871485144761566481203340),(1462,1121529913046163637),(1463,14020070490954846142553),(1464,12550750355),(1465,8265118744350733107257),(1466,96218677100583),(1467,127008761233447),(1468,7969961822627082592394),(1470,1950085030084952078),(1471,73148055835491134084399250),(1472,873796744135131270),(1473,8966135548799832473746),(1474,1035946125889290374),(1475,8486488680432355401862),(1476,1094498968963571890),(1477,1094498968963571893),(1478,73450582456316567458594962),(1479,1040432681274695830),(1480,117659690811478),(1481,7158124910807975280774),(1482,8523413684433464967302),(1483,981868288160776225),(1484,1612398074918617126),(1485,69823878766432928203858114),(1486,127007620407335),(1487,13651113095330943262802),(1488,164383699566626),(1489,1878064824006098994),(1490,1950085030084952102),(1491,1058470171944501402),(1492,127008760782983),(1493,1693419988063158328),(1494,1666430276538884178),(1495,1040450275608436886),(1496,1040455769877831815),(1497,599229175598864247485581377675),(1498,1089992620221554834),(1499,8486511180284925698087),(1500,1099011911687790739),(1501,13651113095330943262770),(1502,129207784546474),(1503,9664061455),(1504,1425454),(1505,12322888963682485272590),(1506,202317119225873),(1507,423364205643816982),(1508,123154966773841),(1509,103366625961301253300871199),(1510,1058469622188712090),(1511,232749654376484134973912326158),(1512,19948973317769639544045574),(1513,1504255608164532238),(1514,8929034874177625145458),(1515,1026922981702860968),(1516,8412526042313250930856),(1517,85221816000646),(1518,873801143859667114),(1519,873801143859667117),(1521,126449676247070),(1522,1089992620019769490),(1523,98967590600734),(1524,9664339998),(1525,824256600088977543),(1526,1117026313418776754),(1527,136351858450599),(1528,8523413693230698774662),(1529,1094503917571063974),(1530,1094503917638443174),(1531,1099011912291991699),(1532,127008760971335),(1533,995415378779332754),(1534,1053962723422060682),(1535,6862977020473640075402),(1536,102816753819818),(1537,824254950485901447),(1538,833266548525547670),(1539,224308023312483),(1540,4206317070949995053090),(1541,12322906978081263190086),(1542,12322906978081263190030),(1543,8966153565944704819334),(1544,8634062633022300250250),(1545,824256600088952967),(1546,119857237205085),(1547,8486321992267675230262),(1548,435806883542358030672054009992),(1549,121510666248348),(1550,123159933321309),(1551,120410080764051),(1552,15704367134),(1553,7969961829223346929810),(1554,1040455770549117063),(1555,792729753027223687),(1556,56523923687580200839815198),(1557,8412728724089973784721),(1558,96768768532615),(1559,56221839824645732097507474),(1560,1657391190574424112),(1561,1657391190574424111),(1562,65289410570967669760229521),(1563,58829979648014),(1564,914332989407846546),(1565,247616118481799930648006557730),(1566,486447590205538346),(1567,119853948690462),(1568,990912328639144093),(1569,599232500292505206097327055048),(1570,136355079987368),(1571,119853277749278),(1572,1094503917571219657),(1573,1121523315976249510),(1574,9150679559526484951190),(1575,74961924229792541808378024),(1576,8523413676186255278230),(1577,1508732266602610702),(1578,8043744303020015943879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575824,get4 s2575824 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575824 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a43af819d0fa5 0x2dee1de81729253 0x5025f0c0670101 0x26c0c34c5781d2) (w 0x126c1818c5698b3 0x282e2468a0a98af 0x2cda29ac3310a69 0x3745f24b37865e)) (q (w 0x29662a18a5897cb 0x1c8240cc32d1031 0x4c4634721865e 0x2f2e2828bca918f) (w 0x304a56dc4fd15b5 0x15043ac4c138232 0x200619788008eb3 0x17e237bc4ff0ded))) (q (q (w 0x13dc35645f98a0e 0x233628288cc8d5b 0x245a282c505102d 0x2c519481789f6) (w 0x316e4af8a529467 0x2772568c9a515a1 0xc9c17a44f789ee 0x1ca629f872885eb)) (q (w 0x2b724d6c4ff1359 0x6c45e849dd93f2 0x1c061a8870095bb 0x27825e8c1d118ad) (w 0x14f434d49e18a0e 0x2d0e29d8b428d37 0x1fba596c53d1659 0x141c3ff47ef8a0e)))) (q (q (q (w 0x165c03983a28fff 0x74c4634c578b2a 0x2bce27e8af2918f 0x29da5e9c4f917a5) (w 0xaa45fb4a7789f2 0x29be27c8a6e97ef 0x2f5a515c4ff1455 0x17a42e74bd790a2)) (q (w 0xbc5744c5d8e6a 0x317e0fb882a95d3 0xd82630c4cd0989 0x1b9646e852f0dca) (w 0x9c2631c5270aa1 0x14b2632c08303aa 0xedc1d14c678de2 0x31ae2a28c5698d3))) (q (q (w 0x1602636c06f15ad 0x2652637c55f1632 0x1cc1204c7186a2 0x15d2120c5970b2a) (w 0xd242b1450f8a1e 0x31d601b8b8098e7 0x31de2cb8bbd0b51 0x31e645b8569117d)) (q (w 0x31ee45a85691179 0x1c4263ec0131725 0x22cc004800f0026 0x2fc65f8856498ff) (w 0x320629a85cb0995 0x572641c5d71111 0x3541884c8581aa 0x322608a82da990f))))) (q (q (q (q (w 0x2802645c2a517d9 0x10042de4a018286 0x323e2748a16991b 0x324645985d71161) (w 0x4c38885d717a9 0x324e6488009001e 0x6f231dc63b0155 0x1504004800f0026)) (q (w 0x325e14c88c6992b 0x179a64cc013036d 0xfa43bb4c9b886e 0x327e02f8a64993b) (w 0x10de21c84370579 0x20ca650c5d71085 0x15a42f945ff8bfe 0x329611d8bdc9947))) (q (q (w 0x1982653c1fb0a65 0x32a6198832d066e 0x2aba655c4190b99 0x3dc3154cad8832) (w 0x32be0aa84c681ef 0x9ca658c3a10dcd 0x2b7c5554cb3813e 0xd416d4aab992e)) (q (w 0xb6a56fc2a50c92 0x32d601a81f1192e 0x9aa65bc0e70d49 0x18643e94cb9845a) (w 0x32f604f86a89977 0x283a65fc0690d51 0x1184232897d06f2 0xc401782de941f)))) (q (q (q (w 0xa9414c85e69983 0x32fe0178cbe8bcf 0x165a661c9d70b7d 0x1d7a662cc7704a2) (w 0x2fa42db4cc784fe 0x332610e8c6e97d3 0xb62665c11705b5 0xfe46304ccd83f2)) (q (w 0xb7c0f98c9698c3 0x55c56b4ccf85b6 0x334e1a8855499a3 0x1f7407ac0f50fb5) (w 0x2d0c23985f099ab 0x3f44754cd78d36 0x3252475c2ed08ea 0xb6266cc2fb05fe))) (q (q (w 0x264c10f8ccf18ea 0x31d60f9855f0aca 0x336e48b86bb07b1 0x337603780731409) (w 0x337e17e81eb05bd 0x6e2670c22d16e1 0xb62671c0130012 0x149c4494ce58536)) (q (w 0x33a61c8888c99cf 0x33ae08480f90f19 0x1fea146c1df0519 0x33b600780130012) (w 0x2542605c4ff1815 0x3ec424495189fe 0x20ca677c7870f92 0x33c6675878501f6)))))) (q (q (q (q (q (w 0x5a606cc0d107d 0x22746764cf3801e 0x4c00486ae99db 0x2f5267ac8a9001e) (w 0x19cc1ea4bd58026 0xe2c2c5467384be 0x2e965d2861699ef 0x33e642181df1171)) (q (w 0x10645098a0f0989 0xdec1c288c099f7 0x23042ab8744870b 0xe141a388190a62) (w 0x131450989f9140a 0x141c50147458832 0xd4404d83d89033 0x33f608482ca9407))) (q (q (w 0x98412e805713a5 0x34065c0846099ff 0x24c42a885d51445 0x236c4a48a090be6) (w 0xc5c2c98a3c9447 0x340e0ab88cb083e 0x341664585fd14d9 0x1f4a2fec5fd0ba1)) (q (w 0x89412e4d078136 0x2ba450689089a13 0x32d416f4d0b8832 0x2ee65c08bb89a1b) (w 0x6e21e4c3c90b51 0x26a2687c10f0226 0x1f42754d118136 0x22d2689c17102da)))) (q (q (q (w 0xf5c1ea83510722 0x345e10c82889a2b 0x2ec05b821b0511 0x1e5c0c787d89a33) (w 0x2aee1748aba9a37 0xcc4197833915a1 0x347e15285d09a3b 0x348606f80d708c1)) (q (w 0x2ea691c3e9149d 0x9c2692c25304a2 0xe4443e4d2783da 0x34ae4e088e89a53) (w 0x2a6e5f68a9b18b9 0x2a6a696c6871261 0x1f3a54dc849054a 0x175c3814d2f832e))) (q (q (w 0x34c626c86a28e07 0x34ce11d8cc517b9 0x149469ac85d1092 0x2c2c54e4d37910e) (w 0x30cc30785f29617 0x2a744aa89b311b6 0x34e6445895b0ad2 0x8d409f8bbd14b5)) (q (w 0x44416f8d0d0056 0x1e344d881a31282 0x34e4171867505e6 0x186c42487af1652) (w 0x221c292885d1106 0x343669b881b1116 0x8d44a089371555 0x26c44418597145a))))) (q (q (q (q (w 0x34ee4ad88e89557 0x34de13e8d371035 0x34f62ea8a6d1905 0xa44164817f0f9d) (w 0x175469e85cf1066 0x34fe2f983211092 0x35062d98d3b0e25 0x350e26684670a45)) (q (w 0x17dc1d5836f0d45 0x1c2c46d85dd0b16 0x167c54e8955101a 0x2f740df822512b6) (w 0x1fc4440885b1092 0x24ba6a2c56910ba 0x7543e28271013e 0x212469e88331262))) (q (q (w 0x17cc2ea85cf0522 0x1c7c38b868711b6 0x15a442e8d450b62 0xa043b583190b3e) (w 0x15a46a082750506 0x19d26a2c59f1116 0x23a446d8d3f1536 0x1c4c38b86970d0e)) (q (w 0x206c13e8c330e3e 0x22242a485251a8a 0x167c44585690a4e 0x15a45854a9b9a1a) (w 0x343669783209617 0x8aa69fc2a9156d 0x2c2443f4d4780ae 0x18644e088e90e26)))) (q (q (q (w 0x8944024d499536 0x21fc2a5854d04ba 0x2a6c699881b0c32 0x18d46a4885d0a4a) (w 0x2a6c30c89c10c2e 0x206a2a5c8871092 0x221c2a5827d1a6a 0xf94503454b8a4a)) (q (w 0x21fc4e088e90e26 0x152c54d854d8c32 0x136c26c86a4900b 0xfac21887289a93) (w 0x35243798751148e 0x23a43898a7101ce 0x149c4028d2f0b3e 0x1fc4440885b0a96))) (q (q (w 0x186443f89c10bd6 0x75c381454b9536 0x20cc33a8291058e 0x17546418d3d0b9e) (w 0x186444587f11102 0x221c4248d331036 0x166a381c85d0a4a 0xbc431647298742)) (q (w 0x14a437887f11102 0x201630c888b0a96 0x2a6e12e8d4704c1 0x236c4a487030be5) (w 0x31bc0ea8a9b0cde 0x201431682050ae6 0x22044248d331036 0x2214292885d0fe2))))))) (q (q (q (q (q (q (w 0x14a4378866b110e 0x1c0e30c888b0a96 0x317459b823f14b9 0xa9451e890f0c92) (w 0x2a02402cc8b14da 0x136c698447d88fa 0x2a062ce8a2c94bb 0x34c634687031a55)) (q (w 0xa44699c1d71261 0x25026a3c5cf1066 0x20cc3c689b1156a 0x18b459482e505de) (w 0x220468682e30f5e 0x21246988d4b8fe2 0x221c442870310fe 0x34dc2a585290de2))) (q (q (w 0x34c62dc88fa8e07 0x3022695c6191a55 0x2b8c2e04c098bae 0x1a9426a842d129e) (w 0x14ac50d85d70762 0x157431680390de2 0x159c2b885730abe 0x14942cf8a070b66)) (q (w 0x10bc2b886a48b83 0x162c2fa85f3075a 0x14ac1128a1b0bae 0x39c40d86f117ba) (w 0x170413a831904fa 0x222c42487af0b3e 0x25c446d89b31a56 0x1a4434989bd138e)))) (q (q (q (w 0x220442d868d0d1e 0x152c442885d0fe2 0x71c63a468f8e06 0x34de0fc8c6f0f8a) (w 0x16cc1f6820f0a1d 0x1fc44408d0d140e 0x32bc43e4d4d8b3e 0xe2c53b84cd09a6)) (q (w 0x206c5ee82250b16 0x1c2c6a6827504fa 0x1c4c697859f153a 0x34ac4e0887f0dc6) (w 0x353642e85eb0c32 0x220460485731a81 0x1ebc6a6888b0fe2 0x167c2a5868f1092))) (q (q (w 0x4942414d418e06 0x75441986d50596 0x15cc2af893f0c5a 0x17cc21785670ae2) (w 0x1fc4440831b0bea 0x1b562a588850a4a 0x34dc49f81f91991 0x1c5c46d86d49993)) (q (w 0x220442d85c10c2a 0x14242cf888b0fe2 0x19d41908d410c36 0x220c29288851992) (w 0x1c0c42487af1a9a 0x271c33e868f0a96 0x148c27089568dab 0x281c2fa83db08ce))))) (q (q (q (q (w 0x1d243a389b311b6 0x186c44588e90daa 0x19d4190818b1a82 0x220c29288851992) (w 0x1c0c42487af1a9a 0x350a36ac68f0a96 0x281c2fa861507b6 0x1b54389872f0e82)) (q (w 0x332433a83210316 0x221429288831a82 0x1ebc6a6861b1116 0x167c2a5868f1092) (w 0x351c60446d58e06 0x22042ea8c831a7a 0x33262a585250fe2 0x34de2ae83771525))) (q (q (w 0x17cc23385670a46 0x21740c5831b0bea 0x1854266861b0a4a 0x1b5440d867d1992) (w 0x170438b88db0b3e 0x21243d78d4d1116 0x221438189c70d1e 0x216c44087f10a96)) (q (w 0x5c407584228e2f 0x14ac0aa8c410b72 0x68c4d886f112ae 0xbcc178878d0c5a) (w 0x1c5c19082e30cea 0x1fc44408615099a 0x3324474859f0c36 0x222c36a881b0cfa)))) (q (q (q (w 0x1c0c34787af1a9a 0x250238bc8490a96 0x2dc4189895702b2 0x75401c825d044a) (w 0x16cc2b3855f0aba 0x23a438b87491366 0x212444285250cda 0x206c381859f0a96)) (q (w 0x253c189466d8daa 0x974352822509aa 0x18d40ea80390762 0x1c9c2af855d0c2a) (w 0x159c2b88c090c5a 0x281c2d989350b82 0x206c33687130e82 0x220442d859f0daa))) (q (q (w 0x222c44285250fe2 0x1a3c42487af1a9a 0x7a22e0c54b0e06 0x7a612e825f003a) (w 0x255c1c584e1195d 0x19b64de88e90b16 0x148c0fd837706c1 0x159c266855f0aba)) (q (w 0x17d42f98a1b08ce 0x894336872f0e82 0x1bc45ee81a50a56 0x39c40d876b1812) (w 0x167c13e82830502 0x21743f888810c36 0x353444588850a4a 0x1c0c34788490f5e)))))) (q (q (q (q (q (w 0x170418c82750a96 0x53414f83108633 0x170601081e68a97 0x19b62af89c318dd) (w 0x16ca347cb6f0a21 0xdc2b38b811502 0x15942af82df05b2 0x1b562af8c6f043e)) (q (w 0x2fc2381c9ef0b11 0x7e44fd8565006e 0x15b464f4717927e 0x1c2c2d98a550b12) (w 0x167c4748a9d0e26 0x34d44438717110a 0x1fc444086191382 0x2e0238bc2570632))) (q (q (w 0x1f145c782d90066 0x31bc10e821f1386 0x27be49f81f90aca 0xe2c26684c310f9) (w 0x295450d83f9095e 0x26f44e38971173e 0x320c3898715101a 0x167c6a285b31112)) (q (w 0x15a418c8d35110e 0x222c42e89ef110a 0xb9464f44af8e2e 0x1c2c6868a550b12) (w 0x22044748a9d0d1a 0x221c2cf83190fe2 0x18644e0887f1a6a 0x255a38ac83304ae)))) (q (q (q (w 0x1624112831302aa 0x295238bc9bd11d2 0x29ae2cf89fb94d6 0x25dc188814d1281) (w 0x1c3c34382c70522 0x157c0ea81fb14d6 0x159c2b48573110a 0x1ebc38b87130b66)) (q (w 0x34d4443859f1092 0x95c18c87f11102 0x29ae38a888b1066 0x29aa540cb711281) (w 0x12be25787150cea 0xa4438ac5bf1111 0xb8c30782d90c92 0x1a3412e8d0d03aa))) (q (q (w 0x2a2c474895913ae 0x27044248319153a 0x16742cb822510fe 0x291a535c6191036) (w 0x297435182f708f2 0x83c32981bf0d12 0x16d4686837107d6 0x23a44d9868d0b66)) (q (w 0x1fc4440885b153a 0x21fc69789c10bd6 0xafc53582f78c32 0x55449e887c8ca7) (w 0x166c189838b0286 0x2502344c61910fe 0x31d40fe87f30a96 0x2ca442e88830daa))))) (q (q (q (q (w 0xbcc555878c8dab 0x1b544428d3905c6 0x165c11a8d3b0e26 0x21243d7888b1036) (w 0x30ec2da46d58ca6 0x1c4c21685710ae6 0x23a43a8880d14ea 0x222436a859d12b6)) (q (w 0x216c4248d3d100a 0x222c18c87f11102 0x31da329c4af0ca6 0x157c0e381d51a12) (w 0x2db438a46d5902a 0x15e42d987f30c1e 0x8d444286d50ace 0x2a6c34481df0582))) (q (q (w 0x2a2c31a898913ae 0x270441983190c2e 0x212469587130c32 0x1894332881b110e) (w 0x34ac3468d0d05ca 0x21fc41987f11102 0xc42332c7af0c32 0x183c2d94689829a)) (q (w 0x19c436a47158be6 0x1c542b38569110a 0x34ec389872f12b6 0x194c332888b0cea) (w 0x194e257881b110e 0xc6442487170f5d 0xa8c21146658b3e 0x253c5c88c41054a)))) (q (q (q (w 0x1a8c21484d510fa 0x34f430a84cd0762 0x7f40df88490f5e 0x159c2b888850abe) (w 0x281c2d98c33126a 0x222c33287130e82 0x1fc4440885b05ee 0x194c2cf84af1036)) (q (w 0x55469442f7857e 0x1d442188a468ccb 0xfb40df8a5d0d46 0x343450382e507d6) (w 0x21fc34687131a5e 0x216c30c8d2b1382 0x1a8e2cf87f11102 0x2f403082431501))) (q (q (w 0x12401c8211017e 0x20542af855d038e 0x159c442876b0f1a 0x64c0c7818b07b6) (w 0x245450385b31866 0x1c5c34687130f9e 0x222c33a88490f5e 0x12bc40d83190d46)) (q (w 0x20cc329859f0b06 0x197c0f4406185ee 0x77c2a841e98c4a 0x5543d742f78ad2) (w 0x194e178869a895f 0xe62257c4af1721 0x134c26d8d4906d6 0x220442d85170a2a)))))))) (q (q (q (q (q (q (q (w 0x321c0de46a38d66 0xb8c4bb890f15be 0x27d236ac2a50642 0x10ac53a4717883e) (w 0x35242ed8a471107 0x1a8c1f583ed0d4a 0x2a746978d4b128e 0x220442d89c110fe)) (q (w 0x2d0a351c8870632 0x216c2fa895b1106 0xc4a441c3190fe2 0x26c40de823f0eb2) (w 0x1e3433a852f156a 0x167444182e305e6 0x1cbc38985b50b6e 0x320c44488491a76))) (q (q (w 0x220e030852f1116 0x119c29184cd0ea1 0x17d44ad818b0b56 0x186444583210be6) (w 0x2ca43d745ab87b6 0xb8c55a89b1037a 0x16ac33a82f30f1a 0x18644458c831106)) (q (w 0x18429788890d46 0x34ec39786e30d1a 0x14522d5c8871092 0x34bc1f285b50c26) (w 0x1a8e30c89c110fe 0x15a4397831b0e29 0x1b8c38986a31116 0x19d23c6c8851a76)))) (q (q (q (w 0x1a8c3c683210daa 0x18442485ab0a66 0x34ec38986e30d1a 0x8944ab8c3c8b57) (w 0xc641528913095e 0x199418946a39092 0xc642c48a55044a 0x2c9425746658b3e)) (q (w 0x1a1c545895702fe 0xc6c332870f0e0e 0x5fe3e787af1092 0x20cc0bf86750641) (w 0x34ec346859f0d46 0x153403085830a6a 0x329442440618b56 0x9f440d827510ba))) (q (q (w 0x79a0bfc88700c2 0x9ba257c6250cbe 0x2ea41b0454d847a 0x27ea2d5cb190aca) (w 0x256c2cf8a9d0e16 0xa0418c87f11102 0x1860bf806104fa 0x8ba0bfc09d134d)) (q (w 0x1c2c2c4422f813a 0x33040fb82708633 0x19d61f288f48ccb 0x30f2351c1ef1895) (w 0xa0c5e246d58b3e 0x174c39a84208f1b 0x206e04182708fe3 0x4ea419c3ef1691))))) (q (q (q (q (w 0x1872441c1a7093e 0x8941364885820a 0x24f61f58cb684db 0x17e2103c207095d) (w 0x241c2fc44af9232 0x16ca48cc5150dd6 0x3fc44249578b3e 0x269e67887ce910b)) (q (w 0x97a4fdc8850c49 0x14bc5f8491b9236 0x1964369848494d7 0x9241288598890b) (w 0x1f146168b8084a3 0x1b4e0fc8b8f05b2 0x153a540c21f157d 0xa9c55b4aab869a))) (q (q (w 0x15a44048c30956f 0x75407882de9013 0x2c962eb87bc957f 0xa5a5a4c2e90f4d) (w 0x2d4c0df4b6f8cf6 0x30ee11c8b269723 0x52e311863f0295 0x30f6191832708a9)) (q (w 0x75412d8271014d 0x2dba625c2750106 0x185a5b7c1b30192 0x191439f4c7596fa) (w 0x1940ba46458212 0x168e2d185989907 0x52a4f1c35113c5 0x32ca64fc091012e)))) (q (q (q (w 0xf844b74cb38476 0x168a4b7c34b08da 0x15e42b14cc9846a 0x343621f85e69a13) (w 0x9ba694c08b135d 0x34be1168d2b850a 0x1e1269ac09b0f8d 0x31ca4efc9df168a)) (q (w 0x3f43be4b4583aa 0x316207ec44519e2 0x7ac1384c7381f6 0x3c6714d39850e) (w 0x2a942db4ce383a6 0x25a60ef89689a77 0x2c6269ec2111029 0x12ac22841f583ea))) (q (q (w 0x245c5238ac7152a 0x35064d288b08957 0x1d925eac8b117a9 0x29ca6a1c77905d2) (w 0x6dc16c4a7384fa 0x351e2778a769a8b 0x13bc53e4d4b94e6 0x2b3c53b4d4d94ee)) (q (w 0x134c3b64acf87ca 0x29dc4a289149a9f 0x217c5158870928b 0x1a044984d51864e) (w 0x314c5e1468184c6 0x7cc47d4c5383be 0x75417182de91f7 0x1dd26a9c2610642)))))) (q (q (q (q (q (w 0x42441a4d558722 0x5144e84d5790fa 0xcc4195855c9ab3 0x3576112830e9ab7) (w 0xc4a6afcb530309 0x1c0ae4d618466 0x18b46a44d63800a 0x240098cf29acb)) (q (w 0x14003816299e7 0x35a603e816e9acf 0x35126b5c0eb02dd 0xbf45504d458376) (w 0x42e31e810a9543 0x322231ec67104c5 0x4ea6b6c2f9053a 0x9f455d4d6f81d2))) (q (q (w 0x5440a687fa9ae3 0x273e4e782cc9ae7 0x2fe26bac59d1865 0xe8c2cc4d778a4a) (w 0x35ee109855e9af3 0x526311863f0291 0x1c5f846238196 0x35f60ce875c8c7f)) (q (w 0xc1a6bfc3510c95 0x101c25a4d818432 0x77c2a94407896e 0x2d265a487be8aa7) (w 0x31fe55982e918fd 0x1bb26c1c0eb0281 0x361600780090026 0x2252408c2151021)))) (q (q (q (w 0x119c09d4d8789a6 0x132626684c89b13 0x12e26c5c3fd13a1 0x338a1cbc147072e) (w 0x328c42c4d8d8492 0x7fc6374d8f90a6 0x364e04d87c89b23 0x2446112859d1221)) (q (w 0x36560cb819b0ef9 0x3ee23880fb0955 0x1572255c77119e5 0x3d43ec4cf393fa) (w 0x5cc22080ec81eb 0x14bc402444182da 0x365e0178a24900b 0x2b426ccc0d50995))) (q (q (w 0x156c2324d9b96ae 0x45c08c81bc9b3b 0x2c9447287b89b3f 0x98c02d81849b43) (w 0x245c30b86330c6a 0x72447d4da3811e 0x36962a1855c91f7 0x28826d3c23f0b35)) (q (w 0x32626d4c8c70012 0x326600781d30012 0x29026d5c5690d31 0x10e43a74a41821a) (w 0x45464484610276 0x9fc5528bc49b5b 0x80601c820084ff 0x34ea552cbbf04bd))))) (q (q (q (q (w 0x26c12f4bc58ad2 0x36be2cf8c309a77 0x52a6d8c59f0ea1 0x8742af4db3880a) (w 0x1edc6c24db583e6 0x36de1f7875c9b0b 0x21263c384711091 0x36e63bd84710f5d)) (q (w 0x169c2d283c11a49 0x36ee20c8ae88b4b 0x2d405d8383009d 0x94e12983c88707) (w 0x8ba1e4c5430e89 0xafc07e422f850a 0x1d162818bc281fb 0x321a1cbc501072d))) (q (q (w 0x140c501450181ae 0x2f0e2838d109407 0x11f2643c2990621 0xaa4681447d89f2) (w 0x2ee60038bb889f3 0x143a27ac4f51065 0x6c4532450f8a76 0x29960da8c089067)) (q (w 0x1f82281c50318e5 0x13ec4a547e193f2 0x13f627e8d1489f7 0x336a4a5c507178d) (w 0x141c2574bc789fe 0x302629785cc895f 0x2ee2639c0d5197d 0x13fc5a74bb9802a)))) (q (q (q (w 0x299629f8a64969f 0x2eca203c4ff080d 0xd043084cbf80da 0x18465fe8423086a) (w 0x286c3ba4cbf997e 0x2ba40198b7e99b7 0x9361268ce296ff 0x90a681c3490711)) (q (w 0x167c45042498492 0x130c1538c389a23 0x1d7268ac5d3098a 0x224a0c6c77b031a) (w 0xfa43a24dbd86a2 0x216e61e885a9b7f 0x1cce618873311c9 0x276261ec2a30375))) (q (q (w 0x7e463749d98a4e 0x8ec6548bdc9b83 0x37161e8858a9b87 0x31e248ec0031239) (w 0x1b4a6e3c699148a 0x23b2369c1f91326 0x2ac2476c32b0672 0x17c4194ab18692)) (q (w 0x372e118826e9b93 0x130a6e6c69b0415 0x26e41a34dcf8832 0x37462988ad09373) (w 0x1e7a68ac4191a2a 0x149c6bf418d831a 0x916122826a9aff 0x338a6e9c2a31995))))))) (q (q (q (q (q (q (w 0xcbc4764dd5845a 0x2742a648ed866a 0x31c60ea8c708a9b 0x25e26ebc1b918ed) (w 0xf943a24979822e 0x376e13e825c9bb3 0x1e1a6eec6971229 0x321c62e4ddf8336)) (q (w 0x321e1528a7f0e7a 0x287e1528a1f1449 0x288615181171441 0x25046f0c1150e31) (w 0x6f46458d449bc7 0x37c4154de59a3a 0x142430d4de785c2 0x37ae5c083169bd3))) (q (q (w 0xc4c18882a30371 0x37be0a8879e9bdb 0x37c607181a1026d 0x119c237846100c1) (w 0x2c2e13e8b0a9be7 0x1e02394c23d0e51 0x6840b64de19bc2 0x71409083089beb)) (q (w 0x23b46f08d450382 0x65c3cf48ed888a 0x37de0cb87d89bc3 0x5346fcc1970d51) (w 0xacc0ba4dfb9bc2 0x5d622181749bfb 0x109419e8433123d 0x279c662826e923f)))) (q (q (q (w 0x23b651088ec9bff 0x1f6a48fc91f1709 0x8f46ff4e019456 0x380e1dc83a29bff) (w 0x2ece039800d1765 0xc4a702cb391bd9 0x2ece4fc8ded1766 0x4f2366c0df0d99)) (q (w 0x37921bcc37906fa 0x3742e94c87990e 0x10ec3984e0781b6 0x37840a88dfa8877) (w 0x38262938b629bf7 0x1f5a705c53109d5 0x10146c54e0d832e 0x362e2338460880b))) (q (q (w 0x13fe27f85070fa1 0x17a2645cc8b15bd 0x32b45c58cab090e 0x383e4ad8a991382) (w 0x2c8a708c5070fad 0x285c5578463081e 0x1f62591c00b1382 0x141c3e44e138a0e)) (q (w 0x9f44ea87329c2b 0x141c3ee87db0b3e 0xe423184670e67 0x46400388d11056) (w 0x317c7098a99132e 0x383c4ad8119000e 0x1ccc4684e178e7a 0x2eea399ce13132e))))) (q (q (q (q (w 0x141c3ee87db13aa 0x27ac3978bbb938e 0x304c16f829105c6 0x464233873303ee) (w 0x1cce7098a99132e 0x2eee48a8bbb0d19 0x5540c6874f0271 0x148c1db8c2b13ba)) (q (w 0x137c1a0833b0316 0x2eec468418d9382 0x8646ea4bbb9c26 0x2eec6eac27104e6) (w 0xa4414c82e3031a 0xcc01682e105be 0x2c8c39984630072 0x2a640058e171c22))) (q (q (w 0x1cf4707895b0232 0x1cce01c8462831b 0x1e7a5ddc5070ef9 0x14d42b24e0f8a0e) (w 0x7f42c7835f0832 0x2c8a0c6c95b031a 0x270420c8abd134a 0x2f341cd89268b1f)) (q (w 0x27047088b23124f 0x4640c6858f0a66 0x38445914e1792b6 0x32d418585a29c33) (w 0x386e1a1811905b6 0x3324170830b18ed 0x17dc470825c98ef 0xb8c6008467044a)))) (q (q (q (w 0xe470d8da908c6 0x9f463b81d503e2 0x265c46885691992 0xd0c5e6839b1c26) (w 0x2a644e08e171c32 0x4640c6858f0a66 0x8ec5de48e192b6 0x23840fb8e191056)) (q (w 0x6342c78533000e 0xaba470c95b0232 0x7240e382dd199e 0x12342a185810c12) (w 0x7f44b3835f0ac6 0x4640c6858f11c2 0x2a6400389c112b6 0x1c5bf418d89fe))) (q (q (w 0xb7611c8316855f 0x28da2c7c5070d51 0x18645688d1502a6 0x163c20c8a3d1382) (w 0x1662304c18d156e 0x2a642f481cd0b52 0x130c26e8cdd0ba2 0x63441281bd0742)) (q (w 0xcc439e8abd142e 0x10644d289c10c12 0x35d42cc48e192b6 0x9cc5e04b7f9c26) (w 0x233c3898b7f1803 0xb4430589970c96 0x149447085c705aa 0x28140348cdd0692)))))) (q (q (q (q (q (w 0x13741a38e13070a 0x20940de83a10986 0x285c23088c1031a 0x1824198873d157a) (w 0x256c20c89a51382 0x1c4c39787148c13 0xbcc31848e1919e 0x182427f4b7f8ad2)) (q (w 0x31de0c6858e8c13 0x31dc5c3c117170d 0x31de27f895b031a 0x17c41a483f914f1) (w 0x271c46d864b173e 0x149c3a08747119e 0x130a53cca1b0ad2 0x116450b8ccf873a))) (q (q (w 0x267a68ac0111382 0x1c4c4de8a550a0e 0x1f6a6bac59f0b62 0x141c3ee4da98a0e) (w 0x271c1fc8b9e9c2f 0x16c41c587130986 0x167c2b485d71aea 0x1f126bace171b52)) (q (w 0x15445e0827503aa 0x1a5c46782590642 0x1cec39787370316 0xbcc1ed85f30a46) (w 0x265c2b485d71aea 0x45468a8bbb0c32 0x384463b895b1382 0x182470b85270b3e)))) (q (q (q (w 0x276212cce131b52 0x119c24789970bae 0x175c37a49d99382 0xd2430c89970ad2) (w 0x2e141fc89d908c6 0x256c0c689c104b2 0x36a43048e170a4e 0x175c53c42599c26)) (q (w 0x1bd430c89968deb 0x36a470b8259099a 0x256c30489c11c26 0xe842998b1284b3) (w 0x1a8463b82590c12 0x182429982590742 0x10e409c425998ee 0x96612c84fe8c13))) (q (q (w 0x2766197832b08b9 0x29e61ce8159098d 0x28ba589c27d04c1 0x106c4fa4a2f9b4a) (w 0x163a63bca790b1e 0x240268ac011002a 0x10646d2c4570a6a 0x333e6678c5a9c33)) (q (w 0x2eec38f82f31bb9 0x118c2b381150b66 0x9f44ad82590aba 0x386e63b8e149bbb) (w 0x23446ee8359068e 0x1064207853513de 0x14844bc858f199e 0x38444ad82590316))))) (q (q (q (q (w 0x167c0c68d15132e 0x383a6eec9c11b52 0x1314667858f029e 0x3774291848d1c32) (w 0x634708895b04b2 0x54c3d44ddd9382 0x163c1d08b0d098e 0x256c0c6852112f2)) (q (w 0x54c7074e199382 0xe6c5e68b610b1e 0x377470c8523142e 0x3454708895b1382) (w 0x9f42d94ddd831a 0x23442b389b31c1f 0x286c4f7855d0e92 0x9646d485350b3e))) (q (q (w 0x385c0c68d15132e 0x1e843d58b428e93 0x17d42f9861508f6 0x16f44e3872f0e82) (w 0xbcc3a486a10a4a 0xfe425d8bbb0bae 0x230422e81151c2e 0x285c1a3835908c6)) (q (w 0x133426f84dd09c2 0x38444cb8d151bba 0x256c12c818d1382 0x11ee27f89c10c32) (w 0x130a3a4c5070ebd 0xfda6eecc5b0742 0x18d453c8261173a 0x2efc2da871f1c2a)))) (q (q (q (w 0x103c4688c2b04fa 0x14d4667859f13de 0x38441ed82591b52 0x25e42c786191a2a) (w 0x256c4e0847b0a3e 0x385212cc18d09fe 0x25e42c78259161a 0x11ec0c689c10a3e)) (q (w 0x25e212cc4ff12b6 0x1c41db858f142e 0x96420c84c50986 0x38444ad847b1382) (w 0x146c0c68d1509fe 0x23ea0c6c47b1382 0x141c3e342599502 0x2c68a447b831a))) (q (q (w 0x24041af8e1a8a0f 0x38442838a17091a 0x158247dc95b1382 0x26fa4bcc56703aa) (w 0x233c3258d75079a 0xbb423389eb0e5e 0x256c4e084911776 0x385c6d4852708f6)) (q (w 0x2abc63b8a52937f 0x24024f5c50712b6 0x256c19d8c7706be 0x29345ca4a799c22) (w 0x118c5bc803502b2 0x29e41a383591632 0x23ec70a89eb081e 0x18642838e11031a))))))))) (q (q (q (q (q (q (q (q (w 0x27aa47dc95b1382 0x271c70a8b9f07f2 0x15a44df85f30e5e 0x36a429a88fb1c26) (w 0x265c1748e170bae 0x23ee23d89c10c32 0x1cbc29283f90c6d 0x285c2fa8a79157a)) (q (w 0x38444ad89c108ce 0x163a31bc9970a0e 0x26fe4ad8aaf13ea 0x149435c89c90b79) (w 0x2eec484856511a2 0xd7c0898035005e 0xfe420d858f163e 0x18dc291818b137e))) (q (q (w 0x270430c899705d2 0x18de586847b12b6 0x8ec2ce8c3311a1 0x271e1cd8bbd0b2a) (w 0x24544e4c23b1781 0x26fc260818b0626 0x271c50b86610a46 0x1cec39b86971366)) (q (w 0x384c29985690be6 0x23ec70a8b0d0c6e 0x18644cb85d705d2 0x385c708895b1382) (w 0x163a31bc50708f6 0x2af42628ddd01aa 0x256c4e08aaf08c2 0x2efc5be87268cc3)))) (q (q (q (w 0x149411288d10b7a 0xf042ca859912fe 0x2dfa393ce17076e 0x158c5dd8e130332) (w 0xe041bb8b370226 0x163c39383471646 0x1d241418e15161a 0xfe420d840f1856)) (q (w 0x147c4cb86610bae 0x38444ad89c10c32 0x18dc1ed85071c2e 0x354611463791f6) (w 0x6360c684c508c2 0x13fa393c27504d5 0x3c437446378c6e 0xa4406d82c90b1e))) (q (q (w 0x236c2fa85d50ba2 0x119c38787090d0e 0x27042488bbb05da 0x1c41c58a5508f6) (w 0x18dc20c84c50986 0x1184087858e8beb 0x1cf42fa8cad031a 0x316c1a08ad10a4a)) (q (w 0x130c0388da9132e 0x256c31b8419098a 0x3f607e89a6831b 0x19820c6ca990319) (w 0x10644d28abd142e 0x63431b895f1382 0x265a0c6c4ff12b6 0x11ec4e0861905d2))))) (q (q (q (q (w 0xb2c4bc85f28b1f 0x1d2c3a3868711b6 0xd642318a1b01e2 0x36a423d818d099a) (w 0x1bd470945f58bae 0x163c30c89970bea 0x385c26685351b52 0x137c2838347142e)) (q (w 0x38444e0818d09ba 0xa441888e148beb 0x3c435085250cfe 0x117423184bb097a) (w 0x141c7088a1708f6 0x6344e085d709be 0x38545a38bc0897b 0x283c5c080f1051a))) (q (q (w 0x1a8425d84bf0742 0xd6c70985330ad2 0x265c25e834906b2 0xd1c2fa858f0c32) (w 0x384470b847b0a0e 0x27040c684dd09be 0xb2453d85f2897b 0x1bf446786870e5e)) (q (w 0xba42b485250a9e 0x384c30c899715a2 0xd1c460834906b2 0x137423d8507142e) (w 0x270426f8a0f01e2 0x12f420c89a5031a 0x11ee24789d8831b 0x1a820c6c18d12b5)))) (q (q (q (w 0x12f62988ad10e42 0x316a0c6c18d09fd 0x375a25fc341082a 0x70463744df8386) (w 0x6f426f44ff836e 0x2f4127808089bf 0xa0c5644081816e 0x23044ec8b9a8a0f)) (q (w 0x17d63c687668b1f 0x2e0a31bc78d0ec9 0x1986198832f002a 0x4e409f82b701dd) (w 0x1ba60c688e88cff 0x1bd6019802f08c5 0x1e5237ec1930eb9 0x1f42384c83b01f2))) (q (q (w 0xb9c541470f9c02 0x1e1c3b3828301f2 0x6340c581a3034a 0x1d1e04d89688e43) (w 0x6343ed883f116a 0x1d2e0cb88a08e93 0x1f6a468c1970fa1 0x1b5c5a748fb8e96)) (q (w 0x2d3c0c689aa92b7 0x265e0c7877a92f3 0x291a4d3c19b0f31 0x23433949ab831a) (w 0xf1429884f08ce7 0x31aa4dfcb1d0a5e 0xcf427549c18a82 0x190c5a749c78676)))))) (q (q (q (q (q (w 0x6340ef863c8c87 0x27ae468888c8c7b 0x2c7429783c51c15 0x6341f3891893eb) (w 0x283e2928dd09233 0x2a9a4d2c9a51371 0xf945378db10bda 0x1f0c56949b9831a)) (q (w 0x31723e1c18d15fa 0x2c6423181cd05aa 0x2c7429783590b52 0x7442a08c5c948f) (w 0xbac0ed82ca949b 0x29ee1b98aaa94f3 0x32223f1c0d70fc5 0x6343794a818602))) (q (q (w 0x2a1637a8a849507 0x295254cc18d15a9 0xd6c5194aab8722 0x72c2a188149593) (w 0x269c4504ad58a82 0x2c366f087b2934f 0x2c76071810f0271 0x1bca590c1191641)) (q (w 0x2e52591c18d07ca 0xd6458c8463006a 0x1f625bfc52f16fb 0x277c1904b9b8c96) (w 0x347423d84ea973b 0x2c6a23dc3370672 0x2aaa58dca6d054a 0x265c3cf4b9f8a4a)))) (q (q (q (w 0x2eee28e84ec932f 0x28ac38385d51551 0x2aa61c88a8b1b62 0xd8a62dc18d0f76) (w 0x133462d4c6b8ab6 0x23de21a88f698b7 0x1cce5128733143d 0x34645df827d18e9)) (q (w 0x89411f81b90dea 0x1cc420e85991992 0x2eec1b483c7077e 0xf141dc87a912fe) (w 0x13b44df88f709e2 0x14640c68c5b1836 0x2aa21b4c7b109da 0xe443dd44ed831a))) (q (q (w 0x231a278c18d0966 0x2c7a47bc2a1045a 0x30ec57a49bf985a 0x19c60c68670943f) (w 0x2d3c02a80870c45 0x261436b83d50966 0xe441f385150dc6 0x65c3e44087831a)) (q (w 0x1f04043875e8c47 0xc42043c7db0f96 0x2d6247bc31311ee 0x190c3ba4aa983f6) (w 0x190e0c68919030a 0x118423183f914cd 0x4645124919831a 0x5340dc4a6783fa))))) (q (q (q (q (w 0x2d664898ae100de 0x2152311c6231099 0x22825ddc4cd1456 0x1d1c3e94c5b9456) (w 0x1d1e0c6889f106e 0x61407f81050295 0x234404d8da31296 0x77c48b86330fa2)) (q (w 0x31d60c687f510be 0x2aac30a8a6914c9 0x1b5c4d9870b0e82 0x167c1c884b30db6) (w 0x323c4d24a65831a 0x78a63bc4e709d2 0x250c38987410d1e 0xf942cf870d137a))) (q (q (w 0x283c555468f831a 0xfe463b884d0d1e 0x214442a885914ca 0x292a347c549099a) (w 0x6341fc84cd0b96 0x2c6461d8b78941f 0x292e28c8b5506b2 0x29964568a651165)) (q (w 0x26941fc8a0f1496 0x139c2a484cd0a32 0x283c63b49a589d2 0x2df45aa4a0f8a82) (w 0x299450789a5191e 0x2b441fc8549099a 0x2d624d2c4e7141e 0x26964d28a0f94ce)))) (q (q (q (w 0x287c532c14d0379 0x269430d4b7d9876 0x281a347c3690d1e 0x250c3898a77063a) (w 0x1c361f2870d137a 0x281c02d895b0e25 0x1bc433580e70452 0x1c3452a858b0a56)) (q (w 0x21341c8859f07ca 0x15243f48855109e 0x2abc5be422984ae 0x15e415e8c9492b7) (w 0x24b40b3822d0c0a 0x2df4188830f06be 0x8a44ad85c50b96 0x59e26685b90c32))) (q (q (w 0x2df42e2c35f1259 0x186411481670c06 0x21a0b3c4cd0b72 0x7bc68446438c86) (w 0xd7c0fd856492b7 0x5340dc830e934b 0x30ec50f8b7d925e 0x8a40b389a5143f)) (q (w 0x1a3c30c85b9099a 0x1c34555416786d2 0x24ba114c855109a 0x1c36187831302a2) (w 0x171c30583051845 0x3254280824312ee 0x6e22e3c4610d96 0x171c119892f0d12))))))) (q (q (q (q (q (q (w 0x155c5578b590e1a 0x59c292822908ba 0x1a3c26683690c32 0x2aac38289148b8f) (w 0x1e62344c8a116e6 0x26f45b1883f0d72 0x144c37586e30d2e 0x1104112818b0d12)) (q (w 0x14940de81510626 0x2da235cc18d08ce 0x299235cc6b9029a 0x30846a5470582a2) (w 0x2d6435c80a68e1b 0x125c3658619099a 0x6342a088f3078e 0x2efc32186888d73))) (q (q (w 0x50c0b280b71252 0x2aac3ed4643899a 0x241c4de8c5914cb 0x1a2428986eb0dc6) (w 0x29c32184410316 0x2ba423280f10052 0x1ae4003835f14ce 0x125c4798123078e)) (q (w 0x150436585c708ce 0x18640b385250452 0x63426683690d1e 0x190e38283108b8f) (w 0x241c0c280870fa5 0x2dc36f8929177e 0x13340a18165096a 0x1bd40148311031a)))) (q (q (q (w 0x5960c680a7163e 0x63445089a70a25 0x34446ca85128d13 0x1b8c34483910b0e) (w 0x12d436d86d70e16 0x125c188818d0286 0xf1c321816508ce 0x10d42e584eb077e)) (q (w 0x149411485c707f2 0xda4347861902ce 0x125c54c4165899a 0x281c6a587131bbe) (w 0xe4413e83e50b3e 0x63442a884d014e 0xe445e486728453 0x171e0c688a10ede))) (q (q (w 0x8cc2e381a11a31 0x1fec08d822500d6 0x9f46b98b690626 0x26c48c818d014e) (w 0x29c45087d30722 0x5445be45c7831a 0x17246bd860a8c87 0x21a339c5791846)) (q (w 0x3c413e89291786 0x84410a84611476 0x182c2af85c903aa 0x338c2bc8673060a) (w 0xc4c497806b0466 0x13343218b690622 0x21e5b683430c32 0x171a2e4c27d159d))))) (q (q (q (q (w 0x8a41e383bf010e 0x63405384cd0c32 0xd7c5bc8564810f 0x8a45078087000a) (w 0x2bd2043c4cd0c32 0x26c5e745c78c86 0x2dcc3e9879104fa 0x29bc339c18d106e)) (q (w 0x190c00684410316 0x119c0538b6d0b8e 0x11060c6849716b2 0x1f4c3c8818f0ce5) (w 0x299c0538a6f0b8f 0xf1c30c84cd0882 0x21c0c6849708ce 0x59429884eb0452))) (q (q (w 0x1334347861902ce 0x35742c4408786d2 0x14942e58a8b0e0e 0x31dc44a859f1496) (w 0x35c20b2c18d1122 0x20d43e8878f031e 0xd644488b211466 0xa444bb4167831a)) (q (w 0x2d6441a82e91302 0x59c3fb818d1132 0x118c0788165103a 0x2d5463b8359083a) (w 0x226444884e9191e 0x22344dc889882cb 0x225442584cd02ca 0x29f44688d4682cb)))) (q (q (q (w 0xd7c0fd85630ace 0x59e44a859f143e 0x59c40e88d11a95 0x167c0b28619111a) (w 0x1334043884b112a 0x2d4c52f408786d2 0x15a417484b50e2a 0x20fc4c487130e5e)) (q (w 0x201c45588bd116a 0x28ac54588e91aa2 0x287c00c8c8b0e1e 0x2b441fc8bbb099a) (w 0xda4043873d0a62 0x9f43a44165831a 0x59458d80a71456 0x2b441fc8bbb099a))) (q (q (w 0x634043873d0a62 0x1a9453c862c82cb 0x25242ee83df01e2 0x1d44553883508c6) (w 0x287c645835b12aa 0x167c3fa888f10be 0xd9c44c8569112a 0x25a441a4167831a)) (q (w 0x207458d809b04fa 0x323c5aa81670fa2 0x224439e8531099a 0x22320b3c18d1126) (w 0x225444c81671372 0xda426681651096 0x8e40dc4165810e 0x8a630c816482cf)))))) (q (q (q (q (q (w 0x119c2768a6f1141 0x13b61f281e48883 0x316c3878a2b0e96 0x271c220873107f2) (w 0x110626680870452 0x2a9c4b8856b103d 0x223c42f8a8b14de 0xea40c683e50b3e)) (q (w 0x133411484eb111a 0x22542f585310b72 0x1cf40b284411126 0x1be43524087810e) (w 0x183c2b48c3101ce 0x1f0c6c788530bba 0x23a44c487130e5e 0x214441682e91516))) (q (q (w 0x2164422884f0fd2 0x2745ba4165831a 0x1c4c50485f50aa2 0x214c2b488e912aa) (w 0x8f46ff85250a5e 0x594590882509be 0x13a46478b5506ce 0x21441b484cd09ce)) (q (w 0x8a60c6808710b2 0x21341f281910f91 0x63426682290323 0x139c26681648453) (w 0x21445aa836709d2 0x1106523808682cb 0x98411581d91741 0x2a746c9895904be)))) (q (q (q (w 0x14413e844110a6 0x59459088250fd6 0xda42748c8f16aa 0x1fa442880870b06) (w 0x63411480a7109e 0x2134585885282cb 0x2164043816513ea 0x5960c68229014e)) (q (w 0x2f72114c4350875 0x172c5b3443b84ea 0x287c61d830f155e 0x13a44e08a170476) (w 0x25fa220c08706d2 0x13aa2fac3c50772 0x27d42fa86438452 0x5940438441138e))) (q (q (w 0x12f46478b7e8ce7 0x18da25ec52f15aa 0x26c58946898ad2 0x1ae63ef8cf90d1f) (w 0x1dcc26f804b1639 0x1f6468d81931592 0xe8c350852505ee 0x21c1b48d711652)) (q (w 0xbde0c689551412 0xc6c0f08d5f037d 0x26c38a826105e2 0x20e441e87c70ad2) (w 0x9f417b882f0fca 0x2d5464784e902ca 0x1c4c48b8633014e 0x2a744ac88e90e5e))))) (q (q (q (q (w 0xda40438673097a 0x256405386b9031a 0x21c33984bd153a 0xbde28e818d06d2) (w 0xbda25ec2e91445 0xda427480871382 0x2c843828c8685ef 0x2c6c6478b55104a)) (q (w 0xbdc1528805149a 0x594043836909ce 0xa4449d41658ce6 0x186a17bc2630d02) (w 0x35b464a416582ca 0x1ccc51284a503e2 0x166411f88ed1b3e 0x2c6c1e283b91992))) (q (q (w 0x27d44e3822909d6 0x10fc68f44a5810e 0x280425a451d886a 0x2a2c31a898904be) (w 0x592339c18d0c2e 0x13340c846818c32 0x34620c8c18d0d02 0x19cc3798bbf0316)) (q (w 0x1d1c1f2818d014e 0x172c0dc86f504fa 0x29c39883f9083a 0x2c8a339c18d047e) (w 0x19cc24b85c71b2a 0x16640c680a7099a 0x6442fa8cc90b2a 0xf1c1e283bf02ca)))) (q (q (q (w 0x27d411484eb0772 0x29e34089c7010e 0x8fc66c8d9f121d 0x16542cc81911992) (w 0x8a427583c50772 0x1a044fa89c702ca 0x367a053c0a7010e 0x12f44aa4165847a)) (q (w 0x207444981df0ad2 0x323c5aa844116fe 0x212c448808706d2 0x6340538899106a) (w 0x234404d82f68323 0x207411281df0fa2 0xf141dc85f50b32 0x2234449822909d6))) (q (q (w 0x21c0c889c713ea 0x29c44c88351096 0x20720c8c619031a 0x190c42585f518ea) (w 0x271c4fa888d1126 0x29c41a80870322 0x253c53f87f68323 0x323c5aa88251642)) (q (w 0x2a6a17bc84b1122 0x195431a81d50cce 0xb8c17786eb0c92 0x2e5c13e894514ee) (w 0x13342528a810f1e 0xa943fa888f0b06 0x13ac2fa881d111a 0x64428e836905ee)))))))) (q (q (q (q (q (q (q (w 0x21e05380871096 0x63404582831331 0x64621d8320814f 0xbde45281970fbd) (w 0x1b221b4cb3b106d 0x30fc3ed43bf831a 0x2b840378912878b 0x21e23d8086878f)) (q (w 0x310a21dc6fd0f3d 0x110604387310452 0x11ee5aa8c8f0ec5 0xb8460981170371) (w 0x60e0c68182894b 0x113a0c3c18d030d 0x63428b444f831a 0x144e0c6851289d7))) (q (q (w 0x6220c2c18d0309 0x63425b4189831a 0x12d60c684b4896f 0x1452259c18d0965) (w 0x6342884515831a 0x114e0c684528a23 0x114222ac18d08a9 0x63425c4451831a)) (q (w 0xf560c683d48973 0xf4a1ebc18d07ad 0x6341ec43d3831a 0x145e0c689ae87b3) (w 0x266228ec18d1351 0x63452245c7831a 0x190e0c689808beb 0x290a32ac18d151d)))) (q (q (q (w 0x6344064667831a 0x185e0c686168ce7 0x2a2a340c18d12a9 0x63448b46b9831a) (w 0x1b5e0c68a9c8d93 0xd5a1ccc18d0731 0x6345824357831a 0x1b7e0c68b068db7)) (q (w 0x2c0a379c18d158d 0x63439c46fd831a 0x1cce0c688f48e1f 0x179239cc18d154d) (w 0x63453a45e5831a 0x9e60c682788e8f 0x3032363c18d0d8d 0x6343a84749831a))) (q (q (w 0x1d460c68aba8e97 0x1b523b1c18d1a45 0x63452746d5831a 0x20160c68ba48f87) (w 0x314a406c18d12d1 0x634625481d831a 0x217e0c68d28904b 0x35c207dc18d01f5)) (q (w 0x6346e348d1831a 0x23b60c68daa91d3 0x9fa47ac18d1b61 0x63434c427f831a) (w 0x216e0c6885a8d33 0x2f1233ac18d0ce9 0x63462c4917831a 0x6ec0178272831b))))) (q (q (q (q (w 0x300a48cc2a305aa 0x2864220493b805e 0x25561378bc0928b 0x1f1a4b4ca9508a5) (w 0x2f0207eccf101fa 0xd4467a498184e2 0x269e01882029333 0x13f61c884fd110d)) (q (w 0x16da4d4c08b030d 0xbc15749af8a1e 0x26e648389a8855f 0x5ba4e0cab107ad) (w 0x138423d49f580ea 0x11e423f86a488f7 0xa6e14d8cca88f3 0x1452500c09b07ad))) (q (q (w 0x326a507c3dd09a2 0xad616d8461056a 0xc4a511c0f30c55 0x246c0c34a3382aa) (w 0x28ee1ed83d69237 0x290e002800d0239 0x2742522c3e509d5 0x972523c42d0196)) (q (w 0x8244e9425d8412 0x97c061805b0042 0x18d40c3818504c2 0x261c28a4021920e) (w 0x261e107850e8413 0xc820f4c25d03d1 0x354a010c6970042 0x182a12ec6970c6a)))) (q (q (q (w 0x65c3ee42b5856a 0x1b244a1851093a7 0x26c0c4451188de 0x293631986c89497) (w 0x48c05f4a4f8312 0x64c3ee41238272 0x35c09c4a5f8eee 0x1b840a680e30622)) (q (w 0x14ac55588bb1652 0xe24316835d0de2 0x159c2b98c790ad2 0x215c18e831b0e2a) (w 0x1b5c389872f0e16 0x12c44b88bf0dd2 0x138430c851b0a32 0x21dc45887bd16aa))) (q (q (w 0x228c0c5880b115e 0x22da1aeca5f13a6 0x23b401880330ac6 0x4c403880b70dc2) (w 0x1ef40bb80cf02e6 0x299e2338619117e 0x1b4370810d1be1 0x4c40bb4a75816e)) (q (w 0x2ad43de8a7514ff 0x2104171818b0a46 0xd7430c88bf05d2 0x2cb253ac9d31146) (w 0x1c4c2db85b307c6 0x202c43a86c70dd2 0x15a42338a6705e2 0x22da540c619117e)))))) (q (q (q (q (q (w 0xf2c5338a8114ea 0x148c30c8b1114b6 0x21dc458835d0316 0x1ef253ac9d31146) (w 0x296c53a8a8180fa 0x22c40c5835d0a46 0x29d64e988a310ee 0x21dc4588a8114b5)) (q (w 0x299a540c9d31146 0x2fc02485810636 0x186453a8a810796 0x62c2918a5b093a) (w 0x228c43b88b106ba 0x31e42d94a6793a6 0x2c4437485630e26 0xfc0188033017e))) (q (q (w 0x29d406786e094eb 0x2da53ac2530b3a 0x1ef453a8a7f94fe 0x148c53382530c32) (w 0x274c451818b06ba 0x94c034817294eb 0x94c53a87bd14fe 0xd740c5852314ce)) (q (w 0x1c4a533c9d31146 0x16742da8a758dd2 0x1ef403a8d6a94ff 0x1f0c45d4a818316) (w 0x1c43ac806f0b36 0x30ac1ed8a7f1502 0x21dc458835d14ce 0x215a3acc9d31146)))) (q (q (q (w 0x180253fcc5702aa 0x29fc2998563043e 0x3543708035006e 0x5da300c1410272) (w 0x180607586010162 0x5da53fc0eb02e1 0x29fc3008a8184a6 0x1f0c3de88bb01d6)) (q (w 0x147c1f88c2b0eb2 0x18640c58a6707b6 0x228c43b88b106ba 0x34636435d93a6) (w 0xd7618e835c8c03 0x297a3acc68719f9 0x63c3ee435d86ba 0x27da1aec35d0f36))) (q (q (w 0x7242c049d38476 0x297e4c484b893ef 0x299e151830b0c21 0x29fe0ab80d917f9) (w 0x24ea481c90307ad 0x6da49dc90914ce 0xb7c16d81f70546 0x2a2e0fc856494cf)) (q (w 0x2872547cb470e79 0x10041df4a1d8bae 0x2a7617c82da9533 0x12e2553c3db07a5) (w 0x149c45e4ab18802 0x2b1e1308bc09577 0x2b3e35e89070309 0x2bd6007800918f9))))) (q (q (q (q (w 0x2c0e182830319c5 0x21724dcc9b90d79 0x341d14b0593b2 0x2b3e56783d4960f) (w 0x2caa549cd5b1525 0x20344164b0b8dd2 0x100425a4b1390a6 0x2c6e2008454896b)) (q (w 0x2cae2ca83b718ad 0x198a59dc4cd0a29 0x9f43184b758522 0x64611d819096fb) (w 0x24aa1a7c34f0a9d 0x24ae36b8b0b1366 0xf625bfc2311a55 0x2e5e35d8189089a))) (q (q (w 0xf525d2c27d1615 0x2e8c35c44fd89fa 0x12e41cb8d589747 0xd2c4c484d709aa) (w 0x1fbc35c8a2b06a6 0x14e43a34bbb8722 0x6d42c64bc58a7e 0xc8c5dd4bcf8362)) (q (w 0x2f3c20087ef178a 0x2eee1c886b90e0e 0x12e40c483d108a9 0x32cc1508ca6978b) (w 0x6460c88bc0979f 0x35a2341c6830dad 0x134c2894c0389d2 0x30fe0108616981b)))) (q (q (q (w 0x71246bc8d70309 0xa22621c6cb01ba 0x60a625c1c9039a 0x26c0c24c538286) (w 0x316e38586d698b3 0x31b652a8dc90b11 0xb2a63ac3e50f85 0x269c1354c77904a)) (q (w 0x31431349a784de 0x1a1c16382cb0c4f 0x31f658586170502 0x52a643c6bb0d91) (w 0xe44341405380a6 0x254620089509937 0x1f72653c835107e 0x25463e887db12a2))) (q (q (w 0x3326234846d0d49 0x1a9237bcc870ded 0x1b2266cc3e307be 0x33c61a8896992d2) (w 0x171a67cc5d70e95 0x1312684c9df01fa 0xa3a61cc4c31872 0xa3e3e28273013a)) (q (w 0xb5413980691231 0x316e62d858c9233 0x1f4268aca5b0a45 0x348e57984531aae) (w 0xa22694c2e910b1 0x14120e0c1c30382 0x70e42087dd06ba 0x331a695c5d70b7d))))))) (q (q (q (q (q (w 0x18d4483825f030e 0xede1db8b16998f 0x340ab8acd17f9 0x351e30c88be962f) (w 0x5b261ac1a11869 0x380c2ca4d51829a 0xa362b4828c9aa7 0x2f026acc09b07b1)) (q (w 0x9f44c04d5d8136 0x145c3544d5f84ea 0x440178e049ad3 0x18644324d6b80d2) (w 0x6ec0788d691bf2 0x252a6b4c0830546 0x266c30c87fb1bf2 0x266e15186a901e2))) (q (q (w 0x9c43fd827518e9 0x266c484871b0c32 0x266e6b482a305aa 0x1f4a552c27d1549) (w 0x35a66ca8791031e 0x11424d0c9a1113d 0x1bcc4b0808f1b66 0x223423886810a2e)) (q (w 0x35c63c787d110fa 0x1f6a6b9c94b0fa5 0x11c43ad4d7583c6 0x1df423886749af7) (w 0x26ac630845088e3 0x281a630c68112c2 0x252c2384d9f84fa 0x44407880611b2a)))) (q (q (q (w 0x35ca6d1c99b0232 0x1e443e9818f01e2 0x368e6d1899b0222 0xa946d1893b1781) (w 0x4641688cc105aa 0x167c6c3493b9336 0x36541f28a770b6a 0x1b244a186d71366)) (q (w 0x22345dd88a09b47 0x9d46d187d31146 0x199603089090cca 0x2c2c37982ef1721) (w 0x1e44446818f04fa 0x226c43187f90fa6 0x1dfc3158cc89b47 0x3ec0a28c0d0f26))) (q (q (w 0x225c3fa8d7081f7 0x7941f580fa981b 0x1b244a186f3181a 0x216c6ca8517011e) (w 0x3654238868112c2 0x1843328bc11b46 0x330400c82d501e2 0x24ec08c811105a2)) (q (w 0x3ee30c899b054a 0x2c6a238cc210b65 0xef45f0466586a2 0x34340ba85e6877b) (w 0x33c44c8845082eb 0x24ee6888e0e90b7 0x1b2454a885b00c1 0x2ecc22c86e690b7))))) (q (q (q (w 0x1f4a4c8c00502b2 0x17263e98c470b92 0x35624cdcc470fa5 0x1bca4c6c18d131a) (w 0x50c0a8879f01e2 0x2ece07d83131637 0x1940ba894b0f3d 0x3ec0788b1b1766)) (q (w 0x24a40a889f482eb 0x9ca58dc18b161a 0x3ec16a82391ad6 0x2f8604d87d89767) (w 0x54460e8a6f0f65 0x119c30c831302b2 0x311e706889c981b 0x179c0ba84431635))) (q (q (w 0x2f0430c80fb1a1a 0x2c9c58641759766 0x179e1f28bc88887 0x50c0ac86f30b91) (w 0x3c42b384430626 0x2ecc5e0861901f6 0x110c606860a8887 0x110e0ba80fb05a2)) (w 0x134111891b17cd 0x24a4145827d177e 0x4d9782 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,8782530966338077492384473463119886),(34,65289927187896921448718471),(35,65289410570967669760229511),(38,21194271697016797175663689691516349643314109431830),(41,27203266064684118037340166),(48,1753174),(64,515044717463179285298995609736),(67,133605495619799),(83,252219173399347217),(102,53199119357155448965939336),(103,990879889489027212),(112,64383048328715367900954771),(115,224856839168034),(122,133597777149982),(123,1012654900665982928595003260938),(125,9187320822455002652810),(126,117659959230487),(133,118477903405421912725274630),(145,310374242490502703344517289643383903584392),(164,19948530537361227068293126),(165,27203266064684118037315590),(175,119859250954395),(176,107214867234971),(178,71032767692543465094471831),(179,7158178969948368552070),(186,9187582033432682061975),(191,842269899086766219),(193,1288047087694594070),(194,1288047087694594062),(195,1288047087694561294),(196,1288046537603203086),(198,1288055334098952214),(200,96722736412686113271300128),(202,1914087023150121030),(214,80273610948643),(219,873790146729820294),(220,873792345753075846),(221,873796743799586950),(222,124804368777350),(223,222108060024866),(224,7158133933400661246086),(225,10552627581334896435214),(226,873797843311214726),(233,107214464712872),(241,202317321011297),(242,436899197002973215),(243,10847144907794660253702),(244,6125540270296067348019052877791266),(250,1040455772226789511),(255,819750800968704134),(256,1035937327380496551),(257,1035927981128999046),(259,30831297969689458991448070),(260,1508759207657734176),(261,517290344560659511102323449399971143950370),(275,264949393987743655112111964166),(276,8486497687635838435522),(277,163834346430474),(279,96218878451851),(288,8707921672960638042284),(289,1053937981860438154),(290,8633913992795529773222),(291,1053944579064422538),(292,1053939631262097546),(294,1067478468093370536),(296,129206173704365),(297,1941645),(300,8929264587446643253417),(302,130872972157180921396854798),(307,100067437764751),(310,792729752825872427),(316,53330005327897),(319,6979706897),(325,11879694480),(326,36573806387904480635379734),(327,6457135138404014801035),(330,168228903346194),(331,168232929878034),(333,968375087236817043),(341,837769598330101906),(342,1089971177462849682),(343,1089990971020664967),(346,616567288136468207895427080342),(353,168229104672791),(363,828762947891413043),(366,842270998598467723),(378,282280555275775397087943393298),(379,136354475212833),(396,1914089222441812010),(409,9003105606939157643476),(423,13208337187768711700553),(427,100957333674372041076719688),(430,16241279009),(432,117661167575174),(433,126457260597382),(434,126458200121478),(436,123157516566561),(444,7416487435122425118868),(447,118211527385238),(449,435805674616520401644369838214),(450,1094502817254269129),(454,247615514129579596624601300998),(455,1089973926376145066),(459,12765628834200420605963),(460,100957481266341228285886534),(465,119860459298954),(466,128656552321162),(467,128657491845258),(474,1630361895557636173),(475,7564079388915934544008),(478,111611974221965),(479,50583642456090),(482,128657490796574),(483,133603213631627),(484,1094502817254269082),(489,183623811153990),(490,183623811153934),(491,183623811121166),(492,183623408467982),(514,19109680895795185690677187267669344262),(515,7017998479299053705291418459914246),(516,916177787583101432530488442964),(517,12470512451469814947858),(518,12470512453668838203410),(528,981902380739747986),(529,1089988771796639890),(530,1089990970819895442),(531,1089990970954113170),(539,959382731456159922),(541,10470162465),(544,69521389070625237620031682),(545,9187320822455002808471),(551,1540279456911474758),(552,1540279456911474710),(553,1540279456911376406),(554,1540278906820018198),(559,118761685803158),(568,1657453312712507422),(571,8670987639222433071242),(572,123314123386405014953541657),(573,599232802892935526924194168989),(574,1585333595798052896),(576,1116978479696191577),(578,2434136767347830231678982132613144),(588,118761684885527),(589,9187505488733100589209),(592,8929215044004330766538),(593,1117015867454570701),(594,532372856547274895651708911754),(597,810742502202146832),(599,17594266632209),(601,1558296054712647754),(602,12765664863547799822362),(603,1558296054712582170),(604,1558295504352788506),(606,127248408177052279909048358),(607,1094503367077224661),(612,986403780672307293),(623,1058452574858985606),(625,8412710713539151020189),(629,1585320401054597152),(630,53332421115935),(631,3023201),(632,12766200827087896141906),(634,1585320401255530513),(635,3579060207452397428761),(636,8966176086144348250259),(637,29319845686869884500394006),(638,100953940049993600305070094),(639,74961924229789240857280646),(640,12550594707),(641,10551929449170115747865),(642,10551929453568162258958),(643,24696946705),(647,4427691511731091472418),(648,544988887400505424),(649,1585320401323098144),(650,1585320401323032608),(651,17594266599438),(654,14508844000472858901004302),(660,194620672491619),(661,194621209362531),(662,194621209395299),(664,133605831188693),(665,16242229475),(666,16242262243),(677,102816485187731),(678,1058442681200550027),(681,13208337187767973240879),(695,111838699131638170830815314),(698,13282196222757367775272),(702,136355080093864),(703,75264635318065311360942248),(704,136355079848104),(711,601708682971479263127449272524),(721,1058458625931321514),(722,1067481765285863566),(723,15906717868),(724,15906472108),(725,1040455773099180175),(736,10847144907794660253719),(738,1044962121572802695),(739,2066251526631850164238),(748,13872496542212319518776),(751,1675405039932162132),(754,517972787932479526),(755,15033565265),(756,136355885252788),(762,66528171720760),(764,1288047087694594065),(766,1121529911972405426),(767,9150548930945954291766),(768,873795096478441611),(772,65289853522512868277403784),(776,73148646149317537614151818),(779,432),(782,14351864145614343323654),(783,1666398390298755122),(784,14499438098204019736582),(785,15033909281),(786,213311967002658),(787,4206308036808745959447),(788,14942159955973048975366),(789,15089733908562725388294),(790,224856839094306),(791,1508763056686546982),(792,468418345470132256),(793,3514655),(794,3547439),(795,1657424728094998582),(796,3481873),(797,111526358554691710335696904),(798,463901001343385614),(799,1040455773099180179),(800,3383583),(801,30790016974870),(802,26296202859679909463449626),(804,1094477526137757862),(805,1612355193965133894),(808,3350817),(809,36574027811892556764487714),(810,544983387359035417),(811,220458792583202),(812,14499591248083033849922),(813,3187043),(814,16309330098),(815,3186983),(816,133603750527158),(817,11437373169657520209951),(818,12618090917005437362198),(819,66528238829624),(821,3350827),(822,9150625516330419536014),(824,303),(825,66528238993512),(826,6510280736),(827,3186995),(829,11326598117525976858630),(830,3383607),(831,534854175943384603354314457224),(832,420),(833,59380809154602),(835,3547447),(836,13577623372555369635894),(837,80273610948709),(839,166029410222111),(843,3547457),(844,66527433523256),(845,4021768550024229486626),(846,3219787),(847,14647165200672710262850),(848,129207784677578),(849,1121523315976298665),(850,15052993570294320398402),(851,118207567044679),(852,80273610948638),(854,1585320400987529296),(855,1035908187906162790),(856,1117015863091470423),(858,1121523315976626377),(859,14295900304),(860,416),(861,3514703),(863,3187027),(864,195170025144354),(866,824256049930616982),(867,66528238952536),(868,428),(869,1121529911972421813),(870,116010826260627),(873,1040432681274704047),(874,7181451306),(875,424),(876,2028466291749516060052333485178886),(877,1012735900393173226457181380626),(878,3514715),(879,846853145309220565352855535686),(880,1089951383434608754),(882,8966176093294126874824),(883,986403780672577675),(884,413),(886,85771705991302),(889,17594266632214),(890,118761685377159),(891,481941791085092944),(892,24696913997),(894,183624683593798),(896,36271648796553706417479720),(897,109414243783225349371682914),(898,1022419930287661190),(899,3416427),(900,1031424380426772503),(901,3481963),(902,8633513126240614350878),(903,55497419007053436558229601451265015874),(904,1116972981198831736),(906,13873608934619888418864),(907,1094495670428459155),(908,6752183951195412414550),(909,1053922586415644778),(910,1504258906900848714),(912,8301872591221211717663),(913,1117021357562339383),(914,3449203),(915,96218677297201),(916,1058470171944280203),(918,125903880405126),(920,8486475169637500256450),(921,53332220182560),(922,133605831123122),(924,7181500496),(926,15705358563),(927,10551929453568162258970),(929,972895727415115923),(930,1504258906229702670),(931,63779392733266),(932,100953939833753197487767566),(933,7785513052),(934,109962371203209),(935,116560246309013),(936,66524144861216),(937,133056142303399),(938,136355885252793),(939,1099011913835536565),(940,15975272211790069809183),(944,396364600662482975),(945,7181041681),(960,684627416971264024),(966,24696913937),(977,122408203798455938494070850),(993,7181303856),(994,96768768655499),(1008,8412701696994047139994),(1009,102266997989527),(1011,819735405792378934),(1013,102264380407942),(1015,3357699279667662995487),(1016,8966135553199758000274),(1017,963869287847886934),(1019,981864992377716826),(1021,1008886590141939808),(1023,3813882065300745560858799776979027927192846367),(1024,69823509818040105039192202),(1026,26391433527334),(1028,13873608934620694151271),(1030,463901001410535438),(1032,126455515504777),(1034,8560329705972183711912),(1035,28723388447),(1036,2730433392477196206094),(1037,96768768655375),(1038,31133049948863736691679246),(1039,63140763971218915807341201539184787522),(1040,8966176086144348250251),(1041,601709892008019875145216262338),(1042,3288653839),(1043,1121529913046376658),(1045,8929061901822569136274),(1049,450385254390497290),(1060,963872585040011353),(1069,8929260079450847641622),(1071,17594266599441),(1089,75263934134590289566924945),(1090,117570471175457090184601610),(1120,1094495120471548102),(1121,11678122033),(1122,183624952004678),(1123,1026919683100868776),(1124,196819561537571),(1125,1094495119531794579),(1126,12618090908207934595091),(1127,3383655),(1128,66524144853024),(1129,1117019166458323040),(1130,136351858475181),(1131,2066251526631850197006),(1132,12550815771),(1133,3449209),(1134,1094503917638443206),(1135,8412692696941886718105),(1136,1616858793659269168),(1137,1585320401054597151),(1138,1693419988130259032),(1139,29319698112917294823981078),(1140,9150675058121719349304),(1141,4464580488031405129753),(1142,66527366414392),(1143,1094493471136465043),(1144,8633913992245169733770),(1145,9187505488733838868674),(1146,7785504860),(1147,8966144543353965183130),(1148,3481959),(1149,128657893703713),(1150,119311374540934),(1151,202317321011280),(1152,9150625517433353994438),(1153,202865264607246),(1154,1094475876802961555),(1155,3547423),(1156,1058448728514674830),(1157,11142297321521979711530),(1158,12550619179),(1159,1094477526137757846),(1160,8744526850458294542350),(1161,133603213631658),(1162,175925618925600),(1163,66527366348848),(1164,480377259277109102104450130071),(1165,14508844018487257410486286),(1166,19949268501703615915835398),(1167,73148498570861897797746822),(1168,129204092256286),(1169,108205613165563492789141574),(1170,15839617219),(1171,71032730844111107171762350),(1172,15033565217),(1173,544984488548368416),(1174,1044962120431952007),(1175,8965991420966902775942),(1176,1396182408629731366),(1177,118211795427475),(1178,1657391190573965353),(1179,100616656593031),(1180,3023207),(1181,13577857603715317104687),(1182,247617327407619545277181337634),(1183,1044962122311065775),(1184,963850593868234838),(1185,3514721),(1186,569521335145023207765188346050),(1187,3481935),(1188,3449143),(1189,25840670990358),(1190,1094495670428213395),(1191,86322065752154),(1192,104581012674759264445906970),(1193,30226244885683271100596258),(1194,96768432914478),(1195,202317321011248),(1196,3481903),(1197,1121523314097250473),(1198,64080595611984007657504902),(1199,14765744323),(1200,3449175),(1201,3383639),(1202,2028466291749552949036331521163270),(1203,1040450275608289415),(1204,48384350666774),(1205,1040432131183337622),(1206,9150593984536427307062),(1207,436896997509955606),(1208,3416445),(1209,1117015865104793657),(1210,14315123807345938333762),(1211,12550815883),(1212,58830046847002),(1213,7932924192900087103622),(1214,14430003350),(1215,1062978718233223343),(1216,96768164479022),(1217,1094504467595583658),(1218,3383631),(1219,4427691511731091611682),(1220,3416411),(1221,1044962120432017583),(1222,2730433400723600564246),(1223,1040432130981970062),(1224,599229175709544711929784885387),(1225,15503745190),(1226,1612355193964904486),(1227,10470228001),(1228,8486313016408595423303),(1229,123159932805150),(1230,1053905541636317214),(1231,1089999759597133854),(1232,8634112177563386011744),(1233,247615514018863101733507317766),(1234,1040455773166362759),(1235,8486322025807343861928),(1236,1288047087694561297),(1237,53332488683552),(1238,517970588104065111),(1239,911160140452124439793574936610),(1240,842274297670213779),(1241,3481969),(1242,233653200879664),(1243,53332421574688),(1244,1508723469435715601),(1245,129208119345182),(1246,3383659),(1247,8523368657782637453447),(1248,12323397936960361390094),(1249,128104850071694),(1250,6494024117452704669832),(1251,123160135155913),(1252,129205167022126),(1253,65289669010057027776749704),(1254,102816753819802),(1255,16624574905800796888285198),(1256,2028448957264014187361744988487686),(1257,1058448728514699406),(1258,136347294523422),(1259,3416435),(1260,14497276099),(1261,1612380482732572742),(1262,8412701700842472407194),(1263,136351656902713),(1264,333283966692048913),(1265,13208332681419566800943),(1266,129207784136843),(1267,129207784038539),(1268,1441218404903419936),(1269,123159932780577),(1270,184175177629744),(1271,9150625516331694743727),(1272,1089990971155439762),(1273,136352528539703),(1274,66496823744058005491163275),(1275,136355079848117),(1276,14698438810),(1277,247607957162421707148131229706),(1278,1693481561116835896),(1279,7416487435123968778406),(1280,1504246260704862239),(1281,12322888959833321889823),(1282,1094495120404332698),(1283,202317320814640),(1284,3449191),(1285,68917073748282960992985282),(1286,118211594215559),(1287,1585320401255899168),(1288,118211594494102),(1289,120410617782426),(1290,99517681959056),(1291,8412728726839155589314),(1292,8412728729038447247554),(1293,1711434386572664924),(1294,13872496542212252172313),(1295,8965991420966634496134),(1296,69521167570066619963170950),(1297,1012654900665982928595003195398),(1298,1094477526070509718),(1299,1094477526070542490),(1300,120960976511003),(1301,58830046847058),(1302,129758144512139),(1303,1117019716349272262),(1304,1094495120471548054),(1305,120409073991837),(1306,213858098962442),(1307,1094498968963555482),(1308,1035943925054292115),(1309,183632468164622),(1310,1094498968359362743),(1311,116011027546259),(1312,828762948898070675),(1313,117657945956491),(1314,193520556769312),(1315,16617236416925606785221221818539524102),(1316,990912328638898323),(1317,1288055334031802390),(1318,287),(1319,17044175241230),(1320,127007620407462),(1321,8634067138824709439682),(1322,199018786078794),(1323,109412682498185),(1324,128108541313191),(1325,8412728726838417309849),(1326,14942313113000029519938),(1327,1878051077896093722),(1328,68916704768357243251392650),(1329,515043509127709532471063355532),(1330,1630431714545983518),(1331,58639802162356030840946826),(1332,202318260568105),(1333,8966176092743229816966),(1334,1099011914909311159),(1335,6510313560),(1336,1657384043413250121),(1337,202317388062767),(1338,369),(1339,193520556802080),(1340,11437526317883373985814),(1341,1612345298024865865),(1342,202317388120161),(1343,8634062617628936134794),(1344,1067474068704567444),(1345,53332488618016),(1346,534855084408654759800486330503),(1347,129207783759947),(1348,12507189738243388162054),(1349,1040455772025577647),(1350,2028456387322249135360833805762570),(1351,8486524693838090854554),(1352,842273746773524627),(1353,1044962122311319752),(1354,3514711),(1355,109413756493959),(1356,517964540790104090),(1357,11143175551486863466534),(1358,824258249557745814),(1359,968376736504135827),(1360,65288746528717261354746001),(1361,75263602025646816876478609),(1362,166035919855658),(1363,183632468197446),(1364,1040428282691068039),(1365,199018786078811),(1366,127558852821031),(1367,118761685926023),(1368,12765664862997775466522),(1369,819754099772031030),(1370,1040432681274515591),(1371,1094498968963309715),(1372,129758144053347),(1373,9150638968851158327395),(1374,1058469622188753101),(1375,101167350997015),(1376,1121523315976364201),(1377,1121529913046130869),(1378,127000640020519),(1379,1360182748199043086),(1380,8412683683695116361863),(1381,116011027349651),(1382,14161502355),(1383,2951812335760220307470),(1384,1117026313418997970),(1385,1094503917571113162),(1386,127008962429102),(1387,7158129430352400441490),(1388,247615514129584100224161562642),(1389,12618090910408166268950),(1390,2435177406953227894790),(1391,1094477526137757831),(1392,133603213631642),(1393,12550619187),(1394,12549775387),(1395,66498742309027761852973196),(1396,118211594018951),(1397,1008921775722152029),(1398,2744641),(1399,13873608934620693921833),(1400,208914994782300),(1401,12618090910408166268998),(1402,68915929865478614002499726),(1403,8929206035155875692742),(1404,1666456668710273139),(1405,1612413472376422503),(1406,74962366992199753001500882),(1407,1094504467595583690),(1408,972895730301067417),(1409,9187505471138766872729),(1410,14497112150),(1411,119860459298963),(1412,202317119627312),(1413,3758489632),(1414,15033663521),(1415,1058466873409249419),(1416,136355079987377),(1417,8486340043495864393742),(1418,1058470172011749515),(1419,128657558823059),(1420,127008761258150),(1422,65289927079803932852248712),(1423,1040450275608019079),(1424,972895730502393991),(1425,6510313504),(1426,133051376935029),(1428,129205166907531),(1429,1062978719844090065),(1430,36574323072387726801436706),(1431,8929282601297611768013),(1432,16617195862012337758510131421869432850),(1433,74962366992199753001402566),(1434,1117027413668823244),(1435,116009685147786),(1436,102816082509963),(1437,1585388571379499040),(1438,7453326878971850571822),(1439,1360181098931675150),(1440,1013428126947156118),(1441,4464603015927093018658),(1442,127558851551271),(1443,1058448728716075162),(1444,136351656935481),(1445,1094503917571096746),(1446,199018785882154),(1447,1558304301117038618),(1448,202315508850736),(1449,122407096840658888262115334),(1450,8412728729037172129949),(1451,133605831155925),(1452,8965991420967171367046),(1453,129205167055002),(1454,1094503917571219669),(1455,124807925784691),(1456,120960977551507),(1457,1630361895557619754),(1458,8670987648019666911370),(1459,8670987648018593210506),(1460,133603213394067),(1461,62871485144761566481203340),(1462,1121529913046163637),(1463,4206154914420542750726),(1464,12550750355),(1465,8265118744350733107257),(1466,11437787517865735675935),(1467,127008761233447),(1468,7969961822627082592394),(1469,8117490741966982586522),(1470,468418345470124064),(1471,1058442131310518414),(1472,873796744135131270),(1473,8966135548799832473746),(1474,1035946125889290374),(1475,8486488680434569994374),(1476,1094498968963571890),(1477,1094498968963571893),(1478,73450582456316567458594962),(1479,1040432681274695830),(1480,247615513354622668202083311622),(1481,7158124910807975280774),(1482,8523413684433464967302),(1483,1062238995113066030127984623630),(1484,1612398074918617126),(1485,13208904651217364893726),(1486,11807033199947459985440),(1487,199026839216219),(1488,164383699566626),(1489,63779392602162),(1490,3758481440),(1491,1058470171944501402),(1492,127008760782983),(1493,1693419988063158328),(1494,1666430276538884178),(1495,1040450275608436886),(1496,1040455769877831815),(1497,9187320822455002849431),(1498,1089992620221554834),(1499,8486511180284925698087),(1500,1099011909875818634),(1501,517972787127312415),(1502,129207784546474),(1503,9664061455),(1504,1425454),(1505,1771099121151472033814),(1506,7018560560291902968519430714376214),(1507,50032745693198),(1509,12617969311018801094687),(1510,1058469622188712090),(1511,581900431904289392926215250055),(1512,616555801939071663091001532552),(1513,183624952004622),(1514,1089970077414260850),(1515,102266662387880),(1516,8412526042313250930856),(1517,85221816000646),(1518,873801143859667114),(1519,873801143859667117),(1520,126450682683407),(1521,126449676247070),(1522,133055739748507),(1523,98967590600734),(1524,1657403834689257502),(1525,824256600088977543),(1526,1117026313418776754),(1527,136351858450599),(1528,1040455773099180166),(1529,1094503917571063974),(1530,1094503917638443174),(1531,134156727574675),(1532,127008760971335),(1533,995415378779332754),(1534,1053962723422060682),(1535,6862977020473640075402),(1536,93469629595694),(1537,68009641239055374371422353),(1538,833266548525547670),(1539,224308023312483),(1540,1099011915513651410),(1541,1504261105521393734),(1543,8966153565944704819334),(1544,8634062633022300250250),(1545,968374537145409671),(1546,119857237205085),(1547,8486321992267675230262),(1548,435806883542358030672054009992),(1549,121510666248348),(1550,123159933321309),(1551,120410080764051),(1552,15704367134),(1553,7969961829223346929810),(1554,1040455770549117063),(1555,792729753027223687),(1556,56523923687580200839815198),(1557,8412728724089973784721),(1558,96768768532615),(1559,56221839824645732097507474),(1560,1657391190574424112),(1561,1657391190574424111),(1562,65289410557456870878118033),(1563,58829979648014),(1564,8117553796211801292946),(1565,102816082534539),(1566,7158178974346951868550),(1567,247607956904198815313656274958),(1568,990912328639144093),(1569,616567588965839938867956891782),(1570,136355079987368),(1571,15369764897),(1572,1094503917571219657),(1573,12148154542),(1574,9150679559526484951190),(1575,74961924229792541808378024),(1576,8523413676186255278230),(1577,1288114707726852118),(1578,8043744303020015943879),(1579,1062978719844090060),(1580,1288055334098952218),(1581,58830449360938),(1582,1117026313418735794),(1583,73146875099735434166681735),(1584,66194370657973198062354454),(1585,13208386729564038815782),(1586,96768767614991),(1587,224308023345251),(1588,119860794843274),(1589,1022427079931912326),(1590,109411771653784003861135400),(1591,1117019716348870822),(1592,1612380483940573271),(1593,85222285762590),(1594,7181443120),(1595,11437233557518913028111),(1596,1117025763930816617),(1597,1117021365884239977),(1598,34458075460063491642376224),(1599,9150404814659709632569),(1600,8634098664021563957402),(1601,8117337594290481823883),(1602,981870491076845706),(1603,335),(1604,968375087236792473),(1605,9150679559526753427591),(1606,13651113095330339184727),(1607,68917073748281861346967709),(1608,136355684065397),(1609,9150675030637351862389),(1610,124806650757288),(1611,8412557571359201657000),(1612,1026919682631073959),(1613,59380809293866),(1614,133050571571281),(1615,27203266064686317664616463),(1616,1116992770998689846),(1617,1693419988130259000),(1618,1058452577610760367),(1619,856725237389530740534217719834),(1620,15772180667),(1621,1099011914909573335),(1622,1094495120471548039),(1623,990912328102273181),(1624,1058466323049701515),(1625,8670811983992216232071),(1626,68915671629080378624761991),(1627,30226244885683271100669986),(1628,842269899086995622),(1629,16710893598),(1630,6457018031068129869854),(1631,599233709255209286277610487951),(1632,101167351849095),(1633,1878064824006230066),(1634,129207784317098),(1635,130871532847269110891069454),(1636,123314123386405015691821122),(1637,968375087236792467),(1638,1040432681274720431),(1639,1053963273782313099),(1640,66195846802871445708161179),(1641,1612345298024849446),(1642,127001244287006),(1643,7626485627525405692322358319448098),(1644,1837523629186359362),(1645,114856586588201142180347920),(1646,1094495120404078731),(1647,824254950418882710),(1648,102816082665619),(1649,1026919682631098536),(1650,828762948898177171),(1651,8486484121854260568154),(1652,1008926170479853643),(1653,963853886832238615),(1654,1008905284121591904),(1655,117660227665943),(1656,56630755123222),(1657,113647550457459571793002552),(1658,1035926881885814886),(1659,1630414672786972714),(1660,66528171884636),(1661,8966144560948835467414),(1662,11437373169657520111647),(1663,50180385245263533398840790894287929350),(1664,65289927305004256930644102),(1665,8560262142083443261511),(1666,1094498966815842487),(1667,123151745146895),(1668,614082943732197415374876303374),(1669,73450914497709894297575559),(1671,7932973744041330139274),(1672,128657893728352),(1673,554663031879159509960057061521),(1674,564568668108990981562980106393),(1675,101716705263788),(1676,62870562861605474578579596),(1677,126454038577185),(1678,16644989123),(1679,1099011913835569335),(1680,118761685672083),(1681,846816881224395287228716867654),(1682,8744693534779314937998),(1683,792729753027199111),(1684,136351924559927),(1685,1666398390298886194),(1686,1950125162796302374),(1687,842269349196734606),(1688,6863017558368784269427),(1689,11437526291494759424041),(1690,100059182391311),(1691,8560329705974331482306),(1692,824254950418817166),(1693,1360113478899417119),(1694,70126220951324129169359015),(1695,1094498968963342483),(1696,15369650290),(1697,1116992772810154000),(1698,7158165463545855164550),(1699,133056007438450),(1700,15052993577442286829634),(1701,486442092244361248),(1702,486445940870971424),(1703,981863890114289680),(1704,6899802945829347680396),(1705,8707921672962987212938),(1706,1053921483749416976),(1707,8043744286519219970071),(1708,1504242962169978911),(1709,15571148995),(1710,11677196303),(1711,11141234737),(1712,102815948292235),(1713,119857237680263),(1714,30226724577590381214236706),(1715,119859250946183),(1716,15033630753),(1718,1094492919233421465),(1719,65288783476248604570755222),(1721,1008859096243503126),(1722,1657453312712908830),(1723,127004733890631),(1724,8707921668563799457930),(1725,5608458770086332391440),(1726,85771571437601),(1727,13208413755560050876503),(1728,1116994424628740273),(1729,65289853400915678606860424),(1730,98967590600860),(1731,1053962166686457949),(1732,6789122479188201341017),(1733,118211594076249),(1734,1026919682966642856),(1735,13873068562593491091512),(1736,74961924229782645666807942),(1737,12482633743),(1739,8965959893569615552647),(1740,986403780672282771),(1741,1117026313419038930),(1742,8523418197380820164758),(1743,202317320814639),(1744,13873041540993713643608),(1746,5030636815415312259349856510435528),(1747,1058470170803527819),(1750,65289927187904618030137497),(1751,1657391190507315248),(1754,1040455771018895529),(1755,85771571437649),(1756,963856092365594713),(1757,1094495120403849351),(1758,1035947767103152199),(1759,1504258906229186574),(1760,9150625516330956480680),(1761,129205167063215),(1762,13355929156954108542991),(1765,1058442681200779406),(1766,4237642502640841575404974045994401460188938274),(1767,1094495670428688586),(1769,968376736571383955),(1770,68915671633582329186009230),(1772,1504258906900848654),(1773,166029410254886),(1774,990912328639283339),(1777,6752197461994294526038),(1778,74962366776000577105117318),(1779,8929174493463661822102),(1780,2031713),(1781,58639802099289691528446086),(1782,7158178974345274146950),(1783,102814740209694),(1784,55616380669045303061651592),(1785,945838393240854617),(1786,5792971277609987088524),(1787,126450683093025),(1788,657601420891791393),(1789,842258351462817825),(1790,8117382642381584810124),(1791,129207784300683),(1793,121510666264714),(1794,7158178974346683564166),(1795,133605830647955),(1796,13355960682153648021546),(1799,202317388120111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575824 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252c3e9899b0e19 0x62c6898b0c8b93 0x1224076804d0b92 0x264442d81150926) (w 0x3c4305855f08ce 0x13629a8bc1000a 0x3b60c580b51251 0x35cc0d08c151505)) (q (w 0xfd41a08af7023a 0x271405c83db13ba 0x1cc032806b01e2 0x2fa2244c00506c6) (w 0x2efc663891b0e3e 0x874076848904fa 0x231c2bd85790442 0x1342b385430c06))) (q (q (w 0x8cc11f806500e6 0x110c112806b0616 0x18645d98bc102ea 0x3c414c82a3054a) (w 0x13607d82d505a2 0x3b60ac81511839 0x1f644cf8cc30d71 0x279418940fb8fba)) (q (w 0x8ce11d859682eb 0x261a168c3e907ad 0x1d92221c5b306e2 0x273467144898116) (w 0x1c9c5e044938426 0x2ffa2e4cd9f140e 0x7e45f880051752 0x1c9e06d81b88e1b)))) (q (q (q (w 0x216e5ec81eb0489 0x29624c8c9610d01 0x13416f45598ab2 0x29661fc844e93bb) (w 0x2c6e01c80371449 0x28f2593c0311b2d 0x2ece0dc81bd065e 0x144a5e4c9130a02)) (q (w 0x41c0294bd988de 0x22c4d480a90186 0x277416c40538bf2 0x27761a88a588153) (w 0x7c60f882ff0151 0x294e615840f14a5 0x93252cc3c71791 0x22c3bc424d8a8a))) (q (q (w 0x107c20c811c9793 0x10646ce873c823b 0x345dc4be99712 0x290617c8a409773) (w 0x2e1a510c0071441 0x443004b87800e 0x300e0d28c028c03 0x2b225bcc9d916f1)) (q (w 0x3453f4ac98676 0x1cc64ec873094ff 0x34da114c33d0451 0x74c57a4c0d9ab6) (w 0x2466185891895eb 0x291a220c9d90881 0x11146914a47864e 0x101619384049987))))) (q (q (q (q (w 0x9ba4a2c9d91289 0x17ac6f44cc78476 0x2b2619f8ac89a1b 0x29a114c3390451) (w 0x17ac47440a78326 0x344e24b8cac91d3 0xb72691c21f0ac5 0xba43e342dd82b2)) (q (w 0x35ae4128cfc9a6f 0x2a9a40dc2751035 0x16ec5b14aa78716 0x17543334d718972) (w 0x26c6e58bc09ae7 0x36f443e4d958106 0x265227ec4fd07ae 0x1f3c3ef87d917c6))) (q (q (w 0x3676200861e9b2f 0x21f43b68dbf1125 0xdee1bd85589b47 0x36fa2accdb90e65) (w 0x321c27e4da9990e 0x131c4a787a889fb 0x1d126d5c4a7099a 0xf52317c3510c5e)) (q (w 0x1f8c2e84db18d76 0x36ce2d48c568fc7 0x36f60c58171132d 0x5da6dfc2e90c85) (w 0x18e0b1815f00c6 0x57e3c382f310b1 0x2f026e3c2ed0ccd 0x8c44d34dc99a5e)))) (q (q (q (w 0x107415485d2934f 0x1b1610886c49b97 0x6126e8c06902c5 0x8b41394a4d949a) (w 0x375e0418bbf1782 0x1bca6efc99b1505 0x26c6e44de181f2 0x375e0418dd71b93)) (q (w 0x22344508d111935 0x382e5b782cc9c03 0x24aa17ac42b05e9 0x34dc3ef4e0d8506) (w 0x384e694882c9c23 0x38563ec8ca30fbd 0x316270bc2e3027d 0x17a262cc6c90c66))) (q (q (w 0xa0c3af443d887a 0x37c60878df09c33 0x5c258ec8df1639 0xd44227406380c6) (w 0x131c5da84ca9c37 0x1654126859a976b 0x148c5168d52849b 0x20f408487d89aa7)) (q (w 0x387e1fc84509c3b 0xf626becd7d0f65 0x6f42e94e218106 0x11842628b8101aa) (w 0x373c20c8aaf0742 0xeb4192870e9c47 0xd4470e470f87a6 0xa3a712c451089e)))))) (q (q (q (q (q (w 0x24e4325428f847a 0xf846a449399862 0x1f7a289c51309d6 0x3224713c77d05e6) (w 0x90c4894e2985c6 0xa1c5f34243878e 0x33dc60f4e2b850a 0x326c35c87d10e0e)) (q (w 0x2f743ed8c21044a 0x38ac3e68c29194a 0x33e42668dbc983f 0x287c18887dd01a2) (w 0x30844cb87df029a 0x30a600387cd0c32 0x307a67bcc9b0fa1 0x4944764c1f8392))) (q (q (w 0x7dc3e382ed0596 0x1a044a4827103aa 0x1aa404f86190fbe 0x30ec3ec877d1852) (w 0x36f647687de85db 0x35a2176c2ed1ad1 0x5fc3548c299852 0x5b2176c2ed1552)) (q (w 0x8e403a830d0566 0x36f43ec42b382a2 0x3f409289a50c32 0x1f1c29a82e70c86) (w 0x1df414882990542 0x38ac15986a91ad2 0x496614818b05da 0x267c2b3855f0fb1)))) (q (q (q (w 0x1c1c4d985890b66 0x1f6c29a86b90dae 0x23dc0aa8cf68567 0x8941328c210566) (w 0xbb413a8125061e 0x49660f87d70fb6 0xb9c16386870c2d 0xa6465987c703aa)) (q (w 0x53418786a90522 0x32945ad8b291c56 0x1f3412b81251242 0x3312092c9970efa) (w 0x38ac18786a9179e 0x24846528b2916e2 0xb22159c7cd04ae 0x252409b80f10636))) (q (q (w 0x1f1c3548681007e 0xa4414c829f0562 0x1f6a176c0e90316 0x8940aa87d11936) (w 0x3084176830f0622 0x4943cf8c3b0566 0x338465e85a4824b 0x2f9c116807b04aa)) (q (w 0x62c61d81251c56 0x4963cf8c1f0566 0x33212ac0e31aa1 0x65436b40cd807e) (w 0x27b43a241958a4a 0x27a445e42b38ad2 0xe441ea42ed907e 0x18e431980529243))))) (q (q (q (q (w 0x340a029c6d70d92 0x2ac1688567007a 0x26cc31c89470f1a 0x4e201ec28307d2) (w 0x380a055c13f056e 0x20c6e442b780da 0xd961b283888c73 0x1b624cfc633172d)) (q (w 0x3d24f4c091012e 0x1d9207ac9210e8a 0x64c3b649ed8326 0xa440848dbe972f) (w 0x7cc6918648979f 0x1efc36387b8983f 0x1f7c5f18b9a9853 0x1b244cf8a5e9737))) (q (q (w 0x267e04d83910d72 0x224a52fc27d0b69 0x226444a887d1afe 0x2a645728ba290fb) (w 0x2dc1454c3b8802 0x11d43be428b849e 0xc0455a4cbd8fbe 0x33de502808699c3)) (q (w 0x1dea607c007181d 0xcb42cd4d0385e6 0x354611d8d238662 0x36f61d583b30b0d) (w 0x24a40c78a5b0eb5 0x1dc63af87690ee2 0xdcc1ba863b0b6d 0x3544b54375935e)))) (q (q (q (w 0x14bc703463b854e 0x31466288c6e935f 0x122e208848b08c1 0xd646248b791631) (w 0x2d5c6804dbf8a5e 0x2d5e20883390e6a 0x340642a852710a5 0x1cca60bcc17107d)) (q (w 0x1aec1ec4dc988de 0x161450489e29c07 0x321c1ec863d0d02 0x19a4115458586a2) (w 0x38b64c884549c57 0x386a717cc870e89 0x2d1a718c3f91322 0x23e436b4e33925e))) (q (q (w 0x1c4c17283749c6b 0x1ba458588d10e66 0x166a0cec19d1782 0x1f1a1bac5951222) (w 0x180c517459b93da 0x31241a349118aba 0x138c52449ed96ba 0x134c5414b5d882e)) (q (w 0x38de03a81729893 0x8271cca750b6d 0x4e2044c27b0112 0x1814054427b8866) (w 0x22bc64688809c77 0x14e629f8539111e 0x22063b68d9d0ef1 0x38525cbcb970fa1))))))) (q (q (q (q (q (q (w 0x36bc45d4c8d93aa 0x325a45bc8b7117e 0x150c16f82e1043e 0x1e740c787de9b3b) (w 0x245c6fb88d29b5f 0x38f617b827d1c72 0x18cc7138c530625 0x314e13e86c91616)) (q (w 0x317a044c0890c2d 0x10e413d4c5f800e 0x2a5e1718a9684f7 0x28f43f880dd15c1) (w 0x8042314e3f854a 0x1b2435d8a009c83 0x3c1178bc11c87 0x9ec016879f0e32))) (q (q (w 0xfcc1f883471266 0xd244be844507b6 0x118421d8aa11682 0x62c08a8dad05f2) (w 0x1edc4cb8b0d0922 0x391618887a89b5b 0x10d45f2842501be 0x4544be8a1908c2)) (q (w 0x12446d687b70a46 0x21c586818b132e 0x25f429187b71432 0x265c2488dad022a) (w 0x19fa5f2cb0d0316 0xdf460d8359170e 0x148c230843517ca 0x36b408a8b410922)))) (q (q (q (w 0x2f964cb8b0d0316 0x28c0fc857d06c9 0x1c00682e10102 0x2a8409c867f0e9e) (w 0xcf424e804b0c32 0x265c586818b0676 0xd721b2cbe50876 0x1b7427884010eae)) (q (w 0x1ec412985990d92 0x10fc26e8435099a 0x296c1a3800f0a46 0x1e403b806500ce) (w 0x1edc5868be500c2 0x2f402580490176 0x1de21d89970316 0x36141258b710f51))) (q (q (w 0x12403b86ed1482 0x265c0c580bb017a 0x1a843dd40778876 0xf6432583910a4a) (w 0x1b2436b86bb11f2 0x262c3d887b906a2 0x148c2c08a19056e 0x1edc586818b1542)) (q (w 0x1e6041843b132e 0x4d44828b251851 0x4c4c5807f017e 0x1edc21d818b0b02) (w 0x2c3430c89971482 0x1e452d8cdf08ce 0x18641b287bf06c2 0x1edc5868be500c2))))) (q (q (q (q (w 0x340518997021a 0x2fac376407780ee 0x1da03cca41053a 0xa146ca862f07b6) (w 0x1cf40ea8c990ad2 0x25ac17082fd0f72 0x2fac0de810d120a 0x10ec3db87ad18ba)) (q (w 0x2f9403086190f7e 0x1de4cb8079161a 0x24dc0fb8bff15e9 0xa9c15286ed013e) (w 0x10ec4cb807900ee 0x38d44ca40778f6e 0xb643dc81d506a2 0x3c17c829d199a))) (q (q (w 0x1dc04e822f1a72 0x1efc21d89970f6e 0x2c3430c8be500c2 0xb6463887b880ef) (w 0x325c3d44079999a 0x34e400782f900f2 0x82a03fc09d045e 0x15a465184730ca6)) (q (w 0x14944f787b91b42 0x1eb430f85bf07fa 0x2c943d587a10f6a 0x328c4b587b8826b) (w 0x1e437682e3021a 0x1fc09a829117d6 0x25c44d988f911b6 0x1ae436b868113ae)))) (q (q (q (w 0x18403b835d164a 0x10ec4cb87b717ca 0x1de58686190f7e 0x1ea45e0827517bd) (w 0x30fa03cc9150642 0x7dc5e0809b04fa 0x1fe3d587a10f6a 0x241c5c78d5d0309)) (q (w 0x29dc03086eb123e 0x56407687b11532 0x2a43d9807f0dda 0x1864586879f009a) (w 0x1360a182a50f7a 0x1fe13e890d1009 0x1fc5e081f71c09 0x7543d682a3009a))) (q (q (w 0x1fe4bb804d8152 0x2bac5868db91355 0x2cdc4d88dd301aa 0xb6c01a807f0dda) (w 0x18643d980a9009a 0x1fe30c8b0c809b 0x1b52076c6011781 0x1343d441358a4e)) (q (w 0x18645658aea809b 0x186458687b31506 0x18643d983e50f52 0x186427687b28417) (w 0x2c3410581570f62 0x82e3d486190f3e 0x24f2125c59f1a99 0x1ccc13c84d907da)))))) (q (q (q (q (q (w 0x125c3bd819b1356 0x1eac3d087b508ce 0x1343d386190f66 0x94e6168bc08337) (w 0xb9c585827504fa 0x118c58681130ef6 0x82c376804d0f4e 0xaec2bf42fd8c32)) (q (w 0xd9621c80ef0392 0xd9409e82790ef5 0xdc1ad802d1abe 0x1343d382fd0072) (w 0x82c376819b0dea 0xbf213cc6190f66 0x1bb40cd827906be 0xa0c029419b8416))) (q (q (w 0x1d746db84a70f3e 0x2fcc65984271afa 0x1ea43d987ab0f42 0x672029c1fb0f5e) (w 0x1eec0298bc1011a 0x1e843ae82830f86 0x145a0cec5490f66 0x1e7c13cc09b0212)) (q (w 0x1eea17ec04d0f4e 0x14c04f8d5f0f86 0x2c3417e8bc103f6 0x18643d983e5033a) (w 0x13410586ed0f4e 0x38b2029c19b0f5e 0xd441fc879f0212 0x66c3d7804d0f4e)))) (q (q (q (w 0x3322029c0530f72 0x2a54172844f0c5a 0x1f0c3648b0b07d6 0x18641f287b2833b) (w 0x32cc17e8bc086cb 0x1ed4586819d0f76 0x18643d987ab0f42 0xfe402687a90f4e)) (q (w 0x357c1a4819b0f5e 0x1bb402980330072 0x6ac09f419d8416 0x6746db84f70ef6) (w 0x14c1a48037005a 0x1343d386190f66 0x66c3d7820b0dda 0x258c5e5879e80a7))) (q (q (w 0x119c1b284eb0dc6 0xfe40cd87af00a6 0x1ecc586804d0f4e 0x119c33a40538c32) (w 0x66e30c87b3161a 0x50c0cec73f0f3d 0x1b24541863315d6 0x1ecc586804d0f4e)) (q (w 0x2abc3d780530c32 0x14c10586ed0336 0x13630c87b307ca 0x14e60a841915d5) (w 0x1eca0cdcb0d1505 0x6ae03f86191646 0x82e13a827d12a9 0x30541d087bb0f86))))) (q (q (q (q (w 0x134039806d0356 0xbf630c87b307ca 0x305426381590f51 0xd9630c87b3099a) (w 0xf940cd804d05fa 0x1dea026c6190f66 0xc0c0a187a71bc2 0x66e02689cd05f6)) (q (w 0x1a3432086390309 0xbec17f800900f2 0x13417187ad0f6e 0x1e7c376807f0286) (w 0x30542638b6102b6 0x6ac26686190f66 0xc0c1828d8482b7 0x3e4346877b00f2))) (q (q (w 0xb8c3d686f30dd2 0x30542638143009a 0x6ac26686190f66 0x1e7c0ad87a700fe) (w 0xbf61b281aa82b7 0x1a3432085f90f3d 0x56c3ae82830642 0x131c0a1807f05fa)) (q (w 0x1ecc0d584cd182a 0x56e02682e30c32 0x34bc6ea82131b09 0x20c04d8bc10336) (w 0x1edc4f08acf0eba 0x56c3cf838b009a 0x66e30c87b307ca 0x1a344c28dd717a5)))) (q (q (q (w 0xbfc1678d8500f2 0xb8c30c87b30f5a 0x2734188815b0716 0x13403f819b0286) (w 0x14c28a41ab8f3e 0x18469082ad07ca 0x1a5433e89430cc6 0xb8c30c87b30d1a)) (q (w 0x273418882910c0e 0x13403f819b0286 0x14e0d587a70f3e 0x1eec112859f0d05) (w 0x9d45e08ca517ba 0x1fc0298321122a 0xe2c02682e30f5a 0x2ee4477404d82b6))) (q (q (w 0x13602687a880a7 0x148c36483db1b61 0x98455f818882b7 0x66e0a18def0136) (w 0x24e20d5c1c91429 0x1c4c52f42cf86a2 0x1c42cc86e90b3a 0x1f0c3dd823f0626)) (q (w 0x1cca17ec27d0f52 0x24321b2c27d1256 0x239417181e90336 0x241c31a82bf0bea) (w 0x66e374872f0c2e 0x18b42b982f10e29 0x1cbc0cd842b19b2 0x2c945d186e90e26)))))))) (q (q (q (q (q (q (q (w 0x1e843da83c70f7a 0x9f402687bf0f56 0xbf43d489770522 0x34cc4fd879e8337) (w 0x1ed432186170d0e 0x1343df87ab0f42 0x2d244bb829100a2 0x1343d4819b0f4e)) (q (w 0x185c0ea8d2c8337 0xc4c148806904e6 0x1efc3d4823912ee 0x66c3d2804d0f4e) (w 0xbf608a8b8e83d3 0x30a448f84490f5d 0x1dc4c78ba30de6 0x246414887bd164a))) (q (q (w 0x1e7c0a1815900d2 0x8e47028977078e 0x66c3d281e90f52 0x1402687bf0f5a) (w 0xf1c3d44077801a 0x37c7038e448337 0x174c15487a883d3 0x366c55741e983d2)) (q (w 0xd7c59b8564884f 0x2ec221ac427163e 0x2cb42d9443f806a 0x357c2b382050be6) (w 0x1eac3d0855f18de 0x236c5d4804d0f7e 0x13ae34989b30d22 0x7540fe8cfd0f4d)))) (q (q (q (w 0x1ebc239879f09d6 0x1343df8467086a 0x19f403b81e90dda 0xe467944358d1a) (w 0x157a275c04d0f7e 0x236c21a84eb13fa 0x1bb402687bf0d22 0x1ea221ac07703d2)) (q (w 0x7a4376804d1916 0x12f434044eb80ee 0x2ea40fd866c89db 0x167c53a8c3089e3) (w 0x1efc6af89090f76 0x198c3cf44f7809a 0x173c37a82910f5e 0x7542ea846709ee))) (q (q (w 0x252425e8ca30bee 0x1ee42b4868111b6 0x1e9c5a487a909e2 0x1bb402687bf09d6) (w 0x13b225ec07703d2 0x1ea464587a703be 0x2f0403b81e90dda 0x1343df8569097a)) (q (w 0x13b60fe8c5089d7 0x13de2af821f18dd 0x15f627b8bef17d9 0x3bc3a782bb0b9d) (w 0x1ebc475877b027a 0x157419e8b1f0ace 0xac01c8901145e 0x1e9c3df87b703aa))))) (q (q (q (q (w 0x1ee421f84ed0afa 0x1dc0f486ed09d6 0x30643ae457f809a 0x26cc48a878d0316) (w 0x180639d87370d2e 0x10d409f818b1229 0x17dc23384750ef6 0x71c10e87af0c02)) (q (w 0x31bc016835f0ace 0x15f42bf85650abe 0x2ea421f84ed1692 0x12f45e084eb0f72) (w 0x7a4376804d0f7e 0x8842c041e980ee 0x321c1eb4387870e 0xb8c16f8b48886b))) (q (q (w 0x35ac28244bd809a 0x1a5c48386870642 0x1e7c0828adc89d7 0x1e9c5a480c10596) (w 0x1e940fd81f90dda 0x1eac2e48d9f03aa 0x15f61128077009a 0x1774333842f0c29)) (q (w 0x1ba43a0862d0d4a 0x2ad448286ec8aff 0x1efc1718d031692 0x15fa2e4c077009a) (w 0x1ba438985b30ae2 0x17741b78cb68aff 0x15fc2d786730d32 0x1e843da857d1b7a)))) (q (q (q (w 0x1c4c02687bf0f56 0x17c34089490dd2 0x1b5c385858914aa 0x1c4c2e48a690b3e) (w 0x160c2cf873d0dd2 0x7a4292804d0f7e 0x16c40738cd880bf 0x1eac3d087b50b66)) (q (w 0x183c02687bf0ad2 0x1efc4768ca30862 0x1ba43978713009a 0x241408886ec8afb) (w 0xb8c6818b49097a 0x28242a881d50afa 0x14bc3dc85690d02 0x1343df805f0f76))) (q (q (w 0x17e0f4852500ee 0x2f2a0f4c2751615 0x44c376457d8d9e 0x37472245c9821e) (w 0x180603b86ed1a42 0x1e9413882750c61 0x15a41f284bd16fa 0x1dc2e4804d0f7e)) (q (w 0x1bd458f80390f72 0x17246f984630c02 0x1dc237848100c2 0x1206233804d0f7e) (w 0x12f4300cd5f1615 0x12f637a84630072 0x46401a8b490c01 0x12f637a804d097a)))))) (q (q (q (q (q (w 0x1ea472285010e85 0x1dc25e86ed1a42 0x185c275879e897b 0x1ebc0268b490f4e) (w 0x3612300c467097a 0x26c410982e300f2 0x1ba434687a91522 0x1eb43008a41021a)) (q (w 0x12f43d784750ef6 0x1e602687bf08ce 0x2c2a300c3e91c19 0x39c0d3803f1c2e) (w 0x1ed41f48cd90eba 0x3062303c7ab0f42 0x69c01f809f1a5e 0x9d413e875d0f4a))) (q (q (w 0x11d43bd892b1c1a 0x1efc23384bd0f5e 0x1bb424087b3009a 0x13aa30ac07700f2) (w 0x18be02687a71692 0x185431781110c0d 0x1bb423586170f3e 0x11d43bd807700f2)) (q (w 0x1efc23384bd0f5e 0x1ea424087b3009a 0x1bb223ac99700f3 0x328c3dc8b1f147e) (w 0x187c1488be51692 0x1dc2e4846107f2 0x1cbc592807908ce 0x1ef434087250dd2)))) (q (q (q (w 0x11d402687bf00be 0x17bc6e644758f52 0xec42da448185e2 0x18b434d86a519f2) (w 0x12042f98573063a 0x11d43d7847308d6 0x1ba4389872f0e82 0x1eac3d087b5164a)) (q (w 0x1343df805f0f7a 0x44462f407980f2 0x1ba43978da0863b 0x1ea44d886ed156a) (w 0x1dc1718d031692 0x1e402687bf00be 0x1efc02f87bd0bea 0x2652026c079009a))) (q (q (w 0x29e40ed86990896 0x185c343856905d6 0x1de2fd8c0880bf 0x182a03ccdfd0555) (w 0x106461c41db8fc6 0x176c294874685d7 0xe4431489a30dde 0x18640af44758726)) (q (w 0x6d45b18806897b 0x25e445045c98362 0x7541748c7c8bb7 0x20a449f855f1082) (w 0x1ce413e856718f2 0x14d4457880b0f86 0x33622f7c8bf0b06 0x16bc07386730bba))))) (q (q (q (q (w 0x167c45788751016 0x1d444f788408c0f 0x26c4148607116e 0x1b5c4d985830a6a) (w 0xd7443b8619117e 0x181c618852a8c17 0x51c01186290dde 0xf640c28517028a)) (q (w 0x202c30c88bf0c16 0x18cc1ae859f10ea 0xe444d986c90d76 0x182e36b870b1556) (w 0xfee26a83fb1455 0x370a305c60b0fb9 0x12ba30ac23b198a 0x1ddc3ee84af8326))) (q (q (w 0x1ef2317c1fb1966 0x14cc31786398e0a 0x18be11d83130286 0x1ccc26783e10d49) (w 0x250c50784791356 0xbbc58546538d92 0x1864451467d84ee 0x1a4604d80208d07)) (q (w 0x1f72349c27d1051 0x21d440586930d22 0xd7430b8829115e 0x1a4e0b581408d23) (w 0x51437980c70971 0xf5234ac6c90dba 0x13141c584cd0412 0x2cec26142098996)))) (q (q (q (w 0x2b3c320838b0dc6 0x8261048143030a 0x16d234dcb5b0d21 0x29dc1f286cf8c26) (w 0x1b8c389817f04ea 0xd7442f86e90eee 0x1b5634887dd01e2 0x20c13980351bd5)) (q (w 0x21dc37985170286 0xbd239bc0f10d22 0x25c5078a2b0db2 0x7944db84d306de) (w 0x22ec457880b112e 0x145c02a86e90dc6 0x30453f835d0de6 0x1f7407886d50dc2))) (q (q (w 0x1b8c1ae8a7683cb 0xd3460542f58dd2 0x316c4ba852b07c2 0x133c256861d0dde) (w 0x225c0a284d116a6 0x22ec45788751016 0x162a39dc6c90d76 0x1cec263838b0c26)) (q (w 0x1c2c0a18055099a 0x1b5c379851705ea 0x22ec07881e50032 0x1f7436a8737044a) (w 0xbc48441e586ba 0x3545a342f5806a 0xbd439bc6e11702 0x1a4443b86d503ca))))))) (q (q (q (q (q (q (w 0xbd443b873683cb 0x18e44f246d58d22 0x1a4417a86d50d36 0x3c41ae86f28c73) (w 0x1f7234dc7dd0286 0x1a440bf87771352 0xb5416688408dab 0xc340ea80f10522)) (q (w 0x1f7428b808304e6 0x8e407886170d0e 0xc361ae869b0d22 0x1b8406a88771bd5) (w 0x167c64d469b861a 0x18e445d8a7f112e 0xc34370869b044a 0x2104088879a861b))) (q (q (w 0x2c2c6a382e905e6 0xd743488c2d04ea 0x79618681e51146 0x24433d430d90ae) (w 0x3fc41282c7052e 0x202c3798185020a 0x185c343890710ea 0x9c411684928c73)) (q (w 0x50c34888b104de 0x2b9410382c68cf7 0x19ec0418517020a 0x152412b88af1016) (w 0x185c34382e30d22 0x2104585863904ea 0xc0c15e420785c6 0xc0416d463981d2)))) (q (q (q (w 0x100c0808bc48cf7 0x9c40ea8e0a8d37 0x145c0418055010a 0x1a044a4869110ea) (w 0x1cde158896a810b 0x352239dca2308f1 0x6fa3a1c37301ce 0x836457880b041a)) (q (w 0x83437487130d9d 0xd74541887514ba 0x184c2d8420d915e 0x1ba4389820d0d9f) (w 0x1b3a106c35d1506 0x1ba4389820d06e6 0x8361ae8a830e66 0x832367c1f91521))) (q (q (w 0xbf43cd420d87ca 0x1a4417482f31082 0x8442b142fd85c6 0xbf4221421d843a) (w 0x2c2c3e1859f0e26 0xd7440588bb0dd2 0x18bc30a47578a92 0x9d434887570c5f)) (q (w 0x9aa3abc88910ae 0x118c30a823b0ea6 0x146418688570ea7 0x2224348820d1146) (w 0x181c190430d8eae 0x186445f85ef05fa 0x222410688a306ba 0xc3445d86e90d1a))))) (q (q (q (q (w 0xc36106868285fb 0xf6c64e81a50a45 0x228c1ae830d0bde 0xc363de82fd041a) (w 0x215c34881e50ea5 0x1d5c444830d1176 0x31045e68da4861b 0x1a0e247848d02aa)) (q (w 0xd7445d860b0bdd 0x228c444830d091e 0x1a0c44b8ca5041a 0x285c17e87570d22) (w 0x22c443b8889061a 0x215c3de820d1146 0x1a44317885685fb 0xba463b8750861b))) (q (q (w 0xd7442081c30212 0x185c343890705fa 0x24fc65c8d9c8c17 0x394441462f83f2) (w 0x31f437082e70f36 0x8b40ea81fb17aa 0x9bc13886a30eee 0x20c45f86d5010a)) (q (w 0x70c30581090e7e 0x241c3178841040e 0x202c42b81e50c2e 0x834451835d115e) (w 0xc3429a82fd0d22 0x182c6a340858fba 0x2fc454b8b0a8387 0x9d417e844506ba)))) (q (q (q (w 0x14d40fc8565010a 0x1f740e18691061a 0x17ba042c20d1146 0x834451835d0c32) (w 0x185445d88b70c0e 0x1a4430c88bf10ae 0x1c4c299820d1146 0x1622042c0850dd2)) (q (w 0x2b420e1c59f121a 0x175c3634195832a 0x347a0f2c79d010a 0x277c3c3890f08b2) (w 0x1b1c47685d505c6 0x1e743cb846703ca 0x196c2b741e5891e 0x175c5a1862507fe))) (q (q (w 0x33e426a8952840f 0x1e4c3c4877f040e 0x15c410786810e4a 0x16f42928a2e840f) (w 0x1e3c55e83f908ae 0x1cbc39285f1040e 0x175c2fa86e90d02 0x285c1d48467010a)) (q (w 0x15242c187950f16 0x81e247879d03ca 0x81c599845715f9 0x121c246848f0f2a) (w 0x251c605420783ca 0xfa448086d70692 0x8343858b9e841b 0x38845b5420d8dae)))))) (q (q (q (q (q (w 0x2aac29289110692 0x1b5c1c889470e16 0x8343ad426f80fa 0x285c246877b04de) (w 0x147c24787950f16 0x81e10387990a42 0x83662084190d05 0x1e1a137c8f11781)) (q (w 0x1e543c58a17041a 0x134103878f0a32 0x321c60541e583ca 0x17cc18f85b6840f) (w 0x1dec2708086841b 0xc362128c2285fb 0x101a1aec5271555 0x7640f081bf16a6))) (q (q (w 0x1e0c13e809b04c2 0x1c1c1ae87990c2a 0x185c35c86dd0c6a 0x11ec3cb85330d92) (w 0x1e3c1b382fd010a 0x1dfc3bd84e116aa 0x1e2c3ca87930f12 0x76626687870efa)) (q (w 0xd243cb8b790ac5 0x1ce410385670ad2 0x9d413e8bc102fe 0xfc4529878f0f86) (w 0x7643c3878b0f2a 0x160c30c879d03ca 0x7860d2877a82ff 0x7640bf82fd8a46)))) (q (q (q (w 0x2d0c2db417f83ca 0x1dfc37487130b6a 0xffe214879d0f12 0x27c1358c6b16f1) (w 0x331c30a823b0a9a 0xffc13a827d1782 0x7842918c2b07e6 0x1e2c3ca817f0f32)) (q (w 0x18640ec878703ca 0x5fc1ed82fc82ff 0x1e020bfc1e503b2 0x2f046e98a670232) (w 0x2ca4585808905c6 0x1e2c3c987890efe 0x1e7414187510f0a 0x1d8c3cc41d98326))) (q (q (w 0x1d6c3bd828303b2 0x1df43c3861902fe 0x22c4e089a882ff 0x7865f9808483b3) (w 0x25d217ec0c90b85 0x2121ffc4cf09a2 0x3e40bf44079712 0x20d222cc0fd08af)) (q (w 0x133e41f8c1716c6 0x16ec268c5d30109 0x157a290c3f90a4a 0x123c398454d9a7a) (w 0x2862247c32f066a 0x1821c2c087070a 0x115c675456f88c6 0x22f461b889888af))))) (q (q (q (q (w 0x1b5c385835c8ba7 0x28ac30687468bdf 0xe4436b870b0b0e 0x2d6c0a184ae8c0f) (w 0x1c4404f87790fbe 0xc3c5ad806901b6 0xfa42e944af8476 0x182e2578b168ba7)) (q (w 0x183604f809d0e21 0x18be3bc81930fbd 0x1064050806d0dcd 0x2ce405046839b76) (w 0x17e40a18535134a 0x12bc34186c90c66 0x18343bc87df0c5e 0xe540a540a18c16))) (q (q (w 0x8e40dc8c5b0032 0x22e41898527044a 0x17e40a180c30142 0x214364885f0c66) (w 0x21ec40788790d06 0x129c25787df117a 0x182c306862f0ef2 0x17e40a18cbe8143)) (q (w 0x12bc3ef86c90c66 0x182c306862f0ef2 0x50c52646838142 0x42457088428d23) (w 0x222c341869110be 0x18343bc862f0142 0x2863ef80830c16 0x28425780830ba5)))) (q (q (q (w 0x167c4868c9a8ba7 0x226445e87bf029a 0x1de430684af0142 0x303c04240a18ba6) (w 0x174e7038b68895f 0x3844305ce191615 0x160410f81408c1b 0xc7c34c421f870e)) (q (w 0x1c4c2b883e30b6e 0xc7e03084730dd2 0x1d6a127c24f15cd 0x1df2317c75f031e) (w 0x66631781990326 0x4246ab84890e91 0x6cc0d789ce8c5f 0x32a443946838362))) (q (q (w 0x10042eb87468d23 0x1bf41d7874a8dab 0x25c31586b30732 0x1aec1e983d700b2) (w 0x16843a540598d92 0xe4c25c43af89ae 0x51434d46b3828e 0x1b8632588528d37)) (q (w 0x2804388cad907a9 0x260c042474b8136 0x1d5e04d87cc8ea7 0x21220cc4190109) (w 0xa84042429d853a 0x178e2f180848543 0x2122e7c5cf0109 0x174404245cd8b9a))))))))) (q (q (q (q (q (q (q (q (w 0x14be29780848ba3 0x14d23adc92f0109 0x172c04245358b72 0xab62dc82ac8b97) (w 0x212212c5b90849 0x105404244118822 0x108e2dc8422882b 0x21220fc41f0109)) (q (w 0xa94042441d883a 0x17862f08084854b 0x212154c2a90109 0x281404242a7854e) (w 0x14ce2dc85328ebb 0x2123bbca3d0109 0x2b44042477b946e 0x1e0e51280848eff))) (q (q (w 0x2bda3c4cafd0109 0x237404247978b72 0x14c629880848f37 0x21239ac7350109) (w 0x2304042479d95fe 0x12862dc84a08f43 0x212199c3330109 0x16e459747a59196)) (q (w 0x1ebe59980848f57 0x2123d8c94d0109 0x2e2c04247b5971a 0x1efe2dc882a8f7b) (w 0x2123eecad30109 0x208c04247e396da 0x202e5b48084900b 0x212411cbf70109)))) (q (q (q (w 0x3174042482997da 0x1b9637280849057 0x212420ccad0109 0x16e464848579956) (w 0x21de56f808490eb 0x212441c5b91925 0x244c042488994da 0x192632480849117)) (q (w 0x21244bcd1d0109 0x2e0c04246cb8d96 0x22be66e80849147 0x212458cd0b0109) (w 0xf2404248b79462 0x22ee67d80848793 0x21245fcd050109 0x34fc04244f989f2))) (q (q (w 0x232e56180849183 0x2123f8c7f10109 0x313404248dd9696 0x1c5e38b808491d7) (w 0x23a2477cd6d0109 0x2adc04248e98b72 0xabe2dc82ae920b 0x247a486c5b91bcd)) (q (w 0x322c042490f8b72 0x247e6f280849227 0x21212cc5b904b1 0x21c042492b9c0e) (w 0x24be50f8084810f 0x21225fc4bf0109 0xf1c04249399b9e 0x24f65ac8084878f))))) (q (q (q (q (w 0x21247bc8f70109 0x1984042458f8b1e 0x253651380848cc3 0xad2308c5b90c21) (w 0x16e41c742b58b72 0x17f62fe8084871f 0x2124b1cc430109 0x2b84042497997ea)) (q (w 0x25462dc89509307 0x2124e0cbb30109 0x16e44f849cf94b2 0x27ee5f4808493e3) (w 0x3ea4fecd130109 0x47404240fb8b72 0x28165938084823b 0x21232ec65d0109))) (q (q (w 0x209c0424a159636 0x287e2dc8bb4904f 0x212511cc1f0109 0x33dc0424a259c46) (w 0x90e1218084944f 0x21207ac0f50109 0xbac0424a319b96 0x66e0cd808485d7)) (q (w 0x21251bcdbf0109 0x27b404249af935e 0x14e62dc853893db 0x21251ec5b918bd) (w 0x16e418e41db83b6 0x14e0298084863b 0x21251fce330109 0x20840424a4d96ae)))) (q (q (q (w 0x122e24580849043 0x21231dc63b0109 0x38fc0424427884e 0x1de03b808494b3) (w 0x11ea534cdbb0109 0x29ac042447b8b72 0x6560ca808494d7 0x212186c5b90619)) (q (w 0x174c0424385870a 0x16e64618ac6810b 0x28322e9c3911ae1 0x59c18948c393e2) (w 0x10645fe480b9016 0xa1c142800e94db 0x29e60378c8294eb 0xc6636b85270631))) (q (q (w 0x1c2c64d8ce70b11 0x326c41f45898dae 0x58e0b181729523 0x15a46314a97819e) (w 0x110e22185b49543 0x20da555c6751099 0x35cc2e84ab78cea 0x2b0e23389aa957f)) (q (w 0x187c14a86570cf1 0x1c943f28839089a 0x1cbc2f8820f0d02 0x119c2fa85d70dd2) (w 0x310441642958202 0x184661844f07f2 0x11441fe8952889b 0xea4226836d052a)))))) (q (q (q (q (q (w 0x127452d806116aa 0x20bc3f288390922 0x1f1c3d388311076 0x17c410786c9152a) (w 0x17d42eb86e90e5e 0x17ac2fa89df08ce 0x1864421429588ce 0x264456d4295852a)) (q (w 0xa54561883686db 0xa5441b8197099a 0x1a4c29143a98f8e 0x1f41b4844d94b6) (w 0x20c441d80b70be3 0x360a32bc7a70316 0x147e1b48c2b0a3e 0x62c418883b0cae))) (q (q (w 0x147c3d346578f4e 0x147e41d88310316 0x3541b48c0314b5 0x1e9c418883b0fce) (w 0x62c09b802f0282 0xea451346938cae 0x1b4034811f02de 0xbc349800d00ea)) (q (w 0x1e9c0c58141026e 0xc4c41643a98cae 0xbc3f3806b00d2 0x195c3d383a901c6) (w 0x1494167883c8d27 0x18419985630b3a 0x2c441e583610fc2 0x124428c88430bd2)))) (q (q (q (w 0x186414a8a5b093a 0x2fc13a826706d2 0x1403a806d00d2 0x3ac28f88311076) (w 0x195c3d383a901d2 0x1b60c58693027e 0x284a0cac4210329 0xd442b481951c62)) (q (w 0x210c5888563107a 0xda430c829514b6 0x18423388311076 0x20ec2f880be84cf) (w 0x147c3d3818b1062 0x6540aa882c859f 0x158c41e83510ad2 0x38c075806104ce))) (q (q (w 0x18645888843052a 0xda424887a706d2 0x1f9c0188033059e 0x38c349813f00da) (w 0x1e9c0c586570752 0x36e06d85d080db 0x1e9c0c584e902ed 0x4ce036813306d2)) (q (w 0x4cc0caca5b06d1 0x652099c8311076 0x20c441d813300fa 0x30ac29141338f4e) (w 0x99e075816b032b 0x86455989cd1059 0xb3e0c5802f017a 0xb3c3f385011059))))) (q (q (q (q (w 0x1d4615852302d2 0x1e9c133813900f6 0x5a60c5883b1062 0x4e43d380d502e1) (w 0x34d415942cf8316 0x158c0308813107a 0xd40898c2d1abe 0x2cc16787e7006e)) (q (w 0x87c29183db015e 0x4e40b4833d09ce 0xda430c884304ce 0x62c418883b00ea) (w 0x2be099806d0f4e 0x1e9c0c584e702ed 0x1b409580af06d2 0x1f9c06a8df48167))) (q (q (w 0x1b4057812b0f4e 0x5a40348df482d3 0x2bc09587a7005e 0x30ac1b4412b80da) (w 0x20ec059812b016e 0x2ce057818b1062 0x30ac1838219017d 0x20c441d83690c32)) (q (w 0x3ac05580af00da 0x4cc0c580b30272 0x4c40ca406d8f4e 0x2be0258b5501d6) (w 0x2d5403e80b11a29 0x2d5405781770096 0x1e9c0c588311076 0x166c1b4806d0096)))) (q (q (q (w 0x1f410c844c80db 0x2c602480b7017a 0x1b43c2818f0f8d 0x2ce1fc85cc80db) (w 0xa0c3a48aed1739 0x1b441d87af07d2 0x15a4389878c8257 0x2bc09f41318dd2)) (q (w 0x165c0308d0f0276 0x6fc41f87a3145a 0xbc42ce85a10b3e 0x4c43b289df0ce6) (w 0x15a44728ca305c6 0x20e430c88431942 0x20c441d882f0fca 0x1ba43978533052a))) (q (q (w 0x167c63640af907a 0x20b430a883f182e 0xa0c19082ef1026 0x6943c287650112) (w 0x1a3438580af0346 0x1f9441c86e90dae 0x14cc3e3806d105e 0x14a448e85c2815f)) (q (w 0x8c2588b530dde 0x24841ea80c3028e 0x12244d485f905a2 0x1b441787e50eca) (w 0x1c9436486bb0c66 0x247430f41318d02 0x30c0a380230962 0x145c0c283d707aa))))))) (q (q (q (q (q (q (w 0x20d4036882f0fca 0x1c9436486bb0c66 0x25fc41640238d02 0xe4441f8b7f0b52) (w 0xd242b741338716 0x60409983d31562 0x1bca099c08301e2 0x25c40981331722)) (q (w 0x328457780231a6a 0x4c430c83f11086 0x20bc3f2883907b6 0x152414a87c700da) (w 0x1cbc3898835015e 0x1b2436e86bb0dd2 0x18461d882c8047 0x148c266847b1942))) (q (q (w 0x20c441d81a50c32 0x4ce41a80af052a 0x4c63b283e90261 0x20d409880230265) (w 0x8e05785490f8e 0x1d9442186010be9 0x68c0d2861913be 0x138414a806d0a46)) (q (w 0x28a41ea41318046 0x1b43b284890bf2 0x1aec31984e10f8e 0x17fc2078c408267) (w 0x210c4ef85f5105a 0x377455787e682d3 0x2aa43f34177881e 0x297c58782751026)))) (q (q (q (w 0x2a4c66b85350b6a 0x3ac10f817700c2 0x2d746508aef02d2 0xfcc1f888430852) (w 0x4cc0d286191856 0x1ba436487130e5e 0x20c441d882f0fca 0x8c27080af052a)) (q (w 0x762011c13107b6 0x21a057c641130a 0xd243d7413189c2 0x36a4168862f107a) (w 0x1843b2883b07d2 0x185440a41338912 0xf5407e89b882d3 0x32bc620838b0832))) (q (q (w 0x20d41a4812a82ef 0x5dc41e82d1091a 0x4c42b48985015e 0x2e7468486310d1a) (w 0x20b4011806d13be 0x22c14186191086 0x31a2095c3e90f8e 0x2ca441e879d144a)) (q (w 0x281c2b4859d107e 0x148c38986370a0e 0x1b44188491015e 0x210c011882d0f8e) (w 0xfa414180a50c32 0x3032057c12b0346 0x38e441e85670a5e 0x8c29180611c5e))))) (q (q (q (q (w 0x68c1f487c70116 0x2bc3b1883f0256 0xe6c65741778506 0x1b2435d8132832b) (w 0x127452d81950a2e 0x2bc3b1883f02ee 0x8c03688311076 0xa0c0528619105a)) (q (w 0x29609587c70116 0x146428d803d0dad 0x20ec04580a516aa 0xf63e3806d1062) (w 0x16ca052c52f0c29 0x20fc2cf86e90e26 0x7ec2928702815f 0x24bc095c09f09e2))) (q (q (w 0x20c4052883f0b3e 0x20f401e87650c32 0x8c41686b90e0e 0x9f469a80208267) (w 0x185c099881302ef 0x1b441787e51072 0x20e40bb41338f8e 0x1f1c036882f0fca)) (q (w 0xa8464a41778c2e 0x8ec30a89d3061e 0xac05e40af815e 0x1ce404283db02ce) (w 0x357c663883f0e7a 0x34bc05782750416 0x2a3c042402b9062 0x6143f3875b0286)))) (q (q (q (w 0xac041809d013e 0x1b2431981771026 0x20c409985490ad2 0x186442187c700da) (w 0x1d940d28023105a 0x83c6b2402b807a 0x2be67e87c8807b 0x4ce16485c1058d)) (q (w 0x2c0088df910c9 0x82e00a8b1c82ef 0x101c49580d71175 0x31043d340d78f6a) (w 0x2c8a107c82d0832 0x83e10784cd00da 0x20dc10fc02b0f4d 0x1b433a420f841e))) (q (q (w 0x99e14a883708ce 0x2ada14ac371069d 0x35ec3b742b380da 0xbbe078825c859f) (w 0xd3e55883910e35 0x22621b4c4011745 0x68c3db43a98722 0x11ac2398dcc889b)) (q (w 0x1ff429b86c71946 0x25c446d856910ce 0x17c36b89b30d72 0xf4a02fc6811412) (w 0x100430344e98716 0x141e29386d48a03 0x22242a28233115a 0x222228cc5410a8e)))))) (q (q (q (q (q (w 0x1fcc2a08547135a 0x7440e581cf19ea 0x23c59f8d788a3f 0x23e2a2834300a2) (w 0x19ac047822b1a75 0x30c448b83b30d4a 0x141c4338537115a 0x9f428f846b08e6)) (q (w 0x26cc4ac85191782 0x151c2a088890dae 0x18644598be71122 0x7440e787f319ea) (w 0xb7a047c8510396 0x119424882010612 0x8060e581d108c2 0x1e5411f818f18a5))) (q (q (w 0x3c408c811512ba 0x2f0451084250402 0xd141a1833f0466 0x18645f3886b0a8a) (w 0x23c0e881cb039e 0x15042a388511112 0x17dc17987948403 0xd243cb84670922)) (q (w 0x80445685270c96 0x186445983450ad2 0x1a0450488db011e 0x15042a388511112) (w 0x7440e581cf19ea 0x26c5568260811f 0x1b5c4ac85430a82 0x23c49f8bc104fa)))) (q (q (q (w 0x72c2a1854117ce 0x31fa047c1cf03a2 0x73c0e581d10c32 0x2a5456d83328403) (w 0x1fcc0848cfd0d0a 0x15040e884670922 0xd140e785470396 0x34c21243099122)) (q (w 0x11342e784610276 0x3c438482910612 0x185c34382cb058e 0x8041a285470a82) (w 0x23c41d8619060e 0x185a184c1d10396 0x20ec18487f30eb2 0x7440e5808f0402))) (q (q (w 0x15844cc4309839e 0x74420084550692 0x150c0e781cb0a82 0x1504199896103aa) (w 0x42444883450a8e 0x72c0e881cf0fe6 0xc24047883b0d02 0xdbc36884828667)) (q (w 0x22b41cb88ff110a 0xaac321823301f2 0x3504029829107f2 0x2f0443a84310cba) (w 0x77c2b48ca308ce 0x7442af8cf511da 0x73c2a381cb0a82 0x219c3fe85450a86))))) (q (q (q (q (w 0x236c22281d50a12 0x26cc35c89890d02 0x224441d88b30dae 0xc2404786190402) (w 0x2e8a029c7d70666 0x310418883f90522 0x220c3db84e102aa 0x73c0e881cb10a2)) (q (w 0x14c2a388570c32 0x2b8c321408f8a82 0x1edc0aa8be70212 0x14c15f820110a2) (w 0x7440e7808f0fe6 0x5540e143098396 0x149c35c87070f6e 0x24fc1198cf5115a))) (q (q (w 0x222402985450a86 0xc2441d85410a8e 0xcce0e781cb03a2 0xcce1998ba51781) (w 0xcfe1a286cd0845 0x1edc1a1c4e11881 0x222419982e3067e 0x23c02985470a82)) (q (w 0x23e42883091076 0x151c2a0888910a1 0xbc42358cd68613 0x1ff42f986c70ce6) (w 0x15a434088db10ce 0xccc43a83088667 0x73c3f986191166 0x1f5a184c1cb03a2)))) (q (q (q (w 0x252432e82910cc6 0x17a199c83b0d02 0x186445983331106 0x1fcc184883b0402) (w 0x17e0e581d1039e 0x157c0ea8cfd0fad 0x22a449f883b0402 0x150c2a087f300be)) (q (w 0x25240e781d10396 0x5f451d405f8d02 0xd2427082cb0a46 0x15745f387b703aa) (w 0x62c2a188a90abe 0x17d4233883b011e 0x15042a388570402 0x72c02986191166))) (q (q (w 0x80465181d1039e 0x251c340894911b6 0x151c42b88830dae 0x14c0e781d10a82) (w 0x17c30c88b30396 0x8341ed85228613 0x13843ca85690922 0x33d45f387b7031e)) (q (w 0x220c4598309127e 0x26cc02f88570c32 0x150434086d711b6 0x7440e585430a8e) (w 0x14c047818b039e 0x20340be82ca80bf 0x2f9c56a8cf503be 0x20ec10086811292)))))))) (q (q (q (q (q (q (w 0x17c5e0827d011e 0x8060e781d10396 0x124408a8e4105c1 0x28e430f84230522) (w 0x151c0e585411112 0x1e5442883f9068a 0x80402f808f031e 0x14c26286810e4a)) (q (w 0x17e30c88b30fae 0x14c3db815510a1 0x14c3db84e100be 0x150408884ec80bf) (w 0x38c0b843098c32 0x1e54184872d029e 0x23c0c58be7031e 0x13840e781d10396))) (q (q (w 0x17c02982010f6e 0x64c71b84aa80bf 0x23c0c5815317ce 0x13840e881cf0396) (w 0x14e02f80530f6e 0x46451e405f988e 0x134c2cf8d4a811f 0x29dc3a181e2829f)) (q (w 0x1ff429b8c750cea 0x1c4c029889d10ce 0x2f9c40b89430dd2 0x15142a08233115a) (w 0x22740e781d10396 0x72e02f885100a6 0x17c0298a771139 0xf20e7c6e90dc6)))) (q (q (q (w 0x184c52f85b307da 0x227443387fd0a6e 0x17c5d2827d00a6 0x72c5e086e90e26) (w 0x2d0422b403d839e 0x584270895e80a7 0x5866fc87fa80bf 0x11bc0e5c99108a1)) (q (w 0x27d20e7c7cf0fbe 0xfbc3e941d18342 0x8063ed875f0e72 0x2fea119ce111749) (w 0x13bc27a43098976 0x21a199c3ef140e 0xcfe1a084e5084a 0xd161a0839b0941))) (q (q (w 0x237a1a3c03d068d 0xf450b4397807a 0x113601e8a60884b 0x296a241c03d1201) (w 0xf43c444ab807a 0x4e01e80128977 0x22007c03d001d 0xf44794009807a)) (q (w 0x138e01e84e289df 0x1eba24dc03d0935 0xf446344f5807a 0x146601e88048a0f) (w 0x325a28fc03d1855 0xf465a4537807a 0x150e01e88ba8a83 0x1f822a2c03d19c5))))) (q (q (q (q (w 0xf447b4547807a 0x158601e858e8abb 0x323a2b7c03d1431 0xf45aa458f807a) (w 0x166e01e8b028b2f 0x2bd2091c03d0245 0xf44a245c1807a 0x17de01e8d8c8be3)) (q (w 0x216a2ffc03d14a5 0xf464c4601807a 0x124e01e84928c0f 0x2d72309c03d13d9) (w 0xf41c2462f807a 0x11ee01e847a870b 0x2c231bc03d14e9 0xf410540b1807a))) (q (q (w 0x35e01e80d68417 0x5b201ec03d1415 0x2a24206416d81d2 0x33c4716842b0196) (w 0x1bcc02a809706a2 0x2dd418840cb8a2e 0x25cc331440d8636 0x195e38883d68857)) (q (w 0x2a232ec1251251 0x19ae0e682fb0a82 0x1f2a342c2c51615 0xc8c36486bb1ab2) (w 0x2952349cbc1064a 0x218a352c6d70e16 0x192c46288790c32 0x1a0436b8a09128e)))) (q (q (q (w 0x21b419483250646 0xca452a88708647 0x1b4619286d70e16 0xa44368823b061d) (w 0x1a0439288450b86 0xc9e34983270652 0xc8c19380a51089 0x1a9443843238d26)) (q (w 0xc8e19483250646 0x1312192c1550099 0x37b2193c39b089a 0x206c0c343299652) (w 0x113634b89070642 0x7c633581f10a89 0x2de419e84210975 0x14bc30c891109ea))) (q (q (w 0x19ae003800503c2 0x160419d83a30fb9 0x1e6c10b86191bfe 0x19ac2978b9503c2) (w 0x13d419e84ba8cd7 0x186427a46938c32 0x2cd42e746a5867a 0xd1c231857705aa)) (q (w 0x184c34986a50842 0x7842978753177a 0x34008866b0f36 0x1a9619d87dc8d27) (w 0x1cc12688cb0b02 0x1e6c10b852f0d26 0x11da349c66b03c2 0x2de419d8a590746)))))) (q (q (q (q (q (w 0x85c2978a2f0b02 0x78433581f90f36 0x2372335c6190d26 0x186425d469396ca) (w 0xd641d1800d0842 0x14bc5de88dd068e 0x1b92368c66b0656 0x1c0e2d481c70b02)) (q (w 0x10441d1800506c1 0xcf43358bbd11ba 0x228a384c52f0da2 0x31bc2c082d502d2) (w 0x16a438181c708c2 0xcac5de86130ea6 0x1b4439a833d0cd6 0x2c1c38486190a5e))) (q (q (w 0x5a62978bbd11ba 0x20ac1af841d0389 0x186425d880118aa 0xcac2978c570676) (w 0x5a43ce80730cd6 0x1b441a08c568da3 0xd043ee46d18a5e 0x1c260b486d10b22)) (q (w 0x14bc0e4829d1029 0x9340f982aa8e23 0x7ce29789790e22 0x160427b81c9185d) (w 0x93629781f306f6 0x20ac47581c9189d 0x6e46ff823f049a 0x315422d835f083a)))) (q (q (q (w 0xcac29786190976 0x5a436885910cd6 0x1644352424d8e12 0x5a612681690da2) (w 0x93604881470309 0x3ce19180f301ed 0x2b9c0e48c4b14c5 0xd0419d8257034a)) (q (w 0x37843e940f780fa 0x64c58541a58f22 0x246418942838506 0x235c17182d905be) (w 0x2424135808304ea 0xb660fc89930476 0x6e21a0c4e10a45 0x150611f82350a82))) (q (q (w 0xd1a2c8c51f0a45 0x2e4c6ae466b881e 0x80a352c0830d52 0x202368c90913a6) (w 0x10740dc40818352 0x38620980e08e13 0x2dba209c1c7134d 0x1cfc28282cd00aa)) (q (w 0x1c4619189070d0e 0x1e2a396c57912f1 0x5da39ac7cd031e 0x14144184743802a) (w 0x14bc41547498f9a 0x289455e84248eb3 0x184c5d747638832 0x1c223b2c97d068e))))) (q (q (q (w 0x1c264be8461163e 0x28dc3cd860309e9 0x13d60028b1f06be 0x3420e8a4d0975) (w 0x27dc0f9476f8a5e 0x7246c842ab8556 0xeec11e82ab1056 0x10443b2833b177a)) (q (w 0x1dbc26f852f1146 0x1182155c4f512fa 0x25f430987650822 0xeec6d382aa8ecb) (w 0x1d94297897d09be 0xdd2155c4f50ede 0x2e42f3827d177e 0x7cc6da82210173))) (q (q (w 0x279c0b4882b001e 0x1ea20f9cbc10a5e 0xa742e782bb14f2 0x19451382ab03e6) (w 0x8dc11f879d0782 0x6e40378073047a 0x2ef427a897d0ede 0x3a0f9c52f0eca)) (w 0x8862978ac11196 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(16,8782530966338077492384473463119886),(17,1013409982253522998),(21,123707273224246),(30,8302030249098034733250),(34,65289927187896921448718471),(35,65289410570967669760229511),(38,156),(41,68010010345069779467100183),(44,2353021984515705005465369804267538),(47,1013430325769355419),(48,1753174),(49,66498963696978244131782802),(54,12214255649),(59,9187537021627946123378),(60,544749839051600474697813344396),(63,16711385121),(64,4543774795935289762282495097782408),(66,124257364500594),(67,121510666362994),(68,30225580672271335360290833),(71,7932937721842857205875),(80,1116995523670302840),(82,1058472918575865970),(83,30788406132753),(84,1121499123901980838),(85,7969808679346279465096),(87,11437819043063127269414),(88,4564057202517106535051180687630478),(89,134155586125907),(92,39050656755412338239812785734216122415),(101,2312449737668424188720867010928662),(102,435807185773817442327222927495),(103,990879889489027212),(107,8338914727845095194738),(109,1098993768202395762),(112,64987621918987124745617555),(115,224856839168034),(118,96767426256942),(121,15089589791725851959306),(122,100949512205345742081212430),(123,557139516273268787217863680047),(125,8634112118189757710366),(126,117659959230487),(133,118477903405421912725274630),(142,8080624247379177029746),(145,36723858606824665919647665611294736520),(146,842269347316768798),(149,896343550366615397748053999723),(152,1013431426622922866),(153,767611684168065468537604784168),(154,63229100089386),(164,19948530537361227068293126),(165,27203266064684118037315590),(167,481938492549881888),(173,8302025743845313560590),(175,136351925338169),(176,1008886590141939745),(177,544759510605645775927430447242),(178,71032767692543465094471831),(179,7158178969948368552070),(180,1058472921126355058),(182,6678442016945235763340),(186,1058470169796755595),(187,123158389735457),(191,123709487775768),(193,1288047087694594070),(194,1288047087694594062),(195,1288047087694561294),(196,1288046537603203086),(198,1288055334098952214),(200,96722736412686113271300128),(202,8670960626971792859293),(204,10201727009),(205,100615784063090),(206,10552240219536180379674),(210,8264825944945488822298),(213,12148154512),(214,80273610948643),(219,873790146729820294),(220,873792345753075846),(221,873796743799586950),(222,124804368777350),(223,222108060024866),(224,7158133933400661246086),(225,1630405879780958306),(226,873797843311214726),(229,48384350765078),(231,9150548884212012007446),(232,66496713050082214595928203),(233,107214464712872),(236,827030392408698227363630276625),(237,616567892599378012461369319538),(240,1058472919313989746),(241,202317321011297),(242,1013429227599626264),(243,10847144907794660253702),(244,11878727712),(248,9187320822454533054599),(249,74962071826273027440689266),(250,1040455772226789511),(255,819750800968704134),(256,1053965467771535390),(257,1035927981128999046),(259,58829979648070),(260,66196436693305051794628622),(261,64987289796530653948436616),(262,113652604392412726218588193),(263,986406528108871734),(270,127006882013353),(271,15100985398),(272,75264303281157440395108466),(275,264949393987743655112111964166),(276,126458670014677),(277,163834346430474),(279,96218878451851),(281,1116992766300389406),(288,8707921672960638042284),(289,8633918500243380732018),(290,8633913992795529773222),(291,1053944579064422538),(292,1053939631262097546),(293,481942341243600928),(294,1288079523354763275),(295,544757696995631995089851752600),(296,129206173704365),(297,96767157788718),(298,6899802945829683224716),(300,8523413677836462268531),(302,130872972157180921396854798),(307,119309226369078),(310,792729752825872427),(311,8633913987295756763182),(316,391843407305375775),(317,7859263322892843270280),(319,6979706897),(321,3758350353),(325,62870673551084263922843784),(326,36573806387904480635379734),(327,8670757939147554734219),(330,13208332681419567013961),(331,168232929878034),(333,968375087236817043),(334,100617462112370),(336,102816485367922),(338,102816619585650),(339,100617327632498),(340,102816350888050),(342,819754100241612915),(343,981902925864427635),(345,123157516845110),(346,616564265231618840321659682931),(347,121510666264719),(353,168229104672791),(359,8264825971336050040848),(360,183623139598350),(363,828762947891413043),(364,581901640830118012546023940122),(366,986391134678147211),(373,66499000721085074328666226),(374,96723216208173269390852128),(375,130872971697813208642543630),(378,1058448728514551943),(379,136354475212833),(382,13651108582383788711955),(388,995413179554685074),(390,539807147055739804713321906291),(396,517973337956999210),(398,6863013050369298194547),(399,117655864942625),(401,67),(402,14698373275),(403,581898317464849823625718743178),(404,71031550081333809489592454),(409,3948040130968699535377),(415,8154429270511741804690),(416,8302021240248908120221),(417,1013430326775996573),(418,8670960626972396986483),(419,116561924391106),(423,7018293122932747845498288541982746),(427,100957333674372041076719688),(430,1630366294208208987),(432,117661167575174),(433,126457260597382),(434,544988886594871328),(436,522480784801194034),(438,517963990832963606),(442,71032730740451889146880014),(444,7416487435122425118868),(445,15637995687),(447,118211527385238),(449,435805674616520401644369838214),(450,8597196169775274279026),(451,16644907145),(454,247615514129579596624601300998),(455,842273197957398643),(459,977399330331181209),(460,100957481266341228285886534),(465,119860459298954),(466,128656552321162),(467,128657491845258),(468,1117012562409250891),(471,7785373773),(474,1630361895557636173),(475,7564079388915934544008),(478,111611974221965),(479,50583642456090),(482,128657490796574),(483,102816619257970),(484,1049459124130234482),(489,183623811153990),(490,183623811153934),(491,183623811121166),(492,183623408467982),(509,58829979705429),(511,117269494288334069109948482),(514,2332724718724998253256490438705158),(515,1017933926738837618),(516,916177787583101432530488442964),(517,12470512451469814947858),(518,93698650796019503474155551),(520,118211795902578),(521,8671005642625155195053),(522,120410819158130),(524,120410953375858),(526,118211661160562),(527,120410684416114),(528,981902380739747986),(529,963886882650996851),(530,1013429227600052418),(531,9150602992287317287026),(533,6288161063098064325695458599387167),(538,5369282574),(539,959382731456159922),(541,10470162465),(542,136355885293748),(543,127008760848519),(544,8486497689285307326664),(545,111225603109568413039984674),(550,130872677081337733121826838),(551,1540279456911474758),(552,1540279456911474710),(553,1540279456911376406),(554,1540278906820018198),(555,1013393482733314071),(556,8301854571868054609943),(559,118761685803158),(568,1657453312712507422),(570,156546838469044241108595462569802571333638),(571,8670987639222433071242),(572,123314123386405014953541657),(573,69823768112991732306780275),(574,1585333595798052896),(576,517290344662091364951878697095259794907170),(577,1117019716349132998),(578,2434136767347830231678982132613144),(580,819734300642762767),(581,968391028141899890),(583,1121522766153703619),(585,6899915544067912818842),(588,118761684885527),(589,1121515617918664857),(592,8117553798412569755763),(593,1117015867454570701),(594,532372856547274895651708911754),(597,1013429226861772953),(599,1035946121862733938),(601,1558296054712647754),(602,12765664863547799822362),(603,1558296054712582170),(604,1558295504352788506),(605,9150643533480191475826),(606,123707541618745),(607,1053963273782337650),(612,986403780672307293),(615,896339319089546933522122850346),(616,124258908258418),(623,1058452574858985606),(625,995415927595483293),(628,183632065593414),(629,15975272211790069760031),(630,9150625516330956275847),(631,1121515618656944322),(632,1117019716348928135),(634,8671010164364979265650),(635,1117019716349010086),(636,8670956105778502721650),(637,29319845686869884500394006),(638,8634112174271494750222),(639,74961924229789240857280646),(640,517972787597107287),(641,10551929449170115747865),(642,10551929453568162258958),(643,98968060395688),(647,4427691511731091472418),(648,544988887400505424),(649,123323420558933362301485088),(650,1585320401323032608),(651,17594266599438),(652,71032915275520298402201714),(654,14508844000472858901004302),(655,1013426478418247825),(656,97863179329587),(660,194620672491619),(661,194621209362531),(662,194621209395299),(663,129208120270962),(664,124259646742642),(665,15436898419),(666,15705333875),(667,842273747646120104),(668,1666451723256750181),(672,581890458266291085233161035922),(673,986406526230118514),(674,98967590625448),(675,986399382491603098),(677,102816485187731),(678,8560329705972183736494),(681,13208337187767973240879),(684,7895909108658951815200),(686,842269348861263986),(688,69823546729544850863652978),(695,1013431426891710658),(698,13282196222757367775272),(702,15938383244286520385567),(703,2454438987316287456170293789524002),(704,136355079848104),(706,3948067150367910387726),(708,8486484121854327742506),(711,8302030247998388715677),(712,68010194893609404044935313),(715,1013431425616593053),(717,1121498023584948377),(721,1058458625931321514),(722,1067481765285863566),(723,15906717868),(724,15906472108),(725,1040455773099180175),(732,1360182754641494030),(736,810744151738220686),(738,1044962121572802695),(739,2066251526631850164238),(740,199027308847139),(741,124808731189362),(742,134155586912370),(743,134155586650226),(744,134154512908402),(745,896373164769245056595105497114),(748,13872496542212319518776),(749,8634085085595334041626),(751,1675405039932162132),(752,136905641074802),(753,136905640812658),(754,517972787932479526),(755,15033565265),(756,136355885252788),(759,63229100089435),(760,8486515705333084250312),(762,66528171720760),(763,98967926169768),(764,1288047087694594065),(766,1121511768352768114),(767,4746640986771170021425083340832913),(768,70729023460508926341406892),(771,98967590600871),(772,65289853522512868277403784),(773,79168595558430),(774,1116992772809949214),(776,70730241085215083955568755),(777,8671010165468115255410),(778,129207784399023),(779,432),(782,14351864145614343323654),(783,1666398390298755122),(784,14499438098204019736582),(785,15033909281),(786,213311967002658),(787,4206308036808745959447),(788,14942159955973048975366),(789,15089733908562725388294),(790,224856839094306),(791,8080633280969596706963),(792,468418345470132256),(793,3514655),(794,3547439),(795,810745251450986635),(796,9187577526534184083609),(797,8523220017003292156018),(798,463901001343385614),(799,1040455773099180179),(800,3383583),(801,30790016974870),(802,26296202859679909463449626),(804,842274297670320242),(805,1612355193965133894),(808,3350817),(809,123314123386406113793802265),(810,544983387359035417),(811,6774572423133787505701352387002382),(812,14499591248083033849922),(813,3187043),(814,1008909132612509726),(815,3186983),(816,107214867447922),(817,11437373169657520209951),(818,12618090917005437362198),(819,66528238829624),(821,8080642294216836841666),(822,9150625516330419536014),(824,303),(825,66528238993512),(826,6510280736),(827,3186995),(829,1121496924475826326),(830,25841274978329),(831,534854175943384603354314457224),(832,420),(833,247723820377620494),(834,247724370401951767),(835,3547447),(836,13577623372555369635894),(837,80273610948709),(839,166029410222111),(840,13087760490),(841,71032915316054891789631602),(842,409868250168680467),(843,3547457),(844,66527433523256),(845,104584702257691367991140371),(846,3219787),(847,14647165200672710262850),(848,129207784677578),(849,1121523315976298665),(850,873778601320824847),(851,118207567044679),(852,80273610948638),(854,1585320400987529296),(855,1035908187906162790),(856,1117015863091470423),(857,1558295504352436235),(858,1121523315976626377),(859,14295900304),(860,416),(861,3514703),(863,3187027),(864,195170025144354),(866,100617193595030),(867,66528238952536),(868,428),(869,1121511768487010418),(870,116010826260627),(871,8523238035801190350995),(872,71032878246906568029356166),(873,1040432681274704047),(874,544998783407841367),(875,424),(876,2028466291749516060052333485178886),(877,1012735900393173226457181380626),(878,3514715),(879,846853145309220565352855535686),(880,13208904686953036529734),(882,8671014676764995158130),(883,986403780672577675),(884,413),(886,85771705991302),(889,17594266632214),(890,118761685377159),(891,481941791085092944),(892,24696913997),(894,183624683593798),(896,36271648796553706417479720),(897,614089897011370946947414818930),(898,1022419930287661190),(899,3416427),(900,69823436044552615561871474),(901,3481963),(902,69823804974938738677637293),(903,6774587281134563412350251209130054),(904,8782565635006296249892509514383366),(906,13873608934619888418864),(907,990912327095312498),(908,6752183951195412414550),(909,1053922586415644778),(910,1504258906900848714),(912,8301872591221211717663),(913,1117021357562339383),(914,3449203),(915,7158142938951252525190),(916,1058470171944280203),(918,9187537021624724537458),(920,1035946675981140168),(921,53332220182560),(922,13087473697),(923,8523229028602338467990),(924,7181500496),(925,136129065463146919049809389030130734678022),(926,15705358563),(927,10551929453568162258970),(929,15033983009),(930,1504258906229702670),(931,63779392733266),(932,10552415912150597632014),(933,55497297290311987246705485902222974994),(934,109962371203209),(935,116560246309013),(936,66524144861216),(937,1062978720179241074),(938,136355885252793),(939,13086613519),(940,9150643533478043730034),(941,7158178972145177116786),(942,986406529451376754),(944,396364600662482975),(945,71032693928104962286960754),(946,8671010164368603267186),(952,977393278989377552),(955,1017928977057505394),(957,1017933926604423282),(959,1117016966630621298),(960,684627416971264024),(961,842273746773524594),(966,24696913937),(971,8043753311868605218931),(976,986407080079966322),(977,122408203798455938494070850),(978,986399381619105906),(981,8670983144970533838963),(984,990912325082046578),(990,1017933926738862194),(991,6863013045421294633075),(993,7181303856),(994,96768768655499),(1009,1121520564580032626),(1011,819735405792378934),(1013,102264380407942),(1015,3357699279667662995487),(1016,8338910223695174844530),(1019,981864992377716826),(1021,1008886590141939808),(1023,3813882065300745560858799776979027927192846367),(1028,13873608934620694151271),(1029,7158178969947227603058),(1030,463901001410535438),(1032,126455515504777),(1034,8560329705972183711912),(1036,2730433392477196206094),(1038,31133049948863736691679246),(1039,63140763971218915807341201539184787522),(1040,8670956105778502656114),(1041,134152969150578),(1042,3288653839),(1043,1121520566325100658),(1044,1117016964818419826),(1045,1117016964482875506),(1049,450385254390497290),(1056,986407080079450226),(1060,963872585040011353),(1067,1099002568590942322),(1071,17594266599441),(1083,842274297670066290),(1086,886440030163260558108099764314),(1088,916150590515426508145647042576),(1090,117570471175457090184601610),(1092,1099002566443196530),(1093,102816619511922),(1099,16644595826),(1105,8338874179505261527154),(1111,986406527370879090),(1112,71032472544640484764606578),(1115,986407080079573106),(1119,1017916332539568242),(1120,1017933924859535474),(1121,65894464024291018871464051),(1122,183624952004678),(1124,196819561537571),(1125,1121520564311597170),(1126,12618090908207934595091),(1127,3383655),(1128,66524144853024),(1129,1117019166458323040),(1130,136351858475181),(1131,2066251526631850197006),(1132,12550815771),(1134,1058472919582457970),(1136,1616858793659269168),(1137,1585320401054597151),(1138,1693419988130259032),(1139,29319698112917294823981078),(1140,1035894442466934840),(1141,9150602974692983881842),(1142,66527366414392),(1143,968374537346556018),(1144,8633913992245169733770),(1146,7785504860),(1148,3481959),(1149,128657893703713),(1150,119311374540934),(1151,202317321011280),(1153,202865264607246),(1154,1017933924591100018),(1155,3547423),(1156,1058448728514674830),(1157,11142297321521979711530),(1158,7785363769252576936051),(1159,69521278376613707965841523),(1160,127008761389254),(1161,9150602976892342558834),(1162,175925618925600),(1163,66527366348848),(1164,58639802157850232190361751),(1165,14508844018487257410486286),(1166,19949268501703615915835398),(1167,74960300722629581623836786),(1168,1504261105521393678),(1169,108205613165563492789141574),(1170,15839617219),(1171,71032730844111107171762350),(1172,15033565217),(1173,124255217016946),(1174,1044962120431952007),(1175,7158178969947428929650),(1176,1396182408629731366),(1177,118211795427475),(1178,1657391190573965353),(1179,100616656593031),(1180,990912328974811250),(1181,13577857603715317104687),(1182,7158178974345475440754),(1183,1044962122311065775),(1184,963850593868234838),(1185,3514721),(1187,3481935),(1188,3449143),(1189,25840670990358),(1190,842273747041992818),(1191,86322065752154),(1192,104580717454739866206322714),(1194,96768432914478),(1195,202317321011248),(1196,3481903),(1197,1121523314097250473),(1199,14765744323),(1200,3449175),(1201,616552779366268206736076750962),(1202,2028466291749552949036331521163270),(1203,1040450275608289415),(1204,48384350666774),(1205,1040432131183337622),(1206,9150593984536427307062),(1207,436896997509955606),(1208,3416445),(1209,1117015865104793657),(1210,14315123807345938333762),(1211,12550815883),(1212,1058473471284396146),(1213,7932924192900087103622),(1214,14430003350),(1215,1062978718233223343),(1216,96768164479022),(1217,102816619380850),(1219,4427691511731091611682),(1220,3416411),(1221,1044962120432017583),(1222,2730433400723600564246),(1223,1040432130981970062),(1225,15503745190),(1226,1612355193964904486),(1227,10470228001),(1229,123159932805150),(1230,1053905541636317214),(1231,3948013107171844939802),(1232,8634112177563386011744),(1233,247615514018863101733507317766),(1234,1040455773166362759),(1236,1288047087694561297),(1237,53332488683552),(1238,517970588104065111),(1239,1058472916428152946),(1240,842274297670213779),(1241,3481969),(1242,233653200879664),(1243,53332421574688),(1245,129208119345182),(1246,3383659),(1247,8523368657782637453447),(1248,56524034345510701504708722),(1249,128104850071694),(1250,6494024117452704669832),(1251,123160135155913),(1252,129205167022126),(1253,65289669010057027776749704),(1255,842273745766760562),(1256,2028448957264014187361744988487686),(1257,1058448728514699406),(1258,136347294523422),(1259,3416435),(1260,14497276099),(1261,1612380482732572742),(1262,1540347077950373975),(1263,136351656902713),(1264,333283966692048913),(1265,13208332681419566800943),(1266,129207784136843),(1267,129207784038539),(1268,2028466291749516060052333485350927),(1269,123159932780577),(1271,9150625516331694743727),(1272,981904029939548275),(1273,136352528539703),(1276,14698438810),(1277,70730241089731879131857010),(1278,9187464955233519591538),(1279,7416487435123968778406),(1280,1504246260704862239),(1281,12322888959833321889823),(1282,842273745229897842),(1284,3449191),(1286,118211594215559),(1287,1585320401255899168),(1288,118211594494102),(1289,120410617782426),(1290,896319142465953906),(1293,1711434386572664924),(1294,13872496542212252172313),(1295,8080637785666051260531),(1297,8523287577596651708530),(1298,71032509456158976296632434),(1299,995413728706117746),(1301,58830046847058),(1304,1017931725836279922),(1305,120409073991837),(1306,213858098962442),(1308,1035943925054292115),(1310,6863013050369096867955),(1311,581890458266250536891381235826),(1312,100617461899411),(1313,117657945956491),(1314,193520556769312),(1315,2028471242300489109506482273075206),(1316,990912328638898323),(1317,1288055334031802390),(1319,17044175241230),(1320,127007620407462),(1322,199018786078794),(1323,109412682498185),(1324,8338910223695779127410),(1326,14942313113000029519938),(1329,515043509127709532471063355532),(1330,1630431714545983518),(1331,58639802162356030840946826),(1332,986406525491798130),(1333,8671010163816297185394),(1334,8634062633022300176498),(1335,6510313560),(1336,1657384043413250121),(1337,202317388062767),(1339,193520556802080),(1341,1612345298024865865),(1342,202317388120161),(1343,1053962721878532243),(1344,1067474068704567444),(1345,53332488618016),(1346,534855084408654759800486330503),(1347,129207783759947),(1349,1040455772025577647),(1350,2028456387322249135360833805762570),(1352,8633895941007986835498),(1354,3514711),(1355,66498963696978244131717258),(1356,517964540790104090),(1357,11143175551486863466534),(1358,824258249557745814),(1359,968376736504135827),(1360,13208413755560050876454),(1361,75263602025646816876478609),(1362,166035919855658),(1363,183632469254214),(1364,1040428282691068039),(1365,123157785280544),(1367,118761685926023),(1370,1040432681274515591),(1372,129758144053347),(1373,9150638968851158327395),(1374,1058469622188753101),(1375,7748434218219788238904),(1376,1121523315976364201),(1378,127000640020519),(1380,118210990121095),(1382,14161502355),(1387,7158129430352400441490),(1390,2435177406953227894790),(1396,118211594018951),(1397,1008921775722152029),(1400,208914994782300),(1401,12618090910408166268998),(1404,1666456668710273139),(1405,1612413472376422503),(1408,972895730301067417),(1410,14497112150),(1412,202317119627312),(1413,3758489632),(1414,15033663521),(1415,1058466873409249419),(1416,136355079987377),(1417,8486340043495864393742),(1418,1058470172011749515),(1420,127008761258150),(1423,1040450275608019079),(1424,972895730502393991),(1425,6510313504),(1428,129205166907531),(1429,1062978719844090065),(1432,16617195862012337758510131421869432850),(1436,102816082509963),(1438,7453326878971850571822),(1440,1013428126947156118),(1442,127558851551271),(1446,199018785882154),(1447,1558304301117038618),(1448,202315508850736),(1449,122407096840658888262115334),(1453,129205167055002),(1455,124807925784691),(1457,1630361895557619754),(1459,8670987648018593210506),(1463,4206154914420542750726),(1465,8265118744350733107257),(1467,127008761233447),(1468,972895730300936330),(1469,8117490741966982586522),(1472,873796744135131270),(1474,1035946125889290374),(1475,1035948325248360595),(1479,1040432681274695830),(1482,8523413684433464967302),(1483,119856431841313),(1484,1612398074918617126),(1485,13208985775934041415710),(1486,11807033199947459985440),(1488,164383699566626),(1489,63779392602162),(1490,3758481440),(1491,1058470171944501402),(1493,1693419988063158328),(1494,1666430276538884178),(1499,8486511180284925698087),(1501,517972787127312415),(1502,129207784546474),(1503,9664061455),(1504,1425454),(1505,1771099121151472033814),(1507,50032745693198),(1508,1116971880478400527),(1509,12617969311018801094687),(1511,806210859591720991),(1512,616555801939071663091001532552),(1513,183624952004622),(1515,102266662387880),(1516,12987052816778924843040),(1517,85221816000646),(1520,126450682683407),(1521,126449676247070),(1523,98967590600734),(1525,824256600088977543),(1528,1040455773099180166),(1532,127008760971335),(1534,1053962723422060682),(1535,6862977020473640075402),(1536,93469629595694),(1537,8301958157414907936913),(1538,833266548525547670),(1539,224308023312483),(1542,1044962122311319761),(1544,8634062633022300250250),(1545,968374537145409671),(1547,8634112154473641828406),(1549,121510666248348),(1550,123159933321309),(1552,15704367134),(1554,1040455770549117063),(1555,792729753027223687),(1560,1657391190574424112),(1561,1657391190574424111),(1562,65289410557456870878118033),(1566,7158178974346951868550),(1568,990912328639144093),(1570,136355079987368),(1572,53332421509152),(1573,12148154542),(1579,1062978719844090060),(1580,25840670990362),(1581,58830449360938),(1584,66194370657973198062354454),(1586,96768767614991),(1587,224308023345251),(1591,1117019716348870822),(1593,85222285762590),(1594,7181443120),(1597,1117021365884239977),(1598,34458075460063491642376224),(1600,8634098664021563957402),(1602,981870491076845706),(1604,968375087236792473),(1606,13873068562588725870622),(1610,124806650757288),(1613,59380809293866),(1615,27203266064686317664616463),(1617,1693419988130259000),(1618,1058452577610760367),(1619,856725237389530740534217719834),(1623,990912328102273181),(1624,1058466323049701515),(1629,16710893598),(1630,1116976276444995614),(1632,101167351849095),(1636,123314123386405015691821122),(1637,968375087236792467),(1638,1040432681274720431),(1639,1053963273782313099),(1640,66195846802871445708161179),(1641,1612345298024849446),(1642,127001244287006),(1644,1837523629186359362),(1645,114856586588201142180347920),(1648,1121523313090437255),(1650,828762948898177171),(1652,1008926170479853643),(1654,1008905284121591904),(1655,117660227665943),(1656,56630755123222),(1660,66528171884636),(1662,11437373169657520111647),(1663,50180385245263533398840790894287929350),(1664,1053968769125081187),(1667,123151745146895),(1670,991329),(1671,7932973744041330139274),(1672,128657893728352),(1675,101716705263788),(1676,62870562861605474578579596),(1677,126454038577185),(1680,118761685672083),(1681,15772180650),(1682,8744693534779314937998),(1683,792729753027199111),(1684,136351924559927),(1685,1666398390298886194),(1688,6863017558368784269427),(1690,100059182391311),(1691,100063678767134),(1697,1116992772810154000),(1698,7158165463545855164550),(1703,981863890114289680),(1704,129205704024239),(1705,584378731273543600310540959904),(1706,1053921483749416976),(1707,8043744286519219970071),(1708,1504242962169978911),(1709,15571148995),(1711,11141234737),(1712,102815948292235),(1713,119857237680263),(1714,30226724577590381214236706),(1715,119859250946183),(1716,15033630753),(1719,65288783476248604570755222),(1722,1657453312712908830),(1723,127004733890631),(1727,13208413755560050876503),(1728,1116994424628740273),(1731,1053962166686457949),(1732,6789122479188201341017),(1733,118211594076249),(1735,13873068562593491091512),(1737,12482633743),(1739,13208985775941825642526),(1740,986403780672282771),(1742,8597025012095827361942),(1743,202317320814639),(1745,100953792421997818657062926),(1747,1058470170803527819),(1749,986399381551890525),(1751,136349643374625),(1753,1058470171877408940),(1754,1040455771018895529),(1758,1630361895557537869),(1760,9150625516330956480680),(1762,13355929156954108542991),(1763,544999332492271641),(1764,544988887064903712),(1768,981886983751221391),(1769,968376736571383955),(1772,1504258906900848654),(1773,166029410254886),(1775,8265123183072328810526),(1777,6752197461994294526038),(1780,2031713),(1784,64986551913254707258335368),(1787,126450683093025),(1788,657601420891791393),(1789,842258351462817825),(1791,129207784300683),(1792,1053965472737525802),(1793,235850210787342),(1796,13355960682153648021546),(1799,202317388120111),(1800,136351656124446),(1801,136351925583929),(1802,13873068562588792979486),(1804,9664077854),(1805,1540287703315832914),(1806,1035927976699158551),(1807,1540347076943732758),(1810,12618608874393092939858),(1811,136349642858526),(1812,9150553435097082044446),(1813,222108462702602),(1814,47834259308566),(1819,8117288054694580723851),(1820,6979977264),(1821,1121524412870746278),(1822,9150621011624904220705),(1825,43985163116575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575824 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb410882150171 0x14bc4f38169001e 0x173c03c87a88173 0xf0411080b90bc6) (w 0x8fc51385951782 0x1941cf823d046e 0x1d945de800d13ca 0x1da032c1f30a5e)) (q (w 0x1940dc8709083a 0x2ef427a897d03e6 0x101a032c52f0eca 0x25f445785430e4e) (w 0x13d43b28bbd00ca 0x172c23240658a5e 0x1de58f835f1222 0x6bc34288390041))) (q (q (w 0x185c4a5809b04c2 0x1e619186d712b2 0x2e65d2827d1c22 0xc8c04c80930c39) (w 0x25412d871083e7 0x42428b86171616 0x15437e89d08423 0x268c5e384b30972)) (q (w 0xc8c200847308d6 0x6d46698802842b 0xdac1034221835e 0x8de191850b07fe) (w 0x34c212dc3231519 0x50c5ad42ab99ca 0xd7c0f042bb8e7e 0xc4a0f0c4f5006a)))) (q (q (q (w 0x1c611f88dd00e2 0x1cca0bac23f02e9 0xd1a1cfc969079e 0x138c2628345082e) (w 0x1aec32b4345802a 0x11821ddc3db0d92 0xc8c11343c1821e 0x105e19187a2844f)) (q (w 0x18a2001c3230005 0xc8c31544f58646 0x173e191869e8a17 0x1962314c32312e9) (w 0xc8c30e462b8646 0x188619186208c3b 0x207a32cc3230db5 0xc8c3ff469f8646))) (q (q (w 0x1c261918b528db7 0x2972393c32315b9 0xc8c67f472d8646 0x1dbe19188848ecb) (w 0x2dba0a5c3230295 0xc8c64f47858646 0x52619181488f13 0x11e2010c3230041)) (q (w 0xc8c24244798646 0x1e461918cc8890b 0x144a3cac32319b1 0xc8c04445138646) (w 0x120619184808113 0x15fa329c3230ca5 0xc8c23a457f8646 0x1e6e191891c88eb))))) (q (q (q (q (w 0xffa3cec3231ac9 0xc8c39d43ff8646 0x16619180588e77 0x190a065c3230195) (w 0x73412743238522 0x1e8e0fe87be849f 0x13123d7c3f91c59 0x28c406b47b58832)) (q (w 0x1f2e01f83b68f6f 0x31623ebc72716c5 0x8430b47dd8286 0x21dc4e782da8fc3) (w 0x1bf43c847f3854a 0x182c14187668ffb 0x20061f487668fff 0x1d1407a82830ee5))) (q (q (w 0x1aec03088011b46 0xbc431240f58d92 0xcec1d148019616 0x367430c82510b02) (w 0x9ac29985630d8a 0x145b3823b140a 0xe8e017803303ee 0x1b1600387a302d1)) (q (w 0x201601783a31479 0x1ffc0cc8b4101e9 0x1b144028cc105c6 0xbc01980830746) (w 0x33bc05340f5813e 0x9aa1d1c2e30ece 0x182a0f4c23103d2 0x7a400489370746)))) (q (q (q (w 0x56a0f4c2e303ee 0x9441c5839b0956 0x1384004823104d6 0x62c0cc843b126e) (w 0x3304170829d03d2 0x20c0fb800b14d2 0x1efc07a809f005e 0x56e01781f7000e)) (q (w 0x14cc0a182d90c15 0x28cc21d86150626 0x27c07a8a0505c6 0x3d6660815b0476) (w 0x9c416f82190b81 0x7dc0028bff180a 0x7dc07a890905be 0xd44466878882b7))) (q (q (w 0x12f458541e98cca 0x56c088827104ea 0xb660fb80f51212 0xb643e4818f0f0d) (w 0x3d4484815b0222 0x149449140f583ee 0x14944ed827282b7 0x23aa16cc23d1bfe)) (q (w 0xb6426f82a702b6 0x1754059415b912e 0x20a2059c8e51c36 0xcac24142a78a5e) (w 0x14bc45142d9866a 0x120e11d8b948747 0x98a123c477048d 0x1d5c4c981d50ce2)))))) (q (q (q (q (q (w 0x6f41958a8b1782 0xaf225ec1b9044a 0x2a6215ec0e905f2 0x85c30342f9899a) (w 0x2e546ad8565045a 0xf9410442178656 0x1602338c09b0b83 0x85c6ad81c90c32)) (q (w 0x257c0aa84f3066a 0xcdc19c81bd13f2 0xcd60dc87eb097a 0xb3219bc2a109a1) (w 0x25242dd897d01e2 0x28ac3408c5b1282 0x7541c883371776 0x120c10b85650e36))) (q (q (w 0xcac19781bd044a 0x12f43f387eb0372 0xcd43fb87fb09a6 0xcbc19b82168673) (w 0xcde248811a842f 0x1b164be85bb93b2 0x1c6c5dd87ff9282 0xcd43fb832b0906)) (q (w 0x6e43f584bd042e 0x6e43e68339037a 0x2f043ab863c842f 0x85c35782250fce) (w 0xe4434843358372 0xd443fb84010fde 0x120e1a187ac8673 0xce46f14805865e)))) (q (q (q (w 0x140c07887188673 0x18cc3c08735031a 0x1aa440286c90672 0x9f463a86908673) (w 0x91c19a83390ff6 0x1abc5e081bd065a 0x18f219ac1b9042e 0x91c4e087e7044a)) (q (w 0xcd40de81b9065a 0x1d5c5e082170d5e 0x2502123c1b91782 0x145c3a480f112fa) (w 0xcd635486c90c66 0x1faa19cc50d1531 0x1c2c70488730476 0x91c0dc82250dae))) (q (q (w 0x8ee3fb82170d5e 0x140e15f81090ffd 0xecc1b786d91c59 0x326c37b835119e2) (w 0x3544362871b1282 0x8940c088471382 0x91c0dc868b035a 0x24404b82170d5e)) (q (w 0x14364e087ea8767 0xecc37985031062 0xece11d87f70372 0x2e14185812d02e1) (w 0xcbc04384d113b2 0x4243c88cf0825b 0x1e2c0d0812d1282 0x1a54376850b0ca6))))) (q (q (q (q (w 0x35443f3871b0722 0x6f434581ad1382 0x91c3648943141e 0x1fdc10b86af0372) (w 0x8ec1d987fb0fd6 0x22c04b80910ed2 0x4b60dc87cd0372 0x123c24f811f027d)) (q (w 0xb2c024821313e6 0x33c20b8c1d50406 0x1b144a0811f1b12 0xa1c0e980e90316) (w 0x15a438a41ad850a 0x6b4171830310f6 0x9d4142828703a6 0x1cd4376817104e2))) (q (q (w 0x1cbc389818b0fce 0x5dc34089490dd2 0x382438d41718d5e 0x5c43f589c11aa2) (w 0x1abc11286d70e16 0x6e412387f7042e 0x1aa4045817d0ed2 0x4b604181b9025a)) (q (w 0x129c376894f13f1 0x27e2096c1b9025a 0x37e40c2405f80be 0x1b2431989f90286) (w 0x1fec0b8c6a9025a 0x6e20d6c1b900be 0x120c432417182e2 0x6e40d6832f02e2)))) (q (q (q (w 0xd4470186c882e3 0x27046fc8334835b 0xe441128c5b0a4e 0x1c6c09682170d5e) (w 0x1fdc12381b91aa2 0x1ffa0e9c7eb02e2 0xe4470481ad1382 0x4b41128d510e36)) (q (w 0x219436b870b0fee 0x6e4123817103a6 0x6e63f582170d5e 0x6e20e9c6031621) (w 0x85e2528c13002a 0x261a11dc4670e65 0x1b8c1908a4506e6 0x1cdc5c742478d1a))) (q (q (w 0x209446c8184866b 0xece36486330d0a 0x93428b80970f35 0x16da241c6c90c66) (w 0x1b4c5e04247848e 0x127e4c58bc0891f 0x129604b835507b1 0x7c1b5861d07fd)) (q (w 0x51425683d307aa 0x18840854503849a 0x44c01f80aa8217 0x1a162eb8dc68c43) (w 0xac615c82b10ba1 0x118215cc68510b1 0x11a304c67f0c12 0x151a023c4950226))))))) (q (q (q (q (q (q (w 0x2efc21a439d873a 0x36e20e80da886b 0x1a160de81bb1055 0x1a2e23189f108c9) (w 0x2d2348c3d10971 0x9ba05ac0bd0786 0x10943b1819901ee 0x210400580050922)) (q (w 0x1346208a0d14d2 0x1f2c1cb426f8832 0x24e41378d691252 0x29a4420800b0316) (w 0x138c24a8d6884df 0x134420826f0b1e 0x2b24271426f8016 0x12560058d69161a))) (q (q (w 0x265c1ad81131681 0x2c24a84e10ade 0x27c07b8bc0892b 0x109403e80f7816e) (w 0x12444cb81990016 0x15be0c584950a46 0x1b2357c07d02e5 0xa4232890d0572)) (q (w 0x1d34357815514ae 0x265c0cc856f0082 0x12440f2848d084a 0x62c30c852308ce) (w 0x79624a826f0016 0x1c3df85631625 0x2f0401980310106 0x27c0aa826f0226)))) (q (q (q (w 0x1f405f80b704ea 0x62c586800b072e 0x7944948d69007e 0x1f405f84971622) (w 0x62c586800b072e 0x7944948d69007e 0x62c1cb807d02e6 0x24a458684950016)) (q (w 0x272a137c1e51ad2 0x1ec1a3800906b6 0x2da004c00b00fa 0x3ac00482b98dea) (w 0x9bc3108139027e 0x2c344948113007e 0x7960c581e51ad2 0x165a137c18b1509))) (q (q (w 0x9bc49485231592 0xae2137c00b0316 0x66429185970086 0x2c0c5826f1ad2) (w 0xe24186838484df 0x165c590835b0086 0x35a40cc852309ce 0x79400580070316)) (q (w 0x165c0b580468087 0x22023c00b0a46 0x188409f813901d6 0x44c0238929007e) (w 0x260c5826f0086 0x10ec089803f0c11 0x1c0c58009132e 0x10e6fb889e8013))))) (q (q (q (q (w 0x2f0413a8083101a 0x58a023c929013e 0x158c023806d140a 0xc424b80051622) (w 0xcfc0f282af0066 0x2dc05f800715d2 0xe5c03e818b007e 0x12444948b0d0016)) (q (w 0x163c07b40318012 0x2c212819900fa 0x265c0c58d690012 0x16941e540478062) (w 0x1abc6b38909074e 0x9c531824f0512 0x1f402380410e9a 0x121c24684250b1e))) (q (q (w 0xc46b489970332 0x140c581e50012 0x2d0449440098016 0xc6014802d0332) (w 0x35a428f848708c5 0xb40148031007e 0xf12014c0090016 0x1b2435d83d3031e)) (q (w 0x118c299834918ae 0xc600483db163e 0x1ba4397818f1919 0x2752020c535087e) (w 0x2cac2928747031e 0xc408c89df0082 0x103c20884391502 0x165c2438aaf07f2)))) (q (q (q (w 0x18641f9851f07e2 0x62c4cb819902fe 0x2f02018c0090016 0x8642fb4041886a) (w 0x104023c27104e6 0x2d0437a83490072 0x147c055813f07b6 0x1244089813901d6)) (q (w 0x2c00480290316 0x44c24886090062 0xa4003818b0062 0x168c3e188fa8063) (w 0x9d410c8d170bee 0xedc01c80b5008e 0x2b2437a8463068e 0x188409f813901d6))) (q (q (w 0x241ed800b0316 0x44c4948b0d0052 0x186a004c0311ad2 0xc46b48009092e) (w 0x17c26f85fe8013 0x5fc248852307e2 0x1aa40c9818f002e 0xa627080090316)) (q (w 0x54c263806702e5 0x188c01484e10316 0x12441e040298f52 0x2922018c41b132e) (w 0xa420d803109c2 0x86c02740298c46 0x117a018c0b70176 0x63c3e440418922)))))) (q (q (q (q (q (w 0x3ac031406782fe 0x34014818b09ce 0x13400880670a3e 0x147c499817e80cf) (w 0x1fac3e48847031e 0x5a033c0670012 0x1d9a05ac6a90326 0x188c3e480670326)) (q (w 0x2ee17985f480cf 0x1cbc05d81271b1d 0x1aba07bc5d70dd2 0x1f420e80311ba2) (w 0x121c24684250efe 0x1cf407b80870a46 0x19c0bf80290012 0x1cd40cc89970316))) (q (q (w 0x38da07bcdaf1ad2 0x33c26f81139ba2 0x1234212807d0062 0xa400480870a46) (w 0x6644cb818b00ce 0x33e07b8d690e6a 0x354c266859d19f1 0x14cc05d84670a46)) (q (w 0x5fc6d780f7019e 0x19c014818b1ad2 0x36cc15b8d248177 0x33e2918d530d42) (w 0x80c03a88f10381 0x2c605880b7017a 0x2b405181b70489 0x1faa051c07500f6)))) (q (q (q (w 0x9d45898bc1013a 0x2c404180a3017e 0x35541ec40a3819e 0x22c66d40ad85a2) (w 0x2f02056c0ad1792 0x1a846ff838b1ab2 0x2e5c3e480b5015a 0x82c48781150146)) (q (w 0xd241be86bb12e2 0x306c3cb86c90d72 0x17c41148b050676 0x11142488523099a) (w 0x19c01480090316 0x28e30d85330176 0x148a056c113016d 0x28c043861b0922))) (q (q (w 0x19c014818b0176 0x2b603a80ac8147 0xd8c231812900c5 0x125c01480ad0096) (w 0x2c3400481611ad2 0x19c05186191252 0x271c22040638316 0x35a424b802900c6)) (q (w 0xd8a031c0a30c32 0x43c0718463186a 0x2c34494849700c6 0x2405186191ad2) (w 0x21c23d804c80c7 0x19c014818b0a46 0x18e0318445160a 0xc0415a837b0f7d))))) (q (q (q (q (w 0x188a051c1151602 0x124431140ad80c6 0x1a471b40ad815a 0x163c03e8031152e) (w 0x6640318425091a 0x2b46b48735132e 0x240c5802900ce 0x5840a88d608053)) (q (w 0x240c5807b04aa 0x24a45868d690052 0x54418980288063 0x1f0a031c029161a) (w 0x23ec05b827507b6 0x18c11f806b138a 0x5440b6800f0092 0x2c346b480290316))) (q (q (w 0x48a007c0311252 0x4c0248df10432 0x43c071816d02de 0x62c0078161029a) (w 0x2c346b480290012 0x3e01887431252 0xd1c009829f01c1 0x43c0718c350092)) (q (w 0x5841cb820b029a 0xc4007807500fa 0x35a458689290e86 0x3e01480090316) (w 0xa40878acd08c1 0x6ec18740138922 0x111458280130372 0x3c24880290012)))) (q (q (q (w 0x53469083108027 0xc600989970052 0x199a031c18f0d51 0x17442eb846705e6) (w 0x3442a5843d01a6 0x53401884251806 0x5fc00480630052 0x265c39a86191b5e)) (q (w 0x4e0098199001e 0x74429180eb0a3d 0x1ac18940318022 0x146c2cb804b016e) (w 0x62c0a880750062 0x124400980110052 0x2a945e04031801e 0x3842031c2250472))) (q (q (w 0xc5a033cd430326 0x190c31a829100c6 0x18e03680670c2e 0xddc1bf8b0101e2) (w 0x124430c80130052 0x5ca035c00f0332 0x1adc03583470786 0x544008818b0a36)) (q (w 0x1ae00780130052 0x243c078811500c5 0xd04291808708f6 0x62c0cc849100d6) (w 0x186400680110012 0x4c0148151001e 0x14cc0ba8c208013 0x13340988cf908f6)))))))) (q (q (q (q (q (q (q (w 0x36bc0c781730022 0x24018807502fe 0x4c014818b02a2 0x26026800f0c32) (w 0xefa006c27d0fc1 0x3182007c6f30932 0x6345e040138286 0x16c02e8c5a8053)) (q (w 0x40422586588063 0x1ae1168bc080c7 0x2f0203dc9d31781 0x32c44940ad92b6) (w 0xa4429040b18fea 0x2d60ef89e3059a 0x2f0205dc39f0a2d 0xaec5e040bf89e2))) (q (q (w 0x3465ad8bc0819f 0x1f7a014c2bb0051 0x34e44c88bd1776 0xe342858c670529) (w 0x2960528bc081c3 0x3ae04e809f0379 0x227a07bc415104d 0x1f42089ccf10176)) (q (w 0x48e3e787d9135a 0xf8436f86bf0c51 0x25844a386fd09b2 0x1a0436b89ab0e66) (w 0x61402e81ac824f 0xf8470d84050122 0x241c4b089470dfa 0x1b5c4d58733020e)))) (q (q (q (w 0xd4467886170d02 0x4c61818d6e8253 0x1b6a09cc2591b81 0x29dc1f283510dfa) (w 0x18c3fe8a7682c7 0x187429d862880c7 0x1d1429380970a9e 0x58c37e88cd072a)) (q (w 0x29dc1a8871d07ca 0x10c44d141638442 0x1f4428087da82d7 0x20d20b7c7cf133a) (w 0x148a0b9c83f1776 0x38b4233817905f2 0x1b2454a818b15e6 0x6bc13141758802))) (q (q (w 0x25b415941d18362 0x80e39f8ca683cb 0x104a105c047171d 0x4243794229850a) (w 0x1f7c4d48778845b 0x9163648dc90c66 0x112c3ef8bc907ad 0x9143998dc90d76)) (q (w 0x42441642458d92 0x95606588b8849f 0x14b405984170ddd 0x1bc2059c6f90a4a) (w 0x1b62137c52d0a16 0xcd41054289828e 0x3c4041820b83f2 0x1b2431986f3030a))))) (q (q (q (q (w 0x76623381d8852b 0x4ec01f80d9023d 0x384c2fa40d98282 0x5944c7411f90b2) (w 0xa545e0413b8416 0xf94624416598b2 0xade425884d056b 0x2f042df85250271)) (q (w 0x51415f894b0906 0x2be44b542b982ca 0x6040068bc10272 0x5942eb82b901e2) (w 0x1fa442c86b913ae 0x12b437942b9909e 0x105c3b7835719f2 0x1aac2b885af0b5a))) (q (q (w 0xebc2f981bf0c4a 0x93408f85d70c5a 0x18cc35d82810e5e 0x384c36487510dd2) (w 0x213c3f48859105a 0xae642585490572 0x7e436981ab1a61 0x2241418bc105c6)) (q (w 0x2263f4884f0ece 0x2bca15dc593131d 0x1bbc20b84f506a6 0xebc34d86b30a52) (w 0x1b742eb8bbb0daa 0x185c3648907152a 0x100442787e910b2 0xbe61ed817485a3)))) (q (q (q (w 0xae400482d100c1 0x91a15cc84b0a92 0x14bc4f742d187ca 0x196c07388008607) (w 0xe4452a852b0de2 0x15242e4884f10aa 0x1ae442c870702d2 0xc3642582b9056e)) (q (w 0xc5e29d853d0b65 0x267c6ac83530e11 0x14ac4f786ef1782 0x1aec38385870a4a) (w 0x1b2435c83910b3e 0x1fa4311816910aa 0x240308549108e 0x290a19ac30d0572))) (q (q (w 0x18dc037807502da 0x9c4478898f0416 0xcd4425416d83f2 0x7540038a6a84e3) (w 0x1a1c1488cfd0fe2 0x14bc4b986170c86 0x1b408482b902d2 0xcd6186800900c2)) (q (w 0x2954292863f0fe1 0x33f41c8829103aa 0x42470988550c86 0x185c343806100da) (w 0xcd400486b90e0e 0xae4186819704e2 0x9b613a826c84e3 0x1452138c2711095)))))) (q (q (q (q (q (w 0x144a15cc3dd09b6 0xc3615c862d08f2 0x76219ac4f50cd1 0x1b2439989070d76) (w 0xc9c2a341d98c2e 0xaec09c4327961e 0xaee041809b1782 0x841c586bd17a5)) (q (w 0x213c6c9827d06ea 0x59219fc3e50fd2 0x26c00643578286 0x25e44f283c886b7) (w 0x78420382d51702 0x1ea216ac52f00ca 0xd5c263437589c2 0xd5e138861b06ea))) (q (q (w 0x50c0fc890d0989 0x145c0b28bc101e2 0x1fa415d8375001a 0xd5c138861b109e) (w 0x1024214851e86af 0x1bc436185230a52 0x1ea407387670e42 0xa0c2eb84670e4a)) (q (w 0xdd408f86811616 0x213c3f4882d1c26 0x9c430d805f094e 0x15242c1835710b2) (w 0xa4c3c4411f888a 0x1bcc28b864306f7 0x1fa44168e130212 0xd5c08f8061094e)))) (q (q (q (w 0xc2425d411f84e2 0xc2629784dd0d42 0x31bc38181c70481 0x137c1cd81fd1632) (w 0x14bc48282d508ee 0xc2458a82418606 0x186c02f82d5120a 0xc0e08f852f04e2)) (q (w 0x1dec20a89af0745 0x119c2be43578a5e 0x1ea4390852309d6 0x384c05387670a3e) (w 0xfe420f8309105a 0x18412783570976 0x47c181852f01ae 0x29e30d827100be))) (q (q (w 0x75425082bb0b71 0xddc52886b71316 0x148c4ac83f70702 0x64c0c587710dae) (w 0x243d5804d09c2 0x47e30d8271014e 0x18bc3f581110f45 0x12ac29183f30a3e)) (q (w 0x62c08f84e10f0e 0x1342708b0f031e 0x29c00487ab00be 0x16208fc61b04e2) (w 0xf6c057820d158a 0x1c4c39789490bae 0x1ba434082930a46 0x384c3c386430956))))) (q (q (q (q (w 0x160c25387e910b2 0x4243d5818f0316 0x47c004806100da 0x186c02f804d09c2) (w 0x90202cc0a704e2 0x2ddc67e411f80be 0x1a0471689490692 0x93c036852f00ce)) (q (w 0xe8c1fc800900c2 0x13843d88b0f023e 0x9c4053861b009a 0x13c4493420d80b2) (w 0x83428f85230a32 0x62c08f835709be 0x13843d88b0f0012 0x29c30d805f009a))) (q (q (w 0x16602c852f04e2 0x19aa02fca8b1781 0x29e0a984c5073a 0x23c208fc45b1219) (w 0x762039c98f00e6 0x341c006415387ce 0x29f20ecc7f91136 0x3512106c53b0a7a)) (q (w 0x23c2120c1f90556 0x2f040fc898f115e 0x106410480831b26 0x93e13e80208413) (w 0xaae0dd81bd080d 0x3ae0b680eb13dd 0x1820b6c105030d 0x3c40a182bb8a86)))) (q (q (q (w 0x384c4a58c590422 0x4c3794211905a 0xc0e0d78dda8027 0x213c3f48d930019) (w 0x4e41abcbc10613 0x145a1bbc0590a6a 0x172c041896b01e2 0x50c26384c500e6)) (q (w 0x225c0fc829513de 0x186c02c837506ae 0x1a3a14ac27106ee 0x15fa1abc6170c6a) (w 0x167c18d83df126a 0x216442a827d1b3e 0xdde3748713109e 0xd5c0ea825918dd))) (q (q (w 0x16429a81391782 0x62c07587668273 0x3ae02688970012 0x2f041ab81af06ed) (w 0x13840c987b101d6 0x186c1388139009a 0xdea075c059052a 0x190c28b86f30fd2)) (q (w 0x29c28f80168273 0x11841ac840f0836 0x12444d284630a46 0x115c03081a312fa) (w 0x4e414180f10212 0x216446882e91782 0x14d43d484e10046 0x186c02c8271094e))))))) (q (q (q (q (q (q (w 0x414b401781d6 0x197c33b813303ce 0x1d4463e82810c4a 0x21644168e130422) (w 0x9c42a4884f0fd2 0x3ac3408949002e 0x5e3da80608003 0x7545e085ab0cd9)) (q (w 0x25240d980af06ee 0x14d403086810c86 0x424004806d1a52 0x3ac036800900c2) (w 0xe72011c0590002 0x12ac24e87eb129e 0x147c5e083410256 0x1d9c3c383770b3e))) (q (q (w 0x6cc0c584a710aa 0x12fc35c86430e0e 0x63c0c987b10212 0x225c02684e11a52) (w 0x24030806d0046 0x3ac138861b0002 0x176c446400180b2 0x29e3ca85b08047)) (q (w 0x2f042db826d0b19 0x1c4c0ec83cf07a2 0xb5a057c0830dd2 0xfe44ca861f03aa) (w 0x45458084610692 0x16840df841700c2 0xb8c709815f05e2 0x282439285f30ce6)))) (q (q (q (w 0x1a042b484670e5e 0x1fa442986c70dd2 0x442c85d7109e 0xf942818a7681d7) (w 0x6b40c080ca8267 0x3c408482ba8273 0xb7c14e804682bf 0x64e08c81f71826)) (q (w 0xa7454e41b39782 0x56c1fc869083cf 0x1b740418193170a 0x64e3408a090d92) (w 0x846205850b0d85 0x6ee2688ccf0375 0x5c212cc46711d9 0x1334512426d8e52))) (q (q (w 0x9c65228a7708ce 0x200429688250aa1 0x25c384861d0dde 0x1a045048145028e) (w 0x27457d82728507 0x12bc38c823d1bfe 0x1d9c141818701e2 0x15a45e0878d01ea)) (q (w 0x2824686884d0612 0x1b2434087130c66 0x1fa4429884b0dd2 0x2762228583109e) (w 0x3c45e081930309 0x1b243798c590c66 0x2f020c9c8531096 0x2740c9409f813e))))) (q (q (q (q (w 0x27600080eb10b2 0x39c2ee860f014d 0x1cbc3898d8f0ad2 0x1fa442782e90ea2) (w 0x2164374882d10a6 0x2ca04ec001013a 0x214c1a886e10ad2 0x1ba43978713109e)) (q (w 0x1a0450486c9152a 0x274075858300c2 0x56a04ec8590002 0x31641a88bc101ea) (w 0x1bcc07886811412 0x1b2431981850106 0x326c1408832814f 0x213c184859f1862))) (q (q (w 0x1ba4389885510a6 0x2ce425814710b2 0x1a5425c84d50421 0x1b740488391169e) (w 0x1b2431981850036 0x212c42a80b30de6 0x3ac04e80010fd2 0x142c3ca40b3888a)) (q (w 0xfec0d6809702b7 0x1fa442786f70722 0x64e4258145028e 0x1bdc12683fb02b5) (w 0x40408387e9109e 0x212c42a81930de6 0x1b24319806110a6 0x27604e80010166)))) (q (q (q (w 0x134c4db8467001d 0x34341ba884c801f 0x52a059c8590f6a 0x32c02e80c3020e) (w 0x184080c4a70272 0x3ac04e81430166 0x2ce00088530fd2 0x11941b18d930365)) (q (w 0x4e604184191422 0x216468680a71099 0x3c409c806110a6 0x1bcc3648633030a) (w 0x17740738794814f 0x15a43398c310e72 0x2cc05388550b3e 0x27407586e90e26))) (q (q (w 0x214c42c87e9109e 0x2cc37940a78002 0x24e427287a88273 0x22dc3c383970736) (w 0x1cf409c80f101f2 0x274075800101ae 0x276053882d108e 0x274075c22d00c1)) (q (w 0x276053882d0166 0x1a6c33281070429 0x1aec31989ad06a2 0x29e36486dd152a) (w 0x1fe417b80010086 0x2403081971136 0x2ce04e89eb013a 0x4e645c86651131)))))) (q (q (q (q (q (w 0x5e442986651095 0x243648a9500c2 0x10bc0be83ba82b7 0x199434d89ad02ea) (w 0x22e444c83511532 0x2a543198061101e 0x1c9429c86c90dba 0x214a0c9c0090d02)) (q (w 0x11ac24041b38002 0x175c3638ca308e6 0x1c4c03082210366 0x282437487410e5e) (w 0x2434087250a72 0x274059815b0326 0x11cc36c40b38002 0x5f404b809119e2))) (q (q (w 0x2403084b9035a 0x38b42398b3082b7 0x13540ad84a91c36 0x18cc54a869b09ae) (w 0x1841a886c90dba 0x1bf40ad42118012 0x1841a88b4f0722 0x744ca415b8012)) (q (w 0x11cc22381890db2 0x2418f401d8892 0x6b425884548313 0x1840bc817b06a2) (w 0x243648a950366 0x3843a2417b813a 0x33c41c9817d020e 0x1b7435d822102b6)))) (q (q (q (w 0x100c3408a090d92 0xe4c00e800900c2 0x1c4c00480610df2 0x15a446486330dd2) (w 0x12dc1df86811412 0x21640bd86c90dba 0x404e80b30366 0x15a4464817b0422)) (q (w 0x1a0450481b310b2 0x14f44044001813a 0x1cbc38980010a7e 0x212c0d988590dd2) (w 0x2740cb884c8003 0x147c2338340803b 0x13141fc841508a2 0x1840c5814302f2))) (q (q (w 0x130a059c4e10012 0x119c1fc8341154e 0x386270845308aa 0xd04261846713b9) (w 0x1d140d683db0716 0x62c1a880e102fa 0x2a5435d800900c2 0x1340d984e10d92)) (q (w 0x6000809d003a 0x7631a81d10041 0xc8204ec2310a89 0xbec04e40e18502) (w 0x9d442a86d304d6 0x159c2bc85b711fe 0x3124425409d83f2 0x23fc1cc415b87ca))))) (q (q (q (q (w 0x1a74315836b06e6 0x38617280e082f7 0xa6a0b6c09702d9 0x45c25741b385f6) (w 0x18423681628423 0x18dc117860082c7 0xf8c1ef86d8842b 0x1f14128828e845b)) (q (w 0x47c3f5895b0742 0x8be20d81f9011e 0xe2c23389671b55 0x1bac1ea88e30a2a) (w 0x2f0413e80210d7a 0x213c00085c1045e 0x45c136422f8fd2 0x23c105813b131e))) (q (q (w 0x8bc0418d931782 0x240a08bc2b707ca 0x24fc545809d0692 0x367c010871e813b) (w 0x2745e0802184fa 0x92a09dc7e9109e 0x159c08f806f0992 0x2a2c4c7807311e2)) (q (w 0x364c5e081f9127e 0x215429a813b0106 0xadc1f28001022e 0x9040d08e36822f) (w 0x2f04180831d0f52 0xc240a184cd1092 0x5940448a830e66 0xf944238001022e)))) (q (q (q (w 0x211c16a82088113 0x2f043868bd6822f 0x14bc560833f1196 0x47401b898a823f) (w 0x33344b586050602 0x27604e85c10b96 0x2fc464085e30579 0x290c03782150f52)) (q (w 0x1cc4788767000a 0x20c045820b131e 0x45c08f81f9013a 0x82037c00107ca) (w 0x21540378bc11b26 0xf940448117023e 0xadc000884f0fd2 0x1be3c881288043))) (q (q (w 0x25c52382fd0a15 0x11e407981870de6 0x11fc42a8d01076a 0x1fac3c380510e52) (w 0x14cc5c3808f0146 0x119c54187e9109e 0x1b2431983e50e66 0x1c1c0b186810e4a)) (q (w 0x1b8c35d8a951412 0x1a0435c8bc1085e 0x2a0c39986e90d92 0x442983e50612) (w 0x14601082b7094e 0x133439e88410375 0x19d453b827108ce 0x14401082110832))))))))) (q (q (q (q (q (q (q (q (w 0x1ce37486e3056e 0xd4406580630ce9 0x1b8c427885307ca 0x88436486bb0dd2) (w 0x184031c6811412 0x14401084a700e6 0x864268847056e 0x42428281e90e7d)) (q (w 0x18cc3f48853105a 0x46a028c6c9152a 0x544be89d9092e 0x14403040738016) (w 0x1ba4389824680a3 0x164c6cc812c8113 0x20c5af8273047a 0x17042308aaf08ba))) (q (q (w 0xfd4040408f8a6a 0x1314509804f09c6 0x118404180d5021e 0x1ca426f841b0b82) (w 0x206010882c809f 0x23c554841b0379 0x1ea42668275161e 0x119c53b80891782)) (q (w 0x2aac1f283090ece 0x1b8c2a485eb0fd2 0x23e0a985350dd2 0x215439c83730ae9) (w 0x5ec35a86ff009e 0x2f0426c86a3134a 0xae423380e114ee 0x2aac1f283090ece)))) (q (q (q (w 0x152425385eb109e 0x1c4c371868d00e6 0x23c36486bb0dd2 0x40a982b70042) (w 0x39c3c8404f8102 0x1fa41f282b90112 0x20637486e3109e 0x18441681090176)) (q (w 0x42f58549009e 0x29c4242404f8042 0x1654379859d01f2 0x1cc419384c10286) (w 0x119c22286e90e26 0xd9c2b5873910aa 0x1ea4266842f0f3a 0xf9415c80e114ee))) (q (q (w 0x213c3f488531556 0x1ba4371868d0bd6 0x13c0288533105a 0x13e01082b70002) (w 0x35427d84cd05d5 0x15845098143129e 0x3c42ab81db0bc2 0x129c45b88410f42)) (q (w 0x239a028c0d70832 0x1e1c50980f90286 0x144233849709de 0x83c20c866107ca) (w 0x40278021056e 0x424040801280a3 0x15240288061105a 0x401082b70bd6))))) (q (q (q (q (w 0x4e237801280a3 0xb62040c4a30c25 0x124422b408f8662 0x2f2c1d68a46813b) (w 0x1d84537834b06a6 0x11a402e86c9152a 0x1aec0a28bd30e96 0x28e08486c9149e)) (q (w 0x9ba007c00f1125 0x1cec08540bb836a 0x145c63282cc8197 0x5a06bc6811292) (w 0x4cc266884b00c6 0x1fa4427867514ee 0x1aec31986e90dc6 0xb3200bc1430d92))) (q (q (w 0x1540ef80950f0a 0x16c27a8e2a80ab 0x3fc08281810c7a 0x61402e8bd280b7) (w 0x1540c3405d8122 0x15648386870306 0x29dc1a8820d0e1d 0x18e236846907ca)) (q (w 0xf02073c3e51bbd 0x14ac62d40f38836 0x1cb41e683510dde 0x37242378bd9024e) (w 0x416364894308fa 0x348a087cc491069 0x5400580110372 0x4760de84fe822f)))) (q (q (q (w 0x7fa08fc1eb1781 0x7dc5e0412784ae 0x4b60fd8bc08253 0x2f02099c1ed1781) (w 0x9ac5e0413b925a 0x58e11c8bc082a7 0x2f020b2c1f91781 0x7bc5e0417b84d2)) (q (w 0x6d61438bc08343 0x2f020dcc2851781 0x95c51c41bd84ca 0x7a612b881483b7) (w 0x2f020f5c97f1781 0x2b5c5e041ed9672 0x7de5b38bc083df 0x2f020fccbeb1781))) (q (q (w 0x304c5e041fb9212 0x8264e18bc083ff 0x2f02105c93f1781 0x22c45e042159a4e) (w 0x8be12b8d188443 0x2f02118ccd11781 0x95c40842399b82 0x9064978bc0847b)) (q (w 0x2f02123c55d1781 0x26945e0424b8d46 0x9a65548bc084cb 0x2f02135c9bf1781) (w 0x85c5e0426d8b8a 0x9be5338bc0842f 0x312a139cca51781 0x24645e0428184ae)))))) (q (q (q (q (q (w 0x92612b82488507 0x2f020e0c2570381 0x4945e0428585ba 0x90e12b8242824b) (w 0xa2a143cc271781 0x30945e0428b84ae 0xa5651f8bc0851f 0x2f0214dc63b1781)) (q (w 0xbd45e0429d8c2a 0xaee3678bc0856f 0x2f0212bc2570a99 0x35445e040a18142) (w 0x59e0b38bc0857b 0x2f02095c12b1781 0x202c5e042d58cda 0xb6632e8bc085af))) (q (q (w 0x2f0216ec44d1781 0x11c5e042eb8da2 0x3d607a8bc0808f 0x2f0206bc0d71781) (w 0x2403042298452 0xbf625a806085eb 0x3002000c0010f91 0x2a8c5f3430983aa)) (q (w 0x31419a41318262 0x15c00d81b10456 0x203448582c70596 0x38c0e0422b83be) (w 0x9f411540e38282 0x213402787c88283 0x4027c6190c46 0x1cfc13880608383)))) (q (q (q (w 0x18cc4a1801702b6 0x198442687c90d92 0x1f4a00bc1c1057e 0x186400b415b81ce) (w 0x430c86230002 0xb9c07c82dc802f 0x5c02c87c881f3 0x8ae23785f480b3)) (q (w 0x2354109c2130c0d 0xb32138c13f0156 0x167422142dd8612 0x98456283d68613) (w 0x13e0278058863b 0x160c66a80511099 0x16430c8017009e 0x5e02c86190c46))) (q (q (w 0x1e52027c49701e5 0x18640004051885a 0xc0a079c62300b3 0x167c22141b18362) (w 0x26ac21885de8607 0xdcc39c431f91ea 0xc7c3ce83ed0e66 0x42f5862d0e56)) (q (w 0x186442787e9109a 0x4374868d01c2 0x5e00b88550382 0x110a0e0c0ff0ec9) (w 0x9f45d286e90e26 0x1a7c4d5431f91a2 0xfac17287410f3a 0x1f0c5d286e907da))))) (q (q (q (q (w 0xc862cf88d104fa 0x15fa00bc0f3002d 0x9dc31340f387d6 0x1a1c58582c70596) (w 0x386423842778c2e 0x5c41642c78ad2 0x9845a283d6802f 0x5c01087c88597)) (q (w 0xd944078088802f 0x5a010c3e504fa 0x32f4476401780b2 0x1f4202cc7df1c4e) (w 0x4a416f432794ca 0x188c00b43358222 0x383a000c0010c32 0x24942ce8d5b0ace))) (q (q (w 0x132c0ed8a1e802f 0x3460688000867f 0x22e2192c001064a 0x1c8c5d54357826a) (w 0x1cbc41f88bd18f6 0x344418c43598dd2 0x4d43dc4319913e 0xc4e189800086cb)) (q (w 0x218cc3191141 0xa7c00042998532 0xa861508000853f 0x211ac2350001) (w 0x2724000423f847e 0xdde3ad800086eb 0x20acc1590001 0x554000415782ae)))) (q (q (q (w 0xc2e185800082ab 0x20a8c1510001 0xc3c000414d829a 0xc5618a8000861f) (w 0x2188c3110001 0x1ac00042a5854a 0x58e0b1800080d7 0x2154c2a90001)) (q (w 0x26c400042a38546 0xdf63bb800086f7 0x21bfc9770001 0x2ca400043818f06) (w 0xe263d28000870b 0x20f5c1eb0001 0x1f8c000438d8dce 0x7b60f680008727))) (q (q (w 0x20fbc1f70001 0x7ec00043979046 0xe6629b800083f7 0x21ceccb10001) (w 0x2224000439f967a 0xeb644580008747 0x21d7c6490001 0x88400043b58d96)) (q (w 0xeee45f80008443 0x21e0c54b0001 0x230400043c389f2 0x8c611880008793) (w 0x21ebc7170001 0x244c00043dd9ba6 0xf9e48f800087c3 0x21f5cdfb0001))))))) (q (q (q (q (q (q (w 0x1c1400042418482 0xf1e1e3800087e3 0x21f9c93d0001 0x32bc0004247848e) (w 0xfde6d3800087eb 0x2201ca9f0001 0x9bc0004405929a 0xe3e1c7800084df)) (q (w 0x2204ca7f0001 0x258c000440b9466 0x9ce1398000881f 0x2209c9830001) (w 0x644000407b80f6 0xa0e14180008323 0x2142c2850001 0x124c00040a98152))) (q (q (w 0x106e4e78000882f 0x220eca050001 0x494000441f942a 0x10965118000824b) (w 0x2121c2430001 0xa5400044299462 0x10b64108000852b 0x214ec29d0001)) (q (w 0x296400044319c76 0xade15b8000886b 0x215dc2bb0001 0x21400041c38386) (w 0x2860508000810b 0x215ec2bd0001 0xb5c000416782ce 0xd0e1a1800085af)))) (q (q (q (w 0x20cac1950001 0xb64000440d881a 0x296052800085b3 0x221ccc3d0001) (w 0x150400041f183e2 0xbae17580008877 0x2194c3290001 0x1c400040cf819e)) (q (w 0x10f63f9800080e3 0x2014c0290001 0xd3427440018766 0x13343dd879d07ea) (w 0x22ac0708a7707ca 0x20fc4508807116a 0x251c37486e30d1a 0xfd21a6c3250dae))) (q (q (w 0x162c53b838b099a 0x1ba437183650b3e 0xc641b2c6d70e16 0xd361128325069a) (w 0xd3447d81350085 0x170a1a6c325044a 0x3fc06280c7182e 0xd9402b8726818b)) (q (w 0x6c0aa87b30f76 0x31430b8907030a 0x1c9418981430de6 0xc4c0aa879f0d02) (w 0x70a00dc325069a 0x2c3402181550a4e 0x1b5c385801b11f6 0x2d3445e401b864a))))) (q (q (q (q (w 0x101c1858a6c818b 0x3fe0da8286818f 0x1c4400981af04a9 0x4e30b84a70212) (w 0x1f543ef81050fb5 0xf5c0b880190026 0x8942538a77099a 0x1cfa009c6e90dc6)) (q (w 0x1f4c44f87f90202 0x79448380130387 0x58c06380610c2e 0x4e192801b0e7a) (w 0x371212ac0631169 0xfe471682550b3e 0x1414089814317fa 0x1b8c25381090e7e))) (q (q (w 0x185c48386e90e26 0x44e36b870b128e 0xacc53b846d0f39 0x1e7212ac7e51072) (w 0x1f646ba8a770ad6 0x95408987c10faa 0x44e37487130dc6 0x241c08981c3106d)) (q (w 0x31c03082250c2e 0xe4c2a2820502c6 0xc94009873d00d6 0x109c34240138036) (w 0x31e20c87b70f7a 0x31c2f48531199d 0x31e3de88570832 0x27f423386750349)))) (q (q (q (w 0x50c0ac83771082 0x83c20380c70626 0x4c00d83250e7a 0x44e0ce87a6818f) (w 0x184189814302aa 0x4c0638617120e 0x31e0aa804c8027 0xd445fe81090f5d)) (q (w 0x24a40218155024a 0x1b417a8163009a 0xc520cec013064a 0x24a40aa8125179e) (w 0xbd40ce82f7009a 0x88a0cec01300da 0x151c0b8857b0266 0x1c2c2c5838b0712))) (q (q (w 0x6d4024859f0dae 0x35a449481550b36 0x1ac0b18545009a 0x4ce1c988fb044a) (w 0x4cc0d2c40b0099 0x1cf400d8013033a 0x6143054013864a 0x185c4838083013e)) (q (w 0x118c17982588037 0x30c01880f10216 0xd2405781850a2e 0x192c0ea802510fe) (w 0x234c4d08aa11afe 0x229444f87f91142 0x23e43858de90fa6 0xafc30b86d7120e)))))) (q (q (q (q (q (w 0x386c0fc86b0804b 0x37a444f87fb10fe 0x101c1fc86c9152a 0xa94482837d050a) (w 0xc94009873d004a 0xbfc08f80a8804b 0xfbc1c182ce815f 0x156403083bd1356)) (q (w 0x6f40bd84cb15d6 0x339436683190352 0xbec1e08a410366 0x59c0ab89050a8a) (w 0x1cf4112806b03e2 0x4c01280af064a 0x58c0b84025834a 0xc04205837b066a))) (q (q (w 0x946b48b0d0c36 0x2aec45c40138026 0x241c08940258bae 0x105c1ee41138c2e) (w 0x230c5bc411f8806 0x24c441e41338072 0x4d441e419d9542 0x43e1f2810e834b)) (q (w 0x31606283a91179 0x6a611283751c01 0x4ca0d9c9e503ed 0x20c4878c01000a) (w 0x1bcc0c2806101e2 0x1b7430b89070406 0x1d443e341338d92 0x10040d9887c837b)))) (q (q (q (w 0x7b40fb41c38a66 0x172428141f78366 0x241c1f2867514ee 0x1aec37486e30c2e) (w 0x83436b870b0d92 0xfc20fcc6e90e26 0x7ea111cc85056e 0x28d431442558072)) (q (w 0x4d42cf84d914e2 0x225415c8a7700ba 0x185c483888f1126 0x1aec37487130dc6) (w 0x29ec3ce405d8d92 0x1b8c3fa889314ee 0x1a5c07086d711f2 0x1ba4389820d0c2e))) (q (q (w 0x1ba43718a45056a 0x118a12cc29d0a4a 0x43a12ac6f504aa 0x291212cc01304b2) (w 0x50c068406380c6 0x15b43ce42858306 0x29dc2cf81e314e2 0x1b8c3fa8893112a)) (q (w 0xad43748713041a 0x65c0f1c01304b2 0x118a0f1c1e305b2 0x3c45b982c51732) (w 0x33c142819100c2 0x1b5c34b890711f2 0x20dc14e85250c2e 0x33e0f1889f0fa6))))) (q (q (q (q (w 0x38412688331c01 0x33c30b8697120e 0x223444d87d3106e 0x54a067c01303c6) (w 0xed40ea8ced036a 0x38b447c83f90aaa 0xa7429285330dae 0xdd4494822906a2)) (q (w 0xbd4084889f0c36 0x78c41b87d3019e 0xdbc1ef89e88323 0x1bdc67881ad0fde) (w 0x6444508ce906a2 0x223406782f50212 0x1f4c44f889b0ff2 0x33e00981e3106e))) (q (q (w 0x29da0c8c53303ed 0x5340e241e39b0e 0xbec05441f782a2 0x2bc035817b0a8a) (w 0x1ac0f88166815f 0x1bc34d865882f7 0xf9450783510cca 0x201c45a8895110e)) (q (w 0x1aec3718617120e 0x83436486dd152a 0x172037c6e90e26 0x1ba437181e30bde) (w 0x78c0fc800e83c7 0x1872007c0e700ba 0x8dc34a85c9003e 0x81c1268a771242)))) (q (q (q (w 0x8341f286750722 0x1b8c38986bb0e16 0x3c037805d120e 0x185c37486c90dae) (w 0x14cc14e801301ce 0x149c25287d6801f 0xe443f7401f8722 0x27ac16c83510802)) (q (w 0x17617a88fb0086 0x1aec385824d003d 0x1b2434a86d70c66 0x227c44688a119d2) (w 0xa7402e800f0fa6 0xeb2007c0130a66 0x5ec1d6401f86ea 0x7c39e84350422))) (q (q (w 0x33c30d800f0026 0x4e69b8c8c801f 0x7e1ba8c1102cd 0xd641ab8bad0621) (w 0x2ff41fc86810e4a 0x7b4189822506ea 0x137420a84c480bb 0x1cf41ce829480df)) (q (w 0x1ed401e8aaf0efe 0xf6007806f0832 0x2bc2037c05d05ad 0x131c266869f0bda) (w 0x16cc1c583ab06de 0xc5c2cf858b0b6a 0x2a5438582ed1c4a 0x1b5c34687130e82)))))))) (q (q (q (q (q (q (w 0x85413a86e90d92 0xfe418882a10a8a 0x14035822517fa 0xf403080d100de) (w 0x1a2470e40cf80ba 0x1c4c30681870a0a 0x27c36486330dd2 0x1bc06780830142)) (q (w 0xc4c02e803d00c2 0x1f6409a87da80bb 0x224c09a889480df 0xd642cf85888143) (w 0x1f42067c191044a 0x39e3ec87db1c12 0x33e189805d019d 0x87a0bdc39f1521))) (q (q (w 0x18436486330a0a 0x78e0de87de830f 0x5b6084816d0e21 0x5b404181d51301) (w 0x5ec41a41ed8a0a 0x10a403081ed02f7 0xdd41d3822502ce 0xcc02941f182c6)) (q (w 0x3c129821501ae 0x91c188829102f6 0x7c40b183a7044a 0x1cf430b86c90c66) (w 0x14e02e80cf06ea 0x185c364863303d9 0x33c029817b00c2 0xdd402e83a7044a)))) (q (q (q (w 0x308464d405382c6 0x1d3a06bc7db0fa2 0x11409ec13d0346 0x8645ce84911a1e) (w 0x104412383110436 0x11613a8163084e 0x6bc38480e1037d 0x1cfc0b683170162)) (q (w 0x6402280610212 0x14c13a821f05ae 0x1a34389863301ae 0x3c37486c90c2e) (w 0x1cf411280cf00ba 0x20fa022c31306ea 0x4d43b94053834a 0x9ec557405d8eea))) (q (q (w 0x17401f81a70cfe 0x17e407884570922 0x18436486330de6 0x18cc029806f0e7e) (w 0x5540ab81670d92 0x1141128143001e 0x40ce405386ea 0x2841ac83570ba6)) (q (w 0x1b7447c86170d0e 0x50c37984cf0d92 0x14c36b870b01ce 0x11411283750616) (w 0x14e06380448003 0x4ca009c0130fbd 0x80c030846101ba 0x3c436486dd0c66))))) (q (q (q (q (w 0x12440a181910de6 0x87c379806108ae 0x1140a1800f0406 0x1b2436e86330002) (w 0x1cbc00980530322 0x6d428340018dd2 0x27846a1405d8452 0x20c1c588d70163)) (q (w 0x141c2d4807b03d6 0x1cfc244407b8542 0x2c432240cf830a 0x1ec128838b043e) (w 0xa842e58abd00ba 0x9d41ba830f0522 0x1761108061053a 0x34dc03dc56911c1))) (q (q (w 0x2c63ec87df1736 0x1494110806100ba 0x8c413a829d09be 0x50c007815902ae) (w 0x1761ba8001008a 0x3b40f78223095d 0x572073c1b306ea 0xfc40348223095e)) (q (w 0x2e72076c1b305d6 0x115c14286410d1a 0x954015849103c6 0x9d40768d63056e) (w 0x4022800f01ce 0x3ac0f1405d80ba 0x1741398275043e 0x1760228143001e)))) (q (q (q (w 0x39e3cf873f043d 0x3ae3798109043d 0x68c01680ab1055 0x3c422b84911682) (w 0xf1425c402d8de6 0xfe4015802d0fa2 0x10a4268815d02ce 0x58c0a186c90dba)) (q (w 0x3ac030402b8616 0xb411280d6805b 0x14c000873d0056 0x3c022814300ba) (w 0x90401c8c008057 0xde46c089548073 0xe46b180ef06c6 0x2d04245830f0542))) (q (q (w 0x3c4041821f08ae 0x18cc00786f3030a 0xac02281430d92 0x17439e842900a6) (w 0x384470a402b8002 0x12e41fc85cd0baa 0x401587d1078a 0x1cbc36486dd0e7a)) (q (w 0x1140a180530dd2 0x357c0de400180ba 0x6b40418d9703aa 0xb43ec87df078a) (w 0x1b5c47c800100c2 0x1140a1805d00a6 0xa441874001801e 0x20c0fd81d5059a)))))) (q (q (q (q (w 0xdd430b8a4f0d0e 0x1b417a81090286 0x6cc29282f50162 0x1340a681ef04ea) (w 0x41ba832501a2 0xbd4206806e8057 0x40368313044a 0xe601586170d0e)) (q (w 0x1f0a022c2250625 0x7541ac8d5f079e 0x293c174808319fa 0x70c08481931c5a) (w 0xe40a180c712a2 0x1b5c36e868711f2 0x2400786c90c2e 0xac000806d05ea))) (q (q (w 0x58c5bd83a48073 0x3c27083f50626 0x4015804d0316 0x1f7c09282c680a7) (w 0x3fc2a2405d8fb2 0xc4c055c06b02ce 0xa44150866300ce 0x1c4c02e80850fe2)) (q (w 0x14c30b86e90d0e 0x403682f50012 0x14e01c802b0e7a 0x1fc4148830b05b9) (w 0x1740848a4f0106 0x185c37486870e26 0x50c0268155029a 0xac39e803900a6)))) (q (q (q (w 0x400482f500da 0xae0b787d88003 0x2843328bbb1169 0x3c30c80008073) (w 0x14e30c800e8003 0x3d40ab815909bd 0x1760688001001e 0x1740d985330759)) (q (w 0x17606883750002 0xa442e180251745 0x7c5fe81ff07f2 0xf4340872502c6) (w 0xb8200fc3130002 0x10e420486cd082e 0x2ff4035800102ce 0xf82012c05d02c6))) (q (w 0x58c01280070c22 0x17400f873d0002 0x11c137401f8626 0xabc0ff81190532) (w 0x59a012c0010252 0x1ac00f8025023e 0x4209800102c6 0x4b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126456857804846),(1,1805962143481282566),(4,1761313),(6,3689560502618242146318),(7,126458871169070),(9,13873068562593222647838),(11,1657453870992351279),(13,5276376821820039626778),(14,130869909538296972857040910),(15,9150621008883776438318),(16,1116948789190844448),(17,8634085152665811779610),(18,74961887286761499214954542),(20,86446866464004035779485718),(21,8634112174271495036958),(22,8301998703547261378586),(24,58830448975883),(28,6937163509908534769177716362305558),(32,1013428126745829526),(33,126458870415393),(34,1261611),(35,833264898251276334),(38,156),(39,1121516718168154259),(40,1837523629790355537),(41,136904634286126),(42,1072090532207275337998464704534),(44,1116976277384519710),(45,262474420197709230964178378775),(46,129208052891694),(47,1040455772025577518),(48,1753174),(49,7464798344880688735215373943234592),(50,1058472920454709362),(51,1116992772810154017),(53,11611234350),(54,12214255649),(55,1053968764359753758),(56,129208119550066),(57,136903627661494),(59,8523364134390055624818),(60,819681523614875679),(61,1616858793592160304),(63,16711385121),(64,614089292400855663495697940594),(66,15167807602),(67,121510666362994),(68,36271538161123059531268128),(71,16644890819),(78,8302012232489628852247),(79,79724190687278),(80,8634112174264851054634),(81,16617317566374386861571314966908362766),(82,129208119345198),(83,299616249924855636294883360799),(84,136901547188390),(85,7158147442550275973166),(86,1121523314097201198),(87,1121496924005982254),(89,56829060904242351094661733644459302939),(90,886458763679773548573985464342),(92,136351656042528),(93,4206335084793312657414),(95,1117019716348600366),(98,13356559730730794418218),(99,1794203),(101,1115169304274302409716920557152235135409668102),(102,435807185773817442327222927495),(103,86444911365854993513177114),(104,15771844654),(105,9150639022727563731031),(107,128657490526238),(108,4381530376503201160564180564213905),(109,1098996516981465202),(112,175925551767584),(113,294036202530990262850913712116798265016367),(115,86446497957020055216848922),(121,2454438987317062286975384001249314),(122,1058469619772219438),(123,1121520566727778418),(124,130872344540039350153633817),(125,8634112118189757710366),(126,117659959230487),(127,92918464438318),(128,542252195393276688382889811995),(130,2454453844713264648405014456647712),(133,212942008510136900825406062598),(135,981884780834897952),(137,819740899927130138),(139,1925315),(142,9150625498736287105158),(145,8486484176280622923806),(147,819747502366441519),(148,100616522227758),(149,896343550366480284259862798382),(150,127004801294382),(152,5050854833395951128523527764975646),(156,846825948758500339643409162262),(157,1044962120431624238),(158,4564077014998454777294213589680264),(160,93702893330992470717554735),(164,1254513719845685641222),(165,3320567070499664904198),(166,10537361555),(167,481938492549881888),(168,10537361547),(169,96768433111086),(170,14698127515),(171,14698111123),(172,14698111115),(173,123159932305438),(175,8080367521303252688919),(176,1008886590141939745),(177,11476754478),(178,127005875298350),(179,873792345753042990),(180,1058472921126355058),(181,2373289539141448770144299003297798),(184,986382336437338246),(185,70730204047590304023756831),(186,557135886064202096774431907871),(187,123158389735457),(191,123709487775768),(193,1288047087694594070),(194,1288047087694594062),(195,8301998703547261378574),(196,8120770593),(198,1288055334098952214),(201,5030607102133806214299579775705114),(202,1058466873409642653),(204,10201727009),(205,100615784063090),(208,127004935774254),(212,1008926174774820910),(213,12148154512),(214,56630687907854),(216,20267261987),(218,97318121644078),(219,873790146729820294),(220,97318390079534),(221,4746643462651248569659384772214898),(224,411077715706092359963135384342587825643526),(225,59487983418475003351059013327171248174),(226,873797843311214726),(229,48384350765078),(231,9150548884212012007446),(232,166029410197518),(233,15638143153),(236,1008859096243503135),(237,1035943925054070831),(240,1058472920454586482),(242,1117015867252981814),(243,824258247879999602),(244,8560329705972183662639),(247,7158129427602614665262),(249,1751926095852224527),(250,1040455772226789511),(251,873797844049551494),(252,8633513125689851895835),(253,129203757498414),(255,968374537145081902),(256,1053965467771535390),(257,57494912166266087438690674832132268058),(260,128104447197230),(261,1044962122311065646),(262,24696889441),(263,986406528108871734),(265,101716906573991),(267,64986515114352048893673518),(270,127006882013353),(271,15100985398),(275,32342455235198897004625926),(277,544998783340699704),(278,247615514129579599920585850886),(279,62870489020577737673375791),(281,1116992766300389406),(282,15772000427),(283,117269752556264099083411545),(284,9150625516330956423214),(285,119303521828896),(286,126455045496879),(287,15771984011),(288,873784648366178350),(289,1053942929662296111),(290,9150233632238432026656),(291,92369312432174),(292,1053939631060500527),(293,1121523315976249390),(295,130869909533786226404089870),(297,96767157788718),(299,8560329705972183736367),(301,247614305093047990154204168202),(302,130872972157180921396854798),(306,1040455773166034990),(307,119309226369078),(308,1040428280677720110),(309,8523368657782637125678),(310,1044962121572474926),(312,614083548195174838264646516872),(315,282280554168840128482416803872),(316,391843407305375775),(319,6979706897),(320,12148154415),(321,7158160957747808624686),(324,16617195862012035563948715911994892294),(325,62870673546573516261883951),(326,36573806387904480635379734),(327,1040455770548789294),(331,168232929878034),(333,8523220006007638736942),(334,15772434478),(335,12148170899),(336,12148170866),(337,12282388627),(338,12282388594),(339,9150643533478379274354),(340,12013690994),(341,66196621597631243743182962),(342,819754100241612915),(344,115461137539186),(349,1040432129304059950),(350,15772180526),(353,168229104672791),(357,827035228702344553834146553870),(360,1020173817974235890582770958368),(362,9150625516329815359534),(363,873782999098736686),(375,130872971697813208642543630),(378,704545),(379,136354475212833),(380,557107777653434323411017146399),(382,12766110732555360362522),(385,111225603105064813412614178),(388,111229919701724856603508770),(389,12013887643),(390,106389161911773265653923865),(391,1458346),(392,1458330),(393,1392794),(394,11946770586),(395,24696889392),(398,827035228664883612133678768142),(399,3984956117322979098656),(400,282282671412527088152913133600),(401,98410049232918),(403,1630431722599104542),(404,8670843513587050430598),(409,3948040130968699535377),(411,68010084208624866600042630),(412,34760196392147388622708762),(415,569518614656015118688978886703),(416,8302021240248908120221),(417,123709756686493),(418,581898015048859899945064489075),(419,116561924391106),(423,7018293122932747845498288541982746),(427,9150620954452648878122),(429,450385803542265887),(430,1630366294208208987),(432,117661167575174),(436,522480784801194034),(438,517963990832963606),(442,15771983918),(443,873796743262683250),(445,101167351931027),(446,124258908299378),(447,1458315),(448,100616455241842),(450,15771869323),(451,16644907145),(454,120410617757835),(455,100067639115891),(457,136904365744242),(459,16375767154),(460,100617327837352),(462,129207314825355),(465,134155586691186),(467,128657491845258),(470,12282314866),(471,101167352037490),(474,136903292002418),(475,7564079388915934544008),(477,124257230577778),(479,50583642456090),(481,1058466321237434482),(483,12282060914),(484,124259511984242),(489,183623811153990),(490,183623811153934),(492,183623408467982),(496,1117016964683849842),(499,9150409299565357351026),(501,85221144535073),(504,124805107114118),(505,873798943561007218),(506,120960977551517),(507,129207784521867),(509,58829979705429),(511,14315123814493904920648),(514,100616723710066),(515,1017933926738837618),(518,11437674927874984124447),(519,75262790422948019398819954),(520,118211795902578),(521,12282183794),(524,120410953375858),(525,100615448477810),(526,100614911615090),(527,109413688991858),(528,981902380739747986),(529,963886882650996851),(530,1040440377856041074),(532,124259243548786),(533,6288161063098064325695458599387167),(534,1058466321237368946),(536,136904835522726),(538,1017933376915955826),(539,959382731456159922),(540,873798945037435014),(541,71031550067823011547111570),(542,12349530226),(543,127008760848519),(551,1540279456911474758),(552,1540279456911474710),(554,1540278906820018198),(555,1013393482733314071),(556,8301854571868054609943),(568,1657453312712507422),(570,19109721492803252088451594549830238214),(580,819734300642762767),(581,968391028141899890),(583,1040432681274703918),(589,1121515617918664857),(591,1044962120432017454),(601,1558296054712647754),(604,1558295504352788506),(606,8523220014803664846982),(616,124258908258418),(623,1058452574858985606),(629,15975272211790069760031),(630,9150625516330956275847),(635,1117019716349010086),(638,8634112174271494750222),(645,1841990940500246534),(646,6752278526787587194994),(647,4427691511731091472418),(648,544988887400505424),(651,17594266599438),(654,14508844000472858901004302),(661,194621209362531),(662,194621209395299),(663,129208120270962),(665,15436898419),(666,15705333875),(668,1666451723256750181),(674,98967590625448),(681,13208337187767973240879),(703,299614134193882740616442740770),(704,136355079848104),(706,3948067150367910387726),(712,68010194893609404044935313),(717,1121498023584948377),(723,15906717868),(733,68010010331576579214426246),(739,2066251526631850164238),(740,199027308847139),(741,124808731189362),(743,1787984033285242952),(744,134154512908402),(748,13872496542212319518776),(753,136905640812658),(754,517972787932479526),(755,15033565265),(762,66528171720760),(766,1121511768352768114),(771,98967590600871),(774,1116992772809949214),(776,70730241085215083955568755),(777,8671010165468115255410),(779,432),(783,1666398390298755122),(788,1747451636638908488),(790,224856839094306),(792,468418345470132256),(793,3514655),(794,3547439),(796,9187577526534184083609),(801,30790016974870),(805,1612355193965133894),(808,3350817),(809,15052993577442152284185),(810,544983387359035417),(811,6774572423133787505701352387002382),(817,11437373169657520209951),(818,12618090917005437362198),(819,66528238829624),(824,8080619713535999737887),(826,6510280736),(827,3186995),(829,1121496924475826326),(830,25841274978329),(832,420),(833,247723820377620494),(835,3547447),(837,8043748798918967836787),(841,71032915316054891789631602),(842,409868250168680467),(843,3547457),(844,66527433523256),(845,104584702257691367991140371),(850,873778601320824847),(851,118207567044679),(852,80273610948638),(854,1585320400987529296),(857,1558295504352436235),(860,416),(861,3514703),(864,195170025144354),(868,428),(875,424),(878,3514715),(882,8671014676764995158130),(884,413),(886,85771705991302),(889,17594266632214),(890,118761685377159),(891,481941791085092944),(896,36271648796553706417479720),(899,3416427),(900,14942272545964605792262),(901,3481963),(909,1053922586415644778),(913,1117021357562339383),(914,3449203),(926,15705358563),(930,1504258906229702670),(937,1062978720179241074),(938,136355885252793),(939,13086613519),(940,9150643533478043730034),(942,986406529451376754),(951,14351814606019314769930),(957,1017933926604423282),(966,24696913937),(970,224307083640913),(974,3689785715037888118818),(976,986407080079966322),(993,7181303856),(1003,896300930824261701660527640582),(1006,85215305531423),(1016,8338910223695174844530),(1030,463901001410535438),(1036,2730433392477196206094),(1038,31133049948863736691679246),(1045,1117016964482875506),(1056,986407080079450226),(1071,17594266599441),(1086,886440030163260558108099764314),(1088,916150590515426508145647042576),(1122,183624952004678),(1127,3383655),(1131,2066251526631850197006),(1138,1693419988130259032),(1140,1035894442466934840),(1143,968374537346556018),(1148,3481959),(1149,128657893703713),(1150,119311374540934),(1155,3547423),(1157,11142297321521979711530),(1160,127008761389254),(1162,175925618925600),(1163,66527366348848),(1165,14508844018487257410486286),(1168,1504261105521393678),(1172,15033565217),(1173,124255217016946),(1178,1657391190573965353),(1181,13577857603715317104687),(1185,3514721),(1187,3481935),(1188,3449143),(1189,25840670990358),(1191,86322065752154),(1192,104580717454739866206322714),(1195,202317321011248),(1196,3481903),(1200,3449175),(1202,2028466291749552949036331521163270),(1207,436896997509955606),(1209,1117015865104793657),(1213,7932924192900087103622),(1214,14430003350),(1219,4427691511731091611682),(1220,3416411),(1222,2730433400723600564246),(1227,10470228001),(1229,123159932805150),(1230,1053905541636317214),(1231,3948013107171844939802),(1236,1288047087694561297),(1238,517970588104065111),(1241,3481969),(1242,233653200879664),(1243,53332421574688),(1245,129208119345182),(1246,3383659),(1250,6494024117452704669832),(1258,136347294523422),(1260,14497276099),(1263,136351656902713),(1265,13208332681419566800943),(1269,123159932780577),(1277,70730241089731879131857010),(1278,9187464955233519591538),(1279,7416487435123968778406),(1280,1504246260704862239),(1281,12322888959833321889823),(1284,3449191),(1287,1585320401255899168),(1293,1711434386572664924),(1294,13872496542212252172313),(1295,8080637785666051260531),(1301,58830046847058),(1317,1288055334031802390),(1319,17044175241230),(1322,199018786078794),(1332,986406525491798130),(1337,202317388062767),(1339,193520556802080),(1345,53332488618016),(1347,129207783759947),(1354,3514711),(1356,517964540790104090),(1357,11143175551486863466534),(1370,1040432681274515591),(1372,129758144053347),(1375,7748434218219788238904),(1410,14497112150),(1412,202317119627312),(1413,3758489632),(1414,15033663521),(1420,127008761258150),(1423,1040450275608019079),(1425,6510313504),(1448,202315508850736),(1455,124807925784691),(1457,1630361895557619754),(1485,13208985775934041415710),(1488,164383699566626),(1489,63779392602162),(1490,3758481440),(1491,1058470171944501402),(1499,8486511180284925698087),(1501,517972787127312415),(1505,1771099121151472033814),(1512,616555801939071663091001532552),(1513,183624952004622),(1516,12987052816778924843040),(1517,85221816000646),(1520,126450682683407),(1521,126449676247070),(1532,127008760971335),(1534,1053962723422060682),(1536,93469629595694),(1539,224308023312483),(1542,1044962122311319761),(1550,123159933321309),(1552,15704367134),(1561,1657391190574424111),(1570,136355079987368),(1580,25840670990362),(1593,85222285762590),(1594,7181443120),(1604,968375087236792473),(1610,124806650757288),(1629,16710893598),(1630,1116976276444995614),(1637,968375087236792467),(1648,1121523313090437255),(1652,1008926170479853643),(1662,11437373169657520111647),(1667,123151745146895),(1672,128657893728352),(1677,126454038577185),(1680,118761685672083),(1685,1666398390298886194),(1690,100059182391311),(1697,1116992772810154000),(1698,7158165463545855164550),(1703,981863890114289680),(1705,584378731273543600310540959904),(1707,8043744286519219970071),(1708,1504242962169978911),(1716,15033630753),(1723,127004733890631),(1733,118211594076249),(1739,13208985775941825642526),(1743,202317320814639),(1751,136349643374625),(1753,1058470171877408940),(1754,1040455771018895529),(1758,1630361895557537869),(1772,1504258906900848654),(1773,166029410254886),(1792,1053965472737525802),(1799,202317388120111),(1800,136351656124446),(1804,9664077854),(1807,1540347076943732758),(1811,136349642858526),(1812,9150553435097082044446),(1814,47834259308566),(1820,6979977264),(1822,9150621011624904220705),(1825,43985163116575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575824 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x64c1f180a708e9 0x5e408384fd0972 0xbd401c840102fa 0x172436486dd152a) (w 0x14e405086d70e16 0x1daa01cc6810e4a 0xfa427e403d9102 0x1a6c01c40b18116)) (q (w 0x2a5431980a105ea 0xf201cc6c90dba 0xa441cc843901fe 0x1a0439280b10622) (w 0x58c01284350056 0x402e873d00d6 0x6e41cc401f803e 0x7c1894025836a))) (q (q (w 0x351200fc00f0c32 0x7a015c1ff1996 0xd5c45e403d818e 0x3746c588e88143) (w 0xac0b382e305a6 0x58c00081ff042e 0xb82015c01f0616 0x1340a681670252)) (q (w 0xac01c86f301e2 0x3c037803d0142 0x7c18582250286 0xf9a015c05d0002) (w 0x401583e11256 0x7c0b1805d0e7a 0x300201cc30f0057 0x1b2431981850106)))) (q (q (q (w 0x1be4ea80fa807b 0x13201ec1290079 0x50c01e843902a2 0xa44037801f0056) (w 0xf6000805d0072 0x31c0e1861f0325 0x1bc01e800905ea 0x23e439280390522)) (q (w 0x50c00786d70d02 0x41d6805d003e 0x59a000c0530056 0x14d4000800f817e) (w 0x10ac41b401f86ea 0x1842488d208057 0xba4321866308ae 0x2ff406280d7043e))) (q (q (w 0x1c2c30d801f01be 0xa4430b86d70d0e 0xdd41888163044a 0xd7c10e8252803f) (w 0x25cc275403980ee 0x183430b81e5048a 0x350a01ec5e700c2 0x12240c0866310be)) (q (w 0xb430b81870d0e 0xf6030803d01ae 0x35c03381090c85 0xe4030803d00da) (w 0x2fc05585cb17fa 0xddc15082a9048e 0x8941ba8163003e 0xc4c18882910002))))) (q (q (q (q (w 0x59c1328610803f 0xdd429a81630002 0x40ab800e8073 0xdd400f800f8a6a) (w 0x6a404e86f2807b 0x119c133867501ae 0x59c06a80dd08c2 0x8940a1800104ca)) (q (w 0xf41ba8535003e 0x184101895080a7 0x18cc36e803d00a6 0xdd400f81430d92) (w 0x3e1ba800e807b 0xba467e81d505a9 0x34c0848a4f0106 0x1b74343800f12a2))) (q (q (w 0xbd403686c90c2e 0x7c0a18001007a 0x3112007c3750a6a 0x2104534826d0412) (w 0x614041803a807b 0x1b24379863301e2 0x55c01e81668077 0xec06b403d8002)) (q (w 0x4b4136835f070e 0x1e9a01dc375044a 0x5fc06b861701f2 0x11942ad861b0922) (w 0x24ac06a80dd08c2 0xf401d81670482 0xdd400f82250286 0x186a01dc00f0002)))) (q (q (q (w 0x50c030815501ce 0x7c01d86c90c66 0x35c016861a807b 0x8940a1803b007a) (w 0x4aa016c375003e 0xee44a876d0b3e 0x1c8c33c82970591 0x1a6c2e48b630006)) (q (w 0x1494048808b0076 0x53412087f10032 0x18cc0048001044a 0x1a1c36486dd152a) (w 0x293c36b870b0c2e 0xdd418582f50212 0x1b411280d70286 0xb4026801f018e))) (q (q (w 0x137a001c375001e 0xe3a007c14d02a2 0x37423240198356 0x54408e402d81aa) (w 0x13401dc001029a 0x5441a7894e807b 0x7a029c143029a 0x277c00d403d807a)) (q (w 0x17409e813e80bb 0x160419e830f0c36 0x8742b1830703a6 0xbc01980270356) (w 0x4b40f78c01013e 0x7c0a1803d000e 0x4fa01ec0010006 0x8742b1830703a6)))))) (q (q (q (q (q (w 0xcc01381990356 0x4b4600809f005e 0x1340a6803b03de 0x400f803d0316) (w 0x36d424740038006 0x7e0b2823909ee 0xc00f80d10a69 0x159c31840278002)) (q (w 0xb8c49485e70ac6 0x2f6c16f80f50066 0x9d401280270506 0xdd40fd8153061e) (w 0xc00f81650a6a 0x31c210401f8002 0x158c1588581067a 0x107420f8047084a))) (q (q (w 0x85c209829b097a 0xa941d7830f02c6 0x40018165003e 0x59c14f83108007) (w 0xc29a824b0a8a 0x7e1ba806b0002 0x9660e8b230351 0x1ba40d487131611)) (q (w 0x255c44a402784ea 0x5cc0848e2d0802 0xd2437480d70e26 0xe403082750ace) (w 0x994147855f0aca 0x8940008007025a 0x7e00f83750a6a 0x994017c11300c1)))) (q (q (q (w 0x14d40aa815702ce 0x400f814306ea 0x157c2b380268073 0xdd429a812d051e) (w 0x9c0fb8024804f 0x14d412585450072 0x7c30c806b06ea 0x4da012c0030002)) (q (w 0x166c01f80e9087e 0x2c346b4892903ee 0x7c30c80250316 0x1ac29a824b0a8a) (w 0x7e001800106ea 0xccc3af40258626 0x38643e987db0fa2 0x55c0ac81c4804f))) (q (q (w 0x7c1c74039871e 0xe445fc88188077 0x6dc354871b0d4a 0x40a68151129e) (w 0xb4345403d8286 0x61404181fb16be 0x1b24379863301e2 0xbf46ab402d8286)) (q (w 0x1ae4379802d1312 0x307414e814302b6 0x2c8c011402d8c32 0xb40a18619183a) (w 0x9401c803b03ee 0x62011c01f0006 0x4b46008153013e 0x8c007807e8033))))) (q (q (q (q (w 0x4001801f0032 0x1b74029807e801f 0xbd4012800f0d92 0xc00f80190046) (w 0x6616b800f8002 0x353a00fc5cb0621 0x2a0c31981091352 0x9c70086c9021e)) (q (w 0x7c5fe40238bce 0x3fc1af80610046 0x151412580ad0032 0x1864112806b02c6) (w 0x400780a50006 0x6d44ff40198626 0x118403083610046 0xe5c0ab85fd0bf6))) (q (q (w 0x18640b380d501ba 0x2b41858225014a 0x3c00081a10006 0x8c0aa8112803f) (w 0x7c07f835f00c2 0x8940358545015a 0x3c05280030c32 0x7e00c81430002)) (q (w 0x29402683f10079 0x8e00780190002 0x802012c9b50c8d 0x1bd40308025019e) (w 0x4ec2f385670c06 0x300413a8033013e 0x8c003812d03de 0x186400c8143003e)))) (q (q (q (w 0x400780a50006 0x27c0558c008033 0x9040008007025a 0x186400c804d1252) (w 0x91a003c00f0006 0x6600780070392 0x7e150837f081d 0x241c4de8183064d)) (q (w 0xf6c2db871f0e26 0x2c7c03e83cb01e2 0x159c2bb8603068e 0xc1368411010e) (w 0x9a413a8005074e 0xb8c27540238002 0x10dc06b8617021e 0x9e03084211c02))) (q (q (w 0x8c30181ab04d5 0xc3c112802704da 0x169c150861902aa 0x50c1c98525039a) (w 0x29400c801f01ba 0x40018007076a 0x10640174023801e 0x7c002802302ba)) (q (w 0xed400c814301ba 0x160078003000e 0x1402686391ad1 0x186400382a10bc6) (w 0x82a002c003001e 0x101406885350862 0x2a417d8047015e 0x14000800302ca))))))) (q (q (q (q (q (q (w 0x235c00d86a8800f 0x18646b4400f8106 0xc04171814d001e 0x50c057815304ea) (w 0xbec023800700d2 0x140b280030152 0x10c424f400f8002 0x31cc15d86a90066)) (q (w 0x1a4007899711ae 0xc0417180070286 0x2bc0a982750106 0xc05482fb008e) (w 0x6000800502ca 0x242c5f040038172 0x1b4002c27d04be 0x436b800312b2))) (q (q (w 0x16c0c24007844a 0x26c406400f8a2e 0xa4418a401984fa 0x6445c82e90c86) (w 0x4c03682f50212 0x1c374872f0006 0x2e8454d40078002 0x1b5c4ac80048027)) (q (w 0x34d40064005808a 0x6e3f288390033 0x3840094005800a 0x7e0ef801384fa) (w 0x1f043ea87d90f8e 0x1b5c3468959000a 0x22d2002c5830dd2 0x11448540238606)))) (q (q (q (w 0x9f45d281b10046 0x1b5c4ac86e90e26 0xf3452a401b8036 0x77c4ce85e51b3e) (w 0x6c3ec87c70fb6 0x1ae437487070e26 0x1c00085eb000a 0x6e1128314800b)) (q (w 0x9e0008619176d 0xb346ed82910035 0xbd40848197004e 0x252436b895900da) (w 0x50200dc0010d02 0x160c00d87d90636 0x252436b895900da 0x23ea00dc0010d02))) (q (q (w 0xa4c04a82270c32 0x376c166826105ca 0x65c18b802719fa 0xbd4000810904fa) (w 0x2564374871300da 0x9e34089490dae 0x1f6c0ef8be30bc9 0x400d80270fb2)) (q (w 0x1c002806d05ea 0x18cc0e8800e800b 0x1e36b89590d92 0x1f9441c80190f8d) (w 0x1b5c4ac825e801f 0x6e62c87c68033 0x9e00087dd0009 0x1152016cc590001))))) (q (q (q (q (w 0x7c3ec402f816a 0x160c01387c10faa 0x1b5c4ac86e90d1a 0x3e000800f0002) (w 0x1aec4a1871300c5 0x29541e8880c803f 0x26740ef85e504fa 0x1c2c01387d90fb6)) (q (w 0x6c000800f0dae 0x3e00080050286 0x441c87e50019 0xe8411f85988037) (w 0x413e8078804f 0x89455c85be8067 0x183c00c82610582 0xc7c13e8ba50b3a))) (q (q (w 0x1a0439286170c6a 0x152400080330f82 0x404d8039801e 0x18641688d068077) (w 0x1f042a485eb04fa 0x1ba411987130002 0xe401d800f0002 0x1524610831e8073)) (q (w 0xe43e08001001e 0xfd43d3400f8066 0x2f4c53b838b099a 0x6a01cc6eb0d7a) (w 0x3c3e380011a6a 0x15cc3ce8bd8801f 0x245470783ed0606 0x1b244a1827d1b3e)))) (q (q (q (w 0x1ba438986170d2e 0x3c4353401b8b3e 0xf944a586751c86 0x185c177894a8077) (w 0x401ec27d0136 0xd6a029c00f008f 0x17ac044405b8362 0xf9401087c10a92)) (q (w 0x8613e85490fa6 0x2ad41bd83850d51 0x2e943cf82e31c4e 0x3c02980210c32) (w 0x194c08540218002 0x17606181470a16 0x1c4c13e831706b5 0x185c31a81b10dd2))) (q (q (w 0xdcc3ce40638002 0x19d471c8a830ada 0x1f643ea87c107ca 0x4031827d0042) (w 0x119c1a08d5280cf 0x23940d183db0b3a 0x275471389171866 0x1c4c39786190fbe)) (q (w 0x1f4c3748ba50f3e 0x18c3ec827d00ce 0x8600080210a66 0x18d4389820d00b5) (w 0x430b86e903b2 0x2e94389830280b7 0x1f042f580638dd2 0x14c13e80210fb6)))))) (q (q (q (q (q (w 0x187a033c5490002 0x286c3e1862d00a2 0x2ad4354837f0522 0xb8c71382f106f6) (w 0x1a045d287410e4a 0x1f0403387df0dd2 0x9f401087db0faa 0x1460008053001e)) (q (w 0x413e8c751975 0xf3c08a825c80cf 0x2e6c32589170f9e 0x282403387df1c4e) (w 0x149c30b8681174a 0x1f6c13e80510fb2 0x3c000802100a6 0x1b244a1830c801f))) (q (q (w 0x14ec29e8e0e8043 0x14e1ef825a80a3 0x185c343840d05e9 0x1b243198a4b0286) (w 0x1b417a81090002 0x62034c00f00cf 0x12ca022c155008a 0x96c4b286570762)) (q (w 0x9f4022406b86a6 0x1160cb8b0d1a0e 0xd041ed809b07a9 0x62c228846700df) (w 0xfd41c5834307f2 0x1b2454a86bb09c2 0xa8c18a407785ea 0x10cc29a85930846)))) (q (q (q (w 0xd241ed85231222 0x240c58d5907aa 0x1aec03b817d0716 0xd0c27083f50d92) (w 0x3c0638045009a 0x2a2022c00100d2 0x75430d80778602 0x35a4683827d04c2)) (q (w 0x1e60cb86170c6a 0x400780690c32 0xa44112830e80ff 0x175c13e83690032) (w 0x63c17a8daf0f1e 0x14941488d2a810f 0x253c08884ed05c2 0x98411281d50626))) (q (q (w 0x18d444c827d0032 0x22634087250c2e 0x1ac23a842f0965 0xdb4716836b06a6) (w 0x100436486dd0d76 0xd2c17c865680d7 0x12e41df847509aa 0x1acc0358179020e)) (q (w 0x21c04484010d36 0x2a5435d86330a92 0x18d40d886c90dba 0x1a0439285390c2e) (w 0x1fc026800905ea 0x1a4000804500f2 0x116000809b001e 0x26c0d6838b067d))))) (q (q (q (q (w 0x240218b0d02aa 0x10cc037407985ea 0xcfc0ed84230716 0x1aec02681550686) (w 0x240c580790d92 0x40228069001e 0x1dc11e813e80df 0xbdc07884670602)) (q (w 0x27ac0538665135a 0x2a540c580431ad2 0x1a0439285390d92 0x30ca03cc00905ea) (w 0x21f444c8a03150e 0x14cc17a80091126 0x4e40bc819280ff 0x21e17a86c9152a))) (q (q (w 0x5e408384750971 0x21c053806b0312 0x1fc200869b0d66 0x1aec319809b0c32) (w 0x1c4c36486dd152a 0x1c9429c8a090dd2 0x6c403c80090d02 0x1bc17a86170c6a)) (q (w 0x40078069008a 0x1a611a8314808b 0xd140f983670c51 0x3252035c1550182) (w 0x2f412b828b043a 0x1a4102860680df 0xab41a487010ac6 0xe2c1db8bd1118a)))) (q (q (q (w 0x1ac3548a1f007e 0x62c2f582cb0106 0x1f0400782f50012 0x55400080450faa) (w 0x384411540698ace 0x168401380690fbe 0x1c4c3568a730b3a 0x1f6c35d89430c6a)) (q (w 0x1b2430b86e91c72 0x24a43e982f518ea 0x9f40078d69161a 0x5aa013c001008a) (w 0x113c1e983670526 0xd241b085bd0b86 0x49c0f485630a4a 0x1b2454a86bb0802))) (q (q (w 0x38a034c6810e4a 0x8bc05e88fd00ea 0x240c5800100de 0x5244cd8a9880d7) (w 0x303429285c30526 0x1f4420087c10012 0xbd43408725008a 0x1240354075801e)) (q (w 0x1a40e481c7060a 0x24a43ea87c10012 0x20c3e88d69161a 0xb2c049809900ea) (w 0x1b2435d86170c6a 0x9f417a8e390ace 0x403683e5004e 0x126022800f0fa6)))))))) (q (q (q (q (q (q (q (w 0x1bc24d80370261 0x2dc140828b00fa 0x1d4024803f017a 0x35a458689290316) (w 0x264049808300da 0x1aec30b86350596 0x9c71c85670d92 0x9f43e983e5001e)) (q (w 0x195a01bc001008a 0x176408183ff03e6 0x73c0c4846f0a22 0x1cbc01b87df1c22) (w 0x100436486e90d76 0x2403680270fa2 0x1f543e0800f05ea 0x1143e983e50002))) (q (q (w 0xca43e187da804f 0x2c343e98ce107d6 0x186c000827d1ad2 0x1f4c1f2800f004e) (w 0xce40914027808a 0x240a181550fa2 0x10ec189403785ea 0xdec0ea85e50fb6)) (q (w 0x1143ec830100ee 0x2f8c01b8e3d000a 0x2c343e982f507ca 0x4022800f1ad2) (w 0x9e30c8005804e 0x1f7c3be8e271439 0x173c3ca8b50806f 0x114201fc6510c9e)))) (q (q (q (w 0xff42fa8ba30586 0x193433b803f08d6 0x1ba438986c9152a 0xfa418e878c807f) (w 0x48401f819f011a 0x1f7c0c489d5006e 0x1428487d5004e 0x18d436486bb04fa)) (q (w 0x1ba439787130c2e 0x3c17a8001008a 0x275401f819e804f 0x15a40c4812104fe) (w 0x1f5430c87df00b2 0x413e80050a12 0x9c3ec800f05ea 0xd440174005808a))) (q (q (w 0x9e13e8018801f 0x14bc03284290235 0x26c2e3403783c2 0x104a022c27d007f) (w 0x26c00281850286 0x3f402240498002 0x26cc184875280cb 0x246c32381af044a)) (q (w 0x1404d818d1786 0x194000827d0a92 0xdc07e89bb0002 0x1a62f58d69000a) (w 0x1a44ef8d6900c9 0x1401b89bb0002 0x26ec4a5800080cb 0x184c2c84069800a))))) (q (q (q (q (w 0x55427081950ef6 0x14bc0c5804d0332 0x194034800502d2 0xde002803701fa) (w 0x35a4032cba50001 0x1df417387c680d3 0xce6b480690066 0x40228459043d)) (q (w 0x77c13b40458066 0x1f043ea87c70fb2 0xdc0008005008a 0x11430c89de808b) (w 0xd4414640458066 0x18644ef8daf1a36 0x2417a806d01fa 0x401b8033008a))) (q (q (w 0x14bc1dd843c806f 0x8941d64045800a 0x1ae171843c80d3 0xdc0028d6900ca) (w 0x19430c8e2680df 0x1d601b806f008e 0x894000809b004d 0x164013c005075a)) (q (w 0x1d417a86191a36 0xde01b804500de 0x410f84591295 0x14ac6de40458066) (w 0xf6402cc6ef04b6 0xe443848921028e 0x33f43c781dd07f6 0x1a1c38380c90166)))) (q (q (q (w 0x293c32186bb152a 0x1b2430b86b90b0a 0x1a0c0c787930f32 0x3f430c809b13be) (w 0xbd4026806d0332 0xdc00280450012 0x192022c0330002 0x1963e3877d05ce)) (q (w 0xa4454a8e1f157d 0x36bc65e86550d92 0x2417a80fd0c32 0x1df43e382e700ca) (w 0xce0028033008a 0x1df43e9867d0041 0x18cc02487c10faa 0x35a401980010d92))) (q (q (w 0x18647148ba48043 0xa940008009008e 0x1160108033000a 0x1e3a023c0050825) (w 0x63c0638799133e 0x50c000802d05ea 0xb601b8033008e 0x1e7a010c6190041)) (q (w 0x3c41c081fd07e2 0xe8c1fc873d08a2 0x1b242ea8a950ba2 0x1f7c7138cbd0cce) (w 0x11c01687cf0042 0xdc01982a5008a 0x43c41b4021800a 0xd1c0fa8544805b)))))) (q (q (q (q (q (w 0x1dec1cd823502e2 0x2e9c18983930792 0xce002852f00e2 0x151419d85790dc9) (w 0x14bc1c982351b66 0xde29780710d26 0x72022c0550c2d 0x1ba430b871300a2)) (q (w 0x3e0078000803b 0x11600280450001 0x2edc683827d0a39 0xf9401240478fa6) (w 0x233c00f40258052 0x13940ca401f8df6 0x34d412780388053 0xe63f28839106e))) (q (q (w 0x1064027839d0555 0x126002802113fa 0x4e4ac868d0025 0x261a02ac0c70065) (w 0x25bc0128683103a 0x9f4084809b07ca 0x424023827d007e 0x9603085eb0002)) (q (w 0x15402480010072 0x14b42b686c08073 0x1f6400f89e30aa6 0x1f043ea87c70fa6) (w 0x12403080550072 0x42538583000a 0xe841fb401f8c36 0x19ec08884de8073)))) (q (q (q (w 0x186c00282a50042 0x1400f83c3085a 0xee01d8000803f 0xfe0ad800103b2) (w 0x4a012c0250059 0x1f6437486d703be 0x78421484de8027 0x1c401b80050a5e)) (q (w 0xfa016c01f000a 0x7c012403f803e 0x1f1a00fc03f005a 0x7c3e087d50026) (w 0x4e2c18001005a 0x7e1a4838b1319 0x106a009c0130005 0xa94010867b0222))) (q (q (w 0x4c30d8025800a 0xb613c80608027 0x4e00186190025 0xfe6cb827d00f5) (w 0x4c13e806b1615 0xca009c0050002 0xd4138403382aa 0xd1c0b08b190096)) (q (w 0xa401c877b010a 0x1340c5802102aa 0x24040852f1252 0xba014c0050026) (w 0xda017c9611412 0x1340048033000a 0x39406c40338026 0x1d6415384d10fe2))))) (q (q (q (q (w 0xc8c002852f0042 0xcc04089730052 0x24a400280090316 0x65c03682f50212) (w 0x252401740298026 0x341c1a882610cde 0x42413e800105ea 0x65c5db806d05ea)) (q (w 0x400980290086 0x26408180ba8053 0x14000800f13c6 0x9f46ed880d00ae) (w 0x256400081df05ea 0x1b5c4a489611412 0x4c03685830d02 0x1401489bb0fb2))) (q (q (w 0x434088850c8053 0x84a017c021000a 0xbc1c082db03ce 0xa941d6823f046a) (w 0xa2019c021000a 0x1032014c0330c32 0xd64a48a4f0286 0xde009803300cd)) (q (w 0x38443ef81df007d 0xa401b89bb0fb2 0x4c004803300da 0x2004c0050002) (w 0xb400284190ce2 0x344418f40138002 0x400980298ff2 0xee427940138a92)))) (q (q (q (w 0x101c1bb81bb071a 0x844fe8419009e 0x1ee2019c00501ee 0xcc0308109008a) (w 0x1d72019c0130e7a 0x8424b87a1003e 0x22d200fc0050002 0x229c401889f0036)) (q (w 0x57c00f8061008a 0x14000803302aa 0x18a009c0090026 0x20fc3f285eb04fa) (w 0x316200dc5490002 0x18400d883d0202 0x400987e5041e 0xb2009c009000a))) (q (q (w 0x401480010076 0x11200dc5490012 0x6c401181df0382 0x1c4c4ac809500a2) (w 0x1ba436b801d05ca 0x17ac000827d174a 0x20d200dc0090036 0x4004883f029e)) (q (w 0x4e009801b106e 0x43ea87c10641 0x1f6c3e987c7000a 0x4e00180090026) (w 0x8408a89fb0701 0x25ea00dc005054a 0x7f41f880db0336 0x104c24587550e7a))))))) (q (q (q (q (q (q (w 0x454644882b0702 0x14152802111de 0x1f3c0348104803b 0x1f5400284a70036) (w 0x1f3a00dc7df0fb6 0x1f7c4db846f003a 0x1f4c012801b0fa2 0x4e004801300b6)) (q (w 0x143a007c00f0085 0x1fe4683826103ae 0xdc436b8959032e 0x152449d827d1b3e) (w 0x65c37487130bd6 0x4c036800911f6 0x2524084800f0002 0x1b43408a0912c2))) (q (q (w 0x367a007c01305ea 0x1ba438987d307ca 0x4c00488fb001e 0x301c6de400f8002) (w 0x356200dc57f0c5a 0x52c1ca80311aee 0x1b5c4a38a4b0192 0x33f40ea81dd176e)) (q (w 0x65c17487f90056 0x3c17b88fb094e 0x18cc34089490212 0x1b400480010d92) (w 0x16200ec01305ea 0x24846ac81470e12 0x33a44cf83fb0d36 0x23ec17a80051a0e)))) (q (q (q (w 0x258435c87071312 0x18cc36b89470d02 0x27ac00480010d92 0x77c3fc889b0026) (w 0x65c1748cfd03ba 0x43408949003a 0x3c17b82f500da 0x15cc079401d8026)) (q (w 0x1f04610827d1b3e 0x1f4c23786990faa 0x23ec374871305ea 0x3c17b801d1c22) (w 0x3e00980090002 0xebc09789c5005d 0x640ea82750702 0x84002800104c6))) (q (q (w 0x6636b8959044a 0x90c1f982490199 0xeb40108001078e 0xeb400c8083000a) (w 0x62c0268929001e 0x3e00480050026 0x1a02001c0030c32 0x1b417a8109006a)) (q (w 0xe000809b0006 0x38442b489350035 0x1c4c23886190fbe 0x1ae437487c30e0e) (w 0x1f543ed8c2104fa 0x1400080030f82 0x104a000c00f0012 0x9c000400382aa))))) (q (q (q (q (w 0x89400180d6801f 0x4002804d075a 0xcc4000c00f0012 0x1600580008007) (w 0x2004c32f0001 0x44000400b8656 0x4600a8000801f 0x2009c32d0001)) (q (w 0x21a400040158fda 0x132c0aa86ec8033 0x3c00880050012 0x45c000400f8026) (w 0x17c039808e8027 0x6e00580030002 0xbd442e823b13b1 0x41f287cd0146))) (q (q (w 0xf200ec019002a 0x219400e883102ee 0x1d5c00788610f9a 0x119200ec0110002) (w 0x400280110b76 0x356200fc00b0012 0xe4449083fb00a6 0x5140a3801310e6)) (q (w 0x4243648a4f0d76 0x1f3415f801f10ba 0x400c801510c2 0x6417a800c8027) (w 0x2eec439400d802a 0x3436b89b3002e 0x74009883106fa 0x3c43087cd0eae)))) (q (q (q (w 0x4e00480030002 0xa24515842f0395 0xf8c1ef835304b6 0x293c49083d9028e) (w 0x1a6c35d81090722 0x1b2436e8a950c66 0x14aa00bc019002a 0x1f5c28586f11776)) (q (w 0x1a6c00b8091012e 0x18cc54a86dd0e0e 0x20c442e86c90d72 0xaf402f801b10e6) (w 0x1f3400788610026 0x2c00a80010a92 0x17462c400b8006 0xbd41aa8007031a))) (q (q (w 0x1aec6ec8a011242 0x641f286c90c66 0x21940078861002a 0x1e000800b10de) (w 0x2182009c27d1019 0x1eb41ed834302ea 0x341ad83510e8a 0x1aec009883106fa)) (q (w 0x21bc3ab80070d92 0x2400087cd0016 0x1e00180150032 0xf94007892110c1) (w 0x32a006c00110ca 0x60c34a82370ede 0x19d45418a0f03f2 0x21841c886f705ea)))))) (q (q (q (w 0x340488097001e 0x1b2431986bb1286 0x2c437886507ca 0x1c15e88730f9a) (w 0x360008019002a 0x2400083430f59 0x3c40208458801f 0x5c17a885d0a2e)) (q (w 0x2c12009c001057e 0x4442e897d066e 0x38b2002c001000a 0x4241a886f7045a) (w 0x4c0488097000a 0x218415e8873057e 0x5400c87cd001e 0xd741be40058002))) (w 0x3c43080051062 0x21cc00686b90e0e 0x2c4378007057a 0x480030002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h39 h55 h56 h59 h61 h62 h79 h95 h96 h126 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575824 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4004,(R u1 Z9 1),(R u1 Z9 1)⟩,Z966,Z2076,Z3112⟩,⟨⟨(R Z298 u66 66),Z4116,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u56 (R u32 Z1200 32) 56),Z2242,Z3575⟩,⟨Z525,Z1430,(R u63 Z2398 63),Z3799⟩,⟨Z735,(R u98 Z1837 98),(R Z2699 u120 120),Z3921⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4026,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),Z2112,Z3319⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4136,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1268,Z2269,Z3637⟩,⟨Z565,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u128 Z2480 128),Z3833⟩,⟨Z814,Z1898,(R u62 (R u56 Z2767 56) 62),(R Z3941 u14 14)⟩⟩,⟨⟨⟨Z173,Z4047,Z173,Z173⟩,Z1070,(R u98 Z2161 98),Z3460⟩,⟨Z406,Z1343,Z2320,Z3703⟩,⟨Z617,(R u98 Z1739 98),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨(R u82 Z901 82),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4084,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨Z455,(R (R Z1393 u95 95) u123 123),Z2359,Z3756⟩,⟨(R Z668 u79 79),(R Z1794 u103 103),(R Z2644 u123 123),Z3899⟩,⟨Z936,(R u39 Z2016 39),Z2994,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),Z2086,Z3117⟩,⟨⟨Z308,Z4121,Z308,Z308⟩,(R (R Z1230 u96 96) u120 120),Z2252,Z3582⟩,⟨Z531,(R Z1446 u96 96),Z2435,Z3805⟩,⟨(R Z750 u31 31),Z1850,(R (R Z2722 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1044 u22 22) u29 29),Z2117,Z3325⟩,⟨⟨Z377,Z4142,Z377,Z377⟩,Z1280,Z2281,Z3649⟩,⟨Z593,(R u34 (R u1 Z1669 1) 34),Z2511,Z3848⟩,⟨(R (R Z826 u79 79) u96 96),Z1905,(R (R Z2805 u120 120) u126 126),(R (R Z3945 u14 14) u29 29)⟩⟩,⟨⟨⟨Z184,(R Z4054 u29 29),Z184,Z184⟩,(R u82 Z1103 82),Z2174,Z3465⟩,⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),(R Z2327 u125 125),Z3719⟩,⟨(R (R Z639 u14 14) u29 29),Z1746,Z2594,Z3877⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),Z2948,(R (R Z3965 u29 29) u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4089,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1167,Z2224,Z3524⟩,⟨Z497,(R u32 Z1401 32),Z2370,Z3763⟩,⟨Z706,(R u34 Z1800 34),(R u56 Z2652 56),Z3905⟩,⟨Z941,(R u56 (R u39 Z2021 39) 56),(R Z3017 u126 126),(R Z3985 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4014,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z997 82),Z2093,(R u62 (R u30 Z3196 30) 62)⟩,⟨⟨(R u39 Z315 39),Z4126,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1235,Z2256,Z3616⟩,⟨Z546,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2456 u64 64),Z3823⟩,⟨Z784,(R u39 Z1866 39),Z2736,Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4037,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1053,(R u34 Z2131 34),Z3335⟩,⟨⟨Z392,Z4148,Z392,Z392⟩,(R u82 Z1316 82),Z2294,Z3665⟩,⟨Z606,(R u98 (R u65 Z1695 65) 98),Z2537,Z3859⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3951 u14 14)⟩⟩,⟨⟨⟨Z194,(R Z4058 u29 29),Z194,Z194⟩,(R u82 Z1115 82),(R Z2193 u59 59),Z3475⟩,⟨(R u65 Z440 65),Z1370,Z2331,Z3725⟩,⟨Z652,(R u39 Z1763 39),(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨(R u82 Z914 82),(R u39 Z1971 39),(R (R Z2961 u123 123) u125 125),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4093,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),Z2230,Z3540⟩,⟨Z512,(R u32 Z1412 32),(R Z2380 u126 126),Z3774⟩,⟨(R Z720 u94 94),(R u34 Z1811 34),(R u56 Z2664 56),Z3911⟩,⟨Z951,Z2052,(R (R Z3092 u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨Z88,Z4021,Z88,Z88⟩,(R u82 Z1007 82),Z2102,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u39 Z319 39),Z4131,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1262,Z2262,Z3620⟩,⟨Z558,(R u32 (R u30 Z1617 30) 32),(R u128 Z2473 128),Z3829⟩,⟨(R u32 Z794 32),Z1877,(R (R Z2750 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,(R u98 Z2152 98),Z3395⟩,⟨⟨Z402,Z4156,Z402,Z402⟩,(R u82 Z1329 82),(R Z2302 u61 61),Z3684⟩,⟨Z613,(R u98 Z1732 98),(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),Z2912,(R Z3955 u14 14)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4063 u29 29),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1130,Z2200,Z3493⟩,⟨(R u65 Z447 65),(R (R Z1389 u95 95) u123 123),(R u62 Z2341 62),Z3735⟩,⟨Z664,Z1780,Z2630,Z3886⟩,⟨Z924,(R (R u39 Z1984 39) u55 55),Z2968,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z277,Z4099,Z277,Z277⟩,(R u56 Z1189 56),Z2236,Z3559⟩,⟨Z518,Z1423,(R u63 (R u39 Z2390 39) 63),Z3789⟩,⟨Z725,(R u98 Z1827 98),Z2682,Z3916⟩,⟨Z961,Z2064,(R u128 Z3108 128),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4005,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,Z2077,(R u128 Z3114 128)⟩,⟨⟨Z300,Z4117,Z300,Z300⟩,(R u56 (R u32 Z1202 32) 56),Z2245,Z3577⟩,⟨Z528,Z1436,(R u63 (R u39 Z2399 39) 63),Z3800⟩,⟨(R Z747 u31 31),(R u98 Z1838 98),Z2700,Z3922⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4027,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,Z2114,Z3321⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4138,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1273,Z2270,Z3639⟩,⟨Z571,(R u34 (R u1 Z1663 1) 34),(R Z2483 u111 111),Z3835⟩,⟨Z816,(R Z1900 u103 103),Z2789,(R Z3942 u14 14)⟩⟩,⟨⟨⟨Z174,Z4048,Z174,Z174⟩,Z1072,(R u98 Z2163 98),Z3462⟩,⟨(R u1 Z417 1),Z1344,(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨Z618,(R u98 Z1740 98),(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨(R u82 Z902 82),(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4085,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3506⟩,⟨Z486,Z1394,Z2362,Z3758⟩,⟨(R Z670 u79 79),(R Z1795 u103 103),(R (R Z2645 u119 119) u123 123),Z3900⟩,⟨Z937,(R u56 (R u39 Z2017 39) 56),Z2995,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z981 18),Z2088,(R Z3121 u123 123)⟩,⟨⟨(R u39 Z309 39),Z4122,(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1232 u96 96) u120 120),Z2253,Z3613⟩,⟨Z536,Z1490,Z2446,Z3806⟩,⟨Z777,Z1852,(R (R Z2724 u55 55) u61 61),Z3927⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1048 u22 22) u29 29),(R u34 Z2119 34),Z3327⟩,⟨⟨Z378,Z4143,Z378,Z378⟩,Z1282,Z2283,Z3651⟩,⟨Z594,(R u98 (R u65 Z1689 65) 98),Z2512,Z3849⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1906 34),(R u56 Z2871 56),(R Z3947 u14 14)⟩⟩,⟨⟨⟨Z185,(R Z4055 u29 29),Z185,Z185⟩,(R u82 Z1108 82),Z2179,Z3467⟩,⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3721⟩,⟨(R (R Z643 u14 14) u29 29),(R u39 Z1751 39),Z2597,Z3879⟩,⟨(R u82 Z909 82),Z1955,Z2958,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4090,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1177 u95 95) u119 119),Z2226,Z3525⟩,⟨Z498,Z1403,(R Z2376 u126 126),Z3764⟩,⟨Z715,(R u34 Z1801 34),(R u56 Z2653 56),Z3907⟩,⟨Z948,(R u56 Z2025 56),Z3071,(R Z3986 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),Z2094,(R u62 (R u30 Z3197 30) 62)⟩,⟨⟨(R u39 Z316 39),Z4127,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1251,Z2257,Z3617⟩,⟨Z547,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2458 u64 64),Z3826⟩,⟨(R u32 Z785 32),(R u39 Z1867 39),Z2745,Z3932⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,(R u98 Z2145 98),Z3337⟩,⟨⟨Z395,Z4150,Z395,Z395⟩,(R u82 Z1322 82),(R Z2297 u61 61),Z3670⟩,⟨Z607,(R u34 (R Z1729 u2 2) 34),Z2538,Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3952 u14 14)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4059 u29 29),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1121 82),(R Z2195 u59 59),Z3488⟩,⟨(R u65 Z441 65),Z1375,(R u62 Z2332 62),Z3726⟩,⟨Z653,(R u39 Z1764 39),(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R u39 Z1979 39) u55 55),(R (R Z2964 u123 123) u125 125),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4094,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),Z2231,Z3542⟩,⟨Z513,(R u32 Z1413 32),(R Z2381 u126 126),Z3784⟩,⟨(R Z721 u94 94),(R u34 Z1813 34),(R u56 Z2665 56),Z3912⟩,⟨Z952,Z2055,(R (R Z3093 u59 59) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),Z2103,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128)⟩,⟨⟨(R u39 Z320 39),Z4133,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1264,Z2265,Z3632⟩,⟨(R Z559 u79 79),(R u32 (R u30 Z1618 30) 32),(R u128 Z2475 128),Z3830⟩,⟨(R u32 Z796 32),Z1886,(R (R Z2752 u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,Z1064,(R u98 Z2154 98),Z3397⟩,⟨⟨Z403,Z4159,Z403,Z403⟩,(R u82 Z1334 82),Z2307,Z3686⟩,⟨Z614,(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),Z2932,(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4081,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1135,Z2211,Z3495⟩,⟨(R u65 Z449 65),(R (R Z1390 u95 95) u123 123),(R u62 Z2343 62),Z3738⟩,⟨(R Z665 u79 79),Z1781,Z2636,Z3895⟩,⟨Z926,Z2011,(R u62 Z2971 62),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z287,Z4100,Z287,Z287⟩,(R u32 Z1190 32),Z2239,Z3560⟩,⟨Z519,Z1424,(R u63 Z2392 63),Z3791⟩,⟨Z726,(R u98 Z1828 98),Z2693,(R Z3918 u14 14)⟩,⟨Z962,Z2065,(R u128 Z3109 128),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,Z2080,(R u128 Z3115 128)⟩,⟨⟨Z305,Z4118,Z305,Z305⟩,Z1211,Z2247,Z3578⟩,⟨Z529,Z1440,(R u63 Z2401 63),Z3801⟩,⟨(R Z748 u31 31),(R u98 Z1839 98),Z2719,Z3923⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,Z2115,Z3323⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,Z1274,Z2275,Z3641⟩,⟨Z572,(R u34 (R u1 Z1666 1) 34),Z2488,Z3837⟩,⟨Z818,(R Z1901 u103 103),(R (R Z2800 u120 120) u126 126),(R Z3943 u14 14)⟩⟩,⟨⟨⟨Z175,(R Z4051 u29 29),Z175,Z175⟩,Z1074,Z2170,Z3463⟩,⟨(R u1 Z420 1),Z1349,(R (R Z2325 u111 111) u125 125),Z3716⟩,⟨Z631,(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),Z2946,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4086,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1156,(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨Z488,(R u32 Z1399 32),Z2364,Z3759⟩,⟨Z701,(R Z1798 u103 103),(R (R Z2646 u119 119) u123 123),Z3901⟩,⟨Z938,(R u56 (R u39 Z2019 39) 56),Z3001,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),Z2089,(R u62 Z3194 62)⟩,⟨⟨(R u39 Z310 39),Z4124,(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1233 u96 96) u120 120),Z2254,Z3614⟩,⟨Z541,(R (R Z1494 u94 94) u95 95),Z2448,Z3808⟩,⟨Z782,(R u39 Z1854 39),(R (R Z2726 u55 55) u61 61),Z3929⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4034 u29 29),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u34 Z2122 34),Z3328⟩,⟨⟨Z382,Z4144,Z382,Z382⟩,Z1285,Z2285,Z3661⟩,⟨Z595,(R u98 (R u65 Z1692 65) 98),Z2513,Z3854⟩,⟨Z830,(R u34 Z1910 34),(R u56 Z2872 56),(R Z3948 u14 14)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4056 u29 29),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1109 82),Z2185,Z3469⟩,⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),Z2329,Z3722⟩,⟨Z650,(R u39 Z1752 39),Z2598,Z3880⟩,⟨(R u82 Z910 82),(R u39 Z1959 39),(R (R Z2959 u123 123) u125 125),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4091,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1178 u119 119),Z2228,Z3536⟩,⟨(R Z509 u66 66),Z1404,(R Z2378 u126 126),Z3765⟩,⟨(R Z718 u94 94),(R u34 Z1802 34),(R u56 Z2654 56),Z3908⟩,⟨Z949,(R u56 Z2028 56),Z3085,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4018 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z999 82),Z2096,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z317,Z4128,Z317,Z317⟩,(R (R Z1256 u26 26) u29 29),Z2258,Z3618⟩,⟨Z548,(R (R Z1498 u94 94) u125 125),(R Z2459 u64 64),Z3827⟩,⟨Z786,(R u39 Z1868 39),(R (R Z2747 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,(R u98 Z2148 98),Z3339⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,(R u82 Z1323 82),(R Z2299 u61 61),Z3680⟩,⟨Z611,(R u98 Z1730 98),Z2539,Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4060 u29 29),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1126 u94 94),(R Z2196 u59 59),Z3489⟩,⟨(R u65 Z443 65),Z1381,(R u62 Z2335 62),Z3732⟩,⟨Z654,(R u39 Z1765 39),(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨Z917,(R (R u39 Z1982 39) u55 55),Z2965,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z275,Z4097,Z275,Z275⟩,Z1182,Z2233,Z3543⟩,⟨Z515,Z1414,(R u63 Z2385 63),Z3786⟩,⟨(R Z722 u94 94),(R u34 Z1814 34),Z2671,Z3913⟩,⟨Z953,(R (R Z2058 u103 103) u120 120),(R (R Z3094 u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4024,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1009 82),Z2106,Z3317⟩,⟨⟨Z329,Z4134,Z329,Z329⟩,Z1265,Z2267,Z3633⟩,⟨(R Z560 u79 79),(R u32 (R u30 Z1620 30) 32),(R u128 Z2477 128),Z3831⟩,⟨(R u32 Z797 32),Z1887,Z2753,Z3938⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z1065,(R u98 Z2157 98),Z3424⟩,⟨⟨Z404,Z4160,Z404,Z404⟩,(R Z1337 u94 94),Z2309,Z3688⟩,⟨Z615,(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),(R Z3958 u14 14)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4082,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨(R u65 Z450 65),(R Z1391 u123 123),Z2356,Z3739⟩,⟨(R Z666 u79 79),Z1782,(R (R Z2641 u119 119) u123 123),(R Z3896 u14 14)⟩,⟨Z934,(R u39 Z2013 39),(R u62 Z2977 62),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,(R u56 (R u32 Z1191 32) 56),Z2240,Z3572⟩,⟨Z522,Z1428,(R u63 Z2394 63),Z3792⟩,⟨Z729,(R u98 Z1829 98),(R Z2695 u120 120),(R Z3919 u79 79)⟩,⟨Z963,Z2067,(R u128 Z3110 128),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),Z2083,(R u128 Z3116 128)⟩,⟨⟨(R u39 Z307 39),Z4119,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1214,Z2250,Z3579⟩,⟨Z530,(R Z1442 u96 96),(R u63 (R u39 Z2402 39) 63),Z3803⟩,⟨(R Z749 u31 31),(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),(R Z3924 u29 29)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4029,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,Z2116,Z3324⟩,⟨⟨Z361,Z4141,Z361,Z361⟩,Z1277,Z2276,Z3644⟩,⟨Z584,(R u34 (R u1 Z1668 1) 34),Z2499,Z3841⟩,⟨Z821,(R Z1904 u103 103),(R (R Z2801 u120 120) u126 126),(R Z3944 u14 14)⟩⟩,⟨⟨⟨Z176,(R Z4052 u29 29),Z176,Z176⟩,Z1075,Z2172,Z3464⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3718⟩,⟨Z633,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),Z2947,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4088,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1161,Z2223,Z3521⟩,⟨Z489,(R u32 Z1400 32),Z2368,Z3762⟩,⟨Z704,Z1799,Z2647,(R Z3902 u29 29)⟩,⟨Z940,(R u39 Z2020 39),(R Z3016 u126 126),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4013,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),Z2091,(R u62 (R u30 Z3195 30) 62)⟩,⟨⟨Z314,Z4125,Z314,Z314⟩,(R (R Z1234 u96 96) u120 120),Z2255,Z3615⟩,⟨Z542,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2450,Z3809⟩,⟨(R u32 Z783 32),(R u39 Z1855 39),Z2732,Z3930⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,(R u34 Z2128 34),Z3333⟩,⟨⟨Z383,Z4147,Z383,Z383⟩,Z1286,Z2287,Z3663⟩,⟨Z599,(R u98 (R u65 Z1694 65) 98),Z2525,Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),(R u56 Z2878 56),(R Z3950 u14 14)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4057 u29 29),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),(R Z2191 u59 59),Z3471⟩,⟨(R u65 Z437 65),Z1369,Z2330,Z3724⟩,⟨Z651,Z1754,(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨(R u82 Z912 82),(R u39 Z1965 39),(R (R Z2960 u123 123) u125 125),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4092,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),Z2229,Z3539⟩,⟨(R Z510 u66 66),(R u32 Z1411 32),(R Z2379 u126 126),Z3773⟩,⟨Z719,(R u34 Z1810 34),Z2655,Z3909⟩,⟨Z950,(R u56 Z2031 56),Z3091,Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4020,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1000 82),Z2097,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u39 Z318 39),Z4130,(R u39 Z318 39),(R u39 Z318 39)⟩,(R (R Z1260 u26 26) u29 29),Z2259,Z3619⟩,⟨Z554,(R (R Z1499 u95 95) u125 125),(R Z2460 u64 64),Z3828⟩,⟨(R u32 Z787 32),Z1872,(R (R Z2748 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1059,(R u98 Z2151 98),Z3341⟩,⟨⟨Z401,Z4155,Z401,Z401⟩,(R u82 Z1328 82),(R Z2300 u61 61),Z3683⟩,⟨Z612,(R u98 Z1731 98),Z2541,Z3862⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4062 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1129,Z2198,Z3491⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),(R u62 Z2337 62),Z3733⟩,⟨Z663,Z1770,Z2623,Z3885⟩,⟨Z922,(R (R u39 Z1983 39) u55 55),(R u62 Z2966 62),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z276,Z4098,Z276,Z276⟩,(R u32 Z1187 32),Z2235,Z3553⟩,⟨Z517,(R Z1418 u26 26),(R u63 Z2388 63),Z3787⟩,⟨(R Z723 u94 94),(R u98 Z1826 98),Z2681,Z3915⟩,⟨Z960,(R (R Z2060 u103 103) u120 120),(R (R Z3096 u59 59) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4025,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),Z2109,Z3318⟩,⟨⟨Z332,Z4135,Z332,Z332⟩,Z1267,Z2268,Z3635⟩,⟨(R Z564 u79 79),(R u32 Z1623 32),(R u128 Z2478 128),Z3832⟩,⟨(R Z799 u14 14),Z1888,(R u62 (R u56 Z2755 56) 62),(R (R Z3940 u14 14) u79 79)⟩⟩,⟨⟨⟨Z172,Z4045,Z172,Z172⟩,Z1069,(R u98 Z2160 98),Z3445⟩,⟨⟨Z405,Z4165,Z405,Z405⟩,Z1341,Z2311,Z3697⟩,⟨Z616,(R u98 Z1737 98),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),(R Z3959 u14 14)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4083,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1153 u31 31) u55 55),(R Z2218 u111 111),Z3498⟩,⟨(R u65 Z452 65),(R (R Z1392 u95 95) u123 123),Z2357,Z3741⟩,⟨(R Z667 u79 79),Z1792,(R (R Z2642 u119 119) u123 123),(R Z3897 u79 79)⟩,⟨Z935,(R u56 (R u39 Z2014 39) 56),(R Z2989 u26 26),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,(R u56 Z1192 56),Z2241,Z3574⟩,⟨Z524,Z1429,(R u63 (R u39 Z2396 39) 63),Z3794⟩,⟨Z731,(R u98 Z1836 98),(R Z2696 u120 120),Z3920⟩,⟨Z964,Z2070,Z3111,Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
