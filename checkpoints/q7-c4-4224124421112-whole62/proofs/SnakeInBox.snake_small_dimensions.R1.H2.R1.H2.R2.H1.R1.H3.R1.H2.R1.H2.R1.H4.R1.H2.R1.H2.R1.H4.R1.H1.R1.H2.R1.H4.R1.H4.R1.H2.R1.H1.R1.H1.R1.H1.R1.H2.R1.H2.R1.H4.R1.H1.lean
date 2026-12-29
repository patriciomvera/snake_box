import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2523274 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11584834534455804051482) (lf 132506990739664) (lf 133056342933606)) (node (lf 5838921751) (lf 120410416455883) (lf 14020102025498824769596) (lf 5838921751)) (node (lf 12416524455) (lf 48934106587207) (lf 3539273) (lf 12416524455)) (node (lf 63225475784723) (lf 127558852821190) (lf 3359103) (lf 63225475784723))) (node (node (lf 335881) (lf 12685107373) (lf 134706483585203) (lf 335881)) (node (lf 3959644179) (lf 15906513101) (lf 3293443) (lf 3959644179)) (node (lf 102816082649227) (lf 118761685926038) (lf 3473755) (lf 102816082649227)) (node (lf 1089973376620322962) (lf 132506789404841) (lf 102266795671606) (lf 1089973376620322962))) (node (node (lf 11543879818) (lf 14228750536) (lf 139104933028053) (lf 11543879818)) (node (lf 1261718) (lf 7583965261) (lf 3326245) (lf 1261718)) (node (lf 15906250925) (lf 14698569931) (lf 3457387) (lf 15906250925)) (node (lf 31339772698647) (lf 15906726091) (lf 133053390143546) (lf 31339772698647))) (node (node (lf 14161191059) (lf 5973352521) (lf 136905573990584) (lf 14161191059)) (node (lf 127005875314855) (lf 1089988771796639890) (lf 3359035) (lf 127005875314855)) (node (lf 3288719401) (lf 1859683) (lf 3178869) (lf 3288719401)) (node (lf 3825655849) (lf 139104396091565) (lf 138552827412566) (lf 3825655849)))) (node (node (node (lf 9799024774) (lf 12685107371) (lf 132506722107568) (lf 136355146301546)) (node (lf 14429642899) (lf 120410416439435) (lf 16980484285) (lf 14429642899)) (node (lf 15637881001) (lf 52232641470535) (lf 3490127) (lf 15637881001)) (node (lf 63225878437907) (lf 1908841) (lf 3473791) (lf 63225878437907))) (node (node (lf 221195) (lf 1135011022429913260) (lf 1099011914909499570) (lf 221195)) (node (lf 6107389979) (lf 8707854109071898132620) (lf 3449251) (lf 6107389979)) (node (lf 1053944578930204810) (lf 8120901719) (lf 3514795) (lf 1053944578930204810)) (node (lf 7852204085) (lf 136905372803241) (lf 126456051843126) (lf 7852204085))) (node (node (lf 647179) (lf 56630151012359) (lf 2039929) (lf 647179)) (node (lf 1482925) (lf 114912791199944) (lf 3375405) (lf 1482925)) (node (lf 1433647) (lf 1810525) (lf 3342701) (lf 1433647)) (node (lf 11437260579666835849238) (lf 1062978719843958954) (lf 119860592590926) (lf 11437260579666835849238))) (node (node (lf 12013756563) (lf 14564270279) (lf 2072795) (lf 12013756563)) (node (lf 127005875298439) (lf 7852433491) (lf 3506491) (lf 127005875298439)) (node (lf 11879702701) (lf 16242229475) (lf 3408249) (lf 11879702701)) (node (lf 12416639157) (lf 1974385) (lf 131956025983066) (lf 12416639157)))) (node (node (node (lf 581639) (lf 846779546229620890) (lf 64329148424243) (lf 138554572243056)) (node (lf 963870385950048390) (lf 6241755211) (lf 1056831) (lf 963870385950048390)) (node (lf 58827831894059) (lf 12617996333166656897046) (lf 3408215) (lf 58827831894059)) (node (lf 102816485367955) (lf 66527500755017) (lf 102266258800686) (lf 102816485367955))) (node (node (lf 10403029131) (lf 1548473) (lf 68727329415253) (lf 10403029131)) (node (lf 14698111115) (lf 114363102478534) (lf 3383707) (lf 14698111115)) (node (lf 7315234859) (lf 119311374647496) (lf 3457383) (lf 7315234859)) (node (lf 12685058227) (lf 1925227) (lf 138550679928886) (lf 12685058227))) (node (node (lf 663565) (lf 127008023060679) (lf 13872528070710125068344) (lf 663565)) (node (lf 56628003282983) (lf 63228026200147) (lf 3457327) (lf 56628003282983)) (node (lf 97318524510375) (lf 121510666338508) (lf 3441009) (lf 97318524510375)) (node (lf 100617327796375) (lf 62129722712109) (lf 133054732320846) (lf 100617327796375))) (node (node (lf 434197) (lf 15638143177) (lf 1990843) (lf 434197)) (node (lf 1035927981128999046) (lf 14832804051) (lf 3178821) (lf 1035927981128999046)) (node (lf 16174686383) (lf 57731273252903) (lf 3539321) (lf 16174686383)) (node (lf 136901614297257) (lf 13577380161132188991568) (lf 1884262) (lf 136901614297257)))) (node (node (node (lf 13355901063) (lf 8389107771) (lf 1666395090623021106) (lf 13355901063)) (node (lf 1261056277933637652) (lf 14027432139) (lf 8658067569) (lf 1261056277933637652)) (node (lf 102816082665643) (lf 119311441748119) (lf 3539287) (lf 102816082665643)) (node (lf 837769598330101906) (lf 13282196222757367775272) (lf 128654538260526) (lf 837769598330101906))) (node (node (lf 13624500363) (lf 178126521466952) (lf 13724936103172250435636) (lf 13624500363)) (node (lf 6241345557) (lf 13893189830) (lf 3490077) (lf 6241345557)) (node (lf 12684992683) (lf 12765570287955625000986) (lf 3342697) (lf 12684992683)) (node (lf 16443220149) (lf 1630362445917470794) (lf 1523770) (lf 16443220149))) (node (node (lf 3422773267) (lf 963883583378350214) (lf 136905641107641) (lf 3422773267)) (node (lf 10847144907794660253702) (lf 12470404365078758055954) (lf 3424567) (lf 10847144907794660253702)) (node (lf 11812593830) (lf 6376087639) (lf 3359091) (lf 11812593830)) (node (lf 101167352037526) (lf 68727060930605) (lf 126458199326806) (lf 101167352037526))) (node (node (lf 3691175955) (lf 58829979639883) (lf 1135040162709586106) (lf 3691175955)) (node (lf 7046766631) (lf 14564368533) (lf 3293509) (lf 7046766631)) (node (lf 1466419) (lf 1612345298024710182) (lf 3391869) (lf 1466419)) (node (lf 1531963) (lf 132507057856721) (lf 2031736) (lf 1531963))))) (node (node (node (node (lf 1138823) (lf 11584834534455803985946) (lf 132506990739632) (lf 136354877866086)) (node (lf 47832446984211) (lf 129206509478091) (lf 14020102025498287898684) (lf 47832446984211)) (node (lf 15637749927) (lf 48934106587159) (lf 3244363) (lf 15637749927)) (node (lf 32439284424723) (lf 127558852821158) (lf 3383707) (lf 32439284424723))) (node (node (lf 598025) (lf 16980091067) (lf 16309313747) (lf 598025)) (node (lf 6107127827) (lf 14027432077) (lf 3326211) (lf 6107127827)) (node (lf 129205167055019) (lf 118761685827734) (lf 3490139) (lf 129205167055019)) (node (lf 1482805) (lf 136904835915977) (lf 113261912113206) (lf 1482805))) (node (node (lf 13691363466) (lf 1630279) (lf 139104933028021) (lf 13691363466)) (node (lf 160532187676712) (lf 7583965257) (lf 3162407) (lf 160532187676712)) (node (lf 15906349229) (lf 14698569883) (lf 3539307) (lf 15906349229)) (node (lf 30239992635415) (lf 15906726059) (lf 136351925076026) (lf 30239992635415))) (node (node (lf 10403111059) (lf 7047094345) (lf 136904768684216) (lf 10403111059)) (node (lf 100617059360903) (lf 1089990970819895442) (lf 3391803) (lf 100617059360903)) (node (lf 7583703087) (lf 63229100089443) (lf 3309941) (lf 7583703087)) (node (lf 8120639543) (lf 132507057627309) (lf 1785946) (lf 8120639543)))) (node (node (node (lf 1105927) (lf 102816351084699) (lf 1085497268139327664) (lf 138554169589866)) (node (lf 12282159239) (lf 129206509461643) (lf 139104664527037) (lf 12282159239)) (node (lf 1400875) (lf 52232641470487) (lf 3162451) (lf 1400875)) (node (lf 102816619602099) (lf 66528037642343) (lf 3506559) (lf 102816619602099))) (node (node (lf 614411) (lf 4228341815) (lf 2007157) (lf 614411)) (node (lf 12550627475) (lf 1695823) (lf 3482023) (lf 12550627475)) (node (lf 1053944579064422538) (lf 8120901717) (lf 3359079) (lf 1053944579064422538)) (node (lf 7852236853) (lf 1080992019110232232) (lf 128655075131446) (lf 7852236853))) (node (node (lf 385031) (lf 12027664488512367419398) (lf 70926621024313) (lf 385031)) (node (lf 12081004712) (lf 131955422757064) (lf 3359023) (lf 12081004712)) (node (lf 3288719399) (lf 8389369947) (lf 3285391) (lf 3288719399)) (node (lf 11437260579116744491030) (lf 1941613) (lf 1687630) (lf 11437260579116744491030))) (node (node (lf 14161240211) (lf 15638012103) (lf 2072763) (lf 14161240211)) (node (lf 819750800968704134) (lf 5704933397) (lf 3522875) (lf 819750800968704134)) (node (lf 132503030849709) (lf 16242262243) (lf 3424633) (lf 132503030849709)) (node (lf 136901614297269) (lf 70926084186217) (lf 133055537627226) (lf 136901614297269)))) (node (node (node (lf 2617434119) (lf 1548349) (lf 1666395641519816786) (lf 136355683172466)) (node (lf 3825393685) (lf 7315497035) (lf 778303) (lf 3825393685)) (node (lf 58827026554891) (lf 12617996333166656798742) (lf 3424599) (lf 58827026554891)) (node (lf 102816619585683) (lf 66527500754985) (lf 119858445107246) (lf 102816619585683))) (node (node (lf 13624254603) (lf 1548465) (lf 68727329415221) (lf 13624254603)) (node (lf 14698373275) (lf 114363102478534) (lf 3473689) (lf 14698373275)) (node (lf 7315267629) (lf 136354006204616) (lf 3506535) (lf 7315267629)) (node (lf 16443154611) (lf 59930565173323) (lf 113262180548666) (lf 16443154611))) (node (node (lf 401417) (lf 127008023109831) (lf 13872528070709319761976) (lf 401417)) (node (lf 30239724199943) (lf 63227623530515) (lf 3522863) (lf 30239724199943)) (node (lf 96768768688294) (lf 138553297944788) (lf 3457393) (lf 96768768688294)) (node (lf 828762948696850582) (lf 68726792478797) (lf 136353267253326) (lf 828762948696850582))) (node (node (lf 696341) (lf 1663051) (lf 1925339) (lf 696341)) (node (lf 1384489) (lf 16443416787) (lf 3195205) (lf 1384489)) (node (lf 16174686381) (lf 1612345848116297798) (lf 3187075) (lf 16174686381)) (node (lf 16711622837) (lf 13577380161132188991536) (lf 1917034) (lf 16711622837)))) (node (node (node (lf 13356032135) (lf 8389107765) (lf 16443662547) (lf 13356032135)) (node (lf 1261056277933637640) (lf 14832738507) (lf 8658034801) (lf 1261056277933637640)) (node (lf 96218878664843) (lf 119311441649815) (lf 3359067) (lf 96218878664843)) (node (lf 1089973376620331187) (lf 13282196226605859799080) (lf 133052584837166) (lf 1089973376620331187))) (node (node (lf 909820593553113227) (lf 1679561) (lf 139104933028083) (lf 909820593553113227)) (node (lf 1279072875734843412) (lf 1712209) (lf 3178789) (lf 1279072875734843412)) (node (lf 15906218155) (lf 12765570287955624935450) (lf 3359083) (lf 15906218155)) (node (lf 9002857885867424759956) (lf 1630362445917470762) (lf 126456320278586) (lf 9002857885867424759956))) (node (node (lf 5570256915) (lf 1035941177416278150) (lf 136904835801273) (lf 5570256915)) (node (lf 100617059377319) (lf 133605092925651) (lf 3473719) (lf 100617059377319)) (node (lf 11745444006) (lf 6376087631) (lf 3391859) (lf 11745444006)) (node (lf 100617260679318) (lf 13429788193594314162220) (lf 128657222615126) (lf 100617260679318))) (node (node (lf 5838659603) (lf 50033081278475) (lf 2072701) (lf 5838659603)) (node (lf 7046832169) (lf 16443482325) (lf 3342661) (lf 7046832169)) (node (lf 32439284441139) (lf 128108608643239) (lf 3416479) (lf 32439284441139)) (node (lf 33539064422427) (lf 132507057856689) (lf 2064508) (lf 33539064422427))))) (node (node (node (node (lf 1204359) (lf 11584834533905444192282) (lf 1085497268139327664) (lf 138553901154406)) (node (lf 47832446984199) (lf 113813212455051) (lf 16980549869) (lf 47832446984199)) (node (lf 12416589993) (lf 52232775720983) (lf 3440975) (lf 12416589993)) (node (lf 63225878470707) (lf 127558852591782) (lf 3408255) (lf 63225878470707))) (node (node (lf 13423149193) (lf 16980091061) (lf 16309313715) (lf 13423149193)) (node (lf 3959644171) (lf 15906611405) (lf 3350935) (lf 3959644171)) (node (lf 129204361715851) (lf 118211594469526) (lf 3318163) (lf 129204361715851)) (node (lf 4094074931) (lf 136904835915945) (lf 119858981978166) (lf 4094074931))) (node (node (lf 13691617421) (lf 56630151028807) (lf 136905641074869) (lf 13691617421)) (node (lf 1417385) (lf 132505178595533) (lf 3162411) (lf 1417385)) (node (lf 15906218125) (lf 14698504347) (lf 3178861) (lf 15906218125)) (node (lf 11437260579666835947558) (lf 15772442795) (lf 138550948364346) (lf 11437260579666835947558))) (node (node (lf 12013723795) (lf 99135754527527676485877768) (lf 2072819) (lf 12013723795)) (node (lf 127005875364007) (lf 1744981) (lf 3440955) (lf 127005875364007)) (node (lf 7583703085) (lf 133606435250403) (lf 3252619) (lf 7583703085)) (node (lf 8120639541) (lf 139104127393965) (lf 126458467762266) (lf 8120639541)))) (node (node (node (lf 188423) (lf 12550824091) (lf 1990771) (lf 133057014022256)) (node (lf 14429642887) (lf 1053962173263995018) (lf 1139544861982818492) (lf 14429642887)) (node (lf 58827026571307) (lf 47834326425623) (lf 3277139) (lf 58827026571307)) (node (lf 100617462112403) (lf 62129454243913) (lf 3539327) (lf 100617462112403))) (node (node (lf 2885902347) (lf 4228341807) (lf 68727597867123) (lf 2885902347)) (node (lf 14698111123) (lf 12322848423588720623686) (lf 3514795) (lf 14698111123)) (node (lf 1417261) (lf 136903762043093) (lf 3408231) (lf 1417261)) (node (lf 7852171285) (lf 1117020816129196200) (lf 131953610063926) (lf 7852171285))) (node (node (lf 647175) (lf 118211393167559) (lf 13872528070710125199448) (lf 647175)) (node (lf 1368103) (lf 1728595) (lf 3408175) (lf 1368103)) (node (lf 34637770743847) (lf 8389369941) (lf 3375473) (lf 34637770743847)) (node (lf 101717107957911) (lf 68727060930667) (lf 126457662455886) (lf 101717107957911))) (node (node (lf 14161436819) (lf 14564335817) (lf 1990891) (lf 14161436819)) (node (lf 1035927981531660455) (lf 7852499029) (lf 3350935) (lf 1035927981531660455)) (node (lf 11879702697) (lf 1892455) (lf 3449251) (lf 11879702697)) (node (lf 12416639145) (lf 62129722695761) (lf 136354072559706) (lf 12416639145)))) (node (node (node (lf 4764917767) (lf 4094124085) (lf 1666395641519816754) (lf 138554706460786)) (node (lf 3825393673) (lf 6241787981) (lf 210015311609918) (lf 3825393673)) (node (lf 58827831861259) (lf 12617996332616565440534) (lf 3473751) (lf 58827831861259)) (node (lf 133603213631667) (lf 66528037642313) (lf 1425454) (lf 133603213631667))) (node (node (lf 11476885643) (lf 1515697) (lf 68727597867093) (lf 11476885643)) (node (lf 981886983751221386) (lf 13960339658) (lf 3490073) (lf 981886983751221386)) (node (lf 90673421238059478307651596) (lf 1794139) (lf 3539303) (lf 90673421238059478307651596)) (node (lf 12685090997) (lf 59930565173291) (lf 117660227125306) (lf 12685090997))) (node (node (lf 1204243) (lf 118211393151111) (lf 136905641238745) (lf 1204243)) (node (lf 56628540203047) (lf 63228026216531) (lf 3359031) (lf 56628540203047)) (node (lf 96768768688294) (lf 138553297944780) (lf 3482023) (lf 96768768688294)) (node (lf 101167352135846) (lf 68726792478765) (lf 138552290541646) (lf 101167352135846))) (node (node (lf 14228299922) (lf 50033081294923) (lf 1925307) (lf 14228299922)) (node (lf 3288670247) (lf 14832836821) (lf 3227973) (lf 3288670247)) (node (lf 16174686377) (lf 1612345848116297766) (lf 3219847) (lf 16174686377)) (node (lf 16711622825) (lf 13577380161132188794928) (lf 1966192) (lf 16711622825)))) (node (node (node (lf 891803995751907463) (lf 8389107757) (lf 16443662515) (lf 891803995751907463)) (node (lf 1261056277933621256) (lf 15906480331) (lf 3162371) (lf 1261056277933621256)) (node (lf 129204361732267) (lf 118211661586583) (lf 3391835) (lf 129204361732267)) (node (lf 1089971177462849682) (lf 136905372803303) (lf 136351119769646) (lf 1089971177462849682))) (node (node (lf 106507) (lf 1745097) (lf 136905641320661) (lf 106507)) (node (lf 1279072875734843404) (lf 62127843434573) (lf 3227941) (lf 1279072875734843404)) (node (lf 12685025453) (lf 12765570287405265141786) (lf 3391851) (lf 12685025453)) (node (lf 1499191) (lf 1630362445917274154) (lf 128655343566906) (lf 1499191))) (node (node (lf 10134659219) (lf 1035945575462789254) (lf 136905574121688) (lf 10134659219)) (node (lf 127005338443943) (lf 133605092909203) (lf 3506487) (lf 127005338443943)) (node (lf 1450033) (lf 6376054863) (lf 3424627) (lf 1450033)) (node (lf 1515577) (lf 132507057873101) (lf 131955757547606) (lf 1515577))) (node (node (lf 3691175943) (lf 58829979607051) (lf 14020102025498824900700) (lf 3691175943)) (node (lf 7046897705) (lf 1761367) (lf 3211591) (lf 7046897705)) (node (lf 63225610018867) (lf 128108608413863) (lf 3473789) (lf 63225610018867)) (node (lf 34638576115755) (lf 132507057660081) (lf 128658296356966) (lf 34638576115755))))) (node (node (node (node (lf 1204363) (lf 12685107379) (lf 132506990543024) (lf 131957099724906)) (node (lf 12282159251) (lf 129207314800843) (lf 16980549821) (lf 12282159251)) (node (lf 15637815465) (lf 48934106488855) (lf 3457359) (lf 15637815465)) (node (lf 63225610002451) (lf 127008761233574) (lf 3441023) (lf 63225610002451))) (node (node (lf 1138699) (lf 16980091053) (lf 16309182643) (lf 1138699)) (node (lf 6107127819) (lf 14832738445) (lf 3416479) (lf 6107127819)) (node (lf 1053944579064430763) (lf 1777753) (lf 3342687) (lf 1053944579064430763)) (node (lf 4094107701) (lf 136905372803273) (lf 1490998) (lf 4094107701))) (node (node (lf 385035) (lf 56630687948871) (lf 1135041812513849524) (lf 385035)) (node (lf 1482921) (lf 132505178595529) (lf 3309867) (lf 1482921)) (node (lf 8707709976289488486540) (lf 990912328639266970) (lf 3244397) (lf 8707709976289488486540)) (node (lf 11437260579666835947542) (lf 15772246187) (lf 117661569302606) (lf 11437260579666835947542))) (node (node (lf 14161207443) (lf 14027399367) (lf 2072811) (lf 14161207443)) (node (lf 127005338427527) (lf 6241820755) (lf 3473723) (lf 127005338427527)) (node (lf 7583703081) (lf 15705358563) (lf 3375481) (lf 7583703081)) (node (lf 8120639529) (lf 1135037413930401964) (lf 128657491050586) (lf 8120639529)))) (node (node (node (lf 319495) (lf 12550758555) (lf 64329148555347) (lf 136355548954736)) (node (lf 14429905047) (lf 1679437) (lf 1056863) (lf 14429905047)) (node (lf 58827831877675) (lf 12617996333166656897094) (lf 3359063) (lf 58827831877675)) (node (lf 133602945179827) (lf 62129454243881) (lf 100067235512366) (lf 133602945179827))) (node (node (lf 5033517067) (lf 4228309039) (lf 66528306159701) (lf 5033517067)) (node (lf 12550627467) (lf 114912858300615) (lf 3547567) (lf 12550627467)) (node (lf 4094009387) (lf 136903762043081) (lf 3424615) (lf 4094009387)) (node (lf 12416622771) (lf 1117024664621220008) (lf 133053121708086) (lf 12416622771))) (node (node (lf 647215) (lf 127007486189767) (lf 13872528070710125199416) (lf 647215)) (node (lf 30239724216359) (lf 63227757764691) (lf 3440943) (lf 30239724216359)) (node (lf 11142112670088899674150) (lf 8389369933) (lf 3408241) (lf 11142112670088899674150)) (node (lf 101717107859607) (lf 62129722712141) (lf 128656685744206) (lf 101717107859607))) (node (node (lf 172051) (lf 15638077641) (lf 1990875) (lf 172051)) (node (lf 1035923583082487942) (lf 14564368595) (lf 3547567) (lf 1035923583082487942)) (node (lf 132503030849705) (lf 57731273482279) (lf 3473785) (lf 132503030849705)) (node (lf 16711622839) (lf 62129722695729) (lf 138553095848026) (lf 16711622839)))) (node (node (node (lf 11208417415) (lf 4094124077) (lf 1666395641519685682) (lf 138555109113976)) (node (lf 1261038683465875464) (lf 7315628109) (lf 8658067577) (lf 1261038683465875464)) (node (lf 10994520702001000833034) (lf 119311441748167) (lf 3490135) (lf 10994520702001000833034)) (node (lf 133602945163411) (lf 66528037642281) (lf 126455514972206) (lf 133602945163411))) (node (node (lf 13624369291) (lf 12617973936) (lf 68727597867061) (lf 13624369291)) (node (lf 4093861909) (lf 13960339654) (lf 3522841) (lf 4093861909)) (node (lf 11879686315) (lf 12765570287955625001034) (lf 3309929) (lf 11879686315)) (node (lf 16443187381) (lf 59930564976683) (lf 119859250413626) (lf 16443187381))) (node (node (lf 5570224147) (lf 127007486173319) (lf 136905641238713) (lf 5570224147)) (node (lf 56628003266567) (lf 63228026183699) (lf 3408183) (lf 56628003266567)) (node (lf 11812593834) (lf 138553297895628) (lf 3539313) (lf 11812593834)) (node (lf 101167352135830) (lf 68727060930637) (lf 1753174) (lf 101167352135830))) (node (node (lf 1237015) (lf 58829979623499) (lf 1794235) (lf 1237015)) (node (lf 3825541159) (lf 16443449557) (lf 3260741) (lf 3825541159)) (node (lf 1080961229026328744) (lf 1612345848116068390) (lf 3375485) (lf 1080961229026328744)) (node (lf 1116994424628740264) (lf 13577380161131920359472) (lf 1982578) (lf 1116994424628740264)))) (node (node (node (lf 73735) (lf 12685107381) (lf 134706483716307) (lf 73735)) (node (lf 1269787) (lf 14832771277) (lf 3187075) (lf 1269787)) (node (lf 102815948431499) (lf 118761685926086) (lf 3440987) (lf 102815948431499)) (node (lf 1089973376486105234) (lf 132506789404873) (lf 138550143057966) (lf 1089973376486105234))) (node (node (lf 368653) (lf 1745101) (lf 136905641320629) (lf 368653)) (node (lf 1269911) (lf 7583965263) (lf 3309861) (lf 1269911)) (node (lf 11879686285) (lf 121510733373595) (lf 3441003) (lf 11879686285)) (node (lf 34638441930791) (lf 1630361895557480490) (lf 131953878499386) (lf 34638441930791))) (node (node (lf 10403094675) (lf 7047028807) (lf 136905574121656) (lf 10403094675)) (node (lf 100616656707719) (lf 981902380739747986) (lf 3522871) (lf 100616656707719)) (node (lf 3288719405) (lf 1576312102422495310) (lf 3506547) (lf 3288719405)) (node (lf 3825655861) (lf 132507057873069) (lf 133055269191766) (lf 3825655861))) (node (node (lf 5838659591) (lf 12175256455500821782538) (lf 14020102025498824900668) (lf 5838659591)) (node (lf 11879653543) (lf 52232775721043) (lf 3490121) (lf 11879653543)) (node (lf 63225878454323) (lf 127008828350631) (lf 3539325) (lf 63225878454323)) (node (lf 11584834534455804051498) (lf 132506789224625) (lf 131956831289446) (lf 11584834534455804051498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90230cc1630b29 0xaec15a461b84da 0xae413382b48c3b 0x18862c1852a8c3f) (w 0x14bc311c56d099d 0x17e2313c14f0c4b 0x15aa314c5f10716 0x15b42a8462b8ada)) (q (w 0x160c265456b8ad6 0x18b61c5844c8997 0x18be25885810929 0x1602318c5830acd) (w 0x18842b346338b06 0x18de2c184e08c6b 0x30c27c8525097d 0x12ac29846398472))) (q (q (w 0x159a31ec3790c77 0x18fe24a86338c66 0x18c426a46418c5a 0x190e12182b88c63) (w 0x75a322c31d0571 0x40c1d7464783ba 0x192e14c861a8c93 0xa6415b464d856e)) (q (w 0x19462c1854c8c9f 0x3540a745818b02 0x195615d82b68ca7 0x163232bc58b0929) (w 0x178a32cc495095e 0xae232dc5d706b2 0x23c060464d8c9a 0x9ac1be83ac8cbb)))) (q (q (q (w 0xb1414282b08cbf 0x99c13683228cc3 0x14ae328852a8cc7 0x99c12d82c50481) (w 0x199e0d781988ccb 0x141a334c4b10aed 0x14a428445078aaa 0x19ae25484d88a13)) (q (w 0x13a228dc5830a35 0x15ec271466d895a 0x19b633685228cdf 0xac2338c51b0aed) (w 0x161c24a467384a6 0x196632c84de8b0f 0x175a268c4ab09a1 0xa2401d467586ba))) (q (q (w 0x2233bc5cb0012 0x135233cc0ad0162 0x18c40e4467b8b06 0x12b625684dc8cfb) (w 0x143a289c56d0a25 0x19fe2b3850f8b06 0x1412269c4af09a5 0x46c0ab45058a26)) (q (w 0x1a0e2bd85788d03 0x32a342c1030195 0x13c411c468782d2 0x30c25284c08d13) (w 0x1306090815a894b 0x1184231843f0d09 0x165409080088d0b 0x2bc05580088d17))))) (q (q (q (q (w 0x1a3e05780c08d1b 0x135a348c171046d 0x72c10086938cde 0x1a5e07281588d2b) (w 0x15ec28e469982e2 0x117234ec5110d37 0x125c2fc469f8876 0x1a8e24d85f88d43)) (q (w 0xddc352c63b0a29 0x188c26c46a78626 0x1aa6072815a8c47 0xadc15a825d0072) (w 0x180416a85e48d57 0x1abe1c583768d5b 0x55a358c3630be5 0xf8c20246b38242))) (q (q (w 0x9bc1d64405858a 0x67a35ac4070806 0x56235bc1b3083a 0x162a35cc0db02da) (w 0x1a8c2fa458b8a52 0x9b413884088d47 0x9b414c82ca8d77 0x154a35ec2b70572)) (q (w 0xd2c2f145538956 0x8fc16546bf8bf6 0x160c29d46c1847a 0x1b162b584528d87) (w 0x1b1e10c81110405 0x124c04f80b30b72 0x1b2e0ae81588d93 0x13942aec56d0ab9)))) (q (q (q (w 0x14ee328853a8d9b 0x100a2c1c5830ab1 0xa841f346518796 0x72367c4090806) (w 0x3542f2401d84aa 0x160c2a646d18b4a 0x1b562bd84d68da7 0x19a42ac46d78ab6)) (q (w 0xfd429d83bc8cd3 0x1b6634185688a77 0x4640ab46db88fa 0x190e13986428dbb) (w 0x1b7e2e5835b0bc5 0x12ec370c5730939 0x44c371c0c30002 0x15ec2ad410d821a))) (q (q (w 0x160e2c185668227 0x1b5c0e346e5882a 0x71a373c493082a 0x159c26b8451060a) (w 0x15642ad84b1094e 0x1142182c493091e 0xc2c17f81c70c62 0x124c2478305082e)) (q (w 0x105436b81ca85ff 0x15ec29643058926 0x78c2fc430b8ab6 0x127c24e80008ab3) (w 0x127e133825c893b 0x153a318c66f0a59 0x6415b46e98d06 0x1bb6215847e8dd7)))))) (q (q (q (q (q (w 0x6140ff86930395 0xae424f82b48ddf 0x1bc609b8128893f 0x8da379c57b0999) (w 0x1bde0ba86f58452 0x167237cc0c5018e 0x90237dc5c30222 0x61410246fd858e)) (q (w 0x12bc27546ff8926 0x13ae2168480895f 0x302380c0890181 0x18dc2bb470380ee) (w 0x136a383c2010e0b 0x1c1c24047098956 0x16e40c286bf0432 0x17ec249848f0d1a))) (q (q (w 0x10b417f4707813e 0x196c14385ca85ff 0xe2c229470b8cea 0x1c3e09181568e1b) (w 0x172a362c6c507ed 0x1bcc2ad47118cea 0x1bce34981fe8ab7 0x139c2aac5550a81)) (q (w 0x4f40ab4713877e 0x3fc0ab47158272 0x1c2638485308e2f 0x4441bc86310dfd) (w 0x80238cc36301aa 0x15ec29e471b830a 0xb8238ec4d70a7b 0x7b411b471f85e6)))) (q (q (q (w 0x1c8e16382b68e43 0x16e2392c4af03fd 0x15cc28547278156 0x1ca61c483728a17) (w 0x1c32395c42d0ba9 0x3340e4470d891e 0x1cbe1e684828e5b 0x302398c0170181)) (q (w 0xf341fa473380d2 0x14be2b6852e8e6b 0x113a2b6c2530571 0x6c192467d8cfa) (w 0xbd41204737802e 0xa7c33183210e73 0x1cf601a81568e77 0x1cfe00b801b0645))) (q (q (w 0xfca3a0c0ad0181 0x1d0e0a78375076a 0x53a3a2c2550649 0x11423a3c1c90c46) (w 0x14722c1c4130b06 0x5e40ed451d8daa 0x118c0db84468dab 0xdbc1dd474988ba)) (q (w 0x13342a083f3029e 0x12c425384ab0a9a 0x80c27084e309ce 0x124c2478219079a) (w 0x4e40a9436f8222 0x13863228346894f 0xc7a271c693038d 0xdc15a4541855e))))) (q (q (q (q (w 0xddc38481c88c8b 0xe24215845c8e13 0x15342bb83f308fa 0x14c43a1474b891e) (w 0x12a4255854d099e 0x135426c84db0962 0x123c0f1838b0392 0xeaa254c0d50926)) (q (w 0x12ae22e84610212 0x123c1fb852b06ed 0x1356092815a8963 0x3ba26cc5550779) (w 0x14c60ed81d70202 0x124c37f818509c5 0x437084f089c7 0x8c00f84f18472))) (q (q (w 0x26404d807300de 0x1d0e1c4845e8dc3 0x123c1e6834b0905 0x1d3e13482588e9b) (w 0xd4e1a9823f06a9 0xda21aac0370571 0x6340eb437f86fe 0x125431984508ea3)) (q (w 0x16123a9c42d0c67 0x125419b87558d36 0xce428e81c68eaf 0x1d6611582d5030a) (w 0x9d613a827b09e1 0x9ee13782670709 0xee2278c1750805 0xe74204475b879a)))) (q (q (q (w 0x2408d80ca8ebb 0xc923afc0e701ba 0x1c5c0ad476184a6 0x1d8e13982b48e2f) (w 0x145a32cc659038d 0x3ba256c1c7095a 0x162c28b476581fe 0x161424a458b892a)) (q (w 0x15e62bc857b0b0b 0x13ec11c457b88fa 0x145e294851689f7 0x8143b3c4af0b19) (w 0x1c142414769892a 0x137e27784de8ed7 0x1db604081e30cb1 0x1dbe18f80190641))) (q (q (w 0x8da3b8c2190401 0x137c0e5477382ea 0x1dbc12d831e8eeb 0x75c00b80ee8eef) (w 0x160424a477983aa 0x1dee1c583728b03 0x1df61d280e10705 0xe1a27ac4f50471)) (q (w 0x19241c3425784ae 0xe7422e46498702 0x1d8e15d87628eff 0x118c3c0c1030755) (w 0x1e1621584808f07 0x125227cc4f90471 0xb1415a45898b12 0x148a3c3c2410506))))))) (q (q (q (q (q (q (w 0x1d9c24a45238a52 0x1e2604f80c08ecf 0x8da3b3c7670401 0x1d5419c478b8426) (w 0x1e360548755892a 0xc7a3c7c109046d 0x1c14240479184a6 0x1e4e1ce84008e0b)) (q (w 0x11823cac0cd06e9 0x126c316479783de 0x1a5611586948c5b 0x2250c4a10001) (w 0x12ec06140018946 0x12ee25e80c28947 0x4d2061c4bf0185 0x13cc11c41358992))) (q (q (w 0x8e627b8238897b 0x99225fc4ff04c9 0x149c1af42658a02 0x12562c6849486bf) (w 0x12e225ac5290969 0x14a425f44b98a52 0x12de27784b6897f 0x1312261c5730985)) (q (w 0x15d425e44c58ae6 0x12ee2b284ba897b 0x8e2264c56509e9 0x149425042398a96) (w 0x13be29284f88943 0x197a000c4ed0001 0x8b436344ed8206 0x13d600186aa89e7)))) (q (q (q (w 0x32a27bc3590eb1 0x90c15844f98376 0x1406054877089ff 0x1612292c2850569) (w 0x9e43ab45278d36 0xa9615284068a53 0xe461c883930c71 0x75c0ea808b0ec9)) (q (w 0x152e2c083f48727 0x1596228867f0621 0x1004204814107cd 0x120c338833a8ae7) (w 0x15d610c834b0152 0xfc22c6c43d0efd 0x19c16f45818b02 0x197e374847e85bf))) (q (q (w 0x2d233fc08f0645 0x21c0eb46ab800a 0x5e43234197832e 0x1b1e0ee878a8c8f) (w 0x222a5c3cd0a95 0xb5c13a47578112 0x1d66341852c85af 0xc42338c6710671)) (q (w 0x15923b8c3390d3a 0x148c29945658102 0x9e41238373066e 0x7cc0fa80ca8f33) (w 0x2a433884808f37 0xecc23e46718432 0x1e7634183370826 0x120428084110671))))) (q (q (q (q (w 0x22c04380088f3f 0x15960f185648f43 0x104a29bc4ef0a6d 0x90c33f47a38226) (w 0x1e962aa85148cff 0x91c1b1830f0772 0x19c23d3c2d504f2 0xf5c31c46718696)) (q (w 0xb3419043d787b2 0x1eae1ef84028f53 0x1e7e1a580a90f3d 0x1b823d6c1ef08c5) (w 0x90c19247af896e 0x90c166831e8f63 0x1ed606683828f67 0x11f22a4c4a50a91))) (q (q (w 0x19c17147b7879a 0x9443dcc323063e 0x9441cf83808f77 0x94612883808f7b) (w 0x1efe203826f0805 0xab4015800d0001 0xa5c14883b88003 0xa5e25285388523)) (q (w 0xe0a29cc42d0f6d 0xc3a3dbc38704d6 0x99c3dc47c1848e 0x8f43dd47c3847a) (w 0x8ec1cf85728f77 0x1f160ca81d4873f 0x117a3e3c15d0ca1 0x7bc11b47c98856)))) (q (q (q (w 0xe0400d80ea8f97 0x6bc0cf47cd8706 0x3a43e7c1db03b2 0xbbc32547d18116) (w 0x1f4e1d382408c97 0x1f56197832d0481 0x9423ebc3a30701 0xbec3a442518746)) (q (w 0xbd414f861a8fb3 0x8f41d387488c37 0x1f6e0f7845e8e93 0x1f7622181eb08bd) (w 0x131625184c5022d 0x1f7e2c3855d0825 0x11823f0c38906ed 0x1dc3c447e383d6))) (q (q (w 0xb5e16882d68f13 0x162c3e0c2d50f81 0x1f8e21f87e28b17 0xdca1cfc26d073d) (w 0x88411b47e58c76 0x1fa60ca87788fcf 0x13fa1b2c36504a1 0x8643cf44ff84e6)) (q (w 0xc3c27f83368f3f 0x90227fc50f0a36 0xa1c15a45258a4a 0x1fae1ee8240850f) (w 0x11823f6c2530701 0x110425547ef888a 0x9cc15c47f1847a 0xea41ce80ee8fe7)))))) (q (q (q (q (q (w 0x8f412687b88feb 0x12f625e84fc8fef 0x89c27ec2250195 0x13fe16a84fe8ff3) (w 0x8dc1c4815d07e5 0xcb432647fb88be 0xa6e14d87388ffb 0xcc214ec29d0801)) (q (w 0xb1437e473985de 0x6660d881988fff 0xb8a14ec29d0ae5 0x18c3b0480185de) (w 0x9c4324480380d6 0x145c2af48058702 0x1f5e12787d6900f 0xc3a404c2d50621))) (q (q (w 0x18fc229480b85aa 0x10b416a8564901b 0xcdc34e83148acb 0x19b63368202901f) (w 0xaca408c17903a9 0xfec11b42b384e6 0xf84244879b08be 0x110c2304485890a)) (q (w 0x2056221845e9027 0x80a3d1c7a30a21 0xe741c04817895e 0x206e0fa84629033) (w 0x111a2b1c4a10ac5 0x207e22f881d85ee 0x67a410c1b908bd 0x208e0ea81d9010e)))) (q (q (q (w 0x22412c0a90671 0x302413c01700ce 0x8642414829811a 0xc8c177864c9057) (w 0xf5a416c74504aa 0x5621cac395072e 0xdee1bd839787fe 0x20be1c0846f06d5)) (q (w 0x20c638b80f102b5 0x20ce0ac86f102b5 0x113241ac3c3080d 0xbbc16f48378c56) (w 0x20e614c828c85bf 0x1a7619e869d061d 0x18d6229863506ed 0x13ca41dc10301e1))) (q (q (w 0xa4c1f8483d8152 0x14cc28482bd055a 0x1cd215ec6210a9a 0x1f6422e483f8aa6) (w 0xc5e18b864c8fb3 0x722292c6650a49 0x10ac0ee84130dae 0x16e236bc45d08c6)) (q (w 0x4ec0ab484188ee 0x3140b586b49087 0x10b40f186e6908b 0x117431d8728908f) (w 0x1b9c0e3842b09b6 0x86424046e78926 0x2243a047298692 0x212623988328e83))))) (q (q (q (q (w 0x2c400480b30e6e 0xd0c38886df0e82 0x8642fd484b8dbe 0x1b7c427c469109b) (w 0x17d415f873490a3 0x42c0ab815d02e2 0x135c2a9866f03fe 0x214e249848f09b6)) (q (w 0x7fc15f883f09cd 0x5740b8810b0bea 0x72c066815902b6 0x11cc2fd85f310a6) (w 0x172c249848f08d2 0x23c2d380770dbe 0x17dc0c288510e22 0x23c2d386df08de))) (q (q (w 0x2104388884b0182 0x200419146df8dbe 0x1d1612a87451003 0x11c43dd82850595) (w 0x94c35e82b9056e 0x1a2c359883102e2 0x23c04680890012 0x196c2dc86df0292)) (q (w 0x2423887448d17 0x1a2c0608727015e 0x1a2e2dc86df0cb6 0x1a2a41fc0650011) (w 0x1b02345c5b908ee 0x242425c0910d32 0x99c12e815901ca 0xb84425825c90a3)))) (q (q (q (w 0x1b02170c267063a 0x211c2fc484b82e2 0x20ec0c2836308ba 0x23c12985a70be2) (w 0xbec425815910a2 0xd1c14f861b06ae 0x17cc2fb85fb05c2 0xad4239846f08d2)) (q (w 0x2414480b10572 0xb8603b868b0dbe 0x5c15c870b1065 0xd5e001808d0032) (w 0x20c436083ff105d 0x1bca378c2b70de2 0x17dc0c281cb0432 0x55c085849308de))) (q (q (w 0x1dc23485fb0de2 0x20cc06680870b4e 0xb8400380890e16 0x1b7c34581f906ae) (w 0x3c406281288de3 0x20ba379c8331062 0xadc378824104de 0x22438586f30502)) (q (w 0xd5c1708007010e 0x1bc636f868b03f2 0x32c10c86ed0375 0x55c119823502d2) (w 0x17d41e683bd0216 0x135c2aa86830ae6 0x17dc0c281cb09b6 0xabc234846f0bf6)))))))) (q (q (q (q (q (q (q (w 0x1bcc06e86f106fa 0xa042f98833019a 0x124c24782730e16 0x194044800700ee) (w 0xb8404385a700ba 0x1b7c34581f906ae 0x17e42ac82fe8503 0x17ec1be81850fb2)) (q (w 0x186c12e88330bee 0x99c239846f08d2 0xa0415c82b5068e 0x19c04385d70b4e) (w 0xb84003808900c6 0x1a2c0fc86df06ae 0xa060fc884880cf 0xa0400d83450571))) (q (q (w 0x30405880ad0012 0x19e34586df00ce 0xa0641880350de5 0xabe15c8839056d) (w 0xb8611f81ef0665 0x100c17fc13b0195 0x17d40b881e902ae 0xde431085670e1a)) (q (w 0x13b421485f706c6 0x9043ea82f70bf2 0x93412180cd05c2 0x196c36f82530be2) (w 0xc9c0ee80db00ce 0x1a403581d70642 0x94c00483670502 0x7e436f82af04aa)))) (q (q (q (w 0x304033865b0d16 0x1adc22f42558be6 0x12c4314823503ae 0xa060ae85f50756) (w 0x94c07885f102e2 0xae40ab87170486 0xdc01a82bb0cc6 0x95400180070c8a)) (q (w 0x1a2c0fc86df019a 0x95606080670cb6 0x1bc60ad80351065 0x30434581f904aa) (w 0xdfc1fe83c884ab 0x33415d846d0502 0x94c07885f10486 0x198c15c81570e2e))) (q (q (w 0x191401b803509aa 0x7e436f8003000e 0x304033865b0d16 0x8d40eb428184aa) (w 0x2440180691062 0x304033865b0dbe 0xc8a1bfc1570502 0x192e15b83fd8c96)) (q (w 0x198e36083c309e1 0x1b0433183c30d69 0xf5a331c32d09da 0xe3c1c681ad00e6) (w 0xddc05d84810906 0x18dc31d84b90aee 0x86410184e709d2 0x123c23385fb0d7e))))) (q (q (q (q (w 0x198c33285f50926 0x33412a809f0d16 0x17c41bf81510216 0xc9412183211006) (w 0xa04416800900d6 0x19c32d86df0182 0x1cc1e382b480e7 0x196c416825506fe)) (q (w 0x13e2039c6df00ce 0x10ac0b68233046a 0x11b423385f70e0e 0x17c09b81db0b4e) (w 0x240ac815b00d2 0x954140882d00e6 0x19c32d86df0182 0x1194426820280e7))) (q (q (w 0x138c2ab85f7095e 0x118c314855907ee 0x5c411a83ab0bea 0x124c24780a902da) (w 0x23c2d380770bc6 0x934129810b02ba 0xad415d82b90636 0x240ad81590072)) (q (w 0xd5c033865b0112 0x1b7c34581f900e6 0x11943a685fa835b 0x5c423685f50be6) (w 0x1a0c101810b02ae 0x6142fb84930cde 0x6b406680770d2a 0x169c34585e30152)))) (q (q (q (w 0x19c32d8073011e 0x1a1412986bc84ab 0x5440b881691062 0x1a1418d82b88503) (w 0xa040ab811b0072 0x135c0e481dd0ab2 0x1a540c285f704aa 0xd5c04480090926)) (q (w 0x178c05486df03f2 0x23c2d381ad019a 0x1cc03b80670cb6 0x1b043dc42558d16) (w 0x5c412982b70d7a 0x1bfc08581571062 0x6140e584d70cde 0x8642fd84650bee))) (q (q (w 0xd5c03b849304aa 0x23c2d386df03f2 0x6b4066865b00e6 0x1a2c03385e30152) (w 0xc84134825a80cf 0x3940ec4073864a 0x95604880c0835b 0x1bcc14682e103ad)) (q (w 0x20c2140c24d078e 0xadc15a82530072 0xe1c08180ea85c3 0x4442f940eb8702) (w 0xdfe23685f286af 0x61408884e38bee 0x165424982010406 0x18a42fa420180ce)))))) (q (q (q (q (q (w 0x198e249874689f3 0x16e2345c7f3077d 0x11dc23986df86ae 0x1c1e12983868de7) (w 0x3aa385c3ab08bd 0x18c41bc470d84a6 0x1f660cf81d68e8f 0x1f3c07780c70202)) (q (w 0x200640083248fe7 0x17ea3a6c2190e99 0x15dc3a6882f88ca 0x14c40bc82050c6e) (w 0x178c04f84930fe6 0x1654088836d0bea 0x19e400480af0b72 0x18623a6c067017e))) (q (q (w 0xdbc417483980ce 0x133433786ff0bee 0x1d342d380d5029e 0x165404f84930222) (w 0x19c00480af0b72 0x1d2a1b7c5f51072 0xf2c15086370faa 0xda40c283c90a02)) (q (w 0x12c4314846d0bee 0x19c2ca849301aa 0x1bfe15d836d1072 0x1bfc2d3846d0fe5) (w 0x2fc03385fb0d7e 0x16e42f18037006a 0x24322836d015e 0x17cc15c824308ce)))) (q (q (q (w 0x19e4004803706de 0x1dac100436f8bea 0x1fcc1e485a70796 0x1afc10c846d06d2) (w 0x19c24784670bf6 0xdc01a80bf013e 0x80600480af0b72 0x20f41a582190ed5)) (q (w 0x1c642d346ff891e 0x2fc04f85f70fe6 0x1d362dc80670b2a 0x34606b80d10dc5) (w 0x1c4037839106ee 0x17e431d84b90176 0x139c27483d507a6 0x20f410c86ff065a))) (q (q (w 0xb6c2fd86bf0642 0x8042f9874d08ca 0xae4332824305ca 0x15b42f8836f0c8a) (w 0x2bc2ca85e30b72 0x27c0048027006e 0x35e03380bf0cf2 0x10ac41e82190e09)) (q (w 0x119421485fb0d7e 0xec438c83670bee 0x19c2ca85f1091e 0x24c0e242018bc6) (w 0x139425c866b0176 0x614280869509d2 0xd2c10c846d0bee 0x3542f1809f0926))))) (q (q (q (q (w 0x17ea049c0670b2a 0x8042f9809308ce 0x14c42f8809f0b4e 0x2fc192824300ce) (w 0x200c393806900d6 0x2fc416867901ae 0x35e0c284168127 0xf3437f84710b71)) (q (w 0x19c2ca846d0be6 0x18a4216867c8403 0x124c24785f90ab2 0xb9425484e285cb) (w 0x35441c836d0bf2 0xaca172c0670b2a 0x1d2c3ad82bb0636 0x123c1e683630e6a))) (q (q (w 0xa8c0a280448567 0xa2c15a803b0792 0x17dc1b482b30be6 0x15540a7810b0402) (w 0x136c33d855309a2 0x35441c836d0926 0x169c17280670b2a 0xa8e0498077011e)) (q (w 0x124c0a7804b0219 0x14f42a682b286df 0x17cc1b784cd0996 0x6140c385b908ea) (w 0x19c2ca80d51072 0x1dc04785a705ca 0xb9618d87fc8567 0x77c15982010bed)))) (q (q (q (w 0xa8c0e481cb03c2 0x23400485a701aa 0x124c03b8089011e 0x3042f180670b2a) (w 0x8062fd80930d7e 0xfca151c0930181 0x11841c4842b0cbe 0xf6417282b388c6)) (q (w 0x7840ef84a5043a 0x123c0ee85590546 0xcd41af85fb1072 0x198a1afc2fd0556) (w 0xd7c06080770de6 0x19c2ca809301aa 0x19742d382011072 0xda41e442018126))) (q (q (w 0x12f4125435f88da 0xa7c165424b8096 0x138415c82b5049a 0xec6144800886d3) (w 0xf26049865d0b4d 0x8021ecc113082d 0x12a42fc44a588d2 0x1fc417144a99072)) (q (w 0x134c1b744bd8632 0xe3c29a817d030e 0x10ac2588379060a 0x1fdc18f84ab0486) (w 0xd8c06a836d07d2 0x22425e80770bee 0x53a1b7c36d07d2 0x18741b744ab89a6))))))) (q (q (q (q (q (q (w 0x90414282010792 0xb943f884650fee 0x8041b683e90952 0x12941e4807702c6) (w 0xdbe23385f285cb 0x19c2ca820105ca 0x806044808d0012 0x302172c1850389)) (q (w 0x15b2100c0930402 0x108c3c843c98762 0xa2c1b583e90d7a 0x23407580890012) (w 0x19c12980930cba 0x108e10085f10ada 0x1d82252c0670b29 0x15b415b842307fa))) (q (q (w 0x80610085f104a6 0x94c2b6864b0ec1 0xc5e177831687fb 0x108e15b86610df9) (w 0x108c129824d0a49 0x12a602586e28847 0x444254815f029d 0x6142fb846d0be6)) (q (w 0x72c0f081df0306 0x14d426984df0392 0x94c2f880d506ee 0x19742d384930486) (w 0x9c03b84a50126 0xa8c04680890012 0xd8c38944a98712 0x6142f8821303fe)))) (q (q (q (w 0x17dc08880eb091a 0xbc42f9836b08f2 0xa2c1fc82db05e6 0xae415b831f04e6) (w 0x19c24981f90952 0x1294049865d0b4e 0x23404480090846 0x12a610085f50546)) (q (w 0x32c258c1730fcd 0x15641d48461088a 0x18ec26d81c903ba 0x17c406a836306ea) (w 0x17cc1b585f70e1a 0x12a42dc847508e2 0x169c03384930712 0x1dc25280930cba))) (q (q (w 0x23404480090846 0x12a610085f50546 0x12f60ee84630ab1 0x11c42fd883d0b71) (w 0x17cc1b185f708ca 0x1402265c5e3094a 0x17dc2dc85fb030a 0x132c236847508ce)) (q (w 0xde4271c4930bc6 0x136c26b863b0cde 0x17c412180d50392 0x124c1798791063e) (w 0x242118077094a 0x12f410085f50112 0x169c151808d0952 0x17ea292c0930cba))))) (q (q (q (q (w 0x11b423385f7085a 0x187613983be8a63 0x16e412181110d15 0x17ec1b1846b06f2) (w 0x17dc3f6842d0be2 0x192e2f984a506d6 0x3542f882530709 0xdaa32fc4a5019a)) (q (w 0x1e44386828b05b6 0x192c20946618ada 0xc7c16682db0bee 0x17e426583790486) (w 0x155431d852508ba 0x135c089866f09b6 0x124c03b865f0392 0x17c42d384a9097a))) (q (q (w 0x22400484230cc2 0x8042fa82a3011a 0x132e03380930cba 0x16e40c284e30609) (w 0x11b423a85310bee 0x19bc33085f10996 0x17e432f81c909ae 0x12a425e852508ba)) (q (w 0x19742d380670926 0x2421180770126 0x17d4151808d0112 0x14c0a743058402) (w 0x192c23885b90222 0x26c22884530712 0x18ec2aa84b50ace 0x136c26e867b09a2)))) (q (q (q (w 0x124c24780d50392 0x78c1938077094a 0x169c211832d0bf2 0xa2c2f980930cba) (w 0x23404480090572 0x17d415183050636 0xe2432f40538402 0x137c31581c908a6)) (q (w 0x4441df85430a7e 0xd841b584710b72 0x17cc02985f10e1a 0xae40f182730516) (w 0xcb4193831b0bf2 0x124c2478423060a 0x24c32e85a700ce 0x1dc10085f5094a))) (q (q (w 0xa8c04680890012 0x806049836900a7 0xd8c0c2874703fd 0x182430986fb0432) (w 0x10b439442a38c2e 0x135c34185fb0bee 0x124c24781e30392 0xa8e1518602860b)) (q (w 0x864088818503fd 0x165c30285fd0c02 0x135c31d866f06ee 0x7741c481c909b6) (w 0xa8e151846108ba 0xda623081dd0dcd 0x19c24983050545 0x90c33285b905f6)))))) (q (q (q (q (q (w 0x2341e480770402 0x11bc23b84730112 0xae415a831b08d2 0x806049805309c2) (w 0x12c02c817f0dc5 0x13cc0ff815f02c2 0x14d426984af029e 0x4441b1821906f2)) (q (w 0x16ac2d085af0b62 0x124c100858f0b52 0x1974044808d0792 0x11a4013824308de) (w 0x24c033847308ee 0x167202cc2b900a6 0xd8c0c2884706d2 0x3542cc859b0b3e))) (q (q (w 0x16ea100c0670be2 0x169c100859101aa 0x1dc12082fb00b2 0x1974044808d0792) (w 0x11bc23b806708e6 0xc6c126824308d2 0x138415a829f0572 0x234004809300a6)) (q (w 0x22404683b10112 0x14e04980c100a6 0x166138826b0645 0x172c033804f0b29) (w 0x1cdc3e7405380a6 0xea049c46f0686 0xc820a2c13b028a 0x1c04842018666)))) (q (q (q (w 0x1e8406042a38006 0xc1623485fa85f7 0xd0e029884f0cb5 0xda602984690cb5) (w 0xec6029846f0cb5 0x1cd41e4c7630779 0x7fc27385530aaa 0x14c3888493091e)) (q (w 0x129408883431072 0xec42fb4423879a 0x11cc2f98423030a 0xda42fd80530cb6) (w 0x11433b43698b4e 0x196c33a8067024e 0x33440843b180a6 0x134c257814f03fe))) (q (q (w 0x754045883e8847 0x1b6423f44a983b2 0xca42168451097b 0x123c0ee81ef0bf2) (w 0x17e2265c0530bae 0xe24215842d08be 0x155c2bf83f308fe 0x17ec1e684cb0846)) (q (w 0x11a437985f30bee 0xd0c1b4847308de 0x14c32d8493091e 0x196c4208839094a) (w 0x17c21a1c5f500a6 0x8642dc436981aa 0x196c23485fb08ee 0xe741c144e180a6))))) (q (q (q (q (w 0x33406a85590be2 0xd0c04081cb038e 0x11bc239836b0bae 0x13840ff84e50cd6) (w 0x1bcc24984770b72 0x138e029865b094a 0x117c23182f70661 0x14c388839d0fae)) (q (w 0x3340a745258686 0xe24201838302ba 0xca423f844d0796 0x18ac27384d1085a) (w 0x14c631b857709ca 0x17e4292c1ef0a49 0x175c1a1848f0a62 0xdac23485fb0bee))) (q (q (w 0x13840ff846f08e6 0x1bcc24984770b72 0x169c029865b094a 0xe243ed458f89c6) (w 0x10ac21683730bf2 0xd8c20c84150612 0x138c2d3858f0be2 0x139c272863b0aba)) (q (w 0x11dc2dc849303fe 0x17cc25286f30bae 0x17ec23785f708e6 0x1384029865b08d2) (w 0x31407f86f48613 0x75404580ef018e 0xf2c35a44e383ae 0x7b411a84cb03de)))) (q (q (q (w 0x17ec1a1806709c6 0x169c0bc84e108d2 0x11dc2dc8309030a 0x14c32d846f0bee) (w 0x27401086e280cf 0x1b84275807f0172 0x15c42b484b70d06 0x132c22883d307aa)) (q (w 0x5fc0c485f303ba 0x10b418481850b4e 0x14c410180a50652 0x17ec239836b00ce) (w 0x175c23785f708d2 0x1294379848f0686 0x11dc2dc84e10926 0x100a04ec0530cb6))) (q (q (w 0x13b41d88173028a 0xa2415a82b9058a 0x75404580870012 0x14c4364809d03ae) (w 0xd0c249848f0bf2 0x129437985d70e22 0xdac23485fb0be6 0x169c0bc84e108e6)) (q (w 0x11dc2dc8309030a 0x14c32d846f0bee 0x169c033852500ce 0x11dc2dc8309030a) (w 0x11bc239836b0bee 0x972029c0530cb6 0x19e15a82b9058e 0x1faa04ec73303ad))))))))) (q (q (q (q (q (q (q (q (w 0x9ac12e40b98d76 0xc261e6847e828b 0x76a1a1c26904b9 0x1b8a1d8c15b0416) (w 0x2ea01ec03d007e 0x105201fc0a300de 0xe9c20040a386c6 0x12961c383aa891f)) (q (w 0x169a25bc2bf07ed 0x1c9424a436986d2 0x45c25084c68997 0x131e0b68686822f) (w 0x672270c1390251 0x32a0cec21108e2 0x38c0ad45258e2a 0x15c6372844e8a63))) (q (q (w 0xe2c24884bd089d 0x8240aa44bd879a 0x164605580c08b1f 0x9622cbc20f02b5) (w 0xb5433842598f6e 0x166e10580c08b33 0x5622cec3e11089 0x16e2082c1050202)) (q (w 0x1654116859f8d1a 0x18de36082b48b63 0x7bc35a83330502 0x39412d81510202) (w 0x4ec134808f03b6 0xcce0f480ca8503 0xc8405685b10502 0x76c080806b064a)))) (q (q (q (w 0xa06047800900d2 0xa04325c23502ad 0x55c2d842818b62 0xa061408235006a) (w 0xeb22d8c2b500e5 0xa0432e465b80b2 0x197e02785b28503 0xc06080930169)) (q (w 0x24e1408005011e 0x55a140c23502b1 0x8ac2d3466182d2 0x24e2dc80930457) (w 0xec2331c2790559 0x2ac38043b181c6 0x20a438080088ccb 0x24c10780930242))) (q (q (w 0x1cdc0ed420f8c96 0x1974057820b0012 0x82e0478591011e 0x192e2ca822f0b4d) (w 0x802338c20f03de 0x80611d823f05c6 0x19d600480af0cb9 0x164e2c9822f0b49)) (q (w 0x83c04986750c95 0x20a2332c0930cca 0x1cac2e846758166 0x24c33a86648cef) (w 0x147c2ae84168ceb 0x27c0ed833902f2 0xbbc19188290036 0x1424982cd05c6))))) (q (q (q (q (w 0xf2c36d41db811a 0x82c193814708a2 0x1afc02181db0ede 0x10b433a82010bc6) (w 0x7a423880cb0bee 0x17e42fd864b03da 0x83c04981dd0922 0xc11882350ce2)) (q (w 0x76e332808d000a 0x76a105c2f506a1 0x2002049c09308d6 0x12442b241db88e2) (w 0x1dc228fc3290926 0x1940ce45658926 0xd8c2d446658422 0x19d6073815a8ce3))) (q (q (w 0x14ea0c8c1910421 0x14ee2488279057e 0x11d4238836b0705 0x19f600b81588cf7) (w 0x1184345c2710f01 0x8f43c146c988be 0x1b66364844705ee 0xfca36dc23f0591)) (q (w 0x141415646e18716 0x88c11b4505861e 0x1b9e1ce84028dcb 0xcea379c13902ad) (w 0xf342c046f584f2 0x9c41d745818932 0xeea37ec45b0212 0xe941c146ff8222)))) (q (q (q (w 0x8c01086388e0b 0x1c460f787e68047 0x752350c6a10bf5 0x18f42c4471383de) (w 0xb54407463d86c6 0x1c9624382288e33 0x17e2393c26f075d 0x1b40cf47298652)) (q (w 0x55a210c1b30842 0x1cae13783ab07fe 0x1ac0ab80350169 0x1d1e39485d680d7) (w 0x1a40eb874b83de 0x55c1908035016a 0x1ae0358327017e 0x8f436082b504b5))) (q (q (w 0xc84191842705c6 0xdc3cb87290bae 0x38c03480b50d6e 0x2fc0ec81d701ca) (w 0x1ac11a8171064e 0x752035c1f90456 0x83c3a5425b8366 0x19e407181d9041f)) (q (w 0x1ae115806b017e 0xd1a171c66908fd 0x1d641ba461d8c3a 0x7f4166861c8cd3) (w 0xd241b184150826 0x17ec2fb82190902 0x124429e81130d06 0xd8c296837483fb)))))) (q (q (q (q (q (w 0x17cc2fb85f103fa 0x10ac234846f08e6 0x1d1c3d683890f2e 0x33407283270456) (w 0x7f6115806b0cba 0x7640ea80870d6d 0x19743a3879703fa 0xc9c11581f900d6)) (q (w 0x8ac32e874703de 0x129c11441fd80d6 0x131c11b44818466 0x6cc0cf843b0902) (w 0x1c5411b443b83a2 0x17ea240c68502d2 0x12442fb85e30b32 0x120421585d70926))) (q (q (w 0x21c0fc843b03aa 0x19743a387970182 0x7f4115820f00d6 0x1a1c11b41fd864e) (w 0x36c0fe8443090e 0x304043843b03aa 0x19743a3879703f2 0xc9c115806b041e)) (q (w 0x5a4113823680d7 0x8b4035859483fb 0x117c17b80b880d7 0x75205cc4630d9e) (w 0x1062107c823040e 0x120616a8809100e 0x41c253c10302b1 0x1876346865c8a5b)))) (q (q (q (w 0x1a160a2872b056d 0x1a1e11d828d0c3d 0x223a5c3a90d9d 0x1d1a2c8c5910d1e) (w 0x32a3a6c32708c6 0x8fc198475982e6 0xb7e18c82de8ec3 0x1cd23b1c3290bad)) (q (w 0xb1c24747358932 0x13ae24b84ea858f 0x2022397c4990e5d 0x9b43e1476b86b2) (w 0x1dc61ad87c08edf 0x162a3c0c0050fa1 0xc170458b86b6 0x1d2e062874a85c3))) (q (q (w 0x1d4a320c49b0c81 0xd6434e4753892e 0x14161ae85048d3b 0xaca3c1c35d0f31) (w 0x8b421142b38932 0x1e661ac880a8847 0x76a3e0c32f0fed 0x126c29c41db88ee)) (q (w 0x14a61ad85288a73 0x1e9a38cc3590e31 0x1c5c342435d86ba 0x13fe1ac84fe8d0b) (w 0xde01b833f0519 0x54a19fc45b0805 0x94c41844e189c2 0x1f0e0dc80ca8f4f))))) (q (q (q (q (w 0x894201852d0195 0xdd23e8c7150912 0xc35547db86c6 0xdf441d46ab8182) (w 0x8b42ca47eb8036 0x7a411282368fe3 0x1ae43fec0cb0fef 0x197419887969003)) (q (w 0x8ec11f8035075a 0x200e09d83e70252 0xcca403c1e9046d 0x8ec1f3480983da) (w 0x203e06d80ca9017 0x4a40ab482d82b2 0x20e61238376905f 0x5623a8c0870ea1))) (q (q (w 0x19e40604847819a 0x11843b082c88cf3 0x200c35a84070f7e 0x32c3e881b90d9e) (w 0x1ae40fc81cf046e 0x494115815901ca 0x75a092c1570236 0x202406582370362)) (q (w 0x197408d81250ec3 0x49611586b902ae 0x4ec38a87cb0d69 0x56407286b902ae) (w 0x8ac09282fa8fa3 0x1d82092c22d0b2a 0x1ca17dc22b017e 0x24c0eb800900da)))) (q (q (q (w 0x1ae43e882fa9007 0x4963f881250456 0x3ba17dc4651045 0x83c424c19f000a) (w 0xe4033484b8362 0x1d843a8808f0012 0x3943e886b902ae 0x1f44114815901c6)) (q (w 0x32c11b82250462 0x1fc435c87d11012 0x19e11581f9024a 0x1812092c42506d5) (w 0xeb23b0c5d5048e 0x39436447d19016 0xabc343825c9017 0x213e01c849e909b))) (q (q (w 0x202c35c87150f85 0x16540f787cb02b2 0x21461158067045a 0x22429c80b03b1) (w 0x1a40718157006a 0x215604981d703b2 0x1a9a42bc3c70519 0x1edc1d746a78926)) (q (w 0x1d4406543af8706 0x18141c586168f6f 0x18d6248863490b3 0x2b42eb87990bc5) (w 0x145c2fb80c110aa 0x7742998197010e 0xe431a83770012 0xadc15a81570486))))))) (q (q (q (q (q (q (w 0x18a42f882bf0b96 0x334428806b0bf2 0x8ac0ac80e501c6 0x216e03385f50576) (w 0x972033c0670be9 0xd415c861f0cba 0xf1c343485d8072 0x215424f80ad04ba)) (q (w 0x217400480870182 0x56407180e502ae 0xf1c15746878456 0x2154056849f0d0e) (w 0x217400480870182 0x56407280e302ae 0x1c40146878456 0xb3c27d4803810e))) (q (q (w 0x12fc2fb8001061e 0x2540cb85090a2e 0x1a9c0ee8533057a 0x175c123863506ee) (w 0x17e431485f10b96 0x8ac03584930922 0x334428880300aa 0x8ac0ac80e501c6)) (q (w 0x6343806710b6 0x15604788550cb9 0xc3c22682e90d11 0x145c2b3849d097e) (w 0xaf403d807f012a 0x1a9c31a85330c42 0x2412380270d5e 0x124431485f10b96)))) (q (q (q (w 0x216c066806b0926 0x394428800100ce 0x8ac0ac80e30d0e 0x8aa000c8510bf2) (w 0x165400085d700aa 0x1242504001845a 0x19e14b839880ab 0x5da03dc39d08bd)) (q (w 0x1f6203fc0c70192 0x3fc07780050116 0x38c00440959046 0x8b63db81978952) (w 0x8ac0b4816d046a 0x18a214bc7f10002 0x33413486a70f5a 0x175c27a86850be2))) (q (q (w 0x1974354815b00ee 0x191412180390182 0xafc2e582b7056a 0x8ac03582970006) (w 0x172a134c2bb0fe2 0x6cc0eb4297857e 0x63c1b542bd88be 0xe6626a836a859f)) (q (w 0x75225fc18f03a9 0x13d60c7843f1016 0x12441fb88370aa1 0x9a4000815d00d6) (w 0x1ac24886c489f7 0x14ce134800102ba 0xe1a2a8c1e9098d 0x1544115425984b2))))) (q (q (q (q (w 0x127a2a8c7f10002 0x272145c0030516 0xde204ec1970f42 0x18ec1fa82ad0766) (w 0xc4c28a85530a0e 0x56c06080cd00ee 0x1ac24984910162 0x9a43f8800102ba)) (q (w 0xa9c02243b3848e 0x17ca153c03b068e 0xa2415343b38766 0x202c1d9871f0b96) (w 0x1c354815b0be2 0x5b40b480cb09ea 0x175c23983e90aa2 0x1fc411580b10cba))) (q (q (w 0x18dc12c42a78002 0x117c13883ab0662 0xe40ea843b0f2e 0x11cc1b582a702a2) (w 0x1974003800303f2 0x5a406584f50182 0x4058855102da 0x17e411587f107d2)) (q (w 0x5a40b68551045a 0x8b611580010fe2 0x17dc2f1876b0bad 0x1afc1c487dc854f) (w 0xb542a9856507ee 0x178c2eb85150152 0x1ac24885f7054e 0x1dc116826902ba)))) (q (q (q (w 0x8ac1f484f5011e 0x1fc40b681690196 0x8b62fc85510002 0x17e440581b30195) (w 0x5b411681d903ae 0x4115855102d2 0x1ac2116c3e90fe2 0x18842fd837508ce)) (q (w 0xfdc27d854d085a 0x12442fb86290be2 0x1124134800102ba 0x75c066818f045a) (w 0x8ac0f481ad03b2 0x5b40b480cb0fe2 0x17da1d9c7f10002 0xdd41b0840f0852))) (q (q (w 0x188411581d1019a 0x15342878311059a 0x1ac24983b300ee 0x17c411684fb0856) (w 0x18a411587f101ca 0x1fc4072822d0892 0x18a41fb443b8456 0x9a40ae84910876)) (q (w 0x4072822d0892 0x23c2eb822b0fe2 0x178221dc22b0766 0x174227ac5df085a) (w 0x1804123815b10ba 0x21740ad45518012 0x154421680090ec2 0x1ac24984f50626)))))) (q (q (q (q (q (w 0x22c04380770fe2 0x10ec11583b3011e 0x1534287822d09f6 0x9a4000815d07ee) (w 0x11a415344938922 0x1dc035818f0926 0x153428783b3011e 0x9a4000815d07ee)) (q (w 0x14cc0ee81d50922 0x32c21d822b045a 0x43f8816d02d2 0x135416780ca80d7) (w 0xfa403583af032e 0x5a41d980870892 0x75400087f102da 0x8ac116853303ba))) (q (q (w 0xe2c2f8406b8876 0xdaa035c22d00d6 0x32c26a81e9097e 0x10ec03583af0012) (w 0x21c045816902da 0xfa411684490766 0x1ae3f880010456 0x17d20cbc6c10661)) (q (w 0x43f8817100d6 0x56427682b68003 0x8ae10f80ca80d7 0x5cc388422d8442) (w 0xb3e0ba872084d3 0x11fa1d9c2bb0e69 0x12441e683630cd2 0xf5e16183d68877)))) (q (q (q (w 0x124e3f480ff0f89 0x32a021c043028d 0x5a43f344bf8316 0x1844216860c89ab) (w 0x13ee06d822c89eb 0xe2c20a86d307e5 0x1d6a287c49106c6 0x5b411b440f881e)) (q (w 0xe2c227453383ea 0x159600d82b68aa3 0x2ec03780710079 0x1ba439a403d817a) (w 0x12fc0eb406f8e5e 0x15c205dc01701be 0xca43b540bd8922 0x110417a846081bf))) (q (q (w 0x9bc136846285eb 0x6540c5844684db 0x84403181d684df 0xe2c21d40638326) (w 0xb543c1443b885a 0x177e06d81588ae3 0x7522f0c7d10d9d 0x38425f463581ca)) (q (w 0x13aa31bc1d703b2 0x1eb224bc4970af2 0x15e61d484eb903e 0x19a622f881d08c5) (w 0x71a343c1f5074a 0xb8c20a4689830a 0x1a9e1fd845e85c7 0x53c08882b50cbd))))) (q (q (q (q (w 0xdd41b185f68cbf 0x61405482048d5f 0x1abc2dd86010222 0x1334267866f0a5e) (w 0xdd2357c22f0cbe 0x41b1865f0c4a 0x1abc2d085af0b52 0x13c15a85cc8cbf)) (q (w 0x197e32f85a701aa 0xdd2357c18d03a9 0xd8c08880d50c4e 0x17ac2db85e50b4a) (w 0x173a2c9c65f0b26 0x164e2c9804f056a 0x1652313c0750375 0x1fd435745938b26))) (q (q (w 0x15c232fc0050196 0x1cc4254457186c6 0x164c32f80b50012 0x11a4233846502ba) (w 0xa6c1ce83ff0712 0x1dcc0b9845f074e 0x11ac11b848d08c2 0x23c19844a98d22)) (q (w 0x189a32fc7f30b27 0x1c065865f0342 0xe9c1ce84a90006 0x123417a845f08c2) (w 0x8dc0b9846b08ca 0x8dc35386910ee6 0x12a61ce87cc85eb 0x156e20a855b029d)))) (q (q (q (w 0x1dcc17a84430195 0x1f2217ac23702e6 0x1fe417a46278712 0x117c24584f08cbf) (w 0xbd632f82f50752 0x178a245c0810d29 0x168232fc5cb04f2 0x117a34ac001045e)) (q (w 0x8d420146a7890e 0x1bfc38e81c48d8b 0x614117836301aa 0xa4c17485368da7) (w 0x105412f80fb0736 0xdd41bc83bf0832 0xd8c08886d3029e 0x136c2aa863b09a2))) (q (q (w 0x6140e284d70226 0xbd21cdc22f01aa 0x3c40ac45378f36 0x13da38ec0050dd3) (w 0x30227bc0810152 0x1ba4001867d016a 0x11ac23485950e3a 0x7d40f78403073a)) (q (w 0x121429b817305ea 0x10e09580428dd3 0x1762095c4f70b71 0x13de2ed85b50736) (w 0x179c2db839b0bc9 0x1c22095c4f70256 0x16bc30084f781aa 0x1a5427b85a68b5f)))))))) (q (q (q (q (q (q (q (w 0x71c34982048b6b 0x16a42f281850152 0x1a542d785b50b76 0xc7c03b82430b5f) (w 0x17f409581110642 0x4ae2dd85a90c02 0x16d62d081110b55 0x13de34a85af09ee)) (q (w 0xae418f803704a9 0x13dc03b8320806f 0x1c01b824304ba 0x52416480430006) (w 0x4ac14f835105e2 0x116c14f835105e2 0x1efc2038389073a 0x11ac23384690806))) (q (q (w 0x77422483e90692 0x11940b982f503de 0x1ba42428537044e 0x123422b8402806f) (w 0x14dc0b98227006e 0x169a01bc2f5090a 0x17c42fb85f30da6 0xdac3e6812b8b72)) (q (w 0x956199859503ba 0x7b408083830255 0x7741b5859504aa 0x95600082e48203) (w 0x90c2e5865f0559 0x3c4164c3810fda 0x14c19387470e7e 0xb2602982c885cb)))) (q (q (q (w 0x175a178c003105d 0xe0416482430f32 0x145c17282f101e2 0x95426d84dd0a0e) (w 0x17cc2fb85e30b4e 0x4140ac80cd0b72 0x7741b581011012 0xbc407841018796)) (q (w 0x102415d81008593 0xdc36283e1046a 0x1194234846b08ce 0xb9624484028203) (w 0x3540a7862304a9 0x16e42f985f10222 0x1f1c34a85f70b4e 0xb9411b412b8256))) (q (q (w 0x112c1ba42e58202 0x133c268852f0b12 0xd8c06a812b029e 0x17dc2d380530be2) (w 0x17cc08880010bf2 0xdac0a487cd0b72 0x119c23580370b2a 0x5c40ba815d08ca)) (q (w 0x37c2eb412b85ca 0x5e40eb8077011e 0x133c3378513040a 0x175a06fc001099a) (w 0x23c1b1874d0902 0x7640bc85f100ee 0x53c06681d50706 0x408880a901be))))) (q (q (q (q (w 0x16e42f985f90b2a 0x4ac02985f70bc6 0xdac234846b006e 0x574080846508ce) (w 0x125206fc2e502e2 0x12642c441018956 0x43b3412b8002 0xbc602785ca85cb)) (q (w 0x152a06bc2d501ad 0xcea17ac499057e 0x18fc22743338cda 0x55c08583bc86a3) (w 0x112e20688228703 0xeea12bc0e704ad 0xa24413445b8aaa 0x1226000862e890b))) (q (q (w 0x1b3a06ec0dd0e09 0x4aa255c6e70276 0x125227bc3cd08b6 0x5ac0654537902e) (w 0x16be1c8837482d7 0xaba2ecc3270b19 0x20c400185db8036 0x3340e5462382b6)) (q (w 0x120c1db833a8c7f 0x19b60668152876f 0x10fc362c1f308c1 0x1ba61a487848da7) (w 0x1c160d881af0d21 0x10e2384c10b0cd9 0x211c12a471d85d2 0x1c6e000871a8e3f)))) (q (q (q (w 0x128a390c18505c9 0x110c3624217842e 0x408884ca8d8b 0x105438e84188997) (w 0x10241f187d28e3b 0x4440ff43e3880e 0x1d861b184f68e9b 0x1d9e36481b30db1)) (q (w 0x11823b9c3630831 0x1f7422183ab04e2 0x15262a483da8f07 0xd8c2c2853d077d) (w 0x6c40da81d48f0b 0x1f1e06d88228f8b 0x1de205cc0b90805 0x1f260f7839d02e2))) (q (q (w 0x16523e6c1190d9d 0x574066814b02b2 0x1f46091874a8297 0x4f60a1813d0dcd) (w 0x118a3e9c4990be9 0x12fc3bc47d9873a 0x1f9e0818822897f 0x118237dc6fb0c11)) (q (w 0x197c2f9426f84de 0x1fc606681008fd3 0xb5e19d82d70671 0x1062401c0d51071) (w 0x1b3a40bc18505aa 0x117a413c4030286 0x50c201482f887e 0x20e606a87da906f)))))) (q (q (q (q (q (w 0x170a428c0cd04a9 0x15462dd85bf0aa2 0x208a42ac173046d 0xfb4226485b8f8a) (w 0x21762c3862b0af6 0x20de0b98837046d 0xd1a42fc8050645 0xaf4275486184e6)) (q (w 0x1d4c306486383de 0x94c42f48658c22 0x1714088860a90bf 0x1eec242867290cf) (w 0x201432487270f22 0x12161d782530fda 0x182437d87610c1d 0x170c30b86130c06))) (q (q (w 0x1f3c2b287f28c93 0x7bc13484be8acb 0x31c070820e897f 0x19ce0f68175046e) (w 0x15e60f680c70af1 0x215237dc103041d 0xfec06f4761844e 0x89440381b3091a)) (q (w 0x1e461c5880c87f7 0x7543bc80ff046d 0x1fce129864c8f77 0x3140ba83a10d9d) (w 0x21562bc84be900b 0x1d3e00c831b0e9d 0x5da3f8c1110fe1 0xe743d641418282)))) (q (q (q (w 0x1fc0dc87ca90d3 0x21b636c882290d7 0x21263bc88491045 0x183430384f50145) (w 0x17f4216830890df 0xc262ff86050c02 0x1bda2bdc3cd0af5 0xc6c19845fd818a)) (q (w 0xe7c43186f785ee 0x21a41ce807b1032 0x21ac22f487186d6 0x10b4320487389d6) (w 0x23c3c0867890eb 0x1cdc18b873e8cf3 0x215423a8870862f 0x834060473783de))) (q (q (w 0x1e0625886368e7f 0x812101c0010405 0x40ff42058002 0x1406000850083ff) (w 0xaf2331c35b0cc5 0x31c34342bd83d6 0x1f261d487c88d0f 0x15e2370c49b0dc1)) (q (w 0x41994579806e 0x1da600087688667 0x13aa29bc0010a6d 0x43cf44eb83de) (w 0x1a2600086888f3f 0x1d3237ac35b0de9 0xd64240474d8002 0x120624c854a86b3))))) (q (q (q (q (w 0x1b6a16bc35b05ad 0x1cfc0eb435b847a 0x183c43785fe8a97 0x1cfe1f084068db7) (w 0x2156112807f100d 0x196c06381ed0fcd 0x196e232846b01be 0xc8a3f3c08f07f9)) (q (w 0xfec27682010416 0x1d840ec87b70196 0x19cc234808f03ae 0x17ca100c0df08ca) (w 0xe5423f420b879a 0x18ac341834d089a 0x161c2c2849703ca 0x10b400082190ea6))) (q (q (w 0x13fc2a983b2872b 0x1afc29c85770afa 0x17cc17884770bc6 0x17ec0a4861908ea) (w 0x17dc1ca85b90bf2 0x17e42eb87290bf6 0x79c1eb43b38bea 0xfcc1fb8437086a)) (q (w 0x178a1ebc44d08a6 0x1254257883d08de 0x16e41bf83fb8002 0x17ec1d9843788e2) (w 0xa9c16a87a28767 0x175c03b84770bc6 0x17dc23a85f306c6 0x77416a858288a7)))) (q (q (q (w 0x114c23b854b0bc6 0x175c23a85f306c6 0x7fa229c5f10bee 0x1de41c881790262) (w 0xd34226847f0df2 0x7740f284af069e 0x125424b85670aee 0x410c84890ea6)) (q (w 0x5242f884530b72 0x4c62fd85f7085a 0xd3634d81130f39 0xa9c0ee80770f01) (w 0xd342b4851108a2 0x17cc2f186bf05aa 0x10b42eb847508ee 0x1b3a1a7c5fb0bee))) (q (q (w 0x108c1c4815d106e 0x12542b381dd089a 0x17cc088862f0ea6 0xe4600085fb085a) (w 0xe4423985990bc5 0x4c41a785b90432 0x17ec2fb842d0bae 0xecc2eb87290bf2)) (q (w 0x30a098c5fb086e 0x119c27785f307a2 0xb0c0f281e7085e 0xfdc406844d0582) (w 0x154c2c3862b07e6 0x1ed408041e58b12 0x119c2f9836b0222 0x40f283890c52))))))) (q (q (q (q (q (w 0x17d430c846b0b72 0x17dc39485f90292 0x20343238204869f 0xa9c1c480a900ee) (w 0x144c23480df0bc6 0x44424a8587095e 0x17cc23585b90002 0x1ca42fc834f08ce)) (q (w 0x4c423281310bae 0xeec0a683748263 0x1b0427f414d86c6 0x197c23083270662) (w 0xb5423e83370856 0xe8c23b85e30d7e 0x18bc341814d0be2 0x153c28d86210d86))) (q (q (w 0x18641c483f30a9a 0x1cdc2fa8873079a 0x17dc2fd85d703de 0x17d21a7c5f30292) (w 0x5e430c84e310e2 0x44424a84cb0846 0xd3c2dc80010432 0x5242fd813103de)) (q (w 0xb543c6434f8be6 0x17dc23985e30d7e 0xd3c23a85b90002 0x43f8434f8bae) (w 0x17cc23585b91046 0x17d430c885503de 0x524098834f006e 0x17ea098c34f08ce)))) (q (q (q (w 0xd3e2f985b907f6 0x1194098847108da 0x53431741318262 0x1b842a686210d86) (w 0x1e7c2f1414d879a 0x17ec35f84968723 0x13aa1d9c5f90bee 0x20321fdc0c7020e)) (q (w 0x1652217c7630c52 0x2044171443782da 0x10b41e68363019a 0x15ac31642e38876) (w 0x4c421b443b8dc2 0x4c42ef8594886f 0x7441084437886e 0x1e842cd81d2889b))) (q (q (w 0x11320e9c1510242 0x56c0718591017e 0x42dc823503a6 0x1204216885c83a7) (w 0x17dc2fd85f50be6 0x1d1c35f815d03a6 0x113600085b883a7 0x1b74226842f10c9)) (q (w 0x201c11b81dd0196 0x4c42ca843703a6 0x10ea0e9c5f90e8e 0x17cc2f883cd085a) (w 0x5742fd85f70bea 0x10ee2fc82370e8e 0x1d4c228c0011081 0x1d1c0ee85fb0bee))))) (q (q (q (q (w 0x74e0e9843b0bf2 0x74c21dc0e5075d 0x4c42ca843706d6 0x17d443a85f083a7) (w 0x1d1c22685fb0bee 0x16e2229c4750bf2 0x138e000847d88ea 0x1aa2229c45303a5)) (q (w 0x3941d784ff878a 0x4c42ca81d308a6 0xe542dc41d3886e 0x8b42fd85f70bea) (w 0x83a1cac5f90e8e 0xe52107c0e50f8a 0x32a0e9c1d3086e 0x7a41cac6b51086))) (q (q (w 0x1654167869102e2 0x165221bc13103a6 0x4c421b84538d32 0x1ae4116443783a6) (w 0x10dc09885950a73 0x153e2f086b48a97 0x16541e1c3c302ad 0x1ad40a1854f0262)) (q (w 0x8c42a586f90466 0x165410781d3086e 0x74e21b82310262 0x15342b3862907ad) (w 0x113431785fb0bea 0x5740e984710e8e 0x10940ea420f8bf2 0x5b4107843b01ca)))) (q (w 0x4c40e98595046a 0x17e421785f4841f 0x10de0ee85b90002 0x74c1078471046e) (w 0xa97 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,516155),(14,7933032288087505436807),(17,378344153630998537),(27,16980582641),(30,10478164998020776804358),(31,1279072877815496723),(33,4787228084062333391904306187575434),(41,95),(42,222656406372358),(44,128107534688406),(49,6936818046012461760659),(51,36271648864101102147436584),(53,9150634513636217192623),(55,37783101309053563100954672),(57,8486470663288824971398),(61,1121530463808970936),(63,131953543487662),(73,14429921343),(74,599232499111769452597506089134),(78,101167352111242),(81,13651113095330943262770),(92,76171514199765411257778348),(93,6899911046515666509959),(94,299616552599050415966396022834),(97,222104838832168),(104,31131758528153741401669642),(107,111829918476942290041921591),(110,1121523315976298665),(111,16980517096),(117,8523413684433464967302),(128,38689094494803559316799526),(130,12416573609),(134,32340684347767820887670790),(137,3416435),(139,17531121683048928624328710),(146,15705333939),(149,1909594969065898043),(152,963870934161932335),(154,124523344187269095199424524),(158,1121528813870096557),(160,1080994214576505000),(162,1049465171377447046),(165,401447),(166,174245343505410955010752155527266842312751),(181,1085466478122492072),(200,6936818044362321772691),(203,1080983221943541960),(204,851282596369686674),(206,56826413423925238221193362),(214,1040432681274695830),(233,76171477310770967793893470),(237,968382784086392978),(242,42039431814743482188205697346449162288),(254,139100570378413),(255,1414163272303001642),(256,76473708761180373456978103),(257,1414163272302936090),(258,1414162721943142426),(261,128651249983597),(263,623996742056048791876025712734),(267,1747430194484248616),(277,103916399591592),(278,12685107368),(284,220457719136328),(293,25995004526041467670028335),(296,1121523315976626377),(298,11437499272096421175334),(299,1040455772629491847),(300,8523413693231168536710),(301,1103483076057931942),(306,130567825837508035028238344),(308,1121528810917257389),(310,136903225057464),(311,623997043402050974995499638963),(314,27506161805062804009533446),(317,127007620407462),(320,12416573606),(323,129207314809039),(325,1058472370632253579),(328,1630361895557636173),(331,13825351761),(333,121510599155912),(334,9298244509318241714379),(337,117659959222411),(338,1085489020191482032),(339,12618662937388286410774),(343,1053962173465280650),(345,616559428347343398083389521968),(350,1121523862846480534),(355,1121528814205788361),(356,4746653355894328173782950527434919),(359,132503769112745),(363,856689267197407851383156326406),(367,119861331779735),(368,7933036814229268979851),(369,250478230740672239911120848435332671594556),(370,4722789854223926706202),(376,1687599),(378,37783101309054662545489968),(381,9334890271995076182182),(383,130304208887976),(386,1794172),(388,63143441566239147381290725659529494588),(389,3039591),(395,118211392888967),(409,232760536037143348928926007322),(415,9187564045974489211056),(417,1035947225669755014),(422,69288605738238080202272175032671887442),(423,76171292807286036825358383),(424,38690090862208708990451768),(425,16913244378),(426,113812742299787),(427,128646820257835),(428,34760233285634986286137366),(429,14295900366),(430,284758853980834210783664201807),(431,1062978720112394410),(434,9187573052624927908041),(436,126456051392551),(439,2072682),(445,8892380109250009637039),(447,1990762),(448,13356235439114648641610),(456,7708172398803540440944192760037435),(457,8486331036855090684078),(458,74962293182677418989969576),(459,1085495617328111782),(460,1089995916138823819),(461,2434173912501107104681488659439663),(463,9298244509318174679241),(471,9150666051479267508390),(472,6899906538516851638407),(473,76171477310773160843919420),(475,517286689427102108695301729244003095109658),(481,130307899916463),(484,13356375013869390274602),(491,7627097173532180577970737516314672),(492,1878064824006098994),(497,9187564032779745624237),(509,9298280542510018601129),(510,127008023109782),(514,8892375592454766067885),(519,896306371691534365523446489162),(528,134704335896755),(529,1072111691360620170398830813226),(535,5030607098805939800928586035609656),(539,614090803521191640594096586846),(541,74962256293718160435437736),(549,6863017558368784269427),(550,1523775),(552,1794111),(553,132506654793774),(557,1914089222441812010),(574,1925178),(576,37783101309054662612598832),(578,5030636817228700979763500968902807),(580,227057741840443),(581,26296350451649647636430874),(583,1121528814205796553),(585,73450729886136926427553966),(586,237503102304318),(587,37783396492988639789695036),(590,213856219643910),(591,1035945575932575878),(592,222652312666118),(593,213308745809960),(594,72544146377539579370864806),(595,128104917229737),(596,75264524642109965081100456),(597,623997044324487282614945054891),(598,12654745688531666354198),(599,3547451),(600,132503702012077),(602,3514649),(603,13577380161131920351280),(604,3514653),(605,218256548134952),(606,2535600817008984079946625629782072),(607,75264524637584925044097192),(608,102816082608267),(609,3186983),(610,17531343052985563827470346),(611,12081045679),(612,218258695880776),(613,38689574254271261716135983),(616,3481903),(617,3547439),(618,102816686661805),(620,1914089222441615402),(623,3547447),(624,70729134154481968390389898),(625,1925183),(629,9298280542513306984628),(630,136355079839911),(631,222656742391880),(632,132506990739625),(633,11585118287070851620890),(634,9298249016208954138736),(635,37783101309056862575353898),(636,136355549855849),(637,851283146192576679),(638,139100905898152),(639,1058472921260286127),(640,1414199008578461746),(642,26599578134329822517215302),(643,3481935),(644,3514703),(645,3187027),(647,20106926480521241346459497879342301232),(649,3449175),(651,3514711),(653,3383643),(654,2842935),(655,37783396492986990186717239),(657,3514715),(658,103915929854120),(659,190773858123838),(660,38689574245281106435366974),(661,3023207),(662,15637799081),(663,3449191),(664,100617059385479),(665,136901815558313),(667,4722789854223926640666),(668,103916399681711),(669,279807093823638639889791451178),(670,3416427),(672,7969961829225159319755),(676,37480832969660159670714408),(677,5111781310923742138476400798072926),(679,623996742093032377854448730280),(680,7626800101776549144912080545464376),(681,3481969),(682,3481963),(684,16643465271),(685,2353044269853599608671035514503206),(686,3449203),(689,205060126621702),(690,4908912639373555927299068930474130),(694,127008023109834),(696,284758551638698843234070356047),(697,9298244509318241714380),(698,38690238400127003888533563),(700,1121529364296949929),(701,316950433269073898224575283262),(704,37783101309060161110409278),(706,228707009282110),(707,230906032537662),(708,233105055793214),(709,316947410474810426097557692478),(710,9187573055923462799573),(711,851283145722814630),(712,12550586502),(713,977397680795213975),(715,102816082608283),(718,9335169526511208620205),(719,10402971706),(727,7261402250730260869058943500255270),(728,69521167673663157167112326),(730,8633913996085943459883),(748,9187573055923462774873),(749,8634058125025498710151),(766,9298244482926741192873),(780,11677868081),(781,14832836817),(782,118210050842758),(783,13893189833),(784,3383655),(785,70730646931628243549544618),(786,2941231),(787,136901546647657),(788,136354877808745),(789,3449209),(791,227057741840446),(792,2941243),(793,38690090862203211029659704),(794,1040432681274720431),(795,8523238036351483216022),(796,3099395317540793450536),(797,3481959),(798,316947410622438425180156444710),(799,11437733460926244732950),(800,36574286196931022201487422),(801,13892149319),(802,114363102093451),(804,41875712504042078808148148795432960094),(805,12215238719),(806,119311240388806),(807,113813212455110),(808,132506721845357),(809,91277699689437103546294314),(810,13893156945),(811,235304079048766),(812,38689094494807957900247062),(813,76473708761179823701155990),(814,14429905050),(815,119860592730187),(816,11745468586),(817,12322906976431257542726),(818,56826413423925238221193367),(819,837771247731761298),(820,9298280542513306992820),(821,3449143),(822,96768768688167),(823,3416379),(824,8486321992267675230262),(826,127005338452103),(827,9298248997517256466510),(828,8929264583600298737847),(829,127558852501670),(830,96768768532615),(831,118761685704775),(832,96768768712843),(833,3416445),(834,70428415458710187276583046),(835,1135044011537260713),(836,11437499272096421175318),(837,1080992019110371495),(838,12550627462),(839,12550586507),(840,132503769120943),(841,2580791),(842,102266795712559),(843,127005875372207),(844,132506654793903),(845,3416411),(846,27506309415048039130251290),(847,1139547611231748312),(848,16913465473),(849,16644964481),(850,2941271),(851,1139547610493198520),(852,127005875364010),(853,119859250905223),(854,8929260079443331440723),(855,828762948898177171),(856,128650578813027),(857,102816149790859),(858,9150670557827942449320),(859,134702658117778),(860,12282355881),(861,132505715417264),(862,131955959652550),(863,16913219677),(865,3383659),(866,139104932790453),(867,11811659833),(868,9187577558973266985127),(869,11745411121),(870,3039547),(871,9298244509318241452204),(872,8486484158686758821927),(873,136905506881717),(874,100616455241779),(875,41376927422658410936198717563786805270),(876,623997044361407791257462669479),(877,7505115550093248009750285254524978),(879,128655343083563),(880,13577348635934797389872),(881,1918659564040838266886),(882,139100771778736),(883,1121528814205984944),(884,14020628999432590827580),(885,114363102060679),(886,14020628948305098670140),(887,284744949599716521441556217878),(888,1053944579131490459),(889,103915661418669),(890,12765628834750780792858),(891,1103501219140788375),(892,1135039609732268201),(893,73148609120704910645952681),(894,131957033476281),(895,13355929156955920621615),(896,14429667475),(897,1261591),(898,132503299317935),(899,1040455773166624934),(900,96768767647783),(901,75264635363109004216041640),(902,69823804979453883109982342),(903,129205167063215),(904,1121499123834814637),(905,136901480038566),(906,12685009069),(907,11745444009),(908,34760011924705551143452694),(909,11585073225236054728730),(910,921139219441970303187357696050),(911,93698245062240867470213175),(912,38689869402176441069002778),(913,132505044328646),(914,1103485825038319788),(915,1117024664621293736),(917,8597218681173656813736),(918,11437733460926311882774),(919,14020088508102268911676),(920,11208441991),(921,12013715603),(922,13577366650333239574576),(924,119311374639304),(925,995413729243439254),(926,96768768565387),(927,1139543210835968173),(928,14698602643),(929,136905573728361),(930,73148055835488931839885447),(931,16644751449),(932,9298280542513911234761),(933,9298280541963685331113),(934,11585037196439035723823),(935,119310837670039),(936,101167352160403),(938,38689094629935189986885658),(939,118207634555014),(940,132503232192680),(941,13356005721448725102666),(942,1121528813870252208),(943,8523206506205483950226),(944,139104395657389),(946,1035925232752582790),(947,623997044361407791257462661287),(948,4722789853673566847002),(949,12618090910408166268950),(950,38690090763120169191923762),(951,1089990971021205705),(952,103367400792108542938767439),(953,13651108587333000773682),(954,15975159621249294188566),(955,8486475169637500305608),(956,8486331036855090659496),(957,13208413754460270772294),(958,1121523315976364201),(959,1121530463808970968),(960,8892371077858613190806),(961,626472924366146514227314466984),(962,316947410622438425180424880170),(963,1085496717041328328),(964,221207),(965,12349472829),(967,128105722544297),(968,316949224232528776009641082936),(969,1121528814205984976),(970,1612380482799722594),(971,136905573990583),(972,12618090910408166268998),(973,16711622828),(975,7708172398800220013494627191185467),(978,2974039),(979,64987400652649227045126278),(980,118761685434451),(981,1085496718383251629),(982,136904768684215),(983,15975276726384880435210),(984,118211594076231),(985,118761684885575),(988,8929206035155875692742),(989,8486349051803691532462),(990,1085494518957662409),(991,132506990485680),(992,9187568539678377894089),(993,134702859387048),(994,103916131229862),(995,73146875104243433854066857),(996,9187564044322940010673),(997,136901815623856),(998,623994626214584604382704558251),(999,8929061901822569136274),(1000,623997044324275582642374926505),(1001,16107184253),(1002,136903762043084),(1003,1121523315976560841),(1004,1121528813870317752),(1005,13208386729564038815782),(1006,1139547610493149365),(1007,38689906390261073732845630),(1008,1612416766616059942),(1009,1121529912375042229),(1010,1914087023150121030),(1011,127008023109815),(1012,128657491869771),(1013,128106460790951),(1014,1044962122311327951),(1015,1121515068766748853),(1017,1040450825364340943),(1018,9187564044322335940742),(1019,139100503318704),(1020,16980091048),(1021,911199133549168778855748345964),(1022,1139511322851246248),(1023,132505379938511),(1024,1139511322851270828),(1025,108202698242195238399959087),(1026,1135039612953878697),(1027,103366375415984),(1028,12416639148),(1029,75264635363083714307678375),(1031,824257699600760999),(1033,1139547609419415733),(1034,1139547610493157557),(1035,111829881506892948957519927),(1036,1121528813870399686),(1037,136904768684201),(1038,1135041812513890484),(1039,76171514204269013099806900),(1040,1121523863249158325),(1041,8929061902373466046630),(1042,12765570287955625001019),(1043,9298244509318241558704),(1044,14429667463),(1045,14020102025498287898683),(1046,824257699667894444),(1047,1121529913448792245),(1048,1035927981598785670),(1049,1053944579131490442),(1050,1085496716772638891),(1051,132506721910957),(1052,108203104088588605979025455),(1053,1049465169229701254),(1054,11585118287072999202863),(1055,98416425255046),(1057,130303940485293),(1058,9150670557827942441133),(1059,11812593703),(1060,599232499111769452597506064552),(1061,4908912633630383511871285630451880),(1062,70730646931632093517660294),(1063,8486466158037581258886),(1064,11437733490063571353655),(1065,75264635363083714307678358),(1066,1139542659402473646),(1067,981896882577301642),(1068,9298276032309361516649),(1069,8929075414271926919334),(1071,74962256293718162583183510),(1072,990912328638873675),(1073,9298280542513306984598),(1075,9298212957725321977899),(1076,1121528813870317751),(1077,9187582062569740214446),(1078,5111783787408652625982233968566452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523274,get4 s2523274 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523274 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a60e984710899 0x30c14a82c309dd 0x79c397858102ca 0x15dc2a685f307ae) (w 0x17ec21a862f0ace 0xe2c21786410352 0x17c42fc87470426 0x74c23685690bea)) (q (w 0x165410786970a96 0x129c2a741658262 0x21120f3c6cf0353 0x16540b881e71086) (w 0x74c0b2846d0262 0x5960b2813108a6 0x17ec2f986290299 0x17dc2fa85f10bf2))) (q (q (w 0x74e3ca81d4829b 0x83e2a681790c42 0x53414ac6190be9 0xb0e23a814d8b2a) (w 0x17ec216862906a1 0xd462fb85f50bf2 0x1872161c4710585 0x23c04981d901c6)) (q (w 0x7640c5880e87af 0xd42217c4d503ae 0xf5c047842f03ba 0xde2161c2c302ca) (w 0x11c416144358a56 0x143c10786e08587 0x10b41b1838b079a 0x17042df85bd0b76)))) (q (q (q (w 0x1b82107c0010b8a 0x18bc2a685f10416 0x181442c87da88a7 0x33422986150c16) (w 0x63436d808f0f9e 0x131c0ae816502f2 0x161c29785850226 0x23c0eb44538586)) (q (w 0x83c0a6845309df 0x83e161816502ba 0x11e4281833504fd 0x43c08a838f0976) (w 0x15541f983b90582 0xbd40d184f70a9a 0x409583cd0902 0x182406583630912))) (q (q (w 0x185c30786030b86 0x5b40b4820f0c26 0x83e161814d02ba 0x16fc2de82e30b75) (w 0xdda13fc0010b82 0x3340e8806d0f62 0x1b60d88823033e 0x161c297838b09de)) (q (w 0x16ba160c21304fe 0x1f7c0ea82e7019a 0xf541b1817902fe 0x16fc24b847f07a6) (w 0x183427a86070db6 0x44c29783090582 0x18bc2c285870aee 0x74a13fc21304fe))))) (q (q (q (q (w 0x42c3852f00da 0x181442c85c506c6 0x1b630a86110c16 0xdd41c7838d0c71) (w 0xa44087885b019a 0x120c1dd84330862 0x15dc31d855508fe 0x122409583cd06c6)) (q (w 0x183c30185c30c12 0x84c036827f0c26 0x83c0b282c3046e 0x13120e9c23500db) (w 0x1b8407a802f805e 0x154c1ba83b90776 0x15bc0d286210d86 0x4b42a880bd0ace))) (q (q (w 0xe2c1e68363097a 0x16f42dd80cb085a 0x42e285c10b7e 0x7b40a6814906a2) (w 0x1b40ee82c303d2 0xbb42198638817b 0x864415847f0522 0xd8c1e6838f071a)) (q (w 0x15542448577025a 0x19b41ba40f58256 0x15541dd810b01ea 0x4ac1e683630c76) (w 0x170c30486490196 0x184c30b860f0c06 0x7a40f681d3017a 0x16e2036c2c300da)))) (q (q (q (w 0x1afc41540bd8586 0x18bc2bb846f079a 0x17cc03680bd0002 0xedc29b40f58bf6) (w 0x11bc2f4834b0152 0x15dc30386110432 0x42c2869b0c5e 0x1b416180f50b7e)) (q (w 0x11cc1c885f680db 0x15dc24a84af00da 0x42c2869b0c5e 0x1fc04a40bd817a) (w 0x1b423680bc812b 0x31c3e3406d8bf6 0x23c1fe82f0817b 0x217c081848481eb))) (q (q (w 0x1b20a6c7ed0e0e 0x3d62ca816501ea 0x17ec2dc82190765 0x10ec27f836a834b) (w 0x10940b683ae83a7 0xa0407281d50d2e 0x9fe0b68696841f 0x83c03680f503a6)) (q (w 0x1b603680f501ca 0x12c40ec80bb0c39 0xc9c3d440f5811e 0x77404986330fbe) (w 0x17cc216836301ea 0x1b423a85f10bee 0x3d62fd8165011e 0xefc04f82cd10c1)))))) (q (q (q (q (q (w 0xd8c08884f30fbe 0x161429e8495095e 0x11cc2f941d38002 0x69424b834903a6) (w 0x17dc000842d0432 0x16542dc85fb0be2 0x1e0207ac5f901ea 0xd320d2c093011e)) (q (w 0x18cc2c283270f52 0x178c35f81dd085a 0x1e042fd85f70be6 0x11d423b81a5011e) (w 0x6960b2806d01ea 0xecc0b2867901e9 0x16e42fd80010432 0x165207ac5f9034a))) (q (q (w 0x7b42fe4165869e 0x11b40b241a5818e 0xe5207ac0f508e2 0x5c429c82cf100e) (w 0x79a0b2c06d01ea 0x5c40d286b51086 0x5c40d286b50786 0x59603680f502ca)) (q (w 0x59205ec1ed0179 0x1b407a81710d2e 0x25207ac46b00db 0x1dea04ac0f5046a) (w 0xf3c130832b0496 0x1e441b183f7096e 0x17e42f986290dc2 0xa542fa85f70be2)))) (q (q (q (w 0x162429785530b2a 0x8dc0ee80930b0e 0x2542ca813105fa 0x17cc31487da812b) (w 0x5962fa85f70be2 0x216c2c380cd0a5e 0x3d404a8231089a 0x1b4232806d08ce)) (q (w 0x18a40ae81e4812b 0x17dc2fc8225100e 0x1d1c22680cb0bea 0x3d405e806d03fa) (w 0x42c0ff41d3812a 0x11940e941e58426 0x74e07a843700da 0x7f20f3c0f50899))) (q (q (w 0x17c4065879103ba 0x7640668164841f 0x161c29781d3011e 0x79c2fc820f03d2) (w 0x1b404a80f5017a 0x119403684670bea 0x19fc1b9409580da 0x41b185870a5e)) (q (w 0x17c42f986290bee 0x119c04a83270b72 0x119407a806d03a6 0x196a04ac5f500da) (w 0x2540368131011e 0x167440040f58b2a 0x1b404a80f502e2 0xdac0a682f0812b))))) (q (q (q (q (w 0x165409884650b2a 0x3d6036809508ce 0x11ac1b580bd0875 0x25423380f508ca) (w 0x10443b440f580da 0x197c054844f067a 0xe2410087e703ba 0xdbc088813101be)) (q (w 0x11a42f186570a46 0x11942fb85870c56 0x16542dc80010bf2 0x1b404a80f508d6) (w 0x1b604a80f50d32 0x174204ac0390569 0xb1402240f5848e 0x4c616a8772808b))) (q (q (w 0x1dac18980f50c01 0x5bc06d815481eb 0x5be3ff82b682cb 0x1d120e9c7ff0561) (w 0x1a0406541e7800a 0x1b3438d4201898e 0x92e15180c0841f 0x26404d80710045)) (q (w 0xe0c07f874a8047 0x1b8a038c4a9073a 0x484418409b82fa 0xa0614682b884c3) (w 0x17ba148c0530c5d 0x149c37a42c18152 0x2a410c83328587 0x7ec39742e380a6)))) (q (q (q (w 0x148c2bb83bd0dea 0x4ac32b862f0aaa 0x14c1e684990002 0xa7c152412b84f2) (w 0x172c16185f283f7 0x14c244429f80a6 0x82e10585f4854b 0x12fa161c3570b29)) (q (w 0x17ea173c7ad0752 0x1f4c2fd42ed8416 0xc26029858685fb 0x75a195c0530ea9) (w 0x19dc2e942df85be 0xc3e029830e8693 0xce219dc0530675 0x14c19b433980a6))) (q (q (w 0xc4e0298312866f 0xc4218ac0530629 0x14c19e431180a6 0xab602982ac867b) (w 0x1db21a7c0530cb1 0x14c24a435180a6 0xdbe029858486af 0x16221c5c0530cad)) (q (w 0x14c3b4439180a6 0xece029879e872b 0x20921dcc0530ae9 0x14c2c043c380a6) (w 0xf4e029863c879f 0xb921eac0530fbd 0x14c19942e580a6 0xbd602982f48667))))))) (q (q (q (q (q (q (w 0x132a1dbc053076d 0x14c240441180a6 0x10c60298784884b 0x1c82080c0530201) (w 0x14c3c8443380a6 0x10ee029857a886f 0x1b21a6c0530699 0x14c07a406d80a6)) (q (w 0x3d61d4881a80a7 0x3d2229c1f30fdd 0x31c1d481f5103e 0x1dd429a4479806e) (w 0x121628b83128903 0x122624884ad0621 0x10a224ac18f0195 0xd2c17142df85be))) (q (q (w 0xb26164815885c7 0xcca171c11105c5 0x212c3bc44978152 0x114c10044a9897e) (w 0x7ac12d8460895b 0x16602c83aa896f 0x96e0f5825b00f5 0x1b2033c0fd00cd)) (q (w 0xa442bb40fd8f5a 0x12f608883948977 0x11615a80450075 0x165a262c5970181) (w 0xcaa265c4750bb6 0x83c06b432b85aa 0x4a4001884e841f 0x13ce040831489df)))) (q (q (q (w 0x302163c2c70f0d 0x2a434e405f80be 0x6142ad44f585aa 0x14a27bc49101aa) (w 0x33403b83750d4a 0x14e0d887c503ae 0x83a244c1850911 0xe9c204420f8152)) (q (w 0x140e32280c089ff 0x1424f450f8012 0x6c00182808a4f 0x22c3e742818fea) (w 0xa442a6452b800a 0xc5229cc3f70a6f 0x12ec23f454b8a2e 0xf661ec836e88ff))) (q (q (w 0x208225dc4d90721 0x7cc41741b5836a 0x153e0f9823689b3 0x11fa2a8c5550721) (w 0xe0223fc3cd0932 0x13b40ac455b84f2 0x14241c544ed855e 0x1ec40e87d88a13)) (q (w 0x15a629783088acf 0xf8a25dc2790975 0x15a41ba43e38ffe 0x15a63e6815686eb) (w 0x121612384850715 0x86e10d821d0945 0xefa2b5c2930a91 0xe40ab45518aa2))))) (q (q (q (q (w 0xb843f6856d07fe 0xf8435a456f811e 0x6141ca4575818a 0x191401a872a872b) (w 0x1a1409084ee8af7 0xc2bd865d0516 0x32406381eb013a 0x25441d83968517)) (q (w 0x22426243978006 0xadc1e381450252 0x240ac83ff056a 0x4a20a2c3971076) (w 0x1bac1e387eb098a 0x215a1e3c2b5056e 0x1fac39882b9068a 0xf1c16283ff02b2))) (q (q (w 0xada0a2c397028a 0x5140ad872b0fd6 0x324063839d0516 0xd1601a824a828b) (w 0x31c1cbc2710755 0x9ba1e3c86d08be 0x19a41d5823d04e2 0x55211ec18b032a)) (q (w 0x5560c5816502d6 0x220b2c579097d 0x4c42e3416b8326 0x17242e885cf0b9a) (w 0x9be35885f08327 0x17dc2eb83590bc5 0x5ae045816a86b3 0x179a0aac12102a9)))) (q (q (q (w 0x12fe2f580a38146 0x62c0ca856702c9 0x5ac0e881cd02aa 0x9bc1ac415588d6) (w 0x23c0ca81790bee 0x1864159416580ee 0x17d42fd82ed0426 0x11ac11e83fb046e)) (q (w 0x5ac26081cd032a 0x594193815503a2 0x17dc38c85d682cb 0xace13986bf0bc6) (w 0xea09fc13f0e21 0x32c08f813f0566 0xe1c3be824308d6 0x74403b818b02ca))) (q (q (w 0xdac0b580af011e 0xb5425f403b832a 0x11d401d413f882e 0x41c11e403b88ee) (w 0x65433486a902a6 0x5540e881cd0316 0x17d20a9c16b0242 0xc6c12e4155852e)) (q (w 0x7c41d4866882cb 0x76431b876682d7 0x65406581f102d6 0x17ca0b5c03b0316) (w 0x16e20c5c5b90822 0x98c03341958586 0x10fc16f87e280cf 0xcc20e6c1eb031e)))))) (q (q (q (q (q (w 0x1ec3ec82f70d76 0x97629683aa83e3 0x6409087a70545 0x167c00d859684c7) (w 0x8da159c2b90002 0x55c11681190f36 0x5c439a85f48587 0x1a1c2a982c302ba)) (q (w 0x147c18a85f90a2a 0x11ac2fb85fb05aa 0x21342f985d708e2 0x98c00484750112) (w 0xacc06080770032 0xaec22885e3089a 0x6f415c82b50486 0x178c121871884c7))) (q (q (w 0x17dc23b86bf055e 0x11d403b847108d6 0x11dc2f142b3800e 0x11d423b82ae85bf) (w 0x9cc15985d68637 0x1dbc16542b38112 0xa14170847102e2 0x2404886b30512)) (q (w 0xc00c831a850b 0xa160de82b3050a 0x2cc05584cb0011 0x113414280c10d1e) (w 0x1d2c161426384c6 0x98e13185ca850b 0x98e131822f0b29 0x40eb820d0b71)))) (q (q (q (w 0x2fc248806d03de 0x40c23886688567 0x88c110821f0196 0xc6e248806d03de) (w 0x21a43ff82f700f5 0x47c070809502ee 0xc6c10887bb046e 0xec0ea85cb0012)) (q (w 0x404580870b72 0xacc248806d03de 0x169a08fc2b30182 0x47e08f826384c6) (w 0x117c1a182f70c99 0xaf40d6828a8567 0xa2c15980fc8637 0x1b40f7809d0006))) (q (q (w 0x96c30f81968567 0x39401c8095096e 0xc6c04782b30d52 0x1b40f7809d0402) (w 0x47c13184910d72 0x2ac1d88008813b 0x47c13180010b66 0x16cc34780c1013a)) (q (w 0x16ca100c001013a 0x21c00480010982 0x47c13182010116 0x11842e9425b813a) (w 0xd2218dc3270652 0x14441c4834d036a 0xd2c18d876b00a6 0x172406582d50372))))) (q (q (q (q (w 0x173c23b871506c6 0x11ac23a82110baa 0x96c06d81d1039e 0x11c435485d10b9a) (w 0x21c00480af0242 0x171c10080770116 0x98c04e85b307ae 0x14e2488001023e)) (q (w 0x32c0fe841d0ecd 0x214c0d680db0366 0x1b40f781d903ae 0x73438a882c810f) (w 0x1a5c236846f06ce 0x27603681ef046e 0x202c24381b910d9 0x1a5c11b809d10b6))) (q (q (w 0xaca04ec06d03de 0x7bc072886d011e 0x65c04a411f80da 0x1af400c82530012) (w 0xf1c138809582b6 0x19425b81b308be 0x7bc08f87131046 0x2541d5411f80da)) (q (w 0x12dc3ee8271012b 0x7bc389882300ca 0x110c263419780da 0x7bc08f81971016) (w 0x131a08fc16d00da 0x1254389880b087e 0x2740b68169023e 0x1b40f780870b96)))) (q (q (q (w 0x27632782b8810f 0x1e5c22f837d0d79 0xcc208fc06d03de 0xbdc35e87f3049e) (w 0xadc04e82ca832f 0x65c07e83a306fa 0x1b40f78393023e 0x18641fb41cd83a2)) (q (w 0xaec148854d0bea 0x3f41c4837d056e 0x3f40cb811e81fb 0x1b24062872481fb) (w 0x73411b80fd0ef2 0x3f60e8806d03de 0x3bc036886b023d 0x5e00b80fd018e))) (q (q (w 0x155c2bf86ed0ff5 0x17ec17682190846 0x16e42fa85f30222 0x11943e5815d03de) (w 0x1f2c03f882308da 0x165400b806d03de 0x216c236818a81df 0x5e40f780ef0426)) (q (w 0x165400b806d0e26 0x86405482e4802f 0x119c23985fb0bc6 0x2a418285e281df) (w 0x19bc0ff82050432 0x17cc088814f099a 0x764066861901de 0x7bc00b81d702f2)))))))) (q (q (q (q (q (q (q (w 0x16542fa85b900da 0x5e02980870b96 0x6ec17c805d00e9 0x21e22182251026) (w 0x38411b84870d91 0x31c17d81ed01fe 0xbf400b40e183da 0x38600b86a301c2)) (q (w 0x252077c6a3002d 0x214c40582710d5e 0x215422187dd1026 0x186c158409583de) (w 0x3f622a848d0536 0x110407fc09d0481 0x208c1be80fd0f2e 0xdac3eb81ef10aa))) (q (q (w 0xcc207ec46708ca 0x117c3d687ed0882 0x89c3e5814101fa 0x21241b587d70196) (w 0x7bc42a846708ca 0x3f607780e10b96 0x9c43a7836b0949 0x204c429880b08ca)) (q (w 0x47e06584430fba 0x208a0a0c1ef03fa 0x11940f780e5012a 0x2543c180ca812b) (w 0x3f423381fd0282 0x25607781ef01c2 0x1b4c26c868b0e25 0x25417e40e1831e)))) (q (q (q (w 0x59415b4017802e 0x63c3e583ff0a56 0x1e5c03d80958f8a 0x19435b845f074e) (w 0x5c0f7871303b2 0x17cc17185e281df 0xb0419940fd8b72 0x3f42e288670bde)) (q (w 0x22c047849f04e6 0x11bc11b82130d7e 0x32c411817308da 0x19435b807b01de) (w 0x5c0f7871303b2 0x84c0c540ef8d42 0x67c0b9846d0f96 0x1b403281790196))) (q (q (w 0x1e5c22f83a7012a 0x76403286b700f6 0x3bc03681ef0e26 0xffc2b24095802e) (w 0x63c0d982bd00f6 0x3be0f781d1031a 0x1e4c15a83c10539 0x1f2403d84450ffe)) (q (w 0x3be0f780ef0726 0x6c40dc807b0ef1 0x3be0f780ef0f96 0xa0207ec13d0195) (w 0x101c236846f058a 0x20dc09e81430952 0x1d640f787cb0196 0x1a8403640ef81de))))) (q (q (q (q (w 0x165404a80ef0283 0x25600b81a5002e 0xb3c06386fb01bd 0xa9a077c01708ca) (w 0x9cc14483bf0f4a 0x2fc04780450e8e 0x1abc00481d900ee 0x11a435540458eca)) (q (w 0x9bc022408b8116 0x13d2022c5f30bee 0x94c13985d70e8e 0xffc15b82b50486) (w 0x11423480df0bc6 0x3bc06587f70116 0x202409385b90bee 0xdc233819508ca))) (q (q (w 0x1eba022c017012a 0x1e6427a851904ee 0x175c3a380770486 0x1974045c0c10572) (w 0xc601380310066 0xe401a856d0115 0x17cc2f18031028e 0x10c01385b90bee)) (q (w 0x1cfc0ee8469058a 0x5cc1f08575044e 0xdc23280450ec2 0x172c00b809508ce) (w 0xc634b8574804f 0x7b403680cb0d42 0xce0b881e903de 0x6d201ac1fd0ff9)))) (q (q (q (w 0xcc34b86910516 0xd4292814102e2 0x1ae40b880330d22 0x5e00b80270b96) (w 0xfec11e402788d6 0x7bc3e587bb0926 0x75408184ea8067 0x884103821f0196)) (q (w 0xd6238814103de 0x8441be83550011 0x32409b84eb00c6 0x7bc0ea80e902ee) (w 0xce3e583fb0066 0x218c1c4853707e5 0x1f2c0ae80330076 0x11d41058471006a))) (q (q (w 0x14c2fa85cb0bf6 0x5c013814105fa 0x54405f82108067 0x36c065821f100e) (w 0x1354217816b03aa 0x9c0a081ef0066 0xec0ec4027802e 0xd60f780338e26)) (q (w 0x1bda01dc471002d 0x21a403d8819073e 0x11d4348839306d6 0x15e4065821f100e) (w 0x9a40b581d70076 0x9c00b81ef006e 0x5c2358140804f 0x8bc3294017804e)))))) (q (q (q (q (q (w 0xee29d8052804f 0x10ea021c86905cd 0x7cc04340458932 0x21e24d843680c7) (w 0x2e2045c1eb0f05 0x107c18f4095873a 0x3be027801681d3 0xc441641278b2a)) (q (w 0x1a8c09381710fee 0x125a018c06d0282 0xa5a036c5e30cbe 0x119405e41378556) (w 0x16540fe8467023e 0x7bc00b82ab009e 0xbf408fc46b0062 0xe1c1e288328283))) (q (q (w 0x8ac3e541438a62 0x50a0a3c0310e22 0x6b401a883f0032 0xc40f780e50c6a) (w 0x1adc1e384b68287 0x47c236867d098e 0x19401a81270286 0xc40f7871303b2)) (q (w 0x12dc1cb845e82cb 0x7bc43680bd0366 0x1c4c0938143023e 0x1f2a05ec031006a) (w 0xd40b284c709c2 0x49c0a180bd01c2 0x76403280090062 0xd601881ef0e26)))) (q (q (q (w 0x32c0b487150f95 0xd406d803101c2 0x2205ec1270286 0x47c05e86d90ea2) (w 0x38c018814303de 0xeca01ac127006a 0xdbc2bb866f0d36 0x17dc2f18001054a)) (q (w 0x47c0a085fb0b72 0x1cc21086c8817b 0xaac04781d703b2 0xc01881ef002e) (w 0x4ac1bf4073806a 0x17d42fd85b90bc6 0x47c05e80e18d7e 0x1ba41a340bd802e))) (q (q (w 0xc5419382cd0f2e 0x9cc0608077090a 0x141c2bb8513055a 0x91c1c882910612) (w 0xa5c2eb82190002 0x17d42fd85b90be2 0xaac08f81410062 0x1cc01a80b1002e)) (q (w 0x8cc0a34073817a 0x4840a980db0422 0x7bc019811f0d1e 0x2f601a80af0062) (w 0x2f443584710db1 0x7bc03980330d92 0xe1a039c11f0062 0x125425b874f0732))))) (q (q (q (q (w 0x1a5c13f8169098e 0xaac38981d9024e 0xd401881ef002e 0x394093403580e6) (w 0x102a01ac073006a 0x9b41cf83e70726 0xd401b81ef0476 0x13ec34840738062)) (q (w 0xc40f78033006a 0x1cc17b8592817b 0x2f402187f508be 0x2ec23a816b03ae) (w 0xdc0f7803304d2 0x252019c0350062 0xf9c2034043827a 0xcc411f835b106a))) (q (q (w 0x75c1d38797011e 0x32c38281b50372 0x5c15581570e2a 0x16540b886f90d22) (w 0x7bc01b803301de 0xdd200bc0350062 0xc62f885f704de 0xf64089813f0d59)) (q (w 0x17cc17684ba8067 0xd617e85e30b96 0x16a2039c247061d 0x23e03983110102) (w 0x8e2032c0650341 0x14b42ca4095851e 0x181c09885fe8177 0x2f62ee860d0bd2)))) (q (q (q (w 0x36e37382a10eb9 0x38e12087ff09fd 0x16ea072c8050eb1 0x16aa077c5bd06c6) (w 0xa0c0e9411f8ce2 0xce019836e824f 0x562095c00304c1 0x4a405c80031076)) (q (w 0x1a440b881570272 0xe0c08483ae827b 0x50616a8488827f 0xb84296856f0e4d) (w 0x50e04687ed0e1a 0x90413380e90f79 0x1a7c12083650ae6 0x36c3ea858d0efe))) (q (q (w 0xc5c38640e9873a 0x94c07f41478e0e 0xbb41f885f481ff 0x147c2fc839d02aa) (w 0x14c155849108f6 0x154c2f885a70712 0xcd435f83370a42 0x9620a9c2d508f6)) (q (w 0x56c00c81210eae 0x1a542ca4121870e 0x5ae00b864a82cb 0xcea0bbc08d0d55) (w 0x146c08b833700b6 0x4bc2a6804d0092 0x9e403787350076 0x52400085f30416))))))) (q (q (q (q (q (q (w 0xcd435f84e302d6 0x14c15583e902aa 0x1260ae803b88f6 0x1240b585550701) (w 0x1be02983cd04f2 0x127403e801f012d 0x16c05380b70436 0x15f437a83370906)) (q (w 0x59c03784b30a42 0x9e41e685a70076 0x138c02984910be6 0xcd423d80170d7e) (w 0x15f43c58482803f 0x17cc0ee83cd00de 0x1afc2718491003e 0x7e024833508f6))) (q (q (w 0x1afc271857102a5 0x9e419a847b002e 0x11c42fb856900a6 0x17d40b884e30be6) (w 0x5ac00f847b089a 0x8b4081858e8077 0x24c25886910d9e 0x17d40b8803b0bae)) (q (w 0x11ec22684e302d6 0x5c42b4403b803e 0x7c01d83890bea 0x11ec0b584e3089a) (w 0xee23885f6803f 0xc24315844f085a 0x1a842d385f90ab2 0x15a41c48017003e)))) (q (q (q (w 0x12623d828508f6 0x16e0ab81390351 0x1cf41a281430181 0x1ac0ab84ed06f6) (w 0x16e4054829e80d7 0x1a8402d86bf00d6 0x12400b801f066a 0x16e23d8691104e)) (q (w 0x1d2c1ce86f30591 0x11ec348882700b6 0x1b202dc049002e 0x1afc2f985b90432) (w 0x1fac19a847b055e 0x55c085811b0092 0x20cc02d879b002e 0x1243cd81570236))) (q (q (w 0xbac04c405b80b6 0x5c402440238046 0xae401c82ae8093 0x1b61ce84aa8073) (w 0x13240c082d30831 0x15242a28547093a 0x4cc07d83ef07b6 0x40412f802b0022)) (q (w 0x44c1c8863b0fb6 0xd8c2a8829306de 0xae23785f68023 0x198a037c46d0bed) (w 0x864172407d8a12 0x1c240ff40978932 0x61426f84af04aa 0x29e23285f68133))))) (q (q (q (q (w 0x6ea05bc2f10b29 0xca42f640fb83e6 0x40e189831505aa 0xd4208bc081054d) (w 0xbf2097c5f90c96 0x19ea099c6df08d6 0x33406a85f1073a 0xdaa0a1c1330d42)) (q (w 0x1a8400b807108e2 0x59e00b85a682a7 0x5ae36f846b0d41 0x3020c0c4710dbd) (w 0x81c11b81f30cca 0x1b7c0858017041a 0x147419c418b82d6 0xda40ee809f0392))) (q (q (w 0xb5403882370422 0xdac11686bf0bc6 0x6043a584770bee 0x1b7c00b84910316) (w 0x59c0b580370102 0x6060a4810b0266 0x148c1bc8643066d 0x63626d84dd0c76)) (q (w 0x844086800b0b3d 0x72c0f08179030e 0xb54137818d0392 0x178c0d184710bee) (w 0x11dc06585f10d7e 0x5d40b9814302a6 0x1b7c24881810466 0x59c0b580370102)))) (q (q (q (w 0x42c2f981110266 0x167a005c2f10292 0x72a00ec0bf003a 0x14d426f81438e06) (w 0x6cc22f83891072 0x124411a81730196 0x74108818b02f2 0x8b42f880ed06d2)) (q (w 0xdac23c802500e2 0x11dc23887c10bee 0x17cc088816705e2 0xdc36f81490216) (w 0x5c00585d70266 0x189441c400b82d6 0x963a1801d804e 0xc92076c08102cd))) (q (q (w 0x90c07685d7084e 0x17dc26c838906ee 0x14bc0e58077004a 0x9c06a84cf0cd6) (w 0x6cc03d85f102ce 0x124435080cb03e6 0x5cc0ba815d02f2 0x68403287328267)) (q (w 0x11ac00b846500cb 0x4ce00585f30266 0x1fc0cd415385fa 0x52400b846508d6) (w 0x66a099c1530266 0x11940d7801708d6 0x199a0a9c133046e 0xae4238828d000e)))))) (q (q (q (q (q (w 0x90c2fb846f013a 0x5c1c483771072 0x3540e284db0c76 0x1e0ee81790922) (w 0x11c43ea85270ccd 0xd8c2fb843d08ba 0xf2c1de83bb04e6 0x1c202840301c6)) (q (w 0x3540e284db0aaa 0x59c00b84910be2 0xbf40d781f50196 0x17cc350804f0b96) (w 0x5e4099823703ba 0x1c2003c1530016 0x52400b8007024a 0x1e0a986a105fa))) (q (q (w 0x27611184650335 0x38e0d8801705fa 0x2760d880170139 0x3f2092c4910285) (w 0x49207ec6a1100a 0x16e403481ff0d26 0x84c0bc80170332 0x17c406a820702ce)) (q (w 0x38c04e816701fa 0x1e00580070362 0x1a635081750e95 0x27620d873908c1) (w 0x1a8402783e30b95 0x10fc21e80cb01c7 0xd9c003809d0852 0x1a8441383a706da)))) (q (q (q (w 0x32c1f18776813b 0x10fc21e841b08aa 0x143a092c6a1074e 0xb7417881770ffe) (w 0x1184214831905de 0x11bc413809d024a 0xdb41b386a1000e 0x8c41198069045a)) (q (w 0x20e41c48826813b 0x6140ff84e70c76 0x2c119809d0bee 0x16e40b382130be6) (w 0x3f204ec069045a 0x2742f8839d036a 0x13641b5409d8d42 0x3f600b839d00e2))) (q (q (w 0x16e423b864d0fd1 0x118c215844509ee 0x14bc1bc824308be 0xd8c1df80d5099e) (w 0x14f42f984d90bee 0x3f42f88027099a 0x7cc11b815d0292 0x2c0b3809d0d42)) (q (w 0xbbc0308074824b 0x10fc36980fb0852 0x4941c4801d0bee 0x57407e83670be2) (w 0x2c0a481f3046e 0x59c35085f3000e 0x20f42f14061813a 0x72426b866f0bf6))))) (q (q (q (q (w 0x38c16d85d70102 0x10a4238846f0b72 0x59c2f980070922 0x1e404d400782e6) (w 0x71404dc04b008e 0x58429a84df0392 0x1c2fb801d1072 0x5cc11b81dd08ae)) (q (w 0x17c406580d5025a 0xe241ce83a906ce 0x1a842f9800b0922 0x3f6030809d02ce) (w 0x4962f986510775 0x7240e281610135 0x150c26984df004e 0xd8c11b81dd024a))) (q (q (w 0x17c4096817301aa 0xdac23c80710196 0x52400b8491081a 0x1a840b385f30016) (w 0x26e07e8061013a 0x774003843d01c5 0xd9c0658173046e 0x1a841b680d500d2)) (q (w 0x17dc030809d02ce 0x176418940078136 0xe1413d82430482 0x137c28981c9019a) (w 0x7742a1853f0102 0x36c11b85d7024a 0x394074840906c2 0x17dc00385f100e2)))) (q (q (q (w 0x52400b84910136 0x2740b386a10016 0x7fa003c0fd00c2 0x29c0c287db0c62) (w 0x17c41b485b90426 0x4241d086e5046e 0x5d400b85a70712 0x1c2f9800b01be)) (q (w 0xeb4135872280c3 0x1c01b85f880d3 0x2040f1814080e3 0x5c2eb85a70e8e) (w 0x17dc1b58069028e 0x11a423280df0bc6 0x184038846b0b72 0xdc2e58149002e))) (q (q (w 0x11a42f14007800e 0x1e027800680c3 0x1a60ba878f01bd 0x13dc0ee842b0049) (w 0x14f41dd83eb0736 0x9c1b1801d099a 0x2a4030401d8892 0x9e23585b9004b)) (q (w 0x175c030c147016d 0x1184193879900e3 0x17dc23485e3046a 0x5c0a4846506d6) (w 0x178c06b80708137 0x5c1b585f708d2 0xe1c121809b0856 0x145c2ae814f019a))))))))) (q (q (q (q (q (q (q (q (w 0x139c27484e509a2 0x742f88027040a 0x2c24885b9030a 0x11941b585f702ba) (w 0x17c2013c14908d6 0x19ac12a80d500c2 0x614012820509ca 0x5c23285f706d6)) (q (w 0x1860ee800b0292 0x135c33780250409 0x29c04081850d12 0x11ac2dc80610bae) (w 0x2c013823703ba 0x9e00b85a70be6 0x3403c80470dc5 0x9540e5815f03be))) (q (q (w 0xe941c180cd029e 0x3cc0c2800b0922 0x57c0ef856a801b 0x741cd83bf0776) (w 0x2c00685f106c6 0x18607985f30892 0x186400e800d0be1 0x17cc005814900c2)) (q (w 0x139426885550cd6 0x32c0c281ff09ce 0x11942fb836b0b72 0x89c109847b0016) (w 0x59c0138223044a 0x1c17e80070d46 0x114c3a48240800f 0x178a005c0370da6)))) (q (q (q (w 0x90c12685d70e32 0xadc12086bf04e6 0x13c2e58287056a 0x111400383dd006e) (w 0x1dda006c43f0bee 0x8dc09c835f0a82 0x100c120845705e6 0xf7c3df86e7080e)) (q (w 0x3d400580cb02e6 0x178a00ec0070faa 0x16e41098473041e 0x5cc25885f7046e) (w 0x2c12080cb087a 0x1c1d384570752 0x742eb842b02ce 0x9e0b987aa8017))) (q (q (w 0x2c013879b08c5 0x34065400b800e 0x9b40ba8081091e 0x115419880270172) (w 0x175c005845905ee 0xdc0b38007003a 0x8fc11d83308017 0x18ec401400d8016)) (q (w 0x72c16384db0b96 0x8fc24885b9030a 0x175c003800b07ba 0xe2423a816701aa) (w 0x1f642f8800708c6 0x343cd85d701da 0xbc2006c43f0bee 0xf7400ec401058a))))) (q (q (q (q (w 0xdda013c0070016 0x16e412181850902 0x35423984750f72 0xe2422a839d0be2) (w 0x59c0038491004e 0x10fc2fb800b047e 0x105a013c0cb001a 0x90c16683770616)) (q (w 0x1862fb87b90642 0x11d403081850b71 0xe742f880d508e6 0x59c003838908aa) (w 0x17dc005823f0856 0x340138077003a 0x2c1ee80cb087e 0x11b4223400d800e))) (q (q (w 0x7611f80370192 0x7400683a909e1 0x2e003800b07ba 0x36005879b08bd) (w 0x137c0e5818508f9 0x1c248876b0a32 0x1e6c03d85f101aa 0x7619381670016)) (q (w 0x178a013c46d000d 0x9c2fb801d08e6 0x2a416b401d800e 0x178c12482450d7e) (w 0x6140e584dd0a46 0x9e0b380d50922 0x90c01381270b95 0x72c26d863b06ee)))) (q (q (q (w 0x11cc23a85b9030a 0x1ec2f880d50922 0x1e6c006838902ce 0x1bc003800b006e) (w 0x742eb87d5065a 0x104154400d800e 0x172c14182c50a06 0xf742398353009e)) (q (w 0x3403b8037000e 0x1f5404085d6803b 0x11840b3800d003a 0x175a006c00b0f36) (w 0x178c3ea80a90916 0x17dc239818508c2 0x17c406a800b08da 0x84c25885b902ce))) (q (q (w 0x8dc09c835f0532 0x1c1ef84070dce 0x17ea005c00d02e6 0x61423985e30a02) (w 0x17dc12a84d70cde 0x35423a85b908da 0xf7c0b986e70be2 0xdc006800702ce)) (q (w 0xbf2005c00b03ba 0x2e003800b08ce 0x2c3508467000d 0x904035835a800f) (w 0x5c0db848d03f6 0xeb420384670d22 0x11a403484030f7e 0x1c2ca86a302e2)))))) (q (q (q (q (q (w 0x1a4400b806903ee 0x2e00385950d46 0x136c2e585550ab5 0x3343f58255056e) (w 0x5642fb83f90bc6 0x119406f84690b72 0x77400b85a708d6 0xf2c0b884670be6)) (q (w 0x1c2ca800b0d22 0x19842ca400b8d46 0x19ac38f400d800e 0x5a4012820509ca) (w 0x1c2ca81fd03ba 0x17dc00b85a7030a 0x16e4006810b08ca 0xbe402f8074801b))) (q (q (w 0x2c22180fb00c6 0x32c23286c500ca 0x16542998017001a 0x2e235800b000e) (w 0x2a006c4910ddd 0x129c06f401d8466 0x1c2ca801d0d46 0x117a013c00b0ff2)) (q (w 0x157420a842b094e 0x17c41b1818509ca 0x1c6c2f9836b01ba 0x84c23384650bee) (w 0x32c3cd80070b2a 0x2c1128227004e 0x16e40b38025003a 0x1a84005c00b0446)))) (q (q (q (w 0x960b882fc803b 0x9e00580070b2a 0x55a020c00b05f9 0x17e0038595004e) (w 0x8dc23080f50f85 0x1040b8801d0f36 0x32030c0070b2a 0x1f44116400d908e)) (q (w 0x16540b8805f0016 0x182031c01d000e 0x8a030c05f0272 0xeec20c83010526) (w 0x12d40898373077e 0x137426b863b0aaa 0x42c04081c709b6 0x100c1c4812d03ba))) (q (q (w 0x59c08c85b9030a 0xbfc37385f106c6 0x17cc0b8853303e6 0x184348879b023a) (w 0x17c24880070b2a 0x1062011c01d0082 0x18ec08983730f66 0x100c1c484db09ae)) (q (w 0x59c08c85b9030a 0xbfc37385f106c6 0x17cc0b8853303e6 0x184348879b023a) (w 0x175c02f80070b2a 0x8e00e80410046 0x61401188470389 0x4642dc81dd02ce))))) (q (q (q (q (w 0x1a440b8805f0f36 0x1c2ca804100c2 0x17ea011c01d0922 0x17dc23785e300b6) (w 0xbfc08e84030046 0x1a4429981f30f36 0x1654020817100c2 0x17c00e800b000e)) (q (w 0x4ec19f86908047 0x7400385950272 0x4f202dc02300be 0x8dc0f8806308da) (w 0x165400b805b0f36 0xbf400e800b000e 0x4f2013c0270016 0x16c07484710f36))) (q (q (w 0x9c17e846d02e2 0x2c0038595002e 0x9141324027803a 0x13401e82750042) (w 0xaec05482d10b96 0xfc24b83c3028a 0x11cc35f84070bc6 0xe242f8813d07ba)) (q (w 0x11e405c80430196 0x8c19380170faa 0x13a429184b9095e 0x9c2fb818503fe) (w 0x84c02f810b02ce 0x1e6c11b80630b72 0x2c003859500b6 0x2040064021803a)))) (q (q (q (w 0x18c2dc80210bae 0x1e6c0b382370426 0x74003859500b6 0x9c2fb805f0216) (w 0x1c2ca80250082 0x18fc0ad40078016 0x3600383568017 0x1c29c401d89be)) (q (w 0x8e3f084628043 0xfd2012c40d06d5 0x1c1f94027800e 0xfe003834e807b) (w 0xc22020c0070521 0x1c1b74043800e 0x17e003838a80b7 0x14a2030c0070721))) (q (q (w 0x1c1d94063800e 0x1a600383b880cb 0xf4a035c0070b15 0x1c1ea4071800e) (w 0x1ee206868680eb 0x104204dc007076d 0x1c218409d800e 0x2e60038100816f)) (q (w 0x53206bc0070865 0x10340f340db881a 0x38e003832a81bf 0x64a072c0070729) (w 0x103401840e9881a 0x3842fb4031800e 0x3b600383d881c3 0x12f205ec40d0179))))))) (q (q (q (q (q (q (w 0x1c01940f3800e 0x1c0084033881a 0x1f6003807c8023 0x4ba07ac40d022d) (w 0x103c01d4007800e 0x18c03085b90aaa 0xbb432f8069008a 0x7c2fa85cb0be6)) (q (w 0x382031c5fb0bc6 0x1a6c33785b900ca 0x178c00f805b0d06 0x25c18240658bf6) (w 0x27c2fa802b030a 0x169c41480b30b72 0x42c0724069802e 0x1a40b881570056))) (q (q (w 0x5c2d380b30b72 0x76a034c829013e 0x23400284c50036 0x178c00f85fa81c3) (w 0x178c02485fa803f 0x3ee235847508ee 0x384060812b0ead 0x7a080c01701fb)) (q (w 0x1afc031410988ee 0x40406d847700c7 0x3ec23a803b004a 0x11d403140db88d6) (w 0x18e07d846b08ee 0x12b2080c0410aed 0x94c00480ff0d7a 0x224012825100f6)))) (q (q (q (w 0x18c060803b01fa 0x38407d846b01b6 0x22031c475002e 0x18c05580e1015e) (w 0x86404d820280c7 0xaa044c0a90696 0x2405887030d12 0x740e4409b8e82)) (q (w 0x2c60c2803e803b 0x36e030836308b5 0x3b2070c3230bad 0x12bc0bf874d0356) (w 0x41c11b40ed801a 0x1b4410983af0706 0x12bc2f380250e9a 0x6140008467001a))) (q (q (w 0x11ac2db80a70b4a 0xfa07dc0cd08d2 0x17b42d2818503c6 0x11ac2db8001014e) (w 0x1dc00b80fd88d2 0x106436a80fc81ff 0xc8c2eb8301060e 0x21c3bd83270486)) (q (w 0x9409f85e506c6 0x18431d85e90bce 0x29c2f6805b0226 0x11ac2db800108ce) (w 0x45e0ee80ff08d2 0x95408ec0170b49 0x137c0ee8117019a 0x16dc00080a7001a))))) (q (q (q (q (w 0x95208bc46908d6 0x5c2d2812583c6 0x17b400684df019a 0x11ac2db8001014e) (w 0x137c092412788d2 0x169400085ed001a 0x45c07f812703b2 0x11a423585b7014e)) (q (w 0xc0c12180e0824b 0x21c3bd8419064e 0x1652043c0a706c6 0xe0c08384a701f6) (w 0x70404385e5075e 0x169407e8185024a 0x3fc08b812703b2 0x18402d863b0226))) (q (q (w 0x179c05380250bda 0x16dc00084670bd2 0x3ca043c46908d6 0x33436540e18f12) (w 0x158c21c40fb8b2a 0x106417481ab00ae 0x35c1da8115082a 0x3ec01e878901ca)) (q (w 0x4c1c1838901c2 0x11ec12a81c7019a 0x11242f485e7004a 0x3426f8185010e) (w 0x16c08980610aa6 0x16dc0008467014e 0x158a009c46908d6 0x3ee20c871d00ae)))) (q (q (q (w 0x19e01380670079 0x1584042850b05b1 0x1c7407d82e900ae 0x19c1da84150832) (w 0x35c08a810f034e 0x1842a9818501ca 0x19e000805b0226 0x7740d181fd0195)) (q (w 0x11ec3c48066810b 0x11ac2db84490bce 0x11a423380a706da 0x7f427e823680cf) (w 0x37403380e582ba 0x7740538467004a 0x19c070859480cf 0x29c0c284670bce))) (q (q (w 0x19e234846b0b6e 0xf4425180a10939 0x154c0a58029007a 0x1d340d3800100c2) (w 0x3dc25780d301e6 0x400684df0396 0x3760ee80e48053 0x128c261800f01b1)) (q (w 0x21406e803d07a2 0xe241d280290b2a 0x72c06680f70706 0x941b6801300ce) (w 0x61404385e90bce 0x1842a9800d09be 0x16dc0008467014e 0xeaa007c46908d6)))))) (q (q (q (q (q (w 0xe2413888390176 0x21c2f3845f08c2 0x28c21580610c76 0x44c0c2800f0bca) (w 0x16dc000846700b6 0x4e053846908d6 0x1641b9830d0bad 0x175a014c0770712)) (q (w 0xb34121830d064a 0x254286403d80ee 0x2042eb82d90faa 0x117401e8373071a) (w 0x15c2ca81050052 0x77412a81c70da2 0x106421582e90026 0x3c2f283630146))) (q (q (w 0x16c26f863b0226 0x6f40c2800d00c2 0x119c2f485e7014e 0x11a423585b70002) (w 0x31c045400f810e 0x11a4007811c8027 0x9e415f8504801f 0x402985bd0b7e)) (q (w 0x90c3cc851700be 0xc9c2338025070e 0x3c23585d705aa 0x9c412e4029814e) (w 0x157c28b8770807b 0x3bc03a841300a6 0x47a02bc2d50b76 0x403a8033030a)))) (q (q (q (w 0x10ac22180570896 0xb54234846708d6 0xb540474033814e 0x15e193805f0a2e) (w 0x3a40b186550041 0x47c0c280bd00ae 0x90c021855d08d2 0x119c02f85170f32)) (q (w 0x175c19380a7001e 0x16613e80d080af 0x1f6c37f80b707a2 0x16a42da818902fe) (w 0x205c20c85ab0b5a 0x155429782d500ae 0x10c2ae800f00c2 0x29c23585d708ce))) (q (q (w 0x16ec41c85a080af 0x14bc02b80678b7a 0x31c22581650086 0x9c401e83ab0b2a) (w 0xa4019845f0712 0x175c193800f08ce 0xc42014c0a708d6 0xce02f85170102)) (q (w 0x62402c4057864e 0x1bfc09880b707a2 0x47c2da80ed0fb6 0x15c2d585ad0b52) (w 0x155429782d500ce 0x10c2ae800f00c2 0x165405385d708ce 0xdc4008405988d6))))) (q (q (q (q (w 0x16a408f85b50dfe 0x119c23d80570b56 0x165405380610aaa 0x4406d405788d6) (w 0xe3c041817d021a 0x16ec2d0813101aa 0x16402b85bd0b7e 0x10c2ae847b0b2a)) (q (w 0x145c1888799002a 0x3c16a846700be 0x11ac2eb8327014e 0x29c16a80328023) (w 0x188a00ac5d7064e 0x168c23484670072 0x1e6412185a900d6 0x54053805f0a2e))) (q (q (w 0x175c193800f0022 0xa437e8383002e 0x4623380a7004a 0x141428a83ed0fc9) (w 0xd7413c8073048e 0x16f42df85bb01de 0xe0c008800100a6 0x175c16a80290dfa)) (q (w 0x119c053802508d6 0x16c2008c327001e 0xb340bb873b0536 0xf9420c8077091a) (w 0x32c0c28689044e 0x5c0fa81f30b4e 0x29c2dc826f0482 0x774196832f08d2)))) (q (q (q (w 0x10c2ae866b08b2 0x11ac008809308ce 0x11ac009844a802b 0x110c3854013814e) (w 0x3cc2ca4029818e 0x10ac22f80a9007a 0x6142f9826f082a 0x10c2ae85a7001e)) (q (w 0x11ac2dc80a708ce 0x1a9c29980ca8067 0xcc0b2803d03fa 0x11ac00a80130052) (w 0x1f2009c011065e 0x17d42f985cb052e 0x11ac233800f089a 0x4c1c387070486))) (q (q (w 0x119c05380250022 0x460c280f2801f 0x1d82009c5130085 0x3240de803703ee) (w 0x2a42f14015818a 0xce03285ca8053 0x169a01ac01f0069 0x175c021851301ea)) (q (w 0xf609180248073 0xabc12180130205 0x15e2a5805e8027 0xaac02984770025) (w 0x19d401e82568027 0x166151868e807b 0x175c11b879b0025 0x1142fd401380b2)))))))) (q (q (q (q (q (w 0x6ec21585f30bea 0x5b40b882350196 0xaac02982090026 0x11d402e883f00ee) (w 0x11dc35f80ab0182 0x5c02c803d0012 0x55c11982108027 0x2ac060883f0026)) (q (w 0x5c02c803d0012 0x39c09084c48027 0x24201ec475004a 0x5442c880bf0322) (w 0x5b400b82590196 0x8cc23a803d004a 0xd201ec46b0026 0xd60ab810b08ee))) (q (q (w 0xe2009c0130e1e 0x1b43a38477003e 0xf438781570026 0x1654009c01708d6) (w 0xf6080872e8073 0x1d6c10e802f01b5 0x16c29e803d079a 0x14c02b402f86c6)) (q (w 0x11616680770556 0x178c2dc80a90679 0x16619b85e280af 0x16435f846b00ad) (w 0xaac029805f0a46 0x15e13982cd0682 0xc742eb82430089 0xaa022c0570572)))) (q (q (q (w 0x61401540578132 0x22410c85e3013a 0x175a02cc0170b4e 0x940c28707000e) (w 0x1642fd8037014e 0x3341b4804f0b96 0x2e42918577095e 0x44402f8041001a)) (q (w 0x17cc0ae81710b2a 0x16e400b85a70002 0x127410a8216800f 0x61405280a1013a) (w 0x4606780d30022 0x169c02c85fb014e 0x17ea027c595002e 0xac2f1883d014e))) (q (q (w 0x1b1c04e40598be6 0x13c02c818504aa 0x17c29185950be6 0x1042bb80430cd6) (w 0x169c000800d095e 0x2242f1404f802e 0x148c2bb84af00ae 0x402f8041001a)) (q (w 0x17ec10c80170b4e 0x5c2d385f3002a 0x1cb200ac1dd009e 0x4a439e81590e06) (w 0x10c335805782ae 0x169c00081dd002a 0x1c2dc804f002e 0x1c0ab804e802b))))) (q (q (q (q (w 0x1b407840598b72 0xde00b80370e96 0x33401b85590039 0xc39e81590e06) (w 0x169c00080590252 0x1c2dc804f002e 0x13c00a82370de6 0xca001c5b9000e)) (q (w 0x95438180ad014e 0x4066875f0392 0x56400b85a70b72 0x16e400080430cd6) (w 0x2041fe85d6800f 0x56406681c900ee 0x169c021866b000e 0x1e2dc8001002e))) (q (q (w 0x14381802b0169 0x33407881c904aa 0x46c00381590002 0x169c021866b02ae) (w 0x16e40008003002e 0x19ac02b80c50192 0x169c2dc80010086 0x1a404d4005802e)) (q (w 0x18c2dc80890bc6 0x1092003c0170b4e 0x56c0ae810b0792 0x2040e480cd02b2) (w 0x15dc29e80070bae 0x16c291866b095e 0x17c021800d0082 0x5c2d385fb05da)))) (w 0x17cc2fa82ab00a6 0xf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,516155),(1,16175153338),(2,1053944579198672952),(3,9298240005716936351800),(5,93698208146205584587636758),(6,3539006),(7,1139547611030298790),(8,4243233054552609906727),(9,8523359635190152790131),(11,183),(15,16913219647),(16,508963937866727472),(17,108208048306936699987476518),(18,15705333875),(19,1657386792527724592),(20,14630215707),(21,1794162),(23,170160293405085875411640460468573473980456),(24,8634112117639263797286),(26,76171182126832593644421295),(28,8523359635189950996526),(29,1532018),(30,4612194984015327379516),(31,279253966913945622),(32,3383358),(33,3440702),(34,14161666199),(36,8892384588656890847323),(41,639039),(42,222656406372358),(47,3506238),(49,14429937839),(55,1925234),(56,4243233078742872473638),(61,1135044010798555251),(63,131953543487662),(75,563012079788113946),(78,481918149437308975),(83,2072690),(88,4243030392569445408790),(92,279249568330498086),(97,222104838832168),(107,517946946456313882),(109,4243237584543737692202),(111,8043748803866770071667),(113,4243165518152533000218),(117,8523413684433464967302),(122,103371201321300479884058679),(132,16912965695),(149,1035930730847658123),(152,111829881547431942942285874),(154,124523344187269095199424524),(155,7583965263),(170,16107814993),(183,132505379922118),(206,56826413423925238221193362),(242,1414234198319259698),(254,139100570378413),(255,1414163272303001642),(293,117659959246987),(298,11437499272096421175334),(311,128658296430691),(330,16107552817),(334,9298244509318241714379),(343,1053962173465280650),(353,1121499123365044392),(367,1531994),(374,138554573144173),(376,1687599),(378,4612194984014454964272),(394,1540278906820018198),(436,126456051392551),(487,4612194984016132833342),(530,4612194984014522073136),(538,1661884893925785638),(550,1523775),(552,1794111),(575,4612208498113751007292),(592,222652312666118),(599,3547451),(618,102816686661805),(623,3547447),(633,1540278906820018231),(636,136355549855849),(649,3449175),(651,3514711),(663,3449191),(665,136901815558313),(679,136901815607472),(684,16643465271),(686,3449203),(711,851283145722814630),(715,102816082608283),(787,136901546647657),(818,56826413423925238221193367),(821,3449143),(826,127005338452103),(836,11437499272096421175318),(838,12550627462),(840,132503769120943),(852,127005875364010),(862,131955959652550),(863,16913219677),(866,139104932790453),(875,41376927422658410936198717563786805270),(881,1918659564040838266886),(888,1053944579131490459),(896,14429667475),(897,1261591),(902,69823804979453883109982342),(906,12685009069),(907,11745444009),(919,14020088508102268911676),(931,16644751449),(933,9298280541963685331113),(1008,1612416766616059942),(1013,128106460790951),(1023,132505379938511),(1034,1139547610493157557),(1044,14429667463),(1062,70730646931632093517660294),(1064,11437733490063571353655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523274 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x2042dc80b1014d 0x5c2d385d708d6 0x1bc200ac2ab00a6 0x10c381866b10a2) (w 0x18c2dc8185007e 0x5c2d38015014e 0xb7a00ac2ab00a6 0x1c00ec0030092)) (q (w 0x1092003c0150bf6 0xd42fd815d0212 0x740aa85f50be6 0xbd200ac0070bf6) (w 0x16e4002800102ba 0x17cc00e85f5002a 0x562fd80070b96 0xf4407c80550185))) (q (q (w 0x1a24013825500f2 0x15340d180a7009a 0x10401080cb0cd6 0x5740b681690086) (w 0x1400085f502aa 0x5423585b90006 0x169c2f980070b96 0xe2440a4005802e)) (q (w 0x5740b680210196 0x16e400081dd03fa 0x1400b85a70ab2 0x11ac00185f5026e) (w 0x30c02684a0800f 0x7fc01680a1021e 0x1c11b821301ae 0x140ee81e103be)))) (q (q (q (w 0x42f9800d095e 0x16e400b85a7030a 0x79438b400788d6 0x1fac22f40158a66) (w 0x1b14221800f0d7a 0x1c2e580150196 0x12bc2ac80a7030a 0x16e40018001001a)) (q (w 0x5c2d3846b03fa 0x2a003c00503ba 0x27c0ff87030216 0x3406b866b095e) (w 0x16e410c81850086 0x1c2fd80170b4e 0x11dc35f400b80a6 0x5c42f885f5005e))) (q (q (w 0x18c26a82c30026 0x7742f9800b03f2 0x7842ac80070bf6 0x1400b85a703be) (w 0x17d2005c14900a6 0x16e40018219007a 0x2c015803b0d7e 0x1c2fd85f300a6)) (q (w 0x11fc31383ce8017 0x410c85f502aa 0x62f985b90006 0x1c2fd81dd0076) (w 0x1400b85a70ab2 0x10d2007c00b0556 0x5742128027037e 0x8dc2fa82ed02aa))))) (q (q (q (q (w 0x9bc10f82470d22 0x4c2eb80cb0be2 0x17ec0ee806309aa 0x1400b85a7000e) (w 0x3c2f9800b0556 0x77400582ab0002 0x169c2ac80070bf6 0x163a000c005002e)) (q (w 0x91c0848071019a 0x36a005c5f30b96 0x14c3a5810b05da 0x17c400582ab02ae) (w 0x175c0b685f300f6 0x1564299822900c6 0x31c00380c5000a 0xec00b85a70002))) (q (q (w 0x31c06285330452 0x5c2d385590002 0x1132000c007000a 0x114400f400588d6) (w 0x1e02f8005800a 0x102005c0050019 0x70c18a400d800a 0x38a007c00500e2)) (q (w 0x140e44013800a 0x760028042802b 0x109200fc0050dad 0x1405c4021800a) (w 0xae0028030804f 0x175a002c00501b5 0x1dc00a402d81ea 0x7741218022805f)))) (q (q (q (w 0x1dc0228015063e 0x8e08c8594802b 0xa423380970bf5 0x16e42fa818508e6) (w 0x44400880268063 0x16e40008595052a 0xa2008c0310be6 0x44037402988e6)) (q (w 0x4600880a68063 0x5ec0c181350dc5 0x1440258047019e 0x340108027013a) (w 0xbb410c85b90222 0x165414a80110bf6 0x17cc2dc85f50002 0x119c00140018062))) (q (q (w 0x1bc01480d68023 0x16e400885fb0432 0x1652000c0010006 0x52407540038e2a) (w 0x860a4870c8023 0x1652013c5970b29 0x52403f40298d52 0xce09585948063)) (q (w 0x165201ac6750b29 0x42d3403780c6 0x1f8414e4001802e 0x1ffc0b782b50486) (w 0xfe2358000807b 0x12020c4750001 0x162f985f105da 0x2021c21f0001)))))) (q (q (q (q (w 0x2bc00040458166 0x1260558000808f 0x2025c4770001 0x8c000403b8076) (w 0x13634680008047 0x2013c0270001 0x674000404f8cca 0xce019800080a3)) (q (w 0x201bc0370001 0x9c06040018072 0xabc426801b0032 0xdc02580410066) (w 0x4c416a800e8037 0x178c2f985cb048e 0x144c2ae85a70be2 0x1042eb801b003a))) (q (q (w 0x5c01d80370096 0x304001804e801f 0x8c01a80088007 0xc0248047001e) (w 0xdc00080c90046 0xa2001c03b001e 0xc01b80010046 0x153a000c03b001e)) (q (w 0xaba001c0430062 0x30400c80410096 0x3e04680de8013 0xba00cc2f10001) (w 0x3042d383690ab2 0xc10980508037 0x142fa872f0216 0x1afc00685770bf6)))) (q (q (q (w 0xaa001c0170be6 0x5c1b4800309f2 0x94010803f0096 0x20a402080170002) (w 0xcb400a40038032 0xda42f880c1007a 0x14bc00584df0b4e 0x94010803f003a)) (q (w 0x20a402080170002 0x137c00d80030032 0x401280210016 0x640208829002e) (w 0x3c02640038e02 0xe00c8003008a 0x13ca002c0170495 0x90c2d385e305aa))) (q (q (w 0x1c28b80250022 0xc2eb80410002 0x7a005c04b002e 0xb5419387470102) (w 0xac2f1802d0712 0x145c2d3836904de 0x12c00585d7000e 0xc0008041002e)) (q (w 0xc00c80050012 0x1afc00985e28003 0x175c000809f008a 0x1d8003007e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h48 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3909 u48 48) u72 72) u112 112)
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u14 := (R (R (R Z3952 u48 48) u78 78) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2523274 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1470 u61 61),(R (R Z2906 u119 119) u128 128),Z4155⟩,⟨(R u12 Z522 12),Z1880,(R Z3200 u61 61),(R u12 Z522 12)⟩,⟨(R u82 Z998 82),Z2172,Z3660,(R u82 Z998 82)⟩,⟨Z1245,(R (R Z2641 u119 119) u123 123),Z3880,Z1245⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R u96 Z1528 96),Z2948,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u14 Z624 14),(R u98 Z1943 98),Z3325,(R u14 Z624 14)⟩,⟨Z1063,(R (R Z2219 u111 111) u123 123),Z3738,Z1063⟩,⟨(R Z1287 u81 81),Z2680,Z4034,(R Z1287 u81 81)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3003,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u8 Z2027 8),Z3496,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R u125 Z2319 125),Z3806,(R u82 Z1115 82)⟩,⟨Z1349,(R u125 Z2734 125),Z4062,Z1349⟩⟩,⟨⟨(R u65 Z441 65),(R u34 Z1810 34),(R (R Z3120 u123 123) u128 128),(R u65 Z441 65)⟩,⟨Z952,(R Z2114 u97 97),Z3589,Z952⟩,⟨(R u8 Z1188 8),Z2488,Z3842,(R u8 Z1188 8)⟩,⟨(R u12 Z1402 12),Z2794,Z4123,(R u12 Z1402 12)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u125 Z1482 125),(R (R Z2910 u119 119) u128 128),Z4160⟩,⟨(R u79 Z551 79),Z1893,(R u125 Z3212 125),(R u79 Z551 79)⟩,⟨(R u82 Z1011 82),Z2181,Z3686,(R u82 Z1011 82)⟩,⟨Z1254,Z2647,Z3884,Z1254⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1551 u78 78),(R Z2962 u123 123),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u14 Z628 14),Z1955,Z3333,(R u14 Z628 14)⟩,⟨(R Z1074 u81 81),(R u12 Z2233 12),Z3763,(R Z1074 u81 81)⟩,⟨(R u18 Z1303 18),Z2691,Z4044,(R u18 Z1303 18)⟩⟩,⟨⟨(R u8 (R u7 Z304 7) 8),Z1765,Z3071,(R u8 (R u7 Z304 7) 8)⟩,⟨(R u82 Z910 82),(R (R Z2059 u72 72) u112 112),Z3527,(R u82 Z910 82)⟩,⟨Z1129,Z2329,Z3817,Z1129⟩,⟨(R Z1366 u59 59),(R Z2749 u119 119),Z4104,(R Z1366 u59 59)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1827 98),(R u127 (R u125 Z3153 125) 127),(R u65 Z449 65)⟩,⟨Z963,(R u34 Z2125 34),Z3595,Z963⟩,⟨(R u96 Z1210 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3859,(R u96 Z1210 96)⟩,⟨(R u96 Z1421 96),Z2859,Z4129,(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1494 u95 95),Z2922,Z4164⟩,⟨(R Z562 u76 76),(R u34 Z1910 34),(R u63 Z3236 63),(R Z562 u76 76)⟩,⟨Z1038,(R Z2193 u59 59),Z3718,Z1038⟩,⟨Z1267,Z2655,Z4018,Z1267⟩⟩,⟨⟨(R u65 Z225 65),(R u96 (R u80 Z1644 80) 96),Z2971,(R u65 Z225 65)⟩,⟨(R u79 Z659 79),(R (R Z2005 u111 111) u119 119),Z3341,(R u79 Z659 79)⟩,⟨(R u18 Z1083 18),(R (R Z2271 u76 76) u112 112),Z3789,(R u18 Z1083 18)⟩,⟨(R u82 Z1319 82),Z2700,Z4049,(R u82 Z1319 82)⟩⟩,⟨⟨(R u8 (R u7 Z357 7) 8),Z1780,(R Z3094 u59 59),(R u8 (R u7 Z357 7) 8)⟩,⟨Z924,Z2070,Z3540,Z924⟩,⟨Z1156,(R (R Z2377 u78 78) u112 112),Z3828,Z1156⟩,⟨Z1381,Z2757,Z4111,Z1381⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u98 Z1839 98),(R u127 (R u125 Z3163 125) 127),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z967 u81 81),(R u98 Z2148 98),Z3632,(R Z967 u81 81)⟩,⟨(R u96 Z1217 96),Z2604,Z3864,(R u96 Z1217 96)⟩,⟨Z1429,(R Z2880 u55 55),(R (R Z4135 u48 48) u112 112),Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u14 Z1510 14),(R (R Z2938 u59 59) u61 61),(R u65 Z129 65)⟩,⟨(R (R u12 Z588 12) u16 16),(R u98 Z1932 98),(R u63 Z3266 63),(R (R u12 Z588 12) u16 16)⟩,⟨Z1051,Z2200,Z3724,Z1051⟩,⟨(R Z1282 u81 81),(R Z2671 u50 50),Z4029,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2991 u50 50),(R u65 Z239 65)⟩,⟨(R u14 Z678 14),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3456,(R u14 Z678 14)⟩,⟨(R u82 Z1107 82),(R Z2299 u61 61),Z3800,(R u82 Z1107 82)⟩,⟨(R u82 Z1332 82),(R (R Z2721 u55 55) u61 61),(R (R Z4056 u48 48) u112 112),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1794 u97 97),Z3113,(R u1 Z423 1)⟩,⟨(R Z940 u17 17),(R Z2086 u33 33),Z3575,(R Z940 u17 17)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u63 Z2394 63),Z3833,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2768,Z4118,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u12 Z515 12),Z1866,(R u125 Z3175 125),(R u12 Z515 12)⟩,⟨(R u18 Z974 18),(R u98 Z2158 98),Z3639,(R u18 Z974 18)⟩,⟨Z1235,(R (R Z2620 u55 55) u59 59),Z3874,Z1235⟩,⟨Z1447,Z2897,(R (R Z4139 u48 48) u112 112),Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1471 u61 61),(R (R Z2907 u119 119) u128 128),Z4156⟩,⟨Z528,Z1881,(R Z3201 u61 61),Z528⟩,⟨(R u82 Z1000 82),Z2174,Z3665,(R u82 Z1000 82)⟩,⟨Z1247,(R (R Z2642 u119 119) u123 123),Z3881,Z1247⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R u96 Z1530 96),(R u125 Z2955 125),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u14 Z625 14),(R u98 Z1944 98),Z3327,(R u14 Z625 14)⟩,⟨Z1064,(R (R Z2221 u111 111) u123 123),Z3739,Z1064⟩,⟨Z1288,Z2681,Z4038,Z1288⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1746,Z3004,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u8 Z2030 8),Z3498,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1120 82),(R u125 Z2321 125),Z3809,(R u82 Z1120 82)⟩,⟨Z1355,(R u125 Z2735 125),Z4063,Z1355⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1811 34),(R (R Z3122 u123 123) u128 128),(R u65 Z443 65)⟩,⟨Z960,(R Z2115 u97 97),Z3591,Z960⟩,⟨(R u8 Z1192 8),Z2499,Z3848,(R u8 Z1192 8)⟩,⟨(R u12 Z1404 12),Z2795,(R (R Z4124 u48 48) u112 112),(R u12 Z1404 12)⟩⟩⟩,⟨⟨⟨Z88,Z1490,(R Z2911 u128 128),Z4161⟩,⟨(R u79 Z555 79),Z1894,Z3221,(R u79 Z555 79)⟩,⟨Z1023,Z2183,Z3697,Z1023⟩,⟨Z1262,Z2652,Z3885,Z1262⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u63 Z1566 63),Z2965,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u79 Z656 79),Z1958,Z3335,(R u79 Z656 79)⟩,⟨(R Z1075 u81 81),(R u12 Z2239 12),Z3784,(R Z1075 u81 81)⟩,⟨(R u18 Z1306 18),(R Z2696 u114 114),Z4045,(R u18 Z1306 18)⟩⟩,⟨⟨(R u8 (R u7 Z306 7) 8),(R Z1768 u33 33),Z3089,(R u8 (R u7 Z306 7) 8)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2063 u72 72) u112 112),Z3536,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u7 Z1135 7),(R u14 Z2339 14),Z3823,(R u7 Z1135 7)⟩,⟨(R Z1367 u59 59),Z2753,(R (R Z4105 u48 48) u112 112),(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1828 98),(R u127 (R u125 Z3154 125) 127),(R u65 Z450 65)⟩,⟨(R Z964 u81 81),(R u34 Z2126 34),Z3596,(R Z964 u81 81)⟩,⟨Z1212,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3860,Z1212⟩,⟨Z1424,Z2870,Z4130,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1500,(R (R Z2933 u59 59) u61 61),Z4165⟩,⟨(R u12 Z568 12),(R u34 Z1911 34),(R u63 Z3246 63),(R u12 Z568 12)⟩,⟨Z1039,(R Z2195 u59 59),Z3719,Z1039⟩,⟨Z1273,Z2656,Z4024,Z1273⟩⟩,⟨⟨(R u65 Z227 65),(R u96 (R u80 Z1646 80) 96),Z2972,(R u65 Z227 65)⟩,⟨(R u79 Z660 79),(R (R Z2006 u71 71) u111 111),Z3436,(R u79 Z660 79)⟩,⟨(R u18 Z1089 18),(R (R Z2275 u76 76) u112 112),Z3791,(R u18 Z1089 18)⟩,⟨(R u82 Z1323 82),Z2706,Z4053,(R u82 Z1323 82)⟩⟩,⟨⟨(R u8 (R u7 Z359 7) 8),Z1789,(R Z3096 u59 59),(R u8 (R u7 Z359 7) 8)⟩,⟨Z934,Z2074,Z3543,Z934⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2378 u78 78) u112 112),Z3829,(R (R Z1176 u71 71) u95 95)⟩,⟨(R Z1388 u95 95),Z2761,Z4112,(R Z1388 u95 95)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z1852,(R u127 (R u125 Z3164 125) 127),(R u14 (R u12 Z472 12) 14)⟩,⟨Z970,(R u98 Z2151 98),Z3633,Z970⟩,⟨(R u96 Z1223 96),(R (R Z2615 u55 55) u59 59),Z3866,(R u96 Z1223 96)⟩,⟨(R u96 Z1433 96),(R Z2881 u55 55),(R (R Z4136 u48 48) u112 112),(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u14 Z1519 14),(R u125 Z2944 125),(R u65 Z130 65)⟩,⟨(R (R u12 Z590 12) u16 16),(R u98 Z1936 98),(R u63 Z3269 63),(R (R u12 Z590 12) u16 16)⟩,⟨Z1052,Z2205,Z3733,Z1052⟩,⟨(R Z1283 u81 81),(R Z2673 u50 50),Z4031,(R Z1283 u81 81)⟩⟩,⟨⟨(R Z244 u71 71),(R u98 Z1735 98),Z2992,(R Z244 u71 71)⟩,⟨(R (R u14 Z694 14) u16 16),Z2011,Z3488,(R (R u14 Z694 14) u16 16)⟩,⟨(R u82 Z1109 82),(R Z2300 u61 61),Z3801,(R u82 Z1109 82)⟩,⟨Z1337,(R (R Z2722 u55 55) u61 61),Z4059,Z1337⟩⟩,⟨⟨(R u1 Z424 1),(R Z1795 u97 97),Z3117,(R u1 Z424 1)⟩,⟨Z948,Z2093,Z3577,Z948⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u63 Z2396 63),Z3835,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2779 u50 50),Z4119,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u12 Z516 12),Z1867,Z3177,(R u12 Z516 12)⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),Z3641,(R u18 Z983 18)⟩,⟨Z1236,Z2624,Z3875,Z1236⟩,⟨Z1455,Z2898,(R (R Z4140 u48 48) u112 112),Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1473 u61 61),(R Z2908 u119 119),Z4157⟩,⟨Z532,Z1882,(R u125 Z3208 125),Z532⟩,⟨(R u82 Z1007 82),Z2177,Z3683,(R u82 Z1007 82)⟩,⟨Z1248,(R (R Z2645 u119 119) u123 123),Z3882,Z1248⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u96 Z1539 96),(R u125 Z2956 125),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u14 Z626 14),(R u98 Z1948 98),Z3328,(R u14 Z626 14)⟩,⟨Z1065,(R (R Z2222 u111 111) u123 123),Z3756,Z1065⟩,⟨(R u18 Z1293 18),Z2682,Z4040,(R u18 Z1293 18)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z1752,Z3007,(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R u82 Z906 82),Z2040,Z3517,(R u82 Z906 82)⟩,⟨(R u82 Z1121 82),(R u125 Z2322 125),Z3810,(R u82 Z1121 82)⟩,⟨(R Z1363 u59 59),(R u125 Z2744 125),Z4064,(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z446 65),Z1824,(R u127 (R u125 Z3151 125) 127),(R u65 Z446 65)⟩,⟨Z961,Z2117,Z3593,Z961⟩,⟨(R u8 Z1198 8),Z2525,Z3854,(R u8 Z1198 8)⟩,⟨(R u12 Z1410 12),Z2799,Z4127,(R u12 Z1410 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 Z1492 125),Z2912,Z4162⟩,⟨(R u79 Z556 79),(R Z1903 u97 97),(R Z3229 u128 128),(R u79 Z556 79)⟩,⟨Z1027,Z2185,Z3703,Z1027⟩,⟨Z1264,Z2653,Z3886,Z1264⟩⟩,⟨⟨(R u1 Z211 1),(R u63 Z1568 63),Z2966,(R u1 Z211 1)⟩,⟨(R u79 Z657 79),(R Z1979 u55 55),Z3337,(R u79 Z657 79)⟩,⟨Z1076,Z2252,Z3786,Z1076⟩,⟨(R u18 Z1308 18),(R Z2697 u114 114),Z4046,(R u18 Z1308 18)⟩⟩,⟨⟨(R u8 (R u7 Z307 7) 8),Z1777,(R Z3092 u59 59),(R u8 (R u7 Z307 7) 8)⟩,⟨Z917,Z2064,Z3538,Z917⟩,⟨Z1140,(R u14 Z2348 14),Z3826,Z1140⟩,⟨Z1370,Z2755,Z4108,Z1370⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1836 98),(R u127 (R u125 Z3161 125) 127),(R u65 Z452 65)⟩,⟨(R Z965 u81 81),(R u34 Z2134 34),Z3613,(R Z965 u81 81)⟩,⟨(R u96 Z1213 96),Z2594,Z3861,(R u96 Z1213 96)⟩,⟨(R u96 Z1425 96),Z2871,Z4131,(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u14 Z1506 14),(R (R Z2934 u59 59) u61 61),Z4166⟩,⟨(R u12 Z573 12),(R u34 Z1916 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u12 Z573 12)⟩,⟨Z1043,(R Z2196 u59 59),Z3721,Z1043⟩,⟨Z1274,Z2664,(R (R Z4025 u48 48) u112 112),Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u80 Z1649 80) 96),Z2977,(R u65 Z237 65)⟩,⟨(R Z669 u78 78),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3437,(R Z669 u78 78)⟩,⟨Z1100,Z2276,Z3792,Z1100⟩,⟨(R u82 Z1325 82),Z2707,Z4054,(R u82 Z1325 82)⟩⟩,⟨⟨Z406,Z1790,Z3111,Z406⟩,⟨Z935,Z2076,Z3572,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2379 u78 78) u112 112),Z3830,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2762,Z4113,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z1854,(R u127 (R u125 Z3165 125) 127),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R u18 Z971 18),(R u98 Z2154 98),Z3635,(R u18 Z971 18)⟩,⟨(R u96 Z1226 96),(R (R Z2616 u55 55) u59 59),Z3868,(R u96 Z1226 96)⟩,⟨(R u96 Z1438 96),(R Z2883 u55 55),(R (R Z4137 u48 48) u112 112),(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R u14 Z1520 14),(R u125 Z2945 125),(R Z139 u71 71)⟩,⟨(R (R u12 Z591 12) u16 16),(R u98 Z1937 98),Z3317,(R (R u12 Z591 12) u16 16)⟩,⟨Z1053,Z2211,Z3735,Z1053⟩,⟨(R Z1285 u81 81),Z2678,Z4032,(R Z1285 u81 81)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R u98 Z1736 98),Z2994,(R u14 (R u8 Z249 8) 14)⟩,⟨(R (R u14 Z695 14) u16 16),Z2014,Z3491,(R (R u14 Z695 14) u16 16)⟩,⟨(R u82 Z1113 82),(R Z2302 u61 61),Z3803,(R u82 Z1113 82)⟩,⟨Z1341,(R (R Z2724 u55 55) u61 61),Z4060,Z1341⟩⟩,⟨⟨(R u65 Z434 65),(R Z1796 u97 97),(R (R Z3118 u123 123) u128 128),(R u65 Z434 65)⟩,⟨Z950,Z2106,Z3578,Z950⟩,⟨Z1182,(R u63 Z2399 63),Z3837,Z1182⟩,⟨Z1394,Z2782,Z4120,Z1394⟩⟩,⟨⟨(R u12 Z520 12),Z1872,(R Z3198 u61 61),(R u12 Z520 12)⟩,⟨(R u18 Z985 18),Z2170,Z3644,(R u18 Z985 18)⟩,⟨Z1239,Z2630,Z3877,Z1239⟩,⟨Z1458,Z2901,Z4153,Z1458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u125 Z1480 125),(R (R Z2909 u119 119) u128 128),Z4158⟩,⟨(R u79 Z550 79),Z1892,(R u125 Z3210 125),(R u79 Z550 79)⟩,⟨(R u82 Z1009 82),Z2179,Z3684,(R u82 Z1009 82)⟩,⟨Z1251,(R (R Z2646 u119 119) u123 123),Z3883,Z1251⟩⟩,⟨⟨Z194,(R u96 Z1541 96),(R u125 Z2957 125),Z194⟩,⟨(R u14 Z627 14),(R u98 Z1949 98),Z3331,(R u14 Z627 14)⟩,⟨(R Z1071 u81 81),Z2223,Z3757,(R Z1071 u81 81)⟩,⟨(R u18 Z1299 18),Z2690,(R (R Z4041 u48 48) u112 112),(R u18 Z1299 18)⟩⟩,⟨⟨(R u8 (R u7 Z303 7) 8),Z1763,(R Z3016 u114 114),(R u8 (R u7 Z303 7) 8)⟩,⟨(R u82 Z907 82),Z2043,Z3524,(R u82 Z907 82)⟩,⟨Z1126,(R Z2324 u111 111),Z3813,Z1126⟩,⟨(R Z1364 u59 59),(R u125 Z2746 125),Z4103,(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1826 98),(R u127 (R u125 Z3152 125) 127),(R u65 Z447 65)⟩,⟨Z962,(R u34 Z2122 34),Z3594,Z962⟩,⟨(R u8 Z1201 8),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3858,(R u8 Z1201 8)⟩,⟨(R u12 Z1414 12),(R Z2804 u114 114),Z4128,(R u12 Z1414 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 Z1493 125),Z2920,Z4163⟩,⟨(R u79 Z557 79),Z1905,(R u63 Z3235 63),(R u79 Z557 79)⟩,⟨Z1032,(R Z2191 u59 59),Z3716,Z1032⟩,⟨Z1265,Z2654,Z4017,Z1265⟩⟩,⟨⟨(R u1 Z213 1),(R u63 Z1571 63),Z2968,(R u1 Z213 1)⟩,⟨(R u79 Z658 79),Z1985,Z3339,(R u79 Z658 79)⟩,⟨(R u18 Z1081 18),Z2257,Z3787,(R u18 Z1081 18)⟩,⟨(R u82 Z1316 82),(R Z2699 u114 114),Z4047,(R u82 Z1316 82)⟩⟩,⟨⟨(R u8 (R u7 Z310 7) 8),Z1778,(R Z3093 u59 59),(R u8 (R u7 Z310 7) 8)⟩,⟨Z922,Z2067,Z3539,Z922⟩,⟨(R Z1151 u55 55),(R u14 Z2349 14),Z3827,(R Z1151 u55 55)⟩,⟨Z1375,Z2756,Z4109,Z1375⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u98 Z1837 98),(R u127 (R u125 Z3162 125) 127),(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z966 u81 81),(R u98 Z2145 98),Z3620,(R Z966 u81 81)⟩,⟨Z1215,Z2598,Z3862,Z1215⟩,⟨(R u96 Z1427 96),Z2872,Z4132,(R u96 Z1427 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u14 Z1508 14),(R (R Z2935 u59 59) u61 61),Z4167⟩,⟨(R (R u12 Z586 12) u16 16),(R u34 Z1922 34),(R u63 Z3265 63),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1044 u17 17),Z2198,Z3722,(R Z1044 u17 17)⟩,⟨Z1277,Z2665,Z4028,Z1277⟩⟩,⟨⟨(R u65 Z238 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2978,(R u65 Z238 65)⟩,⟨(R u14 Z677 14),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3439,(R u14 Z677 14)⟩,⟨(R u82 Z1103 82),(R Z2297 u61 61),Z3799,(R u82 Z1103 82)⟩,⟨(R u82 Z1329 82),Z2710,Z4055,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1791,Z3112,(R u1 Z421 1)⟩,⟨Z936,Z2083,Z3574,Z936⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2381 u78 78) u112 112),Z3832,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2767,(R (R Z4115 u48 48) u112 112),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z512,Z1860,(R u127 (R u125 Z3166 125) 127),Z512⟩,⟨(R u18 Z972 18),(R u98 Z2157 98),Z3637,(R u18 Z972 18)⟩,⟨(R Z1231 u72 72),(R (R Z2619 u55 55) u59 59),Z3873,(R Z1231 u72 72)⟩,⟨(R Z1444 u76 76),(R Z2884 u55 55),(R (R Z4138 u48 48) u112 112),(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R u96 Z1527 96),Z2946,(R u12 (R u8 Z146 8) 12)⟩,⟨Z618,(R u98 Z1942 98),Z3318,Z618⟩,⟨Z1057,(R (R Z2217 u111 111) u123 123),Z3737,Z1057⟩,⟨(R Z1286 u81 81),Z2679,Z4033,(R Z1286 u81 81)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R u98 Z1739 98),Z2995,(R u14 (R u8 Z261 8) 14)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u8 Z2021 8),Z3495,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1114 82),Z2311,Z3805,(R u82 Z1114 82)⟩,⟨Z1346,(R (R Z2726 u55 55) u61 61),Z4061,Z1346⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1802 34),(R (R Z3119 u123 123) u128 128),(R u65 Z437 65)⟩,⟨Z951,(R Z2112 u97 97),Z3579,Z951⟩,⟨(R u8 Z1185 8),(R (R Z2404 u15 15) u48 48),Z3840,(R u8 Z1185 8)⟩,⟨(R u12 Z1397 12),Z2783,Z4121,(R u12 Z1397 12)⟩⟩,⟨⟨(R u12 Z521 12),(R Z1874 u33 33),(R Z3199 u61 61),(R u12 Z521 12)⟩,⟨(R u82 Z997 82),Z2171,Z3658,(R u82 Z997 82)⟩,⟨Z1242,Z2636,Z3879,Z1242⟩,⟨(R Z1469 u61 61),Z2904,Z4154,(R Z1469 u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
