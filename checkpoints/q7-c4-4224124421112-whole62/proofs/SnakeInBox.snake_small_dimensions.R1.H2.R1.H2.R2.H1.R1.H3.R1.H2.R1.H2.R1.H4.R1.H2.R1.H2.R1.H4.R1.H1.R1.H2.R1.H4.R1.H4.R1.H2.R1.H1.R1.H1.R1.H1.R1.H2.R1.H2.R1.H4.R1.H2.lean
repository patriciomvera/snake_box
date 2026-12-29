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
private def s2577650 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981347) (lf 90119) (lf 90119)) (lf 32439284424723) (lf 1744981) (lf 16980484285)) (node (node (lf 5570207763) (lf 16912449603) (lf 5570207763) (lf 5570207763)) (lf 66524279136297) (lf 14832795852) (lf 3506487)) (node (lf 10478164998020038557708) (lf 696393) (lf 136904835915945) (lf 3457383)) (node (lf 58827831894059) (lf 1679437) (lf 1666395641519816754) (lf 15704342544))) (node (node (node (lf 319495) (lf 133052584837166) (lf 319495) (lf 319495)) (lf 8929061900174174208146) (lf 1761367) (lf 3195139)) (node (node (lf 1220629) (lf 128657222615126) (lf 1220629) (lf 1220629)) (lf 33539064487963) (lf 1859683) (lf 3178821)) (node (lf 1417385) (lf 56630687899719) (lf 15906726059) (lf 3285391)) (node (lf 1417261) (lf 15906611405) (lf 68727329415253) (lf 1875992))) (node (node (node (lf 614411) (lf 138550679928886) (lf 614411) (lf 614411)) (lf 12685090997) (lf 118211594469526) (lf 3277079)) (node (node (lf 14429642899) (lf 16107044965) (lf 14429642899) (lf 14429642899)) (lf 33539064504349) (lf 1941733) (lf 3457359)) (node (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 110016824868412175078228012) (lf 3424633)) (node (lf 1433647) (lf 5436465169) (lf 9298262528114529304756) (lf 737308))) (node (node (node (lf 3154255883) (lf 14362894422) (lf 3154255883) (lf 3154255883)) (lf 11437233557518980268054) (lf 136354006204616) (lf 3162411)) (node (node (lf 50029725442067) (lf 138554169589866) (lf 50029725442067) (lf 50029725442067)) (lf 4228309039) (lf 66528037642343) (lf 3490139)) (node (lf 3825606697) (lf 15638143177) (lf 13577380161132188794928) (lf 3539327)) (node (lf 62125695688721) (lf 63228026200147) (lf 2072819) (lf 1335363)))) (node (node (node (node (lf 9518817198302440800262) (lf 100067235512366) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 92487031301390908245950482) (lf 6241853525) (lf 1056863)) (node (node (lf 5570256915) (lf 13825253454) (lf 5570256915) (lf 5570256915)) (lf 11511025036863824265240) (lf 778327) (lf 3359035)) (node (lf 352291) (lf 1679555) (lf 9150634525732254580904) (lf 3309929)) (node (lf 90068884478223274941366282) (lf 6241787981) (lf 16443662547) (lf 16912449552))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 4094074931) (lf 47834326425623) (lf 3326211)) (node (node (lf 12080816274) (lf 138552827412566) (lf 12080816274) (lf 12080816274)) (lf 11584834534455804051482) (lf 106994141370980030466244642) (lf 3342661)) (node (lf 1876141) (lf 56630687883271) (lf 1062978719843958954) (lf 3457393)) (node (lf 4094042157) (lf 5436465223) (lf 68727329169461) (lf 16241279000))) (node (node (node (lf 10403029131) (lf 117660227125306) (lf 10403029131) (lf 10403029131)) (lf 9002857885867424759956) (lf 8120901719) (lf 3391773)) (node (node (lf 14429905047) (lf 16643981413) (lf 14429905047) (lf 14429905047)) (lf 68723570860061) (lf 1612345848116297798) (lf 3342675)) (node (lf 127005875314855) (lf 5973286983) (lf 132507057873069) (lf 3187075)) (node (lf 11142112670088899674150) (lf 7583965257) (lf 13872528070710125199416) (lf 15704342556))) (node (node (node (lf 5301985297) (lf 1597541) (lf 5301985297) (lf 5301985297)) (lf 101717107957911) (lf 12765570287955624935450) (lf 3457327)) (node (node (lf 50031738707979) (lf 136355683172466) (lf 50031738707979) (lf 50031738707979)) (lf 1515697) (lf 66527500754985) (lf 3408225)) (node (lf 11879653543) (lf 58829979623499) (lf 132506789224625) (lf 1335312)) (node (lf 11879702701) (lf 50033618214931) (lf 1990843) (lf 14362001443)))) (node (node (node (node (lf 1597575) (lf 113261375242286) (lf 1597575) (lf 1597575)) (lf 133602945179827) (lf 102762974726248130400632852) (lf 8658067577)) (node (node (lf 14161191059) (lf 131955220676686) (lf 14161191059) (lf 14161191059)) (lf 12416639145) (lf 6241853521) (lf 3506491)) (node (lf 1400995) (lf 1745101) (lf 59930565173291) (lf 3441003)) (node (lf 102815948431499) (lf 7315496973) (lf 16309313747) (lf 12214255640))) (node (node (node (lf 1122313) (lf 12214550582) (lf 1122313) (lf 1122313)) (lf 7852204085) (lf 12617996332616565440534) (lf 3514795)) (node (node (lf 30238247673875) (lf 15704342618) (lf 30238247673875) (lf 30238247673875)) (lf 12685107379) (lf 8929278099347788546210) (lf 3342663)) (node (lf 30239724216359) (lf 118211393167559) (lf 62129722712109) (lf 3391859)) (node (lf 11879686315) (lf 114363102478534) (lf 139104933028083) (lf 1335324))) (node (node (node (lf 13624500363) (lf 126456320278586) (lf 13624500363) (lf 13624500363)) (lf 34638441930791) (lf 5973286937) (lf 3195173)) (node (node (lf 48929945346057) (lf 128658296356966) (lf 48929945346057) (lf 48929945346057)) (lf 12685107381) (lf 128108608643239) (lf 3424599)) (node (lf 127005875298439) (lf 7047094345) (lf 139104127393965) (lf 3416479)) (node (lf 96768768688294) (lf 132505178595529) (lf 136905641238713) (lf 16912449564))) (node (node (node (lf 1216014781417340934) (lf 15704342595) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 101167352135846) (lf 6241869901) (lf 3162419)) (node (lf 102264984453258) (lf 614467) (lf 62129453998121) (lf 3514795)) (node (lf 15637815465) (lf 58829174300683) (lf 132506990543024) (lf 548880)) (node (lf 16174686383) (lf 102158438002440724053245970) (lf 68727329366077) (lf 1335397)))) (node (node (node (node (lf 1335443) (lf 15369355310) (lf 1335443) (lf 1335443)) (lf 133602945163411) (lf 14832836821) (lf 1056889)) (node (node (lf 12013756563) (lf 14362034262) (lf 12013756563) (lf 12013756563)) (lf 16711622825) (lf 1585337443887579224) (lf 3277119)) (node (lf 10773348927599370633250) (lf 1630279) (lf 1630362445917274154) (lf 3178861)) (node (lf 6862972516324592599178) (lf 15906480331) (lf 2007157) (lf 13825064984))) (node (node (node (lf 1138699) (lf 128655075131446) (lf 1138699) (lf 1138699)) (lf 12416622771) (lf 118211661586583) (lf 3326223)) (node (node (lf 47832447000599) (lf 16912449626) (lf 47832447000599) (lf 47832447000599)) (lf 12550824091) (lf 893029) (lf 3342667)) (node (lf 56628540203047) (lf 118211393151111) (lf 68727060930637) (lf 3309941)) (node (lf 15906250925) (lf 1712209) (lf 139104933028053) (lf 548892))) (node (node (node (lf 42333143965709) (lf 136351925076026) (lf 42333143965709) (lf 42333143965709)) (lf 34638307680279) (lf 136903762043081) (lf 3326245)) (node (node (lf 10330573028832560988168) (lf 138553901154406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16980091053) (lf 127558852821158) (lf 3211609)) (node (lf 8486322021408760414342) (lf 14564270279) (lf 70926084186217) (lf 3408255)) (node (lf 1450033) (lf 131955422757064) (lf 136905574121656) (lf 12215148598))) (node (node (node (lf 5436219409) (lf 16241279043) (lf 5436219409) (lf 5436219409)) (lf 1515577) (lf 6241820701) (lf 3359031)) (node (lf 10478020865789331144716) (lf 1663171) (lf 136905372803303) (lf 3342691)) (node (lf 32438747504683) (lf 129206509478091) (lf 64329148555347) (lf 737296)) (node (lf 1466419) (lf 1089988771796639938) (lf 14020102025498287898684) (lf 15704809578))))) (node (node (node (node (node (lf 286727) (lf 16644333688) (lf 286727) (lf 286727)) (lf 63225878470707) (lf 5973385299) (lf 16980353213)) (node (node (lf 1812127763) (lf 16913031292) (lf 1812127763) (lf 1812127763)) (lf 66524279136281) (lf 16913244372) (lf 3522871)) (node (lf 1269911) (lf 827469) (lf 136905372803273) (lf 3506535)) (node (lf 58827026554891) (lf 5436448843) (lf 1666395641519685682) (lf 16107044880))) (node (node (node (lf 581639) (lf 136351119769646) (lf 581639) (lf 581639)) (lf 8929061901273685835922) (lf 48934106587207) (lf 3227907)) (node (node (lf 15944596496403) (lf 131955757547606) (lf 15944596496403) (lf 15944596496403)) (lf 33539064422427) (lf 63229100089443) (lf 3195205)) (node (lf 1482921) (lf 56630687948871) (lf 130307900137643) (lf 3375473)) (node (lf 3288703019) (lf 8707854109071898132620) (lf 68727329415221) (lf 15435874328))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 12416622741) (lf 1777753) (lf 3490073)) (node (node (lf 118209782145171) (lf 16108003440) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860085) (lf 2007269) (lf 3490127)) (node (lf 100617059377319) (lf 8486466154191170060422) (lf 110016824881924623227781164) (lf 3449251)) (node (lf 3288719403) (lf 62127843434513) (lf 2039929) (lf 827420))) (node (node (node (lf 5301739531) (lf 737347) (lf 5301739531) (lf 5301739531)) (lf 11437260579666835849238) (lf 52232909840411) (lf 3309867)) (node (node (lf 32437539397643) (lf 133057014022256) (lf 32437539397643) (lf 32437539397643)) (lf 1432179320012849198) (lf 62129454243913) (lf 3539291)) (node (lf 7046832169) (lf 1663051) (lf 13577380161131920359472) (lf 196624)) (node (lf 62125695672337) (lf 50033483997203) (lf 2072811) (lf 1597603)))) (node (node (node (node (lf 1138823) (lf 102266258800686) (lf 1138823) (lf 1138823)) (lf 92487031319405306755432466) (lf 7852466261) (lf 1056831)) (node (node (lf 5570453523) (lf 15369617486) (lf 5570453523) (lf 5570453523)) (lf 11511308765289616048152) (lf 778319) (lf 3391803)) (node (lf 417827) (lf 1679561) (lf 9150666052578913616040) (lf 3342697)) (node (lf 102816082665643) (lf 7315529805) (lf 16443662515) (lf 229400))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (lf 7852171315) (lf 12617996333166656897094) (lf 3350935)) (node (node (lf 14228299922) (lf 827482) (lf 14228299922) (lf 14228299922)) (lf 11584834534455803985946) (lf 133606435250403) (lf 3162439)) (node (lf 1876149) (lf 98530627489893313900199942) (lf 1941613) (lf 3482023)) (node (lf 7315267629) (lf 12322848423588720623686) (lf 112434528969722038816768052) (lf 16643981336))) (node (node (node (lf 13624254603) (lf 12482986042) (lf 13624254603) (lf 13624254603)) (lf 1499191) (lf 5973401625) (lf 3490077)) (node (node (lf 963870385950048390) (lf 16644874360) (lf 963870385950048390) (lf 963870385950048390)) (lf 68723570810909) (lf 1612345848116297766) (lf 3391829)) (node (lf 100617059360903) (lf 7047028807) (lf 139104396091597) (lf 3219847)) (node (lf 97318524510375) (lf 5436416017) (lf 13872528070710125068344) (lf 16107044892))) (node (node (node (lf 5301985291) (lf 1876163) (lf 5301985291) (lf 5301985291)) (lf 101717107859607) (lf 12765570287405265141786) (lf 3506479)) (node (node (lf 10404224881745549475850) (lf 138554706460786) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 12617973936) (lf 57731273269289) (lf 3440993)) (node (lf 12416524455) (lf 58829040082955) (lf 132506990739664) (lf 11677319184)) (node (lf 132503030849709) (lf 63227757748243) (lf 1925307) (lf 14362632278)))) (node (node (node (node (lf 1204363) (lf 117659421818926) (lf 1204363) (lf 1204363)) (lf 102816485367955) (lf 14564368595) (lf 8658067569)) (node (node (lf 10403111059) (lf 133054732320846) (lf 10403111059) (lf 10403111059)) (lf 16711622839) (lf 8657805393) (lf 3522875)) (node (lf 1466531) (lf 1876173) (lf 59930564976683) (lf 3457387)) (node (lf 102816082649227) (lf 100344827939109294114947084) (lf 16309313715) (lf 12482723864))) (node (node (node (lf 13745036271623) (lf 12214640694) (lf 13745036271623) (lf 13745036271623)) (lf 7852236853) (lf 119311441748167) (lf 3547567)) (node (node (lf 47830433718291) (lf 16107044954) (lf 47830433718291) (lf 47830433718291)) (lf 12685107371) (lf 1876069) (lf 3424585)) (node (lf 56628003282983) (lf 127007486189767) (lf 68726792478797) (lf 3424627)) (node (lf 12684992683) (lf 13960339658) (lf 136905641320661) (lf 11677319196))) (node (node (node (lf 909820593553113227) (lf 128655343566906) (lf 909820593553113227) (lf 909820593553113227)) (lf 34638441930775) (lf 8120901657) (lf 3227941)) (node (node (lf 48932092846103) (lf 131956831289446) (lf 48932092846103) (lf 48932092846103)) (lf 12685107373) (lf 128108608413863) (lf 3473751)) (node (lf 6715398561535624495238) (lf 7047028745) (lf 9298240007368016167116) (lf 3506557)) (node (lf 11812593834) (lf 114912791199944) (lf 136905641107641) (lf 11677319203))) (node (node (node (lf 1140957193) (lf 15705071722) (lf 1140957193) (lf 1140957193)) (lf 101167352135830) (lf 8389369947) (lf 3277107)) (node (lf 33537051025429) (lf 680003) (lf 108807456308923179341512744) (lf 3539297)) (node (lf 15637881001) (lf 58829979607051) (lf 132506722107568) (lf 1597456)) (node (lf 16174686381) (lf 133605092925651) (lf 14020102025498824900700) (lf 15435874339)))) (node (node (node (node (lf 1597587) (lf 126455514972206) (lf 1597587) (lf 1597587)) (lf 6863008549520194945170) (lf 16443449557) (lf 1056881)) (node (node (lf 14161240211) (lf 14362124374) (lf 14161240211) (lf 14161240211)) (lf 1116994424628740264) (lf 1585337443887579216) (lf 3309887)) (node (lf 1384611) (lf 47834058006599) (lf 1630361895557480490) (lf 3244397)) (node (lf 8633859947400709554314) (lf 14832771277) (lf 68727597867123) (lf 14362001432))) (node (node (node (lf 5033271307) (lf 131953610063926) (lf 5033271307) (lf 5033271307)) (lf 12685058227) (lf 118761685926086) (lf 3457297)) (node (node (lf 47832446984199) (lf 15436914790) (lf 47832446984199) (lf 47832446984199)) (lf 12550758555) (lf 958565) (lf 3391821)) (node (lf 56628003266567) (lf 127007486173319) (lf 68727060930605) (lf 3342709)) (node (lf 15906349229) (lf 5436465229) (lf 139104933028021) (lf 1597468))) (node (node (node (lf 11543879818) (lf 138550948364346) (lf 11543879818) (lf 11543879818)) (lf 34638307581975) (lf 119311374647496) (lf 3162407)) (node (node (lf 10330573028832560971784) (lf 131957099724906) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1135011022429913260) (lf 127558852591782) (lf 3359067)) (node (lf 1384489) (lf 15638012103) (lf 62129722695729) (lf 3441023)) (node (lf 26941189365777) (lf 1728595) (lf 136905573990584) (lf 12482723875))) (node (node (node (lf 26939175837705) (lf 16241942642) (lf 26939175837705) (lf 26939175837705)) (lf 31339772813337) (lf 8389369933) (lf 3408183)) (node (lf 10478164980977407000588) (lf 1728707) (lf 132506789404873) (lf 3359079)) (node (lf 58827026571307) (lf 113813212455051) (lf 64329148424243) (lf 827408)) (node (lf 32439284441139) (lf 963886882651390098) (lf 16980549869) (lf 16107044899))))) (node (node (node (node (node (lf 548871) (lf 16912449571) (lf 548871) (lf 548871)) (lf 63225610002451) (lf 7852433491) (lf 139104664527037)) (node (node (lf 5570224147) (lf 117661569302606) (lf 5570224147) (lf 5570224147)) (lf 66524279119897) (lf 16913244364) (lf 3211577)) (node (lf 1261718) (lf 11953940565911115726914) (lf 136905372803241) (lf 3539303)) (node (lf 58827831861259) (lf 6241755211) (lf 1666395090623021106) (lf 16241278992))) (node (node (node (lf 2617434119) (lf 138550143057966) (lf 2617434119) (lf 2617434119)) (lf 1482805) (lf 48934106587159) (lf 3260675)) (node (node (lf 29139004497941) (lf 133055269191766) (lf 29139004497941) (lf 29139004497941)) (lf 32439015923739) (lf 106993846205060452603936802) (lf 3260741)) (node (lf 1876137) (lf 47834057990151) (lf 15772442795) (lf 3408241)) (node (lf 4094009387) (lf 1695823) (lf 68727597867093) (lf 15704342552))) (node (node (node (lf 5033385995) (lf 13087752250) (lf 5033385995) (lf 5033385995)) (lf 16443187381) (lf 5973401685) (lf 3522841)) (node (node (lf 12282159239) (lf 16241279077) (lf 12282159239) (lf 12282159239)) (lf 33539064438813) (lf 1892455) (lf 3162451)) (node (lf 127005338443943) (lf 1646665) (lf 139104396091627) (lf 3506553)) (node (lf 3288719399) (lf 7583965261) (lf 66528306077753) (lf 1875996))) (node (node (node (lf 3154255879) (lf 1597530) (lf 3154255879) (lf 3154255879)) (lf 11437260579116744491030) (lf 12765570287955625001034) (lf 3408175)) (node (node (lf 50029725442059) (lf 136355548954736) (lf 50029725442059) (lf 50029725442059)) (lf 1548473) (lf 62129454243881) (lf 3318163)) (node (lf 7046897705) (lf 50033081294923) (lf 132507057856721) (lf 229392)) (node (lf 62125695639569) (lf 63227623530515) (lf 2072763) (lf 13825064995)))) (node (node (node (node (lf 1204359) (lf 11677491246) (lf 1204359) (lf 1204359)) (lf 102816619602099) (lf 7852499029) (lf 778303)) (node (node (lf 10134659219) (lf 126457662455886) (lf 10134659219) (lf 10134659219)) (lf 12416639157) (lf 6376087639) (lf 3440955)) (node (lf 811043) (lf 1745097) (lf 1925227) (lf 3359083)) (node (lf 96218878664843) (lf 5436448781) (lf 134706483716307) (lf 1335320))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (lf 4094107701) (lf 12617996333166656897046) (lf 3449251)) (node (node (lf 14228553877) (lf 1876058) (lf 14228553877) (lf 14228553877)) (lf 11584825526706189451290) (lf 8634112179769926238370) (lf 3211591)) (node (lf 1026919682631073954) (lf 98531217785703672605851654) (lf 68727060930667) (lf 3506545)) (node (lf 7315365933) (lf 114912858300615) (lf 112434676543674628493180980) (lf 16912449560))) (node (node (node (lf 11476885643) (lf 12483076154) (lf 11476885643) (lf 11476885643)) (lf 34638441930803) (lf 66526426882073) (lf 3522845)) (node (node (lf 31337759301653) (lf 16912449637) (lf 31337759301653) (lf 31337759301653)) (lf 68723570745373) (lf 1612345848116068390) (lf 3359063)) (node (lf 127005875364007) (lf 4899528713) (lf 139104396091565) (lf 3375485)) (node (lf 96768768688294) (lf 7583965201) (lf 13872528070709319761976) (lf 16241279004))) (node (node (node (lf 5301985287) (lf 15435874371) (lf 5301985287) (lf 5301985287)) (lf 100617327796375) (lf 1810525) (lf 3522863)) (node (node (lf 12550627475) (lf 138555109113976) (lf 12550627475) (lf 12550627475)) (lf 1597507) (lf 66528037642313) (lf 3473761)) (node (lf 15637749927) (lf 58829979639883) (lf 132506990739632) (lf 12214255632)) (node (lf 11879702697) (lf 63228026183699) (lf 138554707361978) (lf 737315)))) (node (node (node (node (lf 1335435) (lf 11677679662) (lf 1335435) (lf 1335435)) (lf 102816619585683) (lf 14832804051) (lf 1056893)) (node (node (lf 12013723795) (lf 136353267253326) (lf 12013723795) (lf 12013723795)) (lf 136901614297257) (lf 12987084340327049003088) (lf 3277117)) (node (lf 1859747) (lf 1876181) (lf 1630362445917470794) (lf 3506539)) (node (lf 129205167055019) (lf 14027432139) (lf 16309182643) (lf 548888))) (node (node (node (lf 22541666230281) (lf 15369420854) (lf 22541666230281) (lf 22541666230281)) (lf 7852171285) (lf 119311441748119) (lf 3383707)) (node (node (lf 30238247673863) (lf 16241279066) (lf 30238247673863) (lf 30238247673863)) (lf 102816351084699) (lf 827491) (lf 3539273)) (node (lf 56628540153895) (lf 127008023060679) (lf 68726792478765) (lf 3178869)) (node (lf 15906218155) (lf 13960339654) (lf 136905641320629) (lf 12214255644))) (node (node (node (lf 15944059559947) (lf 131953878499386) (lf 15944059559947) (lf 15944059559947)) (lf 31339772698647) (lf 103972048106303450790821912) (lf 3260709)) (node (node (lf 10330573011789929414664) (lf 133056342933606) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16980091067) (lf 127008828350631) (lf 3490135)) (node (lf 8486322024707362447522) (lf 99135754527527676485877768) (lf 9298226494919463764140) (lf 3359103)) (node (lf 11812593830) (lf 131955422773452) (lf 136904835801273) (lf 11678277678))) (node (node (node (lf 3288473613) (lf 16107044931) (lf 3288473613) (lf 3288473613)) (lf 101167352037526) (lf 6241869853) (lf 3309875)) (node (lf 51131384569883) (lf 811075) (lf 108807751456828358694338600) (lf 3162467)) (node (lf 8560118009301034123400) (lf 99739700883462732043010058) (lf 1085497268139327664) (lf 13825064976)) (node (lf 16174686377) (lf 133604958691475) (lf 14020102025498824900668) (lf 15436374118)))) (node (node (node (node (lf 873787397950750854) (lf 128654538260526) (lf 873787397950750854) (lf 873787397950750854)) (lf 8929061901273753084066) (lf 14564368533) (lf 3162371)) (node (node (lf 14161436819) (lf 15369683030) (lf 14161436819) (lf 14161436819)) (lf 1531963) (lf 1585337443887546448) (lf 3350935)) (node (lf 1417379) (lf 56630151028807) (lf 15906726115) (lf 3309933)) (node (lf 8633913990596238000266) (lf 15906513101) (lf 66528306159701) (lf 737304))) (node (node (node (lf 221195) (lf 133053121708086) (lf 221195) (lf 221195)) (lf 12148170901) (lf 118761685926038) (lf 3490065)) (node (node (lf 10256777044238822162438) (lf 15704342629) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 846779546229620890) (lf 1876195) (lf 3457357)) (node (lf 56628540137479) (lf 127008023044231) (lf 68726792233005) (lf 3252619)) (node (lf 15906218125) (lf 5436465225) (lf 136905641074869) (lf 13825064988))) (node (node (node (lf 13691363466) (lf 13826023502) (lf 13691363466) (lf 13691363466)) (lf 11437260579666835947558) (lf 136354006221012) (lf 3211559)) (node (node (lf 1269787) (lf 133056611369066) (lf 1269787) (lf 1269787)) (lf 4228341815) (lf 127008761233574) (lf 3391835)) (node (lf 3825541159) (lf 14564335817) (lf 13577380161132188991568) (lf 3473791)) (node (lf 26941189333009) (lf 50033618231379) (lf 136904768684216) (lf 12483584058))) (node (node (node (lf 10035389090457605734408) (lf 16643981379) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 66524279136309) (lf 6241755165) (lf 3424567)) (node (lf 10478164998020038606868) (lf 1859779) (lf 132506789404841) (lf 3408231)) (node (lf 58827831877675) (lf 129206509461643) (lf 63228563054643) (lf 1875984)) (node (lf 63225610018867) (lf 1089987672217763986) (lf 16980549821) (lf 16107462768))))) (node (node (node (node (node (lf 155659) (lf 16912769148) (lf 155659) (lf 155659)) (lf 92484965266054652776169490) (lf 5704933397) (lf 1139544861982818492)) (node (node (lf 3422773267) (lf 13825163342) (lf 3422773267) (lf 3422773267)) (lf 66524279021593) (lf 778331) (lf 3277113)) (node (lf 319523) (lf 1646787) (lf 8855486620552901755048) (lf 3211625)) (node (lf 90067113590792198824411146) (lf 7315497035) (lf 16443662563) (lf 16643981328))) (node (node (node (lf 4764917767) (lf 102266795671606) (lf 4764917767) (lf 4764917767)) (lf 3825639475) (lf 48934106488855) (lf 3293443)) (node (node (lf 46731190542357) (lf 136353804124246) (lf 46731190542357) (lf 46731190542357)) (lf 11584834534455804051498) (lf 106994141352965631956762658) (lf 3293509)) (node (lf 1482925) (lf 56630151012359) (lf 15772246187) (lf 3441009)) (node (lf 7315234859) (lf 5436465227) (lf 68727597867061) (lf 16107044888))) (node (node (node (lf 5033517067) (lf 113262180548666) (lf 5033517067) (lf 5033517067)) (lf 16443220149) (lf 5973401673) (lf 3244315)) (node (node (lf 14429642887) (lf 16242221170) (lf 14429642887) (lf 14429642887)) (lf 68723570860077) (lf 57731273252903) (lf 3277139)) (node (lf 100616656707719) (lf 5436416071) (lf 132507057873101) (lf 3539321)) (node (lf 3154468903) (lf 5436448785) (lf 13872528070710125199448) (lf 15435874332))) (node (node (node (lf 5301739527) (lf 1876035) (lf 5301739527) (lf 5301739527)) (lf 101717107957927) (lf 12765570287955625000986) (lf 3440943)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 1548465) (lf 66527500755017) (lf 3375457)) (node (lf 7046766601) (lf 58829174317131) (lf 132507057856689) (lf 286736)) (node (lf 11215841098488869093392) (lf 63228026216531) (lf 1990891) (lf 13825761358)))) (node (node (node (node (lf 1335431) (lf 13087653934) (lf 1335431) (lf 1335431)) (lf 100617462112403) (lf 7852433429) (lf 210015311609918)) (node (node (lf 10403094675) (lf 128656685744206) (lf 10403094675) (lf 10403094675)) (lf 136901614297269) (lf 6376087631) (lf 3473723)) (node (lf 1368227) (lf 1876169) (lf 59930565173323) (lf 3391851)) (node (lf 129204361732267) (lf 7315628109) (lf 134706483585203) (lf 11677319192))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 3825639445) (lf 12617996333166656798742) (lf 3482023)) (node (node (lf 1237015) (lf 15435874394) (lf 1237015) (lf 1237015)) (lf 11584834533905444192282) (lf 8929260084949279064226) (lf 3260743)) (node (lf 1368103) (lf 98531217821732469624815622) (lf 62129722712141) (lf 3359091)) (node (lf 7315234829) (lf 114363102478534) (lf 112434676557187076642734132) (lf 286748))) (node (node (node (lf 13624369291) (lf 15369453626) (lf 13624369291) (lf 13624369291)) (lf 31339772796951) (lf 5973385241) (lf 3178789)) (node (node (lf 31337759301641) (lf 16913309820) (lf 31337759301641) (lf 31337759301641)) (lf 11658900734476825231388) (lf 1612345298024710182) (lf 3408215)) (node (lf 127005338427527) (lf 5973352521) (lf 132507057627309) (lf 3391869)) (node (lf 96768768688294) (lf 132505178595533) (lf 136905641238745) (lf 16643981340))) (node (node (node (lf 1215997189231296518) (lf 15436636262) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 828762948696850582) (lf 6241869909) (lf 3211569)) (node (lf 12550627467) (lf 581699) (lf 66528037642281) (lf 3490145)) (node (lf 12416589993) (lf 50033081278475) (lf 1085497268139327664) (lf 12482723856)) (node (lf 132503030849705) (lf 102157552558725185994768402) (lf 2072701) (lf 1335386)))) (node (node (node (node (lf 1597579) (lf 11677769774) (lf 1597579) (lf 1597579)) (lf 133603213631667) (lf 16443416787) (lf 8658034801)) (node (node (lf 14161207443) (lf 138552290541646) (lf 14161207443) (lf 14161207443)) (lf 16711622837) (lf 1585318752055656528) (lf 3162431)) (node (lf 335907) (lf 1026937276964864194) (lf 1630362445917470762) (lf 3539307)) (node (lf 129204361715851) (lf 14832738507) (lf 1099011914909499570) (lf 1597464))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 93091568025198314593337364) (lf 119311441649815) (lf 3244303)) (node (node (lf 47830433718279) (lf 16643981402) (lf 47830433718279) (lf 47830433718279)) (lf 12550824107) (lf 860261) (lf 3162443)) (node (lf 30239724199943) (lf 127008023109831) (lf 59930564993069) (lf 3277173)) (node (lf 12685025453) (lf 13893189830) (lf 134706483601589) (lf 12482723868))) (node (node (node (lf 24740957921293) (lf 133053390143546) (lf 24740957921293) (lf 24740957921293)) (lf 34638307680295) (lf 136903762043093) (lf 3309861)) (node (node (lf 10330573028832560988180) (lf 136354877866086) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16980091061) (lf 127558852821190) (lf 3539287)) (node (lf 8486285992611741450374) (lf 14027399367) (lf 1974385) (lf 3383707)) (node (lf 11745444006) (lf 131955422773448) (lf 136905574121688) (lf 12214255651))) (node (node (node (lf 3288473609) (lf 16107724912) (lf 3288473609) (lf 3288473609)) (lf 100617260679318) (lf 68725718605853) (lf 3506485)) (node (lf 51131384569869) (lf 1630403) (lf 108807751488355205353373736) (lf 3309923)) (node (lf 1400875) (lf 99740291179273090748661770) (lf 1990771) (lf 14362001424)) (node (lf 1080961229026328744) (lf 133605092909203) (lf 14020102025498824769596) (lf 15704342563)))) (node (node (node (node (lf 188423) (lf 131953073193006) (lf 188423) (lf 188423)) (lf 8929043885775664726162) (lf 9003002018649834406036) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638710399027) (lf 1585337443753328720) (lf 3547567)) (node (lf 1482915) (lf 43435608825863) (lf 15906726091) (lf 3342701)) (node (lf 8633913991695749628042) (lf 14027432077) (lf 66528306159669) (lf 827416))) (node (node (node (lf 352267) (lf 136351656640566) (lf 352267) (lf 352267)) (lf 16443154611) (lf 118761685827734) (lf 3522833)) (node (node (lf 12282159251) (lf 15705350250) (lf 12282159251) (lf 12282159251)) (lf 1548349) (lf 1908965) (lf 3359055)) (node (lf 88858040197222780681601030) (lf 7896134315035445444742) (lf 110016382146554406048989228) (lf 3375481)) (node (lf 8707709976289488486540) (lf 7583965263) (lf 139104664330421) (lf 14362001436))) (node (node (node (lf 13691617421) (lf 14362001475) (lf 13691617421) (lf 13691617421)) (lf 11437260579666835947542) (lf 136354006221000) (lf 3309863)) (node (node (lf 32437539397651) (lf 136355146301546) (lf 32437539397651) (lf 32437539397651)) (lf 4228341807) (lf 1908841) (lf 3440987)) (node (lf 7046766631) (lf 15638077641) (lf 13577380161132188991536) (lf 3506559)) (node (lf 62125695688745) (lf 63227757764691) (lf 1121530463204868280) (lf 1597475))) (node (node (node (lf 1204243) (lf 16644595832) (lf 1204243) (lf 1204243)) (lf 31339772715033) (lf 8389369885) (lf 3473719)) (node (lf 10478164998020038606860) (lf 630857) (lf 136904835915977) (lf 3424615)) (node (lf 32438747488267) (lf 1053954476615417994) (lf 1666395641519816786) (lf 15435874320)) (node (lf 63225878454323) (lf 1089988771729391762) (lf 16980484317) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa2a0c4b90a81 0x23c61df88ef8916 0x23ce17782f50991 0x23d6083810d0995) (w 0xeca47bc35d062d 0xd5c1d948f98772 0x1d5c37d48fb876e 0x23fe3a1866691fb)) (q (w 0x240e0e489018dfe 0x1e9a482c4530f45 0x235a483c8e508a6 0x1d0c3a04905920a) (w 0x1d043a187269213 0x24361ae84609217 0x1baa487c4ab09ad 0x1d063a089118e86))) (q (q (w 0x24562e58913893a 0x183a48bc4e10b8d 0x1cfa48cc6350eaa 0x1d5c373491b8eae) (w 0x247e3ab8754923b 0x1274490c60f0dce 0x1a263ab86889247 0xf343bf49258dce)) (q (w 0x1b9432b492791a6 0x24a618281190d4e 0x133c495c62f0e01 0x247e48f873e925b) (w 0x24c648b892f8c1e 0xeda48dc91b0cf1 0x5b428549338632 0x24de1ca88f6926b)))) (q (q (q (w 0xe541da4939876a 0x24f63ab87229277 0x1bc431e493f8eaa 0x250609c81c88c7b) (w 0x1f2a4a1c3b90769 0x183a4a2c8b308ea 0x18cc3b049478ebe 0x24cc21749498c1e)) (q (w 0x253618c83b49297 0x2bc139494f8856 0x254e1e6849c92a3 0x255624384891131) (w 0x22ba49cc939076d 0x19c24abc899066e 0x82432786718e92 0x32408242098232))) (q (q (w 0xd6c269850892b3 0x25761bd83ae92b7 0xb0c2fa495f879e 0x15b24b0c6110b4e) (w 0x157a4b1c573073a 0x10fa0efc1df09de 0x1bea4b2c35706ba 0x242c2af46fb927a)) (q (w 0x184429684e10b9a 0xd041e78316927b 0x7ac0e9496786ae 0x86a4b5c18f12d3) (w 0x53426c496d8472 0x1d3c3a886e892df 0x21843f5801c92e3 0x25d631a874c92e7))))) (q (q (q (q (w 0x1b024bbc6f10ddd 0x1bc436146c18e56 0x25e6316867c8d87 0x1b9c36dc7570db5) (w 0x25f6318869092f7 0x1b82345c7510d15 0x1fbc00e497d92fa 0x1b6c3a647ef90ca)) (q (w 0x201c441801c92ff 0x21143ee801c9303 0x260e19b83ae8fbb 0x1a0a3adc75b0c1d) (w 0x18bc33449499292 0x261624388ac8cd3 0x19e24c3c4871171 0x18c434049898eae))) (q (q (w 0x262e3a186d08c63 0x1cfc366c7570d99 0x20ac3ec801c931b 0x263e395875c8fb3) (w 0x74a336c6330cd9 0x1b343734991831a 0x26563a8874e9327 0x4b24cbc16d0259)) (q (w 0x201c412899983d2 0x7b4412499b919e 0x1fac096499b9336 0x1a8418247eb913a) (w 0x233c403812c933b 0x4643158658900f 0x19660c981d68c57 0x26624cfc5b10bb5)))) (q (q (q (w 0x16d44cb499983da 0x43c2ed85dd0986 0x268624387ee932f 0x268e087811304ed) (w 0x269607780ed0fdd 0x11024d3c0ef0209 0xbaa4d4c2f705f6 0x1a2c33d49ab83e2)) (q (w 0x26be13282a9135b 0x7524d8c971093d 0x26d60f889b3829a 0x1afa4dbc4890935) (w 0x26e637386bf8eae 0x1b3c4ddc7510db9 0xed24dfc467137b 0xcc41da49c1866e))) (q (q (w 0x20940f888e69387 0x271e2d885d6938b 0x1b4a4e4c619107d 0x23fc33e49cb9256) (w 0xd0e17b834291ff 0x75a4e6c14d09b5 0xf9c45749cf829a 0xbf426e49d191aa)) (q (w 0x138426649d385ee 0x1f54407801c93ab 0x26a44d1801c93af 0x21743f3801c9347) (w 0x276630c88d68fcf 0x15ba4edc19303a5 0x55a2b7c3cf0a9e 0xd7c2844157821e)))))) (q (q (q (q (q (w 0x8824eec5710ada 0x7524efc23f0b16 0x1d7a4f0c14303da 0x1864472475f8de2) (w 0x130c2ec49e38c36 0xd842b949e5897e 0xe541ec49e786ba 0x27a61da83b706ba)) (q (w 0x208a4f5c62f0e51 0xf624f6c8130892 0x1c324f7c30d0622 0x242c2e6470d8eae) (w 0xb240c082aa9217 0x484093829a93e3 0x27d60ec81d493e7 0x1a34399c7430e65))) (q (q (w 0x1d5e3ab872e93ef 0x15524fcc52b0ad9 0x5cc2b9856d073a 0xce41da49fb824a) (w 0x20c409c88ae93fb 0x28063ab872293ff 0x1cc4501c7510cf5 0x1cbe4ba872e940b)) (q (w 0x17324bac741093d 0x30400e4a078e7e 0x13042aa4a09818e 0x2496492849e8aab) (w 0x24ca505c18b03a5 0x1d2430e493386c6 0x464004864f141b 0x28460bd8183141f)))) (q (q (q (w 0x172a509c59d0b95 0x1d443984a1588a6 0x28660ec8570942f 0x18342c08a0504c9) (w 0x1cc43a886fc940b 0x187c30e80089437 0x187e1ab83428c3b 0x1c9250ec68b0df9)) (q (w 0xb41da4a1f932a 0x288e2cd85829443 0x80c15389ad04c9 0x246e48d85cc944b) (w 0xedc30fc61f0765 0x28a60d8819c944f 0x552515c7510cc9 0xb6c1754155821e))) (q (q (w 0x48c517c1f5145b 0x6044114a318242 0x122c4434a3390b2 0xf4418b4a35890e) (w 0x183410182ae946f 0x18ce31986929473 0x17da349c59b0bed 0x182451dc47f0592)) (q (w 0x28561418a14947b 0x285251fc0c10209 0x4124bac45312ea 0x4e42674a41815e) (w 0x45425e84ae9487 0x2916344874c895f 0x19fa523c47f0be5 0xdf41db4a498c5e))))) (q (q (q (q (w 0x15c41af83d29497 0x1d042e64a4d8ada 0x158a528c49f149f 0x1732529c3cd03c2) (w 0x6540e94a5589c2 0x242e485856294af 0x1cc252cc2030b09 0x1cac38947319456)) (q (w 0x146c515c68f0e27 0x6cc0db81d294b7 0x297e0b481d294bb 0x28e2524ca490e01) (w 0x4e40c084cf143a 0x80c1544a618946 0x29960c0851894c7 0x19ec387c7510e1d))) (q (q (w 0x29a6141879a94cf 0xed2535c29105d5 0x18cc1534a6d87a2 0x29c627d856a94df) (w 0x3b4539c4871095 0x29de24388ae94eb 0x1b1253cc4871161 0x29ee35086c58e92)) (q (w 0x29461e684e114a1 0x225a35bc7490d6d 0x137c2e64a7d8b36 0x2952540c57314ff) (w 0x14b42fc4a558c12 0x2a1601581049507 0x27c121841d0159 0x2b604c8104813f)))) (q (q (q (w 0x1bfa121c52d0ac1 0xcdc1db46ff8e86 0xac0178440950f 0x2a2e20c83169513) (w 0x2a361cd8965087a 0x10fa547c04d03a5 0xeda548c02b005e 0x14442af4a93805e)) (q (w 0x142254ac1c90996 0x2a5e2b5857102e2 0x72254cc3390881 0x2a6e13188ff91fe) (w 0x286236eca030db9 0x7e413b4a038a56 0x177412285c09433 0x6cc0e64a9d8bae))) (q (q (w 0xeb61d6843a953f 0x98a550c04f0765 0x175a551c4cd1492 0x17cc552c4df0b32) (w 0x1824391874d0abe 0x2aa626f85dc954f 0x1c8c33387011529 0x19fc31a862d0c5e)) (q (w 0x138413186790cfa 0x4e430686090506 0x176c0b985068c5b 0x1bec266462f8bae) (w 0x75a31ac6090ac6 0xbdc1db4679832e 0x9cc0b581568cfb 0x1e3400e46fb84ee))))))) (q (q (q (q (q (q (w 0xbe433e478d8f2e 0x2450686a08cfb 0xdc01986a1860a 0x35c06c80a70146) (w 0x7ec1008a0e8f2f 0x46e08d801c83f7 0x22da506c4df0bb1 0x22bc45988b10c5a)) (q (w 0x1efa316c8150f3a 0x99254ac89901ce 0x12f425648ff91fe 0x2aae1ac833e895b) (w 0x120e24183110909 0x176a242c6f10e59 0x2662556c5d702e6 0x83c1394aaf851a))) (q (q (w 0x26664cc8aaf1563 0x247e307891f0b95 0x248424c4aaf8b36 0x2ad64dd87589567) (w 0x11cc55bc60f08ca 0x36255cc4870c2a 0x97a55dc035050e 0xf9c10184670dba)) (q (w 0xdbc35046dd85ba 0xd5c26d4abd86ca 0xa942c24abf86be 0x7d42b64ac18a36) (w 0x2b1629685149587 0x1272563c4f90ae5 0x1a82564c42f1326 0x15ca565c3e907ba)))) (q (q (q (w 0x153c18b4acd89be 0xff2567c9e70ada 0x244c2e64ad18bce 0x2b4e270891388a6) (w 0x11a256ac3370881 0x297c0eb4ad788e6 0x2b661b183b294bf 0x2b6e233897b0931)) (q (w 0xddc314869d0d71 0x12143774add8012 0x138c1e4855c890b 0x2b864a4825e95bf) (w 0x2b8e24e89b90755 0x18c612f86310da9 0x1b4636889110931 0x1362488c3bf0ab9))) (q (q (w 0x1262572c14909fa 0x5a40ab4ae788a6 0x183c3af86d495d3 0x2bae3ac860e8ebf) (w 0x2baa576c47f1565 0x17cc577c74f0ea2 0x2bce2398ab295e3 0x1d663a787510eb1)) (q (w 0x1262354c6a90609 0x1d3e3a787510dd2 0x1c0257ac02f09b1 0x1384264860f131e) (w 0xee424d4701903e 0x2bde2b285d6931f 0x2b2257cc2830b99 0x247424a4afb8172))))) (q (q (q (q (w 0x1bc436a47558eaa 0x183c3ac85f88dab 0x247631987608eb3 0x17e257ec60f055e) (w 0x291616482a9148a 0x10f2341c69f0d05 0xaa257fc43b005a 0xecc4084b018592)) (q (w 0x157424284949607 0x2c1e1e98572960b 0x1bbc37887530bf1 0x2c260fa82ea8ddf) (w 0x10ea585c68304c9 0x126a586caff0682 0x110c21d4b0f877e 0x9cc01581569623))) (q (q (w 0x25ec24d4b1384e2 0x1cac376849c962b 0x2c5e2ae87298e52 0x132249fc93f0c1d) (w 0x262c2164b1989c2 0x5ac2ee4b1b8dd6 0x136258ec50109b2 0x17ca58fc5010292)) (q (w 0xcfa590c55d143e 0x2c8e26b84d9005e 0x1372592c33b09b9 0x175a49ac4d7126a) (w 0xdf41d94b2789f2 0x2cae1dc8ad89653 0x1f5640787d51411 0x1774504c16d0a0d)))) (q (q (q (w 0x10bc4c98494965b 0x1a9e3538304965f 0x183a598c7410b8d 0xf3c1d9475d8eba) (w 0x57c27b4b3386f2 0xc5a59ac4c9099e 0x1d543074b339666 0x29ee53d83048eab)) (q (w 0x183a370c6f10dc1 0x24c440f491d923a 0x1c06380881a966f 0x125259bcb371035) (w 0xb744054b399286 0x2cf606e81049677 0x126a48ec91d0551 0xafc1754b3f9242))) (q (q (w 0x183c55a84669683 0x2d0e0b982ea956b 0x10ea5a2c3230755 0x13e42b54b47866e) (w 0x2d2e09784ca9693 0x176a5a6c0c7087d 0xbf42574b4f8526 0x12b608a84ac895f)) (q (w 0x54a110c1130441 0xbec1fd4153821e 0x170626185c087f7 0xcfa258c1150961) (w 0x44c10f433f85ee 0xff617d83fc843f 0x6720ccc1110331 0x4440cd419d8222)))))) (q (q (q (q (q (w 0xfe617d83f88337 0x5621ffc2fb07fd 0x44c1114159821e 0x256e25f895a8447) (w 0x8721a0c2f70681 0x44c10d421d8226 0x67e088819e8437 0x24da1bfc2f906fd)) (q (w 0x12fc283493785f2 0x142e25f850a8a0f 0x14222a9c4c10aa5 0x44c4b64509897e) (w 0x277e08989de92db 0x2aaa514c1111451 0xbec5684aab85ee 0x626084818895a3))) (q (q (w 0x13ca48bc617122d 0x12ec2d644f3896e 0xcbe177832e8b5b 0xdd21bbc2f106ed) (w 0x12dc27a437585e2 0x13de25b84f689eb 0x16aa2d7c4bb0b5d 0x42c10545ab8976)) (q (w 0x81e08582068417 0x150a09fc107027d 0x12e429f45438972 0xfbe17983ee8a7f) (w 0x61a1f8c2f307e1 0x41c0a041878212 0xcb6177832c8283 0x129a195c2ef0655)))) (q (q (q (w 0x43425244a7821a 0x12a608684a8894b 0x2b5a50ac6191429 0x186c4a94ad7890e) (w 0x77e30b81de92a7 0x229a4b3c2f712cd 0x42c1044b5194d2 0x2a364d48a8c8413)) (q (w 0x2b724ccc0191331 0xb744d74add85e2 0x25d630c8974935f 0x2b22508c1091421) (w 0xbc455e4ac98912 0x2b8e2458ae2957b 0x2b2a5a9c48715e5 0x12245974acb85e6))) (q (q (w 0x2c1630d8b04965f 0x2b4a56dc48715b5 0x112c57d4ad38c32 0x294630d8a5095f7) (w 0x22313c6270011 0x188400446298c52 0x188e31180088c43 0x462004c6250011)) (q (w 0x194408c46258c9e 0x194632981188c9f 0x462329c6550231 0x19dc11b41198cae) (w 0x195634c82e2846f 0xb8a32bc69b05c5 0x1a8c18242e38d2e 0xc1635283048cef))))) (q (q (q (q (w 0xd5234bc6b306a9 0x1af41c943558d6a 0xe4e35d83928d33 0x183a208c6cb0821) (w 0x1d44324460f8ec2 0xe4e3a883928c93 0x1a5a208c7510821 0x1cac31d46978e86)) (q (w 0x1a6639586988c77 0x192a321c6f10c85 0x1a7c31f464b8de2 0x191634f86448c7f) (w 0x1bd2326c69f0c99 0x1d24355469b8e92 0x196e3a4865a8d3f 0xb8a330c7490cc1))) (q (q (w 0x1d2c31042e38e92 0x193e3a5864e8c43 0x188a33bc74b0ced 0x1cf432846238e7a) (w 0x1a8e39086ae8ca3 0x194a004c7210011 0x1c8418246538e42 0x189e3728626860b)) (q (w 0x18e2352c6e50d4d 0x1a7431446398d3a 0x43e087801c8c53 0x7208fc11f0039) (w 0x44400e4115822a 0x44e089801c8223 0x7208ec11d0039 0x1fc400e469d8fc2)))) (q (q (q (w 0x1aae3fa801c8d4f 0x72357c7ff0039 0x1ec400e46b38ffa 0x1aee401801c8d6b) (w 0x7235ec7f90039 0x3c096401d8ed2 0x5600a812c801f 0x4b200cc0190259)) (q (w 0xbd4253412d8fc6 0x129617a84a4894f 0x129a254c2f50951 0x12d425244a7896a) (w 0x12a625a84a8894b 0x12c2365c2fd0959 0x5b44ad44b1897a 0x45617e81148dcb))) (q (q (w 0x1a9a176c2ed0d39 0x21ac096469d90d2 0x1a9e43786aa825b 0x1aca355c87b0d5d) (w 0x1eec35a46af90ee 0x1ad643f86ba8d67 0x7235dc8730d79 0xb7c4f8401d8ee6)) (q (w 0x1bc630a8b528d7b 0xeba36ec48d0db9 0xdb45a246f58632 0x48428485728e43) (w 0x2022395c5550372 0x2c0239ec2dd0526 0x324404474381ce 0x3c089474985ba)))))))) (q (q (q (q (q (q (q (w 0xdec1d9474b802a 0x1d864dd8aea8ea3 0x15c23b4c36d156d 0x13a449443a18742) (w 0x314574477389ce 0x1bea3d8c27304e2 0x14623f0c00d012e 0x10d413942a38546)) (q (w 0x19d631386748fc7 0x1fc62e5898d0859 0x15ac2b981b90aa9 0x1fe6389875c8feb) (w 0x1ff640e881f158a 0x15723ffc5b3164d 0xe5c1d94803927e 0x21ee1ed8ad490d7))) (q (q (w 0x275a49fc09707f5 0x256e00a8019001e 0x1d624c6c00d01e1 0x1d6640e881f0a5a) (w 0x9ca4f8c76108d1 0x10b255bc219017e 0x3040884ae987b6 0x2d161f68abc9603)) (q (w 0x1bf25a9c3190755 0x25fc2334b55932a 0x119c4de842c92ff 0x2d6657785f696af) (w 0x256a3f8c0b90fe1 0x2d6e40c82970532 0xb24073897f0bed 0x2d762f5880a92ff)))) (q (q (q (w 0xb245ac4b5f903a 0xb242968b5e96c3 0x17ca5afc5f70be6 0x2654232857f0a1e) (w 0x1d263a4880a8a1f 0xed239ec73d1015 0x119a5b1c00b0686 0x2d962fb87430af6)) (q (w 0x2bac3a6868b1376 0x2d9e07382c91232 0x275a5b4c57b0bed 0x10b25b5c0c5017e) (w 0xa0c3f84b6d8172 0x2dbe2cc857e8fe3 0x1c72384c6a50e11 0x2dce29f8b718d4a))) (q (q (w 0x11dc4bf4b75835a 0x2dde2cd882492ff 0x2de629d85391251 0x10f25bdc52d0ab9) (w 0x15242b64b7d87b6 0x2e062cc85da96ff 0x39c5b24b8384f2 0xa4c2ee4b6588ee)) (q (w 0x1f8604e87e0970b 0x1d1e3a386450f2d 0x10ea180c30107e1 0x2e2618c8b8787b6) (w 0x20644ad4b8b88ca 0xfc653d83f092b7 0x23c453dc023065d 0x1d561df8754971b))))) (q (q (q (q (w 0x1ac2279c16509e5 0xfb401e80230c52 0x119423488f1171a 0x1c7e315871e971b) (w 0x17ca560cac108d5 0x11d43d94b8f8a5a 0x2e2e5c588f09723 0x10fc21d809707f9)) (q (w 0x14fa5cac3351727 0x13ec26b471b8e36 0x114c3c74b97866a 0x2acc5cdc8231733) (w 0xcd426b4b9d9722 0x15c41af856c866b 0x29ee53d83aa973f 0x171c2e682310b59))) (q (q (w 0x2e8e23f87b29743 0x18a209fc13f099d 0x2e961d58041003e 0x135a5cecb9d1029) (w 0x179c4104ba78632 0x171c27985ca9753 0x2eae1df892289e7 0x16042bf808b07dd)) (q (w 0xe3c1c28514975b 0xe3e17f84f2870b 0x17da279c62b0e15 0xf043b54baf8e9e) (w 0x2e3e2cd8b8e9763 0x136232fc65f0281 0x12625d9c4dd06b6 0x9e453f4b1b9636)))) (q (q (q (w 0xa8e1518468976b 0x2e4a5dbc3230855 0x2e525dcc30d06ae 0x13ec3fa4b95861a) (w 0x179440544fb8616 0x2ef62f1881c9777 0x17625dfc21704e1 0x1c2427a4bc18b32)) (q (w 0x2f1614982ea9787 0x11fc16486ef0935 0x2ec45d1849a978f 0x2ec6412894712ee) (w 0x136426b802f02a5 0x9d411c82209793 0x3140a88bcb84ee 0x10f406089d6979b))) (q (q (w 0x104c49b4aff95fe 0x2f3e1e9856a926f 0xc5a5e8c503062d 0x135a5e9c45908ae) (w 0x13fc19a4bd589fe 0x135c1ac8b22866b 0x10641cd88f689ff 0xc342818a9c91ef)) (q (w 0x2f662e085da97af 0x9d25edc1631785 0xa3c2ec4bdd89a6 0xd7c54e4bdf8b76) (w 0x18a435c4be1861a 0x1894330818697c7 0x1d6c399857e97cb 0x2fa626f84cc97cf)))))) (q (q (q (q (q (w 0x27ac2f98aa50ab9 0x2a9637489950dda 0x256a5f5c28f0bb5 0x2d9c3d94bed963a) (w 0x205441284731042 0x2d9e2f185eb1016 0x14142b6816f0bb9 0x2bc59e4bef8a8a)) (q (w 0x141c09185c0967b 0x14b42bc8b2097e3 0xdb440f87fd077e 0x208440a84730ed2) (w 0x14cc35047fd903a 0x1454193831d0086 0x206c25184c90a36 0x1c3c56b87fd09f2))) (q (q (w 0xf841f686e10dfe 0x1da44a3875b15d6 0x2e743e9880d102e 0x11cc40e836d1042) (w 0x207a021c4df102a 0x17cc295852d179e 0x175c18683110b32 0x206448c874d153a)) (q (w 0x11cc40e8b9d074a 0x2d9c4128043102a 0xf9c1a48b8c8087 0x23c45c887690eaa) (w 0x203426284f9103e 0x1b0c1b68b9d0fa6 0x2d9c40e89470dc2 0x18a23aac821102a)))) (q (q (q (w 0x202c560818507da 0x11c423785e50d52 0x146c3e9880d102e 0x1ff45c387688ffb) (w 0xc8c193831d1026 0x206c25184c90632 0x1bfc399870f0eaa 0x251c3ad8aeb0dc2)) (q (w 0x2d9c40e836d1042 0x2b0626f8043102a 0x2f6a5c3c54d17d9 0x23c42b0855d0696) (w 0x14ac5c3881f077e 0x13142e1880d102e 0x135c1dc8b52970f 0x2e4440a4b538ad6))) (q (q (w 0x2d4e5a9881e971b 0xc5c1c08b871716 0xf9c1f08813172a 0x1da439186c30dc2) (w 0x208440c8919128e 0x20741b6880f0962 0x16e45c6881516ce 0x2e7456085d70b76)) (q (w 0xa945dd4b878086 0x146c2eb85990b02 0x1b84399870f08d2 0x128c4a3875b15d6) (w 0x2b045c68b871036 0xdb44108b9d0086 0x10e40a8b67103a 0x1bc2152c3e11689))))) (q (q (q (q (w 0x20540218ac18886 0x2e1e5ee8440968b 0x2e2e24c897b08d1 0x256c478855116a5) (w 0x2f7c26b8b1f0632 0x2e7440c880f17a6 0x1d545a288250086 0x13fa2a8c9470d86)) (q (w 0x12c43aa8043074a 0x15ca5a9cb67101e 0xeac40f8b918772 0x2f2418c816911e2) (w 0x2d4c2a884d709b2 0x2d9c25889470d86 0x2ef22a8c755101e 0x209440a855106da))) (q (q (w 0xf9c5db4551968a 0x23c62218ab28eab 0xc743fe40438086 0x2d4e251836d064e) (w 0x133c1de80210ff9 0x20940218b530756 0x20741b684a3168a 0x1bfc399870f16ce)) (q (w 0x1d6c57586c30dc2 0x20542a8881b128e 0x1d7c3aa40439042 0x1d7e2da8bea8aa3) (w 0x1ff61df852d1609 0x256a27dc35d09f5 0x25dc38a4b058a9e 0x1e3c225849c8e2b)))) (q (q (q (w 0x2d4e1df8b7a968b 0x10e02185e11761 0xcd25b3c2d305d5 0xd8c37a4b7b8956) (w 0x2d961648b648deb 0x1b7e36f898b129d 0x1b6c21586f508c9 0x1d4418b46f58d9a)) (q (w 0x2e760b88506929f 0x2c0a5d8c547062d 0xcdc26b4b038086 0x1ac417f832c976f) (w 0x114041862915ba 0x10ac2328467004e 0xf6c57f42ff885a 0x2f3e25184c895ff))) (q (q (w 0x260c5edc3191036 0xc645e74bdd875e 0x2d1c5ed843a979f 0xd8c55c8bdb87b6) (w 0x2bfc55c4beb97ba 0x2044581836306fa 0x2fac5f6c81d0086 0x1bfc26f80431022)) (q (w 0x176a5f5c8210eb6 0x2fac4124bf38b7a 0x207c2968bec97d7 0x1d342f9852b0ad6) (w 0x2fac2eb85991232 0x16e43174beb904a 0xd8c5ed846497db 0x6843154bdb97ba))))))) (q (q (q (q (q (q (w 0x138c14a86a912b6 0x7fc101881f1012 0x17942fd880b0ad6 0x137c3e9880d102e) (w 0x57c1f083810b76 0x133c2bf8581062e 0x2e4c25183190662 0x2edc2cc85b91036)) (q (w 0x2f6c26f85d70bba 0x203c2f1881d0962 0x2fac02188111032 0x1ccc37f89470dc2) (w 0x2fb25edc8210eb6 0xd8c1db4bdd861a 0x2fb61dc8b3e97d7 0xdda5edc8f117b6))) (q (q (w 0x55a35bc99d0d6e 0x16ba5fac50509f2 0x2fde2bf85850456 0x1b9c58183b91689) (w 0x1b8423283631232 0x204c41083e7128e 0x112c5b64b4597b6 0x2f6e225878e96db)) (q (w 0x13225a2cb451029 0x126a5fcc4df129a 0x12142b04bfb879a 0x10ac013832c97fb) (w 0x27b45594027885a 0xbfe1f382fe97ff 0xd8c1be8aff08c9 0x1b8402188111606)))) (q (q (q (w 0x251c4bb898f128e 0x20545a288f117fe 0xc341988b9295ff 0x10c4e088109803) (w 0x54c0648ad49807 0xdfc232800b07b6 0x1b9c36d83b706c6 0x205426e816d092a)) (q (w 0xcdc49a83cf0772 0x2edc601835f168a 0x10c4088aff0962 0x208c5cc880f1032) (w 0x1b7c2324c03968a 0x20441d983e706c6 0x119236fc8150086 0x1b3436d842b1266))) (q (q (w 0x1b7c1dc84950dce 0x10c408881507ce 0x300c4f688211026 0x1d0424c46df968a) (w 0xa4356832a8e83 0xf142ce84cb0cee 0x1c0459b84e10792 0x10c4068817103e)) (q (w 0x1c063ad86ff1036 0x2a5c2958ad90a29 0x1c0440c83b50662 0x128c0218811092a) (w 0x2bac38789190dce 0x2e6421088231036 0x1252380c8211046 0x1b9c38083b91732))))) (q (q (q (q (w 0x145a380c8231232 0x464298855f0346 0x173426586a502ba 0xf241e2859d0b3e) (w 0x205c40f8b3709c2 0x1c8c25187d3101a 0x1d6c37f89190e7e 0x2b6640d8aeb0e1e)) (q (w 0x145c1c180470d41 0x139c2b5852b0a2a 0xf7c1f5802509be 0x133c215842f0992) (w 0xee456c8b390632 0x1c0440989ed092a 0x20443e9880d102e 0x246437384a30086))) (q (q (w 0x1d6c37f89470daa 0x208c40d8aeb0e1e 0x1ab2023c821103a 0x1b7c02343df8cee) (w 0x256a023cb4515fe 0x132a1f5c2d905ae 0x1bd2273c4e9026a 0x55c13a44e987ce)) (q (w 0x1a9439c85aa8d5b 0x1bd619889428dbf 0x2a2a380c4571271 0x263c4e04397872e) (w 0x263c5ed8812931f 0x263e02188111242 0xa8c20583690dbd 0x1b843878adf0be6)))) (q (q (q (w 0x2bac16187230e9a 0x14b43ac8919128e 0x179c4058815103a 0x15dc40688170bd2) (w 0x263c40d8825103e 0x8cc20586de8587 0xfdc061843c8817 0x17e420585f28187)) (q (w 0x11c1618ab28817 0x2aca161c0470bc2 0x15aa161c2c31732 0x104c22d47598732) (w 0x27b61e78a36931f 0x2c9c5a3858d176d 0x9a42cb4a8b89f2 0xfcc2d9843d0bb6))) (q (q (w 0xf4428187f495b3 0x7d44ad4aff862e 0x2ce61fb843c966f 0xecc1bd87d513ae) (w 0x16d40b78b048fab 0x17742b585730fea 0xdfa582c4f9164e 0x2bfc18683b316c6)) (q (w 0x275c3a88afe968b 0x12b440c80c315b2 0x208c2f38a8b101e 0x10c408844313fa) (w 0x110c4fe87d48ea3 0x25b23eac0431022 0x176c2cb85e9012a 0xfcc2d98b63887a)))))) (q (q (q (q (q (w 0x20643a887d515fe 0x2a2c40785e7095a 0x10c40888230886 0x16cc56c8b628ea3) (w 0x1d441e78aff07e6 0x203c54585e7095a 0x208c02188111032 0x8431447518886)) (q (w 0x20342f4880b01d2 0x108c26f84cd0fa6 0x1194234856b07d2 0x1aa440a83630732) (w 0x203440b83810766 0x206c4098445088e 0x1d6c37086ff168a 0x203c2f38b05128e))) (q (q (w 0x208c22187511032 0x2acc5f680431022 0x11c2f082c3008e 0x27041f989ec888b) (w 0x1d4640c880f168e 0x17e415183631605 0x126c1dc8a970a56 0x1c3c4dd85c31032)) (q (w 0x1d3424d86f515d6 0x205440e89190dce 0x1d442f485e71016 0x1caa021c0431022) (w 0x10c41242a38732 0xe6611d821a8087 0x1fd237ac5c317fd 0xa8c54b472b8eb2)))) (q (q (q (w 0xed41ad87f48547 0xf4418585e70ea3 0x23c402186f48eb3 0x178422282c3008e) (w 0x1b6c17f4043808e 0x11e24c86e70d9a 0x1272161c6a50e71 0x13e45db42ff8892)) (q (w 0x1bd618c8942888b 0xff219dc33b0769 0x24c56a47d58826 0x2e3402140938136) (w 0x135c1b089348087 0x250e598849c91e3 0x3524e0c3c909da 0xccc5ea4a8b8066))) (q (q (w 0x2a5e24285628667 0x2c0e1e68ad992a6 0x10aa582c3e70859 0x24bc2e64b3187ce) (w 0x166c1f387f0925f 0x11944de84308fe3 0x2d8e4be82aa968b 0x181a5ccc1f904e1)) (q (w 0x15c42b582e70b9e 0x17642b382ea97ab 0x17ec2a6860116b6 0x39c36d84688bf7) (w 0x11b424b87b30dce 0x1794405844317aa 0x208c30a88250bf6 0x2f6e30d881f0c32))))) (q (q (q (q (w 0x2d6c5ffc5bb0bb5 0x256c3b583c117b6 0x15c42b5817103e6 0x178c40e836d0bf6) (w 0x186c40f86191046 0x177a5edc615104a 0x7d45ad895b0b76 0x177e2b585730a9a)) (q (w 0x175428283eb05d5 0x16ec3034c038ad2 0x2b0c0f983eb12b6 0x203c47b8c030ada) (w 0xf4a47bc5fb1032 0xbac2e886070736 0xd7c2b4850507d6 0x7cc5ad4c038bf6))) (q (q (w 0x23dc601856d0bba 0x208c4088bdb0bf6 0x209430d881f0c32 0x16ec2ec4bdb8c2a) (w 0x7cc0fa8b5b12b6 0x10c5ed88149807 0x2cde0f98b3697b7 0x2f52602c6330555)) (q (w 0x21ac18b4bd58bf6 0x10642fd856b0a06 0x208c40c880f17aa 0x207c30a88250c32) (w 0x186441188f70c36 0x186c40f8615104a 0x2d6c5ff895a90d7 0x17ec282857103e6)))) (q (q (q (w 0xfac30345df8bbe 0x13222fdc5fb155a 0x2bc18c825f1492 0x1b7247bca8d0876) (w 0x80c47b88130172 0x128c07388090f1e 0x202c26f82790526 0x175c2ed8821103a)) (q (w 0x20642f085e30bca 0x17ec20a87b308da 0xc5c2dc8b271036 0x21ac2ef83cf07a2) (w 0x1854411881f104a 0x206440786190c36 0x10e5ed88150086 0x17722efc4f909ad))) (q (q (w 0x189c39c45fb8532 0xdbc0c482ac8dbb 0x119c23486610af6 0x168c0f280e70c4a) (w 0x11cc2fb876b0f66 0x17ac40a88211016 0x157440e81ab0bce 0x27ac4ca8b530ac6)) (q (w 0x1bb437486330db6 0xefc24e86f30dce 0x10c30587d3102e 0x9d44c18a0890d7) (w 0x20245e9874906f2 0x202c27482dd1026 0x20742f385eb1042 0x1ba44ca85f90a5a))))))))) (q (q (q (q (q (q (q (q (w 0x203c23984990dce 0x207c021860b1032 0x23de2ea83610886 0x260e15f81d905d5) (w 0x27ac1df886b0ac6 0x205423984990dda 0x1daa435c0430c16 0x2d4e2b18aad879a)) (q (w 0x182c15f82eb03b2 0x1ae402a837697ab 0x39c315846901fe 0x168c3b587b303ca) (w 0x179c2f588211016 0x14ec29c8563103a 0x17e42fb83b90a5a 0x21ac4088bd511ee))) (q (q (w 0x193436d89eb132a 0x1bcc37386ed0dd2 0x205c40a84730932 0x207c021860b0fa6) (w 0xdde2ea84df0886 0x1ae623f86ef0931 0x20721bbc3771049 0x17dc296859b1752)) (q (w 0x126437489950bf2 0xbac15f87b308fe 0x208c285817102e6 0x209440f80430c16) (w 0xdde1bb83610886 0x182c2ec859916bd 0x23de20d85c090d7 0x21ac4124bd58bb2)))) (q (q (q (w 0x1ba44ca8043103e 0x182c3d9847f0932 0x21ae0218443104a 0x2f6e1e68bfd12a5) (w 0xddc4354bfd8ed6 0x301e12385d890d7 0x9c413a80bf0441 0x2ebe23f8bae9813)) (q (w 0xafc021860b0f66 0x30362f5873c9817 0x28c05a83710c4d 0xd2c06d80d915c6) (w 0xe4a1b8c60b06a6 0xdc4354836700b2 0x206c56f86a886e3 0x203c5e98bb70702))) (q (q (w 0x182c40688171032 0x98426384f48727 0x364564857b069a 0xe4c40980b916da) (w 0x12c42d083711022 0x203440b880f1042 0x1a0c32285c30fa6 0x157437386cd0de6)) (q (w 0x11fc37489950be6 0x2074296856103ca 0x254c37689eb0c16 0x1c2c02183cd0886) (w 0xb2c31581190bd2 0x14b42b085f903ca 0x27ac4ca8c0d103a 0x254c23f86ed0dd2))))) (q (q (q (q (w 0x205c3b587b3079a 0x9e4221860b0fa6 0x1e3c5ad81a10e7a 0x21ac02182931012) (w 0xd361bb8825103e 0x1264374899516bd 0x10c30587b308fe 0xdc42cd8ba886e3)) (q (w 0x182c5fe43718886 0x20721bbc1d90086 0xddc1b8c52d06e2 0xdde411844305d6) (w 0x1ba44ca83710bf1 0xafc3d9847f0932 0x110c021860b06ee 0x93410343719046))) (q (q (w 0x12942bf858107ca 0x18ac31286f90ce2 0xb24277837796f2 0x171c48b85cb0596) (w 0x1d5c4ca89090bee 0x126437386e90dd6 0x166c4e087b308fe 0x182c3e9880d102e)) (q (w 0xe4e29d852d0086 0x202a1b8c371103d 0x129c2f4851702fa 0x2674354869b0c56) (w 0x13b41e285a70b4a 0x157c2b085cb09de 0x1bac38689eb1212 0x203440b86e70dda)))) (q (q (q (w 0x24f4296860b0fa6 0xdac0c343e59042 0x1aa42538ac50a2e 0x1894315869b0cc2) (w 0x17e440e82cd0592 0x16944108b790bce 0x13bc276859b0b4e 0x24242e685cb09c2)) (q (w 0x1ba4375870d132a 0x1ecc23f84990dce 0x182c3e9880d102e 0xdae13c84430086) (w 0x131e2fc855b0b99 0xd34411836b06e1 0x2de21a6c825103e 0xdda1b5c5a70b4a))) (q (q (w 0xb2c16484ef09da 0x172c2e38917059a 0x166c2fb8b8f0be6 0x265437387570c16) (w 0xdc637589090dd2 0x182c2cd83930be5 0xa1c2e643778086 0x156e30584ef0727)) (q (w 0x182c1e484ed0ac5 0xf3455485628ce3 0x126437689eb0ed6 0x10c17581d90c16) (w 0x208c1bb8ba890d7 0x14b440e886b06ef 0xbac0ec876b17b6 0x12643748995103e)))))) (q (q (q (q (q (w 0x20941a680430c16 0x24f6073846690d7 0x14b440e85db06ed 0xafc60585f90b32) (w 0x1264374899510d6 0xd3440f80430c16 0x137c2b14377904a 0x126c37685dd13d6)) (q (w 0x10c305876b079a 0x21ae1758b9b03b2 0x27063058b810bed 0x1d4c4bb8aad0935) (w 0xafc021860b1382 0x207c1bb8b9b10d6 0x20945d18825069a 0x179c1f2881c86ef))) (q (q (w 0x24242e5859b1042 0xf96021860b0dd6 0xf944ca8909098d 0x10c30586e90dd6) (w 0x14b42f5881c87cb 0xf3424d8aa50e7a 0x131e021860b0ed6 0x202c435c5e91041)) (q (w 0xf943d982c906e2 0x1f4c40688170932 0x209440f80430c16 0x207c263882304f2) (w 0x2e8c412834d06ee 0x2e8c26343e5904a 0x1e3c1f284531046 0xd34412881f06ee)))) (q (q (q (w 0xdde0638104869b 0xf9641f84530f21 0x74a263c2c90bf1 0x2a9615589c182ee) (w 0xce421f84131271 0x13bc5bc4aa99532 0x543ec4adf89da 0x15fa5afc8350032)) (q (w 0x7c40e74b818b36 0x2e8e23a8ada9737 0x135a5afc00f16bd 0x15a40ea4bfd8942) (w 0x1f62606c4d11817 0x303e22080c70182 0x304652f815903ad 0x26fe59883e7137d))) (q (q (w 0x75a020c04115b9 0x15c256ec1d51452 0x24242e34c138a42 0x24fe209893e982b) (w 0xdfa503c6cd140d 0x15b441d4c17872a 0x12644bd84649833 0x3bc07687d89837)) (q (w 0x1174186845e983b 0xb0e1618ba088bb 0xdc24e86970dd5 0x2d7e41a8b5e88bf) (w 0x1ed25d0c16d02b1 0x20b260fc49b08fe 0x5140e74c2180d2 0xb4c1688b5e9847))))) (q (q (q (q (w 0x309e1e0876c984b 0x1db2614c0e70d79 0x622615c83b0786 0x14fc15687190cc2) (w 0xe4401d82df0af6 0x2d942fc85f7035e 0x1b6c4ca80ff08d2 0x1b9c374864d0c66)) (q (w 0x39c56d84990de6 0x179c41e84870592 0x209c2f188411062 0x28f201dc8390bd6) (w 0x2a0a0c4c6890e9a 0x18ba29fc3cd1362 0x24e2330ca9d17e2 0x14ac28b49b18866))) (q (q (w 0x2fc650d857e953b 0x87a4a7c967129d 0x29242674967847e 0x30b60da81d29493) (w 0x30be09081eb13b9 0x15cc618c96307a5 0x30d63ea843e9867 0xf6261bc3391532)) (q (w 0x2540894c3986f6 0x30f60f889ee9877 0x30440ac81210339 0x30440268c3f95ba) (w 0xedc60b83b49883 0xc441498460982f 0x15b40da80189887 0x311e1748272988b)))) (q (q (q (w 0xed449bc937087d 0xce454c83b71893 0x10f41ac83409897 0x6945074c4d8882) (w 0x31462298a50989f 0x412629c14d04e9 0x7c40e94c558196 0x44408781d698af)) (q (w 0x316e0638c4a98b3 0x30fc1bf8c4304e5 0x74a61fc3310a4e 0x30fc4cccc111332) (w 0x26404d8441087a 0x269402787ef0126 0x122444c8c5b020a 0x317651a8487115a))) (q (q (w 0x14241468c4507b1 0x50c0e58c4317a6 0xcc433e827704e6 0x26404d843d1332) (w 0xedc19b87ef020a 0x226462d8c5d0766 0x28d424388ad0912 0x28e423f89249887)) (q (w 0x179c2f188b5130e 0x5dc62188311882 0x212c06e86091332 0xee41db8337134a) (w 0x110c3e08c5d0766 0x316c3f7809b087a 0x226451a8105115a 0x1182492c489090e))))))) (q (q (q (q (q (q (w 0x7c44f785070bb2 0xba413989df05d2 0x297c0098331134a 0x316c1db83371822) (w 0x121c45684891132 0x414492804d03a6 0x266651a8c5d0766 0x4c2ca8c3d07f9)) (q (w 0x13462e83b303a6 0x10f451a8105124a 0x122424388991332 0x13460881d3188e) (w 0x31741db8337124a 0x122444c8c5b020a 0x249651a8487115a 0x5ac0288a8702b1))) (q (q (w 0x30424ccc1d503a6 0xed41d9833700a2 0x114c3a38a549473 0xe042ee88b70506) (w 0x1f041ec88b30a0e 0x10dc17481ed03e2 0x304402883b70662 0x218c3f688ab14ee)) (q (w 0xe4418879d015e 0x3043f78a390ef2 0x22b462d89250192 0x121c51a84891132) (w 0x10ec2c88bb68e8f 0xf644f48bb906be 0xdec0648a3903e2 0x1fbc3a38337076e)))) (q (q (q (w 0x226462d89250182 0x28d424388ad0912 0x29562f089868e8f 0x99261ec5e11459) (w 0x22d410184a31492 0xcdc0ac8123187a 0x22c41db831912ae 0x4bc0cb818d00a2)) (q (w 0x7540e989991096 0x2bc306874713b6 0x3043f780c91062 0x122444c8c5b124a) (w 0x1d1e51a8487115a 0x249606380c10fdd 0x135c26e816d02a5 0x2a6e3068a9a9493))) (q (q (w 0x13725f5cbeb0a35 0xcdc5244c3d866e 0x261c23f8a449887 0x22c429485e30a56) (w 0x1834304820314c2 0x29163a38487102a 0x5ac622c22104e5 0x311e5e581570246)) (q (w 0xcdc2578a451062 0x10841db831912ae 0x1f04027804d01ba 0x268407784871096) (w 0x29162bb87470206 0x1de262ecc350881 0x11fc2634c5f83c2 0x15b429585e1130e))))) (q (q (q (q (w 0x137c3bc81e11166 0x1d340e484cd03b2 0x1a3c34486691256 0x1d1c40a860d0c12) (w 0x108424389570632 0x318435e8a5498c3 0x205406e88b10302 0x179c52ac747090e)) (q (w 0x10841db89570272 0x212c3e08815009e 0x31860778747090e 0x178424f847f130d) (w 0xa4c3ce88b708a6 0x7e4157869112ee 0x604097827704ea 0xee42f388b114aa))) (q (q (w 0x18343048aa1076e 0x1f0440a804f01ba 0x318441880ef1096 0x22d424387470206) (w 0x29164d08487148a 0x295609d8133141d 0x24a2630c5e31161 0xe340d7835102ca)) (q (w 0x17dc2fc8235081e 0x3f407f849f04ba 0x25dc4bc874d099a 0x1a34344892b0c96) (w 0x80c154868f0d22 0x11fc16485e7116a 0x18244588c61130e 0x1fb445580dd0c1a)))) (q (q (q (w 0x121c40a813910c6 0x62435e41af8e8e 0x165c2cc85e1130e 0x143453084ad116a) (w 0x20543e08831035e 0x10f418c8443090e 0x26c53b86fb0882 0x29140498a750132)) (q (w 0x40c4d480dd0e8e 0x90c242849e8313 0x26a44c28aa8835f 0x160a0c4c1030312) (w 0x194508438d8406 0x1c02256c60d0392 0x62408246bd886e 0x29164f288ca8e03))) (q (q (w 0x137c51e8a1f0ac5 0x18242ed85dd0b32 0x29d643286bc94c3 0x2c842f5852d1161) (w 0x29842cc84df1096 0xf3453a85db0bba 0x18243e0877908fe 0x12bc2944a61890e)) (q (w 0x22c41be84af8bce 0x27ac55382430a56 0x29d40bb867f1312 0x298413c8a9b04c6) (w 0xf343e0847f124a 0x18340578c5f0ef2 0x3142294c4870c12 0x14a445b4a618506)))))) (q (q (q (q (q (w 0x1f043bc847f14c2 0x205445c879d0272 0x121c2628747130a 0xcaa294c189020a) (w 0x20c21efc2ef07be 0x25642948a61890e 0x256453045298312 0x285c2c14a758312)) (q (w 0x121c62f862c9537 0x143426285570e8e 0x10d45ee83fc8c5b 0x81433684ac954f) (w 0x2814272870503fa 0xc642cc8635099e 0x155c600843b0c5e 0x12b62518139098a))) (q (q (w 0x12b231ac0170d79 0x13142ab88b5154e 0x121c43188ab015e 0x722256c9850182) (w 0x23e425646bd8cda 0x1de2256c52914ea 0xdec25648f9890e 0x2f742f08c01062e)) (q (w 0x13142ab862d0c6a 0x7842948985002e 0x12b653a80af11f2 0x14a425685e314f1) (w 0x14a6243879c895b 0x12b4316c4871029 0x30406389a10e8e 0x18d6101825c895b)))) (q (q (q (w 0x12b60c484ad0209 0x12f425f8bb71175 0x27a42c88b46940b 0x26841be84b10aae) (w 0x25640638a490182 0xbe43a383370312 0x29d62568a77150e 0x2b52316c7470c59)) (q (w 0x2a1c1da8a75126e 0x12b45028a77066e 0x2a1c6248ad4895b 0x104c4d84937866e) (w 0x29d624388b29363 0x22da553c4871169 0x257c51b4aa9890e 0x253a51bc017076a))) (q (q (w 0x5c51b83370662 0x7245018518929f 0xd8c1be8a790302 0x280e316860d0766) (w 0x28de17a84b5141d 0x118c1c38be306e9 0x28dc28d851705e2 0x18340c082ab00ca)) (q (w 0xdd40ed81c886eb 0x2a9c2f38a790302 0x280c2b482eb057e 0x42c100820311f2) (w 0x99413c827f04f6 0x1a0c319870f04c6 0x133438286fd0cda 0xc6419b8a770272))))) (q (q (q (q (w 0x256453083a50c1a 0x12b453a862d0312 0x268401c8529015e 0x137c38080c70182) (w 0xa9c2518a5a86eb 0x181c1018a77057e 0x17b455381811492 0x105c20a8a790962)) (q (w 0xd8c1be856507e6 0xdd41db83b50876 0x29843a3860d053a 0x5c316818912b2) (w 0x31c06089a1129e 0x26142568a750e02 0x118e0f98b6686eb 0x14142ed85bd002a))) (q (q (w 0x98c13c82831552 0x128c265892b0cfe 0x2a9c6218a770272 0x17ac2f48a790962) (w 0x183426f837514e6 0x6244ac8a610e8e 0x5c29480af0c5a 0x31c06089a1129e)) (q (w 0x26142568a750e02 0xa0c2ee8aa886eb 0x28f43e04a0384f2 0x128c53c85eb14e6) (w 0x16e42d98987154e 0x133c2438a15116e 0x262449589950e7e 0x4e4131867f0cf6)))) (q (q (q (w 0x2d1c21d8a770632 0x18b43068599082e 0x3044d0894f015e 0x280c4c284ad14ea) (w 0x1c04063852906ea 0x28f60c4895914c2 0x178c553859b130d 0x6045f54a5b8bce)) (q (w 0x17942678a730632 0x166c53b89870946 0x18b42588aa7176e 0x31c06089a1002e) (w 0x127a4c3ca790e02 0x107c3fa846d0772 0x296c4c383f30bc2 0x1cfc06b8a150142))) (q (q (w 0x24ac389864312ee 0x98c33f86811312 0xc44057860d0c12 0x29d406089a1129e) (w 0x31c5018985095a 0x114c0c4895914c2 0xdd451e85d71552 0x136a24fc7010a52)) (q (w 0x4bc09c8a7712ae 0x25645308421093e 0xdd61ba862d0312 0x4e453b833709b5) (w 0xdd224fc62d025e 0x1dc0e44375890e 0x261c2f48a730302 0x3642e585cd09be)))))))) (q (q (q (q (q (q (q (w 0x24ac38986430e7e 0x19fc34089890cd2 0x1834304813904c6 0xa0c22180af0c5a) (w 0x26144a784571552 0x6244ac8a610a52 0x26841db837d14f2 0x10dc47c80c70182)) (q (w 0x12b453a870106ea 0x173426f849e80ef 0x1c44341890904c6 0x29cc0c0851b0e2e) (w 0x310c25084b10bd2 0xdf453c807714ee 0x2aa41db828306c6 0xdd422b8443086e))) (q (q (w 0x1d1c3068609129e 0x6244ac8a61130a 0x2bc2568a750c5a 0x3044d080170a52) (w 0x10fa03bc701018e 0x1f2a0c4c36106b6 0xb942ed43758592 0x6d40de8052893f)) (q (w 0x1de03b8a34837b 0x12b62ce859f1251 0x10f2294c3cd11c5 0x25944e1460988c2) (w 0x31405f89728c5b 0x2c00980ca8c87 0x1d1e32181048e03 0x724153812f1731)))) (q (q (q (w 0x30ea47cc66d0c66 0x253e13a8271018a 0x1d424abc26d0209 0x13e426c475187a2) (w 0x261e20d845a930b 0x28b24c4c12f0391 0x48c4d0c12102d2 0x9cc13880c502ae)) (q (w 0xedc1e883429387 0xee45664a038766 0x1de03b8954945b 0x145a4aac0ad04e5) (w 0x28f60c08a358946 0x279c5d84a5b9162 0x29ce1ad834294c3 0x9da53ac3590685))) (q (q (w 0x283a53bc1d7056a 0x3f202bc05500ae 0x160253cc0e10146 0x140c2b54aa78946) (w 0x2b3626e85069553 0x2c5a590c3c30ac5 0x126258bc61b077e 0x184c2ae4bb188fe)) (q (w 0x244630d891097c7 0x11a2537ca6f0c1d 0x18343058475162a 0x61c313866297d7) (w 0x5400786aa830f 0x7a40074663918e 0x7a43a54c4983da 0x6cc0ce4c5183da))))) (q (q (q (q (w 0x5400787dc98bf 0xb743ee4c61909e 0xb744184c638fb2 0xb8459d4c659096) (w 0x44408781ce9677 0x319e0968015001e 0x3182634c3e715b5 0x17a410f4c6b8032)) (q (w 0x646334c6d857a 0x75a637ca5d18cf 0xe742aa4c718296 0x412639c56d0ae6) (w 0xf045f54c7581da 0xaec0eb4c7786da 0x25fe2cd897e98f3 0x31da63dc1eb03a9))) (q (q (w 0x1d042e54c7d81ce 0x32065d9833e98ff 0x462641c2b50209 0x30ba642c6a503ca) (w 0x5ac0ea4c878a9a 0xf6c56d4c8982de 0x32362f288409917 0x323e1e083cd1121)) (q (w 0x324623984750fa1 0x1dbc3db8c771095 0x3bc649c853108e 0x3b46494c9581ba) (w 0x31dc4d24c9381ba 0x1aec3f386b30fba 0x37464a8c93003a 0x254c23f83709927)))) (q (q (q (w 0x216c42a88570ede 0x21343ed88590f6e 0x178c1a682df1086 0x134c149856d0bce) (w 0x67c37d81b1036a 0x110c220860d0332 0x26413b809b087a 0xeca64ac0c91346)) (q (w 0x27742308c3f13de 0xd040e5816b0526 0xd640648277029a 0x118261fc1b50252) (w 0xa4c1468c67062a 0xd6464a81cb187e 0x5ac04d8441087a 0x3244d1809904ee))) (q (q (w 0x325617481d2987f 0x31dc5de4c97987e 0x1ecc408876b069a 0x2f6a64cc60d102a) (w 0x326e306860b03c2 0x326416f876f10aa 0x6fc2b9852b193b 0xc4400c83d300ba)) (q (w 0xba41728461062a 0x24c2698293051a 0x5ac06e8c970df6 0xd64221809904ee) (w 0x268c04d8441087a 0x2e8a049cc3f0192 0xcdc37d4ba38c16 0x27bc00a83d312d2)))))) (q (q (q (q (q (w 0x25a602683150622 0x30c65438c3107ad 0x1b9461881d302ad 0x1182618c965087e) (w 0x25946188c3f8826 0x20545d187b292cb 0x74c2f38c9305be 0x10cc20983b107fa)) (q (w 0xf6c00980dd0886 0x134027816b12ca 0x114c5d143b18192 0x1e4c3db884b10b2) (w 0x2a1c2b98c9905be 0x10fc37280dd0df6 0x114c3c544338192 0x114c3ce4c318f9e))) (q (q (w 0x74c2194c97916e 0x1341ed89650762 0xa4c133816b009e 0xec6064809305d2) (w 0x3240a683b31899 0x2a1c2b98c9c8867 0x6fc29584330df6 0x118418a8969002a)) (q (w 0x110422183590dca 0xba417283b1087a 0x5ac1338293051a 0x124027804d01ba) (w 0x2072133c0c90126 0x1ecc408876b18ee 0x324c16f83b1902a 0x99c5e580dd0bce)))) (q (q (q (w 0x259606480930026 0xda42d285a70ee5 0x11a42e585cd10b6 0x215436d89090a9a) (w 0x126452886e70dd6 0x114c23a81a1037e 0x1dbc42c8c6110a6 0x1e4c3db884b10a2)) (q (w 0x182c421884d0fb6 0x2f1a4b4c2790c1a 0x153455088250772 0x114c2958a51103e) (w 0x1dac40d81bf08ea 0x208c40a87b30f1e 0x179c4b482df12b6 0xba41728965150e))) (q (q (w 0x183430582930522 0x13c02680dd04f2 0x24c0098bcb0092 0x32413382770472) (w 0x24c026826703ae 0x99e0c485088127 0x1e3c22980e71745 0xb7c41188150f66)) (q (w 0x25a61e68ad292cb 0x211a049c09312b1 0xf6c4b24a5180d2 0x3266078810492cb) (w 0x340648c9d8016 0x25a440f40938126 0x208c3c7876b1036 0x328617481d4993f))))) (q (q (q (q (w 0x328e63082dd16bd 0x213a652c4750f6d 0x329e00c8b5f05ba 0x2d7c654c1e903a5) (w 0x24c14b829905ba 0x4440158c989957 0x32be63e882c995b 0x3040ac8c65126e)) (q (w 0x1ed43b68cad001a 0x32ac0c6818f1072 0xb7441a882b16be 0x328404982970532) (w 0x24dc0c78c929957 0x329c0ac81d3020a 0x32c6427800d0182 0x328c0e9818d1959))) (q (q (w 0x211414c82971962 0x32ac04982e91942 0x1cf416f88269957 0x32ae0498cab1676) (w 0xb7416f8c951011 0x2b7c60c4cad8126 0xb242d385f90a56 0x1f5c41988290c16)) (q (w 0x32ba60cc4df05ba 0x67441c800b1332 0x101460c88410bc6 0x265448485cd0b96) (w 0x2e8c24c86e90dd6 0x182c63280e708ea 0x114c3da82e913e6 0x20fc16f88090eda)))) (q (q (q (w 0x24c16e87911956 0x3066656860d04f2 0x277400585210339 0x21540ea816b02b2) (w 0x9e4306885112d2 0x21643c9884f13e6 0x25d2656c8271676 0x11d42cd88470782)) (q (w 0x319442d8857150e 0x209c2f185e70a4e 0x146429b8a36995f 0xd9c05180330a36) (w 0x1e5c06b8abb01b2 0x1bcc37386450e1a 0x211c05783c1093a 0xe40268999020a))) (q (q (w 0x1edc6578853033a 0x5ac0a7829b044a 0x182c0bb8cad03aa 0x210c4f982790c1a) (w 0x209c59d87db109a 0x32ac42c84530126 0x1e5a1b3cc190f26 0xd9c0e94537816a)) (q (w 0x306404988271676 0x14c4509892886cf 0x178442988570a5e 0x156c1b5885b0bc6) (w 0x27ac4848671142a 0x254c5ed86ed0dd6 0x7c414d8855044a 0x182c1b381d902de))))))) (q (q (q (q (q (q (w 0x213442182790c1a 0x24c4138b3b0fb6 0x1e4c655885908a6 0x1be425340939832) (w 0xdb41d543678c56 0x3064049876e8757 0x740c98c948127 0x30d2253c093018e)) (q (w 0x75c338ca89005e 0x3bc00e82bb0bd2 0x129e04984a7020a 0x10f24ccc14b14ed) (w 0x1c5428d409f813e 0x182c23a836d0932 0x3b451f47158c1a 0x129e04984a71427))) (q (q (w 0x29de1bb8a3f0221 0x21da59dc0930326 0x1794441852d0ae2 0x1b9c38685190a56) (w 0xf4c1e084750936 0xc1c306860b05d2 0x21741b687bb0612 0x268a184c8650cfa)) (q (w 0xc2443947bb8192 0x6540bb84a71676 0xaee04982bb0126 0xc2614b8299001d) (w 0x1ba15dc2bb1929 0x2d6a037c6230c6e 0xa5c1498b5f05c2 0x17a41fe44a78532)))) (q (q (q (w 0x18de049841301da 0x2cee15e809d18d9 0x210441d852d1935 0xd34170876d1072) (w 0x10d431b81049833 0x2cec0c88a768c6f 0x30843b64a7785f6 0x2cee2f583b105c2)) (q (w 0x3b421f811d0672 0x29dc06e810301de 0xa5c14980930c6e 0xbec17282bb094e) (w 0x29de61d81048c6f 0x27a442e84a30e29 0x44435986ab0d76 0x644353856d124a))) (q (q (w 0x54c26d8177036a 0x31c22185d518da 0xa64220843b0182 0x18dc2f485eb05d2) (w 0xa4c14b84a705ca 0x27a38ac0930576 0x64415b81110182 0x17545678c18813f)) (q (w 0x30421e844308ae 0xbdc1bb809f18da 0x18342f285eb0e2a 0x4a414b82930126) (w 0xb9417482bb094e 0x2a6459d409f8c6e 0x3bc07689a9023a 0x18dc04f80dd0206))))) (q (q (q (q (w 0xaec25382930126 0xc441fe8608813f 0x3bc4ac44a78616 0x27cc304c0c91346) (w 0x20c231bc09f0126 0x5238ac81505c2 0x22b438a8291051a 0x1f62567c2bb0fde)) (q (w 0x20f259dc9d705c2 0x172c2cd8c198bd2 0x210424c86eb1212 0x182c17083e5107e) (w 0xb342fc4c218c1a 0xcc30e86250a7a 0x2aec50a82350146 0x24243cb80d701b2))) (q (q (w 0x1ba43758645132a 0x208c22984990de6 0x20243b587b3104a 0x205c40687d30f1e) (w 0x324408280af1842 0xe413c860d0c16 0x2b3c3048b3b01de 0x24c15d809f0c6e)) (q (w 0x24c50980930bca 0x172c2cd886a846b 0x114c24c86eb1212 0x1ecc412882308fe) (w 0x9e4306860b0f1e 0x182604f82bb0126 0x32443e0847f1171 0x1de403488868c6f)))) (q (q (q (w 0x29f653e88929427 0x2372567c0690f0d 0x166c3c24c218b36 0x32560348c918f12) (w 0x31fe306860b18fd 0x31fc22980690ec5 0x18dc13c8acf192a 0x114c2cd8c7e9957)) (q (w 0x224c44a8897195b 0x9e431b8cab0f32 0x24c04f86090bd2 0x3404985e9186e) (w 0x120204fc235018e 0x179404f42358832 0x1eec59d409f8126 0x1eee2f48c5c8c13))) (q (q (w 0x49c15e85eb0335 0x182c3f84b3b8472 0x2d5a3f8c44d0c1a 0xb8440f4b578c1a) (w 0xb844094c5d9076 0x14cc2f94cab905e 0x18ac39b86a90b56 0x29c01b80350ca6)) (q (w 0x265406b80d9014a 0x126437986e90c8a 0x20e4420844b08fe 0x1f5c3c887b50eda) (w 0x183430588291066 0x2546364caf84f2 0x1b445824cb1857a 0x2084659c44b0da3)))))) (q (q (q (q (w 0x32d6306860b0f1e 0xb843c88cb3195d 0x6844f985c3196a 0x1c5431b8cb10336) (w 0x2cec2f285eb0bd2 0x182c05787010206 0x41404f8cab0c1a 0x18343058b1a9677)) (q (w 0x32be2ec883e9637 0x32ce3b582e10ed9 0x32d61b783651595 0x4b265bc14f03ad) (w 0x84c15e4cb983da 0x169456f8a969977 0xf345d78bdb12a6 0x32fe2298bda997b))) (q (q (w 0x2822660c02b03a9 0x330e2ec85db06c2 0x170420d830d1659 0xc2c1eb4b2d9986) (w 0xc441e943d587aa 0x3316270855e87af 0x15b2663c2d505d5 0x13440e84cc989f2)) (q (w 0x332e0d981d283a3 0x1322666c36d08d1 0x341a04bf197e2 0x200a667c3fd1726) (w 0x145a401c6130a5a 0x140426c4cd18302 0xdc01a892899a7 0x335e1498b6699ab)))) (q (q (w 0x336630a861911d9 0x318c66dc29304e1 0x4b4089810f0bca 0x128c496875c98c7) (w 0x2d161f38b44925b 0x27c616f80e713e1 0x216466ec44d0f25 0x1cb44bb8c1e99bf)) (w 0xf342dd85631082 0x7c40f4883b16be 0x307e3b681d903da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,80273610948624),(19,6937391252185562137352696987500616),(29,450648864058654192851753549853),(32,32039412254177977467813894),(33,95663820357678),(35,1427404240209083495441722945334014086497189922),(43,16616688715103144019930474951534026758),(55,19948973277228446670471174),(59,95),(73,118209983750207),(79,14429921343),(86,12013715603),(97,1094493471136735379),(135,873790146729820294),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(140,14905419600110310195234),(141,873791246241448070),(142,873793445264703622),(143,873797843311214726),(150,107214464712872),(159,7261830577983853547571568783458310),(160,10847144907794660253702),(169,819750800968704134),(170,1035927981531660455),(171,1035923583082487942),(172,1035927981128999046),(195,1338782648789837784812605715595270),(196,128107534688406),(204,837765199746654346),(205,1053937981860438154),(206,1053944578930204810),(207,1053944579064422538),(215,316950433158366403937813790768),(222,1067464173972308107),(232,8597223194668955984042),(239,13577348635934796931113),(253,16616688732438838669006218255830958086),(259,11289668611578937106450),(260,282280554095039643588122443794),(261,11289920815357093109778),(269,837769598330101906),(270,1089973376620331187),(271,1089971177462849682),(272,1089973376486105234),(273,1089973376620322962),(282,14832836812),(283,129359342613637189834522644),(289,111225898334040836727767088),(307,9150634525731381903510),(337,5111781311226121239412233716981960),(338,2332724719933924086383570313297926),(349,118209916559423),(353,4192714342501109059612010883309064809450373186),(369,1751934893556154414),(374,80273610948675),(383,12987084355170590187600),(384,12470512451469747757074),(386,14794739153262386675778),(388,1121521663957368967),(405,12027664488512367419398),(406,12027736546106405347334),(407,12027736550504451858438),(409,1121523315976560841),(410,1121523315976626377),(413,127007553347719),(415,963883583378350214),(416,1035941177416278150),(417,1035945575462789254),(422,1135039059170410542),(426,130567825837508035028238344),(435,282281160255261575416230772770),(437,20771641895413477735266988153133924386),(440,3936251688831021646868733900778557884997058589),(442,1080932637562347579),(443,14429667463),(447,128656552321162),(450,1630361895557636173),(454,13651113095329265180727),(455,7627077366491404415415201427030093),(457,113643749955250747489984537),(459,8412710712439840768194),(460,851282596369686674),(464,1085489020191482032),(469,100949253964441708053258310),(470,7969961829225159319755),(472,8634004063681048330266),(490,16107839694),(491,117112015798472),(495,247614002861602096447494873094),(498,136351656386614),(501,1139514621251878958),(503,12470404365078758055954),(504,2312442308819152052944432278290450),(508,133055269994707),(509,117661972979858),(510,133055135768722),(511,133055269986450),(517,4237315833064303522959802078134545244209348674),(520,126034796753829742013726740),(537,532377693172998648643257163910),(546,9187564043226314367183),(558,16644776150),(559,2596405949208588921591292731006993),(561,132503702012077),(577,2064605),(578,3023201),(591,136905573990589),(594,194620672491619),(595,9150675049881019793554),(596,194621209395299),(598,20106946762926914808466907235166257186),(599,1062978720112394410),(600,133056612294850),(611,114852675792881974466011165),(627,13208413748962376736809),(628,8377150211930636942867534420050007),(633,13318999609771288756258),(634,13282196222757367775272),(635,13282196226605859799080),(637,9298244509318174679241),(639,70126220951343373106135234),(643,1080992019110232232),(644,1117020816129196200),(645,1117024664621220008),(647,4650209049288385189583074884517069763633700946),(660,1090003058870067217),(667,25577393810342749760629556947743772732714110763015),(671,316950433158366403937813626897),(672,13429788191944845393964),(673,13429788193594314162220),(680,2596433186609757704566984049025086),(681,1135039063399416012),(682,1135037413930401964),(685,113643491664796120766554137),(695,8892375592454766067885),(725,13724918087124272185396),(726,13724936101522781667380),(727,13724936103172250435636),(736,1135041812513849524),(751,1121528813870399686),(765,136904768684201),(772,7932883658303880609855),(775,237503102304318),(782,14351864145614343323654),(783,8486466158039662125190),(784,14499438098204019736582),(785,14647012050793696149510),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,118211393167510),(791,75264635363109006095352008),(792,12654745688531666354198),(793,3547451),(794,93695994050526330485137446),(795,2064477),(796,3350799),(797,3481873),(798,3514641),(799,3547409),(801,963870935705796694),(802,3547417),(804,3416349),(805,3514653),(806,3547421),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(810,1801474489457229870),(811,1819488887966711854),(812,102816082608267),(813,3186983),(815,14905428604010761609222),(816,5111783787408652626005325860470984),(817,8929034874177625145458),(820,3481903),(822,3547439),(824,8929192497414596083847),(826,11326598117525976858630),(827,14499591248083033849922),(828,129204361674891),(830,1695939),(833,3547447),(836,3383611),(837,3416379),(841,114852675792889122835365948),(843,127243279833567804797796360),(844,128452353245149422426865676),(845,3187043),(846,80273610948709),(847,3187015),(848,2028448957264014187361744988487686),(849,3285319),(850,14942313105852063088706),(851,1035908187906162790),(852,15052993570294320398402),(853,1089951383434608754),(854,69520023853914703256535174),(855,1080944184179867760),(857,80273610948636),(858,1116972981198831736),(859,2150183031385254387290908018622474),(860,38690238400127003687092253),(861,1053922586415644778),(862,15975159617400802197542),(863,3383631),(864,3481935),(865,3514703),(866,3187027),(869,15705358563),(870,3383639),(872,316947410142773538019747749910),(874,3514711),(877,3383643),(878,13761568335255637671942),(879,2434178864865468816033824912195636),(880,3514715),(882,136355079839911),(887,13023977845517972111420),(888,68725584363582),(890,13892198471),(893,8486326530506415587462),(895,3449191),(896,117659959222411),(900,13318999627365622546498),(902,3383659),(903,3416427),(905,3481963),(906,100067235807295),(909,14610325769466728251436),(911,13466573562360965169186),(912,826976288808761382545797021775),(916,1661898637552844880),(917,9298244509318241714379),(919,3121523),(920,3039535),(921,3449203),(926,9187316319954550644782),(928,1697927434571841624),(929,94905288935628472513347613),(931,963870935907123286),(932,7932937716893443678254),(933,68915929865480813025755282),(935,1715941833081323608),(936,9298244509316563960009),(938,846785747288966696202599587919),(939,3383667),(940,1135040712935071945),(941,230906032537662),(942,233105055793214),(943,1121529912375042229),(944,190773858123838),(948,316944992291134308760995618878),(953,20106703344301110340738612848971055138),(966,80273610948632),(971,3122240455364105195389349438561857214248787978),(984,8486331036855090684078),(989,968382784086392978),(1002,133055471313042),(1004,819735405792378934),(1006,837749804301860922),(1008,1035943925054292115),(1009,8006855317920656318642),(1011,927821796849270862),(1013,963869287847886934),(1015,80273610948698),(1016,309521584070549423609587621913),(1018,9298244509318241714380),(1020,199569951146046),(1022,309519165923820839817278324815),(1023,9187573055923462799573),(1025,37783101309060161110409278),(1027,1135006073687965820),(1077,102816015073326),(1085,1040449725315334227),(1143,1504246261309063238),(1144,74962256293719262833090758),(1145,196819561537603),(1146,196819561537571),(1147,1135041812513890484),(1148,8782738975626274227393163868626986),(1149,13893189833),(1150,3383655),(1151,153521189446297461233054695446),(1152,2941231),(1153,13245041494491788558374),(1154,136354877718617),(1155,136355548889177),(1156,3449209),(1157,316949224232533276310196650032),(1158,136354006204625),(1159,1094503917638443206),(1160,1657386792527921231),(1161,38690090808160014964293657),(1162,38690090862203211029807160),(1163,13872496542763753201752),(1164,227057741840446),(1165,11474451341127078051896),(1166,38689094494810157191938074),(1167,38690090862203211029659704),(1168,194072393007166),(1169,576512435256164414),(1170,118207634554970),(1171,131956831207505),(1172,2028448957264014187371642338213922),(1173,3481959),(1174,316947410622438425180156444710),(1175,38690090808160015501213752),(1176,316949224343254281396377288766),(1177,13892149319),(1178,74962256293719262832951494),(1179,1040456872678252694),(1180,8412692695292820635842),(1181,113813212455110),(1182,104575551798932480008347677),(1183,119311374639255),(1184,91277699689437103546294314),(1185,38690090862208708990664784),(1186,16107044957),(1187,235304079048766),(1188,170982648823870),(1189,103370795438876117873385494),(1190,13960339527),(1191,873799495061913738),(1192,101167352135703),(1193,1585329197550338065),(1194,101167351906451),(1195,100617327796378),(1196,14429905050),(1197,810743601982406702),(1198,936862535705477259),(1199,1085481323408703627),(1200,14020088512500382261301),(1201,132506722082992),(1202,1117008717742071867),(1203,1103514961828012178),(1204,36574175471425633317494801),(1205,132506923163821),(1206,837771247731761298),(1207,1044962122311065775),(1208,3121505),(1209,963850593868234838),(1210,4464634533977390506009),(1211,3514721),(1212,3449143),(1213,2892123),(1214,2842939),(1215,2596457950851484377201856932700189),(1216,1134987379708313724),(1217,12348530737),(1218,1121528813870399654),(1219,134704738779336),(1220,11142585555746422120490),(1221,3449175),(1222,102264984387719),(1223,119311374639304),(1224,96768768712843),(1225,2892119),(1226,3416445),(1227,9187573042176412975271),(1228,6899906538516851638407),(1229,1135006074023149614),(1230,14315123807345938333762),(1231,1139547611231617208),(1232,9297996783847455662247),(1233,7932924192900087103622),(1234,102814740168794),(1235,12550586507),(1236,14430003350),(1237,132503769120943),(1238,2580791),(1239,18136064257745605194104854),(1240,8412692696942356586690),(1241,127005875372207),(1242,132506654793903),(1243,1585337443753320528),(1244,2892111),(1245,3416411),(1246,2842967),(1247,284754622187009192525403045914),(1248,11812593707),(1249,76170812975766242443280558),(1250,1135004421198839854),(1251,1139547611231748312),(1252,136351656714294),(1253,2941271),(1254,1044962120432017583),(1255,127005875364010),(1256,1089997560506671187),(1257,15503745190),(1258,13208413754460270542886),(1259,783706608773414958),(1260,136354877939814),(1261,102816149790859),(1262,74962293209726508034556072),(1263,134702658117778),(1264,12282355881),(1265,16644964481),(1266,16711983288),(1267,132505715417264),(1268,131955959652550),(1269,3481969),(1270,8892357580805304344770),(1271,16107872465),(1272,316941063208429071974319644701),(1273,136351858475181),(1274,11745411121),(1275,3039547),(1276,132506721845357),(1277,76171219020309195453202601),(1278,118211460325511),(1279,1035927975893524519),(1280,3039601),(1281,8892366589103936454790),(1282,125908511481958),(1283,12655042961844489355320),(1284,8855486620552901755047),(1285,102816149790893),(1286,136905573728361),(1287,2028404384168011861222355525255174),(1288,2170465435547780508135207559380998),(1289,13825163311),(1290,1693419988129865753),(1291,3416435),(1292,100616455241779),(1293,3039591),(1294,2941243),(1295,3121521),(1296,114363102060679),(1297,13651153631026661179442),(1298,284744949599716521441556217878),(1299,1035945575932575878),(1300,1053944579265749130),(1301,2974011),(1302,132502963167313),(1303,76171218804135863852040361),(1304,1135039609732268201),(1305,9150422825756194070571),(1306,13355960682703672369194),(1307,245127845437653925773738852358),(1308,64987437582166171482939526),(1309,14020102025498824499229),(1310,109412029912708484048576559),(1311,14429667475),(1312,1261591),(1313,13208332681418425950255),(1314,15369437304),(1315,14020102025498824900637),(1316,8523413684433464967302),(1317,129206509420683),(1318,1085497266394464432),(1319,13023977843318680387640),(1320,927843781712404497),(1321,13577380161131920089105),(1322,17115838850114959986196219847254360074),(1323,129205167063215),(1324,13651108582383788974135),(1325,896339314846300357177528246319),(1326,12685009069),(1327,11745444009),(1328,596758736461362113949749231792),(1329,94904919870141509616984090),(1330,13355929156954310008879),(1331,2974007),(1332,963836846482595895),(1333,103366375375017),(1334,132505044328646),(1335,38689094494810157191938090),(1336,1085497268072218825),(1337,1049465171377447046),(1338,1035947225669755014),(1339,873796744336457862),(1340,85837127803408787347546131),(1341,6775131975356348764950071230414920),(1342,9298248997517256466510),(1343,13873000952519625211960),(1344,931003754997875986706373214264),(1345,114852675792884724251983932),(1346,11208441991),(1347,127008023109834),(1348,118211594215559),(1349,84628054112583101765001223),(1350,8412710711340798976150),(1351,96768768565387),(1352,118761685573767),(1353,113813010833543),(1354,117653516017691),(1355,13023977838920633810992),(1356,968389382498336903),(1357,1878064824006098994),(1358,1630433364417462314),(1359,851277098341736614),(1360,114363102093451),(1361,257522660594037598166517596182),(1362,94907170881826359653916698),(1363,13651113095330943262770),(1364,1121528814205796553),(1365,977398780709625990),(1366,95665095581742),(1367,316950433453550339013697060920),(1368,828762948898046099),(1369,576512435524665406),(1370,38689094629935189986885658),(1371,133603012305043),(1372,562999986703908926),(1373,84629271881429188815798289),(1374,2028466290842674116885172300431366),(1375,127007620407462),(1376,119305400967230),(1377,132506990739625),(1378,13356005721448725102666),(1379,1121528813870252208),(1380,4722762847470978908182),(1381,2028466291749516060052333485178886),(1382,72544146377539579370864806),(1383,136347495555119),(1384,129206845071506),(1385,36574175471425634928361497),(1386,1040449725517127830),(1387,1558314196654440474),(1388,316946806048807617728801538065),(1389,4722780864069048614938),(1390,1053944579131490442),(1391,20771641885508748347590385332159676450),(1392,38689094494807957900247062),(1393,4722762843622621134918),(1394,1085494518957400233),(1395,12987084355170590228505),(1396,12618523257621661278230),(1397,228707009282110),(1398,4722929484506019119133),(1399,209465555796030),(1400,38690238436163497690366014),(1401,4722929484506220658750),(1402,1044962122311196807),(1403,9187577559523492823249),(1404,113643749955250747490099225),(1405,38689094607411143730716697),(1406,38689094494809606832078874),(1407,5111783787106199801156788100366530),(1408,7932973744041195815046),(1409,38689795660254836148273169),(1410,103367400751576146292432918),(1411,8892375591904943341744),(1412,132503769120937),(1413,15975159621249294188566),(1414,69521204589670402503540930),(1415,12987084350772543717455),(1416,118211594469465),(1417,8486331036855090659496),(1418,1562819445750726736),(1419,4169450606599028277327),(1420,13208413754460270772294),(1421,3394597274164025352214),(1422,1121523315976634537),(1423,1121523315976364201),(1424,111225898279992691517685777),(1425,70126220951341723301773506),(1426,1040455772629418119),(1427,1121530463808970968),(1428,129206576603275),(1429,13892198475),(1430,5111783787408652626005323712725159),(1431,38689020824942297481789462),(1432,103367400751576146292432966),(1433,72846451628433328431497410),(1434,7302553858654636807934968194465862),(1435,1085466478122483758),(1436,1094493471136465043),(1437,56826413437437136883367999),(1438,221207),(1439,576512435524599870),(1440,12349472829),(1441,128105722544297),(1442,284754622187009191974774816790),(1443,1040450275608510671),(1444,1121528814205984976),(1445,1612380482799722594),(1446,118761685827719),(1447,136905573990583),(1448,1117010361103884343),(1449,111227595448006416687038510),(1450,3121511),(1451,227808473537925018619830550550),(1452,38690238436155800974508092),(1453,1121498023719174190),(1454,129204293681198),(1455,819754099772031030),(1456,316950433268988321583170281501),(1457,12802319643320634392602),(1458,517286693199637728055689100903967705489437),(1459,102816686669997),(1460,940873120095320660024565923891),(1461,824254399454986286),(1462,12617996332616565317657),(1463,1666466560019808338),(1464,13466573579955298959426),(1465,2271899778577775247328590166507564),(1466,2271899778577775247328590166507581),(1467,9297942706013082640430),(1468,20771479616325677961960456857401491490),(1469,9187573052624927908041),(1470,118761685434451),(1471,1085496718383251629),(1472,13651153631026661310546),(1473,136903694131257),(1474,136904768684215),(1475,70428452356703584194584726),(1476,118761684885575),(1477,38689094629935190389637146),(1478,11677704238),(1479,940873120095347694268727517276),(1480,132506721845329),(1481,1089989871509602502),(1482,1089998117913944265),(1483,1085494518957662409),(1484,101167352037427),(1485,132502896591014),(1486,1080992019110232241),(1487,132506990485680),(1488,1049465169229701254),(1489,3357703783266551832602),(1490,67963555842068352477073370509482319890),(1491,127558852821063),(1492,129204294139950),(1493,4722875441310490812478),(1494,916177787583101432530488442964),(1495,38690238436155800706056221),(1496,12987084357369613451293),(1497,127008761258150),(1498,13873000983856176635992),(1499,1044962122311327951),(1500,1089989871509577929),(1501,139099898331182),(1502,139099898724398),(1503,1094477526137757862),(1504,136904768422005),(1505,2434149150677748508063339809095720),(1506,136901815623856),(1507,38690238400127003150213149),(1508,8560329705972183711912),(1509,8929061901822569136274),(1510,8929264565456209068167),(1511,13208765036330985783399),(1512,75264524651118265860980930),(1513,9187505488733838868674),(1514,76171514204269013099806900),(1515,76171514204273961640591561),(1516,76171514204260216671240372),(1517,38689795678269234657755153),(1518,76473745650164372365574357),(1519,1139547610493149365),(1520,76171514204266814009647305),(1521,13577366650333306880080),(1522,2028384577127457100133599765872650),(1523,38689906390261073732845630),(1524,1612416766616059942),(1525,3357667750071486357530),(1526,941322697173598270),(1527,9335174030111171870889),(1528,35063091988392191936053318),(1529,1121515068766748853),(1530,9187564044322335940742),(1531,921139219441970303187357958226),(1532,13208918209852317950050),(1533,12987084350772543717393),(1534,127558852591715),(1535,1139547609419415733),(1536,1089989871509561545),(1537,76473745654669068081676334),(1538,15975159623998677270554),(1539,1121523863249158325),(1540,8929061902373466046630),(1541,1085495617328111782),(1542,8892380109250009637039),(1543,7933045816480721092662),(1544,1035927981598785670),(1545,1085496716772638891),(1546,15532735037343984844888),(1547,128656753606794),(1548,102816551944246),(1549,38689094629935190389702730),(1550,842273196279382070),(1551,5050926636941171499965597285597238),(1552,8929278042715825545322),(1553,1040428282691272873),(1554,851283146125410358),(1555,100060994592822),(1556,94905289007702009469853725),(1557,1080963971563511862),(1558,130303940485293),(1559,74962293209726508034547885),(1560,16643727388),(1561,1085495067371176112),(1562,8929192521607073153170),(1563,8929192519404828639367),(1564,8855378521515783422091),(1565,873796744135131270),(1566,1040455773166624934),(1567,136354006196424),(1568,70730646787499311108415622),(1569,69823804979453883109982342),(1570,73146875104243433853862034),(1571,599232499111764944048062873734),(1572,1026919682966675591),(1573,1026938926433222791),(1574,8486470663288824971398),(1575,16616688737389691836617105506075492358),(1576,68915929865480813361356946),(1577,1040432681274695830),(1578,963870386151374982),(1579,16174669994),(1580,873794544776331398),(1581,125358755668103),(1582,1080963977804906559),(1583,1053946229137170570),(1584,6862999537922155364410),(1585,5132066178271445055940234295951423),(1586,102266795933759),(1587,8412526042313250930856),(1588,38689869393186286190911514),(1589,8412553066109837049914),(1590,56826413423925238221193362),(1591,8412566576908987654312),(1592,100617059385479),(1593,9298244509318241452204),(1594,12550586515),(1595,32342123337931752686698513),(1596,102816082608283),(1597,132502896615590),(1598,32342123337931754699989009),(1599,4464634533977927442488),(1600,69823804974949734867583110),(1601,102816351084694),(1602,153824246902122092289668271055942927532049),(1603,76473708761179824573505709),(1604,12416573609),(1605,7785102510441376710682),(1606,102816552026166),(1607,131955220422673),(1608,1135040155125456912),(1609,8634004053240452735034),(1610,9298248950787743539247),(1611,16643735641),(1612,102264648908938),(1613,4169450597800854544401),(1614,102264648908935),(1615,74962256289185967532081198),(1616,12416573606),(1617,56221766037665589102788671),(1618,102260823253050),(1619,56221766037665589102796863),(1620,11745468586),(1621,963870387493060671),(1622,37783396492987538331861017),(1623,9003056044251095695414),(1624,56826413423925238221193367),(1625,100067235586064),(1626,2028466291749516073564784185065478),(1627,127005338452103),(1628,878300895263449260),(1629,6936818044362321772691),(1630,95792390635008610084652831444634393166558762537033745),(1631,316949224232551294005093277713),(1632,96768768532615),(1633,75264635363109006095089831),(1634,111225898316026438285582384),(1635,139100771778736),(1636,1121528814205984944),(1637,103915661418669),(1638,104576031423286146071388186),(1639,599232500218713724553526886600),(1640,13355929156955920621615),(1641,1121523315976249510),(1642,16617053857904990317674203731435069449),(1643,1121499123834814637),(1644,16913465473),(1645,136901480038566),(1646,837736057117794362),(1647,1116994968142667834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577650,get4 s2577650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c12385fd05b5 0xb7414e882f0126 0x137c60f82eb1996 0x20bc04985db0bba) (w 0x183430584430896 0xb7414e82df1012 0x307e1af850a8127 0x1e440498453107d)) (q (w 0x43c4a7409385ba 0x112422587aa99c3 0x3396229879a99c7 0x8fc2c7809d0441) (w 0x141c2b481d28b1f 0x30b42b64ce786be 0x74c02680f099d3 0x33944534ceb8136))) (q (q (w 0x33be1498ced99c6 0x134078809904e6 0x110c08181d3087a 0x2c5449e4ceb99d6) (w 0x182c3e78475079a 0xecc1a04b158c1a 0x16541fe830d13de 0x2c54672843d087e)) (q (w 0x13c5a78ce3120e 0x52c04c80f113be 0x40c13a8273029a 0x33ac17481f10886) (w 0x33b2678c29d0126 0x10f404c89df169e 0x33ce221810304e6 0x33ac1748cf107b6)))) (q (q (q (w 0x1e1a678c29d0126 0x9cc2c78453169e 0x33c43b1810319e6 0xa742218ceb05d2) (w 0xdb44704ceb8126 0x1e64225888499e3 0x33d611f827099e7 0x33de21e858f04e5)) (q (w 0x22dc44c8293169e 0x1e7408184530896 0x24c14e844319d6 0x33e64d1897299d7) (w 0x2c32397c72f0be9 0x132a67dc43b06b6 0x112c3d24b5596aa 0x33fe22587a899fb))) (q (q (w 0xb6a15dc2bb19dd 0x314254fc2e7153e 0xbac0f681e9025a 0x8fc11085b1153e) (w 0x29741754a9f84da 0x26aa677c99703d2 0x279459681f118de 0x1e8c1918b449a03)) (q (w 0x18342258cf30f3a 0x2faa681c63719fe 0x1efc3bb8a95191e 0x14c1b18d031132) (w 0x2f84087805f076a 0x28240e583070616 0x49c12389ab05d6 0x29cc0a180af1a02))))) (q (q (q (q (w 0x53467780c5170a 0xa744f28a9f04e2 0x33b45a78105017e 0x24c15d8ceb12b2) (w 0x546314be18886 0x27942fe82eb03d2 0x9c40a18be10b76 0x41405f80c5153e)) (q (w 0x33b45a789e5053a 0x24c67582bb12b2 0xb6417542bb8886 0x32467b4a9f83d2) (w 0x208c409873d169e 0xaec3c784530896 0xb7c14e84430126 0x176420d8a608127))) (q (q (w 0x9c215dc5dd18e6 0x752530cc090562 0x33ae0b88be182da 0x33e2677c0c118b1) (w 0x3244ac80ef01da 0x29cc67383b499ef 0x1d46185875099f3 0x3406185837f11f5)) (q (w 0xee4234897b136d 0x12341db83b506c6 0x340e2828c72936f 0xc2400a80190d75) (w 0xc2614c8297117e 0x19f408285eb1925 0xa7463a89a7021e 0x341e1918ac89a0b)))) (q (q (q (w 0x342622185dd19d9 0xc5425f845b0bad 0x2f0a685c30f0986 0x2f0e25b82ef0636) (w 0x34360fa81f316bd 0x343e41d83bf1059 0x12c2688c31108b5 0x10d449f44b185fa)) (q (w 0x282625f8a08927f 0x3392321c0c90c85 0xbe41cb4ce58892 0x90e3098242872f) (w 0x2aa23a5c0190e95 0x184434943d187a2 0x2a0e3098a828d27 0x321a582c48d1609))) (q (q (w 0x329c6514c878252 0x1c8624787209947 0x1d525dcc35d1771 0xc3c5eb4755891e) (w 0xd3603b834c97af 0x1d1a58bc48b162d 0x43451b474792b2 0x2c3e30d8b0e946f)) (q (w 0xfc257dc48915f5 0xc545ee43f185e6 0x2f360068bcc97bb 0x1ada36fc4bb0dbd) (w 0x123c2a846b785e2 0x28e60058a388aa3 0x26c20c3c109030d 0x279466149b185f6)))))) (q (q (q (q (q (w 0x330e0908d02994f 0x24c25e1c3231785 0x184455749318c2e 0x1ff624587fc955f) (w 0x2f6a5bcc4b916f1 0x12dc56f4bdb8c36 0x340e30a8bae95bf 0x117a1b5c4b906d5)) (q (w 0x41c52a445f8796 0x14fe30d853e94ab 0x6ba3b9c4b70ee5 0x1dc64f41af8c26) (w 0x250e30c8942993f 0x23e265fc619197d 0x121c02348f985be 0x1d2e096874a808f))) (q (q (w 0x2cc2244c48916d9 0x11646004b31891a 0x122e2458b0e96db 0x30ba587c617171d) (w 0x123c3b44b8f8252 0x2f1e30a8bc68ed3 0x300a4dfc48d137d 0x114422f4c0183e2)) (q (w 0x2d162468b4488bf 0x13a252fca5f19f1 0x11433a448d891a 0x20c05b822b040e) (w 0x16142bf846708ca 0x183425183e7160a 0x19d6027837e840f 0x1272601c84f18d5)))) (q (q (q (w 0x30be049860d0c16 0x15b2635c52d1081 0x317c0e64cf98baa 0x344e3738c2e98bf) (w 0x2e8a65eccbd195d 0xcdc6084d1587ce 0x20dc275813e9a2f 0x182c5208ac8827f)) (q (w 0x32d665a846889d7 0x20c423a80e715b6 0x1f5c049860d0c16 0x19c3da86db1066) (w 0x346668982dd0eda 0x243c2558af5067d 0x20e441e84a9027e 0x1b3416f8c7d1662))) (q (q (w 0x10841d287b511fa 0x1bac34b84df068a 0x2e9437c8037185e 0x18c310865d0c1a) (w 0x344c35f876d00ce 0x2b2405987d71052 0x182c0498d190636 0xa7463282dd0f22)) (q (w 0xcfe0f88c32827f 0x1a5c26f84e31076 0x12ae1a283a5063a 0x6cc32ec24718cd) (w 0x7540e982eb028a 0x16ec51d88408d2f 0x1a5c0f481ed1946 0x13b441f85d90b32))))) (q (q (q (q (w 0x182c26f833f1076 0x1ba44ca87b5106a 0x20bc1a2809f074a 0xdc2558837027e) (w 0x30bc375876d0f22 0xb7c4048093053a 0xb5c635490f85ba 0x6cc2928c671072)) (q (w 0x2c5c0ec81d305d6 0x135c41d81450ac6 0x27ac41a833f09b6 0xd1404f83a50dda) (w 0x12ac41b813f105e 0x24c61786eb006e 0x117c18c82df1012 0x1db4306860b121e))) (q (q (w 0x322a19fc2dd0f22 0x65c4188c0f01ce 0x20243da80930c16 0x3192255c2dd05be) (w 0x12ac41c8a3b98fa 0x319c16b884108fe 0x20d467581d314ba 0xc6416f88090f6a)) (q (w 0x1834305890f08be 0xbac19f87910eda 0xa7409f882f013e 0x2c8441d433f85ba) (w 0x243c19f81d903e2 0x1db416f88090c16 0xb7461786ed13d6 0x2f405380d6867f)))) (q (q (q (w 0x15c320899d02ca 0x1f5c41480090c3a 0x2f602a80591066 0x3540428ba318c9) (w 0x19c05e80df0146 0x1db43c8809300fa 0x1bcc322863f0f6a 0x20ec2b1833f027e)) (q (w 0x27ac30581d903e2 0x328c1128c2f0dda 0xb7c40481ed03d2 0x24a205ec29d05ba) (w 0x3e423c847d035a 0x3e606f80a301f6 0x14ec41c85e31081 0x3e430e44798a62))) (q (q (w 0x11e4312806300e6 0x20a405e8033006a 0x1db43c888330fae 0xcfc379864d0f6a) (w 0x7640f8883b0ac2 0x182c61786ed13d6 0x7b40f48ca3044a 0xa7416e82df1012)) (q (w 0x340c2fe884080e7 0x138441f85d90b32 0x1ed4049860d09be 0x27c03982eb057e) (w 0x2f616e813f105e 0xa743da8a3b0ed9 0x178c41c447985ba 0x75223cc2dd08f2))))))) (q (q (q (q (q (q (w 0x16641b5883f194e 0x11e4420847f0bee 0x2f45908b1703ca 0x2024049860b106e) (w 0x1db43eb882905be 0x265437689eb0f6a 0xafc19f8c2f0dd2 0x155c04f807305d6)) (q (w 0x2f616e813f105e 0x20f42698693195d 0x14b441c85e70956 0xb5c4208bc708fe) (w 0x74c52e81451946 0x183405e869703aa 0x1ed441a82df1012 0xafc61786e9132a))) (q (q (w 0x20bc04f807305d6 0x2f616e829d027e 0x319a19fc063146d 0x180416b856d19d6) (w 0x28ec01d447994ba 0x20ec23c884108fe 0x27c03982eb017a 0x24c305813f105e)) (q (w 0x1db441a82df1012 0xee14e82dd0f6a 0x2a1c25580510339 0xb6c0918159066e) (w 0xbac0ea81d314ba 0xb7c404803b105a 0x1ed4420847f013e 0x32f2039c2dd053a)))) (q (q (q (w 0x328c2b1822509be 0x7c40f481ed1076 0x17dc2cc807303b2 0x182c420847f0592) (w 0x1f5c41480930c1a 0x27ac3da876d1066 0x30bc37489950dda 0xb7c4048c5b013e)) (q (w 0xec416829d106a 0x138441d407385ba 0x7542ee81f1107e 0x132421b812f09be) (w 0x31042518105099e 0xedc5438319106e 0x11d4073846906c6 0x178c41e88311072))) (q (q (w 0x27c62d80730bc2 0x23f436d88350c1a 0x20b414e87b51a26 0xb7416f88090076) (w 0x2f60738c6880e7 0x20c441e813f88ea 0x1ed4049860b0bc2 0x12ae16e8073105e)) (q (w 0x2f6049860b0179 0x3192320c4a30995 0x11fc039882f017a 0xa743da84ab1082) (w 0xbc539469785ba 0x7c42b681d509a6 0x39c29689b71076 0x20f42f388311072))))) (q (q (q (q (w 0x2f1c23f852b0d2e 0x1cc41784ab1082 0x20b43da860d0c16 0xb7416f88090076) (w 0x1ce005898c8077 0x27cc17544ab820a 0x1442938a288d2f 0xecc0ea890f83ae)) (q (w 0x7c4615498d8772 0x20244c6882d03aa 0xec16e829d05be 0xec16e8c26931b) (w 0xbc2698ba09453 0x2bd61e6876c9477 0x28ec2b98c0f9076 0x20b401d83b9076a))) (q (q (w 0x26364c682dd1452 0x20244c681f1181d 0xee01d82dd05be 0x1d1423f89770931) (w 0x208c2a685cd104a 0xa44149828d12b6 0xb7c306860b04f2 0x1ae24c6c03b0126)) (q (w 0x209235cc60d0c16 0xafc35c8a298c02 0x24c3d9898d05d6 0x15c4295857309be) (w 0xbaa4c6c3b905be 0x319c607c28d05ae 0x1534615c9e1184f 0x225c1e08788985f)))) (q (q (q (w 0x1d941e087bc9867 0x31ae16486b898d3 0x322e0498c3318d2 0x148c02881b50339) (w 0x32be1d981d30a47 0x14244ac845b169d 0x6741858311009a 0x133265ec1b50aaa)) (q (w 0x32bc6454d1391fa 0x12fc295898d185e 0xec14e85730ae2 0x24c635498d8772) (w 0x31ae14682ea985f 0x322e148828d18cd 0x319a68cc30b0aa9 0x74a68dc1d50286))) (q (q (w 0xc8c2664d1d833a 0x2ac605f8ab09a3f 0x12a2690c12f03a9 0x1d542678d238df2) (w 0x1afc36688fd174a 0x182c24a8b2f0dce 0x182c5644ba58c1a 0x1b9c26f8d129a4b)) (q (w 0x227423c849d18e6 0x4bc306860b1a4a 0x74c0c6819703aa 0x1ddc63e88989a27) (w 0x344c19187bf1142 0x74c0cb898d0126 0x176c68883d29a27 0x34464ee8571173e)))))) (q (q (q (q (q (w 0x11e41238c73197a 0xbac68988bb18ce 0x278414e80af04d6 0x65c01d81d5029a) (w 0x22ba23cc1d3031a 0x23443bf87c718fa 0xbac11d8272997b 0x34966458c671a27)) (q (w 0xc3c18984bf160d 0x25640c684791a4a 0x11e601d89e103a6 0x6d452e8bc513b9) (w 0x5344f081d30252 0x341c3534b0783aa 0x4143a380af017e 0x7540a6814b08f2))) (q (q (w 0x263401d80930c16 0x39c23a8cb488f3 0x10b440a8cb58c1a 0xc9437386cd0db6) (w 0x1ecc275849d0636 0x205c4098105015e 0x183430584790fa6 0x25644c6809305be)) (q (w 0x14ac68844798076 0x91c44b87bd185e 0x322c63382eb05ae 0x7544f08b07029a) (w 0x256423c88111116 0xf4a23cc03b05be 0x3494609830f0626 0x1340ce803b0206)))) (q (q (q (w 0x2746264313853a 0x344604f82731346 0x74c4f08b070625 0x208a189c4790076) (w 0x137c13c82930b9a 0x6d40d9856d05d6 0xb7c14e860b0332 0x20920ccc03b0126)) (q (w 0x349e295854d178e 0x15c5a783931045 0x3fc2cc80a3014a 0x209423f8d0301fa) (w 0x116c0df82bf05b2 0x137c1e98311073e 0x349c2b68571173e 0x203440b87d30076))) (q (q (w 0x2424379864d0f1e 0x24c24e80670dd6 0x1dac408860d0c16 0x344a1c9c98d05be) (w 0x15b40b6895b051a 0x20942a283b0873f 0xe4c1cf852b178e 0x3744c6803b0c1a)) (q (w 0xe7e08182df0f66 0x256a0ccc04d0331 0x882689c291051a 0x344c13a4d298132) (w 0x37401d839f0726 0x24240cc81030f66 0x182c049849d0dd6 0x66616f860d131a))))) (q (q (q (q (w 0x8ec11085e70761 0x27c13982eb0132 0xec14e81030332 0x11e418982df01ba) (w 0x15b44848a7e8333 0x208c24e8d270dd6 0x182c13c82931a26 0x263401d80930c1a)) (q (w 0xab2189c2df0f66 0x2fac10483938a26 0x205414380e714f2 0x20842f385cd103a) (w 0x340c2d3859b09be 0x20942b68c2f08fe 0xb740d082d90376 0x18cc32682bf102e))) (q (q (w 0x127437589090de6 0x18344c6860b0126 0x165a1cfc2df1046 0x1344410881315d2) (w 0x9c42cd80af0e92 0x277411d882504e6 0xa74306895b07d6 0xbac40c803b0126)) (q (w 0x15b42cc82df1046 0x1d262f08c0888f3 0x48c0b68a7f85b6 0x1b3414e856d08f2) (w 0x182c049849d0dce 0x1e3c1cf860d131a 0xec3d9831305d6 0x2f1c514439f85be)))) (q (q (q (w 0x171c1cf84798a56 0x1bac48482eb0f66 0x182c0498313093a 0xb7c411860d131a) (w 0x183416f8478873f 0x884006815688f3 0x2ba611d8a611453 0x2054073839317d5)) (q (w 0x7e457485e7103a 0xfac41289c3185e 0x137c1cf84f90a0a 0x1bcc31984790ada) (w 0xc4c17582bf093a 0xa74306860b0f66 0xb7c01d898d0126 0x31640288a028627))) (q (q (w 0x74c6928ab10192 0x53433e8b0713c2 0xb6c09581d50296 0x15b21cfc2e5160e) (w 0xe7a23cc4bf0982 0x322c63382eb05ae 0xc4c4f08b0708f2 0x66601d829d0332)) (q (w 0x2362189c5930961 0x14221cfc8970646 0x182c5d7498d9a32 0x297416d4a038c1a) (w 0xa742d88247069a 0x329a583c19905be 0x34660ea8baf829a 0xa4c68c85e10699)))))))) (q (q (q (q (q (q (q (w 0xec0cc82df160e 0x13aa583c03b178a 0x8fc69444eb8646 0xd0a68cc10504e6) (w 0x289a692cc171a02 0x297432e4d2780a2 0x2f140ea8baf13c2 0x197614985c3148a)) (q (w 0x17f4604816d0bb1 0x19741a683eb05ae 0x2c1c0cc82df053a 0x197601d8293178a) (w 0x205405ec4750179 0xb7c3d988211026 0x34a65d78274960f 0x52c0e9804d1345))) (q (q (w 0x27c13982750132 0x34b6293837e9a57 0x142a697c5250961 0x228a285c4d91766) (w 0x24c08180c909d6 0x10ba275c3c10076 0x182c19184e1140e 0x182c6834a078c1a)) (q (w 0x34c629886249a0f 0x62699c3bf1a0d 0x13844764d359562 0x11d43bc4d3791b2) (w 0x1c0c4bb84991a73 0x13841da8319099a 0xf343c387750eca 0x18343058927077e)))) (q (q (q (w 0x4bc32e81990126 0xee401d81d5029a 0x238c6458ab69a77 0x22cc68080bd031e) (w 0x41469583431146 0x74c02886af017e 0x1e0c64783b50766 0xee469d88c30f96)) (q (w 0x7540a6814b0332 0xd8c30f4d3b8076 0x22cc23a8beb136e 0x41406e8d2b1146) (w 0x2e9230fc0bf0c16 0xd8c21988a30646 0x2e8c23a8beb07b6 0x4bc0498c7d01ce))) (q (q (w 0x234c43a87fb0296 0x22cc5d2c03b029a 0x1fc30f83d51122 0xec0ea814d0296) (w 0x34ec0cc87830f96 0x13ae27581048c3f 0xd8c1f484331145 0x2e8c5f58ba507b6)) (q (w 0xf5444888b301ce 0x1e0c01d814b0126 0x23ec4ac8342974b 0x31f6028804d076e) (w 0x187c3578ba503a6 0x5340a581990f96 0x187e69d803b03aa 0x289c1a185271a01))))) (q (q (q (q (w 0x43c05f81051a56 0x53433e81d318fa 0x340601d81d50296 0x289c6808527182d) (w 0x43c05f81051a56 0x52c33e81d318fa 0x340601d81d5029a 0x34f605f80131a21)) (q (w 0x1b3421589d513a1 0x182c24e86e711fa 0x166c6814d3f8c1a 0x3506049860d0592) (w 0x350e46a80bd115d 0xc8c44980bd110d 0x34fe0498d3f1a86 0x22544748755116d))) (q (q (w 0x1b9c3668d3f11ae 0x53430f8d01093a 0x19740ea812f0076 0x34ec306860b0126) (w 0x138c65a88b68eab 0xc8c033842b099a 0x232446b88950f0e 0x34fe049860d1002)) (q (w 0x22bc0738cb51745 0x1fcc446877f00ce 0x173425b84e109da 0x1d5455b82791a7e) (w 0x1b9c47e86db0d9a 0x340424e86eb1212 0x4bc01d814d0c3e 0x182c049865d03aa)))) (q (q (q (w 0xcfa3aacd3b0c1a 0x158c2ae82850356 0x138456980670996 0x221445387770ab6) (w 0x24243aa879b113e 0x1bb437588fd13d6 0x1fc69e849d0dce 0x1974049860d0c16)) (q (w 0x7540a6814b025e 0x340430f8d3b0076 0x1aa41c880f8867f 0x229401c859d0c4e) (w 0x31322cec4bb12e6 0x5340a580c9186a 0xc74033859c8eab 0x79c1448755110a))) (q (q (w 0x18ac327866f0d0a 0x6ac0b082310232 0x158c2ae85cd0632 0x24244ea88f311ea) (w 0x12ec32688fd13d6 0x1bcc37386ed0dd6 0x1834305849d1286 0x4bc16e809305be)) (q (w 0x79e270803b0296 0xa260648d2b12b1 0xec0ea814d113e 0xf6c58a88b685bb) (w 0x229c3c380c9189a 0x197416e81e70b3b 0xec0ea814d0296 0xcfc680861f1a76)))))) (q (q (q (q (q (w 0x23a405e88b683cf 0x189c059842c8cdf 0x1f9c08c85790072 0x58411887991126) (w 0xc8c19484bb0356 0x15742e688f311ea 0x275448b84cb0ac6 0x1b34306860b09c2)) (q (w 0x1bb44f586e711fa 0x12746a186eb1212 0x4bc049860d0c16 0x1a1601d814d0296) (w 0x75432e81e70cde 0xcfc680861f1a76 0xdac2f0889683cf 0x1734190832302c2))) (q (q (w 0x23cc47a85630aba 0x182c27089d5122e 0x2cc03d80d48cdf 0x46431380a301f2) (w 0x15742e682310356 0x193432289430ac6 0x156c37689eb0de6 0x24c24e86eb1212)) (q (w 0x30ba059c60d0c16 0x23641648d0306d6 0x21b4049860d0bc2 0xc6c22f42318fe6) (w 0x1dfc2ad823109da 0x242433787a3111a 0x1bb437588fd13d6 0x1834305849d0dce)))) (q (q (q (w 0x187c69d812f0126 0x754680814d03ce 0x23f469f41e78076 0x127437386cd0db6) (w 0x24c306860b03ce 0x7540a6812f0cba 0x340430f8d3b0076 0x8c62ce803a83cf)) (q (w 0xea18dca9f0029 0x1d407c42898512 0x158c18e81ab146e 0x27ac03389d50996) (w 0xa1c142864d11fa 0x2b4c37986e70dda 0x22143bb849d162e 0x1fa442f889b0f36))) (q (q (w 0x183430580390512 0x138469d812f0126 0x52c0a68d010462 0xb7432e803b03aa) (w 0x344203ac61f03ce 0x79c03a89730c86 0x7540a6814b067e 0xc6a03acd010076)) (q (w 0x1d543e889a30422 0xdac06482731a7a 0xc64191831d0f7e 0xa1c37388fd13aa) (w 0x12744a18b1704f2 0x1f1c3de84e115a6 0x1f3c3dc87af0f16 0x187c68080750f8a))))) (q (q (q (q (w 0x24c306860b1a76 0x52c0a1812f0cba 0x1d601d81d5029a 0xb7c03a81990699) (w 0x156c1b340f98bde 0x1bac38689090a2e 0x1ec08041ab8dce 0x1784583407b81b6)) (q (w 0x2bc06c41e780ea 0x5240ba82750062 0x79a018c2eb07d6 0x137c64f8031013e) (w 0x1bac32289090b9a 0x1e3c3b589530de6 0x183430580f9104a 0x66440f803b0126))) (q (q (w 0xb7c32e80751046 0xca419080b28063 0x2bc5b58ac90072 0x205c3e980930c16) (w 0xf343c787b3101a 0x208c270803b0ed6 0x66403a881f0cba 0x38c15640f985be)) (q (w 0xca419085110166 0x4bc0fc89d50996 0x1f4c07c827504e6 0xafc3d9880d102e) (w 0x18cc018827905d6 0x157437388fd0de6 0xf3432e882309c2 0x254c37689eb0c16)))) (q (q (q (w 0x18343c780930ed6 0xb7c01d8199103e 0x259422040b380ea 0x9d409789d50632) (w 0x9e405988130192 0x254c37388fd0062 0xec30680930ed6 0x1d440f865d1046)) (q (w 0x189a059c2df0332 0x2cc40d40f980c6 0x29842f18149103a 0xfac16b803b0bc2) (w 0x1d4018827905d6 0x66403a834d05be 0x16045d4403185be 0x8b4312869b094a))) (q (q (w 0x14ec2fb881d053e 0xb7c40b87d30486 0xc40ec8561098a 0x2ef441240758c16) (w 0xf842f088208167 0x1aa40538411102a 0x1ecc3c780b30a5e 0x24c0d6822d0c56)) (q (w 0x209440688170fa6 0x29c49440b385be 0x1ecc3c780fd050a 0x5d640688170fa6) (w 0xb7c3d980e71029 0x1934297853102ea 0x1d405982df0de6 0x13b42e28757132a))))))) (q (q (q (q (q (q (w 0x1bb44f5856109de 0x1ba4373803103b2 0x24c305860d092a 0x171403a8825177a) (w 0x2654373875705be 0x125437689eb0dd2 0x13bc30580930c1a 0x8ac1c9881c80eb)) (q (w 0x20842d685e70582 0x69c156417585be 0x167c2bd862b058a 0x1aa4352873902ea) (w 0x24f42348405070e 0x203440b87d30c1a 0x1ecc40a80e705be 0x1b9c36d86f30c66))) (q (q (w 0x1bac48485cb06d6 0x125437689eb0ac2 0xc40ec80930c1a 0xb7c40687d30c16) (w 0x1d627784ed00ea 0x7fc16080a5046d 0x66627984f482eb 0xe4402a801f0d41)) (q (w 0x36403e80a70146 0x5d40cc816701b6 0xcc00f80d482cf 0x3f404480e30c42) (w 0x1c1c0ff822f0b06 0x59405984f50332 0x1f4c0ec809302ce 0x1664262880d102e)))) (q (q (q (w 0x6843d988210bde 0x1e3c018895b0ed6 0x17642d88c090292 0xd3401d84df17be) (w 0xa74411873d0aae 0x32468c40b385be 0x16c4059834508b6 0x2e142ec834d0836)) (q (w 0x158403a88230e7a 0x1914326875713d6 0x1bb437489770c7e 0x182c24a86f30dce) (w 0xc40ec80930c1a 0x137c01d82df053a 0xb7c5568b8d0aae 0x844349882080eb))) (q (q (w 0x176412489951046 0x340c24c85990dd2 0x183430582c908fe 0xec68984df0126) (w 0x207c0f981f512b6 0x1ecc01882e700ea 0x2edc1d840b385be 0x12c440a8b0701ce)) (q (w 0x1ecc26f85e30bc2 0x171406b416785be 0x9cc3228823015e 0x28411e86f30bb2) (w 0x340c05984990b32 0x59c4e282c908fe 0x183430587b30f1e 0xec68984df0126))))) (q (q (q (q (w 0x207c0f981f512b6 0x1d616f803100ea 0x1264059c4751029 0xb7c049860d0c16) (w 0x7643058b5282cf 0x1d603a82df0062 0xb7c3d986e702cd 0x2ab4394807482cf)) (q (w 0x24c306860b103e 0xc459b807585be 0x21ec1d8417585be 0x2c1c0738adb0192) (w 0x182c2f185e1102a 0xec3d980b30126 0x13541db41e785be 0x8442cb83b104e2))) (q (q (w 0x2b6c1ed81750bce 0x11a41b180930c16 0x59c36d860d01ce 0xec3d980b3102a) (w 0x134c2ec416785be 0x324220882304ea 0x59c4108b071a82 0x20540738adb07b6)) (q (w 0x166401d80b30c16 0x1ecc164860d1a06 0x1762059c09305be 0x79c4e2416789f2) (w 0xc403a85570166 0x1d601882e905be 0x2c1c0648a990d59 0x2b6c1d883db0bc2)))) (q (q (q (w 0x178c40a847501ce 0x1ecc03a80930c16 0xec0f98d1303ea 0x9d2059c2df0062) (w 0x2b6c06485791696 0xec40a8b0701ce 0x23f43d980751036 0x183404984990dce)) (q (w 0x137c16f88210c16 0x20846a088230bb2 0x280c4e185990422 0x2cc41282c908fe) (w 0x256c3d980750126 0xec0f98d1303ea 0x2ce16f8031053a 0x5d6091812703ed))) (q (q (w 0xec13c8293193d 0x31120f3c07505be 0x5a40ab800d018a 0x2f7c2ec85b11812) (w 0x158c26f84e11046 0x79c4a986ed13d6 0x182c1a6876b079a 0x76401d80930c1a)) (q (w 0x1d440d829d0062 0x1d616f80b3103e 0x2ce4a7814b021d 0x39c0f3c4751715) (w 0x2fc0628c5883ff 0x1d940ff8778845f 0xd8c049860d0c16 0xf341df87750766)))))) (q (q (q (q (q (w 0x8fc13941ff8772 0x19e425842318bb2 0x8f61088270846f 0x8442da8baf04e1) (w 0xa7e60a87268513 0x23a2156c4e316f1 0x316216ec8d509c2 0x312418dc0150032)) (q (w 0xcfe0f481ed025a 0x158a1b5c28512d1 0x764049860b053e 0x1a9a14fc1ff0062) (w 0x7a462480150032 0x182c485439183da 0x7fc01881d90126 0x22ec14683908727))) (q (q (w 0xfae14680188763 0x3c00a80190d69 0xa4c279c8cb0823 0x156e0b781e9051a) (w 0xea2cecc8109b9 0x156e03a80310ab6 0x16b6005837d144d 0x19f4059822f12a9)) (q (w 0x187e2968bda845f 0x34d405980110d69 0x190c4d4463f9196 0x8c232ec01112e6) (w 0x2d5a337cc530a0e 0xf9c33780af08ea 0x1aac35980e70cba 0xc1c09687ef0512)))) (q (q (q (w 0x279469a80b30022 0x155c01d80930c7e 0x1d40f681e90ab6 0x261c2ec463f8062) (w 0x158a337c0c9170a 0x182c33784df0e52 0x7fc0ec80930c1a 0x19be01d855b0062)) (q (w 0x14e43f28acb110d 0x27441cf83230652 0xe7e306842d085e 0x1efc54a8beb1131) (w 0x14c4f48363073e 0x8fc4e682710396 0x2e142ec8bdf06b2 0x158c2b084b709be))) (q (q (w 0x1b9c37686cd13d6 0x24c306860b093a 0x2bc01c81ff03b2 0xec2ab82890192) (w 0x19bc185805f068a 0x7b431f89e5002a 0xc403a81e90ab6 0x5945e140538206)) (q (w 0x26dc3cb8563112a 0xc641c3864513d6 0x11d45f586f30dda 0x254c5648bdb01ce) (w 0x229c58a87cf07ba 0x23243c388b70f56 0x324029880110fa 0x24c306860b015e))))) (q (q (q (q (w 0xc40ff81d90076 0x2432029c63f0072 0xd8c219843d13de 0xf9c0738beb114e) (w 0x155c58a87cf07b6 0x1e1c13a800b03fe 0x5410888e9116e 0x7b431f81e91196)) (q (w 0x14c139803100ea 0x5202fc55b0076 0x17c4f28baf047e 0x18fc029827504e6) (w 0xec2ad81e903da 0x14e2ab80750062 0xf6c3038a8d0865 0x2f45d185ed113e))) (q (q (w 0x14ac3e388af095e 0x158c2b084e105ba 0x13c24e86ed13d6 0x84411d810501ba) (w 0x9d413981cb047e 0x182c095828d18a6 0xec049829d0c1a 0x170c0ff803103b2)) (q (w 0x17e03a800b00a6 0x125423985e11335 0x158c456872d12ee 0x9cc45d822109c2) (w 0xa74306860b18a6 0x76401d809305be 0x54009805303fe 0xc40f681e900be)))) (q (q (q (w 0x17e01882e900ea 0x9dc26c84bd0e95 0x137c27083b1029a 0x14c01d82790726) (w 0xc403a81ed03d2 0x2f44aa80b2817b 0x7b40f4803b025a 0x1aca05ec03100ea)) (q (w 0x84433e865d0d0a 0x9d413980b30296 0x17c05e828d1562 0x1d402981ff0076) (w 0x165c4a9878480bf 0x4bc26584a10af2 0x25dc47e803b04da 0x1b3421683db0e5a))) (q (q (w 0x183402f80af0e46 0x14c14f85990126 0xa264a9877e817b 0xec03a814d017a) (w 0x24c306872d12ee 0x2f42708288817b 0x24c306872d12ee 0xec03a814d00a6)) (q (w 0xa262f089d0817b 0x21b456f83dd115d 0x34da14fc4e10fe6 0x13842e1829f0512) (w 0x1b9c4a94289844a 0xcfc144842d0d9a 0x1584270877f1176 0x183430580bd0ac6))))))))) (q (q (q (q (q (q (q (q (w 0x14c0ff81d90126 0x1d4018814d015e 0x2b6205ec05f0076 0x2f43bb889f09c2) (w 0x24c306860b029a 0x32402981ff03b2 0xc403a803b00be 0x22942cd88a8817b)) (q (w 0x24c306849c8513 0x7642b1872d12ee 0x7fe30581ff0062 0x31f444686791979) (w 0x31435380bd03ae 0xec03a805f017e 0x7fe02981ff09c2 0x19e4146823d0961))) (q (q (w 0x142c25e8115002a 0x7a40f680bd03fe 0x170c02f80bf018a 0xc401d855700a6) (w 0x27bc22d405380ea 0x16745a783b300bf 0x8442588bb30a16 0x1341388959047e)) (q (w 0x540eb828d00a2 0x2f60a6800b0cf2 0x1abc059828d1891 0x253a059c1f11186) (w 0x230c05e80b307d6 0x274c0f881e903da 0xdb428d40bd829a 0xc405e803a83ff)))) (q (q (q (w 0x79a05ec05300ea 0x9ca0f3c60d0c16 0xa34117423d813e 0x14c0f888c3067e) (w 0xa7e01d803100ea 0x8441ec8baf094d 0x289c064823d047e 0x13c55088fb03ae)) (q (w 0xa7c0058013009a 0x230c19f828d017a 0xc403a805303e2 0x39c0f3429f8076) (w 0x289c3e583631166 0xa7c4ac8105018a 0x2f4029803b0126 0x24e018807503e2))) (q (q (w 0x2f446984eb0f05 0x1d40f880931122 0x1aba05ec0530062 0xa3455880b30022) (w 0x7c4461803b067e 0xee029803100ea 0x22443c183c11749 0x1f2c02681d70126)) (q (w 0x1d40f880bd0076 0x295a018c0530062 0x114c63f403b83e2 0x1d63a085cc80a7) (w 0x244a049c457169d 0x2ce306860b0782 0x2f60ea86e50769 0xa7e16982d118cd))))) (q (q (q (q (w 0x29aa16fc1f319ad 0x114c35c439383ea 0xf6c06e8ada873f 0xf761f3857e8763) (w 0xfae229847f18fd 0x14b42518b550be9 0xb3408c44338c16 0x231c2cd88ce89d7)) (q (w 0x166c331455b9196 0x5400c86b51302 0x6fa2bfc55b001e 0x154e2a9805d80ba) (w 0x3c00a80190229 0x8343a54115897a 0x19be00c810e8c7f 0x2d9a33cc12d002a))) (q (q (w 0x105c2e0468583d2 0x239c2cd88e28d4b 0x1f3c23b88b68d5b 0x1ca60a1829e8e4f) (w 0x13842c08a010abd 0x2f9239cc60b0946 0x166c41f41a5834a 0x7b4175473d907a)) (q (w 0x13842e447418532 0x21ee01783b48eab 0x3f405180a500ad 0x182c5fd490b81fe) (w 0x287c121490d8c1a 0x18fc13949139506 0x90a0a3c02b028e 0xf3424d8929890a)))) (q (q (q (w 0x25961f6861c92ab 0x261e306860b15cd 0x2c124dbc049037d 0xf3448a49c5889a) (w 0x1836306860b08a6 0x10662dc84190bb5 0x27361af835d0bb9 0x274610b820d0b81)) (q (w 0x10ce2cd84e10865 0x31ca500c14303a9 0x534138498d931a 0x9d40a4863e943f) (w 0x2bbc3494a6b84e6 0x25c43494a8d8c22 0x2f545c249718932 0x177256cc505155b))) (q (q (w 0x140456fc5d911ee 0x80c12f4ae78532 0x1cbe397858095df 0x2c1e05f80c50f19) (w 0x1e8400a80190f19 0x1aea58ac7a1001e 0x22fc00c8015001e 0x640078110966f)) (q (w 0x5400787e696a7 0x20b25aac88b0032 0x1f9a5abc88d0272 0x2e361d78b8b80d2) (w 0x2e325d2c5670bb1 0x203c00e85d90ad2 0xbdc00b801b05f2 0x28742654b8d8022)))))) (q (q (q (q (q (w 0x1f641018139055e 0x302425180e70302 0x1aec3f786a718c6 0x275c63086ab0d66) (w 0xecc5284ba9823e 0x2ece0e481810ede 0xebc24b83c11125 0x133425183190f0a)) (q (w 0xaba5dec0770996 0x23540c0820301ce 0x25dc5de88510f8e 0x199c335868b0dfe) (w 0x2ef61708bb30cca 0x128c5d989010995 0x209c41e88370062 0xb1452a4bb3977a))) (q (q (w 0x15c32680ff00c2 0x4ce08381330276 0xf841b683cb07bd 0x11a424b84c907ce) (w 0x1b8c3798705127a 0x39c251813b0266 0x20a4419876d106e 0x1dc3da8827107a)) (q (w 0x1a41d9888c8267 0x2ecc09981390efe 0x4ee10782708267 0x60409c89030995) (w 0x212c45788310946 0x4ce0998715116a 0x1e0403483b3111d 0xc440541338266)))) (q (q (q (w 0x2ac12446e38086 0x2ea4111800f0e2b 0x894099415582aa 0x110c0aa807f0032) (w 0x4ea099c0770dc6 0x556006801917ea 0x2ea2481ca85129d 0x554078890317ea)) (q (w 0x178c2f081d90266 0x13e42b484df08da 0x140c18b8381072e 0x10642e18a450bb2) (w 0x176c58481f3171a 0x26ac2f282eb0c0e 0x556064845a8267 0x88c38a4397988e))) (q (q (w 0x2c0098015072e 0x176c28184f90266 0x181c20c8a450bb2 0x7cc2e185e50bc2) (w 0x2e944d58b0905d6 0x9c4686413385d6 0x106627c8bc8872f 0x1c562c087310391)) (q (w 0x106435384a30272 0x7641cb824b0406 0x604096810f022a 0x1f7401881f312b6) (w 0x198c2f18b370bca 0x1d2c00c8015001e 0x166426185b10b76 0x7cc58489ab0266))))) (q (q (q (q (w 0x137c5e0413385d6 0x1ccc2658581072f 0x1a3425181391256 0x106415386a70d1e) (w 0x92c01881c10302 0x2e6c4ad47318406 0xafc2f18b370e62 0x198c08882d51806)) (q (w 0x3c08781150bc2 0x170c5228019002a 0x4cc16b82d9025a 0x1cc41388b5e8e63) (w 0x1d2c00c800f021e 0x4b42e18a45002a 0x1cc609982d705b2 0x14142ec86051585))) (q (q (w 0x1762099c7310266 0x2e44d745b18b62 0x1cc6528876e8c0b 0x240e01882e1104d) (w 0x9724d7c2e90ad9 0x299e09c8cd114ce 0x6046688a2b055d 0x1acc0738c6716b6)) (q (w 0x328c60182030fde 0x13e435384a30bca 0xa4c5af852b0ace 0x3c3558545166e) (w 0x13042f080150032 0x4cc14b82990a9a 0x256c60081ce9457 0x540078111021e)))) (q (q (q (w 0x13042a68019025a 0x28ac0998299052e 0xb842518a669613 0x17946014a678406) (w 0x7045e486a714ce 0x17843558a2b1612 0x5400c800f166e 0x15142a68b5f022a)) (q (w 0xa5c13c84c10a56 0x151609982990526 0x13dc1c384050e11 0x16142c0834b02c6) (w 0x72426584cf0a36 0x19a4251818114ce 0x285c33f87131256 0x4e4101825d0cf6))) (q (q (w 0x178c184470985c2 0x179460183098e12 0x1a9c515c5e10cc6 0x170c2ab869d05da) (w 0xa641498b5f04f2 0x198a176c133052e 0x170c2ab85e10612 0xa641498b5f04f2)) (q (w 0x213a184c133052e 0x219c45d83090bca 0xa5c176800f0966 0x22ea176c1330532) (w 0x5425988671456 0x9e42e1855705da 0xa5c14c829316be 0x1c2459b42ed8266))))))) (q (q (q (q (q (q (w 0x300c2f088c70bc6 0x12cc43388bb0bca 0x170c2ab82ed0032 0xa6414b8b5f04f2) (w 0x70420c81330526 0xa5c14c81150526 0x11e463342ed8266 0xa5c176895b03e2)) (q (w 0x752176c1330532 0x12ce006830982b2 0x1a7634086d50911 0xc240058cc11931) (w 0x2c144c9849690cf 0x219a515c0b90896 0x13e42f286e30966 0x4cc14c82930ada))) (q (q (w 0x151417681f300ee 0x1760cf805c8967 0x67e3c280691125 0x1c22433c0771455) (w 0x212444f885f1136 0x1e7c3844b099142 0x1e543d287a30f26 0x22ac38488ae8f3f)) (q (w 0x219c458884b10c6 0x2a8a3cfcb090f3e 0x20f446a8aa38272 0x11445b885429613) (w 0x11a424b851706d2 0x1bf437089770e1e 0x128c07384c90e06 0x20a441987b50f22)))) (q (q (q (w 0x2a8c41388391062 0xaba37ec90300ee 0x80c073825f135a 0x214441b88af0f8e) (w 0x1bf64818b090dfa 0x10f421d80af0632 0x2354468879f0302 0x20e2381c851106e)) (q (w 0x2a8c3cfc8270302 0x315237ec9030dfa 0x19d61db843b0cea 0xd0c37e80af0879) (w 0x2c00986750632 0x7040d083d300ba 0x105420083b908da 0x1054381839b0902))) (q (q (w 0xee41cd84810802 0x15c426f84f90baa 0x17942f1856d173e 0x170c2ab85ef08da) (w 0x684099829304f2 0xbb416c85e103e6 0x15b220ac4b30a8a 0xb6420a86070ba2)) (q (w 0x4cc2a282ed03e6 0xbb630c8b3e8267 0x105641f870911ad 0x2324208828d1792) (w 0x23a442c887d11be 0x104613c84b10aae 0x299c66889c90ff1 0x2aca240c4a300ee))))) (q (q (q (q (w 0x151630c84b388a6 0x2aca33ac0770f26 0x1bf603b890513b2 0x1c0e03b85450f51) (w 0x1c0c24085450f49 0x240c03b86750dfa 0x104413c84b11792 0x15123fcc0770dc6)) (q (w 0xa3458a8c030062 0x1dc37184110ff2 0x1acc23a87ee8823 0x5400c800f0a8b) (w 0x1f2424087c68ff3 0x240c65284750f9a 0x22bc53388308903 0x120445888b51096))) (q (q (w 0x12c43fc828d1792 0x120603b86e304f2 0x1e423fcc6191245 0x1e943c987a914ce) (w 0x1046240841094cf 0x237c4648709107d 0x114c474885910fa 0x1052240c90514ce)) (q (w 0x216443e88df1192 0x136424087f911d2 0x1044148816b1206 0x9e425885570dc6) (w 0x11d43e7441180ee 0x9743408977092e 0x216441f80310406 0x18d220ac8e9116e)))) (q (q (q (w 0xc449144818062 0x21246528a2a8c6b 0x209c4258923013e 0x186403b86350f26) (w 0x28ac31a88569457 0x1dc13c84150c32 0xc44a48480882b 0x114c3c987a90f22)) (q (w 0xeac44a46358c32 0x252626b8bb70632 0x1b044a48a9102b1 0x237c41f84810cfe) (w 0x18d447488b710b2 0x12c420a844319da 0x1056097807704f2 0x75231ac00b1a39))) (q (q (w 0x10446458c89082a 0x562208c52b0982 0xee420844158c6a 0x26bc2a682e90ae6) (w 0x17842f285e30266 0x1806300856c8823 0x5400c800f0d4d 0x180417549499176)) (q (w 0x171426546018822 0x25e437f85810902 0x7243328667142e 0x60410184a30272) (w 0x212c41888b7115e 0x171648188b1116a 0x2212331c0190cc5 0x289c6848893160a)))))) (q (q (q (q (q (w 0x9d405780c50192 0x4bc1b1836d09b2 0x1b5437081c908d2 0x1dc34786910cd2) (w 0x229a4d7c1810062 0x25dc24c8619085e 0xc64333866b1316 0x4bc26b8d090392)) (q (w 0x9c458980af0192 0x26bc15781f904e6 0x26be0c0803100ee 0x7e4336898904e1) (w 0x1f3c30c8afd0c1e 0xc403b89af08ea 0x27143c549898302 0x256408287bf015e))) (q (q (w 0x1f3430c875b1316 0x262406e80e70f9e 0x183a4c4c03100ee 0x186409c86bd8d7a) (w 0x1dc3e787b50f8e 0x186410188e8935f 0x1a2c3ae82af1392 0xc403b86650cd2)) (q (w 0x20fc09c88d69457 0x1bf451a870294cf 0xb14313871d0a86 0xdcc23382ab0116) (w 0x1a2c38782f106d2 0x2bac4f88afd0dc2 0x845338619128e 0x39c51581c9020e)))) (q (q (q (w 0x26245e489af08ea 0xc403b85570302 0x11d425987a48117 0x22c46f87c90c32) (w 0x12c409985ef0062 0x7d40ec85e10bc6 0x7c42f280770dc6 0x2122045c4110c02)) (q (w 0x135c5db83191662 0x3246258c46820f 0x41c42882071092 0x1b3436d87570e62) (w 0xb8448186e71562 0x1e4c33a8453130e 0x210c42c8ca51806 0x213c42988570fb6))) (q (q (w 0x178c25881330116 0x1b8c0f981f50bc2 0x18040f885e500ee 0x37c52a408b8822) (w 0x7e416282c115fa 0x171458988af11f2 0x724030812f09b2 0xc430c860f0cda)) (q (w 0x1de445b87c10302 0x22c442588631156 0x178c25881330116 0x7d40ec84110bc2) (w 0x7c42f280770dc6 0x184c3ae408b8c02 0xfc62743738062 0xc448e44118392))))) (q (q (q (q (w 0x20c10082648967 0xf9c1c640838062 0x130c25f85d6871b 0x1bf62968cd08b8b) (w 0x146238ecb6308d1 0x133248ec1d302ee 0x11ec3b94989929a 0x26be0a78b2488f7)) (q (w 0x157c1e281a70a81 0x9f431543c58ac6 0x11d417645418502 0x28ae389851685db) (w 0xcba51ac4730935 0x1efa197c6290d62 0x295615f8a8308fe 0x24624b9c0ed12e5))) (q (q (w 0x5146694aa38062 0x1946328871a9613 0x1c6e66481b518e5 0x1faa592cc050c1d) (w 0x27e25adc1ef03d6 0x110c3ff4b5f89be 0x2dc60178c1696c7 0x1efc23f83c1167d)) (q (w 0x17e42898468971b 0x2a960188aa48a27 0x1b7a5cdc14503a9 0x17dc1c5834f081e) (w 0x12642fc849b01fa 0x11fc59f40fd88fe 0xdca207c077079a 0xa5c2ed46df93d6)))) (q (q (q (w 0x28d25d4c5b5174b 0x103a51ac613079a 0x2ece3df840f8c26 0x7c445187770062) (w 0x33b45594bbd9092 0x221465785709783 0x103c1dc83c11146 0x1efc30a847f167e)) (q (w 0x212401880770eee 0x8e44d54bbd977a 0xa845704bc38476 0x11d449e42a18062) (w 0x300620285ae97cb 0x298a602cd210901 0x2cf45774a638062 0x30be54a84b2982b))) (q (q (w 0x226261ac2030965 0x1dc45387bf05da 0xc4176c777079a 0x311642481f11146) (w 0x4bc26f891b0901 0x17840ea8601114a 0x2d441768ced1146 0x229c30c88490062)) (q (w 0x31145de88a9105e 0x180630b875485db 0x110c3aac07717b5 0xa5c303852b0bb6) (w 0x1ddc3f582d70b76 0x228c0ec81ed03d2 0xf3459f491b8266 0xc423a8b3e97b7)))))))) (q (q (q (q (q (w 0x227c09e8264988b 0x5dc3148c23016a 0x298c15380e301be 0x267c35488a50406) (w 0x110c228844f08fa 0x248c59f868b12f2 0x226c42f8aeb0eb6 0x1ddc1e680310fd2)) (q (w 0x1fac3df82990f36 0x186c15f82d705b2 0x1f2071c1331146 0x11f407b82c1190a) (w 0x34431d8451089e 0x1d744918b3f185e 0x1fa444d885f15c2 0xf343df861b0062))) (q (q (w 0x229410181331146 0x1fac3cd81a10bc2 0x1d0413c82970eee 0x20bc03b80e305d6) (w 0x2ef445482ed1236 0x16ec5d240d19092 0x186c5ed877681c7 0x4cc451803100ee)) (q (w 0x22a417680d108da 0x13da068c849177a 0x3de26584cf0696 0x1a0c10080830965) (w 0x1dca041c0310c1e 0x4c412e42c18a66 0x33b457642818502 0xc430a80770f7e)))) (q (q (q (w 0x1efa176c8a91092 0x8ac2fb463b8592 0xb2423f80fd0966 0x25dc325885f0f7e) (w 0x18545758995128e 0x1dc4248a950062 0x15dc17685c31152 0xbb60f0891281fb)) (q (w 0x17e4153817916e5 0x1a2c228844f078e 0x103c5598b3f0e9a 0x217c286891915d6) (w 0x185403b80311136 0x604537491388fe 0x244c3cd491b8062 0x246c45087770f7e))) (q (q (w 0x229410180770c2a 0x20bc42480fd0c76 0x3f645480d11026 0x1be401184a9099d) (w 0x18a469184e68953 0x90a0fdc20103f6 0x7c31344e783c2 0x178407e463b8232)) (q (w 0x160460085849227 0x2a5639d84a514df 0x2e96312862b0d36 0x1dda5dec0e91131) (w 0x217c00f81fb03b6 0x300601e87e91136 0x3004611ca6904c5 0x4e401882ab0392))))) (q (q (q (w 0x98c2a084a89803 0x5fc0bc81fb003e 0x1fa444d885f1802 0x308a0fdc1390062) (w 0xc40c082ab167a 0x5e413e863a8953 0xa0412e826502fe 0x1fa444d885f054e)) (q (w 0x7ea2a0c1390062 0x1bfc25485410406 0x20c345866d0d06 0x4e4575860f0eb6) (w 0x2cf413240838062 0x16020fdc0310406 0x1bdc08c84a50b3e 0x189c06f87be8953))) (q (w 0x5e40fd81370952 0x246c153828102fe 0x1784452820314c6 0x183c3458a170d06) (w 0x226c42f808315d6 0x20bc42480310fd2 0x1dc07e80d11026 0x41c8a70c32))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,80273610948624),(19,6937391252185562137352696987500616),(24,516155),(29,132506923262127),(32,32039412254177977467813894),(33,95663820357678),(35,174243681666147887022663628668532267958306),(41,4464634533976249663513),(43,16616688715103144019930474951534026758),(46,4787228084062333391904306187575434),(47,1080983221943541960),(55,19948973277228446670471174),(57,12483518599),(58,38690090808160015769862200),(59,95),(61,386607293668238145668766643469147292467217),(65,9150548933146990788668),(69,16980517096),(73,1121530462063993015),(79,14429921343),(86,12013715603),(89,36573843321928873058443281),(94,9150634513636217192623),(97,1094493471136735379),(104,963872587053916246),(113,139104932790453),(123,891425031574052344718489354278),(124,122406654118801118360379398),(126,1135024766325276758),(131,56829202910829810850619800415520882746),(135,873790146729820294),(136,873792345753075846),(137,873796743799586950),(138,124806650757288),(140,14905419600110310195234),(141,873791246241448070),(142,873793445264703622),(143,873797843311214726),(150,107214464712872),(153,16980582641),(157,828762948898177171),(159,38689869388681037228761117),(160,10847144907794660253702),(163,68915671629080378624761991),(169,819750800968704134),(170,977397680795213975),(171,1035923583082487942),(172,1035927981128999046),(179,1121530463808970936),(186,131953543487662),(195,163425616307353245215308726278),(196,128107534688406),(204,2434149150677748454006948261855266),(205,1053937981860438154),(206,1053944578930204810),(207,133054732320815),(210,2028392006581302911773276692037642),(213,2163974257066530297205737832770177852619148126386273927193),(215,37783101309053563637989424),(222,1067464173972308107),(232,8597223194668955984042),(239,13577348635934796931113),(243,3357703778868505321498),(255,13355924648408021327914),(259,18582342366498421890572724843370519975576434993427417890308121),(260,282280554095039643588122443794),(261,11289920815357093109778),(269,837769598330101906),(270,1089973376620331187),(271,1089971177462849682),(272,1089973376486105234),(273,1089973376620322962),(279,932346290217803914),(280,9187523484988258820246),(282,14832836812),(283,1089995916138823819),(286,968374537145204799),(289,13577366650333239574576),(307,9150634525731381903510),(324,9298249001915302977622),(335,8412566580757278351528),(336,316941062064586814320378339350),(337,5111781311226121239412233716981960),(338,2332724719933924086383570313297926),(342,20771479616327189820265293140361281570),(349,41875732783974895613087122125630079148),(352,170161290244953076288807293888605725229090),(353,4192714342501109059612010883309064809450373186),(366,9150675058121249792105),(367,1121528810917257389),(369,1751934893556154414),(374,309519165923766788923020664849),(383,12987084355170590187600),(384,12470512451469747757074),(386,14794739153262386675778),(388,8486322025807343845510),(393,15705333939),(397,68915929865478614002499718),(405,12027664488512367419398),(406,12027736546106405347334),(407,2069018727022511956627962493747206),(409,1121523315976560841),(410,1121523315976626377),(413,127007553347719),(415,125356406612143),(416,1035941177416278150),(417,1035945575462789254),(422,138554572652590),(426,130567825837508035028238344),(435,282281160255261575416230772770),(437,36574175471425633116168209),(440,3936251688831021646868733900778557884997058589),(441,1909594969065898043),(442,1080932637562347579),(443,14429667463),(447,128656552321162),(450,1630361895557636173),(454,111829918476942290041921591),(455,7627077366491404415415201427030093),(456,8486529193589360418918),(457,132503769112745),(459,136901546647657),(460,851282596369686674),(463,37783396461446397820117017),(464,1085489020191482032),(469,100949253964441708053258310),(470,7969961829225159319755),(472,7785224127422592147544),(482,7464827993182616002016167583940651),(488,1121528814205788361),(490,16107839694),(491,117112015798472),(494,13651113095330339184727),(495,247614002861602096447494873094),(498,136351656386614),(501,37783396497475194570645529),(503,12470404365078758055954),(504,282280555275775397087943393298),(508,133055269994707),(509,117661972979858),(510,133055135768722),(511,133055269986450),(517,4237315833064303522959802078134545244209348674),(519,563012079989268497),(520,27586958531725566733702461551460960173513735553030),(522,4746653355894328173782950527434919),(524,75264524642109965081100456),(537,2535600816706752625042968336105510),(546,9187564043226314367183),(558,16644776150),(559,38689463573813967022399505),(561,132503702012077),(572,16175112368),(573,20771641865699893887500953730400223266),(576,11437499272096421175334),(577,2064605),(578,3023201),(580,1540278906819895321),(581,193521630543951),(582,1022601344229814078840305811543),(591,136905573990589),(594,194620672491619),(595,9150675049881019793554),(597,12483477639),(598,20106946762926914808466907235166257186),(599,1062978720112394410),(600,16242262243),(601,4722789854223926706202),(611,114852675792881974466011165),(627,111225787599529898594918417),(628,8377150211930636942867534420050007),(629,1000293334364073782189368819741),(633,1116991675178483832),(634,13282196222757367775272),(635,13282196226605859799080),(637,9298244509318174679241),(639,70126220951343373106135234),(643,1080992019110232232),(644,1117020816129196200),(645,9150666051479267508390),(647,4650209049288385189583074884517069763633700946),(649,517286689427102108695301729244003095109658),(657,130305752514731),(660,1090003058870067217),(667,25577393810342749760629556947743772732714110763015),(671,37783101309053563637825553),(673,13429788193594314162220),(674,80273610948701),(680,316947410474810426097557692478),(681,5111761502068765495178037701197962),(682,1135037413930401964),(685,1135043461781430389),(695,8892375592454766067885),(703,76171477310752275358351477),(711,134704335896755),(718,8523413693231168536710),(725,13724918087124272185396),(726,1058472370632253579),(727,13724936103172250435636),(728,1139547611231748280),(736,1135041812513849524),(738,16711983320),(751,1121528813870399686),(765,136904768684201),(768,13872496542763753201720),(770,215419702899913913437641719833),(772,7932883658303880609855),(774,36574286196909029418278929),(775,237503102304318),(782,14351864145614343323654),(783,37783101309054663149355025),(784,14499438098204019736582),(785,14647012050793696149510),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,118211393167510),(791,75264635363109006095352008),(792,12654745688531666354198),(793,3547451),(794,8633913992795529773191),(795,2064477),(796,3350799),(798,3514641),(799,8412557571359201657000),(800,13208386729564038815782),(801,100615448510550),(802,3547417),(804,3416349),(805,3514653),(806,3547421),(807,14499591230488700059682),(808,2271899778577775211286597128749090),(809,14794739135668052885538),(810,1801474489457229870),(811,1819488887966711854),(812,102816082608267),(813,3186983),(814,878302542450212950),(815,14905428604010761609222),(816,5111783787408652626005325860470984),(817,8929251051358054056050),(820,3481903),(822,3547439),(823,564559297457987292910505246854),(824,8929192497414596083847),(826,837736057318916154),(827,14499591248083033849922),(828,8412526040113757872262),(830,1695939),(833,3547447),(834,102816686661805),(836,3383611),(837,3416379),(841,14020088512500852293692),(843,1116996073896149165),(844,128452353245149422426865676),(845,3187043),(846,1400667318371409945),(847,3187015),(848,2028448957264014187361744988487686),(849,3285319),(850,1135041812513841332),(851,1035908187906162790),(852,15052993570294320398402),(853,1089951383434608754),(854,9298249016208954138736),(855,1080944184179867760),(857,80273610948636),(858,1116972981198831736),(859,262473514573395310948597170186),(860,4612172455569883889693),(861,1053922586415644778),(862,38689094494803559316799526),(863,3383631),(864,3481935),(865,3514703),(866,3187027),(869,15705358563),(870,3383639),(872,316947410142773538019747749910),(874,3514711),(877,3383643),(878,13761568335255637671942),(879,1661896989560520763),(880,3514715),(881,102266259095598),(882,136355079839911),(887,13023977845517972111420),(888,68725584363582),(890,13892198471),(893,8486326530506415587462),(894,109412398870107956040917039),(895,3449191),(896,117659959222411),(897,1089937637928304702),(900,163354646046384696539016463816118745096239),(902,3383659),(903,3416427),(905,3481963),(906,2353044269853599608671035514503206),(909,623997044324487282614945054891),(910,1906774311216278323433512003518490),(911,13466573562360965169186),(912,100949254004974105169363023),(915,136347831435357),(916,68915745429567472613580967),(917,9298244509318241714379),(919,316950433269082905973854011442),(920,113262180384815),(921,3449203),(924,20106926480521241346459497879342301232),(926,9150675031733708955702),(928,136901815558313),(929,94905288935628472513347613),(931,100615649837142),(932,9334890271995076182182),(933,1026919683100868776),(935,1715941833081323608),(936,1135039612953682121),(938,508966137426739217),(939,3383667),(940,1135040712935071945),(941,230906032537662),(942,233105055793214),(943,1121529912375042229),(944,190773858123838),(948,38689574245281106435366974),(953,2454431560583041301546289728946210),(966,80273610948632),(971,3122240455364105195389349438561857214248787978),(975,8633913996085943459883),(984,8486331036855090684078),(989,968382784086392978),(1002,133055471313042),(1004,819735405792378934),(1006,837749804301860922),(1008,1035943925054292115),(1009,8006855317920656318642),(1011,927821796849270862),(1013,963869287847886934),(1015,80273610948698),(1016,309521584070549423609587621913),(1018,9298244509318241714380),(1020,544987237864570942),(1022,37783101309060160976257103),(1023,9187573055923462799573),(1025,37783101309060161110409278),(1027,1135006073687965820),(1075,34760011924705551545983001),(1077,102816015073326),(1085,114363102191751),(1143,1504246261309063238),(1144,74962256293719262833090758),(1145,196819561537603),(1146,196819561537571),(1147,1135041812513890484),(1148,1072111691360620170398830813226),(1149,13893189833),(1150,3383655),(1151,153521189446297461233054695446),(1152,2941231),(1153,102266795712559),(1154,136354877718617),(1155,136355548889177),(1156,3449209),(1157,3166841946425577600608726120151796729356886022),(1158,1585329197415915537),(1159,914332990817296550),(1160,1657386792527921231),(1161,1094492369678942294),(1162,38690090862203211029807160),(1163,13872496542763753201752),(1164,227057741840446),(1165,38689574254271261716135983),(1166,13356235439114648641610),(1167,38690090862203211029659704),(1168,194072393007166),(1169,576512435256164414),(1170,118207634554970),(1171,131956831207505),(1172,13023964328121953026096),(1173,3481959),(1174,316947410622438425180156444710),(1175,38690090808160015501213752),(1176,36574286196931022201487422),(1177,13892149319),(1178,74962256293719262832951494),(1179,1040456872678252694),(1180,8412692695292820635842),(1181,113813212455110),(1182,104575551798932480008347677),(1183,14564352151),(1184,91277699689437103546294314),(1185,4464634540575400067152),(1186,16107044957),(1187,235304079048766),(1188,1035926881885814886),(1189,103370795438876117873385494),(1190,13960339527),(1191,873799495061913738),(1192,101167352135703),(1193,1585329197550338065),(1194,316950433158366405037593591825),(1195,100617327796378),(1196,14429905050),(1197,810743601982406702),(1198,936862535705477259),(1199,1085481323408703627),(1200,14020088512500382261301),(1201,132506722082992),(1202,963152110539021030930667094022),(1203,1103514961828012178),(1204,36574175471425633317494801),(1205,132506923163821),(1206,837771247731761298),(1207,1044962122311065775),(1208,316950433453550339013965709372),(1209,7896048721899419648086),(1210,4464634533977390506009),(1211,3514721),(1212,3449143),(1213,2892123),(1214,2842939),(1215,2596457950851484377201856932700189),(1216,1134987379708313724),(1217,12348530737),(1218,1121528813870399654),(1219,1585333595462426649),(1220,13208805619304965660710),(1221,3449175),(1222,5111781311226231937892171847663784),(1223,119311374639304),(1224,96768768712843),(1225,2892119),(1226,3416445),(1227,9187573042176412975271),(1228,6899906538516851638407),(1229,1135006074023149614),(1230,14315123807345938333762),(1231,1139547611231617208),(1232,9297996783847455662247),(1233,7932924192900087103622),(1234,102814740168794),(1235,12550586507),(1236,14430003350),(1237,132503769120943),(1238,2580791),(1239,1040455772629491847),(1240,1026940026482221263),(1241,127005875372207),(1242,132506654793903),(1243,71333560125763489681858699),(1244,2892111),(1245,3416411),(1246,2842967),(1247,34760011924706101771681818),(1248,11812593707),(1249,76170812975766242443280558),(1250,103367622207080622914215958),(1251,1139547611231748312),(1252,136351656714294),(1253,2941271),(1254,136903225057464),(1255,127005875364010),(1256,9298262511619103187123),(1257,15503745190),(1258,13208413754460270542886),(1259,783706608773414958),(1260,136354877939814),(1261,102816149790859),(1262,74962293209726508034556072),(1263,134702658117778),(1264,12282355881),(1265,16644964481),(1266,16711983288),(1267,132505715417264),(1268,131955959652550),(1269,3481969),(1270,8892357580805304344770),(1271,16107872465),(1272,316941063208429071974319644701),(1273,136351858475181),(1274,11745411121),(1275,3039547),(1276,132506721845357),(1277,76171219020309195453202601),(1278,118211460325511),(1279,1035927975893524519),(1280,100617126535337),(1281,4612208484366902853661),(1282,125908511481958),(1283,2454451367623817491130021256298518),(1284,1080992019110232231),(1285,102816149790893),(1286,136905573728361),(1287,2028404384168011861222355525255174),(1288,2170465435547780508135207559380998),(1289,13825163311),(1290,1693419988129865753),(1291,3416435),(1292,100616455241779),(1293,3039591),(1294,2941243),(1295,1040432681274720431),(1296,114363102060679),(1297,13651153631026661179442),(1298,284744949599716521441556217878),(1299,1035945575932575878),(1300,599232499111751435999570624679),(1301,1914089222441812010),(1302,132502963167313),(1303,76171218804135863852040361),(1304,1135039609732268201),(1305,9150422825756194070571),(1306,12987070839973661597713),(1307,29922832695026112912244742),(1308,7933036814229268979851),(1309,128106460790951),(1310,109412029912708484048576559),(1311,14429667475),(1312,1261591),(1313,13208332681418425950255),(1314,15369437304),(1315,14020102025498824900637),(1316,8523413684433464967302),(1317,129206509420683),(1318,1085497266394464432),(1319,13023977843318680387640),(1320,927843781712404497),(1321,13577380161131920089105),(1322,114855848921102375919116374),(1323,129205167063215),(1324,13651108582383788974135),(1325,896339314846300357177528246319),(1326,12685009069),(1327,70428415458710187276583046),(1328,8929075413172348158118),(1329,11585073225236054728730),(1330,13355929156954310008879),(1331,9150620988537844391975),(1332,963836846482595895),(1333,69823878640316744065187990),(1334,132505044328646),(1335,921139219441970303187357696050),(1336,1085497268072218825),(1337,1049465171377447046),(1338,1035947225669755014),(1339,873796744336457862),(1340,85837127803408787347546131),(1341,6775131975356348764950071230414920),(1342,9298248997517256466510),(1343,57128607994349597289185446),(1344,931003754997875986706373214264),(1345,14020088508102268911676),(1346,11208441991),(1347,127008023109834),(1348,118211594215559),(1349,84628054112583101765001223),(1350,37783396492988639789695036),(1351,96768768565387),(1352,118761685573767),(1353,113813010833543),(1354,67798133153083089578344858618671038514),(1355,13023977838920633810992),(1356,968389382498336903),(1357,1878064824006098994),(1358,1630433364417462314),(1359,139100570378413),(1360,114363102093451),(1361,227057741840443),(1362,11585348008035310067738),(1363,13651113095330943262770),(1364,1121528814205796553),(1365,977398780709625990),(1366,76171514204269010885206196),(1367,37783396492988639521259576),(1368,101167352160403),(1369,576512435524665406),(1370,38689094629935189986885658),(1371,133603012305043),(1372,562999986703908926),(1373,84629271881429188815798289),(1374,2028466290842674116885172300431366),(1375,127007620407462),(1376,119305400967230),(1377,132506990739625),(1378,13356005721448725102666),(1379,1121528813870252208),(1380,4722762847470978908182),(1381,2028466291749516060052333485178886),(1382,72544146377539579370864806),(1383,136347495555119),(1384,129206845071506),(1385,36574175471425634928361497),(1386,1040449725517127830),(1387,1558314196654440474),(1388,623997044361412269568255492265),(1389,4722780864069048614938),(1390,1053944579131490442),(1391,9298280542513306992820),(1392,38689094494807957900247062),(1393,4722762843622621134918),(1394,1085494518957400233),(1395,9298280542513239851177),(1396,4908912633630383511871285630451880),(1397,228707009282110),(1398,4722929484506019119133),(1399,93695994050526330485137430),(1400,38690238436163497690366014),(1401,4722929484506220658750),(1402,100063142092854),(1403,9187577559523492823249),(1404,113643749955250747490099225),(1405,4722758340022389628953),(1406,38689094494809606832078874),(1407,5111783787106199801156788100366530),(1408,7932973744041195815046),(1409,38689795660254836148273169),(1410,12618090910408166268950),(1411,100615448510488),(1412,1121523315976298665),(1413,15975159621249294188566),(1414,69521204589670402503540930),(1415,114852565094406983399596124),(1416,118211594469465),(1417,8486331036855090659496),(1418,98967590600728),(1419,508966138500808783),(1420,13208413754460270772294),(1421,3394597274164025352214),(1422,1121523315976634537),(1423,1121523315976364201),(1424,111225898279992691517685777),(1425,70126220951341723301773506),(1426,38689094494810157191872538),(1427,1121530463808970968),(1428,129206576603275),(1429,13892198475),(1430,5111783787408652626005323712725159),(1431,38689020824942297481789462),(1432,12618090910408166268998),(1433,72846451628433328431497410),(1434,7302553858654636807934968194465862),(1435,1053941280395296874),(1436,1094493471136465043),(1437,56826413437437136883367999),(1438,221207),(1439,576512435524599870),(1440,12349472829),(1441,128105722544297),(1442,34760011924705551143452694),(1443,1040450275608510671),(1444,1121528814205984976),(1445,1612380482799722594),(1446,118761685827719),(1447,136905573990583),(1448,1117010361103884343),(1449,68915929865476964667949194),(1450,927840490828922958),(1451,8486430115490425069607),(1452,38690238436155800974508092),(1453,8892294512816187367510),(1454,129204293681198),(1455,132502963200105),(1456,316950433268988321583170281501),(1457,9187573055923462774873),(1458,517286693199637728055689100903967705489437),(1459,102816686669997),(1460,940873120095320660024565923891),(1461,824254399454986286),(1462,1121529362552316105),(1463,1666466560019808338),(1464,1053956123466481799),(1465,2271899778577775247328590166507564),(1466,2271899778577775247328590166507581),(1467,9297942706013082640430),(1468,2535581007851665260734022372622370),(1469,9187573052624927908041),(1470,118761685434451),(1471,1085496718383251629),(1472,13651153631026661310546),(1473,136903694131257),(1474,136904768684215),(1475,70428452356703584194584726),(1476,118761684885575),(1477,7600716159789226647569),(1478,529877027052479829867078598673),(1479,9150670557827942441133),(1480,132506721845329),(1481,1089989871509602502),(1482,1089998117913944265),(1483,1085494518957662409),(1484,101167352037427),(1485,127005405601961),(1486,1080992019110232241),(1487,132506990485680),(1488,1049465169229701254),(1489,3357703783266551832602),(1490,4125806661722910743014263376384913609589063714),(1491,127558852821063),(1492,136905506881717),(1493,4722875441310490812478),(1494,916177787583101432530488442964),(1495,75264635363083714307678375),(1496,12987084357369613451293),(1497,7895769475629288243217),(1498,13873000983856176635992),(1499,1044962122311327951),(1500,133055337078985),(1501,139099898331182),(1502,963817603216924683),(1503,1094477526137757862),(1504,9150548901255248052286),(1505,132503299317935),(1506,136901815623856),(1507,4612172458869559615517),(1508,8560329705972183711912),(1509,8929061901822569136274),(1510,1089998115900416135),(1511,13208765036330985783399),(1512,75264524651118265860980930),(1513,9187505488733838868674),(1514,76171514204269013099806900),(1515,9298280542513911234761),(1516,76171514204260216671240372),(1517,4722875441310759108625),(1518,9335174029561080512725),(1519,1139547610493149365),(1520,128104917229737),(1521,13577366650333306880080),(1522,12765570287405265018909),(1523,38689906390261073732845630),(1524,1612416766616059942),(1525,3357667750071486357530),(1526,941322697173598270),(1527,9335174030111171870889),(1528,35063091988392191936053318),(1529,1121515068766748853),(1530,9187564044322335940742),(1531,921139219441970303187357958226),(1532,13208918209852317950050),(1533,12987084350772543717393),(1534,127558852591715),(1535,1139547609419415733),(1537,837768498281513018),(1538,93698245062240867470213175),(1539,1121523863249158325),(1540,8929061902373466046630),(1541,1085495617328111782),(1542,8892380109250009637039),(1543,139100503318704),(1544,1035927981598785670),(1545,1085496716772638891),(1546,93695994050526330485137435),(1547,128656753606794),(1548,102816551944246),(1549,38689094629935190389702730),(1550,842273196279382070),(1551,1117024664621293736),(1552,8929278042715825545322),(1554,851283146125410358),(1555,76472970630178407433207976),(1556,94905289007702009469853725),(1557,9335079422629200126124),(1558,130303940485293),(1560,16643727388),(1561,138552290541649),(1562,38689869402176441069002778),(1563,8929192519404828639367),(1564,8855378521515783422091),(1565,873796744135131270),(1566,1040455773166624934),(1567,136354006196424),(1568,70730646787499311108415622),(1569,69823804979453883109982342),(1570,4722789871267766296605),(1571,599232499111764944048062873734),(1572,1026919682966675591),(1573,1026938926433222791),(1574,8486470663288824971398),(1576,68915929865480813361356946),(1577,1040432681274695830),(1579,16174669994),(1580,873794544776331398),(1581,125358755668103),(1582,1080963977804906559),(1583,70729134154481968390389898),(1584,6862999537922155364410),(1586,102266795933759),(1587,8412526042313250930856),(1588,13825089564),(1589,103366375415984),(1590,56826413423925238221193362),(1591,8412566576908987654312),(1592,100617059385479),(1593,9298244509318241452204),(1594,12550586515),(1595,32342123337931752686698513),(1596,102816082608283),(1597,132502896615590),(1599,4464634533977927442488),(1601,102816351084694),(1603,9335169526511208620205),(1604,12416573609),(1606,102816552026166),(1607,131955220422673),(1608,1135040155125456912),(1609,8634004053240452735034),(1610,9298248950787743539247),(1611,16643735641),(1612,102264648908938),(1613,4169450597800854544401),(1614,102264648908935),(1616,12416573606),(1617,6863008549519725232191),(1618,102260823253050),(1619,9187577558973266985127),(1620,11745468586),(1621,963870387493060671),(1622,37783396492987538331861017),(1624,56826413423925238221193367),(1625,100067235586064),(1627,127005338452103),(1628,878300895263449260),(1629,6936818044362321772691),(1631,36574175493943630917476369),(1632,96768768532615),(1633,9298280541963685331113),(1634,111225898316026438285582384),(1635,139100771778736),(1636,1121528814205984944),(1637,103915661418669),(1638,104576031423286146071388186),(1639,599232500218713724553526886600),(1642,16617053857904990317674203731435069449),(1643,1121499123834814637),(1644,16913465473),(1645,136901480038566),(1646,837736057117794362),(1647,1116994968142667834),(1648,7158165463545855164550),(1649,16643727447),(1650,14362288217),(1651,8597218681173656813736),(1652,1085495065357705389),(1653,15637799081),(1654,16644751449),(1655,7932973746240219070598),(1656,9298212923638247186507),(1657,117661569327182),(1658,1103483076057931942),(1659,968376736503873622),(1660,9187564045974489211056),(1661,70428415467721786926940354),(1662,128649974718551),(1663,133048558100567),(1665,4612208487667115458589),(1666,842264949606629439),(1667,31133086873890827478229014),(1668,127557711626329),(1669,16711983318),(1670,1085467577835462710),(1671,1080977172481056822),(1673,833266548055834670),(1674,34759975017706604103704602),(1675,64987400652649227045126278),(1677,8412539555311223431340),(1679,13208337187767973437478),(1680,11812593703),(1682,8634112172072002207878),(1683,8486466158037581258886),(1684,75264635363083714307678358),(1686,112163810533514),(1687,16242204843),(1688,960675626661731354803788120098),(1689,34155954829757059619610646),(1690,8412544060559849750675),(1691,9298276032309361516649),(1692,6241361936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577650 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c48d85e31141 0x20bc4248913114a 0x186c068881300ee 0x3f404181331146) (w 0x6a40bc81c88107 0x2cf457e41fb8062 0x2d4424042818062 0x229c30c860f0d06)) (q (w 0x1a7c19544a98062 0xf141df83c90e32 0xcae30d84cd0ac6 0x104434380b10515) (w 0x7c19584e50ca6 0x6040e1822d0272 0x7ec24082650502 0x19b434186ff0e46))) (q (q (w 0x186c307875b1232 0x12a42e181331146 0x4e448988a50406 0xc43f4889b10be) (w 0x344409882f1092 0x20c03b80fd0bde 0xcae2f088a48517 0x212441780770952)) (q (w 0x37c16743c581fa 0x1a0c60a42cf8d2a 0x29a401886190c1e 0x80c018861915fa) (w 0xf142f081c7114a 0x204c4178849114e 0x71e03b80fd01a2 0xcae41782030655)))) (q (q (q (w 0x1c21e2c6f91529 0x158c1df83cd003e 0x18e4315816102ca 0xa040c0817f078a) (w 0x7ec12e8265045a 0x2bac50b87e91136 0x1c8c30786830cda 0x1c630d80311232)) (q (w 0x226c31582c50f7d 0xd4427a41618fd2 0x6a40d685610abe 0x194c1678a368353) (w 0x1cec5378bbd0352 0xa8411681610e16 0x1fa444d8afd167a 0x228c2e185ef105e))) (q (q (w 0x24643918a170266 0x5860188aeb0656 0x18a4116808515dd 0x16042c184a50df2) (w 0x5fc0bc8ba50466 0x4dc09881610302 0xcac48988a500e2 0x2bac3078a170d06)) (q (w 0xc43f4889b10be 0x1dc2f7882f1092 0x204c14585c30106 0x4cc451861b01a2) (w 0x1dda038c0fd038e 0x1152041c88500d2 0x2f42068c6770db2 0x3f62b885730a9e))))) (q (q (q (q (w 0x2cb20b0c181054d 0x2e720bccca7047e 0x5fe4cf85b106c2 0x16ec28383610bb5) (w 0x1c7c2a141a997be 0x8ec1208270835b 0x7ee1b68a64838f 0x15b2140c1431811)) (q (w 0x7c4589428b8576 0x288a150c29309f2 0x1bc441842bb87ce 0xb3e0c58c72858b) (w 0x1ada195c3e70b05 0xf0444a4045808a 0xf1624c849b0892 0x4bc0e281d50085))) (q (q (w 0x65466141c583b2 0x11561e688e68823 0x3322254c4730bed 0x1e1a0dbc1bb036e) (w 0xf161e284990892 0x15063e78c6905fd 0x11fc4768c3305fd 0x330a17fc3c50a82)) (q (w 0xefc3c143c594ae 0x24322a0cc8f0eea 0x221a2a1c47f06e2 0x1274239859f8782) (w 0x11cc36846398932 0x1a1e2398b588c77 0x2d4a162c2c51081 0x2f2234ac12d002a)))) (q (q (q (w 0x11d402346d982d2 0x23743e488710fee 0x1bde0b68270808f 0x9c2331c8c70cc5) (w 0x1be60078015021e 0x1c6624584851221 0x1c7e1df8a970915 0x244e3c484730ef1)) (q (w 0x11a423280890c39 0x1ae036806b074e 0x1b644380e70f79 0x171a4cfc1491811) (w 0x1772511c4bb096e 0xe2c5ba4a6589f2 0x135a1c5c5f30bee 0x2c4a17ec2fd05ee))) (q (q (w 0x11240234a698c7e 0x3022023c8df1162 0x1d2c37c4a9582da 0x28ce51988de8df3) (w 0x176a022c3830089 0x191c075438393a2 0x188e04480eb8c46 0xa9623482a508cd)) (q (w 0x2242323c1391a3d 0x1e224e8c88f0a5a 0x2d6644b8b5380d2 0x1aca5bac0690ec9) (w 0x2e7600a800f0032 0x5400780190d5d 0x2a061dc8a80974b 0x2ef62b681bb18e5)))))) (q (q (q (q (q (w 0x2f4647084731161 0x176237ccd350df1 0x6ec2b64c018b6a 0x308e09c8640982b) (w 0x2e363bb8b8d1151 0x238446d813311bd 0x313e31982ae985f 0x13ca62ac1f30229)) (q (w 0x22da631c2d905ae 0x237c47687cf1852 0x18544734c7d90b2 0x60446d4c818c36) (w 0x2e344424c8590aa 0x1be609686f8971b 0x248a51eca3d0f8d 0x7cc1754c8b879a))) (q (q (w 0x5400787ee991f 0x230c5d24c9f8032 0x1e642298894974b 0x327e4568c9e995f) (w 0x1d8a65ac45310b1 0x32bc1e0878708a6 0x226265ec4990936 0x33463df8849188a)) (q (w 0x334e3d6845311d9 0x1e4a680c6371565 0x11fc44b4cb5996a 0x11cc6194d118f7a) (w 0x1f2a68cc49d0932 0x334a68ec8e708fe 0x22a268fccbd08e6 0x23b2691c7ad0896)))) (q (q (q (w 0x347c68c4d2b8e4e 0x5c45df8aac9a33 0x2efe148812302d2 0x126c65783bf120d) (w 0x34ee4908d1f8932 0x237a69ec6371781 0x14fe3c388e50a7e 0x34fe47281af11bd)) (q (w 0x30226a0caaf0cc5 0x34544494d43838e 0x351644287bd110e 0x1fb445983711169) (w 0x218c45b87c11172 0x325664a8c7e9a8f 0x352644b89d10bf1 0x22a445382890bed))) (q (q (w 0x3536522874a9a97 0x2f4445981e10c3d 0x187e2f784731226 0xe24484840d0585) (w 0x1d6c27089310792 0x238a161c7f91566 0xe2647388b30c76 0x9d4220802f1899)) (q (w 0x22e464b86388793 0x103665e8d191226 0x16242ca87e3169d 0x176426885968c73) (w 0x10ec2e784d68c77 0x10dc2698b848fc7 0x336c31d85870fc6 0x137231dc63904e6))))) (q (q (q (q (w 0x11023f1c26d086e 0x1f8c5c3493189a6 0x164c2c58b4f0bb2 0xbaa31cc6390c76) (w 0x258a31dc1f3182a 0x118418b843f09a6 0x1f8e0948b9703e6 0x11525c3c41b0b2d)) (q (w 0x127424c89130c3e 0x6be0f081ae88ab 0x281431685911269 0x187e2628ad5066e) (w 0x18b64038d4109e5 0x244e14982311559 0x305644983c10f09 0x22846a0c1810d79))) (q (q (w 0x114c3164d4f9092 0x6044704d5189e6 0x2e5449a4d5390b6 0x131419b8a0511e2) (w 0x2f2c43d8c4691e3 0x2f2c0178c4690f7 0x48c4cf47e18fc2 0x279416f8a68926b)) (q (w 0xd845ec499f8526 0x8345568507061a 0x245a534c2931626 0x1e1c49387831922) (w 0x48c0a48a60922f 0x2e5614881f505d6 0x2b66148812315b1 0x10fa5ecc16d14c1)))) (q (q (q (w 0xb646474c47866e 0x1d2c00786fa991f 0x4b4007866e9aab 0x159c045466f802a) (w 0xb5c635823f0c0e 0x11041ac84609aaf 0x13844974461887a 0x21544b4876e9ab3)) (q (w 0x24e26adc85910a2 0x24c1fe4d5d85f2 0x212a049c09d0b1e 0xa4c31c43fd994a) (w 0x7d427e8c729abf 0x2a542ba4d618242 0x359656c899e9ac7 0x2aae01684371555))) (q (q (w 0x2e126aecd5d076d 0x165421e4d6789f2 0x5d41238bc49ad3 0x34ac5ed87869ad7) (w 0x2cb46044bdb91ca 0x13845294d6d93ca 0x2c4c5148c0894a7 0x30862968c209453)) (q (w 0x2bc26b7c1e11605 0x5c426c4af18a5a 0xbfc5c64d718292 0x2e7217fc9190dce) (w 0xf3468e4b8d8f8a 0x1cfc5598923122e 0x103c4544b9d9232 0x11243bb88a30f7e))))))) (q (q (q (q (q (q (w 0x116a207c5c3173a 0x59c6af84fb0b66 0x118268ec5e71ace 0x8442ca874b062a) (w 0x24c26afc0c904e6 0x9cc13a863b0b2a 0x34f46b9c0c91abe 0x35d668e85e71ac2)) (q (w 0x146c06a80331421 0x165c20f84a10142 0xedc18b83630b6e 0xf6c1f4831912be) (w 0x2c6c55d842f19c2 0x84413980af018a 0x1bcc3228ab7044a 0x261c373870d0d9a))) (q (q (w 0x16544a88b1a8b6f 0x15c44f6841f07b6 0xbac2e381bb0b32 0x318431d81f309be) (w 0x1cc43ac85b70152 0x261c37589090906 0x212c424885908e6 0x211442d876f10a6)) (q (w 0x213c3c9884d1086 0x33b422e8d750062 0x2adc6b08d1d1ae6 0x18dc5f645b78bce) (w 0x7cc5e281bb0ae2 0x270c10885c31a9a 0x1d1a4a8c5b70382 0x55c4afc00b01e2)))) (q (q (q (w 0x2adc21080c904ea 0x18ec6af42ff85fe 0xbfc3ac85091a7a 0xbfe2db81c112a2) (w 0x2b2a3acc121145d 0x47419483210072 0x2bc0628b1b085e 0x9d464e81568643)) (q (w 0x1b345e988490642 0x1ae437383cf0a66 0xee4221849b0e62 0x162c2b8884b169e) (w 0x211442687db109e 0x216c23f885110a6 0xbac0dd82bf0f6e 0x2adc0188c6103e6))) (q (q (w 0x179c4e182110eb2 0xbac0dd89dd0382 0xc44278c6103e6 0x270c108875905fe) (w 0xbfe0e08ab70b6e 0xd64538851d0bbd 0x106c064845b139a 0x359c27c81671226)) (q (w 0x2b42194cd3d0643 0x2b5421f8413013a 0x248465e409d866e 0xca40648273013a) (w 0xca617f83210c6e 0x18ac328870b071d 0xa1c14282cd0be6 0xfac50189951212))))) (q (q (q (q (w 0x261c2cd86e90dd6 0x1edc42b8859196a 0x1e4c3ed884d10b6 0x18dc19083290062) (w 0xbfc26285570a1a 0x106c21b845a850b 0x177c27d89130643 0x12c46b384f902ce)) (q (w 0xbfc14285ec8653 0x24c43d83c8850b 0x13a442343598192 0x215c425884900d2) (w 0xd6468080310ede 0x110c2b484990dce 0x18dc1758b4f0bb2 0x2c4c558823b13be))) (q (q (w 0xbfc0e08ad91452 0x2ac44af4359850a 0x9d42108a2902ae 0x1d5c15d438f8192) (w 0x215c42588591092 0x126401886e710b6 0x28c41c78ced1a7a 0xd644e1863703f2)) (q (w 0xa1614282ff0382 0xaee619847f18d1 0x30c217fcab31246 0xbfc65e8cd308fe) (w 0x32fa1acc9190dce 0xe5c681438f8a5a 0x1f2416481e10ac6 0x214c47088db0f02)))) (q (q (q (w 0x11fc5ba8d10872f 0x23e412183748793 0x77410443758302 0x8ac04387830a6a) (w 0xaac54185f90976 0xbac15f85f702c2 0x6041e4837503b2 0x18cc2a085770496)) (q (w 0x215423f81ae810f 0x1504043876f0f6e 0x27ac4ca839716b2 0x127437986ed0dd2) (w 0x112c45140878a82 0xf341cb41af8f4e 0x1f2a1cbc8db0f02 0x22ca1e4c765079a))) (q (q (w 0x30a416484e99506 0x1dbc1e688548b6f 0x1f2a385c3c90b6e 0xdd42db876503c2) (w 0x139c42a43758c66 0x18cc38583750ede 0x57c114820886eb 0xabc15581c90a62)) (q (w 0xf342b0856307d2 0x239c5f280e703c2 0x354c45c87d11152 0xdd4466885b0f12) (w 0x1b6c4f58995072e 0x1bb4374866d0c66 0x92c22a86f30dce 0x15020afc6370aee)))))) (q (q (q (q (q (w 0x2282104c3b9076a 0x26541ba822999fa 0x1bcc37686e913d6 0x9c426982090936) (w 0x348c68485db0b16 0x18e431b815f0886 0x187a0afc2850bce 0x9ca1bacd3d0192)) (q (w 0x110c67680c91ad2 0xa140af837505fe 0x78423f895482bf 0x1dbc42987b710aa) (w 0x57c17fc03110b6 0x21220afc2850bce 0x176a1cbc7930896 0x270c04384430b16))) (q (q (w 0x2bb41e440878382 0x322c47343e99246 0xf22273c3e90f12 0x1efa2dbc49116c2) (w 0x11fc30fc78b0896 0x176c2cc85b7167e 0x139c2218d23072e 0x2a644d081568b6f)) (q (w 0x32413a8ca70b1e 0x84414280870b6e 0x179c0af81c11386 0x16de67684e6810f) (w 0x354c47381e10d79 0x7841c746398f12 0x1dbc429885510b2 0x25f43a1438f8f26)))) (q (q (q (w 0x10f41ed8c9717ca 0xe3c1f484431862 0x32413a812f0c72 0x7e414280870b6e) (w 0x179c0af81c11386 0x21e14285e705fe 0x24c20afc38f10b5 0x9cc13a89130126)) (q (w 0x82424d40938192 0xb242fb875312ee 0x3024269861f072e 0x34242ed85991ad6) (w 0x24c68084431a46 0x18dc0e08285010e 0x9cc04e83588127 0x24c5e080930192))) (q (q (w 0x8ec17540938c6e 0x2766b689c302ea 0x27ac2298a530ec5 0x1d745ed8905120e) (w 0x24c04e8b9d0413 0x24e04382850382 0x2765568d6b0bb1 0x1f6c42c8cb50a85)) (q (w 0x2740188843109a 0x1bb44f5856309be 0x11fc1e681e1121a 0x1dbc3db885710aa) (w 0xbfe0e0803110b6 0xd663c48d6f11cd 0x21c17f80930bd9 0x34dc1ac4087850a))))) (q (q (q (q (w 0x5444a7409391ce 0x2bcc3f7428599c2 0x356c3c942ff9302 0x1f7401882fe871f) (w 0x107c18b42ff817e 0x258c2b98591157e 0x172c26f859909b2 0x18cc4848c7d0b9a)) (q (w 0x120c24c86f30dd6 0xba413c84790c6e 0x21c149845d19da 0x3cc0f343e98bce) (w 0x19144ca80d70bf2 0x1e4c42d87b71096 0xc41b186f30dd2 0x5429581bd0932))) (q (q (w 0x11e44ee86371a7a 0xa44146827907d2 0x21c1498ced05d2 0xc427341bd802e) (w 0x33b42f3815f07d3 0x6f42c8c0870526 0x40c67680a905fe 0x2bc06480bf04d6)) (q (w 0x6f60438293051a 0x214c4708bc70f91 0x2dc1a986a085ff 0x35c06d818306d2) (w 0x128405085170a2a 0x27b41fa8597083e 0x1cc42d2807f0432 0x211442d87dd1096)))) (q (q (q (w 0xc43c987db1086 0x14ac17f8d3d19a2 0x16642b9856d0772 0x288c2e685cb09be) (w 0x18cc386890918fa 0x1bcc37386eb0c8a 0x11e4676845d0932 0x2e1a050c4830c6e)) (q (w 0x2de220846109aa 0x8641fb80c304ee 0xa4c13c80a11346 0x179c0de808705d2) (w 0x114c0188aec8143 0x1ad43ee89810d66 0x55c13b82190f1a 0xa4414981c10142))) (q (q (w 0x1bea050c1bd010e 0xfdc0618277016e 0x2842c889a30432 0x6f404382930382) (w 0x4141d8841e8143 0xc4425873113da 0x137c2cc85731232 0x242463e85cd0b96)) (q (w 0x1bcc37386eb0c66 0x11e431b84830932 0x5c0de82e904f2 0xa3405080130152) (w 0xa4c22e8ced0bce 0x7ec3de40a9810e 0x225a05bc7c10f92 0x131c47088b903f6)))))))) (q (q (q (q (q (q (q (w 0x2654373870d016e 0xc443f140b78dd2 0x2e7c2b683d309a2 0x18dc05b852b0ae2) (w 0xf4c18884608187 0x9dc2b88b9f0b2a 0xa4c05b80c30a56 0x30e31b85e705d2)) (q (w 0x18dc00b84990e62 0x24dc1468291002a 0x2a404382e908f2 0x32d20c1c1bd0142) (w 0x24dc0c1840d0186 0xa4c1468479002a 0x6f404382e90522 0x30e05480a1002e))) (q (q (w 0xbfc3798181189d 0xee406e852b0936 0x15cc4ac847913ba 0x99c04f85e705d2) (w 0x70437d81f90522 0x2a40618637037a 0x2162061c0870526 0x27c31b80c30cea)) (q (w 0x2a604382930152 0x327c59b8c290f89 0x26da061c015100e 0x14ac0618959009a) (w 0x103437980b70c66 0x57c04f83750c6e 0xa4c14685e70b22 0x21c17482e50522)))) (q (q (q (w 0x12ca050c0a90142 0xfa46698c310592 0xc42db895901ba 0x55c13b81f9071e) (w 0x7040de80a90142 0x21c148829304f2 0x1f3c56987c68143 0x3262054c78b0f96)) (q (w 0x284005800d018a 0x1cfc5408d2a8143 0x2de48c8ab31246 0x21643db859b07d5) (w 0xc43c9885b10ae 0x23a45b288b68187 0x55e42c88ed0f9e 0x30c1748ced016d))) (q (q (w 0x21c13c82930142 0x2654527815682bf 0x18cc37386db0dd2 0x60e31b849b0de6) (w 0x325c2298b650f51 0x60c6698c31196a 0x18cc36d899502ae 0x126c37986e70dd2)) (q (w 0x15c42b683b909be 0x11e406180190a92 0x152452640198c6e 0x43c2538015126e) (w 0x26a42f680191796 0x9e423c815f0192 0xba41488293051a 0x660508bcd010e))))) (q (q (q (q (w 0xcdc36d86e70819 0x10f421f83db127a 0x110c6188cb5192e 0x16dc064863709ce) (w 0xa4c05080c30032 0x2a4200cc08704f2 0x17b20c1ca891362 0x15246aa41bd8142)) (q (w 0x32423c89dd037a 0xa4414681c102be 0x21c149801905d2 0x57c10484e682bf) (w 0xa4c13c80c30032 0xca200cc0a1010e 0x21e1498d650bd6 0x1aac32186d10fdd))) (q (q (w 0x2252050c0bf015e 0x10ba0afc78700d2 0x173414484df174e 0x242437386cd18fe) (w 0x22da0dec4990dd6 0x6f447488a70da2 0x67c3688082837b 0x38456d41fb9426)) (q (w 0xb3408c862707da 0x22646a58abb00ca 0x1fa442f889b114e 0x1ddc45287bf1152) (w 0x1440fd894b0f36 0x89410682d1057a 0x1b9c36686f30c8a 0x2bc24c86e9132a)))) (q (q (q (w 0x31405080390206 0x17a431b808719da 0x327a104c1c10032 0x198c3f584f3138a) (w 0x2bc1048219962a 0x126437386cd172a 0x7042f4808719da 0x82600c84630c6e)) (q (w 0x22742ad81f90655 0x29ac13988c7115a 0x1b9c3ab84630412 0x17a40438ced0932) (w 0x82600c86370382 0x2c54279857f00a5 0x1ad4656898080a7 0x31d217fc6ab0f1a))) (q (q (w 0x269c17f4329815e 0xae4082432b84f2 0xec60a8827706eb 0x2bc1d883290655) (w 0x24641048279037a 0x21c67684990dce 0x7042f485eb0962 0x33da0dec0190c6e)) (q (w 0x6f421080c90762 0x32411e41bd8032 0x8f601882a88413 0xaba154c0310555) (w 0xc415342ab8062 0xabe0188656854f 0xb8a194c0310ca9 0xc43a142e38062)))))) (q (q (q (q (q (w 0xfa600b865c8763 0x33da1c8c8bb0721 0x123c1d543f58842 0x107e2438be48757) (w 0x2b9a118c28f0461 0x1854523445d8246 0xa8628282a088c3 0x28d2268c6171989)) (q (w 0x4cc56c44d5890e 0x18e623c89dc8b23 0x6920ccc4b70331 0x12e45b941a58212) (w 0x195e018871c8cab 0x6b2328c4b90ca1 0xc457e41ad8972 0x19d630c89148cbb))) (q (q (w 0x3f2355c61b1605 0x185434340fd8252 0x1ad60188b248d0f 0x2d92368c4870da1) (w 0xc464946fb8062 0x1c764f28b2c8e17 0x5e2184c1210611 0x1854559417993ca)) (q (w 0xa2e23c828a8e87 0x351a035c48f00d5 0xc4103478d9156 0xfa600d83e8840f) (w 0x12a23f1c03115dd 0x123c66644a98c2a 0x58601881608fd3 0x1a1a38fc61b0e3d)))) (q (q (q (w 0x123c1524487890e 0x7d41068218854b 0x86623182eb057a 0xac463986f70c71) (w 0xdec2aa821905ce 0x1b9c51386cd00a2 0x18dc050849903f6 0x33b40de84630bd6)) (q (w 0x70400c85e9010e 0x7ee0628103015e 0x18e431b81b500a5 0xb9413482bd016e) (w 0x9e4148828d05d2 0x33b40de810303f6 0x70400c85e9010e 0x4060528100816f))) (q (q (w 0x57a0fdc30d07ad 0x86631b8d45192a 0x9da1bac37504e5 0x86417f837f1526) (w 0x37407780ed0572 0x18e4029854f020a 0x9e4148828d05d2 0x17ac31b8ab306ea)) (q (w 0x21c0de8ced016e 0x2de0e080190bd2 0x27c1338b91167d 0xdd431b829105d2) (w 0x21c0de80b70192 0x21e0e080190bd2 0x2c1c3a3844b0141 0xe2445140a1818a))))) (q (q (q (q (w 0x2e342968460816f 0x2cdc5d288070afe 0x17e461086ac837b 0x34fa10cc53f0bee) (w 0x245a17fc787079a 0x13844684375879a 0xbfc1ba82430ac6 0x234c10388da85ff)) (q (w 0x21d41c4c7fb1146 0x76417f88e30f4e 0x242410c82bf05d6 0x1b6c3ab89eb132a) (w 0x1ba4375878d0d9a 0x24c27386e70dda 0x86631b8ced0932 0x2efc0b68a611789))) (q (q (w 0x86404e8a690246 0x70404385e90496 0x6f20b6c0190bd6 0xb4c1688a610292) (w 0x255c15e42198bd6 0x35c40fb850b0362 0x1ba44ca821905d6 0x17a42588ced0932)) (q (w 0x1e0210cc6370bd6 0x35bc2af83d78a5a 0xd6437689eb016e 0xf341eb40b78932) (w 0xf5e2b1855f06b3 0x265424d83590be5 0xf5c396872512ee 0x348c0d78b4f0b32)))) (q (q (q (w 0x17ac2f480b70886 0x2de00c8637010e 0x2d9c5e282d10029 0x2bc05080b703b2) (w 0x12c458f8d0b0c6e 0x86404e84df0bd6 0x21c00c85e902da 0x9ca04ec1050382)) (q (w 0x6404e81030572 0x1e1c3b38370813b 0x78405487850ef6 0x1bb44f5837505fe) (w 0x24e04986eb1212 0x24c47183890f4d 0x1b6c3668ced09ce 0x217a049c6e70eae))) (q (q (w 0x2a617788791662 0x9ac0a88c750655 0x1b3405480930a16 0x115427386e70f1a) (w 0x33b42f584b10c6e 0x27413c82910526 0x21c00c824b0bd2 0x27600a82848127)) (q (w 0x2a6064867107e9 0x32413a8273042a 0x154c6a88b14816f 0x2a42538277056a) (w 0x3244ac80ef01da 0xba4146829104f2 0x17ac1728293013e 0x24c0438019016e))))))) (q (q (q (q (q (q (w 0x1d9200cc0190bd2 0x1a52043c77908ea 0xf3469c4093836a 0x2acc49189450792) (w 0x2de2f280188153 0x198c5c6813f1805 0x1cc209fcc9f0fd6 0x212442b884b091a)) (q (w 0x126455986e70062 0x1f3451e87c882a3 0x22bc52d88b482db 0x212a0b6c16d08ea) (w 0x307c3668857020e 0x544373803107aa 0x41e25884991566 0x353c1df8181008d))) (q (q (w 0xff401889230d7a 0x28a42628107128a 0x5d4604812f02d2 0x57a023c1d90382) (w 0x134c48483b50b8e 0x2c4c13885990eb6 0xff46ab86070062 0x159c2b4815108da)) (q (w 0x7d4045813f09be 0x2dc0e08047191e 0x178c00c82eb19da 0x138435540478032) (w 0x21643b781e1020f 0x24d40a8c85510a2 0x866054813f0062 0x1b3436d8757040d)))) (q (q (q (w 0x212c1fe89870dce 0x215c3ed88590f26 0x214c424884310a2 0x5b2103cced0062) (w 0x1c3c1dc8d630a56 0x2acc575892307fa 0x2b94676824b040e 0xb6410c82e70962)) (q (w 0x2dc676804705ae 0x33b405b813f0032 0x6402382d905ae 0x5b62f18018808f) (w 0x14bc27684ef0959 0x326c355860d0342 0x1dbc3c98c0303c2 0x215c3ed884d10b2))) (q (q (w 0xc442988551086 0x137c03a41e18152 0x86642c808b07fa 0x4fc142c54d0ae1) (w 0x86401889230772 0xa4414682e903c2 0x640b6804704f2 0x2f12023cced016e)) (q (w 0x302465381690bfa 0x4cc1498123126a 0x4b469a809c827f 0x116c1998a50813b) (w 0x137c2ec85dd0b72 0x5b642a876f1ade 0x5b40f0c0310151 0x4fc51481330962))))) (q (q (q (q (w 0x11c14981c1016e 0x3504114416d8032 0x7640b683970062 0x4bc04e82d905d6) (w 0xa4c4f28c091452 0x6405b8047027e 0x5d463540b78382 0x178c05b413f85ae)) (q (w 0x11c09981c1027e 0x11e00c85e10032 0x54205bc1b10335 0x54600c85e503c2) (w 0x884009809914ed 0x5b410480a882db 0x10841f48151179a 0x6402385e5027e))) (q (q (w 0x25ec68f41518382 0xcdc64b8475083e 0x10fc21e83db0fc2 0x5442218c31196a) (w 0x6402385e50192 0x54600c85e10382 0x99c09182911529 0x5442f085e50116)) (q (w 0x66e00c80470192 0x1b942538235087d 0x9d469a809d1aae 0x2e540648273191e) (w 0x27604584bf0bc2 0x1b9421f8c3f0881 0x274146816d04ee 0x17840458bcd0312)))) (q (q (q (w 0x640a885e50336 0x11c21083e90192 0x88404c8958813b 0x32414982730bca) (w 0x2742f08133027e 0x6602380190382 0x11e4dd8a170a1d 0x1d8204eccdf1091)) (q (w 0x39c3e841518062 0x212c23b87b682db 0xf9c0a8893c8337 0x23b445b872710b2) (w 0x2abc69b41518f9e 0x11343f541b1925e 0xa34279862d162a 0xc8c457421984f2))) (q (q (w 0x1342110c42f160a 0x12d41b342358a5a 0x14b437e81df12c2 0x1f1c07388ae83bf) (w 0xad60f6834c84cf 0x128c0978b990e5d 0x206c219859b0a5a 0x10c411881d104a)) (q (w 0xad217fc821103e 0x28041a642b58032 0xaf215ac2b50032 0x40c050432b84da) (w 0x284641826e8143 0xcaa050c1cb0326 0x75c0a58d050206 0x92c10382e90142)))))) (q (q (q (q (q (w 0x2866768637173a 0x14e13c80530431 0x14c50582071739 0x92c0508c6b05d6) (w 0x18dc00c834d056a 0x34ac559405399da 0x81e0a6850a8143 0xd3415a84b100a6)) (q (w 0x41c3b740538032 0x41e018885510a2 0x41c10ccced1739 0x3374424426f99da) (w 0x9ba195c031020e 0x248a137c2eb03b2 0x1e1c01883cd19c6 0x9bc42c88a711ca))) (q (q (w 0x295c1c7426f8bd6 0x86417482790062 0x641a6805304de 0x9be29289ce8433) (w 0x14c10c814d0a16 0x14e15a8019069a 0x86649781b105b9 0x15fc4038a03081d)) (q (w 0xafc16882d3171a 0x150c3db42dd99da 0x213442187db0ede 0xc442d885710aa) (w 0xb7667682dd081e 0x2e741acc52d0d71 0x23b447288df0f9e 0xd9e15f8ced05ba)))) (q (q (q (w 0x21543db844906b1 0xc4429884910b6 0xdc62cd8a0286b3 0xb74453815111d1) (w 0x29820a8c3670bd6 0x54416ec14d038e 0xb9415a8019069a 0xb4c4ad405380a6)) (q (w 0xfaa0a8c6e305a2 0x1f4c2cd8625050e 0xb2c1668821102e 0xad66168c66850f) (w 0x7c4146863908f2 0xa1a1b3c3931356 0x166c681804305c6 0x2084412878f0f66))) (q (q (w 0xd9c411824b06ce 0xd9e00c805319da 0x1e3c3d982870d25 0x25ba1bac821104a) (w 0xdd21c4c9ab176a 0x24241c4804305c6 0x126437486eb132a 0x62c63343758496)) (q (w 0x5340f8828d039e 0xe2646588231356 0x12c41c4863706e9 0x6467683930bd6) (w 0x1b8a1bac05306ce 0xd9c1ba8389936a 0x1eca1b3c0530032 0x2084021882506e2))))) (q (q (q (q (w 0xdd64f0829e86e3 0xdc441143d788f2 0x14c00c8ced07ae 0xdc61b382e7057e) (w 0x1eda1ebc98d0c71 0xfa6018885b0d72 0x1b8c207c52103a5 0x18e40dd83d70032)) (q (w 0xb941b88a3105ce 0x1b8c16e805306ce 0xd9c172801906e2 0x33b40838d0080a7) (w 0xb760ec80530bd2 0x21643c380311915 0x17a467682dd11ca 0x164c13842dd80a6))) (q (q (w 0x7b416e8207029a 0x14c2f486e305d2 0x249c49142dd8032 0xd9e676892f09c2) (w 0x16940d0847b1565 0x239c4698ba50b4e 0x247c1b387fb10ea 0xc40508ced125e)) (q (w 0x9e41488ced071e 0xb742f482eb18d6 0xafc1ac40a180a6 0x17a42f3803110b2) (w 0x26cc2db80a100a6 0x642f486e305ba 0x2f841eb40a180a6 0x2e3a1accc7305bb)))) (q (q (q (w 0x1b8c0f88359185a 0x2842f380190bd2 0x1d442c436780a6 0xd9c2f4838880eb) (w 0x14e02980a10032 0x7e447e8b4b04e1 0x14b42af87390e46 0x2074270859b0946)) (q (w 0x208c412881b1042 0xba400c881f0086 0xa41ef40a183b2 0x2d0417f40298996) (w 0x28400c8043013e 0x2862f485eb00a6 0x27c13a814b07e9 0x50c0de42ff8192))) (q (q (w 0x1a141398275041a 0xba450581bc86cf 0x3241b3828d0522 0x14c17f89190e9a) (w 0x8d45d240a18142 0x7b40ec8391166e 0x13844a441bd83d2 0x8d65d2857f0b92)) (q (w 0x2862f585e90141 0x266c5d286df0379 0x7a40f681c11806 0xd9e0648272837b) (w 0x1b8a1b8c0a10bd9 0x114c1f443898032 0xbac15f80310f26 0x216c429852d037a))))))))) (q (q (q (q (q (q (q (q (w 0x6f605083890062 0xdc40de82110411 0x18dc54141bd80a6 0x13440ec82eb057e) (w 0x8441b343e98a5a 0x233466982c286cf 0x13843ad86ff11e6 0x114c57642c38aee)) (q (w 0xb0c1f487c90f4a 0x6f448c87230e9a 0xb1c47c41bd86e2 0xe420efc18103be) (w 0x7640ef804306ce 0x77e01887f30aee 0xafc5418473115d 0x1c4c3a681df05d6))) (q (q (w 0xdcc307891913d6 0x236442888d10062 0xdc40508053037a 0x131c23b88ae837b) (w 0x239c4838aec83bf 0x6f43e588550062 0x9e41c741bd8142 0xb1e05081bd0587)) (q (w 0x14b431b84c71861 0xc448c8d590e9a 0xb1e0de8279058e 0x1e9401884531ab1) (w 0x9e405082c710a6 0x334c6ac42c7837a 0x284163885b0062 0x1f1a0dec1bd04f2)))) (q (q (q (w 0x14b448c874d03be 0x236442888d10062 0x1ad20dec0a1037a 0x22cc23b80e70a26) (w 0x1d3446d88e70592 0xc457589bb1232 0x2840de88550f96 0x1f3c39384c6837b)) (q (w 0x216401889190e9a 0x23b447288df0a5a 0x13520dec0a1037a 0x7643b783cd152e) (w 0x2a3465a8a0283bf 0x212c0ef82eb057e 0x138442b859b08fe 0x28442888550f6e))) (q (q (w 0x3244243877883bf 0xc41e483cd0592 0x246437386370936 0x2a32163c1df0062) (w 0xd9e16487cb08fe 0xc416388e30f96 0x77e0de85e703be 0x1b9c3c4863717f5)) (q (w 0x216c01888e71232 0xb0a0efc0a103be 0x22ba161c1df0142 0x275446a87c712fe) (w 0x10f421f83db0632 0x63c0e7812f04d6 0x1cfc11a80190dc6 0x86448c892b0886))))) (q (q (q (q (w 0x14c161803106e6 0xa441468279037a 0x14e0ef82e90142 0x21543e5803106cd) (w 0x14e050805311c6 0x23ac0188cd30361 0x28402988e710b6 0x6f42f381df04f2)) (q (w 0x6c6091828080a7 0x1d34307863302ad 0xc457589bb1232 0x179c02980a110b2) (w 0x641a64053837a 0x55e14889348143 0x81c0dec26f0961 0x164c0f6850a83bf))) (q (q (w 0x32840a682711366 0x8d60f689b28433 0x6441141df83be 0x14c0ef80a084df) (w 0x14c050814d0432 0x114c1438d0280a7 0x20843c782e30b36 0x92c00c80430f66)) (q (w 0x28400c88248143 0xa443ac40a184de 0x17a41c441df8246 0xad431c40a18142) (w 0x11e41ba839318d6 0x86602980a103e2 0x77c31c8c2d06b1 0x77c31c840f03e2)))) (q (q (q (w 0x14c050821903e2 0x6c614881b08433 0x2840f889b30431 0x2862f2805380a6) (w 0xcac42c42198712 0xdac312426f8062 0x1e4c3b781e303ca 0x215442687db10a2)) (q (w 0xc4171826f10b2 0x9bc67680a884df 0x92c05082190382 0x41e0ec810684df) (w 0x2a7c13c83fd00e9 0x216442884e11806 0xc442c8107181e 0x86405081b100a6))) (q (q (w 0x78442a40758152 0x14c2f080a100ea 0x1ea45e787a480eb 0x110c27080c9087e) (w 0xc43ad86ff08a6 0x1d42298793120a 0x284029826f0bc6 0x1cdc23e83048153)) (q (w 0x113c2288bf7167e 0x1f3c3d583db079a 0x110c064843d0f0e 0x2bac50b88c910fa) (w 0x237c42c84a30062 0x17bc05488d711d2 0x14c13785e30142 0x25ec3f440a180ea)))))) (q (q (q (q (q (w 0x2a607384750916 0x241c02985e10141 0x11e4615407580ea 0x1d410c81f1190e) (w 0x6c4103407580a6 0x8642f085e50962 0x14e02980750bc6 0x1d402989b50431)) (q (w 0x1d602883b280a7 0x2863fb887116f1 0x41e239874f0951 0x1b420f0c3bf0755) (w 0x19f462c420788ea 0x3bc07686b28433 0x119c20286b684df 0x9b40e6428188d2))) (q (q (w 0x23541918892850f 0x73a15acb05085e 0x1dba161c1ef0286 0x14ac31c42c78782) (w 0xd9e4f683ae8657 0x13721b5c59f0ef1 0x3461b43718962 0xcfc4c8801486e7)) (q (w 0xc641ed8b1086eb 0xbdc17c83ae8713 0xbec17b843a85f3 0xa8c25f872a871f) (w 0x12fc260856a8547 0xfa64fb8a628723 0x73a1fac70d1239 0x2e2c00e440f9826)))) (q (q (q (w 0x126024805a8867 0x14da050c52d0141 0x30459c40018002 0xecc005837e88ab) (w 0x121e380810488f7 0x2082247c5e500e1 0x29406b44a796ee 0x3640528cd4895b)) (q (w 0xce45a644d181ae 0x139e27c84fe89a7 0x22a21c8c39115fd 0x5a466144ef8bca) (w 0x143e20c84f909b2 0x3042290c1fd141d 0xdfc1db452f8326 0x14fe03b89188a6f))) (q (q (w 0x238444b87e91171 0x5b60b688b88a87 0x1d82274c4e91161 0xe6c1d0454f80ee) (w 0xe862e2862e8737 0x2cfa2a9c0771545 0xefc459456380ee 0x325c5594567910e)) (q (w 0x12fc5e4459380ee 0x22522d2c4bd024a 0x186427945b78c32 0x171e30c8a328b73) (w 0x2aca306c619116d 0x1dc24c462d80ee 0x2e14282899e8933 0x224430985f28c5f))))) (q (q (q (q (w 0x4e43b6466393a2 0x19c31146718efe 0x1b6c23287e9007a 0xdb41e0849b0dce) (w 0x3c18d462380ee 0xc6e30a8896801f 0x1a1e46981391075 0x34ea349c0770eb5)) (q (w 0x14fc37346ad80ee 0x1bde03b8ab48dbf 0x9ca0b7c16f02fd 0x29f444a46fd927e) (w 0x10ae03b842a8e4b 0x254a24ec0770939 0x1dc234472780ee 0x119e03b846688d3))) (q (q (w 0x126a232c07708c9 0x1dc24b449b80ee 0x125603b8494892f 0x10c2217c077085d) (w 0x1dc216443180ee 0x11ae03b846a885b 0x2b4a397c077155d 0x1dc570473180ee)) (q (w 0x1d1e03b891e8e73 0x2baa307c0770c1d 0x1dc4a3474f80ee 0x1d6e03b875c8eb3) (w 0x19723aec07714f5 0x1dc37d465d80ee 0x10e03b80428df7 0x340a013c077004d)))) (q (q (q (w 0x1dc22f476180ee 0x1f8603b892288bf 0x24f23f7c07713e1 0x1dc40147f380ee) (w 0x207e03b892c9007 0x250a463c07717cd 0x1dc33a48d780ee 0x239603b89688ceb)) (q (w 0x1aaa371c0770dc5 0x1dc25946ab80ee 0x195e03b86568967 0x144a3fcc0770ff1) (w 0x1dc48d451380ee 0x23e603b8c4491e7 0x1af23a1c0770e85 0x1dc0e246bd80ee))) (q (q (w 0x1ad603b86b4838b 0x3462489c0771979 0x1dc61a491580ee 0x6603b8018922f) (w 0x2bc248cc0771ab1 0x1dc110491b80ee 0x247e03b8bb08443 0x542206c0770819)) (q (w 0x1dc497415180ee 0x248e03b8aec9243 0x14a023c077008d 0x1dc4b8405380ee) (w 0x41e03b8106925b 0x2eaa15ac0770569 0x1dc140492f80ee 0x1de03b8c1a8503))))))) (q (q (q (q (q (q (w 0x1854471813311d5 0x14142fd49318c36 0x24de14b8bf2926b 0x141414c8bd51269) (w 0x1c1249ec1330246 0x1b54217493f9616 0x182c318842c9287 0x251e1088d4c8c63)) (q (w 0x10a37ec6fd0b2d 0xbdc273494b83e2 0x10540ea44e78bbe 0x253e39583b2882b) (w 0x21424a8c0e70cad 0x2c4a4a9c7c70592 0x1fca4aac99f15d2 0xa5c633495792fa))) (q (q (w 0x24dc1ba495f8532 0xa3c67a85da92c3 0xeec238849a92c7 0x6260c4850692d3) (w 0x25be1478cf502cd 0x6e65a481b9158d 0x6624b8c5491991 0x1794475419982ca)) (q (w 0x25fe5c2805292fb 0x19724c6c53f0e99 0x24c447449918302 0xf0424d49318c32) (w 0x26862258d149337 0x81a4d1c5eb0961 0x264c21749a98896 0x26c6305844b123e)))) (q (q (q (w 0x4124dac14f1a09 0x2dc463c49b798f2 0xf9c37b49c38bd6 0x27461f3846a938b) (w 0x3a1f4c3e90719 0x2c693496b92d6 0xf4459949d5833a 0x23e047810487a3)) (q (w 0xed45e9847b14e9 0x1b843f4447b85f2 0x11ae1f6846a93bb 0x182c09c82030e29) (w 0x27c627c82fc8e2b 0x2bc26589cb0569 0x8ec0e38273025e 0x18c61018630856b))) (q (q (w 0xfe24e5c38f10c1 0x179442843f9999e 0xbf617e8b2293ef 0x6c00e4a0189f2) (w 0x140c2b94a03802e 0x2c745f784b0941f 0x10a509c505138e 0x28be13c87091912)) (q (w 0x47c519caa10209 0x28f61f38430946b 0x289a523c3b90ac5 0x2c29b4a4d801a) (w 0x2f2a29bcbf5005e 0x10c2528c00d018a 0x26342fa4a538daa 0x263654d874e8beb))))) (q (q (q (q (w 0x296e084810d0a35 0x12620e8c56903a1 0x9046034a6188e6 0x29a614b8c008483) (w 0x29c616882d30fd5 0x1d6a53bc29705d5 0x184c2fa4a7b8e26 0x24722fac5990a5a)) (q (w 0x11d42b1491d86da 0x22a45d987769503 0x126a544ccab091e 0x17a44524a8d879a) (w 0x17ac0384a9380e2 0x11a623a8468952b 0x11fc12184851519 0x22840ec85e51152))) (q (q (w 0x2a5e3bb83cd0f7e 0x1d0414b8a0b0fd5 0x1ba44ca8b0f114e 0xbac30d847f151a) (w 0x228427780711512 0x186c54b87770f7e 0x25dc5464a8980e2 0x22a452a847f0ea6)) (q (w 0x1efc3bb8a8905aa 0x2a4c45080710c36 0x2e6a3a9c0710bd6 0x25ca52ac7eb16b6) (w 0x31cc0e582bd01de 0x25ce09382410472 0x29565ad8a0b14a9 0x135c01785d912e6)))) (q (q (q (w 0x25ce45384f909b2 0x253a52ac24514a9 0x299427f841b13da 0x2184038897314aa) (w 0x229c27c848f113a 0x1c42f587531146 0x1d4c0f888a289ff 0x75252ac1d312e7)) (q (w 0x261a544cc170dca 0x1cfc3a2853f12ee 0x1efc2e4879b08ee 0xacc44c89ab04f2) (w 0x25cc63984df0c22 0xa2454a8a550316 0x1d4c451807109fe 0xd6227fc48f1152))) (q (q (w 0x7c42e181950316 0x1d4c451807118ae 0x1d621acc4ff091e 0x29c417544ff8d86) (w 0x6540c58cc312be 0x7c40e981f1113a 0x228c0388359114e 0x1c44d1848f0ea6)) (q (w 0x1846141874686b3 0x1d1e0b388f714c9 0x20e1ac80831025 0x158c44c847309dd) (w 0xee41ac8cab00e2 0x228c4a7808289df 0x123c28684ef0ea6 0x123c2f588a0891f)))))) (q (q (q (q (q (w 0x2d442e4448f80e2 0xa24453853f0e7e 0x32ac41780710bca 0x13e445384df06b2) (w 0xa263a988a3091e 0x20c3ad892b1311 0x20bc09c848f09be 0x204c2778289113e)) (q (w 0x229a041c3591956 0x185445481330c32 0x17a404187531146 0x27b407e407180e2) (w 0xa26527891e8107 0x74a1acc4730ac5 0x13fc39042cf859e 0x13be0998840891f))) (q (q (w 0x112c24e89931609 0x185423f85628f37 0x11a60738468913b 0x125244fc9430eb1) (w 0x10aa390c7211372 0xb34312442b9596 0x2df423348a98596 0x6b61c381ac91ef)) (q (w 0x74a4a1ca7b0a35 0x2edc543856900a2 0x18e24b9c0c91472 0x197231cc1210a9a) (w 0xa0c3c3465d8406 0x13467349878ec6 0x64c4ea49899542 0x26244ac85ad14be)))) (q (q (q (w 0x48c147822f0016 0x2e8460545ad824e 0x26da4acc00b00ea 0x149c539819d0182) (w 0x7542b483b3076a 0x256433e8ba10222 0x28ec4db819c9313 0xecc1da8a210a4e)) (q (w 0x28ec69683b68a4f 0x149c1e7856903aa 0xed2293c9591312 0x75c67389599476) (w 0x48c27c85ad0a4e 0x2e43cd4989824e 0x268e425879310ae 0xf624dcc04d090d))) (q (q (w 0x145443849d586ba 0x141a28ac2f105ea 0x17640918a2186c2 0xefc3984a4f9ada) (w 0xc341b083828e63 0x83410b8adf0a0e 0x73c0f5874a8707 0x75a0e7c20d0586)) (q (w 0x645b541eb856e 0x16444cf42b78c36 0xadc43b89f10587 0x44e10b82150226) (w 0x44e089826d03d5 0x1d8a0f5c44b1245 0xc8c51e42158896 0x44e0628112856f))))) (q (q (q (q (w 0x22c20e7c193039d 0x1d1c161499f954e 0x27940e7820d042e 0x1794089826d04d2) (w 0x17946408018839f 0x9b432c85e5069a 0x221a161c113039e 0x5c41c142218442)) (q (w 0x85c56f89cf039a 0x73c1368269041a 0xd0a089c1130326 0x141456f41cd886e) (w 0x29ac0bc41cf852a 0x1d2c14a81cf04ea 0x73e161820d042e 0x13cc68986190031))) (q (q (w 0x126a106c291051a 0xefc6794217890a 0x34cc4244269835e 0x1f840188855108e) (w 0xa4c52286f8852b 0x5bc60443438b86 0x4cc18d416f82d2 0xd440cc43838b6e)) (q (w 0x16d437e875e8333 0x21da1a8c28f0422 0x279c22d448593e2 0x13ce0b38a650836) (w 0x15761a3834b0ab9 0x4122dbc0b91361 0x30444d28193124a 0x1c237cc3370672)))) (q (q (q (w 0x212c3ce86f915f6 0xc64125860b0062 0x1be61d983b9076e 0x342437ec0b9085d) (w 0x215451d8ad50ea6 0x7c417481d71822 0xc641258a8f009a 0x13608180310f26)) (q (w 0x194237ec44b0df9 0xb341c3827f055a 0x1d842f982610596 0x133c26685790afa) (w 0xe0426842ad8c16 0x30c4858bd3059a 0xab41288135027a 0x210c3ed885707c2))) (q (q (w 0x1e4c3db884f109a 0x4d6018885b0886 0x30c5e983810081 0x179c09a8253016a) (w 0x213c3ed843d0bc6 0x1a0c32686450ede 0x1ba44ca88fd0de6 0x1e4c36686fd00e2)) (q (w 0xf6c3db8beb0496 0x126c37386db08ce 0x143401883b90c16 0x134078807f1882) (w 0x40c039846707b6 0x1b6c37c867d01ba 0x1bf4038833710a2 0xff424d86e70d9a)))))))) (q (q (q (q (q (q (w 0x1e4c1d983b90c16 0xc41db824b0632 0x32d414187968083 0x213442187db10b2) (w 0x33ac283404d8f26 0x23ec02685dd0a4e 0x1bcc32287b70ede 0xcdc19c8c11013e)) (q (w 0x1b9c36686fd00e2 0xee430583fd0936 0x92c18c87930766 0x27e2026c031076e) (w 0xf6428c81f10a4e 0x214c026838106d2 0x316401c818d032e 0x5dc05780c1086e))) (q (q (w 0x10419c8c11020a 0x1c3437e8071066e 0x1e4c24d86e70d9a 0x92c305803107fa) (w 0xedc18c88fb0cfa 0x10637c83b30772 0xb40c98d170e01 0xf9c3668430809b)) (q (w 0x17a424d8cff0dce 0x1c4564861f08ea 0xb40268c590182 0xc6433e860b015e) (w 0xbc63c40c38496 0x4144d380ed18b2 0xee41db867d0186 0xbaa061c6f90766)))) (q (q (q (w 0x74c14f818b12be 0x106061804081e3 0x30e14f8ceb059d 0xf6209ac5eb182d) (w 0x28e42f481f11772 0x316406589db06f6 0xb409a413d8cfa 0x22e209ac13d0016)) (q (w 0x4f63e0879d0b6e 0x1ea447585b70f99 0x18dc18c813d168a 0x2bc2f485e5182e) (w 0x30403880130bd6 0x92c1b181350496 0x3b44e18c58826b 0x19f409a8105134e))) (q (q (w 0x1f740398a84826b 0x10ea039c03106fa 0x28e419b83db13aa 0x32c0ac846506f6) (w 0x41454286db18b2 0x2fac24d80dd0dce 0x19f4305884b07fa 0x21541e687b706c6)) (q (w 0x7b412580310ede 0x212a09ec90f03e2 0x94e01880dd17d6 0x242450a85dd10b1) (w 0xc6437584df13d2 0x1664564849d0d56 0x2341248071072e 0x41405780950182))))) (q (q (q (q (w 0xba4173879304a6 0x182c09e87b7079a 0xcfc0ec83630496 0x1dbc0f88855109e) (w 0x2dc43ee413d8062 0x1440ea803100e6 0x15ca039c13d03a6 0xf341da88551476)) (q (w 0x2be442c42ad8772 0x15b426f8ba109f2 0xce6125860b0062 0xcc33986a30659) (w 0x3642bd822b0416 0xa0c50a826111ca 0x161c69740338062 0x268a105c3330bae))) (q (q (w 0x564090816b132e 0x92c30580310416 0xd141af803310b2 0xce442a89e907b2) (w 0x24241ca84890a46 0xed432286830d9a 0xc6437986e70dd6 0x1c41cb8ac9093a)) (q (w 0x94c08280af0182 0x1dbc3db8793055a 0x4bc039800d00fe 0x4d409e81d503a6) (w 0x182c018804106c6 0x85c12140338496 0x1ce44b8d110083 0x223c44881d90bca)))) (q (q (q (w 0x221c43385aa80ff 0x1cdc0388489080a 0xb2c1758653013e 0x26546a48663057e) (w 0x78c37386e90d9a 0x3444039849b03ca 0x223c03f85e5112e 0xc442388890c16)) (q (w 0x1e643de87750fca 0x170c12585411122 0x1ce01888470bd6 0x19d42f485e514f9) (w 0x1cc44a8caf0506 0x1e6401888470a82 0x31cc26f828880e7 0xb54169807f912e))) (q (q (w 0x4d601888470c16 0x27cc2f2860b00fd 0x32bc14181351356 0x92c3cc87bd112a) (w 0x1cc018884703e2 0x4d666180f080ff 0x7c4445807f0266 0x295c0398031108e)) (q (w 0xcc423807303e2 0xe7c41140338062 0x15cc2b885050a56 0xa22039c151057e) (w 0x1414411828308a6 0x17e4295856d09be 0xee424d86e9132a 0x182c15f815100e6)))))) (q (q (q (q (q (w 0x1ce23f82e10f1e 0x112c2db893303cd 0x27c06e8071102a 0x1e3c03982eb1676) (w 0x92c018880b0f66 0xc45ae407385c2 0x17a4253407f85c2 0x1ecc3c7828307d6)) (q (w 0xb8441280311016 0xf7c01b80d8827b 0x96c12880378002 0x23f424684cb0992) (w 0xe0437986e70c8a 0x15a4221847b123e 0x16842ec85db09be 0x54623f860b0b32))) (q (q (w 0x9642998037099d 0xf9c1f08257049a 0x2654023858108c2 0x1ba432288fd0eae) (w 0x182c48f86f30dce 0x182201bc4a308fe 0x10f406083b306f6 0x27f418c8bf107b6)) (q (w 0x137c2b483911726 0x112c2ee89371956 0x20540a880370886 0x208420c881b0946) (w 0x7d42f4895b0962 0xd3403981f305d2 0x1f4c412813d1046 0x203c40b880d1032)))) (q (q (q (w 0x202c3d9876b0f1e 0x1fc40e824b0062 0x2eea01bc2e11022 0xb8401980370062) (w 0xae45b882768067 0x3b45b589d70bd6 0x2024018880b01de 0x4141618052806f)) (q (w 0x1ce018880b0c16 0x41405789a90f65 0x1cc10488130f1e 0x182c2f48821102a) (w 0x204401b80311016 0x6201bc0331012 0x10442040738c16 0x20ec2f28af50c6e))) (q (q (w 0x20e417581d91a1a 0x182c10982b10083 0xbb203fc031104e 0x24f441d813d95ea) (w 0x11fc3b682bf184a 0x2dc17541518f6a 0x21042f48151057a 0xc4413807f0bca)) (q (w 0x2cea03fc8390026 0x17ac03f415185ca 0x1fe018882702a2 0xbac02080b71975) (w 0x4c01888270c16 0x2de4968c188083 0xafc16a884108fe 0x20fc22985eb0082))))) (q (q (q (q (w 0x1ed43c8860b00fe 0xcc018882702a2 0x1db2020c03700e6 0x1fe3da847f027a) (w 0x330c41f83e5016d 0x210423f807f18ba 0xafc61282e705aa 0x17ac41c87b50c16)) (q (w 0x24b205bc031104e 0x257209ec60b08a6 0x17645e981cd0ad2 0x1d415e41e78bb6) (w 0x79c2de823f13da 0x12c461e813d107e 0x7d42f48153107a 0x1fc62e87511a1a))) (q (q (w 0x1e4441588351082 0x2dc17585eb1072 0xc44138151020a 0x1f6408280cb0bca) (w 0x323203fc031104e 0x1794413413d88fe 0x24a448642098062 0xaf2105c76d15ea)) (q (w 0xee42ed8075047e 0x247c24d844307ca 0xc4413813d0c16 0xa8c4b381e68427) (w 0x1d4403a83b3057a 0x79a10bc5e90bd6 0xb042f941e78b7a 0x20fc1f2873d11ae)))) (q (q (w 0xee44f6840103ce 0x84c3748995042e 0x54c2588c3d106e 0x1d4468681f50bd2) (w 0xb2c166820b18ba 0x76403f82091082 0x17ac41c80b705d6 0x20a441588350c16)) (w 0x41406581510fae 0x209c3da87d9027a 0x1cc41680410062 0x20c033006e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(4,14794586003383372562438),(7,8412589094907057373352),(10,1026919682631073931),(12,12281970735),(14,80273610948624),(19,846849518089030855946956030024),(20,487301631484064890391735115939970007236679),(24,516155),(25,5235007543),(27,95662746624046),(29,132506923262127),(32,783711006551031871),(33,11677450286),(34,262473514573408822846990909467),(35,8458081755156015649691427482067026),(36,11543994509),(38,62569253811471593814286475),(41,16644497536),(43,16616688715103144019930474951534026758),(46,4787228084062333391904306187575434),(47,1080983221943541960),(53,7890714018136336801458602056736802),(54,113254932635675),(55,19948973277228446670471174),(56,14362787926),(57,12281438255),(58,114363102224523),(59,4722780864069048614986),(61,386607293668238145668766643469147292467217),(65,616566985757421332852572029101),(67,761872),(69,16980517096),(71,10067550355),(73,1067478468093370536),(78,1117010367815032890),(79,14429921343),(80,579393721486876025016562384936),(84,4169446095851568455709),(86,12013715603),(89,36573843321928873058443281),(94,9150634513636217192623),(97,623994626214566591084444909743),(104,2434136767347830231678982132613144),(113,139104932790453),(117,163425615864559321056148537350),(120,9187505472238546968744),(123,891425031574052344718489354278),(124,122406654118801118360379398),(126,75264524556531677361733805),(128,85837127663793350608363532),(131,4722929496600848564284),(135,873790146729820294),(136,873792345753075846),(137,76171513956544093009338519),(138,124806650757288),(140,14905419600110310195234),(141,873791246241448070),(142,873793445264703622),(143,873797843311214726),(150,107214464712872),(153,16980582641),(154,623997044324487280412969009327),(157,828762948898177171),(159,1139542659402473646),(160,10847144907794660253702),(163,68915671629080378624761991),(170,977397680795213975),(171,1089998115900416169),(172,1035927981128999046),(175,136353267253295),(176,11585037196439035723823),(179,1121530463808970936),(182,138546787082267),(183,42041886280970012701146392644845707433),(186,131953543487662),(188,623997044361407791257462661287),(191,76473745663680668939780273),(193,1026938926433362055),(195,163425616307353245215308726278),(196,8855486620552029077654),(204,297137347494756763937762803746),(205,102262970753082),(206,1053944578930204810),(207,133054732320815),(210,247606446115881703097323814922),(212,626472924366146514227314466984),(213,2163974257066530297205737832770177852619148126386273927193),(214,307042983687451524422865059874),(215,131955757547609),(216,1089973376687399081),(219,1121528813870096557),(220,1121528813870252205),(222,1089998118651879599),(226,4161151015),(227,103916131229862),(230,8486479664990051819654),(231,76171514141193877023252652),(232,72846377854976078946623658),(239,1135039609732260009),(240,12322934006825852985414),(245,4722929480655983321113),(253,14295900366),(255,13355924648408021327914),(259,38689869388681037228515350),(262,1116994424695799980),(266,5973401616),(268,932341339932147846),(269,837769598330101906),(270,1089973376620331187),(271,1089971177462849682),(272,846820507706404471017958989846),(273,1089973376620322962),(276,128657222615129),(279,932346290217803914),(280,1121523862846480534),(282,127005875364009),(283,1089995916138823819),(286,1414163272303001626),(288,136904768463029),(289,13577366650333239574576),(307,126450682781723),(308,1080981572138246225),(311,102814740168732),(320,470970237928200221631537325737655631298570),(322,1139543210835968173),(323,6752314572079763898519),(324,38690238458679296401014813),(325,623997044324478254521815269548),(330,4868308205479757519971202642870294),(335,8412566580757278351528),(336,9187564044322940010673),(338,57491443542417847953778846112267059206),(339,1414163272303001642),(340,1414163272302936090),(341,1414162721943142426),(343,222105577111598),(346,22107777130751814746162230067769695640298151673943),(347,103367400792108542871592982),(349,138552290287697),(353,1121499123834839191),(354,1135007167561580598),(355,102260017848378),(359,76171219020335034714685615),(366,5111781311226121252924129963008172),(367,1121528810917257389),(369,213859239903278),(380,13960339651),(382,8560329705974331457736),(383,968376736504209471),(384,12470512451469747757074),(386,14794739153262386675778),(388,8486322025807343886470),(393,15705333939),(397,138552290582606),(400,1103501219140788375),(404,219906553856046),(405,9150670554525783621741),(407,2069018727022511956627962493747206),(410,1121523315976626377),(413,127007553347719),(415,125356406612143),(416,1035941177416278150),(417,1121496924610199720),(422,138554572652590),(424,1121529913046130869),(426,130567825837508035028238344),(428,576529477887721534),(435,72846193301955953345216706),(437,13825163345),(440,1089999768187879590),(441,1089989321216409735),(442,1026919682832400523),(443,14429667463),(447,128656552321162),(449,132504976629838),(450,1630361895557636173),(452,118203473354823),(453,4237315833064222388369022851401518292576829506),(454,111829918476942290041921591),(455,14497276099),(457,132503769112745),(459,117660227149882),(460,851282596369686674),(461,132505983885488),(464,9187577558973267247304),(469,12322906976431257542726),(470,7969961829225159319755),(472,11585118278274758623261),(482,76171514199740671709274281),(484,16106790940),(488,616566986052672832369434681538),(490,16107839694),(491,623996742093032377854448730280),(494,13651113095330339184727),(495,247614002861602096447494873094),(500,287236849089221411937397956634),(503,12470404365078758055954),(504,282280555275775397087943393298),(506,15237803334633022906442),(508,73148498561853053369696456),(509,117661972979858),(510,12483010618),(511,133055269986450),(517,4237315833064303522959802078134545244209348674),(518,1585405623944200320),(519,8892389103801457828006),(520,623997044324275582642374926505),(522,579425458483194357151239078056),(524,75264524642109965081100456),(527,1558295504352665629),(533,465522895143708307142464802077541291606022),(534,1540279456911474710),(535,1540279456911376406),(536,1540278906820018198),(537,927821796849270831),(546,9187564043226314367183),(554,133605160050835),(558,1135044011537260713),(559,4722834897367763984401),(561,132503702012077),(562,1558296054712647754),(563,1558296054712647706),(564,1558295503815794717),(565,12765664862996902658067),(572,16175112368),(576,11437499272096421175334),(577,2064605),(578,136904701403248),(579,117659959246987),(580,1540278906819895321),(581,193521630543951),(583,316944992623171196288982704190),(586,1585337443753328720),(587,193520221225040),(588,193522637176920),(589,193522637176912),(590,193522637144144),(591,136905573990589),(594,194620672491619),(596,1711436585662898236),(597,12483477639),(598,84628054252211733247762454),(599,1062978720112394410),(600,16242262243),(601,576493741612089370),(611,114852675792881974466011165),(616,25577393810344079191474197003519500690074068238353),(617,118761685901447),(618,1585335795895197713),(627,75264524642109967430238414),(628,114856808354456190638047292),(629,1000293334364073782189368819741),(631,1121528810581229622),(633,9187564043225508806832),(634,13282196222757367775272),(635,13282196226605859799080),(637,9298244509318174679241),(639,22482518078),(643,1080992019110232232),(644,1117020816129196200),(645,9150666051479267508390),(647,623997044324487282064853745838),(649,63145347830456800377835441619514777626),(650,199027308986435),(656,156546505472354227302322950545310788698118),(660,1090003058870067217),(663,8486344547104015343750),(667,616566985978876837329932501159),(671,27717009470),(672,16107814993),(673,104581381609634144050708506),(674,80273610948701),(679,23287824446),(680,316947410474810426097557692478),(681,27717009467),(682,1135037413930401964),(685,1135043461781430389),(686,13577380161132188737607),(689,70374918848574),(691,131955220496465),(695,8892375592454766067885),(703,76171477310752275358351477),(711,134704335896755),(712,1121529364296949929),(713,1116963082506813502),(718,8523413693231168536710),(719,113255738122257),(722,127008962429102),(725,13724918087124272185396),(726,75264229489690740807606447),(727,13724936103172250435636),(728,1139547611231748280),(732,1116991675178483841),(736,1135041812513849524),(738,16711983320),(739,9150639005139001679915),(751,1121528813870399686),(762,9039467608200689729596),(765,136904768684201),(768,13872496542763753201720),(770,215419702899913913437641719833),(774,16644055130),(775,28992077886),(776,38690090862199910749888537),(782,14351864145614343323654),(783,14362026012),(784,14499438098204019736582),(785,21269818378194717900985311825171283985),(786,14315123789751604543522),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,70374918914110),(791,75264524637600868231209134),(792,2616715591679679256470698315931670),(793,3547451),(794,8633913992795529773191),(795,2064477),(796,9335169526511208628397),(797,132506721910957),(798,3514641),(799,8412557571359201657000),(800,13208386729564038815782),(801,100615448510550),(802,3547417),(803,108202698242195238399959087),(804,3416349),(805,3514653),(806,3547421),(807,14499591230488700059682),(810,277331515939597768003812868140),(811,27808651491857247890653210),(812,102816082608267),(813,3186983),(814,4722884429266077171738),(815,14905428604010761609222),(816,5111783787408652626005325860470984),(820,3481903),(822,3547439),(823,1026919682631073959),(824,1035927973007777808),(826,544999332492476472),(827,14499591248083033849922),(828,8412526040113757872262),(830,1695939),(833,3547447),(834,102816686661805),(835,8855473083357954695207),(836,3383611),(837,3416379),(841,28186771518),(842,1026919682631098536),(843,1116996073896149165),(844,128452353245149422426865676),(845,3187043),(846,1400667318371409945),(847,3187015),(848,2028448957264014187361744988487686),(850,1135041812513841332),(851,1035908187906162790),(852,15052993570294320398402),(854,9150666037728794869822),(855,1080944184179867760),(857,80273610948636),(858,576493741612023834),(859,262473514573395310948597170186),(860,4612172455569883889693),(861,1053922586415644778),(862,4722645732437975711782),(863,3383631),(864,3481935),(865,3514703),(866,3187027),(869,15705358563),(870,3383639),(872,38689869393186286190911510),(874,3514711),(876,70126220951324129169359015),(877,3383643),(878,13761568335255637671942),(879,23690477630),(880,3514715),(881,12483674158),(882,136355079839911),(887,13023977845517972111420),(888,68725584363582),(890,13892198471),(891,4722780864068645797914),(893,7708172398800220013494626989596701),(894,1540278906014588953),(895,3449191),(896,117659959222411),(897,1089937637928304702),(900,163354646046384696539016463816118745096239),(901,1053955572905328703),(902,3383659),(903,3416427),(905,3481963),(906,21436154476303134535663187721095340074),(908,508966138500841551),(909,623997044324487282614945054891),(910,623997044361407791257462669479),(911,508963938672173104),(912,2596413379569055351506290824839247),(914,9298276038911934242894),(915,193521630511121),(916,68915745429567472613580967),(917,9298244509318241714379),(919,4612231017210124419128),(920,4464621029225755246617),(921,3449203),(924,4722645736836559159318),(928,136901815558313),(929,68725651472446),(932,9334890271995076182182),(935,27918336062),(936,1135039612953682121),(938,508966137426739217),(939,3383667),(940,28723642430),(941,28455206974),(942,827042477460455760500823244872),(948,38689574245281106435366974),(953,2454431560583041301546289728946210),(966,7160314586831169612465107261653055),(971,3122240455364105195389349438561857214248787978),(973,38689869388680487002906646),(975,8633913996085943459883),(984,8486331036855090684078),(989,968382784086392978),(1002,133055471313042),(1004,819735405792378934),(1006,837749804301860922),(1008,70374650413118),(1009,11437499272096421175318),(1011,927821796849270862),(1012,12765628834750780792858),(1013,963869287847886934),(1015,38689020838445948128845853),(1016,309521584070549423609587621913),(1017,12765561280206010277917),(1018,9298244509318241714380),(1020,66526359715902),(1022,37783101309060160976257103),(1023,9187573055923462799573),(1025,4612194984016132833342),(1027,1135006073687965820),(1039,38689869460746876463071270),(1075,34760011924705551545983001),(1077,102816015073326),(1085,4908912639373555927299068930474130),(1102,68724845953053),(1103,4722762847470307754006),(1108,117270416639030957860732957),(1123,4722888963654916128830),(1143,1504246261309063238),(1144,74962330121229603585056975),(1145,4722848401019082522671),(1146,196819561537571),(1147,104580053358461655569883162),(1148,576510785451679773),(1149,13893189833),(1151,153521189446297461233054695446),(1152,2941231),(1153,102266795712559),(1154,136354877718617),(1155,136355548889177),(1156,3449209),(1157,3166841946425577600608726120151796729356886022),(1158,1585329197415915537),(1160,1657386792527921231),(1161,1585403422101733468),(1162,12987642871350889021531),(1163,4722884429816101527578),(1164,38690090848697359949873208),(1165,38690238436166247341850686),(1166,109414280717227201672208463),(1167,1585337445967921181),(1168,4722911475605067776056),(1169,576529477686247453),(1170,118207634554970),(1171,131956831207505),(1173,3481959),(1175,576522880616620094),(1176,16241401970),(1178,136905372663977),(1179,136903694917813),(1180,8412692695292820635842),(1181,113813212455110),(1182,136905439977641),(1183,13245041498340280549398),(1184,91277699689437103546294314),(1185,4722848421910810181674),(1186,16107044957),(1187,73449032767664997121982584),(1188,1035926881885814886),(1189,132503029923886),(1190,13960339527),(1191,9298244509318241714383),(1192,27808651491857247890653213),(1193,1035930177266040893),(1194,5050919227134547044952727841259688),(1195,11621863147636018077725),(1196,1049453076279640231),(1199,9187505471139035340972),(1200,75264044959202906926809227),(1201,1121515066753458342),(1202,963152110539021030930667094022),(1204,1585337443686146125),(1205,72846451628423431014703272),(1206,837771247731761298),(1207,9187564043223428407462),(1208,9187564045425672847533),(1209,596756922740532746384017907851),(1210,4464634533977390506009),(1211,3514721),(1212,3449143),(1213,2892123),(1214,133053457334386),(1215,127557845835904),(1216,1134987379708313724),(1217,12348530737),(1218,1121528813870399654),(1219,136343267500048),(1220,9187564044324550647983),(1221,3449175),(1222,4722888963653842223154),(1223,119311374639304),(1224,4722848400468722704410),(1225,2892119),(1226,3416445),(1228,6899906538516851638407),(1229,1585337443753254929),(1230,14315123807345938333762),(1231,111834271913060480337002546),(1232,34759975013189808055074841),(1233,73146874851989071451340855),(1234,102814740168794),(1235,12550586507),(1237,132503769120943),(1238,2580791),(1239,1040455772629491847),(1241,127005875372207),(1242,8523238031402606968895),(1243,102816082608278),(1244,117659959386251),(1245,3416411),(1246,2842967),(1247,34760011924706101771681818),(1248,11812593707),(1250,38689869393186286123597850),(1251,1139547611231748312),(1252,136351656714294),(1253,14497112150),(1254,136903225057464),(1255,127005875364010),(1256,12765664862997775466522),(1257,15503745190),(1260,136354877939814),(1261,102816149790859),(1262,15827788350986566361114),(1263,134702658117778),(1264,12282355881),(1265,16644964481),(1266,16711983288),(1268,131955959652550),(1269,3481969),(1270,8892357580805304344770),(1271,16107872465),(1272,136905372786883),(1273,136351858475181),(1274,11745411121),(1275,139103656788026),(1276,132506721845357),(1277,76171219020309195453202601),(1279,1035927975893524519),(1280,75264524642109967228846280),(1281,13087326224),(1282,125908511481958),(1283,2454451367623817491130021256298518),(1284,1080992019110232231),(1285,102816149790893),(1286,136905573728361),(1287,1121528812326690992),(1288,2170465435547780508135207559380998),(1289,9335174030110903435433),(1291,3416435),(1292,100616455241779),(1293,3039591),(1294,2941243),(1295,1040432681274720431),(1296,1080992019110371496),(1297,1693423836756484184),(1298,284744949599716521441556217878),(1299,1035945575932575878),(1300,599232499111769452597506064552),(1301,1914089222441812010),(1302,132502963167313),(1303,2063048981684873886202424583190005495494041655),(1304,1135039609732268201),(1305,114363102052491),(1306,62871780445805076418805894),(1307,29922832695026112912244742),(1308,7933036814229268979851),(1309,128106460790951),(1311,14429667475),(1312,1261591),(1313,13208332681418425950255),(1314,15369437304),(1315,114907555790910),(1316,8523413684433464967302),(1317,129206509420683),(1318,1035945575932575891),(1319,41875732791404047301230847084618776759),(1320,1089973376687325319),(1321,1932092074401251350),(1323,129205167063215),(1324,13651108582383788974135),(1325,199018785882147),(1326,12685009069),(1328,1585337445967945816),(1329,11585073225236054728730),(1330,1121528813870317752),(1331,9150620988537844391975),(1332,136905507012789),(1334,132505044328646),(1335,921139219441970303187357696050),(1338,1035947225669755014),(1339,136901815607472),(1340,85837127803408787347546131),(1343,57128607994349597289185446),(1344,576510785451704349),(1345,14020088508102268911676),(1347,127008023109834),(1348,74962034941786029345333386),(1349,84628054112583101765001223),(1350,1585337445162647569),(1351,96768768565387),(1352,118761685573767),(1358,1630433364417462314),(1359,139100570378413),(1362,11585348008035310067738),(1364,1121528814205796553),(1365,119310837670039),(1368,101167352160403),(1372,562999986703908926),(1373,84629271881429188815798289),(1374,2028466290842674116885172300431366),(1375,127007620407462),(1376,119305400967230),(1377,132506990739625),(1378,13356005721448725102666),(1379,1121528813870252208),(1380,4722762847470978908182),(1381,2028466291749516060052333485178886),(1382,72544146377539579370864806),(1383,136347495555119),(1387,1558314196654440474),(1389,4722780864069048614938),(1390,1053944579131490442),(1393,4722762843622621134918),(1403,9187577559523492823249),(1408,7932973744041195815046),(1410,12618090910408166268950),(1411,100615448510488),(1412,1121523315976298665),(1414,69521204589670402503540930),(1417,8486331036855090659496),(1419,508966138500808783),(1420,13208413754460270772294),(1421,3394597274164025352214),(1424,111225898279992691517685777),(1427,1121530463808970968),(1428,129206576603275),(1429,13892198475),(1431,38689020824942297481789462),(1432,12618090910408166268998),(1434,7302553858654636807934968194465862),(1435,1053941280395296874),(1438,221207),(1441,128105722544297),(1442,34760011924705551143452694),(1443,1040450275608510671),(1444,1121528814205984976),(1447,136905573990583),(1449,138546787246127),(1450,927840490828922958),(1451,8486430115490425069607),(1455,132502963200105),(1457,9187573055923462774873),(1460,940873120095320660024565923891),(1462,1121529362552316105),(1463,1666466560019808338),(1468,2535581007851665260734022372622370),(1469,9187573052624927908041),(1471,1085496718383251629),(1472,13651153631026661310546),(1473,136903694131257),(1476,118761684885575),(1481,1089989871509602502),(1483,1085494518957662409),(1487,132506990485680),(1488,1049465169229701254),(1489,3357703783266551832602),(1490,1080962878159519856),(1492,136905506881717),(1494,916177787583101432530488442964),(1495,75264635363083714307678375),(1499,1044962122311327951),(1500,133055337078985),(1502,9298244509318241558704),(1505,132503299317935),(1506,136901815623856),(1508,8560329705972183711912),(1512,138554169442397),(1513,9187505488733838868674),(1515,9298280542513911234761),(1516,73148609120704910645952681),(1518,9335174029561080512725),(1519,1139547610493149365),(1520,128104917229737),(1521,13577366650333306880080),(1524,1612416766616059942),(1525,3357667750071486357530),(1530,9187564044322335940742),(1531,921139219441970303187357958226),(1532,13208918209852317950050),(1534,127558852591715),(1535,1139547609419415733),(1537,837768498281513018),(1538,93698245062240867470213175),(1540,8929061902373466046630),(1542,8892380109250009637039),(1543,139100503318704),(1544,1035927981598785670),(1545,1085496716772638891),(1546,133054732320849),(1547,128656753606794),(1550,842273196279382070),(1551,1117024664621293736),(1553,108203104088588605979025455),(1555,76472970630178407433207976),(1559,1053910490579599466),(1560,16643727388),(1564,8855378521515783422091),(1565,873796744135131270),(1566,1040455773166624934),(1569,69823804979453883109982342),(1571,1040450275608486038),(1572,1026919682966675591),(1573,1026938926433222791),(1574,8486470663288824971398),(1576,68915929865480813361356946),(1577,1040432681274695830),(1578,1085492316847087784),(1579,16174669994),(1580,873794544776331398),(1581,125358755668103),(1583,70729134154481968390389898),(1585,1139547057851531384),(1586,102266795933759),(1587,8412526042313250930856),(1588,13825089564),(1589,103366375415984),(1590,56826413423925238221193362),(1591,8412566576908987654312),(1592,100617059385479),(1593,9298244509318241452204),(1595,32342123337931752686698513),(1596,102816082608283),(1597,132502896615590),(1600,16913399937),(1602,8855491099955487432747),(1604,12416573609),(1607,139104395657389),(1611,16643735641),(1615,98967590600794),(1617,6863008549519725232191),(1618,102260823253050),(1619,9187577558973266985127),(1620,11745468586),(1623,136353266999374),(1624,56826413423925238221193367),(1625,100067235586064),(1626,136351924822074),(1627,127005338452103),(1628,878300895263449260),(1629,6936818044362321772691),(1632,96768768532615),(1633,9298280541963685331113),(1635,139100771778736),(1636,1121528814205984944),(1637,103915661418669),(1641,138555109113945),(1643,1121499123834814637),(1644,16913465473),(1645,136901480038566),(1648,7158165463545855164550),(1650,14362288217),(1652,1085495065357705389),(1653,15637799081),(1654,16644751449),(1655,7932973746240219070598),(1656,9298212923638247186507),(1657,117661569327182),(1660,9187564045974489211056),(1661,70428415467721786926940354),(1663,133048558100567),(1667,31133086873890827478229014),(1669,16711983318),(1671,1080977172481056822),(1677,8412539555311223431340),(1680,11812593703),(1681,138552827412569),(1682,8634112172072002207878),(1684,75264635363083714307678358),(1688,960675626661731354803788120098),(1690,8412544060559849750675),(1697,8929075414271926919334),(1702,6789212565475876470904),(1705,9298212957725321977899),(1710,1026940026280861894),(1712,1135039612953878697),(1715,1121528813870317751),(1717,9187582062569740214446),(1718,5111783787408652625982233968566452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577650 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a441882071079 0x2bc063882f0896 0x209c3058041020a 0xcc3da87910062) (w 0x20ba020c03700e6 0x17a4625883d1342 0x1ed441a8031104e 0x37460e81031062)) (q (w 0x209c41687910082 0xcc018803700e6 0x1b4459e8ada806f 0x106305844b07ce) (w 0xedc5dc89731871 0x64c0268a391822 0x307408280c10fb2 0x20d4020807118b6))) (q (q (w 0x17ac2f484b1107a 0x20c42f2884108e6 0xc4413882d006e 0xce01987910066) (w 0x176453a841b1271 0x8c462985ac8083 0x16b4020897e809b 0x8bc00589e50cfa)) (q (w 0x17a020c0530526 0x1d44b1896f11f6 0x1044e7814d00a2 0x8bc1ba804d0192) (w 0x2784029829313ca 0x13601b80330c16 0x2174076899918b1 0xdc0198031108e)))) (q (q (q (w 0x211c4d38105009a 0x211a039c031009a 0x2fc3f380310cb2 0xdc0198073018a) (w 0x176c44a407f809a 0x1c9205bc443089a 0x1b3c26f80470482 0x11dc05b8b05056a)) (q (w 0x2d543de83e7048e 0x223c52e84a3110e 0x17942f582bd112e 0x1fc0a1826d04d6) (w 0x17a44e78893111a 0x1f9c3cc80ef0326 0x1cc05780c5017e 0x13442382ff110a))) (q (q (w 0x182c01880370066 0x1a140a1863e8067 0x5e201bc27504e6 0x8fc6a68a9f0b16) (w 0x9cc6948c530286 0x14c14985c304ea 0x336c2fa8bae808f 0x6cc2f3888f050e)) (q (w 0xbac6b68897057e 0x49c0f48a9f1366 0x11c02982930066 0x7ac3de404d9122) (w 0x225c06488850f32 0x50c5d78b550b76 0x11c02982930066 0x6f426e4073809a))))) (q (q (q (q (w 0x2aac2ec83610a0e 0x31444a38963047e 0xa4c4f285c303da 0x14c66d809510ba) (w 0xbac0e38a7e80ff 0xa4c026807300fe 0x346a026c04700a6 0x179c365835114ba)) (q (w 0xa4c17589b313ca 0x91c6b6407380a6 0x1cc6a18baf0bfa 0x14c14989b305d6) (w 0x35b4064804080e7 0x1060298293029a 0xcdc088805f00e9 0x17e0eb89e9005a))) (q (q (w 0x293c1b0807f93a6 0x2544b1823f0bb2 0xa4c0208cdb1812 0x1fc283404180a6) (w 0x2544b18bdf06c2 0x14c1498cdb1812 0x2ebc2dd833e80ff 0xa4c4f2804100fe)) (q (w 0xcfa020c1ed00a6 0x251c66d8baf0b6a 0x1cc0f681e90082 0x27942e18047009a) (w 0xeda020c0530526 0x6402140479276 0x1060198041009b 0x92420e808d0155)))) (q (q (q (w 0x1ce2dd82d717fe 0x52417585fd194d 0x48c3a4829102d2 0x3204020407f8522) (w 0x1fe02089e300fe 0x10205bc319137d 0x17c28340bf93c6 0x34a45d783610276)) (q (w 0x4fc2dd8bdf17fe 0x324451405f8526 0x107c0fc83e704e6 0x1a2c4dd80e70556) (w 0x32140e486650f96 0x4bc5e2804303b2 0x2e9460482d9153e 0x178445988e300be))) (q (q (w 0x21dc42a82930bc6 0x10401988911902 0xc5a02fc0bf00fe 0x186c02f407f808e) (w 0x12c456640418082 0x2ebc2f083611556 0x16ec5ef8bff1a52 0x336c1b08a0880bf)) (q (w 0x2fe1088ba914d2 0x15a452881cd0769 0x59c0e38211178a 0x277c2ec8503169e) (w 0xa4c66d8275012a 0x5b432b41118082 0x185442d8d531172 0x3140648a2706c6)))))) (q (q (q (q (q (w 0x179c17582bf0c6e 0x4446a68c0903e6 0x9d404a89df02ce 0x1042e1829319b6) (w 0x21ea062c01919b2 0x8fc11881670ad2 0xa4c136820f0422 0xecc28f872a8223)) (q (w 0x59c2de89ed1692 0x4443d882a1090a 0x44614989e50aae 0x8ec12381671625) (w 0x4461498111178a 0x2c4c01581b70cf1 0xf3c29b402b84e6 0x6ec4aa85710bce))) (q (q (w 0xac6a6863b036e 0xa4c4f285c3178a 0xac0f9866e8057 0xae088829313ca) (w 0xac088ccd900a5 0x1040198043018a 0x229a015c04103be 0x9d405780c9168a)) (q (w 0xecc18c86e506c6 0x22dc2b48475076a 0x186463182eb0116 0x4cc02985e11262) (w 0x48c5ec808a818b 0x18643e780c50726 0x4cc10680530bc2 0x2da062c0410056)))) (q (q (q (w 0x2a1c1db88a719da 0x12c02881be816f 0x22dc0738475016e 0x186449888590f9e) (w 0xb6414283cf00ba 0x3140f9854d0c72 0x178c09980530bc2 0x62015c0410056)) (q (w 0xcc021802b0706 0x1144140402b8082 0x247c254805500b2 0x1b844bb874d01fe) (w 0x2a9434886890c96 0x1dd43cc87bd00da 0x143444384731112 0x2f1415f8133112e))) (q (q (w 0x12e0f8838300a6 0x1b2c2f6835118dd 0x4cc42384790096 0xac0f889b3178a) (w 0x12e020838300a6 0x12c09085050515 0xe0c02982930266 0x2174020802b03e2)) (q (w 0x1564d986388097 0xa440298c6719b2 0x7c423c828d0526 0x2de54f8c2680bb) (w 0x26cc4d585ad0481 0x31bc08881f100ba 0x1744d58479016e 0xac02589e103e2))))) (q (q (q (q (w 0x1062f2802b8082 0x10464080330099 0x72c08182bc8097 0x52c33c82d118d6) (w 0xdc0e782710286 0xa4c4f2804b0d0a 0xde01580410222 0x10666d82c304e9)) (q (w 0x17a4015404b8526 0x177c27d8320809b 0x1ec42588d6702ce 0xb4463585eb1356) (w 0x9cc02685910cf2 0x12c16f81cf028e 0xac14989e50266 0x17940884037806e))) (q (q (w 0x1262015c0370056 0x14142b940378892 0x1762608092809b 0x2502049c615123d) (w 0x186c54640b785c2 0x3fe30a8a60818b 0xca09dcc770065 0x185408340b38166)) (q (w 0x4f61c78b0c820f 0xca09fc38f19f5 0x281c01941499a0e 0x54e6b3862e82a3) (w 0x246a007c12d001d 0x1854491412d8c26 0x6f630c82888377 0x1ca0dfc5c50cc1)))) (q (q (q (w 0xc0004073852e 0xe0188a2e8003 0x6a20e3c6171231 0x186c49741a9851e) (w 0x60028000839b 0x10ea002c4f90515 0x186456741df8b1a 0x303c02a8c6683cf)) (q (w 0x79c02181b103e2 0x182c4f1808b097e 0x14c08885e10bca 0xa4c0b740538056) (w 0x55a02ac12300a6 0x14c14985010b62 0x55e1a180528223 0x6c202ac11100a9))) (q (q (w 0x17c5d241118bc2 0x10c54f85e30222 0xa4c01583a500d2 0x182c3c185e500a6) (w 0x2a7c088815680bf 0x17a088c0530526 0xdc202fcc810c36 0x2ffc0d482111556)) (q (w 0x336c01583a50246 0x48e029829304ea 0x31c426e852515b9 0x2f14168815682df) (w 0x28a20f5c05319ae 0x1540d48157153e 0x5fe029829302fe 0x5340ab85e30245))))))) (q (q (q (q (q (q (w 0x643714123953e 0xa4c663805f0353 0x303c663811100a6 0x48a088c0530526) (w 0x5fc02a80530526 0x179402f81a90222 0x44600c834c80ab 0x5ba091c05f00aa)) (q (w 0x12c4e98c3b005a 0xa4c0a68a1f18a6 0x293c4b1416f80a6 0x179c660833f13be) (w 0x5bc02a85c3148a 0x9d404a804b0246 0x5fe029829319b6 0x8fc4b18a210bb1))) (q (q (w 0x1541498d6d0362 0x12c66d812302de 0x317c5e241a980a6 0x29140bf8c490363) (w 0x2fc02582930b86 0x14c091816f0352 0x14c02581b082ff 0x12c0f48cb88097)) (q (w 0x2fc0bf85e719c2 0x336c13a80950352 0x48c0b780530526 0x7a452e8bc48097) (w 0x50c02980bf02ae 0x2fe091816f0096 0x14b43aa8443037d 0x1abc35d801d060e)))) (q (q (q (w 0x764558810f1302 0x1c7412385bd05d6 0xa4c6538055017e 0x12c0a5805302de) (w 0x112c14a401d8246 0x3243218b070d4e 0x9cc05785411a6a 0x179c6b68179024e)) (q (w 0x50c0a5801d0bd6 0xe94091816f0096 0xa4c2e18a450056 0x7602a805f00a6) (w 0x189c1f680e108cd 0x215c42586db00ce 0x1edc3ed88430ede 0x126c01882af0dce))) (q (q (w 0x92c00c85410ac6 0xe402f802b074a 0x12e02a8637003a 0x9d4626858f194d) (w 0xac1d280c904e6 0x7400580530526 0x214c3908850817f 0x179c4258849072e)) (q (w 0x18dc2a085630062 0x15402f804b017e 0x187a025c02b074a 0x2fe3f08d23113a) (w 0x50c15e82e703d5 0x1544d381930226 0x3bc02982930082 0x17a438e410f803a))))) (q (q (q (q (w 0x104653810f1ad6 0x15402982930096 0x2aac11b84dc8097 0x7a4628894712c6) (w 0x9d409189b3046a 0x291401583a519b6 0x5c02982930b86 0x76025801d0026)) (q (w 0x12c00e814d0221 0x15d200ec05f00aa 0x273427d85550f62 0x7409982930616) (w 0x1ca44d5404b80a6 0x742e18a4503e2 0x15602982930082 0x1764025841b02a9))) (q (q (w 0x9cc02a815317ea 0xb7c0a385eb039e 0xa4c2e18a450082 0x10600e80530266) (w 0x2d4a002c1b70009 0x14c015801d0266 0x12c30a80188097 0x12e52e89aa8033)) (q (w 0x7ec60985550ae1 0x2d3c064845b0622 0x90412382730a06 0x74c52e86951786) (w 0x170c522802b074a 0x1b8c0f88a311356 0xa4c09980410032 0x1200cc01d00a6)))) (q (q (q (w 0xaec316400593e2 0x11cc3ce401d8fc2 0x127424d844b1a46 0x1b7c48a402b8842) (w 0x14e02e81d28083 0x185402accf11171 0x187202fcc810706 0xee40dc40c98046)) (q (w 0x4461418730821f 0x1332089c22d09d5 0x6403841238632 0x51e1df88548287) (w 0x88a026c1ef0099 0x14b45f14095812a 0x5361c083048297 0x13220a9cceb0085))) (q (q (w 0x26f43f940298052 0xdaa0aac3e7160a 0x18b43f08c6908ea 0x1ac4a58ac682af) (w 0x114c370899d0f0e 0xee41dd83bd089e 0x1dc42b1862d0eb2 0x1ae3b187670ef6)) (q (w 0x3840d181c3030d 0x1464121802301ca 0x1c344f583ab0fd2 0x1b9c37686bf0db6) (w 0x1e0c2a0852d0916 0xdb423f83a50ee2 0x2cd425183f082df 0x19dc3f4870701c2)))))) (q (q (q (q (q (w 0x112c22986e11256 0xeec1de83a9089e 0x18b455c87590eb6 0x155c035877f0ac6) (w 0xa743bd877102de 0x1d8c1b6847f0c2a 0x5e62bb8bd680d7 0xdb4234806b0edd)) (q (w 0x5ba035c6150a9e 0x1ba0b7c7830152 0x1b9c35f83ab0046 0x2fac24d80e501c2) (w 0xfd4373406f86da 0x27c4d5417f86da 0x112c14f8777030f 0x5fc48a8499009a))) (q (q (w 0x1bc1dc85710a56 0x32cc3b781f10ec6 0x1db4035803105c2 0x1d9c3b8877d0032) (w 0x11fc30a85ef074a 0xe74563404d82de 0x27b4507406b9992 0x358462a406f862e)) (q (w 0x214c251885082df 0x68e0c080b682ff 0x10620d4c37906cd 0x5a64c28cc902d2) (w 0xf41f383ed065d 0x23bc3f484650046 0x6c61b686bf0db6 0x1f820dcc03113ed)))) (q (q (q (w 0xf7444d41c38782 0x12ec25a88ab118a 0x186430a8c2e839f 0x7be005852e83d7) (w 0xa2c0058ba103a9 0x7c40e981b3033a 0xc043ae400b9356 0x22431486b10d92)) (q (w 0x142a0cecad708ca 0x18c2103c4d902e6 0x1664254420987ce 0x33ac4b98c1e8417) (w 0x31c5db8c431472 0xd5c0ef8b96841b 0xc5c5bd87f5062e 0x2f4c3ff8b27138e))) (q (q (w 0x13e44f8847900d6 0x19bc08a898483bf 0x30f40c18c42822b 0xcdc502807e8307) (w 0x64c580859c80ff 0x75e26e81d7005a 0x139435485a90231 0x240c371420f89c6)) (q (w 0xcc0348cb28423 0x14cc34c42138032 0x169c55d879700ae 0x85e30582830b96) (w 0x101413f81130bed 0x2f4c1c086a90f2e 0x2bc22182171046 0x189c31481050876))))) (q (q (q (q (w 0x38418c831d07b6 0xeac23280dd01ca 0x17ac40e836d0fd2 0x1bcc32286ed00ce) (w 0x265437386db0d7e 0x206440782110dd2 0x1ecc3e9880d102e 0x242410988090f1e)) (q (w 0x32cc1e0849b0dd6 0x6430586370066 0x12c452441138bde 0x6740828577018e) (w 0x37407280670632 0x20741b687e90756 0x203437386db0d7e 0xf0424d87b30fa6))) (q (q (w 0x182c31b80331966 0x1c4089881b0bde 0x8442f582130032 0x219c43541138032) (w 0x84c404878f0226 0x18dc65983c10422 0x44e00c80330bde 0x67622580b91635)) (q (w 0x209c42b83e70f26 0x84e23980190062 0x84a115c2e7053d 0x1e4a109c5e70bd6) (w 0xb1c00c882712ea 0x215c01988590b36 0xd8c1d1422f8062 0x12606e804917d6)))) (q (q (q (w 0x12843cb824d0b01 0x2aac08f84d70072 0x41405780c1018e 0x17742218bd30092) (w 0x1c7c651853909be 0x7640f4885507aa 0xafc29582eb1356 0x120c1d285f70be6)) (q (w 0x213c421884d013e 0x215c00c8827108a 0x1e4c089822f08ba 0x1b9c3ab86f30c8a) (w 0xf0424d86e9132a 0xcc01885ef0ede 0x242a01cc60b08e6 0x117c18f862701ca))) (q (q (w 0x17c408c8b7914f2 0x2c8438c81e303ca 0x59c2ec885509be 0xe42cc85a30b42) (w 0x1bcc376864d13d6 0x1dbc3c983c10936 0x213404f80330c16 0x8bc01888571086)) (q (w 0x17ac42885e708e6 0x64018821300e2 0xe42f587da8073 0x17ac3db40398062) (w 0x12aa01cc0390062 0x65c3ee4049818e 0x6401880491822 0x41404d8c4c832f)))))))) (q (q (q (q (q (q (q (w 0x3040068033074a 0xe42628113032e 0xe5c05c8b2e8137 0xf0430580310f26) (w 0xc441384730ede 0x6404d80710646 0xe62f580330072 0x1c843db83c10099)) (q (w 0x1ff442a84f910a2 0x214c019860b09be 0x11cc00c80710072 0x26e04f8031072e) (w 0x2b120cbc1e919d1 0x1b9c428870d17fa 0x2cbc24a87210632 0x26c0cb8855077e))) (q (q (w 0x328c05c8473072e 0x27c14b80710f26 0x209c089860b0532 0xe4429836d0032) (w 0x243204dc0330062 0xbac02682bf0dde 0x182c0f487b70336 0x14b404d81130066)) (q (w 0x65e018803910a6 0x6465182db0e81 0x8be12082ea8427 0x13439689771219) (w 0xefc11781d90486 0x1edc01c88530066 0x44c04d81970426 0xc40cd80310bde)))) (q (q (q (w 0x7c45de89aa832f 0xc42f7819710aa 0x65e04d80390226 0x84e00c84f90015) (w 0x2154296819b0e31 0x26c0cb84df0426 0x211408985ef0066 0x26e018803910a6)) (q (w 0xafc3db8cb50d71 0x26c0cbc03105d6 0xc401c88530a5a 0x25dc0cd890c8427) (w 0x1dbc1e182430e5a 0xe4429821303b2 0x2ca109c0330062 0x1e4c2b6828309be))) (q (q (w 0x7c40cb876f0a56 0x209c089821310aa 0xc404d88590032 0x1dbc4bb899a832f) (w 0x137c2e687450336 0x9e42f781f118e6 0x6ac01e81a48427 0x4ec35c81e303ca)) (q (w 0x66c3b78755121a 0x21343ed81c10f6e 0x8943f888530a5a 0x21540a88c890536) (w 0x182c01989f30426 0x1e4c05c809d04f2 0x216404f8071104e 0x6408980390062))))) (q (q (q (q (w 0x1a8204dc1970136 0x36c03180b1014e 0x401a84f101b2 0x2c407c409d896e) (w 0x401984d101f3 0x54629d81190a72 0x54405380f901ad 0x12dc000809d0232)) (q (w 0x7b40f48b37044a 0x21c43e487810f4a 0x14e401c88390fee 0x14ec38f86f30c8a) (w 0x27ac12181130ac2 0x182c31b849b0dda 0xe942ab854103b2 0x29e2f780190066))) (q (q (w 0x12941f084e30141 0x17642cc85810b06 0x237c34d8a6911ba 0x93413f82830c4a) (w 0x1c7c26f84b705d2 0x158429d86e70eae 0x8943d287f71072 0x1bb44f58243166e)) (q (w 0x76430586370936 0xcc1d285570a82 0xe40f485ef0032 0x237a07cc11303da) (w 0x110c22981198bba 0x90c3d280f9014e 0x126c26f86ed13d6 0x182c0ec82e90e3e)))) (q (q (q (w 0x155c2a086370072 0x29e2f78033074a 0x8a4229809f0231 0xb2c0d240f98886) (w 0xfc04480eb02c6 0x14642b085f90046 0x1fa42328a5b0a2a 0x1c344f589950756)) (q (w 0x1bb437486bf0db6 0x70430580310dce 0x150431b80390226 0x12dc2f783a50aae) (w 0xfe296803306da 0x137c07c80eb8916 0x17bc31b80390066 0x18dc29687188233))) (q (q (w 0x176a0a8c5ef0066 0x2844ca82cb0416 0x79404f86e911be 0x114c22784510e32) (w 0x1e04114890d0e3e 0xe401981510f92 0x46422185ef0c6e 0x126c01f81508143)) (q (w 0x18dc01c860b0f4a 0xcc1d285570a82 0x2d4545403f8bde 0x3ac01941198c3a) (w 0x322075c5ef0c6e 0x2b8c03b808901ca 0x1de019860b17d6 0x13b42d5806712c9)))))) (q (q (q (q (q (w 0x1cec25b84050d52 0x38407981188113 0xd941b780891746 0x58c312862b00ee) (w 0x1d542f982cd0596 0x155c2a0860b0d72 0xfc0508033074a 0x21c43fb8839096e)) (q (w 0x1ba44ca86f30c8a 0x3ac3c087c9121a 0x17bc00c86370072 0x169c1a984f480ef) (w 0x29408380db041e 0x1c1c31288a904f6 0x188430e86270c52 0xd4c5bc4089896e))) (q (q (w 0x119c16580d507c6 0x38453c80a30162 0x1fdc41c803f0142 0x1bcc326864510e2) (w 0x1f2448686e70db6 0x18dc01c80eb0f02 0x28e03b85ef0032 0xcc1b780e517d5)) (q (w 0x28405180888193 0x191443887f71072 0x1dc03385390a76 0x1e0431b890d0de6) (w 0x3ac3e480c9007e 0xe942ab85410072 0x22600c85ef0066 0x14e4044827f0139)))) (q (q (q (w 0x2434379864500ee 0x1fdc43887c90f02 0x18dc01c80eb1072 0x2842f780190066) (w 0x29403d4077807e 0x2c430e86251152 0x1872000c0010f2e 0xbac15f8a7900ce)) (q (w 0x413c827b0c4a 0x14e40f286450c9a 0x32438f86f30a76 0x1f243c0890d162e) (w 0x20e43fb8871117a 0xfc050807702a2 0xe942ab8541014e 0x6431b80390066))) (q (q (w 0x330c11540018bde 0x9e414189ab11be 0x61a01fc1f1117e 0x2e466180710456) (w 0xfc059879711be 0x22fc3c088db03e2 0x3a03bc019117a 0x14d451b8ceb044a)) (q (w 0x62c28c81ff18e6 0x7c423c81d302ee 0x26c01c81130bde 0x12b2007c03306da) (w 0x14d43128a4104f6 0x3c46088a90d72 0x8c06e80e10c3a 0x32403b83ab0fd2))))) (q (q (q (q (w 0x18dc01c81130066 0x1bcc32280010bde 0x1b9c38686db0d7e 0x1e0203bc09b01fe) (w 0x13601c8033009a 0xeac0118a79001d 0x20cc41d88391152 0x1afc386807705c6)) (q (w 0x3fc37986e70c9a 0x18dc01c81130382 0xf0406480010bde 0x3e00c8033009a) (w 0xdb41d58b8908c9 0x141411589aa80ef 0x22fc07c88db11be 0x112c038809f00ee))) (q (q (w 0x1afc019844308a6 0x182c24d86e70db6 0x22a4080407b8032 0x8c29e861d0c4a) (w 0x2fac571869901c2 0x3c181836500b2 0x1bcc32686ed0192 0xf0403d860b0936)) (q (w 0x18dc0008033009a 0x17bc08980390136 0x4340ff87f6801f 0xeac43840598212) (w 0x164007808985de 0x126c37386bf0e1a 0xcc305804d0782 0x3e2f786370072)))) (q (q (q (w 0x1ee43b286230f91 0x9fc06c409d8f5e 0x38400483291482 0xeac3f4802301ba) (w 0x237a004c1170066 0xfc0f880b301e2 0x2441c88bf11b6 0x32401a815b0382)) (q (w 0x1bcc3228031013a 0x126c37386db0d7e 0x182c31b80330782 0x1b9c35f80890032) (w 0x3c1e0849b00f6 0x182c018809d009a 0x18dc01c81130066 0x3e00085ef0136))) (q (q (w 0x9e404f8ce50379 0x8ac07889ab0f56 0x74c0c58c7319d6 0x1e843d3878b03e2) (w 0x26c01c8113001e 0x2bda007c0010bde 0xf4c14d859906ba 0x49c09086850be6)) (q (w 0x15cc639852b073a 0xfe00c85ef0ada 0x85c27b80350011 0xd2c3108a410e0e) (w 0x1ec03380dd01c2 0x1e9c1b6813b0756 0x70443a88db1076 0x3c25b80010226))))))) (q (q (q (q (q (q (w 0x1bcc32286ed0192 0x1bac48486db0d7e 0x126c373870d00b2 0xc404e804d0782) (w 0x26c30585ef0c6e 0x601980390032 0x265400081f1007d 0x1341e0849b0dd2)) (q (w 0xe943058031013a 0x18dc01c81130066 0x3c26f85ef0136 0x260f882ce8003) (w 0x2a2400085ef0081 0x17bc1678cd913b6 0x3e2f78479026a 0xe60e981b305b9))) (q (q (w 0x126c20683b90179 0x26e41068104807f 0x74c5448c0d151e 0x1d9461881c28083) (w 0x2372026c0e700da 0xf6c2bd81d10b2e 0xaa423381770a26 0x15c4020804d047a)) (q (w 0x26542fb85f90a56 0x1b9c37486330db6 0x3364000803f0de6 0x2f201fc5ef0c6e) (w 0xa0c0de40418082 0x21643db8cb50f26 0x2f0c123803f104e 0xe46b0804b18ce)))) (q (q (q (w 0xafc00784790032 0x17bc4d58bbd09be 0x13e466584148073 0x26ac5de80391986) (w 0xe600780190bde 0x42f78615017d 0x18541ac403f8092 0x562026c0010097)) (q (w 0xee40078c89007e 0x13e40e981b50ae2 0xe423c895f0032 0x257c0e9818d15ba) (w 0xe601c800f08f2 0x21643e780e7116d 0x4240868516807f 0x134420380d680b3))) (q (q (w 0x22d400088ea80db 0x1ee01888570bca 0x1d644bb80c50f09 0x11fc4be408980f6) (w 0x24c404487cd013b 0x1444014408991c6 0x15ac0ec84df0d7a 0x235429581390ae2)) (q (w 0x237447584450816 0x17ac2f288a50962 0xf2c1e38cff089e 0x18b437f899511d2) (w 0x1a4c3a787030ac6 0x20f403d88c510f2 0x291c1d287a90032 0x2243c2807b013a))))) (q (q (q (q (w 0x20840cf87cd1042 0x1bd444f40299262 0x4cc47484490ff2 0x23e43e6408980f6) (w 0x2e43d4409d879a 0x22600c883d0112 0x224471809d0f09 0x24c445a802910ae)) (q (w 0x33fc37840899126 0x22d404488eb00f6 0xfc400386b68113 0xf1c1e5862d0806) (w 0x11d43f788f9083e 0x1b8446287cd0f0a 0xfc2003c07b0eb2 0x264431684030402))) (q (q (w 0x23e420f83c70796 0x1f343c280e708ea 0x1b8400c883d118a 0x22d4003807b0eb2) (w 0xa442b88210112 0xe9c47c40079262 0x1c3e684750fde 0x215c41088b51262)) (q (w 0x112421740078052 0x7c40ea40298646 0x3e0f8800e8113 0x1c3c281f10a51) (w 0xedc0288c16813b 0x158c23a87cc8143 0x1ee45a893100f6 0x1ea051c4f90e35)))) (q (q (q (w 0x25640ea40a5982a 0xf3447180a78ae6 0x27400c80a50f0a 0x1e003807b0772) (w 0x1e7203dc1f1014d 0x1a04ec7ad0002 0x1a5c63940a58bd2 0x29e00c81f1177a)) (q (w 0xeaa059c5e7000d 0x11c44ce40bd89fe 0x178400340d588de 0x1eac09987a681b3) (w 0x18543d686190c36 0x39630d883a81b7 0x22ca075c2970491 0x251443340f38c36))) (q (q (w 0x127207cc83b1166 0x113445b41018c32 0x10bc21883e70f3a 0x1c9c0438498820f) (w 0x4cc30d8c84821b 0x7aa089c6e30b8e 0x18546a941178c36 0x2842089c1c10226)) (q (w 0x4c409b820503fa 0x466305826304be 0x3202098c615100d 0x236209ac1130bca) (w 0x1854440413b8c2a 0x185446641518266 0x1c1c113864e82c7 0x128c132816501ee)))))) (q (q (q (q (q (w 0x143c46c81391846 0x182c00384b10232 0x5ec08481c10032 0x58c2e18557022e) (w 0x12c207bc1350266 0x336400c850f0bd2 0x46630a87888213 0x13ba0b2c2d10261)) (q (w 0x5ee00c89c90c2a 0x61e08985e519b1 0x44a0c6c0690635 0x32c408241978bd2) (w 0xae415882eb052e 0x61c08981770032 0x59616981648337 0x3da0cfc18d0231))) (q (q (w 0x1b5c36986831256 0x22e42f48007160a 0x36c05c81510226 0x4cc2108d2302f6) (w 0x3de30a8135030e 0x1a0c0d2ca4104c9 0x176426f8c230e0a 0xba40f98131047e)) (q (w 0xae40fc81330c16 0x44c0cd85e9000e 0x61c099813b0272 0x5ee08b813502f6) (w 0x3bc4c083730319 0xaf42f480ed0206 0x6407b80710232 0x4cc30a811302ee)))) (q (q (q (w 0x5ea07bc135030e 0x5ee09a819b03ea 0x44c0b281971279 0x65e0c381350266) (w 0x65c07b810902f5 0x4d408981870266 0x240461140f78382 0x18544204109816e)) (q (w 0x283408441138032 0x5ee05c80da826b 0x165422041878226 0x133418c818700e2) (w 0x4d40038a6909be 0x25e437f8265015e 0x44c05b81390cce 0xa5c11f81670276))) (q (q (w 0x643058cd90262 0x7cc0fa81d903f2 0x290406e80fa832f 0x9fc02b807d0926) (w 0x2c405a80cf019a 0x21f446488010f9e 0x97430c80db130e 0x19ac32489790c7a)) (q (w 0x182c0e486650cce 0x6409989c903b2 0x2540564057844a 0x642f0807d8446) (w 0x2d630588fe815b 0x45c0cb85e50159 0x33664080ad81ee 0x17842f281750439))))) (q (q (q (q (w 0x33405681c10032 0x642f2821c815b 0x2b417585e10472 0xdfc009896c819b) (w 0x1c02383b70bd2 0x137c2668c230632 0x97433f892b0032 0x9e40fc860b0272)) (q (w 0x2f4c526896c8027 0x1c2d985d70bd2 0x146428b83630946 0x15bc2b6806f0a56) (w 0x97433f87130026 0x64305813b0272 0xa6409881290226 0xc6c640867d0472))) (q (q (w 0x45c66c811900d2 0x7e405682eb04f2 0x143a009c0cd01ee 0x70400c80130626) (w 0x4e0668cd91902 0x216a037c61910b1 0x178410e40ad8c2a 0x6464080cd85aa)) (q (w 0x6406640cf8476 0x182c0d240cd8476 0x35840db813081f7 0x26b407d419799b2) (w 0xe640568099054e 0x44c15f81f90032 0x65c09d81390562 0x8ec06780cd0226)))) (q (q (q (w 0x330a009c0f70026 0x176a04cccd903ea 0x20a066c589131e 0x3364034831b0cfa) (w 0x16d42d98131019f 0x1b2c00980cd0b2e 0x2ef428189e5098a 0x20c09e40cd99b2)) (q (w 0x16242e781311396 0x336428185b50b66 0x33c08c40838842 0x1244f68a3481f7) (w 0xfdc07d8131033e 0x165c21a841305f6 0x2ef406680830bb6 0x1b2c66c801313ca))) (q (q (w 0xb9c04c8165098a 0x2ef2041c11905ca 0x1a3c4958c2309be 0x20c0038203054e) (w 0xafc08b80f705ce 0x2640b280ad0226 0x13e412081968107 0x20e66c80830276)) (q (w 0x13e42878a690961 0x357402f40cd8032 0x4ac2ec85dd0b7a 0x199c37f84cf0632) (w 0x1c251851b0272 0x1994387811714d2 0x704066813b016e 0x336414b82eb03b2))))))))) (q (q (q (q (q (q (q (q (w 0x17e07b81130106 0x165c20980910155 0x1c2da8ba901d6 0x4ec02f84df0212) (w 0xbac0ec80cd0d96 0x4c07b81c1052e 0x20c0898cd9022e 0x2e434e826280bf)) (q (w 0xf6c07d83f300e2 0x4c00c860b0b2e 0x1482009c1f30226 0x19403080b10216) (w 0x1a0c131825d0123 0x42461181dd0e0a 0x174406d8013000e 0xbac08c815104f2))) (q (q (w 0x4c409c81a103e6 0x13e428286cb0276 0x3dc30584df097e 0x44c0b18cd9022e) (w 0x145a066c05f0106 0x24207dc11713f2 0x2dc131825d03ba 0x3ec38b866d0d06)) (q (w 0x4640a8827901b6 0x7cc09c84a305d6 0x143c098813b0342 0x182c2bb84b1127a) (w 0x45c07b81c10032 0x20c66c811302c6 0x33a048c0cd00be 0x9e406d80130b66)))) (q (q (q (w 0x4a40f982eb0232 0x4e404c86cb0262 0x20c0898cd9098a 0x4e048800700be) (w 0xc6418b8b63085d 0x98c09784db157e 0x1c4405c86831316 0x3ec13c80db0e2e)) (q (w 0x128403582eb00e2 0x5bc0ef84790ae6 0x4c09d850f13e2 0x643058091000e) (w 0x44c66c80f70382 0x4e066805f0106 0x17b202fc6150fa1 0x12fc045406b8aee))) (q (q (w 0x190450e82a68107 0x186443f40918406 0x33627e808a8133 0x1a3c2b687131539) (w 0xafc04882a709be 0x128c101800305d6 0x45c06c81f50aae 0x232443e80191392)) (q (w 0x179403740038266 0x276453380030123 0x3dc00c8619019a 0x29b2001c0130266) (w 0xe0c045850906b6 0x33600981330006 0x11d40738ced137d 0x1c409988b70f9e))))) (q (q (q (q (w 0xcec52483190032 0x20c0c185e1000e 0x16fc14d40cf8032 0x27b42b282eb0c0e) (w 0x6404580cf0ad2 0x4cc63180830132 0x1bc06685e10962 0x4c09981c10bca)) (q (w 0x822001c0030706 0x36c67680b90506 0x20e00c80711392 0x33616c82d70b71) (w 0x2d2001c6190005 0xbac2dc81d900ae 0x23243848279191e 0x276409c861910fa))) (q (q (w 0x3dc0e080491886 0x3341c181170aae 0x4cc4e48203053a 0x15dc25880190026) (w 0x20c0aa87ce80af 0x36c03880b919da 0x15c30680191392 0x4c099800308da)) (q (w 0x20e2f0801280af 0x20c00380570121 0xa02bc0130266 0xbaa041c0130bfe) (w 0x20c56181730c06 0x4c001805703ea 0xe009813303ce 0x4e0fa8b430115)))) (q (q (q (w 0x1f2a02bc61b10a9 0x186c5d240838c36 0x9e42cc81348123 0xbc42ac87090e2a) (w 0x12dc387851b0a2e 0x2dc25181090cca 0x186c46940b58b86 0x3ee36c84d8819f)) (q (w 0x3ca084c61b1121 0x15c041810b81ce 0x125a09ac0030bca 0x60c2a0861b128a) (w 0x176c2218b3100e2 0x12c400380f305d2 0x640e085a50bc2 0xeac08441558006))) (q (q (w 0xe3403881830a82 0x1694258800701e6 0xc640aa85990032 0x1ccc0e4812f09ba) (w 0x19a436086d512ee 0xaac34786910d1a 0x80c05a80cf026a 0x76407b860b00ae)) (q (w 0xc2f084b1000e 0x2512084c1c10bca 0x2f242ea88f70c36 0x12040578139019e) (w 0x1a3437089790fc6 0x20c08582ab0d22 0x1c258820301e6 0x3dc0e080190bc2)))))) (q (q (q (q (q (w 0x3ce001829904f2 0x19ec345810b0555 0x36405c82030fc6 0x15c07980710106) (w 0xbac13c80db0bca 0xc07b80190212 0xc00c80e5022e 0xc00c80e481e7)) (q (w 0x2c40308a368213 0x16040ed827b003e 0x16640e4848104ca 0x140426c85d9025e) (w 0x56c10180f70c16 0x9ec0d6401f8532 0x1c2428d851703b6 0x7c06784a3016a))) (q (q (w 0x1fec46088750f06 0x45c2e1800301ee 0x1ccc06d861b02b6 0x1a34334871312f2) (w 0x24410182a70d1e 0x178400384b100ae 0xafc2f7800301ee 0x3cc16a82d705b2)) (q (w 0x320400189e30212 0x2f5c18b40038006 0x7e0998ba9126e 0x22e2030c2970121) (w 0x1c45a280b18c2a 0x18dc1b183190662 0x19f41d983b5062e 0x4cc00c80690706)))) (q (q (q (w 0x16f400185470986 0x220a05ac5b5000e 0xeb409e40f38c2a 0x105c17581b3095e) (w 0x15c42b683170ba2 0x7cc2a48b9f1992 0x2f4c49a801f0262 0x130c09980f30006)) (q (w 0x22e40b683e881ef 0xbac05682bf0c2a 0x16cc0f98463000e 0x141400f83170262) (w 0x3cc08985030ba2 0x1c426185990266 0x2dfa084c01901ee 0x219c45c413583e6))) (q (q (w 0xa6414b813082ab 0x42409a85dd02b7 0x4c2084c1330006 0x2e45548119016a) (w 0xa2c06d89cd03ea 0x106c2e7845b026a 0x3dc03881090ba6 0x3cc08980030032)) (q (w 0xc2c22d40b58266 0x191a07bc0b50622 0xf4433f831b1256 0x182c056820304ca) (w 0x151c18884c301e6 0x640388003016a 0x17ac09981130272 0x4ec00185dd09be))))) (q (q (q (q (w 0x64038818714ca 0x1c07b813302b6 0xf3c0c640f78b6a 0x2d42a381098ad6) (w 0x5be09981190006 0xc64101893f0999 0x4e42f58b93015a 0x137c2e784f90276)) (q (w 0x44c001860b02de 0x16d400380b50622 0x5be099813101ee 0xf6c2668a1b0b05) (w 0x1c5c9843d0632 0x5cc10180ac82e7 0x13e409d81390bd6 0x44c00184df0b9e))) (q (q (w 0x2d418885990266 0x5bc0578109000e 0x4c42da811901ee 0xc05a85470266) (w 0x49c2f385c081ef 0x2b0a084c3110266 0x151c08480f70a0a 0x176205ac003016a)) (q (w 0x3de09980b502b6 0x99410185eb0159 0x182c58286d70d06 0x59c09d81390006) (w 0x4cc08980b502b6 0x179c00141098886 0x1c08480b082df 0xa92084c13302de)))) (q (q (q (w 0xc7402f863701ce 0x1b840588163064e 0x182c10182650d02 0xe0a0b7c1130272) (w 0x23d418c816f0352 0x99433f892b099a 0x182c2f580ad0406 0x59c09d813901e6)) (q (w 0x3dc25f84df0226 0xc05a813302b6 0x1c45e984570166 0x3cc00180190212) (w 0x42607b84bf0266 0xe8a0b3c0690231 0xde41e78a3300b6 0x151c24181670706))) (q (q (w 0x42405781330006 0x2f4c0bd807080b7 0x44c00c810900b6 0x3dc25f813301e6) (w 0x2d4099815b0bb6 0x1c430280da80b7 0x176c0588bd301ce 0x642f380070406)) (q (w 0x4e409480b501e6 0x118c05681130276 0xe54099805f057e 0x332417581b3095e) (w 0x7cc00185490ae2 0xf9c24440b580b6 0x1a0436a80b101ef 0x2b42f380070902))))))) (q (q (q (q (q (q (w 0x4ec09c80db0bd6 0x44c2a481f31992 0x9e4099805b0006 0x292c08e4109816a) (w 0x10fc21d80970092 0x2e4a0b3c00301e6 0x424038816703f6 0x19fc49584cd0632)) (q (w 0x179c05680070902 0x2d413c85d50bd6 0x15c426f813b0272 0x7cc2a481351992) (w 0x64099811300b6 0xa64030405b8006 0x16c2f18c8080c3 0x178c001405b8006))) (q (q (w 0x7ea001c05b19b2 0x181c1cd83170082 0x178c4d58019048a 0x2e7c284857108f2) (w 0x7c404c80130ada 0x182c001804313c6 0x26ac00c80130536 0x182c001804313c6)) (q (w 0xe0c389891c8027 0x28ec24083b50cfe 0x1c2b2860d025e 0x1784045806f03aa) (w 0x9e400c89c90bca 0x14ac0f885e3022e 0xc02180131356 0x10a009c9e30c16)))) (q (q (q (w 0x10630580031952 0xaac34689791809 0x9e40f480830216 0x182c0018043153e) (w 0x4c09980e50406 0x5dc2f080070032 0x4c09980570082 0x107404780aa8083)) (q (w 0x4c2dd80eb00e6 0x2442f080e300fa 0x10c3a080190082 0x4c099860b0006) (w 0x182c51240138bca 0x16e17380128083 0x278c03ecbe10115 0x182c001804300b6))) (q (q (w 0x1762047c013019a 0x1ccc2c0859917c2 0x33c25182030d1a 0x298c08b84b11612) (w 0xafc2f185e1000e 0x18430580030086 0xb6404781330122 0x42c02d801305ae)) (q (w 0x16e04781330106 0x644e4813301c9 0x4cc02b405b80b6 0x1bc00982d500b6) (w 0x4e00982d500b6 0x7c4640405799b2 0x182c001804300b7 0x4c64040618026))))) (q (q (q (q (w 0x10c03081d280df 0x4c2041c60b0006 0xbac2ed8935048e 0x7c402b801302b6) (w 0x182c001804300de 0x1066908040811f 0x20c009841102c9 0x182c001804303e2)) (q (w 0x6cc047409180ae 0x2a44184408f8106 0x4c0ad801918f6 0x26ac14b805d1992) (w 0x7c4041808f0e82 0x1bc30580030086 0xda4036409980ae 0x1b3436d848908d2))) (q (q (w 0x125c37986e70c8a 0x2640388d230172 0x2c431b8039100a 0x15b405681170772) (w 0x6840c5818f0ae2 0x9e414b815b00ba 0x46404789ab0e82 0x58c08980db00be)) (q (w 0x6403781f102a2 0x4c30580030086 0x26aa02ec08300ae 0x10c0d981b519f2) (w 0x20c02b860b0006 0x179c005406d80ba 0x56c17584f30122 0x10c00c80f300da)))) (q (q (q (w 0x15c009860b0006 0x18603080131902 0x77c2f4815b0015 0x3cc2f381f100da) (w 0x10c00c80611902 0x15c009860b0006 0xd418e835480c3 0x464033890b157a)) (q (w 0xee407383e10706 0x29e44a887f31312 0x17c31b85710162 0x4ec00588f50a8e) (w 0x1406d813109be 0x645e9893d0516 0x54423c805d0886 0x24ac31980f302c6))) (q (q (w 0x1a44370864b0d1e 0x1840038203054e 0xafc04181770226 0x56c1758091015a) (w 0x182c001804300da 0x102005c0570026 0x2c03880db0172 0xbac15f8091015a)) (q (w 0x64036815b0226 0x4c30580030086 0x1c041817700ae 0x10c02d806f00c2) (w 0xe009860b0006 0x445b400b8c1e 0x1d345b4401391da 0xc29f84b30dee)))))) (q (q (q (q (q (w 0x10604d885a806b 0x2d5a02bc03118ca 0x177202dc67100d2 0x16c446805d97d2) (w 0x1bfc1e38a6507be 0x110c22784510896 0xcc0dd8693113a 0x1dd403287991112)) (q (w 0x643de88970006 0x1dfa02fc133052e 0xea4532805b00ba 0x1a4c44e84430dfe) (w 0x2d4c65987650376 0x640e0805f00d2 0x5d40018133052e 0x32bc0ab405f8382))) (q (q (w 0x55a030c0030066 0x1a4659876308a6 0xc0af81c100c2 0x1a02fc05f0032) (w 0x15dc25840618b2e 0x1a62bb821e80cb 0x1262036c0030939 0xc2e6406f8006)) (q (w 0x23e00185c88107 0xffa048c3f3000d 0xc2b040998aee 0x2ae001855e8137) (w 0x1a056c0030935 0xc56440b18b66 0x336001862c816b 0x1ce2067c00315c5)))) (q (q (q (w 0xc59740db8006 0x3ae2bb8b9281cb 0x1a4a079c0030a7d 0xc3a741098006) (w 0x44e00187588217 0x1da208bc0030eb5 0xc37d41198006 0x4d600185508263)) (q (w 0x2db209dc0030aa5 0xc3f041518aee 0x57e2bb81be82b7 0x231a0b1c003103d) (w 0xc2b141658006 0x5be2bb855a82cf 0x11720b9c5770afd 0xc28941758aee))) (q (q (w 0x61e00188f282f7 0x1af20c6c00311f1 0xc511418f8006 0x66e001838a832f) (w 0x1b420cfc0030d69 0xc48941a18006 0x6a62bb878c834b 0x23c20d5c003122d)) (q (w 0xc20641ad8aee 0x6d600189208367 0xdca0dbc003098d 0xc2c941bd8aee) (w 0x72600186f6837f 0x24f20e8c455000d 0xc4b441db8aee 0x77e00189c483bb))))) (q (q (q (q (w 0x1a0f1c57707f1 0x15dc35241e59752 0x7a6001865c83cf 0x7ae00185771345) (w 0x1a0fac0030f35 0xc4a1400794d2 0x7f6001848e83f7 0x227a01bc003006d)) (q (w 0xc01541ff8006 0x806001855c8057 0x1f5205fc003017d 0xc00e42058aee) (w 0x826001898c803b 0x1ab20abc00302ad 0x15dc04a420b8006 0x8360018990812b))) (q (q (w 0x73a107c0030c21 0xc0e141cf8aee 0x84e0018a808387 0x43205ec0030179) (w 0x144d540038006 0x1eea002c13303e2 0x31c00689b7005e 0x7c423c80c2801b)) (q (w 0x4844fd40c38bd6 0x262f58008821b 0x7c423c8a0b12bd 0x3cc37381a4842f) (w 0x2410b86371512 0x17ac06189ab013e 0x262f281f113b6 0x30e41880011081)))) (q (q (q (w 0x19f408281ef19dd 0x44c04217801a 0x14bc10ec0c1124a 0x85c31b820b020a) (w 0x17940048019001a 0x98414180128417 0xb9c09782bd03f2 0x5c0c989db03ae)) (q (w 0x1a0c0828a41043a 0x30c04e81b30de6 0x82c0d68019001a 0x29400485eb00ca) (w 0x150431b81670bca 0x294032820b035a 0x4e2f280090bd6 0x90a0c9c63702cd))) (q (q (w 0x445984e91306 0x9fc13d8d30835b 0xe044ce87970402 0x110c5e983e10c3a) (w 0xeac23280e11482 0x150c033806300ee 0x1f4444088b900aa 0x2014466878911ce)) (q (w 0x30c01981ad1106 0x191404f89e5013a 0x1b9c36d86bf0de6 0x1ba44ca86ed13d6) (w 0x17ac00c8193015a 0x179400985410c6e 0x447040558012 0x64c02a80779162)))))))) (q (q (q (q (w 0x242f285410bd6 0x64e079874c80ab 0x258202ac0550149 0x3164502807f13d2) (w 0x131419a8175066e 0x29410b80c100ca 0x4c02a867d020a 0x6400680090bca)) (q (w 0x277408940098bd6 0x2602009c00108ee 0x9bc06e80130bca 0x1f9c2f586bb134a) (w 0x3b400680ef0432 0x26ec08540098012 0xb240bd82a8801b 0xec202ac0e708ee))) (q (q (w 0x128c515407f92ae 0x78c09e417b822e 0x26140e580a2835b 0x6ce4bb81b283c7) (w 0x209402180011029 0xc4020884a83f3 0x80621f81428083 0xbaa105c2830f39)) (q (w 0xafc28584d902e2 0x22c4032816113fe 0xc42f1800b0c66 0x212c06c88310406) (w 0x36a10bc12f0bca 0x22dc41882030416 0x1794425803101b2 0x876057801901b7)))) (q (q (q (w 0x109c2c28a1901b5 0xc6421f81430846 0x128c0e38b190886 0x22c40328207115e) (w 0x285c08b892b1166 0x178c06c88b70216 0x8742f2884b0062 0x1384320420784f2)) (q (w 0x88e00c8830843f 0x9e4103812f0902 0xc406c800b0d06 0x1202103c5e51096) (w 0x64418820b8416 0x22dc0058683025e 0x1794425803101b2 0x2c341820a844f))) (q (q (w 0x9d44188031116e 0x364103821d044e 0x802105c5e51096 0x161422184250632) (w 0x36425181c71632 0x2f8410b86e2838f 0x22bc28584d902e2 0x80c1058255038e)) (q (w 0x89c13a883101b6 0x24ac50b821d040e 0x19445b81170216 0x178c45988b101b2) (w 0x36e2f2884b0062 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8389353535),(1,23623245912),(2,1121528813870055599),(3,136904768397426),(4,14429937839),(5,3539006),(6,2842686),(7,8892384588656890847323),(9,4612167953620597448730),(10,1026919682631073931),(12,183),(14,138552290246718),(15,75264524628593670117408949),(19,846849518089030855946956030024),(20,12618117938602933084182),(21,193530958635088),(24,516155),(25,639039),(26,309519769833269760531089547290),(27,193522167414871),(28,616566985978876820285555712091),(29,132506923262127),(31,136351925075995),(32,16912957503),(33,11677450286),(34,262473514573408822846990909467),(35,13893214406),(36,14429929607),(37,68725584298046),(38,8389353552),(41,1067452079545901224),(42,940939013525403961419945697309),(43,138550948839487),(44,199018853261347),(45,1035941176207073319),(46,108208048306936699987476518),(47,113261845815343),(48,1099002567986659442),(50,15705333875),(52,819754100241612915),(53,138554170097779),(54,23623041104),(55,23623073880),(56,14362787926),(57,1139547607070556311),(58,114363102224523),(59,138554169442367),(61,1085481873298604207),(62,1139543208688476329),(63,37782326473739374294351901),(65,1693419987324829752),(67,761872),(68,16174669990),(69,16980517096),(71,1693419988130267192),(72,118211795902578),(73,193522435817501),(74,837769598262763635),(76,117661905338483),(77,1657386792527724592),(78,16911949848),(79,14429921343),(80,128656753606827),(81,76171514199766513923522731),(82,1532018),(83,9298276038364058419375),(84,4169446095851568455709),(85,1657386792527921200),(86,23623073872),(88,136905641074802),(89,1925234),(90,396364601333694486),(91,11142297321521979711530),(94,3948013103325702045758),(95,138552827052094),(97,138550679429174),(98,193521630543889),(100,409871550783922187),(102,6174736446),(103,396360752975921222),(104,2434136767347830231678982132613144),(106,14315123812294747291714),(108,2072690),(109,139104865878106),(113,139104932790453),(114,3394597274163891191830),(117,972895731240714355),(120,9187505472238546968744),(121,3383358),(123,12618090910408098897945),(124,72542264309696116397047833),(125,8560329705972183736494),(126,75264524556531677361733805),(127,193522435842136),(128,193522167382096),(131,12618689902352678830102),(132,3440702),(133,3407934),(134,9298244509315087335593),(135,1121528813869965393),(136,4464621029225755238425),(137,3506238),(138,75264524642111064458494120),(139,3473470),(140,3948017612972844769342),(141,873791246241448070),(142,873793445264703622),(143,873797843311214726),(145,1612398074985766950),(150,4612208498113751253054),(152,940939013525403965817992208413),(153,16980582641),(154,34760417753075723381891134),(157,3383355),(158,8486475169637500305608),(159,8597218685024632193230),(160,10847144907794660253702),(161,1753174),(163,1080966170586767418),(164,3800425643785501270038),(165,13577366650333239771216),(166,14795212040019890470978),(168,1121514518608420979),(169,128104446541870),(170,623959260743405228006614425625),(171,13825146942),(172,1035927981128999046),(173,5906235454),(175,623997044287575771271648575603),(176,11585037196439035723823),(177,4243233078742872473638),(178,522480785270915134),(179,6174670910),(180,75264524664630714949877934),(182,138546787082267),(183,1135043460908097651),(185,76171477031524700146016371),(186,1135044010798555251),(188,9298280541962477576307),(189,4243237584543737692202),(191,8634112156672665083962),(193,69823878815974173573562542),(195,481918149437308975),(196,8855486620552029077654),(198,50033148256285),(199,279249568330498086),(201,3121214),(203,206716307021912),(204,297137347494756763937762803746),(205,517249969260297448407461202620828797698114),(206,3394592767814343778329),(207,32989308600346),(208,4243165518152600313878),(209,91277847448039477437923375),(210,193530691174492),(212,7160314586831095262538859002134591),(213,517946946456313882),(214,69521204589671502015168627),(215,131955757547609),(216,562165579976300144974562315531499812175906),(217,235862157623502),(218,544992735422562360),(219,14020088505352482938909),(220,139103656788031),(221,68725382823965),(222,968387729405567091),(223,136345616597054),(225,48383813730321),(226,4161151015),(228,414381199000584218),(230,62128313196606),(231,203424013377637),(232,118761685409906),(235,571996610059586273063894040727),(237,136905372278899),(238,193520154042445),(239,4243165518152533000218),(240,12322934006825852985414),(241,623997044324487282064853688491),(242,136903694655602),(243,1135041810433212531),(244,517946396431958042),(245,6862706757211225800759),(247,1035930730847658123),(250,4243161012353412309014),(252,16912859182),(253,481939041164967978),(254,32342566113845914806902846),(255,396364600662540310),(258,119311172780147),(260,522480784197009458),(262,481917599077490714),(263,4464634531777159290905),(264,102266796621887),(265,50033148280861),(266,5973401616),(268,932341339932147846),(269,837769598330101906),(271,108203325485551235583762470),(272,846820507706404471017958989846),(273,737334),(276,128657222615129),(277,1026924631440089256),(307,126450682781723),(308,1080981572138246225),(311,102814740168732),(335,8412566580757278351528),(339,1414163272303001642),(347,103367400792108542871592982),(354,1135007167561580598),(359,76171219020335034714685615),(380,13960339651),(382,8560329705974331457736),(386,14794739153262386675778),(405,9150670554525783621741),(413,127007553347719),(415,125356406612143),(416,1035941177416278150),(443,14429667463),(447,128656552321162),(450,1630361895557636173),(452,118203473354823),(459,117660227149882),(464,9187577558973267247304),(469,12322906976431257542726),(472,11585118278274758623261),(482,76171514199740671709274281),(484,16106790940),(491,623996742093032377854448730280),(503,12470404365078758055954),(509,117661972979858),(510,12483010618),(519,8892389103801457828006),(524,75264524642109965081100456),(533,465522895143708307142464802077541291606022),(534,1540279456911474710),(537,927821796849270831),(562,1558296054712647754),(564,1558295503815794717),(565,12765664862996902658067),(572,16175112368),(576,11437499272096421175334),(579,117659959246987),(580,1540278906819895321),(581,193521630543951),(591,136905573990589),(617,118761685901447),(618,1585335795895197713),(627,75264524642109967430238414),(633,9187564043225508806832),(643,1080992019110232232),(644,1117020816129196200),(645,9150666051479267508390),(647,623997044324487282064853745838),(672,16107814993),(673,104581381609634144050708506),(674,80273610948701),(691,131955220496465),(718,8523413693231168536710),(719,113255738122257),(727,13724936103172250435636),(738,16711983320),(765,136904768684201),(768,13872496542763753201720),(782,14351864145614343323654),(783,14362026012),(786,14315123789751604543522),(787,14942159955973048975366),(793,3547451),(794,8633913992795529773191),(795,2064477),(800,13208386729564038815782),(802,3547417),(810,277331515939597768003812868140),(813,3186983),(815,14905428604010761609222),(822,3547439),(823,1026919682631073959),(824,1035927973007777808),(826,544999332492476472),(830,1695939),(833,3547447),(835,8855473083357954695207),(837,3416379),(842,1026919682631098536),(847,3187015),(851,1035908187906162790),(857,80273610948636),(859,262473514573395310948597170186),(861,1053922586415644778),(863,3383631),(864,3481935),(865,3514703),(866,3187027),(869,15705358563),(870,3383639),(874,3514711),(877,3383643),(878,13761568335255637671942),(880,3514715),(881,12483674158),(888,68725584363582),(894,1540278906014588953),(895,3449191),(896,117659959222411),(901,1053955572905328703),(903,3416427),(905,3481963),(917,9298244509318241714379),(919,4612231017210124419128),(921,3449203),(929,68725651472446),(936,1135039612953682121),(939,3383667),(942,827042477460455760500823244872),(953,2454431560583041301546289728946210),(975,8633913996085943459883),(1004,819735405792378934),(1006,837749804301860922),(1009,11437499272096421175318),(1011,927821796849270862),(1012,12765628834750780792858),(1013,963869287847886934),(1025,4612194984016132833342),(1027,1135006073687965820),(1075,34760011924705551545983001),(1102,68724845953053),(1147,104580053358461655569883162),(1154,136354877718617),(1155,136355548889177),(1156,3449209),(1160,1657386792527921231),(1170,118207634554970),(1171,131956831207505),(1173,3481959),(1178,136905372663977),(1179,136903694917813),(1186,16107044957),(1188,1035926881885814886),(1190,13960339527),(1191,9298244509318241714383),(1193,1035930177266040893),(1199,9187505471139035340972),(1205,72846451628423431014703272),(1208,9187564045425672847533),(1211,3514721),(1213,2892123),(1216,1134987379708313724),(1219,136343267500048),(1221,3449175),(1225,2892119),(1226,3416445),(1230,14315123807345938333762),(1231,111834271913060480337002546),(1234,102814740168794),(1235,12550586507),(1237,132503769120943),(1239,1040455772629491847),(1242,8523238031402606968895),(1243,102816082608278),(1245,3416411),(1248,11812593707),(1253,14497112150),(1255,127005875364010),(1256,12765664862997775466522),(1269,3481969),(1270,8892357580805304344770),(1271,16107872465),(1272,136905372786883),(1273,136351858475181),(1274,11745411121),(1279,1035927975893524519),(1280,75264524642109967228846280),(1281,13087326224),(1282,125908511481958),(1289,9335174030110903435433),(1291,3416435),(1302,132502963167313),(1304,1135039609732268201),(1311,14429667475),(1313,13208332681418425950255),(1314,15369437304),(1321,1932092074401251350),(1323,129205167063215),(1324,13651108582383788974135),(1326,12685009069),(1335,921139219441970303187357696050),(1339,136901815607472),(1345,14020088508102268911676),(1352,118761685573767),(1359,139100570378413),(1372,562999986703908926),(1373,84629271881429188815798289),(1376,119305400967230),(1377,132506990739625),(1378,13356005721448725102666),(1381,2028466291749516060052333485178886),(1410,12618090910408166268950),(1412,1121523315976298665),(1420,13208413754460270772294),(1428,129206576603275),(1429,13892198475),(1432,12618090910408166268998),(1438,221207),(1443,1040450275608510671),(1444,1121528814205984976),(1455,132502963200105),(1463,1666466560019808338),(1472,13651153631026661310546),(1473,136903694131257),(1476,118761684885575),(1488,1049465169229701254),(1494,916177787583101432530488442964),(1508,8560329705972183711912),(1512,138554169442397),(1513,9187505488733838868674),(1518,9335174029561080512725),(1531,921139219441970303187357958226),(1532,13208918209852317950050),(1537,837768498281513018),(1547,128656753606794),(1553,108203104088588605979025455),(1559,1053910490579599466),(1560,16643727388),(1565,873796744135131270),(1569,69823804979453883109982342),(1571,1040450275608486038),(1579,16174669994),(1586,102266795933759),(1590,56826413423925238221193362),(1593,9298244509318241452204),(1596,102816082608283),(1604,12416573609),(1607,139104395657389),(1611,16643735641),(1615,98967590600794),(1617,6863008549519725232191),(1618,102260823253050),(1623,136353266999374),(1624,56826413423925238221193367),(1626,136351924822074),(1627,127005338452103),(1629,6936818044362321772691),(1632,96768768532615),(1633,9298280541963685331113),(1641,138555109113945),(1653,15637799081),(1654,16644751449),(1657,117661569327182),(1669,16711983318),(1671,1080977172481056822),(1680,11812593703),(1681,138552827412569),(1682,8634112172072002207878),(1712,1135039612953878697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577650 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x27d20b8cb3d0419 0x212c0188043025e 0x1b742d741c78bca 0x16142028233010a) (w 0x6ac28881850b02 0x71c0558b3d03d2 0x9426c84df02e2 0x17bc240825f025e)) (q (w 0x22c43f6886300ca 0x80c06d85c31166 0x45c4f5800b0d06 0x178c06c810b142e) (w 0x962f2884b0062 0x161453780850db9 0x26c0cc80aa838f 0x2ec36283ee8137))) (q (q (w 0x71c20280850e6a 0x14442c0858514de 0x6140be822d0136 0x27ac10181e90356) (w 0xc40858a17022e 0x89454f8c9e8137 0x2cf404d40bb84f2 0x22c43f688630bde)) (q (w 0x13142f2884b0b86 0x327a04dc5e301b2 0x76454f82eb05ae 0x194584809b030b) (w 0x26e13c80d90bc6 0x22c404d81710dc5 0x212c06c82030bc6 0x37c3e0409b8bca)))) (q (q (q (w 0x2ac29886250c3a 0x1fb443181c5007a 0xc408b89eb1156 0x4dc1068161045a) (w 0x1a0c132815d0c66 0x61201ec0310016 0x840a040df84f2 0x2ac29886250cb6)) (q (w 0xf402180bb01be 0x57426c84df0a02 0x9404d8265025e 0x22ac3f68065098a) (w 0x80c06d88b31162 0x45c4f5800b0d06 0x212c01885e301b2 0x54c28340218bca))) (q (q (w 0x176c26f83611846 0x24ac06d88b10bb2 0x22bc4cf8599022e 0x42c50b82030042) (w 0x179442580310bc6 0x10a40a1402581b2 0x2bc26f81890992 0x10a42208142807b)) (q (w 0x26e05783db0632 0xfbc5e9814d0d8d 0x2e43ce40ab8286 0x26c26484e30156) (w 0x10c644803d0bae 0x120412f89ff010a 0x1664202802504f2 0x22bc251899f0b0a))))) (q (q (q (q (w 0x1a0c4958a170042 0x80c00581170216 0x218c45680d90496 0x22cc45888651156) (w 0x179442580310bc6 0x209a010c22301b6 0x9642988511846 0xf6303846d0199)) (q (w 0x33a042c3fd0199 0x214c42a836d077e 0x211a04dc0310066 0x832055c855039a) (w 0x39c0ef40bb8406 0x36e4c58108819f 0xff40b340df960a 0x5064958116826f))) (q (q (w 0x92c099829b191d 0x59a090c121024e 0x384235414d8772 0x122c227819a81c3) (w 0x1b9c3a680ad00de 0x9e1f3802682a7 0xbf20a5c4df0295 0x30a0aec30f097e)) (q (w 0xa0c397416185c2 0x2e406f88b9116e 0x1cbc127820882e3 0x1eac1f380df0b36) (w 0x6163c8879d0f5a 0x1e743c98475019d 0x1ccc08440cf8f16 0x6560ca80648313)))) (q (q (q (w 0x5720ccc97b0159 0xe5c055415d897a 0x71e4bb806e838b 0x274435d836d0fcd) (w 0x3406e80ed134a 0xc6406d8106801b 0x294c08940db982e 0xe9401980da820f)) (q (w 0x32dc0ca89ae81b7 0x73638089a6832b 0xbac06d8d0b12bd 0x348a06dc1cd00e2) (w 0x7fc11481af025a 0x342c34a82490b32 0x7c40e582e90a16 0x28418c80db03da))) (q (q (w 0x1c41d280330566 0x1940468c3b015e 0x3b433e81050bd6 0x7340ca82190c6e) (w 0xb9c15e408d8032 0x41461d808d03a6 0x7340ca821901da 0x26da046c67d0032)) (q (w 0x194008814f03ae 0x3408240a18bd6 0x32ec065400d936a 0x19bc0e5800d0206) (w 0x1c40e6815d0b3a 0x28403281ed0032 0x179404682e70bd6 0x219c22581a88143)))))) (q (q (q (q (q (w 0x574061809d01e2 0x15040158637017e 0x6403881d5028a 0x68445b40cb811a) (w 0x18dc13c87450106 0x8ac26f89ab0366 0x28c676847918e6 0x53c00680af0196)) (q (w 0x75452b81d3028a 0x7342f2808d0142 0x5e2006c01900e2 0x7e2046ca0109ce) (w 0x982050c5e5001a 0x18c2bd86270cbe 0x35c55d842d0102 0xc9432286830d9a))) (q (q (w 0x2d433a86f30dce 0x210c3b783c10202 0x1e4c14180b90fb6 0xcc1e0806c8103) (w 0x2a0a05ac0310ede 0x179446740cb8326 0xc442788ad0002 0x15ac1dc804a81af)) (q (w 0x35e06b84c1097e 0xf9c4c584890f41 0x22c01080d90212 0x328c41a84bf0fd6) (w 0x4ac00c81290bca 0xc640f040db824a 0x22ec50284d71116 0x232a080c4bf097a)))) (q (q (q (w 0x3ac2e283191632 0x130c01e4103862a 0x128c08184430982 0x22fc08b86c10202) (w 0x42437f80210bc6 0x6409485e51946 0x22c46181250256 0xf606d80d9097e)) (q (w 0xafc0d580e70f89 0x22c01080d9007a 0x213c00c8835097e 0x1543e2403d8bca) (w 0x42c4dd80f30e9a 0x22b40058633109e 0x2cc45f80191946 0x4a4092803d100e))) (q (q (w 0xa0c3d0408b8256 0x6441a8279148a 0x40656085c481b7 0x201c00c8ca3115a) (w 0x4ac0948125007a 0x232c0b786008207 0x4bc26c89490206 0x12fc25e80db0902)) (q (w 0x4ec39f803d106a 0x2c341808b109e 0x4ac00c81291946 0x12c456408b824a) (w 0x22c461856b0772 0x6426084bf1946 0x4a4092803d100e 0x35c456404b8256))))) (q (q (q (q (w 0x4a4092803d100e 0x4040b9408b8256 0x11cc04588c3025a 0x17ac45688bf0002) (w 0xf4403804b014a 0x60958129024a 0x2bc1d28033020d 0x264059403d87b6)) (q (w 0x2ae44c0404b812e 0xfea045c9250bc6 0x12c1bf40998622 0x6404b87010132) (w 0x1ed423a80c48097 0x26641d876d1062 0xe94019814d0769 0x3ac06c86370872))) (q (q (w 0x35e02584350872 0x127c03580690579 0x6fa034c133126e 0x11d461840db88ca) (w 0x1a406d815b192e 0x44c37083b50772 0xed2034c3a50066 0x13c028806913de)) (q (w 0xc4420b809106fe 0x6404b83db01ae 0x12c21c843506c6 0x13c1be808a809f) (w 0xe94019804b018e 0x12e1b1809707b6 0x10e403883190079 0xf602583b70032)))) (q (q (q (w 0x1a9c35d813902c5 0x1b2c030404b8fb2 0x16c0c7404f8166 0x6140b882c480a3) (w 0x400a405b82c2 0x1860008bd2802b 0xcfa034c00113d9 0x414f408b8002)) (q (w 0x35e0008694812f 0x257a06dc00112d5 0x407841018002 0x40e000818281e3) (w 0x8aa083c0010229 0x400f41158002 0x330c05181588003 0xf5a00fc0190266))) (q (q (w 0xbd45c040a3821a 0x210c052812585e6 0x4240fd87330302 0x4a617082f505e2) (w 0x9e404784df059d 0x7c404b89ab0e7e 0x166c092880d0eae 0x17944408d610252)) (q (w 0x218a047c50d014a 0x2940328419001e 0x22042868d610496 0x23e047887d0266) (w 0xbc4371818103f5 0x25e421803105ea 0xbd417889c103f5 0x25c0f881258062))))))) (q (q (q (q (q (q (w 0x311a047c08f1086 0x40204bcb47007a 0x160f8800512e2 0x40617982f514b1) (w 0x21c2094c5eb10e1 0x402095c08f0166 0xc409581018312 0x4b62f588428257)) (q (w 0x23e04788710256 0x4ae09681010165 0x4b609c8141099d 0x42437f8d21099d) (w 0x203209dc2f505de 0xc417088430076 0x11fc0ce403b8256 0x217c44087950f72))) (q (q (w 0x4ae17980090bca 0x7c4047886d0276 0x4ec09288428277 0xee01d887103e2) (w 0xec40682e10259 0xbd4177808f10da 0x2b142f288808077 0xbc4047c1170e26)) (q (w 0xec43a82e105ea 0x402092c80d0252 0x494421880d05c2 0x220455c8862824b) (w 0xb8417982f101b2 0x182092c125101a 0x11e04b8337008e 0x492080c0310201)))) (q (q (q (w 0x49601888430256 0xbc42f5808f10e1 0x49401d887505ea 0x23c0808842811f) (w 0x2202080c0b3011f 0x45c3898ac501b2 0xbc4047810110e2 0x49401d887505ea)) (q (w 0xec00c88288077 0x31c06089808077 0x40606c8056811f 0x1c405c80290101) (w 0x209c3c981c10066 0xc40998cb510b2 0xb5c03e8ca28053 0x7c4014809f1356))) (q (q (w 0x40401888270242 0xa44c980b48053 0x640188133196a 0x7c41e240298082) (w 0x29a03ec0290bca 0x7c403e8a5719d6 0x29203ec0290bca 0x244f980a3001a)) (q (w 0x4544d580f114ae 0x7c401485e500fa 0x5840fc400d8032 0x179400c800d0053) (w 0x3600c800d0422 0x20c429834b0361 0xa0c08885e30136 0x1f6c4138859196a))))) (q (q (q (q (w 0x1b9c3c983a50a82 0x329424586eb1212 0x3442a803318ca 0xec018801900ae) (w 0x267418e81b880fb 0x18465183811612 0x187404a843b00e6 0xc6408283db07c2)) (q (w 0xeac011846501c2 0x214c032870b06da 0x1afc36d807d0bc6 0x3294064848b0dce) (w 0x12454f87b70a82 0x211404f805718ca 0x84442a87db109a 0x6401983a50062))) (q (q (w 0x1794011c03b001a 0x1cc004802880e7 0x7aa011c0190046 0x3401983a50a82) (w 0xc42f2882700e2 0x15c014c0230032 0x52c26b40318032 0xc642f5806500ee)) (q (w 0x52407288af0e5a 0x7d407c81c702aa 0x27431b80b90896 0xa401885410186) (w 0xcc1d2802300e2 0x294006c00d0032 0x3406c40238082 0xf0410a400d8046)))) (q (q (q (w 0x8e00680bf003a 0x2a014c00d0225 0x34079400b801a 0xce225806c8063) (w 0x2f2020c00d02b5 0x3424880d50692 0x3455c40578076 0x1de1f3807e80e7)) (q (w 0x77a03ec00d0199 0x2514037407f801a 0x20e00682628103 0x1bc204ac00d04c9) (w 0x34084409b801a 0x27e006810a813b 0x462051c00d022d 0xec18240b5801a))) (q (q (w 0x30e01d899c817b 0x10a064c00d0269 0xec3b94043801a 0x3860068802819b) (w 0x592072c00d02c5 0x340b340f1801a 0x3e601d865481e7 0x66a080c00d0e85)) (q (w 0x340da41098076 0x44600681ba8217 0x722089c00d037d 0xec0684115801a) (w 0x45e006889c81a3 0x2fa08cc00d03f9 0x3400e40bf801a 0x4960068156803b)))))) (q (q (q (q (q (w 0x70a094c00d041d 0x34109412b801a 0xd60068034825b 0x12a06ac03b01a9) (w 0x34028404b801a 0x4d600681c480a3 0x37a01dc03b02a5 0x3404240df801a)) (q (w 0x2ae00680aa810b 0x33a065c00d0195 0x340bd40cf801a 0x3600681368277) (w 0x28c209bc3b901e5 0x3943bf410d821a 0x67a072c7810ce2 0x1ed441388410592))) (q (q (w 0x24ac05141418f3e 0x166c09440a38c82 0x1102094c85910b6 0x13a0a2c43f040a) (w 0x22c2027c0910162 0x3c4584091825a 0x74a007c5e511c2 0x42a058c1f103c6)) (q (w 0x1f22085c041145a 0x4b6458807d08ea 0xe40f280530ad9 0x330c0078c2f00d6) (w 0x22c42ab81f10266 0x2443e4400f91be 0x3c46d888f077e 0x4b422187a508a6)))) (q (q (q (w 0x2e842fd81588073 0x2382029c0191522 0x22c3c080e309aa 0xc4373805303aa) (w 0x3c46d8039012e 0x110c114845311be 0x3e45887a5025a 0xa01cc873008d)) (q (w 0x1204101809501a6 0x1794617885301b2 0x4e42e187a50bde 0xc4373883911a2) (w 0x3c021800b0d06 0x172023c0190072 0x20c21d82790632 0x1ca01ec0af007a))) (q (q (w 0x10f41ed8115008a 0x110c2278451007a 0x23845e8809b009a 0x27434186ff008e) (w 0x1e9445e88b10016 0xe44688139074a 0x6441c800f0086 0xee44a686fc801f)) (q (w 0x20e401480410daa 0x8a400c88a10f4a 0xf043c0400f801e 0x1f24007888f0122) (w 0x22c423a807c801f 0x1f2400788df08a6 0x62c021400f8f4a 0x20c406488368073))))) (q (q (q (q (w 0x1a7c06a4045905a 0x1b545988347004e 0x9e014807d0082 0x2e44c580df0441) (w 0x42a022c045013a 0x65c464404783b2 0x1ae5c483aa80bb 0x22e25b84b91221)) (q (w 0x246425804d10b5 0x3aa04ac147108d 0x11640bc40b997ba 0x34e09f85d68193) (w 0x4f41d083db16dd 0x223c02a87bc81ab 0x1b407f856681bf 0x26ec34580de81c7))) (q (q (w 0x2c428740df932a 0x2c6099801900ca 0x10f45ee81e70741 0x3ae01e830d126e) (w 0x2b402983b9081d 0x3fc2398443196a 0x254c46c405383e2 0x1ee00c807a815b)) (q (w 0x37e44380df112d 0x236203cc0790345 0x4e4338868709aa 0xc6439583ae81ff) (w 0x944288a4309be 0x135442a402582fe 0x42e425876f10b6 0x20a096ccb50155)))) (q (q (q (w 0x4e401d84431706 0x1e4c1de84730136 0x211c048885b10a2 0x2c3418031109a) (w 0x137c0708bf68077 0x170c06985d707b6 0x3c40358bac8123 0x1b1439b80910b32)) (q (w 0x3541a280c3017a 0x122c2218409070a 0x21540bf80ab012a 0xa44bb86c3109a) (w 0x27c387809d0e66 0x1a7c3ae406b8842 0x21665a80848123 0x20c204ac0df108d))) (q (q (w 0x32d409440ab809a 0xc04040bd8f26 0x50c22580ce8007 0x334c1d881128103) (w 0x1e241d887788187 0x239c1d888b2819f 0x42c10180cf079a 0x3cc4bb86330792)) (q (w 0x35631b80290016 0x37e22180971209 0x112c69180770f39 0x35203bc6370c3e) (w 0x11fc0db40e18bc6 0x634595846881e3 0x1b840428c971862 0x3143b7410b8052)))))))) (q (q (q (q (q (q (q (w 0x632089c85507fa 0x128c45787c7124e 0x25c1d085990b02 0x20404e873302a2) (w 0x110c08581130406 0x3c01489770006 0x14b4078408181c2 0x1edc1e68116812f)) (q (w 0x44e42a885b0ede 0x4a61e680970f11 0x241c09fc0a90041 0x3c0968c31195e) (w 0x2042a080e10082 0x1ef40c68020825b 0x860408541108e 0x2e2035c06b0269))) (q (q (w 0x1f0430f83ab0632 0xf6c06940b98886 0x267c0a185850b32 0x1e7445780330946) (w 0x1ac10180b90152 0x1ccc01489770d86 0x1ae0208443013a 0x242006c5410019)) (q (w 0xdb402b803308a2 0x25dc36187c10f16 0x4fc02080f30052 0x22c03584c5001a) (w 0x3840188723001e 0x8409680810a82 0x2042a080f3128a 0x86059800d81aa)))) (q (q (q (w 0x1f02006c00d01b1 0xce3e8876509aa 0x4a40c680971171 0x25dc01980310e9a) (w 0x15445940338052 0x44c01987cb11ce 0xc437086330e9a 0x3c00680290016)) (q (w 0x11fc061400d8042 0x18cc1018cd31862 0x18dc03740218016 0x84019c02912ee) (w 0x862f180b3017a 0x137c21f81390245 0x14c2eb80c10086 0x212c59485990fba))) (q (q (w 0x11fc1dc810909a6 0x214408b8451089e 0x216c3c987b7072e 0x25dc2868557109a) (w 0x1bfc018874d0052 0x23da029c443013a 0x15e45c816d011e 0x1ae3c581310f39)) (q (w 0xf6c07486b700e5 0xf1c060843d11ee 0x1f0c3b287c10d66 0xa9c0d380f88103) (w 0x33c16480f1078e 0x15c035844f0102 0x3cc1dc834f1652 0x14342ab84d30c6e))))) (q (q (q (q (w 0x18cc01486e1074a 0x110c018874d0016 0x15c03b814280af 0x3401980530406) (w 0x22e2029c0210bc6 0x27fa02bc7ad01ee 0x10c04187e30076 0x2bc2ed80db04f2)) (q (w 0x6b421f8417126e 0x1a0c22189cb027a 0x143400c800b003a 0x1241a081db0842) (w 0x178c00680210192 0x8c679403b80a6 0xec0a1801d803a 0x8e05985e300a6))) (q (q (w 0x18dc28e81371691 0x13e400281751792 0x8c05985e30042 0x212002c00d0032) (w 0x99a010c00d0266 0x1ec02180bb00f2 0x1bc03680870772 0x25dc33680210216)) (q (w 0x4cc00780290016 0x1e1a011c005001a 0x1e405b8987008e 0x2c33680410302) (w 0x8e01180d88077 0x94023c07b0085 0x216c3db81170772 0x9604e86ff0032)))) (q (q (q (w 0x29c08687510a11 0x17c4669404983e2 0x128c01d813b0b02 0x61c0c0809d0e66) (w 0x10c0c380ad0406 0x14e01282030092 0xbc05f8457087d 0x7c1dc80691982)) (q (w 0x19f40448c5700f6 0x7645af401f83e2 0x6040d18c230276 0x10c0c380ad00d3) (w 0x941018053003e 0x2c336800d001e 0x14011809d0dfe 0x1edc65a8110804b))) (q (q (w 0xcac0db405390b6 0x334c618810d08fe 0x19b40d1803b03b2 0x14c018874d0016) (w 0x241408888d88077 0x124021803b0f8e 0x14011800d001e 0x3f410d804e8077)) (q (w 0xe5c60181d103e6 0x110c49a81e50032 0x1d9402a87788093 0x154457404f8f12) (w 0x13c03c87c711b2 0x3cc1dc82f90092 0x7c31b804300fa 0x18cc3a680250076)))))) (q (q (q (q (q (w 0x2c01886e10cda 0x8c006800f0052 0x32d4095401f800a 0x332011c76f108e) (w 0xfc051847d04fa 0x2414618840902fa 0x16402081ab054e 0x26ac29583b9057e)) (q (w 0x12046448ac30ae6 0x18d409781591742 0x3c00c81f103aa 0x2c31986830242) (w 0x25dc0d2809f0e1e 0x4cc01182030052 0x9600f8005001a 0x61c03480f50f8d))) (q (q (w 0x3c01280430176 0x27437f800b0cda 0x80c0148977034a 0x1400681330046) (w 0x4ac3de4023803e 0x362012c7651862 0xf0408b40238046 0x216c3b787b7108e)) (q (w 0x2541e080f28077 0x18cc04f8637009e 0xec018874d0016 0x8c01dc0290dc2) (w 0x7e002800f003e 0x1f02011c0df19d9 0x61c0a180f5004e 0x1ec0218c430176)))) (q (q (q (w 0x1f402083b90676 0x641d2802300ba 0x1403284c5001e 0x8410180310e7e) (w 0x3400f80d90266 0x11d464b81248043 0x25dc0108025034a 0x8600681330052)) (q (w 0x8426280230065 0x43c0794023803e 0x13e40038637020e 0x846b080230162) (w 0x1e002801f001a 0xea006c1b30051 0x14010800f000e 0x1e0e081f6800b))) (q (q (w 0x310a00fca5d0085 0x31e402140218382 0x964e780428047 0x143a013c1c10831) (w 0x7040b440338382 0xfe0e081028077 0x3ea020c1ef0085 0x32dc02140498382)) (q (w 0x260048042809f 0x11d407380350165 0x20c42f188410592 0x643da88271072) (w 0x4cc41f4035800a 0x1f41e684531076 0x20c423a8019031a 0x209c3c8876d0f6a))))) (q (q (q (q (w 0x20ea021c019000a 0x32c0a083b9008e 0xb2401a850d022e 0x39c021884108fe) (w 0x1441387b51062 0x6643f440438032 0xf0441880e708ea 0x1db401a8043105a)) (q (w 0x6400288270f6a 0x5ac03084f2800b 0x9c024854b1426 0x9e27c84d90076) (w 0x1e8a01ac0ab1081 0xee3cc879d056e 0x12021c5e50009 0xb4400240478bd6))) (q (q (w 0x14e07780048093 0x1202ac0ed0009 0xe40024059814a 0x17616980048073) (w 0x12030c1910009 0x8c0024069934a 0x1ae65880048047 0x12036cc6d0009)) (q (w 0x104002407784de 0x2600480048083 0xd2002c0a10009 0xf8406840359a1e) (w 0xdfc039838107ce 0x2fe44a7407386c6 0x41203cc3b90946 0x3494017802d0046)))) (q (q (q (w 0x240238041182e 0xbe23a87e88047 0x1dc03480130fcd 0x4e02a805301ba) (w 0x2264442802f0f7d 0xb4692402f9142 0x1040828047182e 0x112c022402d8012)) (q (w 0x414057803a8083 0xa436a80710082 0xb602c802d0012 0x10c31b807f0f39) (w 0xb406e80710082 0x6402c80090046 0xb602e806c8047 0x7e082801f00d5))) (q (q (w 0x8c01c804f0239 0xe400f805500a6 0x8c0048005024e 0xe4012401f80b2) (w 0x8c00f8009000a 0x3fc4ff400580b2 0x8e0248a76803f 0x2492012c33d0289)) (q (w 0xe6082808f009a 0x15c015826901c5 0x1c44bb86d5006a 0xee0238c16806b) (w 0xca022c0c70379 0xaa013c005004e 0xce3cc87630782 0x1260388ced00b5))))))) (q (q (q (q (q (w 0x13602583190289 0x9606380550049 0xbc03f844b0f39 0xa44bb86e100de) (w 0x1c01180d6805f 0xb2027c06102ea 0x52016c019024e 0x13c01680070046)) (q (w 0x150401c800d02ea 0x32003c0050086 0x6400380270086 0x3ca003c04700ca) (w 0x9e02185410c6e 0x35c02881d90045 0xe600c817700c2 0xb400a805f0045))) (q (q (w 0x9c0ed84330072 0x10c0068005000e 0x10c01a4007947e 0x122006c0190052) (w 0x19400c8005011a 0x10401940238086 0x1b9c021800d0046 0x6400380710062)) (q (w 0x72003c377008e 0x6400380710086 0x4c023800e800f 0x47c08e8043100e) (w 0x1c02a80530236 0x39408a859e801b 0x51421e831907b6 0x150c08080f30886)))) (q (q (q (w 0x1b8402380430c6e 0x1401280c70052 0x1c02a80dd0032 0x11c017400d801a) (w 0x37400680430c6e 0x3ac0af4007800e 0xc0798443124e 0x2c341802912ee)) (q (w 0x18dc0a8809d0dfe 0xa44bb8099003e 0x87c3c3400d8032 0xc06f8907018a) (w 0x18dc04c801f001a 0x27437f802912ee 0x840218019001e 0x11c00c800500ca))) (q (q (w 0x2001c00706ee 0x600a83b306f6 0x13435381390079 0x27437f800b0d06) (w 0x2e1bb80650042 0x603a802d0001 0xee4000800b0fb1 0x1403e80f30886)) (q (w 0x18dc0ed801906ee 0xc00380470086 0x3cc03c80de8003 0x404e86ff00fa) (w 0x10c00786370006 0x651f8007008e 0x12c08a838900f9 0x14c06e80690a8a))))) (q (q (q (q (w 0x114032803f00aa 0x640028001008e 0x642434001800e 0xecc039879c8007) (w 0xee4691844b088e 0x10c015807d006e 0x1ccc0e780310dce 0x18dc00c8071013a)) (q (w 0x400180470086 0x112c0494003800e 0x1b9c45c87c10f3a 0x37431b803100fe) (w 0x402180710006 0x44000c0590032 0x1617b80008007 0x2003c0170001))) (q (q (w 0x1f7c000400b8036 0x3e4348000801b 0x219404d80431105 0x2d2008c0010892) (w 0xef4565842b0922 0x27c443783230232 0x21940ee801110fe 0x21cc01489770daa)) (q (w 0x3c42e8027008e 0x10ca006c001001a 0x2e0058003000e 0x280c03380630019) (w 0x2174005800910c2 0x1401d80030002 0xe 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h7 h48 h55 h59 h61 h79 h80 h95 h96 h109 h111 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577650 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4013,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1247,Z2117,(R u125 Z3212 125)⟩,⟨⟨(R u1 Z415 1),Z4101,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1403,(R (R (R Z2377 u78 78) u109 109) u112 112),Z3578⟩,⟨(R Z697 u16 16),(R u34 Z1720 34),Z2682,Z3789⟩,⟨Z1038,Z1905,(R (R Z2934 u59 59) u61 61),(R Z3913 u72 72)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4031,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1286,Z2170,Z3319⟩,⟨⟨Z459,Z4119,Z459,Z459⟩,Z1453,Z2488,Z3632⟩,⟨(R u82 Z906 82),Z1754,(R u125 Z2735 125),Z3823⟩,⟨Z1076,(R u98 Z1948 98),Z2971,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4049,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3427⟩,⟨⟨(R u79 Z551 79),Z4145,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1506,(R u98 (R u82 Z2586 82) 98),Z3684⟩,⟨Z940,Z1795,Z2778,Z3860⟩,⟨Z1129,(R u48 Z2020 48),Z3016,(R (R Z3951 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4082,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1365 u59 59),(R (R Z2275 u76 76) u112 112),Z3517⟩,⟨⟨Z625,Z4161,Z625,Z625⟩,(R u63 Z1571 63),Z2652,Z3739⟩,⟨(R u18 Z981 18),(R u98 Z1839 98),(R Z2883 u55 55),Z3886⟩,⟨Z1192,Z2070,(R u127 (R u125 Z3151 125) 127),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4017,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1259,(R u34 Z2128 34),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z424 1),Z4106,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1415 u32 32),(R u63 (R u48 Z2388 48) 63),Z3589⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1731 98),Z2697,Z3799⟩,⟨Z1046,(R u34 Z1916 34),(R u125 Z2944 125),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1293 18),Z2185,Z3327⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z4123,(R (R (R Z506 u66 66) u76 76) u78 78),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,(R Z1470 u61 61),Z2513,Z3641⟩,⟨(R u82 Z912 82),Z1766,(R Z2749 u119 119),Z3829⟩,⟨(R u18 Z1087 18),(R u7 Z1965 7),Z2984,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4054,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1337,(R u48 Z2229 48),Z3452⟩,⟨⟨(R u79 Z557 79),Z4149,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1510,(R (R Z2615 u55 55) u59 59),Z3706⟩,⟨Z952,(R u34 Z1801 34),Z2783,Z3866⟩,⟨(R Z1151 u55 55),(R u48 Z2028 48),(R Z3093 u59 59),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4089,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1370,(R Z2300 u61 61),Z3540⟩,⟨⟨Z638,Z4165,Z638,Z638⟩,(R u96 (R u80 Z1649 80) 96),Z2656,Z3759⟩,⟨(R u82 Z997 82),Z1860,Z2904,(R Z3899 u72 72)⟩,⟨(R u96 Z1210 96),Z2077,(R u127 (R u125 Z3163 125) 127),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4022,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1265,Z2140,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z441 65),Z4110,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1425 96),(R u48 Z2446 48),Z3595⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2707,Z3805⟩,⟨Z1057,(R u34 Z1924 34),(R u125 Z2955 125),(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4040 u109 109),Z141,Z141⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3337⟩,⟨⟨Z515,(R Z4128 u109 109),Z515,Z515⟩,(R u125 Z1480 125),Z2539,Z3651⟩,⟨Z922,Z1777,Z2757,Z3835⟩,⟨(R u82 Z1103 82),(R (R Z2006 u71 71) u111 111),Z2992,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4059,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1346,(R u48 Z2241 48),Z3489⟩,⟨⟨Z574,Z4153,Z574,Z574⟩,(R u96 Z1527 96),Z2624,Z3719⟩,⟨Z963,(R u34 Z1811 34),Z2799,Z3875⟩,⟨(R (R Z1178 u71 71) u119 119),Z2043,Z3112,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u15 15),Z4093,(R (R u7 Z322 7) u15 15),(R (R u7 Z322 7) u15 15)⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2331 48),Z3553⟩,⟨(R (R Z669 u78 78) u109 109),(R u34 (R u1 Z1666 1) 34),Z2666,Z3763⟩,⟨(R u82 Z1009 82),Z1868,(R (R Z2909 u119 119) u128 128),(R Z3904 u72 72)⟩,⟨(R u96 Z1217 96),Z2088,Z3195,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1277,(R u98 Z2154 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4114 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1438 96),(R u48 (R Z2458 u16 16) 48),Z3610⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,(R (R Z2724 u55 55) u61 61),Z3810⟩,⟨Z1070,(R u98 Z1937 98),Z2965,(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z194,Z4045,Z194,Z194⟩,(R u82 Z1316 82),Z2211,Z3390⟩,⟨⟨Z522,(R Z4132 u109 109),Z522,Z522⟩,(R u125 Z1492 125),(R u34 (R u18 Z2560 18) 34),Z3670⟩,⟨Z935,Z1790,Z2767,Z3848⟩,⟨(R u82 Z1115 82),Z2011,Z3003,(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z262,Z4063,Z262,Z262⟩,Z1353,Z2257,Z3496⟩,⟨⟨(R Z590 u16 16),Z4157,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u96 Z1541 96),(R (R Z2642 u119 119) u123 123),Z3726⟩,⟨Z967,(R u98 Z1827 98),Z2870,Z3882⟩,⟨Z1182,(R (R Z2063 u72 72) u112 112),(R (R Z3119 u123 123) u128 128),Z3984⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4097,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1394,(R u48 Z2342 48),Z3572⟩,⟨(R Z692 u16 16),(R u98 (R u65 Z1692 65) 98),Z2678,Z3774⟩,⟨Z1025,Z1881,Z2920,(R (R Z3908 u72 72) u109 109)⟩,⟨Z1235,(R Z2111 u109 109),(R Z3201 u61 61),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4014,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1248,(R u34 Z2119 34),(R u125 Z3213 125)⟩,⟨⟨(R u1 Z417 1),Z4102,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1404,(R (R (R Z2378 u78 78) u109 109) u112 112),Z3579⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1724 34),Z2690,Z3791⟩,⟨Z1039,(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1287,Z2172,Z3321⟩,⟨⟨Z460,Z4120,Z460,Z460⟩,Z1455,Z2499,Z3633⟩,⟨(R u82 Z907 82),Z1763,Z2736,Z3826⟩,⟨(R u18 Z1077 18),Z1955,Z2972,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1328 82),Z2223,Z3437⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,Z1507,(R u98 (R u82 Z2587 82) 98),Z3686⟩,⟨Z948,Z1796,Z2779,Z3861⟩,⟨(R u7 Z1132 7),Z2021,Z3071,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4083 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1366 u59 59),Z2291,Z3524⟩,⟨⟨Z626,Z4162,Z626,Z626⟩,(R (R Z1574 u15 15) u32 32),Z2653,Z3741⟩,⟨(R u18 Z983 18),Z1852,(R Z2884 u55 55),(R (R Z3895 u72 72) u76 76)⟩,⟨Z1198,Z2071,(R u127 (R u125 Z3152 125) 127),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4018,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1260,(R u34 Z2131 34),(R u63 Z3236 63)⟩,⟨⟨(R u1 Z426 1),Z4107,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1420 u32 32),(R u63 (R u48 Z2390 48) 63),Z3591⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2699,Z3800⟩,⟨Z1051,(R u34 Z1917 34),(R u125 Z2945 125),(R (R Z3918 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1297 18),(R Z2191 u59 59),Z3328⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R Z4125 u109 109),(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,(R Z1471 u61 61),Z2525,Z3642⟩,⟨(R u82 Z914 82),Z1768,Z2753,Z3830⟩,⟨(R u18 Z1089 18),(R Z1979 u55 55),Z2989,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4055 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1341,(R u48 Z2230 48),Z3456⟩,⟨⟨(R Z562 u76 76),Z4150,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1519,(R (R Z2616 u55 55) u59 59),Z3708⟩,⟨Z960,(R u34 Z1802 34),Z2793,Z3868⟩,⟨Z1156,(R u48 Z2029 48),(R Z3094 u59 59),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4090,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1375,(R Z2302 u61 61),Z3542⟩,⟨⟨(R Z639 u15 15),Z4166,(R Z639 u15 15),(R Z639 u15 15)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2657,Z3760⟩,⟨(R u82 Z998 82),Z1862,(R (R Z2906 u119 119) u128 128),(R Z3900 u72 72)⟩,⟨Z1212,Z2080,(R u127 (R u125 Z3165 125) 127),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4023,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1267,(R u98 Z2145 98),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z443 65),Z4111,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1427 96),(R u48 Z2449 48),Z3596⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2710,Z3806⟩,⟨Z1063,Z1929,(R u125 Z2956 125),(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z146,Z4042,Z146,Z146⟩,(R u18 Z1306 18),Z2198,Z3339⟩,⟨⟨Z516,(R Z4129 u109 109),Z516,Z516⟩,(R u125 Z1482 125),Z2541,Z3654⟩,⟨Z924,Z1778,Z2761,Z3837⟩,⟨(R u82 Z1107 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2994,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4060,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1347,(R u48 Z2242 48),Z3491⟩,⟨⟨Z575,Z4154,Z575,Z575⟩,(R u96 Z1528 96),Z2630,Z3721⟩,⟨Z964,(R u34 Z1815 34),Z2800,Z3878⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2059 u72 72) u112 112),Z3113,Z3981⟩⟩,⟨⟨⟨(R u7 Z354 7),Z4094,(R u7 Z354 7),(R u7 Z354 7)⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2332 48),Z3559⟩,⟨Z677,(R u34 (R u1 Z1668 1) 34),Z2670,Z3764⟩,⟨(R u82 Z1011 82),Z1872,(R (R Z2910 u119 119) u128 128),(R Z3905 u72 72)⟩,⟨(R u96 Z1223 96),Z2093,(R Z3198 u61 61),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1282,(R u98 Z2157 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1444 u76 76),(R u48 (R Z2459 u16 16) 48),Z3611⟩,⟨(R u82 Z901 82),Z1751,(R (R Z2726 u55 55) u61 61),Z3813⟩,⟨Z1072,(R u98 Z1942 98),Z2966,(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4046,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3395⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R u125 Z1493 125),(R u34 (R u18 Z2561 18) 34),Z3672⟩,⟨Z936,Z1791,Z2768,Z3849⟩,⟨(R u82 Z1120 82),(R u48 Z2013 48),Z3004,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4064,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,Z1358,(R (R Z2271 u76 76) u112 112),Z3498⟩,⟨⟨(R Z591 u16 16),Z4158,(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1551 u78 78),(R (R Z2645 u119 119) u123 123),Z3733⟩,⟨Z970,(R u98 Z1828 98),Z2872,Z3883⟩,⟨Z1185,Z2064,(R (R Z3120 u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨Z365,Z4098,Z365,Z365⟩,Z1397,(R u48 Z2343 48),Z3574⟩,⟨(R Z693 u16 16),(R u98 (R u65 Z1694 65) 98),Z2679,Z3784⟩,⟨Z1027,Z1882,Z2922,(R Z3910 u72 72)⟩,⟨Z1236,(R Z2112 u109 109),(R u125 Z3208 125),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4015,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1251,(R u34 Z2125 34),Z3221⟩,⟨⟨(R u1 Z421 1),Z4103,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1410,(R (R (R Z2379 u78 78) u109 109) u112 112),Z3582⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2691,Z3792⟩,⟨Z1043,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4033,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1288,Z2174,Z3323⟩,⟨⟨Z471,Z4121,Z471,Z471⟩,Z1464,Z2511,Z3637⟩,⟨(R u82 Z909 82),Z1764,(R u125 Z2744 125),Z3827⟩,⟨(R u18 Z1081 18),Z1958,Z2977,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4052,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1329 82),(R u48 Z2224 48),Z3439⟩,⟨⟨(R u79 Z555 79),Z4147,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1508,Z2594,Z3697⟩,⟨Z950,Z1799,Z2781,Z3863⟩,⟨(R u7 Z1135 7),(R u48 Z2025 48),Z3086,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4084 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1367 u59 59),(R Z2297 u61 61),Z3538⟩,⟨⟨Z627,Z4163,Z627,Z627⟩,(R u96 (R u80 Z1644 80) 96),Z2654,Z3756⟩,⟨(R u18 Z985 18),Z1854,Z2897,(R (R Z3896 u72 72) u78 78)⟩,⟨Z1201,Z2074,(R u127 (R u125 Z3154 125) 127),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1262,(R u34 Z2134 34),(R u63 Z3246 63)⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1421 96),(R u63 Z2394 63),Z3593⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2700,Z3801⟩,⟨Z1052,(R u34 Z1918 34),Z2946,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1299 18),(R Z2193 u59 59),Z3333⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R Z4126 u109 109),(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,(R Z1472 u61 61),Z2537,Z3644⟩,⟨(R u82 (R Z916 u66 66) 82),Z1769,Z2755,Z3831⟩,⟨(R u18 Z1094 18),Z1985,Z2990,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4057,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1342,Z2233,Z3458⟩,⟨⟨Z568,Z4151,Z568,Z568⟩,Z1520,(R (R Z2619 u55 55) u59 59),Z3716⟩,⟨Z961,(R u34 Z1803 34),Z2794,Z3873⟩,⟨(R (R Z1176 u71 71) u95 95),(R u48 Z2031 48),(R Z3096 u59 59),(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4091,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1381,Z2329,Z3543⟩,⟨⟨(R u79 Z656 79),Z4167,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1659,Z2664,Z3761⟩,⟨(R u82 Z1000 82),Z1866,(R (R Z2907 u119 119) u128 128),(R Z3901 u72 72)⟩,⟨(R u96 Z1213 96),Z2083,(R u125 (R Z3175 u109 109) 125),(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4024 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1273,(R u98 Z2148 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u65 Z446 65),Z4112,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1429,(R u48 Z2456 48),Z3602⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),Z3808⟩,⟨Z1064,(R u98 Z1932 98),(R u125 Z2957 125),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z158,Z4043,Z158,Z158⟩,(R u18 Z1308 18),Z2200,Z3341⟩,⟨⟨Z520,(R Z4130 u109 109),Z520,Z520⟩,Z1490,(R u34 (R u18 Z2551 18) 34),Z3660⟩,⟨Z926,Z1780,Z2762,Z3842⟩,⟨(R u82 Z1109 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2995,(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z249,Z4061,Z249,Z249⟩,Z1349,Z2247,Z3493⟩,⟨⟨(R Z587 u16 16),Z4155,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u96 Z1530 96),Z2636,Z3722⟩,⟨Z965,Z1824,Z2804,Z3880⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2061 u72 72) u112 112),Z3117,Z3982⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4095,(R u7 Z356 7),(R u7 Z356 7)⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2333 48),Z3560⟩,⟨Z681,(R u34 (R u1 Z1669 1) 34),Z2671,Z3765⟩,⟨Z1021,Z1874,(R Z2911 u128 128),(R Z3906 u72 72)⟩,⟨(R u96 Z1226 96),Z2100,(R Z3199 u61 61),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4029,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1283,(R u98 Z2158 98),Z3317⟩,⟨⟨(R u65 Z452 65),Z4117,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1447,(R u48 (R Z2460 u16 16) 48),Z3613⟩,⟨(R u82 Z902 82),Z1752,(R u125 Z2731 125),Z3816⟩,⟨Z1074,(R u98 Z1943 98),Z2968,(R (R Z3930 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4047,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1322 82),(R (R Z2219 u111 111) u123 123),Z3397⟩,⟨⟨(R Z538 u15 15),Z4143,(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1494 u95 95),(R u98 (R u82 Z2577 82) 98),Z3675⟩,⟨Z937,Z1792,Z2773,Z3854⟩,⟨(R u82 Z1121 82),(R u48 Z2016 48),Z3007,(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4080,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R Z1363 u59 59),(R (R Z2272 u76 76) u112 112),Z3500⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,(R u63 Z1566 63),(R (R Z2646 u119 119) u123 123),Z3735⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),(R Z2880 u55 55),Z3884⟩,⟨Z1188,Z2065,(R (R Z3122 u123 123) u128 128),Z3986⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4099,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1398,(R u48 Z2344 48),Z3575⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1695 65) 98),Z2680,Z3786⟩,⟨Z1032,Z1894,Z2932,(R Z3911 u72 72)⟩,⟨Z1239,(R Z2115 u109 109),(R u125 Z3210 125),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4016,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1256,(R u34 Z2126 34),(R Z3229 u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4104 u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1414,(R u63 (R u48 Z2385 48) 63),Z3585⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),Z2696,Z3794⟩,⟨Z1044,(R u34 Z1911 34),(R u125 Z2943 125),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1290 18),Z2179,Z3325⟩,⟨⟨Z472,Z4122,Z472,Z472⟩,(R Z1469 u61 61),Z2512,Z3639⟩,⟨(R u82 Z910 82),Z1765,(R u125 Z2746 125),Z3828⟩,⟨(R u18 Z1083 18),(R u7 Z1962 7),Z2978,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4053,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1332 82),(R u48 Z2228 48),Z3445⟩,⟨⟨(R u79 Z556 79),Z4148,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1509,Z2604,Z3703⟩,⟨Z951,(R u34 Z1800 34),Z2782,Z3864⟩,⟨(R u7 Z1141 7),(R u48 Z2026 48),(R Z3092 u59 59),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4088,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1369,(R Z2299 u61 61),Z3539⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,(R u96 (R u80 Z1646 80) 96),Z2655,Z3758⟩,⟨(R u18 Z986 18),Z1855,Z2898,(R Z3898 u72 72)⟩,⟨(R Z1203 u32 32),Z2076,(R u127 (R u125 Z3161 125) 127),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1264,(R u34 Z2137 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1424,(R u63 Z2396 63),Z3594⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2706,Z3803⟩,⟨Z1053,(R u34 Z1922 34),Z2948,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1302 18),(R Z2195 u59 59),Z3335⟩,⟨⟨Z512,(R Z4127 u109 109),Z512,Z512⟩,(R Z1473 u61 61),Z2538,Z3647⟩,⟨Z917,Z1770,Z2756,Z3833⟩,⟨(R u18 Z1095 18),(R (R Z2005 u111 111) u119 119),Z2991,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4058,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1344,(R u48 Z2236 48),Z3488⟩,⟨⟨Z573,Z4152,Z573,Z573⟩,(R Z1526 u32 32),(R (R Z2620 u55 55) u59 59),Z3718⟩,⟨Z962,(R u34 Z1810 34),Z2795,Z3874⟩,⟨(R (R Z1177 u95 95) u119 119),Z2040,Z3111,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R (R u7 Z321 7) u15 15),Z4092,(R (R u7 Z321 7) u15 15),(R (R u7 Z321 7) u15 15)⟩,(R Z1388 u95 95),(R u48 Z2330 48),Z3546⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1663 1) 34),Z2665,Z3762⟩,⟨(R u82 Z1007 82),Z1867,(R Z2908 u119 119),(R Z3902 u72 72)⟩,⟨Z1215,Z2086,Z3177,(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4026,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1274,(R u98 Z2151 98),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),Z4113,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1433 96),(R u48 (R Z2457 u16 16) 48),Z3606⟩,⟨(R u18 Z885 18),(R u98 (R Z1745 u66 66) 98),(R (R Z2722 u55 55) u61 61),Z3809⟩,⟨Z1065,(R u98 Z1936 98),(R Z2962 u123 123),(R Z3927 u76 76)⟩⟩,⟨⟨⟨Z159,Z4044,Z159,Z159⟩,Z1311,Z2205,Z3385⟩,⟨⟨Z521,(R Z4131 u109 109),Z521,Z521⟩,(R u125 Z1491 125),(R u34 (R u18 Z2557 18) 34),Z3661⟩,⟨Z934,Z1789,Z2763,Z3847⟩,⟨(R u82 Z1113 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3001,(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z261,Z4062,Z261,Z261⟩,Z1352,Z2252,Z3495⟩,⟨⟨(R Z588 u16 16),Z4156,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u96 Z1539 96),(R (R Z2641 u119 119) u123 123),Z3724⟩,⟨Z966,(R u98 Z1826 98),Z2859,Z3881⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2062 u72 72) u112 112),(R (R Z3118 u123 123) u128 128),Z3983⟩⟩,⟨⟨⟨(R u7 Z359 7),Z4096,(R u7 Z359 7),(R u7 Z359 7)⟩,(R (R Z1393 u95 95) u123 123),Z2339,Z3569⟩,⟨Z691,(R u98 (R u65 Z1689 65) 98),Z2673,Z3773⟩,⟨Z1023,Z1875,Z2912,(R Z3907 u72 72)⟩,⟨(R Z1231 u72 72),Z2106,(R Z3200 u61 61),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1285,Z2166,Z3318⟩,⟨⟨Z455,Z4118,Z455,Z455⟩,Z1448,(R u48 (R Z2461 u16 16) 48),Z3620⟩,⟨(R u82 Z903 82),Z1753,(R u125 Z2734 125),Z3817⟩,⟨Z1075,(R u98 Z1944 98),Z2969,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4048,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3399⟩,⟨⟨(R u79 Z550 79),Z4144,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1500,(R u98 (R u82 Z2583 82) 98),Z3680⟩,⟨Z938,Z1794,Z2776,Z3858⟩,⟨Z1126,(R u48 Z2019 48),Z3010,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z4081,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,(R Z1364 u59 59),(R (R Z2274 u76 76) u112 112),Z3505⟩,⟨⟨Z624,Z4160,Z624,Z624⟩,(R u63 Z1568 63),Z2647,Z3737⟩,⟨(R u18 Z974 18),(R u98 Z1837 98),(R Z2881 u55 55),Z3885⟩,⟨Z1189,Z2067,(R Z3123 u128 128),Z3990⟩⟩,⟨⟨⟨Z406,Z4100,Z406,Z406⟩,Z1402,(R u48 Z2345 48),Z3577⟩,⟨(R Z695 u16 16),(R u34 Z1719 34),Z2681,Z3787⟩,⟨Z1037,(R Z1903 u109 109),(R (R Z2933 u59 59) u61 61),(R Z3912 u72 72)⟩,⟨Z1242,(R Z2116 u109 109),(R u125 Z3211 125),Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
