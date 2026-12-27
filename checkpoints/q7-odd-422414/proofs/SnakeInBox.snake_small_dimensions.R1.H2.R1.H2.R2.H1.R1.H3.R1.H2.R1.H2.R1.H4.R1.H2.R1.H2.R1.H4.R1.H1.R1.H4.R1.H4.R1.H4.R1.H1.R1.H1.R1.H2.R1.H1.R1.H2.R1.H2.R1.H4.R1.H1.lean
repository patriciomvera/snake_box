import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2576997 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14631067738) (lf 155655) (lf 155655)) (lf 792729753094504590) (lf 120410953392339) (lf 66527500640313)) (node (node (lf 12013707411) (lf 1876163) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 123709622493337) (lf 3522863)) (node (lf 8117414157133615939724) (lf 4094107681) (lf 15101272225) (lf 3473761)) (node (lf 100617059360903) (lf 99740291233316286277107722) (lf 130307900334251) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 100067235512366) (lf 11208302727) (lf 11208302727)) (lf 91882494582086001678942224) (lf 5704933397) (lf 208914994659388)) (node (node (lf 1253511) (lf 128657222615126) (lf 1253511) (lf 1253511)) (lf 3825639449) (lf 990912328639266970) (lf 3440955)) (node (lf 10805813401) (lf 1859779) (lf 1876195) (lf 3309929)) (node (lf 11342766217) (lf 14832771277) (lf 132507057873101) (lf 85772107743256))) (node (node (node (lf 5033517067) (lf 13087719478) (lf 5033517067) (lf 5033517067)) (lf 92484965266054652776169490) (lf 12617996333166656897094) (lf 3482023)) (node (node (lf 10330573028833030774804) (lf 131956428636256) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 32439015923739) (lf 123709890978005) (lf 3342661)) (node (lf 1368227) (lf 6912925767) (lf 127558852591782) (lf 3539313)) (node (lf 129204361732267) (lf 1504253957957566478) (lf 16175145137) (lf 133051108442136))) (node (node (node (lf 11745222791) (lf 12483076154) (lf 11745222791) (lf 11745222791)) (lf 3825639475) (lf 66526963769429) (lf 3195173)) (node (node (lf 14698111123) (lf 136354877866086) (lf 14698111123) (lf 14698111123)) (lf 4094124077) (lf 778327) (lf 3342675)) (node (lf 30239724216359) (lf 7047159881) (lf 136904835915977) (lf 3219847)) (node (lf 12684992683) (lf 132506252353741) (lf 2007157) (lf 131951865233436)))) (node (node (node (node (lf 9518817198302440800262) (lf 1335397) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218677297294) (lf 133604958691475) (lf 1693419987324829752)) (node (node (lf 1728659) (lf 15705071722) (lf 1728659) (lf 1728659)) (lf 170428060852262) (lf 1794139) (lf 3277107)) (node (lf 10738679950) (lf 175925887434784) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 6715398561535624495238) (lf 1679437) (lf 129758144512170) (lf 102264245534736))) (node (node (node (lf 1368199) (lf 117659421818926) (lf 1368199) (lf 1368199)) (lf 132503030849705) (lf 7852499029) (lf 2040049)) (node (node (lf 14429659271) (lf 123159932829786) (lf 14429659271) (lf 14429659271)) (lf 8120639513) (lf 53332555817037) (lf 3375425)) (node (lf 15100813465) (lf 1679555) (lf 1892455) (lf 3457387)) (node (lf 15637881001) (lf 14832738445) (lf 1080994217999302828) (lf 100065759117336))) (node (node (node (lf 94568470151309) (lf 12214640694) (lf 94568470151309) (lf 94568470151309)) (lf 133602945179827) (lf 119311441748167) (lf 3490065)) (node (node (lf 50029725442067) (lf 15436914790) (lf 50029725442067) (lf 50029725442067)) (lf 11584825526706189451290) (lf 121510733389981) (lf 3244363)) (node (lf 10773348927599370633250) (lf 127008023060679) (lf 62129454243913) (lf 3539315)) (node (lf 1053937981860438178) (lf 6510223437) (lf 64329148424243) (lf 95667980976156))) (node (node (node (lf 82209907429036952849072136) (lf 131953878499386) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852204085) (lf 53332287234073) (lf 3326245)) (node (node (lf 1286173) (lf 133057014022256) (lf 1286173) (lf 1286173)) (lf 4094124077) (lf 53332555735073) (lf 3490135)) (node (lf 56628540203047) (lf 15638012103) (lf 9150666052578913616040) (lf 3441021)) (node (lf 15906250925) (lf 132506252353681) (lf 8121131093) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 15704342563) (lf 1335443) (lf 1335443)) (lf 62125695688745) (lf 133605361344659) (lf 16712016089)) (node (node (lf 29139004497941) (lf 16241942642) (lf 29139004497941) (lf 29139004497941)) (lf 1515577) (lf 12765570287955625001034) (lf 3424567)) (node (lf 2214830097) (lf 1597507) (lf 8634112179769926238370) (lf 3408231)) (node (lf 3288670247) (lf 7315529805) (lf 129207784521898) (lf 119856431841296))) (node (node (node (lf 40133852274697) (lf 15369355310) (lf 40133852274697) (lf 40133852274697)) (lf 1080961228892078224) (lf 14295916693) (lf 3162371)) (node (node (lf 14429905043) (lf 128657491050586) (lf 14429905043) (lf 14429905043)) (lf 136901614297269) (lf 6241869901) (lf 3506497)) (node (lf 123705863938193) (lf 1876169) (lf 1612345848116297798) (lf 3309933)) (node (lf 58827831877675) (lf 6376005707) (lf 62129722499121) (lf 117657945423896))) (node (node (node (lf 1140973579) (lf 131953610063926) (lf 1140973579) (lf 1140973579)) (lf 133603213631667) (lf 1777753) (lf 3375385)) (node (node (lf 10404224881745549475850) (lf 16108003440) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 102816351084699) (lf 1008927827197329564) (lf 3359055)) (node (lf 1417385) (lf 1035937878814244998) (lf 66528037642313) (lf 3252619)) (node (lf 3288703019) (lf 7584096337) (lf 1666395641519685682) (lf 13087506460))) (node (node (node (lf 7674638256168252850316) (lf 14362894422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622771) (lf 136903762043093) (lf 3162411)) (node (lf 85837127663781805736280084) (lf 499741) (lf 12986944728738600452128) (lf 3440987)) (node (lf 88859811084653856798556166) (lf 15638143177) (lf 59930564976683) (lf 3359103)) (node (lf 26941189349415) (lf 63228026200147) (lf 136905641320629) (lf 12483584058)))) (node (node (node (node (lf 2617368583) (lf 16241279011) (lf 2617368583) (lf 2617368583)) (lf 7583703085) (lf 1744981) (lf 7852499005)) (node (node (lf 954862087250813074) (lf 123159664394326) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825655833) (lf 120410684874907) (lf 3211577)) (node (lf 53328528744465) (lf 811075) (lf 827491) (lf 3539303)) (node (lf 7046832169) (lf 14027432139) (lf 7584194637) (lf 128652524994576))) (node (node (node (lf 2885804043) (lf 133052584837166) (lf 2885804043) (lf 2885804043)) (lf 63225878454323) (lf 14832803989) (lf 3293443)) (node (node (lf 14429905031) (lf 15033213024) (lf 14429905031) (lf 14429905031)) (lf 1116994424494424216) (lf 6510321693) (lf 3195205)) (node (lf 319523) (lf 1026937276964864194) (lf 128108608643271) (lf 3441009)) (node (lf 90067113590792198824411146) (lf 5033746447) (lf 1657386792527724592) (lf 15369175064))) (node (node (node (lf 3154239495) (lf 13087752250) (lf 3154239495) (lf 3154239495)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3490077)) (node (node (lf 102814874558611) (lf 16644874360) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 6510338135) (lf 3539279)) (node (lf 1876141) (lf 7047028807) (lf 108807751488355205353373736) (lf 3449251)) (node (lf 3288702989) (lf 53331750395921) (lf 134156727894194) (lf 10469810204))) (node (node (node (lf 3422773267) (lf 15033983072) (lf 3422773267) (lf 3422773267)) (lf 16443187381) (lf 123709622509721) (lf 3359023)) (node (lf 121508719763613) (lf 103916332548252) (lf 15101305041) (lf 3318163)) (node (lf 127005338443943) (lf 50032947060747) (lf 1630362445917274154) (lf 3473791)) (node (lf 1360113478899384334) (lf 63228026183699) (lf 2039929) (lf 1597603))))) (node (node (node (node (node (lf 155659) (lf 15033172003) (lf 155659) (lf 155659)) (lf 96768768688294) (lf 133605092925651) (lf 1693419988130267224)) (node (node (lf 14161191059) (lf 15435874371) (lf 14161191059) (lf 14161191059)) (lf 31339772796967) (lf 123709622395033) (lf 3211569)) (node (lf 8117414155484147122316) (lf 4094042145) (lf 1013430876934635680) (lf 3490145)) (node (lf 127005875364007) (lf 129207314784459) (lf 130307900137643) (lf 10939924496))) (node (node (node (lf 1171591) (lf 102266258800686) (lf 1171591) (lf 1171591)) (lf 97318524526737) (lf 6241853525) (lf 208914457788476)) (node (node (lf 1499289) (lf 131955757547606) (lf 1499289) (lf 1499289)) (lf 8120639541) (lf 120410617757850) (lf 3473723)) (node (lf 10805813393) (lf 630857) (lf 1908965) (lf 3342697)) (node (lf 15637749927) (lf 15906513101) (lf 132507057873069) (lf 10200834072))) (node (node (node (lf 42332338626571) (lf 117659958689846) (lf 42332338626571) (lf 42332338626571)) (lf 92487031301390908245950482) (lf 1540282755513507922) (lf 3514795)) (node (node (lf 10330573028833030774792) (lf 133055940280416) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1414163272303001642) (lf 123709890977997) (lf 3211591)) (node (lf 1400995) (lf 5839052807) (lf 127008761233574) (lf 3359091)) (node (lf 129205167038635) (lf 1504253957957533710) (lf 1085497268139327664) (lf 136349643374616))) (node (node (node (lf 95667176464518) (lf 15369453626) (lf 95667176464518) (lf 95667176464518)) (lf 4094074931) (lf 53332287332377) (lf 3227941)) (node (node (lf 14698373275) (lf 131957099724906) (lf 14698373275) (lf 14698373275)) (lf 4094124061) (lf 1843297) (lf 3359063)) (node (lf 56628003282983) (lf 5973286921) (lf 136904835915945) (lf 3375485)) (node (lf 11611234445) (lf 123709085556881) (lf 8121131123) (lf 133051376877596)))) (node (node (node (node (lf 1204359) (lf 1876131) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 133605361377491) (lf 16712114409)) (node (node (lf 12013756563) (lf 16107044931) (lf 12013756563) (lf 12013756563)) (lf 170427993702438) (lf 52233044189267) (lf 3309875)) (node (lf 1318945) (lf 175925887369248) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 1062978719843958954) (lf 9664225296))) (node (node (node (lf 1630343) (lf 119858445107246) (lf 1630343) (lf 1630343)) (lf 132503030849681) (lf 14564368595) (lf 2040033)) (node (node (lf 14429905049) (lf 14630559834) (lf 14429905049) (lf 14429905049)) (lf 66524279021593) (lf 6510321755) (lf 3408193)) (node (lf 15100813457) (lf 1745091) (lf 57731273482311) (lf 3506539)) (node (lf 15637749897) (lf 15906480269) (lf 1974385) (lf 102264782405656))) (node (node (node (lf 112161729937549) (lf 15369420854) (lf 112161729937549) (lf 112161729937549)) (lf 102816485367955) (lf 14564384979) (lf 3522833)) (node (node (lf 50031738724379) (lf 15704342629) (lf 50031738724379) (lf 50031738724379)) (lf 1414162721943142426) (lf 123709890928797) (lf 3293515)) (node (lf 1384611) (lf 127007083520135) (lf 62129454243881) (lf 3277173)) (node (lf 1053944578930204834) (lf 7583965261) (lf 63228563054643) (lf 100066027552796))) (node (node (node (lf 82209907429036952849055752) (lf 133053390143546) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7852236853) (lf 66526963769369) (lf 3162407)) (node (node (lf 33537319477275) (lf 136355548954736) (lf 33537319477275) (lf 33537319477275)) (lf 4094124061) (lf 53332287299617) (lf 3539287)) (node (lf 56628003266567) (lf 14564335817) (lf 1925227) (lf 3473789)) (node (lf 12684992653) (lf 1728595) (lf 8121131061) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 15704809578) (lf 1597587) (lf 1597587)) (lf 3288719377) (lf 8043744303020015894674) (lf 1121530463204868280)) (node (node (lf 10182981059645553156114) (lf 16643981379) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825655861) (lf 12765570287955625000986) (lf 3473719)) (node (lf 53328528777233) (lf 581699) (lf 8929260084949279064226) (lf 3424615)) (node (lf 3825541159) (lf 5436448781) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 84122371432583) (lf 126455514972206) (lf 84122371432583) (lf 84122371432583)) (lf 1466419) (lf 14832836821) (lf 3187075)) (node (node (lf 1499271) (lf 131956025983066) (lf 1499271) (lf 1499271)) (lf 136901614297257) (lf 6241869853) (lf 3522881)) (node (lf 123705863905425) (lf 1745101) (lf 1612345848116297766) (lf 3285391)) (node (lf 32438747488267) (lf 5436432399) (lf 62129454063665) (lf 119856968712216))) (node (node (node (lf 1140973575) (lf 133053121708086) (lf 1140973575) (lf 1140973575)) (lf 133602945163411) (lf 53332287348821) (lf 3522841)) (node (node (lf 10537361555) (lf 16241279077) (lf 10537361555) (lf 10537361555)) (lf 846779546229620890) (lf 1008927827197264028) (lf 3408207)) (node (lf 1482921) (lf 1646665) (lf 66528037642281) (lf 3375481)) (node (lf 4094009387) (lf 6510223377) (lf 1666395090623021106) (lf 117658213859356))) (node (node (node (lf 7674638256168252850312) (lf 14630469699) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058227) (lf 119311441764505) (lf 3244331)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 12986944728738332016672) (lf 3473755)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 58830516477995) (lf 3383707)) (node (lf 25841409253391) (lf 63228026216531) (lf 134706483601589) (lf 548899)))) (node (node (node (node (lf 4764852231) (lf 16241680498) (lf 4764852231) (lf 4764852231)) (lf 3288670225) (lf 5973385299) (lf 7315628093)) (node (node (lf 1253523) (lf 14362124374) (lf 1253523) (lf 1253523)) (lf 8120639543) (lf 120960977617098) (lf 3326265)) (node (lf 6509830169) (lf 1630403) (lf 860261) (lf 3178857)) (node (lf 7046897705) (lf 14832738507) (lf 7584194605) (lf 131951059927056))) (node (node (node (lf 5033287691) (lf 136351119769646) (lf 5033287691) (lf 5033287691)) (lf 32439284424723) (lf 9003002018649834406036) (lf 3326211)) (node (node (lf 963870386017157254) (lf 15369764960) (lf 963870386017157254) (lf 963870386017157254)) (lf 1531963) (lf 6241820701) (lf 3227973)) (node (lf 352291) (lf 1630279) (lf 127558852821190) (lf 3457393)) (node (lf 90068884478223274941366282) (lf 6375956495) (lf 1657386792259289136) (lf 126454038577176))) (node (node (node (lf 9731956871) (lf 117660227125306) (lf 9731956871) (lf 9731956871)) (lf 8929061900174174208146) (lf 53332287348761) (lf 3244321)) (node (node (lf 120407060603027) (lf 128658296356966) (lf 120407060603027) (lf 120407060603027)) (lf 102816283967642) (lf 794719) (lf 3162451)) (node (lf 1876149) (lf 4899528713) (lf 136905372803303) (lf 3506553)) (node (lf 7315267629) (lf 62128917192777) (lf 134156727763122) (lf 15369207836))) (node (node (node (lf 5570256915) (lf 827459) (lf 5570256915) (lf 5570256915)) (lf 12685058197) (lf 136903762043081) (lf 3440943)) (node (lf 6936696433977169445004) (lf 103916332482716) (lf 123709890896033) (lf 3375457)) (node (lf 100616656707719) (lf 7181393995) (lf 13355929156955920744490) (lf 3506559)) (node (lf 1360112928808026126) (lf 102157552558725185994768402) (lf 66528306077785) (lf 14362001443))))) (node (node (node (node (node (lf 548875) (lf 15033720928) (lf 548875) (lf 548875)) (lf 96768768688270) (lf 133605361361107) (lf 1693419988130267192)) (node (node (lf 1269907) (lf 15436636262) (lf 1269907) (lf 1269907)) (lf 1396146674501828646) (lf 9150593986187843240136) (lf 3244337)) (node (lf 1319067) (lf 3825606689) (lf 1859683) (lf 3514795)) (node (lf 127005338427527) (lf 119860459299010) (lf 129207851638955) (lf 95667175669776))) (node (node (node (lf 11208351879) (lf 11677491246) (lf 11208351879) (lf 11208351879)) (lf 132503030849709) (lf 7852466261) (lf 1711431637323710524)) (node (node (lf 1761433) (lf 133055269191766) (lf 1761433) (lf 1761433)) (lf 3825541145) (lf 1810525) (lf 3522875)) (node (lf 15100813469) (lf 11953940565911115726914) (lf 1941733) (lf 3359083)) (node (lf 12416589993) (lf 14027432077) (lf 130307900154029) (lf 10939990040))) (node (node (node (lf 24740957921293) (lf 119858981978166) (lf 24740957921293) (lf 24740957921293)) (lf 92487031319405306755432466) (lf 1540282755513507910) (lf 3547567)) (node (node (lf 7969822190145161560200) (lf 136354475212896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414163272303001626) (lf 123709890977949) (lf 3293511)) (node (lf 1466531) (lf 6912794631) (lf 1908841) (lf 3391859)) (node (lf 129205167055019) (lf 1504253957554880526) (lf 1990771) (lf 10469269532))) (node (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 4094107701) (lf 66526426865689) (lf 3260709)) (node (node (lf 120409073868947) (lf 133056611369066) (lf 120409073868947) (lf 120409073868947)) (lf 499771) (lf 53332555800657) (lf 3424599)) (node (lf 56628540153895) (lf 14027399367) (lf 132506789159081) (lf 3391869)) (node (lf 15906218155) (lf 123709085524113) (lf 7852679253) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 15435874339) (lf 1335431) (lf 1335431)) (lf 3288719405) (lf 120410953375891) (lf 16712114393)) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (lf 12282388647) (lf 51133398278219) (lf 3391797)) (node (lf 2214830105) (lf 175925618933792) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 129758144315562) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 123156980039726) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 14832804051) (lf 1974497)) (node (node (lf 1499283) (lf 15369715802) (lf 1499283) (lf 1499283)) (lf 94300641405253634983526424) (lf 53332555816989) (lf 3440961)) (node (lf 88521223381137) (lf 1679561) (lf 57731273482279) (lf 3539307)) (node (lf 1400875) (lf 8707854109071898132620) (lf 62129722695761) (lf 10201096216))) (node (node (node (lf 112161730035853) (lf 126456051843126) (lf 112161730035853) (lf 112161730035853)) (lf 133603213615283) (lf 14430134471) (lf 3178773)) (node (node (lf 50031738707987) (lf 15705350250) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 123709890863261) (lf 3342667)) (node (lf 1417379) (lf 127008023044231) (lf 66527500755017) (lf 3309941)) (node (lf 1053944579064422562) (lf 6510223433) (lf 1666395641519816786) (lf 102265050841116))) (node (node (node (lf 6493974569610265067656) (lf 136351925076026) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852171285) (lf 66526426767385) (lf 3211559)) (node (node (lf 51129505521691) (lf 136355683172466) (lf 51129505521691) (lf 51129505521691)) (lf 499765) (lf 12986944728738600517712) (lf 3359067)) (node (lf 56628540137479) (lf 15638077641) (lf 59930565173323) (lf 3506557)) (node (lf 15906349229) (lf 50033618231379) (lf 112434528969722038816768052) (lf 12215148598)))) (node (node (node (node (lf 106663500726406) (lf 16107044899) (lf 106663500726406) (lf 106663500726406)) (lf 7583703087) (lf 8929188018558074372242) (lf 7852630109)) (node (node (lf 99516339626131) (lf 16644595832) (lf 99516339626131) (lf 99516339626131)) (lf 66524279136309) (lf 12765570287955624935450) (lf 3506487)) (node (lf 6509830173) (lf 614467) (lf 8929278099347788546210) (lf 3457383)) (node (lf 7046766631) (lf 7315628109) (lf 7584194667) (lf 15369109520))) (node (node (node (lf 900812294652502150) (lf 128654538260526) (lf 900812294652502150) (lf 900812294652502150)) (lf 32439284441139) (lf 16443449557) (lf 3227907)) (node (node (lf 1761415) (lf 133055537627226) (lf 1761415) (lf 1761415)) (lf 136901614297241) (lf 6510321749) (lf 3547567)) (node (lf 1008894837687255184) (lf 1876173) (lf 1612345848116068390) (lf 3375473)) (node (lf 58827831894059) (lf 6376005703) (lf 1657386792527921232) (lf 123155503644696))) (node (node (node (lf 3154255887) (lf 136351656640566) (lf 3154255887) (lf 3154255887)) (lf 133603213598867) (lf 66526426882133) (lf 3244315)) (node (node (lf 12550643867) (lf 16242221170) (lf 12550643867) (lf 12550643867)) (lf 103366643826858) (lf 995415378645057692) (lf 3457359)) (node (lf 1876137) (lf 5436416071) (lf 108807456308923179341512744) (lf 3408249)) (node (lf 7315234859) (lf 7583965201) (lf 133605898215603) (lf 119857237147676))) (node (node (node (lf 1204243) (lf 14631329882) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 123709622509769) (lf 3309867)) (node (lf 121506840682651) (lf 103916399599773) (lf 123709890961617) (lf 3490139)) (node (lf 100617059377319) (lf 1663051) (lf 1630362445917470794) (lf 3408255)) (node (lf 1360113478899417126) (lf 50033618214931) (lf 136905641074869) (lf 1597475)))) (node (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (lf 7583703081) (lf 6241820755) (lf 208914994790492)) (node (node (lf 12282175635) (lf 15369683030) (lf 12282175635) (lf 12282175635)) (lf 66524279136297) (lf 120960977617050) (lf 3359035)) (node (lf 6509830161) (lf 1663171) (lf 893029) (lf 3211625)) (node (lf 11879653543) (lf 15906480331) (lf 7315497005) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 63225878470707) (lf 1761367) (lf 3350935)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 33539064487963) (lf 6241755165) (lf 3260741)) (node (lf 417827) (lf 5839069255) (lf 127558852821158) (lf 3482023)) (node (lf 90068884532266470469812234) (lf 1504253957957566534) (lf 16175177961) (lf 128653061865496))) (node (node (node (lf 96216999387271) (lf 119859250413626) (lf 96216999387271) (lf 96216999387271)) (lf 8929061901273685835922) (lf 66526426882121) (lf 3293473)) (node (node (lf 120409073885339) (lf 131956831289446) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 6376087639) (lf 3195219)) (node (lf 1026919682631073954) (lf 5973352521) (lf 132506789404873) (lf 3539321)) (node (lf 7315365933) (lf 53331750363153) (lf 1099011914909499570) (lf 126454307012636))) (node (node (node (lf 5570453523) (lf 1876035) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 119311441666201) (lf 3457327)) (node (lf 8117288054694580748428) (lf 103915929829532) (lf 15101304993) (lf 3408225)) (node (lf 127005875314855) (lf 6107521035) (lf 1630361895557480490) (lf 3539327)) (node (lf 97318524477583) (lf 102158438002440724053245970) (lf 66528306077753) (lf 14362632278))))) (node (node (node (node (node (lf 548883) (lf 1876003) (lf 548883) (lf 548883)) (lf 96768768655502) (lf 120410819158163) (lf 1693419988130136120)) (node (node (lf 1466515) (lf 15704342595) (lf 1466515) (lf 1466515)) (lf 170428060852274) (lf 9150593986187708924056) (lf 3162419)) (node (lf 1269903) (lf 175925887434800) (lf 63229100089443) (lf 3539297)) (node (lf 127005875298439) (lf 128656552321218) (lf 129758144512202) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 13087653934) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 5973385237) (lf 3129438)) (node (node (lf 12282175623) (lf 136353804124246) (lf 12282175623) (lf 12282175623)) (lf 8120639529) (lf 53332555817045) (lf 3350935)) (node (lf 10805780625) (lf 1646787) (lf 2007269) (lf 3391851)) (node (lf 15637815465) (lf 15906611405) (lf 1067481769849749676) (lf 95667712540696))) (node (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 102816619602099) (lf 1540282755446358086) (lf 3383707)) (node (node (lf 1269787) (lf 15435874405) (lf 1269787) (lf 1269787)) (lf 1414163272302936090) (lf 121510733455517) (lf 3162443)) (node (lf 1859747) (lf 98531217821732469624815622) (lf 66528037642343) (lf 3424627)) (node (lf 837765199746654370) (lf 1712209) (lf 64329148555315) (lf 10940022812))) (node (node (node (lf 44532435656719) (lf 128655343566906) (lf 44532435656719) (lf 44532435656719)) (lf 3825639445) (lf 66526963769417) (lf 3309861)) (node (node (lf 981886983818403986) (lf 136355146301546) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124085) (lf 53332555800609) (lf 3473751)) (node (lf 30239724199943) (lf 14564270279) (lf 8855486620552901755048) (lf 3416479)) (node (lf 12685025453) (lf 132505178546321) (lf 7852679221) (lf 11677319203)))) (node (node (node (node (lf 1597575) (lf 15436374118) (lf 1597575) (lf 1597575)) (lf 3288719401) (lf 133605092909203) (lf 136905641238745)) (node (node (lf 14161436819) (lf 16241279043) (lf 14161436819) (lf 14161436819)) (lf 101167352135846) (lf 50033349713947) (lf 3359031)) (node (lf 53328528777241) (lf 1441184869865881632) (lf 133606435250403) (lf 3359079)) (node (lf 1384489) (lf 6241787981) (lf 1062978719843958954) (lf 117657408552976))) (node (node (node (lf 22541666230281) (lf 11677769774) (lf 22541666230281) (lf 22541666230281)) (lf 132503030800529) (lf 16443416787) (lf 16644964576)) (node (node (lf 1761427) (lf 126458467762266) (lf 1761427) (lf 1761427)) (lf 101717107974297) (lf 6241869909) (lf 3473729)) (node (lf 123705863938201) (lf 1745097) (lf 57731273252903) (lf 3244397)) (node (lf 32438747504683) (lf 5436432455) (lf 62129722695729) (lf 13087473688))) (node (node (node (lf 1171471) (lf 128655075131446) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 118761685926086) (lf 3277077)) (node (node (lf 50031738707979) (lf 16107044965) (lf 50031738707979) (lf 50031738707979)) (lf 103916399583387) (lf 1008927827197329612) (lf 3391821)) (node (lf 1482915) (lf 963880284776317062) (lf 66527500754985) (lf 3342709)) (node (lf 1417261) (lf 7583965257) (lf 1666395641519816754) (lf 10469531676))) (node (node (node (lf 7674566190327676371080) (lf 14362001475) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 93091568025198314593337364) (lf 123709622509781) (lf 3309863)) (node (lf 51131384602653) (lf 499757) (lf 12986944728738600517664) (lf 3391835)) (node (lf 88858040197222780681601030) (lf 14027399305) (lf 59930565173291) (lf 3539325)) (node (lf 1433647) (lf 63227757764691) (lf 136905641320661) (lf 12482723875)))) (node (node (node (node (lf 1105927) (lf 16107462768) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 8929206032956583854226) (lf 7852630077)) (node (node (lf 99516339658901) (lf 119861129461846) (lf 99516339658901) (lf 99516339658901)) (lf 3825655849) (lf 12765570287405265141786) (lf 3522871)) (node (lf 2214797329) (lf 680003) (lf 1876069) (lf 3506535)) (node (lf 3825606697) (lf 100344827939109294114947084) (lf 7315742765) (lf 126453501706256))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 63225610018867) (lf 16443482325) (lf 3285391)) (node (node (lf 1761463) (lf 136354072559706) (lf 1761463) (lf 1761463)) (lf 136901614280857) (lf 6510321741) (lf 3178821)) (node (lf 1335331) (lf 1876181) (lf 1612345298024710182) (lf 3408241)) (node (lf 58827831861259) (lf 6376005647) (lf 1657386792527921200) (lf 10201374744))) (node (node (node (lf 3154239499) (lf 12482797626) (lf 3154239499) (lf 3154239499)) (lf 6863008549520194945170) (lf 53332287348809) (lf 3326235)) (node (node (lf 14698127515) (lf 16643981413) (lf 14698127515) (lf 14698127515)) (lf 103366643826842) (lf 6510338139) (lf 3490127)) (node (lf 1482925) (lf 5973286983) (lf 108807751456828358694338600) (lf 3424633)) (node (lf 4094042157) (lf 62128917192781) (lf 134156727894226) (lf 123155772080156))) (node (node (node (lf 5570207763) (lf 15033172035) (lf 5570207763) (lf 5570207763)) (lf 16443154611) (lf 136904298930391) (lf 3326251)) (node (lf 121508719730843) (lf 103916332548268) (lf 15101305049) (lf 3244381)) (node (lf 96218610196615) (lf 6107537483) (lf 1630362445917470762) (lf 3441023)) (node (lf 1360113478899417102) (lf 63227757748243) (lf 1117027413064843444) (lf 1335363)))) (node (node (node (node (lf 1122439) (lf 16644333688) (lf 1122439) (lf 1122439)) (lf 7583703057) (lf 7852433491) (lf 208914994790460)) (node (node (lf 14429659283) (lf 126458199326806) (lf 14429659283) (lf 14429659283)) (lf 66524279136281) (lf 120960977551514) (lf 3391803)) (node (lf 10625756950164750401552) (lf 1728707) (lf 958565) (lf 3228009)) (node (lf 12416524455) (lf 13758980237) (lf 110016382146554406048989228) (lf 136349106503696))) (node (node (node (lf 5033385995) (lf 12214362166) (lf 5033385995) (lf 5033385995)) (lf 63225610002451) (lf 48934106587207) (lf 3449251)) (node (node (lf 10330573015638421438472) (lf 128657893703776) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 33539064422427) (lf 105180088500219139439820828) (lf 3293509)) (node (lf 811043) (lf 6912811079) (lf 1044962122311188646) (lf 3506545)) (node (lf 102816082665643) (lf 1504246260973486094) (lf 16175177905) (lf 131951596797976))) (node (node (node (lf 11745239183) (lf 123157785346106) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 66526426882073) (lf 3178789)) (node (node (lf 12550627475) (lf 133056342933606) (lf 12550627475) (lf 12550627475)) (lf 4094124085) (lf 778331) (lf 3277139)) (node (lf 1368103) (lf 7047094345) (lf 132506789404841) (lf 3187075)) (node (lf 11879686315) (lf 62128917192721) (lf 133605831098546) (lf 128653330300956))) (node (node (node (lf 1220755) (lf 1597541) (lf 1220755) (lf 1220755)) (lf 9002857885867424759956) (lf 136903762043033) (lf 3506479)) (node (lf 8117414157133615939732) (lf 4094107697) (lf 15101272273) (lf 3440993)) (node (lf 127004935774343) (lf 7181262859) (lf 130307900334283) (lf 83572547584016)) (node (lf 96218744414351) (lf 102158438020455122562727954) (lf 66528305946681) (lf 14630469667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e12477c40b089d 0xef2478c21f042a 0x14ca479c3d109b6 0x16ea47ac139027e) (w 0x1dcc38748f791e2 0x23ee3ac867a91f3 0x23f645e85471189 0x1aca47fc7730d51)) (q (w 0x31c16b46b38c8a 0x240e3ac87569203 0x1d6439c49058d5a 0x87c18649078eae) (w 0x242e287853a9213 0x19e223ec47d0671 0x1d6437f490d8ee6 0x13cc488c757121f))) (q (q (w 0x151c30149138c0e 0x191c3b88626922b 0x24663b98752922f 0x1dc248dc7730df5) (w 0x189c37d891d8ee6 0x1a72490c4f3123f 0x190438a469d8ee6 0x1d4a492c5371247)) (q (w 0x249e313891d923a 0x19e2494c7530c09 0x2464347467991fe 0x24ae0d185689233) (w 0x1dc4496c7730e69 0x1cfc3828648925f 0x24c60e282088c93 0x1cd2499c16903e9)))) (q (q (q (w 0x94416a4935921a 0x24e610a830c926f 0x24ee45984ad0fc1 0x110249ec77b0c4d) (w 0x214084493f8676 0x250e06f82d69283 0xc842c3494584aa 0x38424e4947863a)) (q (w 0x252e0d4828e9293 0x16ea47bc54711ed 0x6142a0494d8c02 0x51412a8014929f) (w 0x1a1e3af868692a3 0x90e0a482430cbe 0xc1a4a9c29b0509 0x9e42fb495585ca))) (q (q (w 0x17ac173861e84f3 0x8442a985b692af 0x2566496870e8423 0x24024adc9070b6d) (w 0x9c412b490185ba 0x257634e86a884e3 0xc9437b87510d75 0x60c29e44bf897e)) (q (w 0x1d943b386fc8def 0x2586052882892bf 0x258e05180a51085 0x259643887fd0029) (w 0x259e42087ed0029 0x1c0a4b4c6470ec5 0x25b6358896b8e0a 0x1b5a4b7c73d0da9))))) (q (q (q (q (w 0x19fe33f86d78e0a 0x1aaa31fc63f0d21 0xc2c4b8c7650ece 0x25d606d801492e7) (w 0x1bec4bbc7730dd9 0x25ee3b3869e92f3 0x21643f8897510b9 0x21d4400801492eb)) (q (w 0x25d406e80d91003 0x25f64bb876292eb 0x201640288790029 0x1fc642c87f10029) (w 0x18f4360497f81a6 0x189a4c0c669064a 0x11cc23e49838eee 0x137c270889688fb))) (q (q (w 0x261e320867c930b 0x262626d84e11131 0x262e42184dd1089 0xce4405c80b0029) (w 0x263e0708014931b 0x264618e831f0935 0x2592347c7730d1d 0x24143034993814a)) (q (w 0x265e34786a8932b 0x190c34a49998512 0x266e3ac86e48c87 0x1d4c4cec7730dc5) (w 0x268639e8778933f 0x7e433ec6270cfa 0x1a0632286809347 0x2696421829b114d)))) (q (q (q (w 0x211c421845910a9 0x26a64ce86fa934f 0x23124d5c7670ec9 0x19824d6c8470536) (w 0x26be0a486990ec2 0x199412286370d11 0x22743fe815c8c6f 0x1ff635b83248d13)) (q (w 0x18f60a4863d0cd1 0x99e19282670d82 0x1762334c08b0029 0x524d8c5210a4e) (w 0x1fb642087ed0136 0x20024d9c96d0615 0x16324dac0e301be 0x143c2c449b7838a))) (q (q (w 0x26ee26c84f09373 0x1bba4dec7730da1 0x143c2ef46ef8ece 0x5e42af8540937f) (w 0x1a4647d86909383 0x189c18588ff0ee1 0x1f2247fc2f111f7 0xbc43ef49c385e2)) (q (w 0xc6c1908542938b 0x27262a38534938f 0x26be46b89af0559 0x272e3f488270029) (w 0x175a4e6c507117d 0x62a4e7c5210a4e 0x1c143bd418b8282 0x274e320873a93a3)))))) (q (q (q (q (q (w 0x275641484591075 0x275e3eb84b31151 0x27660f081ed0b19 0x276e29283a30b51) (w 0x1d4c4eec7730e49 0x16d4483860893bf 0x2786109830c920f 0x16da4f1c3eb0945)) (q (w 0x1d643a349e5926a 0x279e4ef86048e8f 0x1aa44f4c7730e85 0x27b64b8830893d7) (w 0xce24f7c9dd0ec5 0x8cc16a49f18802 0x1d0a4fac1ad13e7 0x2bc00a474392d2))) (q (q (w 0x14942d34969816a 0x16542a389068b4f 0x27de4d58754920f 0xb124fcc0e30211) (w 0x18c24aec30912ba 0x2432f89fb8ebe 0x151430249fd8292 0x2806235860693ff)) (q (w 0x7ea3a2c7670e89 0xa6c4734a03836a 0x7dc33c830a940b 0x18cc31880088cf3) (w 0x191c39285768c63 0x1c964d587368c67 0x182239bc5e30ba1 0x72a48cc2891232)))) (q (q (q (w 0xa6c3e14a0783be 0x6d441d4a098532 0xa6c4104a0b90da 0x283e26d8846941b) (w 0xa22508c0e30939 0x19143524a1382d2 0x280614f8a008c8b 0x144a50ac1690a6d)) (q (w 0x1a4a289c1470a42 0xa6c1864a178c82 0x286e2a386089433 0x1aba496c92d0da1) (w 0x6b410446418c82 0x2576171895c943b 0xc34320c6410e75 0x8f44ae4a1f8b72))) (q (q (w 0x288614d889492bb 0x7da511c23d0ba5 0x265c14349e593ca 0x1ca2513c309144b) (w 0x1a8e35187298e7a 0x28a60f081e70409 0x1c52515c19d0409 0x8f41624a17942e)) (q (w 0x1c9e3b38726945b 0x15da517c4db1009 0xb0a351c2c70d46 0x24d40fb4a318c8a) (w 0xc7418f84a2926b 0x1b6e3af86da9467 0xc941fd8a358d6e 0x1b1e3af86c6946f))))) (q (q (q (q (w 0x1e6a51cc0e10fe1 0x85451dc8370426 0x23c451d4a3d83de 0x28fe0af82889477) (w 0x128a520c5950c45 0x16542dc4a438816 0x291e3ac8712948b 0xce2524c4c30671)) (q (w 0xe6c24e4a4b8866 0x293e0ab8230949b 0x294623784750671 0x2922529c42d0671) (w 0x117c3034a498982 0x295e27e810894ab 0x285e29a8a170511 0x5252cc7290af1))) (q (q (w 0x20023d2c7af0f4a 0x137c4564a5b89be 0x191c3b1862294bb 0x244fd86b68c8f) (w 0x8ec4fe49fb864a 0x137c45b49fd846a 0x52e0a5801494bf 0x1eca530c4df1089)) (q (w 0x14142ec4a6389be 0x299e12882da94cb 0x17a44c0c9810291 0x13844144a698bd6) (w 0x20a426e882a94d7 0x208414c87a694db 0xa640b487ba94df 0x29be143828b14de)))) (q (q (q (w 0x1442538c12b0211 0x136c41645118a42 0x26ce4d984ee94e7 0x1346268833309a5) (w 0x1cfa269c3df09e5 0x10dc2eb4a758e0a 0x29e6202849d14ef 0x29ee28783411065)) (q (w 0x52253ec4c50939 0x293425146378c6e 0x29fe12885de949b 0x2a06313891d0c0d) (w 0x247c2774a838bc6 0x2a1e3778774950b 0x12ac544c6270922 0xaac0614a8b89ae))) (q (q (w 0xdf44fd402f805e 0xd942a042ab86ee 0xe1c24d4a8d86da 0x2a461788308951f) (w 0xb5a4cac9950611 0x191c3764a9381c6 0x178430146478922 0x1bb629d85d70a8a)) (q (w 0x128c54ac58505b5 0x16542ba4a9781c6 0x11144d484f29533 0xfd41f689fa9353) (w 0x14c42a5816e9537 0xc043034a9d8a6e 0x48c4a04a9f89de 0x2a8e25584949543))))))) (q (q (q (q (q (q (w 0x13ba515ca2b0411 0x1822552c49312f2 0x2aa63d38aa78552 0x16da53aca750e05) (w 0x5242a58aab843a 0xc9435f86f90cce 0x188c212826b05de 0x2ab639a87630c3a)) (q (w 0xc22557c2510bb1 0x2ace1768ab184d2 0x2ad627883030c45 0x2ace1768ab30c3d) (w 0x2ade2a483db0b69 0x2aaa55cc3d10b71 0x35c0844aab8aa6 0x2af62718a729577))) (q (q (w 0x2af455fc3d109e1 0x168c2b44abd8df6 0x2b062f985ef02ba 0x1f22321c6430dd1) (w 0x243c2774ac3895a 0xf442da490f8dca 0x2b1e2af853c958b 0xf342794ac982fa)) (q (w 0x2b362558a849597 0x274631389d10dd1 0x1dd43134acf888a 0x2b4e25c8a8495a3) (w 0x1dd63b287670ee9 0x2b5e30e8ad58c4e 0x13ba360c6c10649 0x1b942224ad98956)))) (q (q (q (w 0x187a56dc7770eb2 0x5fc5634add8ec6 0x14f2563c15d0b52 0x2b0429d8adf805a) (w 0x175c2f98ac702a2 0x159a563c3330a1e 0x1c52570c5a902a2 0x1c5629886271342)) (q (w 0x1e9a4d0c8370a8e 0x18a42b34ae38156 0x95c13881530c26 0x2b964b8862284e3) (w 0x2b32573c2e51045 0x1e9c26f8ae98236 0x11ce5288473105a 0x209c418844f08a2))) (q (q (w 0x46c4d44aeb8666 0x1d8c55a85b895db 0x1dc43b986fb0e6a 0x20dc1e884ab0c4e) (w 0x18a455ac4df0b26 0x1dc448d84ec95df 0xf4426f86270956 0x18ac416491b906e)) (q (w 0x14c2577caef15e3 0x1ba24acc5b512b2 0x137c5674af38e0a 0x1dd43114af58682) (w 0x275457a4af78c4e 0x1f2257dc82915f3 0x1de43134afd8966 0x20ca580c73d15ff))))) (q (q (q (q (w 0x2c0e31689a19342 0x1c52582c5d70a0a 0x151c0f285910a0a 0xccc41888370b52) (w 0x2ab2583c4df0c5a 0x1e140998503094a 0x16d41e383d50796 0x14c438787730e6a)) (q (w 0x20bc3f388250a8e 0x18b441b470f88a2 0xd045834b098e1e 0x2bec4168b079076) (w 0xd44575882915de 0x2bae419882b104e 0x189c16586450ef9 0xd461a8844e8597))) (q (q (w 0x2bbe3f48827131d 0x2b6a575caeb0946 0x209c1c24adb8682 0x19a424e4b0b8666) (w 0x175c2ef84371616 0x2bac2bf88270fd2 0x1c1c3598a9095d7 0x2c3608581089617)) (q (w 0x1df434bc6b50d2d 0xa7c587c627050e 0x2c4e015844e9623 0x209c199883108e5) (w 0x11ce58984511626 0x2a1257acaf51065 0x2bd44144b158236 0x2bd64158aeb08e6)))) (q (q (q (w 0x20ec58bc3411341 0x2af258cc62b0c5a 0x3543b987c9022a 0x7b431382d90ee2) (w 0x9c431488370b52 0x12ac19988310fd2 0x16f45704abd8bde 0x160455e82b50c26)) (q (w 0x17bc3d385d70bb6 0xccc41889d508b6 0x2bac23988290016 0x17bc5834abd88a2) (w 0x117458487a695c3 0xd04315883b08be 0x164c57085d70a0a 0x20cc57584731052))) (q (q (w 0x29b457a8abd105a 0x11ce4158aeb08e6 0x2b5a55ec76715a1 0x1812570c5e10956) (w 0x24765068627123a 0xb9431387750c3d 0x209c1c284728eeb 0x1db431144738666)) (q (w 0x45427787030e0a 0x13643e485931386 0xbac162476d905a 0xad4071827095eb) (w 0x16a40a885670c26 0x2c41887e90c52 0x1db44ea845b0f4e 0x20b458985db1052)))))) (q (q (q (q (q (w 0x131c2608433086e 0xccc251849b094a 0x2b3a138c47315d6 0x20a4239c34113aa) (w 0x1db641985ef0acf 0x247412887751045 0x20b431688370a8e 0x2c4c41d8a6b0eda)) (q (w 0x177c2f084350bde 0x164c138857f0bae 0x13b2138caeb1066 0x71a3b6c5b514ea) (w 0xb54411477585a2 0x5745648256959f 0x143c0f289510b52 0x2bae05287a69593))) (q (q (w 0x14f40be88211402 0x20dc2d1815d0abe 0x1d9c3aa86d311e6 0x1fa4255861d0eca) (w 0x622369c5931062 0x143c560853d051a 0x54431685a89403 0xdd4369882d1402)) (q (w 0xcec0438ac90b22 0x2b1c1998827089e 0x17cc2f087e91062 0x17bc41d85df086a) (w 0x1b4e138850f0bae 0x2b04500c34f0a75 0xa2a560c50f02a2 0x157c5004ac98d2e)))) (q (q (q (w 0x1b4c56085a902ba 0x2b1c19988271056 0x175c2f987e91062 0x29e2369c2710a1e) (w 0x2b1c2ef86d30cd2 0x20c43f482710a1e 0x2c4c1a84271904e 0x13b455b8aac86a3)) (q (w 0x1dc43b986fb0e6a 0x20bc3f388250c4e 0x113a334c833106e 0xf4433446d388a2) (w 0x12ac26b88370cd3 0x1684500c3890b26 0x20c441382710672 0x20845068b0e9583))) (q (q (w 0x1f240918100958f 0xb1447884b3018e 0x1d8c35285b70c46 0x1df43b986b50e6a) (w 0xbdc17286270ee2 0x2b1c12482511046 0x8cc315883b0a8e 0x137c41988370756)) (q (w 0xe9c2d28ac1105a 0x20c441383390b42 0x24721d5c59304e2 0x245248ec5470bc2) (w 0xa40c54ac7924e 0x2474583c28f0317 0x20ec13c85f702a6 0x137c1d585db0c56))))) (q (q (q (q (w 0xce42d08833106e 0x20b4418882704e2 0x54c0c543ab9582 0x126c415418b851e) (w 0xce41d3839d0756 0xeae418882704e2 0x14f40168951038d 0x5742fb85630a76)) (q (w 0x175c2ef859104ee 0xe742d283ab0a1e 0x20c43f482710672 0x164c3344271904e) (w 0xb9456743ab906e 0x175457b866985ba 0x16a425581e50b22 0x9c42c988311402))) (q (q (w 0x25843d3491d89ae 0x20b2500c43d08d6 0x3fc3e4491d923a 0x42c16e80c701d6) (w 0x1bc456c86230926 0x1dcc3ac86fb0ec6 0xd0422086e30dca 0x10b4414862913aa)) (q (w 0xce425584030862 0x209c418891d0b42 0x20cc13883eb0b26 0x2a2a075c82d09ae) (w 0x10c61ba827107d6 0x3aa378c3410881 0x1f22075c82d0862 0xeac25c843181ae)))) (q (q (q (w 0xe241d3849f09b2 0x20b42058829073a 0x20ac20283390b42 0x20c4413827101d6) (w 0x189a1d5c62b01d7 0x4cc3d3491d925e 0x2b0647882a9125f 0x1cd43a985b70c12)) (q (w 0x2ab40988afc959f 0x16d42db835d11e2 0x1dc43b98735159e 0x137c22585030c4e) (w 0x1f9c412840b1056 0x20cc41b8547105e 0x1d7c35b4ad98712 0x143435bc3250e12))) (q (q (w 0x245429883cf0bd2 0x1cd43a987170b6a 0x1b8c37487730e0a 0x1ba61a085470882) (w 0xf54385850d12b1 0x4cc35f87850df2 0x117c28183250f4e 0x1ba4228845d08aa)) (q (w 0x2b644148a6b0682 0x20941c483a70746 0x15ac2e2882f0fce 0x3ac13883eb0b26) (w 0xeac41d88370a8e 0x267456746e99066 0xdd43234ad98882 0x1f244e185910966)))))))) (q (q (q (q (q (q (q (w 0x1e9c387812f0a0a 0xd0456c845d08be 0x151c28185a903ca 0x100c5368829106e) (w 0x10ac21684051056 0x1ba441888270672 0x20cc07583ab1076 0x1c3e2c9827107d6)) (q (w 0xddc286845d0d6d 0xd041de89590882 0x1cf43b986e70da2 0xf1c2da873b0e6a) (w 0x20ac53688290e1e 0xce420c84050806 0x209441b85470dd2 0x209c418882f0fce))) (q (q (w 0xfac2c9856b0b8a 0x20cc1d5883b04e2 0x14c2075c0eb0c5a 0x4cc3c243ab8a8e) (w 0x1c3e1ba85908dd3 0x17c419c85a502b9 0x71c2c8473b885e 0xce41ce85a512b3)) (q (w 0x17c412485d895b3 0x16443ba849e8493 0xce41ce83a70b4a 0xc923bac50f080a) (w 0x2ad457846bb8d76 0x14f40bf8014956b 0x1dd42ec873b0ac6 0x1fa455a882b0822)))) (q (q (q (w 0x143c13888271062 0xb41a7473b81d6 0x15a455ac53b0a7a 0x151455a4afd82a2) (w 0x14ec49585429613 0x1a7e55e869e9257 0x11341384abd858e 0x2c7613e82d69637)) (q (w 0x23404785d90bee 0x209c3f4841315b2 0x24ac58d848904e2 0x1cec07588310a1e) (w 0xccc57e85a895b3 0x24ac58d882715b2 0x1cec07588310a1e 0x542b48ade95b3))) (q (q (w 0x1dd42ec85f702a6 0x2b6441584050822 0x20c43f4873b1256 0x3ac2878271104e) (w 0x9341c289588e77 0x143c55a855f02ba 0x1014201842f0bb2 0x1cec2d185a10672)) (q (w 0x9c441388310fd2 0xb0a075c0eb0a1e 0x1fa44b4427185ca 0x247c276473b904e) (w 0xd44228891a8eeb 0x29cc313491b904e 0x1c0c382877b09c6 0xd441e8845109da))))) (q (q (q (q (w 0xe0c24d84a514e6 0xce4271891b1056 0x1dee41b8831104e 0x1dec416847706a1) (w 0x2a6c223477b904e 0x1c2c286853702da 0xdf419286bf0df2 0x13b4479845708a6)) (q (w 0x1bec37287130daa 0x1de43b987590e7a 0xd0426c87710eee 0x2094372c62707a2) (w 0xe242b5882f0fce 0x20dc41888270672 0x20a426c88211066 0xcc037491b8956))) (q (q (w 0x13c3d38785131e 0xf0c22d810b0226 0x1bec36a84ed1376 0x1dc43bc87730e7a) (w 0x189c26c88270fd2 0xe843e4834107a2 0x126c25284c90752 0x246c4158a4d0706)) (q (w 0x20c4413833909b2 0x2bc44198829106e 0x126a019c77b0b8a 0x20ac037c3830986) (w 0x2a7400c85368743 0x1be4385866f0a1a 0x115c22983250d7e 0x1c4c36a84ed0786)))) (q (q (q (w 0x1dcc3ac873d0df6 0x20943b887770ef2 0xd0426c882f0fce 0x1b8c22243a987a2) (w 0x13b4337c6fb0ee6 0xf441a084d90e27 0x116c05187a68eef 0x20a441988370eee)) (q (w 0x1364313491b8956 0x126c25283a91052 0x171448d882b0706 0x209c19c83890ad6) (w 0x20dc3bd88291062 0x2bc401982811066 0x209437288208067 0x121a1d4c82f0fce))) (q (q (w 0xc92372c44f0156 0x1be419f877b8d7e 0x52428286670a62 0x17a42f581970bae) (w 0x245430485bb0bc2 0x1c143ad87170e7e 0x1db4276859b0e06 0x126a381c3d10a8e)) (q (w 0x1294255882b0706 0x29cc1a884510e06 0x20bc3f38825105a 0x209c19c83891066) (w 0xcc41d88371062 0x1d6e15487a68e7f 0x17da48dc5050bad 0x25662eb85df04ee)))))) (q (q (q (q (q (w 0xa7c493c9270c11 0x151c26f80b71042 0xe8441988371076 0xd4422884790f4e) (w 0x20c441383390e7e 0xd0438a43a18066 0x20dc41d854709ba 0xcc4ac85051066)) (q (w 0x1c561d088291062 0x20b453589d50e05 0xe0c24d84a50986 0x20941d087151056) (w 0xe24419882f0fce 0x20dc41888270672 0xc22019c0331076 0xca1d0c2a9021a))) (q (q (w 0x27c3d347038c52 0x10f44b0471588d6 0x1cfe4138351090e 0x1c0c419882d15f6) (w 0x1c4a381c0330c5a 0x18a439f47138682 0x20ac1c1849b0986 0x20c441383390e06)) (q (w 0x28d4192473f8066 0x13bc1a0866e92c3 0x1cfc4148a6b13aa 0x130c3e4882d022a) (w 0xe0c24d84a50992 0xcc381882b0c52 0x20cc41888270672 0x19be23883508067)))) (q (q (q (w 0x1c1437a4703904e 0x23cc1bb83a88deb 0x9c441182510682 0x15ac2e2858d035a) (w 0x12ac41b823301d6 0x1df435a86a5105a 0x189c3bc873d0daa 0x29b431488331052)) (q (w 0xccc41383850912 0x176c381862b0912 0x208a138c0330bde 0x6b406382d10596) (w 0xea6119858d0946 0x23cc352cb010da9 0x176c1d483750682 0x19bc41484d90bde))) (q (q (w 0x18ac314882d106e 0x3ac41382711056 0x20da138c0331066 0x12ac3bb43a9958e) (w 0xea61d488328cdf 0xd4236ac82706a1 0x29cc535870388de 0x2be4416473d904e)) (q (w 0x20cc41d83411606 0x2c2c277473f9052 0x1414138873e8eef 0xe142c3473f8bae) (w 0x25a628289a08ef3 0x20cc41383410ef2 0x1664258861c931f 0x3ac316898e946b))))) (q (q (q (q (w 0x1224138883b0666 0x1d54301498f8066 0x1d942e187670a8a 0x7740ae8621045e) (w 0x1be4398859f039e 0xf4c19287850d7e 0x1c4c1e383cd0792 0x1fa4412866f106e)) (q (w 0x12ac2b58831105e 0x263c41689d515c2 0x3ac39f85e10be6 0x9c441d80330832) (w 0xb12337c8291066 0x209c38146bf8d3e 0x2ba43d347138066 0x20c436a845108fa))) (q (q (w 0x20b40198333104e 0x2b8a337c66f0e26 0x2c1236aca0d0552 0x189a389c8330682) (w 0x11cc416473f95b6 0x20cc138883b0e26 0x1ba428144739052 0xef2374c3c707aa)) (q (w 0x4ac3c246a58d4a 0x1a941e383d50a06 0x20cc1a0862d106e 0x1c4e39f88328d4b) (w 0xdd4352882d13aa 0xcc23984370936 0x20a4337882b04e2 0x1a96228873e88e7)))) (q (q (q (w 0x11ce419882908e6 0x1aa406e8ae70611 0x1dc425c87730f92 0xaa408d8627150a) (w 0x10cc23e849d0f4e 0x209c418835108a2 0x20b4138883b0666 0x19bc41584730e06)) (q (w 0xcc39e88270066 0x189c54384928067 0x11ce1a083bc84e3 0x2bf2337c34111e5) (w 0xb4400a81c71626 0x17bc1c2849d0116 0x175c1998435086e 0x7840e3473d8bbe))) (q (q (w 0x18b439e42cd859a 0x1cf641388310fd2 0x20c439e862b12b1 0xcc4dc850f0b0e) (w 0x1514301473d81d6 0x20ec4138ab513aa 0x1d9604380148eab 0x1d6435082e50591)) (q (w 0x208c58987550eae 0x31c04582d1002a 0x6b441387e914f2 0x10d42ef82330bc2) (w 0x209c1c285d70bde 0x161c4dc882d0666 0x1cf401980eb0a1e 0x13b40818ac28593))))))) (q (q (q (q (q (q (w 0x5438a808b0102 0x1bec3a98755069a 0xcec47986d10ee6 0x20c43f4883b1256) (w 0x20641b83d1104e 0x182c29e80290ec9 0x175c2f088270102 0x2063f485df059a)) (q (w 0x29cc040862912b1 0xe0c1cd839f1056 0x1cf441682c90672 0x161c1ba88271062) (w 0x3ac01989b90a1e 0x20615489948067 0x1de2164c2990619 0xcc07588270baa))) (q (q (w 0x1dcc37184428da3 0x268441d46e38ea6 0x20ca38ac62b0c5a 0x141453688291632) (w 0xce421786d10bb2 0x1b4601988271062 0x1442289c3210a25 0x51412d4511828e)) (q (w 0x6260a0818884b7 0x1452209c31f0825 0xc6c1a74515828e 0x9660a28258869f) (w 0x71a20bc31f082d 0x50c0e541c78286 0x7260a181c88397 0x10521c2c31d0709)))) (q (q (q (w 0x5040c64415863e 0x9760a2825c831b 0x9e212bc14504ad 0x149c2fb42798a4e) (w 0x7360a181cc8bef 0x15a21c3c31d070d 0x14942d445698a46 0x1cf60a18a068b53)) (q (w 0x6ea166c1450599 0x146c2aa41bb8276 0xd1e18983468aab 0x6f21c0c3150701) (w 0x146c2ab41bd8276 0x156628d85588aaf 0x9122f6c51f0bd9 0x4f41204245827a))) (q (q (w 0x5be09c816e8483 0xffa2cfc51d0b3d 0xc5c1fd43ff862e 0xff618b83fc87f7) (w 0x5ca0dcc13b0371 0x4e40b841738272 0x142e09f850a82e3 0x1432284c13f0a11)) (q (w 0x135c551450d827e 0x90e09e82428eab 0x26a23abc81d135d 0xc54155475989b2) (w 0x1d9626b8acc8557 0x2a923b8c3171535 0x116c576477389ae 0x18e631c80088fd3))))) (q (q (q (q (w 0x2231dc63b0011 0x197c0a440098c6a 0x197e33081488c6b 0x522330c6630291) (w 0x199c0a446638cca 0x9be346826e8293 0xc92332c6b90649 0x1b3c1cb43258d7a)) (q (w 0x189e3be8626872f 0xe5a137c76704dd 0x1c1432c43978ece 0x192e35a864a8cb3) (w 0x1c22329c6b50ca5 0x1d7c33546678ebe 0x19c63af86708cd7 0x197a346c7610db9))) (q (q (w 0x1d84332465f8ec2 0x1ad63a8871e8ccb 0x1982004c7510011 0x1d4435d46618ea2) (w 0x198e39986628d73 0x1972192c7330649 0x1be4362465d8df2 0x1af637c86ca8d77)) (q (w 0x1dea31cc6f90c71 0x1a9c32b46c58df2 0x19de35386768caf 0x18ea34dc6a70d35) (w 0x50400a463b8d4e 0x53e0a780148283 0x520a3c1470029 0x50c00a4137826e)))) (q (q (q (w 0x5160a280148287 0x520a6c14d0029 0x202400a46a78fee 0x1b3e40780148d97) (w 0x5236ec81b0029 0x1f1c00a46f9902e 0x1c2640f80148e0b 0x5238fc8130029)) (q (w 0x340ae40158f06 0x46008815c801b 0x142a0aec7f902b9 0xc64284450b8632) (w 0x143618c850c8a13 0x1422285c5190a15 0x146428645098a32 0x1cce440880a8a1b))) (q (q (w 0x14523a8c3210a21 0xc840a345158a42 0x4de3fa8136828f 0x1b2a353c3110d4d) (w 0x22040ae46cb90fe 0x1b3e44286ce82bb 0x1be236ec8910db9 0x1f4438246f9911a)) (q (w 0x1c2644a87088e0b 0x5238fc8890e3d 0x101436840158f1a 0x209c01983390806) (w 0x115436246d19062 0x1d86220875f88ba 0x260c286899b0e16 0x18b4315883b1342)))))) (q (q (q (q (q (w 0x15ac2e28825105e 0xcc368838907d6 0x20cc53688290682 0xf1c1f188f68ecf) (w 0x40c13a80988ef7 0x12cc06387c9025e 0x124424b82cd0a06 0x16241ba839f0736)) (q (w 0xccc1f585d50b0e 0x324155427589be 0x133424884930f92 0xb363f3882f094a) (w 0xc2430b86191559 0x109416685030216 0xd1436a86090c0a 0x176428289a1067e))) (q (q (w 0x1f9c412882f04ea 0x245c2a3838907d6 0x189c3598ad10dde 0x274c3bd89831206) (w 0x20dc20784df15fe 0x11e455442759066 0x260c481827508a2 0x137c41988370a8e)) (q (w 0x178436a860484eb 0x151c4c1890304ea 0x18b431588371076 0xcc26f80eb1066) (w 0x9d641587670da2 0xe0c2c385050e29 0x20a42c38a7b14d6 0x3ac13a840b0706)))) (q (q (q (w 0xe1213ac6d10066 0x104a166c339080a 0xe7e0478145069a 0x14f4046802d0281) (w 0x9f42b481c705ae 0x17642fb815302ae 0x18b4315892b073e 0x209c16683330706)) (q (w 0x161c4dc80331062 0x9d613a80eb0a1e 0x11ca166c1290f4d 0x1b461e3847386f6) (w 0x1b4238ac0cb15e9 0x1812368caff12de 0x1d4c2db861f05fe 0x2b4448b89d31356))) (q (q (w 0x1a5c537476795fe 0x29430288210eba 0x1d9c53686d5016e 0x8cc2f085470b2a) (w 0x177c2eb88371076 0x20cc288862d0c56 0x1df613a8835104e 0x20a413a86d11069)) (q (w 0x209c41883390806 0x24bc47846d19066 0x274c56785b708be 0x1b4457f89170a06) (w 0x20dc41d85950a8e 0x20a4536862d0c56 0x1df421684030856 0x9d441a88331056))))) (q (q (q (q (w 0x1b4641388310672 0x1b4420284c1151d 0x9d441388310672 0x1df600681448da3) (w 0x125a3c1c4df1055 0xb8c18447c786f6 0x1fe63778ad08fef 0x2602404c37b1511)) (q (w 0xaa4186480b86ba 0x15342a78980901f 0x205e01180ba9027 0xb6c16b81e10391) (w 0x1aa240fc08d1037 0x2404249498f922e 0x2b443b186ef0c42 0x24742dc49a1922e))) (q (q (w 0x26be15f85789353 0x1822345c6390d15 0x104c360835d0daa 0x86410e808f0c7a) (w 0x17a42da85b70bb2 0x1cd43a985e10bd6 0x209441789170ece 0x165426f85470fce)) (q (w 0x18ac41b883b12b2 0x1444418882b0c5a 0x9d441a8833104e 0x281e36883890666) (w 0x2472371c6e30c0d 0x522536c77b14d6 0x16dc3af8219043a 0x1d9c39a8acf0bd6)))) (q (q (q (w 0x1f9c412882f122e 0x140c228844094df 0xd0449e8a6f15e6 0x151c4148a6d14d6) (w 0x20ec2ca83eb0816 0x18b43158959106e 0xccc1c48a070986 0x209c28888310da2)) (q (w 0x1b4613a88351066 0x177a503c42d14ed 0x2bfa217c5d9085e 0x20d441b8a990e52) (w 0x100c547882a94db 0x29be4138a6b09be 0xdec31189ef1531 0x281c41589c30a0a))) (q (q (w 0x165425284c10996 0x17842a2876694e7 0x29b428285d7156a 0x20d42ca883b104e) (w 0x18b45364a77906e 0x2a26146853c950f 0x2c3c3b388210a8a 0x10bc2eb85e10466)) (q (w 0x29dc36a8a870a0a 0x20ec547882b06f6 0x20dc53985950c56 0x209c41883390c5a) (w 0x29de13a88350da2 0xd3a543c50514d9 0xdec543892b0056 0x20c420284031056))))))))) (q (q (q (q (q (q (q (q (w 0x20d4368862d0c56 0x20c419c8a7704ea 0x23c42dc4a77904e 0x2a76177863c9537) (w 0x2a8e47889c30615 0x29dc41a8a7314dd 0xce413a862d106e 0x24aa537c8271062)) (q (w 0x1b5c28283bd0676 0x29ce418893d14da 0x29de1a1833d13f5 0x2a9605980ad028d) (w 0x2aa62a985511301 0x246a561c91d0b69 0x274c2dc491b87d6 0xcec282892a959b))) (q (q (w 0x26f44ee83bd0aea 0xf8c47885b90e6a 0x14142ba4acf878e 0xfac3b1895913ba) (w 0x13344e186470c46 0x2b661998831094a 0x23c415483d5143d 0x4bc09887a70f0a)) (q (w 0x23c41854a1f8216 0x188c3b7812b0d66 0x287c3e489c30966 0x2b3c56c85030216) (w 0x18ac41b883b0b2a 0x1b44418837b0c5a 0x287e13a883514de 0x104a567c5051611)))) (q (q (q (w 0x9ec04c4ad9811e 0x9ee07e810100fe 0x24fa56dc98f0619 0x14144ac892b07d6) (w 0x2bcc1bd8a99127f 0x20a4568893d0e4e 0x272a570c8371062 0x1cec5704ae3816a)) (q (w 0x29bc19986d10c56 0x9d441a8a1f08a2 0xc344828608943f 0x2b9e1f585da95c3) (w 0x16e250fc62d143d 0x6c44c04ae987aa 0x29961198a6495db 0x20d441b859515ed))) (q (q (w 0x29ce1bd8a7295e3 0x23c44d4c5951351 0xf1c1f183e1106e 0xf865378275106a) (w 0x16d431e83cf0d81 0xa8c25d85fd0432 0x188c30f830b054e 0x20bc3e489c31522)) (q (w 0x2bde2ca87e7104a 0x87410c8a690c3d 0xebc0d685b90cd2 0x175419e85750aee) (w 0x110419d892b0a0a 0x20bc418849b07d6 0x165441d87e7104a 0x24fc5364a69906e))))) (q (q (q (q (w 0x20a44188a6906ea 0x1cd456889ab0e4e 0x20d449e8af3122e 0x42c0978af6927f) (w 0x114422f85030f4e 0x26ac3548735127e 0x1b444148ad1122e 0x20ac26183890666)) (q (w 0xf8441d8a6f143e 0x9d441a862d106e 0xb9406e882287c3 0x1b4654883090f92) (w 0xaa4368810d0861 0x25641ba8a868863 0x18b41f0840b0936 0x130c19982751062))) (q (q (w 0x9d65378a1f1056 0xf8606383eb0939 0x9d2368c3990935 0x38457142758c56) (w 0x1e0c535840b149a 0xf0a13aca6f04ea 0xaaa49fc053068a 0x137c249849507f2)) (q (w 0x29a619d83bc943f 0x270c537cad50c41 0xc2257bc4a515c7 0x25f42494af98d66) (w 0x20ec2f18af692fb 0xce426582751072 0x13043c188271062 0x2bde41388310672)))) (q (q (q (w 0x191e2ca837b0c8d 0xc2257bc62b15ed 0x25f43104afb931e 0x124a4bec2eb0196) (w 0x1c5631087150b92 0x2bf62da892d0779 0x17422e4c5c90c41 0x2b444d087450466)) (q (w 0x7943878afc9343 0xd043bc85930b52 0x209c41985130a8e 0xcec3b0470f906e) (w 0x1414284892b0e16 0x24f43a28af30b9a 0x28d23b0c52915a2 0x1c3c48b87610ec6))) (q (q (w 0x1224412882f1062 0x178c1f9856b106e 0xf1c41d82751072 0x28d62c985868e1f) (w 0x173430e83750a0a 0x25dc4f489ab0922 0x140a57ec6a90d56 0xb32387caf70e1e)) (q (w 0x2bf4478830f0552 0x1f244e184b30256 0x178c387810b024a 0x9d441c883b07e6) (w 0x25cc31042cd906e 0x1c3e2f184b305e2 0xfac2468a69089d 0x794334861e92e7)))))) (q (q (q (q (q (w 0x14143bc85930b52 0x209c2e885cd0466 0x2aa430246698912 0x1b5417682ef0b32) (w 0x19a44b986210c3a 0x1d4c3b187450dae 0x20bc48b8ad1127a 0xce420c87e7104a)) (q (w 0x178c41b88271062 0x140c1e382751072 0x444387497395ee 0x29a60f285a88e1f) (w 0x25cc4144afd8b22 0x23c24b9c83b059a 0x2a4418687c90262 0x42c48b86a90daa))) (q (q (w 0xb344148973106e 0x24ac41942cd9076 0x151c55a883292e7 0x20ca580c7670a8a) (w 0xf1c3b3854714e6 0x20e42f18af70a06 0x20dc2ca883b04ea 0x1892581c2cd106a)) (q (w 0x23c418784b312e2 0x4ac15487c91386 0x42c09487a7024a 0x20d42f185951606) (w 0x9d441c883b059a 0x940a042cd906e 0xaa42f186e28c4b 0x12043d384511076)))) (q (q (q (w 0xb34237882907e6 0x20e441388310672 0xa7c37142cd84ea 0x25c636287208dc7) (w 0x2b3e2e68acf0c05 0x1cc2166c62d0599 0x1cc60ee859f0d8a 0x2c0e32f871d0aa9)) (q (w 0x141c48a89df1531 0x263c21849df8bc6 0x2c2604289ca960b 0x29c0a04b0b9626) (w 0xa44506828f010a 0x173c21f82331506 0x20cc49585050b9a 0xef43d3833b0682))) (q (q (w 0x126c24e8375160a 0x1d1c2f18831104e 0x20ec49e86d71306 0x8f405388209633) (w 0x2c6e06e88231396 0x164c2ca85871069 0x126458d89c30c3e 0xcec1a089729637)) (q (w 0x2c6c3d349739062 0x11041ba845f093e 0x17342828973077a 0x2c641f584070ba2) (w 0x1d8c4cd87470dae 0xce448b8983127a 0x178c41b88271062 0x9d441c83c71076))))) (q (q (q (q (w 0xb344158af70a06 0x2c4c584849c92e7 0x23fa58dc4011633 0x4943e48a911582) (w 0x20dc41d89170d52 0x2c6c41489730216 0x2bdc41388310672 0x25ce31682cd1056)) (q (w 0x12043d38b050939 0xb3441589730856 0x2bdc41388310672 0x2c6c53542cd9076) (w 0x11bc53544818f06 0x20c419c82cd0902 0x25f2166caf7104e 0x16644c044818966))) (q (q (w 0x16542da47838b36 0x25f631582cc92e7 0xfac535c3750935 0x266c36b8447077a) (w 0x1c52560c983127a 0x1e9a38ac4b30196 0x42c09788f1101e 0x8cc16b480f8262)) (q (w 0x1d1c4818ace95ef 0x2b3e41383a91306 0xff258dc1151365 0xebc27643fd92c2) (w 0x1bbc4b584410922 0x260c568893d1336 0xd1e00d834692c3 0x15523bac3d10ee9)))) (q (q (q (w 0x2c7e54086030336 0x1242590c3f312c1 0xdd42484b2387d6 0xcc28783eb0b0e) (w 0x2c9e0d689b8964b 0xf041de86c3068d 0x1b0e23384e50cca 0x1812594c11b0611)) (q (w 0x2cae2a985bb032e 0x2752596c5950c39 0xfcc2214a019402 0xcec1f5844e965f) (w 0x105a598c8f30922 0x1e1220bc44f0112 0x42c27883d3024e 0x167e397859e9667))) (q (q (w 0x14ea397ca011075 0x188259ac3490aba 0x1cbc54fc5e3153e 0x2b444b589031356) (w 0x2cde41d893d1306 0x2cda575c11b15d5 0xd2429d4b378956 0x2cee19687789673)) (q (w 0xef259ac50f1669 0x2c921a3c3c1068e 0x1224413850f1676 0x2cee5758a84964b) (w 0x143c4ac4b3d8e5e 0x3ac1978713167f 0xfac59b88391062 0x1cbc59e882912c2))))))) (q (q (q (q (q (q (w 0x2d061a184448e27 0xf41e683c90ee2 0x25ac24a857909da 0x24f44cd86ef0e4e) (w 0x20d41bd898315a2 0x1f9c41785930e26 0x1cbc59e882912c2 0x1cfc28788328e27)) (q (w 0x209c019832d0ef2 0x25841f588390912 0x15f41a0850a9687 0x18c401b803d078a) (w 0x1b143fe870b1682 0x125427683cd0792 0x1bbc39386d712d6 0x260c568893d1336))) (q (q (w 0x1c4c5a1883506f6 0x20a44b083f507da 0x1f9c412882f167a 0x161a389c72f166e) (w 0x12ac389472f8a1e 0x258657584f28e27 0x2cde1c7838d0779 0x143c41a8a6b0ae9)) (q (w 0x260c48183eb0dda 0x20e44158ad10e4e 0x157448546ed8676 0xcf42224a6b81d6) (w 0x2d0e06b849c967b 0x2c7e4c18903163d 0x2c7c30a86ed0885 0x1c74385850b088a)))) (q (q (q (w 0x129441786650d8a 0x266c59e88330b56 0x1bb625b88251306 0x1996332871d163d) (w 0x1bb425b85e3167a 0x1c4c41d8825105e 0x159c2d589d51052 0x159e25a89831336)) (q (w 0x209c19c84050065 0x2244e546ed9062 0x16e40eb861e968b 0x173c13081490b36) (w 0x1544362870b0a12 0x178c5418b2b0c06 0x26ac4c189030e8e 0x2d1e57f89d315a2))) (q (q (w 0x2d262da86150c05 0x20e4222833b1215 0x2094417856b168e 0x20cc4c1899b0fce) (w 0x2d361828a829697 0x7440a489570371 0x142c536857706fe 0x20d42ca85b9169a)) (q (w 0x1c9c3f3882f1696 0x2bfc4e98ad11356 0x19cc2a3870b106e 0x154c2a886b90d8a) (w 0x12dc25a8b490a8a 0x260c4818825105e 0x25ac2798aff13a6 0x159c41b83d1127a))))) (q (q (q (q (w 0x159e41d882913aa 0x173c2e6807d07f5 0x102c59a803293ab 0xe0c23e8b0a9693) (w 0x20c4413849b093a 0x16841c1858688fb 0x2d2e20689ca8b43 0xf344b04b4f8936)) (q (w 0x209441785e30cca 0x14a42d5893d12d6 0x272c054848692c3 0xcb419980db1616) (w 0x102c5a48a8f093a 0x20ec41389611072 0x20ac2b384a509c6 0x1f2425a84b70e26))) (q (q (w 0x76c18549618972 0xa8c0a482ef0c3e 0x2c2e3f3882f09d2 0xf0c1de803b0701) (w 0x275429585070077 0x1ff436486db1616 0x153c2a686b90d8a 0x20bc54185e30c06)) (q (w 0x1d1c31386b3104a 0x2b444d589831206 0x12d425b893d0dae 0x12942058b428703) (w 0x1992585c4b90f92 0x20bc1e683d10702 0x178c25a84b7104a 0x25841c088328ccb)))) (q (q (q (w 0x2c2c41c843d1076 0xe06389882b0ace 0x2d1c2ca8b4d0b71 0x13cc1c08837122a) (w 0x2c2c41c85e30cca 0x209441784b7096a 0x1c4c415883b0fce 0x260c4818567087a)) (q (w 0x2bfc4e9893d12d6 0xdd40548b4e8703 0x10f4412882f0d86 0x129423587a708c2) (w 0x11f40548b4a8ccb 0x1e9c3328507106a 0x12dc41584a508d6 0x24f43a386d713aa))) (q (q (w 0x178c3fe86db1306 0x10f4412882f096e 0x15d223ec46108ce 0x159a332c395071a) (w 0x20ec1c0871308fa 0x1b0e2058b1888fb 0x1144361847d1071 0x20ac25285670702)) (q (w 0x25ac54f43818e26 0x2b4449e89031356 0x11f61c0883b1306 0x1bb22b3c63d0e45) (w 0x157439789158706 0x11124b0c90b14d6 0x20a441589610676 0x258641b88331072)))))) (q (q (q (q (q (w 0x1c8c2cb82650c79 0x187431086030336 0x260c4818a81163e 0xc1a535cad11356) (w 0x52415386090332 0xebc2ba86170b2e 0x1b14385850b088a 0x20d453585eb0bd2)) (q (w 0x1f9c412882f12c2 0x1dd441487131076 0x266c31386b308fa 0x2b4439389831206) (w 0x25ac27683c9079a 0x18821d7c381127a 0x2b444d58a810602 0xebc1a0844488fb))) (q (q (w 0xebe4c1899b1052 0x2cea389c349089d 0x13ba1c0c3af0702 0x25b427743af92be) (w 0xcbc019495f8612 0xe024b0c831167e 0x2cb21c0c83b1402 0x26c4e54a018bc6)) (q (w 0x79419685a894d7 0x143c397859101d6 0xcec2a2890a953f 0x150c1b4853c9633) (w 0x2c6e1718b1a963f 0x1de2596c27d0bed 0x2cee287872f0736 0xb645a1c27304b1)))) (q (q (q (w 0x1aa41864b4985b6 0x127c04684149697 0x130c1c1806f169b 0x61c5844b4f8666) (w 0x180c2a28541141a 0x12742f183a91502 0x20b431689831206 0x187a506c83b0702)) (q (w 0x1d7c31e859905d2 0x142411c870b0e1a 0xd0421f85cd0ba2 0x1e9c37483bd1656) (w 0x2094417845108be 0x2c225a8c5e30fce 0x2d441d48a0d0696 0x240c4d586d713a6))) (q (q (w 0x2b4449e8aff0e8e 0xdd431688371306 0x178c414849d0936 0x20b4166856b1076) (w 0xbac537434b8702 0x178c25284c50f92 0x28361c0882d1076 0x2c261c0862d1059)) (q (w 0x1b5c4e98b510885 0x266c3a389031356 0x260c568893d15fe 0x127c1ba8b09106e) (w 0xd2c1f58415011a 0x2d3c166832f141a 0x20e44148381105a 0x140a1a5c56b1076))))) (q (q (q (q (w 0x1d8422888330ef6 0x49457f89d3159e 0x25f41c48b09106e 0x20b4412882f1062) (w 0x15ac41d85e30702 0x1d86414882b07e6 0x2b443a389ab0cd1 0x1d84196862d1306)) (q (w 0x20a441583f30bc6 0x1f2441d8381105a 0xfcc2f184810ec3 0x120641d88291056) (w 0x174424982bd0c41 0x2b443a386ef1356 0xfcc24084a51306 0x178c414834b1056))) (q (q (w 0x187a15ec83b1072 0x2c2441b859505ca 0x26ac41d88390bc6 0x208c15e883515a2) (w 0x180c58c8440857b 0x12fc22a841d0752 0x20bc30f86210b32 0x20b413a8353104a)) (q (w 0x14ec419434b906e 0x29ec1d4c3410a8a 0xf2c59b85b50676 0x20944178615097e) (w 0x1224416827506a6 0x87415389548903 0x29ee2d78604941b 0x1b0431e82a3060e)))) (q (q (q (w 0xd2c2cd85990976 0x2094417861f0c42 0x20b413a83530fce 0x17f42db434b906e) (w 0x1b0431e821912aa 0x1e0c3118481097a 0x28341a585eb0bd2 0x26ac36b89d305ca)) (q (w 0x2bfc359899b1206 0x189c4c18ad1127a 0x20944178b09106e 0xd4c414883b0fce) (w 0xe04416848904ea 0x141419d83a88697 0xf2c3328b370b6a 0xb1c076830a8753))) (q (q (w 0x1b0431e81b10432 0x187c21483a9097e 0x255c1728a0d15e2 0x274c58488370b2a) (w 0x191439389ab0dae 0x2b4449e8aff0d66 0x20bc1a588350c4e 0x20a441d87e7104a)) (q (w 0x20b4244827506a6 0x3b641182bd0702 0x23ea1a5cb171065 0xfac4ac43a985ca) (w 0x12fe1ba8b228903 0x18f24b0ca9f12c2 0x255c2db81cf0322 0x1c343bc85930b52)))))))) (q (q (q (q (q (q (q (w 0x151c282850d0a6a 0x2584419834b0682 0x1f9c41788270ad6 0x171441188291076) (w 0x20b415e8275065a 0x291c076882b0702 0x2b444d586ef1306 0x2c2441b8aff13a6)) (q (w 0x16544d78494959f 0x2b3c41a8af106f6 0x1bbc076882b1046 0x2c2441b8ad10e4e) (w 0xd2c1c28a9e935f 0x20a441d856b0a1a 0x1c2c584832d0b8a 0x209441784af0d8a))) (q (q (w 0x3b441589af0962 0x20b415e827506a6 0x6c40a44acf8702 0xdec2ca89570af2) (w 0x1f9c5068acf106a 0x189c35988231076 0x20dc56889ab0e4e 0x20bc25786c51612)) (q (w 0x20ac4d784b1104a 0xaf413a835301da 0x1202076c381105a 0xfac22042bd8a0a) (w 0x26be2ff86208903 0x2c0240fc08f103d 0x209c41a85150b2a 0x1d82567c8390bc6)))) (q (q (q (w 0xfcc4d084a50966 0x25f45678b4f1056 0x2c2441b80ed1052 0x20b441d88390bc6) (w 0x1d6c54147618702 0x2b3e22884830eb7 0x2d1c1ba843f0779 0x17341f583ef0936)) (q (w 0x14ec2ca85990a0a 0x23dc47888330b72 0xf1c1f2836d06ca 0x20b43f38825105e) (w 0x260c3a388290702 0x2bfc4e9893d0dae 0x23fa1f7c83b0bc6 0x4bc09987c911e2))) (q (q (w 0xaa4541412f8216 0xfbc281413388be 0x4cc3d3812f159e 0xe04416883b1052) (w 0x13144e1862087df 0x2b444d583ef094a 0x20e42f18b09106e 0x1d841c0882d1076)) (q (w 0x16541f28a9a87df 0x129441a86e90a06 0x20ac1f989a10cd2 0x4cc3d3812f07de) (w 0x178c3b0832d159e 0xe04416883b1072 0x260c3a380ed1052 0x2bfc4e98ad11356))))) (q (q (q (q (w 0xe82097cb09106e 0x2a8a099c7c91386 0xe863c287c90222 0x4ce1d08133125d) (w 0x18d453686670a15 0x188c41a82ef06f6 0x17a4419878312c2 0x2a042a385530bd6)) (q (w 0x120c3d382a90c12 0x1f9c412882f08a2 0x1bbc4c189031076 0x171441b8ad11356) (w 0xe04416827506a6 0xfbe2ca88348743 0x14ea334c90b1065 0xdd4419890b150e))) (q (q (w 0x10c4304849f0a8e 0xd9c1b887a70552 0x9d441b84510906 0x16e448583ee8863) (w 0xd9447b88f11066 0x9d41e383e506da 0xc1c10c814887df 0x18642a985eb0d8a)) (q (w 0x182454084b1095e 0x1e9c41582a90742 0x140c22884830862 0x20ec3f38825105e) (w 0x260c48186270d66 0x20b413a8353106e 0x87418343a18702 0x17a43c182a70863)))) (q (q (q (w 0x120e31186210bd6 0xdec40482bd1531 0x16a215ecad10e4e 0x16443bc86e98386) (w 0x25841a583850a0a 0x131441582bd106a 0x209c25284831386 0x1f9c412882f1062)) (q (w 0x189c35988291076 0x20dc56889ab0dde 0xcbc19680ed1612 0x20b4097827506a6) (w 0x203c09940ed8702 0xfbc07683a10267 0xe04416883b025e 0x2bfc4e986270d66))) (q (q (w 0x140a076cb09106e 0x161a097c37106da 0x16d21a5c5910dd2 0x140a1b6c3cb0b32) (w 0x141423c85870746 0xfac58285cd0f4e 0x178c1c1806f093e 0x17321d0c9830e8e)) (q (w 0x20cc1f5853b0a0a 0xf941b288f7089e 0x29440978503078e 0x274c09983a1059a) (w 0x260c57f86b30e8e 0x209c31688370c4e 0xe0441680ed1062 0x4be41d88390bc6)))))) (q (q (q (q (q (w 0xe8622884790eb5 0x1aec24f8375068d 0xf1c411814901ba 0xbb42a385530aa2) (w 0x140c17289c305de 0x1654099861f0ece 0x1b5c1d0862d106e 0x2b4449e86b31356)) (q (w 0x20bc09788350c4e 0x20b4076843d0fce 0x20ec41c85e30702 0x12942628ae2825f) (w 0x178c1c0882d025e 0x287a097c83b1072 0x14c1f8848f091a 0xf0c1de85510b9a))) (q (q (w 0x161c19d85bb0a0a 0xe6420b878511e2 0x20bc19983e30746 0xf1c41588390fce) (w 0xcbc1b28416868f 0x20cc53988348747 0xe8c4be877b068e 0x274c0998503078e)) (q (w 0x1acc3a386ef0dae 0x2b4449e8aff0742 0x2c2441b86271306 0x178c1c0882d01da) (w 0x4bc415883b1072 0xcbc1a48416868f 0xe8c28987788747 0x270c2c984cd059a)))) (q (q (q (w 0x2804310861d106a 0x20dc56883a11356 0x4bc1a384a51612 0x20ec41388390bc6) (w 0x4be1c0882d01da 0x4ca166c91d07dd 0x20dc1668503131e 0x9d423a883b0c5a)) (q (w 0xe0441680ed025e 0xcec1a489688267 0x20c420588ef12b2 0x11d4316832f1076) (w 0x185c55642cd84ea 0xdb436a86090c0a 0x120c4b088330a8e 0x1bbc4d589d3106a))) (q (q (w 0x245c15e86b31206 0x189c4c18ad115fe 0x1f9c412882f1062 0x20ac19784a506a6) (w 0x20ec3168837059a 0x3b4097813304ea 0x127a076c381105a 0x944147412f870e)) (q (w 0xaf64b589ba8267 0x3b2166c3411581 0x12dc36043478c52 0x16e40cc85568703) (w 0xfac2e686150b6a 0x1c84166849d0a12 0x1ff436280d70cce 0x115c25c84b70f92))))) (q (q (q (q (w 0x25ac27984f108a6 0x2bfc49e874713a6 0xd1c41b83d11306 0x3b42fc8825105e) (w 0xb3641c856b105a 0x35c24e80a11689 0x45408d87c90f4e 0xb3641682cd0743)) (q (w 0x20dc1e882bd1279 0x131c19c42bd868e 0x8c53543a38992 0x4543e480d70212) (w 0xe9c53443ef8216 0x1e9a20bc5870b22 0x20dc3ba845b07de 0xb3425282bd068e))) (q (q (w 0x19cc0dd42bd905a 0x247c27842cd8cc2 0xd1c41b83d107df 0x1aee39d88288993) (w 0x1b1c3fe42bd857a 0xd041c686c78076 0x108c1e8866f08ae 0xaf615e882a8dab)) (q (w 0x12dc374c9710aad 0x13cc0cc8361096a 0x25ac2da85b909e2 0x1cee57f893d13a6) (w 0x1cea3adc92d0b71 0x18a441b83d10b2a 0x17e4412882f0a52 0x15d239dc83501da)))) (q (q (q (w 0xfac1ba85cd0c2a 0x1f2406b849d093e 0xd1c41b47618972 0x25ac3b084f107a2) (w 0x2b4449e87470e4e 0x1cec41985071306 0x1e9a1a3c8351056 0x2bc04d882908b6)) (q (w 0x1cee08480231396 0xaf441683471071 0x1d863148836868f 0x13c1e1477987a2) (w 0x1e1602781088ef7 0xcec01683c315de 0x16d42a2853d0a76 0x274c31488370b2a))) (q (q (w 0xd1a407c10b12de 0xd1e416882b0742 0x14f429d802d0311 0x8f405988208743) (w 0x25ac40784f09063 0x3b441a8aff127a 0x203e25280ed0ef2 0x208c3e4883115e9)) (q (w 0x31c0718aef01ae 0x4241a0877a9047 0x1de4411810b0d76 0x2bfc4bd896f0992) (w 0x3b4407883315a2 0xaf428a8347094a 0x20ac4168839104e 0x11ec2388338857b))))))) (q (q (q (w 0x16442d281c6868f 0x158429d44718b0e 0x13262b08b3888f7 0x169625a845309d9) (w 0x1aee29d83671569 0x1b042a582190c79 0x2adc55985b50b72 0x1de63f38825105e)) (q (w 0xc223bdcb4d0935 0x664374480f85ca 0x16d42dc83611047 0x20ee06d849c9063) (w 0x962478c2e50615 0x23de16a82d90116 0x6e248ec5b10c45 0x15dc496c6350ce2))) (q (w 0x1d1c2e6492f86fe 0x151429d49619306 0x3b431582bc92d3 0x124c063873a857b) (w 0x24f437d86f51666 0x2c8422d87a7122e 0xaf4255883907e6 0x971905a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073939),(10,80274013601808),(23,84629271881429189285584913),(25,8966176081197418266670),(29,827043686533885362014318592070),(55,1058469622188753101),(64,4464634531777024884761),(117,8966185102140568354862),(118,136351119556654),(151,1053963273782263962),(153,1094477526137757862),(155,9798991907),(160,106663836270726),(161,106664104706182),(162,106664641577094),(163,15234908294),(164,14905419600110310195234),(165,106663970488454),(166,106664238923910),(167,106664775794822),(174,107214464712872),(183,10846928735012546469894),(184,10847144907794660253702),(185,10847144912192706764806),(196,819750800968704134),(197,8486331036855292018862),(198,1035927981128999046),(220,10994520702001000833034),(221,10994736874783114616842),(222,10994736881380184383498),(227,102266259734699),(228,128654538801323),(229,128655344107691),(230,128655344124075),(264,13577348635934796931113),(288,11289668611578937106450),(289,282280554095039643588122443794),(290,11289920815357093109778),(292,1121529913046130869),(299,837769598330101906),(300,1089971177462849682),(301,1089973376486105234),(302,1089973376620322962),(307,16617053857906804222971012032785301525),(311,126034796609696959604080660),(312,423388948615282714),(314,1094498417932353582),(316,136355885252793),(317,66498742218954119836795020),(341,247615514018863101733507317766),(350,1089966773644247086),(356,1441182120549810201),(357,423370803921633306),(358,2150183021712667094620374800023562),(402,14794739153262386675778),(419,9187505488733838868674),(421,8855495625551522644155),(423,117661167575174),(424,8486475169637500256450),(438,202317723664461),(448,123314123386407214513717314),(450,14631403723),(451,15705145547),(459,126034501605920164077453324),(463,69823509818040105039315123),(464,8560329705972183711912),(465,8412710713539151020189),(468,51681006321696),(469,13208413754460270772294),(471,14056855885013754511392),(496,120960976576539),(503,436900847076114464),(509,12470404365078758055954),(510,2312442308819152052944432278290450),(511,12470512453668838203410),(521,981902380739747986),(522,1089988771796639890),(523,1080993118353596618),(535,133605831123122),(536,1441214007192518697),(568,8670987640872774353070),(569,100949254004975754705297488),(573,1121523315976511686),(574,4464634535077707710497),(576,12618523257621661278278),(577,63144820470472317848695823777978089506),(607,12766097270135124099163),(612,1121523315976626377),(616,123160135155868),(617,106389641527148872540094481),(644,194620672491619),(645,194621209362531),(646,194621209395299),(648,128658297348290),(649,16242229475),(650,133056612294850),(682,13282160193960348811304),(683,13282196222757367775272),(684,13282196226605859799080),(691,13318999609771288756258),(692,1117024664621220008),(719,14610325769466728251436),(720,1085496717980950733),(722,12986944728738264948816),(723,130307833036972),(724,131957301805228),(740,14020043460559512240179),(758,13724918087124272185396),(763,136355885252788),(786,106663836270735),(787,3539038),(792,14351864145614343323654),(793,1860046026913366058),(794,14315123789751604543522),(795,2312442300355490579888528234397714),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,3449143),(800,3023169),(801,2810167),(802,3547451),(803,34156102430733996644778044),(804,3023121),(805,3547409),(809,3547417),(811,3350811),(812,3514653),(814,3318049),(815,14499591230488700059682),(816,14647165183078376472610),(817,14794739135668052885538),(818,1630361895557636173),(819,3187043),(820,73450914556247342731542574),(821,3186983),(823,12322934004627232448586),(824,3186987),(827,3350827),(828,2213825487468602064910),(830,2482270),(831,2744623),(832,3547439),(835,3186995),(836,963869287847886934),(837,11326598117525976858630),(838,3219795),(839,3383607),(840,2548015),(843,3547447),(845,3350841),(846,3383611),(847,2580574),(849,32644945174212514352021530),(850,119303924596823),(851,9798991939),(857,3547457),(858,3252585),(859,13097638698481107927106),(860,14647165200672710262850),(861,8560329705974532849858),(862,3318091),(863,423371354281492506),(864,15052993570294320398402),(865,73450361095388234645880878),(866,14942313105852063088706),(867,454634856505791657618867499522093308493890),(869,9798991973),(871,126453636186214),(872,990912328639324365),(873,118211594469465),(874,3724378273398822608778589611492425490376613954),(875,3514703),(877,3187027),(878,133050705952882),(881,299616551824215101230518034457),(882,614085967264501865862003212471),(884,2434149150677748508063339809095720),(886,73450914497703847856029742),(887,3416411),(888,12618036868861905264722),(890,3514715),(891,1044962122311065775),(892,131951194325104),(897,69521536631065378811347138),(898,85771705958428),(900,136349240836216),(903,4464630029825859624977),(905,1040450275608510665),(906,7708172398799740258523925872861213),(911,128652659441770),(914,3121521),(915,3416427),(916,3481963),(919,1094504467595583690),(920,2271899778577775247328590166507581),(921,15369126022),(923,1666398390298755122),(925,6420187598260208869422),(926,128655344148651),(927,56631157784663),(929,3121523),(930,3416435),(931,3449203),(936,15705358563),(938,1558298803491651610),(939,614054529363309102598229131288),(940,3579064714900986708000),(941,1508768004824498224),(943,122408203798455938494070850),(944,136900875517998),(946,53332421574688),(947,4464634545524142047326),(950,279807093712985205293582057552),(952,2028466291749516060052333485178886),(953,29319845736440270149648410),(954,508960090515800152),(955,29319919527920162870394909),(956,34714767659315816601884823897072346150342679183392),(957,8929215044004330766538),(958,68915929865480813025755282),(961,2292182186367447838471540521107490),(962,10738679823),(978,83572682702872),(995,12765628835850292445210),(1012,3579091736498750930969),(1014,100065826881590),(1016,102264380375098),(1019,1441184320109936669),(1020,2842718),(1022,14315123807345938333762),(1024,119856566419546),(1026,123155101302880),(1028,481936843349909586),(1029,16617155289764583561958767352223170594),(1031,175925820325920),(1033,20106703344301110340738612848971055138),(1035,963870386017157263),(1037,1053945129088696474),(1039,1053958323832209555),(1041,2434149150677748508063339809095729),(1048,500915584819737903048603529145222177587266),(1053,990912328638898323),(1143,1094495120471548102),(1144,175925820260384),(1145,1504264404458881094),(1146,196819561537571),(1147,8929070911221921120426),(1148,3383655),(1149,51681073430560),(1150,9150621011627119288416),(1151,51680267993117),(1152,102816283074587),(1153,3449209),(1154,3088705),(1155,36574175489444981777236024),(1156,1441214006923886609),(1157,1094503917638443206),(1158,3383599),(1159,12654903335411828588576),(1160,3088737),(1161,299616551934922587820161171488),(1162,73450914497703298100215854),(1163,3383390),(1164,4464580488581228191782),(1165,134156726853715),(1166,14020034453360123281457),(1167,2891870),(1168,436900846807679008),(1169,3481959),(1170,1914086473058533414),(1171,544992735825428536),(1172,1855549574715605048),(1173,74962256293719262832951494),(1174,2028384577127457100133599765872650),(1175,4036581900697005561276713351419411312733913122),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,1661854653933240334),(1179,1094478076094898346),(1180,1441214006924009504),(1181,8855419025868775497821),(1182,3506270),(1183,12322888963682014994439),(1184,10738622606),(1185,103366643826835),(1186,133603280773267),(1187,15839617219),(1188,120960977617043),(1189,1049439330438029478),(1190,111225640025567413313937456),(1191,1044962120431952007),(1192,1094481374629748870),(1193,1396182408629731366),(1194,175925820325936),(1195,1711434386102509621),(1196,9150679560628882538706),(1197,1697919189174255664),(1198,34758794281953104350126106),(1199,29319919527920163139026976),(1200,522480785271013458),(1201,10268360758),(1202,117657543163990),(1203,100065357119542),(1204,127008761233513),(1205,3514721),(1206,2892097),(1207,3481935),(1208,8929233033655774535726),(1209,1657386792460812368),(1210,707150362641645626),(1211,3383643),(1212,2892123),(1213,3416379),(1215,837755852756664378),(1216,2028448957264014187371642338213922),(1217,3440734),(1218,14631485535),(1219,3481903),(1220,15034138719),(1221,981902378725531702),(1222,7822338331541016559750),(1223,2629726),(1224,14765744323),(1225,84122438516822),(1226,4464634531777025081376),(1227,2629943),(1228,176475374805030),(1229,3449175),(1230,3383639),(1231,3088727),(1233,423364756406321166),(1234,1117010367546572857),(1235,9150593984536427307062),(1236,508965588073840688),(1237,3416445),(1238,1117015865104793657),(1239,14020070482157679116345),(1240,16309330098),(1241,29319919527920163138961440),(1242,102814740168794),(1243,1062978718233223343),(1244,1094504467595583658),(1246,3383631),(1247,1094503917571162290),(1248,1085494517078286505),(1250,128653330300989),(1251,15503745190),(1252,13208413754460270542886),(1254,8634085096041432768608),(1255,16309330130),(1256,2809950),(1257,3481969),(1258,916177787583101432530488442964),(1259,1008926173768187997),(1260,129206173802669),(1261,131957301846188),(1262,3383659),(1263,36574249303445074409619530),(1264,1441182670238515217),(1265,120410080493651),(1266,34156139369233948128657422),(1267,1634873192974450744),(1268,3383667),(1269,3039553),(1270,209460992081952),(1271,3121515),(1272,68916852360328079795093698),(1273,103366643761203),(1274,103366642786347),(1275,3121529),(1276,120409073909902),(1277,2028448957264014187361744988487686),(1278,16616688732438838669006218255830958086),(1279,1693481561117065272),(1280,14020070494803673833564),(1281,11142315338119445266446),(1282,1117021357562339383),(1283,133605831188693),(1284,136349642858551),(1285,9150422825756194070571),(1286,1441218408795824169),(1287,123157516902454),(1288,120960977617083),(1289,1396172513092231215),(1290,13208332681418425950255),(1291,3837386676579871416358),(1292,1441218404903419936),(1293,13872496541113814548536),(1294,96218408665131),(1296,136352528539703),(1297,13651108582383788974135),(1298,176475374805042),(1299,270246767659204640),(1300,103915594293390),(1301,96218677321870),(1302,11585073225236054728730),(1303,123155101302879),(1304,1950091627960090666),(1305,14698438810),(1306,129207784521837),(1307,2028463815567242959403672777801746),(1308,986390583378493498),(1309,131953073455153),(1310,131951059410991),(1311,170435509944375),(1312,1711429987989159996),(1313,1094495120404332698),(1314,1657386792460615728),(1315,3449191),(1316,8412728729038447247554),(1317,8412710712439907877058),(1318,120410617782426),(1319,1080963428250878096),(1320,8412728726839155589314),(1321,8412710709141372993730),(1322,13872496542762007986201),(1323,123709890445454),(1324,1914089222441615402),(1325,119856566419551),(1326,15369715807),(1327,136354072559711),(1328,119858982019126),(1329,119856968753176),(1330,134156726853683),(1331,1094477526070542490),(1335,63777983397948),(1336,123705394077838),(1338,3023201),(1339,2028456387322249135360833805762570),(1340,1094498968963555482),(1341,113643491678320666631143473),(1342,1013430326775750810),(1343,1094498968359362743),(1344,544999332895195192),(1345,544998783139381304),(1346,436900847076180000),(1348,1044962122311065779),(1349,53332421525578),(1350,127007620407462),(1351,8634067138824709439682),(1352,175925618802717),(1353,120409141239986),(1354,8670992143371883397274),(1355,8670992152169519997106),(1356,1630365194696540234),(1358,15089887045795744907298),(1359,73451099037217022530666542),(1360,86321528971406),(1362,1859767),(1363,1693419987324829721),(1364,20106865608529699711243525526577840162),(1365,1657391190910009385),(1367,1099011914909311159),(1368,1441216206215749664),(1370,8560329705974331408578),(1371,13577312604388663763017),(1372,1657386792527863856),(1373,120407261945998),(1374,423371354281426970),(1375,12987016787982040137760),(1377,508966138500857936),(1378,1657386792527921249),(1379,4464634545523806421080),(1380,238047958810662),(1381,12986944728738331959328),(1382,1914091971287842864),(1384,3407966),(1385,436900846807285789),(1386,3121246),(1387,63778922938460),(1388,981902380739748019),(1389,51680804995104),(1390,226507180834876),(1391,1044962122311196807),(1392,4464580488581228134432),(1394,176478864769084),(1395,134156727500883),(1396,1657386792527462417),(1397,968369583906209825),(1398,145657470096019569166547312004427082432546),(1401,3514711),(1403,103366643630131),(1404,238048294404128),(1405,51681073496096),(1406,8855504637700056121546),(1407,3473502),(1409,2271889873848535090615370251567138),(1411,8486331036855090659496),(1413,73450324183862591053602862),(1414,10335928353),(1415,51680805052466),(1416,544987235649732633),(1417,118761685926023),(1418,436900847076179993),(1421,29319919527920163071852573),(1422,1103484725191131290),(1423,127008761258150),(1426,57494040027610030316783963827784605742),(1427,1094504467595583531),(1428,1441205211099496473),(1429,113652604392412726822567977),(1430,136355885252797),(1431,12618090912057635045463),(1432,57495885677360312064500880319051423818),(1434,8966203116541158547657),(1437,73450951463264434129682626),(1438,1540282755513507913),(1439,74962366992199753001500882),(1440,1540282755513507847),(1441,1089975025887764626),(1444,8929066404872709161106),(1445,226503153811488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576997,get4 s2576997 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576997 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20dc1e88aeb07dd 0x25c4414897d8c52 0x20b415e84ab01da 0x25c60dd82c6857b) (w 0xaf615e862b01d9 0x1d824d0c3750b1d 0xb944d949bb8eea 0x1bc61f986f09387)) (q (w 0x272e07684ab1375 0xca378c9d10de1 0x143c1b386bb0892 0x188235dc8271216) (w 0x245454f49d193da 0x10442ef49158ac2 0xf442ca876c943f 0x26f44bb8b308edb))) (q (q (w 0xe9c1ce849a94d3 0x29b635b850a94d7 0x1e9c22d811b09e5 0x272c41642b5856a) (w 0x2c2c4dd49cb88a2 0x20ac228882d01da 0x161a4ddc2bd1396 0x1b9c49185310a0a)) (q (w 0x1cbc41983410882 0x3ac37683eb0706 0x25ca019c82b0066 0x12042eb40eb87a2) (w 0x156c41985110682 0x1cd457980eb106e 0xcc41a8917127a 0x209c2a283710c1e)))) (q (q (q (w 0x272c228882d01da 0xce4dd8829057a 0xcc35d86a51065 0xce4dd8829057a) (w 0x12062f8824d0bb5 0x16e425b8b3d1045 0x3ac39f87750b4a 0x1cd437d83d10b2a)) (q (w 0x183e49e8af3122e 0x20a401988350ec2 0x17e4412882f1376 0xce228882d01da) (w 0x16d441a85931649 0x1cd437a83d101d6 0x156c48b893d106e 0x12ac15e80ed0a8a))) (q (q (w 0x25f407646a5905a 0x1aee414882d0956 0x115c22983770d89 0x1c2c1f584410922) (w 0x17142b5850d0bae 0x644fd46e78a0a 0xfd41e683c9006e 0x11cc3aa83c507da)) (q (w 0x1b5c255837b1012 0x1bb61a0893d0dea 0x1bb441a860b0dcd 0x291c1a085310a6a) (w 0x260c4198af30dea 0x20bc2a286a5127a 0x3b415e87e7104a 0x2b9a305c82d0956))))) (q (q (q (q (w 0x34c06a849304ae 0x1f2415b873b018e 0x116c08581150f4e 0xf443ba84f1056a) (w 0xaf43098629106e 0x1bec019882d01da 0xad649e86f5122e 0x1e0c181854b0b75)) (q (w 0xbb427885a508ae 0x18a441b83d10eea 0x20944178b251066 0x1bec15e80ed0fce) (w 0x188449e86f50e6a 0xad42f0861d0b26 0x12ac48b87630c16 0x16543b042b7905a))) (q (q (w 0x178430e82b7106a 0x3b448b8763056a 0x1aec305882d0956 0x1f2406b873a856b) (w 0x19a215bc10b022a 0x13c2305c33b0682 0x20b41e88775056e 0x245c37d82b51056)) (q (w 0x1cfa15bc0ed0ec2 0x20d448a88330daa 0x209441785ab01d6 0x1b5c48b8735105a) (w 0x12943618829127a 0xad441580ed056e 0x1d842a28033057a 0x115c35c466981da)))) (q (q (q (w 0x182c01d84450d92 0x182e412882f0ad6 0x183c41884e70ef1 0xf4430588350b2a) (w 0x1aa42fc8825105e 0x1b5c48b87630e6a 0x12dc25a893d15e6 0x12943618829105a)) (q (w 0xad441580ed056e 0x1d843348033057a 0x1adc286403381da 0x175c56c85d8856b) (w 0xaf628784c8856f 0x182e28686670c69 0xce076862b0065 0x71a076c2eb0e29))) (q (q (w 0x6444c0460f83ca 0x88432f86828cd3 0x1a9622d84428d07 0x1ae62f082910c25) (w 0x188235dc3a3093d 0x244427746c38bc6 0x86410e863c8d93 0x153c0b285328dab)) (q (w 0x1bb613082428dcf 0x1c56362874d0bd9 0x150239dc39b1495 0x109438a473f8a8a) (w 0x17bc2eb474d84d6 0x188c3a6861c8bdf 0xcb419984848e9b 0x1d862c985c2890b)))))) (q (q (q (q (q (w 0xb6a3bcc2e50c41 0xe6c52947e784aa 0x209e11985d89047 0x289a416c45909e5) (w 0x104441d482f847a 0x14ec1b8892a9063 0x20d62f189949067 0x19ba488c95105ad)) (q (w 0x6b42bb491586ea 0x17ac2f4878292e7 0x26ee4d6860492fb 0x272e01480890281) (w 0x71410381850a21 0x138405a88428a23 0xbc418586b30c4e 0x19c40de4a4b961a))) (q (q (w 0x81c4104a538c6a 0x259a539c20b042a 0x1fb43d44a879542 0x2a1254dc11b0fdb) (w 0x1d94422849d094a 0x26c42187a908b6 0x283c4b38089015e 0x2a7e54d84e3020e)) (q (w 0x270a550c2d91079 0x109c13349c38956 0x3c40cb81d90726 0x28454340f181e6) (w 0x3cc02d8a9a81e7 0x46c3c387cb0f52 0x259a079c11d022a 0x163442741d981a6)))) (q (q (q (w 0x189a133c5930b2a 0x3543e5439389c2 0x23c4185883d05e2 0xe4e07983930d66) (w 0x18e0f7802300c5 0x45c213c09b0f51 0x18ac1c98846950f 0x6bc07682428727)) (q (w 0x7e416281930546 0x1d8c37a830703ee 0x24f435986810c8a 0xe4c42a8627122e) (w 0xb8c06384e11092 0x269c079876481db 0x21443168629108e 0x211441e80ed042a))) (q (q (w 0x34c07080df0f96 0x1dda076c075087a 0x2a7c42341938972 0x2a821c9c0230c5a) (w 0x8c54f4777835a 0x2a6e2ed8852934f 0xb743bb4a9f8bc2 0x1a04183895503ee)) (q (w 0x1ea415486270d66 0x211c31588550136 0xe4c4288215134e 0x13c4b384e101da) (w 0x12e44d940ed8046 0x3cc490439385e2 0x2a1c56d477787a6 0x211c3168851043e))))) (q (q (q (q (w 0x13843bb49a78eee 0x26c15487a88eef 0x211c3158855134e 0x109a3bbc4e10eee) (w 0x1fb2213c85508be 0x109c315884708b6 0x1e1c01189670eee 0x3b6076882100be)) (q (w 0x2152213c08705ad 0x2a4431487778552 0x1c1c10a86b310a2 0xbc425c84ef1366) (w 0x49c09187a90f96 0x269e54f89d08fdb 0x259c07680af1085 0x71416d40ed8046))) (q (q (w 0x2a7e0578966950f 0x81410380290285 0x210410582131042 0x2a8e28785909543) (w 0x1384556c98f12a9 0x210c31588550552 0x12e455d87ca9567 0xb9442289b31583)) (q (w 0x136408d845b1386 0x4140768ab3108e 0x2843d480b51086 0x23fa4d9c08512ce) (w 0x38c3e5898b021a 0x2d44d9883d01aa 0x2144b380a10f52 0x29cc01489669317)))) (q (q (q (w 0x214076862d10a2 0x3ce07984f09367 0x214039801f12cd 0x12ac48f80f2803f) (w 0x414105801f078e 0x135c4d9884701da 0x2482079c9b3108e 0x1ea426c845b021e)) (q (w 0x259c05a80a11086 0x3cc4228abb0f96 0x26cc423801f078e 0x414042898b0416) (w 0x1fb200fc78701da 0x2144314885508d6 0x3b41038a731042 0x82c09387a90216))) (q (q (w 0x1fb61bd849481e7 0x20f2410c3d309e1 0x2aec07187cb1636 0x3b400f89411542) (w 0x24c02281489317 0x30c05f82a1054a 0x18c4018864d00d6 0xf4c1be82ab0c72)) (q (w 0x1dcc24a83f507da 0x194c4bb898b108a 0x13bc38386fb0c96 0x31c42487eb107e) (w 0x136400b801f1542 0x1ea405a884308b6 0x4144a089670142 0x116255803181da))))))) (q (q (q (q (q (q (w 0xc40228ac11089 0x1e0a018c0ed020a 0x259a022c5510aa6 0x210a035c0e1016a) (w 0x1acc313806b09c2 0x87c071883d11e2 0x211c00f862d10a2 0xb442ed406b8062)) (q (w 0xdd41f585e104ce 0x125424986210c46 0x1aac42989771356 0x31c185870f0d52) (w 0x39c17884b3043e 0x2144315885501d2 0xc4423801f0c5a 0x2fe005806b108a))) (q (q (w 0x1f2c06a83a91079 0x18b4428821f017e 0x2fe0188847003e 0x1ea438782a9134d) (w 0x2504045808d0252 0x1f2c25982f112ce 0x18ac42a80ed03b2 0x7c3168851043e)) (q (w 0x1ac4228031108e 0xc453080be8063 0x4443e5403180d6 0x45c3d480a103b2) (w 0x2a6a00fc01f0062 0x134a018c5e10bc6 0x42408584d9123e 0x210c05087a908b6)))) (q (q (q (w 0x1ae076801f016a 0xde4021859d072d 0xc9433183ff0962 0x193432786db0c62) (w 0x108403b85e30126 0x110c303835b04da 0x240c01780c30182 0x1bf437f8653133a)) (q (w 0x13cc3ac87070df6 0xaa41e9845b09b2 0x1ac428862910aa 0x20fc032813501d2) (w 0x42408588490fd6 0x1ea405a8843002e 0x138c076801f0142 0xa40798a4a8087))) (q (q (w 0x10c3c381230f96 0x2d442184d90212 0x112021c0ed003e 0x18242dc85e90bd6) (w 0x1abc48189d30c0e 0x87c18783d50d5a 0x1f2c178845f0552 0x49442a88510f0e)) (q (w 0x211c315862d0256 0x28442187a90086 0x21243f5883f016a 0x3b400f81090216) (w 0x21c01886068087 0x210c05d845f0112 0xc3c35689030086 0x1ea431588550552))))) (q (q (q (q (w 0x18b4428821f0252 0xbc4085812b0f0e 0x7c08481250f96 0xc60218a9f01da) (w 0x129425589491089 0x1ae0448031108e 0x2bc3d4845b1085 0xc450740778136)) (q (w 0x1dc0358a848127 0x3b400f81090216 0x7e01888470126 0x259a018c6411489) (w 0x2a1200fc043003e 0x1e4121404388d6 0x11ac154895e80d7 0xa8c176830880ef))) (q (q (w 0xc2413486208127 0x83c31a40bf85da 0x132c19c40c1841a 0x83c0a440c3899a) (w 0x38c25140ed841a 0xb6413982da81e7 0x212c0088966826b 0x14144b441d9801a)) (q (w 0x10d421585d684cf 0xc3e02e820684db 0xb621adc22b0409 0x143c1364379838a) (w 0x81c39e8208872f 0x127c046849a8843 0x10d611582068857 0x422269c1790a79)))) (q (q (q (w 0x190606a859d824a 0x1242325c37b0af9 0x259a326c4ef12f2 0xe741c2464f81be) (w 0x1bf62c886538b12 0xb5a0ecc84b03b1 0x36407f470f84aa 0x151c5704095812a)) (q (w 0x68c0c6473d842a 0x1cbc2878afc8eb3 0x9342f885d88fd7 0x247e2fd861c9093) (w 0xb5248dc91b1531 0x1ed24a4c2d90116 0x257e14c89ad08fe 0x173a4b4c15f0411))) (q (q (w 0x164c2dc4979847a 0x269e4e5844e9317 0x150c2a2815f1231 0x8c0a249198a76) (w 0x1a040fb49b3810e 0x29140da89349387 0x283e14c87b4926b 0x262405780b5145d)) (q (w 0x289e14c8a269313 0x289a139c27305f9 0x2d44024a2785c6 0xa3416d4a2f815e) (w 0x292e4cc830c851b 0x72a539c0870289 0x9dc12b41cb82a2 0x187a54dc5df0bae)))))) (q (q (q (q (q (w 0x266418445978b2e 0x82c10049998532 0x2a8620585de953f 0x102c2eb82770bbd) (w 0x9dc12b85de84ef 0xc447842778816 0xb5c42d4ab3843e 0x822560c2dd05ca)) (q (w 0x292a567c1430282 0x2bc4004a4b8532 0x68c0c44ad9816a 0x1eca0c4c53b0a86) (w 0x257c4234ae18236 0x2b8e08b890892bf 0x183e2c8860f0b0d 0x2bae3d880af0f49))) (q (q (w 0x1632577c5070b99 0x1742578c3750b26 0x1a040fa4af58e8a 0x2c0611e828495fb) (w 0x127a164c2150591 0x7b42d44b05882e 0x9401385429613 0x2c5e2f186049617)) (q (w 0x259258cc2330e6d 0x150a58dc0b3015a 0x2cc5394b218056 0x27dc30f4b23851e) (w 0x2c96216841493ef 0x176a598c1691179 0xb9c1614b338112 0x2844004b37846a)))) (q (q (q (w 0x2cf62f188b49673 0x173a513c23d144d 0xe742c84b458a0e 0x8544f24b478b12) (w 0x2d361a083c293cb 0x211a5a7c3d50b75 0xf543c94b319662 0x2d4e17887d696a3)) (q (w 0x2d561c184c3093d 0xf025abc5a30b11 0x2c2416c4b5987a2 0x189a584cb470b12) (w 0x2d6e1728a319462 0xdd42c9875b11e5 0x1d6e1e885910b12 0x2d7646a800d0db9))) (q (q (w 0x80a5afc0e305b5 0x57400681430282 0x2d8e22c877296c3 0x189610286250405) (w 0x445b04b659292 0x27de4fb860496c3 0x9e62ec842f04f1 0x53a5b3c0611451)) (q (w 0x1840a14b6980c2 0x2dae1128203040e 0xd3a364c6c90c0d 0x143c2a14b6d963e) (w 0x2dc6287853c96df 0x67e0d2819f0405 0x2d8a0d2c33b0a85 0x29341c34b6387e6))))) (q (q (q (q (w 0x7042104b738946 0x28a416c4b758412 0x37c4024a29837e 0x153415a4b7790be) (w 0x1f9423587a08a9b 0x22dc23587b296f3 0x2df6386850a96f7 0xdec1de4b7f8c7a)) (q (w 0x18402f80149703 0x50c2068b729707 0x7140718a33016a 0x2e1e1e984f2970b) (w 0x1f525c4c9e90ba1 0x23925c5c4ab0972 0x178c3ce4b8d8bc6 0x4244d982d6971f))) (q (q (w 0x243e4878b2e9367 0x1b403983a50099 0xdf41bb8770809b 0x1bf60e286fc874b) (w 0x2b9a5c8c0291261 0x2245b94ae78bc2 0xcb419784d49727 0x275e5c589d6972b)) (q (w 0x2e5e5858185040d 0x8025ccc177061d 0x89c0bb820180ba 0xf8c1f2833882ef) (w 0x8c014820687c7 0x2e6e0e08b5687cb 0x65c132838f1015 0x187c30e85b503ae)))) (q (q (q (w 0x151c2db480b8b6e 0xf025cfc215173b 0x137c1bd893d0dae 0x19a61c586689743) (w 0x12725d1c3c707dd 0x16545614ba581ba 0x2e9e0da85769587 0xd9e1b883671215)) (q (w 0x104a5d4c5630a79 0x1b8a5d5c34f0016 0x18ac4c446e388be 0x1a1e3438634975b) (w 0xbe617c815705f5 0xbee08d829915b5 0x2496283892515fd 0x2ebe436845f0f55))) (q (q (w 0x2ec642a845f0f51 0x2ece3d2845f0e11 0x2ed622c845f0f69 0x2ed43e1845b1189) (w 0x226423587b0976f 0x14d61a085349773 0x229a5ddc0e10281 0x187a5decbb71772)) (q (w 0xda41a847438e86 0x116c4614bbf889e 0x21c12d4bc18f82 0x68c103425b851e) (w 0x2bc5674bc3834e 0x2f1e53982d6978b 0x2f26252849d13ad 0x146c189833d0dd1)))))))) (q (q (q (q (q (q (q (w 0x42401189928dd3 0x11f43b249938136 0xf44428447d8956 0x25e04b80c49797) (w 0x272a062c3210a29 0x2dc58d4515863e 0x2c6e5da8bb89397 0x208a39dc31d0e75)) (q (w 0xbcc04a4823863e 0x1df6008877c812b 0xe7a597c4dd165d 0x137c239439f863e) (w 0x169626c85a488e7 0x25625dac991151d 0x13643f44959939e 0xff618b83fc8fd3))) (q (q (w 0x1bc238ac51f0e29 0x43451346f189be 0xe4e08a8392944f 0x1ba25dcc0e11725) (w 0x13845a046e98682 0x1db626d876c9683 0x1123c1c51d0f05 0x14744be40458a36)) (q (w 0x204e28d881292fb 0x1df25e6c3850b0d 0x1364352477d82ba 0x2d6626d8b588d4b) (w 0x1dd255fc4db157d 0x137c404477589b6 0x1de08d80769013 0x1762288c00f0a21)))) (q (q (q (w 0x27425e7c42f0bee 0x129424e4bd185e2 0x143c56f834e97a7 0x740b74adf9216) (w 0x2f561e9878082df 0x2d8a5ebc3990709 0x2c7c2b44b638956 0xd044e44bd98a7a)) (q (w 0x2f760e3858897b7 0x5022b3c5670aad 0x29ca5efcb230302 0x2d1c2d44be18056) (w 0x151c4764be38b12 0x151c4734be591be 0x445674be791b6 0x34008870897d3))) (q (q (w 0x2db42a14beb91b2 0x262e4e9898a96db 0x1b725f6c5e31149 0x94413c4b6396c6) (w 0x2fc61f985cc97df 0x23525f9c4cd14a1 0x2d725fac8d90bc6 0x3400887090bc6)) (q (w 0x19240344b5d97ea 0x34008814680d3 0x91c3be46498a42 0x2fe6008814097ef) (w 0x23a25fdc3d50f39 0x74c4964bfd8bc6 0xe641c3492d8082 0xe665d88842870f))))) (q (q (q (q (w 0x2d925d8c5470c09 0xca41a54bff838a 0x175a1a5c321063a 0x37424f4c018816) (w 0x30161788a409807 0x1c9652087251489 0xb6c16c82f517ed 0x30260148132980f)) (q (w 0xe02605c6d50d81 0x117c59743818c7a 0x2f8c0f48588981b 0x303e0c1828e83d3) (w 0x1b0a608c3eb17a5 0x2b9c3104c1395aa 0x245c37a87630926 0x3943124ae7927a))) (q (q (w 0x305e1a08536982b 0x1e0c022845d0c05 0xeac1da85b49833 0x1d8c3b588f913a6) (w 0x306e2f185470c3e 0x173a60ec23d050d 0x1d0e172823d0e86 0x6a45f0cbe1051d)) (q (w 0x5f429e8543138e 0x2c7658e8aae82fb 0x262260fc62d1311 0x2d457544f989f2) (w 0x1384610c7b115d7 0x2bae21e8aea9847 0x309605680b30f49 0x343dc80110f49)))) (q (q (q (w 0x3438f4c278f72 0x50a614c8cd0022 0x22a2615c011001a 0x6b41014c2d86f6) (w 0x285a618c15f185f 0x10c3d54a1782d2 0x1f02619c98910be 0x10e4c488c30086)) (q (w 0x1c1440284ad1001 0x440068804986b 0x1c140898014986f 0x44c087877e9873) (w 0x2e0626f8b808227 0x30da3e3c4df0f8d 0x343674c379176 0xf0261dc8c90022))) (q (q (w 0x189a33fc1f70cfe 0x5a44704afd95fa 0xdc44774c3d90aa 0xdac477436986d2) (w 0x14e45df436b86ca 0xce439d8a0711de 0x29345198a4306d2 0x29ca1b4c40b093a)) (q (w 0x17845324371814e 0x291c30289530a66 0x1ed239dc9030c7e 0x6b40fa48ef813a) (w 0x422532c2d9149b 0x8541854bbf8046 0x16242df81e8987f 0x310611d828a8b7f)))))) (q (q (q (q (q (w 0x178431e859b0c3d 0x141428685d90e1a 0xb1401e81ba9887 0x29cc5994c458586) (w 0x27c05481429667 0x31260568bde988f 0xf041a0837b11b5 0x2b944aa4c4b8786)) (q (w 0x2e9e2ca8ba695cb 0x256256dc29b15b5 0x3136190831f0656 0xb2614c8a250591) (w 0x26a21adc05f06b5 0x57c5ec4a2587aa 0x6b40e381f502a2 0x18b45cf88a2989f))) (q (q (w 0x27941dd891698a3 0xeee31688a30a8e 0xeec4f2c989122d 0x210c4d28a128777) (w 0x62c5e74c538bf2 0x2d6c42d418b84f2 0x314c0c5823304a2 0x31444c486270d2e)) (q (w 0x14142fc83bb0e6a 0x229429481ef0ae6 0x161c45043bb8a0e 0xdd428285930ada) (w 0x314e1e888a28adb 0x1d7462ac69712a5 0x26c4b24c578466 0x18b45de8c598142)))) (q (q (q (w 0x2f3c62b860698b7 0x1c3431e825f0bd6 0x316c54188a50a1a 0x226c42189a502d2) (w 0x307c45385050ff6 0x185c2ff8afa98af 0x216c128818a98bb 0x317e0518bbc8317)) (q (w 0x28c3d84c618c5a 0x226460f8b1518c7 0x178c2864c658c5a 0x18d440986670c06) (w 0xa8c2f58a8098cf 0x319425b84b518ce 0x315c4c1890318c2 0x226c437820f041a))) (q (q (w 0x226460f88a70ff6 0x2abc42d4c578c5a 0x181417285e117da 0x260c35989030612) (w 0x3122630cc1f0c4e 0x2fb2157c871055e 0x181411985e10bb2 0x260c34b890312a6)) (q (w 0x210a632cc1f0c4e 0xa9c5b08c65055e 0x22740c7854f0322 0xabe5cd820b114e) (w 0x182e2f185eb0c15 0xb741728bff10b5 0x76c305489d90e2 0x187a634c6210c46))))) (q (q (q (q (w 0x5242ff8c6b83b6 0x139c36280930612 0x1acc4d58c69096e 0x119c230862715a2) (w 0x1fec44d886f055e 0x227444c8c1f114e 0x22841058c571052 0x228c3168bbd0a0a)) (q (w 0x1d743598b2898db 0xa9c15786090f62 0x18b444c88a70a9e 0x1b12157c20b113a) (w 0xaa45944c6f896a 0x1824541854c98e3 0x14341e686b68a9b 0x24840ed861f0bc6))) (q (q (w 0x1534151830518ce 0x240c63484b7096a 0xabc56889831356 0x229c3fd889b10de) (w 0x22743168899183e 0x22841058c571052 0xabe4518c6d0a0a 0x1e3c42d811d0751)) (q (w 0x15362df822b038a 0x1ade1488c491349 0x227431386b3060e 0x14142a68c1f10e2) (w 0x18b444c8c1f1142 0x2fb22a6c2af1146 0x18140d682dd126e 0x210c42d81f5060e)))) (q (q (q (w 0x2ab44c386b31206 0x2bfc313898318ca 0x58c2a782a7183e 0xabc45188a70a0a) (w 0x228a62bc54d1052 0xbb454e4c5b98b6 0x31c463189a4953b 0x18b444c88a7060e)) (q (w 0x14b406e8a6498cf 0x182c23e8603112e 0xb7417282ef10b6 0x316c1c987d318ce) (w 0x260c4c386b31206 0x20a462b8aff0c4e 0x229c3fd889b0a9a 0x228c3168899183e))) (q (q (w 0x166415a42af855e 0x16dc2f185e906ba 0x240c4e986050b76 0xad618386ad0d5e) (w 0xaa41c9c9630f61 0xad42a6c29b08fb 0x2996453889b10de 0x24163048905060d)) (q (w 0x229c2a38a650a9a 0x16fc5b24a65855e 0xb74172885b038a 0x14145328c5790e2) (w 0x25044b24c5b9142 0x1e3c050805f18d3 0x46c3d8810b023a 0x318e1548c6298db))))))) (q (q (q (q (q (q (w 0x185c3028c73934a 0x1abc48189d3173e 0x31d645385470d5a 0x42c63bc0d51365) (w 0x216c16e8871061a 0x31d417887d305ca 0x229c1578a6518e6 0x2412532cc5b1052)) (q (w 0x256c30242b5856a 0x17c1f28c68920b 0x1d7435983090216 0x1fec44d860b0c0a) (w 0x21c4624495b914e 0x1e3c4ad89a50522 0x87410a8829043e 0x229c2a3820b0432))) (q (q (w 0x141462b8a65055e 0x299410a88291142 0x314c2dd42af855e 0x16fc0f68b6492b7) (w 0x29960e2858917c6 0x316e2f08aaf17d9 0x42c634cc770fa5 0xc3416e82f110b6)) (q (w 0x31d6438830712aa 0x16dc3a086b318e6 0x11442814c79914e 0x18240858c7b894a) (w 0x26ac48183090c46 0x189c56889830d66 0xf2c1e786c498fb 0x27dc2f585e90292)))) (q (q (q (w 0x226c437885b05ca 0x31fe2ca85470ff6 0x2614095805f13f1 0xd7436249f998fa) (w 0x17a42bc86090716 0x260c3b387291206 0x254263ec59515fe 0x2d942ec82d1177e)) (q (w 0xec42bc4c8190e2 0x1784302875313ba 0x6b40988c7d1902 0xbc45b281490fa6) (w 0x31fc4fc82dd05da 0x1fec44d886f078e 0x4c62ca854710e2 0x6b44fcc05f0409))) (q (q (w 0x31fe17282c318fb 0x57c103805d12a1 0x216c62d884312a6 0x17842ec823318fe) (w 0x1a5c32289030c0a 0x4c42da87410e72 0x1adc2ca854710e2 0x87c10c821d0f1e)) (q (w 0x151c4388c790416 0x16ac3178595114e 0x26940da818a8263 0x1acc4ee8c750af2) (w 0x2e7c1dd87410e6a 0x14140988829042a 0x229c28388a50a52 0x210a0c5c2af0b2a))))) (q (q (q (q (w 0x1b543a746b7850a 0x42c08a8c68973f 0x21c4183830d05ba 0x31d612a8a1e98d3) (w 0x31a64aa8c6910b5 0x2592633c2e518cd 0x319c42d8c09013a 0xa444d282a90f62)) (q (w 0x18b444c88a718d2 0x28c509884298cf 0xc243d88c6d1052 0x3192640c2e518e2) (w 0x210c2bc83ef0cd2 0x11842338c5d0c32 0x21bc304860518c2 0x18b444c87fb1136))) (q (q (w 0x260c4818aff0e52 0x1acc18481d70126 0x170a334cc1f0c4e 0x307c2c9861b1746) (w 0x118425b88129747 0x8841e9892107de 0x19a42a786610d0a 0xb740eb8b65035a)) (q (w 0x7bc63680930612 0x21c43fd889b10de 0x1a5c640885b0416 0x226460f86270d66) (w 0x3192334c8a30c5a 0x181462d884302d2 0x317660f89831206 0x264e3e980d51325)))) (q (q (q (w 0xc243d8810b022a 0x8cc35b4c6198e2 0x15e40d682d5126e 0xb741818ba30776) (w 0x31742a2852d18c2 0x320442d86691052 0x1ca43168899114e 0x319c105869715fe)) (q (w 0x228c60f86270d66 0xabc28388a50316 0x1ac16343bb8a0a 0x1ae2b781db16b6) (w 0x1b140da83dd0441 0x74433081490d0a 0x1764279823316b6 0x17842f485ff096e))) (q (q (w 0x1414035861f0c46 0x24f44b586270c8a 0xa9c14d8ad11356 0x1ae18282a305fe) (w 0x886099851514fd 0xa444d2806b10b6 0x189c3598c670776 0x228c3168c1f1132)) (q (w 0x1fec44d886f0316 0x141c45288a70a0a 0x2624313406b855e 0x62e359806b0c56) (w 0x263a157c0390379 0x25040a643bb9312 0x7e40d6804f17c6 0x5a4313868103ea)))))) (q (q (q (q (q (w 0x20a405180a11086 0x42c08d8c6d0f62 0x2262334c87111e2 0x228c48b873512b6) (w 0x1ac31589890c52 0x7d40d6875a8d0b 0x18ac44c852b0a5a 0x18a453288291146)) (q (w 0x1a14438850500d6 0x18ac4c486270d02 0x2624334885b00d6 0x22640c585050c52) (w 0x19a6450806b0c56 0x1d8c342c91d07dd 0x8e43c146b7922e 0x23cc0d6835716b6))) (q (q (w 0x21bc2c9856d0b12 0x25bc44c85050ff6 0x228c315898915fe 0x1b1a2b6c06b0c52) (w 0x15b42da8ab70a56 0x274c44d886f114a 0x228c4c48aff12de 0x18ac44c88a118a6)) (q (w 0x3112295c06b0c52 0x1c3433b86d504c2 0x248429585c50a1a 0x12ac25b84b518a6) (w 0x226c31386450d6e 0x87410c89890ff6 0xc244388a6510b6 0x18ac44c8c6d0316)))) (q (q (q (w 0x19a410a882918ae 0x228403586291146 0x13a4520418b8a0a 0x1d8c35482e511e2) (w 0x2912295c735148a 0x245c39a856d87a2 0x19a631588991312 0x62c03586291146)) (q (w 0x12d413487148eb7 0x290430f8309096e 0x12d4360491d8b2a 0x109438a495b896e) (w 0xfbc56b8a8507ae 0x247417686d512b6 0x1aa439a8763156e 0x17b248ec595122e))) (q (q (w 0x24725cfc269173e 0x1d6c10a882918da 0x226c437818b0a0e 0x22644c485f90ff6) (w 0x1ac31488a30c56 0x62e153860480d7 0x73c3adc1ad17c5 0xa3a48ecc450586)) (q (w 0x60c1b8c7b106e2 0x255414889a50552 0x229c035889f10e2 0x272c4214c538c56) (w 0x154c0c54c5d847a 0x2f3c2f0825f1886 0x8cc62e88a50bb2 0x1a744d58903123a))))) (q (q (q (q (w 0x314c35486ab0d5a 0x14143fd889b03de 0x142438686771142 0x229c31688a300d6) (w 0x62e42d82e50c56 0x18ac3168c4f0b11 0x15441c786c49887 0x188c2db85b90bd2)) (q (w 0x274c62185930c3e 0x1aac357890d1356 0x15344aa4c438d52 0xb940c588291886) (w 0x141444d886f10b6 0x142438588a1113e 0x229c31688a300d6 0x2694302418b8c56))) (q (q (w 0x14f45ec854502fa 0x16240d681f502be 0x229c035889f0a0a 0x1aa4486862d0c56) (w 0x187a2a6c6ad1206 0x15342c98211153a 0x142438687fb1136 0x18ac45388a300d6)) (q (w 0x18b40c58a651052 0x26ac43885051142 0x153635789d30d56 0x14f417785450569) (w 0xa140b0815f0c16 0x176442189a50466 0x21bc2f08bed18b6 0x1ac44f87fb1136)))) (q (q (q (w 0x2994414862b114e 0x21c428288a10316 0x153415ac62d1146 0x229a2a6c6a90d1e) (w 0x314e3158c4f98e6 0xabe0fa82af03f1 0x240c31f82b50c09 0x2f640af82af0cf6)) (q (w 0xbbc31e818f0aa6 0x1534629830705da 0x62c15d8a651052 0x141443887fb1136) (w 0x1c3433b88a1113e 0x18b4451806b0a12 0xa3a0c5c62b114e 0x12ac44b427984f2))) (q (q (w 0x15362338aca856b 0x258a565c4b718dd 0x31643d84c5d8536 0xeec478811b18c3) (w 0x2db2632c18b1132 0x319e2a18207004e 0x95c0d6815717c5 0x175c119808f0586)) (q (w 0x319442d4c6f8bb2 0x1aa40c589e498cb 0x8cc0b089529903 0x1ec2641c5d91086) (w 0x42c08d81151326 0xa5c15283929327 0xc2c17682ef0c7a 0x264c3fd889b18d2))))))))) (q (q (q (q (q (q (q (q (w 0x22646328c81190b 0x1ac284870d0316 0xa8c53d89568317 0x86410e86d50c16) (w 0x18b431588a3114e 0x1c343fd889b0776 0x26ac0c5806b0a12 0xeee35689030d56)) (q (w 0x228c53282151051 0x15345654a7b90e2 0x7142c485930c46 0x141444d886f1052) (w 0x1ac284870b1142 0x119c2aa4c65914e 0xa8c4ca8c818c0a 0x83c10680c10c16))) (q (q (w 0x1c6c3fd889b18ca 0x26ac03585090cce 0x25ac35689030d56 0x229c60f85ab0d62) (w 0x18b444c89930c52 0x1414450818b14f6 0x20a21ddc3bb10b6 0xeec44e82ed0182)) (q (w 0x199c45087fb1136 0x62c105806b0a12 0x98434f8c448777 0x1b544148c6d0612) (w 0x226445182150432 0x226c31586291312 0x1a7e17286770ff6 0x14f4119894b1085)))) (q (q (q (w 0x19140bc891d166e 0x6b40e0875d0d12 0x164c2d785890c0a 0x19dc450889f0a0a) (w 0x20a403585090e1a 0x210a38dc25f1146 0x191437b891d046a 0x255c4fb876f0a8a)) (q (w 0x1b5430582a30e36 0x226c4518a0d0432 0x228444f85050ff6 0x1a7c45382e50cee) (w 0x1424386818b0776 0x150a305c82900d6 0x26940c1871b97c2 0x226463683090522))) (q (q (w 0x21c4414860b0c5a 0x1a7c172889f0a0a 0x1424386818b0776 0x31c4630460b80d6) (w 0x228c3168899123b 0x1a7c453860b042a 0x1ac284870d05ca 0x2692305c3bb0316)) (q (w 0x227410183090306 0x24c0608829038a 0x18a444c88a71326 0x182c42d8a7b0c5a) (w 0x14143fd889b0776 0x142433388a1113e 0x62e0c5820b00d6 0x9e212dc5c504b5))))) (q (q (q (q (w 0x81c013896504a6 0x227c28281830a86 0x18ac4f2427980d6 0x10a42f18a6c8777) (w 0x187c2db835f071e 0x182e2ca8a451482 0x187c36a85e316f9 0x228c2ca860b12ae)) (q (w 0x21bc1728917183e 0x26ac03587fb1136 0x229c35789d30d56 0x252e0c586a90776) (w 0x228c536cc1f122d 0x226c437860b14f7 0x274c35589ab00d6 0x1aa41dd88a70d5e))) (q (q (w 0x17ac5bf460b8316 0x87430f8b7d8bc6 0x29ec5bfc5950432 0x1ac3fd889b0c16) (w 0xeec45386ab1356 0x1742305c18b0d52 0x12bc20e897515ee 0x28042f1838f0d82)) (q (w 0x18f4016870d0a16 0x15442a9853d0a76 0x165452285b70a8a 0x29b435445d18a0a) (w 0x108c2a886c094db 0x15e43038605071a 0x142c0d68a010bc6 0x1b54414870d16ca)))) (q (q (q (w 0x174410582ff042a 0x1f4c53688a30b2a 0xb7417682f105de 0x229c4a5885b0c16) (w 0x26ac48189d30776 0x1ab435789dd13d2 0x226c43786a90d56 0x1ac44f88710ff6)) (q (w 0x14ac44c460b8316 0x313c295c62b0776 0x252e30589550316 0xf6c56183611241) (w 0xc2413486d512b6 0x1d8c6368a410c3e 0x18ac1dd89891132 0x16543fd889b10de))) (q (q (w 0x80a536c2151052 0x1c320e5cbd90396 0x254c28582350daa 0x60c42189a51602) (w 0x1dbc34b81cb02be 0x20a453688a716fe 0x228c4a5820b042a 0x227c28287fb1136)) (q (w 0x182c0c5856b00d6 0x25520e5c85b05ca 0x2694184494b98ba 0x3044148c6d04f2) (w 0x178c2f5850b0cce 0x1ac3fd889b17da 0x269213cc20b114e 0x31b41848291181e)))))) (q (q (q (q (q (w 0x2bde1af860294f7 0x18f25f0c23d12c5 0x142c5e7870d04be 0x20a41078be1114a) (w 0x76c5ad823314f6 0x1fec44d861f0ade 0x62c035889f0a0a 0x1ec44a58279183e)) (q (w 0x18b444c88a718e2 0x216c17281cb0c52 0x72c60f8ad50c16 0x264c536830a8397) (w 0x18ac31488991146 0x20a41db81f89297 0x151429e86f702be 0x245c4e98a450b6e))) (q (q (w 0x1dbc3b1876b0d02 0xc1c4d28c5b0c3e 0x229c035889f0a0a 0x165430581cb1296) (w 0x5f45ec43b78316 0x28fc29e417d8306 0x210c4d289f70a8a 0x2df43b7869702fa)) (q (w 0x87410c8b7f1052 0x228c2ca83b7042a 0x227c28287fb1136 0x72c4a588a700d6) (w 0x25921dbc18b0c16 0x2bdc2794a7b87ca 0x1d8c3108acb08ce 0x3b448b86fb0ea6)))) (q (q (q (w 0x269404e8a7b1052 0xc243d8820b04f2 0x264c638830b0126 0xedc3168c1f1132) (w 0x226c437894b114e 0x72c305818b0ff6 0xf6c0cd856684f3 0x226c6348a450b6e)) (q (w 0x225a1dbc5950ff6 0x2afc25284ab1806 0x2d940d6857906ea 0xedc10582151052) (w 0x264c2ca8aff0e52 0x226445186fb0e6a 0x18ac31483bb1312 0x31e21dbc8710bf2))) (q (q (w 0x1fec44d8b7d0aa6 0xbc43e983b7114e 0x9e416e82ed05de 0x1654035860b0396) (w 0xa244214af78316 0x151429e86f702be 0x227c28283010c0a 0x174439c890300d6)) (q (w 0xaec3fd889b10de 0xc344518af7114e 0x141444f817d134a 0xbbc17887d3076e) (w 0x72c13c82dd05da 0x1a3c305806b0316 0x13144c24b7f93d2 0x181c1e384510a06))))) (q (q (q (q (w 0x1da44e98903148a 0x229c48b8b7f0ed6 0x42c4518af70c5e 0x227c0be89a5061a) (w 0xbc43e983b70a0a 0x9e416e82ed05de 0x182c035818b0396 0x2f861e38c7a96ff)) (q (w 0x1d8c52286070c3a 0x42c5bf87350ea6 0x2bdc0be89a5061a 0x18bc453889f0a0a) (w 0xbbc17887d3076e 0x72c13c82dd05da 0x228c2ca806b0c16 0x320c5be417d8316))) (q (q (w 0x226c2f08bed18b6 0x2bde03585050ff6 0x140c29d83651569 0x181c30284510a8a) (w 0x1414438810b0602 0x2bdc30e84a50c5e 0x16540be88290d1e 0x228c2e887391206)) (q (w 0x1f4c1db88a70576 0xb7417682ef05e2 0x27a430581cb04f2 0x1fec035889f0316) (w 0xc321b2c86f1136 0xedc453836518e6 0xb7417682f10fa6 0xbbc035818b0c16)))) (q (q (q (w 0x19021b2c1cb04f2 0x14f40af81f9009e 0x1dac4e985b70a8a 0x227c282890d06ca) (w 0xbc43e983b70c5e 0x9e416e82ed05de 0x1654035860b0396 0x5f4414818b1146)) (q (w 0x12bc4ba82d886cb 0xe3c0fa86c1035a 0x1874340815f005a 0x18f43a4853d0a76) (w 0x17442a2855116fa 0x1d8c52285b70422 0x5f441483650e6a 0x226c43788a30b2a))) (q (q (w 0xaec44f85050ff6 0xbc43e983b7114e 0x9e416e82ed05de 0x1ac0c5860b0396) (w 0x1bdc2e08a7a805b 0x5f6035889f0a0a 0x7d40fb801902e5 0x2b5c06e82b48033)) (q (w 0x640d6856f05b2 0x5f441486270d02 0x1ec431a809d0cd6 0xaa414d82a718b6) (w 0x307c44c8c69134a 0x1fec44d802d0c5a 0x1f4c1db88a70a0a 0xb7417682ef05e2))))))) (q (q (q (q (q (q (w 0x62c30581cb04f2 0x17c320401980d6 0x85410f88290f1e 0x1f4c1db88a30c5e) (w 0xb7417682ef05e2 0x1ac0c5860b0396 0x134a016c2790032 0x92c16b41738abe)) (q (w 0x2e5c4b2417d81b2 0x6fc0b9868902fa 0x227c282887116ca 0x1c8c64042b580d6) (w 0x2df431e87531502 0xad4414820f122e 0x16ac3168c1f1132 0x6410582ff005a))) (q (q (w 0xbbc3e983b7114e 0x9e416e82ed05e2 0x1fec44d860b0396 0x15b200cc18b00d6) (w 0xe4a016c6af13a6 0x2f0c5ec406b8236 0x247c276418b8a7a 0x2f640d4871a8397)) (q (w 0x28742bb42798a7a 0x150c0158b6c856b 0x23c21c9c18306cb 0x9c539402d805a) (w 0x2f640d48bc3051e 0x6a637b81830a86 0x216a1dbc47d060d 0x16ac4388a650752)))) (q (q (q (w 0x18ac44c8c6d1312 0x18ac016889888fb 0xa5c149892c805b 0x31a41858a990aee) (w 0x245c57f86a90e52 0x165400c87fb1136 0x31b423e88a1005a 0x7bc31589891132)) (q (w 0x31bc5f6402d9086 0x2cda23ec85b0bc2 0x108c3c18589035a 0x181c2a885530b26) (w 0x11f4302861f0c42 0x1ab434e89ab1206 0x216c18386a90d56 0x1fec4378a6518ae))) (q (q (w 0x229c42185ab10e2 0x17a4554456d805a 0x187c4ab85b70362 0x26ac4e985770cca) (w 0x1aa435586af13ba 0x1654172895515ca 0x182e1d88a448ba3 0x277448b89d31532)) (q (w 0x1a7618386a90d5e 0x15dc0d680d505b1 0x24bc54c471b93ba 0x3644b247498b2a) (w 0x1a5c142823305ae 0x57c0c287490e5a 0x151c2a9889f0a7a 0x1c6c39a85b70a8a))))) (q (q (q (q (w 0xbb417882ef0fa6 0x174442d869d05ba 0x21bc2b688a10b2a 0x7bc00c87fb1136) (w 0x269401688a71086 0x2292016c9cb005a 0xa3c09982330b9e 0xc2c0af82910c2e)) (q (w 0x1d1435481f518d2 0x2bfc5688917130e 0x26241d4885b0032 0x6b4140889900d6) (w 0x18ac41485930b12 0xab42318a848adb 0x52434c8acb0d8a 0x66c17682ef0cbe))) (q (q (w 0x31a4185835f07ae 0x274c35485b70b72 0x226c4378aff122e 0x1ac4c485f90ff6) (w 0x15b434cc62b1132 0xd5c4be456d8502 0xeac0b186050c12 0x240c13c889f0a8e)) (q (w 0x1fec43783070d5a 0x229c2d5801910e2 0xaa41b8416382be 0x7d40af81630522) (w 0x21c42c98589035a 0x58e47c890d114e 0xaec4ab8c430291 0x274c10886ab1356)))) (q (q (q (w 0x25244b243718d5e 0x73c0f6837110b6 0x7d40d6858917c6 0x227c13c815f030e) (w 0x21bc35789d318a2 0x16ac43887fb1136 0xeda13cc8a71052 0x58c13c83718502)) (q (w 0x15b44538829121a 0x9e6140896282c7 0x16dc1dbc5fd0c3d 0x58c35483708bfb) (w 0x26ca0b1c56d114e 0x1f4c48fc0d5024a 0x2526178885b125f 0x58c4abc2dd05ca))) (q (q (w 0x16ac2b6862f10e2 0xbec6304163805a 0x15b644c89891086 0x5440af8a4d17c5) (w 0x15b24b1c3a10a7a 0xd744be456d8c56 0x151430286090b76 0x5a40b0889f12c6)) (q (w 0x164c2c481ad03ea 0x20a42d587fb10de 0x274c35689031086 0x15144b14a1d8d5e) (w 0x287462885b7113e 0x20a42d586af13a6 0x252616e894892c7 0x258c50ec30712aa)))))) (q (q (q (q (q (w 0x16da4b1c871121a 0x2872526c6050c2e 0x269431789630d52 0x22840b1856d114e) (w 0x58e01685ab10e2 0x187c3b589d30c15 0x1c6c3e9456d8b2a 0x15b4305c2dd05e2)) (q (w 0x2a645d3885b18b6 0x229c00c89dd122e 0x15b614085950d32 0xede2ca83b70d39) (w 0x2e94128824f0829 0x12bc44b89751582 0x12941c786c50832 0x216c3e98c5b0c3a))) (q (q (w 0xb9417882ef0292 0x14f40c383b705da 0x8442a28551113e 0x1d8c52285b718a2) (w 0x229c317856d0e6a 0x1fec44d886f0d32 0xb441485ab0032 0xb614081630b2a)) (q (w 0x1b1456b84251509 0xf5c1ed81491596 0x291414b829305de 0x1cd44c98c691296) (w 0x262444c885b0d52 0x21bc315852b0776 0x10662ca87fb1136 0x14ae16e82f1125d)))) (q (q (q (w 0x18bc2e889490d39 0x21bc20c88a7134a 0x6443887fb1136 0xb442181630b56) (w 0x151c0b48532805b 0x10740224163913e 0x1b0c20cc61f0c0a 0x1aac35689ab1206)) (q (w 0x8e41478291060e 0x2fb42e685cf0466 0x21bc2878183114a 0x15b617280190ff6) (w 0x16ec3a086b306e1 0x227c2a383ab076a 0xb9448b856d0d33 0x229c4f488f90032))) (q (q (w 0x8cc54b456d8776 0x17342e7898507d6 0x6428788a517da 0x57c08389308e37) (w 0x151c1288533150e 0x245c38d889f0a26 0x229c4f488f90032 0x22842b6885b0776)) (q (w 0x2fb44bc456d9052 0xed42dd471b914a 0x227c2a383ab125f 0x1abc4e9871b0a1e) (w 0x18ac45389a512aa 0xb400c89171312 0x252642189e911f2 0x26ac48184190c41))))) (q (q (q (q (w 0xb7418386ab0d5a 0x173c119823705aa 0x21bc4528bed0b9a 0xc1a20cc0190ff6) (w 0x16ec3a086b30a56 0x227c2a383ab076a 0x21c448b84190a1e 0x7144f488f90032)) (q (w 0x26944f2862b114e 0x252442d89e50c56 0x20a42b68843005a 0xc9220cc8a1005a) (w 0x11436f85bb079e 0x1664245841d07f6 0x26ac4e9861f0c42 0x226c43786ab0d5e))) (q (q (w 0x8e41b883258ff6 0x2fb42e685cf00fa 0x229c4f48019114a 0xb9448b89890c56) (w 0x1abc4e9892e86e3 0x262431588a70a8e 0xdc428786988adb 0x229c47c801905ca)) (q (w 0xdc648b89890c56 0x1076245841d146d 0xbb4120c6870481 0x16642cd841d0d86) (w 0x16ec2dc8b2b0aa2 0x240c35589ab00fa 0x122e35789d30d5a 0xd7415182a70f05)))) (q (q (q (w 0x180c30285b70836 0x18741c7841c8d0f 0x122c34385510b5a 0x1abc4d5890313a6) (w 0x107603e86ab0d5a 0x26243158c63114d 0x2624438852a8917 0x107424583068a57)) (q (w 0x22945f685cd0b9e 0x643fd889b10de 0x262431588a70502 0xc1a20ec85b0a56) (w 0x57c099856d0522 0x227c2a383ab0a66 0x216c295841d0a1e 0x262431588a706e2))) (q (q (w 0x27a447c8019122e 0x14ac192830686e3 0x173c42d807d046e 0x22945f6871b0b9a) (w 0x262431588a70032 0xc942878162864b 0x262431588a7134a 0x27a447c8019122e)) (q (w 0x106401683711086 0xd5c01d41639142 0x12ac25b895b064b 0x226c43784f309e2) (w 0x250c0a343718d9a 0xc3416e82911812 0x216a20cc2510616 0x21bc2e8869d0c16)))))))) (q (q (q (q (q (q (w 0x165400c87fb1136 0x229c63983bb114e 0x25520b1c1630776 0x10760b186a918a6) (w 0x18e4027816703f1 0x31c03d81490212 0x1afc2e981b3035e 0x1a04172823d16b6)) (q (w 0x122e56887450c4e 0x7e40278941028d 0x2294287889f02d2 0x28431386810916) (w 0x20a43d88293052e 0x2264636811b00d6 0x2554085841d1312 0x1fec44d886f11e2))) (q (q (w 0x58c354802d0032 0x122e20d8960883b 0x1b044ad85e5150a 0x25bc1b883d707b6) (w 0x226457f8993190a 0x6444d886f1312 0x14ac24580448adb 0x21bc183860705da)) (q (w 0x51a245c0190ff6 0x1ec44d280a7013a 0x16e42dd848b0552 0x58c3a987350d52) (w 0x2fb4452841d10b6 0x122e016850f114e 0x114428184a515ad 0x181c295810b0b5a)))) (q (q (q (w 0x229c183830d0c0a 0x122c63983c70c56 0x15b431588a717da 0x1aa4016850f114a) (w 0x216c0b187530df6 0x13c2245c8a1083a 0xc2c1e885b90c36 0x18ac4c488991326)) (q (w 0x229c63983068a57 0x1cd435486fb0a56 0xc04526456d82c6 0x229c2a387530ada) (w 0x1aa437d87350a56 0x26922b6c89f02c6 0x14ac2b6830d0832 0x107442d848b0a26))) (q (q (w 0x1cd437d86a9005a 0xeda016c8a102c6 0x18bc2ca85b712ae 0x1cd42d5801910e2) (w 0x19a445381630ec6 0xc94490402d805a 0x1a7c36086cd07a2 0x1acc25584b7096a)) (q (w 0x2bfc31386b712de 0x262444d886f05ca 0x20a4315889918da 0x27e20b1c02d042a) (w 0x58c42d8325838a 0x1e3c10a88290416 0x58e450802d043e 0x1d0c4f485af1251))))) (q (q (q (q (w 0x6442189a50e36 0xede4538bed114a 0xeda20cc2911891 0x42220ec02d1396) (w 0x14ae063848b80be 0x8cc143456d8216 0x18fc30285e10bb2 0x164c59345ad9206)) (q (w 0x11f42b6861f058e 0x1ab435087690612 0x216c17288290b5a 0x18fc4a945ad9086) (w 0x11f42ec86a10466 0x210c42d82e50bc2 0x173634b828888fb 0x57c23e861f0ede))) (q (q (w 0x16b42a285af0a7a 0x21c40d48843134a 0x87c3c782151052 0xb942d588a7005a) (w 0x14ca2d6c85b083a 0x5be2a383ab02de 0x23c103805d12c9 0x11f42ec85d702be)) (q (w 0x15b4163447d8bc2 0x1acc32281ad0612 0x18142c9875d0b12 0x272c4d2847d13ee) (w 0x10742d6889f0a8e 0x854414820b0b56 0x2284016821f0f1e 0x216c1728163114e)))) (q (q (q (w 0x11f602f8206883b 0xc4b845ad8306 0x191463f824300f2 0x19cc335816f0e32) (w 0x20a410586610c6a 0x229c172821f0f1e 0x86410a821d02c6 0x226c3fd8019005a)) (q (w 0x57c61782c68007 0x23e418485330ada 0x1d743a986b30c8a 0x6400185eb0c0a) (w 0x1e3c10a88290416 0x151c172802d043e 0x171420c8163114e 0xa042d6889f0a26))) (q (q (w 0x854414820b10e2 0x216c016821f0f1e 0xe3c2da4003883a 0x1b544be84830d82) (w 0x18242f585e906ae 0x26ac48183ab0c0a 0x260c4e989230d66 0x87457f862715a2)) (q (w 0x16d20b7c54705ca 0x286c1da835712fa 0x23e448189d30756 0x21bc35486ad0d5e) (w 0xed62a380190ff6 0x106600c833f0755 0xd5c0208039077d 0x1d4c1638a1b0376)))))) (q (q (q (w 0x1c5c47c86450dae 0x16c44be84190e32 0x8642f586610ce6 0x8741da83090ada) (w 0x58c453816f05ca 0x21bc44d87fb0032 0x854414821f0f1e 0x57c23e4041805a)) (q (w 0x6ee2a380190a66 0x188c2da8be11435 0x23e44d587350ea6 0x42c02081bb0e22) (w 0x87410583b50612 0x87c3c782151052 0x151c17285ab0c5e 0xedc287889f02de))) (q (q (w 0xc4d2841d1142 0xb40b188a710b6 0x21bc44d87fb0032 0x1d4c47c81ba8083) (w 0x227c2a380410c0a 0xc4d283b70a1e 0x20a4105885b083a 0xb410f878f042a)) (w 0xc940b188a71142 0x1e3c10a88290416 0xe450802d043e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,117655328342102),(4,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073939),(10,80274013601808),(12,14362107990),(15,1490998),(22,117655328178224),(23,84629271881429189285584913),(24,1445717609974202416),(25,11677712430),(29,827043686533885362014318592070),(33,73148276912643758413807648),(34,299615645683329272013247643682),(38,53199082463666751791022216),(49,9664847919),(52,111526358554691710335696904),(53,963823652343037985),(55,1058469622188753101),(59,4464548966684787441689),(64,4464634531777024884761),(73,175929981050912),(74,8117409665079062012051),(75,65288783476248604570755208),(95,1711543786435682336),(96,14315123789751940145186),(97,8412728729037172129949),(98,16242262243),(117,1657386792460812385),(118,14905419600110645796898),(120,212523165492200682788326650029407069528578917757329434),(121,120410617757883),(137,684626314707345437),(151,1053963273782263962),(152,5030639288876911762834679730593878),(153,1094477526137757862),(154,102816485294234),(155,9798991907),(160,106663836270726),(161,106664104706182),(162,106664641577094),(163,15234908294),(164,14905419600110310195234),(165,106663970488454),(166,106664238923910),(167,106664775794822),(174,107214464712872),(184,10847144907794660253702),(185,1085494518957334697),(187,788223404620783751),(190,846779546430840979),(196,8523413684433464967302),(197,74962256293718159898493070),(198,1035927981128999046),(201,3579091737046895820829),(207,101716571013289),(210,127008760971335),(212,74962256293718161173700783),(220,10994520702001000833034),(222,10994736881380184383498),(227,102266259734699),(228,128654538801323),(229,7708187195749282681807231766986832),(230,128655344124075),(236,819754099772031030),(244,1080993118353236138),(256,6494042137350181625991),(264,13577348635934796931113),(272,1094498966815834295),(288,2028384577732141402395546015252498),(289,282280554095039643588122443794),(290,11289920815357093109778),(292,1121529913046130869),(299,837769598330101906),(300,1089971177462849682),(301,6863017558368784269427),(302,1089973376620322962),(307,127006881423459),(310,133605831155925),(311,126034796609696959604080660),(312,423388948615282714),(313,103915862720668),(314,1094498417932353582),(315,73450582456316567458594962),(316,12282175574),(317,66498742218954119836795020),(326,842273747042099354),(341,247615514018863101733507317766),(343,747805852612901954708832616486),(346,109414243783225349371682914),(347,9003105606939157643476),(350,9187573052624927908041),(356,4169211886128809115673),(357,423370803921633306),(358,2150183021712667094620374800023562),(380,12685099164),(381,436900844592824345),(391,792729752825897095),(419,9187505488733838868674),(421,131957167513787),(423,117661167575174),(424,8486475169637500256450),(429,132502896590993),(434,127008761364646),(435,1094503917571219657),(436,8966167083895043580058),(437,1094495120404390089),(438,202317723664461),(440,67797768020219822591213440273310416928),(444,1058449279075868826),(448,16617317571325240029249762260622311458),(450,14631403723),(451,15705186507),(457,1040455773099319471),(459,1094503917571219669),(460,9150548930945954291766),(463,8523377663334973759667),(464,8560329705972183711912),(465,8412710713539151020189),(466,247615514129579596624601300998),(468,51681006321696),(469,13208413754460270772294),(471,14056855885013754511392),(477,3383545),(496,120960976576539),(497,8412728724089973784721),(498,11812593799),(503,436900847076114464),(509,12470404365078758055954),(510,282280555275775397087943393298),(511,12470512453668838203410),(521,981902380739747986),(522,1089988771796639890),(523,1080993118353596618),(528,1053944579131490446),(531,103366643630227),(533,120960977551507),(535,133605831123122),(536,1441214007192518697),(538,1085463728604979342),(568,8670987640872774353070),(569,12322906983029065572432),(573,1121523315976511686),(574,96768768655505),(576,1121529911972421813),(577,63144820470472317848695823777978089506),(578,1117015867454570701),(581,96218006110353),(607,12766097270135124099163),(612,1121523315976626377),(616,123160135155868),(617,1044962122311000233),(636,14832771167),(644,194620672491619),(645,194621209362531),(646,194621209395299),(648,68613440138143526198296711),(649,16242229475),(650,1728679),(661,96218006036507),(666,1612345848116207654),(678,12987052816779058946080),(682,13282160193960348811304),(683,13282196222757367775272),(684,13282196226605859799080),(691,2434149150677748454006948261855266),(692,1117024664621220008),(715,1711431637256339501),(718,123705595478158),(719,14610325769466728251436),(720,1085496717980950733),(722,1585320400987529296),(723,130307833036972),(724,131957301805228),(735,129207784317098),(740,14020043460559512240179),(742,238048025960486),(758,13724918087124272185396),(759,1121529913046376658),(763,136355885252788),(766,940945655496914586780666634288),(775,1058470170803519662),(786,873795096478564498),(787,3539038),(792,14351864145614343323654),(793,1860046026913366058),(794,14315123789751604543522),(795,2312442300355490579888528234397714),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,3449143),(800,123707608768654),(801,2810167),(802,3547451),(803,34156102430733996644778044),(804,124806650757288),(805,1630361895557619754),(806,240188780772735502628699062304),(807,842273196279382070),(809,1058470171877400746),(811,3350811),(812,3514653),(814,3318049),(815,14499591230488700059682),(816,14647165183078376472610),(817,14794739135668052885538),(818,1630361895557636173),(819,3187043),(821,3186983),(823,12322934004627232448586),(824,3186987),(827,3350827),(828,2213825487468602064910),(830,2482270),(831,28412708573288342992797710),(832,3547439),(833,2271877479334687806636249575604240),(834,940868585590384861443707510816),(836,963869287847886934),(837,11326598117525976858630),(838,3219795),(839,3383607),(840,2548015),(843,3547447),(845,3350841),(849,32644945174212514352021530),(850,1540284404713799705),(851,9798991939),(857,3547457),(858,3252585),(860,1121523865060548665),(861,68916852301775236653883546),(862,3318091),(863,423371354281492506),(864,15052993570294320398402),(865,1711434386572542012),(866,14942313105852063088706),(867,454634856505791657618867499522093308493890),(868,299616551934922590019721297952),(869,9798991973),(871,126453636186214),(872,990912328639324365),(873,118211594469465),(874,15089945614031377539106),(875,3514703),(877,3187027),(878,133050705952882),(881,36574286111353832382849049),(882,614085967264501865862003212471),(883,13208413748962376736809),(884,36271648796553706417479720),(886,282280554205729115229634494482),(887,3416411),(888,517970588104065111),(890,3514715),(891,1044962122311065775),(892,131951194325104),(894,1058470171877269679),(897,69521536631065378811347138),(898,85771705958428),(900,136349240836216),(903,1094478076094660755),(905,1040450275608510665),(906,297140974714950986839901093940),(911,128652659441770),(914,4169446096401391386672),(915,3416427),(916,3481963),(919,1094504467595583690),(920,2271899778577775247328590166507581),(921,15369126022),(923,1666398390298755122),(925,1042418959786412277014991396902),(926,36574175471422334782791712),(927,127006881923177),(930,3416435),(931,3449203),(932,492747644817424802251079646336699974615074),(934,63140763971218915807341201539184787522),(936,15705358563),(938,1558298803491651610),(939,614054529363309102598229131288),(940,1049465169229701254),(941,1080993118353195051),(943,122408203798455938494070850),(944,1085495067505197165),(946,53332421574688),(947,4464634545524142047326),(950,4169446102999602266200),(952,2028466291749516060052333485178886),(953,29319845736440270149648410),(954,62128917282904),(955,1116992766971658265),(956,208914994659387),(957,8929215044004330766538),(958,1026919683100868776),(961,279807395206457740615961870370),(962,10738679823),(978,83572682702872),(995,1558304301049856026),(1011,1094477525197996179),(1012,436896997980028953),(1013,8966198612941531087050),(1014,12765628835850359627802),(1016,102264380375098),(1019,1441184320109936669),(1020,2842718),(1022,14315123807345938333762),(1024,119856566419546),(1026,123155101302880),(1028,58830046847058),(1029,4237642502641024136902981601790237691821367330),(1031,175925820325920),(1033,2454431560583041301546289728946210),(1035,963870386017157263),(1037,1053945129088696474),(1039,1053958323832209555),(1040,12986944728738600058897),(1041,1026942225236975816),(1043,134156727894067),(1046,106389936675054051826204704),(1047,4243021385370190667808),(1048,1094495670428213395),(1049,74962256293719262833090758),(1050,4464630028177397710880),(1053,990912328638898323),(1060,1121529913046163637),(1102,8670933581732514545725),(1143,1008906931710722072),(1144,175925820260384),(1145,1504264404458881094),(1146,196819561537571),(1147,8929070911221921120426),(1148,3383655),(1149,51681073430560),(1150,9150621011627119288416),(1151,51680267993117),(1152,102816283074587),(1153,3449209),(1154,36574286196933771651383344),(1155,36574175489444981777236024),(1156,1441214006923886609),(1157,1094503917638443206),(1158,3383599),(1159,284755528955165385041084342304),(1160,8965991421517195591814),(1161,299616551934922587820161171488),(1162,12323339334091656667223),(1163,3383390),(1164,69823804902845404135489591),(1165,109416789780668749611425866),(1166,11806880044021334065212),(1167,1013416581404254365),(1168,436900846807679008),(1169,3481959),(1170,4243233078744483151910),(1171,544992735825428536),(1173,74962256293719262832951494),(1174,2028426669809318655084077496205346),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,34156102367665457033764878),(1179,1094478076094898346),(1180,1441214006924009504),(1181,8855419025868775497821),(1182,3506270),(1183,12322888963682014994439),(1184,10738622606),(1185,103366643826835),(1186,133603280773267),(1187,15839617219),(1190,111225640025567413313937456),(1191,1044962120431952007),(1192,1094481374629748870),(1193,1396182408629731366),(1194,175925820325936),(1196,1117026313418997970),(1197,15052993577442286829634),(1198,34758794281953104350126106),(1199,8265118744350733107257),(1200,522480785271013458),(1202,117657543163990),(1203,100065357119542),(1204,96218677100583),(1205,3514721),(1206,2892097),(1207,3481935),(1209,1630397080600928354),(1211,3383643),(1213,3416379),(1214,299616854756740847033538379810),(1215,837755852756664378),(1216,2028448957264014187371642338213922),(1217,3440734),(1218,14631485535),(1219,3481903),(1220,1835103),(1221,1914160141344309296),(1222,7822338331541016559750),(1223,2629726),(1224,14765744323),(1225,963873131104747553),(1226,4464634531777025081376),(1227,2629943),(1228,270246216762392601),(1229,3449175),(1230,3383639),(1231,3088727),(1232,1062978719843696715),(1233,423364756406321166),(1234,1117010367546572857),(1235,972895730301157543),(1236,508965588073840688),(1237,3416445),(1238,1117015865104793657),(1239,14020070482157679116345),(1240,16309330098),(1241,873801694353555610),(1242,102814740168794),(1243,1062978718233223343),(1244,1094504467595583658),(1245,931005871208383140415272714336),(1246,3383631),(1247,1094503917571162290),(1248,1085494517078286505),(1249,1950085030084952078),(1250,128653330300989),(1251,15503745190),(1252,13208413754460270542886),(1253,1499222),(1254,8634085096041432768608),(1255,16309330130),(1256,522468138336845856),(1257,3481969),(1258,916177787583101432530488442964),(1259,123159933321309),(1260,129206173802669),(1261,131957301846188),(1262,3383659),(1263,36574249303445074409619530),(1264,1441182670238515217),(1265,120410080493651),(1267,1634873192974450744),(1268,3383667),(1269,3039553),(1270,209460992081952),(1271,3121515),(1272,68916852360328079795093698),(1273,103366643761203),(1274,103366642786347),(1275,4464634542775094181944),(1277,2028448957264014187361744988487686),(1278,16616688732438838669006218255830958086),(1279,1693481561117065272),(1280,14020070494803673833564),(1281,11142315338119445266446),(1282,1117021357562339383),(1283,133605831188693),(1284,136349642858551),(1285,9150422825756194070571),(1286,1441218408795824169),(1287,1008889885857620023),(1288,120960977617083),(1289,1396172513092231215),(1290,13208332681418425950255),(1291,3837386676579871416367),(1292,1441218404903419936),(1293,13872496541113814548536),(1295,1094498968963268755),(1296,136352528539703),(1297,13651108582383788974135),(1298,508965588073578513),(1299,517946396431851545),(1300,842269349196808334),(1301,96218677321870),(1302,11585073225236054728730),(1303,15034146912),(1304,423371354281492522),(1305,14698438810),(1306,129207784521837),(1308,986390583378493498),(1309,131953073455153),(1310,131951059410991),(1311,170435509944375),(1312,1711429987989159996),(1313,1094495120404332698),(1314,1657386792460615728),(1315,3449191),(1316,8412728729038447247554),(1317,247724370334842905),(1318,931042135182631542382517485616),(1319,1080963428250878096),(1320,8412728726839155589314),(1321,2150183023526277184971203076702218),(1322,13872496542762007986201),(1323,123709890445454),(1324,1914089222441615402),(1325,119856566419551),(1326,15369715807),(1327,136354072559711),(1328,119858982019126),(1329,119856968753176),(1331,1094477526070542490),(1332,8377170021389043374716794778116170),(1333,130306826453197),(1334,792356888670629815736789860401),(1335,63777983397948),(1336,123705394077838),(1337,13020586118),(1338,3023201),(1339,2028456387322249135360833805762570),(1340,1094498968963555482),(1342,1013430326775750810),(1343,1094498968359362743),(1344,544999332895195192),(1345,544998783139381304),(1346,436900847076180000),(1347,1058448728716075162),(1348,1044962122311065779),(1349,53332421525578),(1350,127007620407462),(1351,8634067138824709439682),(1352,175925618802717),(1353,120409141239986),(1354,8670992143371883397274),(1356,1630365194696540234),(1357,8966135548799832473746),(1358,1842027227269890082),(1359,788223404419432497),(1360,1094498968963571890),(1361,1094503917571096746),(1362,1859767),(1363,1693419987324829721),(1365,1657391190910009385),(1366,51681006387248),(1367,1099011914909311159),(1368,1441216206215749664),(1369,4169446089802912104465),(1370,8560329705974331408578),(1371,13577312604388663763017),(1372,1657386792527863856),(1373,120407261945998),(1374,423371354281426970),(1375,1585329197751697440),(1377,508965588745044048),(1378,1657386792527921249),(1379,4464634545523806421080),(1380,238047958810662),(1381,14942313113000029519938),(1382,1914091971287842864),(1383,873794544776364166),(1384,3407966),(1385,436900846807285789),(1386,3121246),(1387,63778922938460),(1388,14631493722),(1389,544987235649716256),(1390,226507180834876),(1391,8966176093294126874824),(1392,981868288160776225),(1393,1441214006923829265),(1395,73448811005867911578877978),(1396,1657386792527462417),(1397,14429650968),(1398,145657470096019569166547312004427082432546),(1399,13651113095330943262802),(1400,129204025663563),(1401,3514711),(1402,1878064824006098994),(1404,238048294404128),(1405,51681073496096),(1406,423364756406353958),(1407,3473502),(1408,11437499272096421175334),(1409,2271889873848535090615370251567138),(1410,8855495625552529277082),(1411,8486331036855090659496),(1412,8855495625550381531290),(1413,127008760782983),(1414,10335928353),(1415,51680805052466),(1416,544987235649732633),(1417,118761685926023),(1418,436900847076179993),(1419,1693419988063158328),(1420,1666430276538884178),(1421,1008923974476701785),(1422,73450582312183786861117594),(1423,127008761258150),(1424,127008760971399),(1425,106664977424550),(1426,1089992620221554834),(1428,1441205211099496473),(1430,136355885252797),(1431,1540294300586934359),(1432,8486511180284925698087),(1433,1099011912761499782),(1434,8966203116541158547657),(1435,1414162722278776874),(1436,119857036279898),(1437,73450951463264434129682626),(1438,1089990964712218714),(1439,74962366992199753001500882),(1440,188022394642439),(1441,1089975025887764626),(1442,13651113095330943262770),(1443,129207784546474),(1444,8929066404872709161106),(1445,226503153811488),(1446,12322888963682485272590),(1447,1657386792259026961),(1448,1008885488952279121),(1449,123155772080189),(1450,1058469622188712090),(1451,1085496717980573866),(1452,1504264404458881038),(1453,51681006338090),(1454,9150675030637351862389),(1455,120409074057386),(1456,8412526042313250930856),(1457,4908704643078655079690617892372506),(1458,7158183480145401471146),(1459,103915594293383),(1460,873797845257437327),(1461,8892204438074592379026),(1462,1040455773099180166),(1463,1094503917571063974),(1464,1094503917638443174),(1465,128657559011482),(1466,837765749569536142),(1467,1008891537675518010),(1468,9150287705671201398812),(1469,9150566928848098377817),(1470,299616854350871959857212489762),(1472,1504261105521393734),(1473,96217066496016),(1474,986406528444915883),(1475,12986944728738331623441),(1476,1860050425496617010),(1477,119857237205085),(1478,1089999760805240938),(1479,1089950282781990928),(1480,1058448728514478215),(1481,128657558552723),(1482,121510666248348),(1483,1040455770549117063),(1484,792729753027223687),(1485,1085496717980590253),(1486,13577348635934797389872),(1487,2434178864865948503441732438204450),(1488,58829979648014),(1489,72846340713725073318977568),(1490,990912328639144093),(1492,1121523315976249510),(1493,8043744303020015943879),(1494,2039903),(1495,9150422813659485626426),(1496,13872496542763753201720),(1497,9150269687976640061527),(1498,1053963273782313164),(1499,1117015863091470423),(1500,15705268371),(1501,986394982230483078),(1502,1117015867252736089),(1503,10738679943),(1504,8929233021562488823895),(1505,128104850071694),(1506,968380584257765510),(1507,873801694353506438),(1508,1008921775722152029),(1509,1080963972637270070),(1510,1062978719844090060),(1511,1117026313418735794),(1512,522468138068213789),(1513,120410617364573),(1514,702640713217220636),(1515,14631444683),(1516,9150666051479267508390),(1517,13208413754460270682150),(1518,8707921672960638042284),(1519,873799495061987474),(1521,1080993118353195178),(1522,9150675058121249792105),(1523,9150639029324163661929),(1524,564559297458000805908477755526),(1525,1116991675178483832),(1526,1089988765688963158),(1527,9150679559526753444023),(1528,13651113095330339184727),(1529,68917073748281861346967709),(1530,136355684065397),(1531,8412557571359201657000),(1532,68915929865476964466614406),(1533,1089950282312196177),(1534,1090003059340124272),(1535,8670843516337842946223),(1536,1099011914909573335),(1538,1711429987989159965),(1539,68915671624569631903293594),(1540,1094477526137757831),(1541,2292159898610742275262896285294626),(1542,12618117945200271351833),(1544,120406858768467),(1545,544998783139414076),(1546,66195846802871445708161179),(1547,1612345298024849446),(1548,511804786775567017320404041085301027045410),(1549,299616250293826553163901820988),(1550,1396179110363332663),(1551,1974367),(1552,10201251864),(1553,10201325592),(1554,12282167320),(1555,810742502202212376),(1556,1053941280395296874),(1557,8412589094906856038568),(1558,1008926170479853643),(1560,96768767647783),(1561,67706708771828323725033504),(1562,8265123215512351850589),(1563,1008905284121591904),(1564,5756041755716806778913),(1565,1035926881885814886),(1566,9150620988537844391975),(1567,1441214007192444960),(1568,1396148323769171987),(1570,777516413555760094553181634604),(1571,118210520506521),(1573,827014676889007141744320053262),(1574,16644989123),(1578,1950125162796302374),(1580,14362550358),(1581,68312204856963839812345942),(1583,1117015867252990041),(1587,8523413693229155344550),(1588,11806880030826456088624),(1589,1711431634102132781),(1592,1441218407722090521),(1594,1094498968963342483),(1595,873801694353555613),(1598,96768768483371)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576997 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c7c2a18b0b069d 0x225c41887d28083 0x58e25284ab0972 0x15dc17682e51259) (w 0x1aa43948a6d1532 0x26242ca83bb15fe 0x643fd889b0c56 0xc016821d042a)) (q (w 0x2fb460d876682df 0x16541728131114a 0xb410a88290032 0xc0b788a70a8e) (w 0x85441481a9113e 0x5bc43885ab005a 0xa8c4ee87488377 0x165430f89f70ec6))) (q (q (w 0xbfc4f38748864b 0x226c62d832505da 0x85410c80190ff6 0x151c0dd885b043a) (w 0x16ac43881a9113e 0xc01682151052 0x1cb20d4c16f114e 0x8140d685770b9a)) (q (w 0xc00c859500be 0x5bc0d489a51086 0x87c3c78c6702be 0xb410a88290416) (w 0x6b431987528377 0x17c5f682050c0a 0x82c00c85950262 0x87c3c782151052)))) (q (q (q (w 0x6a44d28003005a 0x229c0dd889f0a8e 0x31c538413182de 0x17c10281ad0d46) (w 0x642ca82e50c5e 0x854414820b0b56 0x5bc016821f0f1e 0x4ac4a040038006)) (q (w 0x17c102851112ca 0x20a410585ab0c5e 0xb410f878f042a 0xc42d813102de) (w 0x26940c181328007 0x3643e9402d8522 0x4c616e82f105ae 0x189a099c7290aed))) (q (q (w 0x1acc00188a3183e 0x2ab414d806a82df 0x18b444c8c1f0752 0xc4518629114e) (w 0xbbc03e824080d7 0xc2c04985cf054e 0x2b6c354874518d2 0x226c4b0891715a2)) (q (w 0x1f660f80190ff6 0x2592035c06b10b5 0x94414881311812 0x1aa44218c690616) (w 0x229c60f891715b6 0x226403589930c52 0x4c600188a30c5a 0x1ac4c982bb00f9))))) (q (q (q (q (w 0x2fb4452862d1132 0x228c31488a70262 0x26bc542406b8006 0x18f44ad89170ec6) (w 0x1bec04983090a9a 0x5bc48e407d922e 0x18a4453862d1132 0x228c42d82e50263)) (q (w 0x2b9c44b416f8006 0x2a1c0b180c701ca 0x307c438895112ca 0x80c012862d1132) (w 0x71410280031146 0x58e035820b02de 0xb44d287510441 0x245c35483090522))) (q (q (w 0x264c3148c1f02c6 0x228c316889902de 0x1aa403e402d8006 0x1fec44d886f122e) (w 0x264c31488a7183e 0x83c316889902de 0x1ac0168829041a 0x2a12016c0031146)) (q (w 0xf2456586c508c2 0x1bec4b783710a9a 0x307c437891715fe 0x5bc4c98629114e) (w 0x18f4076862d1132 0x228444e8829041e 0xbbc44d806b0416 0x228c01682ed0ff6)))) (q (q (q (w 0x27fc5d1407d8006 0x307c48b87530c2e 0x8cc0f8828482c7 0x24dc16a88291086) (w 0x58c2bb81ad16ca 0x189c57f86970e52 0xb416e82ff00fa 0x229c60f801910e2)) (q (w 0x264c035820b0c52 0x228c316889902de 0x4c445140198006 0x6640a4402d8006) (w 0x1d4c56b8acb0c0a 0x2a0448b816308ce 0xb417682ef05fe 0x5bc4c9801917da))) (q (q (w 0x226c437806b0416 0x18b444c8c1f0ff6 0xc4518629114e 0x6620885da8007) (w 0x2ea2016c3d11241 0x1f6287806b82f2 0x2bfa098c6610b3d 0x25520b1c5950266)) (q (w 0x87c5a7416f8416 0x177c21784128353 0x188c2b884948377 0x9060af89528443) (w 0xea2192c3d71815 0xd642ac4371842a 0x25521dac5330a6e 0x119c27643b7842a)))))) (q (q (q (q (q (w 0xefe0da8a308777 0x7d220cc6a9060d 0x23c12b441d835e 0xb0c03c86ec8ab3) (w 0x60c591456d858e 0x16b62558abe8b3f 0x287a2e8c5070ba5 0x178c3f1425384a6)) (q (w 0x182e14d87ca8bcb 0x22da122c68b0489 0x186430346338956 0x19ce3a983090cd3) (w 0x2afc47546878d52 0x1b141c886228d17 0x111a076c29301da 0x91234cc313062e))) (q (q (w 0xc32122c13d00f2 0x12ac310469d8436 0x1a861a08a148d3f 0x1e7a351c5430fb9) (w 0x1ade41084ef08b2 0x12e43f28bd51059 0xf443cd46b78d6e 0x158c2a046df87a6)) (q (w 0x1c462558a6e8ddb 0x1c5e0df82230409 0x1c6e50487770f51 0x1cb61138175040d) (w 0x30aa3a1c21511f5 0x5a44d1474982ba 0x1e3e0bf8b1e8eef 0x8b6116822f0ef9)))) (q (q (q (w 0x19e23fdc9cf11a9 0x1e1a410c21300aa 0x2ae2414c79f0536 0x504147482d842a) (w 0x20b453a8abe9087 0x229e2558790913b 0x24e246ac2f10fc1 0xb6a48ecabf12da)) (q (w 0x221a494c77d0e92 0x24b618b88731012 0x1254248807b0c61 0x24be02c80570766) (w 0x180a4a4c2330d7d 0x1cc24a5c51f0a36 0x1cc630e86210722 0x255e190831b0a75))) (q (q (w 0x258e184893911a9 0x524b8ca9d12b5 0x210a4bac00d0022 0x282c4734843828a) (w 0x264e18d818892f3 0x7ea4d1c321001e 0xd7c38a467d8cfa 0x26be10a8ada934b)) (q (w 0x3424f2c23d0d7d 0x2603d80090caa 0x195608a811d0f01 0xeea4f3c3410755) (w 0x27d44a943bb879a 0x14d60b4853493eb 0x27de14d84590c11 0x2faa305c60b0fc9))))) (q (q (q (q (w 0x1c124fcc1d90536 0x1be24ffc00d0022 0x174a505c00d0022 0x260250ec23d07e6) (w 0x260640a88cf1116 0x3f250fc4ab1161 0x18e207ec2f703d6 0x143c5e641eb819e)) (q (w 0x7ae06681ea85ef 0xa2a518c4a50941 0x440dd4a378466 0x2ec44364a658efa) (w 0x239a536c86510d2 0x6ea537c86d036a 0xfac4044a758efa 0x21a40da88e294f7))) (q (q (w 0x12861ba84a0952f 0x29d2554c11b0f7d 0x200253ac0110c92 0x282a556c011001a) (w 0xd0446e4a0b91a2 0x2ab64568aac9573 0x1dfa560c46b10d9 0x13c41e9879f08d6)) (q (w 0x1e544ba4ae589de 0x1e8408c87808f2b 0x43c4ff41138226 0x7943974975984e) (w 0x2b043d549ff9546 0x2bde25c87e49583 0x2b92591c4b90fc1 0x116c3dd4b278956)))) (q (q (q (w 0x1efc08787e09657 0x1f6a5bfc775169f 0x43e4ba8c27021e 0x3ec08084390131) (w 0x406136895881f7 0x2c9c4538b7b170d 0xf44474426d95ca 0x25d654188e88873)) (q (w 0x23aa572c5230a75 0x345fc497592ea 0x151c4934b2782ba 0x238c5fe8b44970f) (w 0x16545c64b4591d2 0x2e8e1ef8a44971b 0x1dea5d3c59515ad 0x2ea61998383082e))) (q (q (w 0x2f563df845b1145 0x216a5f0ca411165 0x1f4a5f6c7ab08b6 0x2a125fcc7a108b6) (w 0x30cc4364b7f96fe 0x1c41b780349807 0x2e1c37c403580da 0x2002038c6cf0e12)) (q (w 0x2b436e89cb121e 0x303e0528aea86df 0xda260dc0a31849 0xbcc0be43698a46) (w 0x2d362708b4c82fb 0x2c724a1c0871285 0x136c2a64b1d848e 0x2cce0058b328a9b))))))) (q (q (q (q (q (q (w 0x2df22b3c51b0acd 0x14740984b7d827e 0x1aee51986ba8263 0x27f226ec4dd1895) (w 0x135c48749fd827a 0x136626c86b6921f 0x175a35bc4df125d 0x4c599492f8a1e)) (q (w 0xeee26d83ba9667 0x2df226dc4df0fd9 0x135c38847ed8a3e 0x64e08a819289af) (w 0xf02388c5a11751 0x2b40a14b7d87a6 0x2d1446e4ba98166 0xccc0974b4591d6))) (q (q (w 0x309e5b98415085a 0x722615c1e50e91 0x165445f41df83be 0x310e18f85d6985f) (w 0x304a5d7cbaf10b5 0x312646288c313ae 0x2cbc625c341115d 0xf545a64c4f888a)) (q (w 0x1a6634c886e98a3 0x1ef2629c1ed17c5 0x136a62bc8a108be 0x93c0a24c5b818e) (w 0x216c22c885e98bb 0x7141a58b6490b7 0x249c5418be48697 0x227c22f87ba96cb)))) (q (q (q (w 0x60c4e3859e97cb 0x25d65b2897498c3 0x2d9642f8ad30f99 0x318e18d832b0dc9) (w 0x2d7430285471875 0x2de43eb4a0b9416 0x202e3c1880a98cb 0x2562389c7130671)) (q (w 0x141c4f34c67940e 0x2fac22c8c3693cf 0x11644604c698d12 0x21b2636c8eb1146) (w 0x2441374c6f90b6 0xc9c18f8c6298e7 0x31e60a18be298c7 0x1cf263dc3d11699))) (q (q (w 0x1b3c37c87a50552 0x31fe15487a48e7b 0x2e0a640c21503e9 0x46c3d54c83823a) (w 0x1efc1728c70990b 0x2fbc4214c8790d2 0x1a7a644cc4d028e 0x18ba1d7c4ab075e)) (q (w 0x138c62f469f89c6 0xb7433c4c5f816e 0x93c0a14679835a 0x1c12645c2d905ae) (w 0x1e92646c0df01aa 0x2ac3d24c8f8146 0x71412782da9923 0x32560a182da9927))))) (q (q (q (q (w 0x52c0a780bd0571 0x318e6318c911086 0x1a12647c11b191d 0x1d8c1d482e50956) (w 0x37c3844685922e 0x27864c789e09923 0x318a2ffc5ff09ad 0xfcc2e84c978162)) (q (w 0x317c255836e8ba3 0x164418e814486df 0x317e64981c505b6 0xc2f08459075d) (w 0xb7464b8c891666 0x138c1b7825105ae 0xdbc056880086df 0x1a76153869c86df))) (q (q (w 0x2f3a644c4591395 0x324e0a3814f028a 0x326648b86a9101d 0x325c00184590ec9) (w 0x76c4094c9789c6 0xea404986030c3e 0x1aa425a85e305ca 0xe3c48b87630ea6)) (q (w 0x21cc64dc921150a 0x22d442e88af0ffe 0x80a64ec00308b2 0x200264fc22902ea) (w 0x1aa463887b3013a 0x325c42e82e5122e 0x15143b0436f86de 0x23ea3b0c6030c3e)))) (q (q (q (w 0x256c54e863d18d6 0xfac4b0813f0632 0x180c4a5849d06be 0x1d8c25282a3054e) (w 0x2a144908a830ea6 0x1e22635c5e3122e 0x22436e4c9787a6 0x31ac54284a5093a)) (q (w 0x110a635cc8906de 0x1164001893d15e6 0x12741f5840b0006 0x2a121b7c36f18d6) (w 0xdbe1b784a51912 0x37c4008b6312c9 0x37c6314b63818e 0x2d8e1b784e316c6))) (q (q (w 0x2dc5b187651939 0x4dc64d4b639912 0x1fc436e86a70d9e 0x90c2f1876098c7) (w 0x984105819703a2 0x1afc47d8abd0612 0x1d8c1e3894b05ca 0x2d9449086a90ea6)) (q (w 0x1d406d84e3122e 0x38c063828118c6 0xdbc34f8b631912 0x90e1f58bb481b7) (w 0x177a3b0c43d1395 0x324a045c08b011a 0x36c1b78c4d010a 0x36e2198350811b)))))) (q (q (q (q (q (w 0xdbe08e811b0efd 0x23604680ad191d 0x192a5b1c1150e09 0x281c2674b658a0e) (w 0x2b40468708976b 0x1386270800298c7 0x20d25f7cbef1811 0xbc43e64c0985e2)) (q (w 0x322626f88ae98d7 0x1e42647c4df1165 0x137c59e4c9b89be 0x27ae4f58736967b) (w 0x1cd43a98a4d060d 0x327638c88f90d66 0x180c19d83eb0da5 0x27a448183ab15de))) (q (q (w 0x141c3b1876911f2 0x180e2f18a010a8e 0x1b4e18f831b089d 0xe76199839d0ef5) (w 0x52c42180a30571 0xbc44ca4769829e 0x20ce57288329087 0x1e4247cc0b709c1)) (q (w 0x2b962dc84df07aa 0x187a577c4df0fa9 0xfac5c449ed93da 0x2944303806f0ea6) (w 0x20ba5c4c98908a2 0xb945c485030216 0xa6c2f18989047a 0x1b463688a8e905f)))) (q (q (q (w 0xa6c11e89eb12a9 0xce2547c21f13d7 0x11dc23a88d9112a 0x328623b86d29713) (w 0x281c4ac8823082d 0x85464e85329947 0x327614d854702d2 0x237e46f8c090fb9)) (q (w 0x1e1c41e83d51565 0x2652604c851109e 0x4940858bfd11aa 0x2cf44214ca59312) (w 0x3c0098a5a9087 0x23540868834994f 0x26ca41ac8e90f7e 0x87c5664ca981c6))) (q (q (w 0xc245c786af07aa 0x4443bf4acd932a 0x32b605a87049957 0x502657c34d0a75) (w 0x151429d853d069a 0x240c50d860911be 0xbc408683090d5a 0x262423c8451106a)) (q (w 0x241c1d889de906b 0x5340a78bd91876 0x52c37c81410e3e 0x264422880b50dba) (w 0x1c221d8c0c51772 0x51a46fcbb9016a 0x102c4ac8907816a 0x11bc5dc88df0762))))) (q (q (q (q (w 0x43442143b19312 0x296c069827a91bf 0x237c5778047808e 0x1acc5718c9b016a) (w 0x114459e86070eba 0x294423c8a6308de 0x9ee4c48ca714ba 0x237e05a80af14b5)) (q (w 0x18b400f8a090762 0xec64c4847911f2 0x16341d681e30091 0x51c41a87048093) (w 0x102c06b80b5181e 0x26444c4806f16aa 0x2d40a143ad815e 0x14840ac8be3106b))) (q (q (w 0x1c6c4c883ad14a2 0x2bc47c862d08f2 0x4344ae43ad9312 0x35c476886d0fca) (w 0x2d5420580c701c6 0xeb45c487c300de 0x11e447c871b003e 0x1be1d8898908de)) (q (w 0x210c59f84491215 0xa7c52e846f08a2 0x29844c4847914c6 0x15146448a5f11f2) (w 0x1ab448186091436 0xa7c228810d1522 0x29844c4847914c6 0x296a1d6ca5f11f2)))) (q (q (q (w 0x322405a8b3f081e 0x297423784511436 0x262423c8a63053e 0x112652f88f914c2) (w 0x2b8c64d80b5008d 0x2bbc224875d0d66 0x1404647827b075a 0x329c528829f0c5a)) (q (w 0x298452e8a5f14c6 0x11e447c83b100de 0x22c2023c98908de 0x323c2ca806f89be) (w 0x262427b804684f7 0x23e414d801e808f 0x26545c68acc875b 0x2624095810b05e2))) (q (q (w 0xb6a224cca50763 0x2eec1198869170a 0x20dc1a689531602 0x2084495853d032a) (w 0x141c2b788dd0aaa 0x1b1436d872113aa 0x27b41ca85450ffa 0x1e6c5fe86c30c0a)) (q (w 0x23a444588cf11c6 0x314244843d11a2 0x14244ea88e4832b 0x27b433386db0b2a) (w 0x146c2fd85470ffa 0x178c5fd85b488f3 0x11e2280c605171a 0x16542cc8479910e)))))))) (q (q (q (q (q (q (q (w 0x65428085fb13da 0x27a44d5890313a6 0x1aac35686af0d1e 0x10f454882f10d52) (w 0x1124232846d0912 0x6564c4812b0216 0x165417885e313d9 0x6543de87bf0f82)) (q (w 0x6564c481290216 0x2b8c018c3d50061 0x1e843ef8449843e 0x12722b7c7e10f02) (w 0x6542058609820a 0x494094812b0ade 0x2624281862d003e 0x11c36983ad11f2))) (q (q (w 0x1b6e05287b8832b 0xbc45fa89d1021a 0x149c3ed8c011043 0x130426283390a42) (w 0x26240ca84a50986 0x65602386d3075a 0x20de47c80a50e35 0x1e7c548821f0061)) (q (w 0x49409588eb0fca 0x2624281862d0216 0x225447388371492 0x11c4c4819511b2) (w 0x2d544f8849c8063 0x23a4417886901c6 0x6564c8898911a2 0x27b42fd81a9171d)))) (q (q (q (w 0x2624095810b159a 0x1261c1804892bb 0x148c5058caf0e65 0x56c290815502b2) (w 0x25742c980490672 0x1ab4357890313a6 0x26441d682f11522 0x103409581250216)) (q (w 0x65428186090802 0x262431688f9003e 0x1f320cac0470062 0xce44178b5501c6) (w 0x26440ca87db0fc6 0x100409288f9003e 0xc44c485030c12 0x140c304840b008e))) (q (q (w 0x1cca0cac0471312 0x20843ed482f815e 0x259c5138c0e9043 0x28cc4da87f10e0a) (w 0xce400780131122 0x208624488f91042 0x31344e78b3f06a1 0x130426288210816)) (q (w 0x26240ca84a50986 0x65602383ad0062 0xce4357898b0091 0x1004548821f07aa) (w 0x182447587e50f3e 0x18b408581250256 0x225446c89890a06 0x236444a8a49106e))))) (q (q (q (q (w 0x11c4c48031032a 0x1e0c11b8c728063 0x154c43987ff116a 0x1814232846d0966) (w 0xbc459e88430c42 0x1ab448186ab1356 0x23e4530829b1522 0x9bc28788268093)) (q (w 0x97c0488c890bee 0x1ffc30280450a8e 0x12cc25d861510e6 0x1ffc022409194be) (w 0x17ac26f81a910e6 0x1166478a5f0bd2 0x151c19982f71911 0x11431086050122))) (q (q (w 0x2b942c9827b0092 0x1abc4d5890313a6 0x2a4410f86ab0d5a 0x2bbc5318c9b05e2) (w 0x494094812b191e 0x2624281862d0216 0x297c47c8a610536 0x298a022c031008e)) (q (w 0x2a44024c10d014a 0xbc4520876f0d66 0x2cf402489d08123 0x18b40488c8e8093) (w 0x23e4530829b00de 0x30c57784a514be 0x29746538989008a 0x39c5df406f8062)))) (q (q (q (w 0x9d41d389b714b6 0x100c4118c9d0672 0x143c1a88c89081e 0x13f46518c8f0a0a) (w 0x297c47c8a610c5a 0x329c02280c3008e 0x1bc4c4803114ba 0x30c57782f10092)) (q (w 0x329c14d8045094a 0xc45308a5d14be 0xc627088f91312 0x11608681170f01) (w 0x42c094871b1521 0x1e82023c8f91312 0x45c3df40499956 0x2f443c0406f8f36))) (q (q (w 0x2bc6494091971e 0x6560a68c7881cf 0x6a60a0814b17b1 0x39a137c8df1309) (w 0x1e7a073c327016a 0x41409740918122 0x4164c484fd065a 0x2d40cac1470329)) (q (w 0x1824206810504f7 0x9bc193862d09fa 0x30ea082c9890062 0x1be40a68b1f0c06) (w 0x53c0a0814b0dba 0x31419387090e3e 0x129431680b501ce 0x2d40ca80af1312)))))) (q (q (q (q (q (w 0x414281862d015e 0xc4193898908ea 0x87c574403189c2 0x41617889ec81cf) (w 0x1f344338c0510d1 0xc65d6803085ef 0x434082440389f2 0xa6417887a0820b)) (q (w 0x1d0435989090616 0x87c01883c7148a 0x313452486d088cb 0xc44c4836b0816) (w 0x2d437c446d84de 0x130e60f8475815e 0x137e36984f51321 0x21aa27ac62d11a1))) (q (q (w 0x13e63ce88e51566 0x16642ca84bb08f1 0xec44ae86c30aa2 0x42c13784890a02) (w 0x4a4092856f05e2 0xec62d589890256 0xec447384650f3d 0xc41e38c0909f2)) (q (w 0x26ac35489e90216 0x274c35689030d56 0x1c6c2b780470d5e 0x4ac094812511f2) (w 0x127a023c5ab1312 0x11c0718387870e 0x9bc018898909f6 0x1f02023c4c3087a)))) (q (q (q (w 0xec63ce88e50892 0x2f4422485e311cd 0x1142b783b10122 0xf8c0528c230e36) (w 0x262425284c1098a 0x16ac137803111f2 0xec2048c46d0986 0x214c476829b014a)) (q (w 0x27ac3d543b191f2 0x1e02224c21f0892 0x540828bbf01ae 0x16542f184490efe) (w 0x41605288f9003e 0x213c3cc8a8f10cd 0xeb4137810511f2 0x9bc1c38030820b))) (q (q (w 0x1f940888ab2870f 0x414473879f10da 0xec41c380e301ae 0xfac200840d07c6) (w 0xf1c4c480910da2 0x11b4023826f0062 0xc44c484df0986 0x2d4417403184de)) (q (w 0x26243158031008f 0x4c54d403189c2 0x9ea048c321063e 0x26444c4862d015e) (w 0x20c04c40318062 0x9bc01884e08107 0x11402440318806 0x1eac08687cc808b))))) (q (q (q (q (w 0x41601889168093 0x1da137cbe11161 0x22a445b87b305ca 0x4743c840778062) (w 0xe1e4bb84da84f7 0x1fe21d6c0b712bd 0xf8e26d83b18062 0x100e3d9810d0fa9)) (q (w 0x15e426d82bf1481 0x245c39486f50ec6 0xc42ca8aff127a 0x46c3de440d86f6) (w 0x1196172826e8893 0x3212236c0b514e5 0x25245734479814a 0x281c26a44bb8062))) (q (q (w 0x130e59d850f074e 0x133a26fc0310751 0x3262270c32d065e 0x29405b80310e36) (w 0x1e4a27dc62909f3 0xdbe1b787b5022e 0x2012280c0b5159d 0x17de607856f8236)) (q (w 0x1da301c10b177e 0x180c06384bb1672 0x2bc25282e509f6 0x324a03bc6290c5a) (w 0x5a433e44fb816a 0xe9c5da46038062 0x1c52304cb3b0a1e 0x10941e483cd017e)))) (q (q (q (w 0x1d941f786b31356 0xc43138ad109ae 0x1aae2828c668cfb 0x1e62361c2e50975) (w 0x103438f46d1843e 0x13e40858bbf0df2 0x1dc36180c7015e 0x273c389440d894a)) (q (w 0x191e018864689f3 0x12942068ad508c9 0x2aa2206c03100ee 0x11962ca88c1014a) (w 0x12ea361c0a5190d 0x2b0a389c2eb0196 0xf443ba8ba70bf6 0x12fc3f547418062))) (q (q (w 0x65225fc031167e 0x31c0578a570046 0x103425282e50976 0x1b0c460476f80ee) (w 0xeec4be46c38576 0x27223cdc8bd101a 0xcfc0f5884702da 0x23d44be81490776)) (q (w 0x124418a879b0a8e 0x147405b835107d6 0x2834018859b0bd6 0x12ec31186210d86) (w 0x26ac37786270d66 0x291c49e896b15a2 0xeee17280311306 0x1a1408d80a50f85))))))) (q (q (q (q (q (q (w 0xeec46288eb0062 0x12943b784e10c12 0xa221ddc40d00ee 0xea0b2c29d02ca) (w 0x52445786bd067e 0x164c2cd85eb1676 0x188c3108323079e 0x26ac36b8a0d0906)) (q (w 0x189c568893d0d66 0x22ac439856b094a 0x22cc01882e50ffe 0xeec03b840d116e) (w 0x238c232867c853b 0x26ac31185c51182 0x1ef219fc03115a2 0x22fc342811b014a))) (q (q (w 0xb94311833f0b2a 0x18ac0188ad11356 0x17e403b84a5125a 0x1494061433f853a) (w 0x2cec15e84c30c12 0x203a15ec29d067e 0x42c090867d141e 0xeee01886270d66)) (q (w 0xeec206cbbf0329 0x124418a85f9003e 0xfac24980c7016e 0xc456886ef06a2) (w 0x171425280af05ca 0x18ac27084d1067e 0xaf603b829d057a 0x15d4075833b04cd)))) (q (q (q (w 0x26f44ee89d31702 0x16541e887630ed6 0xa72133c37b1482 0x294570429d8c56) (w 0xeee01883ee867f 0x22a41e884a5067e 0x1dc15e88b3053a 0xa760188a6880ef)) (q (w 0x121a15ec4f700ed 0x138421983ef814a 0x2302232c077057a 0x1dd43df44bb985e) (w 0x26ac31184bb162a 0x1294172803115a2 0x1194314847f08a2 0x15b233ec077057a))) (q (q (w 0x87410c880f0532 0x189c1d4897b0d66 0x6b401882e515a2 0x1ed445c85c50b1a) (w 0x250428043a988fe 0x263c183450180be 0x14040198215075a 0x23041d4810b06de)) (q (w 0xc423f82e50c52 0x18a43ba8aa88753 0x11fc22884a50eca 0xe6c232867d0752) (w 0x10cc15e84cf074e 0x2c5445443a980ee 0x114425283a90f66 0x1dc232847f057a))))) (q (q (q (q (w 0x15400a40778062 0xea61e888b2857b 0x22fa1d6c37b1531 0x4543ea44338892) (w 0x119610a83068893 0x14064e78a7b1199 0x2aa233ec71b0619 0xc427784ed07a2)) (q (w 0x313465084ce8d0b 0x1dc35ec3290656 0x1b0e01888fa80ef 0xeb23b5c62d09a1) (w 0xfac4ee89590a0a 0xbc417b86470ec6 0xbde43387cd10d2 0x1dbe018871b15f5))) (q (q (w 0x1c143cdc10d0f49 0x32323fcc0af016a 0x1dbc16e89b305e2 0xbdc410c0b7016a) (w 0x13f425280770ed6 0x134217bc7f909a2 0x178448d482389fa 0x2b445d388090e4e)) (q (w 0x29417b482786f6 0xeb44f78c0485ef 0x20be43387cd10d2 0x1fe2410c0a51041) (w 0x208c4108837814a 0xbdc5038505105e 0xbde03b84a50ed6 0x1632381c42d0e05)))) (q (q (q (w 0xe9c1cd80af106a 0xbdc261870309aa 0x1eca17bcb9509a2 0x9ba410c10d014a) (w 0x12943b5882395aa 0xc417b87d505e2 0x9d441087428ed7 0x13541d3839b136e)) (q (w 0x130c31687031166 0x21743ea82f10ed6 0x13445ca807705ee 0xc441342758062) (w 0x1e5c0b4878685ef 0x134431582748987 0x50c16c87f084eb 0x3e403b80af016a))) (q (q (w 0x1df207ac27501ea 0x22268c24d037e 0x124426d803700a6 0x1bec4de89770782) (w 0xc41bd83d309e2 0x17c4a088348013 0x3a4004878906b6 0x217c25288570fde)) (q (w 0x217c23c88670c5a 0x1dc13a862d01ea 0x18a45df8c928013 0xb5a26ac0d5015e) (w 0xc3a268c2d909a2 0x1354004430f830a 0x2172004c27501ea 0x9d403b800909aa)))))) (q (q (q (q (q (w 0x294601400981ea 0x18a403b862d094a 0x1c0e4a8881a89ab 0x3d43b5c0d5177e) (w 0x135613a800909aa 0x1daa3c3c47910bd 0x1e1c13a80f50012 0x2626a80770c5a)) (q (w 0x5a407ac63f0511 0x187455587ec89ab 0x274c3948763075a 0x124417786f312ee) (w 0xc42ca837b0c8e 0x13345f984f88c8f 0x72c07546f38996 0x27744b587350ec6))) (q (q (w 0xc41e885950e56 0x72c35583ac8397 0x191c1f586f310be 0x218c433886910da) (w 0x120a0e5c529094a 0x26ac35484931202 0x238c56889170dde 0x221c40888cb11ce)) (q (w 0x175406183531012 0xc41f584a50a42 0xd244d38b1e8d57 0x23623b5c4f70186) (w 0x1dac46688d10c8e 0x13dc27c83eb0d56 0x13342658529094a 0x9d400481cb0c5e)))) (q (q (q (w 0xc0c52241cb80ee 0x27744b58735157e 0x1cd227bc3d10e56 0x6e4522803d070e) (w 0x142c38686770daa 0xbb427b8a990af2 0x99c2ca83d105de 0x2184434885f06f6)) (q (w 0x7bc29487ef10ce 0x99e05789068373 0x1bb21c3c34d129d 0x6142a144f982f2) (w 0x50c16a4579869a 0x191e488895101b2 0x3dc17a806b1251 0x133c19a85790c8e))) (q (q (w 0x6e41338a071092 0x2403b85c5094a 0x6e613a81cb0c56 0x8541e884f70e49) (w 0x21a442f8033075a 0x1c3a133c03110ce 0x99c05a814701b2 0x72c31581b90a0a)) (q (w 0x129403b800904ea 0xeb6057814681b3 0xeb41a6817f0a81 0xbcc17a86490ac6) (w 0x1294282826701b2 0x72c315800900ee 0xa7206cc1b904ea 0x227439a8c8508fe))))) (q (q (q (q (w 0x8541e88595148a 0x21a442f803306f6 0x191a133c03110ce 0x5fc29f429d816a) (w 0x1c0c1a6800d0ac6 0x212414e80f705ea 0x281c267833504ce 0x72c31581b901b2)) (q (w 0x2413a8077094a 0x103c05a880081b3 0x22da07bc8ad0de6 0x129407b88a90e82) (w 0x134207bc8b31162 0x191c1a684f901aa 0x14144b941b9915a 0x5e403589dd0406))) (q (q (w 0x1c9455687630416 0xb7417982f504de 0xf4445885950372 0xcfc44e41b99166) (w 0x18ac45481b91056 0x22c4459859501ee 0x1dc25280d910ba 0x219a06cc00904ea)) (q (w 0x238a07bc4a51012 0x188440888e712fa 0x20241a9818f0c46 0x24b4061877d1356) (w 0xbd45e7850115a2 0xfac25282dd05e6 0xc43a88a0712b2 0x25641f580f7123e)))) (q (q (q (w 0x2406c8751140e 0x18ba07bc27500ee 0x208a07bc0f70012 0x247c01884a505ba) (w 0x1db40528b7a831f 0x22bc2a3818f1152 0x217445888b3116e 0x9d403b84a501ee)) (q (w 0xbda07bc0d90012 0x63e4348867094a 0x2d44a880af1929 0x2403b818f01aa) (w 0x15243a6418f84ea 0x2b443ba8ac31356 0xf442ca88ab10e6 0x133c45483890062))) (q (q (w 0x281c2e284a50c56 0x22c445988af0bf2 0x3643a880f7031e 0x29461940098012) (w 0x217c43684a508f2 0x3de31680d980ee 0x2e7436a836d0d81 0x9ac2f486170a8e)) (q (w 0x12fc2418a6d10ca 0x26ac35487350ea6 0xa6c56889170dde 0x21843f78863107a) (w 0xc4434886d10ae 0x13340618353016e 0x218c13a84a50996 0x36403b80f70012))))))))) (q (q (q (q (q (q (q (q (w 0x36621680da8187 0x36e1d3839b136d 0x13f406a80af0819 0x9d4004862d0186) (w 0x3de14d873a8187 0xfbc1a8840f09f5 0x30c30484e101b2 0x63e31580c38012)) (q (w 0x18a44348787157d 0x129442f89170df6 0xc40c780c300ee 0x1f9c483858e80ef) (w 0x3e44a141b981aa 0x35405a81090286 0x23740b4885081f3 0x7ec0fb82150397))) (q (q (w 0x6e40d680f9009e 0xc431386810066 0x46c14c891c81f3 0x36c31480f88373) (w 0xe9c061827500ee 0x182406c84cf0736 0x2dc0c784e10012 0xc4138400995b2)) (q (w 0x2635e800880ef 0x1102061c0310d91 0xc427940d98062 0x3e601884ee81b7) (w 0x124a0c7c0310929 0xc424842678062 0x9c601884f084df 0x111213ac03109d9)))) (q (q (q (w 0xc4223429d8062 0xcfe018844285ef 0xf021a9c031092d 0xc41e143898062) (w 0xeb601883bc8737 0x23fa1dec0310789 0xc454243c18062 0xf160188a828787)) (q (w 0x2c421f7c031161d 0xc4540440d8062 0x11060188766885b 0x260a221c0310c4d) (w 0xc456844458062 0x11e6018893c888f 0xea23fc03115fd 0xc4371403b8062))) (q (q (w 0xb2e01882ca8923 0x1b1a249c031127d 0xc401944958062 0x125e01889208067) (w 0x2b0a25fc03116b5 0xc449244cb8062 0x133e0188960899b 0xbea270c0311225)) (q (w 0xc456342fb8062 0x13be018867e89db 0x304a278c03115ad 0xc435f44f38062) (w 0x13ee0188ada89ef 0x58a27ec0311449 0xc411041638062 0xefe01883be8443))))) (q (q (q (q (w 0xdc2280c0311351 0xc457e43718062 0x182601887768a7f 0x2af20c9c0310325) (w 0xc44d746278062 0x19fe01887428c8f 0x25d2355c03113c9 0xc45c346bd8062)) (q (w 0x1b1e0188c488d7f 0x2df2364c031189d 0xc403846e38062 0x9b6018826c80e3) (w 0x2b4a376c031124d 0xc45bf46f38062 0x1a6601886988e4b 0x2782046c0310119))) (q (q (w 0xc41d7472b8062 0xb6018802c875f 0x318a326c0310c99 0x81401940318062) (w 0x1d0602780550e77 0xa723a1c3211885 0x17c4532476795e6 0x81c019476b856e)) (q (w 0xdec26e88a08edb 0x16e40ee856689bb 0x11a436047778b76 0x25b406d446388c6) (w 0xa442cf803288d3 0x16e22cfcc3f0612 0x1bec39a8271072a 0x12a4138478787ae)))) (q (q (q (w 0x129452047ed8792 0x1ac44b580f89043 0x209e06e8c069047 0x23b2415c3d101b5) (w 0x66c2b3482f8c52 0xa4c16f8306906b 0x6bc0d986390292 0x7e40fb816102ce)) (q (w 0x1b72421c6b30d02 0x1f0444ec09b0142 0x9d246fc11b1143 0x23d622c847912d6) (w 0x1da247cc1050d51 0x26ac22348fb815a 0x2406172862691ff 0x247a20cc1050831))) (q (q (w 0x2554183886b05ba 0x1b72483c8f91122 0xcc02f894107ca 0xaa4483820b042a) (w 0x18ac31688ed11d2 0x1e7408687e30216 0x230c44e87c1022e 0x71451548df91be)) (q (w 0x24e41e88468920f 0x242610586c288d3 0x1f8a488c2f1187d 0x64454e49138246) (w 0x2f8a48bc30d0612 0x3945c9491b8c52 0x208616e88209243 0x150a269cbc309a5)))))) (q (q (q (q (q (w 0x178c52a49258306 0x16242d18b08924f 0x24a60af8a9e8b47 0xd4a496c3f300ed) (w 0x345f4493d87e6 0x252611e8868927f 0x255a4a7c299108d 0x255c55a455b8ab6)) (q (w 0x257e009801492bb 0x99a4b0c1051695 0xfcc17b426787e6 0x217c3fb87d692db) (w 0x25ce08b872a8fef 0x11fa4bac7470889 0x274c4a6497793a6 0x1c4a4a6c47f12c2))) (q (q (w 0x8544b047138966 0x137626e838892fb 0x110a4c1caf5088d 0x23fc520498595f2) (w 0x262e52c847e9313 0x11fa4c7c4ab01f1 0x41456e49918e52 0xf4428049a78b2a)) (q (w 0x26be04782589353 0x18da2e6c5cd0885 0x87c5d1463784c6 0x13f610f84fc936f) (w 0x9024e4c1991605 0x1b5c23c42418466 0x262e1bd898a939f 0x18924eac1c905a9)))) (q (q (q (w 0xbcc5b049df81be 0xfcc3e349e185ea 0x23fe47f86228f8f 0x1b024f2c10b0d85) (w 0x21324f4c45308ae 0x11ca4f5c8551436 0xf2c3604473939e 0x12e41dd49ed879e)) (q (w 0x824515818c93df 0x44417186c293e3 0x282e3b38478940f 0xb9447f4a0f8682) (w 0x286e2f184f091ff 0x14da512c77101b1 0x1be20b5c50d02d6 0x15f229bc0ad0166))) (q (q (w 0xa6c43649919322 0x141c03588bc944f 0x2ccc04a88c30022 0x17842528bc90a0a) (w 0x6b44d38a410aee 0xb6c40d82dd03c2 0x21404388bb05ae 0x11fc39488c10112)) (q (w 0x12ec45f84471356 0x26c3da40958c52 0x230c60e8a498532 0xb944d385e11666) (w 0x22fc22186971182 0x4b43da4a518c52 0x87c5e482990f26 0x42c1858a410612))))) (q (q (q (q (w 0x217c16b809505ba 0x21404388bf14a2 0x1acc31488c10112 0x25622389ab0886) (w 0x7dc096c10b0f09 0x110c10a867f0d02 0x2a1c16e81ad0066 0x21404382d705b6)) (q (w 0xca3c2c6291182 0x8543c98a418916 0xc244aa810b043e 0x18a446080851492) (w 0x217c22186b305ca 0x2b442347858f0a 0x29223c2c7851493 0x26b204ac785012a))) (q (q (w 0x1e1646282a911de 0x42c04d848b06dd 0x206c04a87850612 0x21c04282d705ba) (w 0x4c2477c4430d66 0x13cc11b861f072a 0x22f44df88c30bc6 0x16ac0198169041a)) (q (w 0x23bc317856b150e 0x26ac46280891006 0xa240c883ef088e 0xc1c05688470d2e) (w 0x1acc16e80950f0a 0x21c04282d70886 0x2b24221409590be 0x8de2f185ce8323)))) (q (q (q (w 0xb2a3c2c1ad097d 0x106c1ff48ef847a 0x17b2524c29d05ee 0xb9447f861f0852) (w 0x2dca528c1050ec6 0x23b240fc0e5103e 0x151c50b4a578c56 0x82c10a876c942f)) (q (w 0x296e112877c94b3 0x91e1238c9f0406 0x125a52ec62b10f1 0x29741e8845b0236) (w 0x93c4e58c1b028a 0x297c314888c94bf 0x22f252fc24f028a 0x116c3bf49cd939a))) (q (q (w 0xf0c608833e8eff 0x2912530c4451336 0x2cc52f4a63842a 0x25b61a0896c94bf) (w 0x2302532cbd51181 0x1e0236fc6df16a2 0x7142c44a6985e2 0x243e48788b294f7)) (q (w 0xe6a540c3d114c9 0xd7c41a4a8387aa 0x2c2c5ba4a858b6e 0x2232547c18316da) (w 0x116c14e4a9f8ab6 0x2ace4cd8444955b 0x50c0a3831f14fd 0x207e0f7881e956b))))))) (q (q (q (q (q (q (w 0xa3a55ec45901f1 0x5ec1598ac394be 0x2b1e2928c2a82f7 0x2e22564c215152d) (w 0x70c5ab446f88de 0xe761d3839c959b 0xd42568c0a518b1 0x57449f43518da6)) (q (w 0xb3609d82cc82bb 0x245a49fc51b1391 0xbfc07649178272 0x2362fc808c81db) (w 0x1af22d1c1c50b45 0x7b42d346bd8bf2 0x169e06b8bbe83db 0x254a4e4c4590185))) (q (q (w 0xf4c2704ad3932e 0xba6174859695ab 0x165e1a985cb0c95 0x13741cd8c4b112d) (w 0x125c4f78bf889bb 0x273e4e78c5095af 0x1eca56dc6d70711 0x36c138845b0956)) (q (w 0x2b86642885e95bb 0x2f32571c2991309 0x3f407f4ae58b52 0x3fe1e883ba81fb) (w 0x22a445f84bb1315 0x1ec20d83fc95cf 0x231447e89ba87fb 0x289c41e441b9182)))) (q (q (q (w 0x214414d88ea9377 0x2ba601688ea944f 0x31aa577c29b101d 0x204c49f4af585ca) (w 0x296e1148a5a9027 0x128a00cc2550031 0x164257cc49f164a 0xeb2563c587158e)) (q (w 0x1e4a57dc6fb137a 0x195632a87d70222 0x65257ec04f0779 0xf444344aff8142) (w 0x2140a385de9607 0x102c589849d14e6 0xe3418a8494961f 0x48455d438d875a))) (q (q (w 0x28ee51d86c2892b 0x3e406d83cd12b5 0xf40e882cc9623 0x3c20e8c2c50586) (w 0x21c12e40f186ba 0xb361cc89ea84bb 0x27ae4278a1911cd 0x189a50cc37b0711)) (q (w 0xa643d94b15836a 0x29261a18a48964b 0x22cc47185d111b9 0x16e22e8c8a311d2) (w 0x279c4574b39842a 0x225e45b88b1112e 0x189a4f3cae91189 0x2cee0658ae985c6))))) (q (q (q (q (w 0x2cf6462811d0f3d 0x16425a5c2a90f41 0x7145a8c321063a 0x30420e863496af) (w 0x15d220ec293052e 0x16ea1c5c38b0722 0x1ddc1b0836300d2 0xd8e287808a80d3)) (q (w 0x2ca63e18a091651 0x14fc354828312a9 0xb940da8105077e 0x1e8408a87b496b7) (w 0x2dd608687d696c3 0x2dee433850710c9 0x50a5bec459092d 0xd6c0508b7f8136))) (q (q (w 0x2e1e36b83bc9703 0x2a1a5c4cab305ed 0x248c23f4b8d92a2 0xf41a289fa971f) (w 0xd541fc83f10c96 0x141c26d83bd0716 0x25bc1bd8a191012 0x11e437a847f0e52)) (q (w 0x99414b8068868b 0x258432384970e6a 0x47401981051476 0x14ec308883280d3) (w 0xe5c1b3833887e3 0x101c1d1883a86cf 0xfe625583ba872f 0x4661e98119092d)))) (q (q (q (w 0x2a62308c9770b75 0x20ce46088bf139a 0x226a41dc2f10fb9 0x146445588d317e2) (w 0xdc4460489b8a3e 0x2240dd49fb90be 0x2025c9c25114fe 0x283460c40819636)) (q (w 0x2b43824b958c3e 0xeec2d888fe9747 0x2cc5d14ba789be 0x49c4cc87a09747) (w 0x57c1f287051282 0xcc3c0805f040e 0x1f841058215043e 0xb945d187cb0c52))) (q (q (w 0x210c221499989be 0x13c02f8033042a 0x28438280751282 0x42c08d865516c2) (w 0x1f3c3e287d91332 0x18a43f0862b0fae 0x2d824a0cba30f96 0x208a4ccc11b0136)) (q (w 0x22416e83091792 0x2c6468bf91286 0x1e8414c87d71332 0x2bc3158ba30f96) (w 0x208e4a087cd0136 0x9ce543827306f1 0x32b24ccc3d10fc1 0x1844984bad9046)))))) (q (q (q (q (q (w 0x1a25dac1850f9a 0x1f7c5da803300aa 0x1f143c0821f0a02 0x1a629487e10fae) (w 0x258414c80a10f41 0x2e8c41187050f96 0x2eee31487e1042a 0x2f4608d80a116c1)) (q (w 0x17452c85010fbd 0x2eec0198185176a 0x1f5c4cc806917a2 0x1f2c31487e10c56) (w 0x2e8c4a088230e0a 0x2506050870480d3 0xd043f487a11046 0x1f5c31487e107a2))) (q (q (w 0x1f745d687d30c56 0x85439d406980d2 0x26c38247e98416 0x46c5b0882397a2) (w 0x2eb657a89849333 0x1f5a5dac2870f95 0x54c52749999332 0x8544a68496949f)) (q (w 0x26142ff83c2929b 0x2eee58980028bff 0x2c2c10385c10a79 0x29e44ac4be1830a) (w 0x177a5f4c08b0822 0x182a5f8c089010e 0xebc4e48af51726 0x1c145e887d513ae)))) (q (q (q (w 0x1f5c22c843d17e2 0xebe03487e50c5a 0x254c1aa891712b5 0xb5c1f5823301b2) (w 0x11643e787d91792 0x38c03487e50fae 0xb743598697133a 0x2654270875d0ea6)) (q (w 0x1f2c30589c90c0e 0x2fc43828bd117de 0x1f9431687d708b2 0x182a1aac3af00d2) (w 0x2bd44ca8b4b014e 0x2fc43828bd106aa 0x1f9431687d708b2 0x29c5a5435580d2))) (q (q (w 0xcfa1d7c0690fca 0x1d7622c86a9133a 0x203c1d7c3af0c15 0x1f5c5e887cd0eba) (w 0x1f943168bf10e0a 0x17842eb83eb00d2 0xcec351475d86aa 0x3644fb815f0a5e)) (q (w 0x1a3c4ce890312a6 0x1f5c22c86a90d5a 0x1a8e03487e50c5a 0x27dc2978359127d) (w 0x2674481895301b2 0x1c1c37d86ff0d2e 0xc34177861901f2 0x1f2c30586a30612))))) (q (q (q (q (w 0x8cc1f5875d17de 0x17842f585d90bae 0x1f943e2845906aa 0x1f5c5e885ab00d2) (w 0xd563168bf10e0a 0x2bd45f7860b1769 0x14be0348bf10e0a 0x25ac3a9866901f1)) (q (w 0x1f9429786950d1e 0x182c31687d717a2 0x2fc43828af517de 0x2a4632452f80d2) (w 0x404589466980d2 0x14bc01f82448203 0xbb433487730c9a 0x5c2e287cf05ca))) (q (q (w 0x275c1f587d717a2 0x40420587d50c5a 0xc0348bf10e0a 0x2f444eb85ff06aa) (w 0x1c14080840b0faa 0x1f5c1aa800317e2 0x91603487e50c5a 0x2fc43828069075d)) (q (w 0xebe0148b2086ab 0x1e0403681e30099 0x42c105821f0fd2 0x8447c8309060e) (w 0xd545f88705004a 0x1f22010c2450fc2 0x87c10a878100ba 0x8447c830714b2)))) (q (q (q (w 0x9143f08bf10e0a 0x2fbc57a402186aa 0x845f8870500d2 0x1b607b8444809b) (w 0x62e58581850315 0x1f7c2ca89771739 0x1a43f28a591262 0x111407b815f00c2)) (q (w 0x2bd40c587dd0a8e 0x1a43f2804d0f96 0x9143f08bf10e0a 0x5a4036404d8042) (w 0x1c1457a8bef0f96 0x134019802117e2 0x1f9412287e10a8e 0xebc3ee402180d2))) (q (q (w 0x865f887050042 0x1361b981ab0ad1 0x1b622f809b0f41 0x1e0207bc085150d) (w 0x1f2410f87e900be 0x6ae0d68a630a02 0x17a421684230c39 0x1aa41838a9d0d82)) (q (w 0x1c12122c1050ec6 0x2d2c30580a7013a 0xdce03487e506ab 0x1cd42db85510489) (w 0xd746054245820a 0x110437685e90bd6 0x6ac1c582450b66 0x1f943e787c50fb2)))))))) (q (q (q (q (q (q (q (w 0x15dc082873500d2 0x2aac2ca847f0e52 0x1654082873506e6 0x8428280690fca) (w 0x16d436a89ec8357 0x1f3c3e287d90b6e 0xdce03487e50a8e 0xdcc3c186170861)) (q (w 0x2ec421283570bd6 0x1f943e787c50d7e 0x1d4c39a86a900d2 0x291c1d58355020a) (w 0x1f7c28787dd088a 0x141403487e50356 0x27c00141ab8042 0x1a43f2845916f2))) (q (q (w 0x6b42bd87de813f 0x126c16a83750b0a 0x275c30d82dd13ba 0x30c4ca8753094a) (w 0x8428287e50c0e 0x2e8c305862d0fae 0x17840d587e100d2 0x11645dd40218bb6)) (q (w 0x275c3b940c388a2 0x18b407187d70faa 0xfac06381ab0fc2 0x1a3c34383c286ab) (w 0x8cc539828717a2 0x18b43eb87e50fa2 0x1a45d1860b0f96 0x19ca1b9c1ab0fc2)))) (q (q (q (w 0xe2e375899d0d66 0x2bd416b83550041 0x1f4a010c37305ba 0x275c1c5840b067e) (w 0x17842ed83eb0c5a 0x182c3f28021132a 0x6ac3f080691746 0x1ac44b580f906e6)) (q (w 0x18b43eb80210612 0x1f840348ba30c16 0x18b44cc40218356 0x1c121aac1ab0fc2) (w 0x2de404f80030152 0x1f5c1aa802108b2 0x1f940d587e10c5a 0xb744a1402180d2))) (q (q (w 0x2c43058bad130a 0x27e03480b50e0a 0x1f9404f806d0fa5 0x117c3d0894100d2) (w 0x1a43f2809f0fa6 0x117c3fc800280db 0x1b403487e50f42 0x187a054c0a5013f)) (q (w 0x202a0d5c3070b5e 0xd5615182a70c02 0x1b0450d838f0b71 0xbb41818a9d0f06) (w 0xd5430285530356 0x2a43e9845d08aa 0x1aa439a87530ec6 0x18b42f287e1020a))))) (q (q (q (q (w 0x1f8c3e787c50fb2 0x1b403487e50042 0x2a441187d68153 0x1f92036c09f00da) (w 0x1b401087e3078a 0x860348ba30c16 0x1a65a589270f41 0x592036cc530b11)) (q (w 0x1c2204fc4430d2e 0x2a6a054c0b5015e 0xe6a0b2c189089a 0x17c5e24355809e) (w 0xe2e59588bc86e7 0x10c60a380610841 0x22fa24dc12b0915 0x1d3c528452f87c6))) (q (q (w 0x12fc36a85c70aa7 0x1ca42ca8b370aee 0x269c221864508fe 0x1b542a9457b85ca) (w 0x171c4d285b68aa7 0x2cdc2bb84bf0af6 0x191423f872913a6 0xb944d384290886)) (q (w 0x171e2ca88ff071e 0xe3c2e3835f15d9 0x255428085b7052e 0x110c359847f13a6) (w 0x23fc17289a70852 0x15cc1d645c78b2a 0xa741fd45738dae 0x174c54c848d00f6)))) (q (q (q (w 0x1b041ac83610ae6 0x11e457988d71126 0x111c3a2847f0e52 0x23fc17289a70852) (w 0xfee370886d0b2a 0xc8c33285070acd 0x11fc39485b307f6 0x16542a986d511fe)) (q (w 0x87440e821910da 0x27b4265432391ae 0x154c11e8a2d0646 0x20742e3857b0daa) (w 0x110c32288d71126 0x23fc17289a70852 0xc8e43688e70b2a 0xc8c1498235050d))) (q (q (w 0xc8e43684430d2e 0x6041fdc0ad0e11 0x25e40d6820b0406 0x15ce0af828a8acf) (w 0x1a5c42a820b0406 0x2794245457b8886 0x31c3cf8c7d0416 0x16ce4bc886d057e)) (q (w 0x1f9408e859d1189 0x1f0a2f2ca070d86 0x1c2436181170136 0x17962f285ff80c2) (w 0x16cc2f285670af5 0xb040638979035a 0xd2a15fc86d057e 0x7a60e2806d03d2)))))) (q (q (q (q (q (w 0x614160c0610411 0x159e03086dc8697 0xaa408d84691071 0xf24409457b88d6) (w 0x9ac0eb842906be 0x258421686ed092e 0x223c40c89850086 0x11ac154811b09c6)) (q (w 0x10e3e0857b0f82 0x15ee06e81231365 0x3fa2d9c62911d1 0x23b42d987c10236) (w 0x10c41740ff8086 0x274c30d882c8087 0x23a433f883908fe 0x1f0408d88390086))) (q (q (w 0xf34360404381fe 0x118c1e18497094e 0x3fe23c896b0fda 0xa9610782a512c1) (w 0x10c253c62d1185 0x17944be88e88bcb 0x230a2f2c8df1072 0xaa447680430c56)) (q (w 0x1812021c7c10bca 0x227402145e5927e 0x261432c80f08087 0x12e423c86f313de) (w 0x3de53980f681e3 0x180602188910dba 0x180430bc0611721 0x10d43ce46018086)))) (q (q (q (w 0x10c016811911d2 0x2d401488a51782 0x138c46f804300c2 0x122a30ec89d0f82) (w 0x22d43ce84ad1226 0x2f0449083c30232 0x1b7406f80af114a 0x227430087c10c3a)) (q (w 0x46627188df0086 0x214a300c61b0d85 0x227405687c115c6 0x2145e382dd11be) (w 0x1f0230ec8910dba 0xa6c1548853014e 0xf94105896114ae 0x46446188df0086))) (q (q (w 0xa6c14441198c3a 0xa22326c8530c3b 0x237c26f4659853e 0x203a332c11910d6) (w 0x214c04e87c10552 0x81c0af86dd0c3a 0x237c332820b07ca 0x110c34b81050d52)) (q (w 0x466021811910d6 0xe941ff868d0cd9 0xbc19f85e902e2 0x295419e83430512) (w 0x214c14f845f18a2 0x1f044528a830712 0x1e745fd8075015a 0x17c2b3889d015e))))) (q (q (q (q (w 0x2bcc34b8119009e 0x110c4b786510ea6 0x206423f810508f2 0x237c02181ef11a6) (w 0xf444f7402f91da 0xffe22f829c8233 0xfe22b3c48d0759 0x9a44c2465191be)) (q (w 0x19a636a8a9d134e 0xeec24b836112b6 0x29142658199111e 0x237c47281050e6a) (w 0x21aa336c81911a6 0x75c5ff814905ce 0x6642d7861f05ba 0x10c44888d31032))) (q (q (w 0x237c30085b88333 0x1c520ebc1050e6a 0x6642fd86191562 0x4143b186a903ae) (w 0x12dc33684970846 0x237c1dd888f1596 0x3054584419991a6 0x31844358513038a)) (q (w 0xa4c1308853188a 0x7bc44889850522 0x15ac223897b11be 0x76c0ebc6d50086) (w 0x6642da85bb0c36 0x2064565895b0cea 0x41439a88d3111e 0x22d42d588df0776)))) (q (q (q (w 0xea0ccc66d0ca2 0x19dc0eb42618d9a 0x16ec30d81db04c2 0x6641ab83610b6a) (w 0x1cd44698819096e 0x125c23f896f020a 0x15ac2d588df0776 0x16cc32888b50cda)) (q (w 0x2a7414d89848333 0x23b423588a083af 0x66646f84970332 0x82c27d80ab10a5) (w 0x1f0422c88a50332 0x23b446f849708d6 0x186c2dc85b284c3 0x66410582610d86))) (q (q (w 0x41439a88df0776 0x98602f80428333 0x2b2c36284610785 0x85c1ee83d90292) (w 0x41435480930d3a 0x6040c1808c8127 0x81c0af864d05cf 0x82c222863f04c2)) (q (w 0x23b4049879d0086 0x237c0cc86650c52 0x10e440c888f11a6 0x24e25380438332) (w 0x6660d3819d0a81 0x10c461862b005d 0x2402017c09311d2 0x208416c4043818e))))))) (q (q (q (q (w 0x15dc1ba81ad093e 0x269a049c5951532 0x1c4c01742618bc6 0x2c0461882c287b3) (w 0x10e611e86970c8a 0x50a253cb6f005d 0xe941d6454181a6 0x283c17b845709d6)) (q (w 0x11e457986d70682 0x142403c85d28b67 0x1ff432b866701a2 0x9bc1bb837d13d2) (w 0x115c22984e71012 0xe6a03cc3f3022a 0x9bc15580590686 0x115c275845309ce))) (q (q (w 0x180657d82748b6b 0x2d3430dc0590b65 0x193623c86d709d6 0xe922b3c56704e9) (w 0x1adc1de837b02d6 0xf2427487fd0cce 0x25ac4918567079a 0xfcc23c847f0dea)) (q (w 0x16ca0b5c34107da 0x122c06987a5002e 0x1ed45b087b70f46 0x5aa00bc10b06de) (w 0x5c3d384790dae 0x1ed43db87ad0f46 0x5c610416b9842 0x1e9c3268c20802f)))) (q (q (w 0x1edc3d1816b002e 0xc0c31340178f6a 0x15c0d980cf1086 0x12a41e4827482d7) (w 0x1c0c4a889be874b 0x5ac64280d5177e 0x1edc3d687a303de 0x10820b5c10b0f5e)) (q (w 0x34c3d2802916de 0x1e9c245805f01aa 0x10fc1d2877102d6 0x1e8c19d833d0686) (w 0xfd41f5810b0f6e 0x69c3f3005e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1753174),(4,133605495619799),(6,1026919682631073927),(8,1026919682631073939),(10,80274013601808),(11,67705454172538436455768088),(12,1099011914439549075),(15,1490998),(16,1277980),(22,62128917250080),(23,1982578),(24,1117019163707097185),(25,1425454),(26,435805674616520401644369838214),(29,100957481266341228285886534),(32,1040455773099180175),(33,10402357290),(34,85772108693537),(35,1876183),(36,837755302798901281),(38,136355549880457),(49,9664847919),(52,113644783112539811334512668),(53,1121523315976298665),(54,1080993118353334442),(55,1080947483117223969),(56,74962256289170577053909048),(59,50583642456090),(60,33801083548743314250322796545491770650160867319835),(62,9187573052624927580329),(64,554661820739554943553971159065),(65,954879131560116373),(69,133605830647955),(70,1035928528602734689),(72,133603750527158),(73,940943845724080294948726726754),(74,123155168100410),(75,65288783476248604570755208),(79,66527366144041),(84,16644759672),(95,1711543786435682336),(96,14315123789751940145186),(97,945830146903646297),(98,16242262243),(105,324041222601682926233271025436424269547546227746545688),(108,1540279456911474758),(109,1585320401054597152),(115,202317723697169),(117,1657386792460812385),(118,4237277715955412646778460564567175162835099682),(120,2028481140682278259793357674094618),(121,120410617757883),(122,231450956193830),(123,8670843515787281588358),(124,1585320401323098144),(125,465519862336850895076083253388),(126,66497783078335928956305556),(127,123314123386406113793802265),(128,9150679559528632696967),(130,413),(135,54408008319310178454085665),(137,702645114417979425),(140,62128916791325),(150,10335035407),(151,1053963273782263962),(152,277331515939561726010775109666),(153,1914089222441812010),(154,102816485294234),(155,9798991907),(160,106663836270726),(161,106664104706182),(162,106664641577094),(163,15234908294),(164,14905419600110310195234),(165,106663970488454),(166,106664238923910),(167,106664775794822),(174,8412526041763293757582),(177,62129588420650),(178,4929197530297747504654026863165574),(183,175933739196472),(184,10847144907794660253702),(185,1085494518957334697),(187,788223404620783751),(189,1121499123834757255),(190,102816485187731),(196,8523413684433464967302),(197,9150666051479267565703),(198,1035927981128999046),(199,1558296054712582170),(200,3691397158),(201,53332219985949),(202,1080993116205498502),(204,127006882013353),(207,101716571013289),(210,127008760971335),(212,74962256293718161173397638),(213,114859759302076631938990136),(220,4169401060403439853593),(221,8966135553199758000274),(222,10994736881380184383498),(227,102266259734699),(228,128654538801323),(229,8855473083357954695207),(230,128655344124075),(232,52174349017582079009859655311515041832),(235,123617129618051872816644128),(236,819754099772031030),(239,128654740144299),(244,1080993118353318063),(245,122407096840672632358789126),(246,130307833036989),(256,6494042137350181625991),(264,13577348635934796931113),(272,940939005888303287318314573850),(278,8892357563211104788625),(283,1666398390298886194),(288,1396214301983711287),(289,1053963273782263891),(290,20106865615957339651762860502519447586),(291,596756014607177867081553363110),(292,1121529913046130869),(297,1094498968963309715),(299,837769598330101906),(300,1089971177462849682),(301,6863017558368784269427),(302,133053390700723),(304,544998784414605372),(307,12765664863547799822362),(310,106394622693016218626695200),(311,1558296054712647754),(312,1585320401323032608),(313,8670811983992618975386),(314,1585320401323098192),(315,73450582456316567458594962),(316,12282175574),(317,981863890114265121),(326,842273747042099354),(334,188022394642502),(338,25841274978329),(341,247615514018863101733507317766),(343,747805852612901954708832616486),(346,109414243783225349371682914),(347,9003105606939157643476),(350,657604719426265103),(351,9150639005135377096731),(352,96218677297287),(356,4169211886128809115673),(357,32438948806682),(358,7626800098753644282063944331755574),(371,824254950284402785),(372,1711431637256331309),(379,188022327492678),(380,12685099164),(381,53330005327897),(391,1040428282691068039),(401,9150639005135377670199),(402,18777373921608059924081185396179214370),(415,188022394642514),(418,2332742054721878788405403396096014),(419,9187505488733838868674),(421,127005338452103),(423,117661167575174),(424,1035946675981140168),(425,1558295504352788506),(426,183628039061574),(429,132502896590993),(433,1094503917570711699),(434,127008761364646),(435,73450914551760238665105602),(436,1094502817254269082),(437,1094495120404390089),(438,202317723664461),(439,123155504037921),(440,62126366777376),(441,968380584257790086),(444,1058449279075868826),(448,16617317571325240029249762260622311458),(450,14631403723),(451,1044962121572802695),(452,183623811153934),(453,8486511163792654278743),(454,6774587281134563412350251209130054),(457,1040455773099319471),(459,68916852351314832554958995),(460,9150548930945954291766),(461,183623811121166),(462,1090001416650145997),(463,8523377663334973759667),(464,8560329705972183711912),(465,8412710713539151020189),(466,1585320401255989325),(468,1080983763846643793),(469,13208413754460270772294),(470,183623811153990),(471,15503999111),(472,347),(474,891425031574052344718489354278),(475,1441214007125409839),(477,53332488618016),(478,183623408467982),(479,481918149437308975),(480,3221487645),(481,53332488683552),(482,66528171720760),(492,62678270173213),(496,120960976576539),(497,58830046847002),(498,11812593799),(503,3758546994),(504,1080990919330308294),(508,53332421509152),(509,136351723864184),(510,282280555386464868729455443995),(511,1540297598853234713),(513,981870490875019297),(518,66524144877593),(521,981902380739747986),(522,1089988771796639890),(523,1080993118353596618),(524,4026990640),(525,931005871798895180185370263648),(526,7870322672225898957079418149060642),(528,1053944579131490446),(531,103366643630227),(533,120960977551507),(534,66528238829624),(535,133605831123122),(536,8634098645877810053266),(537,1053965468308422689),(538,1085463728604979342),(540,1072109273214080734491128037431),(544,544999334170427496),(545,432),(546,420),(547,416),(548,981870487184031777),(561,123314123386405014953541657),(562,1441214007192518703),(564,4169401058204483706912),(566,14429995187),(567,1013429227600052344),(568,8670987640872774353070),(569,481941791085092944),(570,16107888752),(572,428),(573,1121523315976511686),(574,96768768655505),(575,424),(576,1121529911972421813),(577,63144820470472317848695823777978089506),(578,1117015867454570701),(581,96218006110353),(584,4464634531228745654297),(585,1504258905759424519),(586,120407060586638),(587,53332220182560),(589,123706803437713),(592,990912328638873675),(595,1058472919313989746),(605,1080992568462647392),(607,3959832618),(609,8486322008206566809616),(612,1121523315976626377),(613,62129588469840),(614,517972787932479526),(615,63779392733266),(616,73450656103665879947215002),(617,1040455770481959054),(618,1896072071730356271),(619,63778184716348),(620,106394622413788640529014816),(621,1558304301117038618),(622,100953940049995807582715918),(623,3959816224),(624,36574286124865180886564896),(630,544999334170386520),(631,2951812344557387202574),(632,7785513052),(633,66528171753532),(634,15369773168),(635,32989308665882),(636,1121523314097250473),(637,66524144861216),(638,7584178193),(640,62129588273200),(644,194620672491619),(645,194621209362531),(646,194621209395299),(648,68613440138143526198296711),(649,16242229475),(650,1728679),(661,96218006036507),(663,8634085085595334041626),(666,13208337187767973240879),(667,16107626608),(671,26391433527334),(672,873792346491412614),(678,1585333595798052896),(681,2434171436923296868801944423374882),(682,13282160193960348811304),(683,13282196222757367775272),(684,950361788171845811),(685,136905372786883),(692,1117024664621220008),(694,52174511276858908223245567086349860904),(695,1008886589872676889),(697,170435509936178),(700,1040455773166362759),(701,8080547705979137138833),(715,7343088965789655503639749220188186),(718,123705595478158),(719,96722588838731328396951584),(720,1085496717980950733),(721,8670987630975357657242),(722,1585320400987529296),(723,120407261945991),(724,131957301805228),(726,1585329197751689248),(730,3858483553205321743647857912500831886233575442),(735,129207784317098),(739,19940712114008344720112716849116217378),(740,14020043460559512240179),(742,3758546982),(744,7505090788874315469965556129333298),(754,511804786775564539324151757568452537450530),(758,13724918087124272185396),(759,1121529913046376658),(763,1008924523829968929),(766,940945655496914586780666634288),(767,74959857820613528613421073),(768,3579082729849252036678),(769,463901001343385614),(772,463901001410535438),(773,1116992773615460380),(775,1058470170803519662),(776,62129386946608),(779,129205167054983),(781,2089335806503787954636727718780943),(782,170432422928422),(786,873795096478564498),(787,32989308600346),(792,14351864145614343323654),(793,1117012562409168989),(794,14315123789751604543522),(795,2312442301262406305528384630046738),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,3449143),(800,123707608768654),(801,2810167),(802,3547451),(803,544997681010171936),(804,124806650757288),(805,1630361895557619754),(807,842273196279382070),(809,1058470171877400746),(810,123155772473377),(811,3350811),(812,1396182408629633049),(814,3318049),(815,14499591230488700059682),(816,14647165183078376472610),(817,14794739135668052885538),(819,3187043),(820,1012669108237898796818969673760),(821,3186983),(823,12322934004627232448586),(824,3186987),(827,3350827),(828,6973639401789924311054),(830,11807033199947459985440),(831,62126433886240),(832,3547439),(833,2271877479334687806636249575604240),(834,12987588775371487281240),(836,963869287847886934),(837,106394622792077815088644128),(839,3383607),(840,2548015),(843,3547447),(844,22952984643),(845,3350841),(847,16644964449),(848,13208332681419566800943),(850,1540284404713799705),(851,9798991939),(853,517946946456313882),(857,3547457),(858,3252585),(860,1121523865060548665),(861,8412701696994047139994),(862,8929305122037949988920),(863,544997684231733304),(864,15052993570294320398402),(865,4026925088),(866,14942313105852063088706),(867,74962330049164858022953020),(868,12618608894186114187351),(869,9798991973),(871,126453636186214),(872,1053921485226065969),(873,14497276099),(874,15089945614031377539106),(875,3514703),(877,15369691160),(879,131956428898385),(881,1504255606821888014),(882,614085967264501865862003212471),(883,13208413748962376736809),(884,36271648796553706417479720),(886,66527433523256),(887,3416411),(888,517970588104065111),(889,53332219789341),(890,3514715),(891,1044962122311065775),(892,131951194325104),(894,1058470171877269679),(897,73450877491616362158833798),(898,85771705958428),(900,136349240836216),(903,1094478076094660755),(904,8929282601847367581901),(906,297140974714950986839901093940),(907,842269349196734606),(909,136351656902713),(911,128652659441770),(914,8855139800491848597592),(915,3416427),(916,3481963),(917,30789479956497),(918,824254950418817166),(919,1094504467595583690),(920,63140682836628136580608174587552268354),(921,15369126022),(923,1666398390298755122),(925,96768432914478),(926,4868347803239040374848102160785440),(927,127006881923177),(928,96768431890447),(929,16376553667),(930,3416435),(931,3449203),(932,1026919682631098536),(934,63140763971218915807341201539184787522),(936,15705358563),(938,1558298803491651610),(939,614054529363309102598229131288),(940,1049465169229701254),(941,1080993118353195051),(943,122408203798455938494070850),(944,1761463),(946,53332421574688),(947,235851150450758),(948,1116999372497895558),(949,5050921699085469258634026959601832),(950,96768164479022),(951,1116992773347049504),(952,2028466291749516060052333485178886),(954,62128917282904),(955,500915584819723041118006952914951292125218),(956,208914994659387),(957,8929215044004330766538),(958,1026919683100868776),(959,5608458770086332391440),(961,279807395206457740615961870370),(962,11476099122),(963,15200626076826045120544),(967,1040455772226789511),(970,810742502202146832),(973,684627416702001181),(978,83572682702872),(995,12765664871794137030682),(1011,1094477525197996179),(1012,93468018745393),(1013,8966198612941531087050),(1014,1585320401255899168),(1016,102264380375098),(1019,96722330548270654896406560),(1020,118207970213921),(1021,15369650290),(1024,119856566419546),(1026,123155101302880),(1028,58830046847058),(1029,284383374390356128959444418741978210379772631227629602),(1031,175925820325920),(1035,963870386017157263),(1037,1053945129088696474),(1039,1053962721878499375),(1043,68916852234211894783967389),(1044,1116992772810154000),(1045,1585329197751664672),(1046,1657386792527863855),(1048,1094495670428213395),(1049,896341132625904374340834295882),(1050,297137347494716231541116469282),(1051,14429683745),(1053,126454307012669),(1057,71946493676244855658828510660783128590),(1060,1121529913046163637),(1069,8265105217604838694970),(1099,7261716727097430492021553269448794),(1101,1666464917665529957),(1107,981863890114289680),(1130,131951865233469),(1143,517946396431958042),(1144,175925820260384),(1145,1504264404458881094),(1146,544988887400505424),(1147,8929070911221921120426),(1149,136352462463110),(1150,9150621011627119288416),(1151,7248511035),(1153,3449209),(1154,36574286196933771651383344),(1155,1058448728514699406),(1156,11878760480),(1157,1094503917638443206),(1158,3383599),(1159,4868318081494279149040043335278624),(1160,1441214006319906845),(1162,12323339334091656667223),(1164,69823804902845404135489591),(1165,1121525514999529642),(1166,4169401060403506962464),(1167,1013416581404254365),(1169,3481959),(1170,1040455772025577647),(1171,13872496542212252172313),(1172,788223402808057895),(1173,74962256293719262832951494),(1174,517964540790104090),(1175,1099011915513651410),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,34156102367665457033764878),(1179,1094478076094898346),(1180,1441214006924009504),(1181,8855419025868775497821),(1182,12765664862997775466522),(1183,277330306866150144393750085666),(1185,12617998483),(1186,133603280773267),(1187,15839617219),(1188,8855274888140710928435),(1189,206716307021912),(1190,4464621025927287398432),(1191,1008906378532036633),(1192,1094481374629748870),(1193,1396182408629731366),(1194,175925820325936),(1195,15571148995),(1196,1117026313418997970),(1197,15052993577442286829634),(1198,1044962122311319752),(1199,107212048482320),(1200,3758489632),(1201,11806997156850347401248),(1202,117657543163990),(1203,100065357119542),(1204,96218677100583),(1205,3514721),(1206,1540294301392265303),(1207,3481935),(1208,247617327739620402908436430882),(1209,30789479899153),(1210,371),(1213,3416379),(1214,62126165450784),(1215,837755852756664378),(1216,594245071879327059109264850984),(1217,63779392602162),(1218,4026990624),(1219,3481903),(1220,62129588371516),(1221,59380809293866),(1222,7822338331541016559750),(1223,1585320401255989280),(1224,58830449360938),(1225,8523413682784197525638),(1227,2629943),(1229,3449175),(1230,3383639),(1231,3088727),(1232,1062978719843696715),(1233,127006680727726),(1235,63779258589244),(1236,62129588412464),(1237,3416445),(1238,1117015865104793657),(1239,1089987120515678387),(1240,16309330098),(1241,873801694353555610),(1242,102814740168794),(1243,1657386792460754961),(1244,1094504467595583658),(1245,1116994974383554617),(1246,3383631),(1247,1094503917571162290),(1248,1085494517078286505),(1249,1950085030084952078),(1250,128653330300989),(1251,15503745190),(1252,36574286124867380379582496),(1253,1499222),(1254,8634112177563386011744),(1255,508963388580306958),(1256,522468138336845856),(1257,3481969),(1258,8633923006042299809964),(1259,123159933321309),(1260,129206173802669),(1261,131957301846188),(1263,7158178970498392998043),(1264,68915745429563624255717533),(1265,120410080493651),(1267,9150666047623862616096),(1268,123314123386405015691821122),(1269,96723216208173269390852128),(1272,8486322025257252274310),(1273,103366643761203),(1274,93698687838145130294239270),(1275,13872496536165609562167),(1276,9150404814659709632569),(1277,8855446063958139985952),(1278,2028404386284037923462673126735878),(1279,1094503917571096749),(1280,14020070494803673833564),(1281,11142315338119445266446),(1282,1117021357562339383),(1284,136349642858551),(1285,5906292806),(1286,1441218408795824169),(1287,6912933975),(1288,120960977617083),(1289,1396172513092231215),(1290,13208332681418425950255),(1291,36574175471412439178207279),(1292,1504261105521393678),(1293,66528171884636),(1294,111829881506892948957519927),(1295,1053962166686457949),(1296,136352528539703),(1297,13651108582383788974135),(1298,465522895143708307142464802077541291606022),(1299,1117024661197946937),(1300,842269349196808334),(1301,96218677321870),(1302,11585073225236054728730),(1303,15034146912),(1304,986403780672307293),(1305,14698438810),(1306,129207784521837),(1307,170436315242534),(1308,986390583378493498),(1309,1080959577744703520),(1310,131951059410991),(1311,170435509944375),(1312,87971266175022),(1313,1094495120404332698),(1314,1657386792460615728),(1315,3449191),(1316,103375628089504463476375559),(1317,247724370334842905),(1318,931042135182631542382517485616),(1319,131953543487632),(1321,2150183023526277184971203076702218),(1322,13872496542762007986201),(1324,91268995489841),(1325,8892357563211104788655),(1326,16711704672),(1327,136901748514995),(1328,8080367511959618904096),(1329,1657386792460615727),(1330,8855446079355061403737),(1331,1094477526070542490),(1332,85771571142672),(1333,130306826453197),(1334,931005871798895159290219675704),(1335,9150639005135377129515),(1336,123705394077838),(1337,13020586118),(1338,73450656238788712510881960),(1339,2028456387322249135360833805762570),(1340,1094498968963555482),(1341,1062978719843836079),(1342,1013430326775750810),(1343,1094498968359362743),(1344,72543814282076662012780625),(1346,500915584819737903047902408737638804979746),(1347,1058448728716075162),(1348,1044962122311065779),(1349,53332421525578),(1350,127007620407462),(1351,69823804974938738677637293),(1352,175925618802717),(1353,120409141239986),(1354,8670992143371883397274),(1355,8855491099955487432747),(1356,1630365194696540234),(1357,8966135548799832473746),(1358,1842027227269890082),(1359,136904701403248),(1360,1094498968963571890),(1361,1094503917571096746),(1362,1859767),(1363,1693419987324829721),(1364,1080947480969617441),(1366,1540284404713701401),(1367,1099011914909311159),(1369,343),(1370,8965959893569951121542),(1371,13577312604388663763017),(1372,1080990361923018823),(1373,120407261945998),(1374,12987052816778924843040),(1375,1585329197751697440),(1376,9150422813660022513722),(1377,1121499123901980838),(1378,1657386792527921249),(1379,1058470170803470504),(1380,8855491099951259574315),(1381,14942313113000029519938),(1382,1085496717980688557),(1383,873794544776364166),(1384,1253462),(1385,1445722004530806822),(1386,36574286124865179275755537),(1387,7895909108658951815200),(1388,14631493722),(1389,235850613473294),(1390,106393515591103980252037152),(1391,8966176093294126874824),(1392,1008908581313396769),(1393,32989040082969),(1394,8855495625552462184620),(1395,8855491120853322301482),(1396,32438411829274),(1397,14429650968),(1399,1441218405171912736),(1400,129204025663563),(1401,3514711),(1402,12483526717),(1403,1116978477548707933),(1404,8929210537655118545042),(1406,183628039012422),(1407,1080993116205555858),(1408,11437499272096421175334),(1409,1080966171660525626),(1410,8855495625552529277082),(1411,8486331036855090659496),(1412,8855495625550381531290),(1414,10335928353),(1415,8966108532151884112066),(1416,123323420558933362301485088),(1418,481918149437284378),(1419,1693419988063158328),(1420,1666430276538884178),(1421,1008923974476701785),(1422,8966135536155247419546),(1423,127008761258150),(1425,1080949679992873053),(1426,981868287690743863),(1427,1026919682631073959),(1428,96723215838844014482128951),(1430,136355885252797),(1431,1540294300586934359),(1432,8486511180284925698087),(1433,16376553619),(1434,8966203116541158547657),(1435,1414162722278776874),(1436,1657386792527724591),(1437,50031738830877),(1438,1117015862554853409),(1439,74962366992199753001500882),(1440,188022394642439),(1441,1089975025887764626),(1442,916150591401302634678472015922),(1443,129207784546474),(1444,8929066404872709161106),(1446,1504258906229702670),(1447,8855139800492855271457),(1448,15772180650),(1449,123155772080189),(1450,1058469622188712090),(1451,129205704024239),(1452,1504264404458881038),(1453,481917599413043247),(1454,9150675030637351862389),(1455,120409074057386),(1456,1008892088638775320),(1457,702641815212007457),(1458,13355960682153648021546),(1459,103915594293383),(1460,873797845257437327),(1461,8892204438074592379026),(1462,1040455773099180166),(1464,1094503917638443174),(1465,128657559011482),(1466,1008892084880678937),(1467,1008891537675518010),(1469,8634112156672665083962),(1470,544988887064903712),(1471,106664104763526),(1472,1085474174569488529),(1473,96217066496016),(1474,986406528444915883),(1475,235850210787342),(1476,5839142982),(1477,119857237205085),(1478,73450914385104509645045894),(1479,359),(1481,8966135553199758074039),(1482,34714856862287804649764918347452339216382394007586),(1483,1040455770549117063),(1484,792729753027223687),(1485,1085496717980590253),(1487,2434178864865948503441732438204450),(1488,58829979648014),(1490,990912328639144093),(1491,508960090381312032),(1492,13020618923),(1493,8043744303020015943879),(1495,9150548933144977547322),(1496,13872496542763753201720),(1497,9150269687976640061527),(1499,1117015863091470423),(1500,15705268371),(1502,1117015867252736089),(1503,10738679943),(1505,128104850071694),(1509,1080963972637270070),(1510,1062978719844090060),(1511,1117026313418735794),(1513,120410617364573),(1514,8855401009271242760281),(1515,14631444683),(1516,9150666051479267508390),(1517,13208413754460270682150),(1518,8707921672960638042284),(1519,873799495061987474),(1520,1085494518957334663),(1521,1080993118353195178),(1522,8486466127797655748697),(1523,9150639029324163661929),(1524,1117026313419055251),(1525,1116991675178483832),(1526,7896044216647773003834),(1530,136355684065397),(1531,8412557571359201657000),(1534,1090003059340124272),(1535,8670843516337842946223),(1536,1099011914909573335),(1538,1711429987989159965),(1542,12618117945200271351833),(1543,1761304),(1546,66195846802871445708161179),(1547,1612345298024849446),(1548,511804786775567017320404041085301027045410),(1549,1499160),(1550,1396179110363332663),(1554,12282167320),(1555,8929278094399113478290),(1556,1053941280395296874),(1558,1008926170479853643),(1561,67706708771828323725033504),(1562,8265123215512351850589),(1563,1008905284121591904),(1564,5756041755716806778913),(1565,1035926881885814886),(1566,9150620988537844391975),(1567,1441214007192444960),(1568,1396148323769171987),(1571,118210520506521),(1574,16644989123),(1578,1950125162796302374),(1579,8634040080387332194393),(1581,1558330690402746459),(1582,873801144329461894),(1583,71032730672954528108855430),(1586,9150593952648576835612),(1588,74961665921321318558793817),(1590,9150666047630171045977),(1591,9150593984536695742522),(1592,1441218407722090521),(1594,1094498968963342483),(1595,873801694353555613),(1597,12322934004627232448526),(1599,684627416702722105),(1600,1360149213027319846),(1601,788210208736026657),(1602,837753100084658209),(1605,7158183480145871061126),(1606,102814740168732),(1608,1116995522328051832),(1609,1117026311270973574),(1611,837748702038335546),(1615,1085468127255675049),(1620,986394983640031392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576997 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef42748037031d 0x28920b5c37d075a 0xf341e484eb1682 0x178427843f5875a) (w 0x1ef4397892f0b26 0xfd41ba837b091a 0x2bcc37a80d302d6 0x41423c86fb0dae)) (q (w 0x1edc3d187a90886 0xfac1b787b516c2 0xfcc01780170f76 0xcfa00bcaeb0f62) (w 0x1b5c57986f50b6a 0x16c3d2847900ea 0x1e8c57581090f62 0x42c24587a70f6e))) (q (q (w 0x2bac19f87b081a7 0x11e403b8af309ce 0x309400b80d3018e 0xb0a00bc36f0f6a) (w 0x34e11e8b0103e2 0xbc4df8a0f0f75 0x1f0c5db8a09078a 0x210c16d8c8482d7)) (q (w 0x2d6427786d9035a 0x18a43df83d1042a 0x2ee4251837502d6 0x1e9453980750112) (w 0x1e8c55d85a7009e 0x1ea43d787b70f5a 0x1ecc06b848b0f4e 0x42c61287b1002e)))) (q (q (q (w 0x2bac1b787b516c2 0xfd6550802e82d7 0x8f447783e11305 0x10fe1b38b0e87c3) (w 0xfcc3d9845f116d 0x243a246c29d05ee 0xba254c8c11276 0x15942e144ef8bbe)) (q (w 0x159e4fe82c28acb 0xfac28285cb09dd 0xd4623b83508b67 0x15f22dac31f064e) (w 0x22da0dbc1b706fe 0x2faa1bfc8e71742 0x25440308b671456 0x225416d813505b2))) (q (q (w 0x15f40598b428afb 0x29ca2bec2d90016 0x133a2bec57d112a 0x1ca42ba88090c2a) (w 0xb6a2bac37b08fe 0x172e0e2857d8afa 0x172c2efc0611921 0xfee03083fa8c2b)) (q (w 0x141c475817311c1 0x22dc1bf864b07aa 0x23c125874916e6 0x31423f872905ae) (w 0x239c46c870f005e 0x2ca2326c1bf035a 0x1aa431688c50136 0x17fc10f88eb020a))))) (q (q (q (q (w 0x177c027864d05ba 0x1e7c03087090c2a 0xfee1fd885500be 0x17fe5b9808f16bd) (w 0xf4c475862d1189 0xfec2ff837f07aa 0x1c2430a85df009e 0xdfe02f879f00c2)) (q (w 0x1c3a1fdc7e7005d 0x22c2ec842f165a 0x1d8c2e4408b84aa 0x10be08284f700ee) (w 0xf3c2dd83050dd9 0xf3e08287350aa2 0xa8c15387830bf9 0x2acc06c4551860e))) (q (q (w 0x1b0436a85508b93 0x60008a488aa3 0x177e43389a910d1 0x133a2ffcbe711c5) (w 0x19361f986158bc6 0x1946258859909e1 0x24ba332c2f30c91 0x7422f9cb3f0be6)) (q (w 0x19b60cb823d0526 0xba339c0550985 0x102c01746759372 0x936126802e8817) (w 0xba2f8c5f1005d 0x175c01745d98bb2 0x176e2ed802e8baf 0xba2eec5dd005d)))) (q (q (q (w 0x2544017450f8a1e 0x3162e280c48d0f 0x9622eac5d5005d 0x101401742598b8a) (w 0x1026204802e880b 0xba20ac5c50829 0x103c01744118822 0x946128802e881f)) (q (w 0xba12ac255005d 0x290c017468d928a 0x144e2e285128d3b 0xba351ca7f005d) (w 0x256401746b794f2 0x1b7659f802e8db3 0xba383cb35005d 0x17143bd47139216))) (q (q (w 0xade15b802e8e5f 0xba3a7c831005d 0x1fac017427784ee 0x1dce424802e8ebb) (w 0xba387c70f005d 0x2b7c017477b979e 0x1e86600802e8f3b 0x2ff23d3c5c517e9)) (q (w 0x17145ae47b18b8a 0x1f06557802e8f6f 0xba3e2c937005d 0x120401747c9989a) (w 0x1f2e54d802e8903 0xba3e9cb1d005d 0xdac017436986d2 0x1f6663a802e86d7)))))) (q (q (q (q (q (w 0xba3efcb33005d 0x6ec01742498492 0x1f8e551802e8377 0xba03ec07d005d) (w 0x171435e47e793fe 0x1b1e2e286c68d7b 0x2d123f5c92f005d 0x171438847fd8b8a)) (q (w 0x94e129802e8e23 0xba1cec5c50739 0x2401748139926 0x1346268802e8013) (w 0xba048c091005d 0x299c01747038e06 0x20862e28c269033 0x23da411ca75005d))) (q (q (w 0x1dac017482f8b8a 0x1d0e3a1802e8ed7 0xba418cb71005d 0x17145a44839956a) (w 0x214e4d8802e9093 0x2be22f7c5ef005d 0x17142e8486b8b8a 0x9762e2825c8ba3)) (q (w 0xba447cb0f005d 0xd8c01740198032 0xd9e1b3802e86c7 0xba448c5c51135) (w 0x2e34017416582ca 0x17162e289ae9137 0xba080c101005d 0x2fa4017489d9726)))) (q (q (q (w 0x10fe21f802e9143 0xba045c08b005d 0x754499402f8be6 0x1b1439081490aae) (w 0x2ce42dd839506c2 0x224c40e89d3130e 0x26120eac21511ae 0xdec2cb439585ca)) (q (w 0x1c3c0a182d88b2f 0x229661688328be7 0xbf21f1c4b307c5 0x2d40a6814f01aa) (w 0x50c0a282d501be 0xfc245ac0b501be 0x27c44ab86d30b82 0x37c0a38107040a))) (q (q (w 0x2dc45a831b016a 0x303c14c83ee87e3 0x1bd439485968b83 0xa6423c847f07de) (w 0x6b416884ef181e 0x1c7c4da80c707e2 0xc7c0a380e30dfa 0x37c05b864f116a)) (q (w 0x28fc2a143f1816a 0x141c60786cf0532 0x6b40a189910636 0xa041f8837b1092) (w 0x2d4222863f028e 0x20045c288488b2f 0xa041f880b50b2e 0x193e2058b728b2f))))) (q (q (q (q (w 0x50a2e0c2330b81 0x170416d84ef063e 0x2d40a383f10b2e 0x2d5c424889a8b2f) (w 0x2d42cb871f038a 0x184a1f8c28107e2 0x2bc1f8459788a2 0x170605b896687e3)) (q (w 0xfc605a83f1015e 0x12cc1758221058d 0x43401042218196 0x114448c846e858f) (w 0xdcc18d83290da6 0x45c08d8015100a 0x2d460781470532 0x8f41f742eb815e))) (q (q (w 0x11fc28381328653 0x22a422c88b68267 0x11be62a844286e7 0xc9245aca850b71) (w 0x46c00b432587b6 0x217a461cc37002f 0xca2469c869005a 0x237e3df88510532)) (q (w 0x2cba472c1290e35 0x89c23e48e99566 0xa444b0447d82f2 0x189c0d687e891db) (w 0x7a247bc2e509be 0x141415a48f98a1e 0xad602e818b030a 0x217a15fc2bf0585)))) (q (q (q (w 0x1eba480c7cd022a 0x1aaa485c7d1021a 0x116435f42e385c6 0x244e18180d2921f) (w 0x245e0b5811b16e9 0x24663cf81110fc9 0x9de13b808707e9 0xa12490c3d3092d)) (q (w 0x23bc18081ad12d2 0x25ec222863f145a 0x2012497c23d088e 0x2b9a49bc0611906) (w 0x275c36f86550776 0x12a65ea84a89283 0x2516198852312b9 0x25461dd8a810785))) (q (q (w 0x23a445b829f0789 0x23a647487b292b3 0x24b43a386ef00f1 0x1dd41fc8445088e) (w 0x10e203cc4ab07a2 0x41422186a902de 0x28844b3416f85ca 0x6145b54439829e)) (q (w 0x36005800f001a 0x2db2377c9310189 0x14844a24775828e 0x217c5f688d292d3) (w 0x1dfe3bf879292ef 0x211c3c982990e55 0x25da4bcc36f0f6a 0x2544573497795c2))))))) (q (q (q (q (q (q (w 0x18cc462495193ae 0x24f41bd871e8c67 0x265606380df136a 0xa6c18443b18762) (w 0x178c1f989829333 0x26961d888211002 0x271c06280f7028d 0x269207bc06116da)) (q (w 0xec416982330496 0x26be5ab8bfe934b 0x50438f84fd153d 0xb4c1bf824b1706) (w 0x1844d783b1134a 0x92e00181fd03fe 0xb4e5ab89df04e5 0x278416983b10269))) (q (q (w 0xc4b48b270496 0x3dc0bc81ff03fa 0x26c21c40f780c2 0x42c4c281fd8e36) (w 0x8140c282cf0212 0x10e20ffc2dd040e 0x106438d809b0142 0x2b3c5ab83b08497)) (q (w 0xb3e06f82cf0696 0xb740ff820b0495 0x57404087b883ff 0x81a040c7b717d6) (w 0x48404081791212 0x42c0ff82fd0c82 0xc16e82cf0212 0x2f0c062853c8103)))) (q (q (q (w 0x5720ffc90702f2 0x7fe0ff8649128a 0x7f41d88b0d1309 0x92c1058207030a) (w 0x250c1a581408497 0xb4e0e28b571262 0xb4c001824b03fd 0x17344b341ff8102)) (q (w 0x6140fe894302be 0x201422c83c483fb 0x26c05087090872 0x10e60d28a0a8497) (w 0x314001824b177a 0x694246424b85a6 0xe641f782331526 0x11144cd871b0872))) (q (q (w 0xec408441a58006 0x92c0d280a10252 0x7f416980c50006 0x1f6c3208c68834b) (w 0x57414d82f1078a 0x69426981d917d6 0x20416980c503fe 0x3141b2408181ee)) (q (w 0xb5c51b8966834b 0x25420ecc15f1286 0x18ac1798941024e 0x18fc09a81d9035a) (w 0x42c00183b1088a 0x14540848b730c52 0x5740d281850762 0x25a400180c500d6))))) (q (q (q (q (w 0x2c9c1678134834b 0x714498890705a6 0xc0408969034a 0x1bbc1c941a581ee) (w 0xcc07b81a50306 0x2f3423988cc81ef 0x22b429283350a42 0x117414a880a834b)) (q (w 0x145c2768bb108aa 0x240c2a3887d100e 0x11fc4e984471356 0x4ca04fc445013e) (w 0x245456341338b2a 0x26c2d3898c83b3 0x141c1f9857483fb 0x1bdc46686891876))) (q (q (w 0x5540ad8a7b07e2 0x22b4292852302b2 0x7fe29085270f82 0x14942908ba90b11) (w 0xb74130424b9102 0x8cc12588cd13aa 0x23643db88d11306 0x1a241f9862b0c5a)) (q (w 0x148429387c1115a 0x56c0ac815503fe 0x148415b41ff816e 0x2e52125c3370a4e) (w 0x26ac35484af0472 0x41427989831206 0x21f44038445088e 0x18b43db88d107e6)))) (q (q (q (w 0x1a2431588d90496 0x7fc43182e5115a 0x7fe0ac815b02aa 0x84c2e183e90f29) (w 0x5640aa815b0416 0x7fa14ac5250a46 0xa5446841ff816e 0x18ac4fc4295842a)) (q (w 0xb3e0ac815502b6 0x212c2218697183a 0x2844c642d383fe 0xcc449387b90136) (w 0xb3c4408337066a 0x18ac46c84451206 0x564344824b03fe 0x218a125c15502b6))) (q (q (w 0x8c4c642d385a6 0x2bc05287f90c82 0xfc4019829509f6 0xcdc19a833105a6) (w 0x18ac46c884b1102 0x214a0ffc24b03fe 0x7fc125888108da 0xa6c1ca886283ff)) (q (w 0x13ea125c62b11b2 0x92c1f88033052a 0x212a169c62b11b2 0x1f6a169c2d3016e) (w 0x261416e82f1123e 0x220414082cf0496 0xcdc04484148497 0xe662628ba486cb)))))) (q (q (q (q (q (w 0x149c3e083651421 0xa541e043b18a42 0x1f041b283990fb6 0x92c42585210a4e) (w 0x13d220ac1ff05a6 0xcc53d88cd1312 0xbc41d884a5082a 0x1f041b283990fb6)) (q (w 0x7fc29285270a42 0xd96125884b05a6 0x57c5ed862b11b1 0x291c316825b11a2) (w 0x30ec4c284450522 0x212c29185210dee 0x1a2443182e50496 0x5540ad815905a6))) (q (q (w 0xa54361424b86ca 0x218c172824b0066 0x137c431424b86ca 0x31c24d425b86ca) (w 0x234410f879509ee 0x96c14a862d0066 0xb9412588530466 0x56c0aa836510c6)) (q (w 0x1294097424b82b2 0x23fc27b80c7066a 0x214c431823305ca 0x165429385210f82) (w 0x7fc31688d1119a 0xa8c22a8c18825f 0x18142768441054e 0x1114481887d100e)))) (q (q (q (w 0x1e142c4425b8a8e 0x214c09788630466 0x236412d87a70f82 0x148431688d10c56) (w 0x56434485250a4e 0xfba097c15502b6 0x212c429825b8466 0x18b404f88d0854f)) (q (w 0x18ac46c82a70f6e 0x1a24097884b059e 0x27e0aa815b02b2 0x57c580808110c5) (w 0xb3c315853d054e 0x27c46486f71096 0x18fc0ac85230a42 0xbac464409f888a))) (q (q (w 0x13d2097c84b0496 0x240c167812f1762 0x149c3d087b7088a 0x7fc0ac815b0a42) (w 0x27c31588d902aa 0xa9e1e38502825f 0x27e04f80b7025d 0xb741728ca910c5)) (q (w 0x42c44082cf0832 0xcc14a81ff0496 0x2cc3b4409f813e 0x22040ffc0ad025f) (w 0x11ba04fc62b013e 0xcc1d08c3b02d2 0x56c0aa85230a42 0xfba125c84b02b2))))) (q (q (q (q (w 0x214c119862913f2 0x212c0aa815b02b2 0xa5629085270f82 0xf141e1830109e5) (w 0x50c24e80c3094a 0x141c466858905a2 0x1d1c39b85cf07d6 0x22042928521088a)) (q (w 0x1edc46c809f1176 0x8cc0aa815902b6 0x2a2446440c3849e 0x18a429185210186) (w 0xa7434440c3852a 0xf1415487b90156 0x266c0ac815b02aa 0x2ac3dc424f888a))) (q (q (w 0x56c1278c6908d6 0x27c45d815902aa 0x29c15c42cf91b2 0xcec29d8b07011a) (w 0x554290815b059e 0x236404f88bb0a46 0x30e14a86290186 0x22ec14882e7051d)) (q (w 0x9e43dc428f813e 0xa3c1e2845908d6 0x11143a385cf0466 0x29ec61d88cd0a0e) (w 0x23643db80c30dee 0x149429185210c52 0x55414a809f1176 0x31a2061c15b02b2)))) (q (q (q (w 0x56c0aa83c507e2 0x236414a809f02b2 0x30c0aa815b13f2 0x1354222427982b2) (w 0xcc1d08c3b051f 0x148c29089f904f2 0x5640aa80c31096 0x31a2061c62902b6)) (q (w 0x5541e2846b0db6 0x27c45d815902b6 0x23213cc62911b2 0xa5629480a7814e) (w 0x232429e81870e65 0xaa43dc809d052a 0x148431488d913f2 0x5640ad81550a46))) (q (q (w 0x27613c809f1176 0x92c53d88091199 0x8cc1f5862911b2 0x27442987fb0f82) (w 0x148406188ad0956 0x27c45d85250a4e 0x12fc0d682c0813b 0x234173809d10c6)) (q (w 0x1fec119808f04ae 0x27c45d815b10a6 0x18a446c8529013a 0xf84053884a8187) (w 0x22b427984a50a52 0x1aa463887b909ae 0x27c45d82e5020a 0x141c12184ce814f)))))))) (q (q (q (q (q (q (q (w 0x29c0d68589119a 0x13cc26b84a5115a 0xcd429080c30f6e 0xb9404f88bb0a4a) (w 0x5640aa809d10c6 0x29e31488d902b6 0x264445683eb0941 0x141c26b84a5099e)) (q (w 0x31c2ec87b709e6 0xefc0da8b150466 0x29c0198bdd119a 0x22ec29285270a42) (w 0x27443182e5013e 0x23640ad815902aa 0x119c1c040a78c52 0x93c279823908c2))) (q (q (w 0x8cc107820d0bb2 0x149c29083bf0a7e 0x22ec43e88070a2e 0x23340da82e5013e) (w 0x14940198bdd0742 0x5640aa809d10c6 0x14f40af862911b2 0x29c464853b0676)) (q (w 0x1fea061c5210a46 0x61e0ad88530ab2 0x1bdc42589f902de 0x18a405388c90186) (w 0x27443185230a42 0x2760ad815902aa 0x46c42580a30f71 0x22ec1df86c3047a)))) (q (q (q (w 0x122a053c033013e 0x4743ed879501ae 0x56c0aa810b022a 0x30e04f88bb02b2) (w 0x12ac5d380a51185 0x564431809f1176 0x274468815b02aa 0x22ec08d86da82df)) (q (w 0x112c3094239813e 0x203c2528291093a 0x148c2938239174e 0x218c08286a91176) (w 0x27404f862f11a2 0x46c08388f68473 0x1aac42580ab0f72 0x27c45d8239018e))) (q (q (w 0x274468886305ca 0x256a055c16f115a 0x145c2ca8669156e 0x27c45d887d100e) (w 0x41e04e88d1043a 0x23c408381d91199 0x27c45d8521174e 0x234423c86d710c6)) (q (w 0x41e0ad8155013a 0x22b4255852b085d 0x42c172805f092a 0x4543ed811b0f72) (w 0x1a24083811d0f2a 0x41435487350156 0x27c45d8c3b10c6 0x2ae0ad815902aa))))) (q (q (q (q (w 0x14940ac852117b9 0x85405388cd02df 0x27446880ab0066 0x12fa055c86305ca) (w 0x218c04e81d98eb6 0x212c11e852102b2 0x148c290816f0dee 0x36a0b7c0ab10c6)) (q (w 0x30c19282910b2e 0x57c11e85c7050a 0x148437b853d1096 0x201c29185170a4e) (w 0x11e44b580ab10fa 0x179c25a826111b2 0x22b42218697134e 0x5bc46689890956))) (q (q (w 0x274468886305ca 0x29a055c09f1176 0x23340558033042a 0xb9404e88d102de) (w 0x24dc55d40a790c6 0x1bdc61d81070216 0x94c11983bf0066 0x1e840c388530d12)) (q (w 0x1aa439a88ad0fb6 0x262408284ab0972 0x22ec29185270a42 0xb9404e88d1013e) (w 0x218c0ac815b02aa 0x8cc0ec40ab814e 0x29c05588cd10a6 0x218c0ac809d0a42)))) (q (q (q (w 0x1b544f48496814f 0x26143618269064a 0x234443e88070a2e 0x12dc25a80470d12) (w 0x22ec0ad815902aa 0x269c061809d013e 0x14942908a7b119a 0x22b4053809d11a2)) (q (w 0x2ae04f88bb0956 0x30e08d81fd0f71 0x2ac019867f0216 0x220419b83350662) (w 0x12ac456809d11a2 0x27c45d84b90fb6 0x12c04181028157 0x32a42bd8a110242))) (q (q (w 0xcdc19a815902b6 0x2ac16e80dd1102 0x12ac25c88ad0fb6 0x29c04f88bb094a) (w 0x184c19288ec8097 0x11446348453017e 0xf0c1dd86a90ec6 0x148c28b8527020a)) (q (w 0x27c45d887d100e 0x11c344809d11a2 0x12c0aa815b02b2 0x45406187da8097) (w 0xcd4198804b0216 0x27c45d8881066e 0xadc0d280788097 0xcdc293852107a2)))))) (q (q (q (q (q (w 0x27c45d887d0a2e 0x29c15d809d11a2 0x56c0ac80470d12 0x11e02588ad02aa) (w 0x9c2025c97d10d1 0xd4a03cc793114e 0x18b40ca40838dea 0x113417b8002813b)) (q (w 0x133204fc3eb0676 0x259c367871f02d2 0x110c33989c2814f 0x256400f40ab8a7e) (w 0xe0c39740bf91d2 0x11c19c40c38666 0x41e023892a8207 0x420aac0470db9))) (q (q (w 0x11c1a34011808e 0x56e02383a282b3 0x2fda0b7c0470ef9 0x11c3a44187808e) (w 0x76602386ba834b 0x8b20fec04709a1 0x11c0ae422d808e 0x8e6023882282bb)) (q (w 0x209a121c0470ed5 0x11c4f0424b808e 0x94e0238b26849f 0x296a123c047048d) (w 0x11c1b34269808e 0xa56023839684f3 0xba15cc047087d 0x11c006402f808e)))) (q (q (q (w 0x11e2f085da801b 0x26143618429173d 0x2b0a160c9a71312 0x19fa167c2b10052) (w 0x6d44c842d385ba 0x215c18c83150066 0x6b457e820485d7 0xc4c23c89910dae)) (q (w 0x224a102c319062a 0xeb403384fb0c52 0xc4c23c86d7077a 0x82c115878b062a) (w 0x18744494205840a 0x1a5c1de81f30c52 0x11e422189910dae 0xcc18c83150626))) (q (q (w 0x2a2c43b41f3840a 0xc5c18c8a22840b 0x40c21b82b8864b 0x143c38385a10f42) (w 0x20c412085d88573 0x27dc30385450bc2 0x1bac4ce86970ea6 0x21dc14d845901b2)) (q (w 0xc4c314862d1126 0x7cc443850f062e 0x18b410240d990de 0xc5406c82b910e6) (w 0x7cc44383170622 0x7ce05287ac81b3 0x36431486151125 0x185206cc3170632))))) (q (q (q (q (w 0x7ca102c3170632 0x224c316887708d6 0xf4c3c542418c52 0x4d42e18601045a) (w 0x1b642c2857f05b6 0x131c1b4869d06d6 0x2e9406e84a502b6 0x102c18883150626)) (q (w 0x261408d81f281bb 0x21cc06e885705ca 0x1f3c18b83151516 0x21dc31482410326) (w 0x40434340dd8c5a 0x21cc20583f504ee 0xc5406e87511516 0x21dc31483170622))) (q (q (w 0x11642e440dd8c5a 0xa6c10280dd10de 0x18a4316889310ee 0x36414083170626) (w 0xc641898a1481b3 0x4064f9895281bb 0x64e23f87291531 0x3644458319062a)) (q (w 0x8b6315887683e7 0x224a120c8f310ed 0x18ac1204205840a 0xc54189847f12de) (w 0x81610280d91116 0x27d2120c1d314a5 0x1a5c232893305ba 0xeac38c86b30d02)))) (q (q (q (w 0x85418c831302d2 0xae614d80d91116 0x18d42a2826b1209 0x21ec0af81611062) (w 0x9ae06c888b0fe6 0xe840ce81a100e5 0x19c2a2878b1062 0x274c2dc85b7078e)) (q (w 0x4040fc8693009e 0x36444582150502 0x19d42c9810b0a1e 0x40641282b91106) (w 0x1cd414282110c6d 0x40433d890d0c7e 0x6f42c9867104d6 0x21ec0d681d30cea))) (q (q (w 0xaec00380050fe6 0xa6c06c888b042a 0x209444382b91106 0x1514526400585ba) (w 0x1cd407a815f1062 0x222c33d890d1206 0x27c3f5400781b2 0x240c4cd86050bc2)) (q (w 0x19c039878a8203 0x40439c85bb078e 0x2f642a2804d034e 0x57c02784a71062) (w 0x1400381f503ee 0xa6c06c888b042a 0x224c15c88830a1e 0x160858887104a))))))) (q (q (q (q (q (q (w 0x129c41885450201 0xc1c35680f502be 0x3644458215000a 0x224c15c88830536) (w 0x17e43238887104a 0x1641280d91116 0x164c33a81c30349 0x1dcc2a285630b6e)) (q (w 0x1d6c29f40078a1e 0x20c41d0815f02a2 0x1cd40028893000e 0x209410a8281020a) (w 0x221c28780d91116 0x220c5c780dc800b 0x7cc1028005000f 0x29c43c54005904a))) (q (q (w 0x13c02a8877018e 0x1bd41de88f306a6 0x21cc23f847912de 0x19e18b83150626) (w 0x19c13b850f000d 0x36444588250502 0x1e00282eb110e 0x215c00389750649)) (q (w 0xc4c5c44005800a 0x16002886f062e 0xeac479822d1125 0x111423f8a4712de) (w 0x220c18c83150626 0x1f3a003c0d91116 0xd4c06380cb0b3a 0x1a62033c317062a)))) (q (q (q (w 0x2bcc033887304ee 0x215c28784790dea 0x14003820511f2 0x13c43b828101b2) (w 0xc5418983bd11e6 0x11e436b80d91116 0x140c98886800b 0x3644458319062a)) (q (w 0x2cc05686a6800b 0x81a002c005107e 0x48c24540078452 0x317c072814080cf) (w 0x692039c18116ae 0x55206cc2cf02f6 0x1d7206ec32f0826 0x18ac2b4832d070a))) (q (q (w 0x129c38981a30c5a 0x40632987e281eb 0x103c0a7417b8a1e 0xe7c5d5877b069a) (w 0x2f34196862b02aa 0x60607a831b0a1e 0x143c0c083331799 0x64e316875c8303)) (q (w 0x5ec0c085830666 0x5542268baa834f 0x3d60d380f50c56 0x6042c1832d0325) (w 0x1a07ac0f502f6 0x19940fe400782f2 0x606111820082f7 0x6320c9c1ad168d))))) (q (q (q (q (w 0x5720c6c931120e 0x7144838a29026a 0x21e408e878c834f 0x29941ef877e837b) (w 0x41437d876515ba 0x834131863c83a7 0x3fc1f78985054a 0x1408d829905f6)) (q (w 0x7d6287877a83e7 0x21444758aef10d1 0x30fc51389848403 0x7a102c1050d52) (w 0x261c0fc8c3d09f6 0x182a103c21508fe 0xdc4488886d0c82 0x2afc21181d48447))) (q (q (w 0x88c4d689e707a2 0x13c00f8647052e 0x11fc4be8265040e 0x414354847912d6) (w 0x15c31841d5840a 0xa22103c00500b2 0x75442881cb144e 0x176a0eac4450c7e)) (q (w 0x17842ec422387d6 0x305c406422d8466 0x227a131c139027e 0x116c06d426b8716) (w 0xae60028a76854b 0xb3e014834d094d 0x15b2175c37b1515 0x19141858309032e)))) (q (q (q (w 0x17843bc41978d66 0x1044070849d094a 0xc4453985da8623 0x4c00584471356) (w 0x13ba188c8690822 0x4c0058687152a 0x38420884a30622 0xc4620880e116e6)) (q (w 0x1a12189c7230aa9 0x29ca18ac8c114ca 0x109a18bc00b0026 0x2b8c3df40e181c2) (w 0x2d7c5d4809b10a2 0x38607082dd0026 0x43446083990fc1 0x38404d87bf1552))) (q (q (w 0x40a070c3170112 0x56c24e80c3080e 0xc1448940c38026 0x26c05688de82b7) (w 0x38618880e110d2 0xc4649d8b4f01f1 0x18ac47587b10921 0x2994188431787e6)) (q (w 0x33c3aa43119182 0xcf41a182b90556 0x1a9455683a507da 0x233c40a88c114ca) (w 0x2bcc08286fb0f7e 0x33e45184790dea 0xa7c606804714a9 0x21c067862b11d6)))))) (q (q (q (q (q (w 0x1d4c3df80750112 0x22cc23c8af3020a 0x26c05788a301c2 0x11c0568850808f) (w 0x22cc5548764808f 0x2bc53288c101c2 0x5a432c40758136 0x1efc18b88b2819f)) (q (w 0x228c05688510136 0xaae0708075015e 0xcc38180f50395 0x2b8c144806f0936) (w 0xaac38782dd0532 0x2b442884430d2e 0x11c43480df00ea 0x4c005809b0f7e))) (q (q (w 0x143af404781c2 0xaae002863880eb 0x1b1215cc0050c75 0x143604317800a) (w 0xc9600286308633 0x1c52197c0050e99 0x142414331800a 0xcde0028782866b)) (q (w 0x256a19cc0051595 0x144fe433d800a 0x3b600280ec8687 0x7aa1a3c0050e61) (w 0x1423141eb800a 0xd4e0028842869b 0x2c421b2c00513d1 0x141a24367800a)))) (q (q (q (w 0xda600285c6868b 0x91207fc00501fd 0x140784245800a 0xdae002897081e3) (w 0x15421c0c0050acd 0x72c2e64005800a 0x1be21cbc8510066 0x138c00b439f808e)) (q (w 0x2061f88080802f 0x1b0c184821f1051 0xe9625c89d08747 0x213c4338aef11cd) (w 0x54109830a8757 0x84c02a81f68763 0xf7e16e8984877b 0x1cd40cd82df0eed))) (q (q (w 0x41430889610d86 0x17602e843487c3 0xb16161803d0589 0x41e193831b020d) (w 0x262a1f6c50f0f95 0x2440a143f58b2a 0x1fc411e8190880f 0x50c18d854302be)) (q (w 0x25ac26c4191828e 0x105630781cc881f 0x105207dc0a301f5 0x51c0c88841124a) (w 0x6460a1831d0636 0x24940e687e7038d 0xc6c0a38191080e 0x24820c8c143063a))))) (q (q (q (q (w 0x1e94402878d08b6 0x42c09081250246 0x4ac17883b08243 0x30d440441c78216) (w 0xfcc0908705038e 0xc7418f80f31002 0xcc4e581050d52 0x4860a3831b124a)) (q (w 0x200438284b31011 0x71c06a80fa838f 0x272c40083f30242 0x55c18e831f01e6) (w 0x70c0f181e10e3e 0x3ee0a181911072 0x14fa090c5bd12ad 0x48437c81c7842a))) (q (q (w 0xc742c38033035a 0x24940e4854302be 0x3ec0a181470636 0x6fc0d1825281f7) (w 0xc6c0c489570a86 0x48412684ee8243 0xfc407b41a3863e 0x4840c4815703de)) (q (w 0x50c18d81470346 0x264207dc0fb0322 0x29c28386030772 0x1b3c4b381ad0e3e) (w 0x2252053c03301f6 0x12ac50d81218c52 0x3cc400862d100a 0x51c2c38593063e)))) (q (q (q (w 0x71c01941a3863a 0x68c37c803302d2 0x1b3c0d68967014e 0x50c18e841501f6) (w 0xfcc5c440a7828e 0x20044b283410347 0x29c14080f30b82 0xc7418f8147082a)) (q (w 0x29e07d86cf0286 0x20e44b381ad0c05 0x51c0a1831d082a 0xcc07d86cf014e) (w 0xf1c2e1888c838f 0x14d4239866f0a8a 0x183424341cd86f6 0x259456886d30bae))) (q (q (w 0xc9c0a38805039a 0xc7c07988010656 0x14d456841cd863a 0x225437c80350a8e) (w 0x734315862d0256 0x11e423f86d71246 0x7940e3804f057a 0x7240ef815103c6)) (q (w 0x20e44b380330e3e 0x51c0a1831d082a 0xd607d86cf014e 0x71e08482d109dd) (w 0xc7c02782bd0256 0x29c0a3831d082a 0x259c30181430066 0x51c18e84151072))))))))) (q (q (q (q (q (q (q (q (w 0x3ec3678033014e 0x17720e6c1ad0286 0x11142f0863f146e 0x3cc40084ab09e2) (w 0x161c2c981cd100a 0x259c0b4831f006a 0x50c18e84151072 0x3ec36780a7028e)) (q (w 0x8cc27740358066 0xa043e540a78596 0x7360a1831f028e 0x137c47f81db032d) (w 0x6b40e684ab05ca 0x200422187f10d96 0x10d43ac85c2832f 0xf4c446878d0456))) (q (q (w 0x1b5c3378593078e 0x11e41bd898b08e6 0x2d5c1f8871f12ca 0x1b3c0d681971072) (w 0x50c400804f01f6 0x4a40e34197806a 0x25941a083ff0f5e 0x51c31583f1112a)) (q (w 0xd423c8af3063e 0x71e07d86cf0286 0x10c2ce41cd880e 0x71c3f88b3b0e0a) (w 0x13c0d6819710f2 0x2592021c1431002 0x11e457980b712da 0xae407f87a4832f)))) (q (q (q (w 0xa2c4b2816d014a 0x1c142ce880512da 0x31c01b80cd0196 0x65c4b388ef047a) (w 0x2d9444481c50fe2 0x111457987290c7e 0x6b4021847908fe 0x3ec36786cb026e)) (q (w 0x50c01a8801009e 0x25fc4778090806f 0x259c09680c701aa 0x10e01b8143035a) (w 0x16741d684eb1009 0x1fc405380c7091e 0x2e2436b83f31072 0x25941a08a0f08f2))) (q (q (w 0x51c0d68043016e 0x13c07d86cf063e 0x10e01b81431002 0x2652053c0a31215) (w 0x7344b2849b16ae 0x21e4052878d10b2 0x2d8c48581111676 0x1bd43828801035a)) (q (w 0x50c01a80a708f2 0xde01b804f0086 0x10e17880f10d85 0x31c06b8ae90e09) (w 0x3cc3f881ad1466 0xdc053c31d063e 0x29c0a140378286 0xd045c38478814f))))) (q (q (q (q (w 0x32c1f889648197 0xdc07d86cf06f6 0xd40a18b570e3e 0x1f22066c0a71002) (w 0x2e0c0e0872d0486 0xdec1e988890f1a 0x272c2e080cb169a 0xdc19581470502)) (q (w 0x29c40084790dae 0x3ec3678143006a 0x33418f81470f96 0x28d447f40f18286) (w 0x3c45b288890956 0x3343f8847f0e52 0x1b3c18e8147035a 0x50c053880101f6))) (q (q (w 0x225408b8aee81e3 0xc9c1a885c1181e 0x123c5c4412d863e 0x4b44b283410196) (w 0x189c063849b0f1a 0x1b3c08286a905ca 0x3c443c80cd0fe2 0xd401b80a71002)) (q (w 0xd60d6814301f6 0xde3df8ab907fd 0xd2066c94910a1 0xd8441a40f18026) (w 0xc34415826501f7 0x4b635486fb0616 0x4b20b6c52d0b9d 0x65e2dd85b903ba)))) (q (q (q (w 0x173c192851f0c69 0x4ec11e81af0366 0x736519846c838f 0xa220eec29f0d7d) (w 0x1a4414441df9662 0x78e28783a083c3 0x12944eb84010875 0x94e19c814883cb)) (q (w 0xb2e0a381450ef5 0xb1a19cc1ad0b1d 0x9da163cc0f14fa 0x51c382801f05c6) (w 0x31c06b87611472 0xb1e05780b5058e 0x28e438282e3003d 0x2d406380d70ec2))) (q (q (w 0xb8e163840b015e 0x294262809901f9 0x10041718837029e 0x2bc05a82c7063e) (w 0x2d42fb40998216 0x26604c80fd815e 0x2b62163caf50d55 0x28bc04c80a5002e)) (q (w 0x5408b8c0e802f 0x13ca00ac0af016a 0x2bc05487f105ca 0x140c31584a50012) (w 0xca004c0b50216 0xf143e5411786b6 0x2a422581470e36 0x114405a80af016e)))))) (q (q (q (q (q (w 0x26052800908ee 0x162c38f8a590a01 0x5040a686f913b6 0xf1c05a8147006a) (w 0x30a2171c0af07d2 0x8544ed89350b16 0x53c0a6814b0df2 0x2bc0a380350fe2)) (q (w 0xb8c027805f0066 0x1b4c1f483c7016a 0x2640048bd709fe 0x1062004c015002e) (w 0xca200ac2e5042a 0xca00bc6ab0602 0x6ac30240998456 0x5043158bd88357))) (q (q (w 0x2d405781470296 0x51c30486cf1326 0xfc40198215016e 0x190402785c10df2) (w 0x2d405780a50ff2 0x2607e862d0012 0xcc07ec1f31001 0x2bc09b86cb07e2)) (q (w 0x7360e68b5e8283 0x259c052814115d5 0xd406a81cd016e 0x50651780b5015e) (w 0x1b2c55d80fd181d 0x1c2207ec0af026e 0x1be4115caef0c52 0x41430486a9042a)))) (q (q (q (w 0x3f2171c6cf0012 0x2bc3f882e3009e 0x2dc07e896685c7 0x3f609180b5015e) (w 0xb41f083570735 0x1b5c323821507a2 0x24115435188f2 0x1aa41a886f9015e)) (q (w 0x14a407e804f020a 0x259c004803305c6 0x2d405781370fe2 0xa2207ec0b70246) (w 0xa6417d86971252 0x29402f8aeb0886 0x28bc4b3803501fa 0x50405b80b5015e))) (q (q (w 0x20e1bd808281fb 0x2840a0c09b0e3d 0x6bc14182c28457 0xd4c1038635083a) (w 0xc1414b82930602 0x8ac21942e38d02 0xf401f89908457 0xfe1128032807b)) (q (w 0x9aa0dfc1bf0065 0x28a401942258682 0xd4e27c803286a3 0x16ca1adc2e515c5) (w 0x5a4350828b0466 0xc2e170830a8737 0xca0c5c18b0065 0xbd40fe41a7834e))))) (q (q (q (q (w 0x23e4019417b82f6 0xf1e38d83ee8763 0xca1e9c2e50b3d 0x266c36443e1951e) (w 0xbfc33643e9888a 0x100601688dc85ff 0x111c3a280cd0ba1 0x137c17f880e880f)) (q (w 0x111c4bd81050d52 0x47a205c37105ff 0xb9416044158cba 0x22e446088bf0847) (w 0xcb41a744279006 0xda62a98368885f 0x7ee0fd8ac903f1 0x63a219c94b11ad))) (q (q (w 0x17921d9c3bb0766 0xb94516443985de 0x26ec1e2443b90aa 0x31bc4c7443f90da) (w 0x4b42dd444190be 0x14742db412d87a2 0x12dc138444b8a36 0xd341b342718792)) (q (w 0x9c4150863d069b 0x113627d886c8543 0x1d4c23382ed0871 0x1fbc082843f130a) (w 0x113443685e31376 0x4b2176c83d10be 0x4b6354830b0e6a 0xfb2185c9ad1309)))) (q (q (q (w 0x143c35b840506c6 0x1136637843e8873 0x1a2a231c9250065 0xd941b3446b957a) (w 0x146c28e8ac488db 0xc64230836688df 0xcc223bc2710a9a 0xeec47f86210722)) (q (w 0xe46082876305ca 0xba619882e90c79 0x5c2241c93f0dd9 0x1b84335800108ca) (w 0x86410e86d50c6a 0x2bcc08286a90832 0x320440a400188f2 0xc042fe41398272))) (q (q (w 0x298c10883cb048a 0x219c4348595042a 0x1d8c39a886110da 0x9844344171820a) (w 0xc8a1e5c86d10ce 0x22a2243ca270536 0xa6c143448b8a5e 0x111431f884d047a)) (q (w 0x11842338346891f 0x1d8c25583f90eca 0x76c2bb4347820a 0x12b41d941b18362) (w 0x223a0edc4790dea 0x20ac55f8451094a 0x147c28e861e8767 0x23844b688b688c3))))))) (q (q (q (q (q (q (w 0x63c578862288cf 0xc22e83ce8923 0x17ac0d543cf8012 0x87418641ab8546) (w 0xc361fc885c8547 0x1ae2151c2970545 0x132c4d3880f0a8a 0x2c0c18644a185ca)) (q (w 0x129e46582fe861b 0x41439a81970d85 0x4fc0b18810832f 0x263c1d4413f8276) (w 0x1cfc37640db81b6 0x121413c416382be 0x41e190810684f3 0x143c21c85a10205))) (q (q (w 0x12b61f58a30890b 0x21a43d581dd10d9 0x178c1a341dd90ca 0x12ce1f98a8a868f) (w 0xe32220c44110b9 0xf4455f834108de 0x1efa1c6c45708a6 0x38425cc6f90142)) (q (w 0x132e0508708898f 0x11ac319845901b5 0xecc1c6800281b7 0xd041cd8b888767) (w 0x111452384430d2e 0x133605086f888d7 0x8843f044d187a2 0xeec55f8b030752)))) (q (q (q (w 0x11e44b586f51716 0x4143b184430c8a 0x134e1fc88448443 0x4c007803516a1) (w 0x13ae28485d289ab 0x1812034c0690fc9 0x8f42f18b0102da 0x7765d781dc82db)) (q (w 0x2bfa276c5470a69 0x291c27644f18136 0x13c4e744ed888a 0x13d62a3803689e7) (w 0x6a227cc5931341 0x1d459741a9828e 0x193432885090e16 0x21a4436885d0bc6))) (q (q (w 0xca03ac47915e6 0x704019417582ea 0x7160e280328383 0xca0c2c1850065) (w 0x80c019406180c2 0x8a611480328407 0xca0e4c1ef0391 0x60c01942098412)) (q (w 0x17e02f80328307 0xca0bcc1790065 0x7bc1d04227844e 0x11c60f784708743) (w 0xca27ec9c10065 0x7bc30744ff8a22 0x144656780328a07 0xca0c4c1ef0311))))) (q (q (q (q (w 0x1894019417782ee 0x67e0cf80328a2f 0xca28dc6fd0065 0x2e0c019451d9736) (w 0x148e5ef80328a43 0xca1f2c3e50065 0x5cc019452596d2 0x149e60a803282e7)) (q (w 0xca295c1ef17b9 0x1c5c019407d80fa 0x14be64f80328a5b 0xca0fec1fd0065) (w 0x7bc40d406b80d6 0x14f60f787028a77 0xca29fc5790065 0xe1c019430f861e))) (q (q (w 0x5760ae8032870f 0xca1bcc3790065 0x168c0194543950e 0x93e12780328a8f) (w 0x28ea123c2470065 0x9a4019455183de 0x15665cc803284d3 0xca0b2c1ef02c9)) (q (w 0xe4c0194567972e 0x15a65c080328727 0xca21ac4350065 0x226c01944318862) (w 0x7a60f480328adb 0xca139c2730065 0x185c019457597c2 0x126e24d80328aef)))) (q (q (q (w 0xca2bcc5cb0065 0xdfc019457b8afa 0x15f65ab803286ff 0xca173c2e70065) (w 0x24bc01942b5856a 0x11f623e80328aff 0xca006c00d0065 0xfc4019434b8696)) (q (w 0x206040803287e3 0xca2c4c9370065 0x1cc01944218842 0x1e003803280e7) (w 0xca0bdc17b0065 0x63401941818302 0x19e0338032831b 0xca1cbc1ef072d))) (q (q (w 0x7bc0f1403380ba 0x78e0f789a280bb 0xa078c00f01e1 0x30d40c741ef8012) (w 0x1eac0508a388b17 0xd040278aad0212 0x219442f886918f6 0x44c0508c388b1f)) (q (w 0x28404d87f08227 0x167606387c68b2f 0x2408588170211 0x168e5de87248b3f) (w 0x16ce2828a1d0a1d 0x140c0c4842f0709 0x58e19d8162885f 0xcfa2dbc1c70585)))))) (q (q (q (q (q (w 0x295411985e10446 0x1d4c0018c57081a 0x1ef423c8af3020a 0x219448788688447) (w 0x294560440d90be 0x103435f80030b73 0x21b4434886510be 0x1c2206c2811376)) (q (w 0x14422dec0a10136 0x28404d85c78b12 0x1b0a2e4c11b02d6 0xe5420645cb85ba) (w 0x16f40b545d18536 0xa6c0f7811b08b2 0x17ac00245bd8ba2 0xdb417285e90baf))) (q (q (w 0x230447e841b079e 0x1d8c2de88031172 0x41435487350ea6 0x10362e88281081a) (w 0x132a20dc89509e1 0x106c59445bd8136 0x231408282e50d52 0x31ba206c40d10da)) (q (w 0x153c3c486ed01fa 0x2bd423b81d70436 0x13ec08289850df6 0xa6c3f7886110ca) (w 0x86e07e879683af 0x75c20dc29b0729 0x75c1ca885e83af 0x45c0de41d78536)))) (q (q (q (w 0x2192078c5c901e2 0xa3a0dec29b051e 0xd6414e454f8536 0x153c4068359927e) (w 0x106457985eb041a 0x116423c86ed085a 0x6f42e4c2e50536 0x75c07881ef0b56)) (q (w 0x1d9c34a45d1881a 0x28404d88048bbb 0x179458d8a0e8bcb 0x174445e81ef0012) (w 0x2a400141d783ae 0xf7412940a983ae 0x137c24b83c3042e 0x2bdc3a784ca84a7))) (q (q (w 0xe44252863307bb 0x235c462856b05fe 0xe46462845308ae 0x22dc3cf805f0929) (w 0x1bcc3b282530fca 0xe44129c8d7103a 0xe5450482970526 0x231420680f10152)) (q (w 0xa2a054c1d710da 0x1c741da850d047a 0x107410686670cbe 0x261426f82970526) (w 0x1a0417288d7103a 0x111452384430d2e 0x310417185cc8723 0x110c34b86450722))))) (q (q (q (q (w 0x235c47080a9187a 0x16ac0eb886d103a 0x2a62b58281081a 0x25fa0ebc22d0509) (w 0x203c3c4849b07ca 0x2614105821f15ea 0xa04100829b09f6 0x18b408286a90152)) (q (w 0x2a2116c6470152 0x8b410082858c5a 0x8b614081050d52 0x1a5c3a3816d17c9) (w 0x110c22286bd0ea6 0x13c438d81dd020a 0xb8e11680090502 0x147c172836d0bad))) (q (q (w 0x13d435f8bb108aa 0x1d4c39a86a90536 0x2bcc01b81050ec6 0x1114523826308f2) (w 0x19640d5800086db 0xdb446387bb05ca 0x291c01b83cf04c6 0x1d4c3b1869715e6)) (q (w 0x110c23c84450d52 0x122427881dd020a 0xa6c11681ef0012 0xf3c1b6400185c6) (w 0x2427881dd006e 0x11e4579822d03de 0x12bc2588316806f 0xf3c10c83350292)))) (q (q (q (w 0xb9450689550356 0x203446388dd115e 0x1d4c3b1803710ca 0x8b400081050d52) (w 0x2a431684d50536 0xde2f18a6c8003 0x126c04283e50e11 0x776105821f0f3e)) (q (w 0x2554116c5bd1411 0x41435488eb03ba 0x285411e850c83bb 0x199c192801b0516) (w 0x7e40d9841d1882 0x30f410a8c8108ca 0x1a5c52382e503ba 0x110c22286a90d02))) (q (q (w 0x2a42b58281020a 0x238446b881d10da 0x6142800111d6 0x25841058a3f0ed9) (w 0x90200dc4430d2e 0x219430489330072 0x14642e740398fde 0x17c3c440a98a3e)) (q (w 0x6e4b0801b043e 0x19fc15182930071 0x2184434804b042a 0x110c34081050d52) (w 0xa6427887aa8073 0x12e42c88690036 0x1d1c0d9c0a905fd 0x8f42b581dd888a)))))))) (q (q (q (q (q (q (w 0xa2a142c04b0483 0x8f434b83710396 0xa0414280390886 0x25fc03342858ad6) (w 0x240408e80a10f12 0x15fa08ec85f15c2 0x26c2c442a3818e 0x290408482e386de)) (q (w 0xb9435580c705ff 0xa1419ac10b023a 0x16942a4833686db 0xa4c5818535105a) (w 0x21944348a13052e 0xa140f787ef10be 0x1a5c08287350df6 0xdb42228a470886))) (q (q (w 0x1c341fb84ea8723 0xe5631e8635064a 0xa5c149816902ce 0x4ec0d783ef0516) (w 0x2a417284bf058a 0x19143a38391047a 0xdb422184450d2e 0x18ac2b5828503de)) (q (w 0xecc01642858002 0x15ac42f886510d2 0x1b5c08287350df6 0x1eea1b6c48908f2) (w 0x1c34286853309e2 0x15ac2a986d50b5e 0xb942308445148e 0xa0c26381050ec6)))) (q (q (q (w 0xa5c14981d1027a 0xd6c26f880f08c2 0x17e42b5836d05ca 0x1aa414082850122) (w 0x110c32281050ec6 0xc3442f436d8002 0x22f41fc88ae861b 0x16bc386850d0a66)) (q (w 0x291c2a986d50b62 0xb9423084df088a 0x12e21c8c1050ec6 0x4f41418391008e) (w 0x118414b829303a2 0xb941ad84df101e 0x1d8c322836d061a 0x15ac08284430d52))) (q (q (w 0xdb614280010bf2 0x23743df846b15a1 0xdb401c837106b6 0x4c447f40398ad6) (w 0x431580388263 0x245c02f8aba8073 0xdb608584f106de 0xe4608d84f102d5)) (q (w 0x2554144815f14b1 0x5ac1b7829900be 0x4741c888c109e2 0xe414282810122) (w 0x110c34b81050d52 0x1b5c085858e8767 0xe40f7847915e6 0x7bc23583b2876b))))) (q (q (q (q (w 0xd8414e43e58072 0xa5c14983370dd2 0x11942d285bb0b32 0x237410a83d1105a) (w 0xb941f2880d117a 0xe40f785f9076a 0x41439a86fb0d52 0xecc000847915e6)) (q (w 0xdd42828338866f 0x19bc3508c810b26 0x21944348169105a 0x1a04082873510be) (w 0x291c23c86d70886 0xecc01c81ef088a 0xd8623581ee8673 0x166414984570661))) (q (q (w 0x12ac26b85a504ea 0x22bc1e8882d08ca 0x7bc2fc836111ba 0xb9439a86fb0d52) (w 0x11ac45e4331820a 0xecc19b83390662 0xe40f782850002 0x1b3a01cc0010c56)) (q (w 0xe2142c0a10136 0x2192000c0010c52 0x87c4b040398d42 0xa044dd801a8663) (w 0x22404e433790d2 0x131406b85a7093a 0x8f40ee409d824a 0xfba0eec56b066e)))) (q (q (q (w 0x290219cc23d0536 0xce459e805f0546 0xa8e0ee811d0216 0x15ac1b0c09d00e9) (w 0x218415181ef0a52 0x1d21d9c00103ba 0x4443c4849b1472 0xecc02487cd0142)) (q (w 0x7bc294856b10c2 0x126151800103ba 0xa2c5c4801d03d5 0x2874284870b002e) (w 0xce440e88b707e6 0x7bc294856b013a 0x11143a384430d2e 0x31c24d401d847a))) (q (q (w 0x7419c89190876 0x414084430c8a 0x135402482a303ba 0x2945608ad4803b) (w 0x21b442f80fd0f12 0x325a024c2811376 0x12ac42e80d700ce 0xc63789c909c2)) (q (w 0x26ec436885f0092 0xe943e640498502 0x26ec2f1804915ea 0x904140885f10da) (w 0x290418785408093 0x17941b78099022e 0x245a03ac10b01e2 0x12403a86550ad2)))))) (q (q (q (q (q (w 0x72024c01d0002 0x7626a80490c5a 0x74436864710d1 0x1d61b888ea8093) (w 0x191c08286a90401 0x12403a801d0502 0x31bc1e24049803a 0xca414d80490012)) (q (w 0xd8457a40998536 0x4294856b0832 0x26414d804903de 0x74434821510c2) (w 0x191406989548133 0x27617286b30d2e 0x26614d83290131 0x142415583f70ba5))) (q (q (w 0x18d4145866702ce 0xb0c16281af0292 0xa4c34b86450e8e 0x110c2228301052e) (w 0x207446b823d0652 0x1240f7809910da 0x7400085290ad6 0xbb204cc62d0093)) (q (w 0x16ac00085290502 0x12fc0f8828a81a7 0x110c354869711e2 0x74069823d020a) (w 0x762024c0990092 0x2422640d381ae 0x7660b3828a8223 0xb140eec1af0729)))) (q (q (q (w 0xb9425f82970526 0x2a419c881d0652 0x1a5c322874703b2 0x7bc2b58443088a) (w 0x741408111047a 0x26400080490a52 0x12604e8442803b 0x59200ec4d50039)) (q (w 0x26628782cf015e 0x28414e833b0311 0x83416f84828223 0x13ec4c2881518da) (w 0x1bb20b2c29b12fa 0x23046368b7d06be 0xa6c001897d02ca 0xbc28a8b6c82cb))) (q (q (w 0x5cc40980af0022 0x46287851d0aea 0x18bc0d488a101e9 0x4628780110316) (w 0x11640b2846910d1 0x14a414d89fb0006 0xa0404880110132 0x21b2017c001003a)) (q (w 0x244008802f00ea 0xbe000801d0502 0x54c03ac25703e9 0x5542ae84110742) (w 0x442878439090a 0xb9422041658122 0x41414d86fb130a 0x59404880110132))))) (q (q (q (q (w 0xa04000801d005e 0x115c22980ec82e7 0xfe426f89850ec6 0x231417281050eca) (w 0x18cc436881d11ae 0xbc0b28173116e 0x24400880990006 0xbe1408001003a)) (q (w 0xe0c0818515163d 0x3d421c81550a06 0x2442878011005e 0xbe00e82810002) (w 0x110c216869703ad 0x57c2a2883081db 0x3b628780ed0dda 0x13441881a10741))) (q (q (w 0x190c144404d8a1e 0x5ce140815f0222 0x15144fb899f0221 0x11640b581731062) (w 0xa040f7850f0236 0x5446041118536 0xbc14d811110be 0x400e80910022)) (q (w 0x26c03a40158502 0x1f9420c8291012e 0x46c08a82e502d6 0x21b447588c5042a) (w 0x44085804d002a 0x244017800904f2 0x5600e82810002 0x1360f7845901d9)))) (q (q (w 0x19842aa85eb0c09 0x83c08f865b0d6a 0x10643a98213041a 0x1174172810507b2) (w 0x16ac29481ef08be 0x3b445c880310be 0x4414d804d1152 0x540b28091005e)) (w 0x1361408001003a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,129208052826167),(1,1753174),(2,4237642536536500301073356450880533675463049250),(3,1085494515131858990),(4,1761313),(6,8892371074009248358446),(8,9150643533478982729774),(10,9150666053678156693559),(11,517946396431884314),(12,1098998718152204402),(13,56219219837480483386933280),(14,1117021912687337527),(15,1490998),(16,1277980),(22,62128917250080),(23,1117021912686845984),(24,1117019163707097185),(25,1085458779393286190),(26,11476811910),(27,7626800101776549144908232187658296),(28,886434588225590314021402632239),(29,100957481266341228285886534),(30,58830448975883),(31,132503030833198),(32,1040455773099180175),(33,3689785682599610654746),(34,85772108693537),(35,16107331696),(36,517946396499173423),(37,72544219984293814191112224),(38,9150643529630155218999),(46,71032952232041246001872943),(47,9731956782),(48,9597673518),(49,9664847919),(51,86321998733358),(52,113648177331480814831722524),(53,1121523315976249390),(54,1080993118353334442),(55,1080947483117223969),(56,74962256289170577053909048),(57,71032730817071915744944174),(59,50583642456090),(60,106393737249296278226206736),(62,9187537021624724111406),(64,74961924054142260064706606),(65,1932103070121607194),(69,1117016964952383602),(70,1035928528602734689),(72,107214867447922),(73,940943845724080294948726726754),(74,123155168100410),(76,71032915266497704507621423),(78,15975398314228970872879),(79,22952960199),(83,120408000053382),(84,203417369485362),(85,8486322008206633984042),(95,74961444416261848979669079),(96,14315123789751940145186),(97,581898015048859899945064489075),(98,15705333875),(101,56630687907854),(102,8855274924974552252467),(103,11437526317883374034969),(105,120410080870557),(108,9187320822454533054599),(109,871584749913169902088208703520),(110,614089292400828640247793467506),(112,131956093378672),(115,202317723697169),(117,1657386792460812385),(120,1085490662008537121),(121,120410617757883),(122,1058472921126355058),(123,8523359635189950996526),(124,1585320401323098144),(125,297137347494792792734781767714),(126,123159732002961),(127,15052993577442152284185),(128,8671010170416856907890),(129,116561924391106),(130,413),(131,136355549864131),(135,54408008319310178454085665),(137,702641815883096097),(139,132502560841774),(140,62128916791325),(142,1008908575005065249),(144,16174833784),(150,8356649896469834682718156923093024),(151,136352462463122),(152,2271892346705413610077013898756130),(153,517976086736068650),(154,102816485294234),(155,9798991907),(156,1360219032015683619),(159,15704399907),(160,128653129203818),(161,106664104706182),(162,106664641577094),(163,15234908294),(164,14905419600110310195234),(165,106663970488454),(166,106664238923910),(167,106664775794822),(170,9150643533480191475826),(172,1121515618656944322),(173,777520040665255825968759955489),(174,810742502202130478),(177,8522940745992001486887),(178,614091105937190564324160487538),(181,123155503128600),(182,7627102180298314910977776543006775),(183,98968060395688),(184,614090803668639422016200654881),(186,100616656707630),(187,765704855117422638),(188,127004935774254),(189,68613440102104832433602606),(190,102816485187731),(192,6383339152709354840110),(193,127005875298350),(194,127004801294382),(195,842273747646120104),(196,8523413684433464639535),(197,9150666051479267237934),(198,71032878246906565814698030),(199,1558296054712582170),(200,1040433779980779654),(201,129207784546347),(202,1080993116205498502),(203,297139765346468063434265346080),(204,127006882013353),(207,101716235460654),(209,63228026216518),(210,98967590625448),(211,1058448727105191982),(212,9150666051477119844486),(213,114861826256151609975734325),(216,13355924648405873598509),(217,916110389599470810258490114080),(219,1630361895557357579),(220,4169401060403439853593),(221,8338910223695174844530),(222,8486340009961430900783),(223,102815948431406),(224,129204227498030),(226,129205167022126),(227,503637012683250568798615480422418822086662),(228,128654404575279),(229,8855473083357954695207),(230,986406528444874906),(232,52174349017582079009859655311515041832),(233,39881383673105234429523128596029956128),(234,9150666050926557913120),(236,1396146124410445831),(237,3579078195459876143119),(238,2268179463381507375383937647645512103186050552332260818950),(239,767592345856524664549379858479),(240,166579770155046),(241,127006680727599),(242,604182446987125824255425675357),(244,1080993118353317934),(246,130307833036989),(247,704545),(249,30226724568573834835542041),(253,91282754872004453815599118),(254,6936818037214422122542),(255,16644587703),(257,96768433111086),(258,9150666024530091565088),(259,1751926095852224527),(260,93469629595694),(264,13577348635934796931113),(269,8486511198430961647632),(272,72543592795049187626197024),(273,579420621525262547955529220151),(274,69521499733040088539127879),(275,97318121644078),(276,132503030800430),(277,128657893703713),(278,136347495374903),(283,1666398390298886194),(284,8043744285425212391538),(288,8670487661039921250336),(289,616562451916671906465533198450),(290,2454451369135417437953835462361122),(291,72844680538322124657705006),(292,1121520564311597170),(293,8080516178031825715357),(294,102816485367922),(295,6973711529760827613230),(296,102816619585650),(297,41209171375136679892102501472699482144),(298,102816350888050),(299,837769598330101906),(300,819754100241612915),(301,12012945463),(302,102266796662899),(304,544998784414605372),(305,196828017123363),(307,12765664863547799822362),(308,1085466478256726062),(309,8486511197880870289497),(310,106394622693016218626695200),(311,1558296054712647754),(312,193520556679200),(313,8670811982342277775406),(314,1585320401323098192),(315,8338914727845095194738),(317,981863890114265121),(322,15436292198),(326,842273747042099354),(327,56628607377455),(330,8080633280969596706963),(336,7139655797811799317943948771852313),(338,12986944724889504055321),(339,1013430876934242385),(343,747805852612901954708832616486),(346,7342846367325462467821229478600750),(347,9003029041347177382002),(348,1841990940500246534),(350,657604719426265103),(351,6369290704535133238451958136061979),(352,297140067983796383705364447264),(354,1414163272303001611),(355,6862891420187701469210),(356,4169211886128809115673),(357,9150458857853492969586),(358,7626800098753644282063944331755574),(359,1058472920454586482),(361,103911432511520),(369,1008885490965135393),(371,824250549150687278),(372,37363872909213406456434423825222731411863135125538),(373,58830382391378),(379,188022327492678),(380,12685099164),(381,53330005327897),(383,1008894287796355105),(389,9150593966938469662752),(390,8855446081556365918240),(391,1040428280677720110),(392,871582331471207838678326116464),(393,15053047625036465766440),(394,106394327572166722435547228),(395,1824012830304206920),(396,1837523629186318408),(401,9150639005135377670199),(402,1751918947952836614),(404,63225878478903),(407,7707612789455434058513330266013768),(408,62126165327889),(410,8264979077778179997729),(411,74962256090963809636040736),(414,1837523630058872904),(415,188022394642514),(417,247605841542286926641138581510),(418,284758551601791844287768707086),(419,299616250256924056167893393440),(421,127005002620974),(422,123323420558933361495900185),(423,117661167575174),(424,842268248410013742),(425,1121523314097201198),(426,183628039061574),(428,56826768709679001659074063422953193506),(429,32439284269081),(433,1058472916428152946),(434,15052993577442018517068),(435,15054128486197920202784),(436,19940732411275648207664597181636444194),(437,30226724577590380878692386),(438,72544220155519120045359137),(439,123155504037921),(440,62126366777376),(441,9150593986729276547159),(444,1058449279075696686),(447,1116995521522630702),(448,52174227224088951577941800193437548550),(450,14631403723),(451,1044962121572474926),(452,183623811153934),(453,8486511163792654278743),(454,500954136914040568625366293156229422964768),(456,8855495624451339067425),(457,1040455773099319342),(458,33798507800422718754171393896098305341902251180038),(459,8855473083357954768943),(460,1013430326775996573),(461,108210298300753607003660335),(462,1067473522573025395),(463,16107225200),(464,8560329705972183662639),(465,96723215973965198516518944),(468,1080983763846643793),(469,96723216208175473514856480),(470,183623811153990),(471,15503999111),(472,8855495628299160141870),(475,1441214007125409839),(477,53332488618016),(478,166029410254865),(479,481918149437308975),(480,3221487645),(481,53332488683552),(482,66528171720760),(483,1116992773347008562),(485,74962256307206964520648762),(487,66528037380129),(489,96722588838731328396943392),(494,614084758485990441960694620253),(495,12684034080),(496,69823804974938738677620782),(497,58829979230234),(500,1035947768780882007),(502,71032915243979706371031154),(503,3758546994),(504,14429937710),(506,62129588363306),(508,53332421509152),(509,842266599142613106),(510,282280555386464868729455443995),(511,1540297598853234713),(512,8855473039376483287072),(513,981870490875019297),(514,120410819158130),(515,4868357730336064831845895062315120),(516,117112149532786),(517,34760786755517787174002720),(519,129666444441370252142108704),(520,120410684416114),(521,981902380739747986),(522,14942295063412785479696),(523,1080993118353596618),(524,4026990640),(525,66524413354016),(528,1053944578527313966),(529,297140067983796383705297338400),(531,594281949282111827414069239840),(533,120960977551507),(534,66528238829624),(535,4766938253468644947829880236589103),(536,8634098645877205909550),(537,206724829847640),(538,1085458779393343534),(540,71032915284526946693070962),(543,9150422830153904881722),(545,432),(546,420),(547,416),(548,981870487184031777),(549,202317723639856),(560,25502195772),(561,1040455772025577518),(562,1441214007192518703),(563,103372308198059123491627095),(564,4169401058204483706912),(566,123323420558933362234458144),(567,202317723639905),(568,8670987640872774352943),(569,481941791085092944),(570,16107888752),(571,15054128497742993694752),(572,428),(573,1121523315976511686),(574,127004935594030),(575,424),(576,1121511768487010418),(579,74962256307206969016918071),(581,8634085152665811779610),(582,103372308143979643743690822),(583,8486321995566747009083),(584,940939010611021051510731014170),(585,1504258905759424519),(587,53332220182560),(589,123705394077742),(592,792356888744416792031225405472),(595,70726403676006759702839328),(596,326708295050078081655874518054824764432416),(598,986399379404070995),(601,517967289569173578),(605,1080992568462647392),(607,3959832618),(609,8486322008206566809616),(612,1121523315976626377),(613,136349710696568),(614,131951664185456),(615,63779392733266),(616,1080948033007132753),(617,8043600124601229033504),(618,1925315),(619,63778184716348),(620,106394622413788640529014816),(621,1558304301117038618),(622,100953940049995807582715918),(623,3959816224),(630,4464621029226292109359),(631,124258908258418),(632,131957167505561),(633,644076876033875985),(635,32989308665882),(636,1058470168655405131),(638,1085494517078237230),(639,68613440138141325228826670),(640,62129588273200),(641,1058470170803519535),(645,194621209362531),(647,129208120270962),(648,873778601589260334),(649,15436898419),(651,873795096142823470),(653,1058470171877269550),(656,80273945772048),(657,873799495061749806),(658,873797843311255598),(659,66195846802871445372493870),(661,8707921672960638025775),(662,842268247806033966),(663,1085468126920122414),(667,16107626608),(669,1053945129088532527),(670,70729318626414207733481519),(671,1040455773166034990),(673,1058448728715903022),(675,8670987630975223283758),(678,1585333595798052896),(679,66527366144047),(680,1080943079433035808),(681,2434171436923296868801944423374882),(683,13282196222757367775272),(684,792726452881645614),(685,136905372786883),(690,8892393607402762928297),(691,1040455770548789294),(692,1085474173093027886),(694,71031550081317865027158062),(695,1008886589872676889),(697,170435509936178),(699,129205166727214),(700,9150643509287042613294),(701,9150427327159079993390),(702,129205704024110),(708,1008886590476763169),(709,7018268385893291027796410136870938),(715,12483502138),(718,12765845020178352136279),(719,819739804778512417),(720,1085496717980950733),(721,614090803299830695214692704348),(722,1585320400987529296),(724,131957301805228),(726,1585329197751689248),(729,916146661986501892092209881143),(730,1121522766153703619),(731,33800726736819472334964161045312848277314386149382),(732,9150553436740913930298),(735,129207784317098),(736,118207298977846),(738,950359589014364275),(739,8265015123622930792481),(740,569488992209825838493642186799),(741,12683968544),(742,3758546982),(746,124808731189362),(748,134155586650226),(749,134154512908402),(750,170979964411974),(751,8855491099954480889904),(754,15033639008),(758,13724918087124272185396),(759,1121520566325100658),(760,136905640812658),(761,7158183480143924740210),(767,9150666053128802877545),(769,463901001343385614),(776,62129386946608),(781,2089335806503787954636727718780943),(793,1117015867520909405),(794,14315123789751604543522),(798,15089887040847405711394),(799,3449143),(800,123707608768654),(802,3547451),(803,544997681010171936),(804,124806650757288),(805,1630361895557619754),(807,1053962723757604978),(810,123155772473377),(811,3350811),(812,1396182408629633049),(817,14794739135668052885538),(819,3187043),(820,1012669108237898796818969673760),(823,12322934004627232448586),(826,1062978720179241074),(827,3350827),(828,6973639401789924311054),(830,11807033199947459985440),(831,62126433886240),(832,3547439),(833,2271877479334687806636249575604240),(835,873801144060657778),(838,103366643572850),(839,3383607),(843,3547447),(845,3350841),(847,16644964449),(849,1017928977057505394),(853,517946946456313882),(857,3547457),(859,1017933926604423282),(865,4026925088),(867,74961665939322519102947388),(868,12618608894186114187351),(869,9798991973),(871,126453636186214),(872,1053921485226065969),(874,15089945614031377539106),(875,3514703),(876,1117016966630621298),(879,131956428898385),(881,1504255606821888014),(882,614085967264501865862003212471),(883,13208413748962376736809),(886,66527433523256),(888,517970588104065111),(890,3514715),(892,131951194325104),(900,136349240836216),(904,8670987648570161209459),(909,136351656902713),(911,128652659441770),(915,3416427),(916,3481963),(917,30789479956497),(925,96768432914478),(926,4868347803239040374848102160785440),(928,96768431890447),(929,16376160370),(931,3449203),(936,15705358563),(939,614054529363309102598229131288),(946,53332421574688),(948,1116999372497895558),(950,96768164479022),(951,1116992773347049504),(952,2028466291749516060052333485178886),(953,1121520564580032626),(954,1040449172808024198),(957,1117016964482875506),(963,15200626076826045120544),(967,1040455772226789511),(973,684627416702001181),(974,8671014676764995158130),(994,846779546565165170),(1001,8338770595064497520754),(1004,1017933924859535474),(1007,16375767154),(1012,93468018745393),(1014,1585320401255899168),(1019,96722330548270654896406560),(1022,916150591327488634579128811570),(1024,119856566419546),(1026,123155101302880),(1028,58830046847058),(1031,175925820325920),(1033,1116999370014769266),(1036,842273747041992818),(1039,1053962721878499375),(1040,8634062632472544428147),(1044,1116992772810154000),(1045,1585329197751664672),(1046,1657386792527863855),(1047,6936818044912748806259),(1049,896341132625904374340834295882),(1053,126454307012669),(1060,6899902032168378056819),(1069,8265105217604838694970),(1077,8080637785666051260531),(1096,1666451723256750181),(1099,7261716727097430492021553269448794),(1102,8338910223695779127410),(1106,7342826558471408634656740676034656),(1107,981863890114289680),(1114,61146921975065661993044060364001869858),(1129,8855446063957603205152),(1130,131951865233469),(1138,1117016414861140025),(1143,517946396431958042),(1144,175925820260384),(1146,544988887400505424),(1149,136352462463110),(1150,9150621011627119288416),(1151,7248511035),(1158,3383599),(1163,123155772538913),(1165,1121525514999529642),(1166,4169401060403506962464),(1167,1013416581404254365),(1169,3481959),(1174,517964540790104090),(1180,1441214006924009504),(1182,12765664862997775466522),(1185,12617998483),(1187,15839617219),(1190,4464621025927287398432),(1191,1008906378532036633),(1194,175925820325936),(1198,1044962122311319752),(1199,107212048482320),(1200,3758489632),(1201,11806997156850347401248),(1202,117657543163990),(1203,100065357119542),(1205,3514721),(1206,1540294301392265303),(1209,30789479899153),(1211,8855446079357343432762),(1212,8264961083726608728111),(1214,62126165450784),(1216,594245071879327059109264850984),(1218,4026990624),(1219,3481903),(1220,62129588371516),(1223,1585320401255989280),(1227,2629943),(1228,1441218405239021600),(1229,3449175),(1235,63779258589244),(1236,62129588412464),(1238,1117015865104793657),(1241,873801694353555610),(1242,102814740168794),(1243,1657386792460754961),(1245,1116994974383554617),(1246,3383631),(1250,128653330300989),(1251,15503745190),(1253,1499222),(1254,8634112177563386011744),(1255,508963388580306958),(1257,3481969),(1259,123159933321309),(1260,129206173802669),(1265,120410080493651),(1269,96723216208173269390852128),(1275,13872496536165609562167),(1277,8855446063958139985952),(1280,14020070494803673833564),(1281,11142315338119445266446),(1282,1117021357562339383),(1284,136349642858551),(1286,1441218408795824169),(1287,6912933975),(1288,120960977617083),(1289,1396172513092231215),(1290,13208332681418425950255),(1291,36574175471412439178207279),(1292,1504261105521393678),(1295,1053962166686457949),(1296,136352528539703),(1298,465522895143708307142464802077541291606022),(1299,1117024661197946937),(1303,15034146912),(1308,986390583378493498),(1310,131951059410991),(1311,170435509944375),(1312,87971266175022),(1314,1657386792460615728),(1315,3449191),(1317,247724370334842905),(1319,131953543487632),(1324,91268995489841),(1326,16711704672),(1327,136901748514995),(1328,8080367511959618904096),(1329,1657386792460615727),(1332,85771571142672),(1333,130306826453197),(1335,9150639005135377129515),(1337,13020586118),(1344,72543814282076662012780625),(1350,127007620407462),(1352,175925618802717),(1353,120409141239986),(1355,8855491099955487432747),(1356,1630365194696540234),(1358,1842027227269890082),(1362,1859767),(1363,1693419987324829721),(1374,12987052816778924843040),(1375,1585329197751697440),(1376,9150422813660022513722),(1377,1121499123901980838),(1382,1085496717980688557),(1384,1253462),(1385,1445722004530806822),(1387,7895909108658951815200),(1389,235850613473294),(1390,106393515591103980252037152),(1392,1008908581313396769),(1393,32989040082969),(1394,8855495625552462184620),(1395,8855491120853322301482),(1399,1441218405171912736),(1401,3514711),(1402,12483526717),(1409,1080966171660525626),(1410,8855495625552529277082),(1412,8855495625550381531290),(1418,481918149437284378),(1419,1693419988063158328),(1420,1666430276538884178),(1423,127008761258150),(1425,1080949679992873053),(1426,981868287690743863),(1428,96723215838844014482128951),(1430,136355885252797),(1432,8486511180284925698087),(1435,1414162722278776874),(1438,1117015862554853409),(1443,129207784546474),(1449,123155772080189),(1450,1058469622188712090),(1452,1504264404458881038),(1453,481917599413043247),(1455,120409074057386),(1462,1040455773099180166),(1465,128657559011482),(1467,1008891537675518010),(1469,8634112156672665083962),(1471,106664104763526),(1476,5839142982),(1477,119857237205085),(1491,508960090381312032),(1492,13020618923),(1497,9150269687976640061527),(1499,1117015863091470423),(1500,15705268371),(1502,1117015867252736089),(1503,10738679943),(1509,1080963972637270070),(1510,1062978719844090060),(1513,120410617364573),(1521,1080993118353195178),(1522,8486466127797655748697),(1526,7896044216647773003834),(1538,1711429987989159965),(1543,1761304),(1549,1499160),(1550,1396179110363332663),(1561,67706708771828323725033504),(1562,8265123215512351850589),(1566,9150620988537844391975),(1571,118210520506521),(1581,1558330690402746459),(1582,873801144329461894),(1586,9150593952648576835612),(1591,9150593984536695742522),(1595,873801694353555613),(1597,12322934004627232448526),(1599,684627416702722105),(1600,1360149213027319846),(1605,7158183480145871061126),(1606,102814740168732),(1608,1116995522328051832),(1620,986394983640031392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576997 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17845e68333056d 0xb9447f84d70b26 0x21b446288b70c66 0xa0400a8165009a) (w 0x24000801d0a1e 0x12645df4015805e 0x55420885031026 0x4400a80f50872)) (q (w 0x143c048802f0216 0x560008281003a 0x1aa437d8abf0fed 0xbe413f81050522) (w 0x1fc070829503ca 0x40c0ca85f504ba 0x2426481590a7e 0x8f40d9401d89aa))) (q (q (w 0x9c436a8364805f 0x217c4698b03032e 0x1bec3f7886110d2 0x11ec061404d820a) (w 0x159c1d681950676 0x2bd403382310dbe 0x8f447782c3018e 0x13542fc8529009a)) (q (w 0x1ac0d2825f035a 0xc000862917c6 0x11e436b84430c8a 0xdd426a836d002a) (w 0x1ac0d2801d0b0e 0x18a45f185a90a56 0x761408001002a 0x10ac238853f0321)))) (q (q (q (w 0xe0c5a38711082e 0x76000801d0b42 0x161421b819f0c25 0x40c04284a3093a) (w 0xe1c1a4809f032a 0x13540ac856306a6 0x174c06389e280d7 0x11143a3823d11de)) (q (w 0x1eac14c801a80eb 0x1614623807510d2 0x2428284d5035a 0x184c29c844e80ff) (w 0x174c14885e107d6 0x141411e8c1d0b9e 0x11143a384430d2e 0x2bc29287e8810b))) (q (q (w 0x21a442f8b03032e 0x192403f80850fde 0x14a423c8af300d6 0x564004801d0bf2) (w 0x1ae00084d5002a 0x21a45818215032d 0x27ec042807f8fde 0x14a4004815900d6)) (q (w 0x426a80150bf2 0x161403a406b803a 0x6a03ac505035a 0x14a4434804d0526) (w 0xbc00a85f90002 0x1d1c26a856b06da 0x13c44bb402f888a 0x83c0e3404d89aa))))) (q (q (q (q (w 0x1aa42f388f1097e 0x110c34b81d9020a 0x8f42e983f70b9e 0x16da042c4450e8e) (w 0xca41808293052e 0x11143a384430c8a 0x174c1fb8085047a 0xbc026823d03b2)) (q (w 0x110c22286970e8e 0xbe001801d0a0a 0x13600a862900d6 0x217c08c80d30f99) (w 0xbc004807510d2 0xe0c196801d0b1a 0xd2c51c402f809a 0x11143a385d3047a))) (q (q (w 0x16041f5849f0002 0x14140178a6b074e 0x1ae0268383003a 0x1d1c2e9882d0199) (w 0x27ec08284450e6a 0xe74535800907d6 0xa04035802f0b26 0x18a4026801d0a0a)) (q (w 0x12cc42e401d802a 0x904186402f90be 0x22a2035c01d009b 0x45e685b30722) (w 0x11143a381ef128e 0x1ac08e85a9003a 0x19c06384f680d7 0x22a422482e504f6)))) (q (q (q (w 0x16cc0c984be80eb 0x7bc222874700ea 0x13408e8085847a 0x1ae00e800100d6) (w 0x1d1c054840b1165 0x77204bc23d088a 0xa5c16182c50276 0x2a402483010526)) (q (w 0x1a5c322874703b2 0x8f40f78443088a 0x83c1498130813f 0x2742558815035e) (w 0xdc43f684bf09be 0x27ec186823d012e 0x41437d84430ad6 0xabc0b08556812f))) (q (q (w 0xd9418b86770e42 0x18441bb859b08ae 0x12ac41685a504ea 0x2174581802f042a) (w 0x224404f886910be 0x1d1c04b800903de 0x111437d87350d02 0x15ac03581050886)) (q (w 0x542fc80010a52 0x7600a8629003a 0x87c06b80670f11 0x4640cb87cd042a) (w 0x1fbc434885f1606 0xc641ab803a80d7 0x13c43df403b8d9a 0x1354120837106b6)))))) (q (q (q (q (q (w 0x5429485f900d6 0x25c026406b8002 0x13600a862900d6 0x1ae26a84f115c1) (w 0x2a4161813b0729 0xa4c14b81d9058a 0x1a5c32287470602 0xdb422184450092)) (q (w 0x1ac11e81ef0ad6 0x13400e81cf0a52 0x54314800109aa 0x9bc2d984f880d7) (w 0xb9425583f30c46 0x1d43b186f50e8e 0x7bc0828479088a 0x16cc2c84075847a))) (q (q (w 0x11140428747070a 0x70408e80751152 0x1340f7801d0002 0x8fc2e9407580d6) (w 0xe8432b850501a2 0xdf4133854506ca 0xfcc13a85bb06ee 0xbc10a81150956)) (q (w 0x21a442f885d1606 0x1bd43a3809f1122 0x11e422286fb0e6a 0x15ac1408075020a) (w 0x740a880010a52 0x1ac02681ef0012 0x5431580150c52 0xbe20485ee803b)))) (q (q (q (w 0x654119841109dd 0xa4c14b856703a2 0x137c230880f0416 0x1aa4287856b05ca) (w 0x110c32281050ec6 0x164c0e08674809b 0x11c01785530486 0x7440ca813d015e)) (q (w 0x82c14982970ace 0xb9426f8461101e 0x1aa43b18645009a 0x17e42b581050886) (w 0x244025850f00fa 0x741408001002a 0xa4c31e846c805f 0x118440a820d041e))) (q (q (w 0xb941b884df101e 0x1bec3b1807f04e2 0xc4fd81050d52 0x17e4294802f0132) (w 0xa040008015003a 0x14aa017c0150c56 0x26c1b7404b8b52 0xebc2e383631482)) (q (w 0xa0400080910a1e 0x18ac017810b003a 0x544025404d802a 0xe0c081856100ba) (w 0x24428784390a06 0xccc0ab8ae48097 0xfb40dd841304ae 0x2c217406b8a1e))))) (q (q (q (q (w 0x134025850f00d6 0x400a802f0012 0x54314801d0502 0x17c3f485de8003) (w 0x26dc0998789035a 0x2194433886910be 0x5600081050e6a 0x1b7a00ec48f11c1)) (q (w 0x35c163402f81fa 0xdd4256404b818e 0x5b4191404d8ba6 0xa043fe8487003a) (w 0x110c34b81050ea6 0x8f400084450e8e 0x1bec5e98abe803b 0x141c2e983eb020a))) (q (q (w 0x1ae11e84450e8e 0xa4c075821901f5 0x1ac1948401025a 0x129c0828735027e) (w 0xd74249406b8bf2 0x2604341832506ce 0x18d431e841f00f6 0x6dc3558293052e)) (q (w 0x6c413885d30b9e 0x137c28382e5101e 0x74035881511ba 0x1b5c08286fb0d52) (w 0x2a4223872708f2 0x12c25384450e8e 0x7600a8001047a 0x2734419804d11fd)))) (q (q (q (w 0x1d1c025801d0976 0x42238727088a 0x19a00ec015047a 0x229c35589d7018e) (w 0x1cd44db82e5174e 0x400e84a7020a 0xbc1fc404b802a 0x12c20388b30442)) (q (w 0x400e84a70502 0x7425388a5002a 0x42238727002a 0x5e0638016802b) (w 0x760048bb91042 0x5e08580170211 0x13c02f86df09b9 0x2423c86d7002e))) (q (q (w 0x400a811d003a 0xa042438328802b 0x266415f86aa803b 0x110c32281050d52) (w 0xda017c23d0002 0xa04315886d1376 0x7400a81050ea6 0x5600a862b0002)) (q (w 0x285454c83b903f5 0x2dec433886902d2 0x291c221868110ca 0x42238727088a) (w 0x6d425f401d802a 0xa2a025c23d006f 0x8f402588db02d2 0x110c34b8015003a))))))) (q (q (q (q (q (q (w 0xa6c11640158002 0x17c171401d8652 0xfbc14d8708809b 0xa041e3823d0136) (w 0x28e4186406b847a 0x1eac09380a11482 0x6c4db82990f12 0x219c082873510be)) (q (w 0xcda00dc8690002 0x80a00dc01b0c56 0x12fc10581ad0ae6 0x8f4221869709be) (w 0xa9c28040758036 0x28041818451094a 0xa0443683cb087e 0xcd408287630216))) (q (q (w 0x21a4000886700ea 0x1ee03a83350c56 0x1d400b806100d5 0x1d419a862b00f6) (w 0x1ae09d8138802f 0x1d62ca82ef1169 0x24e433f86470526 0x1fbc4338869042a)) (q (w 0x1cd435480150a52 0x560008017020a 0x1ee471821513d5 0x8f4054840b11c5) (w 0x121a03fc4450e8e 0xdc03f40858c56 0x400b8015047a 0x1fe1f98808802b)))) (q (q (q (w 0x854048c5df10bd 0x25e4348001002e 0x2804108838f0489 0x25c315886d1376) (w 0x21a410a8a630b2a 0x1cd4140886110ce 0x1a0403581050ec6 0x25e00b80010886)) (q (w 0x400a80370455 0xde04b823d002e 0x1aa4140808512a9 0xdc04b8001020a) (w 0x191400a809702b6 0x5600b84430d2e 0xf0a00bc4250bd9 0xa5c3b1836b065e))) (q (q (w 0x19fc08283db07ae 0x191c10a850112fa 0x1fbc00a885f0b2a 0x21a4000886710c2) (w 0x18ac43640378036 0x21a400d80370c8e 0xde51f84208037 0x39c3c4808580be)) (q (w 0x219c2ca82811376 0x1cd434b862b0002 0x21a408e81050886 0x404840978036) (w 0x2464348097042a 0x1541ea85710711 0x5c204cc3bd01ce 0x6c04b80910c56))))) (q (q (q (q (w 0x133200dc0010fde 0x121c4074091808e 0x414081050d52 0x13401b40978036) (w 0x114c17440378002 0x125a026c36508ae 0x12ac25b85b10076 0x154c36a8423096a)) (q (w 0x137c2fc813f174e 0x1d8c23084790dae 0x125a01dc2e5020a 0x294001804d09a2) (w 0x238c3df8271008e 0xa5c230803b102a 0x261437d87630526 0x400a810506b6))) (q (q (w 0x6c172862f0bf2 0x400d8015084e 0xfba01dc62f0bf2 0xc142a9809d846a) (w 0x16544c484e90a02 0x1d8c1728461027e 0x46c0b58091020a 0xa4c04e409f8456)) (q (w 0x22e446084bb06d2 0x276115809f1006 0xe0404fc1670511 0x18bc2fc809c8153) (w 0xec00080150036 0x2760b183fe8077 0x25e04b862b0075 0x33644686471129)))) (q (q (q (w 0x422186970109 0x87c20a8148810b 0x255450681ab0432 0x1aa407482e508c2) (w 0x2f605e87630ea6 0x1e041e784bd0009 0x10642308429043e 0x2bd44c489a70356)) (q (w 0x2840a08085017a 0xa04243803b09c6 0x1aa4191801b027e 0x4143b187530e6a) (w 0x1482002c001012e 0x29642f085db0112 0xb944aa89a7043e 0xfbc144823302be))) (q (q (w 0x2400a80050446 0xc8c00d8281090e 0x110c34b81050d52 0x1ba002c001012e) (w 0x121c00280850122 0x18ac04b80010502 0x4343f040058076 0xedc00d406f8f7e)) (q (w 0x21600281050d52 0x142c01e809f0685 0x83410780c10cce 0x2cdc25f854f162a) (w 0x2a5c47582e516b6 0x121c04288cf11c6 0x1a5c00d80150502 0x110c340806b0c8a)))))) (q (q (q (q (q (w 0xec31580050002 0xa0c1038a02800b 0x1b0c1df80c10476 0x5614984430d02) (w 0xefa00dcb7b0071 0xe6194823d0602 0x10fc42f85b918dd 0xb94017403b8502)) (q (w 0xbe00286290076 0xbc0f7801b0239 0x6e0008445148e 0x6c0258335005d) (w 0x18b4000802f0456 0x18b4002401b800a 0x30cc30c842c805f 0x26ec4cc85971582))) (q (q (w 0x414354828110da 0x14314803b90be 0x18a4002404b805e 0x9dc0268002810b) (w 0x135c31088b7096e 0x85c331874b002e 0xa5c2b482530f3e 0x20744628b290526)) (q (w 0x2bbc26f880f112a 0xa041d582e508c2 0x1aa400d8751000a 0x12c00081050ec6) (w 0x1431680050c52 0x203c40e80148037 0x1d8c172846115de 0x408286a90756)))) (q (q (q (w 0x18a400d804b0502 0x6f4436401b800a 0x2cf2025c01b023a 0xa6c5048a210ad2) (w 0x1a5c01bc005006e 0x13ba026c01b0886 0x240dd80918112 0x22f42e488e0812f)) (q (w 0x1345ad8305051e 0x7bc00285ab0096 0x21400d80010456 0xea00dc0050c5a) (w 0xf72025c0050c5a 0x135c31088b7094a 0x198a026c1050ec6 0x5c3cf874b042e))) (q (q (w 0x94c02688950ad2 0x20745948293052e 0x2bbc26f880f118a 0x1d8c35482e508c2) (w 0x12c00e8005020a 0x203a00bc0050c5a 0x235c40e82e5002a 0x1aa41d5803b0836)) (q (w 0x5c1408001020a 0xda00ac0050c5a 0x5422186970c5a 0x27432c4017800a) (w 0x2bcc2218697053e 0x8341ac401d88f2 0xee54e8312806f 0xd7c01d81610511))))) (q (q (q (q (w 0xdc20c861911ea 0x11e457984430d2e 0xa6c30385eb13ee 0x217c42d81050ea6) (w 0x14a42d587ef10c2 0x7bc00480050036 0x2a201bc015002e 0x1c3401ec50b007a)) (q (w 0x2c54230813d0c7a 0x12fc59b820d041e 0x6d40248b5b05ca 0x6c294829b006e) (w 0x191434b81050ec6 0x411580170886 0x199c01e4037802a 0xc14106820f162a))) (q (q (w 0xb9459b80390182 0x235c40e8a6f16b6 0x14a4115803710da 0x110c32286970036) (w 0xbc00b80150002 0x1d2000c0050c52 0x5142ec400584ca 0x7a00ac743028e)) (q (w 0x6e05b80178002 0xfe41c682850715 0x41439a86fb092e 0x2fb2017c4790dae) (w 0x60c05189c707a6 0x1aa41e88497005e 0x15ac00d8003020a 0x8743344037802e)))) (q (q (q (w 0x115c01789a9067a 0x98c0168abf08de 0x1bec39a8a4707a2 0xc1c98105088a) (w 0x5c01b80c50036 0x203c1488522806f 0x5c01b85368073 0x2edc55387b4806f)) (q (w 0xf646288fd0146 0x1aa405688790071 0xe6423885f020a 0x1d5a01bc001006e) (w 0x994637845b05c2 0xb44a686110336 0x41e8897d0cfe 0xdc10a801b0006))) (q (q (w 0x152c34d82ac8093 0x1844152819706ca 0x9943c383d1005a 0x1cd4225897d0cfe) (w 0x1a040358215020a 0xb623c844312d6 0x6c00180490bf2 0x5c29b80370002)) (q (w 0x2fb201bc03713f6 0x125c01784510942 0xc08283d10d52 0x5c051801b0d3e) (w 0x924020815c805f 0x60c287807d07c2 0x2cc2188b6c8083 0xbc0c180ad0082)))))))) (q (q (q (q (q (q (q (w 0xdc00d80170d3e 0x17e4000802c805f 0xbc00d80030d3e 0x6c29b88508037) (w 0x401c401b8002 0x6c4fd402d8036 0x2ecc507401b805a 0x28c05980ad0d9e)) (q (w 0xb600b80b70006 0xd042338be50d91 0x18437c402f891a 0x200201bc0470eda) (w 0x18ac016403992da 0x2b4291402d8036 0x5e0ff80168083 0xb4083801b0c56))) (q (q (w 0x6ea00dc01b0c56 0x28c00f402d8466 0x2b42b740498002 0x12e05980a302d6) (w 0x5c3158001003e 0x1194231404d8036 0x41403882e50d52 0xc840248bb318fe)) (q (w 0x3c009888d0636 0x13442c81ef112a 0x12600d8001003e 0x28c3d7811b14b9) (w 0x6c000801f0092 0x9c41a6401b809a 0x1b241a08be48093 0x25b43dd404d891a)))) (q (q (q (w 0x18a400b406b8f66 0x2ef453040178036 0x6c046812080e3 0x5c4208879001e) (w 0xaa460d40758002 0x22542a284590dda 0xc03a855b12ba 0xc9c190801b016e)) (q (w 0x5c43c80011082 0xaec000c01b0c5a 0x82c1e08020802f 0x1d609988e08037) (w 0x239c2ff8a05162d 0x1f60828753109e 0x2dca03ac07511d5 0x409a82db0b8a))) (q (q (w 0x2361268000810b 0x204ec2f30001 0x714000409f8386 0x2f634380008153) (w 0x2060c0e50001 0xb4400040d181c6 0x35606a800081a7 0x206bc0df0001)) (q (w 0xb6400040df85aa 0x38e16b800081c3 0x2072c2db0001 0x6fc00040e784a2) (w 0x3ae12a800081d3 0x2076c2f50001 0x1a8c00040fb936a 0x4463208000820f))))) (q (q (q (q (w 0x208ac4ff0001 0x2c24000411987f6 0x47e3b98000823b 0x2dda090c9b30001) (w 0x146c0004127802e 0x4c61a88000825b 0x2099c1870001 0x120400041398f8a)) (q (w 0x4f63e980008277 0x209fc17d0001 0x149c00041418fb2 0x55629680008293) (w 0x20accc8b0001 0x3234000415b9922 0x58e48f800082c3 0x20b2c1fd0001))) (q (q (w 0x14ec000416798ee 0x5b629e800082d3 0x20b8c8190001 0xde40004173905e) (w 0x61e2a1800082fb 0x20c8ca110001 0x92c00041938a8e 0x66e6548000832b)) (q (w 0x2520cfc24f0001 0x207c0004017802e 0x6864a18000812b 0x2079c0f30001) (w 0x297c00041ab9586 0x6c61238000835f 0x20d9c8490001 0x2a4c00041b5959a)))) (q (q (q (w 0x6600c8000836f 0x20dec56d0001 0x9cc00041bf83d2 0x70e44e80008383) (w 0x20e2c5770001 0x15e400040938126 0x22e0458000838f 0x20e7c57b0001)) (q (w 0xdfc0004135826a 0x75e2be800083a3 0x20eccb5f0001 0xe6400041dd8be6) (w 0x7a61f8800083cb 0x2040c0810001 0xec400040f781ee 0x1ce039800083d7))) (q (q (w 0x20f8cc5d0001 0x5ec00040d981b2 0x7d6146800082f7 0x20c6c18d0001) (w 0x1a3400041a7834e 0x60e6800083f7 0x233c46080430fc1 0x89c2ac41cd902a)) (q (w 0xacc0ba81aa83fb 0x6c4289807282eb 0x1ce054818702e2 0x37c17e81c5029d) (w 0x3040a4803f0266 0x2a4297819500e6 0x2c405c814280e7 0x2e604488208163)))))) (q (q (q (q (q (w 0x2c60398b730162 0xb9c11989cd046d 0x2c40e780e50406 0x1cc31484450e8e) (w 0x39c09e877a8163 0x172c07140c18c52 0x82c01f82290266 0x1cc3a880c10162)) (q (w 0x9844cc8850807f 0x2c616e80e080e7 0x2b9a060cbcb09a5 0x22ca099c1ad0152) (w 0xe34415413d912e 0x656289812c82e3 0x2a720d8c2f10041 0x266428384770dce))) (q (q (w 0x1ffc45588af1162 0x110c3598845116e 0x11fc49181050df6 0x3a406c814283ff) (w 0x61c04381b28403 0x2dca103c0d10152 0x7a410380d10172 0xbac1a388e68173)) (q (w 0x36c2d581ff07e6 0x224408286fb0006 0x7a40ca84450e8e 0x22f44b688a881b7) (w 0x11144cd80db03ff 0x36e0f480b90006 0x81e0f483e90005 0x81c1b984e700fd)))) (q (q (q (w 0x65406d822b0006 0x266c0ff80b903d2 0x7a400180b9088a 0x6f403081a680ff) (w 0x11642658bbc8173 0x1b642088a6103d2 0x1d440f480030d6e 0x36e03f80d10172)) (q (w 0xffc0ee80a10f69 0x1114185899b05ba 0x231403f81e90006 0x36c45e834103ff) (w 0x36e06881e90006 0x424103cbb90b11 0x34405c80db0216 0xf7c07140db80fe))) (q (q (w 0x28438d83ef0466 0x56c61a8abc8423 0x2ca20adc0d701aa 0xb744cc81cf16fe) (w 0x1aa403f821103ba 0x2ef41e1407f820a 0x3540ad89d70142 0x1bec001801f00fe)) (q (w 0x1fe0f480db020a 0xd045a980d503fd 0xc03f88bd0616 0x42c17f407f83d2) (w 0x6320e7c07f02b7 0xf8c07d418d838a 0x168a0ffc0c702c2 0x7fc0508029086a))))) (q (q (q (q (w 0x17c06a89d703d2 0x44c02f818d0456 0x36c0e780d501ae 0x17943da407f80fe) (w 0x11e41a08af307fe 0xc03f88bd118a 0x1d4c01e407f83d2 0x1a7c08281e91132)) (q (w 0x1fc068803f0a6e 0xc60598030807b 0x69c0c3806103e1 0x14c42fd84ce807f) (w 0x141c49183f30de2 0x1d4445f847f0386 0x226445e83411152 0xfc059812681b7))) (q (q (w 0xf401888c501b6 0x1fc025807f03d2 0x144c0c9891a8063 0x34401880a90172) (w 0x2145dc8142807b 0x76201fc03d01a2 0x2dcc05e84110286 0xfe01e80d1007e)) (q (w 0xc5c4822514c1 0x2845b983eb00ff 0x3440f4803d007e 0x2dcc1f582f6807f) (w 0x22f4001834101a2 0x36e0f4847915e6 0x36a0c9c2dd0581 0x2e201fc03f007a)))) (q (q (q (w 0x116c1f440db832a 0x8465bf80e4839f 0x11e45798a7300d6 0x7a4001803f039e) (w 0xe601c86ce8427 0x7a404d80bd0375 0x2ec0758090842f 0x1d440f48213042e)) (q (w 0x1aa048c03f01b6 0x1d941d440eb839e 0x2843148add1502 0xc408280910df6) (w 0x24601f81e90006 0x354054801b0a2d 0x99a00dc09101ae 0x35406380fb186a))) (q (q (w 0x284075421381ae 0x24b405087b281d7 0xc0e7821313ae 0x24406a80c7007e) (w 0x73e0f484790dea 0xeec1e180a11501 0x18a40dd89d7017a 0xc400d8751039e)) (q (w 0x35c06a803f03d2 0x68c454401b8122 0x22fa048c8bd0682 0x22e406d80e10326) (w 0x18a409988c11006 0x17e40f480030122 0x36e01f801b0062 0x275c2458b530921))))))) (q (q (q (q (q (q (w 0x1d8c06d80c701aa 0x4cc23c81050dea 0xfc00d88a90c52 0xf4103401b8062) (w 0x6c08580d10212 0x56c0758212807b 0x24423c8af30dea 0x6a01fc1e90006)) (q (w 0x604087409182b6 0x2f40bb80a10052 0x1d4408f81bb01a6 0x7a4089805f031a) (w 0xc400d803d007e 0xfe04880d701aa 0x22a40e283e30455 0x35401f81270fae))) (q (q (w 0x6c01e8091018e 0x2ea40d781d88037 0x6ac10081f4807b 0xfe4c28291015a) (w 0x3840ac80e901b1 0x6c018803f05ba 0x1841098964807f 0x258437a820b0e76)) (q (w 0xa4406b81e908f2 0x8e40f385168123 0x80415880910272 0x7a401f80d70082) (w 0xc400d803d02ea 0x38a00dc01b0096 0x1d403982dd1632 0x1d1c08286a900fa)))) (q (q (q (w 0xc61f5862d088a 0xf626084050939 0x7040df85d503c9 0x9410181e704d2) (w 0x61c0be8135037a 0x9600d80a9034e 0x1cec104819d02b9 0x52201fc1350262)) (q (w 0x2142020c5130b7e 0x1ce42a884f04c2 0x1b203ac2f11309 0x144c020817d0c5a) (w 0x692020c0a90036 0x1b6074814303fa 0x2145b981ad0061 0xc600d80d10082))) (q (q (w 0xb741cf826103a1 0x1f40908bbf0212 0x10600d862d032a 0x4944728a9100d1) (w 0x4f42ce80410252 0x1aa43a986f51246 0x1f4082847908fe 0x6c01881950c5a)) (q (w 0x1be2018c1e90006 0x18429086cf139e 0x3440848bb9009e 0x239403a80208083) (w 0x943168041024a 0x7a4001801b01a2 0x7140a340258062 0x2e409680d70083))))) (q (q (q (q (w 0x1be2034c0250062 0x42429086cf09e6 0x1d6094809b0142 0xc2203ec2cd10a1) (w 0xa1c11980e305ba 0x1d4c03a871b00fa 0x110c08286b30d2e 0x18b400d81e90006)) (q (w 0x52c11c40918036 0x28405cc14d029e 0xa1a069c0d703d2 0xb62218697005a) (w 0x4143a9871b00fa 0x9401881e901a6 0x24406b80690ea2 0x1d2012c01b0c5a))) (q (q (w 0x6c0f480030c5a 0x2ee402680968063 0x11e457980310b3e 0x18453981870ea2) (w 0x7a4001810903a2 0x4b2012c0250216 0xfcc04140318082 0x28407d871f08f2)) (q (w 0x31c0f4800301a6 0x9406880d70062 0x1d4438d802c8083 0x11e4579801f005e) (w 0x9406880d70062 0x18ac0f480030082 0x2c9419840258036 0x8c2016c8b30f22)))) (q (q (q (w 0x2612017c19f01da 0x2ea401240318162 0x9405981f101ca 0x10406b812e8083) (w 0xe44e54025804a 0x18ac01240398166 0xfd43c8401b8036 0x266447540258da2)) (q (w 0x24c012404190a2 0x266403940258f32 0x38401f82dd03a2 0x1c01384fc807f) (w 0x9e0f685c2800f 0xad2026cad31331 0x22c43c888b30b2a 0xbf405e80de80d3))) (q (q (w 0x1d616e876e80e7 0x45403ec02b0331 0x269a041c0610316 0x7443ef82230bc2) (w 0x26c317871b0222 0x50c023801f03d2 0x2040ee82dd0152 0x77417e801b01d2)) (q (w 0x3a404081a50106 0xbc07040838036 0x19e0a8802f80ce 0x132048cb530d8d) (w 0x79c119820302be 0x5cc0c3801f05ba 0x20c0f480f7038e 0x1aa401f404d8036)))))) (q (q (q (q (q (w 0xfe041804d020a 0x534026c09b0089 0x19c01f810b1482 0x20c1a581e901ee) (w 0x4640d4403f8036 0x6c041834b007e 0x1061d18040807f 0x42c08487df0a49)) (q (w 0x126c08286a90082 0x59431782dd04fa 0xfc0a981570102 0xd2c0a6403f8036) (w 0x10606b801b01d2 0x454068807d0471 0x6a41a5818b00c2 0xfc020808101ae))) (q (q (w 0x1ef2033c1e90036 0x1a44b0810d0c96 0x293c03280a10e36 0x82c23f872900ce) (w 0x62c0d681150a0a 0x840d4834b00c2 0x35c020808103d6 0x6c01f80d101aa)) (q (w 0x1b7c56d8478807f 0x18ac1ba804f00be 0x3a40b989d9034e 0x1860f480f702ae) (w 0x1f5a032c05f02a9 0xeec45f88c1180a 0x21401786df13ae 0x18431581050ec6)))) (q (q (q (w 0x3a40208151007e 0x6c0f480f700ca 0x534076804c805f 0xd2c032802f01c2) (w 0x6c07b80e90082 0xd543b6402f83d2 0x11e436186d70416 0x26c1b786df05ba)) (q (w 0xcec015814303ba 0x6941a9847d02f2 0x6c017803f0c56 0x1f7c288402b81d2) (w 0x13600d805f061e 0x4143b1821f0049 0x52012c47f0e52 0x940238037030a))) (q (q (w 0x5600d820b009a 0x960858a410ca9 0x5ec16e80150d86 0x47c2f881650a0a) (w 0x18ac0d6802b02a6 0x6c01781eb007e 0x4640a280e4802b 0xbc00d80150696)) (q (w 0x4cc36f83ba802b 0x3444eb806d0caa 0x35c01f80d50c56 0xea456b402b802a) (w 0x284099891700ee 0x50c015813b07d6 0x275c06b80c703d2 0x354017862b01a2))))) (q (q (q (q (w 0x1ca015c03f002a 0x104015834b029e 0xbc00a80d501ae 0x1c6c01840158036) (w 0x7a407b80e90136 0x38407680448057 0x340a6802b0136 0x3a402080650c52)) (q (w 0x6c07b815702a2 0x7ea006c01503d2 0x50c1968a8d004e 0x8a427e8007069e) (w 0x3a40d281790abe 0x34314801103d2 0x462003c0150036 0x1c1a582cb01ae))) (q (q (w 0x5400686290036 0x26b42b484d8800f 0x25ac16e89850e36 0x59404e862d08f2) (w 0x1c0f4800302a6 0x9400a800d0c52 0x343168165013a 0x1e0038153002a)) (q (w 0x122c32a840f08f1 0x18b44eb81850066 0x34406a80d71026 0x18a40088007018e) (w 0x6c0018015001a 0x2cc3ba400783d2 0x7a40038183015a 0x261c0fb40078036)))) (q (q (q (w 0xe6c17b400d88fe 0x19fc39a80048023 0xc22002c10512fa 0x83410782a1153a) (w 0x5635486fb0092 0xb7406f81a10285 0x6e0f880070cfe 0x96462898f116d)) (q (w 0x6ca013c22f0b85 0x18c084402b8286 0xb7433f8046805f 0xb742a8403181c6) (w 0x38a019c25901c6 0x320201bc1d90cf2 0x28407583111662 0x1c0d9802b035a))) (q (q (w 0x11e44b58af3087a 0x68201fc4430d02 0x253c035404185ba 0x11623c8af301d6) (w 0x12605a80af0055 0x8541e0404d8006 0x48c169816680bf 0xac023805f0042)) (q (w 0x12a44604061800e 0x842c2805f10d6 0x2840d98123075e 0x1c030800b177e) (w 0xaa026c04d087a 0x1340038169010e 0x1860ab81c880bf 0x13406283af00bd))))))))) (q (q (q (q (q (q (q (w 0x29cc018802a809b 0x74c0164031800e 0xebc2c2886b12f2 0xc400581b30142) (w 0x1c00f80490006 0x29cc0b4402d809a 0xca024c02d000e 0x12400581b300c2)) (q (w 0xb6003804d005a 0xce02380410cfd 0x320441d81711661 0x11e44b586d70cfe) (w 0x41439a84430d02 0x230459183148083 0x122423c896b0082 0x4240018123007e))) (q (q (w 0x16c05080b5035a 0x15ac019802b0366 0x2012019c02d000e 0xfe40086f90b5a) (w 0x48c4b188210089 0x28405a81090006 0x1acc018800b00b6 0xb400380330886)) (q (w 0xce0d680aa8063 0x2ac0d68a7301c9 0x1c0188a3d005a 0x28f401981b28083) (w 0xb401880410016 0x2afc5a9402d800e 0x11e40e6896b0cfe 0x31c06880d513ae)))) (q (q (q (w 0x1be2016c007005a 0x2cc01680ad0036 0x6b40d9401b805a 0x4240278215001a) (w 0x42401186f90216 0x46c00b402d8216 0x1c016809b02d6 0x1bd410940178036)) (q (w 0x35448b84790142 0x5a016c1ef01a2 0x5e00d802d0096 0x2a44632401b8c52) (w 0x9b407e89d70786 0x1acc23c896b0e36 0x3f45a940318886 0xb7404781b68067))) (q (q (w 0x1acc25283090322 0x2ef438d84430786 0xac04d801b015e 0x2bc5de8003017e) (w 0x106015809b0036 0x129419f83eb0321 0x11e41e18af3008b 0x1041e288c48093)) (q (w 0x26c38d80af177a 0x1ea2020c01b0056 0x2984135845b0736 0x110c34b800300fe) (w 0x1c2025c445148e 0x10405a80030142 0x2ef405f404d8036 0x2d4050805f8006))))) (q (q (q (q (w 0x6e020801b009a 0xf14026c0a11779 0x2d431488c5135a 0x6e020801b002e) (w 0x2cc020c62911f5 0x5a00dc01b002e 0x1d40d040618082 0x4dc02140638136)) (q (w 0x31c0b081270d96 0xd04008406581ae 0x24405080308023 0x19406880d50c52) (w 0x1f52018c0170036 0x24b445487ff0086 0x11143a3889113ae 0x35406380310006))) (q (q (w 0x132018c01b01a2 0x1da404883c3016e 0x35400b862913ae 0xc400d80d101ae) (w 0x157401381a48037 0x160c061813f07ce 0x76448b80f3013e 0xbc539809b0112)) (q (w 0x5c00380610056 0x42c08480230012 0x26c02f40278036 0x8c00480318056) (w 0x18a400d810b0212 0x18a447d8027002e 0x42c0848023002e 0xf9c2b240278036)))) (q (q (q (w 0x8bc07980c30b06 0xfa4301838a8087 0x245c09f81a50086 0x50c00f809b0112) (w 0x29cc07281ad1752 0x9c28981b5005e 0x7bc0048017000e 0x42c0848023009e)) (q (w 0x25441040278036 0x5c31480308087 0x42401380430046 0x1c00d80090216) (w 0x42401180170082 0x6c016801b0216 0x6e02d8108802f 0xac00b862b00c5))) (q (q (w 0x7c45d480e4804f 0x29a44c24027804e 0xc63158016805b 0x258a016c72b0059) (w 0x1c6c22186b30c5a 0x6e095801a8083 0xbc092871b0059 0xc400b801b000e)) (q (w 0x9e01380b3004e 0x28c04d80a10055 0x2645134027804e 0xe7c10a800c8057) (w 0x1c07281ad0c5a 0x8c00b8a73009e 0x36013810b0212 0x50c0a782fd01bd)))))) (q (q (q (q (q (w 0x35c06a8145029a 0x23541024023801a 0x8c0598040804f 0x5c00680d5000e) (w 0x1e6c0b0402d8062 0x3bc183402f81ae 0x110c49682150d66 0x18b40f7806f0042)) (q (w 0xbc059871b0806 0x5c0038031005a 0x3406880d5018e 0x35c0ff871e801b) (w 0x340508022802f 0x25840158828801b 0x11e436b8a3d00f6 0x1cd422186810d66))) (q (q (w 0x1cf43844023820a 0x1a3c00a402b9766 0x1eea016ca4b0512 0x18fc00382990022) (w 0xbea017ca471336 0x5b200ac105002a 0x245c06a859f0016 0x762005c00d000e)) (q (w 0xc600680e71752 0x2bc05a80a70001 0x12ac0dc400181a2 0x28bc4008c0f12ce) (w 0x11d400380af016a 0x1e3c0d240418002 0xe0c04f80a70206 0x47408f81410d6e)))) (q (q (q (w 0x10e006850f160a 0x5aa026c67f000d 0xb74026805b8236 0x784640404d836e) (w 0x1ed44238b310532 0x1c0ec81ad009a 0x3440258006809b 0x1ed416488468097)) (q (w 0x8cc043859f0096 0x12e0688007009a 0x72c2cf82990059 0x23043df88cf102a) (w 0x1c025804710a2 0x344021802d81a2 0x158c3ce40438082 0x27c57281a5065a))) (q (q (w 0x143c080850f023e 0x1acc01789388097 0x30456e84430dfe 0xbe02d83d1000e) (w 0x211c59882990b99 0x1c017804d8f6a 0x17e0f988b2805f 0x23043df88cf102a)) (q (w 0xbe003802f10a2 0x10400180430096 0x1e2020c62f001a 0x274c4b580fd0132) (w 0x287c5c5890d137a 0x247435486af0d62 0x10e1e880091272 0x2c92025c0d10c9d))))) (q (q (q (q (w 0x241e8804307f2 0x1ed414c897c8087 0x11d400f804b0086 0x3402080070012) (w 0x274c522884e8087 0xa9423487010532 0x1861e8821508b6 0xf4403087a3032d)) (q (w 0x1445f4061842a 0x1603082151006 0x1efc46788150029 0xba00ac8511182) (w 0x540028529005a 0x1c02085f90016 0x17a002c0430006 0x1efc46788150092))) (q (q (w 0x2ef44be88511182 0x1c6c02180030016 0x160038041000a 0x2b8c509821b1075) (w 0x24003829912e6 0x1a00ac4430d2e 0x18a4002402d809a 0x2bc1678812805f)) (q (w 0xa3c3dd4041801a 0x7c0038041002a 0x9b407e81b0802b 0x10608286fb0012) (w 0x12c020803312f1 0x54004800d130a 0x26003802f0e36 0x2c7c02e817f1025)))) (q (q (q (w 0x1adc2d081030aba 0x143c045800701a2 0x3743ce4015801a 0x6ec046816f0abe) (w 0x143c0da808b002a 0xd042ee4033801a 0x1ed446288bd019e 0x11407c4041800e)) (q (w 0x2ef4001804100b6 0x11e457981050df6 0x1401780090066 0x186455e4041803e) (w 0x944c2802d085a 0x77a016c1050df6 0x1c6c016816b0236 0x110c34b8bbd0006))) (q (q (w 0x1401780090066 0xce00f8041000e 0x261416e825b036d 0xcc005802f0e36) (w 0x153401d4041803e 0x7437687b50f46 0x83c29480250866 0x258401686fb0ea6)) (q (w 0x1c2d58105130a 0xcc0058041003e 0x1c6c0048003177a 0xda002c005005e) (w 0xa2411984c300aa 0x260688007050e 0x6a2005c62b0009 0x540458b1f0052))))))) (q (q (q (q (q (q (w 0xf45aa81030a1e 0x2200ac00d01a2 0x1c6c51e867d132e 0x2cb400c4009800e) (w 0x6c0cd802b0033 0xf400380090256 0x34000800301a2 0x6002800b002a)) (q (w 0x2001c01b0175 0x752000c0050c5a 0x18b4006800701ea 0x6000800b000a) (w 0x66c01e80190b3d 0x26085800d01a2 0x4343ee8341142d 0xb7461e816303de))) (q (q (w 0x1aa434b84650512 0x1c0828443072e 0x1efc27687ba802b 0x1c6c00280150f86) (w 0x1200ac00703de 0x2407a80150c5a 0x2c002800d0002 0x167c0114001803e)) (q (w 0x25406880030016 0x2600280070002 0x167c004897d08e9 0x3440038001012a) (w 0x14316800b0e36 0x271462d81208013 0x354001401585ba 0x11c23a8023004e)))) (q (q (q (w 0x4002800712fa 0x167a001c00b0e36 0x66023806f01aa 0x100c01080ef0029) (w 0x6423282dd02c6 0x41423c86a90dea 0x400280030216 0x2c38d8009000e)) (q (w 0xc4000c0050c5a 0x2dc55281c28007 0x6001800d0002 0x34405c4003814a) (w 0x8440004005801a 0xc002800d017a 0x6000809b0142 0x3c00040038642))) (q (q (w 0x1e1938000800b 0x2004c31f0001 0xcac000400b8636 0x3e0098000801b) (w 0x2009c31d0001 0x21fc00040158fea 0x1400780348033 0x7626a80008037)) (q (w 0x2c00282810311 0x57c4e3401f8006 0x110c10a868103f2 0x3c00280010df2) (w 0x11e44b5803e8043 0x24007800501e6 0x3542c540238026 0x8a012c109018e))))) (q (q (q (q (w 0x31c084810b0256 0x41c23c86f5127a 0x7c2e0884110e2 0xdec010804f057a) (w 0x3cc43a801d1112 0x1400080090006 0x9200fc013001e 0x8c5ac810b009e)) (q (w 0x22241bd86f910f2 0x1bd436b8875003a 0x3c00280f308f2 0x8600980090002) (w 0x7400bc0170935 0x82c5224025800a 0x257c1ea8a190e82 0x1b5c4e98021004a))) (q (q (w 0x222400f847908fe 0x1be40798875003a 0x4c002801b0002 0x31ea00fc00f0012) (w 0x1b5c01181ef0c36 0x221437c887908f2 0x540798875003e 0x4c00480010032)) (q (w 0x332010c00f000a 0x840f788710b6a 0x2bcc0088001003e 0x291c221869708f2) (w 0x400f8885088a 0x210401c81068023 0x7c23c8af30022 0x24001800f01e6)))) (q (q (q (w 0x257a008c0130002 0x19bc1ea8879002e 0x11e41bd84730dae 0x75c0f4888910e2) (w 0x221407988750022 0x400286f9003e 0x460048013001e 0x42ad86e503c5)) (q (w 0x2400680070016 0x63c1fe83c2800f 0x221461a83451012 0x7bc438800701fa) (w 0x28641e483cd0dea 0x11e436b86e312be 0x2224079887506f6 0x6443c8011003a))) (q (q (w 0x40078005002a 0x21d2003c0130012 0x21e422c80f30eca 0x2e00980090002) (w 0x13a440483f30db1 0x22142ad88950016 0x1b5c50c80070196 0x3cc43a837b08f2)) (q (w 0x21e4008801d1112 0x4004800d0006 0x32415c40038026 0x1ebc3e880ff03b6) (w 0x7bc4388ad101fa 0x5443c80f310ea 0x4c00480010032 0x28942728808800f)))))) (q (q (q (w 0xd0423983cd0ee2 0x2c44a855b110a 0x2bcc07988750fda 0x74444847912d6) (w 0x5400c88790022 0x2e00980090002 0x31c06a8c3509b5 0x1c005810b0212)) (q (w 0x13c15e805700b2 0x1bd407988750006 0x1400e888908f2 0x4c0048001001e) (w 0x2a001c0110c5a 0x1b8c029805101e2 0x3cc43a837b10f2 0x11e436b811712be))) (q (w 0x222400181e910e2 0x6c0008011003a 0x18b40098009000a 0x22) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h39 h55 h59 h61 h62 h69 h75 h79 h95 h96 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576997 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3998,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1176 u95 95),Z2091,Z3091⟩,⟨⟨(R u65 Z440 65),Z4090,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,Z2262,Z3543⟩,⟨Z721,(R u32 Z1618 32),(R u128 Z2480 128),Z3761⟩,⟨Z960,Z1877,Z2733,Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1205,(R u34 Z2126 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z4119,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,(R u32 Z1406 32),(R Z2327 u125 125),Z3593⟩,⟨(R u79 Z804 79),(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),Z2782,Z3918⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4037,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1256,(R Z2191 u59 59),Z3335⟩,⟨⟨(R Z588 u11 11),Z4137,(R Z588 u11 11),(R Z588 u11 11)⟩,Z1464,Z2356,Z3641⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1763 39),(R (R Z2645 u119 119) u123 123),Z3832⟩,⟨Z1053,(R (R u39 Z1982 39) u55 55),(R u128 Z2903 128),Z3937⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4057,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1290 18),Z2235,Z3489⟩,⟨⟨(R u79 Z657 79),Z4156,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u32 Z1502 32),(R u63 (R u39 Z2399 39) 63),Z3706⟩,⟨Z922,(R u34 Z1813 34),Z2681,Z3868⟩,⟨(R u82 Z1107 82),Z2051,Z2965,Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4003,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1181 u95 95) u119 119),Z2100,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4094,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2276,Z3559⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2511,Z3765⟩,⟨Z964,Z1905,(R (R Z2748 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4023,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1215,(R u34 Z2134 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u75 Z547 75),Z4124,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u32 Z1413 32),Z2331,Z3614⟩,⟨(R u79 Z810 79),(R u98 Z1731 98),Z2594,Z3806⟩,⟨(R u82 Z1011 82),(R u98 Z1949 98),(R Z2805 u126 126),Z3923⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4042,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1265,Z2198,Z3397⟩,⟨⟨Z625,Z4142,Z625,Z625⟩,(R Z1472 u61 61),Z2364,Z3665⟩,⟨(R u18 (R Z900 u2 2) 18),Z1780,Z2653,Z3841⟩,⟨(R Z1072 u69 69),(R u39 Z2013 39),Z2922,Z3943⟩⟩,⟨⟨⟨Z378,Z4061,Z378,Z378⟩,(R u18 Z1303 18),Z2241,Z3496⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,(R u62 Z1509 62),Z2450,Z3722⟩,⟨Z935,(R u98 Z1828 98),Z2699,Z3876⟩,⟨(R u82 Z1115 82),Z2057,(R u62 Z2977 62),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1189,Z2109,(R u128 Z3114 128)⟩,⟨⟨Z471,Z4098,Z471,Z471⟩,Z1394,(R Z2297 u61 61),Z3575⟩,⟨(R u32 Z791 32),Z1659,Z2537,Z3786⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),(R (R Z2752 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨Z159,Z4027,Z159,Z159⟩,(R Z1234 u96 96),(R u98 Z2152 98),Z3317⟩,⟨⟨(R u75 Z554 75),Z4128,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1424,(R u62 Z2337 62),Z3618⟩,⟨Z818,(R u98 Z1737 98),(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨Z1032,(R u39 Z1960 39),Z2875,Z3929⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4046,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1274,Z2223,Z3432⟩,⟨⟨(R Z639 u15 15),Z4146,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1490,(R Z2378 u126 126),Z3680⟩,⟨(R u82 Z906 82),(R Z1795 u103 103),Z2664,Z3854⟩,⟨(R u18 Z1077 18),(R u39 Z2019 39),(R (R Z2935 u59 59) u61 61),Z3948⟩⟩,⟨⟨⟨Z403,Z4082,Z403,Z403⟩,(R u82 Z1316 82),Z2252,Z3517⟩,⟨Z694,(R u62 (R u32 Z1516 32) 62),(R Z2459 u64 64),Z3737⟩,⟨Z940,(R u98 Z1839 98),Z2710,Z3880⟩,⟨Z1130,Z2070,Z2995,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4011,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1197 32),Z2117,(R u62 Z3196 62)⟩,⟨⟨(R Z509 u66 66),Z4115,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1400 32),Z2320,Z3582⟩,⟨Z795,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R u62 Z2767 62),Z3913⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4031,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1242,(R u98 Z2161 98),Z3325⟩,⟨⟨(R u75 Z558 75),Z4133,(R u75 Z558 75),(R u75 Z558 75)⟩,(R Z1446 u96 96),(R u62 Z2345 62),Z3633⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R Z1745 u66 66) 98),Z2623,Z3828⟩,⟨Z1044,(R u39 Z1971 39),(R (R Z2883 u55 55) u64 64),Z3933⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4052,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1285,Z2229,Z3456⟩,⟨⟨Z650,Z4150,Z650,Z650⟩,(R (R Z1497 u95 95) u125 125),(R u63 Z2388 63),Z3688⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),Z2673,Z3861⟩,⟨(R u18 Z1088 18),Z2026,(R (R Z2960 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4086,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1329 82),Z2256,Z3536⟩,⟨Z713,(R (R Z1549 u96 96) u126 126),(R u128 Z2475 128),Z3756⟩,⟨Z950,Z1861,(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R (R Z1154 u31 31) u55 55),Z2083,Z3071,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3999,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1177 u95 95) u119 119),Z2093,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4091,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1343,Z2267,Z3546⟩,⟨Z722,(R u32 Z1620 32),(R Z2483 u111 111),Z3762⟩,⟨Z961,Z1886,Z2736,Z3899⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4018,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1211,(R u34 Z2128 34),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4120,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,(R u32 Z1407 32),(R (R Z2328 u111 111) u125 125),Z3594⟩,⟨(R u79 Z805 79),(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),Z2783,Z3920⟩⟩,⟨⟨⟨Z251,Z4039,Z251,Z251⟩,Z1259,(R (R Z2193 u11 11) u59 59),Z3337⟩,⟨⟨(R Z590 u11 11),Z4138,(R Z590 u11 11),(R Z590 u11 11)⟩,(R (R Z1469 u31 31) u61 61),Z2357,Z3644⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1764 39),(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨Z1058,(R (R u39 Z1983 39) u55 55),(R Z2908 u119 119),Z3938⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u103 103),Z4058,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,(R u18 Z1293 18),Z2236,Z3491⟩,⟨⟨(R u79 Z660 79),Z4158,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u32 Z1503 32),Z2435,Z3716⟩,⟨Z924,(R u34 Z1814 34),Z2682,Z3873⟩,⟨(R u82 Z1108 82),Z2052,(R u62 Z2966 62),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2102,(R u128 Z3108 128)⟩,⟨⟨(R u65 Z449 65),Z4095,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2277,Z3560⟩,⟨Z777,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2512,Z3773⟩,⟨Z966,(R u34 Z1906 34),(R Z2749 u119 119),Z3904⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4024,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1218,(R u98 Z2145 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u75 Z548 75),Z4125,(R u75 Z548 75),(R u75 Z548 75)⟩,Z1414,(R u62 Z2332 62),Z3615⟩,⟨(R u79 Z812 79),(R u98 Z1732 98),Z2597,Z3808⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),Z2859,Z3924⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4043,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1267,(R u75 Z2200 75),Z3399⟩,⟨⟨Z628,Z4143,Z628,Z628⟩,(R (R Z1473 u31 31) u61 61),Z2368,Z3668⟩,⟨(R u82 Z901 82),Z1782,Z2654,Z3847⟩,⟨(R Z1074 u69 69),(R u39 Z2014 39),Z2932,Z3944⟩⟩,⟨⟨⟨Z379,Z4062,Z379,Z379⟩,(R u18 Z1306 18),Z2242,Z3498⟩,⟨⟨Z674,Z4163,Z674,Z674⟩,(R u62 Z1510 62),Z2453,Z3724⟩,⟨Z936,(R u98 Z1836 98),Z2700,Z3877⟩,⟨(R u82 Z1119 82),Z2064,(R u62 Z2978 62),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1190 32),Z2112,(R Z3121 u123 123)⟩,⟨⟨(R Z484 u2 2),Z4099,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u32 Z1395 32),(R Z2299 u61 61),Z3577⟩,⟨Z792,(R u34 (R u1 Z1663 1) 34),Z2538,Z3787⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),Z2753,Z3909⟩⟩,⟨⟨⟨Z172,Z4028,Z172,Z172⟩,Z1235,(R u98 Z2154 98),Z3318⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z4129,(R u79 (R u75 Z555 75) 79),(R u79 (R u75 Z555 75) 79)⟩,Z1429,(R u62 Z2339 62),Z3619⟩,⟨Z821,(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨Z1037,(R u39 Z1962 39),Z2878,Z3930⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4047,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1277,Z2224,Z3439⟩,⟨⟨(R u79 Z645 79),Z4147,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1494 u95 95),(R Z2379 u126 126),Z3682⟩,⟨(R u82 Z907 82),Z1799,Z2665,Z3858⟩,⟨(R u18 Z1081 18),(R u39 Z2020 39),(R (R Z2938 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨Z404,Z4083,Z404,Z404⟩,(R u82 Z1319 82),Z2253,Z3521⟩,⟨Z695,Z1532,(R Z2460 u64 64),Z3738⟩,⟨Z941,(R u98 Z1841 98),Z2719,Z3881⟩,⟨Z1141,Z2076,Z3001,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4012,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1199 32),(R u34 Z2119 34),(R u62 Z3197 62)⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4116,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,(R u32 Z1401 32),(R (R Z2323 u111 111) u125 125),Z3587⟩,⟨(R u32 Z796 32),(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R u62 Z2768 62),Z3914⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4032,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1247,Z2166,Z3327⟩,⟨⟨(R u75 Z562 75),Z4134,(R u75 Z562 75),(R u75 Z562 75)⟩,Z1447,(R u62 Z2348 62),Z3635⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨Z1046,(R u39 Z1973 39),(R (R Z2884 u55 55) u64 64),Z3934⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4054,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1286,Z2230,Z3471⟩,⟨⟨Z651,Z4153,Z651,Z651⟩,(R (R Z1499 u95 95) u125 125),(R u63 (R u39 Z2390 39) 63),Z3697⟩,⟨(R u82 Z914 82),(R u34 Z1803 34),Z2678,Z3863⟩,⟨(R u18 Z1089 18),Z2028,(R (R Z2961 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4087,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1331 82),Z2257,Z3539⟩,⟨Z718,(R (R Z1550 u96 96) u126 126),Z2476,Z3758⟩,⟨Z951,(R u39 Z1866 39),(R Z2725 u61 61),Z3885⟩,⟨(R (R Z1155 u31 31) u55 55),Z2086,Z3085,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4000,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1179 u95 95) u119 119),Z2096,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4092,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R (R Z1363 u31 31) u59 59),Z2270,Z3547⟩,⟨(R u79 (R u75 Z751 75) 79),(R u32 Z1623 32),Z2488,Z3763⟩,⟨Z962,(R (R Z1900 u69 69) u103 103),Z2745,Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1212,(R u34 Z2131 34),(R (R u62 Z3203 62) u64 64)⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4121,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,(R u32 Z1411 32),Z2329,Z3596⟩,⟨(R u79 Z807 79),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨(R u82 Z1007 82),(R u98 Z1944 98),Z2789,Z3921⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,Z1260,(R (R Z2195 u11 11) u59 59),Z3339⟩,⟨⟨Z617,Z4139,Z617,Z617⟩,(R (R Z1470 u31 31) u61 61),Z2359,Z3649⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1765 39),Z2647,Z3835⟩,⟨Z1064,(R (R u39 Z1984 39) u55 55),Z2912,Z3941⟩⟩,⟨⟨⟨Z353,Z4059,Z353,Z353⟩,(R u18 Z1299 18),Z2239,Z3493⟩,⟨⟨Z663,Z4159,Z663,Z663⟩,(R u62 (R u32 Z1504 32) 62),Z2446,Z3719⟩,⟨Z926,(R u98 Z1826 98),Z2692,Z3874⟩,⟨(R u82 Z1109 82),Z2055,(R u62 Z2971 62),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1184 32),Z2103,(R u128 Z3109 128)⟩,⟨⟨(R u65 Z450 65),Z4096,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u75 Z1381 75),Z2281,Z3564⟩,⟨(R u32 Z789 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2513,Z3774⟩,⟨Z967,(R u34 Z1910 34),(R (R Z2750 u119 119) u125 125),Z3905⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R u98 Z2148 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z4126,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,Z1418,Z2333,Z3616⟩,⟨Z814,(R u98 Z1735 98),Z2598,Z3809⟩,⟨Z1023,Z1955,Z2871,Z3926⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4044,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1268,(R u75 Z2211 75),Z3412⟩,⟨⟨Z637,Z4144,Z637,Z637⟩,Z1478,Z2370,Z3670⟩,⟨(R u82 Z902 82),Z1792,Z2655,Z3848⟩,⟨(R Z1075 u69 69),(R u39 Z2016 39),(R (R Z2933 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨Z400,Z4063,Z400,Z400⟩,(R u18 Z1308 18),Z2243,Z3500⟩,⟨⟨Z675,Z4165,Z675,Z675⟩,(R u62 (R u32 Z1513 32) 62),(R Z2456 u64 64),Z3733⟩,⟨Z937,(R u98 Z1837 98),Z2706,Z3878⟩,⟨(R u82 Z1120 82),Z2065,Z2989,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4009,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u32 Z1191 32),Z2114,(R u62 Z3194 62)⟩,⟨⟨Z491,Z4100,Z491,Z491⟩,Z1398,(R Z2300 u61 61),Z3578⟩,⟨(R u32 Z793 32),(R u34 (R u1 Z1666 1) 34),Z2539,Z3789⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R u62 Z2755 62),Z3911⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4029,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1236,(R u98 Z2157 98),Z3321⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z4130,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,Z1430,(R u62 Z2341 62),Z3620⟩,⟨(R Z829 u96 96),(R u98 Z1740 98),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨Z1038,(R u39 Z1963 39),(R (R Z2880 u55 55) u64 64),Z3931⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4048,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1280,Z2226,Z3445⟩,⟨⟨(R u79 Z647 79),Z4148,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z1495 u95 95) u125 125),(R Z2380 u126 126),Z3684⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),Z2670,Z3859⟩,⟨(R u18 Z1083 18),(R u39 Z2021 39),Z2958,Z3951⟩⟩,⟨⟨⟨Z406,Z4084,Z406,Z406⟩,(R u82 Z1322 82),Z2254,Z3524⟩,⟨Z701,Z1534,Z2472,Z3739⟩,⟨Z948,Z1852,(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R (R Z1151 u31 31) u55 55),Z2077,Z3007,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1200 32),(R u34 Z2122 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u75 Z541 75),Z4117,(R u75 Z541 75),(R u75 Z541 75)⟩,Z1403,(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨(R u32 Z797 32),(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R u62 Z2773 62),Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1248,Z2170,Z3328⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,Z1453,(R u62 Z2349 62),Z3637⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1751 39),(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨Z1048,(R (R u39 Z1979 39) u55 55),(R u128 Z2896 128),Z3935⟩⟩,⟨⟨⟨Z332,Z4055,Z332,Z332⟩,Z1287,Z2231,Z3473⟩,⟨⟨Z654,Z4154,Z654,Z654⟩,Z1500,(R u63 Z2394 63),Z3699⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),Z2679,Z3864⟩,⟨(R u18 Z1094 18),Z2029,(R Z2963 u125 125),Z3955⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4088,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),Z2258,Z3540⟩,⟨Z719,(R (R Z1552 u96 96) u126 126),(R u128 Z2477 128),Z3759⟩,⟨Z952,(R u39 Z1867 39),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨Z1161,Z2088,Z3086,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1180 u95 95) u119 119),Z2097,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4093,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2275,Z3553⟩,⟨(R u79 (R u75 Z761 75) 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2499,Z3764⟩,⟨Z963,(R (R Z1901 u69 69) u103 103),(R (R Z2747 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4021,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,(R u34 Z2132 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u75 Z546 75),Z4122,(R u75 Z546 75),(R u75 Z546 75)⟩,(R u32 Z1412 32),Z2330,Z3613⟩,⟨(R u79 Z808 79),(R u98 Z1730 98),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R Z2804 u126 126),Z3922⟩⟩,⟨⟨⟨Z288,Z4041,Z288,Z288⟩,Z1262,(R (R Z2196 u11 11) u59 59),Z3341⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,(R (R Z1471 u31 31) u61 61),Z2362,Z3661⟩,⟨(R u82 (R u65 Z866 65) 82),Z1770,Z2652,Z3837⟩,⟨(R Z1070 u69 69),Z2011,Z2921,Z3942⟩⟩,⟨⟨⟨Z362,Z4060,Z362,Z362⟩,(R u18 Z1302 18),Z2240,Z3495⟩,⟨⟨(R Z669 u69 69),Z4160,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u62 Z1507 62),Z2448,Z3721⟩,⟨Z934,(R u98 Z1827 98),Z2696,Z3875⟩,⟨(R u82 Z1113 82),Z2056,(R u62 Z2972 62),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1187 32),Z2106,Z3111⟩,⟨⟨(R u65 Z452 65),Z4097,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1389 u95 95) u123 123),Z2294,Z3572⟩,⟨Z790,(R (R u32 Z1632 32) u64 64),Z2525,Z3784⟩,⟨Z970,(R u34 Z1916 34),(R Z2751 u125 125),Z3907⟩⟩,⟨⟨⟨Z158,Z4026,Z158,Z158⟩,Z1227,(R u98 Z2151 98),(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z4127,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,Z1423,(R u62 Z2335 62),Z3617⟩,⟨Z816,(R u98 Z1736 98),Z2604,Z3813⟩,⟨Z1025,(R u39 Z1959 39),Z2872,Z3927⟩⟩,⟨⟨⟨Z300,Z4045,Z300,Z300⟩,Z1273,(R (R Z2217 u111 111) u123 123),Z3417⟩,⟨⟨Z638,Z4145,Z638,Z638⟩,Z1481,(R Z2376 u126 126),Z3672⟩,⟨(R u82 Z903 82),(R Z1794 u103 103),Z2656,Z3849⟩,⟨Z1076,(R u39 Z2017 39),(R (R Z2934 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨Z401,Z4081,Z401,Z401⟩,Z1311,Z2250,Z3505⟩,⟨Z687,(R u62 (R u32 Z1515 32) 62),(R Z2458 u64 64),Z3735⟩,⟨Z938,(R u98 Z1838 98),Z2707,Z3879⟩,⟨Z1129,Z2067,Z2994,Z3985⟩⟩⟩,⟨⟨⟨⟨Z88,Z4010,Z88,Z88⟩,(R u32 Z1196 32),Z2115,(R u62 Z3195 62)⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,(R u32 Z1399 32),(R Z2302 u61 61),Z3579⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1668 1) 34),Z2541,Z3791⟩,⟨(R u18 Z981 18),Z1929,(R u62 Z2762 62),Z3912⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1239,(R u98 Z2160 98),Z3324⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4131,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,Z1436,(R u62 Z2343 62),Z3632⟩,⟨Z830,(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨Z1043,(R u39 Z1967 39),(R (R Z2881 u55 55) u64 64),Z3932⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4051,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1282,Z2228,Z3449⟩,⟨⟨(R u79 Z648 79),Z4149,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1496 u95 95) u125 125),(R u63 Z2385 63),Z3686⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z2671,Z3860⟩,⟨(R u18 Z1087 18),Z2025,(R (R Z2959 u123 123) u125 125),Z3952⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4085,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1323 82),Z2255,Z3525⟩,⟨Z707,(R (R Z1548 u96 96) u126 126),(R u128 Z2473 128),Z3745⟩,⟨Z949,(R u39 Z1854 39),(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨(R (R Z1153 u31 31) u55 55),Z2080,(R Z3017 u126 126),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4014,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u32 Z1202 32),(R u34 Z2125 34),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R u75 Z542 75),Z4118,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1404,(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨(R Z799 u15 15),(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34),Z3795⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z2776,Z3916⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4036,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1251,Z2172,Z3333⟩,⟨⟨(R Z587 u11 11),Z4136,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1455,Z2351,Z3639⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1752 39),(R Z2644 u123 123),Z3831⟩,⟨Z1051,(R (R u39 Z1981 39) u55 55),(R u128 Z2900 128),Z3936⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4056,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,Z2233,Z3488⟩,⟨⟨(R u79 Z656 79),Z4155,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u32 Z1501 32),(R u63 (R u39 Z2396 39) 63),Z3703⟩,⟨Z917,(R u34 Z1811 34),Z2680,Z3866⟩,⟨(R u82 Z1103 82),Z2031,(R (R Z2964 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z4089,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1337,Z2259,Z3542⟩,⟨Z720,(R u32 Z1617 32),(R u128 Z2478 128),Z3760⟩,⟨Z953,(R u39 Z1868 39),Z2732,Z3895⟩,⟨Z1167,Z2089,Z3087,Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
