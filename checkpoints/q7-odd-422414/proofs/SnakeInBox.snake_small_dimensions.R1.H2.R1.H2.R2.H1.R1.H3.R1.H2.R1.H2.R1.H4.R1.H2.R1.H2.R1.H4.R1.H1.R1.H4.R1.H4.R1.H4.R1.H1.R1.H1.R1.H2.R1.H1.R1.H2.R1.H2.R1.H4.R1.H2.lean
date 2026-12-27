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
private def s1872407 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1630362445917470794) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1269903) (lf 3260741) (lf 1269903) (lf 1269903)) (node (lf 3825639445) (lf 12215058456) (lf 3825639445) (lf 3825639445)) (node (lf 183623408467982) (lf 15705071722) (lf 183623408467982) (lf 183623408467982))) (node (node (lf 42332338626571) (lf 1990771) (lf 42332338626571) (lf 42332338626571)) (node (lf 417827) (lf 3490139) (lf 417827) (lf 417827)) (node (lf 8120639513) (lf 1491107) (lf 8120639513) (lf 8120639513)) (node (lf 188022394642514) (lf 16644874360) (lf 188022394642514) (lf 188022394642514))) (node (node (lf 1253523) (lf 208914994659388) (lf 1253523) (lf 1253523)) (node (lf 127005875364007) (lf 3506539) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 1876142) (lf 614467) (lf 614467)) (lf 120960977551514)) (node (node (lf 50029725442067) (lf 3277077) (lf 50029725442067) (lf 50029725442067)) (node (lf 96768768655502) (lf 3416479) (lf 96768768655502) (lf 96768768655502)) (node (lf 963880284776317062) (lf 16644489336) (lf 963880284776317062) (lf 963880284776317062)) (lf 8929260084949279064226))) (node (node (node (lf 1597587) (lf 129758144512202) (lf 1597587) (lf 1597587)) (node (lf 2214830097) (lf 3457359) (lf 2214830097) (lf 2214830097)) (node (lf 16443154611) (lf 123155503644696) (lf 16443154611) (lf 16443154611)) (node (lf 62128917192721) (lf 123159664394326) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 11745222791) (lf 134156727894194) (lf 11745222791) (lf 11745222791)) (node (lf 1859747) (lf 3408225) (lf 1859747) (lf 1859747)) (node (lf 103916399648939) (lf 14362632278) (lf 103916399648939) (lf 103916399648939)) (lf 66526963769431)) (node (node (lf 1499283) (lf 1974497) (lf 1499283) (lf 1499283)) (node (lf 12416589993) (lf 3482023) (lf 12416589993) (lf 12416589993)) (node (lf 1728707) (lf 1523894) (lf 1728707) (lf 1728707)) (lf 6241869901)) (node (node (lf 14698127515) (lf 3195173) (lf 14698127515) (lf 14698127515)) (node (lf 7583703057) (lf 3383707) (lf 7583703057) (lf 7583703057)) (node (lf 6107537483) (lf 15033909344) (lf 6107537483) (lf 6107537483)) (lf 1908965))) (node (node (node (lf 1171591) (lf 1941613) (lf 1171591) (lf 1171591)) (node (lf 6509830161) (lf 3408215) (lf 6509830161) (lf 6509830161)) (node (lf 12416639155) (lf 10940022812) (lf 12416639155) (lf 12416639155)) (node (lf 50033618214931) (lf 15369715802) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 1204243) (lf 8121131123) (lf 1204243) (lf 1204243)) (node (lf 1876137) (lf 3514795) (lf 1876137) (lf 1876137)) (node (lf 103366643761306) (lf 15436374118) (lf 103366643761306) (lf 103366643761306)) (lf 9150593986187708924056)) (node (node (lf 1761415) (lf 3293443) (lf 1761415) (lf 1761415)) (node (lf 129205167038635) (lf 3506547) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679555) (lf 14631223386) (lf 1679555) (lf 1679555)) (lf 1843297)) (node (node (lf 14698373275) (lf 3309867) (lf 14698373275) (lf 14698373275)) (node (lf 132503030849681) (lf 9664225296) (lf 132503030849681) (lf 132503030849681)) (node (lf 119860459299010) (lf 16241868914) (lf 119860459299010) (lf 119860459299010)) (lf 1612345298024710182))) (node (node (node (lf 22541666230281) (lf 7315497005) (lf 22541666230281) (lf 22541666230281)) (node (lf 15100813457) (lf 3359067) (lf 15100813457) (lf 15100813457)) (node (lf 3825639449) (lf 13087506460) (lf 3825639449) (lf 3825639449)) (node (lf 8929188018558074372242) (lf 15436914790) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 1728659) (lf 2039929) (lf 1728659) (lf 1728659)) (node (lf 1368103) (lf 3178857) (lf 1368103) (lf 1368103)) (node (lf 103915929829532) (lf 16644333688) (lf 103915929829532) (lf 103915929829532)) (lf 1558296054712582170)) (node (node (lf 10330573015638421438472) (lf 3547567) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 96218744414351) (lf 3187075) (lf 96218744414351) (lf 96218744414351)) (node (lf 1876181) (lf 15436529766) (lf 1876181) (lf 1876181)) (lf 1859683)) (node (node (lf 85837127663781805736280084) (lf 3473729) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 133603213615283) (lf 133050571571216) (lf 133603213615283) (lf 133603213615283)) (node (lf 15906480331) (lf 15033983072) (lf 15906480331) (lf 15906480331)) (lf 66528037642343)))) (node (node (node (node (lf 1204359) (lf 1630362445917470762) (lf 1204359) (lf 1204359)) (node (lf 10738679950) (lf 3342661) (lf 10738679950) (lf 10738679950)) (node (lf 7852171285) (lf 12483493912) (lf 7852171285) (lf 7852171285)) (node (lf 7584096337) (lf 16107724912) (lf 7584096337) (lf 7584096337))) (node (node (lf 24740957921293) (lf 1666395641519816786) (lf 24740957921293) (lf 24740957921293)) (node (lf 1368227) (lf 3539291) (lf 1368227) (lf 1368227)) (node (lf 66524279021593) (lf 1523875) (lf 66524279021593) (lf 66524279021593)) (node (lf 188022394642502) (lf 133056342933606) (lf 188022394642502) (lf 188022394642502))) (node (node (lf 1253511) (lf 208914457788476) (lf 1253511) (lf 1253511)) (node (lf 3825541159) (lf 3539307) (lf 3825541159) (lf 3825541159)) (node (lf 680003) (lf 15436464230) (lf 680003) (lf 680003)) (lf 120410617757850)) (node (node (lf 50029725442059) (lf 3522841) (lf 50029725442059) (lf 50029725442059)) (node (lf 96218677297294) (lf 3441021) (lf 96218677297294) (lf 96218677297294)) (node (lf 4899528713) (lf 1597626) (lf 4899528713) (lf 4899528713)) (lf 8929278099347788546210))) (node (node (node (lf 106663500726406) (lf 129758144512170) (lf 106663500726406) (lf 106663500726406)) (node (lf 6509830173) (lf 3490127) (lf 6509830173) (lf 6509830173)) (node (lf 12685090997) (lf 15369175064) (lf 12685090997) (lf 12685090997)) (node (lf 1728595) (lf 15369683030) (lf 1728595) (lf 1728595))) (node (node (lf 1187857) (lf 134156727763122) (lf 1187857) (lf 1187857)) (node (lf 10773348927599370633250) (lf 3440993) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 102816351084699) (lf 14631067738) (lf 102816351084699) (lf 102816351084699)) (lf 53332287348761)) (node (node (lf 1761427) (lf 16644964576) (lf 1761427) (lf 1761427)) (node (lf 1400875) (lf 3506545) (lf 1400875) (lf 1400875)) (node (lf 1859779) (lf 1491011) (lf 1859779) (lf 1859779)) (lf 6241869853)) (node (node (lf 120409073885339) (lf 3260709) (lf 120409073885339) (lf 120409073885339)) (node (lf 132503030849709) (lf 85771570872336) (lf 132503030849709) (lf 132503030849709)) (node (lf 50032947060747) (lf 1876154) (lf 50032947060747) (lf 50032947060747)) (lf 1941733))) (node (node (node (lf 1368199) (lf 7584194667) (lf 1368199) (lf 1368199)) (node (lf 10805813393) (lf 3424599) (lf 10805813393) (lf 10805813393)) (node (lf 12416639143) (lf 11678220316) (lf 12416639143) (lf 12416639143)) (node (lf 102158438020455122562727954) (lf 15369764960) (lf 102158438020455122562727954) (lf 102158438020455122562727954))) (node (node (lf 5570207763) (lf 8121131093) (lf 5570207763) (lf 5570207763)) (node (lf 1876141) (lf 3539297) (lf 1876141) (lf 1876141)) (node (lf 102816283967642) (lf 15704809578) (lf 102816283967642) (lf 102816283967642)) (lf 1794139)) (node (node (lf 1761463) (lf 3350935) (lf 1761463) (lf 1761463)) (node (lf 129205167055019) (lf 3375481) (lf 129205167055019) (lf 129205167055019)) (node (lf 1745091) (lf 15033876576) (lf 1745091) (lf 1745091)) (lf 1585320401323098144)) (node (node (lf 120409073868947) (lf 3162419) (lf 120409073868947) (lf 120409073868947)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 128656552321218) (lf 16644522104) (lf 128656552321218) (lf 128656552321218)) (lf 127558852821190))) (node (node (node (lf 40133852274697) (lf 1080994217999302828) (lf 40133852274697) (lf 40133852274697)) (node (lf 1008894837687255184) (lf 3391835) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8120639541) (lf 136349911810076) (lf 8120639541) (lf 8120639541)) (node (lf 5704933397) (lf 15705350250) (lf 5704933397) (lf 5704933397))) (node (node (lf 14161240211) (lf 1693419988130267224) (lf 14161240211) (lf 14161240211)) (node (lf 100617059377319) (lf 3211625) (lf 100617059377319) (lf 100617059377319)) (node (lf 499769) (lf 1491118) (lf 499769) (lf 499769)) (lf 1558295504352788506)) (node (node (lf 10330573028833030774804) (lf 3383707) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 792729753094504590) (lf 3219847) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5839069255) (lf 15704965226) (lf 5839069255) (lf 5839069255)) (lf 63229100089443)) (node (node (lf 85837127663781805736280076) (lf 3522881) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102816619585683) (lf 136349106503696) (lf 102816619585683) (lf 102816619585683)) (node (lf 183623811153990) (lf 1597541) (lf 183623811153990) (lf 183623811153990)) (lf 66528037642313)))) (node (node (node (node (lf 1335431) (lf 1630362445917274154) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 3391821) (lf 1318945) (lf 1318945)) (node (lf 12416622771) (lf 13087473688) (lf 12416622771) (lf 12416622771)) (node (lf 6510223377) (lf 16241942642) (lf 6510223377) (lf 6510223377))) (node (node (lf 1171471) (lf 1666395090623021106) (lf 1171471) (lf 1171471)) (node (lf 1400995) (lf 3318163) (lf 1400995) (lf 1400995)) (node (lf 833265998702641304) (lf 1597475) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 188022327492678) (lf 133057014022256) (lf 188022327492678) (lf 188022327492678))) (node (node (lf 1499289) (lf 2040049) (lf 1499289) (lf 1499289)) (node (lf 7046897705) (lf 3285391) (lf 7046897705) (lf 7046897705)) (node (lf 1630403) (lf 15704899690) (lf 1630403) (lf 1630403)) (lf 1810525)) (node (node (lf 10537361555) (lf 3522845) (lf 10537361555) (lf 10537361555)) (node (lf 1450033) (lf 3506557) (lf 1450033) (lf 1450033)) (node (lf 15638012103) (lf 14362820694) (lf 15638012103) (lf 15638012103)) (lf 860261))) (node (node (node (lf 1105927) (lf 129758144315562) (lf 1105927) (lf 1105927)) (node (lf 2214797329) (lf 3162451) (lf 2214797329) (lf 2214797329)) (node (lf 16443187381) (lf 133051108442136) (lf 16443187381) (lf 16443187381)) (node (lf 50033618231379) (lf 133055269191766) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 82209907429036952849072140) (lf 133605831098546) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1384611) (lf 3473761) (lf 1384611) (lf 1384611)) (node (lf 103366643826858) (lf 15033720928) (lf 103366643826858) (lf 103366643826858)) (lf 66526426882073)) (node (node (lf 14429905043) (lf 3162371) (lf 14429905043) (lf 14429905043)) (node (lf 1342096881098178570) (lf 3359091) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 11953940565911115726914) (lf 1597622) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 6510321693)) (node (node (lf 12550627475) (lf 3309861) (lf 12550627475) (lf 12550627475)) (node (lf 97318524493969) (lf 12214992912) (lf 97318524493969) (lf 97318524493969)) (node (lf 7181393995) (lf 15436562534) (lf 7181393995) (lf 7181393995)) (lf 2007269))) (node (node (node (lf 1630343) (lf 7584194637) (lf 1630343) (lf 1630343)) (node (lf 15100813469) (lf 3473751) (lf 15100813469) (lf 15100813469)) (node (lf 12282388647) (lf 12215091228) (lf 12282388647) (lf 12282388647)) (node (lf 133605361344659) (lf 131956428636256) (lf 133605361344659) (lf 133605361344659))) (node (node (lf 1269907) (lf 8121131061) (lf 1269907) (lf 1269907)) (node (lf 1876149) (lf 3457383) (lf 1876149) (lf 1876149)) (node (lf 1548349) (lf 16107462768) (lf 1548349) (lf 1548349)) (lf 1558296054712647754)) (node (node (lf 963870386017157254) (lf 3449251) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 3288703019) (lf 3424633) (lf 3288703019) (lf 3288703019)) (node (lf 1876169) (lf 1491045) (lf 1876169) (lf 1876169)) (lf 1585320401323032608)) (node (node (lf 981886983818403986) (lf 3375425) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1378130076700524562) (lf 123154966773776) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 100344827939109294114947084) (lf 14362894422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 127558852821158))) (node (node (node (lf 15944059559947) (lf 1974385) (lf 15944059559947) (lf 15944059559947)) (node (lf 1335331) (lf 3440987) (lf 1335331) (lf 1335331)) (node (lf 3825541145) (lf 1425571) (lf 3825541145) (lf 3825541145)) (node (lf 16443416787) (lf 16108003440) (lf 16443416787) (lf 16443416787))) (node (node (lf 15944596496403) (lf 1693419988130136120) (lf 15944596496403) (lf 15944596496403)) (node (lf 127005338443943) (lf 3359083) (lf 127005338443943) (lf 127005338443943)) (node (lf 466993) (lf 1597614) (lf 466993) (lf 466993)) (lf 120960977617098)) (node (node (lf 10330573028833030774792) (lf 3522833) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96768768688294) (lf 3375485) (lf 96768768688294) (lf 96768768688294)) (node (lf 6912925767) (lf 16107618416) (lf 6912925767) (lf 6912925767)) (lf 133606435250403)) (node (node (lf 1319067) (lf 3547567) (lf 1319067) (lf 1319067)) (node (lf 133603213631667) (lf 10939990040) (lf 133603213631667) (lf 133603213631667)) (node (lf 183623811153934) (lf 1876163) (lf 183623811153934) (lf 183623811153934)) (lf 66528037642281)))) (node (node (node (node (lf 1335443) (lf 1630361895557480490) (lf 1335443) (lf 1335443)) (node (lf 2214830105) (lf 3359055) (lf 2214830105) (lf 2214830105)) (node (lf 12685058227) (lf 117657945423896) (lf 12685058227) (lf 12685058227)) (node (lf 7583965201) (lf 16644595832) (lf 7583965201) (lf 7583965201))) (node (node (lf 11745239183) (lf 134156727894226) (lf 11745239183) (lf 11745239183)) (node (lf 1466531) (lf 3375457) (lf 1466531) (lf 1466531)) (node (lf 1116994424494424216) (lf 1597603) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 118761685926086) (lf 136355683172466) (lf 118761685926086) (lf 118761685926086))) (node (node (lf 14429905049) (lf 2040033) (lf 14429905049) (lf 14429905049)) (node (lf 12416524455) (lf 3457393) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 16241770610) (lf 1663171) (lf 1663171)) (lf 6510321755)) (node (node (lf 12550643867) (lf 3178789) (lf 12550643867) (lf 12550643867)) (node (lf 3288670225) (lf 3539325) (lf 3288670225) (lf 3288670225)) (node (lf 1663051) (lf 14631256154) (lf 1663051) (lf 1663051)) (lf 1876195))) (node (node (node (lf 4764852231) (lf 129207784521898) (lf 4764852231) (lf 4764852231)) (node (lf 6509830169) (lf 3359063) (lf 6509830169) (lf 6509830169)) (node (lf 16443220149) (lf 136349643374616) (lf 16443220149) (lf 16443220149)) (node (lf 63228026216531) (lf 136353804124246) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 82209907429036952849055752) (lf 2007157) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1482915) (lf 3490145) (lf 1482915) (lf 1482915)) (node (lf 103366643826842) (lf 1335397) (lf 103366643826842) (lf 103366643826842)) (lf 66526963769369)) (node (node (lf 1499271) (lf 3187075) (lf 1499271) (lf 1499271)) (node (lf 102816082665643) (lf 3424627) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646787) (lf 14362787926) (lf 1646787) (lf 1646787)) (lf 123709890977949)) (node (node (lf 14698111123) (lf 3326245) (lf 14698111123) (lf 14698111123)) (node (lf 132503030849705) (lf 12483428368) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107521035) (lf 16107651184) (lf 6107521035) (lf 6107521035)) (lf 1612345848116297766))) (node (node (node (lf 13356032135) (lf 7584194605) (lf 13356032135) (lf 13356032135)) (node (lf 15100813465) (lf 3490135) (lf 15100813465) (lf 15100813465)) (node (lf 101167352135846) (lf 12483526684) (lf 101167352135846) (lf 101167352135846)) (node (lf 8043744303020015894674) (lf 136354475212896) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 1466515) (lf 1117027413064843444) (lf 1466515) (lf 1466515)) (node (lf 1026919682631073954) (lf 3506535) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 499741) (lf 16241680498) (lf 499741) (lf 499741)) (lf 1558296054712647706)) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 7315234859) (lf 3449251) (lf 7315234859) (lf 7315234859)) (node (lf 1876173) (lf 1876150) (lf 1876173) (lf 1876173)) (lf 1585320401054597152)) (node (node (lf 1286173) (lf 3440961) (lf 1286173) (lf 1286173)) (node (lf 102816619602099) (lf 131951059927056) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832738507) (lf 14631329882) (lf 14832738507) (lf 14832738507)) (lf 127008761233574))) (node (node (node (lf 24740152582155) (lf 1657386792527724592) (lf 24740152582155) (lf 24740152582155)) (node (lf 352291) (lf 3473755) (lf 352291) (lf 352291)) (node (lf 8120639529) (lf 1490979) (lf 8120639529) (lf 8120639529)) (node (lf 16443482325) (lf 16242221170) (lf 16443482325) (lf 16443482325))) (node (node (lf 10182981059645553156114) (lf 1693419987324829752) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 100617059360903) (lf 3457387) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441184869865881632) (lf 14631157850) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 120960977617050)) (node (node (lf 1269787) (lf 3178773) (lf 1269787) (lf 1269787)) (node (lf 96768768688270) (lf 3391869) (lf 96768768688270) (lf 96768768688270)) (node (lf 5839052807) (lf 16241836146) (lf 5839052807) (lf 5839052807)) (lf 8634112179769926238370)) (node (node (lf 1319055) (lf 3178821) (lf 1319055) (lf 1319055)) (node (lf 7852171315) (lf 11678187544) (lf 7852171315) (lf 7852171315)) (node (lf 183623811121166) (lf 15436636262) (lf 183623811121166) (lf 183623811121166)) (lf 108807456308923179341512744)))))
set_option maxRecDepth 65536 in
private def p1872407 : Prog := (q (q (q (q (q (q (q (q (w 0xb5212cc25904f5 0xb5c155427b85ae 0xad21d5c2d50753 0xeb60f882b584ae) (w 0x20a1d7c0d301c5 0x1bc0df43b1806a 0x9ce16c82728767 0x7d2086c10d046d)) (q (w 0xb8415443b58182 0xca400543b785be 0xc84005437586ea 0xac415743b9869a) (w 0xa2616482888777 0xa62145c2b10515 0xefe15383bd85d2 0xcae1bb832b0015))) (q (q (w 0xcb619683790015 0xc8e1b183230015 0x9bc0a682530505 0x51c0a481bc84a7) (w 0xa0e174828e84df 0xd4c1a781a906c1 0xde614182a686c7 0x2da16fc2e105bd)) (q (w 0x2a194c38b0652 0xc861a683210082 0xe2e038806d0655 0xa1a0eec1dd0415) (w 0xb8414d428785d2 0xad414a42918522 0xf0606080e28537 0xf0e0a2814b03ed)))) (q (q (q (w 0xc7618e833d0015 0xcf60f381ed044d 0xaf212bc257058d 0xb5c16742bd85d2) (w 0xb3617482cc858f 0xb8a167c2d3047d 0x95616a824104aa 0xb56082810b025d)) (q (w 0x99c16bc2d90499 0xb4a171c0ab0002 0x93400042cd859a 0x79c0f0424d849e) (w 0xb2415f41e18152 0x51c0a481c2849f 0xa3616c828c85a7 0x90a037c06f0645))) (q (q (w 0x84c10f42d98426 0x5de0bb81be878b 0x2a166c2cd0479 0x90a17ec30505fa) (w 0x9fa12dc25b05ba 0x9fe0a6800105ae 0x2a087c10f046d 0x94c05540ad815a)) (q (w 0x77e0f381de84a7 0xb2a16bc18903ad 0x5dc0e142cb8562 0xc1607e822c82ef) (w 0x6600c812300b9 0x5a60b4816f04fd 0xa620dec1730379 0x80212dc1b504b6))))) (q (q (q (q (w 0xde40eb42018426 0xb2414f427f8346 0xa6610381b5057e 0xafe0db83bf03a5) (w 0x8a2157c2cb055d 0x1a404142c981fa 0xb2e0c181d480d3 0xa4e14983a903a5)) (q (w 0xa5a1bcc0530675 0x21404142978562 0x7d400b81608753 0xa3c0d1401783e6) (w 0x6c2147c2a705d2 0x8da0d3c1a7008e 0x426113822d0212 0x7820d8c2b10541))) (q (q (w 0x2a40ef41e18296 0x65e0a4819683bf 0x5820f1c0a903c5 0x51c0b84161828a) (w 0x6660a4819882e3 0x8da086c1ed0219 0x51c0b9422783da 0x86e0f5821a82e7)) (q (w 0x7fa087c19f021d 0x28407a419f83ca 0x3d60a181928143 0x5a2066c09f0199) (w 0x94400041418282 0x50e13380aa8003 0x2aa0b4c2690155 0x9b4055419384d6)))) (q (q (q (w 0x536140814c8157 0x5d6170828502e9 0x98a0f2c27d04b9 0x9f413241ff84fa) (w 0x5a616d8168846f 0x5320c9c2c50325 0xa94000414d858a 0x28e051800a8003)) (q (w 0x2a057c0af0015 0x27400540a98152 0x296052800a813b 0x2a053c0a70015) (w 0xcc40054251865e 0x98e19b800a84bb 0x2a132c3350015 0xce400542678622))) (q (q (w 0x2e199800a84d3 0x2da002c005016d 0xc9c05b4007800e 0x77e0a581de816f) (w 0x43a0f1c1e703c5 0x52c054410f83da 0x276192809c8153 0x2da128c37b04a1)) (q (w 0xdfc12e40b786fa 0x98e1c2826284bb 0x99a132c38304c9 0xe1c13442678632) (w 0x2e1c0800a84d3 0x8b2135c005014d 0x2a20cec229033a 0xc72136c04f0092)))))) (q (q (q (q (q (w 0x96a13ec007000a 0xada140c21302da 0x12418e41b18362 0x95411e4285809e) (w 0x85c10a825284ab 0x85e1a0827c842b 0x6820cfc0c5033d 0x67c11e4253831e)) (q (w 0xedc0e9419f8476 0x7d2150c24104fb 0x9020b2c1f702ca 0x34410d41f5826a) (w 0x702068c20f0412 0x6f40cc803b02e6 0x66607e81168077 0x74a0dec2af043d))) (q (q (w 0x1cc0e142098756 0x8bc0fa4073832a 0x75a0fac12f0456 0xa5c168421b8352) (w 0x6d414881a4852f 0xa2e14582c0854b 0x6f60c481bd05ad 0x952157c1cd0541)) (q (w 0x8cc10a42558462 0x48c11f42b1846a 0xe4051412383fa 0x1441b142b78026) (w 0x90417283bb03a6 0xd4c1b081cd0462 0xea409b8249048a 0xd8412383528583)))) (q (q (q (w 0x4fc1218121039a 0xb0c15e825905ba 0x7dc1ac81db0406 0x34c1ad81e30426) (w 0x10c07183010196 0xd341a480150026 0xea419d8221026e 0xcea160c2c106ba)) (q (w 0xc02161c0e501c2 0x73418a42c58642 0xb460c282ed0126 0xd6a032c0650771) (w 0x8361088213041a 0xa2410f817d02ce 0x10418042db84ae 0xd7a172c08d05c3))) (q (q (w 0x6b417042e98456 0x6ac16242e186c2 0xb84008824706a6 0xac2162c0110772) (w 0x48c11e821f02b6 0xa1c13d825702fe 0x48e13a827704f2 0x4fc09a8037025d)) (q (w 0x61c07481210246 0x924020835d0602 0xb941aa831f0696 0xd42091c34900da) (w 0x8c40a0835f00e6 0xc41aa831f0466 0x7c016407382ce 0x46c09e824d02d2))))) (q (q (q (q (w 0x8f415c82bb018a 0x57c039819f0476 0x5fc0be815b02ba 0xaac0f2828704f6) (w 0x8740eb82b3054e 0x48c1a9824b030a 0xd5418f834b06c2 0x7e1a482e50062)) (q (w 0xb6c016c0d306b5 0xb5c0de82ad0426 0xd741a9818901d2 0xb1400f8245048e) (w 0xee41a482e5004a 0xcec01382ed0022 0x4d40978348803f 0x7c025834e8063))) (q (q (w 0x4ca00fc0110772 0x12c1dc407381a6 0x38400980a48237 0xd34072833b01be) (w 0x734034831481cb 0x93c109820480d3 0x5b40e581b9053e 0xc541a8835d06b6)) (q (w 0x1c407880cb01a6 0xd2407080e300ce 0x7c1dc80130676 0x48e01a82ed00be) (w 0x6e209ec01f0585 0x4dc09f415b82da 0x6140ea415f8242 0x5fe038834882d3)))) (q (q (q (w 0x47401f80230155 0xbc02e80590232 0x4126801b04be 0x6340c2816f0282) (w 0xd4415f81b90322 0x7940ff83bd02fe 0xd2c0e982b3054e 0x39402f8355063e)) (q (w 0xd3c0d5800d0246 0xee4021830100a2 0x6e00f807d0762 0x1a41a8402f838e) (w 0x7c03e801b005e 0x7ec0fe82148037 0x8c01982e2805f 0x6dc080811f003a))) (q (q (w 0xef409f807b00f2 0xb9c16e8259046e 0x6e40d881ee803b 0x59c05c835903b2) (w 0x83407181dd0416 0xd7c017835b01a6 0x8c411a82110426 0x7412082430466)) (q (w 0x72c09b80750676 0xd5418f834b00ee 0x91c1b0805f003e 0x48c124835d01d2) (w 0x5fc1a8801b06a6 0xd2200dc00d0006 0x6e00d831500ce 0x6c1dc806d0691))))))) (q (q (q (q (q (q (w 0x19404483148037 0x6c04683010086 0x8c4174401b8246 0xb41a4401d845e) (w 0x95c19d80e3078a 0x3a40c482d7055a 0x6ac0098083010a 0x1441a780430602)) (q (w 0x5d2011c01f0036 0x7240b580210432 0x9340a6819301ea 0xfc12f8261051a) (w 0x40c0cd80330462 0x16c0d0823d02c6 0xa0c13d801900ba 0xa9c15482ab03fe))) (q (q (w 0x6ac0eb827f0566 0x9141b08121030a 0x26c03b802306ba 0xd5418f834b0056) (w 0xd3c0068083010a 0x6c021830100a2 0x57a006c1d1003e 0x914159836104b2)) (q (w 0x60c168835d03a6 0x10c18081ab010a 0x4c028834f027a 0x341768093062a) (w 0x6600f801b0106 0x62c0fa80f90009 0x3840d080cf01da 0xcec1af834901c6)))) (q (q (q (w 0x4f41ab82c1039a 0xbb404983150026 0xb7c1538283001a 0x6ac00c81d70552) (w 0x20c04280430602 0x7c00d8051069e 0x8cc11a802e801b 0x95c11e823f043e)) (q (w 0x61c13b827904f6 0x6b409080e9027e 0xd741768315026e 0x92404c809506c2) (w 0xc040068353048e 0xd2c0288043069e 0x20c0428355063e 0x8f2006c01f0036))) (q (q (w 0x6b401c8037003a 0x9ec006834f00aa 0xd84090813f04ee 0x3a404b8301048e) (w 0x264176824906ba 0x25418a8137010a 0x46c00f801b0106 0xecc1a84013801a)) (q (w 0x4c1a981c5038e 0x7d41a440198072 0x6c018401d8036 0xc040d5834e8043) (w 0xd22011c0410096 0x6c01b833b00e6 0xac16c835a8057 0xaa416f80370042))))) (q (q (q (q (w 0x214011801903a6 0xd4c00f801b0106 0x741af402b8026 0x9141b0812104aa) (w 0xaa416f802b06ba 0xc0400c802103a6 0x10401c80370046 0x7c00d8083010a)) (q (w 0x341dc801306a6 0xd5c00383b8801b 0x3c406f4013800a 0x19c04a80828033) (w 0x760b682068037 0x5c200fc283059d 0x86107820b02f2 0x29a009c3570025))) (q (q (w 0x28c0714023806e 0x1241ba402b814a 0x13c011402d809e 0xe4115402f822e) (w 0x18401e80788063 0xde0c382f48067 0x6066800104e1 0xafa01ec0710265)) (q (w 0x674086403f8352 0x82411e40418452 0x1560b281608087 0xfa02cc10b0259) (w 0xeb414f403f831e 0x70c0bb817280b7 0x166082805880bb 0x19606480c701b5)))) (q (q (q (w 0x5ea033c0450019 0x14c1a4406982da 0x14402580a480eb 0x144029834c80a3) (w 0x1e601483b880a3 0x1e403280590249 0x14c033807500a2 0x1c4098404b8096)) (q (w 0x12e025837880a3 0x4ca02cc29304a5 0x34c0104065814e 0x19e03581be8043) (w 0xa92035c2730285 0x6b41814075831e 0x6b4134407986e6 0x6b4184407b85fa))) (q (q (w 0x6ac1cb407d8352 0xc1a03ec07d061e 0x1f41c78389035e 0x94c14b822480fb) (w 0x16c0dd4085831e 0x78a02dc16d03b6 0x52415b40898296 0xb6029802c811b)) (q (w 0x422049c00704d5 0x27c0004095867a 0xee137803a8003 0x8a2049c0b70125) (w 0xbaa04bc19d044e 0x71c01f4099830a 0x7e400f81a2807f 0x2fc051401f82ba)))))) (q (q (q (q (q (w 0x13c015409b805e 0x1540fb402b8092 0xfe01f826280ab 0x28a020c0fd0081) (w 0x6b400f409f800e 0x2fe09b82d88157 0x31e024804f05f9 0x33600380050149)) (q (w 0xe64003800504b9 0xc60118030800f 0x52c0a481530129 0x36e07e822a812b) (w 0x1f200cc0270031 0x5402a4027808a 0x1f606081f7002b 0xd3a035c06b0141))) (q (q (w 0x6740cb40a1805a 0x30401740e5845a 0x3a60e38240805f 0x5a40e981a905f5) (w 0xc6c04c821a81db 0xbda04cc0ed039a 0x332076c1850306 0x28c08b40cd816e)) (q (w 0x52c0a281f28147 0x28e05380a281e3 0x22e045809105d5 0x1605b8005013d) (w 0x24618181ab06c9 0x98c01680590655 0x114063409f8092 0x240018030816f)))) (q (q (q (w 0x13c02480a48007 0x12400880650013 0x4603882d30106 0xc5a018c07906c9) (w 0xba032c3670396 0x69a017c0c10786 0x33203cc14502a6 0x52403c4083819e)) (q (w 0x1040514079829e 0x3a2020c0950152 0x9a063c1c704fa 0x292013c05303a2) (w 0x336098812f01f6 0xbf2074c04505f9 0x3ec0994047808e 0x15c09340f581a6))) (q (q (w 0x11c05180ad015e 0x23c074404780f2 0x1e6036826880af 0x27a026c04d008d) (w 0x29a04fc027038e 0x34c099820f028e 0x6a406340a381ea 0x10400180a1045e)) (q (w 0x3f40978135009a 0xcaa001c1d1013e 0xb2001c0030092 0x29c04b404d8352) (w 0x10a04bc0a9015e 0x8c40e380c70276 0x124191404386e2 0x372001c003013f))))) (q (q (q (q (w 0x332056c0ef0176 0x48416640af85a6 0x1140c582ff0446 0xa8418981c500ce) (w 0xd0c0ed8231055e 0xaa033c347068a 0x2bc09a806700fe 0x4600182d30022)) (q (w 0x7140df80390639 0x2bc11881350542 0x78400880a3068e 0x4604f80270006) (w 0x6fc0ca80410645 0x36a013c0030022 0x1040978195021e 0x9c001809f01fa))) (q (q (w 0xfc1ba40038022 0x4602f806d0656 0x744008806d008d 0x10c1b340118006) (w 0x1ba008c04d0022 0x46001801100e2 0xc04a8035012d 0x12402b40038022)) (q (w 0x32404140038006 0xc5a008c0e101c6 0xb62013c303010e 0x4e201fc135038a) (w 0x3fc0354041839e 0x7da021c2250446 0x63c0dd40478182 0x5e0788016809b)))) (q (q (q (w 0x99202bc18f0349 0x24a033c049009e 0x2b406e806b81d6 0x6ac042406f81ee) (w 0x91c169832d0656 0x3cc1e1825d03b6 0x3ec13180a7022a 0x2dc040807f81fa)) (q (w 0x9140684083805a 0x51c05480830016 0x20e07d80a702a2 0x1fa049c0fb0639) (w 0xb405b80e30256 0x45404983af0016 0x1fe02780fb0106 0xe5202bc15d00ad))) (q (q (w 0x82a01bc0ed006e 0x524182408381a6 0x45a049c0a50152 0x8e4001409580fe) (w 0xc0c09083728007 0x741458180812f 0x1ae077806a803b 0x5f204fc0250301)) (q (w 0x35400040a782da 0xf14007806300c2 0x95c034815b040a 0xab414383bd057a) (w 0xdc10982cb054e 0xbd40e682f105ee 0xa1c053400182da 0xdc16582a70002)))))))) (q (q (q (q (q (q (w 0x617a81cd05ee 0x14c17982450131 0x8bc06d82f8801f 0x6d4120818b031e) (w 0xa9c15483bd05be 0x22c0078000806f 0xbcc01b807703a2 0x4dc17682ef00a6)) (q (w 0xc12000c16d0396 0xaf417c820103b2 0xa0416e818b031e 0xbd412482f7017e) (w 0xbbc02982f30002 0x4dc0e5816d05da 0x31406181ee8003 0xde014825c801f))) (q (q (w 0x3f4182803901c9 0x13c02482668073 0xd601a807280c3 0x30402380530029) (w 0x56006826d050a 0xd24024804f0645 0x1660d58058808f 0xcb4144809f0035)) (q (w 0x1d40d281c7052a 0x2c131816d031e 0xb4010803902ba 0x14c024804f04da) (w 0x98a031c1b3008e 0xe40e3808f00b2 0x9b405b802d065a 0x1660d98049009e)))) (q (q (q (w 0x16400d8049006d 0x11c006805300c6 0x39c09f401b802a 0x40198043001e) (w 0x96411b82b5058e 0xa8c14f829d0032 0x96c03380cb01ae 0x72c1408299036a)) (q (w 0x5b40ed8087026e 0xe40058263031e 0x2dc04e82510042 0x6cc12e826d005a) (w 0x13c0248053002a 0x6006801b00c2 0x194048828f03a5 0x14c050815d0366))) (q (q (w 0x9c00a836d0692 0xdba007c0010036 0xc404b8249003e 0xd2402980a106e6) (w 0x3c1b4801506da 0x3c1b482470002 0x41a480450002 0x4142833a8003)) (q (w 0x13c1c280cc8003 0x484055400f86be 0xe14004835e802b 0xdc2004c3710266) (w 0xa41314019801e 0xe9c00a830c8037 0xf04022807f0746 0x14c07d838d0036))))) (q (q (q (q (w 0x641a3812906be 0x98a00cc00906e2 0xdc4036835f009e 0xaa00cc019003f) (w 0xd7c004806d0036 0x261b88385068e 0x1ac007812901bd 0xe7c07d80f70036)) (q (w 0xe9400f800906e2 0x261a3835f0032 0x4c2007c0230069 0x59c06581c1007e) (w 0x6610982010406 0x78200dc2210111 0xc14004401f8442 0xae110803a804f))) (q (q (w 0x22018c2c90011 0x24c00440338332 0x2601c8008806b 0xcfa01bc00106a1) (w 0x7a400b40398002 0x2a00bc1e702aa 0x1b41c5804d02da 0x3c054403b80be)) (q (w 0xa402a83c30036 0x3640288036801f 0xf401b401b8182 0x5c002801b020e) (w 0x3c05e80c101b2 0xac02080cc800b 0x41c8400f809e 0xaf416f80188003)))) (q (q (q (w 0x91415382a9073a 0xe8404781ab03a6 0x11400181c50616 0x4038804f0056) (w 0xca40ac81570726 0x20c1cd81db00a6 0xdac0f6803103d6 0x79c0f483b5000e)) (q (w 0xe05a80b10166 0x5640ab8071001d 0x14c0f6803106fa 0xdac0f581e70106) (w 0x2c400982170006 0x600080b3016a 0x403740038022 0x1e01782848003))) (q (q (w 0xddc0f8829b00ad 0x9c02e815d03b6 0xb412e809b0016 0x2e40278049011a) (w 0x11c142807303be 0xe02007c007022a 0x9c0ae818f00b6 0xb412e809b0042)) (q (w 0x1c41c5826d011a 0x1c05c800f00be 0x13c02382850092 0x400a8066801f) (w 0x1e401680b704ba 0xa1402480070256 0x45c0238095009e 0x2141bb4001801e)))))) (q (q (q (w 0x5241c0805d03b6 0xb412e80a300f6 0x13c14280490046 0xcc00f8095008a) (w 0x45c0798007008e 0xea000c001001e 0xebc00480570522 0x44c040826d0716)) (q (w 0x1c4000804b009e 0x11c0388039008e 0x11c0388038800f 0x2a403e825c8013) (w 0x11c03680010096 0x2840038009009e 0xd2003c0010096 0x26023804f0092))) (q (q (w 0x174195816d0039 0x9740a481db02ba 0xb400380a50016 0x9400280490196) (w 0x33c02780010096 0x16004804701a6 0x1c00082d5008d 0x402380050006)) (w 0x4cc0234003850a 0x400380030222 0x680010226 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872407 : (runProg 5 (evenMask 217) (s1872407,get4 s1872407 0) p1872407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h39 h55 h59 h61 h62 h69 h75 h79 h95 h96 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872407 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z2721 u55 55) u61 61),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 (R u75 Z761 75) 79),Z3637,(R u79 (R u75 Z761 75) 79),(R u79 (R u75 Z761 75) 79)⟩,⟨(R u18 Z1302 18),(R Z3923 u27 27),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),Z4094,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩⟩,⟨⟨Z251,Z2912,Z251,Z251⟩,⟨(R u18 (R u1 Z838 1) 18),Z3739,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1413 32),(R Z3984 u27 27),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R Z2193 u11 11) u47 47) u59 59),Z4150,(R (R (R Z2193 u11 11) u47 47) u59 59),(R (R (R Z2193 u11 11) u47 47) u59 59)⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨Z961,Z3808,Z961,Z961⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z4027 u23 23),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z625,Z3417,Z625,Z625⟩,⟨(R (R Z1180 u95 95) u119 119),Z3875,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1794 u103 103),(R Z4048 u27 27),(R Z1794 u103 103),(R Z1794 u103 103)⟩,Z2538⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2747 u119 119) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z791 32),Z3684,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u82 Z1323 82),Z3931,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2031,Z4115,Z2031,Z2031⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2960 u123 123) u125 125),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z3759,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1478,Z3996,Z1478,Z1478⟩,Z2229⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R u128 (R u127 Z3298 127) 128),(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R u82 Z1007 82),Z3830,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z4034 u27 27) u29 29),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u62 Z2337 62)⟩,⟨⟨(R u79 Z648 79),Z3489,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1202 32),Z3881,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u39 Z1854 39),(R Z4056 u29 29),(R u39 Z1854 39),(R u39 Z1854 39)⟩,(R u98 (R u82 Z2583 82) 98)⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z2753,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z797 32),Z3718,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u75 Z1370 75),Z3942,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2077,Z4126,Z2077,Z2077⟩⟩,⟨⟨Z406,(R u62 Z2966 62),Z406,Z406⟩,⟨(R u82 Z909 82),Z3763,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z4006,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2275⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z3325,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,⟨Z1058,Z3840,Z1058,Z1058⟩,⟨(R u98 Z1731 98),(R Z4040 u27 27),(R u98 Z1731 98),(R u98 Z1731 98)⟩,Z2435⟩,⟨⟨(R u79 Z660 79),Z3524,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1218,Z3904,Z1218,Z1218⟩,⟨(R (R Z1900 u69 69) u103 103),(R Z4062 u29 29),(R (R Z1900 u69 69) u103 103),(R (R Z1900 u69 69) u103 103)⟩,(R (R Z2620 u55 55) u59 59)⟩⟩,⟨⟨⟨Z158,(R u62 Z2773 62),Z158,Z158⟩,⟨(R u79 Z812 79),Z3733,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u32 Z1406 32),Z3948,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2114,Z4142,Z2114,Z2114⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3071,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z917,Z3793,Z917,Z917⟩,⟨(R (R Z1552 u96 96) u126 126),Z4014,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R Z587 u11 11),Z3339,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨Z1167,Z3866,Z1167,Z1167⟩,⟨(R u98 Z1742 98),(R Z4044 u27 27),(R u98 Z1742 98),(R u98 Z1742 98)⟩,Z2488⟩,⟨⟨Z694,Z3617,Z694,Z694⟩,⟨Z1268,Z3915,Z1268,Z1268⟩,⟨(R u98 Z1937 98),Z4086,(R u98 Z1937 98),(R u98 Z1937 98)⟩,Z2652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2722 u55 55) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z3641,(R (R (R u79 Z774 79) u95 95) u111 111),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u18 Z1308 18),(R Z3924 u29 29),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u39 Z2019 39),Z4096,(R u39 Z2019 39),(R u39 Z2019 39)⟩⟩,⟨⟨Z261,(R (R Z2933 u59 59) u61 61),Z261,Z261⟩,⟨(R u82 (R u65 Z859 65) 82),Z3741,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1414,(R Z3986 u29 29),Z1414,Z1414⟩,⟨(R (R (R Z2195 u11 11) u47 47) u59 59),Z4155,(R (R (R Z2195 u11 11) u47 47) u59 59),(R (R (R Z2195 u11 11) u47 47) u59 59)⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,⟨(R u18 Z972 18),Z3809,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z4028 u23 23),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z627,Z3439,Z627,Z627⟩,⟨(R (R Z1181 u95 95) u119 119),Z3876,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 Z1803 34),(R Z4052 u29 29),(R u34 Z1803 34),(R u34 Z1803 34)⟩,Z2539⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z2748 u119 119) u125 125),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u32 Z793 32),Z3686,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u82 Z1325 82),Z3933,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z2064,Z4117,Z2064,Z2064⟩⟩,⟨⟨Z353,(R (R Z2961 u123 123) u125 125),Z353,Z353⟩,⟨(R u18 (R Z900 u2 2) 18),Z3760,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1490,Z3998,Z1490,Z1490⟩,Z2230⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨Z1023,Z3831,Z1023,Z1023⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z4036 u27 27),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R u62 Z2339 62)⟩,⟨⟨Z654,Z3493,Z654,Z654⟩,⟨Z1212,Z3896,Z1212,Z1212⟩,⟨Z1861,(R Z4058 u29 29),Z1861,Z1861⟩,(R u98 (R u82 Z2586 82) 98)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R u62 Z2755 62),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u79 Z805 79),Z3719,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R u75 Z1375 75),(R Z3943 u23 23),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2089,Z4134,Z2089,Z2089⟩⟩,⟨⟨(R u1 Z415 1),(R u62 Z2977 62),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u82 Z912 82),Z3764,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4008,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2276⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z3328,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨Z1064,Z3858,Z1064,Z1064⟩,⟨(R u98 Z1732 98),(R Z4041 u27 27),(R u98 Z1732 98),(R u98 Z1732 98)⟩,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z663,Z3553,Z663,Z663⟩,⟨Z1235,Z3907,Z1235,Z1235⟩,⟨(R (R Z1901 u69 69) u103 103),(R Z4063 u29 29),(R (R Z1901 u69 69) u103 103),(R (R Z1901 u69 69) u103 103)⟩,(R (R Z2641 u119 119) u123 123)⟩⟩,⟨⟨⟨Z159,(R Z2805 u126 126),Z159,Z159⟩,⟨(R Z829 u96 96),Z3735,(R Z829 u96 96),(R Z829 u96 96)⟩,⟨(R u32 Z1407 32),Z3959,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u34 Z2126 34),Z4144,(R u34 Z2126 34),(R u34 Z2126 34)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3092 u59 59) u64 64),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z948,Z3794,Z948,Z948⟩,⟨(R u32 (R u31 Z1607 31) 32),(R (R Z4017 u23 23) u27 27),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R Z588 u11 11),Z3341,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R Z1176 u95 95),Z3868,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u39 Z1751 39),(R Z4045 u27 27),(R u39 Z1751 39),(R u39 Z1751 39)⟩,Z2499⟩,⟨⟨Z695,Z3619,Z695,Z695⟩,⟨Z1273,Z3916,Z1273,Z1273⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z4089,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩,Z2664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2724 u55 55) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z777,Z3672,Z777,Z777⟩,⟨(R u82 Z1316 82),Z3927,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u39 Z2020 39),Z4098,(R u39 Z2020 39),(R u39 Z2020 39)⟩⟩,⟨⟨Z300,(R (R Z2938 u59 59) u61 61),Z300,Z300⟩,⟨(R u82 (R u65 Z862 65) 82),Z3756,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1441 u96 96),Z3990,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R (R Z2196 u11 11) u47 47) u59 59),Z4162,(R (R (R Z2196 u11 11) u47 47) u59 59),(R (R (R Z2196 u11 11) u47 47) u59 59)⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R u128 (R u127 Z3295 127) 128),(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R u18 Z985 18),Z3823,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z4029 u23 23),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2329⟩,⟨⟨(R u79 Z645 79),Z3458,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1182,Z3878,Z1182,Z1182⟩,⟨(R u98 Z1828 98),(R Z4054 u29 29),(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R u34 (R u18 Z2557 18) 34)⟩⟩,⟨⟨⟨Z88,(R (R Z2750 u119 119) u125 125),Z88,Z88⟩,⟨(R u32 Z794 32),Z3697,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u82 Z1329 82),Z3937,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2065,Z4121,Z2065,Z2065⟩⟩,⟨⟨Z377,(R (R Z2964 u123 123) u125 125),Z377,Z377⟩,⟨(R u82 Z901 82),Z3761,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z4000,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2233⟩,⟨⟨(R u75 Z554 75),Z3317,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R (R Z1044 u23 23) u29 29),Z3833,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z4037 u27 27),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R u62 Z2345 62)⟩,⟨⟨(R u79 Z656 79),Z3495,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1214,(R Z3901 u27 27),Z1214,Z1214⟩,⟨(R u39 Z1866 39),(R Z4059 u29 29),(R u39 Z1866 39),(R u39 Z1866 39)⟩,(R u98 (R u82 Z2587 82) 98)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u62 Z2767 62),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u79 Z807 79),Z3721,(R u79 Z807 79),(R u79 Z807 79)⟩,⟨(R u75 Z1381 75),(R Z3944 u27 27),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2109,Z4137,Z2109,Z2109⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R u62 Z2978 62),(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u82 Z914 82),Z3789,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1500,Z4010,Z1500,Z1500⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u75 Z562 75),Z3333,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u18 Z1077 18),Z3860,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u98 Z1737 98),(R Z4042 u27 27),(R u98 Z1737 98),(R u98 Z1737 98)⟩,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R Z669 u69 69),Z3614,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1256 u27 27) u29 29),Z3909,(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨Z1929,Z4082,Z1929,Z1929⟩,(R (R Z2642 u119 119) u123 123)⟩⟩,⟨⟨⟨Z249,Z2859,Z249,Z249⟩,⟨Z830,Z3737,Z830,Z830⟩,⟨(R u32 Z1411 32),(R Z3982 u23 23),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u98 Z2151 98),Z4146,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨Z460,(R (R Z3094 u59 59) u64 64),Z460,Z460⟩,⟨Z950,Z3801,Z950,Z950⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z4021 u23 23),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R Z590 u11 11),Z3399,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3873,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u39 Z1763 39),(R Z4046 u27 27),(R u39 Z1763 39),(R u39 Z1763 39)⟩,Z2525⟩,⟨⟨(R u79 (R u75 Z751 75) 79),Z3620,(R u79 (R u75 Z751 75) 79),(R u79 (R u75 Z751 75) 79)⟩,⟨Z1274,Z3921,Z1274,Z1274⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),Z4090,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩,Z2665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2726 u55 55) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z789 32),Z3680,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u82 Z1319 82),Z3929,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u39 Z2021 39),Z4100,(R u39 Z2021 39),(R u39 Z2021 39)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2959 u123 123) u125 125),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z3758,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1446 u96 96),Z3992,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2217 u111 111) u123 123),Z4165,(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩⟩,⟨⟨(R u75 Z548 75),(R u128 (R u127 Z3296 127) 128),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u82 Z998 82),Z3829,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z4031 u23 23),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u62 Z2332 62)⟩,⟨⟨(R u79 Z647 79),Z3488,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1199 32),Z3879,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1852,(R Z4055 u29 29),Z1852,Z1852⟩,(R u98 (R u82 Z2577 82) 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z2752 u119 119) u125 125),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z796 32),Z3716,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u82 Z1332 82),Z3938,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2076,Z4122,Z2076,Z2076⟩⟩,⟨⟨Z379,Z2965,Z379,Z379⟩,⟨(R u82 Z903 82),Z3762,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4003,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2242⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z3318,(R u79 (R u75 Z555 75) 79),(R u79 (R u75 Z555 75) 79)⟩,⟨Z1051,Z3837,Z1051,Z1051⟩,⟨(R u98 Z1730 98),(R Z4039 u27 27),(R u98 Z1730 98),(R u98 Z1730 98)⟩,Z2359⟩,⟨⟨(R u79 Z657 79),Z3496,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1215,(R Z3902 u29 29),Z1215,Z1215⟩,⟨(R u39 Z1867 39),(R Z4061 u29 29),(R u39 Z1867 39),(R u39 Z1867 39)⟩,(R (R Z2616 u55 55) u59 59)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u62 Z2768 62),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z810 79),Z3722,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3945 u29 29),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2112,Z4139,Z2112,Z2112⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z3017 u126 126),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u82 (R Z916 u66 66) 82),Z3791,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z4012,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z565,Z3335,Z565,Z565⟩,⟨(R u18 Z1083 18),Z3861,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u98 Z1740 98),(R Z4043 u27 27),(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z671,Z3616,Z671,Z671⟩,⟨Z1262,Z3914,Z1262,Z1262⟩,⟨(R u98 Z1936 98),Z4084,(R u98 Z1936 98),(R u98 Z1936 98)⟩,(R (R Z2646 u119 119) u123 123)⟩⟩,⟨⟨⟨Z250,(R (R Z2883 u55 55) u64 64),Z250,Z250⟩,⟨(R u18 (R u1 Z836 1) 18),Z3738,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u32 Z1412 32),(R Z3983 u27 27),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u98 Z2160 98),Z4148,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z3096 u59 59) u64 64),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z960,Z3806,Z960,Z960⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z4024 u23 23),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z618,Z3412,Z618,Z618⟩,⟨(R (R Z1179 u95 95) u119 119),Z3874,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u39 Z1764 39),(R Z4047 u27 27),(R u39 Z1764 39),(R u39 Z1764 39)⟩,Z2537⟩,⟨⟨(R u79 (R u75 Z755 75) 79),Z3632,(R u79 (R u75 Z755 75) 79),(R u79 (R u75 Z755 75) 79)⟩,⟨(R u18 Z1297 18),(R Z3922 u23 23),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R (R u39 Z1983 39) u47 47) u55 55),Z4092,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩,Z2670⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872407 ok1872407)
