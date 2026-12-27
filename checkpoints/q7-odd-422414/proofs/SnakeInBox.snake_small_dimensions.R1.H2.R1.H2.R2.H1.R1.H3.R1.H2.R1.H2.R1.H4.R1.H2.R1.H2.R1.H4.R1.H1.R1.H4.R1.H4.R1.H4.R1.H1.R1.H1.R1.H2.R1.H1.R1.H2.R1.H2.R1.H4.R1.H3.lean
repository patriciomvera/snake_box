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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 131955757547606) (lf 548883) (lf 548883)) (lf 3825639475) (lf 136903762043093) (lf 3326245)) (node (lf 14563877001) (lf 4094124061) (lf 53332555800657) (lf 3490135)) (node (lf 1482921) (lf 7047159881) (lf 136905372803273) (lf 3219847)) (node (lf 7315267629) (lf 123709085524113) (lf 8121131093) (lf 12214255651))) (node (node (node (lf 1663119) (lf 133055940280416) (lf 1663119) (lf 1663119)) (lf 31339772796967) (lf 50033349713947) (lf 3391797)) (node (lf 14698373275) (lf 4228341815) (lf 63229100089443) (lf 3162467)) (node (lf 127005338443943) (lf 14698520779) (lf 129758144512170) (lf 85771570872336)) (node (lf 97318524510375) (lf 119861130461395) (lf 1693419987324829752) (lf 119858445107246))) (node (node (node (lf 1433743) (lf 133056611369066) (lf 1433743) (lf 1433743)) (lf 66524279136281) (lf 6510321755) (lf 3375425)) (node (lf 1319067) (lf 1441184869865881632) (lf 2007269) (lf 3391851)) (node (lf 11342766217) (lf 15906513101) (lf 1080994217999302828) (lf 85772107743256)) (node (lf 7583703081) (lf 14295916693) (lf 25636356158) (lf 126456051843126))) (node (node (lf 29139004497941) (lf 33539064422427) (lf 121510733455517) (lf 3244363)) (node (lf 10805813393) (lf 6912811079) (lf 66528037642343) (lf 3391859)) (node (lf 102816082665643) (lf 1712209) (lf 63228563054643) (lf 10469269532)) (node (lf 32439150206995) (lf 1777753) (lf 3383707) (lf 14362001475)))) (node (node (node (node (lf 4765048839) (lf 14630559834) (lf 4765048839) (lf 4765048839)) (lf 7852204085) (lf 123709622509721) (lf 3244331)) (node (lf 50031738724379) (lf 4094124061) (lf 12986944728738600517664) (lf 3440987)) (node (lf 1876149) (lf 15638012103) (lf 59930565173323) (lf 3441021)) (node (lf 15906218155) (lf 50033618231379) (lf 136905641320629) (lf 14630469667))) (node (node (node (lf 909820593553129612) (lf 15705350250) (lf 909820593553129612) (lf 909820593553129612)) (lf 1396149973036711974) (lf 12765570287405265141786) (lf 3473719)) (node (lf 85837127663781805736280084) (lf 4228358193) (lf 133606435250403) (lf 3359079)) (node (lf 126455515512999) (lf 1679437) (lf 1941613) (lf 102264245534736)) (node (lf 96768768655502) (lf 1744981) (lf 136905641238745) (lf 126455514972206))) (node (node (node (lf 82209907429036952849072140) (lf 136355683172466) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8120639529) (lf 6241869853) (lf 3506497)) (node (lf 1318945) (lf 811075) (lf 1612345848116297798) (lf 3539307)) (node (lf 15637815465) (lf 15906480269) (lf 62129722499121) (lf 102264782405656)) (node (lf 132503030849709) (lf 14832803989) (lf 16644964576) (lf 136351656640566))) (node (node (lf 116560313385109) (lf 11584834533905444192282) (lf 1008927827197329612) (lf 3408207)) (node (lf 15100813457) (lf 6912794631) (lf 66527500754985) (lf 3539315)) (node (lf 129205167038635) (lf 7583965257) (lf 1666395090623021106) (lf 10469531676)) (node (lf 63225610002451) (lf 66526963769431) (lf 3424537) (lf 1876035)))) (node (node (node (node (lf 109961364504713) (lf 131956025983066) (lf 109961364504713) (lf 109961364504713)) (lf 12416622771) (lf 123709622493337) (lf 3440943)) (node (lf 12550643867) (lf 499741) (lf 15101305041) (lf 3318163)) (node (lf 56628003282983) (lf 15638012041) (lf 1630362445917470794) (lf 3359103)) (node (lf 15906218125) (lf 50033618214931) (lf 2039929) (lf 15704342563))) (node (node (node (lf 13758603405) (lf 16242221170) (lf 13758603405) (lf 13758603405)) (lf 101167352135846) (lf 120960977617098) (lf 3326265)) (node (lf 103914654638221) (lf 4094107697) (lf 1876069) (lf 3506535)) (node (lf 3825541159) (lf 6241787981) (lf 7584194605) (lf 123154966773776)) (node (lf 3288719401) (lf 6241853525) (lf 7852499005) (lf 136351119769646))) (node (node (lf 7674638256168252850316) (lf 136901614297257) (lf 53332555702301) (lf 3195205)) (node (lf 2214830097) (lf 1745097) (lf 128108608643271) (lf 3375473)) (node (lf 8560118009301034123400) (lf 6376005703) (lf 1657386792527724592) (lf 123155503644696)) (node (lf 132503030800529) (lf 12617996333166656897094) (lf 3285391) (lf 123157785346106))) (node (node (lf 1761463) (lf 103366643826858) (lf 1008927826794610844) (lf 3539279)) (node (lf 123705863905425) (lf 14362935495) (lf 108807751456828358694338600) (lf 3252619)) (node (lf 15772115115) (lf 62128917192781) (lf 134156727894226) (lf 10469810204)) (node (lf 102816619602099) (lf 66526963769429) (lf 3490077) (lf 16241279043)))) (node (node (node (node (lf 1400973) (lf 15369764960) (lf 1400973) (lf 1400973)) (lf 16443187381) (lf 1794139) (lf 3211569)) (node (lf 120409073885339) (lf 103915929829532) (lf 15101272225) (lf 3473761)) (node (lf 56628540137479) (lf 7181279307) (lf 130307900334283) (lf 3473791)) (node (lf 11142112670088899674150) (lf 120410953392339) (lf 66527500640313) (lf 100067235512366))) (node (node (node (lf 3154239495) (lf 131956831289446) (lf 3154239495) (lf 3154239495)) (lf 3825655849) (lf 120410617757850) (lf 3473723)) (node (lf 8117288054694580748428) (lf 1441185969646010416) (lf 958565) (lf 3228009)) (node (lf 7046897705) (lf 14027432139) (lf 132507057873069) (lf 128652524994576)) (node (lf 62125695688721) (lf 7852433429) (lf 208914994659388) (lf 119858981978166))) (node (node (lf 3422773267) (lf 833265998702641304) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 6509830169) (lf 1876181) (lf 1044962122311188646) (lf 3482023)) (node (lf 58827831894059) (lf 1504253957957566534) (lf 1085497268139327664) (lf 128653061865496)) (node (lf 1080961228892078224) (lf 119311441748167) (lf 3449251) (lf 128655343566906))) (node (node (lf 10330573028833030774804) (lf 102816283967642) (lf 6376087639) (lf 3359063)) (node (lf 417827) (lf 5973286983) (lf 132506789404841) (lf 3449251)) (node (lf 4094009387) (lf 62128917192721) (lf 133605831098546) (lf 131951865233436)) (node (lf 102266796671155) (lf 53332287234073) (lf 3195173) (lf 14362124374))))) (node (node (node (node (node (lf 1161964990027153414) (lf 133055269191766) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 4094074931) (lf 119311441764505) (lf 3162407)) (node (lf 7969822190145161560200) (lf 499771) (lf 53332555800609) (lf 3539287)) (node (lf 1876137) (lf 7047028745) (lf 8855486620552901755048) (lf 3375485)) (node (lf 7315365933) (lf 132506252353681) (lf 8121131061) (lf 12482723875))) (node (node (node (lf 1400987) (lf 136354475212896) (lf 1400987) (lf 1400987)) (lf 11437260579666835947558) (lf 12765570287955625001034) (lf 3359031)) (node (lf 1286173) (lf 4228341807) (lf 106993846205060452603936802) (lf 3260771)) (node (lf 127005875314855) (lf 15772262603) (lf 129758144315562) (lf 9663963152)) (node (lf 792729753094504590) (lf 133055269994707) (lf 16712114409) (lf 123156980039726))) (node (node (node (lf 1187857) (lf 136355146301546) (lf 1187857) (lf 1187857)) (lf 3825639449) (lf 53332555816989) (lf 3408193)) (node (lf 1319055) (lf 581699) (lf 1892455) (lf 3441003)) (node (lf 15637749927) (lf 14027432077) (lf 1974385) (lf 10200834072)) (node (lf 7583703057) (lf 14832836821) (lf 2040049) (lf 128655075131446))) (node (node (lf 46731190542357) (lf 11584834534455804051498) (lf 121510733389981) (lf 3293515)) (node (lf 15100813469) (lf 56630687899719) (lf 62129454243913) (lf 3424627)) (node (lf 11745468587) (lf 6510223437) (lf 1666395641519816786) (lf 95667980976156)) (node (lf 63225878454323) (lf 53332287348821) (lf 3375377) (lf 14630469699)))) (node (node (node (node (lf 13745036271623) (lf 15369715802) (lf 13745036271623) (lf 13745036271623)) (lf 4094074901) (lf 136903762043081) (lf 3309867)) (node (lf 50031738707987) (lf 4094074909) (lf 12986944728738600452128) (lf 3473755)) (node (lf 125356406571176) (lf 14564335817) (lf 59930565173291) (lf 3473789)) (node (lf 12685025453) (lf 63227757764691) (lf 134706483601589) (lf 15033172003))) (node (node (node (lf 1155085) (lf 16107044965) (lf 1155085) (lf 1155085)) (lf 12416639155) (lf 121510733439179) (lf 3506487)) (node (lf 85837127663781805736280076) (lf 4228325425) (lf 128658297356515) (lf 3408231)) (node (lf 126456052383911) (lf 5436448843) (lf 7584194667) (lf 9664225296)) (node (lf 96218677297294) (lf 5973385299) (lf 1121530463204868280) (lf 128654538260526))) (node (node (lf 6493974569610265067656) (lf 8120639513) (lf 6510321749) (lf 3522881)) (node (lf 18143888220177) (lf 630857) (lf 1612345848116297766) (lf 3244397)) (node (lf 12416524425) (lf 8707854109071898132620) (lf 62129454063665) (lf 10201096216)) (node (lf 132503030849705) (lf 16443416725) (lf 3162371) (lf 12482797626))) (node (node (lf 1499289) (lf 103916399648939) (lf 1008927827197329564) (lf 3440975)) (node (lf 88521223381137) (lf 56630687883271) (lf 66528037642313) (lf 3277173)) (node (lf 12550791339) (lf 7584096337) (lf 134706483716307) (lf 117658213859356)) (node (lf 92484965266054652776169490) (lf 53332287348761) (lf 3522841) (lf 15435874371)))) (node (node (node (node (lf 109962438312073) (lf 133055537627226) (lf 109962438312073) (lf 109962438312073)) (lf 12685058227) (lf 123709622395033) (lf 3457327)) (node (lf 14698127515) (lf 103916399665309) (lf 123709890896033) (lf 3375457)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 1630362445917470762) (lf 3383707)) (node (lf 1433647) (lf 63227757748243) (lf 66528306077785) (lf 16107044899))) (node (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 1515577) (lf 120960977617050) (lf 3359035)) (node (lf 121506840682637) (lf 4094107681) (lf 827491) (lf 3539303)) (node (lf 7046766631) (lf 7315529805) (lf 7315497005) (lf 9664503824)) (node (lf 62125695688745) (lf 7852466261) (lf 7315628093) (lf 102266795671606))) (node (node (lf 7674638256168252850312) (lf 136901614297241) (lf 6510321693) (lf 3227973)) (node (lf 6509830173) (lf 1876169) (lf 128108608643239) (lf 3408241)) (node (lf 1400875) (lf 6376005647) (lf 1657386792259289136) (lf 10201374744)) (node (lf 1080961229026328744) (lf 1540282755513507922) (lf 3293443) (lf 12483076154))) (node (node (lf 14362787992) (lf 103366643826842) (lf 6510338139) (lf 3162451)) (node (lf 1008894837687255184) (lf 15436677319) (lf 108807751488355205353373736) (lf 3375481)) (node (lf 1053944579064430763) (lf 53331750395921) (lf 134156727894194) (lf 15369207836)) (node (lf 133602945179827) (lf 53332287332377) (lf 3522845) (lf 16643981379)))) (node (node (node (node (lf 1663117) (lf 126458870415456) (lf 1663117) (lf 1663117)) (lf 12685058197) (lf 52233044189267) (lf 3244337)) (node (lf 1532059) (lf 516155) (lf 15101206689) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 7181393995) (lf 130307900137643) (lf 3506559)) (node (lf 11142112670088899674126) (lf 133605092925651) (lf 1693419988130267224) (lf 102266258800686))) (node (node (node (lf 1187983) (lf 133056342933606) (lf 1187983) (lf 1187983)) (lf 3825655833) (lf 1810525) (lf 3506491)) (node (lf 8117414157133615939732) (lf 1441185969646010400) (lf 1876195) (lf 3309929)) (node (lf 7046766601) (lf 14832738507) (lf 130307900154029) (lf 131951059927056)) (node (lf 3288702993) (lf 14564368595) (lf 208914457788476) (lf 123157516910646))) (node (node (lf 5570256915) (lf 1116994424494424216) (lf 123709890978005) (lf 3211591)) (node (lf 6509830161) (lf 125358554317000) (lf 127558852591782) (lf 3506545)) (node (lf 10994520702001000833058) (lf 1504253957957566478) (lf 1990771) (lf 131951596797976)) (node (lf 1466419) (lf 14564384979) (lf 3482023) (lf 131953878499386))) (node (node (lf 10330573028833030774792) (lf 1548349) (lf 778331) (lf 3408215)) (node (lf 811043) (lf 7047028807) (lf 136904835915977) (lf 3506553)) (node (lf 7315234859) (lf 132506252353741) (lf 2007157) (lf 133051376877596)) (node (lf 133053122248883) (lf 66526963769369) (lf 3227941) (lf 15369683030))))) (node (node (node (node (node (lf 2617368583) (lf 136353804124246) (lf 2617368583) (lf 2617368583)) (lf 4094107701) (lf 123709622509769) (lf 3309863)) (node (lf 1269787) (lf 4094124085) (lf 53332555735073) (lf 3359067)) (node (lf 1482925) (lf 14027399367) (lf 9150666052578913616040) (lf 3391869)) (node (lf 11879686315) (lf 1080978823225868432) (lf 112434528969722038816768052) (lf 548899))) (node (node (node (lf 1663131) (lf 15436914790) (lf 1663131) (lf 1663131)) (lf 1396149973103861810) (lf 12765570287955625000986) (lf 3408183)) (node (lf 33537319477275) (lf 4228309039) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 127005875364007) (lf 15772377291) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 96768768688294) (lf 133055538430163) (lf 16712114393) (lf 11677769774))) (node (node (node (lf 26940249612303) (lf 133057014022256) (lf 26940249612303) (lf 26940249612303)) (lf 8120639541) (lf 6241869909) (lf 3440961)) (node (lf 1269903) (lf 614467) (lf 57731273482311) (lf 3457387)) (node (lf 12416589993) (lf 15906611405) (lf 62129722695761) (lf 95667712540696)) (node (lf 91882494582086001678942224) (lf 16443449557) (lf 2040033) (lf 131953610063926))) (node (node (lf 10182981059645284720658) (lf 11584834534455804051482) (lf 123709890928797) (lf 3342667)) (node (lf 10805780625) (lf 6912925767) (lf 62129454243881) (lf 3473779)) (node (lf 129204361732267) (lf 7583965261) (lf 1666395641519816754) (lf 100066027552796)) (node (lf 32439284424723) (lf 66526426882133) (lf 3277077) (lf 15033172035)))) (node (node (node (node (lf 40133852274697) (lf 126458467762266) (lf 40133852274697) (lf 40133852274697)) (lf 7852236853) (lf 119311441666201) (lf 3326251)) (node (lf 1270046982634954770) (lf 499765) (lf 12986944728738332016672) (lf 3490139)) (node (lf 1368103) (lf 15638077641) (lf 59930564976683) (lf 3506557)) (node (lf 15906250925) (lf 63228026200147) (lf 1103514964915290292) (lf 1876003))) (node (node (node (lf 10537279629) (lf 16108003440) (lf 10537279629) (lf 10537279629)) (lf 12416639143) (lf 121510733439131) (lf 3522871)) (node (lf 121506840682651) (lf 4228325409) (lf 133056343867619) (lf 3424615)) (node (lf 1384489) (lf 6241755211) (lf 7315742765) (lf 117657408552976)) (node (lf 1450033) (lf 6241820755) (lf 7852630109) (lf 131953073193006))) (node (node (lf 7674566190327676371080) (lf 94300641405253634983526424) (lf 53332555767837) (lf 3547567)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3309933)) (node (lf 15637881001) (lf 5436432455) (lf 1657386792527921232) (lf 117657945423896)) (node (lf 132503030849681) (lf 1761367) (lf 3187075) (lf 117660227125306))) (node (node (lf 1761433) (lf 102816351084699) (lf 1008927827197264028) (lf 3457359)) (node (lf 123705863938201) (lf 98531217821732469624815622) (lf 66528037642281) (lf 3309941)) (node (lf 129205167055019) (lf 6510223377) (lf 134706483716275) (lf 119857237147676)) (node (lf 92487031301390908245950482) (lf 66526426882121) (lf 3244315) (lf 15704342595)))) (node (node (node (node (lf 1171597) (lf 136354072559706) (lf 1171597) (lf 1171597)) (lf 16443154611) (lf 9150593986187843240136) (lf 3506479)) (node (lf 12550643867) (lf 103916399599773) (lf 15101304993) (lf 3408225)) (node (lf 30239724199943) (lf 1663051) (lf 1630362445917274154) (lf 3408255)) (node (lf 26941189349415) (lf 63228026183699) (lf 66528306077753) (lf 16241279011))) (node (node (node (lf 1140973575) (lf 16644874360) (lf 1140973575) (lf 1140973575)) (lf 3825655861) (lf 120960977551514) (lf 3391803)) (node (lf 121508719763613) (lf 4094042145) (lf 860261) (lf 3178857)) (node (lf 3825606697) (lf 5436448781) (lf 110016382146554406048989228) (lf 15369109520)) (node (lf 3288719377) (lf 5973385237) (lf 208914994790492) (lf 12214362166))) (node (node (lf 7674638256168252833928) (lf 136901614280857) (lf 6241820701) (lf 3260741)) (node (lf 2214797329) (lf 1745101) (lf 127558852821190) (lf 3441009)) (node (lf 32438747504683) (lf 5033746447) (lf 16175177905) (lf 15369175064)) (node (lf 1080961229026328720) (lf 1540282755513507910) (lf 3326211) (lf 15369453626))) (node (node (lf 48932092846101) (lf 103366643761306) (lf 6510338135) (lf 3277139)) (node (lf 319523) (lf 1646665) (lf 136905372803303) (lf 3408249)) (node (lf 1417261) (lf 62128917192777) (lf 134156727763122) (lf 126454307012636)) (node (lf 133603213615283) (lf 66526426865689) (lf 3244321) (lf 119861129461846)))) (node (node (node (node (lf 1269903) (lf 128657893703776) (lf 1269903) (lf 1269903)) (lf 16443220149) (lf 51133398278219) (lf 3162419)) (node (lf 1794203) (lf 516151) (lf 1013430876934635680) (lf 3514795)) (node (lf 88859811120682653817520134) (lf 12175328519691929477186) (lf 129207851638955) (lf 3539327)) (node (lf 11142112670088899641358) (lf 133605361361107) (lf 1693419988130267192) (lf 11677491246))) (node (node (node (lf 11745239183) (lf 136354877866086) (lf 11745239183) (lf 11745239183)) (lf 8120639543) (lf 53332555817045) (lf 3522875)) (node (lf 8117414157133615939724) (lf 1441185969645944864) (lf 1908965) (lf 3342697)) (node (lf 11879653543) (lf 15906480331) (lf 1080994218402152652) (lf 133050571571216)) (node (lf 7583703085) (lf 14832804051) (lf 1711431637323710524) (lf 12214640694))) (node (node (lf 5570453523) (lf 1531963) (lf 123709890977997) (lf 3293511)) (node (lf 10625756950164750401552) (lf 1630279) (lf 127008761233574) (lf 3539313)) (node (lf 10994736874783114616866) (lf 1504253957957533710) (lf 64329148555315) (lf 133051108442136)) (node (lf 32439284441139) (lf 14430134471) (lf 3514795) (lf 133053390143546))) (node (node (lf 12416458905) (lf 4094124085) (lf 778327) (lf 3424599)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 136904835915945) (lf 3539321)) (node (lf 4094042157) (lf 123709085556881) (lf 8121131123) (lf 136349911810076)) (node (lf 133053390684339) (lf 66526426767385) (lf 3260709) (lf 126458199326806))))) (node (node (node (node (node (lf 4764852231) (lf 123159932829786) (lf 4764852231) (lf 4764852231)) (lf 3825639445) (lf 136904298930391) (lf 3162411)) (node (lf 50029725442067) (lf 4094124077) (lf 12986944728738600517712) (lf 3391835)) (node (lf 1876141) (lf 14564270279) (lf 1925227) (lf 3416479)) (node (lf 12684992683) (lf 1728595) (lf 136905641320661) (lf 14362001443))) (node (node (node (lf 1663147) (lf 15704342629) (lf 1663147) (lf 1663147)) (lf 1396149973103861798) (lf 12765570287955624935450) (lf 3424567)) (node (lf 51129505521691) (lf 4228358201) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 100067236446375) (lf 128657491853515) (lf 129207784521898) (lf 100065222246416)) (node (lf 96768768688270) (lf 133055538446547) (lf 16712114361) (lf 15369355310))) (node (node (node (lf 44532435656719) (lf 136355548954736) (lf 44532435656719) (lf 44532435656719)) (lf 3825541145) (lf 6241869901) (lf 3473729)) (node (lf 10738679950) (lf 680003) (lf 57731273482279) (lf 3506539)) (node (lf 11879653513) (lf 14832738445) (lf 62129722695729) (lf 100065759117336)) (node (lf 97318524526737) (lf 16443482325) (lf 1974497) (lf 133053121708086))) (node (node (lf 99516339658901) (lf 11584834534455803985946) (lf 123709890863261) (lf 3359055)) (node (lf 15100813465) (lf 5839052807) (lf 66527500755017) (lf 3506547)) (node (lf 12550774955) (lf 6510223433) (lf 1666395641519685682) (lf 102265050841116)) (node (lf 63225878470707) (lf 53332287348809) (lf 3375385) (lf 827459)))) (node (node (node (node (lf 110512261177481) (lf 128657491050586) (lf 110512261177481) (lf 110512261177481)) (lf 93091568025198314593337364) (lf 136903762043033) (lf 3359023)) (node (lf 1286299) (lf 499757) (lf 15101305049) (lf 3244381)) (node (lf 30239724216359) (lf 15638143177) (lf 58830516477995) (lf 3539325)) (node (lf 15906349229) (lf 63228026216531) (lf 1117027413064843444) (lf 15435874339))) (node (node (node (lf 13758505101) (lf 16241279077) (lf 13758505101) (lf 13758505101)) (lf 12282388647) (lf 120410684874907) (lf 3211577)) (node (lf 121508719730843) (lf 4228259873) (lf 133056612303075) (lf 3457383)) (node (lf 3288670247) (lf 7315497035) (lf 7584194637) (lf 119856431841296)) (node (lf 3288719405) (lf 7852433491) (lf 7852630077) (lf 133052584837166))) (node (node (lf 7674638247921714299016) (lf 136901614297269) (lf 6510321741) (lf 3178821)) (node (lf 53328528777241) (lf 1679561) (lf 1612345298024710182) (lf 3285391)) (node (lf 15637749897) (lf 6376005707) (lf 1657386792527921200) (lf 119856968712216)) (node (lf 132503030833297) (lf 48934106587207) (lf 3227907) (lf 119859250413626))) (node (node (lf 14429905049) (lf 846779546229620890) (lf 995415378645057692) (lf 3490127)) (node (lf 123705863938193) (lf 127008023060679) (lf 108807456308923179341512744) (lf 3342709)) (node (lf 15772016811) (lf 7583965201) (lf 133605898215603) (lf 123155772080156)) (node (lf 92487031319405306755432466) (lf 66526426882073) (lf 3326235) (lf 16107044931)))) (node (node (node (node (lf 1269901) (lf 15033213024) (lf 1269901) (lf 1269901)) (lf 12685090997) (lf 9150593986187708924056) (lf 3522863)) (node (lf 14698127515) (lf 103916332548268) (lf 15101272273) (lf 3440993)) (node (lf 56628540203047) (lf 6107537483) (lf 1630361895557480490) (lf 3441023)) (node (lf 25841409253391) (lf 102157552558725185994768402) (lf 66528305946681) (lf 16643981347))) (node (node (node (lf 3154255887) (lf 128658296356966) (lf 3154255887) (lf 3154255887)) (lf 66524279136309) (lf 990912328639266970) (lf 3440955)) (node (lf 6936696433977169445004) (lf 3825606689) (lf 893029) (lf 3211625)) (node (lf 7046832169) (lf 7315628109) (lf 132507057873101) (lf 126453501706256)) (node (lf 7583703087) (lf 7852499029) (lf 208914994790460) (lf 117659958689846))) (node (node (lf 5570207763) (lf 136901614182553) (lf 6241755165) (lf 3293509)) (node (lf 53328528744465) (lf 1876173) (lf 127558852821158) (lf 3457393)) (node (lf 58827831877675) (lf 6375956495) (lf 16175145137) (lf 126454038577176)) (node (lf 1080961229026295952) (lf 1540282755446358086) (lf 3350935) (lf 126456320278586))) (node (node (lf 10330428900450345582600) (lf 846779546229620890) (lf 794719) (lf 3342675)) (node (lf 352291) (lf 5436416071) (lf 132506789404873) (lf 3424633)) (node (lf 3288703019) (lf 53331750363153) (lf 1099011914909499570) (lf 128653330300956)) (node (lf 133603213631667) (lf 66526963769417) (lf 3178789) (lf 123159664394326)))) (node (node (node (node (lf 1400975) (lf 131956428636256) (lf 1400975) (lf 1400975)) (lf 1499191) (lf 52232909905995) (lf 3277107)) (node (lf 14698373275) (lf 516143) (lf 1859683) (lf 3539297)) (node (lf 100617059377319) (lf 129207314784459) (lf 129758144512202) (lf 83572547584016)) (node (lf 11142112669538808283150) (lf 133605361377491) (lf 1693419988130136120) (lf 117659421818926))) (node (node (node (lf 11745239183) (lf 131957099724906) (lf 11745239183) (lf 11745239183)) (lf 66524279136297) (lf 53332555817037) (lf 3350935)) (node (lf 8117414155484147122316) (lf 1441185969377509408) (lf 1941733) (lf 3359083)) (node (lf 12416524455) (lf 14832771277) (lf 1080994218402152620) (lf 136349106503696)) (node (lf 3288670225) (lf 16443416787) (lf 778303) (lf 15369420854))) (node (node (lf 15944596496403) (lf 33539064487963) (lf 123709890977949) (lf 3162443)) (node (lf 10805813401) (lf 5839069255) (lf 1908841) (lf 3359091)) (node (lf 10994736881380184383522) (lf 1504253957554880526) (lf 64329148424243) (lf 136349643374616)) (node (lf 63225610018867) (lf 118761685926086) (lf 3547567) (lf 136351925076026))) (node (node (lf 12416393353) (lf 4094124077) (lf 1843297) (lf 3473751)) (node (lf 1417385) (lf 7047094345) (lf 128108608430249) (lf 3187075)) (node (lf 3288702989) (lf 132506252353737) (lf 7852679221) (lf 11677319203)) (node (lf 1482805) (lf 123709622509781) (lf 3309861) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c92425c39f07bd 0xd62426c1c3036e 0x1322427c36b08ee 0x132a428c2c30592) (w 0x154a429c0f501f6 0x1c4c3544855909a 0x216637c861090af 0x216e40d84e11045)) (q (w 0x190242ec3fb0ead 0x177c325485f8e26 0x20f442e881a8c97 0x2186042827290bb) (w 0x1914431c6f90ded 0x1bdc37c86d490cb 0x21a60e182be90cf 0xb6a435c4a909a9))) (q (q (w 0x1c4c307440d881a 0xa7c14e879890db 0x21c637c869690df 0x167c24688738dee) (w 0x21de270859a90eb 0x21e62f087110b81 0x21ee2ec86f70b3d 0x1c4243ec7130d25)) (q (w 0x1704349887f8e26 0x1bca441c48d1103 0x21dc264888590ae 0x1c4c319488789c2) (w 0x22262ed86ae8c67 0x170443fc87f0de5 0x2236379859c9117 0x1412307c85f0c1d)))) (q (q (q (w 0x1c4c368488f8286 0x6aa449c7111123 0x45c0cc489582da 0x22660a98274912f) (w 0x9c244dc86d0da1 0x6dc15f489d83ee 0x20442218778913f 0x228e38d85c09143)) (q (w 0xf42452c2810ef1 0xa743d948a785ba 0x53411848a98536 0x215627088549157) (w 0x22b614f829b0f35 0x1872457c5990aa5 0x7b42fb861d8dfe 0x8f411141ed81fa))) (q (q (w 0x22ce14182b89163 0x16da45ac2190b1d 0x153a45bc583050a 0x1aa20d9c1b309da) (w 0x219c2a748b99122 0x218613d88609177 0x190245ec21103f1 0x1bc432948bf8c66)) (q (w 0x116622c82cd0d1e 0x1a52347c12509ad 0x1e7a460c7050e0e 0x1b43db48c380da) (w 0x1043cc48c580d6 0x23262f08702918f 0x1a6a465c29b0579 0x233e32488cd8d3a))))) (q (q (q (q (w 0x1b6433648d18916 0x19be34e866e91a7 0x176431346158c2a 0x1c14383864291ab) (w 0x2366389868491af 0x177431d48db8d26 0x237638386348c77 0x1f3a31dc63b0d19)) (q (w 0x1c0a46fc095012e 0x234415e48e191b2 0x179436785fc91a3 0x1962032c06501fa) (w 0x179630082cd0bae 0x1032471c7170b81 0x11f43fa440d8806 0x176c30948e588f6))) (q (q (w 0x23a6323819d11cf 0x23ae23b847d0fed 0x23b63db84790f71 0x167a477c7130c45) (w 0x23bc32048f190ca 0x18aa47ac22711e7 0x1be433e45dd8bba 0x23de38986788c57)) (q (w 0x1b6438c48f98de6 0x6742e0861311f7 0x185e2ef86168c27 0x69a47ec62b0cd5) (w 0x8f440248ff82c6 0xfa43e449018f6e 0x1a4a481c7bb0f6e 0x1c1c382490591ee)))) (q (q (q (w 0x242611e8822920f 0x1c042fc490b8f76 0x187a486c0fd0c5e 0x7be2fe81ef0ba2) (w 0xb322e8c7fb0215 0x175c300461f8c9e 0x81c32c85d781fa 0x1040634601859a)) (q (w 0x24462608572921f 0x8c13849138976 0x21b4349491584e6 0x246646782bc922f) (w 0x148a48dc16b0f45 0x12a4290491d82da 0x23a647482bc923f 0x199a490c4750915))) (q (q (w 0x1c1c34349238e26 0x189a493c67b124b 0x4940d5462790b2 0x20ec1c7880c90b3) (w 0xaf442f87109253 0x24b6148892b8b82 0x24be3eb82810ee9 0x1332498c2910ec5)) (q (w 0x2434126493389c2 0x128440e490d9066 0x12ec2608570926b 0x24e60b581a6926f) (w 0x1b5a49dc69d0e35 0x148c257493d8bb6 0xfa43d8493f804a 0x112440349418f3e)))))) (q (q (q (q (q (w 0x63c29149438ede 0xd042a04945830e 0x15f42cf4947897e 0x252e38986be9293) (w 0x2536144815904cd 0x10e24a7c1b5057d 0x226c2a74951870e 0x1b8e37c86e29137)) (q (w 0x1b7a4a9c47b100d 0x217c35f49558e26 0x217e2ef86e88d7f 0x1c0a4abc8d70575) (w 0xe6416d49599296 0x2576383862492b7 0x54c4afc1db04e1 0x1b7e46486de92c3))) (q (q (w 0x1bcc2d048c98b72 0x16e42ec870892c7 0x85c13945d98dee 0x241c37a49658422) (w 0x25a604f80c692cf 0x172a45fc8bf04c9 0xc2fb896b8dfe 0x137c2ce496d81fa)) (q (w 0x25c623b881c92df 0x1b824b9c3fb0b3d 0x255437946e18e0e 0x25de0ac819e92eb) (w 0xaf24bcc23d1085 0xa307c19b0c1e 0x1b4a2e5c5cd0b96 0x15f42b345cd920e)))) (q (q (q (w 0x25f61de847092f7 0x25fe11d823d0ebd 0x26063ef81590f61 0x20824c1c23d0f31) (w 0x11dc3dd498588ee 0x262623b8822930f 0x254a4c5c09f0865 0x45c113495388ee)) (q (w 0x177e2ef863c931b 0x133a4b9c24112e5 0x12ec256498f822e 0x26462ed8628895b) (w 0x76c0f382790fa1 0x8c01285269327 0x7c0108526932b 0x266611e82be932f))) (q (q (w 0x199a4cdc4e10b41 0x176c32348919122 0x154415f85db8dae 0x242623b8908933b) (w 0x66a4cfc1e70ad1 0x23cc112489b9136 0x1b124d1c2bb1343 0x269e31c89a58db2)) (q (w 0x26a60c3818b034d 0x1aba4d5c13d034d 0x79c13249919322 0x1b0638386c0935b) (w 0x269e13389a70a25 0x206a4d7c5df04c5 0x11dc3e849b188ee 0x26d608b82229367))))) (q (q (q (q (w 0x193c339c6ff0ce5 0x197a4dbc2cd072e 0x137c2d0465f8dfe 0x21a62df88689373) (w 0x26ee3d681b50e75 0x26ea4dec193036e 0x43411349bb909a 0x270629585ba937f)) (q (w 0x10e24e1c8f70da1 0x14ac2a849c5873e 0x272637c86ac938f 0x31a4e5c45d05b5) (w 0xb6a4e6c1a70046 0x217c2b449cf8786 0x217e11484a10c5a 0x7624e8c33b0865))) (q (q (w 0x101416d49d3820a 0x25d42cf49d587fe 0x25764ae868692eb 0xb6a12dc0ff04b5) (w 0x116c4e549d7877a 0x276e383867a93b3 0x7524eec3ef0b3d 0x269a0eac1d701fe)) (q (w 0x76c13c41d78b7e 0x277e24a80c6934f 0x79c14488c90acd 0x10e401089de9193) (w 0x3fc12c49e1813a 0x27960b781aa93c7 0x202a4f3c9a50a29 0x1c0c2dd49e988f6)))) (q (q (q (w 0x25ac32749eb8bc2 0x2c4b5c2cd0006 0x1ec031805f001a 0x25b2006c0cb00f2) (w 0x163a02fc1dd03ca 0x11ec40a4063843a 0xdfe1bf82da8197 0x1ee24f6c03b018d)) (q (w 0x11ec3a749ef88f6 0x27ce24f857293e3 0x9e24fac47d0ff5 0x179407e49f783ee) (w 0x27e62c185810bcb 0x1e7a4fdc47d0e59 0x11f440049fd88fa 0x20ec08b87ae93ff))) (q (q (w 0x188c112822703ce 0x16fc15f86410bc2 0x1e7c23c87a08bc3 0x1e6411d87448c47) (w 0x8ec08b87569403 0x16fc11282291402 0x280e07480c69403 0x87414c4a058076)) (q (w 0x12ae25d84aa940f 0xbc2504c4770f45 0x24642444a0b860e 0x11ac16a846c9233) (w 0x11b634e86da88d7 0x10cc506c3c70ae1 0x22fc4654a0f873a 0x12a417287a8917f))))))) (q (q (q (q (q (q (w 0x89447982be9423 0x7be0f780fc91e7 0x284e0d681a71375 0x15e24e8c9d10871) (w 0x21fc2cf4a1583ee 0x28662be8a178b82 0x1c5250dc8810911 0x17042118a1d924a)) (q (w 0x28862398441143f 0x79c212895d0449 0x25aa4aec2a1071e 0xc1426d4a23862e) (w 0x942184a25861a 0xaea514c433144f 0x23c415d4a2b8522 0x28b604f827291e3))) (q (q (w 0x1a12517c86f0b81 0x166a342c42313d6 0x13542b884df0af6 0x10e428e827893d7) (w 0x14ac2884a31813e 0xf54482848c9467 0xe441c4896a946b 0x1324272811a946f)) (q (w 0x104416d4a39899e 0xdec1bf4a3b8826 0x1224159859e86ff 0x1b1436c868a947b) (w 0xc6c362c5170846 0x85410e8270947f 0x290e22084269483 0x16824d5c9ab0355)))) (q (q (q (w 0x291e3a28a458496 0x153a236c46d0d35 0x3f42728a498382 0xb3432b86910bfe) (w 0x16ec1d9820d051e 0x292e36887030b6a 0x22b4526c1f70ae5 0x15fc15d87af10de)) (q (w 0x293e146857b0412 0x294624582b50b75 0x293e1468a4f0b6d 0x294e27183750a99) (w 0x292252ac36b0aa1 0x24c0634a4989da 0x296623f8a0894af 0x296452dc36b0915))) (q (q (w 0x14e42824a598d26 0x29762c585870216 0x12222eec5dd0d01 0x1532438c67d10e2) (w 0x110c50d4a5f86d6 0x298e0b889f694c3 0x299609184f909ad 0x286a533c3670919)) (q (w 0x2fc3b14a698882 0x16d42db844904f6 0x170449d8680817f 0x1c542e0493b87aa) (w 0x29b62298a1a94d7 0x29be38287070e29 0x29ce2da8a718b82 0x122232cc6590599))))) (q (q (q (q (w 0x19f41ea4a758882 0xf5253bc7170df2 0x11042da870513b6 0x1c0c2db49db8af6) (w 0x29ee07f850294f3 0x1aba53ec49f0a4d 0x138426485c111f6 0x1bc3a248fb8f5a)) (q (w 0x16ac2e1850294ff 0x2a060fc88bd0202 0x1504443818914f9 0x168253ec7a70f5a) (w 0x1eb427084c9110a 0x235c2dd48858f52 0x2a16141879a9507 0x16742db82a70b81))) (q (q (w 0x3645344a878af6 0x1d1423d886f1513 0x275420187a300e2 0xb543d383df07c2) (w 0x1c0c52885508807 0x1c4c528c6930da2 0x21bc22085c10e22 0x11ec29487ad06d6)) (q (w 0x21f42434a8b8b86 0x1704220887d8e22 0x1eb41b5847b115a 0x150453d85aa951b) (w 0xf841f5874504a6 0x170c16a87a7151a 0x29ee2c38a8b03ee 0x29ec545c5c50f45)))) (q (q (q (w 0x132253dc5870aea 0x1a0245cc54d1172 0x21bc49d4a8d8d3a 0x16ea547c2e508f6) (w 0xa0c537c5c114de 0x2a460fb879b115a 0x276c2ba8441151e 0x276e294847b05ca)) (q (w 0x1d8a547c79f1282 0x171c53e4a938892 0x170253ec2d50af6 0x1c642a782ab8556) (w 0x1abc38986d90da2 0x221427084c90d52 0x127c2e387a90f5a 0x11ec2948a7d0ae2))) (q (q (w 0x2a3c3d187b105ca 0xbcc201879f14f6 0x2a1a442c7a90f42 0x1b6437987030e32) (w 0x132435486af0e26 0x13840c48527093e 0x14a43d387ad0a82 0x29f623d85c705aa)) (q (w 0x3c424e843b1495 0xd841b783650e4a 0x1aa438986d10a9a 0x1dfc3ce84e10992) (w 0x1eb2354c3e10f4a 0x15c424f86a90b8e 0xfb41f7874514fa 0x1ec41728529110a)))))) (q (q (q (q (q (w 0x1e7c53d8a8f0f46 0x1ea43d082f30806 0x9a42ef871c8807 0xbcc1ef42698b82) (w 0x221604e843885e7 0x21bc47844038806 0x260c06480e31262 0xb9453b4a7b818e)) (q (w 0x29dc45685c094ef 0x840128a7b03ee 0x15ec2bc89db0f46 0x1e843d485870f62) (w 0x12724edc5190ae2 0x19a41ac836101ce 0x9405f87050e0e 0x1e8c3a282e50036))) (q (q (w 0x188c4ed894107de 0x15ec18a85290f42 0x1ec41e383cb078a 0x1ea428c85710b0e) (w 0xf1417983250f3e 0x2fe20185190ae2 0xf2e43b88670a99 0x1a7c201c64b1455)) (q (w 0x29ee06480c693b7 0x1c74316c64d0c59 0x31a53ec5c1044a 0x36450d4a878042) (w 0x2a5612985aa951f 0x1c4c3b180d314b1 0x28bc13a87110122 0x170c3d68541031e)))) (q (q (q (w 0x110416a87a71502 0xab42e04a598b0e 0x1c5434a859f0912 0x16d438287070dea) (w 0x161c3d8857b0882 0x28bc43f859c855b 0x1c342dd487f9306 0x2a06244869b0d3a)) (q (w 0x121a54bc28904c9 0x1e6a54cc54d08da 0x29940fc4a9b84e2 0x6240b885410216) (w 0x1b43a24a9d8952 0x48c3cc8973153f 0x14e408584f909ae 0x1bd4334884f0f5a))) (q (q (w 0x11042da87050e0e 0x49a4b9c5290f4e 0x12a452e84d7045e 0x3fc2e385409543) (w 0xc544b987a31542 0xf7c16e8a9d0a4e 0x162c2bd87a705aa 0x161c3d88579078a)) (q (w 0x25ce05f84a90ae2 0x297454ec2f109a9 0x8a252ec4a901fe 0x13e454e4aa18c5a) (w 0x25cc52e85410216 0x162c3d382d50f42 0x25ce05f84a90ae2 0xf1c4b98a27141d))))) (q (q (q (q (w 0x2fe05f84a90ae2 0x3240d680510e49 0x292a022c033008a 0x1a4c368848714a6) (w 0x21bc2e087110e26 0x1eb43d2877f0f3a 0x1eb44b9c36b0f52 0x283e22084731522)) (q (w 0x8c4426814100a9 0x1ec42c4810b04a2 0x154406484e1035a 0x28bc1b5848b0a9a) (w 0x1c1c38a86950da6 0x15d42bd85b50e0a 0xd041948529141e 0x1ea43d683490a76))) (q (q (w 0xb6c22084730a6e 0x29f202ac7a7017e 0x283e3cc898310de 0x2143b180e10179) (w 0x16ec132884d0892 0x1b44381863d0a9e 0x1c4438e87130c9a 0xa5c14d82830b82)) (q (w 0x283c0f981f70f36 0x76c2e287b109c2 0x11ec3d487ad0692 0xd1429d80550f46) (w 0x2fc3d382db0a6e 0x15ec43f4a0f8a52 0x222c43b487f89c2 0x29760948230944f)))) (q (q (q (w 0x22d42c7810110fe 0x283c2ba85c50f62 0x14dc3d487ad08f6 0x1e8c3d380bf05b6) (w 0x404094405580aa 0x10c43d0487f8462 0xb6c1a2833d00aa 0x7e202ac7a7017e)) (q (w 0x13f426b812302e2 0x149c10a810b0b1e 0x15425485710af2 0x2fc16d833d0a76) (w 0x14a44b940558f4e 0x236c24540bf8f5a 0x106403883a091b7 0x9ec1418a9a92e7))) (q (q (w 0x11044b980be941f 0x11cc02a82d50652 0x16ec4568a7092e7 0x149c2b78a0f04e2) (w 0x15042208189031e 0x15429487a712e6 0x230c3a2497388e6 0x1e8a548c3cd07f6)) (q (w 0x270c1e8497392e6 0x270e1b582e50a9a 0x21405280bb0ec5 0x16ec21280c904f6) (w 0x1a4c381868914ea 0x19e433e87130df2 0x170c4a082e507a2 0xe6c1e083bd0f3e)))))))) (q (q (q (q (q (q (q (w 0x25cc29b82db0882 0x1541c385290f4e 0x2963d184730f52 0x288405dc1f71159) (w 0xeec239838714b2 0x13844e1468980aa 0x1a244b9c7b11282 0x11cc1c385290f5a)) (q (w 0xefc2b9851b062a 0xb6c1cd879f0a32 0x1ea402a87a7067a 0x270e17283d08d13) (w 0x1c1c33d85c31282 0x1a2422084230d0e 0xcf416d839b0f3e 0x1e9c23980a5062a))) (q (q (w 0x1e8c3d48055070e 0x1544022835c814b 0x1a4c368866b091a 0x19e433e87130df2) (w 0x1161b5847507a2 0x10d42b580230a4d 0xe7416d833d068a 0x15405287a10f4e)) (q (w 0x1a2604987628ad7 0x10d423a80bf08a6 0x1e7c19e8329068a 0xb6c29b87a3073e) (w 0x15405287a1073a 0xf842b58a950f4e 0x22e426f83eb0e8a 0x195c34886a5094e)))) (q (q (q (w 0x1141f383e3059a 0x156c283879d070e 0xdac17287a50efe 0x1e8c1a083290692) (w 0xe7416d85370f5a 0x1e841cf879f0f4e 0x14a43d48055014a 0x11d429b87ad12e6)) (q (w 0xe7c1ce879f05b6 0x1e9c3d180a50f42 0x1ea402a83870a52 0x1702052c5c5008b) (w 0x3c43a240bf9126 0x224e426824b0ad7 0x1b44379854f0b42 0x29660388a2e92e7))) (q (q (w 0x213452580ef1525 0x25cc2a6854f05fa 0x296438887130da2 0x1e8423d83db093a) (w 0x1e943bf879d073e 0xca43d487ad09c2 0x1a8437f864e94eb 0x1604253864f859a)) (q (w 0x153443b84c906d2 0x1a7436886f30d62 0xf4433c86810e26 0x22e2340c2e509c2) (w 0x1a441b786a5094e 0x1d1407886570e4a 0xf941f7849d059a 0xb9434083e107da))))) (q (q (q (q (w 0xd0453a879f13fa 0x1dfc3ce8329068a 0x14a4283855b0f4a 0x13840228055070e) (w 0x1ea405287b10f5a 0xf4447b89728d03 0x112418a868494eb 0x127c3b189310a4e)) (q (w 0xfbc3a286a901da 0x6241728a7507da 0x1eb4270849d0a82 0x1e841cd86230f3e) (w 0xb6c1dd83bd073a 0x2943d886810f4e 0x1541c387a9008a 0xfb432746a98a52))) (q (q (w 0x22e41e88317094e 0x19fc33382e506b2 0x1b5c36886d90e26 0x1e7c35483610a9a) (w 0xe741cd87a10c46 0x138434082db0752 0x1e943bf879d0f5a 0x14a4283855b0f4e)) (q (w 0x2943d88055070e 0x11602285c70f52 0x1c92052c4e10991 0x18ac1e9468181e2) (w 0xc5429346a98d2e 0xb6c29d810a8daf 0x135a29dc3bf0b12 0x15ca45cc4fd0246)))) (q (q (q (w 0x10d253ac58903e6 0xd14549c5270046 0x2a561ce82db067a 0x28ba329c6530599) (w 0x22e438287070e2a 0x14a42bd853b0b6a 0x110423980450952 0x170229dc7a700aa)) (q (w 0x1c4c3888a2f0176 0x11cc294836b14a2 0x12a429d85730882 0x14ee54587ad008a) (w 0x14ec528ca950f41 0x11425480550f4e 0x3fc2828a9c8a77 0x2a6e26f8a9c952b))) (q (q (w 0x223e26a888f09b9 0x18d631a870714d5 0xf7402a4aa384ce 0x2a9e10e8272954b) (w 0x2a9420c83a100a9 0x1143d384a9111e 0x2a542a04aa98a76 0x223c5528aa905aa)) (q (w 0x14ec02287a70952 0x12a402a87a714a2 0x49c26e453b808a 0x13e408581f305e2) (w 0xefc2b984a9153a 0x14e429b82db0736 0x12a402a87a70a76 0xa0c1314045808a)))))) (q (q (q (q (q (w 0x14ee038886e80ab 0x1a6c34e871b14b1 0xdac2398441090e 0x1c6e17983e10f5a) (w 0x1e84528c09d13a1 0x1e9c16d871b14b3 0x1e8c20382f28e37 0x28dc1eb471b8e36)) (q (w 0x1a9425384cf0232 0xf8c16686570d22 0x19f4356848707ce 0x1c5c38986f90d26) (w 0xdac17284750e22 0x1dfc3ce867d945e 0xb6c19485070f4a 0x1e643d487ad0f4e))) (q (q (w 0x2964220879f08ea 0x156c54587a705b6 0x11742184a598e36 0x2a963d08a95863e) (w 0x129c51c8005099d 0x195c34886a50c0a 0xd741f383e3059a 0x1a4c356866d090e)) (q (w 0x1c6438986f90db2 0x1dfc3ce87110e2e 0xdac17284750f4a 0x1c4c33c83d48c0b) (w 0x2aa62438a398d26 0x2aae1b582e508ea 0xfac556c06b0e89 0x1e7c3d487ad1556)))) (q (q (q (w 0x27c4564aaf8882 0x1e9c16d89d11563 0x18143cf84750b82 0x1e8418f84310876) (w 0xca4283855b155e 0x1c6c3cf87a705b6 0x296410f87a90f5a 0x16240f985748c0b)) (q (w 0x18163028a8a8e37 0x1dfc3ce867d0f31 0x127c264467d8f4a 0x2abe32b82cc94b3) (w 0x17fc264869105c2 0x4d42b880fd093e 0x154c2bd85810b06 0x1ac436d88770b42))) (q (q (w 0x14c434d869d0df6 0xdac2708a99090e 0x1e8418f84308d37 0xf8434d843b0882) (w 0x1e743d18a0905e6 0xca43d487a50efe 0x1ec43d687a705b6 0x92c3a246db8c0a)) (q (w 0x2ace24f85708df7 0x15c42bc82150b1d 0x1be438b8a2e956b 0x1e6412085a10dee) (w 0x1ec4270847b00e2 0x1d1455287a90f5a 0x1b6c17983e10812 0x1b6e30287a705b6))))) (q (q (q (q (w 0x15d445a887f0b1d 0x1bde43788ad03ee 0x1abc36c87190b82 0x138423c82e50992) (w 0x127c3d487ad0f62 0x1e7c3d38605156a 0x250434d46af8db6 0x10ec22e87a313fa)) (q (w 0x1abc3d0831f0862 0x1e943bf879d0db6 0x1e9c16d83290f52 0x181630287b10f5a) (w 0x1a6e12580cd0575 0x1702357c5c30c09 0xf3446146db90fa 0x28be035886e90fb))) (q (q (w 0x21f6179887d082d 0x24ee17284731275 0x21f43cf89410dee 0x1e9c35787a90f46) (w 0x2aa2357c6050b8e 0x170c43e46f785ca 0x1e8418f843108ba 0x18143d382db0d5e)) (q (w 0x12241728a3890fb 0x21f43cf89fd1282 0x11743b187a301a6 0xc7c218843b08c6) (w 0x181435787a10b86 0x18163d487a705b6 0x1a32357c40105e5 0x2ec437468d8d3a)))) (q (q (q (w 0x213c18b867c8177 0x1543cd81f705ca 0x141c2ad852302a6 0x11043d681db008a) (w 0x1c74326863d0f46 0x170438c86d90cda 0x170c3d4879f0176 0x292a02ac4190c46)) (q (w 0xf3c1b884c90a8a 0x1a4c50d848b07ce 0x1be435687110e26 0x1c9231ec5c10e2e) (w 0x32406d867d93da 0x290c21180850c7a 0x1c1c3438055062a 0x110405d85c10e2a))) (q (q (w 0x1e743d185c30f5a 0x106431187a50efe 0x1abc2e287a90f3e 0x161c2ba8571093e) (w 0x28421c40558c0a 0x9b4134879a8c7b 0x148c21c8153010a 0x324245426d83b6)) (q (w 0x1ab638c85c08d0f 0xb94427866d0db2 0x15d405d826d062a 0x1abc3cf84750b0e) (w 0x17142e187a30f5a 0x1ea402280550f42 0x289c3d640558c0a 0x1abe2208aaa84db))))))) (q (q (q (q (q (q (w 0x1ea238ac8fb0f51 0xffc179426d84da 0x21f650489fd0e2f 0x23ee2e380bb0e29) (w 0x1e8c4a080bb1275 0x1ea43d882e511f6 0x276c244493b8f3e 0x15d402a893a93b7)) (q (w 0x147a49dc571093e 0x2a962908a39804e 0x1c541f78aad10dd 0xb94552849f110e) (w 0x16d2443c7ad0f52 0x221a554c52f088e 0x1543d880450b8e 0x1bd42cd48878af6))) (q (q (w 0x1c142ac870709be 0x60c08585b903a2 0x1a44366853502ea 0xdb416687250cae) (w 0x1bdc1b0836706c6 0x1e943ce86af0f5a 0xab422085070f4e 0x162c44387a31282)) (q (w 0xea4022893b0af6 0x1ea402a87b10c0a 0x18d413242ad8f3e 0x15d424f88fa8b17) (w 0x1c5c30246578ae2 0x1d1405d8a888d5f 0x15d417983e1081a 0x1e8c30282d50f4e)))) (q (q (q (w 0x29fa357c2ad0d5e 0xbca37ac9830496 0x18143578705878a 0xb9432b42ad855a) (w 0x29dc2e046578f52 0x1e8c4a080bb0d5f 0x1543d885750cae 0x127232bc79f0f52)) (q (w 0x1a061b0836f0d02 0x1c642a982ab0b39 0x1c4c36c86d10de6 0x13841ac86670cda) (w 0x1c92155c7a90f5a 0xd841b7849d01d2 0xb942e387ad0556 0x1abc3d442ab8f52))) (q (q (w 0x250415687a11562 0x10cc18a82ab0f46 0x195c2bd83c70862 0x1e8402a87b10c0a) (w 0x1aba155c79f055a 0xf841e184331562 0x18143d4879f0556 0xaea155c2ad0f42)) (q (w 0x1d8c3208099150a 0x286c38884530e26 0x1d1412580d90b82 0xf841e1840d0866) (w 0x2ec16a87a705e6 0x1e8c02a87b10aea 0xab43d082ab0e2e 0x181415587050c0a))))) (q (q (q (q (w 0x109202ac60510fa 0xd62155c5c1143a 0xb9442742ad85ca 0x247c2548a38881b) (w 0x15602280550c0b 0xafa32bc24b11e1 0x15bc55246678476 0xf4a336c055008a)) (q (w 0x19e637987130cf2 0x1d141f7824b0b42 0x1ec43d684e1145e 0xe1c36cc5c50b8e) (w 0x1ec2382c0550f52 0x1c462e285c70e2a 0x188c3cf87a905ca 0x1c143368573093e))) (q (q (w 0x1543d382db077e 0x1632336c6230f3e 0x130445a458d8982 0x163e260858e8e0b) (w 0x1412281c4bd0a05 0x12fc2a04505897a 0x14f625f853c8a83 0x18a29fc4bf0a7d)) (q (w 0x3dc0ae4063878e 0x13be25a84ee82bb 0xc72176c2c305d9 0x3dc0af431d858a) (w 0x13c625a84f082bf 0x1612279c4b509e5 0x3e40f545858972 0x46e07a811a83d7)))) (q (q (q (w 0xe5a29ac4b70a69 0x3dc0ad4397858e 0x47607a811c82b7 0x128a252c0fb0949) (w 0x3ec25344a381f6 0x1c4e02089e4894f 0x22ca38cc4731485 0xa7445848878536)) (q (w 0x7b607c81ec9163 0x28d2459c7971219 0xb1451148b588ea 0x24362398a6891f7) (w 0x1bda49dc2c7146d 0x174c00146f787d2 0x17562ea80028ba7 0x3f2001c5cf0005))) (q (q (w 0x17e407e45cf8bee 0x17e62fd80fc8bef 0x3f22fdc5fd01f9 0x188410740fd8bfe) (w 0x17f632882cc841f 0x1702166c6550599 0x1c1c10745c18e3a 0x17a637c85e8841f)) (q (w 0x17aa2f8c69d0be1 0x19342f945eb8c9a 0x17fe37f86a08be7 0x181a301c6ff0c05) (w 0x1c042fb46078dfe 0x17f638085fc8bef 0xa310c6f10d71 0x1bc42fc40038de2)))))) (q (q (q (q (q (w 0x193637886528bf3 0x17ea328c6cf0d45 0x1b3c16645fb8d9e 0x194e348865c859b) (w 0x174a32ac6910cc5 0x1a4455745d38d22 0x17be31f85ee8cbb 0x18c2306c63f0c19)) (q (w 0x18fc2ea46318c7e 0x129616484a48bab 0x129a251c2c90945 0x12cc25244a78592) (w 0x128e25984a2894b 0x12ba253c4b3094d 0x130403144af8976 0x18fe151894c80c7))) (q (q (w 0x2572331c023127d 0x11f437b469188f2 0xe6c1ce866c8d3b 0x19b63d3805505b6) (w 0x16fc1c386d90f3d 0x1972350c7a90a76 0xf44351c3ed07ca 0x129c31586a50d73)) (q (w 0x17143d8871511c6 0x156c3ce87a50b8e 0x1a8419483870a0e 0x1e7c17280550cda) (w 0x2152367c7a90c46 0x147a36cc36106fa 0x23ea191c56f0646 0x108c2128763010e)))) (q (q (q (w 0x1dfc3d2843b08ce 0x16bc2d88a4a810f 0x21c24e80c90576 0x1bd42d0859d0766) (w 0x127c38a82e105d2 0x1e743d283230ae6 0x138419483870efe 0x192c535892510f2)) (q (w 0x1b6447188630b82 0x11ec35086ad127a 0x291a043c7a90f5a 0x218c04383e10812) (w 0x1ea43d684e111c6 0x1672043c47b0d42 0x218c043857b0dea 0x1eb43d884e111c6))) (q (q (w 0x1a843d485c70b8a 0x19b402a847b008a 0x1c42043c7a10d9e 0x27f418f851f093e) (w 0xc7c3cf851f1422 0x1143508087073e 0x1812043c66d00aa 0x1d12043c087008a)) (q (w 0xc6c156432381ce 0x2a5a336c361055b 0x8ac45e46cf8112 0x1ab4469866c8de3) (w 0x16dc158859c8cdb 0x24f448386f30a9e 0x1bde3568a6b10f2 0x1e6437e862d1401))))) (q (q (q (q (w 0x1bd4038806d0b3a 0x138429586f70c46 0x1ec40ed857b0176 0x17142bc85710f5a) (w 0x1eac3d484ab0b8e 0x19b43d546f9810e 0xb6c1cd879f010e 0x2132336c7a90f4e)) (q (w 0x25cc2a783ef0ad6 0x1ab443c849d127a 0x2ec29584e10cda 0x17142b987ad0f62) (w 0xefc3cf86230b8e 0x1be41de839b0776 0x1eac3d484ab0f42 0x188e3d382db010e))) (q (q (w 0x188c1ce845b1451 0x1e82311c7a705b6 0xa0415d466d88f6 0x1bfe4928a6a8df3) (w 0x1792380c31b143d 0x92c15f470785fa 0x139c27485e48e23 0x24fe03189148e3b)) (q (w 0x10924a6c8790c81 0x1c0c49285b910c2 0x15424aec87914d6 0x98428a4983817e) (w 0x28762ed855093cb 0x196417e86f50b41 0x6f40e085d70742 0x160c2c0854d0a9e)))) (q (q (q (w 0x21e437b86d10de6 0x13843bf879d0f4a 0x2ad429586a108f6 0x171c2e287ad0f62) (w 0x1ea425587a70f42 0xca416a80870f56 0xc8421a46a18c46 0x19e633c859e943f)) (q (w 0x27f43688ab110f1 0x117419c86d9086a 0x28be5588a1e9447 0x1a8c0de81c101f9) (w 0x1b444b985830a9e 0x1e743d288790dee 0xf841e849738efe 0x228c4b98a8d093a))) (q (q (w 0x288c51789fd05ca 0xe1c1cf84e10f3e 0x2ad43d687b10a56 0x1a8422e85c70b8a) (w 0x1e9c31182d50652 0x21c3d587a90956 0x1a861de8a0c8c47 0xefe2b983bf0af1)) (q (w 0x1eb451989a50d59 0x28a43d049738f56 0x28364fe847b0736 0xc6c2dd89591465) (w 0x1a843d08931093e 0x14ac21d845b08ca 0x28d604882729447 0x15ec2db827b1262))))))))) (q (q (q (q (q (q (q (q (w 0x2ec456870b0aea 0x14ac5198973134a 0x1bda51bc7ad0f56 0x2a7405d857b09be) (w 0x28dc24f83bf0ae2 0x1eb43d5852b0f62 0x14ec2e38972946f 0x137c11784d69473)) (q (w 0x76c53e86f70f32 0x127c1df85710af6 0x28dc29d86f51472 0x1ec451487a10636) (w 0x1eb4511852b0b8a 0x188c3d382db0b8e 0x2e251bc0870f56 0x9e43b180e30032))) (q (q (w 0x10a421180850892 0x25cc36388ad0d1a 0x1eb424f856f1466 0x223a51cc3870f56) (w 0x1e8418d8a3905e2 0x1e9c1ce839b0782 0x171c3d68a230b8a 0x28dc04387ab0c46)) (q (w 0x15421e0c7a705b6 0xa3c2eb4a37909a 0x213449882bc9473 0x1eac5118a0c9487) (w 0x21c2e387ad0782 0x223a1e0c7a705b6 0x19bc24f835905ba 0x28363d388a312e6)))) (q (q (q (w 0x288e27684eb0bc9 0x1532523c24b0575 0xe1c5594a77817e 0x2a1649e855094ff) (w 0x24c42ba83870d09 0xf0421d8467127e 0xb7424f888e927f 0x248c4a583590a22)) (q (w 0xdf442685510da2 0x176c1604a8986c2 0x24c4125836f0aa2 0x38c3a28725109a) (w 0x127406480e701d2 0x1e9c18d893f1512 0x22b42e287b10176 0xf042e387ad0a56))) (q (q (w 0x24fe04387ab0c46 0x2ad44a5849f0a21 0x1a142dd83870e06 0x1e9c21d84671262) (w 0xdbc4ce4a9785aa 0x1d14392884d0496 0x267606480ed01de 0x3a4325884d0579)) (q (w 0x24c422485bb0e1e 0x1274064899d0ec6 0x1ec42958a89152e 0xc6c2e385c50f5a) (w 0x1eac1e086230f4e 0x2a6a49fc93f010e 0x86c034499d893e 0xe8210dc0b9017a))))) (q (q (q (q (w 0x87448a4a898a76 0x2ec54485750b1e 0xf0416a85c5115a 0x253415f40bb8832) (w 0x11241488a6e9513 0x223c1c388a6952f 0x28cc453c49f156a 0x228c3608a8d0636)) (q (w 0x1eb43d3879f14d6 0x2aae018821a9537 0x1024247849905aa 0x2a5c3b18a9b011e) (w 0xf0416a86230b8a 0x1eb4295893f07c2 0x2ee05d80870f56 0x168249fc49f12e5))) (q (q (w 0x15d254bc2bf10ca 0x171c05d4a9b870e 0x2abe1b785508177 0x27ca559c1570bc9) (w 0x14ac53749f383b6 0x2832537c7ab0f5a 0x1b042884a0d8636 0x28be22e8a2e956f)) (q (w 0x21344c1c52b1305 0xd841be837b0f5a 0x1e8451780870f56 0x19621bdc3c10176) (w 0x6f42a685d706d2 0x92412284550b2a 0x28ac2dd85b7057a 0x1e743d287631262)))) (q (q (q (w 0x16da55cc52b0efe 0x283c0e081bd13f2 0x144c1a681530aa2 0x127c2b782df0a22) (w 0xe1c1e882dd111e 0x1e743d287a70862 0x1eb429587b10efe 0xc54453897293f3)) (q (w 0x1b043cf87a713f2 0x21e43688a6b120e 0x229e3d588a3151a 0x1d1406480ed1571) (w 0x229c1f083ef093a 0x21e448386410da2 0xb54311879f14d6 0x1e84517845d0652))) (q (q (w 0xdec3d883c10176 0x21c3d585c70f5a 0xa0c04c879a86f7 0x188e51582bb0ec6) (w 0x92c31180cd0d11 0x2ad418a893e8c47 0x171c1bd839f0862 0x117416a80870f4e)) (q (w 0xf0405d87a1145e 0x2141c38432810f 0x21e2e280868177 0x27f41cf83210861) (w 0xf04043866d08ba 0xd4174835c810f 0x109c1ca88fa85d3 0xd621bdc47b084a)))))) (q (q (q (q (q (w 0x92c556439585ba 0x21e4431886f0b3a 0x24c42dc87030e12 0x1ebc2be84650876) (w 0x138404387a705b6 0xef443e87a90f5a 0xaea1e0c7a705b6 0x238421246898c96)) (q (w 0x1ec42e383c090fb 0x229e29d88788783 0x127c44782dd07ad 0x23ee3d3838f0ac6) (w 0x255447d88a70f3d 0x24c42dc870311ee 0x1ebc3d8857d0876 0x116c3d08465010e))) (q (q (w 0x171c1e087a705b6 0x1e9c16d845b0cda 0xc6c55b86688783 0x1eac250852b055a) (w 0x1a12334c7a1154a 0xf02342c52b0636 0x253415d43c18b8a 0x22443e85b893f3)) (q (w 0x255447d487d8512 0x109247dc70311ee 0x1b3e2dc86cf0abe 0x28be2a6889106b1) (w 0x159a2afc55f0b71 0x29ac4ae86e103b6 0x62436b8a2e92bb 0xb9455285290a82)))) (q (q (q (w 0x1eb43d484ad09c2 0x1a9416e86b88daf 0x158c24f84a3111e 0x29ac45186e1151a) (w 0x23ec2dc46b98986 0x1ec42be84490522 0x22b40488a0491f7 0x1ae43818aa8945f)) (q (w 0x23ec3b18a2f10f2 0x1e943d383850dae 0xe3c28387ad0f3a 0x1ec404387af0afa) (w 0x14a428f46d786c2 0x158c2da8315093e 0x23644aa89070846 0x1272554c6410c86))) (q (q (w 0xc8a36bc3c10dae 0x2aa442682c10496 0x1d8c498844901d2 0x15f436b80c901c6) (w 0x21c3d787b1071e 0x229c38143238f5a 0x1b5e22482910b72 0xe1c20e839507bd)) (q (w 0x62450785b6872b 0x127c55285290a82 0x229e2b3856303b6 0xa3c2978a230b39) (w 0x16e42da86f5051a 0x1b8433788a7072a 0x29ac45186f30e06 0x1b5c3b18a2f10f2))))) (q (q (q (q (w 0x1dfc3ce87a5070a 0x1eb43d382db0752 0xd8404387af0afa 0x15021cac3c1093a) (w 0x283e29386d78312 0x1ec419183950f3d 0x1d8c077884c872b 0x190437a8a2b057e)) (q (w 0x1eb429d80c910f2 0x1ec4191879f072a 0xe5644787a88647 0x28bc3d488fb0ec5) (w 0x21c3d783850cd2 0x19a61b087ad0832 0x137c2708a9d0f51 0x1e7c33488fb8dee))) (q (q (w 0x21c3d7857d0f5a 0x28343d446698f62 0x19a429d86f709c2 0x12bc1e0849d06c2) (w 0x21c3d7857d0a7a 0x1eac3d6852b0f62 0x235c2de453d8646 0x24c442682c10892)) (q (w 0x38c074824b0ec6 0x14f406480e70e8a 0xc8c3d5857d0a56 0x1eb404387af0f62) (w 0x92c2be86788647 0x10443a283e10f62 0xc8c1ff879f071e 0x21c3d787a705b6)))) (q (q (q (w 0xa442ec859e8647 0x1aea29ec57d0892 0x26742cd45bd8cba 0x171c19145d98ac6) (w 0x14d432e86cc8647 0x17dc35b84ee8cd3 0x1b3654384348cf3 0xfbc43d499d9562)) (q (w 0xe64160879f0c8a 0x38c2be84331262 0x3244268ab10496 0x267407480e70e8a) (w 0x1e9c16d80870f5e 0x1e843d887ad0782 0x27c21a487b8646 0x21ee2e3887a933b))) (q (q (w 0x1eaa517c94d0c45 0x16dc294852b0a3e 0x10be21780971262 0x1e9c16e82e50729) (w 0xc542178434872b 0x158c24f839506b2 0x1b8c3378a29070e 0x21e447188a30e06)) (q (w 0xd843d8857d0f5a 0x127404387af10f6 0xe5619187a10782 0x24b2217c3991451) (w 0x38c3b18a2b1126 0x1eb43d888790c82 0x10bc3cf83950192 0x1e841e087a705b6))))))) (q (q (q (q (q (q (w 0xe562e3887b0646 0x10443a28a2f0865 0x1e8443d83950776 0xf043d382db0646) (w 0x10bc4fe43238f62 0x1e9c16d83230cda 0x112443e43238782 0x14c429785e4872b)) (q (w 0x1046295854c8783 0x10c2217c5c50645 0xd641c3887b862a 0x228c315866f07ae) (w 0x224367487d91c6 0x176c2a946cf8892 0xaf24fec2bf1127 0x1c443a248939126))) (q (q (w 0x3bc06480ed109a 0x1c460ed827281df 0x238c37188630bb1 0x1e9c08545d984da) (w 0x108c1a68486950f 0x18ac49288cd07a2 0x2aa64718a6b1146 0x1b6a176c00705d9)) (q (w 0x4e42774aad86d6 0x2aa2558ca170b36 0xe1c2114ab7871e 0x2aee0a9891e9573) (w 0xd6c1ac865b05d9 0x12061fb84810bfa 0x29ca32dc0d90575 0x4d42ce4abd8afa)))) (q (q (q (w 0x16d255fc4ed0aa6 0x2a444a04ac18a56 0x2b0e1c783d29523 0x108c16e838707bd) (w 0xf7a563c84f158b 0x39439243a5874a 0x2b26064848b06da 0x1ec229ac6cb0a69)) (q (w 0x13dc26a46cb9522 0x28f42dc4acb85de 0x36454f4a3d8afa 0x2b3617784d4953f) (w 0xd62565c4a91595 0x286a176c35b05da 0x2b463658acf953e 0xf52569c4a91569))) (q (q (w 0xd9c1b1893b05ce 0x228c31588cd090e 0x2aa43bf87a511c6 0x1b2e3658ad10f3e) (w 0x1b2a554c4a90a3d 0x2a7c24646cb8882 0xcc4196835895a3 0x2504357879e95ab)) (q (w 0x1eac43d851095af 0x218c1c389eb0952 0x1e8453586c111c6 0x21aa43dc2dd0f5e) (w 0xf524f5c04509ee 0x24c2194ad985be 0x238c4318ab095b7 0x16b443d83d29563))))) (q (q (q (q (w 0x1a9425283d51562 0x1e942fe865d0d6e 0x2b643d485430876 0x113c3ce88e30c56) (w 0x17f435b8ab090f7 0x113c2be8ad90bfb 0x1ec43ce87a510f6 0x150c4a0879f0d96)) (q (w 0x112c471862b15ae 0x2b5e192843490f7 0x1e9c16d839d00a9 0x15440be85b695bb) (w 0x159410080fd0a62 0x13ac32e86a50946 0x15f450c8abf0b36 0x241c47188630dc6))) (q (q (w 0x2b7e356893d14d6 0x2b862a685ad0b35 0x1ebc1ea82dd10d5 0x1e743d2850715be) (w 0x1ea4471862b0efe 0x2b9615b8a1895c7 0x5dc07e88b702b5 0x154457284a50a26)) (q (w 0x1e9457187ab0a56 0x29ac48386c10efe 0x1a943d686ad127a 0x193432e860909c2) (w 0x2b8426f84ed09d6 0x1e743d2844f0896 0x1ab449e88e310c6 0xdac45188cd091a)))) (q (q (q (w 0x1e7c4a0887b0f5a 0x1741cb487b8f62 0x147a570c5650ac6 0x10d2571c537063e) (w 0xd9c5684ae7812e 0x1e743d2857d0bfa 0x130c2a188a3119a 0x2ba61cf8a2895a3)) (q (w 0x10ec3d88ad10f5e 0x113c36587a110f6 0x60415e4ad18896 0x91407e828f0b6e) (w 0x2bae3bf87a5090a 0x128418ec31d06b1 0x19cc5758ae1098a 0x193432e861f0cc2))) (q (q (w 0x15f42cd84e909ce 0x192c3ce87a51432 0x238c43186e30b82 0x228c3378a6b120e) (w 0x2b6a575c44b089e 0x114c3b1843b073e 0xdac57585fc95b7 0x113c3ce87a506ce)) (q (w 0x1ea22fec57d0896 0xf343d88ad115d6 0x1e8443d8adb0f5e 0x2b942a84ad18d96) (w 0x1eb443b8adf0a56 0x15f42fe848d15a2 0x113c2258adb0f5e 0x1ec43bf879d0f4a)))))) (q (q (q (q (q (w 0x21ec1e686cb0f42 0x228c46688e310c6 0x2b9a2fec6ad127a 0x1e743d28481062a) (w 0x120621d83f1079a 0x1eac568c32515cd 0x1e8421d84810942 0x2b842298763089e)) (q (w 0x238c45186e30cde 0x113c2be861f0ce6 0xfdc1e6879d0f4a 0xcb4288448187e2) (w 0x120443d4ae5866e 0x1ebc3d885fd0d96 0x1e8421d887b15d2 0x233451e44818d96))) (q (q (w 0x29ac4518863120e 0x17f624087b111c6 0x2b7243dc5d70d79 0x13dc5548a3d863e) (w 0xf524f5c86b13d6 0x1e7c3d089eb05ba 0x27ae3d687a90f5e 0x1af429682050bad)) (q (w 0x16d42dc859b0272 0x238c4318a171562 0xae2558ca6b120e 0x3f412485a1026e) (w 0xd3428885af0a5a 0x197435284a507aa 0x1eac55885830b02 0x1dfc3ce87a513d6)))) (q (q (q (w 0x2ab43cf86cb0f62 0x18ac2e0864b0bfa 0x29ac36088e310c6 0x2334243836306ce) (w 0x16e22fec4811146 0x29ac4838a170566 0x27ae17283d48d97 0x238c315879f0bfa)) (q (w 0x2ac617783de8bfb 0x12062fe8481159d 0x16e42fec8c10911 0xaec46784889183) (w 0x2b4c1688054959f 0x76c53e4ae78f4e 0x1ec4548848095d7 0x2a462be8ac08903))) (q (q (w 0x1140c482cf0a81 0x2b062548aa90a4e 0x2a4a576c4df10d5 0xb745764a93864a) (w 0x137418484d695db 0x26e64dc84da95df 0x7ea354c6a90911 0x2bce13a8af18426)) (q (w 0x9c13a4af584f2 0x2be604a827495ef 0x190415f4afb82e2 0xb541d18a9495fb) (w 0x2c06192843095ff 0xa24581ca710b71 0x15f421d845f0ec6 0x2c1624087a30f62))))) (q (q (q (q (w 0x2c1e24085c70f45 0xb4458283a31601 0x12043d18aff0646 0x1b6424e4b018f5e) (w 0x176435c83e10f52 0x1eb407186ad127a 0x1e9c2178329160e 0x12043d1879d0f4a)) (q (w 0xe3c28387b10afa 0x229a2ecc79f0f42 0x238c53586e3120e 0x15f42ec82cf0b8e) (w 0x1e8c3cf87a1071e 0x17663b187b10902 0x1e841c7857d072a 0x16e235cc7b10f3e))) (q (q (w 0x241c2b3842504be 0x238c53586e3124a 0x1e841c786b90876 0x1ebc2be879f1602) (w 0xa0c2db425f8f62 0x2c1c3d6852b0d73 0x241c3d887af0afa 0x1e6c12f87ab14d6)) (q (w 0x166c57683d084bf 0x11641f283ad04da 0x1e942db85b90a5e 0x1e8c04382f50f3a) (w 0x13543d4426d8f5a 0x2844576c2e509be 0xd9456a854d05ba 0x1e743d285ad08b2)))) (q (q (q (w 0x10643d1808705ea 0x70412488869423 0x2c162a3859c9603 0x19642eb82450572) (w 0x9b4298852f08aa 0x1e743d285b70b72 0x1e8c04382f50efe 0x16542a7426d8f5a)) (q (w 0x19642eb81bd110e 0xf042dd8a1108ae 0x2c0413685830b02 0x241c337893d0506) (w 0x1ab4325862b10c6 0x17044718a6b1146 0x1e743d28b070f5a 0xbd43cf87b10efe))) (q (q (w 0x12043d18419010e 0x127c16e8aec84db 0xd945728ad50a9a 0x99c05388ca9423) (w 0x19642eb8157037a 0x16dc1db8a1108b2 0x22dc1418b0114de 0x24f458387ad0a56)) (q (w 0x177c36089070cde 0x29ac45186ad0c96 0x1e9413687ab0b82 0x1e7c3d8877f0f3a) (w 0x1e8c20c808705ea 0x9b63cd825f0902 0x11663d482e50e29 0x2846141894d1195)))))))) (q (q (q (q (q (q (q (w 0x2ae256ac3871569 0x2b045738ab9862a 0x5d409785d695db 0x14a42a088b70a9e) (w 0x129c26686a7154a 0x116417284e1093e 0x1e942838aed0f52 0x1e6c3cf87b10efe)) (q (w 0x97c04382cf0ab6 0x9b43d084810f46 0x241c49288e31392 0x1eb4356893d14d6) (w 0x27942134b09960e 0x1eac537831b0a56 0x9b43d0879b1612 0x1eb453586c1124a))) (q (q (w 0xe8457349e5960e 0x1ec428384a708b2 0x2c1c168855b0f3e 0x1e94222865d0d4a) (w 0x1e844f284470f3a 0x97c04382f504da 0x3f222cc4810f46 0x14ac45b851502ae)) (q (w 0x2c0422c87ab0636 0x192c3cd87b10efe 0x29ac48386c10b82 0x111432e8b070f5a) (w 0x2794223879d0f4a 0x21c17a826d0f42 0x97e24087a304be 0xf42136c49f15a9)))) (q (q (q (w 0x165c2dc4459870e 0x12bc29588fa93cb 0x23ee3d7857d0f56 0x257421d84490bb1) (w 0x23ec57f87a1071e 0x1eb412f879f085e 0x1ec43d7857d160e 0x28622ecc4810f46)) (q (w 0xf8420986fb8df6 0xc541e7835891f7 0xe1c1c5843115be 0x14ac297849f0ac6) (w 0x21343d4855109aa 0xe04186830510aa 0x1dfc3ce87a506c2 0x1b8c3cf84810f46))) (q (q (w 0x24f4451866f11c6 0xf3e3d8857d0d5a 0x3c43b1884d1259 0x2862076c0c901da) (w 0x1272537c3ef0496 0x1d1407688fb079e 0x1e8c3d8879f14de 0x24c42dc43cf8902)) (q (w 0x241c1e7843b08be 0x15f458387ad14d6 0x12043d187b10f5e 0xe0451b43cf8bb2) (w 0x1eac340849d0a56 0xe3c4ae88a70876 0x1d1407683cf0f42 0x176416788fb14de))))) (q (q (q (q (w 0x1e8c3d887af0afa 0x1b8c12f879f0902 0x24f4535890711c6 0x3b658387ad0d5a) (w 0xf3e3b189310d35 0x1c943b180d11485 0x17641e7856a8bb3 0x25cc2ff84a4879f)) (q (w 0x1eac147831b0b9e 0x1ea41e08aed0b76 0x138427685830b02 0x1d1412585a1142e) (w 0x1e743d283e10826 0x238c43187b10efe 0x1eb45358907124a 0x1e8c04382f50ab6))) (q (q (w 0x14ac3d5456b8902 0x1a0643587a88bb3 0x1ea4435893f09a9 0x168421a84e1062a) (w 0xc3c3a2824b0c46 0x1eb41f08413060e 0x21ac2ec4623810e 0x215442687a90aa2)) (q (w 0xd841c0830d060a 0x6f407e45d9810e 0x13b42c1865d0572 0x285c22384450b62) (w 0x1e84125856b0b42 0xf8420986230e8a 0x1dfc3ce87a5093a 0x218c2e0864b0f62)))) (q (q (q (w 0x21c17a87ad11c6 0xae2209c4810f46 0x16041e082490382 0x15ae2dd85b90b06) (w 0xc6c380826d1465 0x1eaa136ca6b0d82 0x117c3d0826d15f6 0x10ec2b5827b1262)) (q (w 0x1dfc3ce87a50f4e 0x241c2e0864b0f62 0x97c58387ad14d6 0x3b404382f505a2) (w 0xf3a12fc4810f46 0x97c20980ef81de 0x1e8c3d880ed0bb2 0x24f42e0864b0902))) (q (q (w 0x3b658387ad0d5a 0x97e187830d0939 0xf3e1b2852f0a99 0x102428f83410939) (w 0x28bc2b18745093e 0xc7c54a8435070e 0x104e47186e30afa 0xe1c26a849f0ac5)) (q (w 0xc1442a83df0f52 0x97c24e83610702 0x3bc209832313aa 0x1ab432586e3127a) (w 0x171c3d685c111c6 0x12043d180ed0f4e 0x97e3d887af0afa 0x104e1f084090df5)))))) (q (q (q (q (q (w 0x194c21a831505d9 0xd843cd80fd0132 0xa3427084ed09d6 0x12741418931051e) (w 0x14ac07785b70dee 0x19bc20985c70f5a 0x29ac451864b120e 0x1e9412f87ab0b82)) (q (w 0x1e8c07683cd0efe 0x1ec43d7857d0902 0x117c4988b0284bf 0x12043d1825f0876) (w 0x97e3d887af0afa 0xe34210841d06f5 0xd642758563006a 0xb742a9849f06ba))) (q (q (w 0xe94392884d0a3e 0xb541be83410672 0x1e843d7877f0f4a 0xc141d242ed86c2) (w 0x28343d5437b85a2 0x10bc36c82ed0f52 0x3bc24e836106f6 0x1b8c492866f127a)) (q (w 0x228c35684130c96 0x1eb42e088e314d6 0x12043d180ed160e 0x1e843d887af0afa) (w 0xbbc1d242ed84be 0x12b4552438d85a2 0x14a42338323071a 0x16e42da87ab1262)))) (q (q (q (w 0x29ac20989071522 0xbb421d8b070f5a 0x1ec43d7857d04be 0x97e24087a301da) (w 0x3ba176c0bf0bb1 0x1eb4176849d129a 0x21c20287b10b8e 0x12043d180ed04be)) (q (w 0xbbc24f871481df 0xe7c4258ab505ba 0x171c16887b10f4e 0x292a176c087080a) (w 0x1bd42d0859d0b5e 0x2bb43d484e1079e 0x241c49e87ab0ad6 0x9b43258863124a))) (q (q (w 0x238c53586ad10f2 0x1e743d287a70b82 0xb4421d82f50efe 0x171c3d682ed0f42) (w 0x97c07780870f62 0x3b624087a301da 0x8c2077c3a31451 0x2334490425f83ee)) (q (w 0xbb6172887c84db 0x1962191c5c301d9 0x4dc27843a5889e 0x158c2d6854d0aa2) (w 0xbb421984a3070e 0x197404985ff0d76 0x114c22787630c3e 0x123424583e307ce))))) (q (q (q (q (w 0x228c371893d119a 0x1eb41b588e30d5a 0x16443ce87a50646 0x1ebc28387a301da) (w 0x34c568876285db 0x228a176c7a305da 0xc8c3d6836b04da 0x118c23082da84db)) (q (w 0x108604989ec8827 0x34c06d87630e4a 0xd1436b44638192 0x9b2240c51f0a4e) (w 0x1e8c176843b08c6 0x17e4304815c84db 0x118e04e8ad685db 0xdac2ecc8810915))) (q (q (w 0x10ec311c3230f5a 0x1c92329c7a308c6 0x31c3a2803b01ae 0x27406bc0c91186) (w 0x9b63d1826d0ca6 0x194e18e865f0c3d 0x10341f382e5065a 0x1e8232fc3b106d6)) (q (w 0x16f4278426d84da 0xc04225844f0b7b 0x1544245848d026e 0x228c49e88cd0a9a) (w 0x22442a8469b8d5a 0xdac295869a8daf 0x1e9426185c30f5a 0x1eac07685910f3a)))) (q (q (q (w 0x158c2d685108d37 0x10cc21a8387062a 0x1b6622987630126 0x122c1b583230f59) (w 0x1b8c36088cd0db2 0x12844718a6b1146 0x1eac3d0869b0f52 0xc8e13687a30f5e)) (q (w 0xdac34dc5c30f59 0x1bd604986cc8db3 0x32437a80d30ec5 0x1c56019835c8df7) (w 0x215604e8033018d 0x137c26a82dd06ba 0x170c3d6852b0a9a 0x21f606488d3127a))) (q (q (w 0x1e8c3d086fb0645 0x1bee09384d68647 0x228c466887d0915 0x1b6407687ab0d5a) (w 0x1c5243ec43b01da 0x32406b80c705ca 0x234c31186d9013a 0x3b443e87a90d5a)) (q (w 0x9b425783230876 0xb6a06bc7a10f46 0x2b32136c40b0802 0xf8c243432389f6) (w 0xc1c54e46238896 0x6f42eb46d989aa 0x15342a8865909ca 0x1e743d28a53149e))))))) (q (q (w 0xa0c15d47158efe 0x220609b85bc90fb 0x22462a685510602 0x16ea453c2831195) (w 0x181c0ad48c38a92 0x248628988fb8b9e 0x24fe47186e30ac5 0x35a4aec4df09a9)) (q (w 0x19f206bc0ed0b8a 0x2b2421280db010a 0x228c349868d0916 0x170c3d6836b10f2) (w 0xe3c55b83eb0e8a 0x35c22087af01da 0x9738f46 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231652358),(6,46525008311332839658697686173943537681),(34,8966185102140568354862),(42,8966176081197418266670),(47,2028404386284037923462673126932486),(49,136355885326525),(50,2028448950009426134912252296470546),(67,1094498417932353582),(82,13208413754460270772294),(93,120960976576539),(95,24763940926),(101,136354072559711),(107,8929007809693672259630),(118,1116988371408240686),(119,1089992070801309908),(126,14905419600110310195234),(141,10846928735012546469894),(142,10847144912192706764806),(173,1342104577880981547),(174,1342130966160048171),(175,1342130966965354539),(217,13577348635934796931113),(234,131953275027600),(235,267427390867306544109615136794),(245,11289668611578937106450),(246,282280554095039643588122443794),(247,2312442300355490579888528234397714),(263,126034796609696959604080660),(269,66498742218954119836795020),(301,1116994424494465176),(303,1094477526137757862),(308,3468267141473241481242),(310,1121521666105204940),(341,3468402267056396288026),(342,100949254004975754705297488),(358,14794739153262386675778),(372,12322888963682014994439),(374,262473513392659557448776220706),(377,1035946675981140168),(398,827043686533885362014318592070),(401,1121523315976626377),(445,8929206035155875668169),(447,1085492869623087313),(454,8929264583050610270409),(458,4280068013498871275549),(459,12470404365078758055954),(466,123314123386407214513717314),(479,133605831123122),(480,2292182186367447838471540521107490),(485,299616552525281457371286798416),(487,202317723664461),(513,1950092727270244381),(518,12322934004627232448586),(520,1657386792460812368),(521,1026942225773822109),(528,120407261946001),(535,1013422079767593006),(556,12618523257621661278278),(561,15772385499),(565,123160135155868),(566,3023201),(576,1080993118353596618),(593,194620672491619),(594,194621209362531),(595,194621209395299),(597,15705358563),(598,16242229475),(599,16242262243),(631,13282160193960348811304),(632,13282196222757367775272),(633,13282196226605859799080),(641,1080992019110232232),(642,1117024664621220008),(666,14610325769466728251436),(669,14429831231),(670,4464630029828544200733),(671,131957302050988),(672,131957301805228),(687,14020043460559512240179),(693,517282369294109227816516188389196643663906),(706,13724918087124272185396),(709,3468267142023601340442),(710,134706416484532),(711,136355885252788),(734,2434149150677748508063339809095720),(736,28991799358),(741,1751936541212688390),(742,3121521),(743,14315123789751604543522),(744,963869287847886934),(745,1823994135250616326),(746,1842008533760098310),(747,15089887040847405711394),(748,3579091739247529934880),(749,3023169),(750,2810167),(751,3547451),(752,4908912629093553817875230354702368),(754,2028448957264014187371642338213922),(756,3449113),(757,3547417),(759,3350811),(760,3514653),(761,3547421),(763,14499591230488700059682),(764,14647165183078376472610),(765,14794739135668052885538),(766,14056855885013754511392),(767,3187043),(768,16617053857906804222971012032785301525),(769,3186983),(770,133606502392039),(771,3186987),(774,3350827),(775,18740564029514220810010638),(777,3468267135425726169102),(778,2744623),(779,3547439),(782,3186995),(783,14315123807345938333762),(784,3252585),(785,12986944728738264948816),(787,2548015),(789,3449175),(790,3547447),(792,3350841),(793,3383611),(794,21140062270),(797,2842939),(798,120410617757883),(799,11585037195888474431514),(805,3547457),(806,14647165200672710262850),(807,13097638698481107927106),(808,3285347),(809,454634856505791657618867499522093308493890),(810,3318091),(811,36574286084318489246695449),(812,15052993570294320398402),(813,11806353090426855424025),(814,14942313105852063088706),(815,3724378273398822608778589611492425490376613954),(817,1090000867498418331),(819,11806195460590801256473),(820,2271899778577775247328590166507564),(822,119858445148206),(823,3514703),(825,3187027),(828,2271889873848535090615370251567138),(830,783714306427830288),(832,73450914556247342731542574),(834,34156102430733996644778044),(835,12987232960764153921616),(836,1950092727538876448),(838,3514715),(839,1044962122311065775),(840,284754017687187866719888007194),(845,136900875517998),(846,4464575989931819327568),(848,133605831188693),(849,122408203798455938494070850),(852,29319919527920164951179296),(854,28454928446),(855,463922444571959358),(860,208914994790459),(863,2974017),(864,3416427),(866,264948790558054204299589271594),(869,36574286111356581564629025),(870,120960977207450),(871,63145348290967472197828001850058039325),(875,1508768004824498224),(876,1044962122311344342),(877,3579091739248066953278),(879,3121523),(880,3416435),(881,3449203),(888,12483764403),(890,120960977207453),(891,36574286196933771651694654),(892,11806195462790361382941),(893,8560329705972183711912),(895,23287545918),(896,3948026620722459328574),(898,136355885252793),(899,16617155289764583561958767352223170594),(904,103366643630131),(905,15772016806),(906,284383376665185958470424924854433092042188815300149280),(907,8486515702034347999432),(908,1558298803491651610),(909,1121529911972389045),(910,20106703344301110340738612848971055138),(1061,1094495120471548102),(1062,95667176218673),(1063,1504264404458881094),(1064,196819561537603),(1065,196819561537571),(1066,14698151951),(1067,3383655),(1068,1040432130981970062),(1069,9150621011627119288416),(1070,9150621011629736509529),(1071,284758551601710762999385833510),(1072,102816283074587),(1073,3449209),(1074,3088705),(1075,3088753),(1076,11806425166162566578193),(1077,1094503917638443206),(1078,3383599),(1079,12215238719),(1080,12654903335411828588576),(1081,3088737),(1082,299616551934922587820161171488),(1083,13872496542763753201752),(1084,27716730942),(1085,13318999609771288756258),(1086,1441185969578901536),(1087,8486331036855292018862),(1088,2434149150677748508063339809095729),(1089,3579091737048506679328),(1090,14698561738),(1091,175925820325936),(1092,3481959),(1093,25300811838),(1094,1855549574715605048),(1095,74962256293719262832951494),(1096,500915584819737903048603529145222177587266),(1097,34155991687202664849211424),(1098,1058448728514674830),(1099,91277699689437103546294314),(1100,103366643630123),(1101,279807093712827554014836375566),(1102,1094478076094898346),(1103,11806425148020624842784),(1104,8855419025868775497821),(1105,28723363902),(1106,1080949679992578107),(1107,175925820260384),(1108,12483739711),(1109,1049439330438029478),(1110,12483674175),(1111,111225640025567413313937456),(1112,1396182408629731366),(1113,614054529363309102598229131288),(1114,3579064714900986708000),(1115,1711434386102509621),(1116,1121523315976364201),(1117,1697919189174255664),(1118,102266998014131),(1119,18740564079055466381180954),(1120,35062427860563494133268512),(1121,14020034453360123281457),(1122,10268360758),(1123,100065155137582),(1124,35063091934337448918048797),(1125,1441184870067208224),(1126,3514721),(1127,2892097),(1128,240188780772685948737670217760),(1129,3481935),(1130,3449143),(1131,3121473),(1132,3383643),(1133,12802477288001504935968),(1134,3416379),(1135,86322065391674),(1136,3121499),(1137,28186492990),(1138,14631485535),(1139,3481903),(1140,18740564029514220541575182),(1141,15034138719),(1142,981902378725531702),(1143,3383607),(1144,36574286084318489246892064),(1145,2287648496959042748448),(1146,1445689569004937254),(1147,3383639),(1148,3088727),(1149,247605539200129040543652315170),(1150,2810191),(1151,96768768712846),(1152,1117010367546572857),(1153,9150593984536427307062),(1154,2892119),(1155,3416445),(1156,1117015859266002999),(1157,1117015865104793657),(1158,436899197540089888),(1159,11745362074),(1160,133606032556210),(1161,16309330098),(1162,12617998514),(1163,2892079),(1164,240188780772721977534689181728),(1165,1008909132344590382),(1166,1062978718233223343),(1167,1094504467595583658),(1168,492746814049927436678659081457287299399714),(1169,3383631),(1170,3416411),(1171,2842967),(1172,8929260079443331440723),(1173,423372453860212768),(1174,423372453054775325),(1175,1035930179346415677),(1176,95667981099054),(1177,13208413754460270542886),(1178,8634085096041432768608),(1179,16309330130),(1180,102816149790862),(1181,247615514129579597174357114886),(1182,3481969),(1183,4280162592940142247998),(1184,9150548926544216793134),(1185,1008926173768187997),(1186,129206173802669),(1187,131957301846188),(1188,1693419988063027256),(1189,3383659),(1190,21542715454),(1191,11806195461140489961489),(1192,120410080493651),(1193,15034171487),(1194,3383667),(1195,1715905546915610656),(1196,3121515),(1197,8412701704141611303112),(1198,127008761233513),(1199,103366643761203),(1200,103366642786347),(1201,1855549573910167608),(1202,102816753819802),(1203,3121529),(1204,120409073909902),(1205,247613398103517356855681761286),(1206,247607957051759260403119570950),(1207,1693481561117065272),(1208,128657893703775),(1209,73148277011708104996798510),(1210,1670901989993283640),(1211,91277847263391892178780174),(1212,1117021357562339383),(1213,1666398390298755122),(1214,1008927826727501980),(1215,136349642858551),(1216,9150422825756194070571),(1217,4169446097500903030832),(1218,133055940280415),(1219,123157516902454),(1220,136354475212895),(1221,120960977617083),(1222,11437445230550160171055),(1223,13208332681418425950255),(1224,2941239),(1225,67706118485021866007650355),(1226,15772434587),(1227,15772434575),(1228,11806461176817576706080),(1229,13872496541113814548536),(1230,120960977551547),(1231,13651108582383788974135),(1232,1445689569004937266),(1233,2287666511907643605024),(1234,3481963),(1235,102815746965555),(1236,103915594293390),(1237,96218677321870),(1238,94904919870141509616984090),(1239,15975159623998677336106),(1240,126458870415455),(1241,123157785337914),(1242,93695551328666912121307183),(1243,2028463815567242959403672777801746),(1244,113647550331341190040584248),(1245,131953073455153),(1246,131951059410991),(1247,1396207697866981431),(1248,1711429987989159996),(1249,12618036868861905264722),(1250,1094495120404332698),(1251,1657386792460615728),(1252,3449191),(1253,8412728729038447345864),(1254,96768768606350),(1255,1026942225639637192),(1256,120410617782426),(1257,1080963428250878096),(1258,1026944424662982860),(1259,1026942225236984008),(1260,1026944424931451080),(1261,240188780772721977534420615197),(1262,13872496542762007986201),(1263,123709890445454),(1264,123709890978002),(1265,833265998702682264),(1266,14020070482157679116345),(1267,1914089222441615402),(1268,15369715807),(1269,1540287703718494295),(1270,10738679953),(1271,119858982019126),(1272,119856968753176),(1273,134156726853683),(1274,15369683039),(1275,1094477526070542490),(1276,423372453860278304),(1277,117657408626704),(1278,34155991687202664580775968),(1279,131955757547615),(1280,767592344306962164349701382194),(1281,123705394077838),(1282,15100756113),(1283,134702859387036),(1284,123156980031534),(1285,14564376775),(1287,8855504637700056121546),(1288,423372453793103904),(1289,1080957378722119729),(1290,1094498968359362743),(1291,4464634535077439062072),(1292,4464630031477811691576),(1293,3579091739248066805792),(1294,1445717610041311280),(1295,120960977576090),(1296,436899197137535038),(1297,20106865608529699711243525526577840162),(1298,127007620407462),(1299,36574286196931022201487422),(1300,14765744338),(1301,1441185969377378333),(1302,120409141239986),(1304,8670992152169519997106),(1305,1630365194696540234),(1306,103366643826845),(1308,15089887045795744907298),(1309,1026944424662892697),(1310,73450914497703298100215854),(1311,32342381659918726110789674),(1312,134702725243050),(1314,1693419987324829721),(1315,11806461176817912119321),(1316,1657391190910009385),(1318,1099011914909311159),(1320,14698561741),(1321,13577312604388663763017),(1322,1657386792527863856),(1323,120407261945998),(1324,1612413468148555846),(1325,12987016787982040137760),(1326,8486331036855090659496),(1327,1657386792527921249),(1328,29319919523416563645677597),(1329,1094503914618151066),(1330,1085494518957400233),(1331,12986944728738331959328),(1332,3579091738698310991904),(1333,27918057534),(1334,3579091737047298474013),(1336,25569247294),(1337,522476936711864382),(1338,1121529913046130869),(1339,4169450606599028211774),(1340,226507180834876),(1341,10335928353),(1342,423372453591834674),(1343,134156726853715),(1344,32644576221334235783856160),(1345,176478864769084),(1346,1914091971287842864),(1347,810743601982406702),(1348,423372453591777312),(1349,136900875386926),(1350,3514711),(1351,3579091739248066805785),(1352,14020070494803673833564),(1353,129207784669403),(1354,1058469622188753101),(1355,36573843362460719949152288),(1356,279807093712985205293582057552),(1357,134156727500883),(1358,1044962122311319752),(1359,968369583906209825),(1360,1950092727203282982),(1361,3468267142023601274906),(1362,15839617250),(1363,1103484725191131290),(1364,1094504467595583690),(1365,66498742421617752537251992),(1366,4169401061505434845246),(1367,1657386792527462417),(1368,1040450275608510665),(1369,145657470096019569166547312004427082432546),(1370,9150679560628882538706),(1372,12766097270135124099163),(1373,1094504467595583531),(1374,4464630039174795984958),(1375,113652604392412726822567977),(1376,73451099037217022530666542),(1377,12618090912057635045463),(1378,856719797112265680849350508615),(1379,57495885677360312064500880319051423818),(1381,8966203116541158547657),(1383,240188780772721977534689247264),(1385,74962366992199753001500882),(1387,129207382007962),(1388,1540282755513507913),(1389,73450324183862591053602862),(1390,73450914497703847856029742),(1392,916177787583101432530488442964),(1393,1085496717980950733),(1394,1630361895557636173),(1396,133605428519127),(1397,806196014507032631),(1399,127008761258150),(1400,133053592027315),(1401,8929066404873313271962),(1402,1089973926376063130),(1403,111613048217754),(1404,103366643761309),(1405,129205234262173),(1406,1855517135095595040),(1408,1441218408795824169),(1409,522469239996006460),(1410,113643491678320666631143473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb41b58a9f0bb1 0x25cc3cf8a0d8b86 0x1e8c06b844101da 0x163610e858c81af) (w 0x10ba4b9c15d04cd 0x3b2517c2d105aa 0x149206bc0d70b8a 0x2ab434d4a37862a)) (q (w 0x292e14189189487 0x290a4e1c38f1385 0x152527c0ed0882 0x12a418386d907b2) (w 0x255c2dc46d990d6 0x13ec51e8ac094df 0xdac2958a98947b 0x248c46c8ac69533))) (q (q (w 0x2b0632784a4956f 0x1d141f580d90919 0x7dc139425384a6 0xf8452787a2958f) (w 0x3b456d8a42949f 0x293c3d083e10f46 0x127c28f4a4381ae 0xf4433f88890992)) (q (w 0xc7c55487a905ca 0x1540228add070e 0xdac20840458f42 0xb9422c857080ab) (w 0x1eb427a87a90956 0x228c3688a8d00aa 0x16a402287ab10f2 0x1e8c07684df061e)))) (q (q (q (w 0x1e7c06b8a4f07c2 0xf8435740459486 0x35c02286d90f52 0x15d2022ca430f3e) (w 0x22022d4c58903ea 0x188c2a8844f15b2 0x14ac02a86af155a 0x21e4368869306d6)) (q (w 0x1a6c36cc8a3151a 0x290c3cf80450f56 0x3b42c8879d0f4a 0x1812022c3e10f46) (w 0x15343d588818a52 0x1eb4368836b00aa 0x3b426f84f510f2 0x122a521c7a301ae))) (q (q (w 0x170c3d6836b153e 0x110450680ec949f 0x1972506c79f0f46 0x108c1f383e3062e) (w 0x15c4352838707a2 0x127c2ad8507094e 0xd8c002896a953f 0xd7c1c4839106ce)) (q (w 0x110418d8701055a 0xab617288a30cde 0xab43d585a3153d 0x272417284c9099a) (w 0x238c3d48a8d0d1a 0x1e9426f8a431146 0x3b406b877f0f3a 0x2a6a156c7a30882))))) (q (q (q (q (w 0x214048842503f2 0x1c943b1825513da 0x32406d80d30e8a 0x2ab4245825307d6) (w 0x16ac2e187ad06d6 0x1143d180ed01ae 0x228c34688790d26 0xad4272855284a7)) (q (w 0x122c31183e70782 0x1eb41b58aad051a 0x1e9430287a90b86 0x35c076877f0f3a) (w 0x14a42dc86d10d26 0xab4129857b0b6a 0x1e8c22088790e06 0x1eac295869a8b47))) (q (q (w 0x94c2bd85b50b46 0x110407688790e06 0x94e50682ad0f46 0x1a4c3d18a4f01d9) (w 0x296457142ad90f2 0x14043d48add05ca 0x1d8a27ac4df09ea 0x32442680d30842)) (q (w 0xb9451e87a88843 0xf9c3268661063a 0xdac55683cf0c46 0x1e9428384f50f5a) (w 0x1e843d180ed0f3a 0x1b4434980d704a6 0x2724451866f10f2 0x137c156879f11c6)))) (q (q (q (w 0x1eac02a869a89eb 0x1e8c07684df09ea 0x19f227ac8790da2 0x24c406d879b0132) (w 0x108411982b9110e 0x1a02210c0c90b56 0x194a280c2dd05ca 0x10842bd85b50a5e)) (q (w 0x2ab4245862307ce 0x3b43ce87a506d6 0x94c3d080450f46 0x21e438186930c82) (w 0x140428388a30cde 0x35c156879f09ea 0x1082156c0ed0d36 0x14ac24585b50af6))) (q (q (w 0x1143d180ed06d6 0x1a4c32082530f42 0x1eac27a88790e06 0x116076869b055a) (w 0x28f43d4865f0d5d 0x1e942a180550f56 0x21e436887a30f3a 0x2ba43cf88a30cde)) (q (w 0x1e8407680450876 0x1a6c26f80d704a6 0xf9c32642ad81da 0x140418e83d50cc2) (w 0x10863ce87a50a0e 0x120c26184ab0e29 0x1eac29586d91122 0x1e743d2836b0842)))))) (q (q (q (q (q (w 0x1c0c36886410b22 0x228c546866f10f2 0x1e7c3d1844f0896 0x3b4022843b15d2) (w 0xab406b82530f42 0x129a022c0ed0d36 0xe842b840d78c9e 0xab60fb8a5c84a7)) (q (w 0x173a191c4a90645 0x112210c4a70bfe 0x1b3a022c0ed0b8a 0x4bc2f240ed8512) (w 0x7142fb861889eb 0x168e11985aa8a03 0x104c21a46198af6 0x197e47b83d08c9b))) (q (q (w 0x1222330c57d0b71 0x7042eb467d90e6 0x8040f64681837a 0x197437685848d37) (w 0x1b6619d89ce8d9f 0x1b3a376c4df09b5 0x298a38ac20d0766 0x1c542da477f8142)) (q (w 0xb5420a47158b76 0x940634415859e 0x21ce29485588f37 0x1232448c33b13ad) (w 0x79c4d149cf87d2 0x1354187888e93af 0x28f654686e6941b 0x249e211892707ad)))) (q (q (q (w 0x1ec231dc63b04cd 0x76c1184a4387de 0x29662298a80949f 0x2302540c3150819) (w 0x54c2894a9f88a6 0x160c2c083c09593 0x2b461f5879e959b 0x1502447c4a9111d)) (q (w 0x57a56ac58f020a 0x31a56cc5cf0c0e 0x2b7601d8adb811e 0x36c06987270eca) (w 0x29843dc4adf8192 0x26c04e87651152 0x4f40854a61811e 0x6ac0d389a90426))) (q (q (w 0x22a40b5827504f2 0x114c3b24ae790de 0x2bb61b6872701c2 0x840638ae71106) (w 0x29843df843b086a 0x1efc5738a1a95ff 0x1eca583caff14c2 0x286a584c27b04ea)) (q (w 0x2bfc58388c7053e 0x1e6446381a695ff 0x2b9a583c1ad036e 0x2b9e3df829f118e) (w 0x298457f87b9121a 0x2bfe23f898694c3 0x2c2e2918555034d 0x2982525c4411495))))) (q (q (q (q (w 0x5ac13a4a6195fe 0x2bb44f68726961b 0x2bfc246848906da 0x81c02b806495db) (w 0x4d40bf8075076a 0x232c05580a9084a 0x192c2f988d90576 0x15e140869f0d26)) (q (w 0x240c1fd806d0e8d 0x1f142e180658f92 0x298402b848b06d6 0x1ecc45487b90886) (w 0x23c04d809d0eca 0x11fc3de8781010a 0xed4300405795fe 0x2a409a817f066a))) (q (q (w 0x148c3e140758156 0x2c22054c5290a56 0x2982055c2bd114e 0x2b7c23f83cd1206) (w 0x2a450e80aa82ff 0x6d40bf85c30f8a 0x81e1b68adf15ce 0x15441ad83150151)) (q (w 0x66a19ac93d11a6 0x239c19a83b582a6 0x26f4437836f0d5a 0x1c9c3cc85c70f8a) (w 0xed4055433588fa 0x1ee2055c64b0c2e 0x17ce21d8441086a 0x7410383350f75)))) (q (q (q (w 0x64c0198021003e 0x114c4ed40438086 0x10c01d8726840f 0xa4422989188087) (w 0x10e02188c6866b 0x2aba300c24b0f91 0x1d1a481c0210152 0x1b7405580d5118a)) (q (w 0x2814393801f1206 0x1f1414f81b7003a 0x10e02180330b8e 0x2ac34f85f30915) (w 0xcc055cadf053e 0x6d400e8021130e 0x1c9c02187bb06da 0x5b413c40438076))) (q (q (w 0x10e02188c68be7 0x15a032c47f00c9 0x12a4293405795be 0x1b44768a6a9207) (w 0x192c45380cd0e8e 0x2a42dd870f120e 0x171c14187c50892 0x1ee445480570f76)) (q (w 0x9404e87b30eca 0x2a604d808f0046 0x2c1a476c94d110d 0x24662e387c50046) (w 0x1eea4edc2890b75 0x15e054891900ae 0x122a054c31b084d 0x13b41e0491986da))))))) (q (q (q (q (q (q (w 0x14bc2a84a1d89d6 0x2bfe0b8827895bf 0x76c2ea81e10f66 0x18403b820f0016) (w 0x15442a98593143a 0x341fe83f50cb2 0x1ed44e387c315be 0x17a432187bd0f02)) (q (w 0xb04323893d0c8a 0x1d1c2e287c90496 0x171c3e281c301ce 0xa4406480e90e4e) (w 0x15c06380e30eca 0x1f14393836f0086 0x15c06385c701d2 0x114c468400b8086))) (q (q (w 0x37c39387650386 0x16ea006c0c901ca 0xaf409a82430782 0x1a5432589070576) (w 0x1e043da848b0d3e 0x343a380c90f7a 0x31c00587bb15ce 0xfe41f9804300ae)) (q (w 0x1f14063800d0e8e 0x1eec57380650b86 0x3602b80430016 0x1d1a03bc00b130d) (w 0x1a7c036864b148e 0x1940bf8aed0f6e 0x10c06380c90f92 0x15c573800b0f76)))) (q (q (q (w 0x7862ed89c682ff 0xc940e187c3057a 0x1ee407084350e4e 0x10ec22984410eca) (w 0x29845738077001a 0x10c02b80c70192 0x5fc2e187c506d6 0x2aa006c00b0f76)) (q (w 0xdb43cc81b5006e 0x9d4393802702d6 0xa0c3b287b301c2 0x1dc006827b0522) (w 0x15c063800b0f76 0xfec50d400b8086 0x10e02c81ec801b 0x15e1fd824b159d))) (q (q (w 0x1de14a82930215 0x2ae122828d0575 0xa3415d82090b71 0x6bc0d885ce82ff) (w 0x119c23282da8bab 0x9f412182ba8bb7 0x6bc0d880fc8bd3 0x291e10982788f33)) (q (w 0x1efc0854a6184ea 0x2b7e2be8562959f 0x15c24aec49f12b9 0x69a1e2c3c50776) (w 0x12a41e24ae7839a 0xeee1dd83a0878b 0x272a576c05d03d9 0x7340d449cb8786))))) (q (q (q (q (w 0x2c2607180c6960f 0xc6c28b4b0f8122 0x2c4e47b89629623 0x2a5e0db84e1152d) (w 0x283e55484a9141d 0x2c560fa85890ae5 0x145258bc5930b69 0x29fc5194b198632)) (q (w 0x18fe044863e94ff 0x8ec485840f0ea1 0x2c7608681aa9637 0x133a58fc1e70ac9) (w 0x185c0cd49919322 0x2c8e11d87509643 0x1dba592c09d12a5 0x254c40c84130512))) (q (q (w 0x16fc11d89a2964f 0x2ca610982989347 0xa044d14b2b8316 0x32414189a2965b) (w 0x1c44c380c7165f 0x104592806d0ea2 0xa0c5374b3191d6 0x10cc2bd843b0476)) (q (w 0x79c410839f0aea 0x3242df8b3103b6 0x254c0388987018e 0x104592806d0ea2) (w 0x76c4d14b3191d6 0x268e13a827904f6 0x1d4459887d11236 0x1c403680c9130e)))) (q (q (q (w 0x64c4758b25018e 0x8bc13c491b8082 0x23ce11d88f2964b 0x7e2598c8f5057d) (w 0x2cce2bc8571042a 0x16da59ac0230355 0x23d415d4b378a5a 0x2ce604e80c691eb)) (q (w 0x8542bc4b3b92a6 0x15e259ec39f0ae2 0x2cf61cf8b3d03f2 0x23ca59fc16b15e9) (w 0x78445348f38b7e 0x24244a44b418386 0x25264c483fb1312 0x23d248dc4771235))) (q (q (w 0x1f3247ac5bf12fe 0x2d0e13d828304e6 0x8a25a2c23b1661 0x49a4c8c4a11322) (w 0x2d1e26a84dd0286 0x1eea5a4c0d90e9d 0x3544344b1b9636 0x26144c988f29697)) (q (w 0x1cc44e281b501aa 0x1d4401d8021003e 0x314038806d130e 0x1e8c4a988eb1676) (w 0xd142a049939236 0x264e23b89929677 0x158a5a6c2ef05b5 0x14a42914b4f8942)))))) (q (q (q (q (q (w 0x2d4e370856696a3 0x88a5aac6170331 0x3244d14b5783ce 0x199e0db86669347) (w 0x25b616484b312d9 0x212a5acc4771031 0x167c16d83e105de 0x76c2ba857b078e)) (q (w 0x16fc4c48909044a 0x10cc038898716b2 0x264c060895313a2 0x15d445e85aa96b7) (w 0x134417782db078e 0x218c5ad826d1096 0x145c36486c30c5a 0x2d6459e849f0956))) (q (q (w 0xc544e8843300e2 0x246c504815904ba 0x30421c832512e2 0x1d4245ec9531326) (w 0x14ac4524b5b88ee 0x269446e851504c6 0x8ec11286290c4a 0x16fc17784130b86)) (q (w 0x5640368b5b12a6 0x26140f3891b1412 0x9b41ef8071130e 0x45c4c84b5d96b2) (w 0xf7c16e8b5d1362 0x246c50485bf04da 0x261c4c281e716b2 0x2524593499180e2)))) (q (q (q (w 0x2c9e1778b469293 0x98c25089b11292 0x269446e86f30a2e 0x894314862511de) (w 0x12bc0f389911212 0x16fc0ac88bd130a 0x1c44c3891b1412 0x2744219806d16b6)) (q (w 0x10e41928971062a 0x18964a989930182 0x9c31289a31365 0x264c06089530872) (w 0x1b45ad8071130e 0x16fc08b885e8c4b 0x217c5a389b090bf 0x9d40b88971095e))) (q (q (w 0x28240ed81fb0426 0x261c4c980c11236 0x26141ee838700e2 0x7ee4a98625073e) (w 0x16fc47786410575 0x217e13d89930192 0x15f433089670b39 0x89c08684d909be)) (q (w 0x16fc4c4890910be 0x26c245ec43b04f6 0x242445e885f131a 0x217e48d8a090b7e) (w 0x40410b85030b55 0x217c2e18b470532 0x2d42c68471059e 0x9c0b384af086a))))) (q (q (q (q (w 0x7ec13c827302e2 0x261c4c980c11236 0xe641ee83db00e2 0x254c312839f130a) (w 0x6240c8802883f7 0x79c59789928a07 0xe7c4c281fb1366 0x1c44c389530c4a)) (q (w 0x10d20fdc06d16b6 0x63c2a0458d8902 0x217e26f854e8c4b 0x22f60da82830579) (w 0x76c43683b504f1 0x16fc33388f30c82 0xef421a43b5836e 0x23aa484c63d0746))) (q (q (w 0x43452741fb83f6 0x185c2ef819904c6 0x246e4b385b691d7 0x206a4a4c3bd0745) (w 0xa141314953822e 0x204a150c2a103ba 0x79c59649678afa 0x261629585b692e3)) (q (w 0x149a4c3c4a10ac9 0x226a19ec521067a 0xb941ae489b836e 0x26461b785529313) (w 0x1cc24a9c9530f75 0xa443b7499386de 0x1cec06d881e9347 0xc7c22e84349363)))) (q (q (q (w 0x26d64da80449367 0x1482504c4530911 0xdac1ad4a4f8a72 0x14843128274965b) (w 0x26bc2e04625867a 0x213a597c283135f 0x148418a85290dae 0x109a36bc36b0a4e)) (q (w 0x236e2df844311b6 0x69a5acc09f04f1 0x26c13a4b5b803a 0x2d7e5ad827496bb) (w 0x138448dc91b0b39 0xefc3824b618a56 0xdb446d47058ae6 0x58c0d248db8636))) (q (q (w 0x19f42cf4b638392 0x2d9657782f08cfb 0x135a5b3c4a909b9 0x85c1384b698952) (w 0x51409f81a496d7 0x2dbe1de83a096db 0x9d232fc2e50cbd 0x26e20b0c1611352)) (q (w 0x2a4d4c69710c6 0x8445b549b9853a 0x51409f81a28423 0x1d9c46d87ce827f) (w 0x26c04e87d90e52 0x139c06b48db810a 0x2dc603589b896d7 0x2dce3be83fb0e81)))))))) (q (q (q (q (q (q (q (w 0x2dd640a83fb0e9d 0x1d9a0ecc5c303b1 0xd6a5bbc7d10886 0x1a9c2524b799246) (w 0xd625bec5d716f7 0x1c44544b7f8636 0x12325c1c16b1703 0xa744634b8586da)) (q (w 0x84412c48c78326 0x2e045c188c7027e 0x1ee209fc07116e2 0xa7c54348c7853a) (w 0x2e0e04f8274950f 0x14ea5c3c9550acd 0x114c3b6413f827e 0x15f44204b898882))) (q (q (w 0x2e362be873c9717 0x9d25c7c5bf0cf9 0x2e4604d80c7003e 0x2b0a5c9c2e51169) (w 0x16fc354487190e2 0x2e5e01089c4972b 0x1d925ccc29d159d 0x15ec54d4b9b853a)) (q (w 0x2e7614e87c69537 0x2e7e16782d108dd 0xb6a4a1cb891285 0x1c1a5d0c37d0702) (w 0x5f409a82050662 0x153c2db85b50a9a 0x2e8e270854e8e0f 0x23f41ac4ba5836e)))) (q (q (q (w 0xcac27a48fd87a2 0x13d61b085d88657 0x29da5d3c0990865 0x7ec5254a778a56) (w 0x5642894a4b88fe 0xc3c183886a9753 0x2eae27e84d6860f 0x18925d6c6150339)) (q (w 0x17140fd4baf8b86 0x14dc27b82da9763 0x187630e85ce9767 0x2ed606c823b1511) (w 0x1e8a5dbc38f124d 0xfbc3a44bb99282 0xfbc3a84bbb8fbe 0xfac4114bbd87d2))) (q (q (w 0x1d325dfcbbd0ebe 0x13325e0c7f707f6 0xb541c24bc385ca 0x2f044024bc585a2) (w 0x1b7c2db4bc7977e 0xf7c18482f28dbf 0x20741f587589793 0x1d741f588209797)) (q (w 0x2f3e00f81a4979b 0x6a20fec1fd0461 0x28f42b44bcf979e 0x6a251ec38f1586) (w 0x24e25e8c1490286 0xb944944bd38082 0xa743db4bd587aa 0x10ec219894297af))))) (q (q (q (q (w 0xb0c16f85bc97b3 0x1b2c48645bd896a 0xdac3e246cb8882 0x19e033808297b7) (w 0x2f02041c4051395 0x11e456149cb977a 0x198e25d86629587 0xdea311c4750c45)) (q (w 0x11ec4e1437b8616 0x17a614d85e89387 0x2eca4b6c0fb12d9 0x24dc55a4bb3897e) (w 0x1b3e25c86ce956b 0x199a45ec29f1179 0x3344b84667853a 0x226e14f889a92e3))) (q (q (w 0x16f219ac0d30669 0x87c50045bd85ca 0x28fe23d8a3e9403 0xf0254cc4771531) (w 0x11e449343c1896e 0x287625a8a1c924f 0x183a566c4b71599 0xa6c508460f853e)) (q (w 0x2d1614e8b449423 0x1c72597c29b165d 0x11f447e471d896a 0x2ed614e8bb491fb) (w 0x23aa54bc29f152d 0x11dc59642a38546 0x296e23b8a5a91d7 0x1c02556c4771559)))) (q (q (q (w 0x36402b470188f6 0x2cb623c8bb680af 0xd725dbc2811255 0x11d4172836d006e) (w 0xefc2c78572977b 0x2f061488a6e8b1f 0x21aa5eec43b0865 0x16fc52c4bdf85e2)) (q (w 0x26004811a94b3 0x2a7a08dc36d0e41 0x241c4e04a9f8b7e 0x8c5ad4be18d2a) (w 0x135c577850497c7 0x138458983d497cb 0x2e4a5f3c5bf05ca 0x10456d4be986d6))) (q (q (w 0x273602089cc97d7 0x24ca5f6c4430e5d 0x21ec2784bef85ca 0x2fc616e84da90f7) (w 0x2fce290833d0a81 0x2fd641d84e11091 0x13725fbc8350215 0x15bc21c44dd96ca)) (q (w 0x2b0c3fb4b65895e 0x2f541e94bf9900e 0x2fee2be880297ab 0x2e3a5c9c36d1725) (w 0x2b141ac4bfd87f6 0x2ffe0fb8704958b 0x2752600c38f0ac5 0x15f44184c0388ce)))))) (q (q (q (q (q (w 0x301e0858c05906a 0x42a604c4bb0215 0xdbc39e4c0b83e2 0x303e2be8844981b) (w 0x1672608c17911f5 0xfbc5f34c1389c2 0x305e0b68b5e982b 0x296a60cc39f0ae1)) (q (w 0x233452d4be197c2 0x307604c84349837 0x18f260fc2911381 0x17344e3463d864a) (w 0xa5460545cd9382 0x9ba610c27904ea 0x1962611c29303e2 0x175c1d24c258d02))) (q (q (w 0x309e13d8270874b 0x308a614c3ef1585 0x6342904c23812a 0x5245f24c2b97e6) (w 0x30be0928230985b 0x1982618c38717b9 0x2a6c2dc4c3394e2 0x21e43468703084a)) (q (w 0x30d623d8a9b9146 0x166a61bc2e5099d 0x30e61e08a1d07da 0x159261dc1e70449) (w 0x2db460446df8dbe 0x9446044b6d8422 0x79c36f4c3d849e 0x2a9c52646df8506)))) (q (q (q (w 0x30fe2e381fa954f 0x310601180271389 0x224a598c5bf1661 0x16fc06882910386) (w 0x310e4bf8a6e9127 0x12440fd4c458522 0x31160648c44988f 0x2e4413d80d11885)) (q (w 0x15f44648749188a 0x1c7c2e285bf0ebe 0x1d740388747140a 0x1d041c3842d073e) (w 0x1d340fd89f108be 0x27c44f0843b08fa 0x22b4022442d83f6 0x278618d88069193))) (q (q (w 0x434621c1530349 0x1f440068748988b 0x343ae4c4983f6 0x2d5a006c1fb1042) (w 0x11ec5bf4b578536 0x312e40c810a96ff 0xd6a626c8250215 0x170230ac19b0c2a)) (q (w 0x45c41e4b5596aa 0xc3c4254c4f8f92 0xc2c42543098612 0x13445e4430b860a) (w 0xb6c36c86a11096 0x10cc4e889c50612 0xa6c3564309873e 0x162e14d858a861f))))) (q (q (q (q (w 0x22c4265857b13e5 0x218c46a89c90b3a 0x2ffc2d38a4c93e7 0x2f260a981988b4f) (w 0x6dc15e4c5184ea 0x14842aa8c2a98a7 0x30ae0f282288aab 0x57614d815d04c5)) (q (w 0x3f21a4c3490a81 0xc6c41b4c558412 0x315e1ae835b05ca 0x2ea2541ca83110d) (w 0x8f45444ba98a56 0x31660fb85749513 0x268611d89a10ccd 0x96a573c03f15cd))) (q (q (w 0xdbc4c1425b820a 0x18ee31d842698b7 0x31762e38ba51001 0x226c14f835710f1) (w 0xd5e2e3880109c2 0xd5c44dc1fb10f1 0x1edc480898c86af 0x21fc2c74c5f8b22)) (q (w 0x2cbc3e647058e0a 0x317c38281db03ee 0x31740fd85c10c5a 0x164414f83570da2) (w 0x130c0c9850f093e 0x1ffa1abc4a11006 0x127c29485090a3e 0xdac4004509862a)))) (q (q (q (w 0x1bf431688b090ff 0x163c2ce8c5f83b6 0x1a9c2eb81ff0b06 0x318624f855b094e) (w 0x31845fd888b0b39 0x30fc40287870ff2 0x2a942948a729117 0x31863ff849f187e)) (q (w 0x120c38e894d0155 0x164c63083f1089e 0x30fc40287870fc2 0x167a630c5c70fee) (w 0x7fc2c1858f18be 0x200c25386a70bae 0x45c4458c611432 0x1e1c3fc87b71202))) (q (q (w 0xa7c61f8805093e 0x16bc2cb89f89117 0x1f340fb870498bf 0x129c1998abc8e0b) (w 0x173c07e85ff0cba 0x170432580ab0916 0xfdc1f888a3119a 0x318e0358bc6957b)) (q (w 0x1ac3a64c658b8e 0x1fdc61f8a8f18cf 0x15f42534c698b8e 0x173c38e85ff0b36) (w 0x9142c18a1698d7 0x31a4227844b18d6 0x222c471886318ca 0x1f8414f81b1035e))))))) (q (q (q (q (q (q (w 0x30fc40287870ff2 0x1f32445c5c70fee 0xa0c2bd8bfb149a 0x192c43182bb0b3a) (w 0x319661f85c111c6 0x76c2bd857317f5 0x18b443188b10b3a 0x31a661f85c111c6)) (q (w 0x1edc4e680c918c9 0x13a4097824918d2 0x1082097c1ad100a 0x1f32210c57d0b06) (w 0x31b613d8283182e 0x16e42dd81810841 0x31c60c085b698df 0x2ac15d80fd0b2e))) (q (q (w 0x31bc22784830cba 0x1704535864b120e 0x1f8409783f707e2 0x30fc40287870ff2) (w 0x222c3cf8c6d0fee 0x171c24f87ff035a 0x171c5e38b711002 0x112c32e4c739002)) (q (w 0x31de125865a98eb 0x2dae2d08a1916d5 0x15f425383670c9d 0x31ac44181810b6e) (w 0x112c5b58245056e 0x241c4318c6f089e 0x1f840978a6b11c6 0x30fc40287870ff2)))) (q (q (q (w 0x1e7c63685c70fee 0x127c3ff81ad1116 0xa6c5e987cc825f 0x222c3cf8c73025e) (w 0x16ea097c801035a 0x1a9432e844f0a66 0xfc42be8421094e 0x120c2dc453387ee)) (q (w 0x2842241c2bd0a66 0x5b439687cd01b6 0x2732299c555039a 0x192c15e864f8192) (w 0x14cc61f8c6d0b82 0x1fdc61f87ff093e 0x14ce09788010b8e 0x54c13d889d17f5))) (q (q (w 0x1f340cc82b90b3a 0x239c32588630f6e 0x17044718c6911da 0x13a41248c3f0d5a) (w 0x2004402849f0222 0x446299879f025e 0x2af41598c610b39 0x108407e865d089e)) (q (w 0x218c241828d051e 0x29ac471864b120e 0x1e1c3fc87e10b82 0xfc4088812f187e) (w 0x20042e387f707ee 0xa3451c4483900a 0x31dc63389009117 0x171c3fb88050572))))) (q (q (q (q (w 0x131c04c8c509473 0x1084365859b0fea 0x9ec141828f0f9a 0x120c19a876b1472) (w 0x238c473864b10c6 0x1e7c08886ad0b82 0x20143c387f90a66 0x20042e387f7187e)) (q (w 0x15545e94111825e 0x1f343cf816d025f 0x127c088829b053e 0x14bc06b41118ffe) (w 0x153c2be858105fa 0x218c49e859d0aa6 0x35e15c86450c8e 0x92c241c8c50e99))) (q (q (w 0x35c365c23d0a67 0x2af640287f90fc2 0x21962d088650571 0x20142708abd0d96) (w 0x15545af4abd8222 0x9ec14187cd02da 0x1dac01f8ada96d7 0x32406d80d30e5a)) (q (w 0x318657d876a98a3 0x9ec14182910f9a 0x219255ec7ff157a 0x22ec2ce40d781ae) (w 0x192c32782ba90cb 0x1fe4210859d0dfa 0x2732327c8050f0e 0x1d342e480f181e2)))) (q (q (q (w 0x70c396864f0496 0x6f40e081b70f3e 0x20142a184e1035a 0x127c5b58abd0222) (w 0x2af40db879f0ffe 0x21fc2a9464f8222 0x15540c78b5e9177 0x2af60b6852117e6)) (q (w 0x31ae2bd8a4d17f5 0x2af4637c29f0f3d 0x193c14d87cd0a86 0x44624f87ff0222) (w 0x1f34327c0c91721 0xae444382bf04f6 0x319e1258c6698e7 0x192c6398c799202))) (q (q (w 0x31ee402854f0dba 0x31f621d83e10939 0xaec2dd85a10192 0x238c325890710c6) (w 0x197263fc5c114d6 0x160407e836506d2 0x1f34141891b0b06 0x13843c387f90fc2)) (q (w 0xfc4b44c818a56 0x25a663f88e501d2 0x9ec63fc16b16bd 0x13841b08c8112d2) (w 0xfc0d349698a56 0x98c641c1531903 0x4345e74c858506 0x31ac3db88b1190f)))))) (q (q (q (q (q (w 0x15cc0ed8c850f9a 0x177c431859d0af6 0x153436e86d50c5a 0x25a629584e112d2) (w 0x3c612580f10e99 0x6f40e0872d12d2 0x138463d81ad0386 0x150c2e4852b100a)) (q (w 0x24040ac870492d3 0x192c4a58c730a2a 0x2e941ab86dd0da2 0x127c4b4879f036e) (w 0x201425088030986 0x1eda382c1110a56 0x1a043774ba58446 0x28e61418a389913))) (q (q (w 0xefc645c0a10741 0x7dc50a858f154e 0x28e4647c7cd191b 0x1eda51ccc731202) (w 0x31443cf806b131a 0xa0c63b82bb0e9a 0x17641958c68931b 0x317c2d887b70a2a)) (q (w 0x167463283f107ee 0x1e1c3fc87e10b42 0x1ab44d285c70fee 0x5f405588e310c6) (w 0x30fc2e0864b0576 0x16cc27a85588657 0x1c7227acc3f0a52 0x220c2ec83f1089e)))) (q (q (q (w 0x17e430d81c506da 0x2d7c0a9832b09d2 0x2ac15d827b02fa 0x1fe43f0819318a2) (w 0x26343e681ad0f0e 0x30fc2e0864b0c5a 0xcae40085c70fee 0x31ac3db811718d1)) (q (w 0x30fc47188630b3a 0x1dac04889ec89d3 0xaec06480d318bf 0x22740ed8ba498cb) (w 0xd5c28a815304e2 0x319413d82b509ea 0x1cb427484df098e 0x1f34195879f036a))) (q (q (w 0x171c3fb8805131a 0x6b431686ad134a 0x30fc2e0864b1472 0x128440187051002) (w 0x99a195c49f0222 0x142c0c08b2f0086 0xd5e11781a48087 0x19740ac83770389)) (q (w 0x5dc2fc80fd0c36 0x15cc24681db165e 0x15ec2c08597089e 0x127c02185b70b76) (w 0x228c46685c10bbe 0x92411e8a6b120e 0x323c15b82450562 0x192c51c832b1202))))) (q (q (q (q (w 0x171c61f87f70b82 0x1fe43f087051002 0x200c402849f0f0e 0x9ca021c1110942) (w 0x32345eb41c59916 0x10c195c29b0f9a 0x127c08884a11006 0x17140fd85c08087)) (q (w 0x2532088c64b0086 0x1e6c29344e983f6 0x6640ce81530066 0x1edc08b85c10c2e) (w 0x31443a6879f00d6 0x186e45380c901b2 0x21e436888bb0fed 0x17140fd85c31002))) (q (q (w 0x54c36b47058086 0x131426381990daf 0x1e7c40085c50fee 0x127c02185c3157a) (w 0x7ec2e086170e0a 0x186c3e680430b8a 0x1fdc088849f03f6 0x1c163ff80430b8a)) (q (w 0x1c0c45dc8c30bb1 0x78c1e048c390f2 0x213c0a982f9165e 0x1f8429485090a42) (w 0x234c3fb849f0f0e 0x20042e281fb061e 0x194a284c0430b86 0x14242a68a53098a)))) (q (q (q (w 0x24f43fc87e11006 0x20040fd830f11a6 0x17143fb87ff10fe 0x572262c0430b86) (w 0x1a9c30686810402 0x220c262855b094e 0x1104227844b10fe 0x1fe42e085df1186)) (q (w 0x7040de81fb0f0e 0x44415d8abd0f9a 0x2dac2e287f718a2 0x200438281b70f3e) (w 0x127c3ff80430b86 0x229c24289c08223 0x271c38186410506 0xdac4e344c58da2))) (q (q (w 0x7ec43c86d10a13 0x2004382c5c50fee 0x21fe08880430b86 0x113c22582090d9d) (w 0x14ac4e085b70576 0x113c2258658931b 0xdc41d986ce9473 0x28e42ec8a731436)) (q (w 0x294c4c6828d0d02 0x21e432086d10e06 0x32242c2498d8a56 0x31444c64ba58412) (w 0x128443f81b70f3e 0x1e1c3fc87e10222 0x17143fb81fb0b22 0x44602185c31002))))))))) (q (q (q (q (q (q (q (q (w 0x71408f818b0ba1 0x169c2c3823117a6 0x2c5452681f7142a 0x2af43ff84a11006) (w 0x2f5c14f87cd0f3e 0x10c2e181110536 0x54c5f94043893e 0x98c0e2c1750223)) (q (w 0x14a455245a782ba 0x19724c6c5b710ff 0x15442c084eb0662 0x14a42db85bb0a9e) (w 0x191c483893d154a 0x1b2c4434a158c86 0x1f843e68283142a 0x1a943ff849f0ff2))) (q (q (w 0x171c40080430946 0x2a92632c5c5100a 0x222c2db4c69893e 0x1fe463485290366) (w 0x10c25186a70f0e 0x1e7c2e288051002 0x1ffc2e38c65157a 0x24f43218907093e)) (q (w 0x137c06b4c698c8e 0x43421084d7051e 0x24040ed8223021e 0x2fec63585730f6e) (w 0x1e1c3fc87e10af6 0x171440280430ffa 0x1ffc6328abd0f3e 0x35e2e38801093e)))) (q (q (q (w 0x31a632088ef18d2 0x175c0ba817117e5 0x1e1c3fc8249048a 0x128c35387ff093e) (w 0x171440285c70086 0x322e0af81989913 0x218c46a80d70b39 0x2f940868c8b0c22)) (q (w 0xa3c2eb812d09da 0x31a464482b9051a 0x319412e8abd0f3e 0x1ff424f87870ff2) (w 0x128c353860d0ffe 0x20142e388010086 0x5c452040d78b8a 0x319652681f70b1e))) (q (q (w 0x299a634c4410fe9 0x113c63a4a6787ee 0x175c11c88c498eb 0x15fc2ae8b2f02aa) (w 0x112c43f85ba9913 0x26341048c890b0a 0x1fe42c888790e06 0x1a9c3ff849f0f0e)) (q (w 0x10c25186510dd6 0x194614187f703f6 0x2014644c23d1189 0x31443a6879f0ca2) (w 0x13a463988a701b2 0x1372328c0d70fee 0x4145f94c8d824a 0x76c13181f902a6))))) (q (q (q (q (w 0x19443e64c8f8ae6 0x190406b889a8ca3 0x76c08788b09923 0x1cb2649c5730f6e) (w 0x32406d80d318be 0x9ec1488c6098bf 0x3244630cc5f057a 0x1ffc06b87f70ca2)) (q (w 0x91458288b681af 0x6f40e086810842 0x171c2e28801100a 0x1a9c3c387f909d2) (w 0x241c06b80430946 0x13a632288630c86 0x200455e81b70f3d 0x16ec5338c748ca3))) (q (q (w 0x1e7c0b685210a52 0x1ffc24f87f90fc2 0x201402184a30d4a 0x16741fb84ee960b) (w 0x108412288f11923 0x2c140d881af0baa 0x17fc35a87870ff2 0x190c48380430946)) (q (w 0x1924466864510c6 0x170c4028c3f0a86 0x19442e387f718be 0x1f3424f87ff01ae) (w 0x17543cf44e989d2 0x1fe42748c6d051a 0x128c2ff87ff0f0e 0x13a606b81ad0086)))) (q (q (q (w 0xaec100863502b9 0x6f4340879f18a2 0x7ec3fb8801036e 0x1e1c3fc85c50b86) (w 0x1eda31ac2830c1a 0xa8426b81db1156 0x17442ef81210b4e 0x16740a981650dfa)) (q (w 0x127c29485470a42 0x1a9c30687ff0ffa 0x20043cf80430946 0x7743db46b583fe) (w 0x137c2ef868f0b4e 0x1ad445b891b0e1e 0x6f43408421048a 0x1e1c3fc88011602))) (q (q (w 0x18343ff87fd093e 0x13a431a88050506 0x10c25186a701ae 0x4945e745a78f3e) (w 0x314415d89010d6b 0x1e7c2d385c70fee 0x18d414181ad0ffa 0x128c35380d709d2)) (q (w 0x29c44c645a78086 0x6bc4008421187e 0x20142d381b70362 0x1e1c3fc82830c6a) (w 0x128c35387ff093e 0x108627480d70086 0x69415d81251201 0x17543cf816d18da)))))) (q (q (q (q (q (w 0x1fdc4028c5f0156 0x1f3432885c70b86 0x1e1c3fc84e90842 0x17fc3ff87fd093e) (w 0x35c0d680430946 0x10862ad81fc81af 0x13a602186b50ff9 0x2b022d3c5c51135)) (q (w 0xbfc19883b70afa 0x271c4e085b70a9e 0x15f45bd46518a56 0x194445b85b70d02) (w 0x21e461f88010a56 0x1e1c3fc87e10506 0x24f432189070086 0x19042d388050c8e))) (q (q (w 0x30fc43c48ab81ae 0x1944582c8011583 0x241c02187f90fc2 0x2014323893d0c86) (w 0x194606b86410b4e 0x2dee2be858316f9 0x14ac0de81c10b6e 0x1fe43288b0516fb)) (q (w 0x190c48380430f0e 0x35c32085a7100a 0x237c38885668ca3 0xcc432c8445075a) (w 0x1a9c2528a910afa 0x153c27584ed0bae 0x1902388c52b138e 0x13ac32c4ac19582)))) (q (q (q (w 0x167c2ce832d0762 0x54c548857d0a2a 0x1e7c3538b5f094a 0x6b415881b70d02) (w 0x2b04400852b0e22 0xa34148828f0ed6 0x22ac3e6865104f6 0x218c49e85a7100a)) (q (w 0x191c4a58955120e 0x1f8432086430c8a 0x35c02187870ff2 0x169c26287f68ca3) (w 0x1b2c40244c58b8a 0x221c06b84c51157 0xc044414ac18ca2 0x1a0451c837514ee))) (q (q (w 0x27042db82bb0412 0x7ec3fb870318a2 0x1fe43f085c50b4e 0x6dc3cf852b0f0e) (w 0x77434086a6960b 0x24045ab88b1094a 0x2f3c08681250f6e 0x20145be870f0c5a)) (q (w 0x6b40db879f160a 0x1e1c3fc88011582 0x194406b80430ffa 0x221a560c7cd0506) (w 0x240415d4c899912 0x17543cf8c5109d2 0x15f42c184a50bfe 0x201402187870ff2))))) (q (q (q (q (w 0x30bc48044e9835a 0x325662882bb0466 0x231264bc2ff0b35 0x7fc2eb4c9983ce) (w 0x200c252858f0d4e 0x32543cf81b11932 0x142c0c08b2f03b6 0x127c3c387f90b6e)) (q (w 0x30fc06b80430ffa 0x31dc3a68c8909d2 0x170c2e387f7100a 0x19443e682831582) (w 0x2b065608c3f14e2 0x200462f8b050579 0x32262e285c30fee 0x4343cf83530339))) (q (q (w 0x153c26f84d70d1e 0x185c43c893d138e 0x16dc38787030e16 0x127c15c890118d6) (w 0x322440280430ffa 0x35c29586511582 0x137c4df84d686a7 0x1ad43db89011236)) (q (w 0x1e7c5bd870f0c5a 0x6dc0e081bd16fa 0x20042958353035a 0x1ff424f87870ff2) (w 0x2b0464488050086 0x12321a9c0d70ca2 0x16e463a83f7192e 0x21e434986f30e06)))) (q (q (q (w 0x240435a879f0f32 0x2ac15d81ad09d2 0x30fc3fb8c5f057a 0x322440283530b8e) (w 0x1ff43c387f90fc2 0x2b0432880d70086 0xdd409c887a86a7 0x1fe463989c70a9e)) (q (w 0x1fd2274c52b0f0e 0x296c21d8441183a 0x2d7c0a98515062a 0x13a40d681b70f3e) (w 0x317c29586ad134a 0x1fdc40086930da2 0x17142e185a703f6 0x13b463d44e98b22))) (q (q (w 0x20143c387f916f6 0xa3c148876b09d2 0x2b041a9827b051a 0x35c29580430ca2) (w 0x43411387b6937f 0x167426f84d70d1e 0x10c3fe849f0566 0x1a3c0928c2c96fb)) (q (w 0x218c5be4c1d8d6a 0x1fe43f087110daa 0x26fc402825d0f0e 0x307448082bf1002) (w 0x1dac274849f0ffa 0x9ec146828f0522 0x10c06b8ac106a6 0x2df64aa88ef0ca2))))))) (q (q (q (q (q (q (w 0xf8424e845f11c9 0x218c4e3859f06c2 0x2df43858709127a 0x26fc2e4880510f2) (w 0x240415f80c91002 0x13a424f87fd183a 0xa3414782910ed6 0x35c560835304f6)) (q (w 0x31f25bec6510086 0x167c2da8c2d86c2 0x1b443798703138e 0x240415f80c916fa) (w 0x1ff424f89bf183a 0x1dac27485c9100a 0x9ec146828f0522 0x10c3288ac106a6))) (q (q (w 0x26fe06b88010a56 0x2fec6358c9316f5 0x127c3c387f90af6 0xc1454e4b7d8086) (w 0xf8426f849d09aa 0x324159859f0b3a 0x16d421d85c9093e 0x26fc3cf88ef16fa)) (q (w 0x1c4436a88630a56 0x13a4402825d1002 0xa3414782910ed6 0x1944560835304f6) (w 0x10c3fe80d712aa 0x2df63f087f90f0e 0x20145be8c79057d 0xa34148876b09d2)))) (q (q (q (w 0x10c06b865104f6 0x2df65608353051e 0x4340ce8033161d 0x24f42a784df09ae) (w 0x127c4368b7d0e16 0x1dac27485c90ffa 0x9ec146828f0522 0x10c3288ac106a6)) (q (w 0x1e7c06b88010a56 0x237c13a4b7d937e 0x66432c8153088a 0x16d430b810d0662) (w 0x2dec2eb86e909ae 0x6cc38884df09d6 0x1b4438189c70a9e 0x14ac4df879f16fa))) (q (q (w 0x1e1c3fc87e11002 0x201412e87fd093e 0xa3c148876b09d2 0x2b041a9827b051a) (w 0x1ba602180d70ca2 0x127c34785570d69 0x4722abc0430ffa 0x160cc819b000a)) (q (w 0x9d4539809918d1 0x185c00281530a16 0x180c2ab879f0b82 0x8f41248c6b0b9e) (w 0x30fc3fb8c731202 0x1e1c3fc86e90b8e 0x1dac2748805093e 0x9ec146828f0522))))) (q (q (q (q (w 0x35c3288ac106a6 0xfc587411d8086 0x6dc0e1879f0e5a 0x1dac27488010b92) (w 0x9ec146828f0522 0x10c06b86511582 0x32422abc353023a 0x175c3798a170d7a)) (q (w 0x1e7c0d8887916f6 0x171c61f87f718fe 0x6b415885570a86 0x1dac2748805023a) (w 0x9ec1468291051e 0x1fe43288ac106a6 0x35e06b80430f0e 0x476323893d0a11))) (q (q (w 0x121a1a9c0d90905 0x21fc2a74483962e 0x322a274c4d709be 0x1e7a0e2c199038a) (w 0x35c5eb829f191a 0x10e24f80430ffa 0x31440fd8b6b1255 0x229a06bc5c50fee)) (q (w 0x139447d411d823a 0x153c289828d051e 0x190436889a5057a 0x47429588790d5a) (w 0x35c3ff8c8d0ffa 0x17140fd87f718a2 0x64c02187870ff2 0x142629982b881af)))) (q (q (q (w 0x1384552852918f5 0x20142a18c1d0ffa 0x10c43fa453381ae 0xe1c20f83150876) (w 0x241c5a78a331522 0x1b4c37b894b12aa 0x153c4018bfb0da2 0x14cc3ff852b12d2)) (q (w 0x30743fe84e10086 0x35e06b88050a86 0x150c55e8a110f99 0x17143fb8c5103f6) (w 0x171408e87f6883f 0x8e411a8c10823b 0x269463982bd0a26 0x1fe443c86ad0c82))) (q (q (w 0x47429580430f0e 0x1fdc628841f0ffe 0x1edc0c985c503f6 0x15ec6478bfa823b) (w 0x54c150441f8f9a 0x14a41d883c10a42 0x16e42cf84eb09da 0x218c20f859d0b6e)) (q (w 0x190c3228633120e 0x2dac3e682b90c82 0x150c3c387e1157a 0x14ce08e88050f6e) (w 0x153c0ab85811445 0x144c57285b7116e 0x191c4a58907127a 0x221c54186410c86)))))) (q (q (q (q (q (w 0x271a2abc52b0506 0x24f4519834f869e 0x1904323894b10f2 0x54c57c46338572) (w 0x2482328c94b0a26 0x76c48a46e98a56 0x1b2431682230e23 0x1ff426b810d0dd2)) (q (w 0x153c26f84e109da 0xa3c3b586510da2 0x18cc13d828d0522 0x1ffc29585570f9a) (w 0x1e1c3fc87e10a66 0x20143db81930086 0x35c08e8901023a 0x4762b2880281af))) (q (q (w 0x16bc118825f03b6 0x31cc15e810d0466 0x239c37086410332 0x10c3568a6b10f2) (w 0xd4c0fd8a110f9a 0x14840a9821f0fee 0x14ce2e2879f0a52 0x197412683f31435)) (q (w 0x17dc07e862f18ea 0xdc409c828d051e 0x154463982bd05fe 0x21e449e86410a9e) (w 0x1e1c3fc87e10d5a 0x1fdc1a981fb0b22 0x87c299862f8b8a 0x26438c87f48a67)))) (q (q (q (w 0x149c5d78315010a 0x3f2374c5c50fee 0x190c48388b7142a 0x22de323893d0366) (w 0x1f3447dc0250c49 0x149c5f98175116e 0x13a4086819902a6 0x191c49e8c5d0ffa)) (q (w 0x150c3c387f90fc2 0x1422274c8050f3e 0x21fc2748509843e 0x13a6299880510da) (w 0x16da45bc21f1189 0x24862a788c58b2a 0x201427486410a11 0x38c5c844e98a66))) (q (q (w 0x1f344dfc76b12d3 0x9ec1418a158522 0x14cc2e484e91447 0x2cba274c0d70a86) (w 0x323c40181e70dae 0x2d1c4c682dd0af6 0x317c3e6861b0ffa 0x190438185df057a)) (q (w 0x1edc2a188790b82 0x2fca299c7f703f6 0x135c07f810d1792 0x1714299461b8df6) (w 0x16bc58a811c8a67 0x137c27e854f0ba2 0x8840b487fd0c36 0x1b840e286e9022e))))) (q (q (q (q (w 0x17045358617124a 0x17140fd87b70086 0x1ffc3e685a70da2 0x173c30385430f3e) (w 0x169c3208c730472 0xa343db87870ff2 0xa443b58283051e 0x2b3208ec7ff0a66)) (q (w 0x16742d0855305fa 0x43c3fe861b09be 0x14840a98199022e 0x150c3c387e10a52) (w 0x191443187b70f3e 0x186a0e2c647127a 0x31742a787fd09be 0x150c323893d038a))) (q (q (w 0x9ec50a41c58f3e 0x186e15c88870a67 0x153a0e2c86d038a 0x186a36bc59d0b5e) (w 0x24042e481c50c82 0x1ffc274811d100a 0xd3a08ec0d70a86 0x14ac2db870b127a)) (q (w 0xa44328876a838b 0x31ac0e2834f84f6 0x21e45198ba90f9a 0x18bc40280431296) (w 0x18ca0e2c21f0a56 0xe8a274c52b118a 0x237c5a18ba703ee 0x19741d484450fea)))) (q (q (q (w 0x31ac2da843b0662 0xa3c07e87cd0ed6 0x13a414682830522 0x271c2a781b309d6) (w 0x20140e286d10e06 0x1e1c3fc87e10c5e 0x14ac06b879f0086 0x286a06bc21f023a)) (q (w 0x31d432e8a730766 0xa3c1b8837501fa 0x32244e38239046a 0x19043688c5f18e6) (w 0x169c0fd87f70f9a 0x1fe43f085c5098a 0x26fa0e2c52b0f0e 0x18ca262c27b0522))) (q (q (w 0x24042e485570a66 0x1fe43f081c5100a 0x4742a180430f0e 0x1206bc0d70f6e) (w 0x132a002c5cf0c06 0x4763fe84e1022e 0x16dc2ce83ad1439 0x241c4318661038b)) (q (w 0x8cc15c86430c8a 0x15940ed81e30462 0x4944018bfb0ac6 0x10c3c387e10952) (w 0x192c28445338506 0x2941a885530dba 0x14cc30dc7fd09c2 0x215c021828310f2)))))))) (q (q (q (q (q (q (w 0x14ce2d3880512aa 0x23941c381db1461 0x200c5fd85630aca 0x2252317c0430952) (w 0x132c2f9810d018a 0x1ff425684e103ee 0x215c02188790c5e 0x1f342d3880512aa)) (q (w 0x14ce3cf87ff0a66 0x18be4018bfb163d 0x294328c3510aa5 0x18bc25487fd09c2) (w 0x24044438647127a 0x21e40fd85c5100a 0x255442b80d70086 0x7142dc46e98f6e))) (q (q (w 0x190c322890710c6 0x77c138827b0572 0x2fec2b1856503b6 0x10c3c387e11006) (w 0x192c26282b8838b 0x2941a885530dba 0x71425487fd09c2 0x255442b804310f2)) (q (w 0x226c2e2880502da 0x1f3444d85c51202 0x14cc3db80d70dd2 0x7163ff80d70f3e) (w 0x19d42a983690599 0x106c1d68397143a 0x24f42db85b90a5e 0x1f843218647120e)))) (q (q (q (w 0x1424166c7870ff2 0x158c2b2805d03c6 0x2554021880317f6 0x21e40fd85c5100a) (w 0x24f432845098506 0x171440284e10c8e 0x12a430d453383f6 0x215c02182830a12)) (q (w 0x21e40fd85c5100a 0x106c1d689b68a13 0x7ae30e81ea8837 0x14c420d8661051a) (w 0x154455f84eb0a5e 0x190c483805d0aa6 0x191c49e864510c6 0x91412483c08c37))) (q (q (w 0x16742a783ab05fa 0xcc420d461d8b36 0x187427585450b6a 0x241c431893d0c36) (w 0x17432186450c8e 0x171463388048837 0x13140fd461b83f6 0x106c30d82b8898b)) (q (w 0x200c5fd85630aca 0x10c3c387f90fc2 0x7ec2e28805043e 0xae220dc7cd098a) (w 0x43412f85330466 0x1ff427080a50996 0x1f34262841b0952 0x7ec2e288050a12))))) (q (q (q (q (w 0x255442b804310f2 0x131416682b88837 0x15943e6805d03be 0x200c5fd862f0ac6) (w 0x7ec2e288050086 0xb34254811c859b 0x7ec2e288051202 0x255442b804310f2)) (q (w 0x71406b841b0f6e 0xbe418e411d8ffe 0x11042278a39038b 0x1fe43f0848d0916) (w 0x9ec48a42cd8cca 0x1f3220dc1f7057a 0x1f842ab8633069e 0x14ac02187870ff2))) (q (q (w 0x201463c85a7100a 0x22aa08ec11d0b4e 0x47432088870b8a 0xcc08a819c869f) (w 0x16c07e80c70ba6 0x162c2b48155010a 0x185c14181e7165e 0x142653586e10b82)) (q (w 0x674299c03315b5 0x200c25487fd022e 0x8e42e086170a12 0xd4c3cf876b046a) (w 0x7ec3fb8c5101a6 0x229c44380c9069e 0x10c3c387f90fc2 0xd3e08e864101ae)))) (q (q (q (w 0x1fda284c3ab127d 0x28722abc7ff18c2 0x167c14684c50a12 0x10c3c387e10572) (w 0x9ec22286608a13 0x198c31e82750fea 0x12a440183a302e2 0x14241228a1d0752)) (q (w 0x1f842a885530a52 0x1bcc36886410f0e 0xd3c3e6811d0e06 0x12a44028bfb1006) (w 0x10ec53943a981ae 0x3242a283e1093a 0xafc2ce859f098a 0xd842e288050572))) (q (q (w 0x20145fd83a918f2 0x35c25485570b8a 0x1f3408e86f30c82 0x122a1d4c7ff069e) (w 0xaf41b585510b66 0x17140fd87f718be 0x201463c82b8898b 0x1b443208693098a)) (q (w 0xacc36b4509823a 0x201427086f30a12 0x190434986d1098a 0x2402284c7fd023a) (w 0x131428482bf0836 0xd3c3e683a9095a 0x1b44349864101ae 0x13a206bc7ff023a)))))) (q (q (q (q (w 0x1724295854f1446 0x1c0c36885430086 0x35c3828805023a 0xdac0e2888281af) (w 0x112c31a86590cca 0x234c3258441089e 0xa0c18785c11186 0x31440fd87f90fc2)) (q (w 0x6dc3cf85c50fee 0x5b4640411d81ae 0x6b408e87cd038b 0x70c39681b70f3e) (w 0x223208ec7ff01ae 0x18bc36f89550a8e 0x200c02187b71202 0x246a1a7c80517f6))) (q (q (w 0xea6078880510fe 0xd3c60e87fd09c2 0x6dc3cf81ad17f6 0x201406b81c30e5a) (w 0x131614185430b92 0x214274c03f018d 0x8922abc0c90a13 0x16742bd857303b6)) (q (w 0x2aea30dc86311aa 0x155c2db82670a52 0x18dc38482bb083e 0xa0c3cf861b0c8a) (w 0x22c230dc7b70f9a 0x15cc31b81db11aa 0x1f34141857b083e 0x18b4113441f8f6e)))) (q (q (w 0x107c2db870f0c3b 0x137c2a384d7021a 0x30743db89010c36 0x70c39681b70f3e) (w 0xa0c2a1880501ae 0x132a30dc7cd098a 0x2224004c0a50012 0x1824301815d0c72)) (w 0x15cc2fc85cf03b6 0x18be270857b0b06 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1787965338231652358),(2,3367551376800435427685103380448792050972033058),(4,59488916139414104402402838212096933928),(5,1490998),(6,599230684468377668925912498208),(33,14362107990),(34,95663820357678),(42,1657386792460812385),(43,36573585135081778856820761),(47,2028404386284037923462673126932486),(49,136355885326525),(50,1116992769656299574),(51,65288783476248604570755208),(58,212523165492200682788326650029407069528578917757329434),(59,1026924631440031901),(65,8412728729038447386839),(67,1094498417932353582),(82,13208413754460270772294),(84,12765628835850359627802),(85,1441218405373222944),(93,120960976576539),(95,24763940926),(101,136354072559711),(107,963832448436125744),(118,7708172398799740258523926007078941),(119,1089992070801309908),(120,557137701703812629968718577721),(126,14905419600110310195234),(136,1080993118353195051),(141,702640713217220636),(142,9187442381157135204414),(151,1058470169796796586),(159,14429921343),(173,1342104577880981547),(174,777516413555760094553181634604),(175,1342130966965354539),(176,842269349196808334),(191,14020966698481713848352),(217,13577348635934796931113),(226,1058448728581857425),(234,131953275027600),(235,267427390867306544109615136794),(236,1121493625538412688),(240,1445717609974202416),(245,2028384577732141402395546015252498),(246,282280554095039643588122443794),(247,2312442300355490579888528234397714),(253,1835103),(254,8929061902373466046630),(259,29319919509891470709751837),(263,126034796609696959604080660),(264,102816753819818),(269,66498742218954119836795020),(297,9003105606939157643476),(301,136351858401432),(303,1094477526137757862),(308,3468267141473241481242),(310,1121521666105204940),(336,1414162722278776874),(337,1072111691360620170398830813226),(341,3468402267056396288026),(342,73450729886136926427529384),(358,67797768020219822591213440273310416928),(372,12322888963682014994439),(374,262473513392659557448776220706),(377,1035946675981140168),(387,1094503917571219657),(388,8966167083895043580058),(389,1094495120404390089),(391,28454928443),(398,827043686533885362014318592070),(401,9187573052624927908041),(405,9150679559528564572223),(410,3579091737047298605085),(414,129207784546474),(420,131957301543053),(423,614091407393661482223083675697),(425,963823652343037985),(427,824257149912080554),(445,1089990971021205705),(447,1085492869623087313),(454,8929264583050610270409),(458,4280068013498871275549),(459,12470404365078758055954),(466,16617317571325240029249762260622311458),(468,22655896023842471155157530054956121181244751527996),(474,3793191915570621799613904097320974),(477,119861331804371),(479,133605831123122),(480,279807395206457740615961870370),(482,1094503917571219669),(485,299616552525281457371286798416),(487,202317723664461),(513,1950092727270244381),(518,12322934004627232448586),(520,1657386792460812368),(521,1026942225773822109),(522,1117015867454570701),(525,96723031529063896611946528),(527,2709867251744371543268402233729735520825098278),(528,6863017558368784269427),(534,121506236194840),(535,1013422079767593006),(556,12618523257621661278278),(561,15772385499),(565,123160135155868),(566,3023201),(576,1080993118353596618),(577,7708187195749282681807231766986832),(593,194620672491619),(594,194621209362531),(595,194621209395299),(597,15705358563),(598,16242229475),(599,16242262243),(610,5030636815717359183705198662500411),(622,127008761364646),(628,96218006110353),(631,13282160193960348811304),(632,13282196222757367775272),(633,13282196226605859799080),(634,596757223126835800629131583520),(640,2271877479334687806636249575604240),(641,1067464173972308110),(642,1117024664621220008),(644,96218006036507),(665,10738704399),(666,14610325769466728251436),(669,14429831231),(670,4464630029828544200733),(671,131957302050988),(672,131957301805228),(682,129207784317098),(683,96216998486043),(687,14020043460559512240179),(693,517282369294109227816516188389196643663906),(706,13724918087124272185396),(709,423371354281492506),(710,8855495625552529277082),(711,1117026313418735794),(721,1121530463204868153),(723,27718000702),(724,1121529911972421813),(734,36271648796553706417479720),(736,28991799358),(741,1751936541212688390),(742,4169446096401391386672),(743,14315123789751604543522),(744,963869287847886934),(745,1823994135250616326),(746,14315123789751940145186),(747,15089887040847405711394),(748,3579091739247529934880),(749,1026944424931295389),(750,2810167),(751,3547451),(752,4908912629093553817875230354702368),(754,2028448957264014187371642338213922),(756,1441184319908610073),(757,3547417),(759,3350811),(760,3514653),(761,1058448728716075162),(763,14499591230488700059682),(764,14647165183078376472610),(765,14794739135668052885538),(766,14056855885013754511392),(767,3187043),(768,1116992766971658265),(769,3186983),(770,133606502392039),(771,3186987),(774,3350827),(775,2213825487468602064910),(777,3468267135425726169102),(778,232756908632441156741873614862),(779,3547439),(780,1121523865060548665),(781,5030619483347883368806854886604862),(782,1950092727270432806),(783,14315123807345938333762),(784,3252585),(785,1585320400987529296),(786,8855495625550381531290),(787,2548015),(789,3449175),(790,3547447),(791,12204071240114288095208210956965909345000721882377912200790050),(792,3350841),(797,1906774311216278323433512003518490),(799,11585037213481465929757),(805,3547457),(806,8412701696994047139994),(807,12617998369),(809,454634856505791657618867499522093308493890),(810,3318091),(811,36574286084318489246695449),(812,15052993570294320398402),(813,11806353090426855424025),(814,14942313105852063088706),(815,15237474527328661594194),(816,1711434386572542012),(817,133056746512539),(819,11806425144171730042905),(820,2271899778577775247328590166507564),(822,119858445148206),(823,3514703),(825,3187027),(828,2271889873848535090615370251567138),(830,299616551934922590019721297952),(832,15089945614031377539106),(834,34156102430733996644778044),(835,12987232960764153921616),(836,1950092727538876448),(838,3514715),(839,1044962122311065775),(840,284754017687187866719888007194),(845,282280554205729115229634494482),(846,4464575989931819327568),(848,133605831188693),(849,122408203798455938494070850),(852,29319919527920164951179296),(854,28454928446),(855,463922444571959358),(858,127005875372207),(860,208914994790459),(863,2974017),(864,3416427),(866,264948790558054204299589271594),(869,117655865049145),(870,120960977207450),(871,297140974714950986839901093940),(875,931042135182631542382517485616),(876,1026942225639629000),(877,3579091739248066953278),(880,3416435),(881,3449203),(886,127006881923177),(888,12483764403),(890,120960977207453),(891,36574286196933771651694654),(892,11806195462790361382941),(893,8560329705972183711912),(895,23287545918),(896,481935743771099198),(899,4237642502641024136902981601790237691821367330),(904,12617998387),(905,15772016806),(906,63140763971218915807341201539184787522),(907,8486515702034347999432),(908,1558298803491651610),(909,1121529911972389045),(910,2454431560583041301546289728946210),(959,1094503916765667511),(972,14905419600110645796898),(973,13624410254),(1061,1094495120471548102),(1062,95667176218673),(1063,1504264404458881094),(1064,196819561537603),(1065,196819561537571),(1066,14698151951),(1067,3383655),(1068,1040432130981970062),(1069,9150621011627119288416),(1070,9150621011629736509529),(1071,1657452763561164848),(1072,102816283074587),(1073,3449209),(1074,36574286196933771651383344),(1075,3088753),(1076,11806425166162566578193),(1077,1094503917638443206),(1078,3383599),(1079,12215238719),(1080,284755528955165385041084342304),(1081,1085495067505197165),(1082,299616551934922587820161171488),(1083,13872496542763753201752),(1084,27716730942),(1085,2434149150677748454006948261855266),(1086,1441185969578901536),(1087,15772434541),(1088,133606435250285),(1089,3579091737048506679328),(1090,14698561738),(1091,175925820325936),(1092,3481959),(1093,1842027227269890082),(1095,614091710584585833374241325254),(1096,1026942225236975816),(1097,4169432587251776462865),(1098,1058448728514674830),(1099,91277699689437103546294314),(1100,103366643630123),(1102,1094478076094898346),(1103,11806425148020624842784),(1104,8855419025868775497821),(1105,28723363902),(1106,1080949679992578107),(1107,175925820260384),(1108,12483739711),(1110,12483674175),(1111,111225640025567413313937456),(1112,1396182408629731366),(1113,614054529363309102598229131288),(1114,3579064714900986708000),(1115,12282175574),(1116,1121523315976364201),(1117,7707595453156432784947952178569248),(1118,1441184319505956881),(1119,18740564079055466381180954),(1120,35062427860563494133268512),(1123,119858981978175),(1124,102266259095598),(1125,1441184870067208224),(1126,3514721),(1127,2892097),(1128,240188780772685948737670217760),(1129,3481935),(1130,3449143),(1131,3121473),(1132,3383643),(1133,579403092211662173717448310816),(1134,3416379),(1135,86322065391674),(1136,3121499),(1137,28186492990),(1138,14631485535),(1139,3481903),(1140,18740564029514220541575182),(1141,1504264404458881038),(1142,423372453793169456),(1143,3383607),(1144,36574286084318489246892064),(1145,3505129099475332366361),(1146,74959009054180370175803424),(1147,3383639),(1148,3088727),(1149,8855495625551455412394),(1150,3247018815225808371782),(1151,96768768712846),(1152,1117010367546572857),(1153,1094503917571096746),(1154,2892119),(1155,3416445),(1156,8929210537655118815386),(1157,1117015865104793657),(1158,436899197540089888),(1159,11745362074),(1160,133606032556210),(1161,16309330098),(1162,12617998514),(1163,2892079),(1164,12986944728738600058897),(1165,4464634542775094181944),(1166,1062978718233223343),(1167,1094504467595583658),(1168,940945655496914586780666634288),(1169,3383631),(1170,3416411),(1171,3394610784962907553862),(1172,8929260079443331440723),(1173,423372453860212768),(1174,423372453054775325),(1175,1035930179346415677),(1176,95667981099054),(1177,13208413754460270542886),(1178,8634085096041432768608),(1179,16309330130),(1180,102816149790862),(1181,247615514129579597174357114886),(1182,3481969),(1183,4280162592940142247998),(1184,9150548926544216793134),(1185,123159933321309),(1186,129206173802669),(1187,131957301846188),(1188,133055739773139),(1189,3383659),(1190,21542715454),(1191,11806195461140489961489),(1192,120410080493651),(1193,8486511180284925698087),(1194,3383667),(1195,1715905546915610656),(1196,3121515),(1197,8412701704141611303112),(1198,127006881423459),(1199,103366643761203),(1200,103366642786347),(1201,1855549573910167608),(1202,102816753819802),(1203,1089990964712218714),(1204,123707676123293),(1205,247613398103517356855681761286),(1206,3652689537967054798854),(1207,1693481561117065272),(1208,4243179011357081313305),(1209,6369414459848860486064506218577946),(1210,1670901989993283640),(1211,91277847263391892178780174),(1212,1117021357562339383),(1213,1666398390298755122),(1214,1008927826727501980),(1215,136349642858551),(1216,9150422825756194070571),(1217,4169446097500903030832),(1218,1711431637659377724),(1219,13651113095330943262770),(1220,12322888963682485272590),(1221,120960977617083),(1223,13208332681418425950255),(1224,1657386792259026961),(1225,1008885488952279121),(1226,15772434587),(1227,15772434575),(1228,11806461176817576706080),(1229,13872496541113814548536),(1230,120960977551547),(1231,13651108582383788974135),(1232,34154442048103884620300313),(1233,123155772080189),(1234,3481963),(1235,102815746965555),(1236,106696226868557072286023736),(1237,96218677321870),(1238,94904919870141509616984090),(1239,3468267142023601340458),(1240,1080987065535823905),(1241,1058469622188712090),(1242,767575416430541658444316205106),(1244,1491007),(1245,131953073455153),(1246,131951059410991),(1248,1711429987989159996),(1249,12618090917005437370455),(1250,1094495120404332698),(1251,1657386792460615728),(1252,3449191),(1253,1008923974476701785),(1254,11812593824),(1255,106389936675054051826204704),(1256,120410617782426),(1257,1080963428250878096),(1258,1026944424662982860),(1259,34758904980434145750999072),(1260,1026944424931451080),(1261,1711427238203187229),(1262,13872496542762007986201),(1263,123709890445454),(1264,1008926170479853643),(1265,833265998702682264),(1266,14020070482157679116345),(1267,1914089222441615402),(1268,15369715807),(1269,1540287703718494295),(1270,10738679953),(1271,119858982019126),(1272,119856968753176),(1273,1042418959786412277014991396902),(1274,15369683039),(1275,1094477526070542490),(1276,423372453860278304),(1277,117657408626704),(1278,34155991687202664580775968),(1279,131955757547615),(1280,93700237306117571855441970),(1281,123705394077838),(1282,15100756113),(1283,134702859387036),(1284,12986944728738331623453),(1285,14564376775),(1286,74962256293719262833090758),(1287,8966198612941531087050),(1288,51681006321696),(1289,1080957378722119729),(1291,4464634535077439062072),(1292,4464630031477811691576),(1293,3579091739248066805792),(1294,299615645683329272013247643682),(1295,120960977576090),(1296,436899197137535038),(1298,127007620407462),(1299,36574286196931022201487422),(1300,14765744338),(1301,1441185969377378333),(1302,120409141239986),(1303,123709353738286),(1305,1630365194696540234),(1306,103366643826845),(1307,1062978719843696715),(1308,15052993577442286829634),(1309,1026944424662892697),(1310,34760233299147434503102514),(1311,3948044635120968810538),(1312,134702725243050),(1313,9150368735829206351897),(1314,1693419987324829721),(1315,851283146058317978),(1316,1657391190910009385),(1317,29319808829427028653899808),(1318,1099011914909311159),(1319,1085496717980573866),(1320,14698561741),(1321,13577312604388663763017),(1322,1657386792527863856),(1323,120407261945998),(1324,32644576194296693221752861),(1325,1585329197751697440),(1326,8486331036855090659496),(1327,1657386792527921249),(1328,102816485294234),(1329,1094503914618151066),(1330,1085494518957400233),(1331,12987052816779058946080),(1332,3579091738698310991904),(1333,27918057534),(1334,3579091737047298474013),(1335,4280058990355221512224),(1336,25569247294),(1337,522476936711864382),(1338,1121529913046130869),(1339,4169446102999400841278),(1340,226507180834876),(1341,10335928353),(1342,423372453591834674),(1343,109416789780668749611425866),(1344,12323339334091656667223),(1345,3984911084076289949744),(1346,1914091971287842864),(1347,810743601982406719),(1348,4464535438291236159520),(1349,136900875386926),(1350,3514711),(1351,3579091739248066805785),(1352,14020070494803673833564),(1353,129207784669403),(1354,1058469622188753101),(1355,36574175471422334782791712),(1356,4169446102999602266200),(1357,601692659760069931654302892058),(1358,1044962122311319752),(1359,35062427833525951571165213),(1360,1950092727203282982),(1361,3468267142023601274906),(1362,15839617250),(1363,73450582312183786861117594),(1364,1094504467595583690),(1365,66498742421617752537251992),(1366,508960090381549630),(1367,1657386792527462417),(1368,1040450275608510665),(1369,145657470096019569166547312004427082432546),(1370,1117026313418997970),(1371,8377170021389043374716794778116170),(1372,12766097270135124099163),(1374,1080993118353318063),(1377,1540294300586934359),(1378,7018540732099647383240000716537930),(1379,1094478076094898330),(1380,1630397080600928354),(1381,8966203116541158547657),(1382,299616854756740847033538379810),(1383,819754099772031030),(1384,7895990143215137570841),(1385,74962366992199753001500882),(1386,9150688574425945243852),(1387,129207382007962),(1388,262473513614047507931055063074),(1389,10738704526),(1390,10738704529),(1391,1666398390298886226),(1392,916177787583101432530488442964),(1393,1085496717980950733),(1394,1630361895557636173),(1395,132502896590993),(1396,133605428519127),(1397,806196014507032631),(1398,282280555164959807612756787240),(1399,127008761258150),(1400,133053592027315),(1401,8929066404873313271962),(1402,1089973926376063130),(1403,111613048217754),(1404,103366643761309),(1405,129205234262173),(1406,1855517135095595040),(1407,129205167079578),(1408,1441218408795824169),(1409,522469239996006460),(1410,6490987631989799450515782670712881),(1411,1085463728604979342),(1412,123705595478158),(1413,8892389100502855794830),(1414,103366643802266),(1415,123707608768654),(1416,1630361895557619754),(1417,1544801199621603384),(1418,1121529913046163637),(1420,1630362445917298730),(1421,8265118744350733107257),(1422,96218677100583),(1424,15975159617400802197518),(1425,1008889885857620023),(1426,842273747042099354),(1427,8523413693780588937390),(1428,103915862720668),(1429,103915862761628),(1430,4243165518152533098566),(1431,51681006338090),(1432,3505133605823738855456),(1433,1094498968359354550),(1434,96218408771726),(1435,1711431637256339501),(1436,14698152078),(1437,131957301944492),(1438,8966135553749580988598),(1439,1089973926376104090),(1440,4169446089802912104465),(1442,247724370334842905),(1443,1040455772025569454),(1444,981868288160776225),(1445,11806425166162566520849),(1446,8523422700980582056135),(1447,13651113095330943262802),(1448,129206173646957),(1449,1878064824006098994),(1450,3468267135425726201894),(1451,11437499272096421175334),(1452,120409074057386),(1453,96768768688283),(1454,12617998506),(1455,846779546095444138),(1456,36574286196933221828493368),(1457,132502896615590),(1458,8634098664021563957402),(1459,1094503917571063974),(1460,1094503917638443174),(1462,8375664084311025746090),(1463,121510666354899),(1464,1253439),(1465,9150287705671201398812),(1466,9150566928848098377817),(1467,8264979100320718872634),(1468,1860038328519835662),(1469,299616854350871959857212489762),(1471,1504261105521393734),(1472,14429929535),(1473,120409141239978),(1474,12986944728738331623441),(1475,1860050425496617010),(1476,119857237205085),(1477,1089999760805240938),(1478,1089950282781990928),(1479,299616551934913580619765579808),(1480,12617998496),(1481,3800466176732372926481),(1482,29319845722928921511976992),(1483,1094495120403939471),(1484,819754099772031039),(1485,100066027626524),(1486,133053121708095),(1487,121510666248348),(1488,1026944424327389329),(1489,13577348635934797389872),(1490,2434178864865948503441732438204450),(1491,990912328639144093),(1493,1121523315976249510),(1494,12359597778953730048014),(1496,2039903),(1497,8892398125847945208020),(1498,436900844592824345),(1499,3468267141473107181597),(1500,9150593984535890436142),(1501,9150422813659485626426),(1502,12322888965331752443921),(1503,1117015863091470423),(1504,4280058990354952880157),(1505,1612345848116207654),(1506,131955691233424),(1507,1117015867252736089),(1509,8634085116382599127127),(1510,8929233021562488823895),(1511,11812593830),(1512,128104850071694),(1513,12550799535),(1514,103372086837130237231956055),(1515,117659958689855),(1516,1008921775722152029),(1517,1080963972637270070),(1518,120410617364573),(1519,8966176093294126874824),(1520,4169446099150975762464),(1521,11812593819),(1522,9150666051479267508390),(1523,36574175471422336863297592),(1524,4169428084752198066208),(1525,11745362077),(1526,8043428987816261165072),(1527,13208413754460270682150),(1528,127558852329543),(1530,9150675058121249792105),(1531,1116991675178483832),(1532,103371422700298190545748056),(1533,1089988765688963158),(1534,299616551934913566875400273945),(1535,9150679559526753444023),(1536,13651113095330339184727),(1537,8412728729038313152669),(1538,136355684065397),(1539,9150675030637351862389),(1540,124806650757288),(1541,8412557571359201657000),(1542,1089950282312196177),(1543,1090003059340124272),(1544,247606446115881703097323814946),(1545,13872496542763753201720),(1546,36574175471421785496813593),(1547,1058449279075877039),(1548,1099011914909573335),(1549,1932106369059225632),(1550,9150666051479267631279),(1551,1711429987989159965),(1552,68915671624569631903293594),(1553,842273747780321437),(1554,2292159898610742275262896285294626),(1555,102816283967549),(1556,12618117945200271351833),(1557,11437260581316103290899),(1558,1013397883330437201),(1559,1040432681274720431),(1560,120406858768467),(1561,4464630031478080127036),(1562,73448810996860160622166042),(1563,1612345298024849446),(1564,511804786775567017320404041085301027045410),(1565,11437499273745889951799),(1566,1121521114201645228),(1567,1974367),(1568,133605361377451),(1569,96768768655403),(1570,96768767647783),(1571,14832771167),(1572,554653358258817627955743113248),(1573,1008905284121591904),(1574,1035926881885814886),(1575,9150620988537844391975),(1576,963866534034980897),(1577,11806425148020893278240),(1578,122105824769582096451960866),(1579,827014676889007141744320053262),(1580,1099011913835569335),(1581,4169446097499694956561),(1583,963873131104747553),(1585,1117015867252990041),(1586,9150679564477173031095),(1590,8670933581732514545725),(1591,117659421818943),(1592,1711431634102132781),(1593,11806880024777531523120),(1594,14942313113000029519938),(1595,11806461196059500052505),(1601,96768768483371),(1602,94907170881871989520687154),(1603,11812593703),(1605,6126025544605040431963892701560870),(1606,1040455773099319471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea2004c4e10011 0x1e1c3fc821f0c5e 0x7040de81ad0086 0x70c39681b70f3e) (w 0xa0c2a185c901ae 0x201427087ff098a 0x321c20f43a9823a 0xaec2ab8266883f)) (q (w 0x148432585df02a6 0x246c2ce85290dfa 0x13841d48901083e 0x150c262861b0ffa) (w 0x1cb40db879f035a 0x20143ff80d70386 0xea63e68283023a 0x49420fc03f0351))) (q (q (w 0x7b402c8972898b 0x2435985df190a 0x17e42e786090c06 0x70c396879f035a) (w 0x70408e88050506 0x10c06b81bd036e 0x99a004c7f90f0e 0x132c2ab810d1886)) (q (w 0x192c2ef88570576 0x160c2ce86fd0de6 0x1e7c0d680430012 0x35c0e1872d036e) (w 0x47440284e10506 0x1ff4256855b01e2 0x1e7c0d6821f098a 0x35c0e1872d036e)))) (q (q (q (w 0x4742a185c9100a 0x1532004c3a90f9a 0x2b342b586590662 0x160c2c082f90d02) (w 0x218c052859d0b42 0x24f4444864b120e 0xc3c2e08a6b11c6 0x3c627082830382)) (q (w 0xd4417c8acd0a99 0x218c49e80a51336 0x1904322864710ae 0x138402187870fc2) (w 0x10c17080a483db 0x1acc2ef897286a3 0x17e43048acd06a2 0xaec2ab81bd0b06))) (q (q (w 0x3c414181c103da 0x1e1c021811d100a 0x70c39687e10ff2 0xd4606b81b70f3e) (w 0x10c265810d083d 0x30b44cd441f89c2 0x1b4437985bb0a9a 0x107c3558857120e)) (q (w 0x7b415d80c906a2 0x6dc3cf81c1035a 0x150c2e481c30e5a 0x1ff407884e10506) (w 0xea43ff834f0952 0x20143e680091202 0x1e1c02180d7023a 0x107a078c7e10ff2))))) (q (q (q (q (w 0x3c42ce86f310ae 0xd3c25487fd09c2 0x1f341d480091202 0x1cb40db879f035a) (w 0x20143ff80d70386 0x1e7c0d681c5023a 0x35c0e1872d036e 0x5bc0d340098ffe)) (q (w 0xa341418c1081e3 0x19044d28b050a26 0x7ec29585a70d5a 0x10c3c387f90b8a) (w 0x2406b81c1036e 0x26946418512823b 0x1e7c0d68043061e 0x35c0e1872d036e))) (q (q (w 0x280a0e2c0090a56 0x69c0a981d7010a 0xa0c2e481c5007e 0x6b42a180430a56) (w 0x70c39681b70f3e 0x26004811d01ae 0x6b408ec03f1271 0x70c39681b70f3e)) (q (w 0x2600487cd01ae 0x144a06bc03d11fd 0x30fc2e041c5934a 0x75e32580091002) (w 0x2844476823d06a5 0x20142e387f7187e 0x7b600488010b86 0x924147805d03d5)))) (q (q (q (w 0x31cc15e80ab0aca 0x29ac54486410dc2 0x1e1c3fc893f10f2 0x1f3202ecc3f0086) (w 0x106c3db41eb83da 0x30fc43c8a890c82 0x7ac62f85c3100a 0x2440085c70fee)) (q (w 0x317c12e805c83db 0x200c2e387f703d6 0x170c40281ed17f6 0x21ca02ec0091002) (w 0x165444185b706c2 0x43426584df0b32 0x240435a87fd179e 0x190438188890576))) (q (q (w 0x30fc02188790d5a 0x1740d685c3100a 0x1fdc62887cd0506 0x7ae00488010b8e) (w 0x21e438189e51435 0xaec53385d71472 0x7b643c86930156 0x3240698add0ed5)) (q (w 0x75c0f685c70fee 0x30fc3c387f90fc2 0x170c40285c70fee 0x6bc0d887cd0506) (w 0x7ac3cf81b50e5a 0x75e004880100ba 0x75c02e81ad17a5 0x21e432081ec83d7)))))) (q (q (q (q (q (w 0x1e1c3fc87e103db 0x317c2e18805187e 0x6c42e387f703ae 0x1740f5879f035e) (w 0x286a0f5c0091002 0xd8c63a865d07e2 0x1a4c46982cd14ce 0x30fc3f088790d5a)) (q (w 0x75c62f85c3100a 0x175c3cc85c70fee 0x1ffc636879f0362 0xa3c3fc805d035a) (w 0x20040f5828d0f0e 0x25bc27a42cd8012 0x30fc43c86f30b5e 0x76c0ca8222869f))) (q (q (w 0x2274138879f0f6e 0xd3c289815316be 0x1704356862d134a 0x7ac13d82b1059a) (w 0x170c4028c3f0086 0x75c62f805d035a 0x2440085c70fee 0x167409b80fc859b)) (q (w 0xfdc3798a7318ea 0xac450b8879069e 0x2fec0f5828d051e 0x6b40eb8c5f059a) (w 0x1e1c3fc87e100ba 0x20142e387f7187e 0x2600488010b86 0x1f340fb809b0be5)))) (q (q (q (w 0xa7c3cf8bd70536 0x494389405d8012 0xa7c3cf8bd703af 0x12b409741eb8012) (w 0x1f340b6805d03d6 0x2414f879f0536 0x96c0b58b6c80bb 0x49412f806b025f)) (q (w 0xa6c3e6832b0956 0x2414f879f17ae 0x2334631848883d7 0x11fc2df86610e1a) (w 0x30840e5835684b7 0x269428b815304f2 0xe1c18a85630dca 0x1dac04c8ba7086a))) (q (q (w 0x10ec22084530fea 0x7ac4018bfb04b6 0x10c3fd85c3100a 0x1ffc14f879f17ae) (w 0xa6c3e68c5f00ba 0x2f843ff425b8012 0xa6c3e68c5f00ba 0xb3612d88010012)) (q (w 0x7dc195c16b04f1 0xa7c3cf8bd706a3 0x1f3422087f50132 0x114c3b580090536) (w 0x15a40ed832a86a7 0x1b0c1a986e31006 0x10d41c383151466 0x1fd43b58099174e))))) (q (q (q (q (w 0xb3421d844108a6 0x1f34021825b1002 0x2414f879f0536 0x2d82021c05d0ffe) (w 0x2fec60e87fd0d96 0x200440281eb095e 0x10c3fb85c70b8a 0x2f5c3cf805d0ffe)) (q (w 0x2c32021c009053e 0xa443b5805d8122 0x9ec004829b0f9a 0x260048c6f0086) (w 0x2eaa021c36b1105 0x17e429a41eb8242 0x14ac0e2830e84b7 0xd4e0d68886859b))) (q (q (w 0xe821abc1c31321 0x109a1d4c579077e 0x3f220dc5bb0a1a 0x434458441f98ea) (w 0x13161b88c24884f 0x192227ac29b1359 0x6dc50845359836 0x133c17d84f28aaf)) (q (w 0x6dc44344f38996 0x169e1fb84868b33 0x17ce14d8159135d 0x662301c6410571) (w 0x12a426e460982aa 0x18be63a87988c37 0x6360c2818d0a45 0x99c13180590d35)))) (q (q (q (w 0x85c11840598536 0xa6c43c42138426 0x18ce2be877a842f 0x205231ac23d0ec9) (w 0x6d44cc46378882 0x9e40c382988c73 0xccc2dd463d84e6 0x194611a87990cba)) (q (w 0x19d616182c707ad 0x16e234dc1bf057d 0xb944c746cb8882 0xf9c1b388b48dbf) (w 0xfa439f42df85be 0x1ba648c84890dcb 0x114c3be811b139d 0xdac39d46e98dd2))) (q (q (w 0x13f426d46fd86da 0x1c360d6892a8e0b 0x69a3dbc4411605 0x18043a347fb838e) (w 0x4345f8460192fe 0x226e14f8744911b 0x184a455c1b71255 0x7440854613822e)) (q (w 0x24dc41841cf839e 0x6d401b860e83a3 0x1cfc11e87268c1f 0xaf415d81b51187) (w 0x23b60db8a54918b 0x1e8a47fc3250a45 0x270c3d44901853e 0x296a48cc7a10f5e))))))) (q (q (q (q (q (q (w 0x1cba236c8ed08da 0xa443bc491b8882 0x296c467889e9273 0x25ce32e879892df) (w 0x2636228844d0cb1 0xb1c3f187010fd9 0x45c5d68988935b 0x26de0ed858a935f)) (q (w 0xf520fec12303f9 0x12d42cd49bf85ee 0x54c61349c38972 0xaec44f8938939f) (w 0x28560f8827893cb 0x42a511c88b1471 0x26044214215842a 0x28c617f86ce9303))) (q (q (w 0x162a52ac1b71511 0x17b40464abb83ce 0x17b602d80038006 0x2afe06980db0e41) (w 0x292560cbbd1079 0xd9c2d34b0385ca 0x25864b088b08b4f 0x1682582c1171785)) (q (w 0x1df258bc23d07d2 0x8f45fb46358c6a 0xa7c4744acf959e 0xf9c1b3888291d3) (w 0x79c1c78568963f 0x2d7e0698bb69687 0x20243c487e30bc9 0x20ac3f785e496c3)))) (q (q (q (w 0x5040944b6b8f26 0x2df6220880e96db 0x174a5d4c18f0a41 0x10ec21b4bab8116) (w 0x2eb60ed8228886f 0x42a1c5c38b12d5 0x304c3ef4185830a 0x210a4b5c7d70fb6)) (q (w 0x20525d7c7df02b2 0x1f7c421877d0c7e 0x2ef61c387008c7f 0x2f0e3ed8159107d) (w 0x1d6a0a8c10d02a1 0x202c0854bc981b2 0x2f861fd87de97af 0xdb439f83fb0e3d))) (q (q (w 0x46a5f8c4890916 0x42a5f6c36d17da 0x2f843a44bf38e6a 0x2fee229877c97c3) (w 0x1d5a612c44117e1 0xdc3974c2787d6 0x1d6c0678778985b 0x1cfc5608804819f)) (q (w 0x2f41e480689583 0x12a463240b7816e 0x246c5ba8b848793 0x21125c2cbf1184a) (w 0xdb439e4bf186d6 0x7f608081fc984b 0x2de2621c4bd09a9 0x149a5bcc69306da))))) (q (q (q (q (w 0x21e44b14c5182e2 0x1f3a62ec4e112c7 0x2fc4c84b7796ee 0x303c4c340bf8372) (w 0x2e2a4c3c845107e 0x15f44c249918a56 0x261641c883b106e 0x29ca5c5c379138d)) (q (w 0x1dcc0854c5f8a56 0x46e229811a98c3 0x31963ad83eb1001 0x1ffa633c9c11021) (w 0xfac3e64bcb9796 0xfac3b54c698e92 0xd1410d4c6b8e82 0x2ce2636c54105aa))) (q (q (w 0xec3cd4c6f8076 0x31ce62487de8f37 0x1cfa63cc29b1219 0x6441a44c7b806e) (w 0xc2625e83088323 0x99206bc1c701ad 0xa6c13341c78536 0x98e14d826284cb)) (q (w 0x2b72133c47d1311 0x7c4553434981c2 0x299e23b8a669313 0x292a4a7c29f129d) (w 0x12d443d4a4b8536 0x2a9e07b8c1090f7 0x2dea334c4b70cd1 0xa6c31d4add81f6)))) (q (q (q (w 0x2dee14d82b88c77 0x18e212dc4b704b5 0xa943094639853e 0x29561528a548c27) (w 0x2682134c29b04d1 0x11e462b49a1854a 0x2a2614e8a889823 0x2a8a02fc0f900bd)) (q (w 0x11cc4384aa38536 0x3b614d80ec90e3 0x2eda46dc29b11b5 0x11d43744bb78536) (w 0x1ba6254857088eb 0x227a61dc29b1875 0x11dc2d3489f853e 0x2a623d80a888ef))) (q (q (w 0x2a0a2d3c4b915b9 0x11e451e4a838506 0x11ce23987b688f3 0x81a3dbc29f12dd) (w 0xa944d7420781a6 0x26be010890892df 0x261e42389871071 0x1b6a0c4c1890215)) (q (w 0x14ac40e46db8dfa 0x2b760ed81c6947b 0x9ba62bc4a108f1 0x2eec3e64c7d83b6) (w 0x1f3c22487669777 0x8c409e8a5c98ff 0x20844a18c3294bb 0xb944064c819046)))))) (q (q (q (q (q (w 0x321e1ea8ac3190b 0x20f463d836f04cd 0x19d43f04c7b8e7e 0x1f341f487d08ceb) (w 0x32261f7875a8f9b 0x323e3fe83ef0ead 0x2a9a4c2c2891309 0x16dc2ce8131040a)) (q (w 0x241c43184cb0a26 0x1b4c36a88571296 0x12842be854f0da2 0x1ebc3d584e10a56) (w 0x1eb43d287b10f52 0x1f5c4c287748da7 0xa8e0ac82a28f4b 0x1c1a4c2cb730edd))) (q (q (w 0xe7c21847078782 0x2ac655882da954f 0x2c0a5b9c6a11569 0xfa46254b038942) (w 0x207a5fbc5d117ee 0x3246423880107d2 0x2052649c7cd0fbd 0x1841074c958886)) (q (w 0x83e19284aa80c3 0x99a64bc03d01e1 0x6dc0cc426786d6 0x326e06c87489933) (w 0x262625589890b1d 0x31da64ec1f714c6 0x327e3ed875b0506 0x24aa650c29f0f59)))) (q (q (q (w 0x28e463a888b0f32 0x1fb41e04ca39436 0x17f43654ca58f22 0xa0c3ee45fd8882) (w 0x1b2e2cb857d0576 0x3ac01e802d00a1 0x329e23f85c8805b 0x32a6038847f18c5)) (q (w 0x10d41c3843b0d51 0x1ac3a046a98872 0x1a4a656c08f1957 0x197e21d84890cbe) (w 0x32be13c822f0355 0x284414184411175 0x22ee14d88790e06 0x1e7c24489051231))) (q (q (w 0x286a48cc47f1772 0x11fc48c829f18c6 0x2b9c03580f29233 0x24625dcc16b121e) (w 0x11fc5dc8c9d1712 0x2447b8bd49233 0x2f1c1a48b850d26 0x329c64e891900d6)) (q (w 0x25344a7491988fe 0x1c448c494d853e 0x253e2cb84729233 0x15564cb8555034d) (w 0x7dc13c816d1311 0x9242738ca29313 0x15f450c80ab0b36 0x21e432088e310c6))))) (q (q (q (q (w 0xe3c2208b94932f 0x1f7403880091926 0x24ea5dcc47f0536 0xf4c3ca82eb05ee) (w 0x2b0c41d8ac307aa 0x2a34431843f1386 0x228c4718a1b1106 0x2ee4038800907d2)) (q (w 0x92434d493b9232 0xfa4456890c8d37 0x9143cc4bb98012 0x24640388bb897ab) (w 0x2d8c0e5810a9773 0x15dc0f9822f0352 0x92c5fe83870af6 0x246498749172a))) (q (q (w 0x11fc038804100d6 0x1bc64945778faa 0x11042bb890d1892 0x31e25b1c4ab08fe) (w 0x1c40044b9587d2 0x2ee45b18b9517fb 0x24ee49d8919194e 0x2ff25b1c1b100b1)) (q (w 0x318e4868b9587d2 0x1f5c004836d0d39 0x11040b78ae70e52 0xa6c534469d80e2) (w 0x15560b7855494d3 0x2ee434e8b9514d1 0x1a7648c8ca71276 0x17f4153c2a7171d)))) (q (q (q (w 0xa6c3ee857d0882 0x190443e45fd921a 0x60438e493b90f2 0x2844055859b0b6e) (w 0x1904225857d0506 0xcc443c87030de6 0x1f8c14d88831436 0x204c3e7880d0f12)) (q (w 0x18ba534c00907d2 0x28440558c3307ee 0x21e43208283132e 0x26fc6514b8f8536) (w 0x220c50880ab0362 0x2a3443c864107d2 0x20243f1829b1146 0x13324dfc7cf0f12))) (q (q (w 0x1c745b08bb985ee 0x1cba658c7890fc6 0x43465881bb005a 0x1d3c0d68361179e) (w 0x2ac15d8c770492 0x27244a1844f0896 0x286c4418a110c82 0xa6c23f887911c6)) (q (w 0xfa44df88c90506 0xb63e7880d0012 0x6c402c81951961 0x2ac22582bb035e) (w 0x190440482831422 0x177c47189c910f2 0x286c44183310b82 0x20342ad821f0536)))))))) (q (q (q (q (q (q (q (w 0x165c63a85b8937f 0x284405582bb0f32 0x21e438186410506 0x26fc2cbc3f70536) (w 0x1e2440487e31192 0x1c401649bf8f9e 0x242234ec9190d3a 0x242248ccb83004e)) (q (w 0x92c4ba4cb1864a 0xe1c44d856312eb 0x1d8c21d8ba700d6 0x12842be8a9f1182) (w 0xa7c3d787ab0f52 0x840138cae953f 0x9ec54f8caf9212 0x200a54fc69d1232))) (q (q (w 0x19d43fe8787132e 0x1e540f6478787a6 0x328a0f6c57d0fe2 0x159c17f87f10f2a) (w 0x1b8c44181ed0b36 0x6bc37989c311c6 0xaec122892b0362 0x9ec0ed88790c82)) (q (w 0xe1c013827504f2 0x286c21d8433086a 0x1c340d341ed808a 0x242401080270e1b) (w 0x16dc26f8872932f 0x9ec4cb48738b36 0x1a7454f81ed161a 0x7b6038869d1962)))) (q (q (q (w 0x7b2460c57d1181 0x2a343c341ed9952 0x21e437989c31146 0x285a3c3c3871192) (w 0x286c1258c770b62 0x2e3a4cbc8790c82 0x1d5c3ae874b0e86 0x270c03789970e92)) (q (w 0x23243c388790de6 0x18ba3c3c1ed115a 0x1e3c3eb88a70156 0x10ec3c384328c5f) (w 0x1a740f688ad1436 0x265e172862e8f0f 0x1f5c3ee8b4f0fb1 0x2a7e36585b90506))) (q (q (w 0x12cc2508b8f0fb1 0x25ec2b180f90592 0x1fc43ca859681f3 0x18ba2cbc7dd105e) (w 0x158c07c82c90966 0xfdc3658a9f0b2e 0x1b8c43c87030c82 0xa0c5f040f991c6)) (q (w 0x10cc21d806f1866 0x242cb80f9070e 0x1b2c2da40f987d2 0x14a421d87030c82) (w 0xc9443c851f086a 0x2324256878701f2 0x3e634e81ed115a 0xa9e2be82a71181))))) (q (q (q (q (w 0x1ac2b189750e91 0xa9c21d8433070e 0x1f743ec857d0942 0x24aa2cbc29b0fae) (w 0x28e444585d718e2 0xe1c49f80fb0592 0x166c4e1843305fe 0x1c0c21d82450492)) (q (w 0x286c4418a190de6 0x18be2cb857d10f2 0x3f40868bb918e9 0x14540a98157034a) (w 0x9242d68595062a 0x2ac15d8873086a 0x2724360843b06c2 0x6b432086f30e06))) (q (q (w 0x238c5358a1b1106 0x21041418a1110f2 0x20ec41787f10f2a 0x16562cb862f0fba) (w 0x2b5a2cbc36d0e51 0x1f7415385ad8876 0x16b450d42a78536 0x7b407c8595054e)) (q (w 0x3e65ca8ca70d3a 0x7b61c3865f0fad 0xa9e16189970011 0x2a344e183d105ee) (w 0x286c44186410de6 0x241f488791146 0x1ca217bc8ad1192 0x9c57385959726)))) (q (q (q (w 0xf4a2d6c29b0fae 0x242d688a3151a 0xfa417b8ca7193a 0xe1c1cf8c9d0012) (w 0x1a7407c8433086a 0x10ec5ca8a1a85ef 0x3274456862f85ee 0x83c2bb465f81f2)) (q (w 0x327414d843b0872 0x324c0f68008841f 0x11fc14d820f073e 0x18bc34e8c9d194e) (w 0x3e607c82f70cbe 0x17f453441ed8136 0x2745ca807103da 0x2b9c46d41ed81f2))) (q (q (w 0xbde1c38a28841f 0x29340118a410b1d 0x12ac0f680f903ee 0x22b4486802c8aef) (w 0x83a2fec00907d2 0x17f4486808f0046 0x329c016800907d2 0x274038857701f2)) (q (w 0x844156402d81f2 0x24544a282990202 0x7dc0128023012a 0x22b463189be841f) (w 0x3e40f6802d041e 0x740118b0a8423 0x3e4108801d804a 0x1162108c02d194e)))))) (q (q (q (q (q (w 0x270c2188b1f054e 0x218c315864b0876 0xfa447185c11436 0xf0c17942a78012) (w 0x10c423882d108b3 0x148c29b82a7073e 0x23240128023012e 0x3e423f820f115a)) (q (w 0x8440f6802d194e 0x329c07c802d003a 0x36c06c871e803b 0x32403589ed005b) (w 0x32b207cc01d012f 0x7407c80d301b2 0x3e63508468803b 0x1ab446980711581))) (q (q (w 0x7b600e87b1053e 0x1d7c5e38443151d 0xd2407280710efa 0x1ec414f81ed13da) (w 0x7b600e881508fe 0x1f7a107c44110e1 0x83c424898918f2 0x1c4402806b178e)) (q (w 0x205404b847f03da 0x22f43d841ed803a 0x1c448c42118fbe 0x2f1c4f58804854f) (w 0x1cfc4f680e500e2 0x228c4958a8d036a 0x1ec414f82a704f6 0x846108873e8863)))) (q (q (q (w 0x175417583930b95 0x2d7c2f483d507a6 0x1df43af8bc7100a 0x27b41a480e500e2) (w 0x228c3208a8d0422 0x212421887df042e 0x20cc3f9879708fe 0x1ec414f81ed012e)) (q (w 0x2842108c01d107a 0x1f7c04b873f036a 0x2f1c3574431803a 0x201421889ed01ca) (w 0xa7c1088c9d00e2 0x7441e847f0f62 0xb8c1c9838a8423 0xcc41ea83d305d6))) (q (q (w 0x228c4418a1b151a 0x212465787df0536 0x20f441987f30f2e 0x11fc0358bc7100a) (w 0xa0c38642e380e2 0x1aa43ef80270b5a 0x1ac5e382e31312 0x8440388041100a)) (q (w 0x25c00e8ca708fe 0x11f4004409783da 0x8462df88be83db 0x2032171c2910ecd) (w 0x13841ab42eb88f6 0x10c623d88108717 0x259a29bc47b0e5d 0x1b5c15c457788f6))))) (q (q (q (q (w 0x215c32586d10de6 0x92c4fe45ad8d66 0x24222f4c5bf09c2 0x14ac1e545fd8142) (w 0xf2e2708829180a 0x14f2317c47d1009 0x27450f453d8496 0x1a7614888f08cbf)) (q (w 0x1f3a357c3211339 0x310c50646cb88f6 0x1e1e04e86cc8e1b 0x7b2439c1b70a9d) (w 0xdbc39748bd80e2 0x23062a888bf88f6 0x7ea46dc47b0ed9 0x16fc4eb49098936))) (q (q (w 0x16fc4ab85b6928b 0x1bcc1c38b8692af 0xf844ea859f152a 0x3244a2496783f6) (w 0x79c1418967093a 0x251611e857d03f6 0xf2e41283cb1059 0x259e11e81171661)) (q (w 0x101c202883505b5 0xa4462788e8880f 0x23a645e877d0f62 0x1a8455a88910901) (w 0x6dc2d684ca92eb 0x8f427085bf022e 0x1ecc1b78b408997 0x16b63e287c30e4e)))) (q (q (q (w 0x16fc607893911e1 0x25ee0fd80e30192 0x17a24c4c54f108d 0x1a722f4c1c306de) (w 0x2d8234ec5bf0aee 0x14fc2dd81750892 0x14ac652453f8a52 0x70c2c085831182)) (q (w 0x70c54249978a6e 0xaec5c6864706de 0x1c7a4dfc5bf11e2 0x1c341e549d781a2) (w 0x20b439a83d906de 0x7ec32f89d51452 0xf2e63784af07c2 0x7ec1ff865f080d))) (q (q (w 0x101c57483ca880f 0x101e1a488da8797 0x265a386c08f1555 0x16842cf84ed09d6) (w 0x19143238863127a 0x27c41f085371696 0x7ec2e384310812 0x1e6c017834a932f)) (q (w 0x168427684eb0a7e 0x190c322890710c6 0x23c415d85810b06 0xf842df8291019a) (w 0x2754194840913e2 0x265c2e3843113d2 0x265c20381fb0932 0x12644bf83cb0196))))))) (q (q (q (q (q (q (w 0x102445e85c70016 0x12fc55243cb83f6 0x197c4ea853f8976 0x21aa4cbc3cb03f6) (w 0xf8434e8ad307b2 0x27c412089e907fe 0x22f44f781fb0812 0x266c26f82eb0196)) (q (w 0x28ac32288630b42 0x9041f085bf019a 0x27bc0fd840913e2 0x236a1ecc0cb117a) (w 0x126421883d90e1a 0x265c4f489d50b8e 0x7ec1ff84090796 0xf6623d880e8797))) (q (q (w 0xf2a24cc4310a56 0x2a1e5c1fb091e 0x26fa386c8bd047a 0x16fc14888f11322) (w 0x23c60fd80e90192 0xcac3ed497b92f6 0x22c45ab809d03b6 0x13bc30781330f5a)) (q (w 0x1aec57084a10a16 0xcdc30f865d0ce6 0x303c330859d12ae 0x1fbc415883f0e76) (w 0x4ce20c83cd108a 0x14ac2518ae11081 0x187c4ab85ff0ce6 0x142e25a859309c2)))) (q (q (q (w 0x26442be8c0d0a99 0x1fb4285461f8b3a 0x255c295852f0a17 0x24f4099861f0b26) (w 0x23bc4aa890710c6 0x190432186450c8e 0xf342df8a2b0522 0x25ec1fa83fd0832)) (q (w 0x4ce0fd80e90192 0x14ac148857d12ad 0x4cc3ac875b0eba 0x4ce0fd80e70192) (w 0x2d2c0f0c36f03c1 0x1d043bb86738386 0x10ca4bdc7790e42 0x4cc1cf89918182))) (q (q (w 0x38c07380e912f6 0x7ec24e85c70016 0x4ce1e5870d117a 0x3344cbc06d0ea9) (w 0x30641488c0514de 0xb6c25d84c10ee6 0x10ec22e845b08be 0x1c340fd85bf0266)) (q (w 0x22f403686008267 0x28ac0e181e09337 0x3a4423877d0e7e 0x12742e380c901c6) (w 0x266c4ec81fb0b7e 0x7ec09988351086 0x256c21941338796 0x25143ed809f1366))))) (q (q (q (q (w 0x7860fd882d108a 0x255c2c983571719 0x7ec07480c9137e 0xb6c25d8aa492b7) (w 0x24f44ad85290cbe 0x16fc1488a2b0c8e 0x26441cc80c90e1a 0x22f400581e1093a)) (q (w 0xf2c09981fb0b8e 0x26cc04f876683c3 0x1dcc3bd82db128a 0x38c45e800b03c2) (w 0x7ec24e89910732 0x26441cf83cb0266 0x7861e581fb093a 0x117422d853f05b5))) (q (q (w 0x4ce09981fb03c2 0x26441cc865f05b5 0x276441a81fb093a 0xf2c0fd8133106a) (w 0xf040ef80608267 0x13b43f187891026 0x16741fa83fd0892 0xa442bb869d0b72)) (q (w 0x19144318643120e 0x27bc11e85bf1456 0x1e2450e4061917a 0x160c23d83570fc6) (w 0x77e21880cb0b02 0x1674270860505d5 0x14a424c806103be 0x191c431893d1182)))) (q (q (q (w 0x14dc51581c30c8a 0x3a421888db13e2 0x171c06480e301ce 0x8f40fd85bf093a) (w 0xf2c06588bd13de 0x1b44f840618266 0x28ac0f0c0cd03bf 0xa444e0870f0c96)) (q (w 0x78453743998b7e 0xe6421841e18aee 0x27bc11e83d90b8e 0x236c21d80cb117a) (w 0x27a40fd80610bb6 0x5bc29143f58266 0x132c16d8087068a 0xbcc175839b1122))) (q (q (w 0x25d4218849f0952 0x32c45e89ef0b8e 0x4cc4f480610796 0xa440f083f503f6) (w 0x18421d85db11b6 0x27bc4f480cb047a 0x22f40fd85bf0266 0x354390406183da)) (q (w 0x18045154133819a 0x7ec2df80c901ce 0x26f44b341e1917a 0x7ec45e800b0b8e) (w 0xfd64eb87408797 0xff639d80d50eb5 0x16fc5c68bc10e41 0x11ee23d881288bb)))))) (q (q (q (q (q (w 0x12641da8a830d95 0x3540e18a0f0cda 0x14dc01980210082 0x2e7c1a48adb011e) (w 0x22f44f7843b092a 0x1b44f885c70862 0x7ec202838d059e 0x12a424c43b591ca)) (q (w 0x24f408688c115de 0xa440e1864711ea 0x3a446d85371456 0xed424e80c901c6) (w 0x27bc2df838d00da 0x1014065870d117a 0x171c218806111ca 0x3544f8438d83f6))) (q (q (w 0x104336806d0796 0x2e7c1a48adb0a6e 0xed60fd88e5092a 0x236c29b88bf1125) (w 0x13840fd80e301d2 0xf2c1da849c8797 0x171c218838d05d6 0x18447284050196)) (q (w 0x313c598438d83f6 0xed645e87c90f62 0xf2e49c8c0f0b71 0x191c483893d0716) (w 0x132e2df82bf0c86 0x11722bbc45d0e7d 0x259c3d2445d8996 0x17840ed86d304f2)))) (q (q (q (w 0x2bbc0d58a01076a 0x190c08688ef120e 0x284c15f8b310c82 0x3040618435004e) (w 0x3a407180c90b7e 0x2c2e380e70c02 0x12bc0fd8495117a 0x7ec24a8991073e)) (q (w 0xed40608ad6876b 0x7ec030838d092a 0x23a422e87a48183 0x76c5a3890704f2) (w 0xafc47983dd0c86 0x25ec4dd8439019a 0x31bc0208021003e 0x277c0198b97095e))) (q (q (w 0x1b4300842d013a 0x22f400585c70b7e 0xed60fd845f0876 0x241c49e854f0795) (w 0x26221e5c6430c8e 0xafc32383cb127a 0x49c26d84df0266 0x148c294854101fe)) (q (w 0x26ec00f83dd095a 0x277c4e284390902 0x2746378325121e 0x1b41da8601085a) (w 0x12742e3843b08be 0x7ec2df84050182 0xe3403082cf117a 0x70c557406183da))))) (q (q (q (q (w 0x49e23e87fc8183 0x1d321c6cb4d1095 0x307c3ed43b588fa 0x1821e5c7670fb2) (w 0x16fc5e040619762 0x11766238060880b 0x7040de84eb16c1 0x160c49e89c70a9a)) (q (w 0x191c224845708aa 0xa44515839912ae 0x1841b085bf019a 0x22f44f7824111ca) (w 0x9043398537080e 0x126406588bd13de 0x77c1ec8c3f0862 0x77e0fd85c511ca))) (q (q (w 0xaf411d82910e81 0x271c36e864b10d2 0x70c03083610b7e 0xf6648480608733) (w 0xc2c1cf89d91451 0x101e0ef806103f6 0x1de439d80d10809 0x10ec22d845f1742)) (q (w 0x303c3c3806103f6 0x30fc3e28847047a 0xf640ef8407117a 0x115e2e3882c87b3) (w 0x1f721ecc1fb07b2 0x11f639e88411682 0x14bc29584550a15 0x23c44ad866109d6)))) (q (q (q (w 0x3240ef84190c3e 0x39c071897b0522 0x11562a181fb01d2 0x115442183990e7d) (w 0x1841b085ad08fa 0x241c32089550192 0x24f432288630c86 0x18044bd81e10c8e)) (q (w 0x3a407380e3117a 0x9e20f0c54303f6 0x10d40138b8315e2 0x7ec24981e1013e) (w 0xf340ef8061117a 0x19cc3ae41e187b2 0x210a1ccc73d1082 0x15dc20286730afa))) (q (q (w 0x1804099897b0732 0x117c5d0806d085a 0x22f40fd843b08b6 0xf642a181df00c2) (w 0x1e1c0ef4399880e 0x78620381e10732 0x7ec1ccc0e918dd 0x78416982d7070a)) (q (w 0x77c03083d90a86 0x77e0f681fb0b8a 0x70c17588811181 0x24f40ef85370bd2) (w 0x9042df8a2b0c8e 0x33445e89ef0196 0x7860fd85c70862 0xe6c17984a91665))))))))) (q (q (q (q (q (q (q (q (w 0x125c0f08ba10702 0x18445e81fb11b6 0x78647281df13d2 0x24f4254887f0aa1) (w 0x17a40e1864705d6 0x1841b080d510d2 0x77c45e89ef0482 0xd2429b40cb8196)) (q (w 0x7842e384310196 0x25c446d41e183f6 0x1b2c45e89ef08f6 0x844042821a85d7) (w 0xe1406a81c30686 0x27c40308537178a 0x7ec07185c70862 0xa0c175837b0692))) (q (q (w 0x11ec0f388e500c2 0x27bc22e89f103c2 0x7ec2e286cb117a 0x8461928aa683c3) (w 0x126c3c342eb83be 0x7841a1c06103f6 0x26c50241e188ba 0x10c406585370703)) (q (w 0x7840fd89f10b8e 0x21ac2f481268197 0x27ec186830501aa 0xdfc5d082db13fe) (w 0x27d41da862f073a 0x26cc22e82eb0866 0x1840fd80cb013e 0x148a065c1df03c2)))) (q (q (q (w 0xce41a0812782e2 0xdec4f481df05b6 0x2f12175c06111ca 0x7ec2e382eb0702) (w 0xbae06581e100c2 0x77c45e8af115fd 0x1840fd84931722 0x32c1758343013e)) (q (w 0x1b40fd85c503c2 0x4cc1fa406183da 0x1d2406687668197 0x786030887883bf) (w 0x203a0f6c33b064d 0x18434341fb98ce 0xc1606d872e85d7 0x21f2186c0db0e71))) (q (q (w 0x18437f43398536 0x1d3c066876c8683 0x224144863a8687 0x27021bdc31b00c2) (w 0x1c0c28a80a904c2 0x228c43c89a50d1a 0x184295829b061e 0x3643ac437f8636)) (q (w 0xed614181fa870b 0x326a1ecc0370c29 0x26dc54d43f580da 0x11ba202c0610536) (w 0x181425483450d42 0xdee0ac837a880f 0x11a2216c0611421 0x2072218c2cf05a2))))) (q (q (q (q (w 0x2de4245430d861a 0x1156030836d006e 0x18414d86011275 0x170c22ec06d00e2) (w 0x1d4406a873088f7 0x11f6036802d805a 0x11ac23d84938692 0x6b4216447b8b8e)) (q (w 0x12a41a280f8892f 0x5fc36740f98c0a 0x241c1d9836306ce 0x11cc48685d90c96) (w 0x126603085c114d6 0x101224dc49f16e5 0xdfc3bb44cb8506 0x70c39c450b8ef2))) (q (q (w 0xff4443837f0a6f 0xa6c2e0864b0c02 0x1c41a4806d00c2 0x132c044850b08ba) (w 0x2ac21bfc43b08f6 0x184342445d926e 0xdfc53883b48997 0x18423d829b0876)) (q (w 0x207c0368bc886ff 0x1b464f43b58a56 0xa2404484048a17 0x317c2c98a768aef) (w 0x16b6030836b155a 0x19a419783331589 0x1f1411e88870302 0x16e417a858100e2)))) (q (q (q (w 0x1de414185db0b76 0xdfc283882d0fde 0x1704325843b0aee 0x19bc5358907124a) (w 0x18414d847b1146 0x1d9408c896c8667 0xb8403884c9099a 0x138404585310b06)) (q (w 0x10142dd85b90ad6 0x1da41418b010eea 0xdfc20387710ec2 0x1704325843b0aee) (w 0x238c4e48a6b120e 0x22e03083330536 0x1e3c2ed82f50781 0x292266c8250fd6))) (q (q (w 0x175c17086a7094e 0x138442988510ad6 0xa6c21d8b01099a 0x16043028531096e) (w 0x16ec2dc85290b06 0x192c283855b0876 0x272453589070b82 0x1336030829b11c6)) (q (w 0x1845698ab9141d 0xdfc14184cc8b7f 0x3152045c08b0666 0xba45bd81391756) (w 0x1cfc0e1836f06ae 0x16fc298883d0692 0x119c20285bb0b72 0x211c3be828308ca)))))) (q (q (q (q (q (w 0x20d43cb87f31066 0x241c33786d10116 0x21e42bb864b124a 0x10ec2e08a6b1146) (w 0x18423d837f0536 0xa6c285881e8117 0x11dc566433384ba 0x24ca266c81b0f1e)) (q (w 0xb845d587bb0232 0x214c56680fd08ee 0x108c16284cd09c2 0x12dc03882f3070e) (w 0x2c0403085310b06 0x10142dd85b90666 0x241c49285c10c96 0x272445188cd14d6))) (q (q (w 0xa0c030829b11c6 0x364036875e8233 0x208c42380611176 0x22c21880f90232) (w 0x22e1bf847b0876 0x44e11f8113044d 0x203432a82e10639 0x14c42c1860501fa)) (q (w 0x16e416583690a52 0x19bc580856b0b76 0x29ac451864b120e 0x141c14d843b0b82) (w 0xa0c3c488090fc6 0xdfc40a881100c2 0x1262045c08b08f6 0x156c40f883f076a)))) (q (q (q (w 0x18453589070b76 0x36403687588233 0x464295881d1176 0x29ac48382830b76) (w 0x26b42e280610536 0x164423d829b0876 0x12fc2ed41198116 0x1814191840701f2)) (q (w 0xce211fc08b0232 0x32406f84991646 0x18414d85c10c96 0xc8e00f80c685c3) (w 0x1644005852305c2 0x1c42118315058a 0xbcc1c38425010a 0x18414d8a6b124a))) (q (q (w 0xef423483450506 0x4642ad843b05e6 0x8fc2e2843108d6 0xb744ae41198116) (w 0x24f45bf851100aa 0x1c0c38589231296 0xc6c4e0852b06d6 0x270447080a8847f)) (q (w 0x22e2e2808a85c3 0x1762199c06d1691 0x10ec19980610536 0x2044045880706d6) (w 0x2ada045c47b0232 0x1842ec411980c2 0xed6247808a86ff 0x10c41e1806d082d))))) (q (q (q (q (w 0x207a202c08b076a 0x2ab43ad4417947a 0x241c2dd8417151e 0x10ec141806114d6) (w 0x170c20783e10536 0x11de04583b5080a 0x6f419c823b00b1 0x284446e864b0382)) (q (w 0xa0c14d8a6b0b82 0x156c291815300c2 0x11ee2078751102e 0x11ec24cc3490059) (w 0x11ee20785c3103e 0x31e42e18aad1791 0x103c1f0829b0876 0x101423b846b08f6))) (q (q (w 0xed423483450676 0x201a1e1c08b0786 0x10ec1e1874f151e 0x103c1da83e10536) (w 0x22e030808b080a 0x28ca1dac36b1021 0x2dd450d43c38636 0x2072202c061100e)) (q (w 0x34c3b64385870a 0x11ee0db82b888ef 0x20a2266c4a9164d 0x2f22285c937177a) (w 0x184244848706d6 0x17a6030892a8bc3 0xf0a302c5c708d5 0xe1c4a58ab5093e)))) (q (q (q (w 0xa441e584cb0e06 0xf2e3ec87670fb6 0x1856030860113f1 0x33406883810e3d) (w 0x26c50281328703 0x2e42099c3810e82 0x1c44dc861504f6 0x22c30283cb0703)) (q (w 0x4cc23584950876 0x22c30283cb08d6 0x125423543cb8876 0x1b042bd8a7e8c2b) (w 0xc6c5358c5f0e02 0xf2e03683ca8c3f 0x1f6c1e18959183d 0xe02317c7d90ece))) (q (q (w 0x1b4099438180da 0x127c31786150702 0x10ec30283cb0d42 0x100a099c46b0116) (w 0x22a43d985c1047a 0xe063b3807100c2 0x22c1c0806d03bd 0xf2e1de87168703)) (q (w 0xe0604583810fbd 0x100e1a2833b024d 0x101c1e5838108de 0x4ce5cf846b0266) (w 0x1d3a1c0c29f18a5 0x26e230ac0cd00da 0x7ec4838a6b00e2 0x1db4148843b0c0a))))))) (q (q (q (q (q (q (w 0x22aa302c0610266 0x2474043829f0c2a 0x204423783450676 0x181420385c70796) (w 0x4cc3e7876d0522 0x1842358b9f0116 0x4ce030861e810f 0xe021e5c9a70449)) (q (w 0x45c393440791ae 0x1714043446f8e6e 0x104014408788d6 0x1f7c4548c4888d7) (w 0x170c235816b00e2 0x1f4418d84548c0b 0x1843ec88c90e52 0x76c4bf8a7c88ab))) (q (q (w 0x170c139800b10de 0x184302845500e2 0x170c14f84048c2b 0x38430a86050f42) (w 0x7b4045843b01be 0x2cc05680b50192 0x17b2056c0870b8e 0xd6c21180a9006a)) (q (w 0x122c349892311b2 0x2ce030831b06da 0x2cc202c3490e51 0x2ce3e587830146) (w 0x2ca2f6c5c30fbd 0x1f642e387d10876 0x21c2e387d107ea 0x24448740b38116)))) (q (q (q (w 0x1bc0978bfe8c0b 0x2ca097c12504be 0x2ce04380ad0c0a 0x22c05986050f9d) (w 0x1152059c0ad010e 0x9e222ac43b0b8e 0x21bc4bf801f15d6 0x31c038806d0016)) (q (w 0x11542e180610122 0x2cc05680870116 0x2b1a056c0870692 0x2d8222ac89d0046) (w 0xd8c483864102fe 0x6c40d783f107ee 0x286c2ec8a6b10f2 0x205414f87b91512))) (q (q (w 0x170c3d0807100c2 0x10ec05685c7100e 0xfd43e840ad8166 0x2b42e384928167) (w 0x1c0440e40ad810e 0x2c6c0ed89b48927 0x238c179857911aa 0x206c3dd8493070e)) (q (w 0x89a249c0610956 0x25ca2ecc11711aa 0x2a3c1fc83f302fe 0x1f8c3a78b49176a) (w 0x18414f87891012 0x21e4483864100da 0x1856030829f14d6 0xf0c2da8a490b4d))))) (q (q (q (q (w 0x236449e89a50e06 0x132c211828f0d16 0x169e030852b0636 0x11942338c0308b9) (w 0x1c0c24180548c3f 0x1b1c4a588cd0da2 0x120e030836b0a56 0x1f44241849b0785)) (q (w 0x1f7c2d383870c3e 0x10ec3ea87d90fb6 0x21842b544838986 0x24944838641084a) (w 0x210c41f8a6b10f2 0x1c043f68791104e 0x12ec2b785db05ea 0x126e03083870876))) (q (q (w 0x2bbc090807700b9 0x169c41a40778bb6 0x1dc2d3c829105a 0x26e422e83870936) (w 0x130c21d812f091e 0x126a22ec46708ca 0x12ec30f807110de 0x2c9c2ed448f88ba)) (q (w 0x10ec2d3848f08ba 0x123c55a83870986 0x18c22a445d88ca 0x1724247845d149a) (w 0x22c04380ad0906 0x120e1b5883e88bb 0x1b4452d82b5138d 0xdac363894b119a)))) (q (q (q (w 0x1a9c306815a891f 0x123c5198515094a 0xc6c11f852b051e 0x130c3ec87db0fa2) (w 0x2d402e415b8326 0x25644e0423f8c0a 0x207440f83c30937 0x171411f815a894b)) (q (w 0x11aa0adc43b0ab6 0x484382423f8122 0x2b4045815a88d7 0x17320adc08708ba) (w 0xf0c0db836b091e 0x1f643ed87d11192 0x1edc398448f80c2 0x21b40cd80370e76))) (q (q (w 0x3244de82bf0c82 0x8cc12b80b70692 0x245400c856d0b56 0x1142d48c09012a) (w 0x59c030815310de 0xf7c268845515f2 0x17140ad849f091e 0x10ec04580ad010e)) (q (w 0x1afc44f45a788ba 0x207440f8b1b0786 0x20fc33387588787 0x192c4a58b110f86) (w 0xf0c244869f0d26 0x9d405b81530192 0x1841f0849f012a 0xd7418d84828787)))))) (q (q (q (q (q (w 0x112241c06106be 0x10ec22a886f0786 0xd1c20785a90b8a 0x169c03084bb04da) (w 0x17140ad849f091e 0x22c056808708ba 0x15bc51a43c38876 0x56c24f848f0786)) (q (w 0x2b4043845d0b8a 0xae21e1c43b0116 0x8cc24186710c96 0x15b41ef85ab05ba) (w 0xd2413c89bd0ade 0x12940638033003e 0x21bc0308045093e 0x127c045848f09fa))) (q (q (w 0x48c11844838876 0x120c2d3c1f7187a 0x10ec045849f091e 0x1841a486da8907) (w 0x9ec24183e1094a 0x169c43780b5015e 0xf0c14a82931812 0x21c2e2849f091e)) (q (w 0x117421d808b015a 0x103c08c40af82b6 0x271c23686d11936 0xc6c0db836b0a56) (w 0x1f643ed87d11192 0x101c4e0411980c2 0xc6c4c983d88787 0x18440e881f0e62)))) (q (q (q (w 0x664119815087b3 0x1a7c3258617057e 0x13f41ec86fd05d6 0x440a981670216) (w 0x9d406481d5137a 0x2440368b9101c2 0x46458a8061008a 0x21bc16b843b0b8a)) (q (w 0x10ec2e2811908aa 0x207c23e83c28023 0x1844684151903a 0x26f40a886fd005a) (w 0x184022806d0692 0x42a0a8c27b10de 0xa5458a81511172 0x171408c82d70022))) (q (q (w 0x2bc35084690876 0x11742e2843102b6 0x4605680870116 0x241c28989cf03f5) (w 0x127c2b78a6b0d82 0x10ec0978077118e 0x187c408880f0a56 0x29f203bc0611016)) (q (w 0x11543dc823d0e22 0xc4a057c061102a 0xdbc27f872f001e 0xa542e68bd706c2) (w 0x6dc057827b0526 0xbbc03b87a10a76 0x202c21d8c030bb6 0x16b2007c811101e))))) (q (q (q (q (w 0x201c0388815118e 0x203c3e7843b001e 0x127c564400f9022 0x4840f5894b034a) (w 0x17345eb8703035a 0x9ec149829503f6 0xdac407852b00ba 0xccc236405d9022)) (q (w 0x1714403805d0f42 0x203c408852b001e 0x22c21d80110f9e 0x2e8a007c0ad010e) (w 0x108c345893d0552 0xc6c29584cb0e02 0x1f643ed87df0fae 0x20fa008c0610876))) (q (q (w 0x16e43c88843159a 0x1c0417a812d0b76 0x26b42ed810b120e 0x29344dc850b14d6) (w 0x9ec149829500c6 0x1a8455a83870876 0x444b480610956 0x12ac3508ab5070e)) (q (w 0x21c04580ad001e 0x4405685c88023 0x1c0c46388788023 0x9ec03181fb149a) (w 0x12ac4b480610876 0x2a640368b7480bb 0x2034270805d100e 0x1f3c4078811102a)))) (q (q (q (w 0x21c045843b0022 0x4ca008c00f015a 0x1f6421d80711152 0x1714008405d8fb6) (w 0x7b40b5823e80c7 0x12ac3508469068e 0x3c045805d00c6 0x306a02ec087015a)) (q (w 0x1c04451883f070a 0xbcc03bc38700c2 0x169403b8570815f 0x124c255806d015e) (w 0x4421d805d10de 0x2b400780630862 0x138c38a405d80e2 0x29ac5568a77120e))) (q (q (w 0x14ac40487e3118e 0xca4038806106d6 0x10ec2e28469100e 0x20342c886a10ab6) (w 0x4402e880f1022 0x3e056800f0956 0x10ec1fa806d1891 0x22a404587d10fbe)) (q (w 0x1762e3801180e2 0x2e8c34083cf0cb1 0x8342c085af09c2 0x16fc2b5896b0fae) (w 0x241c32086d10de6 0x8f45358879124a 0x1e0c3ea87b31152 0x1f6c3ef87cb0fa6)))))))) (q (q (q (q (q (q (w 0x176c17a807100c2 0x21c21d846508ce 0x22c02e800f0faa 0xef422c40118022) (w 0x21c24a860480bb 0xd1419d891c80c7 0x2b602e846880ef 0x18c21880f900ee)) (q (w 0xf2a057c011001e 0x1b4005897f0646 0x238c46a84950122 0x2bc43780870022) (w 0x8f44f940af80c2 0xf2404a8c9c8233 0x440078087015e 0x1742018468815f))) (q (q (w 0x3e421880110243 0x1714008c00f015e 0x1f6c0598a5a815f 0x22a443c86930b86) (w 0x44045843b0fa2 0x1f12008c061015e 0x42059c839022e 0x11a419d8345024e)) (q (w 0x10c400780f900ba 0x238a008c071015e 0x203408b84e10232 0x171c26687a11022) (w 0x3c04385db00c6 0x231c04587cf1016 0x18400888150f72 0x10c407c812080bb)))) (q (q (q (w 0x22c3e7800f00ba 0x1e8202ec5c50022 0x10ec19480770c2a 0x3e440380ad0f9e) (w 0x22c007805d0862 0x298a02ec0110f72 0x17404387cf11be 0x3e008800f0116)) (q (w 0x463bc80d3103d 0x19f202ec0610555 0x1841e8406380c2 0x21e030848c80ef) (w 0x1092045c0610911 0x18421140ad80c2 0x3e6030848a815f 0xf5208cc061090d))) (q (q (w 0x1841eb412180c2 0x4b603083d2824f 0xd6a097c0610851 0x1841ae413380c2) (w 0x56e030835882a3 0x24b20eac06106bd 0x18450d41ed80c2 0x8fe0308a1883f7)) (q (w 0xe52154c06114f9 0x18450b42ab80c2 0xc4e03086f685d7 0x238a194c0610b81) (w 0x184535433380c2 0xd1e03088a28677 0xc721acc0610d59 0x184134431d80c2))))) (q (q (q (q (w 0x3b603080ec84d3 0x194a174c06105d1 0x18410b435b80c2 0x15e0308056842f) (w 0x1b12022c0610089 0x184441435d80c2 0xe160308b2e86bf 0x29da19ac0610669)) (q (w 0x18449f439580c2 0xf260308874877b 0x2eda1e5c0611769 0x18451343cf80c2) (w 0xf4e0308a7287a3 0x30ca1eac0611191 0x1842c543d780c2 0xfd60308a8887b3))) (q (q (w 0xc3a201c06118b5 0x184166430f80c2 0x101e030841a859b 0x260a207c0610be5) (w 0x1842ab441b80c2 0x10960308b548847 0x25ba214c0610c25 0x184103443180c2)) (q (w 0x11660308aa2840f 0x295222ec06116bd 0x184455446580c2 0x120e0308aba88d3) (w 0x2fa243c06118b9 0x18464040bf80c2 0x122e0308c868913 0x2e12246c0611411)))) (q (q (q (w 0x1844b1448f80c2 0x12960308a6c8927 0x72266c0610ce9 0x1844a6401d80c2) (w 0x10e030804289ff 0x25a285c0610d51 0x69c022406180c2 0x155e5468120812f)) (q (w 0x1ffa2c5c1a90089 0x19622d2c31b1822 0x21a1f9c3f307f2 0x1ad402243f9919e) (w 0x169e15e8381035a 0x15422d4cc2501f1 0x1a4c36880f9066e 0x10fc07c45ad86e2))) (q (q (w 0x10ec4e0443f86c6 0x16fe04c8c208b5f 0x6622e0c36b010d 0x170c42441318262) (w 0x17ce09c887a8b9b 0xae2002c1310009 0x174c07e823504fa 0x66c087811502aa)) (q (w 0xa743258617033a 0x1dec1a4873c8263 0x462302c0d301b6 0x184e1f48347119a) (w 0x2bfa30ac2dd0241 0x1c0c2b5461f8136 0xa0c19481e10c96 0x76c30f456b8536)))))) (q (q (q (q (q (w 0x8f420d82a91082 0x1f7403587c71372 0x1e543f8882f0ad6 0x21140e182f50876) (w 0x3443bd85db0b8e 0x303430288211062 0x171c42285c51092 0x15ae30288210e7a)) (q (w 0x7843818b5113b5 0xb843ee89b91082 0x8c04d881300d6 0x2814637879b010a) (w 0xa4421d86051042 0x3242b583490ef6 0x15ae2e3884485c3 0xb86302882105c2))) (q (q (w 0x28ec1a580c90f35 0x20c417080c9093a 0x28ec01786051042 0x20c406482e1093a) (w 0xcea017c6051042 0x204026434b920e 0x127401781910076 0x208417085c70192)) (q (w 0xa7c0f0402f8c0a 0x154406b86d10f5e 0x20642285290a82 0x35e14d809b0fb9) (w 0x8c29388410836 0x20450280250cc6 0x2114017837d06c2 0xbe30288210b8e)))) (q (q (q (w 0x21140db8be30089 0xbc0d682af0b8e 0x11427486051042 0x211401782af036e) (w 0x181441080c90b8e 0x2060f08602805f 0x70c11e80bd04f6 0x21143e389b9002a)) (q (w 0x171c03580c71092 0x181441080c90b8a 0x1cf4068877b05c2 0x3443bd808f005e) (w 0x1dea017c02f0e7a 0x35439e80cd0692 0x26aa017c02f0eba 0xdac1fc419182da))) (q (q (w 0xa7c23442af913e 0xdf6148838085c3 0x16ba1fcc38718b1 0x23e44ee446984f6) (w 0x176e22f82988b5f 0x16ba0d1cb2b0345 0x180e61485af8afa 0x5ac0b089ab0215)) (q (w 0x18be2be89dc8c0b 0x17231dcb2b034d 0x6740224643871e 0x5cc01385fc8ca7) (w 0x19560f08afc82e7 0x49a056c38f0159 0x21bc022465f871e 0x19a637183328cc7))))) (q (w 0x22ba336c93d06b1 0x19ce1ac8655127a 0x1fea2bbc4490aed 0x6dc32a467582ca) (w 0x16962d281328cfb 0xca2342cb530675 0x6878d12 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,19949415999091713996111878),(2,3367551376800435435113348226649338853659590690),(4,1753174),(5,1490998),(6,599230684468377668925912498208),(7,133605495619799),(8,1080987066341130273),(14,1117019163706990689),(22,123155504037921),(23,16241279009),(33,508960090112901152),(34,11677450286),(42,1657386792460812385),(43,4464548965583262547993),(44,52174511276858908223245567086349860904),(46,414381199000584218),(47,247607957310063223078939590662),(48,1117019163707261025),(49,36574286124867380446691360),(50,1116992769656299574),(51,65288783476248604570755208),(58,212523165492200682788326650029407069528578917757329434),(59,1540279456911474758),(64,34088887451696),(65,8412728729038447386839),(67,1585320401054597152),(69,1585320401323098144),(75,792727002435534894),(82,13208413754460270772294),(84,1558304301117038618),(85,1441218405373222944),(86,12765664863547799822362),(87,1558296054712647754),(89,8855473083357954695207),(91,56826155070416369027842188),(93,120960976576539),(95,508963936658645009),(96,202317723697169),(101,85772108693537),(103,8855139800492855271457),(107,133051309768767),(118,114860719424482289627127837),(119,1089992070801309908),(120,129204428857486),(124,1585320401323032608),(126,14905419600110310195234),(136,1080993118353195051),(137,11437526317883843862569),(140,1585320401323098192),(141,702640713217318993),(142,102816149790865),(144,188022394642502),(147,188022327492678),(150,188022394642514),(151,1558295504352788506),(152,71946493676244855658828510660783128590),(153,183623811153934),(159,14429921343),(168,183623811121166),(173,183623811153990),(174,777516413555760094553181634604),(175,1342130966965354539),(176,842269349196808334),(185,73148646149317538956542123),(191,14020966698481713848352),(194,1026919682966642856),(196,1067478468093370536),(198,129206173704365),(200,1058448728514699406),(209,57128349699393020943892622),(217,13577348635934796931113),(226,1914089222441812010),(227,1414163272303001626),(231,1085492866602901649),(232,15369650290),(234,183623408467982),(235,129208119910575),(236,1121493625538412688),(239,837755302798901281),(240,3383358),(245,1121523315976298665),(246,34088081948701),(247,2312442300355490579888528234397714),(253,436899747295903776),(254,8929264565456276480169),(259,436897546527768605),(263,4243188036150737166368),(264,1094503916833038551),(265,103916131229862),(266,1103507265045233832),(267,3383355),(269,66498742218954119836795020),(287,544998782736515128),(297,9003105606939157643476),(301,277331515939561726010775109666),(303,1094477526137757862),(305,1414163272303001642),(306,1414163272302936090),(307,12322934004627232448526),(308,32438948806682),(310,1121521666105204940),(336,1414162722278776874),(337,1072111691360831840131811246127),(339,8929210523360460988570),(340,34088619008050),(341,522467590057451549),(342,73450729886136926427529384),(343,4169401058204483706912),(358,508965588342104106),(367,53332153016352),(368,62126433886240),(369,102265050865722),(372,1504258905759424519),(373,544999332492329016),(374,262473513392659557448776220706),(377,1035946675981140168),(379,14765744211),(386,981863890114265121),(387,1094503917571219657),(388,1094502817254269082),(389,1094495120404390089),(390,1053965467771551777),(391,3473467),(393,4464634545524142047294),(398,100957481266341228285886534),(401,11476926618),(404,3539006),(405,102816284008602),(409,3440702),(410,436897546527703069),(412,175925820325920),(413,3407934),(414,129207784546474),(416,2842686),(417,981870490875019297),(419,3506238),(420,1286289),(421,3121214),(423,4888496505947908896461906078269472),(424,1094477526070583450),(425,175933739196472),(427,202317723664401),(428,3473470),(429,55497419007053436558229601451265015874),(430,32342381650910976496189482),(431,436897547735777312),(445,3948017612971301003293),(446,1441214006319906845),(447,436899746759032864),(448,1441214007192444960),(450,3959832618),(453,1657391190909968401),(454,601708682971479263127449272524),(458,508965588744929342),(459,12470404365078758055954),(460,15101288593),(466,16617317571325240029249762260622311458),(468,1094498968896454834),(474,1080983763846643793),(477,119861331804371),(478,522480785270915134),(479,133605831123122),(480,279807395206457740615961870370),(481,4169446096400049102880),(482,1094503917571219669),(484,36574286124865180886564896),(485,53330005327897),(487,32438814507037),(488,4464634545523806371902),(489,63778922922046),(490,12483674158),(491,544998783004950588),(492,32989308665882),(505,123314123386405014953541657),(506,66524144861216),(508,1099011912292032595),(510,1080947483117223969),(513,508965585926094865),(514,102265117949968),(515,940939005888303287318314573850),(518,12322934004627232448586),(519,481918149437308975),(520,1657386792460812368),(521,1026942225773822109),(522,1117015867454570701),(523,1080992568462647392),(525,508965587134169136),(527,2028481148842970340620963707944994),(528,6863017558368784269427),(529,62126366777376),(530,279249568330498086),(531,1396207701826396210),(532,463901001410535438),(534,3959816224),(535,1013422079767593006),(536,31133049948863736691679246),(539,986403780672307293),(543,1585320401255899168),(554,133603280773303),(555,15369773168),(556,32989308600346),(558,436883252675215389),(561,15772385499),(562,544997681010171936),(564,1711489367120158827),(565,1121523314097250473),(566,4169450602750603026464),(567,8486322008206566809616),(569,522470889196339260),(570,106394622413788640529014816),(571,981870487184031777),(572,4243192539750364536882),(573,11806425148020893351983),(574,123159731896353),(576,1080993118353596618),(577,517946946456313882),(579,4464621029226359275576),(580,614091407762758516924031156284),(581,12618608894186114187351),(582,1585320401054203933),(583,106394622693016218626695200),(585,544992735422562360),(587,11878752288),(588,123155839647777),(589,1634868794323861564),(593,194620672491619),(594,436897546527571997),(595,194621209395299),(597,15705358563),(598,16242229475),(599,16242262243),(610,18777373921608059924081185396179214370),(613,4169446096402129764412),(614,22952984643),(622,127008761364646),(628,96218006110353),(631,13282160193960348811304),(632,13282196222757367775272),(633,891425031574052344718489354278),(634,11585073225236054728730),(639,30789479956497),(640,2271877479334687806636249575604240),(641,1067464173972308110),(642,1117024664621220008),(644,96218006036507),(645,66196141802114400809312288),(665,10738704399),(666,1445717609303212064),(667,1053921485226065969),(669,14429831231),(670,4464630029828543979545),(671,1925349),(672,131957301805228),(682,15772434607),(683,235851150450758),(687,14020043460559512240179),(693,133056007389296),(699,133596770164765),(706,13724918087124272185396),(709,792724803412279342),(710,8855495625552529277082),(711,1117026313418735794),(714,460557219744133765645136773152),(715,837748702038335546),(716,1441214007125409839),(721,1121530463204868153),(722,100953940049993600305070094),(723,96722588789153246166351904),(724,106394400998800067811573792),(726,15200626076826045120544),(727,12655011433347421765657),(734,36271648796553706417479720),(735,68916852234211894783967389),(736,1585329197751664672),(741,1751936541212688390),(742,133057081180274),(743,14315123789751604543522),(744,963869287847886934),(745,1823994135250616326),(746,14315123789751940145186),(747,15089887040847405711394),(748,15532622414913680629807),(749,8302030249096155398316),(750,2810167),(751,3547451),(752,12987588775371487281240),(754,2028448957264014187371642338213922),(756,34088887386144),(757,3547417),(758,132503634378810),(759,3350811),(760,3514653),(761,297137347494716231541116469282),(763,14499591230488700059682),(764,14647165183078376472610),(765,14794739135668052885538),(766,1089991520709853371),(767,3187043),(768,136351656902713),(769,4464630029828477091865),(770,8412557569709665632398),(771,3186987),(772,91276187042908412123127846),(774,3350827),(775,270241818984316945),(777,4464548965584940433470),(778,188029843734615),(779,3547439),(780,1121523865060548665),(781,1094503917571195046),(782,1950092727270432806),(783,15772115122),(784,3252585),(785,1585320400987529296),(786,8855495625550381531290),(787,2548015),(789,3449175),(790,3547447),(791,13872496542212252172313),(792,3350841),(793,1089956879851757596),(794,1116992773615460380),(795,1117012562409168989),(796,11806461172968749006865),(797,6973675500414187045006),(798,842272098311438490),(799,777501306706093033125370069039),(801,4243165518152533000218),(805,3547457),(806,8412701696994047139994),(807,12617998369),(808,34711779049106740402409148945044988408885317853218),(809,11142617080943813640206),(810,34088618950688),(811,36574286084318489246695449),(812,15052993570294320398402),(813,11806353090426855424025),(814,14942313105852063088706),(815,1540294300586926150),(816,1711434386572542012),(817,12215238702),(819,11806425144171730042905),(820,3039294),(822,3022910),(823,3514703),(825,36574175408367542355755040),(826,1058442131310518414),(828,2271889873848535090615370251567138),(830,508940846511808544),(832,15089945614031377539106),(834,522480784197009458),(835,34088887451680),(838,3514715),(839,1044962122311065775),(840,284754017687187866719888007194),(845,11806461176816637050897),(848,133605831188693),(849,122408203798455938494070850),(855,120960977576123),(858,127005875372207),(860,208914994790459),(863,2974017),(864,3416427),(870,120960977207450),(871,297140974714950986839901093940),(875,931042135182631542382517485616),(876,1026942225639629000),(879,13208332681419566800943),(880,3416435),(881,3449203),(882,9150233632238566301712),(884,1099011915513651410),(886,127006881923177),(888,12483764403),(890,120960977207453),(892,11806195462790361382941),(893,8560329705972183711912),(894,131951059804241),(899,284383374390356128959444418741978210379772631227629602),(905,15772016806),(906,63140763971218915807341201539184787522),(908,1558298803491651610),(909,1121529911972389045),(910,2454431560583041301546289728946210),(959,1094503916765667511),(972,14905419600110645796898),(973,13624410257),(987,4169401060403506962464),(998,8265105217604838694970),(1061,1094495120471548102),(1062,95667176218673),(1063,1504264404458881094),(1066,14698151951),(1067,3383655),(1068,1040432130981970062),(1069,9150621011627119288416),(1070,9150621011629736509529),(1071,1657452763561164848),(1073,3449209),(1074,36574286196933771651383344),(1075,3088753),(1077,1094503917638443206),(1078,3383599),(1079,12215238719),(1080,34760196396652087829258272),(1081,1657386792527921199),(1083,13872496542763753201752),(1085,297137347494716228791800496162),(1087,15772434541),(1090,14698561738),(1091,175925820325936),(1092,3481959),(1093,1842027227269890082),(1094,127558851551271),(1095,614091710584585833374241325254),(1098,1058448728514674830),(1099,91277699689437103546294314),(1100,103366643630123),(1101,95667712679960),(1103,1441214006924009504),(1104,8855419025868775497821),(1106,1080949679992578107),(1107,175925820260384),(1108,12483739711),(1110,12483674175),(1112,1396182408629731366),(1113,614054529363309102598229131288),(1114,3579064714900986708000),(1115,12282175574),(1116,1121523315976364201),(1121,1116992772810154000),(1122,792356585258722878209776803872),(1125,1441184870067208224),(1126,3514721),(1129,3481935),(1130,3449143),(1132,3383643),(1134,3416379),(1139,3481903),(1141,1504264404458881038),(1142,1657386792527863855),(1143,3383607),(1147,3383639),(1148,3088727),(1149,8855495625551455412394),(1150,3247018815225808371782),(1151,129758144454826),(1152,123156980039743),(1153,1094503917571096746),(1154,2892119),(1155,3416445),(1157,1117015865104793657),(1158,436899197540089888),(1159,11745362074),(1160,133606032556210),(1161,16309330098),(1162,12617998514),(1163,2892079),(1164,8929210537654179291290),(1165,981863890114289680),(1167,1094504467595583658),(1168,940945655496914586780666634288),(1169,3383631),(1170,3416411),(1171,3394610784962907553862),(1172,8929260079443331440723),(1175,1035930179346415677),(1176,95667981099054),(1177,13208413754460270542886),(1178,8634085096041432768608),(1180,131951865233469),(1182,3481969),(1184,9150548926544216793134),(1185,123159933321309),(1187,131957301846188),(1188,133055739773139),(1189,3383659),(1191,36573585121569330707267641),(1192,120410080493651),(1193,8486511180284925698087),(1194,3383667),(1199,103366643761203),(1200,93698687838145130294239270),(1202,102816753819802),(1204,123707676123293),(1205,931005871798895159290219675704),(1211,91277847263391892178780174),(1212,1117021357562339383),(1214,1008927826727501980),(1215,136349642858551),(1216,9150639005139001606187),(1218,9150593952648576835612),(1219,916150591401302634678472015922),(1221,120960977617083),(1222,123314123386407213708361757),(1223,13208332681418425950255),(1225,1008885488952279121),(1226,15772434587),(1227,15369691160),(1228,11806461176817576706080),(1230,120960977551547),(1231,13651108582383788974135),(1232,4169211886128809115673),(1233,123155772080189),(1234,3481963),(1236,106696226868557072286023736),(1237,96218677321870),(1239,8929210537654111912079),(1240,1080987065535823905),(1244,1491007),(1245,131953073455153),(1246,131951059410991),(1248,1711429987989159996),(1249,206716307021912),(1250,1094495120404332698),(1251,1657386792460615728),(1252,3449191),(1253,1008923974476701785),(1254,11812593824),(1256,120410617782426),(1257,1080963428250878096),(1258,1026944424662982860),(1260,1026944424931451080),(1262,13872496542762007986201),(1264,1008926170479853643),(1265,833265998702682264),(1266,96722920708921345050009632),(1267,1914089222441615402),(1270,10738679953),(1275,1094477526070542490),(1278,34155991687202664580775968),(1281,123705394077838),(1282,15100756113),(1283,134702859387036),(1285,14564376775),(1287,8966198612941531087050),(1289,1080957378722119729),(1290,842273747780321434),(1296,436899197137535038),(1297,247617327739620402908436430882),(1298,127007620407462),(1300,14765744338),(1301,1441185969377378333),(1302,120409141239986),(1303,123709353738286),(1304,2434178864865653283477311055216692),(1305,1630365194696540234),(1307,1062978719843696715),(1308,15052993577442286829634),(1311,3948044635120968810538),(1313,9150368735829206351897),(1314,1693419987324829721),(1315,851283146058317978),(1317,3579078226248215167008),(1318,1099011914909311159),(1319,1085496717980573866),(1320,14698561741),(1321,13577312604388663763017),(1323,120407261945998),(1324,32644576194296693221752861),(1325,1585329197751697440),(1326,8486331036855090684078),(1327,1657386792527921249),(1328,102816485294234),(1329,1094503914618151066),(1330,1085494518957400233),(1331,1585333595798052896),(1335,4280058990355221512224),(1338,1121529913046130869),(1340,226507180834876),(1341,10335928353),(1344,12323339334091656667223),(1347,810743601982406719),(1349,136900875386926),(1350,3514711),(1352,14020070494803673833564),(1353,129207784669403),(1355,36574175471422334782791712),(1358,1044962122311319752),(1360,1950092727203282982),(1362,15839617250),(1364,1094504467595583690),(1369,145657470096019569166547312004427082432546),(1370,1117026313418997970),(1374,1080993118353318063),(1375,85771571437601),(1377,1540294300586934359),(1379,1094478076094898330),(1381,8966203116541158547657),(1383,9150404814659709632569),(1384,7895990143215137570841),(1385,74962366992199753001500882),(1386,9150688574425945243852),(1388,262473513614047507931055063074),(1389,10738704526),(1390,1414228693312036890),(1391,1666398390298886226),(1393,1085496717980950733),(1394,1630361895557636173),(1395,132502896590993),(1398,282280555164959807612756787240),(1401,8929066404873313271962),(1402,1089973926376063130),(1403,111613048217754),(1405,129205234262173),(1408,1441218408795824169),(1409,108203325485551235583762519),(1410,13208337187767973240879),(1411,1085463728604979342),(1412,123705595478158),(1414,103366643802266),(1415,123707608768654),(1416,1630361895557619754),(1417,1544801199621603384),(1418,1121529913046163637),(1419,13872496536165609562167),(1420,1630362445917298730),(1422,96218677100583),(1424,15975159617400802197518),(1426,842273747042099354),(1428,103915862720668),(1430,4243165518152533098566),(1433,1094498968359354550),(1434,96218408771726),(1435,1711431637256339501),(1436,14698152078),(1437,131957301944492),(1438,8966135553749580988598),(1439,1089973926376104090),(1441,111829881506892948957519927),(1442,247724370334842905),(1443,1040455772025569454),(1448,129206173646957),(1451,11437499272096421175334),(1452,120409074057386),(1453,96768768688283),(1454,12617998506),(1457,427413596380028176164827685574127175172138),(1458,8634098664021563957402),(1459,1094503917571063974),(1460,1094503917638443174),(1461,594245071879327059109264850984),(1462,126455515504777),(1463,121510666354899),(1464,1253439),(1466,9150566928848098377817),(1467,8265123232005697019962),(1470,1053962166686457949),(1472,14429929535),(1473,120409141239978),(1476,119857237205085),(1477,13577312603838504894481),(1480,12617998496),(1484,819754099772031039),(1485,100066027626524),(1486,133053121708095),(1490,2434178864865948503441732438204450),(1491,990912328639144093),(1492,1058470169930997930),(1494,1396214294936739878),(1495,9150639005135377129515),(1497,8892398125847945208020),(1501,9150548933144977547322),(1503,1117015863091470423),(1505,8855491099955487432747),(1506,131955691233424),(1507,1117015867252736089),(1508,1080947480969617441),(1509,8634085150470546735193),(1510,8929233021562488823895),(1511,11812593830),(1512,128104850071694),(1513,12550799535),(1514,122105972343534686463975458),(1516,1008921775722152029),(1517,1080963972637270070),(1518,120410617364573),(1519,8966176093294126874824),(1520,9150422813660022513722),(1522,9150666051479267508390),(1523,36574175471422336863297592),(1524,4169428084752198066208),(1525,11745362077),(1526,8043483056850581823569),(1527,13208413754460270682150),(1528,1090003058870198353),(1529,810742502202146832),(1530,9150675058121249792105),(1531,74961665921321318558793817),(1532,103371422700298190545748056),(1533,1116978477548707933),(1534,1499222),(1536,13651113095330339184727),(1537,8412728729038313152669),(1538,136355684065397),(1539,9150675030637351862389),(1540,124806650757288),(1541,8412557571359201657000),(1542,1089950282312196177),(1545,13872496542763753201720),(1546,36574175471421785496813593),(1547,1058449279075877039),(1548,1099011914909573335),(1550,9150666051479267631279),(1551,1711429987989159965),(1553,842273747780321437),(1555,8486186877131357364311),(1557,11437260581316103290899),(1558,981863889644150799),(1559,1040432681274720431),(1560,120406858768467),(1562,73448810996860160622166042),(1563,1612345298024849446),(1564,511804786775567017320404041085301027045410),(1565,1396179110363332663),(1566,1121521114201645228),(1568,133605361377451),(1570,96768767647783),(1572,554653358258817627955743113248),(1573,1008905284121591904),(1574,1035926881885814886),(1575,9150620988537844391975),(1576,129207784521915),(1579,34760565381073157921366066),(1580,1099011913835569335),(1584,810742502202245148),(1586,8855401009271242760281),(1588,7896044216647773003834),(1589,7895909108658951888924),(1590,594282854058195322348644794508),(1591,14698152081),(1593,614085966194320428728758779936),(1594,14942313113000029519938),(1595,11806461196059500052505),(1597,827018908129600988872463540271),(1598,846779545692618803),(1599,981886983817895994),(1601,96768768483371),(1602,1035947767103152199),(1604,8855121769051915493463),(1605,6126025544605040431963892701560870),(1606,1040455773099319471),(1607,8486466127797655748697),(1608,9150666047630171045977),(1609,9150593984536695742522),(1610,9150566911255912357917),(1611,129204428857489),(1612,11142342361366476963878),(1613,837753100084658209),(1616,131953073193023),(1619,16644964449),(1621,100615783153688),(1624,8929282597998741119130)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd62344c34b1381 0x2f1410d468b93ce 0x1aa6220808a8d3b 0x74e080810503a5) (w 0x29e2356c9a506b1 0x106a362c52b03c2 0x26c06346cb86d6 0xca236dc0e50da7)) (q (w 0x80c0f7461d8c3a 0x1b760e18b8a83df 0x109a33cc1370cf1 0x19bc1a3442783b6) (w 0xc6c34546f78266 0xd2e1a585ba8d17 0x196237fc0c90bd1 0x1962380c3e307ce))) (q (q (w 0x2b0a1b4c36906ca 0x1c161f58087120a 0x4aa385c45306fd 0x17a2095c1ab1356) (w 0xaaa386c0d10502 0x155c1a342ab8afa 0x70c216455785ca 0xd2e141834a8e1f)) (q (w 0x6ac117809b0655 0x145a388c16b0082 0x8f43ef46ad8d5a 0x1e1e19b825a8e2f) (w 0x1e2630f817115e5 0xe123d2caa10651 0x79c13447fb82a6 0xb2428887ec84d3)))) (q (q (q (w 0xedc2c24511858a 0x1c0c141834b0b6e 0x233407c47ff83c2 0x21460b88b5c901f) (w 0x162e0d681b70b15 0x214e21a897d0871 0x206a0e4c1c90215 0x11e44034861926a)) (q (w 0x1c7a3fbc8210fee 0x30c4096486987d6 0x21d6199862b03f6 0x197a43cc1b7138d) (w 0x315c3d0465f85ca 0x1ebc3cf87ab0f52 0x155c494812c90fb 0x240414f8ad09103))) (q (q (w 0x21843fb48839136 0xa7c1a347f79042 0x207c20b88729123 0x2276632881e9127) (w 0x15942b384a11251 0x2a3444080088acf 0x21f643e829f1122 0x22745e580551125)) (q (w 0x16ac2bd85669103 0x245e6888109be 0x1b8c3688bcb07c2 0x220c022833303c2) (w 0x1c425784dd10fa 0x8ac11785c300d6 0x6aa2b3c1db03ee 0x159c43ec16b0082))))) (q (q (q (q (w 0xb843d74567845e 0x17a2440c02f108a 0x1eb41fe89bb053e 0x159e2e285669127) (w 0xdbc06a87051515 0x36410747058e4a 0x1e7c02287a31106 0x2814382420f8e8a)) (q (w 0x1e7c3a287a1041e 0xb2107c09b0f5e 0x214413d82e10b8a 0xb8406489ec8e0b) (w 0x9ec04d820f0e0a 0x2274561420f90a2 0x22444498a8d140a 0x211440887ad1002))) (q (q (w 0x214413d809b041e 0x8bc0fb85670e26 0x83e03580710b86 0xb8441c889d0aad) (w 0xa7c2e2800909ba 0x9ec257806b045e 0x26bc06380c91232 0x7dc1078cb10b86)) (q (w 0x2fa22b3c09b00e2 0x1eb43a287a907d6 0x240d584dd0f46 0x31c06485670b8a) (w 0x2464257826b135e 0x1ac04d820f1962 0x170c11781f700e2 0x159e221837e841f)))) (q (q (q (w 0x207a382c9390579 0x250a37ec6fd1326 0x1482449c0a1012a 0xdec3b748a382da) (w 0x250c3e88807103a 0x22ae1b7815086f7 0x22be2a782ff0be5 0x244245dc62b0665)) (q (w 0x23342d448bd9812 0xfa404545a98c92 0x23061078230917f 0x42a0c4c4bf0311) (w 0x6dc5e148bd917a 0x23260b48a4e918f 0x32c244bc2a5112d 0xa6c37c48cf813e))) (q (q (w 0x234614f8c988df3 0xbb222ec29b08b9 0xa6c38642ed81ee 0x19e625a86788e1b) (w 0xa9a1a5c29b0695 0x26c30242a78136 0x231614f88c48c0b 0x194246bc29f13c9)) (q (w 0x5b40d346518562 0x762c8801c91b7 0x181246fc0a1135d 0x53426d46058082) (w 0x18e1f4806291c3 0x19e2471c0a10655 0xdb41e448e5835e 0xa1e1438b3691d3)))))) (q (q (q (q (q (w 0x16940a88c850fe9 0x2de00a80b682a3 0x1dba2d2c0370e75 0x1fd63e888070aee) (w 0x23c61af870b18d5 0x46e1af811b03f5 0x1d3a378c6f10ae9 0x21c07c83eb0882)) (q (w 0x23d664d87d091e7 0x2a92484c23b0d0d 0x92c3ef49118a82 0xdac1bf49198e92) (w 0x207420b868a923b 0x1c5c3d9468b900e 0x1f1411e88468e2f 0x24ae02188469253))) (q (q (w 0x264a496c23d0671 0x17a2475c13311d6 0xa0c17149358386 0x1c7638e867885c7) (w 0x1da0e4c1cb0391 0x252421c41cb85ca 0x6242934937886a 0x248c0ad41898a3e)) (q (w 0x344398451f8d26 0x752293cabf0ede 0xdac3ed493b8066 0xcb4162835a927f) (w 0x10c441c432d82b6 0x251606f8a5686b7 0x28e24a4c9bb0bd1 0x2536045808706ce)))) (q (q (q (w 0x5de131817705d9 0xca203ac2fd00e9 0x10c439b42ed8c5a 0x6e421849578e4e) (w 0x266442141b9806e 0x8ec3a749598f86 0x48c470825e92b7 0x25760db855091c3)) (q (w 0x1162495c92b1045 0x1cfa4b1c0890502 0xd7a4b3c82301b6 0x1d024b6c1fb17da) (w 0x18242e7496f8496 0x182611a82390baa 0x196e3af897f0cb5 0x10943208221110d))) (q (q (w 0xa0c0ac81e1081e 0x1d04069875092e3 0x25d6066876e92e7 0x25ee3ec84a10fad) (w 0x2b9a4bec3e906bd 0x49a4c1c4e90046 0x22241ac49899176 0xf1418382da9323)) (q (w 0xf16220837e860f 0x28ca336c66d0aa5 0x264e40f881d10c2 0x20244178c010ff1) (w 0x1da3fcc4b90966 0x108c40f480987d2 0x70c38649998fa2 0x269e0fb83a89337))))) (q (q (q (q (w 0x190a32bc9cb0cad 0x2c0461c4643810a 0x83c13c49ab8b6e 0x23045e981a10136) (w 0xa7c5cd87670ec6 0x15241a541a18536 0x69a4d6c42d06fe 0x106c3bb4497892e)) (q (w 0x10ec21a8b889367 0x3243cd8526936b 0x3640368972936f 0x270604e8434937f) (w 0x272e3b7843b1712 0x2b7461a49cf8b8a 0x21404d82e30ece 0x31bc01d876d018e))) (q (q (w 0xdfc2ef80c90a4e 0xdac0d089cf0652 0x17143b785c30ef2 0x26de2e289b693af) (w 0x1de41b581a106fd 0x26dc2e2876f0b86 0x6b40db809693b7 0xc943bb841b012f)) (q (w 0x9c01089db1712 0x170c3bc836b0342 0x273c4edc5c50ede 0x31c321876c93bf) (w 0x26fc01d8c6f0ed6 0x277c1bf80c90a4e 0xdac4ed89d70ef6 0x1de42e2876f0342)))) (q (q (q (w 0x6344d941a18b86 0x1340258361035a 0x31c085801700fe 0x25cc01d825504ae) (w 0x1dcc06480d90a4e 0x170c3bc85c50ede 0x474390407f8342 0x6b40e180450ece)) (q (w 0x1de415f88d70672 0x4760d082330b86 0x17143b7807f0a6a 0x181203fc5c30ef2) (w 0x1d9c0c6c763049e 0x1fc14d829f1736 0x1fe4e781a10ee6 0x76c10782250ec9))) (q (q (w 0x1c643b6809f0c7a 0x1dbc32088ef11b2 0xc540d082330b8a 0x1c6208ec11d00fe) (w 0x259404f876d0682 0x6842e2876f023a 0x2e6a08ec07f062a 0x6843b9829f031a)) (q (w 0x9564db807e831b 0xa64107807d13c5 0x9c0108275018e 0x2144b2863d00fe) (w 0x6840c68255023a 0xa6c4db868680fb 0x1fc03e82e30ece 0x18d203ec1a10466))))))) (q (q (q (q (q (q (w 0x1df415c896f00d6 0x2854302407f80fa 0xa7c5cd87670ec6 0x9c01287730536) (w 0x6dc4e68044823b 0x192c06482b9035a 0x1f431a83290d0e 0x15341a68514831b)) (q (w 0x138449981530a56 0x325c3ba80970eee 0x1c840868125007a 0x1df40d681c3179e) (w 0x1b040f086d100fa 0x1fc1ac88890676 0x1fe0c683290c96 0x192c15c806b12dd))) (q (q (w 0x1fc02281b70652 0x1fe0c6807d0efa 0x2f4c502810113a5 0x1d9c3b1809b0c0a) (w 0x172403f829b053e 0x1fe2a1807d0ee6 0x5ac04d8a610c09 0x68606c8caa831b)) (q (w 0x78429486d112b9 0x5c413a80250a46 0x9ec171841b0eee 0x9560db829f00fe) (w 0xd7a0d0c1a10edd 0x95e0db829f0ce6 0x21dc002809b1131 0xca430b821f047e)))) (q (q (q (w 0x1b5a1a0c1e10de6 0xda444584ed0492 0x1b4437983410756 0x1dec319868503c2) (w 0x1da43b0877108aa 0x6dc14f807d0efa 0x24540ed828d051e 0x1fc13d825505c6)) (q (w 0x1df432783f484ab 0xb8c12a876500fa 0x95603f827b036e 0x9543b1818d05c5) (w 0x1d8a03fc77300fe 0xb8a12ac767031a 0x2f521a0c27b08aa 0xbd4216868718ea))) (q (q (w 0x27dc16d80450ece 0x474190839d10b2 0x10d45ec80270042 0x1dcc21d8b89013a) (w 0x743b487610ee2 0x1f43be85c70ede 0xbd603f87790682 0x1a1c29688dd16c5)) (q (w 0x5641a5833b085a 0x27dc3bb80450ece 0x8408e832510b2 0x7410f8771004e) (w 0x1f43be85c70ede 0x1fc3bc83410ab6 0x142a08ec09d05ea 0x4744e2876b07d2))))) (q (q (q (q (w 0x1de42e3876f013a 0x47603e877d00fe 0xc86343894f03f5 0x1f43be85c70ede) (w 0xbd403f87790682 0x95217ac11d0eda 0x9563b9829b053e 0x1c403586570e81)) (q (w 0xbd431985c704f6 0x1f43be807f0ef2 0x224c2da434d84aa 0x255413a85290e06) (w 0x12bc2b281710a46 0x76c6058a65093e 0x18cc3bd834d122a 0x1dbc00e825505ea))) (q (q (w 0x1de403e877d0b8e 0x2d721a6c77300fe 0x26d21a6c34d02ce 0xd3413d86611126) (w 0x171c3b781e10e06 0x1f43be807f0ef2 0xd3612a82f50ef6 0x1fc3bc85c71395)) (q (w 0x1dec03e877d07ae 0xd34171825505ea 0x1f41eb877c85eb 0xc843b6434d84aa) (w 0x1dbc1a6877b023a 0x1de403e877d0b8e 0xb8a08ec25500fe 0x107a190c27b04ea)))) (q (q (q (w 0x6c40d7824514ce 0x7842f486870d26 0x21640228321023a 0xbd401280270042) (w 0x1da43b08771003a 0x171c3b7807d0efa 0x9612a807f0ef2 0x9431a82550d0d)) (q (w 0x2bdc429411d80fa 0x9ec17186af1126 0x1dbc21d8b89023a 0x47603f87790b8e) (w 0x1e641a78b190cb9 0xcec1fa86c1035a 0x1ddc0fd83f107ee 0x54c0b58171008a))) (q (q (w 0x1df43b487610ee2 0x1d9412a85c70ede 0x47403e80250c6a 0x1fc3bc82e3051a) (w 0x1a1c171827b16ba 0x95403e80250c6a 0xaa40ed8c34804b 0x1d9c17186910ef6)) (q (w 0x1db44a180850136 0x1dac3b28635018e 0x26fc0d0803b18de 0x95401280c90a4e) (w 0x1fc3bc85c70ede 0x2224187402580fa 0xc440a7850480fb 0xbac1d885b480ff)))))) (q (q (q (q (q (w 0xae444586590b02 0x13ac0f087030c82 0x4760f086d10a9e 0x44e194862d0225) (w 0x53e5a383dd1665 0x2c34302816b148d 0x10041cd82f28343 0x1bc42d5425585a2)) (q (w 0xbd6613881a85e7 0x1d8c3a2853d0f61 0xc8633087b08623 0x307c48c85c30fb5) (w 0x252c32587030582 0x31fc0ef8b110d92 0x54c0b587d90ece 0x1041a081ad10b2))) (q (q (w 0xa6c20c806b179e 0x1c4c09284af093e 0xd721a6c9b9024a 0x18f40a9821d07f2) (w 0x7dc22a809b13ee 0x112425487ab0636 0xd343b188ad0f5e 0xd364dc829f093e)) (q (w 0x22b43d78071134d 0x1c426e434f853e 0xd341a7835d824a 0xc421a6c4191372) (w 0x1eb42e185c7178e 0x1e7c1c787ab0996 0xc4649887630892 0x21440b88ba91815)))) (q (q (q (w 0xeae3d381230c3e 0x13741d5806b0621 0xa7c1a6835d115a 0x290c23c431180e2) (w 0x1d1430f81db041e 0x22b4038879f00d6 0xc44257849f053e 0x12bc0eb834d0ab6)) (q (w 0x2c1a6855b0622 0x12bc1ae41d7853a 0x24438983510623 0x2c1c394434d824a) (w 0x7541b480350fb6 0xc2f782e702b6 0x19bc34680a9011a 0x2c441c483910d8e))) (q (q (w 0x10442c8153147e 0x1f6418d8c8d093e 0x1f2c3e98783024a 0x1c4c03880090536) (w 0xe0518125069a 0x220c46680d90115 0x2c4458786c71202 0x1c40a9849f003e)) (q (w 0x10642ad89f7069e 0x22b4048806b0e8a 0x21c201ac29f0f56 0xa7c3cf89011106) (w 0x1ec412586028153 0x1e7c3a280a90b8a 0x298c01a40a9853e 0x1c9406a80a90f5e))))) (q (q (q (q (w 0x1ac3a280710692 0xa7c00188ad0122 0x86a001c9b903ae 0x28bc587806b002a) (w 0x22b43d1809101c6 0x38c5f54035853e 0x110401a834d0fa2 0x75c4dc80030876)) (q (w 0x31a42ca40038536 0x243c03583490192 0x2c243e880710012 0x22a4047829b0082) (w 0x2a6001829b0fae 0x1c4c5e380610fed 0x75e0ed822f041e 0x9e216bc2d7064d))) (q (q (w 0x2c3c4fb806b03ae 0x1c4048804102d6 0xc20c80a91372 0x75e07484e88153) (w 0x68a173c2e51659 0x26c5868279045e 0x2c054804102d6 0x7cc1d441a3853a)) (q (w 0xd360738bba864f 0x22c34988f70241 0xb9420c8c7f18d2 0x1f5c45480710012) (w 0x68c05481df0006 0x2f9c3ed40a98536 0x1f7c5dd89190b8e 0x1f5c45480710012)))) (q (q (q (w 0xa6c05487d10006 0x2a43e885c50346 0x22a4035829b0346 0x14a429240a98346) (w 0x1eac48381710b76 0x49c18a831b0cf6 0x1e7c172838f124e 0x24c445687a90a76)) (q (w 0x2a414f87630892 0x68e001855b095a 0xd3c4fb81710955 0x22b414f86630f5e) (w 0xc20c81a3069f 0x2a4456809b0152 0x198c038879e8347 0x110401a4351853e))) (q (q (w 0xa7c05486630876 0x83c19040358346 0x1eac57d861f04f6 0xb9c33d831b120e) (w 0x1ea41728663024e 0xd3c1a8838f053e 0x2a445681a30122 0xe01a84190006)) (q (w 0x157401ac6ef0ffd 0xa8428983850d02 0x177c18789a50a56 0xa6c14186c50652) (w 0xa6c34080348153 0x1574518854e806b 0xa8428983850152 0x177c18789a5127a)))))))) (q (q (q (q (q (q (q (w 0xa0c36283b70652 0x14ac1a583310536 0x68c17f8ab28347 0x106c2a782390662) (w 0x192c187893d110e 0xa0c36283b70652 0x68e295834b0536 0xa86337850f02b5)) (q (w 0x107402d8121072d 0xc0415085691466 0x20cc3f9865905f6 0xc3c4d28347151a) (w 0x1b141db833b0dc2 0x14ac1a5829b0506 0x21ea150c6770fbe 0xa841658ae50942))) (q (q (w 0xd2c18789a50a96 0x1f7c29580350d02 0x20cc0e08797037a 0xa841b483948543) (w 0x1a0401a81e709ea 0x1fcc3cb81a30152 0xedc19485df1066 0xd2c14d82830d8a)) (q (w 0x2a63ef88430a56 0x2a411a81dd0449 0x1f7c14d83290c5a 0x6b402081a68153) (w 0x1bfa150c98102a6 0x320c0d684e90536 0x1f7c13080850e7e 0x2c2441142cb9302)))) (q (q (q (w 0x1c342f4877d01b6 0xb2c15080410536 0x1f7c13080851302 0xa861258c1484c3) (w 0x9ec2a188e31101 0x204c14d87dd04e6 0x2c343d742cb8006 0xb9e14d87dd053e)) (q (w 0x20ec42482a10eb9 0x10442c806b041e 0x9ac3e380711006 0xa7c173829d0f5e) (w 0x35c165829b0fba 0xc47188128543 0xa6c3ee829f0f5e 0x2c3413581a68597))) (q (q (w 0x20c40f880410392 0x35c165829b0fba 0x35e5ce82a1108a 0x35e06b829f0f5d) (w 0x24720f8c03b0da5 0xabc3d7426b81ae 0xa861fd824b01b2 0xedc17f83630e39)) (q (w 0x124c1af820d02fa 0x1a1c006865505d6 0x11fc06b87f10f2a 0x1d741fd824b01b2) (w 0x2112006c75d0542 0x36413542a18b86 0x3442482a10eba 0x3600685cc84d7))))) (q (q (q (q (w 0xd6449e85b311d9 0x211417080d70f5e 0x1d7406c87af001a 0xd9c32c400d84d6) (w 0xfcc0fd835f087a 0x9ae1a388cd087e 0x91e0d882470ca9 0x34165c5c71041)) (q (w 0xb9c33e884485cf 0xb9e01780d70f5e 0x212400685c51041 0x363ae82e70496) (w 0x35c3d7867d0ad5 0x185426d42e7805e 0x8f403587c68643 0x1714173800d1092))) (q (q (w 0xd4633c859c85cf 0x341aec0e518dd 0x1dec06f8b9086d3 0x9ec14182910fba) (w 0x35c2f48389801a 0x1cf40da8391805e 0xaf21cbc7af0692 0xda439e81b50b52)) (q (w 0xe2401787af01ae 0x20841cb877b08a6 0x17c403a436985ce 0xd1c252870b0d0e) (w 0x1f7404483ab88a6 0x6d439e80e503e2 0x1dec1b488130722 0x1fc43ca8389072e)))) (q (q (q (w 0x20843d780d7105e 0x3600682e7005e 0x2faa0f8c23b0ca9 0xda600682e781be) (w 0xe2600688310341 0xe221c8c5b30bd1 0x8c0eb43898136 0x208401e8497001a)) (q (w 0xbc006836b181a 0x89a01ec3890fba 0xfe63e38397847a 0x2fd45e7868f021a) (w 0x271c20881ad09be 0x24f4424800d01ae 0xf442084af061e 0x1f7406b83290c5a))) (q (q (w 0x904113403d8712 0x1f74017842c8803 0x92c19c43898712 0xe240d680f08823) (w 0x3401e8041001a 0x3c61b5870a807b 0x159a20cc3ef0241 0x35c1e2441d81a6)) (q (w 0x824343441f805e 0x10f6340888b0d8a 0xdfc1af83011472 0x271c1ca81370fe2) (w 0xbc42081e10da2 0x11e63ca882f01ae 0x305c07e82850fb9 0x151c2db827b02fa)))))) (q (q (q (q (q (w 0x344178795026e 0xbc1c88550826f 0x5f606b81e10da2 0x16c436782090575) (w 0x19040be81370b26 0xd7c1d881e10e06 0x1fc463a844f08f2 0x20bc01780d706fe)) (q (w 0x5b45ad8624826f 0x57435a87dd095a 0x1a1c11a82010f8e 0xcec46e802f0326) (w 0x1a04006850701ae 0x154c2d9818102bb 0x28e430581370a9a 0x20bc3f8879518ea))) (q (q (w 0x35c1bf81e10da2 0x4de23c8543005e 0x5720bec6650639 0x16cc0c0817d0c1a) (w 0xbe4180854d0aa6 0x20bc3ca844f026e 0xd6446981e10da2 0xbc06b837f06be)) (q (w 0x107c23c85070a86 0x8f434341378542 0x1d720bec88b02bb 0x4dc42483fb06d2) (w 0x35c1af870b0ef6 0x1bc3e34137805e 0x200c09b81ad07ea 0xd7c1fd875d07d2)))) (q (q (q (w 0x806424802f01ae 0x17a42d985510541 0xdfc09b81ad0402 0x35c0f086d1005e) (w 0x80601f800c826f 0x31d432e83f103f5 0x6ec1bb837301fa 0x78432080ab0d36)) (q (w 0xda6092801c8543 0x8040d4810d07f2 0x340d6833311aa 0x170c42482a10e7a) (w 0x35c01781370712 0x2fc43ca87f1105e 0xbe165800d826e 0x3441085c50079))) (q (q (w 0x722006c02f108a 0xbe61786b503e6 0x9d201ec0b7018d 0xc540a9843508d2) (w 0x2de2958a330a26 0x1d1a06bc57d0d89 0x63209bc29d00e2 0x23545d641c98eaa)) (q (w 0x45c0ce861104f2 0x1d62100c7470eae 0x30457a850d1206 0x19bc368819b0266) (w 0xca41a381e10c2e 0x7c038836f0402 0x4dc06380330042 0x1d6c0e48745036e))))) (q (q (q (q (w 0x26c502871f0b8e 0x1240f085e28403 0xac01b81b706de 0x171c3ad81370052) (w 0xdbc01b86f68057 0x1d6c09b802b062a 0x100c3ad402b8b8e 0x5c43ac81370b8e)) (q (w 0x80406480c30056 0x6dc04d8a050e3e 0x171c3ad81c90e8a 0x171c211875a8057) (w 0x1d02024c02b0e92 0x75c584871f1336 0x171c3ad8049008a 0x1260158749026e))) (q (q (w 0xe32061c1c3079d 0x1220e4c00f08b6 0x15dc006404994f6 0x1d0414084830403) (w 0x21404e808f0e9e 0xac3a487470092 0x2234455402b80e2 0x239c46984df033a)) (q (w 0x10a43ab83590cda 0x26ec1b780710e8e 0xec020871f0e8a 0x171c3ad802b0066) (w 0x3114131402b826e 0x79c31685df16ae 0x4de5b3800c8093 0x25ca150c51f0231)))) (q (q (q (w 0x98a165c02d0692 0xdce0f38b57032a 0x1a121c4c5290695 0x2ee0f382690176) (w 0x207c40d86fd0371 0x20521c8c7bb0e62 0x49c1c7874f07de 0x23bc2f343cf8242)) (q (w 0x1cec01b835a87f3 0x130410a435b8f8a 0x107e2bc800c842b 0x107a214c05f04c5) (w 0x11a61c3849f0ac2 0x6e223cc09d121d 0x1c0c2af41b986de 0x1760f083d900ba))) (q (q (w 0x1f6a24bc8bb00ed 0xef2256c7d90d96 0x13ae1c784cb8afa 0xf4e223852f07a5) (w 0x4d40f3823502ed 0x111e01b846e82ef 0x32276c91f0019 0x7cc006439f873e)) (q (w 0x7d60fa800c83e7 0x32287c5890019 0x15c400645158ae6 0x14b62ba800c8a3f) (w 0x12ba254c4a90019 0x15b400644af8ab6 0x14ee2b7800c8a6b 0x321cdc39b0019))))))) (q (q (q (q (q (q (w 0x156c1d1439d873a 0xe9e2ad83a68747 0x320fbc1f70019 0x2714006453d8b0e) (w 0x153655a800c8a8f 0x322aeca630019 0x2b4c006455f8e36 0x159e565800c8ac3)) (q (w 0x322b5c86b0019 0xefc006456d8d42 0x15be554800c877f 0x3ba2b8c84b0019) (w 0x94c00640ef8ab6 0xab6156800c84a7 0x322b9c88f0019 0x283c0064575967a))) (q (q (w 0x15e658a800c8aef 0x322c0c55b167d 0x2f7c00645878b1e 0x163e60c800c8b13) (w 0x301a2c9c55b1809 0x293400645958ab6 0x97e12f800c8b53 0x322dacc590019)) (q (w 0x310400645cd9666 0xc26184800c8bc7 0x32185c30b0019 0xea400645e794ea) (w 0x180e481800c8753 0x32244c55b0911 0x156c4c346058dd2 0x7f62ad81fc8c17)))) (q (q (q (w 0xa9a30ac55b11bd 0x156c2fe42a78ab6 0x3e007800c8bfb 0x3222ac4550019) (w 0x156c467438d871a 0x18ce4fb800c8c4b 0x320b9c55b02e5 0x2b1c006464396d2)) (q (w 0x19ce2ad87888c9f 0x2bd233bc8bd0019 0x1fd4006467b8ab6 0x1a6e489800c8d23) (w 0x32350c55b126d 0x84400646af91c2 0xd061a0800c8423 0x32193c3270019))) (q (q (w 0x156c1884307860e 0x1b1e2ad87f88623 0x320a7c14f0019 0x1dfc00642f385e6) (w 0x95612a800c8d93 0x32370c9a70019 0x186c006402f805e 0x360e4800c8c37)) (q (w 0x194a0e4c55b135d 0x5ec44b455b909a 0x197435d80fd09e2 0x25742a983370602) (w 0x1fcc3cb893d11ce 0x1f6a0bdc1b71066 0xa0c3434337914a 0x28c07686908ca7))))) (q (q (q (q (w 0x241c49288dd0fa2 0x1dbc40380030676 0x1ba600188068d23 0x1222377cc951045) (w 0x27844c944898dd2 0x1bde1f085aa8de3 0x6820aec29d02b9 0x1c42c0839f03a2)) (q (w 0x30242aa41d18136 0x2984020819102c2 0xb5c0c6416182d6 0x2c4014816103a2) (w 0x10404d890f04ea 0x9e4020863b02d6 0xa604d816b04ea 0x1124144840704c9))) (q (q (w 0x5bc09540b18112 0xac4b9412b8082 0x636066802482c3 0x3245f5806d02c2) (w 0x74614e861c82c3 0x712132c1e70551 0x1e820e2c3590942 0x1f3a144c0450006)) (q (w 0x1e216bc29b0006 0x22bc2a843f987f2 0x11261ba84c4880f 0x312c262c0d90595) (w 0x1f445bb81fa8b03 0x18ee1c3851e8c3b 0x25a37fc2330ca9 0xa0c216845902a6)))) (q (q (q (w 0x1c3655e86fa88b3 0x288a38cc4a91579 0x984131471b8272 0x1d9c06987d084c3) (w 0x1f7c3e6861c8e3b 0x25f4377877c8c3b 0x203c32446ef86fe 0x1d161f484868e7b)) (q (w 0x25d23aec2b506e5 0x1dca3b0c2cb01b2 0x19ea3b2c755019a 0x31823b5c09b0646) (w 0x1df23b6cbf301a2 0x12323b8c73f01a2 0x2f44085477b8d26 0x54c58e82228eff))) (q (q (w 0x235427a82690566 0x79c19d88dd0666 0x1a2e374868a8f13 0xb4e16984bd1539) (w 0xca432083530091 0x126141829b03c2 0xb4a1a9c895095d 0x21a439842d38976)) (q (w 0x1e5612584fe8dd3 0x1eec398823b09fd 0x208a27fc02d0ea2 0x93c08546378c6e) (w 0x22d23d1c2d304a2 0x26a23d7c0d906d6 0x3643d785c105ba 0xaea3d7c24b07de)))))) (q (q (q (q (q (w 0xe3c34247c7847a 0x17a406486d28fbb 0x26e413d8bd3035a 0x8a423a87ba8da7) (w 0xccc0f088d50d26 0x37c07380e503b6 0x243c039826f0192 0x24086816b0136)) (q (w 0x5ac0d5426f9372 0x6ae02086d304de 0x243c03980e503b1 0x12bc0f58bd30136) (w 0x42c04d8a6083b3 0xb4c0ec816d0322 0x32320c8c0410356 0x1040c8812506a6))) (q (q (w 0x2c3c3d789008323 0x2ca43d687b11136 0x48c53288b900d6 0x2d640e4867b1816) (w 0x11425781731706 0xa2404f879f0f4e 0x64414486250322 0xfb411b87068323)) (q (w 0x12c41e88c1307ca 0x218c27087e90f1a 0xd6449e833b120e 0x2c32089c3330226) (w 0x7120e4c0ef0bb6 0x2a040c441d98a56 0x8de001880a83d7 0x20b44a58907016d)))) (q (q (q (w 0x22c2e186930d2a 0x1d5441a80d907d6 0x3bc035801d0876 0xb6440c8237013e) (w 0x20a425080710ba2 0x13042d484bf1146 0x1a3c626829b0faa 0x40c08384bb097a)) (q (w 0x27c0e440b78212 0x1c426085a905b2 0x2dc14d87d50976 0x4240818b99150e) (w 0x35a04fc237020e 0x14fc414891504f6 0x1654416868503b6 0xe3c2e285c7106a))) (q (q (w 0x13042d4880b0ba2 0x41c081809f0976 0x94a05bc0710212 0x3be16c84c10976) (w 0x190422281e31355 0xf5c3428863120e 0x1e34199833b03c2 0x20b41c7809f0fd2)) (q (w 0x20d407785c70b2a 0xa0c40585d10b8a 0x42408180b70faa 0xe0c5f940b7820e) (w 0x4240d681b50ab2 0x12fc25e81070206 0x2de03880b68393 0x7260db81c91059))))) (q (q (q (q (w 0x40c08485c5159d 0x39c3b54237820e 0x218c11b862f0eaa 0x2dc2e288350666) (w 0x41c2e880ef013e 0x1f52129c1030212 0x8dc07782531876 0x2dc3df83290c5a)) (q (w 0x70c41640ef813e 0x1d5406a86550b8e 0x27c1a4873500da 0x94e07780b7046e) (w 0xca432582371455 0x94c3b9809f016e 0x2dc0368764816f 0x1f5205bc0ef04a6))) (q (q (w 0x20d411e809f0ca6 0x7241fa40ef8b8a 0x27c0778029008a 0x1efa129c5c5106a) (w 0x1a1a129c25300e2 0x25a43b9426f813e 0x3bc137827b0522 0xe8a077c21f046e)) (q (w 0x117c5d3426f85b2 0x16a4137898a85a7 0x7b21a9c4bb0982 0xb4c3b9809f0392) (w 0x12ec26085a904de 0x2dc12980ef0f7e 0x20a434484568707 0x10ec1c180451146)))) (q (q (q (w 0xb4c3b9829106a6 0x130425d85a904de 0x94c05b809f097e 0x20d2137c0ef0f7e) (w 0x20b40868bef0b8a 0x8cc4e485c70842 0x1a3c62686870666 0x1efc04f84bd0976)) (q (w 0x17443ea828301de 0x40c084810704a6 0x7242f440ef84de 0xa0c04f80ef008a) (w 0x782077c26f0faa 0x27c15e8641013e 0x94e13787d50506 0x2fcc1ec808503ad))) (q (q (w 0x171c022882d0386 0x1a6c0ed82530392 0x9bc3ea828301de 0x27c08381090206) (w 0x1dcc00d80bc81df 0x32421d80a7086a 0xa0c1a583d9010a 0x1a6c3ea829703b6)) (q (w 0x3bc26084bb0b52 0x42408388290a56 0x29e05b85c7105a 0x92412283e51871) (w 0x1e342ce83d10626 0x27c19988630fd2 0x1fec29040bd89c2 0x1a6c05387d503b6))))))))) (q (q (q (q (q (q (q (q (w 0x20d405e85930b52 0x12ec2e3882d0b8a 0x41c2e884bf0982 0xaa2053c1030212) (w 0x2f63df869b03b6 0x16542e381131059 0x8dc2e28835017a 0x174404f80a70f7e)) (q (w 0x29e0818109020e 0x4345ab81ab0fa9 0x8dc2e284d7017a 0x29c412868f0f7e) (w 0xccc46a84bd0976 0x58407740a7813e 0xd8424e40a7814e 0xa0c5c887d4817b))) (q (q (w 0x32411b808104f6 0x29c02281c901de 0x1a405c40a7813e 0x32416c81090eca) (w 0x10d400d80ef00d6 0x2dc04e80a7016e 0x424637876c8037 0x32405b81070206)) (q (w 0x117c00d406981de 0xbb200dc0b700d2 0x170c5678225013e 0x41c34d81db013e) (w 0x16a43df81030212 0x1742034c4bb0982 0x92c3aa806f0242 0x41c0848103047e)))) (q (q (q (w 0x29e04f83330c56 0x2fdc1fd806f0ea9 0x41c0818109014e 0x2de41a801b1032) (w 0x2dc16e84d50039 0x6c40c84bd0976 0x2de03485c3106a 0x40c11f802917ed)) (q (w 0x6c04f81070212 0x424567883500d2 0x1a608380b70206 0x1bec62685d90665) (w 0x12ec5678069008a 0x2dc3df809f097a 0x170c08481070206 0x1a6c00e81f880d3))) (q (q (w 0x1a400d88190212 0x2de2e188350986 0x130c05d801d0f7d 0x11cc40583d70876) (w 0x6c40c8283013e 0x128417b83bc8173 0x2e40a985211052 0xf5c239843b1016)) (q (w 0x12fc25d80b70b2a 0xa0c00d8819013e 0x41c08180690faa 0x2de2e188350212) (w 0x78c1f883f70749 0x6bc28a80a707ae 0x103c21281db0362 0x1e3425884c10976))))) (q (q (q (q (w 0x6c40c809f0fd2 0x1bec41481590506 0x27c25f8045154a 0x20d408180690faa) (w 0xb7426b810d0b86 0x12f405b882509aa 0x7e434d40a78976 0x2b3c02480b98212)) (q (w 0x2094053868f0f7e 0x12f425d85c3016e 0x41c08180690faa 0x1ac3aa40498212) (w 0x17a40f380d90f7e 0x11400d8819081e 0x24c2744069813e 0x34c06d877317e6))) (q (q (w 0x41c08481030192 0x1602053c01b1032 0x27c22089ad00da 0x41c3ea801b1032) (w 0x12441681090206 0x206406c8996816f 0xf6c2d540bb8036 0xce421d82330866)) (q (w 0x12f426080bb135a 0x85c3208819013e 0x6c2e4882d0faa 0x31422c40ef8092) (w 0x1efc037875501b2 0x27c07780850906 0x1f54141801b1032 0x2dc4058049105a)))) (q (q (q (w 0x10f45298a3880df 0x1fa43c684b10a56 0x70400d8819013e 0x20a205bc049105a) (w 0x26b445380b703d6 0x1f5400d88190976 0x12441683470cde 0x2de04f81090206)) (q (w 0x202c220850900b9 0xa0c04f803f128a 0x1dcc06c87550192 0x2dc06d8bf301a6) (w 0x1904368806f0ba2 0x206462687d5042e 0x42408381030036 0x1a429f882880bb))) (q (q (w 0x27c02e8045036e 0x1f541418049105a 0x1be088838480bb 0x112411986f7010d) (w 0x79c0d18223014e 0x1a3c26b87bf021a 0x12f425884c10976 0x233402e87e90f1a)) (q (w 0x112c06b8835068e 0xca431686c50afe 0x20a434484411016 0x27c3ea82830a7e) (w 0x6c40c8049105a 0x1140db806880bb 0x27c29f882900ba 0x1f541418049105a)))))) (q (q (q (q (q (w 0x3240208a5680bb 0x1143478c4d016e 0x1a6c2e881db081e 0x202c3b9858f0172) (w 0x110422986410da2 0x130425d868903c2 0x6c40c809f097a 0x40c1418049105a)) (q (w 0x1743ea81070212 0x1a6c0ed806e80d3 0x12ec02e80691052 0x1763ea81070092) (w 0x1a6220852b08d9 0x2062037c02900b9 0x1a4c05d801b14b6 0x27c024882d03c2))) (q (q (w 0x153c1ba871a816f 0x1e3425885b312ba 0x6dc00d88190fd2 0x1b4405d867d05c2) (w 0x20b4037804503c2 0x1be05b809f0092 0x1124340870106bd 0x12c434385e90412)) (q (w 0x20b404f87e90f1a 0x113c225806f0ba2 0x206408481070206 0x1b1405380490036) (w 0x12fc25d88a31052 0x174024882d013e 0x6c40c84411016 0x2de1a48bf2814f)))) (q (q (q (w 0x29c02282e101b6 0x1dcc024882d013e 0x424083810308a6 0x2672053c01b1032) (w 0x29c13d8b83004e 0x206421d84411016 0x1bfa02ec05d0036 0xf8c0bf85ab0892)) (q (w 0x190438183e117ee 0x13040f081fb06fe 0x1fa43c684bd0962 0x20b400d8819013e) (w 0x41c03785d10092 0x12602e81030212 0x34c06d80b70ee5 0x41c08481030092))) (q (q (w 0x4b200dc01b1032 0x19f43ed40499626 0x1be11783a880bb 0x27e398891b01f1) (w 0x29e043890500ed 0x2205bc42b16dd 0xe1c16e83dd024e 0xca42238b208173)) (q (w 0x6c16d40bb884a 0x3be00d89d4818b 0x42a081c01b0ac1 0x6c13641078036) (w 0x42e00d84128213 0x1b62089c01b0ae5 0x6c60541618036 0x6ae00d864c82ff))))) (q (q (q (q (w 0xe320e4c01b039d 0x6c4ec41cf8036 0x82600d8c0283d7 0x61211bc01b0b7d) (w 0x6c18341858036 0x68600d81a084a7 0xba006c01b0019 0x6c041402f8036)) (q (w 0x6e00d877e8107 0x1a1c2f483b71749 0xb82136c6c50d12 0xb2456f426f84f6) (w 0x5643564297858e 0xa6c16482c507aa 0x24ec0d342d38f96 0xd1c356866f02a6))) (q (q (w 0xa7416482c50586 0xb6e2e187f285b3 0x7540ad804707ea 0xb1416183470cde) (w 0x6b40e6872b053a 0xe5c3f942d985b2 0x18b40ea81970b86 0x224419486ad0cde)) (q (w 0xa7416482c50586 0x65e16c821f0cc6 0x1f1a16cca210fc9 0xb244cf42ed8506) (w 0xf1c1084307858e 0x159c571858f018a 0x109c28a42118952 0x167c26f857b0c86)))) (q (q (q (w 0x23dc31686f3162e 0x8f41f480770d06 0x170c2e387f30fca 0x1fb425482c70586) (w 0xb621a9c7e1032e 0x84443787e30b8e 0xb1c16283530052 0x8460cb87ed043e)) (q (w 0x15c16cc06d0e95 0x1fcc3f282830882 0x1f8c14d85c30b8e 0x65c3f684a90aea) (w 0xd4c10887cb043e 0xa7426587f2832f 0xb1c16481970b86 0xb1c16484ca832f))) (q (q (w 0x1f941fd82d88423 0xd4e2e187f30b8e 0xa840e4836d0e55 0x147428c8a610ab2) (w 0xc242a3830b0a9a 0x26421d810b08c2 0xe7c16282c3174e 0x1a1c06c82d88133)) (q (w 0x1f8c04c87cb0506 0x1da416382c51442 0x1f942e18353040e 0x15b451440998b8e) (w 0x28843f1839f0a9a 0xb1c16280990956 0x2662e387e50b86 0x2643f083e9092d))))))) (q (q (q (q (q (q (w 0x1fcc3f2823d0422 0xb0c2e185c7053a 0x263a04cc197058e 0x22c2085c2c90586) (w 0x2694519419792be 0xb2416281c986b2 0x81e04c87ef054a 0x1f92150c5c50fc9)) (q (w 0x8443f942d9909e 0x171416c4211854a 0xb14161835911a6 0x84404c87ef054a) (w 0x5e456c42118f3a 0x225c13d896085b3 0x192c30b862d08f6 0xb0c08b80a50d66))) (q (q (w 0x1fbc0db82a50592 0x2192185c23d0132 0x190c2e784df041a 0x1e143f3810d021e) (w 0x14a1a9c0990fde 0x190c37d813d0282 0xd8402384df0e56 0xcc49e85510a9e)) (q (w 0x87c0cb819d0c52 0x2643f781b7054a 0x13b429480c90952 0x4f63ce830b0fd6) (w 0x1b4411181b303dd 0x4f4308886d11aa 0x57c294860706a6 0x1f9c0a9817909da)))) (q (q (q (w 0x97415280010f0a 0x8f404c87ef036e 0x1e743f6830b0fd6 0xa94113400184f6) (w 0x1b5a09ec8d50f3a 0x4f4086864309be 0x184443688630da2 0x18120afc0990fde)) (q (w 0x18ac2ce857b0172 0x14c39540b990c6 0x1b542a98361008e 0x137c03f81490172) (w 0xcc09b864317ca 0x57c0cc819b021a 0x1fbc0db82a50002 0x1fac254823d0132))) (q (q (w 0x1fb43ce87f30616 0x137c05c40018192 0x4f408681370c86 0xa9400082b90c8a) (w 0x8f404c87ef036e 0x1e743f9830b0fd6 0x1fbc2c884650fda 0x41a000c79d0132)) (q (w 0x153c29484ed02d2 0x12a42bc84df09fa 0x3fc0888424808f 0x11c32186fb021a) (w 0x78436880010fe6 0x1e7415281b7043e 0x1fb425480990fde 0x1fac4c8810a8003))))) (q (q (q (q (w 0xa9410382110002 0x8f404040018f3a 0x280c39540478fe6 0xcc01b87e5010a) (w 0x1a340ea884f025e 0x1f8c1ac834711a6 0x14e16382c50586 0x12a43f5807d0215)) (q (w 0xa9410f80530aea 0x1f2c04c87ef0f3a 0x14e00082d30fda 0x14c03ec669060d) (w 0x43e5879d054a 0xb1c16189888003 0x1f843ce82a500a7 0xb0c40440018002))) (q (q (w 0xa6c03e40b9858e 0x213c15087f280fb 0xd644e488d3014a 0xb2416282c30666) (w 0x2643f787eb0536 0x2254288410b8f96 0x56c08680330a8a 0x269426484cf03aa)) (q (w 0xccc1ac89c911a6 0x416482c50586 0x42c04c87ef0fd6 0xa741a3410b853a) (w 0xb2451987ec8223 0x1fbc14e8359134a 0x11a09ec2c50132 0x9c40d685c504f6)))) (q (q (q (w 0x76c09e816d11b6 0x1f9437187cb0ad2 0x213c199807d0066 0xb2416282c303aa) (w 0xa7404c87ef058e 0x11e088866f0002 0x2140448b090ed1 0x1f616382c5025e)) (q (w 0x1f43f185750999 0x12a4088868d151a 0x42c02387190f96 0x1f9410f80990002) (w 0xb0c0ea884f0066 0x19bc04c87ef058a 0x7243f640018222 0x1fbc16482c50002))) (q (q (w 0x3ba000c29d0132 0x28a2023c39f14a2 0x11c2b882ef03d6 0x12a45494047873e) (w 0x1f2c1c4856e80fb 0x1f421d86c9064a 0x28ca03ec0010f6a 0x171c1a087ef0936)) (q (w 0xb24162843b08be 0x2663f680010f6a 0x10d4013863305a5 0x43da8099013a) (w 0x1fba03ec07d0fda 0xb0c24b40998b8e 0x1e7414f810b858e 0x4f631584cc8223)))))) (q (q (q (q (q (w 0x12a43f68a330d86 0x171c3f785c5183a 0xb24162804700fa 0x28ca023c0010f6a) (w 0xb0c05286ab0d82 0x171c3f782c9058a 0x5262e287f280fb 0x11c3f587ed00fa)) (q (w 0x5b40fb8b5880fb 0x294444830f0f96 0x1fbc03e85c50fe6 0x1ed416482c30b8e) (w 0x1f602387eb0002 0x154c1b783990e55 0x29427088570da2 0x6dc3f582c90586))) (q (q (w 0x11c03e81490f3a 0x4f433540478132 0x1f9416282c3109e 0x1ed203ec7ef008e) (w 0x1f404cc00100e2 0xdb4573872a80fb 0x10d40538111004e 0x1d2c04e83eb01b2)) (q (w 0x1f9416382c300d6 0x1f8400087b5008e 0x1d2a052c07d0132 0x1ed406c80a780d6) (w 0x241445f41118002 0x10ec08882db0172 0x1f402387e5014a 0x14a023c0990fc2)))) (q (q (q (w 0xe02387e30006 0xc023c0710fc1 0x1f82001c0010f6a 0x29a029c0990216) (w 0x1ed4029807d87d6 0x14e04c87e10002 0x296000807d0f69 0x1cac053c0e109d1)) (q (w 0x24405288fd06da 0xa6c14f87cb0f3a 0xb0c04c87e100a6 0x14e3f282c7058a) (w 0xb0c03b88f70ef5 0x1ed403e80d3058e 0x14c3b480470002 0x11e3f280010f6a))) (q (q (w 0x1ac03b83ef0e95 0xb0c14b86e7151a 0x1c43f08003058e 0x17143f980010f6a) (w 0xe840814001808e 0x15545a3400385a2 0xb4408140478952 0x85452785c50226)) (q (w 0x50c254851f083e 0x44a029c1370ad6 0xc9c08385c5149e 0x50c25482d10736) (w 0x11c02981370ad6 0x8bc56a851480a7 0x14c0628bb309f6 0x4dc25484ed067a))))) (q (q (q (q (w 0x15da029c0470ad6 0xefc5d98505059e 0x15bc0c481f30bce 0x50c2548053004e) (w 0x11e02381370ad6 0xbbc1d085c50205 0x11c254833d018a 0x11c1cd82f080a7)) (q (w 0x173203bc05305a2 0x2f94282822f0e1a 0x13b42e3854101fe 0x14c1df82d1067a) (w 0x14e03b85c50952 0x1de02980270add 0xb5403ec5c70aed 0x26602980770a36))) (q (q (w 0x171408183dd05e1 0x1f2023c099008e 0x14c03b851b059e 0x11c45144047808e) (w 0x1de38887da80a7 0x175a03ec1530679 0x1a1c12381af0406 0x8ec1e5826b0552)) (q (w 0x161a04cc00101b2 0x33437c40a58952 0x211c17687da8173 0x24a434340e18f8a) (w 0xa7c0f086410702 0x313c1fa800a8217 0x6dc1ac88e7033a 0x1f7c58786348223)))) (q (q (q (w 0x5ea089c42306fa 0x24ac1b58a5b0762 0x119411c81131216 0x81408880330016) (w 0xd1c46683590cfa 0x42e08581e10c82 0xe600080390b95 0x1f140598929044d)) (q (w 0x42e19988d50216 0xa7c13582470bad 0x1d6c3c9882b0002 0x892088c81f1792) (w 0x1f7432787c507f2 0x8343bc87db0122 0xa2c13e82030416 0x319414781110486))) (q (q (w 0x1d6c400829f08fe 0xbe42cd411184f6 0x3282089c4e70992 0x22b203bc29b00ee) (w 0x17b209bc2d708f2 0x1ca401f8b0706d2 0x23dc349808706da 0x22b414d829d0f66)) (q (w 0xb9406487d10242 0x4f62e3829b0fae 0x13842d0886706ad 0x171414d87df1232) (w 0x1f5c07480e70e52 0x1ecc09b813d00ee 0x1f420a1c29d0536 0x4f403b814317d2)))))))) (q (q (q (q (q (q (w 0x4dc064829d0f66 0x324a09ec29b0fae 0x1f420a1c29b069a 0x50c0358c690b8a) (w 0x4dc5c08009027a 0x4f614e829b0f66 0x2463480270a15 0x10404e807110b2)) (q (w 0x4dc06485c50fa2 0x1ecc09e88ad00d6 0x52616b829d0536 0x17920adc7130621) (w 0xc0c09d83b9065e 0x144c28b859f0306 0x1bcc160807b00f2 0x23dc32585eb134a))) (q (q (w 0x4b402486830cfe 0x1f7c06487d30f06 0x7fc0a981ad0fb2 0x127c09b81430012) (w 0x24643a4807109ba 0x10442c818500d6 0x22b40928713179e 0xa6c14e87b3027a)) (q (w 0x14b2024c0010292 0x30bc10c8049070e 0x2164188818503e6 0x4940208713179e) (w 0xa7414d87b3027a 0x10e416b4049915a 0x10442c8b35004e 0x22b414e87b3023e)))) (q (q (q (w 0x1e609e829b0092 0x12408f8145179d 0xa7414d87b3115a 0x7f429d84dc80f7) (w 0x1ec09e8c2f00e2 0x22b4024811f00f2 0x12614e829b0f66 0x33448088830a15)) (q (w 0x9459c8435092a 0x226c3cf82930512 0x7c0b38677004e 0x18cc617806b0246) (w 0xa7c32781f704be 0x296203cc0490136 0x83c064852b1282 0x1eac06387631202))) (q (q (w 0x9ec31e86b5085e 0xb4416a86250042 0xa9c08282950316 0x6441d183a70bfa) (w 0x12414f809b00f2 0x218c125862e80f7 0x83c384889b0f62 0x10ec3b18c1f00d6)) (q (w 0x189451482370f56 0x3fc03d81670512 0xa7c3cf80490322 0x59c5ac8288823f) (w 0x12414f8191023e 0x47c092815a823f 0x2c940b38106823f 0x48c22a809b043a))))) (q (q (q (q (w 0x1ec08f85b504be 0x59c592407b8092 0x26c14f80790322 0x189414440798092) (w 0x1e412f84dd095e 0xba03cc049053e 0x1dc03c812502b6 0x2d6203bc07100f6)) (q (w 0x2a3432f87a102e6 0x1eac25084cf0d62 0x4a407f822f0c3e 0x1c43cf82e50092) (w 0x43403b829f0f52 0xfbc2d7812080f3 0x1ec4035889b0496 0xb9402480791182))) (q (q (w 0xa7c3d480710f3e 0x2d4503407980ee 0x9c2d480c7086a 0xd3c31984ab003e) (w 0x115407f809b0aba 0x1e403b8049055a 0x1dc195804880ef 0x21f4024809b045e)) (q (w 0x12203bc0770092 0x4fc00440798136 0x5ac024407b80ee 0xb042ac89ba823f) (w 0x1c9428980d50a52 0x19fc027864b134a 0xbc40908a250d06 0x5340a586af05ba)))) (q (q (q (w 0x259413d8107028a 0x64426e864f093e 0x1ec03c813f0466 0x1dc5b8889b02a6) (w 0x5c43d5801902ce 0x4a608f829f0092 0x27742bd857d0b51 0xb9409088f70de6)) (q (w 0xfbc09487a90956 0x2dc444d807b0466 0xa7c024817100ee 0x93c083407b823e) (w 0x59c03d87b104a2 0x47c03b8049053e 0x9e4024407b803e 0x1dc03c807b0456))) (q (q (w 0xa740058077045a 0x76c2bd85148093 0x3ec61b878e80ef 0xbd43fe407981ea) (w 0x46c1b686e880f7 0xd1a08dc04911e2 0x124194411f8092 0x4de1f580868253)) (q (w 0x288209dc04906bd 0x12a447d413d8092 0x1a1a09fc1710c06 0x1620a1c049066e) (w 0x177c46582bb026a 0x13ba02cc0490c96 0x22742f041458d7a 0x1244844149903e)))))) (q (q (q (q (q (w 0x1d720a6c75b0297 0x190419c415b856e 0x26f40f8415f842e 0x1240f041698092) (w 0x2284067808a82d7 0xbaa067c81f113a 0x1240ce416d8092 0x5e6024819a82e7)) (q (w 0xafa0bdc049033d 0x12415e418b8092 0x65e02482b88323 0x89a0ccc0490449) (w 0x12415d419b8092 0x67e0248222833b 0x7b20e4c0490451 0x1240fd41d58092))) (q (q (w 0x7ae024823e83c3 0xaa20f6c0491219 0x12418941ef8092 0x7ee024833283e3) (w 0xd620fec0490675 0x435141ff8092 0x81e00085d28407 0x1962105c0010cb9)) (q (w 0x42e5420d8002 0x85600087148423 0x29ba10cc0010d9d 0x41e042238092) (w 0x15e0248056844b 0x2aa022c0490089 0x12419a40ab8092 0x8a60248394844f)))) (q (q (q (w 0xf42115c04906fd 0x124645422d8092 0x8de0008c74845f 0xf5a11fc0491891) (w 0x12463b424f8092 0x9ae0008a3884bb 0x106a138c0490805 0x1242f442898092)) (q (w 0x17e000805e8517 0x11ca14bc0490849 0x44c6429b8092 0xa7e0008650853b) (w 0x2fa150c049090d 0x12424940bf8092 0xaa602484a4854b 0x10a156c04913f9))) (q (q (w 0x12400240438092 0xae602485a6800b 0xfca15dc0490c25 0x12432a42bd8002) (w 0x4c60008130857f 0x1b12160c0490aad 0x438042c38092 0xb1e024870a858b)) (q (w 0x23c2164c04910e9 0x12438242d38092 0xb6e024896c85af 0x24d2175c0491291) (w 0x12434342ed8092 0x1d6000807485df 0x2532178c0491855 0x12463943038002))))) (q (q (q (q (w 0xc2e0248958860f 0x91a187c0490c11 0x12433e42478092 0xc4e02489ac8623) (w 0x196a0d1c0010345 0x12433643298092 0x25e02480968657 0x47600080490239)) (q (w 0x25c2197c0490cad 0x1241d543338092 0x1242c543358002 0x3c602480f08677) (w 0x1b2a19ec0490839 0x1241e943418092 0xd3602484ac868f 0x288a1a7c0490879))) (q (q (w 0x421443538002 0xd6602484ea8003 0x25f21afc0490ab5 0x12406b43618092) (w 0xda6024847a81af 0x1bba0bec04902f9 0x12405d437f8092 0xe0e02487c68177)) (q (w 0x7621c4c0490e89 0x1244c441d98092 0x9960248264871b 0xf121cac0490f11) (w 0x12434443978092 0x71602481c48737 0x1e921d1c04912ed 0x12404043a58092)))) (q (w 0xe9e024861c8103 0x100202ec04900b9 0x12413643ab8092 0x266024809884db) (w 0x70c04901c1 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6368924221690545846916723656425478),(1,74962071826273027373998194),(2,411078048925822023393198867443441444667426),(4,1753174),(5,1490998),(6,69823768112992283472265330),(7,121510666362994),(8,1080987066341130273),(13,1049437680969285774),(14,126456119107681),(18,1277980),(20,14429937839),(21,123709487775768),(22,123155504037921),(23,8892371076209278574706),(26,2434171436923296868801944423374882),(28,1751926095852224527),(30,6936786507619185672344),(33,62128917250080),(34,1425454),(35,1058472921126355058),(36,63),(41,8265127749902600339612),(42,1657386792460812385),(43,544988887400284185),(44,8782565638935489725668479102959648),(46,8855274856800871374880),(47,30225322453892447099748358),(48,1117019163707261025),(49,36574286124867380379582496),(50,1116992769656299574),(51,65288783476248604570755208),(52,4169446099150908547104),(55,8338910223695510560882),(58,3166841946426044148029137236295895989476368410),(59,124252666609715),(60,196828017123363),(61,8486511197880870289497),(62,129207784546347),(63,136355549880457),(64,4026990640),(65,1013431426891849943),(67,1585320401054597152),(69,1585320401323098144),(75,93468018745393),(76,30226724568573834835542041),(79,106393737249296278226206736),(82,9150643533478043730034),(83,96217804783761),(84,9150639005135377670199),(85,175929981050912),(86,12765664863547799822362),(87,1558296054712647754),(88,114860719424477891580616733),(89,8855473083357954695207),(91,121510397894859),(92,1441184320109912089),(93,8486322008206633984042),(94,1013430876934242385),(95,62129386676241),(96,202317723697169),(97,508939195633606673),(98,14228750536),(101,85772108693537),(103,871582331471207838678326116464),(107,544998784414605372),(112,96723216235197071279128608),(118,114860719424482289627127837),(119,123709622509772),(120,62128916791325),(124,1585320401323032608),(126,14905419600110310195234),(129,9150643533480191475826),(131,12081004712),(132,136903762043084),(133,74962256289190363431034912),(136,4868308189156528697432612440236064),(137,113652235457531251960594505),(140,1585320401323098192),(141,554661820887268523127742324768),(142,2454451369135417437953835462361122),(143,428),(144,188022394642502),(147,188022327492678),(148,432),(149,129208052793519),(150,188022394642514),(151,1558295504352788506),(152,8782530964222715566986650928168974),(153,183623811153934),(155,12986944724889504055321),(157,53332220182560),(158,53332421525578),(159,1080993118688862322),(161,8855274910680699306016),(162,15053047625036465766440),(164,106394327572166722435547228),(165,32989040082969),(166,8855121764100623228960),(167,69823804979442338237890674),(168,100953940049995807582715918),(173,777520040665255825968759955489),(174,66524480462880),(175,3959881760),(176,121510599155912),(180,8855085703966650269721),(181,413),(182,66528238829624),(185,1360113478899384334),(187,52174531574135881641439197620817240110),(188,1360113478899417102),(189,1360112928808026126),(190,123617129618051872816644128),(191,842273747646120104),(194,98967926169768),(196,1058470170803470504),(197,175925618933792),(198,10469253145),(200,175925887369248),(203,175925887434800),(204,170428060852274),(205,170428060852262),(206,175925887434784),(207,1396146674501828646),(208,12550791322),(209,2434168959229534236064487764787234),(213,986399382491603098),(217,13577348635934796931113),(220,4169428079252425007121),(226,517973337956999210),(227,1414163272303001626),(228,170427993702438),(229,1540287703315832914),(231,69823546729544850863652978),(232,3758546982),(233,131953543487662),(234,3221487645),(235,123706803437713),(236,517976086736068650),(239,837755302798901281),(240,53332488683552),(245,66528171720760),(246,53332421574688),(247,3758546994),(248,544999334170427496),(249,100617462112370),(250,102816485367922),(251,102816619585650),(253,420),(254,416),(255,424),(256,62678270173213),(257,14942407690241203429452),(259,222653386473478),(260,1013431426757615773),(261,1824012830304206920),(262,1837523629186318408),(263,136901748514995),(264,213857293451270),(265,103916131229862),(266,7707612789455434058513330266013768),(267,3383355),(268,36272091640008665385730100),(269,66498742218954119836795020),(273,522468138336845856),(274,34156176172663297475412002),(275,53332219920413),(276,62129588469840),(277,53332488618016),(278,544999334170386520),(279,747805852612901954708832616486),(283,1824012831176761416),(287,67706708771828323725033504),(291,25841274978329),(295,66528171753532),(297,1058472920589369458),(298,1121522765482598514),(299,4464621025927287398432),(301,277331515939561726010775109666),(302,1441218407722090521),(303,842274297670320242),(304,6369290704535133238451958136061979),(305,1414163272303001642),(306,63225878478903),(307,12322934004627232448526),(308,517946396431958042),(309,1837523630058872904),(310,297140067983796383705364447264),(311,103911432511520),(312,62129588011025),(323,1711431637256331309),(324,62129588273200),(325,4026925088),(331,26391433527334),(333,63778184716348),(334,15052993577442286829597),(335,517245814935963457858698758852144938737698),(336,544997684231733304),(337,1072111691360831840131811246127),(338,66527433523256),(339,986391685038006387),(340,53332219789341),(341,4464630029828141572125),(342,4169432579003828797472),(343,4169401058204483706912),(348,11806956639300933353504),(349,544988887400505424),(350,15052993577442018426905),(351,3758489632),(352,6912933975),(353,63779258589244),(354,15052993577442018517068),(355,53331682918429),(356,8080367511959618904096),(357,123155503128600),(358,508965588342104106),(361,7895909108658951815200),(363,11806997156854105505824),(364,262473513724754998369123106850),(365,8043483056850581782560),(367,53332153016352),(368,62126433886240),(369,12483526717),(371,11745337497),(372,1504258905759424519),(373,1080959577744703520),(374,62126433763345),(375,4026990624),(376,1396148323769171987),(377,75264635327072511286788210),(378,8486511163792654278743),(379,14765744211),(385,15054128486197920202784),(386,981863890114265121),(387,74961665795205130460020768),(388,1049459124130234482),(389,96723216208173269390852128),(390,1053965467771551777),(391,7870322672225898957079418149060642),(392,62126165450784),(393,508960090381312032),(398,100957481266341228285886534),(400,12618617908535617060951),(401,11476926618),(403,8338910223695510675570),(404,96723215838844014482128951),(405,62129386946608),(406,6774587281134563412350251209130054),(407,554661820739554943553971159065),(409,481917599413043247),(410,247617326522031693658044211226),(411,1080966175620202557),(412,175925820325920),(413,91268995489841),(414,53332421509149),(416,62129588412464),(417,981870490875019297),(419,63779258458189),(420,1286289),(421,7248511035),(422,8855491099954480889904),(423,1012669108237898796818969673760),(424,511804786775564539324151757568452537450530),(425,30226724577590380878692386),(427,202317723664401),(428,544998783407841367),(429,4868347812305910135883642096189487),(430,14698094737),(431,11142617126028152455182),(432,544988887064903712),(436,1441214007192518703),(441,6369444173129812637842476311650351),(445,70730425570687812417355823),(446,1441214006319906845),(447,614085967374930066595136536608),(448,1441214007192444960),(449,1441218405239021600),(450,3959832618),(452,4464621029226963460152),(453,1657391190909968401),(454,5839142982),(456,594280740356571452454466150447),(458,52895744001403356337938458),(459,53332421509152),(460,15101288593),(461,62129588371516),(462,120410819158130),(463,120410953375858),(465,11142315338119445266446),(466,3691397158),(467,614085967375191324306421792800),(468,1017933376915914866),(469,1396182408629633049),(474,1080983763846643793),(477,119861331804371),(481,4169446096400049102880),(484,36574286124865180886564896),(485,53330005327897),(487,103372308143979643743690822),(492,32989308665882),(506,66524144861216),(510,1080947483117223969),(514,102265117949968),(515,61146921975065661993044060364001869858),(518,12322934004627232448586),(519,481918149437308975),(520,1441218405171724313),(522,1117015867454570701),(523,1080992568462647392),(524,1540297598853234713),(529,62126366777376),(534,3959816224),(536,31133049948863736691679246),(539,986403780672307293),(543,1585320401255899168),(554,103366643867762),(558,53330273763357),(561,15772385499),(562,544997681010171936),(564,97863179329587),(565,1121523314097250473),(567,8486322008206566809616),(570,106394622413788640529014816),(571,981870487184031777),(572,14698274976),(574,123159731896353),(576,1080993118353596618),(577,517946946456313882),(580,74961665939322519102947388),(581,12618608894186114187351),(582,1585320401054203933),(583,106394622693016218626695200),(588,123155839647777),(593,194620672491619),(595,194621209395299),(596,129208120270962),(597,15705358563),(599,15705333875),(610,123155503652897),(622,127008761364646),(628,96218006110353),(631,13282160193960348811304),(632,13282196222757367775272),(633,891425031574052344718489354278),(634,11585073225236054728730),(639,8264961083726608728111),(640,2271877479334687806636249575604240),(641,1067464173972308110),(645,66196141802114400809312288),(647,136905640812658),(659,123155772473377),(665,10738704399),(666,134705409581170),(667,1053921485226065969),(669,124808731189362),(670,136905641074802),(672,131957301805228),(675,986406529451376754),(682,15772434607),(687,1121511768218574962),(698,8338914727845095194738),(706,13724918087124272185396),(708,8671014676764995158130),(710,8855495625552529277082),(715,837748702038335546),(716,1441214007125409839),(721,1121530463204868153),(722,1080943082922696719),(726,15200626076826045120544),(730,1098993770350174322),(734,36271648796553706417479720),(736,1585329197751664672),(742,1017928976990388338),(743,14315123789751604543522),(746,14315123789751940145186),(747,15089887040847405711394),(750,2810167),(751,3547451),(753,120410953048178),(755,1121520564311597170),(759,3350811),(760,3514653),(761,297137347494716231541116469282),(763,14499591230488700059682),(764,14647165183078376472610),(765,14794739135668052885538),(767,3187043),(768,136351656902713),(773,916150591327488634579128811570),(774,3350827),(775,270241818984316945),(778,986405978688839795),(779,3547439),(780,1121523865060548665),(781,1058472920387731570),(783,15772115122),(784,3252585),(785,1585320400987529296),(787,2548015),(789,3449175),(790,3547447),(792,3350841),(793,842273747041992818),(795,1117015867520909405),(796,11806461172968749006865),(797,134155586125907),(798,842272098311438490),(799,777501306706093033125370069039),(801,1058473471284396146),(805,3547457),(807,846779546565034098),(815,1540294301392265303),(816,1711434386572542012),(819,11806425144171730042905),(823,3514703),(825,1058448728984338547),(826,1058442131310518414),(828,277330306866150144393750085666),(829,842273197286178931),(832,15089945614031377539106),(837,8855491120853322301482),(838,3514715),(840,1008926175781945440),(846,4868323061665964209186071452450956),(848,986405979695562867),(852,1585320401255989280),(858,127005875372207),(860,208914994790459),(863,2974017),(864,3416427),(867,1666451723256750181),(870,120960977207450),(877,102814606041230),(878,1657386792460754961),(879,13208332681419566800943),(880,8338910223695779127410),(881,3449203),(882,9150233632238566301712),(886,127006881923177),(888,7342826558471408634656740676034656),(890,120960977207453),(892,1441184320109936669),(893,8560329705972183711912),(894,131956428898385),(903,62126366654481),(905,15772016806),(907,1116994974383554617),(910,1008908581581832225),(926,1445708812874547232),(944,123155772538913),(952,1116978479159509025),(963,277331515939638287204440408098),(970,544961395582771217),(972,14905419600110645796898),(973,13624410257),(977,9187518997881440100524),(987,4169401060403506962464),(998,8265105217604838694970),(1064,15772123323),(1065,8265127745504016564378),(1066,14698151951),(1068,1040432130981970062),(1069,9150621011627119288416),(1070,9150621011629736509529),(1071,1657452763561164848),(1072,8634112177563386011744),(1073,3449209),(1078,3383599),(1081,1657386792527921199),(1083,13872496542763753201752),(1084,1657386792460615727),(1087,15772434541),(1090,14698561738),(1091,175925820325936),(1092,3481959),(1093,1842027227269890082),(1096,3506223),(1099,11142297321521979711530),(1102,8855446079355061403737),(1103,1441214006924009504),(1106,1080949679992578107),(1107,175925820260384),(1113,614054529363309102598229131288),(1115,12282175574),(1116,1121523315976364201),(1119,12987052816778924843040),(1120,1121499123901980838),(1121,1116992772810154000),(1122,96723215973965194959642656),(1123,8855491099951259574315),(1124,1085496717980688557),(1125,1441184870067208224),(1126,3514721),(1128,1360149213027319846),(1129,3481935),(1130,3449143),(1131,11806997156850347401248),(1134,3416379),(1138,277330306866150144393750110242),(1139,3481903),(1140,36574286124865179275755537),(1141,12323433926726932578318),(1142,1657386792527863855),(1143,3383607),(1145,106393515591103980252037152),(1146,1008908581313396769),(1148,3088727),(1151,129758144454826),(1155,3416445),(1157,1117015865104793657),(1159,11745362074),(1160,1080993118353457324),(1162,12617998514),(1163,2892079),(1164,1116994972370288697),(1165,981863890114289680),(1168,940945655496914586780666634288),(1169,3383631),(1172,1117024661197946937),(1174,1441218405171912736),(1175,1035930179346415677),(1180,131951865233469),(1182,3481969),(1183,1080966171660525626),(1185,123159933321309),(1186,120407060586638),(1187,131957301846188),(1192,120410080493651),(1193,8486511180284925698087),(1195,4665404862538723675837768451358734),(1197,981868287690743863),(1201,50031738830877),(1203,1117015862554853409),(1204,123707676123293),(1205,931005871798895159290219675704),(1207,702645112874147868),(1212,1117021357562339383),(1213,8634112156672665083962),(1215,136349642858551),(1217,132502896509073),(1218,9150593952648576835612),(1221,120960977617083),(1223,13208332681418425950255),(1225,896341132625904374340834295882),(1226,15772434587),(1228,8855446063958139985952),(1232,4169211886128809115673),(1233,123155772080189),(1234,3481963),(1240,1080987065535823905),(1242,909812896971366493),(1246,131951059410991),(1248,14765744330),(1249,206716307021912),(1251,1657386792460615728),(1252,3449191),(1256,120410617782426),(1270,10738679953),(1282,15100756113),(1285,14564376775),(1289,1080957378722119729),(1302,120409141239986),(1305,1630365194696540234),(1307,1062978719843696715),(1314,1693419987324829721),(1317,3579078226248215167008),(1325,1585329197751697440),(1326,8486331036855090684078),(1327,1657386792527921249),(1328,102816485294234),(1330,1085494518957400233),(1331,1585333595798052896),(1350,3514711),(1352,14020070494803673833564),(1355,36574175471422334782791712),(1362,15839617250),(1377,1540294300586934359),(1389,10738704526),(1393,1085496717980950733),(1395,132502896590993),(1398,282280555164959807612756787240),(1409,108203325485551235583762519),(1410,13208337187767973240879),(1415,123707608768654),(1419,13872496536165609562167),(1428,103915862720668),(1434,96218408771726),(1437,131957301944492),(1441,111829881506892948957519927),(1442,247724370334842905),(1443,1040455772025569454),(1448,129206173646957),(1451,11437499272096421175334),(1452,120409074057386),(1458,8634098664021563957402),(1461,594245071879327059109264850984),(1462,126455515504777),(1466,9150566928848098377817),(1470,1053962166686457949),(1473,120409141239978),(1476,119857237205085),(1480,12617998496),(1495,9150639005135377129515),(1501,9150548933144977547322),(1503,1117015863091470423),(1505,8855491099955487432747),(1507,1117015867252736089),(1511,11812593830),(1517,1080963972637270070),(1518,120410617364573),(1520,9150422813660022513722),(1525,11745362077),(1527,13208413754460270682150),(1532,103371422700298190545748056),(1533,1116978477548707933),(1534,1499222),(1553,842273747780321437),(1558,981863889644150799),(1559,1040432681274720431),(1565,1396179110363332663),(1566,1121521114201645228),(1575,9150620988537844391975),(1576,129207784521915),(1588,7896044216647773003834),(1590,594282854058195322348644794508),(1591,14698152081),(1597,827018908129600988872463540271),(1598,846779545692618803),(1599,981886983817895994),(1604,8855121769051915493463),(1606,1040455773099319471),(1607,8486466127797655748697),(1608,9150666047630171045977),(1609,9150593984536695742522),(1611,129204428857489),(1619,16644964449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x682024c0490215 0x2cc0e8410b8136 0xa40d0c7c5008a 0x18ca1d8c7c50476) (w 0x76c0f740918122 0x3fc12c85aa876f 0x4240e78b29078e 0x8ec02b88470342)) (q (w 0x29843ad827b016a 0x1b40638b591706 0xc244e8881f0052 0x10cc21d84390042) (w 0x178c31987c5073e 0x341d840578142 0x262c4e8875b0106 0xe7c038809b00da))) (q (q (w 0x5ac320400d80ae 0x9ec0748b9080af 0x1f1411d82ef02d2 0x3443bc40838eb6) (w 0x20c50283fc81d3 0xa4022806d0136 0x264036875a8107 0x1e4c4158083103e)) (q (w 0x1143e2800d1022 0x1152006c0710052 0x6d42164083854e 0x9664b7877c82d3) (w 0xa2c0ce81c31185 0x88a153c1290c96 0x24b4421422388a6 0x10ca1d8c7c30fb2)))) (q (q (q (w 0xdc0bc43b9873e 0x22240ff43bd836a 0x26c04782e2877f 0x4b4546811e8783) (w 0x72c2bd863a878b 0x12a42e641cb90ee 0xa4419a828a878f 0xf460b788fe866b)) (q (w 0x27402085031675 0xf4e23183d1064a 0x8141eac3010be5 0x1a4c0c8818b0b82) (w 0x131c2b243d78c82 0x15440c183d687b7 0x19d402241838aa6 0xfce08b819a87cb))) (q (q (w 0x8261ff82090435 0x66a10dc9530335 0x8dc07e43f98c4e 0x1cdc06d881a87ff) (w 0x100e0a985248803 0x3240368c6f0195 0x104c22f86cc8827 0xb2209c0c9013a)) (q (w 0x104c03680c918de 0x106e03687608827 0x106a20ec2e30905 0x51c009441b8692) (w 0x11f2026c04d00a2 0x1b406540518836 0x106e06a8728828f 0x1cfc141824f001d))))) (q (q (q (q (w 0x3e20d843b01aa 0x1274007806d0055 0x3e06480ef0b8a 0x102404780310411) (w 0x3c0648467093a 0x171c34e400f828e 0x2b6c00a849100da 0x51c00780c9011e)) (q (w 0x112007c0510826 0x634015403195ce 0x6dc04040ef8692 0x144077800e828f) (w 0xa0c0a3400f80da 0x120c159826481df 0x6362be86b8828f 0x2040f7827b18f9))) (q (q (w 0x8ec00780710016 0x1b401580710016 0x281406389bd003e 0xa402280c90136) (w 0x3e02885c7001e 0xc3c0aa822104c5 0xacc09880390b9e 0x185c15b8239046a)) (q (w 0x34c1a487768053 0x1ea015c47f061a 0x11ac022405185ca 0x52e141814a8263) (w 0x1b7c0e481db08d1 0x9fc4654209822e 0x5b42d882ee861b 0xae2204c24b03c2)))) (q (q (q (w 0x4340cd44138506 0x107e64680448837 0x5da210c2c11035 0x10c41c41778562) (w 0x10b40bb8338884b 0x7f446e816b0c82 0xaaa213c42302ef 0xa0c13642ab871e)) (q (w 0x205c40f881d04db 0xd40d144298f16 0x1660d780588347 0x5ca0d3c1a70089) (w 0x20ca0bdc17b118e 0x92c05c442b9386 0x8cc17182ee8173 0xa3c1a8402f805e))) (q (q (w 0x1f2414184f486a3 0x7360e686b4885f 0x7ae3ef871703d5 0x10ce3e88c930d51) (w 0xf5e1b583d70aa5 0x10d625a84b70a9d 0xd8e1b1844f01f1 0x175c15ec2bd0605)) (q (w 0x1f7a121c3630486 0xa341a8443d87ea 0x7ac17786f307ee 0x15f438b878302d6) (w 0x1ecc3e8843d0fbe 0xc3436883d6851b 0x2dc081430d8c82 0x2de254845b0902)))))) (q (q (q (q (q (w 0x7aa081c39d078d 0x9c42c43519926 0xfde162830287af 0x297a011c023012d) (w 0xc0a21ec4b5096e 0xd8c533820d07e2 0x86414385d687e3 0x7360e68044850f)) (q (w 0x1e4a222c6790549 0x2482223c0f511a2 0x6cc1b2811d0566 0x1f6c29581b710f2) (w 0x1b443e987df0fb2 0x1621b2c16b0e06 0x1f6a224c42d0506 0x35e3ef87d901ae))) (q (q (w 0x115e494823d0151 0x1f040f3823d0331 0x144a0ccc1fb11aa 0x22da0c0c1570302) (w 0x14bc29880fd0406 0x2ac38b89190492 0x1904379859d03e2 0x1f6c116816b09c2)) (q (w 0x15f43e987830fae 0x1d6c125814283e3 0x12e425b85b6845b 0x20f432f881488b3) (w 0x62e0e0818a88b7 0xae2230c3970f9d 0x8e40c542b980ae 0xce426f86188317)))) (q (q (q (w 0xb0e14182290586 0x73a230c93f08c1 0x73e16782d10816 0x22e42f383250311) (w 0x209c0bb41898952 0x1b440c1828a85a3 0xb343c8418382d6 0xed207dc0f701f6)) (q (w 0xa92043c0870d52 0x94a166c10d0dda 0xac40e4253882a 0x40c57180c48057) (w 0xe1c21b41038952 0x78c142840e8817 0x4f61c7813c850b 0xcb220ac4330f9d))) (q (q (w 0xdac52d82e5087a 0x1a82196c3e707c6 0xe32219c09d064a 0x4a431682e50412) (w 0x1bf221bc1fb1392 0x2c43bc446798de 0x8ac52d893f076a 0x47c466868d1712)) (q (w 0x5ac38181290bbe 0x11a61cb87b8876b 0x1cba235c4a30ad1 0x1672058c7210162) (w 0x79c2be8b5707b6 0x11b623c804487b7 0x11ce3ef80ed1029 0x8a6394836f0451))))) (q (q (q (q (w 0x2b0a23cc529146d 0xd1c25186a50406 0x1f7c3e7857d06b2 0x80e08f8a8d0fb6) (w 0x1120b7c16f0089 0x694022416582ca 0x6a60d48044834b 0x112092c1250089)) (q (w 0xfc02240418082 0x58e0b18044807f 0x1bea1a3c7130089 0x64c5a343598326) (w 0x11f65e7804488f7 0x297223fc8590089 0x243c02244818326 0x12462aa8044890f))) (q (q (w 0x2db2249cc970089 0x13a402244958326 0x74e0c981d2892f 0xbaa24dcc2f0089) (w 0x64c0a742eb8326 0x12764c18044829f 0x112085c10b0089 0x75c02244a597d6)) (q (w 0xd7e0c9835e83af 0x112173c2e70089 0x6c0224395872a 0x4ae09580448037) (w 0x112256cb350089 0x64c0d040a7814e 0x6861e980448327 0x1121e8c3d10089)))) (q (q (q (w 0xf5c022402f805e 0xf4e0078008808b 0x1f443ed885504cd 0x3c03942678fae) (w 0x127c5a184a887af 0xb3616e82cc8963 0x1f443eb83890fb5 0x12ee0368be08713)) (q (w 0x1f441c482a10012 0x1c5c3ef87db0fae 0xda40c942a1843e 0x8f410f812b0506) (w 0x64e0b586410542 0xc4c153835d0c6d 0xa0c4238823043e 0xda417880288543))) (q (q (w 0xca4150812b022e 0xa0c320862d0bbe 0x211c41e816b0252 0x1f7c41187971066) (w 0x10120c9c21f0326 0xb8c1f8817d037e 0xfd40b582ef0d26 0x6fe11e87830fa6)) (q (w 0x6fc150c23d02bd 0x6fc0af87d0837f 0x45c0e8415f847a 0xa9e11e87d7037f) (w 0x4821c4c23d037d 0x1e3c17dc67905f6 0x2a342c181af0712 0x47c152816d0102))))))) (q (q (q (q (q (q (w 0x1016141823d07d2 0x4ac1e98543054e 0x57e10f819302be 0xe24095c21f0255) (w 0x57e0af881b0713 0x7840dd837707fd 0x25121bbc42d0276 0x1df440a873f007e)) (q (w 0x1e5c15481ed06ee 0x79c0e443779066 0x17dc35b84f3094e 0x8d418781af0bfe) (w 0x1e5c177842d0472 0x18b430b82831066 0xffe0fd89c90252 0xffc178802903a1))) (q (q (w 0x313c094862d0bbe 0x1e5c419883d0256 0x64c2a1815f0fbe 0xab2014c507043e) (w 0x1dc0cf415f86de 0x64e2e3802880ef 0x1ca427081c302bd 0x11b20afc7d70fb6)) (q (w 0x15f44b5419f8192 0x1f5c2cc8838855b 0x5ac320823d0712 0xa601485c70256) (w 0x7244c781e7094d 0xbc42ff8211000e 0x6dc1b48173061e 0x2724141812b189e)))) (q (q (q (w 0x7ec32086170c5a 0x141c10f816b0252 0x20f441987970fbe 0x1e0c98029108e) (w 0xafc0d6841b0351 0x225a014c1290c5a 0x64e3c187d705b2 0x6a625c84b30ac9)) (q (w 0xa40e1803f0e51 0x8d40c94029857e 0x1740db82e10316 0x5ac32087d30fb6) (w 0x1d9a02ec1290c2e 0x1184078846d01be 0x1f6c014823b0e92 0x6a40bb418b8fa2))) (q (q (w 0x141c0bbc1fb0dc6 0xb660c5819383ce 0x18b421180b30391 0xb6402e812903ce) (w 0x29a16cc507043e 0x36c39482f1811e 0xe52187c7d10e3a 0x2142434389810a)) (q (w 0x32418782830906 0x8921ffc2d9072b 0x2c14476862309c6 0xfcc11c8235127e) (w 0x1e0c3e887d70fb6 0x1b4434982d907a6 0x2724094862d02d6 0x11aa243c3ff03f6))))) (q (q (q (q (w 0x173c10886a70726 0x45c08a846b8bae 0x7bc0e48239046a 0x6a41c280f702aa) (w 0x18b4371848703ce 0xf4c1ff812903f6 0x1c2e2850705b2 0xffe23087d085b3)) (q (w 0x1d6c21b806d0011 0x174211814b1072 0xd2a02ec5070256 0x324133425b84b6) (w 0x1741e9811f0cde 0xf4c21b812a84cf 0xc04090446180ba 0x8e411a82250b7a))) (q (q (w 0xda431185530a5e 0x20e40db836b11da 0xa0c230878f1036 0x1741e9859104ce) (w 0x5ac36886930c82 0x4ac003811f151a 0xc5424f8402844b 0x103436f88d10a52)) (q (w 0x1f5c3ed811711da 0x185c0b586d10fa2 0x272408f866f0252 0x4ac02e83d303f6) (w 0xc0621b83d284cf 0x14bc11a83e70431 0x110414d86230232 0x20341b588ed06d2)))) (q (q (q (w 0xf4c2c883011072 0xa0c36886930c82 0x10dc40d421982d6 0x4ac11282670432) (w 0x1741e982d9000e 0x127202ec0070b8a 0x170c02e412b81ca 0x1b7c3eb4007800e)) (q (w 0x87c38b802880bb 0x79c0bb40298fb6 0x7ba0bbc5070052 0x125a10cc1e7047a) (w 0x8644b3803f0712 0x8960bb830f0192 0x5dc133c0c90949 0x75c04e820285b3))) (q (q (w 0xb643b380d10e52 0xf4c26185070fa6 0xb66112800702ee 0x1dc4217808503ad) (w 0x4a42ef82670432 0xb641128177043e 0x1b45f088e882ef 0x1f7c3e883490e52)) (q (w 0x165a112c21f0e2e 0x11043e78093014e 0x2464980630792 0x1c5c3ef87d1044a) (w 0x88c3b34063843e 0x1c5c2be806305c6 0x64c10f87d10fbe 0x149c095876080c7)))))) (q (q (q (q (q (w 0x18e0bb806304ce 0x18e03185c702ed 0x18c3ef84650fb5 0x88e211884682ef) (w 0x119410b864101c1 0x88c0bb8063043e 0x80a070c06302ee 0x1c26185070866)) (q (w 0x1f4c07083d3001e 0x177c1b9888682ef 0x80e141864b0c5a 0x5de11e826502ed) (w 0x128c10383930ad1 0x173c0e485ff022a 0x1b8c131815501fa 0x8e411a862d0bbe))) (q (q (w 0x99409481fb0566 0x1f7c3cb883303ce 0x141c07083d302ee 0x38603180070986) (w 0x87c14640fd8b8e 0x5de2a180070986 0x229c1c281950391 0x85c09486410c5a)) (q (w 0x384031817703ce 0x24c0d540e181fa 0x656007835082ef 0x11aa0d5c1150391) (w 0x8e411a820782aa 0x8643cb8265070a 0x18b437181ab0352 0xf4c283812903f6)))) (q (q (q (w 0x18c10f819503ce 0x3f400380e10986 0x386101812880c7 0x53a07ec0e500e5) (w 0xb7423d414f8952 0x9f422241218242 0xbbc3c98c91035e 0x65611e831107ea)) (q (w 0x32441b082ff0549 0x241888195103e 0x12a42484195847a 0x65415787da8433) (w 0x8f44cc800907d2 0x87c10c814f0986 0x1f7a0cac00700c6 0x18c10c81950446))) (q (q (w 0x7e40524195800e 0x13dc1ac8101014b 0x40e10c84a90206 0x1a4c17782830829) (w 0x8640a7816b047a 0x1c03181950206 0xf8c14f4223843e 0x10b4177870307ce)) (q (w 0xa0c0b581ed072e 0x1f7c3cb88331046 0x40c11188150c6e 0x8640a78009032a) (w 0x65610f800700c6 0x11c08180b708c5 0x8640a78195016f 0x656031821f000e))))) (q (q (q (q (w 0x4a40b6862d00ed 0x43426f864280ef 0x1de2548077054a 0x1fc321814106b1) (w 0x17740cd407f8952 0x50610f810d0242 0x137c58b88f90241 0x12a41f481410c86)) (q (w 0x48611e821f07a6 0x4843e880ef103d 0x18c10c8195047a 0x19c05240ef800e) (w 0xb2c3be80810466 0x6dc06c80d30506 0x3bc3ef88471046 0x94c10c80c900fe))) (q (q (w 0x87c0038195001e 0xfa403b406780c6 0x160c2ce407f87a6 0x17d431085f909de) (w 0x6d40d781b101ba 0x5ac10080810de6 0xf4c1f783ed0506 0x1e2c3e885430986)) (q (w 0x1fc4038077102e 0x40c0ca8219047a 0x87c003806300ce 0x18dc43f834a80ef) (w 0x19c08180770fbe 0x1c03184a9043e 0x18c0ca800f016e 0x2442031c007043e)))) (q (q (q (w 0x1632033c0630b86 0x2b8c18f8077932a 0x2144a8406780ce 0x1b8c0f382690ad2) (w 0x13441ef407f83f6 0x8cc2bd83870b56 0x79c61d85650ad2 0x1b8c094862d093e)) (q (w 0x15041e840a583f6 0x24fc0db8182816f 0x29406ec7830fb6 0x3c08480b71332) (w 0x1c03185910986 0x147403f40a580ce 0x10ca03fc49f02a6 0x29603185c3014a))) (q (q (w 0x1f4407881770ecd 0x10cc007807f0fb6 0xc7c16780670a46 0xd144e04067814a) (w 0x170c052831f00ce 0x4f43e7406780c6 0x64c1ff407f8fa2 0x11da05bc067014b)) (q (w 0x12c440383050692 0x1b8c1e98007154a 0xc3c2a0806703f6 0x2141ec40b7816e) (w 0x11dc1418305014e 0x1f41c240ef900e 0x7ec37180ef0962 0x29418781e707a6)))))))) (q (q (q (q (q (q (q (w 0x1f60338007016e 0x1b8c0d484271021 0x81a05bc1e703f6 0x8d411c826301ee) (w 0x6ac0d480e10566 0x7ec31685df0dc6 0x40e0f383d30252 0x5540d8823504b5)) (q (w 0x10b410184410f26 0x2dc211843f070a 0x141c4cc83ff03ce 0x2de0b586930252) (w 0x1aec117810f09e1 0xf9c162820b0c1a 0x46419583170a62 0x6dc22088ed0c46))) (q (q (w 0x1f443e7893f00fe 0xf4c36381030fb6 0x185c37180b7001e 0x4a40fd86930da2) (w 0x130c283807d02d6 0x19c0318591000e 0x1ca2033c0630b86 0x6dc0e18093014e)) (q (w 0x24fc07881830ece 0x1f63c187db0fa2 0x199410682f90639 0xbac1ae875a8213) (w 0xa0c0c984230296 0x18c261859100fa 0x2dc052407d800e 0x1f603185c300fa)))) (q (q (q (w 0x23d406d835d0e51 0x3dc23540a58fa2 0x8e40d581a904c6 0x177c37182b3046a) (w 0x4a40fd80e10c5a 0x79c1e98507033e 0x19c0ba84c3014a 0x11e2052c00700fa)) (q (w 0xe3c2dd80af0962 0x1a3437182830882 0x47c0fd80ef0e06 0x2be0f383d302d6) (w 0xc3c05784a50d21 0x324033800702ca 0x15a2057c0a500fa 0x17bc24f808d03d2))) (q (q (w 0x2b426f82c506b2 0xe3c08c8553062e 0x1fc0db80d30882 0x1f6c3e887cf127e) (w 0x1a3437181030d8e 0x47c0fd86930da2 0x141c10f80af02d6 0x19c07f80070986)) (q (w 0x29403e83d3001e 0x18c2e280630b86 0x19c10c800680cf 0x8d42eb83f680fb) (w 0x11643c981af0362 0xa0c211842d0672 0x1a4c38180dd06c6 0x244cc816b0c82))))) (q (q (q (q (w 0x1644261807d029e 0x87c003806300ce 0x1da03ec0630b8a 0x244203bc4a9064a) (w 0xe840fc82d5020a 0x1dc25483c70752 0x87c003807d001e 0x1e03185c300ce)) (q (w 0x54c01f80970699 0x1f4436e81d90e52 0x1b443eb87d90fb6 0x20f2031c00702d6) (w 0xd2437e40678332 0x214049841c80ef 0x15a418a840a80fb 0x19c1ed80a880ff))) (q (q (w 0x1bcc10f860b08ae 0x1b8c094862d02d6 0x19e0f3800703f6 0x5ac3498bdd14b5) (w 0x1b8c2508569070e 0xf52046c1e703f6 0xc3411a8055037a 0x3ec0468265084a)) (q (w 0x1644168816b0da2 0xc0c17e82e880ab 0x16c5b585010422 0x8e42e785d7075e) (w 0x15a42b28483046a 0xa0c19c818106c6 0x1e4c41c842d0942 0x1a4c320806700aa)))) (q (q (q (w 0x1b0408f866f02d6 0x7ec37181a903fa 0x1c0f3807d05a2 0x1fc1a5405580c6) (w 0x15420b88611326 0x1b040fd86e300fa 0x18c0f3800703fa 0x250c04280a680ab)) (q (w 0xa0c189891b0906 0xb440b586d10dba 0x16e031800700aa 0x20441da8077072d) (w 0x1c02a82d100b6 0x15416886f100c6 0x1c0fe86c100c6 0x31c042814680ab))) (q (q (w 0x1bf40a8405b8192 0x19bc02d8033007e 0xc3c0cf800f023e 0x1cda02ac00700aa) (w 0x115c13240638e1e 0x9842414067843e 0x177c0b586410706 0x1de0f380070252)) (q (w 0x17143ef87170559 0x1540b586f3043e 0x1542e2800700ce 0x28cc1aa817a80ab) (w 0x1f643ed8117131e 0x4a430b87d712f6 0x7f436081fb1392 0xe12033c055000e)))))) (q (q (q (q (q (w 0x1fe0f3807d82b2 0x1fc41b81170391 0x18b402a806703ce 0x1df202ac0070252) (w 0x1dc4bf828105ce 0xa2033c265047a 0x722014c18b0b8a 0x6b40a981a5021a)) (q (w 0x4a4316842d070a 0xa22046c02903ce 0xad41f0843b017a 0x1f7c06b81eb1522) (w 0x5ac38180c9043e 0x1c3ec808d072a 0x2341ca85c50fb6 0x234020805a812f))) (q (q (w 0x3dc223405b812e 0x14ac1478406811b 0xb842328235012f 0x1f643ed81b7113e) (w 0x190402a84c30f06 0x1c02d816b0da2 0x20fc0db830a80ab 0x6a4213883e814b)) (q (w 0x29e0fd86e303ce 0x29a054c5c508ad 0x16c02a81e700fa 0xd343e84055800e) (w 0x1c02d81b7014f 0xcc408e40ad8fb6 0x1f7c38b8a910366 0x21e429580ad0b8a)))) (q (q (q (w 0x1f4c3ec87db036e 0x5ac38186d1043e 0x1c0948617011a 0x1f401540ad80b6) (w 0x79c02d800700aa 0x2a4443407d815a 0x1c0b58641043e 0x2b40ad807d015a)) (q (w 0x4a431685df00aa 0xecc2c2405580b6 0xd4c10a81e080b7 0xdd41b882390e06) (w 0xa2418882e102d6 0x1f442958465036e 0x1f643e9878300aa 0x1f601487db000e))) (q (q (w 0x1f423285c50fbd 0x12b2014c7db0052 0x75c01f807d8836 0x1c5c06087290153) (w 0x1c3ec852b043e 0x4a4368862d0b8a 0xa43ed830f02d6 0x6dc00380a6815b)) (q (w 0x4ca053c7db015a 0x30401b836f0a1a 0x17141b240af877a 0x1e0c01480ad014e) (w 0x115c19c4029800e 0x1c10f816b0c82 0x1f406340a78052 0xa1a03ec0c90082))))) (q (q (q (q (w 0x2b616283e707c6 0x113c2a481090275 0x1a04136844b0882 0x164407d8313006a) (w 0x116408f866f085a 0x2de141816b0e06 0x1bf40758467010d 0x2b4154813b0ef2)) (q (w 0x1d6c1b1806d0012 0x116405b8793107e 0x1a4c38182350472 0x1540b5814b05de) (w 0xa0c2e48591000e 0xa402a84290052 0x21e2e48591000e 0xd405bc1dd03dd))) (q (q (w 0xe6c2428289056e 0xa0c22c80fb0a56 0x4201ac16b0e06 0xac0648035094a) (w 0x68c11a80b68023 0x1e2c40b881f082e 0x66a008c02b0022 0x60008035822a)) (q (w 0x2de15b81af0362 0x564141833308b2 0x18b40b587030056 0x164400881290bbe) (w 0x1c02a80290b92 0xb3420c4011810e 0x29c2e2801080ab 0x1ce40688776810f)))) (q (q (q (w 0x18b40548010814f 0x10419d40a98252 0x115c0cd810d110e 0x5ac3208029043e) (w 0x2f600381290c5a 0x32439d84a501d1 0x87c22b80bd0152 0x442e28087000e)) (q (w 0x2a60578720810f 0x5ac32085990051 0xd402f40bd810e 0xccc1c281af0362) (w 0x2f4415883f1786 0x18b4014821f08ae 0x171404380070252 0xe41d140118022))) (q (q (w 0x103c2ea81e50442 0x8d409486170516 0xd64bd805c8053 0x7ac3e884bb1925) (w 0xa0c03b4039843e 0xe600885c30072 0xe41e98035061d 0xd600381fb1392)) (q (w 0xd403f83950071 0x171c00380390056 0x171c00840358022 0x8fc2d8816c8073) (w 0xe0c17182e717c2 0x190410f87df0e2e 0x170c02ec7d102d6 0x4202fc0390022))))))) (q (q (q (q (q (q (w 0x170c38b40778b86 0x1f5c02f811703a2 0x2202fc011043e 0x20542278575015a) (w 0x1bac02d829b0b72 0xddc39f81bb0bf6 0xca411a82390256 0x10b419c87971046)) (q (w 0xec41418459125a 0xd42558011043e 0x1c0b587030c82 0x171c00885c300be) (w 0x1e5c01440358022 0xa0c22c892d0672 0x5ac32083b10e06 0xd402f821f000e))) (q (q (w 0x1f7a01ac0110b86 0x17e01a830f054e 0x8f44bf812b12cd 0x18b403ec01100fa) (w 0x20f203fc0350252 0xadc0df881b080a 0x150c02f807f0666 0x1c01583d30022)) (q (w 0x442e38077006a 0x442e3805c806b 0x16e41738bfa80bb 0x17ea02fc16b0e06) (w 0x16c39f86eb0376 0x8e41bb805f0256 0x208c3cb8329046a 0x1164496842d0672)))) (q (q (q (w 0x5ac38186410506 0x171c02e80670022 0x5f41f8405b8022 0x1f7c3e883f50362) (w 0x5ac34987830fa6 0xa419c405d80b6 0xa8441987970506 0x5ac32083b100ba)) (q (w 0x171c02d821f000e 0x171c03e40298022 0x4401481290c5a 0x90402a83aa80b7) (w 0x47c54681290c5a 0x1760d782fa80ab 0x66a02fc88b0289 0xaec17f805f021e))) (q (q (w 0x18b402e80810b62 0x2c5c08f8a8d0252 0x1bcc11e859f0b06 0x1f4c3e887cd02d6) (w 0xd426185430f06 0x16c1e9800f0022 0x116400040358052 0xccc14181af0362)) (q (w 0x1c0c11e803502b2 0x4a42ef862d02d6 0xa4003802b00b6 0xccc14180b68003) (w 0x43ef8833175e 0x4a42ef862d0056 0xe402d8029000e 0x1d62000c0110b86))))) (q (q (q (q (w 0x10b2003c73901aa 0x23c0ef40118a6e 0xb41a4876e8053 0xcf403a808a806b) (w 0x117437c84430112 0x47c46685f10502 0x1df401cc16b0c82 0x20cc3cb8815011e)) (q (w 0x1e1a02dc01d00c2 0x6341278249035e 0xa0c19c88a70156 0x4a40ac844880bb) (w 0x43e88817103a 0x16602c869e80c3 0x19e3a782ab0e81 0x93a03ac06b0ec1))) (q (q (w 0x25a03bc2e318fe 0x108c3e2407d840a 0x2a03fc0010f66 0x22e03880878002) (w 0xcb43ba82e705e9 0x1a4c09d8397058e 0x47c337816b0da2 0x1ac2098c68811f)) (q (w 0x19041b5813b011e 0x141c045800902d6 0x7041a74097810e 0xf9c047834104d6) (w 0x1e40218a5b087a 0x1a4c36889c906d6 0x2420f816b03f6 0x21c04b84af0116)))) (q (q (q (w 0x1040b781a6812f 0xb02056c42d035a 0x2441c806b113a 0x21c04b80b780e2) (w 0x107c1a384ae812f 0x21c0388097024a 0x403887ba812f 0x2efc5228750817b)) (q (w 0x306411885b00d6 0x1f4400087bb0826 0x240b586f30c82 0x34e04b881f017a) (w 0x6b40e184930e61 0x152c16140d5885a 0x132416083e1085a 0x1f4440d82e510c2))) (q (q (w 0x7ec4e4816b0c82 0x12bc20f40d7903a 0x2406980d501ae 0x1eec3e8881f017a) (w 0x22ca04bc001012e 0x81464983eb04fe 0x10c12b832b0272 0x41b5831105c2)) (q (w 0x25c0db808b0012 0x95c3cb8182817b 0x932069c36b036e 0x60c16284e50c62) (w 0xdac021832b026e 0xc4417082050b5a 0x6dc0b586d1086a 0x4a44668617011a)))))) (q (q (q (q (q (w 0x2f42c880439122 0x25c000808b0012 0x11442268b6a817b 0x52416f81af03c6) (w 0x394145840f026a 0x31bc45287790286 0x2f0c1de873b0692 0x85c3498433107e)) (q (w 0x2409486170fb6 0x35e05e80970116 0xd24035811105d5 0x35c40880390ef2) (w 0x1e4c41587db0116 0x266404b8087017a 0xb0c6344097812e 0x190409d808f07c2))) (q (q (w 0x329c004816b06d6 0x23e043806b0116 0x6c1798a0b0261 0x7cc29d8535030a) (w 0x11fc0b18c3d0936 0x49426e804108fa 0x22c0438ca7011e 0x4021401b812e)) (q (w 0x22c0048ca70b22 0x2b43ed401b8036 0x2dc3e240438036 0x126a047c01b0002) (w 0x292c3d1881116ca 0x11425681ad02c6 0x1374020847d08fe 0x4940358071113a)))) (q (q (q (w 0x1f6c6538043011e 0x10e000801b0f8a 0x11600080710f89 0x12a40c4806f0c35) (w 0x89c02c848c80df 0x1f6c41588a50ef2 0x1bc5e1806b113a 0x1f14653808f008a)) (q (w 0x10c00d80970002 0x4dc48b83bc80b3 0x162056c6fd0e76 0x1bc5e180ad0692) (w 0x114004806b0eb6 0x1f140218ca7011e 0x6e04b80010036 0x5ac37980c117f9))) (q (q (w 0x2072021c0010f76 0x205c3e8826d01aa 0x25c02185910f16 0x2662022c01b103e) (w 0x144a022c0450036 0x54c20b88a70d7e 0x207424f847f035a 0x186c26e804108fa)) (q (w 0x1eec3e8812500e2 0x11404b80010036 0x1f7a00dc01b1332 0x1c4219404583e2) (w 0x22245814059810e 0x1c3c39f406f83fe 0x164031801100de 0x21c0388009008a))))) (q (q (q (q (w 0x16604e81d6808b 0x1ca2022c01b008a 0x18e3ef87d70716 0xb9422d8c8f0915) (w 0x24035806f879e 0x11408f8a8d0116 0x32241604045810e 0x21c038800900d6)) (q (w 0x11602288471072 0x23e0e1892f0515 0x11600d85c50089 0x8a204bc5c50035) (w 0x1643ef87d909c2 0x1df2056c01b0342 0x1c7a05bc73f0186 0x72c1ab83ef00d6))) (q (q (w 0x1bcc54680b709c2 0x7fc0b5811f127a 0x38c23640b78956 0x2405b80ac817b) (w 0x21c0d080bd00b2 0x2b600d80450116 0x2f4056808f0e6d 0x1d6a02cc01b00b2)) (q (w 0x50c125808f80d6 0x1f1442380bd015b 0x171400d800100b2 0x38c25240598036) (w 0x5bc0208a12816f 0xb8c14581ad0926 0x168205ec01b016e 0x1ac0388bbb1232)))) (q (q (q (w 0x3063ef87d709c2 0x4446581c30161 0x4a42ef864b05c6 0x47c346816b0e06) (w 0x75c01f80228023 0x30417180111196 0x5ac37981290c96 0x21c05b8059017a)) (q (w 0x55c57640118036 0x258c122812f07b2 0x232c09a831b0112 0x1f6c4088847107e) (w 0xcdc3bc81431056 0x192c00080b70022 0x2f408f868d0252 0x171400d804500b2))) (q (q (w 0x8e03f80118036 0x1f7c0af806b1231 0x117c37a40458046 0x10b4022405981c6) (w 0x2eec54b4045937a 0x2263ef87d71232 0xb84188828104b1 0x8b442340898112)) (q (w 0x1c41a4806b0112 0x4402280110046 0xb8c15c4011812e 0x6c0438011016e) (w 0x4405688468023 0x4600d8087016e 0x1ca43ec81c304e1 0x6c2e280108047))))))))) (q (q (q (q (q (q (q (q (w 0x2462022c07f0023 0x114188806b0846 0x2e43ad407f8022 0x2261a4877900d6) (w 0x2243ed89bd0859 0x211c3ed816b0c82 0x46022801100fe 0x11639480af0fb1)) (q (w 0x4600d85c50021 0xb200dcca70085 0x4008800b00d6 0x251c167804c8087) (w 0x5bc00b85230a82 0x1ac0eb83e50f36 0x3b41a1404d807e 0x237448380c1004a))) (q (q (w 0x7ec0fe868d10c6 0xe6405b806b023e 0x6c00080110016 0x71c0ed83a880ff) (w 0x7f401488dd05c6 0x12ac05b839900fe 0x75c0358085009a 0x2c064801b001e)) (q (w 0x12a026c0010022 0x76c2408231092a 0xf041b483d90466 0x214014816b0c82) (w 0xec502801700d6 0x4008800b0192 0x221a00bc01b009a 0xa642187590496)))) (q (q (q (w 0x12e05b806b0195 0x6c00880010016 0x1ac005401b802e 0x138405f404d8002) (w 0x221c12587570e3e 0x19040318c7b009a 0x7fc0b5893d11a6 0x5c4de801107a6)) (q (w 0x1343b040178036 0x18e00883490037 0x75c092803f0959 0x1dc0358066807f) (w 0x241c01280cd08e6 0x47c0fe868d11ba 0xe641a483d3008e 0x44005801700c6))) (q (q (w 0x5644b140678002 0x77c1a18029004a 0x5ac32081b700d6 0xe64033803f0692) (w 0x44005801700c6 0xa8c014403f8002 0x4a404086410466 0xfc021406382d6)) (q (w 0x137c5a8854e8087 0x10cc1e782dd09b6 0x2a340ff893d001e 0x19e00883d3023e) (w 0x19c02281590051 0x7c1af8179021a 0x32c56d80330042 0x24f447388d30c82))))) (q (q (q (q (w 0x26f406481ff02d6 0x2c00b80430096 0x13401f80110002 0x11602c80468053) (w 0x114011828300c5 0x26f402680290196 0x5c01f80430096 0x5e00080110016)) (q (w 0x211c3ed80570111 0xff2011c0010016 0x44005802300d6 0xd200bc0170002) (w 0xb2c3b080a301b2 0x4005802380d6 0x4600880170b8a 0x198400bc2370f31))) (q (q (w 0x299c21680ab0506 0x85c46686410e06 0x171c00840299122 0xfe2eb829c806b) (w 0x10b419c81af0485 0x1161b182bc8087 0x27403880270d41 0xc1a018c0110062)) (q (w 0xc44a1848900b6 0x4ac04382f105c6 0x24c16440318022 0x15e2be832e8097) (w 0x1f4441187510506 0x164025811a80b3 0x21c0388009178e 0x10443a84063809a)))) (q (q (q (w 0x123c033c7d11046 0x5ac03bc6410d26 0xc6018804d00c6 0x1f22026c06b00ed) (w 0x1e043de87bb0052 0x10a014c0010f66 0x20cc3cb875f048e 0x2334035801d0fbe)) (q (w 0x760b586411122 0x1f443c5805d1045 0x1c0c32080110a86 0xa4283801d02d6) (w 0xeb410540438062 0x16e42b181130f32 0xa142be842d0506 0x20740ac85170632))) (q (q (w 0x1e2c411881b10c2 0x1c0c37987d1102e 0x7fc4d2888902d6 0x10c00e81fb0dc6) (w 0xd1a00ec0310052 0x1c420f4029824a 0x740438029095e 0x2f1c1548058803b)) (q (w 0x1ac1a4802500e2 0x5a43934029810e 0x1c7a018c0010f66 0x2f1c1b0836d0812) (w 0xc403580710012 0x1f7c0b4873e8063 0xc600e80290062 0xc43e881690e61)))))) (q (q (q (q (q (w 0xe9a00ec01d0052 0x1d4c01c402980e2 0xfec5ba89850e86 0xd400e403180d6) (w 0x2c0358498803b 0xd4000801d0073 0x10c00d801c8087 0x6e00885c3006a)) (q (w 0x6c40d78245007d 0xa0422e82ef03c2 0x1ac0258066803b 0x2201ac16b0c82) (w 0xd4004403f8592 0x21c0358071178e 0x7600e896e806b 0x9c5e3850b0841))) (q (q (w 0x27402081a700d6 0x22c004828b035a 0x10601a82e3010e 0xd9c03c801d17f5) (w 0x2464169842b03c2 0x1bcc004806b178e 0xbbc0ff888902d6 0x1ac3a8401d85c6)) (q (w 0x12e3b780b90087 0x10400e88230fa2 0xd4043816b0c82 0x5ac026401d8116) (w 0x7402d84148083 0x22c043816b0d26 0x741a4804c80b3 0x1f44025816b010e)))) (q (q (q (w 0x5ac32080591046 0x7600885c7010e 0x73403580f308d9 0xc94429404b8022) (w 0xd42548ae3132a 0x136008801d0036 0x2740358bc70591 0xd4025804d00c2)) (q (w 0x7400d80710012 0xd240204035810e 0xba020c087006a 0x21c008801d0036) (w 0xc9c083402f8082 0x299455280710a72 0x6e00d80110952 0x18fc0f080310051))) (q (q (w 0x4a42ef801b06f6 0x21c00e80411286 0x442e3802f006a 0x6c00080388037) (w 0x400d800b00ea 0x442e180110b8e 0x206c20b81c48003 0x7d40004011903a)) (q (w 0x7614980008037 0x2014c1710001 0x26c000402f8142 0xd604a80008063) (w 0x201cc2750001 0x9cc000404184ee 0x13613c80008097 0x202cc1f70001))))) (q (q (q (q (w 0xa54000405b82ce 0x18648a800080bb 0x2031cb0f0001 0x2e4400040679706) (w 0x1de0bf800080eb 0x203cc25f0001 0x308c000407f8b6a 0x22630a8000810f)) (q (w 0x2045c9690001 0x314400040938c7a 0x25e3198000812b 0x204dc61f0001) (w 0x193c000409d8db6 0x28e33980008143 0x2056c8510001 0x83c00040b19182))) (q (q (w 0x2e622a8000816f 0x205ec67b0001 0x28b400040bf9192 0x30e08580008183) (w 0x2066c6e10001 0x20c00040d596b2 0x24604880008107 0x206bc13f0001)) (q (w 0x3c43bb4001801a 0x207c19a8778801b 0x1f0206cc7931056 0x2f6c23440dd83b2) (w 0x3a6148802481c3 0xb22075cbc703c1 0x146004838d00a2 0x3763e180dd0f89)))) (q (q (q (w 0x5e2076c0490185 0x49a077c1ff11ce 0x48c05840f18412 0x1b4403e40f784a2) (w 0x1f60b5831105c2 0x6c4121888b0339 0x19043498045035e 0x93c22c8016808b)) (q (w 0x299c472859d0562 0x1c0c379811f119a 0x4a432580ab02d6 0x9c02640178afa) (w 0x21cc41540ab8872 0xe207dc4b5096e 0x23440a98025006a 0x8cc13d80b1021a))) (q (q (w 0x30c18882e106fa 0x208c354881481ff 0x22141ee847a8207 0x8ec1b5875a820b) (w 0x1a2c46b80e10456 0x54c01381051286 0x4a432584af017a 0xd24061803b013a)) (q (w 0x31a04ec0090146 0xf3407ec03b01fa 0x3d40c1409d813a 0x3bc14b84ff0b4a) (w 0x54c03686fd137a 0x30c2618591017a 0x60c34540f5813a 0x9c07786a10b4a))))))) (q (q (q (q (q (q (w 0x130c2c880bd02a6 0x23404e86fd137a 0x28c07a81290c2e 0x24e40a6409d8186) (w 0x37400889b514b6 0x3f40a9802700da 0x47c46680bd0692 0x2f2008c09d0146)) (q (w 0x27405d80dd82a6 0x460618011137a 0x23341708a5b1345 0xd44a1811f01b2) (w 0x44042c085005e 0x234406740118186 0x9c10986a1021a 0x134025809302a6))) (q (q (w 0xd244f680e5016e 0x12c02d8076813b 0x26f40c8827b0072 0x192c08f88cd013a) (w 0xe603881290c2e 0x3fc08685a502e5 0x27412889bd0162 0x47c46680710072)) (q (w 0x44094864b0c2e 0x4606180850186 0xcc0db80dd01dd 0x1cea01cc0c9018e) (w 0xe440f80db0076 0xe606180c9018e 0x4401880230022 0xc44069890a8023)))) (q (q (q (w 0xafa025c0490986 0x207c4948847002e 0x23402484c30096 0x30c00881290c2e) (w 0xb8413d8082802f 0x23a024c0170186 0x20c325827b04ba 0x12440f88470252)) (q (w 0x10a024c0170022 0xc4465388230496 0x10e00b80110186 0x1c44008c911585) (w 0x10c408811f151a 0x4600b80110092 0x5e413d815300cd 0x5e32586170702))) (q (q (w 0x8c00880310071 0x2172008c5c30022 0x18b40f0806507e6 0x86c3dd40398252) (w 0x1804316847b0072 0xf7421d806d0252 0x1a8421c89c1095e 0x30c05e80270146)) (q (w 0x9ec0ae83288073 0x18040f781db00c2 0x4a4325800b00da 0xd244d140438022) (w 0x18e41c187310093 0x30c02188230f76 0x10e00881290c96 0xdfc16d836d0dc9))))) (q (q (q (q (w 0x3f4063807301be 0x4401c80bd003e 0x1cc201cc0430012 0xe40a980fd077a) (w 0x4a430b80c3017a 0xbdc09640398086 0x47c0f08a8d0876 0xfac10487468087)) (q (w 0x2402882c900f6 0x7ec4e481290c5a 0x16e038803880a3 0x27b4072894301d5) (w 0x15c3a840618692 0x2dc5e3803f1046 0x9c13d80d500d6 0xe403886a10106))) (q (q (w 0x2fe4030848e807f 0x2334546806b178e 0xfc02d8011023e 0xb9407840118072) (w 0x4601880108073 0xee035803b0059 0x31c01fc01f0179 0xec00880c900af)) (q (w 0xc400880c9018e 0x4201dca050023 0x171c46b405b8b8a 0x16c30081290c96) (w 0x18a030c0c30022 0x1860088061007e 0x201439687950e99 0x54c05b804080cb)))) (q (q (q (w 0x8cc058810d052e 0x26f417582bf04f6 0x21a020c0c30b86 0x14071803d02a6) (w 0x87c0ea828f004a 0x1ba002c20504f6 0x9ec04180050986 0xbac15f806501f6)) (q (w 0x2a3450289bd011a 0x1b440948617023e 0x1042e3807102d6 0x30c0088061140a) (w 0x1ac0738056800b 0x24a2002c0050022 0x31b40654025815e 0x1ac29185c7031e))) (q (q (w 0x28c01480150042 0x1d401d80c70022 0x136200ac0050192 0x1c086852b10be) (w 0xcc1fe89bd06be 0x1bc1e782dd0b8e 0x224257801100b6 0x324063803b001e)) (q (w 0x4a430b8891151a 0x54061816b0da2 0xfa003c00507a6 0x324063800700d6) (w 0x230a002c031000a 0x26f405282bf004a 0x185c32588910cde 0x1e0b586d10252)))))) (q (q (q (q (q (w 0x2d140cd88ef0089 0x8ec01c87568023 0x272431588d50186 0x30c0258000802b) (w 0x1141e54025800a 0xd407e402982d6 0x2702016c761005a 0x9bc05640398876)) (q (w 0x1400080c3001e 0xf600280d68077 0x9ec26282e10185 0xfe4468403f8182) (w 0x1d443dd89530476 0x30c06a8153007e 0xbc02880c2807f 0x1d444d087ba8083))) (q (q (w 0xfc0ed83d70082 0x8ec008403f8186 0x20ac3c980b307ae 0xfc3e2881f0eb6) (w 0xec01e80118186 0x192c00a889e807f 0x38447981290d2e 0x56262836b0186)) (q (w 0x1eec4a9823b03a1 0x30c00a80418ea2 0x12e04c8810802b 0x207c3ad882b0f26) (w 0x5606180150f8a 0xec004803f01ae 0x168c3db403b800a 0x31421d81610a7a)))) (q (q (q (w 0x73c1dc830913a2 0x30c017839f0a8e 0x27a01fc00f000a 0x24f44668349015e) (w 0x2df45c4886d1246 0x1edc32086470c92 0x1461b5800f113e 0x15e007823b01c1)) (q (w 0x15c3ac80690e9d 0x3c061803f00a2 0xee201fc0050002 0xf0c21d8943005e) (w 0x2bc39883491346 0x191c4368923127a 0x1eec40e86670c82 0x3c061803f0ea2))) (q (q (w 0xfe01d80050002 0x14c03380b5018d 0xee44e880270042 0x86017839f0a8e) (w 0xdac028839712b5 0x8ec1884051801e 0x2c01080510ea2 0x3c000803f04aa)) (q (w 0x86002803b0186 0x8ec49e89c70f85 0xfac09b82af0d32 0x60a01fc36b036e) (w 0x6dc1b5803f0e86 0x1e2c03e881c807f 0xfe01f8051836e 0x1d6c41587930051))))) (q (q (q (q (w 0x52014c7c5103e 0xa401f84c30022 0x30c01d8591005a 0xafa008c0210012) (w 0x180406181b7001e 0x5600280010022 0x20ac3c980430095 0xc443e2881f0eb6)) (q (w 0x54004802d178e 0x4606180110c02 0x560b580450515 0x42010c0410185) (w 0x178c03340298b86 0x123c1a480e88077 0xfe0b58693001e 0xec01f804909fd))) (q (q (w 0x3c00282ef04f6 0xee06180290c02 0x1425483250129 0x13e40018588807f) (w 0xfc1d4801b020e 0xe00284a9017e 0x840b685b1117d 0x5ac349810305de)) (q (w 0x9ec1db80c08037 0xb4014860105de 0x17a010c00b0076 0xa943a8874314ce) (w 0x130c081842b00aa 0x6c34986f30362 0x150c0b582ef057e 0xb4010800b0186)))) (q (q (q (w 0x180401d8009178e 0x1714008c0110052 0x1cc18880008037 0x180406183d7000a) (w 0x4600885c70036 0x13a00dc27b00e9 0xcfc08081d30026 0x3cc2388299059e)) (q (w 0x2704063839d016a 0x9c00f80190156 0xbc06a80c1030e 0x1400880590186) (w 0x157c1dd85aa8027 0x1e408384d30a1e 0x17240668c3d01ee 0x26c04b84ab030e))) (q (q (w 0x1c406680b90062 0x4c002801100b2 0x1fc1c383c48027 0x1640508093043a) (w 0x1c400480050062 0x1ccc39180148033 0x9ec30787310e3e 0x2441a480a102a6)) (q (w 0x170c5e38019006a 0x4400980c300e2 0x4e0088023000a 0x28413d8a0505d5) (w 0x4401880c3000a 0x171c00940158026 0x1419180968027 0x4c00a80c90062)))))))) (q (q (q (q (q (w 0x1cf41be40118022 0x8f4627401388a6 0x3e418a8038802b 0x5c338869f11d6) (w 0x5e1bc8037036e 0x442e4806d0005 0x6dc144800c8007 0x30c00d82e0801b)) (q (w 0x1bf400680508033 0x39406185910986 0xf4008801901be 0x6601880fc801b) (w 0x9ec00dc0df00e9 0x644de82eb05ae 0x34000816b0c82 0x3600880050186))) (q (q (w 0x640034021804a 0x3400180210186 0x860368010801b 0x231413d801b01d1) (w 0x30c0b586410032 0x342e180210022 0x3e0078018801b 0x3c37e88791361)) (q (w 0xac061816b0da2 0x170c006803d0047 0x4341f48320804b 0x76c0f781c91216) (w 0x7c083804d09f2 0x1d4063801d00ba 0x149c46a862b006a 0x8c00781fb12ce)))) (q (q (q (w 0xf4c00580250006 0x62001c00d0192 0x5c390400d8042 0xcc1768956802f) (w 0x37c03a894504f6 0x30c0098011002e 0x203461684308027 0xe441cb801301c2)) (q (w 0x30c4de80210012 0x4e001800d0dfa 0x4c000835b0011 0x344de80050dfa) (w 0x42000c0c30006 0x3c00040138036 0x1bf42998430802f 0x5c20089bd0a4e))) (q (q (w 0x406483d30016 0x62e180030186 0xa4400984750edd 0x8400488c504f6) (w 0x4a40b5864b0d26 0x600680c30002 0x7c02681db0749 0x2c01a8117018e)) (q (w 0x420085270192 0x60618003001a 0xe002803f008d 0x3b4002c5c50001) (w 0x42e380010006 0x4e0188a048013 0x24061800d000d 0x1600085c7000a))))) (q (q (q (w 0x1cec2378bef0e6d 0x1de40dc8774800f 0x2a2004c3d301a2 0x8f404089390522) (w 0x234c4738771014e 0x25e2006c1ff127a 0x20449488c3015e 0x234c006808b04f6)) (q (w 0x17140ff893d11ce 0x2c001800f137a 0xe00080c3000a 0x1dc400483bf000d) (w 0x65a003c00b07a6 0x9ec0198173002a 0x22c03188e70c96 0x171400381ff0252))) (q (w 0x2c0618003137a 0x171c00080050026 0x8806b0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h32 h39 h55 h59 h61 h62 h69 h75 h79 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4120,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1290 18),Z2252,Z3496⟩,⟨(R u75 Z600 75),(R u32 Z1503 32),Z2446,Z3722⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2690,Z3868⟩,⟨(R u18 Z1089 18),Z2055,(R u62 Z2977 62),Z3983⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4138,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1343,Z2294,Z3564⟩,⟨(R u69 Z664 69),(R u63 Z1566 63),Z2499,Z3765⟩,⟨Z950,(R u69 Z1887 69),(R (R Z2748 u119 119) u125 125),Z3896⟩,⟨Z1156,(R (R Z2112 u73 73) u97 97),(R (R Z3096 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R u79 (R u69 Z340 69) 79),Z4159,(R u79 (R u69 Z340 69) 79),(R u79 (R u69 Z340 69) 79)⟩,Z1404,(R u62 Z2332 62),Z3614⟩,⟨(R u79 (R u75 Z751 75) 79),(R (R u32 Z1632 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),(R Z2805 u126 126),Z3918⟩,⟨(R u32 Z1200 32),(R u98 Z2152 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4044⟩⟩,⟨⟨Z471,Z1455,Z2362,Z3665⟩,⟨(R u79 Z805 79),(R u39 Z1752 39),Z2652,Z3835⟩,⟨Z1051,Z2011,Z2932,Z3941⟩,⟨Z1241,Z2223,Z3341,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1303 18),Z2256,Z3521⟩,⟨Z628,(R u62 Z1510 62),(R Z2458 u64 64),Z3737⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z2706,Z3876⟩,⟨(R u82 Z1109 82),Z2065,Z2995,Z3997⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4144,(R u69 Z244 69),(R u69 Z244 69)⟩,(R (R Z1367 u11 11) u59 59),(R Z2302 u61 61),Z3577⟩,⟨Z694,(R u32 Z1608 32),Z2525,Z3784⟩,⟨(R (R Z966 u67 67) u81 81),Z1905,Z2753,Z3902⟩,⟨(R (R Z1180 u95 95) u119 119),Z2117,Z3111,Z4028⟩⟩,⟨⟨⟨Z377,Z4165,Z377,Z377⟩,(R u32 Z1412 32),(R u62 Z2339 62),Z3618⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3809⟩,⟨(R u82 Z1009 82),(R u98 Z1950 98),Z2875,Z3924⟩,⟨Z1212,(R u98 Z2161 98),(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4048⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z1473 u61 61),(R Z2376 u126 126),Z3682⟩,⟨(R u79 Z812 79),(R u39 Z1765 39),Z2656,Z3841⟩,⟨Z1058,(R u39 Z2017 39),(R (R Z2938 u59 59) u61 61),Z3947⟩,⟨Z1251,Z2229,Z3434,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4129,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u82 Z1316 82),Z2262,Z3539⟩,⟨(R u79 Z647 79),(R u62 (R u32 Z1516 32) 62),(R u128 Z2475 128),Z3756⟩,⟨Z924,(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨(R u82 Z1121 82),Z2077,Z3071,Z4007⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4148,(R u69 Z282 69),(R u69 Z282 69)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3587⟩,⟨Z711,(R u32 Z1617 32),Z2541,Z3791⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R u62 Z2768 62),Z3909⟩,⟨(R u32 Z1187 32),(R u34 Z2128 34),(R u62 Z3196 62),Z4032⟩⟩,⟨⟨Z403,Z1429,Z2344,Z3633⟩,⟨(R u32 Z791 32),(R u98 Z1736 98),Z2623,Z3826⟩,⟨Z1021,(R u39 Z1963 39),(R (R Z2883 u55 55) u64 64),Z3931⟩,⟨Z1227,(R Z2191 u59 59),Z3324,Z4056⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R (R Z1495 u95 95) u125 125),(R Z2381 u126 126),Z3688⟩,⟨Z821,(R (R (R Z1794 u67 67) u97 97) u103 103),Z2671,Z3854⟩,⟨(R u69 Z1069 69),Z2025,(R (R Z2959 u123 123) u125 125),Z3953⟩,⟨Z1262,Z2235,Z3456,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4134,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u82 Z1329 82),Z2276,Z3546⟩,⟨Z654,(R (R Z1552 u96 96) u126 126),(R u128 Z2480 128),Z3761⟩,⟨Z937,(R u39 Z1855 39),Z2732,Z3884⟩,⟨(R Z1151 u55 55),Z2091,Z3091,Z4017⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4154,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u32 Z1399 32),(R (R Z2328 u111 111) u125 125),Z3594⟩,⟨Z719,(R (R u32 Z1628 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3795⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z2783,Z3913⟩,⟨Z1192,(R u34 Z2137 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4040⟩⟩,⟨⟨(R u1 Z423 1),(R Z1441 u96 96),Z2351,Z3641⟩,⟨(R u32 Z796 32),(R u98 Z1742 98),(R Z2644 u123 123),Z3830⟩,⟨Z1038,(R (R u39 Z1979 39) u55 55),(R Z2908 u119 119),Z3935⟩,⟨(R Z1234 u96 96),Z2198,Z3333,Z4060⟩⟩,⟨⟨(R Z588 u11 11),(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2680,Z3861⟩,⟨(R u18 Z1081 18),Z2031,(R (R Z2964 u123 123) u125 125),Z3957⟩,⟨(R (R Z1282 u73 73) u81 81),Z2241,Z3489,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4121,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u18 Z1293 18),Z2253,Z3498⟩,⟨Z617,(R u62 (R u32 Z1504 32) 62),Z2448,Z3724⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),Z2696,Z3873⟩,⟨(R u18 Z1094 18),Z2057,(R u62 Z2978 62),Z3985⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4139,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R Z1363 u59 59),(R Z2297 u61 61),Z3572⟩,⟨Z671,(R u63 Z1568 63),Z2511,Z3771⟩,⟨Z952,(R u69 Z1888 69),(R (R Z2750 u119 119) u125 125),Z3898⟩,⟨(R Z1176 u95 95),(R (R Z2114 u73 73) u97 97),(R u128 Z3108 128),Z4025⟩⟩,⟨⟨⟨Z353,Z4160,Z353,Z353⟩,(R u32 Z1406 32),Z2333,Z3615⟩,⟨(R u79 (R u75 Z755 75) 79),(R u34 (R u1 Z1663 1) 34),Z2594,Z3805⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),Z2859,Z3920⟩,⟨(R u32 Z1202 32),(R u98 Z2154 98),(R u128 (R u127 Z3295 127) 128),Z4045⟩⟩,⟨⟨Z472,(R Z1469 u61 61),Z2364,Z3668⟩,⟨(R u79 Z807 79),Z1754,Z2653,Z3837⟩,⟨(R u69 Z1052 69),(R u39 Z2013 39),(R (R Z2933 u59 59) u61 61),Z3943⟩,⟨Z1242,Z2224,Z3392,Z4083⟩⟩⟩,⟨⟨⟨⟨Z146,Z4126,Z146,Z146⟩,(R u18 Z1305 18),Z2257,Z3524⟩,⟨Z637,(R u32 Z1512 32),(R Z2459 u64 64),Z3738⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1836 98),Z2707,Z3877⟩,⟨(R u82 Z1113 82),Z2067,Z3001,Z3999⟩⟩,⟨⟨⟨Z247,Z4145,Z247,Z247⟩,(R u75 Z1370 75),Z2307,Z3578⟩,⟨Z695,(R u32 Z1611 32),(R (R Z2537 u81 81) u97 97),Z3786⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1906 34),(R u62 Z2755 62),Z3904⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2119 34),(R Z3121 u123 123),Z4029⟩⟩,⟨⟨Z400,(R u32 Z1413 32),(R u62 Z2341 62),Z3619⟩,⟨Z788,(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R u82 Z1010 82),Z1955,Z2878,Z3926⟩,⟨Z1215,(R u98 Z2163 98),Z3317,Z4051⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z1478,(R Z2378 u126 126),Z3683⟩,⟨Z814,Z1766,Z2664,Z3847⟩,⟨(R u69 Z1063 69),(R u39 Z2019 39),Z2946,Z3950⟩,⟨Z1256,Z2230,Z3439,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4130,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1319 82),Z2267,Z3540⟩,⟨(R u79 Z648 79),Z1532,Z2476,Z3758⟩,⟨Z926,Z1850,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z1129,Z2080,Z3085,Z4009⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,Z1394,(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨Z712,(R u32 Z1618 32),(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R u62 Z2773 62),Z3910⟩,⟨Z1189,(R u34 Z2131 34),(R u62 Z3197 62),Z4034⟩⟩,⟨⟨Z404,Z1430,(R u62 Z2345 62),Z3635⟩,⟨(R u32 Z793 32),(R u98 Z1737 98),Z2624,Z3827⟩,⟨Z1023,(R u39 Z1967 39),(R (R Z2884 u55 55) u64 64),Z3932⟩,⟨(R Z1230 u96 96),(R (R Z2193 u11 11) u59 59),Z3325,Z4057⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R Z1496 u95 95) u125 125),(R u63 Z2385 63),Z3697⟩,⟨(R Z829 u96 96),(R (R (R Z1795 u67 67) u97 97) u103 103),Z2673,Z3858⟩,⟨(R Z1071 u81 81),Z2026,(R (R Z2960 u123 123) u125 125),Z3954⟩,⟨Z1265,Z2236,Z3458,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4135,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u82 Z1331 82),Z2277,Z3547⟩,⟨(R u79 (R u69 Z658 69) 79),(R u63 (R u32 Z1557 32) 63),(R u128 Z2481 128),Z3762⟩,⟨Z938,(R u39 Z1866 39),Z2736,Z3885⟩,⟨(R Z1153 u55 55),Z2093,(R (R Z3092 u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨(R u79 (R u69 Z328 69) 79),Z4155,(R u79 (R u69 Z328 69) 79),(R u79 (R u69 Z328 69) 79)⟩,(R u32 Z1400 32),Z2329,Z3595⟩,⟨Z720,(R (R u32 Z1629 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨(R u18 Z986 18),(R u98 Z1936 98),Z2789,Z3914⟩,⟨(R u32 Z1196 32),(R u98 Z2145 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4041⟩⟩,⟨⟨(R u1 Z424 1),(R Z1446 u96 96),Z2356,Z3644⟩,⟨(R u32 Z797 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2645 u119 119) u123 123),Z3831⟩,⟨(R Z1044 u5 5),(R (R u39 Z1982 39) u55 55),Z2912,Z3936⟩,⟨Z1235,(R u75 Z2200 75),Z3335,Z4061⟩⟩,⟨⟨(R Z590 u11 11),Z1500,(R u63 (R u39 Z2396 39) 63),Z3718⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2681,Z3863⟩,⟨(R u18 Z1083 18),Z2051,Z2965,Z3958⟩,⟨(R (R Z1285 u73 73) u81 81),Z2242,Z3491,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1299 18),Z2254,Z3505⟩,⟨Z618,(R u62 Z1507 62),Z2450,Z3733⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2699,Z3874⟩,⟨(R u82 Z1103 82),(R Z2060 u103 103),Z2989,Z3989⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4142,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R (R Z1364 u11 11) u59 59),(R Z2299 u61 61),Z3574⟩,⟨Z674,(R u63 Z1571 63),Z2512,Z3773⟩,⟨Z961,(R u69 Z1898 69),(R Z2751 u125 125),Z3900⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),(R u128 Z3109 128),Z4026⟩⟩,⟨⟨⟨Z361,Z4162,Z361,Z361⟩,(R u32 Z1407 32),(R u62 Z2335 62),Z3616⟩,⟨(R u79 (R u75 Z761 75) 79),(R u34 (R u1 Z1666 1) 34),Z2597,Z3806⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),Z2871,Z3922⟩,⟨Z1205,(R u98 Z2157 98),(R u128 (R u127 Z3296 127) 128),Z4046⟩⟩,⟨⟨(R Z483 u2 2),(R Z1470 u61 61),Z2368,Z3670⟩,⟨(R u79 Z808 79),(R u39 Z1763 39),Z2654,Z3839⟩,⟨Z1053,(R u39 Z2014 39),(R (R Z2934 u59 59) u61 61),Z3944⟩,⟨Z1247,Z2226,Z3417,Z4085⟩⟩⟩,⟨⟨⟨⟨Z159,Z4127,Z159,Z159⟩,(R u18 Z1306 18),Z2258,Z3525⟩,⟨(R (R Z639 u5 5) u15 15),(R u62 (R u32 Z1513 32) 62),(R Z2460 u64 64),Z3739⟩,⟨Z917,(R u98 Z1837 98),Z2710,Z3878⟩,⟨(R u82 Z1115 82),Z2070,(R Z3016 u126 126),Z4002⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4146,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u75 Z1375 75),Z2309,Z3579⟩,⟨Z701,(R u32 Z1612 32),(R (R Z2538 u81 81) u97 97),Z3787⟩,⟨Z970,(R u34 Z1910 34),(R u62 Z2762 62),Z3907⟩,⟨Z1182,(R u34 Z2122 34),(R u62 Z3194 62),Z4030⟩⟩,⟨⟨Z401,Z1418,Z2342,Z3620⟩,⟨(R u32 Z789 32),(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨(R u82 Z1011 82),(R u39 Z1959 39),(R (R Z2880 u55 55) u64 64),Z3929⟩,⟨Z1218,Z2170,Z3318,Z4054⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z1490,(R Z2379 u126 126),Z3684⟩,⟨Z816,Z1770,Z2665,Z3848⟩,⟨Z1064,(R u39 Z2020 39),Z2947,Z3951⟩,⟨Z1259,Z2231,Z3445,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4131,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u82 Z1323 82),Z2270,Z3542⟩,⟨(R u69 Z652 69),Z1534,(R u128 Z2477 128),Z3759⟩,⟨Z934,Z1852,(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨Z1130,Z2083,Z3086,Z4011⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4150,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u32 Z1395 32),(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨Z713,(R u32 Z1620 32),(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),Z2776,Z3911⟩,⟨(R u32 Z1190 32),(R u34 Z2132 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4036⟩⟩,⟨⟨Z405,Z1436,(R u62 Z2348 62),Z3637⟩,⟨(R u32 Z794 32),(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨Z1025,(R u39 Z1971 39),(R u128 Z2900 128),Z3933⟩,⟨(R Z1232 u96 96),(R (R Z2195 u11 11) u59 59),Z3327,Z4058⟩⟩,⟨⟨Z581,(R (R Z1497 u95 95) u125 125),(R u63 Z2388 63),Z3703⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2678,Z3859⟩,⟨Z1076,Z2028,(R (R Z2961 u123 123) u125 125),Z3955⟩,⟨Z1268,Z2239,Z3471,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4136,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u82 Z1332 82),Z2281,Z3553⟩,⟨(R u79 (R u69 Z659 69) 79),(R u63 (R u32 Z1560 32) 63),(R Z2483 u111 111),Z3763⟩,⟨Z941,(R Z1877 u5 5),Z2745,Z3886⟩,⟨(R Z1154 u55 55),Z2096,(R (R Z3093 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4156,(R u69 Z329 69),(R u69 Z329 69)⟩,(R u32 Z1401 32),Z2330,Z3596⟩,⟨Z721,(R (R u32 Z1630 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R Z2800 u126 126),Z3915⟩,⟨(R u32 Z1197 32),(R u98 Z2148 98),(R (R u62 Z3203 62) u64 64),Z4042⟩⟩,⟨⟨(R u1 Z426 1),Z1447,Z2357,Z3649⟩,⟨(R Z799 u15 15),Z1746,(R (R Z2646 u119 119) u123 123),Z3832⟩,⟨(R Z1046 u5 5),(R (R u39 Z1983 39) u55 55),Z2921,Z3937⟩,⟨Z1236,(R u75 Z2211 75),Z3337,Z4062⟩⟩,⟨⟨(R u75 Z597 75),(R u32 Z1501 32),(R u63 (R u39 Z2399 39) 63),Z3719⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),Z2682,Z3864⟩,⟨(R u18 Z1087 18),Z2052,(R u62 Z2966 62),Z3959⟩,⟨(R (R Z1286 u73 73) u81 81),Z2243,Z3493,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z4124,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1302 18),Z2255,Z3517⟩,⟨Z625,(R u62 Z1509 62),(R Z2456 u64 64),Z3735⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2700,Z3875⟩,⟨(R u82 Z1107 82),Z2064,Z2994,Z3995⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4143,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R (R Z1366 u11 11) u59 59),(R Z2300 u61 61),Z3575⟩,⟨Z675,(R u32 Z1607 32),Z2513,Z3774⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z1899 u97 97) u103 103),(R (R Z2752 u119 119) u125 125),Z3901⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2116 u73 73) u97 97),(R u128 Z3110 128),Z4027⟩⟩,⟨⟨⟨Z362,Z4163,Z362,Z362⟩,(R u32 Z1411 32),(R u62 Z2337 62),Z3617⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2598,Z3808⟩,⟨(R u82 Z1008 82),(R u98 Z1949 98),Z2872,Z3923⟩,⟨Z1211,(R u98 Z2160 98),(R u128 (R u127 Z3298 127) 128),Z4047⟩⟩,⟨⟨Z497,(R Z1471 u61 61),Z2370,Z3680⟩,⟨(R u79 Z810 79),(R u39 Z1764 39),Z2655,Z3840⟩,⟨(R u69 Z1057 69),(R u39 Z2016 39),(R (R Z2935 u59 59) u61 61),Z3945⟩,⟨Z1248,Z2228,Z3432,Z4087⟩⟩⟩,⟨⟨⟨⟨Z186,Z4128,Z186,Z186⟩,Z1311,Z2259,Z3536⟩,⟨(R u79 (R u69 Z646 69) 79),(R u62 (R u32 Z1515 32) 62),(R u128 Z2473 128),Z3745⟩,⟨Z922,(R u98 Z1839 98),Z2719,Z3879⟩,⟨(R u82 Z1120 82),Z2076,(R Z3017 u126 126),Z4005⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4147,(R u69 Z277 69),(R u69 Z277 69)⟩,(R u75 Z1381 75),Z2320,Z3582⟩,⟨Z707,(R u32 Z1614 32),(R (R Z2539 u81 81) u97 97),Z3789⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R u62 Z2767 62),Z3908⟩,⟨(R u32 Z1184 32),(R u34 Z2125 34),(R u62 Z3195 62),Z4031⟩⟩,⟨⟨Z402,Z1424,(R u62 Z2343 62),Z3632⟩,⟨Z790,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u82 Z1012 82),(R u39 Z1960 39),(R (R Z2881 u55 55) u64 64),Z3930⟩,⟨Z1224,Z2172,Z3321,Z4055⟩⟩,⟨⟨(R u75 Z548 75),(R Z1494 u95 95),(R Z2380 u126 126),Z3686⟩,⟨Z818,Z1780,Z2670,Z3849⟩,⟨(R u69 Z1065 69),(R u39 Z2021 39),Z2958,Z3952⟩,⟨Z1260,Z2233,Z3449,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4133,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u82 Z1325 82),Z2275,Z3543⟩,⟨(R u69 Z653 69),(R (R Z1548 u96 96) u126 126),(R u128 Z2478 128),Z3760⟩,⟨Z935,(R u39 Z1854 39),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨Z1141,Z2086,Z3087,Z4013⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4153,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1398,(R Z2327 u125 125),Z3593⟩,⟨Z718,(R u32 Z1623 32),(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),Z2782,Z3912⟩,⟨(R u32 Z1191 32),(R u34 Z2134 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4039⟩⟩,⟨⟨(R u1 Z415 1),Z1440,(R u62 Z2349 62),Z3639⟩,⟨Z795,(R u98 Z1740 98),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨Z1032,(R u39 Z1973 39),(R u128 Z2903 128),Z3934⟩,⟨(R Z1233 u96 96),(R (R Z2196 u11 11) u59 59),Z3328,Z4059⟩⟩,⟨⟨(R Z586 u11 11),(R Z1498 u125 125),(R u63 (R u39 Z2390 39) 63),Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2679,Z3860⟩,⟨(R u18 Z1077 18),Z2029,(R Z2962 u123 123),Z3956⟩,⟨Z1274,Z2240,Z3488,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4137,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1341,Z2287,Z3559⟩,⟨(R u79 Z660 79),(R u63 (R u32 Z1562 32) 63),Z2488,Z3764⟩,⟨Z948,Z1886,(R (R Z2747 u119 119) u125 125),Z3895⟩,⟨(R Z1155 u55 55),Z2102,(R (R Z3094 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4158,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1403,Z2331,Z3613⟩,⟨Z722,(R (R u32 Z1631 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),(R Z2801 u126 126),Z3916⟩,⟨(R u32 Z1199 32),(R u98 Z2151 98),(R u63 Z3246 63),Z4043⟩⟩,⟨⟨Z460,Z1453,Z2359,Z3661⟩,⟨(R u79 Z804 79),(R u39 Z1751 39),Z2647,Z3833⟩,⟨(R Z1048 u5 5),(R (R u39 Z1984 39) u55 55),Z2922,Z3938⟩,⟨Z1239,(R (R Z2217 u111 111) u123 123),Z3339,Z4063⟩⟩,⟨⟨(R u75 Z599 75),(R u32 Z1502 32),Z2435,Z3721⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2683,Z3866⟩,⟨(R u18 Z1088 18),Z2054,(R u62 Z2972 62),Z3981⟩,⟨Z1288,Z2250,Z3495,Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
