import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 90119) (lf 133603213631667) (lf 7047274537) (lf 1335416)) (node (lf 100615985504407) (lf 4094009373) (lf 3293443) (lf 100615985504407)) (node (lf 18143888220177) (lf 6241755211) (lf 3440987) (lf 18143888220177)) (node (lf 32438747488267) (lf 50033349713947) (lf 133050571571216) (lf 32438747488267))) (node (node (lf 1812062219) (lf 31339772698647) (lf 893035) (lf 119859250413626)) (node (lf 32437673631771) (lf 1548449) (lf 3522847) (lf 32437673631771)) (node (lf 352291) (lf 50033618231379) (lf 3211625) (lf 352291)) (node (lf 7315267629) (lf 6241869853) (lf 133051108442136) (lf 7315267629))) (node (node (lf 2080497671) (lf 31339772715033) (lf 1666395090623021106) (lf 1597560)) (node (lf 120409073901723) (lf 1679555) (lf 3522863) (lf 120409073901723)) (node (lf 1368103) (lf 14832804051) (lf 3252619) (lf 1368103)) (node (lf 97318524510375) (lf 1859683) (lf 10940039198) (lf 97318524510375))) (node (node (lf 29139004497941) (lf 11584834534455804051482) (lf 66528306077753) (lf 15436021862)) (node (lf 10551816850933027127318) (lf 5973286983) (lf 3293509) (lf 10551816850933027127318)) (node (lf 3288670247) (lf 118211594469526) (lf 3473791) (lf 3288670247)) (node (lf 11879702673) (lf 2007269) (lf 12482723875) (lf 11879702673)))) (node (node (node (lf 1589410) (lf 3825639475) (lf 108807751456828358694338600) (lf 126455514972206)) (node (lf 117659959230615) (lf 103916399599773) (lf 3482023) (lf 117659959230615)) (node (lf 88521357631641) (lf 15906611405) (lf 3408225) (lf 88521357631641)) (node (lf 90068884478223274941366282) (lf 1558295504352788506) (lf 10200834072) (lf 90068884478223274941366282))) (node (node (lf 5033385995) (lf 11437260579666835849238) (lf 892973) (lf 133053390143546)) (node (lf 50031738724379) (lf 103366442483872) (lf 3326245) (lf 50031738724379)) (node (lf 1400995) (lf 50033618214931) (lf 3506539) (lf 1400995)) (node (lf 15906218155) (lf 6241755165) (lf 10940022812) (lf 15906218155))) (node (node (lf 11678122127) (lf 11511025036863824265240) (lf 134156727763122) (lf 133055269191766)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 3424567) (lf 85837127663781805736280084)) (node (lf 56628540203047) (lf 16443482325) (lf 3187075) (lf 56628540203047)) (node (lf 96768768688294) (lf 106994141370980030466244642) (lf 10603749406) (lf 96768768688294))) (node (node (lf 116560313417877) (lf 103916399648923) (lf 1693419987324829752) (lf 116560313417877)) (node (lf 88521357615255) (lf 14564270279) (lf 3359055) (lf 88521357615255)) (node (lf 7046832169) (lf 8120901719) (lf 85771570872336) (lf 7046832169)) (node (lf 1466419) (lf 1612345848116297766) (lf 1597603) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 12416622771) (lf 1630362445917470794) (lf 13087719478)) (node (lf 84628054252200188107210760) (lf 4228341815) (lf 3522833) (lf 84628054252200188107210760)) (node (lf 10805829785) (lf 22414966854) (lf 3514795) (lf 10805829785)) (node (lf 129205167055019) (lf 120410617757850) (lf 102264782405656) (lf 129205167055019))) (node (node (lf 1140973579) (lf 101717107859607) (lf 202317388120112) (lf 14631329882)) (node (lf 50029859659787) (lf 680003) (lf 3162411) (lf 50029859659787)) (node (lf 10773348927599370633250) (lf 102158438020455122562727954) (lf 3457393) (lf 10773348927599370633250)) (node (lf 1433647) (lf 121510666272924) (lf 13087506460) (lf 1433647))) (node (node (lf 7674638256168252850316) (lf 12416622745) (lf 8121131123) (lf 128657491050586)) (node (lf 6936696433977169445004) (lf 6912811079) (lf 3359035) (lf 6936696433977169445004)) (node (lf 127005338443943) (lf 1540279456911474758) (lf 3416479) (lf 127005338443943)) (node (lf 1450033) (lf 8929278099347788546210) (lf 126454441230366) (lf 1450033))) (node (node (lf 30238650343447) (lf 103366643826842) (lf 208914994659388) (lf 30238650343447)) (node (lf 87971601793174) (lf 6107537483) (lf 3277139) (lf 87971601793174)) (node (lf 15637749927) (lf 5973385241) (lf 100065222246416) (lf 15637749927)) (node (lf 63225878470707) (lf 127558852821190) (lf 1335397) (lf 63225878470707)))) (node (node (node (lf 92919001391241) (lf 12685090997) (lf 129758144512202) (lf 128655075131446)) (node (lf 7969822190145161576596) (lf 4228309023) (lf 3522845) (lf 7969822190145161576596)) (node (lf 10805813393) (lf 183623408467982) (lf 3342691) (lf 10805813393)) (node (lf 1053944579064422562) (lf 761947) (lf 119856968712216) (lf 1053944579064422562))) (node (node (lf 3154255887) (lf 100617260679318) (lf 63228563054643) (lf 15436636262)) (node (lf 85232590957988797898440714) (lf 1728707) (lf 3359023) (lf 85232590957988797898440714)) (node (lf 1417385) (lf 5973385299) (lf 3391859) (lf 1417385)) (node (lf 11142112670088899674150) (lf 193520221224992) (lf 128653330300956) (lf 11142112670088899674150))) (node (node (lf 3422773267) (lf 33539064487963) (lf 7852433461) (lf 15704342629)) (node (lf 1302559) (lf 6912794631) (lf 3350935) (lf 1302559)) (node (lf 8486322024707362447522) (lf 118761685926086) (lf 3359103) (lf 8486322024707362447522)) (node (lf 3288670225) (lf 958565) (lf 11677319203) (lf 3288670225))) (node (node (lf 47830836371475) (lf 4094124085) (lf 3187075) (lf 47830836371475)) (node (lf 1318945) (lf 58829979607051) (lf 3424599) (lf 1318945)) (node (lf 8560118009301034123400) (lf 119311374647496) (lf 119856431841296) (lf 8560118009301034123400)) (node (lf 92487031319405306755432466) (lf 127008761233574) (lf 15704342563) (lf 92487031319405306755432466))))) (node (node (node (node (lf 286727) (lf 837769598330101922) (lf 8121032777) (lf 100067235512366)) (node (lf 118208171548823) (lf 12685107381) (lf 3326211) (lf 118208171548823)) (node (lf 2214830105) (lf 7315628109) (lf 3490139) (lf 2214830105)) (node (lf 58827831894059) (lf 1558296054712647754) (lf 9664659472) (lf 58827831894059))) (node (node (lf 2885804043) (lf 30239992635415) (lf 7315742765) (lf 12483076154)) (node (lf 50029859676187) (lf 1515697) (lf 3178789) (lf 50029859676187)) (node (lf 417827) (lf 50033483997203) (lf 3359083) (lf 417827)) (node (lf 11879686315) (lf 761941) (lf 10201530392) (lf 11879686315))) (node (node (lf 3154239495) (lf 66524279136297) (lf 133605898215603) (lf 15369683030)) (node (lf 102265185861787) (lf 1745091) (lf 3162419) (lf 102265185861787)) (node (lf 30239724216359) (lf 16443416787) (lf 3375481) (lf 30239724216359)) (node (lf 97318524510351) (lf 63229100089443) (lf 95668115193886) (lf 97318524510351))) (node (node (lf 46731190542357) (lf 11584834534455803985946) (lf 1693419988130267224) (lf 133056611369066)) (node (lf 10551816850933027127310) (lf 7047028807) (lf 3342661) (lf 10551816850933027127310)) (node (lf 3825541159) (lf 1777753) (lf 3506559) (lf 3825541159)) (node (lf 11879686289) (lf 1892455) (lf 12483584058) (lf 11879686289)))) (node (node (node (lf 1543626759) (lf 4094074931) (lf 128108541542600) (lf 128654538260526)) (node (lf 1253401) (lf 12685058205) (lf 3514795) (lf 1253401)) (node (lf 88521357631633) (lf 14832738445) (lf 3440993) (lf 88521357631633)) (node (lf 102816082665643) (lf 120960977617098) (lf 10939990040) (lf 102816082665643))) (node (node (lf 112161729937549) (lf 11437260579116744491030) (lf 130307430383788) (lf 12483231802)) (node (lf 32437673615379) (lf 1597507) (lf 3211559) (lf 32437673615379)) (node (lf 1466531) (lf 63228026183699) (lf 3285391) (lf 1466531)) (node (lf 11879686285) (lf 761885) (lf 95667980976156) (lf 11879686285))) (node (node (lf 26939175837705) (lf 12416639157) (lf 1099011914909499570) (lf 14362280022)) (node (lf 85837127663781805736230924) (lf 1026937276964864194) (lf 3522871) (lf 85837127663781805736230924)) (node (lf 56628540137479) (lf 14832803989) (lf 3219847) (lf 56628540137479)) (node (lf 96768768688270) (lf 133606435250403) (lf 13087522846) (lf 96768768688270))) (node (node (lf 1237015) (lf 103916399583387) (lf 7852630109) (lf 1237015)) (node (lf 88521357615247) (lf 15638012103) (lf 3457359) (lf 88521357615247)) (node (lf 11879653543) (lf 5973401625) (lf 86871082516496) (lf 11879653543)) (node (lf 32439284441139) (lf 1612345848116068390) (lf 14362632278) (lf 32439284441139)))) (node (node (node (lf 13745036271623) (lf 12685058227) (lf 1630362445917470762) (lf 117659958689846)) (node (lf 84628054252200188107194376) (lf 4228341807) (lf 3211543) (lf 84628054252200188107194376)) (node (lf 10805829777) (lf 183623408467982) (lf 3539297) (lf 10805829777)) (node (lf 837765199746654370) (lf 1810525) (lf 10201096216) (lf 837765199746654370))) (node (node (lf 1140973575) (lf 101167352135846) (lf 24696946736) (lf 1597541)) (node (lf 50031738740763) (lf 811075) (lf 3244331) (lf 50031738740763)) (node (lf 1384611) (lf 133605092925651) (lf 3482023) (lf 1384611)) (node (lf 26941189349415) (lf 121510263619740) (lf 117658213859356) (lf 26941189349415))) (node (node (lf 7674638256168252850312) (lf 12416524441) (lf 66528306159669) (lf 133055537627226)) (node (lf 8117414157133615939732) (lf 4899528711) (lf 3391803) (lf 8117414157133615939732)) (node (lf 127005875314855) (lf 1540279456911474710) (lf 3441021) (lf 127005875314855)) (node (lf 3288719405) (lf 827491) (lf 128653464518686) (lf 3288719405))) (node (node (lf 30238247673863) (lf 103366643761306) (lf 208914457788476) (lf 30238247673863)) (node (lf 87971601793166) (lf 7181279307) (lf 3293523) (lf 87971601793166)) (node (lf 12416589993) (lf 8120901705) (lf 102264245534736) (lf 12416589993)) (node (lf 63225610002451) (lf 127558852821158) (lf 1876131) (lf 63225610002451)))) (node (node (node (lf 110512261243017) (lf 16443187381) (lf 129758144512170) (lf 12214796342)) (node (lf 7969822186296669536392) (lf 4228243487) (lf 3359007) (lf 7969822186296669536392)) (node (lf 10805780625) (lf 14027423944) (lf 3359079) (lf 10805780625)) (node (lf 4094009387) (lf 6241869853) (lf 10201374744) (lf 4094009387))) (node (node (lf 25840603750411) (lf 1515577) (lf 1666395641519816786) (lf 15704342595)) (node (lf 102815008792731) (lf 1859779) (lf 3440943) (lf 102815008792731)) (node (lf 1482921) (lf 6241820755) (lf 3424627) (lf 1482921)) (node (lf 11142112670088899674126) (lf 23623073824) (lf 133051376877596) (lf 11142112670088899674126))) (node (node (lf 5570256915) (lf 33539064422427) (lf 112434528969722038816768052) (lf 983141)) (node (lf 18144022454287) (lf 127008023060679) (lf 3547567) (lf 18144022454287)) (node (lf 1035923583082487970) (lf 972895731106496662) (lf 3383707) (lf 1035923583082487970)) (node (lf 11879702701) (lf 1876195) (lf 11678277678) (lf 11879702701))) (node (node (lf 30238650327047) (lf 4094124077) (lf 3195139) (lf 30238650327047)) (node (lf 2214846493) (lf 99740291233316286277107722) (lf 3490135) (lf 2214846493)) (node (lf 1400875) (lf 119311240331416) (lf 9664503824) (lf 1400875)) (node (lf 102816619602099) (lf 1908841) (lf 15704809578) (lf 102816619602099))))) (node (node (node (node (lf 548871) (lf 1089971177462849698) (lf 8121032745) (lf 13087653934)) (node (lf 118209782161559) (lf 12685107373) (lf 3350935) (lf 118209782161559)) (node (lf 2214830097) (lf 14832738507) (lf 3318163) (lf 2214830097)) (node (lf 58827831861259) (lf 1558296054712647706) (lf 85772107743256) (lf 58827831861259))) (node (node (lf 5033287691) (lf 11437260579666835947558) (lf 7315742765) (lf 126456320278586)) (node (lf 50029725442067) (lf 1515681) (lf 3260709) (lf 50029725442067)) (node (lf 811043) (lf 63227623530515) (lf 3391851) (lf 811043)) (node (lf 12684992683) (lf 6241820701) (lf 86871887822876) (lf 12684992683))) (node (node (lf 3154370575) (lf 66524279136281) (lf 134156727894226) (lf 126458199326806)) (node (lf 119857371906203) (lf 1679561) (lf 3277107) (lf 119857371906203)) (node (lf 56628540153895) (lf 14295916693) (lf 3424633) (lf 56628540153895)) (node (lf 97318524477583) (lf 106993846205060452603936802) (lf 100066161770526) (lf 97318524477583))) (node (node (lf 99516339658901) (lf 11584834533905444192282) (lf 1693419988130267192) (lf 15704457322)) (node (lf 10551816850933027094542) (lf 7047028745) (lf 3424585) (lf 10551816850933027094542)) (node (lf 7046766631) (lf 5973401685) (lf 3539327) (lf 7046766631)) (node (lf 11879653521) (lf 57731273482311) (lf 1597475) (lf 11879653521)))) (node (node (node (lf 2617368583) (lf 4094107701) (lf 128108407095464) (lf 11677925422)) (node (lf 84628054144109948558278664) (lf 12684992669) (lf 3547567) (lf 84628054144109948558278664)) (node (lf 10805829789) (lf 15906480269) (lf 3473761) (lf 10805829789)) (node (lf 129204361732267) (lf 120960977617050) (lf 95667712540696) (lf 129204361732267))) (node (node (lf 112161730035853) (lf 101717107957927) (lf 7315726385) (lf 14362894422)) (node (lf 50029859659795) (lf 581699) (lf 3309863) (lf 50029859659795)) (node (lf 1859747) (lf 102157552558725185994768402) (lf 3375473) (lf 1859747)) (node (lf 15906250925) (lf 121510666338508) (lf 102265050841116) (lf 15906250925))) (node (node (lf 10035244966473436872712) (lf 12416639145) (lf 133605831098546) (lf 14630559834)) (node (lf 103914386186389) (lf 1630279) (lf 3277113) (lf 103914386186389)) (node (lf 88859811084653856798556166) (lf 1761367) (lf 3375485) (lf 88859811084653856798556166)) (node (lf 96768768655502) (lf 8634112179769926238370) (lf 117658348077086) (lf 96768768655502))) (node (node (lf 17044108140563) (lf 102816351084699) (lf 208914994790492) (lf 17044108140563)) (node (lf 88521357582479) (lf 15638143177) (lf 3490127) (lf 88521357582479)) (node (lf 12416524455) (lf 66526426882073) (lf 10939924496) (lf 12416524455)) (node (lf 63225878454323) (lf 1612345298024710182) (lf 14630469667) (lf 63225878454323)))) (node (node (node (lf 22541666230281) (lf 12148170901) (lf 1630362445917274154) (lf 119858981978166)) (node (lf 119307280507029) (lf 4228341791) (lf 3522841) (lf 119307280507029)) (node (lf 88521223381137) (lf 22414966798) (lf 3162467) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 6241869909) (lf 13087473688) (lf 1053937981860438178))) (node (node (lf 25840603766799) (lf 101167352135830) (lf 24696913968) (lf 1876163)) (node (lf 50031738707987) (lf 1630403) (lf 3309867) (lf 50031738707987)) (node (lf 1417379) (lf 133605361377491) (lf 3506545) (lf 1417379)) (node (lf 26941189316623) (lf 6241853473) (lf 119857237147676) (lf 26941189316623))) (node (node (lf 3422740499) (lf 833265998702641304) (lf 8121131093) (lf 14630715482)) (node (lf 8117414157133615939724) (lf 6912925767) (lf 3506491) (lf 8117414157133615939724)) (node (lf 127005875364007) (lf 1540279456911376406) (lf 3473789) (lf 127005875364007)) (node (lf 3288719401) (lf 860261) (lf 133051511095326) (lf 3288719401))) (node (node (lf 47832447000599) (lf 102816283967642) (lf 3129406) (lf 47832447000599)) (node (lf 87971601760398) (lf 7181393995) (lf 3342675) (lf 87971601760398)) (node (lf 15637815465) (lf 5973286937) (lf 13087408144) (lf 15637815465)) (node (lf 92484965266054652776169490) (lf 1044962122311188646) (lf 15435874339) (lf 92484965266054652776169490)))) (node (node (node (lf 109961364504713) (lf 1499191) (lf 129207784521898) (lf 13087752250)) (node (lf 7969822190145161576584) (lf 1548473) (lf 3473695) (lf 7969822190145161576584)) (node (lf 1335331) (lf 114912656949392) (lf 3424615) (lf 1335331)) (node (lf 7315234859) (lf 6241869909) (lf 126454038577176) (lf 7315234859))) (node (node (lf 2080497675) (lf 31339772813337) (lf 1666395641519816754) (lf 15705071722)) (node (lf 120407194837147) (lf 11953940565911115726914) (lf 3457327) (lf 120407194837147)) (node (lf 1482925) (lf 7852433491) (lf 3309941) (lf 1482925)) (node (lf 11142112670088899641358) (lf 23623041056) (lf 10469965852) (lf 11142112670088899641358))) (node (node (lf 5570453523) (lf 32439015923739) (lf 134705476960436) (lf 128658296356966)) (node (lf 18144022421519) (lf 117661167575234) (lf 3178821) (lf 18144022421519)) (node (lf 1035927981128999074) (lf 118761685926038) (lf 3408255) (lf 1035927981128999074)) (node (lf 11879702697) (lf 1908965) (lf 12214255651) (lf 11879702697))) (node (node (lf 47832447049751) (lf 4094124061) (lf 3227907) (lf 47832447049751)) (node (lf 2214846489) (lf 119860459299010) (lf 3359067) (lf 2214846489)) (node (lf 32438747504683) (lf 1794139) (lf 126453501706256) (lf 32438747504683)) (node (lf 133602945179827) (lf 8121032807) (lf 16241680498) (lf 133602945179827))))) (node (node (node (node (lf 9518817198302440800262) (lf 1089973376486105250) (lf 7047028777) (lf 117659421818926)) (node (lf 118209782210711) (lf 12685107357) (lf 3449251) (lf 118209782210711)) (node (lf 2214797329) (lf 15906480331) (lf 3375457) (lf 2214797329)) (node (lf 90067113590792198824411146) (lf 1558296054712582170) (lf 86871619387416) (lf 90067113590792198824411146))) (node (node (lf 2885902347) (lf 11437260579666835947542) (lf 893005) (lf 128655343566906)) (node (lf 50029725442059) (lf 1450145) (lf 3309861) (lf 50029725442059)) (node (lf 1368227) (lf 63228026216531) (lf 3457387) (lf 1368227)) (node (lf 11611234445) (lf 761933) (lf 10469269532) (lf 11611234445))) (node (node (lf 96217938927759) (lf 66524279021593) (lf 134156727894194) (lf 128657222615126)) (node (lf 33537051025429) (lf 1745097) (lf 3309875) (lf 33537051025429)) (node (lf 30239724199943) (lf 14832836821) (lf 3449251) (lf 30239724199943)) (node (lf 96218744414351) (lf 106994141352965631956762658) (lf 102265185058846) (lf 96218744414351))) (node (node (lf 116560313385109) (lf 103916399648939) (lf 1693419988130136120) (lf 16241328242)) (node (lf 10551816850382935736334) (lf 12101532535098123534344) (lf 3342667) (lf 10551816850382935736334)) (node (lf 3825606697) (lf 5973401673) (lf 83572547584016) (lf 3825606697)) (node (lf 797232803100295312) (lf 1612345848116297798) (lf 1335363) (lf 797232803100295312)))) (node (node (node (lf 4764852231) (lf 7852204085) (lf 1925227) (lf 102266795671606)) (node (lf 84628054252200188107210772) (lf 851282596235411612) (lf 3383707) (lf 84628054252200188107210772)) (node (lf 88521357598865) (lf 5033746447) (lf 3490145) (lf 88521357598865)) (node (lf 129205167038635) (lf 120960977551514) (lf 100065759117336) (lf 129205167038635))) (node (node (lf 1171471) (lf 101717107957911) (lf 24696946792) (lf 14630469699)) (node (lf 32437673615371) (lf 614467) (lf 3326247) (lf 32437673615371)) (node (lf 434221) (lf 102158438002440724053245970) (lf 3441009) (lf 434221)) (node (lf 15906349229) (lf 121510666338460) (lf 10469531676) (lf 15906349229))) (node (node (lf 6493974569610265067656) (lf 12416639129) (lf 2007157) (lf 126458467762266)) (node (lf 121508719730843) (lf 5839069255) (lf 3309881) (lf 121508719730843)) (node (lf 100617059377319) (lf 48934106488855) (lf 3391869) (lf 100617059377319)) (node (lf 96218677297294) (lf 8929260084949279064226) (lf 10604027934) (lf 96218677297294))) (node (node (lf 30238247673875) (lf 103366643826858) (lf 208914994790460) (lf 30238247673875)) (node (lf 87421577519247) (lf 1663051) (lf 3162451) (lf 87421577519247)) (node (lf 11342766217) (lf 8120901717) (lf 95667175669776) (lf 11342766217)) (node (lf 32439284424723) (lf 128108608643271) (lf 14631067738) (lf 32439284424723)))) (node (node (node (lf 40133852274697) (lf 16443154611) (lf 1630361895557480490) (lf 126456051843126)) (node (lf 119309428007063) (lf 4228309039) (lf 3244315) (lf 119309428007063)) (node (lf 10805813401) (lf 22414934030) (lf 3309923) (lf 10805813401)) (node (lf 1053944578930204834) (lf 6241869901) (lf 117657945423896) (lf 1053944578930204834))) (node (node (lf 2080514063) (lf 101167352037526) (lf 1990771) (lf 15435874371)) (node (lf 85231410240267290920763402) (lf 1663171) (lf 3326251) (lf 85231410240267290920763402)) (node (lf 1482915) (lf 1089988771796639938) (lf 3359091) (lf 1482915)) (node (lf 25841409253391) (lf 23623073880) (lf 126454307012636) (lf 25841409253391))) (node (node (lf 5570224147) (lf 1531963) (lf 8121131061) (lf 15435874405)) (node (lf 8117414157133615890572) (lf 5839052807) (lf 3522875) (lf 8117414157133615890572)) (node (lf 819750800968704162) (lf 1540278906820018198) (lf 3506557) (lf 819750800968704162)) (node (lf 3288719377) (lf 893029) (lf 10604183582) (lf 3288719377))) (node (node (lf 30238650327059) (lf 1548349) (lf 3162371) (lf 30238650327059)) (node (lf 87421510402190) (lf 6107521035) (lf 3359063) (lf 87421510402190)) (node (lf 15637881001) (lf 8120901657) (lf 117657408552976) (lf 15637881001)) (node (lf 92487031301390908245950482) (lf 127558852591782) (lf 15436374118) (lf 92487031301390908245950482)))) (node (node (node (lf 109962438246537) (lf 34638441930803) (lf 1941613) (lf 117660227125306)) (node (lf 1269787) (lf 12685025441) (lf 3490079) (lf 1269787)) (node (lf 319523) (lf 1728595) (lf 3457383) (lf 319523)) (node (lf 4094042157) (lf 6241869901) (lf 128653061865496) (lf 4094042157))) (node (node (lf 25840603750407) (lf 66524279136309) (lf 1666395641519685682) (lf 16241942642)) (node (lf 120409073885339) (lf 1646787) (lf 3506479) (lf 120409073885339)) (node (lf 1026919682631073954) (lf 6241853525) (lf 3342709) (lf 1026919682631073954)) (node (lf 11142112669538808283150) (lf 193520221224992) (lf 10603487262) (lf 11142112669538808283150))) (node (node (lf 15944596496403) (lf 11584834534455804051498) (lf 66528306077785) (lf 133056342933606)) (node (lf 17044242358287) (lf 126457260597442) (lf 3260741) (lf 17044242358287)) (node (lf 1384489) (lf 118761685827734) (lf 3441023) (lf 1384489)) (node (lf 97318524493969) (lf 1941733) (lf 12215148598) (lf 97318524493969))) (node (node (lf 84023517546404981246148614) (lf 4094074909) (lf 3260675) (lf 84023517546404981246148614)) (node (lf 2214846481) (lf 128656552321218) (lf 3391835) (lf 2214846481)) (node (lf 58827831877675) (lf 51133398212635) (lf 128652524994576) (lf 58827831877675)) (node (lf 133603213615283) (lf 7047274569) (lf 983075) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9e15682b307cd 0x19a608f812507d1 0x126a28dc55b0a35 0x151c25d449b8ab6) (w 0x19841bb859c8977 0x19b62a385448cd7 0x19be2a285470a5d 0x12e2338c3cb07e1)) (q (w 0x151c28544b98ab6 0xef42a2c5450ce7 0x19de1fe84628ceb 0x19e632780b30c49) (w 0x19ee072849b0a0d 0x19f6247855908e9 0x156233fc55b0a0d 0x1a0e28386818ab6))) (q (q (w 0x1a1e1de868588ea 0x147a268c55b09a1 0x1a261f6851f8912 0x11d4340c6810a85) (w 0x1a360b8840c8d17 0x1564347c55b0a59 0x1a4e24684a08d23 0x14b234ac1490371)) (q (w 0x158c23a46978972 0x11d424685648d33 0x1ac11a44a18942 0x1a7608383bc8d37) (w 0x6ea34fc0b301c5 0x4ac00446a18306 0x130e2a484c28d47 0x11ba10dc21b08b9)))) (q (q (q (w 0x3d2352c45704f2 0x154428446a7854a 0x20c07a46a98a9e 0x18b42f580088d57) (w 0x18442ef80088d5b 0x1abe288850e8bbf 0x13b2358c53309d5 0x121c26444ed8a22)) (q (w 0x13f62ad84fc890f 0x178c00446b38a0e 0x17bc00445e38c3a 0x13f42a645ef8c62) (w 0xaf424284e28d6b 0x157c23a46b78952 0x1ae624484bc8abf 0xe2a2f9c5f30011))) (q (q (w 0x98235dc2b70572 0x151c27c46bd83d2 0x1b062ad84f68d7f 0x14cc2b046c38a86) (w 0x6f425ec475097a 0x130624684c08d8b 0x184e30983690c35 0x153a363c6c10a0d)) (q (w 0x122c24f46c98aa2 0x190c2f5813e8917 0x17ae26e82bc893f 0x121609884850951) (w 0x141a254c4f706a9 0x8e225cc1bd0972 0x17ba27bc1270256 0xae41b046438182))))) (q (q (q (q (w 0x1aa41df46cb856a 0x1b362ad84e88d53 0x1b4618b86cf8a0e 0x127227fc55109fd) (w 0x12ec264449d8d62 0x33606680688977 0x132615a82bb07f1 0x221f5c3fd07d5)) (q (w 0x222edc5db0c0a 0x174a27bc6cb09ee 0x1a22eac5d50786 0xf842224069842a) (w 0x49c0ad46d387b6 0x158e288856282b7 0x9ba36ac4a101c9 0x14c236bc28303f6))) (q (q (w 0xda430644898912 0x156c29145318c0e 0x19be33784688c0f 0x1b6613e818304c5) (w 0x148a29dc5470a75 0x156c29b46db8d1e 0x20c08480f08a6f 0xad415c835a8213)) (q (w 0x18540a4864e86b7 0x1b7e2a283be8dbb 0x1052370c54308d1 0x9c236dc4330db6) (w 0x6fa371c2110432 0x152423b44bb8976 0x4c400384a30dcb 0x1ba61bb84668dcf)))) (q (q (q (w 0x6fa29cc5510a71 0x9dc23746eb8306 0x11e423b80068ddb 0x123c291841288ef) (w 0x123e228843e88f3 0x18320acc12702b1 0x11c2291c62b0306 0x123426b46ef8756)) (q (w 0x135e12286e8891b 0x3da36fc3770dbe 0xf6c1e746e980d6 0x13442a643cf825a) (w 0x1bc61d5846c89a3 0xefe1df854508d1 0x73a274c68f09d1 0x10d2347c14102f6))) (q (q (w 0x14cc293466f8cde 0x14962a885248a4f 0x6ea379c48d04bd 0xae41c846978d2e) (w 0x152427746f5856e 0xff41df44ef89ba 0x1bde2108472877f 0x147237cc4210865)) (q (w 0xd1c165451d8a8e 0xd1e174835c8597 0x119a37dc3050719 0x149c20a46fd86da) (w 0x16542c580088dff 0x1c37284dc8b17 0x5c00984dd857a 0x23c048806300be)))))) (q (q (q (q (q (w 0x7bc373408f8202 0x4cc00446e583d6 0x1ade35b81308267 0xec21e6c3db0799) (w 0x14d21d7c3af0592 0xcd41ae43b18a22 0xd261a484448e03 0xe421a3c34706c1)) (q (w 0x80422646fb8df6 0x11d434084668e07 0xee2382c4510d03 0x13fc2ae46858d0a) (w 0x1c2623a83830e0f 0x1c2e17882f709b9 0xeda386c0c104e1 0x1042387c3150d9e))) (q (q (w 0xa5407047118842 0xc8426e47138166 0x28c1c343218652 0x19d423440a385ea) (w 0xee2194c3fd06ee 0x3d233ac3850d66 0xec4287410f821e 0x1c561ff842e8763)) (q (w 0x1c5e1de86cf0621 0x13e627c86730771 0x158e23a856309f5 0x1284389467386aa) (w 0x1c6e2ae84748e33 0x1a12254c55b0951 0x15442ae455b8732 0x157623a854f8a9e)))) (q (q (q (w 0x138c15e471d88da 0x1c7e14c860289c7 0x15662ac867f076d 0x19ca27dc51109f5) (w 0x11ca33fc07d0532 0x1592390c4750a9e 0x99623a8265091a 0x132a391c2df06b1)) (q (w 0x89c2b284cb89b6 0x153c237472588ea 0x155c239454f88ea 0x143e1dc850f0a22) (w 0x155e21783b1076d 0x1c9e18884e9085d 0x19da394c4cb0455 0x56c119468b8d16))) (q (q (w 0x113410b845c8e57 0x1acc1dd472d888a 0x1cc616a83508e5f 0x11d2399c07d01c1) (w 0x1afc1a946918d22 0x93411947358a16 0xfc434683f88e6f 0x134c2a8871a8d1b)) (q (w 0xe1a2a8c26309a7 0x1b1c1db47398166 0x2141bd473b86aa 0xaf239ec35906c2) (w 0x151423144e189c2 0x15662ac84748a8b 0x1b3e18a86cf0775 0xef2277c4ef0579))))) (q (q (q (q (w 0x144428146d18da2 0x14462b084748a07 0x89a275c4eb0a66 0xbf420c453380fa) (w 0x1cfe26982608ac3 0xeea2e1c71f0b85 0xe64341c4750d06 0x11d438383848e3f)) (q (w 0x1d0616a83108e0f 0xf3a3a1c2cd062d 0x4b41e643cf8576 0x81e0958206879b) (w 0xf420abc12702ad 0xad416e43d1825a 0x816095820485bb 0x65a0c9c1290325))) (q (q (w 0x4a40ca41978252 0xbf615b82fc832b 0x57219bc2b9066d 0xad416f415d824e) (w 0x4ae095820285bf 0x1172101c3e10435 0x4a40cc421b87c2 0xbfe15b82fe8333)) (q (w 0x10321f0c3dd0815 0xf7c21543dd87ba 0x626090818887bf 0x102217dc2af05f5) (w 0xf6422d440987aa 0x7e609181f88817 0x7d20fbc12303ed 0xac419841f58246)))) (q (q (q (w 0xcb6158832c8663 0x61a197c2b1065d 0x47c0a641878242 0xf1e09283c6829b) (w 0xf221e2c1250789 0xa6439943c9824a 0x10ae157870a881b 0x1a190c2b10641)) (q (w 0x120c003445b8902 0x11ee23d800688bb 0x1a23ec47d000d 0x128c098400788fe) (w 0x1206252813088ff 0xaf2098c4a70261 0x139417342bd89be 0x11d62b2847485cf))) (q (q (w 0x1242173c54705cd 0x136c24a448389b6 0x125626d84988923 0x12c224cc5490a29) (w 0x152c23d44a38a92 0x11f62a0847c88f7 0x1202003c52b000d 0x14ac15e44818a56)) (q (w 0x129628284f2857b 0x138222dc50508b5 0x136425744a78a0a 0x12c626c84b6895f) (w 0x2222ec4d908b9 0x4dc0044127824e 0x4b60968008826f 0x2208ec11d0011))))))) (q (q (q (q (q (q (w 0x4d400441298252 0x12de2f38008826b 0x2226cc5f10011 0x17dc00444db8b82) (w 0x13862fe800889bf 0x22272c5a90011 0x17ec00444f38c02 0x262b680088a0b)) (q (w 0xf1a09fc5e9027d 0xacc1e243c78566 0xf2615983c8878b 0xf121e3c3d3078d) (w 0xf4c1e443c587a6 0x145631a85f28793 0xf421e6c2bb0799 0xaec09643d187b6))) (q (q (w 0x4762f2811c825b 0x13621edc2ab096d 0x18d409f44b78c66 0x13662e584da827f) (w 0x138226dc63909bd 0x16c427244df8c7e 0x139632084f289c3 0x22279c63d0a09)) (q (w 0xa4c36c40098aea 0x14ae235842e8a0b 0xe241ab80df0631 0x144427f86bf0d62) (w 0x1d0218cc71b0abe 0x13fc38d454185ea 0x152617a87088a8f 0xd4a2a5c45b098d)))) (q (q (q (w 0xd222b2c4670d86 0xd0c22643498682 0x12740714343888e 0xb5c16784dc893b) (w 0x16a6348842e8adb 0x13d2051c3a10145 0xc7c22445b188ba 0x170625080e08893)) (q (w 0xe122f3c4210e41 0x1d42b245e98d6a 0x17c60d483de8acb 0x15922f9c1e90d35) (w 0xb3c2154565848a 0x10842a745f785ae 0x17ee03580f48a9f 0x17f621484270d6d))) (q (q (w 0xd72300c421085d 0x13bc1974635863e 0x13be041835c865f 0x11b234dc4510e39) (w 0xf1421e46b18842 0x1ade1e584188d6b 0x1172361c3010621 0xc5c18880250016)) (q (w 0x1c2605e838e8db3 0x67e219819f08dd 0xc0e18183010821 0x1ac2385c6a908e1) (w 0x1a404d46b188a2 0xfe417583f28e43 0x1cce39a83b885d7 0xf2c35b83050ac1))))) (q (q (q (q (w 0x9cc1098204860b 0xb541aa456184ea 0x10640c783de8e6b 0x63c1394741883a) (w 0x109c217418f850a 0x18d603586348e8b 0xe3a3a3c2ef071d 0x804119474985fe)) (q (w 0x107418485f08e97 0xbc07945f18832 0x1d3e0ab83f28e9b 0x8e411b8211040d) (w 0xd7c01787428ea3 0x9ba3aac0f70ea7 0x128c0c34757840a 0x14ec21d44a388fe))) (q (q (w 0xfec1f847598abe 0x155e21085568eb7 0x1d761e4849908fd 0xeea3afc1a90325) (w 0xec42194761820a 0x1d9622884708ec7 0x1c4a3b3c07d01c9 0x84c095471380fa)) (q (w 0x10bc1d883bc8ed3 0x15162a283bc8ed7 0x10d23b6c0130119 0x1dc61de876f8762) (w 0xd423b9c32706a5 0xff421a4351864e 0x1dde35182708eeb 0x159622883270ac9)))) (q (q (q (w 0xef2287c3ab0a1d 0x41438547638ec6 0x87c0fa470b8756 0xf1421d843d064a) (w 0x121423f85190986 0x5d41ee41f58bfa 0x11542fe421f85da 0x100c0fa42ed88ae)) (q (w 0xa0413f827d080a 0x11b423384630cee 0x14dc22884710d62 0x19b428486c90a0e) (w 0x82435a41f58a16 0x10842f585fd0932 0x11bc1d183a70806 0x11c423384630cee))) (q (q (w 0x1b24283853708a2 0xc96285866d0a12 0x130e202824708d1 0x156235ac6af0775) (w 0x20c2c747798756 0x1df636683168ef7 0x186c30983770ef5 0x1dee1e5841c8c27)) (q (w 0x11ca3bfc1e10399 0xeac239478184fa 0x1e1617a83868f07 0x1e1e20184050bf9) (w 0x1e2605580af08b9 0x19d23c5c0c10721 0xf043ad478d8736 0x1e460c882728f1f)))))) (q (q (q (q (q (w 0x105a3c9c66d08c5 0x1acc1c1479585ea 0xc1c17e46b38772 0x142a17ec41d0836) (w 0x5c08383bd05ce 0xb9e22f846c802f 0x16923cbc1510391 0x134437b45a5820a)) (q (w 0x1bda3ccc27d0a0a 0x60c34b479b8d52 0x85c09546978df2 0x11ba3cec44d088a) (w 0xba416f4425884a 0x11323cfc36106ba 0x85e19a8445042e 0xcd410b812b0899))) (q (q (w 0x85e1bb83be8257 0xefe0948127039d 0xfc41fc817102ad 0x10743af8418888b) (w 0x5b410382348ebf 0x1d463a8815b0276 0x10fa10bc245042d 0x13040dc443f8a72)) (q (w 0x1e860f882248373 0x1b9e15983d30dcd 0x11923d1c5f1071d 0x1a8c11947a588a2) (w 0x7ac13c825e8f4f 0x108423747a98522 0x29402f80c88f57 0x106c183841c8193)))) (q (q (q (w 0xe4022856a860f 0x1ebe16a83168f5b 0x1ec614d82970b89 0xd4a3d9c0450da9) (w 0x1bcc23a47b580fa 0xe6c39783868de7 0x61c22d84b4870f 0x177c14885e2830f)) (q (w 0x1cbe09381c88737 0x72a3dbc13f0252 0xda433a47b984d6 0x4a4351826e8ceb) (w 0x170e3d885c28f77 0xb0c137872d0409 0x1edc3dd818b0572 0x1ec62ed8515025a))) (q (q (w 0x178a3dec13f0251 0x177c14b82910f62 0x1efe14c85de8f63 0x94c151829d0f61) (w 0xc523d8c24f04a2 0x13a617a86f909d2 0x80e22383430405 0xb723e0c2f5070d)) (q (w 0x86413742dd85d6 0x5cc0b681c88433 0x5ce193867482db 0xbfe1c886fb05fd) (w 0x190a10cc2110431 0x13cc27085e30f82 0x21c27b4675813e 0x1f0e1bb862a89ef))))) (q (q (q (q (w 0x177a3e2c1070651 0x1f2627b87c78522 0xf1a3e5c073011d 0x1f3e24287cd8a32) (w 0x178a3e8c2f50621 0xdec1ac47c98f92 0xafc15c82b50586 0x7840e587d38252)) (q (w 0x223eac7b10012 0x1f563ea87d7808e 0x1f6606086f50251 0x1f4a3edc4510dbd) (w 0xbf433a47dd8f62 0x30405d84e10202 0x4b43ee87d504ae 0x1f563e487b10b16))) (q (q (w 0x81415c82c30e59 0x1f5437182750d46 0x1f74096851509ee 0x3ac13946e38f92) (w 0x1f26060827281d7 0x176c3eac2970bbd 0xe641d585b48fbb 0x198e22886628fbf)) (q (w 0x1f8637184f70fb9 0x1dca1b6c36d0ac9 0xf0c30b44f989f2 0x15bc14b85708acb) (w 0xbdc17883208adf 0x14e00c80528643 0x19d22b8c7bf09b1 0xadc16081050e82)))) (q (q (q (w 0x95c0f08009077e 0xaa21dfc0f3025a 0x1f7407983bf0f72 0x1ee63d884e1077f) (w 0x4fc3dfc6a304e9 0x7740e182730506 0x1d0431e47e383b6 0x4cc3cd82b70582)) (q (w 0x1edc1b481050756 0x9dc142828309ca 0x20c35687e30552 0x1e6e09687d701e2) (w 0xbf408287c109e5 0x27c09682a904d6 0xbf427484f284d7 0x190c13581d10386))) (q (q (w 0x1384096879b0182 0x1f7401787b10fae 0x9ae2b8858b0f72 0x2ec3f182870551) (w 0x162c3d8826b0fba 0x1ee614c84d88f37 0x3ca3cdc79b0ae1 0x9ac3cd85710176)) (q (w 0x1e6e3f182a884d7 0x1e6c3f0808901e1 0x1f7405d828701e6 0xbf23f2c26b0116) (w 0x85c31c47e78322 0x139409987970756 0x1e6c14282830f6e 0x22437187d30fc6)))))))) (q (q (q (q (q (q (q (w 0x177c270810101e2 0x9ac04587dd0fae 0xbf210bc0f30fca 0x112217ec191025a) (w 0xbf42794449889e 0xbf610b80c10fba 0xefa36dc2f50db5 0x1f7407780890dc6)) (q (w 0x1f94270826b0116 0x4043e040ef842e 0x3042f7809f0fae 0x40435383be8203) (w 0x85c17e84e101de 0x3be13587dd0fca 0x15c2080c36b0e75 0x65c0b640ef81de))) (q (q (w 0xff4218416d8272 0x1a642768314832f 0x9ae29d8440842f 0x104a17ec4210b51) (w 0xd0c10d43bf8306 0x1a24288421b888e 0xdac2d143438786 0xddc2cb443186d2)) (q (w 0x10ba218c4310c96 0x81c11945a98a5a 0x161c1bb85d68d13 0x1a9e27b84308b0f) (w 0x161e3e382950b0e 0x14c630184f70a61 0x11c09382bf003d 0x4443d8809d01ea)))) (q (q (q (w 0x177c0408237029e 0x161c29887b106c6 0xa5426c82930522 0x3e43f38674813b) (w 0x3dc06080bb01ea 0xf42148c257025a 0xae409343d18576 0x161e04386ac8a63)) (q (w 0x1cb2371c1250dcd 0xac419746d38da6 0x61e0908186865f 0x1e1a2fec3d70bf9) (w 0xf5c17646e787aa 0x1cb609f86a285db 0x1d9a34fc2950d3d 0xdd400b473b8532))) (q (q (w 0x1d9e1c9838c802f 0x143a3c3c3c307d1 0x1eda3cdc09d04fa 0x7323e0c24d0496) (w 0xf723e9c02f0282 0x1a72175c3f305d6 0x132409447e38d5e 0x108420947e58392)) (q (w 0x1cb23f3c5430c0e 0x741548179034a 0x11c04080ed07c2 0x7f435184d9057e) (w 0x7240e682370466 0xb543be8542803b 0x1f841fe86ad08d2 0xa5427284d909b6))))) (q (q (q (q (w 0x7411d802f013a 0x1f1c3f281cd052a 0xff43f38468803b 0x175c2e885d50ba6) (w 0x5e611d809d052a 0x1f1c1258257040d 0x1ac39a8586834b 0x150c36081a50472)) (q (w 0x1f1c04e83fd08d2 0x1a720d2c4db0476 0xb5418b86cd0a0e 0x168c330864b0b06) (w 0x1ec4017809d034a 0x6340bc80470fc2 0x7240bd81cd0fca 0x5e63e387c1003a))) (q (q (w 0x84c26c80ed0551 0x5e411b82330d12 0x1f1c14a8257003a 0xa5426c401d839a) (w 0xc94107875c81db 0x1394285866d0cee 0x2741f483e70cd2 0x146c13b801d0282)) (q (w 0x55421084db0a0e 0x59c1eb87c7003a 0xaa421a842f0342 0x16da0bcc50d0912) (w 0x13941fe84610dde 0x9dc00e815502f2 0x142436487c70552 0x16dc2fe878282f3)))) (q (q (q (w 0x115422b86370bea 0x119c202840307fa 0x19b40bc84e508d2 0x274284850b0d92) (w 0xaa413b801d02aa 0x1aec09341798f8e 0x5e41db83930fbe 0x1eda0bcc01d013a)) (q (w 0xaa40bc828b051a 0x5e63e3801d029e 0x136c27287c50b15 0x1ec411880f50fae) (w 0x740aa81790476 0x1c2a0bcc0ed0f8e 0x13dc35641a188a2 0x8c616a83ea834b))) (q (q (w 0x9f438582ed0f35 0x8e62fa8637013a 0x8e420182cf002d 0x8c42ce857d0986) (w 0x141c285851b0cda 0x3e40a0809d077a 0x5540bc81110226 0x69427287c7003a)) (q (w 0xb4417640178f8e 0x91c283851b07d6 0xca41de85450ed6 0x169c2c285b707fa) (w 0x44400b85bd0b5e 0x5540a0809d021a 0x5e407c87c7003a 0xb440b382ec802f)))))) (q (q (q (q (q (w 0x19b41f5843508d2 0x1434285851b0912 0xef42a2876b0a0e 0x172407c8141013a) (w 0x17442eb83fd0b7e 0x5e43e3801d02aa 0xa4c2ed8295002e 0x7614985da802f)) (q (w 0x12e049804b0195 0x132065c1930835 0x1e9a009c0130066 0x1e4c2974179824e) (w 0x106c18383de834b 0x197c1fe86668463 0x2740d284348473 0x19ba0d2c01703a2))) (q (q (w 0x91e00b81d1013a 0x3d212bc2dd07f1 0xa8c1538237038a 0x3b400e80170f8e) (w 0xb54254852c8527 0xa5604e829300d6 0xa542be869d0b39 0x5540f080ed0102)) (q (w 0x1abc3e3801d002e 0xa5604e82930a6a 0x10d4168c3fd09b5 0x55427281d1052a) (w 0xa563e3801d002e 0xff421a87e30a69 0xa542bb85970c8a 0x13940e8809d02aa)))) (q (q (q (w 0x1f1c14980870102 0x5c00e81e101da 0xb762288648852b 0xd5422882d50cbd) (w 0x21c035809d05ba 0x69407687c70526 0x10d429686c109ca 0x8cc0fe801703a2)) (q (w 0x1f1c27282470476 0x7740ed872d052a 0x8ec1198017003a 0xa543e384e5048e) (w 0x2742648178813b 0x1f1c27282470476 0x27627282d1052a 0xa5404e812d05d5))) (q (q (w 0x5e00e801703ba 0x7614282830f6d 0x27609e81950dad 0x80a076c0850469) (w 0x54c1e641a58402 0x114426f42478436 0x7ec396429389ca 0xb760cd84a2852b)) (q (w 0x1cba183c3fd08c9 0xb043a04325854e 0x3ba1f0c2bb056e 0xf8439743e78542) (w 0x9cc144829488c3 0x79414a427584ea 0x7d41dc428983c6 0xeec1d886f88773))))) (q (q (q (q (w 0xcae195847688cf 0xd8436582e90595 0x6b420d42cb86ba 0xc7c3b341ad8462) (w 0x8dc0a9829485d3 0x54c12b44a3846a 0x146e2ae87648953 0x11261c2844908e1)) (q (w 0xfb2297c1dd0f2d 0x64429743ed85aa 0x14d60f882268a5f 0x183a2aec12d0435) (w 0x18622cbc017052e 0x222d3c60f0306 0x159a2d7c4e1020a 0x1e82082c1050206))) (q (q (w 0xddc1db45c9802e 0x6e60dc84748bab 0xcd437d82cb0719 0x18de00b85108597) (w 0x1cfa322c23b0551 0x92c2ae4649802e 0x19be02281bc8c97 0x4c2186c30d07bd)) (q (w 0xf7e1ec8163041e 0xefa34ec29b09b1 0x8b40e446d78842 0xb0c369422d84de) (w 0xbaa369c2bb0572 0xd407146ef8282 0x129e1d184a68df7 0x14c638185310e95)))) (q (q (q (w 0x1c2e1d383a309c5 0xef20d2c1a50a61 0xe9c253453186e6 0x1cbe28b83c6894f) (w 0x1cd622884570f9d 0xeda008c0110299 0x8fc24242e785ce 0x5543d3473f8486)) (q (w 0x1d760bd81b88e83 0x150a3b3c04701e5 0x9dc154447988f2 0x1e0e29384128efb) (w 0x1dda3c9c6a50261 0x11da3cbc2870176 0x1ac36a479b815e 0x1e9e05085b28f43))) (q (q (w 0x1f1621087830c6d 0x1f1e2d983ab0d05 0x112636484ff0891 0x11da3e7c4890c6d) (w 0x1ad426a47d780f6 0x9f405083ab04c2 0x5c38c427d802e 0x6fc06f822a89ab)) (q (w 0x1c66055879a8d6b 0x9ec0a3814308fe 0x99412f87a90d6a 0x11d424684cb0982) (w 0x1dc3eb479b802e 0x1f5e1b983b68f53 0x1bce00b81830de5 0x4c41e284530879))))))) (q (q (q (q (q (q (w 0xec22d44538a2e 0x2cc22447e3807e 0x5c05986bd0732 0x1af60c1825e8893) (w 0x17023f2c3c30f89 0x149420b45f38be6 0x1fa61e187e78e36 0x8da3f5c0170cf9)) (q (w 0x6fc072814100d6 0x16ee22885ba8fdb 0xef20fcc54b03f1 0x125c05c454b8cf6) (w 0xac41ab40b988fa 0x7342ed467b855a 0x7440178141036a 0x48c02c81f8836b))) (q (q (w 0x7e61cc847080b3 0xc5a3f7c283027d 0x1a1c36a84ed069e 0x7d43b047f18d32) (w 0x1140df47f38756 0x1fde02285c48feb 0x53e0ef814f0399 0x1b120efc6910869)) (q (w 0xec421746918292 0x1dbc1dd43b18776 0xea41d284e28d8b 0x18bc2a4863a874b) (w 0x54c34443a98562 0xf641ea84628edf 0x1fee05684dc8ff3 0x1ff615d82b507e1)))) (q (q (q (w 0x19923ffc0b30c1d 0x124c03f45238a46 0x124e25e81be80ff 0x12a225dc4bb0455) (w 0x7c432444a98796 0x11f424b80b6897b 0x2c417c8388816f 0x125e0d187bc85f3)) (q (w 0x192607d80ff0ad1 0x16f42eb80a10a09 0x1c8407645058c56 0x4f40f34721810a) (w 0x16942b548018276 0x1142e3456b8c92 0x3bc2cb85da8b4b 0x19262e181110b2f))) (q (q (w 0x15a2401c7bd0461 0x20160eb85730142 0xefa3d3c7a70c3d 0x2cc31548078786) (w 0x41c2b448098caa 0x1382082c1050b0a 0x202e2c585858206 0x6a63bd81a90d6d)) (q (w 0x16f235bc7c30b21 0x1bec2e6477b8756 0xe642cc45cd8aee 0x17b40fa86528df7) (w 0x7d631786550b6a 0x34406a834b00cd 0x3460f182a880cf 0x1eb42a541198232))))) (q (q (q (q (w 0x49c119434b8d3a 0x152e36986a30da6 0x16d601a81d70d2d 0x92c2aec72d0ab9) (w 0x46614681188497 0x91e09d82470e6d 0x1e620d2c12d0349 0x1992329c3ab0142)) (q (w 0x9f42de45058a0a 0x1a74337427d8c56 0x160c2da86648cdf 0x148c3f246978c56) (w 0x18ac33386610cca 0x1a7407e86868a47 0x1cde34e86868ccf 0x201a3b7c13b0edd))) (q (q (w 0x15fc2c085730842 0x8dc36581268b03 0x1d0e3a1835e8f33 0x1ecc02287c380d6) (w 0x22c218836301fa 0x199c34e869909da 0x199e09f81268117 0x16a2370c67d0dc1)) (q (w 0x1a2c2ac867d08d6 0x22c26c446b87fa 0xef40eb84b88117 0x22c2c544b9806a) (w 0x1f960c982308b53 0x1b4c1e5812705d5 0x8dc0a084b8900f 0x16f225cc0350f42)))) (q (q (q (w 0x1bba406c6650ca6 0x60c3e281b90782 0x35c1c985588ddf 0xa3e14782a881af) (w 0x173634e87a70b99 0x1a940f6842108a5 0x129c2678249025e 0x14e42318403080a)) (q (w 0x1c6c2ac85430a9a 0x168c22887050cfa 0x16242c985910b42 0x4b4401412f8b36) (w 0x6f20f6c28b051a 0x18dc0a086b90f5a 0x6c440085730d12 0x32a229c1d10d3a))) (q (q (w 0x19406b830d025a 0x1cdc07f84530232 0x45c0d881ed0552 0x1a7404583e3025e) (w 0x32e2a5876f043a 0x4b40a0875d0359 0xaa40e880cb0d12 0x4bc08b876f03da)) (q (w 0x1a7404583e30a96 0x1de42b440cb843a 0x1a742b580d78972 0x114e07d84e0861b) (w 0x153a065c0cb0e6e 0x12e613b84f30526 0x14b4219842109e5 0x1bbc2f144cf8cfa)))))) (q (q (q (q (q (w 0x1dbc15481d109e6 0x152c09784b9022e 0x87434e808b07c6 0x1bb415444b98196) (w 0x1bbc33e81d10a9a 0x16e42d685bb0842 0x46c39b80fb0b7a 0x4bc06584b9061a)) (q (w 0x1a7410e854b0ede 0x1fb2065c3e30116 0x1412097c0ff006a 0x8da25cc69d09a6) (w 0x201c0a984a9010a 0x26403282068953 0x1392032c08501da 0x19603286ad06d2))) (q (q (w 0x134e1b181170952 0x1a0a254c4a90b51 0x85404d45058ef6 0xd7c16d8207003e) (w 0x1ab400fc08501da 0xd8c2b5850506d2 0x1a7406585a909a6 0x17ca16dc4a90ede)) (q (w 0x18ac2de827d0142 0x2641a280688143 0x1a604280ed06ba 0xda42de80fb0141) (w 0xb6c08d80690d5a 0xd8c34e85a909a6 0x16d430f42db8196 0x167c2da85668953)))) (q (q (q (w 0x12a42bb44d38b22 0x203431544a98c8e 0x16cc329861e8a73 0x1a429c83690c8e) (w 0xda400f84a88a73 0x1dbc1b1869709a6 0x15342538792803f 0x19f438e81d503a6)) (q (w 0x10841b984510dde 0x16442cf85a30b42 0x1a742cd85890b26 0x46c1b180648953) (w 0x7c254811b0a72 0xd8c16d854b0ede 0x7e045869d0196 0x38c0a088050cdd))) (q (q (w 0x1ac2608693046e 0x1961de834b0a26 0x32e1fe81d70869 0x159c2ce867d0a5a) (w 0xb6e045869d0b46 0x1e7a1a5c0850ea1 0x11ac2c144a9810a 0x1a7434380ff0afa)) (q (w 0xd43f844d3803e 0x1ab41b4858301fe 0x68c0d684430952 0x1cac0f682a903ce) (w 0x134c09981170362 0x1b4c00f82db0d3a 0x1a743d680648953 0x8da032c4a90ad6))))) (q (q (q (q (w 0x1ab4269c08502b6 0x1cac0f4827d06d2 0xccc0b787208a73 0xcce042835d046e) (w 0xccc35683690141 0x15ac03283630a72 0xb6c34e81b10952 0x68c0d64065803e)) (q (w 0x2860f682a903ce 0x8c40a0817b0fe9 0x28409d81390d12 0xf3c16d830d022e) (w 0x19434e84750982 0x14120f6c1b1003e 0x1a742b585cd06d2 0x160c0bd812e861b))) (q (q (w 0x1ab409c83690462 0xd2c18681170142 0x11d424584c103da 0x6c403283cf0d32) (w 0x19600f82db0d3a 0x120415e84290e29 0x115422b8249099a 0x1d142a186770dc2)) (q (w 0x28633e852d07fa 0x4be39581fd0e59 0x9f20efc3fd03bd 0xa3a0f6c5bd01f6) (w 0x92609d813903ca 0x1f920adc15b0d11 0x6ea13ec3cf0232 0x11d40bd84c1008a)))) (q (q (q (w 0x84c15481d1035a 0x9f4124872b02b6 0x16a408d854b079e 0x19400f869d0362) (w 0x19742da857c80cb 0x10840cb427d8c4a 0x14b4065828f8afe 0xaa40e8827d0cfa)) (q (w 0x7f42ae8697051a 0x7f608b81b10e56 0xa362b986f30afd 0x8dc07f80350f41) (w 0x14b40e8816b051e 0x32c14642bd8cfa 0x14b415e82a904ee 0x91c34b81e90cfa))) (q (q (w 0x7f608b81fd04fa 0x4cc097c1b1025d 0x1a740fe81190da6 0x7f62d48065003e) (w 0x1a740d8853901ad 0x7f42b585a9003e 0xd8c199830c848f 0x91c34c80d70916)) (q (w 0x7f42d4869d0ad6 0x197432985b681af 0x14e434342478c4a 0x35c08d82490362) (w 0x7c34e81fd0b52 0x16e437985ac851b 0xaa413b828d01f6 0x1cac0f4812f03c6))))))))) (q (q (q (q (q (q (q (q (w 0x7f406b811b0492 0x16a4032801f0362 0x14b437c865c81af 0x1ab2097c1d10cfa) (w 0x198a0fec3690696 0x7f40cb86770842 0xaa429181d1025e 0x45c0d8815b0516)) (q (w 0x4be33e85430a5a 0x32e13e80cb0b01 0x197c32e84510f55 0xff433480a0832f) (w 0x150c3fc855f0a3a 0x1ac356867b0cfa 0x13ec10e823501da 0x7f40cb82070d32))) (q (q (w 0x5ac15482770a46 0x4bc09d815f0d12 0x6c408b867d0a9a 0x7c032808b0d3a) (w 0x32a050c0d70b52 0x19f438d852d0a4a 0x7c032869d0972 0x77a065c0a101ae)) (q (w 0xaa40f6824703a2 0x1cac0ad81e90426 0x284065811b0492 0x1a740d885a901ae) (w 0x7e26c801f00ca 0x22c00f824f0b15 0x1960eb8770803f 0x49a045c4210e39)))) (q (q (q (w 0x5e2050c74b0da6 0x4fc0bc40cb87c2 0x54c0ba83f281af 0x6f401a800881db) (w 0x11d426080d70232 0x27414382a903a2 0x3b417581410362 0x45c15480cb07a2)) (q (w 0x32a04ec24f050e 0x7c2d480d7849e 0x13cc1d586b081db 0x1534097c4df09c2) (w 0x28404e80ed0cfa 0x7c27285a9049e 0xa3c2be40ed8d3a 0x4ee04f80e3006a))) (q (q (w 0x54e34383690f8d 0x56e14381170551 0x9d20afc4d302a5 0x7440f381a30276) (w 0x57c0d8824f02b6 0x122c33e852d049e 0x16a407680d70d32 0x6c434e801f09ca)) (q (w 0x56c15e84da8277 0x139407680d7049e 0x16a409d869d003e 0x1c841a2809a81af) (w 0xd8c11b835d02de 0x35c0a98687010a 0x13942d4824f0276 0x1a435640858d3a))))) (q (q (q (q (w 0xaa2034c36306d2 0x7ec3968289050a 0x46c127809b8e56 0x56c034868681af) (w 0x21408d80d703ca 0x1a7400f85a9049e 0x1a627280ed0362 0x282042c28501a1)) (q (w 0x32c14740a1849e 0x19f4296809d0afa 0x1a742b5815b03a2 0x1a405080ff049e) (w 0x27600f84e50b52 0x6c400f80f90135 0x16ec13b854e8137 0x32c0ad82a90b72))) (q (q (w 0x274076809b03ca 0x1a407c80fb0142 0x1a7427285a9049e 0x187a00fc4d9003e) (w 0x1e62034c59106d6 0x41c3434087810e 0x118c3ad84da8137 0x19b427284510d16)) (q (w 0x1ab415a836b0abe 0x4b426f808702f2 0x1a2a04ec5e3002e 0x2742c540a188a2) (w 0x26204ec54b003e 0x85415f82c306f2 0x8d40bc8087040e 0xe2a043c1110102)))) (q (q (q (w 0xb0c15b82c10766 0x152c04340cb8572 0x92a043c01f013a 0x27612686d3026a) (w 0x5c37040d1810e 0x136c27285e307fa 0x178c00b870481af 0x1a9c076c4df09ca)) (q (w 0x8ec12780d1003e 0x13e42f74087810e 0x34603584df0b0e 0x162a083c0830b15) (w 0x47c1ef413b8102 0x5ae00b826082bf 0x97a0b7c01704c5 0x5c3504175802e))) (q (q (w 0x77e09082dc832f 0x192a0f3c1250e69 0xa5c34841ed8402 0x81e00b826483fb) (w 0x1542109c1230dc9 0xa5c25d4215802e 0x92600b8674848f 0x7d2125c29b0d69)) (q (w 0x44435541f58c9a 0x98600b853484bf 0x1af2131c2990a65 0xf640f34265802e) (w 0x9d614d87b283cf 0x138400481a109c9 0xa8413841a189be 0xa94100823501d2)))))) (q (q (q (q (q (w 0x138421086f081d3 0x1392100c4f30526 0x4741ed84b70fe6 0x1a1c26f84e10012) (w 0x10c4089810d01f2 0x7c04380e90222 0xd04164874881d3 0x34213ec2ff066e)) (q (w 0xa2607880810862 0x68c0ca428d8fbe 0x2ec14382a904e6 0x68e060827c832b) (w 0x1394356817309bd 0xa240b9c09f0c86 0x3c42c2813a8513 0x4bc19385e88533))) (q (q (w 0x190c27286ad09be 0x1f7c1448299013e 0x7c0d881950346 0x5ca097c0e9010e) (w 0x7c074828d0fbe 0xf843bb4173810e 0x1efa0cac0bb050e 0x68e06086f50252)) (q (w 0x68c0ca85af02e5 0x5ce00f8087025e 0x128c336867709b5 0x40c1c2813b0a02) (w 0x13841b48451064e 0x190c27286ad09be 0x1f7c1448299013e 0x6540d18173010a)))) (q (q (q (w 0x3a4043801f025e 0x8bc138412f8a96 0x4ee05d828701e2 0x68c3ef880b0511) (w 0x21c00f813b02e7 0x7b4097824f01d2 0x7c27b8087025e 0x118c1f2843a803f)) (q (w 0x1b0429b866d06a2 0x21e193854d0aa6 0x682074c1af0461 0x21a097c4e506d2) (w 0x137c2f7820106d2 0x76c26d849f0526 0x119c332408783f6 0x6860aa82ea832b))) (q (q (w 0x11820d7c3690c3d 0x31413841ed8322 0x10841e18478818b 0x1b84382823883f7) (w 0xa140c882308403 0xad4161873c845f 0x10841fe842e8473 0xa4c1688464850b)) (q (w 0x9dc0bd81748513 0x6be0d7862a851b 0xa661fe84510a89 0x176a14dc3ab0771) (w 0x3ec14d401f803e 0xa961528178857b 0x13841b4829b02a5 0x179431986410c7e))))) (q (q (q (q (w 0x3e435682a50556 0x18fc14c84da82a7 0x45c21882a50c82 0x34208bc0f902a6) (w 0x53c3f740d18346 0x11c04282a902f2 0x414068408583c2 0x7c04280810862)) (q (w 0xaa2040c1a30fbe 0x8d407a81c504d2 0x3ca042c0f1046e 0x2ec15482730386) (w 0x7c0428081050e 0x20412781728103 0x45c040813b022e 0x6440d682a88103))) (q (q (w 0x32c0bc4085845e 0x31404381948197 0x7440ee80cb0fbe 0x4ba043c56b0552) (w 0x204356808704ee 0x7c1e78117010a 0xda415e851a810b 0x4741ed84b70756)) (q (w 0x9dc27084e509be 0x136404281e10552 0x1ab4040801f022e 0x8cc0e0826e8103) (w 0xaa40ed81dd052a 0x7c08b8081050e 0x136c0fd82888103 0x5ec26f84e509e6)))) (q (q (q (w 0xa8c14e81ed045a 0x7c04080858476 0xafc15c82388103 0x694040808782f2) (w 0x2040d280848103 0x62c1164081803e 0x1d04151829d0f82 0x7c04081550992)) (q (w 0x5c1b480a08103 0x1874320863f09b6 0x216356808102f2 0x28626c80ff0011) (w 0x216043854b0109 0x1d02043c3690d0d 0x21400f81550992 0x8ec04080ec810b))) (q (q (w 0x274042824f0862 0xff43d240c5810a 0xddc33585430b42 0x8c2065c2010cfa) (w 0x3f42a240d18252 0x1adc2e383fd08a2 0x13dc31286290b22 0x8ec04080cb002e)) (q (w 0x2060628085049e 0x1394040809d0109 0x63404e83d08103 0xa8c0aa81c90f82) (w 0x93400f80810342 0x11c087401f810a 0xe6435481f88103 0x27605d84e0810b))))))) (q (q (q (q (q (q (w 0xeb2062c3c30f29 0xad41ac40cb8692 0xc7c24740ed8572 0x600087ca820b) (w 0xbaa08bc13501a1 0x45a097c1270266 0x6ac0164117825a 0xaec15c879c8277)) (q (w 0x54e0598384829f 0x1bda0b9c5470f09 0x153420a878504b6 0x1a6433e85270a06) (w 0xbd421080170c6e 0xb1416383ac82f3 0x6860a48492832b 0xc141e583090195))) (q (q (w 0x97c04187528197 0x5e433285d50b3e 0x5c34c86af09da 0x39c02281888347) (w 0x17402b84b1040e 0xbc413d832f09c6 0x54c224836f05ee 0x15643eb80b30e72)) (q (w 0x5e432c86650ba6 0x13fc35783a90346 0x1c6c34c8693091a 0x5c21b834d08ea) (w 0x117c17e41798726 0x19440d1c5590116 0x5c1c981790caa 0x6963eb82ec82f3)))) (q (q (q (w 0x52c1f541ab8bea 0xff433481a48383 0xc7c1c182af0356 0x19ac2ac41a58e46) (w 0x90c0a282288357 0x70c309846a8387 0x11cc23881a50356 0x1b2427f84750996)) (q (w 0x147434c86af0e36 0x20c03580170abe 0x9dc09b8066834b 0x4340788083034a) (w 0xc7c1c2809f003e 0x5c38d84ff0e46 0x10ac16c81c080cf 0x171423587d706de))) (q (q (w 0x19c2e785d10b7e 0xe0c1d680b50616 0xc7c1a08153070a 0xebc1c9801f0e46) (w 0x1abc38d84ff032a 0x32c2af851d0d32 0x10aa033c01702f2 0xc5c1b8837505b2)) (q (w 0x3cc041802f0b46 0x175c04f80b50eaa 0xc7c0a983850706 0x198432d85ff0e46) (w 0x19c2ac83bb01f2 0x1a6427f84ed0d5e 0x65400b83930e36 0x1192033c1790196))))) (q (q (q (q (w 0xbb42fe8471041a 0x12641e483e902c2 0x1f5c21a836f0bd6 0x14743a2846b085e) (w 0x1b24357852d0a86 0x1c6c34c867d0abe 0x103c00b84370726 0xff42f6864d0c5e)) (q (w 0x19540bc80cb0c9e 0xb343c7406780ce 0x12243e884110c02 0x15342aa86cd0c0e) (w 0x32e17a86f70842 0x19c1b180170ab1 0xe400440678726 0x58617a871082a7))) (q (q (w 0x1cb2033c6d300cd 0x9cc13881ff0316 0x1534173860082f3 0x14a430386af0a5a) (w 0xa1c3dd41958842 0x19e1d780670bc6 0x56a0d2c4890c01 0x20c08741ab84a6)) (q (w 0x19e3698066821f 0x7060b584d10ec9 0x1bd20e1c149048d 0xdc07240c38186) (w 0xdc41ba84e283f3 0x806022831683f7 0x1172106c3970775 0xa422e406d80da)))) (q (q (q (w 0x8b61dd83150e16 0x8be19d805b09b9 0x39a118c3690ab1 0x12840734233808a) (w 0x8de0c18206846b 0xd4a11cc11101e1 0x9362a1831f0d82 0xe220aac15507f1)) (q (w 0x8643ab424f864e 0x97e076862c8433 0xd5a134c49d0629 0xe4c1dd4271864e) (w 0xa2621f871a84e7 0xe741c482f90ff5 0xb5c16784ff073e 0xbd418c871b0a92))) (q (q (w 0xf641e98758852b 0x48409284168533 0xa6415682948537 0x149414d83270632) (w 0x144214ac2f50e36 0x11407142998dfe 0xaae0ae81c8854b 0x138a14cc2f50531)) (q (w 0x1502156c36506ce 0x1b1c3b942bd89d6 0x19ca162c36b077a 0xa0423f42c785aa) (w 0x7c1f342c984fe 0xb6e394847485a3 0x81a16ec4510879 0x104431d42e783e2)))))) (q (q (q (q (q (w 0xcc2157c2af0566 0xace1aa83570672 0x1afc34282e906a5 0xb5413842e98abe) (w 0xbe6250869e84e3 0x8d606c87b90469 0x4a409682b90e05 0xc1601b858285fb)) (q (w 0x113c226824d0df9 0x94c154424d888e 0x1a52184c11b03ca 0x43c356430b852e) (w 0x8be158822e821f 0x72a000c0030001 0xa5c0d040038322 0x600280008343))) (q (q (w 0x1092002c3990195 0x33c35d40cb84f6 0x1bea061c0c30dea 0x33e1de83bb06d6) (w 0x1852158c01f0ae1 0xaaa038c59900e2 0x3c23b42ab831a 0x1a6424582a4861b)) (q (w 0xc661228328854b 0x1672080c0750201 0x1cc41a9861700ea 0x1a8c096844c8653) (w 0xbd418a432f866a 0xcde0c182148667 0x10721a0c7ff0c29 0x6441a4c2bb056e)))) (q (q (q (w 0x189c1e186248697 0xd662b2861886a3 0xd5a1aec1830615 0xe6411843718ac6) (w 0xe8c1b7855886eb 0xfcc0bb82ea86f3 0x1b9c0cf873e82ef 0x8fc2ac83790e16)) (q (w 0x118c201854d0a5a 0x106a0cfc67d0a86 0x1f8c39740e981d2 0xde60c181970616) (w 0x12643f181a1078d 0x74c0ea847f0262 0xde60c186d706f2 0x4c211cc0830471))) (q (q (w 0xffc20084e308b2 0xe7600f87dc8263 0x40c1b580750e65 0x7614f801c873f) (w 0x3bc0c883e10649 0x1642192c39d003e 0x183c07c81110dbe 0x7c1cd43a3803e)) (q (w 0xd7a192c3250737 0x6bc1bb82cd020e 0xe642ab872706c6 0x108431582f50562) (w 0xd7e00b83250c4e 0x79c1d143a987f6 0x1413b819b0552 0x6543128711082a))))) (q (q (q (q (w 0xd7c1fe84050732 0x108431582f50562 0x1600b83250c4e 0x7c0e783f102b9) (w 0x1c4416683c103ba 0x14b436686070622 0x1b6c37c802f02f6 0xea400281d109d2)) (q (w 0x189c17a839d0842 0x582002c017064a 0x9341e08399032a 0x8441b686290c4e) (w 0x1a411d816d04aa 0x1ab4307859100ea 0x5c31582b10fc2 0x7c3d8839d064a))) (q (q (w 0x18c26e4005800a 0x244049803100de 0x400a8407009a 0xddc332401587aa) (w 0x5a413f81de8063 0x3c011805b016e 0xabc20a843308e6 0xccc3c283830536)) (q (w 0x181c24486c90fa2 0x143428486cd09fa 0x6c406c80170a0e 0x4343ef8325073a) (w 0x7c00280ef06fa 0x108417a83d50562 0xc4026c3bb002f 0x4343ef80f9064a)))) (q (q (q (w 0xac400f800501de 0x10841d8406386fa 0xdf408687df01f2 0xac400f800501de) (w 0x18c192803100d3 0xeec00b80688063 0x44407c83250b3e 0x3bc1be810d0fbe)) (q (w 0x5e158801f000a 0x18e23b80730ed9 0x4343ef80f90099 0xac400f800501de) (w 0x29c186404d86fa 0x1c5c38786b300b6 0xcc1954073870e 0xb8c20183170816))) (q (q (w 0x14fc1ea833d09c6 0x29406380628067 0xbc417b80330f1a 0x5a423f848500e6) (w 0x1d8c236828104fe 0x5c01880f90a1e 0x18ec2fc861907aa 0x141c36685130922)) (q (w 0x16e43b085090d92 0xc9402681130afe 0x14077810d0fbe 0xce1be82b1003e) (w 0x4c422b82e50811 0x8f403080850126 0x1174290847f0592 0xf5423d847708b6)))))))) (q (q (q (q (q (q (q (w 0xc8c17285fc80c7 0x1bc1c2827f011a 0x3e405280c900be 0x17e430c80170062) (w 0x144c24a84910c76 0x16e43b0850709fa 0xc9402681130afe 0x14077810d0fbe)) (q (w 0xcc1be82b1003e 0xbdc053838680bf 0xc402f806280e7 0x124431d85f90c32) (w 0x10b400984270852 0x1d8428984830066 0x5c2bf837d0fbe 0x43402685b900e6))) (q (q (w 0x3e41588113064a 0x4e00f800501de 0x10b400982410029 0x120c2488033084e) (w 0x16e42bf87610a26 0x13430c85f90c76 0x4343ef80f9064a 0x14077811306fa)) (q (w 0x5c01882b1003e 0xb24030804a8027 0x23c037847708fe 0x91433240018002) (w 0x76424884950002 0x1b142898429084e 0x15fc3b0876b00e6 0x17e431d86590b72)))) (q (q (q (w 0xc400980690c32 0x44c07c8325002e 0x14077810d0fbe 0x61be82b1003e) (w 0x48409287950bf1 0x4e16a86ac800b 0x560c881ad03d9 0x7ec3434017825a)) (q (w 0xc634c86af041a 0xce1c987470629 0x2b42e080570711 0xd52025c6990a06) (w 0x1b3a026c2d506d2 0xe441c682ef0726 0x141c139838a80af 0x38c134849b05de))) (q (q (w 0x7ea02bc057013e 0x13d4159405f80da 0x18e000859880c3 0x7e2034c4eb0fa1) (w 0xc42036c0370f86 0xb1c1ab83670642 0x1a6427d84ed05aa 0xe541cb85ea80df)) (q (w 0x2160c1879a80e7 0x7c40f581ef06f1 0x144404284c10a4e 0x3fc2c1408d88ea) (w 0xa5c30b408f8bae 0x113426f40918c12 0x29600a84ce8127 0x91a053c1e10b05))))) (q (q (q (q (w 0x2de0908123023e 0x11410085f70629 0x7c40db82da818f 0x172a064c29705ce) (w 0xcd426f4131808a 0x5a60ff84de82c3 0x137a0b6c44b09bd 0x10dc1e841958796)) (q (w 0x73e22184de836f 0xf3a0ecc4370409 0x19c426f41df886e 0x4ae09584de83d7) (w 0x137a0f6c4370ac1 0x86c26f41fb8406 0x80e21b829283ff 0x137a102c6d309bd))) (q (q (w 0x1c0426f42118f3a 0x8f616584de8437 0x137a0fac43703e9 0x19c26f41a98352) (w 0x5e60bc84de80cf 0x9f20a7c14f09bd 0x10dc10c4241886e 0x91e17e84de8433)) (q (w 0x1852126c32f09bd 0xa843bb42558002 0x1f640f64269840a 0x42f741ed803e) (w 0x3e40f687df0d06 0x26a0f6c269021a 0x1394004810706ee 0x7b407780f10ece)))) (q (q (q (w 0x43284009803e 0x41d081728137 0x190c04e809f01e3 0x26004801709e6) (w 0x41e28883c30f05 0x1e1a0b9c3690ca9 0x7c411b41ed87fa 0x9f602080e684d3)) (q (w 0x12f213fc1950029 0xd40fe4293813e 0x89c0088224806b 0x185417c85c48023) (w 0x32411a42278c1e 0x50c0ea81bc8193 0x37606e87a908fe 0x6f61e2815f0879))) (q (q (w 0x27432180f109e5 0x95204ec09f002a 0xbd427940f1852e 0x151c04f8643049e) (w 0x3cc00f80ef0d5a 0x3ca127c2a7002e 0xa440448111013a 0x93c00181b7003e)) (q (w 0x5440db82568007 0x22614187b70a5e 0xa7c09680ef0149 0x27600f808903a2) (w 0xaa2052c017036d 0x3ac10cc01f0432 0x29412b81c7038a 0xd2001c003013a)))))) (q (q (q (q (q (w 0x3fc2bc403583ae 0x157c0f8826a813b 0x13cc26d85e30786 0x13cc0a48342814b) (w 0x18aa075c5df09b6 0x6418e41c587d6 0x145434640198036 0x8f628a823c8037)) (q (w 0xce402d85b10661 0x10416a82c706e2 0x16e36a85c10042 0x93e0ca827f0255) (w 0x38a085c10b0ecd 0x562135c03d0162 0x4ec09c81a70396 0x4e4155402d805a))) (q (q (w 0x3c607885da8273 0x19242c682970b1d 0x56614b861a8277 0x16ac1d587db0c19) (w 0x3e409d87d50c06 0x7c2e18597021a 0x69c00482b0834f 0x30412042838736)) (q (w 0xa4614182b10736 0x63c0ef829f0111 0x3bc14880150f22 0xa0c15880c1003e) (w 0x33a00ac1a70736 0x1d41b582c503ea 0x5412a80630fbe 0x3bc07c8111021a)))) (q (q (q (w 0xa0c15886ad0736 0x9240bc4015803e 0xfe40b8801d803a 0x9fc08680f907e2) (w 0x1d600f80ef002a 0x43407c81510039 0x7c077801504fe 0x18c3ef8100803b)) (q (w 0x73c386406384aa 0x22606082ff05a2 0xfcc1fb82cd00c6 0x24356810d0222) (w 0x7c077801504fe 0xfbc12b4101803a 0x544044807482a3 0x2413f801d0202))) (q (q (w 0x694286401d802a 0xfec00e809b019e 0x3e400a827f0202 0x2435680ef0222) (w 0x30417f401d803e 0xeac1cf864f063e 0x185c2db859d0002 0x3bc086811105aa)) (q (w 0x7400f80090d5a 0xef436383288003 0x30417f831f0862 0x44407c800100c6) (w 0x2435680ef021a 0x15c400b801d003e 0x5643064001803e 0xc640328602802f))))) (q (q (q (q (w 0x24400b83fd06ee 0x44c2b7813b01f2 0x400f80ef0b86 0x7ac37c8618803b) (w 0x1dc436883fb059a 0x5414b803903ae 0x1434244801d0ade 0x5c1bb80f9077a)) (q (w 0x42e181130276 0x182a00ac01f01de 0xa040f38413022e 0xbb43e4847302f6) (w 0x100c07882d10756 0x176426b824508d2 0x5430185ab0c0a 0x181c364866d0986))) (q (q (w 0xef428385090a16 0x741f1801706ee 0x42e1813b021a 0xf6c00f80ef01f2) (w 0xfb42fa40018736 0x1a6200ac11f024a 0x423a40178002 0xe600084a0803b)) (q (w 0x1a2031c0010d0d 0xf6c000807305c2 0x1d6000821680cb 0x116a044c3db0ad9) (w 0x98c115815f0296 0x24600083db00fa 0xaa204dc27702e9 0x19f2060c1c9051a)))) (q (q (q (w 0x434040cf8002 0x3c600081ba81df 0x382080c001037d 0x407240e18002) (w 0x38e00080e281cb 0x8a2073c00101cd 0x411241118002 0x4ee000822a8227)) (q (w 0x1c120a8c0010da9 0x42ad41598002 0x63e000872482f3 0x157a0d2c0010ab1) (w 0x438d41a78002 0x6fe00085108377 0x11f20e4c0010a91 0xf6c00341cf87b6))) (q (q (w 0x75e1ed845a800f 0x17aa0f3c3db08b9 0xf6c27141eb87b6 0x85e1ed847683eb) (w 0x1b62112c3db08f5 0x42e0422987b6 0x9261ed82ec8457 0x61a12ac3db0f11)) (q (w 0x41a1418787b6 0x9fe000868284c7 0x129a140c0010d15 0x438e428387b6) (w 0xa46000851a851b 0x1f8a14bc3db0e15 0xf6c3d4429f87b6 0x84e1ed82128543))))))) (q (q (q (q (q (q (w 0x1fa2153c3db0e31 0x40dc42ab8002 0xabe1ed83a48373 0x16205cc3db0171) (w 0x4045405987b6 0xac600087068117 0x7e20d1c0010345 0x411841f98002)) (q (w 0x8b61ed822c8463 0xb1a162c0010d35 0x414a42c78002 0xab61ed82ac852b) (w 0xa62164c0010fcd 0x415e42998002 0xb2e00082e8857b 0xc2144c0010511))) (q (q (w 0xdd2018c3db0002 0xf6c0cf42d18002 0x402b419f8002 0x12e000804a80af) (w 0x1ba152c0010549 0x4046406f8002 0xf6c039408d87b6 0x17e1ed805e80e7)) (q (w 0x21a034c00100d1 0x403640878002 0x2161ed808480db 0x89a075c00101d5) (w 0x405242278002 0xb6e0008370814b 0x8ca171c0010e3d 0x413e42338002)))) (q (q (q (w 0xb9600085e684fb 0x1baa083c001020d 0x406e42e98002 0x400840dd87b6) (w 0xf6c000805a8023 0x6000826a80b7 0x3c2001c0090005 0x9d42ed425b84b6)) (q (w 0xbb60b0838c84d7 0x6fa0c3c19d030d 0xab20cec7870a3e 0xe411942f18d86) (w 0x5d4013816a8073 0xafc15a801a82d7 0xbde0c884448037 0x172a17cc14f0251))) (q (q (w 0x3de035807d01ee 0x1ac07b86cb0d59 0x69c04f84870276 0x178c0f8817b05ce) (w 0xad41fc81c70282 0x7207bc12d0252 0x1d7c0cc41c78996 0xadc09680f705fb)) (q (w 0x55417e40f78252 0xad409680f70c22 0x64a07bc129056e 0xbe40aa81990352) (w 0xadc15a812d01ee 0x5c433340f78252 0x11143fe83f90316 0x2fc1d94155856a))))) (q (q (q (q (w 0xb0416186f50d76 0x24a0b8c12901ee 0x1ac09d416982d2 0x1ab424384390d96) (w 0xa540e481a70592 0x13cc0a082f502d2 0x5ec17b815507f2 0x4a415a82b9025a)) (q (w 0xe6400f85df01ee 0x5520b8c1710bde 0xa0b4c2b902d2 0x172c0aa8445027a) (w 0xad4096816902e2 0xe00f80f70252 0xf0c0d0830f0591 0x177c0bd84f301d6))) (q (q (w 0xf842ed800309b6 0x4b409482b705fa 0x5ec0d040eb803e 0xadc17e82470bbe) (w 0x136c075812d0252 0x3b207bc5db0006 0x1504356810f06f6 0x1e2c2f782c3057e)) (q (w 0x5c27682b70572 0x3dc017813102a6 0xadc17e85db09e6 0xc26d812d0252) (w 0x1ac0f481c281ef 0x1ebc35686cb0126 0x4c408084bf09da 0x177c0a482b9025a)))) (q (q (q (w 0x1ba409d410f8bb6 0x121c0b681e904da 0xe6414681a7089e 0x1e2c2f781a1005e) (w 0x3dc20c841f021e 0x177c0a482b902f6 0x4a415b82fd048e 0xc26d80eb025a)) (q (w 0x7c30840eb8bb6 0x43e05982e701ef 0x31431e81910bc6 0x4a40bd81bf0a4e) (w 0x17bc00184db01d6 0x81c0f48092827b 0x99c04a80d282a7 0x24c076879f04da))) (q (q (w 0xb1a033c2b900ce 0x19c356807d055a 0x79c0188595022a 0xbd4051804b09c2) (w 0x91c1a585df09e6 0x140c09684b7023a 0x3ac00b86af041a 0x17bc00184db0252)) (q (w 0x1ab41b1835a80cf 0x13140fb871300c6 0x1ac02a820b000e 0x2cc26a8207042a) (w 0x5c24580670bc6 0x4a42f7811d02f6 0x10401e8575027a 0x842033c129006e)))))) (q (q (q (q (q (w 0x4a415c812d043a 0x1ab204ac12901ee 0xd2c00484f3057a 0x17bc00184db012a) (w 0x3ac09480670b96 0x79c018858a812b 0x4ec356814b0212 0x2a427086e904e2)) (q (w 0x7c404f8021016a 0x178c00f85df05ce 0x121c062863d0322 0x6fc0d384fb0a4e) (w 0x19c2e58095002e 0x136c25b811d02f6 0x3ac2f7802f0006 0x3e43a640318252))) (q (q (w 0x178c173814e80cf 0x177c033809f0176 0x19e018812902f6 0x178c0a983810621) (w 0xb6c2768327048e 0x13dc35682d5002e 0xae4096817b00ce 0x4a42f7800309b6)) (q (w 0x14400c804e80cf 0x16540e6802d02ba 0x7c2d7810303c2 0x4a4160806709c2) (w 0xc407c802f0006 0x3e401785fb01d6 0xc6c02940198062 0x7842ca81cd02ba)))) (q (q (q (w 0xb0415f80fd003e 0xc016c4d901f2 0xdc2ba812901d6 0x4a4018801909b2) (w 0xbc0164019805e 0xb413986ba805b 0x6426c80370aea 0x5c357812901d6)) (q (w 0x2f41d9402d8006 0xb0416186f50d76 0x660948019005a 0x17c432081a309e5) (w 0xadc09686bb0726 0xbd403a402d8252 0x4a41a584f30032 0x6601685ef01d6))) (q (q (w 0xae4096801f0421 0x1362018c1290032 0x42c015404f821e 0x9dc08683ad01aa) (w 0x27c054817509c2 0x7c2ef82e703e2 0x7424682c10586 0x149c062863d031a)) (q (w 0x178c018804f037e 0xb42f780eb0032 0x5ec094800309b6 0x661b180628007) (w 0x13b418a830104fd 0x85c039402b802e 0xc4418a800f05c2 0xb600080ad06fe))))) (q (q (q (q (w 0x7aa018c22500fd 0x4150806306de 0x562027c0170916 0x3f426c4051848a) (w 0x19e1cc85ee80a7 0x19c1db837709c9 0x4aa039c0cf0a0e 0x138400f8797025a)) (q (w 0x14c0818073040a 0x13941bb805080a7 0x146029801f0bbe 0x130413c818101b9) (w 0x32400e84bd05ce 0x12f2029c01f0bbe 0x7c2ef805304f6 0x146028858a80a7))) (q (q (w 0x11fa039c31f0561 0x60421e821707b2 0x1fe09081f102fa 0x25606485a50469) (w 0x1074102819d0c79 0xfd431c83fd0292 0x78410f85db02ae 0x7c09f828b0552)) (q (w 0xc15b82b50576 0x97c04b81190c82 0x70204bc6cb069a 0x7c431883990166) (w 0x9dc30e80c3029e 0x25c0f283090356 0x25e00f85cb0c82 0x7c2ef80510266)))) (q (q (w 0x5dc06b40a381f2 0x4d409686670476 0x25c1da82a904a2 0x3e4051801f0bbe) (w 0x80c14440a980a2 0xe3205ac31f03e2 0x178c09580b50526 0x19c0548277025a)) (w 0x2a600f85df0726 0x4b4095829109c9 0x2d6054801f04ee 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1288079523354763275),(1,171),(2,199027308847139),(3,1805962143481282566),(4,118210050777247),(8,767611684168065468537604784168),(9,14362140743),(10,196828017123363),(11,428),(12,1777696),(13,15503999171),(14,432),(15,183),(21,5167644686),(22,55501069840783000811565549264528728091),(24,212942008510136900825406062598),(25,1504322682400514062),(26,463901001343295505),(28,25840603840534),(37,409868250168680467),(38,1540297599927115798),(39,20106601902535277141803227785355059223),(40,14429650977),(41,284756434358055317530292248602),(43,986403769262792718),(44,34456525915544701768908806),(45,282281462117727544507394940950),(47,2028461336663004930983957629059078),(48,1010262439420710375717817466898),(49,720928),(50,14315155341340563955801),(51,1785949),(52,7181393990),(54,100955858448327417111240721),(55,31133529613766840287412230),(56,8043600154838469697559),(57,116004651491354),(58,606222),(63,503637012683250568798615480422418822086662),(64,788217356233130129),(66,264949393729525270725957795871),(67,8120885280),(68,247614305093047990154204168202),(69,7785504860),(70,32342455289248690072731679),(71,86871083253793),(72,421969577030705656456758333513648002187274),(73,124258908258418),(74,460561451427035100888181194774),(75,532373157930089490029003022391),(77,1414234190802993194),(78,981863889644036127),(80,10604380193),(81,7932861146904088682529),(82,8634112156672664944695),(83,97318524092432),(84,532370438437291167471528288289),(90,4442380074545216494669709486202913),(91,247723820377620494),(92,222846737750257574251306500102),(96,777481961752963220729441509426),(99,6774572423133787505683210445250578),(100,34758794277445106609111062),(101,1711431637256331309),(102,954867036932235413),(103,413),(104,129207784456364),(112,1288047087694594070),(113,1288047087694594062),(114,1288047087694561294),(115,1288046537603203086),(116,129207784415402),(118,14497276099),(119,66528238829624),(120,1360113478899417102),(123,1597494),(128,1360112928808026126),(130,1666447868724928562),(131,517973337956999210),(136,1396146674501730326),(137,1396146674501828646),(139,1925314),(142,35),(147,1589415),(149,8338914727845095194738),(150,227),(151,15503999170),(152,107212987293711),(153,1589417),(154,1589421),(155,1589429),(156,8671005642625155195053),(157,1396146124410372118),(166,10847144907794660253702),(167,107214867447922),(168,17594266599438),(172,66528171720760),(173,842274297200484505),(175,1819518574713471015),(176,120410953375858),(181,1414163272303001611),(183,1414163272302936090),(185,119852807954519),(186,1414163272303001642),(188,6107627552),(195,32945368614000418885812230),(196,10994736874783114616842),(199,30790016974870),(202,129208120270962),(203,11142315338119512449038),(207,36574286138375978225164322),(208,463901001343385614),(209,8121049180),(210,753752),(211,420),(214,129207784317098),(215,117660227149882),(218,3288653839),(219,15705333875),(220,26391433527334),(221,416),(222,67133519155187911042231414372339908647),(223,424),(224,36574249208843640758485018),(226,13208706482936276795430),(227,311),(231,1787947744971800582),(235,1823976541990764550),(236,100067639189619),(239,15436898419),(243,1841990940500246534),(245,1747451636638908488),(246,13208413755560050876454),(250,1837523629186318408),(251,11289920813158069854226),(252,1288047087694561297),(253,124257230536818),(254,463901001410535438),(255,124256894992498),(256,183623139844127),(262,193520154026016),(264,1017928976990388338),(265,247605841542286926641138581510),(266,32989308600346),(267,1751918947952836614),(268,6936818041613542752371),(269,986407080079573106),(274,1769933346462318598),(275,65893320177534707198853134),(276,15090940893055143829522),(277,17594266632214),(278,58492806386953687842040954384174661638),(279,2028471242300489109506482273075206),(280,8120926295),(281,1288055334031802390),(282,247715023680618510),(283,481917599077490714),(284,118208171557017),(286,986406526230118514),(288,1053962723690496115),(292,4464639046922329718818),(293,6288294709540321106910483858055195),(294,120410953236594),(295,71032915284528045936205938),(298,15089702383366206349318),(299,127008761364646),(301,91276150149420264703877134),(304,11437499272096421175318),(305,517972787932479526),(306,11585037196439035723823),(308,4243233054552609906714),(309,95659659354134),(314,25840670990358),(318,1288046537603203079),(319,753696),(320,66528238952536),(321,222657816272968),(322,202318260559975),(324,63779392602162),(327,111229809129357253850562576),(331,224307083714632),(332,59380809293866),(333,199018785882147),(335,14942074387581001416719),(336,14351814606019314769930),(338,25840670990362),(339,14351832620417824284678),(341,517972787932512298),(342,1837523629521952844),(343,1837523629790265373),(344,50583642456090),(345,846853145309220564801958363154),(350,58830785044567),(354,66528171884636),(355,56630755123222),(356,58830449360938),(357,8080367507011749019670),(360,8120918103),(365,47834259308566),(366,1666398390298886194),(367,15436677319),(369,745504),(370,7181402172),(371,517946396431958042),(372,11142315338119445266446),(373,127008760987814),(374,990912328974418034),(376,123322756476144509801652294),(381,12175328519691929477130),(383,128657559011482),(385,1630361895557636173),(386,79172890517519),(387,1693419988130259000),(389,11142297321521979711530),(406,12470404365078758055954),(409,183625623232526),(411,481918149437284378),(416,8043618185727237677083),(419,118211594494102),(420,15772180650),(421,129205704024239),(424,8634112156672665083962),(428,8634112154473641828406),(430,91277847448039477437923375),(479,13355929156955920621615),(482,194620672491619),(483,194621209362531),(484,194621209395299),(486,15705358563),(494,15638003880),(501,1612355193964904486),(517,13724918087124272185396),(518,10551929453568162258970),(546,1040455772025569454),(553,10469253151),(575,14315123789751604543522),(579,3449143),(581,3514655),(582,3547451),(587,98967926169768),(594,3318099),(599,3350823),(603,101),(606,517946946456313882),(608,3547439),(613,3547447),(618,409860003831472150),(620,1294366),(621,1884262),(624,1277980),(626,120),(630,3514703),(631,972895731106177177),(633,1917034),(637,3514711),(654,3449191),(658,3416427),(659,3481963),(661,202317992099933),(664,193522167259168),(669,3449203),(722,837756396002205711),(723,8633913996085943459883),(727,10470162465),(740,11437499272096421175334),(749,1425454),(751,1490998),(753,1523770),(759,1785946),(768,24696938600),(794,118761684885527),(802,103365905481785),(828,8486484160886587252763),(831,396364600662482975),(839,96216797241383),(841,3547423),(849,1589427),(853,968361891486441614),(854,1753174),(855,3514721),(861,14765744323),(869,14430003350),(878,8486484158686758821927),(881,29922832695026112912244742),(890,14698438810),(892,24696938544),(900,990912328102043805),(906,202317388111945),(918,98968060395688),(925,10551929453568162258958),(927,123617129618052973334986786),(929,1504321037227180046),(935,8560329705972183711912),(947,788217906391629969),(948,103916332564659),(954,202318260527152),(958,101166882226237),(959,96218408689806),(960,1711427238203187229),(965,986403780672577695),(975,126458267320470),(977,1058470171944501402),(983,183625354764302),(986,12617969311018801094687),(987,810744701695393960),(990,98967590625448),(994,58830449238058),(998,224308023312483),(999,3022907),(1001,96768767614991),(1013,3383355),(1019,819741997224288271),(1028,981886981401468955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x63c14483630c69 0x178c0f8845101de 0x177c09684e50256 0x2d4154823b003e) (w 0x1cc10840b581f2 0x1edc05985db00a6 0x136409684b7023a 0x9442f781350bc6)) (q (w 0x177c02880970552 0x2a405180f9003e 0x7042724053816a 0x4b40ff80b303e2) (w 0x13642f787690bc6 0x2d402982770516 0x14e00f85df0152 0x1ef4396821903f5))) (q (q (w 0xa1c1288135025a 0x14404b805302b6 0x28c07c801f0bbe 0x125c396826e80a7) (w 0x177c04b813703c6 0x14c05180f9003e 0x6b4279407380a2 0x178c00f85df011a)) (q (w 0x47425b812d092e 0x1cc09b80a989b2 0x7c2ef8051012e 0x7842ed80a301f2) (w 0xc7c049407380a6 0xa1c14580a88127 0x14c0f085db00e6 0x136407d84e10146)))) (q (q (q (w 0x1a8c0ff40538142 0x20c3658073825a 0x4da04bc05100a6 0x14c04180970d96) (w 0x124355409780a2 0x12602880f900a6 0x1b2c02481350f6d 0x14412980530106)) (q (w 0xbac05240498546 0xc093811704de 0x28e18f81d9025a 0x20416f812d0e9d) (w 0xd1c1b083dd0092 0x1b2c129829d0146 0x25c00f85df0106 0x136a024c05100a6))) (q (q (w 0x139417584510502 0x20c365812d024e 0x28c1a280cc8103 0x2041b184ef0132) (w 0x1b2c11c80490266 0x25c00f85df0106 0x4dc07c805100a6 0x14402980830d96)) (q (w 0x14609b80728093 0x8c2029c249085d 0x14b42a184630a56 0xac2039c369019e) (w 0x1192040c22b0c6a 0xc7c14440838486 0x26600c821a812f 0x952051c09f0595))))) (q (q (q (q (w 0x3c13140a58082 0xa416440a9801a 0x7c409d4027804e 0x1e41a78228816b) (w 0x2ee0cf815880f3 0x30e00f81db0271 0x3160a681d70959 0x89401e80af0469)) (q (w 0x4ec121814d0956 0x7426581f104c2 0x2d603e80b4819b 0x1e603c82f10775) (w 0x34e090811f0201 0x1992039c3fd00e5 0x35632a8661057a 0x198206bc07d0bbd))) (q (q (w 0x18c1b485ff00b6 0xf240f3851881bb 0x3be046865081d7 0x18ac3078531009d) (w 0x5c357820d0c46 0x1b61b1806c809f 0x1540fb829f098d 0xe9c1dd40558416)) (q (w 0x6240eb84b481f7 0x1a4c276806c81fb 0x1b600e801700c6 0xa0c02082d30625) (w 0x11041e2851703ae 0xe341c7831f05de 0xab2080c40f0726 0x104283825501f6)))) (q (q (q (w 0x54403180cf0456 0x196c2ff861b00fa 0xf541eb842e8207 0x7d41b783bc8213) (w 0x4207dc0fb0a62 0x1cfc23285c902ca 0x32c04280fb095e 0x392008c1f108a2)) (q (w 0x8f435640cb80f6 0x28e051822a81cb 0x2960a880a50455 0x29403d807703cd) (w 0x43612e813a8217 0x1ab41b4807d0145 0x45617686ac821f 0x2cc153864d08fd))) (q (q (w 0x49e01e80e28233 0xe4c12c81050719 0x27c22882c508de 0x4a601683ba820b) (w 0x396035807d01c9 0x20206bc0d70d59 0x2061cc817906c6 0x4ce1ec83d708dd)) (q (w 0xf402e81e700c1 0x122c073827d06ae 0x1f3c084405d89f6 0x39e171862080c3) (w 0x85a065c0410195 0x19416c804b0002 0x1a413f82f50916 0x1894313801700c6)))))) (q (q (q (q (q (w 0x18a000c6230bc2 0x189416a805b00f2 0x13b406785070c46 0x69c28e8015002e) (w 0x4943e285f8802b 0x47c06240698242 0x141c07d407982c6 0x19342f680cf014a)) (q (w 0x39c26a865509aa 0x42c12a8126814b 0x19542f6864d01f6 0x122c067850705c6) (w 0x29403d80c5802e 0x1784027862081cf 0x7c05280e7009f 0x2941718614814b))) (q (q (w 0x15ec00840a5803e 0x12cc0f08189060a 0x8c01781cf0396 0x38c090817b0336) (w 0x1ec03b82e7097a 0x1fac2a685430a0e 0x69c24380170916 0x13b43a140118bb6)) (q (w 0x4406f8019002e 0x46036806b07c6 0x1d417d80610119 0xac12a80af09ce) (w 0x4402280d3054a 0x1ec1be801d0982 0xf411680e28023 0x178431180fb03ce)))) (q (q (q (w 0x141c24584ed0a62 0x1ec03b80cf002e 0x1ab4008802b8c56 0x29a008c0a500fa) (w 0x50408f81cd019a 0x10405585db0276 0x9d4243802f006e 0x7c40d381510456)) (q (w 0x79c07d404587c6 0x7340a0813b03e6 0x1042ed857303c2 0x121c017803d006e) (w 0x69c0a882750a0e 0x18ac2f08623019e 0x262008c011008a 0x1ab400880a500d6))) (q (q (w 0x93c17f403780fa 0x40a022c01f02c2 0x114356806306d2 0x29400f822b013e) (w 0xe4c17681ae808b 0x8ac13f8063013e 0x4413580a5008a 0xda40514011806e)) (q (w 0x2ac03c813a806f 0x177a022c1f104c2 0x460088061803e 0xa6c16481e70f99) (w 0x1b60dd85250306 0x1fa00dc2bb0035 0x14ec0788197078a 0x1d600e84c1034e))))) (q (q (q (q (w 0x7440d9809b0551 0xf14107843c80f3 0x146403c819700ea 0x2d40a3814304aa) (w 0x1304246823b016e 0x36c05584870a76 0x2540d3801d031e 0x3e41f180d903e2)) (q (w 0x1ab400f85df00fa 0x8ba03ac0110092 0xb3c16b87b50602 0x5c27d867f034a) (w 0xc540d780298052 0x169404a801709da 0x36403a86230bc2 0x1ab400f85df00fa))) (q (q (w 0xb7203ac0110092 0x784175808f0782 0x2d40a080c103ba 0x121c29d848d0476) (w 0x7c40d3801d031e 0x177c03e80f901b2 0x1fe02486ad003e 0x18ac0d784510175)) (q (w 0x12403f86230bc2 0x176c00f80110bbe 0x14640de407580ea 0x2ac12a817d03ae) (w 0x12f4132816b02ea 0x12340d3853b03e2 0x1fe0a3811f003a 0x1fc06480db04b5)))) (q (q (q (w 0x123426080f900f2 0x1f40c7823b003a 0x69c24380b503e2 0x7c2ef80490d5a) (w 0x2dc32680ee80f3 0x1ab403e80db0166 0x1fe00f85df0092 0x7aa04ac0b30139)) (q (w 0x1ed417983d706ca 0xacc18f83bf059e 0x146427a8391078e 0x1b4153825505de) (w 0x2ac05b82e9028e 0x1f404f80db015e 0x130400b84fb09e6 0x1ab40dd8525003a))) (q (q (w 0x1f4119837d0092 0x12435680170916 0x177c2ed807507c6 0x8ca036c01f0022) (w 0x5c245806d00fe 0x1ab400f85df00fa 0x1b62ed80110092 0x176c10082cd0889)) (q (w 0x65400f801709da 0xb92036c07500da 0x4ec3da8259076a 0x95c1088141063e) (w 0x12435685df00fa 0x8ec0a080c080ff 0x69c243818f0276 0x22204cc01d091a))))))) (q (q (q (q (q (q (w 0xc7c16d87b506ca 0xbbc17983d70722 0x48c12e84170826 0x149400b84fb00fa) (w 0x2ac057809f0376 0x2760e886f88137 0x13cc03f83c10135 0x69c243801709f6)) (q (w 0x1fe2ef80490d5a 0x5bc04dc23b0ef9 0x72c0a0817b0222 0x3e411a802f039a) (w 0x12340d3848700fa 0x177c02486ad003a 0x1fc04c40a3803e 0x27405180f900fa))) (q (q (w 0x12435680cf0a5a 0x13cc03a801f0bbe 0xa203fc01100da 0x1fc326831502e6) (w 0x48c05180db0166 0x14b4276809d0132 0x3e427980cf002e 0x1ab400f85df00fa)) (q (w 0x4603680110092 0x7c008814f022d 0xd94014401180ea 0x13b40568315018e) (w 0x1b603e8017046a 0x1f12008c0110bc5 0x1d61ac86190b4e 0x47c0a486570109)))) (q (q (q (w 0x1d40f882690496 0x13040d384870306 0x7c00884f3003a 0x1e40a480b480eb) (w 0x7c02486ad0bbe 0x1fe32b808c80f3 0x4ec12c81330425 0xd740a481d503a6)) (q (w 0x13cc057806900fe 0x69c24380cf0a9a 0x103403e801d0982 0x5c245873b007e) (w 0x74c10940858bb6 0x214030409d83aa 0x176c03a812b0d5a 0x216008801f079a))) (q (q (w 0x60c0d080b700fd 0x7443228110814b 0x1fc053c35d0292 0x8dc19b812304ee) (w 0x69c24380a501b6 0x177c07c801d0982 0x2962ef807d003e 0x7c09586ad010a)) (q (w 0x1d42798011079a 0x15419b40858bb6 0x36411384d5046e 0x7c1a086150bba) (w 0x2142ed807509e6 0x17b4326808c80ab 0xf4c1f440758166 0x147403f809d07aa))))) (q (q (q (q (w 0x60c0dc8123034e 0x38c03d82230076 0x122c03a822b046e 0x13cc0088055002e) (w 0x1ab202ac0850bb6 0x176c02a8049014a 0x1562798011003e 0x13cc30083fd0c35)) (q (w 0x33c296801f0c2e 0x41433040758022 0x33c2a680110842 0xcb203fc1a70a76) (w 0x216220843d067a 0x95427a807f0786 0x69c29d807d00f6 0x1a40f880ab0166))) (q (q (w 0x108c0bf810680ff 0x1141e1843d02be 0x98409d800d03ae 0x6c4034807f02a2) (w 0x2bc0d3853b090e 0x1982006c1f10156 0x1a402d40458022 0xdc022807d0166)) (q (w 0x3409586ad00fa 0x15427983cd003e 0xeea006c01100ea 0x33c2838037852e) (w 0xfac40440458c9a 0x1ec0a58151001e 0x108438a804504aa 0x2cc00686790bda)))) (q (q (q (w 0x1474067852d09e6 0x360088075034e 0x198422884050105 0xf0c32b827908fe) (w 0x85c00384f1010a 0xb9c0cd8121030a 0xdf409584bd03e2 0x14ec0678543003e)) (q (w 0x193a003c6ad034e 0x79c01b40458102 0x940118414806f 0x20438a864d006e) (w 0x33c29685070842 0x122c07181bb0a4a 0x1dc2798069002e 0x1c022822b00f6))) (q (q (w 0x8ac356807700f6 0x13cc1e6800d081a 0x4403a80170916 0x7a404987b4800f) (w 0x198404c8369020a 0x193c2be842103c2 0x3fc07c84f3079a 0x177c356807d00aa)) (q (w 0x5c27d80cf0a9a 0x1c02481a70a76 0x360598011003e 0xe440bf82ef0555) (w 0x10f408f831f0122 0x7c41e180b50882 0x7c2ef80490d5a 0x9605580af013e)))))) (q (q (q (q (q (w 0x102a009c0490025 0x14f404582e504f2 0x12941da836506d2 0x1f400982b30cfe) (w 0x5c27d85df0d5a 0x14ec01280ab0166 0x7c02481a7090e 0x4e006800709e6)) (q (w 0x4c012c0731011 0x1c02486ad001a 0x15f40f080a2801b 0xb9c34780b48027) (w 0x8d401781a7090e 0xa3c2c1403780fa 0x14b405181d103c2 0x3407f8013019e))) (q (q (w 0x1e0088055000e 0x27c0f881010775 0x17d432b80ab015e 0x5c27680cf0a0e) (w 0x932006c1a70a76 0x185c330810f0c72 0x185c0068011003e 0x1c0088679003e)) (q (w 0x13b406f8314801b 0xc12009c2ef002e 0x5040da877f0eea 0x4c0a8813b005e) (w 0x69c24387eb0a5a 0x27c3d1800d03e2 0x4e003801103be 0x77c00380c301a1)))) (q (q (q (w 0x2cc00986310022 0x9fa009c01f0bbe 0x372022c2ed0726 0x4402286ad00fa) (w 0x54400783ea808b 0x69c28e807b0296 0x27c0228809018a 0x177c009800d0166)) (q (w 0x66c07e400d803e 0xb9c03b81210046 0x38c2ef800b097a 0x3411580170916) (w 0x7c003840f0362 0x35c0b0879e801f 0x7c007822b00d6 0x314007c00d0022))) (q (q (w 0x5c24580e30016 0x1ab2005c00d0456 0x185430d80870102 0x3c006801f0016) (w 0x83c04b80568017 0x17240be81670dc6 0xf140a481a103fa 0x95428c84f5010a)) (q (w 0x2bc05580df01a6 0x74260853b081e 0x9d403e807b06fa 0x69c24381f1000e) (w 0x176c152800b0bb6 0x3a4154400d8016 0x8ec08d81fd03a2 0x15e406f807102f6))))) (q (q (q (q (w 0xd409d824b0b92 0x7c05986790dba 0x13040d384870bb6 0x7c400881df003a) (w 0x176c003800d054a 0x27418540078016 0x39413a400d84ba 0x2022007c2a5013e)) (q (w 0x7540898119047e 0x6840fe825d02fa 0x69c24380df00f6 0x7c00886dd0cf2) (w 0x32009c0b30bda 0x4c0a8813b007e 0x2bc33c86dd0c9a 0x69c243801f0166))) (q (q (w 0x36008801d0982 0xa92009c12501d5 0x176c003800f001a 0xcc1dd40078016) (w 0x36404f83410fee 0xdcc031400d8bb6 0x13b400682a4801f 0x176c3f580170a0e)) (q (w 0x1e003800b003e 0x3e404c81e10141 0x1f406c801f0bbe 0x177c0f880490d5a) (w 0x71c03c400b803e 0xc52005c00b0bb6 0x17d433083690052 0x1ebc356400d8cae)))) (q (q (q (w 0x3400b84ed0092 0x5c27685df0d5a 0x8e06d801f0092 0xcec0f783a70111) (w 0x78433f83530132 0x15f41b481a5007a 0x3e432b85f50cc2 0x3fc2ef86ad00fa)) (q (w 0x7c024801709f6 0xb5402e80988053 0x3642ff808f03c2 0x124356807d01f2) (w 0x13400b801f0bbe 0x8d400b84fb0052 0x177c02486ad00fa 0xdf40118033803e))) (q (q (w 0x2e00880070016 0x8e0a4810d0341 0x13b42ef800d0d59 0x4400f8049002e) (w 0x1f406d802301b6 0x121c2ed85df0d5a 0x1c024800b034e 0x1f401c400d803e)) (q (w 0x2c2ed800d0047 0x1c2ef80490d5a 0x78404a400b803e 0x1e42ed80370132) (w 0x1ab403e80f903e2 0x69c243800b0bbe 0x3600f80070092 0x2c35680250cf1)))))))) (q (q (q (q (q (q (w 0x2e00880070092 0x17fc32d827d00dd 0x5c24580490d5a 0x13ec0198029009a) (w 0x1ab403e8235002e 0x9600f85df0092 0x50410a809b0221 0x121c0e581cd02f6)) (q (w 0x1cc3564029834e 0x8c2ed40338092 0x44006800b004a 0x7c2ef80490d5a) (w 0x17c0184007800e 0x5443e9813a8017 0xaba006c1a7090e 0xeec05c831705c2))) (q (q (w 0x141c311800100c6 0x37c00b84ed019e 0x183c03b807b03ce 0x17843138351004e) (w 0x10440f981868047 0xc7c17784410592 0x18841c9838d071e 0x141c30780010776)) (q (w 0x14940d3853b019e 0x54405483510376 0x1c3128627003e 0xd4401380230022) (w 0x1c008801f0c4e 0x452000c09f0362 0x4a41c98621002a 0x178431180630776)))) (q (q (q (w 0x13b424580cf0a0e 0x400ac09f002e 0x18aa000c0070022 0xc0c15081eb0a62) (w 0x18c1dd803d067e 0x141c31385e10c46 0x38c0dd8525019e 0x411580170916)) (q (w 0x441a8801f0c1e 0x4ac0274023800e 0x10343568023004b 0xf3430780010456) (w 0x4400f80170916 0x7b43154001800e 0x5240d3851d0c4e 0x44312801f0c1e))) (q (q (w 0x1f401286ac8047 0x7c3078011079a 0x1c00085db0046 0xec1048058804b) (w 0x54409d8111007e 0x52401180250456 0x183c31280010bb6 0x4400f81a7090e)) (q (w 0xcc3154001800e 0x9600880238c4a 0x712000c0070002 0x202013c361059a) (w 0x58400986210162 0x69c28e802707d2 0x88402983068027 0x3c1fe8013028a))))) (q (q (q (q (w 0x1ec03b86ad0c56 0x18942f0806b00fa 0x14b4000840f0c1e 0x7c00380cf0a86) (w 0x5411540018022 0x9400380110002 0x3ec3154001800e 0xac307400f83ce)) (q (w 0x3a009c007003e 0x15cc0f0800d03e6 0x16940fc80cb0bb6 0x4c11581510042) (w 0x183c2f0862301b2 0x122c06785070002 0x600f8007002e 0x1ab403e81af058d))) (q (q (w 0x4431280010092 0x6003801f0c1e 0x136a003c1e10051 0x33c29684e5050a) (w 0x4ba006c11709e6 0x3608b800d036e 0x1ab412680670775 0x5c357800d010e)) (q (w 0xc1a4400f89ca 0xb8c1c586308007 0xeec1c982b70572 0x3e00780170d5e) (w 0x4621083ab0f01 0x176a009c12d025d 0x1d9c2ed4015808e 0x861a585da803f)))) (q (q (q (w 0x176a004c0090bb5 0x1243564007800e 0x175c01985d0804b 0x45a000c00f0002) (w 0x1ac00340038006 0x7c00a809f01ea 0x90437a8050800f 0x178c00385af017a)) (q (w 0x3e400080030092 0xcc3274007801e 0x9400380d505a2 0x29a003c003001e) (w 0x27c035833704ee 0x68401780f301ea 0x60c00e84cb0982 0x193c1c98708802b))) (q (q (w 0xbbc21082990346 0x1084008841509c2 0x8c0c180150cc2 0x33c0dd854d0a4a) (w 0x400184f3000e 0x4a000c00f01f2 0x18400080038036 0x2003c0bf0003)) (q (w 0x8400040118f16 0x600480008027 0x18c1dd80050059 0x33c283801d0d26) (w 0x6fc293801709da 0x16067852d0212 0xae4004c00d00a1 0x561618008801b)))))) (q (q (q (q (w 0x2200dc2b70011 0x114c02b401d8582 0x6c0068391000e 0x1c1d986ba803f) (w 0x7400a80090722 0x3b200ac01b001a 0x1b4012862d0032 0x12dc08e80090b96)) (q (w 0x4c400a863101ee 0xccc31840158012 0x9fa00cc009003e 0x1aec003839308a6) (w 0x3400d80090722 0x194150800a800f 0x83400280e10096 0xaf4012806304fe))) (q (q (w 0x104003863105ea 0x13b43578019007a 0xc31c80170916 0x54009863d0b96) (w 0x1600484b7023a 0x10c07a806b00dd 0x3e401287af005e 0x18e400b84ed001e)) (q (w 0x1400886310006 0x3400484b7023a 0xaf431640078036 0x1c00980010c7a) (w 0x18e400280110c62 0x3400d80090006 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h48 h55 h56 h59 h61 h62 h67 h69 h73 h95 h96 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1274,(R u56 Z2654 56),(R Z4014 u124 124)⟩,⟨Z544,(R u62 Z1520 62),Z3325,Z544⟩,⟨Z788,(R u34 Z1910 34),Z3737,Z788⟩,⟨Z1037,Z2294,Z3915,Z1037⟩⟩,⟨⟨(R u1 Z205 1),Z1349,(R u62 (R u56 Z2755 56) 62),Z4055⟩,⟨Z621,(R u128 (R u96 Z1648 96) 128),Z3467,Z621⟩,⟨(R u18 (R u1 Z836 1) 18),Z2065,Z3794,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1089 18),(R u62 Z2339 62),Z3937,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 Z318 39),Z1402,(R (R Z2938 u59 59) u61 61),(R Z4100 u124 124)⟩,⟨Z660,(R u98 Z1731 98),Z3543,Z660⟩,⟨Z917,(R u98 Z2148 98),Z3854,Z917⟩,⟨Z1156,Z2488,Z3962,Z1156⟩⟩,⟨⟨Z471,(R Z1470 u61 61),Z3086,(R Z4156 u124 124)⟩,⟨(R Z747 u47 47),(R u34 Z1801 34),Z3639,(R Z747 u47 47)⟩,⟨(R u18 Z971 18),(R (R Z2222 u111 111) u123 123),Z3884,(R u18 Z971 18)⟩,⟨(R u96 Z1216 96),(R u98 (R u82 Z2587 82) 98),Z3985,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R u18 Z1290 18),Z2671,Z4028⟩,⟨(R (R Z562 u67 67) u73 73),Z1534,Z3335,(R (R Z562 u67 67) u73 73)⟩,⟨Z804,(R u98 Z1948 98),Z3759,Z804⟩,⟨Z1046,(R (R Z2302 u47 47) u61 61),Z3920,Z1046⟩⟩,⟨⟨(R u1 Z212 1),(R Z1366 u59 59),(R u62 (R u56 Z2768 56) 62),Z4062⟩,⟨Z628,(R u96 (R Z1653 u95 95) 96),Z3496,Z628⟩,⟨(R u82 (R u65 Z862 65) 82),Z2077,Z3808,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1109 82),(R u48 Z2344 48),Z3942,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R Z1415 u32 32),(R (R Z2961 u123 123) u125 125),Z4121⟩,⟨Z694,(R u98 Z1739 98),Z3575,Z694⟩,⟨Z935,(R u98 Z2160 98),Z3866,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),Z2513,Z3967,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1479,(R (R Z3096 u59 59) u64 64),(R (R Z510 u66 66) u73 73)⟩,⟨Z751,(R u98 Z1827 98),Z3680,Z751⟩,⟨(R u18 Z983 18),(R u48 Z2229 48),Z3896,(R u18 Z983 18)⟩,⟨Z1235,(R (R Z2616 u55 55) u59 59),Z3992,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1316 82),(R (R Z2721 u55 55) u61 61),Z4037⟩,⟨Z590,(R u63 Z1566 63),Z3399,Z590⟩,⟨(R u96 Z809 96),(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z3763,(R u96 Z809 96)⟩,⟨Z1064,(R (R Z2328 u111 111) u125 125),Z3924,Z1064⟩⟩,⟨⟨(R u39 Z304 39),Z1375,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4084⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),Z3517,Z633⟩,⟨(R u18 (R Z900 u2 2) 18),Z2089,Z3829,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,(R (R Z2379 u112 112) u126 126),Z3948,Z1129⟩⟩,⟨⟨Z403,(R u96 Z1432 96),(R u62 Z2966 62),Z4128⟩,⟨Z718,(R u39 Z1752 39),Z3589,Z718⟩,⟨Z950,(R (R Z2191 u47 47) u59 59),Z3875,Z950⟩,⟨Z1182,Z2539,Z3975,Z1182⟩⟩,⟨⟨Z518,(R (R Z1496 u95 95) u125 125),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z518⟩,⟨(R (R Z773 u95 95) u111 111),(R u39 Z1854 39),Z3703,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),(R u48 Z2236 48),Z3901,(R u82 Z1000 82)⟩,⟨Z1248,(R (R Z2641 u119 119) u123 123),Z4003,Z1248⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1325 82),(R (R Z2747 u119 119) u125 125),Z4045⟩,⟨Z614,(R u63 Z1572 63),Z3458,Z614⟩,⟨(R u96 Z817 96),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3774,(R u96 Z817 96)⟩,⟨(R Z1075 u69 69),(R u62 (R u48 Z2332 48) 62),Z3930,(R Z1075 u69 69)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1393 u95 95) u123 123),Z2932,Z4092⟩,⟨Z643,(R u98 (R u65 Z1694 65) 98),Z3536,Z643⟩,⟨(R u82 Z906 82),(R u34 Z2119 34),Z3835,(R u82 Z906 82)⟩,⟨(R Z1151 u55 55),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3956,(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z423 1),Z1453,(R u62 Z2984 62),Z4143⟩,⟨Z724,(R u39 Z1765 39),Z3613,Z724⟩,⟨Z965,(R (R Z2217 u111 111) u123 123),Z3880,Z965⟩,⟨(R u56 Z1201 56),(R u34 (R u18 Z2561 18) 34),Z3981,(R u56 Z1201 56)⟩⟩,⟨⟨Z525,(R u62 Z1507 62),Z3318,Z525⟩,⟨Z777,Z1872,Z3719,Z777⟩,⟨Z1021,(R (R Z2270 u112 112) u124 124),Z3908,Z1021⟩,⟨Z1260,(R (R Z2646 u119 119) u123 123),Z4007,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1282 u73 73),(R u56 Z2664 56),Z4017⟩,⟨Z545,(R u96 Z1527 96),Z3327,Z545⟩,⟨(R u48 Z790 48),(R u34 Z1922 34),Z3739,(R u48 Z790 48)⟩,⟨Z1038,(R (R Z2297 u47 47) u61 61),(R Z3916 u124 124),Z1038⟩⟩,⟨⟨(R u1 Z206 1),Z1355,(R u56 Z2757 56),Z4057⟩,⟨Z622,(R u128 (R u96 Z1650 96) 128),Z3488,Z622⟩,⟨(R u18 (R u1 Z838 1) 18),Z2071,Z3801,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1103 82),(R u62 (R u48 Z2341 48) 62),(R Z3938 u124 124),(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1403,Z2958,Z4117⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z1732 98),Z3553,(R (R Z665 u69 69) u73 73)⟩,⟨Z922,(R u98 Z2151 98),Z3858,Z922⟩,⟨Z1158,Z2499,Z3963,Z1158⟩⟩,⟨⟨Z472,(R Z1471 u61 61),(R (R Z3092 u59 59) u64 64),Z4159⟩,⟨(R Z748 u47 47),(R u34 Z1802 34),Z3641,(R Z748 u47 47)⟩,⟨(R u18 Z972 18),Z2223,Z3885,(R u18 Z972 18)⟩,⟨(R u96 Z1222 96),Z2594,Z3986,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1293 18),(R (R Z2694 u120 120) u124 124),Z4029⟩,⟨Z565,(R u96 Z1538 96),Z3337,Z565⟩,⟨Z805,(R u98 Z1949 98),Z3760,Z805⟩,⟨Z1051,(R (R Z2323 u111 111) u125 125),Z3921,Z1051⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1367 u59 59),(R (R Z2805 u120 120) u126 126),(R Z4063 u124 124)⟩,⟨Z630,Z1659,Z3500,Z630⟩,⟨(R u82 (R u65 Z864 65) 82),Z2083,Z3823,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1114 82),(R u62 (R u48 Z2345 48) 62),Z3943,(R u82 Z1114 82)⟩⟩,⟨⟨Z365,(R u96 Z1421 96),(R Z2963 u125 125),(R Z4122 u124 124)⟩,⟨Z697,(R u98 (R Z1745 u66 66) 98),Z3579,Z697⟩,⟨Z937,(R u98 Z2161 98),Z3868,Z937⟩,⟨(R (R Z1179 u95 95) u119 119),Z2525,Z3968,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z512,Z1481,(R u62 Z3194 62),Z512⟩,⟨Z752,(R u98 Z1828 98),Z3684,Z752⟩,⟨(R u82 Z997 82),(R u48 Z2230 48),Z3897,(R u82 Z997 82)⟩,⟨Z1236,(R (R Z2619 u55 55) u59 59),Z3996,Z1236⟩⟩⟩,⟨⟨⟨Z146,(R u82 Z1319 82),(R (R Z2722 u55 55) u61 61),Z4039⟩,⟨Z591,(R u63 Z1568 63),Z3424,Z591⟩,⟨(R u96 Z811 96),(R (R (R u39 Z1980 39) u40 40) u47 47),Z3764,(R u96 Z811 96)⟩,⟨(R Z1070 u69 69),Z2329,Z3926,(R Z1070 u69 69)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1389 u95 95) u123 123),(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),Z4089⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),Z3521,Z634⟩,⟨(R u82 Z901 82),Z2093,Z3830,(R u82 Z901 82)⟩,⟨Z1130,(R (R Z2381 u112 112) u126 126),Z3950,Z1130⟩⟩,⟨⟨Z404,(R u96 Z1437 96),Z2969,Z4130⟩,⟨Z720,(R u39 Z1753 39),Z3591,Z720⟩,⟨Z952,(R (R Z2193 u47 47) u59 59),Z3876,Z952⟩,⟨(R u56 Z1186 56),(R u34 (R u18 Z2551 18) 34),Z3976,(R u56 Z1186 56)⟩⟩,⟨⟨Z520,(R (R Z1497 u95 95) u125 125),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z520⟩,⟨(R (R Z774 u95 95) u111 111),(R u39 Z1855 39),Z3704,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),(R u48 Z2240 48),Z3902,(R u82 Z1007 82)⟩,⟨Z1251,(R (R Z2642 u119 119) u123 123),Z4004,Z1251⟩⟩⟩,⟨⟨⟨Z187,(R u82 Z1329 82),(R (R Z2748 u119 119) u125 125),(R Z4048 u124 124)⟩,⟨Z615,(R u63 Z1573 63),Z3460,Z615⟩,⟨(R u96 Z820 96),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3784,(R u96 Z820 96)⟩,⟨(R u18 Z1081 18),(R u48 Z2333 48),Z3932,(R u18 Z1081 18)⟩⟩,⟨⟨Z314,Z1394,(R (R Z2933 u59 59) u61 61),Z4093⟩,⟨Z647,(R u98 (R u65 Z1695 65) 98),Z3539,Z647⟩,⟨(R u82 Z907 82),(R u34 Z2122 34),Z3837,(R u82 Z907 82)⟩,⟨(R Z1153 u55 55),(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3958,(R Z1153 u55 55)⟩⟩,⟨⟨(R u1 Z424 1),Z1455,Z2989,(R Z4149 u124 124)⟩,⟨Z726,Z1780,Z3620,Z726⟩,⟨(R Z966 u67 67),(R Z2218 u111 111),Z3881,(R Z966 u67 67)⟩,⟨(R u96 Z1210 96),(R u98 (R u82 Z2577 82) 98),Z3982,(R u96 Z1210 96)⟩⟩,⟨⟨Z529,(R u62 Z1509 62),Z3319,Z529⟩,⟨(R u48 Z781 48),Z1877,Z3722,(R u48 Z781 48)⟩,⟨Z1023,(R (R Z2275 u112 112) u124 124),Z3910,Z1023⟩,⟨Z1262,Z2647,Z4008,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1285 u73 73),(R u56 Z2665 56),Z4021⟩,⟨Z548,(R u96 Z1528 96),Z3328,Z548⟩,⟨(R u48 Z792 48),(R u98 Z1936 98),Z3756,(R u48 Z792 48)⟩,⟨Z1043,(R (R Z2299 u47 47) u61 61),Z3918,Z1043⟩⟩,⟨⟨(R u1 Z207 1),(R Z1363 u59 59),(R u62 Z2762 62),Z4059⟩,⟨Z625,(R u128 (R u96 Z1651 96) 128),Z3493,Z625⟩,⟨(R u18 (R u1 Z840 1) 18),Z2074,Z3803,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1107 82),(R u48 Z2342 48),Z3940,(R u82 Z1107 82)⟩⟩,⟨⟨(R u39 Z320 39),Z1404,(R (R Z2959 u123 123) u125 125),Z4118⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z1735 98),Z3559,(R (R Z666 u69 69) u73 73)⟩,⟨Z926,(R u98 Z2152 98),Z3860,Z926⟩,⟨Z1161,Z2511,Z3964,Z1161⟩⟩,⟨⟨Z497,(R Z1473 u61 61),(R (R Z3093 u59 59) u64 64),(R Z4160 u124 124)⟩,⟨(R Z749 u47 47),(R u34 Z1815 34),Z3654,(R Z749 u47 47)⟩,⟨(R u18 Z974 18),(R u48 Z2224 48),Z3886,(R u18 Z974 18)⟩,⟨(R u96 Z1225 96),Z2597,Z3990,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1299 18),(R (R Z2699 u120 120) u124 124),(R Z4032 u124 124)⟩,⟨Z587,(R u96 Z1540 96),Z3339,Z587⟩,⟨(R u96 Z806 96),(R u98 Z1950 98),Z3761,(R u96 Z806 96)⟩,⟨Z1053,(R (R Z2325 u111 111) u125 125),Z3922,Z1053⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1369,(R u56 Z2872 56),Z4082⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),Z3505,Z631⟩,⟨(R u82 (R u65 Z866 65) 82),Z2086,Z3826,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1115 82),(R (R Z2376 u112 112) u126 126),Z3945,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z378 u40 40),(R u96 Z1425 96),(R (R Z2964 u123 123) u125 125),Z4125⟩,⟨Z703,Z1746,Z3585,Z703⟩,⟨Z940,Z2170,Z3873,Z940⟩,⟨(R (R Z1180 u95 95) u119 119),Z2537,Z3970,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z513,Z1490,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z513⟩,⟨Z755,(R u98 Z1839 98),Z3686,Z755⟩,⟨(R u82 Z998 82),Z2233,Z3899,(R u82 Z998 82)⟩,⟨Z1242,(R (R Z2620 u55 55) u59 59),Z3997,Z1242⟩⟩⟩,⟨⟨⟨Z158,(R u82 Z1322 82),(R (R Z2724 u55 55) u61 61),Z4040⟩,⟨Z595,(R u63 Z1569 63),Z3439,Z595⟩,⟨Z814,(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),Z3765,Z814⟩,⟨(R Z1072 u69 69),(R u48 Z2330 48),Z3927,(R Z1072 u69 69)⟩⟩,⟨⟨Z308,(R (R Z1390 u95 95) u123 123),(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),Z4090⟩,⟨Z637,(R u98 (R u65 Z1689 65) 98),Z3524,Z637⟩,⟨(R u82 Z902 82),Z2102,Z3831,(R u82 Z902 82)⟩,⟨Z1135,(R u48 Z2448 48),Z3951,Z1135⟩⟩,⟨⟨(R u1 Z420 1),(R Z1444 u124 124),(R u62 Z2977 62),(R Z4131 u124 124)⟩,⟨Z721,(R u39 Z1763 39),Z3595,Z721⟩,⟨Z961,(R (R Z2195 u47 47) u59 59),Z3877,Z961⟩,⟨(R u56 Z1189 56),(R u34 (R u18 Z2557 18) 34),Z3978,(R u56 Z1189 56)⟩⟩,⟨⟨Z522,(R (R Z1499 u95 95) u125 125),(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),Z522⟩,⟨(R (R Z775 u95 95) u111 111),(R u39 Z1866 39),Z3706,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1009 82),(R u48 Z2241 48),Z3905,(R u82 Z1009 82)⟩,⟨Z1256,(R Z2644 u123 123),Z4005,Z1256⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1341,(R (R Z2752 u119 119) u125 125),Z4052⟩,⟨Z616,(R u128 (R u96 Z1645 96) 128),Z3464,Z616⟩,⟨Z830,(R (R Z2059 u103 103) u112 112),Z3787,Z830⟩,⟨(R u18 Z1083 18),(R u62 Z2335 62),Z3934,(R u18 Z1083 18)⟩⟩,⟨⟨(R u39 Z315 39),Z1397,(R (R Z2934 u59 59) u61 61),Z4094⟩,⟨Z648,(R u34 (R Z1729 u2 2) 34),Z3540,Z648⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),Z3848,(R u82 Z910 82)⟩,⟨(R Z1154 u55 55),(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),(R Z3959 u124 124),(R Z1154 u55 55)⟩⟩,⟨⟨(R u1 Z426 1),Z1464,(R (R Z3017 u124 124) u126 126),Z4153⟩,⟨Z729,(R (R Z1794 u67 67) u103 103),Z3632,Z729⟩,⟨(R Z967 u67 67),(R (R Z2219 u111 111) u123 123),Z3882,(R Z967 u67 67)⟩,⟨(R u96 Z1213 96),(R u98 (R u82 Z2583 82) 98),Z3983,(R u96 Z1213 96)⟩⟩,⟨⟨Z531,(R u62 Z1510 62),Z3321,Z531⟩,⟨(R u48 Z784 48),(R (R Z1900 u69 69) u103 103),Z3733,(R u48 Z784 48)⟩,⟨Z1025,Z2276,Z3912,Z1025⟩,⟨Z1265,(R u56 Z2652 56),Z4012,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1286 u73 73),(R u56 Z2666 56),Z4023⟩,⟨Z557,(R u96 Z1529 96),Z3333,Z557⟩,⟨(R u48 Z795 48),(R u98 Z1937 98),Z3758,(R u48 Z795 48)⟩,⟨Z1044,(R (R Z2300 u47 47) u61 61),Z3919,Z1044⟩⟩,⟨⟨(R u1 Z211 1),(R Z1364 u59 59),(R u62 (R u56 Z2767 56) 62),Z4060⟩,⟨Z627,(R u128 (R u96 Z1652 96) 128),Z3495,Z627⟩,⟨(R u82 (R u65 Z859 65) 82),Z2076,Z3806,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1108 82),(R u62 (R u48 Z2343 48) 62),Z3941,(R u82 Z1108 82)⟩⟩,⟨⟨Z334,Z1414,(R (R Z2960 u123 123) u125 125),Z4119⟩,⟨Z677,(R u98 Z1736 98),Z3560,Z677⟩,⟨Z934,(R u98 Z2154 98),Z3861,Z934⟩,⟨Z1167,Z2512,Z3965,Z1167⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1478,(R (R Z3094 u59 59) u64 64),(R Z4165 u124 124)⟩,⟨(R Z750 u47 47),(R Z1824 u40 40),Z3670,(R Z750 u47 47)⟩,⟨(R u18 Z981 18),(R u48 Z2228 48),Z3895,(R u18 Z981 18)⟩,⟨(R Z1231 u120 120),(R (R Z2615 u55 55) u59 59),Z3991,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1303 18),Z2700,Z4034⟩,⟨Z588,(R Z1551 u126 126),Z3341,Z588⟩,⟨Z808,(R u39 Z1971 39),Z3762,Z808⟩,⟨Z1058,(R (R Z2326 u111 111) u125 125),Z3923,Z1058⟩⟩,⟨⟨Z300,Z1370,(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z4083⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z3506,Z632⟩,⟨(R u18 Z894 18),Z2088,Z3828,(R u18 Z894 18)⟩,⟨(R u82 Z1120 82),(R (R Z2378 u112 112) u126 126),Z3947,(R u82 Z1120 82)⟩⟩,⟨⟨Z400,(R u96 Z1426 96),Z2965,Z4127⟩,⟨Z707,(R u39 Z1751 39),Z3586,Z707⟩,⟨Z948,Z2179,Z3874,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),Z2538,Z3973,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z515,(R (R Z1495 u95 95) u125 125),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z515⟩,⟨Z761,Z1852,Z3697,Z761⟩,⟨(R u82 Z999 82),(R u48 Z2235 48),Z3900,(R u82 Z999 82)⟩,⟨Z1247,Z2623,Z3998,Z1247⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1323 82),(R (R Z2726 u55 55) u61 61),Z4044⟩,⟨Z601,(R u63 Z1571 63),Z3445,Z601⟩,⟨(R u96 Z815 96),(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),Z3773,(R u96 Z815 96)⟩,⟨(R Z1074 u69 69),(R u48 Z2331 48),Z3929,(R Z1074 u69 69)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1392 u95 95) u123 123),Z2912,Z4091⟩,⟨Z639,(R u98 (R u65 Z1692 65) 98),Z3525,Z639⟩,⟨(R u82 Z903 82),(R Z2114 u73 73),Z3833,(R u82 Z903 82)⟩,⟨Z1141,(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3955,Z1141⟩⟩,⟨⟨(R u1 Z421 1),Z1447,(R u62 Z2978 62),Z4141⟩,⟨Z723,(R u39 Z1764 39),Z3596,Z723⟩,⟨(R Z964 u67 67),(R (R Z2196 u47 47) u59 59),Z3878,(R Z964 u67 67)⟩,⟨(R u56 Z1192 56),(R u34 (R u18 Z2560 18) 34),(R Z3979 u124 124),(R u56 Z1192 56)⟩⟩,⟨⟨Z524,Z1500,Z3317,Z524⟩,⟨(R (R Z776 u95 95) u111 111),(R u39 Z1867 39),Z3716,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1011 82),(R u48 Z2242 48),Z3907,(R u82 Z1011 82)⟩,⟨Z1259,(R (R Z2645 u119 119) u123 123),Z4006,Z1259⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1342,Z2753,Z4054⟩,⟨Z618,(R u96 Z1646 96),Z3465,Z618⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3789,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1087 18),(R u62 Z2337 62),Z3935,(R u18 Z1087 18)⟩⟩,⟨⟨Z317,Z1398,(R (R Z2935 u59 59) u61 61),Z4098⟩,⟨Z654,(R u98 Z1730 98),Z3542,Z654⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2128 34),Z3849,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1155 u55 55),(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3961,(R Z1155 u55 55)⟩⟩,⟨⟨Z460,(R Z1469 u61 61),Z3085,Z4155⟩,⟨Z735,(R (R Z1795 u67 67) u103 103),Z3637,Z735⟩,⟨Z970,(R (R Z2221 u111 111) u123 123),Z3883,Z970⟩,⟨Z1214,(R u98 (R u82 Z2586 82) 98),Z3984,Z1214⟩⟩,⟨⟨Z536,(R u62 Z1519 62),Z3323,Z536⟩,⟨(R u48 Z786 48),(R (R Z1901 u69 69) u103 103),Z3735,(R u48 Z786 48)⟩,⟨Z1032,Z2285,Z3913,Z1032⟩,⟨Z1268,(R u56 Z2653 56),(R Z4013 u124 124),Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
