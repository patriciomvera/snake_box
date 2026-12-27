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
private def s2571129 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 15704342629) (lf 286727) (lf 286727)) (lf 15637815465) (lf 8707854109071898132620) (lf 3162407)) (node (lf 6493974569610265067656) (lf 97318524526737) (lf 8120901705) (lf 3342675)) (node (lf 7969822190145161560200) (lf 66524279136297) (lf 1941733) (lf 3506557)) (node (lf 18144022470673) (lf 581699) (lf 134156727894194) (lf 133051511095326))) (node (node (lf 110512261243017) (lf 129205167038635) (lf 102157552558725185994768402) (lf 3244337)) (node (lf 99516339658901) (lf 102816619602099) (lf 121510733373595) (lf 3514795)) (node (lf 12550643867) (lf 34638710399003) (lf 7047274537) (lf 117657408552976)) (node (lf 10805813393) (lf 6912925767) (lf 66528306077785) (lf 119858445107246))) (node (node (lf 11611119757) (lf 15906218155) (lf 16443416787) (lf 3506491)) (node (lf 30238650327047) (lf 12416622771) (lf 6241820701) (lf 3457387)) (node (lf 86322065875085) (lf 1548349) (lf 130307900334283) (lf 119856968712216)) (node (lf 1368103) (lf 14564335817) (lf 3162371) (lf 12214796342))) (node (node (lf 11745353871) (lf 97318524510351) (lf 118211661586583) (lf 3211591)) (node (lf 84628054252200188107194376) (lf 11437260579666835947558) (lf 1859683) (lf 3309941)) (node (lf 18144022454287) (lf 4228341815) (lf 130307833233580) (lf 15369207836)) (node (lf 126456052383911) (lf 15772377291) (lf 3522833) (lf 983107)))) (node (node (node (node (lf 1543626759) (lf 983141) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 183623408467982) (lf 3424553)) (node (lf 7674638256168252850312) (lf 11879653521) (lf 119311441764505) (lf 3473751)) (node (lf 32437539397651) (lf 11511025036863824265240) (lf 1612345848116297798) (lf 3441023)) (node (lf 18143888220177) (lf 696393) (lf 8121131123) (lf 12482723875))) (node (node (lf 1269901) (lf 15772115115) (lf 133605092925651) (lf 3424565)) (node (lf 1237015) (lf 102266796671155) (lf 120960977551514) (lf 3342691)) (node (lf 14698143899) (lf 11584834534455804051498) (lf 7047028777) (lf 126453501706256)) (node (lf 352291) (lf 127008023060679) (lf 1693419988130267224) (lf 128654538260526))) (node (node (lf 112711552966797) (lf 15906218125) (lf 14564368533) (lf 3309885)) (node (lf 118208171548823) (lf 12685090997) (lf 121510733455517) (lf 3375473)) (node (lf 103914654638221) (lf 4094124077) (lf 129758144512170) (lf 128653061865496)) (node (lf 30239724199943) (lf 14564270217) (lf 3260675) (lf 12483076154))) (node (node (lf 26940249612303) (lf 792729753094504590) (lf 118761685827734) (lf 3244363)) (node (lf 101715094462601) (lf 101717107957927) (lf 106994141370980030466244642) (lf 3408249)) (node (lf 10551816850933027127318) (lf 4228309023) (lf 202317388120112) (lf 10469965852)) (node (lf 3825541159) (lf 7315497035) (lf 3522845) (lf 126458199326806)))) (node (node (node (node (lf 4764917767) (lf 15436021862) (lf 4764917767) (lf 4764917767)) (lf 58827831894059) (lf 1728595) (lf 3326251)) (node (lf 5570224147) (lf 63225610018867) (lf 1794139) (lf 3473755)) (node (lf 50029859659795) (lf 12416639129) (lf 127008828350631) (lf 83572547584016)) (node (lf 88521357631641) (lf 1745101) (lf 8121131093) (lf 15435874339))) (node (node (lf 1400975) (lf 4094009387) (lf 133055269994707) (lf 3506487)) (node (lf 17044108140551) (lf 1482805) (lf 6241869909) (lf 3457383)) (node (lf 1286173) (lf 11584834533905444192282) (lf 128108407095464) (lf 85772107743256)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 7852630109) (lf 12214362166))) (node (node (lf 2080514063) (lf 26941189316623) (lf 1761367) (lf 3547567)) (node (lf 117658348617879) (lf 16443220149) (lf 121510666272924) (lf 3482023)) (node (lf 121508719730829) (lf 11658617006051033448476) (lf 1941613) (lf 10469269532)) (node (lf 88859811084653856798556166) (lf 6107537483) (lf 3350935) (lf 133053390143546))) (node (node (lf 79724190736521) (lf 1450033) (lf 5973401673) (lf 3408207)) (node (lf 119307280490633) (lf 101167352135846) (lf 133056612303075) (lf 3506553)) (node (lf 88521357615255) (lf 12685025441) (lf 1990771) (lf 102265185058846)) (node (lf 7046897705) (lf 14027432139) (lf 3490079) (lf 14630559834)))) (node (node (node (lf 40133852274697) (lf 102816082665643) (lf 63227623530515) (lf 3506479)) (node (lf 1220629) (lf 63225610002451) (lf 1558296054712647706) (lf 3408225)) (node (lf 10404369013426366930962) (lf 833265998702641304) (lf 127008761233574) (lf 95667175669776)) (node (lf 10805829785) (lf 5839069255) (lf 134706483601589) (lf 100067235512366))) (node (node (lf 1663147) (lf 4094009357) (lf 7852433491) (lf 3309881)) (node (lf 47832447000599) (lf 4094107701) (lf 6241869909) (lf 3342697)) (node (lf 85835946946058649289785356) (lf 103366643826858) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 1482925) (lf 14027399367) (lf 208914994790460) (lf 15369420854))) (node (node (lf 3154370575) (lf 11142112670088899674126) (lf 1540279456911376406) (lf 3260741)) (node (lf 31338296188951) (lf 34638441930803) (lf 193520221224992) (lf 3391859)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 7315742765) (lf 10469531676)) (node (lf 127005875314855) (lf 12175328519691929477186) (lf 3547567) (lf 1876035))) (node (node (lf 97316510998665) (lf 3288702993) (lf 66526426882073) (lf 3539279)) (node (lf 7969714099905612644488) (lf 1515577) (lf 893029) (lf 3391869)) (node (lf 87971601793166) (lf 1515697) (lf 1666395641519685682) (lf 10604027934)) (node (lf 11342766217) (lf 15906513101) (lf 3227941) (lf 133055537627226))))) (node (node (node (node (node (lf 548871) (lf 15705350250) (lf 548871) (lf 548871)) (lf 15637881001) (lf 22414966854) (lf 3211559)) (node (lf 7674566190327676371080) (lf 11879702697) (lf 5973286937) (lf 3359063)) (node (lf 1269787) (lf 66524279136281) (lf 2007269) (lf 3359103)) (node (lf 2214846493) (lf 614467) (lf 134156727763122) (lf 10604183582))) (node (node (lf 109962438246537) (lf 12550791339) (lf 102158438002440724053245970) (lf 3162419)) (node (lf 117108525703317) (lf 133602945179827) (lf 120960977617098) (lf 3539297)) (node (lf 14698127515) (lf 33539064487963) (lf 66527500754985) (lf 119856431841296)) (node (lf 10805780625) (lf 5839052807) (lf 66528306077753) (lf 11677769774))) (node (node (lf 13758603405) (lf 12685025453) (lf 14295916693) (lf 3522875)) (node (lf 47832447049751) (lf 12685058227) (lf 761933) (lf 3506539)) (node (lf 103914386186389) (lf 33539064504349) (lf 130307900334251) (lf 10201374744)) (node (lf 30239724216359) (lf 15638077641) (lf 3187075) (lf 12482797626))) (node (node (lf 95668115996815) (lf 97318524477583) (lf 118761685926086) (lf 3342663)) (node (lf 84122774184073) (lf 11437260579666835947542) (lf 63229100089443) (lf 3342709)) (node (lf 34636831121435) (lf 4228341807) (lf 130307430383788) (lf 126454307012636)) (node (lf 126456052433063) (lf 128657491853515) (lf 3211543) (lf 119861129461846)))) (node (node (node (node (lf 2617368583) (lf 1876088) (lf 2617368583) (lf 2617368583)) (lf 32438747504683) (lf 14027423944) (lf 3162411)) (node (lf 7674638256168252833928) (lf 797232803100295312) (lf 119311441666201) (lf 3490135)) (node (lf 50029725442067) (lf 12416639157) (lf 1612345848116297766) (lf 3473791)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 66528306159701) (lf 14362001443))) (node (node (lf 1400973) (lf 1053944579064430763) (lf 133605361361107) (lf 3408183)) (node (lf 17044108140563) (lf 133053122248883) (lf 990912328639266970) (lf 3359079)) (node (lf 120409073901723) (lf 11584834534455804051482) (lf 108807751456828358694338600) (lf 128652524994576)) (node (lf 417827) (lf 14362935495) (lf 1693419988130267192) (lf 133052584837166))) (node (node (lf 1171471) (lf 8707709976289488486540) (lf 16443482325) (lf 3244351)) (node (lf 118209782161559) (lf 12416622741) (lf 121510733389981) (lf 3408241)) (node (lf 103914386137229) (lf 4094124061) (lf 129758144315562) (lf 133051108442136)) (node (lf 56628540203047) (lf 15638012041) (lf 3285391) (lf 15369453626))) (node (node (lf 26939175837705) (lf 96768768688270) (lf 118211594469526) (lf 3342667)) (node (lf 119307280507017) (lf 101717107957911) (lf 133606435250403) (lf 3424633)) (node (lf 10551816850933027127310) (lf 4228243487) (lf 24696946736) (lf 10603487262)) (node (lf 7046766631) (lf 7315628109) (lf 3359007) (lf 128657222615126)))) (node (node (node (node (lf 4765048839) (lf 133056611369066) (lf 4765048839) (lf 4765048839)) (lf 10994520702001000833058) (lf 50033618231379) (lf 3359023)) (node (lf 3422773267) (lf 63225878454323) (lf 51133398278219) (lf 3490139)) (node (lf 50031738740763) (lf 101717107875993) (lf 127558852821190) (lf 85771570872336)) (node (lf 88521357631633) (lf 1876173) (lf 8121131061) (lf 15704342563))) (node (node (lf 1663119) (lf 7315234859) (lf 133055538430163) (lf 3522871)) (node (lf 30238650343447) (lf 3825639475) (lf 6241869901) (lf 3506535)) (node (lf 33537319477275) (lf 103916399648939) (lf 1925227) (lf 86871619387416)) (node (lf 1417385) (lf 7047028807) (lf 7852630077) (lf 117659958689846))) (node (node (lf 3154255887) (lf 34637904994319) (lf 48934106488855) (lf 3178821)) (node (lf 117659959230615) (lf 16443154581) (lf 121510263619740) (lf 3506545)) (node (lf 6936696433977169445004) (lf 12685107381) (lf 893035) (lf 95667980976156)) (node (lf 88859811120682653817520134) (lf 7181279307) (lf 3449251) (lf 12483231802))) (node (node (lf 97316511015053) (lf 3288719405) (lf 8120901719) (lf 3440975)) (node (lf 119309428007061) (lf 101167352135830) (lf 1876069) (lf 3187075)) (node (lf 88521357615247) (lf 1548465) (lf 64329148424243) (lf 10603749406)) (node (lf 89464347826477860678582280) (lf 14832738507) (lf 3522847) (lf 15369715802)))) (node (node (node (lf 9740205143287027277830) (lf 11745468587) (lf 63228026216531) (lf 3522863)) (node (lf 15944596496403) (lf 92484965266054652776169490) (lf 1558296054712582170) (lf 3440993)) (node (lf 10671595675) (lf 1531963) (lf 1908841) (lf 100065222246416)) (node (lf 10805829777) (lf 6912811079) (lf 134706416615636) (lf 102266258800686))) (node (node (lf 909820593553129612) (lf 7315365933) (lf 6241853525) (lf 3326265)) (node (lf 30238650327059) (lf 7852204085) (lf 6241869901) (lf 3359083)) (node (lf 85837127537679366701088780) (lf 103366643826842) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 1876141) (lf 14564270279) (lf 208914994659388) (lf 126456051843126))) (node (node (lf 10671497359) (lf 11142112670088899641358) (lf 1540278906820018198) (lf 3293509)) (node (lf 84628054144109948558278664) (lf 31339772796967) (lf 23623073824) (lf 3424627)) (node (lf 8117414155484147122316) (lf 12685058205) (lf 893005) (lf 117658213859356)) (node (lf 127005875364007) (lf 129207314784459) (lf 3383707) (lf 15435874371))) (node (node (lf 114910844559501) (lf 3288670225) (lf 8120901717) (lf 3162451)) (node (lf 7969822190145161576596) (lf 31339772813337) (lf 958565) (lf 3416479)) (node (lf 87971601760398) (lf 1515681) (lf 1666395090623021106) (lf 15369224222)) (node (lf 15637749927) (lf 14027432077) (lf 3260709) (lf 14630715482))))) (node (node (node (node (node (lf 1161964990027153414) (lf 16241279077) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 15637749897) (lf 22414966798) (lf 3309863)) (node (lf 7674638247921714299016) (lf 11879702673) (lf 8120901657) (lf 3408215)) (node (lf 32437673631771) (lf 66524279119897) (lf 1892455) (lf 3383707)) (node (lf 2214846489) (lf 680003) (lf 133605831098546) (lf 11677319203))) (node (node (lf 109962438312073) (lf 129205167055019) (lf 102158438020455122562727954) (lf 3277107)) (node (lf 116560313385109) (lf 133603213615283) (lf 990912328639266970) (lf 3162467)) (node (lf 120409073885339) (lf 33539064422427) (lf 8121032777) (lf 9664503824)) (node (lf 725166411895472272) (lf 6912794631) (lf 66528305946681) (lf 15369355310))) (node (node (lf 95118293082253) (lf 15906250925) (lf 14832836821) (lf 3244349)) (node (lf 84023517546404981246148614) (lf 12148170901) (lf 6241755165) (lf 3539307)) (node (lf 121506572230805) (lf 4094124085) (lf 129207851638955) (lf 15369175064)) (node (lf 56628003282983) (lf 14027399305) (lf 3195139) (lf 117660227125306))) (node (node (lf 1187857) (lf 792729753094504590) (lf 972895731106496662) (lf 3424585)) (node (lf 101715094462613) (lf 11437260579666835849238) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 18144022421519) (lf 4228341791) (lf 7315726385) (lf 128653330300956)) (node (lf 1384489) (lf 1679437) (lf 3522841) (lf 14362124374)))) (node (node (node (node (lf 4764852231) (lf 128658296356966) (lf 4764852231) (lf 4764852231)) (lf 58827026571307) (lf 14027423888) (lf 3244331)) (node (lf 1812127763) (lf 1466419) (lf 119311374647496) (lf 3359067)) (node (lf 50031738724379) (lf 101717107974297) (lf 1612345848116068390) (lf 3506559)) (node (lf 2214830097) (lf 1679561) (lf 66528306159669) (lf 14630469667))) (node (node (lf 1663117) (lf 1417261) (lf 133605361377491) (lf 3424567)) (node (lf 30238247673875) (lf 133053390684339) (lf 120410617757850) (lf 3408231)) (node (lf 14698373275) (lf 11584834534455803985946) (lf 128108608430249) (lf 133050571571216)) (node (lf 811043) (lf 15436677319) (lf 1693419988130136120) (lf 11677925422))) (node (node (lf 1140973575) (lf 1433647) (lf 14832803989) (lf 3326271)) (node (lf 118209782210711) (lf 16443187381) (lf 121510666338508) (lf 3441009)) (node (lf 121506572181645) (lf 4094074909) (lf 1062978719843958954) (lf 10201530392)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 3293443) (lf 126456320278586))) (node (node (lf 10035244966473436872716) (lf 96768768655502) (lf 1777753) (lf 3457357)) (node (lf 119309428007063) (lf 101717107859607) (lf 128658297356515) (lf 3449251)) (node (lf 10551816850933027094542) (lf 11732412989545260630046) (lf 24696913968) (lf 95668115193886)) (node (lf 3825606697) (lf 7315496973) (lf 3408159) (lf 133055269191766)))) (node (node (node (node (lf 13745036271623) (lf 15704457322) (lf 13745036271623) (lf 13745036271623)) (lf 10994736874783114616866) (lf 63228026200147) (lf 3440943)) (node (lf 5570256915) (lf 32439284424723) (lf 51133398212635) (lf 3318163)) (node (lf 50031738707987) (lf 12416622745) (lf 127558852821158) (lf 86871082516496)) (node (lf 10805829789) (lf 125358554317000) (lf 7852433461) (lf 16241279011))) (node (node (lf 1400987) (lf 4094042157) (lf 5973385299) (lf 3211577)) (node (lf 47830836387863) (lf 4094074931) (lf 761947) (lf 3211625)) (node (lf 33537051025429) (lf 103916399648923) (lf 59930565173323) (lf 10200834072)) (node (lf 1482921) (lf 7047028745) (lf 7315628093) (lf 119858981978166))) (node (node (lf 25840603750407) (lf 25841409253391) (lf 1540279456911474758) (lf 3195205)) (node (lf 117659959279767) (lf 9002857885867424759956) (lf 6241853473) (lf 3539313)) (node (lf 8117288054694580748428) (lf 12685107373) (lf 7315742765) (lf 100066027552796)) (node (lf 100617059377319) (lf 58829979623499) (lf 3482023) (lf 14362001475))) (node (node (lf 97316511015049) (lf 3288719401) (lf 5973401625) (lf 3457359)) (node (lf 119309428007049) (lf 101167352037526) (lf 827491) (lf 3219847)) (node (lf 720663361889681550) (lf 1548449) (lf 1666395641519816786) (lf 117658348077086)) (node (lf 11879653543) (lf 15906480331) (lf 3178789) (lf 126458467762266)))) (node (node (node (lf 92919001391241) (lf 129204361732267) (lf 50033618214931) (lf 3178801)) (node (lf 29139004497941) (lf 92487031301390908245950482) (lf 1558295504352788506) (lf 3473761)) (node (lf 102815008792731) (lf 34638710399027) (lf 8121032807) (lf 102264245534736)) (node (lf 88521223381137) (lf 56630687899719) (lf 134706416615604) (lf 11677491246))) (node (node (lf 42333143965709) (lf 11879686315) (lf 14564368595) (lf 3359035)) (node (lf 47830836371475) (lf 7852236853) (lf 6241869853) (lf 3391851)) (node (lf 85837127663781805736280084) (lf 103366643761306) (lf 1630362445917274154) (lf 10201096216)) (node (lf 1876149) (lf 15638012103) (lf 208914457788476) (lf 128655075131446))) (node (node (lf 11745239183) (lf 11142112669538808283150) (lf 119311441748119) (lf 3342661)) (node (lf 84628054252200188107210772) (lf 31339772698647) (lf 23623041056) (lf 3473779)) (node (lf 8117414157133615890572) (lf 12684992669) (lf 892973) (lf 119857237147676)) (node (lf 100067236446375) (lf 14698520779) (lf 3211529) (lf 15704342595))) (node (node (lf 114910844559497) (lf 11215841098488869093392) (lf 5973385241) (lf 3277139)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 1876195) (lf 3441021)) (node (lf 87421510402190) (lf 1450145) (lf 133605898215603) (lf 126454441230366)) (node (lf 12416589993) (lf 15906611405) (lf 3309861) (lf 15435874405))))) (node (node (node (node (node (lf 1006706695) (lf 16242221170) (lf 1006706695) (lf 1006706695)) (lf 8560118009301034123400) (lf 22414934030) (lf 3326247)) (node (lf 7674638256168252850316) (lf 11879686289) (lf 66526426767385) (lf 3424599)) (node (lf 50029859676187) (lf 66524279021593) (lf 57731273482311) (lf 3408255)) (node (lf 2214846481) (lf 811075) (lf 2007157) (lf 12214255651))) (node (node (lf 1171597) (lf 15772016811) (lf 120410953392339) (lf 3309875)) (node (lf 116560313417877) (lf 133603213631667) (lf 120960977617050) (lf 3309923)) (node (lf 12550660251) (lf 32439015923739) (lf 8121032745) (lf 15369109520)) (node (lf 319523) (lf 98531217821732469624815622) (lf 66527500640313) (lf 126455514972206))) (node (node (lf 112710479126669) (lf 15906349229) (lf 16443449557) (lf 3277117)) (node (lf 100615985504407) (lf 16443154611) (lf 761885) (lf 3285391)) (node (lf 103914386186381) (lf 33539064438813) (lf 129758144512202) (lf 126454038577176)) (node (lf 56628540153895) (lf 15638143177) (lf 3227907) (lf 119859250413626))) (node (node (lf 26939175854093) (lf 96768768688294) (lf 118761685926038) (lf 3162443)) (node (lf 119307280507029) (lf 11437260579116744491030) (lf 106994141352965631956762658) (lf 3375481)) (node (lf 17044242358287) (lf 4228309039) (lf 24696946792) (lf 133051376877596)) (node (lf 3288670247) (lf 6241755211) (lf 3244315) (lf 15369683030)))) (node (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 14027391120) (lf 3309867)) (node (lf 3422740499) (lf 32439284441139) (lf 119311240331416) (lf 3391835)) (node (lf 32437673615379) (lf 12416639145) (lf 1612345298024710182) (lf 3539327)) (node (lf 2214797329) (lf 1745097) (lf 7852679221) (lf 1876003))) (node (node (lf 1269903) (lf 3288703019) (lf 119861130461395) (lf 3473719)) (node (lf 47830433718291) (lf 133053390700723) (lf 1810525) (lf 3424615)) (node (lf 981886983952629915) (lf 11584825526706189451290) (lf 128108541542600) (lf 9664659472)) (node (lf 434221) (lf 1646665) (lf 1693419987324829752) (lf 102266795671606))) (node (node (lf 25840603766799) (lf 26941189349415) (lf 16443416725) (lf 3350935)) (node (lf 100066162573463) (lf 12685058197) (lf 121510666338460) (lf 3457393)) (node (lf 121508719730837) (lf 4094009373) (lf 129207784521898) (lf 86871887822876)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 3326211) (lf 128655343566906))) (node (node (lf 10035244966473436872712) (lf 96218677297294) (lf 5973401685) (lf 3359055)) (node (lf 101715094446217) (lf 100617327796375) (lf 133056343867619) (lf 3473785)) (node (lf 10551816850382935736334) (lf 1548473) (lf 202317388120112) (lf 100066161770526)) (node (lf 7046832169) (lf 12249124504285601153036) (lf 3473695) (lf 14362280022)))) (node (node (node (node (lf 22541666230281) (lf 16241328242) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380184383522) (lf 50033483997203) (lf 3457327)) (node (lf 5570453523) (lf 63225878470707) (lf 1558296054712647754) (lf 3375457)) (node (lf 10404224882845128286226) (lf 12416524441) (lf 127558852591782) (lf 9663963152)) (node (lf 88521357598865) (lf 1630279) (lf 112434528969722038816768052) (lf 983075))) (node (node (lf 1663131) (lf 7315267629) (lf 6241820755) (lf 3277113)) (node (lf 30238247673863) (lf 3557187605) (lf 6241869853) (lf 3309929)) (node (lf 51129237069837) (lf 103916399583387) (lf 59930564976683) (lf 95667712540696)) (node (lf 1876137) (lf 12101532535098123534344) (lf 208914994790492) (lf 12214640694))) (node (node (lf 2080497671) (lf 11142112670088899674150) (lf 1540279456911474710) (lf 3227973)) (node (lf 1253401) (lf 1499191) (lf 23623073880) (lf 3359091)) (node (lf 8117414157133615939732) (lf 12685107357) (lf 7315742797) (lf 102265050841116)) (node (lf 127005338443943) (lf 7181393995) (lf 3514795) (lf 14630469699))) (node (node (lf 114910844559503) (lf 3288719377) (lf 66526426882121) (lf 3490127)) (node (lf 6789122479188201341064) (lf 100617260679318) (lf 860261) (lf 3375485)) (node (lf 87971601793174) (lf 12416589985) (lf 1666395641519816754) (lf 119857371365406)) (node (lf 12416524455) (lf 14832771277) (lf 3195173) (lf 128657491050586)))) (node (node (node (lf 110511187435657) (lf 12550774955) (lf 63228026183699) (lf 3211569)) (node (lf 46731190542357) (lf 92487031319405306755432466) (lf 121510733439131) (lf 3490145)) (node (lf 120407194837147) (lf 34638710399019) (lf 7047274569) (lf 9664225296)) (node (lf 10805813401) (lf 56629748359175) (lf 134705476960436) (lf 117659421818926))) (node (node (lf 10537279629) (lf 12684992683) (lf 14832804051) (lf 3391803)) (node (lf 47832446984211) (lf 93091568025198314593337364) (lf 761941) (lf 3441003)) (node (lf 85837127663781805736230924) (lf 102816283967642) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 125356406571176) (lf 13490512009) (lf 3129406) (lf 133053121708086))) (node (node (lf 96217938927759) (lf 97318524510375) (lf 119311441649815) (lf 3162439)) (node (lf 84628054252200188107210760) (lf 30239992635415) (lf 193520221224992) (lf 3506547)) (node (lf 1302559) (lf 851282596235411612) (lf 130307900154029) (lf 10469810204)) (node (lf 126455515512999) (lf 15772262603) (lf 3490065) (lf 16241279043))) (node (node (lf 114910844690577) (lf 11879702701) (lf 66526426865689) (lf 3293523)) (node (lf 7969822190145161576584) (lf 31339772715033) (lf 1908965) (lf 3473789)) (node (lf 1318945) (lf 103366442483872) (lf 134156727894226) (lf 128653464518686)) (node (lf 11879653513) (lf 15906480269) (lf 3326245) (lf 15436914790))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142240cc42d08c5 0x142a40dc381070e 0xe5240ec1a7035a 0x13c12c481f8782) (w 0x208e38286aa9043 0x18522f5c7050bd5 0x209635786158dda 0x1474413c4850e8d)) (q (w 0x209e41388109053 0x1b32415c6ed0dd5 0x123a416c6eb0dda 0x13ac289482f8782) (w 0x20ce24583949063 0x1a6a309c7050c25 0x1bae37588358dda 0x20e62d6883789ba))) (q (q (w 0x1f3241dc51d0b51 0x1a5a41ec7f50226 0x21060b6883f8bd6 0x210e2ed87030b7d) (w 0x1a5a422c7050dcd 0x1c1438148478e0a 0x16fc425c6971093 0x1b9a427c4dd109b)) (q (w 0x147441d85091046 0x18f6382863c90a3 0x175435848538d2e 0x1b9a42bc50f10ab) (w 0x21662df88499092 0x207a42dc1fb0a61 0x1c14364485d87e2 0xe52430c70310bf)))) (q (q (q (w 0x17642f948638802 0x177e35085de90cb 0x95a433c22504dd 0xa9c17948698396) (w 0x21b630986c890d7 0x16fa437c2a70671 0x176438748718e1a 0x17ba2f9c5f30b7e)) (q (w 0x1dc2439c6170da2 0xbca43ac76d044a 0x63c26e48778152 0x21ee089816a90f3) (w 0x1dc443ec21104b1 0x1bcc311487f8eda 0x6c414e85f50c47 0x220e066817c9103))) (q (q (w 0x10a423384470afd 0x221e166859e910b 0x22262c983450b71 0x222e13a85270ad1) (w 0x22361dc83c108d1 0x159c355c85f0d55 0x223e2a9851d0a1a 0x9ac448c0330a95)) (q (w 0x2256439816a9127 0x5ea44bc2c10551 0x76c28a489986f6 0x227618a81be9137) (w 0x227e37c86fb0d31 0x5da450c0c902f5 0x228e3b6879f0192 0x5dc06380c90f65))))) (q (q (q (q (w 0x229e0308798914b 0x1a7a454c5db0ded 0x1b4433a48ab8d42 0x19de3508676915b) (w 0x174c31648af8c32 0x22c641f84da8ba7 0x1a32459c3610ee1 0x22de34b88b58e0a)) (q (w 0x1f1a45cc6fb0c7d 0x1bda45dc1210246 0x174432e48bd916a 0x16fa45fc5ff0716) (w 0xc5c44e47098e12 0x20ce2448832913b 0x1bda460c5d50c2d 0xa3419548c38c26))) (q (q (w 0x18c62eb8630918b 0x1a0a463c6ed0d0d 0x232e37388c98e0a 0x18c62f8863105cd) (w 0x185c466c6d10e15 0x233e12d86178b7e 0x9aa30dc5d90c35 0x11cc3e048d18436)) (q (w 0x232434b48d38f66 0x235e37d86f891ab 0x18922ebc5d70be1 0x172e2fd829f0b96) (w 0xe2a2f8c7e7037d 0x17442ff46258ca6 0x1a0c22c45d18362 0x236603081788bff)))) (q (q (q (w 0x236e27e85030b01 0x237619d80350671 0x237e12d86130d2d 0x49c470c06102f9) (w 0x2396112854a91c7 0xb9c19588b90c55 0x227e44f84de8c57 0x19ba473c4eb0a91)) (q (w 0x23ae34b88e98e0a 0x1bec34748ed880e 0x17ba478c68511df 0x215434448f3915a) (w 0x18b247ac4590a1a 0x53c05346158c2a 0x1e6a316c2cf089a 0x1dc247bc76d06ca))) (q (q (w 0x23de47b836b06c6 0x1fd247cc1db0a2d 0x143247dc80f0836 0x23fe3be88fd8a3a) (w 0x147447f86ab0ad9 0x138c3bf48ff8efa 0x29a481c7811203 0x132c0aa4905858a)) (q (w 0x23fe47f8782920f 0x242627e85030afd 0xdac12d887302d9 0x242e350870c90e7) (w 0xce2486c5f302d9 0x1b3a487c3530542 0x152c27849118baa 0x11cc3d64913806e)))))) (q (q (q (q (q (w 0x91c2a549158f3e 0xfe42b14917847e 0x1c1435d49198a02 0x159c41685ae9237) (w 0xd2c108832c923b 0x6cc0dc8318923f 0xf3c20884ac9243 0x249643685689247)) (q (w 0x202493c6ed0db5 0x1aea494c02b0062 0x1c1436b492b90be 0x159c495853a925b) (w 0x24c60c88176925f 0x72c3fa49338192 0x24b436449358f6a 0x1b5e45486d6926f))) (q (q (w 0x16ba454c6eb09bd 0x24ac29e49398dce 0xb2419d492b8ad6 0x235c374493b8582) (w 0x185630a825c927b 0x17d449fc6f30b81 0x16b24a0c1b1000a 0x16243c14943890a)) (q (w 0x1b6637d86d8928b 0x251e2bb892d0dcd 0x16e24a4c21104b9 0x1124053494b8682) (w 0x25361e48022814f 0x17062e185c10009 0x170e2ed86bb0a75 0x15e22edc8d70d95)))) (q (q (q (w 0x10fc26946bb8b12 0x1f4c10887ac929f 0x254e26385ba92a3 0x1cca232c39708c9) (w 0x176432149558606 0x190e2a885bc8bb3 0x22a44a1c3031285 0x72c2874957890a)) (q (w 0x13be27e84ee92b3 0x16da31ec63d0ded 0x1754317495b898e 0xd401b854e8bab) (w 0xc4019854e8c5f 0x137c37585ae92bb 0x217e42f866e92bf 0x25860e0820904dd))) (q (q (w 0x258e01a803102f1 0x6c433d86f30be9 0x1b0636886c092cb 0x90e11f824304d5) (w 0x1ac24b3c1f504d5 0x84429e45d58baa 0x1af637d86bc92d3 0x25ae18181990e7d)) (q (w 0x1afe36d86ed0d7d 0x96236dc5d90651 0x1bcc33d486d90da 0x257a4b6c6530cf7) (w 0x1bcc333495f8a3a 0x25be138856a8ccf 0x25c61df83bd040d 0x1b224b9c5530b79))))) (q (q (q (q (w 0x10b425649759192 0x25e62a9856a92ef 0x96a357c6ed0d5d 0xd40bc4925924a) (w 0x11141ca497b84d6 0x2116422866e92fb 0xbda4bfc3f3094d 0x10fc1ca4981851a)) (q (w 0x261637d86849307 0x19c24c3c4790b59 0x9ba4c4c63f0df6 0x1b0429e498b844e) (w 0xa240128082931b 0x194a4c7c05b010e 0x24fe1c58005127e 0x27c04d8019002a))) (q (q (w 0x3760c480dd01be 0x62614782951281 0x54a4c8c2d10b3d 0x5e24c9c04106ba) (w 0x13842c0499580b6 0x2666153833e932f 0x6c24cdc3550679 0x13f427648bf917e)) (q (w 0x26761dd83aa89db 0x133e267839109a1 0x119a268c6a10da5 0x112c2bf499f885a) (w 0x268e21584a71343 0x9aa2e5c5cb0361 0x25fc25649a5850a 0x269e28884ee92ff)))) (q (q (q (w 0x16b24d4c6fb0bd9 0x1624424c5bf1092 0x213642684d89357 0x125c4d6c8ef0e0d) (w 0x26c625a89af8b7e 0x26ce00b830701bd 0x128a4dac3d1127d 0x26e625389b7806e)) (q (w 0x26ee20288eb09ad 0x924dec5530a71 0x235426e49bf877e 0xd940b449c188b2) (w 0x26a434749c38226 0x44c24d89c30d1f 0x1074209893e9353 0xf5c083849a938b))) (q (q (w 0xb1c1688338938f 0x272e41f84dc9393 0x4140b449cd82d6 0x20dc2d749cf86ca) (w 0x22a41bc51d090a 0x12d424d49d1804a 0x259e4b3826e93a7 0x275624c88b709b1)) (q (w 0x1a7a4ebc19702f5 0xa9c2c044d189a2 0x276e28f856693b3 0x100a4eec11f02f1) (w 0x160a4efc4dd11d6 0x13624f0c2cd0582 0x266241ac687106a 0x121426c49e38452))))))) (q (q (q (q (q (q (w 0x1a9c274850893cb 0x16fc485868a93cf 0x270a4f4c4591217 0x1c1c2df49eb8be6) (w 0x27be263884c93db 0x1db43cd88f713d5 0x17fe38285fe93e3 0x1c1a4f9c4b51099)) (q (w 0x16fc383c6f90df6 0xe2a4fbc5b713eb 0x3ec39b465d8cba 0x116417c80d902fe) (w 0x1a6434285ad09b2 0x16dc37c86fb0dd2 0x161c223844f096a 0x1be44c2845881b3))) (q (q (w 0x12d406c85b70152 0xda43cc40d98b0e 0x1db40c289f0930b 0x16fc46686b093e3) (w 0x2472358c51d0a12 0x15443cc83030a3a 0x3344f848cd8e6e 0x1cdc3d688cd054e)) (q (w 0x11b422384890b06 0x1e9c23584630152 0x1c0c42384d6919b 0x159c35585088e07) (w 0x1a2a423c51d0d57 0xda44f4468b8d42 0x1c1c2de491d8186 0x138442349f18b7e)))) (q (q (q (w 0x15441d080d90afe 0x1eb43cf891501b3 0x1e9c3d083ad119a 0xcc42ec870e919b) (w 0xeb423149f98b7e 0xcac31e85bc93f7 0x4b43cd88f70696 0x1d4c0818129051a)) (q (w 0x12bc22585830246 0x154446684ad0946 0x1e9c06c87ac919b 0xf843cf89150f42) (w 0x15042bf844713f6 0x20b42b340d9919a 0x18ce32886328a83 0x23362df82e30e1e))) (q (q (w 0x1be437d86e91075 0x1eb42c384b50b6e 0x16fc38385b88dd3 0x1a8438085bc8e0f) (w 0x27fe26c89fd8d3e 0x135a500c34b0655 0x28162b38a0389a2 0x281e201885f0acd)) (q (w 0x100a504c2410ac5 0x16dc37c86fb0ce2 0x153c1e78551096a 0xe4423183971412) (w 0x15fc22385870f4a 0x144a504c0d909d6 0x6cc2988a0b8756 0x18cc1734a0d89d6))))) (q (q (q (q (w 0x28245068562941f 0x3643d283910f42 0x28244db89a29413 0x364275857f0896) (w 0x135c23689fa81b3 0x9c404387189347 0x1a6025806902fe 0xe8420384db0ad6)) (q (w 0x19c436589a30f3e 0x16dc37c86fb0d32 0x268e3d3857f0b0e 0x28141cb846d08c5) (w 0x1e9c3d6851d108e 0xe8442387ac936f 0x12d43d389b70f3e 0xfe42a889a309c2))) (q (q (w 0x3641ca84b507fe 0x216441d49a38f4a 0x28260ef82f0936f 0x283617881b503bd) (w 0xfd44d184a30f41 0x1e9406c839507fa 0x12d448a8a049347 0x1614163859e9423)) (q (w 0x28562758a138afe 0x3663d280d91346 0x228a4d1c8b709b5 0x136c081817f02c6) (w 0x1a4434e85bf0932 0x121436887370e16 0x159c50284510d9e 0x154425a87ad1422)))) (q (q (q (w 0x1eb428e80d90822 0x25d422a41638f4e 0x245428e83a10ace 0xe8422a48a38f5a) (w 0x15ac034840692eb 0x1a5c364867309ba 0x1a0c34387050dda 0x30c0b4406988aa)) (q (w 0x10b4451879e8ce7 0x10442a881630f42 0x16fa0b1c7a701b2 0x1bcc329468790c2) (w 0x1422329c38b0d4a 0x231c22b48618a3a 0xc3c17848a38d36 0x195e32b838a9423))) (q (q (w 0x1be437d869909ad 0x16fa50cc5b7142f 0x16f424c879b0642 0x1c34380868d0452) (w 0x1a7c34b86a10e0a 0x13ac2a7841109ae 0x5fc07d4321896a 0x144c34c846109b6)) (q (w 0x6d437c85310df6 0x221c2cf82d30b6e 0x176c2db468d8b0e 0xa8c0ee46f98ace) (w 0x1c3629881bf0a2a 0x76450dc2290551 0x28760da84eb0a2a 0x146423082f51435)))))) (q (q (q (q (q (w 0x6d444e8a1d03f6 0x1cdc34685810e1a 0xc842368915090a 0xfd42af854f096a) (w 0x3642a887a5072a 0xc863d6816309d6 0x11522afc51b1415 0x1b3c1cb86d10d12)) (q (w 0x14c40fd85670a32 0x1e7c48a8a0b0a36 0x15443d283210852 0x58c27580d90822) (w 0x144c42d85188643 0xfe41ff80688d1b 0x10ac3cf8915072a 0x154419087a1085a))) (q (q (w 0x1a341cb80d90822 0x1a63d2816309d6 0x36631f86fb13d9 0xf3c2a54163865a) (w 0x44c19843218412 0x147c34a89e68663 0x2400289c50b9a 0x101c22a8459083a)) (q (w 0x1c14359866f0d06 0x135c34f86970d42 0x44c24d441d8742 0x116446a84d68c7f) (w 0x196e32d838a8cdf 0x17f428486950736 0x7b42bf81b109c2 0x15b42c385910b26)))) (q (q (q (w 0x1acc369883b0b5e 0x157434f86a10de2 0x1a0e28e8a0509ae 0x12d43d083db0945) (w 0x27ec2368683095e 0x1e9c3d187850f3a 0x1eb43d2839507ca 0x1b3e270857e8d3f)) (q (w 0x1e7448a84b50d05 0x1eb41f287a30f0a 0x1a7c3d283950f4e 0x12bc48a86828df7) (w 0x1bec3d083db0946 0x1e8c3c2879d0d3e 0x1e941ca83e50f4e 0x1bac2d4469f8f5a))) (q (q (w 0x1bee38185be8dd7 0x1c0e20288eb09b5 0x1372382c96d0715 0x1a84349470d91da) (w 0x1a8609684ac8d27 0x1b44385c70b0b7d 0x30c17146758cea 0x12d42ad841c90b7)) (q (w 0x1ac635887a6883b 0x211620188451075 0x211a46ac55b1409 0x1e143ce8915083a) (w 0x1e7c1d087ad0f46 0x23b61b0879a91d7 0x14cc3d3857111d5 0x151a475c57f09c2))))) (q (q (q (q (w 0x10724b6c5490072 0x14cc3d187850f3a 0x15c447589150dd2 0xcaa20ec79f0f4e) (w 0x21843d346e981b2 0x147446a868291d7 0x1e8c3c2879d0d07 0x11b425a87a70f5a)) (q (w 0x1db220ec41d13f6 0x16c442848d5930a 0x1e741d08683108e 0x13843d387a30f0a) (w 0x1eb43cf89150afe 0xe8448a88448d07 0x161c22584a3079e 0x1e9c3d6869f0d06))) (q (q (w 0x1a0e3cf841d0f42 0x27ec22283e10945 0x1a7c20e87a10d06 0x16fc42584da883b) (w 0x126234fc4b50d07 0xcea422c5bf135a 0xe84201484786ae 0x151c01c88e69097)) (q (w 0x1074034885189d6 0x239e0e0850a883b 0x5dc4c2c02f02f5 0x279e028816a935b) (w 0x166a50dc397080d 0x140c2ce459b8a06 0x221e28188868b3b 0x14ba2cfc5030b3d)))) (q (q (q (w 0x13fc298452f89fe 0x158e28085628a63 0x26422b0c5010ac1 0x6a410a49918896) (w 0xe9e1c083a6842b 0x85a1ecc38307b1 0x13dc29542178352 0x165e27d85968a57)) (q (w 0xa7214fc1ab053d 0x6ac14d429d8356 0x73e0d381ce8537 0x1082212c3850849) (w 0xe142114421870a 0x84e0d482128847 0x7420e9c1a703a5 0x6b427341d1834e))) (q (q (w 0x13960d684e489cf 0x262a274c1ad09d1 0x25ac3f74a1d80c2 0x19ce1b4867292d7) (w 0x21fa440c1ab1101 0xd84315487f91ee 0x26d61c189b48c57 0x124e2c3851389)) (q (w 0x173c00245cd8b9a 0x17162e280048b9f 0x122e3c5c70009 0x17d40d840058b92) (w 0x17d62fb81b08b93 0x6c22fbc5f90361 0x17f40d845f98bf6 0x7ce30481f28363)))))))) (q (q (q (q (q (q (q (w 0xdb215fc629057d 0x192c1b645fb8c9a 0x17f632a838a86db 0xeda1c5c6590715) (w 0x19b41f743b78cca 0x16fe38785be87df 0xafa0f9c6ed03e5 0x1bb41db42bf8dda)) (q (w 0xfbe36883ee876f 0x17922f0c6510bc1 0x19442f445e58ca2 0x182637986a48bd3) (w 0x1802314c6f30cbd 0x1bcc30546018de6 0x171637a85c48c17 0x17f22fac6f50be9))) (q (q (w 0x1b942e345fd8dea 0x17de37285f68b8f 0x12325c6e50cad 0x1b1c2fc40058d8e) (w 0xe2e363838a8bf3 0x1732326c6950cfd 0x1a5432d45cd8d2a 0x181e32786068ca3)) (q (w 0x18ea308c64f0c21 0x193c2e7463b8c9e 0x17ee32785fa8b9f 0x1392273c38709cd) (w 0xe1c27444e5870e 0x139e27a84e689d3 0x13a2272c4f509c9 0x13f427844e989ea)))) (q (q (q (w 0x193e281899089e3 0x244a32ac363123d 0x16c42b34657806a 0x116c0b384088cb3) (w 0x23bc46388ad093a 0x196e4f687090e16 0x280232fc3d71095 0xf5c24e4665821a)) (q (w 0x19fe47789ec8cdb 0x15aa34ac3d7135d 0x173431346a58d0e 0x16b446584568d8f) (w 0x1b9621f89a08da3 0x11062c084410b09 0x126a376c8f302d5 0x12f408685bd117a))) (q (q (w 0xe6449f46f38696 0x9c0aa46f58746 0x159a387c11b02f2 0x12f44e3484b8d0e) (w 0x1b3e20886ce917b 0x292465c0510809 0xb3e0aa8159059e 0x1a02489c58713b1)) (q (w 0x10442c1491f8b9e 0x146c0e085169323 0x26be2f981689343 0x1a924f8c55313e1) (w 0x104422b46a58aa6 0x1341d284069403 0x1ab646b86ac943f 0x23c624c88f108ad))))) (q (q (q (q (w 0x1b42510c0a908b5 0x14d42db46d18172 0x288e46b84970aea 0x153c512c2410ac5) (w 0x28a605c8456944f 0x14942938235117d 0x159c2b585b91112 0x21da515c6c90dee)) (q (w 0xc0c3684877851a 0x1ade32886b68da3 0x129a516c12b0951 0x154c3834a2f806e) (w 0x15742ad88be9463 0x28d62a985669467 0x28de1e781030951 0x126251cc41108cd))) (q (q (w 0x108a51dc107097a 0x1e940df43898712 0x108e3828422947b 0x1452382c00d074d) (w 0x290628d8a3f8382 0x1db2521c0c908cd 0x101426d8a4302c2 0x19dc45584110936)) (q (w 0x27b4438869511de 0xf3c24b4a4587ae 0x107427584110a8e 0x100c3308704948f) (w 0x292624085fd080a 0x1eac525c58913ed 0x16aa526c55100d2 0x293e293856d03da)))) (q (q (q (w 0x15dc2d5851d09c9 0x293c0d882b50572 0x15742ad86510d4e 0x120423d85b70b76) (w 0x249c41588d71222 0x1c244f6870b0df6 0xbf41714a518b12 0x26d40d8808d0126)) (q (w 0x15741d281e7039e 0x159c2b686b10a16 0x180c353851d09d2 0x12642fe86510f4e) (w 0x120423d83d1148e 0x18cc35788ef1222 0x27b438586fb1362 0x104452685bf0e12))) (q (q (w 0x12d452887ab083a 0x1ea43d1879d0f0a 0x29362a985b6948f 0x235c25a858914a2) (w 0x1e743c287ad13da 0x67c39b4a538f46 0x118a52ac4850ea6 0x13842bb4a578866)) (q (w 0x296e272857694b3 0x1e9c27583a90a25 0x1ea42b3851b0a3a 0x29763858a451222) (w 0x6c42c982fd0b55 0x142c2b681e7039e 0x1e9c358851d074a 0x20ac35787850f46)))))) (q (q (q (q (q (w 0x180c38589110e12 0x17f432884e109d6 0x15442ae855b12da 0x29143d48a4714ba) (w 0x1204236879d0f46 0x294c3d5891508f6 0x1ac63d684850e6e 0x1c1620287050805)) (q (w 0x151a358c6b10df5 0x12d43584a4589d6 0x291e1f384028d63 0x294e20380090b9d) (w 0x115422c80910849 0x297e08f84a894bb 0x48c530c3e10951 0x10741d7838a94c7))) (q (q (w 0x115452e84110cfa 0x10763d5879d0f46 0x5e452ec0330951 0x15ac11a85b894cb) (w 0xacc0d8855d14cf 0x194435384e50aee 0x26ac52785a90a4a 0x1c2441589270b12)) (q (w 0x1c2c48889ed11ae 0x29ae2d885a894d3 0xe5c4184a6d8ace 0x14cc53487ab083a) (w 0x231c3c2879d0f46 0xd4220ec7a70e12 0x16e451582b9046a 0x84a515c5891356)))) (q (q (q (w 0x8bc0d88a6f9112 0x15ac51584e70a76 0x1e8c20e87a90aa6 0x1af442187850f3a) (w 0x1c2c48889ed11ae 0x1834322851d0d4e 0x149c292864b0ca2 0x130c25f8a6d0a36)) (q (w 0x20ac3ce87a3098e 0x245438589110e12 0x107635887ad0f3e 0x15dc2ba80970841) (w 0x29c635384e494db 0x6fa539c1230951 0xf642014a7586b6 0x29e621689b894ef))) (q (q (w 0x28ac2b54a7b895e 0x29a432585530c8a 0x16242d4883b0a4a 0x130c25f8a7b0f56) (w 0x1e143ce87a3098e 0x107435887a10f5a 0x235c384882b1086 0x28ae385891113da)) (q (w 0x2924534c3cf14e5 0x11ec228879d0f46 0x298c3d44a49895e 0x1e842578a4909c6) (w 0x29b426387530986 0x1c2443889270cee 0x130c2c486250cf6 0x1204228879d0f46))))) (q (q (q (q (w 0xe5c234467b88f6 0xf9c29c4a498a12 0x19ec20e43eb87d6 0x1eac3d68a2b0d62) (w 0x1e84257841d14f2 0x174435c441d8d62 0x1ae620e86fa8cf7 0x2942515c89f0b75)) (q (w 0x1e143ce87a30a66 0x29463d5841d0f5a 0x1ea4526c5891499 0x235c3d687ab14a2) (w 0x25da528c41d13da 0xf3c3a98a6d8246 0xe5c3b684030306 0x294421684631486))) (q (q (w 0x21c433b88ab09b6 0x1e8448a846d083a 0x1ae424287370d62 0x241407e441d8f5a) (w 0x1ae61e784048d63 0x161c2c04a518096 0x14641de851494f3 0x228e45184d894f7)) (q (w 0x28362cf88871419 0xaaa168c2d10b3d 0xcfc19e8a7d8586 0x2a06458816894ff) (w 0x8a4541c1210679 0x2a1e4fa85ba950b 0x129c2c181031189 0x2a2e17c88489513)))) (q (q (q (w 0x2a361aa82210679 0x295a547c55b0acd 0x28e2548c38f0752 0x10442bc4a398152) (w 0xf3c2544a93851a 0x2a5e2728574952b 0x29e254cc2a705e1 0x131c26d4a7989c2)) (q (w 0x2a76261865c9537 0x129c0bb84111441 0x132c26483949443 0x153c1fe8a24953f) (w 0x199c3124a258a8e 0x1adc2954a7794ee 0x47c0c98a648d6f 0xd2c4fe84da8327))) (q (q (w 0x110c16749fd898e 0x29960258178859f 0xab2550c1dd0a29 0xbde17b82f50582) (w 0x29462548a5102f1 0x2a8e234804b1435 0x11bc26b4aa582fa 0xfdc40f4aa7897e)) (q (w 0xaac19c481f888a 0x61405a89c09553 0x172430582129557 0x1c244938574955b) (w 0x2ac628d8512955f 0x126a559c01d01fd 0x25d255ac4d9116e 0x40c0bb49758836))))))) (q (q (q (q (q (q (w 0x2ae62a98a04956f 0xe5255dc8ab0d85 0x194c2744abd87ee 0x2afe02280808ca7) (w 0x1262560c2a71411 0x18242e44ac382ce 0x1422563c4e9158b 0x17d430f4ac989c6)) (q (w 0x28a623a8a289597 0x15aa566c18d09b5 0x2a7c2544acf89a2 0x163c148857695a3) (w 0x2b562c485ba95a7 0x142a56bc3c30d19 0x5b2291c523038e 0xfcc4be4ad98186))) (q (q (w 0x2b7601b817895b7 0x1d4a56fc2c30551 0xfcc4c14ae1832a 0x159c26884dc9307) (w 0x2b9623984dc95c7 0x1a32573c43d0865 0x1372574c513078e 0x5406d46eb8dd6)) (q (w 0x2bb6268856c95d7 0x106c22b4aef89ba 0x2bce20d845495e3 0x1b4257ac51d0ad9) (w 0x54a57bc5890836 0xa341784af986b6 0x27fe26389fe95f7 0x137257eca030ad9)))) (q (q (q (w 0x131c5154acf959e 0x131c0c68a2a95ff 0x1bfc488856a9603 0x106416c829a9607) (w 0x188c27285750aee 0x28cc2e885c90d52 0xb66270850a8537 0x14ea20cc9110ad9)) (q (w 0x2a4c19d46238426 0x28ca549c125094e 0xa6a582c5930b22 0xd341a585270a4a) (w 0x16b42d4883b069e 0x16242dd8a4d0b6e 0x1a6446b8697125a 0x296a14dc69b1056))) (q (q (w 0x189451986090566 0x12fc26185250aa6 0x16b42d4883b0b72 0x1a5c49685890b76) (w 0x1a6c415869911ae 0x149c18385ae94b7 0x2c26292856c960f 0x136a585c10d0931)) (q (w 0x1c063808b0d9156 0x158a587c4eb0d19 0x1ef2588c59f0372 0x2c4e2a885530a96) (w 0x124c25784a70f69 0x101422b84d70822 0x1b4c47488c91156 0x9dc589856b0d92))))) (q (q (q (q (w 0xc4249c45111a6 0x5dc05488a70066 0x644025802f114a 0x10141e78b12962b) (w 0x2c5e48888ad0ad6 0x2c5639c8b150ea9 0x1ef258cc5830f7d 0xdd40bb4b1b844a)) (q (w 0x1c6c249833d0152 0x16c0198031005e 0x229a249c04b114e 0x124e24987af06c6) (w 0x1a5c26388791629 0x114446988430df6 0x29443da4b158926 0x1bec45684af096a))) (q (q (w 0x1144469802f0e16 0x2c5438d819b0926 0x294626386fa8927 0x1ce258ac2b90361) (w 0x2c760cc87c1090a 0x1ce258fc8a50e71 0x2c7458f4b218192 0x2c7a58ec7c1090a)) (q (w 0x2c74567887902fe 0x9dc5898b170d3a 0xcc018802f0e36 0x124e249804b00b6) (w 0xcfa58bc18d0ea9 0x124c4534b1d844a 0x229e24287c08927 0x1ed258fc48513e5)))) (q (q (q (w 0x1e62591c755023e 0x2c963d78363134a 0x27d41a58b130b79 0x234c2428b20964f) (w 0x12dc5934b218f82 0x1ed408d8755006e 0xd459287af0252 0x153a592c493024e)) (q (w 0x12d437d4b2789d6 0x2c96592871a9653 0x16f2595c34b0b79 0xf5c24d4b2d898e) (w 0x154c58d8b12965f 0x131c25a8b229637 0x14942938a329647 0xadc2b988809663))) (q (q (w 0xcbc09e85bb012e 0xf5c3de42b78696 0x82415b87af044a 0x9e413d879904d6) (w 0x124c3db827104ee 0x235c35185d90bd2 0x1ed424c849b0d32 0x1a5c45a81030252)) (q (w 0xade5918b2509b6 0xd343df84151661 0x2c143dd85bb148a 0x15b42a885250a3a) (w 0x1edc3c387b10ad6 0x15b429389790f7a 0x1a7448887c1056e 0x126c1e7869911ae)))))) (q (q (q (q (q (w 0x40c09487b50932 0x2c8c26d8697116a 0xadc08d8754856f 0xadc08d8b16856f) (w 0x162458c42b7964a 0xe7c3dd432f8b0e 0xe5c04d8b0f0b9a 0xebc00c83b701b6)) (q (w 0x1efc59887bd0362 0x164c2a9855d160a 0x2c042de85910b12 0x1edc3c387b10f72) (w 0x26cc34c88d70d36 0x131c26f86a30bca 0x66439c81950eaa 0x1f040cd871b0152))) (q (q (w 0x5e40bf817d1642 0x25e220ac493056e 0x88c3de879904ee 0x10522b9c33d0452) (w 0xdd42b987af0696 0x1c6c26f869d1222 0x6543aa84c70336 0x5e40bf817d1642)) (q (w 0x173a15bc493056e 0x4ac2564415821e 0xcf4161833e8927 0x22063dc81be8ae7) (w 0x27524d9c1250679 0x13845584b17896e 0x111c21e857e9563 0x269a590c4eb1633)))) (q (q (q (w 0x75c28a4b238ae2 0x2cce15b876e964b 0x125a59ac3d70a7d 0xce245bc4d9116e) (w 0xedc34d4b37854a 0x6600c818f09ba 0x20c04381ff137d 0xd741ad8880876f)) (q (w 0x8141e589d0937f 0x13ac51349d18116 0x16842db4a27948a 0x1b3e36789bc9673) (w 0x220259dc1d704cd 0x296a59ec35506a6 0xa3419c8341149e 0x13ac3df85890aee))) (q (q (w 0x1edc3c387b109c2 0x1a6c4158697125a 0x1dba59fc8ab0da6 0x274c3da812b1196) (w 0x22d447483cf0206 0x1ed409287549197 0x1a5c26d84b5098e 0x43432a48cb9196)) (q (w 0xc5418b88809683 0x2d16083816a9687 0x25ca5a3c18d0e9d 0x2d261a586550c7a) (w 0x15da5a5c89f12e5 0x15442b54b4d852e 0x25e4108886c969f 0x2d46177833e90db))))) (q (q (q (q (w 0x2af25a9cae708d1 0x2af625684a9087e 0x16142bf82c70551 0x2d5e2ac85b896ab) (w 0x11ac23383bb0759 0x2d6e216858496b3 0x10b42bf82c70b09 0xb1c1548584858f)) (q (w 0x88c53f4b5d885a 0x257e242895e96bf 0x7725b0c1db05e9 0x2d8e289851903f6) (w 0x158a5b2c3790101 0xea41ca4b6787fa 0x7dc15682f296d3 0xbde17b81df036a))) (q (q (w 0x137e4bc84d109bd 0x152a5b5c2770e39 0xc0c4af4b6d8aa2 0x2dbe36c857892bf) (w 0xb825b8c61b04ad 0xdd419e4b73852e 0xe1c27a894096eb 0xf1c1de84689283)) (q (w 0x2dde0e584e4877b 0x248e29f89230af5 0xf6c25483fd0a99 0x1536123856287b7) (w 0x11a25bcc5890b55 0xef42974b7b8752 0x10c421f84a8877b 0x12bc254452f8d42)))) (q (q (q (w 0x24f649e85b896fb 0x95a5bfc43f0861 0xd141944b818382 0x26025c1c361051e) (w 0x92c0df49818382 0x2e1e2a985b8970b 0x74a5c4c2c30559 0x4f25c5c5c50c06)) (q (w 0x15da09ec10b0136 0xfd42a74b8d89c6 0x16438a4b8f8a92 0xe842034b9180a6) (w 0xdac1b3876e9727 0x2e5e02c890c972b 0x22a5ccc0c308ad 0x153419e4b9b808e))) (q (q (w 0x16fa2a6cb8f0a92 0x268c24d46db8db6 0x17343074b9d896e 0xa143964b9f8426) (w 0x2e8e40381be9743 0x2e96141827f037d 0xcfa5d3c7cb037d 0xd843da4ba98256)) (q (w 0x22cc3b74bab8f8e 0x23b61b388ec9167 0x9aa5d6c47313a9 0x106c4ea4baf805e) (w 0xda41b287ae9763 0x23565ca88d49767 0xcf25dac12702ed 0x2ee60938bb78446))))))))) (q (q (q (q (q (q (q (q (w 0x87c5ddc1270679 0x2eba51ecbb9147a 0x23b45d388d90436 0xadc1b38361147a) (w 0x2ee65d988b2947b 0x8645decbaf0679 0x2f063bd81bf177f 0x2f041b48bbf1685)) (q (w 0xdec51e88d51772 0xc5418b837906de 0x10fc2194a3d8622 0x1dec0df4bbf893e) (w 0x25e442f84049787 0x251c2d5485f87ae 0x1e044818945128f 0x2f163c1828d054e))) (q (q (w 0x1e0249ec93d0b55 0x24f42c389450b02 0x154c5e283390682 0x2f163c1851d0efe) (w 0x24f2355c3a10d55 0x221a49ec5530a3a 0x2b52443c5810882 0x16b25e3c5770dae)) (q (w 0xf5c38148a99152 0x2f2e53d83aa9793 0xce25e6c4eb0a29 0x7dc13342c98592) (w 0x208c2854bcf83fa 0x2eb620d8bac97a3 0x2f225e9c43f085d 0x90c19e4bd5896e)))) (q (q (q (w 0xb0416442438432 0x2f5e13b8ace8593 0x2f663a9818b0e6d 0x2f6e39d818b0ead) (w 0x2f763b484850e61 0x2f7e3fd84850e81 0x2f8606681db16b1 0x2266066802f1131)) (q (w 0x2264066837b02ed 0x2f8e24287d29133 0x1e9c5f2c18f106d 0x2f9e3d687370e32) (w 0x1f4c3e68be50e39 0xd844404be98e76 0xd8415b4beb974e 0x2dc06e4bed9132))) (q (q (w 0x291431187ce97df 0xd4401e83ef079e 0xf9426185630b7a 0x1834304865109ce) (w 0x17dc2e481b10c8e 0x2cc456782790bf2 0x16242c885250fa2 0x250c2d78b070b26)) (q (w 0x1a6c48d88d71056 0x1f3434b869d0d32 0xbe4242883710f2 0x1e243e487c31242) (w 0xd9c3e98a3d0e76 0x188e44c8bed0f5e 0x1744323c6a909cd 0x2fce1eb840297e3))))) (q (q (q (q (w 0x28f439d818f0c45 0x17c4bd462397da 0x188c38e819b050a 0x22645f687af11da) (w 0x246c49689228c47 0x14fc35f857a9133 0x12a425383cf0822 0x226434b84db095e)) (q (w 0x16244ab46bf89c6 0x23b6095833c9133 0x248e3d083670f69 0x2fb625a84c70eb9) (w 0x1cb25fac5891025 0x16243fc4bf78b12 0x5e4018833c97f3 0xdbc5fec12717f7))) (q (q (w 0x2bda311c62306f6 0xd9c3cf4af788f2 0xd9c15b4bff8f66 0x300e1d089c09803) (w 0x11d441ac83515e1 0x301e27187ba980b 0x228a604c03114fd 0x12bc208818d122a)) (q (w 0x16c25486a10e32 0x2a41ab87530066 0x114446a817702f2 0x303601989769817) (w 0x302646a81791812 0x30245ff8c011815 0x190a604c8d517fa 0x1ea434c854b11ae)))) (q (q (q (w 0x1c640c68bc909b6 0xcc02d84b50ea6 0x5e41b3804b0062 0x23541a08357056e) (w 0x23545fe8c091246 0x1c641b3871a9813 0x23540938c089817 0x303e1e889c49813)) (q (w 0x15243dd847b167d 0x14745988551044a 0x25e42b6856b0f7a 0xac426d869d1222) (w 0x30461118266967f 0x1dfc41182d912b9 0x1ddc26d8bc90d2e 0x2d7c38a8977031a))) (q (q (w 0x2ebc025805d0066 0x131c06a822304d6 0xb663c1877d0a3a 0xb6407f80a701ed) (w 0x30440e081d703f2 0xdfc1aa83531786 0xb6651e874f1812 0x1524275829b0f01)) (q (w 0x15443be847b10ea 0x15ac28e8b310efe 0x1a74488856d12f2 0x1e0c263818d09b6) (w 0x9fc38a8bc30562 0xb641388283050a 0x1dcc3bc874f0e66 0x3024126831b0ed6)))))) (q (q (q (q (q (w 0x9fc59f888085b3 0x1e1c3d882710506 0xcc5894b3f8f6e 0x1bfc48885669627) (w 0x1eec28e8b130b7a 0x1f04112826b1676 0xdfc59e83411812 0x1c0638089729627)) (q (w 0xdfc1a08b130f7a 0x1f040c184c7167e 0xda43aa8739147a 0x5e216ccc0905b2) (w 0x1846044b13824e 0x2f5259fcb13167b 0x2cf416c4bc9831a 0x2cf458982d8967b))) (q (q (w 0x1ccc08e88d885b3 0xb64604873906d2 0x2cf61d0870c9627 0x2f565e183691101) (w 0xd5c1bf82611505 0x2c4c51e82d91812 0x304609082d884c3 0xa0c5ea82a516be)) (q (w 0x28f41ab837f04fe 0x2c4e16c8b131812 0xd5c5898c110675 0x4740bc4b1385b2) (w 0x98616c82611626 0x264216cc0d302ed 0xf5c49549918b0e 0x2c4e0c58bac9257)))) (q (q (q (w 0x2eb63bf855111c9 0x89447288cb0679 0x2b3c2a885530f7a 0x1f0438d8185090a) (w 0x30241bf8271050a 0xde4465c36904c2 0x27543da4c1186a6 0x22a41978411093e)) (q (w 0x1372197c103095e 0x138429d86c31156 0x2a4c3da49d58412 0x131c25a892d0eaa) (w 0x16242d688a90dce 0xcbc4ea85810f7e 0x61424287bd0aa6 0x304419d8baf044a))) (q (q (w 0xbe416082cd0f82 0x98460483531196 0x88c5e7432f86d2 0x302406b83191197) (w 0x9aa4eac32f04c2 0x1ef411288e50066 0x235c2de89730aa2 0x121426384d90d32)) (q (w 0xd5c3e08755030a 0x30244ea837f0682 0x2f524eac36904c2 0xcbc4ea827f0506) (w 0x2b3a197cb3f1812 0x119a4eac485031e 0x2c1c5824c11819e 0x24444158b090b5a))))) (q (q (q (q (w 0x275443c869d0d36 0x1c543c18303090a 0x9846048271050a 0x1de43b9876b0ede) (w 0x2372609cb3f065e 0x30561a9837f0582 0x305e111805d04d5 0xd041bf88cb1781)) (q (w 0x6c432884c30b7a 0x149459889d504f2 0x2c1c2d785910b26 0x1a6c46b882b0b5a) (w 0x305c38a88790d32 0x1e0c1818485182a 0x1dac3b782611812 0x2cfc19787790ee6))) (q (q (w 0x2eb42b542619826 0xf0c20548cb92f2 0x6e45e04b3f87f2 0x2eb612382450366) (w 0x1036206838d081d 0x103e4de8abb09b5 0x7dc5e7803104d9 0x14742b44abb83fa)) (q (w 0x21c433b8404979f 0x14ea609c3d71813 0x1dda60ac9ed0d7a 0x4942534c1987ae) (w 0x212e2a9884a9837 0x1dda60ec2110a75 0xeec4184c1f896a 0x56c3a743c7878e)))) (q (q (q (w 0x158c3798249048e 0x80c17a46f38aa2 0x308e1f0842e9843 0x284a612c8af04b5) (w 0x1dec1c783a91846 0xa9c5504c2389d6 0x14c43798771175a 0x110437285491786)) (q (w 0x13ac3bd8b8f072a 0x1bcc0d985628de7 0x10a42bf8599089e 0xf843bb80370756) (w 0x15245c78c23072a 0x13ac3bd83cf0072 0x16661c88a26889f 0xa8c379c88705e5))) (q (q (w 0x308e0da85311542 0xaa40ec8c210a29 0x308c2cf8bc30b02 0xeac2cc8a1308c2) (w 0x9043bd82270452 0x13ac227854f148a 0x2e4413880848b33 0x23dc30b825d04ae)) (q (w 0x89c114802b0eda 0x113c2a7820912ba 0x29ec0e083bf0772 0x1b42227c4eb0b32) (w 0xe34513459988f2 0x14640fd80390a62 0x1b46227883109d6 0x167a513c4730b51))))))) (q (q (q (q (q (q (w 0xaa2610c5810882 0x2eb60dc81db175a 0x1c545c882771249 0x146c47b895d010a) (w 0x113c28c81c11062 0x13ac36885490aa2 0xa9c5b149258eda 0x167c2c08bad124a)) (q (w 0x14c41c783c30796 0x113c418851903f6 0x158c12482450372 0x13ac3688549171e) (w 0x138c42b870a8787 0x1b4651e80fa889f 0xd8418d82b71771 0x11cc23a874c90af))) (q (q (w 0x2eb6242873e924b 0x1fba611c3a10a19 0x2c2a492c925175a 0x268e3b484b71346) (w 0x16e2585c6c90acd 0x215428546d78dae 0x1ab42854c278dba 0x30a623a87488d5b)) (q (w 0x220a615c4750e95 0xc41334c2d80c2 0x30c615682f0985f 0x1e0a619c3ad08d1) (w 0x30de3998c35890a 0xd40bd837d175d 0x24940668c2d00c2 0x30b642b8365186e)))) (q (q (q (w 0x30b439b84850f59 0x31c4d64c2d86c6 0x1e6461dc1991873 0x664030817a987b) (w 0x30b461e82b7018e 0x1d3a61ec36306c2 0x2a6e0bf819f1536 0x2f0c5d2835d06fd)) (q (w 0x1b4422182c5120a 0x143435988ab1536 0x7540ed877d0a3a 0x11a417a83970382) (w 0x1dd4065846705e6 0x23dc3bd878308e6 0x30b451e8c3d1166 0x1ace18d846d06ca))) (q (q (w 0x22ce1ae835b1785 0x9b2449c2271125 0xc843bf4c2d985e 0x2e4443f8259080a) (w 0x1e02190c8f70eda 0x7ec1364c2f8786 0x49c4414c3d8402 0x3106093817c987f)) (q (w 0x310e22c83a111f5 0x13f427681d7037d 0x12bc2538bec988b 0xe041cc86b6988f) (w 0xefc01146b789ee 0x312e23480ff1893 0x313614382891101 0x5b2627c0a10201))))) (q (q (q (q (w 0xcbc5d94c5180b2 0x2d0e1888b42865f 0x2ee25d6c4731759 0x13f432b4bb380c2) (w 0x25060d689408caf 0x108a509c9091425 0x11d45554423870a 0x257e0c7895e9557)) (q (w 0x1ada5cfc1a9173d 0x13e451946b78742 0x2cc627b8b309467 0x21ea582c4f91609) (w 0xda456c487b86ca 0x263e0cd898e95b3 0x2a6a00cc4830031 0xd4c2cf4a9b8332))) (q (q (w 0x315620d8b1698a7 0x315e02683a3080d 0x22fa62cc4af094d 0x4e426084c50476) (w 0x426084809b0276 0x4e6359810d1761 0x73a09dc4e30a15 0xd2c4ff40138026)) (q (w 0xc2c0df4bb18d66 0x7041364c5b861e 0x4a40be4c5d8096 0x13f4280896c98bf) (w 0x318e46b897298c3 0x2eba09cc4b70271 0x29ec2984c65806a 0x22ac43c4c678a2a)))) (q (q (q (w 0x146c1cb88f898d3 0x31b634b887898d7 0x1fba35cc6b90a8d 0x18d41844b3d967a) (w 0x8741254c6f8bea 0x154c45980450efe 0x137438a818b0e9e 0x1acc2b3855110f2)) (q (w 0x1bc445586ef1222 0x76c3be87830a3a 0xc2c5e18a3d0e66 0xd9442b8c2d03aa) (w 0x1e0c28e86b30b5e 0x215c61681db0efa 0x131c26b4c7186ca 0x31c41bf88b30e9e))) (q (q (w 0x1acc2d786f11156 0x1df43c1851d03aa 0xd9442b8c2d03b6 0x7b415d8ac498e3) (w 0x142c2b685bb09d2 0x1574411891111ae 0x1a7434c829b0aa6 0x131c26b8a050d2e)) (q (w 0xdfc1a088b30e9e 0x1df428e8c7105f2 0x1dcc3b587790f06 0x7540e086b306ca) (w 0x31c642b8c2d03b6 0x20ec52d82bb158d 0x205252dc69b1056 0x207452d8c739126)))))) (q (q (q (q (q (w 0x704359850b1036 0x1a5c4118341185a 0x31d4449880c98eb 0x215c61681db0aa6) (w 0x8dc0f684f90aa2 0x24441bf856d0ace 0x254c3b14c758d3a 0x31ca4a9c51d0b46)) (q (w 0x131c4b985bd0aa2 0x31d44a98c738ed2 0xdfc1a08c2d03b6 0x254e34c88d710ae) (w 0x1e443b18a331659 0x14742c885930fb6 0x16bc2d685270a4a 0x235c415895318e6))) (q (q (w 0x76c35986990d36 0x215c1bf8341185a 0x2cb609488d892a7 0x1acc4a984d717da) (w 0x46c0bc495398e2 0x25ea63ac06118e7 0x31d44a9497b80c2 0xbb44d6495398e2)) (q (w 0x31c442b8c2d12a6 0xd2c2c48b0085db 0x254e394880f0d66 0x173432e83ed0211) (w 0xfb627d87ed0b16 0x18421981291105 0x3345ac8469087a 0x287c1f6458b83b6)))) (q (q (q (w 0x9f4184858b0736 0x17442fa861f0c6a 0x8dc0f682bb0362 0x15b42b385af072e) (w 0x20ac47e881b103a 0x17a447488231222 0x1a5c34e869b09f6 0xd8c26e86eb0d46)) (q (w 0x215c0e083610d66 0x319444143ed8a3a 0x76c3f480610b17 0x1fea638c857185a) (w 0x4a463bc4111346 0x1840668b591106 0x76c63883ed0fde 0x6540bf8857185a))) (q (q (w 0x317c3fd43ed85da 0x18460181390152 0x76c3598811102e 0xe8447e413990ae) (w 0x254c34b882318bf 0x76c0e086b309ba 0x5fc1f6813910ae 0x4e6176819b185a)) (q (w 0xd2c5808b051761 0xfb63c887db0d66 0xfb429283990031 0x317c3a38729160e) (w 0x1a5c34d88231056 0x5fc0e086b309ba 0x76c17681990336 0x27f21f6c857185a))))) (q (q (q (q (w 0x1a9c28784e90a6a 0x2bc34b85cd1046 0x300c26e800913be 0x20443a68b3d0742) (w 0x11441f687970fc2 0x30b40ed81c10d66 0xbb40cc817f10ae 0x31da057c1390ae2)) (q (w 0x1fbc0668b59085a 0x162c42b43ed90ae 0x14d4202458b80c2 0x1aa408484e900ce) (w 0xe6c11b85d11282 0x287c47e850b0ada 0x17a447488231222 0x1a5c34e8307060a))) (q (q (w 0x137457188370d46 0x1f543f2873f0e42 0x704359858b0f16 0xfb428e85710332) (w 0x5fc0ca819b0272 0x215c61681db05da 0x2c12033c0af18e2 0x1a5c41188fd0736)) (q (w 0x13743758ae3060e 0x1cc43b1851d106e 0x19c3b487590ea2 0x70435981950332) (w 0x5fc42b8c2d03b6 0x7b4582406785da 0x23f42b685af0736 0x1a6c41189111056)))) (q (q (q (w 0x1bac57186970d3a 0x5fc0e086b309ba 0x1e0c28e876b0ee6 0x215c61681db0efa) (w 0x19e1b2806705da 0x157434b8a5b17a1 0x131c5d884d90aa6 0x2be28e86b30696)) (q (w 0x4262b3839d1609 0x1e8209cc6b309ad 0x131c25a87530326 0x31c0bb4193895e) (w 0x1e845f38195023e 0x131c25a81930ea6 0x16bc37888ab0272 0x215c35985050a3a))) (q (q (w 0x19c3d6831b11ee 0x29744ee419386c6 0x1d4c3d08195023e 0xbb625784c7096a) (w 0x1d4c174819506fd 0xd041a585150b02 0x2c143d585bd09d6 0x149c29285870b12)) (q (w 0x20ac2d785ad0a36 0x4e434c869b11ae 0x1eb43ce87850d66 0x23dc17681930f4e) (w 0xd8c42b80670636 0x14ec5838bf0873b 0x1a5c34d891b1056 0x28f439b84d707db)))))))) (q (q (q (q (q (q (q (w 0xd0418f834906fe 0x1acc52689731112 0x154c3d687a30f0a 0x19c47b819506c6) (w 0xbb43598a170636 0xd8c033831b11ee 0x5fc61c8bd8863f 0x154c18f87531762)) (q (w 0xc6c47b839d0f52 0x215c03383630326 0x384035813e8327 0xe7c30181ce80d7) (w 0x2bc2fa8019027f 0xc1457f855d160a 0x1c641a58bb1060e 0x6640cd87530e6e))) (q (q (w 0xd84359817f032a 0x64c3ce87a30f0a 0x1eb428e831b11ee 0x142a057c36300ce) (w 0x296c2fa88eb027e 0x1e141b086b3160a 0x1eb428e879d0f46 0xaec34b88230aba)) (q (w 0x4e434c88d70b76 0x2bc1bf83410aa6 0x23dc17c82ed0f4e 0x64c1b180670636) (w 0x142c5848652827f 0x164409f81e903da 0x244446b8ad50b76 0x1a5c34e86991046)))) (q (q (q (w 0x1e8c2ad85530272 0xc6c47b82ed0f3a 0xdfc1a087ad0a3a 0x19c1b187a7015e) (w 0x1474502819305f2 0xbb43d686b30f4e 0xd8c033831b11ee 0xc241cb8018815f)) (q (w 0x187c31a8b0f04fa 0x2c142fa87ab075e 0x16a40f682bb0b12 0x154c2ae87a90ada) (w 0x1e143d28361140a 0x24443d6879d0f46 0x135c34d882b0d3a 0x23dc0c982ed015e))) (q (q (w 0x1acc03383630636 0xd2c570837e8033 0x642d185bb0682 0xbb426b869911ae) (w 0x23dc3d6819305f2 0x1acc1b1831b00ce 0x15dc42887aa8033 0xae42e4860909ca)) (q (w 0x15742dd87a9063a 0xd8c3d1878512f2 0x9c42b585510a0a 0x13403740678032) (w 0x168c0334015802a 0x1a6446b8697125a 0x1acc26b869d1222 0x2c142d640678a4e))))) (q (q (q (q (w 0x1e14293852500ce 0x1a6c41583630f3a 0x135c34e89110ad6 0x19e00c82710d66) (w 0x1eb2037c67b0a55 0x23dc176836300ce 0x15b2033c3630636 0x19c00c80af84e2)) (q (w 0x23dc35982ed1406 0x2bf2033c3630636 0xbb400c82710d66 0x1eb428e831b11ee) (w 0x19e1b180670f4e 0x23fa09cc4b71569 0x9c417a81c103b6 0xa0c13f8bc30616))) (q (q (w 0x215c1b2801900ce 0x1acc25a84d6827f 0xe8447c877c8327 0x2a409f41cf872e) (w 0x15b428d81cf08b2 0x1a5c34e88c91222 0x215c35983650326 0xc76033801904e2)) (q (w 0x2d843be83a1027d 0xa0c13f8bc30616 0x215c1b2801900ce 0xc7e0918156827f) (w 0x1d3c39988b30142 0x5fc0c6818f095e 0x1c5435989c10cde 0xa0c13f8bc3050a)))) (q (q (q (w 0x2a41b2801900ce 0x1e044a2857686c3 0x1b2414682a3125a 0x14642b682f109c2) (w 0x73c3be851b03b6 0x4fc1b083970742 0xc2c138831d0eee 0x19c141827f1786)) (q (w 0x4fe42b83650032 0x1df40e7c51d0f05 0x24442b6851b11f2 0x32c39988790d3a) (w 0xa1438a82710d66 0x215c1b2801900ce 0x20cc09183da863b 0x1ccc3bb874f0da2))) (q (q (w 0x64c481817f031a 0x22ac28584dd10f2 0x15b436486d31046 0x70412f84ef039e) (w 0xbd43be82a3058a 0x9c43598b6105e6 0xc2c14287150ef6 0x19c141827f1786)) (q (w 0x64e42b83650032 0xbc44c582a309e1 0x14743be81db0a2a 0x12c2b6851b0f06) (w 0x63c34e870d1222 0xc74399839710f2 0x4fc3ba81930196 0xa1438a82710d66)))))) (q (q (q (q (q (w 0xa0c13f8bc30616 0x215c1b2801900ce 0x64e4cb850a827f 0xc762a48b8f0ac5) (w 0xd86407851d102d 0xc2c1b1c80b037d 0x14620fec1fd04fe 0x7f442b43659796)) (q (w 0x12b20fec0670032 0x5e21cec4f10afa 0x184094839f86fa 0xf6e00c813f00ce) (w 0x137c5678b6d1029 0xd401b818f17da 0x9c435981790236 0xa14397806107b6))) (q (q (w 0x31c3a680670032 0x1ada29ac13f10ae 0x244406e856d03e2 0x1a8c34e83e90bca) (w 0x2704567810d173a 0x268c3b4841310f2 0x1fbc29a817f032a 0x202439787fb0e9a)) (q (w 0x31c06687970fc2 0x9c442b86b30152 0x19c00c8285027e 0x2f843f7453587b6) (w 0x6544d184110836 0xf6c3fd82f502fe 0x6fc1518817027e 0x19c141827f1016)))) (q (q (q (w 0x215c29a82f30032 0x19c030817b03fa 0x5ea0fec535027e 0xde41be82f504c6) (w 0x4fc033801910ae 0xe842ff86c887b7 0x14d635983db0152 0x14d439488790e8d)) (q (w 0x76c142813f018e 0x22ac42b80670032 0x14d635983db0da6 0x104c2a583e10fe9) (w 0x15444bc8b31101a 0xac428e87910fb6 0x115c4648c6c8827 0x1d1c3ff8ba50826))) (q (q (w 0x15b42b5851d0e52 0x7f413886b30a6a 0xa1409f80c70152 0x19c00c825f03b6) (w 0x1b4a209c3db10ae 0x1fa428e856d18d2 0x76c20987210e7e 0x31c0fe82710d66)) (q (w 0x4fc42b83db019a 0x7f600c8067050a 0xe7a1edc5890fd9 0x64030826f006a) (w 0x660fe813f00ce 0x22a2033c2251779 0xf2c012413f890a 0xd541a981be83fb))))) (q (q (q (q (w 0x104e1a988dc873f 0xbca183c307117d 0xa9c44345358196 0x30840ec84ec8b17) (w 0x17fe1538a990beb 0x22a2301c81f094d 0x16e231ac485098e 0x19be2a984e30d5a)) (q (w 0x19ee56081f51531 0x201a356c4fd18b5 0x6fc359c80b0b12 0x1f6e27e81be8da3) (w 0x1fea42bc2a1037d 0x15a2454c769097a 0x138c28e8577126e 0x23de1188aac91d7))) (q (q (w 0x19162fb864506a1 0x23fe3a783690ea9 0x67c0bf8c37159d 0x1b249bcbb904c2) (w 0x15ac36a85e100a2 0x68449b83690e36 0x15741a7823911fe 0x2ee4130817f046a)) (q (w 0xd4415882aa8473 0x306c324833b085a 0x1ecc3da8651024a 0x11f425784b50986) (w 0x21e426d84750906 0xd04130817f0032 0x1ba36ac7b70f62 0x15e452683af0b1e)))) (q (q (q (w 0x10442578a9f0d7e 0x25dc25684a90f7e 0x25e42b383cf04f6 0xa343de85530a7a) (w 0xcf419d8209044a 0x1e1c130817f024a 0x19121d7c7b90f6e 0x25e42db827b057a)) (q (w 0x1ef22c7c0190aa6 0x12d435fc58f150a 0xd0446a83af0f6a 0x24b448d87b70f0e) (w 0x235c34e89110d2e 0x67c39c86d50d32 0x23fc13081a10e36 0x1ef249bcbb90472))) (q (q (w 0x82411283cf0a7a 0x1ed4092833d0956 0xd0425784b50b6a 0x2d422b84110d7e) (w 0x235c49b87b308ea 0x1a64464891b1222 0x1ce436a86970d3a 0x1dbc3c387b70e36)) (q (w 0x68411c834111aa 0x2ee413088ff033e 0x1ddc1e7849a8d7f 0x9c408181251196) (w 0x1dfc1128067067a 0x22d448888d70b1e 0x136c34b869d0d32 0x8e41a0817f11aa))))))) (q (q (q (q (q (q (w 0xda438a87790ed6 0x98447f81a10d7e 0x4945db458f9772 0xda42c784b50eee) (w 0x2ee446a88ff0d7e 0xda43da458f8682 0x131c2c746bf8eee 0x232e2c487c08dab)) (q (w 0x25143c049378f7e 0x24de49b836912a7 0x16aa4cbc0370679 0xf4c3de49a38a3a) (w 0x1eec0d888310ca2 0x147429389370b22 0x163c1a682390f82 0xe5c3db87870f62))) (q (q (w 0x146c34c88d70b6e 0xf3c58d85670766 0x1a7448888d5080a 0x136c34b88e9080e) (w 0x1b545dc826102fe 0x24de1b4871b00a2 0x15ac0f78acb04f9 0x19c3de49fd8ace)) (q (w 0x19414289fd0aa6 0xda43c387b7126e 0x8e41a08b9511aa 0x1a74488858f069a) (w 0x2ee4130817f09b6 0xa943c040658daa 0xa342708ba50aee 0x89419c854900ce)))) (q (q (q (w 0x15442a985b30efe 0x1a5c496834111aa 0x2ee4130817f09b6 0x16ce032877b0daa) (w 0x149420783d30ca1 0x2514273877f0b22 0x1aa40e780670f06 0x9c40f781b10ba2)) (q (w 0x16cc2b3856b0b6e 0x1943b9876b0ef2 0x1a7434c891111ae 0x9840bf88d509b6) (w 0xd3411c83411772 0x1ef2032c6d50b1e 0x224a0e7c77f06d2 0x23545dc826106e2))) (q (q (w 0xdc61be8bbc8473 0x154c0e782250472 0x2ee413088d50aa2 0x2ee41be82608473) (w 0x163e1ba8260881f 0x103c5dc88d5177a 0x9840bf8700881f 0x15fe216857e8b67)) (q (w 0x8940e780650b65 0x16ce46a8bb9081e 0x1bdc48d8a950a79 0x12ac05a8a008dab) (w 0x14f41d783cf0f66 0x232448d892d1222 0x2b3c34b869d04f2 0x1ce436a88a709ba))))) (q (q (q (q (w 0x6840cf81250e36 0x12d447f86bf06ae 0x5fc2d984af098e 0x73c104823904c2) (w 0x23545dc840f044a 0x2c42e743af8ede 0x12ae09284a88163 0x131c47f84b50d7e)) (q (w 0x2a6c13045b3895e 0x1b561d783691772 0x5fc380cc3709b9 0xebc1b48bb904c2) (w 0xf3c2d948a781ae 0x246c46b853d12e6 0x19445386970d32 0x8940e782090472))) (q (q (w 0x8e646a8bb9081e 0x23fc34c84c718c5 0x8e4399819f0daa 0x8940e783af06d2) (w 0x23541308065081e 0x17dc1b640659772 0x159c2b581ef04ee 0x215c20941cf8032)) (q (w 0x8e614482871786 0x73c38a81a306fe 0x25cc1a0834d069e 0x1a7434c891111ae) (w 0x643b8806505ae 0x28f43bc876b0ef6 0x1dec11c41cf8aa6 0x1dd406580fe8473)))) (q (q (q (w 0x1e0c5e18473003a 0x11b41bf835506a6 0x136c26b817f0472 0x1c5451e80190ee2) (w 0x73e03281cf159a 0x153c3ba89a708d1 0x2a343c1803708e6 0xdb600c877108da)) (q (w 0x215c18e81d909dd 0x11cc3c143af854e 0xdb41d7440f8eea 0x1dc4153877b0452) (w 0x1dfc03282ef0032 0xbd4065840e86db 0x73c51e806506da 0x14d4207436d8e66))) (q (q (w 0x1ccc51e806506da 0x106c2c1878086db 0xe4462943af8822 0x152c4788563075e) (w 0x4b401b8777122e 0x8a446e833f0206 0x14d43ba82f30152 0x73c3bf8a3d00ca)) (q (w 0x73e00c87710e66 0x135a1d7c3e10d41 0x1dac3b987830536 0x73c15387810ef2) (w 0xdb400c877100ca 0x29342ed8978839f 0xa9c138877f0f02 0x23741bf8a850f06)))))) (w 0x1dc40328357033e 0x215a1b6ca3d0032 0xd6619f833d06b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134342),(9,10847005300604660940839),(10,10035244966473973768199),(12,516155),(50,12215107647),(51,1058449279075877039),(52,8966185102140568354862),(53,3167086949730206889318536343312767618132377617),(55,2434149150677748454006948261855266),(83,119309092487317),(87,24697512040),(88,123615100178952994213257234),(108,2580542),(110,381132868086438622484051445136945460723729),(132,61146942267377577070206518464080052258),(156,3357703778866424946714),(157,13208386729564038815782),(158,703177750965524787600633831443),(159,4464634533975779704857),(177,279256166205571098),(196,2028404386284037923462673126932486),(201,108207863961089854363459622),(216,14905419600110310195234),(231,5829585493094566174744),(232,10847144907794660253702),(233,10847144912192706764806),(249,127243279689435022388150280),(254,128104380170377),(265,1342104577880981547),(266,1342130966160048171),(267,1342130966965354539),(284,6899906539616564551710),(289,842269349196808334),(304,102816552321087),(333,58654639770327890319726875726319992861),(334,11289920813158069854226),(335,11289920815357093109778),(347,12215115830),(351,127243722429311588778786836),(355,1094498968963571893),(356,102816753819818),(359,544757394026217246045731201164),(360,16443408573),(364,7896026206651471315096),(374,95668182687790),(379,8929260061856581927062),(387,164713282643592123120496281013406914592793),(398,129207784276138),(399,8117553784115428565140),(400,6775072594736872621056168506556446),(407,100066296061983),(408,94904034426425421198606367),(428,68915671624569631903293594),(432,133056342933609),(433,98967590600824),(434,127008761364646),(438,5829878276552529535006),(440,846779546028294305),(452,12470512451469747757074),(453,14794739153262386675778),(462,8634098664021563957402),(463,125357010673832),(467,12027736550504451858438),(471,129207314825403),(475,62871485144761566481203340),(478,128108541436054),(481,1094503917570736158),(483,1094503917571219657),(492,1486246157188956235),(493,1089988765688963158),(501,1630361895557636173),(502,32245729223884262799930292821476816203740468232217),(503,15680218901995577753612),(518,1712272),(521,12550840498),(522,123615100291544634567647238),(524,28522119216),(526,11677450286),(528,12470404365078758055954),(529,282280555275775397087943393298),(530,12470512453668838203410),(544,133605831123122),(551,4243233078742872473638),(562,972895731106103367),(585,986403780672577695),(597,990912328102273181),(615,14832844956),(616,3023201),(623,481935743569494048),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,15705358563),(631,16242229475),(632,16242262243),(657,13208413748962376736809),(661,13282196222757367775272),(663,8929210537655118815386),(664,15638003880),(666,968375087236792473),(672,25300926568),(678,1058470169796755610),(687,1040455773099458665),(688,15906717868),(689,15906472108),(697,102816485294234),(703,1099011914909573335),(709,1094498966815842487),(711,103916399673407),(715,13724918087124272185396),(716,4464634531228745654297),(717,16443654356),(718,16443654324),(719,16443408564),(735,3539006),(736,1751936541212688390),(737,1860046026913366058),(738,1769950939722170374),(739,1787965338231652358),(740,14315123789751604543522),(741,2312442300355490579888528234397714),(742,1823994135250616326),(743,1842008533760098310),(744,15089887040847405711394),(745,3449143),(746,2941239),(747,3514655),(748,3547451),(751,3514641),(752,3547409),(754,3547417),(756,3547421),(757,3383583),(760,963869287847886934),(761,2351166),(762,73450877442072918235619495),(763,14647165183078376472610),(764,14794739135668052885538),(765,15089720410960399024158),(766,14499591248083033849922),(767,73450877460089516103991465),(768,3186983),(769,8412701705241055862938),(771,3350823),(772,3187043),(773,3186987),(776,3350827),(777,3383599),(778,11474154062865580212238),(779,2482238),(781,3547439),(785,118209916428351),(786,14315123807345938333762),(788,3187015),(789,18136064257745605194104854),(790,14832607381),(791,15772434587),(792,10588710351726105116694),(793,3547447),(794,4464634514182959767577),(797,3350841),(798,3121467),(799,12765561280205473407007),(801,208923114831932),(802,247606446115881701997610811420),(803,224308023312483),(805,14647165200672710262850),(806,3318099),(807,16443482301),(808,14942313105852063088706),(809,282282369181081207639739269186),(810,11585037195888474431514),(811,133056746512539),(812,202317992099933),(813,27506272499037495259283487),(814,15052993570294320398402),(815,1504261106326790231),(818,11584965139944509423645),(819,3187019),(822,1558304301049856026),(823,35063092001903540909342758),(825,10551929453568162258970),(826,2744382),(827,3514703),(829,73450729886136926427553966),(831,2842686),(833,6174523424),(835,3022910),(837,3514711),(838,1040456873416392902),(839,2842911),(841,3514715),(842,481935743771099198),(847,6107414560),(848,120410617757883),(850,7181156400),(853,486445941273673815),(854,124806986391724),(855,3449191),(856,534854176828931903333271257224),(857,16242221173),(859,36271648796553706417479720),(860,1504332033686257678),(861,1666398390298755122),(862,3416427),(863,981884784928833599),(864,3481963),(867,1382641371768307718),(871,13356541721272637874250),(872,1089970077414260853),(875,203967192465468),(876,3416435),(877,279256166205636650),(882,133605831188693),(884,279256166205636634),(885,544999333566283808),(886,12359597770156563185678),(889,1094498966547349654),(890,247614305093047990156351782930),(892,63778923020380),(893,6174736446),(896,1585353940453818398),(897,50582501195790),(898,12323893270797368246344),(899,63778922676284),(900,3440702),(901,3473470),(902,48383209504782),(903,990879889623326868),(1005,124806650757288),(1036,1094495120471548102),(1037,196819561537603),(1038,196819561537571),(1039,125359158403281),(1040,91276186993368266130579473),(1041,3383655),(1042,2941231),(1043,126454038577241),(1044,1035911485299957849),(1045,3449209),(1046,3088753),(1047,119311240405144),(1048,1094503917638443206),(1049,1026940026482163865),(1050,34760011924706101771370518),(1051,544992183519019033),(1052,544999332492279840),(1053,1693419988130259032),(1054,8486484160886587252763),(1055,2892063),(1056,13023680556810107011086),(1057,3383358),(1058,414381199000584218),(1059,102816283861146),(1060,544999332492329016),(1061,7181500478),(1062,50583440965664),(1063,5906087968),(1064,133606502392039),(1065,2892091),(1066,3481959),(1067,8412557571359201657000),(1068,3088446),(1069,93694961032856553415655455),(1070,1026940026280878283),(1071,58829979385870),(1072,1612355193965133894),(1073,584376615431939793531317059724),(1074,3547423),(1075,1058448728514674830),(1076,91277699689437103546294314),(1077,1094477526137757846),(1078,3947882487389555646478),(1079,1094478076094898346),(1080,3506238),(1081,14508844000472858901004302),(1082,8670739917045080899614),(1083,101167351095319),(1084,193519952273425),(1085,10551947470165694996494),(1086,91277847263391892245962766),(1087,747772005199160331514836926478),(1088,819754099772031030),(1089,968374535870169230),(1090,1094498968695120022),(1091,133605830893746),(1092,1711434386102509621),(1093,1657391190573965353),(1094,118211527385238),(1095,544994385696702502),(1096,129758144053391),(1097,129758144102575),(1098,11179006149439151882254),(1099,102266998014131),(1100,4464630030376085225497),(1101,1044962122311065775),(1102,125356742115481),(1103,209463139827744),(1104,968361891486441614),(1105,3394597274164025098262),(1106,5903674260600472125494),(1108,119857237393501),(1109,3514721),(1110,3481935),(1111,2744623),(1112,19260997664),(1113,851272699154243614),(1114,3383643),(1115,3394610785512663367712),(1116,3416379),(1117,86322065391674),(1118,1558304301049438237),(1119,2028448957264014187371642338213922),(1120,3481903),(1121,3121455),(1122,11585361456711785209882),(1123,3449175),(1124,3383639),(1125,100063410806838),(1126,279253966913945622),(1127,279249568330465294),(1128,96768768712846),(1129,117659958714422),(1130,100067236364351),(1131,3416445),(1132,96218006151322),(1133,16309330098),(1134,12617998514),(1135,13023680565607273906190),(1136,96217939001494),(1137,102816082550934),(1138,1062978718233223343),(1139,1612380482799722594),(1140,3383631),(1141,299616552599068435315392135216),(1142,986391685037899935),(1143,3416411),(1144,27808651554922487624187926),(1145,2744607),(1146,31435871735624143372337174),(1147,247606446115881703097323814946),(1148,1044962120432017583),(1149,8929260079443331440723),(1150,1612355193964904486),(1152,8633787858466026315806),(1153,8929278060856559296542),(1154,116560246309013),(1155,66196252509633430609363084),(1156,16309330130),(1157,2809918),(1158,279240771163570190),(1159,102816619602090),(1160,3481969),(1161,1094498966815826037),(1162,117659421843502),(1163,129206173802669),(1164,15906513068),(1165,3383659),(1166,396364600662482975),(1167,1526756559844163590),(1168,101717040799896),(1169,981884786002575423),(1170,14362542169),(1171,3449203),(1172,792727553399988360),(1173,486447589735399466),(1174,3383667),(1175,486447590608224298),(1176,716158662750707862),(1177,968361341596418201),(1178,8486484158686758821927),(1180,1855549573910167608),(1181,102816753819802),(1182,4464634542225271259192),(1183,247613398103517356855681761286),(1184,3652689537967054798854),(1185,1693419988129865753),(1186,86869271273502),(1187,36574286205938771480215602),(1188,91277847263391892178780174),(1189,208919893803116),(1190,119308287082633),(1191,121510196510876),(1192,837765196256469035),(1193,133051511119902),(1194,5829855740959857762334),(1195,4464634533975712595993),(1196,13208332681418425950255),(1197,208914994790429),(1198,15772434575),(1199,4464575987180556722193),(1200,96216797241383),(1201,11476926623),(1202,12507342870528068485154),(1203,96218677321870),(1204,13355929156954310008879),(1205,7895931630504640978999),(1206,15839617250),(1207,24697512044),(1208,7416487435123968778406),(1209,208914390679612),(1210,12618090917005437370455),(1211,1094495120404332698),(1212,24696938544),(1213,96768768606367),(1214,1026942225639637192),(1215,120410617782426),(1216,100615380688935),(1217,1026942225236975816),(1218,87971601801366),(1219,13872496542762007986201),(1220,2744635),(1221,129204361674894),(1222,1914089222441615402),(1223,7674746342010023714956),(1224,133602609111123),(1225,779210707002671252),(1226,87971601793169),(1227,111613048217770),(1228,1094477526070542490),(1229,102815948423322),(1230,14564376775),(1231,1094495120471548054),(1232,127006881423399),(1233,1693419988130259000),(1234,96218677125262),(1235,133056142303399),(1236,27808651491856696322809878),(1237,544998782736515128),(1238,10738720918),(1239,279240771163602966),(1240,50033282596926),(1241,986391685037899933),(1242,247615514018863101733507317766),(1243,544999333499174974),(1244,14765744338),(1245,50583441063950),(1246,199018786078794),(1247,851280396406726710),(1248,396364600662294550),(1249,10551947470165694996502),(1250,247615514129579597174357114886),(1251,12765628834750780399645),(1252,134702725243050),(1253,19260964896),(1254,3246906197744044687374),(1255,10551803340134145040406),(1256,70427603630808318149271692),(1257,190221619118106),(1258,544994931761160209),(1259,716156463458951310),(1260,1099011914909311159),(1261,202317388111945),(1262,986376289995956366),(1263,48383478251552),(1264,133604757151925),(1265,1094503914618151066),(1266,1585333595462172697),(1267,10551816850933027127313),(1268,396364600662540310),(1269,3357586677029776121878),(1270,3407934),(1271,48382672633885),(1272,58830046609468),(1273,50033685151776),(1274,3121214),(1275,63778922922046),(1276,279255615845777434),(1277,1035946675981140168),(1279,486437142294429725),(1280,1540347076943732758),(1283,59380607828038),(1284,8486331036855090659496),(1285,1044962122311319752),(1286,9039940540592490430638),(1287,15975159621249294188566),(1288,100617260703910),(1289,133605831114962),(1290,8966176092744169717970),(1292,63778922922072),(1293,22415990798),(1294,129204361674911),(1296,846817485871673480282282582086),(1297,8458680984928181307452740560707666),(1298,129207784677578),(1299,1693419988130267223),(1300,1540278906819895321),(1301,522468140215926816),(1302,990912328102273183),(1303,120960977617099),(1304,63778855567420),(1305,32946327961798488759795746),(1306,24696938600),(1307,120960976511003),(1308,118761684885527),(1309,1558295504352436253),(1310,12416393279),(1311,127558852821031),(1312,127008760471591),(1313,972895731106177177),(1314,1094504467595583690),(1315,183624683593798),(1316,108206830817305543899406434),(1317,544998784078938174),(1318,1711434386572664924),(1319,1693555778151940137),(1320,5906087965),(1321,123624987795925331175727122),(1322,6420192083717357158428),(1323,8929206035155875692742),(1324,1666456664482406450),(1326,120960977158287),(1327,990912328102043805),(1328,129207382007962),(1329,129207382007965),(1330,87971601793039),(1331,1711570176325812269),(1332,120960977182795),(1333,13872496538914858442840),(1334,1094495120404332701),(1335,940924499295048782534463029291),(1336,222108463186019),(1337,120960977551517),(1338,1026924630433398941),(1339,6774587281134452704859812604198978),(1340,133602609111139),(1341,127008761258150),(1342,133053592027315),(1343,1089973926376063130),(1344,3394480150333721100310),(1345,103366643761309),(1346,129205234262173),(1347,63777848934460),(1348,6369280803736156874078513518837819),(1349,833232459302371390),(1350,129205167038618),(1351,24696913997),(1352,8929264583050610270409),(1353,916142128071780891859564265587),(1354,120960977158219),(1355,111838699131638170830815314),(1356,1094477526137757862),(1357,193524852269086),(1358,15052993575242659594306),(1359,1026942225773822109),(1360,8560329705972183711912),(1361,1504321037227180175),(1362,12323397936965664063638),(1363,23623032917),(1364,8929070911221921120426),(1365,47833453682713),(1366,247605539200129040543652315170),(1367,522480785270915134),(1368,127006881423459),(1369,65288783422205408773849233),(1371,87971601760283),(1372,58830852161624),(1373,12416573609),(1374,8412701700842472407194),(1375,53199119357155448965939336),(1376,73450729886136926427529384),(1377,104575478007447634317598735),(1378,13097638680886774136866),(1379,282282369181081190045405478946),(1380,13208386729564038815814),(1382,193520220741649),(1383,59379533873184),(1384,8412701696994047139994),(1385,1666395090622799925),(1386,1711434386572542012),(1387,8597223195222067519686),(1388,10551929453568162258958),(1389,1026942225639629000),(1390,111611168940174),(1391,103916332564659),(1393,59380607942688),(1394,193522167373856),(1395,133055538471123),(1396,1040456873416532166),(1397,693273019548548698589418889223),(1398,23690281008),(1399,57180510617632),(1400,12618090910408166268950),(1401,12618090910408166268998),(1402,202318260527152),(1403,4464630029828477083673),(1404,6678442016945235722380),(1405,101167352037427),(1407,522465939313393693),(1409,25569361968),(1410,36574323072387726801436706),(1411,1693419986250702873),(1413,27649736808),(1414,28790456352),(1415,8966176092744169619654),(1416,134706080940236),(1417,299616249518986732073711255577),(1418,122105197404643204859756578),(1419,3357703783264471457818),(1420,133605831155925),(1422,1058448728716075162),(1423,544985586851905561),(1424,1094503917571219669),(1425,124807925784691),(1426,1044962122311000233),(1427,1094503917571096746),(1428,6107627582),(1429,1711427238203187229),(1430,120408268603551),(1431,1558304301117038618),(1432,36574027906474746008993826),(1433,12214255646),(1434,1630361895557619754),(1435,1094478076094881962),(1436,14020070490954846142553),(1437,1040428282691272873),(1439,15906709713),(1440,11585037213481465929757),(1441,101716369547318),(1442,86441553689108172293513230),(1443,711654505246343185),(1444,3948017595378309505050),(1445,481935743569592352),(1446,13651113095330338922551),(1447,24698003504),(1448,6899906535768877908119),(1449,8929206034605851328662),(1450,1094498968359354550),(1451,1711431637256339501),(1452,126458267320470),(1453,1094498968963571890),(1454,8966135553749580988598),(1455,1089973926376104090),(1456,1040432681274695830),(1457,1040455772025569454),(1458,6826015962937036996744),(1459,15906611372),(1460,8523422700980582056135),(1461,837748699420827695),(1462,129206173646957),(1463,1878064824006098994),(1464,15975159617400802197542),(1465,93695994050526330485137446),(1466,102815747023002),(1467,13060772240176380764199),(1468,1693419988063158328),(1469,1040450275608436886),(1470,120410080493661),(1471,133055739773139),(1472,11142585555746422120490),(1473,1414162722278776874),(1474,584376614251204040031496110220),(1475,208914994782268),(1476,133053592060083),(1477,252559717282669742849288978438),(1478,13651113095330943262770),(1479,129207784546474),(1480,86871082655759),(1481,183625354764302),(1483,279249017567961110),(1484,12617969311018801094687),(1485,62871706577752443885592712),(1486,409868250168664090),(1487,19949416053143706691321862),(1488,1089968428347703312),(1489,1089970077414260850),(1490,125356406612143),(1491,837768498281513018),(1492,986391134678106271),(1493,981886985562701887),(1494,117657945710681),(1495,96768768688283),(1497,837769597994262591),(1498,102815075917974),(1499,103366643802266),(1500,102266796490815),(1501,103366643761311),(1502,846779546095444138),(1503,133055739748507),(1504,465521978694990563564387024926),(1505,810742502202261534),(1506,4746643452676282212101607802732574),(1507,36574286205935472542711858),(1508,481935189854003214),(1510,1094503917638443174),(1511,1657391190574424112),(1513,121510666354899),(1514,6715425585332479049791),(1515,486437141422014481),(1517,837755302798901281),(1518,85772108242972),(1519,119856968712281),(1521,102260554547225),(1522,544992183518961681),(1524,8486340027009632518200),(1525,6863008549519725232191),(1526,14631010397),(1527,3122240455364105195389350213347628507411390471),(1528,282281160255261575416230772770),(1529,183625623232582),(1530,1089999760805240938),(1531,1089950282781990928),(1532,1089990964712218714),(1533,846779545021571226),(1534,103366643679391),(1535,963870387493060671),(1536,100066228953135),(1537,463919145969516566),(1538,34760011924705548324511766),(1539,8486321992267675230262),(1540,4966563854),(1541,819750799357239312),(1542,1094495120403939471),(1543,247615514129579596624601300998),(1544,7969961829223346978968),(1545,58829979500558),(1546,486447590205276202),(1547,102816149790865),(1548,981871587366625310),(1549,990912328639144093),(1550,13355929156955920621615),(1551,119857371389982),(1552,133605830852786),(1553,1612345848116207654),(1554,12359597778953730048014),(1555,1670892643272114214),(1556,1053925882802675799),(1557,1089954680358510679),(1558,11812593830),(1559,1058472916629209118),(1560,8929061902373466046630),(1561,1035946675981058198),(1562,86867391528985),(1563,86871619870750),(1565,12282224793),(1566,128104850071694),(1567,968376736504078478),(1568,102815008735374),(1569,846824135369770900105581977622),(1570,8634098642579275219111),(1571,115459191160925),(1572,109412682432649),(1573,534855083523247076908274466960),(1574,819754100107386934),(1575,65288783476248604570755208),(1576,10551816859179431485462),(1578,34759975017706602023329818),(1579,183624280449031),(1580,120410617364573),(1581,125356742205612),(1582,96768767614991),(1584,1925349),(1586,11812593819),(1587,127008760987814),(1589,1040432130981437511),(1591,247605237042488134778759692312),(1593,87971601817742),(1594,96218006151325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571129,get4 s2571129 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571129 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c3a7836d0e65 0xa1c1448856839f 0x103e14d84d886db 0x278a2d9c3571505) (w 0x1dfc3c0854b006e 0x2bfc2a88553128a 0x1dc40328c3713fe 0x35c0c583410032)) (q (w 0x1e022edc1cf0e9e 0x121426c829b10de 0x1d3c0c585db0f06 0x1dcc00c877100ca) (w 0x16cc0e787790ed6 0x29322edc0190ee2 0x1e0236ac485113e 0x14ec52684e10b16))) (q (q (w 0x1a5c34c891b11ae 0x1e0c00c877100ca 0x8843bf84d70aa6 0xc3c3c18bc3090a) (w 0x1dc410480650616 0x8e41bf48a78032 0x1c543a78357114e 0x1940bf818f0316)) (q (w 0x1dc211cc0190ee2 0x244a453c0190452 0x14ec2db878109c2 0x229c3bf85530daa) (w 0x1a5c34c891b11ae 0x19461b84d90f06 0x82406b80190ee2 0x73e0e785db0472)))) (q (q (q (w 0x8e626d84d112f1 0x176e481851d125d 0x1df236ac77f0aa6 0xbe42788c67178a) (w 0xd5419c82e910de 0x643b8830b1786 0x107e20f85c0914f 0x15444a285410b55)) (q (w 0x141428e84ef0a92 0x319c3be87810f06 0x1b9c496857709c2 0x229c4a28c370b5a) (w 0xbe419c828d05d2 0x21bc3c08783147a 0x1dc41858bc306aa 0x174454e48a78032))) (q (q (w 0x14942c88593039e 0x1dcc2d685af160e 0x1ccc17c87790ed6 0x28f43c18c37045a) (w 0x1ddc255874e91ff 0x12bc25a84c7079e 0x1dc42a981cf0a7a 0x23fc373891b0032)) (q (w 0x229c10482210efe 0x643b8830b1786 0x11ac1dd897c914f 0x11e457848ff88ce) (w 0x229e18788a69227 0x982497c4851071 0x643b888a706f6 0x4e61eb8138914f))))) (q (q (q (q (w 0x73c26385b30e9d 0x99a0e7c0190ee2 0x154c47545b3974a 0x27f628e850a926f) (w 0x1df4337c51d0cdd 0xd541a98bc303b2 0xd0403280190ee2 0x19ba501c5890382)) (q (w 0x9142a4466f8b12 0x2a6c61b4a05863a 0x287e13b8714942f 0x12b252dc20118cd) (w 0x104462c4a9d879e 0xbd40ec8856956b 0x280c1784acb85e6 0x104c5e185ff0f02))) (q (q (w 0x87c03288a70676 0x1dc4114877f006a 0xd92501c1cf0032 0x240c3554ae183b2) (w 0x215c570877d0a3a 0xa9c2a984f10ef6 0x114450182290efe 0x1dc403281cf043e)) (q (w 0xa9c50146ab8032 0x2bf603280190ee2 0x1940ec86d50ef9 0x643b882290412) (w 0x176a36acafd039e 0x1dc4114877f0412 0x176e57e81cf0032 0x146c50386a11831)))) (q (q (q (w 0x146428a839708c2 0x1b5417a85db0efa 0x229c3bd88570aa6 0x1dd43bf8039043e) (w 0x2bf427880650d56 0x73c00c87710452 0x2b520e7c7831406 0x26442dd45db93ea)) (q (w 0x1a4c37b86ab8932 0x27f236ac8711086 0xa0c59d48a79206 0x26461d0850e9207) (w 0x12042b38b050b75 0x210c37d86c90dee 0x1dcc3be87830a3a 0x7941a081cf0ed6))) (q (q (w 0x131c1aa83531786 0x1dfa4fac3570e9e 0x280e3c089fd8786 0x73c1e189f10efd) (w 0x176c3c14a07898e 0x27d4503878115fb 0x1d3c1a081cf098e 0x89448149f586ae)) (q (w 0x2cc423b85a8940f 0xa5c17144779466 0x1b5e36b85769603 0x2c2601a803912ed) (w 0x2c6e00c82610e75 0x6fa59ec0330959 0x200c0df4b958e8a 0x2f163ed8c209763)))))) (q (q (q (q (q (w 0x643cd4bcb861e 0x4143ae479b883a 0x2f660b5887b17a3 0x1eba5f0c4e30fe9) (w 0x2f425f3c01906ce 0x7846164bd18226 0x301605c8c049873 0x314e06180b30e7d)) (q (w 0x31663d782110f79 0x317e0c6818b0e21 0x1d3a5b9c01916e5 0x1eca631c10d0226) (w 0x314e6298739016a 0x6fa634c48509ad 0xf3c29e4c6d8ffe 0x2dc65b885be98e3))) (q (q (w 0x10b44bf88ff094d 0x136c02c884092ff 0x31e600c870a98ef 0x1ba263dc2f906fd) (w 0x88443746e98032 0x31fe02c825a98fb 0x2c7419c8373175d 0x15742dc4c81844a)) (q (w 0x160435485870ba2 0xca2641c4e109d2 0x158a642c019042a 0xaec0d843ff87fe) (w 0x21ca643c4fb03d2 0x111c2cd487380b2 0x54c02384cc9913 0xdac0e74c8b82ae)))) (q (q (q (w 0xc40138b84991b 0x1ef40e5880c970b 0x3072647c25b10fa 0xba41334c918aa6) (w 0x87c4374c938672 0xa9c2c14c9586aa 0x32660e08c66992f 0x5aa64dc4af02b1)) (q (w 0x327e0898c9d809e 0xa9c20985ff1581 0x645ff87c50b16 0x21642d545ff849a) (w 0x32862a889f690b3 0x31c651c05b02f5 0x329e02d89dc994b 0x2b1e2c48593158d))) (q (q (w 0x32a62dd85bd046e 0x1fba655c4bf0ca1 0x32b6385891115ea 0x11ec24085890ca5) (w 0x1f12329c5af0b56 0xdfc15983570652 0x2494240819f1466 0x16c42a489b70412)) (q (w 0x12fc3ad85670aa2 0x13843c58ca9098e 0x235c2df85d90fd6 0x7b417c827113da) (w 0x1c2c4888a8f0ca6 0x1fbc28e87091056 0x32a665687d50fca 0x26dc23d84810ca1))))) (q (q (q (q (w 0xae411a81b1158e 0x2a3c32981ed1952 0x1c24488882b195a 0x1e2c3f287d50e16) (w 0x2ef2563c7ef0a3a 0x152418e8a05048e 0x27641ed4ca9844a 0xcd45fe4caf8b0e)) (q (w 0x31c0cc82f302ee 0x16ac41d82f9124a 0x1d6a658c7ef0a3a 0x12d426387e3194e) (w 0x32945d684d7194f 0x15b413b87210336 0x1bbc37889111156 0x2ffc6468caf1962))) (q (q (w 0x1fbc28e8ca90f3e 0x1fac56380190f8a 0xb843d94ac789c2 0x31c61048c70994b) (w 0x1fbc28e884b158d 0x1940cc82609963 0x2722659ccaf124a 0x27641538c210446)) (q (w 0x1944b58260996b 0x643e28cb50f66 0x16ac65985ae996b 0x32ce00c87c50fde) (w 0x1e7c28e8cb50a82 0x1fb465885ff0aa6 0x1fbc563853309c6 0x25e22a0c50509c2)))) (q (q (q (w 0x12fc32e45ff8d92 0x82418e4ac78986 0x32141948cb1845a 0x32de1f0854e996b) (w 0x272265cc21704ad 0x27641538c210452 0x32ee24084dc9393 0x25b2655c4c31955)) (q (w 0x76c6164cbd8aa2 0x33062a087e9197f 0x2fc2661c6a709cd 0x296a5f8c5890b26) (w 0x226e65f889b03b6 0x95c12c800b03a5 0x12a4638833c83a7 0x32ac6614a5b824a))) (q (q (w 0x331600781d098e3 0x3302520ca4104ad 0x13840ed8c670506 0x319a660c5410fd2) (w 0x194a61ec515187a 0x135a663c56f0ab6 0x33266558b399672 0x1fb464183490ba1)) (q (w 0xb845b9828d051e 0x146c29385150382 0x1e2c2728cc70d52 0x16fc31987e909c2) (w 0x210c36486e70dee 0x1f543f285410fde 0x33043d989791997 0x3282666c8430d92))))))) (q (q (q (q (q (q (w 0x824105854917e2 0x149c655860703a6 0x332c35386a90a4a 0x1e2c3f584e5198e) (w 0x1b9c63c88c109c2 0x15043f788430d92 0x33343cf87d50fca 0x84452085689943)) (q (w 0x33343cf8ca10aa6 0x1fa42708c791182 0x290642186c90a82 0x15742dc85a30add) (w 0xbf42e8456f8692 0x257461e4ca18602 0x32f42b44c3d83b6 0x1742663c5150a36))) (q (q (w 0x15242a888891116 0x331c0e082570412 0x31e44608c3d0f3e 0x1aa42b78ca10f66) (w 0x1e2c3f287eb09ca 0x1fbc2a087e909c2 0x290442186f70d92 0x290665589f68adf)) (q (w 0x210c36489790add 0x332e1048b708adf 0x15043f484e1198d 0x95c6588cb8998f) (w 0x1b2466381c10c2e 0x1aa43cf86111086 0x1a943f584e51952 0x1504270856f0f8a)))) (q (q (q (w 0x32c665585b68adf 0x27da329ca8f0ca5 0x159465584d70b42 0x139435386530a4a) (w 0x1fbc2a087e50faa 0x1b9c36486970ade 0x161c52046539086 0x212c35385810a4a)) (q (w 0xb843f684e7051a 0x1f1461681c116e6 0x150427087e50faa 0x154c2b782710fde) (w 0x1ecc32985bf0c66 0xa3446e4a419982 0x29040eb82e1073e 0x7043f38cc10f66))) (q (q (w 0x18cc425851b0a2a 0x1fa427086530b7e 0xc446524a418a82 0x68c0d8837f056a) (w 0x16e44928cab0682 0x2fc4390884913ee 0x29043cf827304ee 0x149429385150382)) (q (w 0x16fc319884b0a36 0x1f943ea86530aa6 0x15043f484e10f16 0x1bdc2b782710fde) (w 0x320c1ed46539086 0x32d42dc828d052e 0xbf465082350aba 0x1f142df87b30bb2))))) (q (q (q (q (w 0x1f941268ca9187a 0x1fbc3f484e10f16 0x194c0f688430dee 0x1aa430887eb0ade) (w 0x16a2520c54109ca 0x16e261eccab0902 0x174415c896d0aa2 0x29043cf827317e2)) (q (w 0x1f943f584e50d52 0x1fbc2a084e10f16 0x194c0f688430dee 0x8d458a4a418ade) (w 0x168c4fb85b91956 0x28d458ac1ed0a4a 0x1f943ea8a410aa6 0x1bdc36487ef0f16))) (q (q (w 0x15be2b786531086 0x15b2329c4e112d9 0x15bc2708cb3105a 0x290658185b6905b) (w 0x20b4581c5251956 0x1fbc65786530aa2 0x1f943ea8ca917fe 0x15bc00c87c509c2)) (q (w 0x150427286a70fd6 0x2ff419a82f2905b 0x28f40638995066b 0x1bf441585ad124a) (w 0x1c840cd8ca70b6e 0x1544646882d04ee 0x1e7c3f78caf0ca6 0x1f143f58ca917fe)))) (q (q (q (w 0x20b6270856f0032 0x235c4158c3d0b6d 0x1f542b686cb0d9a 0x150427286a70fca) (w 0x1fbc65786530aa2 0x1f143f58ca917fe 0x2c0c270856f0032 0x139435387e50faa)) (q (w 0x32bc32985510a82 0x1fac6548bff0fde 0x13842b780190f8a 0x31c1aa8aca8ca7) (w 0xc140cd873f06fe 0x9cc13b85d10e42 0xbe4329827104ea 0x2ffc64687ef105a))) (q (q (w 0x139465486a90f3e 0x1e2c3f387e50fd6 0x1f142a087e909c2 0x1c82329c56f0032) (w 0x6640cd873f13aa 0x643e2806504c2 0x31c19a88a48d97 0x643e28a3d0332)) (q (w 0x329c520433585ae 0x1cfc4ea87210336 0x32bc3cf8c8d066a 0x1fa427086cb1136) (w 0x15bc00c87c50a82 0x1b2e32985530fde 0x24bc13d827917e1 0x6640cd873f0e42)))))) (q (q (q (q (q (w 0x194130817f12d6 0x1f143c587e50f66 0x135a13cc7ef0032 0x329c50c46cd9156) (w 0xcd43908bad0336 0x32bc3cf8c8d04ee 0x154c36582791136 0x15043f484e10ca6)) (q (w 0x1fbc2b780190f8a 0x15be01f815284f3 0x74e2e4860103a5 0x18063f683db1699) (w 0x274a329c1250eb5 0x17c0bc46cb8206 0x2184009850a905b 0x89c13540138a3a))) (q (q (w 0x1b9a50cc95d114b 0x17446845c38b86 0x29061a0837e91a3 0x14ea581c6d913d9) (w 0x82460a4b4d8d82 0x147420c4c158aa6 0x320e25a84da987b 0x151c1cb83cf0805)) (q (w 0x15ac28d85510a26 0x1c2c48888ad0ada 0x1a943f58cad0fd2 0x329e35287ea994b) (w 0x2ef2545c47b1515 0x32b61128a07073e 0x28cc0ed8a8b05e1 0x14943d9828d0526)))) (q (q (q (w 0x15ac52786010aee 0x244436c882b0ada 0x1f1438589ed0e12 0x13ac3f683db195a) (w 0x9e43c587e70faa 0x2a2e6538ca50fde 0x2cc423d84bf09ad 0x2444455856d0ad6)) (q (w 0x1e2c3ea870b10e2 0x9fc2f882b10fde 0x17c2545ca8b0506 0xa0c13f8339054a) (w 0x142c0e0826706e6 0x8942b686c91046 0x147461e8c790f8a 0x2a2c3f484ed09de))) (q (q (w 0x2a2e3f78279194a 0x30f654582711431 0xbc4133821d18b5 0x15dc3d9828d03b6) (w 0xf6c4f686d90c02 0x1f1461e84eb0fda 0x1fbc13c87e7195a 0xe9a300ca8b04e2)) (q (w 0x441d3c5cf0cc6 0xb84172808f080e 0x7040ed804b0f66 0x1494104826704d6) (w 0x235c51a853b162a 0x18cc48888ad0d82 0x154c2df870b13da 0x1f943ea86010fd6))))) (q (q (q (q (w 0x9c43f782790f16 0x101a300c5051516 0x181c0094b1598d6 0x11ec519865d05fa) (w 0xe6c58289b70b56 0x218428581e70ace 0x244442a882b151e 0x1f943ea870b0e12)) (q (w 0x2a2c12682790f16 0x1fbc30087e90a3a 0x145428d856c8027 0x8245a785488c03) (w 0x186c30081c104ae 0x1e7c38589110b7e 0x2eb42d64a8b8026 0x2d3e17882f90622))) (q (q (w 0x1494519847b09ad 0x30f62b6856b149e 0x15ac61e84bf1661 0x1e2c3ea82910ada) (w 0x1c24415870b1222 0x1fb42bb88711156 0x1fbc1ed89ed0db2 0xdc2a54c3d84f2)) (q (w 0x15440cd8c5b82f2 0x1642b587210eea 0x96c104804b00a6 0x1ecc5a781c104ae) (w 0xf6c2bb828d187a 0x9e454584eb0fda 0x24442df861b0fde 0x20ac4f686d90e16)))) (q (q (q (w 0x2a2e009879f0e12 0x66c56b83cb0111 0xe5c3ba85130d1a 0x1014201804b00b2) (w 0xe342af4ad78fce 0x9042a885630ace 0x2b5c1e7854f0a8e 0x1c8438588ad1222)) (q (w 0x4c3cf8a8b04ee 0x11ec2408a328abf 0x15942d585a90566 0xad44b2842095af) (w 0x27dc2dc84b5097e 0x2abc2bb809715ae 0x157c27587ed07b6 0x20ac545827504e6))) (q (q (w 0x27b438486d911ae 0x9e43c587e50faa 0x157e009879f0fde 0x15b42a882510d71) (w 0x22b442a850b0ace 0x1e7c13c870b1222 0x9463f7851d0026 0x1fa235ccca10cb9)) (q (w 0xae4194425184a2 0x11ec1538a330f8a 0x26dc2d58b4f15ae 0x93c2b3839b160a) (w 0x72c0e287b315ea 0x20ac430850b0382 0x1c242ec891110aa 0x1e2c3ea85bf0e16)))))))) (q (q (q (q (q (q (q (w 0x1474009879f04f2 0x1fa412884ef0fde 0x1d6a1cdc55f04a3 0xd041ab8973098e) (w 0x131c32987e28abf 0x212c59c8653896a 0x1f14104855f067a 0x235c4558c910a76)) (q (w 0x1c2c4f688710d82 0x1e7c3f782790aa6 0x8245c049658026 0xe6c1388a050c02) (w 0x16fc30d89650fd6 0x4c3cf870b1222 0x82462d87748c03 0x96c12b804b00b2))) (q (q (w 0x1ecc1468b4f0382 0x13ac3f68c3d0aee 0x14942a88b050c02 0x1f542b6856b0a4e) (w 0x9c43f782790f16 0x25943f5839b06fa 0x1c2c48885bf0c36 0x1c2441589ed0db2)) (q (w 0x1fac12880130f3e 0x14c4505401392ca 0x2c2c2928cc884a3 0x22240d8439b8dee) (w 0x22ac37b839b0c03 0x154c64886c31236 0x46c4ca439b84e6 0xdc61ba83708fab)))) (q (q (q (w 0x1f6a4b2c2a71901 0x32b45038a0b84fe 0x984487896509de 0x25961128ca906e2) (w 0x2bfa545c12713c5 0x6545fe4ad78316 0x2e063ad8aff86ae 0x2eb454583db15ae)) (q (w 0x2ffc64683350e7e 0x1f143f389650f3e 0x2a2e3f780130032 0x1d6c5d684c71695) (w 0x9840bf81950332 0x2b5e00c87c500ca 0xdcc1aa8c4504cd 0xa9c487886f1842))) (q (q (w 0x16f4329833a921f 0x14ec48d86f70abe 0x9e4153890f0412 0x2b5c2a980190f8a) (w 0x4c3f78a8b0fd6 0x20ac0e08b4e8abf 0x1fa437e828d0cde 0xf6c44d85b90dae)) (q (w 0x9e42af87ed09e2 0x2a2c3f58ad70aa6 0x27fa2afc0130fde 0x1cfc5d68b810316) (w 0x157c3cf8c8d066a 0x2a2c3f5855315ae 0x4c00c87c50fde 0x2f942c483ec8abf))))) (q (q (q (q (w 0x21e4497834f069a 0x1cfc5d682090aa6 0x1fac3f787210eb6 0x6540cc896b06e2) (w 0x9844b2817f0336 0x1f943d98bff00ca 0x643e2878b0fce 0x1f121f6c55f0026)) (q (w 0xd04009801911ba 0x8245a646538abe 0x2e942bb8bbd0dba 0xa9c15087ed07b6) (w 0x1fac2a98653051a 0x9e43f389650fde 0xd0400980190f8a 0xdfa36ec3ed0abe))) (q (q (w 0x1c8417c836d0336 0x22ac37388790b5a 0xf6c2bb86df125a 0x194c14682a70fda) (w 0xcd439f89250fde 0xfb436e879f191a 0x643e2855f0682 0x9e63f382790026)) (q (w 0x1d6a19ac0a91219 0x2d3463c43db820a 0x110421743ed8aa6 0x131c34144418b0a) (w 0x126a329c75b0abf 0x1aaa24dc5bd0a6e 0x31e229bc8d711de 0x249442646ab9222)))) (q (q (q (w 0x1b7e06085c08dbb 0x131c1958b0d0c81 0x190600c834b020a 0x271a39fc01913d5) (w 0x279a347c9e70d1e 0x70c170478b8be6 0x59c173479f8602 0x29e42dc47b384ba)) (q (w 0x43c2e047e5983a 0x7240e185c90fcf 0xca45c187b30692 0x1764319861b13f2) (w 0x1b7a487c0190b7e 0x70c0c446df8176 0x135a497c20b0392 0x84436d49658902))) (q (q (w 0x9d458246db8032 0x172430484e492d7 0x27ae14686da938f 0x6c4272858d0aed) (w 0x1542e64a798d4e 0x2b5e0d1837e9517 0x1faa5a7cc530ee9 0x44c29b4b818db6)) (q (w 0x6408988c5096a 0x8f4122854a8a6f 0x2f961088328918b 0x26ba5ffc4e307d9) (w 0x14c3904c3d90ee 0x27b435e853e988b 0x21ea635c4e318b7 0x644214c8180b2)))))) (q (q (q (q (q (w 0x25a61eb8968994b 0xbd2653c1d51861 0x9740b681c10152 0x32be01988c4995b) (w 0xa7a659c5890ecd 0x12d43fd429f8d8e 0x32d642084dc8d8f 0x462660c2231505)) (q (w 0x2e6208cc5c70bce 0xe1422d4cc78822 0x24c14f4cc98702 0x12d42dd429f8356) (w 0x25661d08958999b 0x333e1cc84711381 0x136c2638ae50ed1 0xf2e1e5802299a3))) (q (q (w 0x243433b8453080d 0x28ea669c871109e 0xa6c5664a3b8836 0x144486429b898e) (w 0x2a1e25a8a8699ab 0x1dba66bc05904b9 0x2e43994cd980b2 0x314266dc45118a6)) (q (w 0x1a1c2b64cdd816a 0x337e0e588ce8d0f 0x1cb2670c909100d 0x25d43d34ce380a6) (w 0x159a4bac7a10f56 0x136a268c4db09a2 0x12d43914aed95da 0x1314260865c99cb)))) (q (q (q (w 0x1f5c34a87dc8983 0x30945c944c5870a 0xa343744c258396 0x33a60ec8c3099cf) (w 0x33ae27d84f70b51 0x24fa676ca851019 0x1140ac4cef8222 0x33ce00e808099e3)) (q (w 0x55267ac1130f5d 0xbd267bc4c90146 0x254440a4cf983f2 0x2096412825c92a3) (w 0x312189c3131565 0x185c12e40c58bc6 0xc3415185348bc7 0x185630a82e6861b))) (q (q (w 0x1ba2559c4eb15c1 0x7407b46e9852e 0x171c2f3811699f7 0x179e1d08860822f) (w 0xcea611c1cb1845 0x106c2bd4cfd854a 0x1f5c45f4cff852e 0x1fda45fc7f10f1a)) (q (w 0x33e407f4d01896a 0x2c3e1c68b0e99f3 0x1ada198c2110661 0x101c5538a3507a6) (w 0x19dc45586c9080a 0x324413a86c31236 0x60c3ab4aa790da 0x34160e5813a9a07))))) (q (q (q (q (w 0x1d7402c818317b1 0x1f4a683c7c70eee 0x2d12684c7cd1346 0x1452458c4b71162) (w 0x1c4a685c20103ea 0x319a686c183030e 0x2d043fd4d0f83ba 0x2d063e988150ed2)) (q (w 0x1952688c4110d29 0x1f4c3b48783020a 0x2d165a28d069a27 0x14d268ac1870e39) (w 0xa2a358c0cb0d62 0x1c5268bc1b50372 0x1dc25a3cd0d168e 0x21b43b84d1980b2))) (q (q (w 0x34765f3879a9a37 0x23540cc8d1f84c2 0x348e28081be9a43 0x1d5a692c183139d) (w 0x2f665ec8b45968a 0x1c4a693c1870e4d 0x34a613b871d020a 0x2e4412d8b0d0c31)) (q (w 0xf6c3e24b0d97da 0x1c4c458872287b7 0x34ae2718c1c9163 0x18fc6728187193d) (w 0x1a0a64fc6930bae 0x61c39f4d2d830e 0x1c441438b949a5f 0x1cc2698c187030a)))) (q (q (q (w 0x1d3a699c1850306 0x34d669987330316 0x1c8a5eccc8d17b1 0x2e2a640c71d1902) (w 0x15b412d8527034e 0x44c3e94b8b84ee 0x1fcc0df4d378ff6 0x1cc40c787129a73)) (q (w 0x9045224c5f98be 0x34645a24d3b964e 0x2f8c39d4b458ee2 0x34f6263876897c7) (w 0x32763908c9d0ee9 0x34fe0c3818f0e65 0x34fc38a81850e21 0x2d2e5a588149a83))) (q (q (w 0x96a6a1c0530e45 0x35163918d4304ee 0x1d026a3c2e918cd 0x3526672818f096a) (w 0x2e8a6a5c9250df6 0x11340524d4d9356 0x31da6a7c15302b2 0x3441794d518152)) (q (w 0x3556143837e9aa7 0xd6c5d14d578342 0x15b4598856a9ab3 0xd741ad8d389ab7) (w 0x32345c88cb49abb 0x357e6468b96996b 0x31f24e4c4eb1391 0xdb45044d6186aa))))))) (q (q (q (q (q (q (w 0x76406882f49ac7 0x12b42be8a249acb 0x33a42774d678952 0xbbc5ad4d69836a) (w 0x13ac6338a15110a 0x2a02442c42d1212 0x12b42518103095e 0x26e42578c76942b)) (q (w 0x284a540c42d191a 0x267c23585111632 0x10b454080a905ea 0x13ac584831c9503) (w 0xf8450a4b198366 0x10b458c8b590152 0x13c13b886c942b 0x2d144e18d069633))) (q (q (w 0x26a24e1c6a310ca 0x26a669c8ba7096a 0x270e5f689c309b5 0x104125837702b9) (w 0x32344e1437786ba 0x96c13b8c809387 0x2d16351861b10ca 0x22d45ec8ac31a0d)) (q (w 0x136c351869710ca 0x2b0e6468bed1386 0x2f665f1873f17bd 0x34e45d883d71351) (w 0x320c5ef84dc9353 0x32061f9803a98ef 0x16042308b0f1621 0x1404275842905e6)))) (q (q (q (w 0x2e444208c76961f 0xd6c4d44841991a 0x21cc138837f06ba 0x2a40e088410342) (w 0x355a439c2f305e2 0x144423549a986ba 0x118428c4b1185ea 0x11b426e45198afa)) (q (w 0x341c50d84629a0f 0x17ac45686970a32 0x323402c816d0bde 0x76417a80a91422) (w 0x24644484519861e 0x224601f808b0102 0x97410489c30342 0x30840e081f909da))) (q (q (w 0xa240d981b51422 0x5b42f788c11082 0x22ea2f7cc8d00b2 0x341e081832b096a) (w 0xe3c214844913f5 0xd046838155014a 0x12bc0d0803f06fe 0x17bc14684db1386)) (q (w 0x17b42f588b90d2e 0x2104144805902da 0xc3c0da8c8d0152 0x2d1463b44498a32) (w 0x30ca2f7cc8d1722 0xfc045888d105e 0x10a456185ef0342 0x7040fc81f50822))))) (q (q (q (q (w 0xc3c22482f516b2 0x34945ee44498a32 0x320c5ef451997c6 0x1040ad45ef81ae) (w 0x56e1bb803506ba 0x2f941bbc4b50f8d 0x44c38e482f9a02 0x5b40b4804f0e46)) (q (w 0x6d42fa8a1082d3 0x21061858bca8beb 0x104c6108c950fb5 0x4145a449c3854e) (w 0x35341b14a11898e 0x2d161ae8a749587 0x12925a4cd131029 0x19043b444a58246))) (q (q (w 0x323463f4bcb8fa6 0x1cbc58c88149867 0x20ec3b14c7f8fa6 0x298c3fd4d079966) (w 0x344e25784b51a7a 0x204440a895117fd 0x357a6a6c7d3102e 0x6144274d578152)) (q (w 0x213a6b5cc8d1abf 0x6d46744d6d991a 0x1c742a98d2a99d3 0x104a695c72b0e5a) (w 0x1f6c2a644138542 0x2d4c5884d6f951a 0x4b401b854f134e 0xbd415082291ade)))) (q (q (q (w 0x13fc28949a785e6 0x2d4e08189ae9623 0x215c368883b0ffd 0xdfa6b8c2a106c6) (w 0x2b2a6b9c3570342 0x355e0db81b31aae 0x2a46baca1b08d1 0x6145cb80591aef)) (q (w 0x19dc06b892508da 0x35ae6b58c8d10e2 0x1f126bcc2290a9d 0x210c49c4b819702) (w 0x11ac1dd848e9273 0x147449c43bb88ce 0x35f60d081569af7 0x2b126b1c2891ac5))) (q (q (w 0x31c26bfc4e704e6 0x212c37d83ed0a4a 0xf0c3bf821118e3 0x1de43b98c8d0a0a) (w 0x2c2a6c0c5710f06 0x26dc37d88430b62 0x36043be4b0b8a3a 0x32343b887831616)) (q (w 0x351c4434d819ad6 0x2cc44b7837e9a8f 0x1b9c67485a91166 0xbe418284bf0d92) (w 0x25144d586fb1086 0x2c2c3be8d810f02 0x35b40bf8d350f06 0x1dac3b980d7191a)))))) (q (q (q (q (q (w 0x25be6b58c351ad6 0x25cc2db834917e1 0x244446b8c911116 0x1a5c34e86991236) (w 0x2f0a61ac55309b2 0x23726c0ca090546 0x213a6c1c2a713ea 0x35ac06b8c8d186e)) (q (w 0x361e1b688dc9b0b 0xd5c38a8d8986fe 0x36140bf8d351a7e 0x25bc6b5877b01ae) (w 0x138460a877e9b0b 0x1e042c589c910de 0xd5417c8c8d1356 0x25bc187830b1786))) (q (q (w 0x35ac6c28783090a 0x31f4276858a90df 0x21bc4d587810b17 0x2f0c3c18355090a) (w 0x361417c830b061e 0x21be4b78d6b191a 0x34d222fc45f1339 0x237a4b7cb9506b6)) (q (w 0x237e02784dd04ee 0xbcc2c28b0f01a1 0x13ac5ca896d0546 0x1cc41468640933b) (w 0x26740dc89a91842 0x319c0e088df0e22 0x2c3e39d8c8d09d6 0x2e541518a811aa5)))) (q (q (q (w 0x1cc425a89a90e82 0x2c645088c350e22 0x14146468b0f0e92 0x1d3439d87350e86) (w 0x28542244b0f90de 0x1b6a224cc8d1aca 0x6841bf8a158682 0x1d2458c87110512)) (q (w 0xa3432087310892 0x323458781d905e2 0x17fa587c86f0e76 0x8440e082570c26) (w 0xa8c3a4827105e2 0x25bc5ca899d06fe 0x5fc437873b191a 0x27422ffcd351352))) (q (q (w 0x14544b6802b167e 0x184e0ec84eb063a 0xd0430986db0e91 0xa24178837f051a) (w 0x1c444d485ff03b2 0x2c3c0bf81871a6a 0xa2a4e8c86f0e76 0x2d141bf4b0f848a)) (q (w 0xc341284b3f833e 0x13ac2b181bf071a 0x9dc45842518a02 0x2c3c59f8b91161a) (w 0x22c62808c8d049a 0xf84458828715ad 0x25b412882471a76 0x22c62758c670382))))) (q (q (q (q (w 0x2ec40df8b190e4d 0x70446f4ad7974e 0x237e027833505ea 0x2c3640a8a110ed1) (w 0x944123824506fd 0x3262122c4eb12da 0x8441f68b7109c2 0x9c45c8886c84a3)) (q (w 0x1cac38e8727167e 0x9140c38c8d1a1a 0x230c2db472782fe 0x7042c384af04ae) (w 0x9c417882d502ba 0xa8c050835b007e 0x20541b18b3f0aa6 0x26a4126880b12a2))) (q (q (w 0x230e25786fa90db 0x2ec40508c1582ba 0x30d6138837304a2 0x200c1a089eb1841) (w 0x2cfc1bf81bd09fa 0x26a401f8245186a 0x2cfc13886a4986b 0x91461a87cb0f9e)) (q (w 0xfb413a8d7e986b 0x15c428282b104a2 0xa343f24c7d8422 0x27b436d86f70d7a) (w 0x1f961bf83411086 0x154c63e81bf050e 0x1d5c3a8875f0ec2 0x9143938c350eca)))) (q (q (q (w 0x32346b6817f0306 0xd7c1bf472793a2 0xd241a28ac4986b 0x8441f686db09ce) (w 0x1cac38e87250e2e 0x176441784d6958b 0xe7443885bf1156 0x204019802f15c2)) (q (w 0xfc1af439d851a 0xa241bf8341073a 0x5fc0c38ac5003a 0x32c1468ab31ada) (w 0x7940ec82f505e2 0x274439381b50366 0xe762828c8d0ae2 0xf6e64683db1939))) (q (q (w 0x2224149855314f1 0x18e40d7c309035e 0x16a429285271956 0x1bec37386f70db2) (w 0x16244d5884313da 0x1cf439d874b0e9a 0x25b231cc7430e6a 0xd74393c7db1a46)) (q (w 0x2e4412d482f86b6 0x30c463c81c11182 0x32341268d170e3a 0xfc60a49d184e2) (w 0x61c4e88ac58142 0x67c417837f1ada 0x323443785050c72 0x30561ce8ce905ae))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c0e08ccb1409 0x27444d48c151862 0x33a4417837f04e2 0x14141ce8639033e) (w 0x61c16b8c8d10de 0x294438949d19ada 0x32345a388df91be 0x12fc3648d5a94a3)) (q (w 0x1bec1588c159086 0x1d843a88759037e 0xa1c6b681830ed2 0x68c674837f04e2) (w 0xe7431c89d114a2 0xb5c646886f0a0a 0x32661498a7898fb 0x14942ae8b311956))) (q (q (w 0x1b642d48a4f0b72 0x27b436486e70dee 0x32cc2ed84bf1086 0x1d5c3a8875f0eb2) (w 0x35b40c187690ece 0x14141ce8c7d0682 0x27464e88533191a 0xd745d886d11461)) (q (w 0x1caa63ec34106b6 0x2e9a64ec71d04a2 0x26a45628bb104a2 0x33a41bf8271193a) (w 0x35b463e8187033e 0x14141ce863919d2 0x274416b8c8d10de 0x1bdc4a5837e958b)))) (q (q (q (w 0x154c128884304e2 0x1da43b287571966 0x29440d18d6d0306 0x33a431c89d1158a) (w 0x21bc64682d7073a 0x32c625439d8a0a 0x61c0278cac9297 0x323406c8b4893a3)) (q (w 0x17b445c865481b3 0x1d041e78c9e8cab 0x267444286d31a76 0x61c13b84490ad6) (w 0x154439d8c8d0e22 0xe74492886f12da 0xa24309444989d6 0x11244d481a1133a))) (q (q (w 0x3c5c5444990de 0x5ac486825b011a 0xb5c0c3804f04ee 0x175c42186c90a0a) (w 0x3e2df861b10e2 0xd6c1bf82711ab5 0x26a40d08b950562 0x210c364800f0e22)) (q (w 0x1124674874d08f6 0x1cf439a839d191a 0x3544179400f90de 0x1cc42638641051a) (w 0x323439d800f1a66 0x32c17a400f90de 0x914224c1d91566 0x1cbc02788ce848b))))) (q (q (q (q (w 0x7044a5827908e6 0xdfc1388d171862 0x67c236824d105e 0x3ec05082ac8c27) (w 0x15aa442c0cb0a6a 0x1b2401a803716da 0x284421803f02a6 0x221413c847306c6)) (q (w 0x26a4417837f04e2 0x67c1228ce90c26 0x1124458461388da 0x916007824502fe) (w 0x3f2224cd3d0d05 0xea41568023058a 0x22c6065853508d2 0x2d1c22484730026))) (q (q (w 0xe74007861308da 0x9161228ce9191a 0x1da45e581051879 0x110c48248cf8fa6) (w 0x32c29a846701f6 0x1da40c188ce920b 0x68c482827908e6 0x32340078613048a)) (q (w 0x1f12007c39d08da 0x2c6438842459632 0x1c82309c73b0e92 0x1ac2122c7eb048a) (w 0x252c1d4819f0046 0xbd4234842903b2 0x184c12280cb08ce 0x26762368c7f08e6)))) (q (q (q (w 0x17fc54082a310e5 0x2f744d48925172a 0x26743a4873b1422 0x21bc0078c8d073a) (w 0xdfc1468a148bff 0x6842ff82890bea 0x1cec3a48a1117ba 0x21bc1ce800f133a)) (q (w 0x68c43645ff991a 0x10244c4833090db 0xe5c69c805907ae 0x267c1468bb1174e) (w 0x32c29a830d08d2 0x11b4436847304f2 0x138455343319352 0x11cc57087d3102a))) (q (q (w 0x32c04082790096 0xcc4189801d0512 0xc4e0d1846d007e 0x1f12198cb0d0fa5) (w 0x11cc3f5875b1422 0xc4c198c9050662 0x32344ce85ff0346 0x3c1ce846d10de)) (q (w 0x11cc45882448627 0x33a42368c7f0c26 0x1bdc6558600848b 0x210c4fb827504e6) (w 0x154c240858904a2 0x1cec3a4874d0e96 0x32343a187350e7a 0x1806138837e8bff)))))) (q (q (q (q (q (w 0x25441b18b7106b6 0x9e463384730382 0x93423689a9110a 0xcc40d184f119d2) (w 0x33a412285ff0346 0xe74236800f0626 0x30ca007c86f191a 0xbd40b581c11a52)) (q (w 0x1a8c054861b10ca 0x15b2122c4dd196a 0x1b24189c51d04ee 0x1d3438887471086) (w 0xbda198c86f191a 0x32c5ac42f78196 0x1ca4585872e873b 0x3c646884f030e))) (q (q (w 0x61c0278cd28bff 0xe7413c84730e5e 0xa2c11e8a050afa 0x934504882f06fe) (w 0x344c696486d833e 0x32c13c84730e5e 0x17fc236886d19f2 0x3c1988c8d033e)) (q (w 0x32345c882448bff 0xbd2122c5ff168e 0x4c436c0cb03be 0x28241468bcb08e6) (w 0x10a40fc86b090e7 0x2216065846705ea 0x221413c8473119d 0x2d1c122846d10e6)))) (q (q (q (w 0xcc4646824d0bfe 0x8f45024245801e 0x17fe417837f0516 0xc740e0820919ad) (w 0x17fc0da81b31862 0x13bc1988a51033e 0x91464685bf0c36 0x1122458c24d001e)) (q (w 0x32345a383db08e6 0x1cbc10489d087b7 0x6cc239831d119f 0xf6c0cf85ff04f2) (w 0x175c30d88b105ee 0x91427788710b7e 0x3c1988c8d049a 0x28241518b94848b))) (q (q (w 0xe2c2ae89da8663 0x164c18486370bf2 0x1b9c41d89390b22 0x210c364851d151e) (w 0xe2e1f08a6c8613 0x14dc1848741124a 0x794144837f0682 0xb5c4d481a10662)) (q (w 0x27b439e87350e86 0x1d343a385bf0bb2 0x190443b8d248bf3 0x159a31bcd330e62) (w 0x17e4277851d197a 0x21c436485d70c6e 0x1cec3a687471086 0x3c4378c8d049a))))) (q (q (q (q (w 0xa8c39345f9848a 0x24a444847279412 0x68c393801d0512 0x147434348779352) (w 0x21de12688769123 0x22c63b481831795 0x35b40c18b0b0ec5 0x21dc504828d1162)) (q (w 0x9340078245191a 0xa2461a49518bf2 0x245a4c4c1b50366 0x11cc4a8491787c2) (w 0x15242be839d04f2 0x22c41bf823f048e 0x2824393828d050e 0x3c12688771312))) (q (q (w 0xe7612285f90346 0x54a393c1df1861 0x28418e802b006a 0x24a418e495186b6) (w 0x2544393801d0512 0x267627781a31352 0x82430d805904b1 0x9c450289d18b7e)) (q (w 0x282439382c306fe 0xe74277899d1312 0x323412685f90346 0x184a122c245001e) (w 0xe764378245191a 0x17e62a982890fc9 0xe744d481a10662 0x1d2439d8c8d049a)))) (q (q (q (w 0xcc6007886f048a 0x1cc431b81050ca9 0xcc45ff874a873b 0x1d243a38211073a) (w 0x3c122886f0e76 0x203458c87288663 0x154c5e7439d8f9a 0xc4c31bc72b0c27)) (q (w 0x9c41ce88430d92 0x2b5c63f835d06fe 0x67c1268a090546 0x1c7436d872a8cab) (w 0x61c02783348fcb 0x9c40fa863705ea 0x1f9219ac8430d92 0xcd41bf83410626))) (q (q (w 0x31fc14688430d92 0x67c32a839d0bea 0xd043008bce8cab 0x154c42186db0d92) (w 0x6fc5d88ba70ffe 0x282414682a306c6 0x1b6c40647e5849a 0x1b6c40a499d8f9a)) (q (w 0x20645c04a158fa6 0x2e4c3fb846d072e 0x20040898309080e 0x1b6c19587dd0f26) (w 0x16fc2ec88710cee 0x212a528ca15133a 0x285452887cf0a3a 0xd04040804b133a))))))) (q (q (q (q (q (q (w 0x17d41bf828d007e 0x1f940f2801d0512 0xb5c0cf86551352 0x914007886f191a) (w 0x19043b146558662 0x19043b0499d8f9a 0x190614681bf174e 0x3234126887311bd)) (q (w 0x19545a38331001e 0x11b444283da942b 0x285443888df0bae 0x19541988c8d168e) (w 0x2034508876287b7 0x21cc42748858f9a 0xf6c0d18989049a 0x3c64686550662))) (q (q (w 0x1d9436d875690e7 0xdfc1a088730306 0x282414687e5050e 0x19541ed81a31312) (w 0x9140078c8d049a 0x25e440643db8662 0x9c442186c90cab 0x11cc17b82788fcb)) (q (w 0x21ce2a98bf485ef 0x1f9417b8bcf1076 0xd6c1bf8d4d04e2 0x1b240cf824d0e4e) (w 0x34aa3f2c8430dce 0x2e1a1cec39d0626 0x237e407880d0b12 0x1abc28e881d0611)))) (q (q (q (w 0x210c3738ceb0e12 0x14d405482791992 0x21c434582d705e6 0x353417b88df055a) (w 0x30c40fa837f0682 0x1bdc3f281b503ca 0x3234126819f1086 0xcc4007824510de)) (q (w 0x1af41ce42ad87b6 0x36442189ed0d92 0xf6c0078245191a 0x9c444840d9855a) (w 0xb0c1bf88b1110a 0x26245048727051a 0xf6c15680d90346 0x914646824d0662))) (q (q (w 0x2e4468d400f801e 0x6fa06ccc8d143e 0x32c18682f503b2 0x1dd42398c70848b) (w 0x1e0c06c89a9048a 0x1ccc3b9877b191a 0x15c4282877910de 0x1dc41e1877f0422)) (q (w 0xd2c4f840d9801e 0x1dfc06c874f098e 0x3c3b88c8d0786 0x934587832081b3) (w 0x1dc463c88ad1182 0x22cc0cf837f04e2 0x364437873319d2 0x2d9c32b4245801e))))) (q (q (q (q (w 0x254401f815302ba 0x9144d48bc30142 0xdfc13882510efe 0x1ccc646819f1166) (w 0x33a4007877110de 0xd2c57e424581b2 0x1e04122874f098e 0x3c3b88c8d01b2)) (q (w 0x36042fc877e81b3 0xc4c38a89a910ee 0x67c3c188430d92 0x21bc3998c8d049a) (w 0x3c06c877d0ee2 0x199448b8776848b 0x2824143828d06fe 0x1c543bf89891b02))) (q (q (w 0x176454d831312e6 0x16fc34b86c90dee 0x131c1a587831086 0x323412682450e9e) (w 0x1df43b8886f0e66 0x26da122c00f01b2 0x9343c1894505ee 0x9143c0886f0e66)) (q (w 0x3c06c877d191a 0x22241cd81d2801f 0x186c36486f71116 0x154c64886c51236) (w 0x138427587490422 0x323416b85051a8e 0x1d3439e87350e86 0xc3c1858b95045a)))) (q (q (q (w 0x21bc00783110e76 0x96c003801a81b3 0x6c40e2827503e6 0x17f432885930bba) (w 0x12041898a8f0b56 0x1b24373861b08f6 0x210c2df87091272 0x323406c87470a3a)) (q (w 0x1cf439a874305f2 0xc2c5ca822d0e9a 0x21bc0078311061e 0x32ac64c8a32800f) (w 0x1bdc2c485db0b72 0x6e4f686d91086 0x3660d88a331961 0xd1444485530035))) (q (q (w 0x16ac28e852701b2 0x11ec24086e70dee 0x1d2c2c489ab1086 0x1d0c17c8c8d000e) (w 0x8b43a6873d0e6a 0x1cec187830b172a 0x1e437800f0622 0x1d32007c27715dd)) (q (w 0x154c4fb401b90de 0xcf41b688ce81b3 0x67c09088dd06fe 0x716405831106ae) (w 0x186c0e28d3d09b5 0x21c42df86970bae 0x6c0038c8d1086 0xd5c6c38d728037)))))) (q (q (q (q (q (w 0xc4440587690e5e 0x74e6b18d72838b 0x60c0c381c50e99 0x6e003886f0036) (w 0x1d020e2c2a711b9 0x104425784b51836 0xa343a4857901b2 0x27b436c88dd150a)) (q (w 0xd5c0e2874b0b12 0x7ce4378007191a 0x9164e485f51385 0x157c3984251854e) (w 0x21bc00d8c8d03e6 0xc4c0e9871083e7 0x323412688430d92 0x21bc3a38745000e))) (q (q (w 0xab645d833a83a7 0x36463384b505d2 0xc6c542874909e2 0x1d2c2c488588587) (w 0xd5c0e242f78b16 0xd5c6c443099a66 0xc8418782c28643 0x1d14184874b0b12)) (q (w 0xd5c0bf81870e22 0xbdc5ca42c39a66 0x74c17c830b061e 0xd5c16187470a3a) (w 0x21bc64681f31a66 0x266a0e9c01b000e 0xb0e10f81f38242 0x364090803f1935)))) (q (q (q (w 0xbde14586d11762 0xc260ec82010a29 0xdfc17b823d03e5 0xc24126841306ae) (w 0x67c1bf8a8509e2 0x1a0a0f9c31106ae 0x35bc17bc12d17da 0x9440f984130452)) (q (w 0xc26646800703a6 0x6fc198c4c70ec1 0xe6e3688bb101b2 0xe6c10f82f71335) (w 0x9440f983090826 0x355c646800703a6 0xbde0e98311000e 0x2ec40df83311499))) (q (q (w 0x18dc39443099746 0xcc6081816b009e 0x210c34b8cd10ca5 0xf0e44a8258873b) (w 0x194a1edc761037d 0x278a2eec84f08e6 0x21ac2fa80a916a6 0x17e618882a71582)) (q (w 0x194e50282210515 0x1b161ab819f06fd 0x1b143b9c86d0bb9 0x1f9627783110ca6) (w 0x21660d982290639 0xd623f2c4ef0fca 0xa2c0dd823d0662 0x93418886c504e2))))) (q (q (q (q (w 0x210c36483110ee6 0x17e43f288710bae 0x1c00d81d305ee 0x33b2198c24d191a) (w 0x1b14138833512f2 0x210c364831106ae 0x6c17b85f90fca 0xcc41268c8d000e)) (q (w 0x110c07e433583a6 0xbd423381f90d62 0x177442780cb08da 0x74c1888331066a) (w 0x2a12198cc8d0036 0x24142a0433586ae 0x1ffc2bb846d08e6 0xdb45d186d11ae2))) (q (q (w 0xa340d18311050e 0xccc18e43598542 0xcd41ac837f06aa 0xcce0d184ef0622) (w 0x1b445d88b8d0ffd 0x35cc4d4836d1746 0xdfa1b6c2a1051a 0xdb4184835906aa)) (q (w 0xc4450482a10666 0x241400943098346 0x1b14427846d08e6 0xcc40d183090512) (w 0x27b437386f70db2 0x74c2fc83111086 0xbdc1268c8d000e 0xd546aa40138036)))) (q (q (q (w 0xc26017808085ef 0x1b144f18d0d0052 0x2b0433d84ed03f2 0x2a6420982511842) (w 0xcc60bf8311054e 0x1ca431b88590ca5 0x210c36481f309de 0x32345a386c504e2)) (q (w 0x4c19881870622 0x934003801b03a6 0x9e428d8a268667 0xa2400e80cb040e) (w 0x1b9c0df8acb03b2 0x1d8465988430826 0xcc40c18c8d03e6 0xccc17b824d0036))) (q (q (w 0x74c188801302fe 0x1b2405741f3800e 0x1d84421851d1ae6 0x323450488570ffe) (w 0x934003817f05ee 0x32cc1a08a30815f 0x2164362837f0eca 0x7cc27780af0512)) (q (w 0x5fc0c183310666 0x6c0e983110026 0x4e0038c8d049a 0x25b411486570679) (w 0x1b243bf856b0aa2 0x27d450f88430d4a 0x4c0038d83191a 0xa242098bc28037)))))))) (q (q (q (q (q (q (w 0x68c17b89f506fe 0x4c399801b0622 0x1b72003c86f000e 0x131c5ee401397da) (w 0x1a5c62f884f09b6 0x154c4ea401b9086 0x74e61487ea815f 0x7ce39d84750f89)) (q (w 0x1f3c3e98277015d 0x1c42057c73b0e3a 0xa6a198c4850626 0x1f243c487d317c6) (w 0xc72199c0190f86 0x6542ff81b312c6 0xdb608d817686b3 0x213c6a588c30951))) (q (q (w 0x249408d81790066 0x1c0ca836d019a 0x6fc01b8d3a8887 0x25b44ae85011106) (w 0xbcc17a82a303b2 0x213a2a0c4eb019a 0x19922eec44318be 0xa345ef8c7710a6)) (q (w 0x249406682f3133e 0x17742368bdd17c6 0x110e2218c5f000e 0x154428e88510f99) (w 0x2bc0c78bd7001e 0x1cec38e87d317c6 0x5e2221c4430032 0xdfc08d828b195e)))) (q (q (q (w 0xdb22eec195105e 0x299412e436d819a 0x1c7439582110236 0x17fe0c7884e8bf3) (w 0x23042fc89250c72 0x319c0e0836d0e16 0xb5c0ca85dd09e2 0x33a40038505049a)) (q (w 0x18e22fcc01b0886 0x1ca2329c18f0626 0x249426e86531a56 0x6541ac836d1a9a) (w 0x2444277800705ae 0x210c34b870b0d82 0xdb6221824d0bf2 0x213c2248331104d))) (q (q (w 0x1c2c488836d18be 0x35a42ee43318bf2 0x2bc199875706b2 0xcc400c871d0fa2) (w 0xcc6003824d0886 0x1bea199c19b0fa9 0x11021acc92517da 0x5ec0bc82ef0252)) (q (w 0x13ac2a08c6700b6 0x16c094817886db 0x1f1c0c581388883 0x6439d87570f9e) (w 0x334081892506b2 0x16c220817b02f2 0x66c199898906da 0x2b7209cc331000e))))) (q (q (q (q (w 0x62c601436d80b6 0x6439d87570f9a 0x33413c892506b2 0x77c22082f50152) (w 0x93419989890272 0x4e600383310336 0x77e00383330661 0x62c3b385db0ed1)) (q (w 0x2fb44928639109a 0x158c1c6898e86b3 0x29343b244439232 0x62c46b87670ed2) (w 0x110c2a5801313da 0xd641a0837f050e 0x2fb4492819b0c72 0x1d5c58987c68027))) (q (q (w 0x1cec3e887d306b3 0xd401480130032 0xdb40bc8bed0206 0x66c13c805b0882) (w 0x16c066817a8027 0x1cec1ac87d08887 0xc746a686fb0032 0x2fb40dc8103006a)) (q (w 0x1104277872702f2 0x2494009850500b6 0x93416b844304f2 0x66c0ef89890272) (w 0x1c61d8331000e 0x353c1ae88408027 0x5dc0bc82eb004e 0x654188830b0236)))) (q (q (q (w 0x77e2758d468273 0x4e60098139000d 0x2bc198c019109d 0x317c492884e815f) (w 0x11261bd801286b3 0xc3c49281df015d 0x4c188813918be 0x77e06689ac815f)) (q (w 0x2be2248007015e 0x2fa400c81df06b1 0x1c09c8449015e 0x2be009831105f2) (w 0x20404383c50049 0xa44208287004b 0x16c0bd817905d6 0x66c009830f0622))) (q (q (w 0x18d2057c007015e 0x1f443e987570b12 0x6c09cc0190e76 0x1c0ca82f902fe) (w 0x6e0098311015e 0xd745d380191585 0x46c0bc80271a9e 0x317c09c884e85d7)) (q (w 0x1c0ef892505d6 0xc3c188830b05f2 0x6e00d80af0026 0x4e600c8bdb0271) (w 0x66c17584431249 0x941438ac285d7 0x249402d81790052 0x6c17581390336)))))) (q (q (q (q (w 0x2bc003830b061e 0x110c00982f90622 0x4e003801b0336 0x350c67188351889) (w 0x101422b8c448037 0xf3c34b88e91192 0x311c254841109ba 0x310c45140af895e)) (q (w 0x1fac5e487e285d7 0x6c17587210eb6 0x6e26c86971192 0xffa0fec20503f9) (w 0x69c64342498492 0xa0614088d085d7 0xcaa1acc2d719b5 0x64196432b8032))) (q (q (w 0xca600c8328865b 0x21f21e2c0190bf5 0x1ffc5d243ff8032 0x1be27b806e8887) (w 0x23da224c1a91559 0x62c31a45418352 0x17e60d68bf08bbb 0x337a2fdc1ab125d)) (q (w 0x644fc463586ce 0x194e00c8c8e8c73 0x58a0c4c1ab0311 0xd9c30a41638032) (w 0x195e0d98c388c2b 0x1eca332c0191511 0x664450467b86d6 0x1c860ca89dc8dbb)))) (q (w 0x1e7a393c0191601 0xda442d475b86ce 0x1e7e00c8be48ee7 0x33722fcc4fb0bf1) (w 0x7b386d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979736741134342),(3,12282216495),(7,468422742912532497),(9,12483747887),(10,10035244966473973768199),(12,516155),(13,2698708711537370372523041273944282331483471894),(18,53198934889711963091353740),(50,12215107647),(51,1058449279075877039),(52,8966185102140568354862),(53,3167086949730206889318536343312767618132377617),(55,297137347494716228791800496162),(83,119309092487317),(87,36391957206551094692387428354064908310),(88,123615100178952994213257234),(98,118477903405421912725274630),(108,63778855813182),(110,381132868086438622484051445136945460723729),(132,61146942267377577070206518464080052258),(139,163425615864568328805763137542),(140,222849156487367541195838472198),(156,8929061886978221924408),(157,13208386729564038815782),(158,703177750965524787600633831443),(159,4464634533975779704857),(173,8707854096425366560916),(177,32989308600346),(180,5801308944721869720671272428625942),(196,247607957310063223078939590662),(201,108207863961089854363459622),(215,302343405468571769997891916100250750170841983794561048),(216,14905419600110310195234),(226,133603280773303),(231,10603716638),(232,10847144907794660253702),(233,1053959970750283865),(239,118209782218911),(249,963872585039945786),(254,15637610633),(265,1342104577880981547),(266,1342130966160048171),(267,1342130966965354539),(284,58830046494752),(289,842269349196808334),(290,1094501715594895538),(292,1941645),(296,133606166454455),(304,102816552321087),(316,1753174),(320,11745468561),(333,2454456318477280173355758757584913),(334,11289920813158069854226),(335,34456821090472030252523526),(342,6936818042712181391418),(347,12215115830),(351,127243722429311588778786836),(353,12550774941),(355,1094498968963571893),(356,102816753819818),(359,544757394026217246045731201164),(360,16443408573),(364,7896026206651471315096),(373,1819518574713471015),(374,95668182687790),(379,842274296999182481),(387,164713282643592123120496281013406914592793),(388,6493974575108024533128),(390,1094492919233421465),(393,1657391190238421009),(398,129207784276138),(399,8117553784115428565140),(400,68915671629080377819373713),(404,1414163272303001642),(405,1414163272303001626),(406,1414163272302936090),(407,100066296061983),(408,5906063392),(409,10671595665),(410,15772115101),(428,711652309847171095),(432,133056342933609),(433,98967590600824),(434,127008761364646),(438,111611168940177),(440,102816082641057),(443,119859250438202),(452,12470512451469747757074),(453,1094503916765896861),(461,73148645973654063342125118),(462,117658213662752),(463,125357010673832),(467,252565762575990229080561827846),(471,129207314825403),(475,62871485144761566481203340),(477,968390482211307670),(478,128108541436054),(481,153519073715405641344901922830),(482,1842006885835063326),(483,1094503917571219657),(485,128104380104841),(492,1486246157188956235),(493,810742502202245148),(501,1630361895557636173),(502,58830449238058),(503,15680218901995577753612),(511,11142315338119512449038),(518,1712272),(519,20106906160967088917620256356666966045),(521,12550856885),(522,123615100291544634567647238),(524,28522119216),(526,11677450286),(527,117572279118532840689778694),(528,12470404365078758055954),(529,282280555275775397087943393298),(530,12470512453668838203410),(544,120407261962385),(545,1035926882221416550),(548,30225285546890752019488808),(551,4243233078742872473638),(559,14564253847),(562,972895731106103367),(571,62476170260688123431504759353724174370),(585,986403780672577695),(589,940939005888303287318314573850),(594,990912328639266973),(597,990912328102273181),(608,15052993575241854238749),(610,1053962165746688062),(615,14832844956),(616,59380607975456),(623,481935743569494048),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,15705358563),(631,16242229475),(632,16242262243),(652,86445058993886516671143958),(657,13208413748962376736809),(661,13282196222757367775272),(663,8929210537655118815386),(664,15638003880),(666,968375087236792473),(667,126042102344528122318643231),(672,30225396254380090710122536),(678,1058470169796755610),(687,4161011741),(688,15906717868),(689,15906472108),(695,6936696433977169445009),(697,102816485294234),(703,1099011914909573335),(709,73450729890642175456633005),(711,103916399673407),(715,13724918087124272185396),(716,4464634531228745654297),(717,16443654356),(718,16443654324),(719,16443408564),(729,1026919682832416934),(735,3539006),(736,1751936541212688390),(737,1697916440328028202),(738,1769950939722170374),(739,1787965338231652358),(740,14315123789751604543522),(741,2312442300355490579888528234397714),(742,1823994135250616326),(743,1842008533760098310),(744,15089887040847405711394),(745,3449143),(746,2941239),(747,3514655),(748,3547451),(749,544998783004950588),(750,544999330344575001),(751,3514641),(752,3547409),(753,279249018239107086),(754,3547417),(755,1612355193965133911),(756,3547421),(757,3383583),(759,1585386921574793241),(760,963869287847886934),(761,2351166),(762,1094503364593860777),(763,14647165183078376472610),(764,4464639043075850993704),(765,247607957310063223079140941863),(766,14499591248083033849922),(767,48382672576529),(768,103366442352689),(769,8412701705241055862938),(771,3350823),(772,3187043),(773,3186987),(776,3350827),(777,1657391190507315248),(778,16624574905800796888285198),(779,2482238),(781,3547439),(785,118209916428351),(786,14315123807345938333762),(788,3187015),(789,18136064257745605194104854),(790,14832607381),(791,15772434587),(792,10588710351726105116694),(793,3547447),(794,463901001410535438),(795,111229809129357253850562576),(796,32438948806682),(797,3350841),(798,3121467),(799,12765561280205473407007),(800,460568102880753210468709171231),(801,208923114831932),(802,247606446115881701997610811420),(803,224308023312483),(805,14647165200672710262850),(806,3318099),(807,16443482301),(808,14942313105852063088706),(809,747786514375139103323181146126),(810,1657453321168666672),(811,1035927981665935533),(812,202317992099933),(813,27506272499037495259283487),(814,15052993570294320398402),(815,1504261106326790231),(818,777500098112323837167787278395),(819,3187019),(822,1558304301049856026),(823,4464630038625643888678),(825,10551929453568162258970),(826,2744382),(827,3514703),(829,6288294709540321106910483858055195),(831,2842686),(833,6174523424),(835,6979829808),(837,3514711),(838,1040456873416392902),(839,2170445636063307181963123487883281),(841,3514715),(842,481935743771099198),(847,6107414560),(848,120410617757883),(850,7181156400),(853,3022907),(854,124806986391724),(855,3449191),(856,534855084556336815274632355976),(857,16242221173),(859,36271648796553706417479720),(860,20106601885204116591857456178595725346),(861,1666398390298755122),(862,3416427),(863,981884784928833599),(864,3481963),(866,842274297200484505),(867,14630715485),(869,190225914224714),(870,28790456408),(871,13356541721272637874250),(872,1089970077414260853),(874,73448810996860160622166042),(875,4280162598437968642098),(876,3416435),(877,481918149437308975),(878,118208171548814),(879,14351864157160289329175),(882,133605831188693),(884,517946946456313882),(885,544999333566283808),(886,12359597770156563185678),(889,1094498966547349654),(890,247614305093047990156351782930),(892,63778923020380),(893,6174736446),(896,1585353940453818398),(897,50582501195790),(898,12323893270797368246344),(899,63778922676284),(900,3440702),(901,3473470),(902,48383209504782),(903,990879889623326868),(912,120407194837134),(915,11437499272096421175318),(927,409860003831472150),(941,11437526291494759424041),(953,11437373169657520209951),(965,279240771163602961),(973,12483674158),(975,11585037196439035723823),(985,10551929449170115747865),(1005,124806650757288),(1011,117570471193471488694116358),(1036,1094495120471548102),(1037,196819561537603),(1038,196819561537571),(1039,125359158403281),(1040,91276186993368266130579473),(1041,3383655),(1042,13245041493941697167374),(1043,126454038577241),(1044,1035911485299957849),(1045,3449209),(1046,788217906391629969),(1048,1094503917638443206),(1049,1026940026482163865),(1050,34760011924706101771370518),(1051,544992183519019033),(1052,544999332492279840),(1053,1693419988130259032),(1054,8486484160886587252763),(1055,2892063),(1056,1094476426558980268),(1057,3383358),(1058,414381199000584218),(1059,102816283861146),(1060,544999332492329016),(1061,7181500478),(1062,50583440965664),(1063,5906087968),(1064,133606502392039),(1066,3481959),(1067,8412557571359201657000),(1070,1026940026280878283),(1071,58829979385870),(1072,1612355193965133894),(1073,584376615431939793531317059724),(1074,3547423),(1075,1058448728514674830),(1076,91277699689437103546294314),(1080,3506238),(1081,1089999760805240941),(1082,8670739917045080899614),(1084,193519952273425),(1085,10551947470165694996494),(1087,747772005199160331514836926478),(1088,819754099772031030),(1089,968374535870169230),(1091,133605830893746),(1092,1711434386102509621),(1094,118211527385238),(1095,544994385696702502),(1096,66527366201392),(1097,129758144102575),(1099,102266998014131),(1100,4464630030376085225497),(1101,127008761110703),(1102,125356742115481),(1103,209463139827744),(1104,968361891486441614),(1105,3394597274164025098262),(1106,129204428857486),(1107,886438216774206823657403367454),(1108,119857237393501),(1109,3514721),(1110,3481935),(1111,2744623),(1112,837755300651352095),(1113,851272699154243614),(1114,3383643),(1115,3394610785512663367712),(1116,3416379),(1118,1558304301049438237),(1119,539769061058762446553242501160),(1120,3481903),(1122,129206173704365),(1123,3449175),(1124,3383639),(1125,100063410806838),(1126,279253966913945622),(1129,117659958714422),(1130,100067236364351),(1131,3416445),(1132,96218006151322),(1133,16309330098),(1134,12617998514),(1135,114856882141490211782967356),(1136,96217939001494),(1137,102816082550934),(1138,1062978718233223343),(1139,1612380482799722594),(1140,3383631),(1141,299616552599068435315392135216),(1142,986391685037899935),(1143,3416411),(1144,27808651554922487624187926),(1145,2744607),(1146,31435871735624143372337174),(1148,1044962120432017583),(1149,8929260079443331440723),(1150,1612355193964904486),(1151,8412710711340798935190),(1152,8633787858466026315806),(1153,127005338452137),(1154,65289927187904618030137497),(1155,66196252509633430609363084),(1156,16309330130),(1157,2809918),(1158,279240771163570190),(1159,2028404386284037918960722901221407),(1160,3481969),(1161,103367622207080622914215958),(1162,117659421843502),(1164,15906513068),(1165,3383659),(1166,396364600662482975),(1167,1526756559844163590),(1168,101717040799896),(1169,981884786002575423),(1170,14362542169),(1171,3449203),(1172,792727553399988360),(1173,486447589735399466),(1174,3383667),(1176,716158662750707862),(1177,968361341596418201),(1178,8486484158686758821927),(1179,36574286205940421083152432),(1180,544992735422562360),(1181,102816753819802),(1182,4464634542225271259192),(1183,247613398103517356855681761286),(1184,3652689537967054798854),(1185,1693419988129865753),(1186,86869271273502),(1187,36574286205938771480215602),(1188,91277847263391892178780174),(1189,534855083523314635301201322128),(1190,119308287082633),(1191,121510196510876),(1193,133051511119902),(1194,5829855740959857762334),(1195,4464634533975712595993),(1196,13208332681419566800943),(1197,208914994790429),(1198,15772434575),(1199,4464575987180556722193),(1200,96216797241383),(1201,11476926623),(1202,193522167414857),(1203,96218677321870),(1204,13355929156955450859567),(1205,299616854609000257957973581858),(1207,57128091413444193608278040),(1208,7416487435123968778406),(1209,208914390679612),(1210,846824135369770947384649113646),(1211,1094495120404332698),(1212,24696938544),(1213,96768768606367),(1214,1026942225639637192),(1215,8966144560948835467414),(1216,100615380688935),(1217,1026942225236975816),(1218,87971601801366),(1219,13872496542762007986201),(1221,129204361674894),(1222,1914089222441615402),(1224,1612345298024849446),(1225,779210707002671252),(1226,87971601793169),(1227,111613048217770),(1228,1094477526070542490),(1229,102815948423322),(1230,69520097519254217817325599),(1231,1094495120471548054),(1232,127006881423399),(1233,1693419988130259000),(1234,96218677125262),(1235,4908925025725567396295265016414358),(1236,101166680875153),(1237,544998782736515128),(1238,10738720918),(1239,279240771163602966),(1240,50033282596926),(1241,986391685037899933),(1242,247615514018863101733507317766),(1243,544999333499174974),(1244,14765744338),(1245,50583441063950),(1246,199018786078794),(1247,851280396406726710),(1248,396364600662294550),(1250,247615514129579597174357114886),(1251,262474119626695491017844785186),(1253,19260964896),(1254,3246906197744044687374),(1255,10551803340134145040406),(1256,770149624362426399),(1257,190221619118106),(1259,716156463458951310),(1260,1099011914909311159),(1261,202317388111945),(1262,986376289995956366),(1263,48383478251552),(1264,133604757151925),(1265,1094503914618151066),(1266,1585333595462172697),(1267,10551816850933027127313),(1268,396364600662540310),(1269,806203161198420015),(1270,3407934),(1271,48382672633885),(1272,58830046609468),(1273,50033685151776),(1274,103916399476766),(1275,63778922922046),(1277,1035946675981140168),(1278,1094501713648107550),(1279,486437142294429725),(1280,1540347076943732758),(1281,1040418382992457758),(1282,129207784317098),(1283,1058472918575866025),(1285,1022416083339305128),(1286,9039940540592490430638),(1287,15975159621249294188566),(1289,133605831114962),(1291,1585355590124380190),(1292,129207784308911),(1293,22415990798),(1294,129204361674911),(1295,711647909250457630),(1296,846817485871673480282282582086),(1297,8458680984928181307452740560707666),(1298,129207784677578),(1300,1540278906819895321),(1301,522468140215926816),(1302,990912328102273183),(1303,120960977617099),(1304,63778855567420),(1305,32946327961798488759795746),(1306,24696938600),(1307,120960976511003),(1308,118761684885527),(1309,12765664862997775114269),(1310,12416393279),(1311,127558852821031),(1312,101166882226237),(1313,972895731106177177),(1314,1094504467595583690),(1315,183624683593798),(1316,108206830817305543899406434),(1317,544998784078938174),(1318,1711434386572664924),(1319,1693555778151940137),(1321,123624987795925331175727122),(1322,6420192083717357158428),(1323,8929206035155875692742),(1324,1666456664482406450),(1325,896335087443214807461178212459),(1326,120960977158287),(1327,990912328102043805),(1328,129207382007962),(1329,129207382007965),(1330,87971601793039),(1331,1711570176325812269),(1332,120960977182795),(1333,13872496538914858442840),(1335,940924499295048782534463029291),(1336,222108463186019),(1337,120960977551517),(1338,1026924630433398941),(1339,6774587281134452704859812604198978),(1340,549957784193497929607120731413282958934050),(1341,127008761258150),(1342,133053592027315),(1343,1089973926376063130),(1345,103366643761309),(1346,129205234262173),(1347,63777781825596),(1349,122406174417886809864421391),(1350,129205167038618),(1351,24696913997),(1352,8929264583050610270409),(1353,916142128071780891859564265587),(1354,120960977158219),(1355,111838699131638170830815314),(1356,1094477526137757862),(1357,193524852269086),(1358,120410617364555),(1359,1026942225773822109),(1360,8560329705972183711912),(1361,1504321037227180175),(1362,12323397936965664063638),(1364,8929070911221921120426),(1365,47833453682713),(1367,522480785270915134),(1368,127006881423459),(1370,120406858768467),(1371,87971601760283),(1372,58830852161624),(1373,12416573609),(1374,8412701700842472407194),(1375,53199119357155448965939336),(1376,73450729886136926427529384),(1379,1837523629790265410),(1380,13208386729564038815814),(1382,193520220741649),(1383,59379533873184),(1384,8412701696994047139994),(1385,1666395090622799925),(1386,1711434386572542012),(1388,10551929453568162258958),(1389,1026942225639629000),(1391,103916332564659),(1393,59380607942688),(1394,193522167373856),(1395,133055538471123),(1396,1040456873416532166),(1397,693273019548548698589418889223),(1398,57180779053088),(1399,57180510617632),(1400,12618090910408166268950),(1401,12618090910408166268998),(1402,202318260527152),(1403,4464630029828477083673),(1404,6678442016945235722380),(1405,101167352037427),(1407,12550660253),(1409,3039294),(1410,36574323072387726801436706),(1411,1693419986250702873),(1412,133605361377451),(1413,66527366414398),(1415,1067450430144184464),(1416,127008962789574),(1418,12323465473368961916942),(1419,3357703783264471457818),(1421,819743103312715800),(1422,1058448728716075162),(1423,544985586851905561),(1424,1094503917571219669),(1425,124807925784691),(1426,1044962122311000233),(1427,1094503917571096746),(1428,6107627582),(1429,1711427238203187229),(1430,120408268603551),(1431,1558304301117038618),(1432,36574027906474746008993826),(1433,12214255646),(1434,1630361895557619754),(1435,1094478076094881962),(1436,14021110829615795740764),(1437,1040428282691272873),(1438,120410617364623),(1439,8412544056711290527897),(1440,94909310897861870102708271),(1441,101716369547318),(1442,125357010518173),(1443,86871888756769),(1445,8633616709034795565088),(1446,1914089222441812010),(1447,7896026205551489368087),(1448,6899906535768877908119),(1450,1094498968359354550),(1451,1711431637256339501),(1452,126458267320470),(1453,1094498968963571890),(1454,8966135553749580988598),(1455,1089973926376104090),(1456,1040432681274695830),(1457,1040455772025569454),(1458,6826015962937036996744),(1460,8523422700980582056135),(1461,837748699420827695),(1463,1878064824006098994),(1464,279249568330498086),(1465,11437499272096421175334),(1466,102815747023002),(1467,13060772240176380764199),(1468,1693419988063158328),(1469,1040450275608436886),(1470,120410080493661),(1471,133055739773139),(1473,1414162722278776874),(1474,71335035919336430667890831),(1476,133053592060083),(1479,129207784546474),(1480,86871082655759),(1481,183625354764302),(1482,810742502202212376),(1483,279249017567961110),(1484,12617969311018801094687),(1485,62871706577752443885592712),(1486,409868250168664090),(1487,19949416053143706691321862),(1488,1089968428347703312),(1489,1089970077414260850),(1490,125356406612143),(1491,837768498281513018),(1492,986391134678106271),(1493,981886985562701887),(1494,117657945710681),(1495,96768768688283),(1496,1053941280395296874),(1497,837769597994262591),(1498,102815075917974),(1499,103366643802266),(1500,102266796490815),(1501,103366643761311),(1502,846779546095444138),(1503,133055739748507),(1504,465521978694990563564387024926),(1505,810742502202261534),(1506,1094473677444317352),(1507,36574286205935472542711858),(1510,1094503917638443174),(1511,1657391190574424112),(1512,981870484633411611),(1513,121510666354899),(1514,6715425585332479049791),(1516,65893320042388783750176790),(1518,85772108242972),(1519,119856968712281),(1520,8486484121854260568154),(1521,102264782659642),(1523,102266795712559),(1524,8486340027009632518200),(1525,6863008549519725232191),(1526,14631010397),(1527,3122240455364105195389350213347628507411390471),(1529,183625623232582),(1531,1089950282781990928),(1532,1089990964712218714),(1533,846779545021571226),(1534,103366643679391),(1535,517972787932389418),(1536,100066228953135),(1538,34760011924705549868072985),(1539,8486321992267675230262),(1540,4966563854),(1541,819750799357239312),(1542,1094495120403939471),(1543,247615514129579596624601300998),(1544,7969961829223346978968),(1545,58829979500558),(1546,36573437435011906268430370),(1547,102816149790865),(1548,981871587366625310),(1549,990912328639144093),(1550,13355929156955920621615),(1551,119857371389982),(1552,133605830852786),(1553,13208337187767973240879),(1554,31133049867798943399010318),(1555,1670892643272114214),(1557,1089954680358510679),(1558,11812593830),(1559,1058472916629209118),(1563,86871619870750),(1567,968376736504078478),(1568,102815008735374),(1571,115459191160925),(1572,109412682432649),(1573,534855083523247076908274466960),(1574,819754100107386934),(1575,65288783476248604570755208),(1576,10551816859179431485462),(1577,963870386016215063),(1578,34759975017706602023329818),(1579,183624280449031),(1580,8633913996085943459883),(1581,481939041164967978),(1582,96768767614991),(1583,85772108693537),(1584,1925349),(1585,711654509138894875),(1586,11812593819),(1587,127008760987814),(1588,193522167414809),(1589,4243233078743140909098),(1590,1035926881885814886),(1591,247605237042488134778759692312),(1593,87971601817742),(1594,96218006151325),(1595,193528677466144),(1596,3473467),(1597,103365905481785),(1600,8154384211972057055372),(1601,23623065632),(1602,777516413555760094553181634604),(1604,16443654361),(1605,539805937133561809179447034001),(1606,10603716655),(1608,1630361895557357615),(1609,56826413437437686773571754),(1610,133603213631661),(1611,1099011913835569335),(1616,123617129618052973334986786),(1617,87971601760401),(1618,3383355),(1619,73146875104243433854066857),(1620,129207784399023),(1621,1824012830908153922),(1625,1089956879851757596),(1627,129207784661162),(1628,6126025544605040431963892701560870),(1629,193522167259168),(1631,127005875372207),(1632,103366643802269),(1633,222109000056931),(1634,10847144907794660253719),(1635,12618523254323059023903),(1638,208914994651196),(1639,47833655017494),(1642,279240771163570193),(1644,819741997224288271),(1648,15369650290),(1649,1089950282311655439),(1650,119856431865872),(1651,98410317701146),(1653,206716307021912),(1655,16617195854582279560451134474103775238),(1656,66497856833787026402918545),(1657,53198971783200660266270860),(1658,6863008500583537827867),(1659,66196547657538609962229900),(1660,65288783485260751829147798),(1661,55616823422429918951276689),(1662,1094478076094881946),(1663,111829881506892948957519927),(1664,128657491050589),(1665,837755296490463263),(1666,108203104088588605979025455),(1667,113647956303820502168436764),(1668,13872987473606244515896),(1669,127008761061545),(1671,1040455770951762088),(1672,950318351422021694),(1673,15771566173),(1674,837748699420696607),(1675,99517682008208),(1676,837756396002205711),(1678,102266796621887),(1679,100067236380735),(1680,100067236323391),(1682,1288061931101593622),(1683,125903745327135),(1687,409860003764289553),(1688,6641625096038660710431),(1690,86871888822305),(1691,981886981401468955),(1692,981883686357368922),(1693,1094503917571096749),(1694,10469965917),(1695,86871619411985),(1696,86871620321313),(1698,91281942809888468580556838),(1700,981868291314917409),(1703,56826155070416369027842188),(1708,8929075406574271570034),(1710,981888633891168346),(1711,48382672625689),(1712,1094503914618151085),(1713,569521333742904006832557506705),(1715,8966176086145354850458),(1721,842274297200484497),(1722,1504321037227180046),(1723,1504321037226139662),(1724,129207784521915),(1725,544992185666748472),(1726,8117414155484147122321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571129 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30923eac36b172d 0x2fb400d47e586ce 0x20be019852e8037 0xbcc0b883750675) (w 0x256a429c37b054e 0x2ec436883db0aa6 0x94c26f872a90b3 0x14bc1e7840500a6)) (q (w 0x4c429839d015e 0x249426e869711d2 0x5fc0ca819b0332 0xd92057c0070152) (w 0x5f2129c4f105de 0x8a412984df8062 0x214c1ba833b067a 0x16f2129c0070026))) (q (q (w 0x216e5a585bb10e6 0x8a405780a90035 0x6540cd8375067a 0x94c0cc892502fe) (w 0x137c003801310a6 0x4c0038375067a 0x6e0038013024e 0x2ff446b834110b5)) (q (w 0x31c49284dd0d32 0x1c0938bed02ee 0x2fea057c01b0026 0x5e2129c11d06ae) (w 0x2ed226fc12b105e 0x2bc417cc5f018e 0x4c003825309be 0x49c4ca40af8036)))) (q (q (q (w 0x4c00380af10a7 0xd0432140af8036 0xcc5fe88d70a96 0x249426c86990452) (w 0x2fb40bc8177018e 0x1c00d80af024e 0x137c129882f0026 0x214c00380130036)) (q (w 0x6e00d8013000e 0x2b0409389e30be9 0x93400d82a704a2 0x2102057c013000e) (w 0x2bc00d82a7192a 0xc45ba401b8026 0x5cc61f40af9106 0x4c00380af815e))) (q (q (w 0x3340098bb50036 0x6fa003c0070036 0x147457740138482 0x1c740c7873a8037) (w 0x40c53283fe8483 0x23bc36c8a2284a3 0x16a4283857484a7 0x2324496882b15e6)) (q (w 0x141e20d86f70dfa 0x1caa2bac125108d 0xd8a2fac21104ee 0x2e8a321c35506a6) (w 0x26ca37ec35506a6 0xd6c1bf482f86ae 0x216e123831c90a7 0x138c0e08afb0dad))))) (q (q (q (q (w 0x19be33785890aa6 0x34e442c84730a0d 0x110c2f886d11746 0x2052283c2a104fe) (w 0x24dc3ff42398472 0xa3442b86b3100e 0x1f3236bc8571006 0x216600c801b8036)) (q (w 0x21643e2c4730f89 0x67c5d648598032 0xe760bf839d109e 0x170a435c2230671) (w 0xd822e1c55309c6 0x237a436c9391356 0xa6c3ab486f8696 0x1f243e187890e3a))) (q (q (w 0xc72439c0190fa2 0x341a43bc355044a 0x21f642186e713de 0x16f42dc84bd1965) (w 0x213a441c5b917f2 0x239c178488582fe 0x222e364828d1046 0xa9c27684131841)) (q (w 0x225613b87288827 0x154c4b98b7d1105 0x154c28e85669107 0x1fd420886a09177) (w 0x1d8c2c488bd0af2 0x24b448888bb101e 0x220c37b86ff116a 0x110c3098bb0901f)))) (q (q (q (w 0x1df2309c28304e2 0x9fc3094883914e 0x16ac28e8c6c8c27 0x1aac30948a78da2) (w 0x184e13f8283174e 0x154c475888b179d 0x1f342c484e30a3a 0x222e00c87d10f9e)) (q (w 0x1d8a442c8271109 0x1f32437c7cd10de 0x643e887cf0cde 0x273c1ae87648cdf) (w 0x1d9245dc7cf1762 0x1f3c45d89cf06b6 0x7040ea88831096 0xbcc17880a9019a))) (q (q (w 0x16fc432851d1712 0xd0433787090d5e 0x210c37b88df1107 0x1122337c3410cde) (w 0x142c29d8bcf03ce 0xad4411891b1222 0x34244a386e70dde 0x154c271893d045a)) (q (w 0x1f345d385890a3a 0x643e887c90f9e 0x1f1c45e8756845b 0xb1c45585ee8893) (w 0x25e456783630da6 0x154c138827f0506 0x15b44b585668da7 0x147440d881d0b56)))))) (q (q (q (q (q (w 0x147424286ea8ddf 0x1f443e6873b0b12 0x22ee0da8ca69037 0x32fa45ec42d0945) (w 0x23a458a48c38506 0x233e63b869715da 0x26da45dc30f1175 0x23463c1877d039e)) (q (w 0x1f4a43fc87f0efd 0x179a42cc01910b2 0x6c3e945e789c6 0xd0410483288037) (w 0x17c4239836291bf 0x1f163e287d291cf 0x10440e08c270af5 0x14d423382f5051a))) (q (q (w 0x138c28e80cb0622 0x1f443e687cf0e76 0x1d241cb8ac891d7 0x3340cc84690e96) (w 0x138c0548a4891ef 0x1ccc3a58749139e 0x23f248bc46d17ba 0x11a417a83970382)) (q (w 0x3352497c0cb0622 0x1c441cb84690152 0x245c27181a10a12 0x24bc399874b0e92) (w 0x5fc236851d11ee 0x1abc43885d7090a 0x143a284c0190e12 0x10441cb857b1302)))) (q (q (q (w 0x2952287c46708d2 0x5fc37c86eb098e 0x14742c485530e23 0x1eb43d387ab0f52) (w 0x8a42a448f7800e 0x14742c487110aa2 0x1c3d687a70f56 0x1d4a47bc4ef11ee)) (q (w 0x5fc0ca82ed081e 0x245e3ce87850f46 0x144c39b83971555 0x1bac3a9851b033e) (w 0x1e8c20e817f0536 0xa6e2c4879d0f0a 0xab2207c4c7081d 0x24b42bb8913051a))) (q (q (w 0x2d434b84e11192 0x1c6439b84dd0536 0x103c3a981a1033e 0x1eac2c489170eda) (w 0x10743d187850f3a 0x9e400389150f5a 0x23dc1ba817f0636 0x256c0cf87528537)) (q (w 0x19c424288d70e6e 0x144c1cb84070e1a 0x154c38880510a36 0x16240bf84f10f52) (w 0x269a338c7ad0f56 0x692388c2f503b2 0x19c438880cb150a 0x1db41bd83750e32))))) (q (q (q (q (w 0x1cdc242840e8ce3 0x19c40d081a30ea6 0x1e143ce87ab015e 0x1c3d6841d0f46) (w 0x7140bf88f70536 0x137c4ba40af86ea 0x61c26e429b9192 0x103e0c1840e8ce3)) (q (w 0x1cdc1888d630d89 0x103c3a986eb030a 0xa6c3b686710e32 0x20ec37386f11156) (w 0x9e405787a70a3a 0x1e143d287a3122a 0x1eac2c4841d0f3a 0x2a5a14dc0070f5a))) (q (q (w 0x1a6420d892d04a6 0x135c3d086a90d2e 0x57c17684df078a 0x10743d5827905ae) (w 0xbe430042538a0a 0xb5e0c38839159e 0xba446489130559 0x1cdc63386e7016a)) (q (w 0xbe4188830f0b5a 0x154c16b87190642 0x1e9418d84f10f52 0x103c3a983570b12) (w 0x1e8c3c2879d0f56 0xd5c54287ad083a 0x94c3b6840f0ea6 0x1e743d585890536)))) (q (q (q (w 0x1eb420e87a30f0a 0x2bc13c8007122a 0x154c54287a8816b 0x1e94190871905ae) (w 0x77c3b687ab0b12 0x2a4c3d0425386ae 0x4fc49684af096a 0x16b439b86e7030a)) (q (w 0xd5c12982f90622 0x1e143d1840f0ea6 0x1db43d585890f3a 0x312209fc41d03be) (w 0x33e407f84690642 0x1cdc0658311120a 0x1e9409f846d090a 0x2bc05a80070f5a))) (q (q (w 0xe340038068815f 0x278c01b854b0ac6 0x2bc2098d610452 0x1a605782a7048a) (w 0x1e6a057c28906fd 0x2342034c069000e 0x1e0c3c0894508e6 0x4fe1118370816b)) (q (w 0x4fc034812711b1 0x1b5c405424580d2 0x28141bf425390ae 0x2eda14dc877044a) (w 0x141c11c42ad825a 0xa0c1568bed10d6 0x8e65a3837f04e2 0x88c6168baf16a1))))))) (q (q (q (q (q (q (w 0x91411c8373055b 0x1a4277813f0536 0xb5e1428c168473 0xd8a11cc0690472) (w 0xa84138827f0dae 0x1e3c3ec840e85db 0xf6c473839b09e6 0xd541cf86431746)) (q (w 0x75415082ed06fe 0x2d411c82f505e6 0x1a4277813f0536 0xce205ac279048a) (w 0x94c11cc2f104be 0xdfc138827f0506 0x13bc14d80b506ae 0x229a05ac069027e))) (q (q (w 0xd8c5d88c6d0b86 0x324c10482191746 0xde4187836f00ce 0x2d4122c2f90616) (w 0xd545e240b580d2 0x2a640ea88dd06a6 0x162c42042ed854e 0xbb615382ed06de)) (q (w 0xa0c11c829b04a5 0x13bc138837d04fe 0x203a11cc37f05da 0xcc3218bb1051a) (w 0x9ac5d781d505e6 0x27d41118c2d055a 0xdcc1ab835306aa 0xa6c0ef82390682)))) (q (q (q (w 0xbb405a84ef027e 0xbb412240b580d2 0x2e9205ac069016a 0x76c1788cbf0542) (w 0x1ab410c8c92827f 0x13f409f837906de 0x2d603480b51136 0x4fe00c888b0fa5)) (q (w 0x281211cc9791029 0x254c4684245844e 0x2bd432a4253986e 0x1c2c48882390537) (w 0x13bc1388245027e 0xd8a09fc069016a 0x916141827f0c26 0x21c400c8af50f99))) (q (q (w 0x115c344868b1222 0x1aac11c42a188e6 0x2a420882a10fa6 0x91415186f30b0a) (w 0x1a413880b504f2 0x6a11cc4ed027e 0xa6a00dcbe30482 0xa6e138870b1222)) (q (w 0x1cbc3a68d3f0da5 0x6c00c829b102a 0x8e40ef8245061a 0xdf413880b509da) (w 0x8e609f8069050a 0xd8c28e841918f1 0x9c41518ba70886 0x73a122c28304fe))))) (q (q (q (q (w 0x1c7400d8187018e 0x317a14dc01910b2 0x572150c0c718e6 0xbb60ab82ad8052) (w 0x135c25782a1168e 0x10442c182d3109e 0x21c434588ab08ae 0x9c414d82a18152)) (q (w 0x98c179828506fa 0xbc412f831d0fb6 0x8e405a813f048a 0x11cc034828304fe) (w 0x1484519429b84f2 0x11bc238856b0ada 0x6463c82a11222 0x1e5c3f088110fa6))) (q (q (w 0xc743ed82b10536 0xbcc178826304be 0x9c405a8279048a 0xa0c142827f06fa) (w 0x98e11c813f00d2 0x1abc41388290a15 0x344c14dc709109e 0x350400d80190d06)) (q (w 0x70412f831d09c2 0x77c122853505e2 0xa1409f823904c6 0x1a4138837d04fe) (w 0x67c439401b816a 0x643e987c51036 0x67c69e413f82fe 0x137426d8239924a)))) (q (q (q (w 0x5fc43888ab073a 0x2864475413f827e 0x162406b86eb08da 0x1f343e8881b0a3a) (w 0x1d1a06bc4ef0fa6 0x1214284886f033e 0x235c09f817f109e 0x91605a801913da)) (q (w 0x91212fc46d109d 0x4fc06b84ef1432 0x1a400d837f02fe 0x138c2874245816a) (w 0x30b450c82ef102a 0x204440b884f08da 0x1c2436c86af048a 0x1a406b801913da))) (q (q (w 0xdfc09f84ef02fe 0x1d5a122c0b50036 0x1f0c3c487d1081e 0x21f4131c0190f92) (w 0x2f8c13142a1924a 0x97c23442638032 0x1c24357850d072e 0x30b40e082ef04c6)) (q (w 0x22c44ce851d0542 0x6840cd81a304a6 0x5fc034828d048a 0x91605a801b06fe) (w 0x1f4a11cc2390d05 0x142442742a19036 0x6405a813f02fe 0x205c5ff88148643)))))) (q (q (q (q (q (w 0x12c13582090642 0xa8400c890d110a 0x14d406682531432 0xdfc0bf8069027e) (w 0x2a427780b50036 0x137209fc24505e6 0x21c42eb88ab0a32 0x6413187d28543)) (q (w 0x66c0d182530542 0xbcc054813f0342 0xdfc0bf80b5048a 0x15445c2413f8036) (w 0x86c488826b0ace 0x13745d3851d0d3a 0xcc4122c7cb0f9a 0x213a129c47302fe))) (q (q (w 0x8e63e980190472 0x94e0bf827904a6 0xeb421483bf0d61 0x2f8c2348467033e) (w 0xbbc0bf824508da 0xa8c61681d504a6 0x2d400d837f027e 0xe4135424580d2)) (q (w 0x22144478d0084c7 0x15f45f68a19033e 0x11a4233899f072e 0x5fc427868308da) (w 0xbbc0e082450032 0xa8c61681d504a6 0x6c09f80b506fe 0x20fc43d424580d2)))) (q (q (q (w 0x25fc3c187fb1906 0x9ac5d7804b00c2 0x202c3e983630436 0x7541778253048a) (w 0x1a405a82a3185a 0x4fc00d837f02fe 0x1bac4888108848b 0x9ec28e869d11ea)) (q (w 0x1e243e6871d09ba 0x11cc00c88590f86 0xdfc0bf80b5073a 0x70417980a90036) (w 0x8e413c824505e2 0x6c1bf817f016a 0x161c41181928213 0x147443c86eb0d2e))) (q (q (w 0x1f3438e873b17c6 0x2d6c5ec41938032 0x213c14d8c3709c2 0xf844bb41938326) (w 0x1fec5ad812309da 0x64c3e987830e7e 0x42429a80cd034a 0xbcc17880a90382)) (q (w 0xdfc0bf80b5048a 0x2f0a066c13f0036 0x42615182810c82 0x42417981a301a1) (w 0x6840cd8c2d03aa 0xdfc0bf813f019a 0x34603480b50036 0x640e784490f9d))))) (q (q (q (q (w 0x136c34b88b51086 0x9ac1138b0917da 0x6840cd80d100ba 0xdfc0bf813f019a) (w 0x6e05a80690036 0x15442a988930f9d 0x147434e89110ace 0x33600c87cd09ba)) (q (w 0x9e423980b5109e 0x346034801b06e6 0xd6c0df81d51859 0x643418d3d06ba) (w 0x2d4068880b0fa6 0x346034801b06e6 0x7544598d27037d 0xd741ad8c2d0213))) (q (q (w 0xdd44bd80d1168e 0x4fe034801b06e6 0xdcc09f833101ad 0x64e03480b50036) (w 0x252c3a38a191105 0xdd40c9846d090a 0xdcc09f84ef1176 0x64e03480b50036)) (q (w 0x202c3418b451a79 0x22ec06b80190326 0x6c1b980b500d2 0x33e462540d7827e) (w 0x3342368be30196 0xdcc05a80690032 0x33609f801b06ea 0x2c241358baf1819)))) (q (q (q (w 0x6962ec85368327 0x12144a5869f0e81 0xdd4066884f08da 0x35c0c98c2d03aa) (w 0x1a400d8373027e 0x1a8c0d28698819b 0x1fec3e987831906 0x2d406b8193019a)) (q (w 0x77c03483730682 0x33600d8375027e 0xd6c065810905e9 0x3345a38d4106ba) (w 0xdd4034813f03be 0x11cc42740cd8036 0x42602e88a481af 0x42405a866f00d1))) (q (q (w 0x6c1b980cd01a2 0x8245ff413f80d2 0x174084826b102a 0x4fc40888170fa6) (w 0x6c1b980cd016a 0x6434f413f80d2 0x941868ba71a72 0x1740c9826b0056)) (q (w 0x30b40ea813f0502 0xdcc1ba80b501a2 0x34606680690036 0x2af43ab8bd102c5) (w 0x21c2058393167e 0xd401c802b003e 0x25bc13582091252 0xdcc1a0828100ba)))))))) (q (q (q (q (q (q (q (w 0x4fe0c1818506ea 0x4fc0e78b0b0ef9 0x4fc3c1827908e6 0x2d44bd8c2d03aa) (w 0x1a400d837306ea 0x14d2068c0d1019a 0x9ac01580251712 0x30b40ea837500ba)) (q (w 0x44c0b1413f86e6 0xc345e18ba71a72 0x9ac104802b004a 0x4fc140805d0326) (w 0x3440ef8c2d03aa 0xd041b98375019a 0x6e05a80690036 0x2fb41d580cb119d))) (q (q (w 0xff429884a911f2 0x152c5a38563071a 0x9c017803302a6 0x262c50e82270096) (w 0x9fc1be82711186 0x13c41628373050a 0x2d8427e8ba50546 0x76c44d82f1197e)) (q (w 0x8b200dc01b00d2 0x13bc126886d1432 0xc2c17c80b500d2 0xc44492830f06f2) (w 0x350419840258036 0xba4420828117d2 0xde417c8c2d12f6 0x94188892506f6)))) (q (q (q (w 0x9600d80b500d2 0x1b9c3a5851d16f1 0x21b44218485104e 0x16240c286ea8197) (w 0x1cec5f187710a3a 0x640ef87cd0fa2 0xdec17c80b50196 0x32e012801b0622)) (q (w 0x1cec3b88185106d 0x2d400c81df0f9a 0x6c188837b05f2 0x350414d4025804a) (w 0x221c42084e10502 0x30b44bd81c105d2 0xc441bd837900d2 0x9601280cb0036))) (q (q (w 0x34f402081231a9d 0x21e40c785ef0d06 0xd8c1b7837b0e5e 0xc443a6830f0616) (w 0x6442186970036 0x1a414080b50fa6 0x6c187830b06c6 0xde465f4025804a)) (q (w 0x6e00d8069004a 0x9604481490109 0x2163c987dd1465 0x275a044c2b91465) (w 0x227c66640b580be 0x12dc41a40cb896a 0x3460ce856e819b 0x54a09fc227196d))))) (q (q (q (q (w 0x253407b4149833a 0x281413541a581f6 0x76e113895d03ab 0x1dfa0efc44513f5) (w 0x1b94266422d965e 0x916096852e8473 0x2ba2129c4610959 0x104435d42819622)) (q (w 0xa861ac8b4e8537 0x1b9450989831449 0x2162a9808485d3 0x2982177c42b1371) (w 0x2da440c42f18252 0xbd61dc846285e7 0x152a185c95d02f1 0xfcc1f142498492))) (q (q (w 0x1ddc34a877e861b 0xc460898498861f 0x25ca190c67f165d 0x1bdc29e8b2f064a) (w 0x21c442186c10d26 0xf5c2a9801918f2 0x6467386d486b3 0xe341c784cc86f7)) (q (w 0xe6e0e585e28727 0x214427583fd0471 0xd2c086837a8473 0x1b740648aa286f7) (w 0xd6440a8c690e92 0x6443888ab0cee 0x5bc02c8214873b 0x25c04886110c72)))) (q (q (q (w 0xf441a484230cba 0x18fc188853708f6 0x1dfc37d89650226 0xe741ac8801102a) (w 0x176447788ab098a 0x16fc4f6887110ca 0x12bc00c857108a2 0x3642d0884a86b3)) (q (w 0x1fec3fb839d8df6 0xd6600c84af06b2 0x152a1d6c1cd11f9 0x125c1e7819512c6) (w 0x27b447789fb0822 0xe941d643b98032 0x2c2c4b2847b136a 0x1de43be876b0ede))) (q (q (w 0x133408a83fd0772 0x10fc1888499092e 0x12bc00d89fb0822 0x27b44778393099e) (w 0x1c2435788711156 0xeb600c83590472 0x11f424183a51369 0x324025874d080e)) (q (w 0x40c08a8aa502f2 0xc4424c84970f06 0x20243cb89fb0822 0x1bec26d817f1022) (w 0x23bc33b88ab075a 0x6425789ed10e2 0x4561ac82390726 0x28cc2dd82b90b55)))))) (q (q (q (q (q (w 0x13a428581e7160a 0x15b423d86250c12 0x2a3c585856712ca 0x22ac36486e70d5e) (w 0x21c4421870911ae 0x642b884af13da 0x1e343f887d70a66 0xd6411c87f50a3a)) (q (w 0x2ac208ac1150ff6 0x2fcc29c8a35072e 0x1bfc474891b1222 0xf5c4b985530dee) (w 0xae645c853683cf 0x11b41acc0190df5 0x25a208ac4af022a 0xf5c4de43ad8aa6))) (q (q (w 0x20544f287488773 0xf1643886951156 0x13f40db84ff1541 0xaa444b8c4e87c7) (w 0x24246888802881f 0x27641538a0c8827 0x1066083868e854f 0x1a5435e85870d9d)) (q (w 0x108e1eb89ed01b2 0x24ca215c0b30fa9 0x2ce451a4449823a 0x246c45586c90dee) (w 0x962262c5530d86 0x108a26fc407115e 0x108e3e7879b17ce 0x8c435486110425)))) (q (q (q (w 0x13144de853d09ce 0x1f4c1eb855303ce 0x14142b884af0f9e 0xd5c6604213849a) (w 0x108a109c2130a0f 0x137a211c79b000e 0x1b1413882891722 0x30442318317072e)) (q (w 0x10741ab833d0412 0xe5c26f450991aa 0x9c4144846b1722 0xc5c0a986c501ce) (w 0x1424222848f033e 0xcf4104833b0afa 0x123e46a841d06ae 0xf160bf819f0789))) (q (q (w 0x353c18b8d0b0d89 0xcec152833d0056 0x10441e283570242 0x12bc24786e51426) (w 0x2354090833d0056 0xf161ab81c515fe 0x23541e28413037d 0x87c0e284af15fe)) (q (w 0x48419d82a5067a 0xe4c109842306ae 0x71626784af022a 0x1e8400389230739) (w 0x1f1c3fb87fb0a0e 0x133c08a84af038a 0x1a444888a34838b 0x1f341eb851d092e))))) (q (q (q (q (w 0x84e25787cf0fa6 0x1ef21e2c3170d89 0x1a5402c880d0736 0x1264081833d0412) (w 0xc3c20e89ed11de 0x2bfc28382a700ca 0x454257821306ae 0x1b945098411099e)) (q (w 0x1afa109c1c509da 0x2f7c2c3844913b2 0x14741ce8ab90df2 0x1fdc3fd87f50aa6) (w 0x45425782130f8e 0x7160e284ed099e 0x257c39d811b1265 0x9f2109c3330e3a))) (q (q (w 0x148c2fe855d0c3e 0x120454785670ada 0x61c36486af08f6 0x1a7c42187090df6) (w 0x1ebc109877100ca 0x147412687c30f92 0xba43e684e10036 0x133c25783930472)) (q (w 0x4543e987cb038a 0x77e21f81de8427 0x11ec153c2730d71 0xf9437d88910dde) (w 0x1abc4b281df099a 0x1c2445586c90dce 0x1ebc5f388711086 0xe4c11c87cd000e)))) (q (q (q (w 0x1f0c3e982130f36 0x45425787890f92 0xfcc4724213838a 0xcd40e2430f87fa) (w 0x325a109c4cf0426 0x1bea19ac43f0896 0x2094285441388da 0x1e8410481cb00b2)) (q (w 0xff41f9830f0a96 0x77c28e84e1099a 0xba43bb80650fea 0x1fec57f83930472) (w 0x1f1c3f981c5099e 0x77e10987b5022a 0x133418780070f41 0x84c3e381df066a))) (q (q (w 0x54a003c115038a 0x30643bf411581ca 0xcac31e8ad4838b 0x314c150876e83bf) (w 0x8e61d0845a8427 0x1972150c05102d9 0x101a174c47d0906 0x12cc26d430f80b2)) (q (w 0x108e082816a866b 0x24fa224c9cb18a1 0x10c223ec437012a 0x11cc37d448399ee) (w 0x1fe2266c817091f 0x28c21884b5094a 0x1fb426684af0e1e 0x1d2c06380c91a42))))))) (q (q (q (q (q (q (w 0x1cb40308033031e 0x31e0bf833318e6 0x1f4440b847306b1 0x5e43fc8127096e) (w 0x32402d87ed0882 0x62c0c6874b0e5a 0x31e0bf80c70ece 0x175c1acc05902dd)) (q (w 0x40c3c080a910e2 0x269439644318032 0x26a41448ba2899b 0x38c07280a10102) (w 0x133421887aa899f 0xbc09080350fa2 0xc5c18a8ba28863 0x10c62188766899b))) (q (q (w 0x33ca26fc03f0ecd 0xd741ad8ba30512 0x1d9c26f84cf02a6 0x55440f8100899f) (w 0x1fe436083ac89bf 0x152c2548c791026 0xc401989190f56 0x22c26f862d00ba)) (q (w 0x17cc0b743ad900e 0x7401383ac8a0f 0xdfc3e8835b1746 0x2be21d6c4cd1ae6) (w 0x1cc1448ba30142 0x4544d44073875a 0x133c039804506ba 0x1d2c39687670862)))) (q (q (q (w 0x1e040c281870306 0x1fb2039c17f018e 0xe5444680c7891e 0x3bc40b808b07ee) (w 0x54c51e84af089a 0x1141ae89a902b2 0x1fe208ac807050e 0xf0442e8abd1652)) (q (w 0x3fc045801908da 0xa241e2801d0fa2 0x201c05180a11746 0x35621d6c115099a) (w 0xeb407b8153003a 0x2e8a1d6c115099a 0x2840a580af815e 0x214c5d14431899a))) (q (q (w 0x10c407b801d00f2 0x1d9c08a84cd075a 0x1e040c381830e5a 0x456039817f02ee) (w 0x5041bf807901ed 0xcbc37d4141828e 0x57414284af00d2 0x11b45d1835b06fe)) (q (w 0x133407b80fb003a 0x50c05080ae80d3 0x1a6266814100d2 0x22a057c0ef0611) (w 0x31a0a0c0f9103e 0x2efc0a080f508ce 0x205c057815d095e 0x1141ae89a9147a))))) (q (q (q (q (w 0x1d9c4038069050e 0x5fc0c381830e5a 0x1e02034c11500e6 0x5fc08a8069130a) (w 0x328c396406980e6 0x1d2c0c2818f0f02 0x1a60bf807300d2 0x152a039c07b02b9)) (q (w 0x3c404540af87f2 0x8944b340c782aa 0xc260da8530822b 0x5da197c2110c71) (w 0x9dc41043ad8332 0x115a218c15f191a 0x133637384111192 0x88c1218967037d))) (q (q (w 0xb261648aa88487 0xcb2122c0390489 0xb9a11dc23b0466 0x1bb420244cf852e) (w 0x916122822a8a13 0x194c3e686350f5d 0x143e20d845a8a1b 0x136a28ccb030aed)) (q (w 0x12f41bd452f895e 0x14c65b789ec86f7 0x12ec25c8cef0939 0x1a541d1839911de) (w 0x12e61eb865b13da 0x14d627d84f5155d 0x14de0d481ad0a7d 0x196c29a83810971)))) (q (q (q (w 0x27b435e85370836 0x6043c544b987ae 0x15be4c6870a8a6b 0x2ef22c5c3570679) (w 0x86610c835504fe 0x145a2e1c05902d5 0x9bc100804b1436 0x99a2f1c1d71676)) (q (w 0xf5c2b745ef83c2 0x10fc24f842e8adf 0x1ef420d866c885f 0x9843d7449f8f6a) (w 0x17d45b546018032 0x19722fac25b04ba 0x197a308c46f08e2 0x259c0f046138cea))) (q (q (w 0xe844f4461f84de 0xd341a785c88c7b 0x163e00d858e8c7f 0x15da320ca0f0b7d) (w 0xa5c31c46538b12 0xe1c29c87dc8cab 0x10d421243878706 0x73a32dc45908b6)) (q (w 0x14b41e6436986d2 0x3ec1e4897c8a5b 0x8a45dd43c981ee 0x1ce03f80728cbf) (w 0x22a03fc0590811 0x253c25644098346 0x6143a3466d8952 0x28d43bf466f8efa)))))) (q (q (q (q (q (w 0x213455a84568ce3 0x143a33fc709118e 0xfc4057450f8742 0x1a261ef854a815f) (w 0x1fa057c0af0815 0x152203fcc5111e6 0x17cc43d440b844a 0x1a461d985668d1f)) (q (w 0x1a560af83690a0d 0x1ab623a80b908b1 0x5ce0b981711881 0x3fa26cc47309b1) (w 0x140400940a7814e 0x1ac6028872e8027 0x161c2c284cd130d 0xc5c1bf44cd8b02))) (q (q (w 0x314235cc1a30512 0xd9c43446bf86d6 0x108e00c84228d87 0x5a21e1c36b0785) (w 0xe1423e416986d6 0x90e0938242870b 0x9aa000c00117dd 0xd9c1cd447d844a)) (q (w 0xdae1b584488737 0x2121c0610485 0x12d40f340018006 0x79e23988148007) (w 0x24c2224c64f0b05 0x30c11c464f823e 0x1b3e1a48b568473 0x1fec45484191029)))) (q (q (q (w 0x1aea20cc7690e5e 0x2c7c3c146d38836 0x1bae00d80648daf 0x1b5e39986d70eed) (w 0x1bb63a080b30f69 0x8a097c2ad025d 0x3f607e80fb0346 0x2cea156c3031091)) (q (w 0x17ba379cb250402 0xf34431421d843a 0x19460f86828bdf 0x1bfe00685c08df3) (w 0x20ac42488290b55 0x268c3c147118e12 0x175c2e147198efa 0x111c2cf476d90e2))) (q (q (w 0x1e6e00d8bb88f17 0x1dc44fe82111669 0xc0c41b47d78eee 0x4be09781568fc3) (w 0x201e2548b7f0959 0x4e2a380130a9d 0x11fc2438305060d 0x12040448ccc860b)) (q (w 0x30c3be408988f6 0x1f242e543078f76 0x121e1f088bc88ff 0x115c22a83a1060d) (w 0x11560c889dc860f 0x1dd410984790c79 0x1f9223cc733039e 0x10122a3c05304ee))))) (q (q (q (q (w 0xb2c07c45cb87ae 0xbc19e477581fe 0x41c63187568fcb 0x206e1088162901f) (w 0x1fd2410ccf50f69 0x1fec3fb87e30bce 0x1f8e4bb80068bcf 0x22ac26d813700d9)) (q (w 0x138c3e6406d8bbe 0x301c3de41378f9e 0x208e10886c28bbf 0x116a10bc60f042d) (w 0xd4c67e48259216 0x20d61a98b369053 0xe521e5c2050795 0x123a1e3cb21078e))) (q (q (w 0x1b4c3974837896a 0x251438c46d38e46 0x1fa457288108e33 0x92c1fe81588fd3) (w 0x19dc18740498092 0x12bc2548bec8497 0x1a041c487049077 0x125c04a85cf0cc6)) (q (w 0x15cc121438993a6 0x1d92331c223024e 0x28d413885511126 0x319241fc56d0ace) (w 0xf6425486a504e2 0x20fc28e8705079e 0x1b7c35f48418ed2 0x1b740948a5c90a7)))) (q (q (q (w 0x210420e88530e9e 0x189413c86290cce 0x130c25f847317ba 0x32ec25784b517da) (w 0x1d443af8683109e 0x24443aa87690eb2 0x22ac2eb870b115a 0x1d8a429c01b10e2)) (q (w 0xc4c2b6825b1342 0x101c389839704ee 0x215e3b4804b00b6 0x10442368a4317b9) (w 0x20dc42286fb04f2 0x40c094875d17da 0x24443b4885702f2 0x5fc38588ad1182))) (q (q (w 0x92401d485790a6 0x1d941ec880f0452 0x92608183cf0e9e 0xc419f857d14fd) (w 0x924231895d101e 0x9e4236876507b2 0x20ec24786fb073a 0x199c36f86950206)) (q (w 0x1d543b487590ea2 0x10141e7830f072e 0x22b442b874f00b2 0x1bea124c01b0e16) (w 0x1a42333c4bf08f6 0x2594240852514d6 0x1d7c1248624901f 0xc3c40786670eb2))))))))) (q (q (q (q (q (q (q (q (w 0x22ac45688570e9e 0x2444384882b10e2 0x2a3a124c7690e16 0x9241f383e91672) (w 0x215c3a78059080a 0x24444f688d70ed2 0x21c4455870b115a 0xac42f18a0a8493)) (q (w 0x2cc411381db1126 0xe7459c87650aa2 0x27b446b87590ea2 0x199c43888ab115a) (w 0x1d4c41f851d0ec6 0x1da438589110492 0x2c14650884887d3 0x331c3a745e38aba))) (q (q (w 0x9c4632897b188e 0x19a442085e30ad6 0x13542fe864b0cc2 0x12d45f684c3158e) (w 0x149429383e9095e 0x199c1248753107e 0x22b4463885302fe 0x1d7c38587091222)) (q (w 0x1d543b487590ea2 0x198c3a942498036 0x6437583670eae 0x92400d87550ec2) (w 0xfa633a84068493 0x32822f1c4110a61 0x199c5638b3114ce 0x1bdc36482fd0df6)))) (q (q (q (w 0x210c37385a90a4a 0x1522330c9ab0c97 0x2a2c661466390b6 0x19a610883ff0d86) (w 0x1824545839b09cd 0x9cc13a85c90362 0x19a61088c910cd2 0xeb2224cadf0891)) (q (w 0xbd44fd43ad8192 0x19742ca81b085eb 0x1baa28fc51f0a42 0x1eb22cac01b1802) (w 0x1cdc00d87990fc2 0x347c0bf85951a42 0x13c45b147518036 0x1341cb83890ae2))) (q (q (w 0x1ea41eb85cb17e6 0x1e7434b88b511d2 0x66c60584db0f0a 0x5fc248819517da) (w 0x1d443d386eb1a3e 0x197a1c4c5950036 0x347c68e838906ea 0x1ea21c4c6eb0036)) (q (w 0xfbc2a8855710a2 0x1e9c60789c5007a 0x30141d083990f56 0xe2462b86ad1452) (w 0x1e8c3c287370ea6 0x23a446485950f32 0x302c26d86970d3a 0x5fc0ca819b17da))))) (q (q (q (q (w 0x1bac2488d211a3e 0x13ac0ed403d8036 0x228a1f7c03d0713 0x155e0c584750172) (w 0x4cc46b8ad50fa5 0x2bc406688f10d0a 0x33600c84b50836 0x1c740c68ab718a9)) (q (w 0xf406680a9016a 0x106c2ab873b0332 0x6425a801b0f5e 0x643e887c50dd6) (w 0x5cc19e40b588a2 0x8945038c61073e 0x1bac1f780b504c2 0x11f205ac03d0036))) (q (q (w 0x303c22187030096 0x270447d83a3106a 0x11d405c8557199e 0x8940bf81990e8e) (w 0x1eec3e687fd04c2 0x1bac00c8491016a 0x2d625a803d0036 0x6c130822506e1)) (q (w 0x255c39d40cd807a 0x6c3d7817f0332 0x2c6c181813882e7 0xe7e00c87d30f5e) (w 0xe7c1f7cbb30db9 0x6c3e9858902e6 0x643e886eb0262 0x1f341c484b5007a)))) (q (q (q (w 0x6405a8279019a 0x3343c440b5807a 0x1bc205ac019016a 0x31d21c4c5ad0d9a) (w 0x2d40668757032a 0x2d601e86eb0032 0x2ecc066c2270c3d 0x2d4282803d0036)) (q (w 0x75441a84ee873f 0x756112847d174a 0x14141cf8c6100c2 0x2d601e86eb016a) (w 0x5e21cfc17f09a1 0x22d4025837d0d96 0x9c42b486c910be 0x1f3c2a983d70dd6))) (q (q (w 0x110e28d8019016a 0x1bac25a839f12f5 0x2d43e78553007a 0x146c221839f8032) (w 0xdfc2fc81728887 0x14f400183410462 0x12d426287cd137a 0x1bac1cf851d0a4e)) (q (w 0x1f3c2a987d307ae 0x782001c019016a 0xa0c00d826f0a26 0x100c4de839709c2) (w 0x82436488e91236 0x217c49589790096 0x154c221800304e2 0x2d43e783d7007a)))))) (q (q (q (q (q (w 0x13141dc40038032 0x1f3c26684e1096a 0xc641608af70fa2 0x2e40f982f91576) (w 0x188c13c87af0e76 0x2d400c87d30dd6 0xc00d8a3d007a 0x2b404f893e8007)) (q (w 0x5c29480df01c2 0x205200bc4f70002 0xd342a0409f890a 0x3404a811703de) (w 0xe1c29e856b0b7a 0x172c59784970a6e 0x246c48888d717e6 0x1a7434c88e9116a))) (q (q (w 0x9340af80190d2e 0x6545f680b5007a 0x6c00182610922 0x154c1eb84f70dd6) (w 0x27c05cc4db007b 0x6545f6817f016a 0x1bac00d800304c2 0x154c26840df8922)) (q (w 0x12440ca8bed02fe 0x1bac00d800304c2 0x37c05a809f022f 0x136c01e811681bf) (w 0x6640bf80b50e92 0x984248819517da 0xf6375801b0006 0x2de2e080b715d5)))) (q (q (q (w 0x6545f6817f0171 0x1bac00d800304c2 0x25437f40b98922 0x2e744ef89bb116e) (w 0x165c026841e82e7 0x19741d98525080e 0x13637184f70872 0x2c5c0858135016d)) (q (w 0x17440b983d1009a 0xd3c1a681ef0b92 0x5fc4ff8acf0b6e 0x1ef427b803d01be) (w 0x1a8c2f287dd0f26 0x1a6446b869711d2 0x66c3958765159a 0x6545f680b50172))) (q (q (w 0x1bac00d800304c2 0xed4295404d8922 0x32c070851f0b26 0x172431f82fb013a) (w 0x17042e685cf0d6a 0x28ca05bc4f70b8a 0xd3406d8417076a 0x4f404d80ad0932)) (q (w 0xf406f817f0216 0x17943ee87930f7a 0x1a5c45a86a30bd2 0x66c3958765159a) (w 0x6545f680b50172 0x1bac00d800304c2 0x37c05b804d0922 0x17943ee87930f7a))))) (q (q (q (q (w 0x159400a855b0aba 0x2b3435185e1009a 0xf4395849117da 0x2d40ca80b90eca) (w 0x9840bf86eb0336 0x5a00ac01b0006 0x1342ad801505fe 0x1cac56686a30bca)) (q (w 0x1ef43c987dd0eca 0x2fb40bf80b50172 0x9840cd8491032a 0x37c375801b0006) (w 0x2740354015807a 0x2b42e085c90c7e 0x2052000c00101ba 0x17942f480010606))) (q (q (w 0x1a8c2ae855b04f6 0x1cac5668ae315da 0x1e4c3ee88010eca 0x37c00a81170f7a) (w 0x66c0bf80b5007a 0xc130819517da 0x624886eb0036 0x6a40d68b350f25)) (q (w 0x5e1d08278802b 0x14ec0d48a6f0bed 0x1884304860b09ce 0x13dc28e827d0c3a) (w 0x1b0446b823503de 0x1c2c4f686a51096 0x6b429d403d8aa6 0x6c53f404d8352)))) (q (q (q (w 0x1e04375853480d7 0x40c0908767024e 0x1bf4033833d1742 0x32a42778225140e) (w 0xd9c5af87aa8137 0x643e8801b0f7e 0x4ac00087f8813b 0x27400d87bf06d2)) (q (w 0x1a7c04ec0190fa2 0x2d60cd8994815b 0x5fc0ca855f0ecd 0x27405a8d1706fe) (w 0x29f415582c1024e 0x12141b540b58036 0x1efc0598069102e 0x2d43c087ab0036))) (q (q (w 0xf0c0368618816f 0x1b602782770862 0x1cb43b38a7f0412 0x1e0400d81a3033e) (w 0x274453f40b980d2 0x1d2c05c837f04e2 0x1e043d5809d016e 0xaac1608a7d016a)) (q (w 0x2743b640b78036 0x1e043d580690206 0x16fa05ac0b7016a 0x170a05bc865013a) (w 0x2dc3d5809d00d2 0x1cb400e8928816f 0xdd41b9820900da 0xcec19f87670dfa))))))) (q (q (q (q (q (q (w 0x2dc0818069108e 0x1aa036c0b50f56 0x49c0cc81790062 0x213a035c06d0f02) (w 0x1d2c04e8817090a 0x2b2035c06900d6 0x1292036c7f900d2 0x24cc01980270906)) (q (w 0x131c3b38455023e 0x205a056c4af00da 0x213c056874b090a 0x2b604e80690d06) (w 0x12a43f6817108d1 0x11b461584af072e 0x17fc3418407079e 0x1cb4671874b080a))) (q (q (w 0x19dc056819b0332 0x1a43d5809d10e2 0xec4312406d80da 0x136c187843b07ce) (w 0x1f9c02c884f080a 0x19dc45580c102d6 0x1a4438890d0bae 0x1e54036878100b2)) (q (w 0x1efc04e88050fbe 0x1eac03587d10036 0xcd4174884e80d7 0x1012036c8711156) (w 0x2d625780ad952a 0x4444d780910939 0x31a048c8710d26 0x11cc22c40b7833a)))) (q (q (q (w 0x12bc38140b98742 0x31e25684a7079e 0xf3c34b852f0945 0x40c0b585090bd6) (w 0x64463a40c7818e 0x14420340cb80d6 0xe5c065803d0f02 0x1684289874b1462)) (q (w 0x146c40b8361090a 0x204c2af884b0ece 0x22b4035824d09e2 0x1a404e884f0e16) (w 0x6c41a287d0807b 0x16e41a0823500ce 0x20143ca81ef0aca 0x2cc440b40cb80d6))) (q (q (w 0x1efc3e88c85051e 0x16d42ae801b0136 0x9343ef87950ad6 0x22e442186c900d6) (w 0x36e299809d13da 0x36c06585a1102d 0x213c21d88430dee 0x1f7c655860f007a)) (q (w 0x2014034809d0d06 0x1f441478c848197 0x93400d809b0f7e 0x27b445c853300d6) (w 0x293c40b409b813a 0x8dc2d8809b0ba2 0x32c2b3856d0b6a 0x1e546558ac70c1e))))) (q (q (q (q (w 0x1c2441588050fbe 0x27434188430d92 0x205a01ec03d00d2 0x274427803d0902) (w 0xac4598403d80d2 0xa0c5d1856d0ad6 0x1ac3ef879504fe 0x10ec42186c904e2)) (q (w 0x274427803d0d06 0x196a01ec81700d2 0x44c0b740698d02 0x26e216866480d7) (w 0x28c204ec34b0bb5 0x19d45f940cb8b12 0x1446bb82a081b7 0x11c4607840281bb))) (q (q (w 0x19dc1d0863d08b6 0x189206fc8710d16 0x243a070c4b10966 0xa54334410b8422) (w 0x186c3608297051e 0x45e2df870b0216 0x5fc698831906fd 0x48c6be41358036)) (q (w 0x111c608413d85a6 0x16742cf8171885a 0x4f6199801b027a 0xd6c16881710b39) (w 0x4f6199801b027a 0x166c06c838b0e91 0x161c09e84af0992 0x4f60bf801b1636)))) (q (q (q (w 0x2c6c21684131821 0x30420b8c4af0036 0x1cec14b81738bc6 0x1ce42578413007a) (w 0xcec14681728323 0x16242098191024a 0xccc58d8171007a 0x5c6257801b0e9a)) (q (w 0x135423d8b311671 0x1a5c2c489ab0b56 0x5ce42186f70dce 0x162406c8a630e91) (w 0xbe41bf8271182a 0x2c6c39e873502e6 0x64601e801b02fe 0x6442168123094d))) (q (q (w 0xac40bf874d02e2 0x64660d889682e3 0x64426580cf11fd 0x6463a2842d0b06) (w 0xa440ceca590a29 0x1c240b98711124e 0x80c0c8803d0b12 0xa241bf82f903ee)) (q (w 0x1cd40b8874d026a 0x6c58d87390e7a 0x4f40bf83330e66 0x10b4224809a826b) (w 0x40c55a409b8682 0xa5c37485db0af2 0x249c04d803d0b12 0x1d342df87090bb2)))))) (q (q (q (q (q (w 0x4d41a083570e76 0x6c58d8739027a 0x1aec3a6409b82fe 0xa5c49384ad0822) (w 0xf453f873b0e12 0x47c018803312ee 0x1ce404d8d410e42 0x26e0bf801b1636)) (q (w 0x34d409ac44118bd 0x1a1a04dc17f0136 0x146c0fe808104e2 0x1d2209ec01b1636) (w 0xea41db80af01b6 0x6c58d8517072e 0x7041a5862a815f 0x1ce401e8297015e))) (q (q (w 0xc843a440af8036 0x2bc27784b70a9e 0xd4081836d1636 0x49c39d817b0152) (w 0x5e4014801b027a 0xdec39d40af80b6 0x1d040578179024e 0x5fc3988d3500b6)) (q (w 0x119418740af8136 0x104433b846d0152 0x211443886fb0d2a 0x1ccc00d873900b2) (w 0x44c0bf801b1636 0xccc399809b0e82 0xae401e413d815e 0x44c0c8c6e902e3)))) (q (q (q (w 0x7de55d873683e7 0xf40fb89e11729 0xdfc17c892102e6 0x10440f98341068a) (w 0x1cdc14284b5108a 0x1ccc089873d0e6a 0x26c3a089ed0666 0x2c6c39c80af0e9a)) (q (w 0x4f20f9c17f0036 0x26c3a081f3096a 0x1e0c0c3872e827b 0x1e9c1b387ba83e7) (w 0x7f62c2803c83ef 0xcaa101c1890651 0x1aa13dc3430526 0xa14397427d80b2))) (q (q (w 0x202c2b985b2851f 0xae631882a08527 0x2d6420c857d0a99 0x2a406187ef12ee) (w 0xd5c3b481810572 0x9ac60b80330e5e 0xa4c0e081e103ea 0x202c121878306d2)) (q (w 0x26643e0833d0ae6 0x1fea0c0c33f051a 0x2d7a0f0c8151826 0xcf20c0c1810036) (w 0x602121c2250c86 0xbc1128243140e 0xda400d87c08487 0x28dc4f3429380c2))))) (q (q (q (q (w 0x12bc45685d7080a 0x12c341870b10e2 0x7cc39787830526 0x78215cc06100ba) (w 0x90c15c82930096 0xe0018baa8487 0x6a40d581a70c29 0x12ec2ad89f68527)) (q (w 0xa5c12a86408573 0xf212ac3670caa 0xa8c01e42d3885a 0xa96152803c8547) (w 0xf2174c5810079 0x13ac01e42fb8b06 0xc662b8859a85ff 0xf21a1c57109e1))) (q (q (w 0x15c415543618afa 0xdb62b884328557 0xaba1c3c4290079 0x25dc01e42af8ae2) (w 0xed62b884ee873f 0x295a1dbca130079 0x20c401e43b98ae2 0xf46372803c8787)) (q (w 0x2a42209ca450079 0x206401e44178ae2 0x107e5ae803c8833 0x29fa163c2c70079) (w 0x15c45af44298ae2 0x10ce2b88bbe885b 0xf2221c57117ed 0x15fc01e44479842)))) (q (q (q (w 0x11662b886b288ab 0xf2232c5710da1 0x2c2401e447d96aa 0x125e36a803c8907) (w 0xf224cc99f0079 0x2c9c01e449d92fe 0x12c669d803c8947 0xf209cc5710271)) (q (w 0x64c01e44bb9ace 0x1e003803c8327 0xf2177c2ef0079 0xbcc01e44c5917a) (w 0xdee1bd803c85e7 0xb22122c5710489 0x15c455442c98ae2 0x13365e6803c8993))) (q (q (w 0x2b9a268c5711911 0x236c01e44eb8ae2 0x13c62b8880689df 0xf2284c7d70079) (w 0x1f8c01e4487890e 0xe2e1c5803c8a2b 0xf228fc8290079 0xf1c01e4529906a)) (q (w 0xf6224803c878f 0x1ed2224cb910be9 0xdd45db452b8002 0x12f4190437591b2) (w 0x49c1ba43218002 0xd2c24d832c86eb 0x332086c10d097a 0x138c5a6406180c2)))))))) (q (q (q (q (q (q (w 0x2f8429d40cd8e16 0x126e38586c10ade 0x1e8229ac4730ff5 0x1f32000c41d0002) (w 0x4ea2a0c7cf089e 0x60c3bf413b8a3a 0xa5c19745578eca 0x5be02b816e8ad3)) (q (w 0x272032c2b700c9 0xd045fe409d898e 0x60c2ed87af0ede 0x27bc263809d02fe) (w 0x1f04032875508da 0x15e64858af08ae3 0x104437d84af1835 0x1f042ba828d0d76))) (q (q (w 0x1c24493857108da 0x11b459445718c02 0x15c62b887b50c02 0x7c41a4834518dd) (w 0x232c4d585db0b52 0x1f0423687870f6e 0x2134373857d830a 0x180423684af1086)) (q (w 0x15fe2b887af0ede 0x1b9c236857d1099 0x357a2bec6011086 0x18ec0d7458188da) (w 0x26dc292865d0ca2 0x12fc2d481f10b02 0x15f446589ab0986 0x11b43d887870f6e)))) (q (q (q (w 0x210c37b86e70f82 0x1dbc3008709124e 0x2cca0d7c5710f5e 0x11d44e541f1830a) (w 0x61c59944758f66 0xadc0c1876e8ae3 0x11341e4457d8eaa 0x28462645818722)) (q (w 0x5fc01f80828b07 0x52c1bf45858afa 0x180a2cac57d02fe 0x10f43da837f028e) (w 0x9e43e08395106e 0x165408088330782 0xfec0bf86010f72 0x313203dc07b0afa))) (q (q (w 0x40440f807306b6 0x160c2be817f0f72 0x5fc2c2807b0102 0x176c24b40738afa) (w 0x12a43da84b50226 0x1ebc56f87c10066 0x35cc1a0814f0286 0x180402d876f06fe)) (q (w 0x5fc2be807300ee 0x1dc01784de80ef 0x15f40bf87b900f6 0x15fc28a407780e6) (w 0xcc01780d502aa 0x40407b805b007e 0x1ce039857d02fe 0x1dc0bf85950115))))) (q (q (q (q (w 0x1cc0508c4d00e6 0x5040ae40738afa 0xc5418b8c4d137e 0x3b42be817f0f72) (w 0x15f45a1804501e6 0x1145a1407780e6 0x54a03dc0730afa 0x31344df8081005e)) (q (w 0x15f40bf8315062e 0x50603d807301ca 0x12bc446848f04f1 0xbc0248159072a) (w 0x26fc04580810062 0xc5c5a18c4d0f82 0x50407c87750146 0x1ee4039807700f6))) (q (q (w 0x1ce2be817f0c02 0x28c1ca80310091 0x15f40bf87b902a6 0x52203bc57d137e) (w 0x1dc44080a106b6 0x7400f802f0afa 0x1c6039807100ea 0x1cc00e89bf0af9)) (q (w 0x5d407180d080eb 0x1cc2be817f0236 0x141a03bc07500e2 0x54c3cc810319b2) (w 0x38c1bf8079050a 0x1dbc30080a901d2 0x15f403a817f00ee 0x234c1c4407b80e6)))) (q (q (q (w 0x232c07d82f908ce 0x1dc3e0857f0866 0x15f40a9807b095e 0x225a03bc17f00ea) (w 0xe5422582fb0242 0x2d0c143808707ee 0x3462be817f0f72 0x34407e85810919)) (q (w 0x15f40a987b9085e 0x7403b800702fe 0x15f454f807500e2 0x1ec039801f0f72) (w 0x1145a183c8803f 0x5fc3dc801f008e 0xdfa00fc07b0afa 0x5fc05080ef189a))) (q (q (w 0x2d0c1bf40718afa 0x7c0ae804500f2 0x5fc039807500e2 0x15c438d401f8afa) (w 0xa3417d401f803e 0x7c0f8873880e3 0x1ce10987d4803f 0x18d203ac1030dd1)) (q (w 0x33141704077809e 0x1a3c3b7407985c6 0x2d8a03dc7af0f6a 0x95434a40d196d2) (w 0x5060c1875c81fb 0x17240e1827504b5 0x15da0b2c1650dbe 0x15da0bac4e505d6)))))) (q (q (q (w 0xb4c1db41f196ee 0x4b4253425587a2 0x956169841f04aa 0xb8e1698a2f0989) (w 0xcac038c58700e1 0x7c3d7834b1456 0x1d5428a8103025a 0x12bc1698a9f15b6)) (q (w 0xb8c26e86a30bb2 0xcae00f846d0f72 0xe34222813109a5 0x162a195c2e30656) (w 0xf3c4de87bd0a8a 0xcac3aa8125073e 0x1a5c48d825509c2 0xcae00f846d09ba))) (q (q (w 0x1ebc00c801f0d05 0xcac1c4c2e3095e 0x17b446b8b2a8657 0x1d542a589cf0aa2) (w 0xe2c24187af0ede 0x7c25083af0252 0x126405482e3095e 0xe7a171c2d30656)) (q (w 0x1e62171c2e307c2 0xf3c019807f04de 0x1dbc37586a10906 0x13b42888389056e) (w 0x954169801f05c6 0x12640548419072e 0x7f8656 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14631157806),(1,119859251167295),(2,1805979736741134342),(3,121510666362994),(7,468422742912532497),(9,1058470170803470504),(10,199027308847139),(11,14362140743),(12,516155),(13,183),(15,12214255649),(18,62871116281940435107168392),(30,8154406740417702183026),(36,507612242114560930430376452250),(38,199018853261347),(48,1058472368484507807),(50,12214329398),(51,1058449279075877039),(52,1010262439420710375717817466898),(53,86441553689123015700430862),(54,123314123359370771865796633),(55,297137347494716228791800496162),(56,115456573587507),(57,64684246675877798286196767),(58,698121168188039223),(59,3800277003555106447377),(60,6288274916705013683695291581448232),(61,539798078894364325772527927310),(63,986406528108871734),(66,8633567165039774171176),(68,63140784258580581515553133472013156386),(72,3357640721874572009491),(77,986406526094942232),(78,544998780991660061),(79,128649974718489),(83,455616342022563348727372882056),(86,1504323236518903822),(87,7932802596809591758872),(88,123615100178952994213257234),(90,1504322682400514062),(91,4462667441651053929332178511077516),(92,1540297599927115798),(98,118477903405421912725274630),(99,8080619694293539610638),(101,544998784011583548),(102,4243237584543737692202),(104,571997215260460432664879874222),(107,66526292459552),(108,63778855813182),(109,58829979566142),(110,827030392408698217468025626641),(111,255045874595977971028449214470),(112,14315123812294747291714),(126,34758794277445106609111062),(132,129204428857489),(133,2170465435548038798584885272657951),(134,114860719424477891580616733),(138,1058448728514699406),(139,2170465435548149497066474818519071),(140,222849156487367541195838472198),(151,544759510679549847462653173908),(154,8080394567646807523361),(155,8634112156672665083962),(156,6862891440532424745016),(157,13208413755560050876454),(158,7932784578557020217368),(159,129207784661167),(160,981870486713802783),(164,56825306493165181198278796),(173,8707854096425366560916),(177,32989308600346),(178,3367548648892281080567383255274508695969718295),(180,708167595791243854139286085654),(183,10551816850382935736327),(184,15385098017863092363295),(185,299616248559625418810734166049),(186,67133519155187911042231414372339908647),(192,8486344543255389225080),(196,247607957310063223078939590662),(200,126033874272494923528003610),(201,986406527706718322),(206,111834198644026181065531442),(210,55616786528941771532173456),(215,8006706671093661196342),(216,14905419600110310195234),(226,1053962170175938590),(231,10603716638),(232,10847144907794660253702),(233,1053959970750283865),(234,8671005667914660831374),(237,15772434607),(239,36574249208843640758485018),(240,1053962167625695246),(243,128649974718551),(248,7505368049962024103468111245991975),(249,86871083253793),(251,1035927981531119679),(254,124258908258418),(257,52174227238944534428444760434744295430),(265,963870386419859479),(266,1342130966160048171),(267,1819512527466627115),(268,12550791341),(270,71032878224385271357874344),(278,104580717184511244448808986),(284,12618036865013211652127),(285,1414190210337841178),(288,837753103238774817),(289,102816082419832),(290,70730241085226080816947315),(292,1277980),(293,235849942163487),(296,747764146627700804244639965211),(297,8080642289268698595479),(303,14563131424),(304,102816552321087),(305,111612242813070),(316,1753174),(317,11585073224685896048666),(318,86441553689123016774246422),(320,127008761389254),(327,97318524092432),(329,247723820377620494),(333,1666447868724928562),(334,11289920813158069854226),(335,34456821090472030252523526),(336,10551816850933027094545),(337,100617462112370),(338,102816485367922),(339,164713282643592123120496281015056517685282),(341,100067639189619),(342,4464634531777159290905),(343,102266796662899),(348,63777781948478),(351,127243722429311588778786836),(353,12550774941),(355,1017933926738862194),(356,6936818046562150465651),(359,544757394026217246045731201164),(360,16443408573),(361,120410953375858),(363,12550791313),(364,7896026206651471315096),(372,134155586650226),(373,1819518574713471015),(374,990895282853224596),(375,120960977641586),(376,129207382007967),(377,571997215002210520882378014834),(378,1035946675981140177),(379,842274296999182481),(381,134154512908402),(383,129208120270962),(386,2454419176951112886146214660423705),(387,103371643899066700337438802),(388,15638003893),(389,1058470167984726170),(390,128657693294795),(391,183623139844127),(392,12765561280206010277919),(393,1657391190238421009),(396,16443408499),(398,129207784276138),(399,8117553784115428565140),(400,58829979230234),(404,1414163272303001642),(406,1414163272302936090),(407,481917599077490714),(408,5906063392),(409,10671595665),(410,193520154026016),(417,15705333875),(428,10551816859179364335638),(432,124808731189362),(433,98967590600824),(434,127008761364646),(436,10603716663),(437,396342607879594006),(438,119860996235379),(440,102816082641057),(442,12550791327),(443,119859250438202),(445,62678270173213),(450,247616118444883924500303011846),(451,118211795902578),(457,14832845001),(461,463901001343385614),(462,66527634882622),(463,986406529451376754),(467,252565762575990229080561827846),(470,118208171557017),(474,15436898419),(476,8043753311868605218931),(477,968390482211307670),(478,128108541436054),(481,1058473471284658290),(482,842269898684211353),(483,8671010171516301705330),(485,15637545097),(488,124259646742642),(492,1486246157188956235),(493,810742502202245148),(497,127008962429102),(500,4698128398),(501,1630361895557636173),(502,58830449238058),(503,64986625812833088214081599),(511,11142315338119512449038),(516,7674638252319962136712),(517,1062978719843836079),(518,1712272),(519,534846318737317434148089176200),(521,1062978720179503218),(522,123615100291544634567647238),(523,8523377665534265466995),(524,986407080079966322),(526,11677450286),(527,8338914727845095194738),(528,12470404365078758055954),(529,10551803340134145040398),(530,12470512453668838203410),(532,842273197286178931),(533,247723820176367641),(534,842273197621723251),(535,121510397894811),(536,1360112928807968785),(544,120407261962385),(545,648584874647511056),(547,124256894992498),(548,747786512751717585175867416614),(551,4243233078742872473638),(554,1099002568590942322),(556,15368888435),(559,14564253847),(562,810742502201925747),(570,391839008252223513),(571,62476170260688123431504759353724174370),(572,64684246675877803252834334),(574,1017928976990388338),(575,3772810454139510841060427502469138),(577,120410953048178),(579,1058466873409724530),(583,66526628208702),(585,986403780672577695),(587,53801405244881001710583834),(588,986407080079573106),(589,69521277926230652866773034),(590,8412701704137785655410),(591,856725237389530740534217719834),(593,1058472919582457970),(594,990912328639266973),(597,990912328102273181),(600,1058472919582482546),(604,4243233072146943557663),(605,8670956114024571551858),(608,15052993575241854238749),(612,6936818044912748806259),(614,1058473471284396146),(615,93695994050526330417889302),(616,16443449459),(620,1585333595462623264),(626,194620672491619),(627,194621209362531),(628,194621209395299),(629,119861331779699),(630,15705358563),(631,15369388146),(632,986405979695562867),(644,7342804270713374608580038199992350),(646,747786514375157185341655736334),(647,12618090917005437362198),(650,995413728706117746),(652,522480785270751282),(655,102816485163122),(657,13208413748962376736809),(660,102816485294194),(661,119858981756982),(662,69823436013043914066174088),(663,23624130592),(664,522480784197009458),(666,119852807954519),(667,199018785882147),(672,579425458482892557694504747046),(675,463918594066341905),(678,1058470169796755610),(683,1053929184693141537),(687,4161011741),(688,15906717868),(689,15906472108),(692,4243233054552609906714),(695,486447589735514154),(697,102816485294234),(698,120409074057373),(700,4243161012903638188054),(709,102815746990234),(711,12685107263),(715,13724918087124272185396),(716,4464634531228745654297),(719,16443408564),(735,3539006),(736,1751936541212688390),(739,1787965338231652358),(740,14315123789751604543522),(741,183625623232526),(742,1823994135250616326),(743,1842008533760098310),(744,15089887040847405711394),(745,3449143),(746,2941239),(747,3514655),(748,3547451),(749,544998783004950588),(750,544999330344575001),(751,8634112154473641828406),(755,108207494967683582631239770),(759,321265106610177820609422879338280969666696),(760,963869287847886934),(761,2351166),(762,747786512751654489700100784142),(764,4464639043075850993704),(765,247607957310063223079140941863),(766,14499591248083033849922),(771,3350823),(772,3187043),(773,3186987),(776,15052993573043837698114),(777,481941791085092926),(779,2482238),(781,3547439),(786,14315123807345938333762),(788,3187015),(790,14832607381),(791,15772434587),(793,3547447),(794,463901001410535438),(795,111229809129357253850562576),(796,32438948806682),(798,463919145969762326),(802,247606446115881701997610811420),(803,224308023312483),(805,2454458794357358744115760343736354),(806,3318099),(807,986375740105891990),(808,14942313105852063088706),(809,1666398390298886194),(810,517946396431958042),(811,1035927981665935533),(812,202317992099933),(813,846853145309220564801958363154),(814,15052993570294320398402),(815,129205234262175),(816,2454458798891273388609779939074082),(817,129207784415402),(819,8120868926),(822,986400482137440410),(823,1035914785915191329),(824,1657453316336844830),(825,10551929453568162258970),(826,2744382),(827,3514703),(829,6288294709540321106910483858055195),(831,66194370617440249982484502),(833,6174523424),(835,6979829808),(836,129758144340138),(837,3514711),(838,1040456873416392902),(840,202317387866183),(841,3514715),(842,247715023680618510),(847,6107414560),(848,120410617757883),(850,7181156400),(853,3022907),(855,3449191),(856,79172890517519),(859,36271648796553706417479720),(860,103365435662481),(861,1666398390298755122),(862,3416427),(863,1288055334098952214),(864,3481963),(865,11142297321521979711530),(866,842274297200484505),(867,14630715485),(871,1711431637256331309),(873,111833681743350910123655184),(875,8043492068445533765662),(876,3416435),(877,481918149437308975),(879,14351864157160289329175),(884,517946946456313882),(885,1294399),(886,8043600154838469697559),(887,931042143926424261568846299183),(889,1040455770481967273),(890,247614305093047990156351782930),(892,981884784928358430),(893,6174736446),(896,1585353940453818398),(897,50582501195790),(898,12323893270797368246344),(899,63778922676284),(900,3440702),(901,3473470),(902,48383209504782),(903,990879889623326868),(908,13872987458213014601758),(912,120407194837134),(915,11437499272096421175318),(927,409860003831472150),(941,11437526291494759424041),(950,279249017567961114),(953,11437373169657520209951),(965,16443449524),(973,12483543103),(975,11585037196439035723823),(994,117660227149882),(1002,25840670990358),(1005,124806650757288),(1008,544992183451910169),(1010,103366643761295),(1011,117570471193471488694116358),(1012,1585393527033741344),(1031,13873609061614622416967),(1037,481918149437284378),(1038,196819561537571),(1039,125359158403281),(1040,8043618185727237677083),(1041,91277847448039477437923375),(1042,391858252256100374),(1043,126454038577241),(1045,3449209),(1046,788217906391629969),(1047,120409073991837),(1049,1026940026482163865),(1051,66526561099838),(1052,544999332492279840),(1054,8486484160886587252763),(1057,3383358),(1058,414381199000584218),(1059,102816283861146),(1060,544999332492329016),(1061,7181500478),(1062,50583440965664),(1063,5906087968),(1066,3481959),(1070,1026940026280878283),(1072,1612355193965133894),(1074,3547423),(1075,1058448728514674830),(1080,3506238),(1082,8670739917045080899614),(1087,747786512751789650465547075598),(1092,1711434386102509621),(1094,118211527385238),(1096,66527366201392),(1098,1035907085977919535),(1099,102266998014131),(1100,4464630030376085225497),(1102,125356742115481),(1104,968361891486441614),(1109,3514721),(1110,3481935),(1113,851272699154243614),(1119,539769061058762446553242501160),(1120,3481903),(1122,129206173704365),(1123,3449175),(1125,100063410806838),(1126,279253966913945622),(1129,117659958714422),(1130,100067236364351),(1131,3416445),(1132,96218006151322),(1134,12617998514),(1135,1414234198319259698),(1136,96217939001494),(1137,102816082550934),(1138,1062978718233223343),(1139,963869287847886937),(1140,3383631),(1142,986391685037899935),(1143,3416411),(1150,1612355193964904486),(1152,8633787858466026315806),(1153,127005338452137),(1155,66196252509633430609363084),(1158,279240771163570190),(1160,3481969),(1164,15906513068),(1165,3383659),(1166,396364600662482975),(1167,1526756559844163590),(1168,101717040799896),(1170,14362542169),(1171,3449203),(1172,792727553399988360),(1178,8486484158686758821927),(1181,102816753819802),(1184,3652689537967054798854),(1185,1693419988129865753),(1186,86869271273502),(1188,91277847263391892178780174),(1194,5829855740959857762334),(1196,13208332681419566800943),(1197,208914994790429),(1200,96216797241383),(1208,7416487435123968778406),(1209,208914390679612),(1212,24696938544),(1221,129204361674894),(1224,1612345298024849446),(1225,779210707002671252),(1227,111613048217770),(1229,102815948423322),(1233,1693419988130259000),(1236,101166680875153),(1237,544998782736515128),(1238,10738720918),(1239,279240771163602966),(1240,50033282596926),(1243,544999333499174974),(1244,14765744338),(1251,262474119626695491017844785186),(1254,3246906197744044687374),(1261,202317388111945),(1262,986376289995956366),(1269,806203161198420015),(1270,3407934),(1271,48382672633885),(1272,58830046609468),(1273,50033685151776),(1274,103916399476766),(1280,1540347076943732758),(1281,1040418382992457758),(1291,1585355590124380190),(1295,711647909250457630),(1296,846817485871673480282282582086),(1302,990912328102273183),(1304,63778855567420),(1305,32946327961798488759795746),(1306,24696938600),(1308,118761684885527),(1309,12765664862997775114269),(1311,127558852821031),(1312,101166882226237),(1315,183624683593798),(1317,544998784078938174),(1318,1711434386572664924),(1319,1693555778151940137),(1321,123624987795925331175727122),(1325,896335087443214807461178212459),(1327,990912328102043805),(1329,129207382007965),(1332,120960977182795),(1336,222108463186019),(1337,120960977551517),(1338,1026924630433398941),(1339,6774587281134452704859812604198978),(1340,549957784193497929607120731413282958934050),(1341,127008761258150),(1345,103366643761309),(1346,129205234262173),(1347,63777781825596),(1349,122406174417886809864421391),(1350,129205167038618),(1351,24696913997),(1357,193524852269086),(1358,120410617364555),(1359,1026942225773822109),(1360,8560329705972183711912),(1374,8412701700842472407194),(1375,53199119357155448965939336),(1379,1837523629790265410),(1384,8412701696994047139994),(1385,1666395090622799925),(1388,10551929453568162258958),(1391,103916332564659),(1393,59380607942688),(1399,57180510617632),(1407,12550660253),(1410,36574323072387726801436706),(1411,1693419986250702873),(1413,66527366414398),(1415,1067450430144184464),(1422,1058448728716075162),(1425,124807925784691),(1429,1711427238203187229),(1430,120408268603551),(1432,36574027906474746008993826),(1433,12214255646),(1438,120410617364623),(1440,94909310897861870102708271),(1442,125357010518173),(1443,86871888756769),(1452,126458267320470),(1457,1040455772025569454),(1458,6826015962937036996744),(1461,837748699420827695),(1464,279249568330498086),(1465,11437499272096421175334),(1469,1040450275608436886),(1473,1414162722278776874),(1479,129207784546474),(1480,86871082655759),(1481,183625354764302),(1482,810742502202212376),(1484,12617969311018801094687),(1485,62871706577752443885592712),(1487,19949416053143706691321862),(1490,125356406612143),(1491,837768498281513018),(1492,986391134678106271),(1495,96768768688283),(1496,1053941280395296874),(1500,102266796490815),(1504,465521978694990563564387024926),(1505,810742502202261534),(1507,36574286205935472542711858),(1511,1657391190574424112),(1513,121510666354899),(1514,6715425585332479049791),(1518,85772108242972),(1521,102264782659642),(1525,6863008549519725232191),(1526,14631010397),(1529,183625623232582),(1534,103366643679391),(1536,100066228953135),(1540,4966563854),(1541,819750799357239312),(1544,7969961829223346978968),(1550,13355929156955920621615),(1551,119857371389982),(1553,13208337187767973240879),(1558,11812593830),(1559,1058472916629209118),(1563,86871619870750),(1571,115459191160925),(1573,534855083523247076908274466960),(1575,65288783476248604570755208),(1577,963870386016215063),(1580,8633913996085943459883),(1581,481939041164967978),(1582,96768767614991),(1583,85772108693537),(1586,11812593819),(1587,127008760987814),(1589,4243233078743140909098),(1590,1035926881885814886),(1591,247605237042488134778759692312),(1593,87971601817742),(1594,96218006151325),(1595,193528677466144),(1596,3473467),(1597,103365905481785),(1600,8154384211972057055372),(1601,23623065632),(1605,539805937133561809179447034001),(1608,1630361895557357615),(1616,123617129618052973334986786),(1618,3383355),(1620,129207784399023),(1621,1824012830908153922),(1628,6126025544605040431963892701560870),(1629,193522167259168),(1644,819741997224288271),(1648,15369650290),(1650,119856431865872),(1653,206716307021912),(1656,66497856833787026402918545),(1657,53198971783200660266270860),(1661,55616823422429918951276689),(1663,111829881506892948957519927),(1664,128657491050589),(1665,837755296490463263),(1666,108203104088588605979025455),(1671,1040455770951762088),(1674,837748699420696607),(1676,837756396002205711),(1678,102266796621887),(1679,100067236380735),(1680,100067236323391),(1682,1288061931101593622),(1687,409860003764289553),(1690,86871888822305),(1691,981886981401468955),(1692,981883686357368922),(1694,10469965917),(1696,86871620321313),(1698,91281942809888468580556838),(1700,981868291314917409),(1710,981888633891168346),(1721,842274297200484497),(1722,1504321037227180046),(1723,1504321037226139662),(1724,129207784521915),(1725,544992185666748472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571129 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0c33b8a4714ed 0xcc4237847110e2 0x124400f87b10f6e 0x1ebc00c807f04f2) (w 0x7c42742558a66 0x114c3d7801904df 0x95612a807f04f2 0x196032801f04bd)) (q (w 0xcec0ab82c50555 0xade1b3852a84bf 0x2362171c5890b31 0x49c069832b8332) (w 0x6c214433191c6 0x12c12087028713 0x1d5c0ca8721105a 0x12b425783cf0bba))) (q (q (w 0xc0c1718411094e 0x643e985890e76 0xe2e2a980cc85c7 0xebe0de82a909dd) (w 0x1ffc289839717e5 0x1bba1dbc4ff09fa 0xd421e4c65d1942 0x41c11a86510c92)) (q (w 0x2f0c5e789db07aa 0xdd41db89b1108a 0x164c2c88ce10822 0x12d406c89f1149a) (w 0xc6c3ec84f30fe6 0x210c37b86c91016 0x6dc2a9870b115a 0x1dea083c1bd0376)))) (q (q (q (w 0x13645cc817f17fa 0x115420885f111ce 0x27c4526834119c2 0x6c3dc850309fa) (w 0x202c0de81bb036e 0x231c42186f70d2e 0xd5c52d42358e12 0x8d425784c70ec2)) (q (w 0x8d62a989ed0d7a 0xa3454782a705c1 0x14740e58bcf13b6 0x2934636859109de) (w 0x12d420e8aa101b2 0x154c11a87f3020e 0x1e3c27f84f309fa 0x6dc00d87b90fb2))) (q (q (w 0x1b2440581bd0376 0x16fc31988430dee 0x199c40783c8820f 0x72c1398a8f11fa) (w 0x82463686c30a3a 0x102c2a4841d07c6 0x186c35781071006 0x1c2434b86c90dce)) (q (w 0x13cc27e88430b7e 0x1ee43ec878f0a02 0x6f40dd81b70036 0xdd43d241079016) (w 0x6c3dc8bd506ce 0x41c0de81bb036e 0x1e3c2798660820f 0x6ec5f587b90fb2))))) (q (q (q (q (w 0x116440581b7037a 0x8d600d8107075e 0xbf42d38a330acd 0x199c3dc87d90f1e) (w 0x6dc0de81bb17d6 0x329436486e7149e 0x41c1d784590f96 0x202c11a84810036)) (q (w 0x2dcc51f87fe846b 0x1b9c31982351346 0x202c22c8ca50b7e 0x41c3e58beb075e) (w 0x6ec0db84fd037a 0x41e00d87b909fe 0x1caa03bc27700ed 0x6de38d87291a0a))) (q (q (w 0x2daa0ddc84b0efd 0x1c8a035ca1f00d6 0x67c0aa41bd830e 0x61c027890c846b) (w 0x45c395404f8e52 0x1c7438f87250e2e 0x1c741888722854f 0x118422d82788623)) (q (w 0xd4620880a9072e 0x6c11a803d02a5 0x34bc394403d833e 0xebe3be87f50f9a) (w 0x72c17382971a29 0x175c0278169003e 0x13e38485d310e2 0x1dbc3b881cb099d)))) (q (q (q (w 0x1c242e9804f0efa 0x167c20782fa809f 0x54c22680e30142 0x28c01e416982b2) (w 0x2b7c17d835b0b3e 0x1cfc3d743b78036 0xf263b7801f0f6a 0x4bc56f82d105f5)) (q (w 0x4ba168c01b000e 0x2041fb828914ea 0xbc02189a90106 0xf5608381210246) (w 0x4bc200835d0ac1 0xfde25784d687c7 0x21c4455854f07c6 0xfee206879b076a))) (q (q (w 0xff434483430501 0x1a543b84281806a 0x262a1fecb910dd2 0x1f6c1fe841d03ae) (w 0xd041ad835d0cc6 0xfec140812f07c6 0x11b400d82d1035e 0xdc01781030086)) (q (w 0x4843cd80350246 0x12240cf83d5081a 0x1bea0d7c1071066 0x8d4257846d0f36) (w 0x10c0cf815306ae 0x3ac0d781071066 0x117c22e80e701da 0x6c06780d50152)))))) (q (q (q (q (q (w 0x1e6c5c883e881cf 0x3ac616841c81d7 0x3b63cd8463072e 0x40400e81f903fe) (w 0x1c44e81bf06da 0x8d41ad835706ba 0xe44021890702a6 0x10720d7c107033e)) (q (w 0xac013804f04ca 0x118421f8517046a 0x3b43cd80a90036 0x9a4075841c81db) (w 0x118c0158027072e 0xe540768387007a 0x39c3cd80d5035e 0xf6083801b019e))) (q (q (w 0xf42138a9f1371 0x7e40ff83950d8a 0x6bc010801d040a 0x33c07480d501ce) (w 0x2d1201ec1070036 0xc6416a40ed820e 0x1a0d7c419055e 0x10a40d7420586da)) (q (w 0xb428a83930036 0x54c011838f077e 0x6fc01f819f02ae 0x3b40a980410056) (w 0x67c06a80e9007a 0x41c073801b019e 0x4044c9889c8057 0x6c067819f0056)))) (q (q (q (w 0x13a015c10701ce 0xc34546803d882e 0x1432027c01b000e 0x10741a180d10c2e) (w 0xbcc27640d1820e 0xf842c580d1083e 0xec1f98395009e 0x107403181591722)) (q (w 0x10411e89a91a3e 0xdfc138801b04fe 0x5a2020c107033e 0xe7c241858b005a) (w 0x13e0cf801b05a6 0x347c1ee83e101a1 0x12a2068c01b033e 0x94c1e6414d829a))) (q (q (w 0x5340ac8a9f081a 0x13c155857501a2 0x1ae413880a301c6 0x2840df82830402) (w 0x6c0cf80e506fe 0x32040ac404f820e 0xf41ca40d18086 0x964104833d01a2)) (q (w 0x2a400d85bf0c36 0xfa201ec107033e 0x5361e680d1872e 0x564021840d072a) (w 0x2e44027803d000e 0xa0c68f841d00c6 0x1040df86b90402 0x354054837f04e2))))) (q (q (q (q (w 0x38c07280e7033e 0x33c01580a30142 0x53201ec1070036 0x93c21840418402) (w 0x112428681bb036e 0x1abc5c88a630832 0x1e6c2df861b0e12 0x72c0358d44809f)) (q (w 0x13c1e483af0c6a 0x21c42df85d70c36 0x1044b882070a36 0x3b4054801b03c6) (w 0xd5c3cd841d1722 0xea42964041881a 0x10620680ed0082 0x298c1ee822b0075))) (q (q (w 0xec1e78c08809f 0x10745c880630456 0xe5c075406b8f36 0xec20085430d1a) (w 0x1e6c20e806b07be 0xee083840d00c6 0x175c30d827d1a89 0x21c42df8a1f16d6)) (q (w 0xec1d786350396 0x1041ca804f0792 0x6c20e80631722 0xd5c3cd835d0152) (w 0xe5c2a0403b820e 0x158422385ef052e 0x41c113803909da 0x2a1c2d28b0a8083)))) (q (q (q (w 0x2432027c7c70fa6 0x1c1c2d1878303e6 0x13842f7850b0aa2 0xa5c1db844708c2) (w 0x9ac0258033009e 0xebc17282e70082 0xd741a080a90792 0x174c0fd81c1081a)) (q (w 0x30b40eb87090d5e 0x28c0a5803b0506 0x35407380e30142 0x53c06780e501da) (w 0x1e6c00d8adf0056 0x106083803d06ae 0x104254803304c5 0x39c06a803b0506))) (q (q (w 0x33c05180e301ca 0x52c0a780ed0036 0x111a01dc02b007a 0x10617a84ed06da) (w 0x24c117832708fd 0xb9c12e825b05fa 0x1f3a027c29305ca 0x93c13984f90406)) (q (w 0x146c2b685671096 0x13c0e081c9040e 0x1a540f084050706 0x186c2ec86bd0a12) (w 0x27b433b85d30d92 0x21c438488430b7e 0x111c27081e50f36 0xd5c1e48adf0682))))))) (q (q (q (q (q (q (w 0x3441dc404f8036 0x2b7c2a58041009e 0x12c1ab879b0036 0x102448c819f0102) (w 0x12a420e835d0512 0x24a4040803300ba 0x52c3cd803b0512 0xf41ab80ed029e)) (q (w 0x39407180a10146 0x67c06a80a90056 0xae073801b019e 0x2e4434a8a1f10fd) (w 0x1e6c2df861b083a 0x307c24b403b8792 0x1e6c1fe86950eee 0xf24132841d1722))) (q (q (w 0x40400e81f903fe 0x2b7c0768143113a 0x67c00d834106ba 0xd4091802f0206) (w 0xf608381210f36 0x243201dc01b0075 0x1063cd876f003e 0x13e34a86350ef9)) (q (w 0x10402780d10a2d 0x1e6c20e8b910036 0x7d4031c37f04e2 0x1ae41bf82010506) (w 0x1ae081819f062e 0x1a5446682970ee1 0x3940ad8093800e 0x48c08180a905f2)))) (q (q (q (w 0x2c3c03181210f36 0x774081819f0516 0x6c054812100d6 0x394049812e80c7) (w 0x24e3cd80a905f2 0x2840118393025d 0x9fc068c1bf189e 0x67c049837f00c6)) (q (w 0x48401e806b0206 0x33c073802b0246 0x41c054801b01aa 0xac09080a90082) (w 0x227406840638036 0x41c0cf826b04fe 0x105c258803a81a3 0x13c2068401072a))) (q (q (w 0x313c0a280a3037e 0xa403183cb0202 0x24c1bf8b0f04e2 0x1e6c20e8b910082) (w 0x1ac068819f0206 0x2a401e80d5006e 0xbc0918121006a 0x6c06780e70056)) (q (w 0x112c18c4035820e 0x4bc00382af05aa 0xa1c1bc80e3037e 0xbc0cf80870106) (w 0x48401e806b0052 0x33c073802b0246 0x41c054801b01aa 0x1f462781be8077))))) (q (q (q (q (w 0x41c0cf837f1352 0x1040748b648083 0xa4017819f0076 0xac090803d00d6) (w 0x2a400d80cf01ce 0x41c1ca4029806a 0xd6083885c8057 0x6fa01dc1071065)) (q (w 0x41c40f403d820e 0x13e0838a9e8083 0x2e92031c1071579 0x41c24e406b820e) (w 0x20e0838ad080fb 0x752043c107078d 0x41c44e4093820e 0x14ec27082e881a3))) (q (q (w 0x25448f842481c7 0xe8431e8825086a 0x25648689af00ae 0x13844a2828d0a31) (w 0x21d465485290672 0x73c12686a50efe 0x9fc5e1877106a6 0xda2072c2710506)) (q (w 0x19d420140e786ea 0x1e741b383830702 0x21c400c87c301ce 0xe0c1c0840281cf) (w 0x1ec2073c0e70cee 0x2a82073c0e70036 0x3a617f81b50546 0x3a400981d90551)))) (q (q (q (w 0x2c2009c2ff099a 0xe9a055c0e70156 0x273404680110766 0x39c02c836b0e1a) (w 0x3a624286fa8163 0x5cc18080890df5 0x292c00d8345003e 0x1d0439a85890bb6)) (q (w 0x210c37b80e90e76 0xccc397408981ce 0x2243a6818f01d3 0x119c22283ba8113) (w 0x3b60d9821c81d7 0x2dea083c2ff088d 0x4a0a2c02b010e 0x343a009c2a90612))) (q (q (w 0x89c0098447036a 0x5141c68b8f07ea 0x4e17f847d070e 0x21c0a2838708cd) (w 0xfd46bc8012810f 0x104c00d808705fe 0xbfc0438b8f0072 0x615b80008027)) (q (w 0x348439b83670e71 0x5161b387c0810f 0x1d4c26388990f59 0x5fc0438c010f32) (w 0x6c46a8d1f032a 0x53e1ba86ea829b 0xfbc5dc415b829a 0xccc12041698036)))))) (q (q (q (q (q (w 0x162418188390272 0x5a439d87d317c6 0x5340ad87af1772 0xb8a09cc01b0032) (w 0x1bac0018d1d0252 0x643d7813904f2 0x4a419540198036 0x6c68e80030032)) (q (w 0x1bac00d83310dd6 0x1eb200cc14d0272 0x3c3cc4139828a 0x4e428e84850fc2) (w 0x302c043817f03ee 0x6c13088d50336 0x25e43de400f829e 0x1c3428d83970786))) (q (q (w 0xd9c029827715de 0x24440078c0b0032 0x12140bf84dd0d3a 0x23540cd80870272) (w 0x14e00d8261029e 0x17e429d865f0f51 0x23b42de8209069e 0x42c784c7160a)) (q (w 0x250c18185af0a4a 0x14c3cc87530f0a 0x246c46b882b160e 0x137434b86990d36) (w 0x3c2828139090a 0x53c46a8087032a 0x39c00d826102fe 0xdf40c980d28003)))) (q (q (q (w 0xcac00d88d911c2 0x2ee400c8d1d0252 0x6c001801b0002 0x26443c840018002) (w 0x21c2001c1a7035a 0x42df400f8002 0x14e00085f28033 0x36a043c001109d)) (q (w 0x39c00080e10762 0x5160008c088273 0x15320a6c0e70de9 0x8a425182ff006e) (w 0xbac0e685cc806f 0x39c061877305ce 0xd04194414f8002 0x99c46f837e82b7))) (q (q (w 0x64e000884282d3 0x96a0cdc0011091 0x412c41af8002 0x6ee0008256836f) (w 0x5b20dfc00104b9 0x40b5416d8002 0x73e00082e482d7 0xb9a0eac00105c1)) (q (w 0x448641d98002 0x78e000884c83c3 0x27ca0fbc0011355 0x446641f98002) (w 0x80e00086fa83f7 0x27b210ec0010e11 0x4385422b8002 0x90607385c6847b))))) (q (q (q (q (w 0x1732002c0e70009 0x39c2e7425381ce 0x966073865084af 0x197212dc0e70c49) (w 0x39c2fe425d81ce 0x98e07385c084c3 0x26ba132c0e714a5 0x39c51942678002)) (q (w 0x9f6000841c84d3 0x2c12140c0e71661 0x39c20a428b81ce 0xade0738b9e8547) (w 0x113a168c0011095 0x434142e18002 0xb9600089b685c7 0x11da173c0011971))) (q (q (w 0x39c65542f381ce 0xc2600085da85eb 0x2b1a186c001092d 0x4352431981ce) (w 0xcc60738a8a8657 0x6221b3c0e70dbd 0x39c3f3418981ce 0xdae0008c6a86d3)) (q (w 0x2dc21bec0e70bf5 0x39c26043818002 0x46607381188707 0x35ea14fc0e7053d) (w 0x406c438f8002 0xe560008b0a81b3 0x22421cfc00113dd 0x442243a78002)))) (q (q (q (w 0xe76000839c875f 0x123a150c0010541 0x42fa43b78002 0xf0e0008a4a8773) (w 0x12e21e3c0010c79 0x451843c98002 0xf3607386108797 0x15ba1eac00118b5)) (q (w 0x42af43e38002 0xfce000861287df 0x14c21fac0010cfd 0x39c18243fb8002) (w 0xab600082ac860b 0x1b21fec0010dad 0x20da036c0e70002 0x434344018002))) (q (q (w 0x4073864a8813 0x31e00080c68817 0x1db2048c0010121 0x406f440d8002) (w 0x39c000811681bf 0xae600082b8822f 0x36a070c0e701c1 0x406b40db8002)) (q (w 0x37600080dc81af 0x5ce073800102e5 0x42a065c0010195 0x41f4410b81ce) (w 0x276000809c87d3 0x1ea1c5c0010715 0x4412407b8002 0x1056000869e881f)))))))) (q (q (q (q (q (q (q (w 0x5ba1acc00106b1 0x44f8416f8002 0x33600080cc882f 0x252220ec0010935) (w 0x40b244258002 0x403c416581ce 0x9be000826e80f3 0x252153c001054d)) (q (w 0x2c204ac0e70002 0x404440b18002 0x600085788113 0x1c60cd807103f5) (w 0x11d2073c20517a5 0xc940db4205830a 0xa9e1538714864b 0x61c3bf8a1f12f1))) (q (q (w 0x10ce1f7874e8863 0x73a222c2d3094d 0xe5c05488fd0baa 0xada20cc4190932) (w 0x40c20642338466 0x112652383cc856f 0x2fe05f845304ca 0x80a029c05306b1)) (q (w 0x11363a0844b896a 0x21a227c6330031 0x40c1d7445988da 0x15c088825688bb) (w 0x1b405581e104ce 0xb8a036c7870f6e 0x3c33b840507ce 0xec413180e08157)))) (q (q (q (w 0x12542018405001a 0x12d41e140e18222 0x21c23d825a8223 0x11b4101440386ce) (w 0x1186681877088bf 0x11d63a681850f05 0x7c23bc30303ed 0x3ac177447f8036)) (q (w 0xb4c03880a90776 0x30dc1018c1f003e 0x61400f84750606 0x61423a8c3708fe) (w 0x2fb410140eb8036 0xccc67242ef97ba 0x135c24280e88607 0x62c0c782ef0606))) (q (q (w 0x3a60c9869701d6 0xb4c08f8b3d0e41 0x3ac074817f026a 0x110c24282ac81d3) (w 0x6c00f83330e5e 0x3ae07480eb031e 0x3ac5ee84770ed1 0x6c00f818b01d2)) (q (w 0x3ae0bf8c7281d3 0x1ba430d834502c9 0x6c00f80fd0032 0x4d41a486e8826b) (w 0x4d6089801b003e 0x59600d89211351 0x1cec1a081710455 0x1d041448d7306fe))))) (q (q (q (q (w 0x154420987488317 0x10142b585cb079e 0x19dc1d3874700b2 0x1d040c9800f0d92) (w 0xdfc142827d04e2 0x1d340c58b9506b6 0x5940bf809b0e66 0x62e0748d351a82)) (q (w 0xab616682c105f5 0xab40ab841108b9 0x40c64541578596 0x10441c380a5075e) (w 0x113423681571822 0x34d400d817f000e 0x1d0425a818b1a82 0x1cea052c0e90136))) (q (q (w 0x3a40528357027a 0x77a052cd411a6a 0x1cec0898297096a 0x29e209ec34106ae) (w 0x120423d89a304b2 0x1b9c493855d0522 0x4440b982b903ee 0x162406c8193043a)) (q (w 0x1cd43a182f9096a 0x26c3a0874d014a 0x2e540f2801b003e 0x35040748d3502ca) (w 0x5fc5ca828906fe 0x29409e8d4102ca 0x1d0469a87330e9a 0x6c00f80e90136)))) (q (q (q (w 0xc042ae864482af 0x12d40b983090222 0x34d409887350e86 0x9f409a801b003e) (w 0x1d0c0bf837f050a 0x1ccc09e8d410e6a 0x44600d801f1a6a 0x44417c873502e5)) (q (w 0x1d043a680a50562 0x29607481570136 0x222057c0af18bd 0xccc04d8d4915fe) (w 0x22605280e9015e 0xbc38782cf08c5 0x19dc2038397004e 0x1c226800f08da))) (q (q (w 0x2bc075804b0112 0x5fc074809b014a 0x98c27d85c8804f 0x6a414b820b0aee) (w 0x54c16288dc8113 0x1a5204dc35b007e 0x307a052c0fd1a32 0x9f4184800f0496)) (q (w 0x13ac235839700ba 0x20404583f100c6 0x74245803b008e 0x174363820280bb) (w 0x5c434c405d88da 0x1b1c3fd87d309ae 0xd9c34a40af8f06 0x222434888be81d3)))))) (q (q (q (q (q (w 0xcac2a983ed045e 0xe543fa84131a02 0x1bdc36484b5097e 0x135c20383770326) (w 0x64c00786970cee 0x1e2c17484e1015e 0x18c1f2804b00ba 0xec04083f907e2)) (q (w 0x52c05b846d0916 0x3dc0a180ff0c5a 0xf141a082a90052 0xa2435c801d062e) (w 0x6c01381b503ca 0x2afc068405d82fe 0x18e1bf812f01de 0x34e40228159005e))) (q (q (w 0x12d46ae837f062a 0x12bc02e817f004e 0x56205bc123015f 0x5fc05b80eb807e) (w 0x11941fd40b7895e 0x129a088c411052e 0x2e9c20f811100ea 0xd041ad835d0fb6)) (q (w 0x7c25780af016e 0xd8a03ac05d0036 0xd743ed841f0612 0x17400d834106b6) (w 0x11b451c40af80ea 0x16240cd81fb07f6 0xd8c20f8ba7052e 0x17400d801f0fb6)))) (q (q (q (w 0x2bc1bf831505f2 0x22a05bc02702fe 0x54c02780ef111a 0x114014812302b2) (w 0x2bc1bf8027016e 0x10fc073404582fe 0x2e6a057c12f08ce 0x2bc01d80f50082)) (q (w 0x33c43ed40af825e 0x39c0318447005e 0x28c079846706da 0xdfc18a8897015e) (w 0x5fc01380290036 0xd8a031c04500ba 0x111c089829703be 0x357456f8ba70fb6))) (q (q (w 0xd041ad835d1166 0x7c03a804500c6 0xf2022c05d0036 0x11436283150586) (w 0xf2022c05d004e 0x48404d4063850e 0x11402e817f00c6 0xabc26882d480c7)) (q (w 0x54c0ae8123000e 0x284014803f01f6 0x18c01e801b062a 0xa1c02e817f004e) (w 0x10440fe4063808a 0x18c1ad803c80eb 0x11602e8045050e 0x1761ed81831785))))) (q (q (q (q (w 0x18e0c180450491 0x105c3bf8a0301d9 0x2f04230834b013a 0x106204dc74f098e) (w 0xdec1c7877708da 0xa3422781d4815f 0x2bc3b882210672 0x1e0c617877d0396)) (q (w 0x2de1a68308815f 0x155a073c4c702e6 0x9f407380af073a 0x1dac17c84c70136) (w 0x1e0c00d801f0e9e 0x5fc031828706fe 0x11401386b900ba 0x1e0c4a28bc680bb))) (q (q (w 0x13842a4877e80c7 0x18e14b8063082e 0xbea04dcadf088d 0x16ec169858715be) (w 0x64c1bd86f70eee 0x131c03180af8682 0xd5411f824708c2 0x1741a0801b003e)) (q (w 0xd7a031c0450e9e 0x18c02e804513ea 0x18e0c1824880bb 0x1df202ec04500ba) (w 0x105c04e8a03074e 0x39e263834b0f06 0x39a07ac09d0f05 0x3d4057837f04e2)))) (q (q (q (w 0x6c0bf8771098e 0x924013805d062a 0x1141248183008a 0xd4c15288dc815f) (w 0xb9c16d81f081cf 0x32842e486a90c16 0x5cc526834f0602 0x249c07385890612)) (q (w 0x6410e86f70c36 0x1dac3c184c70326 0xac400d801f0ef2 0x9f412482710636) (w 0x5fc1a9837f050a 0x9c02e8315015e 0x271c2bb405d808a 0x60c02e40af8eb6))) (q (q (w 0x3a2022c0450492 0x70c0e485c906d2 0x186c0db81af0416 0xa40d2405d8032) (w 0x5fc0508315036a 0x39e0228b47004e 0x3a60228029168d 0x1145a3817f05d9)) (q (w 0x1ba468a8c1e81eb 0x1ddc60f830d0612 0x7c5a383570682 0x64439141118036) (w 0x8ac08881870e3a 0x7cc02181550206 0x2b7c06880fb0076 0xd5c1a0801b003e))))))) (q (q (q (q (q (q (w 0x2d1c07a835d01d2 0x10e0bf8027008a 0x20a07ac123168d 0x8407a8235005a) (w 0x3a41b781a501ee 0x1145a3802702fe 0x5fc021831f0086 0x11a2010c045168e)) (q (w 0x122c07480f9077e 0x2d1c013817f009e 0xfda021c021008a 0x3d623681930d2e) (w 0xe4c011831701f6 0x84022802702fe 0x3e2021c0e90086 0x3a4021802101ea))) (q (q (w 0xaa010c02702fe 0x339418840438752 0x20e1ee808281eb 0x280a07ac18701e9) (w 0x3d460f877d082e 0x87434986af10c2 0xdb404d84e1001e 0xdfc1a081430106)) (q (w 0xac01181ff078a 0x11a42088397077e 0x7cc05180e708ce 0x5fc07480ff0036) (w 0x1145a380270042 0x164c1a282be8047 0xe5c5c883e88137 0xf7c46240f9808a)))) (q (q (q (w 0x48e21882a68223 0xb0c0c986c90222 0x9f400d801f168e 0xf41ae837f04fe) (w 0xec5a380e702fe 0x44602280270046 0x1741be82fd0135 0x6bc10e87150e3a)) (q (w 0x6430d81b70352 0x30bc2d8819c80bb 0x1df42b584d706fa 0x6bc02e81870ee2) (w 0x48c5c88635036e 0x1b9c30d892719d6 0x6410e86970d92 0x9c410081f50326))) (q (q (w 0x102202ec46d03e6 0x6bc0e082070a36 0x41a04dc0190c36 0x146c1de85a90b12) (w 0x16240098894820f 0x6c2091c5a90a16 0x159444485bd05ea 0xc7427081230a4a)) (q (w 0x81c0e081bf0412 0x1bdc30d86af020e 0x1c9438b82a70dce 0x64c00c821d04e6) (w 0x26c50f8b6b030e 0x1741bf83411722 0x7cc04c817f0552 0x39c074801b003e))))) (q (q (q (q (w 0x8c078804508da 0x7940d98021004e 0x824541405d8222 0xd5c00c861b036e) (w 0x2e441388045168e 0x2d1c013805d0d8a 0x3d460f405d808a 0x20c5ac84d70822)) (q (w 0x1a5c0748b4703ae 0x11400786930326 0xdfc3628143185a 0x44402e827d0506) (w 0x8c236848b0076 0x2d1c013802102fe 0x3e42344023808a 0x9c010802301e6))) (q (q (w 0xde4616827d01d2 0x124015403b8046 0x195c632821b0752 0xde4234803b03ba) (w 0x3a4051801b02fe 0xc5c01e80f306de 0x2d1c01380210046 0x2282010c04501ce)) (q (w 0x841d6817f005e 0xa2c2b34021804e 0x16a432c83b68047 0x11cc0c986c90dce) (w 0xee02d80d4804f 0x12a4022cd010405 0x1040518143006a 0xec07f80f708da)))) (q (q (q (w 0x8400d80810116 0x2ec418b8289003a 0xd60bf835d06b6 0x129c17d80010fed) (w 0x941e0802b087a 0x8413c8adf0076 0x2ec414483570036 0x2a4236835d06b6)) (q (w 0x11c08080f70f16 0xd40a8814b028e 0xd745d88317003a 0xd62000c17f06b6) (w 0x46c06a40258206 0x12bc22f801b01f6 0x2ec4050814902ba 0x1ae4010817f1352))) (q (q (w 0xbea015c03f0002 0x1f3c44b80c30e4e 0x1ef408d81210efe 0x20ac2d6858705f2) (w 0x135c351869b0c66 0x5240ae84af085e 0xbe401f801b02fe 0x8413c881508e6)) (q (w 0x56201ac0010056 0x2afc10184af005e 0x11cc143803501de 0xac18a88151762) (w 0x1ae4010827902fe 0x112000c03f0002 0x1dfc0e9817f0882 0x840008749030a)))))) (q (q (q (q (q (w 0xcc50084a48003 0x3404390864f0152 0x1a2c13c84d7095e 0x1d24010800f1156) (w 0x1cac0c3877f031e 0x8413c81e70002 0x1fdc25b82028003 0x155c0c6872b0882)) (q (w 0x79c000876502fe 0x21c000c02104f2 0xd60f387ea8057 0x1fac450802f0759) (w 0xac0cc881508e6 0x99c51c83ae8077 0x1060148466807f 0xa5c11586d90536))) (q (q (w 0x11600d87bd0f9e 0x1724307875b0429 0x9ec1a3836704a6 0x30405d86550dd2) (w 0x11e14b8d25020a 0x1f3c02380450ec9 0x6c3de88010f26 0x18cc432803b0efe)) (q (w 0x11640a80190bb2 0x104411586d90d75 0x15d468084da808f 0x40208047051a) (w 0x64c34b88150076 0xc042d54041808a 0x11ec0428281008b 0x16241cf895b0902)))) (q (q (q (w 0x1bdc37380010f26 0x10441fd40478326 0x131c05b80468093 0x6c3de80410eca) (w 0x11b40154041902a 0xfbc3b240418082 0x11e01d80010052 0x11c02ec4590931)) (q (w 0x99a020c0410002 0x19dc25980e10806 0x21c007848105c6 0x1fdc00088010f26) (w 0x1ef440a8041008f 0xd401d877f0036 0xfd201ac001010e 0x15c151403b8206))) (q (q (w 0xd404f87488083 0x34170402b8056 0xa5c0ec40358016 0x7b40f481ba8103) (w 0x2f422982648107 0x22e10c827c810b 0x7da04cc11504f9 0x9fc076409b8816)) (q (w 0x94c302409f8036 0x76418080a183a2 0x6431982970e4e 0x20606180808147) (w 0x2de3e387c503f1 0x2f6042844909b5 0x39e3de83c90f69 0x3a60d481a7037d))))) (q (q (q (q (w 0x21a076c8d304dd 0x19cc24f40ef8f8a 0x3ce28e802681e3 0x1fec40883f31029) (w 0x1e0c150872e81eb 0x3de00780d70bae 0x114c3c186b1080d 0x3dc04380d70cee)) (q (w 0x30c12a40f7801e 0x1e5c04a881081f3 0xf3207dc08708e6 0x95c3544085810a) (w 0x9ac13e40ff89d2 0x41e08b87f68203 0x1ebc088ccbb0805 0x22ac19a87c90fa6))) (q (q (w 0x11b406e4115801e 0xa74198862681bb 0x136a08dc2b5011e 0x94c30741238986) (w 0x19dc06e412f842a 0x64007808710ca 0xa8c09183cc81bb 0x64c13380570d2e)) (q (w 0x30c09ac1e1010e 0x4f640487970f82 0x50e27b84f90acd 0x32ec12e847b09b9) (w 0x7ac03c41478246 0x181c65085ab16e6 0x1624367810b028e 0x3040b64079852e)))) (q (q (q (w 0x52e03e82788293 0x1b3c2ac858701c5 0xec13340e3841e 0x78402082668077) (w 0x30405d82568083 0xc9c0ec41518082 0x556648881482a7 0x17220abc44504f1)) (q (w 0x56608983690fe2 0x57610785590a75 0x5c610782370a75 0x12bc191829b094d) (w 0x40c2c483c30b72 0x61607084da82e7 0x52e05480c30295 0x121a07cc0f904f1))) (q (q (w 0xfa0c5c4db095e 0xfe25a81f908da 0x63e27d84f90b71 0x116c04b825700d1) (w 0x1a634585d702de 0x1f1a04bc6ab0285 0x15c0a44191882a 0xe9404882628293)) (q (w 0x36c17183d70272 0x1e243e687cf010e 0x35dc0b640918f92 0x1a5c47486a310ca) (w 0x25405e808681b7 0x1a5c3e487cd0742 0xc00786770326 0x1e4a001c21d0d5e))))))))) (q (q (q (q (q (q (q (q (w 0x2f60d481ad07da 0x9bc09a81230109 0x1a5c3db87af0f0e 0x21600786770326) (w 0x2860f481a70141 0x64c0208697028d 0x1fec39f87f10f1a 0x51a09ac1910e7e)) (q (w 0x1fec3c687f102a2 0x5460c98697082a 0x4563c481150f8d 0x4d600d813502a2) (w 0x4d40b6c4150f69 0x1c9403c41358036 0x183414282150d62 0x8c4025824104d6))) (q (q (w 0x1ba40b581a90412 0x1a5c06080bb0caa 0x175c65286f70dce 0x9f410e85d3001e) (w 0x3c33b8d7480f3 0x1e40b3819188b2 0x1e606e80a90a0a 0x5141ec8097022d)) (q (w 0x103405582a30cd6 0x186c03c805901d2 0x1e606084910032 0x1f2404bc257028d) (w 0x2ec0c986970f12 0x1e40cec7d30182 0x1e609a80c304f2 0x119c23484270085)))) (q (q (q (w 0x9b4051828e8087 0x9f40ec81c1034e 0x12c0288057021e 0x78413387d50ba6) (w 0x28e2828297043a 0x7040ec8299012d 0x9f438e828504da 0x174c025805100ae)) (q (w 0x8740f087d50d2e 0x1f4c3c487c90326 0x172028c0790146 0x9e402881350152) (w 0xa403e40578186 0x21c239813c8053 0x414124802904f2 0x57c00d82670206))) (q (q (w 0x11143e24029826a 0xb8c0438103095e 0x14409a802904ce 0x11cc01d402980ae) (w 0x43c05081d88077 0x12a2028c2970e4e 0x27402bc7550996 0xf7400d828518ca)) (q (w 0x108c081805680bb 0x17413e8cd9081a 0x374021871b07ba 0x175c3e0806502be) (w 0x3b4054801b001e 0xa400d87af026a 0x10c02081468087 0x1edc3e081930d2e))))) (q (q (q (q (w 0x6c01487870f5e 0x10e03f80ec8083 0x6c09a80290082 0xf5412b86468053) (w 0x8ac35e82110a6e 0x15dc2c487fa8083 0x1761ff800080af 0x6dc1ff84e50111)) (q (w 0x6430d821d124e 0x93c0ad837e80f3 0xaec2bb407d84e2 0x1f41ff807909ca) (w 0x7240e182a30d52 0x176417c82930102 0x43c2e989270c36 0x87400c81fb02c2))) (q (q (w 0x14140af8297014a 0x6c00f80c302fe 0x1e6014802104f2 0xe8c5cc83e70709) (w 0x1a2c48e82030732 0x10143e28089801e 0x29404bc00f0cee 0x1e43e487891a32)) (q (w 0x6c00f80c302be 0x1e6014802104f2 0x319c0f984e10ca5 0x7040b48283050a) (w 0x249c2ec82f90102 0x87400c81fb0ba6 0x30c0bf815f052e 0x8413c801b003e)))) (q (q (q (w 0x1f142c4809a813b 0x2743e487890fa6 0x6c014801f0042 0x5d203cc07904fa) (w 0xa8c10582530d52 0x1ba43cf8329021e 0x176410e8927052e 0x26e0e481a70032)) (q (w 0x26c07e81610649 0x176430d817f00fa 0x30c0fd82f90032 0x8742e98081052e) (w 0x6c00f802104f2 0xa4c3f881068137 0x9e406181610226 0xbe43b9409d8042))) (q (q (w 0x6c04e801e8143 0x28e08981bc813b 0xf4c27c846f04b5 0x104460e83991732) (w 0x1a0425684e70cb6 0xda415183cf0d52 0xa4c21281c90082 0x30c0818161021e)) (q (w 0x186c007868b0002 0x9e411586bd0032 0x30c1ac84910042 0x8413c800f0bae) (w 0x7c13e80790a0a 0xd62020c01b0052 0x3c2eb8041013a 0x9e400d801f0186)))))) (q (q (q (q (q (w 0x10613e80290042 0x9f4187839716c5 0xbfc00d800f0cee 0x105a020c0790082) (w 0x7645cc832309aa 0xd9423e81c10822 0x8413c801f0186 0xbe40e08168813b)) (q (w 0x8742e981fb03b2 0x532052c0190bb2 0x10442078b9908de 0xf3c1e984f9095a) (w 0x6ac193853f0a76 0x1af4007868b0186 0x37608781030456 0x37207ec27112f1))) (q (q (w 0x1a2c000809d09c2 0x9e410e85d3001e 0x290204ec01f0042 0x73c19680dd85f2) (w 0x9b413581c10412 0x30c0bf86950096 0x642ec821d0ba6 0x6c00f802104f2)) (q (w 0x30c04e80a4820b 0x1b2407e810502fe 0x7c01082790326 0x10400080790036) (w 0x14d4044409d8052 0x44c04e87f1080a 0x2940d5810502c2 0x3c364867701fa)))) (q (q (q (w 0x30c0bf80010326 0x8413c801b003e 0x76a000c0410052 0x1e4020800105fe) (w 0x8404b82788003 0x1e243e4801b003e 0x346434a80290002 0x9e400d801f0186)) (q (w 0x9f4000815f0042 0x104403840418052 0x1f140138b990b46 0x3c34580c30fa6) (w 0x66a038c02104f2 0x1f3c03883cb01ba 0xa1400d801f02fe 0x1043e287d300f2))) (q (q (w 0x8400081870e3a 0x10414281090052 0xa400081870e3a 0x1ef462c83ec8003) (w 0x1ff408540298bbe 0x15a433d81a70396 0x174c1088029052e 0xac00c861b043a)) (q (w 0x202014c01b0002 0x9e400f809b0396 0x9e2020c01b0042 0x9f4014841f010a) (w 0x1c600d800109da 0x62203cc7fd022d 0x9cc0ec8323031e 0x1e441181cb04ea))))) (q (q (q (q (w 0x64c37b802b017a 0x6430d821d0ba6 0x2b6402a86730186 0x25e13e800f0bae) (w 0x26e13a82730311 0x107c13c809700e1 0x6c276827d0052 0xa4c03c40718002)) (q (w 0x73a04bc2110736 0x208c0e5827118f6 0x6ac1a08079013b 0x25c0b0832f1036) (w 0x6430d821d0ba6 0x30c00d801f02fe 0x9e40388097803e 0x4276801b083e))) (q (q (w 0x1c613e80290056 0x1cfc197811b1035 0x1ed43c3815f00f6 0xa4015801b1042) (w 0x45a014c07104fa 0x1ee089878d0fe2 0x26c27b84f50a15 0x6ac10e86af00f2)) (q (w 0x30416f82110702 0xa403d8267065e 0x1c413e802b0002 0x8404b82788053) (w 0x400d827d0052 0x14743e040298056 0x6c3dd802b146a 0x1c600081930d92)))) (q (q (q (w 0x42a981731021 0x87449381930dee 0x15dc21c842080f3 0x1e4271807b8af6) (w 0x30c06082a30d02 0x43c089821d124e 0x33203cc0bd052e 0x15dc1758555041e)) (q (w 0x2c129805109c6 0x1e40f0872703b2 0x249c2e9824d017a 0x2e14b810f043a) (w 0x252028c0011021 0x1440618113017a 0x107c13c80c30076 0xac276801b0016))) (q (q (w 0x2e00080710052 0x1a5c01dc31909b5 0x34da028c7f10326 0x7340f0800d11fa) (w 0x276c02882a30182 0x2c41e878d0aa6 0x64c364802b0226 0x4038821d0d5e)) (q (w 0x162429380448017 0x1ff41a285c91022 0x1433e807b09c6 0x195411881a904c6) (w 0x124420f86e9052e 0x249c0c986e70036 0x1fd2002c279043a 0x95c01d400d807e))))))) (q (q (q (q (q (q (w 0x154c01f89db0fe2 0xee0c986c90d2e 0x30405d802b017a 0x304002800d04ce) (w 0x19cc13382790176 0x175c01584ed0016 0x160008071001e 0x5cc14680751731)) (q (w 0xa1440880a508e6 0x13b43fa87290aa6 0xa40c3817f0056 0x1bdc00f82790186) (w 0x249c007868b0326 0x6c0028021043a 0xdaa005c1130002 0x53c256820f079e))) (q (q (w 0x15ec2bb81a70822 0x9e414b84e30102 0x40c00d801f0042 0x8400b4045821e) (w 0x105c1a28596802f 0x11bc23986e101b2 0x196c48e864d09aa 0x7c13c80c3002e)) (q (w 0x43c089800f0d16 0x8742e98927008a 0x14015801b0042 0x3cc69b40178016) (w 0x9e40058017008b 0x412005c0050042 0x20200bc729050a 0x8742e9865512c2)))) (q (q (q (w 0x14606186950096 0x9c414286370e5d 0x5c0c986c9020a 0xa4002800b030e) (w 0x89c18e40058002 0x41da8005013e 0x5e25782e28017 0x30c07d4029888a)) (q (w 0x544000802904f2 0xa600581130206 0x2c01480431041 0x8c4097400b8036) (w 0x1ba432a80bb0352 0x98406240298012 0x2a3c23d83050902 0x232c28e85a91346))) (q (q (w 0x6c3c387b70f82 0x58c0478349010a 0x27c18e82090c72 0x329437386c9076a) (w 0x5ac01487bb0012 0x4133800f0bae 0x14299824d0016 0xb4c5ac40098036)) (q (w 0x2413380a901f2 0x1400580010036 0x9e2014c1510013 0x1ed43e080d7007e) (w 0x24005801b0052 0xaec02480c68013 0x2dcc10581ed1282 0x13940e5839b0c6a))))) (q (q (q (q (w 0xa8c354868100f6 0x14cc087816701d2 0x124400c861b124e 0x143ea80c30182) (w 0x9f410e85d3052e 0x2413e840d0012 0x9c4331837e8017 0x82417c81a30c6a)) (q (w 0x2dcc39181670dda 0x24d403b81d90cf6 0x9f400d8113107a 0x6430d821d0ba6) (w 0x103414b8001076a 0x2413e80050016 0xc9c04d86c28017 0x40c0a587d48053))) (q (q (w 0xbf469b403f881a 0x82c13a81d502b2 0x3041cd8635064e 0x20f410e85d302ce) (w 0x1e3400d8001126a 0x15401440438226 0x1fc402181e103b2 0x6c089883d126a)) (q (w 0x6430d821d0ba6 0x6b407f40298002 0xfc014840c8087 0x2e004827d0016) (w 0x208466c80b509b5 0xa613e815f0206 0x103201fc481010d 0x3c34b86770052)))) (q (q (q (w 0x2400d827d194a 0xed409f40098016 0x9f422780408017 0x224202400b8016) (w 0x1ff43c8881108e6 0x845c982788053 0x9e4014800f0cee 0x840078677003e)) (q (w 0x532024c1610036 0x29421b82950986 0x80c142891d08ae 0x1e44408872908e6) (w 0x9e4061817f0ffa 0x3c3458187003e 0x292038c01b0042 0x7cc14283a100d2))) (q (q (w 0x30c0bf815f0f2e 0x6c00f802104f2 0x1a2c03880b9001e 0x8413c80c3001e) (w 0x124034c01b003e 0x4004800b0922 0x54c1cd4005800a 0xa413c400b8396)) (q (w 0x840078677003e 0x2c0b080010036 0x7c13c80c302c2 0x1410e85d304fa) (w 0xa600d80090042 0xa4024c0c300a5 0x8413c800504fa 0x1600d8009003e)))))) (q (q (q (q (q (w 0x14405282850145 0x5fc14b804104fa 0x1400f82790186 0x24010821d0ba6) (w 0x11441e40298036 0x24010800504f2 0x5bc06f40058002 0x8413c87971012)) (q (w 0x1c405c800f0bae 0x30c007868b00d2 0x6c00f802104f2 0x58c06e81ce8083) (w 0x9ac13682090382 0x9e2022c21d0ba6 0x9f2028c02101e6 0xa400280410092))) (q (q (w 0x7c01082790002 0x762002c0090036 0x8742e981e118ba 0x101c1d883828013) (w 0x24404384db0232 0x19dc0c986970f92 0x30412b8167001e 0xa63c487af0176)) (q (w 0xf5429c82990465 0x12a420883cf0af6 0x136c3e384af094e 0x64c34b87af0122) (w 0x8ac35e821d124e 0x6c0f08035026e 0x400287cd0f9e 0x14000801b0052)))) (q (q (q (w 0x55a014c103049a 0x61425787c70006 0x1e243e4808709b6 0x3c33b81930d2e) (w 0x401480038206 0x32ec3e94029800a 0x10ec1f5836704b6 0x1e243e4808709b6)) (q (w 0x1af40c986970f9e 0x1ebc01482670456 0x1400081370036 0x10620f8114806b) (w 0x99c3398279006a 0x175c27687af0052 0x14000801b001e 0x1f3c09d87d28053))) (q (q (w 0x1ebc0e5821d0d5e 0xd600087cd0036 0x13b4061804104f1 0xd400d87af0002) (w 0x106002802904fa 0x73c02a82b3053d 0x10413381e103b2 0xa413e81cb006a)) (q (w 0x8742e987af0f9a 0xa600280010036 0xd63e680510fa5 0x1401480418002) (w 0x1abc021850a8053 0x8c4d14043843a 0x147402181c705ba 0x30405d87d3007e))))) (q (q (q (q (w 0x14cc3d787cd0f12 0x64c37386c90052 0x8e000801b000a 0x4011800304cd) (w 0xe0028041000a 0x18d41178253042d 0x2ec06081670736 0x95c0a387d28047)) (q (w 0x6c0ce87ae8053 0xa640144041800a 0x9f438e82850012 0x78468c82a10292) (w 0x1e243e4815f0082 0x64c34b80030f5e 0x6c002800f0bae 0x30c3e283c68007))) (q (q (w 0x1f34001802104f2 0x1400d87af0002 0x7ec17c807c8003 0x112001c0190bb2) (w 0x94411d4005850a 0x9a42b3400982e2 0x147417e83010053 0x10ec3c187191976)) (q (w 0x1a5c36486e705c6 0x1dc43be8ca5010e 0xbc2020c0010ed6 0x24940434043802e) (w 0x1060218040808b 0x4029c01b0df1 0x1a6317830a80ab 0x1a2038cbe3010d)))) (q (q (q (w 0x1060208055076a 0x15626d80d70d8d 0x1d613c800f1156 0x251417a8a710aed) (w 0x87401f82e3124e 0x1de43b88783052e 0x5da03bc5050002 0x10c03b40798252)) (q (w 0x13c2020c0410a66 0x31da03bc12907c2 0x22ac03dc9ad0192 0x1040008053001e) (w 0x154652869680fb 0x10403e8279016e 0xa5c67f80568083 0x96421a81e280af))) (q (q (w 0x15dc27286a705ea 0x1e0c65d89450d76 0x48c10e89270ef2 0x174203ec00f1156) (w 0x159c12e858d0aaa 0x148c1f585770876 0x21c26d851d007e 0x1df43c182971202)) (q (w 0x22ac3bc876b0ee2 0x1abc0c986c9001e 0x8ac35e821d124e 0x1c406480788103) (w 0x172c02588a080f3 0x15a2042c7c700e2 0x9f402588270016 0x2cb40bc83ad0152)))))))) (q (q (q (q (q (w 0x1e40438129135a 0xac04080190c66 0x12c390400b8002 0x11cc3f48b931a7a) (w 0x2c13c84db010e 0x20400788ab0cee 0x9e2005c0010056 0x2c03cc05500f6)) (q (w 0x22ac01580010102 0xeb2005c041001e 0x1c407780850252 0x1c12038c0010ee2) (w 0x1ddc0e281390c52 0x2063bc800f0cee 0x12bc040829b1371 0x1e0c04384db007e))) (q (q (w 0x874493800f1156 0xfe22882970a0a 0x2d8c0bc83511679 0x6c4d68b2d0252) (w 0xd0c000803f00f6 0x2c03888ab0d16 0x104015800f0cee 0x7640e08364807f)) (q (w 0x2f40438143017e 0x64319800f0cee 0x9e426d81930d92 0xac0388297007e) (w 0x3c45586770686 0x1dda005c00b0082 0x22ac25a82790316 0x400782e301ae)))) (q (q (q (w 0xfe000800b0f06 0x62a020c01b00c1 0x2fb2038c00f1156 0x1ee26d83130606) (w 0x1c403d84150fe9 0x10413e80d704f2 0x3c455803f0016 0x1b1a020c1930d92)) (q (w 0xfc02084db0086 0x1a2020c00f1156 0x2c020804385fe 0x1b3c0d8403f807e) (w 0x149c2d082f51112 0x21c65d84db0aa6 0x1dac3b887830ce2 0x1b2400788ab0ef2))) (q (q (w 0x26e2020c1930dee 0x3c45582d30a5e 0x7bc35b8a2080e3 0x28d41958123023e) (w 0x21c06b846f1a7a 0x1b2400788ab0d16 0x9e426d84af0326 0x3c455804100e2)) (q (w 0x2c01f802b0002 0x10445580788017 0x2c0158001001e 0x4599400b807e) (w 0x2e00d800b007f 0x2caa01fc01b007d 0x2a020c553098e 0x21c00788ab142e))))) (q (q (q (q (w 0xfbc12440718002 0x2c038819500f3 0x1e0c61b84768017 0x2a741ea40718e66) (w 0x874493857b0822 0x1c4c086872280f7 0x1abc28e8c228103 0x151c3974085843a)) (q (w 0xa1413e4085810a 0x23e112827c8113 0x9f2048c22304f9 0x17c13e40958506) (w 0x25e472827c80bf 0x2d8a04dc42d04f9 0x219c13e40a3849a 0x1ae035827c814b))) (q (q (w 0x9f205acbaf04f9 0x20b413e40b786e2 0x2fe1268244817b 0x9f2062cb1d04f9) (w 0xb5c13e406780ce 0x336379827c8193 0x9f206ec37504f9 0x32a413e40df98ea)) (q (w 0x24e049827c81df 0x9f2079c18104f9 0x18413e40f98486 0x396072827c80c3) (w 0x9f207dc90304f9 0x2cb413e409f813e 0x16002827c81fb 0x1df207fc02104f1)))) (q (q (q (w 0x4082c78300a2 0x12bc17841078016 0x204423981098406 0x204420087f48217) (w 0x2c0bf8440821b 0x21407f410f820e 0x2c00d810f00c2 0x2c07f810b020e)) (q (w 0x6c0304085820e 0x2564270806880c3 0x1abc083817f00c2 0x43400580ff043a) (w 0x18600580ff010a 0x40c0bd80a90009 0x41a002c0bd00be 0x17e005817f01fa))) (q (q (w 0x21620080510fe9 0x3fc02f80bd81ea 0x27202fc0610016 0x40c054881b0682) (w 0xe6c025817902f6 0x84400c86330c36 0x1fd42578a5e813b 0xf3c2a983e3073a)) (q (w 0x154c020853d0492 0xd4108809d1022 0x64c11586f70d7a 0x41c030802b00be) (w 0x1ac00b02fe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,396158646256528058778655186966),(2,5903674255646361313326),(3,121510666362994),(4,492781045626037342217176897536972516876333),(5,1523744),(6,69521278376587312035520538),(7,428),(9,1058472920454709362),(10,199027308847139),(11,1810464),(12,432),(13,183),(15,12214255649),(16,1761313),(17,2150190451166623591223145204506647),(18,1288114708733485078),(19,8121024599),(20,111225012705655170267414562),(21,1917034),(26,15436562487),(27,129208119943282),(29,36225823868154042147219075825827725318),(30,12081004712),(31,1523766),(32,208914390409245),(33,1058472916763795570),(34,14362542112),(35,8634058077742404395039),(36,391843407305367578),(38,199018853261347),(39,121510733349021),(40,8121016353),(41,119857370890270),(42,193528676933664),(43,111833681612737175081148471),(46,91282532722869768208785422),(49,10469253151),(50,14564114486),(51,1058449279075876910),(52,129207784177823),(53,12081045550),(54,6715024700085329190937),(55,297137347494716228791800496162),(56,711652311726219294),(57,64684246675877798286196767),(58,14631485472),(59,1058466323317907571),(60,1277984),(61,66194370739048437453832234),(62,47756813103352444547760158),(63,986406528108871734),(64,7708172398803540567055427149717520),(65,1360118426701742121),(66,1035947769183526945),(67,720928),(68,11879456814),(69,12550774830),(71,129205167022126),(72,12550758446),(73,1058472368819781678),(74,11879653422),(75,1062978718233223214),(76,1058448728111824942),(77,842273196212117550),(79,129208052719662),(80,11437814539463432749087),(81,1040455772025569327),(82,1058448727910498350),(83,455616342022563348727372882056),(85,5167644686),(86,1504323236518903822),(87,276895188119542529707702894009510433681369394770706466),(88,259998239105344323154411257887),(90,96768433020974),(91,102815747022894),(92,1540297599927115798),(94,1053968771272335393),(95,70730241085224981237751855),(98,1058448728715903022),(99,986403769262792718),(100,12550545454),(101,66528171876412),(102,1040455770146414638),(104,12416549017),(107,8120885280),(108,7785504860),(109,13024374211758103191566),(110,12550660142),(111,87971601817646),(112,826974172819628663568599343131),(113,114861309107802550328320045),(114,797223999355863070),(115,70730204047590304023756831),(116,166029410197518),(117,8117414157133615939729),(118,14362787894),(119,129207784398894),(120,57494912166266087438690674832132268058),(121,8486344540505536135214),(123,86871082983456),(124,102813934747694),(125,127005002899502),(126,120407261962286),(127,704545),(128,96768432914478),(130,126454440665118),(132,129207314407512),(136,7139707792200844694437564611026967),(140,27202970916779489044348934),(160,981870486713802783),(161,3014757),(162,606222),(170,13356496617655794884655),(174,1630361895557357613),(178,95118293139601),(181,1288047087694594062),(182,119858981683232),(196,30225322453892447099748358),(200,118207566577678),(201,413),(210,55616786528941771532173456),(216,14905419600110310195234),(219,1360113478899417102),(226,1053962170175938590),(236,1396146124410372118),(240,17594266599438),(249,86871083253793),(251,66528171720760),(253,30790016974870),(257,753752),(258,47831910178841),(265,963870386419859479),(270,420),(277,416),(278,104580717184511244448808986),(284,12618036865013211652127),(286,424),(292,1277980),(303,544750443698991235197847158899),(307,17594266632214),(316,1753174),(338,102816485367922),(341,100067639189619),(347,85215305531423),(355,1017933926738862194),(356,6936818046562150465651),(360,876648),(361,120410953375858),(364,7896026206651471315096),(368,517972787932479526),(369,753696),(370,66528238952536),(377,7626485627525405692322357379924002),(378,222657816272968),(379,842274296999182481),(383,129208120270962),(386,299611715936415142285970522137),(387,103371643899066700337438802),(391,183623139844127),(400,58829979230234),(405,876592),(417,15705333875),(428,1288055334031802390),(432,124808731189362),(434,127008761364646),(438,119860996235379),(448,26391433527334),(452,102815746965619),(453,63229100089386),(461,463901001343385614),(462,8121049180),(470,118208171557017),(474,15436898419),(475,8120926295),(476,91282533294879697443012622),(481,66528171884636),(482,842269898684211353),(484,517972787127312415),(488,124259646742642),(503,262173),(510,981871590386171934),(518,25840670990362),(522,745504),(523,7181402172),(526,8486484121854327742506),(530,11142315338119445266446),(532,842273197286178931),(533,247723820176367641),(537,86871887839262),(544,120407261962385),(549,745560),(554,1099002568590942322),(572,64684246675877803252834334),(577,120410953048178),(585,986403780672577695),(593,1058472919582457970),(597,990912328102273181),(605,8670956114024571551858),(612,6936818044912748806259),(626,194620672491619),(627,194621209362531),(630,15705358563),(632,986405979695562867),(647,12618090917005437362198),(655,102816485163122),(660,102816485294194),(675,463918594066341905),(689,15906472108),(697,102816485294234),(698,120409074057373),(709,102815746990234),(719,16443408564),(740,14315123789751604543522),(745,3449143),(747,3514655),(748,3547451),(755,108207494967683582631239770),(772,3187043),(781,3547439),(791,15772434587),(793,3547447),(809,1666398390298886194),(822,986400482137440410),(823,1035914785915191329),(825,10551929453568162258970),(827,3514703),(837,3514711),(841,3514715),(842,247715023680618510),(848,120410617757883),(860,103365435662481),(862,3416427),(863,1288055334098952214),(864,3481963),(865,11142297321521979711530),(871,1711431637256331309),(873,111833681743350910123655184),(877,481918149437308975),(896,1585353940453818398),(908,13872987458213014601758),(941,11437526291494759424041),(994,117660227149882),(1002,25840670990358),(1005,124806650757288),(1008,544992183451910169),(1010,103366643761295),(1038,196819561537571),(1047,120409073991837),(1059,102816283861146),(1066,3481959),(1074,3547423),(1092,1711434386102509621),(1109,3514721),(1120,3481903),(1125,100063410806838),(1129,117659958714422),(1131,3416445),(1134,12617998514),(1143,3416411),(1150,1612355193964904486),(1152,8633787858466026315806),(1170,14362542169),(1171,3449203),(1181,102816753819802),(1186,86869271273502),(1194,5829855740959857762334),(1197,208914994790429),(1209,208914390679612),(1227,111613048217770),(1229,102815948423322),(1233,1693419988130259000),(1238,10738720918),(1244,14765744338),(1262,986376289995956366),(1269,806203161198420015),(1274,103916399476766),(1281,1040418382992457758),(1295,711647909250457630),(1302,990912328102273183),(1309,12765664862997775114269),(1318,1711434386572664924),(1332,120960977182795),(1337,120960977551517),(1341,127008761258150),(1346,129205234262173),(1350,129205167038618),(1357,193524852269086),(1385,1666395090622799925),(1393,59380607942688),(1407,12550660253),(1425,124807925784691),(1440,94909310897861870102708271),(1443,86871888756769),(1473,1414162722278776874),(1480,86871082655759),(1481,183625354764302),(1492,986391134678106271),(1526,14631010397),(1550,13355929156955920621615),(1551,119857371389982),(1559,1058472916629209118),(1571,115459191160925),(1573,534855083523247076908274466960),(1577,963870386016215063),(1590,1035926881885814886),(1591,247605237042488134778759692312),(1593,87971601817742),(1595,193528677466144),(1596,3473467),(1601,23623065632),(1644,819741997224288271),(1657,53198971783200660266270860),(1661,55616823422429918951276689),(1666,108203104088588605979025455),(1690,86871888822305),(1696,86871620321313),(1721,842274297200484497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2571129 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x17e1a489eb01c5 0x139c60e85b5076d 0x1b6c3ad85c90c12 0x2e0c11586bd0c66) (w 0x84407f80190bb2 0x2761db872e80c3 0x38e010817f05b1 0x13e4004818900c1)) (q (w 0x186c0bf8155183a 0x8ac35e80190bb2 0x139414b86528013 0x139a030c5051406) (w 0x6c40ae86cf128a 0x1a9c03085531112 0x149c37b892705ea 0x64c10e86c10a4a))) (q (q (w 0x14141018c79004e 0x1e0c23987790ed6 0x2c000877101fe 0x12c0564001806a) (w 0x131c12489dd023e 0x3c33b839d095e 0x40bf81090056 0x1f4c00580210f8a)) (q (w 0x18422587c680c3 0x18600580210f8a 0xf8403b80310945 0x1de010817f13ba) (w 0x272056c9250405 0x9240c684c70882 0xac07f817f00ee 0x1de00080350016)))) (q (q (q (w 0xc02f81430311 0x17427883a30386 0x3f401984070772 0x12c0bb80a90882) (w 0x18401089dd023e 0x186c0c986f70d92 0x19dc11586bd0032 0x1dc0bf8533001e)) (q (w 0x17e00580ff0002 0x18402f80410491 0x10603b81930dee 0x1a4270805705fd) (w 0x3fc0bf821d124e 0x18400080350016 0x2202bc02b0082 0xc1b2829709c2))) (q (q (w 0x3a40e081c90386 0x2a4025805d084a 0x5fc4d680df18e6 0x401a85050042) (w 0x6430d853300c2 0x2d02001c00b00ae 0x6340408005076e 0x5fc001824917da)) (q (w 0x1bdc29980610002 0x23bc00c85d90326 0x3fc02080570456 0x15da000c03f0016) (w 0x34a001c4fb09ea 0xb4c0634005832e 0x2e0588ae28013 0x3ba01ac31b0001))))) (q (q (q (q (w 0x12ea01fc001076a 0x25405a80c507c2 0x23c04585290fb6 0xfe01f800101de) (w 0x14f425783cf0955 0x138c40885530786 0x4942ba828d00f6 0x106000823d0d82)) (q (w 0x2d1a02bc38b1021 0x9241f7805d8192 0x4104802b0082 0x17e41780008083) (w 0xfbc02ec05d0001 0xfc020805f0492 0x18615280008083 0x2034c3530001))) (q (q (w 0x8a400040778442 0x206047800080f7 0x2047c12d0001 0x4ac000409d824a) (w 0x2d609380008163 0x2062c1210001 0xd5c00040c7823a 0x34e19c80008193)) (q (w 0x206fc33d0001 0xcfc00040ef8676 0x246048800081eb 0x207ec21f0001) (w 0x2a140004107866e 0x42e54680008213 0x204bc0970001 0xe24000410d8d42)))) (q (q (q (w 0x26e04d8000821f 0x2089c99b0001 0x24ec00040a5814a 0x45e4cb8000822b) (w 0x208dc9f50001 0xd408c40b7816e 0x4766b980008233 0x208fc2f70001)) (q (w 0x2bfc0004121878a 0x49616480008247 0x2093c4c90001 0x162c0004129945a) (w 0x4b642380008257 0x2097c8dd0001 0x264000406780ce 0x22e04580008133))) (q (q (w 0x209ac4930001 0x1f9400041378852 0x4ee28f80008273 0x209ec5290001) (w 0x24c00040dd81ba 0x4fe2ba80008127 0x2079c0f30001 0x3e400041478ae6)) (q (w 0x5265d4800081f3 0x3920a5c25f0001 0xdc00040e5806a 0x8e01a80228003) (w 0xd61e784af14e5 0xb4c2cf83d11371 0x13b401bc2c708aa 0x3ca01fc041007e)))))) (q (q (q (q (q (w 0x19cc219404181ae 0x21940208103013a 0xfc13c801901da 0x4c402e403f8122) (w 0x1da402887628083 0xfc048805f0082 0x8e4408403f8036 0xc1c46984730f06)) (q (w 0xe2c3dd40d784f2 0x3ce0cf8c7681db 0x9220a6c12b0491 0x2e204ac0950242) (w 0x3fc010866f0426 0x4865f682e28173 0x4ae048803f0256 0x24409580410299))) (q (q (w 0x5ac02580928257 0xfc00c886500a6 0xea0a7c12b0206 0x8f442a851d103a) (w 0x54613380c10176 0x2ec0a887970075 0x205201dc2670182 0x9e4006803b008e)) (q (w 0x1a5c029816d00aa 0x40c01f814f0326 0x18bc2f3400d8256 0x2e201dc3b50836) (w 0x4f407c87db012a 0x204317809f0126 0x1a2c06b803b0082 0x3fc11e8855001e)))) (q (q (q (w 0x3407f80bd0042 0x382006c12b007e 0x1a5c04384db002a 0x1b0400786770326) (w 0x64c3648143047a 0x37400d800c802b 0x1df41c5877e801b 0x1fd41c587f68077)) (q (w 0x10607687bc807f 0xfc28783c91019 0x11e02b8814807f 0x2fb202ac09101e9) (w 0x44a02bc4db01e6 0x3ec01e40818122 0x26c02a80610102 0x23c02ac00d0122))) (q (q (w 0xbe01780988103 0x18bc04580690fb5 0x84a049c055005e 0x99c054846b034a) (w 0xdb404480b701ca 0x25c59185630722 0x45c0dc82c5014a 0x49c06981250272)) (q (w 0x40c017809300ce 0x154040862f0122 0xc542368c4a805f 0x1ac02b8c77010e) (w 0x2a400788ab0112 0x9e40258101019a 0x3413380f102d6 0xd0c04880550206))))) (q (q (q (q (w 0x3c34985d70102 0x3143a7404b805e 0x12c3bf87770642 0x154081802f0102) (w 0xbc062805c805f 0x22c01e402f80aa 0xbc00680fb027a 0x8b2006c01b0122)) (q (w 0xbe3bb874f097a 0x3ba006c0dd0019 0xe6c40680cb0682 0x10401d8059008e) (w 0x82400682ab00f6 0xc5c0d18cfa8083 0x1060208136808f 0x3a40f0802302d5))) (q (q (w 0x8f4460800f0bae 0x15742b5402380b2 0x1b242c480af04e6 0x249c00185d30326) (w 0xe3c88811043a 0x1c2025c2b10046 0x9c450f837f0346 0xa34025877d0d86)) (q (w 0x51c08a80ef0412 0x8f4460804100d2 0x31ba025c533001a 0x159c2ad855d060a) (w 0x14744d182e50106 0x1edc3c387c11196 0x1b2415881470412 0x8f446081930dce)))) (q (q (q (w 0x34020804b0f76 0x1561c5802a8097 0x15402bc209028d 0xf3c254841c80ab) (w 0x154c11e86c10a7a 0x1bdc4068a4d095e 0x15440880570326 0xe02025c0410096)) (q (w 0x23040db40558396 0x1540014057847a 0x3bc1bf828d04e2 0x14cc1588069022a) (w 0x5fc02081470412 0xe006804b003e 0x2fc01d80c3007d 0x1040dc81470412))) (q (q (w 0x12c00f80ff0042 0x34001800f0d16 0xfe206876e8007 0x10600682b70005) (w 0xb941d8847b0051 0x1c6428e88fd0602 0x1dbc0e58783128a 0x2154020876b0efa)) (q (w 0x64c11e86c90dce 0x1c62014c2b1001a 0x287c35c878312aa 0x41c03b8055007a) (w 0x64c373877d0412 0x12c08d81268097 0x3401480410ede 0xbd426d40298006))))))) (q (q (q (q (q (q (w 0xb841d9800f1156 0xec10681b10396 0x249c4808ad30ef2 0x3414290876b043a) (w 0xa411e88550efe 0xfc00680410efa 0xa600680030206 0x64201dc07b021d)) (q (w 0x30c13c81e10152 0xa3409f403f83c2 0x106029807d0866 0xa42998505007e) (w 0x10201fc00d00b2 0xfc01485330a0a 0xfbc00a81188053 0x6430d80e9002b))) (q (q (w 0x5ac0f080c10176 0x164006800f0bae 0x101201fc029001a 0x29a42194041838a) (w 0x3c33b8041080a 0x1dfc4a280d9095e 0x52a014c03f0052 0x3240d08041813a)) (q (w 0x136c0298433095e 0xa45c8800f1156 0x1d3a014c00d007e 0x1c44ad8a9b0082) (w 0x29cc3aa403f8236 0x136c26383cf095e 0x1063518679080a 0x3420681030075)))) (q (q (q (w 0x19dc008830e8097 0x5ac046800f002a 0x1e1c02088650d7e 0x36c6414011801a) (w 0x1ed40738279002b 0x336402580650022 0x6c014876f001a 0x29ec2a284f08023)) (q (w 0x52c0ec804f0382 0x4fc02f80c9051a 0x7c010817f013a 0x18cc00f80c300c6) (w 0xa600880ff0032 0x3fc0a08a3b0491 0x9c417c811c8083 0xa3402b81fb0da6))) (q (q (w 0x40c0a6812d0412 0x175c061805906b2 0x3fc10e8927001e 0x7c02081870262) (w 0xa4020c00f0d26 0x2fa014c00d0022 0x18c02f804b81fa 0x3400880290042)) (q (w 0xa600680110082 0x3400f804901fd 0x4401480030206 0xbcc01f40038036) (w 0xbf42578c1f097e 0x9c0fb82030a4e 0x64c45586e70dee 0x6c00f876b001e))))) (q (q (q (q (w 0x3fc3c18473128a 0x5e2001c0110006 0x1602d817d000a 0x4a2008c031026d) (w 0xc0878039002e 0x3c4558c76802f 0x5e00183ad002e 0x1d4006804b021d)) (q (w 0x48200bc03b002e 0xc00b80b1018e 0x5e400d8010802f 0x2d400b817f0006) (w 0x33c00940038006 0x4e3ea800c8023 0x2c407140178166 0x30bc0088072804f))) (q (q (w 0x4600d8003001a 0x5b2011c0230e8d 0x5c011402980fe 0x5e008800d0a66) (w 0x1ccc3be87e10f05 0xc0148011002e 0x1d02008c0450036 0x11b406d8c830012)) (q (w 0x1cd400184510016 0x1ed2004c00d00b2 0x2c03f846d002a 0xc006820504f2) (w 0x154c004400b8f0e 0x3401585050856 0x4400d800d00e6 0x1ef42a9800a8013)))) (q (q (q (w 0x6c0048cd90e72 0x26282800d0022 0x240c986970e01 0x1d3405581108013) (w 0x230405980e90e86 0x64c11e80130d2e 0x1ed2005c00d00b2 0x1f54629807f00da)) (q (w 0x34001800b0e72 0xdc1fe400b8036 0x2c3be878308f2 0xc008800909da) (w 0x2fb426d40098036 0x4607e81128017 0x2c41698c4709b5 0x1a5c00481230016))) (q (q (w 0x2602280030326 0x2e39182770655 0x7ea009c0c90211 0xf4144811d05f2) (w 0xc097828d00c2 0x6c0108213003e 0x34d46a081650192 0xc02140158012)) (q (w 0x8e5f680ac802f 0x54004801b004d 0x540918022804f 0x2600480270042) (w 0x200ac5471021 0xdcc67940018006 0x44c019802d007a 0x120c086813b01be)))))) (q (q (q (q (q (w 0x68c00182d3011e 0x4ec01e40238012 0x29a013c003011e 0x1ae400e80470192) (w 0x4ec008802701a2 0x6c00180d5011e 0x4601180090346 0xb4c08683cf0289)) (q (w 0xc008800d1722 0x8e07b8278803b 0x19dc1db80350809 0x8c0f98b47001e) (w 0x445c8801d04f2 0x4c03c4011801a 0x9240c181048027 0x42c09d8c6c803b))) (q (q (w 0x1a5433b81031726 0x1640618003001e 0x6c00f80ff001a 0x7406486b9020a) (w 0x7600080090026 0x4c07f808503e5 0x600e80110002 0x3aa009c0110241)) (q (w 0xadc06480090346 0x1d4001800d000e 0x1e009801100a6 0x9240998183005d) (w 0x1a4c0158bed12e6 0x1c11588d7001e 0x47a009c0110002 0x3bc01e828d0142)))) (q (q (q (w 0x1ae40d180030276 0x3fc06180250012 0x18cc00785d7003e 0x3400d80070032) (w 0xe72003c0130192 0xac0038783183e 0x2a003c0110002 0x40158011082a)) (q (w 0xe72009c007001a 0x1c0f9800b096a 0x400680130056 0x28c00640018022) (w 0x48c03c40078036 0x144394400b8002 0x1c124818d0e5e 0x4d41b0838d0756))) (q (q (w 0xc401981490cda 0x48c05881790882 0x2400081990006 0x12001c00b0042) (w 0x16010801b016a 0x7bc15e827300dd 0x3641958471009a 0x135c20b855305a2)) (q (w 0x8ac45586bd076e 0x141400b802b001e 0x3fc00680090332 0x2c001812317da) (w 0x5439740078002 0x2fb40028007076e 0x2c07f801f0006 0x4091801b001a))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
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
  have good : Claims4 f s2571129 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4143,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1009 82),Z1955,Z3498⟩,⟨Z400,Z1211,(R u48 Z2240 48),Z3706⟩,⟨Z617,Z1403,(R u98 (R u82 Z2586 82) 98),Z3878⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z3978⟩⟩,⟨⟨Z187,Z1058,Z2086,Z3547⟩,⟨Z497,Z1262,Z2311,Z3763⟩,⟨(R u69 Z652 69),Z1450,(R u56 Z2654 56),Z3907⟩,⟨(R u96 Z817 96),(R u39 Z1763 39),Z3085,Z4024⟩⟩,⟨⟨(R u69 Z281 69),(R u82 Z1109 82),(R u98 Z2151 98),Z3595⟩,⟨Z529,(R u82 Z1316 82),(R u48 Z2342 48),Z3806⟩,⟨Z702,Z1500,Z2732,Z3930⟩,⟨Z917,(R u98 Z1836 98),Z3317,(R Z4048 u124 124)⟩⟩,⟨⟨(R u69 Z340 69),Z1158,Z2211,Z3644⟩,⟨Z591,(R Z1363 u59 59),Z2488,Z3848⟩,⟨Z726,(R u63 Z1566 63),(R (R Z2801 u120 120) u126 126),Z3954⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1898 69),Z3399,(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4149 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3510⟩,⟨Z404,(R u96 Z1225 96),Z2253,Z3721⟩,⟨Z624,(R Z1415 u32 32),(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨Z788,(R u34 Z1720 34),(R u62 Z2966 62),Z3985⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R u69 Z1069 69),Z2093,Z3566⟩,⟨Z512,(R (R Z1282 u73 73) u81 81),(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨(R u69 Z659 69),(R Z1469 u61 61),(R u56 Z2666 56),Z3912⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,(R (R Z3092 u59 59) u64 64),Z4029⟩⟩,⟨⟨Z293,(R u82 Z1121 82),(R u98 Z2158 98),Z3603⟩,⟨Z545,(R u82 Z1325 82),Z2362,Z3826⟩,⟨Z711,(R u62 Z1509 62),(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨Z934,(R u98 Z1840 98),Z3323,Z4057⟩⟩,⟨⟨Z361,(R Z1178 u119 119),(R (R Z2221 u111 111) u123 123),Z3665⟩,⟨Z599,Z1369,Z2513,Z3859⟩,⟨(R Z747 u47 47),(R u63 Z1572 63),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3959 u124 124)⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z3458,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4156 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,Z2064,Z3525⟩,⟨(R u1 Z421 1),Z1239,Z2276,Z3738⟩,⟨Z631,(R u96 Z1426 96),Z2636,Z3895⟩,⟨Z804,(R u98 Z1739 98),(R u62 Z2977 62),Z4005⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u18 Z1081 18),(R (R Z2114 u73 73) u97 97),Z3578⟩,⟨Z517,Z1288,(R u48 Z2330 48),Z3789⟩,⟨Z671,(R Z1473 u61 61),(R (R Z2699 u120 120) u124 124),Z3918⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),(R u62 Z3194 62),Z4036⟩⟩,⟨⟨(R u39 Z309 39),Z1135,Z2170,Z3620⟩,⟨(R (R Z560 u67 67) u73 73),(R u82 Z1332 82),(R (R Z2379 u112 112) u126 126),Z3830⟩,⟨Z717,(R Z1521 u32 32),Z2753,Z3941⟩,⟨Z940,(R u39 Z1854 39),Z3328,Z4062⟩⟩,⟨⟨Z380,Z1182,(R u48 Z2228 48),Z3682⟩,⟨Z606,(R (R Z1389 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3863⟩,⟨Z751,(R u96 Z1646 96),Z2912,Z3965⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z3465,Z4125⟩⟩⟩,⟨⟨⟨Z159,Z1051,Z2074,Z3542⟩,⟨Z459,Z1251,(R (R Z2299 u47 47) u61 61),Z3759⟩,⟨(R Z643 u5 5),(R Z1444 u124 124),(R (R Z2646 u119 119) u123 123),Z3900⟩,⟨(R u96 Z809 96),(R u39 Z1751 39),Z3001,Z4017⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1093 18),(R u34 Z2125 34),Z3586⟩,⟨Z522,(R u18 Z1299 18),(R u62 Z2335 62),Z3800⟩,⟨Z692,(R (R Z1495 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4043⟩⟩,⟨⟨(R u39 Z320 39),(R Z1153 u55 55),(R (R Z2195 u47 47) u59 59),Z3637⟩,⟨Z571,Z1342,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3835⟩,⟨Z721,Z1534,(R u62 Z2762 62),Z3947⟩,⟨Z952,(R Z1877 u5 5),Z3339,Z4088⟩⟩,⟨⟨Z391,(R u56 Z1198 56),Z2233,Z3688⟩,⟨Z613,Z1394,(R u34 (R u18 Z2560 18) 34),Z3874⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 (R u96 Z1650 96) 128),(R (R Z2935 u59 59) u61 61),Z3973⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z3491,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4144,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1011 82),(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z3500⟩,⟨Z401,(R u96 Z1213 96),(R u48 Z2241 48),Z3716⟩,⟨Z618,Z1404,(R u98 (R u82 Z2587 82) 98),Z3880⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),(R Z3979 u124 124)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u69 Z1063 69),Z2088,Z3553⟩,⟨Z498,Z1265,(R (R Z2323 u111 111) u125 125),Z3764⟩,⟨(R u69 Z653 69),Z1453,Z2656,Z3908⟩,⟨(R u96 Z820 96),(R u39 Z1764 39),Z3086,Z4026⟩⟩,⟨⟨(R u69 Z282 69),(R u82 Z1113 82),(R u98 Z2152 98),Z3596⟩,⟨Z531,(R u82 Z1319 82),(R u62 (R u48 Z2343 48) 62),Z3808⟩,⟨Z703,Z1506,Z2733,Z3932⟩,⟨Z922,(R u98 Z1837 98),Z3318,Z4051⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),Z1161,(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨Z593,(R Z1364 u59 59),Z2499,Z3849⟩,⟨Z727,(R u63 Z1568 63),(R (R Z2805 u120 120) u126 126),Z3955⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z1899 u97 97) u103 103),Z3424,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4150 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1025,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3517⟩,⟨Z405,(R Z1231 u120 120),Z2258,Z3722⟩,⟨Z625,(R u96 Z1421 96),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R u48 Z790 48),(R u34 (R Z1729 u2 2) 34),Z2968,Z3995⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R Z1071 u81 81),Z2096,Z3574⟩,⟨Z513,(R (R Z1285 u73 73) u81 81),(R Z2327 u125 125),Z3784⟩,⟨Z660,(R Z1470 u61 61),Z2671,Z3913⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1794 u67 67) u97 97) u103 103),(R (R Z3093 u59 59) u64 64),Z4031⟩⟩,⟨⟨Z300,Z1126,(R u98 Z2160 98),Z3609⟩,⟨Z548,(R u82 Z1328 82),Z2364,Z3827⟩,⟨Z714,(R u62 Z1510 62),(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨Z935,(R u98 Z1841 98),Z3324,Z4058⟩⟩,⟨⟨Z365,(R (R Z1179 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3670⟩,⟨Z600,Z1370,Z2525,Z3860⟩,⟨(R Z748 u47 47),(R u63 Z1573 63),(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),Z3961⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),Z3460,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4159,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1044 u5 5),Z2065,Z3536⟩,⟨(R u1 Z423 1),Z1242,Z2281,Z3739⟩,⟨Z634,Z1428,(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨Z805,(R u98 Z1740 98),(R u62 Z2978 62),Z4007⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u18 Z1083 18),(R (R Z2115 u73 73) u97 97),Z3579⟩,⟨Z518,(R u18 Z1290 18),(R u48 Z2331 48),Z3791⟩,⟨Z674,Z1478,Z2700,Z3919⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R u62 Z3195 62),Z4039⟩⟩,⟨⟨(R u39 Z310 39),Z1137,Z2179,Z3632⟩,⟨(R (R Z562 u67 67) u73 73),(R u82 Z1334 82),(R (R Z2381 u112 112) u126 126),Z3831⟩,⟨Z718,(R u96 Z1527 96),(R u62 (R u56 Z2755 56) 62),Z3943⟩,⟨Z941,(R u39 Z1855 39),Z3333,(R Z4063 u124 124)⟩⟩,⟨⟨Z382,(R u56 Z1186 56),(R u48 Z2229 48),Z3683⟩,⟨Z607,(R (R Z1390 u95 95) u123 123),Z2541,Z3866⟩,⟨Z752,(R u128 (R u96 Z1647 96) 128),Z2922,Z3967⟩,⟨Z995,(R u98 Z1936 98),Z3467,Z4126⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),(R u69 Z1052 69),Z2076,Z3543⟩,⟨Z460,Z1256,(R (R Z2300 u47 47) u61 61),Z3760⟩,⟨(R u69 Z646 69),Z1447,Z2647,Z3901⟩,⟨(R u96 Z811 96),(R u39 Z1752 39),(R (R Z3012 u124 124) u126 126),Z4018⟩⟩,⟨⟨(R u69 Z244 69),(R u18 Z1094 18),(R u34 Z2128 34),Z3587⟩,⟨Z524,(R u18 Z1303 18),(R u62 Z2337 62),Z3801⟩,⟨Z693,(R (R Z1496 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4044⟩⟩,⟨⟨(R u69 Z328 69),(R Z1154 u55 55),(R (R Z2196 u47 47) u59 59),Z3639⟩,⟨Z587,Z1343,(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3837⟩,⟨Z722,(R u96 Z1538 96),(R u62 (R u56 Z2767 56) 62),Z3950⟩,⟨Z961,Z1886,Z3341,Z4091⟩⟩,⟨⟨Z395,(R u56 Z1201 56),(R u48 Z2235 48),Z3697⟩,⟨Z614,Z1397,(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 (R u96 Z1651 96) 128),(R (R Z2938 u59 59) u61 61),Z3974⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),Z3493,(R Z4131 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4147,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z1012 82),(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),Z3505⟩,⟨Z402,(R u96 Z1216 96),(R u48 Z2242 48),Z3718⟩,⟨Z621,Z1410,Z2594,Z3881⟩,⟨(R u48 Z784 48),(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z3981⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1064,Z2089,Z3559⟩,⟨(R (R Z509 u66 66) u73 73),Z1268,(R Z2324 u111 111),Z3765⟩,⟨Z654,Z1455,(R u56 Z2664 56),Z3910⟩,⟨(R Z825 u112 112),(R u39 Z1765 39),Z3087,Z4027⟩⟩,⟨⟨Z287,(R u82 Z1115 82),(R u98 Z2154 98),Z3601⟩,⟨Z536,(R u82 Z1322 82),(R u48 Z2344 48),Z3809⟩,⟨Z704,(R u62 Z1507 62),Z2745,Z3933⟩,⟨Z924,(R u98 Z1838 98),Z3319,Z4054⟩⟩,⟨⟨Z353,(R Z1176 u95 95),(R Z2218 u111 111),Z3654⟩,⟨Z594,(R Z1366 u59 59),Z2511,Z3854⟩,⟨Z729,(R u63 Z1569 63),(R u56 Z2872 56),Z3956⟩,⟨Z970,Z1905,Z3439,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4153,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1027,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3521⟩,⟨(R u1 Z417 1),Z1235,(R (R Z2270 u112 112) u124 124),Z3733⟩,⟨Z628,Z1423,(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R u48 Z792 48),(R u98 Z1735 98),Z2969,Z3997⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1076,Z2102,Z3575⟩,⟨Z515,(R (R Z1286 u73 73) u81 81),(R (R Z2328 u111 111) u125 125),Z3786⟩,⟨(R u69 Z664 69),(R Z1471 u61 61),Z2683,Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1795 u67 67) u97 97) u103 103),(R (R Z3094 u59 59) u64 64),(R Z4032 u124 124)⟩⟩,⟨⟨(R u39 Z307 39),Z1129,(R u98 Z2161 98),Z3612⟩,⟨Z557,(R u82 Z1329 82),(R (R Z2376 u112 112) u126 126),Z3828⟩,⟨Z715,(R u62 Z1519 62),(R Z2751 u125 125),(R Z3938 u124 124)⟩,⟨Z937,Z1850,Z3325,Z4059⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z1180 u95 95) u119 119),Z2223,Z3675⟩,⟨Z601,Z1375,(R (R Z2537 u81 81) u97 97),Z3861⟩,⟨(R Z749 u47 47),(R Z1574 u32 32),(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),Z3963⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),Z3462,Z4121⟩⟩⟩,⟨⟨⟨⟨Z146,(R Z4160 u124 124),Z146,Z146⟩,(R Z1046 u5 5),Z2070,Z3539⟩,⟨(R u1 Z424 1),Z1247,Z2285,Z3756⟩,⟨Z637,(R u96 Z1432 96),(R (R Z2642 u119 119) u123 123),Z3897⟩,⟨(R u96 Z806 96),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2984 62),Z4011⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u18 Z1087 18),(R u34 Z2119 34),Z3582⟩,⟨Z519,(R u18 Z1293 18),(R u62 (R u48 Z2332 48) 62),Z3794⟩,⟨Z677,Z1479,Z2706,Z3920⟩,⟨(R u82 Z907 82),(R u34 Z1815 34),(R u62 Z3197 62),Z4040⟩⟩,⟨⟨Z317,Z1141,(R (R Z2191 u47 47) u59 59),Z3633⟩,⟨(R (R Z564 u67 67) u73 73),Z1337,(R u48 Z2448 48),Z3832⟩,⟨Z719,(R u96 Z1528 96),(R u56 Z2757 56),Z3944⟩,⟨Z948,Z1860,Z3335,Z4081⟩⟩,⟨⟨Z385,(R u56 Z1189 56),(R u48 Z2230 48),Z3684⟩,⟨Z611,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨(R Z772 u111 111),(R u128 (R u96 Z1648 96) 128),(R (R Z2933 u59 59) u61 61),Z3970⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3488,Z4127⟩⟩⟩,⟨⟨⟨Z184,Z1053,Z2077,Z3545⟩,⟨Z471,Z1259,(R (R Z2302 u47 47) u61 61),Z3761⟩,⟨Z647,Z1448,(R u56 Z2652 56),Z3902⟩,⟨Z814,Z1754,(R (R Z3013 u124 124) u126 126),Z4020⟩⟩,⟨⟨Z262,(R u82 Z1103 82),(R u98 Z2145 98),Z3589⟩,⟨Z525,(R u18 Z1306 18),(R u62 Z2339 62),Z3803⟩,⟨Z694,(R (R Z1497 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3926⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4045⟩⟩,⟨⟨(R u69 Z329 69),(R Z1155 u55 55),Z2200,Z3641⟩,⟨Z588,Z1349,(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),Z3839⟩,⟨Z723,(R u96 Z1540 96),(R u62 (R u56 Z2768 56) 62),Z3951⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1887 69),Z3352,Z4093⟩⟩,⟨⟨Z398,(R Z1203 u32 32),(R u48 Z2236 48),Z3703⟩,⟨Z615,Z1398,(R u98 (R u82 Z2577 82) 98),Z3876⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 (R u96 Z1652 96) 128),Z2958,Z3975⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),Z3495,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4148,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1021,(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),Z3506⟩,⟨Z403,(R u96 Z1222 96),Z2243,Z3719⟩,⟨Z622,Z1414,Z2597,Z3882⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1669 1) 34),Z2965,Z3983⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),(R u69 Z1065 69),Z2091,Z3560⟩,⟨(R (R Z510 u66 66) u73 73),Z1274,(R (R Z2325 u111 111) u125 125),Z3773⟩,⟨(R u69 Z658 69),Z1464,(R u56 Z2665 56),Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),Z1770,Z3091,Z4028⟩⟩,⟨⟨Z288,(R u82 Z1120 82),(R u98 Z2157 98),Z3602⟩,⟨Z544,(R u82 Z1323 82),(R u62 (R u48 Z2345 48) 62),Z3823⟩,⟨Z705,Z1508,(R (R Z2747 u119 119) u125 125),Z3934⟩,⟨Z926,(R u98 Z1839 98),Z3321,Z4055⟩⟩,⟨⟨Z356,(R (R Z1177 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3661⟩,⟨Z595,(R Z1367 u59 59),Z2512,Z3858⟩,⟨Z735,(R u63 Z1571 63),(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z3958⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),Z3445,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3524⟩,⟨(R u1 Z420 1),Z1236,(R (R Z2275 u112 112) u124 124),Z3735⟩,⟨Z630,(R u96 Z1425 96),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R u48 Z795 48),(R u98 Z1736 98),(R u62 Z2972 62),Z4002⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R u18 Z1077 18),(R (R Z2112 u73 73) u97 97),Z3577⟩,⟨Z516,(R (R Z1287 u73 73) u81 81),Z2329,Z3787⟩,⟨(R Z667 u73 73),(R Z1472 u61 61),(R (R Z2694 u120 120) u124 124),(R Z3916 u124 124)⟩,⟨(R u18 Z894 18),Z1799,(R (R Z3096 u59 59) u64 64),Z4034⟩⟩,⟨⟨Z308,Z1130,(R u98 Z2163 98),Z3613⟩,⟨(R (R Z559 u67 67) u73 73),(R u82 Z1331 82),(R (R Z2378 u112 112) u126 126),Z3829⟩,⟨Z716,(R u62 Z1520 62),(R (R Z2752 u119 119) u125 125),Z3940⟩,⟨Z938,Z1852,Z3327,Z4060⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z1181 u95 95) u119 119),(R u48 Z2224 48),Z3680⟩,⟨Z605,Z1381,(R (R Z2538 u81 81) u97 97),Z3862⟩,⟨(R Z750 u47 47),(R u128 (R u96 Z1645 96) 128),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3964⟩,⟨(R u18 Z983 18),(R Z1929 u40 40),Z3464,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4165 u124 124),Z158,Z158⟩,(R Z1048 u5 5),Z2071,Z3540⟩,⟨(R u1 Z426 1),Z1248,(R (R Z2297 u47 47) u61 61),Z3758⟩,⟨(R Z639 u5 5),(R u96 Z1437 96),(R (R Z2645 u119 119) u123 123),Z3898⟩,⟨Z808,Z1746,Z2989,(R Z4013 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u18 Z1089 18),(R u34 Z2122 34),Z3585⟩,⟨Z520,(R u18 Z1296 18),(R u48 Z2333 48),Z3799⟩,⟨Z680,Z1481,Z2710,Z3922⟩,⟨(R u82 Z909 82),(R Z1824 u40 40),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4042⟩⟩,⟨⟨(R u39 Z318 39),(R Z1151 u55 55),(R (R Z2193 u47 47) u59 59),Z3635⟩,⟨Z565,Z1341,(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3833⟩,⟨Z720,(R u96 Z1529 96),(R u62 Z2761 62),Z3945⟩,⟨Z950,(R u39 Z1866 39),Z3337,Z4083⟩⟩,⟨⟨Z389,(R u56 Z1192 56),Z2231,Z3686⟩,⟨Z612,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3873⟩,⟨(R (R Z773 u95 95) u111 111),(R u96 Z1649 96),(R (R Z2934 u59 59) u61 61),Z3971⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z3489,Z4128⟩⟩⟩,⟨⟨⟨Z185,(R u69 Z1057 69),Z2083,Z3546⟩,⟨Z472,Z1260,Z2309,Z3762⟩,⟨Z648,Z1449,(R u56 Z2653 56),Z3904⟩,⟨(R u96 Z815 96),Z1756,(R (R Z3017 u124 124) u126 126),Z4023⟩⟩,⟨⟨(R u69 Z275 69),(R u82 Z1107 82),(R u98 Z2148 98),Z3591⟩,⟨Z528,Z1311,(R u62 (R u48 Z2341 48) 62),Z3805⟩,⟨Z697,(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1829 98),(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),Z4047⟩⟩,⟨⟨Z334,Z1156,Z2205,Z3642⟩,⟨Z590,Z1355,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3840⟩,⟨Z724,(R Z1551 u126 126),Z2789,Z3953⟩,⟨(R (R Z966 u67 67) u81 81),(R u69 Z1888 69),Z3397,Z4097⟩⟩,⟨⟨Z399,(R u96 Z1210 96),Z2239,Z3704⟩,⟨Z616,Z1402,(R u98 (R u82 Z2583 82) 98),Z3877⟩,⟨Z777,(R u96 (R Z1653 u95 95) 96),(R (R Z2959 u123 123) u125 125),Z3976⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),Z3496,Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
