import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (lf 1482915) (lf 119860459298954) (lf 1630362445917470794)) (node (node (lf 87420906365067) (lf 133051376877596) (lf 87420906365067) (lf 87420906365067)) (lf 11879686285) (lf 120410953392339) (lf 8121131123)) (node (node (lf 118207768879251) (lf 131953610063926) (lf 118207768879251) (lf 118207768879251)) (lf 31339772698647) (lf 12765570287955625000986) (lf 3522847)) (node (node (lf 121506572181645) (lf 133057014022256) (lf 121506572181645) (lf 121506572181645)) (lf 3825606689) (lf 1859683) (lf 3359063))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 15906513101) (lf 7315742797)) (node (node (lf 7674566190327676371080) (lf 133051511095326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11216124826914660876304) (lf 7852433491) (lf 66528306077753)) (node (node (lf 101715094462613) (lf 15033172035) (lf 101715094462613) (lf 101715094462613)) (lf 828762948696850582) (lf 6241869901) (lf 3211569)) (node (lf 10551960965571011592206) (lf 1876181) (lf 1941733) (lf 3318163))) (node (node (node (lf 900812294652502150) (lf 86871619387416) (lf 900812294652502150) (lf 900812294652502150)) (lf 89464347826477860678582280) (lf 6510223437) (lf 62129722499121)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 63225610002451) (lf 12617996333166656897046) (lf 25502318684)) (node (node (lf 32437539397643) (lf 136353804124246) (lf 32437539397643) (lf 32437539397643)) (lf 101717107875993) (lf 123709890863261) (lf 3350935)) (node (lf 6509830175) (lf 117661167575174) (lf 1044962122311188646) (lf 3211625))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 129204227498123) (lf 132505178546321) (lf 64329148424243)) (node (node (lf 30238247673875) (lf 1425509) (lf 30238247673875) (lf 30238247673875)) (lf 3825639475) (lf 66526426882073) (lf 3383707)) (node (node (lf 120407060603027) (lf 15436914790) (lf 120407060603027) (lf 120407060603027)) (lf 12550824107) (lf 1843297) (lf 3162443)) (node (lf 123705863938193) (lf 14027399305) (lf 132506789404841) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (lf 1482925) (lf 6241755211) (lf 130307900334283)) (node (node (lf 96217938927759) (lf 11678236702) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 133604958691475) (lf 8121131093)) (node (node (lf 118207768879239) (lf 117660227125306) (lf 118207768879239) (lf 118207768879239)) (lf 1396146674501730326) (lf 121510733373595) (lf 3260709)) (node (lf 8117414157133615939724) (lf 175925618933792) (lf 106994141370980030466244642) (lf 3490135))) (node (node (node (lf 10134610055) (lf 9664225296) (lf 10134610055) (lf 10134610055)) (lf 6715398561535624495238) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252833928) (lf 12214255651) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 7852433429) (lf 1693419988130267192)) (node (node (lf 720660063086346376) (lf 15704342595) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825655849) (lf 6510321741) (lf 3309875)) (node (lf 10671579287) (lf 6912811079) (lf 57731273482279) (lf 3490145))) (node (node (node (lf 2885804043) (lf 100065759117336) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 7584096337) (lf 1657386792527724592)) (node (node (lf 14161240211) (lf 16107044899) (lf 14161240211) (lf 14161240211)) (lf 92487031319405306755432466) (lf 14430126278) (lf 3187075)) (node (node (lf 32437673615371) (lf 126458467762266) (lf 32437673615371) (lf 32437673615371)) (lf 833265998702641304) (lf 995415378645057692) (lf 3473729)) (node (lf 53328528777233) (lf 5436416071) (lf 66528037642343) (lf 3391851))) (node (node (node (lf 112710479126669) (lf 11678220316) (lf 112710479126669) (lf 112710479126669)) (lf 6862972516324592599178) (lf 1080978823225868432) (lf 1666395641519685682)) (node (node (lf 30238247673863) (lf 16107552880) (lf 30238247673863) (lf 30238247673863)) (lf 12685058227) (lf 66526963769417) (lf 3277079)) (node (node (lf 120407194820755) (lf 16108003440) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665309) (lf 53332287299617) (lf 3342667)) (node (lf 319523) (lf 6107537483) (lf 136905372803241) (lf 3342709)))) (node (node (node (node (lf 89070240874630) (lf 3441023) (lf 89070240874630) (lf 89070240874630)) (lf 1368103) (lf 5436448781) (lf 129758144512202)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 133605361344659) (lf 136905641320629)) (node (node (lf 118208171532423) (lf 15369453626) (lf 118208171532423) (lf 118208171532423)) (lf 101717107957911) (lf 120960977551514) (lf 3211559)) (node (lf 18144022454295) (lf 811075) (lf 1089999767986790562) (lf 3359067))) (node (node (node (lf 13355901063) (lf 9664503824) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 5436399631) (lf 132507057627309)) (node (node (lf 3422740499) (lf 14362001443) (lf 3422740499) (lf 3422740499)) (lf 797232803100295312) (lf 16443482325) (lf 136905574121656)) (node (node (lf 828750302635262088) (lf 119861129461846) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279136281) (lf 6241755165) (lf 3424567)) (node (lf 18144022470673) (lf 6912925767) (lf 1612345298024710182) (lf 3309923))) (node (node (node (lf 5033517067) (lf 119856968712216) (lf 5033517067) (lf 5033517067)) (lf 8560118009301034123400) (lf 62128917192777) (lf 132506990739632)) (node (node (lf 86321931657363) (lf 16643981347) (lf 86321931657363) (lf 86321931657363)) (lf 133603213631667) (lf 14430027926) (lf 3293443)) (node (node (lf 50031738707979) (lf 136354072559706) (lf 50031738707979) (lf 50031738707979)) (lf 1531963) (lf 794719) (lf 3178821)) (node (lf 6509830161) (lf 7047094345) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 63228026200147) (lf 134706483585203)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 12416622741) (lf 103972048106303450790821912) (lf 3375389)) (node (node (lf 6862900449933387776138) (lf 16644874360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 103916332482716) (lf 12986944728738332016672) (lf 3457359)) (node (lf 1368227) (lf 7181262859) (lf 8855486620552901755048) (lf 3424633)))) (node (node (node (node (lf 1543626759) (lf 83572547584016) (lf 1543626759) (lf 1543626759)) (lf 10846928731713944436742) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 114908697043081) (lf 15369224222) (lf 114908697043081) (lf 114908697043081)) (lf 7583703085) (lf 1089990970819895442) (lf 1103514964915290292)) (node (node (lf 31338296188951) (lf 133053390143546) (lf 31338296188951) (lf 31338296188951)) (lf 12282388647) (lf 53332555817045) (lf 3162411)) (node (lf 52228882915351) (lf 1745097) (lf 893029) (lf 3490139))) (node (node (node (lf 110511187370119) (lf 131951059927056) (lf 110511187370119) (lf 110511187370119)) (lf 3825606697) (lf 1504253957957566478) (lf 1080994217999302828)) (node (node (lf 5570453523) (lf 15033172003) (lf 5570453523) (lf 5570453523)) (lf 32439284441139) (lf 48934106587207) (lf 136905574121656)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 8120639513) (lf 123709890977949) (lf 3391803)) (node (lf 2214846489) (lf 127008023060679) (lf 127008828350631) (lf 3457383))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 10994520700901422022666) (lf 123709085556881) (lf 1085497268139327664)) (node (node (lf 954848893111279762) (lf 1425475) (lf 954848893111279762) (lf 954848893111279762)) (lf 8929061901273753084066) (lf 53332287348809) (lf 3449251)) (node (node (lf 87421711769747) (lf 128657893703776) (lf 87421711769747) (lf 87421711769747)) (lf 172627285327898) (lf 6376087583) (lf 3293509)) (node (lf 123705863954585) (lf 14027399367) (lf 108807751456828358694338600) (lf 3482023))) (node (node (node (lf 1140973575) (lf 15369207836) (lf 1140973575) (lf 1140973575)) (lf 12684992683) (lf 63228026183699) (lf 134156727763122)) (node (node (lf 47832446984199) (lf 12214640694) (lf 47832446984199) (lf 47832446984199)) (lf 9002857885867424759956) (lf 51133398278171) (lf 3408159)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 1499311) (lf 15101296800) (lf 3342673)) (node (lf 368681) (lf 120410282221707) (lf 59930565173323) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3441021) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417385) (lf 128656552321162) (lf 1630362445917470762)) (node (node (lf 96216999387275) (lf 136349911810076) (lf 96216999387275) (lf 96216999387275)) (lf 15906250925) (lf 133605092925651) (lf 66528306159669)) (node (node (lf 87421443301511) (lf 133053121708086) (lf 87421443301511) (lf 87421443301511)) (lf 30239992635415) (lf 12765570287955624935450) (lf 3178789)) (node (node (lf 6936696433977169445004) (lf 136355548954736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 21475295280) (lf 63229100089443) (lf 3408215))) (node (node (node (lf 4765048839) (lf 11678122000) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 14027432077) (lf 7315742765)) (node (node (lf 7674638247921714299016) (lf 136350046027806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 6241853525) (lf 66528305946681)) (node (node (lf 101715631349911) (lf 827459) (lf 101715631349911) (lf 101715631349911)) (lf 1515577) (lf 6241869853) (lf 3244337)) (node (lf 88521357615255) (lf 125358554317000) (lf 2007269) (lf 3375457))) (node (node (node (lf 1138699) (lf 10200834072) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 7583965261) (lf 62129454063665)) (node (node (lf 12013723795) (lf 15436374118) (lf 12013723795) (lf 12013723795)) (lf 63225878437907) (lf 12617996333166656798742) (lf 25502253148)) (node (node (lf 50031738724379) (lf 123159932829786) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 1008927827197329612) (lf 3375425)) (node (lf 18143888220177) (lf 126457260597382) (lf 127558852591782) (lf 3309929))) (node (node (node (lf 7453250302387237781643) (lf 86871887822876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167055019) (lf 132506252353681) (lf 63228563054643)) (node (node (lf 17044108140551) (lf 1876142) (lf 17044108140551) (lf 17044108140551)) (lf 7852171315) (lf 66526963769429) (lf 3375377)) (node (node (lf 102814874558603) (lf 15704342629) (lf 102814874558603) (lf 102814874558603)) (lf 12550824091) (lf 53332555800657) (lf 3195211)) (node (lf 123705863905425) (lf 15638012041) (lf 136904835915977) (lf 3424627)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (lf 1876141) (lf 7315497035) (lf 130307900334251)) (node (node (lf 783705509597364358) (lf 100066161770526) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524510375) (lf 133605361377491) (lf 8121131061)) (node (node (lf 118209782161559) (lf 119859250413626) (lf 118209782161559) (lf 118209782161559)) (lf 1396146124410372118) (lf 120960977617098) (lf 3309861)) (node (lf 8117414155484147122316) (lf 581699) (lf 133606435250403) (lf 3539287))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (lf 8486285992611741450374) (lf 8707854109071898132620) (lf 132507057873101)) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (lf 132503030849681) (lf 14832804051) (lf 1693419988130136120)) (node (node (lf 828750302635278484) (lf 16107044931) (lf 828750302635278484) (lf 828750302635278484)) (lf 3825655833) (lf 53332555702301) (lf 3326259)) (node (lf 720663361889681550) (lf 4899528711) (lf 1612345848116297798) (lf 3514795))) (node (node (node (lf 5033287691) (lf 102264782405656) (lf 5033287691) (lf 5033287691)) (lf 15637815465) (lf 6510223377) (lf 1657386792259289136)) (node (node (lf 14161436819) (lf 16107462768) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 118211594469526) (lf 3195139)) (node (node (lf 50029859659787) (lf 128657491050586) (lf 50029859659787) (lf 50029859659787)) (lf 1116994424628740264) (lf 1008927826794610844) (lf 3506497)) (node (lf 6509830173) (lf 5973286983) (lf 62129454243913) (lf 3457387))) (node (node (node (lf 918828891648401546) (lf 100066027552796) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913990596238000266) (lf 1728595) (lf 1666395090623021106)) (node (node (lf 47832447000599) (lf 16241770610) (lf 47832447000599) (lf 47832447000599)) (lf 12148170901) (lf 53332287234073) (lf 3244315)) (node (node (lf 120407194820747) (lf 16241279077) (lf 120407194820747) (lf 120407194820747)) (lf 103916399599773) (lf 12986944728738600517712) (lf 3359055)) (node (lf 352291) (lf 7181279307) (lf 132506789159081) (lf 3252619)))) (node (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (lf 30239321546759) (lf 7315628109) (lf 129758144512170)) (node (node (lf 26940249612303) (lf 119857371365406) (lf 26940249612303) (lf 26940249612303)) (lf 792729753094504590) (lf 1089990970954121427) (lf 134706483601589)) (node (node (lf 118209782145159) (lf 126456320278586) (lf 118209782145159) (lf 118209782145159)) (lf 12416639143) (lf 990912328639266970) (lf 3260711)) (node (lf 18144022454287) (lf 630857) (lf 1876069) (lf 3391835))) (node (node (node (lf 13356032135) (lf 15369109520) (lf 13356032135) (lf 13356032135)) (lf 3825541159) (lf 5033746447) (lf 1080994218402152652)) (node (node (lf 5570224147) (lf 14362632278) (lf 5570224147) (lf 5570224147)) (lf 1080961229026328720) (lf 16443416725) (lf 16712106168)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 105180088500219139439820828) (lf 3522871)) (node (lf 2214846493) (lf 5839052807) (lf 128108608643271) (lf 3342691))) (node (node (node (lf 10403029131) (lf 123155503644696) (lf 10403029131) (lf 10403029131)) (lf 1400875) (lf 53331750363153) (lf 1085497268139327664)) (node (node (lf 99516339658901) (lf 16644333688) (lf 99516339658901) (lf 99516339658901)) (lf 133602945163411) (lf 118211594469526) (lf 3326211)) (node (node (lf 85231410240267290920763402) (lf 15033213024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1414162721943142426) (lf 6510338079) (lf 3195205)) (node (lf 88521357631641) (lf 7047159881) (lf 66528037642313) (lf 3375473))) (node (node (node (lf 17043571204107) (lf 119857237147676) (lf 17043571204107) (lf 17043571204107)) (lf 7315267629) (lf 63228026216531) (lf 133605898215603)) (node (node (lf 30238650327047) (lf 117659958689846) (lf 30238650327047) (lf 30238650327047)) (lf 16443187381) (lf 103972048137830297449857048) (lf 3391773)) (node (node (lf 8043618172539944263826) (lf 128658296356966) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1532087) (lf 123709890896033) (lf 3490127)) (node (lf 1400995) (lf 58829979607051) (lf 9150634525732254580904) (lf 3449251)))) (node (node (node (node (lf 2617368583) (lf 85771570872336) (lf 2617368583) (lf 2617368583)) (lf 10847144904496058220550) (lf 15906480331) (lf 129207784521898)) (node (node (lf 114910844559497) (lf 126454441230366) (lf 114910844559497) (lf 114910844559497)) (lf 3288670225) (lf 1744981) (lf 1117027413064843444)) (node (node (lf 48929945346057) (lf 136351925076026) (lf 48929945346057) (lf 48929945346057)) (lf 12282388631) (lf 53332555817037) (lf 3244331)) (node (lf 10551960966121102983190) (lf 1876169) (lf 958565) (lf 3539291))) (node (node (node (lf 92919001391241) (lf 133050571571216) (lf 92919001391241) (lf 92919001391241)) (lf 7046832169) (lf 1504253957957533710) (lf 1974385)) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (lf 63225878454323) (lf 48934106587159) (lf 7852630109)) (node (node (lf 50029859676187) (lf 128657222615126) (lf 50029859676187) (lf 50029859676187)) (lf 94300641405253634983526424) (lf 121510733455517) (lf 3440955)) (node (lf 53328528793625) (lf 118210990497927) (lf 127558852821190) (lf 3506535))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 10994736873683535806474) (lf 132505178579089) (lf 1990771)) (node (node (lf 954862087519248530) (lf 14362722390) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929061900174174208146) (lf 66526963769431) (lf 3482023)) (node (node (lf 87421711769739) (lf 131956428636256) (lf 87421711769739) (lf 87421711769739)) (lf 1414162721943142426) (lf 778327) (lf 3342661)) (node (lf 123705863954577) (lf 15638012103) (lf 108807751488355205353373736) (lf 3506545))) (node (node (node (lf 2080514063) (lf 126454307012636) (lf 2080514063) (lf 2080514063)) (lf 11611234445) (lf 102157552558725185994768402) (lf 1099011914909499570)) (node (node (lf 84023517438318590189256710) (lf 15369420854) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 51133398212635) (lf 3440927)) (node (node (lf 10478164982626875818004) (lf 131957099724906) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1499295) (lf 123709823778976) (lf 3162451)) (node (lf 10773348927599370633250) (lf 129206375243915) (lf 59930565173291) (lf 3219847))))) (node (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 1679437) (lf 1630362445917274154)) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 118211795902611) (lf 7852679253)) (node (node (lf 100615985504407) (lf 136351656640566) (lf 100615985504407) (lf 100615985504407)) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3195173)) (node (node (lf 8117288054694580748428) (lf 136355683172466) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 21475295264) (lf 106993846205060452603936802) (lf 3424599))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 15906611405) (lf 7584194637)) (node (node (lf 7674638256168252850316) (lf 1425443) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849709) (lf 7852466261) (lf 66527500640313)) (node (node (lf 101715094462601) (lf 1876035) (lf 101715094462601) (lf 101715094462601)) (lf 3825655861) (lf 6510321749) (lf 3162419)) (node (lf 10805829787) (lf 1630279) (lf 1892455) (lf 3408225))) (node (node (node (lf 1006739467) (lf 10939990040) (lf 1006739467) (lf 1006739467)) (lf 12416524455) (lf 6510223433) (lf 1657386792527921232)) (node (node (lf 14161207443) (lf 15704342563) (lf 14161207443) (lf 14161207443)) (lf 92484965266054652776169490) (lf 12617996332616565440534) (lf 3129438)) (node (node (lf 32437673615379) (lf 14630559834) (lf 32437673615379) (lf 32437673615379)) (lf 136901614280857) (lf 1008927827197329564) (lf 3408193)) (node (lf 2214830105) (lf 126458200121478) (lf 127008761233574) (lf 3342697))) (node (node (node (lf 86321394720907) (lf 10469269532) (lf 86321394720907) (lf 86321394720907)) (lf 129204361715851) (lf 1080987069898653896) (lf 1666395641519816786)) (node (node (lf 30238650343447) (lf 15436464230) (lf 30238650343447) (lf 30238650343447)) (lf 7852204085) (lf 53332287332377) (lf 3457297)) (node (node (lf 120407060603019) (lf 15705350250) (lf 120407060603019) (lf 120407060603019)) (lf 12550758555) (lf 53332555800609) (lf 3244363)) (node (lf 725166411895472272) (lf 1044949476249747592) (lf 136904835915945) (lf 3539315)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (lf 1876149) (lf 6241787981) (lf 130307900137643)) (node (node (lf 783713206245908618) (lf 102265185058846) (lf 783713206245908618) (lf 783713206245908618)) (lf 11879702699) (lf 120410953375891) (lf 112434528969722038816768052)) (node (node (lf 118208171532435) (lf 123157785346106) (lf 118208171532435) (lf 118208171532435)) (lf 12416639155) (lf 990912328639266970) (lf 3326245)) (node (lf 8117414157133615890572) (lf 614467) (lf 1053968771944571042) (lf 3211609))) (node (node (node (lf 13355835527) (lf 119856431841296) (lf 13355835527) (lf 13355835527)) (lf 8486322021408760414342) (lf 5436432455) (lf 132507057873069)) (node (node (lf 1543675923) (lf 12482723875) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 16443416787) (lf 1693419987324829752)) (node (node (lf 828746454143238280) (lf 16241279043) (lf 828746454143238280) (lf 828746454143238280)) (lf 8120639543) (lf 6510321693) (lf 3359031)) (node (lf 1318945) (lf 56630687899719) (lf 1612345848116297766) (lf 3539297))) (node (node (node (lf 2885902347) (lf 10201096216) (lf 2885902347) (lf 2885902347)) (lf 12416524425) (lf 7583965201) (lf 132507057856721)) (node (node (lf 7748434236364146507923) (lf 16241279011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213615283) (lf 14430126230) (lf 3227907)) (node (node (lf 50031738740763) (lf 131956025983066) (lf 50031738740763) (lf 50031738740763)) (lf 1116994424628740248) (lf 6510338139) (lf 3522881)) (node (lf 2214797329) (lf 7047028807) (lf 62129454243881) (lf 3244397))) (node (node (node (lf 918828892453707914) (lf 102265050841116) (lf 918828892453707914) (lf 918828892453707914)) (lf 1417261) (lf 50033618231379) (lf 134706483716307)) (node (node (lf 30238650327059) (lf 16644423800) (lf 30238650327059) (lf 30238650327059)) (lf 16443154611) (lf 66526963769369) (lf 3277083)) (node (node (lf 120409073868947) (lf 16242221170) (lf 120409073868947) (lf 120409073868947)) (lf 103916332548268) (lf 12986944728738600517664) (lf 3408207)) (node (lf 417827) (lf 7181393995) (lf 136904835670185) (lf 3375481)))) (node (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (lf 56628540153895) (lf 7315496973) (lf 1062978719843958954)) (node (node (lf 82209907429036952849072136) (lf 123155906297886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 981902380739747986) (lf 136905641074869)) (node (node (lf 6715326495144419672198) (lf 128655343566906) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416639127) (lf 120410617757850) (lf 3309863)) (node (lf 18144022421519) (lf 11953940565911115726914) (lf 827491) (lf 3440987))) (node (node (node (lf 22541666230281) (lf 126453501706256) (lf 22541666230281) (lf 22541666230281)) (lf 2751782921) (lf 1504253957957566534) (lf 1080994218402152620)) (node (node (lf 3422773267) (lf 14630469667) (lf 3422773267) (lf 3422773267)) (lf 1080961229026295952) (lf 1098999269653364884) (lf 136905574121656)) (node (node (lf 17044376608787) (lf 14362124374) (lf 17044376608787) (lf 17044376608787)) (lf 8120639541) (lf 123709890978005) (lf 3211577)) (node (lf 53328528793629) (lf 6912794631) (lf 128108608643239) (lf 3359079))) (node (node (node (lf 13624254603) (lf 10201374744) (lf 13624254603) (lf 13624254603)) (lf 58827831877675) (lf 101553901350691461164236816) (lf 132506990543024)) (node (node (lf 117108525703317) (lf 12215238710) (lf 117108525703317) (lf 117108525703317)) (lf 133603213598867) (lf 53332287348821) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 15369764960) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 172627285393450) (lf 6376087639) (lf 3227973)) (node (lf 88521357631633) (lf 7047028745) (lf 66528037642281) (lf 3408241))) (node (node (node (lf 1140973579) (lf 123155772080156) (lf 1140973579) (lf 1140973579)) (lf 7315234829) (lf 50033618214931) (lf 134156727894226)) (node (node (lf 47830836371463) (lf 119858981978166) (lf 47830836371463) (lf 47830836371463)) (lf 16443220149) (lf 1794139) (lf 3490077)) (node (node (lf 8043618172539944263818) (lf 131956831289446) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1532079) (lf 15101296848) (lf 3539279)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 9150666052578913616040) (lf 3506553)))) (node (node (node (node (lf 4764852231) (lf 86871082516496) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 13758980237) (lf 1941613)) (node (node (lf 114910844690577) (lf 128653464518686) (lf 114910844690577) (lf 114910844690577)) (lf 7583703081) (lf 5973385299) (lf 2039929)) (node (node (lf 88520954929301) (lf 14362001475) (lf 88520954929301) (lf 88520954929301)) (lf 100617327796375) (lf 6510321755) (lf 3309867)) (node (lf 10551960966121102983182) (lf 1745101) (lf 1876195) (lf 3244381))) (node (node (node (lf 110511187435657) (lf 136349106503696) (lf 110511187435657) (lf 110511187435657)) (lf 7046897705) (lf 1504253957554880526) (lf 62129722695761)) (node (node (lf 12013707411) (lf 1876003) (lf 12013707411) (lf 12013707411)) (lf 32439284424723) (lf 48934106488855) (lf 208914994790492)) (node (node (lf 32437539397651) (lf 131955757547606) (lf 32437539397651) (lf 32437539397651)) (lf 101717107974297) (lf 121510733389981) (lf 3506491)) (node (lf 2214846481) (lf 127007083520135) (lf 127558852821158) (lf 3539303))) (node (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (lf 129204361732267) (lf 132506252353737) (lf 64329148555347)) (node (node (lf 1237015) (lf 14631157850) (lf 1237015) (lf 1237015)) (lf 8929061901273685835922) (lf 53332287348761) (lf 3514795)) (node (node (lf 120407194837147) (lf 133055940280416) (lf 120407194837147) (lf 120407194837147)) (lf 12685107379) (lf 6376054815) (lf 3211591)) (node (lf 88521223381137) (lf 13490512009) (lf 136905372803303) (lf 3539313))) (node (node (node (lf 2080497675) (lf 128653330300956) (lf 2080497675) (lf 2080497675)) (lf 15906218155) (lf 102158438002440724053245970) (lf 133605831098546)) (node (node (lf 84023517546404981246148614) (lf 126456051843126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 31339772796967) (lf 50033349713947) (lf 3473695)) (node (node (lf 10478164982626875817996) (lf 133056611369066) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1433759) (lf 15101198496) (lf 3277139)) (node (lf 1384611) (lf 129207314768011) (lf 59930564976683) (lf 3375485))))) (node (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (lf 1876137) (lf 5436448843) (lf 1630361895557480490)) (node (node (lf 96216999387271) (lf 10940039198) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 133605361361107) (lf 7852679221)) (node (node (lf 118208171548823) (lf 12482797626) (lf 118208171548823) (lf 118208171548823)) (lf 1396146674501828630) (lf 121510733439179) (lf 3227941)) (node (lf 8117414157133615939732) (lf 21475229728) (lf 106994141352965631956762658) (lf 3473751))) (node (node (node (lf 13355786375) (lf 102264245534736) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 14832738445) (lf 7584194605)) (node (node (lf 7674638256168252850312) (lf 1425571) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 7852499029) (lf 1693419988130267224)) (node (node (lf 6789122479188201341064) (lf 15435874371) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136309) (lf 53332555767837) (lf 3277107)) (node (lf 10805829783) (lf 5839069255) (lf 57731273482311) (lf 3440993))) (node (node (node (lf 1812062219) (lf 11678187544) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 7583965257) (lf 1657386792527921200)) (node (node (lf 12013756563) (lf 15704809578) (lf 12013756563) (lf 12013756563)) (lf 92487031301390908245950482) (lf 118211661586583) (lf 3162371)) (node (node (lf 50029859659795) (lf 15369715802) (lf 50029859659795) (lf 50029859659795)) (lf 136901614182553) (lf 1008927827197264028) (lf 3440961)) (node (lf 2214830097) (lf 1646665) (lf 1908841) (lf 3359083))) (node (node (node (lf 95118293082253) (lf 10940022812) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022219) (lf 1008921229187940496) (lf 1666395641519816754)) (node (node (lf 47830836387863) (lf 15704899690) (lf 47830836387863) (lf 47830836387863)) (lf 12416622771) (lf 66526426865689) (lf 3211543)) (node (node (lf 120409073885339) (lf 16107044965) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 53332555735073) (lf 3293515)) (node (lf 1008894837821505688) (lf 1663051) (lf 136905372803273) (lf 3309941)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 7315529805) (lf 129207851638955)) (node (node (lf 783713206245908614) (lf 10603749406) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879702695) (lf 133605092909203) (lf 136905641320661)) (node (node (lf 118209782145171) (lf 12483076154) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957927) (lf 120960977617050) (lf 3162407)) (node (lf 1302559) (lf 680003) (lf 1089997568963535010) (lf 3342681))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 5436432399) (lf 130307900154029)) (node (node (lf 1812127763) (lf 12483584058) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 14295916693) (lf 16712106216)) (node (node (lf 828750302635278472) (lf 16643981379) (lf 828750302635278472) (lf 828750302635278472)) (lf 66524279136297) (lf 6241820701) (lf 3408183)) (node (lf 18144022470681) (lf 56629748359175) (lf 1612345848116068390) (lf 3162467))) (node (node (node (lf 5033385995) (lf 117657945423896) (lf 5033385995) (lf 5033385995)) (lf 15637881001) (lf 53331750395921) (lf 132506990739664)) (node (node (lf 1220629) (lf 16241680498) (lf 1220629) (lf 1220629)) (lf 133602810945683) (lf 118211594469526) (lf 3260675)) (node (node (lf 50031738707987) (lf 133055537627226) (lf 50031738707987) (lf 50031738707987)) (lf 1116994424628641944) (lf 6510338135) (lf 3547567)) (node (lf 6509830169) (lf 5973352521) (lf 66527500755017) (lf 3309933))) (node (node (node (lf 918828892453732493) (lf 10469531676) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288703019) (lf 63227757764691) (lf 134706483716275)) (node (node (lf 47830836371475) (lf 102266795671606) (lf 47830836371475) (lf 47830836371475)) (lf 12685090997) (lf 66526426767385) (lf 3293467)) (node (node (lf 120409073868939) (lf 16643981413) (lf 120409073868939) (lf 120409073868939)) (lf 103916332548252) (lf 12986944728738600452128) (lf 3440975)) (node (lf 811043) (lf 6107521035) (lf 9150666052579048063176) (lf 3408249)))) (node (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (lf 56628540137479) (lf 14027432139) (lf 129758144315562)) (node (node (lf 82209907429036952849055752) (lf 10604027934) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288702993) (lf 1089988771796639890) (lf 1117027414004498644)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 1810525) (lf 3424553)) (node (lf 17044242358287) (lf 1679561) (lf 860261) (lf 3473755))) (node (node (node (lf 84122371432583) (lf 128652524994576) (lf 84122371432583) (lf 84122371432583)) (lf 7046766631) (lf 12322848423588385046542) (lf 1067481769849749676)) (node (node (lf 5570256915) (lf 14631067738) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 1761367) (lf 16712007864)) (node (node (lf 17044376608779) (lf 15369683030) (lf 17044376608779) (lf 17044376608779)) (lf 8120639529) (lf 123709890977997) (lf 3359035)) (node (lf 18144022437905) (lf 98531217821732469624815622) (lf 128108608413863) (lf 3424615))) (node (node (node (lf 10403045515) (lf 15369175064) (lf 10403045515) (lf 10403045515)) (lf 58827831861259) (lf 132506252353741) (lf 132506722107568)) (node (node (lf 117110136316053) (lf 12483674170) (lf 117110136316053) (lf 117110136316053)) (lf 6863008549520194945170) (lf 66526426882133) (lf 3416479)) (node (node (lf 85232590957988797898440714) (lf 126458870415456) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 172627285393434) (lf 778331) (lf 3260741)) (node (lf 123705863954589) (lf 99135754527527676485877768) (lf 108807456308923179341512744) (lf 3457393))) (node (node (node (lf 17043571204103) (lf 10469810204) (lf 17043571204103) (lf 17043571204103)) (lf 11879686315) (lf 63227757748243) (lf 134156727894194)) (node (node (lf 47832447049751) (lf 123157516910646) (lf 47832447049751) (lf 47832447049751)) (lf 16443154581) (lf 51133398278219) (lf 3359007)) (node (node (lf 8043618172539877081226) (lf 133056342933606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1532063) (lf 123709823778976) (lf 3211601)) (node (lf 1859747) (lf 129207314784459) (lf 1925227) (lf 3539321)))) (node (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 14832771277) (lf 7584194667)) (node (node (lf 6493974569610265067656) (lf 131951999451166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703057) (lf 6241820755) (lf 66528306077785)) (node (node (lf 84122774184073) (lf 14630469699) (lf 84122774184073) (lf 84122774184073)) (lf 12282290327) (lf 6241869909) (lf 3326251)) (node (lf 10551960966121102950414) (lf 1876173) (lf 1908965) (lf 3342685))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046766601) (lf 1712209) (lf 62129722695729)) (node (node (lf 14161191059) (lf 1876131) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 12617996333166656897094) (lf 25502318700)) (node (node (lf 50029725442067) (lf 133055269191766) (lf 50029725442067) (lf 50029725442067)) (lf 136901614297269) (lf 123709890928797) (lf 3522875)) (node (lf 53328528793617) (lf 127008023044231) (lf 1044962122311188646) (lf 3178857))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 129205167038635) (lf 123709085524113) (lf 64329148555315)) (node (node (lf 17044108140563) (lf 15033811040) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 66526426882121) (lf 3547567)) (node (node (lf 102814874558611) (lf 136354475212896) (lf 102814874558611) (lf 102814874558611)) (lf 12685107371) (lf 778271) (lf 3424585)) (node (lf 123705863938201) (lf 15638077641) (lf 132506789404873) (lf 3359091))) (node (node (node (lf 2080497671) (lf 131951865233436) (lf 2080497671) (lf 2080497671)) (lf 12685025453) (lf 102158438020455122562727954) (lf 2007157)) (node (node (lf 87421443301523) (lf 128655075131446) (lf 87421443301523) (lf 87421443301523)) (lf 31339772796951) (lf 12765570287955625001034) (lf 3490079)) (node (node (lf 86322065875085) (lf 136355146301546) (lf 86322065875085) (lf 86322065875085)) (lf 102266796621982) (lf 123709823778976) (lf 3342675)) (node (lf 1417379) (lf 128657491853515) (lf 58830516477995) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208a4c3c48b0991 0x154421a4989853e 0xe442d5498b8892 0x7bc2d6498d8716) (w 0x2624325498f83d2 0x264e40687b49323 0x1d0c37bc80d0ded 0x257a4cbc19b132b)) (q (w 0x1d0a4ccc9570b92 0x26541c3499b901a 0x267e0a6819a933b 0xe243a6c6df0e99) (w 0xe2436e874a9343 0x1fcc3f849a38dfe 0x1aa44d3c747134b 0x26ae14f83889353))) (q (q (w 0x16ea4d6c14d1219 0x1fcc3d349af8b16 0x154c2b849b18fe2 0x172435349b38382) (w 0x25240a68912936b 0x26e637b87a2936f 0x26ee370880b0d89 0x202a4dec80d0fd9)) (q (w 0x27063d189bf901a 0x27162b889c38d8a 0x1ee24e3c80d0e6d 0x272e2d889c98db6) (w 0x1b144dfc9bf0fd9 0x273e12385f4939b 0x1c024e8c80d0fa5 0x19b430849d38dbe)))) (q (q (q (w 0x275e40a86c493ab 0x1c0436286df102d 0x27661d284be8e03 0x276e44482631119) (w 0x6724eec10909a1 0x17244c849df829a 0x7040de882e9323 0x1a96352864a93c3)) (q (w 0x278e0fa82d50021 0xb1c38187f90e49 0xcb418242c783f6 0x2796179869a8e4b) (w 0x13424f3c68b0d7d 0x27443da49e987b2 0x27461ec83c28f6b 0x1d0a4f5c2e705ad))) (q (q (w 0xe141aa89ed938e 0x1fac3aa49ef8382 0x1e7629983950f3a 0x67a4f8c2230b79) (w 0x1e924f9c387132a 0x22524fac7ff1002 0x1b843fe49f783be 0x27ee3d587a893f3)) (q (w 0xe1c2b789fd8e96 0x28063ec877093ff 0x11742be4a039026 0x281e3d58772940b) (w 0x15ba36cc6d90e61 0x20043a247319372 0x282e1c38a098ffe 0x42506c5551125))))) (q (q (q (q (w 0x1e42507c16102ca 0x284e3d18a11901a 0x1ce250ac6dd0e79 0x285e37c87399002) (w 0x242a50aca150f31 0x42507c8af141e 0x57c0b188b7916e 0x1ff20afca0f02ce)) (q (w 0x22ec00841639422 0x22be45780109177 0x1c341ca86d50eb5 0x286640886c4941f) (w 0x24c250dc9fd070d 0x5ca50ec5570ab6 0x22420b9c1750016 0x420bac55f0ab6))) (q (q (w 0x4245fc3a3117e 0x1cb250fc16902d6 0x269c355472d901a 0x288e39687429443) (w 0xadc1ab4a258612 0x28a63f98784944f 0x20343c04a2b8df6 0x1bea517c7ed145b)) (q (w 0x22ac00846fb8db2 0x23cc19689409157 0x28ce2d8889a9463 0x23dc47984db1209) (w 0x28de51687a2946b 0x1bfa51cc8010ffd 0xcb44af46dd8dba 0x1fec3824a3b91ee)))) (q (q (q (w 0x83a51ec1fb0e6a 0xe52459c9371166 0x1b543864a3f8ea2 0x31428746d583f6) (w 0x16742d186768e1b 0x290e24684cc9483 0x42522c2630c2d 0x162c3094a47818e)) (q (w 0x1b5c3c985009493 0x292e2a7856e8daf 0x1e8c526c80d0ed5 0x29464008792949f) (w 0x1bf2529c4570ae9 0x295e21d8a559402 0x296649e85dd1271 0x296e4448a57033d))) (q (q (w 0x22223b9c7730875 0x28344484a5d8abe 0x15742ac8930941b 0x11cc4a44a0d941a) (w 0x266c4054a5f92ee 0x16ba4cdc6c5070e 0x157c4514a618b92 0x268e4d1819e94c7)) (q (w 0x28f64b78a3d0675 0x2272532c8a70021 0x29a64508a678b06 0x19d2535c58312b1) (w 0x195a536c59d0b46 0x121426649d193a2 0x8ae0f8822a94df 0x29c612182470cad)))))) (q (q (q (q (q (w 0x195432883df0be5 0x20563d5881494e7 0x1c040cf46ff8dfe 0x167c2d186b094eb) (w 0x29e636d87d694ef 0x29ee02f86170b21 0x29f646d84db11d9 0x185a53fc5df07c9)) (q (w 0x1f1a540c279050e 0x8141a647c7901a 0x11ac28a434d869e 0x2a0e2af8894869f) (w 0x1cec3f1c7f30fc5 0x2a1e40687de950b 0x195c32884210c6d 0xd2a544c207049e))) (q (q (w 0xac21a5c2030412 0x28241c24a8b8492 0x2a3e50486c0951b 0xe8a548c7c70ff9) (w 0x20043974a938902 0x27e43ef4a958fc2 0x27e612783e48fbf 0x2a5e088810d0021)) (q (w 0x1fba54cc5a10c6d 0x27b41ab47ef9472 0x1fe43634a9b870a 0x7ec0018703153b) (w 0x2a8634088a2953f 0x2a0a3f0c8010fc1 0xa5432a4a838aa2 0x1b2436380029547)))) (q (q (q (w 0x1b2651c87d48d8f 0x19a2552c67f0d7d 0x5a445d4aa78d02 0xcac19688609553) (w 0x2ab619688d49557 0x1cfa557c3a50995 0x187436146df8dbe 0x7dc2ce858e9563)) (q (w 0x2ace4e387fc8b1f 0x2ad602e805f0c35 0x2ade02c805b0c35 0x1b6e3eb86db0e91) (w 0xc1a55cc2bf0cd5 0x2af61c28abb9446 0xd5a3e5c7d90f95 0x20043e44abf857e))) (q (q (w 0x2b0625684968f93 0x16fa561c6df06a9 0x187432745bf8422 0x1dee3fc877a958b) (w 0x1fe43b04ac78ea2 0x2b264c488e88ec3 0x1aba565c61f0d85 0x28b43e94acd8b8e)) (q (w 0x2b462458514959f 0x1eda569c61f0c91 0x14dc1d14ad58fe6 0xbc01984d295af) (w 0x26f64de876a95b3 0x15d256dc4190a1d 0x92c2f94add87be 0x2a8a56fc64f0caa))))) (q (q (q (q (w 0x12ac1d14aa38c3a 0x1adc179869895c3 0x14d456b4ae38d5e 0xad410182b295af) (w 0xad60d385788567 0x2b962e3867f0d5d 0x1abc359824f0be1 0x2ba63e5860495cf)) (q (w 0x251a422c8450021 0x1ff43614aeb8aae 0x2a743a846e18dc2 0x2a7a54ec3950006) (w 0x1a6a576c2b9057a 0x155c4a84aef85ea 0x1334255857895e3 0x7f60fe801095e7))) (q (q (w 0x2b8a57ac45d0745 0x23d257bc6af0b46 0x107c2bc4af98aae 0x156c49b4afb8afa) (w 0x283e50781fa95fb 0x236a57fc55b1055 0x156c49e4b018ab6 0x2c1636f83569607)) (q (w 0x2c1e46d855511b9 0x2c2646a832b108d 0x15b22c6c59d0b19 0xe742a34a1b9436) (w 0x1eac3ed45458a8a 0x2c2e24584cc8a8f 0x143c586c4b10ce9 0x14e42874b0f890e)))) (q (q (q (w 0x1abc12786b29623 0xc1c51183889627 0x105413a8a0e9447 0x1b0c19a83370952) (w 0xe140bd817d0d82 0x10563a186f10ffa 0x19f256dcadb0a29 0x200437c4b1585a2)) (q (w 0xd5c50b819c962f 0x26fc3554b19837a 0x2c6e34089bf8d8a 0x203a58ec9c30ad9) (w 0x1b1427f8b1f94a2 0x2c8e2a6851d1643 0x2c961f483ef1539 0x10560d9813b0829))) (q (q (w 0xd62593c58b0ce9 0x17c2014b29942e 0x67a595c50f0a16 0xe1237dc3070df6) (w 0x7842344a219442 0xe741cc85750af2 0x18de2128636965b 0x13fc3c8c6e10f21)) (q (w 0x2cc626384b4965f 0x19d42e3867f0d4d 0x187c3004b338b76 0x2cde2ee8656966b) (w 0x28de2618a370ae1 0x2a7258bcb170f25 0x86259cc47508da 0x2cee2d885ab0b9a))))))) (q (q (q (q (q (q (w 0x1f6459ec8130d89 0x2cec3dcc7b9167f 0xc36887a10e2a 0xfbc1d8855f01ea) (w 0x172c59c84c501de 0x16c42d5843b0036 0x1f643c287b70ee2 0x157c40888130fe6)) (q (w 0x2d061f483ef0762 0x2bd25a1c5c70cad 0x4ec2814af588ae 0xa0c31b4b4587da) (w 0x15c231bc6570c9e 0x112c0ce8b479372 0x4e40cd4b4980f6 0xe8c24084009697))) (q (q (w 0x2d3e28e8502969b 0x6725a8c6810d81 0xe2237fc6c50dfe 0x151c3d44b539312) (w 0x172c22886448a8f 0x2d5e224856e96ab 0x1a3c107862d0be9 0xadc33c4b598d26)) (q (w 0x15c4527843496b7 0x2d6e33f8b5a96bb 0x83a5afc0d510d1 0x2b9c1738b618c5a) (w 0x67a5b1c6b31626 0x66a5b2c4c11456 0x11243224b47968e 0x2da6032806296cf)))) (q (q (q (w 0x15c25b5c5e10b79 0x147458e4b6d888a 0x2dc60da886896df 0x2dce3d885890b55) (w 0x211a5bac4631045 0x20543c441bb8376 0x2dde26188158d8a 0x1b125bcc701133d)) (q (w 0x3740954b7b901e 0x2dfe051882296fb 0x1b143ff8801101d 0x14745c1c6bd1703) (w 0x1d6c1ca4b858cfe 0x2e1e09588468eb7 0x4cc0b38b710335 0x2e263fe86be96e3))) (q (q (w 0x8845b54b8b901a 0x16f25b5c20f0c72 0x80c5ac85bb0066 0x162c33a869316d6) (w 0x1ee42d54b8d873a 0x2e3e47485c90f73 0x2b9a5c8c10b108d 0xb345b0cb1316c2)) (q (w 0x2e564f586b29727 0xe14504ca090d85 0x19343574b97839e 0x155c0e78b6e9733) (w 0x2b3656685aa9737 0x1b1440887f30f6e 0x2e7e4718ae6973b 0x229c3478b630cf1))))) (q (q (q (q (w 0x1ed42d54b6391c6 0x172422487b58c8a 0x2e8e3d587889743 0x202a5bbc0f716ed) (w 0x155c5d2c6c50dc2 0x278a5d3c61d0a3a 0x148c4344ba984ce 0x15e45d281d71757)) (q (w 0x18742588b771112 0x205a5d6c3b10aae 0x1b145d284f9160a 0x1e241bb84bf11ae) (w 0x2ddc44489d70f56 0x23545d68679056e 0x23941d885570c3a 0x1b145c5880a8f13))) (q (q (w 0x18745d6c67f1717 0x23925d7c8dd0aae 0x5345824b8f971e 0xdec3628889102e) (w 0xadc16888d7160b 0x1e245d78bb18cf2 0x236c5d388df0aae 0x2ebe46e83c30992)) (q (w 0x186c5d9c5810f71 0x23a431c85c904fa 0x10525dac39d11c6 0x21a44058523101a) (w 0x7640ef86c51112 0x229446c84b10af2 0x15f220ac55711c2 0x2d7c25a4bb783c6)))) (q (q (q (w 0x1a7c35e85170a46 0x1fcc3fe87b70b56 0x1b144058811101a 0x211c20a86750b02) (w 0x18745d784df09c2 0x237c47683b10aae 0x132446d8b63174e 0x2d7e47288dd0786)) (q (w 0x2d8e16b800b04d1 0x222403d80f714b5 0x78c0ec843f1046 0x2ebe2bc8575035a) (w 0xd6c5dcc6df102d 0x1a7c2d54bbb8d8a 0x1fcc3fe87b70d7a 0x2ef64058811101a))) (q (q (w 0x1b0a5dfc3c30991 0x5bc46b83571566 0x4cc15b80c70022 0x145c2588679114e) (w 0x18745af85150a16 0x2d7e1bb88889567 0x19fc30e8b071715 0x143a5e0c6090cea)) (q (w 0x2efc5e083fd148e 0x229c33a867d0962 0xe12523cab30c12 0x1d3c3994ab38e9a) (w 0x1b1418388170e67 0x2f0e07583311783 0x2f1626480310999 0x208c3d5807b0ee5)))))) (q (q (q (q (q (w 0x10fc23189d71112 0xec45da857506f6 0x12c44768ba711be 0x2c1c5d888e50d1e) (w 0x291c46e8bc511b6 0x187428e8ba48ee7 0x2e9c3c488de974f 0x2f1446d8b070ee6)) (q (w 0x2e523b9ca4711ba 0x238c45387899726 0xd0c3594b938d1e 0x1a3c42386791726) (w 0x236c0038a7d09ba 0x211a5c9ca47178a 0x23b427084df082a 0x2ef436244158d1e))) (q (q (w 0x13844238baf0a2e 0x16041d8878911da 0x235420a86750cf2 0x1c30e88e3114e) (w 0x23945238bc511b6 0x2ec23c4cb9311be 0x2e4c46f8789082a 0x2f1446d8b070ee6)) (q (w 0xe7420088dd148e 0x2e9220aca47000a 0x237c2a787738c3a 0x145c29a8bc511b6) (w 0x105620a8a470a16 0x19fc5e28b011715 0x187420a86090cea 0x151c2b54415948e)))) (q (q (q (w 0xd9c13445478c8a 0x291e18588d48f13 0x2d642de831d0451 0x8445234b938b16) (w 0x18e42f085bd0636 0x20043978b930406 0x133406e86bf0ffe 0x238c5c6839d0c3a)) (q (w 0x19f415b867f114e 0x1cbe20a858b0cea 0x2d64523c3c10b75 0x291a5acc58b0406) (w 0x2d6431c820f0bc2 0x238c5c6839d0e5e 0x162c33a8693114e 0x2f145df4415882a))) (q (q (w 0xa5405288228e5f 0x24e0388093035a 0x112421d856f0c92 0x1f5439788db0762) (w 0x1ffc40087a50eda 0x239433a867f0d7a 0x2e841d284c8948f 0x23944748b9f11da)) (q (w 0x2e845cf88ec96b3 0x23a45ac88db0762 0x19be2c0866f11ca 0x19e45acc67f1705) (w 0x108430e8a470cde 0x153431588e90852 0x238c20a83a30a3a 0x21a40eb88888cdf))))) (q (q (q (q (w 0x19bc2ba88de948f 0x238c1d184250842 0x27344da466f882a 0x10842128574971b) (w 0x1e225cac3a31727 0x142c46e478980ba 0xe8c212841b0cde 0x2222337c8e3082a)) (q (w 0x2ea45b14ba183b2 0x16ec2de8033043e 0xbb4107869b0bca 0x162c33a867d0c36) (w 0xe8c20d862f0cde 0x105647188a7082a 0x19be30e8b59173d 0x7042808a130add))) (q (q (w 0xdec46b8889029a 0x19ba509c54d06e6 0x2b9a5acc54d0a3a 0x1f5a5b1c3a3095a) (w 0x2e9e3228b3f967e 0x17242a6861d0892 0x237c5ac88e511da 0x2b3c25f4b5991d2)) (q (w 0x2b3e22483b10c8a 0x2e6a08cc119170d 0x2d841a2884709ba 0x236c47188a70d66) (w 0x12fc370878096c3 0x236c5b08a7d0762 0xe8c28e8483095a 0x18744718b590c56)))) (q (q (q (w 0x1534472841508d6 0x172456746e191be 0x12fa567c8ed14fa 0x24c21d4b598762) (w 0x1f4c3b785710c92 0x1e1440687f30f46 0x11242a784bf0f02 0x21a4296866e8127)) (q (w 0x186c02e826902ce 0x14442a788a70cda 0x18ac20d862f084a 0x236c47184870746) (w 0x105437088dd0916 0x3dc0cd416791be 0x18ac0b38ae68cdf 0x1b8446e84870746))) (q (q (w 0x23a456788e3082a 0x236c1d1854f0c56 0x1b8446e848b090e 0x11ac30e88e311be) (w 0x2e520b3c8e5082a 0x2e4c5b146e18906 0x2b3e471841502ce 0x12b42558b990ae9)) (q (w 0x238c567862b0746 0x211a567c167082a 0x1fe43a84b6183c6 0x59a3a8c3950f5e) (w 0xf9c5974b639726 0x21a430d8523170f 0xe8c25585749737 0x10540b38b6311c6)))))))) (q (q (q (q (q (q (q (w 0x162426f8750975f 0x10d43da84bf07d2 0x20343c3876b0762 0x19143eb87d30fb2) (w 0x2c1c46d8baf087e 0x126c243848311ba 0x23a42e48b630746 0x238c47088a511b2)) (q (w 0x11ac30e85f70cb6 0x239456788ed082a 0x1ec5d088468ea3 0x1dc425f843b09c2) (w 0x204c3f987d90f0a 0xec441186c51022 0x15d42bc843f08c6 0x120c2558b0711b6))) (q (q (w 0x1d4431583a3090e 0x238c0b38acf11da 0x59e472841508d6 0x208a3a8c5c90b55) (w 0x65c28247b583c6 0x3d40778b25087a 0x1e4c3c28771098a 0x204c40087f30fb2)) (q (w 0x1ada3c9c80f1022 0x203e2f285bd048a 0x19dc359836113d5 0x284c407820f0d22) (w 0x186c22488e3114e 0x2b3e1d1841b0c5e 0x1a441d1862f041d 0x203c3598b63895a)))) (q (q (q (w 0x9a430d4ba18b16 0x2ec61868676975f 0x2ed62f2821f0b79 0x2ef634882cb0ced) (w 0x18bc30d87890a21 0x121c1d1841b084a 0x1d541ca47898b16 0x162c4078b628eab)) (q (w 0x229c471841502ce 0x162c2358ace977f 0x32c471851d02ce 0x2e1c30d4acf882a) (w 0x2b3c1ce863904fa 0x153428e8bbf0cee 0x59c2c5846b0c3a 0x2b3e471841511d2))) (q (q (w 0xd74144818b1735 0x12bc255836306c2 0xb9c24a82d7041e 0x2d8c33b80cb061a) (w 0x1b844078ba1160e 0x187427a8acf11be 0x10540b3858b08d6 0x421aec8a711c6)) (q (w 0x179402e85bd0442 0x10945b1861b0a22 0x1e241d186770836 0xd7446e84870922) (w 0x162c20a88e3114e 0x270c2b5435d82ce 0x1534567c4490f13 0x6b40954b638a3a))))) (q (q (q (q (w 0x16ec3d284c70ade 0x8143ff85f51002 0x279434d82f70d7a 0x1b2435e47ff8cfe) (w 0xefc1144b878c8a 0x83c2dd85bd0596 0xd8416b4b9b8bea 0x2e6c10288a71426)) (q (w 0x211c22487ff0cee 0x2d8c53e84ed091e 0x106c317861b0a3a 0x187447188a70746) (w 0x59c2c5841508d6 0x15341ae88ed11d2 0x16f401983c08fff 0x17d45b1c5bb1427))) (q (q (w 0x1e1c25f4b9b8406 0x17143eb83a50fb2 0x171c2fa82470c8a 0x236c53e844916c6) (w 0x187447187ff0906 0x59c2c5841508d6 0x1f5e2a6835d11d2 0x1ffe2dd89cf0b89)) (q (w 0xe8c21084290125 0x122c24388db14fa 0x11ac30e87d711ba 0x1ffc1d288e9082a) (w 0x238c0b3858b06ba 0x105447186e08127 0x24c5ca88de8dc3 0x2e6c31c47d791c6)))) (q (q (q (w 0x237c37087d7073a 0x59c471858b0126 0x1774357409386ba 0x1b862008bae86bb) (w 0x141e082290b89 0x83c16582cd0dc2 0x19dc2c58b630bc2 0xe8c2438483095a)) (q (w 0x229c049862d0c56 0x59c2c5841511c6 0xe8c25686ae8127 0x2c241c241678bba) (w 0x6ee0dd8888882b 0x229c0088a970202 0x1f5e1f386168dc3 0x13124e7c1d11045))) (q (q (w 0x85c59c8b2501e2 0x1e843d885890b62 0x13541f783950eb2 0x1dc42b5898b09b2) (w 0x1f643d187850f6e 0x2044409880d0fe6 0x11241d8854f1016 0x229446c851d0d8a)) (q (w 0xe8c20285f711c2 0x235447288e911c6 0x28254bc8db0a9e 0x208c50f8b95806e) (w 0x72403888471112 0x10ec26e81ad036a 0x1e8c3b8856b1496 0x202c409880d0fb2)))))) (q (q (q (q (q (w 0x1124362854f114e 0x109c20f88690762 0xfdc28585170a7a 0x153c54b88dd15b6) (w 0x236c47488e30746 0x19fc5cf41c991ca 0x16042d5863d0d7a 0x15d428b84190c22)) (q (w 0x20343fe83b1087e 0x20443f987b71016 0x24c47488e50d8a 0x2a5e1bb88d6943f) (w 0x3dc181888906aa 0x172c10b8b39098a 0x160412985ab0b62 0xf9c1f786110c2e))) (q (q (w 0x1edc3b88a1f086a 0x1fcc3ec873f0f0a 0x205c40888130e9e 0x238445288d90d8a) (w 0x2c0446a83a3080a 0x196c0e488df0762 0x23a439788db11c6 0x142a5cfc8e50126)) (q (w 0x23745d0c3f70a6e 0x72446f8b9f175f 0x1cbc47183a30cb6 0x2cec00d85b08393) (w 0x1e843d887150b12 0x136426a83950eb2 0x1edc3b8856b0876 0x20343f987d90f46)))) (q (q (q (w 0x236440588111026 0xec42a788e1114a 0x1e845b94b3b8892 0xc59c86d10b96) (w 0x130c1f784750032 0x1e044c5843b097e 0x1eac40687bb0ed6 0x153c2b587a90f46)) (q (w 0x1b123c0c4490762 0x196c28e8b3b9676 0x239447484050bee 0x2dce46d854f05f6) (w 0xfdc28585171675 0x196c2a78b7311ba 0x238c1d184050bee 0x2394474872f11b6))) (q (q (w 0x1b0259dc1c905f6 0x7844114b738cfe 0x10d42c08b40973f 0x1f6415b87710cfa) (w 0x222446b8813160a 0xdec1b98a1f0d8a 0xe8c47088a511b2 0xec458081c905f6)) (q (w 0x236c4718b3b11be 0x2ebc47288e90e5e 0x238c1d18b3b11be 0x287e2c085aa8393) (w 0x15fa582c14d0a05 0x2cee21f844d173e 0xea45a0c7590729 0x160438585ab0f42))))) (q (q (q (q (w 0x1a2c11c867503f6 0x1ab4325867f0d12 0x1fd43dd87db136a 0x15ac31387a90f56) (w 0x151e22485c90a8e 0x1b123d4c3f70a15 0x160433a47bb8ab2 0x19f4176869a8fb7)) (q (w 0x273435647f58cea 0x15541d887b8939b 0x239447488ed0b92 0x238c0e487f50b02) (w 0x151a3dcc72f11b6 0x14dc46f8b0114fa 0x23741fb850b0a2e 0x229446c872f0f72))) (q (q (w 0xe8c20288e511c2 0x72447688e911c6 0xce40e283848393 0x1ee64d886a68a8f) (w 0x1a324d8caad0709 0x1e841c182e50fce 0xe5414a87590d82 0x10fc222846d0caa)) (q (w 0x238446c856b097e 0x1d0c28e85570d3a 0x202c40687fd0f46 0x2e7e40887f30f0a) (w 0x16ac2d882370bb5 0x1ec43e18589175f 0x13541ca87590f42 0x1fcc3db8b9f09b2)))) (q (q (q (w 0x236c1d886c51022 0x238445288d90e5e 0x18ec20285f70cb6 0x7242ab88e50d3a) (w 0x1d6647180930746 0xd841fd827704d1 0x2ecc33e86110c26 0x171c39788db0762)) (q (w 0x237c22b864f0caa 0x24c45385570eb2 0x72447183a311ca 0x133408088468eb3) (w 0x10fc3c44b9f89da 0x1cbc53e878995be 0x24c46f854d0a3a 0x2ece47187590392))) (q (q (w 0x2ecc5dfc45715bd 0x238c1d180930eb2 0x293c2b747598392 0x19525d9c07b0872) (w 0x17420f826904ee 0x229c56d850b06ca 0xe525e3c3f70c2e 0x2f1c46e4ac7958e)) (q (w 0x238c1d181c90eb2 0xd5446b41c98126 0x1d6615b825306c2 0x14523ccc7ab0f31) (w 0x2d7c46b4bc782de 0xec45808b9c96bf 0x2e76472872f11b6 0x2e725dccbb90d89))))))) (q (q (q (q (q (q (w 0x72434786750b02 0x2f2607b8306973b 0x1e025e5cb8d11d1 0x23a23c0c51d0c4a) (w 0x29f45c287810f12 0x229446c872f11b6 0x17dc32d88e311c2 0x14744728b9d0126)) (q (w 0x1e265e588e48f03 0x26f64c589bd1369 0x130c19180dd0231 0x1f643f687870d56) (w 0x1dac3b881ad101a 0x2b7c21f843516ba 0x29f41d889bd11d2 0x142c1f3872f11b6))) (q (q (w 0x24c471878111ba 0x19fc4728b9d11da 0x4660e484b10966 0x13843b5c3391441) (w 0xe7423481e3108e 0x1e062bc81ad0aea 0x1ec444837b1361 0x1d0c3b8843b0f0f)) (q (w 0x202c409880d0fb2 0x118c41186c5035a 0x1cbc46d83b10f02 0x237c2ba8579087e) (w 0x23945ce88ed0232 0x4660e484b10cfe 0x4640e4c72f1601 0x10d43ac87d68233)))) (q (q (q (w 0x1f6421f873f0ee2 0x205c4098adf0e9e 0x238c1d886c5171e 0x2d7a39fc8e511da) (w 0x1cfa3a7c13b0286 0x160433c8b9d0126 0x46646d81190cea 0x46239fcbb906ad)) (q (w 0x100208cc1c90e5e 0x726309861100c2 0x1f5e472875111d1 0x26f655683391721) (w 0x10fc22687b50aed 0x1eec4e0856e8f6b 0x2c7c28047bb8a3a 0xec421a49c18d8a))) (q (q (w 0x2c7e1d8898a955b 0x441348bc51735 0x100428780c706ce 0xe74258868f00c2) (w 0x2c625aec67d0cea 0x208c4448a5d00f6 0xd9c23181a511ae 0x143c2ba85790266)) (q (w 0x2d7415b80610802 0x238c453839d0962 0x15d25aec6750cfa 0x2e1620c8b5f882e) (w 0x18444718b5d0746 0x24c08c8a490b16 0xd9c1ad88d696bb 0xadc1298b0f0266))))) (q (q (q (q (w 0x29f42e386a686cf 0xd9a5c8c8ed16c6 0x2e443f887f30e76 0x2c3c0638011178a) (w 0x1a3c33e867f114e 0xe7403084010cea 0x1ff4360436791be 0x14743ac8737101a)) (q (w 0x18441b38a488e6f 0x2d7408c80930b16 0xfdc39b88dc86cf 0x2d7446f83670746) (w 0x184433a867f11c6 0x464524858b0cfa 0x177432741198126 0x1cde50186c486cf))) (q (q (w 0x10ea39dc07b0339 0x1f642688771074a 0x1b1453a881301ba 0x6723b8c07b0eb3) (w 0x7223f8c07b14ae 0x1ec41148138ce6 0x10fc231843b114f 0x46404988129407)) (q (w 0x6b44d888ec9027 0x22242bc86af06f6 0x171c1e9879314af 0x1e143db84bf0b56) (w 0x204440687f30e86 0x23641d886c51016 0x1e1647288e1114a 0x1e4e280874f10d1)))) (q (q (q (w 0x2c1c46d846b0f09 0xe8c25584ad0936 0x19dc46e858111c6 0x238c1d184ad1026) (w 0x7dc2c647858232 0xb6e0fa82da8b1b 0x1a5a114c1f10451 0x168c34c46978b46)) (q (w 0x16460fb85908d33 0x9aa134c1f304d1 0x7c4116426b83e6 0xb760fa82dc845b) (w 0xb5a16cc1f505b1 0x168c4f242d783ea 0x1a6e2d1869a8f6f 0x17c22f7c59f0bdd))) (q (q (w 0x167c2fa45f18b3e 0x18e62d086388beb 0x18d2319c5a10c65 0x167c2f946358b42) (w 0x202e0fa89ea8be7 0x96a406c4b115dd 0x165c2eb425b83d6 0xede1c583b68baf)) (q (w 0x17621fac38d07e9 0x165c2ed45d98b2e 0x1a362cd868c8bb7 0xb12164c1ed0591) (w 0x7a410c42c583da 0x18a62cc86288433 0x11ea23fc38f08fd 0xe3c23e447b871e)))))) (q (q (q (q (q (w 0x9660f5825888fb 0x161a10dc1e90435 0x7bc2c2458783de 0x16260f785888b0b) (w 0x267a408c10114dd 0x15345a748138ab2 0xb1e0f682c6933f 0x2cb24f2c8d11479)) (q (w 0x7dc53d49eb8a7e 0x28de2a78a36947b 0x2d22537c38d1649 0x15345b74a7b8abe) (w 0x2c961c78b3895df 0x1fc2596c553168d 0x154c3dd47f18abe 0x2ce62a98b708f77))) (q (q (w 0x2daa52dca5d14b5 0x1b440014b478012 0x1b4e36980028da3 0xa365c6cb0005) (w 0x1b3c00146cd8d9a 0x1b3e38181fa8007 0x7ea381c70503f5 0x1c240fd47058e0e)) (q (w 0x7ee38581fa8e0f 0xe52120c7170481 0x1d5c1ca47098ea6 0xf5e3af83d6872b) (w 0x1bca362c8170d89 0x1fcc12046f39002 0xf5e3f983d68483 0x1bd2372c7d90dc9)))) (q (q (q (w 0x1fe43d746f58f56 0x1c3e3fc870e8e17 0x1d8a38bc7f90e31 0x1fec36547198ff6) (w 0x1c0e3fd87028d97 0x1b32384c7fb0e11 0x1fac38246cd8fd6 0x1d4e3f587548e0b)) (q (w 0xa389c7d10e25 0x1f4438340038fa2 0xe563e883948e0f 0x1d9a377c7a10ddd) (w 0x1e8436847558f42 0x1d5e3d08b408da3 0x1caa38fc7410e3d 0x1d04369472b8e82))) (q (q (w 0x7c60f880108da7 0x42100c2010021 0x7cc00841f783ee 0x7d60fa801083e7) (w 0x420ffc1ff0021 0x230c0084741910e 0x1d8e46780108ebf 0x423b3c8cb0021)) (q (w 0x234c00847a190ce 0x1ebe46380108f57 0x83a008c8210021 0x3410740098012) (w 0x3e007820e801b 0x1612107c3910b0d 0xe442c445858722 0x83e2ca820e8b0f))))) (q (q (q (q (w 0x161a2c2c5950b09 0x16742c845878b2a 0x16462d1880c8b13 0x28f2337c55d0cdd) (w 0x6fc53d47d180ba 0x1f662ae8b76837f 0x1e123f5c5a1168d 0x4641d18483090e)) (q (w 0x2efc3eb478591c6 0x16ac2e386af11da 0x19dc2c08a1915aa 0x23943c2809311c6) (w 0x19b45c286108faf 0x1e1404987d70fe7 0x135c3ab47d78232 0xec43eb47f989be))) (q (q (w 0x2c1c46d84950196 0x1e141ce88e50232 0x1fee5288b7a8faf 0x21a4400c74f1381) (w 0x295a406c5170a82 0x17bc3b886c50e9a 0x115c0d6882315ce 0x15d42bc843f08b2)) (q (w 0x1e4a2f7c8e3101a 0x17ba3c9c5170a82 0x17be08c878508d6 0x4643c280930fe5) (w 0x23743eb85570bde 0x13140cb843c8bdf 0x29445148a010a0a 0x1f5e5bd8a19167a)))) (q (q (q (w 0x1fce5bd873906b1 0x94c099836511ae 0xfdc30b85370a22 0x24c2f7848b1602) (w 0x10022f7c7850232 0x1e1603083a3090e 0x1e1240bc22705ad 0x238c08c8a49170a)) (q (w 0x17bc049858b0c22 0x1e161f68aac8bdf 0x1912410cb3d1402 0x239c2e488678c3e) (w 0x29443b648878bde 0x231e21f87849187 0x202a465c14306ad 0x163433a48cf8622))) (q (q (w 0x280446348d38bde 0x236c58388c7967a 0x1cbc2ba88e511ba 0x238c1d188d30962) (w 0x239a51ec5ef11ce 0x120c46d85ef118e 0x15d447288e30746 0x120c58384ab11ba)) (q (w 0x231e47183a3147a 0x231c24385351655 0x231e2f788e30746 0x28f6006800903e9) (w 0x10fc22b888711d1 0x295e2ab88dc910f 0x1e6444387930ae9 0x155c59e89d714f2))))))))) (q (q (q (q (q (q (q (q (w 0xfb4282479388d6 0x23743c988c6910f 0x21a23c9c8d311ca 0xce41c24a7b8286) (w 0x1e4e3c988ec955b 0x145c590c3ed1641 0x11ac2ab84570aea 0x239c46388e315ce)) (q (w 0x32c33b4b418bde 0x2d044694b47892a 0x19523c9c8dd0f26 0xce41c448d3884a) (w 0x26ec3978b069683 0x19fc28b86c10ffa 0x208446d47938f26 0x15d421f872f0aae))) (q (q (w 0x239c46e88e50f26 0x26ec3a147938bde 0x11ac40688dc9043 0x2c1e3a68386901b) (w 0x203646e85571019 0x2d264c48b3f0c91 0x2d3e1c386db0c91 0x23a430f85571691)) (q (w 0x15d421f845908ae 0x239c46e88c7101a 0x23523c9c7930bde 0x1ca2406c88906f6) (w 0x2d7c28547298da2 0x28bc2604b498a6e 0x4e41ab4a2f8d56 0x6943f8888896bb)))) (q (q (q (w 0x208c28881330762 0x6b421f8459082e 0x14dc4728afb0aea 0x1e4c5a4848b11b6) (w 0x1ec0cf4793918e 0x231e39983068fe3 0x19f2586c4ab1619 0x6725a4c677095a)) (q (w 0x140a52ac43d14aa 0xfb44eb87990e9e 0x155c47388dd0a2e 0x14d429f88dd10d2) (w 0x2dbe0a7825896d7 0x2c9438e86c70a0a 0x18840248757147e 0x181c1d983a70c46))) (q (q (w 0x1e6421a84390c02 0x2cf44eb8a010f96 0x160445288d911c2 0xad408a4b7187da) (w 0x13345e2811d0636 0x236a08ec0bd0af2 0x12d421f811d16e2 0x47633c849b0aea)) (q (w 0x118c21c87871045 0x2cf43c087431402 0x6b42ba843f1376 0x2dd447447818af2) (w 0x222452d8b3500f6 0x10d43b682b50f92 0x132426683a501ba 0x10fc0d6878111b6))))) (q (q (q (q (w 0x1a3c2ba857911da 0x23741f6811d0cfe 0xe8c5b588e71656 0x4762c085ef11c6) (w 0x193c32b82831531 0x2cd43e58b3c8edb 0x10d23c3c8e711d2 0x236c26483a50e6e)) (q (w 0x2cac46e83ed0f02 0x10fc34788ed0cfe 0x47433a8b6b0aea 0x17bc47388e30746) (w 0x1c745b786c6823b 0x9c42098757147e 0x141402483b3074e 0x10d4300860709fe))) (q (q (w 0x28043e587990872 0x23644708b3d13ae 0x291a39bc3ed114a 0x11c368813f028e) (w 0x10d428287b10766 0x28043cc820f0872 0x236459e89d70e6e 0x239c32d83ed114a)) (q (w 0x10fc46d849b0b4a 0x23745b585790aea 0x47423584870906 0x17bc3c988e30746) (w 0x120c59588dc823b 0x2dac08e8b010aae 0x47647183a30bde 0x1b4a09fc9890c91)))) (q (q (q (w 0x1cde0cf80f501de 0x140a3c0c989070d 0x148c0a186c302c6 0x296e347835c948f) (w 0x10fc23188a70871 0x2dae2918b44914f 0x19223edc46b0fb5 0x20142268b6f94f2)) (q (w 0x76c36188231312 0x75c5d5880595f6 0x1e445a24b7195f6 0x145c30f88051112) (w 0x1e6a3c8c54110d2 0xa543a78503160e 0x21a43c888e90caa 0x145c2128541083e))) (q (q (w 0x1e4657d81ad07da 0x29343e9829f0c91 0x2dc4444807b0872 0x115c41188e90c3e) (w 0x1e442ba843f08b2 0x17bc473811d07da 0x201650483868f23 0x15ea583cb3b10d1)) (q (w 0x11345a7457b83c2 0x6b40ed88231312 0x2d3e36486be968b 0x27625b8c8210711) (w 0x1c040cd49d988d6 0xe244d386ac96eb 0x195432782950b8e 0x2dde369877e934f)))))) (q (q (q (q (q (w 0x34007800914c9 0x2e6e23586789723 0x2e762e382110b85 0x283a5d5c44d0c91) (w 0x187c5d24bb984aa 0x2f2e47388e9177f 0x20125e6c5dd0c6d 0x193c32b861d052a)) (q (w 0x1f4c5694bcf8bba 0x239c4c48bd19376 0x116422b88e90bde 0x29922f7c11d087e) (w 0x15d25e9c4d3077e 0x4743c888dd0a6e 0x57444445ef8bde 0xe140e281b910d2))) (q (q (w 0x11ac28747918672 0x235a5ebc13317ab 0x105c2854bd986e6 0x14dc2ba848b17b7) (w 0x4441df84d297bb 0xfe452e816914ca 0x2c042458adb0a16 0x4742f78a570a6e)) (q (w 0x121c595411d8f26 0x17be239880089a7 0x1e4e03c83b50875 0x10d2400c47914dd) (w 0x2e043604bdf874a 0x2f8e30e86bc97c3 0x2f820b1c1630a01 0x23b43408be58a2e)))) (q (q (q (w 0x2fa608e88eb17cf 0x2fa2517c0eb145d 0x238c1d1853514ae 0x187c1f68b2e97d3) (w 0x21a428b85ee97d7 0x2dec33086d68bdf 0xc5446a8bc117ca 0x236c26680dd0e9e)) (q (w 0xc8c43485170bde 0x14fc25884ab0d66 0x238c1d1853511ba 0x295c5f4811d11d6) (w 0xc5647183a30a6a 0x19522f7c8210709 0xa5436186d78c3a 0x1d3e5bd899b1472))) (q (q (w 0x58e0a181630d81 0x14025f4ca010879 0x2fb636088cb0cc2 0x2dec3fe873914a2) (w 0xe125f7c1431376 0x137c25f4bf1932a 0x3bc07a843314de 0x2e8c36e8b75033a)) (q (w 0x2dec528850513ae 0x2fd630e861097e7 0x26ec19c87430709 0x11a40f18bf7908e) (w 0xc542bc81ad0aea 0x148c50586c097f3 0x66c4444bfb8d02 0x2fe65fc88ec97fb))))) (q (q (q (q (w 0x18e25efcbdf0991 0x300630d8bff84fa 0x78c3a68aad108d 0x2fec36089891012) (w 0x2ab60d686810a46 0x1342601c3150af1 0xcc45174c0581ba 0x301e1d38a6e945f)) (q (w 0x1d5c3e14c098766 0x39c0db8b649817 0x1a045104b6589c2 0x2fca607c339181b) (w 0x77c44488690276 0x13844238bf383b2 0x30460d688a511c2 0x6b445288e117e5))) (q (q (w 0x2fcc607884697e7 0x2fce0d684731822 0x21a403d813b0dfd 0x6b40ec81df1112) (w 0x18a43ab87ce8dff 0x118c37f88228f9f 0x148c54746ff8aea 0x22240eb8869070a)) (q (w 0xce40d686810ee2 0x208c37f8847087e 0x2fcc46d857508c6 0xc5447183a30936) (w 0x235237fc11d11d6 0x300a5f9c37301ca 0x1bfe4768bf90dfe 0x29923c8c8210f21)))) (q (q (q (w 0x30462668bc50182 0x304e285850f00be 0x1ec5b24c158902 0x1c06380873a96cb) (w 0x305e0d681d91112 0x303e42384e1181d 0x305e0d68133182e 0x229e4eb8a07114d)) (q (w 0xf9c60781d91112 0x4744758c170a22 0x118c4118579035a 0x236a607c3150aea) (w 0xe8c5fc8c0f182a 0x2374476831511c6 0x6bc5ba46ff8dfe 0x1e442874bf981ce))) (q (q (w 0x303e55688688f23 0x2c0652b8c151601 0xc5447183a30dfe 0x58e29181628dff) (w 0x305e3138625141d 0x30660b5816914c9 0x12f453781470341 0x281c50183b3074e)) (q (w 0x1b144eb88a713a6 0x208c03d88a511c2 0x3bc6034a0388c6 0x29d451484bf0042) (w 0x238450c88a71406 0x118c411807b114a 0x2dd45f988d69407 0x2fbe09d852317de))))))) (q (q (q (q (q (q (w 0x211a5f9c6df1195 0x78c434888917de 0x6b423489eb03b6 0x15d408e88eb1806) (w 0x2fbe47183a3062a 0x126c46d84731405 0x4744758c03035a 0xc542ba88dd17de)) (q (w 0x1ec3ac88e30746 0x10fc60181ad1112 0x23745f784631046 0x232a3acc3150aea) (w 0xe1415f8743138e 0x21a446b88d51612 0x75c0ec837706f6 0x4744758759035a))) (q (q (w 0x2c223acc8dd1806 0x1d0c1c2813917b2 0x26ec444884717f2 0x27ac0ed81e310d2) (w 0x15d460181ad08d2 0x232e47183a3062a 0x1cec1f381330a21 0x274c2318823114e)) (q (w 0xdec20a48a78d8a 0x1d0c453888903b2 0x300c46581ad1376 0x1d6460a88db0aea) (w 0x105647183a3062a 0x11ac3acc3e70a15 0x28a450384c5086a 0x1332453ca1913ae)))) (q (q (q (w 0x19fc35948cb88d6 0x1332501c32313d7 0x19fc5c34317862e 0x148c0a18bec97b3) (w 0x2fbe36d864a97db 0x2c041d14bf98712 0x2fbc1c34b0191c6 0xc54580841497df)) (q (w 0x4ec2918500862b 0x2c0657d8314882b 0x19545fdc29517f5 0x21a455688e9035a) (w 0xc542128541083e 0x2ab608e88eb11ba 0x77c4c48b41108d 0x1d346078b41835a))) (q (q (w 0x116422b88e90d8a 0x47447588ed062a 0x208c5b288469807 0x15d25b2c1e103be) (w 0x2c044768aad1806 0x7845a04aad91ba 0x2d062e3864e9603 0x11ac2644c038d4e)) (q (w 0x303e27f8c07874a 0x10d25c8c8e31721 0x2b1c23e4c0f981e 0x13fc216856a9837) (w 0x28a452889fb097e 0x307650c8b7b13ae 0x2a721dbc01d076d 0x8f42eb4c1f80fe))))) (q (q (q (q (w 0x26fc611c6a71843 0x235c15f88d4984b 0x11cc60e4c2786f6 0x30ae08384cc9853) (w 0x2222616c5810cd5 0x10e42b78c2b0326 0x281c4fd846b0a06 0x2dec4eb8b2114a2)) (q (w 0x11ac27f4c2f87da 0x18441f384fe9863 0x4642c5846b1867 0x30de4718adf186b) (w 0xeda61cc2ad1721 0x1c2421c84350eba 0x211a1dbc4e90ac6 0x73c1c2475d839e))) (q (q (w 0x23ac3408b829877 0x1aa261ec61d0126 0x30fe2ea864b0472 0xc1a620c68117c1) (w 0x7ec05780b5064e 0xed4118821914de 0x192c5c785ad0c4e 0x1ec42e485870c8a)) (q (w 0x1c243ab88e50e22 0x138c1f48c350a02 0x2b545288a7909d2 0x2cf45678b230e66) (w 0x11243628a1916f6 0x23ac08c846b187a 0x229428e88e91882 0x23b447388e111b2)))) (q (q (q (w 0x310e30f86bc987b 0x3116476851d1881 0x134426480c50931 0x2d42624c3b9188f) (w 0x31044764c4b9472 0x18a63e68628989b 0xee43e6c5df0b75 0x31261cc8c48989f)) (q (w 0x162c628c3b90b75 0x19142e385c911ca 0x2cf46178a7911ce 0x42c2684c538892) (w 0x315e1dc84d098ab 0x7ec34583270d51 0x16b432582310432 0x23945c785c9076a))) (q (q (w 0x269456a88a511c2 0x23a459e8a791432 0x2e3c2c581c8971f 0x1d5c38887b10b0e) (w 0x187431386250e12 0x239c61e839718a6 0x13d446c88e1185e 0x23ac53e84e309d2)) (q (w 0x23b42768847188a 0x7225c7c8e90892 0x1df423e4c3d872e 0x140c1ca8889028e) (w 0x11ac52884411856 0xfb45908b7b185e 0x313a617c8d911c2 0xf643274c538b16)))))) (q (q (q (q (q (w 0x116c4e74c5987b6 0x46461b84830746 0xf7c32849cf91c6 0x41c2684c378caa) (w 0x31640e0888918b7 0xa541c349cf939e 0x15bc21f8c5d8caa 0x1d3452889fb139e)) (q (w 0x23ac3628b7b13ae 0x13b44238c2f11ce 0x1dcc27484db09c6 0x23b46228a7d171e) (w 0x30be14a8388971f 0x30d262fc3bf13b9 0x30d627a858b187a 0x1b0a630cb8f159d))) (q (q (w 0xdec5844c639472 0x171c44486ad139e 0x10fc476864f0382 0x269452889fb0ad6) (w 0x28645bd89d7163a 0x3184474877311d6 0x300a4e7cc45171e 0x11142208c1b0942)) (q (w 0x140c2b580b7087e 0x275c4d28a5113f6 0xfb45908a1916f6 0x12dc3b989cf11ce) (w 0x311447688d911c2 0x273e63088e9171e 0x10f2601c58b0fe9 0x29bc3638503008e)))) (q (q (q (w 0x161c26185b1003e 0x11043ab8a3f0f62 0x294450389fb0ad6 0x2dec4eb8a2915aa) (w 0x307423684751432 0x300c4728c618762 0x17dc0498399078e 0x229446c88e111c6)) (q (w 0x30742358c4511d6 0x31965c789cf11b6 0xecc26180190879 0x11142208b2518cf) (w 0x140c302856b009a 0x29443e48a0713f6 0x28645bd89d71452 0x187463288e707da))) (q (q (w 0x236c60e88a511c2 0x2392632cb8f139e 0xf1c0e48c610b16 0x23842fb8119072e) (w 0x23ac27a88a511b2 0x83a630cc1d08d6 0x13421e86070762 0x1ec463386c7008e)) (q (w 0x11142208757147e 0x281c4fd85030ad6 0x275c5148a510f92 0x239c1f68a1916f6) (w 0x11d42368c6518c2 0x23844e788db183a 0x2e3c62288a511b2 0x2e3e2c58610939f))))) (q (q (q (q (w 0x8624e7c51d139d 0x1ab411a80150602 0x173c1eb843b0b5e 0x23843898395088a) (w 0x564d28ad511b2 0x11fc11ac6810d7d 0x187429480150efa 0x275c5038b7b1472)) (q (w 0x12fc26180b3093e 0xc061d88a191452 0xf5e20684090869 0x208c02580790da5) (w 0x10fc230843b086a 0x1c4e45288d90c9e 0x1694471843f15bd 0x12c00c86d2983b))) (q (q (w 0x3072622c43b086a 0x12fc0598c450e26 0x236c1d88a7d0986 0x173c3ad88d9114a) (w 0x11fc34086a70b8e 0xc041eb80150efa 0x12fc261849f0166 0x275c51489a5140e)) (q (w 0x236447083b11432 0x29f446d89cf11da 0xc061d285ba802b 0x1db460189d9135d) (w 0x1c4e1cb83990bbe 0x12fc26180b308fd 0x239c300842d13b3 0x23ac10787130126)))) (q (q (q (w 0x10fc30e88e511c6 0x1a046118b1a8e27 0x1f043d8877b0e26 0x14943848757147e) (w 0x236447084450882 0x29f446d89cf11da 0x269451480150c76 0x1c4e5bd87c91432)) (q (w 0x203607880ef1019 0x654444815d0355 0x11fc622877e983b 0x308e25f84c30166) (w 0x162c47387590c01 0x28644d2846b1666 0x23ac46e8b7b0f92 0x177c4d74759874a))) (q (q (w 0xfc43004b338126 0x20343698b3311ce 0x1ec410787590982 0xe9c1d987570eb6) (w 0x23844758c23074a 0x28a447288a511b2 0x281c5bd87c91432 0x149411a861d13ae)) (q (w 0x273c47687130a52 0x5453e88db0a2e 0x1c4e30e8b7b1472 0x10b4599860111cd) (w 0x1dec10789d9074a 0x11143ab8a3f0f62 0x187447288d911c2 0xe9c6114c6191d6)))))))) (q (q (q (q (q (q (q (w 0x159c62e4c65888a 0x3176362874d087e 0x309650c89a51849 0x3740d680711839) (w 0x31a60ae8510983b 0x239c1f8880d0da5 0x307421c83e7171e 0x309435d87590982)) (q (w 0x21a41d98c5d0ae2 0x1dec296820f13b2 0x1d6c51f87c10f62 0x145c47087090eae) (w 0x23ac4fd88e50c76 0x275c5038c6511ba 0x23644528a191452 0x1f0461247598a52))) (q (q (w 0x307421d480d8e12 0x11141d385710986 0x14a43408869101a 0x236447087590a5a) (w 0x236c4e788dd11da 0x28a400a863b14fa 0x275c4fd8a071432 0x144200ac5250e26)) (q (w 0x2762389c16507fa 0xf1c1ca4759958e 0x2764235877d0232 0x23ac46c88e1097e) (w 0xe8c2438118984b 0x5742874c5d91c6 0x1a9c61086aa98cb 0x31ae0628a649843)))) (q (q (q (w 0x184c13b837704d1 0x11ac1fe86650b02 0x22240ae850f0a22 0x194421f85710382) (w 0x189c35f4c6d8c9e 0x161433382e103f6 0x1a9c2e987570f62 0x1f8c3408b1b187e)) (q (w 0x2dec51c8a19134a 0x1a9a61fcb3d14f2 0x26ba637c6450d76 0x30fc4758c25074a) (w 0x229446c88e10bee 0x31c64728a191452 0x7ea639c3811635 0x83c301826f13ce))) (q (q (w 0x239c30f864918e6 0x1f2445288e118e2 0x2cf453c8b7b1472 0x1d5c2e487b111d2) (w 0x31bc2e385d50ba6 0x236447085290a4a 0x2cf453c8a19134a 0x11244eb89fb0ae2)) (q (w 0x236c53e801511d2 0x19d200ac9cf11da 0x16042dd4c6f88d6 0x2e423d4c758cca) (w 0x46263bc6670cca 0x304263cc48b18a6 0x31ee285850f07fa 0x31f631583f70c21))))) (q (q (q (q (w 0x29941df8ad90b85 0x142c28783fd02c2 0x2b643158a9295b3 0x2992549c8e318da) (w 0x142c288848d02ca 0x16242dd83bf15b3 0xf3421a83e71526 0x1a9c1e384450b8e)) (q (w 0x238432d8681101a 0x28644d287e311b2 0x18ec4eb89fb140e 0xfe46084a938b4a) (w 0x31e4595850b0a1e 0x23b454988eb0916 0x273c46e80150a2e 0x14b443485250a52))) (q (q (w 0x1afc13983869527 0x23842b3833503f6 0x12c1fa4c6d914a 0x160c025c43b086a) (w 0x1dec6368c770b4e 0x1d4c3ab8a3f0eca 0x1a0435385d10b9e 0x1d3446c88e11636)) (q (w 0x28644d287e30d8a 0x275c5038b7b1472 0x2822d3c5250a52 0x122c60945d1883a) (w 0x2032636c5171827 0x238422284490b4e 0x1a04292852911b2 0x2a4c2d388e4901b)))) (q (q (q (w 0x31b447584b711da 0x169e4e788dd002a 0x30fc30f8c730c91 0x15c42d388e9136a) (w 0x31b44758681101a 0x236447085290a4a 0x273c46e88ed114a 0x28644d28015096e)) (q (w 0x2cf453c89d713f6 0x44408481ba8b4f 0x317c56c41bb8dc2 0x238447283b707ce) (w 0x211c27184b711b2 0x29921dbc51709da 0xff463d89dd091a 0x1b840848ad88dc3))) (q (q (w 0x239c02583a509a2 0x1d942b183b70b06 0x138c46c88e10ea6 0x145c276884709d2) (w 0x14b4434852911ba 0x275c3f18a0718ee 0x1a0451f877b1432 0x12dc46c88e10a52)) (q (w 0x2ff21dbc4e309d2 0x1802406c0dd020e 0x52549c4130812 0x23b42d389cf076e) (w 0x145c00a8c1311d6 0x313400ac9cf11ba 0x1d603a86d2876f 0x31722d3c6d50f89)))))) (q (q (q (q (q (w 0x177c5c78bfd87ee 0x3092599c9af1666 0x2ccc36083a50d12 0x23ac46d88dd11da) (w 0x1ab2599c8e911ca 0x7ec32785c7066e 0x276421686010c46 0x28fc3d8877b041e)) (q (w 0x1a2c3448c610eae 0x238459988e717c2 0x273c47688a511b2 0xedc56788e911b6) (w 0x1f2450c89a51452 0x111421f8b7b1472 0x275c4fd856b0882 0x1a243ac4b33802a))) (q (q (w 0x238459983b117c2 0x236c4e788ed11b2 0x111450c8a29076e 0x275c4fd856b0882) (w 0x6ec5e943b7802a 0x142c28783f9018e 0x16cc2644b339656 0x31e4599863717a7)) (q (w 0x152a599c48b11c6 0x31ec61fcad102ca 0xe6426681bb07fa 0x2ccc2c68119072e) (w 0x23ac24586750cf2 0x15845f0867f0d02 0x27ec2b5843f163a 0xee42644b3393ae)))) (q (q (q (w 0x2b3c59988e8989b 0x23741db801511da 0x27d42b643b7939e 0x2acc3d64b338d82) (w 0x300c1cc81189567 0x313408c4c6d91c6 0x14ec09a886898e7 0x2b6c03f83a30d8e)) (q (w 0x4cc21e80430a1e 0x20341d28a651112 0x13342648bc51856 0x229446c88e3173e) (w 0x23aa406c4ed108e 0x2b1c63b4c799882 0xe5c1cc8c3e958f 0x30fe245811907fa))) (q (q (w 0x15bc0cf842f1019 0x30ac44484cd01ba 0x28fc0e084ed108e 0x236447086bd0c42) (w 0x30ac44484e309d2 0x1b144e984ed108e 0x27ec5038b7b1472 0x203626483b913ae)) (q (w 0x1a8c33c82b71781 0x2c343fa4c7f8cfe 0x239c63f880d0b1a 0x42c53288d5187e) (w 0x2e7c2668bc501ba 0x238c63c848b1826 0x237453e80150ac2 0xedc2768847139e))))) (q (q (q (q (w 0x1a04621401591da 0x20360b28ad0876f 0x18e24e7c03b04a1 0x186c049827d072e) (w 0x6aa53ec58b171e 0x208c081815d010a 0x72c0e8884710d2 0x2e7e44481ad039e)) (q (w 0x310e2e283db0b79 0x2a725a0cb410b55 0x10640e44c7980fa 0x134263fc58b171e) (w 0x1cc40cd4c81877e 0x320e3a183888e63 0x3216084810114c9 0x321e28880c9092d))) (q (q (w 0xe7429b83f71742 0x322e57a85749913 0x323e1cc8c8d91c6 0x31c422f8625027d) (w 0x1e4442387b50aea 0x26d459e8a7909ea 0x269434086a70b8e 0x1bfc64788e91432)) (q (w 0x23b400a88df11b6 0x1a9c2e38c7508de 0x26943f186810f12 0x236c37f8c8f1432) (w 0x4fe476801511be 0x1ec43fc86250d7d 0xec425c86650b0a 0x138442387b5086a)))) (q (q (q (w 0x1e4634088d911c2 0x1e4409f83d90ae9 0x275c3f18a39140e 0x323c4748a1916f6) (w 0x23b446d850b07ce 0x5446f86ff0bee 0x5464688de827f 0x171c63a47b58732)) (q (w 0x1e2425f86a7074a 0x269451c8a070f22 0x2dec4eb8a290fc6 0xf9c3da88e91432) (w 0x11ac24b80c90a22 0x1bfc1cc8be7027e 0x236c00a88df1912 0x17dc47688eb0d02))) (q (q (w 0x5455688de827f 0x75c5b28888892f 0x236c46e84730af2 0x21a4476801511be) (w 0x2374239868102c6 0x4fc5f288ed11b6 0x4fe47688eb0d02 0x58e00a8a5311bd)) (q (w 0x237c0b187b50dfd 0x187c35f4163802a 0x23ac340816311d2 0x239c5bd8a3911da) (w 0x1bfe28b86c082c7 0x23b4475868102c6 0x235c09f8b7b1472 0x237c647811c827f))))))) (q (q (q (q (w 0x2d845644163802a 0x6b41c283870672 0x1e2600a88df11da 0x1e4614e83370705) (w 0x1b143a687890af1 0x58e00a88df02c6 0xa542be81ad070d 0x28e4361861d186e)) (q (w 0x2bd43628b7b0e9a 0x145c08e839911c6 0x5446f813f02c6 0x1a243c88c168f13) (w 0x2ab636186c10d16 0x1b145bd874d1472 0x145c3c488e916cb 0x229446c88e102c6))) (q (q (w 0x4fc08e83c711da 0x30c209fc01511be 0x29f4636816387ce 0x100400584948f13) (w 0x30c628b857897cf 0x237c18a8c89092d 0x294c18a4497802a 0x23742398b2094a7)) (q (w 0x239c52985170a6e 0x5446f8315092e 0x26c224bc8eb11b6 0x1ed2529c1ad06e6) (w 0x23b4475868117ca 0x3d45374497892e 0x15f40d689b08f6b 0x26c61b986c50e9a)))) (q (q (q (w 0x23b2638c6a30d81 0x47422e813f1362 0x125e00a88df092e 0x131427f81470f69) (w 0x294c2bc49b18a02 0x28e4362874d0dfe 0x237c475868116f6 0x4fe476813f002a)) (q (w 0x6b42ba845f0f01 0x23a4362874d0af2 0x237c09f811d092e 0x151c43446ff802a) (w 0x542be88de8a8f 0x21a40e3878094a7 0x294c22f87819046 0x125c47486c50e9a))) (w 0x1bfc29c813f023a 0x529c01511be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,136351119581278),(37,827043686533885362014318592070),(58,123615100178945846850740230),(73,1094505017351143598),(140,1094503916161794222),(142,133605763907758),(159,1117025762857566302),(175,707150362641645626),(177,12766097270135124099163),(179,75264524642111066539131080),(185,981886983952629915),(186,14362591327),(221,7932883661052659376161),(223,436897544447148049),(228,1062978719844090060),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(263,194621209362531),(268,1324087979945549830),(269,1324114368224616454),(276,819750800968704134),(277,1035923583082487942),(278,1035927981128999046),(282,208915330392172),(288,127243279689435022388150280),(300,1342104577746755594),(301,1342130966025822218),(308,837765199746654346),(309,1053944578930204810),(345,131953275027600),(346,123709823377559),(354,11289668611578937106450),(355,282280554095039643588122443794),(356,11289920815357093109778),(363,837769598330101906),(364,1089973376620331187),(365,1089973376486105234),(366,1089973376620322962),(384,127558852821063),(394,123708749971630),(395,968389381022212263),(421,136351858475181),(422,136351858475160),(423,120410080493651),(430,136905574195431),(435,1121528814205984976),(458,14794739153262386675778),(475,14020070494803673833564),(491,1504253958830006342),(506,12175328519691929477130),(522,12765570287405264789533),(573,12470404365078758055954),(574,12470512451469814947858),(575,12470512453668838203410),(587,1117025213101752414),(617,8966171583096624423116),(674,123160135155868),(675,1441247548740149273),(701,1013430876397346961),(706,194620672491619),(707,194621209395299),(708,16242262243),(710,15705358563),(711,16242229475),(712,136355885326525),(723,13318999609771288756258),(735,1044962122311188519),(744,62871706699349633019265160),(747,13282160193960348811304),(748,13282196222757367775272),(749,13282196226605859799080),(759,6308692000),(760,1080992019110232232),(761,1117020816129196200),(762,1117024664621220008),(788,14610325769466728251436),(793,131957302051020),(794,131957302050988),(795,8892384613399460028624),(796,131957301805228),(823,10551929453568162258970),(838,13724918087124272185396),(843,136355885498580),(844,134706416484532),(845,136355885252788),(850,111225640025567413313937456),(866,3539038),(867,14351864145614343323654),(868,3121521),(869,14499438098204019736582),(870,14647012050793696149510),(871,14315123789751604543522),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(875,132505111232621),(876,3449143),(877,3023169),(878,3514655),(879,3547451),(880,581898317464849823625584689305),(882,3481873),(887,3318043),(889,3416349),(890,3514653),(891,3383583),(893,232749654376493142173167042574),(895,1117013668229660766),(896,423355959239458833),(897,14499591230488700059682),(898,14647165183078376472610),(899,14794739135668052885538),(900,14499591248083033849922),(901,3187043),(902,990912324880752787),(903,3186983),(905,1058466873409249419),(907,3186987),(908,3219787),(911,3350827),(914,1396182408629731366),(916,11326598117525976858630),(917,3350835),(918,3383607),(919,126458267320520),(920,240188780772685932243049463830),(921,3547447),(923,67962582286409492337299852447543574538),(924,3416379),(925,10551960966121102983185),(927,51681006338074),(928,711649014735487006),(934,3547457),(935,1085481865714565152),(936,13208413754460270772294),(937,14647165200672710262850),(938,3318091),(939,14942313105852063088706),(940,3813582614325309221811945441273082303073534018),(941,15052993570294320398402),(942,95667712958497),(943,1035908187906162790),(944,3187019),(945,1089951383434608754),(947,1080944184179867760),(949,544999332492083225),(950,1085496168627699916),(952,7932523334042692870161),(953,15905570908),(957,3187027),(960,1441247548740337777),(962,100949254004975754705297488),(963,8855491093357478527050),(964,57494141456990720430236627448133025883),(968,175929981542441),(969,12322888963682014994439),(972,3514715),(974,2028478672963555933725056765018140),(976,702641815480746012),(980,1058466873409683661),(981,1116972981198831736),(983,1053922586415644778),(986,16617195862012337758510131421869432850),(987,136355885252793),(988,1589837196700745816),(989,436899197002973215),(995,3383659),(996,3416427),(997,3481963),(998,1085494518957547718),(999,2271899778577775247328590166507564),(1000,8929287106547042967691),(1003,28413114460223453268590623),(1004,396364600662482975),(1005,134156726853715),(1007,3121523),(1008,3416435),(1009,3449203),(1013,71637378225854510466957447),(1015,3121529),(1016,10551960966121102950417),(1017,51681006272538),(1018,9150679560628882538706),(1020,122408203798455938494070850),(1021,2842718),(1023,74962256293719262832951494),(1024,2332724719933960997886116241883142),(1026,59379802308640),(1029,837771247731761298),(1030,8966104026352293486731),(1031,136904701657257),(1032,118211795427475),(1033,10551947470165694996502),(1034,2809950),(1035,69822329082286605218234503),(1040,2629726),(1058,684627416971264024),(1075,1657386792460812368),(1091,12765628835850292445210),(1107,66499000176095088490364950),(1109,819735405792378934),(1111,837749804301860922),(1113,963869287847886934),(1115,981864992377716826),(1117,1008886590141939808),(1119,7822338331537795268742),(1121,2842959),(1123,1950089428668399638),(1125,14429634643),(1127,837771247530205330),(1129,1085489020191482032),(1219,133605361377478),(1220,95667176218673),(1221,1504264404458881094),(1222,196819561537603),(1223,196819561537571),(1224,111227595520068409375907920),(1225,3383655),(1226,2629919),(1227,11843233051280771596310),(1228,9150621011627119288416),(1229,6308626464),(1230,19260637216),(1231,1558298803491651610),(1232,238048025903136),(1233,28411823012470417455759374),(1234,3449209),(1235,72846488431799447536992288),(1236,1445722008624889912),(1237,1441214006923886609),(1238,8264979067335235330075),(1239,1094503917638443206),(1240,31608786470838291406244760182510323046045716856863),(1241,1585320401054597151),(1242,13872496542763753201752),(1243,8486484160886587252763),(1244,2892063),(1245,3383390),(1246,968369587530702905),(1247,544999332895195192),(1248,423388948615282714),(1249,2891870),(1250,436900846807679008),(1251,3383611),(1252,3481959),(1253,1914086473058533414),(1254,544992735825428536),(1255,70124486732194071539032209),(1256,8892375605098747134086),(1257,3547423),(1258,9039999100585275711690),(1259,3506270),(1260,6937420966373282454330931436748870),(1261,1058439931279917086),(1262,118210788794503),(1263,86441664500191847218667534),(1264,123154966257695),(1265,1094477525801844870),(1266,614054529363309102598229131288),(1267,208915330334773),(1268,118211527385238),(1269,16711614581),(1270,2629947),(1271,3578934093467349237791),(1272,1044962122311065775),(1273,3468204076233776087054),(1274,3121505),(1275,5940563246797531381790),(1276,7674750867052342616200),(1277,3514721),(1278,2892097),(1279,3579091739247529820192),(1280,3481935),(1281,16711065657),(1282,132506252288160),(1283,3514703),(1284,21542830172),(1285,25568870432),(1286,119861130018911),(1287,2028448957264014187371642338213922),(1288,3383643),(1289,8560329705974331408583),(1290,2842939),(1291,2580767),(1292,3440734),(1293,3579091739248066691104),(1294,14631485535),(1295,1612413468148555846),(1296,544999332492279840),(1297,2066283061725987340310),(1298,1445686270402805782),(1299,172635338530842),(1300,3449175),(1301,2810143),(1302,3383639),(1303,299616551824215101230518034457),(1304,1117010367546572857),(1305,108207347069405839422177310),(1306,9150593984536427307062),(1307,29319698144468883111936022),(1308,3416445),(1309,1117015865104793657),(1310,8412526043962317013138),(1311,14315123807345938333762),(1312,16309330098),(1313,120410952876179),(1314,1062978718233223343),(1315,3984920108318981578781),(1316,1094504467595583658),(1317,12986944727638753280032),(1318,3383631),(1319,2892111),(1320,3416411),(1321,9150571466537754165342),(1322,28412487194336262801801230),(1323,14631157855),(1324,9187528005075795230806),(1325,1121529914053157077),(1326,11678236767),(1327,8929260079443331440723),(1328,13208413754460270542886),(1329,136350046027871),(1330,95667310641286),(1331,8633787858466026315806),(1332,8929278060856559296542),(1333,8634085096041432768608),(1334,16309330130),(1335,247615514018863101733507317766),(1336,132505111175335),(1337,74962293209726508034556072),(1338,423355959239426062),(1339,16711983288),(1340,3481969),(1341,783712103176822811),(1342,8966198612941531070638),(1343,8892371089404626256008),(1344,129206173802669),(1345,15033679967),(1346,3039547),(1347,3383667),(1348,8892384587557446713513),(1349,833263249520951440),(1350,25568935968),(1351,21542895708),(1352,3121515),(1353,1630361895557636173),(1354,3039543),(1355,11678244922),(1356,130307833036972),(1357,265743167696142362),(1358,2028448957264014187361744988487686),(1359,2028404384168011861222355525255174),(1360,1116979576859156510),(1361,132505110683697),(1362,25503375468),(1363,1666398390298755122),(1364,67707926288481080732336224),(1365,136349642858551),(1366,7708107967586952862389626926022690),(1367,118211594076231),(1368,25503309916),(1369,23689887776),(1370,129207784136843),(1371,129207784038539),(1372,13651108582383788974135),(1373,1445686270402904086),(1374,252231819058216982),(1375,1414193508872806426),(1376,1103514963975757970),(1377,238048227246122),(1378,132506722107501),(1379,503637179181652529255754080857739783372866),(1380,131953073455153),(1381,208914793455708),(1382,13208990287230585815110),(1383,508960090515800152),(1384,1094495120404332698),(1385,1657386792460615728),(1386,3449191),(1387,1026944424931451080),(1388,66499000721093871629738118),(1389,120410617782426),(1390,128108205932745),(1391,74962293209726508034818248),(1392,1026942225236984008),(1393,1121529363693338836),(1394,16711065705),(1395,9187577558973267345608),(1396,1914089222441615402),(1397,15369715807),(1398,16616688732438838669006218255830958086),(1399,53332421574688),(1400,136354072559711),(1401,1013428127953846422),(1402,1085492869623087313),(1403,136905439903956),(1404,119858982019126),(1405,15101173920),(1406,15369683039),(1407,117657408626704),(1408,96722367387718359660306545),(1409,131955757547615),(1410,104575551798932479471476767),(1411,8302025720752415318044),(1412,100067236315193),(1413,133605361377430),(1414,133605831188693),(1415,1094498968963555482),(1416,1013430326775750810),(1417,16712106153),(1418,1094498968359362743),(1419,2842911),(1420,28411933701941508876410894),(1421,544998783139381304),(1422,436900847076180000),(1423,12322934004627232448586),(1424,481936843349909586),(1425,53332421525578),(1426,2028466291749516060052333485178886),(1427,1099011915513651410),(1428,157783878352922),(1429,1053963273782313164),(1430,29319698112917294823981078),(1431,3984920108869878431818),(1432,73752592532275843088703636),(1433,4280081525947692154912),(1434,1630365194696540234),(1435,1121528813870252208),(1436,708167898059727413310809956374),(1437,8302025720755368370257),(1438,3473502),(1439,3022942),(1440,108207753249116707321823302),(1441,132505111232617),(1442,8301818548025817964652),(1443,73753441132045579415355603),(1444,133605831123122),(1445,86441664356061815668711446),(1446,68916704768357243251392650),(1447,24764121196),(1448,208915330392156),(1449,11806699912681696460832),(1450,13577312604388663763017),(1451,12987016787982040137760),(1452,12618036868861905264722),(1453,133604756594739),(1454,1414162721943052317),(1455,123709823754443),(1456,1013405584475693080),(1457,1044962122311319752),(1458,299615645351238343489023918114),(1459,1657386792527921249),(1460,61057026490673648194666635),(1461,12765628835850292027421),(1462,12986944728738331959328),(1463,1914091971287842864),(1464,51680804995104),(1465,25503375452),(1466,423355959239458838),(1467,12507189738243388162054),(1468,3468397745861227175958),(1469,3407966),(1470,828750302635261975),(1471,62870636657579072731283472),(1472,3121246),(1473,63778922938460),(1474,15101173963),(1475,4280153591239116816464),(1476,27649802348),(1477,7785513054),(1478,4464634545523806421080),(1479,1094504467595583690),(1480,98967724851368),(1481,15906644173),(1482,62870046267194771252543623),(1483,486442092244434969),(1484,1121530463809020113),(1485,134156727500883),(1486,127006881423399),(1487,8080457604843490779166),(1488,1058469622188753101),(1489,3514711),(1490,7248527452),(1491,508966138500857936),(1492,8966176068551625236614),(1493,1657386792527462417),(1494,16442556510),(1495,7302553858654636807934968194465862),(1496,1099011914909294775),(1497,240188780772685955332860796945),(1498,1121523315976364201),(1499,123709018022033),(1500,145657470096019569166547312004427082432546),(1501,423370803921633306),(1502,1121529913046130869),(1503,62129588387932),(1504,423369154989801494),(1505,4464535452035131523097),(1506,14430126215),(1507,986403780672577675),(1508,11437373169657520209951),(1509,1080992565107081308),(1510,75264524655623515829674192),(1511,9187564043225105399840),(1512,508965588073840688),(1513,1049465722005807314),(1514,120960977158227),(1515,120960976576539),(1516,9039413562256181133392),(1517,990912328639324365),(1518,1094498419207758029),(1519,12323393430612894941258),(1520,7785398364),(1521,208923115028572),(1522,14832009310),(1523,8043744303020015976651),(1524,1914081523645595662),(1525,4169446097501708574802),(1526,940939013525358918276846411805),(1527,508963937866612768),(1528,19260702752),(1529,1950108670390321181),(1530,129207784521837),(1531,783709906167119904),(1532,4169432579003828797472),(1533,6530692400876118867997),(1534,8966176086145422131374),(1535,131957301805227),(1536,8855504637700056121546),(1537,74962366992199753001500882),(1538,14430027799),(1539,14429085767),(1540,247615514129584100224161562642),(1541,13318999627365622546498),(1542,544998782736465952),(1543,856755460423944312410004389962),(1544,968389380283785354),(1545,1094495670428688558),(1546,990912328974901422),(1547,2292182186367447838471540521107490),(1548,986383986577334406),(1549,2312442308819152052944432278290450),(1550,8080457616933823635471),(1551,16617053857906804222867422093053648906),(1552,931039717331005828323848421448),(1553,3813882065134348640283395988509286813479223330),(1554,465545327549641549699088304010208299548742),(1555,837765198873780275),(1556,34760196405659837041147991),(1557,118211594150041),(1558,1666456664415027250),(1559,175933739171872),(1560,15100805213),(1561,856725842479827993193997885522),(1562,7018315433057865028904292459446363),(1563,132506990485680),(1564,8892141388779387945105),(1565,175928370462745),(1566,1062978719844090057),(1567,601709891749733934015469437067),(1568,66528171769948),(1569,127008761258150),(1570,8296332500252484392701897606357010),(1571,1089990971021230278),(1572,1089998118048161993),(1573,229256295506012),(1574,127008023134409),(1575,1085494518957662409),(1576,1044962122311327945),(1577,8966203116541158547657),(1578,118210789040281),(1579,127008023060630),(1580,132506990485703),(1581,118210788843673),(1582,8966176086145489240238),(1583,127008022667399),(1584,2219309479973021544785697662586944400173054176464462291020),(1585,27985281116),(1586,990912328638914717),(1587,103375480425478781741383687),(1588,990912328102043805),(1589,950355189021360262),(1590,9150679564477508763822),(1591,134156727894099),(1592,1711434385029013561),(1593,8966176092743297286318),(1595,916177787583101432530488442964),(1596,16617053857906804222867422093053648902),(1597,8670960626972464136366),(1598,1085496717980950733),(1599,8966180598543021744346),(1600,127008022642823),(1601,226503153811488),(1602,968369587665166474),(1603,73148129640483477639553226),(1604,8929282601297611768013),(1605,1085492869623152852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151e3c0854716c1 0x237c476853914a6 0x23a4362874d002a 0x239a3c0c6ff092e) (w 0x19243c48a538c3e 0x117c4c8898911ca 0x2944476857d087e 0x23a459e8a7916f6)) (q (w 0x1e2600a88df023a 0x1e225b0c9af11c9 0x4fc37f8517092e 0x1524580878111ba) (w 0x1d3447686ff0f02 0xe5c24b88e90d8a 0x237c09f811d0732 0x26bc529413f802a))) (q (q (w 0x26444c488e50c92 0x10fc22f83df07b2 0x2c042a34497823a 0x110c31286448a8f) (w 0x117422b83148dff 0x151c2bc47818aea 0x1b143a6878111d2 0x151e476801511be)) (q (w 0x23b4475868117ca 0xe641ec8c468f13 0x15f459f84969323 0x4744768a0511d2) (w 0x125e00a88df0f12 0x122c26689bd0bdd 0x6b409f878911da 0x177c3b6413f892e)))) (q (q (q (w 0x37446549bd872e 0x15240ef8bf694a7 0xe641cb88ed027e 0x125c0d68789023a) (w 0x5600a88df0a8e 0x144209fc46b0cd1 0x37453a449787ce 0x113414f864a8a8f)) (q (w 0x182463488688f13 0x2f3c5b1864f0a5a 0x2df42624b018bba 0x16ac5c8865d01ae) (w 0x171c2f486bf0746 0x195c30e862d0c56 0xe1414a83230caa 0x2b5451c874d070e))) (q (q (w 0x28645bd86c51452 0x238c58088e50762 0x35e4448015096e 0x143c28883f702cd) (w 0x14b44fd8a4a82cf 0x5741ab88690e7a 0x235415f81670266 0x21a2525c8e306f6)) (q (w 0x1c429681ab02ba 0x27ec06e843b0ade 0x2cf44eb88a71402 0x292c4724b3f8762) (w 0x222406b843f167e 0x2c0444440d7802a 0x21a42358c649497 0x2c74514852d097e))))) (q (q (q (q (w 0x2aca580c3b11432 0x10fc1bd85711612 0x137458088e51496 0x12dc44480d7108e) (w 0x238c57140d7802a 0x542f38ab38732 0x222454b88eb01ae 0x21a4296874e81af)) (q (w 0x2c0426e884703a6 0x12dc4448a4b11ca 0x274328474f802a 0x14441fb860908ce) (w 0x2762ee8b63034a 0x15bc0e9852d10d1 0x275c26e89fb108e 0x10fc04e88e51602))) (q (q (w 0x222446f80150e9e 0x2acc00a409d896e 0x5406b809d0bce 0x8ec2ec409d91be) (w 0x199435d86450c92 0x2cfc287858508d6 0x74c0ae870b0f86 0x211c4348a3f0eae)) (q (w 0x135426c852d0a52 0x27ec2b8856f09ba 0x2cf44eb87e314f2 0x27447484491432) (w 0x5434e88d911c2 0x23ac2fb888911be 0x131460e843c813b 0x143c288846b07ce)))) (q (q (q (w 0x2e7c0e58c1910d2 0x2cf45148a011112 0x2b8a06bc3b11432 0x2e7c60c81670732) (w 0x238c06b88e50bba 0x31aa06bc889002a 0x10e403881ab0206 0x143c28883e707fa)) (q (w 0x73c434884702ba 0x2cf450081ad0396 0x27406b88e90892 0xe1204ec88911be) (w 0x59e35980d78646 0x1d343a7c6c10cfe 0x292e5bd86c51472 0x14ec5714a97802a))) (q (q (w 0x238c2ee81cb10d2 0x184c12983549567 0x235c46a861d057e 0x22241bb837b174a) (w 0xe8a580cb7b0e72 0x2c02584c53d0a76 0x545598b3f8b1e 0x2ace4758517152e)) (q (w 0x2c245bec5e315c5 0x238c0e588690a76 0x186c2128bfe97cb 0x2c7c1f38bf78c22) (w 0x28045f288e50b1e 0x2a5c55988e9167a 0x237c00a809d0a2e 0xc8c33f86b0813b)))))) (q (q (q (q (q (w 0x28e41c286c1152f 0x15bc3d687a50e9a 0x96a559cbcf087e 0x9bc5e7c7050e36) (w 0xe1c0268239064a 0x1d341aa8357070a 0xafc5bd86c50e72 0xddc1bd88d711aa)) (q (w 0x222447588a511c2 0x4446404bff8bee 0x2d341ed8ae2983b 0x305426883f707fa) (w 0x30640838c7b0a22 0x238c0e78b9f108e 0x2e7e00a8bff1112 0x2cfc559c5dd1565))) (q (q (w 0x15ba5ffc8eb002a 0x23a422489c39386 0x236c5cf851717fe 0x2cfa5ffc8df013a) (w 0x2e7c28b8bff17ca 0x23ac00a809d11b6 0x1d8451f409d91be 0xec420487618096)) (q (w 0x128c2248b1f09b2 0x27604e88dc973f 0x29c420b8a990ca1 0x8a428882030486) (w 0x16f41bd80331832 0x17625f2c5dd0b76 0xf4c29285291816 0x19242b785710476)))) (q (q (q (w 0x275c53c89fb0c8a 0x112430f8bff967a 0x23842d28be511d2 0x239c00a869d11b2) (w 0xd5c5eb866a9817 0xdec46b88d5057e 0x1ce45ebc88906ee 0x160c50c8b7b0fc6)) (q (w 0x23746058c1991ca 0x1b0a605c8e71112 0x27d6296856f13ea 0x162446f8c0b11d5) (w 0x2f9460c4c0b813a 0x222400a844911d2 0xe041824c6591ce 0x1afc46a865f0422))) (q (q (w 0x22241bd8bd70b7a 0x29e432286490b8e 0x1b643f187391472 0x187c50c8b7b167a) (w 0x545f288e711d2 0x239c60c8c651112 0x237c46e88eb1816 0x8a25ebc09d0b12)) (q (w 0xddc6134be58066 0x16f45f285ba9817 0x2f94157882297cb 0x177455981d10ca2) (w 0xdec5d28bcb0c3a 0x2f344744ba59112 0x3066471843f0892 0x2e9628b8ba50029))))) (q (q (q (q (w 0x179c01e846107c9 0x208c0838b09078a 0x7440d5884710d2 0x292c0d681cf0396) (w 0x1454201800500b6 0x19ac099846b15b6 0x302c5e588d706ae 0x222400a88e306ee)) (q (w 0x28643f185830a2e 0x239c4728b7b0e72 0x203c5f243c5974a 0x16241e28bd6974b) (w 0x237446f88eb013a 0xd742568ae2813b 0xc4c5f243c58bba 0xc4e2de880f0d6e))) (q (q (w 0x193c1248c3908cd 0x142c3048bcb8ca2 0xf141cc839d0d2a 0xc4c1ae8ae30d6e) (w 0x1ac21e2c8e30bba 0x116c3274bd78646 0xf1400a4c278c56 0x89c16088d4878b)) (q (w 0x2ac23b8a650cd6 0x28fc38586c70b0a 0x30542e288db074e 0xe9400e807d0936) (w 0xff44c584390746 0x187430883e707ee 0x171c2f186450dfe 0x236447088e30626)))) (q (q (q (w 0x11242d285f7114a 0x2ce416188d69873 0x1b1c23b80ef0cd6 0x7403e849b147e) (w 0x262c21c83a3074e 0x13241f383f711b6 0x2384471850b0a1e 0x2ce622488a511b2)) (q (w 0x1aec632c1c10add 0x1bfc59c846b0cca 0x171c2f185b30c8a 0x280450c87e3002a) (w 0x27ec36e8b3d14f2 0x31a62c0844913ae 0x12e459c8529159d 0x142c1f3898b074a))) (q (q (w 0x19fc25688db0cca 0x2b8c3578399182a 0x238c61c858118d2 0x28643f188eb002a) (w 0x1b7459e8a791402 0x237c1e288e913ae 0x11dc07784c4878b 0x149434286c09673)) (q (w 0x1fc59c86c7147e 0x10f4222844100fa 0x304446d83b1086a 0x142c28783e707fa) (w 0x304645288d911c2 0xbb4003822b0641 0x12b434c8ac10bd2 0x23541a186b30d6e))))))) (q (q (q (q (q (q (w 0x137406e80f7108e 0x236c1d884bf098a 0xe8a115c46b11ca 0x30545718ac18bce) (w 0x23ac4718c110456 0x30462c78c7d11ca 0x11bc222844118f1 0x2ce425f8435087a)) (q (w 0x15ba61cc3b118ce 0x10ec0ca8571173e 0x28042fb83b1114e 0x11244eb89fb167a) (w 0x19a416086c6914f 0x139435d88d5147e 0x29942b8856f0226 0x211c235848d0376))) (q (q (w 0x1f437084c909a2 0x10e41d283b50752 0x18441f383fd1316 0x171c32286ff0c3a) (w 0x23844718c1515c6 0x112447588a511b2 0x304447488a711b6 0x27ec1e288e50b1e)) (q (w 0x1f8c51c8a0114f2 0x2dec59e89d71452 0x5446c88e11432 0xf1646e809d11be) (w 0x3142370c05d04d1 0x13542b548a78bc6 0x1f460f4c118a4a 0x2ce461c843d09aa)))) (q (q (q (w 0x307e22084450762 0x5428b81c11565 0x31462588ae29873 0x1b82633c5dd06ba) (w 0x186c28a862d06ca 0x8ac60f83e70c22 0x229446c88e111b6 0x8ae2c788e511d6)) (q (w 0x1b861cc85e715c5 0x8ac3708ae10e5d 0x542c78c7d11c6 0x2cf45008a191452) (w 0x27ec28b8c651872 0x18ac327422b93ae 0xf9c2838bde9873 0x275c4fd8c6497bf))) (q (q (w 0x8ac474844918d3 0x2741e2851711be 0x321c285422b91ba 0x2f942408316878b) (w 0x2b8c5b186b70b7a 0xc5e2ee86e1101e 0x236447081c117fd 0x11245ffc5a50d3a)) (q (w 0x54471831711d2 0x31d60b0850e98d7 0x2b641fc8a65091a 0x23a430f8c6a95b3) (w 0x31ae00a88e3062e 0x31aa56ccad910d1 0x2caa635c8e70b12 0x2b8c357839d095a))))) (q (q (q (q (w 0x1f43634c7991c6 0x31ee53a8b75016a 0x6ec0da800515b1 0x10143428a3f18f6) (w 0xe8c06e86650cd6 0x132460a84d108d6 0xec41da83a911b6 0x31e42e385ab074a)) (q (w 0x236447088e30dc2 0x2b542c18015114a 0x31ac4728a190fc6 0x2b6647388eb11be) (w 0x96434382bb0ccd 0x2294470871f0daa 0x149434286bc8e3f 0x9bc2e6871f0eb6))) (q (q (w 0x2d5430186450c92 0x112430f83f107d6 0x236447088e90f0e 0x26ec3fe87d30b06) (w 0x2dec3e48a190fc6 0x239456c85cd91ce 0x237c46e88eb18d6 0x10d238fc22b013a)) (q (w 0xec45d18a07183e 0x305615b832095b3 0x86610c86d10e29 0x130c1f88237003e) (w 0x16ac2d88b390fb2 0x236447083b115b2 0x307e5d18583114a 0xc5c474861f17fd)))) (q (q (q (w 0x162400a88e31832 0x1f0c5d7431791ce 0xfac26c84d50eae 0x23841d88ad9183e) (w 0x2b662c188a511b2 0xed426880dd18f5 0x11142d58a3f074a 0x15bc34285c7080a)) (q (w 0x19943358ae30746 0x21a423584ab036a 0x236c3708b090e5e 0x1e8c56a87e315b2) (w 0x26ec4eb8a190c76 0xc5c47285830b9a 0x229446c88e111c6 0x239c47580150d3a))) (q (q (w 0x2374115871f0a2e 0x86a04ec09d11be 0x1914474422b8e22 0x2dfa18bc5c70bce) (w 0x99c038807b00da 0x186414a819f04be 0x134430e864b01ba 0xf8c1ef831711d2)) (q (w 0x542e385e707b6 0x76c4c4899a8b9b 0xf7c571471f835a 0x1dc441149898732) (w 0x262418a8c8908b2 0x15d421f81ad11c6 0x1e04474871f1112 0x5404e88dd0af2)))))) (q (q (q (q (q (w 0x1cec5a288888e3f 0x4cc32287dd13a6 0x2b8c41185110b8e 0xc541ce8459082e) (w 0x15e40d688e31312 0x187c00a8575087e 0x1e04474871f11ce 0x2c0238fc09d11ba)) (q (w 0x2df4475858f0a2e 0x1c7c29a8537062a 0x238c00a809d11ba 0x2b6632086c28ee3) (w 0x6b44dd87fd1336 0x1fc3698768968b 0x2ce421d804b00fa 0x2d2c46b4b7f8762))) (q (q (w 0x13445ef80dd0b9a 0x1bfc5a28b7f11b6 0x171c1ed88e9035a 0x262457186e10afa) (w 0x21a428b88a511b2 0x26ec3e9858f0a72 0x275c5d18a070dba 0xc545be88e511d6)) (q (w 0x237438f85350a6e 0x17dc4718015013a 0x1c5c12c45cd8ee2 0x187c18b42598d9e) (w 0x1b842be88e9168a 0x145c473898915c6 0x14dc18a89bb0fa6 0x27446e871f0a6a)))) (q (q (q (w 0x2762e688e3002a 0x173650c87e30cc9 0x19aa38fc07b1345 0x17dc2d285851816) (w 0x1d5c3d88b3f0ee3 0x286459187e307d2 0x136423988d911c2 0x27428e8c2909aa)) (q (w 0x29ba59fc88911d6 0x26c428083b3028e 0x2c8c59f8ba30f32 0x11cc45288e113ae) (w 0x147461484d509b2 0x2cfe46f88eb013a 0x19ac423846b1855 0x302c5258581039e))) (q (q (w 0x28643f188891602 0x5404e851d11d6 0x292e59f88db11be 0x1a541ce8be31795) (w 0xd7457186b70cfe 0x3192580c8e30bba 0x2c045bfc8e90892 0x1ff43d18a4b1892)) (q (w 0x147459f88db1376 0x5404e84f511be 0x4c2228a6e9603 0x12140e08a650f76) (w 0x99c35e83a30d0a 0x186c46b861d0c56 0xf9c0a681470c22 0x1cbc2358b230a02))))) (q (q (q (q (w 0x229447088e30dc2 0x26ec3fe80150a3a 0x23ac04e89d70f32 0xf9c5fa42678b1e) (w 0x2c041338b7e8f77 0x236c52589bb0f46 0x27446f851d167e 0x292e19f86b284cf)) (q (w 0x1d72580c2f50d31 0xac259fcb91068e 0x145c3c042b184ee 0x163c4eb87991866) (w 0xe743158ae30bba 0x99c47186e1062a 0x2744758473002a 0xe641ce831496ff))) (q (q (w 0x13140588c44975f 0x1ec43d98757074e 0xc0c1f7821897bf 0x10d40588231003e) (w 0x16141d884c50b5e 0x1aec332866917be 0x21a459d864b0c8a 0x238428b851f0a46)) (q (w 0x1bfc23988a511b2 0x19145a2857e8433 0x1f4c30e84250842 0x1ec43b848699376) (w 0x10b44d887571112 0x229446c88e1088e 0x10ea3b8c47309fe 0x1b1c1d384c50032)))) (q (q (q (w 0xa7414c86cf182e 0x2d43b8864b0c8a 0x199433586850d0e 0x236447086110b02) (w 0x140402786ff114a 0x21a423984ff07ce 0x8643cc8b7d062a 0x2e8c50c8ad50fc6)) (q (w 0x26ec3e989d7140e 0x2ebc4718ae30b8e 0x99c00a8b7f11d2 0x1dc6475809d0bee) (w 0x1914342844714dd 0x2bc00f8bf50d7a 0x163c1d884c50b5e 0x13fc1f3877111ca))) (q (q (w 0x2b543f182190a02 0x1ff45038ba30f32 0x26ec4eb8a190fa6 0x2dfc57188e90b8e) (w 0x17dc45288e111c6 0x11cc1338baf002a 0x184210cc09d11d6 0x177431584190b1e)) (q (w 0x1dc61ed83150f02 0x2e4c5c285b30c21 0x13d462383db062a 0x2ebc4718ae3013a) (w 0x99c00a821911b6 0x17c4102869890d3 0x1dc443489b195ce 0x236c5718c4707b6)))))))) (q (q (q (q (q (q (q (w 0x27427a88e30432 0x8661338baf002a 0x2e1a133c3e70c31 0x1e1c224861f0cba) (w 0x147459083ed11d2 0x186647388eb013a 0xea402686211539 0x16ac3038601076a)) (q (w 0x18642ee88e50b06 0x1e6456a87c9133e 0x28645bd847108f2 0x23644708b2113ae) (w 0xfb44758015114a 0x171c04e851d11ce 0x187c5e588e888f3 0x19fc34a86bd0c3a))) (q (q (w 0x1abc35b8399073a 0x238c4dd87fd15c6 0x27428e88e7002a 0x11e610c88df08f2) (w 0x186628b8523160d 0x1864590865d0d79 0x1e1c3e987fd0c8a 0x2741f688eb1376)) (q (w 0x239c474861f08f2 0x2b8c2e385dd0432 0x11e45d7801511c6 0xec462388da8c33) (w 0x180430e8b41074a 0x1e1c56a87c915ea 0x23942c18a1916f6 0x23ac27a88e30c32)))) (q (q (q (w 0x27410c88e707da 0x200204ec479175e 0x11cc5ac421988e2 0x11e60e7857088e3) (w 0x11c230ccaf51871 0xf6c2674471902a 0x10fc32a44cf8232 0x4641ed84c88ee3)) (q (w 0x20063488a4a8f0f 0x112c32a82ad1045 0x2a343604815887e 0xd0c42381cf1047) (w 0x122c3c348698646 0x178c5fe8a7c8f0f 0x29f6248867c9497 0x66a189c58b0625))) (q (q (w 0x106c2854b0781ca 0x187c5ec4b3b884a 0x17742d988e90cea 0x171c1ed872f1832) (w 0x2d06264851711ce 0x2f345a2c41f0745 0x137423c4b598772 0x219a23cc343108e)) (q (w 0x14946114b7d8892 0x275c5678a071746 0x308a5bfc4490762 0x10fc5624b879822) (w 0x1e8c3fe856b0d7a 0xd7433f89bb0a3a 0x5456788e90bba 0x30d2562c8df0a3a))))) (q (q (q (q (w 0x2df432288e70c3a 0x23a43e987990892 0x171c2ee89bb13ae 0x237c28e809d002a) (w 0x11141e58434975f 0x267c24e80b71836 0x239c1f68b210c42 0x19fc35e861d186a)) (q (w 0x1ff450387990d5e 0x236447089bb13ae 0x147400a809d0cb6 0x2b165d78ac511be) (w 0x239c2c68c6f1641 0xc445e088d49797 0x133c15b80dd0623 0x133e04e83230cf2))) (q (q (w 0x1d765c883450eb9 0x9ec46b818914f5 0x4cc30b8a8104be 0x13fc1f3875d11af) (w 0x6b4267846b0a02 0x15bc47385430c3a 0x2df41cb8399062e 0x13d447485f10892)) (q (w 0x1e8c46d88df0a3a 0x275c3cc89bb0fa6 0x2c4c35985c7158a 0x107c32a4317802a) (w 0x6b43ae88d704ee 0x16042d5842d0ade 0xe8c1f386110c2e 0x11ac241850109fe)))) (q (q (q (w 0x2f2c47181190126 0x1acc58983170bce 0x237c28e8015013a 0x1e644dd87a311b6) (w 0x239450c8ad513ae 0x14745b985c7158a 0x24e4dd87fd11be 0x24c18bcb730d5d)) (q (w 0x147400a89bb0ffa 0xfa43ab409391be 0x12fc27f84d909aa 0x161c33a87b108d6) (w 0x10b62c0865b0bee 0x1104023801b1539 0x10f42368475088a 0xfb45908785133e))) (q (q (w 0x275c3cc8a070a3a 0x2dcc21644cf8762 0x16ac2d784cf11ce 0x2e8c3cc8ad50762) (w 0x275c50c88e50ffa 0x23842e38baf1376 0x147404e88a511b2 0x1abc00a442d91be)) (q (w 0x26ec3fe842d16e6 0x24e04988df0a3a 0x122c60987871681 0x85c63d8a3e885b) (w 0xc24220888909ca 0x15bc0868847060e 0xf1c47288d50ada 0x21a40dd8a65190a)))))) (q (q (q (q (q (w 0x238461f811918e6 0x286436c88a511b2 0x133406e8bc51826 0xc8c357867f0916) (w 0x24c46e842d0d6e 0x27446f89bb0f46 0xadc1884119802a 0x23a45ac858d0cfa)) (q (w 0x1af408c88e70c3e 0x1adc33f868f0646 0x133406e842d0d5e 0x238c609848b0992) (w 0x24c46e88df002a 0x4664dd87fd013a 0x31741d88a1f18f9 0x171c2ee85e711ca))) (q (q (w 0xec452588e48377 0x13643a987650096 0x112456786ff1822 0x23842fb81bb11d2) (w 0x237446f801511b2 0x1f4c3d1809d0126 0x2b544eb8a071376 0x171c08c88db1432)) (q (w 0x31142b483848623 0x211c1a188d501e2 0x135426e84050eb6 0x12fc26283a309b2) (w 0x19d4191846b090e 0x236447088e30d66 0x237446f8015114a 0x10b61d8809d0126)))) (q (q (q (w 0x18742fc88150869 0x19fc34886bd1722 0x16341d885ab085a 0x17742f485e711ca) (w 0xc444738b7d11d2 0x237c04e80150b8e 0x26ec3fe87d30e86 0x2b544eb8ba3140e)) (q (w 0x46608c88db1432 0xc461d283b116c1 0x26ec3fe8119062d 0x2e7c5bf4119802a) (w 0x2df44738a4b11ca 0x229446c88e10c76 0x26ec3e988df0cb6 0x304c46d89d7140e))) (q (q (w 0x237400a81190a2e 0xc5e2e3809d0126 0x1ff421a85f90d7d 0x10b433f85ab11ce) (w 0x6ec2c685c70762 0x17744728a1915aa 0x46428b8c1311b6 0x1d0c4eb8a071746)) (q (w 0x27404988dd1376 0x5418b88e90bce 0x11142b187588377 0x177447283b10376) (w 0x2364470831711d2 0x14944eb8ba30cb6 0x304c46d88df0a52 0x237400a81190a2e))))) (q (q (q (q (w 0x1d4a0ddc09d0126 0x12c612876509b2 0x236447085f70622 0x2a9435743178cb6) (w 0x112418b88e70c3e 0x2e8c50389bb0ffa 0x237c294852513ae 0x46428b8c1311b6)) (q (w 0x27404988dd002a 0x158c612442d8376 0xc4632d8311062e 0x2cac59d84170c9d) (w 0x80c5f2866d0a16 0x15c41d88b3f11ca 0x196c45288d9170e 0xc5e23c869111ba))) (q (q (w 0x1d0c18b85650709 0xc8c35789bb0f46 0xc4421688e90d6e 0x145c60988db0376) (w 0x281c5d185250a52 0x5446e811913ae 0xc4604e88df0126 0x27641d88c610c9d)) (q (w 0x11142b183950efa 0x10b44748311087e 0x14a460988db0376 0x2e8c3e485170a4a) (w 0x23844eb8b7b0232 0x237446f865b11b2 0x27a049c09d0126 0x2d1c33a411980ce)))) (q (q (q (w 0x15f40d685ee8377 0x474359832307be 0xc4600a809d0126 0xc4418bc67f17c1) (w 0x10b62c588a68623 0x5418883170d5d 0x11e60d688228623 0x6b45a944cf8afa)) (q (w 0x27456e811c8ad3 0x117c2b445f98126 0x26ec3a185750af2 0x145c2fc86b70646) (w 0x274049811d0622 0x145c3c088e9002a 0x9a200ac0930622 0x1c0c390409384fa))) (q (q (w 0x12b41d1409d8542 0x15a61ef86ae8623 0x1b522fccb090a21 0x67a390c299053a) (w 0xb84163475981ee 0x1d5c3f3868c8ebb 0x1e1e34786748f03 0x123c26647e78906)) (q (w 0xc4e2ee8312902b 0x204a434c2490cad 0x8c411548a581ee 0x235e17482d68457) (w 0xb12470c41915c1 0xafc55e48e38e4e 0x239e2488c7491cb 0x1ada3dcc7b90ae1))))))) (q (q (q (q (q (q (w 0xe22474c5e5068e 0x1d0c2b886ad0c86 0x28644dd89fb134a 0x11cc2604a1f93ae) (w 0x299623984be9497 0x1bea50aca1506b1 0x1a2460b46fb81ca 0x10740354a7b8d16)) (q (w 0x2a062c587fe80d7 0x2a9634d82090c71 0x2b1601780c503e1 0x23fa0acc1591155) (w 0xce44824b3f8c3e 0x2d1e08388489683 0x2d1a4ffc51d13fd 0x15844828a3509da))) (q (q (w 0x2d4e2c5861a968f 0x140a410c8210705 0x175460b4b5987da 0x56c0ac4b618ba6) (w 0x2dfe36d8ad282b3 0x2e1e0a281490da5 0x1b025c8c3350709 0x1b425cfc38505ca)) (q (w 0xe8a5d7c1470296 0x15d45e5c5410a7e 0x2f7e199838497b3 0x23ec007800d1155) (w 0x26864d0880897c7 0x142a5f1c00917c5 0x16f25fac5110192 0x18743b84bfd843a)))) (q (q (q (w 0x2ffe1f686068ee3 0x302e309841b0801 0x6325f1c8fb17c5 0x300205dc1890176) (w 0x29f2600cb8f0b16 0x19da4f1c8ab13c6 0x2cd2609c2cd0d22 0x37446347db8fb6)) (q (w 0x306610885c4918f 0x199a60fcc510d5d 0x26c45714c25857e 0x30a630e86489363) (w 0x30ce3328a950611 0x1abc35b867f0646 0x132456284d0986b 0x30fe20b84669873))) (q (q (w 0x288a55ec32b1579 0x28941c44a238656 0x317606181f498a3 0x145428884ab1689) (w 0x318617682d6968b 0x1afa632c67d0cea 0x28941c24c6b8c46 0x31be245867c944b)) (q (w 0x122c33a82ed0cf9 0x31cc16b867c98e7 0xdf45414c738916 0x31d65bf83869507) (w 0x100c2864c79853e 0x28965558a2498f7 0x8a2628c32b18a1 0x32162dd85c5048e))))) (q (q (q (q (w 0xe1a643c1cf10a1 0x3440954c89838e 0x26ae0e689aa991b 0x237a554c16b1551) (w 0x24c30848df9506 0x154446f40938c36 0x213c086884491bf 0x323e1dc83a29507)) (q (w 0x19a2648c5830cc9 0x187430b4c93950a 0x191a64bc3e7192b 0x1acc2e3867f169e) (w 0x29dc4b84b4f8d6e 0x326e3f086689933 0x2a7a64ec2bf0609 0x134264fc3910b2a))) (q (q (w 0x1d0c1c34ca187b6 0xac01685c49947 0x32561298c948057 0x16f23f7c7ef0d7d) (w 0x10fc5a14ca58bba 0x329e15c83549687 0x2af2654c681129d 0x160c3334cab857e)) (q (w 0x184c20d861a995b 0x32c652e8014995f 0x1442659c44d105d 0x21fa65ac3f70a6e) (w 0x32de48b889f0272 0x321265cc62d0c25 0x32ee20080050782 0x32f61bb83751961)))) (q (q (q (w 0x19dc33a80cb1016 0x112421c480b8d66 0x25d41d8843c997f 0x2b0e56186c49983) (w 0x1d8a661c6d10e39 0x1d8e4b6800d0012 0x24440068009115d 0x331e4618438998b)) (q (w 0x226a662c00f1989 0x343a04cc98762 0x226400788990012 0x1fbe3f786a89997) (w 0x333633b8b490f6d 0x195c667c4211531 0x310c1e04cd18ca2 0x33562c585c499a7))) (q (q (w 0x125266bc58b0b79 0x2b6c2014cd98956 0xe40944cdb8a2a 0x33761ce84668073) (w 0x337e4a884ed10a1 0x10d2670caf50cad 0x2fa43cb4ce387da 0x15c23cbc4ff074a)) (q (w 0x1a044be4be98896 0x339e340883a99cb 0x2bee2bc8afb0a91 0x2ac2674c58311f9) (w 0xfa45924ceb9472 0x98c30d4ced87de 0x2e6e33f8b9a84c7 0x33be1cb83990a91)))))) (q (q (q (q (q (w 0x2f1408a4cf18af2 0x117c1d14cf3899a 0x9f4665445988b2 0x33de316861699eb) (w 0x144267cc25d1971 0xe6466e4cfb82ca 0x33f6586857499bb 0x29c267fc5c90c8d)) (q (w 0x17ac2de85bb07b2 0xab41578cca9a03 0x341601e81289a07 0x26f61cc8af51379) (w 0x5c2683c5dd0ca1 0x1f8c3354d0980be 0x2dec3e486029a17 0x2dec5288b589a1b))) (q (q (w 0x344623083a29a1f 0xf0a689ca390f05 0x345624c8c47000e 0x1aca5d3c61f174d) (w 0x202c33b830d861a 0x2ec44054d178c12 0xde44444bb18b16 0x346e28e88929a33)) (q (w 0x87416b800b0125 0x2ea46658d1d843e 0x162c33a867d0d22 0x34862f285bc9a3f) (w 0x332c2f08d1d0b79 0x186c600827d1752 0x218a68ec58b171e 0x291c14482870316)))) (q (q (q (w 0xf02691c61d0c72 0x8746218d25899a 0x1842c58ccb04d2 0x2f941ed8d249a4f) (w 0x30c693820304ba 0x1c06582cf05a6 0x5d45614d278b16 0x22346938741077e)) (q (w 0xd8415b806104a6 0xf0400384949a4f 0xefc24787409a53 0xe8c1fb8d289a57) (w 0x72424887409a5b 0x34ac6968397077a 0x184693867d1692 0x349e2c588990c1a))) (q (q (w 0x34be24883fd0e81 0xef43fa8be797ce 0x32bc44c83990772 0x3492698c58b1a4e) (w 0x17d2692c0070186 0x1fac5b182031972 0x1a4c6928741077e 0x184c1fe84870cea)) (q (w 0x32bc69883a31692 0x34962c588991a4e 0xf042418bad0ce9 0x224c2008557000a) (w 0x187469883a31a4a 0x22646938613195e 0x1a4c68e4bad8b16 0xe745a484830cea))))) (q (q (q (q (w 0x9944444d1d8b16 0x34962c58bad0c36 0xefc6958d1d0fe9 0x34765d6858b1132) (w 0x349e2c58d290fe9 0xcc444a851d172d 0x222c096884119fa 0x193416582e705d6)) (q (w 0x9f430e8c010fd6 0x2d241ce861b171e 0x9c0188d270b16 0x349468e8b630782) (w 0x228c2c588991126 0x1a4c3f54031975a 0x2e5e1ce84870cea 0x1d9426b84df0ea5))) (q (q (w 0x2934516804b097e 0x207422686450fa6 0x1fd4125846b0146 0x10a4210889f0bea) (w 0x2e5c1d1840518fa 0xf042e3802b004e 0x2264448817516c6 0xe942fb8897111e)) (q (w 0x2e3c13e861d1146 0x13d42c58bad0c36 0x17468e40278062 0x186c018802715a2) (w 0x1fd2013c58b175a 0x138451740318922 0x88c1b980928ea7 0x21042708a2f1116)))) (q (q (q (w 0x11ac56280bf025a 0x6ec33f87f50f6e 0x5d469287410062 0xef41ee8c431122) (w 0x2eb401383990772 0x9e2c588991146 0x9f4018c80f1995 0xef45f38b8f0c36)) (q (w 0x1a44347858b072e 0x179467a40bf804e 0x34b45b18caf171e 0x226469580bf0746) (w 0x9c348868f0b16 0x16f40198d1e817f 0x2e3c13e8ccb0bca 0x9a2270c0270b16))) (q (q (w 0x16f4019821d1752 0x9c2c58ccb0bca 0xcc16987408bcb 0x1dd23dbc5bd17ca) (w 0x62c4c5886317e6 0x15d406380bd112a 0x28be15b83a50e82 0x28bc0038d1905ad)) (q (w 0x179413c825f111a 0x10744498367113e 0xfdc20b84190836 0xe8c65784e107ce) (w 0x9c348868f1132 0x2e2220ec58b0cfa 0x97430989bb0c3a 0xc42c582030f6e))))))))) (q (q (q (q (q (q (q (q (w 0x10742f183b902ea 0x19fc34880bf0cfa 0x202a05fc0270b16 0x162c20ec6770596) (w 0x32c18682d689c3 0xc362c586750cee 0x138418682d11015 0x9c2c580bf0cee)) (q (w 0x184c68b861a817f 0x162c01380bf04c2 0x310c18786b6861b 0xc3434783a30bc6) (w 0x2ed46658261195e 0x9c05f88990596 0xdd45d2430d8b16 0x32bc1d185e309c3))) (q (q (w 0x1a3c34882d71752 0x2c002858b1132 0x202c1868027017e 0xc36013858b061a) (w 0x32bc1d183b917cd 0x2fc00288990c36 0x162c1868b490cfa 0x1ede2ba88de8bcb)) (q (w 0x1a442f282610061 0x9c05f830d0cee 0x177c1d140278b16 0xe5c60040318c56) (w 0x1a4405fc0310bea 0x332c16586771692 0x9941308b8f190a 0x91c44c800500c2)))) (q (q (q (w 0x9c4d7858b0b8a 0x32c1128740861b 0x304c33a867704d2 0x89413445e58d22) (w 0x19dc06582cd0e82 0x1a4c05f4a2f8cea 0x183466585e5145e 0x1714123889904fa)) (q (w 0xc3401389af0b16 0x88c1b98268817f 0x218c4fb81869713 0x13fc0a185170a3a) (w 0xcb435449f78a0a 0x21044fb8795134a 0x224c4488a0d0ea6 0x1d04697848f0192))) (q (q (w 0x222c444822513b6 0xbdc3fa846b1712 0x228c33f869305ea 0x226410485e5145e) (w 0x26bc2e3858b0b8a 0x2e3c1f3830d004e 0x346464242f7817e 0x9742568495000e)) (q (w 0x26bc12382f71996 0x17962c580270b8a 0x32c3a9c8170e81 0xfdc61c85e48f2b) (w 0x2d2434d85e30746 0xc3444c87950cee 0x332c12f80bf171e 0x162c2e2824705ee))))) (q (q (q (q (w 0x321205fc027135e 0x17143a9800705a6 0x179405f867c8bcb 0xbdc665825d04be) (w 0x162c2e28247061a 0xb5a05fc027135e 0x82411182f786ea 0x1a6c33b8889061b)) (q (w 0x171412385f50732 0x18e41048027135e 0x162c05f8613195e 0xe8c347880a8ea7) (w 0x32bc01389af0bc6 0x1e5644c858b017e 0x22342f2805f1a45 0x2874449879505a2))) (q (q (w 0x19d41868487095e 0x1a3c5868b490fce 0x8243a985e30746 0x17144d788990c72) (w 0xf9c6578613004e 0xc362c580bf0c36 0x1d0402a805f0315 0x291c4318cbb044a)) (q (w 0x120c2438893141a 0xba41758675111a 0x2d2434982cb059a 0x32e40188ccb161a) (w 0x91c44c830d0bbe 0x32bc01389af0b8a 0x184c30e861b07ce 0x2d22166c58b017e)))) (q (q (q (w 0x32e40188ccb059e 0x26bc2e282471132 0x162c05f8613004e 0x1a3c54042eb859a) (w 0x178c1d1430d8732 0x19d418687f50bcb 0x9c4d788990196 0xb342c580bf195e)) (q (w 0x178c55242cd85d6 0xb3433b8b490746 0x2fc3098caf05d6 0x22642c58027135e) (w 0x2fe02f8176804f 0xdc2166c31f09a1 0x2cf2175c36f0412 0x2102186c5831396))) (q (q (w 0x32c16d436f89da 0x11a216dc2ed0ce2 0x2b8c2ba8399073a 0x1f7c35f4371983e) (w 0x13241ed872e8ea7 0x1f9e1e184d08f2b 0x19d4061831b18c1 0x205e5a48483099a)) (q (w 0x2c1a444c0271141 0xf6c35b49cb835e 0x74444a49db8992 0x24024f0c9e1103a) (w 0x94c30b49f78892 0x28be29c8578941b 0x291e20b84210c2d 0xbe2552c0d30261)))))) (q (q (q (q (q (w 0x1b0406782b70cfe 0x1ce451c817b06ae 0xd1455240cf8de6 0xbbc0d481828de7) (w 0x2c1e0698aa50252 0x2e5e07f81031155 0x1aa580c4b11601 0x4145cb406b80aa)) (q (w 0x2c162ac8b04820b 0x292a51ec00f1479 0x97467b4a4b8aaa 0x1f462ce87d0972f) (w 0x10523c2c5570f09 0x157c39d44158ab2 0x2dae2ab8b6a8e77 0x277a2a7c54f1821))) (q (q (w 0xe6c37049df8ab2 0x2ce62ae8b388dc3 0x275a3acc55d0eb1 0x7bc64f4ba58aa6) (w 0xc62d080309753 0x306a3faca6d0fe9 0x166c3c04bad871e 0x11c62ab84708f03)) (q (w 0x2c1a5dac1c51955 0x166460b4b0783a6 0x27fe2a689fe97cf 0x29ea5b0c59716c1) (w 0x2e241904a7b8b32 0x15762ae87369713 0x23a39bc55f0fad 0x2992046c08d000a)))) (q (q (q (w 0x154465f408f8aaa 0x1f5e2a88b568aab 0x2c82532c551159d 0x24446624acf8aae) (w 0x2d2434d86769643 0x2d5e22c85768d37 0x143a5f9c2ab19c1 0x162c5094c118a2e)) (q (w 0x160c2d64a13935e 0x305e1cb8a989827 0x100260dc7b30b0d 0x16840e44c39882e) (w 0x327e2ce839f18c3 0x32ae2cf85a10ca1 0x17d22f9cc170be5 0x9a260bc5bd1886))) (q (q (w 0x32ee309861100c2 0x18e22d3c5a70bb1 0x1eaa65fc613195e 0x25c4004800d001e) (w 0x334e66985c4998b 0x45267ac681127d 0x182c3284cf78182 0x1ff45088b6a8c17)) (q (w 0x346623986649a2f 0x34764b8868112d9 0x3c3d586810ec5 0x1d8e68e8009001a) (w 0x24006800f03ed 0x3c0f84d1f8b3a 0x1a6625686989a47 0x2602692c44d1075))))) (q (q (q (q (w 0x1a044824d278d02 0x34ae25889b09a53 0x19d2696c5c90d51 0x122c5e24d2f8916) (w 0x4dc09a86d29a63 0x4de1fe8bc6826b 0x2b4a5e3cb730d65 0x1ada364cacb0d92)) (q (w 0x1f843334ad387be 0x17ce2f98cd09a67 0x1b02608c46b1821 0x1ff45cdc5011736) (w 0x34d64eb89bb0f32 0x16c236bc6d70d7d 0xec46114d378762 0x9e013889c9847))) (q (q (w 0xafc1834d399142 0xafc3a986669a77 0x275c503843c8ea7 0x1740308ad09a7b) (w 0x71c14f8bee9a7f 0x350e1be88469a83 0x2a0a6a2c55f1082 0x2112541c4b70222)) (q (w 0x2442b800d001e 0x324c1ad4d4790ae 0x1444285813308d6 0x3c00481f286b7) (w 0x352609c88729927 0x35226a5c5dd17c9 0x2b845e24d49829a 0x3dc072884e95c3)))) (q (q (q (w 0x3c00488ba9a9b 0x5344314d4f801a 0x155c6714d518286 0x221e2ab888699c7) (w 0x23ca6a9c13b10d9 0x39e6a6884901ce 0x353a008c00d0021 0x243af4d4f92aa)) (q (w 0x35564b0800d001e 0x261a6abc3db130d 0x16cc3ca4d5987b2 0x355c1d18b0d130e) (w 0x356e245850f15b6 0xc2252ac55f14a9 0x4e44e54d5d81ee 0x358662e84cc9abf))) (q (q (w 0x358e19581b90709 0xd541ab804d04b5 0x10a621486389acb 0x8cc6b3c2e503f5) (w 0x4240f94d698b36 0xcfc08a4d6b8202 0x35b60058005068a 0x150a6b7cb170829)) (q (w 0x35c60c3818300d2 0x35ce2d1859f0d5d 0xb5a504ca090705 0x6e444d4d758016) (w 0xcb45b84d7790b2 0xb4616886789af3 0x15f26bdc3b10875 0x28542814d7d83b2))))))) (q (q (q (q (q (q (w 0xa2414180a49aff 0x360e29287569b03 0x1fa26c2c3391875 0x2b644e14d878e42) (w 0x1494172878095b3 0x2b2c35f83850a52 0x14943ad4d898c3e 0x2d546c44d8b8a52)) (q (w 0x26ec3a187d30ffa 0x361c3464d898c3e 0xff430d4d8785ca 0x2db62748b6c9b1b) (w 0x2d8a6c1c5291b05 0x86a6c7c5bb07b2 0x327400f8d6503f2 0x271c3968d3b057e))) (q (q (w 0x364e00f821a9b23 0x1afa6cac253194d 0x60a350c6470d42 0x10343224d9780ca) (w 0x29ec556875b1b33 0x1a2c34483cb0e42 0x26943a886a90d5a 0x29e44e4874d1472)) (q (w 0x2cf43628b7b1432 0x180a6cdc5c9053a 0x13a45f34d9d8f96 0x82434d4d9f89c6) (w 0x2b1e5438ac69b43 0x1b1a6d1c49d08f9 0xa544cd4da58292 0x1ac62ee86b09b4f)))) (q (q (q (w 0x14426d4ca310bdd 0x154c2f74dab8a72 0x11244e24dad8382 0xc8c3598a309b5f) (w 0x6c0cf4db19b5a 0xd645c380f30612 0x362c37b872d138e 0xe1441184e90e86)) (q (w 0x24744a08a311442 0x154c47988b1126a 0x8746904db38382 0x52403f8a9e9a43) (w 0x1afc1ac819f04e6 0x1ff436f82bd05fe 0x1b14561899b0dba 0x24d448e8ba51376))) (q (q (w 0xc940e085531162 0x8bc1298dad1b6b 0x19fc6d986911166 0x97412988f31b62) (w 0x1c143144db19276 0x24fc15f8ac28c53 0x94c47985531b62 0x151e03d85469b63)) (q (w 0x4e44988dab10e1 0x1b7c1ac8133029a 0x19dc30781750d8a 0x36ae49d82531122) (w 0x15e409c81df10e1 0x1b041ac884f0a2e 0x1d0c3fe86df1ac6 0x94c47989bb0d8a))))) (q (q (q (q (w 0x24cc6d581750cfe 0x2b0a6d5c8911b62 0x24fc15f817504a6 0x36ae4798dab1b63) (w 0x2a8e3618aa3070d 0x36a60e085531b51 0x36ce683827d19a1 0x24f2686c61f1a19)) (q (w 0x154c6d48d0d06ba 0x118c32a4da984a6 0x6f430e882b1b6f 0x1d0c3e583850c06) (w 0x94c14689bb167a 0x94c686893d0b02 0x1ac45184db98b02 0x34346dc893d0646))) (q (q (w 0x22446d4893302ea 0x17dc2c6858104a6 0x36ee0ef85789b53 0x24246d58da90ced) (w 0xe141948db49b53 0x7042a989bb0e86 0x36f615288b29b6b 0x36d44794dbf8552)) (q (w 0x21c26e0c67f04a6 0x145c29c88230366 0x18402e84950a22 0x1a6c104826b0016) (w 0x36e2030cb490cfa 0x17dc518806102ea 0x36a46e089330cfe 0x18648488911b56)))) (q (q (q (w 0x26ec3fe828d0dad 0x9ae49b8af502ea 0x1ff46dcc1751375 0x371630f8dc38d7e) (w 0x184347826b127a 0x36ac4488dc11266 0x36c46d4867f1212 0xe0a030c90911e6)) (q (w 0x15041d1426b852a 0x15e450288710956 0x1d0c1c281ad0366 0x24cc49b81751376) (w 0x36a633c88911b5a 0xe1436081ad1861 0x5d44dd87430ffa 0x19fc4488dad1266))) (q (q (w 0x368465f4da99b52 0x5d46cd88209b43 0x36842c0858b1272 0x25045188da9127a) (w 0x366e4588935123a 0xd1432a862d1165 0x20ac3598b1308c6 0x358c1c2884f037a)) (q (w 0x26ec4108743052a 0x22446d6893302ea 0x1ff414a86d69b43 0x2bd40ba89bb1042) (w 0x24cc6d0867f0d1e 0x1b5e44889371b5a 0xa9430b84170ca9 0x179c45983a30c5a)))))) (q (q (q (q (q (w 0x1adc348868f0bd2 0x24dc36b83230d66 0x2a403388b28daf 0x2c4c1ef803d068a) (w 0x21c457386b30d5e 0x20ac42781ad0366 0xa5414f8d63070a 0x5d44dd88210e86)) (q (w 0x3686448893d126e 0x20ac0d6851716ad 0x1ff414f83850d82 0x5d44dd88210e86) (w 0x24cc6d0867f0d1e 0x24f444889371b5a 0x36861e585aa9043 0x1c6c2d682fd1ac9))) (q (q (w 0x189c30987050b02 0x1b7c4e486bf0c3a 0x26ec3628b3d0ffa 0x171c0ba83250652) (w 0xc8c35986b70cfe 0x24e436b893d1042 0x1b5e49d88b1126a 0x202c410c67f1b85)) (q (w 0x1b5c524858b0c3a 0x1b5e49d88f31b36 0x36426cdc7331939 0x13436887150e3a) (w 0xd541ab801f01da 0x1cb44e383051a76 0xfdc30b4d91857e 0x366c4044da98c56)))) (q (q (q (w 0x1fbc35f87530b52 0x24fc4a08a3119ea 0x6641ab475391e6 0x1cb44e389bb1a76) (w 0x17c20ccc93f057e 0x1abc58989891732 0x6b433f85170afe 0x1ff41c286bf0d86)) (q (w 0x36b449981990e86 0x1aca2f8c61d126e 0x1d4c2f883231042 0x24e42c786130c3a) (w 0x2f022f8c89111e6 0xe140ba873f0322 0x22c448e8d910e86 0x23cc49f82bf1122))) (q (q (w 0x1c1438d8d648ea7 0x70436f899b04de 0x237c49986c51586 0x35923f7c8b1126a) (w 0x160438d8667150a 0x187431386130e0a 0x19fc6dc87fd0d7e 0xc9435b86b314b2)) (q (w 0x1d4c1918a310652 0x22c449a85f10b4a 0x23cc49f82bf1276 0x145c2bf45f18dae) (w 0x1c6e29f84588daf 0x21c43a9c57d0af2 0x6f40d988219056 0x1d0c49dc385035a))))) (q (q (q (q (w 0x36b449981751376 0x27124a0c891126e 0xa8422985c71b42 0x24f43918d8b0ca2) (w 0x1c1436a861d0bf6 0x1afc36082951b12 0x1ff44e4899b04aa 0x26ec59e81c11b6a)) (q (w 0x24d448e88df1266 0x19522fdc9391162 0x24f457a85e91b7a 0x1ff435f861d0c3e) (w 0x17ec35b81751376 0x19dc5a4867f0d22 0x28c41968329064a 0x24dc2c689410646))) (q (q (w 0x224432d85f711e6 0x18746df8d068bf7 0xd7433f86910d7e 0x2df457286be950b) (w 0x1ff4542893d0c3e 0x24cc46f89bb0fa6 0x20ac22c8bb6950b 0x296430f8b4f053e)) (q (w 0x2a1435986b70d1e 0xc8c518832b109e 0x24dc2fd85a51282 0x24ca2fdc5f111e6) (w 0x6646d687431276 0x1df423d4199926e 0x199c33587070d0a 0x1f8412a8145029a)))) (q (q (q (w 0x24ee5bd8ac30e7e 0x664194832502ea 0x22c449a89390b06 0x23cc49f82bf1122) (w 0x1d0c0c883848333 0x5d44dd873f1782 0x23cc49f82bf1122 0xc2c00d8a749283)) (q (w 0x9540a28ba901e6 0x24ec0e0873304ae 0x24cc3628ac30e7e 0xafc458893511be) (w 0x296433f8dc49277 0xc8c51886b70d66 0x17ec0cc85a51282 0x18648480610be2))) (q (q (w 0x6f40d988211265 0x66649b81ad0382 0x17c633e8b490929 0x2e6a030c37d00c1) (w 0x1e022fdca3914a2 0x1b0420783cf0952 0x15b4361856f02f6 0x360c0fd48218a5a)) (q (w 0xcac55d8d6294b3 0x2aee479884f01ce 0xca41928297153d 0x66c1c2838701da) (w 0x1dc03986dd0e86 0xd5c58c873d138e 0x534517893095cb 0x24743a9882b15ca)))))))) (q (q (q (q (q (q (w 0x2d3e4588937126a 0x1b1a5cdc4590af9 0x1dc53a4cf581e6 0xc9436786c701e6) (w 0x266c6d6829b052e 0x2b940a281491b23 0x77446f89331056 0x22c449a891d03be)) (q (w 0x242403082b711e6 0x94c1494ae5835a 0x213c0738abc9b37 0x154c410484f91e6) (w 0x1b0428b8c8a9043 0xa7c33f868f127a 0x24cc0f1882b0d66 0x28c419683251042))) (q (q (w 0x1ff41c283870646 0x271c37a89fb0e86 0x21c409c83570e7a 0x24740d6884f15ca) (w 0x18415b88f3126e 0x2086484865b1122 0x1c8c49c8d890541 0x1fbc3828d91150a)) (q (w 0xca419281450292 0x1cfc1378a31065a 0x24744cd8ac31b5a 0x196c47988b1126a) (w 0x2d3a150c5530ac2 0xa82382c89102ea 0x24244488061056e 0x1c8e28b8b728543)))) (q (q (q (w 0xc8c51885790d66 0x271c3a187fd070a 0x1c14438813906ae 0xadc47982a11266) (w 0x2084484889100c2 0x1fba150c8910332 0x78c01f47059276 0x4b409586b907c6)) (q (w 0x2f410282ed0e0a 0xca419280070186 0xb6455d83231462 0xa8449f894105ba) (w 0x18415b88f31122 0x2a72030c37d1212 0x12a40568019079e 0x15bc3608411008a))) (q (q (w 0x5ec0ce819b0ada 0x1b744fd87fd02fa 0xd5c39e89c70dea 0x1162a981390a5a) (w 0x154c0a6851d0e61 0x4b62f486b6815b 0x118c2bf417d868e 0x4fe33f813e8543)) (q (w 0x2afa1e7c5e719c1 0x176a208c743138e 0x176e2d685b1079a 0x236a35cc4630af9) (w 0x5146d2406180c2 0x33d2382c6cf0deb 0x161c2d640ed81da 0x2086274856a8fdf))))) (q (q (q (q (w 0x20ae06e8323060d 0x7ec2c286830ccd 0x76c2be46838f62 0x22c60d6857c909f) (w 0x15ea479c1ad0af1 0x39c448457b88c6 0x14740a685fa9267 0x24ee2c58cd29273)) (q (w 0x24e60a68a271271 0x13c24a0c3ed1609 0x185a518c7090f1a 0x2b02542c2770506) (w 0x18c632a86570c62 0x18c455dc45b1a21 0x1841bc88da8c63 0x2b062c1866a957b))) (q (q (w 0x11862ef84610cad 0x15d23e2c7c50bb5 0xb4c53e4ae58a72 0x2d3e0f0857c94fb) (w 0x15e267ac05b0801 0x2bd42be4d1183c6 0xcf45524d898a7e 0x3646196886a867b)) (q (w 0x2f8a164c7290591 0x260a1b4c36906d6 0x1bac0ab436b8fae 0x17a448041578d9a) (w 0xe3c262472997c6 0x2d41644da18716 0x18bc30b42c983da 0x369619286ce8c5f)))) (q (q (q (w 0x36ae03e807f02ad 0x19ce33886731015 0xe9c26c8445146d 0x97e12f862e946f) (w 0x18be22584491071 0x21225f0c51d17c1 0x21025a0caab1682 0x36c625b80e701d6)) (q (w 0x324a6dac323185d 0x12ec2804c93801a 0xabc51e4db98f32 0x36e45ba4dbd855a) (w 0x25b26dccb1d13ae 0xcb44124dbf94da 0x17ac32b4dc1907a 0x370e28e882c8bd7))) (q (q (w 0x371643f813b1299 0x149e29585270eb5 0xe3c48f8acf1251 0x36e60a68db88a57) (w 0x1cfa6e3c7350675 0x165c3534dc9856e 0xcb42f74dcb8b36 0x373e451888b1b9b)) (q (w 0x23d26e8c5dd0d6d 0x2a72498c93101ee 0xd1468f4dd3828e 0x294420385029bab) (w 0x375e28d8b7b1386 0x426ecc43f0151 0x28f2008c009001e 0x5344774ddb85da)))))) (q (q (q (q (q (w 0x377e03481849bbb 0x2ee21580bb017d 0x2fe29d80d50309 0x295207ec6e701f9) (w 0x1e02373c38b071a 0x2ec0c44a5587a2 0x378615f873e8177 0x2dc36686eb02a5)) (q (w 0x72c0e8881a82a7 0x208622288208dd7 0x86628182190a01 0x378e1a286910d65) (w 0x1ab619684db0d59 0x220a6f2c0490da1 0xcb46624d919b22 0x3540984cc597c6))) (q (q (w 0x2400787a09bcf 0x3c3b34de9801a 0x19aa6f5c00d0012 0x283a6f6c2bf08e6) (w 0x283e46489671256 0x37be1b682850309 0xd9a6f8c1510da1 0x53c6f84df3987e)) (q (w 0x37d62378a9c9be3 0xfce0a583f30a09 0x92c6fbc2771925 0x37e62358ace8497) (w 0x19526fdc1b51695 0x4e440d4ceb99d6 0x73c42e4dfd904e 0x7040e788409bff)))) (q (q (q (w 0x3400488b69c03 0x25a46f548b7801e 0x22de4a388b69bd7 0x112c41e84ed1031) (w 0x42276c56d0ade 0x147427640119066 0x370c66f8be89c07 0x1952276c4ed1c06)) (q (w 0x107c2a14be98836 0x340048d2299bf 0x370e2e489cc9a47 0x3392701c449113d) (w 0x204c4394ce58c3e 0x187c5c14e059696 0x37a643c8de89c0f 0xe741fb8bf70789))) (q (q (w 0x217426e893c9c13 0x382e565894c89bb 0x18d431984211b01 0x10a614484288c67) (w 0x356a31ac1071505 0x7a46b44a838b3e 0x35a617d8db09ab7 0x35ea4dec39b1379)) (q (w 0x154c6fd4d7b8ab6 0xfce2ac83f29b63 0x2db22acc39f0c31 0x32ac53946198aa2) (w 0x26261cd898894e7 0x9622d3c5970b4d 0x16643e7425983d6 0x18a62cc86288f9f))))) (q (q (q (q (w 0x1d4a1e7c399079d 0x154c3984b6d83ba 0x1160da80448aa7 0x18c2398c1ed15d9) (w 0x155c69e46318416 0x1c062af870095db 0x208249cc54d1271 0x155c5ac45518aa2)) (q (w 0x18c615686309043 0x38222a6c54d17c1 0x155c10c4b5998fa 0x2f862ad8c228433) (w 0x2562611c27d1925 0x9c41aa4d3d8c3e 0x242c291886c9bf7 0x383628b8d109c13))) (q (q (w 0x6be44f81af10fd 0x2472707c44d1af5 0xa1c65f4e119b42 0x242426d890c9c27) (w 0x238e00188e29213 0x1d6a2f9c5f314e5 0x6bc42e4a738d12 0x38561d28c04835f)) (q (w 0x2d4270bc4690af9 0x35642be4e199c12 0x122c3974e1b99e2 0x387e5f386be9c3b) (w 0x1162710c48b0a15 0x31341d14af395e6 0x2426484891a989b 0x388e6a88d491125)))) (q (q (q (w 0x35ea712c1f3197d 0x73c4254e278892 0x36166c2885c9c53 0x52715c6810a99) (w 0x2e443904e2d86f2 0x23144948be69c5f 0x365e0ee8d969c63 0x60a6c6c2651b19)) (q (w 0x7044314e3383ba 0x70444d4e358396 0x38e60e087409c6f 0x37960fd80191bc9) (w 0x1ff44cd851d15b1 0x230c6714ad99376 0x12641cc87e69187 0x7b40f7866a8fcf))) (q (q (w 0x1f9e3f384cc9c77 0x1a6a560c4731581 0x7d60fb820103ea 0x19f2163c26f058d) (w 0x206271ec0c70192 0x1e8271fc1d1039e 0x2c342a14e418396 0x39160e088989c87)) (w 0x6fac4771be9 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(10,1425502),(19,1094501713648107550),(21,127008760782983),(24,8892398125847945208020),(28,7416311777694326096007),(34,247617326743437667335059791901),(37,827043686533885362014318592070),(48,117660227911766),(53,111611974123661),(58,123615100178945846850740230),(70,95668115996815),(71,12618090910408166268998),(73,8670987639222433071242),(78,277328793864097631546246447120),(86,29319808793396580555415574),(93,321263112565330333312722423503567937839244),(95,66196547657538609962229900),(103,8458230325794783707760594209972250),(107,21476352032),(115,963870386016215063),(118,117570471175457090184601610),(126,118477903405421912725274630),(130,716156463526002742),(140,53199119357155448965939336),(142,133605763907758),(150,136905372401833),(154,123615100178952994481725446),(155,1058466323049701515),(159,1666466566462398514),(169,1683603422718953213516427619811334),(171,1825580289944514897476308764278790),(172,6715331001493094449206),(175,707150362641645626),(177,12766097270135124099163),(179,175938572550176),(185,981886983952629915),(186,14362591327),(190,136905372278937),(204,117653515804703),(215,8855148809893817745441),(221,9003105606939157643476),(223,436897544447148049),(228,1062978719844090060),(248,91819019944070),(249,94018043199622),(250,1117026308049682566),(251,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(263,194621209362531),(268,7017998479299053705291418459914246),(269,1324114368224616454),(276,819750800968704134),(277,1765467132310904838),(278,1035927981128999046),(282,208915330392172),(288,127243279689435022388150280),(293,1049464069583937707),(300,30225285546889652440727562),(301,1342130966025822218),(303,1058458625931436205),(305,1058470170803527855),(307,1062978719843696715),(308,837765199746654346),(309,21476286520),(336,1085491220019675281),(344,797232803033186448),(345,131953275027600),(346,123709823377559),(354,11289668611578937106450),(355,2312442299146564760276648040136722),(356,282270278373146871828672757766),(358,118210789040295),(360,1099011913835569335),(363,837769598330101906),(364,1089973376620331187),(365,134704335896755),(366,1089973376620322962),(373,12685099164),(379,819754100241850514),(384,127558852821063),(390,4243233078744483151910),(392,1103507267192979656),(393,9187573055923731357870),(394,123708749971630),(395,16442441820),(414,6752323570481717518472),(421,136351858475181),(422,136351858475160),(423,120410080493651),(429,544759813427198308464242081834),(430,136905574195431),(435,1121528814205984976),(436,6973711533059362496566),(437,106394622792077815088644128),(439,5829855740962542395422),(440,75264561576133810768846992),(458,14794739153262386675778),(475,14020070494803673833564),(482,8929215044004330766538),(487,9187564041576979701936),(491,1504253958830006342),(505,12765628834200420605963),(506,12175328519691929477130),(520,1445718706264399898),(522,1558295504352436253),(526,1121530463943147701),(532,16108069005),(534,9187573052624927908041),(556,1026944424327389329),(560,1085494517279621265),(568,517970588104065111),(572,88518471417912),(573,12470404365078758055954),(574,12470512451469814947858),(575,12470512453668838203410),(587,120960977158219),(615,1013424273153032248),(617,8966171583096624423116),(622,8855401009271242760281),(624,9187523510829667803318),(630,871584749101188862989887586336),(659,123314123386407213708361757),(661,128657490935875),(674,123160135155868),(675,680095222927187985),(678,7785422939),(679,1585320400987529296),(680,1585333595798208585),(681,29319845686869884500394006),(682,1504264404458881038),(684,8892389116998885998797),(686,8296213655892576140887563882840074),(692,136905573933257),(701,1085491220019650705),(706,194620672491619),(707,194621209395299),(708,16242262243),(710,15705358563),(711,16242229475),(712,136355885326525),(723,297137347494716228791800496162),(735,1044962122311188519),(742,522480785271013458),(744,62871706699349633019265160),(747,13282160193960348811304),(748,13282196222757367775272),(749,891425031574052344718489354278),(754,9187528014429429596364),(757,1085481872895901865),(759,6308692000),(760,8966135553199758000274),(761,74962293200719305290121384),(762,1117024664621220008),(764,8412701696994047139994),(765,126039482614137331198418970),(773,8892389116999019921579),(780,1585333595798052896),(788,277331515939561726010775109666),(791,131951059804241),(792,1121528812594897041),(793,8855504637145870639246),(794,968361341193633816),(795,8892384613399460028624),(796,131957301805228),(823,10551929453568162258970),(825,1121529912039489715),(833,549957784193497929607120731413282958934050),(838,13724918087124272185396),(843,136355885498580),(844,134706416476340),(845,1117026313418735794),(848,114861530212025706394099760),(850,111225640025567413313937456),(854,13872496536165609562167),(856,1121530463808970936),(860,132506251952273),(866,3539038),(867,14351864145614343323654),(868,508965587939622960),(869,14499438098204019736582),(870,14647012050793696149510),(871,14315123789751604543522),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(875,123709018079325),(876,3449143),(877,3023169),(878,3514655),(879,3547451),(880,136905439977673),(882,3481873),(883,301758769300455438),(885,85771571437601),(887,3318043),(889,9187293788211378331784),(890,117570471193471488694116358),(891,3383583),(893,232749654376493142173167067150),(895,202317723664461),(896,17594266632209),(897,14499591230488700059682),(898,16616688732437931716369072554770653190),(899,14794739135668052885538),(900,14499591248083033849922),(901,3187043),(902,990912324880752787),(903,3186983),(905,1058466873409249419),(907,3186987),(908,3219787),(909,8412728729037775806609),(911,28411823012470417455759377),(912,15089945614031377539106),(913,25503375581),(914,1396182408629731366),(916,75264229273503114548084790),(917,3350835),(918,3383607),(919,126458267320520),(920,2028404386284037923462673126735878),(921,3547447),(923,3357699279667662995487),(924,3416379),(925,1288047087694594065),(927,51681006338074),(928,711649014735487006),(934,3547457),(935,1711543796972093472),(936,13208413754460270772294),(937,1026944420837302417),(938,3318091),(939,14942313105852063088706),(940,10551929453568162258958),(941,15052993570294320398402),(942,282280554205729115229634494482),(943,1035908187906162790),(944,454634856505791657618867499522093308493890),(945,9150675030637351862389),(947,1080944184179867760),(949,544999332492083225),(950,1085496168627699916),(952,132502963200081),(953,15905570908),(957,3187027),(960,297140974714950986839901093940),(962,12322906983029065572432),(963,1121529913046376658),(964,202317723664401),(968,175929981542441),(969,12322888963682014994439),(970,128108541436114),(971,60147527928094857838018574),(972,3514715),(974,2028478672963555933725056765018140),(976,702641815480746012),(980,1058466873409683661),(981,1116972981198831736),(983,1053922586415644778),(986,16617195862012337758510131421869432850),(987,14765654111),(988,299616552193190518950048956448),(989,129207783759947),(994,1010267275345448851108805279782),(995,3383659),(996,3416427),(997,3481963),(998,1085494518957547718),(999,277331515939597768003812868140),(1000,1090000867430719627),(1003,1585329197751697440),(1004,396364600662482975),(1005,109416789780668749611425866),(1007,3121523),(1008,3416435),(1009,3449203),(1011,73148498570861897797746822),(1013,71637378225854510466957447),(1015,108211921663782136115421222),(1016,10551960966121102950417),(1017,51681006272538),(1018,1117026313418997970),(1020,122408203798455938494070850),(1021,2842718),(1023,74962256293719262832951494),(1024,136905506611381),(1026,59379802308640),(1029,1121530463943147702),(1030,8966104026352293486731),(1031,136904701657257),(1032,118211795427475),(1033,10551947470165694996502),(1034,133605092409491),(1035,1094498968695120058),(1040,1558304301117038618),(1041,63777848885280),(1045,1396217599444312114),(1058,684627416971264024),(1063,123709018071185),(1075,1657386792460812368),(1076,1085495067505270953),(1091,1558304301049856026),(1092,1058472916629209118),(1106,86441553801713007995387935),(1107,1121523315976626377),(1109,819735405792378934),(1111,837749804301860922),(1112,15101198369),(1113,963869287847886934),(1115,981883686357368922),(1117,1008886590141939808),(1119,7822338331537795268742),(1121,1562807900677210182),(1123,1950141655537868850),(1125,14429634643),(1127,837771247530205330),(1129,1085489020191482032),(1131,851282596369686674),(1135,1835103),(1136,1026942225236975816),(1137,1338782651207984607975840436797446),(1138,4243016880121228558358),(1139,1094495670428213395),(1140,136904701190297),(1145,15101296673),(1156,9150593984536695742522),(1176,8043744286519219970071),(1177,7896026205551489368087),(1180,126042102344531422933901343),(1181,8966176092743229816966),(1184,12765628834750780629023),(1219,133605361377478),(1220,136905439715529),(1221,1504264404458881094),(1222,196819561537603),(1223,196819561537571),(1224,1089990971021205705),(1225,3383655),(1226,2629919),(1227,11843233051280771596310),(1228,9150621011627119288416),(1229,6308626464),(1230,19260637216),(1231,1558298803491651610),(1232,209460723580960),(1233,28411823012470417455759374),(1234,3449209),(1235,72846488431799447536992288),(1236,1445722008624889912),(1237,1441214006923829265),(1238,8264979067335235330075),(1239,1094503917638443206),(1240,75264561576132711257112776),(1241,1585320401054597151),(1242,13872496542763753201752),(1243,8486484160886587252763),(1244,2892063),(1245,3383390),(1246,1085496168560730313),(1247,544999332895195192),(1248,423388948615282714),(1249,436900847076114464),(1250,436900846807679008),(1251,3383611),(1252,3481959),(1253,86441664338046867269173273),(1254,544992735825428536),(1255,70124486732194071539032209),(1256,8892375605098747134086),(1257,3547423),(1258,9039999100585275711690),(1259,3506270),(1260,6937420966373282454330931436748870),(1261,1121514518809747640),(1262,118210788794503),(1263,10551947470165694996494),(1264,123155906691105),(1265,601707171482019217629267410998),(1266,614054529363309102598229131288),(1267,208915330334773),(1268,118211527385238),(1269,16711614581),(1270,2629947),(1271,3578934093467349237791),(1272,1044962122311065775),(1273,3468204076233776087054),(1274,3984933620767533563933),(1275,1080963972637270070),(1276,7674750867052342616200),(1277,3514721),(1278,2892097),(1279,436899197003104288),(1280,3481935),(1281,16711065657),(1282,132506252288160),(1283,3514703),(1284,59379802374192),(1285,25568870432),(1286,129758144315435),(1287,594245071879327059109264850984),(1288,3383643),(1289,8966176093294126874824),(1290,190769227186202),(1291,2580767),(1292,3440734),(1293,3579091739248066691104),(1294,14631485535),(1295,36574175444404037701009440),(1296,544999332492279840),(1297,2029367054479845957654),(1298,9150269637942418079766),(1299,172635338530842),(1300,3449175),(1301,2810143),(1302,3383639),(1303,123709756276893),(1304,2434136767347830231678982132613144),(1305,108207347069405839422177310),(1306,9150593984536427307062),(1307,436896997509955606),(1308,3416445),(1309,1117015865104793657),(1310,1026919683100868776),(1311,14315123807345938333762),(1312,16309330098),(1313,120410952876179),(1314,1062978718233223343),(1315,129206643695786),(1316,1094504467595583658),(1317,12618090910408166268950),(1318,3383631),(1319,2892111),(1320,3416411),(1321,14429085719),(1322,2434178864865653283477311055216692),(1323,14631157855),(1324,2028481148842970340620963707944994),(1325,1121529914053157077),(1326,11678236767),(1327,8929260079443331440723),(1328,13208413754460270542886),(1329,136350046027871),(1330,62128917282904),(1331,8633787858466026315806),(1332,8929278060856559296542),(1333,8634085096041432768608),(1334,16309330130),(1335,247615514018863101733507317766),(1336,132505111175335),(1337,123314898239734150616121410),(1338,423355959239426062),(1339,16711983288),(1340,3481969),(1341,299616854756740847033538379810),(1342,1094498968963309715),(1343,8892371089404626256008),(1344,614091710584585833374241325254),(1345,1094502817254269082),(1346,129206173704365),(1347,3383667),(1348,8892384587557446713513),(1349,833263249520951440),(1350,25568935968),(1351,21542895708),(1352,3121515),(1353,1630361895557636173),(1354,3039543),(1355,136904767873081),(1356,130307833036972),(1357,265743167696142362),(1358,2028448957264014187361744988487686),(1359,2028404384168011861222355525255174),(1360,1116979576859156510),(1361,14020966780405128331296),(1362,6789217058629136621704),(1363,1666398390298755122),(1364,8265127720761850642528),(1365,136349642858551),(1366,7708107967586952862389626926022690),(1367,118211594076231),(1368,25503309916),(1369,75264524642039040674856992),(1370,129207784136843),(1371,129207784038539),(1372,13651108582383788974135),(1373,1085492868750647441),(1374,14362820694),(1375,1414193508872806426),(1376,111829881547431942942285874),(1377,51681006338090),(1378,116009685147786),(1379,562165746292053944971454513336003915743298),(1380,131953073455153),(1381,208914793455708),(1382,13208990287230585815110),(1383,58830046847058),(1384,1094495120404332698),(1385,136903225057464),(1386,3449191),(1387,1026944424931451080),(1388,508960090515791904),(1389,120410617782426),(1390,128108205932745),(1391,74962293209726508034818248),(1392,8412710711340396249223),(1393,1121529363693338836),(1394,123709756670109),(1395,9187577558973267345608),(1396,1914089222441615402),(1397,15369715807),(1398,50032745693198),(1399,53332421574688),(1400,136354072559711),(1401,68917073721255861844885649),(1402,1085492869623087313),(1403,136905439903956),(1404,119858982019126),(1405,1013429777154179228),(1406,15369683039),(1407,117657408626704),(1408,134706416558269),(1409,131955757547615),(1410,12765561280205473407007),(1411,6678437513345541177480),(1412,1026942225773822109),(1413,133605361377430),(1414,133605831188693),(1415,1094498968963555482),(1416,1013430326775750810),(1417,16712106153),(1418,1094498968359362743),(1419,2842911),(1420,28411933701941508876410894),(1421,544998783139381304),(1422,436900847076180000),(1423,12322934004627232448586),(1424,837768498281513018),(1425,53332421525578),(1426,2028466291749516060052333485178886),(1427,1099011915513651410),(1428,157783878352922),(1429,1053963273782313164),(1430,29319698112917294823981078),(1431,3984920108869878431818),(1432,73752592532275843088703636),(1433,4280081525947692154912),(1434,1630365194696540234),(1435,1121528813870252208),(1436,12618090908207934595091),(1437,130306826453197),(1438,3473502),(1439,1053942375947018294),(1440,136351656902713),(1441,132502963167313),(1442,8412701700842472407194),(1443,74960116147105199498666038),(1444,133605831123122),(1445,86441664356061815668711446),(1446,68916704768357243251392650),(1447,123709018054801),(1448,208915330392156),(1449,1094503917571096746),(1450,13577312604388663763017),(1451,8412728728488221343889),(1452,8929282601847367581901),(1453,133604756594739),(1454,1414162721943052317),(1455,123709823754443),(1456,299615645683329272013247643682),(1457,1044962122311319752),(1458,299615645351238343489023918114),(1459,1657386792527921249),(1460,61057026490673648194666635),(1461,1558304301049438237),(1462,1026944420635943057),(1463,1914091971287842864),(1464,51680804995104),(1465,25503375452),(1466,423355959239458838),(1467,12507189738243388162054),(1468,3468397745861227175958),(1469,3407966),(1470,1657386792460812385),(1471,1445717609974202416),(1472,3121246),(1473,63778922938460),(1474,15101173963),(1475,123615100291544634567647238),(1476,571983915489858026226276548746),(1477,7785513054),(1478,4464634545523806421080),(1479,1094504467595583690),(1480,175929981050912),(1481,15906644173),(1482,62870046267194771252543623),(1483,1085496716369977517),(1484,1121530463809020113),(1485,1026944424326987921),(1486,127006881423399),(1487,1711543786435682336),(1488,1058469622188753101),(1489,3514711),(1490,28723388447),(1491,508965588745044048),(1492,29922832695026112912244742),(1493,1657386792527462417),(1494,282280555275775397087943393298),(1495,122407096840658888262115334),(1496,9187577560622870356153),(1497,240188780772685955332860796945),(1498,4243016879569727856662),(1499,123709018022033),(1500,145657470096019569166547312004427082432546),(1501,423370803921633306),(1502,1121529913046130869),(1503,62129588387932),(1504,423369154989801494),(1505,4464535452035131523097),(1506,14430126215),(1507,208923920891996),(1508,11437373169657520209951),(1509,1026944424931295389),(1510,75264524655623515829674192),(1511,262473513392650549699564290058),(1512,508965588073840688),(1513,1049465722005807314),(1514,120960977158227),(1515,136905574121529),(1516,1026944424058880157),(1517,990912328639324365),(1518,1094498419207758029),(1519,175925417476121),(1520,465561775529117575924051373723523234676770),(1521,819754099772031030),(1522,8560329705972183711912),(1523,279807395206457740615961870370),(1524,1085481873164558512),(1525,4169446097501708574802),(1526,940939013525358918276846411805),(1527,508963937866612768),(1528,19260702752),(1529,72846340947976033335107729),(1530,120960977551507),(1531,1080993118353596618),(1532,4169432579003828797472),(1533,6530692400876118867997),(1534,1044962122311000233),(1535,1630361895557619754),(1536,8966198612941531087050),(1537,74962366992199753001500882),(1538,14430027799),(1539,14429085767),(1540,247615514129584100224161562642),(1541,8670987648019666911370),(1542,544998782736465952),(1543,856755460423944312410004389962),(1544,120406858768467),(1545,13208386729564038815782),(1546,828762947891413043),(1547,9150666051479267508390),(1548,127008761233447),(1549,224308023345251),(1550,127008022716551),(1551,1121529363693338845),(1552,931039717331005828323848421448),(1553,1067478468093370536),(1554,13651113095330338922551),(1555,1085496718383489169),(1556,1657454962584191024),(1557,118211594150041),(1558,1666456664415027250),(1559,175933739171872),(1560,15100805213),(1561,287236849347453308771902996502),(1562,616564261504849560192244039702),(1563,132506990485680),(1564,119860794843274),(1565,175928370462745),(1566,1062978719844090057),(1567,1008921229120831632),(1568,66528171769948),(1569,127008761258150),(1570,8296332500252484392701897606357010),(1571,1089990971021230278),(1572,1089998118048161993),(1573,229256295506012),(1574,8523422700980582105292),(1575,1085494518957662409),(1576,2029358041783033077782),(1577,8966203116541158547657),(1578,118210789040281),(1579,127008023060630),(1580,132506990485703),(1581,118210788843673),(1582,98416425255046),(1583,127008022667399),(1584,1058471821681836236),(1585,27985281116),(1586,8966135548799832473746),(1587,9187568552323835527389),(1588,436900847076114463),(1589,208914994782253),(1590,9150679564477508763822),(1591,1094498968963571890),(1592,1711434385029013561),(1593,73450582456316567458594962),(1594,508965587134054432),(1595,916177787583101432530488442964),(1596,508965587133923345),(1597,70730278001252019729547402),(1598,1085496717980950733),(1599,8966180598543021744346),(1600,127008022642823),(1601,226503153811488),(1602,8523413684433464967302),(1603,981868288160776225),(1604,175925081907217),(1605,1085492869623152852),(1606,6789122481387425939603),(1607,8523422700980582056135),(1608,13651113095330943262802),(1609,1026919682631098536),(1610,129206173147179),(1611,129204025663563),(1612,15369437304),(1613,1878064824006098994),(1614,11437499272096421175334),(1615,15772459226),(1616,128107534688406),(1617,27649245216),(1618,1121528813870399654),(1619,1414162722278776874),(1620,1089990964712218714),(1621,16175112368),(1622,13651113095330943262770),(1623,129207784546474),(1624,1425566),(1625,1008885488952279121),(1626,1058469622188712090),(1627,8855274911783164182555),(1628,1085496717980573866),(1629,8707921672960638042284),(1630,187),(1631,1080993118353195178),(1632,827016490277817630130642173966),(1633,11031450212346624032774),(1634,9150404814659709632569),(1635,1562800753113382926),(1636,1035914781552861214),(1637,810742502202261534),(1638,1117026313418776754),(1639,130307833077932),(1640,1085496168627437740),(1641,1040455773099180166),(1642,1094503917571063974),(1643,1094503917638443174),(1644,995415378779332754),(1645,1053962723422060682),(1646,123159598211216),(1647,1008927827197329617),(1648,8892375604000980631728),(1649,1504261105521393734),(1650,8929278040516533821549),(1651,1089950282781990928),(1652,8486321992267675230262),(1653,1878133549724729436),(1654,247615514129579596624601300998),(1655,121510666248348),(1656,1013429776415981724),(1657,7933045807683017572498),(1658,119860459298959),(1659,6715326496793754263686),(1660,1085496717980590253),(1661,990912328102027403),(1662,1094498969366208720),(1663,13577348635934797389872),(1664,1085494518957547689),(1665,8892141388778314014750),(1666,7416311777694326096017),(1667,1121528814205984944),(1668,7490215850328657715346),(1669,1896078671618916402),(1670,508965588342390826),(1671,481936843349909530),(1672,123709823328401),(1673,3121495),(1674,73148498570861901959028936),(1675,1715930288007405597),(1676,13651113095330339184727),(1677,981871586695684126),(1678,136355684065397),(1679,124806650757288),(1680,1121523315976298665),(1681,1026919682631073959),(1682,1089950282312196177),(1683,1090003059340124272),(1684,1116992770998689846),(1685,616568195199875894981846343880),(1686,13872496542763753201720),(1687,1099011914909573335),(1688,133605361377415),(1689,1878064824006230066),(1690,8965919312239735300122),(1691,1612345298024849446),(1692,1040418382992457758),(1693,11437499272096421175318),(1694,1053965465691201632),(1695,1094495120404078731),(1696,508963937866457105),(1697,10671554584),(1698,10201325592),(1699,810742502202212376),(1700,981870484633411611),(1701,75264524642109965081100456),(1702,963853886832238615),(1703,1008905284121591904),(1704,711654509138894875),(1705,6862891406993494630427),(1706,1035926881885814886),(1707,1094502817254269129),(1708,1094495120404390089),(1709,1819518574713471015),(1710,11437373169657520111647),(1711,86441664356074460052430873),(1712,968389380619190406),(1713,175925551685657),(1714,11585897409256630927404),(1715,122105824769582096451960866),(1716,711652309847171095),(1717,968367938397724810),(1718,9187311814154826997899),(1719,1292583126337576989),(1720,4543799557155107736773363735101585),(1721,2040037),(1722,837769598330101899),(1723,1035914785915191329),(1724,544987235649716256),(1725,1504258906229702670),(1726,123709018071193),(1727,28413151371721600143802394),(1728,8744693534779314937998),(1729,14942313113000029519938),(1730,11806997154655686754401),(1731,2434178864865948503441732438204450),(1732,8892357587952934846621),(1733,15052993577442286829634),(1734,1058470171944280203),(1735,1044962122311319761),(1736,1116992773615460380),(1737,1324114368224616471),(1738,1414224295198384181),(1739,56825306493165181198278795),(1740,13577312604388730839117),(1741,792729752825872427),(1742,1914089222441812010),(1743,2454451369437538270945343481118754),(1744,1540282755446235158),(1745,12470512453119216607250),(1746,117269494108169190139822114),(1747,11879039008),(1748,1085496717511073962),(1749,1825580289944514910987658006249487),(1750,6510018591),(1751,508960090515767328),(1752,10551974491763392094230),(1753,75264524655624065786445995),(1754,175934277034016),(1755,1085497267669303441),(1756,240188780772735502077399400479),(1757,123709823361177),(1758,8892357563211104788625),(1759,15369650290),(1760,1116992772810154000),(1761,4464621029226762141752),(1762,8855419025868774957083),(1763,118479157797546218477649944),(1764,98412599402522),(1765,206716307021912),(1766,66526762164256),(1767,9150404802559846121502),(1768,136905372786872),(1769,136128068440738034159215693611858126782470),(1770,9187500967539139477657),(1771,3579091738697572548634),(1772,6493974569610130817105),(1773,1103507265045233832),(1774,6863008500583537827867),(1775,66498483964537087903039633),(1776,517965638153986074),(1777,136905506594969),(1778,16616688715104353277841031299877453839),(1779,7859141725703172726920),(1780,810742502202245148),(1781,1080962878159519856),(1782,111829881506892948957519927),(1783,544750745893543643508466991252),(1784,122407096840672632358789126),(1785,616566986052654815771297906832),(1786,19109680895795185690677187267669344262),(1787,1026919682966642856),(1788,116005658132571),(1789,1414190210337882157),(1790,6862891436128740794384),(1791,1080947480969617441),(1792,86871619936289),(1793,1080950778497736734),(1794,708167594684214036332414230550),(1795,522479686363365468),(1796,981886983817895994),(1797,14020606479783776976986),(1798,123705326968925),(1799,12322934004626560786446),(1800,1540348726613663766),(1801,8855504637700055998634),(1802,14428987415),(1803,8855450577460352254096),(1804,114855996481561209680584762),(1805,8966131047949990625436),(1806,1094501167986827464),(1807,7707602885632002750736850020007970),(1808,1094495670428688586),(1809,981871590654828571),(1810,72544220164500477556375686),(1811,12322934004627232448526),(1812,837753100084658209),(1813,66528171794523),(1814,1499230),(1815,1012731670665631262775934468128),(1816,579390094561829717740479741992),(1817,56825306493165181198278796),(1818,86871888371745),(1819,1035914782559707169),(1820,5829828728713110102049),(1821,203417369329699),(1822,133605830647955),(1823,83572548182049),(1824,5756041752418271895585),(1825,8966135556498762973388),(1826,125904685375521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2af249cc7391271 0x322c4d84e478ab6 0x157c4494e4991be 0x157c44c4e4b8aae) (w 0x393e2af889a9c9b 0x227a728c37914b9 0xdec7284e538abe 0x39562af88409ca3)) (q (w 0x1e2272bc5571291 0x155c4a64e598b92 0x39762ab882c9cb7 0x1d02654c5571951) (w 0x1adc3fa4e5f8abe 0x39862458a83161e 0x2fe62e4833917f1 0x19f2731c68f15cd))) (q (q (w 0x3242732c2d3091e 0x264c5438751180e 0x301e1db85830ffa 0x2272733c3f90a15) (w 0x157c4504e698abe 0x39b6240872e9cd7 0x3242603c681180d 0x208a3efc6bd0fbe)) (q (w 0x7346734e6f8672 0x172419c8bf90d52 0x12be25781289ce3 0x39c4354829f19cd) (w 0xf12738c5c90672 0x11a220dc39d0836 0x16843274e739312 0xf6c1e14e758b3e)))) (q (q (q (w 0x39e62ab890a9cef 0x223273dce6d15e9 0x399c5954e7d8abe 0x39fe2ab88729ccf) (w 0x142a740c55f1039 0x222a741cb2b07fa 0x31ea2afce510abe 0x16fa63dc00b0182)) (q (w 0x2a3435f45bf8b8e 0x2f6e5ed8b2a951b 0x394c734843f18f1 0x120422c8e8115ea) (w 0x237c726817517b6 0x1edc46f8579035a 0xefc01785c49d0b 0x30472f4e879902))) (q (q (w 0x1334744c50f1d06 0x115c57a8481178a 0x3a2e726817511be 0x2f142668ba11d11) (w 0xd6a5d0c17511be 0x237c20b8b93141a 0x2836196855e86b7 0xe8c3f288c713d1)) (q (w 0x1a0415f835b154e 0x39f41ba8a5c86b7 0x298c506835b118f 0x1204235855f1cd6) (w 0x39340ba8e851742 0xa7c5114a5d8f6e 0x77c06e82bf1caa 0xd940b88c811cfa))))) (q (q (q (q (w 0x26c430b805d03e6 0x262420b8b93196a 0x11647408a5d1ce6 0x394c5d0848d0902) (w 0x237c2bc81ad1d16 0x157c7358e4d02ea 0x33ca511ce850f6e 0x394428784cd0182)) (q (w 0x288e5118e4a94bb 0x297426681011cbd 0x143c285805f1a62 0x288e0ba8a230916) (w 0x24ca52ecbdb0ae9 0x122c52e49339ad2 0x288c7254a5d91be 0x187c3ef8e4e9447))) (q (q (w 0x394c235867f0bc6 0x1b844ed86b30d6e 0x288c28b8a0d14c6 0x1aa25d0c3231cd6) (w 0x1ccc4d283090b7e 0xedc06e88091006 0x26f41dc8e5309a2 0x157c511851711be)) (q (w 0x1db22dfc6811cd2 0x237c51185370f2a 0x1aa42e3876c9ad3 0x11ac6488a870fda) (w 0x145c6038e531ad2 0x288c46f86810a6e 0xe8c2df8e691c9e 0x288c29b8e4d0a6a)))) (q (q (q (w 0xa545044c9191be 0x82403680a31ad3 0x145c72881e50692 0x288c46f85390a6e) (w 0x48c08a80050052 0x12343ef867f0d66 0x17b430f8e4f08d6 0x178c3ca8ca107c6)) (q (w 0x298c3708ae31ca6 0x145c728857d1922 0x39a45d085891cd6 0x14dc72685350746) (w 0x2fda051ca2311be 0x1adc28385e30b1e 0x283453186e113b6 0x288c29a85370746))) (q (q (w 0xc8c0518e4d11be 0xa3c012822887c7 0x195c2e183e514e2 0x2e7435440258bbe) (w 0x2a1c39987ed0612 0x2fdc2c086650fca 0x11ac28380dd004a 0x39441dc84c909a2)) (q (w 0xa544d086bc87cb 0x1e5462c89d10c3a 0x17b60d684c9178a 0x1aa42e38c2f0cad) (w 0x2024401874d134a 0x141c308861d0d7a 0x15f40d685170bda 0x14d41d1868107ca)))))) (q (q (q (q (q (w 0x157c46f85371c9a 0x34ec46345ed9446 0x2fdc28384cd01ba 0x1fdc3998a230abe) (w 0x17b472985c90d52 0x157c1f28e4f0b1e 0x393429a85370746 0x237c34083e30146)) (q (w 0x2fda1f1ce6b1446 0x178c3ca858f0a0e 0xf8c53186e115c6 0x288c29a85370746) (w 0x28e0518e4d11be 0x30c4ed812319e5 0x13347288c6f0fea 0x14d429b83a31c36))) (q (q (w 0x288c29c848b14da 0x283450443e391be 0x33cc09186b714c6 0x182414a8ad10182) (w 0x394462c86570c3a 0x386c6ab84cd0a2e 0xee41f1858d0a72 0x14d429b83a3130e)) (q (w 0x122c53688df1446 0x2d6c35441238146 0x264c39987ed060e 0x28342e487510f7a) (w 0x19fc41143e58abe 0x1abc35ec3230bdb 0xf9453189db0f7b 0xf8c2c081231ca6)))) (q (q (q (w 0x14e428b8e1b035a 0xe946ab84cd01ba 0xe8c4c383b91c9e 0x237c51185350a6e) (w 0x28e051848b14da 0x48e73585890b7d 0x2fdc10885811865 0x157c51181230b86)) (q (w 0x39ac34084c908d6 0x301c5fb8e688247 0xcb40918e4f0b1e 0x132406e8a630a0e) (w 0x39ac28b89e91312 0xf7c57a8e530abe 0x14d429b83a307b2 0x28c72688df1446))) (q (q (w 0x356453683a28247 0x14dc05181230916 0x5d446f8a230a6a 0x48e6958ae68147) (w 0x694051c0a31c95 0x28821f1c51102eb 0x2fe21f2c1ad1a4e 0x21242afc29f089a)) (q (w 0x240448288fd104a 0x28c0ed81ad1ca2 0xdf452b45bf91be 0x1fde30f8e308fbf) (w 0x1d24226829f16dd 0x200e510838519ce 0x2882463c1c71031 0x264e68e8879038a))))) (q (q (q (q (w 0x187c4d0c5571295 0x35f45a049d19cb6 0x28260518e5111be 0x6b45108ce51005) (w 0x283646f80a303b6 0x31dc4be43e587ca 0x1c2c3bd861f0b0a 0x1a7c2e48a3f151a)) (q (w 0x34943224a218b2e 0x288e3548ce50d02 0x2dfa510c9291441 0x26ae14f89ab089a) (w 0x21fc40d883f10fa 0x298e0d1850e94af 0x168c6978d1d099d 0x14dc29a83a30b3a))) (q (q (w 0x282446f87b70a2e 0x1a7c3c48ce68a6f 0x76c0d68803151a 0x1332401c8df0146) (w 0x2d82504c0a314c6 0x155c3c4891f116a 0x396c57886890d16 0x4f40a086c694c7)) (q (w 0x47415288b7019e 0x7ec01a82410426 0x22d44a5890b0c46 0x237c51f87570aae) (w 0x1d1c2958e5115f2 0x1b0c4e888230b36 0x39fc1c287451472 0xddc2f082eb052a)))) (q (q (q (w 0xd343278adf0caa 0x1a2c34481db1cba 0x18844e8861d1952 0x1d1451c86c31342) (w 0x7646a284ef070a 0x2f64411869f0146 0x6b43db851715d6 0x2be419688df0afa)) (q (w 0x269c29b8af11ca2 0x28e4361861d13a2 0x15f40d683850e8a 0x394457c832d11be) (w 0x1edc28b853715e2 0x31fc56f8a62806b 0x28e453c86c30c3a 0x208c72e87450e92))) (q (q (w 0x15f40d681db070a 0x394457c832d0146 0x237c3db851715e2 0xd601a853715d6) (w 0x145c01a8ca9099d 0x2be4578832d0f6e 0xd672888df0a6e 0x15d2067c39d09a5)) (q (w 0xd457e8a1d15ae 0x156c030403591be 0x7140e6881a8427 0x7645a083848483) (w 0x28c72888df035a 0x134e0868814899f 0x231c41f45378146 0x20e40e6885c8f6f))))))) (q (q (q (q (q (q (w 0x26866738822918f 0x38920fac53703e9 0x69c268453783fe 0x28a4d3c0a30772) (w 0x155c4a747df8fbe 0x1b2614f86c88aaf 0x20d44ba8973089a 0x298e69386c093a3)) (q (w 0x1d2451c8a791cb2 0x20f2538c3890e8a 0x69c6504ae39342 0x26825b7c0a316b7) (w 0x23b45648e6114e2 0x6b41be81a513a2 0x28c0ec8b4103b6 0x18dc2c68e5111be))) (q (q (w 0x7641a6839b16de 0x269c28b8e510146 0xd43ef88df0aea 0x18746b48656834b) (w 0x141c2c7861117ee 0x2dbc0d384cd1616 0x394405181d91682 0x237c2ba89a70a2e)) (q (w 0xd63ef81a5006a 0x14da0d2c3bb0995 0xd42be44cb83ee 0xddc109403591be) (w 0x156e2ad88708a6f 0x284053828100d9 0x21c61bb80a280db 0xd40518e510a6d)))) (q (q (q (w 0x14de14f8baa806b 0xddc7288b0b0425 0x26863ef80a3034e 0x1ada4e8cc8f130d) (w 0x11346a047bd8f7a 0xd2453b4a719606 0x2b5a581c20d040e 0x1f7c5818c1f16b6)) (q (w 0x394446f80a303b2 0x2b5c3708a7096b7 0x171c5ad855b15fe 0x75c7288b03183e) (w 0x1f7c05181d903b6 0x15d44d0803511be 0x2b2c48b403591be 0xd42be455b922a))) (q (q (w 0xdf4051403591be 0x29c62bc88de9343 0x15e257fcc1d0145 0x2c0e05188df03b2) (w 0x296c5adc4830e5d 0x1a541a486b696df 0x2dfe1ae880f0bba 0x31d25cecbcb0af1)) (q (w 0x2e8614f8035087e 0x2eae57a848117b5 0x237c3ef80350ae6 0x122c73381f497b3) (w 0x1f7c01a88df0ae6 0x384074807497f3 0xa6c11f8a25012a 0x1d6c3e185d7046e))))) (q (q (q (q (w 0x139c35485310eae 0xf946938a6309de 0x1d2451c89a50dca 0x217426787450e8e) (w 0x2324495896710fe 0x10fc5ec89011306 0x7645a081d7035a 0x2fe42d28e510146)) (q (w 0x1d646f803515fe 0x76c03a8bab1071 0x28c3ef80350ae6 0x34c45fc407591be) (w 0x117473d42378fbe 0x2b1a11fc03511be 0x139c41187430a62 0x349c267858309de))) (q (q (w 0x21744c0897507ca 0x260c495896710fe 0x1f7c27a8075047e 0x2d040eb81ad096e) (w 0x394446f80a303b2 0x2eac4bd4075846e 0x1f7c01a857300ea 0xdf45f2407591be)) (q (w 0x1df463b858312c2 0x1d0c2778395150e 0x133c4c9852f0a62 0x347443c88571046) (w 0x24944b8896512da 0x1d410385930b3e 0x7645a082370b12 0x394446f81ad03ae)))) (q (q (q (w 0x12dc3ef84f50146 0x122c56b8bda80eb 0x1f7c01a88df1ab2 0x8fe56b8578846f) (w 0xf9601a88df08ba 0x20e43abc1c71045 0x14d429c845910fe 0x264e01a88df0a2e)) (q (w 0x260c1968d2714e2 0x8dc72883e51202 0x21e21f2c0750fbe 0x237c28b85390eae) (w 0x118c68e88330af2 0x82c4b48cc51a5e 0x8342ce82070b46 0x394446f807507ca))) (q (q (w 0x132203ac7df006a 0x31e44be43e587b2 0x14bc51047579076 0x2d442e986250c3e) (w 0x13d45118a0d1006 0x75c52b81ad0fbe 0x237c05181db03b2 0x2e8441e452f8c76)) (q (w 0x10fc3ab852f12fe 0x1d0c54381ad006a 0x1d1c4d287451472 0x2d04267874914f2) (w 0x28c0ed81d91ca2 0x133e03a84b711be 0x20ec4be89ab10bd 0x26ac340897e8a5f)))))) (q (q (q (q (q (w 0x9042978ae31046 0xf6462d8d451682 0x14d429c8ad708b2 0x28c72888df0a2e) (w 0x8dc03a87df006a 0x1d611b84cf14e2 0xe6c1cf837d0629 0x1d605188df00ea)) (q (w 0xd456b8d591311 0xe8a11bc8df1ae6 0x14345c2846916fe 0x394439784cd0346) (w 0x76c5818d73006a 0x237c05182370af2 0x105c1f185788347 0x68c2408d730746))) (q (q (w 0x29742c480351312 0x237c03a87df046e 0x68e4b483a280eb 0x84a18ac6db0705) (w 0x33a03ace5100ea 0x21c403a439b95ae 0xf8e593872e80eb 0x12ac2588e6f1952)) (q (w 0x118c57a8bcb0482 0x237c28b807508ba 0x11a65758a1d006a 0x152425584b107c5) (w 0x237c2b9807519e2 0xf8e50e8035083e 0x26bc0e6855f1cad 0x117c1ef83d91cba)))) (q (q (q (w 0xd446f83e31796 0x3972267caeb00ea 0x7140e68e7f0e36 0x396c2678ca91046) (w 0x145c01a88df08d2 0x394457c833115d6 0x3564109446995e2 0x237c01a8e5115ae)) (q (w 0x168c6978afc899f 0x264a267c4cf0b3a 0x14d457a89831a4e 0x2352297c03511be) (w 0xacc128821118a2 0xbe44d082611926 0x185c16e80d903e6 0x141c24680dd0222))) (q (q (w 0x28c72884c913d2 0xf641ef8af500ea 0x11641208ad707c2 0x237c29c80350a6a) (w 0xa7c53c8c291a8a 0x9041c28ae30e92 0xd421f84590a5e 0xd345a08d450a2e)) (q (w 0x1a5c29c82eb1ca2 0x39ba06cc8df0a6a 0x25c468e8879038a 0x145c2678e4701b2) (w 0x237c6a284690a72 0x1abc0e685ec81b3 0x117c1ef832b1cba 0xd428b83e31796))))) (q (q (q (q (w 0x394457c8aeb11be 0x133406e8bb484c3 0x2f2c1d18e7f0956 0x39e413085571322) (w 0x394450e8aeb15f2 0x98601a841f11be 0x36413082371c8d 0x34c40fa40d99a8a)) (q (w 0x84c03a8e2107fa 0x7d672880d90fbe 0x3944480835b1301 0xd403a88df15ea) (w 0x5d465a83a2846f 0x120403a88df134e 0x39c41ad897682eb 0x28c0ed843f046e))) (q (q (w 0x6b41c28747134a 0x28240ba848108d6 0x8de03a88df006a 0xafc64e85a90cd5) (w 0x261444189831a82 0x16fc11b8979107a 0x11ac2408af502ea 0x3643ef843f1412)) (q (w 0x76c0eb81f51c8e 0x1cb446f80350146 0x6b41c28743150e 0x25a11bce511682) (w 0xc2414b82750236 0x161473885a90f9e 0x1aa4385877b18ee 0x26943728413147e)))) (q (q (q (w 0x139c277872d150e 0x1d1c3a48823151a 0xe143408c0d0e86 0x243c48388271232) (w 0x10fc11b891b11de 0x13d403a85f7006a 0x7d472384b70fbe 0x76c0d68e511682)) (q (w 0x237c2bc88df0146 0x504369409781b2 0x3840748a9b0eb6 0x21e427384ef0826) (w 0x1dac4118a8d11ca 0x28c46f81ad03ae 0xafc49288bd0b26 0x25b42bc8e5111f6))) (q (q (w 0x25c4b88d1d1222 0x7d472888df1682 0x2f54553409781b2 0x1d0c54d8a870266) (w 0x2d042bc81ad070a 0x212415f886111be 0x25c425885f1ca2 0x25e06c87df03ea)) (q (w 0x237c2458a090af1 0x1f7c06c8e510426 0x5d42408e4881c3 0xd42bc89891412) (w 0x3846b98e4711be 0xddc06c87df012e 0x2fbc48040978146 0x386581809681b3)))))))) (q (q (q (q (q (q (q (w 0x2b5c2ce85a10c21 0x38461589e90a0e 0xd405188df020e 0x36a01ac075012e) (w 0x1d6094812f05e2 0x21c43ef80351c8d 0x25e12087b6806b 0x28e42581c510d9)) (q (w 0x242c48a88c31041 0x38620c83fe81b7 0x1404074ce0b1295 0x46e01a8a3914a2) (w 0x13420bac0351b9d 0x2a8a014c02d0052 0x1bdc3a186f91472 0x6f40d9881a805b))) (q (q (w 0x21b409d80da83eb 0x20b206dc88d1216 0xd45bc8a7500f6 0x23ec07288568427) (w 0x224c567889c846f 0xd40a685008483 0x394195871e84c3 0x7844258827053e)) (q (w 0x9d601a81ad03be 0x37423582130481 0x2f2c1ed8ca10992 0x15cc0f08e750c6e) (w 0x2082159c517035a 0x5341f6807b198e 0x251c44c89651066 0xd421f8af508c6)))) (q (q (q (w 0xb74159857c85bb 0x209a159c53f0a2e 0x6b40f08ca10a8e 0x14fc57a8a050c6e) (w 0xd44888bcb111a 0x23dc6bc895e85d7 0xe1c3a589fb09da 0x33ac3a242f9806a)) (q (w 0x2d0417c8385052a 0x20dc22589fe85f3 0xa41e1434d92b2 0xd36567834c86b7) (w 0x25621f1ccdd19bd 0x32cc36443ff8382 0x11a64ad8959105e 0x133e0e88acb1071))) (q (q (w 0x20da273c1d11059 0x232c08d44ed83a2 0x704449411b81ba 0x151e1ff889c8a5f) (w 0x1cec00a82ab1059 0xd44498d49005a 0x224c0d98872805b 0x157e0d9887c8aaf)) (q (w 0x35fa2c9c1b9107d 0x2efa2dfc0350286 0xd458e45ed806a 0x25344a0889e8d2f) (w 0x21b468b855a8d93 0x372469a46db922a 0x2c342a446e5806a 0x1c2e63f858b084a))))) (q (q (q (q (w 0x5238dc1430dc9 0x1d2601a871f86fa 0x1d2428b8d510dc9 0x1dae6e688f48eaf) (w 0x19523dbc03512a2 0xb742a4802d1726 0x541bc87b716de 0x1d5c44988730366)) (q (w 0xd428b874919de 0x347c19f837e805b 0x19b413b828d0d66 0x184430b86550bd2) (w 0x2e4c20c855915be 0x2bec2a48573073e 0xb4385872f0956 0xb63a4835119de))) (q (q (w 0xd46b180e5132d 0x2f2c6d383ce84ef 0xb7601a889902ea 0x145c19fc14d0dc9) (w 0x15ce2ce8c608ab3 0xde40d6855905b9 0x84a16ecbcb140a 0x224c42888f501ca)) (q (w 0x77c0d6837905ba 0x15cc5e58a0503c2 0x289c2fd42138a82 0xacc1098cb085bb) (w 0x266a016c02d0e92 0xe642a14213806a 0xa5450542b3872e 0xa5410945598d82)))) (q (q (q (w 0x13b627689588ae7 0x2c8a2fdc69106b9 0x734417475788d6 0x19523efce3f10a6) (w 0x15ce20f84250ae6 0x40463248038a86 0x21c626484cd0b66 0x145c23587fb04c1)) (q (w 0x21c439748c3806a 0x145c0ba82f91186 0x27841f182b306a2 0xd3217cc749005a) (w 0x150c2128655052a 0x16343978b0d08d6 0x18dc15982f9179a 0x145c3a489e11cea))) (q (q (w 0x270a17cc02d07c6 0xbe44a1882d0896 0x1d2401689e10a2e 0xd400a8379006a) (w 0xd3619f817485f3 0x21c628b8e75179a 0x107c2a18a5b0699 0x200a1a6c51710e2)) (q (w 0xd361a6858d161a 0xd34401c0351c59 0x31c21a6c02d0e92 0x2dec58e8dad1472) (w 0xaac6584871806a 0x107c21286551187 0x2acc2c68b0d0a86 0x250c449887112a2)))))) (q (q (q (q (q (w 0xb43a48517069a 0x19521a6c03505f2 0x1dce01a85170ee6 0x18042a886211759) (w 0x9043e489fb029e 0x228c5bd89d70dca 0x126c5868a5b0b02 0x145c3b9841f0a86)) (q (w 0xfb444b88950cb6 0x12dc1558035113a 0x13323b9c749005a 0x1dcc1bf810b1bf2) (w 0x145c44a889d1c02 0x1d241a682f906a2 0x12ac2a14773805a 0x187432a8679083e))) (q (q (w 0x1b0c15582b70cfe 0x1ff400a83570d82 0x20843cd8a110dbe 0xd428b83ff029a) (w 0x340c5de837e87ff 0x109432a8adf0556 0x16345868543083e 0xd441ff88990ee6)) (q (w 0x1d241a682f90566 0x14bc4a142f9805a 0xb41a682f907ff 0x109472142f98e92) (w 0x1e921a6cc7f0b16 0x27fc2b7829519d6 0xd444a881d0896 0x1b7c51386788ee7)))) (q (q (q (w 0x150c40484ab0962 0x145c30e84250d86 0x1d144e382dc8f37 0x195414a83870e86) (w 0xf8c3b9814d0f36 0x5d216ec0350a2e 0x1e021f1c0351c5a 0x12942208445173e)) (q (w 0x2bbc4e1874d1472 0xd43628b7b0a9a 0x17a43168cca8ee7 0x1dca3d2c6570caa) (w 0x225444783e30d3a 0x1cba1f1c65b0a2e 0x107c2a188cb8956 0xb415988c30caa))) (q (q (w 0xf8c0a6879b0e92 0xbe41a6874905ba 0x8c454f42dd805a 0xe0c2d683b504e6) (w 0x1a7c35185810b56 0x10fc20f856b0392 0x1a2c361861d15be 0x27ec56a8151029e)) (q (w 0x1b942a6874d1472 0x1b145bd89d71432 0x223c44b85171146 0xd444d8899110a) (w 0x340c400837e876b 0x33d414943e38556 0x107c12e82110c2e 0x160432a8ccb0b5a))))) (q (q (q (q (w 0x202c30e83450b8e 0x1b0c35986af1626 0x153451c8ad50cfe 0x145c1bc8b7b1432) (w 0xd41a6889b112a 0x150c20f87a484bb 0x1cbc1bf84ab1002 0x38041da83e304ba)) (q (w 0xd341598351112a 0x1d2416e89e105f2 0x97628b833f005a 0x36b451c8323178d) (w 0x234a16ec03516f6 0xb744a842f9883e 0x250c449852f10e2 0xb43a4851704ba))) (q (q (w 0x53450a8260805b 0x2f3452d8cde84bb 0xd4687895885bb 0x106454282f8868b) (w 0x266c1be8ac886a3 0x20445f43b5806a 0x13440d58c810772 0x3644083853f0a82)) (q (w 0xed40ed837b1682 0x4cc362874d070a 0x145c01686e50286 0x21f20edc03509a6) (w 0x20da1dac87f0bda 0x231c1c185ed053e 0xd4362874d1682 0x13441dc8e1687c7)))) (q (q (q (w 0xf8e0d683e3020e 0x11640d185ed12c9 0xdec1f1857d08be 0x150429f81db035a) (w 0xb43728143076a 0x17b444e41a38a2e 0xb428b81a3113e 0x76e5368c4c8347)) (q (w 0x68a1f1c03517d5 0x2ab20d1c517067e 0x25ec4bf8bcb078e 0xfb44b288c512c6) (w 0x50c27f83b5071a 0x1b943a68a511472 0xd428b86c516f6 0x163458687f508d6))) (q (q (w 0x3a20a1c02d0346 0x145c0a181a39702 0x13b20a1c035005a 0x11a431789c3099e) (w 0xcfe01a8b7b1472 0x11ac4ad8c2b1bfd 0x2ab2234cacf0c3e 0x23144bd897f0aa2)) (q (w 0x133e361859912b2 0x227c4c18c2b1b09 0x2b3c30f846b12b6 0x53429586c3099e) (w 0x1b943a68a3913f6 0xd43628b7b13ae 0x145c0a181a30a2e 0x1b220a1c035005a))))))) (q (q (q (q (q (q (w 0x103c60741a38bda 0xe0c13987cf0816 0x227c1bd8901065a 0x1b041e3814d0d12) (w 0x21fc5e586e50d86 0x50c2fb89691256 0x1b143a685170e36 0x281c5bd8a3914a2)) (q (w 0x102e01a802d13ae 0x16bc43582171751 0x1a2c1d4837b0b56 0x5440a78d510c4e) (w 0x1b0c3608aad0b92 0x21bc3c8887b0dca 0x50c385887710ca 0x1b143a685170e36))) (q (q (w 0x286456a8b7b1472 0x2f9a0a8c0350816 0x249c4608bcb078e 0x161c3a844cf92c2) (w 0x2ab436a83a90f66 0x133c2e4898f131a 0x189c2cc85170f22 0x1874345868918fe)) (q (w 0x196c28b86c30d82 0x28e4362874d0bee 0xd450c8ad516f6 0x300c0b18c00899f) (w 0x133c0a14163806a 0x15f20a8c1510816 0x359a205c1d708be 0x1e4c1c1823d1be2)))) (q (q (q (w 0x20f414f844d0f12 0x189c4bc88a30816 0x1b0c3608163029a 0x2f2c29f85410dca) (w 0x24bc4b789831106 0x1f4c0a8897111a2 0x1d345288a39140e 0x2dec4eb89bb0e36)) (q (w 0xb40a185170d8a 0xd6c0d54151806a 0x41c0e9816389a2 0xd6e4ad889f1b0a) (w 0x2304205c55114f5 0x85c53044cf92ae 0x15441d48df111ee 0x17244c78a7b03f6))) (q (q (w 0x11ac27f838d099e 0x1a2c2cc837b0e5e 0x102a267c0350c4e 0x133c44a888f110a) (w 0x5341ad8791029a 0x1b9436186c10266 0x28e452886c50e9a 0x2b544eb89fb16f6)) (q (w 0x58a1adc0351432 0x4cc4518861020e 0x1b9449c81ad039e 0x260c01a8b7b15b2) (w 0xacc1a6835b12be 0xb428b81510a8a 0x85418441518286 0xea40254163865e))))) (q (q (q (q (w 0x31fc0fd89490eaa 0x111c30e86270d16 0x2ab436186c10726 0x1d3451c8a070f22) (w 0x145c3628b7b13ae 0x22d44a2891f0bee 0x50c4a8894d006a 0x1aba0a1c151005a)) (q (w 0x14fc2a08d730bca 0x25ec234877282a3 0x28e4361865b12b6 0x1eba1adc03516f6) (w 0x41c64081ab0102 0x256456c81cf10b6 0x134c0ea835b0c3e 0xd45bd8a390d86))) (q (q (w 0x68e0d1889c86b7 0x19fc0a8833f06b6 0x28e429583b50d82 0x1c6c099814d14a2) (w 0xb428b86e516f6 0xcfe01a81430d3a 0x1c2c1a685a11795 0x50c19f8c7f085a)) (q (w 0x75c2b4857c867f 0xacc573435b95ce 0x11ac567896506b6 0x68c360867f0cea) (w 0x1b942c6814d076a 0x294428b871b0286 0xb419f8b7b1472 0x2dcc57341a3806a)))) (q (q (q (w 0xd6e6b9851719de 0xc8c1ef88b10709 0x1b0433f86b30d5e 0x2dec51c86c50e9a) (w 0x35cc1ad8bcb006a 0xd45bd8a390a2e 0x2b9c3368bf686b7 0x13fc2a183e7073e)) (q (w 0x145c397846b0956 0xacc0d18b7b14a2 0xb40a1833f06b6 0x19b42dd41a3806a) (w 0x2f2c0ed85e30772 0x233a0a8c54102a2 0x35cc57341db8186 0x1abc2d98674867f))) (q (q (w 0x23d46af885086b7 0xdf41bc81e31126 0xe1c14f8015105a 0x13221d4c035035a) (w 0xed625584b106b6 0x20243a689d30751 0x21cc3858afb01d2 0xed40a8894d0a2e)) (q (w 0x68c4a38143005a 0x1f5c1be852e82a3 0x3a440389fb002a 0x145c0a88943069a) (w 0xd40d1802d129a 0x33bc18b833e81d3 0x50c074802d0a2e 0xa7c4cd4151806a)))))) (q (q (q (q (q (w 0xd40d681e1105a 0x19fc5478382862f 0x20b43578323053e 0x15f422c83df15a6) (w 0x54429f8bcb062e 0x25344a381430a2e 0x270a0a1c1a3005a 0xa45ca4151806a)) (q (w 0x41c26883c3062f 0x6b429784e7190e 0x150c20f842702a2 0x3a428b872f0956) (w 0x50c4a184490566 0xb601681a3129a 0x256a074c1b30b25 0xbf42d841439a7a))) (q (q (w 0xea6224894c8347 0x921dac3ed1669 0x2eda205c5c3059a 0xeec4ee442788be) (w 0x11a601a89ba885b 0x2252267c2951955 0x134e71a88750366 0x133463280c30cf9)) (q (w 0x1186155846089cf 0x13b606881010251 0x38e2295c3350d9d 0x35441ab45518106) (w 0x2bec0d685728ad3 0x4522b9c5450a92 0x19422c9c0350e3e 0x18c03782890502)))) (q (q (q (w 0xdd41b18361011a 0x118c2c98c2b01b6 0x16cc3b6831b087e 0x1cbc62e80c3074a) (w 0x2b8433c84cd0992 0xe7425584b1161a 0xb428b85730742 0x18e2a280e119de)) (q (w 0x1f1c3fa85810769 0x156c1f187fd08d6 0x17ba037c915122e 0x36e5a0808d806a) (w 0x3a442081c510c5 0x3a61ba811c81c3 0x18c016806f19de 0x2dd2037c5170a8a))) (q (q (w 0x46e01a8b7b0236 0x371409d8bbf10f9 0x46e01a81750236 0x6cc44e8bbf113d) (w 0x19fc3ed4289806a 0x2dec7038acf0f92 0x21f443f831b87da 0x2b2a144c0350512)) (q (w 0x245448b83b51522 0x46e1bb811a87c7 0xb4408d83770511 0x12c4586858107c6) (w 0x145c031806f0956 0x1fec20a406f805a 0x1cbc2358749111a 0xb4436870b19de))))) (q (q (q (q (w 0x47208dc06f006a 0x15242128419148a 0x232c08d854519de 0x1be677806f0e16) (w 0xd44a883730ed5 0x46e037802d1216 0x46c0d983771125 0x1bc439802d1216)) (q (w 0x46e01a831a80df 0xdd41be86db1119 0x33bc0168517023a 0x242a031c54500c6) (w 0x33bc016806301d2 0xd45bd40638a8a 0xbe4146811c81d3 0x35cc39788e10c2e))) (q (q (w 0x1c2c4658549084a 0x15140378cef00c6 0xa264ea833e823b 0x23842a48425023a) (w 0x18c385872f1196 0x18e677806f1ae6 0x242a037c44b1765 0xdd4488411d86ea)) (q (w 0x14fc2a089bd0746 0x11c03c81528637 0x284421c84ff1042 0x112c2b787a3149a) (w 0x1ba03cc03507da 0x51c410406f806a 0x13a43cc8441175a 0x2e944e18acf09c6)))) (q (q (q (w 0x246a0a9c03515de 0xdf4446815305ba 0x244432d8517096e 0x245418d890d121e) (w 0x7041be888c82a7 0x18c18d890d02a6 0xb408e8375005a 0xb762358aae82a7)) (q (w 0x1334268846b0f2d 0x54c00a431b806a 0xd400a4153806a 0xbae1be82ea87c7) (w 0x209c0e8806f00f1 0x150c48682f90556 0x245448383ed05d6 0x5e40168517115a))) (q (q (w 0x54c2c68b0d00c6 0x1be01a801506ea 0x1bc485837511b9 0x1d0c1c1406f805a) (w 0xefc11285c480f3 0xefc11085c282a7 0x245428b811a8443 0xdd400a411b922e)) (q (w 0x1bc016811b05d7 0xb408e806f806a 0x1fc2037c06f11ba 0x212c41386dd01ca) (w 0x6b40ef81e113ae 0xde42be888d11de 0x244429f8af506fa 0x36b4446411b806a))))))))) (q (q (q (q (q (q (q (q (w 0x246c477832d06fa 0x21c208ec02d121a 0x4741bd888d0382 0x18c28b811b121a) (w 0x2d9208dc02d1236 0x246c483890f115a 0x2f2c1e38035122e 0x46c48880630a2e)) (q (w 0x31a44464415805a 0x243408e844906f6 0x46c48b8517082a 0xd400a8035005a) (w 0x109420c8a448237 0x541ba811a823b 0xe842a1411b806a 0x12c4168439f873e))) (q (q (w 0x6b46da42d18956 0x179c50283cf0d6e 0x6f44d143cf9ae6 0xc8c06e829f00f6) (w 0x116456989e9104e 0xf3c48b82750afa 0xd46b9837d111a 0x23bc362874d002a)) (q (w 0x2f2c29f802d006a 0xd417580631ae6 0x9d601a8e2d0236 0x70417c87d7122d) (w 0xdf430b888d051a 0xbae20c84250a2e 0x52144c2890e5d 0x1e8c01a890d05d6)))) (q (q (q (w 0x232c2a1802d1376 0x9d4159806f069a 0x6b45b84015806a 0xd419182f11ae2) (w 0xac464986910d66 0xa542f4835f06ca 0xbe4327825f0c2e 0x1064212841f073e)) (q (w 0x18c1448543023a 0x5420c84250236 0xacc1a688cb0a86 0x286200ac06f04ea) (w 0x117c427402d806a 0x1be01a8d7880c7 0x207208dc37511a9 0x256a12fc863038e))) (q (q (w 0x228a13ac87f0396 0x222a144c95f0382 0x2702158c8f70382 0x7d412f42b3806a) (w 0x6b42be846303eb 0x1cbc4658d1484bf 0x31245e542eb802a 0x1c41088292869b)) (q (w 0xe240cf8309052a 0xd43a689d30e66 0x66e01a819a86bf 0x12fa0cfc035033d) (w 0xd42b84365806a 0xf3e01a856c873f 0x6820cec0350339 0xd428141a1806a))))) (q (q (q (q (w 0x12fe01a8500882b 0x15ba27fc03509fd 0xd42b54501806a 0x130e01a84c28a07) (w 0x1302262c0350989 0xd428244c1806a 0x10e601a84388a0b 0x10da21dc0350875)) (q (w 0xd421a4437806a 0x10f601a843c886b 0x29d22a0c03513e5 0xd45974543806a) (w 0x152601a8a1a8a8b 0x2c6a2adc0351631 0xd45a5456b806a 0x15be01a8bc08adb))) (q (q (w 0x26fa2b8c0351785 0xd45c54573806a 0x179601a86c48b27 0x2cf22f7c03513ad) (w 0xd4025466d806a 0x1a2601a8c448097 0x276234fc0351775 0xd45ba46c5806a)) (q (w 0x1b6e01a8bec8d93 0x27d21ebc03507ad 0xd43b046e5806a 0x1c7e01a8cc08e17) (w 0x2b0a3a8c0351389 0xd45d34755806a 0xc3601a830c8ec3 0x1ee22e6c0350b99)))) (q (q (q (w 0xd45c6476b806a 0x1dce01a89ca8edb 0x31023c9c0351705 0xd439f4797806a) (w 0x1e6e01a8d5e8e7f 0x2f423d2c0351a19 0xd46dc47b9806a 0x1f6e01a8dd68f8f)) (q (w 0x36823f8c0350fe5 0xd437d47f3806a 0x1fee01a8de08df7 0x381a400c0351b85) (w 0xd4702484f806a 0x22fe01a89cc90e7 0x2cca461c0351c21 0xd46d748c7806a))) (q (q (w 0x234e01a8a1e919f 0xbaa01ac03516f1 0x2e8c26148dd95ae 0x39c499888a91bf) (w 0x16fe29185be81cf 0x3552499ca2b0989 0x19340e449398762 0x204c6a9494188ae)) (q (w 0x1ec0cf49778336 0x264e70a843a931b 0x1a624cbc9b90a01 0x1a661ae8dd105e6) (w 0x14124cdc0650309 0x14e41a649a194a6 0x1394275875a869b 0x13ae179834889cb)))))) (q (q (q (q (q (w 0x277a4d1c3a50875 0x26540ce49a797e2 0xc424cac1391912 0xc4635b86b30bce) (w 0x1acc190837305b5 0x110428d850085b7 0x26ae20b84648643 0x10ea4dcc1390339)) (q (w 0x11241cf49bb887e 0x127c05b8a9c937f 0x270e2f386569383 0x87c2f08341139d) (w 0x27165278500843f 0x272e1b38283166d 0x169a4e6c62d1a0d 0x11a43d149cf847a))) (q (q (w 0xdf447545038a06 0x275e0e089d59142 0x17ba281c4db0a05 0x27760d089d98dba) (w 0x27ce3a687fd1559 0xdc42f28469130a 0x2334496896b12da 0xdc64c089d712ba)) (q (w 0x27ce2f2846913e5 0x145c6be83df06e1 0x28141e381bd1142 0x25b40e388811796) (w 0x20ec4eb895d035a 0x22040d989d486e3 0x275c4ae896d16da 0x28e4074437186e2)))) (q (q (q (w 0x275c2bc895c93ab 0x2e6a1b8c1ad06e2 0x25740d6896d0a7e 0x22040e6883b13ae) (w 0x15e41b8885f038a 0xdc64eb895d035a 0x275e032815b0309 0x15fa299c79f0a65)) (q (w 0x88c2e2479f83c6 0x171623982b28447 0x14124fac43f0869 0x2c5c28249ff88e6) (w 0x1dd44e9819c9413 0x282e15f89168eeb 0xc2a506c27106b1 0x1e543574a15857e))) (q (q (w 0x100250dc35d1433 0x34542494a1d8016 0x1dd63ba84388927 0x277a50fc5dd16c5) (w 0x320a504c14d1412 0x11cc2624a2188d2 0x21cc4bb890a9447 0x184420b81c890e7)) (q (w 0x289628b850092ef 0x19b213bc1b904ed 0x29e43524a2794f2 0x1c6a352c66d1442) (w 0x2e8c262471b8a46 0x295e64d80e8949f 0x147c28283f31ba5 0xecc1d38a510a42))))) (q (q (q (q (w 0xfb439b80e9159e 0x166c2ca85cc874f 0x7ac0f7860687e7 0xfcc1c583a694bb) (w 0x1f2452e84730e6e 0x13121d3c3ed01d2 0xfce28281a10866 0x22423b9c13b0ee5)) (q (w 0xdc0534a5d86ee 0x297455e4a63810e 0x2ba433641998332 0x29c65028b9c94bb) (w 0x2a2531ca6307c5 0x61253ac06908b6 0x16cc3574a8f81a2 0x1abc27586b69523))) (q (q (w 0x2a6e30f859289d7 0xe12551c67f1959 0x77c53849a99352 0x2ace50385ee955f) (w 0x2972561c32d0119 0xd8c2874a5d87da 0x272433643638ce2 0x1841ba88da8ce3)) (q (w 0x23fc239888680c3 0x275436148db91ea 0x6412a8a9e958f 0x1b240ce83590092) (w 0x3a439c85ef0dba 0x11c00e86d0953f 0x1d6a2aac98b0aaa 0x1e1256cc4d509b2)))) (q (q (q (w 0x110c3ad47859566 0x14b40a84443888e 0x237e46f85ee95c3 0x1a043c94ae38762) (w 0x2ba622e8ad695cf 0xe1414b829b0a55 0x114c51f452b870e 0x3424287444f889e)) (q (w 0x385421e44538a16 0x2bae37b8a4d131a 0xe12578c8dd0ae9 0x44c3b34af98366) (w 0xcb448d410f821e 0x1d9e0d988828227 0x240c45083710eb1 0x25340a6891695fb))) (q (q (w 0x2c0e209862895ff 0x1a7a58bc6810ccd 0x35bc3b9469f857e 0x2c6650b8b5c8ee7) (w 0xe341c886011251 0x204c0a689a09637 0x131424e847e9343 0x129c3464b1d8986)) (q (w 0x11a43fe8ac70d7e 0x2cbe3eb895c8d1b 0x2f22599c3710425 0x1bd439886cf064a) (w 0x2bf4337807d00fe 0xdc4466896b125a 0x2bf648187491142 0x7ec5b6855512b9))))))) (q (q (q (q (q (q (w 0x24b4195832510be 0xe144b688cd12d6 0x514288888107ce 0x22841b881330272) (w 0x281c23487430e92 0x1cc41ab45558bde 0x1b240ce80f300fa 0x217e2f286df13a6)) (q (w 0x155429c8517165d 0x53409c894f1102 0x24b423487a310be 0x1d24450837112d6) (w 0x23ac41d83791206 0x2ccc14e829f0532 0x65c1ab45559232 0x15bc37a8da49077))) (q (q (w 0x1b7c398883b0d92 0x268449f483b8bca 0x9cc581495d914a 0x19fc35f86c11343) (w 0xc9419689850d66 0xe1c1c283230472 0xdc446687430ffa 0x17dc1bc890308d2)) (q (w 0x120459548cd87c6 0x217c49f814d129e 0xdc44b5892d15fa 0x1ccc4e987491142) (w 0x2bf61ce89030bca 0x18140998497129d 0x9bc139835914ba 0x3a43e485e50dbe)))) (q (q (q (w 0x297611c83848c0b 0x25f41b8860515fa 0x220257ec4690e86 0x53409c894f0a76) (w 0x374266893e9103 0x12ac440819b0cde 0x84c2f289d315fa 0xdc43a488a11206)) (q (w 0x1d0c52e885e9103 0x1d24450821308d2 0x217e496896b06e2 0x1444496c41717d1) (w 0x217c099814d129e 0x84c14a82f90c0a 0x18161b887491142 0x22841b883ed12b9))) (q (q (w 0xc444c2485f8e92 0xe144b68323065a 0x253c23487431656 0x240c4c0860510be) (w 0x1e641b888eb06f2 0x25f42f289d30bde 0x217e48c8555119a 0x217c49fc517158d)) (q (w 0x22041d18c370c3a 0x240c10982950c0a 0x23344be88eb06f2 0xdc44b685551302) (w 0x105c2e843719232 0x1556060870c882f 0x34122e8c9a309a1 0x6e437d460583ba))))) (q (q (q (q (w 0x24cc3ac46fb8656 0x267439d485f81ee 0x6e444a4881853e 0x255a466ce0110a6) (w 0x2df444f490394d6 0x30442604919913a 0x24ce0168a290d2e 0x252a4a7c3b11445)) (q (w 0x297c260495d995a 0x12b424c44c195c6 0x346c44a496d8d66 0x2556722895492fb) (w 0x18be3178cb312b5 0x27824c2c3df1355 0x3a24cec1ad013e 0x228444d8a691a66))) (q (q (w 0x26ae4ec89de9347 0x1f1a488c3771221 0x296c31847c78a3a 0x2976226843a9447) (w 0x191252fc07b1049 0xb2534c3c9079a 0x2c642b64a6b9452 0x2cae099818495fb)) (q (w 0xf3a112c2251885 0xaac32b4b2f89b6 0x2cf62f486569667 0x20f22d0c5a11845) (w 0xabc10f4b4b80f6 0x275e0ea89d6843f 0x18da20dc4250835 0x39d456f46379cea)))) (q (q (q (w 0x2d966b98c1e96c7 0x31ea5b7c3991cc5 0xe644654b71818a 0x2dd60f58bce9197) (w 0x27024cac1b31329 0xe3c6fa49c1871e 0x26c66b989b096f3 0x2baa091cd730245)) (q (w 0xe845b74aeb80f6 0x2cdc5118cce96df 0xcb44454a239a0e 0x4cc24b843896f7) (w 0x27d61f389f496ff 0x2e06008807b1995 0x6ea372c61f0dc9 0x76c33c4b83802a))) (q (q (w 0x2e2e714890c970b 0x12fa1adc68f06b5 0x92c32744bf88d6 0x32bc31589770caa) (w 0x5cc029818c8497 0x37bc0c3405382ee 0x212c19c891a82e7 0x221e0a68886831b)) (q (w 0x19f25c6cd7504d1 0x5da5cac48f05aa 0x25f40a8405780ae 0x2e6e0c9843882ef) (w 0x2e760d6818909a5 0x23ba5d0cb7b1145 0xcb44c141138226 0x34b44514ba79202)))))) (q (q (q (q (q (w 0x35443f84ba99136 0x2eb619287209757 0x25445d9c32d0709 0x227c14f881c976b) (w 0x33608080cc976f 0xd92029c053030d 0x168430d4bbb8762 0xaa412845a18c22)) (q (w 0x71c4174bbd843a 0x2032375c6eb10ea 0x112448b480d87fa 0x162c40785a0977f) (w 0x2cf61548b3c9783 0x19f220ec6910839 0x143c62e80c103ee 0x122c5e283fd099a))) (q (q (w 0x10742d04bc39c42 0xe7c2228d8a979b 0x9cc36743cf879e 0xe1411c86c3173e) (w 0x9bc5ba4b9f870e 0xd5c1aa804d179f 0x2f56209879c97a3 0x227a5ecc5671129)) (q (w 0xb6a5edc5170bda 0xd0c26884cd0b6e 0x1e5c45142db8216 0xa546db81f48b6f) (w 0x1b0c1c183850c3a 0x3a42348a390e86 0x1b0433f86b097d3 0x2fa451c83231742)))) (q (q (q (w 0x2f2c28b8bdb01d2 0x1ac601388031132 0x224c120865d0769 0x213c07487c9113a) (w 0x228456b8517113a 0x197644c889f0d62 0x16de45085170b6d 0x29141f1484f8d62)) (q (w 0x1b6c44684ff07ce 0x2b5c44980e914a2 0x2f2c43185e50dbe 0x1ff4361861d1142) (w 0x2264358865d08d2 0x20ac266465d8a2e 0x11cc33080610d66 0x1b0433f865d08d6))) (q (q (w 0x17943fe8733109e 0x2b5c449851708d2 0x200c35888a11116 0x319c2db465d9132) (w 0x16de44c865d0d62 0x13fa32ec9d50d81 0x1ff452886c30f76 0x11cc23480e90482)) (q (w 0x224c28b88dd1122 0x16dc2c788a115ae 0xc8c5f442419132 0x198644c8bcb0a2e) (w 0x17a41d183511995 0x1acc35b868f0d22 0xd4612088990cc2 0x19fc28b855905f1))))) (q (q (q (q (w 0x2c341d181ad0d66 0xd4412085b70b1a 0x1af45c145599132 0xd442c68b0d0ab2) (w 0x226456b8517035a 0xd462be82410b6e 0x25da2acc67f0cb9 0x22744e485ab0b02)) (q (w 0x1abc3c2866d0b8e 0xd4421f8b991992 0x145c46e88910ab2 0x16dc44d8ad71126) (w 0x325436143519132 0xf8c1ba888d1756 0x1e1421a889d07ce 0x2ac456f4661887e))) (q (q (w 0x19b45008cc90cc2 0x5444884690ffa 0x16dc44d824106a2 0x22645e58ad71126) (w 0x1ff439143518a2e 0x2b5c00a466188d2 0x1ac612088990d23 0x16c445185811015)) (q (w 0xb441d145b194c2 0x226438d888d023a 0x10540288730823b 0x2eac2b486c3141a) (w 0x85c1ba888d1aa2 0x47444585b1042a 0x1ac44488cc907c6 0x224c28b8897111e)))) (q (q (q (w 0x1e645e5886315ae 0x1ff42db889b0bde 0x27242f286df08d2 0xd4444c889f0cda) (w 0x227208ec6610482 0x4761a8811d17b6 0x16ac1f3858117ed 0x90650089c9086a)) (q (w 0x4a2168c3ed0871 0x21b2178c12f05e2 0x3524485813b1aa2 0xd4622c879e8277) (w 0x22022d8c05b0855 0x6f441245b7837a 0x1ac60de882c8cc3 0x2c7235ecddd11e9))) (q (q (w 0x6cc43f46db8766 0xc54324479f913e 0x25ec5608974862b 0x192649e8981129a) (w 0x14044d984d90a4d 0x1eee56880148a4f 0x1b82415c339107d 0x8cc2d6484f8cb6)) (q (w 0x108459b45ad847a 0x162c71e48819a0e 0x228624184cc9123 0x26062418d611691) (w 0x26ce4308aab1875 0x214a125cc7d0495 0x21d24eac83f0396 0x27564ea81cf038a)))))))) (q (q (q (q (q (q (w 0x291648a85831225 0x1d42555cce911fd 0x281c21e4ab189b6 0x2e0e2138ad695bf) (w 0x329468382431a95 0x20e40de889e97b7 0x1986330888a97d3 0x6f440c8833155d)) (q (w 0x11a403c48338372 0x2fae28e850280f3 0x40e04281030355 0x192a5f6c14d0a09) (w 0x240c59a4bf9944e 0x15da603c95b12b2 0x346449a4c0f8a72 0x166c2ca894512d6))) (q (q (w 0x1ac63588892926b 0x226c4498ac11139 0x21840dc88a292d7 0x30760e0895a9823) (w 0x12cc1d14c1f913e 0x21e2259cad30d66 0x2bcc08e88798366 0x6b4213857d0af2)) (q (w 0x2bce26980e103ea 0x2bca43cc8791131 0x8fa611c0e10216 0x2e6c20a423f884e) (w 0x17241d882409737 0xfb443e8b2710f6 0x19b45288a011736 0x145c431876701d2)))) (q (q (q (w 0x1d8443e424190fe 0xcfc3578b270b8e 0x10fc25884ab0482 0x3444213857d15f6) (w 0x155c0fa80e1035a 0x906269825f10fe 0x84c0a88641158d 0xe0c31f86be884f)) (q (w 0xcd419b8e1e8ecf 0x2d84170868295f7 0x360c35f861f0c4e 0x1db4353823d0ba6) (w 0x1a04437886510ee 0x11a43fe87ed0a4a 0x2bea11ec02d0fc6 0x11a43fe823d09d2))) (q (q (w 0x1494340886f10ca 0x2d862b58882847b 0x1f8c63b8a9b0b09 0x11a43f68d2d005a) (w 0x360c51f87b10ef6 0x8f45b084db09d2 0x21dc28e85250a52 0x21d4441868110de)) (q (w 0x21d63cb8882847b 0xa7c109423d847a 0x30c40d681e31036 0x23240dc23d10ea) (w 0x206c4158579035a 0x21d428b823d1106 0x206e7098612847b 0x85445f84bd14c1))))) (q (q (q (q (w 0x1ccc2e4832f02c6 0x164433c41638bca 0x2040d5459191ae 0x1a3c4e8482b82b6) (w 0x2c2c0d48adb1436 0x6a62458a6d0916 0x21d66918d1f1949 0x19ea536cb850d65)) (q (w 0x13320edc6b303b6 0x19ee241868f14da 0x120c34781db0999 0x17a443486b683b7) (w 0x21a61cc8b5a8bd3 0x7da1f2c3e50e5d 0x2b6c088810d02d6 0x20aa088c48b1616))) (q (q (w 0x31e440c41d583aa 0x2a4654884c894db 0x76a35acb850d69 0x114a0edc48317a6) (w 0x4462458c730222 0xd6e1d1835b0991 0x139e26485b309cd 0x132427385b31729)) (q (w 0x1a142c285cc89cf 0xfb43688a6f0f62 0x2ffc4624b5b87de 0x1a325b0c1eb03de) (w 0x1c8432f868d8fd2 0x187c65386030eaa 0x179436f866d0f96 0x1c8434647e99536)))) (q (q (q (w 0x1cfc0c883068d1b 0x1d3419282b9070a 0x191a5c2c5e50e66 0x1d543f4865f14aa) (w 0x1f2c53c8ca70c06 0x129c2f286df0cda 0x187c563840d1536 0x197c1e88bb88cbf)) (q (w 0x1ee43238329081a 0x1d343368a790706 0x2b1c54d84a70bca 0x17fc21a46478c3e) (w 0x64261465f940e 0x2dc23d86d10876 0x197c3358b3509ee 0x23443ad83cd07a6))) (q (q (w 0x2e8c503896f125e 0x1f8433687cb0bde 0x2b1c54d84a701d2 0x1dfc48d82570c3e) (w 0x2a4c2c185a6879b 0x1f2c32183cd0726 0x1a343908ac70cda 0x234414c81fb0c3e)) (q (w 0x1d821c9c96f053a 0xafc55f83930886 0x191c3f487210d1a 0x1b7c4b7892f11a2) (w 0x2b1c54d84a70bca 0xe4e48d897f0c3e 0xf36476837d1145 0xe4e48d8393170a)))))) (q (q (q (q (q (w 0x67c0cd80770de9 0x110e0f0875280ef 0x11ee0f581ef0c05 0x18fc3208d9f0ed5) (w 0x15e4574857c8b4f 0x197e5ef87048c87 0x4c21b8c37506e1 0x2cc28247058302)) (q (w 0x17bc3cc81470d92 0x1dae191808c8167 0xf9c28b89c50871 0x142a3f4c5150a1e) (w 0x1bdc1f387a3144a 0x1fa4099819d0eea 0xdc61b888ea8eeb 0x1fa65ae8a171371))) (q (q (w 0x330a475c44915c1 0xd5c506825b0162 0x3bc1f948ed86b2 0x17746c743f388ea) (w 0xb9404649c59396 0x36ca172c7211536 0x1ec4d34a0d8bba 0x285e3bf8b1c934f)) (q (w 0x2a6a512c1b71319 0xde45a04a558d02 0x322c24183e495c3 0x355c32c4b858aea) (w 0xdc41098015052a 0x2b1c3cb81ad0c3a 0x145c46e8a0508ba 0x1afa32cc86110ae)))) (q (q (q (w 0x1ff419a85830c52 0xa5c14d85cd0a42 0x11a43cb8213011a 0x206423588510d02) (w 0x118c1f2848106e2 0x15d46458b85035a 0x210c43086590af2 0x196642c863b10ae)) (q (w 0x1ec39d84fb0871 0x148c41f81d71082 0x184442d4b9b835a 0x2e6c27f8acf07ce) (w 0x3a44e98a0114a2 0x21445cc85e50cda 0x12b42c7881908d6 0x10fc23183e50902))) (q (q (w 0x15d42bc8c8b170a 0x21021f2c65910ae 0x2440f241a7834e 0x7960c780150a72) (w 0x79440c8bf3108d 0x5458581a710ae 0x232c2f386e1140a 0x196442b83e511ba)) (q (w 0x7964c38014834f 0x311c56b85df0815 0x15d426484ab03ca 0xf9630e8ae683cb) (w 0x1952205c1ad17f5 0x319c430840b07ca 0x20fc428801506e2 0x7941dc8bcb15ae))))) (q (q (q (q (w 0x215c2ba857d0a2e 0x148c3cb41e5834e 0x269a1f2c37110c2 0xf8c1ba884b15c2) (w 0xf9441f81d71082 0x7942318819035a 0x102e5598ce287cb 0xf942bc85170f2d)) (q (w 0x11e21f2c37110c2 0x32f442544798a46 0x20fc0eb8841134e 0x794231881908f2) (w 0xc8c33f8579035a 0xf946e8835d18ce 0x21120ebc1a710ae 0x13345e28e830aaa))) (q (q (w 0x75c4288ad70902 0x115c22e885715ea 0x102c42841d783ca 0xf9642b885b0736) (w 0x2c3415a8b9519e5 0xf942c58817162a 0x120c26684c9074a 0x10fc57a845d03ae)) (q (w 0x69e42b81a703ca 0xdc20ebcd5915ad 0x6f410941e58e36 0x200c42442b5853e) (w 0x110c41f81390ff6 0x217442b82b51032 0xdc43a48841034e 0x1aa41c0864a87cb)))) (q (q (w 0xf961f2884a88bb 0x6f440c88570885 0x11e63a480e11082 0x145c3de85e30d21) (w 0x4cc5688850895b 0x2bac2db89a707ce 0x11641c288190e86 0x1abc35b868f0646)) (q (w 0x11e43a4884110ae 0x212c0d3885d07ca 0xa7c40c46598aea 0x171c0ed8bef08b2) (w 0x12b42ba843f0cb2 0x21741f2847910ae 0x1db834e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(10,133605495619799),(18,8892371089404626256054),(19,1094501713648107550),(20,14429577351),(21,127008760782983),(22,420),(24,8892398125847945208020),(26,409860003831472150),(28,7416311777694326096007),(34,247617326743437667335059791901),(37,100957481266341228285886534),(41,4462669911486872350414054800654482),(43,8043618172539877081231),(48,14362787926),(49,123708548309137),(53,111611974123661),(54,515044717463179285298995609736),(55,66524144861216),(58,64078972100324597892792456),(59,7890565457472423925014783756255249),(60,458800),(70,458784),(71,12618090910408166268998),(73,8670987639222433071242),(75,85772108693537),(78,277328793864097631546246447120),(81,837755302798901281),(86,29319808793396580555415574),(89,409868250168680467),(93,321263112565330333312722423503567937839244),(95,66196547657538609962229900),(102,64987511238522682488291475),(103,1094503367077224661),(107,21476352032),(108,72542264260138926095073312),(109,136351656902688),(112,86871888822305),(115,963870386419859479),(116,416),(118,117570471175457090184601610),(126,118477903405421912725274630),(129,5903674260600472608903),(130,716156463526002742),(135,8855405529915917942896),(136,4929170293501263127532970506944658),(137,1116994974383554617),(140,53199119357155448965939336),(141,12550848566),(142,1013431425616298014),(145,9187568551774012547272),(150,136905372401833),(154,123615100178952994481725446),(155,1058466323049701515),(157,8043618172539943247899),(159,1666466566462398514),(161,1080992568462647392),(168,53332488618016),(169,1040455773166362759),(171,1825580289944514897476308764278790),(172,6715331001493094449206),(175,707150362641645626),(177,108203325476538537428312105),(179,175938572550176),(185,66497783078335928956305556),(186,1116992773749473310),(187,67707889390457443955507230),(190,136905372278937),(198,1116994972370288697),(204,14362001441),(205,1288047087694594070),(206,1288047087694594062),(207,1288047087694561294),(208,1288046537603203086),(209,108202661326179745518772275),(210,968389382095683719),(211,1085491219684065304),(212,75264598474125007455445151),(215,8855148809893817745441),(221,9003105606939157643476),(223,436897544447148049),(228,1062978719844090060),(234,716158662482206859),(235,73450656270317760810770641),(237,75264155680200846080147480),(242,62678270173213),(248,91819019944070),(249,94018043199622),(250,86871888756769),(251,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(263,194621209362531),(265,393248),(268,7017998479299053705291418459914246),(269,1324114368224616454),(271,8892371075658583056529),(272,1044962121572753543),(273,1040455772025577647),(274,1040455772226838663),(276,819750800968704134),(277,1765467132310904838),(278,1035927981128999046),(282,208915330392172),(283,1031424380426772503),(286,1116978477213294620),(287,8412728727934975811729),(288,73450287033659368598151196),(293,8892389114799929794740),(300,30225285546889652440727562),(301,1342130966025822218),(302,3394610782212584718367),(303,1085491215858892833),(304,12765561280206010277919),(305,1058470170803527855),(307,1062978719843696715),(308,837765199746654346),(309,21476286520),(314,1080987066341130273),(315,30238650351641),(324,1117015863494377505),(336,1085491220019675281),(344,1008906382692761633),(345,50583642456090),(346,7583555601),(354,11289668611578937106450),(355,2312442299146564760276648040136722),(356,282270278373146871828672757766),(358,118210789040295),(360,1504261105521393678),(363,837769598330101906),(364,1089973376620331187),(365,9187528014428556943513),(366,118207566995527),(370,123616834501696630471016480),(373,1035949424961577160),(376,815239503753166984),(379,819754100241850514),(380,132505983885488),(384,127558852821063),(390,517972787932479526),(392,9187564041576040202424),(393,9187573055923731357870),(394,508966136889933872),(395,64987437370481044064665735),(397,7932775542222855159822),(400,1585320401255899168),(414,6752323570481717518472),(415,1121530463741853896),(418,8634085085595334041626),(421,136351858475181),(422,73148535509391543813988509),(423,120410080493651),(424,8412728728488221286545),(429,616567590331083666602575102152),(430,136905574195431),(431,1072108970797892674968132771862),(433,9039999091788108751027),(434,1540279456911474758),(435,1121528814205984976),(436,6973711533059362496566),(437,106394622792077815088644128),(439,5829855740962542395422),(440,1982578),(457,9150639005135377670199),(458,14794739153262386675778),(461,73450877644759643230740680),(463,1585320401054597152),(467,517972787127312415),(468,1080983763846643793),(474,1630365194696540251),(475,14020070494803673833564),(482,8929215044004330766538),(486,16643981342),(487,123323420558933362301485088),(491,183624683593798),(497,174),(498,8929237559801564823576),(505,856757880895007686583421976595),(506,12175328519691929477130),(511,1008926173902356513),(517,58829979648070),(520,1445718706264399898),(522,1558296054712582170),(523,7564079388915934544008),(525,1090001416650145997),(526,136905506963637),(531,62128917282848),(532,16108069005),(534,118210990121095),(538,183623811153990),(539,1504246260973486094),(540,183623811153934),(541,183623811121166),(542,183623408467982),(545,125359426347153),(551,117269494288329120636485649),(553,66499000698567076326113426),(556,1026944424327389329),(558,931042135182645058132087799841),(560,1085494517279613073),(564,413),(568,517970588104065111),(572,123705258942488),(573,199018853261347),(574,12470512451469814947858),(575,12470512453668838203410),(585,8929260079450714431688),(587,120960977158219),(599,7859263322892843270280),(601,9187505484335053996181),(607,1558361475721682970),(608,103372086837130236829294614),(609,1540279456911376406),(610,1540278906820018198),(613,1080993112984207494),(615,16175112241),(617,123155906789409),(622,8855401009271242760281),(624,9187523510829667803318),(626,123314123386405014953541657),(627,73450840764776796531376275),(629,1121523862779265176),(630,7932820613957418115208),(639,1558296054712647754),(640,1585320401323032608),(641,544988887400505424),(642,1558295504352788506),(659,67797767440828522424378892325744795677),(661,117277610963816736834715665),(663,981871586695659553),(665,123313975794438577060413468),(667,202317723697169),(672,216190376380383246),(673,17594266599438),(674,486439343398469706),(675,1053965468711075873),(676,436899747295789088),(678,7785422939),(679,1585320400987529296),(680,433326771706860244160326934561),(681,29319845686869884500394006),(682,120960977133715),(683,981871590655082529),(684,2007132),(685,2176940997723270815758),(686,8296213655892576140887563882840074),(687,1053928081825472543),(692,11585266932798737309746),(693,66528171720760),(694,10551803340134145040406),(695,30790016974870),(696,544983387359035417),(697,66528238829624),(701,1085491220019650705),(706,194620672491619),(707,194621209395299),(708,16242262243),(710,15705358563),(711,16242229475),(712,614091709883496945490031198354),(713,950380),(720,1058470170803470504),(723,164715941687855283056519716091925773959200),(726,1612345298024603689),(728,71334740861516985543000203),(731,62124487557137),(735,409868251980709917),(738,517964540790104090),(742,63779392733266),(744,1504320483108716558),(747,13282160193960348811304),(748,13282196222757367775272),(749,891425031574052344718489354278),(754,432),(756,136905372598441),(757,1085481872895901865),(758,7584178268),(759,428),(760,8966135553199758000274),(761,74962293200719305290121384),(762,1117024664621220008),(764,8412701696994047139994),(765,1121529914053157045),(770,7416298266895443984529),(773,8892389116999019921579),(780,1585333595798052896),(788,277331515939561726010775109666),(791,131956428898385),(792,1121528812594897041),(793,8855504637145870639246),(794,968361341193633816),(795,1085496168627806416),(796,131957301805228),(801,1085492869623144608),(803,19940712114008344720112716849116217378),(804,7505090788874315469965556129333298),(814,950364),(815,3568255355678995814374085643310471410817900550),(816,819742003264143393),(822,424),(823,10551929453568162258970),(824,359),(825,1121529912039489715),(829,1121529912308179130),(833,549957784193497929607120731413282958934050),(836,1012735900393173226457181380626),(838,297140067983800887304455069730),(843,53332488683552),(844,1121529364297343187),(845,1117026313418735794),(847,517946396431958042),(848,114861530212025706394099760),(850,4464621021529240895520),(854,13872496536165609562167),(856,981871589849776161),(858,75264635376620903280885911),(860,132506251952273),(862,8043618185727237677083),(866,846853145309220565352855535686),(867,14351864145614343323654),(868,17594266632214),(869,14499438098204019736582),(870,14647012050793696149510),(871,14315123789751604543522),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(875,123709018079325),(876,3449143),(877,846853145309220564798737104903),(878,3514655),(879,3547451),(882,4169446099150170226717),(883,301758769300455438),(885,123155772473377),(887,3318043),(889,9187293788211378331784),(890,117570471193471488694116358),(891,3383583),(893,247725469376651278),(895,202317723664461),(896,17594266632209),(897,14499591230488700059682),(898,66799940656189649328382088),(899,14794739135668052885538),(900,14499591248083033849922),(901,55497419007053436558229601451265015874),(902,990912324880752787),(903,3186983),(905,1058466873409249419),(907,3186987),(908,3219787),(911,100954161410866409458188302),(912,15089945614031377539106),(913,25503375581),(914,1396182408629731366),(916,75264229273503114548084790),(917,3350835),(918,3383607),(919,126458267320520),(920,2028404386284037923462673126735878),(921,3547447),(923,3357699279667662995487),(924,3416379),(925,1288047087694594065),(927,3959832602),(928,711649014735487006),(932,159),(934,3547457),(935,1711543796972093472),(936,53332220182560),(937,1026944420837302417),(938,3959832618),(939,116004987035722),(940,10551929453568162258958),(941,15052993570294320398402),(942,282280554205729115229634494482),(943,1035908187906162790),(944,62129588469840),(945,9150675030637351862389),(947,14020966711679276359736),(949,1515552),(950,544999334170386520),(952,132502963200081),(953,3357676746823233151001),(954,66196436693305051794628622),(957,3187027),(960,297140974714950986839901093940),(962,481941791085092944),(963,1121529913046376658),(964,202317723664401),(968,175929981542441),(969,7785513052),(970,128108541436114),(971,8121114716),(972,3514715),(973,10551803352778528759833),(974,2028478672963555933725056765018140),(975,1080950782457413665),(976,702641815480746012),(978,62129588420650),(980,1058466873409683661),(981,1116972981198831736),(983,1053922586415644778),(986,16617195862012337758510131421869432850),(987,1117012566569861152),(988,62129588273200),(989,1094496219915960474),(994,1010267275345448851108805279782),(995,3579078225698459222047),(996,3416427),(997,3481963),(998,1085494518957547718),(999,277331515939597768003812868140),(1000,1090000867430719627),(1003,1585329197751697440),(1004,396364600662482975),(1005,436899196801646618),(1007,123155504037921),(1008,3416435),(1009,3449203),(1011,73148498570861897797746822),(1012,2176940998273362272270),(1013,71637378225854510466957447),(1015,108211921663782136115421222),(1016,3959767066),(1017,188022327369750),(1018,1117026313418997970),(1019,70726329902555008782991400),(1020,122408203798455938494070850),(1021,63225878470682),(1023,74962256293719262832951494),(1024,544997684231733304),(1025,183),(1026,59379802308640),(1029,1121530463943147702),(1030,8966176086146227085451),(1031,136904701657257),(1032,118211795427475),(1033,10551947470165694996502),(1034,133605092409491),(1035,1094498968695120058),(1037,1080993118353334442),(1040,1558304301117038618),(1041,63777848885280),(1045,5903674262249538723979),(1049,8892344039765488967711),(1053,1115127104275570395223909618900013957127421958),(1063,136905372541043),(1071,26297162157928485549760526),(1075,1657386792460812368),(1076,133606099574997),(1080,544988887400054815),(1081,86446239720617418101612566),(1082,75264524642111064458494120),(1084,125904685858849),(1088,1121528813870227632),(1091,12765628834200420835359),(1092,1058472916629209118),(1096,1094503917570711699),(1104,133605092925590),(1106,86441553801713007995387935),(1107,1121523315976626377),(1109,819735405792378934),(1111,837749804301860922),(1112,15101198369),(1113,963869287847886934),(1115,981883686357368922),(1117,1008886590141939808),(1119,66527433523256),(1121,188030850195478),(1123,522470889263661088),(1125,126458670014677),(1126,123155906756641),(1127,62128917250080),(1129,4464621025927824343072),(1131,851282596369686674),(1133,856725237389530740534217719834),(1134,8486529218331325161672),(1135,48384350666774),(1136,1026942225236975816),(1137,1338782651207984607975840436797446),(1138,4243016880121228558358),(1139,1094495670428213395),(1140,136904701190297),(1141,62128916791325),(1142,52174409879667983824943834406643122182),(1145,15101296673),(1153,8634112177563386011744),(1156,9150593984536695742522),(1160,15369232442),(1164,111230030895630445861150750),(1174,132504910127280),(1176,8043744286519219970071),(1177,66194370657973198062354454),(1178,1666464917665529957),(1180,8486313016408595423303),(1181,8966176092743229816966),(1183,1810540),(1184,72846451650959024357851345),(1191,12618090917005437362198),(1194,125909115060257),(1198,916146359274931756155043266610),(1205,7505070978810781734718419558088734),(1206,9187568539678109270162),(1211,1062978719844090065),(1214,1008926173902381086),(1216,8966135551550423122054),(1218,1080992018707652811),(1219,133605361377478),(1220,136905439715529),(1221,1504264404458881094),(1222,1288047087694561297),(1223,196819561537571),(1224,1089990971021205705),(1225,1504320478410629134),(1226,2176931990524217401358),(1227,1292586425543950368),(1228,9150621011627119288416),(1229,66496823744058005491163275),(1230,67706339863979995392180257),(1231,1558298803491651610),(1232,277331515939638287204775952418),(1233,73148646198826344638726174),(1234,3449209),(1236,544999333566021664),(1237,409860003831472142),(1238,8264979067335235330075),(1239,1094503917638443206),(1240,9187568551774012473544),(1241,11807033183452638486583),(1242,13872496542763753201752),(1243,8486484160886587252763),(1244,10551803340134145040398),(1245,183632468164622),(1246,1085496168560730313),(1247,1585329197751664672),(1248,2028471242300489109506482273075206),(1249,1121528812326690992),(1250,9187564043226314358957),(1251,3383611),(1252,3481959),(1253,1121528813870252205),(1254,9187564045425672847533),(1255,297137347494716231541116469282),(1256,73450766964291902170104012),(1257,3547423),(1258,123155772538913),(1259,8117283551094550700171),(1260,287),(1261,1121514518809747640),(1262,17044175241230),(1263,10551947470165694996494),(1264,123155906691105),(1265,601707171482019217629267410998),(1266,614054529363309102598229131288),(1267,208915330334773),(1268,118211527385238),(1269,16711614581),(1270,2629947),(1271,3578934093467349237791),(1272,1044962122311065775),(1273,36574175457913735997833250),(1274,183632469254214),(1275,1080963972637270070),(1276,7674750867052342616200),(1277,3514721),(1278,2892097),(1279,12765664862997775466522),(1280,3481935),(1281,16711065657),(1282,132506252288160),(1283,3514703),(1284,27506087995559712257204238),(1285,8855274888140710928435),(1286,9187564044875917033643),(1287,594245071879327059109264850984),(1288,3383643),(1289,8966176093294126874824),(1290,11437499272096353927190),(1291,1010262439420710375717817466898),(1292,1121530463070642386),(1293,1121530463808839890),(1294,119860459298963),(1295,9187564043226314358984),(1296,3758489632),(1297,75264598474126657527873681),(1298,1288046537536094225),(1299,369),(1300,3449175),(1301,2810143),(1302,3383639),(1303,123709756276893),(1304,2434136767347830231678982132613144),(1305,108207347069405839422177310),(1306,9150593984536427307062),(1307,436896997509955606),(1308,3416445),(1309,1117015865104793657),(1310,1026919683100868776),(1311,14315123807345938333762),(1312,16309330098),(1313,120410952876179),(1314,8634112156672665083962),(1315,129206643695786),(1316,1094504467595583658),(1317,12618090910408166268950),(1318,3383631),(1319,1932092074401251350),(1320,3416411),(1321,14429085719),(1322,66528171925611),(1323,63779392602162),(1324,2028481148842970340620963707944994),(1325,1121529914053157077),(1326,1504264402646474766),(1327,819734300642762767),(1328,13208413754460270542886),(1329,7674638256168789745799),(1330,62128917282904),(1331,8633787858466026315806),(1332,1657386792527667271),(1333,343),(1334,45944494316614724123623448),(1335,247615514018863101733507317766),(1336,1085492869622661277),(1337,123314898239734150616121410),(1338,72845344589573134576918664),(1339,16711983288),(1340,3481969),(1341,299616854756740847033538379810),(1342,1094498968963309715),(1343,8892371089404626256008),(1344,614091710584585833374241325254),(1345,1094502817254269082),(1346,129206173704365),(1347,3383667),(1348,8892384587557446713513),(1349,833263249520951440),(1350,63778922627104),(1351,66496823744058005826723980),(1352,9187577554025263587538),(1353,1630361895557636173),(1354,3039543),(1355,136904767873081),(1356,130307833036972),(1357,7785554027),(1358,2028448957264014187361744988487686),(1359,145657469730894100293893100078064612884498),(1360,1116979576859156510),(1361,13651694059682874056754),(1362,6789217058629136621704),(1363,1666398390298755122),(1364,8265127720761850642528),(1365,8634112154473641828406),(1366,7708107967586952862389626926022690),(1367,1085492869622636697),(1368,544988887064903712),(1369,335),(1370,129207784136843),(1371,129207784038539),(1372,13651108582383788974135),(1373,1085492868750647441),(1374,14362820694),(1375,1414193508872806426),(1376,111829881547431942942285874),(1377,8120623136),(1378,116009685147786),(1379,884828),(1380,131953073455153),(1381,208914793455708),(1382,13208990287230585815110),(1383,58830046847058),(1384,1094495120404332698),(1385,136903225057464),(1386,3449191),(1387,1026944424931451080),(1388,123314123386405015691821122),(1389,120410617782426),(1390,128108205932745),(1391,235850210787342),(1393,56630755123222),(1394,123709756670109),(1395,66528171884636),(1396,8892357587952935330001),(1398,50032745693198),(1399,53332421574688),(1400,8486529218330922451144),(1401,968360791773462561),(1402,1085492869623087313),(1403,136905439903956),(1404,175925618794525),(1405,7707615265940159934453341049266210),(1406,2176940998273362272278),(1407,8855419042361449373723),(1408,134706416558269),(1409,277331515939638287204440408098),(1410,12765561280205473407007),(1411,6678437513345541177480),(1412,1026942225773822109),(1413,133605361377430),(1414,133605831188693),(1415,1094498968963555482),(1416,1013430326775750810),(1417,16712106153),(1419,1666398390298886194),(1420,1292565532004048925),(1421,199027308986435),(1422,846853145309220564801958363154),(1423,12322934004627232448586),(1424,837768498281513018),(1425,53332421525578),(1426,2028466291749516060052333485178886),(1427,1099011915513651410),(1428,157783878352922),(1429,8117288054694178029595),(1430,29319698112917294823981078),(1431,12987052816778924843040),(1432,73752592532275843088703636),(1433,1085495067505189009),(1434,1630365194696540234),(1435,1121528813870252208),(1436,12618090908207934595091),(1437,130306826453197),(1438,1121528812326477993),(1439,1053942375947018294),(1440,136351656902713),(1441,132502963167313),(1442,8412701700842472407194),(1443,74960116147105199498666038),(1444,133605831123122),(1445,1116971880478400527),(1446,68916704768357243251392650),(1447,123709018054801),(1448,208915330392156),(1449,1094503917571096746),(1450,13577312604388663763017),(1451,8412728728488221343889),(1452,8929282601847367581901),(1453,156546838469044241108595462569802571333638),(1454,1414162721943052317),(1455,123709823754443),(1456,199027308847139),(1457,9150670557827942711496),(1458,136905439903965),(1459,1657386792527921249),(1460,61057026490673648194666635),(1461,1558304301049438237),(1462,1026944420635943057),(1463,1121529913986040021),(1464,8634067138824306352275),(1465,25503375452),(1466,32040223802813787805122570),(1467,12507189738243388162054),(1468,2332724718724998253256490438705158),(1469,819742001720664094),(1470,1657386792460812385),(1471,12323415953557894160398),(1472,6641602578040927420431),(1473,8412728729038446862481),(1474,73451135908185524089356503),(1475,123615100291544634567647238),(1476,571983915489858026226276548746),(1477,1008908581313396769),(1478,56221766037669437796352171),(1479,1094504467595583690),(1480,175929981050912),(1481,15906644173),(1482,1094498968694907027),(1483,1085496716369977517),(1486,67707963312575267686416417),(1487,117279825469321911719968800),(1488,1116992773749678110),(1489,3514711),(1490,28723388447),(1491,1117024661197946937),(1492,931005871429635980159749652510),(1493,711654509138894890),(1494,123616834470147793982201890),(1495,122407096840658888262115334),(1496,9187577560622870356153),(1497,175929981067296),(1498,11807033219734508593184),(1499,1080950781651591198),(1501,1540287703315832914),(1502,72846340961464289745772680),(1503,1080966171660525626),(1504,9187573052624927801524),(1505,1094503916833038551),(1506,14430126215),(1507,208923920891996),(1508,11437373169657520209951),(1509,1026944424931295389),(1510,9187573052624592257192),(1511,32040223802816536584192010),(1512,777458384895053156020363075624),(1514,2211030263823540322784191168659484),(1515,136905574121529),(1516,8264852964895730442270),(1517,75264524664630714949877934),(1518,1094498419207758029),(1519,175925417476121),(1520,465561775529117575924051373723523234676770),(1521,819754099772031030),(1522,8560329705972183711912),(1523,279807395206457740615961870370),(1524,1080950781652107297),(1525,544988887333396560),(1526,12765556771658043711519),(1528,19260702752),(1530,120960977551507),(1531,1080993118353596618),(1532,62129386946608),(1534,1044962122311000233),(1536,8966198612941531087050),(1537,74962366992199753001500882),(1538,14430027799),(1539,896341132625904374340834295882),(1540,247615514129584100224161562642),(1541,8670987648019666911370),(1542,544998782736465952),(1543,1013430326641557661),(1544,1116979579208007713),(1545,13208386729564038815782),(1546,828762947891413043),(1547,9150666051479267508390),(1548,127008761233447),(1549,224308023345251),(1550,1080987063387693087),(1551,1080987066475348001),(1552,931039717331005828323848421448),(1553,968374535803076641),(1554,13651113095330338922551),(1555,1085496718383489169),(1558,1666456664415027250),(1560,15100805213),(1562,616564261504849560192244039702),(1564,119860794843274),(1566,1062978719844090057),(1567,1008921229120831632),(1569,127008761258150),(1571,1089990971021230278),(1573,229256295506012),(1575,1085494518957662409),(1577,8966203116541158547657),(1578,118210789040281),(1579,127008023060630),(1580,132506990485703),(1581,118210788843673),(1582,98416425255046),(1583,127008022667399),(1585,27985281116),(1586,8966135548799832473746),(1587,9187568552323835527389),(1589,208914994782253),(1590,9150679564477508763822),(1591,1094498968963571890),(1593,73450582456316567458594962),(1595,916177787583101432530488442964),(1598,1085496717980950733),(1599,8966180598543021744346),(1600,127008022642823),(1602,8523413684433464967302),(1605,1085492869623152852),(1606,6789122481387425939603),(1609,1026919682631098536),(1611,129204025663563),(1612,15369437304),(1614,11437499272096421175334),(1615,15772459226),(1616,128107534688406),(1617,27649245216),(1618,1121528813870399654),(1623,129207784546474),(1627,8855274911783164182555),(1628,1085496717980573866),(1629,8707921672960638042284),(1630,187),(1631,1080993118353195178),(1634,9150404814659709632569),(1636,1035914781552861214),(1637,810742502202261534),(1638,1117026313418776754),(1640,1085496168627437740),(1641,1040455773099180166),(1642,1094503917571063974),(1643,1094503917638443174),(1644,995415378779332754),(1645,1053962723422060682),(1648,8892375604000980631728),(1649,1504261105521393734),(1654,247615514129579596624601300998),(1655,121510666248348),(1656,1013429776415981724),(1659,6715326496793754263686),(1660,1085496717980590253),(1661,990912328102027403),(1662,1094498969366208720),(1663,13577348635934797389872),(1664,1085494518957547689),(1667,1121528814205984944),(1669,1896078671618916402),(1672,123709823328401),(1673,3121495),(1677,981871586695684126),(1679,124806650757288),(1680,1121523315976298665),(1684,1116992770998689846),(1686,13872496542763753201720),(1687,1099011914909573335),(1688,133605361377415),(1691,1612345298024849446),(1692,1040418382992457758),(1693,11437499272096421175318),(1695,1094495120404078731),(1697,10671554584),(1699,810742502202212376),(1702,963853886832238615),(1703,1008905284121591904),(1706,1035926881885814886),(1709,1819518574713471015),(1710,11437373169657520111647),(1714,11585897409256630927404),(1717,968367938397724810),(1718,9187311814154826997899),(1721,2040037),(1723,1035914785915191329),(1725,1504258906229702670),(1726,123709018071193),(1728,8744693534779314937998),(1729,14942313113000029519938),(1731,2434178864865948503441732438204450),(1732,8892357587952934846621),(1733,15052993577442286829634),(1734,1058470171944280203),(1735,1044962122311319761),(1736,1116992773615460380),(1737,1324114368224616471),(1738,1414224295198384181),(1739,56825306493165181198278795),(1740,13577312604388730839117),(1741,792729752825872427),(1742,1914089222441812010),(1745,12470512453119216607250),(1746,117269494108169190139822114),(1748,1085496717511073962),(1749,1825580289944514910987658006249487),(1750,6510018591),(1752,10551974491763392094230),(1755,1085497267669303441),(1757,123709823361177),(1758,8892357563211104788625),(1759,15369650290),(1760,1116992772810154000),(1763,118479157797546218477649944),(1765,206716307021912),(1768,136905372786872),(1770,9187500967539139477657),(1772,6493974569610130817105),(1773,1103507265045233832),(1775,66498483964537087903039633),(1777,136905506594969),(1778,16616688715104353277841031299877453839),(1779,7859141725703172726920),(1780,810742502202245148),(1781,1080962878159519856),(1782,111829881506892948957519927),(1785,616566986052654815771297906832),(1787,1026919682966642856),(1789,1414190210337882157),(1790,6862891436128740794384),(1791,1080947480969617441),(1792,86871619936289),(1793,1080950778497736734),(1796,981886983817895994),(1798,123705326968925),(1799,12322934004626560786446),(1804,114855996481561209680584762),(1805,8966131047949990625436),(1806,1094501167986827464),(1807,7707602885632002750736850020007970),(1808,1094495670428688586),(1809,981871590654828571),(1811,12322934004627232448526),(1813,66528171794523),(1815,1012731670665631262775934468128),(1817,56825306493165181198278796),(1818,86871888371745),(1819,1035914782559707169),(1820,5829828728713110102049),(1821,203417369329699),(1824,5756041752418271895585),(1842,1094498968694874259),(1846,1035948325248606408),(1849,9187568551772603121808),(1851,128108541304966),(1857,990912328639283339),(1859,127008761372807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76c23c837901b5 0x116453641db908e 0x215c5b78575087e 0x11e41f281a710ba) (w 0x1c8453944ad83b6 0x1bfc5c884471536 0x21842e4821310ce 0x21544268843095a)) (q (w 0x21640d3885d08f2 0x11a43e9874303b6 0x1f45ba8358895b 0x2e443c887390532) (w 0x218407482131356 0x69c42e847910aa 0x21440a684690e86 0xf94256885b1786))) (q (q (w 0x196642587491082 0x15d422c85b71031 0x21440a6865916de 0x215c256885b1786) (w 0x1d2442081a710ba 0x12b60ed83e51096 0x5ec55684a91b0d 0xe1c1c286c10272)) (q (w 0x541e38539107e 0x1ff4256851711ba 0x76c23487430de2 0x212c1f2865b08f2) (w 0x215c42a884d1086 0x1d2442081a710ba 0x264c4c6417b997a 0x107c73941a780f6)))) (q (q (q (w 0x1fec27c8a5683b7 0xf9634082bf0f2e 0x28fa23cccd506e1 0x3802254c5190a36) (w 0xe8a256c8531a86 0x187456344f98cf6 0x14f429d89d08a33 0x19ee63783708cb3)) (q (w 0x3ae42e80eb1201 0x176a348c0e502f5 0x168c6ed45db8f7e 0x19f633e83708dc3) (w 0xd521cdc39b06e1 0x198c33e46f18e62 0xd5a331c46b0b02 0x31fc1b8471b8576))) (q (q (w 0x1e4607b80608e63 0x383a348c6911a99 0xfc430347bd80f6 0xfb421e425784ae) (w 0x1efe40a83708c0f 0x344240ac79f0425 0x21d241fc23f002a 0x902422c9cb0bf6)) (q (w 0x38443c81b3047e 0x6640d684d303ea 0xe6467783508483 0x1b04013867f067e) (w 0x383423487fd1596 0x38443c889f047e 0x9e0d684d303ea 0x9c120c83f0481))))) (q (q (q (q (w 0x3840fa8879035a 0x904269402789a6 0x6b443c81f501c2 0x192c1c088be8483) (w 0x174c26f8351888e 0x1d0c3e987fd155a 0x227c4518e0d08d2 0x90444b888f110a)) (q (w 0x21e40d6883f0332 0x9c26980e103ea 0x90608e8d10804f 0x11a43e985d306a1) (w 0xcdc5f386a086a3 0x1d6c3908383066a 0x9065028240888f 0x9e269825f004d))) (q (q (w 0x20d2000c0010db5 0x9cc314425f837a 0x20740dc88188c97 0x7340de88408d43) (w 0x250450946a18d42 0x1a042e646db8b16 0x5341ab481988e6 0x14843128792903b)) (q (w 0x52c1f785048f27 0xfce0a383f2907f 0x2c9a423cc090871 0x2f42349cc030d26) (w 0x215e11c82bf064a 0x237622589971319 0x1b924c9c08316d1 0x29241b846e5836a)))) (q (q (q (w 0x269e2c5841c932f 0xdc21b7c36f1145 0xb2c1b8448b8916 0xb3e16783708597) (w 0xdc233bc67706e1 0x19e41b846758cea 0x162e2c583708cf3 0x12622c4c65b0b11)) (q (w 0x120c1b844998cb6 0x121e24383708907 0xdc2244c48906e1 0x123c1b844918922) (w 0xb6632d82d8891f 0xdc2347c68f06e1 0xb4c1b842d585aa 0x1f4632d87d085a7))) (q (q (w 0x163a502cad106e1 0x196c57b458f8cb6 0x29b658783709493 0xdc23fac7f506e1) (w 0x300c1b84a7397ba 0x2b4632d8c46955b 0xdc252dca5b06e1 0x26bc1b84ae198a6)) (q (w 0x2bae6368370935f 0xdc257bcb0d06e1 0x196c6334b0d9692 0xc4e1898370961f) (w 0xdc258acb8f06e1 0x196c1e24987930e 0x262632d8988878b 0xdc24c8c65b1321)))))) (q (q (q (q (q (w 0x2a041b841bb8376 0x239e47383709503 0xdc25a4cc7306e1 0x30041b8480b9016) (w 0x26c632d89b096d3 0x2d924f1c9e306e1 0x196c5804b658cb6 0x2dbe5d883709603)) (q (w 0xdc25c7ccfd06e1 0x1a6c1b84b99999a 0x284e50983708d37 0xdc25cdcd3106e1) (w 0x196c3b14bb19a5e 0x205e40b83708ec7 0xdc25dccc6506e1 0x2a0c1b84bd39a7e))) (q (q (w 0x2c2e58583709507 0xdc22f8c5f106e1 0x2c9c1b84b5396a6 0x2f7670e8370964f) (w 0x2d625f3ce1b06e1 0x39941b84b598cb6 0x29f653e837097df 0x1f9a20dc65b0835)) (q (w 0x541b847e78cb6 0x33e0678370802b 0xdc25f9ce2106e1 0x27441b845fb8bf6) (w 0x48e32d812293a3 0x1a62339c67306e1 0x196c24946998cb6 0x2fee66b83708927)))) (q (q (q (w 0x13021b1c36306e1 0x288c1b844c18cb6 0x25b632d896c9447 0xdc24d1c65b1345) (w 0x1e1c1b84a419482 0x192632d86488f0f 0xdc25e1cbc306e1 0x2f041b847bb8f76)) (q (w 0x107620e83709783 0xdc2406c80d06e1 0x2f341b84b95972a 0x4460888370979b) (w 0xdc2448c89106e1 0x16441b841a98352 0xd6e1ad83708b23 0xdc249ac65b1269))) (q (q (w 0x26041b846b58d6a 0x228645083709303 0xdc2434c86906e1 0x196c1a644e789ce) (w 0x24ee49d8370869b 0xdc25c2cb8506e1 0x196c0ed41d783ae 0x13e627c837083b7)) (q (w 0xdc232cc65906e1 0x378c1b8465b908a 0x9e0138370908b 0xdc236dc6db06e1) (w 0x269c1b846938d26 0x269e5c18d1086e3 0x1b3c1a9826f070d 0x1d34194832505fe))))) (q (q (q (q (w 0xb6c35b43538dbe 0x2a261018a889707 0x2325ffc48b19b5 0xa8c0064c018656) (w 0x160c6ce42a3854e 0x11ac44342a78cda 0x245418689129807 0x240446788f69813)) (q (w 0x245c467890c9853 0x30be15f856e9857 0x1fc0d04c338656 0xe741fb83c4986f) (w 0x2d445ea86be878b 0x297c2a14bd58d02 0x3106191856a9877 0x6ac05080650209))) (q (q (w 0x311e1be88d4988b 0x312643581b31116 0xac2382c7050aed 0x6b4626c127020a) (w 0x5fc62282b098a3 0x284032870518a2 0xac2382cc49035a 0x5fc06888ab0206)) (q (w 0x31346248065035a 0x31166248065035a 0x23ec6228de708b1 0x4c2622cc49035a) (w 0xddc1b64c4d835a 0x140c4824c5184fe 0x107c08384b300c2 0x23ec0c481ab0a2e)))) (q (q (q (w 0x12ce21f8c49035a 0x12cc0ad8105025d 0x313406982b118a2 0x311404f8b6d11ee) (w 0x31240d688fb0e0a 0x20404288aa8967 0x1c165b682b0810b 0x3440428c4911f6)) (q (w 0x12ce62484b3189a 0x3440bf81031155 0x1940d681050252 0x6045ab41039892) (w 0x40c382417f81aa 0x1d4a081cc4911f6 0x1c1662481ad11f6 0x38cc5abc27f06d9))) (q (q (w 0x56c04f8377160e 0x1c1415881050102 0x4840818c49035a 0x1d4c15841218966) (w 0xc545428b3e82b7 0x20ac0d5815d1872 0x11645f189010562 0xa54124843f1576)) (q (w 0xc8c47d809f0142 0x35417881030966 0x31240d681210252 0x40c042815a8207) (w 0x48409480d111f6 0x2352042cc49035a 0x23ec5b682b10112 0x2db462440899892))))))) (q (q (q (q (q (q (w 0x2642bf410391f6 0x29204cc03d1796 0x2f8c1d1827f083e 0x19e42c882f50d1e) (w 0x292a090c8d711f6 0x24145a38b511a26 0x33640908b010d66 0x19428b8b0911ea)) (q (w 0x41407f806113ae 0x374092811f020e 0xda415881590356 0xf462481ad11f6) (w 0x224042803b006e 0x412090c10311ee 0x5640d5811f1b2e 0x21401b8c49035a))) (q (q (w 0x40c15881210112 0x2146238660810b 0x2260bf8128810b 0x2f2c22f81cd1049) (w 0x6b447d85790afa 0x40e04288491892 0x212408181cf11ed 0xaac4e14085810a)) (q (w 0x41647d84428207 0x23ba090c0850119 0x39c2a1412586ea 0x1841d28ad082b3) (w 0x297c3de844d0876 0x15e441285390a7e 0x2404623888b020a 0x5fe082882482b7)))) (q (q (q (w 0x23f42f78a0702b5 0x78415a882482b7 0x2404623888b02b6 0x15d421f81a682b7) (w 0x39c36e8a07039b 0x21452f85430bde 0x23ba158c8251116 0x2c14092426384c6)) (q (w 0xc5647a83e7024b 0x23542f787990249 0x26ac13188fe824b 0x4940428a5f07da) (w 0x17bc3cc88d5062a 0x14e447a858f1116 0x311c0ef82b10a2e 0x23ec0ad8a71020a))) (q (q (w 0x39c1a681cc824b 0x414412898d155e 0x494445808511f6 0x311c2f78a070dba) (w 0x19ac17188e282b7 0x2ebc3d885850cca 0x2bc0a5802109fa 0x29744d582d10872)) (q (w 0x209452f898d0e76 0x1b7404288f11152 0xb43f185ef140e 0x24040828825089a) (w 0x311c44588f502b6 0x2b94010c1250b4a 0x297c5bf873a824b 0x311c4458085104a))))) (q (q (q (q (w 0x41450386dd0a72 0x49421f80210bde 0x1bdc52681a68043 0x10e429c8496824b) (w 0x4cc0a68a4d11ea 0x2141c385b70e86 0xa7c2268c471116 0x41452f8105104a)) (q (w 0x23bc4808c471116 0x23ec557815882b7 0x41452f815b010a 0x520accc471116) (w 0x296c5c241cd8a72 0x23ec0ac81cd1916 0x297a0acc15b0042 0x2144ef8105820a))) (q (q (w 0x56e4778c471116 0x143c099873b02fd 0x222c04280610916 0x5fe0108539188e) (w 0x41662381051115 0xcdc19a82990d9d 0x2abc48081210426 0x67407a80e70dea)) (q (w 0x5fc25b8105033e 0x22a447c815b11ea 0x222c04288fb11e2 0x56448288ef188e) (w 0xdd45f2410593b2 0x41608d810482b3 0x1fea0adc51d02a1 0x31643e6417f8266)))) (q (q (q (w 0x357464e888c84c7 0xb4619689a88563 0xc161838d930609 0x1792183c4db1001) (w 0x71c6f443158e66 0x30c585434d8022 0x208a1b4cb490cf6 0x145c3fa86b70646)) (q (w 0x2145418a6d0a1e 0x16345d8867f0916 0x19ec1b18bb088bf 0x4dc22f436386d2) (w 0x2b6c5cd89d11156 0xda433d82d50916 0x2e6c4f142d591f6 0xb520b7c36902de))) (q (q (w 0x5be1b1816f15ee 0x2e6c45580c11615 0x122c5f9850f00be 0x187463186f885ab) (w 0x222c43586170ada 0x5ac4068bd311de 0x142406088ab026e 0x2e6c16a8517010a)) (q (w 0x4de2458b0b01ba 0x19fc16a85170cb9 0x28141fe8c5d0cf2 0x122c5cd8b0b026e) (w 0x24040d48b46826f 0x27ec2b687d71116 0x231c404880713a6 0x37428b80850d82)))))) (q (q (q (q (q (w 0x21ac56b88f71616 0x5bc2c683b91612 0x6a616a88fb130e 0x1144458b470d2d) (w 0x19fc33c86b5056e 0x22a447c88ef0352 0x145c245808511e2 0x2c2443585b31616)) (q (w 0x16341dc8ad711ee 0xb5447d898702de 0x1c2a022c11b026e 0x17bc0a88a0707ae) (w 0x23e43a884d509b2 0x18427a808511e2 0x46e2fb8449008a 0x27146e8824517c5))) (q (q (w 0x67209bc5fb194a 0x1dec03e86c51456 0x1d6c51f8b870da6 0x14940b7c0ef01ea) (w 0x2cbc30c839f081a 0x21447888a911f2 0x6a6022806109ea 0x1fd42e383991425)) (q (w 0x11ac593867f0d4e 0x1e9c51689a506ca 0x241451a81a90f46 0x114030858b026e) (w 0x11040b741378ac2 0x241451a8ab10c32 0x21447888a911f2 0x1584022806109ea)))) (q (q (q (w 0x2b320b7c5ef13f6 0x1e1c34781a98b02 0x2b5424d848702de 0x297c21d42d5805a) (w 0x171c327843f08b6 0x31f431585810b56 0x2cbc24f8bba86c7 0x2144828a3502de)) (q (w 0x2e8c2b0804500c2 0x1ada0b7c5ef13f6 0x5bc2f3808501ae 0x2b5416a83630746) (w 0x17940168a070e9a 0x4dc47e88fb0bde 0x46e477811b1202 0x1d0c57c875d16b9))) (q (q (w 0x1bdc14b829b0e72 0x297c39d89950df2 0x21447c89a7104a 0x3bc0c780e711f6) (w 0x21ac09c804500c2 0x46c47b88ef020a 0x10c4476864481cf 0x21ac09c89b900fa)) (q (w 0x1ce447b89d3020a 0x3a446785e514f2 0x21447888a90cda 0x3d42fb890111de) (w 0x23f44d785c7097a 0xe9402280610762 0x33e4642411b81ce 0x2c9c5dc86e1000e))))) (q (q (q (q (w 0x177c1d18487161a 0x26bc123811b18fa 0xec447e858b08f2 0x18447d80e7074a) (w 0x1f0c61040e7808a 0x11bc25385cc8237 0xf441d685aa826f 0x360c694811a82df)) (q (w 0x46e48288f111f2 0x22aa16ac2ab1101 0xb621b1c16102ca 0x21461443ad85d2) (w 0x103626c8a6e87a3 0x21d222dc7e30059 0xa946e8835d05e6 0x11cc52b42a58552))) (q (q (w 0x11be4278a1e88bf 0x125e0b4816b115d 0x387a259c1ad0709 0x34b426b84df064e) (w 0x269449288bd0eda 0x2b540b180e91472 0x27f45974163805a 0x187c15343279766)) (q (w 0x21e435c88328a13 0x82c1038ccb035a 0x1b5c410453f841a 0xc2411b819703c6) (w 0x3a421f86d914a2 0x251c4b28ce3005a 0x63c106820b1702 0x327c55988fb040e)))) (q (q (q (w 0x8341038d73198a 0x200c2de82110416 0x1674180859d0b3e 0x301418442378b3e) (w 0x8341038d73198a 0x3312180c8fb0416 0x81c106832314ee 0x8dc303457f8416)) (q (w 0x1ba11bc94712c2 0x25c447d84cf0a7e 0x327c4b2406f9ae6 0x1bc4b48a61046e) (w 0xb43368ad51402 0x357449b8301074a 0x35cc4b8857f062a 0x8de0c7880311f6))) (q (q (w 0x13141d285c11271 0x81c2ce820d08e6 0x28a4108859f0416 0xe842d1859d0376) (w 0x82c45980f7128e 0x23ec0168207041a 0x15e2180c2371006 0x1d0c2598315802a)) (q (w 0x200c2bf830108d2 0x34b42de89608603 0x167c2ce83010ec6 0x82c10682070afe) (w 0xb44d282370422 0x1bc4b48d7312e2 0x2262037c803031e 0x232037c06f0e92)))))))) (q (q (q (q (q (q (q (w 0x23ea11bc2fb0afe 0x8de1f1823706f2 0x15f429c84630699 0x1a040b189690af2) (w 0x1bc1058207041a 0xbda0b1c237035a 0x8345208dbf0922 0x35cc4b8816305ef)) (q (w 0x22cc037837911f6 0x58e103820d0416 0x357464e89111131 0x15fc2de82f70422) (w 0x58c4b089f111f6 0x81c2cf859d1166 0x1b64037820b041a 0x6544dd4163805a))) (q (q (w 0xe9429c83090aee 0x16ec66588790422 0x167c4b0837d0b7a 0x15fc47d8237035a) (w 0x82c103806f0b3a 0x133c1c142f7841a 0x15fc17b8d2d12d2 0x280401686d9134a)) (q (w 0x1d8c23487430cda 0x8342ce85a31762 0x25c4103806f0416 0x15da17bc1631ae6) (w 0x25a42e4845d087e 0xdec43c853f0a72 0x25c417b89f11aaa 0x58c5d88d730ec6)))) (q (q (q (w 0xb433689a514f2 0x81c2cf85a30b3a 0x8dc0d6820b041a 0x3262037c3e300de) (w 0xdf44aa41638646 0x58a037c3e300de 0x23ec03783851766 0x1be23487431006)) (q (w 0x6120b1ce391175 0x17ba02fc05500be 0x7744cd4207949e 0x83656483868417) (w 0x8de0d6805f09a5 0x160c01682bf1a15 0xbde3d7875f115e 0x110a180c4990029))) (q (q (w 0x1bc125434d80de 0xe8603783a28497 0x1ffa1d1c06f1699 0x1bc57a444380de) (w 0x12ce0378aac88bb 0x32007c06f001d 0x1bc004400d80de 0x133e0378b0e8013)) (q (w 0x2a0229fc06f1611 0x1bc5a2457f80de 0x16760378a3c8b23 0x322a22cc06f08b1) (w 0x1bc470459f80de 0x16de0378ce08b47 0x324a2e0c06f16d9 0x1bc2fc45fb80de))))) (q (q (q (q (w 0x181e0378dbc8bf3 0x2b5a327c06f13a1 0x1bc5e5465d80de 0x19960378aba8cc3) (w 0x2aba188c06f0621 0x1bc6fb46d780de 0x1d760378af08e0b 0x1d4a3afc06f15d1)) (q (w 0x1bc1ad475380de 0x1d8e037887486b7 0x269a321c06f0c85 0x1bc1cd47a780de) (w 0x1ebe0378b848737 0x196227cc06f09f1 0x1bc6c4465980de 0x8fe037823e8f7b))) (q (q (w 0x1a4a0ebc06f03ad 0x1bc32d469380de 0xa8e03782a28cb7 0x22204cc06f0131) (w 0x1bc152408980de 0xa9620f863680df 0x11fa2f9ca890be5 0x81c24e80b716ee)) (q (w 0x11c03f83b115c6 0x361a23fc5430d92 0x17b40468213094e 0x211c21d44a79536) (w 0x1f365db83868c6f 0x1ffe48e80f71185 0x1f2421a87711635 0xe2c2f780e9140e)))) (q (q (q (w 0x2b7a3b8c5f7071a 0xdf444785ef00f6 0xaac414838d0716 0xddc44747718ee2) (w 0x1dc63b883e2900f 0x20ae29f8161030d 0x15b4423c375120d 0x3dc3f9878b13a6)) (q (w 0x21d62318b4e9093 0x10fc5048ae5123d 0x28041ba8437120e 0x1ec0db8a250dfa) (w 0x213434888751052 0xe3c1c6838b0dae 0x241c09c86e6836f 0x1b9e03d81b106ea))) (q (q (w 0x4cc32e84810a1d 0x212413b891f123a 0x78c018884d0ee6 0x15f46db8657035a) (w 0x20a423182ab08c2 0xe3c0db886f0dce 0x9720dbc7711252 0x247c657851d04a6)) (q (w 0x2b8440b83690742 0xdd4483838f0b16 0xe1442b838684bb 0x1f943a686df0dcf) (w 0xe4412e82bf0cd6 0x241c17d838f1246 0x24a40db892106ea 0xe4455c425d8ee2)))))) (q (q (q (q (q (w 0x1dce48386fd871e 0x19945d98b37125d 0x247c3b9858b14da 0x4cc1ba8907114a) (w 0x1f84414866f0556 0x1e0c03d874d13a6 0x3dc3f9885f0f16 0x24840e0825d123a)) (q (w 0x24a41c7838b036e 0x2fb20dbc8d90ee2 0x2f0a12ec38f071a 0x31f45d883a10962) (w 0x201a3b9c58b15c2 0x82465d4783836e 0x205c1d0862b0496 0x6dc4478ae106fa))) (q (q (w 0x1e0c3b889290b16 0x247c2df886e8f17 0x31c57b8a6d0316 0x1a6c1d082d7017a) (w 0x82413c827b0496 0x98c5ed8cbb04a6 0x162c17d838d132e 0x24a41be8783120e)) (q (w 0x31e0db888f0ee2 0x16746428d010781 0x18ac2c5869b0fd6 0x14742a2418b8c5a) (w 0x2e3c2438921123e 0x1a4c5f2864d0062 0x1874189818b040a 0xe3c1c6837d018e)))) (q (q (q (w 0x162c0db888f05f6 0xc63c587711252 0xc4063c45b0df9 0xc41bb89068063) (w 0x20a2018c1b7111e 0xdf4447418b9666 0x1ec21f818a836f 0x19b4500843d086a)) (q (w 0xdf4447838d0716 0x19c42d5418b8b8e 0x249c1c8838b0316 0x6da018c8d90062) (w 0x24fc2ba418b8ffe 0x10d4490843f0c7a 0x2b5450085ab1316 0xe341c5802d0cda))) (q (q (w 0xc449589270722 0x2364063884684c7 0x6de12e81b6818f 0x6dc48f83690315) (w 0x162c2f787991746 0x98c0638375120e 0x2cd2063c2fb11b2 0x31c494866d0f96)) (q (w 0xc44958391071a 0x31e28c8b148063 0x2e220c5c4870f0d 0x6de10482cb1732) (w 0xc4478837911b1 0xfdc1d1850e8063 0xd8460585a08413 0x19d433e8bb905da))))) (q (q (q (q (w 0x1c00289af048e 0x97623c82270b16 0x2e3c33989410afd 0x26bc2c58399161a) (w 0x98c640849484c7 0x89c003802f04ba 0x5456e425d88f2 0xa4440b8caf0742)) (q (w 0x32144d7847906ea 0x125213dc25d0b16 0x10040058bb904c6 0xdd41488b53195e) (w 0x9742c58c8508f2 0xc6433e426384f6 0x2c3213dc4790b16 0x98c23c858b0632))) (q (q (w 0xb2c16684948597 0x2c131847904f6 0xe842d18b5e84f7 0x178c5e683190cfa) (w 0x1a6a123c2470b16 0x91c18f8319036e 0x98c4d784790b16 0xb4c0f841b784f6)) (q (w 0x302c5a94247961a 0x98c13d8247036e 0x6de2c5847904ba 0x310c18786b70965) (w 0x91e2c58caf0742 0x91c5dc84e10965 0x100400585f1092a 0x2d4c1d083db0772)))) (q (q (q (w 0x91e0db858b195e 0x91c3478b6f0d65 0x80c2fa8a1284bb 0x141e042638c72) (w 0x32bc5a984830802 0x162c1238399036e 0x17845fe8aea800b 0x91c5868cb90dc2)) (q (w 0x974002858b0cea 0xc740ac8bb884f7 0x80c2668c170bea 0x265c13d863904c6) (w 0x91c5868399195e 0x2874002825d0b16 0x162c58caf16a6 0x162c4bb87310ae9))) (q (q (w 0x91e2c58b8e82b3 0x91c36d8361102d 0xe641ce8b0d16d2 0x140ac860d0b16) (w 0x5645c983a0848f 0x2c134425d848e 0x1b845f285f106e6 0x16dc0dd82430516)) (q (w 0x310c1ed83b916d2 0x18340db858b072e 0x91c002815904fa 0x52c0ce400584ba) (w 0x199432a415980fa 0x6ee5f8819a836f 0x90e14f81bd1441 0x91e2d582dd0cd5))))))) (q (q (q (q (q (q (w 0xe8212ec4590aed 0x79c03642698902 0x3841a686a080db 0x66a13dc8cd03cf) (w 0x162c34d419b9652 0xa2e62b83a084fb 0x2c24789810965 0x2ecc4c142cb8b16)) (q (w 0x228414542cd9202 0x7cc13283e28517 0xa2c6578c810596 0x10745e042d78b16) (w 0xb5c2c5828b07f6 0x8a41018b8c85af 0x19f45fd82cf0522 0x123c5ca8bef09ce))) (q (q (w 0x32bc64082d703e6 0x232114c58b0516 0x13d4568428b974e 0x8c41c142d78732) (w 0xb763118621141e 0x1bd405a813502ad 0xfac0d08a3f0eb6 0xa9c30080510866)) (q (w 0x23244b3868505ba 0xc417180230b06 0x11ac06e85cd0cd6 0x16ac16b84c909a2) (w 0x171c1ed83231826 0xcfc35786b3078e 0x1f244ba897b0b06 0xb456a80e90fc2)))) (q (q (q (w 0x227c2f289d30e9a 0x16ac1e586a68047 0xf5c54e41358b9e 0x2bb427f8505008e) (w 0x11cc26f84d714de 0x34dc46040478062 0x12a20abc1e903de 0x111416bc15901da)) (q (w 0x17bc3a886970dba 0xf2c20542dd8062 0xb8e01885630952 0x320401783bf08f1) (w 0x13b4126812a805f 0x227a126c0d103be 0x37944dc427784ee 0x1b7415d826f0472))) (q (q (w 0x1cfc3f8808d102a 0x259c46485ef0d92 0x1e7c43f8917113e 0x1e9c41c430f8062) (w 0x6d40d8895b0627 0x6be43f889f035e 0x1b2404682ff0e7d 0xde448089170363)) (q (w 0x227c0b6813307c6 0x5a60b48161035e 0x19e2087c10f0999 0x2c2c061816d8ab2) (w 0x12440b4850f0a2e 0x3ac26e89328187 0x3ae061893d02d2 0x6d60188077089d))))) (q (q (q (q (w 0x4c412482811bd5 0xf405380a10de6 0x3440da883903ba 0x13540388cb70a7e) (w 0x150c36486dd087e 0x23242f781510d2e 0x227c48b851712ce 0x24f44ad889f01ee)) (q (w 0x12440b4850f0186 0x24044ad80eb0e92 0x28e45b9867881d7 0x15b457e86f9056e) (w 0x35f41a441b581ee 0x1abc58982cf07be 0x832140c6790d66 0x1b04404874d06fa))) (q (q (w 0x227c03182810cfe 0x14e432e887f036a 0x5a4287851701d6 0x30c49e89170922) (w 0x156414040639202 0x5a428785170cba 0x1c8c28740eb8922 0x22a106c49102d2)) (q (w 0x37fc13a853f0c0a 0x2f462e81ab06fa 0x3a451c820d0cf2 0x1244287800b000e) (w 0x3ac4ad81ad02d2 0x14e460e408b80c6 0x18c045889f035e 0x18e24881690a1e)))) (q (q (q (w 0x14e443f81af0369 0x22e44f89170a2e 0x22c4ad81c1064d 0x5a42878517113e) (w 0x260c061893d0922 0x71c189885c8117 0x3ae43f8275038a 0x162c3368a010e3d)) (q (w 0x6ac03887f519b6 0x14e44ad8dff01fe 0x2c0d680eb0a76 0x124428a83e70a1e) (w 0xbec5d3808d02d2 0x22e061893d0116 0x30e24882d302d9 0x18e48080630115))) (q (q (w 0x5a428785170185 0x18e65e849100c6 0x22e46f84310ea1 0xdf444f807b0fd1) (w 0x6b441c891710fe 0xa5c14d8a588187 0x1ec2a08a3711ba 0x77c44f895b01ee)) (q (w 0x4ac0d680c303a6 0x24044b388c91072 0x2bf443f40c38062 0x2bf2075c1ad03ba) (w 0x20ac07fc87f035e 0xadc0758127007a 0x1c0058c5d017a 0xdf444f80f7113e)))))) (q (q (q (q (q (w 0x317405e82b70186 0x240448b80070016 0xb6417382df075a 0x24f440183e300c6) (w 0x15c43598982817b 0x2f4480885d056e 0x18c16c82e7127a 0x317426683e306f2)) (q (w 0x2f606580070016 0xc2c6ad82170da1 0x30e01880f71792 0xc3a065c1c1113d) (w 0x6e447240eb996e 0xbb416c412781ca 0x49a05ec063017a 0x40426641278656))) (q (q (w 0x32f440180bc82db 0x6be2c1897a817b 0x1442044c0990111 0x614142808900d6) (w 0x3440ef8539030e 0x22607f889e80d7 0x22429c870d00d5 0x1ae65e891702d2)) (q (w 0x78441c807b0df5 0x22648082bf145e 0x21740448cb704ed 0x240415f80f700d6) (w 0x18c65e89171006 0x542035c93d113e 0x86c22083b107ae 0x1b44369871515b2)))) (q (q (q (w 0x150c0a4807f0116 0xc42f78a070d92 0x1b6418582330382 0x2324055802d0ade) (w 0xafc035895b12ce 0x3dc0318cbd122e 0x36c2035c89f127a 0x200c48040899632)) (q (w 0x2c087406b80d6 0x143a04cc06b091a 0xcc44c189db0a7e 0x1e6c2b7887f0646) (w 0x1b7444f885d01ca 0x3fe48082bf0bde 0x3fc06680d101d5 0x245c0b480ab0132))) (q (q (w 0x123405e8063197a 0x18da031c74900d6 0x1ae21f85ef140e 0x171204cc1010f7d) (w 0xf842be40ab8a2e 0xfe276824d007e 0x1fe205ec03105ad 0xc436640eb8062)) (q (w 0xe018800281ff 0x1b4a087c0310da1 0xc42ae41698062 0x74e0188394836b) (w 0x1d6a0f0c031147d 0xc4384420d8062 0x9d601886c6849b 0x1a2213bc0310d95))))) (q (q (q (q (w 0xc43c042818062 0xb3e018870a850b 0x29ea169c0310f39 0xc45c342d78062) (w 0xb9e01887ce85b3 0x2f82176c0311b05 0xc46c5430f8062 0x3b601880ec8627)) (q (w 0xb2218cc0310de9 0xc46d542c98062 0xc9e01884e4863f 0x2a7a198c03113e5) (w 0xc441d433f8062 0xd860188a308693 0xf3a1b9c03115b1 0xc429343778062))) (q (q (w 0xe3601886468717 0x197a1c7c03115f5 0xc45ad43918062 0xe8e01885a6872b) (w 0x1bc203bc03100ed 0xc425443ad8062 0xf060188446877f 0x11fa1e7c03117a9)) (q (w 0x63c09d40318062 0xc061808cd88277 0x7d21edc7bd0af1 0x1fc2218c9e11066) (w 0xa7c6e044338272 0x17943a68213070a 0x21ac37288f6888f 0x2ecc4bf444f91fe)))) (q (q (q (w 0x122c287445b91fe 0x11fe13a81e088f3 0xdca247c6711825 0x22c2a1449587ae) (w 0x12a65db83828117 0x253c1d88b39063d 0xd54026835689bb 0x256c2e0885c86af)) (q (w 0x1e7c5f481c10372 0xbfc36444e1913e 0x10441c344e58e7e 0x139e13a86ce8823) (w 0x154227fc58b1771 0x7044464515810e 0x4c61a381308a4f 0xe640b0853f0a25))) (q (q (w 0x144e0328e38868f 0xd740be86950ec5 0x151668f85a08a83 0xbcc25a851715cd) (w 0x7cc165812b090a 0x54c30e82651ad6 0x3540d686110c36 0x158470085410512)) (q (w 0xb2e5cb85451c6a 0x99414985b90991 0xbce26681090402 0xbcc2408e2b0a5d) (w 0xb2c2c588110a2a 0x150414482ab0a8a 0x15844f08e01172e 0x7f413282928597))))))))) (q (q (q (q (q (q (q (q (w 0x178427682210a2a 0x6b4165803b043a 0x27841558e351c02 0x182c6c742218ac2) (w 0x87415480a70526 0x136c62042658bc2 0x17840cc8bfb177a 0x4c41448221043a)) (q (w 0x278471a803b01aa 0x8762b081ad1c02 0x110434588850c95 0x15cc3ec8079158e) (w 0xd1c297851d17d6 0xd042b580850912 0x17dc31d82510646 0x4c414484db045e))) (q (q (w 0xaa471a803b01aa 0xec428a81ad1c02 0x38dc0cc856113c2 0x379c122824f043a) (w 0x278471a8e010076 0xc3a10ec1ad0ac2 0x2e8c4428ba10ad6 0x2fac2f787d9140e)) (q (w 0x214110c3b109b6 0x126c0538379087e 0x38d406a81310512 0x38042b089e10076) (w 0xdb2098c2a9035a 0x80c102882b06ea 0x100410e42058732 0x3540418515040a)))) (q (q (q (w 0xaa471a803b14ea 0x15840d68e0113c2 0x9940988e36840b 0xec0d68199040a) (w 0x4c6700856113c2 0x14540848513013d 0x35409884ed0252 0xaa471a8e010076)) (q (w 0x4c60d6856113c2 0x4c433285eb0741 0x380471a803b14ea 0x15840d682a913c2) (w 0x81622487748263 0x876126877708a9 0x1cdc26c84d514dd 0xec4238847307e6))) (q (q (w 0x17bc3cc8ba30dba 0xec456f85ee845f 0x93e5058900848b 0x199a128c3d3139d) (w 0x27b45d942658b52 0x10240a842a9957e 0x17bc50384410872 0x67403f82188597)) (q (w 0x2f636480bd0433 0x741e58275077d 0x51c27d84350872 0x9dc07e42f382b2) (w 0x277c409807f01fb 0x138c0f0434182b2 0x1b740ac80ed05ba 0x111405e43478bde))))) (q (q (q (q (w 0x2f62f787990dba 0xbc6084803705e1 0x1a743cb85230479 0x220c0e1883c86db) (w 0x19844c881cc8387 0x8f611e887e839b 0x1d603a84af0999 0x17e201cc1090071)) (q (w 0x1ba407d437587f2 0x108c04f40fb8006 0x19842bc40a7814e 0x241dd89f8877f) (w 0x2603480670742 0x2782033c1ad062d 0x1d240d680670afa 0xc5e2be88cc80cf))) (q (q (w 0x19e3a481ad00ce 0xc5e3a481ad062d 0x15dc33081810071 0x4a406a80088073) (w 0x278401b82f1025e 0x19c18b81090072 0x134a004c749035a 0x1d240d680090afa)) (q (w 0xe671b89568013 0x7d2033c5271219 0x1d240d689e1077e 0x3820c0c00907c2) (w 0x60401b88cd069a 0x1d240f341818e92 0x198418081a483cf 0x1c06a85790a72)))) (q (q (q (w 0x6b40f381090252 0x79c08480750302 0x1d60c08007035a 0x1ee40d2c6170a8d) (w 0xa542108417087e 0xbc409782490e0a 0xa421683a1014e 0x4a406a866509c2)) (q (w 0x134c46681810212 0x1d40d689e10012 0x58428640098e92 0x33ec0b14029891a) (w 0xa626980090052 0x1d54129899307c5 0x278403384d3057e 0xf8a03ac00902c6))) (q (q (w 0x42c4f480a10106 0x1940d68075010a 0x2784466853f007a 0x58c0b280290f76) (w 0x14fa03ac4d30012 0x1d408080d10c0a 0x278426988cd0052 0x6240698b568053)) (q (w 0x132203ac0650416 0x27c1ec80750a0e 0x2fc1d0803d0142 0x6b4032805b07f2) (w 0x29e4f084d3119a 0x2fe29f803d09d9 0x2fc0c382e902e5 0x58c068848d019a)))))) (q (q (q (q (q (w 0x233400481ad014e 0x58a053c9e109a6 0xa4053816502c2 0x23ca014c00909a6) (w 0x7d2053c0290a72 0x29c05fc0e10f4e 0x43452140298052 0x76c3cb81c2814f)) (q (w 0x14d432181d708b2 0x6b42bc857d0a2e 0x13340838b1102f6 0x2143fd8368819b) (w 0x5ac1bd849703ee 0x29c00480cd0266 0x3863fd8084819b 0x24099837b092e))) (q (q (w 0x42086c0cd0916 0x71c0e28d470f4e 0x1e8410081ff03fa 0x1642008c0a70012) (w 0x16c268857d07b2 0x15f2094c1070356 0x44094809708b2 0x12040868a2f035a)) (q (w 0x316a008c1ad019a 0xbda04bc43d074a 0xf9c2fc80931886 0x7c42f78a07012e) (w 0x6ac266807108d6 0x214256863506fa 0x7dc1bd81cf06d2 0x6b405380091176)))) (q (q (q (w 0x17ca04bc0290022 0x18bc55b834b1516 0xf7421d858f025e 0x292450383a50772) (w 0x17e465085ef18b6 0x754038805b0902 0xdec58581ab099a 0x16e0d6837d020e)) (q (w 0x1f7c0ea80dd1865 0x193c2c640cd895a 0xda4406853b0a7a 0xdec04280cd08f2) (w 0x4404b805b1716 0x390445d405b8052 0x1bac08381ab0102 0x29c004805b13aa))) (q (q (w 0x16e0148011035a 0x5ac0ae8e411551 0xa4053801100b6 0x7342bc40118012) (w 0x16e71187fa8053 0x20643681b31119 0x308c040805b0109 0x25e3a48011004e)) (q (w 0x25e04b81ad0ea5 0x7d400881ad0051 0x1262014c749012e 0xe7420f8423151e) (w 0x20744be8b50812f 0x1f9454386df0ffa 0x11ac15f86810cd2 0x13fa053c4cd0452))))) (q (q (q (q (w 0x29c08084c707ca 0x441ff8067119a 0x1502053c749010a 0x10841d084650c5a) (w 0x41e06a820a819b 0x2672086c665099e 0x82c03a8059023e 0x434232841f148e)) (q (w 0x23340d689770fa2 0x13fc4f084d300ca 0x33408084c702c6 0x4440180a70512) (w 0x23341ec80090786 0x126202cc7490052 0x11941ce80970192 0x16426682290d32))) (q (q (w 0x23340d680a70512 0xf6400483c309a6 0x1d2401480111006 0x164205854680b3) (w 0xa400883ff087e 0x132202cc3a50e92 0x2cac3fd40978906 0x25c0d684c90956)) (q (w 0x21433280a781aa 0x134c03288cd18aa 0xa4c1f140cd93c2 0x15c02e8079052a) (w 0x20c1bf410d830a 0x43408f826b013e 0x134c03288cd035a 0x844234874313c2)))) (q (q (q (w 0x374144832d0612 0x4362f28733010a 0xa8c04d8d6d1549 0x8b44cb85468137) (w 0x174282829307da 0x11940c284210266 0x27c01d803d023e 0x23340d680830136)) (q (w 0xf8c4f084d300ca 0xffc2f78799021a 0x58c06688cd18aa 0x11ac26880670012) (w 0xa4264830115a2 0x29c00880590e92 0x134c004816300ca 0x3154042806713c2))) (q (q (w 0x1d2401488cd00b2 0x20c08084d08107 0x1d2401488cd00b2 0x1663a4827a8053) (w 0x164a041c0291161 0x35ac646409b8d02 0x72430983fb02c6 0xc8c04d861d0c22)) (q (w 0x16400481ad1a5a 0x11a43f684d30b1e 0xa2434080390022 0x2d8a04dc7490106) (w 0xa404d84e1187a 0x1ff411a861d0b1e 0x1d24008828908d2 0xde4042409b8106))))))) (q (q (q (q (q (q (w 0x199c15f809f87c6 0x3a43f085470b06 0xe404d82890d02 0x26e3a4808300ce) (w 0x33fa053c6d50419 0x15c03a40cd8702 0xf7403ac0a90142 0x6b4086c4d10786)) (q (w 0x19400880150052 0x2402c809902c6 0x1d244f0809b004e 0x2a415183e28253) (w 0x58603280d3023e 0x256c4cc842f0c89 0x14744ee861d0c56 0x151c1d0897d0856))) (q (q (w 0x120c28282b307da 0x17bc3cc83ff08d6 0xf439784690fa6 0x17c09980570142) (w 0x4a406e8161030a 0x6b44f0816300ca 0x1d2401380290012 0x26c04c8011002a)) (q (w 0x26c00a857700b2 0x1660148011035a 0x42c1918c2f0109 0x39dc3f386b701ba) (w 0x232c01e8ad109da 0x134c004801505d6 0x6b42be88cd13c2 0x25b43ca86b680bf)))) (q (q (q (w 0x42c0428c2f0646 0x26e00487e701ba 0x204426686050925 0x134c04d810101a2) (w 0x377a04dc8cd13c2 0x204426683a10192 0x19a094c10101a2 0x1640d6857d0136)) (q (w 0x26e00887490052 0x82c5ab80570149 0x5820b5c06500a6 0x1940b5810d035a) (w 0x26c422809902c6 0x134c008800900be 0x15f4466806713c2 0x1643a481ad0052))) (q (q (w 0x17e032807480b3 0x3c13c8acf0349 0x11ac064818305de 0x13b4266812b0076) (w 0xffc0688101035a 0x109420c87490022 0x204433083a100d2 0x6b430281290a2e)) (q (w 0x2782007c0d10202 0x240d6800f007e 0x40457981010e92 0xb6c070400f8e92) (w 0x1e5c144403f96ca 0xffc0a6803f00eb 0x4400a80670a2e 0xfe3a4808300b2))))) (q (q (q (q (w 0x9c4343829d16e9 0x15342f68bf90eaa 0xb6c04282bf158e 0x225c28b8b650b8e) (w 0xa2426780cb1c06 0x19c01f88950f2e 0x3c0b1804307fe 0x4400a85170012)) (q (w 0xfe3a4808300b2 0x133204dc3431705 0x35424c805f023e 0x2143fd81330416) (w 0xa400881ad0136 0x24007816300ce 0x20c01f89e109a6 0x3ea04dc74900b2))) (q (q (w 0x5340a781e9003e 0xcb43fd87251a76 0x45c25b8085057e 0x3c0b1804300ce) (w 0xffc2f287330012 0x10e3a480830022 0x4ac02982ef02d5 0x42c266849901aa)) (q (w 0x134c0148011035a 0x3c041816313c2 0x32601f80090e92 0x1d2404d80430511) (w 0x25a021c0c90106 0xaac1f140979662 0xe8421586330137 0xbd4177812b012e)))) (q (q (q (w 0xec01e827f001a 0x17405080a516a6 0x61411b805300ae 0x1640088029035a) (w 0x24007816300ca 0x1d2404189e109a6 0x17a021c043007e 0x4401481ad023e)) (q (w 0x2784004800f02c6 0x20c2698043007e 0x92409740538e92 0x29202ec03b0152) (w 0x345ab82870b62 0x13441dc83a100ba 0x16401481ad00a6 0x24007816300ca))) (q (q (w 0x354069803f13c2 0x1d2404184d30086 0xe8414180ba80a7 0x29401d803d001a) (w 0x14c5ce80570142 0xfc02180d301aa 0x134c4f0816300ca 0x4400481ad0106)) (q (w 0x2600780290e92 0x1d2400480831199 0x1d9c3544009997a 0x37040de8ba0801b) (w 0x19142b386c2801f 0x1aec322401185ae 0x1a9c00884510a06 0x28e43e987ed065e)))))) (q (q (q (q (q (w 0x136c0748469117e 0xa63a485468023 0x294c159403b8ac2 0x1d941fa403f8d92) (w 0xd1c364404381fe 0x1b74503851b05e6 0x11242f784e902a2 0xec4b188c5119e)) (q (w 0xf241cf403b92f6 0x14a418983730986 0x15e0b4837280a7 0x22fa02cc07f05b1) (w 0x193a02ec7511686 0x1961ad805f8732 0x7600d801d0619 0x20e07784bd0501))) (q (q (w 0x25e45a80311291 0x33b2050c2b70cc5 0x306c0b740a9986e 0x255a05dcced02d2) (w 0x782064cae30116 0x149422286c50ef6 0x1d445148a0107ae 0x346016866d0d2e)) (q (w 0x34e0648cc911bd 0x1f40ce804f0489 0xf5c2228bbb16f2 0x3d44e98a291402) (w 0xb433686970ea2 0x3561d88ae30bca 0x38610d810f0e29 0x14aa07dc9ad1285)))) (q (q (q (w 0x274c0cf80f504ea 0x5140a487ad0e9a 0x209422581bf073e 0x3fe45488f914be) (w 0x227a086c0f71429 0x47e4518ba111a6 0x23e407b88a901a9 0x233c4ba40d581ee)) (q (w 0x20c24a87d68253 0x53e06a80d28257 0x3a43f0824f0c91 0x34c06a812882c3) (w 0x224c15a882c81a7 0x11a43a186e681ab 0x5ae07487390253 0x5ce47f83a711e9))) (q (q (w 0x81c0c880ab0aed 0x21aa055c473035a 0x19bc46d4181820a 0x61625389588307) (w 0x61e45c895312b6 0x17b20c4c5c90021 0xaac0db41a592fa 0x28d407f89048357)) (q (w 0x22a07fcabd11de 0x1d645a581bf89b6 0x17bc36e80ff01ee 0x156c41e41c3957a) (w 0x5d20e2c91b1146 0xf46ec41c38386 0x77428b853f0a02 0x726346838c838f))))) (q (q (q (q (w 0xdca073c0f701cd 0x1d4450381cd8106 0x297c2258ba50596 0x3dc45488f9104a) (w 0x161c0b487b2839f 0x75e6e5896e83ab 0x76e0a8842f0829 0x150c271807f08fd)) (q (w 0x186414a834700ba 0x22b4089891b1442 0x51c35e8321121e 0x5644fd80fb029a) (w 0xb8a02ec5ef0dba 0x24144bf82dd01da 0x17bc36e815912de 0x23fc60184cc83bb))) (q (q (w 0x67428e81da83cf 0x23da0edc5ef0dba 0x76c4af81fd9766 0xfb4059827483ff) (w 0x56447c88ff03c2 0x1720f0c5ef0dba 0x29441bc81ff06f2 0xf8c2f2874d01d2)) (q (w 0x267c2178bea80bb 0x1e4115830883ff 0x7fc45c8a3b04ee 0x3dc4ee8c3700fa) (w 0x1794399814d010a 0x1b740748a5107e6 0x63c14485ef1746 0xde40ffc0090332)))) (q (q (q (w 0x32bc50e42018b4a 0xadc12985f116a6 0xf8a105c81d0fe2 0x63c02e80670402) (w 0x2ecc40188f480bb 0x2544100c5e50e9a 0x63c02e83ff0457 0x8b60c6808c80bb)) (q (w 0x28e411686d71c31 0x8d602e891b01d2 0x2f3a11bcabf1209 0xaec11c824991f2) (w 0x84c02d8bab011a 0x93e07487390ad2 0x9ae08286d70d21 0x17dc0b9833901f9))) (q (q (w 0x16c04681ed0586 0xd41358569049e 0x1ce44d5807f00fa 0xde411b818f01d2) (w 0x534074873907c6 0x10c207ec05d046a 0x3f40b9c1ad0d72 0xb2207ec05d031e)) (q (w 0x150c364856f00fe 0x6341bc88ef0d22 0x2dac5c8886d0dae 0x17943a680e914a2) (w 0x246c2f786dd02b2 0x3f400283e3122a 0x2dac0c0423580ba 0xc3be847d01ee)))))))) (q (q (q (q (q (q (w 0x221c41080b3093e 0xf8c1bc845b07da 0x53401a89ab00fe 0x1d345b08159046a) (w 0x179452887c90dba 0x3f400280e90bde 0x1740c7817300ba 0x6e436b885081fb)) (q (w 0x8040c0c18f0aae 0x17602e80fd12a2 0x37407b82291579 0x246c089856a81fb) (w 0x961dc80248403 0x56a11ac7c711ed 0x243448b824f8892 0x9e607686ce84d7))) (q (q (w 0x9ee0a687fb1209 0x5342f7879903b5 0x9fe02e826b03b7 0x9fc47b82a912bd) (w 0x200c02e826b029a 0xe52135c8030f6e 0x10e400b83d509fa 0x113404a898d0f12)) (q (w 0x11a43e9807b053e 0x44c0464017828e 0x5341548900812b 0x9fe02e8803012a) (w 0x9fc3fd802106d9 0x200c04a814d04f6 0x1382135c22b04d6 0x9ac02e827b831e)))) (q (q (q (w 0x43c1d9808e84ff 0x20fc2c287b101d6 0xe9c40c879307e6 0x274c5d187990d02) (w 0x22b448d85e50bde 0x2142047c473121e 0x1fea140c6b10b82 0x240cc808f029a)) (q (w 0x25441968c2e811f 0x21407b808f1216 0x6642d2827f1006 0xa2a047c26b0012) (w 0x2432135c05d1006 0x3f40ee424f849e 0xea0eec8d1120a 0x2d8423581e1110e))) (q (q (w 0x2ac455e8229099a 0x1f5c25181dd0c32 0x53422488cf0fb6 0xd406e89ab00fe) (w 0x17bc3cc84690f46 0x77651d808c8077 0x93c07487c90076 0x174047826b1006)) (q (w 0x23ba01dc8030f6e 0x83c1da41e19766 0xfb405981690f66 0x2544d5807f08b6) (w 0x274c3a6815916c2 0x8ac07487c90bca 0x9ac01d80051006 0x212a01dc08f0b4a))))) (q (q (q (q (w 0x20f2115c8270b82 0xffa127cc110b82 0x1c49d426b8502 0xadc6ae85f10422) (w 0x28ec2f2856f0e66 0x3dc04780050b16 0xec0048199010a 0x63c0ff8066800f)) (q (w 0x6f4115802683ff 0x200c0ff818f0372 0x7fe2d2808f0076 0xe0c3f882951b35) (w 0x1c40a685e50e9a 0xcb46ae821107c6 0x5344ee827b0726 0x66404280f703fe))) (q (q (w 0x1c00485e50e66 0x17401d81c11006 0x23c0c7802704d6 0x1402003c03b0372) (w 0xdda01dc4410a52 0xec19986d5064e 0x23e15d89e500bb 0x7fe436852d0f2d)) (q (w 0x2e443cb8b030d7d 0x9ae2c28c768457 0x1bdc51c87430455 0x44c6d6422b8df2) (w 0x175c17687c284ff 0x200c13f890c8503 0xa1e07680768507 0xc9439e86cf0dba)))) (q (q (q (w 0xa2e14d829710ae 0xa4e12d810f0e39 0xa2c47289ef01e6 0xa5c0e28149028a) (w 0x241441e8b4b057e 0x7160c7896f11a2 0x17bc4e98a07034d 0x2a5418241a78bca)) (q (w 0x70a145c7150d06 0x70e225818f034e 0x123429f87131155 0x134464084cd0772) (w 0x26e406e886b01fe 0xa5c14d822b131a 0x17dc00388a9104a 0x1a0414188030c76))) (q (q (w 0x9bc176828a81ff 0x165c11d83d303d6 0xb444f78c0d1046 0x1a0407f82bf065a) (w 0xa0c10981c50b4a 0x239207fc5f71006 0x297c19682a9032e 0xa0c10981c501fe)) (q (w 0xf3a07fc5f71006 0x1d1425183d31472 0x303441182d1038b 0x1a0415f8bb30fd2) (w 0x20bc47b8a3b00f6 0xa0c07f895312be 0x1ee401800709ea 0xb44274823b0501)))))) (q (q (q (q (q (w 0x3fe3408c0d1046 0x1fc22283ab086d 0x16143d8810f05da 0x144423583e70cd6) (w 0xa062fb85170a1e 0x1294138844505cd 0x152436088050a02 0x27ec1aa803b0502)) (q (w 0x271c5268a871472 0x1d2c0998149028a 0xe1c20887430e8a 0x5aa138c2bf0bee) (w 0xa06482896f0bee 0x136c3d8877d04d5 0x149408d82ed03a6 0x27ec5a8803b0c32))) (q (q (w 0x1d2c5438a39134a 0x23e43a187450e8e 0x9cc2c9411b8d02 0xe1c1c28239013a) (w 0x22a4340811b1722 0x17dc27a85a511f2 0x1c4c10485f88237 0x165c0b4831283a7)) (q (w 0x5140f580f309d2 0x303416888230292 0x1a0415489ef11ca 0xa0408d82bf065a) (w 0x200c03d80910506 0x71203dc0070c76 0x303416888230272 0x28ec34082a91766)))) (q (q (q (w 0x1ec4a9895f11ee 0x1c27a88030506 0x1d0c717831280f7 0x11a40a884e90d4a) (w 0x245c4868449119e 0x1ec48788ad1236 0x25bc0b589048237 0x2e9c07f8270838b)) (q (w 0x71446489671202 0x22a41c740ff8bee 0x1ff41c2832d0d46 0x11a427484e30e86) (w 0x71407f8209919e 0x1c2fb85a51006 0x7f203dc11b00f6 0x257c23487431006))) (q (q (w 0x9fa03dc07b01ff 0xec1b9411b9006 0x1b2403f87a305b2 0x9ae2a1808b08d2) (w 0x39c0df896f11a2 0x1c3b98abd1006 0xd22138c28300f6 0xa6414e807d00fe)) (q (w 0x260c13fc2130a86 0xa064b788d1120a 0xda455e80e7037e 0x162c00382711006) (w 0x1ee07f828300f6 0x31745fd8ab51505 0x8a4017867b063a 0x3dc472402f8b16))))) (q (q (q (w 0x6fe21f8c0e81ff 0x963af80250cb9 0x155467b86d702e1 0x143c5e284cd1d06) (w 0x942cf839d0902 0xe1c6258744804b 0x14d42ef85b7052a 0x220a0b8c5170cba)) (q (w 0x49c57e88610dae 0x246c48280f7057e 0x200c04a4127957a 0x21ac6c880fe8453) (w 0xa5c14d822a81ff 0x297c412819d132a 0x22a42ba868108c6 0x18ec07f81390552))) (w 0x3fc36b80da81ff 0x2af409381710452 0x1c03d85f7004a 0x12c803031e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,103375628089504463476408327),(1,1805962143481282566),(2,1058472921126355058),(3,1117019715812147231),(4,1761313),(6,114861826256151610177495096),(7,9150404802563201769505),(8,299615645498825804127662260257),(10,121510666362994),(11,30512036056092313451196472111645888272513210998801),(14,517972787932028935),(16,1013409982253522998),(17,5050924178592620490187385294708848),(18,614091105937190546177452671007),(19,86871888511009),(20,128657893703713),(21,127008760782983),(22,420),(23,8671010166568364990578),(24,282281462117727544507394940950),(26,409860003831472150),(28,1035951070201561121),(29,193520556679200),(31,7932514332890752081946),(33,262470491963684835303855570950),(34,986406528108871734),(35,3858483556694910338239653052797115670122872838),(37,100957481266341228285886534),(41,8276094731444385803449840840212502),(43,2028481147634597968354644743766022),(44,15089702383366206349327),(45,8043492070648114012215),(46,7139655797811799317943948771852313),(47,8523382168583398826098),(48,14362787926),(49,131956093378672),(50,75264155653179249926963314),(51,1008908581716049953),(53,517489162924478601401691422734),(54,37222603128302498343133486592224739464),(55,1121528813869998255),(58,9150593953745605460001),(59,963203790936997240536834424849),(60,458800),(61,74962071826276324028448799),(64,837756402578964513),(65,1012735900725291188674200068119),(66,12214255649),(68,3578934090167539179542),(69,3579064714897765163030),(70,458784),(71,263420325699904534943511559728859186410755531599003680),(73,8670987639222433071242),(74,1116994974383554592),(75,569518308734706944346763288598),(76,118207768846450),(77,16174686353),(78,277328793864097631546246447120),(79,442401),(80,6644457523),(81,837755302798901281),(83,247613398103517349159771635746),(84,389299644953415614237627606129707409686550),(85,557135886064202096774431907871),(86,29319808793396580555415574),(89,409868250168680467),(93,267897818497450872452845131512372643105661355336744966),(94,19109680920556404512414883975111368730),(95,1013430323286081569),(97,421969577030705656456758333513648002187274),(99,1058472919581999196),(100,69521499165550797536878614),(101,1080950779504500769),(102,111225640025577860217905185),(103,1053963273782337650),(104,282280555681630791056835002400),(105,326709292092690150405272723784081915248671),(106,981871589849964634),(107,21476352032),(108,72542264260138926095073312),(112,30829084315358019092299782),(115,581898014015761143380039688215),(116,416),(117,14942407690241203429452),(118,14351814606019314769930),(125,8265123232001669980187),(126,71032915135853724371771415),(129,9187564030580252598417),(130,123707273224246),(131,66498779098929819039178891),(134,93695994163116321102151711),(135,1823976541990764550),(136,4462672395527901296954936875171954),(137,1116994974383554617),(140,53199119357155448965939336),(141,1116994968679301151),(142,1013431425616298014),(143,614090801750051959004069101598),(144,12214272054),(145,9187559539076595515507),(146,15237978922786587140113),(148,94904920068321883453841440),(149,32156760399552265980371310896859578608676008878103),(150,136905372401833),(152,72846451389718905391685665),(154,113652235457531251960594505),(155,517967839459205205),(157,981886983817388059),(159,1666466566462398514),(161,1080992568462647392),(167,313096999642935135708181922857503607226399),(168,53332488618016),(169,1040455773166362759),(171,196828017123363),(172,1288079523354763275),(173,53332421509152),(175,707150362641645626),(176,4868357730336064831845895062315120),(177,8264852994036614610977),(179,175938572550176),(180,1841990940500246534),(181,4243228573493239406624),(182,118211594100883),(183,13208332681419567013961),(185,1085491215857885215),(186,1116992773749473310),(187,67707889390457443955507230),(189,123709487775768),(190,136905372278937),(191,85219869155383),(192,8892344073296969736223),(193,57494912166266087438690674832132268058),(194,4746638480664071684616232544518176),(195,72544183261976541432381472),(196,299615645461932315980243157025),(197,1121520566727778418),(198,1116994972370288697),(204,14362001441),(205,2176904969476343283734),(206,1288047087694594062),(207,1288047087694561294),(208,1288046537603203086),(209,108202661326179745518772275),(210,8265123216609648664606),(211,968317902497505297),(212,13208990287238907355206),(213,1085497266796880017),(215,8855491060922825105507),(216,265742616732360730),(218,1012721393541430119660534218762),(219,1085497266796888209),(221,252219173399379990),(223,1013430323420307537),(225,5030592235064979990996834830245905),(226,74960115971445023425650720),(227,58490514769329641162957576696148795424),(228,19940732411275648207664597181636444194),(230,55497297305167872291720336900775731223),(231,55011437891655850558480407),(233,71032509456158425533882522),(234,34458297014635613919461382),(235,206724829847640),(237,436899195593687071),(238,1117015865104793632),(240,11806753976768482721824),(242,62678270173213),(243,7018293143788341619373525996847135),(248,91819019944070),(249,94018043199622),(250,86871888756769),(251,124804368777350),(253,14905419600110310195234),(254,11806925113554323111968),(255,6862891423489994793018),(256,9150422830153904881722),(258,66196436765371991681392654),(259,47834259308566),(260,819721660219007008),(261,427433703610871125249410805003993028485146),(262,1837523629186318408),(263,194621209362531),(265,393248),(268,470998318052152864412217425432639122432026),(269,1324114368224616454),(270,277328795487568756363026300944),(271,8892371075658583056529),(272,41209759659105882884724862851499032631),(273,1040455772025577647),(274,1040455772226838663),(276,136351924568096),(278,1116994972370288672),(279,2332732150294759455681989266628614),(282,554652147082342095804193570847),(283,94909827244530060749135898),(286,1117024659453141020),(287,1013430323420274833),(288,72846082387277389140992030),(289,62126165319697),(290,56630687907854),(291,7505377983404543734616880419979314),(292,450642212826580781818586660874),(293,1085496717980836020),(294,1769969634775760968),(295,74961702562595238970662928),(296,297137347494792792734781767714),(299,1630361895557357579),(300,30225285546889652440727562),(301,1342130966025822218),(302,1013430876665806993),(303,1035907085977788447),(304,12765561280206010277919),(305,5030631864561997070001467347763314),(306,111829918476949987696984103),(307,1062978719843696715),(308,986406530055766216),(309,247617327518200909634633719830),(314,1751918947952836614),(315,1769933346462318598),(316,2028377149487147582856308617043978),(317,131948911796255),(318,9150643533478043730034),(319,279804674200949825227647606806),(320,614090801749880801323749990422),(322,36272091640008665385730100),(323,7890565455356656166736593024065546),(324,1117015863494377505),(329,32038157726939636452900870),(336,1085491220019675281),(338,1085496168627806413),(339,517973337956999210),(340,4464630012234143367194),(344,767579045237236939775961128998),(345,50583642456090),(354,11289668611578937106450),(355,2312442299146564760276648040136722),(356,34456525915544701768908806),(358,11807033231835310981152),(359,6774587281134452704862011895906374),(360,544999333566013472),(361,247617025508246573941046968348),(362,9187564043224904753297),(363,36574323090422466678685730),(364,15089702383366206349318),(370,123616834501696630471016480),(371,33853944816845430664527916),(374,1824012831176761416),(377,3724613747799689189566023328769605180508594203),(380,132505983885488),(386,93702598165047054264844328),(387,4464621029226963460152),(390,517972787932479526),(391,56831271426894235342291427456484769826),(392,1121528812528042168),(393,1837523630058872904),(394,1013429777355505778),(396,14351832620417824284678),(397,7932775542222855159822),(399,222846737750271085600548470799),(400,1585320401255899168),(403,15052993577442018426905),(408,4464621027577360351266),(414,6752323570481717518472),(415,17780452830676257114353342652107407378),(416,47521746761528195163645904610094415890),(418,8634085085595334041626),(420,136122750940485778154724214206602305159174),(423,120410080493651),(424,544997683224977441),(425,71952335094390630085134960507564015639),(427,172627285393419),(429,75264155635162102235725938),(430,136905574195431),(431,1072108970797892674968132771862),(432,297135835857889432578000748568),(433,8080493645739030790198),(434,1540279456911474758),(435,1121528814205984976),(436,8338914727845095194738),(437,106394622792077815088644128),(439,9150296712870456139806),(440,1121525515335147634),(441,15052993577442018517068),(442,8080597252170094690443),(443,15054128486197920202784),(453,8276094658304262991257186722897949),(454,2434168959229534236064487764787234),(455,940871004143085929498698784802),(456,435578046205519662110949182453532078579718),(457,9150639005135377670199),(461,8634089656823047585906),(464,14228750536),(465,20106926475568271857422264861098000416),(467,517972787127312415),(468,1080983763846643793),(470,6368924221388166768519781139169286),(475,14020070494803673833564),(480,517290348698303259408368707382877645864994),(482,8670960626972396986483),(486,16643981342),(487,7707615265637448918256859648426012),(488,1080987068085764150),(491,183624683593798),(493,132506251952285),(497,174),(498,544998782937817143),(505,104584702257691367991140371),(506,12175328519691929477130),(511,1008926173902356513),(518,16617317566374991582866159095785865222),(522,1558296054712582170),(525,1067473522573025395),(526,136904365744242),(531,62128917282848),(532,16108069005),(536,1085454381278830623),(537,32438411845661),(538,183623811153990),(542,183623408467982),(545,9150666051479267770566),(547,1116992772810612768),(551,579423644946773854386496389151),(553,66499000698567076326113426),(557,11807033228536776048672),(558,132506252378321),(559,522480784801194034),(560,1085494517279613073),(564,413),(567,9187564043226314358899),(568,517970588104065111),(572,990912328974418034),(573,199018853261347),(579,120410819158130),(581,120410953375858),(583,517972787999858726),(584,120410684416114),(585,8486484175187554664563),(595,36271980955053269495070752),(596,11806997157955764682782),(601,9150643533480191475826),(607,1558361475721682970),(608,103371644061172647422779414),(609,1540279456911376406),(610,1540278906820018198),(613,1080993112984207494),(615,1121528813870358643),(617,123155906789409),(622,465525387689586834457206067663668479442959),(624,131951999451169),(626,2176972536115204710426),(627,247603725516224686323537100806),(629,1121523862779265176),(636,9187446934790850691186),(639,71032915243979706371031154),(640,1585320401323032608),(642,1558295504352788506),(644,517976086736068650),(652,1941596),(665,123313975794438577060413468),(667,202317723697169),(671,121510733349021),(672,9187564043225441599641),(673,17594266599438),(675,1053965468711075873),(678,7785422939),(679,1585320400987529296),(681,29319845686869884500394006),(682,120960977133715),(683,981871590655082529),(687,1053928081825472543),(693,66528171720760),(694,10551803340134145040406),(695,30790016974870),(697,66528238829624),(701,1085491220019650705),(706,194620672491619),(708,15705333875),(709,129208120270962),(710,15705358563),(711,15436898419),(713,950380),(719,132506252443860),(726,1612345298024603689),(731,1085495068646342832),(736,123705595469969),(738,517964540790104090),(742,63779392733266),(744,1504320483108716558),(748,13282196222757367775272),(749,960749673774033640112840310822),(754,432),(756,136905372598441),(758,7584178268),(759,428),(764,986399382491603098),(765,98967590625448),(771,1085466478256726161),(780,1585333595798052896),(788,277331515939561726010775109666),(792,1121528812594897041),(796,131957301805228),(801,132506252435616),(805,277331515939561726011110653986),(807,8523382168583935721586),(812,8523391177982414659698),(813,9187564043225106022514),(814,123709890977992),(816,123709890822301),(818,132505379938449),(822,424),(823,10551929453568162258970),(827,134155586650226),(828,134154512908402),(830,124258908258418),(838,297140067983800887304455069730),(839,136905641074802),(840,1013393482733314071),(844,1121528813870276723),(847,517946396431958042),(848,86871620321313),(854,13872496536165609562167),(856,981871589849776161),(858,75264635327069211141005426),(860,132506251952273),(862,8043618185727237677083),(868,17594266632214),(871,14315123789751604543522),(874,15089887040847405711394),(875,132506251927705),(876,3449143),(878,3514655),(879,3547451),(887,3318043),(895,202317723664461),(896,17594266632209),(897,14499591230488700059682),(899,14794739135668052885538),(903,3186983),(905,1058466873409249419),(907,3186987),(908,3219787),(909,1414193508872790042),(912,15089945614031377539106),(913,25503375581),(914,1396182408629731366),(916,75264229273503114548084790),(917,3350835),(918,3383607),(919,126458267320520),(921,3547447),(924,3416379),(925,1288047087694594065),(927,3959832602),(928,711649014735487006),(932,159),(934,3547457),(935,1711543796972093472),(936,53332220182560),(937,123705796829329),(938,3959832618),(939,116004987035722),(940,10551929453568162258958),(942,1035951623783448776),(944,62129588469840),(949,1515552),(950,544999334170386520),(954,66196436693305051794628622),(962,481941791085092944),(968,963870379506655255),(970,128108541436114),(971,8121114716),(972,3514715),(978,62129588420650),(979,123709756219537),(980,1058466873409683661),(981,1116972981198831736),(983,8892366595152122929266),(986,16617195862012337758510131421869432850),(988,62129588273200),(994,1010267275345448851108805279782),(995,3579078225698459222047),(996,3416427),(997,3481963),(998,11806997157955764486174),(1003,1585329197751697440),(1004,396364600662482975),(1008,3416435),(1009,3449203),(1015,108211921663782136115421222),(1016,3959767066),(1019,70726329902555008782991400),(1021,63225878470682),(1024,544997684231733304),(1025,183),(1029,1121530462801936498),(1030,8670956121169920614514),(1031,136904701657257),(1037,1080993118353334442),(1038,1414180314733232159),(1040,1558304301117038618),(1041,63777848885280),(1058,136901345615986),(1063,136905372541043),(1075,1657386792460812368),(1076,126458267345010),(1080,544988887400054815),(1081,86446239720617418101612566),(1082,132506251927697),(1092,1058472916629209118),(1096,1058472916428152946),(1106,86441553801713007995387935),(1107,1121523315976626377),(1115,981883686357368922),(1117,1008886590141939808),(1119,66527433523256),(1125,126458670014677),(1126,123155906756641),(1127,62128917250080),(1138,4243016880121228558358),(1139,990912325082046578),(1140,136904701190297),(1141,62128916791325),(1153,8634112177563386011744),(1156,9150593984536695742522),(1164,111230030895630445861150750),(1174,132504910127280),(1176,8043744286519219970071),(1177,66194370657973198062354454),(1178,1666451723256750181),(1191,12618090917005437362198),(1198,916146359274931756155043266610),(1205,7505070978810781734718419558088734),(1214,1008926173902381086),(1218,1080992018707652811),(1219,120410953269362),(1220,136903225057395),(1222,1288047087694561297),(1223,196819561537571),(1232,277331515939638287204775952418),(1233,70730646661362233630933022),(1237,409860003831472142),(1239,1058473471284658290),(1240,9187559539075991535731),(1241,11807033183452638486583),(1242,13872496542763753201752),(1243,8486484160886587252763),(1244,10551803340134145040398),(1246,1085496168560730313),(1247,1585329197751664672),(1248,2028471242300489109506482273075206),(1250,9187564043226314358957),(1251,3383611),(1252,3481959),(1253,1121528813870252205),(1254,9187564045425672847533),(1257,3547423),(1262,17044175241230),(1264,123155906691105),(1266,614054529363309102598229131288),(1267,208915330334773),(1269,16711614581),(1272,1044962122311065775),(1274,183632469254214),(1275,1080963972637270070),(1277,3514721),(1279,12765664862997775466522),(1281,16711065657),(1282,986406529451376754),(1283,3514703),(1286,9187564044875917033643),(1287,594245071879327059109264850984),(1288,3383643),(1289,8671014676764995158130),(1291,1010262439420710375717817466898),(1292,1121530463070642386),(1293,1121530463808839890),(1297,75264524655623512339390578),(1299,369),(1300,3449175),(1303,123709756276893),(1305,108207347069405839422177310),(1306,9150593984536427307062),(1308,3416445),(1309,1117015865104793657),(1314,8634112156672665083962),(1316,136904768651379),(1322,66528171925611),(1323,63779392602162),(1325,1121528813870293106),(1327,819734300642762767),(1328,13208413754460270542886),(1329,7674638256168789745799),(1330,62128917282904),(1331,8633787858466026315806),(1332,1657386792527667271),(1333,343),(1334,1017933926604423282),(1335,247615514018863101733507317766),(1337,1013430327111688306),(1340,3481969),(1342,1017933924591100018),(1343,8892371089404626256008),(1346,129206173704365),(1347,3383667),(1349,833263249520951440),(1350,63778922627104),(1352,9187577554025263587538),(1353,1630361895557636173),(1355,136904767873081),(1356,130307833036972),(1357,7785554027),(1360,1116979576859156510),(1361,13651694059682874056754),(1363,1666398390298755122),(1365,8634112154473641828406),(1368,544988887064903712),(1370,129207784136843),(1374,14362820694),(1375,1414193508872806426),(1376,111829881547431942942285874),(1377,8120623136),(1378,116009685147786),(1379,884828),(1381,208914793455708),(1385,136903225057464),(1386,3449191),(1389,120410617782426),(1393,56630755123222),(1399,53332421574688),(1404,175925618794525),(1407,8855419042361449373723),(1410,12765561280205473407007),(1413,120410952876146),(1419,1666398390298886194),(1422,846853145309220564801958363154),(1423,12322934004627232448586),(1424,837768498281513018),(1425,53332421525578),(1426,2028466291749516060052333485178886),(1430,29319698112917294823981078),(1431,12987052816778924843040),(1434,1630365194696540234),(1435,1121528813870252208),(1436,12618090908207934595091),(1437,130306826453197),(1438,1121528812326477993),(1440,136351656902713),(1445,1116971880478400527),(1449,1058472919582457970),(1450,13577312604388663763017),(1452,8670987648570161209459),(1454,1414162721943052317),(1458,136904768725107),(1459,1657386792527921249),(1461,1558304301049438237),(1464,8634067138824306352275),(1466,32040223802813787805122570),(1468,2332724718724998253256490438705158),(1469,819742001720664094),(1470,1657386792460812385),(1480,175929981050912),(1485,120410952753266),(1486,67707963312575267686416417),(1487,117279825469321911719968800),(1488,1116992773749678110),(1489,3514711),(1491,1117024661197946937),(1492,931005871429635980159749652510),(1494,123616834470147793982201890),(1497,175929981067296),(1498,11807033219734508593184),(1501,1540287703315832914),(1503,1080966171660525626),(1505,1058466873409724530),(1506,14430126215),(1507,208923920891996),(1508,11437373169657520209951),(1510,9187537018878160076914),(1512,777458384895053156020363075624),(1513,986406527370879090),(1515,136905574121529),(1516,8264852964895730442270),(1518,1035948325248499826),(1519,175925417476121),(1523,8302003217600840171634),(1524,1080950781652107297),(1529,990912328974811250),(1530,120960977551507),(1531,1080993118353596618),(1535,8634062633022300176498),(1536,3691249689),(1539,896341132625904374340834295882),(1540,70730646787462470421659686),(1542,544998782736465952),(1543,1013430326641557661),(1546,828762947891413043),(1547,9150666051479267508390),(1548,127008761233447),(1551,1080987066475348001),(1554,13651113095330338922551),(1555,1085496718383489169),(1557,8855446063957603205152),(1558,1666456664415027250),(1559,517946396499173398),(1560,15100805213),(1562,616564261504849560192244039702),(1563,1288046537603203079),(1565,6715263390865579827222),(1567,1008921229120831632),(1569,127008761258150),(1575,1085494518957662409),(1578,118210789040281),(1579,127008023060630),(1583,127008022667399),(1589,208914994782253),(1598,1085496717980950733),(1600,127008022642823),(1611,129204025663563),(1614,11437499272096421175334),(1617,27649245216),(1618,1121528813870399654),(1623,129207784546474),(1629,8707921672960638042284),(1630,187),(1631,1080993118353195178),(1636,1035914781552861214),(1637,810742502202261534),(1640,1085496168627437740),(1641,1040455773099180166),(1656,1013429776415981724),(1660,1085496717980590253),(1667,1121528814205984944),(1672,123709823328401),(1677,981871586695684126),(1679,124806650757288),(1680,1121523315976298665),(1686,13872496542763753201720),(1692,1040418382992457758),(1693,11437499272096421175318),(1703,1008905284121591904),(1709,1819518574713471015),(1710,11437373169657520111647),(1714,11585897409256630927404),(1723,1035914785915191329),(1725,1504258906229702670),(1728,8744693534779314937998),(1734,1058470171944280203),(1735,1044962122311319761),(1736,1116992773615460380),(1738,1414224295198384181),(1740,13577312604388730839117),(1741,792729752825872427),(1745,12470512453119216607250),(1746,117269494108169190139822114),(1748,1085496717511073962),(1757,123709823361177),(1763,118479157797546218477649944),(1768,136905372786872),(1770,9187500967539139477657),(1782,111829881506892948957519927),(1785,616566986052654815771297906832),(1789,1414190210337882157),(1790,6862891436128740794384),(1793,1080950778497736734),(1796,981886983817895994),(1811,12322934004627232448526),(1821,203417369329699),(1846,1035948325248606408),(1857,990912328639283339),(1859,127008761372807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0206dc1c51235 0x2404223808d1a22 0x2dd403e89b881ff 0xa7419a86dd024f) (w 0x4842f787f10532 0xaa447c89010426 0xc7a0b8c23d0272 0x14e40b8422b8582)) (q (w 0x5c456180fe82e3 0x200c01280db012a 0x9603d80070bee 0x305c13182031975) (w 0x132c1fb82271886 0x162c53e802f0126 0xa3c2db402f86f2 0x197429a85df1886))) (q (q (w 0x121c44884fe8127 0xdfa06dc58b14da 0x36c2c5859f0126 0x21ac09c86c88127) (w 0x41207fc2811586 0x25414080ff1586 0xda455e80e70126 0x1c01288030b16)) (q (w 0x30ba012c07b031e 0x200c0428a3b01ee 0x70400480670332 0x24e012807b831e) (w 0x14ec2598507018d 0x46204ac4d30a2e 0xcf413e8d4f0c0e 0x162c0158037043e)))) (q (q (q (w 0x19941de8a7e8057 0x31f401580db0742 0x110a015c0370b16 0x81c1d2837f044a) (w 0xbc07384ff08d6 0x1c4c47388bb0056 0x6640d68007012a 0x63c4f084d3119a)) (q (w 0x162c01280090382 0xa84218402b8126 0x212a01bc1ad031e 0x14e468840939a22) (w 0x3c6178826812b 0x6e404940c7810a 0x66404280f7018e 0x2fc29c88030012))) (q (q (w 0x940de80070056 0x2d046174093831e 0x3dc0638093012a 0x6f40cc8803010a) (w 0x94004818f017e 0x3572049c02b000e 0x81c36c83a51832 0x2142c5800f005a)) (q (w 0x11ac004819901ce 0x1c4c01b802f09fe 0xac05f853911ce 0x24c003818f004a) (w 0x6b401780db04ba 0x2fc29c80370e26 0x1c0c780250056 0x7fc486400f8126))))) (q (q (q (q (w 0x1e5c11b40259236 0x23436f8d910272 0x200c28b80250bca 0x177c4f883e2804b) (w 0x2424100402b8b12 0x24e07b826a805f 0x25bc468890512be 0x25459781fc812b)) (q (w 0x3fe23487430f46 0x313c0158abd005e 0xf8a015c00f0b12 0xdaa017c3b90446) (w 0xedc4ad4119965e 0x2af408c895912be 0x11a43d187fd005e 0xedc4af402f8b12))) (q (q (w 0x1ff4166845b0fae 0xbc23487430f46 0x1c012853f0056 0x145c03a8517001e) (w 0xdd41344025831e 0x1eac015c1650a1e 0x1d61b98376805f 0x241444182bf16b9)) (q (w 0x2440e141199236 0x8e41928255013a 0xafc10983850eaa 0x234448d890512be) (w 0x1d0c22d863b12de 0x246401800f08d2 0x2720b8c44b034d 0x31ac47c88a9066e)))) (q (q (q (w 0x1a045d983851722 0x1ff43a18171034f 0x2440fe821308d2 0x11a43a1863b08b6) (w 0x69a0e1c00f1006 0x1ff43a18ab10896 0x2440fe821308d2 0x1d0c0e18abd08b6)) (q (w 0x3c31d880308d2 0x12341dc802e8123 0x2af40a984cd09a2 0x46413f80dd01ee) (w 0x246c482898307c6 0x1b7c2c4896f11a2 0x1d0c0f0402f8bca 0x2ecc48041a788d2))) (q (q (w 0x2d9a0e1c4690e86 0x70a0f0c5970b32 0x1d0c01781fd0412 0x1c048880308d2) (w 0x9603d8025001e 0x186410684e306ed 0x7b43aa402f8076 0x2d2c225877480f7)) (q (w 0x139457c4091907a 0x70e23487430272 0x11e45ff8055038d 0x13944d98133140a) (w 0x1d0c2458091070a 0x84c14a84690f46 0x2af202ac1c31106 0x940038055012a)))))) (q (q (q (q (q (w 0x257c48d818f0512 0x1560078803120a 0xa12048cb0b1579 0x54456386c1081e) (w 0x1b5204ac4690ffa 0x14c0e3c28518d6 0x136426a80950a52 0x4cc19483251266)) (q (w 0x2343d187fd1746 0x3dc23485ef0d92 0x7f65618044812b 0xcfa0cfc0f3033d) (w 0xc4c454833705b2 0x3bc07a83851722 0x75c045844501ee 0x11a43a187ed08b6))) (q (q (w 0x136c40180ff1562 0x7f40078055157a 0x15401280070236 0x15640181dd1006) (w 0x19fc30185810ced 0x27412a8c6b0c46 0x6f431d83830462 0x1d0c0e089531172)) (q (w 0x3a43e484690ffa 0x3dc2b782b9056e 0x19c01686d91aba 0x2140048199031e) (w 0x1c3c000821a81ff 0xa7439086cf0efe 0x17bc5d180790532 0x357407f895b0003)))) (q (q (q (w 0xb42b786d90572 0x3dc45c89531476 0x19c2a381c1010a 0x200c02a80090332) (w 0x1c27a85a5031e 0x24ca012c025001e 0x1b2202ac6c90266 0x167a02cc54300b2)) (q (w 0x3fe4de839b0cba 0x46e01b89bd0cb9 0x26e43d381c314bd 0x1b740898b411b22) (w 0x9400385ef011a 0x22b411541d79006 0x30bc2b785430d92 0x2d0434881fd82f2))) (q (q (w 0x13d40eb80210dae 0x75e4018025000e 0x1a4208cca550231 0xe4c19681fd1b76) (w 0x116c08c85390042 0x17943a186df059a 0x1c27a81d708d2 0x864018025001e)) (q (w 0x84012800f01fd 0x2c419f4021800e 0x23e445480ff85c2 0x4e40e18b5d0ada) (w 0x2341098d910472 0x179436f85ef0dba 0x41456183928233 0xb3422d82290232))))) (q (q (q (q (w 0x3c01084690e86 0x2af2010c803004a 0xcb41c941d788f2 0x1e9c42541fd974e) (w 0x7f40638c2f03ff 0x63c0de81b9010a 0x214004819901ee 0x94010811b1006)) (q (w 0x209a063c007001e 0x20c4000411b83fe 0x974004819917d2 0x7b46ae811b0572) (w 0x33c016856f0db2 0x6f407b84f50b4a 0x14e401b81fd0372 0x214063818f004e))) (q (q (w 0x840d680090332 0x3c4018007004a 0x1e1a289428003 0x1b3a010c1330fe1) (w 0x960a68319128a 0x241201bc07d0339 0x25bc1f183790252 0x2162f286df1236)) (q (w 0x11a43a18bb311f9 0x33e32586be818f 0x1afc45483370c95 0x2ecc01d83851722) (w 0x200c0e282130d02 0x1e8c3a1863b0452 0x4a62fb84690ffa 0x1b0435f83371341)))) (q (q (q (w 0x1a041c282131722 0x1ff409488b912be 0x18ec2fb84690e86 0x6e618c86ce8253) (w 0x7164a2816b11e9 0x1db445484e9071d 0x1ff42928ba7065a 0x11a4438808d018e)) (q (w 0x404288030d02 0x23da042c1290bee 0x17241f182d106f2 0x257c4ab895b0d02) (w 0x2160008129010a 0xb12017c72b005d 0x199c05c802f1766 0x1d344fd87e31722))) (q (q (w 0x1a042f785cd005a 0x243c48d8a450bca 0x31ac0478666805f 0x180a047c8d112de) (w 0x2792094c2550c46 0x25bc047805d0d0e 0xb43f182fb11a2 0x23e109808d0472)) (q (w 0x52436782870139 0x23c4828237064a 0x1b7c3e482390252 0x23436e89fb0ffa) (w 0x160c2f280e90426 0x25e44bf85ef08d2 0xbc31d896f11a2 0x33a017c001010a))))))) (q (q (q (q (q (q (w 0x1ff42948335066e 0x11a41098871011a 0x4d4053408f918a 0x2aac47e88f91152) (w 0xcb419a833718d6 0x1ff456a85290a4a 0x21c4046808f0fda 0x200c3408469005a)) (q (w 0x4042863b005e 0x187c5aa8312805f 0x25fc4c18acb05ca 0x1f4c4b788d112f2) (w 0xe8a047c4690ffa 0x4d2067c97b118a 0x29544ba8a0f0b06 0x14a42928273019e))) (q (q (w 0x1a045c888710d7e 0x84c1c28239011e 0x1d0c3f687fd15aa 0x40178469005a) (w 0x127c053402f810a 0x4d463582391526 0x1f2404687971722 0x1d0c3f687fd15aa)) (q (w 0xb407482130b9a 0x257c4ab868108d2 0x240c4ac88b912a6 0xbe0008085005e) (w 0x21612a82730c05 0x2162047c3791209 0x672053c87b0dae 0x37c1c8810f00e6)))) (q (q (q (w 0x1b3c04e807701c6 0x49c219407383f6 0xa4a03bc5ef0dba 0x9bc02480190586) (w 0x15b44dc8b5d03d6 0x1b7c2f786dd0866 0x9bc03940498bca 0x17bc36e814d06b2)) (q (w 0x84c11c85e50dbe 0x11a43a18bdf070a 0x20f414b8072819f 0x33c4a885390af6) (w 0x220c36b886117be 0x84c1c282390092 0x18ec4b788d11236 0x17bc36e84690e86))) (q (q (w 0xcdc298864a819f 0x23410987970d7e 0x22b411686d710da 0x2e4434087fd0c76) (w 0x1d0c01785f7019e 0x171c4c740df88d2 0x104c05386510c52 0x12419c861d04e6)) (q (w 0x1e5c35f82950472 0x2e4406f8213070a 0x1ff456a80cf0d02 0x4234802d0e86) (w 0x33e2fb802f0c76 0x1ca06fc61d1519 0x2792039c2390666 0x220c17d81390e36))))) (q (q (q (q (w 0x1cc43086d70232 0x1d0c36f87c9010a 0x3a404682390dba 0x17bc23485830bca) (w 0x25e448d897f0426 0xbc000896f11a2 0x1c1a039c0cf0c76 0xb1439386bf0c46)) (q (w 0x22b4487832d066e 0x2e4433380b9011a 0x17343a187fd0fc6 0x24545228469005a) (w 0x4dc10640e38d02 0x160c36a8abd026a 0x216c421885902f6 0xb456a84690fda))) (q (q (w 0x4de4628628824f 0x4dc6dd88030231 0x16642098273024e 0xcd419c85170d7e) (w 0x2343cb87fd0472 0x1a0431d84690426 0xbc067807301c6 0x5ac04740738002)) (q (w 0x246c1f1896f0bee 0x172c53485aa811f 0xb945498685041a 0x187c2c185ed1536) (w 0x27243e5808f12fe 0x260c336821314f2 0x23e4b788d112f2 0x298455382111829)))) (q (q (q (w 0x315426683a508d6 0x7ec0758abd0216 0x63419b86250c4e 0x164c5c883230226) (w 0x1fb456a87e30d52 0x11a401685c90e86 0x22b448989170eda 0x412067c681121e)) (q (w 0xcb4024823d1006 0x126109808f011a 0x173409a849f141d 0x12430f89750b06) (w 0xcd435f841304e6 0x1fb43fe8ad50472 0xb4109808d0f2e 0x23c067868108d2))) (q (q (w 0xbe0008073005e 0x12622482f30fad 0x1ce48280f70061 0xc2047cd910119) (w 0xd22067c245032e 0x84c03e829d0532 0x3ae0d583e281c7 0x42e3eb85171785)) (q (w 0x200c093c1b11209 0x4d648d8951029a 0x11a43a18bb30d79 0x1fc419b8248826f) (w 0x69c10983851766 0x1d0c5c885f700fa 0x4d409b819d08d2 0x4d640185ef0dba)))))) (q (q (q (q (q (w 0x2f240a582170591 0x23bc089866f1aba 0xbc00089131216 0xfe28e803e8227) (w 0x4de35e814d1769 0x7b4058834111e9 0x4dc364873f09ca 0x8a41c28b41022e)) (q (w 0x1d0c2f786dd096e 0x44a0a5c80308d2 0x8d2089c91b1722 0x4dc33788f5020a) (w 0x52c55e81130232 0x1d0c36e86d908b6 0x200c23485ef005a 0x145c5cf4113826a))) (q (q (w 0x2bc07a851104ea 0x33c01883e7009e 0x11a43fe874309ea 0x13c02140af8266) (w 0x10e6bd843d080e 0x13e2cd85990d7d 0x15bc2a180b5063d 0x42408087aa816b)) (q (w 0x16346c8880d1616 0x1141b481c31766 0x33e2348743011a 0x13d4468807312f1) (w 0x2345a080cf157a 0x44c00088030452 0xf241b24073805e 0x143c0da846b0626)))) (q (q (q (w 0x2ac44998517032e 0x4140ee8a35165e 0x23c0398bb31152 0x1d0c09981390292) (w 0x17bc5d186dd0f46 0x2af423487fd009e 0x8a40468b41019e 0x401781131006)) (q (w 0xcd405882c680e7 0x139439f87f10d92 0x1ff40278073024e 0x84c234808d0472) (w 0xbe01788030452 0x114c6d488cb0a95 0x122c0058bd3101a 0xc440180e68017))) (q (q (w 0x3d4023407389ea 0x11c41d883f3129e 0x1e645d18a070dba 0x401c80478bde) (w 0x254c45c818f0512 0xbc00481990382 0x23e017818f07fe 0x2c64bc894f12a1)) (q (w 0x135c4db894f079d 0x64426080b109be 0x1ff40e081b30332 0x24d42f78ba308d2) (w 0x2c6004802d0fc6 0x2ac251819500d5 0x17144a783f308e2 0x23444bc89510762))))) (q (q (q (q (w 0x1e645d186dd0332 0xb43f189350bde 0x17046bb406b8012 0x6cc12f887b0157) (w 0x4017818f011e 0x137c26b838e819f 0x2534340876d1a5a 0x55c06780470302)) (q (w 0x11a43fe87ed0332 0xb43f1893515aa 0x23c058806b0012 0x1b0a023c001005e) (w 0x2c92035c415192e 0x1fc03e8ae309be 0x6642828245032a 0x137c3da408f8012))) (q (q (w 0x23c27b8bbb040e 0x2e8c1f985210a3e 0xec42f787990dba 0x1a058c0090332) (w 0x1fc412980b100d6 0x254c45c818f07fe 0x17bc3cc84690ffa 0xf5c04740078382)) (q (w 0x6641d8882107da 0x6c530406b8012 0x137c25c81a1164a 0x1aec066408f8976) (w 0xe2066c9b51002 0xa244868001000e 0xbc0e080fb031e 0x66426f8350800f)))) (q (q (q (w 0x1a2c00640cf8012 0x2ac12f400d866a 0x11c01380010157 0x426003802f031e) (w 0x11c01381bd049d 0x44e0178007031e 0xec412284fd0989 0x4240cc81910326)) (q (w 0xbc00485ef1746 0x3d405d8d7a8233 0x1ac57183ef032a 0x17bc3cc8a0702ae) (w 0x66423a802d15aa 0x63c0b9406b8012 0x2ee017800704f6 0x1bfc1f7808f00d5))) (q (q (w 0x11a43e980090332 0x2b542e4898f0dba 0x1e6420a82b3005a 0x42408981190bde) (w 0x2ec000802f008e 0x17244c781190162 0x2b5408481130176 0x1ff4027802f005a)) (q (w 0x128c066404788d2 0x33c37f833105a6 0x172423487ed0fa6 0x25140c0894d00d7) (w 0x6cc0238951116a 0x424003802f0382 0x135c203821c800f 0x2b8c6bd824509be)))))))) (q (q (q (q (q (q (q (w 0x281c004819900d6 0x6f40c881930bde 0xa2401c84f50366 0x7044a988b9031e) (w 0x1f426f8b78808f 0x6845718c37098a 0x18542a3408f8762 0x65412283e70bfa)) (q (w 0x1afc209861d011e 0x6642c786810f2e 0x1b7423487fd0012 0x63c01c85ef1746) (w 0x5a450b408f84a6 0x30dc262807d0172 0x2c65d186dd0342 0xfd422a85ff02dd))) (q (q (w 0x1440b487690ef2 0x3bc6bd8245080e 0x23c058819501ea 0x240cc83b100d6) (w 0x17bc50381b3037a 0x63c01c802d15aa 0x1cfc0e089531172 0x243414480470fe2)) (q (w 0x1c27a81c1031e 0x2fa023c001005e 0x2ac05f406b945e 0xbc023818f011f) (w 0x142a055c001000e 0x13142358c0f13ea 0x6fc6bd40b18a72 0x6b41d880b1032a)))) (q (q (q (w 0x2e8c50380090332 0x63c05f80ab0bde 0x1e003802f008e 0x1dfc3b78a291639) (w 0x64c0a282d90086 0x240cc83b10322 0x10e3b58dd0805f 0x1bc5454047800e)) (q (w 0x363c4e28b371ba2 0x17a432d40ab8bba 0x23244b380bc8163 0x2e622483a915fe) (w 0x9fc4d5801901c5 0x2e44fb40bb91ee 0x2f603f80e28173 0x254c4a180bb12b5))) (q (q (w 0x78205dc90d1172 0xa741c440bf944e 0x245c3fd8900819b 0x56c48540cf95fe) (w 0x133450884be8213 0x2af428080dd0f46 0x5343e3851d015a 0x3cc1928024815b)) (q (w 0x9fc046829d0532 0x22d447a87fb0426 0x33c08480bf015a 0x11c40180bb0172) (w 0xf4c433804a815b 0x2e638c824d0796 0x2ee1d481db177d 0x67a066c3290199))))) (q (q (q (q (w 0x2ec0ad40cf80fe 0x251445a827e8177 0x252a089c90b129a 0x44c07e8119894e) (w 0x251445a80070d3a 0x2b405d894d11ea 0x612089c803008e 0x256c47b803501fa)) (q (w 0x243445c89531286 0x11c05688030226 0x1cba023c0070d3a 0x150c55e842f0eae) (w 0x17bc5d1815b129e 0x126c0098a6e815b 0x134418d84930786 0x3d411740138e5e))) (q (q (w 0x3740cb8013157a 0x8644278147015a 0x56c36e8799088a 0x22b4489851d0bde) (w 0x158c3a74013921e 0x18ac2f384f8815b 0x2a5a089c6550cae 0x1d8454d83850b8e)) (q (w 0x44e3328112824f 0xfa009c0131215 0x76c0e24135829a 0x42209bc5f70026) (w 0x38ec2064109977e 0x27fc06984d501de 0x6455e893508e6 0xd44d5814d026a)))) (q (q (q (w 0x1f8c09b8109038a 0x63c2f7802d0f32 0x17dc4018047000e 0x34e15581128033) (w 0x3be4348171104e 0x3dc1f980570191 0x56406780ef157a 0x1b745d187990642)) (q (w 0x23bc23485ef0f46 0x15e48788ad1216 0x34c0ed81711059 0x24c404b40c990d2) (w 0x15c0648abd0f8e 0x200c023818f06fe 0x2af200cc019000e 0x38c2e840578f8e))) (q (q (w 0x3cc50380dd1262 0x23d44a685ef04fe 0x2ec45a89450752 0x6640180190212) (w 0x2af2009c013000d 0x1b740a68183007e 0xfe00985ef0f32 0x30a04bc46b1435)) (q (w 0x19fc04b8abd08ee 0x95c042895d0cd6 0x252c10982bf0b06 0xfc4a488b511ea) (w 0xb43f186d90026 0x4e00380e90f92 0x17bc3cc8abf03cd 0x3740a685e50dbe)))))) (q (q (q (q (q (w 0x5340c18abd006a 0xfe2f787990dba 0x3dc1b085cb048d 0x128c54980dd1262) (w 0xafc13f80e50b06 0x25340e2875102a2 0x22d44a283a911ea 0x4c084803f1292)) (q (w 0x3a456a87e30f92 0x11c003869d005a 0x2c8a009c0191006 0xfe25b8aef1b46) (w 0xec407b83730985 0x5a43be803f157a 0xc840ac80cf0006 0x1e8c36e8ba30166))) (q (q (w 0x245423485ef07da 0x243c456891311de 0xfc02b8135007f 0x9413688b680af) (w 0xca41928845025a 0xe14428832309ca 0x11a43a188b51802 0x23d42f786dd019e)) (q (w 0x2532012c0571216 0x15c45a89450232 0x1a7400c8013004a 0x4e4018047000e) (w 0x1f407683530709 0x179401a89ab0e86 0x250c07d88f708d2 0x4c48688b912a6)))) (q (q (q (w 0x1a6428740139006 0x2fdc2884019899e 0x3d416c8074806b 0x23244b3826b0076) (w 0x15e1cb805e808f 0x233a02fc16506e9 0x2efc1d880310256 0x1e8c4878913122e)) (q (w 0x55c2f78a0708d2 0x129a03ac02d15aa 0x2d436440858d3a 0x19fc06f8d06812f) (w 0x37441ae806f0646 0x2ce003818f06fe 0x5a45bc84410715 0x2ce4103807d09ba))) (q (q (w 0x1d6433780cf09b2 0x23bc0a783b101ee 0x63c48788ad1226 0x2e8c36e84690f46) (w 0x9bc10940b58bde 0x123c1f8821504b2 0x171c16f82a70c02 0x18c432b8b210c3a)) (q (w 0x243c1558b3d036e 0x245452283e30cca 0xe840b88c7d104e 0x39b42c7891311de) (w 0x1ca416f809c8177 0x84c09485ad0c62 0x4844128aab1492 0x23f447c88a911fe))))) (q (q (q (q (w 0x3260168ad50c76 0x8e406fc3250139 0x84c1c285830252 0x20d4418881f106e) (w 0x5aa072c4690e86 0x9bc06f40f392c6 0xe143aa804f0472 0x1874079847b0426)) (q (w 0xafc07282ab036e 0x18ec1d08c7d0192 0x163c23487fd0e86 0x39b405d817107c6) (w 0x13c13540bb909e 0x32623487fd01ee 0x3d416c803702d1 0xec13583731672))) (q (q (w 0x23f447c814f0762 0x1e8c0c781570192 0x17bc5d186dd08d2 0x2af405a802d15aa) (w 0x3a43e480bb006f 0x200c00980070166 0x8442358c348167 0x315c2e184c901ba)) (q (w 0x328a05ac5e30772 0x371a05dc29f024a 0xaec3908703064e 0x4e404481bb165a) (w 0xb640ce4089853a 0x17bc36e80cf01c6 0x4340f480c881bf 0x8c551897a8193)))) (q (q (q (w 0x3a0c0fb402392ea 0x13345e284b10aaa 0xe82072c4811522 0x3960728a490bc6) (w 0x4cc0438d9b0335 0x14fc01585f903ee 0x374062808910d6 0x134426482950532)) (q (w 0x171c2da85b301b2 0xe7420283f71492 0x23e434e80e5072e 0x162447789011152) (w 0x24044fb80bb104a 0x14fc232806c810f 0x4042878adb0082 0x81426680710182))) (q (q (w 0x63c6c684cb091a 0x45408384028083 0x1204266850d16e2 0x1afa036c53f0742) (w 0x1d3451c83851406 0x171c5be87dd0faa 0x1b41ce861f1492 0x10447f844f06c6)) (q (w 0x21c4538d2102a6 0x27dc05d882507c6 0x200c05980131202 0x3202036c18f000e) (w 0x4cc0af86c901ba 0x21b428b80b503a6 0x13d448b88eb0fae 0x16242c084690f46))))))) (q (q (q (q (q (q (w 0x16cc5eb808c810f 0x19ac33f846b0992 0xb43f182bf0cce 0x1762043c0870b02) (w 0x10448a876107a6 0x54c05c88a70f82 0x1f5c1f185251a42 0x2efc413803b019a)) (q (w 0x1a744878c2b122e 0x1e8c3a185a509ea 0x17bc50384690fa6 0x5c400980b3010e) (w 0x74a020c06d000e 0x22643f853f02fe 0x229c04480bf02d5 0x139a044c1c30bee))) (q (q (w 0xca4192826f028a 0xe143aa87fb06ae 0x1d0c46489670426 0x33c2f286df08d2) (w 0x2d615f85ef0dba 0x11a43a1812701e5 0x1e9446240bb8892 0x2d2062c1eb03de)) (q (w 0x21c02080890176 0x1c00980b300da 0x9ac01d81cc8083 0x23bc45483d113ee) (w 0x281c23487a311f2 0x2eb41b9406d8bde 0x23ac01d8213012e 0x1e8c48788ad122e)))) (q (q (q (w 0x324043c0f708d2 0x3dc045802d0db2 0x10455e806d0113 0x2cc401801309ea) (w 0x1cfc09981d28083 0xcec27882bb078e 0x1cd43c6805d11fe 0x49c43585170532)) (q (w 0xec29280b90472 0x27dc47584270426 0x22a41e881211202 0x13d434e88f911de) (w 0x11a43e987a30e86 0x17625b85ef140e 0x22e2518c0106c1 0x22c1e38e6d1361))) (q (q (w 0x30ac48b803b0fae 0x11a43d1869d121e 0x5aa04bc05d096e 0x2e62348743024e) (w 0x25c05a8449017e 0x10401b805d80ba 0x200c00980070166 0x2fcc16a8df2806f)) (q (w 0xd6c152837f1676 0x162c02b848b0bba 0x145c088404186d2 0x4cc0af80c10aa6) (w 0x1ad4347864f15b6 0x2e6c4c380dd0b66 0xda424584f51616 0x2e6c0fb4097977e))))) (q (q (q (q (w 0x21fc32c802b0177 0x38a015c05700c6 0xac10280c503c2 0x70c3e986dd019e) (w 0x162c24584690bde 0x1141b48041012e 0xdc4018013031e 0x284c511402b800e)) (q (w 0x1062ee82ab08c2 0xd7a02bc1cf1875 0x37440378323141a 0x15c2c580f70bca) (w 0x63c1bf80410156 0x2af400380371006 0x1b455e40578056 0x38c0f5807a80c7))) (q (q (w 0x1fc043804703c2 0x1e8c07b86c90a86 0x3dc02a84690fa6 0xac55e805700c6) (w 0xae401801309ea 0x3441b980ad0105 0x22a447c84f50076 0x1e8c3a18045157a)) (q (w 0x17bc50384690ffa 0x11455e83b10062 0x11627a88fd1152 0x11e11981e901c1) (w 0x1562458a7300c9 0x34ec0a280470615 0xf1c1d04047857e 0x18e34786b280af)))) (q (q (q (w 0xc8c33e8ac5025d 0x8441858309056e 0xfdc1d08c43007a 0x75201ec58b07fa) (w 0x6240cc406583de 0x1d40eb406d8012 0x1f5c02485171216 0x1e8c456890f119e)) (q (w 0x17bc50386dd08d2 0x242a024c133122e 0x3dc55e8369007e 0x24201fc58d11de) (w 0x242a037c0dd01ce 0x29ac03ac913129e 0x1b244c68dfc80f7 0x5da03fc5ef0dba))) (q (q (w 0x12340b640839c06 0x11ac6168ab4810f 0x1d041fe850b0a22 0x15542664087810e) (w 0x745bc4091891a 0x286455e8e2709b2 0x199c335867f08d6 0x1f5c53382571526)) (q (w 0x226c44f82bf119e 0x281c44b8885111a 0xb43f185ef13f6 0x34200ec0e90f92) (w 0x317c043409795de 0x1ff42968bc6810f 0xda455e40ab88d2 0x327413286a8815b)))))) (q (q (q (q (q (w 0x91a05fc2bf0d02 0x299c15f8d3b01ba 0x1f8c56a85e50e66 0x14e45f340c1805a) (w 0x3092064cbc317ba 0x223444d8a671542 0x224c02d81e481a3 0x187413340d990c6)) (q (w 0x190c678811c81c3 0xf8a071c3db0af2 0xa341f140e78522 0x40667c83e281eb) (w 0xf8a081c10307c5 0x1041f141078262 0x3be07783e28083 0x662069c0d307c5))) (q (q (w 0x221403641118012 0x44e2f383a080db 0x34e42c282bf162d 0x2a8410741158b4a) (w 0x279c0fd812918d6 0xbb43d881150c3e 0x174c2ea87fd0fc6 0x44234802d0f96)) (q (w 0x22142d28a650cda 0x228c26d889f112e 0x37b42c540118222 0x1b404641158b02) (w 0x4661f2889280db 0x10fc2b385190ca5 0x171c2b984a10442 0xa5435684db1776)))) (q (q (q (w 0x1e43f68ba30222 0x227c23485ef011a 0x228c44d8ba100da 0x1d2400382fb112a) (w 0xbec003817480db 0xb5c6cc83c08243 0xa741988ba9001a 0x29e451c87430fda)) (q (w 0x11a403c84d709be 0x1724400866d01d2 0x3644d8897110a 0x9c23186d70d41) (w 0x1ccc05f80798afa 0x11a42f287e10fda 0x3444f81ad01d2 0x44417d8ba11136))) (q (q (w 0x1c446806d0242 0x12ec553400d8e92 0x3400383cc817f 0x1acc09f8794801b) (w 0x165433341258d6e 0x1d2444641278b36 0x6c0f481b88257 0x4b63ac810d0cde)) (q (w 0x4be48680371119 0x49c0b541318e92 0x4de01687e3026b 0x4c409fc2bf0bee) (w 0x2b1c12980e0828f 0x22544be87551646 0xffc23987fb029a 0x2e72070c2bf0222))))) (q (q (q (q (w 0x18742148ac70a2e 0x94c09986131036 0x19c15f87550ff6 0x52e3a481470b1e) (w 0x15f42bc89890245 0xa7c0f188268247 0x53e60082131096 0x340a589170246)) (q (w 0x4de15f813682a3 0x5ea0a8c5f702a2 0x48e09181d91802 0x6f40a9c753104d) (w 0x2060d6888d0102 0x2f5a035c1ad00d5 0x474254867f07be 0x3540a6845f0af2))) (q (q (w 0x11a43a187530afa 0x1ac06ac7fb00b6 0x52c2708081057e 0x54408881ad001a) (w 0x42c030411d8e92 0x27ec02481090cde 0x245c44685ef0dba 0x12608e82fb121a)) (q (w 0x11a43fe804f04fd 0x16403287c48297 0x5240a58975019e 0xb456a89d309ca) (w 0xaf417f82fd03da 0x179436f832517a2 0x1d0c1c282130472 0x16623487fd009e)))) (q (q (q (w 0x109c085805300c1 0x16444f88950e42 0xc945e881ed05fe 0x84c1c2804f0472) (w 0x1e8c3a185f705f6 0x179436f84690ffa 0x2252029c5ef1746 0x1a7402980130106)) (q (w 0x126024811d001a 0x53c01880c900c1 0x47417d84f500de 0x14e48b8913115a) (w 0xbec07b831500c1 0x21cc4c681528107 0x2234029814f0106 0x274c024811d122e))) (q (q (w 0x17dc02c40538bca 0x14c08e800d0d3a 0x1f343d3884080b3 0x1d0c02480591802) (w 0x1704420408388d2 0x16406c8c010f9a 0x11a43a180530106 0xb3a024c7490092)) (q (w 0x159426c8ac70c4a 0x32c701854f061e 0x14e08883b10382 0x15a02cc1a91015) (w 0x189428b82d30f52 0x19fc34786bf0d82 0xba02bc04f09ea 0xadc39f830b042e))))))))) (q (q (q (q (q (q (q (q (w 0x11ac24e80570cf2 0x225407b87d9040e 0x13d4027805312b6 0x11a43fe87a30bee) (w 0x2e8c50385e50e66 0xec401381790bde 0xb456a81570072 0x3654142402f8222)) (q (w 0xfa430e84d90c2e 0x2b1c532854f07ce 0x346c701854d163e 0x1e8c08881c10196) (w 0x281c2f286df08d2 0x172c27940538bde 0x1f40b485ab0f1e 0x277461b80a108da))) (q (q (w 0x20741f987d9040e 0x256c44a80f701f6 0x55c01783ff00a6 0x19c46681170762) (w 0x44408e869d0072 0x179436f89d30092 0x2b542f787991746 0xbe3a4800d005a)) (q (w 0x98458288310151 0x12a412180f7029a 0x1ac41e38ad30646 0x15e428b85390cc2) (w 0x13843a9857d02ae 0x4440d680270102 0x17944e984690e86 0xb456a85ef0f32)))) (q (q (q (w 0xbc024811d0e92 0x14743a7402f801a 0x12623487fd0e86 0x14e17389c71bf5) (w 0x15e03181130d6d 0x1f648680b31119 0x2f62041c02f027e 0x2b1c12284350326)) (q (w 0x184c30d861d07ce 0x281c3aa87fb04a6 0x19c1d882bf0bde 0x163c04181110072) (w 0x1cc03040838e92 0x2434489888d01de 0x2ea039c749115a 0x2e1b4800b0132))) (q (q (w 0x26663e80d700ad 0x2f4444d8cc90345 0x13c19483250126 0x2642c08213070a) (w 0x17dc005806102ae 0x1b7c23487fd0e86 0x1cc0168ad50bca 0x34017874905f6)) (q (w 0xbf42ed40938106 0x5240a2831900ca 0xc9427280cf17a2 0x210c42a88410652) (w 0x84c600838510b2 0x18ec34e85f70126 0x1b7c4e984690e86 0x1cc0168ad50bca))))) (q (q (q (q (w 0x34017874905f6 0xbfc01840658106 0xc940058bd100c2 0x30041c288530652) (w 0x254c4ab88950426 0x13d403980651172 0x20c3a482fb0bee 0x1b7c2348743005e)) (q (w 0x224a005c00d0bca 0x2c00988950092 0x1bb2005c00d0e92 0x3c407c81550006) (w 0x1b7c2b7873f06ae 0x40466540038bca 0x3752032c749083a 0x309c32880570c5a))) (q (q (w 0x1942c085ab0b8e 0x26c3a481c1020e 0x1a3c3188d4e80cb 0xbec02c884502fa) (w 0x2b54032802d15aa 0x278446683b1005a 0x1d2400581110072 0x2e006802f0106)) (q (w 0x1cbc22b80d70621 0x212a02cc84f0eba 0x209c3d380659802 0x17944e980f7131a) (w 0x22340ec806480e7 0x4aa032c64300e6 0x184032807501ee 0x2c01782fb00b2)))) (q (q (q (w 0x17bc5d184690e86 0xafc09a4059801a 0xb43f1805900cb 0x1bc03f40598bee) (w 0x1ebc06980150a72 0x21d4413401590d2 0x19bc4c680af0276 0x223400a806101ee)) (q (w 0x243c45682fb0e92 0x1642f289d31226 0x56006802f0016 0x1ebc037c5170e9d) (w 0x1ce23487fd0e86 0x1d663e83110cf9 0x55c0e18031014d 0x28ca018c02d15aa))) (q (q (w 0x1d42c080311992 0x2f4415b82fd05fe 0x13c11c8323064a 0x13d46008213070a) (w 0x11a43fe87430bee 0xb456a85e50dbe 0xbec00a807300c2 0xbc00580590e92)) (q (w 0x22940184075801a 0x2102018c5e513a6 0xbfc01880d90dae 0x13c11c832517a2) (w 0x1d46008213070a 0x1ff436f807300c2 0x17dc23485e50e86 0x1d2400a800b05f6)))))) (q (q (q (q (q (w 0x360068059005e 0x3400587490101 0x543a4805a802b 0x2c00681ad0c86) (w 0x340d683db005e 0x9a00ac02f0016 0x6b400a83db0e92 0x2e017800b001a)) (q (w 0x228c44a84db023d 0x223444b816a801b 0x1d24005800f0bee 0x1c441ab8276802b) (w 0x3c42ea82b10436 0x22fc39c873301f2 0xafc07485e50ade 0xc608c88a2805f))) (q (q (w 0x15bc01787e1017d 0xbec5bd811101d2 0x227c44682bf110a 0x2c00785a51146) (w 0x21a00ac749002a 0x208c1b78a870a2e 0xc45d98c0d0e86 0xbec4518b7b1542)) (q (w 0x3032017c895057e 0xbc030403189b6 0xbec4518b7b0062 0x136c2b5402f912a) (w 0x2dec44a802f0222 0x14a017c2fb1146 0x1d0c25184ef0826 0x2ecc6068a8d1046)))) (q (q (q (w 0x17dc36b88411542 0xc615f88a30c76 0x1c7418281f91ac9 0x1c9400f810f0e2a) (w 0x50409e872d138e 0xe1447282a90e86 0x16942fb803110c6 0x7e15f88851146)) (q (w 0xc60d686b90d41 0xc436b824103e9 0x2234017801f035a 0x3c17d88a316f6) (w 0x563a480150016 0x222200fc15d0bf1 0x54005800f0e92 0x2234044890c801f))) (q (q (w 0x1f8c2fb8065002b 0x1d0c0b3402f805a 0x334a029c00f08d2 0x244f088cd14c6) (w 0xe8434a8053035a 0x17ec2de8c43130a 0x1d2440780e701ea 0x3c65f86390c22)) (q (w 0x2ad40f840538016 0xcc26780190122 0x177465285bb08de 0x66005800f00a6) (w 0x2fd455a8e8703e5 0x32bc5ac803517ee 0x2c00c8c7d07ee 0x19ac099834e8033))))) (q (q (q (q (w 0xb43f182bf0d3e 0x5603380148067 0x1604129860f0065 0x23a46ea86b28067) (w 0xafc46686670cfe 0x13d43a48015005e 0x6407280610b02 0xb43f182fb0016)) (q (w 0x19c0974015801e 0x1a64267850a80a7 0xd72032c60900b3 0xabc1d08d1f0d2a) (w 0xd9c683898908ce 0x2c0078019002a 0x2c007801500ca 0x7c43640158032))) (q (q (w 0x245c486812f11d6 0xba00fc0090066 0xf1429e874909a6 0xbec30b801f00c2) (w 0xfdc1cb801909ea 0xafc098401f802a 0x11ac01687e30cd6 0x7c20d8b3b0012)) (q (w 0x16400a80190b02 0x2c007801507ee 0x663a48066802b 0x7e09f81091219) (w 0x1d24029402f802a 0x38408a83fe8067 0xb43f187490222 0xcc00a80598016)))) (q (q (q (w 0x1640194015805e 0x1504524401f803e 0x51c3a488cd0bba 0x56007800b002a) (w 0x1da410683cb0095 0xc941948b74805f 0x1d5439f8003009a 0x17dc3a48885112e)) (q (w 0x7040e584f50222 0x8cc6d2404b857e 0x225438b810d1792 0x4442fb874904b6) (w 0x1ccc4a988b9057e 0x1d542f2873f009a 0x9b401982bf0096 0x2a12019c147002a))) (q (q (w 0x27344c482ad187e 0xcc00f404b9396 0x2c00780150096 0x300414f811a802b) (w 0x17dc09b89170426 0x5c380401f802a 0x21cc0768b9e802f 0x5c41387531c12)) (q (w 0x1ff44e98a0702b2 0x17bc0a787430dc6 0x242c44684690bca 0x1694456890f122e) (w 0x17dc09b80150016 0x3a00bc749003e 0x5e00580170086 0xafc27081ad01a9))))))) (q (q (q (q (q (q (w 0x3c00a808100d6 0x7e3a480170222 0x7c2ee8b650af1 0x3c00a8017035a) (w 0xac48640158016 0x254c05e895a802f 0x3f401585431172 0x542fb8d39002e)) (q (w 0x1fa00bc7490016 0x1e9c69c81df01fa 0x363c27587490afa 0x2f341fb83a10bc6) (w 0x1406d8055101e 0x3c2c585f7002e 0x5e00a82fb0016 0x2d4c01a82530041))) (q (q (w 0x6b42c580db007a 0x1ccc17d800b002a 0x82a00fc0170bca 0x1b7c00f83ff01f6) (w 0x233407e81c10bca 0x162c2fb8d3913c2 0x6400580150012 0x9a00fc749002e)) (q (w 0x7c0028749145e 0x2c00a8017035a 0xe841ec80b0800b 0x202c4d7824b0d1e) (w 0x162c00285dd06e2 0xbec005800f002a 0x1842e480c0800b 0x22345d0800d113e)))) (q (q (q (w 0xbec00388a31136 0x7444e400b800a 0x360058005112a 0x11c1a485830251) (w 0x3dc3ac866f0292 0x1f242f2873313a6 0x1f8c15f812701d2 0x127c299400f805a)) (q (w 0x2b1c06f866b07d6 0x50c4ad8903180e 0xbec02e81c31172 0x49c27a80e90f92) (w 0x1401687e3057e 0xec2e5808a802b 0x227c48c8427119e 0x12dc00a889b112a))) (q (q (w 0x1a7423487d30f46 0x1f8c15f81270016 0x560028053005a 0x3dc45c827f12b5) (w 0x1f8c15f8127006e 0x380c05c4017805a 0x18400b8895113e 0xafc09380f3002a)) (q (w 0xb43f182fb00a6 0x32005c00b000a 0x1fea005c00b0026 0x4340f480c30292) (w 0xafc08885e50e66 0xe341c08002801b 0x1a1c006889f110a 0x3a43e486810252))))) (q (q (q (q (w 0x11dc09386671bda 0xb43f185830cd6 0x5e400ac111057e 0x151c01c801909a6) (w 0x25e2005c0050016 0xa641284017818e 0x2e3a4800a803b 0x84c192829904b1)) (q (w 0x142459a8051011a 0x291448a8917019a 0x11a43a1890f1226 0x7e00280e90f92) (w 0x182010c1af12e9 0x1a1c420817b025a 0x274c17d8c010252 0x3a43e485e50e66))) (q (q (w 0xb43f18667024e 0x1c5504033857e 0x9fc0928790806b 0x23444d80170646) (w 0xbec0f780210b06 0xb43f182bf024e 0x43400d800e802f 0x286403087cd0eb2)) (q (w 0x31406680330f4e 0x274c234874305f6 0x19ac23585e50e66 0x3cc00b86670cfe) (w 0x3e15f802d0fc6 0xd400780b5113d 0x1f8c07980170cce 0xafc0058005005a)))) (q (q (q (w 0x9fa007c749003e 0x1844b580f702ae 0xafc0938ad505f6 0xd2010c02d0fc6) (w 0x199c235867f1432 0x1f8c00b80210cd6 0x3c07982bf005a 0x5e3a4801f000a)) (q (w 0x58416681230045 0x3c00f82bf002e 0x1f8c234874305f6 0x3e0058005005a) (w 0xec456083031811 0x244c48a890b00f6 0x1d4c0514017800a 0x5c29b8827047e))) (q (q (w 0x1f4c48a89170c3e 0x1401687e308d2 0x3c08881ad0016 0x8600380d0803f) (w 0x157c0de8753106d 0x52011c1ad113a 0x172c4e040338366 0x1fec56583eb042e)) (q (w 0x95c59a830d0b56 0x160c33580331992 0x1f2456a84690ffa 0xafc093811101d2) (w 0xce270802d0fc6 0x8c019808f1135 0x2c3a484e1018a 0xce002800f003e)))))) (q (q (q (q (q (w 0x6cc1d380151291 0xafc088896b0046 0x7c01687e30016 0x1d24002800f0066) (w 0x52400d80468017 0x3dc3ac866f001f 0x1d245d04015821a 0x604682fb0002)) (q (w 0x53c2bc85170bd9 0x245c0298005122a 0xa641ab82788037 0x22e44ad838d04fe) (w 0x179436f800b0056 0xb43f182bf024e 0x246400e89be803f 0x2254442889f0426))) (q (q (w 0x1e8c00585a5003e 0xcb400284690fa6 0x140798329064a 0x1b2200ec01b011a) (w 0xafc1858543001e 0x227a007c5e50e66 0x133406e800f1536 0x1acc33f8a5708d6)) (q (w 0x3e0468323057e 0x21042e087a700b5 0x3c03080150f9a 0x3cc000832b003a) (w 0x169417d801b011a 0x274c23487430016 0x1d2400285e50e66 0x2e04080188003)))) (q (q (q (w 0xa42708a550725 0x692007c001000a 0xe045e4800309ea 0x44454d8687071a) (w 0x1f8c09385e50e66 0x7ac2698179005a 0x1a7460f82bf0eaa 0x2c0028029001e)) (q (w 0x30c4565400f8002 0x3c00ac02309c2 0x11a43fe8001035a 0x4aa000c749000a) (w 0x243c4568085000e 0x1448a89170002 0x3c3a4800a801f 0x3e3a4889e8017))) (q (q (w 0x226c1448ba1060d 0x6e44f8111112a 0x11a43a181fd0709 0x6a00ec00505f6) (w 0x1c00e82fb0e92 0x1d2400888948037 0x74003800b0036 0x85c1d785ae8023)) (q (w 0xeb43fb863f12e6 0x1a34253852516ea 0x1b7c06284270532 0x84c0168ad50bca) (w 0xca419287fd009e 0x6e2348743070a 0x25ec57f80950159 0x13940a4801b1192))))) (q (q (q (q (w 0x417d8385009e 0x1634008869d0016 0x1423487fd0e86 0x25cc17e87ee803f) (w 0x129c1ab863f0f66 0x31400d868d0e42 0xb456a85e50dbe 0xc943fe804f0426)) (q (w 0x6e2348743070a 0xdcc26c84d5038d 0x8e03083b1012e 0x400f801b001d) (w 0x4434e80050016 0x190401787508037 0x129c292851d0a52 0x314213868d0e42))) (q (q (w 0x17bc50382130d3a 0x7e23487fd009e 0xc9400f802b001d 0x440028001011a) (w 0x1400081870036 0xa007c0110d3a 0x1ee41c0868d0572 0x187c2f685670a3a)) (q (w 0x13c0e581c1018a 0x6e08884690ffa 0xa400d87490195 0x2f243a488948037) (w 0x50c0e483250572 0x6c45c895312b6 0x44401485e50e66 0x14008869d001e)))) (q (q (q (w 0x15e2007c00b0002 0x129a008c1df00de 0x21f443f887710ca 0x2c00081c30022) (w 0x1d0c00e869d001e 0x2e00284690ffa 0x22744428897094d 0x210c2534011913e)) (q (w 0x3004027885b10ba 0x4423487fd0016 0x14000801d0d3a 0x28e400a40018e92) (w 0x40d6800f01d2 0x552000c749000a 0x1d24068400b816e 0x1401687e3000e))) (q (q (w 0x1f8c4f58666801f 0x1f40004011805a 0x2c33540158e92 0x226c53380490156) (w 0x2743778287112a 0x7ac13781fb0d9e 0x84c3aa87fb06ae 0x23419183250652)) (q (w 0x179436f89d30c76 0xb43f182bf024e 0x1400080150e92 0x3e00c800b801e) (w 0x1fec6ad86ef02a9 0xec40068003061a 0x19ac23b815704ae 0x2b040bc81290cce)))))))) (q (q (q (w 0x1d2401c84d30b06 0x2b5400580290222 0x3a43e4802d0fc6 0xe00782bf000a) (w 0x1e9c03f82ff0021 0x1b5c4368b6b1216 0x234191832b1096 0x4001888d000e)) (q (w 0x291448a85ef0f32 0x82005c749000a 0x27ac4d1400d800a 0x9bc367809d050e) (w 0x1d54109835703d6 0x23419183250652 0x1b7c4e9863b001a 0xafc09380010bca))) (w 0x1401687e30016 0xb8e92 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,16107651127),(1,1035951072080715831),(2,15772106807),(3,16644522015),(4,1761313),(5,1035930176594567200),(9,1008926175780929567),(11,916145150349427393498710491191),(17,284369308173030940138318064488647122116182064234774560),(18,338961285193281095766074667830363310784543),(19,86871888511009),(20,128657893703713),(21,8523404670631435042847),(22,420),(24,1085491215858860065),(27,8264979077780998455327),(28,1035951070201561121),(31,38884584291486334111882322128536854551),(32,9187564043225508487282),(33,136905372786720),(34,41376886865288305401065449799196868639),(36,136895707963424),(43,1121528812058116210),(47,986401031759044747),(48,14362787926),(49,136903493353586),(54,1117019166458986551),(59,2150183023828508639873210566041629),(60,8892344041415696597025),(70,458784),(77,16174686353),(78,277328793864097631546246447120),(79,442401),(87,4442129984662202485270429617610779),(88,1121528813870252146),(113,1085491215993126942),(117,132506990575761),(127,145657469588912281005942810685676963708951),(129,1121528812326690961),(130,123707273224246),(136,704545),(144,1116994972772917280),(149,12482723870),(177,8264852994036614610977),(197,1121520566727778418),(250,86871888756769),(265,393248),(290,56630687907854),(380,132505983885488),(436,8338914727845095194738),(464,14228750536),(511,1008926173902356513),(536,1085454381278830623),(537,32438411845661),(558,132506252378321),(564,413),(567,9187564043226314358899),(584,120410684416114),(626,2176972536115204710426),(683,981871590655082529),(708,15705333875),(710,15705358563),(719,132506252443860),(754,432),(792,1121528812594897041),(801,132506252435616),(818,132505379938449),(854,13872496536165609562167),(860,132506251952273),(868,17594266632214),(875,132506251927705),(879,3547451),(913,25503375581),(925,1288047087694594065),(927,3959832602),(932,159),(935,1711543796972093472),(937,123705796829329),(962,481941791085092944),(1009,3449203),(1025,183),(1038,1414180314733232159),(1126,123155906756641),(1174,132504910127280),(1257,3547423),(1264,123155906691105),(1325,1121528813870293106),(1329,7674638256168789745799),(1334,1017933926604423282),(1356,130307833036972),(1437,130306826453197),(1488,1116992773749678110),(1630,187),(1640,1085496168627437740),(1728,8744693534779314937998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2404126 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x6b40008643002d 0xb43f1800b0222 0x190c2ab400d8006 0x38c218881d0ea6) (w 0x179436f80030002 0x3415f800b035a 0x2bc03040038e92 0xfc01286c906d2)) (q (w 0x163400082fb000e 0x243c4568003000a 0x2e095890d1226 0x1acc03187230b3d) (w 0xc003808d0646 0x4ac00084690ffa 0x24b41d0400b8016 0x1adc28b85e70a22))) (q (q (w 0x16340098a6d0e9e 0xa5400180010ffa 0x139409983230426 0x142348743070a) (w 0x8a005c1210016 0x224c02b8369080a 0x12419183250652 0x226c44b889d070a)) (q (w 0x1a740058885112a 0xc2c682fb0242 0x1423487fd0e86 0xbe42cf400b8002) (w 0xa54191805700c6 0x2c0908213070a 0x423487430006 0x12440b1400b8e92)))) (q (q (q (w 0x298c54c8b3b00be 0x199407586310206 0x233401381ad0316 0x2a62006c9e10136) (w 0x1c46c080a500d2 0xfb421f82450caa 0x26c00683ff0f0a 0x163401389e10072)) (q (w 0x1d240148111035a 0x2c00280030002 0xc03c400d80da 0x4006800b035a) (w 0x1d2409040038e92 0x2741368cd08017 0x171c11d86ab0d16 0x18ec0e886ad09b6))) (q (q (w 0xa5408884690fda 0xc436b81f4801b 0xe0c00688950d72 0x2e844518885112e) (w 0x11a43a1800705f6 0x2c0d680050002 0x1d244f0400b8e92 0x10c000400d8082)) (q (w 0x11ba007c00b0006 0x142c4800f0012 0x16000800b0006 0x1400780090019) (w 0x2600580010006 0x1452d845d0161 0x2400080030016 0xa7417080768003))))) (q (q (q (w 0x84c39f808d04de 0x222a001c1390866 0x400380059006 0x222c01b88f68013) (w 0x112005c8030002 0x23dc00380130056 0x2c40180011116 0x400240078e92)) (q (w 0x23414e80fe800b 0x4e410986c90e7e 0x414445886b0006 0x23bc45488f91202) (w 0x1d2440180070002 0x1e000809e8007 0xdc02240038006 0x4401801311ee))) (q (q (w 0xb8439d809c8017 0x1cfc4e9826f0472 0x1794219808d0426 0x22a447c886b0272) (w 0xc31d800111de 0x2e0058008801b 0x2c00081050019 0xa000c0051006)) (w 0x1c00480010086 0xcbd0e92 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  intro h23 h30 h32 h39 h55 h59 h61 h62 h95 h96 h97 h108 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z903 82),(R (R Z1900 u97 97) u103 103),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z328,Z3958,Z328,Z328⟩,(R u82 Z1114 82),Z2091,(R u62 Z2966 62)⟩,⟨⟨Z542,Z4046,Z542,Z542⟩,Z1349,(R Z2299 u61 61),Z3467⟩,⟨⟨Z715,Z4162,Z715,Z715⟩,(R u32 Z1623 32),Z2488,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,Z953,(R u98 Z1943 98),(R u62 Z2761 62)⟩,⟨⟨Z401,Z3978,Z401,Z401⟩,(R Z1205 u23 23),(R u34 Z2125 34),Z3086⟩,⟨⟨Z594,Z4085,Z594,Z594⟩,(R Z1391 u123 123),(R u62 Z2337 62),Z3546⟩,⟨(R Z750 u31 31),(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),Z3756⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3919,(R Z191 u66 66),(R Z191 u66 66)⟩,Z995,(R u39 Z2013 39),Z2875⟩,⟨⟨(R u65 Z443 65),Z4005,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1251,(R Z2193 u59 59),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z626,Z4122,Z626,Z626⟩,Z1428,Z2370,Z3613⟩,⟨(R u32 Z787 32),(R (R Z1794 u97 97) u103 103),(R Z2644 u123 123),Z3794⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1059,Z2056,Z2922⟩,⟨⟨Z515,(R Z4026 u23 23),Z515,Z515⟩,(R u18 Z1290 18),Z2233,Z3341⟩,⟨⟨Z651,Z4142,Z651,Z651⟩,(R u95 Z1484 95),Z2435,Z3661⟩,⟨Z818,(R u98 Z1838 98),Z2680,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z910 82),(R u34 Z1910 34),Z2732⟩,⟨⟨Z334,(R Z3963 u23 23),Z334,Z334⟩,(R u82 Z1121 82),Z2100,(R u62 Z2977 62)⟩,⟨⟨Z547,Z4054,Z547,Z547⟩,(R (R Z1366 u31 31) u59 59),Z2311,Z3493⟩,⟨Z721,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2513,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3904,(R u65 Z125 65),(R u65 Z125 65)⟩,Z964,(R u98 Z1950 98),Z2776⟩,⟨⟨Z405,Z3983,Z405,Z405⟩,Z1215,(R u34 Z2137 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z613 u108 108),Z4093,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u32 Z1399 32),(R u62 Z2343 62),Z3560⟩,⟨(R u95 Z762 95),(R u39 Z1752 39),Z2598,Z3762⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3923,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),(R u39 Z2019 39),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4009,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1260,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3318⟩,⟨⟨Z632,Z4127,Z632,Z632⟩,(R Z1441 u96 96),(R Z2380 u126 126),Z3617⟩,⟨Z792,(R u34 Z1800 34),Z2652,Z3803⟩⟩,⟨⟨⟨Z288,(R Z3943 u23 23),Z288,Z288⟩,Z1070,(R Z2060 u103 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z520,(R Z4030 u23 23),Z520,Z520⟩,(R u82 Z1319 82),Z2240,Z3427⟩,⟨⟨Z657,Z4146,Z657,Z657⟩,Z1532,Z2453,Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1854 39),Z2691,Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3883,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z917,(R u34 Z1918 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z353,Z3970,Z353,Z353⟩,(R u95 Z1166 95),Z2109,Z2995⟩,⟨⟨Z556,Z4058,Z556,Z556⟩,Z1370,(R (R Z2326 u111 111) u125 125),Z3500⟩,⟨Z725,(R u34 (R u1 Z1669 1) 34),(R Z2539 u97 97),Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3910,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),(R u39 Z1965 39),Z2795⟩,⟨⟨(R u1 Z420 1),Z3995,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1229 u96 96),(R u98 Z2160 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z617 u108 108),Z4114,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1404,(R u62 Z2349 62),Z3575⟩,⟨Z779,(R u39 Z1763 39),(R (R Z2620 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3930,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1021,Z2028,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z486,Z4013,Z486,Z486⟩,Z1274,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3325⟩,⟨⟨Z638,Z4131,Z638,Z638⟩,Z1447,(R u63 (R u39 Z2390 39) 63),Z3632⟩,⟨(R u32 Z797 32),(R u34 Z1811 34),Z2656,Z3823⟩⟩,⟨⟨⟨Z300,Z3950,Z300,Z300⟩,(R u18 Z1083 18),Z2070,Z2948⟩,⟨⟨Z528,Z4036,Z528,Z528⟩,(R u82 Z1328 82),Z2247,Z3451⟩,⟨⟨Z665,Z4150,Z665,Z665⟩,(R (R Z1550 u96 96) u126 126),(R Z2460 u64 64),Z3684⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1868 39),Z2696,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3895,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z938 u23 23),(R u98 Z1936 98),(R Z2751 u125 125)⟩,⟨⟨Z392,Z3974,Z392,Z392⟩,(R u32 Z1197 32),(R Z2115 u97 97),(R Z3016 u126 126)⟩,⟨⟨Z571,Z4062,Z571,Z571⟩,(R u95 Z1378 95),Z2330,Z3517⟩,⟨Z737,(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),Z3739⟩⟩,⟨⟨⟨Z176,Z3914,Z176,Z176⟩,(R u18 Z981 18),(R (R u39 Z1982 39) u55 55),(R Z2805 u126 126)⟩,⟨⟨(R u1 Z426 1),Z3999,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1236,Z2172,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z621,Z4118,Z621,Z621⟩,(R u32 Z1413 32),Z2359,Z3591⟩,⟨(R u32 Z783 32),Z1780,Z2636,Z3789⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1044 u23 23),Z2052,(R Z2911 u128 128)⟩,⟨⟨(R Z507 u66 66),(R Z4020 u23 23),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1283,Z2228,Z3333⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u63 Z2398 63),Z3639⟩,⟨Z810,(R u98 Z1826 98),Z2671,Z3830⟩⟩,⟨⟨⟨(R u39 Z307 39),Z3954,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1107 82),Z2083,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z532,Z4042,Z532,Z532⟩,Z1337,Z2283,Z3462⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,(R u127 (R u95 Z1597 95) 127),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3696⟩,⟨(R u18 Z890 18),Z1887,Z2706,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3876,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z906 82),(R (R Z1901 u97 97) u103 103),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z329,Z3959,Z329,Z329⟩,(R u82 Z1115 82),Z2093,Z2969⟩,⟨⟨Z543,Z4047,Z543,Z543⟩,Z1355,(R Z2300 u61 61),Z3488⟩,⟨⟨Z718,Z4163,Z718,Z718⟩,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2499,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3900 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z961,(R u98 Z1944 98),(R u62 Z2762 62)⟩,⟨⟨Z402,Z3979,Z402,Z402⟩,Z1211,(R u34 Z2128 34),Z3087⟩,⟨⟨Z597,Z4087,Z597,Z597⟩,Z1394,(R u62 Z2339 62),Z3547⟩,⟨Z751,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2587 82) 98),Z3758⟩⟩,⟨⟨⟨Z194,Z3920,Z194,Z194⟩,(R u82 Z997 82),(R u39 Z2014 39),Z2878⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1254,(R Z2195 u59 59),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z628,Z4124,Z628,Z628⟩,Z1430,(R Z2376 u126 126),Z3614⟩,⟨Z788,(R (R Z1795 u97 97) u103 103),(R (R Z2645 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨Z244,Z3940,Z244,Z244⟩,Z1064,Z2057,Z2932⟩,⟨⟨Z517,(R Z4027 u23 23),Z517,Z517⟩,(R u18 Z1297 18),Z2235,Z3392⟩,⟨⟨Z652,Z4143,Z652,Z652⟩,(R u95 Z1485 95),Z2446,Z3663⟩,⟨Z821,(R u98 Z1841 98),Z2681,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z912 82),(R u34 Z1911 34),Z2733⟩,⟨⟨(R Z349 u103 103),Z3964,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1156,Z2102,(R u62 Z2978 62)⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3495⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),Z2525,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3907,(R u65 Z126 65),(R u65 Z126 65)⟩,Z966,Z1955,Z2782⟩,⟨⟨Z406,Z3984,Z406,Z406⟩,Z1218,(R u98 Z2148 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z614 u108 108),Z4095,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u32 Z1400 32),Z2344,Z3561⟩,⟨(R Z772 u111 111),(R u39 Z1753 39),(R (R Z2615 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3924,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1009 82),(R u39 Z2020 39),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4010,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,(R (R Z2218 u108 108) u111 111),Z3319⟩,⟨⟨Z633,Z4128,Z633,Z633⟩,(R Z1442 u96 96),(R Z2381 u126 126),Z3618⟩,⟨(R u32 Z793 32),(R u34 Z1801 34),Z2653,Z3806⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3944,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1074,Z2064,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z522,(R Z4031 u23 23),Z522,Z522⟩,(R u82 Z1322 82),Z2241,Z3445⟩,⟨⟨Z659,Z4147,Z659,Z659⟩,Z1534,(R Z2456 u64 64),Z3680⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1855 39),Z2692,Z3854⟩⟩⟩,⟨⟨⟨⟨Z88,Z3884,Z88,Z88⟩,Z925,(R u34 Z1922 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z361,Z3971,Z361,Z361⟩,(R Z1178 u119 119),(R Z2111 u97 97),Z3001⟩,⟨⟨Z558,Z4059,Z558,Z558⟩,(R u95 Z1372 95),(R Z2327 u125 125),Z3503⟩,⟨Z726,(R u34 Z1719 34),Z2541,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3911,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z972 18),(R u39 Z1971 39),(R Z2800 u126 126)⟩,⟨⟨(R u1 Z421 1),Z3996,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1232 u96 96),(R u98 Z2163 98),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,(R u32 Z1406 32),Z2351,Z3579⟩,⟨(R u32 Z780 32),(R u39 Z1764 39),Z2623,Z3774⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3931,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1023,Z2029,(R Z2908 u119 119)⟩,⟨⟨Z497,Z4014,Z497,Z497⟩,Z1277,(R (R Z2222 u111 111) u123 123),Z3327⟩,⟨⟨Z639,Z4133,Z639,Z639⟩,(R (R Z1468 u30 30) u31 31),(R u63 Z2392 63),Z3633⟩,⟨Z804,(R u34 Z1813 34),Z2664,Z3826⟩⟩,⟨⟨⟨Z302,Z3951,Z302,Z302⟩,(R u18 Z1089 18),Z2076,Z2958⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,(R u82 Z1329 82),Z2249,Z3452⟩,⟨⟨Z667,Z4153,Z667,Z667⟩,(R u127 (R u95 Z1592 95) 127),Z2476,Z3686⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,Z2697,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3896,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z940 u23 23),(R u98 Z1937 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z398,Z3975,Z398,Z398⟩,(R u32 Z1199 32),Z2117,(R Z3017 u126 126)⟩,⟨⟨Z574,Z4063,Z574,Z574⟩,(R u95 Z1379 95),Z2331,Z3521⟩,⟨(R Z747 u31 31),(R u98 Z1737 98),(R u34 (R u18 Z2561 18) 34),Z3741⟩⟩,⟨⟨⟨Z184,Z3915,Z184,Z184⟩,(R u18 Z983 18),(R (R u39 Z1983 39) u55 55),Z2859⟩,⟨⟨(R u65 Z437 65),Z4000,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1242,Z2174,(R u62 Z3194 62)⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,Z1418,Z2362,Z3593⟩,⟨Z784,Z1781,(R (R Z2641 u119 119) u123 123),Z3791⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1046 u23 23),Z2053,Z2912⟩,⟨⟨(R Z510 u66 66),(R Z4023 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1286,Z2229,Z3335⟩,⟨⟨Z646,Z4137,Z646,Z646⟩,(R (R Z1473 u31 31) u61 61),(R u63 (R u39 Z2399 39) 63),Z3641⟩,⟨Z812,(R u98 Z1828 98),Z2673,Z3831⟩⟩,⟨⟨⟨(R u39 Z309 39),Z3955,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1108 82),Z2086,(R Z2962 u123 123)⟩,⟨⟨Z534,Z4043,Z534,Z534⟩,Z1341,Z2285,Z3463⟩,⟨⟨(R Z694 u30 30),Z4158,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u127 (R u95 Z1598 95) 127),(R (R Z2485 u111 111) u128 128),Z3697⟩,⟨(R u18 (R Z900 u2 2) 18),Z1888,Z2707,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),Z1905,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z331,Z3961,Z331,Z331⟩,(R u82 Z1119 82),Z2094,(R u62 Z2971 62)⟩,⟨⟨Z544,Z4048,Z544,Z544⟩,(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3489⟩,⟨⟨Z719,Z4165,Z719,Z719⟩,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z2511,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,(R u98 Z1948 98),(R u62 Z2767 62)⟩,⟨⟨Z403,(R Z3981 u23 23),Z403,Z403⟩,Z1212,(R u34 Z2131 34),Z3091⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,(R u32 Z1395 32),(R u62 Z2341 62),Z3553⟩,⟨(R u95 Z753 95),Z1746,Z2594,Z3759⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3921,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z998 82),(R u39 Z2016 39),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4007,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1256,(R Z2196 u59 59),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z630,Z4125,Z630,Z630⟩,Z1436,(R Z2378 u126 126),Z3615⟩,⟨(R u32 Z789 32),(R (R Z1798 u97 97) u103 103),(R (R Z2646 u119 119) u123 123),Z3800⟩⟩,⟨⟨⟨Z275,Z3941,Z275,Z275⟩,Z1065,(R Z2058 u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z518,(R Z4028 u23 23),Z518,Z518⟩,(R u18 Z1303 18),Z2236,Z3395⟩,⟨⟨Z653,Z4144,Z653,Z653⟩,(R u95 Z1487 95),Z2448,Z3665⟩,⟨(R Z824 u96 96),(R Z1850 u108 108),Z2682,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z914 82),(R u34 Z1916 34),Z2736⟩,⟨⟨(R Z350 u103 103),Z3965,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u95 Z1157 95),Z2103,Z2989⟩,⟨⟨Z551,Z4056,Z551,Z551⟩,(R u95 Z1368 95),(R Z2324 u111 111),Z3496⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),(R Z2537 u97 97),Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3908,(R u65 Z127 65),(R u65 Z127 65)⟩,Z967,(R u39 Z1959 39),Z2783⟩,⟨⟨(R u1 Z408 1),Z3985,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1224,(R u98 Z2151 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z615 u108 108),Z4097,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u32 Z1401 32),(R u62 Z2345 62),Z3572⟩,⟨Z777,Z1754,(R (R Z2616 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3926,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1010 82),(R u39 Z2021 39),Z2897⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,Z1268,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3321⟩,⟨⟨Z634,Z4129,Z634,Z634⟩,(R Z1443 u96 96),(R u63 Z2385 63),Z3619⟩,⟨(R u32 Z794 32),(R u34 Z1802 34),Z2654,Z3813⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3945,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1076,Z2065,Z2946⟩,⟨⟨Z524,(R Z4032 u23 23),Z524,Z524⟩,(R u82 Z1323 82),Z2242,Z3446⟩,⟨⟨Z663,Z4148,Z663,Z663⟩,(R (R Z1548 u96 96) u126 126),(R Z2458 u64 64),Z3682⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1866 39),Z2693,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,Z926,(R u34 Z1924 34),(R Z2749 u119 119)⟩,⟨⟨Z378,Z3972,Z378,Z378⟩,Z1182,(R Z2112 u97 97),Z3007⟩,⟨⟨Z559,Z4060,Z559,Z559⟩,(R u95 Z1373 95),(R (R Z2328 u111 111) u125 125),Z3505⟩,⟨Z729,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3737⟩⟩,⟨⟨⟨Z158,Z3912,Z158,Z158⟩,(R u18 Z973 18),(R (R u39 Z1979 39) u55 55),(R Z2801 u126 126)⟩,⟨⟨(R u1 Z423 1),Z3997,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1233 u96 96),(R Z2166 u108 108),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,(R u32 Z1407 32),Z2356,Z3582⟩,⟨Z781,(R u39 Z1765 39),Z2624,Z3784⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3932,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1032,Z2037,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z498,(R Z4017 u23 23),Z498,Z498⟩,Z1280,Z2224,Z3328⟩,⟨⟨Z640,Z4134,Z640,Z640⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u63 Z2394 63),Z3635⟩,⟨Z805,(R u34 Z1815 34),Z2665,Z3827⟩⟩,⟨⟨⟨(R u39 Z304 39),Z3952,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u18 Z1095 18),Z2077,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z530,Z4040,Z530,Z530⟩,(R u82 Z1332 82),Z2276,Z3456⟩,⟨⟨Z668,Z4154,Z668,Z668⟩,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3688⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,Z2699,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3897,(R u1 Z101 1),(R u1 Z101 1)⟩,Z950,(R u98 Z1938 98),Z2753⟩,⟨⟨Z399,Z3976,Z399,Z399⟩,(R u32 Z1200 32),(R u34 Z2119 34),Z3071⟩,⟨⟨Z592,Z4081,Z592,Z592⟩,Z1381,(R u62 Z2332 62),Z3524⟩,⟨(R Z748 u31 31),(R u98 Z1739 98),(R u98 (R u82 Z2577 82) 98),Z3745⟩⟩,⟨⟨⟨Z185,Z3916,Z185,Z185⟩,(R u18 Z985 18),(R (R u39 Z1984 39) u55 55),Z2871⟩,⟨⟨(R u65 Z440 65),Z4002,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1247,Z2179,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z624,Z4120,Z624,Z624⟩,Z1423,Z2364,Z3595⟩,⟨(R u32 Z785 32),Z1782,(R (R Z2642 u119 119) u123 123),Z3792⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3936,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1053,Z2054,Z2920⟩,⟨⟨Z512,(R Z4024 u23 23),Z512,Z512⟩,Z1287,Z2230,Z3337⟩,⟨⟨Z648,Z4138,Z648,Z648⟩,(R u95 Z1474 95),(R u63 Z2401 63),Z3644⟩,⟨Z814,(R u98 Z1829 98),Z2678,Z3832⟩⟩,⟨⟨⟨(R u39 Z315 39),Z3956,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z1109 82),Z2088,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z536,Z4044,Z536,Z536⟩,Z1343,Z2294,Z3464⟩,⟨⟨(R Z695 u30 30),Z4159,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u127 (R u95 Z1599 95) 127),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3703⟩,⟨(R u82 Z901 82),Z1898,Z2710,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z909 82),(R u34 Z1906 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z332,Z3962,Z332,Z332⟩,(R u82 Z1120 82),Z2096,(R u62 Z2972 62)⟩,⟨⟨Z545,Z4051,Z545,Z545⟩,(R (R Z1364 u31 31) u59 59),Z2307,Z3491⟩,⟨Z720,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2512,Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3902,(R u65 Z118 65),(R u65 Z118 65)⟩,Z963,(R u98 Z1949 98),(R u62 Z2768 62)⟩,⟨⟨Z404,(R Z3982 u23 23),Z404,Z404⟩,Z1214,(R u34 Z2134 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z612,Z4091,Z612,Z612⟩,Z1398,Z2342,Z3559⟩,⟨(R u95 Z756 95),(R u39 Z1751 39),Z2597,Z3760⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3922 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R u39 Z2017 39),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1259,Z2211,Z3317⟩,⟨⟨Z631,Z4126,Z631,Z631⟩,Z1440,(R Z2379 u126 126),Z3616⟩,⟨(R u32 Z791 32),Z1799,Z2647,Z3801⟩⟩,⟨⟨⟨Z287,Z3942,Z287,Z287⟩,Z1069,(R Z2059 u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z519,(R Z4029 u23 23),Z519,Z519⟩,(R u82 Z1316 82),Z2239,Z3424⟩,⟨⟨Z654,Z4145,Z654,Z654⟩,Z1490,Z2450,Z3668⟩,⟨(R Z826 u96 96),Z1852,Z2690,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),Z2745⟩,⟨⟨(R Z351 u103 103),Z3967,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u95 Z1160 95),Z2106,Z2994⟩,⟨⟨Z554,Z4057,Z554,Z554⟩,Z1369,(R (R Z2325 u111 111) u125 125),Z3498⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),(R Z2538 u97 97),Z3732⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3909,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u39 Z1962 39),Z2789⟩,⟨⟨(R u1 Z417 1),Z3986,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,(R u98 Z2152 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z616 u108 108),Z4099,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1403,(R u62 Z2348 62),Z3574⟩,⟨Z778,Z1756,(R (R Z2619 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3929,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1011 82),Z2026,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,Z1271,(R (R Z2220 u108 108) u123 123),Z3323⟩,⟨⟨Z637,Z4130,Z637,Z637⟩,(R Z1445 u96 96),(R u63 Z2388 63),Z3620⟩,⟨(R u32 Z796 32),(R u34 Z1810 34),Z2655,Z3816⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3947,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1077 18),Z2067,Z2947⟩,⟨⟨Z525,Z4034,Z525,Z525⟩,(R u82 Z1325 82),Z2243,Z3447⟩,⟨⟨Z664,Z4149,Z664,Z664⟩,(R (R Z1549 u96 96) u126 126),(R Z2459 u64 64),Z3683⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1867 39),Z2694,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,Z937,(R u98 Z1932 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z379,Z3973,Z379,Z379⟩,(R u32 Z1196 32),(R Z2114 u97 97),(R Z3012 u126 126)⟩,⟨⟨Z565,Z4061,Z565,Z565⟩,Z1375,Z2329,Z3510⟩,⟨Z735,(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3738⟩⟩,⟨⟨⟨Z172,Z3913,Z172,Z172⟩,(R u18 Z974 18),(R u39 Z1980 39),(R Z2804 u126 126)⟩,⟨⟨(R u1 Z424 1),Z3998,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1235,Z2170,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z620,Z4117,Z620,Z620⟩,(R u32 Z1412 32),Z2357,Z3589⟩,⟨Z782,Z1770,Z2630,Z3787⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3933,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1043,Z2051,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z501,(R Z4018 u23 23),Z501,Z501⟩,Z1282,Z2226,Z3331⟩,⟨⟨Z643,Z4135,Z643,Z643⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u63 (R u39 Z2396 39) 63),Z3637⟩,⟨Z807,Z1824,Z2670,Z3829⟩⟩,⟨⟨⟨Z305,Z3953,Z305,Z305⟩,(R u82 Z1103 82),Z2080,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,(R u82 Z1334 82),Z2281,Z3460⟩,⟨⟨Z670,Z4155,Z670,Z670⟩,(R u127 (R u95 Z1595 95) 127),(R (R Z2483 u108 108) u111 111),Z3690⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,Z2700,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3898,(R u1 Z102 1),(R u1 Z102 1)⟩,Z952,(R u98 Z1942 98),(R u62 Z2755 62)⟩,⟨⟨Z400,Z3977,Z400,Z400⟩,(R u32 Z1202 32),(R u34 Z2122 34),Z3085⟩,⟨⟨Z593,Z4083,Z593,Z593⟩,(R u95 Z1384 95),(R u62 Z2335 62),Z3525⟩,⟨(R Z749 u31 31),(R u98 Z1740 98),(R u98 (R u82 Z2583 82) 98),Z3749⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3918,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z986 18),Z2011,Z2872⟩,⟨⟨(R u65 Z441 65),Z4004,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,(R Z2191 u59 59),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z625,Z4121,Z625,Z625⟩,Z1424,Z2368,Z3596⟩,⟨Z786,Z1792,(R Z2643 u119 119),Z3793⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1058,Z2055,Z2921⟩,⟨⟨Z513,(R Z4025 u23 23),Z513,Z513⟩,Z1288,Z2231,Z3339⟩,⟨⟨Z650,Z4139,Z650,Z650⟩,(R u95 Z1475 95),(R u63 (R u39 Z2402 39) 63),Z3654⟩,⟨Z816,(R u98 Z1837 98),Z2679,Z3833⟩⟩,⟨⟨⟨(R u39 Z318 39),Z3957,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1113 82),Z2089,Z2965⟩,⟨⟨Z539,Z4045,Z539,Z539⟩,Z1344,(R Z2297 u61 61),Z3465⟩,⟨⟨Z702,Z4160,Z702,Z702⟩,(R (R u95 Z1600 95) u96 96),(R (R Z2487 u108 108) u128 128),Z3706⟩,⟨(R u82 Z902 82),(R (R Z1899 u97 97) u103 103),Z2719,Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
