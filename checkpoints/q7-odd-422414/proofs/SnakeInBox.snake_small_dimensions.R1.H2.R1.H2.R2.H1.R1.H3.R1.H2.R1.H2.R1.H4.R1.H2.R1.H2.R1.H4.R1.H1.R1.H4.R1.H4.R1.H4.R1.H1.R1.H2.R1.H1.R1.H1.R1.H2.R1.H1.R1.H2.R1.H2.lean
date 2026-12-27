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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3408255) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876141) (lf 128656552321162) (lf 129758144512202)) (node (node (lf 2080514063) (lf 126454441230366) (lf 2080514063) (lf 2080514063)) (lf 12684992653) (lf 102158438020455122562727954) (lf 1117027414004498644)) (node (node (lf 30238247673863) (lf 126458199326806) (lf 30238247673863) (lf 30238247673863)) (lf 16443220149) (lf 12765570287955625001034) (lf 3211559)) (node (lf 120407194820755) (lf 1532087) (lf 106994141352965631956762658) (lf 3391835))) (node (node (node (lf 11208302727) (lf 126453501706256) (lf 11208302727) (lf 11208302727)) (lf 1035927981128999074) (lf 14027432077) (lf 1067481769849749676)) (node (node (lf 1187857) (lf 1876003) (lf 1187857) (lf 1187857)) (lf 7583703057) (lf 5973385299) (lf 16712007864)) (node (node (lf 100615582834823) (lf 128657893703776) (lf 100615582834823) (lf 100615582834823)) (lf 12416639127) (lf 53332555816989) (lf 3359031)) (node (lf 121508719730837) (lf 1679561) (lf 57731273482279) (lf 3359079))) (node (node (node (lf 900812294652502150) (lf 15369175064) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 6510223437) (lf 1085497268139327664)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 32439284424723) (lf 48934106488855) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 133056342933606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639541) (lf 123709890928797) (lf 3440961)) (node (lf 10671579287) (lf 127008023044231) (lf 66527500755017) (lf 3309933))) (node (node (node (lf 13624500363) (lf 15369207836) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 132506252353737) (lf 134156727763122)) (node (node (lf 29139004497941) (lf 131953878499386) (lf 29139004497941) (lf 29139004497941)) (lf 8929061901273753084066) (lf 66526426882121) (lf 3375389)) (node (lf 50029859659787) (lf 1531963) (lf 1843297) (lf 3408207)) (node (lf 352291) (lf 15638077641) (lf 8855486620552901755048) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (lf 3691323431) (lf 7315497035) (lf 129207784521898)) (node (node (lf 2080497675) (lf 136350046027806) (lf 2080497675) (lf 2080497675)) (lf 3288686631) (lf 133605361361107) (lf 66528306077785)) (node (node (lf 47832446984211) (lf 136353804124246) (lf 47832446984211) (lf 47832446984211)) (lf 31339772796967) (lf 121510733439179) (lf 3309867)) (node (lf 120409073868939) (lf 21475295280) (lf 1089997568963535010) (lf 3318163))) (node (node (node (lf 13355835527) (lf 136349106503696) (lf 13355835527) (lf 13355835527)) (lf 7046766631) (lf 8707854109071898132620) (lf 62129722499121)) (node (node (lf 79724190736521) (lf 15436374118) (lf 79724190736521) (lf 79724190736521)) (lf 7583703081) (lf 7852466261) (lf 25502318700)) (node (node (lf 118209782145171) (lf 15435874405) (lf 118209782145171) (lf 118209782145171)) (lf 100617327796375) (lf 6510321749) (lf 3506487)) (node (lf 8117414157133615939732) (lf 1876173) (lf 1612345848116068390) (lf 3539303))) (node (node (node (lf 1812062219) (lf 133051108442136) (lf 1812062219) (lf 1812062219)) (lf 1400875) (lf 7584096337) (lf 64329148424243)) (node (node (lf 3422773267) (lf 128655075131446) (lf 3422773267) (lf 3422773267)) (lf 92484965266054652776169490) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 828750302635278472) (lf 136355146301546) (lf 828750302635278472) (lf 828750302635278472)) (lf 94300641405253634983526424) (lf 1008927827197264028) (lf 3547567)) (node (lf 88521357631633) (lf 126458200121478) (lf 108807456308923179341512744) (lf 3457393))) (node (node (node (lf 95117487743115) (lf 133051376877596) (lf 95117487743115) (lf 95117487743115)) (lf 3288703019) (lf 1008921229187940496) (lf 8121131123)) (node (node (lf 99516339658901) (lf 14630469699) (lf 99516339658901) (lf 99516339658901)) (lf 3825639475) (lf 66526426865689) (lf 3408159)) (node (lf 85231410240267290920763402) (lf 172627285327898) (lf 1585320401457348688) (lf 3162451)) (node (lf 1400995) (lf 1663051) (lf 59930565173323) (lf 3506553)))) (node (node (node (node (lf 1105927) (lf 10939924496) (lf 1105927) (lf 1105927)) (lf 6912663591) (lf 7315628109) (lf 7315742765)) (node (node (lf 122887) (lf 12483584058) (lf 122887) (lf 122887)) (lf 166029477363726) (lf 133605092909203) (lf 1693419988130267192)) (node (node (lf 47832446984199) (lf 126458467762266) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501828646) (lf 990912328639266970) (lf 3457327)) (node (lf 1279072873654468620) (lf 21475295280) (lf 860261) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 10939990040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046766601) (lf 6376005647) (lf 1657386792527724592)) (node (node (lf 114908697043081) (lf 16241279011) (lf 114908697043081) (lf 114908697043081)) (lf 97318323159184) (lf 14832804051) (lf 3129438)) (node (node (lf 6715326495144419672198) (lf 16107044965) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825655861) (lf 6510321693) (lf 3391803)) (node (lf 17044242358287) (lf 5839069255) (lf 127558852821158) (lf 3342697))) (node (node (node (lf 5033385995) (lf 10940022812) (lf 5033385995) (lf 5033385995)) (lf 3959775243) (lf 53331750395921) (lf 1666395641519685682)) (node (node (lf 14161191059) (lf 12482797626) (lf 14161191059) (lf 14161191059)) (lf 133602945179827) (lf 14430126230) (lf 3375377)) (node (lf 17044376608779) (lf 136901614297257) (lf 6510338135) (lf 3260741)) (node (lf 123705863954577) (lf 7047028807) (lf 132506789404873) (lf 3359091))) (node (node (node (lf 112711552966797) (lf 100066161770526) (lf 112711552966797) (lf 112711552966797)) (lf 7315234829) (lf 63227757764691) (lf 7852679221)) (node (node (lf 954862087250813074) (lf 15704342595) (lf 954862087250813074) (lf 954862087250813074)) (lf 11363716797751741530132) (lf 66526426767385) (lf 3522847)) (node (lf 87421711769739) (lf 12550824091) (lf 123709823778976) (lf 3359063)) (node (lf 10773348927599370633250) (lf 7181262859) (lf 1630362445917470794) (lf 3375485)))) (node (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (lf 127005875314855) (lf 15906480331) (lf 132507057873101)) (node (node (lf 79174434898054) (lf 14630469667) (lf 79174434898054) (lf 79174434898054)) (lf 401453) (lf 1089988771796639890) (lf 16712106216)) (node (node (lf 118207768879251) (lf 136354072559706) (lf 118207768879251) (lf 118207768879251)) (lf 12416639155) (lf 1810525) (lf 3277107)) (node (lf 103914654638221) (lf 811075) (lf 1908965) (lf 3162467))) (node (node (node (lf 84122371432583) (lf 117657945423896) (lf 84122371432583) (lf 84122371432583)) (lf 11342766217) (lf 1504253957957566478) (lf 132506990739664)) (node (node (lf 7674638256168252850316) (lf 102266795671606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 14832803989) (lf 3227907)) (node (node (lf 84122774184073) (lf 16643981413) (lf 84122774184073) (lf 84122774184073)) (lf 8120639543) (lf 123709890977997) (lf 3522875)) (node (lf 10551960965571011592206) (lf 6912794631) (lf 127008761233574) (lf 3457387))) (node (node (node (lf 11476787339) (lf 117658213859356) (lf 11476787339) (lf 11476787339)) (lf 90068884532266470469812234) (lf 62127843385361) (lf 134706483585203)) (node (node (lf 12013756563) (lf 12483076154) (lf 12013756563) (lf 12013756563)) (lf 133603213631667) (lf 66526426882133) (lf 3162395)) (node (lf 50031738724379) (lf 833265998702641304) (lf 6376087583) (lf 3244363)) (node (lf 123705863905425) (lf 5973286921) (lf 136905372803273) (lf 3539315))) (node (node (node (lf 1171471) (lf 119857371365406) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 63227757748243) (lf 136905641320661)) (node (node (lf 30238247673875) (lf 119861129461846) (lf 30238247673875) (lf 30238247673875)) (lf 16443154611) (lf 52233044189267) (lf 3260709)) (node (lf 102814874558603) (lf 103916399599773) (lf 123709823778976) (lf 3178841)) (node (lf 1417385) (lf 129206375243915) (lf 130307900334283) (lf 3506557))))) (node (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (lf 1876149) (lf 1679437) (lf 129758144512170)) (node (node (lf 2080514063) (lf 128653464518686) (lf 2080514063) (lf 2080514063)) (lf 15906349229) (lf 120410953392339) (lf 1103514964915290292)) (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 16443154581) (lf 12765570287955625000986) (lf 3309863)) (node (lf 102815008776331) (lf 1532063) (lf 106994141370980030466244642) (lf 3473755))) (node (node (node (lf 13355786375) (lf 128652524994576) (lf 13355786375) (lf 13355786375)) (lf 1035920284480454790) (lf 15906611405) (lf 1080994217999302828)) (node (node (lf 10035389090457605750796) (lf 1335397) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3288702993) (lf 6241820755) (lf 136905574121656)) (node (node (lf 118207768879239) (lf 131956428636256) (lf 118207768879239) (lf 118207768879239)) (lf 101717107859607) (lf 6241869909) (lf 3408183)) (node (lf 121508719730829) (lf 1745097) (lf 56631493189671) (lf 3424615))) (node (node (node (lf 1138699) (lf 126454038577176) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 7583965261) (lf 1990771)) (node (node (lf 1812127763) (lf 12214640694) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 12617996333166656897094) (lf 3449251)) (node (node (lf 720660063086346376) (lf 136354877866086) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825541145) (lf 123709890863261) (lf 3473729)) (node (lf 10671546511) (lf 126458200129735) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 7453250302387237781643) (lf 126454307012636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 837764100167843978) (lf 123709085524113) (lf 1099011914909499570)) (node (node (lf 46732801187861) (lf 133053390143546) (lf 46732801187861) (lf 46732801187861)) (lf 8929061900174174208146) (lf 66526426882073) (lf 3391773)) (node (lf 50031738740763) (lf 32439015923739) (lf 53332555800657) (lf 3457359)) (node (lf 417827) (lf 14027399305) (lf 9150634525732254580904) (lf 3375481)))) (node (node (node (node (lf 1335435) (lf 83572547584016) (lf 1335435) (lf 1335435)) (lf 6912548903) (lf 6241787981) (lf 1941613)) (node (node (lf 122891) (lf 12214255651) (lf 122891) (lf 122891)) (lf 3288686607) (lf 120410819158163) (lf 66528305946681)) (node (node (lf 30238650327047) (lf 123159932829786) (lf 30238650327047) (lf 30238650327047)) (lf 31339772796951) (lf 121510733373595) (lf 3359023)) (node (lf 6862900449933387776138) (lf 21475295280) (lf 1089999767986790562) (lf 3375457))) (node (node (node (lf 11208417415) (lf 85772107743256) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 5436432455) (lf 62129454063665)) (node (node (lf 97316511015053) (lf 15704342563) (lf 97316511015053) (lf 97316511015053)) (lf 7583703057) (lf 5973385237) (lf 25502318684)) (node (node (lf 118208171532423) (lf 15436914790) (lf 118208171532423) (lf 118208171532423)) (lf 12282290327) (lf 53332555767837) (lf 3522871)) (node (lf 8117414157133615939724) (lf 1876181) (lf 1612345298024710182) (lf 3178857))) (node (node (node (lf 2885804043) (lf 136349643374616) (lf 2885804043) (lf 2885804043)) (lf 3959791659) (lf 6510223377) (lf 63228563054643)) (node (node (lf 5570256915) (lf 131953610063926) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 118211661586583) (lf 3383707)) (node (node (lf 828750302635262088) (lf 133057014022256) (lf 828750302635262088) (lf 828750302635262088)) (lf 101717107974297) (lf 995415378645057692) (lf 3178821)) (node (lf 123705863954589) (lf 1646665) (lf 108807751456828358694338600) (lf 3482023))) (node (node (node (lf 112711552835723) (lf 136349911810076) (lf 112711552835723) (lf 112711552835723)) (lf 7315234859) (lf 1080978823225868432) (lf 66528306159701)) (node (node (lf 117108525703317) (lf 15033172035) (lf 117108525703317) (lf 117108525703317)) (lf 7852171315) (lf 66526963769417) (lf 3440927)) (node (lf 85232590831888008332066826) (lf 1414162721943142426) (lf 1585320401457315920) (lf 3277139)) (node (lf 1466531) (lf 6107537483) (lf 59930565173291) (lf 3539321)))) (node (node (node (node (lf 4764803079) (lf 100065222246416) (lf 4764803079) (lf 4764803079)) (lf 6912532487) (lf 7315496973) (lf 7584194637)) (node (node (lf 253967) (lf 1335363) (lf 253967) (lf 253967)) (lf 166029477330958) (lf 133605361344659) (lf 1693419988130136120)) (node (node (lf 84023517546404981246148614) (lf 128657491050586) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1396146674501828630) (lf 120960977617050) (lf 3506479)) (node (lf 1279072873654419468) (lf 581699) (lf 893029) (lf 3490145))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582280) (lf 5033746447) (lf 1657386792259289136)) (node (node (lf 6493974569610265067656) (lf 16241680498) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 131953275011240) (lf 16443416787) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 16108003440) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136309) (lf 6241820701) (lf 3440955)) (node (lf 1288081172555055126) (lf 6912811079) (lf 1044962122311188646) (lf 3359083))) (node (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (lf 7181131819) (lf 62127843418129) (lf 1666395090623021106)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (lf 102816485367955) (lf 14430027926) (lf 3457297)) (node (lf 32437673631771) (lf 136901614297241) (lf 794719) (lf 3293509)) (node (lf 88521223381137) (lf 5973352521) (lf 132506789404841) (lf 3391859))) (node (node (node (lf 918828891648401546) (lf 102265185058846) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686315) (lf 63228026200147) (lf 8121131093)) (node (node (lf 954862087519248530) (lf 16107044931) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622771) (lf 103972048106303450790821912) (lf 3178789)) (node (lf 120407194837147) (lf 12550758555) (lf 15101296800) (lf 3424599)) (node (lf 1384611) (lf 99740291233316286277107722) (lf 1630362445917470762) (lf 3391869)))) (node (node (node (node (lf 2617434119) (lf 119856431841296) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 13758980237) (lf 132507057873069)) (node (node (lf 86871083442314) (lf 14631067738) (lf 86871083442314) (lf 86871083442314)) (lf 401449) (lf 1089990970819895442) (lf 136905574121656)) (node (node (lf 87421443301511) (lf 15033213024) (lf 87421443301511) (lf 87421443301511)) (lf 101717107957927) (lf 53332555817045) (lf 3309875)) (node (lf 121506840682637) (lf 630857) (lf 1941733) (lf 3260771))) (node (node (node (lf 92919001391241) (lf 119856968712216) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 1504253957957533710) (lf 132506990739632)) (node (node (lf 7674638256168252850312) (lf 12214362166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439284441139) (lf 1098999269653364884) (lf 3260675)) (node (node (lf 101715094462613) (lf 16644874360) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136297) (lf 123709890977949) (lf 3350935)) (node (lf 88521357615255) (lf 127008023060679) (lf 1908841) (lf 3506539))) (node (node (node (lf 13624270987) (lf 119857237147676) (lf 13624270987) (lf 13624270987)) (lf 102815948431499) (lf 132506252353741) (lf 133605898215603)) (node (node (lf 14161240211) (lf 15369453626) (lf 14161240211) (lf 14161240211)) (lf 133602945163411) (lf 53332287348809) (lf 3244315)) (node (lf 32437673615379) (lf 1116994424628740264) (lf 778327) (lf 3293515)) (node (lf 725166411895472272) (lf 14027399367) (lf 136905372803241) (lf 3277173))) (node (node (node (lf 1140973579) (lf 123155906297886) (lf 1140973579) (lf 1140973579)) (lf 12685025453) (lf 63228026183699) (lf 136905641320629)) (node (node (lf 17044108140551) (lf 123159664394326) (lf 17044108140551) (lf 17044108140551)) (lf 12685090997) (lf 51133398278219) (lf 3309861)) (node (lf 120407060603019) (lf 103916332548268) (lf 1859683) (lf 3211609)) (node (lf 1482921) (lf 129207314768011) (lf 130307900334251) (lf 3539325))))) (node (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 1026919682631073954) (lf 5436448843) (lf 129758144315562)) (node (node (lf 139279) (lf 131951999451166) (lf 139279) (lf 139279)) (lf 15906218125) (lf 133605092925651) (lf 1117027413064843444)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (lf 9002857885867424759956) (lf 12765570287955624935450) (lf 3424553)) (node (lf 120407194820747) (lf 1499295) (lf 133606435250403) (lf 3490139))) (node (node (node (lf 10134610055) (lf 131951059927056) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 14832738445) (lf 1974385)) (node (node (lf 10035389090457605750792) (lf 1876131) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7583703085) (lf 7852433491) (lf 7852630109)) (node (node (lf 118209782161559) (lf 133055940280416) (lf 118209782161559) (lf 118209782161559)) (lf 12282388647) (lf 6241869901) (lf 3424567)) (node (lf 6936696433977169445004) (lf 1876169) (lf 1612345848116297798) (lf 3457383))) (node (node (node (lf 1006739467) (lf 128653061865496) (lf 1006739467) (lf 1006739467)) (lf 15637749897) (lf 6510223433) (lf 64329148555347)) (node (node (lf 3422740499) (lf 15369420854) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 12617996333166656897046) (lf 3482023)) (node (node (lf 828750302635278484) (lf 131957099724906) (lf 828750302635278484) (lf 828750302635278484)) (lf 8120639529) (lf 1008927827197329612) (lf 3506497)) (node (lf 720663361889681550) (lf 117661167575174) (lf 66528037642313) (lf 3375473))) (node (node (node (lf 9887797121270329483274) (lf 128653330300956) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1053936882281627786) (lf 132505178546321) (lf 133605831098546)) (node (node (lf 10182981059645284720658) (lf 136351925076026) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8929061901273685835922) (lf 66526963769429) (lf 3490077)) (node (lf 50031738707987) (lf 172627285393450) (lf 12986944728738600517712) (lf 3490127)) (node (lf 811043) (lf 15638012041) (lf 9150666052578913616040) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 85771570872336) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 7315529805) (lf 7584194667)) (node (node (lf 2080497671) (lf 12215148598) (lf 2080497671) (lf 2080497671)) (lf 3288653839) (lf 133605361377491) (lf 66527500640313)) (node (node (lf 47830836371463) (lf 14630559834) (lf 47830836371463) (lf 47830836371463)) (lf 31339772698647) (lf 120410684874907) (lf 3408175)) (node (lf 1286173) (lf 2621496) (lf 1876069) (lf 3408225))) (node (node (node (lf 13355901063) (lf 86871619387416) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 5436432399) (lf 1657386792527921232)) (node (node (lf 88520417992841) (lf 16107044899) (lf 88520417992841) (lf 88520417992841)) (lf 132503030833297) (lf 7852499029) (lf 25502253148)) (node (node (lf 118209782210711) (lf 15704342629) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 6510321741) (lf 3211577)) (node (lf 8117414155484147122316) (lf 125358554317000) (lf 128108608643271) (lf 3211625))) (node (node (node (lf 5033287691) (lf 86871887822876) (lf 5033287691) (lf 5033287691)) (lf 7181017131) (lf 7583965201) (lf 1666395641519816786)) (node (node (lf 5570453523) (lf 133053121708086) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 14430126278) (lf 3326217)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 1008927826794610844) (lf 3195205)) (node (lf 88521357598865) (lf 5436416071) (lf 108807751488355205353373736) (lf 3506545))) (node (node (node (lf 95118293082253) (lf 10603487262) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 1728595) (lf 66528306159669)) (node (node (lf 117110136316053) (lf 1876035) (lf 117110136316053) (lf 117110136316053)) (lf 3825639445) (lf 53332287234073) (lf 3473695)) (node (lf 85232590957988797898440714) (lf 12685107379) (lf 123709890896033) (lf 3293523)) (node (lf 1859747) (lf 7181393995) (lf 59930564976683) (lf 3187075)))) (node (node (node (node (lf 1543626759) (lf 102264245534736) (lf 1543626759) (lf 1543626759)) (lf 56628540137479) (lf 14027432139) (lf 7584194605)) (node (node (lf 87420906365067) (lf 14362001443) (lf 87420906365067) (lf 87420906365067)) (lf 166029074677774) (lf 1089990970954121427) (lf 1693419987324829752)) (node (node (lf 87421443301523) (lf 131956025983066) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501730326) (lf 120960977551514) (lf 3522863)) (node (lf 121506840682651) (lf 614467) (lf 958565) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (lf 11879653543) (lf 6375923727) (lf 132507057856721)) (node (node (lf 7674566190327676371080) (lf 16643981347) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 131953275011216) (lf 14295916693) (lf 3187075)) (node (node (lf 1253401) (lf 16241279077) (lf 1253401) (lf 1253401)) (lf 3825655849) (lf 6241755165) (lf 3473723)) (node (lf 1288081172555055118) (lf 6912925767) (lf 1044962122311188646) (lf 3391851))) (node (node (node (lf 11476770955) (lf 102265050841116) (lf 11476770955) (lf 11476770955)) (lf 7181000715) (lf 62128917192777) (lf 134706483716307)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (lf 133603213615283) (lf 118211594469526) (lf 3277077)) (node (lf 50029859676187) (lf 136901614280857) (lf 6510338079) (lf 3342661)) (node (lf 123705863938201) (lf 7047094345) (lf 136904835915977) (lf 3424627))) (node (node (node (lf 918828892453707914) (lf 10603749406) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992683) (lf 63228026216531) (lf 8121131061)) (node (node (lf 1237015) (lf 16241279043) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 103972048137830297449857048) (lf 3195173)) (node (lf 102814874558611) (lf 846779546229620890) (lf 123709823778976) (lf 3490135)) (node (lf 1417379) (lf 129207314784459) (lf 1630362445917274154) (lf 3416479)))) (node (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 127005875298439) (lf 14832771277) (lf 130307900154029)) (node (node (lf 86871083442310) (lf 15033172003) (lf 86871083442310) (lf 86871083442310)) (lf 401425) (lf 1089990970954113170) (lf 16712106168)) (node (node (lf 100615985504407) (lf 15369764960) (lf 100615985504407) (lf 100615985504407)) (lf 101717107957911) (lf 53332555817037) (lf 3326259)) (node (lf 121508719763613) (lf 827477) (lf 2007269) (lf 3309923))) (node (node (node (lf 110511187435657) (lf 123155503644696) (lf 110511187435657) (lf 110511187435657)) (lf 12416589993) (lf 1504253957554880526) (lf 132506990543024)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225610018867) (lf 1761367) (lf 3293443)) (node (node (lf 101715631349911) (lf 128658296356966) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136281) (lf 121510733455517) (lf 3375425)) (node (lf 10805829787) (lf 118210990497927) (lf 66528037642343) (lf 3539307))) (node (node (node (lf 11476885643) (lf 123155772080156) (lf 11476885643) (lf 11476885643)) (lf 129205167038635) (lf 123709085556881) (lf 134156727894226)) (node (node (lf 14161436819) (lf 126456320278586) (lf 14161436819) (lf 14161436819)) (lf 133603213598867) (lf 66526963769431) (lf 3293467)) (node (lf 50029859659795) (lf 1116994424628740248) (lf 6376054815) (lf 3342667)) (node (lf 1335331) (lf 15638012103) (lf 132506789159081) (lf 3309941))) (node (node (node (lf 17043571204103) (lf 10604027934) (lf 17043571204103) (lf 17043571204103)) (lf 11879686285) (lf 102157552558725185994768402) (lf 134706483601589)) (node (node (lf 30238650343447) (lf 14362124374) (lf 30238650343447) (lf 30238650343447)) (lf 12416622741) (lf 51133398278171) (lf 3326245)) (node (lf 120409073885339) (lf 103916332548252) (lf 63229100089443) (lf 3293529)) (node (lf 1876137) (lf 128657491853515) (lf 130307900137643) (lf 3359103))))) (node (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 6241755211) (lf 1062978719843958954)) (node (node (lf 2080497675) (lf 133051511095326) (lf 2080497675) (lf 2080497675)) (lf 8707709976289488486540) (lf 118211795902611) (lf 2039929)) (node (node (lf 47830836371475) (lf 133055269191766) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 12765570287405265141786) (lf 3162411)) (node (lf 120409073868947) (lf 12483739806) (lf 1053968771944571042) (lf 3539291))) (node (node (node (lf 11208351879) (lf 133050571571216) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 15906480269) (lf 62129722695729)) (node (node (lf 10035389090457605734408) (lf 15435874339) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3288670225) (lf 6241853525) (lf 208914994790492)) (node (node (lf 118208171532435) (lf 136354475212896) (lf 118208171532435) (lf 118208171532435)) (lf 12282388631) (lf 6241869853) (lf 3473719)) (node (lf 8117288054694580748428) (lf 1745101) (lf 1612345848116297766) (lf 3506535))) (node (node (node (lf 1812045835) (lf 131951596797976) (lf 1812045835) (lf 1812045835)) (lf 8560118009301034123400) (lf 7583965257) (lf 64329148555315)) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 63225878437907) (lf 12617996333166656798742) (lf 3514795)) (node (node (lf 828746454143238280) (lf 133056611369066) (lf 828746454143238280) (lf 828746454143238280)) (lf 8120639513) (lf 1008927827197329564) (lf 3522881)) (node (lf 88521357631641) (lf 126457260597382) (lf 66528037642281) (lf 3408241))) (node (node (node (lf 86321394720907) (lf 131951865233436) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 132506252353681) (lf 2007157)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 53332287332377) (lf 3359007)) (node (lf 50031738707979) (lf 172627285393434) (lf 1585320401457348696) (lf 3539279)) (node (lf 1368227) (lf 1044949476249747592) (lf 1925227) (lf 3449251)))) (node (node (node (node (lf 89070240874630) (lf 86871082516496) (lf 89070240874630) (lf 89070240874630)) (lf 3691307015) (lf 5436448781) (lf 7315742797)) (node (node (lf 2080497671) (lf 12482723875) (lf 2080497671) (lf 2080497671)) (lf 166029477363750) (lf 120410953375891) (lf 1693419988130267224)) (node (node (lf 47832447049751) (lf 15369715802) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 120960977617098) (lf 3440943)) (node (lf 1279072873654468628) (lf 2621488) (lf 827491) (lf 3440993))) (node (node (node (lf 13356032135) (lf 10200834072) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 5436399631) (lf 1657386792527921200)) (node (node (lf 97316511015049) (lf 16107462768) (lf 97316511015049) (lf 97316511015049)) (lf 132503030800529) (lf 7852433429) (lf 208914994790492)) (node (node (lf 118209782145159) (lf 15705350250) (lf 118209782145159) (lf 118209782145159)) (lf 1515577) (lf 53332555702301) (lf 3359035)) (node (lf 1302559) (lf 1630279) (lf 127558852821190) (lf 3309929))) (node (node (node (lf 2885902347) (lf 10469269532) (lf 2885902347) (lf 2885902347)) (lf 58827831877675) (lf 62128917192781) (lf 1666395641519816754)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (lf 100617462112403) (lf 118211594469526) (lf 3178765)) (node (node (lf 17044376608787) (lf 136355683172466) (lf 17044376608787) (lf 17044376608787)) (lf 101717107875993) (lf 6510338139) (lf 3227973)) (node (lf 123705863954585) (lf 5973286983) (lf 136905372803303) (lf 3539313))) (node (node (node (lf 112710479126669) (lf 10940039198) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 50033618231379) (lf 7852679253)) (node (node (lf 954848893111279762) (lf 15435874371) (lf 954848893111279762) (lf 954848893111279762)) (lf 7852204085) (lf 66526963769369) (lf 3490079)) (node (lf 87421711769747) (lf 12550824107) (lf 15101296848) (lf 3342675)) (node (lf 434217) (lf 6107521035) (lf 58830516477995) (lf 3219847)))) (node (node (node (node (lf 2617368583) (lf 9664225296) (lf 2617368583) (lf 2617368583)) (lf 88859811120682653817520134) (lf 14832738507) (lf 110016382146554406048989228)) (node (node (lf 87420906365063) (lf 14362632278) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 981902380739747986) (lf 136905641238713)) (node (node (lf 100615582834835) (lf 133055537627226) (lf 100615582834835) (lf 100615582834835)) (lf 1396146124410372118) (lf 120410617757850) (lf 3162419)) (node (lf 86322065875085) (lf 680003) (lf 1876195) (lf 3539297))) (node (node (node (lf 9740205152083657170950) (lf 10201096216) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416524455) (lf 1504253957957566534) (lf 132506789224625)) (node (node (lf 7674638247921714299016) (lf 16644333688) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 131953274978448) (lf 16443482325) (lf 3195139)) (node (node (lf 48929945346057) (lf 16242221170) (lf 48929945346057) (lf 48929945346057)) (lf 3825655833) (lf 123709890978005) (lf 3506491)) (node (lf 1288081172555022350) (lf 5839052807) (lf 127558852591782) (lf 3441003))) (node (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (lf 58827831861259) (lf 53331750363153) (lf 134706483716275)) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (lf 133602810945683) (lf 53332287348821) (lf 3211543)) (node (lf 32437539397643) (lf 136901614182553) (lf 778331) (lf 3162443)) (node (lf 123705863938193) (lf 7047159881) (lf 136904835915945) (lf 3473779))) (node (node (node (lf 918828892453732493) (lf 117658348077086) (lf 918828892453732493) (lf 918828892453732493)) (lf 11611234445) (lf 50033618214931) (lf 112434528969722038816768052)) (node (node (lf 17044108140563) (lf 16643981379) (lf 17044108140563) (lf 17044108140563)) (lf 12148170901) (lf 1794139) (lf 3227941)) (node (lf 120407060603027) (lf 103916399665309) (lf 15101198496) (lf 3539287)) (node (lf 1482915) (lf 120410282221707) (lf 1630361895557480490) (lf 3441021)))) (node (node (node (node (lf 10134560903) (lf 15369109520) (lf 10134560903) (lf 10134560903)) (lf 819747502366670982) (lf 15906513101) (lf 132507057627309)) (node (node (lf 86871016292486) (lf 15033720928) (lf 86871016292486) (lf 86871016292486)) (lf 925745) (lf 1744981) (lf 136905574121656)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 12416639143) (lf 6510321755) (lf 3391797)) (node (lf 121506572181645) (lf 11953940565911115726914) (lf 1892455) (lf 3342691))) (node (node (node (lf 110512261177481) (lf 10201374744) (lf 110512261177481) (lf 110512261177481)) (lf 15637815465) (lf 1712209) (lf 132506722107568)) (node (node (lf 1204243) (lf 119858981978166) (lf 1204243) (lf 1204243)) (lf 63225878454323) (lf 48934106587159) (lf 3326211)) (node (node (lf 101715094462601) (lf 131956831289446) (lf 101715094462601) (lf 101715094462601)) (lf 3825639449) (lf 121510733389981) (lf 3408193)) (node (lf 10805829783) (lf 127007083520135) (lf 62129454243913) (lf 3244397))) (node (node (node (lf 13624369291) (lf 10469810204) (lf 13624369291) (lf 13624369291)) (lf 129204227498123) (lf 132505178579089) (lf 134156727894194)) (node (node (lf 7748434236364146507923) (lf 128655343566906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 53332287348761) (lf 3326235)) (node (lf 32437673615371) (lf 1116994424628641944) (lf 778271) (lf 3359055)) (node (lf 319523) (lf 13490512009) (lf 136904835670185) (lf 3342709))) (node (node (node (lf 1140973575) (lf 15369224222) (lf 1140973575) (lf 1140973575)) (lf 15906250925) (lf 102158438002440724053245970) (lf 136905641074869)) (node (node (lf 47830836387863) (lf 15369683030) (lf 47830836387863) (lf 47830836387863)) (lf 16443187381) (lf 51133398212635) (lf 3162407)) (node (lf 102815008776339) (lf 103916332482716) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 1482925) (lf 119860459298954) (lf 129207851638955) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10da4a8c48d0999 0x16924a9c4490aa6 0x169a4aac3930732 0x1e824abc1df03ca) (w 0x256639e87a18ffe 0x1cf4373c7ff0dcd 0x1c3a4aec1b312b7 0xa3c3d1895f8fce)) (q (w 0x250c46782110b56 0x16f4277884292c3 0x25963ff873c92c7 0x253449184ef108d) (w 0x25a60b181b292cf 0xe443a3c6c90e8d 0x1e8c3f386ea92d7 0xe44363874492db))) (q (q (w 0x1f9c3f2496f8dde 0x1a444b9c74112e3 0xe424bbc39112eb 0x58c46b49798556) (w 0x25f62c285ae92f7 0x1e3a4bfc7ff0e15 0x15ac3f2c7e50fce 0x15542b549818d26)) (q (w 0x26162de868e9307 0x6dc4c3c6e70f15 0x1b2c3fe86b09313 0x26363ff87fc9317) (w 0x15ac4c7c6b10f16 0x1cbe3ff872e9323 0x16ac4c9c6c50f49 0x253414f8960932b)))) (q (q (q (w 0x26364c687e292c3 0x259438549978d62 0x266611d85e48e17 0x1bc24cdc7ff0f89) (w 0x844147499d8d92 0x268632a8600933f 0xe424d1c97f0f89 0x148443349a5853e)) (q (w 0x201c35849a7922a 0x1ac436488089353 0x1f2c37646f18de2 0x48c26949ab8e22) (w 0x26be0b181b4935b 0x18ca4d8c2530521 0xb7400749b38d1a 0x1fb438b49b583d6))) (q (q (w 0x7c416586f30e2f 0x26e619c8310936f 0xe2a4ddc2ff0d09 0x26fe14789bd8e16) (w 0xf6c26949c1853e 0x27161ed83c69387 0xb7a4e3c9ab0369 0x1cbc39e49c985e6)) (q (w 0x27361c683651397 0x6da4e7c70f0525 0x1e324e8c38f12b6 0x3a4e9c7f30fea) (w 0x1b2c3f849d5912e 0x27663ca879293af 0xe3c2b489db8e8a 0x1d8e3e5876293bb))))) (q (q (q (q (w 0x11842bb49df900a 0x1d963ca876493c3 0x1b0c39247138e26 0x27964c3856893c7) (w 0x279e3f987f50e7d 0x5ec00749e9871e 0x1ffc3bf49eb82ee 0x27be363873693db)) (q (w 0x1ba4398c7f50e61 0x27be4f7878493e3 0x27ae44889eb11a9 0x5d40bc889b001d) (w 0x1fc244dc9eb02fa 0x227c00749eb93da 0x2246448800e913f 0x1bf41cf86c10ea9))) (q (q (w 0x200e40186b093e7 0x23e24fac9db071d 0x1c424fbc5570ab6 0x1d0c14989f98d8a) (w 0x154c2ad88fa93f7 0x27fe4bf87f093fb 0x28062af855b10ed 0x22961d688a5001d)) (q (w 0x1a4a501c7ff0e41 0x280c39e4a0592e6 0xd9a504c315140f 0x1b1c3944a0b8572) (w 0x283637783150e53 0x1bac3b9c7e70ee5 0x1dc2508c4c7141f 0x284e3f187718ffe)))) (q (q (q (w 0x1f3a50ac9e30dd5 0xc5a50bc6330d92 0x3a394c6ef0e52 0x1f2c402488d911a) (w 0xa4c388c6b10e22 0x286e36487149433 0x287645e83391211 0x230445e84dd119d)) (q (w 0x28863b8878a943f 0x1bba511c7f50fe5 0x277443d46c78d8e 0x289619c89268ddf) (w 0x1fbc37a4a279182 0x812396c1f10e5a 0xe7a44bc8ff112e 0x1b0437e4a298e96))) (q (q (w 0xbb43aa86c183e2 0x35c28942ed873e 0x165c2ce865e8dfb 0x28b64bf878a9457) (w 0x180a517c48f09a1 0x27ec1c74a318b0a 0x28d63ff875e9467 0x1fd43c04a378f16)) (q (w 0x28ee3b186ec9473 0x28f648285cf1201 0x6da4afc95f0e49 0x25943fe4a119422) (w 0x16a251fc6b1071e 0x157c4444a418b7a 0x25be4b781b69487 0xd2649c872d0691)))))) (q (q (q (q (q (w 0x221c396c57d1105 0x291e2be8920948b 0x69a079c2f701e5 0x167432e4a498a7e) (w 0x26ac0db4a4b8b2e 0x271431f4a4d8526 0x294624384d0949f 0x18fa111c1e70445)) (q (w 0x218a529c2350476 0x295646e888102a6 0x6da403c795100d 0x167434d4a578de2) (w 0x1b143e44a598b32 0x2174293890a94b7 0x9d4141860494bb 0x1ece3ff87b294bf))) (q (q (w 0xd72530c25306d1 0xe421aec35f03f6 0x27ec1c8435f853a 0x145a531c29d13f7) (w 0x157c43d4a6588da 0x29a64d1862e94cf 0x1ccc535c7e70fa9 0x29be2ab890a94db)) (q (w 0xd6a538c7ff0fa1 0xac21adc1f903fe 0x8dc1104a73847a 0x29de4f3838c94eb) (w 0x1fc2531c21114c5 0x1fd43914a798f66 0x275c3e84a7b8fa6 0x18824ebc6ab0fa3)))) (q (q (q (w 0x272c1b34a7d8b36 0x257c14a4a7f871a 0x2a0e3f686b29503 0x2a160f880010de6) (w 0x2482543c24d04aa 0x19a44444a898aa6 0x1f4e3fa87d29517 0xa52533c55314cd)) (q (w 0x1c2c1c74a8d84a6 0xa74547c2910e17 0x1ad435980009523 0x1ad651187c68d67) (w 0x1942549c6670d51 0x12c42a64a958cd2 0xcdc19c884a952f 0x2a6e4e583689533))) (q (q (w 0x2392110c1e70441 0x154c4924a9d84a6 0x2a862a988c0953f 0x29ba551c553124d) (w 0xebc2674a6f8aa6 0x1b263648738899f 0x16aa39cc60b0d59 0x165c2c44aa58422)) (q (w 0x1b14393458983da 0x17402f8608954f 0x16402d86089553 0x2ab619c83909557) (w 0x1d0a3afc99b0ebd 0x29fa4cdc7c90d8a 0x154c5124aaf8586 0x2ac61618652944b))))) (q (q (q (q (w 0xc4a559ca690521 0x1ee255ac38d140e 0x2a9c3d247b98f96 0x2ade1618366954f) (w 0x1ed22fac2530be9 0x154c44f47b58fea 0x1f543f387b69573 0x1f5636483648f6f)) (q (w 0x16ca4d1c9a30521 0x154c48f45b3840e 0x1da63f687689577 0xe7c23e8abd8e96) (w 0x1d5e3f68756957f 0x2b0614f829d1049 0x1ab2561c60d0d59 0x16ec34c4ac594f2))) (q (q (w 0x2b262468516958f 0x1e8a565c60d0c61 0x29a414947a38fce 0x2b3629c83ac94d3) (w 0x15ba567c4170a25 0x17ac3174ad18a6e 0x178a569c28f0b4e 0x2b5631c863d047e)) (q (w 0x257e18a895f051d 0x1a0a56bc4b10759 0x2b6634c86a105fe 0xad2566c5371599) (w 0x194215ac2b703f2 0x15ca15bc2c313ae 0x2a9c18a49d7837e 0x16ec3504aa78b52)))) (q (q (q (w 0x1e945694adb865e 0x1b0c36287c50e1e 0x1c8439287270d96 0x84419e85bd062a) (w 0x1b1617983588d87 0x1a6434e82430bc1 0x1b0e15086c28e1f 0x1ab2390c9a30c61)) (q (w 0x94c306829113fe 0x1c5650b87148e4b 0x243a3d2c831001d 0x1fc435648318aae) (w 0x2a0c3a546cb8d96 0x2a123a5c39f0002 0x24624ffc2bb0582 0x12c42b94a178aae))) (q (q (w 0x7cc0074a8389a2 0x2b4e23083ac83e7 0x2b7634c859d15b1 0x22fa56fc3e10759) (w 0x155c41d4ae18aae 0x15dc20e857295c7 0x2b9e2ad88fe95cb 0x20624f9c9f303e1)) (q (w 0x156c4824ae98ab6 0x161e2cb858695d7 0xfe0fe803f0759 0x1522576c9f50acd) (w 0x1f322a3c547074e 0x123426845498f2a 0x2bbe25b865c8f9b 0x1a72578c4890a26))))))) (q (q (q (q (q (q (w 0xe42579c6990486 0x204a503c313140e 0x2b3c28b4af58102 0x157407f81b2959f) (w 0x2be616c866495ef 0x1a4a57dc7f50dd1 0x19a44c6c6b1131a 0x2bfe4c7856695fb)) (q (w 0x1404580ca391001 0x153c28f8b038d62 0xfac1f7874a960b 0xf841ed85b6960f) (w 0x2c2e2c2865c9613 0x144c287805f0801 0xc4c50a81b6961b 0x2816502838c942b))) (q (q (w 0x1dfa310c4230c41 0x17c2587c5010d96 0xf7c0204b118c1a 0x173c31f4b138046) (w 0x131c510856a962b 0x1e0657d87809443 0x1f2c402c8050d61 0x2b4e22d8ad295f7)) (q (w 0x2c5e1f681550a09 0x18fc31c827f0c41 0x2c660a981b28c43 0x2c6e1d6848307fd) (w 0x1e4a58ec6690d55 0xb6432f45498a92 0x16fc22a862c8f27 0x2c7e224863088ab)))) (q (q (q (w 0x1982590c4490ad1 0x2c963338b238572 0x16c2593c4490c59 0x2cae10c8b298ba6) (w 0x2bfa596c4450ad5 0x201c3ba4b2f8a3e 0x1bc44b448078d62 0x2cce40086b09663)) (q (w 0x200259ac53115fd 0x1fce35887f30fea 0x1d541cf48018d4e 0x1ffc3f886a88eab) (w 0x188c10d8b288fff 0x279c3564b29840a 0x1a6259cc38d166f 0x2b1c2d24b3b8c6a))) (q (q (w 0x1dd63ca8774958f 0x1b2e35886cb0ff9 0x1ff259ec2611369 0x199c3fec6b10ffe) (w 0x2cfe0ec85768fff 0xdac5a0c6c91011 0xf1c2664b438d62 0x2d1e3a3838c968b)) (q (w 0x2024395c7490e55 0x13423a4c6b10626 0x1a725a4c4cd005a 0x1d7c3164b4b86a6) (w 0x2d125a6c44912a6 0xd443504b459692 0x2d464cb8984969f 0x2d4e20f84230add))))) (q (q (q (q (w 0x18b43e4cafb0f91 0x2d561da84c295f7 0x16925abc10f0365 0xfa43044b598b7a) (w 0x16c411b86a096b7 0xc6432f4b5d8bae 0x175c10c85b096bf 0x19ec168865e96c3)) (q (w 0x1d3e3a7839e96c7 0x2d962d8802f0789 0x26642dc4b678b5e 0x173c34c49998b5e) (w 0xfd429c850e96d3 0x2db611d85e096d7 0x19825b7c6670d55 0xe7a5b8c67b05a2))) (q (q (w 0x15ec32e47538ea6 0x199417c868496e7 0x265c34a4b758cba 0x1f963f2868e932f) (w 0x16942d582290b99 0x10e451b856896ef 0x2af41cf4b798106 0x1e163ca8784957b)) (q (w 0x1ac25bdc1890a2d 0x25943bf4b419682 0x259608783128eff 0xd9a5bec3471409) (w 0x1841ff4b419682 0x140a5bfc6030c02 0x10da580c6b11602 0x10542b74b81876a)))) (q (q (q (w 0x1a3a5c2c4171707 0x1fc43554b878b76 0x2e2e2e786389713 0x6d24efc9df0d61) (w 0xcdc1c84b8d8106 0x3ce06780f2971f 0xb8a2c3c1ed0b0d 0x79c10f42e383d6)) (q (w 0x1a062ce8680843f 0x162a341c59d0d05 0x7a4131458b83da 0x9960f4826484c7) (w 0xb82172c1eb05c9 0x7ac16f42e183d6 0x26ee2ce89ba85bf 0x1782342c59d0d09))) (q (q (w 0x16642f245e18b32 0x188e2cd86228bcb 0x27222f1c5990bc5 0x79c53a49c983d6) (w 0x17262c885c894eb 0x9621f9c39507e5 0x16442e5425983c2 0x17362c885cc8b97)) (q (w 0xb3233bc5950ced 0x78c16542cd83c6 0xb260f182c88597 0x120230bc5930c2d) (w 0xe5c23e4481872e 0x11fe1cb847e88fb 0x160210bc1df042d 0x7942bf458183ca)))))) (q (q (q (q (q (w 0x160e0f285828aff 0x25a2528c11914a1 0x15544d749698ab2 0x26de0f189b69723) (w 0x2a1a1a4c8b50691 0x15445104a8783c2 0x2c1e1ca8b069443 0x2ca2597c54f165d)) (q (w 0x1af40004b29800e 0x1afe35f80008d7b 0x235bc6b70001 0x1aec00046b98d72) (w 0x1aee37981f08003 0x7c2379c6f503e1 0x1be40f846f58dee 0x7c637d81f08def))) (q (q (w 0xbc2119c7050465 0x1d341cf42f18e3e 0xe7e3a8839e8df3 0x1b8a358c8090d61) (w 0x1fd417846e38fea 0x8ce3f3823285e3 0x1b92369c7cb0da5 0x1fb43cc46e58f2a)) (q (w 0x1b663f686d88df7 0x1c1a37fc7ed0dfd 0x1fbc35b47058fda 0x1bce3f786f28d6f) (w 0x1ae237cc7ef0df1 0x1f8437a46b98fc2 0x1c1e3f0874e8deb 0x238fc7c30f35)))) (q (q (q (w 0x1f0c37b40018f86 0xe7e3e1839e8def 0x1d6a36ec7890db9 0x1e243b6474d8f12) (w 0x1d463c4877c8e9f 0x1d4a35ec7890d79 0x1cec36647538f12 0x1b7e39d86de8d9b)) (q (w 0x1afa38ec73b0e39 0x79c00746bf8e76 0x7de0fb800e83cf 0x3a0f6c1ed001d) (w 0x7a400741dd83ba 0x7ae0f5800e83d3 0x3a0fac1f5001d 0x228c007473b9126))) (q (q (w 0x1db6437800e8eb7 0x3a3bec8a9001d 0x22bc00747899166 0x1e66428800e8f2b) (w 0x3a3cdc8b7001d 0x1c102400f9022 0x2e0058204800f 0x1602006c00d0409)) (q (w 0xe642bf42058732 0x16061cc85828aff 0x15fa102c58f0409 0x163c2c0457f8b1e) (w 0x160e2cb858a8b03 0x2ca22c5c55d16ad 0x13643a947c38b36 0x28e459947cb89c2))))) (q (q (q (q (w 0x13240d8843c8fc3 0x28e43b987630a0e 0x1f9e5998803100a 0x1fb6599873106d1) (w 0x2e023f7c21d05bd 0x183431647f587da 0x1d8651c87609013 0x9fc0fc85e30c7d)) (q (w 0x5641b345e394fa 0xc7618e89c89023 0x2146005800703d5 0x197a437c3ed1605) (w 0x18f2449c49701ba 0x170c4f948a38846 0x262c39e48a98b82 0x22ce3a3838e915f))) (q (q (w 0x131245bc6bd0e35 0xd9a509c6931426 0x1cac1894b0382a6 0x2bbe2588aee9653) (w 0x2d5e32f84b30cc9 0x18e431f827f14f9 0x43408386be9703 0x27ac2824b93836e)) (q (w 0x27ae29381590d5a 0x1d2a5cac67916d1 0x2c5a1dbc3b70762 0x11b45b94b178a4e) (w 0x2e5e52d863096e7 0x15d25cccb37071d 0x22bc1c84b9b83ae 0x2e7e37881b2973b)))) (q (q (q (w 0x16ec1c889730d29 0x25ce31e8639052e 0x19825d0c6bf0edd 0x81c2db4ba388da) (w 0x11343184ba58b76 0x2ea612789f2974f 0x1882365c60d0d95 0xa5c5cc4bab8b9e)) (q (w 0x173c31c863f0c16 0x2eb623685129733 0x12345d7c4150a1d 0x13525d8c5390ade) (w 0x12245864bb38782 0x2ede51186aa976b 0x2ee603f83b90875 0x1aaa23dc47b160d))) (q (q (w 0x19a428c8bbb8fe6 0x284e0818a12977b 0x2efe30683ed161d 0x10f25e0c8af0719) (w 0x256c1c64bc38ec6 0x2f1e32486aa978b 0x1aaa5e4c60b0c01 0x19a42938bcb93d2)) (q (w 0x2f3e13c8622979b 0x3d42694bd18c12 0x284e19e8a1297a7 0x28125eac7530f5d) (w 0x1d4c3e04bd78cd2 0x1eb42e447c18c2e 0x184c4f94bd98de6 0x1b244084bdb8c2a)))))))) (q (q (q (q (q (q (q (w 0x2f7e0a6851497bb 0x18ca5f0c46d09a1 0x2f961c88be39336 0x140a5f1cbe3071d) (w 0x2f325f3c1550a4e 0x11b42664bcd852e 0x2fae2808be9875e 0x2fb651a89ed12a6)) (q (w 0x11fa5f5cbeb086d 0x8bc2e44bef957a 0x2fce08f84d097e3 0x2eea5fac46d0a01) (w 0x18343534bf78cd2 0x133406b849a97f3 0x288c58e4bfb89a6 0x185e3df861697fb))) (q (q (w 0xeec3dfc5d10b5d 0x3006236850297ff 0x134a601c3bb0b5d 0xeec2694c05824a) (w 0x30262c28bfe980f 0x302e1ee83db0c71 0x303631e83e10c75 0xe3a607c11f09a5)) (q (w 0x8742dc4c11852e 0xa5c1c84c138782 0x305e1e089ac982b 0x2dd260cca230d59) (w 0x16143004c1b8b0a 0x102c2038436983b 0x13400a86be983f 0x16ba610c43b086e)))) (q (q (q (w 0x31c2404c23875e 0x1452612c4c3098e 0x30a60bd8c2787f6 0x1a4e3478bf10d25) (w 0x11f25f8c30b0591 0x30ae327864d019a 0x30b630c83f50c01 0x10ec21b804d07e5)) (q (w 0x30c620d80b4985f 0x134a5d9c12f1765 0x101c2f84c33875e 0x1ec35f4c358822) (w 0x30de36087b080f7 0x159a61cc3bb0999 0x1e5a61dc6ab13a6 0x2af46154b47968e))) (q (q (w 0x2fe63348bf8957b 0x309a61ec17b1591 0x1743044c3f8312 0x310e1fd8c418a2a) (w 0x31162dc83dd0b61 0x2dfa623c3010d09 0x31262c28c1d082e 0x134a625c3c109a5)) (q (w 0xef41d64c4d877a 0x27964f281b2989f 0x1262628c73d0721 0x15ba629c51501b6) (w 0x2b4c2ba4c5595a6 0x316628c86aa98af 0x316e15483450715 0x1aac33a867317b6))))) (q (q (q (q (w 0x1d1c5118c5d8d5a 0x2fd262fc6b11666 0x2424b4bf587d2 0x14642b94c6187fe) (w 0x319623684c298c7 0x18b2633c68b0d55 0x31ae2218c698c26 0x31b61d183db17f5)) (q (w 0x31be1d085d11701 0x1942638c0f517c1 0xfa428a4c7388da 0x36c200851498eb) (w 0x31de58684990012 0x31e622682ab0c65 0x1a7463dc32f0719 0x31fe355866718fb))) (q (q (w 0xeb2640c24906c9 0x2f3a641c53f0a7a 0x2f3e30086090846 0xcbc642c6670d35) (w 0x1d1c511838d0d56 0x10fc2b487970f1a 0x4ac625478d9732 0x1e362e7878c990f)) (q (w 0x28a24c7c98f0ad1 0x172a644cc2f0eae 0xbc10f4c8b97aa 0x31f2646c5b10b5e) (w 0x1aac33386b10e8e 0x32465ae8c8c991f 0x3232649c32f0d39 0x16c45ae86a1063e)))) (q (q (q (w 0x11e408384c8863f 0x325e33786aa992b 0x98a64cc5d90759 0x1804304861d00ba) (w 0x300e2ea8c029937 0x159264ec12f1895 0x2b6264fc52909ae 0x173c5b48ca1896e)) (q (w 0xe8c2ec8ad89947 0x329e56b8b44994b 0x143a654c6190c71 0x5dc2894c5398a6) (w 0x32b62e7831e9957 0x32be1d183e115b1 0x1d72658c6290d59 0x30bc044808f0d7e))) (q (q (w 0x32ce1da8c950876 0x32d64018a6b0c99 0x2f2265bc46d17e5 0xd3434e4bc987d2) (w 0x32ee01d81489973 0x1a0a65ec2730561 0x32fe38785e103f6 0x2d52239c47308f5)) (q (w 0x2b4c654447b88ea 0x11ee403847a96ab 0x1aaa403c67b1971 0x124c3324ca994ee) (w 0x33062c2831e9973 0x6ca661c2ad0c81 0x10642874cc581fa 0x10741d64cc78846)))))) (q (q (q (q (q (w 0x2f7e28c8bde9993 0x1982404c4491011 0x2d12665c67b05aa 0x1b40594ccd88da) (w 0x224e449865c999f 0x1aea668c5851805 0xeb2669c5810df6 0x9e41314cd58c32)) (q (w 0x336625983ac99af 0x193a66dcc830a29 0x1b0266ec671057a 0x169a66fc2a50552) (w 0x6da106c5c3041a 0xba44db45c3821e 0x1d4c3ee867699c3 0x124409484d08fbb))) (q (q (w 0x339633c865c99c7 0x12442684ce7890a 0x33ae2e78cc099d3 0x178a676c23d0c7d) (w 0x2b5a2f1cad50832 0x1c641644cef882e 0x33ce15c865e99e3 0x16da67ac2c31569)) (q (w 0x124c6554cf7843a 0x1f963f2856a9957 0x33e62eb83570d41 0x71267dc5490c65) (w 0x27bc1b44cfd82de 0x340625b83ac99ff 0x18ca681c0fd1429 0x2f6a682ca5b0892)))) (q (q (q (w 0x1ca683c6750ce6 0x56428140738836 0x26662c289989a13 0x342e34281ff0c45) (w 0x343601580d703cd 0x9b420784ab05d9 0xbb60c8818f0456 0x2bb2255c16f1119)) (q (w 0xd1c4674aed8a62 0x344608f88329a1f 0x34424eec51f13b9 0x15844678a1f09de) (w 0x344e2c286089a23 0x233a68ac3ed0a09 0x171c5ed4d1789de 0x5c425545c78b8a))) (q (q (w 0x346630986308957 0x1afa4cdc99b1595 0xe3268dc15b02be 0xbbc3554d1d8682) (w 0xa6c35d4d1f871a 0x2a6c1c74d218532 0x5740b086bc9537 0x150c2a083ac9a47)) (q (w 0x349e19f838c9a4b 0x34a614c829b03e1 0x2314006800b1119 0x25ae4b587fa9a57) (w 0x2842695c0071a55 0xfa421e4a1181fe 0x34be1f685f69a5b 0x34c6301841907fd))))) (q (q (q (q (w 0x2f42695c8c51a55 0x32e25e8cc1d0b0a 0x197a699c88d136a 0x1a9a69ac2d50cf6) (w 0x2dcc5884d378d12 0x34e60ac8a6096e7 0x34ee0aa85590369 0x1a62594c0f51651)) (q (w 0xb0c3274ca19942 0x32fe65f8ad89a7b 0xc5269fc60b0c61 0xcbc53dc64d14f6) (w 0x350634c86a10cce 0x350e2668d0d09a5 0x18bc2d382890be5 0x351652d89930f72))) (q (q (w 0x268a38ac7150525 0x2ad24d1cacb04a6 0x19a415b4d47866e 0x281e19b8a069a93) (w 0x7aa6a5ca090721 0x12c46644d4d81aa 0xb7a664c5170a2a 0x199432e8d4f85f2)) (q (w 0x354e30886a89aa3 0x1992504ca090719 0xbe43324d55891a 0x19926abc48d0cba) (w 0x35662468d5705be 0x299c0c281811571 0x266c1c74d5b94de 0x28226afc2ab1abb)))) (q (q (q (w 0xcdc6a54a099532 0x16e411d821e9a97 0x94c1474d618b5e 0x359607381449ac7) (w 0x227a6b3c57b0bed 0x27f404b8095145e 0x2ac26b4ca670386 0x182454f846d0af6)) (q (w 0x35ae4fe8ac90a2e 0x35ac02d8c4b0131 0xa4412482531242 0x1cf448f897f14e2) (w 0x27f419b839114c6 0xe0c46b83851542 0xa7453381c300f2 0x26b20e1cd69103a))) (q (q (w 0x70c41e89fd0052 0xa741c741c394de 0x35ac1298a88935b 0x25fc53882911adb) (w 0x16c02c89ad0e7a 0x207414e81c30132 0x2a8453780791ad2 0x299c1c188d7070a)) (q (w 0xfec6408d6a8387 0x358455d857d1242 0x1cc43e986530af6 0x2a7c16183130e46) (w 0x235c236848d0996 0x49c55c80f50706 0x47c41e83370256 0x299c1c28aa113fa))))))) (q (q (q (q (q (q (w 0x1c8c39883649903 0x2a8454f82c30626 0x235c5448253070a 0xe2a391ca670706) (w 0xaec35e8d699a52 0xc54189820f0582 0x17dc3de87470e56 0x94c3918d590af6)) (q (w 0x145c1f483fb1512 0x2ae419b80431902 0x4ac08f8127107a 0x29bc0e181c501ea) (w 0x27f444e891b11d6 0xe0c46b83851542 0x13444fe41c394ce 0x247c1e085b88e47))) (q (q (w 0x289a3dec2070422 0x1ef4188832f0d3a 0x194c328857b0cce 0xd9c39989e314d6) (w 0x11b42468a9f0586 0x5346ad81c10e46 0xe0c55088d70386 0x27f45378a67070a)) (q (w 0x1c8e21186228387 0x1cce3048cd70c01 0x1e920e1c5530385 0xeb2640c839024e) (w 0x81c5844cd78776 0x84c1058a849ab7 0x35be2be864c9ad7 0x1812536ca6d0ca1)))) (q (q (q (w 0x296449d4d718c16 0x35d635a86329ae7 0x19426bbc7050d75 0xb0c1884d798fa6) (w 0x2e3e14f8b8e9af7 0x35f61cc858f1509 0x33226bfc5531239 0xf742694cc99386)) (q (w 0x1cf450183109b03 0x25fc6b18a889b07 0x162439e8211185a 0xa5c5cc838f1576) (w 0xadc31e86691546 0x35fc53783ad0846 0x146454f83851542 0x2a8e533838311ae))) (q (q (w 0x29c414782491ad9 0x70c0de8a6f12fe 0x2e6653383851542 0x2a8419786a11449) (w 0x2aea512ca67070a 0x81c108857b0b62 0x29c45cc8abb8ca6 0xa5c51283910e7a)) (q (w 0xb0c5518d810c7e 0x33242a9892311ae 0x145c54f846d0906 0x35fc5378ac90a2a) (w 0x2a840e181bd0706 0xc42551ca67070a 0x1cf45018a711576 0x235c1618a250722))))) (q (q (q (q (w 0x299c1c28aa10706 0x1c2e385828e944b 0x160c54487bd04a6 0xeb41fb83f51572) (w 0x120c2368a251b02 0x123454f838311ae 0x2a845378d7f09a2 0xd923deca67070a)) (q (w 0x1cbc1888a898512 0xcdc1c6873d1406 0xa7440e81cd107a 0xe0c46b82c30f7a) (w 0x123454f83851542 0x29bc53381c309a2 0x2a8e55185530f7b 0x2ae632982110afd))) (q (q (w 0x29c45cc87250df6 0x1cf421884471452 0x100c5f182b70cde 0x360428c83ad071e) (w 0x289416185150b76 0x23ac48d88d70f7a 0x2a7c551829f0aa6 0x1344236848d0906)) (q (w 0xe141c181bd1542 0x35fc53781c314ce 0x70a15bca6f145e 0x70e53382b7037e) (w 0x9e01380290b71 0x27f215bcd810759 0x12c424c41c38386 0x19be108891e8863)))) (q (q (q (w 0xd92392c5cf0b61 0x19a448b47bd8576 0x28961618d4693fb 0x1822533c5d90c71) (w 0x2aca537c6030832 0x24c4074a9f853e 0x11343194aa1810a 0x2ace0498a569547)) (q (w 0x2072337c66f1181 0x14e428a4abb889a 0x54c4334b9987ea 0x159a664c8e1110a) (w 0x186c3014d638a62 0xc1e28d609adb 0x339c6bfc48907fe 0x29bc6b6870f075a))) (q (q (w 0x21444e4825d0c12 0x1664579869d05e6 0x197c32e80dd0d32 0x21ec1da8b4c9b0b) (w 0x2d3643b88851102 0xc46c3c0f512dd 0xcbc550809b1582 0x170c4824d899402)) (q (w 0x1b9c52d862f1196 0x362e1c8873d0e86 0x232c482810f1429 0x2dc03c8d8b053e) (w 0x29d4500832f1b12 0xe0c2b781eb169a 0xae4449850907f6 0x197c32e80dd1392)))))) (q (q (q (q (q (w 0x25ba53ac60b07d2 0x21ea5a6c1c31582 0x2a845a68879160a 0x3d409e8577017a) (w 0xcbc1c18d8106b2 0x29d424683e107ca 0x17541ee83e507c2 0xa1413f8d850746)) (q (w 0x11b4304860307d2 0x272412e8d6d0b76 0x2bcc34e82f310a2 0x197406e86990b32) (w 0x6542a549c98cbe 0x10e253ac56f0aee 0xed421e4b4d8892 0x1f543584d85927e))) (q (q (w 0x2c00387888fab 0x1c4484d89926e 0x10e26c5c8db0016 0x346c54d8d8ec2) (w 0x363e1da88809b17 0x21fc003800b0ed9 0x29f26c8c87f001a 0x18ec31f8d93883e)) (q (w 0x365e62283c49b2b 0x16c26ccc5850b71 0x1e842d34d9b8b0a 0x367e25884969b3b) (w 0x100628b8acf0801 0x20aa6d0c3a708d1 0x20ea6d1c86b09de 0x18fa6d2c91909de)))) (q (q (q (w 0x1e7c1024da795a6 0xfb421b4da98d82 0xebc5e187829b57 0x112c2b547838a02) (w 0x147c298885a9787 0x36be33489469b5b 0x152a6d8c669104d 0x231a6d9c57315ca)) (q (w 0x288c39c4db58afa 0x2e8e3338ba29b6f 0x36e61d083a30a95 0x15ca52ecdad14b9) (w 0x2d240984dad9b72 0x360c1c54dbb89a2 0x117423183ac9b07 0x36f613c8d9088bb))) (q (q (w 0x36825e5c29f1795 0x2bbc2b74da18746 0x16bc1ed8a529b7f 0x36426e0c5dd0b62) (w 0x50a6e1c2ad055e 0x3145f84dc5807a 0x2b4c6374bf185d2 0x4c01b4c6f8746)) (q (w 0x2942b5843b07b2 0x173c31d40138896 0xf6602f818a806f 0x94c59987b50be5) (w 0x372623283ac9b8f 0x126c5fd8005078d 0x2bee3068afa8937 0x197c18cc3190d39))))) (q (q (q (q (w 0x27226e5c5f91392 0xb2a5afc58516be 0x1c0c38d821703de 0xda400b80c90d7a) (w 0x1cbc147829106ca 0x94c1c5873d12fe 0xa44024836883df 0x1cf46e6c97f0e5e)) (q (w 0x7be129838b03de 0x17ca6e6c2531b99 0x16143874dcf84a6 0x14645e54dd18cbe) (w 0x10a421f8be29797 0x17840fc826300aa 0xa7c1c08c1d0c0a 0x1aaa2f0c5bb110a))) (q (q (w 0x21ec28f84491aea 0xfd420a88790ade 0x16ec442829f0bc2 0x19e41d68bcb0bc3) (w 0x221443f8dd10cce 0x35d628f88789797 0x86416f80090e65 0x19ec59e8d911ba3)) (q (w 0x374e2c2865d0cca 0x36442e98dd10b61 0x18245e88279167a 0x21326e8c585183a) (w 0x27ac1428283035a 0xf124f5c60b0c46 0x1841314dd589a2 0x32341ee8dd49baf)))) (q (q (q (w 0xb6c06a8dd703f2 0x37662c2800501ba 0x1db41e08a010fa9 0x18412488731bb2) (w 0x125a6ecc36f0572 0x1db26edc3c5000a 0x376a6eec3c10922 0x1db26efc3ad07ea)) (q (w 0xe841df8b7f0926 0x19945ab8ddd1bbe 0x21fc2fe80611bb2 0xfec3b64dd98b0a) (w 0xa4a630cc610926 0x31845ba47138e26 0x21fc1d183bb077e 0x37862c28dd914de))) (q (q (w 0x375600280d51ba9 0x2d9c0fc8d6d0bc9 0x37543b683c10f86 0xfec244865d0cfa) (w 0x37841d68b570c06 0x161443f8dd914de 0x12143ff865c9bab 0xffc2ab8003078a)) (q (w 0x37841d68dd510f2 0x37643018a6f0c16 0x37423ffc58510fe 0x2d5c242865d0cfa) (w 0x1bba6e8c585074e 0x21ec52e8449053e 0xc0418181ad16a6 0x179464682d10cbe))))))))) (q (q (q (q (q (q (q (q (w 0x108c43c855703f6 0x2a8454f46ef910a 0x16ec11f8245016e 0x197c16f82190b62) (w 0x221437786851b22 0x37441d68619083e 0x1741308055078a 0x21fc00180091556)) (q (w 0x92460e82790c16 0x1bbe2c287ff0c12 0xf046ee8dd116e9 0x2a7e3ff858510fe) (w 0x37462c28ddb16e9 0xcf443d851f1671 0x21c40a3882d1b7e 0x18d416882f305ee))) (q (q (w 0x9e43058bd10f86 0x2d5c1d38609183a 0x8c0168dd10b0a 0x1bbc54f8b67078a) (w 0x22242c2887f10f2 0x19f43e142f78ffe 0x1bbe1d384890cba 0x1d6426c84e10e0d)) (q (w 0x28d43b88c2f0986 0x203c226862d0f8a 0x2dd411f846d016e 0x109c20f88850bca) (w 0x1bbc1d68403185a 0xf142dd80270046 0x21fc43b8a0116ce 0xebc2f3887d10ea)))) (q (q (q (w 0x307413c860b1112 0x13dc2c287ff0c12 0x17454f442785ee 0x182417b84271592) (w 0x2da17bc5850ffe 0xa541478aa1052e 0x92455580550e22 0xf7c1ed87ff0c12)) (q (w 0x311410383bb1402 0x2dd2213c58505ee 0xe0439944d98926 0x20b42718a1310e2) (w 0x11b468680d1028e 0x224c3338b751376 0x2804213876d09b2 0xefc1ef8c4510ee))) (q (q (w 0x1ffc17b83a30776 0xbde2c2887f1112 0x9e4213cb5d1b21 0xefc6308c1d0c12) (w 0x19ec33c85850742 0x175c6de44d985ee 0x377c5b38a6f183a 0x21fc6ee84d9075a)) (q (w 0xbdc33d86790b0a 0x16c40178dd289b3 0x307413c8d910bae 0x98a270c2f70b0a) (w 0x175c2d8802f167a 0x1bbe17b85851b22 0x323401782db0ed9 0x2f743b347078b62))))) (q (q (q (q (w 0x21ec0d68953109a 0x1db42b780d9019e 0xb7a3ffc2b9075e 0x1c1c3ff80050bc2) (w 0x7e413a825d10e6 0x21e45c588850dde 0x105420b84190836 0x29bc27083e907ea)) (q (w 0x19e4333887f075a 0x161433282f70cf6 0x16140fc87068837 0x199420d85d5084e) (w 0xbdc2c2867b09b2 0x197c16889c88837 0xb7a270c58509b3 0x197432f80dd0632))) (q (q (w 0xb644e445e18b0a 0x106c32f84e10bc2 0x182220dc2f70b0a 0x106c12f86031b96) (w 0x1a82270c58505ee 0xeb42ea8c450636 0x97c53784e10cf2 0x21fc1688b611b22)) (q (w 0x13862c282f70836 0x29bc1d685d51921 0x19e433d82df167a 0x24001858510fe) (w 0x272427082f70836 0x138617b858509c2 0x29bc1d683bb18c1 0x106c001887f0c12)))) (q (q (q (w 0x16142708b570cca 0x1bbe2b781c28bc3 0x19ec2f0825f084d 0xbdc20d84e10cbe) (w 0x17441d642f78b0a 0xe845e8441b8c32 0x19ec213c41b0bca 0x3644168865f16ae)) (q (w 0x18412f8c1d1ac2 0x16e411d887f0006 0x138617b897d0b0a 0x98a2f0cd3504c5) (w 0x109a16ac65f05aa 0x36442f082d50cfa 0x8ec43f82790bfa 0xbdc4be85850b72))) (q (q (w 0xe04131442789c2 0x1c5c690828e8e0f 0xc5418880c5059a 0x1a443f58a1b0e56) (w 0xd8443e886d0672 0x25f42dd864304c6 0x199c1738249040e 0xb5438388711112)) (q (w 0x16e427081ff0bc2 0x358216ac58505ee 0x142ea85cf1796 0x12cc32c84970d0a) (w 0xbdc4be82d5084e 0x1fbc3b645e18b0a 0x17823f7c0dd0fd7 0x17541d683f51a86)))))) (q (q (q (q (q (w 0x1fbc32f8b570d0a 0x109c60e84e110fe 0x8ec16a8d9104ba 0xbdc4be85850b72) (w 0x1416d8d60884f 0x19922f0c5b90fd6 0x364412e85e1084e 0x16e411d84e105aa)) (q (w 0xb5617b897d0b0a 0x203c55082a114d1 0x16ec2f08aab016e 0xbdc2dc820712fa) (w 0x161416a86030c16 0xccc19d8d76884f 0xa4c188804b04b2 0x1f3c50d872b051e))) (q (q (w 0x2dc40782a10c5e 0xb644388d61004e 0x197c15c842706c2 0xe8c1f083e50d0a) (w 0x21f443688890bca 0x8ec10385bb0bce 0x182c17b897d0b72 0x9fc13381ff110a)) (q (w 0x180c5378623050a 0x2722013c58505aa 0x25f42ea83ad0cf2 0x161416a8a6f05ee) (w 0x17c4f5442790fe 0x109c16c88730bc2 0x122425a89f710f2 0x2bbc5ab8ce70cba)))) (q (q (q (w 0x9c2ea83ad0cf2 0x25f443f862303fe 0xfa4537860305ee 0x9e2c282d50c12) (w 0xb4432e84851afd 0x106c6c88b570cfa 0x21fc01385d11ada 0xbdc4be85b90476)) (q (w 0xb54301860914de 0x17541d640278b0a 0xbde19584d285ab 0xcae1be81ff06fd) (w 0x20121bec3371739 0x20d21bfc57d132a 0x1792213c8e509c6 0x138c41e44b587c2))) (q (q (w 0x13bc41c44e189ba 0x2b941d644e391f6 0x15cc1f08d008bc3 0xb8a3f5c57715ca) (w 0xb8e17c865901ba 0x11aa3f7c3b50b51 0x2b642b783a3074e 0xf745a247ff9942)) (q (w 0x49443b4995899a 0x27ae2338aa09377 0x197406a83271a9d 0x284e5ab848509a2) (w 0x3652534c027110d 0xf743504a9f8bb6 0xec46454b39899a 0x21ca59ec5910726))))) (q (q (q (q (w 0x232a5e5c381070a 0x9243024bdd8892 0x322e68286ec98c3 0x52a673c53b0ae5) (w 0x24c0db4d0181d2 0x353e04981b49a0b 0x22326bbc3551a01 0x15d26bfc1150236)) (q (w 0x12f44fb457583a2 0x1ce02b80729b7b 0x138a5b6c59916d9 0x4746bf44e189c2) (w 0x2146006885089c7 0x2f9a3fac5570fe9 0x157c5c64be78ab2 0x2c5e2ab8b16971b))) (q (q (w 0x26ba64fc551193d 0xe9465245598ab2 0x32562ae8c94935f 0x26a22e1c55d0b85) (w 0x7946be4ca58aaa 0x106e2cd841a9afb 0x2fba5baca4b16e9 0x16543ee4bef872e)) (q (w 0x11ee2ab847a8fbb 0x2a7a3f5c5990fd5 0xed459e4a9f83f2 0x2f6e2c98bda967b) (w 0x171a4eec54f13b9 0x164c68345c78b22 0x35ae0ef8d6a9a0f 0x2842454c5911151)))) (q (q (q (w 0x15745c94a118aba 0x1f9e2af87e68abb 0x4a5c9c55f1965 0xc04e40138aa6) (w 0x154c5a6409b8136 0x2c862a98b20813b 0x10ea437c55710dd 0x15441da844b010a)) (q (w 0x2d3646d8d8a8aa3 0x32ce5ab86850cbd 0x144a6bfc45d0ae1 0x16145b24d8b8a32) (w 0x15f42d34b6592fa 0x37462cd8b7e9b97 0x18ea6e9c5970752 0x17926eac5990b36))) (q (q (w 0x2726ecc5b1188a 0x375c3004ddb87d2 0x30dc2e54dd78c06 0x180c53786228b97) (w 0x25042de894e9bbb 0x2c006879a9bbf 0x16e26f0c93b000e 0x19a44834d979b2e)) (q (w 0x379606981309bc7 0x20b26f3c3e50081 0x27b458b49bb9376 0x19a449b4de98fe2) (w 0x340f64deb9276 0x37b62cb80070016 0x1a0a6f7c00d03cd 0x11344134df18966))))))) (q (q (q (q (q (q (w 0x37d6334894a9be7 0x32fa6fbc669119d 0x16f43484df9896e 0x37f6246865c9bf7) (w 0x1afa6ffc48d1691 0x1afa0a7c151029e 0x5f428a4e0181f6 0x38161fd8b7a9c07)) (q (w 0x2b2a703cb6f0d39 0x64a35acac30d6a 0x16ec551406580ca 0x382e1f086a09c13) (w 0x203a706c1251059 0x11b46c54e0f8542 0x140c5d186aa9b17 0x262c3c287f11747))) (q (q (w 0x362c3284e119352 0x38561da85aa9c27 0x221c013c0271105 0x386616183129c2f) (w 0x386e1a683511bd9 0xf146cb8dc1043d 0x1845644e1d9ac2 0x199c6b74e1f80ba)) (q (w 0x388e1558be29c43 0x20d42368d491095 0xe0c26687ff1066 0x11744a88849070a) (w 0x14641ed83e108c2 0x14dc1d6855f105a 0x156c41c88410a72 0x21123ffc1c315c6)))) (q (q (q (w 0x92412985890c12 0x2a441dd848d0a12 0x202c26984d1010a 0x15dc41a81d1037e) (w 0xeb42af882d0706 0x20e442085390a6e 0x1ffc0e18ae30ab6 0x12f40958c808fff)) (q (w 0x11b4536836a9903 0xdae28a850f029a 0xa42378c6f10ab1 0x1c0f449bd937a) (w 0x54c42d4a6d801a 0x38960da85591a93 0x15f46e787b70c9d 0x389e2e78c8c8f6f))) (q (q (w 0x35225eacbd50b99 0x2b5c5a44d4982c6 0x43c07e883895af 0x2a9e1088aa69c53) (w 0x38ae45c82531191 0x235c41a84ef15fd 0x1c44f4e2d8386 0x2132717c00b001a)) (q (w 0x36aa718c15902c6 0x3fc4694dab8aae 0x22f2719c83510e6 0x38d6714883301fe) (w 0x38de10880fd1085 0x38ba007c00b001d 0x1c3be491d923a 0x38be495800b001a))))) (q (q (q (q (w 0x250a6c4c00d1b11 0x254271cc8cf0422 0xf6c4a84e3b87ba 0x25442d689949c7b) (w 0x2b3c71d83ad15de 0x262271fc48d0a26 0xc524c4cb210126 0x54c6624e41821e)) (q (w 0x390e6a684d0998b 0xa3a722c09310f5 0xa7c1c74e478492 0x392e19b838c9c93) (w 0x30c726c2c1062d 0x394617781f09c9f 0x394e08c812303d1 0xc1aa834d0261))) (q (q (w 0x24c5264e558012 0xa74040896e9caf 0x19dc38e87de9cb3 0x1a8272dc2eb0596) (w 0x73c3f5c69d0fd6 0x16742cc86989cbb 0x2324108893c9cbf 0xe2a730c2931362)) (q (w 0x8f41594b37966e 0x399600482de9cc7 0x1982733c3391739 0x35426842d985b2) (w 0x39ae1da843a9cd3 0x1412736c1cf0aed 0x9fc05c4cff99fe 0x20443b4e6f850a)))) (q (q (q (w 0x39ce39589b89ce3 0x39d6334867519a5 0xe3273bc5290ea5 0x113c6344e79868e) (w 0x31a666f87de889f 0x2b2a658ccb1131d 0x14a43aa4e7b8892 0x31a433b4e7d8a5a)) (q (w 0x13ac5964c6985de 0x39de2968e76965b 0x1aa433486751b51 0x16bc1ed8b669b53) (w 0x1d0c52d8e7a9cff 0x34de69b85649cf7 0xcce19d83330d81 0xe3a740c50f11f1))) (q (q (w 0x5d44ea4e7b9cf6 0x3a160658bee9d07 0x34f2743c0670349 0x2afa69ec9071bc6) (w 0x7b227cc4f90946 0x1ee42f94abf82f2 0x13942758bda9d13 0x3a3611a8c8c9d17)) (q (w 0x262c3f88c6715fd 0xe3459686c11cfa 0x1cf44c5878b1a3a 0x29c455e4e8f9316) (w 0x3a460af86b2957b 0x2f0234dc5cf0d35 0x11244c84e938aaa 0xcbc34e8a1c9d2b)))))) (q (q (q (q (q (w 0x185e37a86169d2f 0x1bd640c84670c79 0x7542b94e998c16 0x3a7660a863e9d37) (w 0x25f43fd83db0e8e 0x199c1d6841b0d52 0x182c30c865f16ae 0x3a0274fca310b0a)) (q (w 0x1812740c5190a3e 0x1172750c61907ea 0x3a8e2bb85730a82 0x1aa4752c66716d1) (w 0x2d041858b9e9d4f 0x19945ab84969d53 0x3ab65ca8ad29d57 0x2e8e5118a391745))) (q (q (w 0x1aca757c45d0aed 0x14645b74eb18216 0x541e9874a9d67 0x103c02284af0182) (w 0x6cc2b385690d56 0x1fc40c8818f036a 0x1cbc37286c713b2 0x54c29883670e6e)) (q (w 0x145447c40458aaa 0x392a060c14d02c6 0x63e45e8839115e 0x1a82207c5211a11) (w 0x3ad61ab84af8bb6 0x31ca75bc4670af1 0x17646d34c738cce 0x3aee290898e9d73)))) (q (q (q (w 0x1acc046810b036d 0x3484363815b02be 0x3a4c51f8ca51d52 0x3af61978e929d53) (w 0x3aa675483311d25 0x2a3a75fca3d0d41 0xa7c51f4ec18126 0x70c75488fa9d87)) (q (w 0x22f444a88fd11ce 0x119c59f4ea990ee 0xa7448288191d8b 0x63e51f818f053e) (w 0x241451e8b951b4d 0x2a4a763c90111fe 0x2a4e51889c90c16 0x2804469818f1d51))) (q (q (w 0x70c50e8bc0831f 0x3b2622285cc9d53 0x348402480910d65 0x16ac1e885cc9d97) (w 0xee46964ecd8b4e 0x94414586b30c12 0x2adc3ea8e4f0492 0x3b342bd85810586)) (q (w 0x348436086fb0f62 0xa7c14d82990662 0x1d941088a3f071a 0x1b2439587471352) (w 0x179c40187a30d62 0xb047278b409a5b 0x2a12727c6b10e56 0xcc4128824b0122))))) (q (q (q (q (w 0x2e741478293066a 0x84472786b11436 0x23f44738d2c9d9f 0x34b64808687112a) (w 0x1ef41b48ecb0529 0x34b44818253051e 0x1ac450d86c91c9e 0x23f447389010422)) (q (w 0xcbc75f4d2d912a 0x1d1c51f838d053e 0x3aa4696859f0d62 0x34b645e88d30386) (w 0x1aec3ce85810419 0x92c00a86b30d7a 0x1e84147831504a2 0xaec160897f1406))) (q (q (w 0x360c4fd873d0586 0x15da727c2110716 0x3b2e0e88ea988ce 0xa744828ed19032) (w 0x122462a4ed3853e 0x1ccc6a885091dab 0x161470e8003000a 0x94435f4e1d91fe)) (q (w 0xd9410780c30f3e 0x35ec70c8ab70afe 0x239c4838d3d0586 0x38744fb4d3d912a) (w 0x29c469e8901173a 0xe2c39e8a030e5e 0x63c6968ed31c9e 0x179c47388fd112a)))) (q (q (q (w 0x234c45e8909143a 0x37640fd8cb29c3b 0xa3c1b282070572 0x18bc2dd8c8c9daf) (w 0x28c46ee860b03f2 0x38744828ed70492 0x29c452d8d3d0b0a 0x24044bf8a030e5e)) (q (w 0xe2c727873d0e86 0x23f447385e71da6 0x63c69688bd112a 0x34f650e890911a6) (w 0x24144df829d1da1 0x240c12982111382 0x18441028dce9383 0x1acc35e86bb0f3a))) (q (q (w 0xd943de82c30582 0x82439787b31b9a 0xe2c4df873d041e 0x27047698dcd84a6) (w 0x239c50e8d3d1206 0x34b445e889511fa 0x16aa4e0c8d3031e 0x1af43ce8581086a)) (q (w 0x280c3d08315002a 0x1cf412882c30582 0xe2c4df8d8313f6 0x3b3a21ac211173a) (w 0x27ee44a88fd11ce 0xa3c3868a231c0d 0x14dc70583ac8e1b 0x15dc2b989fb13ee)))))))) (q (q (q (q (q (q (q (w 0xcdc41c81cf15ca 0x23fc4738435065e 0x10d676985e7112a 0x99c33d85d7112d) (w 0x16140f889c90b62 0xb0c16089070d7a 0x124103820f0412 0x26fc1b287bd06d2)) (q (w 0x225447e88e7137a 0xe2c39e872f117a 0x27ee2c28a92937b 0x7c42bf86710c9d) (w 0x30c35f86bd0f3e 0x35ec70c820f0412 0x27ec4838ab70586 0x26f412482510496))) (q (q (w 0x280c3978a711446 0x239c1c5873d0e7e 0x179c45e889511fa 0x397441c49bd9202) (w 0x26f44fdc32f066e 0x10d645e8ed3086a 0x73c2b985190e19 0x26fc19783371072)) (q (w 0x8444fd8dcc8e1b 0x240c1298ed30e1a 0x63c69689c1086a 0x22f444a88fd11ce) (w 0x56c748418f91a6 0x3ac2386c6bb086b 0x13ac2b249bd820a 0xbae17586aa8acb)))) (q (q (q (w 0xc4a4dfc2530fa9 0x193a4e0c0f5065e 0x1e740f8857f0cda 0x143628686088cdb) (w 0x27ee04680870d79 0x15da549c24b051d 0x75c62b4d2d83a2 0xa7c14e89051032)) (q (w 0x74475b4c5791fe 0x360e0e585729a7b 0x21da5cdc4671735 0x58c5d14dcd9c6a) (w 0x3a4c47d4e198a3e 0x393e1c2818e9c3b 0x387472ec38510ed 0x16146cb4e1d831e))) (q (q (w 0x3a3e14c8e8e9d23 0x39dc6944eb1947e 0x23f44738eb09d6f 0x70c70e8345112a) (w 0x386270ec8fb1212 0x2dc270cc1631416 0x17641d688970912 0x18fc30d86190bb6)) (q (w 0x1a72758c8ff0c7a 0x1dec2794ecf8cf2 0x9fc30244f38df2 0xa7c73d477b84e6) (w 0x12940668e5a9da3 0x288c1b385030d56 0x156437487311472 0x28fa72dc51f02c6))))) (q (q (q (q (w 0xc643304ed38386 0x11941d686790912 0xa74758881908be 0x23e447f8ed3052e) (w 0x190c43b80931cb6 0x70c47d8e1d0d0e 0xc66469818f060e 0x396e47d8ebd10ed)) (q (w 0x18f431f861f1931 0x372622f8dc89933 0x225c7678eb19932 0x3afc2cf858716c6) (w 0x387447f8a9f1cb6 0x2a3c14b8625031e 0x240c1298a911032 0x21dc04988d30632))) (q (q (w 0x2a4628c80c08633 0x27640da8ddb1642 0x1cf43a286e7146a 0xc64482829f071e) (w 0x70c47d88770126 0x94c1b2431991a6 0xabc15688969cb7 0xd940648ce09d9f)) (q (w 0xe1418c4ed386d2 0x111421b4319831e 0x1d743aa83f30766 0x70c1978bc08ebb) (w 0x346c1dc843c9daf 0x57c060875d07d2 0x14b42948093036a 0x1d9464785190a3e)))) (q (q (q (w 0x1ac44d487f1133a 0x239c76b8ebf1316 0x23ec0e1889511fa 0x179c43b8e1d11a6) (w 0x376e0498dda8ebb 0x24c5908a910369 0x1b9c51a89d91bb6 0xa7c1c7873d0e8a)) (q (w 0x234c47d81c30eba 0xfa4060475d90ee 0x323c1b485f70a32 0x2ccc3f886c90f6a) (w 0x3afc2be898b0d62 0x241c70e81c31dae 0x234c48182530632 0x21dc3ae89031da2))) (q (q (w 0x2752060ce4f11f6 0x3b4c1c64319822e 0xd143978ed28ebb 0x94c1c781ef0e7a) (w 0x1744232863e83df 0x376e0e981aa9523 0x3b3270ec32f0d41 0x3b463608e4f8f62)) (q (w 0x94c1448e750b4d 0x16ec35486691da6 0x119c31e863f0c16 0x1e8c1c689051032) (w 0xa7c14e829b0532 0x1cf43f886c9052e 0x262c3588a3f1006 0xc1c44a88fd1202)))))) (q (q (q (q (q (w 0x242446980c1031e 0x3a7c1a082ca9203 0x27ec12482b90e36 0x15641b48367018a) (w 0x1b9c321816312d2 0x14ec2b742cb8e5e 0x54c578885915a6 0x23e404981b5029a)) (q (w 0x23fc47386e70596 0x30418388d3112a 0x63c1c288770b0a 0x1c6e66a863c8597) (w 0x20642338a911b7e 0x1cf41c789ad052e 0x161406088ff0596 0x335676189048597))) (q (q (w 0xb2e48089090596 0x7bc14b829d0de9 0x23f4473860b0c22 0x3040c78307112a) (w 0x36a46e741ef91a6 0xa6c14c87b90fe2 0xda454d87350e5e 0x3b5428946f584a6)) (q (w 0x54c47c88591906 0x5341c2887702c6 0x241463781ef0dea 0x190c16589031d86) (w 0x63c44a88ff11fa 0x167c48488d30182 0x3a6435441ef9202 0x28fc3f88297053a)))) (q (q (q (w 0x378c76189051316 0x7be48480c103de 0x63c165c3851401 0x24c2ac41ef83de) (w 0x1cd60b18d4e8deb 0xeb2378c0930de1 0x18f42ec861915a2 0xa7440c84670c7e)) (q (w 0x1bc447c8a3f052e 0x7bc06088d311fe 0x33540c7838510ee 0x1cd2480c18f0596) (w 0x58c1b487370d8e 0x234c47c82531cba 0x1cd64808903031e 0x206462b80811361))) (q (q (w 0x15cc28981d70912 0x5340a988590a76 0x94c4bf872f06d2 0x36fc75888968e6f) (w 0x167c54f858716c6 0x2064763890508ce 0xe3c4d68297053e 0x63c47f87370e7a)) (q (w 0x240c0f788d30182 0x182c6e347379202 0x119c75f863d0afa 0xa7c40c832f120a) (w 0xe3c4d6838d052e 0x234c0608907115e 0x306480890303de 0x1cd406087371cb9))))) (q (q (q (q (w 0x3060c782cb031e 0x34a20f7c6e70de9 0xb6c65c473593f6 0x24060eb85768e6f) (w 0x15ca2fac3ed0be9 0x2b4c2bb4a9b83b2 0x19a44344ad18a82 0x32e6042829098af)) (q (w 0xb3266ac33910a5 0x147c48c48b7916e 0x36a614e8aac9a9f 0x5b26e3cb211299) (w 0x1ab26e7c6b90db6 0xcc46948753081a 0x6dc4d582949cbb 0x3a6635e8d289ceb))) (q (q (w 0x3a7e69585db1195 0x22de0f180c9116d 0x3afe19a82a70721 0x1aaa763c0550359) (w 0x2044e84ed58a3e 0x187630e86049daf 0x1a7276cc3311a51 0xed45524edb8caa)) (q (w 0x2240478dce9dbb 0x3b862fc80369dbf 0x27225dbc667176d 0xda771c6590cb6) (w 0x2882141c28304f6 0x28861d884db088a 0x3b5a30ec25d0c39 0x173c4654ed7853a)))) (q (q (q (w 0x11244124ee5918e 0x147c5dd4ee78896 0x3ba603783ac9777 0x20ca775c09310e1) (w 0x373a687ca991a1e 0x40c4164eed9132 0x35b2777c4bd1c6a 0xcbc60a4ef184ba)) (q (w 0x3bce07f8d04982b 0x1a72536c00b14d9 0x12fc2814ef586aa 0x43c46544bf8f0a) (w 0x28661088a189def 0x2bfc4d484bf173d 0x362649b8d88897f 0x136c26b852f13e5))) (q (q (w 0xa740428a8e9df3 0x20a419c88129df7 0xe3c1c6829d1dfb 0x2c7e14f8b1e9dff) (w 0x152658f85491641 0x33ee2248cfb1641 0x2452780c51f1035 0x2692781c86702aa)) (q (w 0x1d524edcb2113b6 0x23c2295c52f0a56 0x14be1cb88e910de 0x39aa25fc163097d) (w 0x2d02389c2110e26 0xf346124f058572 0x16542c8868e9e0f 0x3c2e19c8bc09e13))))))) (q (q (q (q (q (q (w 0x1a82786c88910e2 0x43c45f4f0f8b9e 0x1b1c69d4f1191f2 0x28e420285049e27) (w 0x3c5628e8b33131e 0x2d2741c1791d05 0x10fc05e4f17887e 0x1c006800e9e33)) (q (w 0x3c6e17c8850801f 0x69a78ec1631171 0x3a40a04f1f80de 0x2a7654e89489e43) (w 0x44a65dc34f1975 0x3b641c641138dae 0x3b664de8d208daf 0x1f72791c0e90289))) (q (q (w 0xa7c7334f2587aa 0x348437f82169e4f 0x2a0654083169e53 0xa1a795c2ef0d51) (w 0x3cb6036825d0c36 0x5a2797c2c31681 0x5a606586b90db6 0x159236dc1170ed9)) (q (w 0x11cc2814565888a 0x19ec34e44738a0a 0x8443f74f3186aa 0x3cce37d8d208fdf) (w 0x364279ac04b0d79 0x225a79bc37906ee 0x33544354f3986ee 0x34ac19c8de099ab)))) (q (q (q (w 0x3cf607581449e77 0x3cfe26d84451321 0x2c003800d0f29 0x226447489f29e83) (w 0x23cc4f94f43921a 0x69a4f9c8ad1262 0x1af27a2c37b0502 0x1d2a7a3c16502ce)) (q (w 0x9cc5364f4988e2 0x8446e54f4b847e 0x3d3e10f8dd89e9b 0x3aaa707ce0f1109) (w 0x34e448c4f5190a2 0x3d4e472894910d6 0x29827aac46d10dd 0x2394435888902a6))) (q (q (w 0x238412989449eaf 0x3d6e04988729eb3 0x3d7643989a31109 0x1c826dbcdb70c79) (w 0x7ca390c2490c16 0x37b47a84f5f87f6 0x3fc4254f51801a 0x3d064998f409ec3)) (q (w 0x23927b1c3b5127d 0x13bc4054f6589de 0x159c2b4844b1052 0x3e40f800e9ecf) (w 0x219a7b2cf651069 0x147c7b34f698a62 0x15a422489669ed7 0x206a7b6c5610ace))))) (q (q (q (q (w 0xa841494f6f810a 0x3dbe48a881b1ede 0x6940d584b901e1 0x24c1da8a1081e3) (w 0x3c046d28bc29423 0x368a5e1cf671ed6 0x18f26d1cf651632 0x10742a24f018832)) (q (w 0x3d5e7ab89489ecf 0x6d27b5cafd1295 0x1b1c50d8295009e 0x3dc604389a90d62) (w 0x18227b5cf6b1299 0x1c6f74f7384c2 0x32743cd4def8016 0x3dde22488849eeb))) (q (q (w 0x3de642a815511a9 0x1f2615087c91545 0x18ca551c02f0445 0x18346d74f7b8f8a) (w 0x3df630688009b5f 0x3dfe10c823f0b61 0x314a4e3c9c70521 0x314e1d383f5179e)) (q (w 0x3e0642384df1209 0x234a7c1cac31229 0x23927c2c83509be 0xf8c0204e2d9c5a) (w 0x379a020c0b30172 0x47c6404de7848a 0x38fe2cc8e3e9903 0x31ba777c3071ddd)))) (q (q (q (w 0x156c7354c6f874a 0x103e2a7840e9cd7 0x395a5aac3a916a9 0x154c5964e578abe) (w 0x3cb61568f2c965b 0x172a657c3a5195d 0x164c3e045cb8b22 0x185e2c986168f83)) (q (w 0x13e275cc3a31d71 0x74c75144f9872e 0x3bce2ad8ef29f0f 0x2792776c8e91dd9) (w 0x154c4c445558aaa 0x27960f189fe9313 0x3ac24ffc2011931 0x157c5594c998402))) (q (q (w 0x38662a78e189567 0x3cb22a9c5530ac9 0x155c68a456586f2 0x32661568c989a2b) (w 0x314a2a7c54f1775 0x155c2394bbb985a 0x314e13c8a6c88e7 0x2482758c3af07cd)) (q (w 0xb6c1ec4f2d8c1a 0x3e2633285130a1e 0x3e2e46a852710a9 0x365a4d1c44d1345) (w 0x1c005800d03ce 0x234c26e88d69b2f 0x33c60008cf091a7 0x2bf64cb8afd1bbd)))))) (q (q (q (q (q (w 0x1ab4354853118ad 0x2bf657e8f6a98af 0x377e46b8b3510a9 0x15da5e9c3af17a5) (w 0x1aa27b5cdad1c7a 0xfa40314f8d97b6 0x268e15089a29f1f 0x3d727c8c48d0a1d)) (q (w 0x220c707880f089a 0x2a0c22e4e0f9542 0x383e70788849507 0x2c7261ccc390759) (w 0x2bbc5ba4f5d8a4e 0x3e262468f891f27 0x58c374873114c1 0x1ae03584289f2b))) (q (q (w 0x225c6f084dd1239 0x241426e89228853 0x234c4724de1929a 0x3e567ca86f491a7) (w 0x28ba7cbc1e91bb9 0x66405b4f998252 0xa7c14741998176 0x14a433a88a89f37)) (q (w 0x265c14c89910816 0xd1c51f8aff131a 0x22b4479893f108e 0x3e7e28c8afe9f3b) (w 0x153a7d0ce79108d 0x3b0c7ce4fa38cd2 0x28fc68e8cde9f3b 0x296c39e844f0eaa)))) (q (q (q (w 0x20bc41b88051316 0x13ac4b38963107e 0x15847ce84ef09ca 0x39dc6948a3e889f) (w 0x1a3c2e0896395fe 0x23cc49f8df512cf 0x3c241a08ec3115a 0x2bf64c587e315fa)) (q (w 0xe3c58e82bf1d6d 0x23846fa894b0ca2 0x3b0c45688f31262 0x30409284d108da) (w 0x1f4c57e84dd09d6 0x262c599873d0fe2 0xe32328c381089e 0x5ec66d4afd8d16))) (q (q (w 0x1e541e58f5907f6 0xa6465589631da6 0x146443389150536 0x2cbc51f8d1d071a) (w 0x22b43218aff166a 0x1cf4499893111e6 0x238435886c91316 0x19441c08ec3060e)) (q (w 0x102410589f29f3b 0x1ab42d4838b04de 0x1e8c344868b0cea 0x200c2a7873d0fe2) (w 0x13ac2728b051316 0x3b0c48a851f127e 0x134c236848d075e 0x1374060812509a2))))) (q (q (q (q (w 0x113c1c086511f3a 0xc6609283188417 0x50208ec11d0db5 0x302227c0e703a6) (w 0x1e92328c4dd09a2 0xd7a18cc0d30632 0x368c41646db868e 0x36926d1c0f5024a)) (q (w 0x4944168f6512d2 0x2e7c4dd496981ea 0x5479a49bb81ea 0x3b0c4a64da583e2) (w 0x147c658420b8416 0x32c64c587f1147e 0x1342795cf2b0719 0x30064d487851802))) (q (q (w 0x36aa79acb9f01ea 0x22bc1af47618ec2 0x36ae28e8754915f 0x3e760f181e50ca5) (w 0x25c43348d1d12cd 0x259e4c5873d1006 0x2cba4b4c12d12d1 0x2d0c4474fa589ba)) (q (w 0x35a27d3c1e103c6 0x101435587530d16 0x147c68e8b05131e 0x13944c587f10e7a) (w 0x19442368d6989d6 0x2cbc27788d312d2 0x234444789a90d8e 0x35a27d4c56111b2)))) (q (q (q (w 0xe541c2887d10da 0x30042368163160a 0x26a436389690ca2 0x137406084ef0a3e) (w 0x25a61c08fa9165e 0x7b40fb81eb1965 0x3ea620b83fe9803 0x34745fb84eb1d6d)) (q (w 0x262c39e8967147e 0x226448688e91f57 0x3eb64b489171222 0x34a44b1874f1e0d) (w 0x2bfc51f85291a3a 0x262c39e84dd1322 0x16a24b1c9a90eea 0x23a44548f43079a))) (q (q (w 0xa6c76982891132 0x3474294838d0532 0x262c39e890d147e 0x1ac436488030f46) (w 0xc1c57f89910816 0x1aaa454c9110c86 0xe34694868b1cee 0x1fc439e8a3f1a3a)) (q (w 0x22a4769c4eb1316 0x235444c890d11d2 0x22a61c089691f5a 0x77439d89670f11) (w 0x178a0eec75b0efa 0x10fc24c83a30756 0x1cf473c44999322 0x20bc7d545e39316)))))))))) (q (q (q (q (q (w 0x178c4218849106e 0x262c3f18f09024a 0x2e042cc82b68bc7 0xfdc24c84830bc6) (w 0x10fc10588a90012 0x78c4b342b79322 0x347475b4499952a 0x258a2f1c8a7071e)) (q (w 0xf342f184991162 0x2bfc06084c30726 0x26a43ba873d1322 0x1f8c784880314d6) (w 0x123c0ee44999316 0x145423682b70932 0x13dc57f85190a26 0x178a15bc8a90702))) (q (q (w 0xe4c1e68499876a 0x3c24289846d0986 0x1cf43f187750a32 0x262c4d48aff1322) (w 0xfec0ee477d8182 0x3e7c2898515091e 0x22a41c082b70efa 0x1df657e86aa856f)) (q (w 0x78c1cc858f1f55 0x3b4a4b3ca950c9a 0x25a649a88f51162 0x259c1cc858f0bc5) (w 0x2bf43be89690c9a 0x262c3f8873d09d6 0x144a2f1c80314d6 0x25a42f1846d177a)))) (q (q (q (w 0x4941fd87a48efb 0x3e6427786510a2e 0xada4b3c4dd0182 0x205215bc8a90efa) (w 0x294c111477d8896 0xf7e1ef81468447 0x12661c984990181 0x1dd478484c3079a)) (q (w 0x2bfc4c8873d0fc6 0x30426e898b1352 0x144c236848d0702 0x2dd24b4c8a9056e) (w 0x4b46d185870a7a 0x30424684d112ce 0x26a426e84ef0d8e 0x22a415b838115fe))) (q (q (w 0xf9a15bc9690a32 0x2fda01fc5dd007e 0x6243cc87890a62 0x21922eec17d030e) (w 0x377c3f68253166a 0x5340bd87998ac2 0x7740bb879892cf 0x1e662ee814d12ce)) (q (w 0x26ec328846d0bc5 0x61426e84ef029a 0x1db475e832c8bc7 0xe1418c81eb03ce) (w 0x13bc0608f990bc6 0x3eb42ee879909ba 0x9a44db45dd856e 0xd1430b8c568bc7))))) (q (q (q (q (w 0x2d041c6826905d2 0x1fc420587ed147e 0x2bfc4c88ddf0e7a 0x179c2b08fa71316) (w 0x2aa40a681dd02ee 0x7a428641dd8b12 0x30418c8f990ca2 0x2aa40ee84dd09de)) (q (w 0x18942ee83811f5a 0x7762c482b70416 0x199218cc2230659 0x258a277c0d901b6) (w 0x259c7d3875b0e76 0x30426e84f7029a 0x77432188a90702 0x5ec7c4450d856e))) (q (q (w 0x35541c28af903d6 0x22a4277850d091a 0x143615b81dd0b0e 0x263421f832f0631) (w 0x126463243199322 0x1464784850f1e7e 0x2bfc4b887730e8e 0x30426e88030d62)) (q (w 0x15341d18b448933 0x186424c848d0a1e 0x17c02e817b0c0a 0xadc2b083811802) (w 0x22a40ee850d0416 0x194433383188933 0x34c06d81870cc2 0xadc105849901b2)))) (q (q (q (w 0x220a0eec8a903ba 0x82e43c8d751a2a 0x3d2215bcaef0a89 0x1cc470c431988f2) (w 0x143609487cc8933 0x32fa2eec55b0181 0x21e239dc1c318aa 0xe143adc5570abe)) (q (w 0x22a62af887e8f33 0x2d242698483189d 0x259e2af888092c7 0x15bc22e855f1c1d) (w 0x14e41d388a90386 0x4bc0e188a912c6 0x157c44249698596 0xe141c08968931b))) (w 0x26ee2af882c92d3 0x258c29c83a718a9 0xb2c0e188a9025e 0x4b4c38512d2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(9,58492806812863092119915089178528981006),(19,1094501713648107550),(27,1121528814205984944),(31,596751179678757247349001887889),(32,435805674616520401644369838214),(34,247617326743437667335059791901),(50,5760867891106229318638368031113226),(53,71334740861516989502693515),(57,111611974123661),(61,123615100178945846850740230),(77,10604380303),(78,1504264404458881038),(96,14362820694),(120,465519862336850895076083253388),(121,116560246309013),(137,118477903405421912725274630),(142,6752197464743073595422),(167,123615100178952994481725446),(180,1683603422718953213516427619811334),(199,117660227911766),(204,62871116281940435107168392),(225,1835103),(238,74961887142613322434355294),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,227055258525727),(248,14905419600110310195234),(249,92918531571846),(250,95117554827398),(251,99515601338502),(258,194621209362531),(261,104580717454763506377408538),(262,13208413748962376736809),(267,10847144912192706764806),(271,100066833784966),(272,126456052383911),(273,1085493967993495686),(281,127243279689435022388150280),(300,10994736881380184383498),(305,102266125508746),(306,128654404575370),(321,1121528813870096557),(346,16107577488),(347,8966135556498762973388),(356,11289668611578937106450),(357,14362796127),(358,11289920815357093109778),(362,9187528014429429596364),(364,1099011913835569335),(367,837769598330101906),(368,1089973376620331187),(369,134704335896755),(370,1089973376620322962),(373,208913383727155),(374,3166841946426044148032764345832170247262806042),(376,15385107005820423782420),(379,118210789040295),(396,19109680895795185690677187267669344262),(398,837771247530205330),(399,136904768807138),(405,12685099164),(409,123617129618052973334986786),(420,614054529363309102598229131288),(429,136351858475181),(430,136351858475160),(431,21475295249),(437,544759813427198308464242081834),(446,51680737886233),(447,4243233078744483151910),(463,14794739153262386675778),(475,2028456387322249135360833805762570),(492,7490215850328657715346),(495,7416487435122425118868),(505,12175328519691929477130),(512,1053962723422060682),(519,12765583798204147130397),(525,8892398125847945208020),(531,9150422813659485626426),(532,74961665921321318558793817),(536,1089992620221554834),(538,117570471193471488694116358),(551,55616380669045303061651592),(554,13577312604388663763017),(558,1026944424327389329),(569,7017998479299053705291418459914246),(573,517970588104065111),(574,12470404365078758055954),(575,12470512451469814947858),(576,12470512453668838203410),(588,15385678985515638415391),(589,73148498570861901959028936),(597,6715331001493094449206),(599,136905372401833),(602,1117024664621293736),(607,29319919527921814218432543),(615,118211594076231),(620,9187577560622870315189),(624,1008923974476701785),(625,716156463526002742),(631,133605830647955),(633,2434136767347830231678982132613144),(636,247616723276773655335487995922),(646,1094495120404177043),(661,123314123386407213708361757),(663,128657490935875),(675,123160135155868),(676,62129655521372),(679,7785422939),(680,1504258906900848657),(681,1585333595798208585),(682,3579082725447916797974),(684,1288079525166702606),(686,1012721393541574235948121702410),(690,8892389092256384262289),(698,1013430876397363345),(703,194620672491619),(704,194621209395299),(705,16242262243),(707,15705358563),(708,16242229475),(709,1288077325875011610),(729,1044962122311188519),(737,1288077325875011598),(739,299615645683329272013247643682),(740,13282160193960348811304),(741,297137347494716228791800496162),(742,13282196226605859799080),(750,14362820703),(752,1026944424327315616),(753,2312442299146564760276648040136722),(754,1117024664621220008),(762,1630362445917413435),(779,277331515939561726010775109666),(782,1058458625931436205),(784,8892384613399460028624),(785,131957301805228),(808,7748470262960195641433),(822,549957784193497929607120731413282958934050),(823,1035951071812124711),(827,13724918087124272185396),(832,136355885498580),(833,134706416484532),(834,136355885252788),(841,931039717331005828323848421448),(845,1121530463808970936),(856,3539038),(857,14351864145614343323654),(858,508965587939622960),(859,14499438098204019736582),(860,14647012050793696149510),(861,14315123789751604543522),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,299615645609533272573484384273),(866,833265998635532440),(867,3514655),(868,3547451),(869,62129588387932),(870,3350793),(873,3481873),(875,14906410418417349042210),(876,3186971),(877,175929980821521),(878,3318043),(879,3350811),(881,3416349),(882,3514653),(883,3383583),(887,14765654111),(888,51683153895455),(889,14499591230488700059682),(890,157236270161951),(891,14794739135668052885538),(892,14499591248083033849922),(893,3187043),(894,990912324880752787),(895,3186983),(898,3186987),(899,100616858067082),(901,3221569574),(902,16616688732437931716369072554770653190),(903,9187577558973267345608),(904,2482270),(905,31133308234819710382112782),(906,4169432579003291844622),(907,3186995),(909,72846451628433328498606256),(910,3350835),(911,3285347),(912,8744526868602383892494),(913,131957301944492),(914,1121528813870399654),(916,1292563332980850710),(917,3547447),(918,8633787858466026315806),(919,3383611),(920,3416379),(921,1058470170803519626),(922,247607957051781775102520213519),(923,1094498968963309715),(924,25503309916),(925,616567288062735277546775576671),(931,3547457),(932,423369154989801494),(933,2028448957264014187361744988487686),(934,3318091),(935,3318099),(936,3318105),(937,14942313105852063088706),(938,15052993570294320398402),(939,3187019),(941,14631026783),(942,6491148533971281228049498232930344),(943,3023183),(944,1562807900677210182),(945,3481935),(946,3514703),(948,3187027),(950,711649014735487006),(952,3383639),(953,3449175),(954,3514711),(957,129206173704365),(958,837748702038335546),(959,2842945),(960,2842911),(961,60147527928094857838018574),(962,3514715),(964,1089951383434608754),(966,9187564043217656332380),(969,1099011914909311159),(970,1080944184179867760),(972,14631231583),(973,1116972981198831736),(976,3383655),(977,3449191),(978,684627416971264024),(985,3383659),(986,3416427),(987,35063092006408789804146738),(988,3481963),(990,1414162722278776874),(991,1085494518957547718),(992,277331515939597768003812868140),(993,71637378225854510466957447),(996,62129387061265),(997,122408203798455938494070850),(998,133605361377430),(1000,3121523),(1001,3416435),(1002,51681006338090),(1006,297140974714950986839901093940),(1008,2842718),(1010,36574286156395327020269648),(1011,3357699279667662995487),(1013,136904298660000),(1014,51681006272538),(1015,1612345848116207671),(1017,3121246),(1018,12322906983029065572432),(1022,7785513054),(1023,121506236194840),(1024,63778922938460),(1025,3440734),(1026,3473502),(1027,136905506611381),(1028,1657386792460812385),(1032,1414180314733232157),(1048,15369715807),(1064,1026919683100868776),(1079,58830046847058),(1094,819735405792378934),(1096,837749804301860922),(1097,9003105606939157643476),(1099,963869287847886934),(1101,707150362641645626),(1103,1008886590141939808),(1105,1085489020191482032),(1106,7822338331537795268742),(1108,15369224287),(1111,6308691985),(1113,3547184),(1115,282270278373146871828672757766),(1129,9150593984536695742522),(1152,123709018054801),(1166,1008905284121591904),(1192,133605361377478),(1193,1504264404458881094),(1194,196819561537603),(1195,196819561537571),(1196,2941249),(1197,2629919),(1198,1445707159513022486),(1199,2066283060626073108502),(1200,614090803521047489116298068010),(1201,8412701704141141098631),(1202,11437373169657520209951),(1203,126454441230431),(1204,1053962721609965663),(1205,25568935984),(1206,2941215),(1207,3468240113826888073230),(1208,3449209),(1209,8892393607397393498168),(1210,1445722008624889912),(1211,544999333566021680),(1212,175929444204561),(1213,8264979067335235330075),(1214,1094503917638443206),(1215,3383599),(1216,36574286124868479958515768),(1217,1585320401054597151),(1218,13872496542763753201752),(1219,2892063),(1220,508960090381082646),(1221,3383390),(1222,131951999451231),(1223,53332622934096),(1224,53332622901328),(1225,3481959),(1226,128108541436114),(1227,544992735825428536),(1228,614091710584585833374241325254),(1229,1445717609974202416),(1230,3547423),(1231,1360143716006101034),(1232,9039999100585275711690),(1233,508965585724514318),(1234,21475762232),(1235,8855419025868775497821),(1236,3506270),(1237,2482463),(1238,2621457),(1239,136905439977673),(1240,1360145915297792014),(1241,111225640025567413313937456),(1242,1094477525801844870),(1243,282280554095039643588122443794),(1244,1396182408629731366),(1245,86871619919896),(1246,117570471175457090184601610),(1247,58830180802610),(1248,1396217599444312114),(1249,118211527385238),(1250,126457864577158),(1251,3468204081731334258702),(1252,9187577560622870315190),(1253,2629947),(1254,32439351525418),(1255,230900663369742),(1256,423364755332448270),(1257,3121505),(1258,963850593868234838),(1259,123709823377559),(1260,3514721),(1261,62128917282872),(1262,53332421509168),(1263,2744414),(1264,132506252288160),(1265,3449143),(1266,2028404386284037923462673126735878),(1267,3121473),(1268,3121200),(1269,1085491219281461263),(1270,3383643),(1271,2842939),(1272,2580767),(1273,594245071879327059109264850984),(1274,2891824),(1275,14631485535),(1276,3481903),(1277,14942159955973921456143),(1278,1089990964712218714),(1279,9187564032779745624237),(1280,14362591327),(1281,3383607),(1282,66528238829624),(1283,247725470517501974),(1284,1116976274162892822),(1285,172635338530842),(1286,1292563883072208918),(1287,2810143),(1288,463919145969508377),(1289,1094498968695120058),(1290,28411823044005510452002830),(1291,136354072559711),(1292,463922442357047310),(1293,3547439),(1294,1117010367546572857),(1295,9150593984536427307062),(1296,53332153016342),(1297,3416445),(1298,517946396431818774),(1299,1117015865104793657),(1300,14315123807345938333762),(1301,16309330098),(1302,2892079),(1303,120410952876179),(1304,1094504467595583658),(1305,3221536782),(1306,3383631),(1307,2892111),(1308,3416411),(1309,2744607),(1310,9187528005075795230806),(1311,770096),(1312,13208413754460270542886),(1313,136350046027871),(1314,8929278060856559296542),(1315,8634085096041432768608),(1316,66196252509633430609363084),(1317,16309330130),(1318,3468204079532310970382),(1319,8892375605098747134086),(1320,118211795427475),(1321,132505111175335),(1322,8486340030308973068315),(1323,51679127060494),(1324,16711983288),(1325,3481969),(1326,123159933321309),(1327,129206173802669),(1328,172630506692634),(1329,463901551635865614),(1330,120410080493651),(1331,1121528814205796553),(1332,1058472916629209118),(1333,3449203),(1334,1026919682631098536),(1335,129207784546474),(1336,3383667),(1337,101716705247376),(1338,8302016734450257854619),(1339,3121208),(1340,3121515),(1341,287236849347453308771902996502),(1342,130307833036972),(1343,32439351525402),(1344,2029367051181713702926),(1345,68917073721255861844885649),(1346,2028404384168011861222355525255174),(1347,264949393987766173110248816646),(1348,1414162721943199783),(1349,1116979576859156510),(1350,1360145915297710094),(1351,3221569550),(1352,1085494517279621265),(1353,1360119526280503334),(1354,1666398390298755122),(1355,1008927826727501980),(1356,136349642858551),(1357,123709823328401),(1358,1117021362931564587),(1359,1121528814071316649),(1360,10604380175),(1361,126457193234599),(1362,1612345298024710199),(1363,3837386676579871416342),(1364,129207784136843),(1365,129207784038539),(1366,175929981067312),(1367,517946396499173402),(1368,13651108582383788974135),(1369,253974),(1370,30790016974870),(1371,1414193508872806426),(1372,916182623249445861704679702567),(1373,1008885488952279121),(1374,562165746292053944971454513336003915743298),(1375,8375664068916520566918),(1376,16107307057),(1377,208914793455708),(1378,24361402460),(1379,13208990287230585815110),(1380,1094495120404332698),(1381,1657386792460615728),(1382,1026944424931451080),(1383,120410617782426),(1384,8892357587952934846621),(1385,1085492869623087313),(1386,74962293209726508034818248),(1387,8412710711340396249223),(1388,1121529363693338836),(1389,16710967353),(1390,136905439903956),(1391,1049464071731683532),(1392,119858982019126),(1393,119856968753176),(1394,15101173920),(1395,15369683039),(1396,117657408626704),(1397,131955757547615),(1398,436900846807416861),(1399,133605831188693),(1400,1094498968963555482),(1401,16712106153),(1402,819734300642762767),(1403,1288077324264357913),(1405,508965588745044048),(1407,53332622934104),(1408,423388948615282714),(1409,1414162721943052317),(1410,53332421525578),(1411,247615514018863101733507317766),(1412,127007620407462),(1413,1099011915513651410),(1414,1053963273782313164),(1415,3984920108869878431818),(1416,1630365194696540234),(1417,109412682498185),(1418,1121528813870252208),(1419,1558304301049438237),(1420,10551960980964509982742),(1421,68916704768357243251392650),(1422,208915330392156),(1423,202317723697249),(1424,193521630584924),(1425,134156727762995),(1426,133604756594739),(1427,1657386792527921249),(1428,1950141655537868850),(1429,1085494518957400233),(1430,193522167455817),(1431,6510305368),(1432,423388396711567382),(1433,3407966),(1435,59379802374192),(1436,1121514518809747640),(1437,1121530463809020113),(1438,36271648796553706417479720),(1439,123709018022033),(1440,51681006338074),(1441,423370803921633306),(1442,126458267320520),(1443,2891832),(1444,14430126215),(1445,136905573720217),(1446,837768498281513018),(1447,136904768413865),(1448,4464634545523806421080),(1449,15906644173),(1450,8892389116998885998797),(1451,133605831123122),(1452,13208413754460270772294),(1453,129207784259659),(1454,136904701657257),(1455,9187577560622870356153),(1456,1121523315976364201),(1457,1121529913046130869),(1458,8966176093294126874824),(1459,1044962122311319752),(1460,136905574195431),(1461,1058469622188753101),(1462,1080992019110232231),(1463,25503375452),(1464,1121529911972389045),(1465,109416789780668749611425866),(1466,1117026313418997970),(1467,7302553858654636807934968194465862),(1468,29319919527915766031835153),(1469,986403780672577675),(1470,66528238829593),(1471,1062978719844090060),(1472,1085496168627699916),(1473,123709823754443),(1474,15101173963),(1475,1693481561117065304),(1476,27649802332),(1477,1121528814205984976),(1478,157232243359761),(1479,175929444196377),(1480,10551974509357457203214),(1481,3813882065300745560858799776979027927192846367),(1482,1121529914053157077),(1483,1914091971287842864),(1484,1058469622188712090),(1485,1085491220019650705),(1486,6308692016),(1487,51679127093270),(1488,12507189738243388162054),(1489,126039482614137331198418970),(1490,127006881423399),(1491,1657386792527462417),(1492,145657470096019569166547312004427082432546),(1493,75264524655623515829674192),(1494,120960977158227),(1495,990912328639324365),(1496,1094498419207758029),(1497,1040449725516931207),(1498,8966171583096624423116),(1499,27986403420),(1500,12322888963682014994439),(1501,8929282601847367581901),(1503,4169446097501708574802),(1504,770104),(1505,106394622693016218626695262),(1506,2351160),(1507,1711431086494081075),(1508,129207783759947),(1509,12281397278),(1510,797203662216323101),(1511,1080993118353596618),(1512,8966198612941531087050),(1513,14428987415),(1514,2434166482744992868098160277864488),(1515,66528171720760),(1516,2271889873848535090615370251567138),(1517,279807395206457740615961870370),(1518,1080963972637270070),(1519,120410079993883),(1520,14429634643),(1521,62129386946608),(1522,508963937866678320),(1523,1558295504352436253),(1524,14429085767),(1525,856755460423944312410004389962),(1526,1022603456381929454890251935818),(1527,282280555275775397087943393298),(1528,1378133375638200343),(1529,118211594150041),(1530,12766097270135124099163),(1531,66528171769948),(1532,14020070494803673833564),(1533,1089990971021230278),(1534,229256295506012),(1535,1085494518957662409),(1536,1117026308049682566),(1537,1121523315976626377),(1538,118210789040281),(1539,127008023060630),(1540,8966203116541158547657),(1541,132506990485703),(1542,132506990485680),(1543,118210788843673),(1544,2621617),(1545,1040455773166428295),(1546,21476352177),(1547,127008022667399),(1548,27985281116),(1549,74962366992199753001500882),(1550,1094504467595583690),(1551,1504253958830006342),(1552,8296332500252484392701897606357010),(1553,127558852821063),(1554,6937420966373282454330931436748870),(1555,1058466873409224843),(1556,1058466873409249419),(1557,916177787583101432530488442964),(1558,1085496717980950733),(1559,827043686533885362014318592070),(1560,62871706699349633019265160),(1561,14429634631),(1562,1630361895557636173),(1563,13318999609771288756258),(1564,8523422700980582105292),(1565,522470889397911640),(1566,8966104026352293486731),(1567,1058466873409495179),(1568,8670987649120252543115),(1569,1058470172011749515),(1570,127008761258150),(1571,136355885252797),(1572,8966180598543021744346),(1573,127008022642823),(1574,118210990096519),(1576,27649310768),(1577,1067478468093370536),(1578,1085492869623152852),(1580,25503178868),(1581,175929981542441),(1582,7708107967586952862389626926022690),(1583,299615645351238343489023918114),(1584,129758144315435),(1585,15100805213),(1587,1711434385029013561),(1588,2434178864865948503441732438204450),(1589,202317723664461),(1590,1089990971021205705),(1591,1085496168560730313),(1592,14429085719),(1593,1666466566462398514),(1594,120960977158219),(1595,73148646153823890047664332),(1596,202317723664401),(1597,2621625),(1598,21476876532),(1599,208928686153820),(1600,968361341193633816),(1601,1026942225773822109),(1602,136904768422005),(1603,127008022716551),(1604,454634856505791657618867499522093308493890),(1605,1292595222442418224),(1606,1044962122311057576),(1607,208923920154716),(1608,1121523866068074678),(1609,16712106041),(1610,12618090908207934595091),(1611,208914927550549),(1612,1121528812594897041),(1613,8670987640872774353051),(1614,127008022913159),(1615,1585320400987529296),(1616,1121529363693338845),(1617,9187568552323835527389),(1618,28723388447),(1619,8486529216131899162824),(1620,7785381944),(1621,1094495670428213395),(1622,136905372786914),(1623,136905439715529),(1624,62128917299291),(1625,1117026313418735794),(1626,522480785271013458),(1627,118208171548755),(1628,166029477363729),(1629,6752269527285920612497),(1630,97318256050320),(1631,75264561576132711257112776),(1632,1121529913650512103),(1633,8892393620597372199057),(1634,86441664356074460052430873),(1635,130306826453197),(1636,8855274911783164182555),(1637,1121529911972421813),(1638,126458267238483),(1639,53199119357155448965939336),(1640,9187573052624927908041),(1641,282282369181081190045405478946),(1642,1116992773615460380),(1643,8523422700980582056135),(1644,1103507267192979656),(1645,8412701696994047139994),(1646,1666395090622799925),(1647,15089945614031377539106),(1648,282280554205729115229634494482),(1649,133605092679827),(1650,1121529913046376658),(1651,123709756276893),(1652,133605092409491),(1653,1121529914053189863),(1654,1085495067505270953),(1655,1026942225236975816),(1656,1338782651207984607975840436797446),(1657,134156727894067),(1658,517946396499173398),(1659,1044962120432017543),(1660,136904701190297),(1661,508963939007823920),(1662,5903674262249538740366),(1663,28413151371721600143802394),(1664,6789217058629136621704),(1665,28411823044005510452027406),(1666,157236471259158),(1667,299616854756740847033538379810),(1668,104575551798932480008347677),(1669,9150688574425945243852),(1670,116009685147786),(1671,136351656902713),(1672,74960116147105199498666038),(1673,1094503917571096746),(1674,1558304301117038618),(1675,9150404769024406110233),(1676,1657386790648651824),(1677,123615100291544634567647238),(1678,21475827765),(1679,208928684867637),(1680,1747451634491203618),(1681,122407096840658888262115334),(1682,1026944424931295389),(1683,21475270681),(1684,1819509228529131554),(1685,819754099772031030),(1686,123709018071185),(1687,1630361895557619754),(1688,8670987648019666911370),(1689,601707171482019217629267410998),(1690,1121529913046163637),(1691,7708187195749282681807231766986832),(1692,1414189112973811741),(1693,1288079523287638030),(1694,1085491220019667089),(1695,1657454962584191024),(1696,616564261504849560192244039702),(1697,118210788909194),(1698,128452537784662598779461730),(1699,30239925411862),(1700,981870484633411611),(1701,247724370334785558),(1702,98416425255046),(1703,1117012562409168989),(1704,8966135548799832473746),(1705,208914994782253),(1706,1094498968963571890),(1707,1094498968963571893),(1708,73450582456316567458594962),(1709,127007620407335),(1710,62129588273200),(1711,62129588273169),(1712,1040455772025569414),(1713,1585320401457315869),(1714,6789122481387425939603),(1715,1630427866859126826),(1716,2454419179369628720769711974400034),(1717,255045873673483131460744527882),(1718,1085496717980573866),(1719,13651113095330943262802),(1720,129206173646957),(1721,15369437304),(1722,981871586695684126),(1723,9187293788211378331784),(1724,1878064824006098994),(1725,11437499272096421175334),(1726,29922832695026112912244742),(1727,8412728728488221343889),(1728,128107534688406),(1729,123709823377565),(1730,827016490277817630130642173966),(1731,5571340079414804471822),(1732,1089970077414260850),(1733,120406858768467),(1734,1562800753113382926),(1735,1035914781552861214),(1736,810742502202261534),(1737,130307833077932),(1738,1085496168627437740),(1739,69823878815973622005727400),(1740,1094503917571063974),(1741,1094503917638443174),(1742,1860043827621675046),(1743,995415378779332754),(1744,123159598211216),(1746,16616688715104353277841031299877453839),(1747,8892375604000980631728),(1748,175929981067281),(1749,1010189298781447905145468289090),(1750,1013429776415981724),(1751,8929278040516533821549),(1752,1089950282781990928),(1753,1013429777154179228),(1754,8486321992267675230262),(1755,1878133549724729436),(1756,121510666248348),(1757,7933045807683017572498),(1758,14630510679),(1759,1094498969366208720),(1760,1085494518957547689),(1761,8892141388778314014750),(1762,7416311777694326096017),(1763,12987624852548561412188),(1764,1085492868750647441),(1765,13208386729564038815782),(1766,7896026205551489368087),(1767,1825580289944514897476308764278790),(1768,1058471821681836236),(1769,15772459226),(1770,16175112368),(1771,1062978719843827884),(1772,9150666051479267508390),(1773,66497856761726133561598092),(1774,1080993118353195178),(1776,9150666047630171045977),(1777,1089988765688963158),(1778,6715326496793754263686),(1779,128103306305670),(1780,1715930288007405597),(1781,136355684065397),(1782,124806650757288),(1783,1026919682631073959),(1784,134706416476340),(1785,1089950282312196177),(1786,1090003059340124272),(1787,1116992770998689846),(1788,616568195199875894981846343880),(1789,13872496542763753201720),(1790,1099011914909573335),(1791,133605361377415),(1792,1012654900665982928595003260938),(1793,990912328102273181),(1794,1058466323049701515),(1795,208923920891996),(1796,1657452763560673297),(1797,136903225057464),(1798,7932924197298468274200),(1800,8965919312239735300122),(1801,111833718681875605451677746),(1802,1612345298024849446),(1803,1040418382992457758),(1805,1121521114201645228),(1806,16712007737),(1807,1094495120404078731),(1808,13651694059682874056786),(1809,62129386946577),(1810,86446239585475346231975950),(1811,9187564043226314096808),(1812,963853886832238615),(1813,1053944579600334891),(1814,9150593969141251276858),(1815,1035926881885814886),(1816,711654509138894875),(1817,7896044219949998620695),(1818,963870386016215063),(1819,8486186851288941322263),(1820,1117019163639873575),(1821,1094502817254269129),(1822,1094495120404390089),(1823,1094502817254269082),(1824,11437373169657520111647),(1825,968389380619190406),(1826,123155906297871),(1827,166037731803174),(1828,2621553),(1829,21475287065),(1830,11437247068317056942099),(1831,1010267275345448851108805279782),(1832,122105824769582096451960866),(1833,968367938397724810),(1834,9187311814154826997899),(1835,26390829457430),(1836,423369153378959377),(1837,172630506692658),(1838,517245814935963457858698799385641499369506),(1839,2040037),(1840,91282533493058972573630478),(1841,131953811923116),(1842,837769598330101899),(1843,66526762164272),(1844,118211594313875),(1845,1504258906229702670),(1846,123709018071193),(1847,8744693534779314937998),(1848,963857187447382031),(1849,1950125162796302374),(1850,3468177057934546747406),(1851,14942313113000029519938),(1853,62129588412464),(1854,15052993577442286829634),(1855,1044962122311319761),(1856,7896152330526620622934),(1857,7896048723000072126550),(1858,282280555275775397087943393307),(1859,56825417187140972093513867),(1860,1914089222441812010),(1861,2454451369437538270945343481118754),(1862,8560329705972183736487),(1863,299611716231644117206753935394),(1864,8966176092743229816966),(1865,6510018591),(1866,62128917299288),(1867,1098995969037090873),(1868,247607957051781775101647732742),(1869,123709823361177),(1870,1441284387480666168),(1871,75264229273503114548084790),(1872,1085496717511073962),(1873,1026944420837302417),(1874,136905372786805),(1875,1711504763773575276),(1876,132506251952273),(1877,8966135553199758000274),(1878,75264598474125008059506897),(1879,1026944424326987921),(1880,1044949476249239623),(1881,25503375581),(1882,136905372278937),(1884,9187564041576979701936),(1885,436900847009005597),(1887,175925551767569),(1888,3221569567),(1889,925790),(1890,132506251894929),(1891,66497856824778177679360139),(1892,108807751488355205152120872),(1893,132506251944081),(1894,891425031574052344718489354278),(1895,8892294512816187121750),(1896,487304290122605574901487157182466651111458),(1898,208914994700379),(1899,51679127060497),(1900,2028404385075001414370904277966858),(1901,1121529913113469112),(1902,1612345298024849463),(1903,1825580289944514910987658006249487),(1904,75264524660127115389788336),(1905,9187573052623585460403),(1906,9187527987483609186358),(1907,131951059804241),(1908,8412670170694258139277),(1909,100066161770511),(1910,539769060099315557196938428422),(1911,711652309847171095),(1912,1085496717980688557),(1913,157236001497113),(1914,136905573703833),(1915,8855256872091256086551),(1916,136129065544308750253478729796626371854365),(1917,344081),(1918,1116992772810154000),(1919,175938504933520),(1920,1085481873164558512),(1921,8855419025868774957083),(1922,98412599402522),(1924,206716307021912),(1925,8120942647),(1926,1116992773749981214),(1927,136905372786872),(1928,8043744286519219970071),(1929,1932094270001618958),(1930,436900847008981018),(1931,5903611203607747166289),(1932,6493974569610130817105),(1933,1103507265045233832),(1934,6863008500583537827867),(1935,66498483964537087903039633),(1936,55617266144289887205113992),(1937,6789217058629136621718),(1938,2434178864865653283477311055216692),(1939,66528037552183),(1940,2069053383902744706177133699153926),(1941,208928684998709),(1942,1053965465691201632),(1943,517965638153986074),(1944,136905506594969),(1945,1598832846787977250),(1946,7932523340643722059802),(1947,6973711525362110013470),(1948,64684505060910222651138134),(1949,9150404814659709632569),(1950,7859141725703172726934),(1952,1080962878159519856),(1953,539769061058762446553242501160),(1954,544750745893543643508466991252),(1955,122407096840672632358789126),(1957,1049464069583937707),(1958,13208386729564038815799),(1959,74962256293718160368271494),(1960,73450656238788712510881960),(1961,94909827478771122207686776),(1962,116005658132571),(1963,94909827478753528142594168),(1964,1080992565912535083),(1965,102265185058831),(1966,1711434386572533789),(1967,8670956114573656211590),(1968,9150269673679834308631),(1969,1080990361923018823),(1970,9150422813660022513722),(1971,1008927827197329617),(1972,1080949679992873053),(1973,8966131047949990625436),(1974,106394622792095407274704988),(1975,11142914404287569936422),(1976,51679596896267),(1977,1058470170803527819),(1978,74961924180243597642252408),(1979,1080950778497736734),(1980,8043618171433854951451),(1981,1855545175863590960),(1982,522479686363365468),(1983,1040455771018895529),(1984,8855401009271242760281),(1985,14020606479783776976986),(1986,7896044216647773003834),(1987,1026944420635943057),(1989,981886983817895994),(1990,7707602885632002750736850020007970),(1991,6272586617478584557643),(1992,1094495670428688586),(1993,1117026313419071698),(1994,58829979475999),(1995,72544220164500477556375686),(1996,120410953146515),(1997,166033839439910),(1998,203417369329699),(2000,1441283832355430512),(2001,66528171794523),(2002,66526963785815),(2004,121510666264714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12345b58a4b12c5 0xfd464d4af98386 0x70c45489631732 0x4bc4b48af90b12) (w 0x32741c283810596 0x24424b4c75b0596 0x16f463c4af98aae 0x25a61c2896895fb)) (q (w 0x206a59ac5571229 0x155c4fe4bbd8aae 0x313e2af876c93fb 0x38fc57886a116e9) (w 0xc9c2684c57891a 0x342a632c48d0cca 0xc8430286611672 0x143c29b83ad064e))) (q (q (w 0x13440f683fb1c3e 0x31942c38b6b19c6 0x70c165848d1496 0xd1c5f24c6592d2) (w 0x19e43874be58b7a 0xb6c24886649a17 0x319663287989b47 0x28047cc8969189d)) (q (w 0x2fa46b74ddf8eb6 0x1fc43d08a7116b2 0x143a5f4cbf90afa 0x157c5224e0f87ee) (w 0x18b43e287b31622 0x157c4414a458c1a 0x39e62af88869c33 0x143c538846d1add)))) (q (q (q (w 0x291431683e90f8a 0x386430685bd0cd2 0x120c5a24a459cf2 0x290c6578cbf1d6f) (w 0x70c2b7843f148a 0x28044c689671152 0x19a45f44a4598ca 0x1f5c710869c97d3)) (q (w 0x15f44c68d450642 0x259c70c8c651cf2 0x1a9c3e88d6e8faf 0x360423687d68fa3) (w 0x183465085bb132a 0x70c29b8539075a 0x14645f48a431152 0x38646328e79148a))) (q (q (w 0x1f5e5008967131a 0x31941fd85891881 0x32a2522cddf0fae 0x2f3c5224c41868e) (w 0x31942c487d707f6 0xaac6d847d79bbe 0x16f41a38be50d22 0x1f5e3eb875a948b)) (q (w 0x1f5a632ccaf08d5 0x166c31c47d7870a 0x31045214d458b32 0x26ec3308b390cce) (w 0x134409283270642 0x377e3ad82cb091a 0x29cc1ef80f30659 0x302c5278b810c36))))) (q (q (q (q (w 0x4940ec84d31b02 0x19a41118c410ffe 0x377c73c89af1486 0x14e41d687d70aee) (w 0x25a416588a90a6e 0x70c37785190a76 0xf741e340f38eb6 0xf7e2ab88d48447)) (q (w 0x2b4a079c38501e5 0x22a43ad8ddf9d6e 0x1f5c07984610596 0xa4a079c3850386) (w 0x157c43947d7853e 0x383e7078b0c9c43 0x39e44dd86691881 0xeec2698951024a))) (q (q (w 0x146429c8537075a 0x70c4548a430dde 0x3af61c282cb01e6 0xeec2ea89511941) (w 0x15bc29c8537075a 0x3cc0e18ebd1cbe 0x113440d42cb8596 0x1e6275ec6310aae)) (q (w 0x155c42d42cb8596 0x216e17b85b68f33 0x203a769c5d10776 0xfec2874f078abe) (w 0x3e646278f3f961a 0x1d6c1d685370906 0x118422d8a011152 0x3d2616589690386)))) (q (q (q (w 0xfec28a805d0c09 0x2b2c3188e190c16 0x3e643a18c4f14b6 0xb2c21f8969071e) (w 0x263414f875b1402 0xf8442d46319e92 0x14e429b83ad0776 0x2804454875b0c62)) (q (w 0xe1416580f30386 0x3cc2af887081e7 0x157e2dd85b28597 0x2c322d9ca770d51) (w 0x10fc6af4631975e 0x3c1c569898d1c32 0x2804318848308ba 0x25a637781c31152))) (q (q (w 0x312c1e0802b0b71 0x3cfc0698c4e8b73 0x2d242688a778a26 0x70c22d8ad30906) (w 0x29da5d7c8a91402 0x70c5a484d116d6 0x31841b54a779402 0xdae0e1841516a6)) (q (w 0x270a5b5c3390595 0x2a541d687d91652 0xdae33482c306d6 0x2d4c5cc83730c09) (w 0x273a594c1c3082a 0x16f4108869112e2 0x16dc4b38aa10542 0x258c1f083db1a1a)))))) (q (q (q (q (q (w 0x30fc6278b29075a 0x19a45b5836b1c42 0x26341658e791486 0x3c1c247846d175e) (w 0x25a453b848308ba 0x70c37788a91402 0x26ec1558a0692c7 0x38840ea80f50586)) (q (w 0x7a41b9818b1896 0x2e6465f860500ba 0x3194657841516a6 0x120c22e8f0712c6) (w 0x2ebc4c68a77091e 0x22a450081c30ae6 0x25a437782cb1cf2 0x13440698dba86e7))) (q (q (w 0x1d6a4b1c0f30a26 0x464627437386e6 0x17c6ff896309a2 0xdcc24685130a1e) (w 0x18c42b743739402 0x25a67778dcc92c7 0x258e0e1848d12c5 0x259a1b9c3730eb5)) (q (w 0x199c2ea860d0fa2 0x1a74350898d08da 0x2dac52189af1672 0xcbc73c83730a32) (w 0xc542af86909377 0x1fec3fb872b12e2 0x26342698bf901ea 0x14640e18c6f0776)))) (q (q (q (w 0x19a470c82cb06e6 0x14e44ca8b808abf 0x2e024e7c1c306e6 0x29c43f186910b76) (w 0x26344e7846d1ade 0x19a429c851917d2 0x38644b383730386 0x22a429b83ad0abe)) (q (w 0x273e0e183730a72 0x2dc503c297166d 0x76c1ac81ff00ea 0x14ec29c851901e6) (w 0xc01283730386 0x199c34e813d0262 0x259c236848f0fa2 0x36041f285df0c1a))) (q (q (w 0x2b644c685d5132a 0x15dc4e78a43135e 0x160c73c851901e6 0x14dc1d68e191376) (w 0xdcc0e185391152 0x17542c48bce80eb 0x26bc59c86a10a12 0x14e41d68b6b1486)) (q (w 0x22a40e183730a6e 0x87a2efc32f00ea 0x16dc1f38a530042 0x2e9434840218ba2) (w 0x29c439587e3062a 0x2f3c2bd864d0fb2 0x11b428480f50042 0x3cc1dd84cd09a6))))) (q (q (q (q (w 0xa5c4b586a68fa3 0x26546058a4f0c16 0x3a723ecc4cd1692 0x1d1c4b886910b76) (w 0x182c35387fb0fee 0x14643ec85090c02 0x14dc1d686690fa2 0xb2c0e185391152)) (q (w 0xebc55347d986e6 0x142426884cd01ea 0x16f41b982cb179e 0x259c2c487d9131a) (w 0x14e41d682cb0fa2 0x177c03a88a90a6e 0x39e41b981c30cd2 0x16242848bce8bbf))) (q (q (w 0x26bc56c85d5132a 0x14e41d685df1486 0x22a40e183730a6e 0x4f46dd407580ea) (w 0x35545ba80d51672 0xeb47b584d101e6 0x123452585370a72 0x177e0e183730a76)) (q (w 0x1a845218b6b166d 0x2b240698dbb027a 0x18fc30585f9052e 0x134428c80f31816) (w 0x161c29d8f6b1c76 0xeb44a883bb0bbe 0x70c1b985370a72 0x1f4603a848d1496)))) (q (q (q (w 0x1f8c1898b250d21 0x2d643d487a10e56 0x1f661658b6b0b7a 0xcbc3fbc6671951) (w 0x2ce44ddc69912d7 0x1f444c687d91486 0x3d428c85df0af6 0x259c1d78e3b09a2)) (q (w 0x14e41d689510776 0x292c0e183730a6e 0x157a03ac075091a 0x29ea2afce790b06) (w 0x16dc5e782070af6 0x11b416583730abe 0x157e73c8669099a 0x16245f48bcf1c31))) (q (q (w 0x142419c855f12ce 0x32bc26680f51486 0xb2c73c85191386 0xf6c1f08ad3131a) (w 0xdcc29b8539075a 0xb2e03a88a90386 0x123471e8a4b0759 0x14dc29c80750596)) (q (w 0x1d650081c306e6 0x2bbc5ba8cef179d 0xdce6fc870e8597 0x1d6a2afc1d51b71) (w 0x177e0de807580ea 0x37d4502475b8a2a 0x253404289a28fa3 0x1f664a4882911ca))))))) (q (q (q (q (q (q (w 0x22a6155844d17c9 0x233c46388131066 0x1d40e880f31196 0x27f450249678386) (w 0x268e10889b8931b 0x1d0c22682ab172d 0x273e502838d1b62 0x244a500cdeb1409)) (q (w 0x2cd43068a438aae 0x70c7368d0e949f 0x273a529c07501e6 0x1d40e88a051b5e) (w 0x1f463e88a058386 0x18342bf8c2b128d 0x28a42d986fb0ed2 0x29de2c886890b7a))) (q (q (w 0x36bc3348df30c59 0x23c453b4a7b8d22 0x26e615e89b894ef 0xaac4bc844d1335) (w 0x219c40688651337 0x2b660dd8512954f 0x16746fe8deb1951 0x14e429b83ad0b2e)) (q (w 0x294c0e186ef0a32 0x1a2463c8db0964b 0x1d40e889cf0b66 0x2b6426849cf8386) (w 0x16146794ad980ea 0x38457c868505e2 0x1a442e385bd05ce 0x14cc35288e91132)))) (q (q (q (w 0x171a594ca170a4e 0x155c63c88e91132 0x2cd450b86730cea 0xd41048232966f) (w 0x2264489861103e2 0x3cc57087530aae 0x32a42ca87410a5e 0xe3439f8a230d5a)) (q (w 0x7445de863d052e 0x293c30586750ce6 0x288c3568a430c1e 0x1ffc278838d0e7e) (w 0x32a43448075039e 0x70c2bb86ef0a32 0x285c0798ae10672 0x182c5278973164a))) (q (q (w 0xe3439f8a230d5a 0x285c0798ae10672 0xd63778519164a 0x182c6248ad5166d) (w 0x1d0c5118a5b0d5a 0xe346548bbd0e7e 0xce403a857703a2 0x146450b80f315c2)) (q (w 0x2c9441881c30dde 0x27f46544035806a 0x1bbc28c80350467 0x2c945708a170672) (w 0xe9c5da403581e6 0x27dc566856e8c1f 0xd60e1803515ce 0xe322adc55b031d))))) (q (q (q (q (w 0x70c0e786899a1e 0x24fa377c07501e6 0x33a24b9c8cb1346 0x2c9603a89a3824e) (w 0x30025b5cdb11951 0x7d47cb4b25964a 0x79c0f98dd8972f 0xeec0df84d2974b)) (q (w 0x2145314baf80ea 0x7445de80f315c2 0x245a531c1c300ea 0x298c57c45578aae) (w 0x294c2bb8baf176b 0x294e4fb81c3006a 0x1ad25f2c2531df5 0x24f45f4c44d0556))) (q (q (w 0x1aaa627c821127e 0x296c57e8c659bea 0xe4439f87431446 0x32fe5b5882895fb) (w 0x1d4679c1bf1b01 0x315c57e8b6a9adf 0x6f462787d91582 0x73c68781d10706)) (q (w 0x161c07981c300ea 0xd741d28d6f0c42 0x14640798075039e 0x294c0e1856f175e) (w 0x281c31f41bd806a 0x16243008bcf0c16 0x6fc26887cd0a12 0x1d40e78d0f1ade)))) (q (q (q (w 0x15bc5d7851901e6 0x294c0de80350386 0x6f60f68b96806b 0x15da3ecc185184d) (w 0x156a01ac1c3006a 0xe0c03a4a078706 0x1d40798a0694a7 0xaac5d34035806a)) (q (w 0x2da46248a4e940f 0x288c3568bb50c16 0x32a4333838d0e7e 0x73c57183370a32) (w 0x15bc03a80f315c2 0x156a57ec0350386 0x6fc1c180f30f9a 0x254257ecafd00ea))) (q (q (w 0x26ec3504b6b99ae 0x2bac2268e229377 0x2bcc362865e95d7 0xd6452c46c58d3a) (w 0x2fea52cc20303fa 0x15f42d284b1075e 0x293c6518af9168a 0x32842dd85571486)) (q (w 0x134a5cbc83113ee 0x6fc57c8dd70b5a 0xcdc4fb8a630706 0x73c3ff80f315c2) (w 0x7fc5cb81c300ea 0x2bcc35683590c16 0x199c3d08a230d3a 0xe34654873d0e7e)))))) (q (q (q (q (q (w 0x20c428c8db91942 0x3cc57083370396 0x70c03a81cf0ffe 0x32846798acc94c7) (w 0x1d40e78a6314b2 0x232a5cbc0f30386 0x2baa5d3c81318f2 0x2e5c5748acd135e)) (q (w 0x3cc52c8ca10b76 0x298c03a81cf03a2 0x15bc57e80350386 0x84438540358386) (w 0x237c56188e094b3 0x16c411a8a9e94c7 0x15da574ce270b9e 0x27f201ac1c3006a))) (q (q (w 0x3d46208d471646 0x12dc5f984d115c6 0x27dc03a83ad0962 0x14640798ae11062) (w 0x2bae50b8035083a 0x94c57c8d5b12bd 0x118459a86c30542 0x3d40e18463177a)) (q (w 0xcf401a89f71386 0xf7c57180f315c2 0x2bac1ed8a53181e 0xd452189f700ea) (w 0x288c56146c3942e 0x2cd4527862d0f8e 0x2d1434c8b690b76 0x10fc1d684b1096e)))) (q (q (q (w 0x107428c88311486 0x18b64fb86c3006a 0x293c35389e712f1 0x2ef434c832f0cce) (w 0x118c1f08e0b166a 0x1464361862d08c2 0x1342316c0350386 0xf7a361c48513ae)) (q (w 0x70a3e3cbe50706 0x321c03a495f8ae6 0x7443e38bbc92f3 0x70c2b980750386) (w 0x15ca316ca430c5a 0x1d40e187c7839e 0x279e2428b4493af 0xd643504a43972a))) (q (q (w 0x2da45ae85cf0cfe 0x5fc0c18794949f 0x60e692857282ff 0xaac01a843f1ab9) (w 0x2b4c241863095d7 0x18b401a856d15fb 0x383c5924b238386 0xd40e1856d091a)) (q (w 0x40403d4b978c5a 0x8c450480a501f2 0x1ebc2e48229054e 0x1a4429a87530eaa) (w 0x37d463284f109d2 0x288c4b886d30fa2 0x1bbc39f87410e86 0x23cc4988867108e))))) (q (q (q (q (w 0x2c8c465894d115a 0x73c68781cb087e 0x2e5c2cf80f300ea 0x1ee0e1803512f2) (w 0x74403d8afd1049 0x1d431680350ada 0x37fc5cb407b8386 0x11846ef42298c5a)) (q (w 0x2af2118c0350386 0x13a4654873d0a6a 0x37d4377857d09e2 0x211c4a5893f0fa2) (w 0x2534479893110ce 0x18b427b807b0462 0x73c68781cb097a 0x8a407981c300ea))) (q (q (w 0x1ec57e894480f7 0x70c31680350ada 0x8c6646892a80f7 0x29c43b58c2b0afa) (w 0x14d439e84f1073e 0x32a43778a010a66 0x24dc6f588611082 0x1664476893b125e)) (q (w 0x160c03d81fd0b1a 0x72c0e78d0f0452 0x13dc03a80f30386 0x18c203dc4bd0c5a) (w 0x70c71e848d159a 0x15ca114c62d006a 0x70c2308631959a 0x146465447d1806a)))) (q (q (q (w 0xce46fa895f12f3 0x3cc3e888cb129a 0x1f4603d862d0452 0x37f46f589790ae5) (w 0x7f42ce82011e76 0x1ec3e882030b2e 0x1ee31680f30386 0x251a3e8c3db0999)) (q (w 0x29da500c8271abe 0x1714309860d0a66 0x29ec50289cf163a 0x72c553862d09ee) (w 0x18940e1807503a2 0x25245758828939f 0xd421f8a01139e 0x1cfc511873d14e2))) (q (q (w 0x1d0c52d874112e2 0x73c0798d0f0dde 0x12f40e1807503a2 0x266c4a346ef80f6) (w 0x19a44a449cf904e 0x273c65f8ca91336 0x11741ed8c0f1a1e 0x70c28c8537159a)) (q (w 0x18b401a807501e6 0x1bbc4af822900f6 0x1edc11842298452 0x18341c188db0586) (w 0x24bc6fe8d890cd2 0x8042cc893b118a 0x80c2cb81fd0b3a 0x1d4079807b0452)))))))) (q (q (q (q (q (q (q (w 0x38f4657407b8c5a 0x70c72f8035159a 0x11ac52783ac8453 0x13440dd8511170a) (w 0x397c01a80f3168a 0x8a42b981d113ae 0x15ca0ddc1c300ea 0x397c1d684150eb6)) (q (w 0xd465781bb0906 0x18b411489630b06 0x3cc2ad81c300f6 0x6ee566860e80f7) (w 0x2d1203dca5300f5 0x31044fe82319616 0x118456984b1096e 0xd40e1851900f6))) (q (q (w 0x8c2288c83113ee 0x36b42a584b1096e 0x10740e1856d00f6 0x2be2118c9f7006a) (w 0xf6c5de897d1152 0x8c4692846307c2 0x20c403d80350386 0x14642888b350466)) (q (w 0x285c0798ae1067a 0x2b3471e855a8467 0x14460e1803501e6 0x165c2ce8dfd15cd) (w 0x37d44bc45118a22 0x70c29b8ad3129a 0x81c147462d806a 0x97c53682b5048e)))) (q (q (q (w 0x3bc12481e9060a 0x123c095860505ca 0x3cc26689c30a12 0xf84569807b00ea) (w 0x117456683e307b6 0x70c29d80350a6e 0xaac4bf8a5b1a7e 0xe3465f873d0e86)) (q (w 0xd421f845d0c5a 0x3cc1ae8d0f0a32 0x14dc340853b0656 0x37ac62040ef8386) (w 0x14442ee80ef1276 0x3be3ff82330a32 0xf8419b87f70d31 0xd428c82311a4a))) (q (q (w 0x3cc57088310386 0x134407a8a248463 0x155c63683ad0962 0x20c457083df0462) (w 0xd420e80f313ee 0x8c411485dc8463 0x3102077c7ff01de 0xaac75e8b29166e)) (q (w 0x20c401a8ad3166a 0x1d044b8873f00f6 0xcf41c6874314b6 0x1e640798ae1142e) (w 0x70c03a81d1177a 0x27dc03a81c30d86 0x3542114c1c30ae6 0x8a2118cb450b0a))))) (q (q (q (q (w 0x8a603a81c31b06 0x14d453884f91529 0x1cf407c84f10b26 0x28944c685b31882) (w 0xcf46de8799071a 0x2b842ab82c313fa 0x70c6c183df01e6 0x2b8c1148a1700ea)) (q (w 0xaec178422981de 0x16145ae40e181c2 0x3847a185bf15f2 0x14cc33d8359044a) (w 0x1a8434c85270d4a 0x16ec68c86151376 0x10fc71182ab1d7a 0x72c3cc807b006a))) (q (q (w 0x70c03a81d1177a 0xe343a18a5b0e7e 0x3cc5708ae3066e 0x11845218ad281c3) (w 0xd40e180e1166a 0x2ae2070c83113ee 0x134435f846d0f3e 0x4040ab81df11d2)) (q (w 0x35ec40880f501f2 0x155c1618cf5155e 0x280c3978a7101c2 0xcdc1c687990e7a) (w 0xf7c11485730396 0x70c57189f715c2 0x1ec2f3807501e6 0x37fc59240e181de)))) (q (q (q (w 0x156c03d8f9107f6 0x89607980ef01c2 0x3cc465836b1295 0xd403d81c315a6) (w 0x177c5cc83ac8453 0x120c03d81c3175e 0x29141b589408467 0x1d40e8843f0452)) (q (w 0x11b41c6874112e2 0xd456c82330906 0x194a114c07b0386 0x388c1618d7b0b42) (w 0x250c414894f129a 0x2b4c11989670452 0x10fc56c846d0906 0x8942ee80ef01c2))) (q (q (w 0x70c01a807503a2 0xe3439e8a711406 0x29a114c0f31a1e 0xc541518271026e) (w 0x15fc52285a10f82 0x1a4437d87691856 0x25c436984111452 0x13a42788a0314e2)) (q (w 0x1d043a18ca90b66 0xe343348bd70e7a 0x2364468881511c6 0x10fc11488e51172) (w 0x13dc03d85e7006a 0x8942ee84bd01c2 0x1d40e880f31a1e 0x3bc0e185730386)))))) (q (q (q (q (q (w 0x1d540ab86be814f 0x104407c810114fe 0x33d443084e909e2 0x72c5be8ca90b66) (w 0x22842c680750386 0x3cc46282c311da 0x37ac46d89370ae6 0x70c68780a71276)) (q (w 0x29e077822501e6 0x29c40a68bad1529 0x343c1c6873d14fe 0x3cc41982c31096) (w 0x89405388351092 0x15ca053c0ef01c2 0x156c0e1848d15b2 0x3ce07080ef01e6))) (q (q (w 0x2b6411984830e75 0x70c01a8573195e 0x29c0798e5f0bba 0x1d41c180ef01c2) (w 0x38616f8cb2814f 0x2b4c2b984b117e5 0x70c03a81cf006a 0x270c24285e081df)) (q (w 0x20c40e7803517e6 0x1d44fb811f0386 0x2b94541846a81e7 0x47c07780f318da) (w 0x73c01a89f71062 0x3be0e18075014e 0x1802079c9d7014d 0x142456685970b36)))) (q (q (q (w 0x47c0798bf31386 0x29c01a80750386 0x294c07785dd00f6 0x1d673388c8806b) (w 0x235446f87611a29 0x29e20b83fc80f7 0x1cbc4d880751ea5 0xd41c4873d12fe)) (q (w 0x22e473388e480eb 0x244a03ac03500ea 0xa7403a40ef9f06 0x140c07740759a1e) (w 0x3ce01a8a231472 0x134a09bc0351e19 0x1ea0abc029004a 0x21cc46a885502aa))) (q (q (w 0x295c041881a80f7 0x220a0e1c0351662 0x140a112c87910de 0x892114c03502c6) (w 0x133407a846d0386 0x188469283dd1b02 0x14642b681d71a8a 0x20c6c68d148387)) (q (w 0x24bc40f816307da 0x2b4c233890f10fe 0x15da119c035087e 0x150428c82330386) (w 0x230473389268387 0xe3c3a289d91786 0x36dc39f4233806a 0x343c119838d052e))))) (q (q (q (q (w 0x9c60ab83c68467 0x286215acda11ecd 0x220c464893d0126 0x2f8407942e5806a) (w 0x5745f740f381ea 0xd40ac8cfe85e3 0xd7601a86ca8657 0x298a1b5c03515fd)) (q (w 0xe2646f88551bd2 0xf7e69281cb13c1 0xf8e01a8f051c21 0x16142118aef0a95) (w 0x359c6a843fd9892 0x21bc599846d0f6a 0xd41b083ed04a6 0x13a60ac83e288d7))) (q (q (w 0x11ae1c2846b10ca 0x94c1958efb1019 0x146423544f187da 0x13e678588be88d7) (w 0xd42358919070a 0x34243bf89ac88d7 0xd427888651046 0x244c5f2881a89e3)) (q (w 0x2d1423684f10a23 0x2b4c6d98bab03a2 0x14642358e5f1486 0x3652235cdb91346) (w 0x8042cc84670562 0x72c1ef857703fa 0x176c65e42b188d6 0x2d5456a86050c7a)))) (q (q (q (w 0x7441d48b53082e 0x12c46d9854b0ada 0x11ae6dc83fd168a 0x80c2cb8e5f01c1) (w 0xac41c2846b07be 0xf8a070c3611346 0xac607085191c62 0x24c53089f11c49)) (q (w 0x21e448980351a92 0xe1a158c0e10562 0x9cc34e8ded069a 0x181431e85db0caa) (w 0x105c5aa8ad50c02 0x152c2b683a916a6 0xff45a284b11b66 0x3841b08db90562))) (q (q (w 0x392c07e895c84e7 0x58c1f142b1806a 0x14ce2cb8dd089e3 0xd4407829d147d) (w 0x1cc45058ba28aaf 0x155c0b186f50dd2 0x1ce4605455b806a 0x3d439f84d31446)) (q (w 0x21e440d8ed7135a 0x27840eb85190ab6 0xd42a185331a4a 0x38613980e10386) (w 0x7d20e1c035147d 0x29f456b8e6f012a 0x1512139c63d0846 0x27a22adc3a10746))))))) (q (q (q (q (q (q (w 0x18f42b6c6ab052e 0x151436284230cce 0x13445d584b10b0e 0x35141c281bf0466) (w 0x72415a81c70a32 0x17d2119c0e10a8e 0x18f4411860b158a 0x14440e18297053a)) (q (w 0x3a1a15ac519056a 0x7b40e082df05ea 0x12dc57784d10cc2 0x151456b84b10972) (w 0x151c6ea8273083a 0x9ce1c289a30ab6 0x9cc25cc2970385 0x8cc1b080e1056a))) (q (q (w 0x9ce33d8b688467 0x8c215ac46d1609 0x12e431e42319346 0x1514288c41d0846) (w 0xe1411884b10b1b 0x8cc070855b06c2 0x8ce7aa8b448463 0x16322d0c7811a29)) (q (w 0x3a3a2c6c58715de 0x21b444481c30536 0xd443d887d10ea 0x126624c86e88b7f) (w 0x16fc7ca86f51242 0x177e6a28bab0bbb 0x10742a28b950bb9 0x163411880e10bbe)))) (q (q (q (w 0x288c633458d81c2 0xd45998aff1d26 0xa5c1298ec08bbb 0x84438882948bbf) (w 0x177c31e45e1806a 0x2bbc2a2841d0846 0x177448c878d0b0e 0x163448588791226)) (q (w 0xd407082310a32 0x161421182b68b1b 0x282c33042b79892 0x1fec25884b70d92) (w 0x182c21186ad0a8a 0x347c3ee45df8a32 0x288c2548441088a 0x153c597898f0e8e))) (q (q (w 0x17d601a86b11666 0x18f42ed861b1b21 0x1a1c2fa46218c7e 0x146443d88750b7e) (w 0x7bc39e45bf8c86 0x18b614b838f03df 0x1514340c4b11689 0x156c316863d083a)) (q (w 0x16fc0b185df01c2 0x3842c682b70462 0x288c1978e068b1b 0x16fe01a8b331d26) (w 0x24622efc41d1145 0x242c43c85dd0b7e 0x38411885190b1a 0x8c62bd8f9281c3))))) (q (q (q (q (w 0x16365d58b951ecd 0x16fe20e842315a9 0x18b620b877b0bbd 0x2d3a352c5bf0a89) (w 0x2b0451f46c38bb6 0x25445246c5806a 0x134c0e28c4b0776 0x335408f85410a86)) (q (w 0x1b140e883851a1e 0x5343588747071a 0x146407083e302b2 0x2192377c0351346) (w 0x220a388c86706ba 0x1464377888506ba 0x292c61c46ef81c2 0x1cee01a8bbe8e5f))) (q (q (w 0x13c628c84f10ddd 0x252469283cb18b9 0x24bc455892d128a 0x1404388839507da) (w 0x1d1c51c8a2302b2 0x14643588b3307c6 0x2bbc5ba846d006a 0x13c607084f10b0e)) (q (w 0x13c4077c7f301dd 0x13c601a80e10a32 0x25144a4855318b9 0x1ab42c989211156) (w 0x25345f98fa08ddf 0x21bc306846d110a 0x58c29786ad0dde 0xf8c3a38a2313b2)))) (q (q (q (w 0xd43588b331352 0x146427880ef0a32 0x2faa077c03501c2 0x9bc3e08409081a) (w 0xe1446583390716 0xf2c0b18673110a 0x34941f186ad0d56 0x179c49988f310ce)) (q (w 0x1d1c28c84e901de 0x2ccc5118a390d62 0xd407089a90eca 0x214c10a8d7c8813) (w 0xecc1c285a50b52 0x59471886150cea 0x1aac62e85bd02ce 0x316c43183e30d5a))) (q (q (w 0xff442f884f10ae 0x1d1c28c84e901de 0x1e8c5998a230d62 0x59601a84091006) (w 0x229c69283cb17b5 0x2d620b3c92b11de 0x1b041d9879f0b02 0x16f44ab895518ba)) (q (w 0x164c28c8c5b02ce 0x19d43398c490c2a 0x146435686ab0c16 0x1ac43a385e70c86) (w 0x200c3d18b331446 0x2fd45e84167806a 0x3ba206c0351836 0x5960b2840902ce)))))) (q (q (q (q (q (w 0x72c0b3c4630aed 0x8bc7a38e508813 0x113463c8bb90716 0x222420488290556) (w 0x10340b186151286 0x150c1f186ad0d56 0x25344358d250a82 0x24ec45a88f71272)) (q (w 0x288c3b287c502ca 0x262c27487471472 0x14643588b331352 0x59601a80e101de) (w 0x71c26982710389 0x9c64428fa1023e 0x229c204c5531a0d 0x854520440d923e))) (q (q (w 0x154c1d98f471182 0x16f44ab8d0703e2 0x11b42808395081a 0x19d42c98385168a) (w 0x1022206c0350c2a 0x103443d887510da 0x58c1388c5b02c6 0xf8c35686ab029a)) (q (w 0x288c51c86b10e8e 0x1e8c4d489d91666 0x32c2138c0351006 0x9c4493894d006a) (w 0x5942a3855b056e 0x59607780e10a32 0x24443a683b3185d 0x185433a8c4903e2)))) (q (q (q (w 0x1aac1cd84470c16 0x1d9462d8c5d0d5a 0x2ccc4d487471446 0x23a42f385190d62) (w 0x245401a8899121a 0x59407080ef1232 0x397c16a869881c3 0x323a077c5410a86)) (q (w 0x59601a8b331446 0xc72070c0e10a32 0x397c387427181aa 0x1a642d6865c85ab) (w 0xf8e07e8988863b 0x12dc204c31d0999 0x1d1c724440d8962 0x19ce01a898e89e3))) (q (q (w 0x59a377c03517d9 0x3cb4491470f83ae 0x1d6e1c288c08e23 0x2c423b0c4491229) (w 0xbdc010477f87da 0x118c59f47818b6e 0x1ede01a898a8f33 0x165c0fe85991919)) (q (w 0x354406a86648fe7 0xd0435d47f789a2 0x207e0978c4c8fff 0x3114269802b1ac1) (w 0x24ba418c5850776 0xe42430ca4b1eaa 0x14442a548a19a1e 0x205404280748a23))))) (q (q (q (q (w 0x18ea03ac1310706 0x18c03b828504fa 0x1ec1b8836f0136 0x10fc233807517e6) (w 0xebc2d68b81064e 0x13345a28d4d01aa 0x2bbc56b866109a2 0xeac1d384b1096e)) (q (w 0x36e407085190a22 0x1dfa03ac547014e 0x11b43d98b750af6 0x2384531873b0fe2) (w 0xd45e0407791be 0xe04142cd0f00f7 0x1d428c80e100ee 0xc9e437886480ef))) (q (q (w 0x1d403b81d90d89 0x3cc5cf40778a8e 0x2192079c0351666 0x3cc78181550d96) (w 0x36ca079c035026e 0x2dca03bc54700ee 0x3df443787b50cce 0x2b0a288c3ed1666)) (q (w 0x2384365c77f14f2 0xe0c07948a391be 0x2bbc2bd88a305b2 0x1d403b84b1096e) (w 0x329a03ac0e10a32 0x22e203bcdd30b7e 0xd407083851e4e 0x21cc3f08be681e7)))) (q (q (q (w 0x36e45a2846d01e6 0xd4070885507fa 0x1dc07088e511c2 0x3ce6dc807507fa) (w 0xd435887471141 0x73c0e88ac10702 0x2b04630829085b3 0x286c34481d91542)) (q (w 0x108c20b86b10e8e 0x152c16c8381006a 0x1a0407980770a8e 0x36cc6dc807507fa) (w 0x36e42a383fd0d02 0xe0427c407580ea 0x38446a80351232 0xd4288407580ea))) (q (q (w 0x28e45f3832680ef 0x3ce01a82251666 0x25fc22682a11ef5 0xa8648a8f6f1036) (w 0x27b43a387f118fd 0x237c1f685010f0e 0x3ca16cc03511aa 0x3ce5a2846d0706)) (q (w 0xe340ec83371075 0x262c14e873d1036 0x36cc07988bf147e 0xb641c080351486) (w 0x2b4c5d58b4508da 0x14640708a431cbe 0x3ce6dc854700ea 0xfb44328be71105))))))))) (q (q (q (q (q (q (q (q (w 0x21ca16cc0350a02 0x2fa440a43278712 0x1a621c4c8df11c2 0x199c41189451c12) (w 0x296c28086ab07da 0x1cfc3a189ed1446 0x13e601a838f0e7a 0xe260e883830711)) (q (w 0x1024288cbb70e7d 0x2b0427c846d071e 0x211c19b88ca89f3 0x1022344ce49071a) (w 0xb64355846d0cce 0x1cf439f89ed1446 0x13e40ec83810d12 0x38428c8389064e))) (q (q (w 0xc9e2a3807501e6 0x13e6489835d1229 0xc9e0798519064e 0x28e4344c0351665) (w 0x11b41c482d90fc3 0x146419384f9168a 0x3cc2a38db901c2 0x397c2068d0a864f)) (q (w 0xe241938db28713 0x151c03a8db901e6 0x220452c887081e7 0x24c0aa89c6864f) (w 0x1782193c035064e 0x214c43183898126 0x28ca193c327109a 0x22fc049840d8422)))) (q (q (q (w 0x386c193891110f2 0x195414b877b0d3a 0x181430085df0492 0x397c5a28cef08d6) (w 0xff4340854b0846 0x151c03a8db901e6 0x20841088812864f 0x13e64d082d488d7)) (q (w 0x33bc2a58423064e 0x3cc1fe8b450d02 0x1d66dc80751cbe 0x36ea079c44b16f1) (w 0x397c2c643279cd2 0xd44c7887a87fb 0x163607e8ab28a97 0x3454024807f02d1))) (q (q (w 0x28d44f684390a02 0xfb422585690f16 0xd4079407f806a 0x2fbc0ae8d1481e7) (w 0x139427587850882 0x2cbc652898f10de 0x1fc4074169806a 0x1fe441887510da)) (q (w 0x89410584e51d09 0x3492105c88910fa 0xe043f9486598de 0x15042a18c6f075a) (w 0x38b465b886e9147 0x16840da48a591be 0xabc5a645a1806a 0x5a443948a9855a))))) (q (q (q (q (w 0x146425e88e5114a 0x235c46f88d90c86 0x38403a88db10ca 0x38446d886507fa) (w 0x347c74c416980ea 0x1cf4065810b02c2 0x21bc55985a11446 0x24c7338b331316)) (q (w 0x2484493887b1182 0xd448d88eb113a 0x82e51c820a8b43 0x11042228aff1666) (w 0x133a2a5c0350a96 0xfb4437843d08da 0x13945f744cf806a 0x24b44a48d69114b))) (q (q (w 0x6d40ae84cf1156 0x11043b186c701ea 0x26a4559852f07a6 0x12f457f898f100a) (w 0x23b601a80930c86 0x1344269846d0f05 0x23b42a54783806a 0xe0c2d08643097a)) (q (w 0x146403a81691146 0x13ac220820a8b43 0x222457f898f1666 0xe042d0420b806a) (w 0x5a445183fd02d2 0x347c7a1416980ea 0x13ac2208a230e7a 0x262c14d829909ca)))) (q (q (q (w 0x399c57f898f1666 0xe0401a8919117e 0x219448583fd11aa 0x38428c8169121e) (w 0x21bc46f416980ea 0x1686437892087fb 0x343c457886f1045 0x27840ea81d7006a)) (q (w 0x1d41c088611a4a 0x2bbc5ba846d07fa 0x146407081690b0e 0x89447685a090c3) (w 0xe0c2c38b7508da 0x2dd423683fd10c2 0x161c57780e10a32 0x3d472c486182d2))) (q (q (w 0x20543c18865865e 0x75c4398f5b0d42 0x2b4c2bb83df0bb2 0xd446d85191a4a) (w 0x146446885f49147 0x237c1f688a311ae 0x2bbc03a80e10c86 0x218434381690b0e)) (q (w 0x2b4c2ec8b808beb 0x228e2a18e5f1a4a 0x1682476c3830be9 0x14476c45a1999a) (w 0x22ac49688c905ca 0x21bc58285031566 0x2d1468f846d044a 0x14bc51c8a230e7a)))))) (q (q (q (q (q (w 0x168401a8b331316 0x2184451855b0a32 0x5a42c38aef00ea 0x14be2fa838111da) (w 0x6d4082810b1b9d 0x21e40498f711566 0x8444d486c70706 0x235444c88e9031a)) (q (w 0xe0445f45a1806a 0x14bc46a89110b42 0x5a603a80e102d2 0x14be2a085430e5d) (w 0x1f143f88d371011 0x18343dd87b313b2 0x1dfa2fac0350892 0x14bc46b85f50462))) (q (q (w 0x2384472873b08da 0x3142118c51911be 0x3c9c4a245f5853e 0x146443789491192) (w 0x14bc1c0803508da 0x1cee0ba81ec8a5f 0x12f4559854b10f5 0x1dc491454b8c86)) (q (w 0x133c4a247b39242 0x3d404987630892 0x152c1058805131e 0x146425e83830f66) (w 0x5a4118852f0c86 0x82e01a80e100ea 0x3492118c4491289 0x1cbc72f86551806)))) (q (q (q (w 0x3be2a0854301de 0x133e49086cb1245 0x14be3328b491369 0x152e14f84490d69) (w 0x1ad646f88e111ae 0x240ba826506e9 0x1b2e6f68cf91b76 0x4ec08c8abf0349)) (q (w 0x1b2c0fc8359027a 0x12dc32b8545084a 0x16b41c184090d42 0x13445a484cd0702) (w 0x1d407786b51996 0x82c28c80e102d2 0x195e0bc873a8813 0x10f421d83ed0461))) (q (q (w 0x39542694231806a 0x2bcc34e85ad1bda 0xdd41c1825b0d32 0x21ea32bc65703da) (w 0x2a844ce81b500fe 0x65428180b50f0e 0xd40c68519029a 0x1a740ff83588d97)) (q (w 0x1b2c1ba826515e6 0x312c0ab8123003e 0x195c1c08003190e 0x19542a2841d084a) (w 0x11b424884b10cb6 0x82c07786b50812 0x1464070816900ea 0x2a844b7807e803f))))) (q (q (q (q (w 0x107407a80bd1582 0x398c120854509a2 0x1a8425b8655065e 0x15ec26780e115e6) (w 0x6341c180350a32 0x146407086b50bae 0xddc6f6819d0346 0x3bc35a801f06f2)) (q (w 0x1464070816900ea 0x1bbc3e2401f8416 0xfb414f84491596 0x1fe46f88e111ae) (w 0xebc317875f0879 0x24c18f8d610b76 0x21ec38883ed053e 0x55e01a89211246))) (q (q (w 0x5d43ca829f19f5 0x7a41ba417582f2 0x68e29789b50922 0x18c03c89df0461) (w 0x5d40d1800b04b6 0x35845ae85bb075e 0x10941c18157063e 0x1464077807f1a6a)) (q (w 0xe042dc80350752 0x55e28c80ef00fe 0x1a5c0a283e30f49 0x2c7a0800d1a56) (w 0x197c265891d1e6e 0xdb46b08b5d0cca 0xde469a8383063e 0x175c2da41758702)))) (q (q (q (w 0xc1e080071a86 0x6841bc819d02ea 0x1fc69a83a902ae 0x3412003c51901de) (w 0x232c442884701fa 0x1c2a2407f806a 0x82c077801f15de 0x5a4053807501c2)) (q (w 0xe0479388be800f 0x235448a80351232 0x3bc2a4890a803f 0x244c48a860d003e) (w 0x1d40708519000e 0x14641fe400782d2 0xb9414f8944803f 0x14641c0886f014f))) (q (q (w 0x2dd4236801f0706 0x5a4003858715de 0x286445f401f81c2 0x21e41c08093053e) (w 0xd448889150706 0x5a4070801f11aa 0x146403b401f800e 0x341203bc8e111be)) (q (w 0x1e1c3c1899d01ea 0xd411285010126 0x5d61ed857682af 0x199419384cd03aa) (w 0x29c1f6815708da 0x397c69285870706 0x1c00f80e100ee 0xe0428c807502d2))))))) (q (q (q (q (q (q (w 0x7e0b480e100ee 0x14641c18233014d 0x7c2ad80e100ee 0x1dc1c08169000e) (w 0x21e200fc0e102d2 0x22fc1c18a190126 0x235414f80350702 0x7c48a891101c2)) (q (w 0x1b6a003c169000e 0x262c41a88150e7a 0x23944f081d503ae 0x317c470401f806a) (w 0x146469283cb003e 0x236444788db00ea 0xd407088e511a2 0x1de2bd8732803f))) (q (q (w 0xebc1e385ab0006 0x236c5a284d319de 0xc5407a87a30ab6 0x278c19c88dd0422) (w 0x1c00f82b71006 0x22e401a80e111ca 0xbc46b440a781c2 0x2bfc79a844109ca)) (q (w 0x12f41c28873131e 0x154c46888d9111e 0x239428c89a913b2 0x235c32180a7006a) (w 0x140200fc01f01c2 0xc9c236865b16b6 0x2aca053c03506ea 0x22bc40788131c6e)))) (q (q (q (w 0x29c12482951a1e 0x2ccc4028a3913f2 0x7540eb80351542 0x20c44f08a75033a) (w 0xe046928ad30706 0x7c00385190a66 0x29e03a85430a82 0x16143f988310595)) (q (w 0x2b047c3884682af 0x24c18a8a1901fa 0x232c44283390422 0x2e9a0b4c035127e) (w 0x22844638f870b7a 0x262c3e2873d1e4e 0x278c0b48035053e 0x1f5a0b4c0351006))) (q (q (w 0x22244a68e390126 0xd440289f902d2 0x29c0ab801f0706 0x1c2998075000e) (w 0x7c1c080750a86 0x156c34086a4814f 0x55e00380a7056e 0xc441088e371101)) (q (w 0xd440189e30e92 0x20cc68b8afe82d3 0xd468781691182 0x232c59088c082d3) (w 0x82e17588b68347 0xd45998a2302d2 0x1441ca820a82d3 0xd44c585f48417))))) (q (q (q (q (w 0x25cc132c3390467 0x134c1d789610416 0x14400881691ca6 0x140428181bd072a) (w 0x190c5a2846d0922 0x278c5998a231472 0x26a44ec81a31006 0x15ec13080350492)) (q (w 0xe0c28c82cb0c0a 0x1a042a28423082e 0xadc2ad801f01c2 0x55e0538157000e) (w 0x5a61d483ab0a89 0x29c0b4838102ad 0x3054350401f803e 0x29e72f85d91d72))) (q (q (w 0x2140e581671029 0x238414f8a191eb6 0x22e43588747014e 0x3bc07088dd006a) (w 0x29e03a8e5f1a4a 0x1a840eb861b14e5 0x17644f08a671d72 0x2ce20abce5f15a6)) (q (w 0x1cf41c8832f1db6 0xa441ff897f179e 0x2b04550824904c2 0x6740ca81d706ea) (w 0xde41ba41678a86 0xffc311827902f2 0x133432a8bcf16fe 0x15dc1f083db0d32)))) (q (q (q (w 0x55c1c1854302ce 0x29c2a08e5f1a4a 0x5d20b3c075000e 0x3b8c19384cd0abe) (w 0x397c692838302ce 0x1d4003801f014e 0x270c1978d86814f 0x3e3a0b3c0351c16)) (q (w 0xc845a6878304be 0x1f242dd86a1169e 0x66c0eb88150136 0xa7c0b3857714ea) (w 0x150428c815711c2 0x207c44888070a86 0x1c7ad88731a4a 0x338c03a8e5f070a))) (q (q (w 0xd4070801f014e 0x391a04dc0a70702 0x108c2ef8605052e 0x13e45a240a7882e) (w 0x108c10880a702cf 0x1ac450d88dd082e 0x151400f80e11172 0x156c00382b70d02)) (q (w 0x2e72053c0350136 0x1a740bac035065e 0xa5c2ed8a6d0cf6 0x177c31c861d0c0a) (w 0x105c211841d02d2 0x84446541698a8a 0x195416a4179927e 0x5a40b34195968a)))))) (q (q (q (q (q (w 0x29c20b8423003e 0x156c15b86810a8a 0xb52053c0070136 0x59e2ad8545096e) (w 0x1dec2ed88071699 0x108c20b85df0c72 0x3843408545083a 0x26c15b855b003e)) (q (w 0x2c820b4c007014e 0x3d6c1248291145a 0x14640ca83850c0e 0x108c20b88e1053e) (w 0x38446b816902ce 0x1c15b855b003e 0x29c1c0809b014e 0x206c07e8e58803f))) (q (q (w 0x7540eb88791076 0x243c69289e107be 0x1c3c150409b806a 0x84404d89150b7a) (w 0x1d469288311222 0x22fc19c890f000e 0x276c48a409b803e 0x146434085450b7e)) (q (w 0x1c15b855b121e 0xce404d801f1216 0x26e00f8919117e 0x382c4e188651035) (w 0x29e01a890f08ba 0x15dc0ea8b8f1075 0xa4c4bf873d014e 0x245443c829f0126)))) (q (q (q (w 0x24440ab82110706 0x1d42a080ef1a4a 0x38446a890f000e 0x26e00f809b117e) (w 0x26c15b85a11221 0x22fc070800700ea 0x38446a8381003e 0xd44014007803e)) (q (w 0xd45068d04803f 0x26e2318d2c80eb 0x2c02053c0351ccd 0x1a0424d40e1806a) (w 0x6ca077c007168a 0xd40db4157806a 0x5a601a84c282cf 0x159a0cac0350ad5))) (q (q (w 0xd40da419b806a 0x68e01a81b8833b 0x14020d9c0350a09 0xd42b441b5806a) (w 0x6e601a84c6836f 0x1312105c0350991 0xd428342a1806a 0xb2e01a8438856f)) (q (w 0x10da16ac0350875 0xd421e42e5806a 0xbc601a89d085d7 0x293218fc03514ad) (w 0xd44b74321806a 0xdde01a8a1486db 0x2c621d4c035161d 0xd43fe43df806a))))) (q (q (q (q (w 0xff601a86b087c7 0x2012204c0351351 0xd4610441d806a 0x10e601a8b42886f) (w 0x2e7a21dc0351849 0xd45dc443d806a 0x130e01a8c1e88c7 0x3222262c0350f19)) (q (w 0xd46c244c7806a 0x133e01a89908993 0x2bb227cc0350fa9 0xd457d4501806a) (w 0xdfe01a837e8a07 0x1f92282c0351969 0xd44c04507806a 0xdf601a837c8a5f))) (q (q (w 0x2002299c03516a1 0xd47124541806a 0x151601a8bf68a87 0x33122a4c0351681) (w 0xd44df455b806a 0x159e01a8ec28abf 0x12fa2b4c0351d75 0xd438944bf806a)) (q (w 0x168601a8f148ad7 0x3b5a2dac0350fd9 0xd472c45b9806a 0x17d601a8f6c8b7f) (w 0x340a303c0350de1 0xd47974657806a 0x1a5e01a89c68cb7 0x39d2352c0351ef9)))) (q (q (q (w 0xd46b146b1806a 0x1b2e01a89968d6b 0x77236dc0351a09 0xd445741dd806a) (w 0x1bc601a8c3a8ddf 0x102201ac0351d29 0x1f8458b470f9e26 0x3be56680ee8e23)) (q (w 0x21c2389c7750371 0xcaa397ce3512d2 0x283c105432b8a4e 0x1d261da820a8e77) (w 0x2dfa3bdc5df0759 0x20623c3c45b0c6a 0x20c0b3478d9ce2 0x1ece5e982d48f4b))) (q (q (w 0x37c23ddc987036d 0x1f265b48f0f05fe 0x139e27384ed0ea9 0xb52276c2ff06b1) (w 0x256c0ce47d5875e 0x1f960a987d7871e 0x1a8434e85d919b1 0x1fce04982d48fdb)) (q (w 0xb8a035c61f00d5 0xb8e34e832d0702 0x6da196c09306d9 0x67230fc4410a3a) (w 0x3dc35f47fd82a6 0x39f402886be9003 0x652401c1b70596 0x32c3a548058892)))))))) (q (q (q (q (q (w 0x1104492474b8946 0x20c655182e29013 0x218673e8f2b0d81 0x30c00d804f0d7d) (w 0x1b6c0ce82930522 0x219604986e712fe 0x20c6269883109a1 0x32a2450ca37036d)) (q (w 0x9fc58a48a38a62 0x186c01b427f9716 0xf745b682e2915f 0xd4c26984d10d42) (w 0x7c4198838a85c7 0x83c12582510d7a 0x286c14982910412 0x372405a42918e8e))) (q (q (w 0x102209cc13901d6 0x288c34448ed8d8e 0x24760fd85e4921f 0x3902496ca3705a9) (w 0x10024aac6eb13c6 0x38206bc18701ae 0x15f44a4495d88ea 0x1d9c4ce819c92bf)) (q (w 0x258e16188e092c3 0x232a351c3550d45 0xe0c0604967870a 0x2da44ca869892d3) (w 0x25ce00483fe92df 0x1aca24ac49b0929 0x2584165449b8092 0x25e62e78b6692c3)))) (q (q (q (w 0x26062b7843f0595 0x22e24c3c7b718a1 0x262e73088dd081a 0x2dfa4c6c4750415) (w 0x6da4c7c601082a 0x296c4d949918a32 0x13a24cbc41d130e 0x1dd410544e98a4e)) (q (w 0x26866bc86889337 0xadc0d184330415 0x268e14e81c28347 0x19ca4d4c4671032) (w 0x1e340ce49b3887e 0x27840c149bb90ee 0x26fe28f819a8307 0x270e4828ecf0179))) (q (q (w 0x2ec0cb80250285 0x24124e3c039017a 0x3c5c2aa49cf853e 0x3c5a4e8c0f5004a) (w 0x27640ce81b700f2 0xe4439e87450dce 0x147c4e88149065e 0x5f447c814d032e)) (q (w 0x55a4e8ce830072 0xcbc07a839112b6 0x5344e8814b0286 0x25a443b8e830072) (w 0x23fc7c388fb0182 0x2f46e489ce93a3 0xe447f80eb032e 0x15524e7c2971d06))))) (q (q (q (q (w 0x271c07a843f0a3e 0x274414b89cf0286 0x5f447c814d10ee 0x304741803912d2) (w 0x155647f8f8711f6 0x3ce28f83ed01e5 0x3e1a47cc3791e71 0x74c2aa49c791fe)) (q (w 0x3d45e28166939f 0x21dc0a58143065e 0x99448249d180f2 0x2f448482659b92) (w 0x5240338357047a 0x22f447f813303e6 0xec4e880e701d6 0xf9c77449d783a6))) (q (q (w 0x90c4848265017a 0xa40a48357047a 0x274407589d7004a 0xec0e988bd11fe) (w 0x9962e9863e8487 0x2746037845f0179 0x23ea4ebc0e7034d 0xa5c4fa89c7100a)) (q (w 0x26943508a1c93bf 0x18cc19785bb13d3 0x1e5c3a3829f134a 0x10fc4c1879114b6) (w 0x23ec0e989df0176 0x90c43b803b138e 0x50c07a86da8f23 0x260c0758797133a)))) (q (q (q (w 0x3b3c05d843f1b92 0x74c47f8791120a 0xec0fd89c711f6 0x36aa3c8c24310ee) (w 0x1240648dcf0d7e 0xc4c18a81b7002e 0x280c4ec816702ae 0xe3439e87450dce)) (q (w 0x2ec27584e5087e 0xd5c11e80f51212 0x23f40a58143065e 0xd8445e88e7112a) (w 0x271c47d81d3031a 0x90c43b818f0076 0xf6c01843138f22 0x19c03781f3075a))) (q (q (w 0x4ec11e82370166 0x39c075803b03a6 0x91c0378ade8277 0x1b9c36d42478166) (w 0x91c11f89e90e7a 0x52407a81330056 0x23fc6e489050276 0x90c43b803b03a6)) (w 0x4ee18980e701d6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,133605495619799),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(9,58492806812863092119915089178528981006),(15,420),(16,8892371089404626256054),(19,1094501713648107550),(26,7584096344),(27,1121528814205984944),(31,596751179678757247349001887889),(32,435805674616520401644369838214),(34,247617326743437667335059791901),(50,5760867891106229318638368031113226),(53,72845898136035275971076235),(57,111611974123661),(58,252231818252902422),(59,1058456975589851235),(61,56),(63,10552618574138595016816),(77,123708548309137),(78,1504264404458881038),(83,8120623152),(96,14362820694),(107,8634062617628936134794),(112,50583642456090),(119,8486529218331325161672),(120,465519862336850895076083253388),(121,481938492549750801),(137,118477903405421912725274630),(142,6752197464743073595422),(155,136351656951838),(156,40047618158598491807209221849269518476),(157,4340953169130239263297223942873174),(167,123615100178952994481725446),(171,157232243359766),(178,2039900),(179,157232243326990),(180,1540279456911474758),(186,1515568),(188,1080990366620844071),(191,8855279415932480438384),(193,1085492869622661277),(199,117660227911766),(202,193520556769360),(204,62871116281940435107168392),(205,193520556802136),(206,157232243359758),(209,7018560560291902968519430714376214),(217,1558296054712582170),(218,1558296054712647754),(219,193520556802128),(220,1540279456911376406),(221,73450877644759643230740680),(222,1080993112984207494),(225,48),(238,9150620989088540336225),(243,91819019944070),(244,94018043199622),(245,98416089710726),(246,124804368777350),(247,176477723648031),(248,14905419600110310195234),(249,92918531571846),(250,95117554827398),(251,99515601338502),(258,194621209362531),(261,1540278906820018198),(262,13208413748962376736809),(267,10847144912192706764806),(271,100066833784966),(272,126456052383911),(273,128108541304966),(274,8634058098082430205982),(276,12765561280206010277919),(280,100954161428872561898864654),(281,925752),(289,4340886316438703106139413774721110),(300,10994736881380184383498),(305,102266125508746),(306,1085494517749383337),(312,102266997989527),(313,1121529914053157045),(319,1121528813870252205),(321,1121528813870096557),(322,16644489368),(328,8782530966338483356790588807725070),(336,1540279456911474710),(344,30238650351641),(346,116004987035722),(347,1558295504352788506),(356,11289668611578937106450),(357,183623811153934),(358,11289920815357093109778),(362,183623811121166),(364,104580717184546428888506450),(367,837769598330101906),(368,1089973376620331187),(369,75264487744112170787610774),(370,183623811153990),(373,183623408467982),(374,3166841946426044148032764345832170247262806042),(376,26390359621646),(379,118210789040295),(393,4340886316438703106139413976064086),(396,19109680895795185690677187267669344262),(398,9187577560622601748679),(399,2080555022),(400,216193674915266574),(403,7933045807684426907800),(405,409868251980709917),(406,30789547057174),(409,123617129618052973334986786),(420,614054529363309102598229131288),(429,136351858475181),(430,7584178268),(431,21475295249),(437,6510313560),(438,252227969492369422),(441,75264561576132711257186504),(443,2066283061724846407694),(446,3691380761),(447,517972787932479526),(452,56628540162079),(463,14794739153262386675778),(468,486439343398469706),(475,2028456387322249135360833805762570),(492,7490215850328657715346),(495,1288061931101593622),(497,950380),(505,12175328519691929477130),(510,432),(512,1053962723422060682),(516,428),(518,56628540211214),(519,12765583798204147130397),(525,8892398125847945208020),(526,424),(531,9150422813659485626426),(532,74961665921321318558793817),(536,1089992620221554834),(538,117570471193471488694116358),(539,1012735900393173226457181380626),(540,32438948806682),(541,846853145309220565352855535686),(542,2080587798),(551,55616380669045303061651592),(554,13577312604388663763017),(558,1026944424327389329),(561,1504258905759424519),(565,1035927979517337616),(569,7017998479299053705291418459914246),(573,517970588104065111),(574,12470404365078758055954),(575,12470512451469814947858),(576,12470512453668838203410),(586,8929260079450714431688),(588,10589525526351154995231),(589,117570471080877648846643206),(597,6715331001493094449206),(599,136905372401833),(602,1117024664621293736),(604,177),(607,3579082731498989117471),(609,183624683593798),(610,1121528813869342812),(611,55497419007053436558229601451265015874),(612,100954161410866409458188302),(615,6510280784),(620,9187577560622870315189),(624,1008923974476701785),(625,716156463526002742),(627,123314123386405014953541657),(628,133596770164765),(630,1103483625746530456),(631,133605830647955),(632,3547249),(633,2434136767347830231678982132613144),(636,3959832618),(640,53332219920413),(641,62129588469840),(642,63779392733266),(643,4464634540575601393744),(646,1094495120404177043),(648,21543952476),(661,123314123386407213708361757),(663,4464634536726706651192),(665,544999334170386520),(672,7785513052),(673,10552519480646496935950),(674,8121114716),(675,123160135155868),(676,3959832602),(677,62129588412508),(679,7785422939),(680,1504258906900848657),(681,1585333595798208585),(682,64683435014636611820462166),(683,10604380190),(684,1288079525166702606),(685,10551803352778528759833),(686,1012721393541574235948121702410),(687,7181131826),(690,8892389092256384262289),(691,113),(692,53332421509149),(693,3800421136335905357838),(694,11879219292),(698,1013430876397363345),(703,194620672491619),(704,194621209395299),(705,16242262243),(707,15705358563),(708,16242229475),(709,1288077325875011610),(710,3691241497),(720,53332421484570),(729,7785513016),(730,3959767066),(732,2080555025),(735,30788406132753),(737,1288077325875011598),(739,299615645683329272013247643682),(740,13282160193960348811304),(741,297137347494716228791800496162),(742,13282196226605859799080),(750,66526963793951),(751,132505983885488),(752,56628540162062),(753,2312442299146564760276648040136722),(754,1117024664621220008),(762,12987624852550708895836),(771,6107389983),(775,1094503367077224661),(779,277331515939561726010775109666),(782,1058458625931436205),(783,193520556793933),(784,616566986015657720641381187614),(785,131957301805228),(790,1085496717645291693),(792,1026944424797077664),(808,7748470262960195641433),(811,2066283061724846432270),(813,63225878470682),(822,549957784193497929607120731413282958934050),(823,1035951071812124711),(825,6510313552),(827,13724918087124272185396),(832,1035949424760234184),(833,134706416484532),(834,136355885252788),(836,416),(841,931039717331005828323848421448),(843,216195873938554894),(845,1121530463808970936),(849,1121530463204581529),(850,63779258589276),(856,189172077151043598),(857,14351864145614343323654),(858,193520556769309),(859,14499438098204019736582),(860,14647012050793696149510),(861,14315123789751604543522),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,136905372393641),(866,1966224),(867,3514655),(868,3547451),(869,66527433523256),(870,3350793),(873,3481873),(875,14906410418417349042210),(876,3186971),(877,19193389078),(878,3318043),(879,3350811),(881,3416349),(882,3514653),(883,3383583),(887,458769),(888,63778184724568),(889,14499591230488700059682),(890,157236270161951),(891,14794739135668052885538),(892,14499591248083033849922),(893,3187043),(894,990912324880752787),(895,3186983),(898,3186987),(899,100616858067082),(901,3221569574),(902,16616688732437931716369072554770653190),(903,50029859676174),(904,58829979246621),(905,1932092624492609558),(906,4169432579003291844622),(907,3186995),(909,72846451628433328498606256),(910,3350835),(911,3285347),(912,8744526868602383892494),(913,131957301944492),(914,1121528813870399654),(916,1292563332980850710),(917,3547447),(918,8633787858466026315806),(919,963870386419859479),(920,3416379),(921,1058470170803519626),(922,247607957051781775102520213519),(923,1094498968963309715),(924,25503309916),(925,1292580927314640918),(931,3547457),(932,1540287703248683030),(933,16617236416925606785221221818539524102),(934,3318091),(935,3318099),(936,3318105),(937,14942313105852063088706),(938,15052993570294320398402),(939,3187019),(941,123155973406774),(942,6491148533971281228049498232930344),(943,3023183),(944,1080983763846643793),(945,3481935),(946,3514703),(948,3187027),(950,711649014735487006),(952,3383639),(953,3449175),(954,3514711),(957,8892357585753307938992),(958,837748702038335546),(959,1630365194696540251),(960,72846340961481334390857926),(961,7932775542222855159822),(962,3514715),(963,72846451650959024357851345),(964,1089951383434608754),(966,963857191340261391),(969,1099011914909311159),(970,1080944184179867760),(972,123708548259985),(973,1116972981198831736),(976,3383655),(977,3449191),(978,157232243326993),(985,1504320478410629134),(986,3416427),(987,413),(988,3481963),(989,157786428899408),(990,1414162722278776874),(991,1085494518957547718),(992,277331515939597768003812868140),(993,71637378225854510466957447),(995,123709823377561),(996,1121529364297343187),(997,122408203798455938494070850),(998,133605361377430),(1000,118211594559689),(1001,3416435),(1002,183631797157902),(1003,26390359654414),(1004,1058466873409265803),(1006,297140974714950986839901093940),(1008,347),(1010,265738768374538254),(1011,3357699279667662995487),(1013,136904298660000),(1014,9187564041576040202424),(1015,1612345848116207671),(1017,183623811121183),(1018,12322906983029065572432),(1019,8966135551550222188726),(1022,1288061931101593614),(1023,117270269065076169429549090),(1024,1012654900665982928595003195398),(1025,3925385788800913585832645493327613874873155590),(1026,193521630584920),(1027,136905506611381),(1028,1089994262777045069),(1032,1414180314733232157),(1039,118210990366855),(1048,75264118741659659755913366),(1064,1026919683100868776),(1069,1044962121572991159),(1072,517282369030405715621365581767909329666082),(1074,15238852613418789388319),(1079,58830046847058),(1094,819735405792378934),(1096,837749804301860922),(1097,9003105606939157643476),(1099,963869287847886934),(1101,707150362641645626),(1103,1008886590141939808),(1104,184174707966032),(1105,63778184429597),(1106,20106885878558996460207921833785753618),(1108,8892168412026620747834),(1111,9187564045425672847533),(1113,3547184),(1115,282270278373146871828672757766),(1129,9150593984536695742522),(1142,287),(1148,7896057746692873887830),(1152,123709018054801),(1159,381),(1166,1117024664621220021),(1174,194069171585038),(1192,133605361377478),(1193,1504264404458881094),(1194,10588822942266880737311),(1195,196819561537571),(1196,2941249),(1197,2629919),(1198,517964540790104090),(1199,9150638968851158327395),(1200,360328654200455182),(1201,8855274888140710928435),(1202,11437373169657520209951),(1203,131952066560054),(1204,14362599510),(1205,16443187292),(1206,2941215),(1207,1121530463808839890),(1208,3449209),(1209,119860459298963),(1210,1445722008624889912),(1211,544999333566021680),(1212,9187564043226314358984),(1213,8264979067335235330075),(1214,1094503917638443206),(1215,3383599),(1216,1504325985364426766),(1217,1585320401054597151),(1218,13872496542763753201752),(1219,458800),(1220,508960090381082646),(1221,91282533493061179851276302),(1222,12618090910408099020822),(1223,1062978719844090065),(1224,193528878342224),(1225,3481959),(1226,128108541436114),(1227,544997683292143664),(1228,614091710584585833374241325254),(1229,1932092074401251350),(1230,3547423),(1231,1360143716006101034),(1232,63779392602162),(1233,17),(1235,8855419025868775497821),(1236,1085491219617423446),(1237,2482463),(1238,2621457),(1239,136905439977673),(1240,1360145915297792014),(1241,14026547292),(1242,1094477525801844870),(1243,282280554095039643588122443794),(1244,11437526324480443850790),(1245,10552501467353203785754),(1246,117570471175457090184601610),(1247,193520556793944),(1248,1396217599444312114),(1249,4340950692645365682779890639568982),(1250,126457864577158),(1251,8301998689811487137878),(1252,9187577560622870315190),(1253,2629947),(1254,32439351525418),(1255,7895913613911605256278),(1256,72845344589573134576918664),(1257,3121505),(1258,963850593868234838),(1259,66496823744058005826723980),(1260,3514721),(1261,62128917282872),(1262,53332421509168),(1264,132506252288160),(1265,3449143),(1266,2028404386284037923462673126735878),(1267,1094501167718375624),(1269,1085491219281461263),(1271,2842939),(1272,2580767),(1273,594245071879327059109264850984),(1276,3481903),(1277,14942159955973921456143),(1279,9187564032779745624237),(1281,3383607),(1283,202317723697169),(1285,172635338530842),(1287,2810143),(1288,463919145969508377),(1289,1094498968695120058),(1293,3547439),(1294,1117010367546572857),(1295,9150593984536427307062),(1296,53332153016342),(1297,3416445),(1298,517946396431818774),(1299,1117015865104793657),(1300,14315123807345938333762),(1301,16309330098),(1303,120410952876179),(1304,1094504467595583658),(1305,3221536782),(1306,3383631),(1308,3416411),(1309,2744607),(1310,9187528005075795230806),(1312,13208413754460270542886),(1315,8634085096041432768608),(1316,66196252509633430609363084),(1317,16309330130),(1320,118211795427475),(1322,8486340030308973068315),(1324,56628540211242),(1325,3481969),(1326,123159933321309),(1327,129206173802669),(1330,120410080493651),(1331,1121528814205796553),(1332,1058472916629209118),(1333,3449203),(1334,1026919682631098536),(1335,129207784546474),(1336,3383667),(1337,101716705247376),(1344,2029367051181713702926),(1346,2028404384168011861222355525255174),(1347,264949393987766173110248816646),(1348,1414162721943199783),(1349,1116979576859156510),(1350,1360145915297710094),(1351,3221569550),(1352,1085494517279621265),(1353,1360119526280503334),(1354,1666398390298755122),(1355,1008927826727501980),(1356,136349642858551),(1357,123709823328401),(1358,1117021362931564587),(1359,1121528814071316649),(1360,10604380175),(1362,1612345298024710199),(1364,129207784136843),(1365,129207784038539),(1366,175929981067312),(1368,13651108582383788974135),(1369,253974),(1370,30790016974870),(1371,1414193508872806426),(1373,1008885488952279121),(1376,16107307057),(1377,208914793455708),(1379,13208990287230585815110),(1380,1094495120404332698),(1381,1657386792460615728),(1382,1026944424931451080),(1383,120410617782426),(1384,8892357587952934846621),(1385,1085492869623087313),(1386,74962293209726508034818248),(1389,16710967353),(1390,136905439903956),(1394,15101173920),(1396,9187564044875917443254),(1399,133605831188693),(1400,1094498968963555482),(1401,16712106153),(1402,819734300642762767),(1403,1288077324264357913),(1409,1414162721943052317),(1410,53332421525578),(1411,247615514018863101733507317766),(1412,127007620407462),(1413,1099011915513651410),(1414,1053963273782313164),(1416,1630365194696540234),(1417,109412682498185),(1418,1121528813870252208),(1419,1558304301049438237),(1421,68916704768357243251392650),(1422,208915330392156),(1423,202317723697249),(1424,193521630584924),(1427,1657386792527921249),(1429,1085494518957400233),(1430,193522167455817),(1431,6510305368),(1436,1121514518809747640),(1437,1121530463809020113),(1438,36271648796553706417479720),(1442,126458267320520),(1443,2891832),(1444,14430126215),(1445,136905573720217),(1446,837768498281513018),(1447,136904768413865),(1449,15906644173),(1451,133605831123122),(1452,13208413754460270772294),(1454,136904701657257),(1455,9187577560622870356153),(1456,1121523315976364201),(1457,1121529913046130869),(1458,8966176093294126874824),(1459,1044962122311319752),(1460,136905574195431),(1461,73450766964291902170104012),(1463,25503375452),(1464,1121529911972389045),(1466,1117026313418997970),(1467,7302553858654636807934968194465862),(1469,986403780672577675),(1471,1062978719844090060),(1472,1085496168627699916),(1473,123709823754443),(1475,1693481561117065304),(1476,27649802332),(1477,1121528814205984976),(1478,157232243359761),(1480,10551974509357457203214),(1481,3813882065300745560858799776979027927192846367),(1482,1121529914053157077),(1485,1085491220019650705),(1488,12507189738243388162054),(1490,74962256293718157952106630),(1492,145657470096019569166547312004427082432546),(1496,1094498419207758029),(1497,1040449725516931207),(1501,8929282601847367581901),(1506,2351160),(1507,1711431086494081075),(1508,129207783759947),(1509,12281397278),(1510,797203662216323101),(1511,1080993118353596618),(1512,8966198612941531087050),(1513,14428987415),(1514,2434166482744992868098160277864488),(1515,66528171720760),(1516,2271889873848535090615370251567138),(1518,1080963972637270070),(1519,120410079993883),(1521,62129386946608),(1528,1378133375638200343),(1529,118211594150041),(1532,14020070494803673833564),(1533,1089990971021230278),(1534,229256295506012),(1535,1085494518957662409),(1536,1117026308049682566),(1538,118210789040281),(1539,127008023060630),(1540,8966203116541158547657),(1541,132506990485703),(1542,132506990485680),(1544,2621617),(1545,1040455773166428295),(1547,127008022667399),(1548,27985281116),(1549,74962366992199753001500882),(1550,1094504467595583690),(1553,127558852821063),(1556,1058466873409249419),(1557,916177787583101432530488442964),(1558,1085496717980950733),(1560,62871706699349633019265160),(1561,14429634631),(1562,1630361895557636173),(1563,13318999609771288756258),(1566,8966104026352293486731),(1567,1058466873409495179),(1569,1058470172011749515),(1570,127008761258150),(1571,136355885252797),(1572,8966180598543021744346),(1573,127008022642823),(1577,1067478468093370536),(1578,1085492869623152852),(1580,25503178868),(1585,15100805213),(1588,2434178864865948503441732438204450),(1589,202317723664461),(1591,1085496168560730313),(1592,14429085719),(1593,1666466566462398514),(1594,120960977158219),(1595,73148646153823890047664332),(1596,202317723664401),(1597,2621625),(1598,21476876532),(1599,208928686153820),(1600,968361341193633816),(1601,1026942225773822109),(1602,136904768422005),(1603,127008022716551),(1605,1292595222442418224),(1606,1044962122311057576),(1608,1121523866068074678),(1609,16712106041),(1610,12618090908207934595091),(1611,208914927550549),(1612,1121528812594897041),(1613,8670987640872774353051),(1614,127008022913159),(1615,1585320400987529296),(1616,1121529363693338845),(1617,9187568552323835527389),(1618,28723388447),(1620,7785381944),(1621,1094495670428213395),(1622,136905372786914),(1623,136905439715529),(1625,1117026313418735794),(1628,166029477363729),(1629,6752269527285920612497),(1632,1121529913650512103),(1633,8892393620597372199057),(1635,130306826453197),(1636,8855274911783164182555),(1639,53199119357155448965939336),(1640,9187573052624927908041),(1641,282282369181081190045405478946),(1642,1116992773615460380),(1645,8412701696994047139994),(1646,1666395090622799925),(1647,15089945614031377539106),(1648,282280554205729115229634494482),(1650,1121529913046376658),(1651,123709756276893),(1652,133605092409491),(1653,1121529914053189863),(1654,1085495067505270953),(1655,1026942225236975816),(1656,1338782651207984607975840436797446),(1658,517946396499173398),(1659,1044962120432017543),(1660,136904701190297),(1662,5903674262249538740366),(1664,6789217058629136621704),(1669,75264598469620858676224200),(1670,116009685147786),(1671,136351656902713),(1672,74960116147105199498666038),(1673,1094503917571096746),(1674,1558304301117038618),(1677,123615100291544634567647238),(1678,21475827765),(1679,208928684867637),(1680,1747451634491203618),(1681,122407096840658888262115334),(1682,1026944424931295389),(1683,21475270681),(1684,1819509228529131554),(1685,819754099772031030),(1687,1630361895557619754),(1688,8670987648019666911370),(1689,601707171482019217629267410998),(1690,1121529913046163637),(1692,1414189112973811741),(1693,1288079523287638030),(1694,1085491220019667089),(1696,616564261504849560192244039702),(1700,981870484633411611),(1701,247724370334785558),(1702,98416425255046),(1703,1117012562409168989),(1704,8966135548799832473746),(1705,208914994782253),(1706,1094498968963571890),(1707,1094498968963571893),(1708,73450582456316567458594962),(1710,62129588273200),(1712,1040455772025569414),(1714,6789122481387425939603),(1717,255045873673483131460744527882),(1718,1085496717980573866),(1720,129206173646957),(1721,15369437304),(1722,981871586695684126),(1723,9187293788211378331784),(1725,11437499272096421175334),(1726,29922832695026112912244742),(1727,8412728728488221343889),(1728,128107534688406),(1732,1089970077414260850),(1733,120406858768467),(1735,1035914781552861214),(1736,810742502202261534),(1737,130307833077932),(1739,69823878815973622005727400),(1740,1094503917571063974),(1741,1094503917638443174),(1742,1860043827621675046),(1743,995415378779332754),(1744,123159598211216),(1745,1094498968694874259),(1746,16616688715104353277841031299877453839),(1747,8892375604000980631728),(1748,175929981067281),(1750,1013429776415981724),(1753,1013429777154179228),(1754,8486321992267675230262),(1759,1094498969366208720),(1760,1085494518957547689),(1761,8892141388778314014750),(1762,7416311777694326096017),(1763,12987624852548561412188),(1764,1085492868750647441),(1765,13208386729564038815782),(1767,1825580289944514897476308764278790),(1770,16175112368),(1771,1062978719843827884),(1772,9150666051479267508390),(1773,66497856761726133561598092),(1774,1080993118353195178),(1776,9150666047630171045977),(1777,1089988765688963158),(1778,6715326496793754263686),(1779,128103306305670),(1782,124806650757288),(1783,1026919682631073959),(1784,134706416476340),(1787,1116992770998689846),(1789,13872496542763753201720),(1790,1099011914909573335),(1791,133605361377415),(1792,1012654900665982928595003260938),(1793,990912328102273181),(1794,1058466323049701515),(1795,208923920891996),(1798,7932924197298468274200),(1799,1053963273782313099),(1801,111833718681875605451677746),(1802,1612345298024849446),(1803,1040418382992457758),(1805,1121521114201645228),(1806,16712007737),(1807,1094495120404078731),(1811,9187564043226314096808),(1812,963853886832238615),(1813,1053944579600334891),(1815,1035926881885814886),(1816,711654509138894875),(1817,7896044219949998620695),(1818,963870386016215063),(1820,1117019163639873575),(1821,1094502817254269129),(1822,1094495120404390089),(1823,1094502817254269082),(1824,11437373169657520111647),(1825,968389380619190406),(1826,123155906297871),(1828,2621553),(1829,21475287065),(1830,11437247068317056942099),(1831,1010267275345448851108805279782),(1835,26390829457430),(1837,172630506692658),(1838,517245814935963457858698799385641499369506),(1839,2040037),(1841,131953811923116),(1842,837769598330101899),(1844,118211594313875),(1845,1504258906229702670),(1846,123709018071193),(1849,1950125162796302374),(1851,14942313113000029519938),(1853,62129588412464),(1854,15052993577442286829634),(1855,1044962122311319761),(1856,7896152330526620622934),(1857,7896048723000072126550),(1860,1914089222441812010),(1861,2454451369437538270945343481118754),(1862,8560329705972183736487),(1864,8966176092743229816966),(1865,6510018591),(1867,1098995969037090873),(1869,123709823361177),(1871,75264229273503114548084790),(1872,1085496717511073962),(1873,1026944420837302417),(1874,136905372786805),(1875,1711504763773575276),(1876,132506251952273),(1877,8966135553199758000274),(1878,75264598474125008059506897),(1879,1026944424326987921),(1880,1044949476249239623),(1881,25503375581),(1882,136905372278937),(1883,1035948325248606408),(1884,9187564041576979701936),(1887,175925551767569),(1888,3221569567),(1890,132506251894929),(1891,66497856824778177679360139),(1892,108807751488355205152120872),(1893,132506251944081),(1894,891425031574052344718489354278),(1895,8892294512816187121750),(1896,487304290122605574901487157182466651111458),(1897,1085494518219350199),(1898,208914994700379),(1902,1612345298024849463),(1903,1825580289944514910987658006249487),(1904,75264524660127115389788336),(1905,9187573052623585460403),(1906,9187527987483609186358),(1907,131951059804241),(1909,100066161770511),(1910,539769060099315557196938428422),(1912,1085496717980688557),(1913,157236001497113),(1914,136905573703833),(1915,8855256872091256086551),(1916,136129065544308750253478729796626371854365),(1917,344081),(1918,1116992772810154000),(1919,175938504933520),(1920,1085481873164558512),(1924,206716307021912),(1927,136905372786872),(1928,8043744286519219970071),(1932,6493974569610130817105),(1933,1103507265045233832),(1934,6863008500583537827867),(1935,66498483964537087903039633),(1936,55617266144289887205113992),(1937,6789217058629136621718),(1938,2434178864865653283477311055216692),(1940,2069053383902744706177133699153926),(1944,136905506594969),(1945,1598832846787977250),(1949,9150404814659709632569),(1950,7859141725703172726934),(1951,990912328639283339),(1952,1080962878159519856),(1953,539769061058762446553242501160),(1954,544750745893543643508466991252),(1955,122407096840672632358789126),(1957,1049464069583937707),(1958,13208386729564038815799),(1959,74962256293718160368271494),(1960,73450656238788712510881960),(1963,94909827478753528142594168),(1964,1080992565912535083),(1965,102265185058831),(1966,1711434386572533789),(1967,8670956114573656211590),(1968,9150269673679834308631),(1969,1080990361923018823),(1970,9150422813660022513722),(1972,1080949679992873053),(1977,1058470170803527819),(1978,74961924180243597642252408),(1979,1080950778497736734),(1980,8043618171433854951451),(1983,1040455771018895529),(1984,8855401009271242760281),(1986,7896044216647773003834),(1987,1026944420635943057),(1989,981886983817895994),(1990,7707602885632002750736850020007970),(1992,1094495670428688586),(1996,120410953146515),(1997,166033839439910),(1998,203417369329699),(2001,66528171794523),(2002,66526963785815),(2004,121510666264714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc1d6802d07cd 0x8fc033806f0292 0x4ec05d80b5047a 0x90c18980eb01ce) (w 0x25a401d81d311fe 0x4ee19789da805b 0x8fe6e489050292 0x105c1d6803d016a)) (q (w 0x2754099825b00c6 0x6ac07580e70a32 0x23ec47f806d034a 0x63c01688f912d2) (w 0x18e0e989c70aaa 0x261c14b89b30175 0x146447d8d77143a 0x155444b80e90352))) (q (q (w 0xb447c81d3138e 0x37a121c063031e 0x12dc2588305027e 0xb4c121803d075a) (w 0x694212806713aa 0x18c44b80e90352 0x63c01688f911fe 0x6da031c1d30aaa)) (q (w 0xa5c196413f968e 0xcbc09f843f0176 0x146407a896910ee 0x15540d480630072) (w 0x63c01688f903a6 0x225c68089c711f6 0xb447c81a500da 0xe40e98555031e)))) (q (q (q (w 0x2624482413f80c6 0x1b40d581390a32 0x3d409f80e9112e 0x25a443b88fb11fe) (w 0x15540c7802d11f2 0x8fa09fc1d3138e 0x1b40d580b50a32 0x23fc07580e9112e)) (q (w 0xe409f814303a6 0xb447c88fb00c6 0x74c4e38555031e 0x35dc50e838c80c7) (w 0x69403680a9112e 0x4cc37380e70e7a 0x3d401281671d06 0x23e44b4887703a6))) (q (q (w 0x18c03c818f005a 0x6940548142804b 0x63c01688f903a6 0x270a012c02500c6) (w 0x1dea099c43f0892 0x4cc48280af007a 0x6ac28c86730892 0x3ac074889700da)) (q (w 0x23e403189cf004a 0x74c4e388fb005a 0xbc2012c18f11fe 0x59c373873d0dae) (w 0x18e2d68698805b 0x4ce0fd81ff0565 0x1a8209fc0930339 0x107211fc69909da))))) (q (q (q (q (w 0x18341f142438f72 0x96e1168bd8848f 0x2874159c9750719 0x7540c142d38d0e) (w 0xc163b284088307 0x18e414b85bb12ed 0x5344dd43138c7a 0xce46f185b287c7)) (q (w 0x24244878ea687cf 0xf9e2c4860b07ce 0x3b3c212ca731e1d 0xa0e48480370506) (w 0xa0c276c33900f5 0x373a141c58907ce 0x28c0db84fd008e 0x42c08289bb0c9a))) (q (q (w 0x1b9c53886d313b2 0x1cf43a187450b7e 0xa746d488770f1a 0x1384012881912d2) (w 0x239c44a88fb0a5e 0x15ec483818f06c2 0x21646f188bd0672 0x119c3778818808f)) (q (w 0x23ec45180468147 0x159c482843f0146 0x11e6f188bd0672 0x225c1328297014d) (w 0x378c02383130c36 0x24142c185890672 0xf8a189c8bd0ace 0xf8e0c783750706)))) (q (q (q (w 0x9742fd8a73006d 0x29c432782b907c6 0x20641af873d0dce 0xa0c2c1857b120e) (w 0x2424787818f117a 0x159c48285890626 0x23ec2368e808507 0x17e405185050a82)) (q (w 0x3b3c01b8b150c16 0x16242bd89070506 0x24242b389050b06 0x3c3c1978ea50626) (w 0x159c48283131212 0x16ec16940a38b12 0xc4e25c863e8507 0x24246f180470506))) (q (q (w 0x2da2023c567120a 0xa0e2e786a105fe 0x24142c480a3008e 0x392c41c40478ace) (w 0x22f42988859004a 0x159c482846711f6 0x28e33987b70e7a 0x159c482846711f6)) (q (w 0xdf4009435f887e 0x1d54366829d1d7e 0x133c2538407079e 0xb544d488fb0ce6) (w 0xd7c40c80850596 0x1cf4368878b0eca 0x239c47e87b70812 0x10fc2b38905117a)))))) (q (q (q (q (q (w 0xd7e6f182d28027 0x3d441c80390061 0x27541888317066e 0x20646be80bf058a) (w 0x244042829b0532 0xa3c2d380790116 0x17841e1822105ce 0x173c2ec88970422)) (q (w 0xd7c48485db147a 0x159c48288bd0b76 0xff43958a1b120e 0xc4c018c41d1326) (w 0x63c124826104ba 0x8860098567120a 0x3b433f85470975 0x225c1d6802503b2))) (q (q (w 0x2e42ed85d91bce 0x15c484849d016e 0xc0048aab07f6 0x20642dd803106be) (w 0x70c14b829d0c7e 0x24146b6801311fe 0x88453786090ace 0x102c3564025808e)) (q (w 0xa2c69482cb0ea6 0x10243b287b70fe2 0x16a424f83b30386 0x225c10883ad05ce) (w 0x24242ed8a3d0bb2 0x225447e85bb06be 0x241447f88bd11ce 0xc620e89930ace)))) (q (q (q (w 0x18fc076c2971165 0xff401280310627 0x159c4828d6d0026 0x182c30483e914de) (w 0x9602382210c06 0xd7c7a68a3d1211 0x241c2b388bd0b76 0xff4189841d1326)) (q (w 0x159c48280251206 0xdc428940138026 0x1c7c38c40258cb2 0x169c06282cd0b02) (w 0xc61088311062a 0xc2023ce9700f5 0x278c3d186910cea 0xccc348422192e2))) (q (q (w 0x23ec33c8e7d1212 0x206431e8d3d1b92 0x24c042829710ee 0x17ac1d985e1051e) (w 0x23f410885a70b52 0x199c47f88e7112a 0xff450d87b70fc6 0x1844305841d1326)) (q (w 0xb4c484428f8a32 0x1aac14782d3947a 0x22f43db87f10d52 0x16ec2b389050026) (w 0xb4a147c0470cce 0x11c33385bb0ace 0xe34110874085a7 0x190c1b088bd143a))))) (q (q (q (q (w 0x16ec484818f0026 0x10544ff422185a6 0x225c1d6827b14be 0x8842ed85d90cf2) (w 0x159c48288ff1206 0xa3c02383010026 0x326064816c808f 0xe420b6ca1d00f5)) (q (w 0x1ea438b87471a42 0xc440628031059a 0x3672018c211062a 0x9746b6873d0af6) (w 0x8861738897071a 0x169c1c88f330b01 0x1c9c50189930e7a 0x225447e82210062))) (q (q (w 0xc62f3821106c2 0xc2110c3f51c05 0x5b42ed8a3d1926 0x241400986430b76) (w 0xc60c788bd0ace 0x186c4ff8421050d 0x19e444b83ad04ba 0x4c01888ff0cf6)) (q (w 0x17642ed8047031e 0xc62b3816d120a 0x197c15c8c930621 0x2062023c013117a) (w 0x1e32147c29d1932 0xe3a166c40d0706 0x24142ed8897051e 0x1cac02386790ace)))) (q (q (q (w 0x1edc69a83fd0e7a 0x22f410880310b0e 0x24142e7818f0026 0xc62b3816d147a) (w 0x169c023c9930839 0xb32147cd350af6 0x28f4108828f1d9e 0x16ec0c78013117a)) (q (w 0x159c4828031052e 0x3874484401382da 0x4c45e80a7130e 0x10fc0514031852e) (w 0xa7440c846711f6 0x70c31f8567120a 0xc40098567120a 0xc61f482ca8027))) (q (q (w 0x1ab2051c29d1165 0x93c542416d921e 0x6741b4804b002a 0x1cc420486c7087a) (w 0x136c3aa404b8d12 0xc143fa418f89ae 0x111c2218754851f 0xb4e2988672859b)) (q (w 0xed4180c7130811 0xcce33485408627 0x28a21afc4611599 0x144a1e1c45108ae) (w 0x15ba1ecc50f07b2 0xd3c7a043e381de 0x4bc3ca434f8696 0x90c2fb43e78252))))))) (q (q (q (q (q (q (w 0x110e19c88e48487 0x111e48a816311c1 0x10e2228c4110c2d 0x27c458144398586) (w 0x12766e4871a88af 0x12ee1c284ed1199 0x5b435484ad0ced 0x241a270c7b70fe2)) (q (w 0x16ec3f687ef132a 0x18f431d894108be 0x1f6c270860b006e 0xe3419783310dee) (w 0xa7439e87a3104e 0x7c14b82990536 0x22c449a81c30f6e 0x253c1c288cd126e))) (q (q (w 0x159c4a544bb8976 0xa6c3ae44bb8976 0x94c4d8829909fb 0x1b2450d87b70e7a) (w 0x2492297c30707fa 0x5b4430851918aa 0xe8c1e58c0d0c16 0x24dc458893511ea)) (q (w 0xf2e3db87f10e7a 0x15742b788090ea9 0xbac483843f0762 0x144c1f48b1b0596) (w 0x336c1d3849f1852 0x21a41e5849d1906 0x5340a9815f104e 0xa6414d829d122e)))) (q (q (q (w 0x1d9437a819d052e 0xff4204899d1166 0x22c449a88f50126 0x252c25d8887126e) (w 0x24c29783868797 0x14be2418b0c893b 0x14542a3c4151e01 0xf2c24e89468aab)) (q (w 0x12ec44389350ace 0x105461843cb91c6 0x127606986fc882b 0x37122f5c4bb110d) (w 0x3f41b645fb83a6 0xcdc32b4659866e 0x51c05681448caf 0x51e04982ea815b))) (q (q (w 0x170a33ac3e917bd 0x145a33bc10f0e76 0x247a366c515152e 0x2acc43d46d1948e) (w 0xdac6c582a08daf 0x2b2a377c01f0ee6 0xed44c64713853e 0x1c7e2dc88208e37)) (q (w 0x181239dcf811245 0x35d443d474187f2 0x1dee51d81468ebb 0x2aec491478d8db6) (w 0x1a402047919dce 0x2a8419040698006 0x1f6e72f8eae8f53 0x326225fc51f097d))))) (q (q (q (q (w 0x3ab413f47f5972a 0x113416a48098402 0xd3433d869a9033 0x21661a986a09073) (w 0x3b5222bc45707bd 0x288c1b382290c92 0x58c37487311472 0x66a114c51f0ab2)) (q (w 0x207c1d6486189ba 0x22562cd8c52903f 0x47244bc0831051 0xe9475c411d8242) (w 0x35e00480d69147 0x3282034c1f900d1 0xe8c68548bd9cbe 0x1a061d1868091c7))) (q (q (w 0xfa12dc59104b5 0xe5c3a5403f8746 0xc661cb83188e97 0x4e21b9ce5f06e5) (w 0x1a1c0ee413983a6 0x238e1d588e283bb 0xb8a01fc465007d 0xa743eb42e3824a)) (q (w 0x1fd46c947d78102 0x21c23fac037162a 0xa6412d48f98672 0x23ee087874884b7) (w 0x224a47ec6550999 0x9c433048ff800e 0xc7633c831c9207 0x2dfa24cc4991721)))) (q (q (q (w 0x3d2c31c49078c46 0x29bc30c898f0c7a 0x20ec07e88be9213 0x251e7a281a89283) (w 0x253e41a834711c9 0x6724b4ce6504c5 0x19924bac5431ef2 0x19ca4bbc49105ba)) (q (w 0x112c339475d8eba 0x269617488b6931b 0x22e24d4c8f91111 0xce44a644438886) (w 0x1b1c09f49b39196 0x2b0434b49bb8812 0xce41c646979542 0x113a4e3c9191387))) (q (q (w 0x1d7443d49cf8232 0x276e049888493ab 0x19824efc11901bd 0x5a24f4c49305ba) (w 0x10c428b49ed876a 0x225430444318a2a 0x74c58948958c02 0x22024f8c0b9016e)) (q (w 0x51a4fac8c7021e 0x13d2393c7270ec6 0xfec61e49f78942 0x27fe22488e093fb) (w 0x28062c28b5d1129 0x199226cc67b09b1 0x144c6a680d303da 0x12345a483fb09a2)))))) (q (q (q (q (q (w 0x7340a14a059f22 0xe542634a098072 0x2252506c2e5080e 0xed44fa4a1589b2) (w 0x39f2150c2a102d2 0x285e0cd8195088a 0x1ab468f826f0d75 0x28661c7838d0456)) (q (w 0x287641683471111 0xbb2096c12d1c19 0x9b40c942ed87a6 0x1d5436a86c101ca) (w 0xd7444240e5873e 0x2d3c6c841938a32 0x64c41c85cf1012 0x159c442426d804e))) (q (q (w 0x21fc1368ca3073f 0x1b562a2888884db 0x1a243988d391795 0x221c013884d10f2) (w 0x2b34692826d0daa 0x1a6a136c51910fe 0xcbc4d486ab0cce 0x64c344807b1446)) (q (w 0x9e013826d0a32 0x21e411286450efd 0x1a9434487b51106 0x221c56685191106) (w 0x191643f8885004e 0x1b52352c9ef156d 0x9c36ac8870a32 0x27be184838a8eff)))) (q (q (q (w 0x9243298f9b053e 0xfa45e786050af6 0x286c39e8871036a 0x21e43448a390fa6) (w 0x182c44383fd159a 0x19143db87f10d5a 0x21fc442826d004e 0x270426846458a32)) (q (w 0x11d432480130d3a 0x1aac333864508da 0xff43f8872b0efe 0x2b3443c85190f6e) (w 0x9b4013888710e2 0x328c36a426d90fe 0x9e43f826d004e 0x6d2136c90f0d55))) (q (q (w 0x1fc451c86ad1792 0x11d43db8689044a 0x21e428c80ef10ee 0x9c2c48887159a) (w 0xcbc03d422590fe 0xeb43168d908c8b 0x1a8433c867b0bb6 0x89443f86450d3a)) (q (w 0x14642b685de8c5b 0x2bbc1d6869d0cce 0x18b411280270b0e 0x25ac47f456d90fe) (w 0x18b42c38aef0ada 0x9c43f8acd0a32 0x199c136456d844a 0x39ac042880e8c5b))))) (q (q (q (q (w 0x2b52324c43f08ce 0x10743b186490e72 0x1c43b87b70fe2 0x9c44082250ada) (w 0x15b628c887f159a 0x3aca324c4e910e5 0x1a36ac7b70fe2 0x1ce6112887f159a)) (q (w 0x16ac444857b1391 0x1dfe18382111482 0x21c432483611795 0x213456688790efe) (w 0x264c01388811a4a 0x15b443f8885083a 0x21dc6c782250daa 0x220a013c0270e72))) (q (q (w 0x9e2b680270326 0x16f4735875f0c65 0x232455689488327 0x16ec0198eb08adb) (w 0x1d8c63c80a51032 0xaac2268a5b0da6 0x52417e81428067 0x5547188854814b)) (q (w 0x16d217ecd4911aa 0xebc3f9463384a6 0x3c7445f46498b6e 0x1b5656088b28da7) (w 0xe340db82ed0335 0x1b8c39e878b071e 0x1a39cc6e90dce 0x5642da475f9592)))) (q (q (q (w 0x20661a3882a8eff 0x1aea43bc643135d 0xcc419a8d211526 0x94404585e090ff) (w 0x243e0848e4c91ff 0x25ae01b841f1629 0x1342277c58509dd 0x390c5ab49c1890a)) (q (w 0x2a641c64a2d890a 0x24266168908946f 0x157c385873d13dd 0x23724f7c2530f6e) (w 0x232251dc8df0afa 0x13742674a3d9b6a 0x29063d885cc947f 0x962521c76505d5))) (q (q (w 0x1e6456647098e12 0x291e2228672948b 0x1c9401b82351c4d 0x220404d8820949b) (w 0x2202527c093010a 0x7640e888430cb2 0xa7c52780331042 0x295232cc577118e)) (q (w 0x744440819d0702 0x1b9c01986591042 0x15dc724873d0e86 0x144434c4033949e) (w 0x146401983e11c92 0xce4958acd0a76 0x288c357860b14cd 0xcbc333838d0e7e)))))))) (q (q (q (q (q (q (q (w 0xd7c2ec86a10d32 0x24ac5668033127e 0x1c8430440338a32 0x46c0e245118c02) (w 0x14ec2b84659812e 0x1c8614b89868d5f 0x1d0e12482970e15 0x3c82495c5671245)) (q (w 0x108c0d5434b8696 0x18c2038c071050e 0x265c26741ab8f32 0x1a2c2a74287853e) (w 0x1792318c07b06d6 0x3e321f2c3e5048a 0x2a52345c341068a 0xba4336499788da))) (q (q (w 0x1aa430686150b8e 0x1a3c11785c51cee 0x215c427885f0a66 0x1fc43f185290cd2) (w 0x171600f8a6b0f6e 0x1fc42e284eb0d15 0x19a442b884f0f6e 0x2f5c43545c58a52)) (q (w 0x30ac123857e8b8f 0x1f8c6fd801f14d6 0x28a43ce87690f6e 0x171c26e84eb1cee) (w 0x147c294852d0b8a 0x21ac334885710be 0x151443545c590ba 0x70a2e2c5c50b8f)))) (q (q (q (w 0x76440686158556 0x17162e285c718c6 0x21ac2e2881900f5 0x5c404a81c48b8b) (w 0x35842658d508b8f 0x25bc33c8b6a9033 0x12343e681c1159e 0x2ffa0e0c48d1496)) (q (w 0x2e041d683db11fa 0x2e545b483ad19a2 0x23f62e78dd512d6 0x25ae6f78ded0e49) (w 0x1a722d8ce8d0b61 0x121433c84d11206 0x176c67686a092df 0x2b4c23089e69497))) (q (q (w 0x279e1d189e6949f 0x171a3e8c7d11689 0x18c26645c78392 0x240e481869e80c7) (w 0x294e1d6831d0999 0x1fde26685ad0fed 0x13343fb85ad12ed 0x13863ef84e08fef)) (q (w 0x17cc27c8cdf0c8e 0x10743dc860d0f7a 0x1f7e12383fd0d92 0x18ba270ccdf09c1) (w 0x13e43ef86471e4a 0x1ee452d87bd0be6 0x12b41fe86c9083a 0x18340b6840b048e))))) (q (q (q (q (w 0x191c1ea8ba88c8f 0x357431783350816 0x1d1c20e8a5b0716 0x5b412384ad07fa) (w 0x17bc17243d58c1a 0x540dc45ef8eca 0x32c23e86bd05aa 0x17bc3298b1109f6)) (q (w 0x22d43aa83d107ae 0x1dd43b2893911ee 0x1f4c20e87b90812 0x5b412384ad0d12) (w 0x1dbc47282570c1a 0x30d42be85ca8bdf 0x1ee431585ef0736 0x138466f816d083a))) (q (q (w 0x22d415281f10c1a 0x140a154c9390552 0xb0c55b82a9059a 0xf543ef8cdf09c2) (w 0x1b2449c88f7116a 0x5b412384ad07fa 0xaa647289490c1a 0x1b241548a9d0f79)) (q (w 0x10d2154c8e507fa 0x1f60b3815700fa 0x141a1cdc1d71d45 0xf5631386291d16) (w 0x13862b9835f0aed 0x11be291846f10dd 0x2332281cd270e19 0x12ec1c088870b1a)))) (q (q (q (w 0x1d521e5c8490796 0xdac267851b088a 0x10244ec861f09ce 0xa6c1a189868977) (w 0x252c76288268a0f 0xf2c0e1829f053a 0x10f406382b68b97 0x17be204878502ba)) (q (w 0x3622313c6450289 0xeb4014806d007e 0xe44e880bb017a 0x1aa014c1d3126e) (w 0xeb46c480710342 0x16402d803d0076 0x1e2403380b9017a 0x3ac0748dc90052))) (q (q (w 0x189c0e9893701ce 0x159c4a583cb03a6 0x22cc14b8ab301ea 0x24c0ce814d07fa) (w 0x192014c4090d8e 0x14ac69486cf01c6 0x53c35e86b30eaa 0xb2c1e6801d0882)) (q (w 0x30c14c8093028e 0x12a4072403b82a2 0x291c2208d1f0d56 0x145428c836b0ce6) (w 0x55448b803b07d2 0x534061802910d2 0x2acc459819d0536 0x1d94511873d0126)))))) (q (q (q (q (q (w 0x1edc1fe86e50d8e 0x23d445884090d12 0x172c4928135126a 0xb2a014c0a10796) (w 0x144c1f485191142 0x2644287403b8a2e 0x258437383e90f16 0xfe01d814d033a)) (q (w 0xa601489a3104d 0x8bc1eb868d17a9 0xa601485ea80b3 0x68a02dc44905a5) (w 0xb52032c477020e 0xd4224806b8982 0x9fc2e78e7e80e3 0x2e640084e68143))) (q (q (w 0x337c12382ef00f5 0x396334824681c7 0x1f42074c29d1015 0x6862b78c55090a) (w 0x1c14b8e3b0c81 0x151430580290386 0x1464077846102da 0x1aa20d1c84b1082)) (q (w 0x1fc41a0857d0c2e 0xa8c15385050a4a 0x1edc2a281c300f6 0x202c236883b0cd2) (w 0x119c3e884830052 0x68c2b78c550342 0x1894420882f1096 0x13fc16541a39086)))) (q (q (q (w 0x72c4168083171a 0x2112117c5271056 0x6d443783e90c02 0x26743b18a39045e) (w 0x2cec1fe841d0d12 0x1624405846d1076 0x119c3e884830966 0x15cc62a81a1087e)) (q (w 0x8be0d188410ade 0x1b6a0dfc1bf1059 0x1c3e680f5178a 0x1c19787cd037e) (w 0x17644d789e10d42 0x68c420822f01de 0x68e4a8800681df 0x2fec56685d10f01))) (q (q (w 0x15bc26684b10346 0x18f430583328347 0xa4651884b179a 0x2b34415883b000e) (w 0x14640d183bb1a4a 0x3be07788410ade 0x3bc23389a31015 0x68e28c854481df)) (q (w 0x3be0778567108d 0x6fe0038e3d1599 0x1a82117c4e90051 0xfa43c6427184e2) (w 0x20c3d987a485a7 0xf2e3f08d1485df 0x28a2230cd990051 0xeb2258c51b0a3a))))) (q (q (q (q (w 0x2a246bd44b392de 0x14f45b544e98586 0x3554014451b8a7e 0x211c08188ca8a3b) (w 0x172e07e80ee8a4b 0x167478d45eb8e5e 0x189e33280288c03 0x189a0ddc1bb0051)) (q (w 0x18a6236857b0c96 0x18ae0038e3b1599 0x38a2317cc490051 0xfc42fb45cb8b96) (w 0x33a4014425784ae 0x6ac0038a9a8bef 0x3843f88bc68357 0x25aa323c7b70a92))) (q (q (w 0x2a6a325c27f04e6 0x1a364f08665804e 0x1b3e46f8e7b11c1 0x2d92386c26f0c2d) (w 0x2a023c0c5850f0e 0x1e260f081e303be 0x2372032c15d00c9 0x2c2a3d9c8e116b2)) (q (w 0xa233ecc1b0cfa 0x161426c47bd9462 0x123624680288fbf 0xa2168c2d10051) (w 0x19ec01442d785ae 0x197e32f80288cf7 0xa232ec65d0051 0x198c01446618cc2)))) (q (q (q (w 0x16162c280288cc7 0xa2341c6430d05 0x190c2c147e1936a 0x195632a80288b07) (w 0xa2242c4850051 0x124c01444898912 0x124624880288927 0xa2170c64305c1)) (q (w 0xb7401446798cf2 0xb6e16d802885bb 0x1622400cac90051 0x190c56e45898c86) (w 0x209e57880289017 0xa2420cb750051 0x2ec4014484996e2 0x221e60d802890d3))) (q (q (w 0xa2450cb950051 0x25f401448b19812 0x23d65778028919b 0x328a47bcb570051) (w 0x334401449178c86 0x24d66758028924b 0xa249bcc1d0051 0x190c63b494b92a2)) (q (w 0x2586660802892a3 0xa24b7c643195d 0x201c01448939126 0x25f64cc8028900f) (w 0xa24c8ccab0051 0x355c01449999ab2 0x26d64e48028935f 0xa24e4cbd10051))))))) (q (q (q (q (q (q (w 0x34cc01449d19a6a 0x22f632188bc93c3 0xa2518cb5f0051 0x32cc0144a479b7e) (w 0x295e5b2802894ab 0xa252dcdff0051 0x1e4c0144a5f9bfa 0x284e50980288f27)) (q (w 0xa2530cd510051 0x38fc0144a639c3e 0x1f363e6802894cf 0xa2538cb630051) (w 0x344c0144a739d56 0x29de585802894eb 0xa253cc6431775 0x368c01448e391c6))) (q (q (w 0x1cde39b802894f7 0xa253ecc010051 0x1c014450d8a1a 0x183e3078028800f) (w 0xa253fcf910051 0x2dac014427384e6 0xdce32183729503 0x1f22541cee30051)) (q (w 0x3d4401447c98c86 0x12563218494950b 0xa2544c6431be1 0x940144a939b36) (w 0x20e641c8028804b 0xa23fac7f50051 0x28ac01448099012 0xc7618e80289457)))) (q (q (q (w 0x10c254bcce50051 0x281401444318c86 0x1d7e3af8028940b 0xa2500ca010051) (w 0x190c11244d989b2 0x190e4fe8028844b 0xa24bbc9770051 0x126401449e993d2)) (q (w 0x27f650a80288933 0xa2277c4ef0051 0x294c01441c18382 0x206640c8028942b) (w 0xa2527ca4f0051 0x28b401449039206 0x27064e08028945b 0xa247ec8fd0051))) (q (q (w 0x1fdc01449e793ce 0x294e74880288fef 0xa20d0c1a10051 0x12cc01441bf837e) (w 0x146e28d80288967 0xa2315c62b0051 0x192c01441ab8356 0x2a6679880288c97)) (q (w 0xa23c0c7810051 0x1f7c014467d8cfa 0x1f7e5228a9a8053 0xf2a522c1d31491) (w 0x123420043cb8a4e 0x292619b807a8a4f 0x3a22551c05d1d8d 0xff2553c41d0afa))))) (q (q (q (q (w 0xdfc46e4aad9ce6 0x28944654aaf91be 0x5644ae4a25908e 0x2ae60e78d0e92bb) (w 0x2cc05a8dc91cc5 0x3ac0cf8d7e9577 0x9ee13d837a833f 0xf469280b10af1)) (q (w 0x67e0cf81428163 0xe6a2bcc46d0cb9 0x268c4094abd918a 0x1a55ecabd157f) (w 0x147c3394ac58a76 0xb9421f86409593 0x11962328cc29597 0xa5c56ac1750d41))) (q (q (w 0x816102824295af 0x1efa232c5d908c9 0x56448c47bf9816 0xace19c82b295b3) (w 0x26ea56ccad910d5 0x1b405e4add82aa 0x48c44f40bd855a 0x2b7e1078316913f)) (q (w 0x266428e80d50f99 0x1a841978ca89333 0x209c28985191082 0x297c333848d14ce) (w 0x9452f4ae18b0e 0x2b82012c9990a3a 0x296c540888d1c0a 0x147416e848d159e)))) (q (q (q (w 0x278216ec8c51332 0x27864cc818914b6 0x944f088f505b9 0x223406987cc804b) (w 0x29fc289805f14b6 0x3064374405f891a 0x18141ef860b05bb 0x298c45c887110a6)) (q (w 0x223470281850c86 0x17c28c850b01a6 0x12343e680f514b6 0x17c28c826c81a7) (w 0xfec6a686610cce 0x296c3e680d31002 0x70468840d3891a 0xf7c59088711196))) (q (q (w 0x1fec3fc899d13b2 0x3d428c86ab0de2 0x214c56688c10f9a 0x942c383bb1906) (w 0x70602f88c51296 0x1144388d1106d5 0x199c33089030572 0x222c46188b90382)) (q (w 0x1f3428c848d1176 0x230464188530b5a 0x942c383bb159a 0x34c02f88c51296) (w 0x22341698b7a804b 0x941c180d710e2 0xebc52d848d01a6 0x963e680f51296)))))) (q (q (q (q (q (w 0x19cc3b284c3098d 0x133c26b84db0812 0x4c27b88bb1186 0x1162f38449004a) (w 0x28478782371a55 0x67202fc2730e4a 0x1da4044843b141e 0x1d545148d1b0d7e)) (q (w 0x14a4050c107021a 0x218459681950816 0x13dc45d888b1186 0x295a069c0250026) (w 0x1a3c42085bb0746 0x5a42368a770cce 0x1e2c3c7877112e2 0x17c4678a1f01a6))) (q (q (w 0x158401280130b0a 0x2cb422080a080bf 0x230c4678a1f147e 0x4c27b88bb1116) (w 0x10244ec8561004a 0x34e2bd8ac68143 0x12240508a970cf2 0x35e00f87a3093e)) (q (w 0x10fc22f8af505a9 0x15ec2d285bb0c72 0x27b20e0cc2d0c32 0x287c05088610946) (w 0x15840128013119e 0x28620489d90eea 0x2842ec8c7b0d41 0x1e8c06b81c1075a)))) (q (q (q (w 0xff400f87650e8e 0x17c46388c50812 0x11645c80451196 0x1cf41c68ce11605) (w 0x1b9c15182a70e62 0x2bd45c687e50dd2 0x231446187df1026 0x4c08381af0e5e)) (q (w 0x2af44298153004a 0x11602288c11172 0x214c02fc1531375 0x22e401a88c1157a) (w 0x9400984c11196 0x146b040a1808a 0x17441d6848914c2 0x161446680a1185a))) (q (q (w 0x1141d783b5118e 0x1160128013118a 0x28623884ad0a09 0x2d9a06bc2f505c1) (w 0x7a0e0c3a50b32 0x165c0e0426d94d6 0x232c352840e8383 0x249a139c8e110ce)) (q (w 0x386c6cb42d39a9e 0x7060e08351069a 0x3a17ac87712f1 0xa5c14e864108ce) (w 0x166410081fd0406 0x3e14f89330b36 0x70a1a6c0070ae5 0x844556400f801e))))) (q (q (q (q (w 0x16642cb8c8d1c5e 0x2314100820303fa 0xa5c0ba8d7286a3 0x28ac15c8dd506a2) (w 0xd462cb859d0f26 0x22543a183e91595 0xebc1bf892f0c06 0x10a418a80f509a6)) (q (w 0x2f5c10889e30ec6 0x3234717801f083a 0x16642cb893b1e76 0xe04462800f0b36) (w 0x80c10081fd06a2 0x16641d583511016 0xe147608d90801f 0x24bc12989ef118a))) (q (q (w 0x165c6ea82971bae 0x7f400788db0b36 0x152a007c2030402 0x159c49941fd8a3e) (w 0x266c204400f801e 0x80e560838e8403 0x367a1a8c5851ac1 0x3c1cd43a58a12)) (q (w 0xeae00789088737 0x2c6a1d6c00f0759 0x3c569440b801e 0x10a60078886881f) (w 0x2a006c00f0019 0x3c48b400b801e 0x131e0078c8288e3 0x2142285c00f12f9)))) (q (q (q (w 0x3c22e454b801e 0x165e0078c5488bb 0x369a2ccc00f19dd 0x3c7c3459b801e) (w 0x16b60078a6c8b3b 0x2a02301c00f19b5 0x3c5664639801e 0x1bc60078dc88d4b)) (q (w 0x4e23a1c00f1509 0x3c3f64139801e 0x60e00781828ee3 0xd7a1f1c00f07c5) (w 0x3c6f7435f801e 0x1e4e007881e8f1f 0x28523f6c00f1d45 0x3c4b547f9801e))) (q (q (w 0x21460078a4e903f 0x1f7a270c00f09c1 0x3c0dd47df801e 0x68600781a08377) (w 0x6aa315c00f0c55 0x3c25941ab801e 0x146e007851a8967 0x6fa443c00f15a1)) (q (w 0x3c33e41bf801e 0x192e007864a8cfb 0x2c2462c00f1575 0x3c0cf40b1801e) (w 0x32c5d08480801f 0xed418982010942 0xc7c21e8049011e 0x70c2568c688197))))))))) (q (q (q (q (q (q (q (q (w 0x67e123835d00f6 0x90a123c30d130d 0x23441cc839504a6 0x12061c1887486bb) (w 0x10241ae8765028e 0x6a246dc3950726 0x2402481c4c702ee 0xe64558490188ce)) (q (w 0xc140a34909872e 0x281248bc3950726 0x30b452f83ad096e 0x1202497c5851162) (w 0x7fc6eb4481922e 0x284c1d686190756 0x236c47885851162 0xcac42b48b18902))) (q (q (w 0x23d441381ad11d2 0xeb416f80cf01b2 0x9d413b83ab14aa 0x29346eb824903fe) (w 0xc1c1ca87bd0f7e 0x23c424088d10b0a 0x37041e241ad91b6 0x29543e1854b1ac2)) (q (w 0x9d630d86190b0a 0x23ac474851f0751 0x18d420d8a470912 0x9d40fd867d191a) (w 0xe540d6860b126a 0x23c42c28307072e 0x24220d6c8b111b6 0x6b60d6826d84da)))) (q (q (q (w 0x21d40d6838311a1 0x11c2d541ad922e 0x8441c9839904eb 0x6b60d6827791de) (w 0x205a195c91710e9 0x214475843f0aea 0x21d4175895305ca 0x1c20e89170ec6)) (q (w 0x9da1ccc3950726 0xc1c1cc89990b0a 0xd7447881ad11e6 0x1204468826d0902) (w 0x23ac21f8e6c84db 0x21d44a982e5106e 0x80448b87630206 0xe5c1ca8393083a))) (q (q (w 0x9b447381ad11e6 0x9b62448a96835b 0x6b60d683851175 0x68213bc1ff0e0d) (w 0x6b4195435d800e 0xfd42058512835b 0xdbc69888948657 0x19743138a6105f2)) (q (w 0x1400188cd0476 0xbe6230821d0b0a 0x291c54187870a15 0x23342c283a311ee) (w 0xe4c62584968727 0x874002802b05f2 0xe4e1a882f988c2 0x11842c283250c4d))))) (q (q (q (q (w 0x161419288f6872b 0x125a1cbc39308c2 0x11841ca839705ee 0x2e0a17bc0090726) (w 0xc9431383ad0b32 0x8ec2c285d513fa 0xc9413b8a548477 0x233423085850476)) (q (w 0x79a11dc2f70726 0x29d213bc8f705b6 0xbdc13b823b1a62 0x161423082f90726) (w 0xc6c35084288477 0x161453783ad188a 0x9dc648842884ef 0xffc0048a73092e))) (q (q (w 0x29d41d683dd0776 0x9de11d858514de 0x9dc33c8a310d39 0x7e42f28a5685ef) (w 0xc1e242f98c46 0x29bc53a848507fe 0x161413b83a30476 0x27ac3bd81668637)) (q (w 0xe0c2b780f514d2 0x2cac1e28a6109a2 0xebc6b686010f86 0x29bc53a83e90f7a) (w 0x23dc47a83a30476 0x19f42c2865d04ee 0x3232192c2f70636 0x13446ec85e50652)))) (q (q (q (w 0xc9431182f903f2 0x23dc1d18a6f0f7a 0xc6c17b858504ee 0x16145378a7512e6) (w 0x263c317856e84ef 0x161452342f78b0a 0x1e041b78a128637 0xe9c47b89c90636)) (q (w 0xbdc2fe85850746 0xb44646431b84ee 0xb7a192c58503f6 0x2a4c19288950432) (w 0x2d4c1d642198b0a 0x98a192c31b05ee 0x323453983810012 0x166c44982350c02))) (q (q (w 0x31141ee83bb1392 0x17f411d85850742 0xc6c13b82f704f2 0x2d7410f4235864a) (w 0x2240b0819c8477 0x6b407b8e0084ef 0xbde378863c84f3 0x1b0218dc67f0759)) (q (w 0xeb2192c2990536 0x1a04289436f87ea 0x120c1d643938906 0xe5e28484d0872b) (w 0xc5c72080491349 0x2674395858b0b86 0x161452a4399835a 0xf7660383ac8753)))))) (q (q (q (q (q (w 0xdac26785210ec1 0x124451684288837 0x2532240c5850012 0x86224bc8cb1386) (w 0x3d3a284c2df123a 0x10642848a5503f6 0x298424283dd0742 0x142662584810b0a)) (q (w 0x14221eec9c107b9 0x18640de84191ee6 0x312c24083dd0b0a 0x2a8428884468833) (w 0x2dc3c88ac10d2e 0x2c10c8f7f048a 0x1614555823514aa 0x26ac4ba40b794d2))) (q (q (w 0xc0c5518093052a 0x376432f8207188e 0x29a405b81fb05a2 0x1d7c30c8419070a) (w 0x98449b841f00aa 0x7a402e806104be 0x9241d38c4b0902 0x1562c283dd14de)) (q (w 0xf741fc84d91401 0x25a202ac0550b0a 0x2a4c16b821f03f2 0x25dc53d87f70c4e) (w 0x312c02a81e90922 0x1f342c283dd14de 0x1764d9807a80ab 0x1863db873d1c92)))) (q (q (q (w 0x6b4048808b0d65 0x26ec02789bc816f 0x72467e41e9835a 0x23414683988433) (w 0x43c18f83fd130e 0x16941e7868e848b 0x158c172425f8b82 0x126c3bc41b5836a)) (q (w 0x2c1c27a82eb056e 0x385445342d1835a 0x12c2181c1df03ca 0x1b1c2228277137a) (w 0x6b420484cf06d6 0xede0d683b687bb 0x312c01583c108c1 0x23b41c0807e8057))) (q (q (w 0x106662581230256 0x672182c3050fe5 0x185a16ec88505ba 0xb740c88d1f0826) (w 0x1ba451186e3115a 0xe3c433838d0456 0x22140ce86e70e7a 0x61c0c487948323)) (q (w 0xb7413781908827 0x674373873d071e 0xac44424191910a 0xb7614587fc8563) (w 0x10240e185b50d8e 0x107e43388e1110a 0x5dc0c08187029a 0x8ac6d287fc82ef))))) (q (q (q (q (w 0x70c36382bf04d2 0x10f42a485b500f6 0x221449888ad0812 0x6060d6886711c2) (w 0x10f403d830b0a91 0x12061f384d0830f 0x1d1c36484fd071d 0x136631686608937)) (q (w 0x144c28c87cd01aa 0x1bba06ac49302ee 0x24140bb85251f02 0x16c405d44f581aa) (w 0x161401e81cd00f2 0x3b9c1e282eb0baa 0x2400283c90802 0x5dc249851707d2))) (q (q (w 0x13d406a83af087e 0x5dc28985190ce6 0xf2620e87630926 0x28a405b83510991) (w 0x135c1e484010882 0x19cc1b5876307a6 0x2fc0048005083a 0x145c1f48931115a)) (q (w 0x35448285130a32 0x6b424981771246 0x6b403e83c286a3 0x8f413e8f4080fb) (w 0x2ec05a8d770296 0x1f441281d3007a 0x1e466484c701ce 0x10f4363843f09ae)))) (q (q (q (w 0x1024339836b063e 0x238428c8931115a 0x248c442810f110a 0x5dc28980d5120a) (w 0x248c27a83510926 0x2dbc330407d9196 0x115c37482b91446 0xd620a5c10f07be)) (q (w 0x2bcc16b83e11cda 0x9f6330869d0d32 0x199c35586d50ff5 0x52c442809b04fa) (w 0x1f429d86a510ce 0x124c0bb85130a32 0x232c06a890511c2 0x176183805c80fb))) (q (q (w 0x35624982db09b1 0x176465807d00b9 0x5dc289851901a9 0x66202ec49300ba) (w 0x248c2a6803f087e 0xa5c56087df007a 0xeb42c688471466 0x22140bc837513b6)) (q (w 0x16142ff809f096e 0x144c56789e90706 0x1f8431383811196 0x124c28b805d000a) (w 0x24200800902ee 0x133a02ec49302ee 0x1cec03ec301085e 0x241442380ff063e))))))) (q (q (q (q (q (q (w 0xd4c4a640d59246 0x251c28c81450a8a 0x1b54581886703a6 0x221434483fd0e62) (w 0x353406782b902ee 0x17447080050012 0x219a0a5c385059e 0x9f60e9819988ae)) (q (w 0x50401e89030331 0x353406782b904fa 0x43c44280050012 0x7340a24141910a) (w 0x246a680cf0282 0x1edc39e8203000a 0x232c06b82e105e6 0x241402e88e10296))) (q (q (w 0x35e06e8e68819f 0x276c06ec10f063d 0x33240c04141910a 0x2a3439a870a828b) (w 0x52e0d6841d13f2 0x33d20c0ccc90321 0x134213ec33701fa 0x50446542cf8232)) (q (w 0x50648283830702 0x134416bc0f51565 0x22140a0848f05b7 0x3fc55941418706) (w 0x241406782e1908e 0x33e442814101ae 0x241206bc57d1289 0x3a170c88505c2)))) (q (q (q (w 0x1b540d3800f8162 0xff407381d50a76 0x2fc1708117028a 0x2c602e814102ee) (w 0xa0400780730a29 0x75429d81a9034e 0x664442400f81ce 0x14ec37e800e80e7)) (q (w 0x504470817700e6 0x20940418656801f 0x232c1618ce703ae 0x1cc66482b080e7) (w 0xb0c087800f108e 0x50447080b11196 0x3e482888500ba 0x2aca039c0d51109))) (q (q (w 0x22144828083821e 0xa5c667834e8163 0x22cc0e9803d089e 0x24002809f0daa) (w 0x1bc522409f822e 0x122c04f83ad0daa 0xff40a280e701be 0x1cc05888cb022e)) (q (w 0x5040bb80bf001e 0x1202007c0cf00ba 0x1ce007848f0012 0x253459c84c70a25) (w 0x2ad4433832f067a 0x221442380fd0ab6 0x232c16184090d8e 0x277c0738144813f))))) (q (q (q (q (w 0x5dc05f8073013e 0x33c02e814111c2 0xc5a007c00f091e 0x94414486bd0222) (w 0x1e41488d2906ca 0x1a2439883fd038a 0x6b4198801f13c6 0x133c77c81b680e7)) (q (w 0x248c3c881c30546 0x6b44128931115a 0x71c0e68867039e 0xcd449888ad00e6) (w 0x28bc482409f8662 0xb0c03d809f0163 0x23843db878b017e 0x3c08a805d0282))) (q (q (w 0x27e007896702ee 0x2c2007c385001d 0x3c51280f50a4a 0x1740a088e1013e) (w 0x17667a88ca801f 0x248c04fc15904e5 0xd840e381cf10ce 0xd8404f88668163)) (q (w 0x2c43f589231aca 0x45402e832f1366 0x3c48a890508ea 0x1741c188e080bb) (w 0x2454117886680bb 0x27e1c188e1001e 0x24002859d0131 0x8ec4d983148163)))) (q (q (q (w 0x232c2c28a53040e 0xfac26b8058819f 0x13243f78313062a 0x1d94498893f02f2) (w 0x278c20e89930812 0x3560d688cb003e 0x34bc1d7857b1ac1 0x33c4a28f590462)) (q (w 0x1d943dc89e301aa 0x248c204841d003e 0x71c0e280790162 0x24540028383013e) (w 0x1744828115001e 0x27e0e6820280bb 0x23841c6830b00e5 0x1edc39e809f0706))) (q (q (w 0x45449888ad017e 0x17602e88cb120a 0x56420d82ed0ad1 0x22b4433807b134e) (w 0x6b447089151262 0x39c63d80ac80e7 0x36ca039c00f00e6 0x2400280990fda)) (q (w 0x1cc49140ad94a2 0x2641fe8291015a 0xe0c0e288e100f2 0x1edc39e86e1013e) (w 0x22b405f8009000a 0x232c08a800f1262 0x1761c281ad00ba 0x14644d387c71245)))))) (q (q (q (q (q (w 0x1ce02e816f001e 0x1aac2bd86670cc5 0x2514277893f1dba 0x1fc43c289931a2a) (w 0x25743db8409083a 0x53448a8bf3120a 0x5fc47080db01b2 0x5bc433800f000a)) (q (w 0x1cc1c288cb00ba 0x1760938054800b 0x211c1c28a491195 0x4642fb4005800a) (w 0x270c4ad85c280e7 0x27e0d68a868133 0x1ae2056c1ad0f95 0x6b400040b1835a))) (q (q (w 0x2fe0d686bc8003 0x1572067c1ad0d7d 0x6b43a940d5835a 0x36e0d68a2881b3) (w 0x1be206fc1ad0ea9 0x6b43594115835a 0x5060d686b6822f 0x1f720a2c1ad086d)) (q (w 0x6b45c94177835a 0x6660d68d2282ff 0x35aa0d4c1ad1a35 0x6b40a741cd835a) (w 0x75e0d687c0829f 0x39f2118c1ad1ced 0x6b44fd423b835a 0xa060d689bc84e7)))) (q (q (q (w 0x10d2148c1ad13c9 0x6b429542b1835a 0xbce0d68e5c85c3 0x3b7a180c1ad116d) (w 0x6b47a3433d835a 0xd460d684e6869f 0x21921acc1ad1005 0x6b402543c3835a)) (q (w 0xf260d684f28097 0xb320c7c1ad031d 0x6b417642cd835a 0xf860d68a1685db) (w 0x1a2a1f5c1ad0e71 0x6b425d4401835a 0x1660d680588837 0xf5221ac1ad0a05))) (q (q (w 0x6b467843d5835a 0x113e0d684b0886f 0x32a05cc1ad0171 0xebc3c640cb835a) (w 0xfa41c18885099a 0x104c3e6851701ea 0x1fa0d6c48d14b6 0xe0420486c70706)) (q (w 0x2214177882480ff 0x15bc3e38a9b087e 0x1c20486c70eca 0x35c203fc1ad00fe) (w 0xfa44a286ad04c2 0x1a24582886f1446 0x24543ca851f08da 0x1fc26884911246))))) (q (q (q (q (w 0xa0455942ef835a 0xe0c442840d1a42 0x147c5648d1f085a 0x24c459781b507de) (w 0x24fc4918915115a 0x288c20487850eca 0x6b41fe87470d12 0xbbc20c83811196)) (q (w 0x134c26883af08da 0x47c442407f80fe 0x3d45248ab3108e 0x1fe1c088cb00fe) (w 0x1620d6c1af05f9 0x6bc2f540598b22 0xbbe4438572836b 0x203217ec4df1421))) (q (q (w 0x1f5c43d43ef9346 0x54c2da4413903a 0xe341558efc8833 0xaae1fe87470386) (w 0x120646489c31291 0x144a245c2c5062d 0x25dc4cc44b1891a 0xf061e08cf68977)) (q (w 0x372a264c29d1971 0x5344dd4047808e 0x514261818e899b 0xc7a26cc1090982) (w 0x73c270407d80fa 0x139e1348ce089bf 0x13ce4398ef31069 0x15e220fccc9083d)))) (q (q (q (w 0x13d64c289ed0cce 0xd961b2804f06cd 0xc2e2a4830b0879 0x298227ec1170d75) (w 0x112401f45038b0a 0x1562285c0930a13 0x2c1a292c51f0f76 0x1f9c26d852b89ae)) (q (w 0xed423d847500ca 0x10243c287750d8e 0xed4521840880cb 0x156e4b188ca8a97) (w 0x157635389d3036d 0x270a2bac6e702ad 0x33a2bccab71396 0xc7c21e808f02ba))) (q (q (w 0x222c461841b04f2 0x106e20486c704ee 0x110416584070ce5 0x9922ccc4090eca) (w 0x23c2394265855e 0x147c2ae4473833a 0x292c01b843f0c16 0x3c3c11f8667047a)) (q (w 0x15764658ee516d2 0x641e78117089d 0x57427f82e50596 0x50408944ff84ee) (w 0xf7427280da8227 0x102436382770502 0x169630c83ac87bb 0x20f22d8c119113d)))))))) (q (q (q (q (q (q (q (w 0x165435d45c181de 0x92c128864f022e 0xa422f2c1e10586 0xd9c2da824b04a2) (w 0x7c2148c3fd0d92 0x161464645eb84e6 0x17162e288668bfb 0xeb2135c26b0c2d)) (q (w 0xfdc30146018776 0x7b40f58a5487ef 0x2ec21080b28c5b 0x10862c388408177) (w 0x275a317c127145d 0x1b0406f463582de 0x19764ca86a08caf 0x134a32fca491901))) (q (q (w 0x1a8471382238446 0x1e541c6832f1e76 0x1edc39e81ed053e 0x70c0fa81f303ee) (w 0x7ce1c2888d0cbe 0xa420facc330b51 0x7c3d181f50b22 0x44108807b066a)) (q (w 0x72409581c5029a 0x5da0fac1f3012e 0x18c468f84450952 0x2b245978ed50c8e) (w 0x1a2451185a10a3e 0x23040fbc7b70e7a 0x5341c281f5117e 0x72409581c502e6)))) (q (q (q (w 0x1da0fac1f3012e 0xebc15b85ab07d2 0x4ac5a484d308da 0x7c3d184090f0a) (w 0x247c0fb891080ef 0x7140a68173190e 0x7d409580970392 0x1dc36741f583e6)) (q (w 0x2ec05a829708be 0x235424283ad00de 0x7240e2814d02e6 0x2374108812b012e) (w 0xef401183851172 0x29842bd827480ef 0x84426983af00ee 0x22e40958c8711ba))) (q (q (w 0x10541ff4077870a 0xebc0118aaf0e66 0x84403b84d30b12 0x22e446b8c8711ba) (w 0x4ac0e2817303ea 0xe140e481f3012e 0x3ea478f40238706 0x108c0d3407787fe)) (q (w 0x18fc6c083ad00de 0x12037c6f105ee 0x262c14b806f053e 0xff450d80770e66) (w 0x13442c4848701a2 0x72431783850bee 0x49c10c807902de 0x162b3800480ef))))) (q (q (q (q (w 0xbec23889cf0509 0xab40d381a5001a 0x1bc05780ab055e 0x124424380d1000a) (w 0x8640b781c9070a 0xe0c0118077024e 0x16011812709a2 0x379c3508241047d)) (q (w 0xabc31b823e801b 0x3600680b3016a 0x171c1c2811f0509 0x1a41bd4023800a) (w 0x724006802280d3 0x19c04a8003070a 0x3600285c7023e 0x240b8827b01e1))) (q (q (w 0x19c0e485c7023e 0x5c403380f100d2 0x47c0e48009012a 0x4cc02040238b8e) (w 0x47c006802303f6 0xc04a85c700ce 0x160e48383000a 0x3621e8c7101c1)) (q (w 0x8e058875907e5 0x63c0dc83cd0329 0x18e2020c52d0476 0x1be3fc80698746) (w 0xdfa03bc15d0879 0x90a00bc0170032 0x34a200cc04f00a2 0x13040a240798332)))) (q (q (q (w 0x2dc69040ab820e 0x22640658910815f 0x2ce06c879c8163 0x3b7418b82b90c51) (w 0x267436d40b58422 0x34612d868e8177 0x386189807d123d 0x111421d876901b5)) (q (w 0x1dcc3b184c30a52 0x7c20e836b099e 0x49e4508c9881e3 0x2240ce80510a95) (w 0x130c22289ed0632 0x4344ce87730ec6 0x7c20e836b099e 0x4ae1da831307fa))) (q (q (w 0x242a099c0bf0e05 0xd54791414592f6 0xed4261817e82df 0x37844a18b210892) (w 0x3c3ca417189ba 0xc0c0b88034832b 0x1e8c20487750eca 0x24c409541a5803e)) (q (w 0xc0c0d28171127e 0x1e8c20487750eca 0x234c0954171803e 0x30443988d9111e) (w 0x1e8c181812a834b 0x185440d41c5803e 0x7840ef82948393 0x7d655e885283e7)))))) (q (q (q (q (q (w 0x7de39e80f50ae9 0x3c62120c4dd00f9 0x146426381b7007a 0x43c022403d83a6) (w 0x22d40658942808b 0x3c2070c0e109ba 0x25542e142759186 0xa4614c849a84f7)) (q (w 0x160427a80ad0f39 0x1e7a056cc6b0af6 0x24e217dc581019e 0x10b40d9437b9e12) (w 0x270c47241b38ce6 0x67428f81b2877b 0x23020d9c4090d8e 0x270c45f43ff9386))) (q (q (w 0x108e27280de882b 0x239421dc51f0c61 0x1b1c4dd8559028a 0x85a242c0930812) (w 0x1c042e4866b0566 0x33c0a087b101be 0x51a159c29b0036 0x1d3405f83f3003a)) (q (w 0x2a3414a83630cda 0x56c14d82990566 0x26ec36d838f02be 0x235448c8b2d0b32) (w 0x7cc242890d1216 0x27643a38a1b0126 0xff43e986c70eca 0x18942cf86890812)))) (q (q (q (w 0x154c452886e86c7 0x236447288df10c2 0x57430f851f137e 0x234a242c14502c6) (w 0x121407a8b2f00aa 0x26ec55986f5028a 0xd8c20486c713b2 0x12161188d2886c7)) (q (w 0x1d1c2ee8b2d1a3a 0x10241fe81c313b2 0x2264486890b1232 0xe6c40a436386c6) (w 0x124654d8814890f 0x233a254c94f00f5 0x121c4ba44c1956e 0x102436380931346))) (q (q (w 0x102436386f506c6 0x25d4480881a890f 0x102436380931346 0x2f5a1b1c363090e) (w 0x82243c8e50886 0x234c4df40218776 0x12fc46044c391ae 0xa4614881c2897f)) (q (w 0x112414344f587fa 0x156646b88e10aa7 0x6ca2bac2810d75 0x6ce0b184090f0a) (w 0xd8c2d0c56711c1 0x7be0f78e488c2b 0x1ea30ac6070c29 0x392448a46298886))))) (q (q (q (q (w 0x1854317c3fd0e8e 0x268c40a436386c6 0x26743b284fe8c2b 0xff420480350ce6) (w 0x289c03d40359376 0x18c64e188b889ff 0x18de220852d036d 0x1b041a8c35107c1)) (q (w 0x28ca323c637067e 0xd0c19f82171a52 0x2e605c83e0867f 0xe343a289d90c6e) (w 0x50405f8701067e 0x15120a0c0fb04f2 0xcca13cc8550a62 0x347469486170462))) (q (q (w 0x22cc2cc829b0532 0x239446b8b2d1eb6 0x179c0d788d9111e 0x1e2c1fe87470c4a) (w 0x384c68f43338f6e 0x5041a48671057e 0x70c14d8299071a 0x57c0ad8ab30126)) (q (w 0x22d449389bb029a 0x1d1c183859f1272 0x1f4c3db87f107fa 0x1144354433f8d12) (w 0x19a41a1cd1d0a8a 0x11461c7829b0532 0x286c3a3809303e6 0x197e3db87f107fa)))) (q (q (q (w 0x179c1b18333067e 0x3e6446943338c4a 0x288c39e8342867f 0x3a4a1a1c6e90dce) (w 0xccc46b86638886 0x19b64d188288cd7 0xc3450d81e910fd 0x2acc1fe807b09f2)) (q (w 0x24e445a88cf0586 0x30a4195860283d3 0x7a42f3865e8657 0xcce31283330cd6) (w 0x16ec3b382070c91 0xa7c5f188b31466 0x1926049894d0892 0x154e32485530cbd))) (q (q (w 0x154a324c5671299 0xccc49583330bce 0x22cc1a084848667 0xff4749836b088a) (w 0x223c46c8553947e 0x24bc06088d311ca 0x19ae46b833306c6 0x22cc1f487670139)) (q (w 0x3d6c288c29f0a22 0x19ac4708449035e 0x19ae199858511ae 0x20a4366806713e1) (w 0xa5c14e83fb1556 0x81c10e8a3314fa 0x174462288cd1cfe 0x1cdc6168827075a))))))) (q (q (q (q (w 0x133449785851656 0xac43ff468b8126 0x286c1bd81f31d26 0x43414d82990fc6) (w 0x26ec0e187b707fa 0x1a5e26e809300fa 0x24bc060866b0d16 0x63a345c33306c6)) (q (w 0x23c3c581a90c6e 0xc7c03e87b7087a 0x90449c88b50d67 0x24bc060868b008a) (w 0x116335833306c6 0x24c4a684490a21 0x144634b80c08483 0x16142468a130851))) (q (q (w 0x16141b182410a22 0x116022866b0666 0x43415883411a41 0x2acc4dd81c300f6) (w 0xd8c49780c10483 0x246c44e866b0666 0x1144958045124e 0x2a4c5548a66808b)) (q (w 0xac28e83291a9a 0x33d2194c58500aa 0x120c2874333821e 0x19ae76986a50b2e) (w 0x1a2e1fd8f991ee9 0x134c0a981f71c91 0x1a9429d83bb10d6 0x1ff20fbc8e506c6)))) (q (q (w 0x3924049873d0dce 0x1e6c0fb8c2910d6 0x1144728f99193a 0x1a2c335894d06c6) (w 0xb6a0fbc363008a 0xfd41fd8ed30816 0x133428a42db8cd6 0x7dc335c1a30817)) (q (w 0x79c6ec41f786c6 0x3e6464e8f5f03da 0x11416d81f707f6 0x1f7c7b041f786c6) (w 0xb6e060866d1566 0x14dc2e884b90b35 0x102e205866d8d4a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(2,1008924524702572689),(3,121510666362994),(5,98967590600843),(6,968324503526694938),(7,131956093378672),(9,14362787926),(11,517972787932028935),(12,58830448975883),(15,420),(16,8892371093253386739894),(17,262470491963684835303855570950),(18,986406528108871734),(19,1013431425616298014),(20,1121525515335147634),(21,1058472920454586482),(22,122105197377608961839251470),(24,183632065593358),(25,9187514500331542896742),(26,34155844189827213098762271),(27,1121528814205984944),(29,8080619744875436965902),(30,7139955416177934712275094811541601),(31,8080619713538214322190),(32,1010265470147019751397685649430),(34,9150643533480996585503),(35,517972787999858726),(37,2170465433432160292279460705812498),(42,1058472920454709362),(44,4132543599405718667321),(45,7584096285),(46,8671010164365583343730),(47,3959676957),(48,16644964534),(49,9187577554025263587538),(50,2332732150294759455681989266628614),(52,8523382168583398826098),(53,12322825909438941159438),(55,75264155653179249926963314),(56,12322934001328025952270),(57,118207768846450),(58,252231818252902422),(59,50029859618835),(60,247615512838154366534862200838),(61,56),(62,436897548205285398),(63,1080982120619196528),(65,5838921759),(76,544983387358879758),(77,123708548309137),(78,1504264404458881038),(79,32342455257716895141478406),(80,517967839459205205),(81,3547153),(82,815239503753166984),(83,8120623152),(85,1012735900725291188674200068119),(86,4193041049794816045678613564088071540739694679),(87,3689583028862850318351),(88,69521277921717156292321302),(89,1598832848935682120),(90,108210298300753607003660310),(91,213857293451279),(92,555399310875267252374268623907654071304198),(93,29058392086),(94,72845455256526777952116872),(95,1823976541990764550),(96,14362820694),(100,85232590958001442349342730),(101,34458186293667913147867158),(103,1841990940500246534),(104,62476170260689030679289810233936191522),(105,13208990287238907355206),(106,123623216985037856336625674),(107,8855491060922825105507),(108,1824012830304206920),(109,1747451636638908488),(110,47832447049742),(111,1837523629186318408),(112,5030607101827737733032059194302486),(113,15089945617882889461794),(114,66528171925611),(116,83572547788824),(118,3547313),(119,123709487775768),(120,34458075644730321173930054),(121,481938492549750801),(137,212942008510136900825406062598),(138,1769969634775760968),(139,1751918947952836614),(142,824242854582894622),(147,9187564043222757023858),(149,284757342565278252218162888735),(150,968374535332282392),(153,1328580582980009990),(155,136351656951838),(156,596734554919356978718689050764),(157,101712409665628),(159,19193389082),(160,138851823021217643896936267072541667999754),(162,8265123232001669980187),(163,183623408467999),(165,2170465433432160301288859185176594),(167,15089589791726120427526),(171,157232243359766),(178,2039900),(179,157232243326990),(180,1540279456911474758),(182,884828),(183,9187293788211378331798),(184,3925268754930880626284177529336721277031473183),(186,1515568),(187,36272091640008665385730100),(188,1080990366620844071),(191,465561775549407417097021457150760244756511),(192,594267439737468362622057021454),(193,132506251927705),(195,32439284260890),(199,15052993577442018517068),(200,594258977182745922239916621838),(201,36574175471421786637598734),(202,1080984316354281584),(204,14942272545964605792262),(205,193520556802136),(206,157232243359758),(207,4427732050177401061410),(208,8892366595152122929266),(209,14832050291),(210,5030592243527608365312123882709050),(212,15089702383366206349318),(213,8302003195060381950066),(214,981886983817388059),(217,53332421337119),(218,8301854571868054609943),(219,193520556802128),(220,1540279456911376406),(221,8634089656823047585906),(222,1080993112984207494),(223,1013431426623348850),(224,9187518997881440100524),(225,48),(226,569487178489068539521494867999),(228,119856432029786),(230,31133529438102815655477258),(235,33853944816845430664527916),(238,1035928528602734689),(243,91819019944070),(244,9150404781670534701087),(245,98416089710726),(246,124804368777350),(247,62128514359327),(248,14905419600110310195234),(249,20267163662),(250,123707272380444),(251,614089292400815114054540353567),(254,62129588412507),(256,47834259308566),(257,21476802704),(258,13060808273374600577066),(261,1540278906820018198),(262,13208413748962376736809),(267,10847144912192706764806),(268,5866771763054372855950),(271,100066833784966),(272,8670960626971792859293),(273,1049465171444154502),(274,8302030238648714027038),(276,4243188036148790550542),(279,62678270173213),(280,1824012831176761416),(281,925752),(282,1058472921126355058),(285,1837523630058872904),(287,1121523862779265176),(288,4464562473633164050463),(289,58830449360938),(290,4206249493862954754079),(291,30239791308823),(299,1630361895557357579),(300,10994736881380184383498),(301,33853797224871843798065186),(303,113652235457531251960594505),(305,102266125508746),(306,1085494517749325969),(309,277331515939561726010708000802),(310,1121520566727778418),(312,1121523863047790743),(313,1823976542863245327),(314,450644632264811159645227368502),(315,157236269932555),(316,6862891423489994793018),(317,3209985700643714883598),(318,517946396431867929),(319,1121528813870252205),(320,14351814606019314769930),(321,136905372786869),(322,16644489368),(323,66528037576784),(327,481941791085092944),(328,15975393833169533190186),(336,103371643899066700337438802),(340,9150639005135377670199),(341,136351656837233),(344,14351832620417824284678),(345,11053888577627318895701843173800045124522501881866),(346,116004987035722),(347,1558295504352788506),(356,11289668611578937106450),(357,183623811153934),(358,1837530777085706321),(359,118211594100883),(360,2121223767992764310939437550431490912765405526086788464646),(361,1117015867520909405),(362,183623811121166),(363,1237023),(364,104580717184546428888506450),(365,74961702837346156751552543),(366,10551803349480799199261),(367,837769598330101906),(368,15052993577442286829597),(369,9187559539076192723097),(370,183623811153990),(373,183623408467982),(374,47189622319132747471753213505681203226),(375,132506251952285),(376,26390359621646),(377,63140358268550226789391938336443473954),(378,9187564043226314358899),(379,1085497266796888209),(380,5030631864561997070001467347763314),(381,34458297014635613919461382),(382,463924093771833369),(384,34456525915544701768908806),(385,196828017123363),(386,5369282591),(389,265743717787492378),(393,56630755123222),(396,2332724718724998253256490438705158),(397,1121531011081502901),(398,9187518997333362139250),(399,2080555022),(400,216193674915266574),(402,1842027226665984034),(403,7933045807684426907800),(404,8671010166568364990578),(405,71032509456158425533882522),(406,30789547057174),(409,4243142982560129671199),(414,222846737750271085600548470799),(415,614085967411958710014403354682),(417,5821351172800628498122021305384994),(420,614054529363309102598229131288),(421,55315034689386229911437448),(422,1013429777355505778),(423,14942272559708702466054),(424,15054128486197920104473),(428,479173069921986521708086463953181520019462),(429,136351858475181),(430,8892366595151988711538),(431,1085491220087267537),(433,1117019715812147231),(434,172627285393419),(437,6510313560),(438,252227969492369422),(439,1058466323184050376),(441,9187559539076595515507),(443,2066283061724846407694),(445,206724829847640),(446,3691380761),(447,517972787932479526),(452,56628540162079),(457,1035948325248606362),(458,986406530055766216),(459,995415928602189974),(460,8782565635006407006921443971874822),(461,15100780689),(463,16107421726),(466,995413179554685074),(468,9150643533478043730034),(469,1085496717980836020),(470,14228750536),(475,247614305093047990154204168202),(478,1441288232683126839),(480,1044962121572868231),(481,1860211499453399071),(484,297135835857889432578000748568),(485,58829979230234),(490,2454458798287142560720491316052002),(492,66499000698567076326113426),(494,20106601917395091232701871271897718807),(495,1288061931101593622),(496,1837662168725332056),(497,1035951623783448776),(498,136355549880457),(499,8855405529915917942896),(501,86744117343064128867246106),(503,10470162460),(505,12175328519691929477130),(507,8080597252170094690443),(510,432),(511,1441275038275674208),(512,940871004143085929498698784802),(516,428),(517,8892371098751683084319),(518,56628540211214),(519,132506252378321),(521,1008893187614048282),(522,1441271739740790874),(524,32438411845661),(525,6715051742025534922777),(526,424),(527,1080966175754780784),(528,9150639029330808291442),(529,123314898163171308555829320),(530,9187564043223025680528),(531,9150422813659485626426),(532,9150643533480191475826),(536,8080637785666051260531),(538,53171148218447224378777975823697911814),(539,143617366974359995321851920390),(540,517946396431958042),(541,8120967259),(542,2080587798),(545,1116994974383554617),(547,8855419042361449373723),(551,14315123814493904920648),(552,114859759324595730057609250),(554,13577312604388663763017),(555,265739867886166038),(558,123709286916241),(560,1058472919313989746),(561,1504258905759424519),(562,9187564045973415370897),(565,1035927979517337616),(567,58829979705429),(568,1121528813870358643),(569,57494911871600691456569509940507697178),(573,517970588104065111),(574,12470404365078758055954),(575,12470512451469814947858),(576,1441288235905368170),(578,30226724577590380274786338),(579,9150422830153904881722),(580,120410819158130),(581,11437499269896189689875),(582,120410953375858),(584,8302025727352169250832),(585,120410684416114),(586,8486484175187554664563),(587,1441288236308021360),(588,4206294548001371447310),(589,130870426281324815894020138),(590,120960977133715),(596,136351925338170),(597,6715331001493094449206),(599,136905372401833),(600,990912328974418034),(601,9187446934790850691186),(602,1117024664621293736),(604,177),(605,8338914727844826472562),(607,67706560923137462866722847),(608,94909827244530060749135898),(609,106394622720071904069902394),(610,1121528813869342812),(611,121510733349021),(612,20267221009),(614,1269791),(615,6510280784),(620,55497297305169081291358455222612803607),(623,1085491219952558233),(624,132506252435616),(625,716156463526002742),(627,2312442300053332911963914759372818),(628,94912114339020486635610161),(630,991287),(631,1058472916428152946),(632,3547249),(633,10552375366564174291002),(634,513465337061490730),(636,3959832618),(638,247603725516224686323537100806),(639,136354475720800),(640,53332219920413),(641,71032915243979706371031154),(642,63779392733266),(643,335897),(644,8080619722335448195086),(645,986403774699151391),(646,986406528176250994),(648,74961296860306614174310431),(653,8523391177982414659698),(654,1017933926738837618),(658,3579078221850168516622),(659,8634062633022300176498),(661,16617317566374991582825625049872089094),(663,8634067138825045057740),(665,544999334170386520),(672,7785513052),(673,10552519480646496935950),(674,8121114716),(675,132504910127280),(676,3959832602),(677,56630687907854),(679,7785422939),(680,1504258906900848657),(681,36573695829054822650495007),(682,8892321555856307388570),(683,10604380190),(684,1080987068354469946),(685,8855274924974552252467),(686,5050891974619148888373143987249206),(687,7181131826),(690,8892389092256384262289),(691,113),(692,53332421509149),(693,3800421136335905357838),(694,11807033228536776048688),(698,2028377149487147582856308617043978),(700,544998780790300698),(703,194620672491619),(704,194621209395299),(705,15705333875),(706,129208120270962),(707,15705358563),(708,15436898419),(709,1288077325875011610),(710,3691241497),(715,132506252443860),(716,6510190606),(717,1085495068646342832),(718,123705595469969),(720,16107651130),(722,1085497818096500936),(726,98967590625448),(728,8265109703064537874528),(729,7785513016),(730,3959767066),(732,2080555025),(735,30788406132753),(736,118207701319704),(737,1288077325875011598),(738,1117024659453141020),(739,716158662482206859),(740,13282160193960348811304),(741,1013393482733314071),(742,13282196226605859799080),(750,66526963793951),(751,132505983885488),(752,56628540162062),(753,2312442299146564760276648040136722),(754,61479127524810860449049739063277535238),(757,247603725516224686324409581583),(759,50032745373715),(762,12987624852550708895836),(763,118207567519858),(765,7416298266895443984529),(766,8671014676762847412338),(768,1040449725651321031),(769,986399382491603098),(771,6107389983),(775,1053963273782337650),(778,12483428410),(779,277331515939561726010775109666),(782,1058458625931436205),(783,193520556793933),(784,616566986015657720641381187614),(785,131957301805228),(787,124258908258418),(788,136351925583930),(789,1049462423068270706),(790,9150395788766475239538),(791,16107913306),(792,1441254147554746426),(793,7181131802),(794,66496823753066854348906636),(795,23623114829),(796,8523382168583935721586),(801,8670956121169920614514),(802,185),(803,871540014381323158928704684057),(804,16644964472),(805,9187564043225106022514),(808,7748470262960195641433),(810,134705409843314),(811,247613398103517349159771635746),(812,5903674260600472608903),(813,63225878470682),(814,1121522765482574008),(815,544998784347488287),(816,134154512908402),(817,9150422830152696676383),(818,8301935639966459764766),(821,986399377189658655),(822,1085494518890602715),(823,1035951071812124711),(825,6510313552),(826,120402764980251),(827,3210102802481504575502),(828,136905641074802),(829,136905640812658),(830,9150643533480057020530),(832,126458670014677),(833,134704402956403),(834,136355885252788),(836,416),(838,72846082387277389140992030),(841,931039717331005828323848421448),(843,9150130049447002333215),(845,1121530463808970936),(849,1121530463204581529),(850,123709890977992),(855,1013430326641557661),(856,189172077151043598),(857,30226724550561634476875798),(858,193520556769309),(861,14315123789751604543522),(864,15089887040847405711394),(865,136905372393641),(866,1966224),(867,3514655),(868,3547451),(869,66527433523256),(872,8634112177563386011744),(873,8043618185727237677083),(874,29060104336),(875,123155906297878),(876,3186971),(877,19193389078),(878,3318043),(879,3350811),(882,3514653),(883,3383583),(887,8080367511959618904086),(888,132505379938449),(889,14499591230488700059682),(890,157236270161951),(891,14794739135668052885538),(893,3187043),(895,3186983),(898,3186987),(900,14905446625006609326090),(902,277331515939561726011110653986),(903,50029859676174),(904,58829979246621),(905,202317723689040),(906,4169432579003291844622),(907,3186995),(909,12618090917005437362198),(910,3350835),(911,1035907085977772054),(912,1450040),(913,131957301944492),(914,1121528813870399654),(915,170979024748575),(916,1292563332980850710),(917,3547447),(918,8633787858466026315806),(919,963870386419859479),(920,3416379),(921,1058470170803519626),(923,1017933924591100018),(928,1062978718434410635),(929,8043744285425212391538),(931,3547457),(932,1540287703248683030),(933,2028471242300489109506482273075206),(935,3318099),(936,3318105),(939,3187019),(941,123155973406774),(942,8265123216608574701598),(944,1080983763846643793),(945,3481935),(946,3514703),(948,3187027),(950,711649014735487006),(952,1121528812528042168),(953,3449175),(954,3514711),(958,837748702038335546),(959,50031738830877),(961,7932775542222855159822),(962,3514715),(964,30238918754318),(966,40686628102166),(967,98967590600871),(968,131956428898385),(969,968390481808908423),(970,1080944184179867760),(972,123708548259985),(973,1116972981198831736),(976,3383655),(977,3449191),(978,157232243326993),(980,5829819672029389119510),(985,886437612163849164542370693178),(986,3416427),(987,413),(988,3481963),(996,1121528813870276723),(998,120410952876146),(1000,126458267320529),(1002,183631797157902),(1003,2080587793),(1004,1058466873409265803),(1005,1121520016501768337),(1007,123709756219537),(1008,842271545871089778),(1010,265738768374538254),(1015,1612345848116207671),(1017,183623811121183),(1018,75264524655623512339390578),(1020,75264155635162102235725938),(1022,1288061931101593614),(1024,986406529451376754),(1026,193521630584920),(1027,136901480063090),(1028,9187564043226246914162),(1029,136904768651379),(1032,1414180314733232157),(1036,4685796232327918672635962653196402),(1039,9187564043223227007144),(1043,1017933926604423282),(1048,75264118741659659755913366),(1052,9187564043223428407410),(1056,1117016966630621298),(1060,1121511768218574962),(1064,8892366595151787335794),(1068,136904768413849),(1069,1044962121572991159),(1072,1585333595798208599),(1076,1013430327111688306),(1083,136905372541043),(1087,960732748074450556284108587042),(1094,819735405792378934),(1096,837749804301860922),(1098,1058470170803470504),(1099,1116971880478400527),(1101,707150362641645626),(1105,1121528813467541680),(1108,8892168412026620747834),(1111,9187564045425672847533),(1113,3547184),(1118,136904768725107),(1122,524942495822559030177147486344),(1126,1058473471284658290),(1129,9150593984536695742522),(1137,1121528264047370354),(1146,124259646742642),(1147,124259109585010),(1148,819742001720664094),(1149,12618036865013211652127),(1150,9187564043225575850098),(1151,56628808704011),(1155,8855495625552462184620),(1159,11437373171306787553299),(1170,9187537021627811831922),(1173,16107962464),(1174,194069171585038),(1178,1121528814138876018),(1184,8043600154838469697559),(1189,120410953269362),(1192,70730278001254219290083443),(1193,1504264404458881094),(1195,196819561537571),(1196,2941249),(1199,9150638968851158327395),(1200,1121525515402666098),(1202,11437373169657520209951),(1206,2941215),(1207,136903225057395),(1210,10552519497145680912398),(1211,1017931725836279922),(1215,3383599),(1216,1504325985364426766),(1217,1585320401054597151),(1219,458800),(1220,508960090381082646),(1222,6510313489),(1224,990912325082046578),(1225,3481959),(1226,128108541436114),(1227,1666447868724928562),(1228,8338914727845095194738),(1230,3547423),(1231,1360143716006101034),(1232,63779392602162),(1233,17),(1236,1116992773749678110),(1238,2621457),(1239,1017933926738862194),(1240,1360145915297792014),(1241,1117024661197946937),(1242,9187577556224219463794),(1243,282280554095039643588122443794),(1244,11437526324480443850790),(1245,253978),(1248,118211795402866),(1249,21475827767),(1250,126457864577158),(1251,1441288234830872631),(1254,32439351525418),(1256,1121520564580032626),(1258,1008926173902274590),(1260,3514721),(1261,131951999451151),(1262,53332421509168),(1265,3449143),(1267,126458267345010),(1269,1085491219281461263),(1270,1540287703315832914),(1271,58827831959600),(1273,594245071879327059109264850984),(1274,8486322015906839584791),(1275,103972048137830297382748184),(1276,3481903),(1278,9187537018878160076914),(1279,1080966171660525626),(1281,3383607),(1282,1058466873409724530),(1283,202317723697169),(1284,5866753748655930482823),(1285,172635338530842),(1286,6774587281134563412350251209130054),(1292,14316384944985584926754),(1293,3547439),(1294,1116979579207491614),(1295,9150593984536427307062),(1296,53332153016342),(1297,3416445),(1299,1117015865104793657),(1305,3221536782),(1306,3383631),(1307,175938504687671),(1308,3416411),(1309,8634112156672665083962),(1310,8634112154473641828406),(1311,66526963753040),(1312,15053083657681976754216),(1316,450585),(1317,136905372598441),(1323,8671014676764995158130),(1324,56628540211242),(1325,120410952753266),(1326,123159933321309),(1327,1099002568590942322),(1330,120410080493651),(1331,1049459124130234482),(1332,1058472916629209118),(1333,3449203),(1335,129207784546474),(1336,1121520564311597170),(1340,8670987648570161209459),(1342,1116972981198831730),(1343,990912328974811250),(1345,9187537010630480781426),(1348,134704335847539),(1349,1116979576859156510),(1350,1360145915297710094),(1351,3221569550),(1352,1085494517279621265),(1353,1058473471284396146),(1354,1666398390298755122),(1356,136901345615986),(1357,123709823328401),(1358,1117021362931564587),(1359,1121528814071316649),(1360,10604380175),(1362,1612345298024710199),(1363,517973337956999210),(1364,129207784136843),(1369,253974),(1370,30790016974870),(1372,9150598470542459920441),(1374,123707273224246),(1375,12214992950),(1376,16107307057),(1377,208914793455708),(1378,1013431426622922866),(1380,6510305360),(1383,120410617782426),(1386,16712007728),(1387,16712007857),(1388,9150566931048664883227),(1389,16710967353),(1390,6107160605),(1391,1396146124410241031),(1394,15101173920),(1396,9187564044875917443254),(1402,819734300642762767),(1403,1288077324264357913),(1409,1414162721943052317),(1410,53332421525578),(1411,247615514018863101733507317766),(1412,127007620407462),(1418,1121528813870252208),(1419,1558304301049438237),(1422,208915330392156),(1423,202317723697249),(1424,193521630584924),(1427,1657386792527921249),(1430,193522167455817),(1431,6510305368),(1438,36271648796553706417479720),(1442,126458267320520),(1444,14430126215),(1445,136905573720217),(1446,837768498281513018),(1454,136904701657257),(1456,1121523315976364201),(1459,1044962122311319752),(1460,136905574195431),(1467,7302553858654636807934968194465862),(1469,986403780672577675),(1471,1062978719844090060),(1472,1085496168627699916),(1475,1693481561117065304),(1476,27649802332),(1477,1121528814205984976),(1485,1085491220019650705),(1490,74962256293718157952106630),(1497,1040449725516931207),(1511,1080993118353596618),(1513,14428987415),(1515,66528171720760),(1518,1080963972637270070),(1521,62129386946608),(1528,1378133375638200343),(1529,118211594150041),(1532,14020070494803673833564),(1534,229256295506012),(1535,1085494518957662409),(1538,118210789040281),(1539,127008023060630),(1544,2621617),(1545,1040455773166428295),(1547,127008022667399),(1553,127558852821063),(1556,1058466873409249419),(1557,916177787583101432530488442964),(1558,1085496717980950733),(1562,1630361895557636173),(1563,13318999609771288756258),(1567,1058466873409495179),(1569,1058470172011749515),(1570,127008761258150),(1573,127008022642823),(1580,25503178868),(1591,1085496168560730313),(1593,1666466566462398514),(1594,120960977158219),(1597,2621625),(1598,21476876532),(1599,208928686153820),(1602,136904768422005),(1605,1292595222442418224),(1606,1044962122311057576),(1610,12618090908207934595091),(1611,208914927550549),(1612,1121528812594897041),(1613,8670987640872774353051),(1614,127008022913159),(1615,1585320400987529296),(1618,28723388447),(1622,136905372786914),(1629,6752269527285920612497),(1635,130306826453197),(1636,8855274911783164182555),(1641,282282369181081190045405478946),(1642,1116992773615460380),(1646,1666395090622799925),(1658,517946396499173398),(1660,136904701190297),(1670,116009685147786),(1671,136351656902713),(1674,1558304301117038618),(1678,21475827765),(1679,208928684867637),(1680,1747451634491203618),(1683,21475270681),(1684,1819509228529131554),(1685,819754099772031030),(1693,1288079523287638030),(1696,616564261504849560192244039702),(1701,247724370334785558),(1705,208914994782253),(1712,1040455772025569414),(1722,981871586695684126),(1725,11437499272096421175334),(1726,29922832695026112912244742),(1733,120406858768467),(1735,1035914781552861214),(1736,810742502202261534),(1744,123159598211216),(1750,1013429776415981724),(1753,1013429777154179228),(1760,1085494518957547689),(1761,8892141388778314014750),(1763,12987624852548561412188),(1771,1062978719843827884),(1772,9150666051479267508390),(1773,66497856761726133561598092),(1774,1080993118353195178),(1778,6715326496793754263686),(1782,124806650757288),(1787,1116992770998689846),(1793,990912328102273181),(1794,1058466323049701515),(1795,208923920891996),(1799,1053963273782313099),(1803,1040418382992457758),(1806,16712007737),(1813,1053944579600334891),(1815,1035926881885814886),(1817,7896044219949998620695),(1818,963870386016215063),(1820,1117019163639873575),(1824,11437373169657520111647),(1826,123155906297871),(1828,2621553),(1831,1010267275345448851108805279782),(1835,26390829457430),(1837,172630506692658),(1845,1504258906229702670),(1855,1044962122311319761),(1869,123709823361177),(1871,75264229273503114548084790),(1872,1085496717511073962),(1876,132506251952273),(1881,25503375581),(1882,136905372278937),(1883,1035948325248606408),(1892,108807751488355205152120872),(1893,132506251944081),(1894,891425031574052344718489354278),(1896,487304290122605574901487157182466651111458),(1898,208914994700379),(1902,1612345298024849463),(1904,75264524660127115389788336),(1909,100066161770511),(1910,539769060099315557196938428422),(1912,1085496717980688557),(1913,157236001497113),(1914,136905573703833),(1915,8855256872091256086551),(1917,344081),(1918,1116992772810154000),(1919,175938504933520),(1927,136905372786872),(1928,8043744286519219970071),(1940,2069053383902744706177133699153926),(1945,1598832846787977250),(1950,7859141725703172726934),(1951,990912328639283339),(1953,539769061058762446553242501160),(1958,13208386729564038815799),(1963,94909827478753528142594168),(1964,1080992565912535083),(1965,102265185058831),(1966,1711434386572533789),(1969,1080990361923018823),(1970,9150422813660022513722),(1972,1080949679992873053),(1977,1058470170803527819),(1979,1080950778497736734),(1986,7896044216647773003834),(1989,981886983817895994),(1997,166033839439910),(1998,203417369329699),(2001,66528171794523),(2002,66526963785815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2acc4d184911c65 0x7dc16d81a3035e 0x26020d1c363008a 0x19b404984090eca) (w 0x1141b1840b07d2 0xb6c335864885b7 0x10fc357440b86c6 0x219c42382cb03a6)) (q (w 0x3fc14f8ac10eca 0x2acc0e1840902a6 0x30402280931376 0x102c1f482db03ee) (w 0x1a9207fc1a306c6 0x62a010c35f0042 0x3cfc24e8de50306 0x120c2898b4909a2))) (q (q (w 0x860108597074e 0xa5c1c78bfd0e7d 0x1a9429b85d10b36 0x60c435418b8a32) (w 0xb0c13e84571096 0x30447288cf021e 0x7de07f86288347 0x9f64298cd50665)) (q (w 0x1f9415182a70685 0x119c57a8813033a 0x15e4445856f0cd2 0x9f6312827d02a6) (w 0x7dc13e81830509 0x8406081a30316 0x6bc1b180450bce 0x2a6c687402181fe)))) (q (q (q (w 0x62e46582ab00f6 0xcf202fc05f0b89 0x14ec02f41a3858a 0x17c276818a80bf) (w 0x3fc01086490c52 0x10a2010c04506c6 0x161429b8bcf074a 0xbe40fc8dd680bf)) (q (w 0xfd410e8c451bb2 0x1cdc1948733037a 0xb6c02f8c430b0a 0xd8c02283290e6e) (w 0x140a010c0210b0a 0x1614413848909de 0x6bc0108386808b 0x239413c88d68043))) (q (q (w 0x1b242a28f5681ff 0x840c5c1af07fa 0x218446b41f78a32 0x24c546427991ca) (w 0x3914546427d9292 0x9e413e88611242 0x1edc1fe878b1436 0x2ffc62280c1040e)) (q (w 0x121a13cc583035e 0x43c359427d91a6 0x24e445a88cf124e 0xa8c43083fe8547) (w 0xa9e3db873d0f16 0x17d213cc02104f1 0xaae1dd892b180a 0x248a16dc8611b8d))))) (q (q (q (q (w 0xb6c490892717f2 0x1e2c3f882ab0182 0x2fe449342ab8f6e 0x1fc424b84811642) (w 0xaac3db873d0f16 0xd8c0fb84c704f2 0xaca0fbc5190042 0x2a342cc81f310be)) (q (w 0x2cb40a9815f02b6 0x167c32f89bb0126 0xff450d87b70f16 0x21740a9863284f3) (w 0x2acc13c89210557 0xff40e186c91eae 0x189401081af01fe 0xe8c5ff895081ff))) (q (q (w 0xb6e2a288e484f3 0x11b402180c91529 0xcfc3288c9d1122 0x8c436f87af0d26) (w 0x167c09282db0476 0x235c46c818d09ee 0x1edc3f189bb0cd2 0x326472801f14d6)) (q (w 0x3244698b8716cd 0x27643f18b2d0952 0x235c65286690f6e 0x3262c1862511ca) (w 0x5ec28983f70729 0xbe600d811285b7 0x1e2c194c6470719 0x50417c43338e7a)))) (q (q (q (w 0x56c0498ab3151a 0x249c4a489bb02be 0xc1c2cf8939116a 0xbe625e83fd1436) (w 0x89c00d8133042d 0x57c0ad89b103e6 0x26ec0498ab3151a 0x286c183859f0cbe)) (q (w 0x189417c813387fa 0x63c1f042278042 0x57c0d880d505f3 0x249c4dd86b30c6e) (w 0x1edc3c58939116a 0x30409984090d8e 0x3fc0648625044e 0x9e2064c3630042))) (q (q (w 0x160c1b180c90742 0x2c0a064c1f70042 0x2394467886b0586 0x4ce161855e81ff) (w 0x1cf424088e5119e 0x7de06480210f6e 0x16542c7839d1855 0x56c00082b30ed6)) (q (w 0x7cc2cc801b02be 0x24c5598a8d1376 0x29ac3db878b165a 0x12f41fe8a1b003e) (w 0x7dc31483ff0386 0xd8c27b859f0902 0x3243db873d0c4a 0x1a5c1ff42278042)))))) (q (q (q (q (q (w 0x89c06081f704fa 0x32606487b70e7a 0x2a74049829f151d 0xacc54641f7929a) (w 0x56c14f8931128a 0x70c0f9859902be 0x24c4dd8ab3165a 0x1e2c1fe8a1b0b3e)) (q (w 0x7dc2ac892b0f6e 0x18c2064c0c90042 0x232a0fbc7b70e7a 0x164c59342279386) (w 0x9bc0eb42798b22 0x13941f041d78a52 0x9f631b8b2d01be 0xd040e18f290295))) (q (q (w 0xfa159c253068a 0xcf641488970896 0x2a3c14c849b07f9 0x239449c8a9d0126) (w 0xcfe01080c9060e 0x1cf40a9830b0719 0x15c01e43438f6e 0x53440084b10a4e)) (q (w 0xcf41c6830b146e 0x1edc3c5873d091a 0xd0c43581c3052e 0xf415180c0807b) (w 0x249c47280c906c6 0xf6010833f119e 0x3d408787cd0181 0x5dc6a986c080af)))) (q (q (q (w 0x215429885dc82ef 0x1e5a151c8d7007a 0x14647b2819b0176 0x1f3425880f5024a) (w 0x13dc2468bb31136 0x30446985528177 0xd8c06482a30176 0x235c44788d9007a)) (q (w 0x12347ad803e8177 0x7b442042a3835e 0x146c30789911c1e 0x20aa19ec48d1766) (w 0x54c1a387cd024a 0x3241b189bb00f6 0x8419e80bb007a 0x144419ec0c906c6))) (q (q (w 0x90219fc03d0176 0x30419f889d1236 0x2ee05d803d067a 0xf643fe851907d5) (w 0x24c400788671992 0x24c01f8449115a 0x7b428e433d835e 0x2ec331433f83d6)) (q (w 0xe56276802486bf 0x12a1cec10b02cd 0x8ec44583450352 0x41c086838d1a3a) (w 0xdec03e8445021e 0x1edc39e87e30902 0x137405d82a7147e 0xe54010803d0182))))) (q (q (q (q (w 0xf4064836306be 0xf605d84ff0176 0x1f621e814d0ddd 0x22b205dc2530935) (w 0x2aca064c1df1f36 0x70c69480bf01f6 0x21ac0c1884b1a4e 0x26ec0a9815f02b6)) (q (w 0x1cf449c88b511ca 0x14ec0c541df8f6e 0xd8c010803d0a32 0x165c22d852e8317) (w 0x1ac18f42a78ade 0x6bc2b7843f13d6 0x1a3a035c4090eca 0x1edc3f1806b0cd2))) (q (q (w 0xa9c0608b670b76 0x160c0ef8c6f0316 0x1ae1b18021007a 0xe3c0f982b11a41) (w 0x6c546418b833a 0x24c44a2838d0566 0xe3c0f9815b053e 0x16845598093033a)) (q (w 0x1b1c50d806b0c92 0x1edc20483fd0e7a 0x6e01083070b3e 0xa9e29b85390c71) (w 0x31bc0dd86a50b2d 0x24c47ac849a8377 0x16840e1829f0532 0xf401083fd0376)))) (q (q (q (w 0x6e1b1801b060e 0x23844988f590521 0x223c0d1429187fa 0x33d455a831f087a) (w 0x39407f41a3831a 0x68c74d85ca81ff 0x14ec55e82a90672 0x1b2424b848101fe)) (q (w 0x1ac3db83fd0e7a 0xf4010836309ee 0x840dd406b8036 0x1ae1b1806b007a) (w 0x12a07fc01b0c51 0x230c44582e9018a 0x54c1a18b0307be 0x1ec0e18cd50456))) (q (q (w 0xff436484090d8e 0x2af427682a88347 0x125c24080ff0346 0x8403587b70e7a) (w 0x1aea00dc01b007a 0xf60b182b1121a 0x44a035c1710181 0x62c0af815b1a4e)) (q (w 0x4455989db1376 0x1cf40d7830703ba 0x286c20486c70f6e 0x12f449888ad07fa) (w 0x1e2c39e806b044e 0x732035c01b0f6e 0x19a476a40ff858e 0x1edc3f888e511aa))))))) (q (q (q (q (q (q (w 0x6ee0d9891882e3 0x6a42da834504d5 0x9f41c68d1d0d52 0x226448686690c6e) (w 0x1e2c39e86250c0e 0x77400887b70fe2 0x235a113c1710376 0x1024363890b0dea)) (q (w 0x6ec0d9841484d7 0x1cf41358171044e 0x265a0b8c01b0f6e 0x53406185130592) (w 0x1ccc1cb8ab31376 0xc1c0ee8003025e 0x347438e81f70b12 0x239446e81a504fa))) (q (q (w 0x1e2c39e81af11b2 0x6c00f8a6b0f6e 0x69638686a88007 0xafc68f8d8b1341) (w 0x53432383490ce2 0x70c11589bb0532 0x1cf449c88b5071a 0xc1c3db87f10f16)) (q (w 0x1aac0eb86a88367 0x2cb433486370386 0x1fc43c586250bce 0x1c320d9c1b30f6e) (w 0x3474354888b068a 0x19a44e18637071a 0xc0d981e90386 0x1fc43c5873d0c4a)))) (q (q (q (w 0xe2f381710f6e 0xc44e8451124d 0x179c3db873d0fe2 0x100434840038c4a) (w 0x1f8c3f884e509d6 0x16f433487b70a66 0x223c47288e111ba 0x6ce303862e82e3)) (q (w 0x13dc324856700d5 0xc00d81710366 0xe001892b0bce 0xb22035c71d04f9) (w 0x193c066806b1386 0x1d1c4ec8a6b1a3a 0x19a42048505003e 0x23644728a3b07fa))) (q (q (w 0x93c30885f280d7 0xafc0e6814a82e3 0x18cc2af815f02b6 0x252445a8939153a) (w 0x15f434487b502e2 0x1ac4a1814b9292 0x6920d9c01b0006 0x1fc42968341068a)) (q (w 0x1edc0e185dd00f6 0x78c27e41a59156 0x18cc2af815f02b6 0x1aa42c9826f034a) (w 0x1ec3f88341068a 0x77400887b70386 0x97c32b41bb8c4a 0x28f446388c31116))))) (q (q (q (q (w 0xce41a083451aa6 0x1fc43d1852d0a52 0x177403d81a50fc6 0x6ec33487b7003e) (w 0x1ac31281b30cd2 0x8ea035c01b0006 0x2b0c071860d08aa 0x22d44a18949129a)) (q (w 0x1edc3f887c51272 0x251445583d481c7 0x27cc2be825e834b 0x9bc0d280e5127e) (w 0x1774354852d0a52 0x8ac07186691a3a 0x1fc43d181c3071a 0x1edc00f873d0fc6))) (q (q (w 0x1ae001801b00d6 0x8ac61a84a30cad 0x151468e825f1aa6 0x1fc43d187b500f6) (w 0x70c282873d0fc6 0x19a43db801f0d12 0x227448d8927123e 0xc03586d11242)) (q (w 0x60c42140038036 0xb7420c406b90c6 0x1c32071c4090d8e 0x151435483450a6a) (w 0x60c42a807b0386 0x1fc4312888f0952 0x179c0ef8d1d0cd2 0x3963db873d0006)))) (q (q (q (w 0x18ec30b85bb12ad 0x182c137841100d6 0xa5c11580e3068e 0x70c1c685450d52) (w 0x77c3348d1d01ca 0x7c39e87f10f46 0xc312801b0f6e 0x182c2d940e38bce)) (q (w 0x250c0a588e481cb 0x1bda0a5c0e30036 0xb2438c86a90c22 0x223c46c8339068a) (w 0x347432780cd00f6 0x141439e87f114d6 0x237c51d87b7003e 0x28406f41a58cd2))) (q (q (w 0x15f436080c104be 0x2114417884301de 0x7c3d187b70fc6 0x39ac23181128143) (w 0x1ac427880d02be 0xc7c3fe819d0186 0x1b1c00d81af13d6 0x119c21f84090eca)) (q (w 0x9bc050856f1d36 0x146435485930822 0x8ac19c8341068e 0x70c03d85450fe2) (w 0x52c0d286690f6e 0xe00d800301c6 0x8ac2b388ad0c2d 0x1514208807b0682)))))) (q (q (q (q (q (w 0x1edc3f886a904de 0x1ae0e186490cd2 0x141412f84a313e5 0x1ac306893f0afa) (w 0xd04354841104de 0x1f8c3f887a30456 0x7c0e1807b0a8a 0xc32486690f6e)) (q (w 0xafc02540038036 0x12e21e8549018a 0x1ae5cd89a31035 0x286467810f0195) (w 0x32a071ccd500f5 0x7720a5c54b0362 0x1dba0d9c7cd025e 0x7aa0ddc47f019e))) (q (q (w 0x12620ebc6271c1e 0x24640d089270126 0x7bc4a641df800e 0x239448c801b03be) (w 0x61c46741df8006 0x8ac08384e6830f 0x10f42da854900f6 0xc1c0ef80c10386)) (q (w 0x239448c8163030e 0x33a0efc0031272 0x7a60ee827d0022 0x5142d08b9b0c29) (w 0x5840ae878b03d2 0x236444788d50f6e 0x7220f5c007035a 0x1ac2b8844708ba)))) (q (q (q (w 0x51409289c103aa 0x1e2c1a381e91076 0x226448687b700f6 0x7ac0b1815f02b6) (w 0x77c4dd81ad000e 0x1b4a035c01b0006 0x26ec3db873d1386 0x38ca0e4c06b03be)) (q (w 0x6b40d78ab30306 0x1ecc2de80ac83ab 0x130c1da81d5088e 0x1e2c46c88dd11aa) (w 0x1dd43db87e30f8a 0x30400f87a30812 0x58c4868240815b 0xc2f38303015a))) (q (q (w 0x72400f87a30182 0x2b64dd81df0036 0x25940b082150601 0x22e4221858b1c82) (w 0xc00d88dd11aa 0xadc29181ba83ab 0x2241f68d150bde 0x1b1c0ce80150f0a)) (q (w 0x238200ac43d0812 0x109c0ddc2cd0306 0x6c40478313019e 0xa3c1f6846f0a96) (w 0x5740b0888f11b2 0x6ea0b0c8d5035a 0x9dc2378855019e 0x223c46c828f0796))))) (q (q (q (q (w 0x41c0868af7106a 0x237c2618161087a 0x1e2c06088dd11aa 0x58620486c70f6e) (w 0xf40c182a5088d 0x32c0f4810d028a 0x6b40e1822b0f16 0x2264488815b02be)) (q (w 0xd1c41d8d1d121a 0x58c3db873d071a 0x67201ec1631232 0x70c01e85b50516) (w 0x30420486c702c2 0x2b4001801b00d6 0x3628f800c807b 0x1ae3698163138d))) (q (q (w 0x5164728d1d03a9 0x162c45f8abd097d 0x3040a281a300d6 0x1b1c4f184810392) (w 0x1edc204801f0e7a 0x12a201ec0ad007a 0x2862035c7cd024a 0x43428a81170a32)) (q (w 0x32c1f480510186 0x1fc439e84f70296 0x304056c14d0f6e 0x2364001803d00d6) (w 0x1ae00d88dd111e 0x34741398d290385 0x6720a2c7b70e7a 0x1024363806b1eb6)))) (q (q (q (w 0x144011406b835e 0x8e73582eb080a 0x1e6c29e83fb0841 0xd1c03d416190d6) (w 0x4bc0b081b30b82 0x1f3440084b1024a 0x4be0a6848d0a1a 0x6c40b0c10d0045)) (q (w 0x10243b280e1076a 0x179c4938943116a 0x63a0b1c15b09ee 0x18dc4f681b101aa) (w 0x1b1c3db878b01c2 0x22d449c84090eea 0x210423689271286 0x13dc0b18587104e))) (q (q (w 0x4bc060815f029a 0xfa40a540e182a6 0x21ac070853b0a2a 0x53427b88b51286) (w 0x3860a9812f0182 0x52e2ca85930d51 0x7c3d183030481 0x3843db87f10296)) (q (w 0x6c0a9812f0182 0x386035803d0006 0x161c3338c591409 0xd9c15c851d0cc2) (w 0x4be24687311446 0x4be09786e9027d 0xba4134814b136d 0x16d411587f1020e)))))))) (q (q (q (q (q (q (q (w 0x1edc03d843d0a92 0x38409780c10386 0xc00d830700d6 0x386314806b807a) (w 0x1f3409181190f35 0x270c2c38cd50c86 0x1ec01289990686 0x250a08cc7b70e7a)) (q (w 0x30427b88b50142 0x38403d8d0f0232 0xc01e801b00d6 0x8ec1e681688143) (w 0x6c428980d508da 0x218451f86ef0a32 0x222c55e84ff143e 0x57c07180a11386))) (q (q (w 0x1e2c39e814d02a6 0x52c20487750d8e 0x46406087b70fe2 0x1ac070807b1a1e) (w 0x6e00d8003007a 0x10f41a080c50bc5 0x61c18585490b6a 0x8ac3f8814b0036)) (q (w 0x3840e187b700f6 0x672001c00300d6 0xfb42a5401b87d6 0x9fc2128b14807b) (w 0x994141881e80d7 0x191478740a184fe 0x1e3a071c00301c3 0xeac5bf8b5d0c36)))) (q (q (q (w 0x173c01485851526 0x48e525864a8233 0x8a2097c67b0d45 0x1d8422488e10126) (w 0x242c0f78922827f 0xd4470415391ae 0xd646c888f11aa 0x58e48a80930a49)) (q (w 0x8ea0c3c29f13b9 0xf0c3f98be307a2 0x28d44ec81b7053e 0x2434724873d0e8a) (w 0xd40b181871132 0x235201ac153027e 0x38c01a413f9592 0x6bc4ed8498806b))) (q (q (w 0x58e3b089ff0892 0x54c0b18ac90c5d 0xe7201ac0e3006a 0xad45a240e3811e) (w 0x1c6c18f80c1085a 0x54e20487751592 0xf1c24f8011160d 0x2d142698783092a)) (q (w 0x304086806482c7 0x54c07a81b102c6 0x1114239887702ba 0x102456486c70f0a) (w 0x236444788dd0a3e 0x2d32032c0030c0e 0x18f20a9c6c3100e 0x2054403860b1152))))) (q (q (q (q (w 0x26343f8843f0d5a 0x181c28f87b71592 0x196001803500ca 0x44c42c80110445) (w 0x56c07a86471076 0x26ec559829902be 0x243444c8307097a 0xe340e1822b0f16)) (q (w 0x463db873d11aa 0x7140bf856318fd 0x22642f380110182 0x1d943f8873d121a) (w 0x1e2c31b84090eea 0x732008c9110f6e 0x24c72d8a8d057e 0x5c4025825702b6))) (q (q (w 0x8ac00889130afa 0x1b243da81c3071a 0xff4344873d1436 0x244446a80030f6e) (w 0x1944868899006a 0x18642ec84b28023 0x7320aec63d0c7e 0x206a0adc15f02b6)) (q (w 0xa5c14e815d0de2 0x61e4f381c302c7 0x10244dd87650045 0x2c41da8107021a) (w 0x179c04981870182 0x17da0c3c8991222 0x12bc41841298252 0x191c41d81250347)))) (q (q (q (w 0x4964868899065e 0x84c08981a90171 0x67454680c502be 0x1cf4373897f0db6) (w 0x18dc092838d139a 0xa6c14c849b0f2e 0x12f40498253151e 0x243444c8911060e)) (q (w 0x440c3891311aa 0x2e60328003006a 0x31fc06f85630155 0x1d9426d84d70c6e) (w 0x3c439e878b0fe2 0x2c41da87b70812 0x243400880b90182 0xd403289111132))) (q (q (w 0x181c2d040118006 0x9ac008862f0022 0xd64ff813e8023 0x44032c1af070d) (w 0x11c43e485128023 0x21541e0889a8157 0x13dc05584c50a62 0x3c3a058c0030b9e)) (q (w 0x2c45598e3306a6 0x1342058c003035e 0x1df205ccb691512 0x20e447e82a31152) (w 0xfc32a8b688227 0xfa092c43f1cfe 0x2da40918655087e 0x12e40928b14830f)))))) (q (q (q (q (q (w 0x173c0588f5b0226 0x442d08003035e 0x1fcc1d7885a8163 0x28403541138ece) (w 0x6744ce8113087e 0x173c055814d0126 0x3c3c45781c080d7 0xbd42c181c3052e)) (q (w 0x1ae001801100d6 0x219a050c32f1e1d 0x44e664801b8036 0x49628c84c70301) (w 0x6066648f690321 0x60416d8c9d0329 0x17542f381af024a 0x2f3c28a41258126))) (q (q (w 0x6b614f8be28323 0x16ec09281b38892 0x199c5c441258006 0xc8c36d869f0dce) (w 0xeec60385b701ea 0x6046148519098e 0x60600787950126 0xf042f381af0892)) (q (w 0x179c0d781808377 0x36a0c0c0030782 0x101c1f984a70eae 0xb2c4c181b7079e) (w 0x1d9c3cb80430fe6 0x164424788b3037a 0x24c14f81ad0a12 0x4941e081bb0302)))) (q (q (q (w 0x179c035800309ee 0x131c08940db8022 0x24c445681af0a32 0x33247b4801a8227) (w 0x6e49888ad035e 0x502092cc130329 0xb6c09240f781ee 0x17542c181130036)) (q (w 0x1ac06d80930006 0x6e2dd81b30022 0xa6436d86e70665 0x10c54780f70536) (w 0x24c47ac8125108e 0x160c2cf8307115a 0x308c3f940438126 0x112414f88b30ece))) (q (q (w 0x6c2c188590086 0x1ac008800301b6 0x4340d482f88037 0x22b449886b30c6e) (w 0x1edc3c5873d1c92 0x2c400d80c11376 0xe84034401b80d6 0xeb4244831c8087)) (q (w 0x6f410e8461188a 0x22541fa83fb126a 0x16145b0873714e2 0x24c0c38cac80d3) (w 0xc1c2b3829080d7 0x6c001806b00d2 0x177c1d6401b8022 0xeb2035c68110ee))))) (q (q (q (q (w 0x1624616839310ee 0x19c41dc84368163 0xfa43268653028e 0x64289851508da) (w 0x1ac05888df1476 0x22cc0a680c3052e 0x223c18389bb1566 0x29ac204876507fa)) (q (w 0x1aaa035c8dd003e 0x2ddc2be817f0ac6 0x4545a587ad0cce 0xed426b8f8509b6) (w 0x18dc03580c10256 0x1fc43b287750f46 0x1edc204801f0f16 0x1a1c46c888f11ba))) (q (q (w 0x1ae001862509ee 0x53414b85df0aa9 0x3adc1d689bb0386 0x4400d800310ee) (w 0x36e49482f88163 0x152a07bc18f0255 0x59406d851918ea 0x5340af80d50227)) (q (w 0xc0c04989bb0b32 0x7c3c586c70f46 0x2c406087b70812 0x6c001801100d6) (w 0x2c62b3893e80d7 0x24c442380fb0869 0x70c14f829b0532 0x24c4dd8ab303e6)))) (q (q (q (w 0xff439e8a1b05c6 0x1ac2d080030f6e 0x1c418f40d58036 0x3da038c4090eca) (w 0x1c408681a91262 0x1b1c2cc831f033a 0x52c07b40718812 0x23c04480cf0c6e)) (q (w 0x1e2c1da8c9500e2 0x10243ba87b70fe2 0x7c3d183030162 0x1ac2d080d50182) (w 0xafc0ad406b8036 0x299c1384071951a 0x11945a240898f9a 0x23e353860b02a6))) (q (q (w 0x23c28c8a5b03ad 0x5340ce86e91446 0x297c31386670112 0x2054454815d0b0e) (w 0xfc470843f0896 0x123409488490a12 0x23e05689ba8113 0x223c46e80890182)) (q (w 0x252a044c09311b2 0x3d43c680ad875e 0x123428b87cd07d2 0x10fc608815c8163) (w 0x161c505862681ab 0x51a06ac48d01aa 0x14fc1d78a7f07d2 0x6541f3879309aa))))))) (q (q (q (q (q (q (w 0x1cf406a833d02f6 0x1bb437387310ec6 0x2c40a6819d0dd2 0x12344f38509007e) (w 0x44a06ac0890126 0x53408683030352 0x2acc2cc878b0f46 0x3043db801f1376)) (q (w 0xc049808901aa 0x6e008806b0036 0x1ae14180f50171 0x6c00180e11255) (w 0x39140388e5a8113 0x2484368804b02e2 0x3adc11583ad185a 0x6bc43b81c3071a))) (q (q (w 0x1cf42c4891b113a 0x1b2450d88d70f6e 0x44495891f07fa 0x6c04486890f6a) (w 0xafc72d404b8006 0x26ec086818b0046 0x13dc0d78e450dae 0x1edc39e891b113a)) (q (w 0x286c3b286c711ae 0x1dd464a83fd0d92 0x247c06083b50812 0x6c00880890096) (w 0x1bc4263860e8097 0xa5c40e8b151522 0x39141298a8f1df6 0x1a449081af0556)))) (q (q (q (w 0x2274343819e80e3 0x248c03489211236 0x2482034c8d700e2 0xe3c129829702ba) (w 0x1bc4398873d06d2 0x67420986e90dce 0x39144f380b1029a 0x440258069035e)) (q (w 0x1c600d88d70006 0x43414c80bb0045 0x70c4dd8765020e 0xed420483fd0196) (w 0x6bc72280710182 0x227446b830709ee 0x12c034891f1236 0x24ac00d80030022))) (q (q (w 0x35ea00dc0650036 0xac4498817910fe 0x278c0e189bb053e 0x38c1fe8a1b003e) (w 0x7b2011c4090d8e 0x2d2425b849d1e7e 0x12e241806309a2 0x202c031c5d50759)) (q (w 0x21a4037404b8096 0x120c3004065891a 0x1f2034c4d109a6 0x19e434e406f89ba) (w 0x17446e085fc80e3 0x230411a88c880fb 0x1f62c2807c8113 0x16140228c2d0759))))) (q (q (q (q (w 0x193c252847c8163 0x15c55940b98ca6 0x2ee0f282fa80af 0x1692065c2bf0abd) (w 0xba418040d58bb2 0x8440468317062a 0x2fc38440498092 0x1784206804f04d2)) (q (w 0x38e082810b0362 0x1cac0ab804902cd 0x1c6c46a4049933a 0x9e450640f791ba) (w 0x135c2248b21076a 0x42429540fb89b6 0x11145978b050222 0x10243ba813f01ee))) (q (q (w 0x7c53584751f3a 0x6141fd84308227 0x3ddc3ae40098012 0x49624782ce822b) (w 0x4a6247849d09a1 0x2ec08880b50401 0xed476e88ff121e 0xff439585e70422)) (q (w 0x812095c01f0f46 0x8c421583b50f3a 0x28fc26e886101e2 0x50620489d9165a) (w 0x1ab2078cb2f01e1 0x14c470341538a62 0x10320abc7b70fe2 0x40c07b415b9542)))) (q (q (q (w 0x36b4013415d906a 0x57e177857309c2 0xeb20b3c1ed1749 0x276440241718bb2) (w 0x5ee2de86950fd2 0xc0bfc307026d 0x61608880be8303 0xb520c3c4ed0c91)) (q (w 0x35f400e85a91d92 0xc5c1b280c30516 0x1604161865b09f2 0x1bec37987ad1d9a) (w 0xcd4198887f0532 0x24e445a807b0386 0xff4364872b1436 0x7c3d184090eca))) (q (q (w 0x239449389431c72 0xc1c0c3862509da 0x119c410418b8bce 0x3aa20cac29d0aee) (w 0x67e1c68eff1572 0x222418387b70e7a 0x62c0c384ed0006 0x1a7463989948317)) (q (w 0x163c32741a98d42 0x6a400941ad8b2a 0x16ec64241b1865e 0xebc23685a91342) (w 0xc5c07a84d309a2 0x7c3d183fd0e56 0x6ee24f83c88367 0xe7a0e0c01b10e5)))))) (q (q (q (q (q (w 0x147c0b541c58036 0x185c061816d02a6 0xa6414d83310db2 0xc5c31b88ff0cb6) (w 0x5e40e1838d10fe 0x6bc2b388ad127e 0x1cac53581ad038a 0x1cf43c587f11436)) (q (w 0x1edc1fe801f0586 0x179c183892b0b42 0x15cc4b7837282a7 0x292407741c98aee) (w 0x2212077c1c9039e 0xc1c2b388ad0046 0xd9408b40238b42 0xc5c08bc90f0222))) (q (q (w 0x5e4009838d10fe 0xc1c2b380ef115a 0x1cac50d87b70e7a 0xb0c0d683fd0d92) (w 0x8c00f8a6b0b42 0x21ea011c18b02a6 0x15c00840ef822a 0x4a02bc023073e)) (q (w 0x456183810f069a 0x3d408787cd0025 0x726559830702a7 0x172c08a81d90405) (w 0x1edc39e81c90db6 0x15c1cf83fd133a 0x47c3e640578046 0x24fc423812b0026)))) (q (q (q (w 0x8c18385671492 0x5b202bc5a100ae 0x18dc28f81158c2e 0x245414c829b0662) (w 0x159c0e1838d115a 0x1edc39e878b00ae 0x211a0b6c5e71256 0x159c3628a490fbe)) (q (w 0x7562ce88668393 0x24544128847045e 0x15c2b389ad1492 0x5b42d087b70e7a) (w 0x34c4da40238046 0x242c0ab816a80af 0x1cf428f8c7e81a7 0x1a820b5c7b70fe2))) (q (q (w 0xeb20b6c07102e2 0xe1a0b8c8771d6e 0x33c17c41df860e 0x79631b890f0222) (w 0x261c0f4c4d700b1 0x18fc18c829713da 0x22c2dd843f088a 0x1fbc31b82e50122)) (q (w 0x236446e83b50a96 0x1edc3c58625111e 0x1e8c20487750eca 0x61418b41eb803e) (w 0x9441448d29121e 0x13e40e1833103c2 0x1cf416181ad071a 0x29ac1fe872b0f6e))))) (q (q (q (q (w 0x7ac46b4185803e 0x2439983e9030a 0xc1c61681710026 0x77c01185890316) (w 0x125452481ba83d7 0x11140098877168a 0x4fc31b8113165e 0x1a1c18388d911aa)) (q (w 0x34a089c7b70f16 0xc5c06186dd02d6 0x944144865b1a52 0x70c197833103c2) (w 0xb0c0d6838d09f2 0x1cac3db873d0226 0x6bc00f8a6b07fa 0x44e088801281a7))) (q (q (w 0x196c69481a9069e 0x70c18b832f0662 0x242c33782c3071a 0x34c46b889d1236) (w 0x1cf418381df03d6 0x29ac1fe872b0f6e 0x34e011818b003e 0x26642bd80ad1549)) (q (w 0x2b6183801f0f46 0x2b45248bf31085 0x4fe1838387091a 0x279c0e1816b02c5) (w 0x62c0698023027e 0x2174002881c82c7 0x242c46b822f135a 0x1edc39e813f02c6)))) (q (q (q (w 0x4fe18380d3070e 0x16041eb84d70165 0x3b743f7863701e2 0x236446b88dd076a) (w 0x7c3d187b70f16 0x247c31b80da8167 0xa6409583030d82 0x70c19a83310296)) (q (w 0x1cf42f380b3071a 0x1e8c3db87f10f16 0x4fc00980d3003e 0x3b7446e40b3860e) (w 0xbdc06a863e81a7 0x31ec3b840d58de2 0x21dc1f18b4508b6 0x4fe524883481b7))) (q (q (w 0x43c3d288150fbe 0x4fa0b1c3fd133a 0x13840b18873039e 0x3e2c64b82d0827f) (w 0x444084818307ae 0x57423a847b0206 0xed409f88d501ee 0x237406d80130fde)) (q (w 0x1a1c183888f11b2 0x1cf401180b30ac2 0x1dd43b287b70fe2 0x7c3d184090f0a) (w 0x31ec0d440db8316 0x7c53587b70e7a 0x3dc0c2801281ef 0x62c06d83070586))))))))) (q (q (q (q (q (q (q (q (w 0x684056800681b7 0xcbc390859a815b 0x16ec4da86a10cf2 0x4c06987ef0af6) (w 0x237400f87a3015a 0xc1c0c580b30046 0xcc00340d381b6 0x210a019c1a1015a)) (q (w 0x70c0958195039e 0xe1c01980131492 0x62c18380db01a6 0xe2a011c0b30046) (w 0x1d1c39586c909d2 0x2b618386288067 0x1a2059c73d1385 0x1408f8ad91d42))) (q (q (w 0x15fc08985e481a7 0xc5c3cf80c301a6 0xcc412482890d82 0x20a451b82990536) (w 0x26b41c7838d09f2 0x13b444488b50982 0x1cac3648a6b035a 0x1edc1fe801f0e7a)) (q (w 0x179c18380ad0586 0x61c01180210b3e 0x270c0cf888881a7 0xc1c06987b70e7a) (w 0x34e0c380230042 0x6da06dc1730c05 0x44456f40f785e6 0x15402e88188207)))) (q (q (q (w 0xea202ec5850056 0x124c64681fb05be 0x11405884290ba2 0x135c17940b18b0a) (w 0x70c03d87f109b6 0x44e3db8b2f1592 0x1e2c3f880f7071d 0x44c49340f78e7a)) (q (w 0x246416988b51272 0x4c0c380b109da 0x34c0108a6900ba 0x15ba089c3070046) (w 0xefc10d88cd096a 0x29f41fa83ad188a 0x124c02f87d90e66 0x8d402280b10852))) (q (q (w 0x84534805d0226 0x34c18380230b0a 0x2a4c11c8c8c8043 0x1e3a02fc58507ca) (w 0x524052835b046e 0x1edc39e8c7c814b 0x44e3118dd681a7 0x2ac0948aa903cd)) (q (w 0x16bc17a802f08e2 0x8408985cf0e4a 0x326c0c8402f8046 0xbe0178c2d07ea) (w 0x10e4329814d14c9 0x17fc00f8a6b0586 0x1792055c57b0492 0x19c41c784f90536))))) (q (q (q (q (w 0x1cac08187b70e7a 0x194c23c864f07fa 0x40e00f8a6b0586 0xc6410481091a81) (w 0xec42dd8b3d076e 0x2f8c309808b0122 0x2c7c04e8953193e 0x238446b89ff053e)) (q (w 0x84343888f11b2 0xfa408183070026 0xe1c00482630c0a 0x10243c587c50eca) (w 0x4c311857b0f6e 0x8c010802f0096 0x11c42874009860e 0x2462fc804b8f92))) (q (q (w 0xeb46f6867f16d1 0xdc4b78469055e 0x8401780091716 0x8400480910046) (w 0x2152004c02f0046 0x235c0e0805b01b6 0xbc30280ab11c2 0xde00483f50742)) (q (w 0x29ac3298b1f0ab5 0x24ac3db801f0f8a 0xdc3058cc708da 0x24017857b060e) (w 0x8400483f50096 0xd446b40098046 0xa6c1988114805f 0xcc28f88ad0496)))) (q (q (q (w 0x159c30f84f90386 0x24ac01782c30c5e 0x1edc3c583fd0bce 0xd5440f40098012) (w 0x1342017cf0f19f2 0x8a01ac11f0f92 0x26004802101c2 0xcbc002815710cd)) (q (w 0x6c362807b073e 0xc5a01bc0210ace 0x1cac144825103ca 0x13e445689310f16) (w 0x159c3db83fd0386 0xb0c49580370026 0x1a6a01bc3070b42 0xab46d0868302ea))) (q (q (w 0xdc13f88af052e 0x240ff80230042 0x211a01bc1c90013 0x292440886c503aa) (w 0xff431786c90ace 0x2401b85a10586 0x2407080208013 0x6c70b40098046)) (q (w 0xde01180090bce 0xa6c19886c105f1 0xe340a588ad0532 0x1fc431b85670386) (w 0x24ac3db873d0f16 0x2401b805d0026 0x258201bc3070046 0x27f41fa83ad0baa)))))) (q (q (q (q (q (w 0xdc11a804516ba 0xc1c01180210b0a 0xf6c09140378012 0x23341d58679075a) (w 0xdc2e78029136a 0x8c01080090b0a 0x35c49f4009860e 0x8e0f080c88043)) (q (w 0xa64a2829f0ad9 0x21422685ed0595 0x5da01bc4c9140e 0x3c40c784db09ae) (w 0xa52022c013076a 0xaec1608309015e 0xff427c807b1436 0x3d644f78931115a))) (q (q (w 0x242d08567128a 0x17603887da80b7 0xb0418480b71519 0x286c0e1855f1a42) (w 0x1732048c33107fa 0xa644cf40ab986e 0x45c00940af849a 0xc5c455887f0366)) (q (w 0x286c18382110266 0x6b41fe86c90e56 0xcbc00f8a6b0586 0x35e19a8ed08193) (w 0x844057807b0662 0x236446f8a3b11ba 0x286c02d8625111e 0x2400f87a307fa)))) (q (q (q (w 0x24f4064803281b7 0x3260e582ee8067 0x36e00481a501b5 0x36c09980330901) (w 0xff43db873d060e 0x3acc2cb40338012 0x1ec197869d00e2 0x1edc3f880330006)) (q (w 0x153c46a40db80b6 0x1a7400986671332 0x161c18383e1031e 0xcc419a86c10f16) (w 0x1ec197816d0806 0x237c1fe8a1b015e 0xcc44788d911ba 0x1cf446b83bd00b6))) (q (q (w 0x21ca081c0090f6e 0x5b406d8ae5039e 0xcdc41a81030886 0x16c183807b065e) (w 0x151c1d640db8066 0x1a8428c85d90a2a 0x161c008882718fe 0xa5c019805b0fe2)) (q (w 0xc2c0a6832f0386 0x243db873d071a 0x112008c18101b6 0x21e40b689990806) (w 0x5ac1978331066a 0x220443e8883071a 0x1a1c008886d10f6 0xcc2c383070302))))) (q (q (q (q (w 0x243db87f10e7a 0x177c2cb401180b6 0xa5c197816d00e2 0x440c081c3071a) (w 0x16c3db873d0066 0x157c0f180908023 0xe3445a8090808b 0x1fc40a589c30123)) (q (w 0x243db873d0902 0x592081c0db060e 0x84447f81e50082 0x22ac490893d0d82) (w 0x1dd41fe872b0f16 0xa643f8814b0812 0xe3419881c30536 0x4c02287b70e7a))) (q (q (w 0x40c2c383071332 0xe343f8814b0066 0x36c00487b70e7a 0x24840b589128083) (w 0x52c1c68041008a 0x1edc3f8873d0206 0x172020c0db0012 0xcbc022882303a2)) (q (w 0x40c0a5838d135a 0xcc06d80110082 0x243db87f10e7a 0x13b449c80908023) (w 0x1edc39e8481015a 0x16a004c3070012 0x26004801101c2 0x460f681e70e49)))) (q (q (q (w 0x66a019c7fd1055 0x14840ac856905da 0x276437281c3071a 0x1063db873d0812) (w 0xa7c1198adb17c5 0x2f7414388cf008b 0x7141c280091196 0x16e0e280090eb6)) (q (w 0x232a048c7990cc9 0x36e00480ad8ace 0x40e24687d10add 0xff420f839b0da9) (w 0x16c06d8567070a 0x3bcc049803280b7 0x26c35285728067 0x121458e409b83a2))) (q (q (w 0x364206dc1c31a3a 0x21b406d41139976 0x1cf43448a2310fa 0x10244ec8b2d0f6e) (w 0x222402d818310f6 0x270406041158006 0x16c21f86f1147e 0x45c05e8112822f)) (q (w 0xe4090834b022a 0x16c0c1887b03ba 0x2400188711112 0x21cc00484f4817b) (w 0x385c129800310fa 0xc05e8873022a 0x44e50e807a817b 0x44a05ec003017a))))))) (q (q (q (q (q (q (w 0x2f600180bd03a6 0x2f605e80030aad 0x108a089c1d90d19 0xb84339836b0882) (w 0x1b04089887b165a 0xd1414e8299101e 0x1ec0e189d90682 0x21b4444805b0812)) (q (w 0x1ec50e800310fa 0xe00180bd109a 0x68a05ec6c105c1 0x1f7c4ba411586a6) (w 0x16c0c18f5b102a 0x150c3ef83ee822f 0xa7408b80930ffa 0x60c1fe81c3133a))) (q (q (w 0x22f208bc05b0036 0xf8c56281218bb2 0xf8a091c05b0ade 0x120c20785970242) (w 0x10fc091412180b6 0x1b1c049830512ea 0x3d426983af0812 0x4a6001801b1566)) (q (w 0x134409481210919 0x6c0018ab301ea 0x70c1cd80e88243 0x102436380331de6) (w 0x45c20486c709e6 0x6e09080c10036 0xce416812d0229 0x70c1c682990c8d)))) (q (q (q (w 0x141c4ec873d01d3 0x21b408ac4090f6e 0x24438803310fa 0x21ec02d80030036) (w 0x119c40741178036 0x1cf443b89ad07c6 0x392090c05b0f6e 0x1a64232832f0cce)) (q (w 0x18ac6c881db0d42 0x201c0af83e30246 0x1b0c09088510342 0x16c0198135022e) (w 0xc004801b10e2 0x30a408e8f3c8067 0x31fc43b8519075a 0x3961c6832f14f2))) (q (q (w 0x157c1bf825701fd 0x394441872d0196 0x55c416884d03a6 0xa6414d832f0c8e) (w 0x5ac0e1838d10f2 0x21b4439805b0b12 0x1cf4004887110fa 0x1ed43db87f10f16)) (q (w 0x363c2a8880f0d12 0x2204001841d0ec6 0x32e00d80330182 0xa2426b80590b51) (w 0x3c41c680598c6e 0x2406581c309ea 0x21f4439805b0c4a 0x1cf40608d8f1102))))) (q (q (q (q (w 0x10744c987b70f16 0x15ba065c01b0066 0x203c23388a3044a 0x16c0e189ad052e) (w 0x21ec00187b70e7a 0x16aa072c01b0196 0x94c1448d2719a6 0x13d441682990536)) (q (w 0x3942ab81130386 0x1cf44c980cb10f6 0x3046c787b7083a 0x21b443e88810066) (w 0x16c004801b10e6 0xce31b83508037 0xc00d80e100b5 0x1fc459680da8007))) (q (q (w 0x233c3db873d0f16 0x2444588c31182 0xa1200dc003070a 0xc02d84df070a) (w 0x1fc47ae40cb8036 0x233c45f87b710a6 0xc1c28009157a 0x1f5200dc0cb0036)) (q (w 0x204c26980850896 0x23040608005023e 0x131c31a40858012 0x8640a185fb0152) (w 0x71c44684e301ce 0x69c43b84c68153 0x2542e380670272 0x71c00d805b0152)))) (q (q (q (w 0x19e00480030956 0x204c033816b117d 0x32446080850aa2 0x1d8c463800300b6) (w 0x19e004801b083a 0x19c419850701d1 0x222c3db873d0f16 0xc06488c11186)) (q (w 0xf12033c00900b6 0x9fc2db8b09006a 0x173c67c881f043e 0x16c7878b6905fe) (w 0x16dc19583c4806b 0x8dc43b8471153e 0x157411f88bf047a 0x167c2e78f0f006a))) (q (q (w 0x230431284ab00ce 0x16c00d80030192 0x326446240358012 0x19640a480eb032e) (w 0x16c04b80391412 0x2afc001811b038e 0xd601a80090036 0x230401a81151065)) (q (w 0x324004888b1186 0xc1c2800300b6 0x1ec1978156806b 0x2400d803510a6) (w 0x6c76588c08037 0x240e1829d1026 0xc1c2805b0006 0x1edc39e8efe8037)))))) (q (q (q (q (q (w 0x13ec05b82ea806b 0x21840b4844f08ee 0x140608a1f076a 0x1d8c3ba8b2d006a) (w 0x1edc20e84090f16 0x233c461888b117e 0x9d201cc0091182 0x30450f8067876a)) (q (w 0xc01c84f7004a 0xe600488c10036 0xa6c14c83410179 0x11140e1807b06d6) (w 0x222c0128a1f099e 0x214c46788c11186 0x21600d80090072 0x222c45c8041117d))) (q (q (w 0x214020c0091186 0x24460803910a6 0x16c26f82848073 0x231c01c80858006) (w 0x1d2406040958012 0x26dc1a680c5019a 0x9a411583411572 0x70c03d85490eea)) (q (w 0x22fc3bf81590812 0xe455e8853012a 0x22e446188cf118e 0xe1400d80030012) (w 0x38ac0a040398006 0x230c02d80b11192 0x9406084f7119e 0x230401c801b0012)))) (q (q (q (w 0x287c59740958012 0x10401a8853000a 0x23040018095117e 0x1600183850012) (w 0x5643194035810a 0x22fc0448abd10a6 0x6c00488b9006a 0xe1400285610072)) (q (w 0x16413a40058006 0x70c27a89d91326 0x1ec204841d076a 0x22e43128935118e) (w 0x9406084f71186 0x16c00d80050012 0x38ac46184f4806b 0x230445c801b006a))) (q (q (w 0x5ac00240358012 0x244608035117e 0x1404d8abe800b 0x8ba01ac0090006) (w 0x32442988b90036 0x22fc02d8003000a 0xc1c28009006a 0xa002c3610007)) (q (w 0x984001400984ba 0xd63f080028037 0xa01cc1890005 0xdd4001404182fa) (w 0x16e002825880b3 0xa042c0050591 0xe0c00140898702 0x25e1b88002812b))))) (q (q (q (q (w 0x226a04dc3790005 0x30fc00140a9800a 0x2f65bd80028163 0x2fc2060c9d10005) (w 0x381400140c9800a 0x33630e80028197 0xa06dc0051dd9 0x380c00140e58aca)) (q (w 0x3a67b9800281cf 0xa075cef10005 0x88400140ff92ee 0x45600283988227) (w 0xa08bc0050489 0x14071400380fe 0x16002804880ff 0x3140638a3d0ca5))) (q (q (w 0x2d243164049820a 0x31624684bb135e 0x22244d484dd02f5 0x383a063c8851102) (w 0x1234062868511ea 0x250a062c9af14be 0x287c26e888911f6 0x1932071c0130542)) (q (w 0x250a08dca3d1bee 0x2b2445f411d92be 0x3ec402411f97ba 0x16542c9854081f7) (w 0x3c440aa81f48243 0x4c18f819d0b86 0x214a091c4090d8e 0x22fc55e88c9162e)))) (q (q (q (w 0x222447c838c8253 0x4b6246865c8257 0x4ce07a87cd0e5d 0x6fc2bb813d064d) (w 0x12343e6851d025a 0x1c4442941038206 0x4b643888c9117e 0x9ea079c0f31025)) (q (w 0x1fc0ce41398672 0x4fe4ed813d863e 0x50615e83310621 0x221445685e7027d) (w 0x2bc06b807a827f 0x50409f8021128a 0x1b1c4fc899313c6 0x5e4204841d003e))) (q (q (w 0x22b449888cb127e 0x8603086870ace 0x38bc2c68eb51085 0x784049813c81af) (w 0x102436385e70712 0x1b1c0f9813c827f 0x4f620e89f90812 0x270c4a141418126)) (q (w 0x4dc3db873d027e 0x168c02881468287 0x16a0a4c8c3039a 0x524027c295009e) (w 0x1c1438b80850c9e 0x22cc06182991a42 0x222c2f3831f033a 0x1d9436383fd1186)))))))) (q (q (q (q (w 0x29ac20e89f90812 0x347402dceeb003e 0x233c6fb87b70e7a 0x2160a188c710e2) (w 0x2fc106859103e1 0x954126857d1e9a 0x178409e80490216 0x264c4fc831f03e6)) (q (w 0x8444dc8a6b083a 0x2fe049801f13c6 0x8b412a80cf1c9d 0x10342f080490216) (w 0x169c00f8a6b063e 0x50e20e89930422 0x22d408e89490126 0x11f205fc625017e))) (q (q (w 0x1eac3d787690332 0x268425083d70b92 0xc341878bd70d22 0x19a43db87e30412) (w 0x8b4348411d8216 0xa4c14a809f0676 0x124085811d1372 0x1b1c18f85c3033a)) (q (w 0x27e43db87e30812 0x7c53589e3083a 0x19a449e8929114e 0x189405f89430126) (w 0x184402684fc817f 0x17845538243002e 0x5c1dc809e802f 0x2a9432789b9058a)))) (q (q (q (w 0x220c3968211041a 0x21f44408a8b1112 0x10744c980bf10da 0x5e00f8a6b13c6) (w 0x151435484110e95 0x84c00e837e809b 0xc7c0ce8019009a 0x97c3f884090d8e)) (q (w 0x1edc3f1841d1326 0x37dc4648eeb009b 0x21c408d8a3d119e 0x5c44588c3118e) (w 0x84042801f14d6 0x3ac09f80d6810b 0x2fe2c48021010a 0x1824018c43f0061))) (q (w 0x178414b82490c42 0x4a06bc881081a 0x19cc267817109b2 0x10fc4f58e4513aa) (w 0xeac5508dc30c42 0x1d9406b887d10da 0x8404280bf0812 0xd78b12))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,131955824672880),(2,15975393834818532007958),(3,121510666362994),(4,15772000427),(5,98967590600843),(6,968327252305764378),(7,131956093378672),(8,9187564043220945027206),(9,14362787926),(10,34458333872123552695836698),(11,614091105900292552234269302839),(12,58830448975883),(13,15771984011),(15,420),(16,1080990366621220979),(17,20268843043),(18,986406528108871734),(19,1013431425616298014),(20,11807033231838801215594),(21,1058472920454586482),(22,122105197377608961839251470),(23,1121528813869957273),(24,183632469254158),(25,1837662168725331993),(26,98415552807026),(27,13578308006559611707409),(28,14698111115),(29,8080619744875436965902),(30,481941791085092878),(31,8080619713538214322190),(32,14698127515),(33,1040451924875878514),(34,16711032912),(35,517972787999858726),(36,916146359717950851494646571027),(37,9187564043225844498547),(38,164715941728415152318309230621950845640718),(39,91284894117778185890521102),(42,1058472920454709362),(43,886440332763672841439801040966),(44,103366039781530),(45,4766816914789292465421205971042335),(46,9187491959789323427954),(47,74962256311735307656568946),(48,16644964534),(49,1121524415823773900),(50,9187519003931036016754),(51,450644632486203614826712457270),(52,1040451924875903126),(53,9187564043225575350295),(55,8080218893171848110102),(56,136903493353586),(57,118207768846450),(58,252231818252902422),(59,50029859618835),(60,247615512838154366534862200838),(61,56),(62,8892389116447519326322),(63,32040334496783530580992023),(65,5838921759),(66,1117019163640184947),(68,183),(71,66192894945475496132231199),(72,1013396787845799966),(74,159),(75,1466523),(76,544983387358879758),(77,12684992669),(78,1504264404458881038),(79,32342455257716895141478406),(80,136905372786745),(81,3547153),(82,74960116183138948078551176),(83,8120623152),(84,86322065752154),(85,2434166482744992814041768730624034),(86,16107618358),(87,1360145918250639405),(88,129207382007947),(89,27649843255),(90,108210298300753607003660310),(91,213857293451279),(92,916177787546131378791088799762),(93,4206335084793312657414),(94,120410617757835),(95,581901338414182148012474032159),(96,136904365744242),(98,74962034910267431640809586),(99,614090803521047510006952026142),(100,168229104672791),(101,129207314825355),(102,129206375235757),(103,1841990940500246534),(104,62476170260689030679289810233936191522),(105,2040052),(106,9187564045424397779089),(107,581901338414182148012474032151),(108,1824012830304206920),(109,65889777709046191922167814),(110,47832447049742),(111,1837523629186318408),(112,16712081639),(113,6937198172229856566662895749570642),(114,1085496714423672977),(115,120960977551517),(116,129207784521867),(117,132506923581613),(118,3547313),(119,1080987070502256670),(120,4206308062100735057990),(121,55011437936697348349935647),(123,8356600374032190995627522342182946),(125,7464798344880947003146503763738711),(127,124259243548786),(129,5050889512039948039955564945719410),(137,1058466873409642653),(138,1072090531616979522691889545222),(139,513458190034591775),(140,9187564045425673191538),(141,916150591106109664907825397814),(143,1080983769550954550),(144,827484),(145,8302016735548023234574),(146,120410952900755),(147,9187564043222757023858),(148,104580717486321694822285343),(149,1441288232415510558),(150,8634058111280999530550),(151,1121523862712033394),(153,8080493646288585113623),(155,136351656951838),(156,4464503909244412878862),(157,101712409665628),(158,477438189041344526),(159,129199528927263),(160,58281028935711),(161,21377026279407790071524577756815434329300891066382),(162,4464562444494226735119),(163,183623408467999),(167,15089589791726120427526),(169,8080493622092819062807),(173,711647912874401840),(176,3724368744993824620562818228358145883599159310),(179,9150666051473898553478),(182,1121528812058116210),(183,9187293788211378331798),(184,75264524637602519377870963),(188,1080990366620844071),(191,136350045495326),(199,15052993577442018517068),(200,8855495625552529277082),(201,36574175471421786637598734),(204,14942272545964605792262),(206,157232243359758),(208,8892366595152122929266),(213,8302003195060381950066),(216,916150893189774406357742985266),(218,8301854571868054609943),(219,193520556802128),(220,1540279456911376406),(222,1080993112984207494),(225,48),(230,31133529438102815655477258),(235,579424250811919991410277793906),(244,33853797202363193859080249),(246,124804368777350),(248,14905419600110310195234),(249,20267163662),(254,62129588412507),(261,1540278906820018198),(267,10847144912192706764806),(280,1824012831176761416),(282,1058472921126355058),(291,30239791308823),(301,33853797224871843798065186),(310,1121520566727778418),(313,1823976542863245327),(317,3209985700643714883598),(318,1837662170134642785),(320,14351814606019314769930),(323,66528037576784),(339,8523409193480704680050),(361,1117015867520909405),(363,1237023),(364,104580717184546428888506450),(376,26390359621646),(378,9187564043226314358899),(382,463924093771833369),(386,5369282591),(397,1121531011081502901),(399,2080555022),(400,216193674915266574),(402,1842027226665984034),(404,871606505412262571960665653273),(406,30789547057174),(415,8080642258478279213170),(428,479173069921986521708086463953181520019462),(430,8892366595151988711538),(437,6510313560),(438,252227969492369422),(439,1058466323184050376),(443,2066283061724846407694),(446,3691380761),(447,517972787932479526),(461,15100780689),(463,16107421726),(470,14228750536),(494,20106601917395091232701871271897718807),(510,432),(516,428),(518,56628540211214),(525,6715051742025534922777),(526,424),(532,9150643533480191475826),(541,8120967259),(558,123709286916241),(565,1035927979517337616),(581,11437499269896189689875),(582,120410953375858),(585,120410684416114),(600,990912328974418034),(614,1269791),(624,132506252435616),(630,991287),(632,3547249),(640,53332219920413),(645,986403774699151391),(654,1017933926738837618),(677,56630687907854),(691,113),(693,3800421136335905357838),(698,2028377149487147582856308617043978),(703,194620672491619),(704,194621209395299),(705,15705333875),(706,129208120270962),(707,15705358563),(708,15436898419),(715,132506252443860),(716,6510190606),(726,98967590625448),(728,8265109703064537874528),(732,2080555025),(735,30788406132753),(737,1288077325875011598),(750,66526963793951),(752,56628540162062),(757,247603725516224686324409581583),(766,8671014676762847412338),(779,277331515939561726010775109666),(784,616566986015657720641381187614),(787,124258908258418),(803,871540014381323158928704684057),(823,1035951071812124711),(826,120402764980251),(827,3210102802481504575502),(828,136905641074802),(830,9150643533480057020530),(836,416),(850,123709890977992),(856,189172077151043598),(858,193520556769309),(864,15089887040847405711394),(866,1966224),(867,3514655),(869,66527433523256),(877,19193389078),(883,3383583),(888,132505379938449),(893,3187043),(895,3186983),(898,3186987),(903,50029859676174),(905,202317723689040),(906,4169432579003291844622),(911,1035907085977772054),(913,131957301944492),(915,170979024748575),(916,1292563332980850710),(918,8633787858466026315806),(919,963870386419859479),(928,1062978718434410635),(929,8043744285425212391538),(931,3547457),(935,3318099),(936,3318105),(945,3481935),(946,3514703),(950,711649014735487006),(953,3449175),(961,7932775542222855159822),(962,3514715),(964,30238918754318),(968,131956428898385),(970,1080944184179867760),(976,3383655),(977,3449191),(978,157232243326993),(980,5829819672029389119510),(987,413),(988,3481963),(998,120410952876146),(1003,2080587793),(1007,123709756219537),(1015,1612345848116207671),(1017,183623811121183),(1018,75264524655623512339390578),(1020,75264155635162102235725938),(1028,9187564043226246914162),(1043,1017933926604423282),(1083,136905372541043),(1094,819735405792378934),(1113,3547184),(1126,1058473471284658290),(1137,1121528264047370354),(1147,124259109585010),(1150,9187564043225575850098),(1155,8855495625552462184620),(1170,9187537021627811831922),(1173,16107962464),(1174,194069171585038),(1184,8043600154838469697559),(1189,120410953269362),(1196,2941249),(1206,2941215),(1215,3383599),(1219,458800),(1220,508960090381082646),(1222,6510313489),(1225,3481959),(1230,3547423),(1233,17),(1236,1116992773749678110),(1241,1117024661197946937),(1242,9187577556224219463794),(1245,253978),(1248,118211795402866),(1249,21475827767),(1250,126457864577158),(1258,1008926173902274590),(1260,3514721),(1261,131951999451151),(1265,3449143),(1269,1085491219281461263),(1274,8486322015906839584791),(1275,103972048137830297382748184),(1276,3481903),(1278,9187537018878160076914),(1281,3383607),(1282,1058466873409724530),(1293,3547439),(1295,9150593984536427307062),(1296,53332153016342),(1297,3416445),(1299,1117015865104793657),(1305,3221536782),(1308,3416411),(1310,8634112154473641828406),(1312,15053083657681976754216),(1316,450585),(1317,136905372598441),(1323,8671014676764995158130),(1324,56628540211242),(1325,120410952753266),(1326,123159933321309),(1331,1049459124130234482),(1332,1058472916629209118),(1333,3449203),(1335,129207784546474),(1342,1116972981198831730),(1345,9187537010630480781426),(1348,134704335847539),(1351,3221569550),(1353,1058473471284396146),(1356,136901345615986),(1359,1121528814071316649),(1360,10604380175),(1362,1612345298024710199),(1369,253974),(1374,123707273224246),(1375,12214992950),(1376,16107307057),(1377,208914793455708),(1383,120410617782426),(1386,16712007728),(1387,16712007857),(1390,6107160605),(1396,9187564044875917443254),(1402,819734300642762767),(1410,53332421525578),(1424,193521630584924),(1430,193522167455817),(1431,6510305368),(1454,136904701657257),(1472,1085496168627699916),(1513,14428987415),(1518,1080963972637270070),(1547,127008022667399),(1558,1085496717980950733),(1570,127008761258150),(1573,127008022642823),(1591,1085496168560730313),(1605,1292595222442418224),(1646,1666395090622799925),(1660,136904701190297),(1670,116009685147786),(1678,21475827765),(1679,208928684867637),(1680,1747451634491203618),(1684,1819509228529131554),(1685,819754099772031030),(1693,1288079523287638030),(1701,247724370334785558),(1712,1040455772025569414),(1722,981871586695684126),(1735,1035914781552861214),(1736,810742502202261534),(1753,1013429777154179228),(1761,8892141388778314014750),(1772,9150666051479267508390),(1773,66497856761726133561598092),(1774,1080993118353195178),(1782,124806650757288),(1787,1116992770998689846),(1806,16712007737),(1815,1035926881885814886),(1818,963870386016215063),(1820,1117019163639873575),(1826,123155906297871),(1828,2621553),(1835,26390829457430),(1871,75264229273503114548084790),(1872,1085496717511073962),(1882,136905372278937),(1894,891425031574052344718489354278),(1896,487304290122605574901487157182466651111458),(1902,1612345298024849463),(1904,75264524660127115389788336),(1909,100066161770511),(1914,136905573703833),(1915,8855256872091256086551),(1918,1116992772810154000),(1927,136905372786872),(1945,1598832846787977250),(1953,539769061058762446553242501160),(1958,13208386729564038815799),(1969,1080990361923018823),(1979,1080950778497736734),(2001,66528171794523),(2002,66526963785815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x278c06b8e1d0629 0x364410885db003e 0x162407580bf1102 0x50a05fc021010a) (w 0x27e40f9813d0afa 0x35e3128093083a 0x4c2688a8901a5 0x1b1c18f85c301ea)) (q (w 0x2aa069c0930812 0x10342f0822d049a 0x27ac0b889d48157 0x17c4305864108be) (w 0x370c219842f0026 0x33740558aa11b1e 0x3d3455285bb07a2 0x21f444088830e5a))) (q (q (w 0x1ee453580d310da 0x2fc20e801f1326 0x8404286870c4a 0xecc00e83588157) (w 0x10fc23383051182 0x30c45982970c7e 0x1b1c1fe831f033a 0x204c20489d90eca)) (q (w 0x2fe44588c31346 0x18940758e9f1dd6 0x3241c640d390e2 0x99c0e686710c9e) (w 0x29ac3db873d1186 0x84c0008719003e 0x3b454f40019116 0x33c52040c99a56)))) (q (q (q (w 0xa4c00e83d1045a 0x32200ec37f008e 0x12400c801d0002 0x1a1c312831f033a) (w 0x102436383fd1116 0x7c535841d13f2 0x3bac4648a3d118e 0x2ac463887101a6)) (q (w 0x60108589010a 0x2e2023c8770635 0x674082830f0332 0x83c146831f0b86) (w 0x29ac20486c70e9e 0xa042454085803e 0x21414a808704e6 0x107400f89f913c6))) (q (q (w 0x34a469086fb0afe 0x179c00082e70386 0x2164408929114e 0xc7a023c0471de9) (w 0x210c07e837d0516 0x2141248a6f008e 0x220401080010b12 0x2142768942810b)) (q (w 0x21e082848a810b 0x20b2055c13f0109 0x92419b8a6f008e 0x20b205cca59130e) (w 0x29bc02380c99492 0x4240d840478b12 0x2dc16283170622 0x348402382490bc2))))) (q (q (q (q (w 0x417385890172 0x29ac4f182110042 0x21f44368085003e 0x1cf4055812b0156) (w 0x152c00940478f6e 0x14445f8c2d02e2 0x162410981cd0332 0x13c46388c31116)) (q (w 0x179c18f819d0186 0x10744fc84090d8e 0x348414c87051dd6 0x417381c31a52) (w 0x21c4461888b0042 0xb9c02d404f808e 0x40278df710e2 0x15d2023c047118e))) (q (q (w 0xc7c12682550412 0x10744fc8a8f0526 0x24a445382e70126 0x218c0e9816e809f) (w 0x3f4140884302a2 0x1b1c18f819d01ea 0x9ca02dc8a70812 0x208402d828d010e)) (q (w 0x13c4d18d291a42 0x8400082e7002e 0x24a4453801f13c6 0x13e023893d1102) (w 0x220c7a685bb15a9 0x10744c9840d0126 0x840238017009e 0xa6c14c8ed080b7)))) (q (q (q (w 0x35c436887d0e5a 0xb9c00b868700b6 0x264c01086250002 0x13c1088047083a) (w 0x93402481cc802f 0x2a3c149831f04aa 0x7c535841d13f2 0x7414c81cc809f)) (q (w 0x222c31282e70d0e 0x37dc026401d9186 0x6400e88cf0236 0xc7c0ce804f0092) (w 0x102436382e71dd6 0x7c535841d13f2 0x21c446388c31116 0x11c00b88c9147a))) (q (q (w 0x82a000c0010042 0x1f1407d4017816a 0xa4a00cc76513b2 0x374009401d848e) (w 0x6e00d87408043 0xfd406680b10e46 0x211c60b80690f2a 0x3f400e829f001e)) (q (w 0xff418f8a1b01ea 0x34a42bf8cdc801f 0x2454023c1990f3a 0x740ce829f1262) (w 0x2674535810b0046 0xff400f831f1436 0x167c06e8013001e 0x3e1cf80010bce)))))) (q (q (q (q (q (w 0x8e010806b063d 0x11b414a830f0ca5 0x3a84567857b0492 0x29ac1fe8a1b185a) (w 0x12607a8069003e 0x2cc49c80471231 0x740f9814d0092 0x1b1c50d8a6b033a)) (q (w 0xff43db801f0216 0x179c2cf831f0812 0x3c00080230042 0x8e07080008043) (w 0x3a017c0e5005d 0x840bf800101c2 0x276a010c093001f 0x8c1fe87471c92))) (q (q (w 0x3e010817f001e 0xa0469083310719 0x134c1d7814707e2 0x7414f8931128a) (w 0x1d1c3b280f503e6 0x102436385c30026 0x3c1fe8a1b063e 0x27c14a40218126)) (q (w 0x11e198830d0047 0x252449c804980f6 0x7414d810b020a 0x2cc1fe8a1b063e) (w 0xfb43c1401d8f6e 0x72026c91905a6 0x84049858315d2 0xe7c00ec00f0002)))) (q (q (q (w 0x84574817e8043 0x7400785830002 0x7c40858198801f 0x8626b80f6803b) (w 0xfa428c80e710a5 0x1d9c04e8b210a62 0x6c446404f8f2e 0x312c034848f0c32)) (q (w 0x3b84025401b89a2 0x2cb4068404b85ea 0x233c6fb8a1f1a3a 0x1f8c14b801b0096) (w 0x70c07a89d90e8e 0x2acc20483fd0f6e 0x2304312888b0b3e 0x13840ec8abe8097))) (q (q (w 0x3d400d8e350096 0xbc409401b9566 0x26344198853119e 0x147c20d870f1f46) (w 0x1c3c429402f9182 0x6c45f802f157a 0x3474192401b815a 0xbe1fe87470386)) (q (w 0x233c461888b04fa 0x160c574840913b2 0x15bc01885148097 0x230463781290d4a) (w 0x5343b287850096 0x6c05689bb0812 0x3c43880011dd6 0x2acc5e983048003))))) (q (q (q (q (w 0x347403c400f8892 0x604480008037 0x10244ec864700f5 0xa6414d83288063) (w 0x16e39e878b0097 0x348437f82170045 0xed40b040238536 0x41c03b40698186)) (q (w 0x212c3ef882880d7 0x2404d805880ef 0x5e1da801680b3 0x26ca000c0950001) (w 0xa44c38efd006e 0x1d1c20487651582 0x1edc3e283fd1436 0x15407f81308053))) (q (q (w 0xbc201bc02b0b0a 0x17541b740798126 0x2165ae85fd13fa 0x21e0008ab314d1) (w 0xde00080370e5e 0x276416833710e1 0x84442189290095 0x24c1b680750cde)) (q (w 0x1b6c373878b0e7a 0x23040258832813f 0x1e2c0f9809f1186 0x1bb437389f90e7a) (w 0x12e049836d0db6 0x3f404fc13d1085 0x9420d89408157 0x405588c11066)))) (q (q (q (w 0x204a055c04b0126 0x2c614b829d01aa 0x16a055c5e70155 0x2ce6a583151406) (w 0x21b414c829b0061 0x22c067403190fa 0x25fc4ec82930066 0xc41c8873d0e8a)) (q (w 0x84405980f90202 0x20b443d88711102 0xc6055886d10fa 0x20ca019c337013d) (w 0x250401988c10836 0x179c55980f50f9a 0xc404e80930002 0x8440594031806e))) (q (q (w 0x20b443d88711102 0xce025886d10fa 0x278c19b80171085 0x231a025c7a30ee6) (w 0x12c460883305fa 0xcc04e86db0dd6 0xdc01880130e5e 0x214c56e88be8063)) (q (w 0xde55e80250067 0x4cc019cabd0065 0xc40008ab3036a 0xc6044807b013a) (w 0x2aca025c08b0175 0xa6c024408b8e5e 0x21141fe81c31436 0x41407e810b107e))))))) (q (q (q (q (q (q (w 0x22fa024c0931566 0x20cc46080250836 0x22c01880010092 0x1edc02d837c8063) (w 0x21c443d887d10da 0x2aca018c031105a 0xc40008037036a 0x32443840318116)) (q (w 0xc604a80890062 0x295a01bc11f1181 0x241c2d683a10bae 0x262c280c10012) (w 0x12600082a70961 0xff202dc00106b9 0x1fc006408b800a 0x11e19a804680ff))) (q (q (w 0x1fe2045c0010115 0x4021848d159e 0x22413680848087 0xd2042c0010b0a) (w 0x123428e802b0196 0x23da04ec0010b0a 0x140204bc827012e 0x230450f88cb053e)) (q (w 0x29a4043810f10a6 0x27e04e80130002 0x25c616807d0759 0x3bda03ec0010b0a) (w 0x2b043c883210e2a 0x16ec05281d31542 0x311446682071a1a 0xfd40b383ad077e)))) (q (q (q (w 0x104249819107f6 0x1f402f809f0852 0x21404e8013012e 0x40448a690b0a) (w 0x26243b6405f8062 0x32c07a85b10a32 0x1f340928003140a 0x40188a5b091a)) (q (w 0x248c14f8320812f 0x27e43d866f1c8a 0x24fc2e1896d1549 0x29644289db1ec6) (w 0xc842c083311e65 0x322c36d40ab84f6 0xcb419786a10b76 0x1e8400c40b3853e))) (q (q (w 0x8c409d40198f4e 0x16042dd879d0d42 0x288400c8edd0fde 0x27c059887d1102) (w 0x4c00084f70bce 0x3b7204fc05f012e 0xa7c00c856b0096 0x424088887b1eee)) (q (w 0x404f810f13ea 0x4c02f84f70bce 0x43c0554019812e 0x22b40bc8931014a) (w 0x12e000888513b6 0x12a04fc53f0225 0x25c00985e70032 0x13c4027401980be))))) (q (q (q (q (w 0x6446088cb1dd6 0x494065833e8033 0x40188a5b091a 0x1ad4010838c809f) (w 0x5c49488630a62 0x1dcc3d1873d0f16 0x1e2437586e713c6 0x43c0498a210db6)) (q (w 0x38ba00bc04f0026 0x1d4108846b01ca 0x5b419783570b7e 0x43c0188001013e) (w 0x27da010c04f0026 0x6e43f9875107a6 0xb43b387770cee 0x247c7228005076a))) (q (q (w 0x8400b891b113a 0xc409a8001021e 0x1602780130d0e 0x188421f892d036d) (w 0x15a00bca33052e 0x6dc33c878b0f42 0x370c310843f0de2 0x2a6429880171542)) (q (w 0xea00bc0010062 0x2a0c550880f0896 0xd5c6c8805901ca 0x2134020809f02da) (w 0x21ec4408211002e 0x454c80051b1e 0x13c00980190062 0xe32002c05f0112)))) (q (q (q (w 0x19e4197805712b2 0x70a00bc00100e2 0x231c1da80170162 0x640278013000a) (w 0x395a002c05f0112 0xa7c19683391c72 0x21ea00bc013021e 0x4c0258017018e)) (q (w 0x1402f85e7012e 0x2f740c98012802f 0x232c4638eeb053e 0x5c4608025119e) (w 0x5e002805f0002 0x1cc0658a5b14f9 0x660188001091a 0x8604980991285))) (q (q (w 0x1fbc03a81e90371 0x11040108211076a 0x1e8c071846d007e 0x24c36d86eb0ee6) (w 0x643128013021e 0x5e02f8005002e 0x5c513866f00e9 0x1400c8013021e)) (q (w 0x5e002813700be 0x230450f8067118d 0x400c8013002e 0x16002805f09ee) (w 0x1200bc0a31025 0x43c03c40058112 0x4c2f3804b053e 0x6f41fc89fc8043)))))) (q (q (q (q (q (w 0xac07f8cf9075a 0x42c28031124a 0x29bc03185fc805b 0x19e4016800916ba) (w 0x140008585136a 0x400780028013 0x42b38002801f 0xb40108036805b)) (q (w 0x26004800501de 0x182010c10f010d 0x45c00940098012 0x246403f808a806f) (w 0xee4a188b5124e 0x462004c0890011 0x504488403f8002 0x133402c88628083))) (q (q (w 0x179c09e8d3b1c5e 0x10404984090d8e 0x2acc07a84d11506 0x40188eb51532) (w 0x179c0028009007e 0x12e04180128083 0x39474f40418082 0x2fc54c881310a6)) (q (w 0x231c77589a315ba 0xc40008041117e 0x14004803f0c4a 0x99c30b86ac807f) (w 0x292c0b68d910806 0x347c19783351532 0x10fc511873d00f6 0x21ec6ba86890f6e)))) (q (q (q (w 0xfc436887113aa 0x142f380310002 0xc5a01fc0090c4a 0x174c54982070e4e) (w 0x189c1f4800b0572 0xebc26580e90cfa 0x3fc07a8d6114fa 0x161407580550056)) (q (w 0xfc004804b0002 0x22fc21d88ce8013 0xfc00280091182 0x179c276803a8013) (w 0xbc4ec827c8017 0x230c46088cf0812 0x2c025402b9116 0xfc00480050056))) (q (q (w 0x247c7d28910800b 0x26087808b1286 0x22401f8005026d 0x40428234800b) (w 0xc43ef871e8017 0x1f7c56087a8805f 0x5b201dc0050062 0x1ac419782491d42)) (q (w 0x84401d8aa104f6 0x2c000810f005e 0xee00280310fbe 0xbc43b380690fad) (w 0x2bd401fc29d0146 0xec44588c71026 0x1f7c27b800b0bce 0x13c00980050062))))) (q (q (q (q (w 0xb602d802c8077 0x1401d804b0016 0x15dc23388e28083 0x1f5c40981d91b66) (w 0x22fc55e885302aa 0x4005803b0082 0x3772005c0050062 0x81c1248dd903f2)) (q (w 0x3bac14f8a33151e 0x4c03e80211196 0x2c0008585013a 0xc8414e80768043) (w 0x2a8438f82110272 0xc409a810f0fbe 0x1f7c01f88128077 0xec44588c71dd6))) (q (q (w 0x6400984f70062 0x2c00285e70042 0x1c0d080608033 0x8d402580218002) (w 0x2c00280010032 0x2e00280190066 0xc200cc3391c71 0x165a019c00100e6)) (q (w 0x1a8444285d9004e 0xcbc4d4856700e2 0x14000800b00f6 0xe400840058112) (w 0xc452d81250086 0x142c001400b8002 0x24ac0258001091a 0x44005804a8023)))) (q (q (q (w 0x2f420b854c8017 0x49428e803503ae 0x9b40188a5b091a 0x392449f40118002) (w 0x54c3db808b0e7a 0x2e02013c00b0002 0x2a456789c514ce 0x296c246894b0022)) (q (w 0x46000858709ee 0x1400580270096 0x49c1578dec8017 0x173c0978ae90fea) (w 0x2afc013c0310002 0x23c4634035815a 0x230c0128013006a 0x14000800b1116))) (q (q (w 0x24ac007804a8017 0x456b88fc801f 0x3e007804b0b9e 0x11a01acaa1063d) (w 0xb64489807b0126 0x42c268846d0242 0x27e455980f5020a 0x178201dca5d083a)) (q (w 0x51c48880db00a6 0xfe28f80931376 0x7cc69080510501 0x24c4dd81c3028e) (w 0x347c20e876313f2 0x134c1d7803f0242 0x2acc07a81050216 0x10743b187b70e7a)))))))) (q (q (q (q (q (q (w 0xcc42f58046807f 0x1ec082810b066a 0x248448f808b015e 0x63401f891b113a) (w 0x28e451189f90076 0x3c0028689083a 0x232a007c04b0016 0x232401dc8bf03fa)) (q (w 0x9c079403f800a 0x1446488bf007e 0x1b404d8dda807f 0x34ac003812d029a) (w 0x22fc0188eb5001a 0xf2020c0010182 0x204c02080131dd6 0xec46388bf1346))) (q (q (w 0x230401f88c90b0e 0x2e002800b001e 0x2844c3400f873e 0x3c013880f053a) (w 0x3c2007c0050016 0x44009818f1b1e 0x4643d800110fa 0x3642f484a11609)) (q (w 0x275459783d30d5a 0x3b3400888791aea 0x7c436084030f62 0xcd419880af02da) (w 0x288c3d189f9065e 0x1a2400f841d00f6 0x2204108839f0c4a 0x21c443d8883001e)))) (q (q (q (w 0x1a1c005886d10fa 0xda005c0050002 0x42b389b30006 0x2f74143400f8016) (w 0x3c46088cf1196 0x54c559400f8016 0x8c45940118002 0x4340838d1d028a)) (q (w 0xff4037873d13f2 0x9400987b7083a 0x230c46088c9119e 0x1400080111116) (w 0x132008c59f0016 0x3d0a00fc9490126 0x1a44272859507ba 0x2cb468e825b0d96))) (q (q (w 0x1f8c3c5873d0b32 0xa6c14c83390f6e 0x10744fc81f3014e 0x6c00a40238126) (w 0x246c44e89211216 0x42c00f80a70046 0x1edc39e8ab301ea 0x1894000859f0016)) (q (w 0x12f40028011001e 0x147c2ee400f8096 0x3c46088cf117e 0x1b6a007c00b0022) (w 0x641bb40118e52 0x147415c80930022 0x54c00285870002 0x12c007800b0002))))) (q (q (q (q (w 0x152c33a89ba8023 0x231c4608eeb06d6 0x9450f8013001e 0x4600580110002) (w 0x22c08b83391285 0x7200ac001021e 0x2bc0068d1f066a 0x2464169807b0116)) (q (w 0x250c45a89271292 0x27e43db873d1272 0x270c0048013083a 0x1edc39e86891446) (w 0x2c00780050022 0x2c09b800b0056 0x1e9477e40098112 0x1b1c000810f022e))) (q (q (w 0xff400980170812 0xc43ef80348017 0x12b406f400d821e 0x53c354845908a6) (w 0x43430687131586 0x1fec2dc87d71196 0x34ac05188090f9e 0x2af4464881310a6)) (q (w 0x4c006888b1186 0x2a6400280650fbe 0x240188cf90002 0x4c08b812c801b) (w 0xe6c02e81ab065e 0xc4002800103b2 0x3c3c001400f8012 0x403d8045065e)))) (q (q (q (w 0x4003856f087e 0x1b12001c00d0012 0x3c00187431012 0xc454c8cf9001a) (w 0x7b2001c0010012 0x305c01980490072 0x360188001018a 0xc40ec84e100c1)) (q (w 0x34005c00b0012 0x360018009000a 0x15c422e82d71381 0x24018800703b2) (w 0x165a008c001001a 0xc7c01480f51382 0x3400380050006 0x240088aa10002))) (q (q (w 0x1a2451c81290096 0xe0068009000a 0x2401887df001d 0x360008102800f) (w 0x2afc087808b005d 0x161c004800d0026 0x3600380050006 0xc006802d0011)) (q (w 0x11ac0878114801f 0x48c0408af5011a 0x341fe800f0026 0xc0048001000e) (w 0x4062800a800f 0xc00380050b0e 0xc0038021000b 0x1ac0a2400b8012)))))) (q (q (w 0x222c46188cf117e 0x2c0098123002a 0x240018007000a 0x3644404839e8007) (w 0xc40008a9919f2 0x40ad88808003 0x4dc048880f053a 0x24018800310e2)) (w 0x950112 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  intro h16 h23 h30 h32 h39 h55 h59 h61 h62 h95 h96 h97 h108 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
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
  have u87 := (R u23 Z1129 23)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3882,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z912 82),(R (R Z1901 u97 97) u103 103),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u23 Z308 23),Z3975,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1119 82),Z2089,(R Z3012 u126 126)⟩,⟨⟨Z520,Z4118,Z520,Z520⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3500⟩,⟨Z657,(R u127 (R u95 Z1592 95) 127),Z2512,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3912,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z965 u87 87),(R u98 Z1944 98),(R Z2804 u126 126)⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,(R u23 Z1192 23),(R u34 Z2119 34),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,(R u95 Z1373 95),Z2333,Z3572⟩,⟨Z716,(R u98 Z1735 98),Z2598,Z3784⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3933,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),(R u39 Z2013 39),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1247,Z2179,Z3328⟩,⟨⟨Z612,Z4155,Z612,Z612⟩,(R u32 Z1407 32),Z2368,Z3616⟩,⟨(R u95 Z762 95),Z1792,Z2655,Z3816⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3954,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,Z2054,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z471,Z4061,Z471,Z471⟩,Z1283,Z2231,Z3451⟩,⟨Z633,Z1447,Z2435,Z3682⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z2696,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z922 23),(R u34 Z1911 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u39 Z315 39),Z3979,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u23 Z1130 23),Z2096,Z3085⟩,⟨⟨Z528,Z4122,Z528,Z528⟩,Z1343,Z2307,Z3524⟩,⟨Z664,(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R Z2538 u97 97),Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3916,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z974 18),Z1955,Z2875⟩,⟨⟨Z380,Z4006,Z380,Z380⟩,(R u32 Z1200 32),(R u34 Z2131 34),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z554,Z4141,Z554,Z554⟩,Z1381,(R u62 Z2341 62),Z3578⟩,⟨Z720,(R u98 Z1740 98),(R (R Z2619 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3937,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1023,(R u39 Z2019 39),Z2922⟩,⟨⟨(R u1 Z423 1),Z4045,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1256,(R Z2196 u59 59),Z3339⟩,⟨⟨(R Z616 u108 108),Z4160,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1418,(R Z2379 u126 126),Z3620⟩,⟨Z805,(R (R Z1798 u97 97) u103 103),Z2670,Z3829⟩⟩,⟨⟨⟨Z276,Z3958,Z276,Z276⟩,(R u18 Z1077 18),(R Z2059 u103 103),(R u62 Z2966 62)⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,(R u18 Z1290 18),Z2239,Z3462⟩,⟨Z639,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2459 u16 16) u64 64),Z3697⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2706,Z3863⟩⟩⟩,⟨⟨⟨⟨Z88,Z3899,Z88,Z88⟩,(R u23 Z935 23),(R u34 Z1922 34),(R u62 Z2762 62)⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z3986,(R u39 (R u23 Z319 23) 39),(R u39 (R u23 Z319 23) 39)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2106,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z532,Z4127,Z532,Z532⟩,(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3540⟩,⟨(R (R Z695 u16 16) u30 30),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3761⟩⟩,⟨⟨⟨Z139,Z3921,Z139,Z139⟩,(R u18 Z986 18),(R u39 Z1967 39),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z392,Z4011,Z392,Z392⟩,(R (R Z1229 u87 87) u96 96),(R u98 Z2148 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z559,Z4145,Z559,Z559⟩,(R u32 Z1395 32),(R u62 Z2345 62),Z3591⟩,⟨Z735,(R u39 Z1751 39),(R (R Z2642 u119 119) u123 123),Z3800⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3942,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1037 23),Z2026,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4051,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1265,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3392⟩,⟨Z620,Z1429,(R u63 Z2388 63),Z3637⟩,⟨Z812,(R u34 Z1802 34),Z2679,Z3833⟩⟩,⟨⟨⟨Z293,Z3964,Z293,Z293⟩,(R u18 Z1095 18),Z2067,(R u62 Z2972 62)⟩,⟨⟨(R Z509 u66 66),Z4093,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1311 u30 30),Z2243,Z3467⟩,⟨Z646,(R u95 Z1485 95),(R (R Z2483 u108 108) u111 111),Z3716⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1868 39),(R (R Z2721 u55 55) u61 61),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3907,(R u1 Z101 1),(R u1 Z101 1)⟩,Z952,(R u98 Z1937 98),Z2782⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z3997,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R u32 (R u23 Z1184 23) 32),(R Z2114 u97 97),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,(R u95 Z1368 95),Z2329,Z3559⟩,⟨Z711,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3765⟩⟩,⟨⟨⟨Z172,Z3929,Z172,Z172⟩,(R u82 Z999 82),(R (R u39 Z1982 39) u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z403,Z4034,Z403,Z403⟩,Z1235,(R u98 Z2161 98),Z3321⟩,⟨⟨Z593,Z4149,Z593,Z593⟩,(R u32 Z1401 32),Z2357,Z3596⟩,⟨(R Z750 u31 31),(R u39 Z1765 39),(R (R Z2646 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3950,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1048,Z2030,Z2948⟩,⟨⟨(R u65 Z449 65),Z4057,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1274,Z2226,Z3441⟩,⟨Z628,(R Z1441 u96 96),(R u63 Z2398 63),Z3665⟩,⟨Z821,(R u34 Z1814 34),Z2690,Z3841⟩⟩,⟨⟨⟨Z300,Z3971,Z300,Z300⟩,(R u82 Z1109 82),Z2080,Z2994⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,(R u82 Z1323 82),Z2277,Z3493⟩,⟨Z652,Z1534,(R (R Z2487 u108 108) u128 128),Z3725⟩,⟨(R u82 Z906 82),Z1888,Z2732,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z914 82),Z1905,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u39 Z309 39),Z3976,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1120 82),Z2091,(R Z3016 u126 126)⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,(R u82 Z1334 82),(R Z2299 u61 61),Z3505⟩,⟨Z658,(R u127 (R u95 Z1595 95) 127),Z2513,Z3738⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3913,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z966 u87 87),(R u98 Z1948 98),(R Z2805 u126 126)⟩,⟨⟨(R Z377 u16 16),Z4003,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1196 32),(R u34 Z2122 34),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z547,Z4137,Z547,Z547⟩,Z1375,(R u62 Z2335 62),Z3574⟩,⟨Z717,(R u98 Z1736 98),Z2610,Z3787⟩⟩,⟨⟨⟨Z194,Z3934,Z194,Z194⟩,(R u82 Z1011 82),(R u39 Z2014 39),Z2912⟩,⟨⟨(R u1 Z417 1),Z4042,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,(R Z2191 u59 59),Z3333⟩,⟨⟨(R Z613 u108 108),Z4156,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u32 Z1411 32),Z2370,Z3617⟩,⟨(R u95 Z767 95),(R (R Z1793 u97 97) u103 103),Z2656,Z3823⟩⟩,⟨⟨⟨Z244,Z3955,Z244,Z244⟩,(R Z1070 u87 87),Z2055,(R Z2963 u125 125)⟩,⟨⟨Z478,Z4062,Z478,Z478⟩,Z1286,Z2233,Z3452⟩,⟨Z634,Z1464,Z2446,Z3684⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),Z2697,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3895,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z924 23),(R u34 Z1916 34),Z2753⟩,⟨⟨(R u39 (R u23 Z316 23) 39),Z3983,(R u39 (R u23 Z316 23) 39),(R u39 (R u23 Z316 23) 39)⟩,(R u23 Z1132 23),Z2097,Z3087⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,Z1344,Z2311,Z3536⟩,⟨Z665,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z2539 u97 97),Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3918,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),(R u39 Z1959 39),Z2878⟩,⟨⟨Z382,Z4007,Z382,Z382⟩,(R u32 Z1202 32),(R u34 Z2132 34),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z556,Z4142,Z556,Z556⟩,(R u95 Z1384 95),Z2342,Z3579⟩,⟨Z721,(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),Z3793⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3938,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1025 23),(R u39 Z2020 39),Z2932⟩,⟨⟨(R u1 Z424 1),Z4046,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,Z2211,Z3341⟩,⟨⟨(R Z617 u108 108),Z4162,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1423,(R Z2380 u126 126),Z3632⟩,⟨Z807,Z1799,Z2671,Z3830⟩⟩,⟨⟨⟨Z283,Z3959,Z283,Z283⟩,(R u18 Z1083 18),(R Z2060 u103 103),Z2968⟩,⟨⟨Z498,Z4085,Z498,Z498⟩,(R u18 Z1297 18),Z2240,Z3463⟩,⟨Z640,(R (R Z1473 u31 31) u61 61),(R (R Z2460 u16 16) u64 64),Z3703⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1854 39),Z2707,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3901,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u23 Z936 23),(R u34 Z1924 34),(R u62 Z2767 62)⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z3991,(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2109,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z536,Z4128,Z536,Z536⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3542⟩,⟨(R (R Z697 u16 16) u30 30),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3762⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,Z995,(R u39 Z1971 39),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z400,Z4012,Z400,Z400⟩,(R (R Z1230 u87 87) u96 96),(R u98 Z2151 98),Z3317⟩,⟨⟨Z564,Z4146,Z564,Z564⟩,Z1398,(R u62 Z2348 62),Z3593⟩,⟨(R (R Z747 u16 16) u31 31),(R u39 Z1752 39),(R Z2643 u119 119),Z3801⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3944,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u23 Z1038 23),Z2027,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4054,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1267,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3395⟩,⟨Z621,Z1430,(R u63 (R u39 Z2390 39) 63),Z3639⟩,⟨Z814,(R u34 Z1810 34),Z2680,Z3835⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3965,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1103 82),Z2070,(R u62 Z2977 62)⟩,⟨⟨(R Z510 u66 66),Z4095,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1316 82),Z2247,Z3488⟩,⟨Z648,(R u95 Z1487 95),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3719⟩,⟨(R u82 Z901 82),Z1877,(R (R Z2722 u55 55) u61 61),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,Z953,(R u98 Z1938 98),Z2783⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z3998,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,(R u32 (R u23 Z1187 23) 32),(R Z2115 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z543,Z4133,Z543,Z543⟩,Z1369,Z2330,Z3560⟩,⟨Z712,(R u34 Z1719 34),(R u98 (R u82 Z2586 82) 98),Z3771⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,(R u82 Z1000 82),(R (R u39 Z1983 39) u55 55),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,Z1236,(R Z2166 u108 108),Z3323⟩,⟨⟨Z594,Z4150,Z594,Z594⟩,Z1403,Z2359,Z3613⟩,⟨Z751,Z1780,Z2647,Z3808⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3951,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1057,Z2051,Z2958⟩,⟨⟨(R u65 Z450 65),Z4058,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1277,Z2228,Z3445⟩,⟨Z630,(R Z1442 u96 96),(R u63 (R u39 Z2399 39) 63),Z3668⟩,⟨(R Z824 u96 96),(R u98 Z1826 98),Z2691,Z3847⟩⟩,⟨⟨⟨(R u39 Z304 39),Z3972,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u82 Z1113 82),Z2083,Z2995⟩,⟨⟨Z517,Z4115,Z517,Z517⟩,(R u82 Z1325 82),Z2281,Z3495⟩,⟨Z653,(R (R Z1548 u96 96) u126 126),Z2488,Z3726⟩,⟨(R u82 Z907 82),Z1898,Z2733,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z3977,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,(R u82 Z1121 82),Z2093,(R Z3017 u126 126)⟩,⟨⟨Z524,Z4120,Z524,Z524⟩,Z1337,(R Z2300 u61 61),Z3510⟩,⟨Z659,(R u127 (R u95 Z1598 95) 127),Z2525,Z3739⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3914,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R u98 Z1949 98),Z2859⟩,⟨⟨(R Z378 u16 16),Z4004,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1197 32),(R u34 Z2125 34),(R u62 Z3194 62)⟩,⟨⟨Z548,Z4138,Z548,Z548⟩,(R u95 Z1378 95),(R u62 Z2337 62),Z3575⟩,⟨Z718,(R u98 Z1737 98),(R (R Z2615 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3935,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1012 82),(R u39 Z2016 39),Z2920⟩,⟨⟨(R u1 Z420 1),Z4043,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,(R Z2193 u59 59),Z3335⟩,⟨⟨(R Z614 u108 108),Z4158,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u32 Z1412 32),(R Z2376 u126 126),Z3618⟩,⟨(R Z772 u111 111),(R (R Z1794 u97 97) u103 103),Z2664,Z3826⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3956,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1072 u87 87),Z2056,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z483 u2 2),Z4063,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1287,Z2235,Z3456⟩,⟨Z637,(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2456 u64 64),Z3686⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2699,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u34 Z1917 34),(R u62 Z2755 62)⟩,⟨⟨(R u23 Z317 23),Z3984,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1135 23),Z2102,Z3091⟩,⟨⟨Z530,Z4125,Z530,Z530⟩,Z1349,Z2320,Z3538⟩,⟨Z671,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),Z2541,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3919,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u39 Z1962 39),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z384,Z4009,Z384,Z384⟩,Z1224,(R u34 Z2134 34),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z557,Z4143,Z557,Z557⟩,(R Z1391 u123 123),(R u62 Z2343 62),Z3582⟩,⟨Z722,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2623,Z3794⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3940,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1027 23),(R u39 Z2021 39),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4047,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3359⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,Z1424,(R Z2381 u126 126),Z3633⟩,⟨Z808,(R u34 Z1800 34),Z2673,Z3831⟩⟩,⟨⟨⟨Z287,Z3961,Z287,Z287⟩,(R u18 Z1088 18),Z2064,Z2969⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,(R u18 Z1302 18),Z2241,Z3464⟩,⟨Z643,(R u95 Z1474 95),Z2476,Z3704⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1866 39),Z2710,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3902,(R u1 Z99 1),(R u1 Z99 1)⟩,Z937,(R u98 Z1932 98),(R u62 Z2768 62)⟩,⟨⟨Z328,Z3995,Z328,Z328⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2111 u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z539,Z4129,Z539,Z539⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨Z701,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3763⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,(R u82 Z997 82),(R u39 Z1976 39),Z2897⟩,⟨⟨Z401,Z4013,Z401,Z401⟩,(R (R Z1232 u87 87) u96 96),(R u98 Z2152 98),Z3318⟩,⟨⟨Z565,Z4147,Z565,Z565⟩,(R u32 Z1399 32),(R u62 Z2349 62),Z3594⟩,⟨(R (R Z748 u16 16) u31 31),(R u39 Z1763 39),(R Z2644 u123 123),Z3803⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3945,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u23 Z1039 23),Z2028,Z2946⟩,⟨⟨(R u65 Z446 65),Z4055,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1268,(R (R Z2222 u111 111) u123 123),Z3417⟩,⟨Z622,Z1436,(R u63 Z2392 63),Z3641⟩,⟨Z816,(R u34 Z1811 34),Z2681,Z3837⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3967,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1107 82),Z2076,(R u62 Z2978 62)⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,(R u82 Z1319 82),Z2249,Z3489⟩,⟨Z650,(R Z1498 u125 125),(R (R Z2485 u111 111) u128 128),Z3722⟩,⟨(R u82 Z902 82),Z1886,(R (R Z2724 u55 55) u61 61),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,Z963,(R u98 Z1942 98),Z2789⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z3999,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,(R u32 (R u23 Z1190 23) 32),(R Z2116 u97 97),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z544,Z4134,Z544,Z544⟩,Z1370,Z2331,Z3561⟩,⟨Z713,(R u34 Z1726 34),(R u98 (R u82 Z2587 82) 98),Z3773⟩⟩,⟨⟨⟨Z185,Z3931,Z185,Z185⟩,(R u82 Z1007 82),(R (R u39 Z1984 39) u55 55),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z405,Z4039,Z405,Z405⟩,Z1239,Z2170,Z3325⟩,⟨⟨Z597,Z4153,Z597,Z597⟩,Z1404,Z2362,Z3614⟩,⟨(R u95 Z753 95),Z1781,Z2652,Z3809⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3952,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1058,Z2052,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4059,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1280,Z2229,Z3447⟩,⟨Z631,(R Z1443 u96 96),(R u63 Z2401 63),Z3670⟩,⟨Z830,(R u98 Z1828 98),Z2692,Z3848⟩⟩,⟨⟨⟨Z305,Z3973,Z305,Z305⟩,(R u82 Z1114 82),Z2086,Z3001⟩,⟨⟨Z518,Z4116,Z518,Z518⟩,(R u82 Z1328 82),Z2283,Z3496⟩,⟨Z654,(R (R Z1549 u96 96) u126 126),Z2499,Z3730⟩,⟨(R u82 Z909 82),(R (R Z1899 u97 97) u103 103),Z2736,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,(R u34 Z1910 34),(R Z2751 u125 125)⟩,⟨⟨(R u23 Z314 23),Z3978,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1126,Z2094,Z3071⟩,⟨⟨Z525,Z4121,Z525,Z525⟩,Z1341,(R Z2302 u61 61),Z3517⟩,⟨Z663,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2537 u97 97),Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3915,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z971 18),(R u98 Z1950 98),Z2872⟩,⟨⟨(R Z379 u16 16),Z4005,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u32 Z1199 32),(R u34 Z2128 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z551,Z4139,Z551,Z551⟩,(R u95 Z1379 95),(R u62 Z2339 62),Z3577⟩,⟨Z719,(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3936,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1021,(R u39 Z2017 39),Z2921⟩,⟨⟨(R u1 Z421 1),Z4044,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1254,(R Z2195 u59 59),Z3337⟩,⟨⟨(R Z615 u108 108),Z4159,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u32 Z1413 32),(R Z2378 u126 126),Z3619⟩,⟨Z804,(R (R Z1795 u97 97) u103 103),Z2665,Z3827⟩⟩,⟨⟨⟨Z275,Z3957,Z275,Z275⟩,Z1076,Z2057,Z2965⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,Z1288,Z2236,Z3460⟩,⟨Z638,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2458 u16 16) u64 64),Z3688⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1850 u108 108),Z2700,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3897,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z934 23),(R u34 Z1918 34),(R u62 Z2761 62)⟩,⟨⟨(R u39 Z318 39),Z3985,(R u39 Z318 39),(R u39 Z318 39)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2103,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z531,Z4126,Z531,Z531⟩,Z1355,(R (R Z2323 u111 111) u125 125),Z3539⟩,⟨(R (R Z694 u16 16) u30 30),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3920,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u39 Z1965 39),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z385,Z4010,Z385,Z385⟩,Z1227,(R u34 Z2137 34),(R (R u62 (R Z3203 u30 30) 62) u64 64)⟩,⟨⟨Z558,Z4144,Z558,Z558⟩,Z1394,Z2344,Z3589⟩,⟨Z724,Z1746,(R (R Z2641 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3941,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1032,Z2025,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4048,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1264,(R (R Z2218 u108 108) u111 111),Z3372⟩,⟨⟨Z619,Z4165,Z619,Z619⟩,Z1428,(R u63 Z2385 63),Z3635⟩,⟨Z810,(R u34 Z1801 34),Z2678,Z3832⟩⟩,⟨⟨⟨Z288,Z3962,Z288,Z288⟩,(R u18 Z1089 18),Z2065,(R u62 Z2971 62)⟩,⟨⟨(R Z507 u66 66),Z4091,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1303 18),Z2242,Z3465⟩,⟨Z645,(R u95 Z1484 95),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3706⟩,⟨(R u18 Z891 18),(R u39 Z1867 39),Z2719,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3904,(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,(R u98 Z1936 98),Z2776⟩,⟨⟨Z331,Z3996,Z331,Z331⟩,Z1182,(R Z2112 u97 97),Z3112⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3553⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3764⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3926,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z998 82),(R (R u39 Z1979 39) u55 55),Z2904⟩,⟨⟨Z402,Z4014,Z402,Z402⟩,(R (R Z1233 u87 87) u96 96),(R u98 Z2160 98),Z3319⟩,⟨⟨Z574,Z4148,Z574,Z574⟩,(R u32 Z1400 32),Z2356,Z3595⟩,⟨(R (R Z749 u16 16) u31 31),(R u39 Z1764 39),(R (R Z2645 u119 119) u123 123),Z3805⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3947,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1043,Z2029,Z2947⟩,⟨⟨(R u65 Z447 65),Z4056,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1271,Z2224,Z3424⟩,⟨Z626,Z1440,(R u63 (R u39 Z2396 39) 63),Z3661⟩,⟨Z818,(R u34 Z1813 34),Z2682,Z3839⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3970,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1108 82),Z2077,Z2989⟩,⟨⟨Z513,Z4099,Z513,Z513⟩,(R u82 Z1322 82),Z2276,Z3491⟩,⟨Z651,Z1532,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3724⟩,⟨(R u82 Z903 82),Z1887,(R (R Z2726 u55 55) u61 61),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3911,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z964 u87 87),(R u98 Z1943 98),Z2795⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4000,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,(R u32 (R u23 Z1191 23) 32),Z2117,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z545,Z4135,Z545,Z545⟩,(R u95 Z1372 95),(R u62 Z2332 62),Z3564⟩,⟨Z715,(R u34 (R Z1729 u2 2) 34),Z2594,Z3774⟩⟩,⟨⟨⟨Z186,Z3932,Z186,Z186⟩,(R u82 Z1009 82),Z2011,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,Z1242,Z2174,Z3327⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,(R u32 Z1406 32),Z2364,Z3615⟩,⟨(R u95 Z756 95),Z1782,Z2653,Z3813⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3953,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1059,Z2053,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,Z1282,Z2230,Z3449⟩,⟨Z632,(R Z1445 u96 96),(R u63 (R u39 Z2402 39) 63),Z3680⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),Z2693,Z3849⟩⟩,⟨⟨⟨(R u39 Z307 39),Z3974,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1115 82),Z2088,Z3007⟩,⟨⟨Z519,Z4117,Z519,Z519⟩,(R u82 Z1329 82),Z2285,Z3498⟩,⟨Z656,(R (R Z1550 u96 96) u126 126),Z2511,Z3733⟩,⟨(R u82 Z910 82),(R (R Z1900 u97 97) u103 103),Z2745,Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
