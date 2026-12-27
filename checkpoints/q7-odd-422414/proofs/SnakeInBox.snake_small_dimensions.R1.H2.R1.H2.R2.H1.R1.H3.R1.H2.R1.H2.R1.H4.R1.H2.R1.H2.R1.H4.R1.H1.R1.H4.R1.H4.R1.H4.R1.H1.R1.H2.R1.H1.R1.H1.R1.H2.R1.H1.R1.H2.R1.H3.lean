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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136351656640566) (lf 155655) (lf 155655)) (lf 12416524455) (lf 63227757748243) (lf 16712007864)) (node (lf 122887) (lf 63225878454323) (lf 120960977617050) (lf 3506491)) (node (lf 118208171548823) (lf 833265998702641304) (lf 2007269) (lf 3457393)) (node (lf 1302559) (lf 7181393995) (lf 132507057627309) (lf 136349643374616))) (node (node (node (lf 11208302727) (lf 15435874371) (lf 11208302727) (lf 11208302727)) (lf 7181000715) (lf 1744981) (lf 3350935)) (node (lf 792713258540826760) (lf 8929043885775664726162) (lf 123709890978005) (lf 3342667)) (node (lf 828746454143238280) (lf 103916332548268) (lf 66528037642343) (lf 3219847)) (node (lf 1946361873) (lf 7315497035) (lf 132506722107568) (lf 136349911810076))) (node (node (node (lf 1812062219) (lf 15369715802) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 47834326425623) (lf 3178789)) (node (lf 10403111059) (lf 1499191) (lf 6376087583) (lf 3211609)) (node (lf 50031738707979) (lf 1745101) (lf 132506789159081) (lf 86871082516496)) (node (lf 1859747) (lf 5436432399) (lf 134156727894194) (lf 12215148598))) (node (node (node (lf 7453250302387237781643) (lf 16108003440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 401449) (lf 66526426882073) (lf 3506479)) (node (lf 47830836387863) (lf 3825655861) (lf 63229100089443) (lf 3539303)) (node (lf 8043618172539944263826) (lf 126457260597382) (lf 129758144512170) (lf 85772107743256)) (node (lf 56628540153895) (lf 101553901350691461164236816) (lf 136905641074869) (lf 16107044899)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 11879653513) (lf 133605092925651) (lf 25502318700)) (node (lf 79174434898054) (lf 63225878437907) (lf 53332555817045) (lf 3408193)) (node (lf 118208171532435) (lf 172627285393450) (lf 1612345848116297766) (lf 3391859)) (node (lf 17044242358287) (lf 99740291233316286277107722) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 13355835527) (lf 16643981379) (lf 13355835527) (lf 13355835527)) (lf 129205167038635) (lf 7852466261) (lf 3547567)) (node (lf 936845489248256136) (lf 7852171315) (lf 121510733389981) (lf 3490127)) (node (lf 101165338640520) (lf 12483739806) (lf 66528037642313) (lf 3441021)) (node (lf 204817) (lf 14027432139) (lf 64329148555315) (lf 102265185058846))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 12684992653) (lf 12617996332616565440534) (lf 3309861)) (node (lf 14161240211) (lf 1396146674501730326) (lf 1843297) (lf 3490139)) (node (lf 87421711769747) (lf 1630279) (lf 9150666052578913616040) (lf 102264245534736)) (node (lf 1417379) (lf 1504253957957566478) (lf 2007157) (lf 14362632278))) (node (node (node (lf 112710479126669) (lf 16644874360) (lf 112710479126669) (lf 112710479126669)) (lf 7583703085) (lf 103972048137830297449857048) (lf 3309875)) (node (lf 47832446984211) (lf 8120639543) (lf 133606435250403) (lf 3342697)) (node (lf 1286173) (lf 5973352521) (lf 129207784521898) (lf 100065759117336)) (node (lf 56628540137479) (lf 132506252353737) (lf 66528306077785) (lf 16643981347)))) (node (node (node (node (lf 89070240874630) (lf 128655343566906) (lf 89070240874630) (lf 89070240874630)) (lf 15637749897) (lf 133605361377491) (lf 3162371)) (node (lf 1187857) (lf 102816485367955) (lf 6241869909) (lf 3547567)) (node (lf 118209782145159) (lf 12685107379) (lf 128108608413863) (lf 3309941)) (node (lf 87421510402190) (lf 129207314768011) (lf 1657386792527921200) (lf 119857237147676))) (node (node (node (lf 84122371432583) (lf 15369683030) (lf 84122371432583) (lf 84122371432583)) (lf 1053944578930204834) (lf 14295916693) (lf 3277079)) (node (lf 3422740499) (lf 12148170901) (lf 1008927827197329564) (lf 3162451)) (node (lf 50029859676187) (lf 614467) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 1335331) (lf 14832771277) (lf 1666395641519816754) (lf 123155906297886))) (node (node (node (lf 11476770955) (lf 128657893703776) (lf 11476770955) (lf 11476770955)) (lf 3288686631) (lf 14430126230) (lf 3309863)) (node (lf 99516071190675) (lf 12416639143) (lf 12986944728738600517712) (lf 3490145)) (node (lf 120407060603027) (lf 6912925767) (lf 58830516477995) (lf 123154966773776)) (node (lf 1876137) (lf 6510223437) (lf 7852679253) (lf 15033720928))) (node (node (node (lf 1171471) (lf 136354877866086) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 50033349713947) (lf 3424567)) (node (lf 47832446984199) (lf 8120639529) (lf 1876069) (lf 3457387)) (node (lf 121506572181645) (lf 15638012103) (lf 7315742797) (lf 119856968712216)) (node (lf 127005875298439) (lf 1080987069898653896) (lf 1693419988130267224) (lf 117659958689846)))) (node (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (lf 7181017131) (lf 1089990970954121427) (lf 3260675)) (node (lf 114908697059469) (lf 133602945163411) (lf 6510321741) (lf 3293509)) (node (lf 1253401) (lf 12550758555) (lf 1044962122311188646) (lf 3424633)) (node (lf 253977) (lf 128657491845258) (lf 132506990739664) (lf 126454307012636))) (node (node (node (lf 110512261177481) (lf 133055269191766) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 1098999269653364884) (lf 3490079)) (node (lf 5570453523) (lf 16443187381) (lf 6510338135) (lf 3408215)) (node (lf 32437673615371) (lf 11953940565911115726914) (lf 136904835915977) (lf 3506559)) (node (lf 811043) (lf 14832738445) (lf 134706483716275) (lf 128653464518686))) (node (node (node (lf 13624270987) (lf 15436914790) (lf 13624270987) (lf 13624270987)) (lf 166029477330958) (lf 66526426882133) (lf 3359023)) (node (lf 954862087250813074) (lf 100617327796375) (lf 15101296848) (lf 3342691)) (node (lf 102815008776339) (lf 118210990497927) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 1026919682631073954) (lf 7584096337) (lf 112434528969722038816768052) (lf 15435874339))) (node (node (node (lf 2080497675) (lf 136355548954736) (lf 2080497675) (lf 2080497675)) (lf 131953274978448) (lf 12765570287405265141786) (lf 3359035)) (node (lf 100615582834835) (lf 101717107875993) (lf 958565) (lf 3309933)) (node (lf 990895282651873428) (lf 15638012041) (lf 110016382146554406048989228) (lf 126454038577176)) (node (lf 3288670247) (lf 50033618231379) (lf 136905641238713) (lf 126456051843126))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482797626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 102157552558725185994768402) (lf 136905574121656)) (node (lf 253967) (lf 32439284424723) (lf 120960977551514) (lf 3522875)) (node (lf 100615582834823) (lf 1116994424628740264) (lf 1892455) (lf 3482023)) (node (lf 2080595991) (lf 6107521035) (lf 1080994218402152620) (lf 86871887822876))) (node (node (node (lf 13355786375) (lf 15704342595) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 5973385299) (lf 3449251)) (node (lf 936828446616682632) (lf 8929061900174174208146) (lf 123709890977997) (lf 3359055)) (node (lf 84122707067016) (lf 1532087) (lf 62129454243913) (lf 3375485)) (node (lf 237593) (lf 6241787981) (lf 1085497268139327664) (lf 10603487262))) (node (node (node (lf 2885804043) (lf 126458467762266) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 12617996333166656897094) (lf 3195173)) (node (lf 12013723795) (lf 31339772796967) (lf 778327) (lf 3359067)) (node (lf 85231410240267290920763402) (lf 1876173) (lf 136904835670185) (lf 9663963152)) (node (lf 434217) (lf 5033746447) (lf 134156727763122) (lf 12482723875))) (node (node (node (lf 86321394720907) (lf 16241279077) (lf 86321394720907) (lf 86321394720907)) (lf 401425) (lf 66526963769417) (lf 3522863)) (node (lf 47832447000599) (lf 66524279136309) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 8043618172539944263818) (lf 1646665) (lf 1062978719843958954) (lf 86871619387416)) (node (lf 3691307015) (lf 132506252353741) (lf 1103514964915290292) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 12483076154) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 118211795902611) (lf 25502318684)) (node (lf 86871083442314) (lf 92487031301390908245950482) (lf 53332555817037) (lf 3440961)) (node (lf 118209782145171) (lf 172627285393434) (lf 1612345848116068390) (lf 3424627)) (node (lf 10551960965571011592206) (lf 129207314784459) (lf 62129722695729) (lf 102265050841116))) (node (node (node (lf 11208417415) (lf 119861129461846) (lf 11208417415) (lf 11208417415)) (lf 129204227498123) (lf 7852499029) (lf 3383707)) (node (lf 936845489248239752) (lf 7852204085) (lf 123709890928797) (lf 3539279)) (node (lf 101165338624136) (lf 466993) (lf 66528037642281) (lf 3473789)) (node (lf 794649) (lf 14832738507) (lf 64329148424243) (lf 10603749406))) (node (node (node (lf 5033517067) (lf 15033213024) (lf 5033517067) (lf 5033517067)) (lf 15906349229) (lf 118211661586583) (lf 3326245)) (node (lf 14161436819) (lf 1396146124410372118) (lf 6510321753) (lf 3244381)) (node (lf 87421711769739) (lf 5839069255) (lf 1925227) (lf 9664225296)) (node (lf 1482915) (lf 1504253957957533710) (lf 8121131123) (lf 14630469667))) (node (node (node (lf 918828891648401546) (lf 128658296356966) (lf 918828891648401546) (lf 918828891648401546)) (lf 7583703081) (lf 1794139) (lf 3326259)) (node (lf 30238650327047) (lf 66524279136297) (lf 1053968771944571042) (lf 3359083)) (node (lf 6241361947) (lf 7047094345) (lf 1941613) (lf 102264782405656)) (node (lf 88859811120682653817520134) (lf 123709085524113) (lf 66528306077753) (lf 16644333688)))) (node (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 120410953375891) (lf 3187075)) (node (lf 5435957263) (lf 133603213615283) (lf 6241869901) (lf 3178821)) (node (lf 6715326495144419672198) (lf 12685107371) (lf 127558852821190) (lf 3342709)) (node (lf 2080612369) (lf 128657491853515) (lf 1657386792527724592) (lf 123155772080156))) (node (node (node (lf 110511187370119) (lf 126458199326806) (lf 110511187370119) (lf 110511187370119)) (lf 1053936882281627786) (lf 16443482325) (lf 3162395)) (node (lf 5570224147) (lf 16443154611) (lf 1008927827197264028) (lf 3293523)) (node (lf 50031738724379) (lf 680003) (lf 136905372803303) (lf 3408255)) (node (lf 319523) (lf 15906513101) (lf 1666395641519685682) (lf 10604027934))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (lf 2886000655) (lf 14430027926) (lf 3162411)) (node (lf 117108257235091) (lf 12416639127) (lf 15101296848) (lf 3514795)) (node (lf 102814874558603) (lf 5839052807) (lf 1630362445917470794) (lf 9664503824)) (node (lf 1482925) (lf 7583965261) (lf 7852679221) (lf 1876003))) (node (node (node (lf 1140973575) (lf 131957099724906) (lf 1140973575) (lf 1140973575)) (lf 97318323159184) (lf 12765570287955625001034) (lf 3473719)) (node (lf 84022336846697872777953286) (lf 8120639513) (lf 827491) (lf 3506539)) (node (lf 121508719730837) (lf 13490512009) (lf 7315742765) (lf 123155503644696)) (node (lf 819747502366670982) (lf 1008921229187940496) (lf 1693419988130267192) (lf 119858981978166)))) (node (node (node (node (lf 4764917767) (lf 14630469699) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 981902380739747986) (lf 3285391)) (node (lf 97316511015049) (lf 133603213598867) (lf 6510321693) (lf 3342661)) (node (lf 84122774184073) (lf 846779546229620890) (lf 127558852591782) (lf 3449251)) (node (lf 6509813785) (lf 1679437) (lf 132506990739632) (lf 128653330300956))) (node (node (node (lf 900812294115631238) (lf 136353804124246) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 1761367) (lf 3522847)) (node (lf 10403094675) (lf 12685058197) (lf 794719) (lf 3424599)) (node (lf 50029859659787) (lf 1679561) (lf 136904835915945) (lf 3539327)) (node (lf 1368227) (lf 15906480269) (lf 134706483585203) (lf 131951999451166))) (node (node (node (lf 11476885643) (lf 15704342629) (lf 11476885643) (lf 11476885643)) (lf 166029074677774) (lf 53332287348809) (lf 3408175)) (node (lf 954862087519248530) (lf 12282290327) (lf 1843408) (lf 3359079)) (node (lf 120407194820755) (lf 127007083520135) (lf 130307900334283) (lf 131951059927056)) (node (lf 1368103) (lf 6510223377) (lf 136905641320661) (lf 15436374118))) (node (node (node (lf 122891) (lf 136355683172466) (lf 122891) (lf 122891)) (lf 1466419) (lf 121510733439179) (lf 3391803)) (node (lf 118207768879251) (lf 136901614297241) (lf 1876195) (lf 3285391)) (node (lf 990895282651873420) (lf 1044949476249747592) (lf 132507057873101) (lf 128653061865496)) (node (lf 7046832169) (lf 63227757764691) (lf 16712106216) (lf 128655075131446))))) (node (node (node (node (node (lf 1138823) (lf 117660227125306) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 102158438020455122562727954) (lf 7852630109)) (node (lf 87420906365067) (lf 63225878470707) (lf 120410617757850) (lf 3350935)) (node (lf 118207768879239) (lf 1531963) (lf 57731273482279) (lf 3539313)) (node (lf 2080595983) (lf 7181262859) (lf 1067481769849749676) (lf 10469269532))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (lf 90068884532266470469812234) (lf 7852433491) (lf 3482023)) (node (lf 7674638247921714299016) (lf 1482805) (lf 123709890977949) (lf 3408207)) (node (lf 101165338640532) (lf 1532063) (lf 66527500755017) (lf 3391869)) (node (lf 237585) (lf 7315529805) (lf 1990771) (lf 10940039198))) (node (node (node (lf 5033287691) (lf 128657491050586) (lf 5033287691) (lf 5033287691)) (lf 11879686285) (lf 12617996333166656897046) (lf 3227941)) (node (lf 14161207443) (lf 1396146674501828646) (lf 6376054815) (lf 3391835)) (node (lf 85232590831888008332066826) (lf 1876181) (lf 8855486620552901755048) (lf 10939924496)) (node (lf 10773348927599370633250) (lf 6375923727) (lf 1099011914909499570) (lf 12483584058))) (node (node (node (lf 95117487743115) (lf 16242221170) (lf 95117487743115) (lf 95117487743115)) (lf 925745) (lf 66526963769369) (lf 3162419)) (node (lf 30238650327059) (lf 3825655849) (lf 106994141352965631956762658) (lf 3228009)) (node (lf 8043618171440365453450) (lf 5973286983) (lf 129758144315562) (lf 10200834072)) (node (lf 6912663591) (lf 123709085556881) (lf 1117027413064843444) (lf 16241279011)))) (node (node (node (node (lf 1335435) (lf 15369453626) (lf 1335435) (lf 1335435)) (lf 12416524425) (lf 133605361361107) (lf 25502253148)) (node (lf 86871083442310) (lf 92487031319405306755432466) (lf 6510321755) (lf 3473729)) (node (lf 118208171532423) (lf 172627285327898) (lf 1612345298024710182) (lf 3473779)) (node (lf 10671579287) (lf 120410282221707) (lf 62129454063665) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 14832804051) (lf 3162391)) (node (lf 1204243) (lf 12416622771) (lf 123709890863261) (lf 3211601)) (node (lf 1269787) (lf 21475295280) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 794641) (lf 15906480331) (lf 63228563054643) (lf 117658348077086))) (node (node (node (lf 9597722763) (lf 15369764960) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 14430126278) (lf 3162407)) (node (lf 7748434236364146507923) (lf 12416639155) (lf 6510321745) (lf 3318163)) (node (lf 120407194837147) (lf 6912811079) (lf 59930565173291) (lf 117657408552976)) (node (lf 1417385) (lf 1504253957554880526) (lf 66528306159701) (lf 14631067738))) (node (node (node (lf 918828892453707914) (lf 131956831289446) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703057) (lf 51133398278219) (lf 3359031)) (node (lf 47830836371463) (lf 66524279136281) (lf 1089997568963535010) (lf 3391851)) (node (lf 86322065875085) (lf 7047159881) (lf 7584194667) (lf 10201096216)) (node (lf 127005875314855) (lf 132505178546321) (lf 66528305946681) (lf 102266795671606)))) (node (node (node (node (lf 1543626759) (lf 133053390143546) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 133605092909203) (lf 3195139)) (node (lf 5436219409) (lf 133602810945683) (lf 6241869853) (lf 3195205)) (node (lf 7896026202252887867526) (lf 12550824107) (lf 127558852821158) (lf 3252619)) (node (lf 253981) (lf 119860459298954) (lf 1657386792259289136) (lf 10469810204))) (node (node (node (lf 92919001391241) (lf 128657222615126) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 14832803989) (lf 3244315)) (node (lf 3422773267) (lf 12685090997) (lf 995415378645057692) (lf 3342675)) (node (lf 32437673615379) (lf 811075) (lf 132506789404873) (lf 3441023)) (node (lf 352291) (lf 14027432077) (lf 1666395090623021106) (lf 15369224222))) (node (node (node (lf 10403045515) (lf 133055940280416) (lf 10403045515) (lf 10403045515)) (lf 166029477363750) (lf 118211594469526) (lf 3309867)) (node (lf 99516339658901) (lf 12282388647) (lf 15101296848) (lf 3162467)) (node (lf 120407060603019) (lf 6912794631) (lf 1630362445917470762) (lf 15369109520)) (node (lf 1876141) (lf 6510223433) (lf 8121131093) (lf 1335397))) (node (node (node (lf 2080514063) (lf 136355146301546) (lf 2080514063) (lf 2080514063)) (lf 131953275011240) (lf 12765570287955625000986) (lf 3506487)) (node (lf 84023517438318590189256710) (lf 101717107974297) (lf 860261) (lf 3539307)) (node (lf 846763051944411276) (lf 15638077641) (lf 7584194637) (lf 10201374744)) (node (lf 1035920284480454790) (lf 1080978823225868432) (lf 1693419988130136120) (lf 123157516910646)))) (node (node (node (node (lf 9597689991) (lf 15033172035) (lf 9597689991) (lf 9597689991)) (lf 3959775243) (lf 1089988771796639890) (lf 3293443)) (node (lf 114908697059465) (lf 6863008549520194945170) (lf 6241820701) (lf 3244363)) (node (lf 101715094462613) (lf 103916399665309) (lf 127008761233574) (lf 3539321)) (node (lf 253969) (lf 5436448843) (lf 1085497268139327664) (lf 131951865233436))) (node (node (node (lf 900812294652502150) (lf 123159932829786) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 48934106587207) (lf 3244321)) (node (lf 12013707411) (lf 16443220149) (lf 6376087639) (lf 3490135)) (node (lf 50031738740763) (lf 1745097) (lf 136905372803273) (lf 83572547584016)) (node (lf 1400995) (lf 8707854109071898132620) (lf 133605898215603) (lf 133051511095326))) (node (node (node (lf 13624369291) (lf 15705350250) (lf 13624369291) (lf 13624369291)) (lf 1450033) (lf 66526963769431) (lf 3440943)) (node (lf 1237015) (lf 828762948696850582) (lf 15101296848) (lf 3424615)) (node (lf 102815008776331) (lf 127008023044231) (lf 130307900137643) (lf 133050571571216)) (node (lf 3691323431) (lf 7583965201) (lf 136905641320629) (lf 15704342563))) (node (node (lf 2080497671) (lf 32439284441139) (lf 120960977617098) (lf 3440955)) (node (lf 87421443301511) (lf 136901614280857) (lf 1908965) (lf 3375473)) (node (lf 8117414155484147122316) (lf 1663051) (lf 132507057873069) (lf 131951596797976)) (node (lf 7046897705) (lf 63228026216531) (lf 136905574121656) (lf 131953610063926))))) (node (node (node (node (node (lf 1204359) (lf 119859250413626) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 120410953392339) (lf 208914994790492)) (node (lf 87420906365063) (lf 63225610002451) (lf 1810525) (lf 3375425)) (node (lf 118209782161559) (lf 32439015923739) (lf 1612345848116297798) (lf 3359091)) (node (lf 2080563215) (lf 58829979607051) (lf 1080994217999302828) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 16241279043) (lf 11208351879) (lf 11208351879)) (lf 102815948431499) (lf 6241853525) (lf 3514795)) (node (lf 936845489248256140) (lf 3825639475) (lf 121510733455517) (lf 3457359)) (node (lf 828746454143238280) (lf 1499295) (lf 66527500754985) (lf 3416479)) (node (lf 794653) (lf 7315628109) (lf 64329148555347) (lf 100066161770526))) (node (node (node (lf 2885902347) (lf 131956025983066) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 12617996333166656798742) (lf 3260709)) (node (lf 12013756563) (lf 1396146674501828630) (lf 778271) (lf 3473755)) (node (lf 85232590957988797898440714) (lf 125358554317000) (lf 9150634525732254580904) (lf 100065222246416)) (node (lf 1384611) (lf 1504253957957566534) (lf 133605831098546) (lf 14362001443))) (node (node (node (lf 95118293082253) (lf 16643981413) (lf 95118293082253) (lf 95118293082253)) (lf 7583703057) (lf 103972048106303450790821912) (lf 3277107)) (node (lf 47830836371475) (lf 3825655833) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 8043618172539877081226) (lf 7047028807) (lf 1062978719843958954) (lf 10939990040)) (node (lf 6912532487) (lf 132505178579089) (lf 2039929) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (lf 15637881001) (lf 120410819158163) (lf 3129438)) (node (lf 86871016292486) (lf 133602945179827) (lf 53332555816989) (lf 3522881)) (node (lf 118209782210711) (lf 1414162721943142426) (lf 128108608643271) (lf 3539315)) (node (lf 10671546511) (lf 129206375243915) (lf 1657386792527921232) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 14362124374) (lf 13356032135) (lf 13356032135)) (lf 837764100167843978) (lf 16443416787) (lf 3211543)) (node (lf 1812127763) (lf 12685058227) (lf 1008927827197329612) (lf 3342673)) (node (lf 32437673631771) (lf 581699) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 10625756948515482959888) (lf 13758980237) (lf 1666395641519816786) (lf 119857371365406))) (node (node (node (lf 10403029131) (lf 126458870415456) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 118211594469526) (lf 3211559)) (node (lf 86321931657363) (lf 101717107957927) (lf 6510288977) (lf 3375457)) (node (lf 102814874558611) (lf 56630687899719) (lf 59930564976683) (lf 119856431841296)) (node (lf 1482921) (lf 1712209) (lf 66528306159669) (lf 15033172003))) (node (node (node (lf 918828892453732493) (lf 133056342933606) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030833297) (lf 51133398278171) (lf 3408183)) (node (lf 47832447049751) (lf 8120639541) (lf 1089999767986790562) (lf 3441003)) (node (lf 121506572230805) (lf 14027399367) (lf 62129722712109) (lf 117657945423896)) (node (lf 127004935774343) (lf 132506252353681) (lf 66527500640313) (lf 12214362166)))) (node (node (node (node (lf 2617368583) (lf 136351925076026) (lf 2617368583) (lf 2617368583)) (lf 3959791659) (lf 133605361344659) (lf 3227907)) (node (lf 79724190736521) (lf 133603213631667) (lf 6510321749) (lf 3227973)) (node (lf 7896026205551422750854) (lf 12550824091) (lf 1044962122311188646) (lf 3375481)) (node (lf 6509813789) (lf 128656552321162) (lf 132507057856721) (lf 15369207836))) (node (node (node (lf 110511187435657) (lf 131955757547606) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 16443416725) (lf 3277083)) (node (lf 5570256915) (lf 12416622741) (lf 6510338139) (lf 3359063)) (node (lf 50029859659795) (lf 630857) (lf 132506789404841) (lf 3473791)) (node (lf 417827) (lf 15906611405) (lf 134706483716307) (lf 126454441230366))) (node (node (node (lf 11476787339) (lf 136354475212896) (lf 11476787339) (lf 11476787339)) (lf 166029477363726) (lf 53332287348821) (lf 3326251)) (node (lf 117108525703317) (lf 12282388631) (lf 1843420) (lf 3309923)) (node (lf 120409073885339) (lf 127008023060679) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 1876149) (lf 7583965257) (lf 8121131061) (lf 1876131))) (node (node (node (lf 139279) (lf 133057014022256) (lf 139279) (lf 139279)) (lf 131953275011216) (lf 12765570287955624935450) (lf 3522871)) (node (lf 87421443301523) (lf 136901614297269) (lf 893029) (lf 3244397)) (node (lf 990878240020267148) (lf 14027399305) (lf 7584194605) (lf 15369175064)) (node (lf 1384489) (lf 1728595) (lf 1693419987324829752) (lf 15369420854)))) (node (node (node (node (lf 10134560903) (lf 1876035) (lf 10134560903) (lf 10134560903)) (lf 7181131819) (lf 1089990970819895442) (lf 3326211)) (node (lf 114908697043081) (lf 8929061901273753084066) (lf 105180088500219139439820828) (lf 3293515)) (node (lf 101715094462601) (lf 103916399599773) (lf 1908841) (lf 3187075)) (node (lf 794655) (lf 6241755211) (lf 132506990543024) (lf 133051376877596))) (node (node (node (lf 1138699) (lf 14630559834) (lf 1138699) (lf 1138699)) (lf 11611234445) (lf 48934106587159) (lf 3293473)) (node (lf 14161191059) (lf 16443154581) (lf 778331) (lf 3178841)) (node (lf 50031738707987) (lf 1876169) (lf 136905372803241) (lf 85771570872336)) (node (lf 1466531) (lf 5436432455) (lf 134156727894226) (lf 136350046027806))) (node (node (node (lf 13624500363) (lf 16107044965) (lf 13624500363) (lf 13624500363)) (lf 401453) (lf 66526426882121) (lf 3457327)) (node (lf 30238650343447) (lf 1515577) (lf 1859683) (lf 3457383)) (node (lf 120407194820747) (lf 117661167575174) (lf 129758144512202) (lf 136349106503696)) (node (lf 6912548903) (lf 62128917192777) (lf 134706483601589) (lf 15704809578))) (node (node (lf 2080497671) (lf 63225610018867) (lf 990912328639266970) (lf 3473723)) (node (lf 100615985504407) (lf 136901614182553) (lf 1941733) (lf 3408241)) (node (lf 990895282651824268) (lf 6107537483) (lf 130307900154029) (lf 133051108442136)) (node (lf 11879653543) (lf 50033618214931) (lf 16712106168) (lf 133053121708086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf1a43ec4110899 0x141a43fc3d90976 0x1422440c32f066a 0x1b6a441c1b30372) (w 0x1c6c32e46db8e62 0x143412a86dd110b 0x221e438880103ca 0x2226427852110ad)) (q (w 0x1a3a445c7310d0d 0x1c6c38c468f8c52 0x223609e88088e33 0x1962447c4e90a25) (w 0x14842f848918e62 0x210c09e880e9127 0x18ac397860e912b 0x2266398872e912f))) (q (q (w 0x19e244dc60f0d9e 0x189436f46798e62 0x221a44fc50d113b 0x1c5a443c87904ca) (w 0x228630788999132 0x152232cc88b0cb1 0x1cc437e488b840a 0x22961de83469147)) (q (w 0x95231dc6290c75 0x16dc2af48a783ca 0x22ae44886fc9153 0x22b6423848f0f39) (w 0x114a457c7390c1d 0x87c12b48b1820a 0x1d4245ac7a91167 0x4245bc19f033a)))) (q (q (q (w 0x199245cc1bf0536 0xa2c32086658e3e 0xba416248bb838a 0x22fe15c85e4917b) (w 0x95432cc6590659 0x114a461c2651183 0xdbc1b048c586de 0x2326156829c918f)) (q (w 0xce436587150d2d 0x18ac391449f893e 0x1b4636986d08d97 0x1cdc353c7030d4d) (w 0x23361f484da9197 0x1984354c6d30d51 0x233e31186708cc3 0x234639287270d11))) (q (q (w 0x1a02469c7310d85 0x1c9c33d46818c4e 0x1a0634086c88cf7 0x1c8a3e6c7cd0021) (w 0x1f4400848d591a6 0x1f163e280108fa3 0x1a6a46bc1490296 0x236632583390c42)) (q (w 0x20aa39ac7350c1d 0x197a46dc4bf0986 0x1a3412c88dd8c4a 0x12ec261882c91bf) (w 0x58c005816091c3 0x131c26187ac82c3 0xd1c3eb801082c7 0x238e398866c8faf))))) (q (q (q (q (w 0x19d2472c27b0615 0x1c6c35d46758c4e 0x1ade39886b68d77 0x1f0400848e78e2e) (w 0x197c38187368f83 0x23a612c865f8c1e 0x20ea331c6290cc5 0x2002475c7f105d2)) (q (w 0x23b63fa87f108ba 0x18e2477c7270e49 0xba442b46278c4e 0x186c33346398fea) (w 0x76230dc647051a 0xce2323c8310f92 0x188432546678d26 0x3142404621838a))) (q (q (w 0x13ec28085c08c97 0x23c619287ec8f93 0x1582479c41308a1 0x1cc435148f589d2) (w 0x1b1639386c491ef 0x23e641b85331065 0x36a442c8850ce1 0x23ee15d843502e6)) (q (w 0x23f643783fd1085 0x1efa47fc5210a15 0x13843dc4901898e 0x16fa482c7bd1207) (w 0x1662483c4fb0a02 0x102c22849098b02 0x7d60dd81f49217 0x24360ff82050b41)))) (q (q (q (w 0x167c2cd83750a8d 0x1ce63698738921f 0x244627e85010bf9 0x13ba489c6250e01) (w 0x20f248ac05d0aca 0xdea48bc793092a 0x92c2b249198a6a 0x1cc4375491b847a)) (q (w 0x247610f830c8dd7 0x1ec248fc3f70909 0x22ac2c84921898e 0x249638d870a9247) (w 0x282493c4bf1079 0x1c1a494c05100ae 0xecc2c2492b8e62 0x74410785a10b36))) (q (q (w 0x7340e98302925b 0x24c61038272925f 0x24ce3f981e51085 0x1c8a49ac8d10c15) (w 0x1c9c33749378dd6 0x1b2c38349398e12 0x83c1bd46cb8c16 0x24ee27f85848e0f)) (q (w 0x184249ec88504b5 0xc320893f8e3e 0x8641108941838a 0x17362e685f49287) (w 0x1efa4a2c4bb10a1 0x1c9c38449478b96 0x248625d89208e13 0xa4a4c21f04b5)))))) (q (q (q (q (q (w 0x1bfa308c6130c22 0x1724304461391de 0x25362e585b29297 0x196a4a7c15b0fa1) (w 0xba43c049518e4e 0x87c40b495385ce 0x255e25d885492ab 0x249a4acc4bb0fe9)) (q (w 0x18a434149278976 0x1a0e2b5860c8c53 0x13b24adc1e50a19 0x15a2276c1c109f6) (w 0x15a24aec05b00ba 0x1a8a4afc05700b2 0x189434646a39146 0xa142da48a38e02))) (q (q (w 0x258e491825692c3 0x1bc24b2c51f06f5 0x19fe33f86f18e06 0x155a4b3c2850615) (w 0x19fc1864969843e 0x1c9c376467f8aae 0x25b625d87d092d7 0x1bbe385871b0ddd)) (q (w 0x95a385c6290611 0x76c28b48ab9156 0x1bb64a886ec8a2f 0x1ac24a8c4bb109d) (w 0x98c3ad46b18e3e 0x15b4306496f84ca 0x25ce208848492e3 0x1b724bac56d0b25)))) (q (q (q (w 0x248c12c46dd8e36 0x248e25183468e37 0x16424bbc3ab0901 0x153612a85090a9a) (w 0x16642cf820b0a8d 0xb24442825492f3 0x25ee2168346910b 0x17ec30082b90bc5)) (q (w 0x248e250892292fb 0x9de13c81cd04ed 0x9e614286cb0b65 0x1532365c51f0c01) (w 0x189437e865d0dbe 0x19c4339862b0c46 0xbb429082c90cda 0x83c2a2454d83ca))) (q (q (w 0x1532311c5fb0bfe 0xe44242454d84ce 0x19b637885568c4b 0x2102338c7670021) (w 0x1c8c3064673897e 0x1a4a315c62b0dbf 0x1a4e19c8003127e 0x1d9e13e82831281)) (q (w 0x212249fc2bd0bc9 0x10b426b497f897e 0x71c008498188a2 0x260e1f48346838f) (w 0x26162fd850112f9 0x1dc24c3c4bf0fe5 0xec426b4989897e 0x23640e2498b89b6))))) (q (q (q (q (w 0x13ae27d84ea91b3 0xe60e88039068d 0x12c625883410965 0x16fa259c41108a1) (w 0x1034240898d8866 0x26462528480931f 0x264e2fd820f0bfd 0x29230dc61b0389)) (q (w 0x12124cac3b10772 0x22642fa497792ee 0x265e2e588998c1e 0x11cc4ccc6c50e65) (w 0x12dc246899b8c1e 0xdfc1c18692933b 0xdd41b7851a933f 0x268e27485be9343))) (q (q (w 0x120423e805d072d 0x16161db8584934b 0x1b0e239862b0d85 0x154a4d3c44b0871) (w 0xdcc01e49a98ada 0x14cc2d049ab8046 0xffc1fc8692935b 0x1cde39b860e935f)) (q (w 0x147c2d047038e06 0xf8c4c149b184ba 0x166412385849307 0x123423b49b38b42) (w 0x26de2e5860a936b 0x1af24dcc3d90b25 0xf642c746758cea 0x26f629b85149377)))) (q (q (q (w 0x1af24dfc1ff03e9 0x111c39cc60f0e72 0x270e399860e9383 0x183c39287270e65) (w 0xce2393c6070e4b 0x1c8c304469b8d36 0x7bc4de47318e62 0x18320f7c1d90b0e)) (q (w 0x165c2fd473391a2 0x1af636986bc91a3 0x1cba4dec0ef1381 0x22e2315c60f0c56) (w 0x1cc439749c1845a 0x1cc62e4872f8c1e 0xc3c4e2c6290e75 0xd84226430f8c1e))) (q (q (w 0x19de3488676938f 0x1a4630782c70e76 0x2726226802d08a1 0x163a4e5c2fb0bfd) (w 0x27361ec887f0d46 0x11324e3c9c9138d 0x228444949cf8692 0xecc1db84d293a3)) (q (w 0x1c06381870093a7 0xd4422147038b1e 0xd4439c844293ab 0x2766290850693af) (w 0x14ec28a82010c01 0x14ec0f6851493b7 0x177414785c093bb 0x1a5e34b833893bf))))))) (q (q (q (q (q (q (w 0x226e1ec889b09a1 0x278628a802f06bd 0x222c28e49e38a26 0x14cc2fd488b8a26) (w 0x8541be856493cb 0x27a601880a293cf 0x27ae1c584a308f9 0x11da4f6c5c90c15)) (q (w 0x1a6419c49ef827a 0x27c626f85be8d33 0x16fc2e382b30bc9 0x228645085f693e7) (w 0x183a364c6d30d91 0x147c28346d3938a 0x27d607782c6938b 0xc2a21cc0d70871))) (q (q (w 0x17c1ca46d38da6 0x11d24fbc5610abe 0xf1a4ccc60f1332 0xd4443f49f986a2) (w 0x27f61d484d293f7 0x183a4ffc5330b31 0x70427548cb9196 0xa8e0df82a289d7)) (q (w 0x178a0f9c1bb03e5 0x70427745e38a02 0xa860df82a089df 0x8c2117c1bd045d) (w 0x6f41194231837a 0xa7e0df829e8467 0x22fa14ec1bf0539 0x14042f248bf8a02)))) (q (q (q (w 0x151627e85448bcb 0x161a2a4c4fd0a91 0x13fc2c1458789fe 0x151e27e85468b07) (w 0x24fa464c1bf1191 0x13d4296493f8866 0xe2619883888a5b 0x14ba112c1b50449)) (q (w 0x13d4298452f89ea 0x176627c85d88a63 0xa2a146c1b70519 0x13dc2bc428b836e) (w 0x101619984048af3 0x7aa201c3330805 0x6e427241eb8366 0x138e0dc84e289cb))) (q (q (w 0x242a273c1b909cd 0x12dc4da4a0181f6 0x22ee0db88ba936b 0x250a48ac1c11229) (w 0xcc44cf4943836a 0x26be19989ae933f 0xa0f7c00903dd 0x187c001461d8c3a)) (q (w 0x185630a80028c3f 0xa30bc6170005 0x19040e240038c32 0x190632181c48c33) (w 0x712321c6450389 0x1a5419c41c58c92 0x183e39d860e8673 0x18b2322c71f0da9))))) (q (q (q (q (w 0x1c7c319462d8e3e 0x192638f864c8c67 0x1852326c71f0ca5 0x1c8432046158e42) (w 0xce639083388c83 0x185a329c7150dc9 0x1c5432146178e2a 0x1a5638a86968c87)) (q (w 0x18fa001c6fb0005 0x1b3434f463f8d9a 0x1a7e36686b28d2f 0x1a6230ec6cd0c39) (w 0x1a1432b46998d9a 0x19ae342866a8caf 0x4230fc6850c3d 0x72c00841bb8376))) (q (q (w 0x7060e080108397 0x420d8c1b10021 0x6fc00841bd837a 0x7260e48010837f) (w 0x42342c7d50021 0x1f6c00846b38f4a 0x1b563f380108d9b 0x42372c7e30021)) (q (w 0x1fac00846fb8f0e 0x1c7e3ef80108e2b 0x762008c7450021 0x340ec40098012) (w 0x3e00781d8801b 0x138a0ecc33509c9 0xcd427344e3866a 0x76627981d889cb)))) (q (q (q (w 0x1392271c4f309c5 0x13ec27744e589e6 0x13be280893e89cf 0x26f2390c05b1229) (w 0x13fc0f7473b898a 0x117c22c869883df 0x11240c483cc8e8b 0x1b1435d86a708f2)) (q (w 0x6264e187350e6e 0x1e1e4e1867b0619 0x27e23d2c1f10539 0x15b42c747d58702) (w 0x1f7e36286a48fb7 0x7d23f1c1330615 0x240df47e78042 0xe0423c47eb801a))) (q (q (w 0x24fe1c0899a922b 0x266e20d80cb0b81 0x23624dec3b70b3d 0x1a1a4fcc5250a4e) (w 0x18743344a03912e 0x17d44738444940b 0x2636216898c940f 0x28262e0842f0b8d)) (q (w 0x16642d082471275 0x183446a84769417 0x279246ac4950266 0xd2c3494a0d8bb6) (w 0xfdc4f84a0f86a6 0x284626f85c693e3 0x9ec509c3f70b85 0x285e0ed851a942b)))))) (q (q (q (q (q (w 0x164a50cc3490a3e 0xfdc5084a1b87ba 0x86c46c4a1184f6 0x18ae2b6862a943b) (w 0x25d250fc5331365 0x2692510c8970dfa 0x15ac4fb4a23881a 0x1cc1aa83ca944b)) (q (w 0x289e392860a80e7 0x1b0a503c0e3140d 0x167a514c56d0702 0x28ae12e860d0ad6) (w 0x161a516c56b0abd 0x28c62b48a2f8482 0x267a503c2ed140d 0x28d61a98a338696))) (q (q (w 0x28de26f85c90b5d 0x1be251cc6990dcd 0x14b237cc5790d32 0x2362371c6410dc6) (w 0x1f8a46cc5770aea 0x17242ff47e38c52 0x5ec05d80d89477 0xfdc2264a3d82fe)) (q (w 0x29062398a3f8692 0x290e47b88d310fe 0x1142520ca41078d 0xfdc2394a458202) (w 0x29262e58a26948f 0x107a525c56d0c0d 0x2936229844d018a 0x1bdc2bc4a4f86ae)))) (q (q (q (w 0x1bde29a85128af3 0xcf45274a5186ae 0x294e1fb8474949f 0x114a52ac3570a25) (w 0xd5c2294a57820e 0x296e19d89f694b3 0x1662528c4e914a1 0x166a52ec37106de)) (q (w 0x114a52fc59f06ea 0x13a44f94a618202 0x111c00a83cc94c7 0x13a42af4a6586a6) (w 0x29a61ab851a94cf 0xf1a535c5cb0c11 0x187a536c3a3073e 0xf2c1e38045002a))) (q (q (w 0x111c059840494df 0x29bc35a4a718886 0x110c22380b3080a 0x5541c8848294df) (w 0x16bc05c840294e7 0xe2c2af4a758b62 0x1141c44a778af6 0x28a022c3cb078e)) (q (w 0xe7c2a94a79875e 0x1884374439f874e 0x29ee1ab844c8dd3 0x292a53ec23d045d) (w 0x5544b94a4b8b96 0x84e01a821294ff 0x2a06241805b0ad1 0x2a0e28e83710a29))))) (q (q (q (q (w 0x27da542c2bd0bc9 0x2a1e2748a670756 0x114a544c35d08a5 0xd641a34a8b86b2) (w 0x2a3e13d82c6951b 0x1072548c0cf0199 0x134a549c4830192 0xbc41964a959306)) (q (w 0x175446c8a9784d6 0x2a66306860b0bae 0x183c4e1868f11de 0x291e1be8a469537) (w 0x2a761ca800b0835 0x168a54fc48709ad 0x3b44cf4aa18ad6 0xf4c2ba858e9547))) (q (q (w 0xcf41b78a4c954b 0x2a8628f8aa0954f 0x2aa619d85351415 0x1652555c37d0905) (w 0xc22556c3dd04da 0x129c1a34aaf842a 0xedc5174ab18952 0x2a22517c55f0ad2)) (q (w 0x4342294ab3821a 0x2ade51c852e956b 0x1454289802f03e5 0x2ae255dc9db1573) (w 0x14544ed860105a2 0x2af616f85fc85a3 0x2afe2bd83e70b31 0x2b0620080e70891)))) (q (q (q (w 0x8ba561c53d068d 0x157c2b4857f00b6 0x295629c8a54958b 0x1342563c1111511) (w 0x25f2564c49708ae 0x14cc4f28acb8866 0xcf429e897c959b 0x2b4651b85fa959f)) (q (w 0x1202549ca9308f9 0x14cc1684ad382a2 0xcf41ba897c95ab 0x1cd449285ae95af) (w 0x2b6e1fb8a4495b3 0x17fa516c37d1459 0xaf42f14add85ee 0x2b8601a812895bf))) (q (q (w 0x8ec1394ae385fe 0x15140e785e295cb 0xdf42b34ae78c46 0x1ce41fe89d48acf) (w 0x2b762ee8adc8e73 0xb42574c4170b8d 0xec41a34aeb89d2 0x1f6e1ec87da95db)) (q (w 0x2bbe2ee82930b85 0x16fa578c0670141 0x1724513499b9336 0x2bd62748a5495e7) (w 0x2bde27286450c31 0x17ea57cc241045d 0x2ac42414afb86ea 0x34e06980cc95fb)))))))) (q (q (q (q (q (q (q (w 0x2bfe134826b0c41 0x78629381e10a11 0x1c4634c87110bb1 0x2c0620a810b08a1) (w 0x1024581c5db0b7d 0x2c1e1d68598960b 0x2baa584c41508a1 0x81c2d04aeb8a66)) (q (w 0x2c36157829c9617 0x170a583cb071415 0xeac4bd4b0f8b92 0x2c4e13d85b49623) (w 0x1802569c41715a5 0x7ca58ac53b05fe 0xff42224b1783fe 0x2c6e0a481909633))) (q (q (w 0xc3258ec3fd0885 0x10cc1a34b1f8d02 0x2c8e33b82c89643 0x1652592c2890c21) (w 0x175446c4b2787b2 0xebc0354b298bae 0x2cb609984749657 0x17ca445c4e91115)) (q (w 0x74c2c34b2f8c72 0x3140dd4b318bca 0x5243e04b338056 0x2cde2b687fa966b) (w 0x1da259cc2f31001 0x200447684650202 0x13a42b444658992 0x280e501832c9677)))) (q (q (q (w 0x236259ec38108ed 0x2cd259fc5290a56 0x98430c4b358296 0x4ec30e4b4184be) (w 0x12ac1a34b43826e 0x9840e24b45895a 0x343e04b4784be 0x2c5a5a4c7f7001e)) (q (w 0x245a44b17804e 0x2d2e1c085589693 0x2d362b083ad0729 0x26aa5a4c7f71691) (w 0x26ae05180a70412 0x2d3e0bd80bb02fd 0x28c653384e91461 0x2d4614985dd0b81))) (q (q (w 0x26a2303c5e90c0d 0x4cc48e49f193e2 0x2d4e0ed8258923b 0x16c2565cacb0bf5) (w 0x2b9c4be4b55850a 0x16bc49c82c895cf 0x18042e482df1273 0x2ccc2294b578bf6)) (q (w 0x9442aa4b59889a 0x227437885910a12 0x87c4554b5b9226 0xea41f948ab92ea) (w 0x9e62e5827896bb 0x6fa5afc10d0fa1 0x10b457641bf8186 0xa72576c4850906))))) (q (q (q (q (w 0x171c2df8b618566 0x2d962b9860896c7 0x171a5b3c4110b8d 0x2da620885bf0566) (w 0x10445b4829d0b8d 0x57c0ad896c96d3 0x1f325b5c9271242 0x7ca5b6c10d0212)) (q (w 0x2dbe289851d040a 0x4925b8c1ab0ee1 0x57c4a74b73819e 0x2dd626f8558929f) (w 0x21c04288f30fa1 0x2dde490818f11c2 0x255c1fb84df12c1 0x23844b984850ad2))) (q (q (w 0x2dee0d4875096f3 0xa44584b7d96ee 0x2df43b988e116ff 0x25f431c4b81924e) (w 0x2ac4530832d06e2 0x238442681a50f26 0x2e0e1318921064e 0x95c5bc821f1289)) (q (w 0x2e0c34388911256 0x25cc2418485085a 0x2e04044805900ae 0x1d441318b7d0ee6) (w 0x2384493807116ee 0xc94404832712b2 0x2abc5bc4b779242 0x254427088510722)))) (q (q (q (w 0x1c242da84df16de 0xa14163866f0cf6 0xfdc208844b12ae 0x25b406e83251012) (w 0x1dcc173810d0212 0xc9c4ac88e10202 0x19ec18449519242 0x255c14282c70cde)) (q (w 0x251410f832712b2 0x19be49083251012 0x9f430e8b470659 0xb2416381e30506) (w 0x156437a868f0cee 0x87c3378b6909be 0x12141be8391128a 0x25b4173803f12a2))) (q (q (w 0x43408081090ee6 0x249c5bb819101ba 0x23843e7884b103a 0xc94404832712b2) (w 0x1144470466f9242 0x213c1ae851c928b 0x18e24a8c1db03ca 0x254416282df0bfe)) (q (w 0x16d42d984df0b92 0xc2c33e88cf124a 0xfdc2088957050a 0x4b45b5818d128a) (w 0xc944ac88090cde 0x23844938921064e 0x19f61db85868cdf 0x23862b48af90abd)))))) (q (q (q (q (q (w 0x19ba2abc6ed0aad 0x424338466f8976 0xd5c1a346ed8ede 0x249e0ed89a09243) (w 0x77e0f381df1281 0x15924a2c4e10b5d 0x16524a8c37d0ad6 0x193430c49578c26)) (q (w 0x256638485b28c9b 0xb124b6c66304a9 0x13cc4a049a1850a 0xdc42294aaf866a) (w 0x1a1c47182c495f3 0x946128830896d7 0x2dde01380290a39 0x456002800b0229))) (q (q (w 0x213a20ec42d0839 0x14cc28a4b7983ca 0x2e0613e830896fb 0x15a25c1c53d0b31) (w 0x258a5c2c561075a 0x20c3a0496384ca 0xf742ca4b8780ee 0x2de65bc87f49713)) (q (w 0x120a5c5c3dd0ea1 0x15825c6c38b0946 0xd7c5b74b8f8afa 0x2e462068395000a) (w 0x2e3c3118347160a 0x23241148569170a 0x264c2ff82ad0fd6 0x16fc06585fb09fa)))) (q (q (q (w 0xd444e64b938b82 0x1eb43dd87b70f62 0x2e5605588b6939b 0x11ec19284d3139a) (w 0x16fc06588c91336 0x27362b5837d0b82 0x2e543d7899d0f61 0xdd41bc832509b6)) (q (w 0xde41ba89cd0822 0x91c5c9833d0a72 0x15a42b0837d049a 0x8a45c7851f07ee) (w 0x17fc15687eb1192 0x32c2fd84fd1326 0xf224e6c5c10b7e 0xd441e64b9387b2))) (q (q (w 0x1c2c3074b9590da 0x3400486d48e17 0x243e24b9790ca 0xf225ccc80d001a) (w 0x3c5cc4b9b8fbe 0x2e761a887b69733 0x1ed4004800d0d65 0x22fa5cfc7b5001e)) (q (w 0x24ea5d0c5c11412 0x166c2d08ba38766 0x2e9e541835e974b 0x14525d4c4e90a39) (w 0xd2428e4bab89d2 0x2ebe216841a975b 0xe5e2428977072d 0x2752019c0330245))))) (q (q (q (q (w 0xd041f949d588ba 0x2ece57c85469763 0x7625dac9830b41 0xf1a5dbc6210db2) (w 0x126c3c84bb98702 0x262c25a449b891a 0xdfc4d74bbb89ae 0x17245094bbd8706)) (q (w 0xcec19e84b49427 0x126e24d8916977f 0x245e22889c90225 0x1ec25b5cb6b0659) (w 0xd1a5e0c1ad09ae 0x2e7a1f2c3e507d6 0x5542414bc38482 0x2f1e1e784da978b))) (q (q (w 0x182c39589130b2a 0xcf45d8472b84ca 0x2f264c684d29763 0x24325e5c5210b21) (w 0x150428a851306de 0x9bc1388b9e921b 0x2f3e01b8122979b 0x2aa619e89831551)) (q (w 0x16d25e8c5330b35 0x25ac2aa4bd3924a 0x1b1459e4bd59386 0xfb41a34bd79386) (w 0x1ae647786b897b3 0xd825edc1570901 0x2f7620f8a4d000e 0x17fa381c56d0e05)))) (q (q (q (w 0x27342e08bdf859a 0x70c1454be18ab6 0x1874328866903d6 0xc241868017016a) (w 0x224433c825504ae 0x70e10f832d0d0e 0x19e412b80410619 0x70c3438be39122)) (q (w 0x2f8a0e1c21f065a 0x87c2aa4be3843e 0x1704274862297cb 0x15c4ca874097cf) (w 0x15943d8822f035a 0xc8c24383ab0e56 0x24a45e087408e57 0x734108820b045e))) (q (q (w 0xc8c53385650a8a 0xf644ab860a932b 0x1ebc26987b1091a 0x9944ca838b0752) (w 0x1caa4abc51f0f76 0x15140e682110416 0xd1c4ab83ab14ce 0x147c5f385c90bb6)) (q (w 0x1eba395c7bb0f6a 0x2c4704995891a 0x2e7c5e0c1ed053a 0x16fc2e385dd1382) (w 0x2f0428a4be789d2 0x9044e08b9f0a6e 0x13a453385691462 0x92c0be87829783))))))) (q (q (q (q (q (q (w 0x15ac2c388d5049a 0x2fa6228835e91ab 0x2fa25f5c05f045d 0x2fac0e68ab906e2) (w 0x1c06582990186 0x58c3854bed89d2 0x1ea45f686b306ba 0xc5413d805f042a)) (q (w 0xd7c003841a97db 0xd7420a86b297df 0xd1c1c58bee97e3 0x27dc20b86b297e7) (w 0x2fc45f9833b06b6 0x17c5f685c71412 0x2fb627487b50aba 0x2a7420b83910d65))) (q (q (w 0x2fd63308258953b 0xd5c1ad8a9d13e5 0x2fb45c287b5067a 0x30c5f44bf789d2) (w 0x2e3c2a44be9800e 0xd740f789e3039a 0x16fc2ef8be90d66 0x28242b08391081a)) (q (w 0x2fb45c28bf7068e 0x16fa5f4c4e90f6a 0x141af84090e62 0x2fa43d78395097e) (w 0x2e142b58bf7068e 0x13a43da8bed0ac2 0x16fc2ef8bc08e63 0x13a41a08a090812)))) (q (q (q (w 0x1e0c0d387b09783 0xaf415f817d13a6 0x152455c828f0b82 0x258a15fc3b7039e) (w 0x82c10880a5170e 0xa740f685150a3e 0xafc2f28b9f0b82 0xd1c2bd83b30f76)) (q (w 0x8b4028835f1782 0x14005895f00b6 0x299c120856b0f6a 0x13a43988569042a) (w 0x2fc45e089f2857f 0x1cc427487b506ba 0x13a45f789f292c7 0x2f240d587b09783))) (q (q (w 0xab415881270ec6 0x90451881ef0b2e 0x28241a0856914ce 0x8c0168bc109d2) (w 0xafc4b189e306be 0xab639884e90f6a 0x10342df85df03dd 0x117c34a42bf8682)) (q (w 0x114221869d08b2 0x163c37e88f70d6e 0xfdc052874107ba 0x1eec2a489f30416) (w 0xe6c53b83bb0766 0x2ddc01182bf068e 0x58c4f1835f0a3e 0x1ecc3d587b50f5a))))) (q (q (q (q (w 0x15ac3df83490a96 0x1cc42b48a670482 0xafe156846b09d2 0xafc4b9805b12c5) (w 0x13a43988569055a 0x2e1c12e80a4855b 0x14432f825b04aa 0x1cc42b4821512be)) (q (w 0xd5c0b1837306de 0x13a41568a8303b6 0xe6e20b89f2857f 0x281c3d3832311c1) (w 0x2fc093876308c2 0x27cc45f83f71666 0x1acc1cd899b0b92 0x2a0c3d68163057e))) (q (q (w 0xcf41ab835b06e6 0x1ed43df8731055a 0x276c5cf42ad89d2 0x299c2b48241057f) (w 0x13a419d835b153a 0xe6e15685dd0bb6 0x2e14533853b1785 0xe6c1a38bf313c6)) (q (w 0x176c27487b517e2 0x2f9a1cdc2ad0bba 0x2e7c29d8515005e 0xab42748a670482) (w 0xbc4e0822e8d2b 0x13a45cf853b0a2a 0xa64359469d855a 0x1ade28a8ab9005e)))) (q (q (q (w 0x21fc3c187e30d55 0x31c05e87b102fa 0x9ec1a486b309a6 0x1c4ab829c8d57) (w 0x8a43d486b70d56 0x1eec34e81cd047a 0xeb41d787af13fe 0xdf41c583a90756)) (q (w 0x1ed41a38b850d2a 0xab42ee85db0b92 0x1ada34ac4e90b8e 0x14e415f84e9039a) (w 0x17741cd85c70d2a 0x27321cdc2ad09d2 0x13a434ac5c1051e 0x32c5ef829c8d3b))) (q (q (w 0x1aae27485bf0b82 0x1a7435582971399 0xab4274839b0b82 0x15845f085688737) (w 0x13a4156839b0456 0x2a0c16786008d3b 0x1a742ed83470a72 0x27745cf822b170a)) (q (w 0xab41cd87b5051e 0x14e455d469d89d2 0xa744e08b85068e 0x13a43da85db0bba) (w 0xab41cd800b000a 0x13a434e89cd0d3a 0xd5c54e469d855a 0x1ed42b48b85068e)))))) (q (q (q (q (q (w 0x28242e3839b000a 0xafa355c4e90d3a 0x17042ee86ab0456 0x13a4156839b0d3a) (w 0x15ec29a8346855b 0x152419d8a30857f 0x28242ee839b857e 0x2dbc5cf828f0b82)) (q (w 0x1402f822b14ce 0x13a428e82050f6a 0x8ba34ec2ad111e 0xa4c11746ab96a2) (w 0x177c1cd42938b82 0x15745cf86ab0526 0x147410287b50482 0x1a74156888f09d2))) (q (q (w 0x1ade191822e8737 0xa343328b4104a9 0x19dc16482c50162 0xba42f9871d0cc6) (w 0x8bc18287b30f46 0x76c447851f0b4a 0x1efc2e482a5042a 0x1aac14986b70f4e)) (q (w 0xab428e869d03a6 0x1cac5b7429389d2 0x179400385390a66 0xe6c21785bb0836) (w 0x13a4156888f0526 0x1aae3d286b28ccb 0x2d64332471d8196 0x179429c83470716)))) (q (q (q (w 0x1ed438e85c11412 0x8a41cd8a670d3a 0x14741028293173e 0xe6e156888f09d2) (w 0x1aac003829916dd 0xe6c2e346658a3a 0xa4c5cf82290cca 0x13a428e82050d3a)) (q (w 0x1c6a149c2ad111e 0x2943a08b8704ce 0x223c28f866512be 0x15ac156851d03b6) (w 0xe6e27482930ac2 0x89417182eb0c99 0x95412c82c50086 0x164438286630cee))) (q (q (w 0x2ddc052874104ce 0xc1414b87a716de 0x17942e0827b0736 0x152419e837506f2) (w 0x152c3d987a30f7e 0x147410281db0a3e 0x1eec2b582ad111e 0x934123823503a6)) (q (w 0xa4c2b08b850b0e 0x176c4e640a589d2 0xab44478539068e 0x1ed42748293170a) (w 0x199402e88d485c7 0x1ebc17182970f52 0x16fc206843111b6 0x176c4c68a09160a))))) (q (q (q (q (w 0x74c0528539068e 0xab444787b50b0e 0x15a41be8b850ac2 0x2e42052c4e90526) (w 0x177c14785bf0812 0x2e3c15f8b9f1412 0x8143da80a50a6a 0x2e14156888f0a3a)) (q (w 0x13a414985610ad2 0xa4e29c8346814b 0x114a14bc05d02cd 0x227c39b42ad85b6) (w 0x262c1a342e389c2 0x135c1ba8b208737 0xa8a332c4db1316 0x32e15985bb0196))) (q (q (w 0xfd234ec3510a15 0x25f4269833d0682 0xdc44e346ab9596 0xd842294705889a) (w 0x30c16b8b608e37 0x282420484510b7e 0x1cae05287bc8e3b 0x1802398c53f1749)) (q (w 0x2ada3d2c44d06e2 0x1f8e27a832f0696 0x227e19183270f51 0x22dc3a081ad0f61) (w 0x22fe029806c916f 0x235644b86fd164d 0x159247bc4a509ad 0x4aa4abc3a90766)))) (q (q (q (w 0x10cc26b496381aa 0xbf44b1497d8bfe 0xad40c681749383 0x281e06a89630246) (w 0x2a7607b80fd0f81 0x2caa55bc43315bd 0x13fc2c24adf80a6 0x2a7607f8a9c8b0b)) (q (w 0x1faa4f7c4c113dd 0x12f458c47eb801e 0x1c8627d8720960b 0x2b223eac4bf0fa9) (w 0xcfc56744b98972 0x13162628ac09593 0xafa557c1b9155d 0x241c4f942bf89fe))) (q (q (w 0x1c4627c871093e7 0x199239cc4bf0e71 0x734398466589fa 0x1f8e1a887e28e63) (w 0x2362532c4c314c9 0x13d459f48d989ee 0x2b3e27b8b289583 0x27e20efc1b303bd)) (q (w 0x131c0c449f989ea 0x22c002808c8313 0x23625e8b1c8117 0x226a25ec4bb1725) (w 0x12fc49f489b8976 0x2c664068b98927f 0x179650485e50b81 0x278258ec3e509a9))))))))) (q (q (q (q (q (q (q (q (w 0x24ea4f0c88f09d2 0x1b642724b218676 0x2ca61d48394964f 0x166a595c4ff13ed) (w 0x151a59fc4fd09fe 0x2a0c2a445479642 0x2fac2af4b218a2a 0x1ba42974b618ac2)) (q (w 0x15845c285868dd3 0x21bc290887a9723 0x3400787149727 0x147238ac8690012) (w 0x172c41c4b99974e 0x2f061bc803c974f 0x7025e1c3fd0b5d 0x13ec004800d001e))) (q (q (w 0x2f8600781ba97bf 0x17ca5f3c42f0bc5 0x10442df4be98a42 0x2a401a8b9e97d7) (w 0x185431780f297db 0x18be4f685fe8c2b 0x184e4b8861312e9 0x1d025f7c3750c01)) (q (w 0x151c5d24bf184ce 0x11d4509860a8a8f 0x225c36487231427 0xd442864bf3915e) (w 0x29be1a88a6e97ef 0x1ef4052c0a50f71 0x2b0422f85f097f3 0xa141634bfb91b2)))) (q (q (q (w 0x2e6448681f297fb 0xf325ffcb6f06be 0x25ca600c8af0d52 0x2512601c05b00be) (w 0x9e43c04c058b92 0x1aac3b4876b07ee 0x1dfc1938325089a 0xdd41f483e510fa)) (q (w 0x131c3b1848706de 0x1ddc25184a1068e 0x19bc4c484c30ede 0x301e26d866e84f3) (w 0x434376427984f2 0x237c19646ed8876 0x34004871e91bf 0x95a604c85d001e))) (q (q (w 0x240de46598cb2 0x4bc3c84c0b801e 0x87c2ab88b2825f 0x2f9437785b08aaf) (w 0x14cc55c46ef89c2 0x19fe10f867e981b 0x20f2298ca390a61 0x4f40974a398702)) (q (w 0x25ee4bd89c8825f 0x303e07780df0edd 0x3400780090fa1 0x4cc09e87829823) (w 0x2ee625f8bb89827 0x1fc248ac4bf1229 0x386607876901c2 0x37e0f280df0ef1))))) (q (q (q (q (w 0x3042607c00d0021 0x3c5cb4c11909a 0x95c33083c8972f 0x25b64b6860e8cc3) (w 0x305640081e510e1 0x21f260bc37110f9 0x143c3824c1986de 0x305c1a3898d10fa)) (q (w 0x25de208848112ee 0x305e1a880830799 0x114260dc0ef0591 0x20c3d84c1d837e) (w 0x308610a8254983f 0x2bc611c2830595 0xeee1dd8586984b 0x6f2613c2ab0389))) (q (q (w 0x44a614c0fb020a 0x2c00282fd05ee 0x5d403484ae9857 0x19ac3894c2d82f2) (w 0xa2e154828b0bb2 0x19962ff86650c01 0x19ae1bb809d0075 0x30be28084fd0bf5)) (q (w 0x9d2399c7330659 0x15b45f24c31840e 0x30d6005829c9867 0x29c051820904e9) (w 0x30e61a883ca986f 0x29a58fcb1f08ed 0x2bda61dc24d048e 0x183411c85cb0bae)))) (q (q (q (w 0x270c47784cb0c16 0x30f624b869895ef 0x2e4261fc0430449 0x30fc12c4c41842a) (w 0x126461e4c3f84aa 0x172c2eb8bb6987b 0x144c1b789e2976f 0x95c00b81ea9887)) (q (w 0x181c2684c4584aa 0x16442f586088c0f 0x311e03181748bd7 0x192630c86491889) (w 0x2d5641c8ba716a9 0x163a5d3c1530381 0x7fc55c4c498746 0x313609c86109897))) (q (q (w 0x15e22fec5330bf9 0x15b45ea45798c86 0x313e1f7859e97ab 0xf92628c57d0c8d) (w 0x136c26b8c538956 0x20b43a6878f18ab 0x20c40cf819d032a 0x171c504841a98af)) (q (w 0x23bc3628a1298b3 0x316e1f284da9427 0x27b2075c0eb0c21 0x123c5964c5d890e) (w 0xbfc29f8600891f 0x31861f784dc98bf 0x18022a1c5430c05 0x87430848f991f2)))))) (q (q (q (q (q (w 0x31961f784da98c7 0x23d44e6856b1295 0x319e62b87ac9297 0x96c286821f09c9) (w 0x18b407a80150036 0x9f41418b410c8a 0x79416282c91342 0x2d5457b89968c5b)) (q (w 0x26744154af79072 0x6441be83f7029a 0x21c07e88e116c6 0x13a45ff8005000e) (w 0x984492854b15ee 0x98c3a68265106e 0x20cc0d3878f0ede 0x1b7441681ab0c5a))) (q (q (w 0x183c33186770e6a 0x1f1c0c0866f1406 0x319c41d88eb105e 0x5123c7c8050fe2) (w 0x15640248af78702 0x2d04322863303b2 0x2e0418682850506 0x1e3c41a821f0e16)) (q (w 0x25ac0d581a70c5a 0x198c33b86290dba 0x183c39a89c31406 0x1fc43e3882f11d6) (w 0x19bc6338181100a 0xcac316478f905a 0xa0c61286d28c5b 0x2502612c60f0cee)))) (q (q (q (w 0xb8410e82170102 0x280c12a825905ca 0x794612860f0cc6 0x20640d5862d184b) (w 0x198c0c087c7105e 0x1cd436e860f0cee 0x994196462d9066 0x31ae28188f898d3)) (q (w 0x31ac1ec86cb0b29 0x225c37e8a0305be 0xbfc17e8c508d97 0x99441b88f917a2) (w 0x6ac3b786cb04ba 0x952365c62d0a06 0x183c3318a030586 0x15ac5f248f98e16))) (q (q (w 0x20dc3228bd103b2 0x23e412e82651682 0x87c3858b81050a 0x18a44b586cb106a) (w 0x1f1c417860f1386 0x20b43c7862d0a06 0x319c3f888050cde 0x1b5c27281e08c5b)) (q (w 0x54308861d0c32 0x954164821d042e 0xa0c44888e30db6 0x237c343828504fa) (w 0x7860f2832d16d6 0x20dc365cc650e99 0x2a523a6c26504c6 0x23845b1847b081a))))) (q (q (q (q (w 0x13a45ff8005000e 0x87430f478f9062 0xc240f180af0db2 0x26845fe896709c6) (w 0x206441c8b55050a 0x1e3c46d482d8f8e 0x24ac41688331406 0xcb434388e30cf2)) (q (w 0x1f1c316874d03c2 0x23ac2a58819105e 0x1e3e40287f11076 0x9ec59081cf0bc9) (w 0x23e612a830903b6 0x7342c8851f1571 0x85447a8b910ad6 0x13a43c7883711f2))) (q (q (w 0x19e44958913105a 0x1a34419889111c6 0x1d3419681e10d0e 0x1f1c41788190a96) (w 0x20ec402862d0fe2 0x98c36541e191d6 0x79446188371182 0x2f92346c835043e)) (q (w 0x186436b857303b2 0xa1414186110c3a 0x1bac5f183091702 0x1a1c0f181dd0cf2) (w 0x1b2e10f832d1182 0x78441a868d0e9a 0x1f1c417881911d6 0x786402862d0fe2)))) (q (q (q (w 0x1b5c27283c50a19 0x1b6c16480150c3a 0x874142828311c6 0x23045b588df0d0e) (w 0xf160f28a03065a 0x1f1c41788191849 0x196c477862e8d1b 0x2fbc1a3462f84aa)) (q (w 0x135c34688db0942 0xf1416f898b09b6 0x152c3e388311032 0x14ec32343c58e9a) (w 0x273428a82350bba 0x20e430e84e9038a 0x78c0ee82850506 0x2e04186804103b6))) (q (q (w 0x206432c88c10612 0x19e43f887c7105e 0x252a323c32d0d0e 0x174c2d8465989d2) (w 0x187436c81c509c6 0x78c0ee80af0c3e 0x259c14289a117fa 0x87410b86591072)) (q (w 0x24ac4778647042a 0x1a1c34488e30cf2 0x1f1c4178819065a 0x174e419854b0fe2) (w 0x174c323c2df0cc9 0xf163f8874d078a 0xb7c26b84870c5d 0x191c36545d39182))))))) (q (q (q (q (q (q (w 0x87c3a685d303ca 0x18b40f083c5106a 0x1fc43e3882f1032 0x77416241e1900a) (w 0x4d462643c585d6 0x39607280ea8ba7 0x8740f181dd0ecd 0x118c26840eb842e)) (q (w 0x18be154860a8c5b 0xb1a32cc21f0e15 0x16c232dc0dd05be 0x1b5c0e284e30b9e) (w 0x1a2637e89ba8b9f 0x1eb2346c21704a9 0x4f450946cb81c2 0xc9c3d6474d891a))) (q (q (w 0x1f1e2748b988f1f 0x1d3609e88e50e99 0x119a3f8c38113dd 0x952233c3390d82) (w 0x1b0645d81df04c2 0x206611d82470ac9 0x167c2d085811585 0x20b61f38bd88b03)) (q (w 0x87c18445818b02 0x20ce03380a69063 0xb72093c037024d 0x20d606e825903b6) (w 0x20ee17d85390c01 0x13844e1896b0ab1 0x230619381629123 0x25a2461c29915d1)))) (q (q (q (w 0x315c3c748df8702 0x260c26d478f83c2 0x258a472c4ab11c7 0x281414648eb85ea) (w 0x252e246884891f3 0x25a618e831f1691 0x51a4ddc3490a35 0x23e20a3c6170c6a)) (q (w 0x182a47cc1b7016a 0x15fc2b249ef891a 0x256e1a8895a8aff 0x16ee2dd85bd1399) (w 0x1d6a501c2290afd 0x289a1edc3db07b2 0x2ce43b44a05891a 0x76c4dd4a1392a6))) (q (q (w 0x3840718762944f 0x8a45c74ac38876 0x2ce60068c0a95d3 0x16525aac2fd0bfd) (w 0x79447447018e02 0x9bc13887ea91d3 0x7941a882e296d7 0x2e5e4328b96971f)) (q (w 0x2f663af82e90e8d 0x26d24dcc2651371 0x12343a749b58702 0x206c49f882297c7) (w 0x2dc3084bff8666 0x1ec1e0847708e6 0x2fd461c4c0b8102 0x9ec3694bf583ca))))) (q (q (q (q (w 0x31361058272984b 0x314627c84f50be1 0x1fca633c5330c01 0x1a4a415c82b01de) (w 0x9bc4194c6b826e 0x240078c0e9067 0x31b615987ea981f 0xa5a637c06902ed)) (q (w 0x5da14bc3bd169e 0x482638c4a701ae 0x255443a4c7381aa 0x2b8617c8ae092ab) (w 0x1c4263ac0d50249 0x53c3e8471186d6 0x24f41654c7782a6 0x31e603180a2927b))) (q (q (w 0x93a5d6c4df1759 0x93e03382290afa 0x1b4a14bc29702f5 0x18d40a14c7b850a) (w 0x6b439f41438c2e 0x137c2864617834e 0x31f607c86b28c6b 0x17fa316c3d50c59)) (q (w 0x1a7263fc2fd0bba 0x11742fb469d83ca 0x10d409145f785d2 0xc7c18e8b9e9903) (w 0x2d2417487149907 0x321606b812a8e2b 0x492643c6130ff5 0x3c3724c8981ae)))) (q (q (q (w 0x1f9a645c00d0012 0x123442247e78406 0xc841248176991b 0x4fc0a0861c991f) (w 0xf441ea89ae9923 0x32561fd86929927 0x111c22180b30c29 0x4ec1c384788c2b)) (q (w 0x325e11d8b38870f 0x2fa440b4c998416 0x2c8264dc80f1026 0x2fc43dd4c9d83e6) (w 0x327e3f58c5897e3 0x21ca650c3f7127d 0x1d6a651c813043e 0x32963a487591156))) (q (q (w 0x329e3d488ab0f75 0x1df2654c4ff16c1 0x6ac3b14cab8356 0x2f7c64f4cad833e) (w 0x21846454c9f801e 0x303e3aa8c0e9917 0x28ba657c0770e9d 0x32c624184850b7a)) (q (w 0x21da659c3b1095d 0x15a265ac879132e 0x245f04cb7845a 0x14844504be1801a) (w 0x32ee1ec87ba9973 0x1c9a380c5210e01 0x25c44234cbd8ada 0x29c1bb803c997f)))))) (q (q (q (q (q (w 0x8445e04cc18142 0x7600e866a9783 0x1bb21ddc24d0775 0x13f44bb466b8202) (w 0x25de1608ac28ddb 0x30e2554c33f1551 0x12dc2474ac38986 0xe1e2608386891f)) (q (w 0x93a260c4c3182d 0x2cfc487424f84de 0x2b5e19f8ad6921f 0x1be2374c4f50dd1) (w 0x6e45db46f989ee 0x15e627b8578976f 0x1d9a075c1b701d5 0x7542c04767836e))) (q (q (w 0x2e3e2618b8e8b03 0x302a600c4bf1801 0x12dc3a64c0b897e 0x12ee25d862c8e9b) (w 0x2cf2127c31f049d 0x13e45db462d897e 0x16061378580967b 0x29ba25bc4b71409)) (q (w 0x90459c4a058986 0x2ede2b6885094df 0x15cc1fd828113f1 0x2f9456c85b10ae2) (w 0x1cdc37885cb09c2 0x1e2a2b8c735124a 0x48260bc807092a 0xf745614c398206)))) (q (q (q (w 0x22ae1ee88aa9987 0x210a662c24b1721 0x2022663c7990266 0x2e4a402c80508ba) (w 0x243a5c9c8a1132e 0x2e4c65a45478a8e 0x2e4e1fa84da921f 0x234c1858a151659)) (q (w 0x23643044a158cf2 0x22ae13388aa965b 0x2fc43a083dd194d 0xf92653cb870f72) (w 0x329c3dd49819302 0x29ee53d8346994f 0x7aa65ac98d13e5 0x190445d864f0002))) (q (q (w 0x117442941eb836e 0x205a320c879106e 0x4bc3d7464f900a 0x6f45c84cc99826) (w 0x332e08588f29723 0x7d2666c3d91585 0x99412a4ccf8406 0x33460d5876a84ab)) (q (w 0x1eea669c4330b85 0x335e0cf8cd5864e 0x1eda66cc19f0f75 0x148446a4cdb864e) (w 0x335c132819f19b6 0x3fe07f8c7c91ab 0x1e3a63ec0cf0241 0x1e0a66bc45d08a2))))) (q (q (q (q (w 0x311c66dc1a7033e 0xa8c15782b1064e 0x337e0cf87b699bb 0x53c670c19f0d65) (w 0x294c2284ce399b6 0x1f7e3ef8bb894a7 0x23540cf83270f7d 0x107c19e871a91ab)) (q (w 0x6dc0dc85b48e37 0x1c6e38d845099cb 0xdea673c3ab0729 0x171a01cc5410072) (w 0x1cf22a0c0c70192 0x1ee2674c1ad0356 0x251c25b4ceb8c5a 0xc9c0cf87af0f7a))) (q (q (w 0x336c0a98ce299db 0x22ec17888a099c7 0x15cc3c380b513f2 0x1c5c628821f0cb2) (w 0x97c34649f9912e 0x12ec30a86f903ce 0x17541d289f906a2 0x134425b860d0bae)) (q (w 0x225c39186cf132a 0x183c33187350d76 0x1eac3d7845d007e 0x1e3c0cf87a90f46) (w 0x4642d285890582 0x294a4fcccdf195a 0x15cc3604a53891a 0x157a360c21f0cb2)))) (q (q (q (w 0xdf40f383550c6a 0xfdc25d8473133e 0x15ac36087b908a2 0x183409f85d70baa) (w 0x16944ca8a53096e 0x1b7444b87230d9e 0x1b1430786630e6a 0x1ecc3d7803f1386)) (q (w 0x67c3d487a30f56 0xb0467089f9020e 0x18d666f8cad11aa 0x27543c746c1864e) (w 0x33c06683f7082a 0x1aec360829901f2 0x336c66f83230e6a 0x1b066768327195a))) (q (q (w 0x17d231acce30c69 0x4824eac2df161e 0x335c4ea82dd199e 0x31c06080bb0192) (w 0x338c44b87170c6a 0x33b43608327195a 0x18d60d386fa8177 0x143419585a70be9)) (q (w 0x185400a81e704b2 0x11741a884470886 0x67c3d187ab007e 0x168417a8bcc8c2b) (w 0x231c0fa8bb305ba 0x1e3c083845315c2 0x1aec36e86630c2a 0x225c39a860f0e2e)))))))) (q (q (q (q (q (q (q (w 0xc8c66e819f0f7a 0x22dc46a82c119c2 0x337c65681190992 0x8d45b041f5864e) (w 0x125c24c856b0df2 0x15c452486090f72 0x16244a385f10a4a 0x1c8c38b87a30f56)) (q (w 0x149622e87a9112e 0x1ef429288f30f1d 0x7d407c8323033e 0x337c65688d509da) (w 0x27ca0fac0bb064e 0x1496242839109d6 0x10443c7845d13ad 0x18c638852507ee))) (q (q (w 0x336c26488b7195a 0x3e4548452599be 0x149467084170532 0x336c65681f50646) (w 0x33820fac0bb064e 0x336c0fa815502a2 0x12ba05dc0bb064e 0x67c3da41f5931a)) (q (w 0x15c62008c948a4b 0x1e3a30ac67b0e99 0x131c3d746c18986 0x231e193874d897e) (w 0x2a324eac4c70f69 0x275e4e48453080e 0x329a4fcc4c70f6d 0x19bc26983e5098e)))) (q (q (q (w 0x275c251834113aa 0x2304088866f13aa 0x2a3626387ba94a7 0x294e193832314a5) (w 0x275c25183411529 0x230433789d50222 0x275a529c32714a6 0x19bc20889eb120e)) (q (w 0x2e341c58ac49523 0x13b433789d513ae 0x23040888a531522 0x230456383270646) (w 0x12fc42141118e9a 0x446193811093af 0x1d3a529c4bf108d 0x7546544a91897e))) (q (q (w 0x131c3594a9589f6 0x171c16b8450958f 0x1e945984b0f8822 0xb5c16985650b86) (w 0x300c23e84a1068e 0x2c0422881c10722 0x241c58784eb13d6 0x44433788c10822)) (q (w 0x1b84347832c8f4b 0xa6420a85c68dc3 0x1e963d288c693d7 0x58c6658111158d) (w 0x28fc4a241118e9a 0x1c8c36d892b13b2 0x241236dca4b09c2 0x1bf437589a9098e))))) (q (q (q (q (w 0x1ee2463c56d0b1e 0x131c3de4905898e 0x24ac1fb8944947f 0x163c1be86fd08fa) (w 0x15b429085cb118e 0x271a463ca3f120a 0x2b5c5738945880e 0x134c1e788c71202)) (q (w 0x2a344fc89d50cde 0x1b6a463c7a502c6 0x30142ff46db8b96 0x2a345ad82d30e1a) (w 0x24143d28a3f09c2 0x1c1457c83f713f2 0xd1c2b68acb0a3e 0x275433784a10946))) (q (q (w 0x231c24386db1202 0x2a3448287a5147e 0x2a02169c16313f2 0xb4c3d2839109da) (w 0xb4c1c88a2f0222 0x44608887a509da 0x1d32169c4310245 0xeb454941118222)) (q (w 0x2b5c1fa44318682 0x44619381108e1b 0x1e9627e84ff0b31 0x201a463c37106c1) (w 0x25144c14a81897e 0xfa446089d50e9a 0xc9c3378111180e 0x230613282588223)))) (q (q (q (w 0x1e424a2c2650b21 0xab428d4ac7897e 0x26941c8847c95cf 0x2c0626b866e934b) (w 0xd1c1ab837515cd 0x1d3458084a30942 0x444337816313aa 0x1e9a088c327180e)) (q (w 0x145a263c111098e 0xac28e45178a3e 0x1b2a573ca8906ba 0x145c2f946cb92ee) (w 0x1ca433b87190592 0x114c52580dd0e5a 0x19bc5548357151a 0x24142638b01090e))) (q (q (w 0x145e51f84e70b96 0x28bc0ed84df1271 0x131c58085170a36 0x28fc2e5844d07ee) (w 0x1b6c51789048a2f 0xba428b89f909da 0x113406e890108f6 0x28fc24388c515ae)) (q (w 0xdd44c18a8d098e 0x1284251834706de 0x301c4ea866f1602 0x30644838346898f) (w 0x128c60384c70822 0x58c3378b010942 0x27cc5888a2e82c7 0x58c3a644a3931a)))))) (q (q (q (q (q (w 0x131e03b88aa82c7 0x211228bc1a50e79 0x294c2b684bf897e 0x1ca61a08a228db7) (w 0x1cfa0f0c4c303c1 0x2c22261c1a30352 0x145c3b0472d8212 0x1d6c0d4877c8a2f)) (q (w 0x22ae0e48b908e9b 0x113a480c26d0c25 0x704455444f86b2 0x241619281629157) (w 0x21f249cc26d1435 0x7fc398487d9242 0x1cc660685330a2a 0x10b452281a31311))) (q (q (w 0x58c5a28347158e 0xec4337867311b6 0x249c4424921980e 0x1534133821f13ae) (w 0xfac54883e914a6 0x236c46280dd0cde 0x4444c382ed180e 0x24145308a811312)) (q (w 0x236c0b1892106de 0xbb64bf8c07097e 0x163c37f88ef12e1 0x279428f8a530db6) (w 0x10b421989c70bf6 0x19cc25f83cf068e 0xbb460383b1090e 0x6a44c442ed91b6)))) (q (q (q (w 0xfac1b78a9114c2 0x301c0b1866f05da 0x1b92176cb0111b6 0x135a0acc15902ba) (w 0x2ae442c415d968a 0x153649184d6897f 0x1b6e603866f07d2 0xf943ce81a50eb5)) (q (w 0x301c33784a1094a 0x1b6e17686db1602 0x19bc25281a50f2d 0x21841f7875509ae) (w 0xbb4603866f0db6 0x1bfe1b7844c8db7 0xdbc53084c304f1 0x1284252892307ca))) (q (q (w 0xbb460381630cde 0x1bbc25f48859602 0x15b4192880d050a 0x21745f58b970b96) (w 0x75427e88690fee 0x75c27d81d10a02 0x58c08886db110a 0x306456b44bf85da)) (q (w 0x19bc6178c071246 0x12fc176866f09ae 0x12fe2a2860085db 0xcb22a2c861068d) (w 0xbb40f046db9146 0x248c39441118222 0x446482811083c3 0x6a45638c531521))))) (q (q (q (q (w 0x19cc603866f0346 0x301c1f284c285db 0x19bc25084a504f2 0x22160d187968ddf) (w 0x9e417684a50dde 0x13a45b142798cde 0x9e458042ed938e 0x87410b876684f3)) (q (w 0x228e14e85e48ddf 0x248626b842d1489 0x19bc0b18c071306 0x2314204839a924f) (w 0x19bc3398c07148a 0xe6e0b188db0202 0x2a9c4c5898107e9 0x19cc08089270736))) (q (q (w 0x58c13c8c0711b6 0x13fc2af439b8cde 0x231423d892309f6 0x19bc0808b01148a) (w 0x44413c8c0702c6 0x4a415b80da8223 0x44436040db8246 0x145a088c9050736)) (q (w 0x1f7c31641638986 0xe4a13cc8071022 0x32fc422439b8756 0x130c0d287608a2f) (w 0xa401284528987 0x6740ca873e804b 0x1e2c09882788cdf 0x1ee213cc7a9100e)))) (q (q (q (w 0x11d2339c7af127e 0x18b2360c111027a 0x4f41c080751736 0x21043da885d0eaa) (w 0x4441e7898307de 0x1d6255848709b6 0x32ca39fc02506c1 0x20c47447df9762)) (q (w 0x4443dc87fb10d6 0x24160cf885091b7 0x21443a88b8b1201 0x25c43ad490190a6) (w 0x6b43a74927835a 0x25fe0d6875892ef 0x1ee24c3c19f0f5d 0x9942ab4989920a))) (q (q (w 0x1ebc0ca87908aaf 0x275e0ca879a93ab 0x2c7a4fcc1990ec1 0x18aa50dc1110266) (w 0x6ac3bd4a238222 0x211c3f887ba947f 0x4446128bf28fe3 0xedc4c684b49497)) (q (w 0x2d8a25aca8709d2 0x270c1fb896b16ea 0xc141c0821f127e 0x4cc5254a538222) (w 0xc9c529879b1503 0xfbc3a74a53890e 0x294c3c881a509b6 0x9cc5d24a538e5a))))))) (q (q (q (q (q (q (w 0x7440ea84fd07de 0x9ce52988e509b6 0x12d44e3842d1775 0x228a546cbbf14a7) (w 0x23940eb84fb185e 0x1cb41398327151a 0x304c5254273860a 0x9cc4ea8273090e)) (q (w 0x2a3609e8a4a9147 0x2394548c4fb1655 0x9cc03a84ad158f 0x2140e440759146) (w 0xedc49d897b1876 0xcf425742738b3e 0x284423948a38676 0xe0410f88310ab2))) (q (q (w 0x44437588d30cf2 0xa741578c468cf3 0x11442e181c1031a 0x10b421a8433131a) (w 0x9cc1d884af12f6 0x1cb445184b1167e 0x6b431c418d864e 0xb7c2e485ff17b2)) (q (w 0x1a1c391832d0c16 0x10d64bf885084e7 0x19e43918a2b04e5 0x9ce24387df086a) (w 0x284c38a810118e9 0x182c16f85c90bfe 0x225c3438723065a 0x974138826f0cf3)))) (q (q (q (w 0xc9c139818d0fbf 0xc1403a84b1090e 0x4443ef42738222 0x20f44bb8327031a) (w 0x1d4258848704e6 0x17744f2418d860a 0x33a45bd877284e7 0x166411d8c4c8fbf)) (q (w 0x12bc1db85650b3e 0x1e94451842d1622 0xbb639682ec9063 0x97440c82710cf1) (w 0xedc1d588310b3e 0xbb421684af0762 0x12c41828487064e 0x4440c680751146))) (q (q (w 0xbb665089c6831b 0x4440f2865f04b5 0x41c65084508cbf 0x1ec43dc8cad0652) (w 0x1d40c68305090e 0xe0410f8b1e8cf3 0x4442438905027a 0x20f233cc0750cf2)) (q (w 0x1d433c8831930e 0xedc0fa4679831a 0x2e7a0faca8709d2 0x16842cf853f0afa) (w 0x24ee21689c691a7 0xd5411c81f91281 0x137c283832d0a12 0x13444fb85e90bda))))) (q (q (q (q (w 0x15ac4bc83cf0762 0x50409f85d70c1a 0x1a3c47786d10dba 0x22bc39a8a4b096e) (w 0x121c3df860f1386 0x1ed43d187ab0f66 0xca2284c1110f6e 0x234a2f6cbcd15ba)) (q (w 0x10b456e84af0762 0x14242f689c70652 0x7d445183050f62 0x1d40c688b70cf2) (w 0x26f2284c487151a 0x142441845ed8762 0x32d203ac075031a 0x2834659418d89be))) (q (q (w 0x2f5c4284509943e 0xedc4bc46798222 0x1e6a469c4af0762 0x1d624a0c79d1446) (w 0x1d341968a2304da 0x444307868f1426 0x114c1ab8b928e9b 0x21723a6c74d0202)) (q (w 0xfac1f285451446 0x12ac193874d09b6 0x292c0998941095a 0x1ee22a2c48700ea) (w 0x121c2a287bb1446 0x241c53d454580ea 0x25fe0888a288e9b 0x15162438a8d0a89)))) (q (q (q (w 0x21d45a283631531 0x21743ee885b10e6 0x11cc4a083310702 0x1a3c36288ef0266) (w 0x121c30789c31496 0x26344f983f70222 0x151603a854509d6 0x151428bc7250a2d)) (q (w 0x15160888075090e 0x23bc48089270869 0x32aa392c1111386 0xfdc4298901948a) (w 0x2a62493c93f0ada 0x1f7443988750976 0x26f630684f710a2 0xfdc42989010f75))) (q (q (w 0x18344de893f0ada 0x23bc368813d17fe 0x270c4578a4b0d1e 0x145c24381110c1e) (w 0x44403a84870a8a 0x151651187f08a2f 0x226c65e85e90e05 0x29022f4c11107b2)) (q (w 0x8e437c83a1074a 0xc9c3fe82e9065a 0xd8c09e85d50f76 0x2d14525860d0c16) (w 0x152c43088250f3a 0x1a3c2438a810a2e 0x270c47786c50c1e 0x44403a88af0d52)))))) (q (q (q (q (q (w 0x1e240f48aae8473 0xd3419385070a16 0x4fc60985770bae 0x182c54c85210282) (w 0x2a5c3cc8a4b0c1a 0x12d43ca87850f1a 0x1a3c2438a810a2e 0x1b744e188ef0c1e)) (q (w 0x142e08882390e6a 0x1f645a2836311b1 0x27623f8c8591042 0x18841a686d909ca) (w 0x148444188811532 0x13dc2438a970fe2 0x175c2ea8a870aee 0x121c306860b0ad6))) (q (q (w 0x183c347854b0b4a 0x1cd436e89c311de 0x291c51847f18222 0x145a440c11114c6) (w 0x8e628582390fe2 0x309a285c3eb09b5 0x1cc19681fd1922 0x1d7c13683dd155a)) (q (w 0x22042bb88710a16 0x12b4525860d0c16 0x21e43d08b450956 0x21a43f4882910ce) (w 0x23bc35486fd0472 0x225c540868f0d8a 0x121c30789c3115e 0x1ce08880750a2e)))) (q (q (q (w 0x404229873f0321 0x214c3dd8cab0473 0x1fc625d8ace8e7f 0x23fa440c84f0fb2) (w 0xd3464887f503d2 0x220c56781c50976 0x11cc19888810a42 0x13dc19389c707ee)) (q (w 0x7a608885770bae 0x1ec43d587a30fe1 0x1cfc54b813d03d2 0x1834305812d027a) (w 0x1b14307868f1496 0x22bc36889c311de 0x7a608887350dba 0x4b43df82390f01))) (q (q (w 0x270c52586150356 0x7d40f488570222 0x1d424380731146 0xd3402240738a2e) (w 0x2a1c0e288430d2e 0xf5c2b585770bae 0x2a64306860b066e 0x1a3c47786a9152e)) (q (w 0x121c30789c3115e 0x1f2c41f881b0a96 0x145c42488470222 0x17ea022c07300ea) (w 0x12ac2568c2f0526 0x1834493887280e7 0x7a608889c311de 0x2a240c880850e3d))))) (q (q (q (q (w 0x21440d5877b0202 0x183439681e90ada 0x7a608889c311de 0x1c940f485450f71) (w 0x250430585c900e6 0x4b409e86c511de 0x121c52589c31502 0x7a6088804500ea)) (q (w 0x12d40fa84ff1689 0x1140f48a8715ea 0x8e657d84da83d3 0x228c31142938c46) (w 0xfdc49f885d0526 0x13ac30585c90b7e 0x270c4778487008a 0xa4e088807503d2))) (q (q (w 0x121c5df89ed0c45 0x172411c434d985e 0x4444e188ef0c16 0x30bc1a68b450473) (w 0x4444e188ef090e 0x188c2db8a2e869b 0x11cc257837d0686 0x121c4e383f7085a)) (q (w 0x228c14989c30d8a 0x1d402281e9069a 0x16dc28941e98222 0x2d143a6853906ae) (w 0x188a149c4ad00e6 0x143c2df434d985e 0x12ee22684b58bf6 0x2eea28bc42d0866)))) (q (q (q (w 0x210402285170526 0x994309429383d2 0x20f40fa83d9108a 0x1d442384870526) (w 0x2bcc1a6429383d2 0xa4c03a8487177e 0xcb228bc111008a 0xb7c13685c9126a)) (q (w 0xdd45f7874f0bf6 0x12ac5a284db07ca 0x210402284870a2e 0x1160f48075108e) (w 0xd8403ac02513d1 0x25dc5b8810108a6 0x12bc1d883b9130e 0x228c14989c7085a))) (q (q (w 0x1160f48045107a 0x27e20f4c1111485 0x2edc4294293832a 0x15162b688de8a2f) (w 0x2d8a30ac3811351 0xfdc3968451021e 0x188e1ac88b0821f 0x2ae234bc111112d)) (q (w 0x1c9627d81d109fa 0x1ec239fca3f10a1 0x1fc666d8793032a 0x11445b180c30b8d) (w 0x33c07d81229103 0x22c603189aa9137 0x2a0c229802b16dd 0x1eda46fc4e906ae)))))))))) (q (q (q (q (w 0x24063df87bb13b2 0x241e4838ca110b9 0x249e08881331429 0x1d2249acbbb0961) (w 0x44e08983250986 0x1bc12682450b35 0xc5c18a808b00c2 0xfbc0898a4504f2)) (q (w 0x143c50582d7079e 0x271c0df80c30692 0x25ec2e18451089a 0xd042168433131a) (w 0x1142438935068a 0x1be258839b177e 0xa4c3b181a30f05 0x1ee431587ba8117))) (q (q (w 0x27c2089c111032a 0x32f449f896b0b92 0x1e74126c3811386 0x44e08881130f36) (w 0x9e630a893712e1 0x44a149c8111026 0x263426f8293064a 0x114243806f126a)) (q (w 0x2efc52984b080df 0xc943d7406f80de 0x1e440228807032a 0x444126406f80de) (w 0x93608889c28227 0xa4e3ab81e50e8d 0x142216bc8a90699 0x10b466944b1985e)))) (q (w 0x14265548b448987 0x2aa41a383230e49 0x24fa2cdc4ab095a 0x9c458c462b95b6) (w 0x79184de 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,114910240563337),(18,14429577351),(25,905307647808536711),(28,596751179678757247349001887889),(34,1094496220117393467),(55,1094496220117393564),(57,9187577554025129418909),(58,7933036784539971715207),(69,10604478616),(70,12618090910408166268998),(82,1094501713648107550),(93,74961887142613322434355294),(101,134704335896755),(105,64383048328715367900954771),(109,7822122132917426733192),(111,8486186851288941322263),(112,963870386016215063),(114,117570471175457090184601610),(117,30225580726326077035995175),(127,6752197464743073595422),(135,8966135551548611354707),(136,95),(137,1094436839039402075),(138,963870386017198219),(147,7416419864085382987921),(151,981870484633411611),(161,1338782645162543749576811622776838),(163,1825580289944514897476308764278790),(172,8855279415932480438384),(174,125359426699421),(176,981886983952629915),(177,10470228112),(196,3357699279667662995487),(198,1117026313083437155),(216,80273610948643),(221,91819019944070),(222,94018043199622),(223,98416425255046),(224,124804368777350),(225,2312459644814741135842756639719458),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(236,194621209362531),(239,255045873673483131460744527882),(240,73450877644759643230740680),(244,124829523484122247777181770),(245,2312447264809442618846977190068263),(247,71637378225854510466957447),(249,100066833784966),(250,8966176092743901356250),(265,70124486732194071539032209),(274,10994736881380184383498),(279,102266125508746),(280,128655344107691),(281,128654404575370),(284,136904298799196),(294,416),(295,8892389092256384262289),(296,1414162721943199783),(298,166033839439910),(313,1121529914053157045),(315,16107577488),(316,508965588342374491),(325,36272091640008663909163026),(326,11289920815357093109778),(329,1035927979517337616),(331,39216688545572550453213186462703657100),(334,837769598330101906),(335,1089973376620331187),(336,1089971177462849682),(337,1089973376486105234),(342,118210789040295),(351,8892398125847945208020),(360,136904768807138),(361,959382729375531144),(363,5050921702712615728929378366210248),(369,4243233078744483151910),(374,8486470657784622579803),(391,423370803921633306),(412,14499591248083033849922),(422,1121530463741853896),(451,12765628834200420605963),(452,12175328519691929477130),(459,1053962723422060682),(461,128657693294795),(463,1630361895557636173),(477,16108069005),(482,1396182408629731369),(493,131951059804241),(498,1026944424327389329),(513,12470404365078758055954),(514,12470512453668838203410),(526,1089992620221554834),(536,8929291605748087439565),(538,128657894015082),(540,9003002017000365203609),(551,968389382095683719),(562,74960116147105199498666038),(563,2434136767347830231678982132613144),(583,12765583798204147130397),(589,123159933321309),(591,2028478672963555933725056765018140),(593,614091710584585831724839837896),(600,616567590700045578471563043034),(601,133605361377430),(602,9187577560622601748679),(603,7785422939),(604,1585320400987529296),(605,9187577560622601789650),(606,1504264404458881038),(607,9187559539075186098344),(608,1504258906229653535),(609,133605495578802),(610,12618090908207934595091),(611,62129588101137),(625,194620672491619),(626,194621209395299),(627,16242262243),(629,15705358563),(630,16242229475),(631,136355885326525),(644,72846414748464777195659421),(645,15101141137),(651,1080992568462647392),(658,15369224289),(662,13282160193960348811304),(663,13282196222757367775272),(664,2434166482744992868098160277864488),(672,133605830647955),(673,1121530461124231337),(674,1630365194696482875),(675,74962293200719305290121384),(676,1117024664621220008),(678,125359426855112),(683,4169450608246953304078),(691,1062978719843696715),(696,19109680895795185690677187267669344262),(700,277331515939561726010775109666),(703,1058458625931321514),(704,1121528812594897041),(705,131957302050988),(706,130307833176236),(707,131957301805228),(717,72846414748463127659503773),(733,9187573052623585460403),(742,13872496542212319518776),(743,549957784193497929607120731413282958934050),(745,117570471193471488694116358),(748,13724918087124272185396),(753,134706416484532),(754,1117026313418735794),(756,544997684500242524),(757,114861530212025706394099760),(758,132505983885488),(763,13872496536165609562167),(766,1121530463808970936),(771,7708187195749282681807231766986832),(775,3539038),(776,14351864145614343323654),(777,508965587939622960),(778,1630365194696540251),(779,10470162529),(780,14315123789751604543522),(781,2312442300355490579888528234397714),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,118210990121095),(786,1058466323049431179),(787,3514655),(788,3547451),(789,7932816108155680030811),(790,1558304301117038618),(791,208913383727155),(793,3186971),(794,702641815480746081),(796,1117015865104793657),(797,3547423),(799,3318049),(800,9150666047630171045977),(801,14647165183078376472610),(802,3187043),(803,16711950393),(804,50180425894264476946820392258879422498),(805,990912324880752787),(806,11031603344631304355874),(807,9150593984536695742522),(809,3252585),(811,3350827),(812,58830180802610),(813,1396217599444312114),(815,56628540162062),(816,3468348214512737140750),(817,3547439),(818,16711950520),(819,14315123807345938333762),(821,968361341193633816),(822,1914089222441615402),(823,10470162463),(824,684627416971264024),(825,8634058098082430205982),(826,2810167),(827,3547447),(828,8634085085595334041626),(829,3416379),(830,131957301944492),(831,486447588594638874),(832,2842939),(833,25503309916),(834,80273610948709),(836,1855545176132223073),(838,1360119526280503334),(839,3547457),(840,423369154989801494),(841,2028448957264014187361744988487686),(842,9187577560622870315189),(843,413),(844,14942313105852063088706),(845,15052993570294320398402),(846,1612345848116207671),(847,3318099),(849,3023183),(851,3481935),(852,3514703),(853,75264561576133810768846992),(856,3187027),(857,711649014735487006),(859,100616858067082),(860,3121495),(861,3449175),(862,3514711),(864,12765561280206010277919),(865,3984920108869878431818),(866,3416411),(868,3514715),(869,7896026205551489114135),(870,1035908187906162790),(872,3514721),(873,51681006338074),(874,1089951383434608754),(877,24763629616),(878,3449191),(879,27649736796),(880,24092540976),(881,2271889873848535090615370251567138),(882,1080944184179867760),(884,297137347494716228791800496162),(885,3383659),(886,1094502817254269082),(887,247607957310063223078872481798),(888,3481963),(891,1085494518957547718),(892,277331515939597768003812868140),(893,702641815480746012),(895,118211594559689),(896,4464621029226762076208),(897,508965588745044048),(898,128108541436114),(899,7674750867052342616200),(900,3416435),(901,51681006338090),(902,9187568551772603121808),(904,2434178864865653283477311055216692),(906,9150404814659709632569),(908,3449209),(909,73148498570861897797746822),(910,1094498968695120058),(911,1053922586415644778),(912,1090000867430719627),(914,15504023734),(915,63778922938460),(916,1094503367077224661),(917,1058472916629209118),(918,133605092483219),(919,7785513054),(920,9187564044875917443254),(921,59379802374192),(922,3440734),(923,3473502),(924,517970588104065111),(925,396364600662482975),(927,128657894080618),(930,122408203798455938494070850),(934,8966158069548493455564),(947,2028404386284037923462673126735878),(963,51681006272538),(967,14362820694),(968,8892168412026620747834),(978,16175112400),(992,819735405792378934),(994,837749804301860922),(995,8966176092743229816966),(996,16309330098),(998,981864992377716826),(1000,1008886590141939808),(1002,12322906983029065572432),(1003,7822338331537795268742),(1005,1657386792460812385),(1007,15033630864),(1009,36271648796553706417479720),(1011,15436406921),(1013,1026919683100868776),(1016,15033680028),(1026,8265105217604838694970),(1036,129206173704365),(1045,8043744286519219970071),(1046,1085492868750647441),(1048,123159933337690),(1049,8892267487368790024334),(1050,91280688606980219370397710),(1053,1121523314298642585),(1086,73450766964291902170104012),(1087,1504264404458881094),(1088,8966135551550222188726),(1089,196819561537571),(1090,15369207833),(1091,614090803521047489116298068010),(1092,9150621011627119288416),(1093,614091710584585833374241325254),(1094,8264979067335235330075),(1095,1094503917638443206),(1096,4243233078744483184682),(1097,13872496542763753201752),(1098,8486484160886587252763),(1099,3383390),(1100,544999332895195192),(1101,968360241816297608),(1102,3481959),(1103,12281397278),(1104,544992735825428536),(1105,123160135155913),(1106,584376615431939793531317059724),(1107,1360143716006101034),(1109,1080993112984207494),(1110,8855419025868775497821),(1111,3506270),(1112,62871485131250767599091851),(1113,1360145915297792014),(1114,91280762281327490861613070),(1115,15033680016),(1116,1094477525801844870),(1117,282280554095039643588122443794),(1118,1396182408629731366),(1119,918845935957803149),(1120,166033839407118),(1121,1094498968963309715),(1122,118211527385238),(1123,128108541304966),(1124,837771247731761298),(1125,2744414),(1126,16175079625),(1127,3449143),(1128,1121530463809020113),(1129,5030634338326197170498035995279560),(1130,9150666050926625431646),(1131,6862904954082770862138),(1132,279807395206457740615961870370),(1133,8634112154476527566896),(1134,3481903),(1135,8966176092743297212598),(1136,1058470170803519626),(1137,132506453811412),(1138,1085492869623160989),(1139,3088727),(1140,463922442357047310),(1141,824258248148459656),(1142,9150593984536427307062),(1143,3416445),(1144,100066228912182),(1145,120410952876179),(1146,1094504467595583658),(1147,15101288605),(1148,282270278373146871828672757766),(1149,121508719665298),(1150,8929260079443331440723),(1151,13208413754460270542886),(1152,886440030384621453999480553502),(1153,8633787858466026315806),(1154,128657893703711),(1155,1094503367680163931),(1156,1085495067505434797),(1157,118211795402899),(1158,1085494518957547689),(1159,614091408353108351236677763128),(1160,16711983288),(1161,3481969),(1162,1558304301049856026),(1163,7933045807683017572498),(1164,8892371089404626256008),(1165,129206173802669),(1166,1414189112973811741),(1167,120410080493651),(1168,1013428127953838233),(1169,1026944424931451080),(1170,3449203),(1171,124830593980743725642899485),(1172,792727552393306248),(1173,3383667),(1174,8892384587557446713513),(1175,136351858475181),(1176,101716705247376),(1177,1035947773277192231),(1180,202317723697169),(1181,1035949424760234184),(1182,2029367051181713702926),(1183,58830046847058),(1185,264949393987766173110248816646),(1186,202317723697256),(1187,1116979576859156510),(1188,1360145915297710094),(1189,1117012562409168989),(1190,1666398390298755122),(1191,8265127720761850642528),(1192,129204025663563),(1193,136349642858551),(1194,1117021362931564587),(1195,129206643695786),(1196,1878064824006098994),(1197,1612345298024849463),(1198,129207784136843),(1199,129207784038539),(1200,13651108582383788974135),(1201,828761847775830152),(1202,936859236700323945),(1203,1414193508872806426),(1204,6973711533059362496566),(1205,3416427),(1206,51680268075046),(1207,16107307057),(1208,208914793455708),(1209,1094495120404332698),(1210,1657386792460615728),(1212,74962293209726508034818248),(1214,136904298897592),(1215,508965587939713106),(1216,8412728725739240865937),(1217,1085492869623087313),(1218,136905439903956),(1219,119857371422810),(1220,128657894129770),(1221,1843405),(1222,133605831188693),(1223,1094498968963555482),(1224,1013430326775750810),(1225,16712106153),(1226,981871586695684126),(1227,544998783139381304),(1228,423388948615282714),(1229,9003105606939157643476),(1230,53332421525578),(1231,247615514018863101733507317766),(1232,11437499272096421175334),(1233,1099011915513651410),(1234,990912328639283339),(1235,73752592532275843088703636),(1236,1630365194696540234),(1237,7674741834561635860620),(1238,1121528813870252208),(1239,2028466291749516060052333485178886),(1240,132505110650929),(1241,8892384613399460028624),(1242,1558304301452582938),(1243,208915330392156),(1244,202317723697249),(1245,127558852329543),(1247,126455716831366),(1248,1121495823554912392),(1249,3407966),(1250,1612416766616289350),(1251,126458267320520),(1252,14430126215),(1253,136905573720217),(1254,9187577560622870315190),(1255,14430126151),(1256,4464634545523806421080),(1257,15906644173),(1258,119857371906138),(1259,128653330300959),(1261,136904701657257),(1262,1121523315976364201),(1263,1121529913046130869),(1264,8966176093294126874824),(1265,1044962122311319752),(1266,136905574195431),(1267,129758143275051),(1269,1094498968694874259),(1270,25503375452),(1271,208914994700379),(1273,1117026313418997970),(1274,11437373169657520209951),(1275,1062978719844090060),(1277,12322934004627232448586),(1278,123709823754443),(1279,1121528814205984976),(1280,118211795427475),(1281,1058458625931436205),(1282,465561775529117575924051373723523234676770),(1283,6678437513345541177480),(1284,133605831123122),(1285,1085496168627699916),(1286,1121529914053157077),(1287,2028456387322249135360833805762570),(1289,136351656902713),(1291,127558852591655),(1292,127000640020519),(1293,3394610777814538207261),(1294,145657470096019569166547312004427082432546),(1296,508965588073840688),(1297,7584178268),(1298,1058470171877408877),(1299,127558851551271),(1302,129207783759947),(1303,1080993118353596618),(1304,8966198612941531087050),(1305,2028466291749552949036331521163270),(1306,247615514129584100224161562642),(1307,1666466567536140370),(1308,1008926170479853643),(1309,16711614581),(1310,66498742345067553988214924),(1314,118211594150041),(1316,66528171769948),(1318,1089990971021230278),(1319,1089998118048161993),(1320,8966203116541158547657),(1322,1121523315976626377),(1323,118210789040281),(1324,127008023060630),(1325,1062978719844090057),(1326,132506990485703),(1327,132506990485680),(1328,118210788843673),(1329,74962366992199753001500882),(1330,12619077197077225750535),(1331,1094504467595583690),(1332,1044962121573015718),(1333,208915330392172),(1334,1504253958830006342),(1335,1067478468093370536),(1336,6937420966373282454330931436748870),(1337,1058466873409249419),(1338,916177787583101432530488442964),(1339,1085496717980950733),(1340,7674768884196946591880),(1342,103916332474506),(1343,8966104026352293486731),(1344,1094425293093298205),(1345,127008761258150),(1346,136355885252797),(1347,8966180598543021744346),(1348,127008022642823),(1349,118210990096519),(1351,1396214294534086678),(1352,129207985979596),(1353,8929215044004330766538),(1354,15772459194),(1355,175929981542441),(1356,7708107967586952862389626926022690),(1357,299615645351238343489023918114),(1358,716156463526002742),(1359,1843293),(1360,1085481871217631337),(1361,16617195862012337758510131421869432850),(1362,202317723664461),(1363,1089990971021205705),(1364,1085496168560730313),(1365,120960977158219),(1368,1026942225773822109),(1369,127008022716551),(1370,118210788843655),(1371,134706416558269),(1372,1044962122311057576),(1373,1121523866068074678),(1374,136905574121529),(1375,1085496718383489169),(1376,299615645683329272013247643682),(1377,1504258906229702670),(1378,8670987640872774353051),(1379,72846451614927478089941149),(1380,136905439977673),(1381,1121529363693338845),(1382,9187568552323835527389),(1383,299616854756740847033538379810),(1384,13651712138410866925650),(1385,1094495670428213395),(1386,136905372786914),(1387,136905439715529),(1388,522480785271013458),(1391,111611974123661),(1392,824251650810232977),(1393,1121489226216685713),(1394,97318256050320),(1395,127008761372807),(1396,1085496717980688557),(1397,1121529914053189863),(1398,8412701700842472407194),(1399,1121529911972421813),(1400,6494033123002691993736),(1402,9187573052624927908041),(1403,698230523689775900813758185482),(1404,128107534688406),(1406,8412701696994047139994),(1407,15089945614031377539106),(1409,1121529913046376658),(1410,12618090910408166268950),(1411,1085496168627699915),(1412,133605092409491),(1413,1085495067505270953),(1414,851282596369686674),(1416,1026942225236975816),(1417,1666430276136091730),(1418,136904701190297),(1419,100067437764751),(1421,716158662482223246),(1422,1026944424864284817),(1424,9150666051479267508390),(1425,1950089428668301334),(1426,963152109616575732607795412998),(1427,224308023345251),(1428,119860794843274),(1430,7707602885632002750736850020007970),(1431,931005871208383140415272714336),(1433,116009685147786),(1434,6715331001493094449206),(1435,1053942375947018294),(1436,1026919682631098536),(1437,1094503917571096746),(1438,4464639043075850993704),(1439,16175112368),(1440,1747451634491203618),(1441,122407096840658888262115334),(1442,1026944424931295389),(1443,1819509228529131554),(1444,819754099772031030),(1445,1630361895557619754),(1446,8670987648019666911370),(1447,990895282651816076),(1448,1121529913046163637),(1449,166037463367694),(1450,136905573703833),(1451,616564261504849560192244039702),(1452,118210788909194),(1454,1008921229120831632),(1455,67707778714526292569571424),(1456,1062978719843827884),(1457,8966135548799832473746),(1458,208914994782253),(1459,1094498968963571890),(1460,73450582456316567458594962),(1461,8892357563211104788625),(1462,8043748777478558138458),(1463,1040455772025569414),(1464,119856968769626),(1465,828748653367836819),(1467,127008760782983),(1468,1035951071812124711),(1470,1121528813870399654),(1471,118207768813703),(1472,1414162722278776874),(1473,1121528814205796553),(1474,129207784546474),(1475,10604380175),(1476,1657386792259026961),(1477,1008885488952279121),(1479,517972787932618807),(1482,827016490277817630130642173966),(1484,1040455773099180166),(1486,1035914781552861214),(1487,810742502202261534),(1488,1117026313418776754),(1489,130307833077932),(1490,1085496168627437740),(1491,8375664068916520566918),(1492,1094503917571063974),(1493,1094503917638443174),(1494,127004733890631),(1495,995415378779332754),(1498,8892375604000980631728),(1500,1504261105521393734),(1501,123709689594012),(1502,247615514129579596624601300998),(1503,121510666248348),(1504,128103306305670),(1505,13651113095330339184727),(1506,990912328102027403),(1507,1843281),(1508,1094498969366208720),(1509,13577348635934797389872),(1510,8892141388778314014750),(1511,905307647808536721),(1512,1121528814205984944),(1513,1896078671618916402),(1514,508965588342390826),(1517,990912328639144093),(1518,73148498570861901959028936),(1519,124806650757288),(1520,1026919682631073959),(1521,981863890114289680),(1522,1630362445917470779),(1523,134706416476340),(1524,13872496542763753201720),(1526,4219186909172772639737895221051422),(1527,136903225057464),(1528,1080950781651591198),(1530,31133308234819710382112782),(1531,1612345298024849446),(1532,1040418382992457758),(1533,511804786775567017320404041085301027045410),(1534,11437499272096421175318),(1536,50032745693198),(1540,1053941280395296874),(1541,963221926042033300958429331471),(1542,9187564043226314096808),(1543,810742502202146832),(1544,1008905284121591904),(1545,711654509138894875),(1546,1117019163639873575),(1547,981886983817895994),(1548,1094495120404390089),(1549,11437373169657520111647),(1550,968389380619190406),(1551,123155906297871),(1552,166037731803174),(1553,11437247068317056942099),(1556,968367938397724810),(1557,9187311814154826997899),(1558,554663031879285610749623435409),(1559,2040037),(1560,131953811923116),(1561,1630365194696540219),(1562,837769598330101899),(1563,8855373998670809776268),(1564,6789226061979496546439),(1566,14942313113000029519938),(1567,91284894117785883143143462),(1568,1080993118353195051),(1569,1044962122311319761),(1570,91284746525816695933976616),(1571,6936682921528617214091),(1572,13577312604388730839117),(1573,8560329705972183736487),(1575,1085497267669303441),(1576,206716307021912),(1578,125359426347153),(1579,14362001439),(1580,8966135553199758000274),(1581,125359426797713),(1582,25503375581),(1583,136905372278937),(1584,132506252443793),(1585,117570471193476436697694214),(1586,16175079569),(1587,136905372786872),(1588,21475762232),(1589,136128068440738034159215693611858126782470),(1590,1103507265045233832),(1591,8117490716677812420753),(1592,8080633257327412322444),(1593,6789217056979600720008),(1594,828761847775830166),(1595,8264983604474263158880),(1596,7674552679528794251400),(1597,517965638153986074),(1598,6789108968389319221384),(1599,136905506594969),(1600,995412625906122888),(1601,6973711525362110013470),(1602,959367886237016200),(1603,70728875571255977793994800),(1604,959367886237016214),(1605,1080962878159519856),(1606,1053962166686457949),(1607,66497893785832964094115988),(1608,122407096840672632358789126),(1609,2028481148239060909712996319707142),(1611,1026919682966642856),(1612,1049464069583937707),(1613,931005871798895159290219675704),(1614,74962256293718160368271494),(1615,73450656238788712510881960),(1617,1080992565912535083),(1618,594281947880267345508280958990),(1621,131951596798049),(1622,10604445793),(1623,119856431841295),(1624,73451099037210425460940954),(1627,1058470170803527819),(1628,4464621029226762141752),(1629,1080950778497736734),(1630,522479686363365468),(1632,53198934853679317580349574),(1633,12322934004626560786446),(1634,8855504637700055998634),(1635,8486484144393913065499),(1636,981871590654828571),(1638,12322934004627232448526),(1640,102264782725178),(1642,131953677172766),(1644,131951999451233),(1647,126454441230433),(1648,711649014735487073),(1649,842260002139848801),(1650,203417369329699),(1651,121510666264714),(1653,104580717184511244448808986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14262cd880d0a11 0x67c668862b0f51 0x166e24388111012 0x1ec404189cf0799) (w 0x24fc35383f7064a 0x121c42883810e6e 0x18ae08885090b36 0xfc1e680170285)) (q (w 0x3ec67083490592 0x11444e4844d01ba 0x4443d187ab195a 0x1a9c1fb862d016e) (w 0x1cdc49f86c5119e 0xe0417489c30e6a 0x67c3dc87bf0f4e 0x18ac19288a98222))) (q (q (w 0x14242cd8169090e 0x166c191806f008a 0x166e022806f0a12 0x18ae41e8325130d) (w 0x12c42cd8935900e 0x12c603780450a12 0x2412284c93f1021 0x241c472459b927e)) (q (w 0x19ca472c48700de 0x2394192859b8b36 0x121c4f983f70a12 0x12c4275898d008a) (w 0x238e40688e291cb 0xe04275810f1339 0x1ea2087c8091022 0x20240878905833e)))) (q (q (q (w 0x13ac4c6804511c6 0x14f4505410f8962 0x12b46178b451306 0x43e192810e91c7) (w 0x121c4e383f70b35 0x1bc47288e31146 0x43c25884eb131a 0x9ec4f685c0821f)) (q (w 0x79447788cf117a 0xc8c3f989c30e6a 0x210c40384871092 0x238c49a459b8222) (w 0x13ac4c6810f0b36 0x43e03780450962 0x12c625584ad0e99 0x1bf439186070fb5))) (q (q (w 0x15b437986eb0da2 0x18522cdc11107b2 0x12c4404859b031a 0x204c40b897f07ee) (w 0xcb20c6c4871022 0xba4132859b8d0e 0x21d43fd8873112e 0x4441fb8487127e)) (q (w 0x702258c4b10646 0x338c63b4607829e 0x214408988528de7 0x5a424383251152) (w 0x1bc087818d0962 0x43c0c68323008a 0x21ca0c6c04500de 0x29545a244b187b2))))) (q (q (q (q (w 0x1cc3a68c2f0b6e 0x214a039c4ab095a 0x22e213cc85104f2 0x184a3a6c5c71392) (w 0x204c404826507b2 0x8cc18d48979022 0x2c5448b800b029e 0x2e9c0ba423397be)) (q (w 0x734180811d01f6 0x16e425783b90466 0xc9425d86010866 0x272422683230a1e) (w 0x1cc44b8aef08a2 0x121c022810f00de 0x54c3034233831a 0xf2c1c084b08603))) (q (q (w 0x114a258c111079a 0x17fc2878bdf1856 0xc9411385fb1326 0xc0618081c10636) (w 0x9400f80a3116d 0xee41808ab31512 0x16f42db84af0762 0x225c1198415085a)) (q (w 0x43c037818d00e6 0x9e200fc487008a 0x2c5424384df195a 0x121c0228897064a) (w 0x7c18f831d17be 0x43c0378073112e 0x7e0c68487008a 0xf644ba81e90df9)))) (q (q (q (w 0x204c404838104ca 0x1a8c1e641e99022 0x2dbc28f83490b22 0xe04132808305a2) (w 0x214442987b10a2e 0x6f418d42338222 0x9e63a688b9082a 0x18403888cb0961)) (q (w 0x1bcc13c800d044e 0x8cc5b789db0692 0x7a45a883b9064a 0x4441a1848700e6) (w 0x1cc0f4832315ce 0x66c3384233890e 0x3400785f9024a 0x17042258c111906))) (q (q (w 0xc445b789db0b8e 0xc7c5a8832505a2 0x14ec28c419b8646 0x141ae800916b2) (w 0x8cc0b9831f0336 0x1cc0f48b510686 0x7c4c684af090e 0x1bc022818d00e6)) (q (w 0x288200fc10f0736 0x5ce0888265178e 0x21220c6c847108a 0x121c0c6883d0bd2) (w 0x18aa0c6c847108a 0x7c403818d00e6 0x7e087806f008a 0x21ca0c6c4870a11)))))) (q (q (q (q (q (w 0x24fc0cdc8db04ca 0x63419284870646 0x13ac4c689f307ee 0x636022810f003e) (w 0x20c13288e90fe5 0x211c19287af0646 0x63440381111086 0x63600f810f008a)) (q (w 0x204c40884870225 0x1a9c5e383c88227 0x19cc23980830d8e 0xdbc26d41e98222) (w 0x7a41fb8233889a 0x2d14192819b0702 0x6340228113185e 0x121c037810f003e))) (q (q (w 0x43c02281130646 0xc94176819a831b 0x228c0228113090e 0xc8c087801f031a) (w 0x44e022810f0226 0xc9447480830f5d 0x99408883230fe6 0x211c4218045100e)) (q (w 0x7e087801f0226 0xd8c4668a9b1025 0x20340378487168a 0x205c401880b0f86) (w 0x2382087c111008a 0xd84286800509be 0x271c2298b110692 0x37436e88a3101a)))) (q (q (q (w 0xba440781e50592 0x43c0fa8735119e 0x4440228817003e 0x2412089c0450fda) (w 0x2024089818d864e 0x7a087c10f008a 0x44e03784ad158e 0x13a439288df0945)) (q (w 0x23a462a896e8337 0x21b43fe87bb0106 0x6743db41e98222 0xf94380875704f3) (w 0x7a413284db079e 0x20c46041e98222 0x7a43df8879182a 0xc94088873711ba))) (q (q (w 0x44c0cd84ab021e 0x7c548806f003e 0x43c191806f095a 0x228c49d88d28227) (w 0x66e00f811303ea 0xb140f280df0f6d 0x44439a88cf0d22 0x1fd40d5876881bf)) (q (w 0x1e9a06fca1301be 0x23e20f4c7f5033e 0x23bc06f82d18c5e 0xb4206fc1111386) (w 0x1a42168c0490662 0xb4417481110306 0x114c1a48901110e 0x12400980df1852))))) (q (q (q (q (w 0x11cc23a88ab0662 0x16944e383f7082a 0x1b744e188ef0d8a 0x44410a81e90e6a) (w 0x128c2b284df045a 0xedc1d58325090e 0x43c022893b095e 0x66c00f81f51146)) (q (w 0xd1425740df8226 0xc8c06f419b8686 0x37e08781130336 0x23a403b850b0e91) (w 0x1fb4466881304ca 0x1cc022880f0222 0x1ce0378c2f168a 0x9040a9831f0635))) (q (q (w 0x28bc4fb83950b0e 0xdbc2fd844d0b6e 0x233425684db06ea 0x7c0398c2f168a) (w 0x16ec119407380de 0x37c6178b4500e6 0x1d22039c06f003e 0x136c61783e5033a)) (q (w 0x1bc19387a90956 0xc8c02280df00e6 0x974610407380e6 0xeac1db85ed0aca) (w 0x44e16b89c6821f 0xeac1db81e5021e 0x1fb43078663101e 0x24ec25780df008a)))) (q (q (q (w 0x1cc451801f03ea 0xadc616410f8222 0x2b9459c85dd0bfe 0x159429f83130632) (w 0x66c2f685991406 0x12bc1d583b70762 0x21b40f287fc8337 0x1bc0cd81128467)) (q (w 0x43c1d583b701be 0x228c0fa893b095e 0xd3200fc01f00e6 0x63440440df8866) (w 0xc8c039801f008a 0x6743a7401f803e 0x136c42083e500e7 0x1bc25583250f5e))) (q (q (w 0x24d400f8045100e 0x1cd200fc01f008a 0x6943a040458222 0x69c429406f8f06) (w 0x67c3df410f8f3a 0x4444cc411390ae 0x66e29f8598831b 0xfbc037c66f00dd)) (q (w 0x24ec5ee41f589b6 0x110a168c01f138e 0x4440c542d78222 0xbb608884768317) (w 0x11ca180c11108e9 0x44426843138222 0xe6e08884468633 0x11121dcc1110891))))))) (q (q (q (q (q (q (w 0x44423c44438222 0xf2608883c8888b 0xf1a1e5c1110795 0x4441e643c78222) (w 0x111e08886c2879b 0x1a42224c111132d 0x44444c44738222 0x11de088872e88eb)) (q (w 0x22ba23cc1110c1d 0x44439b44a38222 0xc3e088830e8957 0x29b2256c11114e1) (w 0x4445ca44bb8222 0x1466088870a89a3 0xb8a2dcc1110e05 0x44456c42e38222))) (q (q (w 0x17a608889d08b7b 0x1c9a2f6c1110cc1 0x44452446078222 0x18ae08886d28c1f) (w 0x1962317c11117a9 0x44451046598222 0x19be08888908cc3 0x23a2348c11112d9)) (q (w 0x4445fa46c38222 0x1b4e08887868d8f 0x243a379c11118f5 0x44465c47038222) (w 0x1c960888cbc8e17 0x2ea393c1111141 0x44446a40bb8222 0x44608887008e5f)))) (q (q (q (w 0xe6a380c92305a1 0x1b2c3d347358d7a 0xb3446440e181c2 0x1b2e24a8a1a859b) (w 0xf8e1f1859713ed 0x279463382b917cd 0x1cde03181768573 0xf2a3a6c3490795)) (q (w 0xf2a3c3c2591432 0xf2a443c259144e 0x42c48548919376 0x225e04183ca8217) (w 0x17fc16e83230195 0x14dc17c82128197 0x91c4d6421383da 0x15f45e842f993fe))) (q (q (w 0x714170832c8a6f 0x78c10b821d0c3a 0x198c12c825703ba 0xad463e48998d1e) (w 0x5e403380970642 0x48a450c0cf02ee 0x18342b5859f013a 0x1a5c39188a1090e)) (q (w 0x226412e826510ee 0x5240c8807108f2 0x209c43180ad019e 0x205419387ff0fca) (w 0x1e7c0d6875d064a 0x1ef40d5877f034e 0x21436a48a1833e 0x1a5c36748a9810e))))) (q (q (q (q (w 0x23061e788af8632 0x166438c851f0bed 0x232e41680a29193 0x219409180d702da) (w 0x18ac17286ee91a7 0x11e4347832d0da6 0xc4469887704ca 0x4b40a586d50026)) (q (w 0x205445088a90322 0x1ffc4138863064a 0x1e7c0d6875d064e 0x1ef40d5877f034e) (w 0x180443d46ef833e 0x147c19682df05d2 0x1a3c37e83d90b2a 0x21dc13284790d2e))) (q (q (w 0x46c06b88ca902b 0x1a2c2b588c89143 0x21ec174832d0e66 0x28c12e811f0bfe) (w 0x147c34e468b814e 0x2794565889d10de 0x230422e887b0956 0x5d42438ab70d16)) (q (w 0x52c40a88a102ee 0x22a436a883900c6 0x1bbc07b80fd0202 0x1e7c3ae83270ffe) (w 0x69c0d687bd0efe 0x1a2e432819f0356 0x62a36ac45d115d 0x189c25146ef8106)))) (q (q (q (w 0x2ef417647338316 0x18fe31f81c48eff 0x205634787231531 0x1aac23c869710f6) (w 0x1f94413886310ca 0x1aae43b868b10aa 0x1f9623c86971029 0x121c26d83750d55)) (q (w 0x1e7c5a288cd06c6 0x1a2c42a8865034a 0x17fc43d46ab8eba 0x182c16f82e90b92) (w 0x1a5c3478723065a 0xc9c3ff826508f2 0x31543cf81950f7a 0x121c345885510ca))) (q (q (w 0x319443b475d8d56 0x1aac34588550eba 0x1d76477824c8d57 0x1aac34584d710a9) (w 0x18c0a581768d17 0x1e7e0e785488d57 0x11123ffc21f061d 0x1a8c1e448158d8a)) (q (w 0x209e1fe818c8d47 0x180a41cc3cf078d 0x8dc186460385fa 0x219619387fc90ab) (w 0xe52437c0890321 0x2f7420c48778016 0x21ee02086108833 0xc02450c53313c5)))))) (q (q (q (q (q (w 0xff41dc48a987fa 0x157c1d489f6915f 0x232648984aa9183 0xee2465c4951501) (w 0x11041e648d38d7a 0x93246ac6a90316 0xe1c63548db92b2 0x1b142498491088a)) (q (w 0x93449f83530696 0x16f21c3c3810312 0x156246fc4f909e6 0xe1a471c1b50372) (w 0xff40c488df065e 0xe04126896b11c6 0x62c1e183b88313 0xc943d64387888a))) (q (q (w 0x12aa1e1cc570f1e 0x23340ae466d8cda 0x1a41f380aa82bb 0x237e06781768f1f) (w 0x9d2471c50f0bf5 0x12aa472c1cf03a6 0x15b423b48e98de2 0x24061ec866091f3)) (q (w 0x1b8a483c56b1371 0x1aa425146e383f6 0x19b61c0866c921f 0x183248bc89d0955) (w 0x116c34d49358eba 0x243c3ea493788ae 0xf5c1e9869a8fab 0xd4439a84a29283)))) (q (q (q (w 0x25661f489228e6b 0x25b627281e70a19 0x1eba474c8e90ab1 0x20ae046839b1056) (w 0x9d24bbc2e9102d 0x1e8213ac1c9038e 0x92c2c2497b832a 0x25fe10a85188b0b)) (q (w 0x1012187c285061d 0x10161cd83b90846 0x24d4304842b0bb1 0x164a211c6970e46) (w 0xea453c45d98d46 0x306060864a8d47 0x16523a6c74d08a5 0x53c0ba498784ca))) (q (q (w 0x266604183cc932f 0x26ee3dd8b890e81 0x32b43b981990f61 0x25d61328974937b) (w 0x22fa457c351115d 0x23f422143af875e 0x145c4a248bf8e6a 0x1f6e3ed88fd90a6)) (q (w 0x270e2ff842f083d 0x1ec24e7c38f0ac9 0x54c39b49d1932a 0x21324ecc7f1116e) (w 0x2e2c42945258a4a 0x28445b43db87b6 0x140328cc0909b 0x278e6178c5a80cb))))) (q (q (q (q (w 0xf2a4f4ca0d0b01 0x17742fe49ed87ba 0x1aec02242f785ee 0x27e6096817693e3) (w 0x3fa501c4ff14dd 0x9c410940ff8206 0x10c61db84308427 0x26ca032c1cd00c9)) (q (w 0x1e944bc49b38f4a 0x28466178aca9417 0x1b8a49dc33d1275 0xcf401c46e389ea) (w 0x20ae21d882a8073 0x2ea2b8c3330ae1 0xfb401c40bb8bce 0x1c0e2f387028073))) (q (q (w 0x2f444d689e91745 0x27a617487a6935b 0xf2250ac25f0dc5 0xdf441c4a199556) (w 0x286e09987929073 0x1eec3db8b9d11fd 0x330a50fc7ad0f7e 0xea41c94a21921e)) (q (w 0x28ae66888089453 0x27da25ac5db0969 0x32642cc4a3f8b0e 0x2e142bd88c10b3e) (w 0x584027817e8b33 0x323c0bc416182ce 0x245609e891482ff 0x171a520cc35045d)))) (q (q (q (w 0x229214dc4150536 0x1540b3437b86f6 0x214428b866c914b 0x6141e44517907a) (w 0x291e0bd87f09487 0x214c42b8889165d 0x292e4f487be9493 0x21e24bbc9770fd9)) (q (w 0x1efa529c7fd05d2 0x33252ac7b717d2 0x5840bc40cd81f6 0x29b61a882d682c3) (w 0x1076241841d0909 0x15a62af8a030ad1 0x15923d2c7a502b9 0x6943a84a6f94fa))) (q (q (w 0x29fa30bc6170f26 0xf644094a718722 0x13a44ed856894f3 0x66e2bd819a94f7) (w 0x48a34ac5dd0d29 0x1a542b44a7d8062 0x1d8c17987be94ff 0x2a361d3849e9503)) (q (w 0x1eea4cbc0cf132d 0x22a548c4871446 0x23bc30585c91396 0x14440654a9b849a) (w 0x41c17d845308a2 0x2d142438a9a8197 0x183c3df45118f6a 0x19ec48e889e9537)))))))) (q (q (q (q (q (q (q (w 0x2943c187af049a 0x2d142888a9b0f7a 0x144624387b51246 0x15ac12e8c4f00dd) (w 0x23bc343860d065a 0x17f2555c24d0d2e 0xb7c525860b0b92 0x2a441268aab11de)) (q (w 0x14443da8b45090e 0x169c30a45fd814a 0x25ac3dc87af0ce6 0x121c3dc8725049a) (w 0x1eec2fe87bd1246 0x1a044b345a78f6a 0x1ef42438a9a8c2b 0xcb2392c5fd0d03))) (q (q (w 0x9541328a9b8586 0x159426f82150b6a 0x1e9c189837d145e 0x1b1438486630d0e) (w 0x11e449187af049a 0x1c8c306856b0f7a 0x14442fe85a70d2e 0x169e24387b50f76)) (q (w 0xf0c2ff865b08a1 0x169c1fb83fd0b56 0x19dc392860b0b92 0x121c34b84790e46) (w 0x1ef43d389230f5e 0x14463da85110bfa 0x14442fe8acd0d01 0x1d7430545118f6a)))) (q (q (q (w 0x183451683128b4f 0x93433987230d8a 0x1c043d683fd0d2e 0x1ef449187af090e) (w 0x17f63da851109da 0x23022d3c5c90b4d 0x1ee444e850709be 0x17ec3ea84ab0a3e)) (q (w 0x136c1e788d1173a 0x121c38087ad0b4e 0x14443db89230f5e 0x1dc3a0465b8f6a) (w 0x1a061e783ef1586 0x1a9c340868312f1 0x1eb434b87230956 0x1edc2fe865b003e))) (q (q (w 0x121c3da89230a22 0x1a0646587a88cb7 0x1c9634b872318b9 0x17f43da8923003d) (w 0x1efc26f89cc8ebb 0xb040f288ff0a1a 0x1a04182889e8f7b 0x248c3d787bd0f4e)) (q (w 0x14443db8b450f06 0x1ed43dd84ab113a 0x2e742fe87250cb6 0x1446288875d0f5a) (w 0x196c2888a910f71 0xdf426f8a2e8a23 0x1a9c44e83c70a0e 0x1d1c36387568cb7))))) (q (q (q (q (w 0x1dc13386c68d03 0x1c961c083c884cf 0xade09482b70245 0x201c0988c130f15) (w 0x189c46a412f825e 0x1d7610f86d28263 0x1d1a3dec0590779 0x6743ad489f833a)) (q (w 0x1eec0ca879c91a3 0x1b6e36d859291ab 0x93425181311029 0x164a098c0830702) (w 0x28c13b459384ca 0x11843b14277848a 0x25cc00f48158f7e 0x28b62d28ac892f3))) (q (q (w 0xb945a0868d0c31 0x1ec32f468d85c2 0x3a46114a91843a 0xe741d285529557) (w 0x15062748540874b 0x28222a9c40908a1 0x1662556c409183a 0x1a1c54d459994ee)) (q (w 0x87c34b86590d22 0x146416186909537 0x2abe34b8687065a 0x2b1e3b081a70ee5) (w 0x2b1c0d581a30f25 0x2044270880e9593 0x2b6610f88a69597 0xf3256dcb4509b1)))) (q (q (q (w 0x1b744ad4add8d52 0xf3432f80450aa2 0x3032572c351121e 0x2b9e5be8bd103fe) (w 0x3ae31580eb0da5 0x1d5c28580df07c9 0x136c2c48859034a 0x21b206fc4a50f32)) (q (w 0x216449180df119a 0x1d6c0ce87ba81bf 0x227e44f87a690b3 0x1d2c3a187e50ebd) (w 0x5723a5c19d0ea6 0x1d2a3a9c19d0eaa 0x1d545a2848706c6 0x1a5c2cd474b833a))) (q (q (w 0x1d4c3a588588b37 0x1b523a5c06f116e 0x3f40c84755891a 0xaec0bd4aef810e) (w 0x366005806301b2 0x1352464c8c90b29 0x2f0c4174af3894a 0x13e4279883f10c6)) (q (w 0x218e03987ae905f 0x1b257dc94714a9 0x2222036c1d50686 0x994464811119be) (w 0x67c4294b018226 0x2c0458cc7bb161f 0x17fc21b83469603 0xbd4639443797de)))))) (q (q (q (q (q (w 0x2c7e4c084da85eb 0x14443cbc1950f2d 0x142c26d84d71302 0x1ed2595c7f100de) (w 0x41c59547978f2e 0x142c2a64b2f8116 0x290e52182ec8a9b 0x1e6429083510cb5)) (q (w 0x290c1c0879b1346 0x93425586c50d4e 0x1e74243878312f6 0x147c2dc879a8cb7) (w 0x196c1a685fb1346 0x2eec1e78433085a 0x1bc26b850b09b6 0x1fc40fa879d13aa))) (q (q (w 0x14541078b208cb7 0xde410885488f07 0xcb42c586088423 0xbbc1788b2c86f3) (w 0x2b0415385ce8b17 0x30f4304856d0aee 0x17a42f881fd0a52 0x172c3c687850f2a)) (q (w 0x1a5c3918717092e 0x162a2e7c045124a 0x1a5c39185cf08c6 0x125c2e5878d0f0a) (w 0x2b0622487a08b9f 0x249453a88f909c5 0x1a5c38b8be9008a 0x30f433386d70d62)))) (q (q (q (w 0x173c560845d08c6 0x1e5424684970932 0x1e4c3d085cb0f1a 0x125e30787a088c7) (w 0x2a7c24b446388c6 0x33142b0446388c6 0x2c3427785c2892f 0x52c042819089df)) (q (w 0x2f845ef8b7c8b9f 0x145662585148d63 0x14fe29f8b0b0c01 0x113237fc6ff138d) (w 0x143c440479391c6 0x143c14d4881889a 0x16f2440c44d1102 0x267c36b85d109c6))) (q (q (w 0x238e1c183810c3a 0x16a4211c7130845 0x2e042aa851915fe 0x18a425586f10ada) (w 0x108a389c8f908f2 0x1c442c8442395fe 0x155428c87130b52 0x12ac37889131702)) (q (w 0x23e421584790c52 0x16a62b689350746 0xe8c2d4836b1439 0xcb4330859105ca) (w 0x11e434784ab1226 0x15b449a88f90856 0x1aa42a883c68b53 0xf2c00a839a8e23))))) (q (q (q (q (w 0x11b405b84030c3a 0xdb438885b51352 0x20a43f4869b06ce 0x128c35e86a910ce) (w 0x93438484ab0de2 0x15b449a88f90856 0x5635a88170446 0xcdc1cf84e10dd1)) (q (w 0x12ac378858d002a 0x15b42118aff126a 0x9ac3f48269038a 0x25042dc401590ce) (w 0x108c1428967002a 0x1fa42d4871315fe 0x11e431488671052 0x15b449a88f90856))) (q (q (w 0x2e0200ac81710ea 0x11e4314801512aa 0x256426d4015902e 0xfe449f40b789ae) (w 0x5c409543378922 0xdb42f785308807 0x11b41e341fd83fa 0xffc07383868a63)) (q (w 0x82c0ff851a870f 0x101635a84048b1b 0x62a2d4c3270ed1 0x5ac4db45b9827a) (w 0x17be2e588f882d7 0x135c3bb88cd0e01 0x1c464878bb88d6b 0x135c389c4870c1d)))) (q (q (q (w 0x135a414c68b0f02 0x1ad43bb8829159a 0x78438887709053 0x135a4a0c7770ef6) (w 0xd244a084e9131a 0xfa44148409089a 0x1ad426d83cf1306 0x306449143e98eee)) (q (w 0x1ddc414c01f0d6b 0xb7c3008a129283 0x2324239851f12b3 0xf3c4a0868b050a) (w 0x37426b84db04ca 0x1dac1f4877d0322 0x1a2a4a0c769064a 0x1d8437988cb9196))) (q (q (w 0x4b40af814b0ee2 0xc943b587691282 0x289c4f64761864e 0x2374353851f04b2) (w 0x1b0c3bc84ab1192 0x25bc1ee83270ed2 0x1d8403880850e7a 0x19c23b0c3e90efa)) (q (w 0x11e45598899015a 0x1db43b286c30ef2 0xc943b585a90eea 0x64413280710ec2) (w 0x1d8433583e90efa 0x19ac3bb8b1e8ed7 0x1b0c2d449418ec2 0x19c4559877900ee))))))) (q (q (q (q (q (q (w 0x1d8433584510192 0x250439e826d0ed6 0x22a1f4c3e90efa 0x1ddc0ce873d18aa) (w 0x1c321f4c3e90ec6 0x11bc46d45a98762 0x172c142860f0de6 0x1c365d4868a88df)) (q (w 0x116c2678bbd078d 0xd4439a83b90ec3 0x1dae25186bd0d52 0x14cc3be83d9130d) (w 0x146c28f85f70f02 0x132c21f83008f03 0x2041a983ca8603 0x115c2658313133e))) (q (q (w 0x199a4a0c45b099e 0xc02244c4890916 0x29b44a083b9015e 0x2043b540af86a2) (w 0x2bc267843f1586 0x128c35486bd0d92 0xc062988318815f 0xf341c0896d1779)) (q (w 0x133433386451816 0x227418083d507a2 0x128c25586c90da2 0x1aa41a883f907fa) (w 0x1dd43b687650946 0x2e430844cf8ee6 0x2a4416482cb0d1a 0x28ac3b480dd03ca)))) (q (q (q (w 0x1d94192832708a2 0x198c1fb87750eda 0x1dcc65684790cee 0x1592267c4cf0ede) (w 0x11b410a877b0d06 0xf3412d837d0702 0x133c04081e706aa 0x1a5c35486630e46)) (q (w 0x22c20f3c4a308f2 0x113437f866b031e 0x79c057876f08a2 0x2b1c3ba87650a06) (w 0xfdc3ef8773195a 0x18410a86d2815f 0x1aa41e3837d08e2 0x364355418f8946))) (q (q (w 0x26ac1e7818e81b3 0x52c1928a2b0692 0x18c3b98cad010a 0xfdc2268ac70fbe) (w 0xf34238862a831f 0x79e14284a30d52 0xe043bd84e911c1 0x128c35483cd06fa)) (q (w 0x1c40f3868b06ab 0xd7433881490322 0x63c33584550692 0xc941938a2b0ed2) (w 0xfdc3b98cad158e 0x173a0c7c0af0ef2 0x324c1804115822a 0xd54040807b0ec2))))) (q (q (q (q (w 0xff434587750eca 0x128c35486970d9e 0x1a34631869083cf 0x1e040ed82c90656) (w 0x79c1a483530882 0x1db43b283251456 0x2bc3bc83ff0eea 0x1bf423c86770cc6)) (q (w 0x1dbc3b486970e2e 0x32b4563818f022a 0x1b4a057c7df0ee6 0xc620c7c21d0282) (w 0xc620f3c48b07a2 0x18442448313077e 0x110c16b801b0696 0x1aa435e86c91282))) (q (q (w 0x1a5c251818f0d9e 0x6c09f818c8037 0x97c1308578831f 0x2abc5c082650603) (w 0x1dec2b58565042a 0x24d4314837d06fe 0x1d9423c899d127e 0x2bc1928a2b091a)) (q (w 0x1dcc65683270ed2 0xd5603489aa815f 0xd241a887810ef1 0x3741fb8b330772) (w 0x9744a9832c87a3 0xfb42b5859f1706 0x12042438ab1126a 0x1bf438b86bd07a2)))) (q (q (q (w 0x11e434b84a30d1e 0xc9c3b4814d0eee 0x9444d043d1995a 0x15ac49a4251850a) (w 0x121c5588a5f07db 0xcac128868b15a6 0x19c4056889904ba 0x18a40c88071010e)) (q (w 0x1d9423c83d10cee 0x5343bb87750eda 0xf4665683270ed2 0x1a3c28f89590659) (w 0x1df413284791192 0x28ac1e8877d07b2 0x4540578771064a 0x32b456383270ede))) (q (q (w 0x19c208ac7df0ee6 0x11440c88413010e 0xa1428c43d18cd6 0xe44030868b042a) (w 0x2f045d2444194e2 0x99403280a10efa 0x1dec0028a9b04ba 0xf4404280630882)) (q (w 0x53408a83251456 0xc9c3b480af0ee2 0x1dcc3ef8cad158e 0xf465b3868a822b) (w 0x11063be80e30ff9 0x1a2a22ac50118d9 0x784345448b8b8e 0x133e3b3830883c3)))))) (q (q (q (q (q (w 0xfdc26f85ad0915 0x16b6543868a8a63 0x15622dcc0830b71 0x99a111c223070a) (w 0x2c24345426787ba 0x153400f84d68ab3 0xbe413986b08b8f 0x6542a6865a84e7)) (q (w 0xf0c3f8806f0f2e 0xcf45df8b1c8cb7 0x182c05285c9069a 0x2a7c34b872312e2) (w 0x1bc3cb87bb0a9a 0x171c32d40a58fe2 0x1bc3cb80a50cb7 0xe0452140a58fe2))) (q (q (w 0x1bc32d87f08ce3 0xcac393465b8f2e 0x117c1ebc3d70b2a 0x1bf43918a990a52) (w 0x1efc54f86970d0e 0x1ecc3d587a30f76 0x1e5c2e383c30cb6 0x29605287f100de)) (q (w 0xf5a2e3c51109ad 0xf5e34b86fd0a52 0xbbc17888d90bd5 0x1a6c57f865b865a) (w 0x1bfe46685c68d07 0x2963f881f50149 0x5061ea8141135d 0x1d8640889011025)))) (q (q (q (w 0x28f23b2c19d0ead 0x1cf2122c2450486 0x1d8a39ec7410332 0x1cf639e81a9033a) (w 0x1d8e27483e313c1 0x6d40db81b31279 0xff42e585bc8edb 0x1dc609e830a8edf)) (q (w 0x181e24985750c0d 0x1dce09d83830889 0xf221c3c137070d 0x177c4d14775946a) (w 0x23d434545df94c6 0x1dee27486948ef3 0xa8a208c4110d15 0xa3c34542a38b4a))) (q (q (w 0xa5614a868a851f 0x1a2a2eec5dd0d15 0x16fc34545c18b82 0x170e2e1868a8b7f) (w 0x1a2a2e2c5c50d15 0x16942f144e989d2 0x1e0645c868a8bc7 0x1a2a273c5a509cd)) (q (w 0x169415045b78b6e 0x107e2d2841e8543 0x1a2a204c4090d15 0x105c345440d881a) (w 0x105620a868a882f 0x1a2a14fc5a5053d 0xa6434545db8bb6 0x1c862d287208533))))) (q (q (q (q (w 0x13b2458c9730d15 0x16944c244ed8b4a 0x23364c7868a9173 0x1a2a47ac9f30d15) (w 0x1694526493d94c6 0x254e506868a9283 0x1a2a4acca510d15 0x2634345488f911e)) (q (w 0x25ce504868a92db 0x1a2a4c2c5a51599 0x2bac345498d95ea 0x268e533868a931f) (w 0x2a4a4d4c5a5149d 0x169456b49ab8b4a 0x27ce2d28aa693db 0x1a2a4cdc99b0d15))) (q (q (w 0x2b4c345488b9116 0x28365b4868a9413 0x1a2a4e6c9cd0d15 0x2d443454a139462) (w 0x28462d28a10943b 0x1a2a513c5a5156d 0x2e843454a319792 0x17962f2868a946b)) (q (w 0x1a2a4f0c9e10d15 0x2d8c345471d8e3a 0x1bb6376868a9487 0x1a2a526cc190d15) (w 0x277c34544b38966 0x293e62c868a93bf 0x1c0a528cb3b0d15 0x32c434547038b4a)))) (q (q (q (w 0x27ae4f5868a94bf 0x10c2461c8c30d15 0x169438d44318b4a 0x7e00f868a8e37) (w 0x1a2a394c7290d15 0x21f43454927924e 0x1cb6396868a90fb 0xae22ddc5bb0d15)) (q (w 0x327c34542b98b4a 0x10662d2841894c7 0x22fa533cbab0d15 0xbdc34548bf8b4a) (w 0x26b64d6868a85ef 0x1a2a4e1c5a51385 0x12d434547c98f92 0x29d6581868a896b))) (q (q (w 0x1a2a20ec5a50839 0x29ec345497992f2 0x1a5634a868a94f7 0x1a2a2fec5a50bf9) (w 0xa6c3454a7194e2 0x29fe53f868a8537 0x1a2a2a0c5410d15 0x169441744ef89de)) (q (w 0x2a1e556868a905f 0x1a2a2a9c5530d15 0x1f1c34548819102 0x130e261868a8f8f) (w 0x1a2a35ac6b50d15 0x16942d448299052 0x9ce139868a8b4b 0x1a2a2d4cc7f0d15))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c34540a5814a 0x177e2ef868a8ec7 0x1802345c77b0d15 0x13845a5477b8196) (w 0x24b60e6892c9527 0x2a6641e845d1091 0x59e5a7816702f5 0x11ca54fc1ab015d)) (q (w 0x2ab61738aa7850a 0x1ffa557c77d0ffa 0x1fc0c547ff850a 0x2b060998826956f) (w 0x26ae1a0838b1355 0x172c4db8a8d0c11 0x2b1e4f88b04951b 0x64405180631539))) (q (q (w 0x2b4e0678122959b 0xb7c56bc25d0b35 0x9942b28c8695d7 0x24a405083bb00a6) (w 0x121c6408a9d010a 0x1ff41e78bbb09ae 0x1fdc2a684db07de 0x6543d381a30ed2)) (q (w 0x69c3fa81a50e8e 0x1a1a575caeb0f12 0x31a43f68827124e 0x6441e18325025a) (w 0xd400e811f148a 0x10b421987fd15d6 0xb7c26d8bbb07de 0x15343f984d7090e)))) (q (q (q (w 0x6543d381a30ed2 0x69c3fa81a50e8e 0x232a00ec7f70f12 0x2eec4be88010c1e) (w 0x135c24383250fda 0x6543d3854d0fe6 0x69c3fa81a50e8e 0x7600e87f70f12)) (q (w 0x7a2201c40309a9 0x7a2090c121153a 0x100c090816d159a 0x100e00e80a300c6) (w 0x33c3e08aef03d1 0x48400e806302da 0xf92090c01d00c6 0x743fb8121190a))) (q (q (w 0x90c19283208243 0xf0c36a88008f13 0x121c1d88101086e 0x743fb817b0322) (w 0x2a740944927879e 0x7a43c489270296 0x31543fa812b01aa 0x1fdc20181210142)) (q (w 0x21c3e04121803a 0x31540f44403810a 0x100c00e87f70f13 0x74090812b019e) (w 0x28c4168c308243 0x2bbc3e049278142 0x2a7409180cf02da 0x2c724bec01d00c6))))) (q (q (q (q (w 0x1e22566c0d702e2 0x25f600e87f712fa 0x2bae00e87f718a9 0x5d457ac2430641) (w 0x52c0508325140e 0x2bac0f48a9d010a 0x48408e897d003a 0x1b6c40c8b36940f)) (q (w 0x173c0c8814d1652 0xf945a487fd03d2 0x97410383cf105a 0xb7c3fb80a10146) (w 0x35c15b897d0242 0x48600e8a070246 0x1fdc09084030f11 0x745038123019e))) (q (q (w 0x100c07b8b728243 0x740e9830303d2 0x100c07b81248db7 0x3540ba82b503d2) (w 0x1b6e00e86db1692 0x7436d8b3503d1 0x48404b80350062 0x15b41c085568db7)) (q (w 0x246c2cf87fb0ffa 0xbf409245578496 0x339c3f985571692 0x23c40ba81771562) (w 0x21459a80f7019e 0x1fdc36d81e90806 0xd40188037003a 0x25c04d809d00e2)))) (q (q (q (w 0x743fb8c550242 0x2d1404f84dc8137 0xec4053409f806e 0x176c5a483470486) (w 0x1fdc2e184ef057a 0x1ae45824403961a 0x17fc4008465136e 0x1fcc5d78403144e)) (q (w 0x1aac03184871562 0x40454e80f70786 0x64406e811f0236 0x1fdc4b481e9166a) (w 0xd40188037003a 0x2bac3fa809b0242 0x46c6238a9c823f 0xc400e8b350322))) (q (q (w 0x7a408f809b0242 0x135c3fa409b95d6 0x26c3a3811f835a 0x15b41c085d88243) (w 0x4ac16f859a83d3 0x1ff426d837704da 0x6b43fa815d168a 0x26c3a3801d0fee)) (q (w 0x147c46441218242 0x28843fc851b04db 0x114c3fe83c307ba 0x6b413187f502ba) (w 0x2a743fb8029004e 0x1f0404d874700ee 0xa600e8121019e 0xa40c8816f023d)))))) (q (q (q (q (q (w 0x48404d8747153a 0x1bf449c4029803a 0x1642b286970ad6 0x183c49e411f80ae) (w 0x262c21b84871002 0x64408e84d709b6 0x106c51087f9023e 0x48406780d70786)) (q (w 0x1fec0a588f700ee 0x1fd40ae87fd098e 0x1fb400e87f7035a 0x47e04d8747064a) (w 0x135c26d88c51689 0x6b43fa811f0202 0x26c3a3801d0fee 0x198c23c40298052))) (q (q (w 0x26c014889e823f 0x26e56681228053 0x2d141f581a90e8d 0x743fb84d709b6) (w 0x1fd200ec0290ed2 0xa43b4801d0356 0xa6252801e803b 0x2022090c12d0de5)) (q (w 0x1bda0b7c78b034e 0x26843d443eb94ba 0x286c41e44039836 0x1e84099884888cb) (w 0x9bc03380aa898f 0x13be22e870a89bb 0x722abc67708f1 0x4245af45d9864e)))) (q (q (q (w 0x1ae644287768d57 0x1e6236dc1e30595 0x12ca37bc84f034e 0x1d1e50683d10186) (w 0xfee1fd842b0b79 0xd3e1b5834f0a0d 0xa7a3b4c57b0779 0x2494022429f855e)) (q (w 0x1f062ab82ca8f13 0x4600881ad0fa1 0x123a3f6cbad0b69 0x204c3ce87fd0c2a) (w 0x18564a58856891f 0x1b8a3f9c3fd11b5 0x28b445047f988be 0x56c0af87c49003))) (q (q (w 0x125624a88a8910b 0x98c2d183ef181d 0x7540e881d704ba 0x99443084ff09fa) (w 0x89611b822489fb 0x168e27f84fb0ac1 0x8542d1821f10b9 0x2104406813d0da6)) (q (w 0x7440ea8327173e 0x1c522d1c32303ae 0x7440eb82df1222 0x13f42cd471583aa) (w 0x168e2d187158e2a 0x1352420c4a517b5 0x40c0944861879e 0xb7c3eb889f8062))))) (q (q (q (q (w 0xc8c0bf832d017e 0xd0c19f81990eee 0x1c540eb84fd068a 0xebc24086970d0e) (w 0x7542d1848315be 0xebc19387b4875f 0xc840bd43af8e2a 0x75419387970646)) (q (w 0x14c1d747b583ae 0x1c542d184830f6a 0xb7c0188c38875f 0x1f5c0cc832d0eee) (w 0x1ac0a68151173e 0xcfc0eb806d02da 0xd141a181d503a2 0x186459285c080d7))) (q (q (w 0xbc413d821d042e 0x18ac3698013054e 0x54440687d7065a 0x140419f84fb02ae) (w 0x1f4c27883450686 0x1b609684fd103e 0x1b40e8c3270f2d 0x1a1c38a85a310d2)) (q (w 0x55c190406d8d2e 0x1b44e586b9147a 0x168c1a2850100d6 0x1c540ea81d709fa) (w 0x1e5a035c6970d0e 0xebc035815f02aa 0x1c540e884a50b46 0xc94292406b8b46)))) (q (q (q (w 0xc9c292406d80d6 0x217454d81d18fee 0x13ec59f825d16c2 0x1b4406806b09fe) (w 0xa140e841d783aa 0x1a42035c06b0cb2 0x310428c41d183b6 0x2a54035885c867f)) (q (w 0x9ec32c406b901a 0xd0e035880d0f92 0x21743e4827b067d 0x75c27d806b0686) (w 0x1ae036880d03aa 0x1f42036c25d0d85 0x27c422141d599c2 0x75e3d687bf08ba))) (q (q (w 0x14e029805d02ed 0x2dba19fc8d30945 0x14c3f8434389d2 0x1141428bd2868b) (w 0x1c7c36687c509c2 0x13c623d8bae875f 0x315227dc41f003d 0x12a427d44fd80d6)) (q (w 0x1ac2cc44ff8682 0xd1e03583468a03 0x24f2292c06b1305 0x1ac007459980d6) (w 0x36035800c801f 0x2612004c06b0011 0x1ac55845a380d6 0x1c56035888a8d73))))))) (q (q (q (q (q (q (w 0x1faa3bbc06b15d9 0x1ac1f2479780d6 0x1ed60358b1087cb 0x2ce23e4c06b1769) (w 0x1ac4c047d380d6 0x1fae0358afc8faf 0x21f23fbc06b16d5 0x1ac491480d80d6)) (q (w 0x21760358b44903f 0x298a416c06b1059 0x1ac380486980d6 0x576035815c8e03) (w 0x2f8243ec06b192d 0x1ac1bd488b80d6 0x1ac603586b086f7 0x2da450c06b15b5))) (q (q (w 0x1ac21b40b780d6 0x1536035854c886f 0x20a20f0c06b03c1 0x1ac35a482980d6) (w 0x177e03585de8d6b 0x249a139c06b04e5 0x1ac04f48a980d6 0x1ae035809a813f)) (q (w 0x27d204dc92d0a8d 0x3c41cd45478c72 0xbb45de83bf11a7 0x1af426683d5031a) (w 0xf2a1dfc4a30d92 0x87c47443d58eea 0x1dd640183350662 0x266446dc3250f55)))) (q (q (q (w 0xcbc25187750d52 0xcd44b047758662 0x243c4cc48f18666 0x236c488c331065e) (w 0x14040e98b6091b7 0x256438e83470af6 0x236c3ba882309d2 0x206c365878c9237)) (q (w 0x31c4b688cd02fa 0x17941a3829d017a 0x74c11e823f0a02 0xfac5738b61042a) (w 0x13a416083310ef2 0x1dd441188db1006 0x2dbc486835e82fb 0x13a42f281ef0f2e))) (q (q (w 0x111a0f7c57d0af6 0x103440e881b091a 0x2ae42cb82bf1462 0x263c0f781cf0bbe) (w 0xccc198817d0ad6 0x1dd441184e90582 0x1e24478417d9236 0xc94401417d82fa)) (q (w 0x5f648887ab02fa 0xcbc19a89170a19 0x5f60be882103ca 0x20720f7c9110f55) (w 0x1a9c43f83c7178e 0x2094198832f0956 0xfb44d1417d82fa 0xafe2068a74847f))))) (q (q (q (q (w 0x5f60be83270fdd 0x7ba197c1d30d6d 0x2d342b4417d82fa 0x122c52182b3062a) (w 0x1444782050b7e 0x1c340f884e9000e 0x16ec1f1871483df 0x13a419e89731462)) (q (w 0x2a2420d42b3911e 0x1c01581ef0566 0xd0c0f7c70d03e2 0x13a416a848a8567) (w 0xb544b943318e1a 0xcce159870d09d2 0xcc419982ad0835 0xab600582b30e1a))) (q (q (w 0x122c1a387b513f9 0x13a429c8a7f05aa 0xcbc2f24205840a 0x1c34274820505aa) (w 0x81615682b3111e 0xa664b982990375 0xa641028b4d14a1 0x1c340f782b3055a)) (q (w 0x18042cc41ef89d2 0x2e141a38a83059e 0x2aec2cc420589d2 0x2c527841b040a) (w 0xd1c1b88357072a 0x7bc2748b8514a2 0x7342a489e0840b 0x25b426b42998b0e)))) (q (q (q (w 0x134a102c4e9040a 0xab627488c10b5a 0x1c72159c4e91461 0x284c1598763062a) (w 0x13a419e834112e6 0xace10282ad0aba 0x13a40e7828f1571 0x15a40f6829c859f)) (q (w 0xb3e2748a67059e 0xacc15689d3068d 0xc8c005822e85ab 0x7fc22a8ab9149e) (w 0xd5c50987c91336 0x13a419d8a8306e2 0xab4120855d03de 0x7be16a82b3040a))) (q (q (w 0x167a0ffc9db03e5 0x15ac3364205905a 0xab62f083468483 0x1cf2159c38b068d) (w 0x26f416ac08b09fa 0x34e20580d2862b 0xcbe257842d08a1 0xd1a198c4e90bc9)) (q (w 0x2a1c2cc433394b2 0xcd6274800b082a 0xb3e14e879f059d 0xb3c2f281cf1939) (w 0x1024199833b075a 0x2a2419a84e91486 0xcce2a98332859f 0x22ac1d68cb7059d)))))) (q (q (q (q (q (w 0xcd419984e90af6 0xc8452342cf9512 0x2a14523434383de 0xc9c1a1828f0b82) (w 0x268c0288979059e 0x16c02f822b045a 0xd045448335037a 0x7bc2748333170a)) (q (w 0xe3c34a8a7a80a3 0x14602884e90666 0xa540f981cd1481 0x27ac440848b14ce) (w 0x1440de84150536 0x13a41998b851512 0x1ec30840518966 0x1eea02fc17d0102))) (q (q (w 0x17242e0428f864a 0x12ec349429584f6 0x300418984450082 0xff422f8459133e) (w 0x21ec35f404182fa 0x267c23483cd088a 0x2fdc3ec42cf82fa 0x283a199c1b30372)) (q (w 0xd74386433582fa 0x225a015ca890056 0x8340924343921e 0x2352106c0cf1136) (w 0x1d6a0adc15102b6 0x64c42983718a9a 0x64e3ce87bb032e 0x170a0cbc4a510a5)))) (q (q (q (w 0x121c25980c30b4e 0x30e20b815b0902 0x12042438239103d 0x120211cc41702b6) (w 0xeb620b815b18ba 0x43c35c8bcf0111 0x2f40df81911956 0x93447783ad0b86)) (q (w 0x105c240800b000e 0x2f611c885302b6 0x1eec0c984a5161d 0x56c24080bd0473) (w 0x8e424040bd882e 0xdc211cc41702b6 0xdc63ce810f034a 0x13a425586a709a1))) (q (q (w 0x64403888f5072e 0x12944298cab01ee 0x12040058371094e 0x56c20b848506fa) (w 0x2f406188370472 0x67c4208852817b 0x22ca061c7bb0326 0x3ec228411f823e)) (q (w 0x30e19280c28473 0x64c66c819702f1 0x56c06180bf064a 0xdc601a8122832f) (w 0x1df446880bf018a 0x2fe06187bb0332 0x30e0cb831d0325 0x30c645831f0325))))) (q (q (q (q (w 0x2fe1928197017e 0x30e3dd81990ef9 0x120a035c09f00d5 0x5dc124806b15be) (w 0x192c06784a502f2 0x30c0ad8193094a 0xd1a035c7bb161e 0x1ae424089ab081e)) (q (w 0x30e1958250813f 0x5f40c880711132 0x65e47988368327 0x217c3f080ad0325) (w 0x93433d881308f2 0x2f405f8045119e 0x21940ad806b01ee 0xc9c035415b80d6))) (q (q (w 0x374220819680d7 0x204c0ad806b155e 0x1ff2035c0bd017e 0x4cc24740bd954e) (w 0x214c5b983050f3a 0x2f416f8a530cca 0x211c41b83fd01ee 0xc9440940bd80d6)) (q (w 0x232c3ce40bd817a 0xc94409806b108e 0x1c27e8088817f 0x294c164415b8016) (w 0x13a43e381db03fe 0x115c0fe41978ffa 0x1a7439a82c906fe 0x217c436823309a2)))) (q (q (q (w 0x12ac44e84a30d52 0x5f43fe8045119e 0xd2426f8b6e83fb 0x21cc65184b11696) (w 0x1bc446781fd032e 0x128c25580450d52 0x644038815b10a6 0x211c0038325017e)) (q (w 0x2f441b80f700d6 0x2fc0998966817b 0x1ff403588470f3a 0x5041df40bf9026) (w 0xfe421f83d503ce 0x128c35480f10036 0x2fc27e885302fa 0x1c4044824d0cf6))) (q (q (w 0x1b3c19281911026 0x2b400580070d2e 0x1ac423885f0fc2 0x2f43fe883701ee) (w 0x233c0c9872c8037 0x93402284790cf6 0x2b419288130113 0x1ff407b885f0fc2)) (q (w 0xf5200dc3270036 0x214a05ec4a30d52 0x1ac24388ad09ae 0x171205fc01b0292) (w 0x256c30584df0b92 0x18b4439854110da 0x12ac39186c9113a 0x20dc56086970946)))))))) (q (q (q (q (q (q (q (w 0x31c0968847148a 0x1c0ac88130192 0x6c0a4879d00d6 0x6e05f83270ffa) (w 0x6a442984fd0eb5 0x1ae00d877d0356 0x6c3be81a30f39 0xf3c05e401b80d6)) (q (w 0x2f607d855880d7 0x209a05fc0f916e5 0xddc26d40c7890e 0xee44d820d0076) (w 0x332099c7d709b5 0x5f44a14141882a 0x56e0be874482b3 0x1872001c17d0005))) (q (q (w 0x5f430f419782fa 0x79e0be86988353 0x1a6a0fec17d0ccd 0x5f419c41ff82fa) (w 0xce60be8610841b 0x23621cbc17d093d 0x5f45a143ad82fa 0xfae0be8ace87c7)) (q (w 0x70a0efc17d03bd 0x5f437c41c382fa 0x103e0be8bfa87f3 0x392220c17d1409) (w 0x5f43b340e582fa 0x11560be85d2888f 0x32420a3c17d028d 0x5f40a1445782fa)))) (q (q (q (w 0x11a60be87e48287 0x119a242c17d1131 0x5f449b446782fa 0x3ae0be80ea891f) (w 0x238a24fc17d0b15 0x5f40c744b182fa 0x133e0be84ce831f 0x1a0a244c17d0911)) (q (w 0x5f432d44d182fa 0x5f60be8a8c89a7 0x1ff41198b2308f1 0x214c0cf828e8a93) (w 0x4be0c0812e851f 0x2eba2aec4c9153d 0x74c12244fb89f6 0x162e0c0874a848b))) (q (q (w 0x165e45b875300dd 0x1faa2d3c4110901 0x16ac16345bb82aa 0xcb2163c2e90bea) (w 0x26c419645ab97e2 0x1efc40a8a810e4e 0xc2a2dfc6970d0e 0x214a2e1c309008e)) (q (w 0x235442c819f09fa 0x13a451a45c58f76 0x177e2748a428ba7 0x4aa308c0f71635) (w 0x1784358461d85fe 0x110230fc9e518be 0x1af43d18a4b0892 0x1d54251873b0d52))))) (q (q (q (q (w 0x2b4a220c35108ba 0x1ab41f0464b81ee 0x132c413420d841a 0xd4456e84a28cb7) (w 0x119e1b684668ccf 0xd1a282c5050b61 0xc415b466d8af6 0x147c4484683820a)) (q (w 0x1a4e25188c90d52 0x16c419c84f90c31 0x6d41428217043a 0x1d240d0878a8d33) (w 0x85c10e84468d37 0x11e4314830b0da6 0x1ade00f84d88d5b 0x1afe3d081a10ebd))) (q (q (w 0x6863ac81a10f35 0x2ae2365cb790f81 0x27cc01446f989d2 0x118c3ce402990ba) (w 0x2024360883c88c7 0x1cca360c3190f62 0xb4c22840e581ca 0x1d7442840db81b6)) (q (w 0x186422a80e48e2b 0x87410b81dd03c6 0x11e4331825704b2 0xce082803281cb) (w 0x202239dc38d0fd5 0x107a08fc851023e 0x114c01189c905a6 0x64430b814d000e)))) (q (q (q (w 0xa72169c10d16fe 0x1d42166c2cd18e6 0x32bc03b818d17c6 0xf3c48483da80ef) (w 0x17e400480770796 0xd1c2db85e505fe 0x16de1fb84a30d52 0xf3c1ed837d0ed1)) (q (w 0x13ac03b83cb079a 0x48c0b685b70b82 0x27241fb82b70252 0x8c25186a9059a) (w 0x4b4003834906ba 0x154c1a3801f0c2e 0x6b442740778c46 0x1dc22942cd8eae))) (q (q (w 0xc9c30b814d05a6 0x4345bf8191064a 0x135c559870080ef 0x2b5c05042d38c46) (w 0x4a406d816d05be 0xc40c8800714fa 0x4345bf82d300ee 0xc31880f480ef)) (q (w 0xb9443386ac81eb 0xed4050416d85d2 0x217426b42d38152 0x1cfa2dbc7df06bb) (w 0x1a6a2fcca2b0ffe 0x16da0d0c1a10ffe 0xfa409981a11516 0xc9c00e80770bf2)))))) (q (q (q (q (q (w 0x940c8812d064a 0xd6445041a1821a 0x140a684531652 0x1dc3ef8163021a) (w 0x140d088e10322 0x941928ab309da 0xd541ca45b7821a 0x5341aac4531652)) (q (w 0x23842db81331592 0x940c883250342 0x1dc086800509da 0x141aa41a19566) (w 0x4cc03b8ac9029a 0xd5608680870322 0x8bc2b2875d0e7d 0xd041d982d3048a))) (q (q (w 0x9165158ac907e2 0x9122dbc4091391 0xd1c03480a3105a 0x2ad401183590b6e) (w 0x2b240a6801f06aa 0xc940c88133025a 0x1dc0868005010e 0x20a426b40238342)) (q (w 0x8c03b87df0342 0x1f7c0d086b6810f 0x12cc04380770046 0x1c1a011c10d0342) (w 0x19c1a3800906b2 0x136c45b400980d2 0x26f203ac02300ea 0x8c03a807789b6)))) (q (q (q (w 0x1de011807680eb 0x135442e81710065 0x48c06b80088067 0x22dc01886830252) (w 0x1d403b81050066 0x136c3f840098046 0x213a004c0230012 0x2414404403399be)) (q (w 0x22dc1ae806e80eb 0x1de00483770046 0xc44de84fd0115 0x1eea03bc02300ee) (w 0x8c16a408795f6 0x217427d844e821b 0x1c06b84d7094a 0x1dc08681050246))) (q (q (w 0x1c086810501b6 0x15944c440db80ee 0x1a8c1e78661021b 0x81c43e825d0766) (w 0xd1c16986830252 0x20b42e280250c46 0x1dc082812301ae 0x22dc00487f1137a)) (q (w 0x2622004c02301b6 0x8e3f88a730bde 0x96209815108fd 0x240128bc503a9) (w 0xcac07240258fe2 0x60c3058aa70556 0x1a5c3158723030a 0x1f3c42587b1050a))))) (q (q (q (q (w 0x14d4534407780ea 0x97458b86c30066 0x20b405180ab00e2 0x1fc400481d500c6) (w 0xb0445b89bd006e 0x16541a4896481b7 0x2ac038825d0796 0x285c01940e58146)) (q (w 0x11e433186c304b2 0x1c44bf8060820b 0x1fc40318265020a 0x3941ba836f116e) (w 0x1aa406d8cd907b2 0x1dc34b84a30dfa 0x7540318075050a 0x26f401b87f10012))) (q (q (w 0x1cbc08f4077916e 0x1374038825d0aca 0x28c055823b048e 0x2314006835705f6) (w 0xbd457084530252 0x121c03b801d020e 0x1ae401b8063094e 0x944bc88b7137a)) (q (w 0x1fc400481d502aa 0x33c5e786b880ef 0x9403b80db81f6 0x9645b87f1137a) (w 0x1cdc0bd80d515e9 0x11ec226407780c6 0x28c050836f00ee 0xe346388347006e)))) (q (q (q (w 0x1fc44de806300b2 0xabc0bf40e5916e 0x104c06680db02f2 0x2407281d5019e) (w 0x36e45b87f1137a 0x36c0aa815103a9 0x9600487f1004a 0x153403740db91ee)) (q (w 0x9601280db01cb 0x1afa06dc10911e5 0x1ad41f285a50c1e 0x136c24384a1016e) (w 0x4044c883e909ae 0x1bcc3a3410588a2 0xc9c44281c1003a 0x24082812d02be))) (q (q (w 0x1bcc00e410581b6 0x4b419388850213 0x4ce08284110012 0x71c0d2854d181d) (w 0x2437d81cb0392 0xdbc3bb415181b6 0x64402c845309b6 0xf9426d41718202)) (q (w 0x23dc0a8817102c6 0x41608284070266 0x4ce1e6834914c1 0x1fac4708a83075d) (w 0x128c354813306fa 0x114403883f70376 0x7408a866b0322 0x70419381ab0e8e))))))) (q (q (q (q (q (w 0x41406d80090fa2 0x24c404d4133804a 0x4a41ed895f125e 0xd5c1b983cb09da) (w 0x298445c86a90692 0x101c3f58af90946 0x11442e7807100b2 0x40419384b30322)) (q (w 0x173c06e8aac8137 0x13aa0a8c1150fbe 0x29c425384a9101a 0x740a885a70e8e) (w 0x4cc04d8a2b064e 0x1f4204dc025020a 0x4040c880850c6a 0x2404d8ac90c2e))) (q (q (w 0x26e012810501b6 0x57c0a68635129d 0x9406d81050136 0x291456440258012) (w 0x26e01281650192 0x1f4423286f30ab1 0x36e56481010012 0x69c3c287950325)) (q (w 0x11e439686290cee 0x7406d8635015a 0x94004809b064e 0x26e564810102de) (w 0x15ac34b849b0dbd 0x28c01b8347077a 0x1d740d3879a81b7 0x23141a383b30aca)))) (q (q (q (w 0x4842a9801f01b6 0xc9c00e816f004a 0x16c027805d025a 0x185c04d80850322) (w 0x1c52082cac90202 0x23141a383b30aca 0x94379801f01b6 0x1740968327003a)) (q (w 0x2140c8805b009e 0x2b2408086170136 0x154a027c16f020a 0x74096804f0de6) (w 0x26c04283270322 0x2b240b786170202 0x102427489c6809f 0x2bc1738aa70e3a))) (q (q (w 0x742e780dd0202 0x20f4404833d064e 0x1aac48587d080bb 0x94004805d0137) (w 0x8ec032405d809e 0x18c08080610462 0x26c0a585cf010a 0x94004805d0726)) (q (w 0x64a02ec341009e 0x1f1438f87ff027e 0x10243e686850362 0x19dc31484510816) (w 0x196012800908f2 0x70438f87ff0e39 0x194096814911ae 0x13c193801d0012))))) (q (w 0x4042ae8b6c80cb 0x147c34486e48137 0x1c6c2fd8c0d0d2e 0x72c2b183030ad6) (w 0x102c21781c1037a 0x48c0928a45006a 0xc9c004855301ae 0x2be04d8341072a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(4,1761415),(6,98967590600843),(7,98967590600851),(8,1008886590544625798),(10,9150639005135377670199),(13,131952066846832),(14,1490998),(15,121510666362994),(17,554663636600314717209503883377),(18,14698602682),(20,8302030248548144652445),(21,1058472920454586482),(25,126458870874214),(28,8892249488366194991249),(29,557138003234192182383771517062),(32,3858483556694910338239653052797115670122872838),(34,420),(39,1008924526514528412),(40,1058472920454709362),(41,990903528989032587),(46,67707778957739914773536864),(47,213857293451279),(50,579423646164515708567563714698),(53,517489162924478601401691422734),(54,97313691721742),(55,10604478608),(57,119856431841311),(58,123157785854010),(59,544749838867033953119581118603),(67,931005871798895143896989761566),(68,35726227671177466941813045693599989778),(69,10604478616),(70,12618090910408166268998),(77,8043748777478558138465),(79,581898015048859899945064489075),(82,10604478578),(87,39050494473854097890081514810198016097),(91,16175079643),(93,1035928528602734689),(94,118207768846450),(95,828762947287457939),(96,120960977133715),(97,11585951457399961739313),(99,995358745675096090),(101,9187528014428556943513),(102,64987511238522682488291475),(105,64987621918987124745617555),(108,544757696220778661555605741707),(111,9187514500331542896742),(112,963870386419859479),(114,123709756260508),(117,450392402021376026),(122,212935963733464875089856118790),(127,824242854582894622),(132,100063276130330),(133,118211795673235),(134,8707872120169523560554),(135,131956428996720),(136,544997684231667760),(137,136354475524216),(138,15033630744),(143,8634085135073625374734),(147,7416419864085382987921),(151,981886983817388059),(152,481935193746432026),(160,64986330538815023928729714),(161,143611321533501596293037899782),(163,222846737750257574251306500102),(172,32342455257716895141478406),(173,14942407690241203429452),(174,16175079581),(176,544759510679549846363074363538),(177,10470228112),(179,544759510679549846363074297994),(181,1711434386572025883),(182,9149850804277725052934),(183,123157785837626),(185,15100420203),(190,7707615265637448918256859648426012),(196,517972787127312415),(197,1288046537603203086),(198,50583642456090),(199,247617327702812494700218900514),(201,4828538781645542729975934756489438383936126994),(203,1823976541990764550),(205,9187564045424129581225),(212,1841990940500246534),(216,80273610948643),(221,91819019944070),(222,94018043199622),(223,98416425255046),(224,124804368777350),(225,282282671486142928212136951842),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(232,11207573546),(234,1008893187748610182),(235,74961296734192629461532694),(236,194621209362531),(239,31133529438102815655477258),(240,8634089656823047585906),(243,1824012830304206920),(244,4169446095851635474446),(245,2312447264809442618846977190068263),(247,1058472921126355058),(249,100066833784966),(250,132506251935900),(254,1747451636638908488),(255,1837523629186318408),(258,1085497266796888209),(262,277328795487568756363026300944),(264,136355549880457),(265,8892371075658583056529),(273,1630361895557357579),(274,10994750418568285085706),(279,102266125508746),(281,1080990366620844071),(284,118211594100883),(287,1058472919581999196),(288,130299309285418),(294,416),(295,8892389092256384262289),(296,94912114339020486635610161),(298,166033839439910),(307,508963388580618257),(310,128100688592944),(313,9187564043225106022514),(314,1080961227147001990),(315,8855374001421467893896),(316,126454441230353),(325,36272091640008663909163026),(326,11289920815357093109778),(327,131956429250672),(329,1035927979517337616),(330,124252666609715),(331,39216688545572550453213186462703657100),(332,5030631864561997070001467347763314),(333,1017931725836279922),(334,837769598330101906),(335,851282596369686643),(336,819754100241612915),(337,837768498751094899),(342,1121531011081502901),(345,1058466323184050376),(347,99516071198856),(348,1121528813870276723),(351,1121520566727778418),(355,931024605758256128664122351638),(358,126458870759526),(359,2121223767992764310939437550431490912765405526086788464646),(360,1035949424961577160),(363,1540279456911474758),(369,517972787932479526),(374,1558296054712582170),(378,6752323568832181616776),(379,9187564043223428407410),(380,1121528813870252205),(384,33853944816841031007215650),(391,517946396431958042),(393,1558296054712647754),(394,1294488),(396,1585320401323098192),(407,8265136760400725508246),(408,9150643533478043730034),(409,196828017123363),(410,247614305093047990154204168202),(411,58829979705429),(412,1751918947952836614),(415,47834259308566),(417,5369282591),(418,8265132248550935265419),(419,14228750536),(422,1121530463741853896),(423,13208332681419567013961),(430,15101132957),(440,761192459732680849),(444,14020966711679276359736),(445,4787223137138765071650748412035208),(451,104584702257691367991140371),(452,12175328519691929477130),(459,247617025508246573941046968348),(461,1540279456911376406),(463,1630361895557636173),(466,1630361895557537869),(470,34156176172663297475412002),(476,1540278906820018198),(477,16108069005),(479,2028481148239097821215543657775130),(481,1753174),(482,1396182408629731369),(483,183623811153990),(484,183623811153934),(486,183623408467982),(488,1017933926738837618),(490,6774572423133787505701352387002382),(491,66528037503049),(497,14942272545964605792262),(498,123709286916241),(500,123709487775768),(501,36574323090422466678685730),(502,1941596),(508,33853944816845430664527916),(509,517967839459205205),(513,767579045237236939775961128998),(514,1010262439420710375717817466898),(516,118211795902578),(518,120410819158130),(519,62476170260689333168994633920605913122),(520,120410953375858),(522,118211661160562),(523,120410684416114),(524,8486484175187554664563),(526,8080637785666051260531),(527,981901281160478835),(529,297140067983800887304455069730),(536,1067473522573025395),(538,128657894015082),(539,1121511219872071829),(540,9003002017000365203609),(544,41209759659105882884724862851499032631),(545,1540279456911474710),(546,1558295504352788506),(547,247605841542286926641138581510),(548,66528171720760),(554,14351832620417824284678),(555,14942272559708702466054),(561,1117024659453141020),(563,297137347421005832385009909784),(564,4464621027577360351266),(567,544998782937817143),(569,30790016974870),(570,66528238829624),(571,950380),(572,432),(578,1072086299343593208859802615822),(580,14315123814493904920648),(581,124258908258418),(583,15052993577442018517068),(586,12765664862997775097882),(587,1080993118353334442),(591,940871004143085929498698784802),(593,428),(597,424),(598,846853145309220565352855535686),(600,19109721492803252088451594549830238214),(602,9187518997333362139250),(603,7785422939),(604,1585320400987529296),(605,183624683593798),(606,1504264404458881038),(607,9187559539075186098344),(608,1504258906229653535),(609,121510330515570),(610,12618090908207934595091),(611,9150566931048664883227),(615,6368924221388166768519781139169286),(616,517290348698303259408368707382877645864994),(617,7708226869975078991171395145564194),(625,194620672491619),(626,194621209395299),(627,15705333875),(628,129208120270962),(629,15705358563),(630,15436898419),(631,4464621029226963460152),(632,995413179554685074),(638,15100780689),(639,8154429270511741804690),(640,1085496717980836020),(642,111829918476949987696984103),(644,8633913946610403524666),(645,15101141137),(648,1013431425616298014),(650,1044962122311057585),(651,8855491120853322301482),(652,3959832618),(658,132506252378321),(662,13282160193960348811304),(663,13282196222757367775272),(664,97863179329587),(667,9187564045425672847533),(671,136905372598441),(672,1058472916428152946),(673,1121530461124231337),(674,1630365194696482875),(675,6288161063098064325695458599387167),(676,8855473083357954768918),(678,15101288593),(683,311),(686,10201342043),(691,1062978719843696715),(692,1058470170803470504),(696,2332724718724998253256490438705158),(700,277331515939561726010775109666),(703,1058458625931321514),(704,1121528812594897041),(705,131957302050988),(706,130307833176253),(707,131957301805228),(709,136354274082847),(710,127006882013353),(713,202317723697232),(715,132501755527199),(716,9150643533480191475826),(717,458800),(721,1121528813870358643),(723,990912328974418034),(724,136901345615986),(725,11806997157955764682782),(726,8707921675711766282354),(732,1288079525166702614),(733,986399382491603083),(734,63779392733266),(735,74962293083586130948579358),(736,134155586650226),(737,172627285393419),(738,16107421808),(739,123708481191966),(742,13872496542212319518776),(743,716158662482206859),(745,9150643533478379274354),(748,1302582),(749,136905641074802),(750,136905640812658),(751,71032915243979706371031154),(753,134704402956403),(754,1117016964482875506),(756,544999334170386520),(757,114861530212025706394099760),(758,360328655341436942),(759,66528171925611),(763,13872496536165609562167),(766,8302030238648714027038),(769,1121530463204581529),(771,63779258458189),(775,8121114716),(776,716158662683549838),(777,508965587939622960),(778,1117015867520909405),(780,14315123789751604543522),(781,2312442300355490579888528234397714),(782,1121489226216669320),(783,9187564043225441599641),(784,15089887040847405711394),(786,1058466323049431179),(787,3514655),(788,3547451),(789,3959832602),(790,1558304301117038618),(791,62129588420650),(793,3186971),(796,1117015865104793657),(797,3547423),(799,10662668463157113323554),(800,9150666047630171045977),(801,14647165183078376472610),(802,3187043),(803,16711950393),(804,50180425894264476946820392258879422498),(805,716158662683549832),(806,11031603344631304355874),(807,9150593984536695742522),(809,3252585),(811,3350827),(812,7181131826),(813,4243188036150804275226),(815,56628540162062),(816,62129588273200),(817,3547439),(818,16711950520),(819,56630687907854),(822,1085497818096500936),(823,517972787932512298),(824,104584406303642405363646495),(825,8634058098082430205982),(826,2810167),(827,3547447),(828,8634085085595334041626),(829,3416379),(830,131957301944492),(831,486447588594638874),(832,569507429509121542460664840206),(837,1121525515335147634),(838,960732748074450556284108587042),(839,3547457),(840,3221569574),(841,8523143421719732420622),(842,1121525514999603314),(843,413),(844,61479127524810860449049739063277535238),(846,1612345848116207671),(847,3318099),(851,3481935),(852,3514703),(853,8265109706363072757856),(854,3689614557359179513862),(856,9187564043223227007144),(857,711649014735487006),(860,121510733349021),(861,3449175),(862,3514711),(864,58493050082922192805653971590628130896),(865,56628540211214),(866,3416411),(867,3800421136335905357838),(868,3514715),(869,69521499588894111855689750),(870,1035908187906162790),(872,3514721),(873,3959767066),(874,544988887400505424),(877,1396146124410241031),(878,3449191),(880,24092540976),(881,277330306866150144393750085666),(882,1080944184179867760),(884,297137347494716228791800496162),(885,3383659),(886,1049459124130234482),(887,157232243359766),(888,3481963),(889,63225878470682),(891,126458870857830),(892,8671014676762847412338),(895,132506251935774),(897,8855473049823051710520),(898,128108541436114),(900,3416435),(901,544997684231733304),(902,1058472919313989746),(904,58829979648070),(905,14832050291),(908,3449209),(909,69521278376613707965841523),(911,1053922586415644778),(912,1062974317032202355),(914,1504261105521393678),(915,66527433523256),(916,1053963273782337650),(917,1058472916629209118),(920,9187564044875917443254),(921,17044175241230),(922,56630755123222),(923,8117274542246028517515),(924,517970588104065111),(925,8080597252170094690443),(926,10604445840),(927,128657894080618),(934,1504320483108716558),(938,544988887333396560),(942,7181131802),(944,8855491099954480889904),(946,126453501706271),(949,255045874817356928055368663046),(950,30238918754318),(951,544998783407841367),(952,1414180314733232159),(953,1558295504352436235),(957,9187518998431128805529),(959,57491139286466450171145560656651173894),(960,842271545871089778),(961,9150666051479267647654),(963,100956448811631300309286926),(967,8892253978219175354504),(968,8892168412026620747834),(969,9187577554025263587538),(978,132506252345501),(990,71334740861516985543000203),(994,837749804301860922),(995,8671010163816297185394),(998,981864992377716826),(1000,1008886590141939808),(1001,98967590625448),(1002,481941791085092944),(1005,111230030895666730348929128),(1007,15033630864),(1009,36271648796553706417479720),(1011,15436406921),(1013,986399382491603098),(1014,111834161457776018038775858),(1016,15033680028),(1017,522480784801194034),(1019,1085466478256726161),(1020,20106845326120700706999881530127777826),(1024,9187564043226314358899),(1026,8265105217604838694970),(1036,129206173704365),(1039,123709890977992),(1043,517964540790104090),(1044,1013431426623348850),(1045,846816880043695580120248672326),(1046,132505379938449),(1047,1666451723256750181),(1048,123159933337690),(1049,8892267487368790024334),(1050,91280688606980219370397710),(1052,183632469254214),(1053,1121523314298642585),(1062,8264934065427245531272),(1066,1414190210337841178),(1068,131951999713392),(1070,123709890822301),(1072,15101296721),(1073,119857371807834),(1076,8043744285425212391538),(1079,5866758252255289360518),(1083,119860459298963),(1087,1504264404458881094),(1089,196819561537571),(1091,100956448816204169169207310),(1092,9150621011627119288416),(1093,98967590600871),(1094,8264979067335235330075),(1095,1058473471284658290),(1097,13872496542763753201752),(1098,8486484160886587252763),(1101,968360241816297608),(1102,3481959),(1103,828762947018956935),(1105,123160135155913),(1106,8043618172539877081231),(1107,1360143716006101034),(1108,64079894509581478824870024),(1109,1080993112984207494),(1111,12618090917005437362198),(1112,986406529451376754),(1113,1360145915297792014),(1114,91280762281327490861613070),(1115,15033680016),(1116,136904768651379),(1117,282280554095039643588122443794),(1118,1396182408629731366),(1119,103371644061172647422779414),(1120,1062978719844090065),(1121,1017933924591100018),(1122,118211527385238),(1123,128108541304966),(1124,62129386946608),(1125,62678270173213),(1126,1017933926604423282),(1127,3449143),(1129,12617969311017995788295),(1130,131951999811696),(1134,3481903),(1135,8117274542246364078220),(1136,1058470170803519626),(1138,16107610289),(1139,3088727),(1140,58830449360938),(1141,824258248148459656),(1142,9150593984536427307062),(1143,3416445),(1147,15101288605),(1148,7785554027),(1149,121508719665298),(1150,13577884630818692595808),(1151,13208413754460270542886),(1152,62129588412464),(1153,8633787858466026315806),(1155,202326045237345),(1158,1085494518957547689),(1161,3481969),(1162,12765628834200420835359),(1164,8892371089404626256008),(1166,1414189112973811741),(1167,120410080493651),(1168,1013428127953838233),(1170,3449203),(1172,792727552393306248),(1173,3383667),(1175,136351858475181),(1177,1035947773277192231),(1178,884828),(1181,126458670014677),(1183,58830046847058),(1184,981902930495455347),(1186,202317723697256),(1187,1116979576859156510),(1188,1360145915297710094),(1190,1666398390298755122),(1192,129204025663563),(1193,1121528813870293106),(1194,1117021362931564587),(1195,129206643695786),(1197,1612345298024849463),(1198,129207784136843),(1199,129207784038539),(1201,828761847775830152),(1205,3416427),(1207,16107307057),(1208,208914793455708),(1209,124259109585010),(1210,202317723689040),(1211,1116994974383554617),(1213,136349911810079),(1219,202317723664464),(1220,128657894129770),(1221,1843405),(1222,9187537021627811831922),(1223,1121528814138876018),(1225,16712106153),(1226,981871586695684126),(1227,6936818031167041331340),(1228,183623408467999),(1229,9003029041347177382002),(1230,53332421525578),(1231,247615514018863101733507317766),(1232,11437499272096421175334),(1234,990912328639283339),(1235,73752592532275843088703636),(1236,1040451375120064627),(1238,75264524655623512339390578),(1239,2028466291749516060052333485178886),(1241,1085496168627806416),(1242,1558304301452582938),(1243,208915330392156),(1244,202317723697249),(1245,111230030553349177599197214),(1246,15033680024),(1247,126455716831366),(1248,1121495823554912392),(1249,9187460449436949430387),(1250,1612416766616289350),(1251,126458267320520),(1252,14430126215),(1253,136905573720217),(1254,9187577556224219463794),(1255,1062978718434410635),(1256,1008926173902381086),(1258,119857371906138),(1259,128653330300959),(1260,8265132239754842243211),(1261,136904701657257),(1262,1121523315976364201),(1263,1121520564311597170),(1264,8671014676764995158130),(1265,136904298889361),(1266,136905574195431),(1267,129758143275051),(1268,819742001720664094),(1270,136903225057395),(1271,208914994700379),(1275,1062978719844090060),(1276,990878239617548315),(1277,12322934004627232448586),(1279,1121528814205984976),(1280,118211795427475),(1281,130304208887976),(1284,990912325082046578),(1285,9150670557827942711496),(1288,136904768725107),(1290,33853797224871843798065186),(1292,12323415953562860650510),(1294,1121520564580032626),(1295,886440030384621484789832400926),(1297,7584178268),(1298,1058470171877408877),(1299,134705007009907),(1300,128657491894475),(1301,123157785804858),(1302,136905372541043),(1303,1080993118353596618),(1305,2028466291749552949036331521163270),(1307,1666466567536140370),(1308,1008926170479853643),(1309,16711614581),(1311,8855495625552462184620),(1314,118211594150041),(1315,8265132240304598106252),(1316,931005871798895180185370263648),(1317,1116992773749678110),(1318,986406529921523826),(1319,8338910223695174844530),(1320,1058472919582457970),(1321,1117024661197946937),(1322,931005871429635980159749652510),(1323,118210789040281),(1325,1062978719844090057),(1327,72544220132991775053922418),(1328,118210788843673),(1330,12619077197077225750535),(1331,1058473471284396146),(1333,208915330392172),(1334,1540287703315832914),(1335,8707921659766699933834),(1337,1058466873409249419),(1339,1085496717980950733),(1340,1080966171660525626),(1343,9187537018878160076914),(1345,127008761258150),(1351,1396214294534086678),(1352,56628808704011),(1353,13355960682153648021546),(1355,175929981542441),(1356,9150593986729276547159),(1357,58827831959600),(1360,1085481871217631337),(1361,16617195862012337758510131421869432850),(1362,202317723664461),(1363,517946396499173398),(1364,1085496168560730313),(1365,11437373171306787553299),(1371,1288046537603203079),(1372,1044962122311057576),(1374,136905574121529),(1375,1085496718383489169),(1377,1504258906229702670),(1378,8670987640872774353051),(1379,517963990832963606),(1381,8634112156672665083962),(1384,13651712138410866925650),(1386,136905372786914),(1388,11142315362309506523184),(1392,824251650810232977),(1393,1121489226216685713),(1394,481941790816395278),(1396,1085496717980688557),(1399,716157013416091783),(1400,6494033123002691993736),(1401,123709756670109),(1402,103916332548273),(1403,698230523689775900813758185482),(1404,128107534688406),(1407,15089945614031377539106),(1408,9150666050929377394768),(1410,12618090910408166268950),(1411,1085496168627699915),(1417,1666430276136091730),(1418,136904701190297),(1420,131956429013104),(1421,716158662482223246),(1424,9150666051479267508390),(1427,224308023345251),(1429,118208104464534),(1431,118209782202524),(1438,4464639043075850993704),(1440,1747451634491203618),(1443,1819509228529131554),(1449,166037463367694),(1450,136905573703833),(1451,616564261504849560192244039702),(1454,1008921229120831632),(1456,1062978719843827884),(1458,208914994782253),(1463,1040455772025569414),(1464,119856968769626),(1465,828748653367836819),(1467,127008760782983),(1468,1035951071812124711),(1470,1121528813870399654),(1472,1414162722278776874),(1474,129207784546474),(1475,10604380175),(1479,517972787932618807),(1484,1040455773099180166),(1486,1035914781552861214),(1487,810742502202261534),(1494,127004733890631),(1500,1504261105521393734),(1501,123709689594012),(1502,247615514129579596624601300998),(1509,13577348635934797389872),(1510,8892141388778314014750),(1511,905307647808536721),(1512,1121528814205984944),(1513,1896078671618916402),(1519,124806650757288),(1522,1630362445917470779),(1524,13872496542763753201720),(1526,4219186909172772639737895221051422),(1527,136903225057464),(1528,1080950781651591198),(1532,1040418382992457758),(1534,11437499272096421175318),(1540,1053941280395296874),(1544,1008905284121591904),(1546,1117019163639873575),(1547,981886983817895994),(1549,11437373169657520111647),(1551,123155906297871),(1556,968367938397724810),(1561,1630365194696540219),(1563,8855373998670809776268),(1567,91284894117785883143143462),(1569,1044962122311319761),(1570,91284746525816695933976616),(1572,13577312604388730839117),(1576,206716307021912),(1583,136905372278937),(1584,132506252443793),(1586,16175079569),(1587,136905372786872),(1588,21475762232),(1591,8117490716677812420753),(1592,8080633257327412322444),(1594,828761847775830166),(1596,7674552679528794251400),(1598,6789108968389319221384),(1604,959367886237016214),(1606,1053962166686457949),(1613,931005871798895159290219675704),(1617,1080992565912535083),(1618,594281947880267345508280958990),(1629,1080950778497736734),(1635,8486484144393913065499),(1636,981871590654828571),(1638,12322934004627232448526),(1642,131953677172766),(1644,131951999451233),(1647,126454441230433),(1650,203417369329699),(1651,121510666264714),(1653,104580717184511244448808986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc06dc55d16e1 0x13c012809b00ca 0x40406d406580ba 0x13c01280650b9e) (w 0x82401e405d80ba 0x36201ec0a3014e 0xec401e40658296 0x18c03284af1146)) (q (w 0x24080809b010a 0x26e01280da807b 0x902057c14911bd 0xe6438f83bd043e) (w 0x7040de87c5170a 0x9400480af0f9a 0x1c7a06cc0690b9e 0x1f142b182850cb2))) (q (q (w 0x64a082c1c1037a 0x216c23c86770c52 0x48614286590fba 0x29bc0908509100d) (w 0x5d414f80cd07ee 0x4140568149019e 0x121c673801f076e 0x74004809b01b2)) (q (w 0x17401e85cf064e 0x26e0278069004a 0x3363e280af1455 0x302406cc2651535) (w 0x7240e386e50ac6 0x240e081bd0396 0x4162e78327003a 0x33408280af01b5)))) (q (q (q (w 0xec41d4882d0766 0x173c00480690136 0x13c012805d007a 0x11426f8bd28137) (w 0x1054142812111c2 0x2b40a4845107ee 0x941ca8327003a 0xe8418040db8b9e)) (q (w 0x2674196893f18d2 0xb1413e848d126a 0x1a5c23c86870cee 0x4a436682df03ca) (w 0xd1c1ab837307ee 0x6c42ae8a6108a2 0x9400480db0f9a 0x36e2e78327003a))) (q (q (w 0x33458d80971135 0x2406d87c51456 0x9402e803d0b9e 0x26c257809b009e) (w 0x22201ec05d004a 0x173c3e880ad0292 0x1f3c193801d0012 0x13c01e88091096)) (q (w 0xb9c553801e8113 0x404355811500ca 0xf4404808901ba 0x94193801d00ba) (w 0x524437403d809e 0x40400480110012 0x13fc52240118fbe 0x404008800b065e))))) (q (q (q (q (w 0x92c190405d8fbe 0x1340bb817b0576 0x1743ef81010322 0xf4008814b004a) (w 0x1aa43a64065809e 0xef41e780710946 0x644026805900ca 0x443ef81010296)) (q (w 0xf4012804f00ba 0x9742d0896e80cb 0x2be41ab82cd0d86 0x1941a38a61118a) (w 0x1c4026817701ae 0x52c1938191003a 0x1743ef81010022 0x46012804f007a))) (q (q (w 0xa426b403d9316 0x231421683468053 0xa40b18101148a 0x9401e84db09ae) (w 0x9942cd403d8022 0x68c173879d009b 0x13f41f483ef003a 0x2484008803d064e)) (q (w 0x136c01e801107ca 0x332437940118022 0x1e2c0ca87a8807b 0x13c01e801c809f) (w 0x4401280a5165e 0x262c1fa405d89fa 0x1bc012802880cb 0x1d6202ec01100ba)))) (q (q (q (w 0xc4a044cbf9033a 0x1a94362891513a2 0x107a04dcbb90702 0xd041d883b511be) (w 0x35c39b81d481b7 0x36c1a3832f0216 0x41c45b87f10012 0xd0c4e84101937a)) (q (w 0xfc415c81130c1e 0x404064841f0682 0xf3c04d898900a2 0xd24012883100ea) (w 0x41c1b7800906c2 0xfdc008805d137a 0x1744de810708a2 0x27444db409b8022))) (q (q (w 0x24ac31487230ee2 0xa142e585b30e1e 0x406228805107ee 0x3ec225846f0bbd) (w 0x20c403a89bd0202 0x406008801d004a 0xd1c1f8857d0c3d 0x35c39b41058766)) (q (w 0x2132085c82d0b46 0x1cdc03b80570236 0x42c1f883b112ae 0x18c4de88c10e42) (w 0x7542ef88b70fe2 0x44c08280fb0896 0xd84012809b0202 0x1744de836f0012)))))) (q (q (q (q (q (w 0x32420f41058022 0xae41f8834101b6 0x44c082845100a2 0xd843f889bd0202) (w 0x9404d836f0012 0x262204dc01100ba 0x20c41e7809b0e22 0xd24008805d004a)) (q (w 0x36e204844c8137 0x113421689f90de5 0x7441680d701b6 0x1fc403189bd14ae) (w 0x1342e24101916e 0x41600e811305d2 0x1b042ba842908cd 0x26e425b82651192))) (q (q (w 0x1ecc3d887bb13a2 0x1b2408285e70b72 0x128c36786fd0c4e 0x20c41e7843b0d2e) (w 0x4044de8a570232 0x37403a800903aa 0x17422683f708a6 0x406012809b0022)) (q (w 0x26c08080fb08a5 0x176008805d137a 0x136a04dc0110629 0x172c23b410180ba) (w 0x7546148b72820b 0x157c4fb8561071e 0x2fa416f81050ad6 0x1fc4276809b0012)))) (q (q (q (w 0xcc01286970e2e 0x4408081130b96 0x171452d8a0a820b 0x15ac276805d020a) (w 0x44c34b872314d6 0x4160808011004a 0x25ac4c4821f1525 0x20c40198105049a)) (q (w 0x440808075004a 0x42e31081fe820b 0x1da090c32b1795 0x1de05580a3114a) (w 0x4ce229836106e6 0x18c012801f00ba 0x2404d80bd03aa 0x4445b8105014a))) (q (q (w 0x97403886c282a3 0x18c08d80ab0146 0x22241e0858e82c7 0x1ccc2b5857b10a6) (w 0xd1c4e883bd091a 0x11140c683811312 0x1b2441883f70812 0x271c34b86fd0946)) (q (w 0x4b445280a3006e 0x740b1817700a6 0x18c0a880dd020e 0x2445b803303aa) (w 0x7c00880a500ba 0x26c08280bd004a 0x94082801f09aa 0x2a9c00e405380ba))))) (q (q (q (q (w 0x180406e810705be 0x250444d88c70e36 0x7c168893b006e 0x26f445b87f10012) (w 0x1c14300409b89b6 0x7455382df1386 0x2438d80dd020e 0x11445e78418820b)) (q (w 0x41407d80cf1402 0x4164de88b70fe2 0x11441a380c918dd 0x54607d80cf1402) (w 0x14c26d810500e9 0x416012801100ba 0x1cdc57a88a5014d 0x720b2c06302c2))) (q (q (w 0x594099810702c6 0x16a405e81d500c6 0x94004809b020a 0xcc03a88b70fe2) (w 0x4402e84db137a 0x18c03b405380a6 0x8f449f810c80ef 0x3240ba82b5001e)) (q (w 0x1144092803507ee 0x20c406780fb1136 0xedc1d58011004a 0x280442e834700d2) (w 0x3ec5e78151090e 0xec45b409b819e 0x3ec00880090136 0xee00880fb1656)))) (q (q (q (w 0x26e50880cb0211 0x26c05ec60f0225 0x1d42438831027a 0x4040298025003e) (w 0x994464409b8022 0x336465d8a110a3e 0x1ec430781130b46 0x9400f84870136)) (q (w 0x26e008810100a6 0x1142064c2fb0ef5 0x35c20f80770236 0x74379812d0e6e) (w 0x1d402e80250192 0x1fc4004803b03aa 0x14c080809b116e 0x6407a40c98022))) (q (q (w 0x2ff409e813f0366 0xa1417486f3117a 0x1d408c843b003a 0x2401d81d5007e) (w 0x9441884790cee 0x59200cc0110202 0x35c0928161056a 0x940838451083e)) (q (w 0x75445b87f100ba 0x24008803b0202 0x6408940cb8136 0x32c08080110192) (w 0x3264d380da8033 0xd1c1de856b0cfd 0xaf415a81250192 0x90c4c4800d0702))))))) (q (q (q (q (q (q (w 0x29c5288035006e 0x4b4452805b0146 0x1740bb834502c2 0x14c012883100ea) (w 0x2401d81d500c6 0x4408088b70fe2 0x1da00cc0190136 0x754012805d0236)) (q (w 0x26c45b80090076 0x4408087f10032 0x2ac103812880b7 0x1ef40534077806a) (w 0x1dc0068af50496 0x16c2298357068e 0x754031805300ba 0x26c45b80090076))) (q (q (w 0x1fc400c80d701aa 0xa5a029c0110202 0xdc0068347048e 0x229405180a7006a) (w 0x35406b8053148e 0x754031809b0032 0x2408087f1116e 0xec02e8011004a)) (q (w 0x6408089bc8033 0x16463c40118022 0x1ae40ea8037149a 0x10442d388b10472) (w 0x1fc44de800902ae 0x5ea00cc011116e 0x54c0318025803e 0x33c0a0403b8022)))) (q (q (q (w 0x240ea8781029e 0x14e3f889bd0022 0xcc42e281110065 0x10dc416825d0226) (w 0x28c45480a1079e 0x58c03b405b916e 0x29442c38033105a 0x18c02d80590aca)) (q (w 0x7c4ec8323003a 0xc7c18e800d006a 0x22dc4de80190076 0x44029822d0fe2) (w 0xcc03680aa80b7 0x18452883b300e2 0x18c02d838f0aca 0x54c191801d045a))) (q (q (w 0xc7c18e800d006a 0x1fc400c80530076 0xc4445b89bd0022 0x14c45b80190076) (w 0x276201dc0110fe2 0x26f401d80d7003e 0x1fc402980110032 0xdec1ab80328077)) (q (w 0x97410583470d86 0xc8c00e80ab077a 0xd44ec80d700e2 0x291c18f831d001a) (w 0x54c00c8061003e 0x443f8805300c6 0x7a202dc8b7137a 0x160c02d83cf04ca))))) (q (q (q (q (w 0xec4c48831051e 0x7c523831f00e2 0x18c0a9801900c2 0x1fc400888b700a6) (w 0x20b413880aa80b7 0x35c006803500b6 0x291c4ec831f063a 0x54c00c89bd003e)) (q (w 0x1fc402980630022 0xc740ba401f916e 0x2744309405b81aa 0xa3c1c085ed0106) (w 0x28c12e8271079e 0x15c00680351252 0x644188215044e 0x18c02d803b1312))) (q (q (w 0x1fc40298153116e 0x28a02ec011137a 0x92030c0351452 0x164030800d063e) (w 0xec02d805d003e 0x64029815300c6 0x22dc3f889bd0022 0xc8c150831a8033)) (q (w 0x7540a98227003f 0x74c033831f132e 0x1fc44de80110012 0x7a012c019116e) (w 0x1e3a00fc01100b6 0x15ac23b403b84e2 0x172c2f78989139e 0x14c4c9811280a7)))) (q (q (q (w 0xd401d828f0032 0x22dc012800d137a 0x2b8201dc0110fe2 0x178c01d4053820e) (w 0x276201dc0190682 0x26f451385e301ae 0x121c05e40598fe2 0x26f401a89d90c3a)) (q (w 0x58c019405d916e 0x741b7835700ee 0x14c02e80d7068e 0x64012800d0076) (w 0x1fc40a9805b116e 0x2922030c011137a 0x183c41889a9091a 0x642f385cb0046))) (q (q (w 0x150a011c011051e 0x1c5c011811305fe 0xd1c03080390d2e 0x16402e80d711f6) (w 0x22dc00f80530076 0x16c006800b0032 0x444de87f102a6 0xf3c3304019804a)) (q (w 0x28c12e8271051e 0x8b402b89291312 0x16c00680350032 0x1fc44de801102a6) (w 0x3a006c025116e 0x3ec067805b06e2 0x2400681d5029e 0x22dc3f889bd0022)))))) (q (q (q (q (q (w 0xa44069400d804a 0x2f3c01a8347001e 0x226c0a780fb019e 0x34031806903aa) (w 0x26f43f888b7004a 0x17ca004c0110012 0x23dc014400d86f2 0x275c512858e8033)) (q (w 0x19c4226851f0a1e 0x1b2437e834d0bf6 0x128c34b84630d52 0x27542168433032a) (w 0x142c2a683e50bfa 0x262c03781f511aa 0x135c41483cf090e 0x136c00c800909b6))) (q (q (w 0x2600883250012 0x1832008c2af02e9 0x661f5858f099a 0xf7c36a86050b1d) (w 0x1c5c17585f10032 0x1a5c39388ef0dfa 0xc6200cc45d049a 0x216c3ee83bf191a)) (q (w 0x128c36888450ff6 0x13244c483c3064e 0x1dfc0c7401f8012 0x1b2400f845b0996) (w 0x204442d87dd0946 0x262400483c3064a 0x4c00fc8450992 0x1e6c577814d025a)))) (q (q (q (w 0x1cfc4c48435034e 0xb0c18440238992 0x17c30c868d042e 0xcac17282e1090a) (w 0x97c22340258cc6 0xb240ee81e3065a 0x19ec09f802508e6 0x19dc34b8687049a)) (q (w 0x78c00f402988f2 0x93433d80250592 0xc9440884790cee 0x13244c483270ff6) (w 0x2aaa00fc7dd10b6 0x19dc014801f01d6 0x1fec42d87dd08f2 0xfc1928811064e))) (q (q (w 0x69c3cd85cf01ba 0x241e18989086a 0x8c38f88450992 0x20b44728af4803f) (w 0x1ae401b80a30142 0x11745f788748053 0x47422183470146 0x1cdc1fb838d0236)) (q (w 0x37404284810906 0x52c0318c710b9e 0x1c7c00f84a30d7a 0x10d40d3879b0046) (w 0x13244c483c30e7e 0x1b5443a40398012 0x28c08e83cf17de 0x1ae4014803702ea))))) (q (q (q (q (w 0x7c6388039090e 0x52c03180850b9e 0x1e6c19280230e3e 0xf0c39f8435034e) (w 0x7e26489890012 0x33c0ba80970c95 0x83c00740238292 0x26463e85a1056a)) (q (w 0x167a007c249012e 0x2bc0918585013a 0x9944398023001e 0x1c423c848504ba) (w 0x2b407b80cf0c22 0xc943fd8811003e 0x10d40d3879b064e 0x216c3ee89890e7e))) (q (q (w 0x9ec239400f8992 0x11c02488e8803f 0xa602f8b408047 0x14c201bc4df1389) (w 0x7944ad82cb04f6 0xee58288488073 0x2ef40d48b27069d 0x1aec163844280a7)) (q (w 0x1eba02bc719119e 0x1663d687b70e72 0x20f202dc9530b01 0xbf463a405d911a) (w 0x1aec02b803a80c3 0x1b6214899e8077 0xcfc0c180c709a9 0x6cc12d407787fa)))) (q (q (q (w 0x5ac24a4085836a 0x662908018812f 0x1b6204cc33b06bd 0x1dba04dc4e50352) (w 0x2760d486d909c6 0x16e448a877301da 0x44c1fe80a1870e 0x140c00483c300ea)) (q (w 0x189c0c0824d0d8a 0x20c04284a30d7a 0x60441884790cc6 0x20244da88108147) (w 0x29445c288768157 0x1b4c13d8215149e 0x4c44c484e90ee2 0x1d409e824d0cf6))) (q (q (w 0x28c0c080090786 0x165a057c1811062 0x2bc05ec18118ca 0x6040ae89d4815f) (w 0x32611e8166818f 0x49401880c5022d 0x31c41840c58256 0x25dc22440cb8302)) (q (w 0x6042e240d3902e 0x1bba06dc0af01af 0x18ac13d8c1f106a 0x67c0c082df0656) (w 0x3d623c863b0cc6 0x56c0cb83530119 0xe1c3b984e30dae 0x172c0c4876f0c0e)))))))) (q (q (q (q (q (q (q (w 0x128c31d86bd0d92 0x202c3e1881708f2 0x2843af408d87fa 0x1af423c863b0a06) (w 0x1b24126870919ca 0x241e183fd0946 0x3ee27e897a8143 0x40623c863b0ddd)) (q (w 0x95c459804b0139 0x4040c380ed01ce 0x339405080fb04ca 0x198c3648709088a) (w 0xff423c84a3049a 0x36c051808d027a 0x140c00483c3033a 0x27627e8862811b))) (q (q (w 0x28c0c0808d13aa 0x2860cb8668811b 0x28e27a84f70b21 0x1d406dc4fd0e91) (w 0x6740468181014a 0x2e14002839481f7 0x76c10a87c714a2 0x11e4331825904ae)) (q (w 0x13a442982650106 0x160cf800903de 0x262206ac0d50e6d 0x241e181810262) (w 0x13f43af4105827a 0x29427e8088820f 0x1408281310302 0xf0c05780fb027a)))) (q (q (q (w 0x20c2002c08d0012 0x6040528005013a 0x31c44164005811a 0x1bb2046c0671066) (w 0xb640df8a6712ba 0x13a4028802b07a2 0x15e077805680a3 0x2bca04ec1db04a9)) (q (w 0x13c42cc40af879e 0x3ee27484a1145e 0x2c8414c81cd16c1 0x22ac1c581f11506) (w 0x13a4461805111c2 0x10342a085de80a3 0x26da082c4e9119a 0x116419a4109890e))) (q (q (w 0x12041fb833f0886 0x1bbc0968139026a 0x43625186bd0c4e 0xcb42f982810ff1) (w 0x3d418588550892 0x18241d3810d0306 0x18a408485cb0c1e 0x11e434387170e46)) (q (w 0x1428185890d2e 0x2408980750786 0x6040cf884b0f9e 0x1ae41b184688213) (w 0x2862088c7f1090e 0x1bbc086812d07a6 0x43625186a90c4e 0x4340c180f50659))))) (q (q (q (q (w 0x1a1c0888c1f04ca 0x1408488530d2e 0x2408980750786 0x6040cf884b0f9e) (w 0x18e40778aa681eb 0x1d41e180f5003a 0x3d60c0819f0012 0x129c2cc847b047d)) (q (w 0x2bc2084c7f1090e 0x23ac1988c110fee 0x13a45bb80310426 0x20b41ad8918821b) (w 0x29dc0868105068e 0xca2086c03109d2 0x28243e8810d00a2 0x26f4002810914e6))) (q (q (w 0x67c0c088b70fe2 0x31842cb405181ea 0xa0420741098302 0x1c5c2e585b107f6) (w 0x43602289250d2e 0x604088c8f701c9 0x183a028c051000a 0x193c06941178932)) (q (w 0x47614286588237 0x44a091c0690779 0xe7c1cb41258302 0x117c2f2860b09be) (w 0xa94154847508b2 0x97c32c827b03d6 0x47c4a4832b04c2 0xf0c1608503183e)))) (q (q (q (w 0x198c34b87231096 0x9344b5800908f2 0x1d44c4819f032a 0x3d4028846b0302) (w 0x1702092c125000a 0x15cc2e4855509be 0x1152099c21b16ca 0x4cc30c80eb03c6)) (q (w 0x212c3e7832d03f2 0x1a5c3918687033e 0x9f413d824d12d6 0x233c60d80ef08e6) (w 0xf0c0c08075008a 0x214a075c01d0012 0x18e40754133809a 0x6040928989033e))) (q (q (w 0x1f82075c0f500a2 0x207a07ac1b304aa 0x118a092c1091552 0x14092819511ee) (w 0x3292092c0eb00a2 0x9941e783e5170e 0x4240ce85c509b2 0x49405284a50e52)) (q (w 0x1440c0800501d6 0x294c1748014800b 0x3ae33c883c802b 0x1552084c28903bd) (w 0x1e62092c21b0ae6 0x1c4c240413582ba 0x4b42e585bd07ee 0x4d609a884e8273)))))) (q (q (q (q (q (w 0x50627c84f70c11 0xe1c45780ed0081 0x1aa4313873906a2 0x52625186c90d7a) (w 0x60408980050066 0xf0c0cf884b0f9e 0x52e0c088310012 0x53e43888af1091)) (q (w 0x116444a88af02f9 0x60c45f814f08be 0x1c8c0cf81950786 0x20bc25186bd0d2e) (w 0x53e0048045124a 0x1dc213818700d5 0x209c45783870e72 0x1fa4438884906a2))) (q (q (w 0x1b2435e86270786 0x114492882f0946 0x13f43cc406b8012 0x52c0ca876500ef) (w 0x116424f4151800a 0x17a45f4845f02a7 0x52406388470b96 0x1c5c1e1833302a2)) (q (w 0x20bc36e86970e46 0x1ac0048045124a 0x1ae002814b029e 0x52617689510c19) (w 0x1e439a845f135d 0x1114333818700fe 0x2a8a03fc0090786 0x11b4536833f08be)))) (q (q (q (w 0xe1c249849100fe 0x128c36486270d7a 0x52e00483c306a2 0x8540a5814901d5) (w 0x1f3c0c088310da6 0x1b2434b87231096 0x1fa075c19f0946 0xd4431683810976)) (q (w 0x23fa03fc0090786 0x10f40c589af002e 0x48200bc43f08be 0x486449870b0c0a) (w 0x202400280eb0065 0x67c02e81810226 0xf0c22f83d680bb 0x175c00640eb8012))) (q (q (w 0x13f43b2400d85de 0x1ac0528005029f 0x41a0a8c05d0302 0x60403580a5033a) (w 0x11c41dc410780ba 0x60c0c283510cce 0x128c35e81510786 0x14c56141618012)) (q (w 0x1cd41c1818701da 0x1b24354833300fe 0xffc02286dd0946 0x35a029c0090786) (w 0x14a03fc05d017a 0xf0c5528383002e 0x189c34b86fd0012 0x11436e85211106))))) (q (q (q (q (w 0x128c36482ed031a 0x1ac0a8810702c2 0x5840a5807f000a 0x41c03f85211106) (w 0x50402286dd02a2 0x48200bc6970e46 0x2a942348397084e 0x1a5c38b86fd01d6)) (q (w 0x31c42380538a42 0x5c42487cb107e 0x54402e819f032a 0x11641ce820c802f) (w 0x1cd4561866708be 0x1aa400483c300a6 0x6740c181850946 0x44c019846b032a))) (q (q (w 0x67c42587cf0302 0x1e422f857080bb 0x62c39a8ab70772 0x158c4c4406b86a2) (w 0x61c333837d0a9e 0x18241d3856b00d6 0xf0c27685cb0c1e 0x189c34b87230012)) (q (w 0x60401984a30d7a 0x6a4202406b842a 0x2adc1dc80790172 0x1e635e86270316) (w 0xe241f08551069d 0x12c0d486a10d5e 0x39c5618667073a 0x1ac03c818701da)))) (q (q (q (w 0x241e1835100a6 0x128c3548195033a 0x60401980450dba 0x18ac0cf884b0f9e) (w 0x2024089805d0da6 0x5c235819f0302 0x53c072404b800a 0x1400b804b0302)) (q (w 0x1760a985e8800b 0xfdc579883908f9 0x2b0a035c4a50772 0xd440358187015e) (w 0x1af435480090786 0x60407280050946 0x9ca002c0170096 0x177430140178a7e))) (q (q (w 0x168c15c84808097 0x1e617d8c6680d7 0x12d203fca2f0905 0x1c345418347081a) (w 0xe444c788ab03e2 0x230c4ef85690716 0x1cea057c4e913ba 0x26940e040b982aa)) (q (w 0x11444e484330182 0xd1a05ec4070f26 0x2f445c80d78a72 0x6e431787dc817b) (w 0x176c2ff40e5836a 0x14d448686f881cf 0x22cc007811e820f 0x136c1f78748823f))))))) (q (q (q (q (q (q (w 0x3e00788508243 0xd1a083c4e9020d 0x52e274810514ee 0x40204dc1b90135) (w 0x641e1414f81de 0xa0432c40198012 0x54e29e866c82a3 0x74004814f0785)) (q (w 0x203c4578806829f 0x203c133874882c3 0x5961fe899c82c7 0x331c18682150291) (w 0x10720a4c843101e 0x59e005815f0722 0x30620980c108a1 0x26c0788039067d))) (q (q (w 0xd444ad8a911556 0x11e433b854b03ca 0x16d20b5c0450dba 0x14142f9417189c6) (w 0x5d614285cb1342 0x5de5f88b870d85 0x203c40b85210d39 0x3c402041799026)) (q (w 0x58439c835101d2 0x1b2435e86a9100e 0x15ac2b340418946 0x5fe00483c282f7) (w 0x96200cc7a30031 0xd1a049c0950126 0x232c3cc40958a7a 0x2dbc04c83948307)))) (q (q (q (w 0x1a64184409991c2 0x61e22b81c4830b 0xf3c26683ed0b39 0x147c23a84250882) (w 0x9742fb845d14da 0x166c38b86bd02fe 0x643dd86970946 0x1ec43df87b71496)) (q (w 0x204a00cc0050582 0x5fc404880f09de 0x62e1608977102e 0x1b74555809b12b5) (w 0x63623c80450cee 0x2aac54880f1032d 0x21b41198549038a 0x31a412f82610fc2))) (q (q (w 0x11d4628832d0bae 0xba40bf82c108ba 0x1a5c38b86870316 0x13420c5c4790cee) (w 0x3ac55285d50bae 0x212c42988891492 0x1c5c391818b0f9e 0xb0434b86870dfa)) (q (w 0x63e55580248317 0x18a40bf81e518d2 0x1a5c23c86870cee 0x1fa4433887910e2) (w 0x197a0c5c18b102e 0x4b4183819100e2 0x68612f859a8323 0x22f416480b10c36))))) (q (q (q (q (w 0x11d433b85270bae 0x79423c87270892 0xba43e1880b101e 0x6a60c886ac8347) (w 0x22f416480dd01e2 0x98423c867703ca 0x12b20d8c2e90b36 0xd9c1b5869f0eaa)) (q (w 0x6c43ec86e3168e 0x13d42ea85d704be 0x112423a859b0d7a 0xba422e84a30e4e) (w 0x5fc22e85890346 0x213a0dcc0190316 0x6e4404884b0362 0x6a20dcc01902fe))) (q (q (w 0xb1406e80f104c2 0x11e433b82c90b36 0x5fc55580250353 0x305423c86770c52) (w 0x1fa44338871037b 0xb0400c81b9102e 0xfac62484d08033 0x9ac2348a55001a)) (q (w 0x244c47786870e2e 0x1a5c2cd845908be 0x148438584ab049a 0x6e63db87b30f46) (w 0x5d40dfc15d0149 0x11e438487170cee 0x6e43dd824d0d2e 0x5fc1608a4b0f6e)))) (q (q (q (w 0x70600287a90032 0x1020e3c2950589 0x1a5c38b81750f86 0x11449284790cee) (w 0x1060228925105e 0x25320bac5cb1935 0x5d41428bfd087e 0x19dc34b87170e06)) (q (w 0x5d6022892508f2 0x644369821d0319 0x3740788179031b 0x7040f282c50592) (w 0x11436e84790cee 0x5fc2a582e902ea 0x5d4634886c82eb 0x5d634b868705d2))) (q (q (w 0x2400c80b70081 0x1060bf82e902ea 0x10fc4cf8c170625 0x201c0ae845908be) (w 0x5e6078880b0346 0x3c402080b7031a 0xb240db80b101ba 0x128c33b86c9058a)) (q (w 0x642a581e508f2 0xba40ba817f0382 0x136c1f787568083 0x1042cd818d84c6) (w 0x10600c817505d2 0x1efc40b82c10379 0x21c443387e9000a 0x2b8c5cf40418082)))))) (q (q (q (q (q (w 0x13cc2d8417580c2 0x794201419189f2 0x9d20d1c17f0066 0x2682095c12b019e) (w 0x8540bd418f831e 0x274428c899d126a 0xff4379813d0f62 0x5ee142817f1062)) (q (w 0xeec49a8487148d 0x4b42b084970ad6 0xa1428c86f3042a 0xeb20dec4ed00ea) (w 0x1a744dc84b90a46 0x31a417282e114f2 0x1f0c404880f1026 0x1bf4367868702fe))) (q (q (w 0x70602286dd0d2e 0x5fc06e80e90325 0x5c20e4c6290cee 0x186419c86d90802) (w 0x7940f181718c42 0x11cc16582e505c2 0x6d410b812d0392 0x64428c86f30b86)) (q (w 0x24940de81c1050a 0x11e402286770c52 0x36a0dec54b02fe 0x13e3d4804f033a) (w 0x16ac2e483751579 0x4f43f984d70a22 0x1a1c27e84db10c6 0x444379803d0d2e)))) (q (q (q (w 0x1040de804f050a 0x170c19c404f82fe 0x1744291810a81b7 0x182c2ca85770aea) (w 0x136c24383cf0c1a 0x99417282e109ae 0x202c407881318d2 0x1c8c37e86870f86)) (q (w 0x37c499410b8d2e 0x78c0e2845709ae 0xb2c17282e103ca 0x85c09681c908e6) (w 0x64428c86f3036a 0x2494027810b050a 0x6f423c80450cee 0x279a027c0410582))) (q (q (w 0x26e44fd82550ad6 0x2024407881303ca 0x11e433186970dfa 0x42e0bf84a30d52) (w 0x6f6027817f02d6 0x1f8c074836d0735 0xb941708025075a 0x31a425c85950aea)) (q (w 0x21b413283d91372 0x5040de87d9109e 0x1a1c0bf85e70216 0x1a5c39186fd0d9e) (w 0x128c35e84790c52 0x5ac0bf410b8082 0x5ae0b5884e837b 0x137c4e685db13c5))))) (q (q (q (q (w 0x203c409816312b6 0xb0402286dd02fe 0x58e02780410216 0x37e0de80df09ad) (w 0xcb416f8bef06b9 0x1a1c27e84db12de 0x706020810b0d2e 0x7040de81831085)) (q (w 0x42c027816301be 0x254300404f8082 0x5ec03a409581ce 0x59440340df89da) (w 0xc31b410b9012 0x170c07480f1028a 0x11e431484730c56 0xf340388610828b))) (q (q (w 0x2384577837d0f8a 0x1d240b38351029a 0x13b403a880f02de 0x2aaa0b1c17f0012) (w 0xcc3d1802503ca 0x11e431486770346 0x2494142819102fe 0x94c1e44165808a)) (q (w 0x72449a82cb099a 0x1bcc2b0812d0ad6 0xdf428c81b5042a 0x6440b2816711c2) (w 0x11e433b8163050a 0x11449284a30d52 0x4540cf81ad0012 0x209a0b1c4ed0356)))) (q (q (q (w 0xe0c07880e90286 0x201c0858161091a 0x61c49941658f86 0xb2c17282e103c6) (w 0x1bcc09681c917fa 0xa1428c81b5042e 0x58c06f882f02ca 0x19dc16081a7033e)) (q (w 0x249425186bd08f2 0x37e0bf8009008a 0x1f3c4258b79031d 0xb040bf80df1012) (w 0x37e23c86290cee 0x16820b1c95b101d 0x1a542ed8791105a 0x137c3a4851f139a))) (q (q (w 0x203c0b181ad0d3a 0x11436e804f1012 0x37c0bf82c10082 0x1034261843882cb) (w 0x54c2d0417b8bb6 0x9ec0bd882d040a 0x5fc12e832b028a 0xf9c091415388d6)) (q (w 0x2542bd838b0952 0x48e0a9859b05be 0xdfc189843d078d 0xf3c18c845b07f2) (w 0x97c102859f0842 0x54e2b5858904ba 0x94000813f0d59 0x24d40a9859b05ca))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc0918843091a 0x4540de8333059a 0x1b3c2a581ab034e 0x1b2435484790c52) (w 0x60402286dd0946 0x1a5c391814102fe 0xca40bf816502d6 0x13c02082c101be)) (q (w 0x2eec21082ce8003 0x38c07880e906da 0xd4434e873907fa 0x203c403816102ba) (w 0x1aa426485e70f86 0x1b7425186c90d7a 0x7941654025808a 0x19dc01e8cc70392))) (q (q (w 0x114492882f08f2 0x1bcc09682850012 0xa1428c81b502ba 0x114492882f004a) (w 0x405b817f0012 0x2732012c041009e 0x58c26f860b0b92 0x1c8c26b848702fe)) (q (w 0xb0402286dd0d2e 0xf602080250002 0x1b2401e81bd0291 0x11e425187230c52) (w 0x57426b84870d2e 0x13c00080b7004a 0x9622e84488003 0x1efc4f4804d0f75)))) (q (q (q (w 0x4b4315403d8582 0x26840c881b30326 0x18a449280dd01d2 0x11e402284730cee) (w 0x166a020c28502fe 0x13e409826505d2 0x19dc31482510659 0x10402740df8d1e)) (q (w 0x4028803d05d2 0x65c20085b4809f 0xb2c32281e309c6 0x85c0e481c50c32) (w 0x18ac18485c3025a 0xb8433b8629124a 0x10423c804505ca 0x205c3f48867050a))) (q (q (w 0x152c01e817f009e 0xf600080510a06 0x1b6a027c0090235 0x943d840e381e2) (w 0x46e0bf82e90082 0x170c091c21702e1 0x10428c82e505c2 0x64408d87bf0fd2)) (q (w 0x19dc314892501c6 0x5fc2a58479008a 0x140c160804f050a 0x1e2a027c00100a2) (w 0x1c8c3648807012e 0x1a5c25180b702ba 0x13c40b817f007a 0x46e06f8478812f))))) (q (q (q (q (w 0x5b405b815d098d 0x19dc071811b05d2 0x13c0bf803d08f2 0x2dba01ec097050a) (w 0x37407e839b0692 0x25e14e8330809f 0x14d420b8ab9039e 0x13a4082814b0b32)) (q (w 0x11d433b81c681fb 0x147c533413f88f2 0x13a409f872703b6 0x299c1018ab8827f) (w 0x222a0a4c4e90422 0x4a415b892f0402 0x13c33a82c88297 0xb040ed814b01ba))) (q (q (w 0x17dc473804e8297 0x299c3c1851f0252 0x6ac22e81150296 0xb040a4817f09d2) (w 0x1cac174813305d2 0x13e000803d00a2 0x4a44b180f7012d 0x4543d0859b05be)) (q (w 0x215c13281ab034e 0x1cac0a4804f10f2 0xf4160800100a2 0x5fc22e813e809f) (w 0x14b42eb85f2812f 0x6bc31e86530c86 0x1c5c131825f04c2 0x117c34b88cb0b36)))) (q (q (q (w 0x1624281817f08c2 0x4fc42587cf1012 0x1441748097107a 0x401e804f01fa) (w 0xd044cd40518582 0x12dc2b585c913ee 0x215c4248615126a 0xb0402780fd00a2)) (q (w 0x24000803d09d2 0x105c07d84d6809f 0x7bc08280fd0b32 0xb0401e8009009e) (w 0x161c5b0403d8002 0x3044ae81ba809f 0x200401785a300d6 0x13c2998b7d0a26))) (q (q (w 0x1fa017c001007a 0xbc53b838b158a 0x16d4096891e805f 0x1144928285061e) (w 0xb84172818480a3 0x249423c86290082 0x2d5a020c285008a 0xcd42b881dd01d2)) (q (w 0x2041a5851f0fc6 0x12e4464857500f6 0x9944dc84bd10fe 0x202c409880914f2) (w 0xf0c01e85e70f86 0x16d4200804080d7 0xdf4035828501c6 0xca40b3822f0aca)))))) (q (q (q (q (q (w 0x1bf433b86a9124a 0x11e425180450d9e 0xf0c2c384df0d2e 0x401e802f017a) (w 0x168c23e40418582 0x2792035c55b0572 0x9c41a38bdf0bc2 0x27fc5e889ed07e6)) (q (w 0x401e802f0082 0x401e804100d6 0x16ec0b74041805e 0x159410a822f00a2) (w 0xe2c19d802f09be 0x24218402f8082 0x48a017c041005e 0xb9418485c3036a))) (q (q (w 0x38c0c8811b05c2 0x11433b8629124a 0x106142817f08f2 0x1b9c61f81dd0a5d) (w 0x116c24781e70cae 0xc64464837f0aee 0x99424689b90972 0x20244038a790216)) (q (w 0x5fc41780411026 0x1bf433189250012 0x1a5c23c80450d9e 0x179c00085030a96) (w 0xbe0178051807a 0x319c58a82fd0d61 0x10204bca2b00d7 0xbc04b85030a96)))) (q (q (q (w 0x2842017c03d0002 0x232403380cd0a3e 0x534132874915de 0x28ac0b781ad02ce) (w 0x204c4048a7900ea 0x6d40b840678012 0x38c2e181910612 0x18a449282e105ca)) (q (w 0x11e4022811b0cee 0x19c142817f0a96 0xbc11a803d0a06 0x2d7440c40678002) (w 0xbe429b89ed04de 0x401e8067012f 0xbc04b8051005e 0x261a017c001007a))) (q (q (w 0x136c50883cf0a3e 0x204c34b86fd09ae 0x4281854b0082 0x135a020c03d005e) (w 0x104028c5331422 0xbe000803d005e 0x1fa020c8f70149 0x13a033c39102be)) (q (w 0xd1c29c86f9039a 0x41403388e10716 0x74c51f404f89d2 0x293c20d829d0682) (w 0x262033c4e90bbe 0x13a403380070016 0x2c02783288017 0xb04000803d0012))))) (q (q (q (q (w 0xdbc00b400b805e 0x223c28085db068e 0x2c299868b139a 0x401e802f09d2) (w 0x1dc441e40018582 0xbe00289468017 0x275c0ce84fd0eb1 0x6d407a403d8f72)) (q (w 0x9943b08808809f 0xf3c26d88130002 0x1bf4408881312ea 0x3a033c0010d2e) (w 0x19c14280010cb2 0xb7c332801480ff 0x1a5c34382c1065a 0x19c061807f0002))) (q (q (w 0x1fe23c86770c52 0x19c00080d9001d 0x65c1b388d2812f 0xa0c59e86e30046) (w 0x97c130875d168e 0x2e0428c85f70bea 0x217c43c86411536 0x87c0bf8009012e)) (q (w 0x18a438b84a30d7a 0x140c02782c1002a 0x19c00786970316 0x25e00084790cc6) (w 0x25c04cc0d910a5 0x25e0008067001e 0xcac211827d0289 0x288c266848d0cc2)))) (q (q (q (w 0x69c0cf80e50ada 0x5fc34b87230282 0x3060f182c8817b 0xfc2e784cf01ba) (w 0x4b400d8aef0dca 0x97c130810f19b2 0x1d740a0832b12de 0x6ac08a8a9b017a)) (q (w 0x1a5c391800f043e 0x179c23c86290cee 0x403f8067012e 0x19c000800f0132) (w 0xfe5f780648037 0x19616f80e713c5 0x25e3ac81a50f35 0x56c0ff85290e4d))) (q (q (w 0x7142158b3d073e 0x140c13488f915fe 0xcb454b800d12e2 0x1ee43d187b30372) (w 0x1452587bf0f76 0x934477896b0582 0x5fc34b87170d0e 0x3c406040998002)) (q (w 0x7640118447017b 0x97c1308b410c8a 0x2e0428c81b10eba 0x21cc65188791536) (w 0x26400a804d10be 0x19dc033807f0582 0x11e4331804f0c52 0x13200ac00102fe))))))) (q (q (q (q (q (q (w 0x5600a801b0c8e 0x1e7448e854d108d 0x21cc54d896f09fa 0x6c23c8629002a) (w 0x58a00ac00100ce 0x97c453401b9596 0x2aac06d40678432 0x25e0ae809680ff)) (q (w 0x402286dd0035 0x1fc346401b82fe 0x1f7443580df03ca 0xa140c880e3023a) (w 0x18a4492817f0036 0x11e402286630cee 0xf3c3ea401b8002 0x266141802880ff))) (q (q (w 0x3060bf81e50351 0x20b44d98b070905 0x50a061c2bf029a 0x1dac055893f0166) (w 0x147c0618807091a 0x2b9434e807b0102 0x67c0d681a70e92 0x203c404807502de)) (q (w 0x13ac00a87c31016 0x1b7425186c90036 0x4007817f008a 0x6dc04c40198032) (w 0x2a6c28c8b810cbe 0x1a5c39180330282 0x26610f84790c52 0x69c0118af711d1)))) (q (q (q (w 0x1914319884f03b2 0x6dc1418b410182 0x14645c0875d0656 0x2640c081411536) (w 0x6c0078019043e 0x11e431486970e46 0x6c0df40198002 0x201a04cc0150032)) (q (w 0x204440784db00fe 0x3a40bc407f82fe 0x25dc0f280b70592 0xb043e1880f102e) (w 0x1b2423c8677002a 0x2ae00c817f0946 0x30e42d81b110e9 0x2b6419581410351))) (q (q (w 0x30e0bf81e50186 0x30c435818d1535 0x11e433186970e46 0x6400080150156) (w 0x19406040ab8132 0x19642d886b012e 0x504663832b0181 0x1fc032875d1536)) (q (w 0x6c00a815d016e 0x26400086970e46 0x1a4200cc0190156 0xbac0ee872703f6) (w 0x1a7c1b384ac8037 0x166c12f8b470dc6 0x128c35e806588d6 0x17d42ea85d70bee))))) (q (q (q (q (w 0x1fe34b871705d2 0x1d541b58a150b35 0x175c03f88070133 0x20142fb80d30bea) (w 0xb043e1880b1012 0x1c5c00c85030b12 0x5fc00480150d2e 0x2f4267407f85d2)) (q (w 0x1b64055c1d90046 0x1d740a081b70c42 0x14645c0825f04c2 0x1fc10f811b1536) (w 0x1c8c00c850305d2 0x11e431486770d2e 0x1fe000800f02fe 0x9843ae86450155))) (q (q (w 0x4745a0832b04be 0x1fa44aa8a9b1702 0x3c03f881710ce 0x18a433b80190a06) (w 0x1fe0bf800108f2 0x5743c581a50241 0xf52055c07f002a 0x1d3c5c080b50052)) (q (w 0x78410f875d0cb2 0x149404b87430842 0x98c26d83cf07de 0x2ac08d832d0282) (w 0x1a5c391868705d2 0x128c35484790c52 0x6403f8aa902fe 0x1d7a014c0150002)))) (q (q (q (w 0x2a6c13184db07de 0x1fc014881710ea 0x2002014c0150002 0x6400084e70012) (w 0x26b203fc0150052 0x6b402587490f22 0x139c29988091456 0xb0400c80150e62)) (q (w 0x2a6a04bc0010052 0x2f942b58bd104ba 0x3c126896b012e 0x54160873109be) (w 0x601480190002 0x1fc4a98525002d 0x400a80190052 0x3e28585c68003))) (q (q (w 0x143d88cbb1601 0x5e24884d2802b 0x1c8c017805d010d 0x5fc34b80eb0e2e) (w 0x143db87a30f7e 0x23bc34380168033 0x3ac02984691226 0x5a4255824d0d2e)) (q (w 0x1e8c3df8019014a 0x5426487b70f66 0x43200ac00504ca 0xb5c1a4851309be) (w 0x221c03d80810ae2 0x23241d3851f0a56 0x1a9c35e82651372 0x3ac36a86fd11ba)))))) (q (q (q (q (q (w 0x1cac34b84ab0946 0x32ec3d987a30f52 0x5e0bf87b108ba 0x14ac32482ef0b35) (w 0x26e410f88c90ade 0x12ac48988dd04ca 0x1ec465d80171312 0x1e8c3d487bf0002)) (q (w 0x5428180050f66 0x6bc2bb863e802f 0x134c17985eb093a 0xcb42348a97001a) (w 0x1bf438b872304ca 0x1efc34b80eb0d0e 0x24400287b30f46 0x2d4a006c0170992))) (q (q (w 0x2e1c255869311ba 0x1d041ee8bf1002a 0x741938005001a 0x740028cd50002) (w 0x26fc426400d8002 0xfdc31240158fce 0xd44457833f1062 0x5e0bf84a30d7a)) (q (w 0xb7415182b10021 0x257c00a801701ba 0xbec01987f112ba 0x13b4000801d137a) (w 0x55420e401183aa 0x2a4c337883106fa 0x18c0088989043e 0x1d43f8800903aa)))) (q (q (q (w 0x227c01984ab0de2 0x400e89bd05f6 0xd425f4011801a 0x3e40678c7d024e) (w 0x26f417d87f10022 0x460068001003a 0x5626089fb0f61 0x307c4c489070ac5)) (q (w 0x96410a821f09be 0xd4403a82550a1a 0x1ec200bc26502fe 0x4b46668a5f0016) (w 0x9ec28c862b04a6 0x541be824d0cf6 0x122a005c4ab0d4e 0xcfc1fb8601006e))) (q (q (w 0x22741a882dd01ba 0x2c0bf40198956 0x2c32c89888017 0x5c0ed801904f6) (w 0x2274008801506fa 0x12ac48988dd0d4e 0x26f403a803305f6 0x34000801d02fe)) (q (w 0x135c21989e28017 0x4627e808b1396 0x400e800d0016 0x136c17d803e8017) (w 0x7400688b70e7a 0x137c58940158002 0x35200bcb9905ba 0x19f461b888b00aa))))) (q (q (q (q (w 0x8544e789570afe 0x5c0ed81ed04aa 0xe3c05c883107fa 0xbec0048c89068e) (w 0x11449284ab11ba 0x400e883b02fe 0x26f400685c50016 0x5e00a87f100c6)) (q (w 0x16e441883910fd5 0x15ac1ec87210f62 0x99428f85911192 0x37416d8b990a36) (w 0x1bf43f881d5002e 0x128c31380750d2e 0x400e883b06be 0x5400685c50016))) (q (q (w 0x1fc405f8009137a 0x34000801d05f6 0xbd41514017937a 0x7c4081803105ba) (w 0x1e000801d000e 0x139c10f809d0a39 0x1c1af80171312 0x2425588dd1076)) (q (w 0x1d43f880150016 0x744de82fb0b8a 0x32200bc00d0002 0x280c3e985ad0456) (w 0x13a43458b8513ba 0xa6000801d015e 0x76c28d851f0fb5 0x1bac33186fd04aa)))) (q (q (q (w 0x1d44c4821f0dea 0x230c05c81d4807f 0x30cc2a284df1062 0x74004835f007e) (w 0x262403a87f10002 0xd1c0348029113e 0xbec00b883b01ce 0x400e89bd0fe2)) (q (w 0x5400685c50016 0x7400680150022 0x42ec400b8002 0x1b4a005c00b001b) (w 0x87403d86670092 0x2cc07986310006 0x128c39a86bd14da 0x1174009817f0002))) (q (q (w 0x1e9c3df87b10176 0x5fc3d187a90002 0x1bfc08c80050f6e 0x16fa001c0050016) (w 0x464de873d07de 0x140bf800b0006 0x1401287be8007 0x87c0e88b988027)) (q (w 0x56004898909ce 0x21545b084df0271 0x27442bc856b046a 0xbc30781170c12) (w 0xbc400380150a96 0x4c16f832b05de 0x1e8c3d487bf0b12 0x18a434b872302fe)))))))) (q (q (w 0x22dc3d887f108f2 0x22ea003c00b000a 0xaa405a825f04c2 0x11d432c875d0386) (w 0x194405a81968027 0x19643ae807b0102 0xcac17888b5188a 0x1c5fc821f0026)) (q (w 0x1efc00087b108ba 0x5fc3d987a30f52 0x1423c86630a06 0xc002800b0dfe) (w 0x2c002817f0022 0x7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,16644522142),(4,215),(5,1966266),(6,1523871),(7,123705662513182),(12,616549756904131712820284547159),(13,544983937114783785),(14,1490998),(15,98410049232918),(17,58830448975883),(18,544998783340699704),(21,1058472920454586482),(25,126458870874214),(27,1612416774937829446),(28,108210298300753607003660310),(29,1042420474522404676952757035030),(30,128657961238634),(32,123709756260466),(34,420),(37,1121523862712033394),(38,925752),(39,20268843043),(40,1121528813870391411),(43,127243907144467899847467039),(44,69521278372114504304230430),(45,9187564043222757023858),(47,213857293451279),(48,1121495823554912406),(50,31242039584734659617632267999813000101054575444002),(51,1360145918250639405),(53,1121528813869957273),(54,2373289539141448770144299003297798),(55,10604478608),(57,119856431841311),(58,123157785854010),(59,1035951619084959772),(60,1121528813870047385),(66,20267163662),(68,8634116644881075945578),(70,596753294007457792766359249038),(73,166031691923473),(74,1121528812058116210),(76,20106845326120701002165820349913399330),(77,4206335084793312657414),(79,581898015048859899945064489075),(80,1382623778508455942),(81,202317723639856),(82,10604478578),(91,16175079643),(92,986401031759044747),(98,529902114440348990474774806673),(99,1085491219884883999),(101,132505781616671),(107,1121524415823773900),(112,963870386419859479),(115,136903493353586),(117,8121098313),(127,824242854582894622),(128,2080587798),(131,8892389116447519326322),(132,2332732150293357327472211335110666),(136,15101288606),(137,136354475524216),(143,91282533466039573832663054),(146,1630361895557357613),(149,594266835975539356250196213894),(151,981886983817388059),(152,481935193746432026),(154,1085493960879374364),(161,143611321533501596293037899782),(163,222846737750257574251306500102),(164,74962256311735307656568946),(167,12214067226),(168,63229099728949),(172,32342455257716895141478406),(174,16175079581),(185,15100420203),(186,616546129204241082510698749982),(187,8855148803293459177502),(190,7707615265637448918256859648426012),(191,86),(196,517972787127312415),(203,1823976541990764550),(205,9187564045424129581225),(208,458797),(234,1008893187748610182),(235,74961296734192629461532694),(236,194621209362531),(247,1058472921126355058),(249,100066833784966),(250,132506251935900),(254,1747451636638908488),(265,8892371075658583056529),(273,1630361895557357579),(274,10994750418568285085706),(294,416),(295,8892389092256384262289),(298,166033839439910),(310,128100688592944),(315,8855374001421467893896),(316,126454441230353),(325,36272091640008663909163026),(326,11289920815357093109778),(329,1035927979517337616),(333,1017931725836279922),(336,819754100241612915),(342,1121531011081502901),(345,1058466323184050376),(351,1121520566727778418),(359,2121223767992764310939437550431490912765405526086788464646),(363,1540279456911474758),(369,517972787932479526),(379,9187564043223428407410),(393,1558296054712647754),(394,1294488),(408,9150643533478043730034),(410,247614305093047990154204168202),(411,58829979705429),(415,47834259308566),(419,14228750536),(451,104584702257691367991140371),(466,1630361895557537869),(476,1540278906820018198),(481,1753174),(482,1396182408629731369),(483,183623811153990),(484,183623811153934),(490,6774572423133787505701352387002382),(497,14942272545964605792262),(526,8080637785666051260531),(548,66528171720760),(561,1117024659453141020),(569,30790016974870),(570,66528238829624),(572,432),(580,14315123814493904920648),(581,124258908258418),(587,1080993118353334442),(593,428),(597,424),(600,19109721492803252088451594549830238214),(604,1585320400987529296),(608,1504258906229653535),(610,12618090908207934595091),(627,15705333875),(628,129208120270962),(629,15705358563),(630,15436898419),(638,15100780689),(650,1044962122311057585),(651,8855491120853322301482),(675,6288161063098064325695458599387167),(683,311),(704,1121528812594897041),(709,136354274082847),(710,127006882013353),(713,202317723697232),(715,132501755527199),(717,458800),(724,136901345615986),(733,986399382491603083),(738,16107421808),(742,13872496542212319518776),(745,9150643533478379274354),(749,136905641074802),(771,63779258458189),(781,2312442300355490579888528234397714),(787,3514655),(796,1117015865104793657),(806,11031603344631304355874),(812,7181131826),(813,4243188036150804275226),(817,3547439),(825,8634058098082430205982),(832,569507429509121542460664840206),(840,3221569574),(843,413),(851,3481935),(852,3514703),(856,9187564043223227007144),(857,711649014735487006),(861,3449175),(862,3514711),(865,56628540211214),(866,3416411),(867,3800421136335905357838),(868,3514715),(869,69521499588894111855689750),(872,3514721),(874,544988887400505424),(878,3449191),(880,24092540976),(884,297137347494716228791800496162),(887,157232243359766),(892,8671014676762847412338),(895,132506251935774),(900,3416435),(914,1504261105521393678),(915,66527433523256),(917,1058472916629209118),(920,9187564044875917443254),(921,17044175241230),(924,517970588104065111),(942,7181131802),(946,126453501706271),(950,30238918754318),(963,100956448811631300309286926),(967,8892253978219175354504),(978,132506252345501),(1001,98967590625448),(1009,36271648796553706417479720),(1014,111834161457776018038775858),(1016,15033680028),(1024,9187564043226314358899),(1043,517964540790104090),(1045,846816880043695580120248672326),(1046,132505379938449),(1047,1666451723256750181),(1048,123159933337690),(1068,131951999713392),(1072,15101296721),(1076,8043744285425212391538),(1087,1504264404458881094),(1091,100956448816204169169207310),(1093,98967590600871),(1102,3481959),(1109,1080993112984207494),(1111,12618090917005437362198),(1115,15033680016),(1118,1396182408629731366),(1121,1017933924591100018),(1124,62129386946608),(1126,1017933926604423282),(1127,3449143),(1134,3481903),(1136,1058470170803519626),(1138,16107610289),(1142,9150593984536427307062),(1143,3416445),(1147,15101288605),(1150,13577884630818692595808),(1152,62129588412464),(1153,8633787858466026315806),(1170,3449203),(1186,202317723697256),(1197,1612345298024849463),(1201,828761847775830152),(1205,3416427),(1207,16107307057),(1209,124259109585010),(1210,202317723689040),(1213,136349911810079),(1220,128657894129770),(1221,1843405),(1222,9187537021627811831922),(1223,1121528814138876018),(1226,981871586695684126),(1228,183623408467999),(1238,75264524655623512339390578),(1244,202317723697249),(1245,111230030553349177599197214),(1246,15033680024),(1248,1121495823554912392),(1254,9187577556224219463794),(1261,136904701657257),(1263,1121520564311597170),(1264,8671014676764995158130),(1266,136905574195431),(1268,819742001720664094),(1271,208914994700379),(1288,136904768725107),(1294,1121520564580032626),(1295,886440030384621484789832400926),(1297,7584178268),(1302,136905372541043),(1305,2028466291749552949036331521163270),(1307,1666466567536140370),(1308,1008926170479853643),(1309,16711614581),(1311,8855495625552462184620),(1317,1116992773749678110),(1319,8338910223695174844530),(1330,12619077197077225750535),(1339,1085496717980950733),(1343,9187537018878160076914),(1351,1396214294534086678),(1356,9150593986729276547159),(1360,1085481871217631337),(1372,1044962122311057576),(1375,1085496718383489169),(1377,1504258906229702670),(1379,517963990832963606),(1384,13651712138410866925650),(1386,136905372786914),(1394,481941790816395278),(1396,1085496717980688557),(1418,136904701190297),(1420,131956429013104),(1450,136905573703833),(1456,1062978719843827884),(1468,1035951071812124711),(1474,129207784546474),(1475,10604380175),(1479,517972787932618807),(1486,1035914781552861214),(1487,810742502202261534),(1494,127004733890631),(1510,8892141388778314014750),(1519,124806650757288),(1522,1630362445917470779),(1526,4219186909172772639737895221051422),(1544,1008905284121591904),(1549,11437373169657520111647),(1551,123155906297871),(1563,8855373998670809776268),(1569,1044962122311319761),(1583,136905372278937),(1588,21475762232),(1604,959367886237016214),(1629,1080950778497736734),(1647,126454441230433),(1653,104580717184511244448808986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x141a002c2230211 0x13845f2825d1542 0x1d40058989023e 0x238451685ba800f) (w 0xb3a008c00b0006 0x209c076842706d2 0x4f41fe88af0e72 0x44418882f033e)) (q (w 0xdf426283cf000e 0xcc26083511586 0x179c3f880750332 0x1af435484ed0012) (w 0x1c244b584a30d92 0x214255889d049a 0xc0bf84790cc6 0x209c06340078106))) (q (q (w 0x13f405b8487025e 0x2c2cb800709ae 0x32241a3400782fe 0x441c88a2d01fe) (w 0x26f417d84ed14ee 0x1c3f88001003a 0x27ba008c00b0006 0x1a5c39188311476)) (q (w 0x744de82fb0f62 0x1432c40138002 0x240c1718151024a 0x1ea400980111312) (w 0x25ac5ce87b70f66 0xc0bf8007049a 0x1600580070dfe 0x400e80791379)))) (q (q (q (w 0x144001800b000a 0x1600580050006 0x2c45b85970dfd 0x29fc01b8abe800f) (w 0x23a008c3e70336 0x1e3c05385bb0062 0x47c1c0825d1062 0x13041be80111312)) (q (w 0x198c353889d0106 0xcc1a884790956 0x1a419d807502fe 0x26f417d809507ce) (w 0x400e80a502ba 0xc003800b000a 0x16c10986b08023 0xdc5b0401385ee))) (q (q (w 0x2542bd8581157e 0x22741a882fb01ce 0x26f400980330956 0x2940ae8001003a) (w 0x2c0018007000a 0x9c054401582fe 0x640ea8bcd0042 0x5fc05c88c313be)) (q (w 0x400e89bd05f6 0x2c1f380a50676 0xcdc1454017800e 0x2d400b883113de) (w 0x13ac3ae865904f6 0x1a5c39180151312 0x4c01980110f62 0x26f403a82fb012a))))) (q (q (q (q (w 0x1c00280a502ba 0xc2f3817f003a 0x6006800b0002 0x8a40004003860a) (w 0x1e1168000800b 0x2005c1570001 0xc146400d8636 0x4e19180008023)) (q (w 0x200ac3250001 0xc7c0004017862e 0x8650e80008033 0x2013c003028d) (w 0xc0a14029849e 0xde001861a805f 0x201fcae90001 0xc11240018536))) (q (q (w 0x13f42c584d68007 0x3bc19f4049814a 0x20ac54c88ed07fa 0x14625186bd0786) (w 0x1b0a029c5470fe9 0x193400140558106 0xb84162405d846e 0x125c006406984fe)) (q (w 0x1dc5bc4075842a 0x1d203bc1e50526 0x1dc165825504f6 0x3bc0cf8195033a) (w 0x237400e817f09da 0x1d602288cf0956 0x13343a0800f0f61 0x1742c9860d0126)))) (q (q (q (w 0x95412c82e50086 0x794634826500d2 0x1d43d187b30f6e 0x23bc2e2801d0a96) (w 0x1a5c37e8687049a 0x11446784ab11ba 0xf601e898880bb 0xb94143807d02b2)) (q (w 0x1a412a82cb04b2 0x67405180771836 0x3bc132819f032a 0x1a5c37e801d02fe) (w 0x11446784ab11ba 0x7945ce82e280d3 0x1a403ac7b70f72 0x171400e817f00ba))) (q (q (w 0x1e619586c280ef 0x1f666f81950269 0x794164808300f1 0x233c0bf801d01de) (w 0x1e603b807d008a 0x943d8815d03e9 0x1fe0bf87bf13d2 0x1fc37f8c5f1379)) (q (w 0xfe276803f173e 0xfc03fcb8f0f71 0x5fc00e80790f6e 0x794348403f80ee) (w 0x12ac46e825680ef 0x2d5451682ac80f3 0x15602a807c810b 0x21637f80851379)))))) (q (q (q (q (q (w 0x2e140428a4b0b35 0x1543db8077042a 0x1de01f801d09da 0x1dc0bf805500e9) (w 0xcac60d4055803a 0x1f40f28045119e 0x1efa03ac01d02fe 0x1ec43f8802500c2)) (q (w 0xb2406e80e10dfe 0x7941958045119e 0x2401f80750f6e 0xfe02a801d02fe) (w 0x1a4436405580ba 0x17601f80550f6e 0x171403f805500d1 0x15402e817f007e))) (q (q (w 0xe41dc403f803a 0xe4400385648073 0x156014806a800f 0xff456a8a3713c9) (w 0x13dc4a2885e80bb 0x1fb4262406189ea 0x78c01382870802 0x1e412c804703b6)) (q (w 0x189c0778c1f0dde 0x11e433184a30d7a 0x11e0bf8045124a 0x11e4331804f0222) (w 0x9940ca819f08d6 0xc2c840698b8a 0x65c28d86550a3e 0xcfc0ed81e30692)))) (q (q (q (w 0xe1c03c82590276 0x20c460f86ef07fa 0x1b2435e862701de 0x1bf423c86630946) (w 0x1ca001c17f0d2e 0xf3c136406b89fa 0xc26b84db1422 0x1a423c8663009e)) (q (w 0x742e2819f04ca 0x181c19a40038a96 0x4041c3813b08b2 0x99402340698b96) (w 0x6540cf801d0b8a 0x23dc23c8663009e 0x654001846b08c6 0x1714034883080e7))) (q (q (w 0x189c004811300a2 0x13c25186c90d7a 0x11401d84790cc6 0x3bc34b86fd00c2) (w 0x2182028c17f003a 0x12c418983c9090e 0xe1c19f836506a6 0x189c041806b07fa)) (q (w 0x128c36486bd0d52 0x18423c8663009e 0x11401d86970dfa 0x118c028817f01de) (w 0x74001819500e6 0x11c00e40038a06 0x1714132811108d6 0x198c0278195033e))))) (q (q (q (q (w 0x624418403b88f2 0xf44ba83cf09b6 0x5fc34b86fd0b8a 0x139a001c0030076) (w 0x5f201dc80100aa 0x44c02b845908be 0x1fc44de884b0076 0x165c0ca819f0012)) (q (w 0x1c8c088817f003a 0xc2358697008a 0xf541d18312807b 0x11e1a983351466) (w 0x20b408987a512f5 0x174023842108b2 0x4dc09d833f105e 0x2b1c35486c9124a))) (q (q (w 0x128c022873307fa 0x20c3b6803d0196 0x3bc00480030b2e 0x53a001c17f003a) (w 0x4c001803f025a 0x1400c800c8007 0x17c1b181fc807b 0x11e00580ad013e)) (q (w 0x145413b858d17bd 0x7dc445404f8152 0xd243f1851b007a 0xdf44e0887f0542) (w 0x11c359841d0062 0x5fc00485e7110e 0x2c00187b30f46 0x292c012403d8a3e)))) (q (q (q (w 0x15d4003803d0f7e 0x1bf425c89b90ad6 0x1ee435486d10cc6 0x128c23c86971192) (w 0x22dc3d8817f1202 0xc13289bd0fe2 0xd8c143806c800f 0x16bc2da82d7078e)) (q (w 0x146c26f834906be 0x1aa41fe81f31572 0x11449284a30d7a 0x2a4031812a804b) (w 0x2b44621403d986e 0xc3d783fd0012 0x11e0bf8045124a 0x73417f80350079))) (q (q (w 0x1ecc3d18009004a 0x1ebc4de87f1116e 0x221c040804700e2 0x128c35484790cc6) (w 0x9940bf88c90a3e 0x1eec00e8cbb000e 0x5d2012c0030f62 0x239413b804f005a)) (q (w 0x11c01280310152 0x1c44de87f1116e 0x1aa423c8663110e 0x1c464851f0946) (w 0x1eec13287b11976 0x17c1ea40258006 0x1b542e680e90912 0x292c0eb80eb08ba))))))) (q (q (q (q (q (q (w 0x1aa438b80250f7e 0x1ebc1fe84a30d2e 0x5fc004801d000e 0x32ec3dd87b30f46) (w 0x1e00980030f62 0x2c3d7865b00b1 0x960bf8009025a 0x1ec40128013007d)) (q (w 0x1c00180258fe2 0x112400989e8800f 0x2401d87bf08ba 0x22dc00187b102fe) (w 0x9400389bd0fe2 0x3c03740078006 0x26ec1e78786801f 0x3c27e84db170e))) (q (q (w 0x128c3548265000e 0x1a5c37e84790cc6 0x72012c0030f76 0x3c27e801302ee) (w 0xc01287b7000e 0xe00180070dfe 0xa003c3510071 0x14e41594003802a)) (q (w 0x3e4ed86f914fe 0x1b5c19a81d90749 0xb600a8314804b 0x1f4c19d853b13c1) (w 0x13a40108005147e 0x18042ed80d6800b 0x3a018c0030bfe 0xc2748013057e)))) (q (q (q (w 0x233400b8972801f 0x29dc0838346802f 0x5e00184e9002e 0xd1c455838f14fd) (w 0x26340158001162a 0x600184e9005a 0x276c5c280d70df1 0x27342ed8001000a)) (q (w 0x7ba000c00309d2 0x1b82002c003001e 0xe2015ca1f04ca 0x201ac6bb0dba) (w 0x6001898f001e 0x9ec19885d312c5 0x294016814908e6 0xc00e817f01de))) (q (q (w 0x3e0cf80010c72 0x122c52780d10189 0x13a401683310ba6 0x3c00b801f0006) (w 0x22dc00480010c72 0x67c00e817f01de 0x197446780348003 0x5fc60f835104b2)) (q (w 0x740bf80ef04ca 0x4019819f16f2 0x317c2d48c10801f 0x2c64014802d0006) (w 0x22dc00180a5001e 0x155c60d400f833e 0x45bc800f0c72 0x60bf801d033e))))) (q (q (q (q (w 0x256c04080e90135 0x1b0c0218003000e 0x7940bf826504aa 0x1c06e8174801f) (w 0xc39587b7005a 0x237400787bb0052 0x12ac46786bb0dba 0x22dc052854b008a)) (q (w 0x1cac3db817f003a 0xda007c0030002 0x22f416480b10342 0x11d446785270bae) (w 0x292c22e80450e4e 0x1edc0f2800f0226 0x1e8c3d9872b0f62 0x5fc001801d0002))) (q (q (w 0x1a0436382788003 0x136c5c3896f079e 0x740bf800509fa 0x294009800102ba) (w 0x402480058006 0xaa007c0030026 0x1edc52587bb03ca 0x574002800f0e56)) (q (w 0x294009801d0002 0x2f7a000c0030012 0x1cc44d6805b04e2 0xb400185330096) (w 0x3e0038032800b 0x9c17080b508e5 0x8840f181dd0dd2 0x1bbc03c82590432)))) (q (q (q (w 0x67c3e780ef183e 0x128c31384ab11ba 0x9944ba836b02fe 0x140c0028b1911fa) (w 0x1bf42f38169116e 0xc052819f0d2e 0x11ac00e80011312 0x1aec46780ef001e)) (q (w 0x5fc00e80450dba 0x26641108334801f 0x145c19b838707a6 0x1f3c42589891472) (w 0x11435d824d0d8a 0x128c31384ab0d4e 0x25d458c883102fe 0x1bf445b80051632))) (q (q (w 0x40cf89890d2e 0x2b401b4017801e 0x9ec15382e5149e 0x2de436580671836) (w 0x3c00b84eb0066 0x11425588cf11ba 0x3bc0cf884b0f9e 0x7400089890012)) (q (w 0x25d2007c00302fe 0x22dc0028b191976 0x3c34b86fd0f62 0x288a002c0011312) (w 0x1a5c37e8975099a 0x1c40468bec802f 0x1eec4168bcd15ca 0xcc01082bf002e)))))) (q (q (q (q (q (w 0xb4005800509d6 0x22dc4c48003014a 0x5fc00e800f0f62 0x1ec017400b8002) (w 0x2b941ff843f14ca 0x19cc6758381000e 0xc05281691312 0x233c12686c50f46)) (q (w 0x1a9c02286dd0d76 0x20c4000817f0956 0x1401987b1132a 0x1600e800f0016) (w 0xe140118bad1331 0x1a9c37780b5004e 0x76c0f18b790956 0xba43e780531836))) (q (q (w 0x5a44c4846b033e 0x140898003014a 0x189c02288cf01de 0x5fc00e80010946) (w 0x4ec1f18024800f 0xcdc1c387251332 0xc60f8a390262 0x25ac362898902fe)) (q (w 0x1a9c02286bb049a 0x425186270956 0x7943e7884b1062 0x67c1748c1b03c6) (w 0x7402288cf000e 0x1e002811302fe 0x192005c04d1631 0x11435d87270006)))) (q (q (q (w 0x117423a85d70baa 0x88407880a0801f 0x6c16480b10022 0x233c00181dd078a) (w 0x2644184011808a 0x162439387b3001e 0x117423a85d70016 0x1c3d18a4b0f62)) (q (w 0x2e0bf80050226 0x22f416480b1006d 0x4400581e500ce 0x11d446788dd0bae) (w 0x292c22e80450956 0x1c3d187b30f62 0xc00e80050226 0x4c000898902fe))) (q (q (w 0x233c547800c800b 0x4b400c82df042a 0x21a40188079008a 0x2c544c5896f0e66) (w 0x16a427e8041170e 0xb4052815d0012 0x5fc00e80ef000a 0x13f405240078006)) (q (w 0x25d2004c003000a 0x21642c5808910c2 0x1c34b86fd0012 0x1400180a502ba) (w 0x25bc36140078002 0x7427e8b870eca 0x1400180a502ba 0x5cc3dd4007800e))))) (w 0x2940ae80070f72 0x4c00280010006 0x2a 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h23 h30 h32 h39 h55 h59 h61 h62 h95 h96 h97 h108 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4048,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z998 82),Z2080,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R u39 (R u23 Z319 23) 39),Z1242,(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨Z545,(R Z1441 u96 96),(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨Z724,(R u39 Z1866 39),Z2795,Z3938⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4091,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z1039 23),Z2117,Z3328⟩,⟨(R Z400 u80 80),Z1285,Z2356,Z3670⟩,⟨(R Z612 u80 80),(R (R Z1548 u96 96) u126 126),Z2652,Z3868⟩,⟨(R u16 Z788 16),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4126,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),Z2185,Z3488⟩,⟨(R u65 Z443 65),Z1341,(R u63 Z2398 63),Z3726⟩,⟨Z638,(R u98 Z1739 98),Z2692,Z3897⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1962 39),(R (R Z2960 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨Z244,Z4146,Z244,Z244⟩,(R u32 (R u23 Z1187 23) 32),Z2233,Z3542⟩,⟨Z519,(R u32 Z1395 32),Z2499,Z3792⟩,⟨Z667,(R (R Z1795 u97 97) u103 103),(R (R Z2748 u119 119) u125 125),Z3918⟩,⟨Z926,Z2037,Z3007,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1008 82),Z2093,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨(R (R Z349 u87 87) u103 103),Z1254,Z2330,Z3615⟩,⟨Z551,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨Z735,Z1877,Z2859,Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1058,(R u34 Z2131 34),Z3339⟩,⟨(R Z404 u80 80),(R u18 Z1297 18),Z2364,Z3686⟩,⟨(R (R Z616 u80 80) u108 108),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2664,Z3876⟩,⟨(R u32 (R u16 Z794 16) 32),(R u98 Z1932 98),Z2921,Z3965⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1119 82),(R Z2196 u59 59),Z3495⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),Z2435,Z3739⟩,⟨Z645,Z1746,Z2699,Z3902⟩,⟨(R u82 Z902 82),(R (R u39 Z1982 39) u55 55),Z2965,Z3996⟩⟩,⟨⟨⟨Z288,Z4150,Z288,Z288⟩,(R u32 Z1197 32),Z2249,Z3560⟩,⟨Z528,(R u32 Z1401 32),Z2525,Z3800⟩,⟨Z671,(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3923⟩,⟨Z937,Z2054,Z3085,Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4060,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1012 82),Z2102,Z3317⟩,⟨Z353,Z1267,(R u62 Z2335 62),Z3620⟩,⟨Z558,(R u95 Z1474 95),Z2630,Z3848⟩,⟨(R (R Z772 u80 80) u111 111),Z1898,(R (R Z2881 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨Z172,Z4117,Z172,Z172⟩,(R Z1071 u87 87),(R u98 Z2152 98),Z3427⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),(R Z2378 u126 126),Z3697⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),Z2673,Z3881⟩,⟨Z830,(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z3972⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4136,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u23 Z1130 23),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3505⟩,⟨Z488,(R u95 Z1372 95),(R Z2456 u64 64),Z3762⟩,⟨Z651,(R u39 Z1763 39),Z2719,Z3909⟩,⟨(R u82 Z909 82),(R u39 Z2013 39),(R u62 Z2971 62),Z4000⟩⟩,⟨⟨⟨Z300,Z4156,Z300,Z300⟩,Z1227,Z2294,Z3575⟩,⟨Z532,(R u32 Z1412 32),Z2541,Z3806⟩,⟨Z715,(R u98 Z1828 98),(R u62 Z2761 62),Z3930⟩,⟨Z963,(R Z2058 u103 103),(R (R Z3092 u59 59) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4081,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z1027 23),(R Z2111 u97 97),Z3323⟩,⟨Z383,Z1277,(R u62 Z2343 62),Z3639⟩,⟨Z565,(R u95 Z1487 95),(R Z2644 u123 123),Z3860⟩,⟨(R u32 (R u16 Z783 16) 32),(R (R Z1904 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨Z186,Z4121,Z186,Z186⟩,(R u18 Z1089 18),(R Z2166 u108 108),Z3465⟩,⟨(R u1 Z426 1),(R u82 Z1329 82),(R u63 Z2388 63),Z3718⟩,⟨Z632,(R u34 (R Z1729 u2 2) 34),Z2681,Z3885⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),Z2947,Z3976⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4142,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2226,Z3536⟩,⟨(R Z509 u66 66),Z1381,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3774⟩,⟨Z656,Z1781,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z2019 39),Z2989,Z4005⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4163,(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1233 u87 87) u96 96),(R Z2302 u61 61),Z3589⟩,⟨Z541,Z1428,(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨(R Z720 u80 80),(R u98 Z1841 98),Z2776,Z3934⟩,⟨(R u18 Z971 18),Z2065,Z3112,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4051,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),Z2086,(R (R Z3123 u108 108) u128 128)⟩,⟨(R u39 (R u23 Z320 23) 39),Z1247,(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨Z546,(R Z1442 u96 96),Z2594,Z3830⟩,⟨(R u16 Z725 16),(R u39 Z1867 39),(R Z2801 u126 126),Z3940⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,(R u34 Z2119 34),Z3333⟩,⟨(R Z401 u80 80),Z1286,Z2357,Z3680⟩,⟨(R (R Z613 u80 80) u108 108),(R u127 (R u95 Z1592 95) 127),Z2653,Z3873⟩,⟨(R u32 (R u16 Z789 16) 32),(R u34 Z1916 34),(R Z2911 u128 128),Z3961⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4127,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),(R Z2191 u59 59),Z3489⟩,⟨(R u65 Z446 65),Z1343,(R u63 (R u39 Z2399 39) 63),Z3733⟩,⟨Z639,(R u98 Z1740 98),Z2693,Z3898⟩,⟨(R u18 Z891 18),(R u39 Z1971 39),(R (R Z2961 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z275,Z4147,Z275,Z275⟩,(R u32 (R u23 Z1190 23) 32),Z2240,Z3543⟩,⟨Z522,Z1398,Z2511,Z3794⟩,⟨Z668,Z1799,(R Z2749 u119 119),Z3919⟩,⟨(R u23 Z934 23),Z2051,(R Z3016 u126 126),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4057,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),Z2094,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨(R (R Z350 u87 87) u103 103),Z1259,Z2331,Z3616⟩,⟨Z554,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨(R Z750 u31 31),Z1886,Z2872,Z3945⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1059,(R u34 Z2134 34),Z3341⟩,⟨(R Z405 u80 80),(R u18 Z1303 18),Z2368,Z3688⟩,⟨(R (R Z617 u80 80) u108 108),(R u32 (R u16 Z1623 16) 32),Z2665,Z3877⟩,⟨(R u32 (R u16 Z796 16) 32),(R u98 Z1936 98),Z2922,Z3967⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4133,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1120 82),Z2211,Z3496⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),(R u16 Z2448 16),Z3745⟩,⟨Z646,(R u39 Z1751 39),Z2700,Z3904⟩,⟨(R u82 Z903 82),(R (R u39 Z1983 39) u55 55),(R u62 Z2966 62),Z3997⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4153,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1200 32),Z2276,Z3561⟩,⟨Z529,Z1403,(R Z2537 u97 97),Z3801⟩,⟨(R u16 Z675 16),(R u34 Z1811 34),Z2753,Z3924⟩,⟨Z941,Z2055,Z3086,Z4014⟩⟩⟩,⟨⟨⟨⟨Z88,Z4061,Z88,Z88⟩,Z1021,Z2103,Z3318⟩,⟨(R u16 Z362 16),Z1268,(R u62 Z2337 62),Z3632⟩,⟨Z559,(R u95 Z1475 95),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨(R u16 Z779 16),(R (R Z1899 u97 97) u103 103),(R (R Z2883 u55 55) u64 64),Z3952⟩⟩,⟨⟨⟨Z176,Z4118,Z176,Z176⟩,(R Z1072 u87 87),(R u98 Z2160 98),Z3441⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),(R Z2379 u126 126),Z3704⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2678,Z3882⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4137,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u23 Z1141 23),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3517⟩,⟨Z489,(R u95 Z1373 95),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3763⟩,⟨Z652,(R u39 Z1764 39),(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨(R u82 Z910 82),(R u39 Z2014 39),(R u62 Z2972 62),Z4002⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4158,(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1229 u87 87) u96 96),(R Z2297 u61 61),Z3577⟩,⟨Z533,(R u32 Z1413 32),(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨Z716,(R u98 Z1829 98),(R u62 Z2762 62),Z3931⟩,⟨(R Z964 u87 87),(R Z2059 u103 103),(R (R Z3093 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4083,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,(R Z2112 u97 97),Z3324⟩,⟨Z385,Z1280,(R u62 Z2345 62),Z3641⟩,⟨Z593,(R Z1498 u125 125),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u16 Z784 16),Z1905,(R (R Z2907 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4122,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),Z2170,Z3467⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),(R u63 (R u39 Z2390 39) 63),Z3719⟩,⟨Z633,(R u98 Z1735 98),Z2682,Z3886⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),Z2948,Z3977⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4143,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2228,Z3538⟩,⟨(R Z510 u66 66),(R u95 Z1384 95),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3784⟩,⟨Z657,Z1782,Z2732,Z3914⟩,⟨Z917,(R u39 Z2020 39),Z2994,Z4006⟩⟩,⟨⟨⟨(R u39 (R u23 Z316 23) 39),Z4165,(R u39 (R u23 Z316 23) 39),(R u39 (R u23 Z316 23) 39)⟩,Z1235,Z2307,Z3591⟩,⟨Z542,Z1430,(R u98 (R u82 Z2577 82) 98),Z3823⟩,⟨(R Z721 u80 80),(R Z1850 u108 108),Z2782,Z3935⟩,⟨(R u18 Z983 18),Z2067,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),Z2089,(R u62 Z3194 62)⟩,⟨Z328,Z1248,(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z547,Z1447,Z2598,Z3832⟩,⟨(R u16 Z726 16),(R u39 Z1868 39),(R Z2804 u126 126),Z3941⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1048,(R u34 Z2125 34),Z3335⟩,⟨Z402,Z1288,Z2359,Z3682⟩,⟨(R (R Z614 u80 80) u108 108),(R u127 (R u95 Z1595 95) 127),Z2655,Z3874⟩,⟨(R u32 (R u16 Z791 16) 32),(R u34 Z1917 34),Z2912,Z3962⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4128,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1114 82),(R Z2193 u59 59),Z3491⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2401 63),Z3735⟩,⟨Z640,(R u98 Z1742 98),Z2696,Z3899⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1976 39),(R Z2963 u125 125),Z3986⟩⟩,⟨⟨⟨Z276,Z4148,Z276,Z276⟩,(R u32 (R u23 Z1191 23) 32),Z2242,Z3553⟩,⟨Z524,(R u32 Z1399 32),Z2512,Z3795⟩,⟨Z669,(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z3920⟩,⟨(R u23 Z935 23),Z2052,(R Z3017 u126 126),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4058,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1010 82),Z2096,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨(R (R Z351 u87 87) u103 103),Z1260,(R u62 Z2332 62),Z3617⟩,⟨Z556,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3839⟩,⟨(R u95 Z762 95),Z1887,Z2878,Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,(R u98 Z2148 98),Z3422⟩,⟨Z406,(R u82 Z1316 82),Z2370,Z3690⟩,⟨Z618,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2670,Z3879⟩,⟨(R u32 (R u16 Z797 16) 32),(R u98 Z1937 98),Z2932,Z3970⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3498⟩,⟨Z455,(R u95 Z1368 95),(R u16 Z2450 16),Z3756⟩,⟨Z648,(R u39 Z1752 39),Z2707,Z3907⟩,⟨(R u82 Z906 82),(R (R u39 Z1984 39) u55 55),Z2968,Z3998⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4154,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1202 32),Z2281,Z3572⟩,⟨Z530,Z1404,(R Z2538 u97 97),Z3803⟩,⟨Z702,(R u34 Z1813 34),(R u62 Z2755 62),Z3926⟩,⟨Z952,Z2056,Z3087,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4062,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,Z2106,Z3319⟩,⟨(R u16 Z373 16),Z1271,(R u62 Z2339 62),Z3633⟩,⟨Z562,(R u95 Z1484 95),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R u32 (R u16 Z780 16) 32),(R (R Z1900 u97 97) u103 103),(R (R Z2884 u55 55) u64 64),Z3953⟩⟩,⟨⟨⟨Z184,Z4119,Z184,Z184⟩,Z1076,(R u98 Z2161 98),Z3445⟩,⟨(R u1 Z423 1),(R u82 Z1325 82),(R Z2380 u126 126),Z3706⟩,⟨Z630,(R u34 (R u1 Z1669 1) 34),Z2679,Z3883⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4138,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3524⟩,⟨Z497,(R u95 Z1378 95),(R (R (R Z2483 u80 80) u108 108) u111 111),Z3765⟩,⟨Z653,(R u39 Z1765 39),(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨(R u82 Z912 82),(R u39 Z2016 39),(R u62 Z2977 62),Z4003⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4160,(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1230 u87 87) u96 96),(R Z2299 u61 61),Z3578⟩,⟨Z534,Z1423,(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨(R Z718 u80 80),(R u98 Z1837 98),(R u62 Z2767 62),Z3932⟩,⟨(R Z966 u87 87),(R Z2060 u103 103),(R (R Z3094 u59 59) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4085,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1037 23),(R Z2114 u97 97),Z3325⟩,⟨Z386,Z1282,(R u62 Z2348 62),Z3665⟩,⟨Z594,Z1532,(R (R Z2646 u119 119) u123 123),Z3864⟩,⟨(R u32 (R u16 Z785 16) 32),(R u34 Z1906 34),(R Z2908 u119 119),Z3957⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4124,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),Z2172,Z3471⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),(R u63 Z2394 63),Z3722⟩,⟨Z634,(R u98 Z1736 98),Z2690,Z3895⟩,⟨(R u82 (R u65 Z862 65) 82),Z1955,Z2958,Z3978⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4144,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1182,Z2229,Z3539⟩,⟨Z512,(R Z1391 u123 123),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3787⟩,⟨Z658,Z1792,Z2736,Z3915⟩,⟨(R u23 Z922 23),(R u39 Z2021 39),Z2995,Z4007⟩⟩,⟨⟨(R u23 Z317 23),Z1236,(R (R Z2323 u111 111) u125 125),Z3593⟩,⟨Z543,Z1436,(R u98 (R u82 Z2583 82) 98),Z3826⟩,⟨Z722,Z1852,Z2783,Z3936⟩,⟨(R u18 Z985 18),Z2076,(R (R Z3119 u123 123) u128 128),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1007 82),Z2091,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z331,Z1251,Z2329,Z3614⟩,⟨Z548,Z1464,(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨(R u16 Z729 16),Z1872,(R Z2805 u126 126),Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1057,(R u34 Z2128 34),Z3337⟩,⟨(R Z403 u80 80),(R u18 Z1290 18),Z2362,Z3684⟩,⟨(R Z615 u108 108),(R u127 (R u95 Z1598 95) 127),Z2656,Z3875⟩,⟨(R u32 (R u16 Z793 16) 32),(R u34 Z1922 34),Z2920,Z3964⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4129,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R Z2195 u59 59),Z3493⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),(R u63 (R u39 Z2402 39) 63),Z3738⟩,⟨Z643,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3901⟩,⟨(R u82 Z901 82),(R (R u39 Z1979 39) u55 55),(R (R Z2964 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨Z287,Z4149,Z287,Z287⟩,(R u23 Z1192 23),Z2247,Z3559⟩,⟨Z525,(R u32 Z1400 32),Z2513,Z3799⟩,⟨Z670,(R u34 Z1802 34),(R Z2751 u125 125),Z3921⟩,⟨(R u23 Z936 23),Z2053,Z3071,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1011 82),Z2097,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z352 u87 87) u103 103),Z1265,Z2333,Z3619⟩,⟨Z557,(R (R Z1473 u31 31) u61 61),Z2623,Z3841⟩,⟨(R u95 Z767 95),Z1888,(R (R Z2880 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1070 u87 87),(R u98 Z2151 98),Z3424⟩,⟨(R u1 Z417 1),(R u82 Z1319 82),(R Z2376 u126 126),Z3696⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),Z2671,Z3880⟩,⟨(R u16 Z799 16),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),Z3971⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4135,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,(R (R Z2218 u108 108) u111 111),Z3500⟩,⟨Z486,Z1369,(R u16 Z2453 16),Z3758⟩,⟨Z650,Z1754,Z2710,Z3908⟩,⟨(R u82 Z907 82),Z2011,Z2969,Z3999⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4155,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1224,Z2283,Z3574⟩,⟨Z531,(R u32 Z1407 32),(R Z2539 u97 97),Z3805⟩,⟨Z704,(R u98 Z1826 98),Z2757,Z3929⟩,⟨Z953,Z2057,Z3091,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4063,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z1025 23),Z2109,Z3321⟩,⟨Z380,Z1274,(R u62 Z2341 62),Z3635⟩,⟨Z564,(R u95 Z1485 95),(R Z2643 u119 119),Z3858⟩,⟨(R u16 Z781 16),(R (R Z1901 u97 97) u103 103),Z2897,Z3954⟩⟩,⟨⟨⟨Z185,Z4120,Z185,Z185⟩,(R u18 Z1083 18),(R u98 Z2163 98),Z3446⟩,⟨(R u1 Z424 1),(R u82 Z1328 82),(R u63 Z2385 63),Z3716⟩,⟨Z631,(R u34 Z1719 34),Z2680,Z3884⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z2946,Z3975⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4139,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2224,Z3525⟩,⟨Z498,(R u95 Z1379 95),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3773⟩,⟨Z654,Z1780,(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R u82 Z914 82),(R u39 Z2017 39),(R u62 Z2978 62),Z4004⟩⟩,⟨⟨⟨(R u39 (R u23 Z310 23) 39),Z4162,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,(R (R Z1232 u87 87) u96 96),(R Z2300 u61 61),Z3579⟩,⟨Z539,Z1424,(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨(R Z719 u80 80),(R u98 Z1838 98),(R u62 Z2768 62),Z3933⟩,⟨Z970,Z2064,(R (R Z3096 u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u23 Z1038 23),(R Z2115 u97 97),Z3327⟩,⟨Z392,Z1283,Z2351,Z3668⟩,⟨Z599,Z1534,Z2647,Z3866⟩,⟨(R u32 (R u16 Z787 16) 32),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨Z194,Z4125,Z194,Z194⟩,(R u82 Z1108 82),Z2174,Z3473⟩,⟨(R u65 Z441 65),(R u82 Z1334 82),(R u63 (R u39 Z2396 39) 63),Z3725⟩,⟨Z637,(R u98 Z1737 98),Z2691,Z3896⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1959 39),(R (R Z2959 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4145,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 (R u23 Z1184 23) 32),Z2231,Z3540⟩,⟨Z518,Z1394,Z2488,Z3789⟩,⟨Z659,(R (R Z1794 u97 97) u103 103),(R (R Z2747 u119 119) u125 125),Z3916⟩,⟨(R u23 Z924 23),Z2028,Z3001,Z4008⟩⟩,⟨⟨(R u39 Z318 39),Z1239,(R Z2324 u111 111),Z3594⟩,⟨Z544,Z1440,(R u98 (R u82 Z2586 82) 98),Z3827⟩,⟨(R Z723 u80 80),(R u39 Z1854 39),Z2789,Z3937⟩,⟨(R u82 Z997 82),Z2077,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
