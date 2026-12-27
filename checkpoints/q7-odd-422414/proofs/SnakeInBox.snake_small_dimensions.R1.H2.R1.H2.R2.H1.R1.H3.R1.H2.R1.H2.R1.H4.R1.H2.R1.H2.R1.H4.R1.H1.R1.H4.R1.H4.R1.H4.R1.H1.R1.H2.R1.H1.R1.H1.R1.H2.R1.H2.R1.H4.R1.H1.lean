import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15369207836) (lf 155655) (lf 155655)) (lf 123705863905425) (lf 129207314784459) (lf 132506722107568)) (node (node (lf 139279) (lf 133053390143546) (lf 139279) (lf 139279)) (lf 837764100167843978) (lf 102158438020455122562727954) (lf 3293443)) (node (lf 47830836371463) (lf 133602945163411) (lf 15101288605) (lf 3522881)) (node (lf 8043492070650799079562) (lf 12685107357) (lf 1908841) (lf 3424627))) (node (node (node (lf 79187223900077411688054791) (lf 126454441230366) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1417385) (lf 15906513101) (lf 134156727763122)) (node (node (lf 82209907429036952849072140) (lf 128657222615126) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685025453) (lf 7852433491) (lf 3391773)) (node (lf 118208171532423) (lf 16443187381) (lf 794719) (lf 3162451)) (node (lf 12684861581) (lf 680003) (lf 136904835670185) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 1335397) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 6510223437) (lf 16443416757)) (node (node (lf 5570453523) (lf 131956428636256) (lf 5570453523) (lf 5570453523)) (lf 7583703085) (lf 118211661586583) (lf 3326245)) (node (lf 1269787) (lf 101717107974297) (lf 1859683) (lf 3440993)) (node (lf 10671546511) (lf 6912925767) (lf 129758144512202) (lf 126453501706256))) (node (node (node (lf 11476885643) (lf 12214640694) (lf 11476885643) (lf 11476885643)) (lf 12416524425) (lf 123709085524113) (lf 1941693)) (node (node (lf 117108257235091) (lf 136354877866086) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 66526963769417) (lf 3424567)) (node (lf 85232590957988797898440714) (lf 1414163272302936090) (lf 1941733) (lf 3359083)) (node (lf 53328528777233) (lf 7047094345) (lf 16175177901) (lf 15369175064)))) (node (node (node (node (lf 1335431) (lf 133051376877596) (lf 1335431) (lf 1335431)) (lf 319523) (lf 119860459298954) (lf 64329148555315)) (node (node (lf 2080497671) (lf 15033172035) (lf 2080497671) (lf 2080497671)) (lf 3288703019) (lf 133605361361107) (lf 3482023)) (node (lf 84023517546404981246148614) (lf 8929043885775664726162) (lf 14698520733) (lf 3293509)) (node (lf 8043618172539877081226) (lf 1532087) (lf 66527500754985) (lf 3309941))) (node (node (node (lf 10134610055) (lf 136350046027806) (lf 10134610055) (lf 10134610055)) (lf 1876141) (lf 15906480269) (lf 66528306159669)) (node (node (lf 6493974569610265067656) (lf 123159932829786) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 14295916693) (lf 3440927)) (node (lf 7896026202252887867526) (lf 170427993702438) (lf 6376087583) (lf 3359063)) (node (lf 18144022454287) (lf 11953940565911115726914) (lf 1925227) (lf 3539327))) (node (node (node (lf 1138699) (lf 15704809578) (lf 1138699) (lf 1138699)) (lf 1035920284480454790) (lf 7584096337) (lf 13872528070710125199448)) (node (node (lf 14161191059) (lf 15436914790) (lf 14161191059) (lf 14161191059)) (lf 925745) (lf 14430027926) (lf 3457325)) (node (lf 50029859676187) (lf 136901614297241) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 18144022470673) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 136349106503696))) (node (node (node (lf 1155085) (lf 131953610063926) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 1008921229187940496) (lf 8658034801)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225475784723) (lf 52232909905947) (lf 3359035)) (node (lf 102814874558611) (lf 846779546229620890) (lf 1612345848116297798) (lf 3539307)) (node (lf 6509830169) (lf 13490512009) (lf 62129722695729) (lf 133051108442136)))) (node (node (node (node (lf 89070240874630) (lf 100066161770526) (lf 89070240874630) (lf 89070240874630)) (lf 1368227) (lf 7315497035) (lf 1666395641519685682)) (node (node (lf 87420906365067) (lf 16107044931) (lf 87420906365067) (lf 87420906365067)) (lf 4094042157) (lf 133605092909203) (lf 3522823)) (node (lf 87421443301511) (lf 7852171315) (lf 1843405) (lf 3293515)) (node (lf 10478020867438799912972) (lf 4094042145) (lf 136905372803303) (lf 3424633))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (lf 3691323431) (lf 5033746447) (lf 13724918087123332661300)) (node (node (lf 7674638256168252850312) (lf 128657491050586) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288653839) (lf 1761367) (lf 3178785)) (node (lf 101715631349911) (lf 12416639155) (lf 1843297) (lf 3359067)) (node (lf 86441664234464075638292494) (lf 1745101) (lf 1630362445917470794) (lf 10939924496))) (node (node (node (lf 2885902347) (lf 16241680498) (lf 2885902347) (lf 2885902347)) (lf 7046832169) (lf 53331750395921) (lf 136905641238713)) (node (node (lf 12013756563) (lf 16108003440) (lf 12013756563) (lf 12013756563)) (lf 7583703081) (lf 53332287348809) (lf 3457327)) (node (lf 50029859659795) (lf 1116994424628740264) (lf 1089999767986790562) (lf 3424615)) (node (lf 2214846489) (lf 127008023044231) (lf 13429720636300764741676) (lf 10939990040))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 7181131819) (lf 63228026200147) (lf 1056881)) (node (lf 17044108140551) (lf 92484965266054652776169490) (lf 1558297154224209946) (lf 3522875)) (node (lf 120409073885339) (lf 4094124061) (lf 128108608643271) (lf 3285391)) (node (lf 88521357631633) (lf 1044949476249747592) (lf 13577380161132188794928) (lf 10940022812)))) (node (node (node (node (lf 2617368583) (lf 119857371365406) (lf 2617368583) (lf 2617368583)) (lf 10773348927599370633250) (lf 1679563) (lf 134706483585203)) (node (node (lf 86871083442310) (lf 123159664394326) (lf 86871083442310) (lf 86871083442310)) (lf 11879686315) (lf 1089988771796639890) (lf 3162391)) (node (lf 118207768879239) (lf 12148170901) (lf 1679517) (lf 3457359)) (node (lf 10537361549) (lf 1441222253529661472) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 14631067738) (lf 110511187370119) (lf 110511187370119)) (lf 6912663591) (lf 1504253957957566478) (lf 16443662549)) (node (node (lf 3422740499) (lf 15033213024) (lf 3422740499) (lf 3422740499)) (lf 166029477330958) (lf 12617996333166656897094) (lf 3195173)) (node (lf 828750302635278484) (lf 12416639127) (lf 12987084341976450596896) (lf 3490139)) (node (lf 10551960965571011592206) (lf 1630279) (lf 1630361895557480490) (lf 119856431841296))) (node (node (node (lf 13624254603) (lf 12214362166) (lf 13624254603) (lf 13624254603)) (lf 15637749927) (lf 132506252353741) (lf 16712007864)) (node (node (lf 15944596496403) (lf 16644874360) (lf 15944596496403) (lf 15944596496403)) (lf 97318323159184) (lf 66526426882073) (lf 3277107)) (node (lf 50031738707987) (lf 33539064422427) (lf 893029) (lf 3178857)) (node (lf 6509830175) (lf 1646665) (lf 132507057873069) (lf 117657945423896))) (node (node (node (lf 1171471) (lf 15369453626) (lf 1171471) (lf 1171471)) (lf 102815948431499) (lf 63227757748243) (lf 3195139)) (node (lf 30238650327059) (lf 102816485367955) (lf 120410617757850) (lf 3408193)) (node (lf 120407194820747) (lf 103916399665309) (lf 1044962122311188646) (lf 3482023)) (node (lf 123705863954577) (lf 7181393995) (lf 132506789224625) (lf 117658213859356))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126454307012636) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 725166411895472272) (lf 129206375243915) (lf 1085497268139327664)) (node (node (lf 2080497675) (lf 136351925076026) (lf 2080497675) (lf 2080497675)) (lf 1053944578930204834) (lf 120410953392339) (lf 3326211)) (node (lf 47832447049751) (lf 133603213598867) (lf 1794261) (lf 3547567)) (node (lf 8043618172539944263826) (lf 12685058205) (lf 66528037642343) (lf 3506547))) (node (node (node (lf 9597689991) (lf 128653464518686) (lf 9597689991) (lf 9597689991)) (lf 1482921) (lf 14027432077) (lf 133605831098546)) (node (node (lf 82209907429036952849072136) (lf 131955757547606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686285) (lf 7852466261) (lf 3490077)) (node (lf 118209782210711) (lf 12685058197) (lf 6510338079) (lf 3277139)) (node (lf 6936696433977169445004) (lf 811075) (lf 8855486620552901755048) (lf 3441023))) (node (node (node (lf 756688309946753158) (lf 15435874339) (lf 756688309946753158) (lf 756688309946753158)) (lf 127004935774343) (lf 7583965261) (lf 9150688575524852891828)) (node (node (lf 10134659219) (lf 133055940280416) (lf 10134659219) (lf 10134659219)) (lf 401449) (lf 14430126278) (lf 3211559)) (node (lf 17044376608787) (lf 136901614297269) (lf 63229100089443) (lf 3490145)) (node (lf 720663361889681550) (lf 5839052807) (lf 129758144512170) (lf 128652524994576))) (node (node (node (lf 13624369291) (lf 15369420854) (lf 13624369291) (lf 13624369291)) (lf 15637881001) (lf 132505178546321) (lf 16376496316)) (node (node (lf 99516339658901) (lf 131957099724906) (lf 99516339658901) (lf 99516339658901)) (lf 32439284441139) (lf 53332287234073) (lf 3473719)) (node (lf 87421711769747) (lf 1414162721943142426) (lf 2007269) (lf 3391851)) (node (lf 6509830173) (lf 5973286921) (lf 132507057627309) (lf 126454038577176)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 352291) (lf 128656552321162) (lf 64329148424243)) (node (node (lf 2080497671) (lf 1876035) (lf 2080497671) (lf 2080497671)) (lf 4094009387) (lf 120410819158163) (lf 3514795)) (node (lf 87421443301523) (lf 8929061900174174208146) (lf 1794205) (lf 3342661)) (node (lf 1286173) (lf 1532063) (lf 66528037642281) (lf 3342709))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 1876149) (lf 5436432455) (lf 64329148440629)) (node (node (lf 7674566190327676371080) (lf 14630559834) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488486540) (lf 2007253) (lf 3473695)) (node (lf 7896026205551422750854) (lf 170427993702422) (lf 778327) (lf 3424599)) (node (lf 18144022421519) (lf 1679561) (lf 59930565173291) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 16107044899) (lf 1812062219) (lf 1812062219)) (lf 1384489) (lf 6510223377) (lf 1693423836756607080)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 7583703057) (lf 118211594469526) (lf 3359023)) (node (lf 50029725442067) (lf 136901614280857) (lf 133606435250403) (lf 3309923)) (node (lf 2214846493) (lf 127008023060679) (lf 129207784521898) (lf 85772107743256))) (node (node (node (lf 9887797121270329483274) (lf 133053121708086) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3959791659) (lf 1080978823225868432) (lf 8658034785)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 32439284424723) (lf 50033349713947) (lf 3391803)) (node (lf 120407060603027) (lf 1548349) (lf 1612345848116297766) (lf 3178861)) (node (lf 6509830161) (lf 15638077641) (lf 62129454063665) (lf 136349643374616)))) (node (node (node (node (lf 1105927) (lf 102265185058846) (lf 1105927) (lf 1105927)) (lf 1400995) (lf 7315529805) (lf 1666395090623021106)) (node (node (lf 87420906365063) (lf 16241279043) (lf 87420906365063) (lf 87420906365063)) (lf 7315267629) (lf 133605361344659) (lf 3293449)) (node (lf 100615985504407) (lf 7852236853) (lf 15101173917) (lf 3359055)) (node (lf 10805813403) (lf 175925887369248) (lf 132506789404873) (lf 3449251))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 6912548903) (lf 6375956495) (lf 16712114419)) (node (node (lf 7674638256168252833928) (lf 131956025983066) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2886000655) (lf 48934106587159) (lf 3244321)) (node (lf 101715094462601) (lf 101717107957927) (lf 53332287299617) (lf 3391835)) (node (lf 10551960966121102983190) (lf 1876173) (lf 1630362445917470762) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 16643981347) (lf 5033385995) (lf 5033385995)) (lf 11879653543) (lf 62128917192777) (lf 16712106216)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 7583703057) (lf 66526963769431) (lf 3506479)) (node (lf 32437673615371) (lf 1531963) (lf 1876069) (lf 3457383)) (node (lf 53328528793625) (lf 117661167575174) (lf 13429734148748914294828) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (lf 7181000715) (lf 63227623530515) (lf 1056865)) (node (lf 30238650343447) (lf 92487031301390908245950482) (lf 12765570287405265141786) (lf 3277117)) (node (lf 102815008776339) (lf 4094074909) (lf 128108608413863) (lf 3375473)) (node (lf 123705863954589) (lf 1663051) (lf 13577380161131920359472) (lf 100066027552796)))) (node (node (node (node (lf 4764852231) (lf 123155906297886) (lf 4764852231) (lf 4764852231)) (lf 1384611) (lf 15906480331) (lf 133605898215603)) (node (node (lf 86871016292486) (lf 14362124374) (lf 86871016292486) (lf 86871016292486)) (lf 12684992683) (lf 1089990970819895442) (lf 3211543)) (node (lf 118209782161559) (lf 16443154611) (lf 1008926177527169180) (lf 3490127)) (node (lf 12684861595) (lf 175930450772000) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 15033172003) (lf 92919001391241) (lf 92919001391241)) (lf 6912532487) (lf 1504253957957533710) (lf 16443662517)) (node (node (lf 5570224147) (lf 15369764960) (lf 5570224147) (lf 5570224147)) (lf 166029074677774) (lf 12617996333166656897046) (lf 3227941)) (node (lf 828746454143238280) (lf 12282388631) (lf 106390194929471083827036192) (lf 3539291)) (node (lf 10805829787) (lf 5839069255) (lf 130307900334251) (lf 123154966773776))) (node (node (node (lf 10403045515) (lf 117659958689846) (lf 10403045515) (lf 10403045515)) (lf 12416589993) (lf 123709085556881) (lf 136905574121656)) (node (node (lf 46731190542357) (lf 128658296356966) (lf 46731190542357) (lf 46731190542357)) (lf 131953275011240) (lf 66526963769429) (lf 3309875)) (node (lf 50031738707979) (lf 32439015923739) (lf 958565) (lf 3211625)) (node (lf 18143888220177) (lf 5436416071) (lf 15906726093) (lf 119856968712216))) (node (node (node (lf 17043571204103) (lf 126456320278586) (lf 17043571204103) (lf 17043571204103)) (lf 129205167038635) (lf 63228026183699) (lf 3227907)) (node (lf 47830836371475) (lf 133603213615283) (lf 15101288661) (lf 3440961)) (node (lf 120409073901723) (lf 12685107381) (lf 1044962122311188646) (lf 3506545)) (node (lf 88521223381137) (lf 6107521035) (lf 132506990739664) (lf 119857237147676))))) (node (node (node (node (node (lf 1138823) (lf 128653330300956) (lf 1138823) (lf 1138823)) (lf 1008894837821505688) (lf 129207314768011) (lf 1990771)) (node (node (lf 2080497675) (lf 14362001475) (lf 2080497675) (lf 2080497675)) (lf 1053936882281627786) (lf 133605092925651) (lf 3350935)) (node (lf 47832446984199) (lf 6863008549520194945170) (lf 14698586269) (lf 3178821)) (node (lf 8043618172539944263818) (lf 12684992669) (lf 62129454243881) (lf 3539315))) (node (node (node (lf 11208302727) (lf 131951999451166) (lf 11208302727) (lf 11208302727)) (lf 1876137) (lf 1941709) (lf 2007157)) (node (node (lf 79724190736521) (lf 133055269191766) (lf 79724190736521) (lf 79724190736521)) (lf 15906250925) (lf 1745107) (lf 3359007)) (node (lf 118209782145159) (lf 16443154581) (lf 6376087639) (lf 3293523)) (node (lf 1302559) (lf 827469) (lf 9150634525732254580904) (lf 3473791))) (node (node (node (lf 900812294115631238) (lf 15436374118) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875298439) (lf 6510223433) (lf 2039929)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (lf 7583703081) (lf 118211594469526) (lf 3195179)) (node (lf 17044376608779) (lf 101717107875993) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 1318945) (lf 6912794631) (lf 1062978719843958954) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 126456051843126) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 132506252353681) (lf 1056863)) (node (node (lf 117108525703317) (lf 133056611369066) (lf 117108525703317) (lf 117108525703317)) (lf 63225610018867) (lf 66526963769369) (lf 3506487)) (node (lf 87421711769739) (lf 12685107371) (lf 1892455) (lf 3441003)) (node (lf 2214797329) (lf 14027399367) (lf 8855504637150434525356) (lf 128653061865496)))) (node (node (node (node (lf 1335435) (lf 10603487262) (lf 1335435) (lf 1335435)) (lf 417827) (lf 1679437) (lf 1666395641519816786)) (node (node (lf 122887) (lf 15435874371) (lf 122887) (lf 122887)) (lf 3020251149) (lf 133605361377491) (lf 3547567)) (node (lf 100615582834835) (lf 1482805) (lf 1843413) (lf 3162439)) (node (lf 10478020867438799962132) (lf 1499295) (lf 108807456308923179341512744) (lf 3252619))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (lf 1026919682631073954) (lf 5436432399) (lf 66528305913909)) (node (node (lf 7674638247921714299016) (lf 15369715802) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288686631) (lf 1745045) (lf 3490079)) (node (lf 1253401) (lf 170427993604118) (lf 6376054815) (lf 3473751)) (node (lf 17044242358287) (lf 1745097) (lf 59930564976683) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 16107462768) (lf 2885804043) (lf 2885804043)) (lf 3288670247) (lf 7583965201) (lf 1693423836756607064)) (node (node (lf 12013723795) (lf 15705350250) (lf 12013723795) (lf 12013723795)) (lf 7583703085) (lf 53332287348821) (lf 3408175)) (node (lf 50031738724379) (lf 136901614182553) (lf 1053968771944571042) (lf 3342691)) (node (lf 53328528793629) (lf 118210990497927) (lf 1941613) (lf 86871619387416))) (node (node (node (lf 86321394720907) (lf 136351656640566) (lf 86321394720907) (lf 86321394720907)) (lf 7181017131) (lf 1728595) (lf 1056889)) (node (node (lf 17044108140563) (lf 136355683172466) (lf 17044108140563) (lf 17044108140563)) (lf 63225878470707) (lf 1558297154224275530) (lf 3440955)) (node (lf 102814874558603) (lf 4094124085) (lf 1612345848116068390) (lf 3244397)) (node (lf 87046200935750735069642768) (lf 14027399305) (lf 13577380161132188991568) (lf 86871887822876)))) (node (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (lf 1466531) (lf 5436448781) (lf 134706483716307)) (node (node (lf 79174434898054) (lf 16643981379) (lf 79174434898054) (lf 79174434898054)) (lf 7315365933) (lf 1089990970954121427) (lf 3178765)) (node (lf 118208171548823) (lf 12416622771) (lf 1843357) (lf 3408207)) (node (lf 86322065875085) (lf 175930450870320) (lf 132506789404841) (lf 3506553))) (node (node (node (lf 9740205152083657170950) (lf 14362632278) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 56628540153895) (lf 6375923727) (lf 136905641320661)) (node (node (lf 1204243) (lf 133055537627226) (lf 1204243) (lf 1204243)) (lf 166029477363750) (lf 48934106488855) (lf 3293473)) (node (lf 6789122479188201341064) (lf 101717107957911) (lf 12987084341976450662480) (lf 3440987)) (node (lf 10551960966121102983182) (lf 1876181) (lf 13355929156955920744490) (lf 102264245534736))) (node (node (node (lf 5033517067) (lf 16644333688) (lf 5033517067) (lf 5033517067)) (lf 12416524455) (lf 53331750363153) (lf 136905574121656)) (node (node (lf 14161436819) (lf 16242221170) (lf 14161436819) (lf 14161436819)) (lf 132503030833297) (lf 53332287348761) (lf 3522863)) (node (lf 50029859659787) (lf 33539064487979) (lf 827491) (lf 3506535)) (node (lf 2214846481) (lf 126457260597382) (lf 16175177963) (lf 102264782405656))) (node (node (node (lf 112711552966797) (lf 123157785346106) (lf 112711552966797) (lf 112711552966797)) (lf 58827831861259) (lf 63228026216531) (lf 3162371)) (node (lf 47830836387863) (lf 92487031319405306755432466) (lf 14698569931) (lf 3350935)) (node (lf 120407194820755) (lf 4094009373) (lf 127558852821190) (lf 3441009)) (node (lf 88521357598865) (lf 6107537483) (lf 132507057856721) (lf 102265050841116)))) (node (node (node (node (lf 2617434119) (lf 10604027934) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 13758980237) (lf 134156727894226)) (node (node (lf 1187857) (lf 15369683030) (lf 1187857) (lf 1187857)) (lf 11611234445) (lf 1744981) (lf 3293463)) (node (lf 118208171532435) (lf 12685090997) (lf 6510338139) (lf 3539279)) (node (lf 10537312397) (lf 581699) (lf 136905372803241) (lf 3359103))) (node (node (node (lf 110511187435657) (lf 15033720928) (lf 110511187435657) (lf 110511187435657)) (lf 56628540137479) (lf 1504253957554880526) (lf 16712114389)) (node (node (lf 3422773267) (lf 126458870415456) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 12617996333166656798742) (lf 3260709)) (node (lf 828750302635278472) (lf 12282290327) (lf 15101206689) (lf 3318163)) (node (lf 10805829783) (lf 6912811079) (lf 130307900137643) (lf 9664503824))) (node (node (node (lf 11476787339) (lf 119858981978166) (lf 11476787339) (lf 11476787339)) (lf 11879653513) (lf 132505178579089) (lf 2007277)) (node (node (lf 46732801187861) (lf 131956831289446) (lf 46732801187861) (lf 46732801187861)) (lf 131953275011216) (lf 53332287332377) (lf 3359031)) (node (lf 85231410240267290920763402) (lf 1414163272303001642) (lf 1876195) (lf 3309929)) (node (lf 2214830105) (lf 7047028807) (lf 15906726061) (lf 123155503644696))) (node (node (node (lf 2080514063) (lf 128655343566906) (lf 2080514063) (lf 2080514063)) (lf 129204227498123) (lf 102157552558725185994768402) (lf 3260675)) (node (lf 47832446984211) (lf 133602810945683) (lf 15101288653) (lf 3473729)) (node (lf 120409073868947) (lf 103916399599773) (lf 127558852591782) (lf 3359091)) (node (lf 123705863938201) (lf 7181262859) (lf 132506990739632) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 128657491853515) (lf 64329148555347)) (node (node (lf 122891) (lf 14630469699) (lf 122891) (lf 122891)) (lf 1417261) (lf 118211795902611) (lf 3449251)) (node (lf 84023517438318590189256710) (lf 8929061901273753084066) (lf 1794253) (lf 3227973)) (node (lf 8043618171440365453450) (lf 851282596235411612) (lf 66527500755017) (lf 3277173))) (node (node (node (lf 13355786375) (lf 133051511095326) (lf 13355786375) (lf 13355786375)) (lf 1482925) (lf 1679501) (lf 66528306159701)) (node (node (lf 114908697059465) (lf 136353804124246) (lf 114908697059465) (lf 114908697059465)) (lf 15906349229) (lf 16443416787) (lf 3408159)) (node (lf 6715326495144419672198) (lf 1499191) (lf 778331) (lf 3342675)) (node (lf 18144022454295) (lf 827477) (lf 9150666052578913616040) (lf 3506559))) (node (node (node (lf 900812294652502150) (lf 15704342563) (lf 900812294652502150) (lf 900812294652502150)) (lf 819747502366670982) (lf 5436416017) (lf 66528306077785)) (node (node (lf 12013707411) (lf 15435874405) (lf 12013707411) (lf 12013707411)) (lf 401425) (lf 14430126230) (lf 3309867)) (node (lf 32437673631771) (lf 136901614297257) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 18144022470681) (lf 56630687883271) (lf 129758144315562) (lf 133050571571216))) (node (node (node (lf 7453250302387237781643) (lf 128655075131446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8560118009301034123400) (lf 1080987069898653896) (lf 25636634718)) (node (node (lf 954862087250813074) (lf 136355146301546) (lf 954862087250813074) (lf 954862087250813074)) (lf 63225878454323) (lf 1794139) (lf 3522871)) (node (lf 120407194837147) (lf 12550824107) (lf 57731273482279) (lf 3457387)) (node (lf 53328528744465) (lf 15638012103) (lf 1974385) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (lf 811043) (lf 5436448843) (lf 1666395641519816754)) (node (node (lf 253967) (lf 15704342595) (lf 253967) (lf 253967)) (lf 7315234859) (lf 120410953375891) (lf 3383707)) (node (lf 118207768879251) (lf 4094074931) (lf 15101239453) (lf 3211591)) (node (lf 10478020867438799962124) (lf 12483739806) (lf 108807751488355205353373736) (lf 3375481))) (node (node (node (lf 11208417415) (lf 12482723875) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 5436399631) (lf 13724904574675183108148)) (node (node (lf 7674638256168252850316) (lf 126458467762266) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288686607) (lf 16443416725) (lf 3522847)) (node (lf 101715094462613) (lf 1396146124410372118) (lf 778271) (lf 3490135)) (node (lf 52228882915351) (lf 1876169) (lf 58830516477995) (lf 86871082516496))) (node (node (node (lf 5033287691) (lf 16241279011) (lf 5033287691) (lf 5033287691)) (lf 7046766631) (lf 62128917192781) (lf 1693423836756508760)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 3288670225) (lf 66526426882133) (lf 3440943)) (node (lf 32437673615379) (lf 833265998702641304) (lf 1089997568963535010) (lf 3359079)) (node (lf 18144022437905) (lf 127007083520135) (lf 62129722712109) (lf 10200834072))) (node (node (node (lf 95117487743115) (lf 12482797626) (lf 95117487743115) (lf 95117487743115)) (lf 3959775243) (lf 50033618231379) (lf 8657969249)) (node (lf 30238247673875) (lf 63225610002451) (lf 1558297154224275482) (lf 3506491)) (node (lf 120407060603019) (lf 4094124077) (lf 1612345298024710182) (lf 3342701)) (node (lf 88521357631641) (lf 15638012041) (lf 13577380161132188991536) (lf 10469269532)))) (node (node (node (node (lf 1543626759) (lf 117658348077086) (lf 1543626759) (lf 1543626759)) (lf 1859747) (lf 14027432139) (lf 134706483716275)) (node (node (lf 86871083442314) (lf 119861129461846) (lf 86871083442314) (lf 86871083442314)) (lf 90673421238059478307651596) (lf 981902380739747986) (lf 3375377)) (node (lf 100615582834823) (lf 12685058227) (lf 1745053) (lf 3440975)) (node (lf 10537361557) (lf 175930450870304) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 14630469667) (lf 84122371432583) (lf 84122371432583)) (lf 3691307015) (lf 1504253957957566534) (lf 136905641320629)) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 166029477363726) (lf 47834326425623) (lf 3178789)) (node (lf 720660063086346376) (lf 12416639143) (lf 12987084341976450662432) (lf 3473755)) (node (lf 10551960966121102950414) (lf 125358554317000) (lf 1630362445917274154) (lf 117657408552976))) (node (node (node (lf 11476770955) (lf 102266795671606) (lf 11476770955) (lf 11476770955)) (lf 11342766217) (lf 101553901350691461164236816) (lf 16712106168)) (node (node (lf 7748434236364146507923) (lf 16643981413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030800529) (lf 66526426882121) (lf 3162419)) (node (lf 50031738740763) (lf 33539064487963) (lf 860261) (lf 3539303)) (node (lf 53328528793617) (lf 126458200121478) (lf 132507057873101) (lf 10201096216))) (node (node (node (lf 918828892453707914) (lf 12483076154) (lf 918828892453707914) (lf 918828892453707914)) (lf 90068884532266470469812234) (lf 50033618214931) (lf 3187075)) (node (lf 47832447000599) (lf 133602945179827) (lf 14698569883) (lf 3375425)) (node (lf 102815008776331) (lf 11658617006051033448476) (lf 127558852821158) (lf 3457393)) (node (lf 123705863954585) (lf 7181279307) (lf 132507057856689) (lf 10469531676)))) (node (node (node (node (lf 4764917767) (lf 15369224222) (lf 4764917767) (lf 4764917767)) (lf 1482915) (lf 1712333) (lf 134156727894194)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 15906218155) (lf 5973385299) (lf 3244315)) (node (lf 118209782145171) (lf 12416622741) (lf 6510338135) (lf 3244369)) (node (lf 12684861589) (lf 614467) (lf 132506789159081) (lf 3383707))) (node (node (node (lf 110512261177481) (lf 1876003) (lf 110512261177481) (lf 110512261177481)) (lf 88859811120682653817520134) (lf 1712209) (lf 16712114357)) (node (node (lf 5570256915) (lf 128657893703776) (lf 5570256915) (lf 5570256915)) (lf 401453) (lf 12617996332616565440534) (lf 3309861)) (node (lf 828750302635262088) (lf 828762948696850582) (lf 15101198496) (lf 3375457)) (node (lf 10671579287) (lf 56630687899719) (lf 129207851638955) (lf 15369109520))) (node (node (node (lf 13624270987) (lf 123157516910646) (lf 13624270987) (lf 13624270987)) (lf 15637815465) (lf 132506252353737) (lf 2007229)) (node (node (lf 86321931657363) (lf 133056342933606) (lf 86321931657363) (lf 86321931657363)) (lf 131953274978448) (lf 66526426865689) (lf 3408183)) (node (lf 85232590831888008332066826) (lf 1414163272303001626) (lf 1908965) (lf 3342697)) (node (lf 2214830097) (lf 5973352521) (lf 16175177933) (lf 10201374744))) (node (node (node (lf 2080514063) (lf 131953878499386) (lf 2080514063) (lf 2080514063)) (lf 129205167022219) (lf 102158438002440724053245970) (lf 3285391)) (node (lf 30238650327047) (lf 133603213631667) (lf 1843419) (lf 3506497)) (node (lf 120409073868939) (lf 12685107373) (lf 127008761233574) (lf 3391859)) (node (lf 123705863938193) (lf 99740291233316286277107722) (lf 132506990543024) (lf 10469810204))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10da477c48d0985 0x1d3a478c4490a42 0x1e7c352474f8f3e 0x6cc479c6f70d4b) (w 0x23de3c986ce91eb 0x160c46248f98ea2 0x1e7c37b48fb917a 0x230427287e691fb)) (q (w 0x55c0d948ff91d6 0x220c28e81d91203 0x1c02481c8b71052 0x24161cd87018d1a) (w 0x1ab41cd868b0dfd 0x24263c98790920f 0xe6c325890b8df6 0x243e0ab8874921b))) (q (q (w 0x1b2a488c54b0ae9 0x1e4c3a049138f3e 0x193429d87918f22 0x245e352873e922b) (w 0x1e743334919836e 0x1e7c3c7491b8d1e 0x247e3cf879c923b 0x14ec490c6670e7e)) (q (w 0x24963a7878e9247 0x1d4a374c79f0dd1 0x24a62b789278d12 0x199c48fc91f0f1d) (w 0x24b63c7864a9257 0x1b72365c8fd0d95 0x1e7c3b9491d923a 0x24c634686ae925f)))) (q (q (q (w 0x1744383878d0ed9 0x8e415a45d18752 0x24d648987729267 0x199a49bc2c90735) (w 0x1a343d449398f4e 0x1aaa357c6af0cce 0x201a49dc6d10ef2 0x464264493d86e2)) (q (w 0x25060ab81b4927f 0x1eea4a1c271056d 0x248a4a2c1d903aa 0x21c443a888309a6) (w 0x252637b839a928f 0x252e10a83030021 0xbcc35b87970dad 0x162c2f742f38432))) (q (q (w 0xf9426442c5858a 0x25361f283d48daf 0x198a4a7c3150609 0x1bda4a8c29b053e) (w 0x254e1cb835d0dd2 0x17ea4aac6cf0571 0x17542e349578baa 0x256e319862092b3)) (q (w 0x25761cc88f3036d 0x424afc59b0ca5 0x45409b4961906a 0x25963a2874292c7) (w 0x25a629c89678dfe 0x1de438c496b8732 0x25b622f853e8e33 0x1f724b7c6731035))))) (q (q (q (q (w 0x1d1438d49718ce6 0x1b824b9c6d30e37 0x245c29c49758d0e 0x6c629181b1122f) (w 0x1cfc4bbc79f0e61 0x25ee34586ee92f3 0x1ce2375c79b0dd5 0xe0443a497b92f6)) (q (w 0x25fe339887492fb 0x424c0c6731151 0x20f400848399072 0x20c64188010907b) (w 0x1c2a4c1c16302ca 0x261636083a90d0a 0xeda3d1c7a30ccd 0xe624c3c5110a1a))) (q (q (w 0x14ac44b498992ce 0x1a24368498b8a4e 0x263e37e82b9131b 0x15842b183870cc5) (w 0x22624c8c2290456 0x60a4c9c5210a56 0x205a0c1c1850016 0x1b720c2c52f0a56)) (q (w 0xcb437b89958f3e 0xcb434586e4932f 0x1e4c39549998d5a 0x1ca63cf87288e57) (w 0x25d4354499b8f1e 0x20b64168010933b 0x199c36887790f49 0x1b524cfc2b90da3)))) (q (q (q (w 0x141c1db46d58d1a 0x216c269886c9343 0x1ca439f49a390be 0x269e34586ac934b) (w 0x26a634587430a71 0x1ab415c868b0da5 0xbd433f86d88d17 0x20d4116467f8d7a)) (q (w 0x1c141d44835913a 0x15842b186629357 0x86434286c0935b 0x1b0631986568d0b) (w 0x26be2ae85630c3d 0x26c615c89130e7d 0x26ce43a851f10e1 0x1b7a4dac48f098d))) (q (q (w 0x18cc30f49b78dd6 0x26ee2a585c29373 0x1cfc4dec79f0e25 0x270622f8986937f) (w 0x20924e1c79b0e65 0x20a24e2c81f1382 0x166c4c349c78cda 0x229a4e5c6591393)) (q (w 0x18cc32949cd8cda 0x274638c86aa939f 0x274e4518591113d 0x2756334866f1189) (w 0x23124ebc5df0bfd 0x1b824ecc6730cda 0x164c4c348f791ee 0x27763c9871693b7)))))) (q (q (q (q (q (w 0x277e46f8475115d 0x199c1cc88fd0f39 0x21ec1b888028f3b 0x20241b8888093c3) (w 0x27962c1856c93c7 0x3a24f3c907036d 0x31606284ad032e 0x27a641385431045)) (q (w 0x27ae3fe81491151 0x27b62ae85630c39 0x27be15c893b036d 0x9224f8c487098d) (w 0x96430042498422 0xfac2d249f384a6 0x200a4fac5ff0bfa 0x27de43d8821028e))) (q (q (w 0x1ab43d3c7450f4d 0x27e635781b68d5b 0x2754460866b11d5 0x157c2b1865493ab) (w 0x27f6344877693f7 0x27fe03185c70aa1 0x280614d82a70b8d 0xe6a3b0c79f0ec1)) (q (w 0x263c1cd4a03858e 0x206a502c665058e 0x1e4c3c04a078a5e 0x22a2505c6ed1413) (w 0x1740544a0d8a4e 0x1e7c3be4a0f80ae 0x1e7e13189f48efb 0x2846110822706a1)))) (q (q (q (w 0x2812509c25b05b1 0x98c1f84a058472 0x285e47b82ba942b 0x1adc50cc7970ce9) (w 0x9cc50dc2190006 0x16043254a1d84da 0x288629088be943f 0x281a511c79b0efd)) (q (w 0x9c415d4a078a42 0xadc3658398944b 0x19dc33a8002944f 0x19de0ba883c8ceb) (w 0x2476196891d0c9d 0x220a366c79b0d99 0x14844614a2984e2 0x28b6290885e9457))) (q (q (w 0x1312506c5211419 0x8e415d4a2f8772 0x1a3634686f09463 0x153a378c2390add) (w 0x1b8a2a7c2170aba 0x18c2e54a338d12 0x17c2e54a3580c2 0x17542e14a3780ba)) (q (w 0x28ee312860e9473 0x1bf2389c92f0e25 0xca2497c7770d12 0xbb43094a3d936e) (w 0x268628189a0947f 0xd72366c6cd0efd 0x1de43b3477f936e 0x28ce51987529483))))) (q (q (q (q (w 0x16da521c2ed06bd 0x1e6c3b14a4584e2 0x291e290883c8ec7 0x16c43c087930ec9) (w 0x1a341ae47818c1a 0x292e2c985fa9493 0x15e249ac935056d 0x148445e4579845e)) (q (w 0x1c143cb8720949b 0xb2416387c48e43 0x29462c08652949f 0x1d42529c48d09f1) (w 0x13f41db47938f26 0x15ac2d585ee89fb 0x97c2d245ab856a 0xad22d2c5fb0bfe))) (q (q (w 0x295e1968a5591ee 0x13f252cc4a5076d 0x88416e44fb89f6 0x96c1a742dd85be) (w 0x15b4519832c85bf 0x296e312865289fb 0x1dcc36787530b55 0x1b8c34786870d12)) (q (w 0x160c19686dd0dc2 0xd3a2d5c2390cca 0x98c2d14687862a 0x16aa344c6530cae) (w 0x101427c45ab8596 0x1b3e52085b68d1f 0x4236ec9350be1 0x149c45646e18fa2)))) (q (q (q (w 0x23de47b832c8fa3 0xea40018a190e09 0xb8c1758a1a8e0b 0x286629388b6926b) (w 0x4252ec4a5098d 0x117c1db421b8436 0x2986293885c94bf 0x187a531c5270fb5)) (q (w 0x107c29f4a658a82 0x26164c2821894cf 0x1fe2534c2bd0c05 0xcba535c897029a) (w 0x217c164823914aa 0x15742a64a559182 0x89401f83b68a9b 0x26264c4853694db))) (q (q (w 0x131a3bdc7450ef5 0x12ac30e4a6f891a 0x194a539c48914e3 0x98c32b45a18b42) (w 0x19fc10c4a758ca6 0x107c21380ac8cff 0x29e620c84f894ef 0x29ee29680f50365)) (q (w 0x1a9a17fc2ff0c45 0x247c3264a7d8f36 0x248429b491f8cce 0x2a064e187a094ff) (w 0x1c12541c66709da 0x15f2542c3f507f6 0x1872543c3eb07ca 0x26740db4a898a96))))))) (q (q (q (q (q (q (w 0xfa4023499d8656 0x16443004a8b804e 0x12f44d2853a951b 0x1cce53e8732934b) (w 0x29f623b846f0e09 0x1de43d2c7a50ccd 0x18023a9c753151f 0x193c15e8a918b02)) (q (w 0x116452f4a938736 0xfe40a484f088b3 0x1d9c3bc873694bf 0x1d9e1fc85b909da) (w 0x102254ac1470365 0x1f2a54bc3b70906 0x11a54cc7ab0392 0x8e05980af0046))) (q (q (w 0x23c33386ad0369 0x18343a287828d5b 0x176c2e04a9b8e72 0x1d0e3bd8742953b) (w 0x14e23bdc4490be1 0x11242f64a9f8892 0x2a8e222853a9543 0x922552c4e50a6d)) (q (w 0x1e9c3974aa784a6 0x1abc48047a78cce 0x1e863d086669553 0x194a385c70b0751) (w 0x1d143974aab8bea 0x2ab6100853e8e5f 0xd8c557c68d0f51 0xf542614ab18cce)))) (q (q (q (w 0x1b9e38186e69567 0x2ad6333832b0f52 0xc42634ab781ee 0x7a453f4ab98986) (w 0x2af61a486569577 0x1962559cab91565 0x176c1db4abf868e 0x1dde54787769583)) (q (w 0x6ca547c3c10971 0x160c2b44ac38206 0x15dc12a8658958b 0xcc430f4ac78b32) (w 0x166412085769593 0x1c1e38383a89597 0x2b3622489210a69 0x15d42bb803307a5))) (q (q (w 0x2b462c88652959f 0x2b4e13483f30b8d 0x168a56ac0370155 0xbdc3104ad784b2) (w 0x15042b44ad98c6e 0x2b760ab84f095b7 0x193a384c7090751 0xa4c2e84adf9256)) (q (w 0x15bc127858e8ba3 0x26fc29c424f8ad2 0xea2570c07f0872 0x1d1439c43a98e42) (w 0x1ce60bf84f88e43 0x1cc2557caaf0ccd 0x16042b4473191fa 0x2b8e081832a91fb))))) (q (q (q (q (w 0x1022557caaf06bd 0x2b962e185c100ca 0x13ba3a8c9dd0ea1 0x23c24eec6671502) (w 0x16442fd4a818782 0x2ba603f81b495cf 0xc2a2a6c2170a99 0x844123430b842a)) (q (w 0x190e2b18642848f 0xc222a8c2170aa1 0x84c1404309842a 0xa0e10982828503) (w 0xc1a142c2130509 0x8541824307842a 0x17962b085e4860b 0x169a2d1c55f0b45))) (q (q (w 0x8544a745a78abe 0x16362ab858c929f 0xf22317c55b0c5d 0xe7c1ff43c9873a) (w 0x9de105827687ff 0x18c22c7c5570b1d 0x83417a46318ab6 0xbc610682f085eb)) (q (w 0x12022e9c5590ba5 0xe8423e44818742 0x11fe1d0847e88fb 0x151a11fc209047d) (w 0x83c2a24547841e 0x152610785488a8b 0x2402575c10f13e1 0x19a416249018a52)))) (q (q (q (w 0xbce10682f2858b 0x28724ffc21713fd 0x147c4d24a1d8416 0x2a161cf8a84934b) (w 0x29f24c4c6731311 0x27ec4e54a7d8742 0x2bb633689489397 0xa340c6810005)) (q (w 0x19e400146838d06 0x19ee33d80028cf3 0x82001c67d0005 0x1adc10c40218d22) (w 0x1a4635c82188cfb 0x86235bc6bb0431 0x1afc10c46b98d7a 0xa5e36482968433))) (q (q (w 0x1a82333c7a90ccd 0x1de414b46a18f36 0x1a8e3a286a2852f 0x1d22010c7030041) (w 0x1e5c38646bb8f2e 0x1a663cb86988d7b 0x19e235fc7990d89 0x1e6434846798f32)) (q (w 0x19ee3c6867a8d23 0x1c1a35bc78d0d6d 0x1dc400146c58f1a 0x1ae63b886b88007) (w 0x1a72349c73d0d25 0x1cf435a469d8e7a 0x1b2639e87108d6b 0x1a02381c73d0e49)))))) (q (q (q (q (q (w 0x1cf438446818e7a 0x1a0e37a86828e0f 0x42108c2110021 0x85c008421f843e) (w 0x81e1038010842f 0x42109c2130021 0x8740084215842a 0x1bd64208010843b)) (q (w 0x42384c80f0021 0x2144008470d908a 0x1c9642680108e23 0x4239ec7f10021) (w 0x2124008474590aa 0x463d880108e93 0x8b2004c0090459 0x3c116400d801a))) (q (q (w 0x8b61d18546801f 0x15222a2c3a30a89 0x155411645478746 0x15162aa8544845b) (w 0x15422a3c5550a8d 0x14b456145498aba 0x1dc603089fe8aa3 0x17023bcc9b3128d)) (q (w 0x133c383478d8832 0x270c3d0479789ae 0x1e6e12283048f33 0x9223d4c335129d) (w 0x2410a4249804a 0xfe427947b1801a 0x203e1b883968fe3 0x187a420c3f91505)))) (q (q (q (w 0x2612422c49701aa 0x1bda424c5870b12 0x1a0436d484d9236 0x19344cd84ba8db7) (w 0xdc40a3835e90a3 0x15460a4855090ab 0x29c24a3c5df0b49 0x129c311499b894a)) (q (w 0x27440da49b38c3e 0x2b42538c43d13ff 0xeec3824a838c6a 0x1a0c3a64ac38786) (w 0x2bc6426839a95df 0x193a357c6af0365 0xaf42c0839b1216 0x1c9a579c5ff0bf6))) (q (q (w 0x11b43104af58d06 0x2be6117857c95ef 0x10e257dc44d0be1 0x27fe03f844d13fe) (w 0x299253dc14914f5 0x177c2fd4a6585c2 0x282438b4afd8b22 0x2c0623d8a8495ff)) (q (w 0x2142581c701072d 0x1c843aa485181ee 0xfe41e0856909da 0x2c1e4268396960b) (w 0xe5a584c7190879 0x3ac2644b0b91e6 0x2c3e1dd8a84961b 0x18943064b118786))))) (q (q (q (q (w 0x163258ac5411627 0x15123adc6910eb6 0x24bc2f94aef95de 0xf042b4492f8736) (w 0x2a6e54d84ec962f 0xee458cc46d0985 0x25dc47884ed1637 0xa3c2e94b1d937a)) (q (w 0x1e345724b1f8b62 0xea61d4847e8f1b 0xeda23fc115098d 0x1dba590c5170a32) (w 0x7a41cb4b238d0a 0x130c067849a964b 0x2ca61e58b278992 0xf2c595c5930ae9))) (q (q (w 0x2ca61d68b28965b 0x131a597c46d09dd 0xf2c2ba4b3181d6 0x2cd608d84c89667) (w 0x2b9259bc3cb0991 0x152c5964b398756 0xf9c1f285fa9677 0x17fc1f585fc967b)) (q (w 0x2d0608a84c8967f 0xeda5a1c2bd0735 0x152c2e04b458bbe 0x2d2615e879c968f) (w 0x2d2e31c84850c39 0x15f2534c43f14d1 0x18ec30f4b4d8796 0x5c3414b4f85ee)))) (q (q (q (w 0x2d4621d8437009e 0x15d25a9c46d0c39 0x30423e4b558a82 0x1512060c60f0c1a) (w 0x10042e04b578e96 0x10740554b598bae 0x2d6e1dc84c8883b 0x14da5aec3cb0985)) (q (w 0x1d1a5afc39712ce 0xcf42be4b619606 0x2d8e1e58593098e 0x294a5b2c3cb1341) (w 0xec1334b6782de 0x2dae1f9843896d3 0x2db62bf83e70aed 0x2b925b7c0850e09))) (q (q (w 0x2dc62a58b470832 0x13225b9c3d10991 0x2cf42614b75879a 0x2de648b81b296ef) (w 0x2dda5bdc2e10655 0x197459e4b778baa 0x18ec17d861e96fb 0x2b9430a866296ff)) (q (w 0x102400584968c2b 0xeb41f28b269703 0x2b942c9854e9707 0x17ca5c2c5d512ae) (w 0x3a25c3c44d05a6 0x2e2609e813f0186 0x14162848505076d 0x14e25c5c12116e5)))))))) (q (q (q (q (q (q (q (w 0x2e3622489219242 0x296a5c7c25b0cb1 0x78c29c4b918b2e 0x15d401982469727) (w 0x2e5656380338aee 0x112449c89651725 0x196419b80329727 0x12fa5cbc577158e)) (q (w 0xeda5ccc47901f6 0x11045b74b9b8b36 0x2cce2cb8b3296df 0x2aca5cec12516e5) (w 0x2c543294b9f94b2 0x2c4e58986529743 0x19525d1c591172d 0x2a725d2c63f0686))) (q (q (w 0x28243064a9d8802 0xd0c32b4ba78f46 0x2eae2cc8abe9753 0x17542ce8b8f0bf9) (w 0x2ebe01d813c975b 0x17543c64bb1869a 0x2ed614c82d89767 0x255a2e4c3f30b91)) (q (w 0x10fc4d44bb788b2 0x2c062388b009353 0x2a3a5dcca230f41 0x1e9e3d38bbb88ea) (w 0x188a5d4c6371751 0x152c5cb4bbd8926 0x2f0616a8602977f 0xeda5e1c0f30365)))) (q (q (q (w 0xbec3104bc5883e 0x1c40544bc78c6e 0x198c1c0851a9793 0x17843314bcb8c66) (w 0x2116422861c979b 0x2cca5e7c0b70d01 0xa7c1404bd18a96 0x2f56126898497a7)) (q (w 0x2f5e32c83491729 0x14da070c0e101ad 0xeb428d47918f22 0xb34168868497b3) (w 0x162411a856a97b7 0x2f7e08181b697bb 0x131a5f0c5810af9 0x18725f1c491023e))) (q (q (w 0x12442634be58c6a 0x2fa6482874697cf 0xc125f5c25b0c01 0x18943104bed862e) (w 0x2fc620c8a5897df 0x184a5f9c5970ca5 0xd3432c4bf585c2 0x94c1234bf78b32)) (q (w 0x2fee3a185f297f3 0x70a5fec4750975 0x25ec1b04bff82c6 0x300631f865692f7) (w 0x17ec601c65d0ca5 0x18ec3314c058b36 0x30263468360980f 0x17ca605c6e70659))))) (q (q (q (q (w 0x5342774c0d8892 0xbc0678210981f 0x2d861b88b609823 0x1f4a609c1631059) (w 0x21b44d184e5022a 0xfe42784c158a62 0x304e0b28c12982f 0x2d7a60cc3f910b9)) (q (w 0x54c3414b5f89ca 0xb0c33e4c1b829e 0x143c1db4c1d857e 0x104c2e945138a26) (w 0x30861b68396983f 0x862611c45d13ad 0x20b2612c2bf0586 0x309e431800f001a))) (q (q (w 0x309a5fcc02b17f1 0xfe42dc4c278012 0x170c20d84089853 0x309e4318c269857) (w 0x2a2a616c6731271 0x2a2e05580af04ba 0x249632789250ad9 0x2cc13283ef0045)) (q (w 0x20b44a58bbc985f 0xbec31b861e977b 0x30ce15085fe9863 0x30d60a485290369) (w 0x110c21b84110bd9 0x1d3c3b987550e36 0x17b611782b88887 0xc2261bc2ed0c1d)))) (q (q (q (w 0x3ac36b4c398636 0x1604117891c9877 0x15ba48ec5750afe 0x30f61968a339466) (w 0x268261fc6d5056d 0x20f2620ca0d1176 0x33410a4c438242 0x13e42528bc4988b)) (q (w 0x312618d8304988f 0xe5a625c6230c3a 0x265e3328371132e 0x188a626c48d0c45) (w 0x313e246861d0636 0x188a628c28b1435 0x314e2468c4f060a 0x281c0bc8175148d))) (q (q (w 0x47441c4c55941a 0x9641234c578242 0x1f6a62cc5750afe 0x7744cb4c5b83d2) (w 0xdc40ef8398932f 0x317e06f813898bb 0x20f233bc1790ced 0x264c0498091136a)) (q (w 0x28fa630ca070382 0x172c515846d0a82 0x318e4c98a5309f2 0x318c02f8b730129) (w 0xadc1348271117e 0x1bdc45e89130efa 0x19940f2839b140a 0x21d41c68a2d1326)))))) (q (q (q (q (q (w 0x281c0e080790716 0x319663087bb058e 0x264c633c02d127d 0x31965068c650fba) (w 0x3174634c50b0ff9 0x281c1c588750cca 0x9c45104c6b858e 0x1df415b8c6d98c6)) (q (w 0x17463586f71226 0xb1c632809500be 0x283403c8c610f76 0xe2c43a838d145a) (w 0x175452a4c61940e 0x10142e08c6304d2 0x31645268543117e 0x1b7c51186130a82))) (q (q (w 0x130451582ed0656 0xe2c43a846d091a 0x48408e8a4701d6 0x281c1c68a2d1326) (w 0x318e1e58c5894ab 0x16e42a18c41117a 0xbb419586e31482 0x28b44c98a2b0a92)) (q (w 0x21d45108271071a 0xe52620ca070716 0x1a04612821906de 0x8c411b82eb05c6) (w 0x1c04373832d0656 0x314c2a085b90ed2 0x101451082711882 0x12452a84f907e6)))) (q (q (q (w 0x3ac090811d148e 0x28343328c610386 0x264c41d88b91112 0xe2c43a838d145a) (w 0x28f41af4a21940e 0x291e2638992947b 0x8e445e83d10afd 0x184c2a08329045e)) (q (w 0xd7c37689751412 0x11b42468a2b05da 0x6fc3fe8371148e 0x28840a0816718aa) (w 0xe341c58a2d10ea 0x6fe4c98a0d140e 0x28862e58bd30b81 0x1b820dfc521037d))) (q (q (w 0xeda523c7d9023a 0x8bc5434a558796 0x8ec1198a1a97a7 0x198c212851a9883) (w 0x3186176861098ab 0xad2632ca230c21 0xbb41944c6b8daa 0x31c636582b498df)) (q (w 0x31ce1d185551435 0x311a63ac5211175 0xf9c2644c478dae 0x1bdc4ca832898ef) (w 0x31d44d08a0c98f3 0xad41348c6c98f7 0x6ec50689130efa 0x281c1c68a2d037e))))) (q (q (q (q (w 0x15042bb8a4c98db 0x2936309822f0472 0xe6c37b877d18da 0x31ec63b8601057a) (w 0x1484460887505da 0x13e4515846d188e 0x28340e2866514a6 0x6fc0dd838b18ea)) (q (w 0x6ee503838d145a 0x26543be8a4d0651 0x714332839b0dee 0xe2c43a82ed037e) (w 0x1996503838d145a 0x28b650684f5098d 0x6ea526c2ad06b9 0x31dc4d041bb945a))) (q (q (w 0xb242908665145b 0x11b42468a2b0376 0x6ee63a8a0d098e 0x6fa332c0810571) (w 0x6ee50381bb037a 0x195c53a831d069d 0xac016857e837f 0x1400581288057)) (q (w 0x6ee0dd89928253 0x22f224cc4a50931 0x16442bb49938472 0x283621f8a90940f) (w 0x3660a580d90319 0x17ea0a5c5430c1d 0xdfc3314a2b8b36 0xc542af87b10bba)))) (q (q (q (w 0x195c53a8653129e 0x18cc30f861d01aa 0x170c20d85ca9523 0x20404787ae8837) (w 0x31b622685f2988f 0x217a63ac08f13f1 0x11343dd49939326 0x31f616489e698f7)) (q (w 0x21fc4128147100d 0x32060a387fc98ff 0x2512641c5d90b85 0x2672642c1c50166) (w 0x112421c4c878206 0x23741e0843c9913 0x2a863378aa09917 0x1c42524ca490ccd))) (q (q (w 0x323646a800d0012 0x21e400680091061 0xf044104c8f801e 0x13dc252849a9923) (w 0x2400687089927 0x325640f800f103e 0x198c64bc4ab0c85 0x326e3c8864c9933)) (q (w 0x95418a833306a1 0x32765b683d28667 0x15da64fc54b0afd 0x177464c4ca18a96) (w 0xee42bf4ca386fe 0x329e2528496994b 0x102e27c8a790815 0x2a3a01cc039026d))))))) (q (q (q (q (q (q (w 0x17742e14a8f89a6 0x32ae1d884689953 0x32b640584e50f95 0x32be45b84e50fb5) (w 0x10e2658c4590c01 0x17542fe4cb3937a 0x32de1fc8436996b 0x1cda65cc3f90871)) (q (w 0x2c2627683b91612 0x219265dc6330cc5 0xfd453e4cbd8a86 0x10942f24cbf87f6) (w 0x31e41ca45e58cc6 0xfe42e3882298f3 0x20415b843904d2 0x116c23083b69983))) (q (q (w 0xfac2fa846688b7 0x12ac5e244218842 0xf8c00a8034978b 0x543498218802b) (w 0x5605080a3051a 0x32aa01ac3850cc5 0x160c2f740a1875a 0x15d41f289f28147)) (q (w 0x3252146c59f0aee 0x4da1f1c2d505ae 0x2f143314693807a 0x32ae2c885fc978b) (w 0x3302661c5e11865 0x1cfc36a89bd16d6 0x7ac33985390e8e 0x6ec21f82bd188e)))) (q (q (q (w 0x118c3d7845f1036 0x24825b5c5e1167e 0x1fb40f08cc18ce6 0x10fc5b588190a16) (w 0x1ebc22f881b0376 0x107c23441e188c6 0x7844c381e116d7 0x2d8429c4cc5903e)) (q (w 0x6ec40d867303c6 0x204c3f68cc508ca 0x7845e2837f070a 0x7862f0881f087e) (w 0x2d8631f837b0cc5 0x16c4148840f17a9 0xe6c1cb85390ad6 0x1c0439f89271482))) (q (q (w 0x199c48d87a509c6 0x1f340f1867314fe 0x30c432b89e90696 0xc3440e8815101a) (w 0x160441185310376 0x2b44410854d0ca6 0x14c4273851b093a 0x261c40d4bd58316)) (q (w 0x2c8440c87ed17aa 0x207c300859b1342 0x17542e684250c7e 0x19cc55d4bd596c2) (w 0x30c629881bb1577 0x194a662c63f0ca5 0x2d845558bd50bee 0x96c32d4aab8c7e))))) (q (q (q (q (w 0x16742fd86010cba 0x331e12d860297ab 0x33262f389c517a9 0x196432e825b0bf9) (w 0x183a665c59d14ea 0x332c64a4bb99772 0x27a45dc4aab9556 0x15dc408882105da)) (q (w 0x19642a48255068e 0x209c312859d175a 0x19cc55588130c66 0x2ee653a85310376) (w 0x2ee65dc8cc91035 0x36c1ef84d50751 0x14e429b82ed082a 0x303c06c818f031a))) (q (q (w 0x25dc350896506be 0x1bdc37c86ff0dd2 0x1fb41b8814d072e 0x7a44d08b211032) (w 0x261c0dd881b0ce6 0xd2c1a187cd1022 0x166c40e8815103e 0x36e2ea866281b3)) (q (w 0x18fc66280d90cad 0x2aac4098bb9192a 0x1e844e18c1681b3 0x63e1fc8818831b) (w 0x15a220ac463076d 0x1c1ea46a18ea2 0x2a4237cc49b164e 0xd823a8c54b1592)))) (q (q (q (w 0x244c37482b70096 0x9c42d94aab84e2 0x2ee626383d29593 0x2ee2662c0650501) (w 0x3314110803307ce 0x1c06a8301019a 0x16f45b84bb98a96 0x332e53983b69993)) (q (w 0x1c241e78cc90802 0x1942a5881f1772 0x1c24b436786ce 0x12443844bb987a6) (w 0x10045dc4cc987a2 0x124c3844bb9876e 0x2ee41d583cf15ca 0xd9c31189b31992))) (q (q (w 0x152c40f85bd00ca 0x124c202870886cf 0x25cc15c45bd9702 0x2ee632e861c9703) (w 0xeb41e583cf0b7a 0x152c1b3841b0b86 0xd9c20d8ccb0b7b 0xf4a664c54b103e)) (q (w 0x332420480051696 0xd9c20d85bd076e 0x2d2a1b3c54b103e 0x2d1c40f8ac10a96) (w 0x1e3c32745bd86ce 0x1f3426c84b90e52 0x98c23684a90276 0x20942d3861d0cd2)))))) (q (q (q (q (q (w 0xc456085d50c72 0x2b3c1e98581004e 0x206429385bd102e 0x20a41dc854b103e) (w 0x2b022dec367168e 0xd9c5a3881f14e6 0x2b22dec5bd0a96 0xaec15a8c47057a)) (q (w 0x113430088248e53 0x2b43d78c470876 0x32545a780329583 0x1b4c38d8ac104a6) (w 0xee451b80570e52 0x172c1348b47053e 0xfa41f383e506ce 0x2db411783cb030a))) (q (q (w 0x2ee202bc54b0b7a 0x136442846d38926 0x3044064813b0f9a 0x2884181862308da) (w 0x19a412a82411022 0x175431d8825192a 0x152c2e58b47053e 0x1c2436988450c4a)) (q (w 0x2db440b818500ae 0xeb41e583cf07d2 0x20a41b38b470b7a 0xbdc54840578a96) (w 0x25444dd43678c3e 0xbdc5658c950bba 0x152c3198a910c3e 0x325202bc057079f)))) (q (q (q (w 0x1413e8c59169e 0x24442a5857f04b2 0xbec140427d80ae 0x32542dec63b0c3e) (w 0x152c2bf8259053e 0x1b4e13e80571222 0x9f42a582270b79 0x1ca63cd87088b7b)) (q (w 0x1ca4003830118b1 0x2ce42d347298afe 0x124c30f86330da6 0x9ec13e87290c46) (w 0x15fc12c85bd192a 0x1e6e02b89110a96 0x31b2428c1e10bfd 0xb2c15a89130ee6))) (q (q (w 0x1c2401580ad0f5e 0x1e6c33483eb07de 0x20a442888250b4e 0x9ec394861f0c66) (w 0x16f464a8299053a 0x1604134827d0da6 0x152c2bf8259045e 0x18ba13ec0571222)) (q (w 0xb0434284df0f16 0x17bc162864f0c96 0x1b8c4ca89fd0f1e 0xbc09d87cd0652) (w 0x8bc40e880d18b2 0xc6440886690afe 0x187c17082f7062a 0x32541f7830d0c76))))) (q (q (q (q (w 0x177441488250b4e 0x160430283cf0baa 0x15c488857f04b2 0x152c13e85c30b9a) (w 0x18e031818880af 0x2bc213ec33d0991 0x1e9214ec1e90ce6 0x1f52160c5431252)) (q (w 0x1f72162c88309b2 0x23121e7c4d309b2 0xf3e1e787eb09aa 0x137e44c84e50fb1) (w 0xeda2dec4e50f99 0x35418546d394ce 0x15b218dc31b0c32 0x11b431146198782))) (q (q (w 0xf3c26f88a68e53 0x130c1f38ab2879f 0x1e6e1ea84c889bf 0x3122022c3ed0089) (w 0x131c30e80cd0676 0x209a19dc9b3090a 0x71c5e1405780ae 0xe241c6881290a3)) (q (w 0x1ebc0f5881a9253 0x11244344945928a 0x2ce613485c69583 0x2ee648d87731819) (w 0x6da5e1c0e3027d 0x23c0da4c0d811e 0xdc40f1896a9823 0x31261a58bc292d7)))) (q (q (q (w 0x332608581111059 0x2b5a649c0d31925 0x44c6644ad78abe 0x2b762948adc9993) (w 0x2ff23d8c00f0f61 0x15743b84bfd8a4a 0x297e2938a5e8ee3 0x2502665c52f15d1)) (q (w 0x149c5dd45298a52 0x2e662968b989283 0x2f7a53dc1c714f5 0x148c6164bbb8a5a) (w 0x30b61078c7297bf 0x328a54fc66f153d 0x19cc5924c73844e 0xea61d083a8964b))) (q (q (w 0x2c823d3c5270f4d 0x149c3b34ca38452 0x2b363378acc8ecf 0x2d7a4ffc52f13fd) (w 0x8246204b5f8cd6 0x21262ab88489883 0x2c123bcc9d50ef1 0x19b457949d58a56)) (q (w 0x2a4e3368a9295e7 0x25e04b80050131 0x2a7a04cc5211911 0x19c449b4a9f8a42) (w 0x2b362908acc960b 0x2e12420c5271081 0x7a45af4b858756 0x32261b8879c96bf))))))))) (q (q (q (q (q (q (q (q (w 0xf0422580810875 0x21e4647451f8a3e 0x33362a1856a991f 0x1022667c74d0a8d) (w 0x15845724cd1882e 0x33562ae83b319a7 0x335e2af85610bf9 0x33662bb8b6d0b4d)) (q (w 0x170266dc3f91045 0x33762e18cc5998a 0x2d1c03282990501 0xefc53e4cdf9376) (w 0x340078744877f 0x15fa3a2c8d90012 0x1e443274c9d993a 0x33861f780468f23))) (q (q (w 0x183203bc42900ed 0x325c5e6442988ea 0x34007821699c7 0x842672c55d0012) (w 0x1ae43794211801e 0x339e2c1864a8de7 0x2ae2674c48d0c39 0x50c3414ceb891a)) (q (w 0x259454f4143828a 0x1ce6202873899db 0x1c2a035c06b0321 0xfac32c419197b6) (w 0x33c61e0856e99df 0x10f2679c2ed0655 0x195a67ac9390e36 0x4845234cf7869e)))) (q (q (q (w 0x263c1ca4cf98962 0x3400786e099f7 0x33f63f080090fc2 0x3c00680090e91) (w 0x1b2c1ca4cff919a 0x2410946cb856e 0x23e415c4d01801e 0x340e0a387fa91f3)) (q (w 0xca682c1b50a52 0x1b3415a4d078b22 0x51c40246cd8c1e 0x1bac1ae835f04e2) (w 0x1952684cd050d4e 0xfe44544d0b8c66 0x343e22e83b69a1b 0x1f62681c1571a05))) (q (q (w 0x13f2688c10301e6 0x9c443344fd8472 0x19ac4904d1390ae 0x19ac2728a7e9a2b) (w 0x345e0dd88750faa 0x3400780091079 0x346e33589229a33 0x34760a681570fd9)) (q (w 0x1fc265bc527196d 0x3d443847f18a4e 0x216a68fc7d51026 0x348668887d301ea) (w 0x348e11c80f30fc5 0x14a265cccb910cd 0x4249dc2b71276 0x22ec68c4d25801a))))) (q (q (q (q (w 0x3c004870c9a33 0x3232386c8c9001a 0x25cc21c4c8d801e 0x1a2c61a4d27856e) (w 0x31ae63586668d17 0x34a6436823911c1 0x23ba695c3e711dd 0x23c48c4d2d87ca)) (q (w 0x14bc5384919953e 0xf04047843c94e3 0x34c6081832c9a5f 0xae415a804d18a1) (w 0x31c6638839498a3 0xca42b5862514c9 0x24244ba87930c96 0x32a613d8ca894cb))) (q (q (w 0xe62699c08f1035 0x7441cb4d358592 0x34e6175832e9a6f 0xd0c0934d3b816e) (w 0x34f600580050696 0x27ba69fc63f13b1 0x72c63e4d41811e 0x318623a8c6098fb)) (q (w 0x350e44b850b0ff1 0x35162b1855f0ca5 0x10e41e083f911b5 0x8e446d4d478876) (w 0x352615c894310ce 0x23aa6a5c25b05b5 0xb6a6a6c6710cda 0x353e05780ab04ba)))) (q (q (q (w 0x35463f181d11041 0x10ea6a9c0cd098d 0x7dc29f4d558782 0x25ee4bd84f09aaf) (w 0x25ac6accb210ff1 0x2ba26adc673113a 0x1f440b4ae982ae 0x357e48583949abb)) (q (w 0x2a8a5edcbdb0f15 0xf945674aa389c2 0x2db41db4d618aea 0x1d4e3a9856a9ac7) (w 0x2db42bf802b07a5 0x359652085b28057 0x19d26b3c2530065 0x10fc4914d6982a6))) (q (q (w 0x35b622489229ad7 0x2c1a604cc090ccd 0xd7a6b7c52303b2 0x116a0d7ccf3035e) (w 0x1fe46b8c53f0a1e 0x7540e58d738f6e 0xe5a6bac397038a 0x2abc55a86f7034e)) (q (w 0x1ba40d741a79236 0x35d20d7c2ed132a 0x35cc44c4d75913a 0x7140ec81d50396) (w 0x26cc24b4d73913a 0x1c8452f49b38c46 0xf3c68d4d779272 0x35e644c81bb114e)))))) (q (q (q (q (q (w 0x19d26bdc45b0a7d 0xe1441a4d7d81fe 0xea42774d7f8706 0x360e2ca8cb49b03) (w 0x36162f08b3f1641 0x64250fc625143d 0x1ccc52f4191889e 0x361e59f89a0889f)) (q (w 0x18c26c4c63314e9 0x167432c44a18942 0x1d342a24631869a 0x36360ad8ab09b17) (w 0x14e43a389311995 0x36460478a269b1f 0x2ab26c9c5411591 0x9c42a34d9588ca))) (q (q (w 0x5c00f82bb0ade 0x307435d8699020e 0xcb463782e305d6 0x163a6cbc2390652) (w 0x163e2b5856f07ba 0x1b9c1758d3b155d 0x119429f4d3b8cce 0x228c3db81f91b33)) (q (w 0x15ba6cdc2c9058e 0x189461b4435886a 0x2e5432988a50a82 0x2e5642d8591177e) (w 0xca23bfc77f0651 0x9c44504bbf8462 0x35a60a78d68986f 0x6143d04d9d8cfa)))) (q (q (q (w 0x35f26cfc3610dd6 0x8c449a4d7d81f2 0x3686135826f046e 0x29226d1c4e10a69) (w 0x8c450d4a4984e2 0x151c2b74a1b846e 0x1a0c6678bdc9b4b 0x1992667c2eb126a)) (q (w 0x19cc6b746658472 0x2c946cb83949b4f 0x1c0436a86e70f26 0x36a633986670f46) (w 0x228c6d5c5d51b0d 0x22741ca82bd0592 0x369c6d44dad8ce6 0x22640dd88331136))) (q (q (w 0xb845244da990b6 0x36be54889b91142 0x21c26d8ccb51145 0x17544dd4da99b52) (w 0xaec13482711142 0x86434e8107002e 0xb0c15f82e31146 0xe54194832d0592)) (q (w 0x1c0436a86e7164a 0x226c3338d6f1a76 0x6ec42d88711066 0x199a592c8990ce6) (w 0x2c944528c6f0dce 0x19cc0dd885b10e2 0x16e44504b259132 0x1aec44b822d1b5a))))) (q (q (q (q (w 0x24d460e815b00a6 0xab41ae836105c6 0x1d8c3808395057e 0x18143d086670dd6) (w 0x21c4419889b110a 0x8dc44c86730376 0xe5269dc85b0462 0x1bac380835d055a)) (q (w 0x229417687a10cce 0x216c4388b251a76 0x227c44c86730376 0x32ac4514b259b52) (w 0xad42e682bd0592 0x152c45082710b66 0x1b546d78d3b8a82 0x227c3d086670ec6))) (q (q (w 0x183c25086129adf 0x1aec3c585450943 0x2a426d4c67d0d0a 0x139455d4dad8a96) (w 0xb0c49a80831b2e 0xd5415d82b5002e 0x1b9c3c98329065a 0x8e433387a30daa)) (q (w 0x24d255dc36f0ce6 0xad400b82c3010e 0xca419683550576 0xdbc419889b110a) (w 0x187c50f85769b2f 0xb244a14a1f8a96 0x16cc208804f0ba6 0x24d450f88a10b72)))) (q (q (q (w 0x1dbc44282e106aa 0x20cc1b7889b0d0a 0x2db45904daf86da 0xdc43fc889d0a96) (w 0x2f3a6d9c871164a 0x9c42dc8ab100a6 0x36bc55a8db31142 0x86433e86bb045a)) (q (w 0x365c11782370462 0x1d8c36a86e71212 0x18143d086670f46 0x227c1b6836f0ce6) (w 0x226459288a71576 0x20cc438885b0376 0x36325e7c8851136 0x2ec23e868104de))) (q (q (w 0x288c30786130c4e 0x16da381c7030f42 0x14c6bc8b05183e 0x41c340812d03d2) (w 0x9c45588d69016e 0x1aec3b787030a8a 0x86433e86850d3a 0x1b9c6378bbf046e)) (q (w 0x199c55a87630e02 0x2f3c45282ed0f42 0x20cc44d88851576 0x226433981bb10b6) (w 0x21c4592836d06de 0x29442b5412d914e 0x142c42285410d3b 0x1c0e11c86330a2e))))))) (q (q (q (q (q (q (w 0x1e4c3818c6f1149 0x8e433387a30dce 0x1fe444c86730376 0x2fcc590470386e2) (w 0x227c44e86331577 0x56c2858896979f 0x1a040ac8d4297e7 0x15141388ab117e6)) (q (w 0x1a1435d878b0942 0x8dc11882190cfa 0x199c51186e718de 0x2f3c45282ed0f42) (w 0x20cc44d88850e06 0xdbc44c86730376 0x19141b887f906da 0x216c4388b25025a))) (q (q (w 0x16042c18db0825b 0x7c15c856d057a 0x173c5644703802e 0x2c965438a4a8b9f) (w 0x17342c085ef1145 0x152c4dd85771472 0x1514314860e97e7 0x187a60fc74b0432)) (q (w 0x5c49a4d79860a 0x22404186809b1b 0x36be3b98aa09b2f 0x17fa6d8c0d50609) (w 0x1edc2328db38baa 0xaf416482c71146 0x333c381832c9b6b 0x9ac48989950e9e)))) (q (q (q (w 0xe5463886f704de 0x226c44288a11b6a 0x1c0e11c866d1066 0x205c667c1f90a7d) (w 0x36de41988851b2e 0xe5c6dcc1c50a7d 0x36dc51889130dee 0x309445187b708ca)) (q (w 0x9c463882c9058e 0x226c17182eb0e06 0x1c0e11c866d1066 0x31e43bf8db5186d) (w 0x1dfc17687028eff 0x1fe2381c2390cda 0x30de1b88a318a2a 0x162c6c647038e06))) (q (q (w 0x28e4325832d1146 0x9ac31289951212 0x1bdc37d826904de 0xe5467d8c710c3e) (w 0x226c4428db50a96 0x2294170866d1066 0x276c3004d8d85da 0xb1c45187b708ca)) (q (w 0x31c44edc2bd0592 0x22746c688a104e2 0x229c381889f0cda 0x3636438885b025a) (w 0x19b46da8d5f143d 0x8b421985b8943f 0x2aac48d86810e96 0xe5436586f70ec2))))) (q (q (q (q (w 0x276c219c2eb05da 0x8dc6d08a1f1142 0xbb44528d8d045e 0x227444d888505c2) (w 0x1c0c44f866d1066 0x21c442d812d114e 0x307c5f988a48d97 0x9a4137826b0d02)) (q (w 0xcac1af835d016e 0x2654374877d13fa 0x36d41ca86f70dfa 0x20cc44d88851142) (w 0x8dc1178703113e 0x1dfe336877f0462 0x1ba437b89db0729 0x1b2c3bf827106ba))) (q (q (w 0x1c0c44f866d113a 0x21c442d812d114e 0x152c31c8d628d97 0x1dfe69088168e07) (w 0x4b44388c370d95 0x276e2a08a3a8d97 0x287e0a381571a85 0x16040c287531add)) (q (w 0x367a3a9c6330ca6 0x226c44287531b42 0x205c50f885b1066 0xb844dc8541186e) (w 0x28ee4e486528ea7 0x2aae4518633113a 0x1d4e3a98bf38ce2 0x2fcc1ca82c91555)))) (q (q (q (w 0x1d4c1af86e90dee 0x1d4e40b8a1f186e 0x69c0d786f71ae9 0x216c40b8c3705da) (w 0x6be0a38a30834f 0x274c2bb89db15a1 0x8bc11c8a09113e 0x6bc5218a3d0dda)) (q (w 0x19c461b88a305da 0x229442d8817034e 0x1b2c09688710ea6 0x14fc1f58986834f) (w 0x6be31981f70ca6 0x10cc376cdad1141 0x31c411c8237113e 0x10ce42d8833110a))) (q (q (w 0x33ec69d8435113d 0x26e42a084331b42 0x20cc44d888505c2 0x1d843a7891310b6) (w 0x10ce1ca86f71236 0x8e413886ed113d 0x10cc63c835d086b 0xe5437b86e910b6)) (q (w 0x14fc23287b68867 0x227a376c1c503ca 0x15043198d3b0d3a 0x8e4568889e8d3b) (w 0x18cc17089b90d3a 0x10d4194469d9146 0x1d3c3b0869d06ba 0x1bdc48989950dd2)))))) (q (q (q (q (q (w 0x19c445186ed0726 0x30dc0d787d90866 0x366c42d8871113a 0x6be365812d034e) (w 0x184c31584e908f9 0x1d2c39385450c1e 0x9ac34086831b52 0xd7405b827104de)) (q (w 0x1df448d8cf31486 0x8dc11889950dd2 0xe5463c86f70472 0x25b44c3443385da) (w 0x228223ec1f7086b 0x8e4138889f172a 0x1ba43be8c6f06ba 0x1bb41c986f7132a))) (q (q (w 0x19c4451847d0fb2 0x227444d88850866 0xbb46cd86451066 0x6bc4528c3710b6) (w 0x1b2c0968871034e 0x69e1fc897a825b 0x32720d7c38d102d 0xd1c41a44338a96)) (q (w 0xa942e343478686 0x178c5cd447d8532 0x1052274c5ff0c02 0x13a6274841588ba) (w 0x20d22a2c27106b9 0x6ba2f1c2d705aa 0xc74331462b83b2 0x35ac549469d8642)))) (q (q (q (w 0x1e3c37b88a7079e 0x6ec44c86731236 0x1bb62a186128d97 0x2bc2393c10d12c1) (w 0x32d23a7c673057a 0x175444e874f0f3e 0x20d41508ce28e9f 0x1a7412d8cdf0ea7)) (q (w 0x25a41cb477d8baa 0x2cfc21f8bc506d6 0x1d3c3be879f9b66 0x1d3e339889d0baa) (w 0x228c3bec84d126d 0x226433981bb0e9e 0x258601e813a8e9f 0x18ec331836b0f39))) (q (q (w 0x331451c49698ce6 0x27d415e89690a9e 0x6ec44e8223044e 0x34524b4c5d51132) (w 0x97c4ab89db887e 0x287e44c81bb106a 0x3ac15c822f067d 0x1f433389f90daa)) (q (w 0x1edc30b838d102e 0xa8416a8a39179a 0x6ec15e8a1f0532 0x185e09688990ce6) (w 0x8845e28b21070d 0x185c6d989f5167e 0x17543a788a7113a 0xa6c671461792d2))))) (q (q (q (q (w 0x28e42e080650502 0x17544b486170a9e 0xd8456984f08c2f 0xe6437b86e912ee) (w 0x225c53587f906e2 0x1ba644e89a11642 0x1ba43a7c4631495 0x1ba62ea82bd05b2)) (q (w 0x89c37489db1b65 0x19cc0dd88710446 0xa6c5e246e99132 0x36cc6c18b3f106a) (w 0x175444e8cdf1376 0x10fc5438d5a92d3 0x21c42ca825312ae 0x1d4c15e88990376))) (q (q (w 0x51c356475392d2 0x35fc3fc838d102e 0x36cc6c18b3f178a 0x175430b86e90ea6) (w 0x6ec0968871113a 0x185e45388990ce6 0x3562356c5db0e05 0x246c57646e986e2)) (q (w 0x228c3a9c2c90e07 0x226433981bb0c2e 0x10fc1f84617914e 0x345459e859f0082) (w 0x198c31d8b21106a 0x17d40584969913a 0xb5c0fd803b04ce 0x8bc4b480810f6e)))) (q (q (q (w 0xad43fc836b00f2 0x9c4644879d1286 0x21c433986670daa 0x18ba133c12d068a) (w 0x25a6325864f0946 0x25a42c089db0c01 0xe5c1b686850f16 0x92c13382bd057e)) (q (w 0x1bdc419889b106a 0x21c4339891b0f1e 0x2043db42678c0a 0x27d415e82d51286) (w 0x1b5444e82210bc2 0x99a4ddc8710cce 0x174a133c12d169e 0xef436249db9646))) (q (q (w 0xedc3b68569093a 0x1edc2e9858108ba 0xafc2fe85ff167e 0x104457882bd058e) (w 0x150c56485b90b9a 0x1b2c4dd8267114a 0x227444d88850bce 0x1d8c44f8271114e)) (q (w 0x6ec3d187930f42 0x99e44c867310e2 0x99c45182c915d9 0x19cc0dd854d1236) (w 0x99e45088a71132 0x16e41dec4110ba5 0x2bc2365c7631592 0x26ee44c86730376)))))))) (q (q (q (q (q (q (q (w 0x15045648b030ed1 0x9042fe85770b9a 0x118c30047698b2a 0x51c0d74a1f8b26) (w 0x2c8409688710ff2 0x21c4138889d06c2 0x199c34686e9143e 0xaf416387b7143e)) (q (w 0x19cc0dd889d1376 0x99c43888a11132 0x1ba6164879c84cf 0x1c0e16486730e05) (w 0x229c30b82671146 0x36ca133c8990376 0x14e41a3843f0542 0xe6437f89650d82))) (q (q (w 0x19cc0968cbb06d6 0xa646c246178baa 0x1941b882810ff2 0x153c51c85c10f3a) (w 0x19cc438889d0c2e 0xaf43cf46178baa 0x19cc44e85d50c2e 0x1b045e683468c2f)) (q (w 0x8cc4ed43478c66 0x2b242dc82b50822 0x1e843d28763131a 0xdb41a388a50a86) (w 0x226c3ce836b06de 0x9c42f3812d1066 0xb844a9479f90e2 0x174a4a9c8711372)))) (q (q (q (w 0x16e434284110ede 0x1d8c1738a319592 0x22942a187a11492 0x179c419889b12a6) (w 0xafc161887104e2 0x1b2c3d042e78f3e 0xd1c3b788a50a86 0xb9c1b5836d0d0a)) (q (w 0x9c43cf82c3057e 0x227c30b88a10a9a 0x4b443888331136 0x14e2173c5e70ce6) (w 0x32d421f82bd17d2 0xb9c2c8867312ae 0x17843b48834868f 0x21c43ce82bd1956))) (q (q (w 0x22840968591174a 0x178459e8ace8c2f 0x15245658575106a 0x185c1b887f9179e) (w 0x15942c88ba5068e 0x19cc0dd887105ce 0x26ea173c12d1132 0x99c17388a30592)) (q (w 0xb9e3a78b2084cf 0xd1e1a485970cb1 0x150c3d087630b71 0x4b431582668c2f) (w 0x746b442679132 0x23c15d81b513f2 0x1e944c68939134e 0x1a143af858e8c57))))) (q (q (q (q (w 0x4b41c681848d97 0x1da60478528830b 0x250a3cfc1571821 0x1e7c40b4953811e) (w 0x21c4352812d071a 0x1e7e13384ff112e 0x21c46da8c370725 0x269c3b449bb84ce)) (q (w 0x9c40ab83610dde 0x225c4508871035e 0x14fa1b0c9bb025a 0x30dc1b046ef83fe) (w 0x1e7c37b826710e2 0x2912133c26709fe 0x614133436187f2 0x6146b981ae830b))) (q (q (w 0x116429f4185825a 0x2f0a133c50f035f 0x20415b479f8682 0xbd636d82f49377) (w 0x58236dc3b90af9 0x21a20b0c67b0d3e 0x12fa51ecc270b3a 0xbd2522c39d0742)) (q (w 0x199a17ac20d017a 0xb3c1cd4a6b987e 0xdde3798376859f 0xf0437846f3861e) (w 0x186e30d8a909527 0xa9e15382a11955 0xeec26884451349 0x112c22487c49557)))) (q (q (q (w 0x2b4e04788109597 0x1f32576c22f0db5 0x2c8e2588d2101ee 0x34025a7c27b1905) (w 0xd2c32b4b95801a 0x18cc4224b9b8c7e 0x1c8425984ee979f 0x1dde3bb85f297d3)) (q (w 0x2fce1bf837b1a31 0x1ec24cfc239133d 0x1aba608c2d505ae 0x2fa653f893917d2) (w 0x30de11c83c10581 0x1f1a61fc8d51919 0x2045134c718102 0x167c3004c79858e))) (q (q (w 0x1dee164877a9907 0x32363bd8743153d 0x1d0e54f87431541 0x2fee2248bfb153d) (w 0x331640381491165 0x24de54f8967126d 0xe5a227c44f1869 0x21044474cfb86e6)) (q (w 0x1a12680c3a1110e 0x34ee1cb870b06e6 0x22626a1c4db1355 0x24c461a4d598ce6) (w 0x13b405f86749ab7 0x234043842d09e2 0x2fa60ab8be89abf 0x355247cc8f90ad9)))))) (q (q (q (q (q (w 0x2aba5c0c2391702 0x269c5ef4d6385c2 0x6d41ac8a6a9ad7 0x155c3244a6b9ad6) (w 0x164432c46498ab6 0x35be4d38c349ad7 0x270c6bac40f09e1 0x6026bfc7a11242)) (q (w 0x2d220c0c005000e 0x3c6924b4986d6 0x55c42b4d258012 0x366e07181349b1b) (w 0x29aa514ca2911cd 0x2eba535c1d90ce6 0x1a6c0844baf868a 0x17741c28cba9b3f))) (q (q (w 0x36d607181389b43 0x30740da83590c55 0x19cc5ef8a6b134e 0x18ae1b6808f03b2) (w 0x2d0a3bec66d0ef9 0x5a441e4a6b8dee 0x285c1974bdf82da 0x36de03680aa942f)) (q (w 0x115a374c6710dd1 0x3ac4ae44578e3e 0x25762a08ca48e3f 0x572652c2ed155d) (w 0x13b20aec67b0d3e 0x2a7c43447318e62 0x78c0f587ac9b77 0x368e2228da29b7b)))) (q (q (q (w 0x2c062788b0109dd 0x36fe1a586370cad 0x193a30cc2390c31 0xaea6e0c67309a6) (w 0x3c39e4dc380f2 0x19526e2c00d0012 0x4e22ccc34d0b32 0x9c4614465581ca)) (q (w 0x2400787249b8f 0x11d43094dc9801a 0x78c6444dcb85da 0x221c4c24c898ce6) (w 0x26126e6c8ab106e 0x373e42588cf1122 0x1a02124c2570491 0x29f26e8c15902b6))) (q (q (w 0x1ec26e9c441088a 0xefc25e4dd586fe 0x6ac53f43bf8976 0x134c0448083077e) (w 0x35d2041c7a30e56 0x20c53f85350352 0x246c3d0873f1386 0xa645ca408389a6)) (q (w 0x21f452f87f48113 0xefe11c8ccc8357 0x297c0e68d5b0e75 0xfe40a489fe9ab7) (w 0x208c57487c293ff 0x339c4414ae990fa 0x30d2673c87b10fe 0x11b44204917922e))))) (q (q (q (q (w 0x21fc13888e29aeb 0x376604788129baf 0x2a526edc449122d 0x173436e4ddd839a) (w 0x2ba445846dd84d2 0x200c2a18ac895d3 0x37860f487e69bbf 0x378e0ec81e90f99)) (q (w 0x1f6c3ea87690f99 0x3400488389bcb 0x23446e44de7801e 0x37a61e088dc9b93) (w 0x22ca6edc08f1bb5 0x379a6f5c87f0ed2 0x13944414de7915a 0xd0e1a18c009bdb))) (q (q (w 0x1f52692c7bf1a49 0x23c61a4ded9bda 0x14e422488fe9bdf 0x39a6f8c5310a6e) (w 0x26e2073c1a3095a 0x175466e4df38f62 0x37b46ee8cac9beb 0x1cfc2258cb29bbb)) (q (w 0x3400482109967 0x22dc6ed880a8423 0x160c56f4ddb91d6 0x37e622488249bef) (w 0x37ee3fa814910e5 0x31aa3bbc5830eed 0x24043fd4dfd9882 0x20046e24dff952a)))) (q (q (q (w 0x1f9c26a88a29b8b 0x1fec1b088049c03 0x380e68b888286c3 0x2a405783ed008d) (w 0x381604087c8808f 0x1da670c26519c1 0x45467c40778552 0x2c8e1938b2299f3)) (q (w 0x2e1a6aac52b1aa9 0x14746074b878ce2 0x34be2958d2e9c0f 0x2a8a6a0c52f1a81) (w 0x19a40514aa38a42 0x368e3358da28147 0x338a4faccd713e9 0x14b46434ce3844e))) (q (q (w 0x1ab62b186ac8a5b 0x27fa643c1fb1ae1 0x15644ed49ff8392 0x245633589148ab3) (w 0x2de24b5c67312d5 0x14946a345238a46 0x246629089188a4b 0x13a249ac20d1269)) (q (w 0x19cc49b44e98452 0x276e2978c74926f 0x245a295c52b186d 0x149c67a451d8a3a) (w 0x2de61148d84922f 0x5261bc5271abd 0x19ac55140158416 0x14862908da29547))))))) (q (q (q (q (q (q (w 0x2fea60bc527182d 0x19c43bd4bfb8cde 0x31d63368a028ef7 0x13a2578c66d15e1) (w 0x19c464644e985aa 0x14760e6851c991b 0x10e2580c5271601 0x12642054cf58896)) (q (w 0x28e05188b29a8f 0x201214fc29f1729 0x26826afc8091bbe 0x5344024d858456) (w 0x377e5248aaf1b47 0x1eb2162c2c510e1 0x2a643e641cf839e 0x20940e388069533))) (q (q (w 0x2a640e381ce9c13 0x73e5228884838f 0x29165248ddf1161 0x21c643884d310e9) (w 0x11629f8045027d 0x1e46441879110e9 0x2c326efce090fcd 0x32b43fe4e098772)) (q (w 0x382e0a68c16995b 0xeda52eca5d08b5 0x411f4b5d96ba 0x83434882f30d86) (w 0x22bc05188b68003 0x1fb40ed87ae8147 0x23020e3c1c71532 0x8fe47588a309a6)))) (q (q (q (w 0x305a179c8711105 0x1a460a68a9f12f2 0x16da361c7691035 0xb2415a49799a1a) (w 0x38360f487d49533 0x764707c38d1049 0x46c25e81849c23 0xe344104e1381d6)) (q (w 0x38542c18bb89c2b 0x46c3934bb983b2 0x1d4c1648bb88e4f 0x37c0fd81349773) (w 0x385e01e8b209c2b 0x386626984c70309 0x37ae49c89a71bd5 0xdc464482af1811))) (q (q (w 0x142c63f8807036a 0x269c1c688251bd6 0x2ee41c4887f1272 0x1f325dccbb91c22) (w 0x3776075811b1bba 0x1f346f68901195d 0x25a26f5c0eb0236 0x12143104bdb97b6)) (q (w 0x386e0fd81a29c23 0x38760f181d90fd9 0x1c2270fc1d91041 0x38740b48e2183b2) (w 0x389601e80aa9c47 0x20a2713c3711b4d 0xe3445b88830ed2 0x202c2858939134e))))) (q (q (q (q (w 0x220c47582c91912 0x131a714cbb90712 0x142c4054b2f965e 0x24e43908b2e9c57) (w 0x38b635780eb165f 0x38a40ec838d1051 0x21345014bb99772 0x126c1d6879a909b)) (q (w 0x83410786128f37 0x38be3cd84c69c53 0x14a2376c4750dd9 0x2082041c8270106) (w 0x25064a0887b0ed2 0x237c440884f0105 0x134c324838d1282 0x24e439789a7030a))) (q (q (w 0x20e1c487a31212 0x38624a0c1231bd5 0x29fc27289410f36 0x24e44d380830f37) (w 0x29fa041c3890016 0x1e6a718c18509a6 0x10f23cdc939134e 0xeda719c3f91bb2)) (q (w 0x38cc43e4e35928e 0x38ce1dc89390e36 0x7ec29480790155 0x253471a806d007a) (w 0x20143f28ae91046 0x38cc7038841119a 0x250470c84c908da 0xe3419d8a7f09ca)))) (q (q (q (w 0x153449c89a70e42 0x2ee41c480831c62 0x132459e83d48107 0x134c27281851282) (w 0x175449c8a7f134e 0x20e1c480831772 0x2ba659e894d1c69 0xbcc6f58e330991)) (q (w 0x14c41c68a7f09ca 0x38d26f5c939134e 0x1c2440f87cd15d6 0x2484597843f02ae) (w 0x4ec0fd8a12965f 0x18040648d5f026e 0x126c6f285cd0bc2 0x2e0c59e8c7707d2))) (q (q (w 0xe3459784c9075a 0x250470c846d1c0e 0x29fc26984e5030a 0x269c39087631bd6) (w 0x20c5dc89390f42 0x1da43844b2f8712 0xe340c28be31062 0x24e44d38a7f09a6)) (q (w 0x2cbe59783890106 0x37d451c829b19c5 0x2cbc1c4854f1abf 0x84c51c4de59772) (w 0xe247184deb842e 0x37946f58be31c0f 0x20e0418bb9165e 0x2ba2597c4190811)))))) (q (q (q (q (q (w 0x29fc65784c915d6 0x16cc2e6879b023e 0x357c45882710a86 0x22b45dc87a10ec6) (w 0x22d42a78873115e 0x1e6e1c480831c0e 0x180445882bd12a5 0x38d440c8c7712ae)) (q (w 0x1324242894d071a 0x29fc27289411c32 0x24e433389a70daa 0x2ee47188873115a) (w 0x20e1c480830f36 0x1e6e51c829b1be9 0x18024a6c6611b0d 0x10fc5a18cd7145a))) (q (q (w 0xe3428589211bba 0x29fc26984e5030a 0x246c49c86f7134e 0x20e04183891772) (w 0x254e2cf8a6d07e1 0x139470c89410309 0x34c311494189a6 0x7a43d54a2d81a2)) (q (w 0x305c4114a6d83d6 0x208c6e3881295d3 0x1e843b1881913d2 0x387c1c48d5f03b2) (w 0x153c0418bb9071a 0x38740b68e2293d3 0x1cac1e08e1295d7 0x2d0e2698de30f46)))) (q (q (q (w 0xe441b7836d1bf9 0xb845588a4902b2 0x153441189b304e2 0x2bda4d9c8151032) (w 0xf8c25c82f70c76 0x17545d789f50782 0x19240ec88131366 0x7140c284d31686)) (q (w 0x1e3c6f18531128a 0x387c3d1872b1236 0x35d426342f78092 0x255a4d9c8191046) (w 0x343a57bce3518ee 0x145c4d98af70dae 0xbdc08d81d9103e 0x25146f18bb91c42))) (q (q (w 0x20c1c68e1d0a62 0x124454781849687 0x43406f80d708da 0x1e8c3958b430602) (w 0x378c70e8e1f0712 0x2a3e4f48083071a 0x46c0ec89591365 0x3884031806105ee)) (q (w 0x20c5758de31772 0x38645f7864c80c3 0x18406880cb01a6 0xe34575891b0f1e) (w 0x18604189e9151e 0x3872031c1e30e79 0x20c030838d0a16 0x20e0ec881e80c3))))) (q (q (q (q (w 0x369a068c2e10e51 0x235c44a88530c56 0xe3441483891106 0x47c53742f780c2) (w 0x149c29788188c57 0x1ca627f81ba8a5f 0x149c457452f8a5e 0x22562c18b868e7b)) (q (w 0x22ca4acc38d0a5d 0x149c3dc49b38a4e 0x2a3e31c8e1093d3 0x4da575c9870375) (w 0x15842fd4b438952 0x149c4394bb98abe 0x2fbe29387fa97c7 0xf2c687c27d0af9))) (q (q (w 0x282c5214d878b26 0x1dfe591877e9417 0xfc44f98025048d 0x1b024f9c5930afa) (w 0x8e41944b238262 0x37760ef87aa9b8f 0x37963d681e50f95 0xca2293c5271161)) (q (w 0x1f445754dfd85ca 0x1eb2703c72915d7 0x2372708c1dd03ca 0x2f9a6e3c8691b8e) (w 0x37743e54e13823a 0xf2c0de84c89bbb 0x2045024e198a5e 0x27a40e2895914c2)))) (q (q (q (w 0x1cf40dd852f03f2 0x6ec703853f1c32 0x9c463c4a059316 0x6f463b4c7986e2) (w 0x28163948a049c0f 0x14ba70cc3cd0989 0xb4c57d4e238716 0x295652a88ee95f7)) (q (w 0x195c53a86870c3d 0x8941a789fa8d0f 0x2e1c43f49fb8456 0x2e1c4344e318f6a) (w 0x2f4c52b4b878f66 0x16ac16582710e7a 0x11844f4845f1366 0x262c36b80eb0376))) (q (q (w 0x2f8c4ac8a61140a 0x28642938aeb1c46 0x2e0c1f589ce8a4f 0x262c502852715d6) (w 0x16ae2428ab28a4f 0x5ce0b981770e49 0x149a0bbc3e50985 0x168c32c45278e52)) (q (w 0x27a646883b69367 0x11fc36b84850da5 0x6ec3e881f7140a 0x1b4e297898b022a) (w 0x4dc09e831f01d1 0x295e2ea8ae49433 0x1cf2575c3a315dd 0x2fbc48889970472)))))))))) (q (q (q (q (q (q (w 0x261c28a83eb07ca 0x1f442938a050376 0x2f8c531895914c2 0x261c61d852f0716) (w 0x1f444c58a050376 0x14be5c189868a4f 0x262c50281bb0a4e 0x1b4c29745278fa2)) (q (w 0x28144c587d10a4e 0x26dc52141bb8376 0x1ca40dd452799e6 0x14be7088ddc8377) (w 0x1b4e3ea81dd0fe9 0x2c1a394c419080d 0xa4264473d8376 0x72c3d647d1805a))) (q (q (w 0x2104411495983aa 0x55c277498b9032 0x240439989978376 0x26de075846d1203) (w 0x22a43ed8caf1861 0x29860ab8e2c940b 0x1ee2531c1d9117d 0x7ac3e14aef83d6)) (q (w 0x2fbe0ec881897c7 0x25ea618ca631045 0x30ee0dd83f91a3a 0x377640c81cb0ff5) (w 0x202a708c1d10f95 0x1f92711c1bb15be 0x6ec53f4e2d83d2 0x144c0f9896c9c67)))) (q (q (q (w 0x30ee1388c3a9c6f 0x6ec69b80f311e9 0x334e2ae8cd291eb 0x14e25f1cbe3117d) (w 0x6ec22580811966 0x34de31b8ad09967 0x29b43ee81e50f75 0x38e63cc899694db)) (q (w 0x1ccc60b4e3b88da 0xaf41388d909c7b 0x8e436882ba9b23 0x2fbc45446d18376) (w 0x16742ec8c949c7f 0x2aca2ecc6010bfe 0x112c6c74e41894a 0xb546f34d8f8376))) (q (q (w 0x107c4eb4e4385ae 0x6ec0c688be93af 0x251e20f8946831b 0x391620c847d13ad) (w 0x2d7255fc59d157d 0x391e2368b5d93da 0x14fa724c9971315 0x2443a44e4b88c2)) (q (w 0x393e06687a89c9b 0x1a2204bc09700cd 0x109c61746899a8a 0x15c430e4e51883e) (w 0x336c2764e538ca6 0x394e72984c299b7 0x2c7256ac7d115a9 0x1e646074b1d8376))))) (q (q (q (q (w 0x38460e58e109cab 0x217a5a9cb531081 0x11244594e57871a 0x1b0e36188a89cb3) (w 0x2ee426483cb130d 0x201272dc53f037a 0x39760dd8841181e 0x384c26381231895)) (q (w 0x1e844e18e5c9cbf 0x31e43dc4e5d8376 0x11b472e87fb1162 0x396c2a68e5f18f3) (w 0xd4c29f81c503f2 0x264428684590a2a 0x2d7272dc3530a2a 0x22543dc4c7998f2))) (q (q (w 0x1dcc45b88af1166 0x11b40dd891b1cba 0x7e463c854d1cbe 0x1ee244ac353038a) (w 0x397438087fb18ba 0x11b452781bb0cce 0x116c63cc3e50986 0xd4c4c888950a7e)) (q (w 0x355c1f28b40912b 0x144472d88949cc3 0x14544c889870a1a 0x1da4411489586a6) (w 0x341272dcd1d182e 0x269c72d8819011e 0x7143d089391386 0x27ca72dc1bb12da)))) (q (q (q (w 0x164c1e5857d04fa 0x264472d898684fb 0x396e44a83530a2a 0x208c26380eb1bfd) (w 0x347472e8c1708da 0x24e44d387a11386 0x203c3fd4dff8376 0x6ec33387011bfe)) (q (w 0x71472581c69cc7 0x340c66541c79cc6 0x37fc4d388190f72 0x2ab2725c1bb1272) (w 0x31e429f4aad88c2 0x71c5568e4b038a 0x26444c388951cb6 0x69a0e3c3530a2a))) (q (q (w 0x239c514814d06e2 0x6ec1a9866d1016 0x225633688b6834f 0x26de63b89b709bd) (w 0x225249fc3cd127d 0x14540e38c79834e 0x392e0dd891a838f 0xe541b88cad1c45)) (q (w 0x32244544cad93b2 0x11fc2368e5d0ff6 0x17ec15e8581195a 0x1bdc20f842513ae) (w 0x32b60dd89d91c96 0x291455a83710fe5 0x2a3c26382e101d6 0xe34656851b094a)))))) (w 0x522c1bb13b2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,24846642993039092099235815724867576661325478240270),(16,130868802688602808906743815),(17,515043509127709532471063355532),(21,1040455773099180175),(25,1044962122311057576),(26,134156257697949),(28,7416311777694326096007),(34,557128634464950065476003823750),(35,435805674616520401644369838214),(43,1058472916629209118),(48,614087779472288341232139903070),(49,5756041752418271895585),(53,47193029724323313617888399344361668618),(59,130302598029450),(65,125904685375521),(68,1026919682966642856),(75,61057026495177247754911883),(76,1504264404458881038),(80,123159598211216),(81,911198831170329092483483123760),(96,916177787583101432530488442964),(98,12080865429),(104,133605830058035),(108,1121528809910419486),(109,134156593750204),(112,64383048328715367900954771),(115,465519862336850895076083253388),(148,963870386017198219),(150,117660227911766),(161,123615100178952994481725446),(165,13651113095330943262770),(174,1338782645162543749576811622776838),(176,1825580289944514897476308764278790),(185,8855279415932480438384),(187,118211594559689),(192,981871590655615111),(193,981886983952629915),(194,14362820694),(198,8634085103187788521498),(199,981871587366625310),(200,18777373921608059924081185396179214370),(211,9150638988643307053115),(213,104580717310647218387501087),(215,1085492869623087264),(216,316941969459806189157441781774),(221,95),(223,1121530460318908568),(227,74962366987692854168182843),(231,1540348726613663766),(240,1085482420772519966),(259,80273610948643),(264,1026919682631073959),(265,94018043199622),(266,98416089710726),(267,124804368777350),(268,14905419600110310195234),(269,92918531571846),(270,95117554827398),(271,99515601338502),(278,194621209362531),(287,9150666047630171045977),(291,100066833784966),(292,15436406921),(295,7302553858654636807934968194465862),(307,1085492869622661277),(315,10994736881380184383498),(318,1085494518219407561),(320,102266125508746),(321,128655344107691),(322,128654404575370),(326,1085494518957547689),(331,128452353101016640017219596),(334,53332622573593),(335,1067478468093370536),(339,1121528813870096557),(352,38689869460746878073749542),(354,9150548933144977547322),(359,1441222252254461969),(366,16107577488),(367,833265998702715032),(371,8892393620048958431377),(376,11289668611578937106450),(377,9150593984536695742522),(378,282270278373146871828672757766),(379,74961887142613322904117342),(383,1094498968359362743),(386,837769598330101906),(387,1089973376620331187),(388,1089971177462849682),(389,1089973376486105234),(397,134704335896755),(409,136351858450599),(413,1094498968695120058),(417,16711606453),(419,1121523314298642585),(432,109416420733220924303040540),(435,9187577560622870315189),(443,247606446115881701997610811420),(468,282280555275775397087943393298),(478,1639371844329496620),(479,13208386729564038815799),(484,12027736550504451858438),(487,1117015867252736089),(497,8892141388778314014750),(511,12175328519691929477130),(517,1053962723422060682),(522,1085492868750647441),(525,129207784546474),(526,62871706699349633019265160),(528,130307766091985),(532,13651113095330339184727),(537,8966176092743229816966),(538,132506453811360),(545,108505815185859776881467462),(551,3948013076934201417742),(555,119687788644910898784829456),(556,1085492869623087313),(557,1026944424327389329),(574,129206173704365),(575,118211594150041),(576,12470512453668838203410),(588,133055269986450),(592,112443752355270242096021554),(623,128108541436114),(628,1121528812594897041),(637,125359426855112),(638,468430990793433110),(642,125359024046237),(649,125359426699421),(654,38689205305889981880049678),(655,1504258906900848657),(656,193522167455817),(657,38689205256323997699883030),(658,100953940049925980071526414),(659,4243021385370123321366),(660,10551947470165694996494),(661,4722884455657577832503),(662,3209981194294905790478),(663,85772108693537),(674,1414189110893436978),(675,194621209395299),(676,16242262243),(678,15705358563),(679,16242229475),(680,86441553801710807428620317),(684,33853944681719847509622818),(700,1044962122311188519),(710,13282160193960348811304),(711,891425031574052344718489354278),(716,1121530463137374361),(720,136905573867689),(721,1080992019110232232),(722,74962293209726508034818248),(723,1117024664621220008),(725,1094501167718375624),(734,5829855740962542395422),(740,1062978719843696715),(743,13355951674954057474093),(744,269902968788159846498022473777),(745,1639371844329504812),(748,616566986015657720641381187614),(753,8892294512816187121750),(754,1099010266178748588),(758,166037463367694),(778,73450951463257286632898748),(779,38689869460746878073782314),(780,1612345848116207671),(781,9187573052623585460403),(789,1094495120404177043),(791,1675403390463148084),(792,136905372278937),(801,1117027414004367540),(804,1693423836756484184),(810,7859141725703172726934),(818,1360143716006101009),(819,28992077918),(826,14351864145614343323654),(827,8265127720761850642528),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,9187577560622265974936),(836,1121530463741853896),(837,27504833454818269948256270),(838,3547451),(839,1058466323049431179),(840,34156102444244243623182365),(841,7416311777694326096017),(844,3186967),(846,15839207605),(848,1508763056686776390),(849,3514653),(850,3383583),(854,9039999101135031689382),(855,4722789838828884672534),(858,3318049),(859,14647165183078376472610),(860,14794739135668052885538),(861,3187043),(862,3187015),(863,3219755),(864,16712097976),(865,86446461225662594498912288),(866,14647165200672710262850),(868,3318091),(869,487304290122605574901487157182466651111458),(870,35063091961341453757923366),(871,1914089222441615402),(872,576517380843585550),(873,837755302798901281),(874,3547439),(875,118211527385238),(877,127558852329543),(878,71635164175162867347488782),(880,684627416971264024),(883,3547447),(884,62128715694112),(885,3416379),(886,111829881547431942942285874),(887,123709018054801),(888,1612345298024710199),(889,247606446115877198397983440924),(890,80273610948709),(892,73148498570861901959028936),(896,3547457),(897,544997683829129248),(898,2028448957264014187361744988487686),(899,14942313105852063088706),(900,711649014735487006),(901,15052993570294320398402),(902,1035926881885814886),(904,1089951383434608754),(905,3023183),(908,3481935),(909,3514703),(911,373896580958670639378590851086),(912,3514715),(914,1080944184179867760),(915,6752197464743073595478),(916,15705260235),(917,3449175),(919,3514711),(920,1445707163540013130),(921,2842911),(924,1058466323049701515),(926,8590426144),(929,508966138500882464),(930,1116991675178483832),(932,1053922586415644778),(935,1085497268072161425),(936,9187577560622870356153),(937,576527280340975648),(941,2271889873848535090615370251567138),(944,3383659),(945,3416427),(947,481939042305982506),(948,1288079525166710815),(952,1090000867430719627),(955,38690090848697360352673840),(956,614090803299830711702534963232),(957,202317723697249),(958,66528037552160),(959,7896026205551489114135),(960,35063092006408789468790858),(966,129758144512218),(968,5030592235062987562491243594727456),(969,3449191),(971,122408203798455938494070850),(972,23287824478),(973,1085496717980704954),(974,576512433376854048),(975,6752323570481717518472),(976,27918336094),(977,28186771550),(978,28455207006),(979,4722884453457749278807),(980,837771247530205330),(984,1026919683100868776),(1000,14429577351),(1016,1558304301049856026),(1031,1441222253462421533),(1046,819735405792378934),(1048,837749804301860922),(1050,963869287847886934),(1052,981864992377716826),(1054,1008886590141939808),(1056,70375925571666),(1058,9003105606939157643476),(1060,2454431560583041301546289728946210),(1062,70375052673041),(1064,86441664338046867269173273),(1066,1414162721943052317),(1080,8265105217604838694970),(1098,136354072633434),(1143,133605361377478),(1144,1504264404458881094),(1145,2629919),(1146,38687840084672552508801049),(1147,166579702906902),(1148,3837386676579334406158),(1149,9150621011627119288416),(1150,1612416766616289350),(1151,9150666047626010296409),(1152,3357676749022323531798),(1153,708176663915671796788658708502),(1154,238052857741344),(1155,157788508913696),(1156,3449209),(1157,3088705),(1158,4722911482203211169824),(1159,8264979067335235330075),(1160,1094503917638443206),(1161,3383599),(1162,36574286124868479958515744),(1163,576510785049116686),(1164,508960086354550806),(1165,27717009502),(1166,571996609764141094019411664918),(1167,576527280542302296),(1168,576514084926259232),(1169,4722803383716452892704),(1170,38690090808164963303604262),(1171,3481959),(1172,12281397278),(1173,25301090398),(1174,1855553423341944936),(1175,4722875446807511826464),(1176,3547423),(1177,1360143716006101034),(1178,2028404386284037923462673126735878),(1179,7584096288),(1180,28723642462),(1181,27505239328229385457360910),(1182,1080949679992578107),(1183,118210990121095),(1184,47524931426697780667544829889757257760),(1185,1360145915297792014),(1186,123155906691105),(1187,9150670554529273585864),(1188,226507985649696),(1189,1094477525801844870),(1190,1085492869220245680),(1191,837771247731761298),(1192,16375980203),(1193,596751179678757247349001887889),(1194,230900663369742),(1195,132506923630800),(1196,85771570913311),(1197,136905506832562),(1198,127004733890631),(1199,136905574195401),(1200,7416419864085382987921),(1201,7932820615056929751176),(1202,3514721),(1203,2892097),(1204,113652751997893262736949300),(1205,3579091732649050767389),(1206,132506252288160),(1207,123155906568222),(1208,123155503915032),(1209,2744623),(1210,3449143),(1211,3383643),(1212,109416051798313061766135850),(1213,28413114401664562478006298),(1214,1008910230916694074),(1215,123157785616442),(1216,123159933100122),(1217,6862904954082770862138),(1218,2028448957264014187371642338213922),(1219,15302664392),(1220,3579091737047164387360),(1221,8634058098084846125086),(1222,3481903),(1223,176474837794830),(1224,15369453724),(1225,1035951071812124711),(1226,3383607),(1227,1558295504352665631),(1228,157783609884694),(1229,16309305557),(1230,28411786127989469291397134),(1231,4722830405312002261006),(1232,15302615240),(1233,9150593984536427307062),(1234,316941969755201819257287737366),(1235,3514655),(1236,15828247737940170227744),(1237,14315123807345938333762),(1238,1876156),(1239,16309330098),(1240,194067023839246),(1241,9187559539075186098344),(1242,120410952876179),(1243,576949579474620274532484907039),(1244,136905506963634),(1245,166029477363729),(1246,3383631),(1247,2892111),(1248,132506453811409),(1249,3416411),(1250,1013424825727582238),(1251,136350046101534),(1252,1121528814004633825),(1253,136905372737720),(1254,136353804197974),(1255,16712098024),(1256,2744607),(1257,9187528005075795230806),(1258,32342603061383305806667858),(1259,16174915760),(1260,16644833409),(1261,70370891915286),(1262,576512435457507354),(1263,8929260079443331440723),(1264,1035930179346415677),(1265,1089973374874959933),(1266,13208413754460270542886),(1267,38689094431744367366684686),(1268,1080980472493310064),(1269,8265123215508995563547),(1270,16309330130),(1271,28411527819529241829228558),(1272,118211795402899),(1273,8892371089404626256054),(1274,9150670557827942449320),(1275,8486340030308973068315),(1276,4722789838828884639758),(1277,136904567079064),(1278,3481969),(1279,4169446095848346984465),(1280,129206173802669),(1281,175930450640913),(1282,1117015867521171546),(1283,1121528813870399654),(1284,3449203),(1285,13688002049638943612954),(1286,132502963167313),(1287,6494024117452704669832),(1288,136351858475181),(1289,101716705247376),(1290,7674750867052342616200),(1291,2029367051181713702926),(1292,64078972100324597892792456),(1293,2028404385075001391855655121469450),(1294,264949393987766173110248816646),(1295,1085494517279621265),(1296,1058470170803519626),(1297,3416435),(1298,1360145915297710094),(1299,4722636725238385344526),(1300,1117021362931564587),(1301,1121528814205796553),(1302,133605830647955),(1303,118211594076231),(1304,492747478663925329136632426847865212829730),(1305,1400676115538296870),(1306,129207784136843),(1307,129207784038539),(1308,132506923581610),(1309,1121530463808946401),(1310,75264229273503114548084790),(1311,13651108582383788974135),(1312,3481963),(1313,11585073225236054728730),(1314,41210997091623908777055034307668836411),(1315,48060409819999336426815512),(1316,4722848419710847377458),(1317,1085497268072218825),(1318,11584825526706189508647),(1319,16107307057),(1320,16712106089),(1321,1094495120404332698),(1322,73450766964291902170104012),(1323,1085496717980942540),(1324,125358487208136),(1325,16712007797),(1326,8412728725739240865937),(1327,1558304301049438237),(1328,64984485594157584497246239),(1329,1053965465220816927),(1330,1042418960044743255793500348454),(1331,15101173920),(1332,1085497268138287153),(1333,226511274639392),(1334,123155504037921),(1335,133605361377430),(1336,2730433392477196206094),(1337,133605831172309),(1338,16712106153),(1339,923334690366144648),(1340,120410617782426),(1341,10551947485558790660121),(1342,2028466291749516060052333485178886),(1343,576514084926324768),(1344,12322934004627232448586),(1345,1121529914053157077),(1346,247615514018863101733507317766),(1347,127007620407462),(1348,1099011915513651410),(1349,62871485144761566481203340),(1350,1121528813870252208),(1351,133605092925618),(1352,1121529913650462902),(1353,1612345298024849463),(1354,86441664356061815668711446),(1355,68916704768357243251392650),(1356,166033839439910),(1357,35063091961365645899743306),(1358,129207784661197),(1359,193521630584864),(1360,1657386792527921249),(1361,1585333595798052896),(1362,106390195037559124553629721),(1363,126455716831366),(1364,38689094625413994817773590),(1365,4722803379867155169302),(1366,123708548259985),(1367,4722789854223926706202),(1368,4722789853673566847002),(1369,126458267320520),(1370,576512433041326102),(1371,4722789869067065245721),(1372,14430126215),(1373,1121530463137857693),(1374,136905573720217),(1375,136905372393641),(1376,1080963972637270070),(1377,2028456387322249135360833805762570),(1378,13208413754460270772294),(1379,136904701657257),(1380,1630362445917470779),(1381,131951059804241),(1382,7584096344),(1383,1044962122311319752),(1384,136905574195431),(1385,100066161770511),(1386,64987437370481044064665735),(1387,1080992019110232231),(1388,1121529911972389045),(1389,1612413468148555846),(1390,1558295503815794719),(1391,576527279736995928),(1392,316941969976531219643325734929),(1393,1396163716932059167),(1394,1062978719844090060),(1395,1121528814205984976),(1396,12766200828187340161050),(1397,32040297801453765893636102),(1398,127558851551271),(1399,981863890114265121),(1400,66526762106912),(1401,8892393607397393498144),(1402,12507189738243388162054),(1403,5030634339837428250003716873781398),(1404,127558852591655),(1405,1657395039200706577),(1406,1121528813870252237),(1407,3039567),(1408,856689267492555752711668318214),(1409,238052857839648),(1410,21475762208),(1411,70375052902432),(1412,7342227529734656966670),(1413,157788509012000),(1414,14430027799),(1415,2028466291749552949036331521163270),(1416,247615514129584100224161562642),(1417,13651712138403350593618),(1418,1666466567536140370),(1419,1612345848116297815),(1420,14430027859),(1421,14429085767),(1422,15237978940932891566154),(1423,901329760518984575619112189995),(1424,15302459549),(1425,1121529908683808919),(1426,1085497268072161446),(1427,1089990971021230278),(1428,1089998118048161993),(1429,1085494518957547718),(1430,1085494518957662409),(1431,14631395466),(1432,14430126103),(1433,1121523315976626377),(1434,118210789040281),(1435,127008023060630),(1436,129758144315435),(1437,8966203116541158547657),(1438,132506990485703),(1439,132506990485680),(1440,118210788843673),(1441,7859263322892843270280),(1442,1085497817626738888),(1443,1094504467595583690),(1444,851277644942786592),(1445,133605831139541),(1446,1044962121573015718),(1447,1085496717980688557),(1448,8296332500252484392701897606357010),(1449,9003105606933116969051),(1450,127558852591715),(1451,222108463186019),(1452,1085496717980950733),(1453,14429634631),(1454,8966158069548493455564),(1455,544988887534501913),(1456,136905036882101),(1457,8892371093253520957623),(1458,1040456872946753735),(1459,8966104026352293486731),(1460,70124486732194071539032209),(1461,123159329702032),(1462,127008761258150),(1463,136129065361747252246513225269901724344326),(1464,1094504467595583706),(1465,127008022642823),(1466,118210990096519),(1467,1085496717242679497),(1468,132502963724445),(1469,170436315242518),(1470,134706349285575),(1471,133605830910133),(1472,31133308234819710382112782),(1473,1089990971021205705),(1474,8929309628392866971849),(1475,13577884602226021564470),(1476,64079857652130375701569672),(1477,127008022716551),(1478,576522881220722720),(1479,136904768364713),(1480,136904701452405),(1481,576522881220722717),(1482,1026919682631098536),(1483,136904768807138),(1484,12618090908207934595091),(1485,16711590041),(1486,127008022913159),(1487,1035953273050857672),(1488,13651712138410866925650),(1489,136905372786914),(1490,136904768413877),(1491,4722888963654916227154),(1492,136905506611381),(1493,136904701305001),(1494,136905372819625),(1495,6752269527285920612497),(1496,9187239745015581425809),(1497,132506923581658),(1498,97318256050320),(1499,8892389116999087431892),(1500,16175112400),(1501,10551929453568162258958),(1502,601707171482019217629267410998),(1503,170427993702441),(1504,8892393620597372199057),(1505,6789217058629136621704),(1506,1062974870412394684),(1507,1121529911972421813),(1508,53199119357155448965939336),(1509,616567590515533094590562795707),(1510,134156593365165),(1511,9187573047676253159636),(1512,9187573052624927908041),(1513,127007620407335),(1514,136905372598441),(1515,1121523866068074649),(1516,1008926176990273692),(1517,62476312249936261502646830537084641314),(1518,13208413748962376736809),(1519,8264983604474263158880),(1520,127006881923177),(1521,1053965467771551777),(1522,1121529913046376658),(1523,133605092409491),(1524,316941969976580766387864338463),(1525,1085495067505270953),(1526,851282596369686674),(1527,981871586695659553),(1528,125358487199944),(1529,1008910232930549856),(1530,1666430276136091730),(1531,136904701190297),(1532,100067437764751),(1533,508963939007463456),(1534,12618090910408166268950),(1535,5903674262249538740366),(1536,16711614645),(1537,16712048872),(1538,136905372598473),(1539,133606502006965),(1540,4722789854223926640666),(1541,238047958712342),(1542,1288081172622204950),(1543,12765570287405265018909),(1544,8892357563211104788625),(1545,6715331001493094449206),(1546,74960116147105199498666038),(1547,190222692999194),(1548,981884781506158646),(1549,123615100291544634567647238),(1550,1747451634491203618),(1551,549957784193497929607120731413282958934050),(1552,1441222253462593568),(1553,132504909906065),(1554,1819509228529131554),(1555,819754099772031030),(1556,1630361895557619754),(1557,8670987648019666911370),(1558,29922832695026112912244742),(1559,70427603630808318149271692),(1560,1053965468711075873),(1561,1085497266528559277),(1562,10551947455322220896270),(1563,117580801514293794990997519),(1564,1103514961828012178),(1565,5829873747664067592251),(1566,3800470670434248212502),(1567,1089970077414260850),(1568,255045873673483131460744527882),(1569,67707778714526292569571424),(1570,98416425255046),(1571,10604380175),(1572,9187293788211378331784),(1573,8966135548799832473746),(1574,1094498968963571890),(1575,1094498968963571893),(1576,411077715929231053555777610326019267510278),(1577,73450582456316567458594962),(1578,9003020034147788226716),(1579,8043748777478558138458),(1580,1040455772025569414),(1581,981868288160776225),(1582,11806492700365230940177),(1583,6789122481387425939603),(1584,111829918476942290041921591),(1585,8523413693780588937350),(1586,1878064824006098994),(1587,118207768813703),(1588,123159999938588),(1589,576512432571498534),(1590,13577380161131920097297),(1591,1396179110363324454),(1592,133050571571215),(1593,1117025764266959021),(1594,175929980878865),(1595,128107534688406),(1596,9150639022729979764795),(1597,1008885488952279121),(1598,38689795615184201298657294),(1599,8855274911783164182555),(1600,8264843959344266731547),(1601,1085481872895901865),(1602,67707520536664406315245599),(1603,1026944420635943057),(1604,436900844861259805),(1605,827016490277817630130642173966),(1606,62129655521312),(1607,837768498281513018),(1608,1035914781552861214),(1609,16242073755),(1610,810742502202261534),(1611,136355885498548),(1612,1117025764334076084),(1613,38690090862204860699967520),(1614,1040455773099180166),(1615,1094503917571063974),(1616,1094503917638443174),(1617,13423190173),(1618,38689869402176441069002778),(1619,119861130453138),(1620,129207784399021),(1621,1121528814205984944),(1623,9150566928848098377817),(1624,8892375604000980631728),(1625,576514083583688721),(1626,132506923630768),(1627,1504261105521393734),(1628,827014675118119710667733123086),(1629,136905507045564),(1630,8486321992267675230262),(1631,247615514129579596624601300998),(1632,53332622835744),(1633,132505111339181),(1634,8855419025868774957083),(1635,8892393620597372297385),(1636,716156463526002742),(1637,1288047087694594065),(1638,13208386729564038815782),(1639,123709018071185),(1640,119860794843274),(1641,129207985979596),(1642,15772459226),(1643,16175112368),(1644,9150666051479267508390),(1645,104580717184512343960862750),(1646,1062978719843827884),(1647,8966180598543021457585),(1648,128103306305670),(1649,1117025764669620397),(1650,124806650757288),(1651,931005871798895159291025457210),(1652,1099011914909573335),(1653,133605361377415),(1654,235852828254240),(1655,136903225057464),(1656,1612345298024849446),(1657,1396179110363324438),(1658,12322861942083848118286),(1659,9187577527084074205336),(1660,968361341193633816),(1661,1441222253059768349),(1662,810742502202212376),(1663,1053941280395296874),(1664,128657491230787),(1665,981870484633411611),(1666,708167594684214036332414230542),(1667,9187564043226314096808),(1668,38884340828268089574263395281212268558),(1669,136905507012792),(1670,1008926170479853643),(1671,1044962121572991159),(1672,963853886832238615),(1673,1053944579600334891),(1674,544988887534665760),(1675,8264979098123574394912),(1676,1008905284121591904),(1677,4464548966684519170080),(1678,711654509138894875),(1679,7896044219949998620695),(1680,963870386016215063),(1681,8486186851288941322263),(1682,810742502202146832),(1683,3468348214512737140750),(1684,1117019163639873575),(1685,1094502817254269129),(1686,1094495120404390089),(1687,1504258906229653535),(1688,1396163716931960863),(1689,123155906297871),(1690,1441222257086529568),(1691,1121529914053157045),(1692,11437247068317056942099),(1693,3568293472953817081045812394335205944484691997),(1694,9187311814154826997899),(1695,134705208270977),(1696,216193674982449174),(1697,960678044181284148693388820546),(1698,2040037),(1699,73148646149317537614151818),(1700,91282533493058972573630478),(1701,131953811923116),(1702,16644964481),(1703,72543223797119520225738892),(1704,1035914785915191329),(1705,118211594313875),(1706,1504258906229702670),(1707,123709018071193),(1708,123159664664662),(1709,3948040130967558660110),(1710,963857187447382031),(1711,9150675064176684843194),(1712,1044962122311319761),(1713,6604510890821396422682),(1714,1914089222441812010),(1715,8560329705972183736487),(1716,117570471193471488694116358),(1717,136905372786872),(1718,4722875442960160981024),(1719,15827716260403152658446),(1720,1026944420837302417),(1721,117653515804703),(1722,116007067541595),(1723,4722848419712927522845),(1724,73753441132027985081565330),(1725,1026944424326987921),(1726,117570471175457090184601610),(1727,38689205319406831163146266),(1728,470969739345992489083287644380229103992850),(1729,1085496718316142761),(1730,14698479797),(1731,1085494518219350199),(1732,16712097961),(1733,224307486441571),(1734,6863008500583537827867),(1735,4722803349627766784017),(1736,53499690366348360063123487),(1737,1630427866926506043),(1738,132506251894929),(1739,14942159955973921456143),(1740,132506251952273),(1741,55617266144289887205113992),(1742,16616688732437931716369072554770653190),(1743,118477903405421912725274630),(1744,1121529913650028701),(1745,8633778846318163615771),(1746,108211921663782136048042022),(1747,6510051359),(1748,503637843795665278203456558679590902759458),(1749,1085496718115168432),(1750,1121529913650503862),(1751,1855545176132223073),(1752,950361788171845811),(1753,132506923434160),(1754,6789217058629136621718),(1755,62870046285209169762017416),(1756,15101198369),(1757,12987588791864161386528),(1758,85771571437601),(1759,136905506594969),(1760,1693419987324903511),(1761,166035852705830),(1762,810742502202245148),(1763,11438062316066542846002),(1764,1080962878159519856),(1765,111829881506892948957519927),(1766,539769061058762446553242501160),(1767,594245071879327059109264850984),(1768,122407096840672632358789126),(1769,2028481148239060909712996319707142),(1770,8412566580757546819752),(1771,1080992565912535083),(1772,102265185058831),(1773,41210936187426278419217504760383143967),(1774,981871590655082529),(1775,8855148809893817745441),(1776,1080947480969617441),(1777,86871619936289),(1778,702645114417455132),(1779,981883686357368922),(1780,1080990361923018823),(1781,1085496712611577990),(1782,9150422813660022513722),(1783,1288079523354763293),(1784,871584749912845593437014835232),(1785,75264598415575460902961320),(1786,1085496717980680364),(1787,4722911480553876996184),(1788,1080950778497736734),(1789,8043618171433854951451),(1790,1396179110094872614),(1791,4746623654097211983049039899222048),(1792,8855401009271242760281),(1793,9150593969141250998304),(1794,136349106503695),(1795,1049456924167512223),(1796,14428987415),(1797,1558304301049667613),(1798,837753100084658209),(1799,131953677172766),(1800,85772107784223),(1801,133605092483219),(1802,55616380669045303061651592),(1803,1026907036972097673),(1804,968389382095683719),(1805,56825306493165181198278796),(1806,86871888371745),(1807,1035914782559707169),(1808,5829828728713110102049),(1810,62871558931738411075223692),(1811,53330273624093),(1812,203417369329699),(1813,136354139668508),(1814,1053925882802741281),(1815,73148498570861897797746822),(1816,13577884604425044820026),(1817,70375254458400),(1818,74962293182703809685225672),(1819,1085492869622653085),(1820,4722789871267900514335),(1821,7785102511540888100895),(1822,157787099979802),(1823,1008926173902356513),(1824,126458267345096),(1825,8892312527214696603738),(1826,132506923409581),(1827,8966158069548493406291),(1828,856725237389422661290255073339),(1829,3383424),(1830,70728027169676516144496746),(1831,102266997989527),(1832,8597106073040023912593),(1833,9187577560622601789650),(1834,4722789871267900514333),(1835,123155973406774),(1836,1080983763846643793),(1838,8633778858412791709755),(1839,8966135551550222188703),(1840,1013428127148531865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc4738aa50fc9 0x6ec49c884112ca 0x32b615e8cd6954b 0x6ec4548caf14fd) (w 0x396e4ec8aa51c47 0x1574112855f0065 0x118c5368e5a9cc7 0x2c841e5827d1682)) (q (w 0x2d741c6846d1cc6 0x71c52285170a32 0x38b671688be9cb7 0x27645028aa51082) (w 0x70c72687c2954b 0x2c840a0844b079a 0x233445f84ef0a72 0x24e442089c312ca))) (q (q (w 0x2122732c1bb0f42 0xe5c2b682bf06da 0x8e457884db0882 0x22bc42e85370a72) (w 0x399441b88b71152 0x24e44b28d010772 0x1e8c3c986670e02 0x3932733c1bb13b2)) (q (w 0x2c845f181c3079a 0x210427788cd0282 0xafc49a4e4d8376 0xca404680870586) (w 0x8e43688c6b1cd3 0x22c4457885d04e2 0x1b9c7338e4d1156 0x34043d086671386)))) (q (q (q (w 0x7bc08a84c9071a 0x153472f846d154a 0x27641a98a451cb6 0x29160dd8e13038e) (w 0x37c445f8e0b0ff9 0x1e8449c89c312ca 0x25ea705c9d90376 0x3434138814d06e2)) (q (w 0x25ee0dd88bf0ffa 0x382c23f846d1cb9 0xb244b54e0b93b2 0x1fec45488b30892) (w 0x1ff24b5c1bb1c16 0x5341dc880711e2 0x1c6c2368c170986 0x1e8449c8e5d1386))) (q (q (w 0x38b2705c1bb07f2 0x3974705846d08fe 0x1fec0f188a89c17 0x71c4ec896b1c16) (w 0x2d04716496b948a 0x238c5908a9f0796 0x21044b288cd117e 0x11b44ec81bb1272)) (q (w 0x382e28c851716ba 0xf2c5a08c5b1c45 0x382c45688a91642 0x25ac52281c713b2) (w 0x39944e18e4c9c17 0x45426481bb0f42 0x71c4ec8aa503de 0x397c236896b1c26))))) (q (q (q (q (w 0x2a961a98e0b0a9a 0x2bbc0ce80910155 0xf3449089631072 0x7bc08a86d707d2) (w 0x28145908b410892 0x2a9445688a91166 0x27647098a4512d6 0x206a4b5c1bb038e)) (q (w 0x270c45f87fd14be 0x6ec6ff87a11c3a 0x358c5474a0593b2 0x1ee46c88c230a36) (w 0x78c1b88d031b1e 0x1fec45488b11032 0x71c0dd89d9140a 0x72c40d4a4592d6))) (q (q (w 0x22ca552ce1d0ffa 0x2a9450288a9171a 0x25ac0e389d9148a 0x2b7440d4a058376) (w 0x2c82522c8bf1a1a 0x188a56ec27d1772 0x358e2638c4b019a 0x358c07589411205)) (q (w 0x1534724846d098e 0x248453f843f15ba 0x24e44e189a7148a 0x71c4ec83530f42) (w 0x240e0dd8a0512d6 0x11b4263811b1ac5 0x2b742a68e491283 0x378c0418b2108c6)))) (q (q (q (w 0x28144ec8353148a 0x1e644b581c7128a 0x6ec0e389d91206 0xdb442489689207) (w 0x1e24457839706de 0x10fc220870715ba 0x2484380878f09b6 0x1814333891b14fe)) (q (w 0x22dc41b88ab110e 0x6ec4568b2107b2 0x240c4548bef1b23 0x28144b581c713b2) (w 0x46c2a68d629207 0x392423684c716ba 0x270c4b28a451be2 0x6ec1a987a11272))) (q (q (w 0x6ec4cb8cda9bff 0x145c28c8dfe99b7 0x11b43cc8cda9bff 0x145c28c89d916ba) (w 0x25046f147998376 0x1e844e18a451c92 0x1e642a681bb06a6 0x25ac0e389d91bfe)) (q (w 0x1c0a3ccc903140a 0x22dc45488b317de 0x71c4b589030f32 0x26640d941c78376) (w 0x43c09b47038376 0x1b441c479981be 0xedc1c68c629207 0x2e2c2b084251696)))))) (q (q (q (q (q (w 0x2eda4a0cb710a96 0xe5a4b5c96d1c0e 0x199c3808b05127a 0x26441db896b0376) (w 0x71c1a985110a1a 0x29161b88b06940b 0x28160dd8a050ffa 0x2644286896b130d)) (q (w 0xd4c50289d91a9a 0x29143f64a05838e 0x11b426380eb1552 0x34743d089c309de) (w 0x318e5028b078376 0x2edc4c38593136d 0x35344e389910a1a 0xd4c5028c6313b2))) (q (q (w 0x175459f49b7838e 0x318e3c58968940b 0x281446088fb17b5 0xe5c1cd836d057a) (w 0x1e3c462883b1172 0x2504333891b0e02 0xedc4ec81c70c0a 0x146428a88bb0a2e)) (q (w 0x298440d4bdb8376 0x26dc28a89d917b6 0x2d2c28d49b78376 0x2f6e5b8854b084a) (w 0x2a22522c1bb1489 0x6ec5b8865d1c76 0x145452287fa99b7 0x26de4db88a9112a)))) (q (q (q (w 0x303c54f8e35100d 0x1e8449c89c312ca 0x129428d83b3083e 0x14c44ec8ab308da) (w 0xeac5ec4dff8376 0x2bdc54f88b297b3 0x1f6c37f811512ca 0x1fec1b88b5f072e)) (q (w 0xecc4ec8dff116e 0x2acc252851b083e 0x14c40e38bdb17b2 0x206257bc1bb136e) (w 0x2bdc58387fb1c4e 0x2bde4db853113b2 0x8ac2ae85631af1 0x1852583c38d1642))) (q (q (w 0x17545bb8a051692 0x352c0594b498376 0x2d7e09e819d1422 0x45401e838d12c6) (w 0x2d246f88acb03de 0x248449c843f12ca 0x6ec28c853113b2 0x71c1a98e13160e)) (q (w 0x207a6bccaf7136e 0x37c60dd88ad14c2 0x37e4530c1bb14c1 0x2d260dd89211692) (w 0x6ec4908d911cb1 0x27646f88b211692 0x2bdc6bc85190a62 0x2dd24dbc1c7136e))))) (q (q (q (q (w 0x129428d4af7824a 0x35e64c38ab3128e 0x2dc46bc896d17b1 0x24426bcc5d51322) (w 0x14fc4c383eb07ca 0x36465b88bdb0ac2 0x37c60dd8e550ff9 0x11b46f88991130d)) (q (w 0x37926f8c3531566 0x398449c8721181e 0x11b41d783ad08b6 0x71429f83e50986) (w 0x34744ee4de58376 0xf94261846d1bca 0x36446f88bd90a7e 0x6ec4db81c5038e))) (q (q (w 0x250466d881a9bcb 0xaf41b5839499b7 0x17545bb8a050c2a 0x1ddc21789e49be3) (w 0x217c164899f0472 0x6ec3d18793071a 0xee456d8d628eef 0x1f7426384c30236)) (q (w 0x206c4cb81d108da 0x37c446088fb0eee 0x1e8c37b87210f26 0x336c45e891b1272) (w 0x146445d88c51642 0x71c1a98de50a2a 0x35e23bbc1bb136e 0x2b6e4ec8d4d0a2a)))) (q (q (q (w 0x1fec22d81df0f71 0x22a428685150a7e 0x71456d8777115a 0x1dde1a981c7136e) (w 0x136c55085d10be5 0x14842248acd0b06 0x1ffc3fb88071006 0x1dcc3908c0f1016)) (q (w 0x6ec48d89390e7e 0x336e0f187fa8ba3 0x129428d840d0ba2 0x36445ec8ab308da) (w 0x71456d85a91af2 0x14c41a981c7136e 0x4fc53645d18eee 0x339412d825d05ae))) (q (q (w 0x18541c1819f070a 0x334c1db8b77140a 0x14c40e285d515ca 0x2c1a6bcc5170a32) (w 0x2c1e59080831c26 0xccc3d8803d1785 0x25146f1891104b2 0x15fc2ee865d0c3e)) (q (w 0x2dc42a589410796 0xcce1d78531038a 0x29b44a0c06d1515 0x11fc52381c107ca) (w 0x12c426384c31572 0xb241ca4d91838a 0x70c08a8de11bcb 0xfcc2e3828100ba))))))) (q (q (q (q (q (q (w 0x13b41b5819b070a 0x7146c8846d0c2a 0x7a41a985190a62 0x370c0e1419b8376) (w 0x371c08a823906b6 0x50446e8de110d2 0x11b42e684ef0ef6 0x14c40f48d910336)) (q (w 0x1c8448d87730dee 0x199c37386d51272 0xccc0e28adb071a 0x1ddc2e88d79160e) (w 0x6ec1a981c7136e 0x364616485f28337 0x37e448d85830ee6 0x387c0ec8829104a))) (q (q (w 0x71456d819b0376 0x35e41a98b070666 0x71c4db87770ba2 0x1b5c5af81368337) (w 0x2fbc08a803d071a 0x2c1c0cd8c5b15de 0xd4c3bb85d11af2 0x66e4db81c5038e)) (q (w 0x1a1a2e8c97b1151 0x14fc591861f066a 0x165c1f58c770a9a 0x194c6a286c1130e) (w 0x4541a747778c66 0x15c462a84c9063a 0xe344a789b9151e 0x18cc53a86530d82)))) (q (q (q (w 0x253c30f497b9c26 0x384c4bd854d071a 0x8724bdc6c10c66 0xd3c5ce8e51012e) (w 0x209204bc427040a 0x24043f688230d22 0x260468185228d23 0x2cc56586911032)) (q (w 0x132407581330262 0xd244a789b90ae2 0xe1c1508951012e 0x315420f8427063a) (w 0x11b424884a50a36 0x1ca453a85911ca6 0x18cc32986c10ba2 0x66c3bb897b0306))) (q (q (w 0x30ec411409786a6 0x8c6238d091032 0xd241c382050542 0xc5420f842706d6) (w 0x146c62a82e1129e 0x2acc5a5861f0922 0x29d436080970a9a 0x1ddc5ec897b0c66)) (q (w 0x2a940dd83530336 0x66c3bb835312f6 0x187c24887a88047 0x165c63b854d09be) (w 0x1b041a980231642 0x66c31986531a8a 0x25e31987508047 0x1cec1b886711605))))) (q (q (q (q (w 0x240427787ed104a 0x2a52099c1bb1a3a 0x20641b886711616 0x6f409987fb1166) (w 0x31dc29f80eb038a 0x35144c3859b07d6 0x4ce0dd86330ca6 0x2fc418e8a01070d)) (q (w 0xd4c0998bd918aa 0x11b43608d450c66 0x31ec4974133894a 0x33020c1c8c10ce2) (w 0x29b40dd81831596 0x5940d1806d149e 0xd3c10b8383063e 0x48c09081bd1522))) (q (q (w 0x206a102c4911682 0x2d22213c8a91202 0x24dc45946918ce6 0x3ac21386910e53) (w 0x206c3388e38884f 0x1a460dd88a91182 0xd245488da119c9 0x109c3488de30696)) (q (w 0x166c1f38c77040a 0x4cc28a85191642 0x8c04b84df08da 0x160453a8d450d82) (w 0x8e0cd86330ca6 0x187404bcb5d0a99 0x358a099c3ad0756 0xbc62c4097812e)))) (q (q (q (w 0x152c1e58b6d0992 0x18545bb83b68337 0x1692102c5d519a6 0x2f6c4a34427978a) (w 0x35d4466461597b2 0xaf41ca469193da 0x1e760dd879c8ea3 0x38443e681dd0fd9)) (q (w 0x52442088048f53 0x262c3d089c309de 0x251c5cf49018376 0x1134497494799aa) (w 0x1cc63988b04925f 0x21fc40989ff0f69 0x1eca4bdc87d0fea 0x2b824dbc7c10472))) (q (q (w 0x3cc4ed49ed8896 0x27b60dd89ec93ff 0x2b6e0dd8e3d0369 0x2b8616a82d7191d) (w 0x210421e846d145d 0xea2517c1bb07f2 0x11b45844b0389b6 0x2c1e0dd84c70992)) (q (w 0x238a584c84110f9 0x10f421d83f90892 0xb245fd4b498376 0x27b60eb89ec96bf) (w 0xfe44208b1b0879 0x383468b4b9d8376 0x348c4104b9f90ea 0x2ad41948bf18472)))))) (q (q (q (q (q (w 0x30ee0dd87a312ea 0x31ee46e823910d1 0x33da660c1e9126d 0x12942558bc714ea) (w 0x2ea65d48c8e978f 0x1ddc441866d1081 0x25c236887d10e6 0x318a04bc5110a1a)) (q (w 0xdcc48482350d0a 0x23d4354870306ea 0x72c336885101e6 0x25ac1c747038376) (w 0x38c455686d298c7 0x299437d87750736 0x318c43f85830592 0x19b40cd887b0472))) (q (q (w 0x318e42b88791106 0x1dc05686a514d5 0x34f43e8814910a2 0x49c10188131976) (w 0x1f540de81bf069e 0x124433881c51646 0xfac26f887f0a7e 0x194c2cd8c7707de)) (q (w 0x18cc5e886c10b42 0x143442b887318c6 0x14543fa8879130e 0x1de0dd8023012e) (w 0x14e429b84411605 0x2fc23f881303b2 0x1cfc3908521182e 0x246c49c8b9f08da)))) (q (q (q (w 0x21dc25888831082 0x6ec4bf887d10ea 0x21f42a68b52812f 0x204c6ec8d5a90a3) (w 0x2b4449b887e9237 0x18cc43a87f503c6 0x25c31988511576 0x21cc43c860512fe)) (q (w 0x34ea04bc02300ee 0xb4426d84e10e02 0x2fec3c88747059a 0x185443f8583153e) (w 0x21dc4178879081a 0x78c441866b10de 0x2f6c43d88750fea 0x146a3c8c1bb0046))) (q (q (w 0x2f645ed87911c82 0x1d0a3c8c09700ee 0xccc488887f0b02 0x2dc41e58b3b0b9a) (w 0xcce01188791642 0xaf45a08ded1311 0x281459e8d7906d6 0x145c28c85d5040a)) (q (w 0x6ec01188791642 0x17cc532877490a3 0x11243bac5830592 0x19ac11c885110fe) (w 0x8c199887b1106 0x25c3c88857071e 0x1e46011807710ea 0x36ca428c12f0345))))) (q (q (q (q (w 0xe5c15086ff1352 0x32ec34e836b070e 0x78c36086890baa 0x18cc43a8bd90fea) (w 0x21fa4c4c1bb12fe 0x166c2e68e0d0e86 0x194c34e834b0b02 0x36842d08ce50d82)) (q (w 0x21d443c89891642 0x1e446d68a910c66 0x1de0118077012e 0x398c4c3845904f9) (w 0x19b434840978a1a 0x1f02348c8ad11b2 0x1e8a3c8c1bb109a 0x1c645ce47a38376))) (q (q (w 0x263c63a49898f4a 0xb84311498f858e 0x24040688c3a9353 0x2df426440d18a9a) (w 0xcb417080eb0c3e 0x1e8c11c89750652 0x15340688aad0f22 0x3032068c96d038a)) (q (w 0x1ee23c8c1bb1332 0x3cc3ed8aad131e 0x22bc04782390f22 0x25b40e280d11032) (w 0x5240478ada81a3 0x22dc40588e71052 0x25b40e2838b01a2 0x1dc04b8691130e)))) (q (q (q (w 0xae407588f681a3 0x38141fc82c7160e 0x19b44738d290f92 0x113c47341f983f2) (w 0x113e047866d1016 0x34444a81f9138e 0x1a444c3896d038a 0x6f44084097812e)) (q (w 0x270c2368a5f098e 0x219c33687a11082 0x25c42e886d0fe6 0x6ec348898712da) (w 0x201463e88e2812f 0x31f445940d18376 0x23c06888410ff6 0x3ac6a6838b1316))) (q (q (w 0x11b40dd83cb0992 0x1444348898716ba 0x34603b80970a1a 0x188c37380eb16f5) (w 0x21042368667098e 0x118466741f98376 0x23de169892e88c3 0x1c0c3f28aad0f86)) (q (w 0x238c0e581490b06 0x232c402882311b6 0x153430281f9108e 0x239c6bb88289203) (w 0x24044c7c1bb1016 0x6ec57849019a9a 0x22c67d82f49333 0x199c4fc8ab50e02)))))))) (q (q (q (q (q (q (q (w 0x1c0c0dd81450396 0x20dc45587db01e6 0x1ee217ac8b70b06 0x160c17a8aad11ee) (w 0x206445788b30396 0xe2c48087fb116e 0x340403b80230c0a 0x1a444c380971a9a)) (q (w 0x118440842f581a2 0x27f44e18b8714be 0x21a42c187a50f42 0x21b43f9886710ca) (w 0x1a444c382f510ba 0x6ec06880971a9a 0x270c07c8d80812f 0x1abc6bf83df09b6))) (q (q (w 0x6ec68a8a7f0f42 0x275c15e8af081a3 0xac451742f58376 0x1b9c38c80eb0652) (w 0x199c3d28af1156a 0x3e45b747038376 0x30d4290853901fe 0x1bfc35289650366)) (q (w 0x23de0dd81490dee 0x180421f808f0a39 0xdac5e68cff0b2a 0x1f0c60888f7072e) (w 0x208c45f81491b1e 0xbec38188471196 0x12742558a8f05c2 0x34041c582f50a36)))) (q (q (q (w 0x11042228b0285eb 0x34468a8a7f02a2 0x20143f687fd1082 0x181425882f50ffe) (w 0xe2c4c781bb0716 0xe2c552869113b2 0x1ee2068c09700ee 0x14e4186844b1c86)) (q (w 0x1e24484896512d2 0xe6c38386fb0dfe 0xaf42c084e109b6 0x10944eb85fb15e6) (w 0x22ac443840d083e 0x2cc419542f58376 0x1c0e17086f7132a 0x1384484858d12d1))) (q (q (w 0x18bc29c89150e82 0x18043af878b087e 0x379c12585950d0a 0xdac1ba8373179a) (w 0x1c0c1cd8397057a 0x12942558a8f05f6 0x22a417a851b093a 0x22ac41b87fb116e)) (q (w 0x179c1c58aa501a2 0x25c4ec80770c0a 0x1da068c1bb0aca 0x35dc40d42f58716) (w 0xdd60dd87fd117e 0x11246fc8a5f100d 0x6ec3d089211386 0xb441b9867c8c5f))))) (q (q (q (q (w 0x35f41cd8397059a 0x14743a380850e02 0x5242248a9f0a46 0x232c402882311c6) (w 0x2a941ba862f108e 0x22a21bac9d91a02 0xdd455288b3126e 0x34604b80d105ea)) (q (w 0xe2c408808f1ab5 0x219c42e885f0fe6 0x34604b807701a2 0x21c05c84db0e09) (w 0xcb42c38537011a 0x29944b282b90652 0x1bec37f8913132a 0x6ec11c839b0dee))) (q (q (w 0x1a445ec8e3485eb 0x15345a5851b083e 0xdd228ec09701a2 0x136c6e643758716) (w 0xe5c327837309c2 0xb3416887011212 0x2a7c5fd87470e82 0x22bc45988a90b06)) (q (w 0x27641ba87fb116e 0x148e1c58aa486eb 0x2d2c28d840d06ea 0x25c068851d0a9a) (w 0x2e4c43440d180ee 0x147406887f310be 0x25e0dd809713b2 0x14442b0819b076d)))) (q (q (q (w 0x152c5ed8b711696 0x2edc2cf8ce481a3 0x2b94669837b06fe 0x14442ea8947040a) (w 0x299437d43758a1a 0xb2411c85830736 0x27a446488d90a3b 0x161e2868511130e)) (q (w 0x18be46e86650f89 0xf2413b86bf0e1d 0xadc147823707f6 0x17c415c84390876) (w 0x6ec3e0844d0102 0x1a462c18a648ccb 0x8e43488e050571 0x26f44fe862f0cca))) (q (q (w 0x1bdc37d86fd1226 0x12c42308a4f0736 0x18ba332c3d91a9a 0x1f9c4c68aad149e) (w 0x1e4461a80f30d56 0x23744128239011e 0x37bc41046bf900e 0x8e434846fd9006)) (q (w 0x1bdc37d86a50dfa 0x23c34546fd960a 0x1bf440588291a52 0x353433286bf0592) (w 0x22bc28e88b28ccb 0x8c2c38665116e 0x1dc1ba8d4d0b52 0x1eca28ec09701a2)))))) (q (q (q (q (q (w 0x30d22c3c461125e 0x161c408808f120e 0x21a44c385830592 0x21b443187f310ca) (w 0xdd46a6851d10ba 0xdd604b80d100ee 0x14763f681df0f5d 0x14fc22d89590716)) (q (w 0x714286851119a6 0xdd603b809706ea 0x14841b984db1b9d 0x1bec3a083970a6e) (w 0x1f4453b45218376 0x3ac26483d5004e 0xafc2908975065a 0xbd415e8a4f0586))) (q (q (w 0x201c46e88c10472 0x23ac467884b1122 0x299217ac9d9081a 0x22f447d86fb0472) (w 0x20a21eac937160a 0xf54462838b1bb6 0x6ec4ec8bd905ea 0x14862c18b5e85eb)) (q (w 0x161e42f886510d2 0xecc30a82f510da 0x34403b8e410a36 0x25e1ba8bd9012e) (w 0xbd640381e31181 0xdd403b8523012d 0x20640ae8ae8812f 0x134047808d0172)))) (q (q (q (w 0xae4194832d0416 0x244c4ca8977056a 0x576680839b0dee 0x1ebc26480eb0f21) (w 0x57415e82c7143e 0xf2c2c9857d045e 0xad64ec80230716 0x6ec462877d1181)) (q (w 0x238c58c884086eb 0x23aa1d9c9371166 0xecc1ba4523971a 0x14544ec818b056a) (w 0xe044d68b210796 0x2b7215ac077012e 0xe044d68b2108c6 0x145442f8cb30f66))) (q (q (w 0xecc3a988688767 0x2174436886707f2 0x1dc28a89d9056a 0x22fa15ac1bb012e) (w 0x18021d9c8a903f2 0xaf407586d718ee 0x236c11c815d0f22 0x2ca332c18b1046)) (q (w 0xf4248893f1206 0x1b5c26387db03f6 0xb1c07580f30f72 0x8e40ae8791057a) (w 0x19940fc88af1032 0x27640c580230716 0xe044d68b210a2a 0x1dc15a80970a9a))))) (q (q (q (q (w 0x22cc0fc88e282bb 0xdd4291854d07aa 0x25c28a89d902ba 0x20420aec1bb056a) (w 0x305460b83a902a2 0x131c4e1844109b6 0x11b43d08d1514fe 0x218442f88671082)) (q (w 0x12c40ae885d10da 0xf6428a89d90c0a 0x1dc1c089ad1642 0x371a0aec1bb012e) (w 0x1d2c17085471466 0x9fc0b6868106d2 0x132439283b90092 0x131c3f38491127e))) (q (q (w 0x3ac07980ff01f2 0x237441282390f22 0x18141ea884b1122 0x23c4d8427f8b52) (w 0x34a441482c9153e 0x161a15ac8eb118a 0x66c1c582b504fe 0x145c28c815d040a)) (q (w 0x26b4590851513b2 0x57604b80770702 0x22a445f8e471081 0x764723898a84ff) (w 0x764414427f84fe 0x76440842b5918a 0x146413f437590be 0x1dc1c589d90a2e)))) (q (q (q (w 0x9fe04b851502ba 0x7645f781f91045 0x276413f854d0766 0x57403b838b06ea) (w 0x25520fcc0970a2a 0x8e4164808f0d22 0x9fe45e88c11036 0x37e441282390ee9)) (q (w 0x66c13f81d91c3e 0xad41ba81f9040a 0x26b4590815d0716 0x1dc1c085170a32) (w 0x25e04b851513b2 0x27720aec1bb1311 0x63c411419b8376 0x26b42ea8426831f))) (q (q (w 0x16746638d0a83f3 0x2b9c2a689b90f62 0x37246608cfc84ff 0x36241bf837b17e6) (w 0xdec1bf841f04fe 0x2f1c62a851b0cc2 0x1ddc319807713f6 0x375462a427f812e)) (q (w 0x1dc2a68e411372 0xece5ec80970c66 0xdfc1eacce51be5 0xecc72984a518aa) (w 0x35143608a750696 0x18cc03b877704fe 0x6041b4427f812e 0x6f465d81270b76))))))) (q (q (q (q (q (q (w 0x186c29f8b23037e 0x137c1f58c770922 0x18cc03b89870ca6 0x9fc548855d01a2) (w 0x29d46724127812e 0x390462a837b06fe 0x18cc03b812717b2 0x25c13f8a9101a2)) (q (w 0x8540b681a281a3 0x31dc49f812f0262 0xaa44dc86870606 0x166c36085e50a9a) (w 0x18cc1c086530b2e 0x1d0c0d88824824f 0x311c0c186731596 0x30bc0758945149e))) (q (q (w 0x5040c9819918ee 0xd2c6a583690716 0x17742dd8ce505f6 0x16842e681271522) (w 0x145421085810d82 0x2c8431986530b36 0x14545e58381135a 0x25c06885190a2e)) (q (w 0x19b4584407780ee 0x35d409940979106 0x34643e88830cda 0x11b40ae8e5f1bb1) (w 0x116413e80970a9a 0x21f4441866d10f2 0x2d742368730812f 0x24ac67341278376)))) (q (q (q (w 0x1b4c0688625024e 0x21f4441866d07f2 0x3460dd809710fe 0x3445568e6112f5) (w 0x14442868987012e 0xe3448d409790f2 0x1fd404b887501a3 0x8c43e887300ee)) (q (w 0x2bdc6c38060812f 0x21d4441866d0376 0xf2c59a8e0c824f 0x2bdc39f80610a72) (w 0x1124441866d163a 0x21d4093887f0376 0x1454590887d07f2 0x8c43c8873012e))) (q (q (w 0xe2403b409780ee 0xdac38f4097812e 0x24a463b8dd9038a 0x25ac4b68205057a) (w 0x6ec43c8a05176e 0x52448381b4824f 0xe344098dd90396 0x261c093887f0592)) (q (w 0x21cc43c85110a1a 0x25c3fa88830cda 0x49e0dd802300ee 0x146c30a852110fd) (w 0x2f6c0f1887b1c82 0x25c093887517b2 0x8c3fa888310f2 0xccc57b8060824f))))) (q (q (q (q (w 0x49c28a8b2110ea 0x19b443c809700ee 0xe240dd80231106 0x34403b409780ee) (w 0x8c43a87f510e6 0x8c04b877710fa 0x153419a89b881a3 0x1b04329859718ee)) (q (w 0x18cc03b80d11642 0x3460118879012e 0xb244098dd913cd 0x21fc07581230ce2) (w 0xd242cd8c770da6 0x18cc4c386c10ca6 0x289a093c1bb10f2 0x171c15e8dd904d2))) (q (q (w 0x1a2420c89d7071a 0x315428d836b0cc2 0x2f645ed81e31c82 0x1fd4093887512fe) (w 0x1dc06880230c66 0x16845d44127812e 0x21e43198da11642 0x1dc01180d1024e)) (q (w 0x8e03b8389012e 0x119403bc9590a39 0x1be204bc1c50a7e 0x3460118ab31c82) (w 0x6ca093c1bb1935 0x6ec0db412f8376 0x5760dd84b88267 0x14da0c0c1bb0a75)))) (q (q (q (w 0x6ec0da41838376 0x6660dd81b88327 0x13ba0d8c1bb09e1 0x6ec27641b38376) (w 0x6de0dd8538836b 0x12f20dcc1bb0a69 0x6ec25f41bf8376 0x8560dd84ba840b)) (q (w 0x10e213ec1bb09e5 0x6ec21d427f8376 0xcce0dd84368553 0x27e219ac1bb0879) (w 0x6ec4f743b38376 0x109e0dd89e68843 0x2a5221bc1bb1339 0x6ec55a44398376))) (q (q (w 0x10f60dd8ab68877 0x199a25cc1bb123d 0x6ec3d044bb8376 0x12fe0dd8938897b) (w 0x2a6a276c1bb0f49 0x6ec5a844ef8376 0x13ce0dd8ab089e3 0x322a28dc1bb0d5d)) (q (w 0x6ec491451d8376 0x110e0dd84428a43 0xb02291c1bb181d 0x6ec5d342c18376) (w 0xa760dd829c8a6b 0x32e229bc1bb1241 0x6ec69345398376 0x161e0dd8d048a77)))))) (q (q (q (q (q (w 0x346a2d0c1bb155d 0x6ec68a45bb8376 0x186e0dd8a488c2b 0x31aa30bc1bb0c2d) (w 0x6ec5f446658376 0x1a1e0dd899e8ccf 0x35fa345c1bb1701 0x6ec60446918376)) (q (w 0x1afe0dd8c888d5f 0x1ba2369c1bb0ef9 0x6ec65246e98376 0x1bf60dd8df68df7) (w 0x2b7a381c1bb19e9 0x6ec60647058376 0x73e0dd81ce8e1f 0x2132030c1bb00c1))) (q (q (w 0x6ec6b6471f8376 0x1d060dd8aa88e63 0x12fa0ddc1bb05ed 0x166c60142f79ade) (w 0x1d4e12d8c3e8e87 0x1dd660288d5130d 0x27023bbc4fb01a1 0x13f23bac77511aa)) (q (w 0x1cbc0df477d81ee 0x34843bf88108f13 0xcc6198894e8eff 0xcd23d0cd4508b1) (w 0x180a350c3c10d42 0x351451d42df85be 0x1c323bac7750c66 0x270c0d947a58782)))) (q (q (q (w 0x1494450484d8d4e 0x35743db452587f2 0x23de03f8132910f 0x1c2a480ce090551) (w 0xd3a481c4dd09c6 0x259c0c049078642 0xae457682a89227 0x1b6e36d82a8922b)) (q (w 0xaa248dc73f036d 0xe2418d491f811e 0x6da18dc657067e 0x274415449218882) (w 0x168e63b85a29247 0x1d4a494c1470325 0x1cfc0c047538532 0x166c300492b8d4a))) (q (q (w 0x16541a28b68925f 0x18f456842418482 0x251e4df81b69273 0xa9657382a51519) (w 0xc6a489c9131405 0x131c32c83e715ae 0xe524a7c3490992 0x9bc340821906da)) (q (w 0xadc118823704d6 0x255638086d50572 0x37c34988d51641 0x78c40481eb0f8e) (w 0x25660e281e90fd2 0x25ae04980910e21 0x1cfa4bbc197026d 0x25da4bdc1b91c96))))) (q (q (q (q (w 0x70c0b28711006e 0x7ac3e3895912d6 0x7a43f481e31012 0x25660e281d9104e) (w 0xdb41b782eb1435 0x1b9c1ca832b065a 0x224c46984bb0e02 0x1240758673109e)) (q (w 0x1fa408581110e22 0xb240ec882703d2 0x1054712497791d2 0x25dc4c4c5171642) (w 0x1c44036838b1102 0x2564085811112d6 0x20243e3838d10d6 0x78c0f588270fd2))) (q (q (w 0x71446a81d903d2 0x19ac269897a92b3 0x25de047819892d7 0x6644bdc9a7097d) (w 0x265665f81b0931f 0x1f1a4cec0c5026d 0x261c40481df155a 0x256446188d50a2a)) (q (w 0x26c638084ba933f 0x230c0e288d51ae1 0x20240f287c712b2 0x25664cf87e903ba) (w 0x13ca4cfc4610a25 0x26fc15449d784e2 0x34c24dfc4490302 0x1d9a4eec6a912ea)))) (q (q (q (w 0x11d40cd49e78a82 0x27be502898693d3 0x31824fcc47504f9 0x36441449fb9416) (w 0x1cce399827c9407 0x4f24eac54313a9 0x1f14100803d0692 0x332c07587e710d2)) (q (w 0x261c0978a7b0aa2 0x24c40c94a0b91a2 0x248c47b4a1b8e3a 0x19cc68c492380fe) (w 0x19cc33888c0944f 0x8941148a26945f 0x19b44414a338456 0x299633688ec9493))) (q (q (w 0x23a2535c6731179 0x11d44594a778ce2 0x2e5253dc6711146 0x2e5253fc657063a) (w 0x29fa547c34d0696 0x19cc45f4a7f94ea 0x330c18e8a26952b 0x2aa6339885e9537)) (q (w 0x2abe0a6837113f5 0x2094662884d0aa1 0x714434834f03ee 0x21fa2a8c8071166) (w 0xd2c32d484d85da 0x230a55acd3f1563 0x19b44734ab78ce6 0x2b5e33687449577))))))))) (q (q (q (q (q (q (q (q (w 0x202a56ec66d0fd5 0x271c0f98adf8cda 0x368a576c14d02ae 0x19c443f4af18a8a) (w 0x2bc657888b09607 0x22ca584c671100d 0x19c44124b198ce2 0x2c8e33887e6963b)) (q (w 0xe3a598c6711145 0x1dac2e94b3586d2 0x8e417686cc9677 0x2d0633987ba8d9b) (w 0xb545134b518102 0x1fac07b886c96a7 0x8a456b4b5d8cda 0x21b256bc22b044a))) (q (q (w 0x19b44704b5f8cda 0x2dbe1c58a4896d3 0x23725bdc38b1605 0xe344344b7d8ce2) (w 0x21a41c48b029703 0x11862308986970f 0x33bc1c68255048d 0x2e361f583e50afa)) (q (w 0xaa2491c0f51245 0x1cb438c8b938102 0x2e7604a81c28e5b 0x3a406280070016) (w 0x1f9c09b813d063e 0x1cb410280eb01ee 0xfac4e78a7714f6 0x261c6a6853d07da)))) (q (q (q (w 0x2cc427f85150a1a 0x28bc46884610f8a 0x256c53b40c58ce2 0x814170846d14f6) (w 0x1c5c373872b0656 0x2c8c07b8b930e3a 0x13fc6a680c51aae 0x234423087c51662)) (q (w 0x1542062c671145e 0x28bc29f83f104c2 0x3a607481368aa3 0xd3c5c68007005e) (w 0x14f41f6857d04aa 0x29dc31f8a7b0aa2 0x165c4e786530cb2 0x3141dc83c116fa))) (q (q (w 0x14344c38d4d10d2 0x234459884ff0a2a 0x3161c68671145e 0xe4c3178371170d) (w 0x293c3ab87010daa 0x165c2a08b7d0ad2 0x35344e78bcf0b02 0x77c28684ff130e)) (q (w 0x19c446884610f8a 0xd3e51785151612 0x16041c6877d10d1 0x2b921c9cb7d0ce2) (w 0x153c517851109fe 0xd3c1c986530cba 0x31421f8d571646 0x15466a68b31145e))))) (q (q (q (q (w 0x238c1fc854309dd 0xe4c32986250aa2 0x2cc458c8d4d16fa 0x31421f8d571646) (w 0xd3c53b8a7b0ce2 0x21a21c9ca2f09fe 0xe2c1c68b03155e 0xe4c2cb86530c4a)) (q (w 0x2c646a6834f14ee 0x2cc428a8b0909fe 0x28bc33888d1130e 0x9840128042869f) (w 0x165c32c83f10afa 0xd3c1dc83c116fa 0x1184062843f1aae 0x234451789871a9a))) (q (q (w 0x93a012cb310ce2 0x18743ae8b7d0a82 0x1c1c1e186331512 0x11bc65f83f514ee) (w 0x6c4471846d14f6 0x270c3c98a5f0366 0x72c50586a70d52 0x2cc40128b1d198a)) (q (w 0x22444258d4d0c8a 0x23444c383d9119e 0x2c2427f8b190ce2 0xaa2012ca2f0a2a) (w 0xfd404586c508ae 0x270c38c81b11602 0x80c35386ab013a 0x131c0758131025e)))) (q (q (q (w 0x212c339846d08e2 0x2c641ec88cf1122 0xf9c32c83b914ee 0x14fc0e2850d164e) (w 0x944c380231706 0x2c746628d4d11a2 0x28bc28a867109fe 0x150c57288e28087)) (q (w 0x6cc39a8a090c1a 0x144458e8cc50086 0x2df453b85151632 0x19743128b290a9e) (w 0x8c59383e70ca6 0x28bc4c3850d09fe 0x3534012867111a2 0xcd413485c88087))) (q (q (w 0x238c5278081056e 0x1c64504860d0a86 0x1cec39b87350daa 0x148c5bd40c58f8a) (w 0x14545848b19018a 0x2ca42a78b7d14ee 0x194c32e86250772 0x13fc0118b2707ce)) (q (w 0x353401289870a1a 0x19c4468804308c2 0x6f426340c5945e 0x14fc02180c508da) (w 0x13fc01280231706 0x28bc33888d1130e 0x10e32e82de804b 0x149a062c1bd0869)))))) (q (q (q (q (q (w 0x3144bf8aa906e2 0x61426380eb0246 0x4c60c580251322 0x29ac2a182391879) (w 0x4c2101caa9152a 0x4c623a846d0716 0x312127c38b0309 0x131c01285151002)) (q (w 0x2a545bb8b2085bf 0x1b7c375836304e2 0x2aa43fe82ed19e6 0x48c16f8a3312fe) (w 0x93c263838b01d6 0x9423a846d0262 0x137c32941318ce6 0x2dba1a7cad105bf))) (q (q (w 0x276456b843515da 0x19440214363804a 0x18fc6a289cb08b2 0x2f1457340438c7a) (w 0xd3c32f8d451566 0x2ddc59482028727 0xee430283930407 0xd3c02180eb0986)) (q (w 0xe4e263812308fe 0x130c1dc86050405 0xd3c02184c701d6 0x18f40918393168a) (w 0xd3c23f84c71a8a 0x11d40988363049e 0x48e273846d004a 0x39142e3800b0811)))) (q (q (q (w 0x17544a8838b0662 0x18842a683150f62 0x18cc30e859d0b22 0x28cc55b86c1139e) (w 0x2d7427e41318eea 0x2edc1c6858116be 0x276456b843503ee 0xcd43368e048407)) (q (w 0x2d7419586e30e32 0x69c52482ff16be 0x2aec31183f905c2 0x118428a82030a9a) (w 0x2da41e0843503ee 0x273422c89871496 0x2764012850d0046 0x4c453284e715ae))) (q (q (w 0x9423684e70246 0x17540d38b6e8407 0x4c410189d90a2a 0x9423684e70246) (w 0x276427f88948247 0x194c1c68042834f 0x10d40fb89870b36 0x48c0d382039a8a)) (q (w 0x1a7432d424f804a 0x166c5c742ff9a7e 0x150c3664457804a 0x2a545d1827114d6) (w 0x9fa238cab70a92 0xfcc293c60f15fe 0x11c451c85c70a82 0xa643318b510c4a))))) (q (q (q (q (w 0xbb422b8a270542 0x2aa421f8463057a 0x25fc1c68a2b167e 0x166c17f89cf156e) (w 0x93c4c08a331342 0xe2c0128123034e 0x26044d0859b1806 0x48c0d3824f1466)) (q (w 0x1d0c4ec4123804a 0x198c3128470834f 0xaf422b8a270542 0xbfc1c68b3f1552) (w 0x26842cd89cf034e 0x25fc4ec80251466 0x11f414041a782f6 0x69c2ea8a050b8e))) (q (q (w 0x268427c817b02f2 0x149a0bdc0251466 0x18941768b510a82 0xa64331897f1472) (w 0x115c51382a10716 0xe3421f84631552 0x17544ab8a0505fe 0x26842cd89cf156e)) (q (w 0xfcc4ec80251466 0x2d4429d41a782f6 0x2cfc21f8463057a 0x26844bf82711456) (w 0xfcc519802513b2 0xe2c0d38a9502f6 0x944d0859b1806 0x27620bdca3313b2)))) (q (q (q (w 0x26820d3c65d0ca6 0x940d3824f8b36 0x27620d3ca3313b2 0x194a127ca33049e) (w 0x11f423842818cbe 0xe3459f8aa9057a 0x13d414086630c4a 0x27644e78a331342)) (q (w 0x2e3c59f428192fe 0xa045138a331342 0x69c12789d905fe 0x5ee1c5802502f6) (w 0x69e2fd8b3d1789 0x12543298b270cbe 0x27644e78a33094a 0x1252127c17b004a))) (q (q (w 0x2a6c65d42818df2 0xedc20f82810d82 0x166c2ce8591094a 0x28cc4ec8025049e) (w 0x166c52c424f82f6 0xa064ec8a33004a 0xfe42a18a5b0f01 0xbfe4ec89cf156e)) (q (w 0x15d41db83cb0929 0x152417f8a6b1272 0x175454a8281139e 0x9412785cd0bbe) (w 0x260451989d90246 0x15245d1424f82f6 0xe3401942818baa 0x164432c825b0a92))))))) (q (q (q (q (q (q (w 0x4c430282811956 0x944ec817b049e 0x2cbc0028b8c88af 0xa8422b85c7178a) (w 0x32ac12d8a270532 0x18fc32c828115ce 0x18145198ad10b22 0x5ec4ec824f0262)) (q (w 0x106452b4457804a 0x29444ea44718b82 0xe4c2778d590c4a 0x11c454a83f90a86) (w 0x153c53589810246 0x93c098860508ae 0xe4e012817b13b2 0x15a41e0834f1ab1))) (q (q (w 0x160431287650f26 0x150c17f87810b62 0x17342ea8a9507f2 0x4c422b8a6b0726) (w 0x27640bd8981049e 0x2722098c123004a 0x11620bdcc030ac2 0x4c2127cae70ac6)) (q (w 0xb62101c0250406 0x17ec59f8cc30b3e 0x150c2d885cd0cc6 0x80c56b8461004a) (w 0x6d439b8a410262 0x15e217fc12307f2 0x2d74102832d0772 0x2ca44e6838d16be)))) (q (q (q (w 0x1cac17f8b690b26 0x6d439d87350dce 0x2e1455d854907f2 0x7dc09189870a7a) (w 0x4c40128ad7086a 0xbfe10188950c0a 0x9f21c9c4b1159d 0x18343c1872106c6)) (q (w 0x295c55d83f90a86 0x144409185650a9e 0x225401281310c0a 0x115e17f86250406) (w 0x2dba1b1c20306c5 0x2f141b5836313f6 0x22541c68b5f0c4a 0x80c56b802508be))) (q (q (w 0xe4a1b1c2ff0262 0x115c5b483630bea 0x117c10186050a92 0x131a1b1c0250262) (w 0xd8c4e68393818a 0x4c40128459094e 0xd8e10182ff15ae 0x125632e8a4b130d)) (q (w 0x27345ae8cf316dd 0x18343c286e70726 0xd8c2538a570a82 0xe345af849508b2) (w 0x7dc091845716d2 0x80c2888ad7086a 0xbfc31280250262 0x211217fc13109fe))))) (q (q (q (q (w 0x13fc286889513ce 0x2b5c0988123092a 0x29941c58a4904e2 0x2704101802505fe) (w 0x80c56b8131004a 0x175466f89ee86c7 0xd8c53781c68727 0x31452483931576)) (q (w 0x940988ad70716 0x31610182ff14ca 0x80c28a84ff18f1 0xe2c1018a490262) (w 0x8141c68b5c838f 0xf042b487550e5e 0x295c0118541139a 0x2edc27f85110b02))) (q (q (w 0x3145b481c70a1a 0x7dc09182ff14ca 0x941018ad7086a 0x14f45c240c58262) (w 0x8a091c4ff130e 0x2e14227413189fe 0x261c29e88950046 0x3144e384ff0a2a)) (q (w 0x276456b8435038a 0x286c13f41c7804a 0x2b740fe8ade8407 0x27640998c3501ea) (w 0x2c5c5b442ff838a 0x295c5b885810a82 0x14342ea8123176e 0xbfc35487930a22)))) (q (q (q (w 0x71c4e684ff112a 0x944ec8ad7086a 0x2b7a091c0c5138e 0x270c0918abb14be) (w 0x145444a82ff0d4e 0x10d406289c709fe 0x273401289d915ae 0x3144e3808f038e)) (q (w 0x71e2f08a2a8247 0x23c40f8a03130e 0x191406280250a7a 0x1efc21a42ff8246) (w 0x14fc23289c500fe 0x31401285e705fe 0xbfc047896e85ff 0x30141db42ff818a))) (q (q (w 0x9451985070a06 0x35621b1c4ff0246 0x1e4407581030dae 0xe4e062896f0472) (w 0x17f2227c3c11245 0x115e09180250b36 0xce46498c391669 0x197c26484c3019e)) (q (w 0x29ac5e98d40819f 0x3144b783930206 0x15f42278a6a8727 0x2aa41a4833712e2) (w 0x2ed40678d590726 0x197422b82bd04b6 0xf945a08cef0ca6 0x273c1b1843f08c6)))))) (q (q (q (q (q (w 0x25bc55283b70b36 0x141c28585031466 0x48c062802509fe 0x25bc0e88970819f) (w 0x2b1c5d6854886c7 0x2faa1c9c59d139e 0x273c06886591706 0x2602227c3930b3a)) (q (w 0x1c6413f85250086 0x1dfc21f81330d56 0x197412d834d0c06 0xbfc5d68a750cb2) (w 0x88406c8abf0b3a 0x33c2278393018a 0xd8a021c0250246 0x48c06280250c62))) (q (q (w 0x10c0e284350086 0x25a021c025044a 0x113e06280250a2a 0x118c55a8b530c01) (w 0x48c0128b210b36 0x2a944a28a330086 0xd8e062844f06c6 0x3562227c67313d5)) (q (w 0x48a22bc475164e 0x280453f44958ca6 0x6c433183f30b8e 0x1a9c54a89c30baa) (w 0x2c84227819315b6 0x48c01284950b36 0x25bc519836305fe 0x12560678981018a)))) (q (q (q (w 0x113c7228adb1529 0xbfc0128b21076e 0x3144b78a3306c6 0x289c31e80cf1302) (w 0x10c09184950c7e 0xfcc22b84ee889f 0x11c459e847d0a82 0x18940678981196a)) (q (w 0x18fc513865d0c7a 0x12543198ab70086 0x94091844f0b36 0x35640d38b2688af) (w 0x29ac2a184ef08ea 0x18f43128a331746 0x166c55b865f0cba 0x18cc2a48025089e))) (q (q (w 0x2a541fc8123092a 0x113e067898108ae 0x14344c384591455 0x113c11485e10246) (w 0x255c4664457804a 0x28ac1db44718abe 0x144428687a108e2 0x19744af83b688e3)) (q (w 0x143428884710ac2 0x48c0bd844e88e3 0x288c589417b804a 0x1a8419a85810e2a) (w 0x11d41fc85430782 0x55c3998528892b 0x1c345b0887a89eb 0x2b4449c824e8a4b))))) (q (q (q (q (w 0x14940ab8ada849f 0x31406c8471049e 0xbfc021836308ae 0x94091844f02f6) (w 0x61458d8a708a4b 0xfe41a9815709ea 0x3642388525092a 0x1dd41b18457018a)) (q (w 0x48c17f8025089e 0x37145b087f4892b 0x125456d81490a2a 0x115c06c847102f6) (w 0xd8c02182ff018a 0x3160128123089e 0x22b4091863f1475 0x9422780cf018a))) (q (q (w 0x9422b8de6804b 0x960678043018a 0x215a021ce4b1291 0x3166a4887b0d0e) (w 0x6da067c4750409 0x203c3fe412392ce 0x2f120bdc02510ea 0x79438f42ff8baa)) (q (w 0x113e0e888f486c7 0x81222bc9fd09d9 0x319425e44718e5e 0x6642188204892b) (w 0xe2c40b443184fa 0x149644e898689eb 0x13d66b984f50309 0x12fa293c6cf09d9)))) (q (q (q (w 0x4bc4d3853b804a 0x154601481368a7b 0x2ca2bcc5950c01 0xfc22e4c07308ba) (w 0x9471945f58062 0x3a61d680e88c5f 0x10522b8c5710ca5 0xb1c54687b71506)) (q (w 0xb6a328c89d057a 0x64a32dc223044e 0x241c32c46a1811e 0x290427646a78ca6) (w 0x9427a80428d9b 0x1dfc21346cf8592 0xc2236fc81709ea 0x2ab44c346e381aa))) (q (q (w 0x19c416480428df3 0x1c5e0a4851a8e2b 0x1792396c30f0cfd 0x32c2399c2270c7e) (w 0x1cee4c3850d0b26 0x99a3a1c2510eb5 0x392c49641fd83fa 0x1d6e38d84be8eaf)) (q (w 0x2a1c1db89870141 0x360c12989570bc6 0xdec1bf88350b2a 0x175444e86630832) (w 0xf4c018813a8143 0x221c1db86df095e 0x178c543857d082e 0x97412d8957057a)))))))) (q (q (q (q (q (w 0x88c2ca8d8304a6 0x1b3c45180a1113a 0x27b43db413b825a 0x2f14127874f1132) (w 0x153c44e837f18e6 0x97601285490baa 0x2f1420a82d91409 0x20d41bd8641095f)) (q (w 0x15242ea889d04ba 0x1604486425d87e6 0x17ec45385e3857a 0x4ec12e8ae70bfe) (w 0x205c01280a10c4a 0x153c27a85c70716 0x228c2a485d5025a 0x178c2fd40a18d9e))) (q (q (w 0x229c257813b8bfe 0x227427a88350c7e 0x198c2558625004a 0x97636788a30baa) (w 0x360c12981a70af9 0x22741b2825d0b2a 0x9ec36788a30baa 0xdec12e41a7825a)) (q (w 0x28212ec12d106a 0x2862a78549034e 0x14920d3c5371131 0x228c27a81a708be) (w 0x9720d3c43f0d9e 0x36cc4ab827b04be 0x1b3c451812d1472 0x10a050c1a70142)))) (q (q (q (w 0x117e27a825d857a 0xfe442086070b61 0x20d43ab8d85112e 0x274c2bc8593114e) (w 0x17342f083bf113e 0x117c30085ff0b02 0x229436788a310b6 0x290449388a1034e)) (q (w 0x28601280a109da 0x31d20d3c3f90a4d 0x11643db88990246 0x13d409d843f082a) (w 0x10543004123913a 0x31d41cd87b7057a 0x229a22fc89d09ea 0x32ec31286390246))) (q (q (w 0x228c1bf85e1179a 0x4b401280a10d9e 0x14964d8845e895f 0x48c2ef83b70b3e) (w 0x18cc31c8835114e 0x228c44e86250c76 0x12bc01280a10d9e 0x13dc06984968247)) (q (w 0xfdc6a144f7894a 0x1c3c2da81831afa 0x1bfc352876112ca 0x20cc44d845f0dee) (w 0x1b7a1fbc4f5110a 0x22746858a8f0ca2 0x9405086cf1146 0x117e257812d0716))))) (q (q (q (w 0x23c22f83f7114d 0x12424b84ff1132 0xda413482850016 0xedc1ec859309ee) (w 0x18842a0854d094a 0x9444e885b0c3e 0x1094257838b102e 0x175445085cd0142)) (q (w 0x228c09681230cc6 0xeb429242858d9e 0xfde36788a3004a 0x66c27080f90751) (w 0x5243488e330876 0x127444b88990ff2 0xedc4d089871642 0xea644e84f51136))) (q (q (w 0x216c1d4859f07ed 0xe2c40b80250c0a 0x228c0918663084a 0xbec41a82e10d9e) (w 0x12bc050812d050a 0x229c2ce89ce8247 0xa1417d88350246 0x4b405086cf1146)) (w 0x9439e40a1895e 0x13d4050836b0247 0x143 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,24846642993039092099235815724867576661325478240270),(16,130868802688602808906743815),(17,16309240023),(18,129),(21,1040455773099180175),(25,1044962122311057576),(26,134156257697949),(28,7416311777694326096007),(33,8590327840),(34,557128634464950065476003823750),(35,435805674616520401644369838214),(43,1058472916629209118),(48,74961887142613322904313953),(49,5756041752418271895585),(53,47193029724323313617888399344361668618),(59,86871888756769),(65,125904685375521),(68,1026919682966642856),(75,1085491215858892833),(76,1504264404458881038),(80,14362787926),(81,911198831170329092483483123760),(96,916177787583101432530488442964),(98,747786514375157185347024453646),(103,12618090910408099020822),(104,126458468688072),(108,1121528809910419486),(109,134156593750204),(112,64383048328715367900954771),(115,465519862336850895076083253388),(116,497706303358266278073943081096),(145,491552),(147,4722911482202741735456),(148,963870386017198219),(151,1288047087694594070),(152,16309297367),(153,1288047087694561294),(157,72846488431803298042773536),(161,123615100178952994481725446),(165,13651113095330943262770),(174,1540279456911474758),(176,1825580289944514897476308764278790),(185,8855279415932480438384),(187,118211594559689),(189,11806925115755695177760),(192,12987084341976047943712),(193,1585337444088872992),(194,14362820694),(198,8634085103187788521498),(199,1053962170175938590),(200,18777373921608059924081185396179214370),(201,1288047087694594062),(204,1288046537603203086),(205,70374851756058),(211,576520133112717354),(213,104580717310647218387501087),(215,1085492869623087264),(216,190221619118106),(217,190221619183642),(218,190221619183690),(219,1585337444088807456),(220,1585337444088873040),(221,9150620989088540393569),(223,1540279456911376406),(227,1121528812326690989),(231,188030850195478),(240,1085482420772519966),(252,9150670557278186832060),(254,1085492869622636697),(257,2951812335760220307470),(258,1540278906820018198),(259,80273610948643),(264,1026919682631073959),(265,94018043199622),(266,1540279456911474710),(267,124804368777350),(268,14905419600110310195234),(269,92918531571846),(270,95117554827398),(271,99515601338502),(278,194621209362531),(287,9150666047630171045977),(288,72846303851798961763590289),(291,100066833784966),(292,15436406921),(295,1121528814205984993),(302,11879317536),(307,1085492869622661277),(315,10994736881380184383498),(318,1558295504352788506),(319,183623811153934),(320,1121529364297392359),(321,128655344107691),(326,1085494518957547689),(331,128452353101016640017219596),(334,6509953049),(335,1067478468093370536),(338,1121528813870252205),(339,1121528813870096557),(340,183623811121166),(346,1117015863494377505),(352,4722884455657577693222),(354,9150548933144977547322),(359,1441222252254461969),(366,16107577488),(367,1121530463070642386),(371,8892393620048958431377),(376,11289668611578937106450),(377,9150593984536695742522),(378,1080987066341130273),(379,4722776328030002585614),(383,8892389114798788903100),(386,837769598330101906),(387,1089973376620331187),(388,1089971177462849682),(389,1089973376486105234),(397,9187428909396083916950),(408,102266997989522),(409,183623811153990),(410,183623408467982),(413,1094498968695120058),(417,16711606453),(419,1121523314298642585),(423,1121530463808839890),(432,109416420733220924303040540),(433,8590139409),(435,9187577560622870315189),(442,1008906382692761633),(443,247606446115881701997610811420),(457,136905372786857),(473,576478346570022926),(478,1639371844329496620),(479,13208386729564038815799),(484,12027736550504451858438),(487,1117015867252736089),(490,9187573048773214306472),(497,8892141388778314014750),(511,12175328519691929477130),(517,1053962723422060682),(522,1085492868750647441),(525,129207784546474),(526,62871706699349633019265160),(528,1771058585456223633422),(531,4722582673246025596942),(532,13651113095330339184727),(536,7018560560291902968519430714376214),(537,8966176092743229816966),(538,132506453811360),(539,2029367045683685801998),(540,10551803340134145040406),(541,70372435574806),(542,576508584750628889),(545,13245338767805148405830),(551,4722636729085937795097),(555,3022976),(556,1085492869623087313),(557,1026944424327389329),(560,125359426363537),(568,1932092074401251350),(574,129206173704365),(575,118211594150041),(576,12470512453668838203410),(586,576524531696025650),(588,133055269986450),(592,112443752355270242096021554),(604,70376865300568),(605,3539072),(606,3408000),(607,3506304),(623,128108541436114),(628,1121528812594897041),(630,3473536),(631,4280162592939940921418),(632,1012735900393173226457181380626),(633,576493191252230170),(634,14362001441),(637,125359426855112),(638,468430990793433110),(642,125359024046237),(649,125359426699421),(653,576478346570055702),(654,100954161410866409458188302),(655,1504258906900848657),(656,576514084523606048),(657,1558295504352665629),(660,10551947470165694996494),(661,4722884455657577832503),(662,3209981194294905790478),(663,85772108693537),(666,576524531696156754),(667,70375254392864),(668,100953939833753197487767566),(669,428),(670,17594266632214),(674,1414189110893436978),(675,194621209395299),(676,16242262243),(678,15705358563),(679,16242229475),(680,5903647235703502340231),(684,33853944681719847509622818),(696,1121530463137849543),(700,1085494517749383337),(707,86446239585456102966550542),(710,13282160193960348811304),(711,891425031574052344718489354278),(716,1121530463137374361),(720,576493741612089370),(721,8855486620552029077654),(722,74962293209726508034818248),(723,1117024664621220008),(725,1094501167718375624),(733,544988887132012576),(734,5829855740962542395422),(740,72845344589573134576918664),(743,13355951674954057474093),(744,8634085152669838344251),(745,1639371844329504812),(748,616566986015657720641381187614),(754,1099010266178748588),(758,166037463367694),(762,8560226109434778157191),(778,66526963695648),(779,4722884455657577725994),(780,1612345848116207671),(781,576519580202524722),(789,1094495120404177043),(791,6510280736),(792,136905372278937),(801,1117027414004367540),(804,1693423836756484184),(810,7859141725703172726934),(813,16107610289),(818,70371965747238),(819,38689205305893832049819679),(826,14351864145614343323654),(827,8265127720761850642528),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,576517380843634702),(836,1121530463741853896),(837,3800421136335905357838),(838,3547451),(839,1058466323049431179),(841,7416311777694326096017),(844,3186967),(846,15839207605),(848,157232310509594),(849,3514653),(850,3383583),(851,1121523862779265176),(854,9039999101135031689382),(855,576493741612023834),(858,3318049),(859,14647165183078376472610),(860,14794739135668052885538),(861,3187043),(862,3187015),(863,53330273763357),(864,16712097976),(865,86446461225662594498912288),(866,14647165200672710262850),(868,3318091),(869,487304290122605574901487157182466651111458),(870,2973824),(872,576517380843585550),(873,8121098272),(874,3547439),(875,118211527385238),(877,12323470003356264169486),(878,71635164175162867347488782),(880,684627416971264024),(881,1089987120515678387),(883,3547447),(884,7583793184),(885,3416379),(886,111829881547431942942285874),(887,123709018054801),(888,1612345298024710199),(889,247606446115877198397983440924),(890,80273610948709),(892,125359426314385),(893,4722884429816101527578),(894,576527280341049432),(896,3547457),(897,1504255606821888014),(898,70376865202264),(899,14942313105852063088706),(900,711649014735487006),(901,15052993570294320398402),(902,1035926881885814886),(903,157232310509590),(904,1089951383434608754),(905,3023183),(906,925728),(907,4722776328030002585622),(908,3481935),(909,3514703),(911,8590196753),(912,3514715),(914,1080944184179867760),(915,6752197464743073595478),(916,1080983763846643744),(917,3449175),(918,2312442301262406305528384630046738),(919,3514711),(920,576522881220673568),(921,1121528264315601077),(924,1058466323049701515),(925,1085494519091962032),(926,8590426144),(928,4722776342873476685846),(929,2271889873848535090615370587144226),(930,1116991675178483832),(932,1053922586415644778),(935,1085497268072161425),(936,175933739761724),(937,8929057396574412693618),(941,2744448),(945,3416427),(947,481939042305982506),(948,1288079525166710815),(952,1090000867430719627),(954,136905372737650),(955,1035953273722036424),(956,614090803299830711702534963232),(957,202317723697249),(959,963870386419859479),(964,1932092624492609558),(966,129758144512218),(968,247718872374042646),(969,3449191),(971,122408203798455938494070850),(972,7932820613957418115208),(973,1085496717980704954),(974,70372771102752),(975,6752323570481717518472),(977,3440768),(978,8486313016408595423303),(979,4722884453457749278807),(980,86871888822305),(984,1026919683100868776),(1000,14429577351),(1016,1558304301049856026),(1031,1441222253462421533),(1046,819735405792378934),(1048,837749804301860922),(1050,963869287847886934),(1052,981864992377716826),(1054,1008886590141939808),(1056,70375925571666),(1058,9003105606939157643476),(1060,2454431560583041301546289728946210),(1062,8855274888140710928435),(1064,465521373494125413362618785932),(1066,1414162721943052317),(1080,8265105217604838694970),(1143,133605361377478),(1144,1504264404458881094),(1145,2629919),(1147,1288047087694561297),(1148,3837386676579334406158),(1149,9150621011627119288416),(1150,1612416766616289350),(1151,9150666047626010296409),(1152,1504320478410629134),(1153,123314123386405014953541657),(1154,238052857741344),(1156,3449209),(1157,3088705),(1159,8264979067335235330075),(1160,1094503917638443206),(1161,4722803380417380745233),(1162,100956448816204169169207310),(1163,576510785049116686),(1164,508960086354550806),(1165,1855553421731037216),(1166,571996609764141094019411664918),(1167,183623811121183),(1168,1585337444088782880),(1170,38690090808164963303604262),(1171,3481959),(1172,10551803340134145040398),(1173,10589007612393806233632),(1175,1121528812326690992),(1176,3547423),(1177,1360143716006101034),(1178,2028404386284037923462673126735878),(1179,7584096288),(1180,136905372786901),(1181,27505239328229385457360910),(1182,1080949679992578107),(1183,118210990121095),(1184,515043206305909274460646654091),(1185,1360145915297792014),(1186,123155906691105),(1187,1508776250423509024),(1189,1094477525801844870),(1190,1085492869220245680),(1191,75264487744112170787610774),(1192,16375980203),(1193,596751179678757247349001887889),(1194,71947061667895796344796043814839140366),(1195,132506923630800),(1196,16241279009),(1197,136905506832562),(1198,127004733890631),(1199,136905574195401),(1200,7416419864085382987921),(1201,7932820615056929751176),(1202,3514721),(1203,2892097),(1204,113652751997893262736949300),(1205,66526963753040),(1206,132506252288160),(1209,2744623),(1210,3449143),(1211,157232243359766),(1212,109416051798313061766135850),(1213,2351232),(1214,1008910230916694074),(1217,6862904954082770862138),(1218,2028448957264014187371642338213922),(1219,15302664392),(1220,596756013610936579215261286540),(1221,8634058098084846125086),(1222,3481903),(1223,576477796478664718),(1225,1035951071812124711),(1226,7017961338377607546280721728618502),(1227,1558295504352665631),(1228,8120565792),(1229,16309305557),(1230,6641548527698237898888),(1231,1026944420770193553),(1232,15302615240),(1233,9150593984536427307062),(1234,316941969755201819257287737366),(1235,3514655),(1236,133605831098419),(1237,14315123807345938333762),(1238,1876156),(1239,16309330098),(1241,9187559539075186098344),(1242,120410952876179),(1243,1035927979517337616),(1244,136905506963634),(1245,166029477363729),(1246,3383631),(1247,38689795628726339013705742),(1249,3416411),(1255,16712098024),(1256,2744607),(1259,576519580135342106),(1261,70370891915286),(1262,1292580925502439455),(1263,8929260079443331440723),(1264,1035930179346415677),(1265,1089973374874959933),(1266,13208413754460270542886),(1268,576523980329639962),(1270,576514083583680529),(1272,118211795402899),(1273,8892371089404626256054),(1274,9150670557827942449320),(1275,8486340030308973068315),(1276,12765664862997775466522),(1279,576490991020924953),(1280,129206173802669),(1281,1085462078800461854),(1282,132506923376816),(1283,1121528813870399654),(1284,3449203),(1286,132502963167313),(1287,6494024117452704669832),(1288,136351858475181),(1289,101716705247376),(1290,7674750867052342616200),(1291,2029367051181713702926),(1292,64078972100324597892792456),(1294,264949393987766173110248816646),(1295,1085494517279621265),(1296,1058470170803519626),(1297,3416435),(1298,1360145915297710094),(1300,1117021362931564587),(1301,1121528814205796553),(1302,133605830647955),(1304,492747478663925329136632426847865212829730),(1306,129207784136843),(1307,129207784038539),(1308,132506923581610),(1310,75264229273503114548084790),(1311,13651108582383788974135),(1312,3481963),(1313,11585073225236054728730),(1314,70372703862813),(1315,48060409819999336426815512),(1317,1085497268072218825),(1318,11584825526706189508647),(1319,16107307057),(1321,1094495120404332698),(1322,73450766964291902170104012),(1326,8412728725739240865937),(1328,7932676462479149367327),(1329,1053965465220816927),(1331,15101173920),(1332,1085497268138287153),(1334,123155504037921),(1335,133605361377430),(1337,133605831172309),(1340,120410617782426),(1342,2028466291749516060052333485178886),(1344,12322934004627232448586),(1346,247615514018863101733507317766),(1347,127007620407462),(1349,62871485144761566481203340),(1350,1121528813870252208),(1352,1121529913650462902),(1353,1612345298024849463),(1355,68916704768357243251392650),(1356,166033839439910),(1358,129207784661197),(1359,193521630584864),(1360,1657386792527921249),(1361,1585333595798052896),(1362,123155906789409),(1363,126455716831366),(1365,4722803379867155169302),(1366,123708548259985),(1368,1121530463204581529),(1369,126458267320520),(1372,14430126215),(1374,136905573720217),(1376,1080963972637270070),(1377,2028456387322249135360833805762570),(1378,13208413754460270772294),(1379,136904701657257),(1380,1630362445917470779),(1381,131951059804241),(1382,7584096344),(1384,136905574195431),(1385,100066161770511),(1386,64987437370481044064665735),(1388,1121529911972389045),(1392,8892168412026620747834),(1393,1396163716932059167),(1396,12766200828187340161050),(1397,32040297801453765893636102),(1399,981863890114265121),(1400,6369256037377223101650926905475099),(1401,8892393607397393498144),(1402,12507189738243388162054),(1403,118210990366855),(1404,127558852591655),(1405,1657395039200706577),(1406,1121528813870252237),(1408,856689267492555752711668318214),(1410,21475762208),(1411,968356389364252686),(1413,157788509012000),(1414,14430027799),(1415,2028466291749552949036331521163270),(1416,247615514129584100224161562642),(1418,1666466567536140370),(1423,901329760518984575619112189995),(1424,15302459549),(1426,1085497268072161446),(1427,1089990971021230278),(1428,1089998118048161993),(1429,1085494518957547718),(1430,1085494518957662409),(1431,14631395466),(1433,1121523315976626377),(1435,127008023060630),(1436,129758144315435),(1437,1747458235386396716),(1438,132506990485703),(1439,132506990485680),(1441,7859263322892843270280),(1443,1094504467595583690),(1444,100954161428872561898864654),(1445,133605831139541),(1446,1044962121573015718),(1447,1085496717980688557),(1450,127558852591715),(1451,222108463186019),(1452,1085496717980950733),(1453,14429634631),(1457,8892371093253520957623),(1458,1040456872946753735),(1459,8966104026352293486731),(1461,123159329702032),(1462,127008761258150),(1464,1094504467595583706),(1465,127008022642823),(1466,118210990096519),(1467,1085496717242679497),(1468,132502963724445),(1471,133605830910133),(1472,131952066560054),(1473,1089990971021205705),(1474,8929309628392866971849),(1476,64079857652130375701569672),(1477,127008022716551),(1480,136904701452405),(1482,1026919682631098536),(1483,136904768807138),(1484,12618090908207934595091),(1485,16711590041),(1486,48362899542837422277607558),(1488,13651712138410866925650),(1489,136905372786914),(1490,136904768413877),(1493,136904701305001),(1494,136905372819625),(1495,6752269527285920612497),(1496,9187239745015581425809),(1497,132506923581658),(1498,97318256050320),(1499,8892389116999087431892),(1500,16175112400),(1501,10551929453568162258958),(1502,601707171482019217629267410998),(1503,170427993702441),(1504,8892393620597372199057),(1505,6789217058629136621704),(1506,1062974870412394684),(1508,53199119357155448965939336),(1510,134156593365165),(1511,9187573047676253159636),(1514,136905372598441),(1515,1121523866068074649),(1516,123159933690012),(1518,13208413748962376736809),(1519,8264983604474263158880),(1520,127006881923177),(1521,1053965467771551777),(1522,1121529913046376658),(1523,133605092409491),(1526,851282596369686674),(1527,981871586695659553),(1528,8486213926214093299735),(1530,1666430276136091730),(1531,136904701190297),(1532,100067437764751),(1534,12618090910408166268950),(1535,5903674262249538740366),(1536,16711614645),(1539,133606502006965),(1541,238047958712342),(1544,8892357563211104788625),(1545,6715331001493094449206),(1547,190222692999194),(1548,981884781506158646),(1549,123615100291544634567647238),(1550,1747451634491203618),(1551,549957784193497929607120731413282958934050),(1552,1441222253462593568),(1553,132504909906065),(1554,1819509228529131554),(1555,819754099772031030),(1556,1630361895557619754),(1557,8670987648019666911370),(1558,29922832695026112912244742),(1560,1053965468711075873),(1561,1085497266528559277),(1563,117580801514293794990997519),(1567,1089970077414260850),(1568,255045873673483131460744527882),(1569,67707778714526292569571424),(1570,98416425255046),(1571,10604380175),(1572,9187293788211378331784),(1573,8966135548799832473746),(1574,1094498968963571890),(1575,1094498968963571893),(1576,411077715929231053555777610326019267510278),(1577,73450582456316567458594962),(1579,8043748777478558138458),(1580,1040455772025569414),(1581,981868288160776225),(1582,11806492700365230940177),(1583,6789122481387425939603),(1587,118207768813703),(1588,123159999938588),(1590,13577380161131920097297),(1591,1396179110363324454),(1592,133050571571215),(1593,1117025764266959021),(1594,175929980878865),(1595,128107534688406),(1597,1080990366620844071),(1599,8855274911783164182555),(1600,8264843959344266731547),(1601,1085481872895901865),(1602,67707520536664406315245599),(1603,1026944420635943057),(1606,62129655521312),(1607,837768498281513018),(1608,1035914781552861214),(1610,810742502202261534),(1611,136355885498548),(1612,1117025764334076084),(1614,1040455773099180166),(1615,1094503917571063974),(1616,1094503917638443174),(1617,13423190173),(1619,119861130453138),(1620,129207784399021),(1621,1121528814205984944),(1622,16175112241),(1623,9150566928848098377817),(1626,132506923630768),(1627,1504261105521393734),(1629,136905507045564),(1630,8486321992267675230262),(1631,247615514129579596624601300998),(1633,132505111339181),(1636,716156463526002742),(1638,13208386729564038815782),(1640,119860794843274),(1642,15772459226),(1643,16175112368),(1644,9150666051479267508390),(1645,981870487184031777),(1646,1062978719843827884),(1648,128103306305670),(1649,1117025764669620397),(1650,124806650757288),(1652,1099011914909573335),(1653,133605361377415),(1654,235852828254240),(1655,136903225057464),(1656,1612345298024849446),(1657,1396179110363324438),(1660,968361341193633816),(1662,810742502202212376),(1665,981870484633411611),(1667,9187564043226314096808),(1670,1008926170479853643),(1671,1044962121572991159),(1672,963853886832238615),(1673,1053944579600334891),(1676,1008905284121591904),(1678,711654509138894875),(1679,7896044219949998620695),(1680,963870386016215063),(1682,810742502202146832),(1684,1117019163639873575),(1685,1094502817254269129),(1686,1094495120404390089),(1687,1504258906229653535),(1688,1396163716931960863),(1689,123155906297871),(1690,1441222257086529568),(1691,1121529914053157045),(1692,11437247068317056942099),(1698,2040037),(1699,73148646149317537614151818),(1701,131953811923116),(1703,72543223797119520225738892),(1704,1035914785915191329),(1705,118211594313875),(1706,1504258906229702670),(1707,123709018071193),(1711,9150675064176684843194),(1712,1044962122311319761),(1714,1914089222441812010),(1715,8560329705972183736487),(1716,117570471193471488694116358),(1717,136905372786872),(1720,1026944420837302417),(1725,1026944424326987921),(1726,117570471175457090184601610),(1729,1085496718316142761),(1730,14698479797),(1732,16712097961),(1733,224307486441571),(1734,6863008500583537827867),(1736,1657395039200673872),(1737,1630427866926506043),(1738,132506251894929),(1739,14942159955973921456143),(1740,132506251952273),(1741,55617266144289887205113992),(1742,16616688732437931716369072554770653190),(1743,118477903405421912725274630),(1744,1121529913650028701),(1746,108211921663782136048042022),(1747,6510051359),(1748,503637843795665278203456558679590902759458),(1749,1085496718115168432),(1750,1121529913650503862),(1751,1855545176132223073),(1752,950361788171845811),(1753,132506923434160),(1754,6789217058629136621718),(1755,62870046285209169762017416),(1756,15101198369),(1757,12987588791864161386528),(1758,85771571437601),(1759,136905506594969),(1760,1693419987324903511),(1762,810742502202245148),(1764,1080962878159519856),(1765,111829881506892948957519927),(1768,122407096840672632358789126),(1769,2028481148239060909712996319707142),(1771,1080992565912535083),(1772,102265185058831),(1774,981871590655082529),(1775,8855148809893817745441),(1776,1080947480969617441),(1777,86871619936289),(1778,175930451304508),(1780,1080990361923018823),(1781,1085496712611577990),(1782,9150422813660022513722),(1786,1085496717980680364),(1788,1080950778497736734),(1789,8043618171433854951451),(1790,1396179110094872614),(1792,8855401009271242760281),(1793,9150593969141250998304),(1798,837753100084658209),(1799,131953677172766),(1801,133605092483219),(1802,55616380669045303061651592),(1803,1026907036972097673),(1804,968389382095683719),(1805,56825306493165181198278796),(1807,1035914782559707169),(1808,5829828728713110102049),(1812,203417369329699),(1813,136354139668508),(1814,1053965468308422689),(1815,73148498570861897797746822),(1817,70375254458400),(1819,1085492869622653085),(1823,1008926173902356513),(1824,126458267345096),(1826,132506923409581),(1829,3383424),(1831,102266997989527),(1835,123155973406774),(1836,1080983763846643793),(1844,767553049937662096514358755343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2a096c4750fe1 0x1e72142c4cd09a2 0xea61b882fb804a 0x1e2425f43f783be) (w 0x26aa257c3c108bf 0x15ba228c45108aa 0x203a22ac5470476 0xdfc6e444f78396)) (q (w 0xd146e4452586f6 0x49439245278682 0x9425e411f823e 0x167636685b8824b) (w 0xb6a2cfc0250085 0x202a16dc21d0436 0x55c43f45b58396 0x17844fa45e39166))) (q (q (w 0xbb427946078442 0x256436988e88c77 0x180421f81b68c83 0x1ae43c389690b02) (w 0x242439f839706da 0xafc1618e4b0e02 0x266425d87a3057a 0x22044ac884f11a6)) (q (w 0x194632080250716 0x235471b8a451011 0x941c5888112b2 0x194446186410d23) (w 0x1b443738e688c83 0x239413884bb0cca 0x8e444088d31126 0x39146d584088ca3)))) (q (q (q (w 0x37d42e080650532 0x237c32885d51472 0x21ac1c588d50a9e 0x1c0a032c025071a) (w 0x31c437b83f3137a 0x10541cd85c70f8e 0xc842a482bd0ea6 0x2b4414085fd0bf6)) (q (w 0x24e42c88d6b1746 0x235434888c300ca 0x1904476802512b2 0x145449b88c280cb) (w 0x19447486e913c6 0x2292032c38b12b2 0x209c4ac8a610cce 0x142c46188b500ca))) (q (q (w 0x9444089e30a2a 0xb2401289590f3a 0x35a46108c1c8503 0xecc15d8193003a) (w 0x392c37b82711286 0x9425d89310daa 0xd7c1b6867c8c83 0x24d421d81ad1afa)) (q (w 0x194601284bb0d1a 0x51c4048a050a09 0x1da40c982bd116a 0x23c25d8931120a) (w 0x194413895911aa 0x1902348c8e9004a 0xa0434888e5011e 0x256442788d31126))))) (q (q (q (q (w 0xa064408065104e 0x209a20bc4170839 0x7ec349441d80ca 0x119e28784668c83) (w 0x3342287c1170e4d 0x5a40d1469180be 0x2fbc28a88a88d27 0x23c19a46b99bba)) (q (w 0x1f603e84208d9b 0x378c3ee81d11035 0x33e1e080ce8843 0x52e45a814b1161) (w 0x1b3e25789df0429 0x52a36fce011181 0x171a0a5c61108ea 0x274436646118806))) (q (q (w 0x20c45d47038e1e 0x71405489448107 0x1403780468e4f 0x22fc1fc8202808f) (w 0x1d4e4bd852880df 0xaa23abcd451af5 0x3dc0df475d889a 0x1d9639587a28ec3)) (q (w 0xeda3bec4d30305 0x158414f478195ee 0x1e0e2858aa4853f 0x34d230ec6330c39) (w 0xb5c12046718ce2 0x18633580608483 0x11a167c66d059d 0x2ee42d240478442)))) (q (q (q (w 0x1e164d68bc48b4b 0x3902093c66b024d 0x155c3a14787875a 0x3a61f680e88e87) (w 0x119a3c4c3ad12a5 0x7ec4c44467875a 0x4ee336813a8f43 0x1821ccc0250731)) (q (w 0x19a437e40618c8a 0x19b633789be8cd3 0x1e22337c66f0e61 0xec423346fd88c6) (w 0x1cc608d894e88cf 0x3392061c0c30255 0x1ff23c4c37f06f6 0x8c46a47b7829a))) (q (q (w 0x20ce04087c48ff3 0x277a42dc3f910e5 0x52e24a8a230296 0x21d2440ce4f0c41) (w 0x55c3f848879c1a 0x161c6fd81928fe3 0x16e02d81888b0f 0x6260eb844b0a6d)) (q (w 0x1be40d806f1151 0x177c20a83e508d1 0x1a820ebc5fd0c02 0x1eba234c4bf134e) (w 0x64a169c82505a6 0x7ec3cc45fd9256 0x225604788248d43 0x188244bc10f01ad)))))) (q (q (q (q (q (w 0x57244cc4930606 0x126427c489f8782 0x170414f85ca8933 0x22965dc81fc853f) (w 0x229e43281031041 0x23b639f89bd0665 0x36f43fe81df0f75 0x241e2028b6691eb)) (q (w 0xd9a486c44910fd 0x7d409b43678c6e 0xd9c14f4637806e 0x134c675818486cf) (w 0x1dfc26c84ae9247 0x37c349492b902e 0x24ae49587cc8d27 0xc6a496c81f130d))) (q (q (w 0xd2426484c70ae6 0x1c4c2f9431b8236 0x13f22b9c5831aaa 0x1a2a4a4c3c10206) (w 0x4da165c0810596 0x1fd218fc13d063e 0x261a4a7c1491a3a 0x21ca4a9c5151002)) (q (w 0x261a4a7cd03129e 0x9c4357496f8b2e 0x25ee0ea87b892e3 0xf524bfcd8d10b9) (w 0x75448249819b12 0x26260128a4f0f8a 0x264641281cb100d 0xb7615180ab05b9)))) (q (q (q (w 0x26c641484d90f99 0xdc423689a90b41 0x12fc390814d0a46 0x26a61b88b0a8a47) (w 0x1fac3e486f91189 0x23640ee81df03c6 0x23140f587c8937f 0x9bc04386d09383)) (q (w 0x271e07e8d38938b 0x103e20784130b61 0x131a209c54b1459 0x78c3ee49c9890a) (w 0x7743fe49cb8f96 0x21ea4e6c9cb03d2 0x219a4e8c87d0a86 0x134c29049d3997a))) (q (q (w 0x2766138893293ab 0x1d6a4efc71b0669 0x1b1c13b49e3804a 0x1d96012876493cf) (w 0x172a27dcaad09f5 0x20922e0c5c10dba 0x7f236ec7c503aa 0x7440ea87ab0f7e)) (q (w 0x27ae17f89568f7f 0x70a4f7cd2d16d5 0x14824fac0930222 0x17ca0f3c44b03ce) (w 0xb1c482445788ae 0x234c214889a8be7 0x10a62ad85551156 0x12f244dc97b1031))))) (q (q (q (q (w 0x744414414b8296 0x764460497b8fd6 0x8524fec82513f7 0xd046cd42158e5e) (w 0x1d421282aa8683 0x207c0e5880080eb 0x1ea4505c6f90557 0x336250dcaa500ee)) (q (w 0x169a513c57704c6 0x1882132c3ef04ca 0x70a1f7cbed0cbe 0x312a516c1650122) (w 0x273a517cc590982 0x33945034a338b22 0x359c2bb4a078422 0x131c44086569477))) (q (q (w 0x16aa31ac4850c6a 0x5dc55945ab875a 0x22060f88a2c82ef 0x31b22b8c5710985) (w 0x1ec6b447138e26 0x35c203dc133025e 0x30846ce412f83fe 0x209c4ff886a948b)) (q (w 0x9414080650712 0xa024ffc7e903d2 0x38ca140c86b0712 0x12fc4b289211206) (w 0x10e161804290d7 0x244e0f484e51225 0x19d460e83730e79 0x3c40978809028a)))) (q (q (q (w 0x276c482819301da 0x1f1c49888d5011e 0x234c03288270be6 0x9425d884f1126) (w 0x1fa44ff88c312b2 0x23a46ca87c680cb 0x167a076c2c9058e 0x3b603280ed12b2)) (q (w 0x4be28d80bb04f9 0x4ba2f9c9590e29 0x4be25f872102a2 0xb403886fd187d) (w 0x172405880b3076e 0xb60fd88d5006e 0xedc61f819f00e9 0x2cc02e803d0076))) (q (q (w 0xb4388806d015e 0x37c07280e3082a 0x2c82016c1fb11aa 0x19446a802d0c82) (w 0x276c07585f311d2 0x256425d8905057a 0xdcc035402d804a 0x1c2c612869501ba)) (q (w 0x11040a186810cea 0x1b3413f83db003e 0x51405b82bf011e 0xaec2d7856e80cb) (w 0x1ac11c828080d7 0x281450f88e511be 0x19429b842b1342 0xb44048149116a))))))) (q (q (q (q (q (q (w 0x276c4828193057a 0x1c6c3c9898d011e 0x13b425d86a3134e 0x224c42784bf0f46) (w 0x230c01288d511a6 0x23a404e80ed12b2 0x251c13f402d8be6 0x246a032c4f907e6)) (q (w 0x1940a081930d4a 0x1ae012871e80cb 0x107401687c712b2 0x1d626c8760805b) (w 0x10c204eca0505fd 0xaa206ec47701f6 0x3b63378449096a 0x3ee15285911ac1))) (q (q (w 0xf7c26d83131309 0xe5c382864b0522 0x392c37b87a31212 0x67e04e8db28287) (w 0x94e12f82530af9 0x146c39e83570875 0x1c4c3ae4281804a 0xf6e0ab819885ff)) (q (w 0x1b1417484730c25 0x15643b5876d0cea 0xa4c12885e90ba6 0x19941ee804f0036) (w 0x12ec36a8ccd0576 0x12f451184ed124e 0x6e2a1859d0822 0x1c5a174c75b196d)))) (q (q (q (w 0x7140de87cd004a 0x1f2c3ed843501d6 0x6f63f084ff0a2a 0xa3c18886271091) (w 0x16c430987eb081e 0x28243298cb70ad2 0x189438c89271482 0x13bc3b387370e6a)) (q (w 0x6f4263846d036a 0x2e143f2854307f2 0x1f3c59383b907ce 0x11643f1802d0fae) (w 0x1f8427f87db130e 0x261a0dec50d0262 0x13fc0de87e11652 0xfdc3d541bd8262))) (q (q (w 0xb2428a84610f96 0x1f540de87e70fc2 0x25bc4e741bd8716 0xf7628a87a8851f) (w 0x2c021f3c0251c95 0x12fc28d80170e42 0x1f7c3e7802d05ee 0x261c1ec83dd004a)) (q (w 0x13fc3ed81490fc2 0x14543e581bd0f9a 0x23da0dec4ff0046 0x364a03fc07f1202) (w 0x327c01642f78b9a 0x14cc65f833287ef 0x12bc102840f89a2 0x12fc397871b0782))))) (q (q (q (q (w 0x1f9c2248d90883b 0x16046e087eb0b22 0x1e3c3f184318afa 0x11ce725841d0ee6) (w 0x6ca218c6730861 0xe4433241b38966 0xf0c15444778d5e 0x13340da8a85011a)) (q (w 0x6ca25ec4d10a66 0x227c25e8205016e 0x23420e41b38782 0x6cc29984b31aaa) (w 0x12fc38d872f0e42 0xfe422a8cbe8367 0x26ac35d8c37066a 0x249c0dc84450882))) (q (q (w 0x14ec276872112ca 0x10761e0846f08ea 0x1f5c3e7853b0e36 0x11563ee86730fbe) (w 0x3ac277c2390659 0xe3426387d30a37 0x378c25d86e708da 0x11543ec87dd0ce6)) (q (w 0x33e40e0894088ab 0x1f6426384c302ee 0x1f3c2b284550366 0x378c4e586730fbe) (w 0x11b40e28a6d0fba 0x8c41b789348383 0x9a423b86af09e6 0xfcc275808d00ce)))) (q (q (q (w 0x14ec38d83330552 0xee4545843f0092 0x221c33987df0fae 0x7141c687d30716) (w 0x1f746f1809102ca 0x130c4e58a6d00da 0x13ac2d0445588da 0x1c6c4aa83350722)) (q (w 0x11de176853b0976 0xfe43f2854b1441 0x14ec38d833507e6 0x1e423b802d09d7) (w 0x1b8405a81630386 0x33e426583b907a2 0xe3444387d308aa 0x1f7c3eb87cf0716))) (q (q (w 0x1f746f189cb0ce6 0x7043f1846d038a 0x4a6094888088ab 0x21c2078dd30371) (w 0x1f7c3e784eb011a 0x392c39f8475005a 0x103e33984bf0e36 0x10c423bc22f0659)) (q (w 0xe2c20783b9096e 0x12ec37381c10fc6 0x1f4c725878f0ee6 0x115409486730fb2) (w 0x29b43ee8de31396 0x103e22081b88383 0x5740da842b0371 0x1c6c3978721097a)))))) (q (q (q (q (q (w 0x19cc72584bf0e7e 0x67c42087e48863 0x255415e82c90fce 0x1f7c3eb87cf0976) (w 0x70c03c86730fc2 0x1b8405a8431148e 0x378c0e287df0f9e 0xbc23987d888ab)) (q (w 0x70c0758cf90062 0x1f3c22a80130126 0xe343e986730fbe 0x10ea22acde3038a) (w 0x3ac011802d05da 0x19cc22a88810252 0x139c6f1838d0fa6 0x504339819a8253))) (q (q (w 0x1d4405941298252 0x2c840d08b83007e 0xdac27387e10046 0x1c041c2838319fa) (w 0x168201fc6730976 0x1f6421882eb02b2 0x19cc3ef87cf007e 0x7146f1838d0fa6)) (q (w 0xe2c443812906d6 0x378c4e5838d0382 0x66a01fca6d0fba 0x4a6339843102b2) (w 0x2a2a0d0c635076d 0x2a4401641c180e6 0xbb45268c6e88ab 0xfc28587da88e7)))) (q (q (q (w 0x313401644bd9396 0x132e08880e8897f 0x13ae3f380f710d1 0x2820c0c66b0301) (w 0x3cc0de44f388ea 0x177c3c285fe8a67 0x23c29643ab8756 0x15a6311802c8a5b)) (q (w 0x17262ff8b3f0f09 0x2ba22f4c4750369 0x17fa2f9c8191a3a 0x24d41ae445988b2) (w 0x18d62a08a928c47 0xb2335cb710059 0x23c1ed467392b6 0x14ce2998d1087b7))) (q (q (w 0x9d613a83fd0b71 0xb2a257c025095d 0xfe419a42cb889a 0x1a8e5f3802c8d2b) (w 0x21fc49e89910f39 0x34dc50346c5804a 0x98c09f46e1854a 0x1da131c2650b4e)) (q (w 0x25b449645a79416 0x11a2388c1c50dfb 0x3dc25e4469804a 0x11140ad8a7c8e27) (w 0x1c5e0ea87c082b7 0x115a38fc0251bc9 0x7443d54457804a 0x7543e647358f5e))))) (q (q (q (q (w 0x285a0f2c73503ca 0x1cd6105820d0412 0x9f60aa83fb04f9 0x9fa06ec15101b9) (w 0x16f441447379622 0x1236246802c8b7b 0xb2185c6050615 0x187c01642fd85fa)) (q (w 0x1886310802c8c3f 0x190a2a5c54b0059 0x252c01646438c0a 0x152630285488e7b) (w 0xe521cdc0250735 0x18141844395804a 0x126e302849a8613 0xb20c1c0250305))) (q (q (w 0x18e401646338c66 0x1936012864c8c73 0x192a327c0250c9d 0x1214016464b804a) (w 0x1226244802c890b 0xb2249c4930059 0x942f844918922 0x17be01285ee8be3)) (q (w 0x6e20dbc025036d 0x181418341b9804a 0xc0e181802c860f 0xe5a180c3010059) (w 0x941d94397804a 0x109e01284268767 0xb23a8c6050ee1 0x18142a7475b94a6)))) (q (q (q (w 0x1d7601289a48a9f 0x10ea3b0ca730059 0x9421e443b804a 0x1d9e56c802c887b) (w 0xb23b6c605164d 0x244401647719696 0x12e601284b88f0b 0x1e8a25dc0250975)) (q (w 0x94276479d804a 0x1e8e012884089db 0xb23d5c99b0059 0x181459447c7968e) (w 0x1f3e477802c8f97 0xb23ecc6051705 0x943d347dd908a 0x1f7e0128c208f4f))) (q (q (w 0xb23f4cc530059 0x9429047eb989e 0x20260128c5c8a43 0x110a413cbbd0059) (w 0x181464b4443804a 0xb0601282c09083 0x14d2422c60518e5 0x26e40164535804a)) (q (w 0x213e675802c9093 0x14da449cce90059 0x18146714537804a 0x22d665d802c913f) (w 0x326219dc33b0059 0x312c01648c38c0a 0x168601285a091a7 0xb246acd2d0059)))))))) (q (q (q (q (q (q (q (w 0x2dfc01648df94de 0x23a6012891691cb 0x186a477cd2b0059 0x1b04016461b804a) (w 0x23de6d6802c8d83 0x185a480c02512d1 0x1ab40164617804a 0x199601286648d5b)) (q (w 0x1922333c0250ccd 0x943434649804a 0x244601289da8d0f 0x2aaa357c0250d5d) (w 0x942954917804a 0x246e01289248a57 0x1c1237dc0250df5 0x18146af4705804a))) (q (q (w 0x1d060128740924b 0x6ea4a0c6051c5d 0x18ac01641bb804a 0x113e012844e8c57) (w 0x1b42011c0230059 0x368401646d1804a 0x252e52a802c928f 0x24724acc02513d9)) (q (w 0x940cd491d804a 0x256e012898a8337 0x24824b4ce130059 0x944824921804a) (w 0x25be01289e8920b 0x25524c2c6051a8d 0x940624955804a 0x262e5e7802c818b)))) (q (q (q (w 0xb230ec61d0059 0x941b1499b939e 0x13de01284f686c7 0x203a31dc0250c75) (w 0x3284016480f804a 0x1676012859c934b 0x1df20d3c025034d 0x1814367477d804a)) (q (w 0x944c746cf804a 0x117e012845e931f 0xb224ac0250929 0x2f9401649af935e) (w 0x126630284989373 0xb22fec0250bf9 0x260401643d587aa 0x24ae012892a9303))) (q (q (w 0x2bea2b9c0250ae5 0x944eb49cb804a 0x1d4e0128752939f 0xb24ebcd890059) (w 0x241c01649239246 0x226644c802c920f 0xb24d4c0251351 0xb2291c0250a46)) (q (w 0x944e2436786ce 0x976012825c938b 0x25c2021c0250085 0x104c0164971804a) (w 0x244e01289128827 0x6321f7c3ef0059 0x940c4418d804a 0x1814012814a8313))))) (q (q (q (q (w 0x10a630284288297 0xb2435c02510d5 0x272401649db945e 0x170601285c09393) (w 0x29124f4c9ef0059 0x181437149ed804a 0x1b8e519802c8c0b 0xb20f3c02503cd)) (q (w 0x9403245ab8b56 0x4be012812e80cb 0xbfa0a1c0250285 0x944ea42ff804a) (w 0x10ce219802c93ab 0xba200dc0250035 0x4c401642e9804a 0xa3e147802c8263))) (q (q (w 0x10720d9c0250365 0x94207441d804a 0x6860d0802c804b 0xb2207cc070059) (w 0x36fc01646e18dc2 0x24f649e887e805b 0x30a218dc31b0cb1 0x150c6b249ef8a86)) (q (w 0x134c45b49ff89da 0x69c4394a0b9152 0x28be0d38866942f 0x28ce43e82c110f5) (w 0x21f443d83bf10ad 0x6462298190877f 0x217a01fc1e9007d 0x10ea229c8690cde)))) (q (q (q (w 0x291e4348a4585da 0x12e2524c2ed139d 0x662526c6210c4a 0x5344b741998116) (w 0x294e37c87b294a3 0x28623b2c76517f9 0xfb44b184c50192 0x14544c3850d07ca)) (q (w 0x7743f940c9822a 0x1f4c0f4885f0a2a 0x77c529885e898b 0x258e262886303c6) (w 0x1fcc28a81eb10bd 0x24fc4164a5392c6 0xf408a86a1145a 0x190406f882c94ab))) (q (q (w 0x197c4284a57945a 0x25ac436865319de 0x1b4055843f07d6 0x304c52b8cc90122) (w 0x28401e851510be 0x21464318b2114aa 0x27d408881970c81 0x65e4318b2110a2)) (q (w 0x145452987b306ea 0x71426289630fe6 0x131606f813686eb 0xe54428c3e70ded) (w 0x12b6256813892c7 0x2a405584151a95 0xc7618e835094a7 0x8a52ac6d50975)))))) (q (q (q (q (q (w 0xa844a64a578a02 0x23542fd4a59916a 0x2c9469448ef91de 0x20a4081807d045e) (w 0x1f241d488830716 0xb5447a89991016 0x142c2f08327057a 0xc9c0508b3f09fe)) (q (w 0x23bc11489a10bc2 0x1f62f082291342 0x1f21d4c43f12d5 0x1f62f0822914b2) (w 0x23be15082291299 0x10fc515494d979a 0x2043434a2b8a6e 0x1eec2e48a59857a))) (q (q (w 0x28ac45e81c7082a 0x25344d0865f0a06 0x71e2f0822909fe 0x71a4a6c4631781) (w 0x26842cd894d11ea 0x142c27f85e10452 0x71c12e8caa838f 0x26842cd894d11ea)) (q (w 0x142c27f85e10452 0x71c477889e838f 0xe145ec407d80fa 0x26fc40541c7913e) (w 0x25ac2e8887491df 0x23bc16a85ff087e 0x2842f08ca311ea 0x8a421a807d064e)))) (q (q (q (w 0x8a421a81c7038a 0x230a0e3c1c500fa 0x21c24dfc22706fe 0x1c1407586e719e6) (w 0x33443a881c30976 0x1a442c08435071e 0x330c4778cb50b86 0xe14150829b1402)) (q (w 0x8a419381c7113e 0x17844df81c500fa 0x22f457c82b8838f 0xedc52c808107ca) (w 0x134c2c087bb0bf6 0x1b54484864d0c96 0xaf411484bb0f3a 0x198c31c86250142))) (q (q (w 0x270419381c70bc2 0x17842e4429b8a32 0xa6e47a829b0bf7 0xa6e14d82d50bf5) (w 0xa6a2fdc511076d 0x8a43318639035e 0x6be0e381c50bc2 0x1784114850d08b1)) (q (w 0x33425689cc8537 0x18e425283ef0c42 0xa6c47a8c33082a 0xdfc1c282a106a2) (w 0x89c19381c7035e 0x7142f082290442 0x4e4254847e835f 0x273420a8115038a))))) (q (q (q (q (w 0x8a447a8aa51866 0x89c1a883850bc2 0x8a419384350442 0x227c01141c7838a) (w 0x6be03e81af038e 0x71e3fa81e310e9 0x200c09481b30839 0x78c3f787ff0fee)) (q (w 0x18d429141b399b6 0x6cc45487fd117a 0x1e4c19380230142 0xa6e27687190f3a) (w 0x1bec3cd861b15e1 0x71c14d854f05da 0xdac03e84bb0d1a 0x6bc1bf8385054e))) (q (q (w 0xe160e284348537 0x28214dc2290536 0x2f642e881b301a2 0x2a941c581c7064e) (w 0x67c65584ed0e32 0xa6c11488f505aa 0x6ce2f0807d035e 0x2c841f7c59b1299)) (q (w 0x28220ec5e10452 0x67c301814b0fb2 0x18942cd88b51956 0x11d423f80a08297) (w 0x198c312849508da 0x7a425e87b505da 0x178445a832703d6 0x107457789450716)))) (q (q (q (w 0x6bc03e81b30536 0x12543e584f288b3 0x18940a58a59117a 0x21d41768b210cc6) (w 0xe2c22c87bb1152 0xc9c0d9841d128a 0x178414d88b50452 0x8a41c2807d035e)) (q (w 0x52e59e8b2a80fb 0x6be44189d911c1 0x17220d9c6f7101d 0x178412e812306d6) (w 0xb0c365407d80fa 0xe163db88a88537 0x1166325890b072d 0x5260e5814908d1))) (q (q (w 0xf40e2869d1785 0x256c3d18a62892b 0x11d417e86208953 0x175432e84a908da) (w 0x13d428586b9092a 0x20c590803d0f32 0xbf621081c5128a 0x125616a80710165)) (q (w 0x125400782d71905 0x2c8420a803d05fa 0x7144a280830842 0x387a17ecaa50a2e) (w 0x4ac19683cb0472 0xfc425d80310dce 0xfc634e80eb0bee 0x4dc254c1191079))))))) (q (q (q (q (q (q (w 0x16a256c19d00da 0xc7c0d1811917be 0xb5c68c838301c6 0x142c2568c850f42) (w 0x714210803d092a 0xedc4a2841503b2 0x2a9428b851905fa 0x4ac2fb85f480b7)) (q (w 0x1e7c18f8bc30d3a 0x125417e82d71a32 0x4ae0e28aa5007a 0x1b409b80291079) (w 0x4ac64280b1033a 0x108401e81c500b6 0xedc4a2841503b2 0x2a9428b851905fa))) (q (q (w 0x1b42a8809a8053 0x16e05980b1033a 0xc7c5e183f106e9 0xf402d83e30f3e) (w 0x7144a28421082a 0xa41db881b05fa 0x20c55285170a32 0x16e26986688053)) (q (w 0x2912059c6e70975 0xdd2095c4f50e26 0x221c09582fd871a 0x1082095c5150842) (w 0x4ae28a812b0716 0x10ea1f8ca8b0985 0x310a24aca2d01d6 0x126c26344ad823a)))) (q (q (q (w 0x11ca28cc4ad09e7 0x1a34239c9550722 0x70c03c84bb0dce 0x12b428c80b502c6) (w 0x20ec0e282ed092a 0xbf40f488891172 0x12f4536838b110e 0x145c285812b0842)) (q (w 0x774400412b8a2a 0x273429784610fc2 0x86a095c12b0f52 0x8942fd8d570996) (w 0x371210dc50d038a 0x21fa24acd2503be 0x10ec3b982ed0be2 0x198c2e68a4f07ce))) (q (q (w 0x146407580e88a33 0x148e1c3843f0016 0x1546085899d1739 0x190c291821b000e) (w 0xe2c1a2834d06ea 0x355c4b680411712 0x71424a82250bf6 0x10647a850d0256)) (q (w 0x86e111831d0a31 0x86c02283230a31 0xc94022421b8446 0x86a022c2230642) (w 0xdd4075843f12da 0xc7c08880450226 0x8ac2fd8d5707da 0x4ac47a80410a1a))))) (q (q (q (q (w 0x4440228ab1038a 0xfac0e283ed063e 0x143411585fb1aae 0xe2c09588f50082) (w 0x89c2a8821c8083 0x86e00384ca808b 0x73c2148c4110f5 0xb9417682ef065a)) (q (w 0x10ec373872f1412 0x15f425d853b0f3a 0x3ac0898375048e 0x114005804901d2) (w 0xf941f6838b0436 0x17ec6ab83eb0192 0x89c1108229050e 0x143409581c50082))) (q (q (w 0x10603b88f509fe 0x254a022c36b1359 0x24b40958aad0396 0x326020812b155a) (w 0x2a92074c237065d 0x78c40140c98192 0x13fc3c14113917a 0x12fc06688de839f)) (q (w 0x3044056421b8fd2 0x112422588690f66 0x23b40db40ad90c6 0x217a056c375015a) (w 0x164056821d89fe 0x20b41dc83e900be 0xfcc46a884f0f9e 0x1d843ad8a79076e)))) (q (q (q (w 0x12fc18187eb091a 0x1ce4431854d0436 0x29e4427894b105a 0x86c25f8303091a) (w 0x213c413405990c6 0x162056c21b02fe 0x217a02cc0ad0f56 0x1cfc27f89571b76)) (q (w 0x20443f984390d4a 0x1ce40bc890710ae 0x213c1ba80cb105a 0x5dc26f88df01d6) (w 0x2b624680590a96 0x22c04286831205 0xccc19a81830882 0x1aac35287190e7e))) (q (q (w 0x216441588610e1e 0x1f3c07583b906ea 0x43c3e980b507e6 0x16410b811d1022) (w 0x237c056875b080a 0x1532056c21d109e 0x218c3e7805916ca 0x52c1db4059815a)) (q (w 0x152c5ac85d50a06 0x2684319895e815b 0x1d1c38083968197 0x52e2ff843f036e) (w 0x5de3a387011609 0x1e7210ec37508a5 0x7ac41e431d9412 0xe4c35340118022)))))) (q (q (q (q (q (w 0xe5c4b3877c8647 0xebc1b88952864b 0x180c2328d24868b 0x89411582bd058e) (w 0x23442b0855f0452 0x15742e143af8592 0x9c446643e98ac2 0xd14357826907d2)) (q (w 0x3254456887902ae 0x8ac1128229071a 0x36643df43e98712 0x89464a81c50556) (w 0x305a155c22b0452 0x25d44e1832d035a 0x22b4466879d024a 0x15dc1178cd510c6))) (q (q (w 0x10162ae855f07d2 0x10e64318b0d0659 0x22b446484050d29 0x32b41558998880b) (w 0x2332155cd4511b2 0x23444f2840519aa 0x13b43c987190556 0x227421c83b90f3a)) (q (w 0x351446c80b31a62 0xaae0d283e910c6 0x8141dc857b0f49 0x8942ae822b08ea) (w 0x1cac117855f0452 0xed42b1855d0fba 0x8a441a8103115a 0x218c3ce82250456)))) (q (q (q (w 0x48a155c2ab07d2 0x26b428a836b0192 0xaae15587f9034a 0x21e41a283af12c5) (w 0xaae155881f0716 0xaaa1a2c38d10c5 0x45c09e42ab89fe 0x160c48d43af806e)) (q (w 0xe1a1f4c2390782 0xe2c04144058a16 0xbb41a280828873 0xaf4155861b05f6) (w 0x15746fa88cd19ae 0x11602283530452 0xe1c28587f90fb9 0x8ac1a98045135a))) (q (q (w 0xed411485630aba 0xbec5348536808b 0x78c1b585610abe 0x21e44d683811002) (w 0x11615588bb008a 0x15742bb822f0cc9 0x11446882c90abe 0x8646e888ac8107)) (q (w 0x2004119823b0a16 0x273c332836d06de 0x20c386861b0d7e 0x157466e88cd04e2) (w 0x222c41f85610aa6 0xb8443c82ab1176 0x8ac11282c9135e 0x20e02288d10452))))) (q (q (q (q (w 0x8a411584051359 0x6460c88536844b 0x9c42a183f90b39 0x25cc65b422b915a) (w 0x8bc1dc84491532 0x8ac46485770aea 0x22ec2af855d115a 0x9c402288d10556)) (q (w 0x157466e88cd044a 0x20c43c82290ac2 0x20c15584388107 0xaac54f88ba8107) (w 0x23441f3873f0106 0x20e37c8045808a 0x21fa112ce211079 0x11c429d42298e2a))) (q (q (w 0x8ce52783988457 0x1a22155c54b18b1 0x1c5441243458c66 0x130410280a0870f) (w 0x81623680eb0772 0x8121dac2710da1 0x1c6c15442058e5e 0x126c01144058a76)) (q (w 0x114e1d885090873 0x261a1dbc045076d 0x1144d04471808a 0x132e0228a96892b) (w 0x32007c045001d 0x114004400d808a 0x137e0228bb68013 0x2c82282c0450a09)))) (q (q (q (w 0x1143d84519808a 0x116e022845a8a47 0x321a173c04505cd 0x1145ca4551808a) (w 0x15760228a5c8aa7 0x144a2afc0451295 0x11420a4513808a 0x158602287a0882b)) (q (w 0x267a230c04508c1 0x1143bb4563808a 0x10d602284348aeb 0x1cea0fec04503f9) (w 0x114044457b808a 0x84602282108113 0xf522e8c0450f01 0x1144c043d5808a))) (q (q (w 0x75e02281d68be3 0x2722fac0451ae1 0x1144f5409d808a 0x17ee0228a068bef) (w 0x13ea147c045051d 0x1140d044fb808a 0x99e02282668343 0x1b820cfc045033d)) (q (w 0x11470b4603808a 0x18e60228a528c6b 0x32a056c0450159 0x3dc1964045808a) (w 0x2fc57a84808197 0xf04257822b093e 0xecc29e804b0116 0x10ac08281be817f))))))))) (q (q (q (q (q (q (q (q (w 0x11140cd81b1197e 0x6fe29d87210e5e 0x1672215c7370551 0x21bc1d1839f04e2) (w 0x127e1c588148903 0x14ec240871b0d9a 0x1bba257c39f073a 0xdac0cf464388ca)) (q (w 0xe6c344c397057a 0xe841d18a3e8d23 0xe744f186cc8d2b 0x127e24f86b9873e) (w 0x127c2a5807d19b9 0x223c2ea84af111e 0xc7434a44af895e 0x21ba257c4af0d2b))) (q (q (w 0x1ae440a84af0716 0x1afe49384ec895f 0xe741d186cb8ade 0x12be257888d0472) (w 0xe8e1d1839d0de1 0x2222370c6b91029 0x1d5438d88f109fe 0x86c2a5888d0746)) (q (w 0xc9c1cf839d0046 0x120444784af1122 0x127c4378695093e 0x222421f8d568747) (w 0x205447883330fae 0x8ac35c871901ee 0xe841cf839d09da 0xe8c44284af1122)))) (q (q (q (w 0xe7e24489b8873b 0x1b841ce838d10b1 0x197401187dc873b 0xe86335854b0f56) (w 0xe8e04281550325 0x1252240c4150bfd 0x122615c822f164a 0x193c32686290e85)) (q (w 0x100620083b6893f 0x12be55c893f0995 0x1082248c4910425 0x121c07044cb87ba) (w 0x1976272862e81c3 0x2662335c6e71a61 0x1a5647587c503d6 0x6461ce83910321))) (q (q (w 0xa4c16482c30ab1 0xafc18786848527 0x21ac21d81230086 0x15661ce81e9053a) (w 0xeda35cc1dd101d 0x2dcc24846e1966e 0x176c3e38403098e 0x152c3b886e10836)) (q (w 0x23404386748807 0x1446be441b873a 0x2092248c39d08d2 0xd5443f84910716) (w 0xc3c60e841b0576 0xcb419489990172 0x212c4348c7b11d6 0x1e744ba8715119e))))) (q (q (q (q (w 0x124609184ed131a 0x1a12370c1f117fd 0x1bbe1ce886b0086 0x12ec2cf82b10cd5) (w 0x187a335c1030766 0x6d237cc2e10c4a 0x11d426b84cf150a 0x103620683b68e27)) (q (w 0x8241078cf11085 0x1cee35f856a8e6f 0x2b0a0c0c4d30301 0x31dc5a64751873a) (w 0xbc1e883f68eab 0x2f84382402f96e6 0xafc189874287a3 0x5f40bf872487ef))) (q (q (w 0x1d8649e812282ff 0x24a2227c93d089d 0x1b1435789a7055e 0x201c43f88250a76) (w 0x5f40a08991127a 0x1d820b5c16b02ea 0x13ec3e241759322 0x377c0e681c91182)) (q (w 0x131a0bec807104a 0x23fc093411f823e 0x113a093c8eb1182 0x2094093850118fe) (w 0x140446041278fce 0x726412817d03a6 0x18940e48673024d 0x43c06687e70c42)))) (q (q (q (w 0x33624988df023a 0x21a40668e010c5d 0x1e451d80b0824f 0x165c2a5803d03ea) (w 0x102c56583d3066a 0xfcc005800707ae 0x10fc0b5849309f2 0x49c43480cd0772)) (q (w 0x72627687190a6e 0x26ac20d82ab0a39 0x13340e4840b0882 0x14dc317871907be) (w 0x2d4005800709da 0x13e41f988cf1096 0x230443480cd1146 0x7261ce849302d6))) (q (q (w 0x1ee1ce807b08a1 0x4fc12d82a31b91 0xf405880ab1892 0x37c03d87c503f6) (w 0x133403c8c7f0a0a 0xecc29e89a7087e 0x212c29d85370c5e 0x40c412887f119e)) (q (w 0x33445188c1104a 0x21a446081270392 0x190404a407b89fe 0x70c6f082f50a0a) (w 0x18cc31080c7188a 0x5ac249800b000e 0x1ec27f88c1038a 0x5f428089fa824f)))))) (q (q (q (q (q (w 0x1ec09381c9904a 0xc94285893c80f7 0x33446088a311d6 0x13fc17a807b10d2) (w 0x8fc317407b8a16 0x19cc27f80cd9182 0x124c03d83010c56 0x49c1c681c8824f)) (q (w 0x197c1b4407b80f6 0x1cf42b488990b7e 0x124c27c807b000e 0x2c205800b02d6) (w 0x148203dc49302d6 0x1b7c093c45f085e 0x228c3f380f50766 0x201a0e6c8c103b2))) (q (q (w 0x49437588550a16 0xe3443f82e1104a 0x5f431a813483a7 0x2094081870f038a) (w 0x1c0058c45018e 0x4d40fa8138826b 0x1c0058c45018e 0x293c4048806826b)) (q (w 0x7145dd882503de 0x4d43e288330272 0xf9c29d86f7134e 0x74c4348307062a) (w 0x1c0058c45018e 0x31e451807b10fe 0xeca06ac0d51aa5 0x209444a81358206)))) (q (q (q (w 0x74e52a894282fb 0x43c26342a391c6 0x21a40e4817c8557 0x5f6451838b0712) (w 0x131c0e480eb1221 0xe2c412817d091e 0x3d40e8891082fb 0x35445180c70fce)) (q (w 0x5d2063c82502fa 0x209206ac17d0a02 0x110429b41cd839a 0x49c34182850603) (w 0x14f41d981530116 0x212c05a81d9073a 0x21fc06a88c1119e 0x2094451810302fa))) (q (q (w 0xaf45e48526824f 0x24140fd803d1c2a 0x2c003809b1312 0xeda04dc10d104a) (w 0x35c245809b0a12 0x76425d817501be 0x7340938869021a 0x5f40b580d51182)) (q (w 0x47a04dc0c7104a 0x35604d848f0016 0x20943f380f30875 0x5d206bc86905da) (w 0x35406b889701be 0x1ec0be887f02d6 0x26e04d848f018e 0x7140e1807908e5))))) (q (q (q (q (w 0x142c3b040c7873a 0x26d445140d582fa 0x2d406380d481af 0x21fc25d88cf1096) (w 0x1e744ba81250dd6 0x26c085807b02fa 0x35604d8b8102d6 0x167a04dc38d0135)) (q (w 0x13ac06b411f949e 0x35404d8a4701d6 0x1ee03d817d10fe 0x291c04dc38b10fd) (w 0x24f40f1812281ab 0x20c04a40d7900e 0x7dc0e1800b000e 0xe2c08580d71182))) (q (q (w 0x1c2a8809481af 0x11dc21941278016 0x31ec196416b90d2 0x5f6434879d12ea) (w 0x30a41dc854118b1 0x5ac4718dd71692 0x1c6c520897502fa 0x230429d84ed0f3a)) (q (w 0x7bc0e18079024e 0x22cc003838b01ae 0x35606a810b00f6 0x7bc119838b1279) (w 0x6fa093c1c503ea 0x12cc215802502b6 0x1c6c082843108de 0xa1431740258a76)))) (q (q (q (w 0xe5c490836d0d0a 0x35c2a888c1004a 0x12ec4aa82bf0586 0x70c43f8079012a) (w 0x1bdc39f81270716 0x2d4005800707ce 0x1ec45988cf1096 0x35443488a30216)) (q (w 0x18d43504025873a 0x25a206bc76101ab 0x1bac4ba80d7018e 0x254092879d0976) (w 0x49c1c581c310fe 0x2c00383e70dee 0x42c467884b016a 0x961c6802510d2))) (q (q (w 0x32fc35d823d1b49 0x20cc6aa84471356 0x104c46e80830f8a 0xfec1fa88e30ea2) (w 0x1c8449381b1182e 0x14ec276846f0e36 0x11fc4518a510336 0x22cc467884b016a)) (q (w 0x5cc43f80d30282 0x58c403807b000e 0xe741c68869004a 0x35c17a876081af) (w 0x1c012817302c6 0x35e08e8402804b 0xd8c46085630f89 0x212c45184eb0ab2))))))) (q (q (q (q (q (q (w 0x1f9c1c68869119e 0x71408f4127804a 0x49c08e81c30dc2 0x7743b0411f82c6) (w 0x943f38353100e 0x56e3ef86ee824f 0xafc2b188c11bc2 0xf9c25d86f712aa)) (q (w 0x49c08f8079012a 0x2c003838d10d2 0x1f9c467884b016a 0x32a012c39d004a) (w 0x9404d40958472 0x26e08786a2804b 0x47e1cb88f31775 0x14fa093c10d18bd))) (q (q (w 0x2c7c614416b8aba 0xe7450e417387f2 0x6fe1ce87968337 0xa0e6c39d0cf5) (w 0xe743404003873a 0x7de1ce868283eb 0x26aa119c39d0e0d 0xe7438542f5873a)) (q (w 0xc961ce8674860f 0x13c21b1c39d0cf1 0xe7460d43d7873a 0xfee1ce8c4087bf) (w 0x365a205c39d18a1 0xe746be4413873a 0x10be1ce89348857 0x582219c39d1ad1)))) (q (q (q (w 0xe746e84161873a 0x113e1ce8954888f 0xa12228c39d0ca1 0xe744354285873a) (w 0x11be1ce89ec88bf 0x6a0a1c39d0285 0xe74311401b873a 0x2fe1ce80be88e7)) (q (w 0x1c0a1cecc0b0975 0x20940e484c30772 0x13e407583f30716 0x1234427817f11be) (w 0x6944a7417f8046 0xfe298803e8393 0x12ba21cc439194d 0xd6415b4477800a))) (q (q (w 0x64c1ccc39906b3 0x12ec4d387010daa 0x1efc03b448b8a76 0xbbc1974493928a) (w 0x167c22283f6895f 0x275425c87051b4e 0xc9417a44b383b2 0x13c60e28a66899b)) (q (w 0x333228ec2c71375 0x50423445278d7e 0x14ec30582148a7b 0x85607b84b90876) (w 0x27fc2d985671201 0xdb434282930f16 0x2b222aec4ed1482 0x18b432585670ba6))))) (q (q (q (q (w 0xc941fd876b05ea 0x290430d8971017a 0x1441af456389da 0x15443f3456786ba) (w 0x1b740ec81d11182 0x19f22b4c8251322 0x152c46945bf864a 0x182e08586e08ba7)) (q (w 0x1312310c1d91025 0x112403244c58216 0x6e00d89fe8c47 0x14ea084c45f0211) (w 0x21a2315c3c113be 0xb5c2bc462d909a 0x64c0458b008c6b 0xfd435e82f48ca3))) (q (q (w 0x26f4154827f0792 0x4cc07881b70e7e 0x112427184dd1262 0x6de3a381b68267) (w 0xe5a099c4490266 0x6da178c2f1061e 0xf2616481b7920a 0x13765a48e590551)) (q (w 0x367a271c05303ed 0x136c17a465f86c6 0x269c1d1842b0c5e 0x111432846758a76) (w 0x111629d8721134e 0x12a2328c0f31221 0xdc18f44a9821e 0x3941db46798232)))) (q (q (q (w 0x1c6c2c086da8cf7 0x19f2340c53b08ae 0x9bc30783250ab6 0x1a0e10582ed04d6) (w 0x1a863da81db0fe9 0x1abc135826f085d 0x9be25d868d06be 0x76e3e181db1009)) (q (w 0x295a1afc54b0065 0x131a35ec5130fb2 0x1252362ca191686 0x1b763e786db8796) (w 0xe236fc9930cc9 0xf2c1db40398232 0x22fc0e988748dd7 0x2ae45a1849a83a7))) (q (q (w 0x59c00384c9004e 0x48463381c311ea 0x366c182449b838a 0x126c01143318662) (w 0x319c0e188f502ce 0x15d224dc1c50242 0x102a2bac93f1716 0x375c2c2830f0172)) (q (w 0xca4196820f0aaa 0x8e42b789330ada 0x22bc17488da8817 0x1b9c3c989630816) (w 0x11f425d879d0daa 0x2844274843f057a 0x18e405580a9082e 0xee40ca8167076e)))))) (q (q (q (q (q (w 0x18dc09e86c51686 0x4c003847f0992 0x126c01b893f0386 0xe341ba838b0aea) (w 0xba60e2812118ce 0x102e05884230151 0x29b2174cb8b05d1 0x292471644238a26)) (q (w 0x2924350447d910e 0x2dd421141db83b6 0x11f40de816b03b6 0xe2c1c6837505d2) (w 0x4843e881c30282 0xf3428941bd838a 0x29b429781210992 0x70420441db85d2))) (q (q (w 0x27340b384c919a2 0x6f451081db02d6 0x153c3e881c30716 0xba40908005038a) (w 0x237c011816b9716 0x28520b5c12102d6 0x1c41db8009079a 0x71456a400980e6)) (q (w 0x6f429f8944837b 0x10820dec16b038a 0x7140de81c18a7e 0x7140e041bd82d6) (w 0x67401c41c182d6 0x39400440398a26 0xdc33c813d026e 0x70408c8039128a)))) (q (q (q (w 0x260b581c5037a 0x714004853f1549 0x387c45e400982d6 0x67631088748073) (w 0x5ac4a2851300ed 0x132a004c00907da 0x260b58009006e 0x38620dec16b07b9)) (q (w 0x39428085130872 0x6f408c8137000e 0x4643628009038a 0x2400381c5037a) (w 0x2ae422983b6837b 0x4dc0728007127e 0x108400481c50232 0x260b581bd154a))) (q (q (w 0x1da08cc5010f05 0x46608c87a909f6 0x14fa0b5c11d1369 0x18c41e41bd88b6) (w 0x23d408a81c30122 0x5ac004850b139a 0x7060e784ff038a 0x5e40b380630ced)) (q (w 0x73c0b584ff0382 0x11fc4e641798012 0x34e0bc818701a6 0xe141b886fb0d45) (w 0x454004883d0ffa 0x1ffc0634187939a 0x1a3437381e30fde 0x18c05a84bb12d2))))) (q (q (q (q (w 0x34c1c68375030e 0x4540e381790012 0x11ec3094063939a 0x8c411b85410d06) (w 0xdb44028c6f146a 0x1e743738a0903c6 0xbb437d863b0976 0x336c01181411492)) (q (w 0xe341ba81c702f2 0x23d403180910386 0x34e0e289cd022a 0xdd40bc86fb0045) (w 0x2440e18141071a 0x273408a88f500c6 0x34c3fe8371038a 0x152c5594063838e))) (q (q (w 0x3ac522833b090a 0xeb41c683751102 0x27c441e40d390ea 0x240698187895a) (w 0xa6402340d380c6 0x1b408a80670506 0x61c0b288810122 0x240e280d3080e)) (q (w 0x11e1d8806302f2 0x1d245248159018d 0x20e437a82071062 0x1a342638487090a) (w 0x5e400484bb0dce 0x1d24524833a80cf 0x5040b18983042e 0xe341ba800900ce)))) (q (q (q (w 0xfc62b406780c6 0x36bc39240d3822a 0x194c68383e70b02 0x17141a885cd1282) (w 0x129c10b8213043e 0x4e423f803b090e 0x7144e480e5026e 0xec4204838d0012)) (q (w 0xfc62d413981a6 0x34c0338139007f 0x19e023806302f2 0x19c4408115007d) (w 0xfe023806302f2 0x11e08a812b0045 0x12ec373868d018d 0x3540bc84f280cf))) (q (q (w 0x5e402380230256 0x2e7201fc03f00c6 0x4400481c502c6 0x4653681150012) (w 0x250426483cb0a31 0x2401180110016 0x18c01f8a6d022a 0xfe278801182f2)) (q (w 0x1b5c023c4a5076d 0x1af4297811508fe 0x5e40e2803f0a7e 0x4600884610022) (w 0x7142fa403f9436 0x299c235403f807e 0x1dc0bc86bc80c7 0x2a9201fc011007e)))))))) (q (q (q (q (q (q (q (w 0x4401f83e50a32 0x3561f2851881a7 0x130a09cc4a50985 0x4e40bc80d30872) (w 0x43c264413981a6 0xfc21080d30272 0x34e6dc803f8022 0x3ac08d8a4506e9)) (q (w 0x34401e87991282 0x251455280090046 0x5e40e2853f0842 0x71401f853f033a) (w 0x1f2c28c403f8022 0x2a9401f81790046 0xc6a008c01101a6 0x17c6db403f8692))) (q (q (w 0x1414112803d11aa 0x5c4246875b0556 0x2a942108009038a 0xf60118011128a) (w 0x17e07183790345 0x34e1c4830906d1 0x1a4c112816d04f2 0x714113807106fa)) (q (w 0x2a9421080110012 0x34a038c03d128a 0x34e0e2801100be 0x34a071c11b175d) (w 0x5b4005803d0702 0x34e0088421154a 0x8e401c850b0f95 0x71407183750cca)))) (q (q (q (w 0xf44a28aa50842 0xf420f83b6807b 0xaf412d813f01ca 0x9a402e8a0f0156) (w 0x17c006803b01a6 0x108400881c502da 0xf60388945154a 0x17c007803b026d)) (q (w 0x8940b4810f01be 0x4400481c5007a 0x1c44a28aa50842 0x3c17c80e0807b) (w 0x37c320803b076e 0x8943cc8169021e 0x1c401e806d00e6 0x7142108aa5128a))) (q (q (w 0x169a004c0110012 0x24007c4cb0a2a 0x33e2004c0110716 0x56a008c0eb0ab2) (w 0x69a01ec3e70dee 0x1d241b6829304e2 0xb2439281231472 0x81c10982170012)) (q (w 0x17e004859e80bb 0x10543008c770a09 0x1c9441c84c70906 0x17c15e82c900ba) (w 0x20b400480110602 0xe3410386f51062 0x8a008c38b107a 0x4840e1816718de))))) (q (q (q (q (w 0x2cc11c809303e2 0x17e12f840a80bb 0x171a02ec05d0021 0x175461187d308ee) (w 0x9ac68982bd007a 0x1abc17d886904d2 0x24430882b0dd2 0xf40cb87d280e3)) (q (w 0x20ac430807106de 0xe34004805d10be 0x4840e181410716 0xf6008809303e2) (w 0x2e2c46d8a490045 0x7c40e1814102ce 0x288202ec1210126 0x18ec2a782691856))) (q (q (w 0xf402e8b730046 0x7c40e1814102ce 0xe2c00881210126 0x1745c5886480bb) (w 0xf6008803d071a 0x2ac22e83450921 0x2424283b700e6 0x9c1c6809303e2)) (q (w 0x1504365405d879a 0x13241dc805d11a6 0x4845c5887b0472 0x102202ec38d10ae) (w 0x9c5198a21082e 0x174264854f0772 0x215c5c5887b0472 0x4840e18167007a)))) (q (q (q (w 0xe340f880110126 0x10941db40118716 0x1054240860118ee 0x9c1648024804f) (w 0x2cbc51080c5057a 0x153c24384bb0daa 0x5ac1c686a3098e 0xf608e86e100f2)) (q (w 0x8bc02ec7550a31 0x12ec36a82c90572 0x4743708079004a 0x9c5fc805c804b) (w 0x1b841c68487004a 0xe2c008803d023a 0x9e18b81a2804b 0x4408e8025098d))) (q (q (w 0x196413086a68023 0x17e4353402599c2 0x9405480ab05ae 0x1f4c32e886c804b) (w 0xe3408a800910be 0x380a01ec0111102 0x4540758009148a 0xe2c01e80111102)) (q (w 0xf42468438807b 0xf6008800b094a 0xf41f884630a31 0x454036809103e2) (w 0x7c401280111102 0x1b40488005071a 0x960088881022a 0x353c32d82a101cd)))))) (q (q (q (q (q (w 0x142c21c403d815e 0x130a02ec00b08ce 0x24401e805d01aa 0x220408a800b02ca) (w 0x44012806d03e2 0x46699806e8017 0x240e28b43092d 0x19cc52688e6804b)) (q (w 0x13444ca8128807b 0x211c29d8721007a 0x13d41c5887d1196 0x22c42988c310012) (w 0xe2c1988013007b 0x59c0128141071a 0x78c40281c513ea 0x30c40888be3006e))) (q (q (w 0x10c2012c5311c5a 0x9423a8a4501fa 0x211c4fa81671162 0x21f41c688671196) (w 0x2f8c0f188050716 0x71400484f51c5a 0x10ba012c5311862 0x8c411b8395057e)) (q (w 0x1bdc21d832d06ae 0x17625d86e707ce 0xcb417082370079 0x1b9c218846d0876) (w 0x21f44588a450976 0x30c41c688670716 0x232c298800909ea 0xbac195403d908e)))) (q (q (q (w 0x12ec373805d007a 0x21f41c688671196 0x220407580490716 0x30c45f181e3100a) (w 0x142c01287490a62 0x1312012c1e3100a 0x58c06f8e1b014a 0x198405385fe807b)) (q (w 0xb24471803d026e 0x1e425d844f057a 0x2d408580df0c16 0xe2c433887d004a) (w 0x2f8c0f18805071a 0x232c4238c311c5a 0x19d2012c1c50a62 0xf9c39f87411242))) (q (q (w 0x12607588de807b 0x1762908a0d0e09 0x238a037c36b072d 0x192c2c085eb0c02) (w 0x131a038c43f057a 0x236c2ef8b2d008e 0x1824075856b0cc6 0x1b9c2a48329065a)) (q (w 0x22843ce87930976 0x11e323862509a6 0x11c12684410285 0x191c314819111c6) (w 0x48c1b5853700e2 0x232c42384db0736 0x11e1f3878f0dee 0x1c602880530b39))))) (q (q (q (q (w 0x266c039c5970929 0x2962a088fc8123 0x29e41b80bf115d 0x2a642e87a710c9) (w 0x2eca055c43f15e5 0x1afc54940af8a96 0x3dc39586ce8167 0x21ca054c0a90f3a)) (q (w 0x22a205ac2ed08ea 0xd2c6da40c5921e 0x1ee03d872481a7 0x20a206ac2f30c5d) (w 0x134c1798a0b0cce 0xc943ac40e1830a 0x39e2518a8481c7 0x3de10582090575))) (q (q (w 0x18ba087c9a30439 0x11240dc411b89a6 0x27745dd411d91d6 0x151c0fb874c8253) (w 0x4e632488d6826f 0x50e29b842d0361 0xb9c420822305b1 0x175444f819f01b6)) (q (w 0x136c04584cc82b3 0xaf433a805d0766 0x20bc441859f1546 0x5444bf892110ee) (w 0xe8c4b280c502ae 0x19d20adc53b134e 0x21dc44188571546 0x58e29d89651242)))) (q (q (q (w 0x14ec4d381430325 0x66c00f88e88287 0x323c50b83f9061a 0x15e42e685e110fa) (w 0x59643b85ff1b66 0x185415e82c3087e 0x3140a88883120a 0x269c234870f0a52)) (q (w 0x5a625d808f0a76 0x13d40ce8475132d 0x4944e181690012 0xdb422c416b834a) (w 0xc1c60e858d0c4e 0x740fb83250ebe 0x7c366416d8586 0x307c36481f507fe))) (q (q (w 0x28940bcc2bb06b6 0x53c16182bf02da 0x11a4387839902a6 0x21cc45b8aa30602) (w 0x5ac45588a91c7e 0x1c0436a808f01ee 0x288c4d3871b12ca 0x694092853b0976)) (q (w 0x21d20b5c5e70aca 0x287c28c416382c6 0xa20c8c2bd030f 0x5a60b48197834a) (w 0x8c0c28a0b0965 0x22dc41b85e70aca 0x5a60b581691152 0x1ed415e846502c9))))))) (q (q (q (q (q (w 0x1ac48282c302a2 0x12ec04784691222 0x20c299416582d2 0x68e0ab846882d7) (w 0x3664249416582ca 0x5a40d28165038a 0x69e32187b882cb 0x37740e881fd0fb5)) (q (w 0x69c2c341c1834a 0x14ec4d3808f00d6 0x5960b481650382 0x5a60d281c11c7d) (w 0x37040c083e1093d 0x22dc41b88a91416 0x70638a88b2834f 0x76e0b282290346))) (q (q (w 0x18ba0f8c42b0cf9 0x72201ec03d09c2 0x84e23482078a2a 0x76c0b281a50ad1) (w 0x7dc6c5861282cb 0x1c7c15b810106aa 0x69469982c912ee 0x76441d84f50aca)) (q (w 0x12ec49886d50e02 0x3743f8827d0012 0x24c439787211446 0x11d425d853b024a) (w 0x6940ce8e3f018a 0x76c00481d909ea 0x20c3ea416582ca 0x25bc27a42178f6a)))) (q (q (q (w 0x25da10ec1570012 0x85a10fc4bb1262 0x7540e88165043a 0x15443ed421783b6) (w 0x96e6ee821d9136 0x76c0e881a5042e 0x1bdc582416582ca 0x87471f42178d4a)) (q (w 0x5960b283a0843b 0x3a0c6c0c50319 0x7640c6825f834a 0x286c10e81db02ca) (w 0x5960ed81d1034a 0x26945b6867b04c5 0x6243da418d8a96 0x5b40bc418990ea))) (q (q (w 0x14ec38d8153029e 0x12ec36a80f70766 0xc0423482bf0586 0x1eec3e487bd1546) (w 0x624623848b058e 0xf9c092873f1446 0x16a42738565034a 0x12520a7c5e702ca)) (q (w 0x5940a785d50e9e 0x5b60fa86c6829f 0x14ec498871b00fd 0x33b437f407f8976) (w 0x1c5447541798ce2 0x6942858c7e8313 0x1c540a7816508d2 0x76e38a88c0829f))))) (q (q (q (w 0x2b60a780ad02c9 0x24141f9871d0131 0x12ca04cc2c90b82 0x23c25d86d501ee) (w 0x112404c421d89a6 0x157a04cc08f11d6 0x19bc10e42618ee2 0x98e0c2821d89a6)) (q (w 0x152c2b28a9d04c2 0x53c2a5809902ca 0x22c2284099815a 0xecc16682d1010a) (w 0x2b40ed414f8b3e 0x8bc54c40998132 0x98627f8164815b 0x40c14040998132))) (w 0x6943c1816484f3 0x27d8132 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805962143481282566),(4,1761313),(5,1008924524702572689),(6,98967590600843),(7,15100788769),(8,579423646274948425546989830170),(10,24846642993039092099235815724867576661325478240270),(13,284758551601791832739608313890),(16,130868802688602808906743815),(17,14631493746),(18,128649974784033),(19,54710497992602620552970380),(20,132506184826913),(21,1040455773099180175),(22,136901345615986),(23,1058472920454586482),(25,1044962122311057576),(26,134156257697949),(28,1035951070201561121),(30,2454419179369517896171386722058271),(31,1121523315238166681),(32,85771571585057),(33,335904),(34,136905372688498),(35,579392512634829883031310229536),(36,120410952581143),(43,1058472916629209118),(44,986406528108871734),(45,544997684231807063),(46,8892123343589384847392),(47,70427492918818678030581896),(48,1035928528602734689),(49,8855450580209131323536),(50,66196436693305051794628622),(51,26421530278720937423751013617056882706),(53,262161),(55,21476384800),(56,58830448975883),(57,136904835915995),(58,12618117929805699014681),(59,86871888756769),(61,1080984316354281584),(62,16174653495),(63,968317902497505297),(65,15100747921),(68,98967926169768),(72,136904701599858),(74,1396172515172605977),(75,1085491215858892833),(76,9150643533478445187103),(77,118207768846450),(78,1085496716839846064),(80,14362787926),(81,911198831170329092483483123760),(82,1612416774937829446),(83,569518308734706944346763288598),(84,69521278227975674916429849),(85,8892393559566423040032),(86,166037463900202),(87,1085496718316486770),(89,56631426211895),(90,65893319875754501448589363),(95,282281462117727544507394940950),(96,916177787583101432530488442964),(97,7896026205551422775430),(98,8265123232001669980187),(99,39555389699240286043962857525161479241204752457746),(100,86871888519201),(101,1396163716931960857),(102,9150666047630171045920),(103,12618090917005437362198),(104,126458468688072),(105,9187293788211378331798),(106,74961665921324612059611168),(107,8671010164365583343730),(108,1121528809910419486),(109,134156593750204),(110,104584702257691367991140371),(112,5030592244737567328719309455958048),(113,1625818158386462726),(115,2373289539141448770144299003297798),(116,1396146124410241031),(118,100949475338879189205049358),(123,20267163662),(125,9187564043226314358957),(132,67796266542517852163756919799117135878),(135,9150666047630171619382),(137,1035951070067343393),(140,123709756260385),(141,66526963752992),(142,12987624852548561412184),(143,3210003715041821712398),(145,491552),(146,416),(147,6789226065828391362707),(148,3209981187697836023822),(149,10201489441),(150,12765664871794137030682),(151,409868250168680467),(152,15101255794),(153,153824579533691591401959556272329609912334),(154,391843406298734606),(155,34458297014635613919461382),(156,206724829847640),(157,8892393607397393727520),(161,12765583798200791457818),(164,6107160605),(165,8892393589803596611616),(167,279804674200949825227647606806),(172,74962293205223455478489203),(173,41210956484709903032618051183141183515),(174,1540279456911474758),(176,222846737750257574251306500102),(177,41210611589652314130715559830273384471),(178,1117019715812147231),(180,1085487363003785247),(181,1013389634442616855),(182,1346594981489491974),(185,110025605532102609328627788),(186,1080966175754780784),(187,23690354720),(188,62128917020704),(189,11806925115755695177760),(190,1080990366620844054),(191,1080982120619196528),(192,12987052816778589241376),(193,193520556769312),(194,14362820694),(195,1085494515601744017),(196,136355548954656),(198,41210936229538909918150507829535121522),(199,1053962170175938590),(200,1085494514326577201),(201,1288047087694594062),(203,132506183802911),(204,1288046537603203079),(205,32342455257716895141478406),(206,1008908581716049953),(207,132506923270320),(208,9187446934790850691186),(209,50031738748959),(211,34349213746028490758762490914143834499721109798944),(213,104580717310647218387501087),(215,747790745615525802462866235440),(216,190221619118106),(217,226503355007005),(218,190221619183690),(219,53331683049504),(220,193520556769360),(221,1117019163707097185),(222,123709286514833),(223,14942407690241203429452),(224,131956025802784),(227,1008908581581832225),(228,981886983817388059),(230,1787947744971800582),(231,14698135585),(233,8634085135073625374734),(235,8892375601801084854448),(237,131956428505120),(240,1085482420772519966),(242,86871620321313),(243,53332219731985),(248,2028377149487147582856308617043978),(250,1823976541990764550),(251,1841990940500246534),(252,9150670557278186832060),(254,132506251927705),(257,2951812335760220307470),(258,1932160251974828183),(259,1013429775408291867),(264,98967590600871),(265,1013429775408300063),(266,4464630028179209642009),(267,19261169696),(268,14905419600110310195234),(269,8338914727845095194738),(270,4464571486331855962143),(271,2080587798),(274,8264852994036614610977),(276,131953878056992),(277,47834259308566),(278,194621209362531),(281,1824012830304206920),(287,9150666047630171045977),(288,8892371075658583056529),(291,100066833784966),(292,15436406921),(295,1121528814205984993),(297,127006882013353),(301,8302016704755523657752),(302,1450016),(303,15099764767),(304,1117019716281909279),(305,64684394083169717314650143),(306,136355549880457),(307,132506251952285),(311,30225359365397191783038982),(314,1630361895557357579),(315,10994736881380184383498),(316,391845606865502239),(318,9150643533480996585503),(319,183623811153934),(320,265742616732360726),(322,15052993577442018517068),(326,1085494518957547689),(327,136904701649010),(329,490934144315301922),(331,128452353101016640017219596),(333,487304290122605574901487157185215698616354),(334,6509953049),(335,1058470170803470504),(337,8855491059270000443406),(338,1121528813870252205),(339,1121528813870096557),(340,183623811121166),(341,118211594100883),(346,1117015863494377505),(352,517972787932479526),(354,9150548933144977547322),(357,508963388580618257),(359,1441218403963764753),(361,1080950781651591198),(365,1080961227147001990),(366,72543223819644666194804872),(367,1121530463070642386),(376,96725355237781912846336018),(377,9150593984536695742522),(378,1747451636638908488),(379,1630433372470599739),(381,4026925088),(382,10670751777),(383,4169432573505733533710),(384,6510190624),(385,102816350888050),(386,837769598330101906),(389,837768498751094899),(398,371),(399,815239503753166984),(401,9187564043776405455000),(402,1751918947952836614),(409,183623811153990),(410,183623408467982),(416,55315034689386229911437448),(417,16711606453),(418,1121528264047263858),(419,1121523314298642585),(423,1121530463808839890),(428,11142108172536653242382),(431,8671014676762847412338),(432,109416420733220924303040540),(433,1769933346462318598),(435,9187537018878160076914),(442,12214255649),(443,247606446115881701997610811420),(451,131951998795806),(457,136905372786857),(458,21475328048),(459,21475328032),(460,96725207668329622987300878),(461,21475229728),(462,3691298838),(463,1121520566727778418),(464,129208120197234),(465,1288079523354763275),(468,114907086069847),(469,132504910004400),(471,6789226065828122861703),(473,17594266599438),(474,481941788937347086),(475,14228750536),(478,1639371844329496620),(479,886435798775119776134854410298),(484,62128917184544),(487,1117015867252736089),(488,1040440376714797144),(490,1121495274805854322),(491,123624987840963526472687634),(493,1288079525166702614),(494,123705662570529),(495,15089702383366206349318),(497,8892141388778314014750),(499,413),(500,4464621029226359480375),(503,9187564045973415370897),(507,289711822990003856170797113378),(509,31133529438102815655477258),(512,1058466323184050376),(513,1058472920454709362),(514,5369282574),(518,14228717645),(519,129754990026866),(521,1823976542863245327),(522,132505379938449),(525,213857293451279),(526,1121528809977520273),(528,123155906756641),(531,216190376380383246),(532,1666451723256750181),(533,14351814606019314769930),(535,247605841542286926641138581510),(537,14351832620417824284678),(538,16175079584),(539,2029367045683685801998),(541,3691397142),(542,47832447205401),(545,1616854395612930118),(546,2332724721747607972695350010175514),(547,14942272559708702466054),(551,1072086299343593208859802615822),(552,16616546745664767841152857628687286278),(554,1121525514999611506),(555,62129386946608),(559,1837523630058373145),(560,15100797073),(564,2147737626),(567,53171148218447224378777976373722177542),(568,1843400),(569,52174227224088951577941800193437548550),(576,1085497266796888209),(580,91282791774524551043874830),(581,265738768441663502),(582,120410953375858),(584,1117024664419745824),(585,1085454381278830623),(586,1794248),(588,8080637785666051260531),(592,112443752355270242096021554),(596,8265109703064537874528),(599,11437499269896189689875),(601,299615343193583924727433674783),(604,8121122904),(605,432),(606,123155503128600),(607,1017933926738837618),(614,247613398103517339262421909510),(622,100954161428939082754998286),(623,1085496718383653076),(625,15089774440959975768070),(628,1121528812594897041),(629,8855256894083166822423),(630,424),(631,170431214968854),(634,14362001441),(635,175925820121117),(638,468430990793433110),(642,14698479773),(647,824242854582894678),(652,1638557),(653,170434436587575),(654,20267221009),(655,1504258906900848657),(656,53332220182560),(657,98968060395688),(658,1080967826968477808),(659,517972787999858726),(661,517972787932618807),(662,391843407506702367),(666,63779392733266),(667,6510215200),(668,100953939833753197487767566),(669,428),(670,10402136095),(674,1414189110893436978),(675,194621209395299),(676,15705333875),(677,129208120270962),(678,15705358563),(679,15436898419),(680,123705595469969),(681,98967590625448),(686,281367657005209178615998016089376526379906524967657506),(688,8892037792791872520332),(689,2304963846643437458465936362296057215839676218709427437574),(691,1414163272303001611),(692,131951999451169),(696,9187577554025263587538),(697,36574175471421786637598734),(701,132506655137968),(707,86446239720617418101612558),(710,13282160193960348811304),(711,891425031574052344718489354278),(716,1121530463137374361),(718,58830449360938),(719,393248),(720,32989308665882),(721,8855486620552029077654),(722,9150670557827942711496),(725,126458267345010),(730,1116978477548183583),(733,544988887132012576),(734,9150296712870456139806),(735,247603725516224686323537100806),(740,132506990379184),(743,13355951674954057474093),(744,968390481808908423),(745,71032915243979706371031154),(748,616566986015657720641381187614),(753,8855419042361449373723),(754,1099010266178748588),(756,1558308699096408138),(758,166037463367694),(759,1657386792527921200),(760,136901278662770),(761,104580717454763510337069086),(762,123705796829329),(763,1085496718383448252),(765,9187564043223227007144),(766,29319698112917294823981070),(769,9187564043225106022514),(770,950359589014364275),(771,1117025214175510701),(776,1062978718434410635),(778,66526963695648),(779,517972787932512298),(780,1612345848116207671),(781,58827899101234),(782,136904365981810),(783,134155586650226),(785,66196436765371991681392654),(789,56630687907854),(790,8855274924974552252467),(791,6510280736),(792,136905372278937),(793,16712114290),(794,1085494517749325969),(795,5866753748655930482823),(796,524942495822559030177147486344),(797,517946396431958042),(805,206716307144808),(806,206716307144792),(807,206716307046488),(808,30238717501465),(810,7859141725703172726934),(813,16107610289),(814,66526963302425),(815,212942008510136900825406062598),(818,3221569574),(819,3579078225698459222047),(820,66528037625944),(821,47832447057951),(822,4169401058205423108110),(823,62128917250080),(825,136903291977842),(826,164713282907300587378293729459386179641367),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,8523143421719732420622),(834,15089887040847405711394),(835,56628540211214),(836,1441284387680690208),(837,3800421136335905357838),(838,3547451),(839,1058466323049431179),(840,175938035605536),(842,9150666003642860707888),(844,3186967),(846,15839207605),(850,3383583),(854,9039972078437486870642),(858,3318049),(859,14647165183078376472610),(860,175925820104729),(861,3187043),(864,16711614578),(865,86446461225662594498912288),(870,183623408467999),(872,56628540162062),(873,8121098272),(874,3547439),(877,127008291610823),(878,127008291610738),(879,8486511180284925706282),(881,136905372786802),(883,3547447),(884,7583793184),(885,1040449725651321031),(886,111829881547431942942285874),(888,1612345298024710199),(889,247606446115877198397983440924),(892,124252666609715),(894,1085491215993126942),(897,333304857480126486),(898,8121024600),(900,711649014735487006),(902,1035926881885814886),(903,157232310509590),(904,1085491215857885214),(905,57491565274016088894047071543708762118),(906,925728),(907,1035907085977788447),(908,3481935),(909,3514703),(911,21475762236),(912,3514715),(915,67706339863979995392180257),(916,1080983763846643744),(918,2312442301262406305528384630046738),(919,3514711),(920,9187559539076192723097),(921,1121528264315601077),(922,30238918754318),(923,196828017123363),(924,1058466323049701515),(925,57181517660198),(926,842271545871089778),(929,277330306866150144393750085666),(930,1116991675178483832),(937,409860003831472142),(938,1040449724912812182),(939,1121520016501768337),(942,29319698144468883111936022),(944,1080966175620202528),(945,3416427),(946,517963990832963606),(947,1121511768218574962),(948,1288079525166710815),(950,981902930495455347),(952,124259244089458),(954,136905372737650),(956,614090803299830711702534963232),(957,202317723697249),(958,1585333595798167584),(959,963870386419859479),(961,123160000446497),(962,1058473471284658290),(963,15436800213),(964,124807254859944),(966,129758144512218),(968,247718872374042646),(969,3449191),(973,1085496717980704954),(974,420),(977,7181394002),(979,517970588104065111),(980,86871888822305),(981,15168348274),(997,1040451375120064627),(999,120410953269362),(1007,175925820301344),(1016,12765628834200420835359),(1031,175925820129309),(1049,131951059927055),(1058,1117021912754921587),(1060,136904365719666),(1063,120410952753266),(1064,321),(1066,1414162721943052317),(1069,981886980529414202),(1091,1008908581313396769),(1097,1099002568590942322),(1098,131951999451151),(1106,1085491219214344345),(1107,8486322015906839584791),(1114,136905036890226),(1121,1117022462577901683),(1130,986406529921523826),(1135,120410952876146),(1138,124257364779122),(1143,136349911810081),(1146,123155772473377),(1147,1121525515335155826),(1148,3837386676579334406158),(1149,9150621011627119288416),(1152,13873626949019069382708),(1154,29058531360),(1156,3449209),(1158,1080966171660525626),(1160,2147737622),(1161,544988886594691089),(1162,100956448816204169169207310),(1163,436896997509955606),(1164,508960086354550806),(1165,4464580496829713006630),(1166,69823804902845404135481366),(1167,183623811121183),(1168,193520556679200),(1169,66195551420748845068066905),(1170,9150670557277918281843),(1171,3481959),(1172,10551803340134145040398),(1173,64684246675877803252834334),(1174,123708481191966),(1175,1121528812326690992),(1176,3547423),(1177,1360143716006101034),(1179,7584096288),(1180,136905372786901),(1181,27505239328229385457360910),(1182,1080966175620202557),(1183,118210990121095),(1185,1360145915297792014),(1186,123155906691105),(1187,1121525511442636914),(1188,468430991934283807),(1192,16375980203),(1195,132506923630800),(1196,53331280257041),(1198,127004733890631),(1200,7416419864085382987921),(1201,491568),(1202,3514721),(1203,2892097),(1205,66526963753040),(1207,63228026216474),(1208,58827899101210),(1210,3449143),(1211,157232243359766),(1212,109416051798313061766135850),(1213,1116979579208007713),(1214,1008910230916694074),(1215,8043618185727237677083),(1218,70730241085215083955568755),(1221,9187496482084272898162),(1222,3481903),(1223,17044175241230),(1225,1035951071812124711),(1228,8120565792),(1229,16712007794),(1233,9150593984536427307062),(1234,1058473471284396146),(1235,3514655),(1236,157783878271005),(1240,9150296712869919252510),(1241,9187559539075186098344),(1243,1035927979517337616),(1248,1117015862554853409),(1249,3416411),(1250,56628808704011),(1251,11437373171306787553299),(1252,118211795402866),(1253,202317723697169),(1256,8634112156672665083962),(1257,8634112154473641828406),(1258,544988887064903712),(1259,16711491698),(1260,11142315362309506523184),(1261,4685796232327918672635962653196402),(1264,1035930179346415677),(1267,14905446625006609326090),(1268,8265127751551800180850),(1271,13355960682153648021546),(1273,8892371089404626256054),(1274,5903674260600472608903),(1275,8486340030308973068315),(1276,12765664862997775466522),(1278,1080987066475348001),(1279,517973337956999210),(1281,1085462078800461854),(1282,132506923376816),(1284,3449203),(1285,9150593986729276547159),(1288,136351858475181),(1289,101716705247376),(1293,10604478497),(1295,1085494517279621265),(1297,3416435),(1298,1360145915297710094),(1299,9150666051479267647654),(1300,1117021362931564587),(1303,8633895941007986835498),(1304,492747478663925329136632426847865212829730),(1305,70730646787462470421659686),(1306,129207784136843),(1307,129207784038539),(1308,132506923581610),(1309,1044962122311057585),(1310,75264229273503114548084790),(1312,3481963),(1313,11585073225236054728730),(1314,63225878470678),(1316,517972784979566618),(1317,1085497268072218825),(1318,945853786403782744),(1319,16107307057),(1344,12322934004627232448586),(1347,127007620407462),(1350,1121528813870252208),(1353,1612345298024849463),(1356,166033839439910),(1359,193521630584864),(1360,1657386792527921249),(1361,1585333595798052896),(1362,123155906789409),(1363,126455716831366),(1366,123708548259985),(1374,136905573720217),(1376,1080963972637270070),(1378,13208413754460270772294),(1379,136904701657257),(1380,1630362445917470779),(1382,7584096344),(1384,136905574195431),(1385,100066161770511),(1392,8892168412026620747834),(1393,1396163716932059167),(1397,32040297801453765893636102),(1403,118210990366855),(1406,1121528813870252237),(1410,21475762208),(1411,968356389364252686),(1415,2028466291749552949036331521163270),(1418,1666466567536140370),(1426,1085497268072161446),(1430,1085494518957662409),(1433,1121523315976626377),(1436,129758144315435),(1437,1747458235386396716),(1447,1085496717980688557),(1450,127558852591715),(1451,222108463186019),(1452,1085496717980950733),(1453,14429634631),(1457,8892371093253520957623),(1462,127008761258150),(1467,1085496717242679497),(1468,132502963724445),(1480,136904701452405),(1483,136904768807138),(1484,12618090908207934595091),(1485,16711590041),(1488,13651712138410866925650),(1489,136905372786914),(1490,136904768413877),(1493,136904701305001),(1494,136905372819625),(1495,6752269527285920612497),(1496,9187239745015581425809),(1497,132506923581658),(1498,97318256050320),(1503,170427993702441),(1514,136905372598441),(1515,1121523866068074649),(1518,13208413748962376736809),(1528,8486213926214093299735),(1530,1666430276136091730),(1531,136904701190297),(1536,16711614645),(1547,190222692999194),(1548,981884781506158646),(1550,1747451634491203618),(1551,549957784193497929607120731413282958934050),(1554,1819509228529131554),(1555,819754099772031030),(1556,1630361895557619754),(1558,29922832695026112912244742),(1560,1053965468711075873),(1571,10604380175),(1580,1040455772025569414),(1588,123159999938588),(1591,1396179110363324454),(1594,175929980878865),(1595,128107534688406),(1597,1080990366620844071),(1599,8855274911783164182555),(1600,8264843959344266731547),(1606,62129655521312),(1608,1035914781552861214),(1610,810742502202261534),(1614,1040455773099180166),(1619,119861130453138),(1620,129207784399021),(1621,1121528814205984944),(1623,9150566928848098377817),(1626,132506923630768),(1644,9150666051479267508390),(1645,981870487184031777),(1646,1062978719843827884),(1650,124806650757288),(1655,136903225057464),(1657,1396179110363324438),(1667,9187564043226314096808),(1670,1008926170479853643),(1671,1044962121572991159),(1673,1053944579600334891),(1676,1008905284121591904),(1679,7896044219949998620695),(1680,963870386016215063),(1684,1117019163639873575),(1687,1504258906229653535),(1688,1396163716931960863),(1689,123155906297871),(1703,72543223797119520225738892),(1704,1035914785915191329),(1706,1504258906229702670),(1712,1044962122311319761),(1717,136905372786872),(1729,1085496718316142761),(1730,14698479797),(1748,503637843795665278203456558679590902759458),(1752,950361788171845811),(1753,132506923434160),(1757,12987588791864161386528),(1760,1693419987324903511),(1764,1080962878159519856),(1765,111829881506892948957519927),(1771,1080992565912535083),(1772,102265185058831),(1780,1080990361923018823),(1781,1085496712611577990),(1782,9150422813660022513722),(1786,1085496717980680364),(1788,1080950778497736734),(1790,1396179110094872614),(1799,131953677172766),(1802,55616380669045303061651592),(1807,1035914782559707169),(1812,203417369329699),(1813,136354139668508),(1823,1008926173902356513),(1835,123155973406774),(1836,1080983763846643793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26413e81a50231 0x2cb4179409982ca 0x152443a862f092a 0xaf4047848a8233) (w 0x2cb42c98d610c02 0x59408c8549092a 0x2a7c3fe41198132 0x694234814718fe)) (q (w 0x46411483e70e7e 0x6943c181650a16 0xbb442a411982ca 0x9f6441886d1016) (w 0x74a03fc44b00fd 0x2d8c24a42838592 0x51c71542a1891a 0xad4441846905b3))) (q (q (w 0x13da173c165034a 0x352174c3e70dee 0x21d408c81650542 0x12346ec806485f3) (w 0x5dc0c04307834a 0x21fc2248307030a 0x59408c887505f2 0xa840b2417785ce)) (q (w 0x159410e42a18232 0x87617382a1030a 0xa86234814718d1 0x8760bb8165043a) (w 0xbe640389a91251 0xc1e04780650892 0x1594131848d0a16 0x5dc173811902ca)))) (q (q (q (w 0x5de10e81db043a 0x41868b791a31 0xe4416182bf0c36 0x34cc0e98a25057a) (w 0x22e419385650482 0xa0a000c4bb0daa 0x76400088c11a66 0x67455289451862)) (q (w 0x2640d281770842 0x287c24a40018232 0x266403f82bd0f6a 0xf2c46a89f280ff) (w 0x61417984b282ef 0xb9c2b2882f00fe 0xa0203fc5e702ca 0x1c12024c0590092))) (q (q (w 0x46c0c2421d8e86 0x403f80490483 0x1fe0b2811905ce 0x1fc43a82e918d1) (w 0x1b743bc407f82ca 0x4640b2887f0892 0x9e4087426380fe 0x5941318049030a)) (q (w 0x12603f80010232 0x86c0fa854104e9 0x6143b1836d0432 0xb3416880ff01f2) (w 0x53c13c81250246 0x22e442f88c10b3e 0x12445f88751076 0x46404c816500fe))))) (q (q (q (q (w 0x162c48040498002 0x2140fb842f0f16 0xdbc1ab898f0332 0x14ec4d383e70f1e) (w 0x1fe21d82e305d6 0x1fc1f386f70e3d 0x20ec45c81971182 0x6740ec83750206)) (q (w 0x4024800909ea 0x61738119034a 0x1261048a991095 0x3072000c2610001) (w 0x64c1cc80f70866 0x43e0d5887280ff 0x4664548d0d13f1 0x4bc00983250ed5))) (q (q (w 0xfe41d1806102e6 0x21f442b89d11242 0x21cc417888310ea 0x14ec4d383e70e7e) (w 0x269c3b488b082cb 0x2bdc06841998a76 0x1fc445440d18376 0x1c84263846d01a2)) (q (w 0x66438780eb0a76 0x153c5d9853b134e 0x694070862e81a3 0x384062811881c3) (w 0x61429d87210332 0x344000854f1766 0x25fc0a140d18002 0x594068885d10be)))) (q (q (q (w 0x14ec09287210ec6 0x179c000854f1766 0x42a7892481a3 0x2dc32e865e81c3) (w 0x12c4488846900e2 0x274403080d50026 0x220c43a887d10ae 0x8ec2b140d5905e)) (q (w 0x9c45128aa30aba 0x202c3ff82bf0586 0xc0407b848b100a 0x23c4fb814702a6) (w 0x1cfc00081a508d2 0x12ec36a83e70f1e 0x3542f384691902 0x344285800101c2))) (q (q (w 0x356428869081a3 0x82c3fd87ff0079 0x5ec13e863b05d2 0x1bdc19381c9021e) (w 0x1a3429d872107ce 0xa24379403d8976 0xe5c4f78bdd0876 0x21ec4e881631332)) (q (w 0x21dc417888310fa 0xf9c37b832710e6 0x4943b1879d0f26 0xf601e818b0002) (w 0x14ec39081570285 0x22c404783b4821f 0xf4361810f115e 0x40d2853b134e)))))) (q (q (q (q (q (w 0x8644908232807b 0xc3c307410f86e6 0x136c08783770c52 0x2a8c3178bdd0522) (w 0x21ec4e88999072e 0x21dc417888310ea 0x1e4c1f3873f0dee 0x16fa08cc79d1412)) (q (w 0x8d411e827501f2 0x150c140836d06de 0x1fbc3ff83970652 0xf9c37b8803100a) (w 0xba4176879d12ea 0x1d8c01e81190a16 0x406880e1024a 0x1242068c229007b))) (q (q (w 0x22ac33e4119864e 0x1fa0a1c1570866 0x18400988950fbe 0x269c1f386f7034a) (w 0x233c25d86d50a76 0x62454f80010922 0x3441f3873f007a 0x1fc01e81da80ff)) (q (w 0x16cc1de859c807b 0x1dbc3c584a106aa 0x28241b6836f0d0a 0x934293407f8f3a) (w 0x48c2cf807f04a2 0x13c0fa40d18a86 0x200c0fe87e2809f 0x376427f858682a7)))) (q (q (q (w 0x14ec4d38515034a 0x9c45184163807a 0x200c3f787ff0a86 0xb0c28a8165900a) (w 0xdc41b6836f0b3e 0x1d8c07085e7007a 0x48c0b18001024a 0x58e28a880281c3)) (q (w 0x1bdc28a8b051279 0x38401e812307ce 0x38654f85e2807b 0x6661f3873f01aa) (w 0x6640d5c51510e9 0x1a6c08441998392 0xd8c0fb870f1a5e 0x269c19380610026))) (q (q (w 0xfe40ad853b0e36 0x21ec441882f10ee 0x4439815102aa 0x1cfc070887d0a62) (w 0x7240d5819907ce 0x50c11a832881c3 0xa441b6835701fe 0x20dc4cc83970502)) (q (w 0x25d41f386f702ae 0x24fc20641098f3a 0x61428782f51392 0x134c26d84e1195e) (w 0x1400984330c5e 0x25fc455883700c2 0x55c45b88af0212 0x4260ff81bc8027))))) (q (q (q (q (w 0x38400985150189 0x4e01e80010392 0x1cfc03089230305 0x86c17940e187ce) (w 0x384348862f0a9a 0x1bdc441803d0a62 0x21d20a1c00107ce 0x50e0a1815789fe)) (q (w 0x50c43f8a9f02ad 0x15320a1c3e70e7e 0x6120abc21b0d22 0x3840ab815b8efa) (w 0x3861f3873f0dee 0x22f20abc4ff18d1 0x3840ab415382a6 0xb640a3803d0002))) (q (q (w 0x201a01ec0130286 0xf9c39f850b153e 0xf40098143028e 0xf40a38156807b) (w 0x1d72009c0130286 0x134c224866d035a 0xb441668450807b 0x11a2070c59f010a)) (q (w 0x20c3e040138026 0x75a0a1c8bd0fc6 0xeac26483b718ee 0x26641cb82bd06d6) (w 0x60e29883e70dee 0x21a4460816b0f89 0x2ecc052895682d7 0x17545bb85a4814b)))) (q (q (q (w 0x6ae24689e90333 0x37406781010e25 0x1c8439789a70f4e 0x401c80dd8a76) (w 0x22e441d81a5056a 0x4c00484f503b2 0x6ee00981a51c7e 0x6f647080cf116d)) (q (w 0x2427a896f116d 0x200c2a88d508393 0x6940dd81cb0e2e 0x96a0ebc0010026) (w 0x13d439b81d701ba 0x2824214879303a2 0x81c0e480090f3a 0x400981a50376))) (q (q (w 0x6ee1fc862a81bb 0x6c41fa81bf0c9d 0x14ec39083e70f1e 0x151c00484f50e96) (w 0x23042c18ac5182e 0x2427a83c1032e 0x76445c81a51c7e 0x1e743c9853b0e42)) (q (w 0xad4000803901ba 0x4c0ec80c5034a 0x55a000c01304be 0x400981d90396) (w 0x4e12e8cb48003 0x105206ec0010b22 0x55e4ab86530c7a 0x2bf20cbc939076d))))))) (q (q (q (q (q (q (w 0x45998197083e 0x6c65098d6a832f 0x16446b080fb151a 0x3742a4819701f7) (w 0x2e9468341978002 0x164415286350bf6 0x6fc49c8414837f 0x3742a48197037f)) (q (w 0x2f5430140dd8002 0x406e86e2832f 0x72631e83b681bb 0x178c42588cf0889) (w 0x3820ebc4491cb2 0x217c0a78753002e 0x21d43b488a881c3 0x37429d89a703ae))) (q (q (w 0x22a407088c0829f 0x38643a883b1172 0x21fc3ea81330cdd 0x195a099c08f10ee) (w 0x1db4264863d0672 0x1aac38c82a90772 0x12c42b281330ed2 0xfe394808f007e)) (q (w 0x17741f98b391275 0x346400882030592 0x21d445480c51182 0x2eac1a1803f1a66) (w 0x12d448f4011834a 0x269c387871b0a42 0x440ed81850a76 0x4429b80e08023)))) (q (q (q (w 0x4606e8001029e 0xfe01186670309 0x1da2070ce59121a 0x21d445488c1042e) (w 0x53e1e4887e8267 0x53c38a803f1165 0x374008813301c2 0xfe1e286cc8023)) (q (w 0xe8c0b9876b064a 0x269c38d87631242 0xfe4092812f0e7e 0x274443e83e70a76) (w 0x2ecc0d1882f10f6 0x21f206ec54f0bce 0x10fc1fc8793014a 0xf0429b862b0f3a))) (q (q (w 0x199c0d2887b1bb2 0x4406e8023030a 0x2ecc06888b0814b 0x20dc43985e70c8a) (w 0x1d8c457854f1156 0x2940088001024a 0x3861a486c081bb 0x61405380f50fb6)) (q (w 0x166c0d040a78046 0x3d62ff86010bae 0x4405280dd014d 0x68c11440118002) (w 0x4600881c10022 0x4600880c508d1 0x44052c1a5071d 0xaf421f81b68023))))) (q (q (q (q (w 0x42c88cb512ae 0x3162a48ba2814f 0x206ec1bf01f5 0x437180a7018a) (w 0xee468740a78452 0x1222097c71d123e 0xaf421f812f0daa 0x23c2ea8cb512ae)) (q (w 0x372062c591018a 0x3142c880130a92 0x1252062c0010022 0x196419b83390eaa) (w 0x4403980010022 0x142c17c40dd8002 0x1c6c047891101da 0x29c00881850a76))) (q (q (w 0x2053c0dd018a 0x29e00880a70122 0x1e1c20a892f0929 0x4042718284818b) (w 0x3140c2862f1a5e 0xc0405b87b5057a 0x11a4488806b120a 0x1c6c25d882f10ee)) (q (w 0x316000887b0a76 0x28e46fa8299033d 0xdb40b240dd8f36 0x13dc3b182c3057e) (w 0x1bdc092848b0246 0x3742f3850b07ce 0x31604780c50a9e 0x142c31787ff0509)))) (q (q (q (w 0x4ce142862e825f 0x31605380c50021 0x11ba0a7c71511b9 0xafc46787e701e2) (w 0x3dc24582c90586 0x1cc404784691222 0xf9c25d86f70daa 0x29c06282290002)) (q (w 0x1c6c07683b281e3 0x233c09940ed8a76 0x64c076810107be 0x14ec4d383010766) (w 0x233c180813281db 0x22c04281f7126e 0x1cbc1e08b9901da 0x1e4c39b814f0a76))) (q (q (w 0x8a407881850f3a 0x1872042c0a7018a 0x1ed457080f50a9a 0x19443f843f0896) (w 0x19624687670c46 0x61405f80e11a3d 0x694417887b00ca 0xd3a032c08f09ce)) (q (w 0x1f3a045c48d0c66 0xfcc07587030772 0x2fe24684f911be 0x5bc03d85090ba1) (w 0x188c05f808b060e 0x194047848d0b56 0xf7c180812e80f7 0x1e4c0a381010e6e)))))) (q (q (q (q (q (w 0x6143ce84691222 0x29c000806500f6 0xb7a032c011010a 0x21d203dc48d0c66) (w 0x4603280110542 0x16440ab8549037d 0x4600880a480cb 0x2161f3873f1b75)) (q (w 0x184c312846d0ae1 0x120c37540a58c1e 0xf42053c4c70992 0xa341af40bf845e) (w 0x940e940c58b26 0x8543ea40ed9286 0x3d60d4835881e3 0x312012c025117d))) (q (q (w 0x83c09b40c58a96 0x13d4081821e8203 0x66a097c3750012 0xbbc172801b078e) (w 0xcbc51981338b0a 0x20bc43b8239077e 0x25d443e885710f6 0x279a09bc79d0f26)) (q (w 0x1a1c028828903ea 0x3e407f81ad0da2 0x4145758dca80a3 0x372c2238b56828f) (w 0x268c21f8196829f 0x59642f862f0a6e 0x20920cbc48f0555 0x14ec4b281a1953e)))) (q (q (q (w 0x125446a8a4a8347 0x15042a68ac90b9a 0x69609287630436 0x6a64248db10c39) (w 0x1bc20d6c3050c3d 0x160c30c41b79bd2 0x21fc43d8883037f 0x1e743c981be83a7)) (q (w 0x27c0828020837f 0x2a4c6aa86870202 0x37a441987c5138a 0x863738239138e) (w 0x840df82cb0f91 0x1e4c29d871b0976 0x41408040218f3a 0xb140788882813f))) (q (q (w 0x2427a40f1830a 0x2a4c4e2809e837f 0x165c0e48656813f 0x15046e5854a83af) (w 0x2fe1dc80be8407 0x81e02d81bf0c29 0x193c3ca89650371 0x37e410341b98b06)) (q (w 0x2084414881b104a 0xa4348420f8002 0x85610783e70dee 0x17341f989f90145) (w 0x9a41c885c30b96 0x31c0a0863b1486 0x3f419484290412 0x1b9c3468a0901d6))))) (q (q (q (q (w 0x1e7421d87730e42 0x153c1f3853b0976 0x28e17681bf0012 0x21ec43f890d040d) (w 0x59c033420790ea 0x3f411c88c70226 0x10ec0758119037e 0x12ec37383290412)) (q (w 0x28c08c406785da 0x19e10a820700ce 0xfd414280fd07ad 0x142c45b811d037a) (w 0x6fc4778a810782 0x1cfc38d872f0232 0x23841f384490a76 0x231442988d711d6))) (q (q (w 0x19e2a7892500ce 0x2b32051c2071105 0x271c04f411d89a6 0x47446e8c7b02fa) (w 0x12ec3ce86e70f26 0x4640df83270146 0x133204fc5a900ce 0x21c22184cf09ae)) (q (w 0x186448d80fd020a 0xb241e084fd11f2 0x22f4460899311f6 0x6fc04f883b1172) (w 0x2a4a04fc3270232 0x1b9c3c989c70202 0x23404384bb0f3a 0xb2408c81bf0d16)))) (q (q (q (w 0x23ac4708d290892 0xc9c04f8883118a 0x602033c0670b52 0x66204fc4d30156) (w 0x140c0d5848d082a 0x40654988bc8157 0x8a0c0c0d500cd 0xea44ab40ab8156)) (q (w 0x66626987050b02 0x1e740cc87930201 0x6fc03380dd0a82 0x2cc47041018302) (w 0x15040c081bf0202 0xbca033c06701ba 0x1e436841018016 0x9bc0a0835b0386))) (q (q (w 0xca419680eb020a 0xb0c25d86e70472 0x14543f6418192c6 0x204c033812306e2) (w 0x6ae033800f0002 0x1d820dec6f90651 0x1a440e1c5150da6 0x81e03383e70dee)) (q (w 0x8560ef81dd0285 0x1e743c982ed03a5 0x74c2308020842f 0xca410b879d0f26) (w 0x81c0df85a90472 0x19c0d584bb0dce 0x8410a81628043 0x10d403382070a62)))))))) (q (q (q (q (q (q (q (w 0x8610381c500ce 0xc9c248851511dd 0x137a0d5c02100ce 0x15042b5850d0b02) (w 0x1e743c988e101ba 0x6ac01083271a52 0xb42f8402180ce 0x68440d4067928e)) (q (w 0x6861f3873f0022 0x206a03dc07b0045 0x2ec464a41a38346 0x155430740d381a6) (w 0x31ec63741ab8ab6 0xc9c38a81d390fe 0x2372103c4bb0dce 0x1ec0508715036e))) (q (q (w 0xc9c10384550a82 0x1ee010879d0f26 0xa2c13b80b902d9 0xcb402680170416) (w 0x1a1c4998c6f0652 0x8c46d4404d8472 0xbb41b78c6f06da 0x1c7c026887b1086)) (q (w 0x37c16d416d8592 0x8e439d41b7827e 0xb24026871e842b 0x5b210bc5a9009b) (w 0x19142d48217118e 0x1bdc19381d30042 0x12ec37386d507ce 0x6fa0b6c79d1412)))) (q (q (q (w 0x19c25e40b38166 0x2cc45e811303d2 0x8419384550a82 0x1ee03d816d0167) (w 0x1ed4089c461001d 0x71438a876083a7 0x266c28a83eb0a7e 0x8403d816d068a)) (q (w 0x3ac07e80c680f7 0x5b634686e7037e 0x3ac08188df0141 0x8ce193838e843f) (w 0x8d603d854f01b9 0xbec45e82bd0295 0x15042c0836b042a 0x175406e8013116a))) (q (q (w 0x52e11a802100f6 0x52a10aca9310f5 0x1dd2059c2350166 0x2cc03d8021046a) (w 0x10604180408043 0x1ee3488967013d 0xacc0fa804b0c75 0x31bc5df844f0432)) (q (w 0x41407e836f06da 0x10ec0df89630dce 0x1c5416482ed0976 0x2094409880d103a) (w 0x220c369887e813f 0x230452786948167 0x52c00587608297 0x1b4c0108099013e))))) (q (q (q (q (w 0x70c0c486d3019a 0x145402040cd8312 0xddc14a877a8083 0x1c143b983130b16) (w 0x78c1f389630972 0x21fc17988750592 0x334004882f10ee 0xe44159844e8297)) (q (w 0x31c0a085a10c76 0x3f463781ab0412 0x1b9c3468a0901d6 0x6fc25d879d0876) (w 0x27c0a580c785da 0x52e06680210132 0x106004804101e1 0x27c063814b019a))) (q (q (w 0x3c606680210132 0x33407880c71105 0x27e0108099013e 0x27a066c80f1015) (w 0x66443a40f181aa 0x3a20a5c1bf1106 0x2efc60f40e9820a 0x1a7c0af818b11de)) (q (w 0x9ac07481cd03ea 0x16841ae85670416 0x11e431280db06d6 0x6ac30982030c1e) (w 0x1e74373868d1412 0x6fc2b285a90976 0x57e06e854105da 0x26404f80f10296)))) (q (q (q (w 0x104078414b8042 0x2640af40418296 0x104078809f0042 0x37b4260891c8083) (w 0x35c07581150ba6 0x26402b83270806 0x220c01080410a96 0x27c179866e813f)) (q (w 0x152c06e887f10ea 0x276a04fc0210082 0x152c017840301ae 0xafc1b6821c81af) (w 0x2664091884b047e 0xf8438240f18e2a 0x3c4460823f13aa 0x3c619380a10e2a))) (q (q (w 0x35c2a580dd0aca 0x84020809900ae 0x62204fc09f064e 0x84020854b01ba) (w 0x13fc1d0409f813e 0x104010809f01af 0x12e437381bc813f 0x16044d2414b8976)) (q (w 0x152c0a58705045e 0x269412b80328297 0x8420afc54b04ca 0x4f418f8a1104aa) (w 0x316410286e48313 0x42c088832d0ba6 0x15c117818901d6 0x57c04f81c50132)))))) (q (q (q (q (q (w 0x84020854b01ba 0x1ab40d641bd864e 0x88409e8cdd0216 0x6f466c8a270446) (w 0x27c0e2809900ae 0x1042a580dd02be 0x52a04cc3270042 0x27c0048099079e)) (q (w 0x12f2085c0410042 0x42c46281e90132 0x10401080d7013e 0x18f425285708083) (w 0x196204cc7cb076e 0x1cc019409f83ae 0x840208327158e 0x12545c8860e80e7))) (q (q (w 0x1e74504822905da 0x10401080730a82 0x1d8400587c480e7 0x1604550806b01af) (w 0xf9c3b985cd172e 0xb242f7410b8f1a 0x2e6c275843a8297 0xcc2c0814b1b92)) (q (w 0x6b61f38773064e 0x17340d682ed0451 0x840208cdd158e 0x25420dec3270142) (w 0x170c20c85970392 0x8842ee829f0066 0x42c0de81c3844e 0x1040108233064e)))) (q (q (q (w 0x1a74600410b80e6 0x8a417680a4837b 0x104010879d1412 0x80c0e040a58a82) (w 0x8405280a10452 0x282419380730216 0x6c2039c1db0f3a 0x164403e8cb502ae)) (q (w 0x1ce010804100e6 0x16040a5862d0359 0x33742e68ac70066 0xc9c1f38773037e) (w 0xc9c0e180410042 0x29603980210082 0x71a085cb9b0255 0x189430782ed0a16))) (q (q (w 0x150424a85970ca6 0x1cc052879d1412 0x336a095c0410042 0x6fc01081c70406) (w 0x183c05a85348297 0xd205ac79d1412 0x18942cc8ce50bba 0x42c0f484bd016a)) (q (w 0x1e74504812b0296 0x8402080a50a82 0x80a01ac073037e 0x29409588a9063a) (w 0x6fc010803510ea 0x141c05a403580e6 0x3ec5098541013e 0x32d40ab86530c4a))))) (q (q (q (q (w 0x6fc01a859100fa 0x8402080730012 0x34204829e806b 0x1ce2cb8470801b) (w 0x2b1c006863f0ca6 0xca006c4ff0a22 0x36006822100e6 0x2d2039c4ff0069)) (q (w 0x11c42cb86530c4a 0x342a080990142 0xc9c0108041006a 0x3601a851100e6) (w 0xc9c01088f70081 0x8e4637400d801a 0x184c18885348043 0x3f454c84b70336))) (q (q (w 0x8e43788585020a 0xefc43e887f026e 0xc9c43b887b13a2 0x28243c984bb0daa) (w 0x236a01ac00d0f3a 0xf9c37b88e3009a 0x3425d86e70daa 0x5040b688a68083)) (q (w 0x29240108a450092 0xbb40d5804104e2 0xc9c10381bf006a 0x282425d86e70daa) (w 0xfe42f440218f3a 0x10623a87a2806b 0x15407e85af028d 0x1c8431d8a4513f2)))) (q (q (q (w 0x11d47148dcb0a76 0x1563ce8a09037e 0x5d2024c20b0091 0x1ce0d087150a2a) (w 0x22ca04cc71511c5 0x2c050850b006a 0x1c54403851d0f8a 0x264138861b06e2)) (q (w 0x1c8425d86d5064e 0x201a01ac2ed0a76 0x48c1b887150a2a 0x1cc00680350133) (w 0x4b443940358452 0x27e43e814102ce 0x142c020c04110e5 0x3443e81bf038e))) (q (q (w 0x29427f8040814b 0x3401a81bf10fa 0x3f411885be8083 0x291454c836d06de) (w 0x292430d804b8096 0x1b5401280ed04e2 0x3a43ce8a090356 0x3425d86e705da)) (q (w 0x152052c2c9037e 0x1e7450488b1029e 0x12c4a14055837e 0x1541388a490c36) (w 0x1b5416480a509fe 0x3a43ce8a090356 0x3425d86e705da 0x5b4412404b837e))))))) (q (q (q (q (q (q (w 0x29140a0839101ea 0x12c4718a490c36 0x12402082ed0356 0x12ec36a80210aca) (w 0xd4006879d1412 0x6a418b87328043 0x8400683271092 0xd4147854c806b)) (q (w 0x22d42e68c8c8083 0x2cc025c17906d6 0x15643a887f0042 0x8436980411105) (w 0x10602a887f001a 0x342a680350145 0xddc14385e480ab 0x189418980a386d6))) (q (q (w 0x37044b184b90b16 0x21dc417888305e6 0x78c43f82c90012 0x3443a83e70f1e) (w 0x266a052c041037e 0x294059c5190b2e 0x10401081c700aa 0x11342d6827e80ab)) (q (w 0x29628e89cb0102 0x1dcc43f887d03a6 0x1c6c25d86d507ce 0x3402080550a76) (w 0x208402d82b48083 0x15641281bf1036 0xb2436f811d035d 0x6fc25d86d5064e)))) (q (q (q (w 0x464012804104e2 0xe444ec405b801a 0x16c46788dd0302 0x7140df802500aa) (w 0x10425d86d50232 0x3c202ac00d0002 0x23ac412806b01ae 0x159400080410e2a)) (q (w 0x8b42e7405b80aa 0x1ac435986bb0d6e 0x35e07e841a816b 0x2d4217843d03d9) (w 0x294043811d1172 0x8dc1b8836d06de 0x2a6438f89430462 0x6fc2b280490592))) (q (q (w 0x1b541f387730dee 0x1d8c29d871b0976 0x1260128271024a 0x8b42858c29116d) (w 0xdb41b786850e9a 0x1c7c05ac85311ae 0x1244778a990462 0x1bdc36a876304e2)) (q (w 0x1041f384bb024a 0x8402a85650002 0x126006805b004a 0x1d0c23683bb02b9) (w 0xb8417180e9949a 0x6fc1c882bf0a8a 0x3b625d868d0e0a 0x10bc33e80d70875))))) (q (q (q (q (w 0x8c41b6836f01af 0x19944b1808d010e 0x375c39780ed0546 0x233c475823f0a76) (w 0x6fc01280491096 0x104006805b0012 0x12601080550aca 0x15640d804b1049)) (q (w 0x375c61480911165 0x4943b1871511c6 0xd42a685410042 0xe5202dc00d0092) (w 0x151410682e30526 0x173420888b506d6 0x1bdc34687631592 0xf9c25d81250b3a))) (q (q (w 0x150402d802504e2 0x840068049006a 0x2fc03a40218082 0x8404c8040806b) (w 0x16e67780628093 0x14543e181df1009 0x145405287ac80c7 0x44c031871f06e2)) (q (w 0x1bdc29d871b0082 0x12ec36a83e70ee6 0x18e00680490042 0x4243f381dd100d) (w 0x20cc15140758106 0x14340318075149e 0x1240108041001a 0x10659685188043)))) (q (q (q (w 0x41a024c2f70aed 0x19f402e869909a6 0x48c4cc836f057a 0x1b9c194801d0002) (w 0x84176843b0976 0x18e0e28434803b 0x21ec1bb82391bf9 0x28203ac82f10ee)) (q (w 0x264c4db800b0236 0x8cc193807518de 0x12ec373812300d6 0x62c4cc82c3057e) (w 0x1ed4080805c80eb 0x142c0d3409990ea 0x18ec22380410142 0x82411b82ad0432))) (q (q (w 0xdb41768c6f0356 0xc9c03a85650132 0x259403582330bce 0x1b9c1f3878f0a76) (w 0xaf43ce8a090976 0x48c4cc82c3057e 0x10600685490042 0x20bc43b810f0fe9)) (q (w 0x1fbc05b801c80eb 0xdb46798a490ffe 0x136c270807506e2 0x5ec02e804709ca) (w 0x2594091800d0082 0x1b9c1f386f70a76 0xafc15e80210976 0x18ba00ec9990586)))))) (q (q (q (q (q (w 0x10643a87b50202 0x266193821b0045 0x307451289c70835 0x20ec45c88bf1326) (w 0x153404c80a10236 0x1b544cc800d064e 0x1041b684bb0dce 0x48c119806b003a)) (q (w 0xf945aa8ac88133 0x164c50f86010f86 0x2642e485190b9a 0x1ac119800d0082) (w 0x266415e81250ec6 0x106010812306d6 0xdc440281a506c1 0x2842e485cd00ea))) (q (q (w 0x18bc08d84db09c2 0xdac00e804102f6 0x1d8c15e82bf0586 0x266409189650dee) (w 0xc9c29d83e7024a 0x11ca00ec021001a 0x27140468c1d06da 0x2c05089c70836)) (q (w 0xc9c694885311ae 0x1f2416182bf11c2 0x28940668041858e 0x8cc19381af1a52) (w 0x1bdc51488e71106 0x1a3437386d507ce 0x1d6006801d0976 0x1ac2cf81910f91)))) (q (q (q (w 0x1d4010801d0133 0x220c1f386f7019a 0x274410a401d803a 0x1d600681bf018e) (w 0x19fc0cd82bf0cc9 0xcb418880b9020a 0x8e425c85890652 0x21d443d82f31b82)) (q (w 0xf9c3c7882f10ee 0x3b2052c4bb0dce 0x6fc0e281390302 0x8344b183e70f1e) (w 0x60445e40bf8c36 0x71405f84d31172 0x35a05fc025037e 0x35e00c80870462))) (q (q (w 0x250c3328843118e 0xe441b7836d13b2 0x12ec36a81bf017e 0x1d4052802504e2) (w 0x14ec3ce872f0f26 0x2411980210bce 0x3400e8025037e 0xf4c1468032814b)) (q (w 0x152404f89f518b2 0x27e010800d064e 0x8205fc85b0b61 0x150405f40f1830e) (w 0x103c019850b0b9a 0x3c457082d70706 0x37043da8581013e 0x21d444381c703d6))))) (q (q (q (q (w 0x240e28233064e 0x14ec3908025037e 0x4943b183e70f1e 0x74052800d0042) (w 0x134c0748dc0813f 0x7b205fc3e70f1e 0x86407686b509b2 0xb8417180bf1172)) (q (w 0xb1c15f82c3041a 0x940df89630c36 0x164c0248b24817f 0xe443328519045e) (w 0x1d8c2f3818b017e 0x941388565024a 0x3b424a8a0a8093 0xaf4106814d143e))) (q (q (w 0x258c30d8971017e 0x159401281bf0bce 0x1ffc3f780d6817f 0xdc41b689430cca) (w 0x23d405f839106de 0x27c13880c70092 0x6fc1198001014a 0x1b5429d872f004a)) (q (w 0x3400e80210976 0x34a40208a248093 0x1b9c36a8327035e 0x28a444184bb0d1a) (w 0x1a414b4041801a 0x103c23985610b9a 0x21c11880b50706 0x19943a280790032)))) (q (q (q (w 0x61c15e82d71286 0x12f40208565018e 0x28a44e088ef03d2 0x12444188d7118a) (w 0x13b436a868d0ec6 0x7401284bb024a 0x8cc010807d001a 0x8cc23087b48033)) (q (w 0x21c217401d8032 0x8e43688329011a 0x20144f087ff04e2 0x1ac00e880f0a2a) (w 0x1b9c1f386f70246 0x266416182bf0976 0xaf42bd800d0032 0x7601080191332))) (q (q (w 0x6bc16384610f91 0x239c25d86d50466 0x332020c00d0032 0xf9c37b80410132) (w 0x18c010801d1106 0xdda00cc0210032 0xc54360401d85ca 0x72020c8490352)) (q (w 0x167c19482910586 0x7625d86e70246 0x12613682bf1265 0x167c00e83730535) (w 0x842f389d10246 0x8e443b882f0c8a 0x1b54024879d0f26 0x21f443d80190976))))))))) (q (q (q (q (q (q (q (q (w 0xc9c2a68041001a 0x341a031c019001a 0x22c01140698726 0x1a42a4899a810f) (w 0xc9c031808b8b22 0x18e00c8021001a 0x18ec223850b115d 0x200c1b682ad184a)) (q (w 0x167c1048239046e 0x1bdc637880f0246 0x6ac25d86e707ce 0x18c3ce8a0905da) (w 0x34193854d0082 0x34193808b0032 0x1a2031c0190042 0x6400683270a92))) (q (q (w 0x1d40ce408b8042 0x266031879d0f26 0x1f4571807501b1 0x1e4c25d86e70042) (w 0x18c0df80190f3a 0x8421a809905da 0x15340208063038a 0x3600c800d064e)) (q (w 0x342c8899b0116 0x99a006c0210032 0xd4065401983e6 0x14ec39784bb0dce) (w 0xd61f381b28043 0x6841c6800d0109 0x1060d0800d1cae 0x18e41489b10cd1)))) (q (q (q (w 0x1ba203acaad1259 0x215c28a87f306e2 0x106020800d10d2 0x106020838d00e5) (w 0x18a039c2ff0f5d 0x208402081bf0106 0x1ca031c20f0002 0x160c1648063188e)) (q (w 0x1040df8c911042 0x25aa031c0011052 0x1040df881b1bf2 0xf72039c0011052) (w 0x1ce03980410106 0x13b4340898d0bd9 0x11341698063188e 0xe3400080730f5e))) (q (q (w 0x383c006804106ea 0x3402083750002 0x924553872680c7 0x38fc236868e80e7) (w 0x1cbc1e080cf0456 0x9a042c1bf0a76 0x3ac19f830b0632 0x28d451b8073010a)) (q (w 0xd2401c8aa5038a 0x153c00683750842 0x5bc24c4027844a 0x27bc30b8e3f07e6) (w 0x1b40138c3104e2 0x6745528009044a 0xebc01c84ed1482 0xdd42108349038a))))) (q (q (q (q (w 0x9e031800d0082 0x38544b0803b1365 0x2a94013810d01be 0x1041ba84210692) (w 0xd243608063001a 0x3402083750842 0x12ac3ab402780c6 0x1ce2fa87a9157a)) (q (w 0xdd403181c5004e 0x16a013c00d0082 0x25140f2853f0692 0x1041ba8063038a) (w 0x15045fa405b801a 0x1842042cc9d067e 0x8bc54c82690bb6 0x141471f8475010a))) (q (q (w 0x240e28655076e 0x2824276898d0692 0xdd41a381bf0f3a 0x18c2b48027001a) (w 0x16c0208aa50842 0xf6c2828e3e810b 0x160422b84491036 0x3ac19e857d0592)) (q (w 0x6745528225010a 0xd1c1e9853b134e 0x15a4013800d06ea 0x24210805b00c6) (w 0x2a940e281270082 0x18c00683750692 0xc2a042c0410842 0x45c01b833f0682)))) (q (q (q (w 0xdd40e28007048a 0x2b42bf408b801a 0x214618854904e2 0x26341a3808b07a6) (w 0x16c013800909da 0xd242b4819d154a 0x3402083750842 0xdd421080e100c6)) (q (w 0x1cc0208063001a 0xdd403181c500b6 0xbf2013c00d0082 0x104013805b801a) (w 0x181c5d78c94804f 0xdc08b834107c6 0x206c006881100c2 0x4414802703fa))) (q (q (w 0x9c12e81868083 0x18bc40d40418082 0x1454030c81b0b7a 0x182020c0010082) (w 0x1040fd800103fe 0x403587ae8083 0x80437e40418082 0xd43f640619036)) (q (w 0x10600088130082 0x9c3888029004d 0x42000c0410002 0x4600884ff0426) (w 0x179c06e80d11045 0x20344098645004e 0x4943b18821103a 0x4404380418a9e)))))) (q (q (q (q (q (w 0x2031c0270002 0x17ca020c0110082 0xb541f785d9092a 0x89c2f081e1083a) (w 0x204c000802701b2 0x614410851f0f5e 0x13b438c81251386 0x1dd2031c01100c6)) (q (w 0x44031881b0082 0xa92020c001004e 0x10401380d903c2 0xa2000c0110002) (w 0x40e28a1b04ce 0x203c3f94001804e 0x344c4f7885d0a16 0x1bdc520892510ce))) (q (q (w 0x215c43283e709da 0xe342a78027001a 0x45405340118002 0x21b4120885e8083) (w 0x1ae43e94063801a 0x18c00580410fe6 0x215c1f386f70a0e 0xe340088001001a)) (q (w 0x112c30a40418002 0x3442f886d0f66 0x1060008041071a 0x112c1b581590a71) (w 0x2c3d983970102 0x1bdc38c87f300c6 0x21741f384ed006a 0x4006885710be)))) (q (q (q (w 0xe3402080270022 0x6cc3f940118002 0x18e28a804187ce 0x41c6800d10ae) (w 0x400682fd0022 0x104414982fa8023 0x344c564807f0b72 0x1f7c06e89d310ce)) (q (w 0x13b437b8a410086 0x19142f3854f07ce 0x2184415885700b6 0x3401380110002) (w 0xa9c54385f680e7 0x17ec1238549054a 0xc842c88bf717ae 0xc8c0138d6b15a2))) (q (q (w 0x9c00880730b22 0x654274863880e7 0x18dc4fa813d01ca 0x7bc0138093006e) (w 0x14da03fc0010222 0x16c03f87b30896 0x44000801910be 0x16e039800d004e)) (q (w 0xee4040844b0809 0x2c09084c90f66 0x1fe006885f030a 0x2a46fa81671309) (w 0x1ecc032841d0a9e 0x1fc25884d503ce 0x14003805b0fa6 0x64006885f00e6))))) (q (q (q (q (w 0xe340088001004e 0xdd442b80410002 0x16000838d001a 0xae448980150b75) (w 0xb3c225851d06da 0x1ecc1cb8081058e 0x1a5c37b886d10c2 0x1e25d86d507ce)) (q (w 0x1cfc003800b02b5 0x217c436885707ce 0x18ba003c001001a 0x217c02c800b9346) (w 0x3401a88568023 0x3400387f3002b 0xe34006885700c6 0x400682fd0002))) (q (q (w 0x251c51e8012800f 0xdd42f385d5037a 0x1c0028027001a 0x22d418b81a88027) (w 0x16742e685411092 0xfe40028007145e 0x4c689800d10ce 0x16006850b10ba)) (q (w 0x143f983750029 0x329c30e4005801a 0x41c68004800f 0x2002c3530003) (w 0x9ec000400d86f6 0x5639e80008027 0x200cc1710001 0xe24000402786d2)))) (q (q (q (w 0x1061c58000806b 0x202dc3650001 0xdfc00040638606 0x1fe002897c80e7) (w 0x2040c8450001 0x239400040858e72 0x22e0028376810f 0x2049c00502c1)) (q (w 0x32a400040998f12 0x2965a78000813f 0x2054c5250001 0x14178400182fe) (w 0x1460028050815b 0x28a05ac0050e59 0x1400e40a3800a 0x2ec4e98612800b))) (q (q (w 0x6e200ec0f90172 0x20844148df909a6 0x266441440b9904a 0x2fe571885e8177) (w 0x25d41948bf10875 0x1440c940c78f3a 0x1340a140518766 0xdd40ea81d903a2)) (q (w 0x32c02688208197 0x1e7437b898d12ea 0x1361ba83e709da 0x142065c2e1004d) (w 0x212c29d89a7112a 0x1c5446e8869104a 0xdcc0cd40cd8b52 0x48c161801d01fe))))))) (q (q (q (q (q (q (w 0x6c002859f02fa 0x238c09282c11446 0x21a446e8c7b019a 0x1c5442588cf104a) (w 0x1bdc10b8568800b 0x25d4276898d07ce 0xdd400780390f3a 0x149c09986ec819b)) (q (w 0x38a406680250582 0x8e42148e3f08ea 0x3c55280390a16 0x15a41ba81bf0012) (w 0x264a012c1251446 0x72c698823902c6 0x25d41ba81bf03b2 0x9400240cd8f3a))) (q (q (w 0x175402d88c2800b 0x96002854f1472 0x1d64314858d0c95 0x18bc2158c2d09c2) (w 0x16cc2db814300a6 0x64c2e6801d01e6 0xac415688c30766 0x266446d836b057e)) (q (w 0x8dc1188c75072e 0x269c1048d290472 0xf9c3c786f70a76 0x1e7450484ed1482) (w 0x33e04786d080b7 0xb0c29385570335 0x1a1c028801d01fe 0x282429d89a70766)))) (q (q (q (w 0x82c3ce89751bfa 0x346157859e80a3 0xaea028c0cf00a2 0x309407f819b0826) (w 0x2664125832d05de 0x238446d870d0652 0x37f40288843118e 0x26342f3807d00b6)) (q (w 0x16e3ce897509da 0x27fc2e6806f1185 0x2412067c3e70dee 0x2b430740d7855a) (w 0x66c00186290db2 0xabc1d9801d003e 0x1e7450483e70dee 0x15bc43382731056))) (q (q (w 0x218406b856b0b12 0x13b449389d30976 0x219c067859f10ca 0x16e02d886510da) (w 0xdac056c2690195 0x48c11c80cf0652 0x16c41088111046 0x14012879d12ea)) (q (w 0x167c15e8a04804b 0x14202dcbb3092a 0x18c43f140cb8472 0x1f4065870d0ca2) (w 0x10441928b3a8197 0xaec4ff859d0476 0x38a067c4ed131a 0xab4160858f078a))))) (q (q (q (q (w 0x1c416182bf019e 0x2444047859f016e 0x21944e9886708d2 0x19142f380cb1056) (w 0x280a065c4ed124e 0x16c065881100fa 0x142a780250c8a 0x148c0378026804b)) (q (w 0x7440a9405b8aa6 0x13ba037ce1f0396 0x25d40df83750206 0x94002806f0f3a) (w 0x206c0fe809680df 0x20a404a87cd0332 0x1e744ba8375037e 0x153c05280d91042))) (q (q (w 0x25e2958822812b 0xdd40378821012a 0x160028025037e 0x194c19680eb0b45) (w 0x282012c63f0446 0x25d411c80251a62 0x2c1446e40258f3a 0x1bdc0028491004a)) (q (w 0x2c14412402587ce 0x961f386f7004a 0x94037c71510d1 0x25611c8664804b) (w 0x296276898d056d 0x9400285d50379 0x1894231813a8197 0x67c06d81f9176a)))) (q (q (q (w 0x23840068a390baa 0x14111854f0196 0x3e425740cb804a 0x9a415e8094819f) (w 0x32c0068a39033e 0x32e01280050a9e 0x9a415e8ad3056d 0x26340068a39033e)) (q (w 0x142a780cb09da 0x8c40f84025804a 0xae41d9826d04e6 0x23c276898d014a) (w 0xac406784128197 0x210c18680ca819f 0x22c1cb40cb918e 0xecc0c9842b028a))) (q (q (w 0x307416182bf019e 0x208446d80cb184a 0x141868843118e 0xf9c37b853b134e) (w 0x32e012879d12ea 0x9a401382e10651 0x8e43ce8975012a 0x7c0cd4095801a)) (q (w 0xca4196801b05de 0x203440e88230582 0x8e404a82c300a2 0x25d4002830d0196) (w 0xfea028c0250f3a 0xecc139826d003a 0x13b44c680a50572 0xc34569879d1412)))))) (q (q (q (q (q (w 0x219c408886510c2 0xfec00f856e812b 0x64c00e807103ea 0x249c29d89a70766) (w 0x763ce8a0909da 0xac4157801b0add 0x25415f8c25003a 0x219440889d310ce)) (q (w 0x249c028882b10c2 0x14186802509da 0xa428a80c8800b 0x15a2012c005003b) (w 0x142d48025009a 0x140668820804b 0x25c0668004809b 0xdd4012804d037e))) (q (q (w 0x11a44084005800a 0x13629e8004804b 0x1bdc58286911049 0xb02026c04d07ce) (w 0x8e4068801b8036 0xbbc00f81f480a3 0xae46128329065a 0x1b9c36a8dfd00a2)) (q (w 0xb0400d82730976 0x203440e88230472 0x134002853d1042 0x6e0028141004a) (w 0x13241dc86db09b9 0x1bdc0358b0502d6 0x3ac29d871b07ce 0x961d981030142)))) (q (q (q (w 0x14c616830d00b5 0x17242e685b30b6e 0x15dc1cb859506d6 0x50403e822f055a) (w 0x13616182bf057a 0x1dac39181730181 0x30b42ad83a5074e 0x9cc0cd842b0006)) (q (w 0xb0c02682bb1bfa 0x942f3859f057e 0x1b9c1f386f70a92 0x4943b1879d1412) (w 0x1b5407b80ff01f2 0x40c25d89310326 0x11c02e40038766 0xaf43e18083117e))) (q (q (w 0x1f941cd88e700d6 0x3cc00183e70dee 0x942a480690766 0xe1c001c01b011e) (w 0x63c6c28c94804b 0xab42bb85b70b2a 0x17344118549045e 0x63a023c2bd0b92)) (q (w 0x66c00f8335014e 0x11c15d832905de 0x207428c87ed06e6 0x1c6c25d86e70daa) (w 0x208c09287630a76 0xaf41d582c300fa 0x18200fc0eb06d6 0x7c40b877f0236))))) (q (q (q (q (w 0x2ec15e8a1f0246 0x31d43d7854900d2 0xf9c37b807d1406 0x7e012801b0006) (w 0x1b9c00f80470659 0xdac09287630976 0x2ec15e8a1f0246 0x31d43d7854900d2)) (q (w 0xf9c37b807d1406 0x7e012801b0006 0x3094177804f0b6d 0x37f419485cd002e) (w 0xac415785c9065a 0x48c05d836b057a 0x20342a4801b00d2 0x1d8c25d86e7103a))) (q (q (w 0x7c0018823024a 0x1b32001c003070e 0x13241dc86db1832 0x20c08d885e802f) (w 0x3ac00b80a11a42 0x1c6c03587b30766 0x6c034886d0a76 0xc43388110a92)) (q (w 0xc569800300de 0xe1c00bc0d50007 0x963448426803f 0x19d44598507014d) (w 0x23ac0b583011546 0x28416482c7119e 0x3ac081859f01ee 0x12ec1d9873f0daa)))) (q (q (q (w 0x5c00f801b07ce 0x13609a80a0808f 0x11e00f808f008d 0x2a46e48013004d) (w 0x2e6c5fb84c70c0a 0x64c16481410fce 0x24c407580f30b3e 0x7c00184bb0766)) (q (w 0x134023801b002e 0x4e00f808f003e 0x217c2e383f312b1 0x2eb40de80890f66) (w 0x17546558065049e 0x2044001871510d2 0x309a00bc01b0026 0x360c6d9809d001a))) (q (q (w 0xc037808104ba 0xe00980170036 0x11d45d18b1515a1 0x5e03587b28027) (w 0x5540fb845f0cbd 0x34399401b816e 0xe01a8002801b 0x10ec05281410159)) (q (w 0x2a9403f8d3312ee 0x14ec4d38103001e 0x15a40ec82c9037e 0xa00fc00306ea) (w 0x2c3c0da4027839e 0x22942da40478786 0x133c20a82b512f6 0x10a40098047093a)))))))) (q (q (q (q (q (w 0x1c8450481510456 0x1e744c784750eca 0x1cd401381690a76 0x2400f8493011e) (w 0xc0df83750206 0x50409780028027 0x4e01a8013000a 0x28ec16e825319c9)) (q (w 0xbbc073401f8162 0x184c0ae833307b2 0x15041dc83d30c1a 0x11d412380330afa) (w 0x282429d872f0e36 0x1b40db40338f3a 0x11e0e28d4f0162 0x11d40048ba11ac1))) (q (q (w 0x1e7450480131032 0x11a026c003037e 0xcc110834d0076 0x251440e880d0012) (w 0x1e440c8421154a 0x1b5448a808d009a 0x160429d871b0976 0x9c16481bf08ae)) (q (w 0x206c41283751bf2 0x34a019c0130006 0x196c16e801f0062 0x13401980370162) (w 0x10845528945038a 0x12ec36a891500f2 0x115c2c0853b0e36 0x206c6fc8003004e)))) (q (q (q (w 0x7e00988250592 0x6fc00f896b1051 0x4c40d8df90006 0x25bc40c401f806a) (w 0x660df81410032 0x2a9400c80350009 0x1600f80130006 0x16002801d0005)) (q (w 0x14543d4807500ed 0x1040098003000a 0x1234002c0230007 0xc0554013898e) (w 0x1a9437b80248033 0x4c200ec70f011e 0x23c213401f8006 0x206c2de866e804b))) (q (q (w 0xd9c2cb8400804f 0x15a018cac706be 0x2172019c0031222 0xde28a87f30292) (w 0xc48880eb0025 0x4c3bf89108027 0x18ba01dc4210027 0x11e00186e30b7a)) (q (w 0x11c02a80270001 0xec40d84210006 0x31c15f80b4804f 0x3bc0218123053a) (w 0x9c4108239073a 0x207440684210006 0xec3e688111036 0x1f408d8a02804f))))) (q (q (w 0x9c0508715104a 0x108401d881b1022 0x9c1ee8012804f 0x1dd401088288027) (w 0x8449588208043 0x20943ba88291362 0xc00f80a10e2a 0x4c1ee88110f9a)) (w 0x4e0208035004e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131955824672880),(1,115),(2,1786071),(3,9187496482084272357490),(4,1761313),(5,74961665921322413036322848),(6,136905305702581),(7,15100788769),(8,74961665943840412314026016),(9,152),(10,98415552807026),(11,100065222246432),(12,9150670557278187028695),(13,136129065503736493431120983146534126411782),(14,1085496704960290838),(15,1843415),(17,14631493746),(18,26390426804246),(20,132506184826913),(21,1040455773099180175),(22,136901345615986),(23,1058472920454586482),(24,616565172479435432344128241778),(25,1058472916628537366),(26,183),(27,1013429775140044831),(28,1035951070201561121),(30,299615645240526341752062468123),(31,1504258905356886023),(32,159),(34,136905372688498),(36,1360145918250639405),(37,1121458986962133024),(43,1058472916629209118),(44,986406528108871734),(47,70427492918818678030581896),(49,12013690994),(51,1121525510368862322),(55,131953609588768),(56,58830448975883),(57,1548461),(61,72846488553396638080229408),(62,16174653495),(65,15100747921),(66,129207314825355),(67,15168086130),(69,30225396227354094496661532),(72,136904701599858),(73,27202085446041802861789190),(76,15235260584),(77,118207768846450),(79,15772434605),(80,14362787926),(81,4949502225235714636993796780605468),(87,1085496718316486770),(89,136904701091954),(90,282280554353289553171869614098),(92,74962256289177171640639518),(93,1116979572227964958),(95,93700015981186697497296927),(97,7896026205551422775430),(98,8892389116447519326322),(108,1121528809910419486),(141,66526963752992),(143,3210003715041821712398),(146,416),(148,3209981187697836023822),(175,74962256311735307656568946),(178,596756922666741252741562548256),(187,72846304013949990973390962),(193,72845713686578695378837536),(196,74960116183138948078551176),(198,41210936229538909918150507829535121522),(201,1288047087694594062),(203,120410952900755),(209,1080987066474692638),(221,481941791085092878),(223,704545),(264,98967590600871),(271,8080493622092819062807),(327,136904701649010),(346,1117015863494377505),(410,183623408467982),(442,12214255649),(451,131951998795806),(459,21475328032),(463,1121520566727778418),(473,17594266599438),(475,14228750536),(490,1121495274805854322),(499,413),(500,4464621029226359480375),(507,289711822990003856170797113378),(539,2029367045683685801998),(541,3691397142),(554,1121525514999611506),(576,1085497266796888209),(582,120410953375858),(584,1117024664419745824),(586,1794248),(596,8265109703064537874528),(604,8121122904),(607,1017933926738837618),(630,424),(653,170434436587575),(662,391843407506702367),(669,428),(677,129208120270962),(678,15705358563),(696,9187577554025263587538),(697,36574175471421786637598734),(716,1121530463137374361),(719,393248),(760,136901278662770),(766,29319698112917294823981070),(793,16712114290),(806,206716307144792),(821,47832447057951),(825,136903291977842),(870,183623408467999),(881,136905372786802),(898,8121024600),(900,711649014735487006),(903,157232310509590),(906,925728),(908,3481935),(911,21475762236),(922,30238918754318),(945,3416427),(952,124259244089458),(962,1058473471284658290),(968,247718872374042646),(974,420),(981,15168348274),(1060,136904365719666),(1063,120410952753266),(1097,1099002568590942322),(1098,131951999451151),(1114,136905036890226),(1135,120410952876146),(1149,9150621011627119288416),(1156,3449209),(1160,2147737622),(1163,436896997509955606),(1164,508960086354550806),(1186,123155906691105),(1188,468430991934283807),(1198,127004733890631),(1210,3449143),(1211,157232243359766),(1212,109416051798313061766135850),(1221,9187496482084272898162),(1222,3481903),(1225,1035951071812124711),(1229,16712007794),(1233,9150593984536427307062),(1234,1058473471284396146),(1235,3514655),(1252,118211795402866),(1259,16711491698),(1278,1080987066475348001),(1293,10604478497),(1376,1080963972637270070),(1385,100066161770511),(1411,968356389364252686),(1452,1085496717980950733),(1453,14429634631),(1462,127008761258150),(1560,1053965468711075873),(1597,1080990366620844071),(1670,1008926170479853643),(1676,1008905284121591904),(1688,1396163716931960863),(1689,123155906297871),(1760,1693419987324903511),(1781,1085496712611577990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x175440d807b1051 0xd41cf80308043 0x52013c0030a96 0x123425f802f010a) (w 0x17f200ac0030a96 0x21a45698ac1007a 0x40c42f886d1346 0x9643c283b90066)) (q (w 0x21c24a8b6d0422 0xc2a58057013e 0xeda00ac0150142 0x152c2818b59018a) (w 0xd401380150006 0x2642ee88b4802b 0xc01689d70be2 0x9e00184550026))) (q (q (w 0x3ac25489190e11 0x237c0cb8001010a 0xc009884f091a 0x225463d8128805b) (w 0xd4013402f904a 0x40c16480248063 0x2e440d40338142 0xb4050802f0066)) (q (w 0x282016c031002a 0x2b4c1648ac10ae6 0x164436886910ca 0x54001802d10be) (w 0x213c6f5402d8062 0xc246809b010a 0xfdc326402f8026 0x134c08f8dc1004a)))) (q (q (q (w 0x23c39a891711c2 0x40c38786a91212 0x9411c8790804b 0xbc2f380a10206) (w 0x9600a8031005a 0x40c01289930f21 0x54016802f0142 0xb401780a10042)) (q (w 0x12043d940158062 0x140c2cf82bd058e 0xd401680150baa 0x9633580a0802b) (w 0xc412800110d2 0x2ba016c0350e2a 0x40c00e402f8006 0x74005885e803b))) (q (q (w 0x9c01780190142 0x282005c02d002a 0xbc00580210032 0xd40168015004e) (w 0x9200ac4ff0017 0x5401b8015000a 0x9c05d40158016 0x4c04187af058e)) (q (w 0x2e01a80150016 0x56009800300cd 0x2694015805f0319 0x66001854b0026) (w 0x9540c480c3027d 0x21c68c80190486 0x4c2a5815f013e 0x544a28009038a))))) (q (q (q (q (w 0xc0058a1b0052 0xe447d89488033 0x6fc1ba81d90032 0x286c01489fd002a) (w 0x134c1f440198016 0x6402b881b1042 0x5415a802913fa 0x6fc1ba80031436)) (q (w 0x286c01a85150016 0xc048400b8016 0x2124170852c802b 0x224c050854d0006) (w 0x542a680030c66 0x12c42f40158016 0x11200cc8690006 0x5600a80190006))) (q (q (w 0x28417081030875 0x1eac25285710ce6 0x10944cd8597076e 0x16641ea8073116a) (w 0xc009800d0c66 0xc371400d8016 0x1a006c00d0033 0xc42480630046)) (q (w 0x3400ec54d000f 0x12a006c00b002a 0x6600c88690006 0x860508ad30375) (w 0x3442f80190039 0x362006c00b002a 0x3440881a300fa 0x1c540008024801b)))) (q (q (q (w 0x1252000c06f0006 0x9400ac00302ee 0xfe458340198002 0x60c47388b7011e) (w 0xc07589c9003b 0x34345ad83348047 0x3ac01188bf1a66 0x3427687191222)) (q (w 0x9400080190016 0xc02c81648033 0x592011c0190002 0xc00c8023000a) (w 0x23c21b40018002 0x153400184bf05c2 0x4001821f0016 0xc0084019804a))) (q (q (w 0x72008c00d0032 0x6607580030ee2 0xca41cb824b0169 0x22f44c98d190092) (w 0x6445c883b117e 0x244424880f900fa 0x1e744ba83e70dee 0xc04384ed131a)) (q (w 0x400580250a9a 0x6a00cc011001a 0x64c1d983f9007e 0x1c64430882b15a6) (w 0x217443384b109da 0x14ec4d3802110ca 0x217c433885d10ca 0x44000800b0032)))))) (q (q (q (q (w 0x237c28d88208003 0x25d408d80a1002a 0x204400183870f3a 0x1405040119052) (w 0x206c41480110236 0x601a800d0002 0x145c059854d1315 0x286c00480030a16)) (q (w 0x1b32002c0010016 0x24c1fe807112ba 0x13b438c8977017a 0x34c411782371326) (w 0x139c0ec883b017e 0x40c50d818b1862 0x14ec4d3879d12ea 0x40df83750016))) (q (q (w 0xa5413689788013 0x1bdc38f830f0116 0x3641d88b907ce 0x8c4006802913f9) (w 0x30c40ec80bf1a62 0x4943b18a1b0316 0xdd4005879d12ea 0x260048001037e)) (q (w 0x1c7c2c583130145 0x203450d818b13fa 0x18941f386f7103a 0x134c00587050972) (w 0x1415a80091036 0x40148001037e 0xc1474001806a 0x9400f80008007)))) (q (w 0x40098083002e 0x153427f8006800b 0x1ebc16380bb0006 0x2c0098083000a) (w 0xd4000800f0002 0x82 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  intro h23 h28 h32 h39 h55 h59 h61 h95 h96 h97 h108 h110 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,Z821,Z1886,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z4062,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,(R Z1070 u87 87),Z2089,Z3325⟩,⟨Z530,Z1277,(R u110 Z2359 110),Z3619⟩,⟨Z666,(R u126 Z1536 126),Z2647,Z3837⟩⟩,⟨⟨⟨Z113,Z3975,Z113,Z113⟩,(R u82 Z906 82),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z377,Z4119,Z377,Z377⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3452⟩,⟨Z556,(R u82 Z1329 82),(R u63 (R u39 Z2390 39) 63),Z3697⟩,⟨(R u110 Z717 110),(R u34 (R u1 Z1668 1) 34),Z2693,Z3882⟩⟩,⟨⟨⟨Z187,Z4003,Z187,Z187⟩,Z952,(R u39 Z2013 39),(R u126 Z3010 126)⟩,⟨⟨(R u1 Z426 1),Z4137,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u23 Z1186 23),Z2211,Z3496⟩,⟨Z618,Z1423,Z2488,Z3760⟩,⟨(R u95 Z767 95),(R u39 Z1763 39),(R (R Z2747 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4042,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1010 82),Z2055,(R u126 (R u110 Z3223 110) 126)⟩,⟨⟨Z489,Z4156,Z489,Z489⟩,Z1235,Z2240,Z3575⟩,⟨Z643,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨Z792,(R u34 Z1811 34),(R u126 Z2794 126),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1900 u97 97) u103 103),Z2921⟩,⟨⟨(R u23 Z317 23),Z4085,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u18 Z1077 18),Z2096,Z3335⟩,⟨Z536,Z1285,(R u110 Z2364 110),Z3639⟩,⟨Z670,(R u127 (R u95 Z1592 95) 127),Z2656,Z3848⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3979,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z912 82),(R u98 Z1950 98),Z2969⟩,⟨⟨Z400,Z4124,Z400,Z400⟩,(R u82 Z1121 82),(R u98 Z2152 98),Z3463⟩,⟨Z562,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 Z2398 63),Z3716⟩,⟨Z726,(R u34 (R Z1729 u2 2) 34),Z2700,Z3886⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,(R Z966 u87 87),(R u39 Z2019 39),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 (R u23 Z1191 23) 32),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3531⟩,⟨Z622,Z1430,Z2513,Z3765⟩,⟨Z779,Z1770,(R Z2751 u125 125),Z3916⟩⟩,⟨⟨⟨Z247,Z4046,Z247,Z247⟩,Z1023,(R Z2059 u103 103),(R u63 Z3269 63)⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1245,Z2289,Z3589⟩,⟨Z650,(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3809⟩,⟨(R u32 Z796 32),(R u98 Z1829 98),Z2872,Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3964,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z328,Z4095,Z328,Z328⟩,(R u18 Z1087 18),Z2106,Z3349⟩,⟨Z543,(R u18 Z1297 18),(R u126 (R u110 Z2369 110) 126),Z3668⟩,⟨(R Z697 u46 46),(R u32 Z1620 32),Z2678,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u23 Z922 23),(R u39 Z1971 39),(R Z2991 u62 62)⟩,⟨⟨Z404,Z4128,Z404,Z404⟩,(R u23 Z1135 23),Z2170,Z3469⟩,⟨Z597,(R u95 Z1368 95),Z2435,Z3733⟩,⟨Z746,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4012,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z983 18),Z2026,Z3112⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1200 32),Z2228,Z3540⟩,⟨Z631,(R Z1442 u96 96),(R Z2539 u97 97),Z3787⟩,⟨(R u32 Z783 32),Z1792,(R Z2778 u62 62),Z3921⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,(R u23 Z1038 23),Z2070,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z517,Z1256,(R (R Z2300 u46 46) u61 61),Z3596⟩,⟨Z654,(R u32 Z1503 32),Z2623,Z3823⟩,⟨Z805,(R Z1850 u108 108),(R Z2883 u55 55),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3971,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R Z900 u2 2) 18),(R u110 (R u98 Z1936 98) 110),Z2948⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4115,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,(R u82 Z1103 82),(R Z2114 u97 97),Z3422⟩,⟨Z547,(R u82 Z1322 82),(R u126 (R u110 Z2375 110) 126),Z3684⟩,⟨(R u110 Z706 110),(R u32 (R Z1630 u31 31) 32),Z2682,Z3868⟩⟩,⟨⟨⟨Z176,Z3998,Z176,Z176⟩,(R u23 Z935 23),(R (R u39 Z1982 39) u55 55),(R u126 Z2997 126)⟩,⟨⟨(R u1 Z420 1),Z4133,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2191 u59 59),Z3489⟩,⟨(R Z614 u108 108),(R u95 Z1373 95),(R Z2459 u46 46),Z3739⟩,⟨(R Z750 u31 31),Z1746,(R (R Z2726 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4036,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1000 82),Z2051,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z460,Z4150,Z460,Z460⟩,(R (R Z1229 u87 87) u96 96),Z2233,Z3559⟩,⟨Z637,Z1455,(R u34 (R u18 Z2560 18) 34),Z3793⟩,⟨(R u32 Z787 32),Z1799,Z2783,Z3929⟩⟩,⟨⟨⟨Z300,Z4058,Z300,Z300⟩,Z1057,Z2080,Z3319⟩,⟨Z524,Z1267,(R (R Z2328 u111 111) u125 125),Z3615⟩,⟨Z659,Z1532,(R Z2643 u119 119),Z3830⟩,⟨Z812,(R u39 Z1866 39),Z2904,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3955,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z824 u96 96),Z1888,(R Z2911 u128 128)⟩,⟨⟨(R u23 Z314 23),Z4063,(R u23 Z314 23),(R u23 Z314 23)⟩,(R Z1071 u87 87),Z2091,Z3327⟩,⟨Z531,Z1280,(R u126 (R u110 Z2361 110) 126),Z3620⟩,⟨Z667,(R u126 Z1545 126),Z2652,Z3840⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3976,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z907 82),(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z378,Z4120,Z378,Z378⟩,(R u82 Z1114 82),(R u34 Z2131 34),Z3456⟩,⟨Z557,(R u82 Z1331 82),(R u63 Z2392 63),Z3703⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),Z2696,Z3883⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4005,(R Z188 u66 66),(R Z188 u66 66)⟩,Z953,(R u39 Z2014 39),Z3015⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 (R u23 Z1187 23) 32),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3500⟩,⟨Z619,Z1424,Z2499,Z3762⟩,⟨(R Z772 u111 111),(R u39 Z1764 39),(R (R Z2748 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4043,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1011 82),Z2056,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,Z1236,Z2241,Z3577⟩,⟨Z645,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R u32 Z793 32),(R u34 Z1814 34),Z2795,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1901 u97 97) u103 103),Z2922⟩,⟨⟨(R u39 Z318 39),Z4088,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u18 Z1081 18),Z2097,Z3337⟩,⟨Z539,Z1286,(R u126 (R u110 Z2365 110) 126),Z3641⟩,⟨Z671,(R u127 (R u95 Z1595 95) 127),Z2665,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z914 82),(R u39 Z1959 39),Z2975⟩,⟨⟨Z401,Z4125,Z401,Z401⟩,Z1126,(R u110 (R u98 Z2160 98) 110),Z3464⟩,⟨Z564,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 (R u39 Z2399 39) 63),Z3719⟩,⟨Z729,(R u98 Z1735 98),Z2707,Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4009,(R u1 Z205 1),(R u1 Z205 1)⟩,Z970,(R u39 Z2020 39),(R (R Z3093 u28 28) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u23 Z1192 23),(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨Z625,Z1436,Z2525,Z3773⟩,⟨(R u32 Z780 32),Z1780,(R (R Z2752 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4047,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u23 Z1025 23),(R Z2060 u103 103),(R u63 Z3270 63)⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,Z1247,Z2294,Z3591⟩,⟨Z651,Z1500,(R (R Z2616 u55 55) u59 59),Z3810⟩,⟨(R u32 Z797 32),(R u98 Z1837 98),Z2878,Z3938⟩⟩⟩,⟨⟨⟨⟨Z88,Z3965,Z88,Z88⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z331,Z4097,Z331,Z331⟩,(R u18 Z1089 18),Z2109,Z3357⟩,⟨Z544,(R u18 Z1306 18),(R u110 Z2370 110),Z3680⟩,⟨(R u110 Z701 110),(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2679,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z924 23),(R u39 Z1973 39),(R u126 Z2992 126)⟩,⟨⟨Z405,Z4129,Z405,Z405⟩,(R u23 Z1141 23),Z2174,Z3471⟩,⟨Z599,Z1369,Z2453,Z3735⟩,⟨(R Z747 u31 31),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4013,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z997 82),Z2028,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1202 32),Z2229,Z3542⟩,⟨Z632,Z1447,Z2541,Z3789⟩,⟨Z784,(R (R Z1794 u97 97) u103 103),(R Z2779 u62 62),Z3923⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,(R u23 Z1039 23),Z2074,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z518,Z1259,(R Z2302 u61 61),Z3602⟩,⟨Z656,(R u32 Z1512 32),Z2630,Z3826⟩,⟨Z807,Z1852,(R Z2884 u55 55),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3972,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z901 82),(R u98 Z1937 98),Z2958⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4116,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,(R u82 Z1107 82),(R Z2115 u97 97),Z3424⟩,⟨Z548,(R u82 Z1323 82),(R u110 Z2377 110),Z3686⟩,⟨(R u110 Z707 110),(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2690,Z3875⟩⟩,⟨⟨⟨Z184,Z3999,Z184,Z184⟩,(R u23 Z936 23),(R (R u39 Z1983 39) u55 55),(R u126 Z2998 126)⟩,⟨⟨(R u1 Z421 1),Z4134,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2193 u59 59),Z3491⟩,⟨(R Z615 u108 108),(R u95 Z1379 95),Z2460,Z3741⟩,⟨(R u95 Z753 95),(R u39 Z1751 39),Z2733,Z3909⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4039,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1007 82),Z2052,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z472,Z4153,Z472,Z472⟩,(R (R Z1230 u87 87) u96 96),Z2235,Z3560⟩,⟨Z638,Z1464,(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨Z788,(R u34 Z1800 34),(R u126 Z2787 126),Z3930⟩⟩,⟨⟨⟨Z305,Z4059,Z305,Z305⟩,Z1058,Z2083,Z3321⟩,⟨Z525,Z1268,(R u110 Z2356 110),Z3616⟩,⟨Z660,(R u126 Z1533 126),(R Z2644 u123 123),Z3831⟩,⟨Z814,(R u39 Z1867 39),(R (R Z2906 u119 119) u128 128),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3956,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z826 u96 96),Z1898,Z2912⟩,⟨⟨(R u39 Z315 39),Z4081,(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1072 u87 87),Z2093,Z3328⟩,⟨Z532,Z1282,(R u110 Z2362 110),Z3632⟩,⟨Z668,(R u126 Z1546 126),Z2654,Z3841⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3977,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z909 82),(R u110 (R u98 Z1948 98) 110),Z2965⟩,⟨⟨Z380,Z4121,Z380,Z380⟩,(R u82 Z1115 82),(R u110 (R u98 Z2148 98) 110),Z3460⟩,⟨Z558,(R u82 Z1334 82),(R u63 Z2394 63),Z3704⟩,⟨Z724,(R u34 Z1724 34),Z2697,Z3884⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4006,(R Z190 u66 66),(R Z190 u66 66)⟩,Z963,(R u39 Z2016 39),Z3071⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u23 Z1189 23),(R (R Z2218 u108 108) u111 111),Z3519⟩,⟨Z620,Z1428,Z2511,Z3763⟩,⟨Z777,(R u39 Z1765 39),(R Z2749 u119 119),Z3914⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),Z2057,(R u63 Z3235 63)⟩,⟨⟨Z498,Z4159,Z498,Z498⟩,Z1239,Z2242,Z3578⟩,⟨Z646,(R u95 Z1475 95),Z2594,Z3805⟩,⟨(R u32 Z794 32),(R u98 Z1826 98),Z2802,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3961,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z838 1) 18),Z1905,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z4091,(R u39 (R u23 Z319 23) 39),(R u39 (R u23 Z319 23) 39)⟩,(R u18 Z1082 18),Z2102,Z3339⟩,⟨Z541,Z1288,(R u126 (R u110 Z2367 110) 126),Z3642⟩,⟨(R Z694 u46 46),(R u127 (R u95 Z1598 95) 127),Z2670,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R Z916 u66 66) 82),(R u39 Z1962 39),Z2981⟩,⟨⟨Z402,Z4126,Z402,Z402⟩,(R u23 Z1130 23),(R u110 (R u98 Z2161 98) 110),Z3465⟩,⟨Z565,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2401 63),Z3721⟩,⟨Z735,(R u98 Z1736 98),Z2710,Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4010,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z971 18),(R u39 Z2021 39),(R (R Z3094 u28 28) u59 59)⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1197 32),Z2224,Z3538⟩,⟨Z628,Z1440,(R Z2537 u97 97),Z3774⟩,⟨Z781,Z1781,Z2753,Z3919⟩⟩,⟨⟨⟨Z275,Z4048,Z275,Z275⟩,(R u23 Z1027 23),Z2064,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,Z1248,(R (R Z2297 u46 46) u61 61),Z3593⟩,⟨Z652,(R u32 Z1501 32),(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨Z799,(R u98 Z1838 98),(R Z2880 u55 55),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3967,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),Z2946⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4099,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R u18 Z1094 18),(R Z2111 u97 97),Z3372⟩,⟨Z545,(R u82 Z1316 82),(R u126 (R u110 Z2371 110) 126),Z3682⟩,⟨Z702,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2680,Z3863⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3996,(R Z165 u2 2),(R Z165 u2 2)⟩,Z926,(R u39 Z1976 39),Z2994⟩,⟨⟨Z406,Z4130,Z406,Z406⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2179,Z3473⟩,⟨Z612,Z1370,(R Z2456 u46 46),Z3737⟩,⟨(R Z748 u31 31),(R u98 Z1742 98),(R Z2723 u55 55),Z3902⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4014,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z998 82),Z2029,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4148,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1224,Z2230,Z3543⟩,⟨Z633,Z1452,(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R u32 Z785 32),(R (R Z1795 u97 97) u103 103),(R u126 Z2781 126),Z3924⟩⟩,⟨⟨⟨Z293,Z4056,Z293,Z293⟩,Z1043,Z2076,Z3317⟩,⟨Z519,Z1260,(R u110 Z2307 110),Z3613⟩,⟨Z657,(R u32 Z1514 32),(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨Z808,(R u39 Z1854 39),Z2897,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3973,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z902 82),(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z353,Z4117,Z353,Z353⟩,(R u82 Z1108 82),Z2117,Z3428⟩,⟨Z551,(R u82 Z1325 82),(R u63 Z2385 63),Z3688⟩,⟨(R u110 Z715 110),(R u34 (R u1 Z1663 1) 34),Z2691,Z3880⟩⟩,⟨⟨⟨Z185,Z4000,Z185,Z185⟩,Z937,(R (R u39 Z1984 39) u55 55),(R u126 Z3003 126)⟩,⟨⟨(R u1 Z423 1),Z4135,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1182,(R Z2195 u59 59),Z3493⟩,⟨(R Z616 u108 108),(R u95 Z1384 95),(R u110 Z2476 110),Z3756⟩,⟨(R u95 Z756 95),(R u39 Z1752 39),Z2736,Z3910⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4040,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1008 82),Z2053,(R u126 (R u110 Z3220 110) 126)⟩,⟨⟨Z478,Z4154,Z478,Z478⟩,(R (R Z1232 u87 87) u96 96),Z2236,Z3572⟩,⟨Z639,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨(R u32 Z789 32),(R u34 Z1802 34),(R u126 Z2788 126),Z3931⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4060,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1059,Z2086,Z3323⟩,⟨Z528,Z1271,(R u110 Z2357 110),Z3617⟩,⟨Z663,Z1534,(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨Z816,(R u39 Z1868 39),(R (R Z2907 u119 119) u128 128),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,Z830,(R (R Z1899 u97 97) u103 103),Z2920⟩,⟨⟨(R u39 (R u23 Z316 23) 39),Z4083,(R u39 (R u23 Z316 23) 39),(R u39 (R u23 Z316 23) 39)⟩,Z1076,Z2094,Z3333⟩,⟨Z534,Z1283,(R u126 (R u110 Z2363 110) 126),Z3635⟩,⟨Z669,(R Z1547 u96 96),Z2655,Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3978,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z910 82),(R u110 (R u98 Z1949 98) 110),Z2968⟩,⟨⟨Z386,Z4122,Z386,Z386⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3462⟩,⟨Z559,Z1341,(R u63 (R u39 Z2396 39) 63),Z3706⟩,⟨Z725,(R u34 Z1726 34),Z2699,Z3885⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4007,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z964 u87 87),(R u39 Z2018 39),Z3085⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 (R u23 Z1190 23) 32),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3524⟩,⟨Z621,Z1429,Z2512,Z3764⟩,⟨Z778,Z1766,(R (R Z2750 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨Z244,Z4045,Z244,Z244⟩,Z1021,(R Z2058 u103 103),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z509 u66 66),Z4160,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1242,Z2276,Z3579⟩,⟨Z648,(R u95 Z1484 95),Z2598,Z3806⟩,⟨Z795,(R u98 Z1828 98),Z2859,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z4093,(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,(R u18 Z1083 18),Z2103,Z3341⟩,⟨Z542,(R u18 Z1293 18),(R u110 Z2368 110),Z3644⟩,⟨(R Z695 u46 46),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2673,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,Z917,(R u39 Z1965 39),(R Z2990 u62 62)⟩,⟨⟨Z403,Z4127,Z403,Z403⟩,(R u23 Z1132 23),(R u98 Z2163 98),Z3467⟩,⟨Z594,(R (R Z1367 u31 31) u59 59),(R u63 (R u39 Z2402 39) 63),Z3722⟩,⟨Z737,(R u98 Z1737 98),Z2719,Z3897⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4011,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z974 18),Z2025,(R (R Z3096 u28 28) u59 59)⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1199 32),Z2226,Z3539⟩,⟨Z630,(R Z1441 u96 96),(R Z2538 u97 97),Z3784⟩,⟨Z782,Z1782,Z2757,Z3920⟩⟩,⟨⟨⟨Z276,Z4051,Z276,Z276⟩,(R u23 Z1037 23),Z2065,(R u63 Z3272 63)⟩,⟨Z515,Z1251,(R (R Z2299 u46 46) u61 61),Z3595⟩,⟨Z653,(R u32 Z1502 32),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨Z804,(R u98 Z1841 98),(R Z2881 u55 55),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3970,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z2947⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4114,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,Z1100,(R Z2112 u97 97),Z3392⟩,⟨Z546,(R u82 Z1319 82),(R u126 (R u110 Z2374 110) 126),Z3683⟩,⟨(R u110 Z704 110),(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2681,Z3866⟩⟩,⟨⟨⟨Z172,Z3997,Z172,Z172⟩,(R u23 Z934 23),(R (R u39 Z1979 39) u55 55),Z2995⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2185,Z3488⟩,⟨(R Z613 u108 108),(R u95 Z1372 95),(R Z2458 u46 46),Z3738⟩,⟨(R Z749 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4034,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z999 82),Z2037,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,Z1227,Z2231,Z3553⟩,⟨Z634,Z1453,(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨Z786,(R (R Z1798 u97 97) u103 103),Z2782,Z3926⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4057,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1048,Z2077,Z3318⟩,⟨Z522,Z1265,(R u110 Z2309 110),Z3614⟩,⟨Z658,(R Z1525 u62 62),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨Z810,(R u39 Z1855 39),Z2898,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3974,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z903 82),(R u110 (R u98 Z1942 98) 110),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z372,Z4118,Z372,Z372⟩,(R u82 Z1109 82),(R u34 Z2119 34),Z3445⟩,⟨Z554,(R u82 Z1328 82),(R u63 Z2388 63),Z3691⟩,⟨(R u110 Z716 110),(R u34 (R u1 Z1666 1) 34),Z2692,Z3881⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,Z941,Z2011,(R u126 Z3004 126)⟩,⟨⟨(R u1 Z424 1),Z4136,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 (R u23 Z1184 23) 32),(R Z2196 u59 59),Z3495⟩,⟨(R Z617 u108 108),(R Z1391 u123 123),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3758⟩,⟨(R u95 Z762 95),Z1754,Z2745,Z3911⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4041,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1009 82),Z2054,(R u126 (R u110 Z3222 110) 126)⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,(R (R Z1233 u87 87) u96 96),Z2239,Z3574⟩,⟨Z640,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R u32 Z791 32),(R u34 Z1810 34),(R u126 Z2793 126),Z3932⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4061,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1069,Z2088,Z3324⟩,⟨Z529,Z1274,(R u126 (R u110 Z2358 110) 126),Z3618⟩,⟨Z664,(R u126 Z1535 126),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨Z818,Z1877,(R (R Z2909 u119 119) u128 128),Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
