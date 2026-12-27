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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131956428636256) (lf 155655) (lf 155655)) (lf 3288670247) (lf 1728595) (lf 3375389)) (node (lf 122887) (lf 97318323159184) (lf 12765570287405265141786) (lf 3391835)) (node (lf 118209782145171) (lf 846779546229620890) (lf 127558852591782) (lf 15369109520)) (node (lf 720663361889681550) (lf 5973286921) (lf 1666395641519816786) (lf 1876003))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 133605361377491) (lf 3162407)) (node (lf 5570207763) (lf 133602945179827) (lf 1745053) (lf 3424615)) (node (lf 50029859676187) (lf 1532063) (lf 132506789159081) (lf 10201374744)) (node (lf 6509830173) (lf 129207314768011) (lf 16712114419) (lf 12214640694))) (node (node (lf 900812294652502150) (lf 3288702989) (lf 2007253) (lf 3211577)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 12987084341976450662432) (lf 3506545)) (node (lf 120407060603027) (lf 827477) (lf 129758144315562) (lf 10469810204)) (node (lf 352291) (lf 5436432455) (lf 16712106216) (lf 133053390143546))) (node (node (lf 9887797121270329483274) (lf 2886000655) (lf 66526426882133) (lf 3342661)) (node (lf 47832446984211) (lf 434201) (lf 860261) (lf 3383707)) (node (lf 10537361557) (lf 56630687883271) (lf 8855504637150434525356) (lf 15369224222)) (node (lf 1876149) (lf 7583965201) (lf 3227907) (lf 128657222615126)))) (node (node (node (node (lf 1335431) (lf 15436914790) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 63227623530515) (lf 3359007)) (node (lf 79174434898054) (lf 1466419) (lf 1843419) (lf 3539291)) (node (lf 7896026202252887867526) (lf 4094124061) (lf 62129454243881) (lf 133050571571216)) (node (lf 2214846493) (lf 15638077641) (lf 134706483716307) (lf 15704809578))) (node (node (node (lf 13355835527) (lf 133057014022256) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 1089990970954121427) (lf 3457325)) (node (lf 3422773267) (lf 133603213598867) (lf 6510338135) (lf 3309929)) (node (lf 50029859659795) (lf 499745) (lf 9150666052578913616040) (lf 131951596797976)) (node (lf 88521357631641) (lf 5436448843) (lf 16712114389) (lf 131953610063926))) (node (node (lf 5033287691) (lf 11879686315) (lf 48934106587159) (lf 3473723)) (node (lf 117108257235091) (lf 3691405335) (lf 15101198496) (lf 3506547)) (node (lf 102815008776339) (lf 1876169) (lf 62129722712141) (lf 131951865233436)) (node (lf 1400995) (lf 1504253957957566534) (lf 16376496316) (lf 15033172035))) (node (node (lf 112710479126669) (lf 166029074677774) (lf 66526426882121) (lf 3408207)) (node (lf 47832446984199) (lf 991257) (lf 1908965) (lf 3506559)) (node (lf 6936696433977169445004) (lf 127007083520135) (lf 13577380161132188991536) (lf 133051511095326)) (node (lf 6912548903) (lf 53331750363153) (lf 3350935) (lf 123159932829786)))) (node (node (node (node (lf 89070240874630) (lf 16108003440) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 63228026183699) (lf 3490079)) (node (lf 82209907429036952849072136) (lf 63225475784723) (lf 1794253) (lf 3473761)) (node (lf 87971199107220) (lf 12685107381) (lf 108807751488355205353373736) (lf 10200834072)) (node (lf 53328528793625) (lf 1663051) (lf 134156727894194) (lf 16241680498))) (node (node (lf 9740205152083657170950) (lf 837764100167843978) (lf 1744981) (lf 3506479)) (node (lf 12013707411) (lf 1482805) (lf 778331) (lf 3457387)) (node (lf 50031738707987) (lf 1056817) (lf 1630362445917470794) (lf 10469269532)) (node (lf 123705863954585) (lf 14027432139) (lf 2039929) (lf 117660227125306))) (node (node (lf 13624254603) (lf 12685025453) (lf 12617996333166656897046) (lf 3350935)) (node (lf 1237015) (lf 12282290327) (lf 106994141352965631956762658) (lf 3252619)) (node (lf 120409073868947) (lf 125358554317000) (lf 16175177963) (lf 10940039198)) (node (lf 1384611) (lf 1712209) (lf 8658034785) (lf 16107044931))) (node (node (lf 2080514063) (lf 401425) (lf 66526963769417) (lf 3539279)) (node (lf 118207768879251) (lf 33539064422427) (lf 1612345848116297798) (lf 86871082516496)) (node (lf 17044242358287) (lf 126458200121478) (lf 132507057856689) (lf 12482723875)) (node (lf 6912532487) (lf 132505178579089) (lf 3547567) (lf 128657491050586)))) (node (node (node (node (lf 2617368583) (lf 16644874360) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957384) (lf 133605092925651) (lf 3227941)) (node (lf 7674638256168252850316) (lf 63225878437907) (lf 15101239453) (lf 3162467)) (node (lf 1269787) (lf 12685058205) (lf 136904835915977) (lf 10201096216)) (node (lf 18143888220177) (lf 6107521035) (lf 66528306159701) (lf 12214362166))) (node (node (lf 92919001391241) (lf 4094009387) (lf 5973385237) (lf 3309875)) (node (lf 14161207443) (lf 499765) (lf 778271) (lf 3285391)) (node (lf 87421711769747) (lf 614467) (lf 130307900137643) (lf 10469531676)) (node (lf 123705863938193) (lf 1712333) (lf 16712106216) (lf 15369453626))) (node (node (lf 13624369291) (lf 8707709976289488486540) (lf 14430126230) (lf 3547567)) (node (lf 47830836387863) (lf 450585) (lf 1089997568963535010) (lf 3187075)) (node (lf 1286173) (lf 56630687899719) (lf 15906726061) (lf 117658348077086)) (node (lf 1482921) (lf 7583965257) (lf 1056865) (lf 123159664394326))) (node (node (lf 2080497675) (lf 7583703081) (lf 50033349713947) (lf 3424599)) (node (lf 100615582834823) (lf 1414163272302936090) (lf 128108608643271) (lf 117657408552976)) (node (lf 10551960965571011592206) (lf 7047028807) (lf 132506990543024) (lf 14630469667)) (node (lf 127005875298439) (lf 132506252353681) (lf 3375377) (lf 15033213024))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055940280416) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 335911) (lf 50033618231379) (lf 3391773)) (node (lf 253967) (lf 131953275011240) (lf 120410617757850) (lf 3440987)) (node (lf 118208171532423) (lf 1548349) (lf 127008761233574) (lf 126453501706256)) (node (lf 1318945) (lf 14027399367) (lf 1666395641519816754) (lf 15435874339))) (node (node (node (lf 13355786375) (lf 131957099724906) (lf 13355786375) (lf 13355786375)) (lf 3959775243) (lf 120410953375891) (lf 3211559)) (node (lf 1812127763) (lf 102816485367955) (lf 1679517) (lf 3457383)) (node (lf 32437539397651) (lf 1499295) (lf 136904835670185) (lf 15369175064)) (node (lf 2214797329) (lf 119860459298954) (lf 136905641320629) (lf 15369420854))) (node (node (lf 1138699) (lf 7315267629) (lf 1745045) (lf 3359035)) (node (lf 46732801187861) (lf 16443154611) (lf 12987084341976450596896) (lf 3359091)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 15369207836)) (node (lf 417827) (lf 5436432399) (lf 2007277) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 166029477363750) (lf 53332287348809) (lf 3162439)) (node (lf 30238650327047) (lf 991285) (lf 893029) (lf 3408255)) (node (lf 12684861595) (lf 98531217821732469624815622) (lf 1974385) (lf 126454441230366)) (node (lf 1026919682631073954) (lf 62128917192781) (lf 3260675) (lf 131955757547606)))) (node (node (node (node (lf 1204363) (lf 15704342629) (lf 1204363) (lf 1204363)) (lf 860201) (lf 63228026216531) (lf 3408159)) (node (lf 86871016292486) (lf 32439284441139) (lf 15101288605) (lf 3318163)) (node (lf 5972893717) (lf 4094074909) (lf 66527500755017) (lf 136349106503696)) (node (lf 53328528793629) (lf 14027399305) (lf 134706483716275) (lf 16107044899))) (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (lf 102815948431499) (lf 981902380739747986) (lf 3359023)) (node (lf 5570256915) (lf 6863008549520194945170) (lf 794719) (lf 3342697)) (node (lf 32437673615371) (lf 1056829) (lf 1925227) (lf 133051108442136)) (node (lf 88521357631633) (lf 7315497035) (lf 16712114357) (lf 133053121708086))) (node (node (lf 2885902347) (lf 12684992683) (lf 48934106488855) (lf 3506491)) (node (lf 99516339658901) (lf 3691307031) (lf 1859683) (lf 3277173)) (node (lf 120407194820755) (lf 1745101) (lf 62129722712109) (lf 133051376877596)) (node (lf 1466531) (lf 1504253957957566478) (lf 1056863) (lf 1876035))) (node (node (lf 112711552966797) (lf 1450033) (lf 66526426882073) (lf 3440975)) (node (lf 84023517546404981246148614) (lf 11511308763640348606488) (lf 1941733) (lf 3539327)) (node (lf 1302559) (lf 127008023044231) (lf 13577380161132188794928) (lf 136350046027806)) (node (lf 56628540153895) (lf 62128917192721) (lf 3449251) (lf 14630559834)))) (node (node (node (node (lf 1105927) (lf 16241279077) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 102157552558725185994768402) (lf 3522847)) (node (lf 6493974569610265067656) (lf 32439284424723) (lf 14698520733) (lf 3490145)) (node (lf 84122707067016) (lf 103916399599773) (lf 136905372803303) (lf 10939990040)) (node (lf 2214846481) (lf 6107537483) (lf 134156727763122) (lf 16643981347))) (node (node (lf 84122371432583) (lf 1053944578863022218) (lf 5973385299) (lf 3522863)) (node (lf 14161191059) (lf 434227) (lf 6376087583) (lf 3178861)) (node (lf 50031738707979) (lf 1056801) (lf 1630362445917470762) (lf 10940022812)) (node (lf 123705863954577) (lf 1679563) (lf 8121131097) (lf 119859250413626))) (node (node (lf 11476787339) (lf 11879686285) (lf 12617996333166656798742) (lf 3375425)) (node (lf 17044108140563) (lf 100617260679318) (lf 106994141370980030466244642) (lf 3375481)) (node (lf 120409073868939) (lf 1630279) (lf 132507057873101) (lf 100066161770526)) (node (lf 1417379) (lf 6510223437) (lf 1056889) (lf 16241279043))) (node (node (lf 2080514063) (lf 925745) (lf 53332287234073) (lf 3162451)) (node (lf 87421443301511) (lf 32439015923739) (lf 1612345848116297766) (lf 10939924496)) (node (lf 10551960966121102983190) (lf 1646665) (lf 132506789224625) (lf 12483584058)) (node (lf 56628540137479) (lf 132506252353737) (lf 3383707) (lf 131956025983066)))) (node (node (node (node (lf 4764852231) (lf 128658296356966) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 118211795902611) (lf 3260709)) (node (lf 7674638256168252850312) (lf 92484965266054652776169490) (lf 1843405) (lf 3260771)) (node (lf 17044376608787) (lf 12684992669) (lf 136904835915945) (lf 117657945423896)) (node (lf 2214830105) (lf 99740291233316286277107722) (lf 66528306159669) (lf 117659958689846))) (node (node (lf 110511187435657) (lf 3020251149) (lf 1745107) (lf 3424567)) (node (lf 12013756563) (lf 434197) (lf 1843297) (lf 3375473)) (node (lf 87421711769739) (lf 680003) (lf 129207851638955) (lf 117658213859356)) (node (lf 123705863905425) (lf 15906513101) (lf 16712106216) (lf 126456320278586))) (node (node (lf 13624500363) (lf 3288686631) (lf 14430027926) (lf 3178821)) (node (lf 47832447000599) (lf 991287) (lf 1089999767986790562) (lf 3219847)) (node (lf 10478020867438799962132) (lf 6912925767) (lf 16175177933) (lf 119857371365406)) (node (lf 1876137) (lf 5436416017) (lf 3162371) (lf 14362124374))) (node (node (lf 122891) (lf 7583703057) (lf 1558297154224275530) (lf 3473751)) (node (lf 118207768879239) (lf 1414162721943142426) (lf 128108608413863) (lf 119856431841296)) (node (lf 10805829783) (lf 5973352521) (lf 132506722107568) (lf 14631067738)) (node (lf 819747502366670982) (lf 1080987069898653896) (lf 3277077) (lf 15369764960))))) (node (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 63227757764691) (lf 3490077)) (node (lf 87420906365067) (lf 131953275011216) (lf 15101288661) (lf 3473755)) (node (lf 118209782210711) (lf 4094124085) (lf 1908841) (lf 128652524994576)) (node (lf 18144022470681) (lf 15638012103) (lf 1666395641519685682) (lf 15436374118))) (node (node (node (lf 10134610055) (lf 133056611369066) (lf 10134610055) (lf 10134610055)) (lf 7181131819) (lf 133605092909203) (lf 3162411)) (node (lf 3422740499) (lf 133603213615283) (lf 1008926177527169180) (lf 3506535)) (node (lf 50031738724379) (lf 12483739806) (lf 8855486620552901755048) (lf 126454038577176)) (node (lf 6509830169) (lf 128656552321162) (lf 16443662549) (lf 126456051843126))) (node (node (lf 1812062219) (lf 7315365933) (lf 16443416725) (lf 3391803)) (node (lf 10182981059645284720658) (lf 1499191) (lf 106390194929471083827036192) (lf 3391859)) (node (lf 120407060603019) (lf 1679561) (lf 129207784521898) (lf 126454307012636)) (node (lf 811043) (lf 5436399631) (lf 2007229) (lf 14362001475))) (node (node (lf 95117487743115) (lf 166029477363726) (lf 66526963769431) (lf 3293515)) (node (lf 47830836371463) (lf 335897) (lf 958565) (lf 3441023)) (node (lf 10537312397) (lf 127008023060679) (lf 62129722695729) (lf 128653464518686)) (node (lf 1368103) (lf 53331750395921) (lf 3293443) (lf 133055269191766)))) (node (node (node (node (lf 1335435) (lf 15705350250) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 50033618214931) (lf 3440927)) (node (lf 1187857) (lf 63225610018867) (lf 1794261) (lf 3375457)) (node (lf 720660063086346376) (lf 11658617006051033448476) (lf 66527500754985) (lf 85772107743256)) (node (lf 18144022437905) (lf 15638012041) (lf 134706483585203) (lf 16107462768))) (node (node (node (lf 13355901063) (lf 136355683172466) (lf 13355901063) (lf 13355901063)) (lf 129205167038635) (lf 1089988771796639890) (lf 3440943)) (node (lf 5570453523) (lf 8929043885775664726162) (lf 6510338079) (lf 3391851)) (node (lf 50029859659787) (lf 4094042145) (lf 59930564976683) (lf 136349643374616)) (node (lf 123705863954589) (lf 7315529805) (lf 16443416757) (lf 136351656640566))) (node (node (lf 5033385995) (lf 11611234445) (lf 47834326425623) (lf 3522875)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 63229100089443) (lf 3309941)) (node (lf 102815008776331) (lf 1876173) (lf 13429720636300764741676) (lf 136349911810076)) (node (lf 1859747) (lf 1504253957957533710) (lf 25636634718) (lf 15435874371))) (node (node (lf 1171471) (lf 401453) (lf 66526963769429) (lf 3457359)) (node (lf 87421443301523) (lf 1531963) (lf 2007269) (lf 83572547584016)) (node (lf 18144022454287) (lf 117661167575174) (lf 13577380161131920359472) (lf 12214255651)) (node (lf 3691307015) (lf 132506252353741) (lf 3482023) (lf 15369715802)))) (node (node (node (node (lf 2617319431) (lf 16242221170) (lf 2617319431) (lf 2617319431)) (lf 15637815465) (lf 102158438002440724053245970) (lf 3178789)) (node (lf 7674566190327676371080) (lf 63225878470707) (lf 1794205) (lf 3514795)) (node (lf 87971199107208) (lf 12685107373) (lf 132506789404873) (lf 100065759117336)) (node (lf 53328528793617) (lf 7181279307) (lf 133605831098546) (lf 16644333688))) (node (node (lf 92918464454791) (lf 1417261) (lf 7852433491) (lf 3162419)) (node (lf 10403111059) (lf 4094074931) (lf 778327) (lf 3244397)) (node (lf 85232590831888008332066826) (lf 1441222253529661472) (lf 1630362445917274154) (lf 100066027552796)) (node (lf 88521223381137) (lf 15906480331) (lf 8121032793) (lf 123157785346106))) (node (node (lf 13624270987) (lf 15906250925) (lf 12617996332616565440534) (lf 3506497)) (node (lf 17044108140551) (lf 450613) (lf 133606435250403) (lf 3424633)) (node (lf 8043618171440365453450) (lf 5839069255) (lf 132507057873069) (lf 102265185058846)) (node (lf 1482915) (lf 7583965261) (lf 8657969249) (lf 16643981379))) (node (node (lf 139279) (lf 7583703057) (lf 66526963769369) (lf 3277139)) (node (lf 100615985504407) (lf 1414163272303001642) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 10551960966121102983182) (lf 5436416071) (lf 132506990739664) (lf 14362001443)) (node (lf 88859811120682653817520134) (lf 123709085524113) (lf 3293449) (lf 133055537627226)))) (node (node (node (node (lf 2617434119) (lf 131956831289446) (lf 2617434119) (lf 2617434119)) (lf 3959791659) (lf 133605361361107) (lf 3309861)) (node (lf 7674638256168252833928) (lf 92487031301390908245950482) (lf 15101173917) (lf 3309923)) (node (lf 17044376608779) (lf 851282596235411612) (lf 136905372803273) (lf 119856968712216)) (node (lf 2214830097) (lf 129207314784459) (lf 13724904574675183108148) (lf 119858981978166))) (node (node (lf 110512261177481) (lf 7315234859) (lf 16443416787) (lf 3506487)) (node (lf 14161240211) (lf 958517) (lf 53332287299617) (lf 3457393)) (node (lf 120407194837147) (lf 811075) (lf 129758144512202) (lf 119857237147676)) (node (lf 1335331) (lf 14027432077) (lf 2040052) (lf 128655343566906))) (node (node (lf 7453250302387237781643) (lf 3288686607) (lf 118211594469526) (lf 3227973)) (node (lf 30238650327059) (lf 8120623145) (lf 1876069) (lf 3416479)) (node (lf 10478020867438799962124) (lf 5839052807) (lf 16175177901) (lf 123155906297886)) (node (lf 1482925) (lf 7584096337) (lf 3187075) (lf 15369683030))) (node (node (lf 2080497671) (lf 132503030833297) (lf 1558297154224275482) (lf 3490135)) (node (lf 118209782161559) (lf 12685107371) (lf 127558852821190) (lf 123154966773776)) (node (lf 10671579287) (lf 7047094345) (lf 1085497268139327664) (lf 15033172003)) (node (lf 1035920284480454790) (lf 1008921229187940496) (lf 3211543) (lf 126458870415456))))) (node (node (node (node (node (lf 1204359) (lf 15435874405) (lf 1204359) (lf 1204359)) (lf 401449) (lf 63228026200147) (lf 3522845)) (node (lf 87420906365063) (lf 131953274978448) (lf 15101288653) (lf 3490139)) (node (lf 118209782145159) (lf 4094124077) (lf 66528037642343) (lf 131951059927056)) (node (lf 18144022470673) (lf 13490512009) (lf 1666395090623021106) (lf 15704342563))) (node (node (node (lf 11208351879) (lf 136355146301546) (lf 11208351879) (lf 11208351879)) (lf 7181000715) (lf 133605361344659) (lf 3309867)) (node (lf 5570224147) (lf 133602945163411) (lf 6510338139) (lf 3178857)) (node (lf 32437673615379) (lf 499761) (lf 9150634525732254580904) (lf 128653061865496)) (node (lf 6509830161) (lf 1679437) (lf 16443662517) (lf 128655075131446))) (node (node (lf 2885804043) (lf 90673421238059478307651596) (lf 1761367) (lf 3440955)) (node (lf 86321931657363) (lf 3691405351) (lf 15101206689) (lf 3424627)) (node (lf 120409073885339) (lf 1745097) (lf 1941613) (lf 128653330300956)) (node (lf 1368227) (lf 5033746447) (lf 1941693) (lf 14630469699))) (node (node (lf 95118293082253) (lf 166029477330958) (lf 53332287348761) (lf 3359055)) (node (lf 47832447049751) (lf 991273) (lf 1876195) (lf 3473791)) (node (lf 12684861589) (lf 118210990497927) (lf 13577380161132188991568) (lf 131951999451166)) (node (lf 3691323431) (lf 62128917192777) (lf 3326211) (lf 136353804124246)))) (node (node (node (node (lf 1335443) (lf 16107044965) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 63227757748243) (lf 3473695)) (node (lf 82209907429036952849072140) (lf 63225878454323) (lf 14698586269) (lf 3440993)) (node (lf 720660063086346376) (lf 103916399665309) (lf 108807751456828358694338600) (lf 86871619387416)) (node (lf 2214846489) (lf 1044949476249747592) (lf 134156727894226) (lf 16241279011))) (node (node (lf 13356032135) (lf 129204227498123) (lf 1089990970819895442) (lf 3457327)) (node (lf 10403094675) (lf 8929061900174174208146) (lf 6376087639) (lf 3441003)) (node (lf 50031738740763) (lf 401441) (lf 58830516477995) (lf 86871887822876)) (node (lf 88521357598865) (lf 5436448781) (lf 9150688575524852891828) (lf 12482797626))) (node (node (lf 11476770955) (lf 15906218155) (lf 12617996333166656897094) (lf 3277117)) (node (lf 954862087250813074) (lf 12282388631) (lf 106993846205060452603936802) (lf 3342709)) (node (lf 120407194820747) (lf 1876181) (lf 13429734148748914294828) (lf 10603487262)) (node (lf 10773348927599370633250) (lf 1504253957554880526) (lf 8658034801) (lf 15704342595))) (node (node (lf 17043571204103) (lf 401449) (lf 53332287332377) (lf 3490127)) (node (lf 100615582834835) (lf 33539064487979) (lf 1892455) (lf 85771570872336)) (node (lf 18144022421519) (lf 126457260597382) (lf 132507057856721) (lf 12215148598)) (node (lf 6912663591) (lf 123709085556881) (lf 3514795) (lf 126458467762266)))) (node (node (node (node (lf 1543626759) (lf 16643981413) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 120410953392339) (lf 3195173)) (node (lf 7674638247921714299016) (lf 63225610002451) (lf 1843413) (lf 3539297)) (node (lf 87971199090824) (lf 12685107357) (lf 132506789404841) (lf 102264782405656)) (node (lf 6509830175) (lf 7181393995) (lf 2007157) (lf 102266795671606))) (node (node (lf 110511187370119) (lf 3288703019) (lf 7852466261) (lf 3277107)) (node (lf 12013723795) (lf 7852171315) (lf 6376054815) (lf 3342701)) (node (lf 85232590957988797898440714) (lf 581699) (lf 1630361895557480490) (lf 102265050841116)) (node (lf 123705863938201) (lf 13758980237) (lf 13872528070710125199448) (lf 12483076154))) (node (node (lf 11476885643) (lf 15906349229) (lf 14430126278) (lf 3522881)) (node (lf 30238650343447) (lf 450601) (lf 1053968771944571042) (lf 3449251)) (node (lf 8043618172539877081226) (lf 6912811079) (lf 15906726093) (lf 10603749406)) (node (lf 1417385) (lf 6510223433) (lf 1056881) (lf 119861129461846))) (node (node (lf 2080497675) (lf 7583703085) (lf 1794139) (lf 3359063)) (node (lf 118208171548823) (lf 1414163272303001626) (lf 1612345298024710182) (lf 102264245534736)) (node (lf 10551960966121102950414) (lf 5973286983) (lf 132506990739632) (lf 14362632278)) (node (lf 127005875314855) (lf 132505178546321) (lf 3178765) (lf 136354072559706)))) (node (node (node (node (lf 4764917767) (lf 133056342933606) (lf 4764917767) (lf 4764917767)) (lf 7181017131) (lf 120410819158163) (lf 3326245)) (node (lf 1204243) (lf 92487031319405306755432466) (lf 1843357) (lf 3342691)) (node (lf 32437673631771) (lf 1532087) (lf 136905372803241) (lf 123155503644696)) (node (lf 53328528777233) (lf 129206375243915) (lf 13724918087123332661300) (lf 123157516910646))) (node (node (lf 110512261243017) (lf 4094042157) (lf 14295916693) (lf 3522871)) (node (lf 14161436819) (lf 12685058227) (lf 12987084341976450662480) (lf 3482023)) (node (lf 102814874558611) (lf 827469) (lf 129758144512170) (lf 123155772080156)) (node (lf 319523) (lf 1941709) (lf 2040040) (lf 131953878499386))) (node (node (lf 1155085) (lf 3288653839) (lf 53332287348821) (lf 3293509)) (node (lf 47830836371475) (lf 8120623129) (lf 827491) (lf 3359103)) (node (lf 10478020867438799912972) (lf 6912794631) (lf 132507057627309) (lf 10604027934)) (node (lf 1876141) (lf 6510223377) (lf 3195139) (lf 126458199326806))) (node (node (lf 2080497671) (lf 132503030800529) (lf 1558297154224209946) (lf 3359067)) (node (lf 118208171532435) (lf 12550824107) (lf 127558852821158) (lf 9664503824)) (node (lf 10671546511) (lf 7047159881) (lf 1990771) (lf 15033720928)) (node (lf 1384489) (lf 1080978823225868432) (lf 3244315) (lf 128657893703776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1532417c42108ad 0x12ac1e4483189c6 0x714279483387ba 0x1b843044835837e) (w 0x18b241bc6530c13 0x141c402462d8dae 0x1b8432948398ffa 0x200423a87289077)) (q (w 0x4bc0b9483d9056 0x1f0c2538197107f 0x195a420c7f70ed6 0x1b5c30646578be2) (w 0x1b5c36a48438d42 0x211e09787b4908b 0x18aa424c4d509f9 0x1b5c347484b8dc2))) (q (q (w 0x1824346468f8daa 0x1732426c1770dab 0x1b7a2f9c5f30dbe 0x213e2e6868d0dc2) (w 0x1b843214851898a 0x1a8e2f686a28c87 0x20ec315485389ee 0x215637086ba8c57)) (q (w 0x1ad242bc5f10c25 0x153430c88598da2 0x153442c865c90b7 0x7bc131454d8686) (w 0x217642586ba90b3 0x1baa42fc6e90b99 0x184e30985cd0be2 0x218631786bf0c1d)))) (q (q (q (w 0x116a431c3090e91 0x4bc0ba486581f6 0x21a6112826490cf 0x21ae0cb81930df9) (w 0x1314436c5b50ad9 0x42437c68d0d76 0x18d2438c1cb0552 0x73c14e86150db2)) (q (w 0x18d61c1845a853b 0x5da439c38306dd 0x17220c8c19101ae 0x15d243ac24b049e) (w 0x15442a048778aa2 0x21ee2d0859290f3 0x5da43ec5510a79 0x16e241bc335106e))) (q (q (w 0x1ddc008487f8a3a 0x220e07b810e9103 0x1954442c6950d25 0x222619a88878986) (w 0x1322336c6bf0cd9 0x17643ae488b87e6 0x19be34a866e911b 0x17ac31d488f8c62)) (q (w 0x1b5636a84c28bd7 0x1a3433fc6e10cfd 0x224e2f7864a9123 0x1a1a322c6dd0c89) (w 0xc5c3da48939126 0x225e2ec87e8912b 0x423bdc77b0021 0x1dcc008477f8efe))))) (q (q (q (q (w 0x17ec35c861a8ee7 0x1982062c0c5039e 0x17ee30f83430bd2 0xd42372c6e50b99) (w 0x1f5a44cc49b092e 0x18ba44dc4b1096a 0xc742e4489d8bda 0x77c0f084eb09da)) (q (w 0x12ac25a87d8913f 0x12e425a87589143 0x18f62f7863c9147 0x19da33cc6d70cf1) (w 0x18f416646778dc2 0x1dbc008463d8c22 0x18bc35f86e68edf 0x2296133862f8b9a))) (q (q (w 0x1f9a319c5f10c65 0xd42453c79b05b6 0x11943d648a98922 0x1a32455c79f0f36) (w 0x17bc30848ad8cee 0x22c616d8804915f 0x1b6c30b48b38f3e 0x18c2320c1cf0c82)) (q (w 0x17be30882670bde 0x1dde3ee877703c5 0x172245ac65b0685 0x187a45bc4eb09da) (w 0x19842f4c1cf0bd2 0x16f230fc3430576 0x13b42c848b98b42 0x212c34648bb89ce)))) (q (q (q (w 0x108c22c48bd84ce 0x216e42d81ce917f 0x14fa460c5a10b21 0x1b8433348c389aa) (w 0x2262463c68d118b 0x1b7434048c987e6 0x1d8446487669197 0x233e2e9876a919b)) (q (w 0x16fc468c51d1131 0x23562e987e691a7 0x235e3d188c90f51 0x183a46cc5a10b71) (w 0x144c3ef48db8cda 0x156c2bc48dd8fc6 0x17642e9880491bf 0x18b6316863a91c3))) (q (q (w 0x1fba31dc6d70cd5 0x238e40f866b8816 0x173419a883b0dbd 0x1eec18487448dbf) (w 0x1d2c18487c09077 0x239e28384f491cb 0xbae40b864105d5 0x1da4320c4cd0ec9)) (q (w 0x1cfc09087e891d3 0x139c276858e91d7 0x99c430817691db 0x23c620d845891df) (w 0x15ea0fec1c703f9 0x149a479c20d0422 0x23d62bc85770712 0x1eec3b1811f0e89)))))) (q (q (q (q (q (w 0x1ba634a86e891ef 0x184c0bb46118c22 0x13a427685ba91f3 0x17b62f686bc91f7) (w 0x1b1a47ec4b90eb9 0x12c43f448ff8dae 0x13c02980929203 0x1b0e37086c29207)) (q (w 0x1b863ce81ef0fdd 0x176a316c62d04d1 0xc30a89058db2 0x87c1138907839e) (w 0x242e25587fe9213 0x23f2362c6dd0d89 0x89413448fd8956 0x243e16d8826921b))) (q (q (w 0x18ae132862b0669 0x176e2ee85db0005 0x1cb22eec14b0efd 0x1f0a488c2d905b6) (w 0x12ac4014913844a 0x245e255879e922b 0x1932480c4ab1201 0x7bc27b45f18be2)) (q (w 0x73427384d88c9b 0x15c02c854489b3 0x14c02a85449233 0x24762a8853e9237) (w 0x22c2333c8550ccd 0xa542c348558956 0x22a624688a8923f 0xbda490c6bf0d61)))) (q (q (q (w 0x1b743564923852a 0x1b1c36b86ae8d5b 0xbd2363c5810a62 0x14542ba49258be2) (w 0x217642e8264924f 0x19ce32d86d90ce5 0x24a613982710e0d 0x120a495c5050b71)) (q (w 0x1b5c350492d8842 0x121e24383508daf 0x15d42bc82150a4d 0x24be21d83508a4f) (w 0xa12242c485090d 0x16e2142c28703ae 0x14142df42878b2e 0x24c61d08482890f))) (q (q (w 0x15aa29ac9210a69 0x1c4c008485d90ba 0x24ce25887ec8e27 0xd0c00189050cb5) (w 0xa2c14989068cb7 0x241625887f68517 0x4249ac43b08b1 0xfcc1a841d183a2)) (q (w 0x24e6258879c926f 0x132249dc4b10e39 0x17ec0e7493d8772 0x24fe135857c8bf7) (w 0x25063eb81250e75 0xd4226bc4e709ad 0x1b0201ec1db007a 0x108422c46c18d2a))))) (q (q (q (q (w 0x2516220858e9287 0x148c2dc441d883a 0x25261d98482928f 0x252e25b80d902e5) (w 0x13024a6c6dd0c15 0x232c371494f909e 0x254e2e6847b12a3 0x25561c983990cb5)) (q (w 0x255e1c483830a01 0x1024acc4d50b1d 0x15ea4adc023070e 0x22b4262495d8a26) (w 0x253434048ad88a6 0x1034201865a8d03 0x1b9e37385cc929b 0xfb449b495f8d7e))) (q (q (w 0xe5c090847e87db 0x1ac435f8684926f 0x1ac61cb853708f6 0xe8a4b0c11f02e5) (w 0x1c324b1c351082e 0x13024b2c6ed030e 0x5d2448c47d1122 0x184604185cd0c22)) (q (w 0x1a1c2c086950d91 0x259e2ab853c8d93 0x15aa349c6c10d25 0xf7426146c187ba) (w 0x25ae1ee856692d3 0x13024b6c3d70989 0x8340fe496f88ea 0x1734374867c92e3)))) (q (q (q (w 0x25ce309883e8dd3 0xd0a371c6e30b99 0x1a5433e46618cc2 0x25d60dd84c88cfb) (w 0xbec4bbc5f10dd5 0xdbc22b49798b9a 0x18fe32c863e92f7 0x25f622b802d08b1)) (q (w 0x25ea4bfc1a5129d 0x155c1a8497b92fa 0x1af64af86bc9303 0x13c24afc35b089d) (w 0x146c2df49838a0e 0x197632e8342930b 0x261e1ee884f097d 0x13f427f802f06d9))) (q (q (w 0x262e28985b89313 0x263610d83910a81 0x25217dc12f05f5 0x844292498f8066) (w 0x264e26584f09323 0xd0a4cac12f08fd 0x90c2a6465f8cbe 0x1a3e34785b68a9b)) (q (w 0x13c427b82050a21 0xf2c46384c2840b 0x19cc1a1499780e6 0x19ce34a86868687) (w 0x1732343c1530905 0x1414278497792ee 0x25de4bb82f69333 0x14fc29e805b0745))))))) (q (q (q (q (q (q (w 0x18ee31d86a09337 0x1a862e6895108f9 0x20ca4a8c35b0791 0x144c2ba499d86b6) (w 0x26860398174933f 0xaba26bc1cd09ad 0x71c0fd42af8396 0x16be27685ae83f7)) (q (w 0xab226dc1cd09b5 0x72411842ad8396 0xaae0e582aa8463 0x1582119c1c90465) (w 0x13a4292456189d6 0x14a627485288a4b 0xd8a2cec4e50b39 0xce41cd4363866e))) (q (q (w 0x8a60e082288737 0x1442287c4e10a1d 0x13942cf451189c2 0xa7e0e1829e8b3f) (w 0x153a14dc1c30535 0xcec209454f89c6 0x105619d84148827 0x13420fac1bf03e9)) (q (w 0x71426744d1838a 0x134e0e284d2899f 0x23c20c8c4ad0321 0x12cc41f49a381e2) (w 0xa760e1829c907f 0x2422175c79305d5 0x12a445649098382 0x255619c8954915b)))) (q (q (q (w 0x22424a6c33b1299 0x23ec4694891894e 0x21be2e9886e91a7 0xa2f2c5e50005) (w 0x177c00145e78bce 0x17862f080028bbf 0x73a001c5e30005 0x185c0e745e38c2a)) (q (w 0x185e30c81ce8c2b 0x73a30cc61b039d 0x18a412341cf8c3a 0x173637585cc848f) (w 0x91a301c6dd0c05 0x1a5430242478d7e 0x181e32c86068c0b 0x198a30dc6d90d31))) (q (q (w 0x1b64310461d8db2 0x189636c86248c43 0x18522efc6db0bbd 0x1b442f046158db6) (w 0x185e36886168bc3 0x1a6a314c6d10cb9 0x1ae400146598d72 0x186635c86188007)) (q (w 0x19922fac68b0be9 0x1a2c2f2465d8d16 0x197e345865e8bcb 0x422f3c6510bcd) (w 0x75400841c7838e 0x7360e6801083ab 0x420dec1bd0021 0x72c00841c98392))))) (q (q (q (q (w 0x74e0e980108397 0x42328c7510021 0x1e4400846638f0a 0x1a2e3c680108ccb) (w 0x4234ac7330021 0x1e2400846998f2a 0x4637980108d37 0x78a004c00903c5)) (q (w 0x3c0f1400d801a 0x78e19e84d0801f 0x134a267c33d099d 0x137c0f144d1867a) (w 0x133e26f84ce83c7 0x136a268c4df09a1 0xecc29e44d389ce 0x11a4230865e89b7))) (q (q (w 0x1afe46586e28d73 0x2542368c1f90555 0x840fe46d9872e 0x3400481ca8db7) (w 0x1bae1cb84808dbb 0x1642379c39712a5 0x17ea399c42b017e 0x18e2285c50b0a1a)) (q (w 0x47c17b45fb8bca 0x156c29346398612 0x1e1621d89448ea3 0x1e262c8843d0b29) (w 0xf3c3c6c8db02e9 0x39406f85e68f23 0xd5432d479582ee 0x184c0b9465b86ba)))) (q (q (q (w 0x25462008592928b 0x15aa4a9c2e70539 0x1e341e549a587c2 0x252a3c6c07307c2) (w 0x10444aa494b8242 0x11ec33986a48823 0x269e1cb835b09e2 0x16124d4c66d079d)) (q (w 0xd544aa49ab8512 0x26b62cb858086ab 0x197c35449af8996 0x26ce2cb85bc9363) (w 0x11ea4dac35b09e1 0x100422b46c98d92 0x20cc23d89b786a6 0x153a4dcc8c50cfe))) (q (q (w 0x266a4ddc531047a 0xd0c20a44db89b6 0x105607b84588687 0x26f625084a306a1) (w 0x10ba4dfc5e90d6d 0x270622d84570172 0x145427e49c386ca 0x270a4e3c365138b)) (q (w 0x132c2c149c3868e 0x272e200847c9393 0x266a4e6c0fd08b5 0x13544e349cf868a) (w 0xe141c1857493a3 0x15e41c4857693a7 0x275e07b845a93ab 0x1b7a4ecc4d50a79)))))) (q (q (q (q (q (w 0xaf42ce49db84d6 0x169420c858e8b3b 0x16762ce85b693bb 0x140249fc3d1127d) (w 0x169c2c849df86ca 0x5c2f349e18542 0x278e1e683c90092 0x160c2c080ad0825)) (q (w 0x279634e84ce8827 0x279e2a9839d0a79 0x116a1dbc3b70129 0x17a435549e986a6) (w 0x27b61b2845693d7 0x145422c82d10a01 0x92c11849ef86ca 0x27ce1b288a893e3))) (q (q (w 0x8624fac1451259 0xe441e549f78072 0x140c1c284fe93f3 0x27641d9899a93f7) (w 0xdac22d49fd89aa 0x28061b3845a93ff 0x280e2a889d308ad 0x28162d382a50b21)) (q (w 0x16264cd85890b91 0x281e1d1800b0855 0x28261a383831381 0x1362505c4010b09) (w 0x154443b899b0a2a 0xf8413d856c941b 0x124c2478350941f 0x284608189fe891f)))) (q (q (q (w 0xf74427c84f0985 0x13f401781fa9427 0xfc42ba402f89fe 0x37c22a45538aa6) (w 0x14741a84a15881e 0x2866497897a942f 0x16e24d7c9af0b71 0x144c2df49ad935a)) (q (w 0x28762d585ba9437 0x16024b3c39d12cd 0x16fa50fc6e511fe 0xe408a4a218a3e) (w 0x136e2a884da9447 0x21da2a1c3910a85 0x101c2084a2587da 0x1046205895e880f))) (q (q (w 0x109c2ca46e98dd2 0x28a613e857c944f 0xd42515c0d702e5 0x19c0494a2d8772) (w 0x28c62ae85c8945f 0x8c2399c7330b1d 0x16a42de4a33849e 0x32606480c0946b)) (q (w 0x13ca51bc3470949 0x5da0f5c50d03d6 0xacc14e4a3981ce 0x109408084589477) (w 0x28fe2128458947b 0x161a520c5190b71 0x197c3664a438512 0x291634984c48d9b))))) (q (q (q (q (w 0x7ea347c68f0989 0x1a4c2b64a47841a 0x292e20584509493 0xbe2526c1390301) (w 0x16ac2de4a4f9126 0x294e220835094a3 0x15d452ac5c30b71 0x172252cc51d14af)) (q (w 0x17c417c4a5b8b4e 0x297e1ee856c94bb 0x71a530c12508f9 0x8a205cc02b0172) (w 0x312531c5e30c4a 0x42c21c82bb0142 0x56c23e82070482 0x181c33f833502ba))) (q (q (w 0xc2434b868d0cae 0xebc21c861e818b 0x5740ad82070482 0x57617487ac8217) (w 0x22ac23a80f70e29 0x11fa120c4bb0f5a 0xe5c3ce43af872e 0x49c09585e68873)) (q (w 0x9b413785e28c0f 0x127424c83508c3f 0x29961f888de893b 0x299e136826f039d) (w 0x1e8c007800d0edd 0x29ae17385e894d3 0x29a2523c027148d 0xe5c29b4a698012)))) (q (q (q (w 0x14fc1da83a294db 0x1b36366859c94df 0x217a534c7a314d1 0x84c4ad4a718bb2) (w 0x289a4adc0950132 0x15e2513c76f10e2 0x12cc0ba4a7384a2 0x7941334a758242)) (q (w 0x29e6319826494ef 0x72a53dc1030efd 0xb0c1554a7d816e 0x2a062ca858f14ff) (w 0x1652541c4210b29 0x2a16210858f0586 0x1652543c239120d 0x2a262108a850556))) (q (q (w 0x2a2e08180ff0ef5 0x13f4281821103f5 0x2a3e0d2871c951b 0xcd2548c22504c5) (w 0x442549c309033a 0x53c2ee4a95818e 0x21445f877e8bbb 0x23f40bf88a1010e)) (q (w 0x1004265891e952f 0x24b42418545122a 0xb6448b4a999142 0x219254dc8fd0646) (w 0x1c7c4508a9d8052 0x125439f4a9b9536 0x1ed42e58a93153f 0x2a8613888fd0642)))))))) (q (q (q (q (q (q (q (w 0x99454c82251215 0x2a84329884b0d86 0x2a6c044805500a6 0x1b454b86fd04e2) (w 0x1ed419189171202 0x2a32361c8fd0642 0xb6438f490b86ca 0x2284361818101ee)) (q (w 0x1b0e47e8323122e 0x22ca54bc4591141 0x23fc2c285970b7a 0x245414a82f70c8e) (w 0xc2454b84010842 0x46409e817d0e7e 0xc8448b87b50d86 0x228448088fd0646))) (q (q (w 0x1514519853c82fb 0x5f6255817c8c8f 0x1b0e38d80ff0e25 0x241a48ac36506a1) (w 0x178a519c1f103d2 0x1b142c246258c4a 0x2a663198262952f 0x241e19e84df120d)) (q (w 0x116a54dc4ab0ff5 0x22a44804aa1870a 0x16fc42a49019536 0x2a8447e8323122e) (w 0x2a8445448559202 0x21540bd817c9203 0xa4281417d91fa 0x2c0844027804e)))) (q (q (q (w 0x5f44504109800a 0x10b621d842c82fb 0x13fa42ac1ef0ff9 0x13343f848a18a26) (w 0x245e266858291fb 0x151254dc51d0ae9 0x1bc21dac53f076a 0x15b2551c0750106)) (q (w 0x20c47c4aa587c2 0x215642a879e954f 0x1d22554c3e10df9 0x2aae3df8767023e) (w 0x21aa556c5550a7d 0xf2a557c183013a 0xd6c1e74ab187ba 0x17544b54ab3903a))) (q (q (w 0x249649285cc92d7 0x205400680090cc9 0x340048772956b 0x1d8a55bc00f0f72) (w 0x343284ab986b6 0x1d8400787610012 0x16be22085ae9577 0x27ec1b64abd8b92)) (q (w 0x2b0626a8502957f 0x2af2561c4d509fd 0x140a562c3150ab2 0x10ec2154ac786a6) (w 0x120c4a483a49593 0xde01b810e874b 0x14fa4afc46512bd 0xd2c1fe4acb8ab2))))) (q (q (q (q (w 0x1d3423a870c959b 0x1fdc23a871c959f 0x2b4e1f6857a95a3 0x15da56ac8c50795) (w 0xe5c1e44ad78aa2 0x2b6e1cb83ca95b3 0x11ec1a989a90d09 0x2b762d085c89353)) (q (w 0x253256fc4cd0f49 0x1582570c3990726 0x1d922b0c5c9077e 0xf2c10d83970a82) (w 0xd42571c07504ca 0x28b21f7c3ef07ea 0x540184a2d8882 0x17d40e740158702))) (q (q (w 0x23c048823b002a 0xc618d85c8802b 0x15a2047c3471599 0xe0c47940918a0e) (w 0x8ee29084ff09fa 0xe0613e827f1575 0x17222fac03b021d 0x144c2bb4a2d945a)) (q (w 0x29ce2ae8a72959b 0x18cc46289f915c5 0x176426186970d1a 0xf441358aa3034e) (w 0x1bc41f9875d02fa 0x27e62ae89d507ee 0x1cbc0cf85d9109d 0xf444fc875b092a)))) (q (q (q (w 0x1bc41f9875d02fa 0xee41fe419f87ee 0x67c44c819f07fb 0x3144a749f98ec2) (w 0x1d7c3a781250986 0x1d6a062c5d90342 0x1d741a880c5091a 0x27e41fc83f102fa)) (q (w 0xc5418d87550e5e 0x1d841e8819f145a 0xc442e440c58aba 0x17644bf419f8b56) (w 0x16e24bfc4bb02fa 0x147c52b45718ae2 0x29445108aba93f3 0x2b8e2a885c894af))) (q (q (w 0x2b9637188cb075d 0x13c2573c3f706a1 0x1c1b7463b8c76 0x14ca574c42f1382) (w 0x11641b64aeb844a 0x2bbe02d823095db 0x75c017838515d9 0x2fc15380b715de)) (q (w 0x27f2576c4d5000e 0x10741a84af18a72 0xda4578839d15e7 0x13543b08aed0ca2) (w 0x10aa17fc2ff00b6 0x1942576c36d000e 0x2bb2578c36b084a 0x19421cec351073a)))))) (q (q (q (q (q (w 0xd141b4899b084e 0x16543c48af1073a 0x1d8429c805b05fe 0xe8432842ff89aa) (w 0x99a1ceca07084e 0x170c2c74539911e 0xd941b4839d140f 0xbfc1da853f068e)) (q (w 0xed4579839d89aa 0x2bb626a876105fe 0xe8c00289dd06d9 0xed41ce835115da) (w 0xbfe26a876105fe 0x1d844c084d513b9 0x1b321cec2ff13b2 0x1b4c2b383d907aa))) (q (q (w 0x113c33d86770bda 0x10fc089870f08d6 0x1d9c2c785cf0802 0x260421885510b4a) (w 0xdb42828023005a 0x12c41ce87591312 0x1d7c3ab87610eb6 0x1dac1a984d50afe)) (q (w 0xe7617f89d90a8e 0x27643b0841d1301 0xe761ce84d505fe 0x98c551826b012d) (w 0x15ec3b343b584d2 0x1bc455183cd07c2 0x2784017446b812e 0x19bc235820d1576)))) (q (q (q (w 0x246c02783b50c62 0x86c4ec824f06a6 0xe141c182ff0a8a 0x7941b288a3070e) (w 0x13e26a839d13f6 0x1c3a1dac427140d 0x2cc235c11305be 0x191c15485950172)) (q (w 0x169c55d81f70ea6 0x13542a289d9049e 0x13c32883b50e66 0xd941b4838713f6) (w 0xbfc4ec839d068e 0x13e45c84d50ed6 0x8bc54689e11575 0x13542818211000a))) (q (q (w 0x8c205cc04f1092 0x8be2d38591054a 0x140c108824f1576 0x2e4027884909aa) (w 0x13540ee822e85ff 0x1b44328422f8172 0x1c1538a8c86d3 0x14a21b4c50306d2)) (q (w 0x16442d082ff139e 0x2e41b48595084e 0x8441178abb045a 0x13c42484d50a06) (w 0xed60628578873b 0x98c42586bb1549 0x9c04b86f104ea 0x173c1c4838d0ca2))))) (q (q (q (q (w 0xed43b38529073a 0xda42c885a10ed6 0x2aec124824d045a 0x86c05c82ff045e) (w 0x140c10881e50a0a 0x9e027884909aa 0x140c546802b08d5 0x164415082c10ea6)) (q (w 0x14a455d838d0b4e 0x22e42a885590ed6 0x13c42485030422 0x9e26a80270a7e) (w 0x116a027c05902ad 0x16fc3b5405985a2 0x133442986e68173 0x8be23a870e82af))) (q (q (w 0x132449e838914a5 0x163405f82ae84eb 0xd6c27a42ff8586 0xe761c6809686d3) (w 0xed622b838512f5 0x1d62235c36f08b5 0xb3c53f456781fa 0x106422c858f016e)) (q (w 0x9c3b442cf8f12 0x18c60c28a2a8b1b 0x115c33bc3850b7d 0xc7c19187548d9b) (w 0x1bc40d3875c8da3 0xf743d4484b90d6 0x21ae10d854090a7 0x26062f986bb14bd)))) (q (q (q (w 0xeee1d883bb0a81 0x5da4e7c0cb022d 0x20c0ba4a078106 0x184e30981789457) (w 0x222618481a11111 0x294e07680f30edd 0x294a4c8c4e91321 0x12cc4ca40f581ea)) (q (w 0x1b7600786dc932b 0x24da257c4af1495 0x12c436c49378962 0x292e25c89a08db3) (w 0x1042259c4b310cd 0x12dc50a44118962 0x252e0c2894a90cf 0x29c250ac4b71471))) (q (q (w 0x71448344ad895a 0x25a62ea8968920f 0xd0a51cc1dd1589 0x12c437443438676) (w 0x9d627482748dd3 0x261a358c4b10d61 0x12e43c649878baa 0x28ce0df8a328f1b)) (q (w 0x1a3a285c4e10a15 0x12dc3ca468f8ba2 0x1e5625a89a6896f 0x25a24d3c4ab1561) (w 0x12ac4c349698956 0x1bce25886f2930f 0x1b7a506c3451419 0x1d41e64a538612))))))) (q (q (q (q (q (q (w 0x12a6254835b07be 0x13ca52fc7b9156d 0xec41d14a71899a 0x2ac6275899a94ff) (w 0x15da55bc4e7069a 0x1d92562c4e909d6 0x2bbc29e4aed872e 0x8c2578c53f15df)) (q (w 0x230c4ec805b0492 0x143e4f5850e93b3 0x1a621acc3591299 0x2064004800d001e) (w 0x2afe55f850295e7 0x1c3a020c38d0081 0x102c2c045678ace 0x2bde2d78a3095eb))) (q (q (w 0x24006800f0399 0x3c0e34af989ce 0x193e30c864e838f 0x179a57dc42112f9) (w 0x25a208dc11d0236 0xe843434afd910a 0x186030815e8d0f 0x13da0afc3890b7d)) (q (w 0x9c3b24aff86b6 0x19bc1e740278ed2 0x122449d4b0190be 0x40c3614b0382fa) (w 0x3c3894b05888e 0x1c8c0048723001a 0x3c00481c8960f 0x2c2e08f873c9613)))) (q (q (q (w 0xba586c1750966 0x26c42884b0f8a26 0x2c461cb87e89363 0x2c2a589c3f106a1) (w 0x35c38d4b0b825e 0x8943d34b1581ce 0x17444274b178f2e 0x3c004877e9633)) (q (w 0x17444284b1b801a 0x494097872e963b 0x2b662588ad8963f 0x1e6a375c4b10dd5) (w 0x2c8658a871501b2 0x12ca56dcadb0f4d 0x2c6a591c26510c2 0x243314b1b8ff6))) (q (q (w 0x198e404800d001e 0x29d255ac00f1569 0x2a642e645ef8bde 0x1eb40f788209533) (w 0x2c9e1c2882e964b 0x2132594c383105d 0x1e42426c9690106 0x20c1e747918972)) (q (w 0x11c5434b2b86b6 0x18c2596c26704c6 0x8b45654631823e 0x2cbe041875c9597) (w 0xb32598c2730669 0x2cd60518b338526 0x23ba59bc5ab11c1 0x125439d4b398106))))) (q (q (q (q (w 0x9d42df4b3b8fae 0x7bc40d42758b7a 0x2cf613388690f4e 0x2cfe2eb85d31055) (w 0x26404a82130505 0x1c940c787629683 0x2d1605b84589687 0x13225a3c35b0799)) (q (w 0x293c23f4b498362 0x2d2e4de873a949f 0x2d362ec87dd1112 0x8a24d0c12f1341) (w 0x2d3e1318267008e 0x26224b6c47112d9 0x7d24c4c4fd0706 0x2d4613182650032))) (q (q (w 0xcd4183830514d5 0x151c3604a6b84e6 0x178c3108b5096a7 0x2d4649085328c43) (w 0x176a5aac20d005d 0xf744284b578256 0x297652e85cc96b3 0x2d6e264849907dd)) (q (w 0x6243ec86f90e76 0x1f740c181970326 0x16543c4842a96bb 0x217c33989368f13) (w 0x226c4a0897696bf 0x2d8e1f784c896c3 0x1dda5b2c0e30bb5 0x2b5a5b3c3190636)))) (q (q (q (w 0x27544de4b698a2e 0x22e44534b6b8aba 0x2dbe236866096db 0x24da5b8ca4b0df1) (w 0x27544544b738d02 0x2dde2ec86de96eb 0x282a21ac4350b3d 0x215c5254a0b8b2e)) (q (w 0x18aa5bcc4c30d2e 0x88c2ed4b7b8106 0x2dfe1fc897496fb 0x13cc27b83790a21) (w 0xa4c59a89769703 0x132259ac5cd0c7e 0x2e160d98b8387f2 0x178c5abc12716ad))) (q (q (w 0x2d9606e8b64970f 0x88c0f681e70515 0x11c425f4b89843a 0x249611289249717) (w 0x2dd25c6c4d109ed 0x2b5c3f14b8f8aa2 0x13d413582730a0a 0x179400b801f04ce)) (q (w 0x1f84111821d039e 0xa5449282f5059a 0xb5c16a88b90fca 0x1914319863f0dae) (w 0x1b8c2e686e5166a 0x5f43ba87db0f8a 0x1e6c0f787d90bb2 0x161a59ac7b1114e)))))) (q (q (q (q (q (w 0x133c21ac583086a 0x178c2f4861b0d9e 0x2e4e16b82d51723 0x1b145cac2f5043a) (w 0xa5449286e30c8a 0x1dd43ed88b90fca 0x17640be879b0f62 0x2cd445385b10fb2)) (q (w 0x132c49584f2966b 0x168425084950e66 0x10dc4484b9783de 0x29c2c2859f1676) (w 0x88c17880170bca 0x17a413182670d9e 0xb5c1948327039e 0x2e5c3f28295059a))) (q (q (w 0x1b14319863f0dae 0x7bc37185cd0dca 0x5f43ba87db0f8a 0xc1418387d90bb2) (w 0x167e2d883090e76 0x1f742d08a411379 0x2a445c948918fbe 0x290614a8307064e)) (q (w 0x2a4609984950fad 0x2a442f281311675 0x10d4267822512f2 0x178c2f4861b0d9e) (w 0x29040f681e7039e 0x1b8c2e686c50c66 0x167c44887e5052a 0x5f43ba87db0f8a)))) (q (q (q (w 0xc1418387d90bb2 0x229c2d883090e76 0x167e3cd87b1166a 0x160a448c957124d) (w 0x1a740e784cf0b36 0x2a4615585909483 0x2cd603e80770bc9 0xaaa59dc21d04c5)) (q (w 0x15442bc4b97817e 0x1f8c37c83f91733 0x2e6e135827304e2 0x13225cec1b30991) (w 0x127c39d4b9f8306 0x1d625d1c3091743 0x228c3094ba59642 0x2d942f146138eb2))) (q (q (w 0x25e43098223043a 0x228c3ba87db0f8a 0x16e2309c7590106 0x47c5d04ba791a2) (w 0x1f9414a86129743 0x184e3ac8ba10f36 0x98c59a821d039d 0x5cc0ba82cb01ba)) (q (w 0x1924325889d115e 0xccc19583311246 0xb545d086130b96 0x1d645b687e505ae) (w 0x1ec43ba87db0f8a 0x2262195c59f0f36 0xcce0d883319116 0x127c24485d716c1))))) (q (q (q (q (w 0xb6438d83330fc6 0x2db43f282951746 0x1e6c3d887dd0656 0xe5c527432b8b3e) (w 0x167e19187588667 0x15022e5c4d5157d 0x285a309c24904aa 0x157e2bc857b0abe)) (q (w 0x157c50bc3f115cd 0x2b9e11282f48abf 0x2d8613f827d0eed 0xbe417a80a91475) (w 0x2db60cb859e9477 0x2e863f382e90e35 0x22025d4c4cd0b0d 0xf74443488181de))) (q (q (w 0x1ddc1288af6910f 0x2eb601d81129757 0x17245d7c3030dbd 0x24725d8c5d90b4e) (w 0x9ac5d884d915de 0x1f740ec81dd11ea 0x2bbe2a887d902fa 0x1f642ec817d175d)) (q (w 0x2ec61e88b18975f 0x5f43bb821510ee 0x7941694bb38fb2 0x18cc5dac0d104ce) (w 0x1d6403885cd11f2 0x28c437c858b0646 0x924128827d123a 0x17640be826b1766)))) (q (q (q (w 0xc722c5c32b0fb2 0x27540eb8a2d137a 0x1f742c58b9911ea 0x162e57785510fce) (w 0x16c118824b15ed 0x162c26c891d0a7a 0x11fa2c5c55115de 0x190c33f82f9131a)) (q (w 0x1cec18483350ca6 0x22a44de87d71282 0xfdc49346438fba 0x9ac14086430cff) (w 0x2ec45cc498d8aa2 0x1ec40ec81dd131a 0x26363ec85d902fa 0x27543bb824b1459))) (q (q (w 0x27644618b9916d2 0x2d324ecc5510fba 0x83443b83d112ae 0x1f640be87b10a2e) (w 0x27664ec8bab04d6 0xc8c3ac811f0c21 0x27545168b670e76 0x26344ec8b9916d2)) (q (w 0x1ec43ee85510b16 0x1f642ec817d0656 0xc245a5458b8fce 0xf8c1f38b6e8c23) (w 0x1a3443784c114d6 0x26362f9865307cf 0x1f142c587e304e6 0x5f43d887750fb6))))))))) (q (q (q (q (q (q (q (q (w 0x162e3f387d90bb2 0x148401f83d1071d 0x26f43bb8b1913a6 0xfe3ee85c90b4e) (w 0xe410c856f0135 0x1d437c827f036a 0xc0c03681e5007e 0x1b7c43482630e76)) (q (w 0x1734319822514a6 0x28ea01fc7b10bb2 0xfc2b7c26d064e 0xb143ed877703fe) (w 0x17342f882250656 0xfe2bf87b10bb2 0x9f443480750df1 0x75c2ae88f504d6))) (q (q (w 0x1ec42e686330fba 0xcac4f0803e83ff 0x26fe4df854e807f 0x1b7c183830505ce) (w 0x10c41ab862893b3 0xfc41a886b509e2 0x275437c854f0a0a 0x9c413685770af2)) (q (w 0x151c1d589d904d6 0x1f942668aeb0a6e 0x158c5d081ff007e 0x1dd43ee87db0f8a) (w 0x1ab43ef82250fce 0x5f437286d70dc6 0xfe3ec85d90f62 0xfc3f1827307cd)))) (q (q (q (w 0x1f1426b85f30ca6 0x17640be87750fb6 0x1f843d887e70fb2 0x7fe1d5854e807f) (w 0x1ab41f3caeb0a6e 0xc1417386208aef 0x173436f8633060e 0xcac16287750fb6)) (q (w 0x1f9c3ec85d902fa 0x276627787b1044a 0xbd417c81230539 0x192449083e68247) (w 0x132c39d86b70246 0xac44f083190bd2 0xcac16287750fb6 0x48e2bf87b1044a))) (q (q (w 0x255c1b680350431 0x145c0fb857b0a02 0x14541fb857a806b 0x17242ad892e8433) (w 0xa842d381230b26 0xcac3ee80350eee 0x184201ac2190ac6 0x250419941238fba)) (q (w 0xc6c1a8848d0fae 0x15742bc8a2d07e2 0x8943ee8123006a 0x167a01ac2190f62) (w 0xcac3d8873b023e 0x8943ee82f9137a 0x17c430882190f62 0x9c437c82190b9a))))) (q (q (q (q (w 0x5f43ee89d904d6 0x1ec43f087d90bb2 0x9cc36f403f807e 0x9cc2ec898c8247) (w 0x1f9c2c5803f0fc6 0x1ec43ba87db0f8a 0x2daa01fc7d902fa 0xc24118873b0492)) (q (w 0x247429e86df00b6 0x1ec43ee88b909b2 0xd421f3c5510bb2 0x275437c83f1146a) (w 0xf9c13582711732 0x26fa1f3c7dd0aa2 0x14dc13183ab03d2 0x1b9c356889d15d6))) (q (q (w 0x22e43f284cd0dc6 0x1f6c36f8307060a 0x1ec411285630eea 0xeac35b854e8b17) (w 0x184657585370bd2 0x1b8c49286ad051e 0x1f6c45c87e5099a 0x1ec411285630eea)) (q (w 0x19262c5826d04de 0x1f9426685770dc5 0xc142f488b90d6e 0x162c137826d0c92) (w 0x1f7c1f387e1044a 0x17643d887750fb6 0x1f640be8a1b0ac6 0x1f8c1398bae87cf)))) (q (q (q (w 0x2bc22bbc03f07ce 0x13642f986bb16a6 0x1f642ec817d1172 0x1b41ce85be8b17) (w 0xf441f582650df2 0x86c124824d113a 0x190c29f86e7109e 0x162c2ac8add09b2)) (q (w 0x1f642ec817d0f62 0x9361f387e304e6 0xe763ec817d110d 0xfae2df85191379) (w 0xe7419a83090e76 0x1f642ec87b10fba 0x162e28c85be873b 0x9cc2bb839d0499))) (q (q (w 0x93601f83e70fc6 0x17a414c86cf0869 0x98c10180491466 0x1b1444e853710d2) (w 0x133437186e70d5a 0x1dd43ed87c50fca 0x1254399439d844a 0x1cec1ce85a10f0a)) (q (w 0x1b7c1838309060a 0x9cc2d887df09ae 0x2dda1cec7e10fc6 0x1f741f5457784e6) (w 0xe742bb83090e76 0xfc1f387e3049a 0x1f642ec817d0f62 0x93633f89bc807f)))))) (q (q (q (q (q (w 0x133437186ad0a6d 0xcac5b6803e873b 0x745ab403f8fb2 0x20c134817511f2) (w 0x1b9c44e885f115e 0xfae3558b8087cf 0x15de19583231145 0x28aa321c0830965)) (q (w 0x2e8c19a4649825e 0x2dc2451c5d3110f 0x1cec38d81b716b6 0x174c3ee8a5305d2) (w 0x167c30486428e77 0xcac5cd88a30ca6 0x228e3d887e7007e 0x1cec4a0cb3514cd))) (q (q (w 0x22bc14782990966 0x1f6c3e2885f12f2 0x4bc11285d30eea 0x1cee0418b228533) (w 0x1e143bb852106a1 0xd42ae84d713c2 0xfe42bc857b14ca 0x9bc13687e30df2)) (q (w 0x1cec135827304e2 0xcac3ee82990fca 0x1f843d88225007e 0xcac2cf87e71146) (w 0xa660418868806b 0xfc01a84890fad 0xc8c3248758806b 0x1f5c3d886090656)))) (q (q (q (w 0x1f8a324c03f0912 0x2e6c44385d711a6 0x190a39dc03f0f62 0x4bc17c864b115e) (w 0x1f843d8859f044a 0x192e39d832b0fae 0x192a39dc1b90991 0x194c01f87b11746)) (q (w 0xfc24480350c92 0x2d742cf40358aee 0x132201ac32b006a 0x99201fc49907da) (w 0xb6c39a457780ea 0xa7e2fd829e8b3f 0x4da2fdc3530a01 0x1ea209bc5e10bfe))) (q (q (w 0xa7a324ca690a3e 0x173214fc1c30152 0x193c186464b94f2 0x193e1ad864c861b) (w 0x16fa3ebc2d50bc5 0x2b32291c3510a46 0x1c1a12bc25704a2 0xf32443c3df07ba)) (q (w 0x214447c866f0896 0x20c3a948a390be 0x24440ae8714931b 0x27660f285fa82bb) (w 0x111c59080db0e1d 0x28ae1168aac93c3 0x11f2535c00d1611 0x15b253cc6730892))))) (q (q (q (q (w 0x7bc45246bd8d7a 0x9f413f86dc914b 0x217c53c8944955b 0xd6c0ab4a79929e) (w 0x205455a4aef83de 0x9c403a862a956b 0x1c2c16d86f48c57 0x2d2e19a82711613)) (q (w 0x1b025a6c5210af5 0x1a4c4b446c184e6 0x1a4c4b54b538d82 0x29244b4469392d2) (w 0x4843f94a4987ba 0x2dcc53a4b678e92 0x2dbe18585e896db 0x29d25b8c5d90fb1))) (q (q (w 0x2ac2ed4b7390ae 0x1ec1e1847f08f6 0x4bc53c4b778102 0x7bc29c8b4694f3) (w 0x2e6e14489768a73 0x192a5d0c8af0959 0x192e5d0817505e2 0x16de27284e10b6d)) (q (w 0x2e863b582db0ea5 0x11fa5d1c8af14e9 0xc0c4ed4bab8752 0x2ebe097879693b7) (w 0x209a5d8c0cb0219 0x176432549139226 0x17f4075464b832e 0x156418d8adc9767)))) (q (q (q (w 0x2ee60658110976f 0x187c0ba82f107cd 0x1764256864b115e 0xf9e1828083032e) (w 0x252256c62d0599 0x175c091462d80c6 0x192e06888368247 0x25da41bc4cb158d)) (q (w 0x25a43d44ac7852a 0x6840d386ee9777 0x2efe26584f6977b 0x11f25c5c3d71715) (w 0xda2203c47f080e 0x186c30f436983de 0x2f0e02385e49783 0x2bca2cfc59f0e99))) (q (q (w 0x1a525e2ca6905b6 0x2f1e0068009001e 0x4422ddc51b0b75 0x8945364bc9819a) (w 0x118c1eb88509797 0x24007868a979b 0x102c2c34bcf801a 0x6845294bd1852a)) (q (w 0x83c36d4a538bb2 0x4c409985e48db7 0xf4c1eb894c8267 0x148e51a8522929b) (w 0xd66228835908a5 0x1dc1ac816f129d 0x1b9433c846500fa 0x12fc0b68baa80ef))))))) (q (q (q (q (q (q (w 0x1a344658077129e 0x1de23285f30dc6 0x29aa0b6c22505f5 0x7bc538416f8492) (w 0x62c5b9868885f7 0x4843c64359926e 0x2684382478d872e 0x29d24d0c7bd0eca)) (q (w 0x100437946d58daa 0x1efc112882296e7 0x2f4e04187549757 0x25825eac3dd0da9) (w 0x151c42e4bd78316 0x26843f8485d8436 0x2f660d287289343 0x2f6e0cb81a50e1d))) (q (q (w 0x1c7438b86430e1d 0x34004877a97bb 0x20445e74bdf801e 0x2f861ad881c979f) (w 0x1fca5eac08317a9 0x2f7a5f1c7bf0c86 0x11d43e14bdf8fda 0xf7441e4be58e2e)) (q (w 0x20f625d84c10986 0x33e0b48443019d 0x2b3a221c55115e1 0x2b52567cbe517ae) (w 0x71a56ac68d07be 0x1d32004c00d0012 0x71e41587f717aa 0x1eca5eac3dd0ecd)))) (q (q (q (w 0x1af25ebc7370242 0x249441346bd8a0e 0x28cc54c4be78f86 0x258441f873c97d3) (w 0x2f1e3a18bc697d7 0x119e39484670fc5 0x2c12020c2170081 0xb144f04b0581ee)) (q (w 0x2d1e25a8b4693c3 0x2982507c5d7141d 0x12d45954bed894e 0x2ce625c8b389657) (w 0x2424b6c4ab12d9 0x17445c540918b9e 0x23d656288f49717 0x2bda287c4e10a1d))) (q (q (w 0x70c5c44af783ba 0x2fbe0da8b5a9713 0x26fa3c6c1870f19 0x176444449bf89c6) (w 0x2136255884c9113 0x157a145c1c30515 0x12e4553455f83be 0x12d625a8aee954f)) (q (w 0x2c02253c4a70da9 0x77c5b546d58962 0x2c062588b7695df 0x25b200ac1c10029) (w 0x12ac5c5496d8ba2 0xebe25883ae8957 0x1b02524c5d51491 0x9f42af46c18bae))))) (q (q (q (q (w 0x2d4e2eb8b528abf 0x101a253c18b094d 0x93c53544078962 0x29ae0928746849f) (w 0x1c3a0c6c18d0ddd 0x6143a4496592ca 0x6140c64b6b8ece 0x4943f7418592ca)) (q (w 0x11943da418d8e8a 0x2dac39447b18f62 0x2dde09283ae96d7 0xd4249ac93507dd) (w 0x40fa49ed93da 0x70c30a829d0c46 0x137c2718aea8003 0x8fc15a82010002))) (q (q (w 0x21a40b682f904d2 0x1914356889d044a 0x5b6097860b0c1e 0x259439781990de1) (w 0x11944004185830a 0x1f0a100c82b0fc6 0x2c2c3ad423f8f62 0x5b432142b5963e)) (q (w 0x190c3ae416d8106 0x185610781fc85f3 0x1c5a3d8c27304c5 0xc8c3b34965834a) (w 0xd25f8c1971717 0x2fce06880fd08a6 0x26025fac3230ec5 0x26060cb8bf50a0e)))) (q (q (q (w 0x15b2440c0fd1101 0x17cc4374a45948a 0x26025fac3dd04e6 0x4324c0cbf504e6) (w 0x26f25fbc0c7036a 0x116401a4bf98076 0x22bc5f14bfb88ca 0x97452e4be390be)) (q (w 0x1d240ba830914a6 0x1d9c5f184951556 0x1efc42f88af0646 0x26045f88981063e) (w 0x3f4567870e9303 0x20fc5684acf81a2 0x34407e870f17ca 0x3444a2856697c7))) (q (q (w 0x2f9620c85928acf 0x2fc60d081970e5d 0x19425fec1970ec5 0x2fc409f8bff832e) (w 0x300e01d80949803 0x2f0e0e780171785 0xb8c173823702ea 0x25145298a5d115e)) (q (w 0x1daa602c30910be 0xc8c3fb87c30c86 0x1d3424a885f115e 0x1f0c415827314a6) (w 0x1162603c981063e 0x12543a649cb9396 0x217c33989ca9813 0x302e4a280d11397)))))) (q (q (q (q (q (w 0x301c0cb83230ed5 0xd1c23549819302 0x7142c3446b885e 0x11ac22c4c078386) (w 0x2ea62058ba8981b 0x1de3b480770965 0x10443dd86430ec5 0x1f043c780768823)) (q (w 0x16dc1918411103e 0x19f4457803508ca 0xc7c372884510be 0x10460828be280ef) (w 0x11d4208846b17f5 0x22bc03b846b929e 0x1de18f800b10be 0x211601a8465129d))) (q (q (w 0x11ae42f88af08d5 0x303e1cb8bd3079d 0x1ef2608c75106a1 0xd4c42f866f181e) (w 0x12cc0368094981f 0x3044031803b036a 0x1c9c4d0876510e6 0x2fb4379880d0e8e)) (q (w 0x2fec22d8401181e 0xb3c4a784750822 0x217c45786730646 0xc7c03b884509ae) (w 0x274c1b740779302 0x11d401a841108b6 0x217c4a788af08ca 0xc7c03b89810aa2)))) (q (q (q (w 0x274c4398c1080ef 0x2f8c607845a859f 0xc8c4a78475047e 0x268642f88af0976) (w 0x1d8438789a31821 0x272c1e8812f0ca2 0x2cc08949cb909e 0xd1c1c3842f17ba)) (q (w 0x2fec19189cb08b6 0x119423a80350822 0x217c45789a1129e 0x2ce18f80771302) (w 0x28f43b986430ca1 0x253c2328323006a 0xc7c03b885f115e 0x92c57b40b38166))) (q (q (w 0x13644d0c443123a 0x272e4c080b3063e 0x7260e681c91239 0x28f45eec31f1089) (w 0x260405989cb0392 0xecc1d1407780ee 0x116c4d182ce8167 0x11ac080894f15a2)) (q (w 0x89426685330a8e 0x1b8c35689a10fe2 0x1ecc3f787ed1302 0x1dc5ee87f509b2) (w 0x9ac14c42cf863e 0x2a8443b857b0fe2 0x21cc1918c110eb6 0x10445fd845b0832))))) (q (q (q (q (w 0x22bc319894f08ea 0x1ecc3f6885f0b9a 0x1dc1678981108a 0x92c2214077863e) (w 0x171c5ba4299923a 0x7f647981fc859f 0x11d45fd8495159d 0xb4a235c465006a)) (q (w 0x15ea2d9c5b31356 0x23922e3cac51202 0x171c13583350b66 0x213c56783d103fa) (w 0xc8c2358401092a 0x253c2328475006a 0x1b9432988af11fe 0xc7c4c085f310be))) (q (q (w 0x41423541fd80ee 0x119401a842108b2 0xc7c42f894f115e 0xe3a03bc07703fa) (w 0xd201ec521007a 0x119423a8bfb0822 0x2ec05e859483fb 0x69c0d286ec8823)) (q (w 0x16ce1d7876488d7 0x23a43b28bcb0ea9 0x65c37186ad0eb6 0xc8c5fe831f1342) (w 0x171e26c80771302 0x21165f881431801 0x1b9433c835b17e5 0x2fa2439c46517b6)))) (q (q (q (w 0x4c41968307060a 0x8941448979124a 0x1d6c26b87650f12 0x169c4a848e98eae) (w 0xd6c1c0844f0542 0x23a42a88a2311ea 0x21cc2db81970eaa 0x212c0c1803508ca)) (q (w 0x17cc3698bdb0976 0x10c5fe86e50cf2 0x1d945b984588543 0x2a8443b48738eb6) (w 0x18d458948e99822 0x1d84250887311d2 0x2ffc15080fd032e 0x12ec4258bdb1302))) (q (q (w 0x23a603b832317e2 0x1004212895f0069 0xa9c07780c70182 0xc7c372867911d2) (w 0xc8c5ed8bf117fa 0x21ca212c5c700ee 0xa8407e819710f2 0x26045ff804f00ae)) (q (w 0x13e03b884517b6 0x2bc16986150219 0x2f6c02780bb016a 0x60c2e384250646) (w 0x68434a404f80ee 0x2be45f803480af 0x13c191849517e1 0x65c3b0404f80ee)))))))) (q (q (q (q (q (q (q (w 0x2ee32187c280ef 0xaf414784050b09 0x12dc17583a90cc2 0x36459588a3179a) (w 0x19bc40b87d50f26 0x281c04186e511fe 0x28ca150c85f115e 0x244c5f38269051e)) (q (w 0x173431988170faa 0x49c13689a10f86 0x20c1f381750dbe 0x217c457831f0f86) (w 0x205c3ea87931302 0x10c191876b032e 0x20b426c88210d32 0xc7c05d42bd809e))) (q (q (w 0x1dac0cb885f115e 0x2ee02787f70646 0xd6c1d08bbf0a89 0x1f9c10d891304b6) (w 0x81c13689431476 0xf9c50386df01a2 0x173445786d70be2 0x1f543c9885f0dca)) (q (w 0x1f0c2bf8197102e 0xb1415e80bb063e 0x1a64191876b1042 0xa8405742bd809e) (w 0x344095820704da 0xf9c55381750dbe 0x22bc18f87c30106 0x1f543c982c510be)))) (q (q (q (w 0xc8c3b58197102e 0x13c4168821057a 0x19bc59540af8176 0xa8641087e710be) (w 0xa84175c1011285 0x2ec21384830722 0x13c191876b015e 0x12e43ad40af857a)) (q (w 0x12240be40bb8962 0x283a05dc0bb0543 0xc8c05d42bd8a0e 0x10162d28be487cf) (w 0x43a212c89902f9 0x13ac2ba443f887e 0xe141b744b189d2 0xd9402c850086df))) (q (q (w 0x27845d244b78a2a 0x23cc01081fa8973 0x8628a8501071e 0x1c321c7c19d0dd9) (w 0x10922d2c6ef0346 0x68c37744259266 0xb6c3d445c78336 0x1a5607f8a3e8c2b)) (q (w 0x18aa1c7c38f0e19 0x2116184862b844a 0x2692439c17b1541 0x2454417487984f6) (w 0xf9c16c89389147 0x5f405d81b11606 0x1bdc50787be91d3 0x1bd450787a891e7))))) (q (q (q (q (w 0x5f424488e89203 0x24e20bec17d0992 0x275c49d83e705be 0x226c05d84250706) (w 0x236205dc90502fa 0x2ec2128a090712 0x1a2a05dc89b02fa 0x115a0a4c149029a)) (q (w 0xa8405d414d8706 0x5f629285be8177 0x266a150c3210655 0x171c1c743e78aa2) (w 0xa4012845a871f 0x64c0c486ee884b 0x1d6c37987648b8f 0x2ec097847c9137))) (q (q (w 0x100441f868111d3 0x2b444bf483f81a2 0x302a482c7e90e3a 0x65c3ff4915825e) (w 0x24e60d386fa9267 0x1d6a49dc1a70e09 0x24cc3b24951832e 0x1d6c0c4873c9267)) (q (w 0x25fe0c7870c92bf 0x253a4c0c1a50e4d 0x139c55849a38176 0x1fc431586fa934b) (w 0x24ee49d87fe8c57 0xf7c03a8ad50985 0x168c4c549ab8176 0x1c7c0d186fc8b47)))) (q (q (q (w 0x1afc474446b88d6 0x1a041d749cb8802 0x9ac1128b7a93c3 0x7bc3178268941f) (w 0x25443f4462f8176 0x147c2aa8aba947b 0x25ea2aac57b0af2 0xf7c5bc4ab18876)) (q (w 0xee446f4acf8176 0x2ec57287fe91bf 0x1d461dc875095ab 0x2b961d9861311bd) (w 0x226a4f6c8ed13d9 0xfd4264489b91d2 0x1a6e042869a9607 0x10cc1e983d70685))) (q (q (w 0x2bb6576847a8867 0x26e24c7c425131d 0x1afc53049b98176 0x25fe0c4897e9627) (w 0x1fca5bac3230f3d 0xbe43f44b7987ba 0x116c1b2889885f3 0x2dee264817b0962)) (q (w 0x2ec3798a610e8d 0x11640828a80974b 0x232c5d24bbf8d2a 0x1bea5d2c0bb0dc6) (w 0x2e9439e87f1108a 0x135c5df88458802 0x13240c181b316f6 0x125c1f6849f05da)))))) (q (q (q (q (q (w 0x2dee176849f113e 0x1bea422c84513d9 0x1fdc3f787f3057a 0x2ec2f98ba50d76) (w 0x211426b8bbf0802 0x6ce17681830366 0x195c39e8a930df5 0x24a405d85cd174a)) (q (w 0xaf61c184570802 0x227c0d984c907de 0xe0c4eb41b385da 0x2dec0d948459692) (w 0x227c44c84970936 0x1d920d9c2ed093e 0x2dee58f83af0c86 0x2dec3ad80831619))) (q (q (w 0x1b8c42f88cb115e 0x2dee05d888b0306 0xd9428080590041 0x2dec44c4bcb8a2a) (w 0x6cc176849f113e 0x11640688bea96f7 0x2e941d784010eca 0x22bc37188cb163e)) (q (w 0x1c725e6c0bb10be 0x2f765e687f705d2 0x2f740c18b030309 0x1bec5858a4a830b) (w 0x217c5e688af0eb6 0xfd44ba4b038176 0x60c15e84c892eb 0x2dec0c289751606)))) (q (q (q (w 0x127c44f88990366 0xc24199418585da 0x1d344138913024a 0x6ce05d82ed0ba6) (w 0xed215ec5d30fed 0x2192199caa1107e 0x6cc15e483f86ce 0x17ca0c2c49f030a)) (q (w 0x294c3f441b38176 0x10542008ba50e7a 0x238446f826b02ba 0x10540ae48658176) (w 0xc8c43284a50876 0x209c4b7872690cb 0x217c37988850ffe 0x2b444a7496f8176))) (q (q (w 0x25bc581c0bb0fd2 0x13a40174b7b91c2 0x2dea5eec4e703b6 0x2f2c4eb83f708d6) (w 0x10045ee89bd06ca 0x128425189ed0646 0x1ffa5bdc18510ca 0x25bc37989819302)) (q (w 0x1c124b7c8e1120a 0xf7c1b381810d36 0x11f426189bd0232 0x232c442880d0ffe) (w 0x2ec371885f0de6 0x2f8e16d879c97bb 0x23845ee8be58fee 0x6041b3869a97cf))))) (q (q (q (q (w 0x203408c89bd1276 0x1a6e05d86f308fa 0x1b8c4658be717ca 0x6a407b845b0646) (w 0x135c5df840112de 0x2384176886516f6 0x219605d8695030a 0x20f43ff8b770e7d)) (q (w 0x1b8c42f88cb110a 0x293a49dc8e10176 0x2c4411281250612 0x2dde05d87ff0e7e) (w 0x24ec20a84011749 0x9cc444493b91c2 0x1cf43f487f307ba 0x1cfa444c0bb1276))) (q (q (w 0x4941a987491066 0x19bc20083af08ae 0x1b8c42f8ba51196 0x260249dc0bb072e) (w 0x2e9449d8401082a 0x1cf40d087e89277 0x61447088891276 0x275c4c0488990ca)) (q (w 0x208c4de896906ca 0x1bcc442880d0ffe 0x100447080bb10be 0x24ee25184a113da) (w 0xd944eb8a8f1605 0x24ec3f687e9137a 0x2224432818511c2 0x2f74465869a9277)))) (q (q (q (w 0x3dc22d80bb0dc6 0x614470896f0352 0x2efc20088890d2a 0x1a6e176893b09ae) (w 0x24e40b280850129 0xd9c42788830ef6 0x6a407b8635070e 0x24144de89d707ba)) (q (w 0x1a6c3f687e90fe6 0x238434a88651112 0x1d7234dc0bb030a 0x232c3ff873f126e) (w 0x2ec5e686e317e2 0x2e6c202477b91c2 0x1bec5078a65094a 0x6841848b0b159e))) (q (q (w 0x1cf43f487f10eb6 0x61405d88e10ef6 0x6243ae44058d36 0x1fca432cbf10e7e) (w 0x21943bd87e91426 0x1a6c0c288e1080a 0x26543ae44058176 0x26f23bdc7ff1622)) (q (w 0x1652441cbcb0962 0x222622c8a81016e 0x222406881fd1081 0x135c44d840108b2) (w 0x213c4a783d11106 0x217c46588af0ef6 0x61447082ed0dc6 0x7f605d84050d36))))))) (q (q (q (q (q (q (w 0x100422c80fd1111 0x220c26b889b1083 0x2f6c03b89bd07ee 0x101447082ed0ef6) (w 0x1afc34d81851096 0x2ec0c288e103fa 0x45407e879c83fb 0x1bec0da803b05b6)) (q (w 0x253c4278ad107be 0x2ec3f689bd0fee 0x7f43f48951120b 0x101434d818511c2) (w 0x3f426b888883fb 0x226c200845913da 0x232c442877b107a 0x2ec17686e310be))) (q (q (w 0x2ec4748aec9277 0x1284251893a92df 0x100435f896e9277 0x128425188e113da) (w 0x21045ed46bf8176 0x1b8c465877b1136 0x1afc26b80bb05da 0x1a6c0c288e11276)) (q (w 0x2c62202c1fd080a 0x1fa43f9895107ba 0x1a6c0fe84050fee 0x43a0c2c0bb030a) (w 0x25da0fec0c701e2 0xc246028945014a 0xc8c48544058176 0x13ac1df89dd06a2)))) (q (q (q (w 0x1a6e4fe84d51422 0x1afe44588731449 0x21143bdc32302b9 0x126c24b889f06a2) (w 0xb6c4a9484185da 0x298415d80a110e7 0x180c465823702b6 0x1b8c4bb8a5d0dbe)) (q (w 0x201439f81250612 0x2ec2bf88410ff2 0x125c35f88988143 0x2844708b3f113e) (w 0x159a050c18505da 0x25cc3b58ba105d2 0x11f4200845901a2 0x2c7c22386e31196))) (q (q (w 0x210605085678176 0x289444c85150665 0x2cfc467889f092e 0xbb4050884111c2) (w 0x15444ea40a1830a 0x127c19188b28667 0x210448a875c9083 0x2ec050849f11c2)) (q (w 0xefc4ee84a48143 0x21ca420c9fd09aa 0x29411b815b0576 0x25dc52e86df0c06) (w 0x2ec18486e3128a 0x170c4e5895882b7 0x1fca15dc0bb13fa 0x1fb444c86bf0246))))) (q (q (q (q (w 0x127c39e8309092e 0x2c2c0ad48738176 0x127c39e88730eb6 0x1fac3fb87e9057a) (w 0x2860c2857f0142 0x29844b48c110e91 0x1b8c42f88cb110a 0x10ec252834d0772)) (q (w 0x12ec470897b0802 0xd1451b415b8176 0xc8c0ad8be4868b 0x12ec0c28841068a) (w 0x2c2c202415b8142 0x1de43fb873d0eb6 0x56c2b387c70fd6 0x56e05084bb11c2))) (q (q (w 0x78427384ed1521 0x1622202c323137a 0x1544501833313b6 0xec08a45678176) (w 0x6a4439c0f70f8f 0x22142b3883d110e 0x12ec470884f10be 0x1a5420280bb0946)) (q (w 0x56c050818505da 0x1fb448a8760907b 0x2ec48a489b8176 0x213c2b38bd51217) (w 0xb8c2f145678176 0x26f42b38904922b 0x128c25d88e11136 0x614050815b107a)))) (q (q (q (w 0x56e0838a008143 0x25ec3a8843b0949 0x222c1a245679132 0x154444f89fd0ace) (w 0xe241c188488acf 0x210427584c91132 0x2c4c39f483d93fa 0x227c44c489b8176)) (q (w 0xbb44bd84011136 0x19cc53085a49137 0xd1c1f7884510be 0xe0c22b84010692) (w 0x169605d81830992 0x10042d28b1f0d41 0xd14264838308ae 0x60c0c2883d1136))) (q (q (w 0x1d722d2c0bb0142 0x22ca15dc69b0576 0x116c474875d020a 0x154450189d30802) (w 0x1af41e288e69137 0x1e7c13988a503de 0x2ec37286d70646 0xd4c4c9888891cf)) (q (w 0x1c7c22c845701fa 0x1d74474818f0802 0x226c400883911ce 0x217c37286730dae) (w 0x20144de82bb0ffa 0xbb42d2849f0ff6 0xaee05d80a1030a 0x238459f849f0acd)))))) (q (q (q (q (q (w 0xfbc0ce86fa8b4b 0x125c24f84c90e7a 0x169415d87ed0fd2 0xbb40c280a10306) (w 0x25ac2a6856c8577 0xf744c3850708da 0x1ce43a487450956 0x19cc530874d0e82)) (q (w 0x17cc42f868d0d76 0x68439e44ab8176 0x12941d384ab0a9b 0xd144bd84010876) (w 0x16942958567107a 0xbb40c280a10306 0x11aa255c2bb0976 0x2be4109827f022e))) (q (q (w 0x162418c81670636 0x26941a88a030666 0x12ec0c185511336 0x10122b3c4a10946) (w 0x10164de80770d2a 0x1b7434ac03b139d 0x212c5ed88490422 0x140c2ac85c30b22)) (q (w 0x27f426a869b06ca 0x1a6e1a484bb0306 0x11ac36ec06312b5 0x1054361817f0706) (w 0x111c22c845712fa 0x3dc0ae473d8306 0x8c40298181107b 0x58c18d83910a82)))) (q (q (q (w 0x1cf4200858908f6 0xbb425184bb0306 0x20aa0b1c0bb034a 0x151c36086158c2a) (w 0x19cc2f986bb02c6 0x60c2d2832310be 0xaec2558567080a 0x2ec17681850142)) (q (w 0x1cf6139856c82c7 0x2f542f985070d76 0x2ff40cb876b0ece 0x60c2d281630176) (w 0x159c17684050d36 0x61405082bb0956 0x24e4439895082c7 0x12ac2028163151e))) (q (q (w 0x2840c182ed0576 0x58e5bb87e88143 0x2a32050c8b90141 0xd944fd845b0056) (w 0x280c1a8418589aa 0xaee2a889a50b12 0x10161a288410ea1 0x12ae4768b731019)) (q (w 0x253c4c381a10e91 0xf745ec45678176 0x169605d86de8b13 0x25fc387819b0e5d) (w 0x2adc3a88a188be7 0x1d543c686f68dbf 0x1d463de87370f7e 0x2a9a3c6c3df132d))))) (q (q (q (q (w 0x2ec3c6487381ae 0x2ec4f081748f1b 0x9f413f8a5e9113 0xf2c21984c09137) (w 0x232c336868d08f6 0x2ec305860f0c12 0x116c20089a88867 0x1ef2473c0bb08b2)) (q (w 0xf7441148ed8de6 0x2ec1e783cd072e 0x24ee1398a48920b 0xf3a3c6c1950f19) (w 0x2ec1cb86f3136e 0x20740f787a892a3 0x25ae16d87c292a7 0x28445c896f8f2e))) (q (q (w 0x1d545e9835892e7 0x264e16d879692ff 0x21243df85050d25 0xd944e885470d36) (w 0x2843dc89bd13fa 0x20642e984aa8d27 0x2ec37244ab8fda 0x1b9c33689508d37)) (q (w 0x254614485948dcb 0x1dac09080831111 0xb6c3fb874d104e 0x226444581830642) (w 0x24424cac9730956 0x2db44134997908a 0x26a604185d30e9a 0x24dc22c817b0ea5)))) (q (q (q (w 0x1b8c37988cb0802 0x1eb439a87a70ba6 0x226444589950f3a 0x209a4cac0bb0956) (w 0x100416d87f70de6 0x2cfc24b849b13da 0x62450349cb932a 0x1a2442b83210ea6)) (q (w 0x116c20080d108f6 0xe5c44c836513da 0x1e743d187350f4e 0x125c24d89731396) (w 0xfd45ce46898176 0x209c5af876a87eb 0x272e16d80bb0e9a 0xb6c3fb49d1967e))) (q (q (w 0x25cc19089d113af 0xfd43a949d1932a 0x17b44658901126e 0x1ea428386e70dc6) (w 0x1eb439a87a70f4a 0x12ac44c89d10f3a 0x2ec3448995167e 0x238419089ca8957)) (q (w 0x1a264eb84ab12e6 0xc843a9808306b1 0x1e9c3ce879f0e6a 0xd6625589730d12) (w 0xd42255c32110c9 0x277424d84eb030a 0x1a2626a884113fa 0xc54512852115f1)))))))))) (q (q (q (w 0xaec4cd89a50622 0x125c24d85510dbe 0x76c0ef8bc48a43 0x20aa36fc89903c2) (w 0x20c2f7499585b6 0xb6c3a6876b164a 0x275c4cb899504e6 0x1a244b985210dbe)) (q (w 0x21140ae45ef86b2 0x24044ba815c8dbf 0x20c53a860f0bda 0x226428386df0ea6) (w 0x1e8c39a87a50f52 0x14842f7879d0f5a 0x14861ac868912e6 0x17be397819d0de1))) (q (q (w 0x13241f785c70642 0x60c24b849b134a 0xfbe4b983590a42 0x201419081c70ed5) (w 0x71e05d88e105b6 0x1ea4290c5071275 0x1eb436fc79f0f4a 0x12941a68405038e)) (w 0xd6434489731562 0xe3c3ef068a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,1026919682631073959),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,24846642993039092099235815724867576661325478240270),(16,8892371089404626256054),(19,1040418382992457758),(23,1044962122311057576),(24,134156257697949),(26,14362820694),(27,7416311777694326096007),(30,596751179678757247349001887889),(31,1085492869622661277),(32,128103306305670),(39,614087779472288341232139903070),(43,5756041752418271895585),(44,118210789040295),(48,47193029724323313617888399344361668618),(59,125904685375521),(71,123159598211216),(72,13577348635934797389872),(80,133605294268475),(87,614087779472378416523691958366),(89,14631395466),(92,127553953005598),(93,95),(98,1085482420772519966),(100,64383048328715367900954771),(103,465519862336850895076083253388),(122,716156463526002742),(132,963870386017198219),(133,3166841945927421368051857362866618201696083994),(141,123615100178952994481725446),(145,62128715694112),(153,122407096840672632358789126),(155,1825580289944514897476308764278790),(164,8855279415932480438384),(166,118211594559689),(171,38689869460746878073749542),(173,118210990366855),(174,16644489368),(175,16711819465),(177,8634085152669838344251),(182,282282671486287045049480118303),(183,1026919682966642856),(190,1121528264047263912),(194,8966176092743297212598),(198,8486484144393913065499),(200,10551974489564368805902),(207,136905036882101),(217,3383424),(222,80273610948643),(227,74962366915629760155713568),(228,1085496712611577990),(229,98416089710726),(230,124804368777350),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,194621209362531),(245,13208413748962376736809),(250,10847144912192706764806),(253,100066833784966),(254,7932820613957418115208),(255,1639371844329496620),(256,9150666047630171045977),(258,7302553858654636807934968194465862),(268,1085494517279621265),(276,10994736881380184383498),(279,5829855740962542395422),(280,102266125508746),(281,128655344099466),(285,1085494518957547689),(287,9150593984536695742522),(288,74960116147105199498666038),(291,128452353101016640017219596),(294,8892393620048958431377),(295,1067478468093370536),(299,1121528813870096557),(314,16711950496),(322,16107577488),(323,16712007797),(325,2028404386284037923462673126735878),(332,1085496717980704954),(333,11289668611578937106450),(334,282280554095039643588122443794),(335,282270278373146871828672757766),(336,117659959287894),(341,837769598330101906),(342,1089971177462849682),(343,1089973376486105234),(346,981871590654828571),(349,601711705544278212582735184060),(350,136354072633434),(359,1085492869220245680),(373,1094495120404177043),(380,86446461225662594498912288),(381,13208386729564038815799),(383,134704335896755),(390,247606446115881701997610811420),(405,117660227911766),(408,132506453811360),(409,132506923376816),(417,282280555275775397087943393298),(418,123159933690012),(426,2028466291749552949036331521163270),(433,12027736550504451858438),(436,1612345848116207671),(439,128108541304966),(448,8892141388778314014750),(455,85772108693537),(461,12175328519691929477130),(462,38689869460746878073782314),(466,1053962723422060682),(471,190222692999194),(474,128108541436114),(475,62871706699349633019265160),(477,129206643695786),(499,1085496717980942540),(501,1010267275345448851108805279782),(502,1085492869623087313),(503,74962366947156609029554332),(506,123708548309137),(510,123159329702032),(514,41210997091624211156110913805429088412),(515,856689267492555752711668318214),(520,133605830647955),(521,916177787583101432530488442964),(522,118211594150041),(526,133605831172309),(530,14429577351),(534,133055269986450),(537,390665427185612226853876835056025520455694),(538,112443752355270242096021554),(540,981884781506158646),(543,7859263322892843270280),(545,1085496717980680364),(563,8855401009271242760281),(565,123155504037921),(578,125359426855112),(579,2039913),(583,125359024046237),(590,125359426699421),(595,38689205305889981880049678),(596,1504258906900848657),(597,123157852946465),(598,2029367051181713702926),(599,12618090910408166268950),(600,16175112400),(601,10551947470165694996494),(602,4722884455657577832503),(603,1085494518219350199),(604,7896026205551489114135),(615,194620672491619),(616,194621209395299),(617,16242262243),(619,15705358563),(620,16242229475),(621,132506923581658),(645,2454431560583041301546289728946210),(647,297137347494716228791800496162),(648,13282196226605859799080),(656,544997684231807008),(657,136904500150441),(658,1080992019110232232),(659,74962293209726508034818248),(660,1117024664621220008),(666,1914089222441615402),(668,31133308234819710382112782),(673,1062978719843696715),(678,981870487184031777),(679,1639371844329504812),(681,1085496718383489169),(682,616566986015657720641381187614),(687,1121528812594897041),(688,1099010266178748588),(691,1080949681066614872),(695,777460802746692386378156949544),(696,1121530463809020081),(699,166029477363729),(708,1080947479962853409),(709,16711999689),(710,1058472916629209118),(718,931043344366741608341088960596),(719,136351656935452),(721,1121529914053157045),(722,70372771102752),(727,136355885498548),(729,12766200828187340161050),(731,1693423836756484184),(733,136905574113449),(739,85771570913311),(741,8966176092743229816966),(742,28992077918),(749,14351864145614343323654),(750,8265127720761850642528),(751,14499438098204019736582),(752,14647012050793696149510),(753,14315123789751604543522),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,3449143),(758,3481969),(759,711654512695451678),(760,3547451),(761,86871888822305),(762,7416311777694326096017),(765,127558852329543),(769,3416349),(770,3514653),(771,123615100291544634567647238),(772,3383583),(776,492747478663925329136632426847865212829730),(777,129206173704365),(778,136355549462640),(779,14647165183078376472610),(780,14794739135668052885538),(781,3187043),(782,3187015),(783,1747451634491203618),(784,50180425894264476946820392258879422498),(786,11031603344631304355874),(788,14647165200672710262850),(789,579421830155965769405516177440),(790,62870046285209169762017416),(791,576517380843585550),(792,86441664356074460052430873),(793,3547439),(794,118211527385238),(796,1414162721943052317),(797,1508763056686776390),(798,1292563332980850710),(799,3547447),(800,8633787858466026315806),(801,1288079525166710815),(802,3416379),(803,1058470170803519626),(804,75264229273503114548084790),(805,373896580958670639378590851086),(806,1612345298024710199),(807,1612345298024849463),(808,711649014735487006),(811,3547457),(812,3285347),(813,2028456387322249135360833805762570),(814,3318091),(815,14942313105852063088706),(816,15052993570294320398402),(817,1035926881885814886),(818,1089951383434608754),(819,3023183),(821,8486484121853924925523),(822,3481935),(823,3514703),(825,3514715),(827,16711753927),(828,3449175),(830,3514711),(831,1085497268072161425),(832,2842911),(835,1058466323049701515),(837,1080944184179867760),(839,299616552193190518950048956448),(841,601709892007974838047551496289),(842,7416406357135261376657),(844,1116972981198831736),(845,3440768),(848,576512435457507354),(849,3481959),(854,3416427),(856,481939042305982506),(860,122408203798455938494070850),(862,38690090848697360352673840),(863,596758131740184377704834474143),(864,202317723697249),(865,48060409819999336426815512),(866,3416435),(867,35063092006408789468790858),(868,35063091961365645899743306),(870,136903627784393),(872,12281397278),(874,576510785049116686),(875,3449191),(876,12322906983029065572432),(877,15436406921),(878,515043206305909274460646654091),(879,72544035688058037085847584),(880,1035947773277192231),(881,27918336094),(882,7932676471277591683086),(883,28455207006),(884,4722884453457749278807),(885,1558304301049856026),(889,70375925571666),(905,684627416971264024),(921,9003105606939157643476),(925,123709018054801),(926,1657395039200673872),(936,594281947880330437690949066810),(951,819735405792378934),(953,837749804301860922),(955,963869287847886934),(957,16644300952),(959,1008886590141939808),(962,16309305557),(964,8966135553199758000274),(966,576514083583680529),(968,2730433392477196206094),(970,32342603061383305806667858),(984,166033839439910),(995,905311496300576913),(1003,14315123791400871985186),(1047,133605361377478),(1048,1639370194860736556),(1049,1504264404458881094),(1050,196819561537571),(1051,127004733890631),(1052,9150621011627119288416),(1053,1035930179346415677),(1054,1117010917302984855),(1055,118210990121095),(1056,73450914551758039709048988),(1057,2941215),(1058,1013428127148531865),(1059,8264979067335235330075),(1060,1094503917638443206),(1061,123155906691105),(1062,508960086354550806),(1063,576514084926259232),(1064,4722803383716452892704),(1065,1080963972637270070),(1066,1035951071812124711),(1067,3547423),(1068,1360143716006101034),(1069,269902968788123804504984715298),(1070,71635164175162867347488782),(1071,28723642462),(1072,2482463),(1073,1080949679992578107),(1074,123155906789409),(1075,12618090908207934595091),(1076,1360145915297792014),(1077,129758144315435),(1078,111225898316026437010325552),(1079,1020099166546597750554042433568),(1080,1094477525801844870),(1081,576490991020924953),(1082,16375980203),(1083,132506923630800),(1084,1657395039200706577),(1085,136905506832562),(1086,132506923581642),(1087,136905574195401),(1088,6752197464743073595478),(1089,1085494518219407517),(1090,3514721),(1091,131951059804241),(1092,3948013076934201393166),(1093,132506252288160),(1094,123155906568222),(1095,2744623),(1096,1085497268072161446),(1097,2842939),(1098,1008910230916694074),(1099,123159933100122),(1100,15302664392),(1101,8892168412026620747834),(1102,3481903),(1103,15369453724),(1104,1121528813870399654),(1105,73450766964291902170104012),(1106,4722830405312002261006),(1107,136353804632150),(1108,15302615240),(1109,9150593984536427307062),(1110,316941969755201819257287737366),(1111,3514655),(1112,136354475016247),(1113,136354475720800),(1114,14315123807345938333762),(1115,1876156),(1116,2040051),(1117,16309330098),(1118,194067023839246),(1119,120410952876179),(1120,136905506963634),(1121,1094504467595583658),(1122,3383631),(1123,2892111),(1124,132506453811409),(1125,3416411),(1126,1013424825727582238),(1127,136350046101534),(1128,1121528814004633825),(1129,16712081633),(1130,136353804197974),(1131,1013424827338194998),(1132,16712098024),(1133,2744607),(1134,9187528005075795230806),(1135,16174915760),(1136,16644833409),(1137,8929260079443331440723),(1138,1089973374874959933),(1139,968356389364252686),(1140,1558295504352665631),(1141,8265123215508995563547),(1142,8633913966401612824634),(1143,28411527819529241829228558),(1144,118211795402899),(1145,13577884604425044820026),(1146,9150670557827942449320),(1147,8486340030308973068315),(1148,4722789838828884639758),(1149,2040037),(1150,8634058074443668545626),(1151,3449203),(1152,13577884602226021564470),(1153,6494024117452704669832),(1154,100954161428872561898864654),(1155,29922832695026112912244742),(1156,264949393987766173110248816646),(1157,7932676462479149367327),(1158,1360145915297710094),(1159,136355146186807),(1160,16644243511),(1161,1117021362931564587),(1162,14315218391732058390562),(1163,13651113095330943262770),(1164,129207784136843),(1165,129207784038539),(1166,132506923581610),(1167,13651108582383788974135),(1168,3481963),(1169,11585073225236054728730),(1170,4722848419710847377458),(1171,1085497268072218825),(1172,16107307057),(1173,16712106089),(1174,1094495120404332698),(1175,125358487208136),(1176,1058466323049431179),(1177,1053965468711075873),(1178,8412728725739240865937),(1179,1558304301049438237),(1180,981863890114265121),(1182,15101173920),(1183,1085497268138287153),(1184,247607957051781775102520213519),(1185,133605361377430),(1186,4722789838828884672534),(1187,136905573867689),(1188,120410617782426),(1189,10551947485558790660121),(1190,2028481148239060909712996319707142),(1191,576514084926324768),(1192,133605831098419),(1193,1080990366620844071),(1194,247615514018863101733507317766),(1195,127007620407462),(1196,1099011915513651410),(1197,62871485144761566481203340),(1198,1121528813870252208),(1199,981871590655082529),(1200,86441664356061815668711446),(1201,68916704768357243251392650),(1202,837753100084658209),(1203,129207784661197),(1204,193521630584864),(1205,136351924568119),(1206,1585333595798052896),(1207,136351925583930),(1208,126455716831366),(1209,1094494570648387766),(1210,123708548259985),(1211,4722789854223926706202),(1212,4722789853673566847002),(1213,126458267320520),(1214,14430126215),(1215,56220880265146041392119837),(1216,1053965468308422689),(1217,13208413754460270772294),(1218,16711999657),(1219,7584096344),(1220,1044962122311319761),(1221,136905574195431),(1222,100066161770511),(1223,64987437370481044064665735),(1224,1080992019110232231),(1225,102266796187706),(1226,136355548889143),(1228,1612416766616289350),(1229,1062978719844090060),(1230,12322934004627232448586),(1231,1121528814205984976),(1232,9150675064176684843194),(1233,70375254458400),(1235,1504264404458881038),(1236,74962034594965971378896927),(1237,576514083583688721),(1238,13651712138403350593618),(1239,13651712138410866925650),(1240,2434166482744992868098160277864488),(1241,2039925),(1242,1612345848116297815),(1243,14429085767),(1244,15237978940932891566154),(1245,901329760518984575619112189995),(1246,15302459549),(1247,33853944681719847509622818),(1248,1089990971021230278),(1249,1089998118048161993),(1250,1085494518957547718),(1251,1085494518957662409),(1252,1666456664482406450),(1254,118210789040281),(1255,815239504021627016),(1257,132506990485703),(1258,132506990485680),(1260,127558851551271),(1262,133605831139541),(1263,1044962121573015718),(1265,8296332500252484392701897606357010),(1266,222108463186019),(1267,1085496717980950733),(1268,14429634631),(1269,13318999609771288756258),(1271,8892371093253520957623),(1272,103916332474506),(1273,1040456872946753735),(1274,8966104026352293486731),(1275,8560081976655523029137),(1276,136905372598441),(1277,127008761258150),(1278,1094504467595583706),(1279,127008022642823),(1280,118210990096519),(1281,1085496717242679497),(1282,133605830910133),(1283,1288081172622204950),(1284,1089990971021205705),(1285,1666466566462398514),(1286,8929309628392866971849),(1288,127008022716551),(1289,576522881220722720),(1290,10551929453568162258958),(1291,1085492868750647441),(1293,16712081639),(1294,16712007861),(1295,4722888963654916227154),(1296,16712081577),(1297,761196308224721041),(1298,8892389116999087431892),(1299,601707171482019217629267410998),(1300,8892393620597372199057),(1301,1085496717980688557),(1302,1062974870412394684),(1303,53199119357155448965939336),(1304,134156593365165),(1305,255045873673483131460744527882),(1306,2040021),(1308,1117025764266959021),(1309,6368958896100940945218756199923752),(1310,1008926173902356513),(1311,133605092409491),(1312,549957784193497929607120731413282958934050),(1313,1666430276136091730),(1314,2596428235151942711924782415609888),(1315,100067437764751),(1316,508963939007463456),(1317,1288047087694594065),(1318,5903674262249538740366),(1319,28413114401664562478006298),(1320,2039989),(1321,436900844861259805),(1322,16712048872),(1323,1121528809910419486),(1324,136905372598473),(1325,133606502006965),(1326,4722789854223926640666),(1327,837768498281513018),(1328,12765570287405265018909),(1329,2150183023526277184971203076702218),(1330,132504909906065),(1331,1819509228529131554),(1332,819754099772031030),(1333,8633778846318163615771),(1334,1630361895557619754),(1335,8670987648019666911370),(1336,13208386729564038815782),(1337,132505111339181),(1338,10551947455322220896270),(1339,166037463367694),(1340,316941969976580766387864338463),(1341,67707778714526292569571424),(1342,98416425255046),(1343,119860794843274),(1344,8966135548799832473746),(1345,1094498968963571890),(1346,1094498968963571893),(1347,16616688737389691836617105506075492358),(1348,73450582456316567458594962),(1349,8043748777478558138458),(1350,1040455772025569414),(1351,981868288160776225),(1353,11806492700365230940177),(1354,720662262310944915),(1355,1878064824006098994),(1356,576512432571498534),(1357,1121528814205796553),(1358,118207768813703),(1359,123159999938588),(1360,128107534688406),(1361,10604380175),(1362,13577380161131920097297),(1363,70370891915286),(1364,1008885488952279121),(1365,8855274911783164182555),(1366,8892357563211104788625),(1367,67707520536664406315245599),(1368,126458267345096),(1369,827016490277817630130642173966),(1370,1089970077414260850),(1372,1035914781552861214),(1373,810742502202261534),(1374,1117025764334076084),(1375,1040455773099180166),(1376,1094503917571063974),(1377,1094503917638443174),(1378,16175112368),(1379,38689869402176441069002778),(1380,119861130453138),(1381,129207784399021),(1382,1121528814205984944),(1384,9150566928848098377817),(1385,8892375604000980631728),(1386,8634085103187788521498),(1387,132506923630768),(1388,1504261105521393734),(1389,827014675118119710667733123086),(1390,136905507045564),(1391,8486321992267675230262),(1392,247615514129579596624601300998),(1393,134156593750204),(1394,132506923409581),(1395,1414189110893436978),(1396,73148498570861901959028936),(1397,1630362445917470779),(1399,132502963724445),(1400,1062978719843827884),(1401,1116991675178483832),(1402,13651113095330339184727),(1403,1117025764669620397),(1404,124806650757288),(1405,133605361377415),(1406,235852828254240),(1407,1612345298024849446),(1408,117580801514293794990997519),(1410,968361341193633816),(1411,810742502202212376),(1412,136351656837136),(1413,981870484633411611),(1414,708167594684214036332414230542),(1415,9187564043226314096808),(1416,1008926170479853643),(1418,963853886832238615),(1419,1053944579600334891),(1420,544988887534665760),(1421,1008905284121591904),(1422,4464548966684519170080),(1423,711654509138894875),(1424,963870386016215063),(1425,27505239328229385457360910),(1426,1117019163639873575),(1427,1094502817254269129),(1428,1094495120404390089),(1429,1504258906229653535),(1430,411077715929231053555777610326019267510278),(1431,123155906297871),(1432,1441222257086529568),(1433,11437247068317056942099),(1434,14942159955973921456143),(1435,134705208270977),(1436,216193674982449174),(1437,1360119526280503334),(1438,91282533493058972573630478),(1439,16644964481),(1440,72543223797119520225738892),(1441,1035914785915191329),(1442,118211594313875),(1443,1504258906229702670),(1444,123709018071193),(1445,96723215973965199523151904),(1446,1085481872895901865),(1447,91284894117785883143143462),(1448,1914089222441812010),(1449,62129655521312),(1450,8560329705972183736487),(1451,117570471193471488694116358),(1452,4722875442960160981024),(1453,1026944420837302417),(1454,117653515804703),(1456,8892294512816187121750),(1457,1026944424326987921),(1458,117570471175457090184601610),(1459,8855419025868774957083),(1460,1085496718316142761),(1461,8855148809893817745441),(1463,123616354679154344234074141),(1464,123159664664662),(1466,123155973406774),(1468,1080983763846643793),(1470,117570471193476436697694214),(1471,132506251894929),(1472,891425031574052344718489354278),(1473,132506251952273),(1474,132506251944081),(1475,16616688732437931716369072554770653190),(1476,30225580726326077035995175),(1477,131953677172766),(1478,108211921663782136048042022),(1479,1085496718115168432),(1480,503637843795665278203456558679590902759458),(1481,61479228978963046655695382347459690530),(1482,4126065276321770656246495541122595498989338658),(1483,950361788171845811),(1484,132506923434160),(1487,15101198369),(1488,136351656951838),(1489,15827716260403152658446),(1491,1121530463808946401),(1492,111829881547431942942285874),(1493,1080992565912535083),(1494,905307647808536721),(1495,6863008500583537827867),(1496,6678442016945168629896),(1497,118477903405421912725274630),(1498,11142657677112134262798),(1499,1121529913650028701),(1500,815239504021627030),(1501,12987588791864161386528),(1502,85771571437601),(1503,8966135551550222188703),(1504,1598832846787977250),(1505,16616688715104353277841031299877453839),(1506,1116992775227015336),(1507,810742502202245148),(1508,959354692097482902),(1509,1085494518219407561),(1511,1080962878159519856),(1512,111829881506892948957519927),(1513,102265185058831),(1514,1080950778497736734),(1515,8043618171433854951451),(1516,1080947480969617441),(1517,86871619936289),(1519,981883686357368922),(1520,1080990361923018823),(1521,119858982232154),(1526,12765583798204147130397),(1527,1026944420635943057),(1530,4722911480553474342944),(1531,5792966772361025167496),(1532,1026907036972097673),(1534,1035914782559707169),(1535,5829828728713110102049),(1537,62871558931738411075223692),(1539,203417369329699),(1540,136354139668508),(1542,73148498570861897797746822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd363a481a11001 0xfbc4b984ab038d 0x64441f872c838f 0x86413f843303f6) (w 0x26ac444870b0252 0x209c3b583970106 0x22cc16d88170fee 0x111c19085150a02)) (q (w 0x6461b288e10afe 0x22c416d8a131055 0x127c470819106b3 0x71c18b88b7137a) (w 0x220a0c8c0bb12e6 0xc5c45b89bd07ee 0x127c3cf89ab0dea 0xfbc5fa87a887df))) (q (q (w 0x1eb43cf87a7072e 0x127c47081910f3a 0x64605d81c712e6 0xed42e18aad0af9) (w 0xf44385858f0b2a 0x1bcc42789ab0802 0x1fdc4138805072e 0x22dc24f88e105b6)) (q (w 0x135c50281c7062e 0xd6405d89730322 0x2ec0e3849f11c2 0xd0c09487528323) (w 0xf4c2368241075e 0x2c644a784591196 0x1e9c37984010dc6 0x1e743d687a10f3e)))) (q (q (q (w 0x23842bf84470322 0x22dc4de8373093e 0x2ec0e38973062e 0x25a404188bc8323) (w 0x2014592876b04e6 0xb6c36f42419056 0xaec0c283210482 0x127c25084a30322)) (q (w 0x25cc18b88b7137a 0x65c3b54185838e 0x65c3a94191900a 0x64416d82418f3e) (w 0x6144b983210687 0x1b920c2c1c7093e 0x2ec35041c78176 0xfbe28f88d886b3))) (q (q (w 0x23b20c2c8b90309 0x2f4a219c7c30ba6 0x135c20081c7177e 0x1ee41f68bcb0866) (w 0x71e3de87c30ba6 0x1f0c219c2e90e2d 0x25d442287508957 0x125c44c81c70956)) (q (w 0xc8c4bf41c78f72 0x61439b81c70f6a 0x71e05087bd0f66 0x2ec0ad84b7009d) (w 0x12ae3da87c30ba6 0x130c1b289cd12c9 0x26e40ad868d009e 0x2ec1ee87c30ba6))))) (q (q (q (q (w 0xe5c3da84ab0f7e 0x71c24f89bd0f7a 0x61405087b90f66 0x71c18f8184838f) (w 0x135402c8502838f 0xc0c325405986ca 0x1b445508bd30306 0x1afc44582bb04d6)) (q (w 0x2ec3dc8333144a 0x23cc4ba84328577 0x4840ba860f0bda 0xc8c3aa8bd30312) (w 0x1eec15d87bf0a0e 0x126c24b889900b2 0x1f0c2e987b30f72 0x2840c281c70e6e))) (q (q (w 0x14843df40598176 0x1eec55884a5080a 0x1ed41a288410342 0x1f0c3dc81c700b2) (w 0x13a02cc0a10e6e 0x26f43da869302b6 0x71c0c28059093e 0x2843e185d30f72)) (q (w 0x22e40c2831f0176 0x2862e385ee80b3 0x6160c184c907f2 0x1644bd8ab115d1) (w 0x5ce05d8172838f 0x113a0bbc0bb02ed 0x2ec26242bb8176 0x10ce05d84c0880b)))) (q (q (q (w 0x5e20bac0bb02e9 0x2ec23f41798176 0x11f605d847c889f 0x130a23dc0bb08f5) (w 0x2ec25f447f8176 0x114e05d84528957 0x114222ac0bb08a9 0x2ec24044518176)) (q (w 0x12de05d886e8903 0xf321e5c0bb0795 0x2ec1e443cd8176 0xf3e05d83ce8793) (w 0x23ba25fc0bb11f1 0x2ec4b044c18176 0x131605d85cc8987 0x217a28fc0bb0dc5))) (q (q (w 0x2ec37345218176 0x173605d86c88b8f 0x25e22f7c0bb13c5 0x2ec4a2464b8176) (w 0x1a4e05d8ab28d13 0x2982350c0bb10a1 0x2ec0ab46bf8176 0x1b2605d8a1e82af)) (q (w 0x213a347c0bb0d1d 0x2ec56d46d18176 0x1b8e05d8b0c8dbf 0x293a372c0bb12ed) (w 0x2ec31846e78176 0x1d4605d8b1c8c63 0x2492420c0bb1631 0x2ec1ce48458176)))))) (q (q (q (q (q (w 0x213e05d8a98873b 0x2292428c0bb14f1 0x2ec29c485f8176 0x21be05d8a5c8a73) (w 0x48a441c0bb14a5 0x2ec56341238176 0x22f605d8a06914b 0x13a476c0bb1489)) (q (w 0x2ec5ac404f8176 0x1af605d86bc91df 0x1482057c0bb015d 0x205444c40bb9746) (w 0x12140e348f394b2 0x23cc40a88c891f3 0x23ce33e84529193 0x12e659084b90ea5))) (q (q (w 0xf3a492c8fb07d9 0x115231dc35b0c76 0x23ec5d3493b86b6 0x5da464c8c90b42) (w 0x914287494580e6 0x19824a7c56d0ad6 0xf324b0c46f08e6 0x27641e6497386a6)) (q (w 0x17ec1e6497784ce 0x25e6346847e8bf7 0x20c1e643e387c6 0xb4c18f82fe92ff) (w 0xf4c23f42ff8b7a 0x14965508524932f 0x10124d2c11f02e9 0x1a3420249b987ba)))) (q (q (q (w 0x80c13149cb8c12 0x741018a8684c7 0x99c13280a30096 0x215c319817702ea) (w 0x145c4fb49d18572 0x16a44c541f783ee 0x2766463847e93af 0x9564cf825512b9)) (q (w 0x1882287c20b0a1d 0x274419a426384c6 0x264417f46218cae 0x116c22c85bf070a) (w 0x179416a81ce92bb 0x79c0f6821d0446 0x2646319826704ca 0x31c2fa88151379))) (q (q (w 0x6843a581a70e12 0x27460c181a50e56 0x276e04380850cc9 0x1a324f0c161021d) (w 0x27b625589e38366 0x4ec332803313c1 0x1c244e889db0302 0x1cac0d0874b034e)) (q (w 0x60c0cb8769034a 0xb6c2df882c93a3 0x1aec1ee856d0a0a 0x20a413985d90366) (w 0x26f450b8c0293c3 0x18c4f089f78942 0x3b407989db0cca 0x1c2419187ab13a2))))) (q (q (q (q (w 0x69c3b4872b0e96 0x20540cb81a50342 0x11944f649d18306 0x20c0bc49db8ba2) (w 0x27b6457852093c3 0x25d43844a0782f2 0x127c44c874b033a 0x283e4e88803102a)) (q (w 0x200c0c1881516b5 0x1d2c0d1870913a2 0x68e507872b0336 0xf324e8c2250c95) (w 0x231e1ee8405118e 0xf22507c40b06b1 0x102c2404a1387a2 0x287e52b876a9433))) (q (q (w 0x120251bc4cd104d 0x13343ca46818d02 0x1c1c0dd87c68f2b 0x252c52580d10e52) (w 0x1f1e408889902e6 0x252e338885702e9 0x2002522c5d91635 0x2912527c5d90bae)) (q (w 0x294e0f081db03be 0x20a252cc5d90ff9 0x102c3f94a5d8bae 0x1ffa530c5d70fc6) (w 0x17643cf4a798bb2 0x2a4614a87be950f 0x200a2e0cb370b81 0x174c4134a998bb2)))) (q (q (q (w 0x2ade2e98af29567 0x1d32563c5d30e59 0x2b9c5354acf8ba6 0x175c3a44a6b8fe2) (w 0x2bb62eb87f295b7 0x1ca2581c5d70ecd 0x175c3f14b0d8bae 0x2c66359854e9627)) (q (w 0x1c2a58ec27d1489 0x77c55b4b3785b6 0x208255bc1e103b6 0x175c40e45d38ba6) (w 0x2d7e19187a896b3 0xf321fac3f51131 0x19ee33d866d00ea 0x1ca25b6c0890301))) (q (q (w 0x115406880db022a 0x236452e8a610cf6 0x2cfc263838b0712 0x1c1c58984891132) (w 0x175c527881107ea 0x2d2416c8b0c8713 0x2d621c4ca4f0712 0x1ea41c4835b0b16)) (q (w 0x20445898899167e 0xe2619185d7149e 0xc8c33dc2d90f51 0x2d2458685d716e7) (w 0xe26527838907a2 0x1aa45ac84cb0409 0xd742d089590b1e 0x2b841c98a5d0cbe))))))) (q (q (q (q (q (q (w 0x208c2008a610806 0x1b5c49b847d089e 0x1f1c305860d1196 0xe245818b670312) (w 0x1e2c59f85b11626 0x22641b9880f0fa2 0x122457685d71022 0x816527849f15b6)) (q (w 0x16424b86771381 0x2cfc40882051132 0x81652785d70912 0x2a1a1c4c17b0661) (w 0xe2432fc71f05b2 0xd420a8459020a 0x5642ec8205113e 0x1aa62ec865e8cef))) (q (q (w 0x102c20083210ced 0x1f1e19080348cef 0x81424f87430711 0x1164082865f08b2) (w 0x100433b87c7082a 0x16e21c4c5d90816 0x1aa232fc98b076a 0x1164082841511a6)) (q (w 0x232445c8a98820b 0xcc40d8877a8cef 0x1aa610288e1156e 0xe2610283890cee) (w 0x1dee47084890579 0x1f1e102838911a6 0x81444fc51d0b7d 0x225c4acca531152)))) (q (q (q (w 0xe261c4877b0f8e 0x28b23bdc95911c1 0x17143e3c57513a6 0x10ec21485b91382) (w 0x81447088d914a6 0x2ba42144a4f8ef6 0x1474289843b1172 0x1dec4708205149e)) (q (w 0x81428e892e949f 0x1b1a497c8e114a6 0x2a641cb84cd050e 0x10a252ec8e111b2) (w 0x275c27e835106ca 0x23642698a5d14b2 0x156c2a88a79125e 0xe241028a4f0a8e))) (q (q (w 0x1dec44b8a5311c2 0x81450d88e08853 0x14f41d983e68ab7 0x165c4958794925f) (w 0x133408285cd16e2 0xe244978a79072e 0x156c26c8a59112e 0x238421486770afe)) (q (w 0x2dc2082c2050ef6 0x1b5c278835b0cbe 0x14c428285970d5e 0xe5c2668a5d0d8e) (w 0x4142a3855114f2 0x10a433b855b14b2 0x814470877b112e 0x13ac46841058712))))) (q (q (q (q (w 0x13b41f6438994aa 0x234c0824429933e 0x2832082c6a9040a 0x156e2448899098e) (w 0x26a233bc48900b1 0x131c15e8059141a 0x233c244849f1132 0x2adc1988183020a)) (q (w 0xf2a354c20511c2 0x6dc56746af9296 0x5dc53a80d9158e 0x174a363c18311c2) (w 0x27f428284cb136a 0x15442ad8a2507ce 0x183436b849b092e 0x235424482bd0d8e))) (q (q (w 0x238455b83310d52 0x156e08288cf040a 0x156c5598937159d 0xaf4363860b1196) (w 0x4144678489093e 0x8144708ab70662 0x233c04186a911aa 0x157454d42bd820a)) (q (w 0x1d8450f88990ab7 0x41410284c70106 0xcc2263c2bd0b62 0xfe446680730e02) (w 0x8142b184c70992 0x20c4464073820a 0x2562039c10500e6 0xaf2263c2bd0912)))) (q (q (q (w 0x6122e9c2051442 0x6160828205093e 0xfdc2e08b1d0af5 0xaf410289bd0a3a) (w 0x21944258a530ba6 0x23aa0c2c105030a 0x27045b845c18bb2 0x16f415e46a98816)) (q (w 0x2b944448a788d8f 0x8144de83510b82 0x2234529818500e6 0x16a42638897020a) (w 0xaf436385ab148a 0x1aa42e645c18ba6 0x274c30984cb0722 0x131c44b8ad7125e))) (q (q (w 0x29142e185a90b2e 0x168454c85d30b56 0xaf42e0851d0d8e 0x1f1c4e046a9840a) (w 0x13342e6840b16e2 0x165c5298a1b14b2 0x2a642e285c30b52 0x168410285c10a3a)) (q (w 0x29e41cb82bd0d8e 0x170626388970d52 0x125c44c83ed1535 0x17040ef855d057a) (w 0x21dc40646a9840a 0x2a6c1a846c789d2 0x126c24b89250d8e 0x170c43f83508d8f)))))) (q (q (q (q (q (w 0x125c24d86c709d6 0xaf41c485c08d8f 0x1b144d64389840a 0x18ec1e785050cd2) (w 0x102c1cb84cd06b6 0x4bc34084b28c77 0x198c0cf87ba8cd3 0x262c4eb84288d03)) (q (w 0x1a0409788888853 0x41452b86c70852 0x1cc2e981850d52 0x81415e85c10712) (w 0xd44db87908d03 0xe5c176812f0cd2 0x295c36386810c76 0x23240c286a9020a))) (q (q (w 0xaf403982050b82 0x2f1c0cf87368c77 0x18ec4448121093e 0x1aa452b86c70712) (w 0x6142e98073020a 0x1ce10282bd0b82 0x1fb415e85ab174d 0x8142e084c700e6)) (q (w 0x4143548bde820b 0x1ce26385d300e6 0x2cf43dd885f0f2d 0x6162058454820b) (w 0x171a102c5511459 0x17b443642bd8bda 0x19f422a43898b8e 0x170654b851e898f)))) (q (q (q (w 0x12040bc83c708a9 0x174e1908758878f 0x113a31dc7dd1131 0x174c01a46698722) (w 0x14d42e345d396ba 0x1a0603985208a6b 0x43a354c173115e 0x145c2bd46c7804a)) (q (w 0x1a41f8809c8ef7 0x1e5604186208f23 0x16e2436c0731345 0x774141488989f2) (w 0x20c0ba488d83b2 0x233649085c6912f 0x1dd43ed86210989 0xa843ac85d30f8a))) (q (q (w 0x1d64041827300e6 0xb6438d42a18542 0x2fc15647758f36 0x23464ba8898919f) (w 0x1582469c1210d11 0x2b4a2b0c1dd0b56 0x235644c84970a2a 0x2e020dbc1b7007d)) (q (w 0x19bc29048e1858e 0xd4444c808e91d7 0x83443b8b6112ae 0xc543bb851716d2) (w 0x1f742e483b30622 0xb4089408f8aa2 0xd443ba844506da 0x21dc4ab85010762))))) (q (q (q (q (w 0x145c5b4820d0426 0xa843f1808f0fba 0x1e3437c41138656 0x28b4214867f0fb2) (w 0x13643ee83151472 0x84e03984d30aa2 0x28b450b82810665 0x84c3bb83110b5a)) (q (w 0xe4426985510fba 0x84c4cf88a68427 0xc843ac808f0226 0x154419584d90a82) (w 0x23e15087e309a6 0x17243bb85ab114d 0x44e15087e30aa2 0x2da410687c70a01))) (q (q (w 0x1f7417e81130a2e 0x8b415087e30aa2 0x261455e42138656 0x134c26c81d90aa2) (w 0x1ddc1888112888b 0x84c04741138656 0x1f62047c4d909a6 0xfcc31d42138da2)) (q (w 0xa843f185d30426 0x854089421387a2 0x24745cc8877045a 0x23c15087e30656) (w 0x15c40cf41138426 0x237427f419f8b56 0x99c42f81e50fbe 0x67c5b086f900ea)))) (q (q (q (w 0x1f8c13582db0fce 0x229a0cfc4c50c66 0x15ec28282fb11ba 0x1f8c3cd832b033e) (w 0x84c04787e50542 0x44c2e386a30fc2 0xe5c29a408f80e6 0x1f8c1f788a68227)) (q (w 0x229a0cfc08f0542 0x1f8c18a855d15ba 0x84e195808f0542 0xfbe04785a1114d) (w 0x145445388d9011d 0x164c26b843b06a2 0x23c1df87dd0b22 0x1f8c1f785c90aa2))) (q (q (w 0x67c3bb42a18542 0xcac15082a5033f 0x67a047c213011e 0x23c109832b0622) (w 0x117c2318660811f 0xf641ea8660833f 0xa8603985a48427 0xcae0ce82a58612)) (q (w 0xd6c1eac8f30a41 0xfbe1f9848487b3 0xf961f283e91169 0xfa626881f109ed) (w 0x145e1888315179d 0x40608081070d15 0x14da083c0730a3d 0x7441414535919a)))))))) (q (q (q (q (q (q (q (w 0x6243a6428383a6 0x1fcc09787be8ae3 0x75c2ae88f48b23 0x18ee14a864a8b5b) (w 0x1be619182db0f55 0x20414583271089 0x18bc136826f00f6 0x1f4c4128225109e)) (q (w 0x1d660f787c11026 0x9245728b8f0745 0x2474221853d00b6 0x136440f87590aa2) (w 0xc8c3d58321102a 0x1be44168a1b00e6 0xdcc2878a4880b7 0xc1424f89bd1006))) (q (q (w 0x1e3c09188e5060e 0x20a413986f9102a 0xc843e081a300b6 0x89442746f989de) (w 0x1fd23acc7c1104a 0xbc424a85450cd2 0x213c47286730436 0x7bc3ac81230a42)) (q (w 0x9cc37c84d9103e 0x1f04039805b1052 0x68c19183210f56 0x242c42887e480b7) (w 0x1fd402d87690346 0x239424f84951006 0x68c2d280730f82 0x28ea334c27300e6)))) (q (q (q (w 0x745ab861f060a 0x9a40ba826d04de 0x18cc1128869097e 0x1cc26285f110ae) (w 0x2e1c0ba46f9858a 0x38c16a82d7060e 0x131425f85a510ae 0xc142f1475980e6)) (q (w 0x1dd60b88b6505ee 0x1dd43448b570fad 0x1cc26285f10516 0x1d2c199848e8eeb) (w 0x5d413587f5023e 0x131442b86210c86 0x1e3c40987d30106 0x16c3b481a3102a))) (q (q (w 0xc923bbc82900e6 0x1dd237cc0830df2 0xc1c16b807900fe 0x6cc32983350eb2) (w 0x1be4412475980e6 0x204c3e986690eee 0x16c3b481a30f1e 0xec41db46698f82)) (q (w 0xede02d87688763 0xfea2fac1b50be9 0x3e444043fb8932 0x1be61358b688933) (w 0xf3a3bbc13f02d1 0x1c4260479b8106 0x1f1e0c989448f83 0x2f6c38f818f0eb9))))) (q (q (q (q (w 0x6161ad81848faf 0x1f663fa89170fe1 0x20023eec9170e8d 0x102c3ec47df88ce) (w 0x10f421745858b0a 0xe7c2a0443d8b7a 0x22f446d879a8fb3 0x1de03b87fa8fc3)) (q (w 0x1f964438aa91001 0x1f9e0c180931095 0x20b63ff83970d5d 0x2d8a440c9ed0965) (w 0xf841e648a791f6 0xdf61be850e919b 0x10ca46dc6790d35 0x13ac12748dd88ca))) (q (q (w 0x99c1398baa849f 0x125443248f384d2 0x163e2d0858e91eb 0x7da2ebc5d71661) (w 0x17544dc41f784fe 0x13e2e8804e9217 0x149a1f1c5d507c5 0x22dc51645278962)) (q (w 0x23b62ea88ec922f 0x1af2492c3471561 0xd1c01e45cf8b9e 0xd1e1a383fa807b) (w 0x159a1fdc1b513ed 0x1cc19a456780e6 0x13e2d8804e8d7b 0x23ba463c5d5118d)))) (q (q (q (w 0xfdc01e45d58baa 0xd1e1a58346807b 0x24ea477c0fd12b9 0x1384279492b81ce) (w 0x2516092873e925f 0x1c1a4a5c0591029 0x1614471495780ea 0x18aa2c2c5c10d8a)) (q (w 0x25943da462b80e6 0x1bae09786ea91c7 0x1b8e3718bd702e9 0x6560ca83df0da1) (w 0x20b63ae882d0fd1 0x225e29088af112d 0x25663b3827b0de1 0x7f24aec9cb02e9))) (q (q (w 0x20c3b34965836a 0x26a603989e29317 0x164a4d6c0f10181 0xaea4dac4270552) (w 0x10b424149b786b6 0x14f41278544885b 0x12c625881b6849f 0x26e63d280e70ec5)) (q (w 0xf224e5c9f10a81 0x12aa4f1c68d118a 0x1bf22c4c4330b12 0x27b65de873f033a) (w 0x1efa4f8c3a113e9 0xd6c4dc49f587ba 0x1daa228c4510576 0x42a4dcc70f05d2)))))) (q (q (q (q (q (w 0x2bec01a410b86f6 0x31c3bb49f788ca 0x28b63b088988eef 0x116c22c84fb05fd) (w 0x224c49142ff81fa 0x2d1c333856c89f7 0x243c3d348938a0e 0x48458f8736921f)) (q (w 0x127c3a188989477 0x2c2c51d87b2948b 0x292628c88989477 0x1bea527c22510dd) (w 0x2ebc3ce4a538326 0x1c1c0c9862094ab 0x203c3e880731252 0x6243a44a598f16))) (q (q (w 0x2541424a5d8ece 0x2544372425384a6 0x49435f83090802 0x10ca142c5210ce6) (w 0x1a3419a847f0216 0x182c30486030ca6 0x234440243358612 0x6740d0872d0e16)) (q (w 0x21ba301c8190336 0x1c2a305c1250612 0x1c3235fc805034e 0x2cec2f1481985d2) (w 0x254616a82d70c3e 0x2986111807b0c5d 0x14c253ac0e11665 0x13ca1d4c3a9075a)))) (q (q (q (w 0x104253cc20b0406 0x106422c441189aa 0x1c340d0871e950f 0x6940cd873e952f) (w 0x13343dd4a99952e 0x2b7c3d34aa98f7a 0x2ace11288589563 0x23aa55bc66f079d)) (q (w 0x189c1144ac780e6 0x189e03988da8453 0x21ba242c9750909 0x151246dc6e51712) (w 0x1d9a2a2c53d10ba 0x6da42ec7070326 0x63c0c986ed0e02 0x2b3e10288768e03))) (q (q (w 0x1b9a1fecb2907f9 0x3cc0c046e7872e 0xaf42b64ad3810e 0x2b6e0388620857b) (w 0x2b7e3e987690e12 0x1f6a56dc27115b5 0x137c3f5881315ea 0x294c3ad47db89ca)) (q (w 0x16162c2851e94a7 0x2ba6396818f0ed5 0xaf42e78bfd1071 0x20e60c8807304e6) (w 0x1d9c576c1971001 0x131241cc83915eb 0xefc12c4b0395b6 0x9cc476406b80d6))))) (q (q (q (q (w 0x1d840c4874291db 0x2842f9876191a2 0xe243a84b0b90ca 0x85c294438984e6) (w 0x2140c0438d871a 0x244c37345298276 0x2282373c7c3104e 0x13fa450c00915f2)) (q (w 0x5344bd4b0d96aa 0x25ee0d58528829b 0x2a92444c88908ad 0x1bc5ab46678cce) (w 0x2d6a037c17702e6 0xfbc2644aa58372 0x2c4e1708b8687df 0x1eaa525c1871495))) (q (q (w 0x16c18f876910e6 0x1cac0d280730cd2 0x1eac18f866890e7 0x265c4b089a28cd3) (w 0x187a3d5c521110a 0x1d2c08e85db05c2 0x5d406980d5154a 0x20540418aa70c42)) (q (w 0x1da456d870910ae 0x1e3c3e9881300b6 0x200c0d18073098a 0x1c2202dc72b10e6) (w 0x9cc138882916fe 0x16c40a88d081a7 0x127c19088e48e57 0x1e3c2d2872b15be)))) (q (q (q (w 0x68c03984c51026 0x1202069c05b01a6 0x1312240c689014e 0x1f4c3c782730f2a) (w 0x1cae0d180731026 0x148433981290901 0x19c01e8ab48903 0x26c04e83510052)) (q (w 0x6d440a80330f22 0x2ad40b3806a8053 0x14c01d803906a2 0x19940318099013a) (w 0x3340658a170052 0xa60da8815018e 0x205401485f51379 0x344395882900b6))) (q (q (w 0x1f4c310826b154e 0x20c409878f098a 0x182014c0730346 0x299c2fb80c30616) (w 0x46c2f285db0cc2 0xf2c1ba801f07a6 0x28c13680830f36 0x14bc27b403d823a)) (q (w 0x7bc334405b84d2 0x864412881f00b6 0x1b441e088a90666 0x1d2c09087f5007a) (w 0x18840ba826b0052 0x1b5c44e8083154e 0x131430288af0cde 0x1e3c290869b0b8e))))))) (q (q (q (q (q (q (w 0x1cc40a88130fa6 0x23406981a31006 0xf2a014c72b1052 0xf6241839113b2) (w 0x4640ba860912f1 0x1e3c581403d807a 0x68c03988130fa6 0x26c2014c0290e12)) (q (w 0x16e105837f0b6a 0x812014c029076d 0x37c1e340618666 0x112c1e6406b881a) (w 0x1b42046c5d507ba 0x1845cc40c38342 0x854106850081a7 0x46e33388cc81bf))) (q (q (w 0x161a0b3c12f02f1 0x176c31482910812 0x153c4df86b30d6a 0x6c12182090aca) (w 0x9a442783790092 0x1a8c262863314e2 0xeac28f86c50b8e 0x2b62024c4cd0a6a)) (q (w 0x1cc469417991d6 0x3440c1817b0e1e 0x127c386871d0662 0x142a0bdc7230912) (w 0xea411e82b70b32 0x13c429885870e5a 0x248447f85b915b2 0x1a0c2cb866d0d46)))) (q (q (q (w 0x11ec2e686b10d0a 0xe5c0bd84590802 0xe145068727099a 0x1c6438889c106a6) (w 0x22641f687250052 0x19dc39184890e3a 0x270c44c417b892e 0x19dc244817b0e46)) (q (w 0x1c3419586ec82f7 0x1c8c139849f07ea 0xc8438b817b0e52 0x68e52488d882f7) (w 0x6ca102c49f0be5 0x19cc203420d80e6 0x2ec2908689002e 0x1cc39087110052))) (q (q (w 0x1c8c44c8373040a 0x1c3c244871d0242 0x16424f870d02f6 0x2b0401440bb8912) (w 0x12f457083c882f7 0xf6422a823d88c6 0x148433e866f06b6 0x1ca41ee873c8523)) (q (w 0x141416d872d0a26 0x1aec392830b8a02 0xc2a195c1b30522 0x112423e430b8bb2) (w 0x21bc196884e86eb 0x2041ae83cc870b 0x12f422f847b12aa 0x28c1ba43a988c6))))) (q (q (q (q (w 0xd6c4db83a908aa 0x2d1c040829086eb 0x19cc1ba84bd0892 0xa46290866f0cfa) (w 0xf3c1cb83e915c1 0xf4c45a861b1602 0x221435184ab07ae 0x102c34085c70ce6)) (q (w 0x19bc1bac35b0806 0x1c8438c87110d02 0x176a1dbc71f0bb2 0x29841668951015a) (w 0x238c38a80d103de 0x1c44190832308b2 0x18cc20087210e32 0x17645ed84c50c7e))) (q (q (w 0xede1db871b0e3e 0x9ac3938b990b11 0xf34133839707a2 0x2040f8835f079e) (w 0x19bc4428633076e 0x1c7c2ec8681098a 0x2c140bf86dc876f 0x1c6c22c8457029a)) (q (w 0x1c4427783b70522 0x2f6c54b85d90e42 0x10040c1846b0e3e 0x79c183828a82ff) (w 0x86c1c2886f0c96 0xe4423c808100ba 0x1a0433783c9079a 0xd4c4ad83d10086)))) (q (q (q (w 0x238c2ec87210e32 0x60c19187150642 0x1c7c5ed80850276 0x115c54b846b00c6) (w 0x11e437240438802 0x19bc4c883cf065a 0x17614a8681098a 0xe5c39384d50c8d)) (q (w 0x1a0433783cf0722 0x1b402e8029070b 0x1c4c04f81390302 0x2c1422e835306d6) (w 0xc8c47187150086 0x1c8438c87110642 0x1c7c5ed8a970bb2 0x5fc39284010306))) (q (q (w 0x176084897a8087 0x1ec11e894d0955 0x1c8438883850102 0x6cc346840b0052) (w 0x4262ec85210cde 0xcbc4a88b7d109d 0xd4c1ae830b03ca 0x1c4419088e30212)) (q (w 0x1c9420687210e32 0x1aec262863302fe 0x176438d87150366 0x2f6c54b804300ba) (w 0x12aa021c46b0e3e 0xea415d847b0782 0x1a34337867d0ce6 0x4262ec81b30a42)))))) (q (q (q (q (q (w 0x1ca406986f30e4d 0x13144c8826b04e6 0x1c8c39087190e22 0x1b0c0c0806d0bb2) (w 0x1c44389809f0212 0x5fe5ed81830e42 0xb4015832b0e35 0x21c0c080d1160a)) (q (w 0x1c84388817f0026 0x60c19187150bb2 0x1b34488417f97b6 0x1644de84a1085e) (w 0x1c8c0bf800b00ba 0x11dc5ed83230e2a 0x4642ec835880bb 0x251c488405d80ba))) (q (q (w 0x1c5439189bd0b8a 0xc8c18d8319160e 0xc84471805d17b6 0x2f6c54b83230086) (w 0xd62021c46b0e3e 0x1762ec81090262 0xa2084c06912b5 0x125438e417f9172)) (q (w 0xa20d9ca970086 0x1d443ae423d9506 0x1744202430b8ed6 0xe16205808e8657) (w 0xa21d4c0d70175 0x275448b43b78b2a 0x102c23d43c18af2 0x1d6c58f85b2878f)))) (q (q (q (w 0x101614582f487d3 0x2e42204c8611495 0x132c327440d91fe 0x11564fe80288893) (w 0xa222ec369011d 0x20c0b3446390f6 0x11e647d852282cf 0xf621d4c3a91629)) (q (w 0x28fc01443d980e6 0x218c52e85a488fb 0x228225ec0730f7e 0x282285c2550b46) (w 0x222c516451f8ec2 0x225a291c1830a43 0x64c381452f80e6 0xaf603982bc8a9f))) (q (q (w 0x7040e181bf0959 0x1ae094806a895b 0x1daa2b2c8c30051 0x1084014422f845e) (w 0xabe2bf82ae8843 0xa22c4c5a70051 0x135401445938b26 0x1656438802889ab)) (q (w 0xab2269c57f09a5 0x15fc21742ad8afe 0x10ce0398432885f 0xa22d0c5a10051) (w 0x109c01444198832 0x15ae039856a884f 0x11fa2b4c0730ad1 0x1cc255447f80e6))))) (q (q (q (q (w 0xaa615480288957 0x15b2153c2a70051 0x1cc25f456d80e6 0x168e4968028897f) (w 0x22b226cc57f09b1 0x107401445a580e6 0x169e2bf89c0883b 0xa22d9c9dd0051)) (q (w 0x1cc26245b59092 0x1736039869a898b 0x1bca2e3c0730b8d 0x1cc2ce45d180e6) (w 0x17663c280288b3b 0xa22fbc57f1385 0x15fc5044629905e 0x199639980288c97))) (q (q (w 0xa2333c0730dd1 0x2a1401446699512 0x1a0e03986a08cef 0xa2342c0731525) (w 0x15fc2d74689944e 0x55e03981568b5f 0x1b2234dc57f1471 0x230401446a180e6)) (q (w 0x1b0e57d80288d63 0x2bda364c0730da1 0x2b7401446d18afe 0x1ba62bf8abc8dbb) (w 0x1b92376ca810051 0x2ca401446e580e6 0x1c264a180288de7 0x1b52386ca050051)))) (q (q (q (w 0x2c9c01446d580e6 0x1c4e03988448e23 0xe7238dc7890051 0x1cc427439d80e6) (w 0x1c8603988508e3f 0x217a2dbc0730b6d 0x1cc553472780e6 0x1cb6039886e8e57)) (q (w 0x129a25ac0730969 0x1cc45244a780e6 0x1cf62bf89a08e67 0x2ba3a5c57f1819) (w 0xbac01440af80e6 0x1d8603989aa85d7 0x18ba02cc0590051 0x2edc014462f80e6))) (q (q (w 0x1e1645180288ed3 0xd623c4c0730f19 0x1cc4cb435980e6 0x188603986208f1b) (w 0x253a3c7c073141d 0x1cc082479180e6 0x163e2c78028820b 0x18ea3cac8d90051)) (q (w 0x1cc5a5463b80e6 0x1fd656180288fa7 0x44a29ac0730a69 0x15fc222411380e6) (w 0x200e03988dc888b 0xf52409c073140d 0x15fc21e43d580e6 0x170603985c0887b))))))))) (q (q (q (q (q (q (q (q (w 0x10b240ac8bb0051 0x1cc4ae442d8afe 0x182e039860a903f 0x21e2412c0731125) (w 0x1cc4e8482980e6 0x21160398880905f 0xa2424c9f70051 0x26d4014484f93e2)) (q (w 0xcd6039833490a3 0xa1603982850051 0x2c0a42fc07314c1 0x1cc527486180e6) (w 0x21c603988da90df 0x2b52208c4110051 0x1cc0ca487380e6 0xe260398388832b))) (q (q (w 0x16162bf80730b09 0x1eaa3edc57f0fb5 0x2a1c01447ab80e6 0x1516039854490f3) (w 0xa243dc07315b5 0x15fc46743fd87fa 0xf6039803c8aff 0x30a240c0730901)) (q (w 0x1cc08d40c380e6 0x172e2e580288237 0x5e2024c0730091 0x68c014417980e6) (w 0xa4603982908347 0xa2039c07306e9 0x142c014437594b6 0x142e43187be8053)))) (q (q (q (w 0x29b217fc2ff0b7d 0x13345a84863899a 0x11943fb48818b8e 0x44c3d9488b8fd2) (w 0x44e08987a69127 0x225e3de81570f75 0x1d8c3b2864115d5 0x15ac1be85689147)) (q (w 0x1eec17d879686fb 0x69402148a58f7a 0x22e63658434915b 0x20ba33dc67b0e51) (w 0x4943c748bb852a 0x230e46886f49183 0x1cd2257c627095d 0x6943cf849f0336))) (q (q (w 0x230c3cf46278e2a 0x189c3d181a1033a 0x127c0d3879e833b 0x1dba461c19d0e6a) (w 0x3dc4b28529107e 0x31c3b748cd8076 0x1eb2294c5290bea 0x2541e889db02be)) (q (w 0x14a407a808500c6 0x23c01d849f0f3e 0x3d63d189bd119a 0x2b4c07981610be9) (w 0x3d63d189bd01ea 0x127c46186f50482 0x60c313819d0e6a 0x67631984c482c3))))) (q (q (q (q (w 0x90604783530b4d 0xbd2294c48b00b1 0xb5c5b746279226 0x1e4c3a6819f0d7a) (w 0x194c23287d5102e 0x12ec4f6820d10da 0x1b7412882ce8fab 0x1c4437985749187)) (q (w 0x1a3c1ef8b088e23 0x15d428288b308ca 0x1a3e36488048aeb 0x1f040f288911649) (w 0x1f0c190876b01ce 0xb6c3a6870b054a 0xb14135827d13da 0x275424484950aba))) (q (q (w 0x22a42ae82c5011e 0x77c454871103be 0x15740ef88c30aba 0x9440ef82ce854b) (w 0x9ac03a8726859f 0xfde1fb8a288e23 0x1f060ef889f1151 0xa943e082cf0da1)) (q (w 0xb3e301874c854b 0x1ba2301c31b0da1 0xf023e0c1dd062a 0x162461c27d0aba) (w 0x150426b48cd8da2 0x15444886d10e36 0xaac0c089bd00a6 0x77c0ee83210276)))) (q (q (q (w 0x230c4f642ab8aba 0x75c0e981fb0556 0xb140c182a5119a 0x1c6e16d82ce8557) (w 0x34c119825900ce 0x2c2ae81df04fa 0x2a544f642338642 0x8ce0c189110466)) (q (w 0x2c2435f83df13b5 0x22cc15288cd011e 0xc840aa4259858a 0x2b4c0438033145e) (w 0xaac002825904fa 0x60c48882a50466 0x26401d89168467 0x9f404280650126))) (q (q (w 0x69c58440658aba 0x3cc07681d300ca 0x60c45989110466 0xb141a14065858a) (w 0x60c0ef833100ca 0x19418d871a80cb 0x1cdc0d087b480cb 0x174148807281e7)) (q (w 0x1cc43a087390e8a 0xa1202ec54d0342 0x1fa439f87fd0892 0xb1402c808f00ba) (w 0x171c33685cd0dae 0xa643898a6a80e7 0x1cc26c82950e66 0xa9426285f101e6)))))) (q (q (q (q (q (w 0xc5418d82570606 0x60c198407380ca 0x1ce0ef80730467 0x58c02e81c7011d) (w 0xc8407982c5068a 0x2b342e3866d10ca 0x77c4f6827d01a6 0x1574152806500e6)) (q (w 0x96628e83f680bb 0xa162ae81df137a 0x15f42c2864b011d 0x147436e8acd01a6) (w 0x105404742918b2e 0x1704200840b0557 0x1bdc14a85c90b2e 0xb140d381a50366))) (q (q (w 0x212c190855d0dba 0x17403982851272 0xe12224c065054a 0x1c443fe85c10bee) (w 0x26f42e485970522 0x1bf43f487b5052a 0xa1442583210892 0x1b740ef82c500ba)) (q (w 0xa94032855d00e6 0x2c3a02ec1df0466 0x156c4de406583ae 0x1b64120407383be) (w 0x1fa43ff87fd02f2 0x136c2e386c90cda 0xc6c2ae86dd09b2 0x1453f41798942)))) (q (q (q (w 0x134c448861303f6 0x5e45668065137a 0x75c162807307a2 0x1b7402e82a503be) (w 0x1ce24f831b0aba 0x20820bcc9d31389 0x180a119c7c31566 0x141422e424180e6)) (q (w 0xa4616283f700b2 0xb5c16a8ab30619 0xa443e9870b04e2 0x173432b86330dae) (w 0x209c41089bd098a 0xb1416d88170f26 0x174152823503be 0x1574120807302b2))) (q (q (w 0x249c1e8868e8483 0x157424f81df137a 0x1cc02e824105b6 0x20143b0870a8483) (w 0x184c13e839105b6 0x1740ef824101a6 0x1ce18d849f00e6 0x1b2c35588e10869)) (q (w 0xb5416b86190bd2 0x158c3db87710483 0x173447f86d7046a 0x904163892e8523) (w 0x17242cb85830386 0x8d42b18291062a 0x173447f86d70aba 0xa4657283e68387))))) (q (q (q (q (w 0xf042af87110e09 0xc542e485a90aba 0x15740e184cd1552 0xa9426c82910b62) (w 0x15743e0896e8387 0x19ac1558762870b 0x1fbc2e889370802 0x206c3a282d90e4a)) (q (w 0x232c1c282910386 0xa9403982c5020e 0xc2439941c389b2 0x9020c6c18d0e8a) (w 0x86c3f5891d11fa 0xbd416d81250382 0x8d42b183091246 0x13142f8829509b2))) (q (q (w 0x6342e688ff0dae 0xaae15280730386 0x1f721c2c4cd0e8d 0x15742e485970522) (w 0xb6c1c282408523 0x1d04148824b123a 0x23fc0c682ab0e62 0x70c14a85cd0dae)) (q (w 0x1cc11a856309b2 0x2724032418d854a 0x15742e486d10b2e 0x125c36488b28387) (w 0xf4426983bb06a2 0x247416d89128523 0x29cc17a89d50522 0xc0c12b82510496)))) (q (q (q (w 0xb1417682950386 0x63402e855d03be 0x173447f84c50be2 0x2b3c1f983448387) (w 0x144c4cf825709a6 0x1962ae81df00ca 0x1fda125c9450fd1 0x70c4b74257824a)) (q (w 0xa9403980650f82 0x196162855d031a 0x63616d82570e99 0x15742bc83d10d91) (w 0xf4402e86c88387 0x22c42ae82578af2 0x1b9a148c06502fe 0x174176862b0aea))) (q (q (w 0x1640478ae504fa 0x129403286dd0772 0x94415285c90882 0xb14039855d0522) (w 0xa9403286dd031a 0x1574148825100e6 0x237c13582a0831b 0xc542e48441094a)) (q (w 0x174152855d12d6 0x23a148c18d00e6 0x1ed2155c0590faa 0x70e18a82510386) (w 0x15740c682910dba 0x95a0c6c06500ba 0x165c2ae8a3104a2 0x16b42b28163031a))))))) (q (q (q (q (q (q (w 0xa940e1825110ea 0x165c518855d00e6 0x5fc02e8065031a 0x23542d6416380ca) (w 0x1940b188c903be 0x9ac02e82a082c7 0x484204405d82c6 0x167c3fb8b2504ce)) (q (w 0x1c416282db064e 0x23445a48b091742 0x22641f689271222 0x1cc15281df058a) (w 0x172422080650dba 0x58e2ae805d0606 0x8d416282ab1165 0x15e413e826b074e))) (q (q (w 0x172422084a50772 0x1b7403982a502c6 0x1942ae805d0606 0x624090852e80bb) (w 0xec0c189ce80cb 0x1f5c4258077137a 0x9f4033809c80e7 0x3c13f8b4c8243)) (q (w 0x285c01d80730242 0x212c03b87d7137a 0x1ce43284a10306 0x2c6a0b1c0fb0efd) (w 0xec090827f139e 0x1dfa090c18310ca 0x594031810f004a 0x60c0908aaf0136)))) (q (q (q (w 0x285c0cb87d70076 0x128c03983511096 0x22a012c8650942 0x26c0b280630d8e) (w 0x273c1c04073813a 0x1f5c50b803b00e6 0x941a881831096 0x1dc43284a10946)) (q (w 0x1ce1918160804b 0x1162045c0ff14f5 0xb64039409d885e 0x48624f87d70366) (w 0xfd4391819b0e85 0x4842f98a99071e 0x63618188b68243 0x4844ba81891489))) (q (q (w 0x66e0908975145a 0x23d20e1c1ed0599 0x2dc38442578912 0x25a148c669047a) (w 0xf7c3d486f5155a 0x11fa04bc7a307ba 0x25e0b0809713c6 0x25c152c4890f3d)) (q (w 0xd4c1c3805500a2 0x1bcc36186290ede 0x168c4a483510722 0xaa433b8421083a) (w 0x1e8c26b8291047a 0x1b0c3c2876f0d0e 0x8f415484211292 0x1a22028c7a30522))))) (q (q (q (q (w 0x25e14881530d86 0x14604b85d900a1 0x122443b8bbb0f3d 0x1cd426186090d1a) (w 0x53c42787970ea6 0x58405a876f0d0e 0xed438480d10d86 0x108402884d5029a)) (q (w 0x1e42f38960812f 0xf3c21983d300fe 0x1824336868d0792 0x1db43d088bd0c1e) (w 0x3441a981610f32 0x1c5404f83910c52 0x73407f875301e2 0x25c2d183a100a2))) (q (q (w 0x25e15286c30e12 0x18a402889f309ad 0xd42028c0970f46 0x279c2a8848d02f2) (w 0x168443f409789aa 0xae418640b59152 0x175c47682450416 0x1a5c32b83dd0d82)) (q (w 0x53648586910bda 0x1dfa0bcc8ff0b99 0x2e42008c011034e 0x20dc2c341a7860e) (w 0x142c27d8bec854b 0xaae3df87490f52 0xc361a483091489 0xc5627584e70a7d)))) (q (q (q (w 0x86c18a82251019 0x1ee4097830d0e5a 0x77c1918abb0fda 0xc3618f81e103b6) (w 0x76c0f088fb1789 0x1e8a186c30d03be 0x122418643158646 0xcc07c8114861b)) (q (w 0xd2624a831c868b 0x1da1c2c32100ed 0x1c4c1508295062a 0x2034562826b061a) (w 0xbb40ef84e70886 0x252c3324077831a 0x1dc45b831d092a 0x13b427381e105da))) (q (q (w 0x1b2203bc34f03be 0x13ac27482a1127e 0xc5c3a181a10606 0x1fec03b87b9116e) (w 0x79438f4077861a 0x9cc27484e709fe 0x1fb20c6c0771022 0x7c424a81cf0266)) (q (w 0xc14183874303d2 0x1c4c441882f0e3e 0x2034112818d0cc6 0x13ac26e84e715e2) (w 0xc343fd87cb0f02 0x9cc40a82890f72 0x20440ef81e103b6 0xd2445b418d80ee)))))) (q (q (q (q (q (w 0x14d20edc1df03c2 0x1fb411284cd072e 0x1ec44478ad883c3 0x13f40f2835307ba) (w 0x1fb40f0880909fe 0xc343fd84e909ce 0x76c11280771022 0x13ac2738af1101a)) (q (w 0x6360c687b903be 0x6360c6830d0709 0x63418689690ff5 0x1dc408820d0d1a) (w 0x1dfa0c6c8d100ef 0x131c34041db97fe 0x78649486bc83bf 0x18ba0f4c4d51519))) (q (q (w 0x10bc02c430d844a 0xc761a58493062b 0x22621a4c07706a1 0x1dc454434b80ee) (w 0xd4603b8962869f 0x32007c077001d 0x1dc512400d80ee 0xe1e03b848e870b)) (q (w 0x9321d0c0771379 0x1dc5f7424d80ee 0xf9e03b89348783 0x12721f6c0770f09) (w 0x1dc50b43f380ee 0xfee03b83fa87ef 0x23e21fac07707e9 0x1dc198440980ee)))) (q (q (q (w 0x6de03b81b68663 0x220b7c07702dd 0x1dc5ad400980ee 0x18603b8060883b) (w 0x2282224c077159d 0x1dc1f7445d80ee 0x68e03b81a287df 0xfa242c0770909)) (q (w 0x1dc069403f80ee 0xa603b802881a7 0x25a247c07717f1 0x1dc05a409780ee) (w 0xce4112853480ef 0x1d5a05ac7af067a 0x19bc3cd849d8642 0xce419b8681016a))) (q (q (w 0x128e1fc873a8943 0x129619d833d123d 0xce419b8ac70f35 0x2bc224ec49d0987) (w 0x1f3c24e84d500ba 0x12843e785510942 0x12960bc84a48943 0xc843d744a18942)) (q (w 0x128626187570942 0x13dc263c6a30b8d 0x7bc19b833d09bb 0x1932250c4a10f9a) (w 0x1d5a19ec33d066e 0x8e453144e78986 0x20cc24487c889d3 0x1f3419e86a50cde))))) (q (q (q (q (w 0xcdc02c829109aa 0x12843e882c50672 0x129424e80b50f9e 0x2d2205ac49d0f5e) (w 0xf2438c87c907a2 0x19b406d87571066 0xcdc2e381df0986 0x12843e8833b0672)) (q (w 0x1e6205ac0b50f8a 0x2d627380b50646 0x17642e180590cc9 0x7ea06dc45509aa) (w 0x4b40ba4291930a 0x26cc2e0433780f2 0xcee1fb85788673 0xcf64be883f06a1))) (q (q (w 0x3221a8c2050fad 0x11d443640c98836 0x9cc13789be88ab 0x175c30a44758486) (w 0x188224ec20d0ca6 0x99c0df82cb0f42 0x2274262872b0106 0xd22250c0b50b8e)) (q (w 0x10c442a89750936 0x141c10983dd1202 0x1e843d285e90b9e 0x80c592823905b6) (w 0x17b41338265037e 0x127415c85c7113a 0x80e05a815d04e6 0x22ca109c18d02b9)))) (q (q (q (w 0x1d4584821312d2 0x80e34088850406 0x2d4040807b0bb5 0x80e10186148427) (w 0x17a2252c1ab1499 0x130e05a87ab05ca 0x11a4230895508f5 0xe9c1a444698816)) (q (w 0x71457f8782874f 0x119419544e7837e 0x13ae05a865a8657 0x5ea276caa113bd) (w 0xae4ff802b06d6 0x54e0a881530d15 0x22bc0bdc25d1349 0x1d9c34084bd0e5a))) (q (q (w 0x297428587490f7e 0x52c0a8811906d7 0x2f0c4d241418282 0x22bc1478237040e) (w 0x1aa4372872d097a 0x1d9c407878b0d02 0x297428587490f7e 0x1214383414b816a)) (q (w 0x2dac0c581871002 0x11620a8c7490ece 0xb7c41541018202 0x3c405b84630e52) (w 0x21b20c3c4270e12 0x62e3d4818708ce 0x6bc0368b0d0135 0xf3c28c84d50076)))))))) (q (q (q (q (q (q (q (w 0xdc41d2888706da 0x120c1c8800b000e 0xd4c1e88141084e 0x1b240c587a9030e) (w 0x1a4a1b8c5c70cda 0xf4c45a821303d2 0xdec22f8371074a 0x171c364886d0cda)) (q (w 0x1e2c04f800b000e 0x1f8c2418391101e 0x50440087a9030e 0xf920f4c0b5084e) (w 0x45a037c0b500de 0x1bc38381b50076 0x117c5558387018e 0x1b2443686a9115e))) (q (q (w 0x1efc407878b0d02 0x20043b380e70ece 0x62c0f481870fc6 0x1be24487a91002) (w 0xd341c385f50111 0x2c453e818117b2 0x2c00385a10b26 0x20040c18141084e)) (q (w 0x2bb20c3c06f0912 0x62e3b381510916 0x1be30a806f030e 0x1224400820110d9) (w 0x1bc15382eb08c6 0xc8c0c54187884e 0xc02037c06f030e 0xedc428853b0b8a)))) (q (q (q (w 0x120c03780070b2a 0xe940058141084e 0x1be21381410016 0x61e1ea83c50d05) (w 0x1ca406c84bf0fbe 0x7a640081970fc6 0x191431c84950e91 0x1efc1448767020e)) (q (w 0x123c08642a78646 0x39c45e818302a2 0x2c53e80b10ece 0x6bc088410d800e) (w 0x2c53e80b1021a 0x1a143a4410d800e 0x28543b381a91252 0x1c1c4ab81110306))) (q (q (w 0x1a0432988af021a 0x2c415387a9041a 0x1efc003800b14fa 0x2fc5a240b18fc6) (w 0x43607384be817f 0x52a088c7671316 0x674434414b9556 0x24344a0871e82a3)) (q (w 0x67605a85c7113a 0x442153c0f108b1 0xc8418f87a90316 0x34439541118fc6) (w 0x44421184590316 0x1caa088c3210ece 0x2c439480d9031e 0x1d9c08880bf0fc6))))) (q (q (q (q (w 0x2fe26688228163 0x44404f848b0295 0x7a43b340d980de 0xbae1e986c883d3) (w 0x1fc0c385e7033e 0x2d435484bf0256 0x203c3c5809f032e 0x4443df80d91002)) (q (w 0xdc63b387e301ce 0x262c52c803b17ed 0xd221bdc0ef0ece 0x30420f837b0926) (w 0x3bc262814b018e 0x3640f483710f52 0x1bc0888141013e 0x2c08040c18162))) (q (q (w 0xe1a06cc0c10846 0x1d2416f882b0d9a 0x22bc3b387290c62 0x52a080c7a90d02) (w 0x36408089ad018e 0x4443df8141013e 0x30421180b100de 0x1b419789908163)) (q (w 0x30605a81830302 0x96c2f280e90599 0x299c19382f50446 0x13140c0806d1322) (w 0x17342f581070c8a 0x11fa06cc0b505aa 0x6bc0d888010fca 0x406407878b01b2)))) (q (q (q (w 0x30408088bf0fc5 0x203c3c5809f052a 0x1efc106868d098a 0x2c4076806f0222) (w 0x1be0588b5f0282 0x1bc33d83230161 0x2c609282aa80df 0x6a40d887491002)) (q (w 0x2c43a4410185da 0x9d44008a9505da 0x102c07686150202 0x2c603787f30fc6) (w 0x2c605883210f7d 0x220c080c6010215 0x68423f8433041a 0x494285880f0f16))) (q (q (w 0x2d43f987bf0e92 0x1c0c680888223 0x6c40c081418016 0x3b403781111002) (w 0xf0404441118642 0x18520a5c00b000e 0x16a0f4c5cb0522 0xda41ec839308be)) (q (w 0x19bc407881d0d26 0x1ea42e386a30d02 0x132c5464275816a 0x2eac4828a6d06a6) (w 0x248413a81e91046 0x200434085c70cde 0x6a40c0806d0296 0x1fcc00383210222)))))) (q (q (q (q (q (w 0x2c43f180ed00de 0xc8428540b19352 0x60c0d781a903c2 0x1efc16480d88223) (w 0x83432981110642 0x3b4407878b013e 0x2c605887a90fc6 0x494436810b0185)) (q (w 0x203c3c587490a16 0x36605a87bf0fe6 0x3640a5c48f12c9 0x50440080c100de) (w 0x1b404484c51322 0x44419081810f7e 0x1c10686530c02 0x203c3c5809f0016))) (q (q (w 0x2d405887a901da 0x7cc5c640898646 0xf6c45a8ae10c36 0x6343838957168e) (w 0x208c2758411103a 0x113c1d783990726 0x100c33786730d46 0x23041ac86810b8e)) (q (w 0x1e2c04f84150fc6 0x2f408c87f3101e 0x1bc00381490f7e 0x1ea404481390e92) (w 0x30a037c0b50646 0x159c10688830202 0x1bc400850b069a 0x52409c87bf0e92)))) (q (q (q (w 0x1e2c00380890232 0x1ca2037c0b5101e 0x130a037c06f16e6 0x3c423e408985c2) (w 0x3660778a948163 0x1322080c38b0991 0x39c354411187ce 0xe5c4dd8a6c8283)) (q (w 0x6a60a087e28293 0x1ae20d7c0b51211 0x2d42f041e1816a 0xe05a800283d3) (w 0x179a0f9c0b50bc9 0x2d445a4275816a 0xaae05a86608523 0x177a16fc0b50bb5))) (q (q (w 0x2d42f7434d816a 0xdee05a860686e3 0x2cb21ccc0b51465 0x2d459a43a5816a) (w 0xf1605a8b64876f 0x2d5a145c0b50515 0x2d409b43cf816a 0xa7e05a829e826f)) (q (w 0x1882099c0b50265 0x2d44c843d5816a 0xf6e05a877487b3 0x67a1f2c0b50eb1) (w 0x2d4085419f816a 0xcd605a83348217 0x21c21f3c0b510c1 0x2d43d54411816a))))) (q (q (q (q (w 0x16e05a805a883f 0x2c4a213c0b510f5 0x2d40244463816a 0x2d605a84048093) (w 0x62c22b83530fc1 0x3441c883210ece 0x1b0c0a987090906 0x28ea0a9c0590842)) (q (w 0x12ec456418b82d6 0x16e270805a880b 0xcf218ac3151591 0xbc4132433d800a) (w 0x18cc0ba82f18d7a 0x1a0426288af0cae 0x212c38080a088cf 0x124e08f872c8907))) (q (q (w 0x24f225ec2970599 0x9c42bb44c38306 0x131e2638a7089d7 0x1e4227dc1190a5d) (w 0xa8435d820b060a 0x12fa27ec20d057a 0x6c41f74187830e 0xdae555836a87df)) (q (w 0x21bc05482e30731 0x12c17b40a98e26 0xf0439444ff85ea 0x21740cb818f1002) (w 0x1aa2285c76714ba 0x1bb228ec6e50592 0x65c3aa453b89aa 0x17c419482f48ab7)))) (q (q (q (w 0x22022afc295098a 0x107c07540498092 0xd6c55b868081d7 0x15d654887a88acf) (w 0xaf425b85050171 0xdfc28740b9841a 0x1a3435e890b0572 0x9fc3bd437f8ca6)) (q (w 0x5d403f8406896f 0xe4c30e8290880f 0x23141e683cb06c6 0x5dc06a847f0d1a) (w 0xf74239846f10ae 0x15ac122837e86c7 0x1a5c23f446f8ada 0xd8e1ee836308e7))) (q (q (w 0x11ca14dc2e10535 0xf74041827307aa 0x143e1a68bb288ff 0x19cc45783d7080d) (w 0x3c40b143d78d02 0x101e019811482c7 0xaf433785050bf5 0x66439b456b8d02)) (q (w 0x88c14545778dee 0x17c417b872d043a 0x6643a34223898a 0x135401741998e0a) (w 0xfcc32585288517 0x14a61b2834e85ef 0xda2bec8550e3d 0xd941a4403781f6))))))) (q (q (q (q (q (w 0x1ffc0a887b48b0b 0x25f421f842e82a3 0x4f4003845b0046 0x40c54e818113da) (w 0x27b409e80590306 0x60c0818a9d0302 0x20fc5088408885f 0x1024203842e8813)) (q (w 0x24a204c1830206 0x11aa1dec09b077a 0x22ec4c0442f87e6 0x22ec2bb443f91c6) (w 0x280421741998332 0x10fc05d81110332 0xc8419181610812 0x40c21281810232))) (q (q (w 0xd9c1f940bb8306 0x11ac1c7810308b6 0x4241d141998812 0x2a6409e845b14fe) (w 0x2ec32381990222 0x136421281810642 0x102408180050306 0x1c2402c80bb9422)) (q (w 0x263a05dc1030176 0x132442541098306 0x42605d81830212 0x424088c4c90fad) (w 0x442084c0bb0306 0xda088c0bb0306 0x212a01bc3f302ca 0x44407d8037080e)))) (q (q (q (w 0xde05d81830212 0x60c01b84c910c9 0x2ff43fe40378176 0x4462ad87b48213) (w 0x2ec42583f30141 0xd4201bc0370716 0xde05d80370066 0x4520b2c0bb0409)) (q (w 0xdc0c1816501f6 0x25f418e834882cb 0x43c0668007107e 0x1f5c01b818301f6) (w 0xde05d816510ca 0x28205dc48b11e9 0x2ee05d85f3090a 0x1dfa07dc0ff117d))) (q (q (w 0x3dc0c0808500ae 0xdc24a8a9913da 0x95c244818301f6 0x4f402b85dc82cb) (w 0x3ec2448165029e 0x2a620a7c03704ae 0x53c0aa80bd082a 0xc24399847c82ab)) (q (w 0xdc3bf873f0496 0x3020b2ca9901ee 0x13140d087310e82 0x5840b28057013e) (w 0x53c01b81550646 0x15e54c80f701e6 0x4640aac3290e65 0x584079814f00b2))))) (q (q (q (w 0x15c04281810646 0x60c54c80f713da 0x3dc16c804280af 0x1fa4191816112f6) (w 0x22c478877e8087 0x15c0a780370086 0x3dc2028a8a8087 0x22c0c18bc88117)) (q (w 0x5962028a8e8117 0x10c02b814f0116 0x25ec07b81648117 0x10c02b814f0116) (w 0x22e07b81208087 0x4840a5814f0139 0x15c0a7808b00b2 0x4e45b640438086))) (q (q (w 0xdc00880370306 0xe82008c46b01ee 0x2c3a5845b06ca 0x3dc01b80590022) (w 0x53c02b804308d6 0xd22021c4c30023 0x3dc20a86350876 0x10c26482f7071e)) (q (w 0xfd4008814f0306 0x10e58580118022 0x10e02181830839 0xbda02bc93d07fd) (w 0x4402180a1029e 0x87 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805962143481282566),(4,98967590600871),(6,98967590600843),(7,98967590600851),(8,118209983537185),(10,24846642993039092099235815724867576661325478240270),(16,8892371089404626256054),(18,132506184826913),(19,1040418382992457758),(20,9187564043225106022514),(21,1058472920454586482),(23,1044962122311057576),(24,134156257697949),(26,14362820694),(27,14429511713),(30,66196436693305051794628622),(31,132506251952285),(32,128103306305670),(33,1013428127685623841),(36,284758551601791832739608313890),(39,1035928528602734689),(40,986406528108871734),(43,8855450580209131323536),(44,14631493746),(45,504460888599330892),(46,16174653495),(48,1085496716839846064),(50,6107160605),(53,104584702257691367991140371),(55,131952066846832),(57,10670751777),(59,136905372688498),(68,3689785688097303035929),(70,100949475338879189205049358),(71,14362787926),(72,13577348635934797389872),(75,1085496718316494962),(80,86871888756769),(84,2454436512343788666816305165557770),(87,9150620989089882620001),(88,118207768846450),(89,14631395466),(90,52174227224088951577941800193437548550),(92,47756739275831658301095966),(93,123709756260385),(95,8855491060922825105507),(96,71947690556316422744263195372386787346),(97,6510215197),(98,1085482420772519966),(100,64987621918987124745617555),(103,465519862336850895076083253388),(105,132506923270320),(108,824246703276368019),(109,129208120197234),(111,127006882013353),(117,67796266542517852163756919799117135878),(121,1008908581581832225),(122,55012028466727877189181494),(125,120410952949907),(128,123708548317321),(130,91282533493061179851276302),(131,416),(132,1035951070201561121),(133,47189622311702688609602414458645487642),(134,391843406298734606),(136,1008908581716049953),(137,8633895941007986835498),(141,4169432573505733533710),(145,7583793184),(153,14942272559708702466054),(155,222846737750257574251306500102),(160,391843406298734618),(164,110025605532102609328627788),(166,279804675603051006811550515228),(167,14698602529),(168,8634085135073625374734),(169,1080982120619196528),(170,517946396431884314),(171,517972787932479526),(173,118210990366855),(174,16644489368),(175,16711819465),(176,12214255649),(177,8265109703064537874528),(179,1288079525166702614),(182,282282671486287045049480118303),(183,98967926169768),(185,1288047087694594070),(186,1288047087694594062),(187,1288047087694561294),(188,371),(189,86440373038946707107471389),(190,1121528264047263912),(191,2039922),(194,12618090917005437362198),(195,3579064714897765163030),(197,981886983817388059),(198,15100747921),(200,1117015863494377505),(202,6509813777),(205,123705662513185),(206,2170465433432160301288859185176594),(207,15052993577442018517068),(209,136904701649010),(211,4125801216374089959042716460785138797541392418),(212,72543444887774695153459226),(215,32342455257716895141478406),(217,123155503128600),(219,132506251927705),(222,80273610948643),(225,1396146124410241031),(227,126458468688072),(228,1085496712611577990),(229,98416089710726),(230,124804368777350),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(237,8264852994036614610977),(239,47834259308566),(240,14942407690241203429452),(241,194621209362531),(244,1787947744971800582),(245,13208413748962376736809),(249,1823976541990764550),(250,10847144912192706764806),(251,8892371075658583056529),(253,100066833784966),(254,7932820613957418115208),(255,1639371844329496620),(256,9150666047630171045977),(257,1117024664419745824),(258,123705662570529),(262,413),(265,213857293451279),(268,1085494517279621265),(273,30225359365397191783038982),(276,14905446625006609326090),(279,9150296712870456139806),(280,102266125508746),(281,747790745615525802462866235440),(285,1085494518957547689),(286,1017933926738837618),(287,9150593984536695742522),(288,503677388429974213412066381604505008832546),(291,128452353101016640017219596),(294,1085497268071800977),(295,1058470170803470504),(297,72543223819644666194804872),(298,1121528813870252205),(299,14698135585),(300,9187564045973415370897),(305,6125540270295956658547411164413986),(314,1841990940500246534),(321,1080961227147001990),(322,1121528809977520273),(323,16712007797),(325,8671014676762847412338),(328,1747451636638908488),(332,1085496717980704954),(333,11289668611578869784594),(334,282280554095039643588122443794),(335,34456525915544701768908806),(336,4026925088),(338,111834161457776018038775858),(339,118211594100883),(340,102816350888050),(341,1837523629186318408),(342,819754100241612915),(343,837768498751094899),(346,981871590654828571),(349,1540279456911474758),(350,62129386946608),(359,136349911810081),(367,1751918947952836614),(373,6510190624),(376,96725207668329622987300878),(380,86446461225662594498912288),(381,13208386729564038815799),(383,1121523315238166681),(389,74961665669069155716038686),(390,481941788937347086),(394,119860996235410),(405,12987052816778589241376),(408,16175079584),(409,132506923376816),(410,710607809274232724892978225178),(411,1288079523354763275),(412,136896915849266),(413,1085497266796888209),(414,968386083695042695),(417,1117015865105301537),(418,824246703007867015),(419,131955691233437),(420,14228750536),(421,1843400),(422,1769933346462318598),(423,1794248),(424,10604445729),(426,2028466291749552949036331521163270),(428,6107578394),(433,153824579533691591401959556272329609912334),(436,1612345848116207671),(437,1080966175754780784),(439,128108541304966),(440,123624987840963526472687634),(442,129754990026866),(445,15089702383366206349318),(446,7464223873909382567507512227364898),(447,68457675951881792599830430009465782304),(448,8892141388778314014750),(450,1085496718383653076),(451,14698479773),(452,544997683829014560),(454,136355549880457),(460,31133529438102815655477258),(461,12175328519691929477130),(462,517972787932512298),(464,1638557),(466,50180385232885341968700090921890496518),(467,14228717645),(468,1013393482733314071),(471,190222692999194),(472,7564079388915934544008),(474,128108541436114),(475,1823976542863245327),(477,129206643695786),(478,7563957791725995540616),(480,123705595469969),(482,14351814606019314769930),(483,1558308699096408138),(484,183623811153990),(485,183623811153934),(486,183623811121166),(487,14351832620417824284678),(490,130869909538289826031460366),(491,2332724721747607972695350010175514),(492,1072086299343593208859802615822),(493,136122750940485778154724214206602305159174),(497,1855545175393804320),(498,30225322453890797161152543),(499,450378656582459409),(500,104580717454763510337069086),(501,1010267275345448851108805279782),(502,8523382168583935721586),(503,1085491219952558233),(506,15100797073),(507,132505379938449),(509,8892037792791872520332),(510,8265127751551800180850),(518,573055446647536724749984978595671617896482),(520,3689619063158836879386),(521,916177787583101432530488442964),(524,118211795902578),(527,1837523630058373145),(528,120410953375858),(531,15975330746489054158865),(532,1121528814205984993),(534,8080637785666051260531),(537,193520556769312),(538,112443752355270242096021554),(540,981884781506158646),(542,1121516168143847539),(545,1085496717980680364),(546,1085492317383893107),(548,1085496718383448252),(551,190221619118106),(552,103371643899066700337438802),(553,1540279456911376406),(554,66526963302425),(558,9187564043223227007144),(561,2028387050589462625693412484128774),(563,265738768441663502),(564,57491565274016088894047071543708762118),(567,560846487607681651636061303832976388538400),(569,237501021814816),(570,490934144315301922),(572,16711778473),(573,190221619183690),(574,118207567519858),(575,4169414573949691625503),(576,409868250168680467),(577,1085454381278830623),(579,2039913),(583,86321931624585),(585,270248416054075421),(588,824242854582894678),(590,1117024661197520928),(592,100058779615263),(593,132506251927697),(594,5866771763054372855950),(595,3579078221848289452046),(596,1504258906900848657),(597,193520556769360),(598,30238918754318),(599,517963990832963606),(600,1085491219214344345),(601,10551947470165694996494),(602,517972787932618807),(603,1085494517749325969),(604,963870386419859479),(606,11437499269896189689875),(607,17594266599438),(608,1771058585456223633422),(610,432),(611,517972787999858726),(615,194620672491619),(616,194621209395299),(617,15705333875),(618,129208120270962),(619,15705358563),(620,15436898419),(621,132506923581658),(622,56631426072614),(627,196828017123363),(628,2150183024433192946639856491315210),(629,20267221009),(630,1040449724912812182),(637,10402136095),(638,2434168957717639150332246824861728),(639,1414163272303001611),(645,131951999451169),(647,212942008510136900825406062598),(648,13282196226605859799080),(651,1080967826968477808),(654,2213875031461878554650),(655,1013396788047192097),(656,1085491215993126942),(657,1085491215857885214),(658,8855486620552029077654),(659,9150670557827942711496),(660,127008291610823),(663,2147737626),(666,58830449360938),(668,3800421136335905357838),(669,71032915243979706371031154),(673,1062978719843696715),(674,71032730740470033236230158),(678,981870487184031777),(679,1035907085977788447),(681,1085496718383489169),(682,616566986015657720641381187614),(687,517946396431958049),(688,1121528264315601077),(690,1062978720179241074),(691,56630687907854),(692,1657386792527921200),(693,8523143421719732420622),(694,1657386792259289136),(695,777460802746692386378156949544),(696,1116978477548183583),(698,8855274924974552252467),(702,8486511180284925706282),(703,950359589014364275),(706,1040449725651321031),(708,16443154546),(709,16711999689),(710,1058472916629209118),(711,136904365981810),(712,8855419042361449373723),(714,842271545871089778),(718,113652751966364216383438932),(719,136351656935452),(720,16712114290),(721,986406529451376754),(722,29319698144468883111936022),(723,981902930495455347),(726,1117025214175510701),(727,136355884990579),(729,124259244089458),(730,1058473471284658290),(731,206716307021912),(733,136905574113449),(736,63779392602162),(739,424),(742,420),(744,7181394002),(745,14362001441),(746,62128917250080),(747,175929444237344),(753,14315123789751604543522),(756,15089887040847405711394),(757,3449143),(758,3481969),(760,3547451),(761,86871888822305),(762,7416298266895443984529),(763,1040451375120064627),(770,3514653),(772,3383583),(773,50031738830877),(776,492747478663925329136632426847865212829730),(778,136355549462640),(779,14647165183078376472610),(780,14794739135668052885538),(781,3187043),(783,1747451634491203618),(786,11031603344631304355874),(787,777501306705948881646967545906),(790,62870046285209169762017416),(791,56628540162062),(793,3547439),(797,517946396431958042),(798,1292563332980850710),(799,3547447),(800,8633787858466026315806),(801,1288079525166710815),(802,3416379),(803,1058470170803519626),(804,75264229273503114548084790),(806,1612345298024710199),(807,1612345298024849463),(808,711649014735487006),(811,3547457),(812,3285347),(814,3318091),(815,1121530463808839890),(817,1035926881885814886),(819,517970588104065111),(822,3481935),(823,3514703),(825,3514715),(828,3449175),(830,3514711),(831,1085497268072161425),(832,428),(833,53332220182560),(835,1058466323049701515),(837,1080944184179867760),(842,7416406357135261376657),(844,1116972981198831736),(845,1117021912754921587),(848,63779392733266),(849,3481959),(854,3416427),(855,2951812335760220307470),(856,136904365719666),(862,175925887369248),(863,1117015862554853409),(864,202317723697249),(865,120410952753266),(866,3416435),(868,6510215200),(872,1117025211356913779),(874,50032745693198),(875,3449191),(877,15436406921),(878,136905036890226),(879,100953939833753197487767566),(880,1035947773277192231),(881,86446239720617418101612558),(882,32989308665882),(884,1117022462577901683),(885,12765628834200420835359),(886,8338874179505261527154),(889,986406529921523826),(892,1085496718316085297),(900,120410952876146),(902,124257364779122),(905,58827899101234),(911,3221569574),(912,3579078225698459222047),(915,56628540211214),(917,2147737622),(918,32989308600346),(926,9150670557277918281843),(933,69521278376613707965841523),(936,544988887132012576),(948,1121525511442636914),(951,819735405792378934),(953,837749804301860922),(955,56826413324833400894414988),(957,1085494517749383337),(959,1008886590141939808),(964,53331280257041),(966,193520556679200),(967,63228026216474),(970,16712007794),(973,183623408467999),(984,166033839439910),(995,157232243326993),(1001,11807033199946923212832),(1003,123155906756641),(1004,1062978718434410635),(1005,1666451723256750181),(1011,67706339863979995392180257),(1018,1058473471284396146),(1025,1585333595798167584),(1033,17044175241230),(1036,85772108505116),(1039,29319698112917294823981070),(1042,36574175471421786637598734),(1044,202317723697169),(1046,4746638510284377502080940688752654),(1047,58827831918618),(1048,1639370194860736556),(1050,196819561537571),(1052,74962256289213459617939489),(1053,1035930179346415677),(1054,1117010917302984855),(1055,118210990121095),(1056,66526963695648),(1057,2941215),(1058,409860003831472142),(1059,8264979067335235330075),(1060,66195551420748845068066905),(1061,123155906691105),(1062,508960086354550806),(1065,1080963972637270070),(1067,3547423),(1068,1360143716006101034),(1069,269902968788123804504984715298),(1071,56628808704011),(1073,13355960682153648021546),(1074,123155906789409),(1075,12618090908207934595091),(1076,1360145915297792014),(1077,129758144315435),(1078,6510280736),(1079,58827899101210),(1081,1053965464550203418),(1082,16375980203),(1083,132506923630800),(1084,118211795402866),(1086,132506923581642),(1088,517973337956999210),(1089,53330273763357),(1090,3514721),(1092,9187577554025263587538),(1093,9150593986729276547159),(1094,16107610289),(1097,8043618145048864440362),(1098,1008910230916694074),(1099,70730646787462470421659686),(1101,8892168412026620747834),(1102,3481903),(1103,16712081609),(1105,896339319089276680710371368990),(1106,886435798775119776134854410298),(1107,1121520016501768337),(1109,9150593984536427307062),(1111,3514655),(1113,136354475720800),(1116,120906233092572646318964786),(1117,517972784979566618),(1118,157232310509590),(1123,4169401058205423108110),(1124,136905372737650),(1125,3416411),(1131,1013424827338194998),(1139,968356389364252686),(1140,1558295504352665631),(1143,9187559539076192723097),(1145,11142914413086481104910),(1146,123160000446497),(1147,8486340030308973068315),(1151,3449203),(1153,6494024117452704669832),(1155,29922832695026112912244742),(1158,1360145915297710094),(1159,136355146809450),(1160,16644243511),(1161,1117021362931564587),(1162,14315218391732058390562),(1164,129207784136843),(1165,129207784038539),(1166,132506923581610),(1168,3481963),(1170,15436800213),(1173,12618036865013211652127),(1176,1058466323049431179),(1177,1053965468711075873),(1181,1540287703248683030),(1182,15101173920),(1192,117276946786431952537042978),(1193,1080990366620844071),(1194,247615514018863101733507317766),(1196,1080950781651591198),(1199,981871590655082529),(1203,129207784661197),(1204,193521630584864),(1205,136351924568119),(1206,1585333595798052896),(1207,136351925583930),(1208,126455716831366),(1209,183631797157902),(1210,123708548259985),(1211,100956448816204169169207310),(1213,716158662482206859),(1215,183623811121183),(1217,13208413754460270772294),(1218,16711999657),(1219,7584096344),(1220,1044962122311319761),(1221,131951999451151),(1222,100066161770511),(1225,102266796187706),(1226,136355548889143),(1228,1612416766616289350),(1229,1062978719844090060),(1230,12322934004627232448586),(1231,1121528814205984976),(1234,10551803340134145040398),(1235,1504264404458881038),(1239,13651712138410866925650),(1244,136350046289950),(1247,33853944681719847509622818),(1251,1085494518957662409),(1253,8707921659766699933834),(1254,118210789040281),(1259,136905372786901),(1261,66526963753040),(1264,157232243359766),(1266,222108463186019),(1267,1085496717980950733),(1268,14429634631),(1269,13318999609771288756258),(1271,8892371093253520957623),(1274,1080966171660525626),(1276,136905372598441),(1277,127008761258150),(1279,127008022642823),(1281,1085496717242679497),(1285,1666466566462398514),(1288,127008022716551),(1289,183632468197446),(1290,10551929453568162258958),(1292,12765664862997775466522),(1293,16712081639),(1294,16712007861),(1295,1085462078800461854),(1296,16712081577),(1297,761196308224721041),(1301,1085496717980688557),(1302,123708481191966),(1306,2040021),(1307,9150638968851158327395),(1310,1008926173902356513),(1312,549957784193497929607120731413282958934050),(1313,1666430276136091730),(1315,100067437764751),(1320,2039989),(1321,981871589849776161),(1322,8043618185727237677083),(1323,1121528809910419486),(1327,837768498281513018),(1330,132504909906065),(1331,1819509228529131554),(1332,819754099772031030),(1334,1630361895557619754),(1335,8670987648019666911370),(1338,11437373171306787553299),(1339,166037463367694),(1340,196819494387753),(1357,1121528814205796553),(1359,123159999938588),(1360,128107534688406),(1361,10604380175),(1364,8634112156672665083962),(1365,8855274911783164182555),(1368,8634112154473641828406),(1369,11142315362309506523184),(1372,1035914781552861214),(1373,810742502202261534),(1375,1040455773099180166),(1380,119861130453138),(1381,129207784399021),(1382,1121528814205984944),(1384,9150566928848098377817),(1387,132506923630768),(1393,134156593750204),(1395,1414189110893436978),(1396,1116979579208007713),(1397,1630362445917470779),(1399,132502963724445),(1400,1062978719843827884),(1401,1116991675178483832),(1402,1080987066475348001),(1404,124806650757288),(1406,235852828254240),(1410,968361341193633816),(1412,136351656837136),(1413,10604478497),(1414,1044962122311057585),(1415,9187564043226314096808),(1416,1008926170479853643),(1419,1053944579600334891),(1420,1747458235386396716),(1421,1008905284121591904),(1424,963870386016215063),(1425,27505239328229385457360910),(1426,1117019163639873575),(1429,1504258906229653535),(1431,123155906297871),(1435,136349105971216),(1436,216193674982449174),(1440,72543223797119520225738892),(1441,1035914785915191329),(1447,91284894117785883143143462),(1449,62129655521312),(1460,1085496718316142761),(1466,123155973406774),(1468,1080983763846643793),(1472,891425031574052344718489354278),(1473,132506251952273),(1474,132506251944081),(1477,131953677172766),(1480,503637843795665278203456558679590902759458),(1481,61479228978963046655695382347459690530),(1482,4126065276321770656246495541122595498989338658),(1483,950361788171845811),(1484,132506923434160),(1487,15101198369),(1488,136351656951838),(1492,111829881547431942942285874),(1494,905307647808536721),(1496,6678442016945168629896),(1498,11142657677112134262798),(1500,815239504021627030),(1501,12987588791864161386528),(1504,1598832846787977250),(1506,1116992775227015336),(1508,959354692097482902),(1511,1080962878159519856),(1512,111829881506892948957519927),(1513,102265185058831),(1514,1080950778497736734),(1520,1080990361923018823),(1521,119858982232154),(1531,5792966772361025167496),(1534,1035914782559707169),(1539,203417369329699),(1540,136354139668508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2192045c48f03f9 0x4402183830742 0x4861c183a0813b 0x115a09cc43b08ad) (w 0x4e40a7809d062a 0x3c422d4139813a 0x10c3eb809d0272 0x441a840438022)) (q (w 0x10e0218b9e813b 0x166409cc5e90555 0xa540f585830b36 0xd4c1ab89cd02c2) (w 0x13342a4854b1306 0x173436b8507106a 0x22c0ed414b89c6 0x60c29e899b073e))) (q (q (w 0x22e4258865006e 0x13341cb814b0a61 0x151c19780908297 0x13640a589330116) (w 0x83435d8191147a 0x42408386c50d5a 0x4404e80430222 0x10c0088af5029e)) (q (w 0x1640088043004a 0xdbc2df408b829e 0xdc02c89250b4e 0xe82045c08b029e) (w 0x22c0a780590bee 0x46008804310ca 0xec37980550c59 0x168c153838703b6)))) (q (q (q (w 0xdc0c181470842 0x4442588650fae 0xc3c0b4403b80b2 0xab418040438196) (w 0x8ac045c31f00ab 0xc4c3bb81db0286 0xdc0c181dd00ce 0x212c43287d70022)) (q (w 0x10c04540678076 0x288a045c1830022 0xc5c045409181fa 0x21940a1800b0076) (w 0x17da045c0110fae 0x1c7c0f78109092a 0x1f5c0c1809102c2 0xee01d884b10ca))) (q (q (w 0x33401d83b90691 0x240c04a826b022e 0xe4045821b00a6 0x60c0a18043001a) (w 0x212c43287d70022 0xe4087403b80ce 0x3c40638043001e 0x60c01d81db027e)) (q (w 0x21943eb8011006e 0x32201dc0671096 0xe41a4800f0546 0x4fc07880c70bea) (w 0x18c03481db03fa 0x219442580670076 0x4401b81830fae 0xd4424f851e801f))))) (q (q (q (q (w 0x2e82007c00f006f 0x3a01dcb090326 0xf32007c0110642 0xf742ea84fd06ee) (w 0x1a0433782db04e6 0x10e16c8b048023 0x16fc587836f08b5 0x9cc029c68b178a)) (q (w 0x74c0e881d5039a 0x1ac421e845880cf 0x1dbc09e82db0d32 0x14a045c1cb039a) (w 0x1dbc00787270022 0x7440ea81bd039a 0x604036806703a6 0x1dbc0d580430116))) (q (q (w 0xc843bf83230ee6 0xe8c28285528023 0x8c4265854109e6 0x7bc02e84430aa2) (w 0x11e410a83bc8087 0x80c2df8525042e 0x27a427a4053801e 0x1b5c0f7850500cf)) (q (w 0x7bc033408b8b9a 0x243a033c5cd0dae 0x88c1938ab30b7e 0x10c045806709c2) (w 0x13bc08c801300a6 0x1b5c262863305ae 0x4f419083230b9a 0x21c0d581030302)))) (q (q (q (w 0xcf42a040438022 0x2242a88a650e2a 0x86c10e8b1704d6 0x48c39682a10f52) (w 0x14e00787a10eda 0xc1c04480f50e29 0x1e7c3b687a100a6 0xc84191800f0086)) (q (w 0x6ac08181810232 0x162021c011010e 0x4f4508881b1176 0x21c0d581810232) (w 0x29bc32340538206 0x16431d84d90436 0x4f4021805313fe 0x21c0d581810232))) (q (q (w 0x14e19080110206 0xc8c0298a110f49 0x80a021c0110086 0x1a404a83f102fe) (w 0x6ac00784190692 0xd9c0118323010e 0x1bb426584dc80a7 0x7bc22d835300a6)) (q (w 0x1e5c0818a110f76 0xec41d140538646 0xd4c01188970c8e 0x7bc029845b09b2) (w 0x10c3cb8a110f76 0x21c0818181027a 0xc8419181ab0022 0x2a841df83488023)))))) (q (q (q (q (q (w 0x8e1fb833b0af6 0x9ac011827300dd 0x18cc0598647020a 0x116426c841b098a) (w 0x1b407d832308fa 0xe82021c0ff094a 0x99c0f2805389da 0x1bc262863304e6)) (q (w 0x19e07f84a500da 0x19c0118a4700a5 0x3fc25283230836 0x8e19080110086) (w 0x1162021c2bf02d1 0x4600880ff0046 0x16fa011c0410b7d 0x8c04980950ae6))) (q (q (w 0x25ec191883c8047 0x140d580230022 0x25ec07b8063010a 0x94406740238022) (w 0x10604c8b41111a 0x2c1a384950629 0x14c090845680a7 0x2c09d80850082)) (q (w 0x18c0d5897b01ee 0x20b2005c0110046 0xf542624011965e 0xb1c17a402384e6) (w 0x84c2f18951043a 0xb5c16a832907b2 0x4c4020c633065e 0x14e26281070c8a)))) (q (q (q (w 0x131408386450081 0xc8c3d383210f7a 0x1e1c40584bb1266 0x29d4194841080cf) (w 0x131431f805300ce 0xc8c3d3880b0f0e 0x174c49983210f7a 0x12543f884bb001e)) (q (w 0x55a029c1a10e8e 0x14d200dc0190036 0xd3a026c04b009a 0x132c4cc40678a32) (w 0x1be183826280d3 0x136a042c3070d79 0x102c3d9408789aa 0x211c3f44089852a))) (q (q (w 0x21b44b482008117 0x24e11f886c8123 0x8fc44587210ed5 0x1a9a04ac03508ca) (w 0x10dc4aa409985be 0x2ce0738184813b 0x3260e081bf04d1 0x2b8a065c46510d9)) (q (w 0x12aa067c5890632 0x1a7a078c82b07ba 0x1caa07ac4d104ea 0x16dc40b40fb81ce) (w 0x1b241e1844e81fb 0x16bc0ec828081ff 0x1b440698ae3049a 0x1be457941038aa2))))) (q (q (q (q (w 0xc0c18c831b0d7a 0x4bc4b741058206 0x22bc07f8174821f 0x7c36a40ff8d02) (w 0x224c1cb82b1035e 0x151c2ae87bd14be 0x1edc2bc8b990ef6 0x4c623682aa8243)) (q (w 0x9ac13783d10241 0x1edc3e183d51082 0x22f4259808b0252 0x32434088af0a5e) (w 0x4ee26286330106 0x174c088840b11d1 0x41c465813b001e 0xb6c0fa413d82d6))) (q (q (w 0x9bc00e834d0c46 0xe6c00f879a803b 0xbcc520865d03e6 0x74486813f84d2) (w 0x4ac093826f04da 0xbac29788bd05e2 0x1fa451e87b30fee 0x20c064813d0fd6)) (q (w 0x22bc33786570c66 0x41c34084c50d8a 0xe8209ec4ef02d6 0x5ac01241438432) (w 0x15ba09dc13b0297 0x20c11283d504de 0x13143228be3058a 0x1de404387f1020e)))) (q (q (q (w 0x28f43fb87b30fd6 0x4ee09e813b02d6 0x1bdc13583f90241 0xf9c1ea826f0252) (w 0x1edc041852f0e56 0x48609d84c50ee2 0x14ba09ec18d0751 0x486090814f825e)) (q (w 0x4840c18b830905 0x1bea090c13b02d6 0x6dc38e41658946 0x5a60b5895f031e) (w 0x20c1f381650dc5 0x1a0445787eb0ef2 0x48609d812102d2 0x4ee0b581691479))) (q (q (w 0x1efc0b2c3dd0711 0x1fa20b4c7c30f6a 0x53c3fb87f302ca 0x178a090c12102d2) (w 0xf743644181878a 0x1cac0b880228333 0x1dc43df81a18a5e 0x127c0c541ab8f6e)) (q (w 0x4840e5c52f037b 0x2cbc5da89e08243 0xca419786e50512 0x215c319819702d6) (w 0x5540b041cd898a 0x5ac088808b039a 0x1c5a0e6c121032e 0x174a0e8c6f7031a))))))) (q (q (q (q (q (q (w 0x74e097800f0f1e 0x756262885713c1 0x63c0e681d303a1 0x1c720c9c1210326) (w 0x257c0e9ca530782 0x63c0b5819303b3 0x15b20c9c1cd0242 0x15920e6c3dd06fe)) (q (w 0x98c1be821b0a8e 0x194c2eb8307060a 0x183c30485ed113a 0x7ae13982c509de) (w 0x7d627084e30ad1 0x36a0e9c1d31479 0x22c43941938326 0x8060b5803683fb))) (q (q (w 0x4840c9819703fa 0x63c0b58b0b03a6 0x65437b41218242 0x7409f41938f6a) (w 0x1a04337812b024e 0x131431980c9097e 0xbac297826d04de 0x9c437e870b0dfe)) (q (w 0x1b140c98aa308ce 0x11dc277816b020e 0xd3a00ec1210a56 0x48400e85510cfe) (w 0x4fe13584a0803b 0x7320c9c01d02d1 0xc1c10681958d76 0x74e415879309de)))) (q (q (q (w 0x7f62eb8afd0ca9 0x20ac139882b03a6 0x5ac24a8aaa83a7 0x59400e81210a5e) (w 0x5960c9801d03a6 0x20043fc877d0341 0x7600e81650327 0x25e00e80970241)) (q (w 0xf541c88671134d 0x2f4c0b2c2730a8a 0xf743b887b702d6 0x13543da80970f7e) (w 0xf3c48a41d3803a 0x1b4c31980fd0192 0x1314072826f04da 0x61c2978467041a))) (q (q (w 0x59207ec4650106 0x205c3c9882b07ba 0x16cc1f641658106 0x3f607e8034830f) (w 0x48426a8967030e 0x74c00e84d502ca 0x1fc1ed401d812e 0x12fc13b827900f2)) (q (w 0x2140ca416587ca 0x25c0c940858ca6 0x7943d8401d803a 0x61e2448120812f) (w 0x634377401d803a 0x5ac47a812083a7 0x5ac05d4215803a 0x76090801d042a))))) (q (q (q (q (w 0x21b41a789c7047d 0x119a10ac4d30f6a 0x15ec13582178106 0xd3c4e385151312) (w 0x74090821509a6 0x2aac4b4873e842b 0x1a340b5852f023e 0x125410a8169041a)) (q (w 0x4840b588f50242 0x88e1398150842b 0x8ae21089ef069d 0x14bc118c11f1811) (w 0x4840b581910f86 0x47c184851c847f 0x48411580928497 0xf2126c7b5042a))) (q (q (w 0x9460b5842117a6 0x1a5c041827307a9 0xf7412880350656 0x1dc43da824d0f7e) (w 0x8fc09082150f6e 0x8541158120849b 0x8ae11f824d01fa 0x946297811f153d)) (q (w 0x8ae12681210456 0x1d2455583351349 0xf41ee878b101e 0x108424a816b0106) (w 0x8fc10a812101fa 0x8ac0c9822b049a 0xac45778b1a81fb 0x9bc13687130002)))) (q (q (q (w 0x544486826b065a 0xb1427781f7165e 0x626286330ff2 0x44008b2f0445) (w 0x21944258933032e 0x5ac07e87d70222 0xd3a000c215003a 0x1bcc01040fd8432)) (q (w 0xb6c028402186ca 0x866065803482a3 0x85411f800102a2 0x92c54f42158242) (w 0x48410a87b50f3e 0x65c45941218002 0x1e2a000c0010242 0x2090c1bf0f62))) (q (q (w 0x6844154001830e 0x187a0c3c8170f26 0x5d417880c9079e 0x1fa45888a18842b) (w 0x4c16f86b28447 0xcdc02781490902 0x1e5c554878d072e 0x1dc43e187b50f7a)) (q (w 0x22bc106868d0f66 0x190c3f8422b8d02 0x1d2a11fc681115e 0x71a057c0af017a) (w 0x2be22c80af02b6 0x100405786eb0fd1 0x344340867308b2 0x1a04457823f117a)))))) (q (q (q (q (q (w 0x21b2057c4d909b6 0x88a04ac16b012a 0x19cc11f80950116 0x136426d80350d02) (w 0x25600080af0002 0x1e743cf8a5501fd 0x19cc356822b012a 0x136426d8681020e)) (q (w 0x124a04ac5630002 0x136439e40af8612 0x115428740bd8002 0x1cac297804d0146) (w 0x13c0498013088e 0x1ed43de87971552 0x2a2049c7710f86 0x1d04136890d064e))) (q (q (w 0x4ac23387470e9a 0x14bc04188f7023e 0x1314319800102d6 0x125400080bd0126) (w 0x4bc07f4093812a 0xc3204ac6810ce6 0x2543f787f10106 0x1a04457896b05f2)) (q (w 0x167a04ac00102d6 0x25ac24a824b058a 0x24e04980bd012a 0xb14101409582d2) (w 0x49c170850e8153 0x262c29782150256 0xb1402780130e56 0x22bc106865302d6)))) (q (q (q (w 0x1e2c26286330d02 0x2441018447101e 0x25a4000820d0d1a 0x8343468093030e) (w 0x24c0c94091812a 0xe640ce40918122 0x1c4c0958127051e 0x1e4c40b891310de)) (q (w 0x127c3a64093904e 0x247410d80af012b 0x7fc29a40ff89b2 0x1b3c21a82ef0a66) (w 0xc1418385e90d6e 0x14ca093c5cd11fe 0x24c0adc2210486 0x205c53c81270542))) (q (q (w 0x209c26685630f26 0x3fc2e686d71042 0x24408386ad0f86 0xc2404a40938002) (w 0x24c41581230f86 0x6dc39240938122 0x122437140958e8a 0x22bc24f816b17a6)) (q (w 0x85a07fc0910d02 0x8943084169864e 0x1d143988741099a 0x5a407f41878e8e) (w 0x2be0bd80ae82d3 0x22bc2b1826d030e 0xb9c17182a10d02 0x1ab407f8169093e))))) (q (q (q (q (w 0x24c0488001020e 0x127c40c40bd817a 0xba4139872882d3 0x1d2413d81d282f7) (w 0x1a0445780ae830f 0x2bc24f8186815f 0x1bba057c2a102f6 0x1cc43a0818d07ce)) (q (w 0x2bc184849f02d2 0x2f4049809101fe 0x34c1d189ca8123 0xf9c37b889b14ca) (w 0x33c3cb804f000a 0x1dc43db855105b6 0x24c4b485908127 0x83434687c30316))) (q (q (w 0x2be24f87b48127 0x3aa049c18b0126 0x9d445e8b2b0bfa 0xb140278013069a) (w 0x43c340866f115e 0x1f0c3b887b7072e 0x1ecc094812d0f76 0x24404987bd0002)) (q (w 0x24e0c580af0002 0xa4443c883f074d 0x11c456880350932 0xf3c436846508da) (w 0x1de402780050026 0x1fdc16d8a550fd6 0x127c0454005825e 0x40c58093000a)))) (q (q (q (w 0x212421940058122 0x4e106868d009e 0x43e180911326 0x24c24487b48127) (w 0x2be40180348127 0x834346801302a2 0x2f62448a9e8027 0x2f204ac0950ff9)) (q (w 0x47c04880010026 0x1600280930462 0xf7446381710b49 0x9dc1ed401388ca) (w 0x2461f2807904f2 0x1c1a002c0050a5d 0x24e3d48801027a 0x1a626d806910ed))) (q (q (w 0x33e2a88a030a4d 0x50401a40eb87fa 0x3ae21080ea81ff 0x1ac0c280e508d1) (w 0x19cc33e88af0cce 0x4084806b8d02 0x1fe43be816b0322 0x1400785d3032e)) (q (w 0x43e002816b147a 0x47e41081850fed 0x3c2e9878f0fed 0x1d141e08b42827b) (w 0x43c0a0c1890a9e 0x546000800502d6 0x139c0a8806b03b1 0x1f6c36b818f0ba6)))))))) (q (q (q (q (q (q (q (w 0x4f400785cd11fe 0x140b5810f037a 0xe5c2b3406b8002 0xe4c0f0859c821f) (w 0x1b4c1ac844f0806 0x1a743408673041a 0x3c2e986590d96 0x141c4c183af09a2)) (q (w 0x174c1ad814b1002 0x1fe40b58a3d001e 0x1b5c3408673032e 0x4084806b0b9a) (w 0x65c045816b0322 0x1ae0028201000a 0x140cb81890179 0x57c224400580d6))) (q (q (w 0x2b5c13582a10606 0x286c002406b90ee 0x12dc50e845c817b 0xfda09ec51304aa) (w 0xa209ec13d13ae 0x16a41a4402993f2 0x18cc06483d48297 0x1e2c40783d682a3)) (q (w 0x5a61ee8b790b22 0x59442280170121 0x190c3f440918f3e 0x1a0445781690f6a) (w 0x2444004165817a 0x1ed43be87f90fd2 0x1c5c1b1814c8123 0x20c3db87710f7e)))) (q (q (q (w 0xd4c51a85a6829b 0x190c307866d079a 0x111c27784a7029a 0x1fca0a6c08305fe) (w 0x5343bc87eb08fe 0xe444358b22829b 0x4435782730ab2 0x1fa404588011636)) (q (w 0x29440a68b2f0f6a 0x25fa008c16b130a 0x22f433786830896 0x64c01a8681115e) (w 0x1b2404840118022 0x2f400281650022 0x16439080348023 0x5365bc89f50123))) (q (q (w 0x190c0b681eb0ffd 0x1df43fc87e91002 0x59616284ef0f6a 0x2f4c139815108e5) (w 0x5a60b587b70f7e 0x212048c0910fe5 0x9cc0a78779041a 0x5940a681690122)) (q (w 0x6a2048c4ef0b62 0x27d409783dd00b2 0x3fa097c85316f2 0x3fe045879f00b2) (w 0x24407f812f0d91 0x4600280bd0022 0xb7c048c35f0f35 0x1e3419b81490d66))))) (q (q (q (q (w 0x1a34457866f0d5a 0x1a041cb81070902 0x1eec55487bd041a 0x158c26d814f0ee2) (w 0x1a43de40bd89b2 0x17341e883970dae 0x2f4c1ad86c90ace 0xd4390816b0f76)) (q (w 0x1a600880bd00b2 0x2bac14782eb137d 0x56c26285f115ce 0x133453c81270542) (w 0x158c2d884db0fe2 0x13643f587790f66 0x1ab43f785cd0dae 0x1a40088005020e))) (q (q (w 0x6aa008c00502fe 0x1fca034c011029e 0x1a43bc87eb0342 0x22c29740118022) (w 0x5ac19240118022 0x19c2df800480d3 0x34a045c0050022 0xa6448e84430492)) (q (w 0x3fe44f834e817b 0x67c436412f800a 0x4be0978010829b 0x118a0a7c1a11039) (w 0x9b4407872901aa 0x324233827304de 0x23bc041852f0e56 0x6ac00284c50c66)))) (q (q (q (w 0x12fa06ac08b025e 0x236340866f011a 0x3941bd880f0299 0xbac25f8175011a) (w 0x532046c681115e 0x9d40cc880f05d6 0x219c046807f00f2 0x1e6340867d06b6)) (q (w 0x139c03c8807029d 0x35401a85cd0dae 0x1e6045812f0356 0x1fe21085a10cbd) (w 0x1e603c817f0009 0x1e400882510f69 0xd6c24384f08023 0x173436b87a51562))) (q (q (w 0x46008806880f3 0x83435d846f0541 0x8343468bba80d3 0x1f418383da8117) (w 0x22ec01181230256 0x121c279408d85ae 0x1b5c0df81c50f06 0x105c2c240d58b9a)) (q (w 0xa2a072c45908b6 0x1e9a095c5150476 0x165c2e0412f81b6 0x14e02987fe829b) (w 0x3d2095c4d50255 0x39c0ea40f5838a 0x53e0b0800f0ba6 0x6ba0adc2b3053d)))))) (q (q (q (q (q (w 0xa5c146804906c2 0xb3444b81658a12 0x1dc43db81ef114a 0x17ac3de87970f76) (w 0xb320b4c5cd0dae 0x1140f7807d02b6 0x8dc0f9822880fb 0x5c431787270096)) (q (w 0x5da0adc0dd01c6 0x215c31f817300fa 0x2f4409989e480fb 0x22ac1e8802882d7) (w 0xa63cf886d0d92 0x1d9a0b6c423054d 0x2e5c2c7417192d2 0x151c2a141738d62))) (q (q (w 0x5ee00785d282ef 0x16f20c3c40b0671 0x13520c5c5190296 0xdc20c9c4cb17a2) (w 0x47c1c9819f01c2 0xd6c24a87f701e2 0x2a40bd82cf133a 0x1a04346866f0cfa)) (q (w 0x20ac410820d07ba 0xb6c4028793102e 0x261a078c4d90e7a 0x3d4327411f88ca) (w 0x173431f86d714ea 0x14e4040807b098a 0xf7413980a902f6 0x20144158821164a)))) (q (q (q (w 0x14ac16282db0f86 0xfdc06740f581e2 0x16424680eb0842 0x1b5c327808f019f) (w 0x3ae41082c50b9a 0x2f426580f105b6 0x29d402040f181ea 0x3d624f872e8083)) (q (w 0xb145d041998612 0x80c24f82ce833b 0x67e16d80f1058a 0x13cc24b85050709) (w 0x1b5c41080bd0996 0xb6c1628b250b9a 0xed2078c0f1033e 0x67e2df85bd1416))) (q (q (w 0x1a3400881710eb9 0x288c55d4171841a 0xe920decbb90353 0xb3453a81c101d2) (w 0xbbc0dfc1ef10b2 0x216402384e8838b 0x71e3b887bb0e4e 0xc1c0df87831721)) (q (w 0xb5c15c81c7052a 0x18fc31982730246 0x6fe2e688ff098a 0x74e27284df0b05) (w 0x20c435a80d50c2d 0x15a42718245075a 0x1aec2df8505057a 0xb5c15c8273041a))))) (q (q (q (q (w 0x3a416f40d58246 0x67c0478a7503ab 0x15d4166895110be 0x203c40e87bf12a6) (w 0x18cc16280d50f16 0x173447f84c50c7e 0x3c4295817f01ab 0x45c063828283b3)) (q (w 0x1b040bb899c83c3 0x7542f141778f6a 0x29d410e81d3059a 0xb5c16a8177052a) (w 0x216402381c10436 0x9cc26c81ef0e4e 0xa541948b94808f 0x11c3dd8783100e))) (q (q (w 0x5ec07885b10a56 0x1064a98040808f 0x11c3c5880f0f7e 0x18cc10686bb058a) (w 0x19bc26285f10c7e 0x5ec2e688ff0d02 0x5fc078404783b2 0xda023c04702ef)) (q (w 0x20a40eac6f707ea 0xf241c8853d0a8e 0x5ec3dd87bf06b6 0x7660c184c907a2) (w 0x1d5416c83e703a1 0x23a0e8c7710f6e 0x67e16281bf033e 0x23fc0e985b10a56)))) (q (q (q (w 0x24a0dfc0f10b9a 0x254c3b382cd07ce 0xa540e981bf0f16 0x11c25d82c503a2) (w 0x173447f84c50c7e 0xb5c16a81c68127 0x1edc3df82730246 0x67a0dfc4c50c66)) (q (w 0x173447f81d30b62 0x454080834a833f 0xb6406887290362 0xa540cf8953059a) (w 0x14ac1628093037e 0x3c4262863f008e 0x1aec0ec80468127 0x1364340866f041a))) (q (q (w 0x5c16f40478126 0x7bc3938a75059a 0x70410e8b910bc6 0xb5c16a84ff05ea) (w 0x74c0bd82730652 0x1e2c0204017852a 0x11c14a81d3002e 0x14ac162809302f6)) (q (w 0x13142f8863f0b62 0x5fc07885cd11fe 0x1414143404181e2 0xd4c20084f50b82) (w 0xb34068845b08b2 0x173436b84c50c7e 0x34407080c0808f 0x1c24047409382f6))))))) (q (q (q (q (q (q (w 0x712060c0d101ce 0xa8442c82b905ae 0x3c6262863f0c66 0xd3c1c88a131535) (w 0xc92080c55110fa 0x117c02d419f858a 0x10426c80bc80b7 0x40426d404182ee)) (q (w 0x5de18c8aba8203 0xb5c16a83070819 0x20ac0dfc1230b9a 0x14ac16d8793102e) (w 0x25ac14a804109de 0x7cc2078586838b 0xb3430d81ed099e 0x87404981cf0bc6))) (q (q (w 0x1b9417a84ff0232 0xb5431f85f111fe 0x13142e6832905ae 0x1f0c3c98817052a) (w 0x6740e2817b05b6 0x10400e84ef0a56 0xb541368b908127 0x4143a6888305ae)) (q (w 0x83432984ef0a56 0xa542e688ff03a6 0x25ac16d88050f26 0x1f4a0cec0930082) (w 0x4143a6830907ea 0x83432982db0ed6 0x74162819d12d6 0x70a082c0930082)))) (q (q (q (w 0xb74520419d81d2 0x17fc09a8159059e 0x8740ce81e903e6 0x1b9417a84ff0382) (w 0x103c2cb8ae30606 0x74c2c381930b06 0x173431f85f111fe 0x5ec277852b098a)) (q (w 0x25bc05e84cb052a 0x10400e8093020a 0x216c1be4093858a 0x127435d83e3060e) (w 0x9cc40b8793041a 0x201416b82d51056 0x13bc29582db0f86 0x10404984d5017a))) (q (q (w 0x122406d4105858a 0x24c020810501b7 0x1fd4107802e820b 0x10aa09ac4d5071a) (w 0x3b4066853b092a 0x6940d98115022e 0x163416d8805059e 0x4140078183003a)) (q (w 0x24c26a80bd026a 0x10406d82c50082 0x13e42d3401d8126 0x24e2de85bf0b52) (w 0xd242d4843b1111 0x62c2df40cd8bee 0x2614033802e81b7 0x10406d801c80cf))))) (q (q (q (q (w 0x15a2082c49101db 0x61c3f9411584e6 0xb140178505022a 0x3b208bc20d0d76) (w 0x21d2076caf10aae 0x14fc1d985190296 0x75c2ac824f005e 0xb14076813583ba)) (q (w 0x102076c01d0082 0x1a82049c01d0126 0x52e3d9840b050e 0x52c14a82870b05) (w 0x23fc5288af90a36 0x24c04784cb0b9a 0x414076801d0082 0x1de45c9414b858a))) (q (q (w 0x13bc29582950326 0x1efc13981cc82b3 0x23fc3ed81590ee2 0x13bc10685cd0d76) (w 0x23c00e85b10082 0x24c0a58235058a 0x6fa049c10501da 0x1df43fc8801052a)) (q (w 0x13bc29580930f6a 0x286c00e80410b62 0x45a049c041003a 0xbc28281150aea) (w 0x5ec5788547130a 0x104162820d0d76 0xb140338135003a 0x19e0498041003a)))) (q (q (q (w 0x160c14a849501e5 0xd3c28c85b90b2e 0x19c2e688ff0996 0x3b600e80410126) (w 0x10407981930a99 0x224350410582f6 0x2262e688ff0b06 0x16ec57c85590061)) (q (w 0x41452880890b2e 0x132c2e688ff01da 0x5ec020801d00ce 0x5e40c940318126) (w 0x1ed403380ed0fd2 0x24c0bd80410062 0xc6020801d1436 0x3600683a3049d))) (q (q (w 0x16e4033c5190695 0x126c4c2800d0b56 0x19c017400d8912 0xc2006c00d03ae) (w 0x165c04440678912 0x23c1a585190b72 0xc400684cb019a 0x19c1628041003a)) (q (w 0x1a2006c0310936 0x1dc43df89f504e6 0xb5c16a81a68063 0x5fc00e40418246) (w 0x2fc40e400d801a 0x17c416d8626803b 0x19e14a800d098a 0x6bc30c82971171)))))) (q (q (q (q (q (w 0x1ec411c801b0113 0x14242eb82d511e6 0x1ef43df81ef0a0e 0x1edc3dd8aa9114a) (w 0x83432982c50ee2 0x23fc36b84c50c66 0x209a049c00d0b9a 0x2fe00682db01aa)) (q (w 0xa5438983271565 0x4cc24a86e0819b 0xb5c3d881cf03da 0xc1c066881d1076) (w 0x22ec3898121060a 0xa540e980bf044a 0x131431982c50126 0x1a82049c5cd11fe))) (q (q (w 0x11340d78587056e 0x142407480e10f62 0x1efc0b481ef0c9a 0x1eec55488a50f7a) (w 0x131431982c50f6e 0x342e688ff0dae 0x208c16d8016817f 0x23fc26285f10c7e)) (q (w 0x5ec05f800d0b9a 0x8942af40178126 0x5ec05f801701ab 0xe5c1e340178126) (w 0x2fe20585d08127 0x5c2000c0011741 0x70409040e183a2 0x2e4404680f481db)))) (q (q (q (w 0x48c16a8309060e 0xa540e985b105ae 0xdaa046c5cd11fe 0x13bc070808d093e) (w 0x5c416280170002 0x6262863301da 0xc2046c1ab0ea9 0x6c449e403189de)) (q (w 0x25bc06d80310f6a 0xb1416d82d90e2e 0x22ca018c001002e 0x13bc13982db039a) (w 0x18cc076820d0d76 0xb1424e8307098a 0x10441140db932a 0x173447f829503a6))) (q (q (w 0x106262863301da 0xb7c055814d0b91 0xdf40f680450a8e 0xb5c3d888690bc6) (w 0x74c10686bb04e6 0x18cc07685cd11fe 0xc0c45d8225098a 0xa543898307060a)) (q (w 0x125404987f2808b 0x13ac383800b011e 0x1c4c18480450e92 0x36c2d88041044a) (w 0x131431984ef058a 0x24e14a86810ce6 0x1d22022c2db0089 0x1161848045093e))))) (q (q (q (q (w 0x2ae162849d121e 0x16c402080450e25 0x5c27780930156 0xc414a8001001a) (w 0xc605f87b28003 0x1ef40bd80f3092a 0x12240184041801a 0x40bd87bd0082)) (q (w 0x3540294031801a 0x5ac0aa4041801a 0x5ec2e688ff0fe2 0x674020848901aa) (w 0x34262863f052a 0x13bc076803102f6 0x42628633002e 0x5cc15f85608003))) (q (q (w 0x400682c50d62 0x5c0d184d6802f 0x1b742a38b528063 0x44b581fd0606) (w 0x1f0a020c7b50f7e 0x3400082db0062 0x5c4b540418082 0x1e5200bc00d09ae)) (q (w 0x5c4b583a10a32 0x5e020800101e6 0x1d41f0852d0795 0x754022c4eb1052) (w 0x83435d87bf0f7a 0x1a0433784c50c66 0x5e0068041002e 0x9cc2be811f0465)))) (q (q (q (w 0x5ec2628633058a 0x2a40298017044a 0x2012020c995001a 0x3b413982db010a) (w 0x5c10684c50c66 0xb1430a804109de 0x125453687f6810b 0xc1c2f4869f03c6)) (q (w 0x24e3c98817060a 0x79c04982c715cd 0x89416d82cf0f62 0x41c31985f10d5a) (w 0x1042778017098a 0x3404280530002 0x5fa020c2c50c2a 0x84a020c0410002))) (q (q (w 0x2cda042c9510526 0x1314319818d09d6 0xb14487822502ba 0x5e0068041002e) (w 0x5c02080010061 0x57c02b4001801a 0xc60c18330802f 0x2d2020c2131219)) (q (w 0x217c040861f060a 0x2c0478a750426 0xb145928793102e 0x1c2c137826d1042) (w 0x214389405784e2 0x243402b874d0612 0x67c1628233164a 0x1e4c41388170f86))))))))) (q (q (q (q (q (q (q (q (w 0x17c431f86331226 0x21600682db098a 0x18cc00584eb0e15 0x4cc3fb40a9898a) (w 0x67416b8495039e 0xc1c18280a9011e 0xb1403382951176 0x209c40b87c3033e)) (q (w 0x131431f89130f26 0x102033c00d05b6 0x1c4c30f8293058e 0xb5426286330542) (w 0x1f0c03382d70126 0x244c3c98827102e 0x3416d81070d5a 0x1fda020c08509de))) (q (q (w 0x182c13587d301fa 0x1043a688830612 0x244c1068653010a 0xb1416d87c3100a) (w 0x2432020c001001a 0xb141198b2500ae 0x13142f8863f0c66 0x15e00689130f86)) (q (w 0xfec2a3805f048d 0x24c18c8375016a 0x1b400c807b03ce 0x9fc434871f15e6) (w 0x13bc06a814304d6 0xb3c0d281b300ae 0x205c40289130d7e 0x17c435682db0f86)))) (q (q (q (w 0x131408385c70c66 0x174006804100a6 0x2442020c19f0002 0x6344884057836e) (w 0x15c3a683090fa6 0xb6c3e1820d0ca6 0xc400082c50082 0x1442018c0010082)) (q (w 0x9b442c404193d6 0x2aa41204057843e 0x1dc42d880010ac6 0x173447f86d70f6e) (w 0xc4262863300ae 0x5fc00687bd0f76 0x2614587405f8062 0x1ee03f805880cf))) (q (q (w 0x144c03384d30f29 0x34162805f00ff 0x1fba02fc0310002 0x13fa042c133092a) (w 0x29d407882df064e 0x2544023808f01d2 0x7bc06682cd0f0e 0x17c431f8633058a)) (q (w 0x23fc14a81d3098a 0x6404240478b9a 0x20ec0e788690e3e 0x20bc3898307064e) (w 0x11c40d8783044a 0xa540e982d505ae 0x23fc2628633001a 0x5fc018805f0b9a))))) (q (q (q (q (w 0x34162807f0062 0x19a00cc0310002 0xc400682c509a6 0x15c12040478002) (w 0x1edc55487bb00af 0x16c400085630ee2 0x1314319800d00a6 0xc42e688ff0dae)) (q (w 0x3402980d50032 0x60c00083310032 0x36018817f0032 0x342898795008e) (w 0xfa000c0010062 0x42c219400d835a 0xc2444181250186 0x6634088850c0a))) (q (q (w 0x1a2018c0010115 0xf7413983890f26 0x5c41918030808f 0xc60b8800116ea) (w 0x48a02fc9751459 0x1e5c24f87350612 0x1a601880010f52 0x14ba03fc4890061)) (q (w 0x234018849f056a 0x664091407f80fe 0xc4046807f0ece 0x1bc2018c0690646) (w 0x2f5441c40698236 0x1fe00280310eba 0x1fc002818d1371 0x1fc551806880ff)))) (q (q (q (w 0x2ae43b1850704e6 0x143b5803102f6 0x1d745ea89da80d3 0x143b5803102f6) (w 0x1fc0cd803080ff 0x15ac44e8a7680ff 0x25640348aa30b8e 0x1403f86f107c2)) (q (w 0x401881610646 0xc40b080051716 0x25c43f340698002 0x1004498407f8db6) (w 0xd6c0c281df147a 0x2160bd86810cfa 0xb4c15782c10085 0x246c03f808501a2))) (q (q (w 0x42443281831232 0x76c26c800102c2 0xe440a2842c8087 0x894431839d147a) (w 0x76c03180431266 0x24840888865001e 0x60c1a281090b8e 0x401881610fae)) (q (w 0x2eb401c817c8087 0x10c07780c717ee 0xc40b087d710ca 0x1a40bf80690002) (w 0x16f422088a68087 0x1a40c1804300ff 0x5c26440438062 0xc403481831096)))))) (q (q (q (q (q (w 0xb4c2658a42802f 0x155c3ec4085957e 0x2140f287b10436 0xd241c38a3d0816) (w 0x227400781831792 0x5ec2e688ff0b8e 0x10c00081610b16 0x21943eb80690a16)) (q (w 0x28f2042c0170062 0xf743ae8167070e 0x14041398505057a 0x76c04280d105a2) (w 0x1a04457811110ca 0x40b0858b06da 0x5c034850b0086 0x60c06c8031001e))) (q (q (w 0x1f5c000816110ca 0x2ec415740858062 0x7e407c803305a6 0x40b08183000e) (w 0x89404b8502800f 0xdb4042893309a6 0x171c44e858b000e 0x219400b8043001e)) (q (w 0xc43eb850b0222 0x1fc034817f00d2 0xc40348183002e 0x5e0008072800f) (w 0x6a2003c031000e 0x3e45d883810b5a 0x43a9804f0066 0x1dac00381b70eba)))) (q (q (q (w 0x1a541d04031800a 0x1d4c0fb86d11576 0x10e00280070002 0x7dc021831b02ed) (w 0x400287530062 0xac40374043800e 0x50c13583810542 0x1c00085c7113a)) (q (w 0x894277875f0e9e 0xc40218755004e 0x21b43ae4027800a 0x127c018c75d045e) (w 0xc2013c005004e 0x9c0da80050372 0x11c42368138804f 0xc2c17182e7060e))) (q (q (w 0x1d3c3b582eb0542 0x1d741ef82710ebe 0xc600287550de2 0x1c01881b71371) (w 0x1482013c005004e 0xf4c09840318376 0x1d744b6884110da 0x9b437885e90062)) (q (w 0x221417182e704e2 0x1dac00386810542 0x1d54184875f0e9e 0x9c39789b9000a) (w 0x940034027800a 0x9c00280070a46 0x12240e58010800b 0xacc4df40118022))))) (q (q (q (q (w 0x14dc09383950e26 0x1904451822514f2 0x295c05e82350eca 0x1d542d880070ac6) (w 0x1ab43b1875f0e9e 0x13642e386a3020e 0x14008807b004f 0x9c0024031800e)) (q (w 0xd3c1f440278022 0xa1413e82590aaa 0x295c0ee855d018a 0x1bc43aa8005000e) (w 0x232c01a87630952 0xc42e3866d020e 0x9c46440318022 0x1c00880310eba))) (q (q (w 0x31412a4027800a 0x14013800714ae 0xfc01240058022 0x14008c1831616) (w 0xb8c23a4005800e 0x125439a8883004b 0x14dc43183ab0f3a 0x2ac43d38b1715d6)) (q (w 0x1eb42e389210e7a 0x1e5c3b6879f0f4a 0xc8c26c80070002 0x3dc0724027800a) (w 0x1eb410c879e8063 0xc40ae403f8002 0x9c0028491007e 0x1b7a018c0050646)))) (q (q (q (w 0x1d41ef83030206 0xfc00586f50fa6 0x64329866d0e6a 0x1e7c3ce820d0b8e) (w 0x43cb876d0f42 0xc40038027000a 0x1322013c0050646 0x40ae81b111ae)) (q (w 0x1419180070ac6 0x140008073004e 0x1d41ef8972804f 0x2c07b86f508b6) (w 0xc6000879f006a 0xc41ad810100f1 0x13640028007001a 0x9c2e3866d0f4a))) (q (q (w 0x11d4150400d8002 0x2bac09385370756 0x2f455887a7162e 0x3438a82e505c2) (w 0x158c26c85c71242 0x1db43cb80170b62 0x1c01380050f42 0x1c0138a1b0002)) (q (w 0x1e72006c0050646 0x1db4003801901fe 0x1e5c00687350f42 0x5e0008161004e) (w 0x1bd400b8b850f3d 0x1cd418482a104e2 0x14000879702c2 0x14191800d000e))))))) (q (q (q (q (q (q (w 0xba400a8750801b 0xf7c275830504ce 0x1f4c03a827105ce 0x194c3d687a10dea) (w 0x1314319820d0bf2 0x5400580ae802b 0x1eb43cb820d0d1a 0x2e00280010f3e)) (q (w 0x14400ac8ab10d9 0x3400080178f3e 0x1e5c00c879c804f 0x6600087a10eda) (w 0x1e7c0058735004e 0xfbc0ae400b8002 0x9e0058005000e 0x294056893b0069))) (q (q (w 0x81c171829d00b2 0xa84372867d046e 0x1e7430581250d02 0x127c39a8309004e) (w 0x1e843d687a50016 0xc8c00680010f2e 0xc8c0054031800a 0x494437400b800a)) (q (w 0x1e74097849f0e6a 0x127c39a8309004e 0xc400680010f2e 0x1cc00283230016) (w 0x1dc005c0050002 0x1aa013c007001a 0x158c52887690c92 0x34003800102c2)))) (q (q (q (w 0xafc0b940318016 0x151c26586b10dba 0x3400581130a6a 0x2c5c00087a7072e) (w 0x424a879d0062 0x1e7c0b080188063 0x40188735004e 0x400688c88003)) (q (w 0x163a000c0070016 0xc8c00040079592 0x161768001800a 0x2005c3110001) (w 0x1654000400d845a 0x9e0a380008033 0x2018c3010001 0xc7c0004035862e))) (q (q (w 0x10e1908000807f 0x2027c2fd0001 0x1444a40698552 0x1be34d800080d7) (w 0x2d3a039c6870001 0x1c340004075800a 0x1e6002813680ef 0x203dcacb0001)) (q (w 0x145c000407f9456 0x22e0a98000810b 0xa6a000c0550001 0x140ad4055800a) (w 0x16002807c811b 0x2940538ab10b0d 0x24ac410407d81ba 0x114445584650ed6))))) (q (q (q (q (w 0x28dc4104093811e 0x12fc0468174812f 0xec0c688b2811b 0x2e8401dc19702ba) (w 0xc2053c203014b 0x27c1d240a98512 0x9cc250409f8002 0x8e431280748157)) (q (w 0x7bc42c82d700eb 0x14ac05587630ea6 0xae42e3889d01da 0x1aec13981f50246) (w 0x6c04f40ad841a 0x216439382d70436 0x1d8c3a9876503de 0xae40fa80ad0156))) (q (q (w 0x48c13980ed0606 0x8342e386bb113a 0x2ae03d8aba813f 0x1a04457898b0119) (w 0x20743d487670f16 0x15a056c52b013e 0x171c362889d0d46 0x2b400e8823020e)) (q (w 0x1e2c40787a9103a 0x7605385b1013e 0x1a0433e80b302f5 0x219424a8a3d0212) (w 0x2dc5fb4057806e 0x2ac01880010072 0x136402b87b10436 0x212c2e3889d0a16)))) (q (q (q (w 0x7bc43280350fae 0x60b080370212 0x55c26381651751 0x102c603800100a6) (w 0x12540f787db147a 0x3c01b88650212 0x1b14285816102f6 0x1ba2000c01d020e)) (q (w 0x136448e8551009e 0xb6c592401d8002 0x14e041862e806b 0x9bc26384e1035d) (w 0x1c9c046807d01c6 0x23fc34088af097e 0x15e0e085cd05aa 0x8e440b80970481))) (q (q (w 0x15c12e82a105b6 0x1a8c2b180530382 0x25e2e688ff0b8e 0x25c04fc2db1041) (w 0x9415040a7806a 0x151c1d586e90606 0x542012c8810a6a 0x160a055c26104b6)) (q (w 0x143c2cd863700aa 0x7c1ad81af0006 0x23fc12e84bf00fa 0x1e9c113876d0b9a) (w 0x2ac279850d09ee 0x1a8c55884c50f42 0x9425087a50b8e 0x1e9455887ad0f4e)))))) (q (q (q (q (q (w 0x2a2012c0a70eda 0x945d040558436 0xcca00ec001003a 0x295c1a784a104d6) (w 0x15a012c07f09b6 0x14e0f780530106 0x1740298a210cc5 0xeac16f8b1880a7)) (q (w 0x9a4440853503e2 0x26202bc5c7113a 0x96c0ab8b8106be 0x134137826d00ae) (w 0x1cac04184a10146 0x1e9455887a70a5e 0x16c42b180530eda 0x287a029c5c70d46))) (q (q (w 0x94029875300ba 0x426c801d0b62 0x22bc064808c803b 0x962e3889d0d02) (w 0x824113827507d5 0x1c9c317807d01c6 0x13cc2e688ff097e 0x13342e386a303de)) (q (w 0x171c44e80c9004a 0x87c02040258106 0x106393862f0412 0x252029c32f0e4d) (w 0x15e5fe8189031e 0x15c0b0808300a5 0x2e82029c01d0002 0x15e26c807f14ae)))) (q (q (q (w 0x1d8c02b84b50ec9 0x740bd816100a6 0x294410140018002 0x1d43d8401d8002) (w 0x14e139812305ae 0x99202bc1ef0e3d 0x203ac5c7113a 0x12f2046c09f14a2)) (q (w 0x9ac02b409581ba 0x2c48e80d30436 0x7400084d9011a 0x9ac4c68264811b) (w 0x2c48e80d30436 0x136404685c7113a 0x602046c01d0002 0x12fc10f822703ce))) (q (q (w 0x171c44e807504ce 0x6d45dc40998106 0xf14392811d0e8a 0x12fc0ba80d101ae) (w 0x29e3c18681115e 0x25612f8095076d 0x201c3c182b10131 0x1c0c04a80a68133)) (q (w 0x2641f38a670c3e 0x1e0c40387631036 0x17342f580010562 0x25c5d04095811a) (w 0x16c40128a56812f 0x7bc04b856303ba 0x23400e8001012a 0x87c03e8398803b))))) (q (q (q (q (w 0x1d413384bf044e 0x173447f85c7113a 0x1e943d082b1131a 0x13da012c7a70ea6) (w 0x1340f98399003e 0x22bc25f817500fa 0x23fc2e386a30d02 0x12427b401f8b9a)) (q (w 0x299c00f825f04ba 0x2ac43d3802504da 0x1db43d087a50ea6 0x2342e386a3003a) (w 0x4400ec0010562 0x1d8c0a08108803f 0xb0c2de80a4804b 0x74000800b0062))) (q (q (w 0x15c139850a8003 0x7c0b080010436 0x1d4a000c01d004a 0x13ec000401d8a5e) (w 0x9616d8a1e803f 0xb54029876700fe 0x1d3c29585c7113a 0x7c3b181ef0ebe)) (q (w 0x13ec3a9401f89b2 0x55a00fc01f0002 0x82c04440498092 0xbec47f801b05b6) (w 0x12410f85cd0dae 0x10200dc1ef05aa 0x6c133827305b6 0xde4262863305aa)))) (q (q (q (w 0x55c2e686d705f6 0x1d7c3b2864103de 0x427d87630e9e 0x408c801d003e) (w 0xb544078a668037 0x99c11381f304e6 0x12fc07180dd04d2 0xb2c26286330192)) (q (w 0x202c011401d897e 0x18cc064801d1046 0xb2c133401d898a 0x19d40a48412803f) (w 0x139419f83410d66 0x6bc1e28003120e 0xb2c13482d5044e 0x158c00f826d04de))) (q (q (w 0x1ab42e688ff003a 0x32407180dd020e 0x12fc07384c50c66 0x742698067121e) (w 0x1d72001c01b0106 0x1bc410f818d032a 0xb6c022870f04ca 0x1aec3a782d904e6)) (q (w 0x18cc106801b09de 0x1d94340866f098a 0x2e8200ec0030ece 0x6c00184d300ce) (w 0x2e200ec01d0083 0x1c3c0c68b2f17aa 0x2a8c3b382d904e6 0xc020801d008b)))))))) (q (q (q (q (q (w 0x14a421c879a8007 0x1e7a00ec45b06a6 0x23c590818d0196 0x1bd425f80d1003a) (w 0x19bc3d0876d07ce 0x6c03387ad0d02 0xc3d3875309a6 0x1e843b68022803b)) (q (w 0x74020c7a90047 0xc4c680030ea6 0x7602e80248007 0x8e402982c71721) (w 0xb5c16a863311fe 0x131409185cd00ea 0x743b3827305b6 0xc295874f0ebe))) (q (q (w 0x112012c01b09de 0x2e4200ec025003a 0xb2447f8793102e 0x9b413782db05aa) (w 0x13bc29584a10b9a 0xc00e801b0e56 0xd2402783ba804b 0xa042d4844502be)) (q (w 0x267c289813d0b72 0x15440128067159a 0x11600d800300ba 0xc2024c10d011d) (w 0x15fc0428bcf001a 0x464528898508b2 0x34400f817504e6 0x131425f863310ae)))) (q (q (q (w 0x6c022801d0006 0x20c00e8049004a 0xe443c4400d803a 0x5bc37a879f0a82) (w 0x4f42148a2114a2 0x8c3d48551159a 0x343a98003131a 0x2c534401d8036)) (q (w 0x4fc5b48b9900c2 0x1d4c4c6804100de 0x3400e801b0006 0x2e1f386f48007) (w 0x4b413a841f0a1d 0xfc001400d8146 0x138c08a880e8007 0xa94433401b89c2))) (q (q (w 0x7b403c8297081e 0x1d4133804b03ca 0x22bc0738b2f13c2 0x131431986810cfa) (w 0x2ec0bd85cd11fe 0x11dc262863301da 0x142c1398189032e 0x46402a401d8006)) (q (w 0x2cbc4f0818700ea 0xdc4328a3d00d6 0x5ec34088af01ce 0x142c0cb8273003a) (w 0xa00ec00302c2 0x7401d402384ae 0xd5423d401d8006 0x12c42b8402586ba))))) (q (q (q (q (w 0x11841fb819115d2 0x1f6c50d80250862 0x19cc47f812903be 0x1734409840b095e) (w 0x12b4011813b0d02 0x3c00e84830106 0xc0bd816101ce 0x4640a78002803b)) (q (w 0x7601f801d0002 0x2c3412980df15f1 0xa5c04e40258136 0x161c15d83c906e6) (w 0x132c1a9836d0b02 0x102c0fd802f0a02 0x23fc340867d0cde 0x18c0f0402f8b9a))) (q (q (w 0xc60c18b410136 0x102c00789af1311 0x173447f801d0eb6 0xc201dc00302f6) (w 0x3c01781d70072 0x2194425875f0e9e 0xec036875b0fae 0x131431989770102)) (q (w 0xaf428286810cde 0x2f54011827302f6 0xc3ae876702c2 0xb40de400f803a) (w 0x26c4468253004a 0x60c01d800f0066 0x1b43eb88651096 0x19bc262863312ee)))) (w 0x8c15e85050d02 0x9cc3ae8bd50006 0x7c01d0ece 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1035927980457803891),(1,10604142624),(2,130870426294833414276374550),(3,9187496482084272357490),(4,98967590600871),(5,55011437905148507632959519),(6,136129065503736493431120983146534126411782),(7,75264487748620718150238323),(8,16174530593),(9,299615645240526341752062468123),(10,74961665921322413036322848),(11,74961665943840412314026016),(12,98415552807026),(13,24698028133),(14,10604142623),(15,1360117327257067534),(16,72846304013949990973390962),(19,14698127515),(20,596756922666741252741562548256),(21,1058472920454586482),(26,1117019163639341095),(27,15100788769),(30,66196436693305051794628622),(31,183),(33,159),(35,1116954836840751136),(40,986406528108871734),(44,14631493746),(45,4132543603804100812876),(47,1013396787845799966),(50,6107160605),(52,12013690994),(57,129207314825355),(59,15168086130),(61,15772434605),(67,1085496718316486770),(69,131955824672880),(71,14362787926),(72,1504258905356886023),(73,6937198172229856566662895749570642),(79,136354877718583),(80,86871888756769),(88,118207768846450),(96,8080493622092819062807),(103,74962293205222908139069554),(117,5030634339837428231937084984410167),(118,20268843043),(125,47832447057951),(135,481941791085092878),(149,8892389116447519326322),(177,8265109703064537874528),(182,120410952900755),(186,1288047087694594062),(189,704545),(191,2039922),(198,15100747921),(208,508961735756218399),(209,136904701649010),(228,1085496712611577990),(257,1117024664419745824),(258,123705662570529),(262,413),(286,1017933926738837618),(413,1085497266796888209),(417,1117015865105301537),(420,14228750536),(423,1794248),(436,1612345848116207671),(528,120410953375858),(531,15975330746489054158865),(553,1540279456911376406),(592,100058779615263),(604,963870386419859479),(607,17594266599438),(608,1771058585456223633422),(610,432),(616,194621209395299),(618,129208120270962),(619,15705358563),(621,132506923581658),(710,1058472916629209118),(730,1058473471284658290),(739,424),(761,86871888822305),(778,136355549462640),(798,1292563332980850710),(806,1612345298024710199),(808,711649014735487006),(822,3481935),(828,3449175),(832,428),(856,136904365719666),(865,120410952753266),(875,3449191),(900,120410952876146),(917,2147737622),(967,63228026216474),(995,157232243326993),(1003,123155906756641),(1039,29319698112917294823981070),(1042,36574175471421786637598734),(1057,2941215),(1062,508960086354550806),(1065,1080963972637270070),(1074,123155906789409),(1102,3481903),(1109,9150593984536427307062),(1111,3514655),(1113,136354475720800),(1118,157232310509590),(1139,968356389364252686),(1193,1080990366620844071),(1221,131951999451151),(1222,100066161770511),(1261,66526963753040),(1267,1085496717980950733),(1277,127008761258150),(1290,10551929453568162258958),(1412,136351656837136),(1413,10604478497),(1426,1117019163639873575),(1436,216193674982449174),(1488,136351656951838),(1504,1598832846787977250),(1514,1080950778497736734),(1520,1080990361923018823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x5ec00789db0ed5 0x743ae8bd50006 0x1e3c3ad400f807e 0x8e0bd8119004e) (w 0x2194011803f0001 0x6007801d0006 0x600080110005 0x127c2f9805f0141)) (q (w 0x600e80030002 0x80c27780471165 0x602180008007 0x1164210800f80b2) (w 0x7600080ce8023 0x8e000872b0b19 0x127c39a80650f39 0x1cac0688010804b))) (q (q (w 0x12e439540118002 0x9e3eb80118022 0xb638782d90ea5 0x8140084027804e) (w 0x10c01f802d004e 0x9e000817e8023 0x8f401580730031 0x6600084d50842)) (q (w 0x26344298013103d 0x1e7c3d688ab0f52 0x16d41a9802301ce 0xd3c4fd80090422) (w 0x13542c6807b00ee 0x2600c808f0002 0x12344f3812b0691 0x9c004800109aa)))) (q (q (q (w 0x21343284009807e 0x22c03980d102c6 0x1b0c210870902da 0x1932009c0010022) (w 0x2f8440e8a151086 0x2f0200cc7671316 0x39c26084d105aa 0x1e2c4a9880f0032)) (q (w 0x6600087671316 0x9cc16d8b251671 0x645d0808f01ce 0x242958013011e) (w 0x20940474013804e 0x1e944c6827310a6 0x1e7c02887ad0f52 0x9c00480010026))) (q (q (w 0x1cc36181c88027 0x4400084210162 0xda402d84528033 0xf41e9809f06b6) (w 0x19e436b80930802 0x39c04188bd0c1a 0x4c00c8563011e 0x9c4598009004e)) (q (w 0x1bd2004c0271742 0x128413582710676 0x243a98551091a 0x109c37a40098026) (w 0x2601f80088027 0x9c30a80270005 0x40434003807e 0x407587ac8033))))) (q (q (q (q (w 0x6401384db0996 0xb6c00a879e8047 0x9c00c801d0046 0x23a001c0030012) (w 0xfc001400981f6 0x2200ac4890007 0x540128015001e 0x9c5d040038006)) (q (w 0xd0a001c03f0006 0x127c0018015804e 0xe0018b0b007e 0x1ac40348059000d) (w 0x263408740078002 0x6c0d04019811e 0x2274076820d0d76 0x6e01386150b8e))) (q (q (w 0x240008021069d 0xe5c473401d8036 0xb6c41387f70106 0x9c010c72b01a2) (w 0x76004801d0006 0x6c00080510051 0x3c0144023803a 0x6c000801d0046)) (q (w 0xd431e88bc801f 0x135c000823d0512 0x9c00080c10006 0x5a004c009001e) (w 0x2601380090002 0x23c0738005013d 0xc00084c50042 0x160048027001e)))) (q (q (q (w 0x12fc1cb80910019 0x1e843b6898d02ea 0x1e9c22385c70cda 0x22bc00c87a50f3a) (w 0x1e9c3ce87a50d02 0x3c00180050f3e 0xfc0138ba10012 0x68a002c03f002a)) (q (w 0x1e8400540018002 0x440c6801d0eda 0x12240034009800a 0x1db43d08012800f) (w 0x9c400f87c68017 0x171c44e8b0900e2 0x13140058681115e 0xc00484d7000e))) (q (w 0x260028011031a 0x2e8400084d7000d 0xdc00280030012 0x21803f000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u92 := (R u28 Z1394 28)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4137,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z971 18),Z2064,Z3451⟩,⟨(R u39 (R u23 Z319 23) 39),(R (R Z1229 u87 87) u96 96),(R Z2302 u61 61),Z3735⟩,⟨Z554,(R Z1498 u125 125),(R (R Z2645 u119 119) u123 123),Z3911⟩,⟨(R Z772 u111 111),(R u34 Z1814 34),(R (R Z2933 u59 59) u61 61),Z4002⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,Z2102,Z3498⟩,⟨(R u1 Z415 1),Z1265,(R u126 (R u110 Z2374 110) 126),Z3787⟩,⟨Z622,(R u127 (R u95 Z1595 95) 127),Z2692,Z3932⟩,⟨(R u32 Z793 32),Z1898,(R u126 Z2992 126),Z4042⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1088 18),(R u110 (R u98 Z2160 98) 110),Z3582⟩,⟨Z455,(R u82 Z1322 82),(R Z2458 u46 46),Z3831⟩,⟨Z651,(R u34 Z1726 34),(R (R Z2750 u119 119) u125 125),Z3953⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1959 39),(R (R (R Z3123 u92 92) u108 108) u128 128),Z4062⟩⟩,⟨⟨(R Z270 u2 2),(R u23 Z1141 23),Z2226,Z3641⟩,⟨Z528,(R u32 (R u28 Z1406 28) 32),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨(R u110 Z704 110),Z1766,Z2802,Z3974⟩,⟨(R u82 Z914 82),(R u39 Z2021 39),Z3321,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),Z2074,Z3460⟩,⟨(R (R Z349 u87 87) u103 103),Z1235,(R u126 (R u110 Z2358 110) 126),Z3741⟩,⟨Z562,(R u32 Z1503 32),Z2654,Z3915⟩,⟨(R u32 Z780 32),(R u98 Z1837 98),Z2946,Z4008⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,(R Z2111 u97 97),Z3531⟩,⟨(R u1 Z423 1),Z1280,(R u63 Z2388 63),Z3799⟩,⟨Z631,(R u32 (R u28 Z1618 28) 32),Z2699,Z3936⟩,⟨Z804,(R u34 Z1906 34),(R u126 Z3003 126),Z4046⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1103 82),Z2174,Z3594⟩,⟨Z489,(R u28 Z1344 28),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3840⟩,⟨Z656,(R u98 Z1737 98),Z2756,Z3957⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u39 Z1979 39) u55 55),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4085⟩⟩,⟨⟨Z288,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2231,Z3682⟩,⟨Z532,(R u32 (R u28 Z1413 28) 32),(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨Z718,Z1782,(R Z2881 u55 55),Z3978⟩,⟨(R u23 Z924 23),Z2029,Z3328,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4146,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),Z2083,Z3465⟩,⟨Z378,Z1245,(R u126 (R u110 Z2363 110) 126),Z3761⟩,⟨(R (R Z614 u92 92) u108 108),(R u126 Z1533 126),Z2673,Z3920⟩,⟨Z784,Z1852,(R (R Z2960 u123 123) u125 125),Z4012⟩⟩,⟨⟨(R Z165 u2 2),(R Z1070 u87 87),Z2117,Z3542⟩,⟨(R u65 Z440 65),Z1288,(R u63 (R u39 Z2396 39) 63),Z3806⟩,⟨Z637,(R u32 (R u28 Z1624 28) 32),(R (R Z2721 u55 55) u61 61),Z3941⟩,⟨Z810,(R u98 Z1932 98),Z3071,Z4054⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1113 82),(R Z2193 u59 59),Z3613⟩,⟨Z512,(R u95 Z1384 95),Z2512,Z3854⟩,⟨Z663,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2781 126),Z3962⟩,⟨(R u82 Z901 82),Z2011,(R u63 Z3270 63),Z4095⟩⟩,⟨⟨(R u23 Z308 23),(R u32 (R u23 Z1190 23) 32),Z2240,Z3688⟩,⟨Z542,Z1455,(R (R Z2615 u55 55) u59 59),Z3897⟩,⟨Z735,(R (R Z1798 u97 97) u103 103),Z2898,Z3985⟩,⟨(R u23 Z936 23),Z2053,Z3339,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4150,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1021 u92 92),Z2093,Z3491⟩,⟨Z403,Z1254,(R u110 Z2368 110),Z3765⟩,⟨Z618,(R u126 Z1545 126),Z2681,Z3926⟩,⟨Z788,(R u39 Z1867 39),Z2968,Z4036⟩⟩,⟨⟨Z184,(R u18 Z1081 18),(R u34 Z2132 34),Z3560⟩,⟨(R u65 Z447 65),(R u28 (R u18 Z1299 18) 28),(R u63 (R u39 Z2402 39) 63),Z3823⟩,⟨Z645,(R u34 (R u1 Z1666 1) 34),Z2736,Z3947⟩,⟨Z818,(R u110 (R u98 Z1942 98) 110),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z238 65),Z1126,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3620⟩,⟨Z519,(R u32 (R u28 Z1400 28) 32),(R Z2538 u97 97),Z3866⟩,⟨Z671,Z1754,(R u126 Z2788 126),Z3970⟩,⟨(R u82 Z907 82),(R u39 Z2017 39),(R u63 (R u32 Z3274 32) 63),Z4115⟩⟩,⟨⟨(R u39 Z315 39),(R u32 Z1200 32),Z2294,Z3719⟩,⟨Z546,(R (R Z1471 u31 31) u61 61),Z2623,Z3907⟩,⟨(R Z750 u31 31),(R u34 Z1802 34),(R (R Z2909 u119 119) u128 128),Z3997⟩,⟨Z963,Z2057,Z3392,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4138,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u28 (R u18 Z972 18) 28),Z2065,Z3452⟩,⟨(R u39 (R u23 Z320 23) 39),(R (R Z1230 u87 87) u96 96),(R (R Z2328 u111 111) u125 125),Z3737⟩,⟨Z556,Z1500,(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨Z777,(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4158,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1037 23),Z2103,Z3500⟩,⟨(R u1 Z417 1),Z1267,(R u126 (R u110 Z2375 110) 126),Z3789⟩,⟨Z624,(R u127 (R u95 Z1598 95) 127),Z2693,Z3933⟩,⟨(R u32 Z794 32),(R (R Z1900 u97 97) u103 103),Z2995,Z4043⟩⟩,⟨⟨Z194,(R u18 Z1089 18),(R u110 (R u98 Z2161 98) 110),Z3589⟩,⟨Z478,(R u82 Z1323 82),(R Z2459 u46 46),Z3833⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),(R Z2751 u125 125),Z3954⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1962 39),(R u126 (R u110 Z3220 110) 126),Z4063⟩⟩,⟨⟨Z275,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2228,Z3642⟩,⟨Z529,(R u32 (R u28 Z1407 28) 32),(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨(R u110 Z707 110),Z1770,Z2859,Z3975⟩,⟨(R u82 (R Z916 u66 66) 82),Z2025,Z3323,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4143,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u28 (R u18 Z985 18) 28),Z2076,Z3462⟩,⟨(R (R Z352 u87 87) u103 103),Z1236,(R u110 Z2359 110),Z3756⟩,⟨(R u28 Z581 28),(R u32 Z1512 32),Z2655,Z3916⟩,⟨Z781,(R u98 Z1838 98),Z2947,Z4009⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1057,(R Z2112 u97 97),Z3536⟩,⟨(R u1 Z424 1),Z1282,(R u63 (R u39 Z2390 39) 63),Z3800⟩,⟨Z632,(R u32 (R u28 Z1619 28) 32),Z2700,Z3937⟩,⟨Z805,(R u34 Z1911 34),(R u126 Z3004 126),Z4047⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1107 82),Z2179,Z3595⟩,⟨Z497,(R u28 Z1349 28),Z2488,Z3847⟩,⟨Z657,(R u98 Z1739 98),Z2757,Z3958⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u39 Z1982 39) u55 55),(R u63 Z3235 63),Z4088⟩⟩,⟨⟨Z293,Z1182,Z2233,Z3683⟩,⟨Z536,(R u28 Z1418 28),(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨Z724,Z1792,(R Z2883 u55 55),Z3979⟩,⟨Z926,Z2031,Z3333,Z4125⟩⟩⟩,⟨⟨⟨⟨Z88,Z4147,Z88,Z88⟩,(R u82 Z1008 82),Z2086,Z3467⟩,⟨Z400,Z1247,(R u110 Z2364 110),Z3762⟩,⟨(R (R Z615 u92 92) u108 108),Z1534,Z2678,Z3921⟩,⟨(R u32 Z785 32),(R u39 Z1854 39),(R (R Z2961 u123 123) u125 125),Z4013⟩⟩,⟨⟨Z172,(R Z1075 u87 87),(R u34 Z2119 34),Z3543⟩,⟨(R u65 Z441 65),(R u28 (R u18 Z1290 18) 28),(R u63 Z2398 63),Z3810⟩,⟨Z638,(R u32 (R u28 Z1625 28) 32),(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨Z812,(R u110 (R u98 Z1936 98) 110),(R u28 Z3087 28),Z4055⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1114 82),(R Z2195 u59 59),Z3614⟩,⟨Z513,(R (R Z1391 u92 92) u123 123),Z2513,Z3858⟩,⟨Z664,Z1746,Z2782,Z3964⟩,⟨(R u82 Z902 82),(R u39 Z2013 39),(R u63 (R u32 Z3271 32) 63),Z4097⟩⟩,⟨⟨(R u39 Z309 39),(R u32 (R u23 Z1191 23) 32),Z2241,Z3697⟩,⟨Z543,Z1464,(R (R Z2616 u55 55) u59 59),Z3899⟩,⟨(R Z747 u31 31),Z1799,Z2904,Z3986⟩,⟨Z937,Z2054,Z3341,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4153,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,Z2094,Z3493⟩,⟨Z404,Z1256,(R u126 (R u110 Z2369 110) 126),Z3771⟩,⟨Z619,(R u126 Z1546 126),Z2682,Z3929⟩,⟨(R u32 Z789 32),Z1877,Z2969,Z4039⟩⟩,⟨⟨Z185,(R u18 Z1082 18),(R u110 (R u98 Z2148 98) 110),Z3575⟩,⟨(R u65 Z449 65),(R u28 (R u18 Z1302 18) 28),Z2435,Z3826⟩,⟨Z646,(R u34 (R u1 Z1668 1) 34),Z2745,Z3950⟩,⟨Z821,(R u98 Z1943 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4059⟩⟩,⟨⟨(R u65 Z239 65),(R u23 Z1130 23),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3632⟩,⟨Z522,(R u32 (R u28 Z1401 28) 32),(R Z2539 u97 97),Z3868⟩,⟨(R Z694 u46 46),(R u39 Z1763 39),(R u126 Z2793 126),Z3971⟩,⟨(R u82 Z909 82),(R u39 Z2018 39),Z3317,Z4116⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),(R u32 Z1202 32),(R (R Z2297 u46 46) u61 61),Z3721⟩,⟨Z547,(R (R Z1473 u31 31) u61 61),Z2630,Z3908⟩,⟨(R u95 Z756 95),(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128),Z3998⟩,⟨(R Z964 u87 87),(R Z2058 u103 103),Z3417,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),Z2067,Z3456⟩,⟨Z328,(R (R Z1232 u87 87) u96 96),(R u110 Z2356 110),Z3738⟩,⟨Z557,(R u32 Z1501 32),Z2647,Z3913⟩,⟨Z778,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z1038 23),Z2106,Z3517⟩,⟨(R u1 Z420 1),Z1268,(R u110 Z2377 110),Z3791⟩,⟨Z628,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2696,Z3934⟩,⟨(R u32 Z796 32),(R (R Z1901 u97 97) u103 103),(R u126 Z2997 126),Z4044⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1094 18),(R u98 Z2163 98),Z3591⟩,⟨(R Z483 u2 2),Z1341,Z2460,Z3835⟩,⟨Z653,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1965 39),(R u126 (R u110 Z3222 110) 126),Z4081⟩⟩,⟨⟨Z276,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2229,Z3668⟩,⟨Z530,(R u32 (R u28 Z1411 28) 32),(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨(R u110 Z715 110),Z1780,Z2872,Z3976⟩,⟨Z917,Z2026,Z3325,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4144,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),Z2077,Z3463⟩,⟨Z353,Z1239,(R u126 (R u110 Z2361 110) 126),Z3758⟩,⟨(R Z612 u92 92),(R Z1525 u62 62),Z2656,Z3918⟩,⟨Z782,(R u98 Z1841 98),Z2948,Z4010⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4165,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1058,(R Z2114 u97 97),Z3539⟩,⟨(R u1 Z426 1),Z1285,(R u63 Z2392 63),Z3803⟩,⟨Z633,(R u32 Z1620 32),Z2710,Z3938⟩,⟨Z807,(R u34 Z1917 34),(R u126 Z3010 126),Z4048⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1108 82),Z2185,Z3596⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),Z2499,Z3848⟩,⟨Z658,(R u98 Z1740 98),(R Z2778 u62 62),Z3959⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R u39 Z1983 39) u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4091⟩⟩,⟨⟨Z300,(R u32 (R u23 Z1184 23) 32),Z2235,Z3684⟩,⟨Z539,Z1447,(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨Z726,(R (R Z1794 u97 97) u103 103),(R Z2884 u55 55),Z3983⟩,⟨(R u23 Z934 23),Z2051,Z3335,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4148,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1009 82),Z2088,Z3488⟩,⟨Z401,Z1248,(R u126 (R u110 Z2365 110) 126),Z3763⟩,⟨(R (R Z616 u92 92) u108 108),(R u126 Z1535 126),Z2679,Z3923⟩,⟨Z786,(R u39 Z1855 39),(R (R Z2964 u123 123) u125 125),Z4014⟩⟩,⟨⟨Z173,Z1076,(R u34 Z2125 34),Z3553⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),(R u63 (R u39 Z2399 39) 63),Z3813⟩,⟨Z640,(R u32 (R Z1630 u31 31) 32),(R (R Z2724 u55 55) u61 61),Z3944⟩,⟨Z814,(R u98 Z1937 98),(R u28 Z3091 28),Z4056⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1115 82),(R Z2196 u59 59),Z3618⟩,⟨Z517,(R u32 (R u28 Z1395 28) 32),Z2525,Z3860⟩,⟨Z669,(R u39 Z1751 39),Z2783,Z3965⟩,⟨(R u82 Z903 82),(R u39 Z2014 39),(R u63 Z3272 63),Z4099⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),(R u23 Z1192 23),Z2242,Z3703⟩,⟨Z544,(R (R Z1469 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨(R Z748 u31 31),(R u34 Z1800 34),(R (R Z2906 u119 119) u128 128),Z3995⟩,⟨Z941,Z2055,Z3357,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4154,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z1025 23),Z2096,Z3495⟩,⟨Z405,Z1259,(R u110 Z2370 110),Z3773⟩,⟨Z620,(R Z1547 u96 96),Z2690,Z3930⟩,⟨(R u32 Z791 32),Z1886,(R Z2990 u62 62),Z4040⟩⟩,⟨⟨Z186,(R u18 Z1083 18),(R u98 Z2151 98),Z3578⟩,⟨(R u65 Z450 65),(R u28 (R u18 Z1303 18) 28),Z2453,Z3829⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨Z830,(R u98 Z1944 98),(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128),Z4060⟩⟩,⟨⟨Z244,(R u23 Z1132 23),(R (R Z2222 u111 111) u123 123),Z3635⟩,⟨Z524,(R u28 Z1403 28),Z2541,Z3875⟩,⟨(R Z695 u46 46),(R u39 Z1764 39),(R u126 Z2794 126),Z3972⟩,⟨(R u82 Z910 82),(R u39 Z2019 39),Z3318,Z4117⟩⟩,⟨⟨(R u23 Z317 23),Z1224,(R (R Z2299 u46 46) u61 61),Z3722⟩,⟨Z548,(R u95 Z1475 95),(R (R Z2641 u119 119) u123 123),Z3909⟩,⟨(R u95 Z762 95),(R u34 Z1811 34),(R Z2911 u128 128),Z3999⟩,⟨(R Z966 u87 87),(R Z2059 u103 103),Z3424,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 (R u18 Z981 18) 28),Z2070,Z3458⟩,⟨Z331,(R (R Z1233 u87 87) u96 96),(R u110 Z2357 110),Z3739⟩,⟨Z558,(R u32 Z1502 32),Z2652,Z3914⟩,⟨Z779,(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),Z4007⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1039 23),Z2109,Z3524⟩,⟨(R u1 Z421 1),Z1277,(R u63 Z2385 63),Z3793⟩,⟨Z630,(R u32 (R u28 Z1617 28) 32),Z2697,Z3935⟩,⟨(R u32 Z797 32),Z1905,(R u126 Z2998 126),Z4045⟩⟩,⟨⟨(R u1 Z206 1),Z1100,Z2170,Z3593⟩,⟨Z486,(R u28 Z1343 28),(R u110 Z2476 110),Z3837⟩,⟨Z654,(R u98 Z1736 98),Z2753,Z3956⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1971 39),(R u126 (R u110 Z3223 110) 126),Z4083⟩⟩,⟨⟨Z287,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2230,Z3680⟩,⟨Z531,(R u32 (R u28 Z1412 28) 32),(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨(R u110 Z716 110),Z1781,(R Z2880 u55 55),Z3977⟩,⟨(R u23 Z922 23),Z2028,Z3327,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),Z2080,Z3464⟩,⟨Z377,Z1242,(R u110 Z2362 110),Z3760⟩,⟨(R Z613 u108 108),Z1532,Z2671,Z3919⟩,⟨(R u32 Z783 32),(R Z1850 u108 108),(R (R Z2959 u123 123) u125 125),Z4011⟩⟩,⟨⟨(R u65 Z130 65),Z1059,(R Z2115 u97 97),Z3540⟩,⟨(R u65 Z437 65),Z1286,(R u63 Z2394 63),Z3805⟩,⟨Z634,(R u32 (R u28 Z1623 28) 32),Z2719,Z3940⟩,⟨Z808,(R u34 Z1918 34),Z3015,Z4051⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1109 82),(R Z2191 u59 59),Z3602⟩,⟨(R Z509 u66 66),(R u95 Z1379 95),Z2511,Z3849⟩,⟨Z659,(R u98 Z1742 98),(R Z2779 u62 62),Z3961⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R u39 Z1984 39) u55 55),(R u63 Z3269 63),Z4093⟩⟩,⟨⟨Z305,(R u32 (R u23 Z1187 23) 32),Z2236,Z3686⟩,⟨Z541,Z1452,Z2594,Z3896⟩,⟨Z729,(R (R Z1795 u97 97) u103 103),Z2897,Z3984⟩,⟨(R u23 Z935 23),Z2052,Z3337,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4149,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),Z2091,Z3489⟩,⟨Z402,Z1251,(R u126 (R u110 Z2367 110) 126),Z3764⟩,⟨(R (R Z617 u92 92) u108 108),(R u126 Z1536 126),Z2680,Z3924⟩,⟨(R u32 Z787 32),(R u39 Z1866 39),Z2965,Z4034⟩⟩,⟨⟨Z176,(R u18 Z1077 18),(R u34 Z2131 34),Z3559⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),(R u63 Z2401 63),Z3817⟩,⟨Z643,(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3945⟩,⟨Z816,(R u98 Z1938 98),(R Z3092 u59 59),Z4057⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1120 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3619⟩,⟨Z518,(R u32 (R u28 Z1399 28) 32),(R Z2537 u97 97),Z3861⟩,⟨Z670,(R u39 Z1752 39),(R u126 Z2787 126),Z3967⟩,⟨(R u82 Z906 82),(R u39 Z2016 39),(R u63 (R u32 Z3273 32) 63),Z4114⟩⟩,⟨⟨(R u23 Z314 23),(R u32 Z1197 32),Z2276,Z3716⟩,⟨Z545,(R (R Z1470 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3902⟩,⟨(R Z749 u31 31),(R u34 Z1801 34),(R (R Z2907 u119 119) u128 128),Z3996⟩,⟨Z952,Z2056,Z3372,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4155,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z1027 23),Z2097,Z3496⟩,⟨Z406,Z1260,(R u126 (R u110 Z2371 110) 126),Z3774⟩,⟨Z621,(R u127 (R u95 Z1592 95) 127),Z2691,Z3931⟩,⟨Z792,Z1888,(R Z2991 u62 62),Z4041⟩⟩,⟨⟨Z187,(R u18 Z1087 18),(R u98 Z2152 98),Z3579⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),(R Z2456 u46 46),Z3830⟩,⟨Z650,(R u34 Z1724 34),(R (R Z2748 u119 119) u125 125),Z3952⟩,⟨(R u18 (R u1 Z833 1) 18),(R u110 (R u98 Z1948 98) 110),(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128),Z4061⟩⟩,⟨⟨Z247,(R u23 Z1135 23),Z2224,Z3639⟩,⟨Z525,(R u28 Z1404 28),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨(R Z697 u46 46),(R u39 Z1765 39),Z2795,Z3973⟩,⟨(R u82 Z912 82),(R u39 Z2020 39),Z3319,Z4118⟩⟩,⟨⟨(R u39 Z318 39),Z1227,(R (R Z2300 u46 46) u61 61),Z3733⟩,⟨Z551,(R u95 Z1484 95),(R (R Z2642 u119 119) u123 123),Z3910⟩,⟨(R u95 Z767 95),(R u34 Z1813 34),Z2912,Z4000⟩,⟨Z970,(R Z2060 u103 103),Z3445,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
