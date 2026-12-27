import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117660227125306) (lf 90119) (lf 90119)) (lf 15637881001) (lf 14832738507) (lf 3227907)) (node (node (lf 96216999387275) (lf 1876070) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783057) (lf 66526426882073) (lf 3195205)) (node (lf 118207768879251) (lf 66524279136297) (lf 1843420) (lf 9663905808)) (node (lf 35736342749213) (lf 106115490054320) (lf 16175136944) (lf 10604027934))) (node (node (node (lf 4764917767) (lf 15369502784) (lf 4764917767) (lf 4764917767)) (lf 3020251149) (lf 63228026200147) (lf 3375389)) (node (node (lf 1187857) (lf 136355683172466) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 136904298930377) (lf 3359067)) (node (lf 84628054252200188107210772) (lf 136901614280857) (lf 7047274535) (lf 136349106503696)) (node (lf 53330676293657) (lf 1679555) (lf 68727597867093) (lf 14362001443))) (node (node (node (lf 110511187435657) (lf 16107724912) (lf 110511187435657) (lf 110511187435657)) (lf 3288719403) (lf 5973385299) (lf 3326247)) (node (lf 3422773267) (lf 3825639475) (lf 120960977551514) (lf 3342691)) (node (lf 32437673615379) (lf 103366643826842) (lf 15906660523) (lf 131951596797976)) (node (lf 1876137) (lf 598087) (lf 1990871) (lf 100067235512366))) (node (node (node (lf 11476787339) (lf 123159932829786) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 9003002018649834406036) (lf 3522871)) (node (lf 10182981059645553156114) (lf 1499191) (lf 139103322218715) (lf 3375481)) (node (lf 981886983751221386) (lf 139101174472891) (lf 9298240007367613317292) (lf 835612)) (node (lf 783718705347707014) (lf 14698520779) (lf 2072701) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 15369453626) (lf 1335431) (lf 1335431)) (lf 10994466657705893576714) (lf 14832738445) (lf 3449251)) (node (node (lf 9731956871) (lf 16242221170) (lf 9731956871) (lf 9731956871)) (lf 132504104607917) (lf 103972048106303450790821912) (lf 3342661)) (node (lf 100615582834823) (lf 66524816023593) (lf 1089996469384528034) (lf 100065222246416)) (node (lf 53328528793625) (lf 1597507) (lf 1666395641519816786) (lf 133051511095326))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 102158438002440724053245970) (lf 3359007)) (node (lf 79724123619464) (lf 100617462112403) (lf 9150562459341049888920) (lf 3539291)) (node (lf 119309428007049) (lf 136901614182553) (lf 1908841) (lf 10939990040)) (node (lf 417827) (lf 1745101) (lf 139104933028083) (lf 15033172003))) (node (node (node (lf 1006739467) (lf 16644595832) (lf 1006739467) (lf 1006739467)) (lf 3154468903) (lf 7852466261) (lf 3309867)) (node (lf 10403094675) (lf 7852236853) (lf 53332555817037) (lf 3309933)) (node (lf 50031738740763) (lf 1548349) (lf 15839543466) (lf 10603446300)) (node (lf 1026919682631073954) (lf 860233) (lf 2039929) (lf 13087653934))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 62126769446959) (lf 1540279456911376406) (lf 3440955)) (node (lf 1237015) (lf 1396146674501828630) (lf 139103322218701) (lf 3506553)) (node (lf 17044242358287) (lf 139101174472877) (lf 201218144911406) (lf 16912449564)) (node (lf 3825606697) (lf 14698504331) (lf 1711436585663037500) (lf 119858981978166)))) (node (node (node (node (lf 1597579) (lf 136351925076026) (lf 1597579) (lf 1597579)) (lf 12550774955) (lf 1654926) (lf 3383707)) (node (node (lf 96217938911371) (lf 16913309820) (lf 96217938911371) (lf 96217938911371)) (lf 132504104607889) (lf 123709622509769) (lf 3342667)) (node (lf 100615985488007) (lf 101717107974297) (lf 958565) (lf 13087408144)) (node (lf 18143888220177) (lf 811075) (lf 16443662563) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 14630469699) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 133604958691475) (lf 3490079)) (node (lf 96766755176584) (lf 102816619585683) (lf 1558296054712582170) (lf 3408225)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 108807456308923179341512744) (lf 105563317338136)) (node (lf 1466531) (lf 1630279) (lf 139104933028053) (lf 16107044899))) (node (node (node (lf 5033287691) (lf 123159664394326) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 14564368595) (lf 3211569)) (node (lf 14161207443) (lf 12148170901) (lf 68725718605901) (lf 3482023)) (node (lf 120407194820755) (lf 68723839311931) (lf 13429734148748914294828) (lf 12482723868)) (node (lf 30239724199943) (lf 14564270279) (lf 1693419988130136120) (lf 11677769774))) (node (node (node (lf 112161729912970) (lf 15033213024) (lf 112161729912970) (lf 112161729912970)) (lf 62126769446929) (lf 14430134471) (lf 3375425)) (node (lf 47832447000599) (lf 100617327796375) (lf 1135028616763703500) (lf 3375485)) (node (lf 1288046537603203086) (lf 1581121) (lf 7584194609) (lf 100066161770526)) (node (lf 11879653543) (lf 6241755211) (lf 139104664395965) (lf 12214648886)))) (node (node (node (node (lf 1006706695) (lf 117660629778496) (lf 1006706695) (lf 1006706695)) (lf 12550758539) (lf 7584096329) (lf 3424537)) (node (node (lf 10671480967) (lf 16912449638) (lf 10671480967) (lf 10671480967)) (lf 1466419) (lf 119311441666201) (lf 3424599)) (node (lf 7896026205551422750854) (lf 136902151184567) (lf 2007269) (lf 15369109520)) (node (lf 53328528777233) (lf 1859779) (lf 1099011914909499570) (lf 12885426211))) (node (node (node (lf 22541129293831) (lf 1876163) (lf 22541129293831) (lf 22541129293831)) (lf 12684992653) (lf 8043744303020015894674) (lf 3227941)) (node (lf 3422724115) (lf 8929061901273753084066) (lf 121510733373595) (lf 3539297)) (node (lf 32437673631771) (lf 103916399648939) (lf 136904835670185) (lf 119856968712216)) (node (lf 1417379) (lf 13490512007) (lf 9298276040562678857908) (lf 16643981347))) (node (node (node (lf 9597722763) (lf 131955757547606) (lf 9597722763) (lf 9597722763)) (lf 96768768688294) (lf 14564368533) (lf 3359031)) (node (lf 7748434236364146507923) (lf 16443187381) (lf 68725987057693) (lf 3506547)) (node (lf 120409073868947) (lf 68723839311917) (lf 16980484301) (lf 14362001436)) (node (lf 100617059377319) (lf 14564270217) (lf 16712016089) (lf 133052584837166))) (node (node (node (lf 25840603766799) (lf 133055940280416) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849709) (lf 53332287348821) (lf 3506497)) (node (lf 47830836371463) (lf 66524279136309) (lf 53332555800609) (lf 3506557)) (node (lf 10671538318) (lf 1441187618913386528) (lf 16175169768) (lf 13087522846)) (node (lf 12416589993) (lf 893005) (lf 139104597278908) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119859250413626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749897) (lf 15906480331) (lf 3293443)) (node (node (lf 9731956875) (lf 16107044965) (lf 9731956875) (lf 9731956875)) (lf 132504104607919) (lf 66526963769429) (lf 3227973)) (node (lf 87421443301511) (lf 66524279136281) (lf 1843416) (lf 86871082516496)) (node (lf 53328528793629) (lf 12953551032) (lf 132506990739632) (lf 15369224222))) (node (node (node (lf 4765048839) (lf 12885737536) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 63228026216531) (lf 3391773)) (node (node (lf 3288473615) (lf 138554706460786) (lf 3288473615) (lf 3288473615)) (lf 92487031301390908245950482) (lf 123709622395033) (lf 3391835)) (node (lf 84628054252200188107210760) (lf 106115288604825) (lf 57731273252903) (lf 138548129792016)) (node (lf 53330676293649) (lf 1679561) (lf 68727597867061) (lf 14362632278))) (node (node (node (lf 110512261177481) (lf 16241279043) (lf 110512261177481) (lf 110512261177481)) (lf 26941189316623) (lf 6241820755) (lf 3424553)) (node (lf 5570256915) (lf 7852171315) (lf 120410617757850) (lf 3211625)) (node (lf 50029859659795) (lf 103366643761306) (lf 15906463915) (lf 133051108442136)) (node (lf 1482925) (lf 5973286983) (lf 1990839) (lf 102266258800686))) (node (node (node (lf 13624270987) (lf 14630559834) (lf 13624270987) (lf 13624270987)) (lf 35737416622125) (lf 1761367) (lf 3211577)) (node (lf 117108257235091) (lf 31339772796967) (lf 139103053766869) (lf 3408249)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 925799) (lf 16107044892)) (node (lf 819747502366670982) (lf 1679563) (lf 68727329366077) (lf 12214362166)))) (node (node (node (node (lf 1597575) (lf 12483084346) (lf 1597575) (lf 1597575)) (lf 10994520700901422022666) (lf 15906480269) (lf 3482023)) (node (node (lf 96217938927759) (lf 16643981413) (lf 96217938927759) (lf 96217938927759)) (lf 106114751733905) (lf 123709622509781) (lf 3211591)) (node (lf 118207768879239) (lf 66524816023577) (lf 827491) (lf 102264245534736)) (node (lf 35736342749201) (lf 581699) (lf 1666395641519816754) (lf 136350046027806))) (node (node (node (lf 10134610055) (lf 138551351017536) (lf 10134610055) (lf 10134610055)) (lf 7315234829) (lf 120410953392339) (lf 3408159)) (node (lf 792713258540826760) (lf 102816485367955) (lf 1794139) (lf 3244381)) (node (lf 828746454143238280) (lf 9150449853405433594024) (lf 66528037642343) (lf 95667712540696)) (node (lf 811043) (lf 1876173) (lf 139104664576213) (lf 15033720928))) (node (node (node (lf 2885787659) (lf 16912449603) (lf 2885787659) (lf 2885787659)) (lf 3154468879) (lf 5973385237) (lf 3326251)) (node (lf 12013707411) (lf 7852171285) (lf 68725987057755) (lf 3342701)) (node (lf 50031738707979) (lf 35738222026805) (lf 15839346858) (lf 1335324)) (node (lf 1368103) (lf 598025) (lf 66528305946681) (lf 117659421818926))) (node (node (node (lf 42333143965709) (lf 133055537627226) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446957) (lf 1540278906820018198) (lf 3506491)) (node (lf 17044108140563) (lf 1396146674501730326) (lf 1008927827197329612) (lf 3539321)) (node (lf 1288047087694594070) (lf 864795044787683500) (lf 1974385) (lf 10603487262)) (node (lf 7046832169) (lf 1663115) (lf 1711436585662906428) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 1622158) (lf 3178773)) (node (node (lf 10671480971) (lf 16107044966) (lf 10671480971) (lf 10671480971)) (lf 7084346957107568115856) (lf 136904298930391) (lf 3162451)) (node (lf 118208171532423) (lf 136901614297269) (lf 1876195) (lf 117657408552976)) (node (lf 35736342732825) (lf 1630403) (lf 16443662515) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 14631329882) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 133605361377491) (lf 3522847)) (node (lf 1204243) (lf 133603213631667) (lf 1558295504352788506) (lf 3440993)) (node (lf 972878684850667656) (lf 1414163272303001626) (lf 136905372803273) (lf 10201096216)) (node (lf 1859747) (lf 56630687883271) (lf 139104933028021) (lf 16107462768))) (node (node (node (lf 2885902347) (lf 14362124374) (lf 2885902347) (lf 2885902347)) (lf 97318524510351) (lf 14832804051) (lf 3162419)) (node (lf 12013756563) (lf 16443154611) (lf 68725718605853) (lf 3359091)) (node (lf 102815008776331) (lf 68723570860077) (lf 16980517101) (lf 12885426204)) (node (lf 56628540203047) (lf 15638012103) (lf 1693419987324829752) (lf 15369355310))) (node (node (node (lf 1171471) (lf 15369764960) (lf 1171471) (lf 1171471)) (lf 91882494582086001678942224) (lf 14430036119) (lf 3408193)) (node (lf 30238650327059) (lf 828762948696850582) (lf 1135030266232471756) (lf 3391869)) (node (lf 87421577519247) (lf 35738222010417) (lf 925801) (lf 102265185058846)) (node (lf 12416524455) (lf 7315497035) (lf 139104127525053) (lf 131953610063926)))) (node (node (node (node (lf 2617319431) (lf 119859653066816) (lf 2617319431) (lf 2617319431)) (lf 6862972516324592599178) (lf 6510157841) (lf 3490073)) (node (node (lf 11745222791) (lf 133057014022256) (lf 11745222791) (lf 11745222791)) (lf 32439284441139) (lf 136904298930389) (lf 3490135)) (node (lf 1253401) (lf 101717107875993) (lf 7047274595) (lf 9664512016)) (node (lf 53330676293661) (lf 630857) (lf 2007157) (lf 12886237248))) (node (node (node (lf 40134926016521) (lf 835651) (lf 40134926016521) (lf 40134926016521)) (lf 15906349229) (lf 8929188018558074372242) (lf 3309861)) (node (lf 1812127763) (lf 8929043885775664726162) (lf 120410684874907) (lf 3162467)) (node (lf 50029859676187) (lf 103916399648923) (lf 1117024664621449384) (lf 123155503644696)) (node (lf 1482915) (lf 14430036103) (lf 2040051) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 133055269191766) (lf 10403029131) (lf 10403029131)) (lf 96768768688270) (lf 16443482325) (lf 3408183)) (node (lf 1220629) (lf 12685058197) (lf 105180088500219139439820828) (lf 3539315)) (node (lf 120409073868939) (lf 68723839311901) (lf 16980484269) (lf 14630469660)) (node (lf 96218610196615) (lf 15638012041) (lf 16712016057) (lf 136351119769646))) (node (node (node (lf 25840603750411) (lf 136354475212896) (lf 25840603750411) (lf 25840603750411)) (lf 106114751783081) (lf 53332287348809) (lf 3522881)) (node (lf 47832447049751) (lf 35737953558569) (lf 1585320401323098144) (lf 3539325)) (node (lf 87421510402190) (lf 1441187618644951072) (lf 132506990739632) (lf 117658348077086)) (node (lf 11879653513) (lf 630797) (lf 139104060407996) (lf 105565599039546))))) (node (node (node (node (node (lf 1138823) (lf 123157785346106) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 13758980237) (lf 3326211)) (node (node (lf 87420906365063) (lf 16108003440) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849681) (lf 66526963769417) (lf 3260741)) (node (lf 100615985504407) (lf 35737953542169) (lf 15101296856) (lf 10939924496)) (node (lf 18144022437905) (lf 12953551024) (lf 1990771) (lf 10604036126))) (node (node (node (lf 9597689991) (lf 131954281152576) (lf 9597689991) (lf 9597689991)) (lf 3288702989) (lf 50033618214931) (lf 3490077)) (node (node (lf 97316511015049) (lf 138555109113976) (lf 97316511015049) (lf 97316511015049)) (lf 92487031319405306755432466) (lf 136904298930329) (lf 3440987)) (node (lf 101715094462601) (lf 136902151184553) (lf 6913024071) (lf 10200776728)) (node (lf 319523) (lf 1745097) (lf 112434528969722038816768052) (lf 14630469667))) (node (node (node (lf 900812294115631238) (lf 16241942642) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288719399) (lf 7852433491) (lf 3457321)) (node (lf 5570453523) (lf 3825639445) (lf 1810525) (lf 3342697)) (node (lf 32437673615371) (lf 846779546229620890) (lf 15235375275) (lf 136349643374616)) (node (lf 1876141) (lf 7047028807) (lf 1761463) (lf 105564793733166))) (node (node (node (lf 11476885643) (lf 15369715802) (lf 11476885643) (lf 11476885643)) (lf 35737416622121) (lf 1540279456911474758) (lf 3359035)) (node (lf 117110136316053) (lf 30239992635415) (lf 139103053766861) (lf 3424633)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 925743) (lf 16241279004)) (node (lf 1384489) (lf 14698520779) (lf 68727329235005) (lf 13087719478)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 13624729743) (lf 3514795)) (node (node (lf 10671497359) (lf 16644874360) (lf 10671497359) (lf 10671497359)) (lf 132504104607913) (lf 136903762043093) (lf 3342663)) (node (lf 100615985488019) (lf 94300641405253634983526424) (lf 860261) (lf 105562780467216)) (node (lf 53328528793617) (lf 614467) (lf 1666395641519685682) (lf 138549069316126))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 118211795902611) (lf 3440927)) (node (lf 96766755192972) (lf 133603213615283) (lf 1558296054712647754) (lf 3318163)) (node (lf 972861642219094152) (lf 9150418326558640242840) (lf 66527500755017) (lf 100065759117336)) (node (lf 1368227) (lf 1876181) (lf 139104664576181) (lf 835619))) (node (node (node (lf 1812062219) (lf 16913031292) (lf 1812062219) (lf 1812062219)) (lf 3154436111) (lf 6241820693) (lf 3359023)) (node (lf 10403111059) (lf 12416622771) (lf 53332555816989) (lf 3211631)) (node (lf 85232590957988797898440714) (lf 35738222026797) (lf 15168258218) (lf 11677319196)) (node (lf 30239724216359) (lf 7047159881) (lf 1693419988130267224) (lf 119858445107246))) (node (node (node (lf 112711552868493) (lf 136354072559706) (lf 112711552868493) (lf 112711552868493)) (lf 35737416572945) (lf 14564384979) (lf 3522875)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 1135030266232520916) (lf 3187075)) (node (lf 1288047087694594062) (lf 1135011022429913260) (lf 7584194665) (lf 10940039198)) (node (lf 7046766601) (lf 14698504331) (lf 1711436585126035516) (lf 12214640694)))) (node (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (lf 12550791339) (lf 13557612686) (lf 3277077)) (node (node (lf 11745222795) (lf 16241279078) (lf 11745222795) (lf 11745222795)) (lf 8855234388183685070992) (lf 123709622509721) (lf 3359063)) (node (lf 118209782210711) (lf 106115288719529) (lf 1908965) (lf 119856431841296)) (node (lf 53328528777241) (lf 1663171) (lf 16309313747) (lf 12482723875))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 120410953375891) (lf 3178789)) (node (lf 1543675923) (lf 133603213598867) (lf 121510733439179) (lf 3490145)) (node (lf 972878684850651272) (lf 1414163272302936090) (lf 136905372803241) (lf 13087473688)) (node (lf 368681) (lf 12027736542807803314182) (lf 9298276040563618513076) (lf 16241279011))) (node (node (node (lf 5033385995) (lf 15369683030) (lf 5033385995) (lf 5033385995)) (lf 97318524477583) (lf 14832836821) (lf 3195187)) (node (lf 14161240211) (lf 12685090997) (lf 68725987057749) (lf 3391859)) (node (lf 120407194820747) (lf 68723570860061) (lf 16175177933) (lf 548892)) (node (lf 56628540137479) (lf 13490512009) (lf 16712114409) (lf 11677777966))) (node (node (node (lf 17043571204107) (lf 15033221216) (lf 17043571204107) (lf 17043571204107)) (lf 106114751783085) (lf 972895731106496662) (lf 3440961)) (node (lf 47830836371475) (lf 1515577) (lf 1843297) (lf 3416479)) (node (lf 10671571094) (lf 1441187618913452080) (lf 925745) (lf 105563719991326)) (node (lf 11342766217) (lf 5167996941) (lf 139104597410012) (lf 133053121708086)))) (node (node (node (node (lf 1543626759) (lf 123158187999296) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 7584096273) (lf 3522841)) (node (node (lf 11745353871) (lf 136355548954736) (lf 11745353871) (lf 11745353871)) (lf 32439284424723) (lf 123709622493337) (lf 3539287)) (node (lf 48932092846103) (lf 106115288703129) (lf 57731273482279) (lf 131951059927056)) (node (lf 35736342700049) (lf 11953940565911115726914) (lf 68727597867123) (lf 1335363))) (node (node (node (lf 84122371432583) (lf 1597542) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 8929206032956583854226) (lf 3326245)) (node (lf 3422740499) (lf 8929061900174174208146) (lf 120960977617098) (lf 3195235)) (node (lf 50029725442067) (lf 103916399583387) (lf 1117020815994978472) (lf 15369175064)) (node (lf 1417385) (lf 963880284776317062) (lf 2040023) (lf 16912449571))) (node (node (node (lf 13624254603) (lf 136353804124246) (lf 13624254603) (lf 13624254603)) (lf 96768768655502) (lf 14832803989) (lf 3424567)) (node (lf 15944596496403) (lf 16443220149) (lf 123709890978005) (lf 3309941)) (node (lf 837756402512576650) (lf 106115557187765) (lf 139104396091597) (lf 15033171996)) (node (lf 100616656707719) (lf 1663051) (lf 136905641238745) (lf 138550143057966))) (node (node (node (lf 25840603750407) (lf 138553498501216) (lf 25840603750407) (lf 25840603750407)) (lf 97318524493969) (lf 66526963769431) (lf 3547567)) (node (lf 87421443301523) (lf 35737953558553) (lf 15101296856) (lf 3383707)) (node (lf 18144022470681) (lf 106115557171377) (lf 132506990739632) (lf 119857371365406)) (node (lf 15637815465) (lf 7315628109) (lf 3162371) (lf 12482797626))))) (node (node (node (node (node (lf 1204359) (lf 12483076154) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 15906611405) (lf 3350935)) (node (node (lf 96216999387271) (lf 16241279077) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766673) (lf 66526963769369) (lf 3293509)) (node (lf 118208171548823) (lf 66524816023605) (lf 13060754226330580041762) (lf 95667175669776)) (node (lf 35736342749209) (lf 12953518256) (lf 64329148424243) (lf 131951999451166))) (node (node (node (lf 11208302727) (lf 133053792796736) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 102157552558725185994768402) (lf 3522845)) (node (lf 792713258540826760) (lf 102816619602099) (lf 136903761928345) (lf 3490139)) (node (lf 119307280507017) (lf 136902151184537) (lf 6912794663) (lf 86871619387416)) (node (lf 352291) (lf 1876169) (lf 112434676543674628493180980) (lf 14631067738))) (node (node (node (lf 900812294652502150) (lf 16643981379) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288719375) (lf 6241853525) (lf 3244331)) (node (lf 10134659219) (lf 7852204085) (lf 53332555817045) (lf 3244397)) (node (lf 50029859659787) (lf 102816283967642) (lf 15839543498) (lf 138548666662936)) (node (lf 1876149) (lf 729161) (lf 136355683942582) (lf 11677491246))) (node (node (node (lf 13624369291) (lf 14630568026) (lf 13624369291) (lf 13624369291)) (lf 35737416622097) (lf 1540279456911474710) (lf 3391803)) (node (lf 116560313360530) (lf 1396146674501828646) (lf 139103322218709) (lf 3449251)) (node (lf 1302559) (lf 139101174472885) (lf 843823) (lf 16643981340)) (node (lf 3288670247) (lf 1794251) (lf 1711436585663037532) (lf 117659958689846)))) (node (node (node (node (lf 1335435) (lf 133053390143546) (lf 1335435) (lf 1335435)) (lf 11745468587) (lf 1654982) (lf 3547567)) (node (node (lf 11745239183) (lf 16912449637) (lf 11745239183) (lf 11745239183)) (lf 132503030800529) (lf 119311441764505) (lf 3162443)) (node (lf 118208171532435) (lf 106115288719541) (lf 893029) (lf 9664225296)) (node (lf 53330676293663) (lf 680003) (lf 1666395090623021106) (lf 11678277678))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 133605361361107) (lf 3473695)) (node (lf 96766755192968) (lf 133602810945683) (lf 1558296054712647706) (lf 3375457)) (node (lf 972878684850667668) (lf 1531963) (lf 66527500754985) (lf 102264782405656)) (node (lf 1400995) (lf 1026937276964864194) (lf 134706483601589) (lf 1335398))) (node (node (node (lf 2885804043) (lf 119861129461846) (lf 2885804043) (lf 2885804043)) (lf 11142049619144025096206) (lf 7852433429) (lf 3457327)) (node (lf 12013723795) (lf 12685058227) (lf 68725718605909) (lf 3285391)) (node (lf 102815008776339) (lf 35738222026781) (lf 1941613) (lf 12214255644)) (node (lf 56628540153895) (lf 7047028745) (lf 1693419988130267192) (lf 123156980039726))) (node (node (node (lf 918828891648401546) (lf 138553095848026) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446953) (lf 14564384967) (lf 3350935)) (node (lf 47830836387863) (lf 12416639155) (lf 1135030266232520908) (lf 3219847)) (node (lf 1288047087694561294) (lf 1135012671898681516) (lf 925805) (lf 95668115193886)) (node (lf 89464347826477860678582280) (lf 630859) (lf 139104664527037) (lf 15369420854)))) (node (node (node (node (lf 873787397950750854) (lf 13087801408) (lf 873787397950750854) (lf 873787397950750854)) (lf 11745452171) (lf 6510190609) (lf 3375385)) (node (node (lf 96217938911367) (lf 16643981414) (lf 96217938911367) (lf 96217938911367)) (lf 8855301943827363070096) (lf 136903762043081) (lf 3408215)) (node (lf 7896026202252887867526) (lf 106115288719513) (lf 1941733) (lf 123154966773776)) (node (lf 35736342732817) (lf 1728707) (lf 16309313715) (lf 12483584058))) (node (node (node (lf 7305658333200028598407) (lf 15033983072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 133605361344659) (lf 3195173)) (node (lf 1812111379) (lf 6863008549520194945170) (lf 121510733439131) (lf 3514795)) (node (lf 1269787) (lf 1414162721943142426) (lf 132506789159081) (lf 117657945423896)) (node (lf 10773348927599370633250) (lf 14430052551) (lf 9150688575524852891828) (lf 16241680498))) (node (node (node (lf 5033517067) (lf 14362132566) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 16443449557) (lf 3309875)) (node (lf 14161436819) (lf 12416622741) (lf 68725987057741) (lf 3424627)) (node (lf 120409073901723) (lf 68723839311925) (lf 16175177901) (lf 1597468)) (node (lf 88859811084653856798556166) (lf 15638143177) (lf 16712114361) (lf 131953073193006))) (node (node (node (lf 17043571204103) (lf 131956428636256) (lf 17043571204103) (lf 17043571204103)) (lf 97318524526737) (lf 1777753) (lf 3473729)) (node (lf 30238650327047) (lf 35737953558581) (lf 6510321753) (lf 3441021)) (node (lf 10671571086) (lf 1441187618913452064) (lf 132507057856689) (lf 10603749406)) (node (lf 15637749927) (lf 761933) (lf 139104597409980) (lf 136351656640566)))) (node (node (node (node (lf 2617368583) (lf 12885729344) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 1728595) (lf 3244315)) (node (node (lf 6420178585566483398790) (lf 138554572243056) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225878470707) (lf 136903762026649) (lf 3211609)) (node (lf 48932092911641) (lf 136902151184565) (lf 7047274567) (lf 133050571571216)) (node (lf 53328528744465) (lf 1646787) (lf 66528306159701) (lf 1597603))) (node (node (node (lf 92919001325703) (lf 16107044931) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 1744981) (lf 3211559)) (node (lf 5570224147) (lf 1482805) (lf 120960977617050) (lf 3309923)) (node (lf 50031738724379) (lf 103366643826858) (lf 15906660555) (lf 10201382936)) (node (lf 1482921) (lf 1646665) (lf 2039991) (lf 16912769148))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 16443416725) (lf 3506487)) (node (lf 46731190542357) (lf 16443154581) (lf 123709890977997) (lf 3252619)) (node (lf 981871590588432522) (lf 106115557187757) (lf 139104396091565) (lf 1875996)) (node (lf 100617059360903) (lf 1486229663507824650) (lf 1121530463204868280) (lf 102266795671606))) (node (node (node (lf 87420906365067) (lf 835685) (lf 87420906365067) (lf 87420906365067)) (lf 132503030849705) (lf 53332287348761) (lf 3178821)) (node (lf 100615582834835) (lf 66524816023607) (lf 15101296856) (lf 83572547584016)) (node (lf 18144022470673) (lf 106115490054320) (lf 16175169712) (lf 123155906297886)) (node (lf 12416524425) (lf 7315496973) (lf 3187075) (lf 13087752250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15943ea808f0e35 0x15943ea48a78ac6 0x159c3eb48a99126 0x18a2454c8a90ac6) (w 0x22b633888ab8dfa 0x18420848af82d6 0x22ce243873e9163 0xde245ac6fd0ce1)) (q (w 0x5aa45bc16b115a 0x23c20848b98292 0x19ee307867a9177 0x22ce44b88b310e9) (w 0x18c41bd860d0cf1 0x22fe37386e4917b 0xdec2e788c18cea 0x23160a488049187))) (q (q (w 0x1932463c499075d 0x1b9c359464d8dfa 0x1732465c6e51193 0x52440548cd8a56) (w 0x22ac35748cf90ce 0x234e37e86ae91a3 0x1abc332c6fd0cc9 0x107438d48d5866a)) (q (w 0x107438148d79126 0x1ab431d48d98f0e 0xe7446dc1b70d0e 0x1744460837a91bb) (w 0x23861f384bc91bf 0x238e1ca83990a8d 0x1042472c3b1081d 0xf8c20848e780be)))) (q (q (q (w 0x18ce307863291d3 0x97a475c0890825 0x4dc1a148ed842a 0x21a4266876291df) (w 0x23ce2ba837a91e3 0x23d632786d10c5d 0x63c47bc0fb1171 0x23ee1a7876291f3)) (q (w 0x5da47ec3b10825 0x1dca47fc179019a 0x104a480c76f042a 0x1cc47e4903811a) (w 0x241e0818178920b 0x63c484c14902d9 0x63c0c587169217 0x6c415a8016921b))) (q (q (w 0x194e3768652921f 0xa8e0db82a30c6a 0xb9a08ac11502f5 0xf4c29e491185fe) (w 0x24561a883749227 0x245e0c480ed02dd 0x17da48cc2cd056d 0x19c248dc22f0462)) (q (w 0xddc198891d8cca 0x5ba48fc18f06a2 0x138441549218c5a 0x15e2491c81b103a) (w 0x138428049258aa6 0x24a62a98546924f 0x24ae1bc88ad02dd 0x140a496c31d0391))))) (q (q (q (q (w 0x1bd4358492f8946 0x129428149318de6 0x24d608381789267 0x5da49bc10702e9) (w 0x1e8c00b4939813a 0x24f6048893b905e 0x1bc249fc09d0f81 0x1adc35a49418c22)) (q (w 0xe1a4a2c6791287 0x182432e4947851a 0x18a24a5c2eb1293 0x1bd4339494d9282) (w 0x25461bc894f8de6 0x1abc4a9c6fd0d41 0x255e306866a92ab 0x18ac333c6f50ccd))) (q (q (w 0x255e4ab86a692b3 0x1e9e41987a7002d 0x5a419c9530de1 0x5a4adc7bf109a) (w 0x5a3cdc8170f36 0x5a3d5c7ab106e 0xdb23cbc7ff0f2e 0x25761c183870466)) (q (w 0x12741d784e90a01 0xeba4afc5030946 0xe124b0c4e909ce 0x258e1b485fb046e) (w 0x231a496c3231259 0x2743e648c7891e 0x182e305864e92cb 0x1f3a327c0930f55)))) (q (q (q (w 0x540ae4967813a 0xe5c25e415d8022 0x1bf432c4969872a 0x25b646085d092d7) (w 0xbac4b7c96b0ce1 0x25ce306865e92e3 0x17d24bac63105d6 0x1a624bbc5170a32)) (q (w 0x25ee31689798dce 0x1bf434a497d88d2 0x18b24bfc6e10d2b 0x33408c49819292) (w 0x1f943c980168233 0xc5c082812a8f27 0xda413a83849307 0x1f9c17f885c930b))) (q (q (w 0x13941d749879032 0x1f9c23e87f69313 0x1bd4379498b8fd6 0x18363068630931b) (w 0x1fac40e82ff10f5 0x198c37786368c63 0x9ec0e44663836e 0x21543d187cb06ba)) (q (w 0x5da4c7c2331002 0x96a4c8c1530126 0x1e8c0e44993813a 0x19fc1ce47a390aa) (w 0x145c28c85f6932b 0x22443df81c8932f 0x6dc303863c8f7f 0xe7416288da8c0f)))))) (q (q (q (q (q (w 0x84c04a825e858b 0x236e07e81748c7b 0xd841a04999829e 0x2676032833e9337) (w 0x1e6a4cfc94506f1 0x85412c49a18126 0x54c048817a9347 0x269e10a854a934b)) (q (w 0xe024d4c09d02f5 0x199c32d49ab8506 0x26be0a88174935b 0x1a5c4d8c6f50d45) (w 0x104a4dac4af1367 0x108c25749b7876e 0x26ee4b085009373 0x197632e86e71241))) (q (q (w 0x27420884010a01 0xda414483849243 0x26fe22e80e6937b 0x18c04f49c185b6) (w 0xef24e1c413081e 0x10041d749c58726 0x271e280840f072a 0x21024e4c97d02dd)) (q (w 0x27024e5c83d0ac6 0x4d409984ff018e 0xb6c06480e6818f 0x260c063817508b2) (w 0x31e18b8383020a 0x22544c1c42310cd 0xd441a787689383 0x202c1a78760939b)))) (q (q (q (w 0x1d941a7880e939f 0x1d341ad87dc93a3 0x275645e816e93a7 0xc3644586630619) (w 0x198e3c787c9002d 0x7824dfc0c9137d 0x4e43b041e1835a 0xcfa4ebc80b0f0a)) (q (w 0x16024ecc35d054e 0x19c2a549db87ae 0x1f2c23e87da93bb 0x21f4269886093bf) (w 0x8ec2a549e18eba 0x14a42c049e3845e 0x6f40e1832c93cb 0x27a6133837a93cf))) (q (q (w 0x1b4a36bc6e70dad 0x8042c049eb8dfa 0x27be1dd841293db 0x27c61c98395081d) (w 0x17ac4f9c94f06ed 0x1034463847493eb 0x10d408084c307c2 0x27e637a865a93ef)) (q (w 0x11c620784710985 0xdb2369c9410da5 0x107442c494185aa 0x17ac30486f693f7) (w 0x170444d46098dca 0x170444a46e590b2 0xcc20949fd90ae 0xb3416a834093ff))))) (q (q (q (q (w 0x179c4c686e29403 0x24741994a038b9e 0x281e37685fc940b 0x17422cfc59f0ba1) (w 0x16743c54a09890e 0x1b5637a86d49417 0x15e2506c2610afd 0x11640734a0f8a9e)) (q (w 0x11661ec804481cf 0x225c508c5bd10ad 0x282e505878c9427 0x216a50ac5350b01) (w 0x217250bc5bb0b7a 0x286650b88a10b82 0x286e3f385c310b5 0x286c2e285c10fe9))) (q (q (w 0x17fc2fe80029437 0x17fe1f484108bfb 0x163250ec0350825 0x5443d54a1f8b3a) (w 0x288e50e825e9443 0x97a512c45309e5 0x1d12513c1ad035e 0xcd2514c2fd05fe)) (q (w 0xdb41c04a2b923a 0x28b60de81bf051a 0x28be3e082ff0f89 0x17aa307c60f0cd9) (w 0xc0c504466d8b3a 0x28c604e84109413 0x28ce0d985130a11 0x5e251ac6650de1)))) (q (q (q (w 0x13642f34a378132 0x194033854c9473 0x28f61f384149477 0x11c251fc3e70821) (w 0x18c2a6447187ce 0xbfc1bd4a4180c2 0x291646585d29487 0x162a523c5530a91)) (q (w 0x81c12f4a498b36 0xd412e4a4b8396 0x17ec22d84ea949b 0x294610a825a949f) (w 0xb9a527ca4f0bed 0x154c2fa4a53935a 0x295e20e878694ab 0x1f9a52cc2ff0ee9))) (q (q (w 0x1c4a52dc5bf0b7a 0xbfc42449fb93f6 0xa7c2c74a5d902e 0x194030817694bf) (w 0x298e20e871294c3 0x1422532c5bb0a11 0x138c4c44a678b86 0x56421a84c29313)) (q (w 0x29ae1db840e94d3 0xddc4b7c96f05d1 0x231c080847494db 0x8cc12d4a6f802a) (w 0x7c412d4a71845e 0x7c401881e294e7 0xcca53ac25b04be 0x107444d4a77853e))))))) (q (q (q (q (q (q (w 0x29ee22d85fa94f3 0x29f61ca83970985 0x19fc349c6ed0d25 0x2a06376868e94ff) (w 0x198a541c4e109f9 0x544542c099013a 0x5e40ba805f12ca 0x241e04c890692cb)) (q (w 0x2c2543c5290ba5 0xd842fc4a8987b2 0xf541e982049517 0x2a361818828840b) (w 0xeba547c4330985 0xd543a94a9189be 0x2a5622a83ae9527 0x14f24d0c0991341))) (q (q (w 0x2a5e2bc857f03fa 0xeba54cc457075d 0xeba245c48b0922 0xf441d74a9b8942) (w 0x27e64fc86a2953b 0x1a5a26ec4dd1521 0x12042e84a918dea 0x2a8604e8414953f)) (q (w 0x1ca639a8729002d 0x2a8e1c382d50709 0xa560df81c3052a 0x184630886f10bd9) (w 0x2b414580470151 0x281c33f4aa580fe 0x16e2503c39d0006 0xcb2553c5f105ba)))) (q (q (q (w 0x2aa61c2838303f2 0x140a555c07f02ed 0x2ab61d183a90952 0xd1a557c0cd02f1) (w 0x115c2fa4ab18566 0x213c09f87589567 0x70402183ae956b 0x267e4cf84fa8087)) (q (w 0x13b627683a909dd 0x2372277c3e7081d 0xc2422783ff0456 0x5942f585ed060e) (w 0x1884378837702c6 0x234427d46218ce2 0x2ae6077816a956f 0x5b255dc6f50c55))) (q (q (w 0x17042844abd92b2 0x12bc4fc82e88a13 0x18824fcc423053e 0x18860c0835b0276) (w 0xba255fc9590669 0xd6c1bb465d8cba 0x25b64b683769583 0x184625686110d41)) (q (w 0x1a8a561c28d0af5 0x12c445c86a39576 0x1a3c1ef4abb8292 0x19fe1ce867f0dda) (w 0xeba347c3ef00a2 0x2792562c4a3093a 0xdec2e989e584c2 0x126c54d4ac78616))))) (q (q (q (q (w 0xb4c16e833e9537 0x2b2e09c816a9593 0x2b3637f817f0e49 0x2c40568025008d) (w 0x2b4626584b0959f 0x239a539ca7304bd 0x255427d4ad380ce 0x1b6256bc4af15ab)) (q (w 0x2b6635385890d6e 0xf7c302866f0d21 0x15642a34adb8006 0x153256fc3e315bb) (w 0x25cc34d4ae187d6 0x2b8e4c082e892e7 0x154c3ee4ae582d6 0x1a6446484fa95cf))) (q (q (w 0x119c4bd816e9193 0x25f64be816a95d3 0x6543a64aeb81f6 0x2ac610c8ab095db) (w 0x782577c28b070d 0x2b9c4544af183e2 0x1abc27d84cb15cf 0x1f0c45c86290dfa)) (q (w 0x13343a646298ede 0x2bd6072813095e7 0x11a2344c6890739 0x1d32548c6f31522) (w 0x6243144af786aa 0x13f43e746298ede 0x173c29082ea95f3 0x13ec469865895f7)))) (q (q (q (w 0x24c0bd48d385d2 0x2bfe4a785ec95fb 0x1f14517818f11a5 0x24c42f348d38f82) (w 0x17041de840e9603 0x1adc34d4b038f92 0x2c1e4968386960b 0x2c261998a350bd9)) (q (w 0x160409a81fb0391 0xbd4294872b0aae 0x17442e68a090fae 0x1bcc37a86e3119a) (w 0x1f4c3c784cb0bce 0x115c2d7859b0a9e 0x2be42d587dd08be 0x1f6c2e187c10faa))) (q (q (w 0x116c22b87cd0b76 0x117c4ef8af888bf 0x16ec2e0845708b6 0x16be33d8ac088bf) (w 0x24b44a347d78d72 0x5d43b780fb11a6 0x33c45485570392 0x1e3c00b80d3055e)) (q (w 0xa643e087c90fa6 0x5d431448d38996 0x34c067872b01e2 0xfac00b890f11a6) (w 0x170c3e087c90f1e 0x1f342dd87db0f96 0x14fc22f85990b82 0x18a65818ae70f9e)))))) (q (q (q (q (q (w 0x1402330c67d0cc1 0x4fc58448d388aa 0x1184262874d06aa 0x243c06587c311a6) (w 0x1f243c783eb002e 0x18a457385990532 0x14fc22f87cd0a9e 0x140c3e744619606)) (q (w 0x1704230847713be 0x118658183e70b76 0x18a6208802f081d 0x117a469c3550665) (w 0x118222fc45b11c2 0xd24477492d8c52 0x1be435085ed15a2 0x1ad435786b70dfa))) (q (q (w 0x23be10083868d6b 0x1caa573c28d0b02 0x684581c76f120e 0x13ec57387c5031e) (w 0x1e3c15681c90d6a 0x16ec4ef87cd0fa6 0x148448846b58b82 0x1bd4371865b0ba6)) (q (w 0x28bc1a885ed0de6 0x246416783830f8a 0x1f7435a87c3056e 0x2bcc45485530aae) (w 0x14fc2a185990532 0x1f3c4ef892d07ba 0x1c3ea854f0f1e 0x16ec3ed85c30f82)))) (q (q (q (w 0x17043e6846108be 0x174c28f84688cb7 0x1bf435b86e10d36 0x28bc17486590cbe) (w 0x19663e080fb15ce 0x1a6e209803302f1 0x196435ac76f150a 0x1f4c3c782ad0392)) (q (w 0x1f2c2e18007000a 0xa642dd87db0b82 0x28bc4b789148cb3 0x1f0407d83830f8a) (w 0x14f42c082610d6a 0xadc48c81bf059e 0x155c3ee86590f86 0x1f4c3c788a90aa6))) (q (q (w 0x170c00380050faa 0x17042dd87db0f96 0x11dc28146598532 0x14fc2cc86590d6b) (w 0x118422f865b125a 0x118623b84fc88bf 0x24b232cc28d0701 0x1dba22fc45f07ce)) (q (w 0xef232dc707011a 0x5b2371c40f0c52 0x155445446f391a2 0x1f4c3e4845f075e) (w 0x1bf607d816a88bf 0x1b7248cc40709f9 0xe742d386870d5a 0x1cac1488b06925b))))) (q (q (q (q (w 0x6340c487c50e0e 0x25be3e9878f031e 0x1acc583c97908cd 0x1a0e341839c9613) (w 0x1052585c2dd0681 0x5c1f5854d00c2 0xf7437143bd877a 0x1a6437386a5095a)) (q (w 0x3c407d8b028d33 0x1e3c1de869908ce 0x132c3e587c10f92 0x114c3e68af913be) (w 0xebc218842f08a2 0x22a42a985550fba 0x170c2e085bb0b2a 0x1f243e9845f083e))) (q (q (w 0x10be458854a877b 0x10c610383dd0a95 0xebc22fc3e30dc5 0xf9426f84bc8d33) (w 0x2be60a484b08f1f 0x196a343c6870739 0x1d3232dc18f0346 0x8b42bf4b038336)) (q (w 0x29fe53f839c961b 0x6343e282910e0d 0x1adc3534b0f831e 0x2c460ad84c28d4f) (w 0x1a82586cb0d0a95 0x2a5c45446a1916a 0x1f5e3eb84fa916b 0xdda217c3eb085d)))) (q (q (q (w 0x2c562e98b139182 0x16ae2d584e70be9 0x1f7258bc7d31169 0x11542814b198bea) (w 0x2c5a58ec5011637 0x86a1dec5bb077a 0x13f219cc339045e 0x173258bc45708b6)) (q (w 0x28d42f54b1f8a52 0x2c8e1cc8a329643 0xaf2519c3931465 0xe5c21c42bd8362) (w 0x16de28c85b68873 0x10f215dc1b10575 0x6bc10d443d872e 0xe5e1cb843a8437))) (q (q (w 0x244a0f1c1ad03c5 0x14642da443b8a2a 0xae60d882b88b6b 0x16e215bc1b1056d) (w 0x145429d45b98a32 0x158628b85608a77 0x2a1229ec5150a79 0x6cc53249138126)) (q (w 0x299e0d98a6694cb 0x1422542c45b154d 0x6c419c45098366 0x8260d382088673) (w 0x169a298c50d0a61 0xe341ef45a78a22 0x82e0d3820a87bf 0xa922d2c5110b49)))))))) (q (q (q (q (q (q (q (w 0x143c2a842a58352 0x109e1c784268aa3 0x75a214c38f0851 0xe2c1da41a5834a) (w 0xed60d5850683af 0x17fa283ca2714e9 0x6a415145ff8126 0xc363dc830c8547)) (q (w 0x27da513c38d15b5 0xe8c4e349f794fa 0x180e301800294eb 0xa302c6050005) (w 0x18d40db40038c02 0x18d631b81b68c03 0x6da31bc639036d 0x19140f741b78c76))) (q (q (w 0x7be32181ee8c73 0xe7231dc6810739 0x1b342b4439d8d0a 0x188e37a86228ad3) (w 0x7ba30cc6e70c31 0x1b4431c41ef8dce 0x186e35b861a8c73 0x1872312c6b70c49)) (q (w 0x19f4313461d8cfa 0x190e37686ba8c4f 0x1952322c6ef0d79 0x1bbc31a46558dde) (w 0x18ee377863a8c6b 0x18da001c6df0005 0x1b7c34146378dbe 0xe76367839c8cfb)))) (q (q (q (w 0x1a1a301c6ad0c05 0x19bc32046818d5a 0x192e337864a8c83 0x5a302c66f0c09) (w 0x6ec00b41ad835a 0x6ce0d980168377 0x5a0d7c1af002d 0x6e400b41b18362)) (q (w 0x19be3ce80168373 0x5a341c76d002d 0x1edc00b46858f5e 0x1ab63d980168d0f) (w 0x5a35bc74b002d 0x1c1400b46bb8f76 0x2600481c8802f 0x722007c00f0391))) (q (q (w 0x1e7c0e440138026 0x142c1c883b48393 0x10ee0fb843a876b 0x299a35ec39914c9) (w 0x146454246cd8732 0x14261cc85088d9f 0x19ba0d9c3990365 0x20e40e4466f8712)) (q (w 0x1a0e3bc86828393 0x1a1a342c83d0d09 0x21043564687908a 0x1ade3ab86b68d5b) (w 0x5a35dc8490d75 0xeac53a40178e22 0x1b7e09f88d28da3 0x1b9e00780090361))))) (q (q (q (q (w 0x15fa376c34f06ed 0x14bc46e46ef880e 0x19ec1bc452d8a5a 0x1c16351816c8deb) (w 0x119a32bc6030cad 0x1b8a3a5c5d112fe 0x4ec37e43e187c2 0x1e762ae8a968edb)) (q (w 0x181a3cfc16d0edd 0x20cc25847af86b2 0x134c09f85ed0f67 0x25340b647b786aa) (w 0x9841bc47bb8bda 0xdec46085d291a7 0x15e4130852911bb 0x24331494d8afe))) (q (q (w 0xa244bfc00f0026 0xe0c1c28323063a 0x1c0b04a658fa6 0x1aa413086f494cf) (w 0x1bd6258854f0afe 0x29d63168481160d 0x12ba542c54f0bcd 0x26cc2334aa79066)) (q (w 0x108c24080ef095e 0x1f4c58d83ae95b7 0x3c43a54b078f92 0x2c6e17a83828e97) (w 0x1f4c18f832512fd 0x2c9e35184ae964b 0xd5409f8aa70bd5 0x1b7c2c384ae954f)))) (q (q (q (w 0x22b41bb4b298bd6 0x2cb614f8ae49657 0x134c1ad89510bd5 0x2cbe0cb89518b3a) (w 0x1534598c2310ac1 0x3bc53a4b338a8e 0x2cd6078846694eb 0x140259bc02d0359)) (q (w 0xc0c3a54b07960e 0x182630485d08e97 0x2ce62ce84d306b6 0x1b2259dc0ef08cd) (w 0x162259ec5510d02 0x2d062328b3f8a4a 0x198a5a1c08502f1 0x12ee25d8ad30c52))) (q (q (w 0x2d1617485870ba1 0x23825a3c1851571 0x42c3314b4988a2 0x7f44774b4b94de) (w 0x2d361f98a2691df 0xe0a553c4d3154d 0x5443314b4f8692 0xd7c1c24b5182aa)) (q (w 0x4dc2604b538512 0x16c62d885f496ab 0x2ca2599c3e71665 0x12ba594c4d3027e) (w 0x2c625abc13b09a6 0x17ea58cc59b0b3a 0xb742db4b5985ba 0x2b6656c84ac96b7)))))) (q (q (q (q (q (w 0x2d6e2fa8b5b0bf5 0x25fa5aec4010a8d 0x66c4cf497f8fa6 0x10a653f842896bf) (w 0xd9c1c3832312fd 0x2d8e11985fa96c3 0x11545594b658afe 0x2c0c53287c49567)) (q (w 0x17ac114855096cf 0x1b1c2a84b698bce 0x179c2948a0e8d8f 0x1c142584a0f8b9a) (w 0x25bc3b747058276 0x2db6148838496d7 0x16025b7c3d30af1 0xb1c2d34b718522))) (q (q (w 0x29922d3c5cd0ba6 0x1f14383829116c2 0x2bb4395819b0332 0x1624062842696c3) (w 0xf942a340c58b16 0xa441c344278aaa 0x2dd620280a896e7 0x13ea5bbc55316dd)) (q (w 0x2dee2f58b799262 0xddc5bec94509f5 0x1a043648b6896ff 0x29fe53f80c496d3) (w 0x17ec19e822f0435 0x2d2c23a4b81897e 0x1f245c0898916de 0x12d45ad4b4b8fa6)))) (q (q (q (w 0xf941f68b4b0856 0x154c59185470a92 0x2d2e1b083428857 0x2d7a584cb0909f5) (w 0x14dc2bc4b81869e 0xb3c15d4b83952e 0x2e1e1a38b858686 0x198a5c4c3d71249)) (q (w 0xe5a080c10b0202 0x1e3c085c4c101aa 0x2e2e1d484df07ca 0x15e2310c4d30c41) (w 0x8442b04b8d950a 0x283a5c7c54d0a8e 0x1622507c98d117e 0x2e242814b91876a))) (q (q (w 0x1cac1938b729727 0x6640ca87c50e0e 0x101c5984b958336 0x822598c5470a9a) (w 0x2e6631b8b978c8e 0x15e25cdc9310bd9 0x15542a34b9d8aaa 0x125c24683ae973f)) (q (w 0x129c24f83ae891b 0x127e09c8334892f 0xdda085c10b0979 0xd441bc44a786a2) (w 0xf961f28adc9743 0x2b762ad83650bf5 0xaea31fc63f0349 0x2e8e19f834301a6))))) (q (q (q (q (w 0x155c4bf81f90b01 0x14a44924ba58af2 0x2ea61168292974f 0x2eae1d283a9160d) (w 0x267a5d6c3dd0965 0xd343004baf86a2 0xf744a984ac9763 0x2ed611d85f89767)) (q (w 0x2d525dbc0ed02d5 0x1bc45c64b55898a 0x157c2fb4b8d8996 0x2eee1ee88e49773) (w 0xd545944bbd88ca 0x2efe04681769653 0x12b25e0c3dd081d 0x1a544a984651776))) (q (q (w 0x2cc41d4810a9777 0x2e543a64bc39666 0x2eec35784fb172b 0x1f2c21188a908ee) (w 0x103c1e886e2978b 0x2f143e683e7178f 0x1f643e787c90b7a 0x1a341cd81d6978b)) (q (w 0x15405d8605144e 0x119425684af0042 0x2d443cf40bb88ce 0x119420f84c3026e) (w 0x104431483b100e6 0x8c410d439b881e 0x2d4602b83368f3f 0x9ce13986350ca1)))) (q (q (q (w 0x194604480830cc5 0x151a540ca8107bd 0xfbc33f4bc99646 0x12bc23d847900aa) (w 0x1564a98bbb095a 0x2cd25e5c55b0bed 0x16c41d74b3588fe 0xf9c5e145b19312)) (q (w 0x53c1698b0a9787 0xa3404f85df12fe 0x2c2e3318b71164a 0x179c17a859b0bbd) (w 0x15433886f106f6 0x86c1308b0b0f8a 0x153c2ab80610b02 0x153420886290a66))) (q (q (w 0x1f443e486e30a8e 0x25fa02ac7cb0f8e 0x86c1ae857903fa 0x153c2a4857f045e) (w 0x2c2e53283490bda 0x2da413085e306f1 0x15ac2a783f90afe 0xcc01481308bc7)) (q (w 0x274c3084b25938a 0x11e458587c50bc6 0x2cd427d872b08f6 0x19ec4bc86b10de2) (w 0x1aa435289b112a6 0x1541ee83eb095a 0x1f4c35e87c70fa2 0x22a421185bf0f82))))))) (q (q (q (q (q (q (w 0x1563ee85bd0f96 0x17dc10d836312fd 0x175429a83eb1236 0x154c49285470a92) (w 0x1af44548b9500aa 0x17cc27940558fa6 0x56426180d70682 0x184331810b0436)) (q (w 0x104431483a3074a 0x151c11887c90dc6 0x1af42de83e70a9a 0x2f1402a87cd0fa6) (w 0x1c1a02ac7cf0fb2 0x75a279c74d0332 0x8623384650042 0x178e1d7855916b5))) (q (q (w 0x2e3205dc4230175 0x283c3594707963e 0x274e27d891b8d62 0x283e2f383f916d1) (w 0xfac585c8b10a99 0x1c1e3708706963f 0x1c1c34a89eb1681 0x2e425a0c4230b3a)) (q (w 0x1c1c2b489eb0c8a 0x108c2b5859d1682 0x19161ee8bc88ad3 0x2e7a5a4c4551691) (w 0x29a43314b8d87c6 0x8c458f86290436 0x2e461f385470a9a 0x238426080d50975)))) (q (q (q (w 0x38c06c44bb87ce 0x232e46584fa972b 0x25fa345c63b0d15 0x2e443e64b9f86ce) (w 0x2e7e1b48b9e978b 0x2a5c5e6c3a509d5 0x16743ee855314aa 0x1f6c3e985cd0b36)) (q (w 0x1f742ce891a979f 0x22fc5e78529124a 0x13ca48dc7db0d66 0x22fc5e7852916e2) (w 0x1f742ce85eb0dee 0x2d9c5738349173e 0x2bb4581872b0f8a 0x1f3c5c8891b09f6))) (q (q (w 0x1f4c2848b8d0fb6 0x2a1654287dc9237 0x1f6402a891b1151 0x9ac13786069237) (w 0x1bc4507426b86f6 0x9be2b587c70fa2 0x11d4303c3b7152d 0x1f3408084ad083e)) (q (w 0xfcc2a383e707d6 0x1f4c2f38b690a9e 0x16742b587c70fa2 0x1a3c0b64b698fb6) (w 0x244a347c13b15a2 0x5e40ba812f0192 0x2e7e0c1868e9723 0x2e7c3b781071721))))) (q (q (q (q (w 0x1f1c3e882f50e9a 0x1dbc347874c9723 0x198c07180d9029e 0x3663e387d1163e) (w 0xd741af8ae712fd 0x3645818b670f8a 0x1f0c1db83bb075e 0x107c14c829f08ea)) (q (w 0x146c07485890b16 0x1f245c885cf15f6 0x2e343ea85c50f82 0x25ac45587d30a12) (w 0x167413789eb12a6 0x2da437b88bf178a 0x1f742ce826f12a6 0x3663e985090fb6))) (q (q (w 0x1f0c5178361149d 0x163428d829f0b9e 0x1f542e287c115b2 0x12b435288bf0dae) (w 0x114c27540e38f9a 0x11d420f80e31632 0xf741f581010c0e 0x3642a9842b0a8e)) (q (w 0x1cac241848508ee 0x246c4548b8d090e 0x1f3c3ec80550fb6 0x5ba06cc7d30a12) (w 0x108c5dd40e381f6 0x249454285788203 0x1b8437885cd0a52 0x153c1f38bc884df)))) (q (q (q (w 0x26342b485e70f9a 0x1f72215c7d90d62 0x1734294842b124a 0x2daa215c6b3117e) (w 0x299407489e312ca 0x196c1d887c508d2 0x2bb4208840f0e56 0x4042b4c7cd07ce)) (q (w 0x9bc34a842b09f6 0x1914256426f8fb2 0xe6a215c9530846 0x10ac3e683e70ad2) (w 0x1ae435786330d2a 0x1d321cdc5530fb2 0x13ec2bf823316c2 0x1f742a985f70736))) (q (q (w 0x22a4137859b0b3a 0x277c3e587d90fb6 0x1563e7805501b2 0x169206cc3190705) (w 0x5ba137c6810dba 0x2a521cdc469120a 0x28bc1bd442b8802 0xb24224826e8ad3)) (q (w 0xb261f5841084df 0x9be2f6826f0bcd 0x112621b81590985 0xeba22fc3a308bd) (w 0x16962a98b891566 0xe12303c06702ed 0x1916144857f0476 0x5c215ac2b5068d)))))) (q (q (q (q (q (w 0x1a3e0a484b10d46 0x4d23e8c5530afd 0xc0c3958a6505b6 0xf6c4bf85d305ea) (w 0xa34144852907ae 0x1f0a3eac57f0af2 0x17b41a4834315ee 0x1f123e1c54f0a86)) (q (w 0x15fc3ea82610ad2 0x1f3456881370f86 0x1f0420783dd07ce 0x1f6c3ee88a9077a) (w 0x254c35c867b0b86 0x22fc358898d0d5e 0x17044ef84fb0d66 0x15a63e780550b76))) (q (q (w 0x4cc09682d71749 0x11a407480f10e56 0xec41e983d507a2 0x13ec35786950ad2) (w 0x277c45483bd0f82 0x170c2e087cb0b76 0x13ca16bc7cf00aa 0x196c3e2857f0522)) (q (w 0x1dbc04684f28ad3 0x13ce2b4855712de 0x198c58788ff0edd 0xf4c1dc83eb0b02) (w 0xb5c27984130822 0x1f3c02a88a9077a 0x174c3ea8a2e85af 0x14a427d86b3117e)))) (q (q (q (w 0x2dbc20985790ad2 0x170c3e08553077a 0x16ec3ed85c113be 0x1f3c02a82d71152) (w 0x1a544a980ba80ab 0x151a16bc4fb0d5e 0x1a0436e44f38a9e 0x18cc34a839a8ad3)) (q (w 0x196e05280448737 0x12ee02a84c50975 0x198e1a8829f14d9 0x151c2a483eb0435) (w 0x1f3c57987cc8dbb 0x15745ad405580aa 0x12ec02a47c38752 0x12ee1dc841280ab))) (q (q (w 0x11923eac42308cd 0x16744b647dd8846 0x3bc2118ae8920b 0x25be08681749237) (w 0x277e25689b308d5 0x1f4c02a84931169 0xe8c20084070dc6 0x2eac281850109e2)) (q (w 0xcd245ac7c900aa 0x2c8c21349e392ae 0x1f4c02a848b1152 0x13ba517c5850f92) (w 0x29965838a4f87a2 0x29942c28b8b00a9 0x140c45a8a2f00aa 0x293c1de4a2f80aa))))) (q (q (q (q (w 0x140c45a8a2f0fb2 0x137c08548b580aa 0x1a62085ca9b0926 0x1543e487d31756) (w 0x28be02a84a10926 0x2eac2f1c9610bc5 0x15445a87c90fa6 0x22d44548b89145e)) (q (w 0x1692517c0550a06 0x1f243e985030746 0x15451788a9077a 0x12844b04055916a) (w 0x19721dec5030a02 0x101c2bc47c981da 0x3c44fc47d3875e 0x28be16c8382916b))) (q (q (w 0x2dea532c4d916f5 0x179a536c4d90332 0x4140bc4a8596f2 0x2ace0468178952b) (w 0x1c2256cc13f095d 0x132c5d74aed883a 0x2bde109834295e7 0x8941fd844b0589)) (q (w 0xb160b2816303d2 0x267a225c4d90fad 0x1fda3ebc35b09b2 0x8541a34afb8616) (w 0x2c1e03281ae9607 0x96a587c3550bd9 0x2bfc5d04b19840e 0x2d8610c834695ff)))) (q (q (q (w 0x2dfa5b3c0950821 0x18125b4c4870616 0xdda5b5c141028a 0x17aa5c5c30706ae) (w 0xb1e1ab8377058e 0x2e4613182650c01 0x28ae1a88a2b1741 0x2e7e0a181470c05)) (q (w 0xdda5d2c4cd1701 0x6da182c34b060a 0x22ea5d5c26304ca 0xb3c1a34baf87c6) (w 0x78a5e2c3431777 0x97c0f88bc9943a 0x3c3c94bcf84b6 0x1a2a5e8c7ef0026))) (q (q (w 0x2ec01084d1099e 0x8621189530d2a 0x1fa205dc59d0b11 0xf44265868b89de) (w 0x104c0478aec97a7 0x2e243f985650f82 0x2bb61e88bd30ff2 0x18cc0b6813b0e9d)) (q (w 0x1fa40c684fb0d72 0x23c1f387710e12 0x104c2078073127e 0x1f0457683d108ee) (w 0x2752576c7f10ace 0x1f84077818b0616 0x23c14187710e12 0x1fc42b387c1127e))))))))) (q (q (q (q (q (q (q (q (w 0x24fe039858104c2 0x2e263f985630fe1 0x1cb43f38413127e 0x2a6c25184910fee) (w 0xf5c1e88aed0fd6 0x24fe3f787e50746 0x274a576c28304b1 0x2f424e9c59d0996)) (q (w 0x2d7452a4bd38012 0x154c2d285dd1646 0x17642bc4b5d924a 0x1dc404687088bb3) (w 0x1abc27d8189033e 0x1f9c26584130202 0x125c24687eb0e5a 0x1fe42ec85551536))) (q (q (w 0x11dc3f787e516ba 0x2d0401041018fea 0x1f82010c59d0e0e 0x67c0d0870916e2) (w 0x843f388c70e5a 0x22fc2e685290792 0x132c4e985e70dee 0x1e443f187ef0fca)) (q (w 0x862ce84770fda 0x84246c5010fd5 0x154c1d787f908aa 0x1fbc3f2854f0aaa) (w 0x1fdc54b87f5127e 0x1a2c49f87ef0202 0x4060fb82588043 0xabc5e8827f0b02)))) (q (q (q (w 0x155c29f85430b32 0x115c22885bb152e 0xfac04d83af0f26 0x1f94207841307c6) (w 0x1f04010893f0fde 0x865c487f10ace 0xd0a157c4cb05ad 0x15943e04451842a)) (q (w 0x1a2e04a841488af 0x1c1e53981e304bd 0x2d9a4e9c2cf0bf1 0x159c3f84b4187d6) (w 0x1fcc2ec8a9696bb 0x1fbc49f87f10ac6 0x18a42a1825e8bb3 0x159c01780350f82))) (q (q (w 0x24fc01087f1138a 0x14451345d98bb2 0x176423780208f83 0x11be01a825e8043) (w 0x176626080d50979 0x2a6a49fc0ef1391 0x27420949c9973a 0x13ec4aa84ac96cf)) (q (w 0x12cc4d9846492ab 0x2f46156833e973b 0x2f4a2b4c5690b4d 0xc8c1c345a78fde) (w 0xe0a5eac28b17a7 0x842814bd7863a 0x2a725edc7eb17b3 0x2a7620884130802))))) (q (q (q (q (w 0x121c23f8a5b0fed 0x2f7e047825c97bb 0xf4c37185bd0a79 0x80c1ed8ace97c3) (w 0x11cc08b4be38162 0x7dc0f144738066 0xd0c069833e97cb 0xc7419185a697cf)) (q (w 0x2fae09d816c97d3 0x1d225f6c34906f1 0xeec4754bef8332 0x1c0c52b877e97e3) (w 0x33c01581b094af 0x2fd613c857e97e7 0x8cc5fbc2cf06dd 0x25c64b8837a97f3))) (q (q (w 0x6c25fdc1130f55 0x2b4c0b04bfd819e 0x26be08789ae97ff 0x30060d781ad04bd) (w 0x300e1c983951541 0x25c2602c09d13dd 0x65c1bc497185fa 0x5545104c07869e)) (q (w 0x1a6e04c869a9443 0x1582529ca530665 0x1e7c2a34c09880e 0x43c0ba479f8a9a) (w 0x4b61ea812c9817 0x15321eac15502ed 0xa7c2c64c0d87ce 0x30462a7854a981f)))) (q (q (q (w 0xa7c1734c1387ba 0x305e16985f6982b 0x179a60cc29f0661 0x81c6084c1b8b3a) (w 0xe5c22984c09823 0x3408b4b119622 0x114c1cb4117800a 0x307e0e98874983b)) (q (w 0x104a610c1030f55 0x121c3044c2387a6 0x40c3d346098b3a 0xf4c4e24c2581fa) (w 0x30a616782bc984f 0x58a615c3d11389 0x15e206ec13d01ba 0x100c2a6413d8a66))) (q (q (w 0x307c3f544038a92 0x30b607d8466983f 0x20743ba818d0e19 0x1e1c09c8762985f) (w 0x136427d4c31901a 0x30d607689d49867 0x197261bc5570a91 0x235c43a4c3981f6)) (q (w 0x1c7c14088269877 0x3c0048686987b 0x9d40044c3f9112 0x9d43734c4184f6) (w 0x243cb4c4384f6 0xd1a622c809001e 0x25c0bc4c4782ae 0x54446d4c498206)))))) (q (q (q (q (q (w 0x6bc0d6825891b7 0x312e0e4800f0012 0x96c12c805f166d 0x31160098c44966f) (w 0x312a626cbe7166d 0x31341a14c4b8026 0x1e0c625820d189b 0x114c21e4c4f8ef2)) (q (w 0x3c341443d896e 0x1e0c00987830012 0x17dc22d85b698a3 0x1e6a62ac5fb18a7) (w 0x16745534c57812e 0x315a62cc423154f 0x232c2e84c578122 0x316e23e88189197))) (q (q (w 0x31760a781530f35 0xcfa62fc0d70985 0x7cc12c4c6185aa 0x314c56e4c6383f2) (w 0x2e8a56ec3650ab6 0x114c21c4c5386ca 0x16de53d85b68873 0x152253dc55f17e9)) (q (w 0x319e1078c658ab6 0x31a61068a710685 0x16d2630c2cd18c1 0x13343b445b58b6e) (w 0x53c3d545b78996 0x1caa635c80502a6 0x1d423a6c74d032a 0x15ea636c805099a)))) (q (q (q (w 0x53c6054c6f8aa6 0x22c04880169817 0x25c0bd4c71812e 0x31d62658ad698e7) (w 0x16dc3ad84d910dd 0x31de2ce886a8b6f 0x54c0bb80610685 0x5dc5f9834080c3)) (q (w 0x31e62d485f697e7 0x2fca464c8c90fa9 0x39c095406180c2 0xfe081803f0266) (w 0x3182073c35d0705 0x7ec0954133842a 0x31ee10a854c97e7 0x31f60bc803111d9))) (q (q (w 0xd7c1ae8c631895 0xe8c1d284f098ff 0x27862db89e09903 0xe1a641cc810a01) (w 0x13142304c85864a 0xe0a644c5d1190f 0x10e2099c35d0266 0x10e62cc85c1096e)) (q (w 0x12de015803104b9 0x322e13f827918a1 0xe02646c20f186d 0x2d6452a4c8f86c2) (w 0xd8c2fb4b598aa6 0x324e2a98c918b66 0x160264ac5351249 0x32546284c9784fe))))) (q (q (q (q (w 0x322c10d4c939926 0x15242a38c6f00d2 0x6fc3c186bd0aa6 0x17da64acc930a6a) (w 0x177c16a8c998aa6 0xd2464c4c9b8b66 0x2b64354860f0666 0x1df43a48423027e)) (q (w 0x1e0c3bc84c51312 0x1e2414f8a550f12 0x16f42dd87710ef6 0x16cc64d85330b7e) (w 0x324c3b98c9518a2 0x1de44b08a54992b 0x177452a4c9b8f06 0x1dd45068ba4993b))) (q (q (w 0xebc2ae85f706ce 0x262422a877d0e92 0x314464d877f193a 0x1de429a85330bba) (w 0x11dc64987730f06 0x1df22aec925192a 0x12043a54ba58996 0x324e26285fa8e97)) (q (w 0x1cba64ac42313bd 0x15fa64dc8110902 0x120439d4c9d8476 0x11fc43d4c9f88fa) (w 0x1cda64fcc9f0e8a 0xe1a650c851090e 0x2172651c27b062a 0x21e264fcc9f1942)))) (q (q (q (w 0x20a2650c74308fe 0x316e2df85c518b6 0x3142652cac50a05 0x3142653c28d0512) (w 0x2eda654c325063e 0x300c0d64bb782fa 0xd0c1098bfc835b 0x192c3484cab8682)) (q (w 0x1c0c0d1877e8d23 0x174038490d921a 0xa1c14585a6995b 0xf5c1ed81348b4f) (w 0x144c35e4caf8a7a 0x1b3628986cc8d7b 0x10f2284c5130a11 0x23c328443d81aa))) (q (q (w 0x2fa618b8be88ca3 0x78a617c90d185d 0xe542154cb1806a 0x1b9e00986e68857) (w 0x2f82659c1031685 0x70c56e4be18726 0xea61d486d095bb 0x2a5a214c38f0851)) (q (w 0xe3433f46d18b7a 0x2a7622a8a9c8cff 0xfa3ebc19b0fad 0x14552403f837e) (w 0xf861d183e0954b 0x42a296c50d0a59 0x724373410b8936 0xfe003803e8dcf))))))) (q (q (q (q (q (q (w 0x1da25b4c1a116d1 0x311265ac87d0306 0xf9c45d48099012 0x32de1ad89f4988b) (w 0x299a65cc4d30cd9 0xd45f24a67800a 0x145428b857a9977 0x32fe0df81e0997b)) (q (w 0x30a2660c23b17e9 0x1c01582f30b86 0x330e0ca87529853 0x12ca662c0e905e5) (w 0x107443a4bc19782 0x10ac2804cc78e36 0xd542ce8a6c9993 0x333608281749997))) (q (q (w 0x12ea667c37d0bed 0x4446004cd18132 0x33560bc8cd3821a 0x1a0a66bc08b02f1) (w 0x27fa66cc09b012a 0xd543364cdb8136 0x94c10b8cd499bb 0x1524201856099ab)) (q (w 0x337e0098c008ac3 0x9ec0e48c41001e 0x4c3424ce184ea 0x9ec13a8c41001e) (w 0x31064408823061e 0x2400780130d75 0x1f544284ce3911a 0x167442f4ce590c2)))) (q (q (q (w 0xf9c3144ce790b6 0x33ae4f6832c99d3 0x57a676c55f0afd 0xd244d54cef819a) (w 0x2d5c41985ea99e3 0x102e20580709067 0x33ce12e843b0825 0x162267ac0cd0681)) (q (w 0x14dc2c04cf78846 0x157c2da8bb88a6f 0x2b6e2698ada99f3 0x2234444859d1121) (w 0x256c2ce8c3e9123 0x2400780130d76 0x4c0d948919122 0x33ee2898009001e))) (q (q (w 0x226a67ec2a70dcd 0x21b267fc89f0b3a 0x21aa680c76709a6 0x1052681c76509a6) (w 0x1fda526c09b149a 0x9ec1c04d058b3a 0xe4c2074d07864a 0x94c2084bc7978e)) (q (w 0x56462f83409a13 0x342e10a8c4c98bf 0xe641ca83a1171d 0x288e04d8a22971f) (w 0x96a686cb230a91 0x21c12f4d0f850a 0xace159833e810f 0x2b761af821115ba))))) (q (q (q (q (w 0x97a688c4810fa9 0x322c12c4d1383be 0x3456158833e9917 0x345e2b082370a91) (w 0x1602369c6d30cd9 0x24c43364d19851a 0x158c3c2493189f6 0x8546454d1b8f0e)) (q (w 0x7dc3c285670ede 0x314468d828d0b02 0x1b8a3b7c35f06ba 0x322e1f384ef0726) (w 0x33ea68ec29f05d1 0x19b268fcc6118c6 0x1ca2690c379129e 0x2439e800f0026))) (q (q (w 0x240d74d238e7a 0x4e43ad4d258026 0x34a60b689091a4f 0x24695c1af148d) (w 0x33ec0e48013001e 0x196464c85190b66 0x34aa28cc3810512 0xd9c1b481c919f6)) (q (w 0x145428b85788cb3 0xda41b380091a57 0x34ac0074d2d8a32 0x14641b483670cb2) (w 0x34ac00946599a5a 0x14641b383690cb2 0x19661468a148a33 0x1b5c31645198a32)))) (q (q (q (w 0x349e0a48d269a5b 0x175c2a98ccf0af5 0xcfa28cc5190bb6 0x159c34245d786c2) (w 0x34be1b085f6999f 0x962698ccbd1895 0x1cda699c1cb040e 0x225a69ac0fb01da)) (q (w 0x243d54d378ace 0x5a69cc00f0026 0x1bfa69dc6b70332 0x1d2269ec199032a) (w 0x1d4269fc13f0292 0x3bc4004d418276 0x1f9a6a1c72f0ee6 0x351669a872d01de))) (q (q (w 0x351e0e980ed0e7d 0x35260c281890e2d 0x34e26a5c00f002d 0x24342487390e6) (w 0x34e6440800f0026 0x30fa6a6c3670705 0x74c44b4c3f8026 0x3ec3ef41d38fee)) (q (w 0x353e2e085c31002 0x31926a8c0fb05d5 0x22b437e4c658422 0xbf40c383769aa7) (w 0x355e2b388749aab 0x1d62607c423181d 0x61c3c24d59892a 0xa041c24d5b8e7e)))))) (q (q (q (q (q (w 0xd6c26988329abb 0x357e0458d0e9067 0x140a6b0c2870709 0x35965b38d6387a2) (w 0x2cb24f1c9e30961 0x9726b3c7e71a8a 0x358c1d741db83b6 0x35a642a882f081e)) (q (w 0x1a02364c6c90aa1 0xd5c3d74d6b89aa 0x18603081748f5f 0x35b626b84d50d11) (w 0x35aa6b7c3ed0a99 0x12f44274d6b89ae 0x35ce0398a3e9ae3 0x5da6bac08f0e25))) (q (q (w 0x85c12d4d778116 0x35ee04a825a9af3 0x1d626bec3e70bb1 0x77c12e4d7f89b2) (w 0x27ac53f4d818136 0x120c24284cb09ae 0xddc48289f50ce2 0x16642a284c294ff)) (q (w 0x89c59e4545886e 0x17b422083ef078e 0x250c37884af09f6 0x278c33586650d4e) (w 0x132c0a48a2b066a 0x10426c1c18f06a2 0x360c42783e70136 0x20641038853105a)))) (q (q (q (w 0x361e0a285fc9b0b 0x27f26c4c56310ad 0x36142c28d8b8ac6 0x98465785809b0b) (w 0x19c46aa89150e6e 0x2162657c3510cca 0x32243364d8d9b16 0x178442e898719ce)) (q (w 0x14cc6454c8990b6 0x2e3442784970bbe 0x284c2b188591b06 0x247c4c382ff0d7a) (w 0x20bc42a8853105a 0x19943388d550e6e 0x1f9c40c83510662 0x21444998c889b1f))) (q (q (w 0x1bc433488bf1b1e 0x19943388d550e6e 0xd4442d829f0662 0x5ba644c7e71032) (w 0x2dac07b82eb003e 0x22ac4b58665066a 0x27d424286711ada 0x21744c3896d06ee)) (q (w 0x1f9c3d08853105a 0x2dae40c818f06a2 0x1d62363c6370d8d 0x127e42c8caf093e) (w 0x16e62f08b170b71 0x151258bc5430821 0x199449d8335026e 0x360c3388d85109e))))) (q (q (q (q (w 0x20b40c7856306ee 0x81c40c835110a6 0x32922a2c987042e 0x1d62657c82f10aa) (w 0x355433888ab1596 0x32bc39b8d45030e 0x20643f3882f08be 0x1514428881906a2)) (q (w 0x16ec2c289fd0ef6 0xb6416f849e8a8b 0x1f9c2dc8563037e 0x21444c3881906a2) (w 0x1514103859b16d6 0x1dec2c285bb13fa 0x247c17a8d8e85bf 0x24cc2e3449f9032))) (q (q (w 0xd443bd8d550e6e 0x21622a2c8190fce 0x17a42b1854f0af6 0x166c13085d51426) (w 0x127c1bc898705fe 0x1514428818f123e 0xcc433286710de2 0x1f9c16f885b053e)) (q (w 0x81c3bd881906a2 0x9fc13c87a285bf 0xb7e16f8800893f 0xf9c427814915a1) (w 0x2dbc209454587ba 0xe946b445b9952e 0x152a48fc82f0dc6 0x32be2aa8b6b87c6)))) (q (q (q (w 0x35c26b4c55717e9 0x153c2f684c50996 0x15142a6854b0b2a 0x19c43398953131a) (w 0x35c61a8818f06ee 0x16641df853f152d 0x1344267841f0852 0xccc57c84b3053a)) (q (w 0x16ec2c2866512a6 0x1cda6c2c14907ba 0x35546c7c503158a 0xd4441788550ce2) (w 0x13f41df8a989b23 0x131426884cf0852 0xccc57c84b3053a 0x364433289531b0a))) (q (q (w 0xf741f3884f0292 0x32bc6b88851123e 0x2154429856310b2 0x16144fe8351105e) (w 0x2a665f28580923f 0x96412d8d71805a 0x16ec4c3891e9b0b 0x247e3bd88190fce)) (q (w 0x1a9c2a28d9110a1 0x524199866b0cca 0x100c2a683e7109e 0x216c14f83511646) (w 0x247c2a2c8190fce 0x356439b491f8ef6 0x321c4fa4d598a06 0x178467389051b23)))))))) (q (q (q (q (q (q (q (w 0xb7c48f4d9390b6 0x6043ac42df9002 0x33466d893a923f 0x274164817902ee) (w 0x365e2dd89869b2b 0x3a46ccc1371351 0x25ac3328d1d0666 0x27451f4d9b853e)) (q (w 0x367e0cb87589b3b 0x24ea6d0c08b0e26 0x365416f4da380ca 0x96c25b8da285bf) (w 0x14044284da3819a 0xddc6cd86709b4b 0x78c63183869b37 0x199c19a820715da))) (q (q (w 0x1cc04d89090c56 0x1e8a576c1490506 0x22e46a28bd31546 0x83c19a866b0c1a) (w 0x524576825b040e 0x17b2576c2831002 0x199c4c683351822 0x131409b816d0c56)) (q (w 0x24ec21b85d90986 0x29342088073012a 0xa0c576884f07ce 0x20044fe856310b2) (w 0x85c2a64aed8b0a 0x1dec57682de9b4f 0x2164141838495db 0xd242c289fd0ac6)))) (q (q (q (w 0x27ea576c2df15da 0x36a614189fb8502 0x5b419a80731631 0x36ae09c87589633) (w 0xe1a6d6c1f30f45 0x183c58c4daf8506 0x29c44a04db18c66 0x1d626d9c385070e)) (q (w 0x362442c4db586aa 0x36ca6dcc2831b6f 0x19ac306816d00e6 0x17846dc8dab0666) (w 0x216c40087e7053e 0x36a66d488509b77 0x1dec4008db51b75 0x35d2576c2df15da))) (q (q (w 0x35d66d9875902fe 0x35d26d9c1f317bd 0x5fc3ac4d759b72 0x36ee14087131b6b) (w 0x2bb43bd85e11ae9 0x36e416f4aed85be 0x9745388dac9b73 0xe141c38aa3013a)) (q (w 0xb7e6dc8aed05be 0x19c43328dab0665 0xdda576c81906a2 0xdda6d5c6711b2e) (w 0xd442dd898715da 0x200416f82991032 0x2bb448f881895db 0x81c6444aed8ef6))))) (q (q (q (q (w 0xae416982cd0a8a 0x1dec40082df15da 0x151607b85fc8573 0x2bb606780d31351) (w 0x281a15ccd950571 0x113c05a801d078e 0x13ec2f583fb0092 0x5940b1816d02d6)) (q (w 0x189430689430de2 0x1364199866b0cca 0x1e8a644c3550272 0xe0c13d8275059a) (w 0x8bc12d4d95870a 0x3654167836d04ea 0xae42f0816d00e6 0x4e4199866b0c1a))) (q (q (w 0x20043ac83550ef6 0x1dec6ba82df0532 0xada6bac2b90bc2 0xb7c6ca82cf15da) (w 0x363215bcd750572 0x2c6215cc58504fe 0x160216fc8ab0cca 0x257c42843db87b6)) (q (w 0x1c4c4178855083a 0x16b411b87a304fa 0x13fa13ec5f90bf6 0x1cc5e44aed958a) (w 0xcd4039820704be 0x19c4455866502da 0x20641a782b906f2 0x9843bd87590272)))) (q (q (q (w 0x9c22c4b199002 0xb5416d812f0256 0x17be2f7857e9793 0x36aa5f2c02d17c9) (w 0x20641a7881905be 0x2c6440087590272 0x11842e842df8ef6 0x158c63788589633)) (q (w 0xeba6bac1f710ae 0x133456c45378a6e 0xfd406f84289b2b 0x5940b180dd15b2) (w 0x1e8a06ec6231362 0x216413c827f16b2 0xfd63e8885881bf 0x10a6484807304b5))) (q (q (w 0x1052469c8d31031 0x35d412d8cb10a86 0x36ae15b885f04ba 0x36b615b885f0bea) (w 0x1e8c11782310bf5 0x35d412d8dad0b66 0x1cc15b885f04ba 0x234c1bb816d130e)) (q (w 0x19ac30686650ce2 0x1f9c42d829f0666 0x20643ac834f0272 0x234e16f877b1002) (w 0x216a6d6cd330661 0x1f9c400829f05be 0x36e61a7875885bf 0x17f2502c1391409)))))) (q (q (q (q (q (w 0x5b407980f70092 0x89430081391596 0x19ac312860d02ca 0xddc17d82f70666) (w 0x1e84429882d06f2 0x4e426288190fce 0x89629985808093 0x1dec3ac8a050091)) (q (w 0xb7c46988191b72 0x20643bd891f1002 0x8dc15c87a28093 0xae62fc85fb0b5a) (w 0x5d40bb80fd1279 0x234e6cd885a85bf 0x24f60bc8da302ed 0x295414b4a05813a))) (q (q (w 0x8cc1b581bf05ba 0x363216ec2b710be 0xb7414f8d8d850a 0x19c433287e70666) (w 0x20043ac834f06f2 0x21626d1c2611032 0x8dc13e87a304fe 0x368c2fc85fb0b5a)) (q (w 0xb7c09b8a7710b6 0xadc42f87e71892 0xde433886650092 0x20644008759069e) (w 0x66c6d2427d84c2 0x9f63ac881904fa 0x1246cd8d8d05b9 0x1f9c17e8801069e)))) (q (q (q (w 0x206413e87370326 0xae446942dd8eb2 0x12415b885f05ba 0x1cdc0c987e705fa) (w 0x20043ac834f04fa 0x2d641b5427d9032 0x362404e8a7110b2 0xae602482b710be)) (q (w 0xb7614f8dad1829 0x217c04e8dab0bf5 0xae413e8049056e 0x2d9c5b78a9684fb) (w 0x45c0b042b990aa 0x335c0bb80cd125e 0x20bc42a896109c2 0x22c13e82b710be))) (q (q (w 0x154c15c41178092 0xae602482b710be 0x97c50b82071831 0x2745b38cb10572) (w 0x199402487e704fe 0x21440cd83790ce2 0x20644008759069e 0x12e45ff42b984c2)) (q (w 0x10440bc8177019a 0x216420e87130116 0x9f402488510572 0x73c29781ee8573) (w 0x2e5c31b80030072 0x16ec42b885d130e 0xa6c14e804b0442 0xcd4199816510b6))))) (q (q (q (q (w 0x19d4332862314ee 0x65c60386710ce6 0x138408b8ab50e26 0x214c41682610572) (w 0x217c11f87e70f42 0xd3c13e84c5056e 0xe640c88010eb2 0xe601c8a050091)) (q (w 0x126338866514ed 0x28ba08bc2850e25 0x1e8c1b385f906ce 0x362a0f7c27504f6) (w 0x138455a8bd71ace 0x36ec6d48b1b03de 0xd9c14188590ef6 0x7be13a827b0f46))) (q (q (w 0x36a42808d6512c1 0x2004417885503de 0x7be01c82b710be 0x31ba13ec2d90bf1) (w 0x9f41c0429b8402 0x17bc52a427d86ce 0x35d45ef8a62853b 0xda43d182b990a2)) (q (w 0x7bc14e885904fa 0x9f615b885f0072 0x7bc13e83850071 0xae442c427d8a02) (w 0xda42f987a30afe 0x7bc15b885f06ce 0xe41c2803904fa 0x359c06e429d83de)))) (q (q (q (w 0x35140be862b1576 0x1f9c429877b176e 0xc0c5028737098a 0xda43d18bd30e6e) (w 0xe43f3834906ce 0xefc3ac81ef10ba 0x213c42a882f12c2 0xa7440084e1156a)) (q (w 0xe1413e82b710be 0x1e8a06ec03903de 0x7be1b38369190a 0x27ea14ec3690f45) (w 0x14e42ef42b98a32 0xda42f887a3064a 0x20bc4b084a106ce 0x9ec3d142df90aa))) (q (q (w 0x7be1b3836903de 0x21440f782b90709 0x9d418f87a283df 0xb7c68383850706) (w 0xe406e827d03de 0x1d6201cc2b710be 0x2c2c3cf40dd8336 0x159c42b41ef87ce)) (q (w 0xe415bc7cb04fb 0xae620383ae8073 0x160a16fc57f13b6 0x101c204853997c6) (w 0x17be17a83868813 0x15122f8c1411b0d 0xc7c1c1454581e6 0x234e26585ea8c6f))))))) (q (q (q (q (q (q (w 0x5d24fdca9b0a05 0xa72502c13701d2 0x15943e5429d86ce 0x1f403d8602942f) (w 0x298e6a2877a945f 0x10e255ac45505bd 0x26ea21cc59901aa 0x170c01c49bb9726)) (q (w 0x1cdc6d08a949617 0x1afc28d83b4952b 0x121445f8d6b0b9e 0x27d44828a7f0cea) (w 0x27d228dc18f06ee 0xd444288b69152a 0x21446bf80391002 0xd4442d851b0ef6))) (q (q (w 0x20b4429880110a2 0x217c5858ce7056e 0x9846d8451b90ba 0x5243368d210df6) (w 0x29fe0c783510996 0x26c54acc2709dd 0x15d442c858119e6 0x20041a88d2104c2)) (q (w 0x29fc4278d7f10ba 0x63c42d885d1002 0x9046904a7f90a2 0x63c1a884cb1b06) (w 0x120c0624b1b8aca 0x190c34984fb076a 0x1be45c889eb1286 0x35fc3368d210de2)))) (q (q (q (w 0x29fc3e585671636 0x1e84429882d031e 0x2174400835110a2 0x2740bc40c590b6) (w 0xadc01c81050c87 0x2c2c67380c50ef6 0x146c18583070e6e 0x15fa062c85f10ba)) (q (w 0x1a7c244451b850a 0x8dc2a544898c76 0x16fc062463b845a 0x33e2062c8190072) (w 0xc4418d87a31982 0x1a4c64f894c8d27 0xe42e1885d05ea 0xd2460b82f28d27))) (q (q (w 0x131455d89e301d2 0x9fc12887a316b2 0x52410385530072 0x213c34987d11002) (w 0x291c2a383dd07ce 0xe43668a7b0aa6 0xb542fb46938ef6 0xa6e13f829a8d3f)) (q (w 0x216234fc2d90d3d 0x20bc66a46938d26 0x291c3e88a7f8072 0x206434980390d9a) (w 0xe2062c859018a 0x362406286938b7e 0x7f449240c58f96 0x2c6e13087d09617))))) (q (q (q (q (w 0x2142062c27d0189 0x31640c80c501ba 0x117c6c9830b1b1d 0xe441788550b86) (w 0x20644008351018a 0xe42df885d10be 0x21642a985b881bb 0x22ac484856300e6)) (q (w 0x16e642b884f10aa 0xfd25c8cdb906f1 0x9841fac8570ac6 0x3742dc86711722) (w 0x291a2dcc8011032 0x158c1fa885914fe 0x1dec01c88570d9a 0xfd22dcc0dd0b72))) (q (q (w 0x138442b856301be 0xadc06e80c50b72 0x367c08b40dd8d26 0x140c58e82df056e) (w 0x31442a882f0a02 0x1cda06fc81901ba 0x25843ac8193125e 0xb7e28080c4822f)) (q (w 0x3140ce81971ab1 0x2aca1fac0dd1032 0x206448f877b020a 0x216a2dcc03901ba) (w 0x19cc4c685c30cda 0x16e439b830b122a 0x20041a883f50e26 0xfd626280391032)))) (q (q (q (w 0x24cc39b81930eb1 0x1f2c6d0893c8b73 0x21741fa826104d2 0x247c3bd82df0b72) (w 0x216406e80c51032 0x2a206fc85f01be 0x18c31d4127824e 0x37c08b82de84d3)) (q (w 0x31440c882f10aa 0x2f2417940c581ba 0x358206ec2cf037e 0xc3c18a87a3053a) (w 0xa7206fc039018a 0x37c1c183870516 0x16743b440df818a 0xbfc1bb41178eca))) (q (q (w 0xfd632b82a485bf 0x16e645284cb10d9 0x1b841bb85e50ba1 0x2df41338a428bcb) (w 0x108c2c646578996 0x1a4e039892a8b1b 0x97a48ac9811aa1 0x72c476491f8136)) (q (w 0xd1c117836e927b 0x187c0a649818682 0xfe42f6414d8006 0x187e17b8bab0d02) (w 0x290e3b085630ec5 0x5b253fc09b04b9 0xe3c2354b7d915a 0x97402a4b918716)))))) (q (q (q (q (q (w 0x98403981cb0486 0x6a406083f48487 0xfd610a80548183 0x1525cbc25900a9) (w 0x80c0984bdf8ace 0x3ec57186fc97c7 0x2ffe2b3886695c7 0x226260bc09514e5)) (q (w 0x1e44954c198ace 0xa3e1478a149983 0x21a66acc6900a9 0xb3c2284087842a) (w 0x99c6604cf39606 0x348623e84fa9983 0x23226acc215067d 0x9dc12d4d658996))) (q (q (w 0x359e2b2874084ef 0x2bee5148afb0e59 0x2a365148a8d0e61 0x118c6a280f10e4d) (w 0x30de1088c369ad7 0x34960e4800f1a49 0x2ada2acc55916d5 0x57a5b5c76d099a)) (q (w 0x38a6bac013001e 0xfec51348f591ea 0x289e2a9889c87f7 0x21da6bfc3b10fb9) (w 0x360e02a85650aa6 0x1c2261fc889187d 0x25326c3c72105fe 0x2e943c64d8d88fa)))) (q (q (q (w 0x1d8c1ad889e974b 0x1d8c09d88689b1f 0x34946ba83469b27 0xcd412083789b37) (w 0x18ac45586670ce2 0x11f417f8b7e8483 0x91c1258a2a9b43 0xd440a482411212)) (q (w 0x144428685cc8497 0x2e9e5d388248a1b 0x368e42780fb0fd1 0x252a6d2c3c303ad) (w 0x5bc4ea862d048a 0x14003815e9297 0x366e3738d9a9b53 0x352a6d5c7af1ad9))) (q (q (w 0x15326a5c0090026 0x1e7a6d6c399072a 0xe661cc8011072a 0x1c026d8c5670f09) (w 0x215a6dcc19b0346 0x3fc3414dbb88fa 0x2dfe23e8b7e9b7b 0x3c00480130d6d)) (q (w 0x2400986ac9b7f 0x8cc6764dc1801e 0x235646a84fa9b87 0x208c3e2c5670f89) (w 0x371e2b388229b8b 0x34926e4c1830ea5 0x37360fe8dcb845a 0x33e26e7c1830ea1))))) (q (q (q (q (w 0x4e40b64dd186d2 0xda41b38cfa9ba7 0x1c026ebc28d1bab 0x1e326ecc183031a) (w 0x24243c64cb5996a 0xd9c5eb4ddb9026 0x37645f787029bbb 0x37660c18aca97df)) (q (w 0x2daa6efc17f0eb9 0x15943564b6b8306 0x378e23e8b6a9bc3 0x21da6f2c35f1ac1) (w 0x6243984de78aca 0x6843934de9831e 0x243d34deb831e 0x1c926f6c013001e))) (q (q (w 0x1d226f7c1890306 0x37be6f78727032a 0x37b26e0c8851b81 0x34942eb4ded90ca) (w 0x37ce4cb8cfd1be3 0x1c0238cc7191a95 0x34f669e8725033e 0x352e69181951b7d)) (q (w 0x1efa6fac3691ac1 0x1594265889f0c8a 0x37de45586af09f6 0x37026fcc4d90ecd) (w 0x22926fdc2870522 0x37dc45c4df99bf2 0x6340cf87269bef 0x1c0c0c486fe9bfb)))) (q (q (q (w 0xc544a34dfd9bfa 0x37fe23f873e928f 0x38063a081950ec5 0x352c69181950ebd) (w 0x217467385ea9a97 0xf9c3cf4ce790be 0x8fc36681ee9c07 0x381e47e84689c0b)) (q (w 0x382670284cb17fd 0x21a441f87b105ae 0x1aba705c89f1136 0x246a1cdc6b90736) (w 0x228c437872300f2 0xe6c27d8e0916e6 0x38142e180ef0312 0x6247054e0d88fe))) (q (q (w 0x159c23f8e050b86 0x37dc4374e0b8aca 0x13ec1878e091026 0x3814705839b1c1a) (w 0xe6e077847f0312 0x1b726e8c1c31ba1 0x374459186dd8aa6 0x1f544bd88b89bef)) (q (w 0x382e11f8df69c13 0x170c1cd8e0d9152 0x39a1cdc23f0b7e 0x145c2ab8d25061e) (w 0x1b341f385470a9a 0x1b345e14e0f8736 0x170c2318e0f1c23 0x20ec15788949c1f)))))))))) (q (q (q (q (q (w 0xabe43388990f5a 0x170c7078e138ace 0xe0a707c47f0312 0x33f419f8d25061e) (w 0xd844cb85191ba2 0xe6c70785c31152 0xec4277439b847e 0x170c7028e129ba3)) (q (w 0x382a702c47f0312 0x38142e18e0b8a32 0x3842702c23f1152 0x170c7098463128e) (w 0x383e1cd847f0312 0x383c647828d1151 0x8fc1cd83151c0a 0x323e1ee8aba8737))) (q (q (w 0x21ba6edcddb10dd 0x104a702c8130292 0x171413e4e0f8106 0x16fc42e439b8736) (w 0x8fc4544e118b8a 0x2f2e1b48bca9c2b 0x156e1b4855b0b6a 0x36c22dacc6d1005)) (q (w 0x4ec401439b8736 0x34a60b68d290ea2 0x225a70bc5670e7d 0x225438d87611996) (w 0x332e2b3880b1132 0x332c2b38dbb112d 0x332e2df85c50b86 0x8fc6658b731151)))) (q (q (q (w 0x348c3228d669997 0x332c1878317062a 0xa2c6df4d678736 0x2b2c45c875a9b77) (w 0x8fc70588a89c33 0x385a6b3c5c31ace 0x16fc69b4e0b8736 0x38760d7854c9c37)) (q (w 0xf9c4c684f31471 0x11f427d82af0d62 0x1d8442b84d90b3a 0x386c2b38899112a) (w 0x13ce2e285c31646 0x29b26dfc75f1b7d 0x1c6c42b859d08fa 0x159c44c88950ec2))) (q (q (w 0x130451284c294db 0x386e5f784f2944b 0xe1c1ae835f1b75 0x386c0c1875f0706) (w 0x359c705831709e6 0x359c1b0838289e7 0x2b746914dbb89e6 0xc3c18b8319062a)) (q (w 0x359c1cd84f31b76 0x2ca4427439b9b62 0x200442d875910be 0x254c35c860f1c26) (w 0x13ec358898d0d5e 0x13d464f84f513c2 0x17fe2ff8e0289e7 0x34f4591823f09e6))))) (q (q (q (q (w 0x1cbc23f880089e7 0x1c9423f87589acf 0x2986530821a9b77 0x181a1eac07f07a9) (w 0x4445a1460780fe 0x327664e89409c07 0xe6a705c15112dd 0xc5c18c85c309e6)) (q (w 0x2b2279c5c51996 0xa4464e4e1b811a 0x32762798ccb16da 0xe6c279810d1565) (w 0x2b42b28dfa9c3f 0x378403f817700b6 0x13cc64e8e031c3e 0x332c1cd830f062a))) (q (q (w 0x8f611e840a8737 0x35aa205c09d19b1 0x70c2ad44f385c2 0xf861d083e08ab7) (w 0x30a21d0c3a108bd 0x33c67a4c29805a 0x2f260df8bc8993b 0x2cf2665c1c319f1)) (q (w 0x143c3634b3d8a1e 0x37616a80dc8d8f 0x3222660c18b1981 0x14342b44c898306) (w 0x2ad665e8ab48ad3 0x2c42225c19b0895 0x145c3734cbd80c6 0x27664ec8549067e)))) (q (q (w 0xa341488a6d19c5 0xe0c1c3834906ba 0x352c6194a6d96a6 0x174437489431b7e) (w 0x1efc6718891193e 0xbd418a830f17d2 0x170c2df82e114da 0x17141cd8b5309ea)) (w 0x737 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,14564114486),(28,117660227911766),(31,828755250840281223),(33,7822338328240803946633),(36,11843327642267988451354),(42,1425454),(48,873801694353547418),(67,842269348726972551),(93,13651153631026661310546),(96,282270278373146871828672757766),(98,117660630597718),(99,8301904128513366237320),(108,136902151209143),(110,6973693518110090510480),(111,1139528365952344150),(113,10551929453568162258958),(115,106115422945461),(128,1049435481946013865),(133,616567287988934789903635005634),(138,968374535870169230),(139,1135040155125456924),(140,7896026205551691227270),(147,8006576061755792933004),(150,7969898772779303616660),(153,106115422920879),(158,136905372827849),(166,1825580289944514897476308764278790),(174,107214867251355),(210,10847144907794660253702),(214,6457112614357087371398),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(219,14905419600110310195234),(220,873793445264703622),(221,873797843311214726),(228,107214464712872),(233,1116992771199459367),(235,1468229558448218118),(237,792729753027199111),(240,95668787273862),(241,100066833784966),(247,124259512303790),(258,7416487435123968778406),(260,1342097980676988938),(261,1342104577746755594),(269,837765199746654346),(274,136905372541104),(286,15905955978),(288,86742825904327641916506138),(289,3288653839),(293,37782289463144991374442527),(308,97318390063243),(309,8296297843674519892463142905856032),(311,517249969341432039186687935647780430217282),(313,2271877479334687806636249575604240),(315,788225053955334286),(318,14362001455),(327,136905372278929),(330,1080970025589129360),(333,1139543209292456105),(334,9335016377732847435862),(337,282280554095039643588122443794),(338,11289920815357093109778),(343,623994927855158180245804867616),(345,1094478076094898346),(346,1094477525197996179),(347,14362722390),(348,8744783633163631526082),(349,1089971177462849682),(350,1089973376486105234),(354,25942769225122153478127861994331950864809295323162),(355,114859759342597481028821024),(356,1163403),(363,19109721485375914416294164928141738016),(366,6369444191570174390306302847287351),(367,11806461178467179749408),(386,11806208973589042167833),(390,614054529363309102598229131288),(412,851278747542053002),(459,1089988771796639890),(460,13087752366),(461,9298244486774964101167),(462,14794739153262386675778),(464,1753293),(468,15101173958),(474,23757373539),(478,1139547610225057986),(490,120407194738827),(493,132504641470601),(495,181424519471114),(496,14698594509),(498,139103389311181),(506,12550758446),(509,2767164743340240486406),(513,15168282794),(516,8892326051757407010961),(517,96217066496030),(531,132506319544525),(532,708154901664426648692720926751),(533,1026942225639629000),(535,1933451),(536,15838306347),(540,9003105606939358675099),(541,136355079839911),(542,133055739748507),(548,1094495119531794579),(549,4612122915974116999197),(552,103366643802266),(555,100067235995702),(556,977373487780929670),(559,14362976450),(560,15101296729),(567,896312544523829383),(568,14698602650),(569,896316391606640786),(580,2434136767347830231678982132613144),(581,8412728726839155589314),(582,120958493655094),(587,9187505488733100589209),(591,8892294512816187367510),(595,11806479192865622130720),(603,96768768532615),(605,13490045063),(622,8412728729038447247554),(630,138553499295962),(631,1794246),(633,711652309847171095),(643,819751350858604686),(644,1859799),(646,206716307021912),(652,139104932995265),(653,132506990272657),(662,2454431560583041301546289728946210),(664,13282160193960348811304),(667,72846193301954303540723881),(668,8892393589807288295564),(669,136355549880488),(670,136355079848104),(674,117570471175457090184601610),(680,1639371844329504812),(684,16980222122),(685,1139547061408506029),(686,9335174030106943537182),(688,1135039062660710570),(692,62476231120297846563851675032787419202),(710,13651113095329869389874),(719,13872496542212319518776),(722,9335137994166119268546),(723,7121262966551994310710),(725,1139544312227045589),(727,15975443353523779272733),(728,626472924218563573681246240962),(730,1008926175781429306),(731,138553095626845),(732,9298276025712023183453),(747,1139516821147631786),(748,120960977551507),(753,626472622208469602207538938050),(754,8357145076113027251948350610014240),(759,12953452601),(760,117570471193471488694116358),(766,14351864145614343323654),(767,1017933924792647839),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,111611101716619),(772,309521584070576447955929595929),(773,3481903),(774,3514655),(775,3547451),(776,37782916774058281973399612),(780,3449113),(781,3514649),(782,3547417),(783,284361177655804617240669902433188085618758873109618722),(784,560806112327559904653583697038207839625245),(785,3416349),(786,3514653),(787,3547421),(788,1654919),(792,9150593972441799458873),(793,3547423),(794,14499591230488700059682),(795,136902151209141),(796,128452205509049651562856456),(797,13557440685),(798,102816082608267),(799,14462706746241732370438),(800,3350823),(801,11745353878),(802,16174817453),(805,3350827),(806,3383599),(807,8264857497636577525856),(808,80274080784430),(809,3186995),(810,3219763),(811,20771641845889226296923010266824966161),(812,136905372475561),(813,7379494858986439647366),(814,16926990841650492131688462),(816,3547447),(817,309519768837001462063827255318),(818,3383611),(819,3416379),(822,14020088512500852293692),(823,80273610948675),(829,3547457),(830,14647165200672710262850),(831,3689727158897085054986),(832,14942313105852063088706),(833,711649014735487006),(834,80273610948710),(835,1089951383434608754),(836,15052993570294320398402),(837,111063963394187),(839,27808651491856696255627278),(840,2711851),(841,43221496398194943306489878),(842,3383639),(844,1026938377013362882),(845,1302663),(847,139104060121269),(848,2842945),(849,2842911),(851,3514715),(854,1080944184179867760),(858,1843289),(859,80273610948636),(861,1116972981198831736),(862,2040035),(867,33853944681719847509622818),(868,1819515829424324652),(870,1859767),(871,136355885326525),(872,1085497267870949576),(873,13688047119174080364604),(874,3416435),(875,3449203),(878,9335137993064527020204),(879,11585118278274758623261),(881,117661301801154),(882,131949046661206),(883,1026919683100868776),(886,11806208973589243494429),(887,132505983885488),(889,1589788262728417294),(890,4888330613217268276931212305760282),(894,10551929453568162258970),(898,27808651491841852848709646),(899,819751350858530950),(908,810742502202146832),(916,684627416971264024),(933,4464634531228745654297),(934,783709904556113953),(950,86441553801710807428620317),(951,869298644481982494),(967,123709756686541),(969,819735405792378934),(971,837749804301860922),(973,864771402066083904),(974,9335169526511074648264),(975,1017924578943811722),(977,963869287847886934),(979,981864992377716826),(981,1008886590141939808),(983,123617277192009961460531234),(985,1715922041670549530),(987,4612172457219889520669),(989,309517654212945806846964482062),(991,1135006073687965820),(992,2804242887868810387462),(993,9335169527061703000269),(994,105564794052672),(996,16926990841650492131713038),(1000,16980517040),(1001,72846340947973834312057026),(1002,12618090910408166268950),(1003,4612122915974116933661),(1006,12618090910408166268998),(1028,837768498281513018),(1049,37783211917454912755327005),(1081,1008905284121591904),(1096,76171477310752275358351477),(1107,9597493264),(1108,1966254),(1109,3383583),(1110,2629919),(1111,1445673074652561430),(1112,13557391499),(1113,1117015863091576921),(1114,2332704912893443004169322554933273),(1115,19647258394216945615585302),(1116,10551947470165694996502),(1117,13557424273),(1118,1292568830941724704),(1119,3449209),(1120,3088705),(1121,36574286156377732283760672),(1122,8264979067335235330075),(1123,8412692696941886718105),(1124,284755528881373903497283764246),(1125,36574286124867380446691360),(1126,13872496542763753201752),(1127,981886980193509403),(1128,2892063),(1129,14020088509750865256508),(1130,240188176162112115190383509530),(1131,131951059845217),(1132,1080950781651984414),(1133,120407194804371),(1134,36573843362462369216593952),(1135,36574286084320138245832736),(1136,14765744338),(1137,1933507),(1138,1654855),(1139,13557260427),(1140,1679502),(1141,13288743047),(1142,102816082608270),(1143,15637946537),(1144,1080983764853334109),(1145,1441214007528063008),(1146,11179118752074287013902),(1147,86441553801713007995387935),(1148,708131022280062442320593084447),(1149,1080925487582650427),(1150,1163335),(1151,10671513742),(1152,770202401591640094),(1153,13288857745),(1154,309521584070535900715876286496),(1155,10671562887),(1156,10551947470165694996494),(1157,86441775180659589822799886),(1158,1008893187613794337),(1159,8965991420966902775942),(1160,11437526296992653131814),(1161,87420973473838),(1162,10588822942266880737311),(1163,10551974489564368805902),(1164,130307229155533),(1165,284753715345052483775252078606),(1166,2629947),(1167,96218677297287),(1168,123708816875679),(1169,8154325639884241059904),(1170,16980517096),(1171,16980386011),(1172,139104396001482),(1173,19647258394216945615552526),(1174,2515308503280075497729613917339700),(1175,15101141145),(1176,309521584070576447957808676896),(1177,16711950489),(1178,118208171548814),(1179,118208171557017),(1180,11745353882),(1181,963850593868234838),(1182,102816082411559),(1183,26599578080260235488075790),(1184,1135011022429954220),(1185,3514721),(1186,2892097),(1187,132504104657065),(1188,3449143),(1189,160949132097927575430135726094),(1190,72846488039968136470396960),(1191,3121473),(1192,309521584070549411513952895005),(1193,3383643),(1194,29319845736440270149992480),(1195,2842939),(1196,2580767),(1197,1134987379708313724),(1198,1135013221453201588),(1199,1139536065151385753),(1200,9335079445721964413122),(1201,139102986444973),(1202,87421241475118),(1203,1008893737302753326),(1204,14765744323),(1205,3383607),(1206,36574286084320138514333728),(1207,100615985512595),(1208,19647073926779507122053142),(1209,2810167),(1210,1292563883072208918),(1211,16980418780),(1212,3449175),(1213,2810143),(1214,26599578080260235488083990),(1215,810743601982406702),(1216,9298023807094487400602),(1217,981847947531182163),(1218,139101174358189),(1219,9150548936445525671993),(1220,9335079443522806939842),(1221,9150593984536427307062),(1222,3416445),(1223,64684652643872754857623598),(1224,12550660235),(1225,96768768688287),(1226,14315123807345938333762),(1227,16980418748),(1228,102815008759955),(1229,1139516821147631770),(1230,846779546229497995),(1231,29319845722916825407553568),(1232,864778549428609088),(1233,102816149790886),(1234,842269348257251467),(1235,129755929600175),(1236,96217939001494),(1237,1085473625686343855),(1238,2580791),(1239,120410952949907),(1240,3416411),(1241,2842967),(1242,1544785255830536218),(1243,14430052494),(1244,12765664863547799822362),(1245,1139543212178546882),(1246,139104395731117),(1247,121508115734677),(1248,1089990963436904531),(1249,891808394335355014),(1250,117661167575174),(1251,1026944424327315654),(1252,75264524646614667106132162),(1253,1966275),(1254,138542827675707),(1255,102261427019837),(1256,1089973372055986237),(1257,1139544860908757171),(1258,19647110820264355939139598),(1259,102265185419291),(1260,559607235364606335574051471528),(1261,132505715417264),(1262,129753781854347),(1263,27808651550416138681237526),(1264,138553499271261),(1265,27808651491857247890653210),(1266,16174096433),(1267,1116994424628682904),(1268,11806208971939372072977),(1269,3383667),(1270,132503567728809),(1271,14429569159),(1272,195),(1273,1715907196183052320),(1274,37783211921949166198521888),(1275,68916852360296740290715791),(1276,2332704912893443004169322554933270),(1277,1121521666641985730),(1278,7651246166),(1279,10134601863),(1280,102816753819802),(1281,37783396497499936804012088),(1282,10670530583),(1283,2028448957264014187361744988487686),(1284,13872496542762679066649),(1285,9298275992726473170974),(1286,16175169585),(1287,7707625169460437396075983185444930),(1288,16710942806),(1289,8053899350),(1290,136905372336297),(1291,117659422040150),(1292,8053997654),(1293,7651115062),(1294,11208343687),(1295,13651153631026661179442),(1296,8265127720761850642528),(1297,11745443975),(1298,9298167939876360110234),(1299,1139547061072363632),(1300,1116976274834137143),(1301,37781330205425513064038426),(1302,9298244486775166140585),(1303,122406174417886809864421391),(1304,13557424287),(1305,16242204871),(1306,3121467),(1307,10671538311),(1308,14020088509751603503133),(1309,15167873163),(1310,14698463374),(1311,1794190),(1312,15167774859),(1313,1966108),(1314,1589837195895308344),(1315,139104396001450),(1316,1666466560019808306),(1317,96216797241383),(1318,111062486999175),(1319,14698619081),(1320,102816149790862),(1321,18136064262251954405949466),(1322,139104597450972),(1323,1080987066475610142),(1324,7084261359569871495198),(1325,16710811702),(1326,1116999922856960055),(1327,13651108582383788974135),(1328,837765199746654367),(1329,7896026205551489368087),(1330,37783211944479808718897181),(1331,119859250946183),(1332,986406529451647123),(1333,14430060745),(1335,68916704763853643288092819),(1336,103915594293390),(1337,96218677321870),(1338,10588976081698453446681),(1339,11585073225236054728730),(1340,1090003058870198289),(1341,139104395583661),(1342,14698438810),(1343,96768768655495),(1344,213860112490506),(1345,139103322202328),(1346,37783211994024354570240032),(1347,1693481561116835896),(1348,977391631870337164),(1349,1139544860908855483),(1350,1116998270905163831),(1351,1094495120404332698),(1352,1715919842378825750),(1353,864759852227338299),(1354,128107803230342),(1355,1117025214578589896),(1356,1085467577566945414),(1357,9187505493132019597506),(1358,1026942225639555214),(1359,13872496542762007986201),(1360,111063963394207),(1361,12953493680),(1362,60453412140099823989784715),(1363,37783396492986989851140125),(1364,9150454358654328406168),(1365,87421510361227),(1366,1117016417008984216),(1367,87421577486478),(1368,1094477526070411403),(1369,10671538321),(1370,1085489020795371696),(1371,1292586425544015904),(1372,10551929440923711389721),(1373,27808651491856696322809878),(1374,1418651476888338446),(1375,1292566082363932698),(1376,11806479192865420607517),(1377,1085497268139204777),(1378,8412728726838417309849),(1379,931027632500050764523907579929),(1380,134702725243050),(1381,10551803340134145040406),(1382,684626310412361752),(1383,7379490355387416322188),(1384,12765709902292852490266),(1385,1269899),(1386,1562802403186245664),(1387,29319845736440270149648410),(1388,12765561280206010277917),(1389,2535600816705940878192147867844633),(1390,9335169500120043937965),(1391,16980394189),(1392,15167996043),(1393,26296202859679909463449626),(1394,16926990841650492131721238),(1395,16174817449),(1396,26599578134303431016497166),(1397,26599578080272879938953242),(1398,8412728728487684751513),(1399,106115221495953),(1400,97318457368710),(1401,309514329630174497402702397472),(1402,65289853400927223210492040),(1403,846779546028163211),(1404,12765561280205473407007),(1405,1116992773347090489),(1406,87421510402187),(1407,309517654212968340240143351840),(1408,1589839395724034140),(1409,102816284008602),(1410,3514711),(1411,873792346357121158),(1412,29319845722928921511723030),(1413,139104395600041),(1414,132506990493869),(1415,14020088505352482938909),(1416,599229175598864247485581377675),(1417,1697892797673570336),(1418,36573843362462369485094944),(1419,15906201742),(1420,13872964974300141355064),(1421,16980516913),(1422,1843413),(1423,1851531),(1424,1418702609883824188),(1425,1982691),(1426,65289890366482862352572564),(1427,1292583676697788442),(1428,940939013525403965817992208413),(1429,1292568831210225696),(1430,284744042757759830836367278102),(1431,309521584070549411513952870417),(1432,1135039062661112010),(1433,1135039062661095628),(1434,12618009843415447429145),(1435,7158129430352400441490),(1436,309521584070549424159477661725),(1437,12617969311018800898073),(1438,33853944717761840547381292),(1439,13651113095330674655303),(1440,1433739),(1441,87421241925767),(1442,7626953570371634206016490371997718),(1443,10551929440373620023313),(1444,14698619093),(1445,1139516821147566234),(1446,4021727996733640753158),(1447,12953518141),(1448,11584893080700599877643),(1449,132504104689837),(1450,120410079993883),(1451,12765709898993713274909),(1452,139104395952309),(1453,9335169527061367455956),(1454,12214255663),(1455,29319845722916825407553565),(1456,102816283836555),(1457,1139540462862213293),(1458,1139543212715376813),(1459,13288988831),(1460,4464548965583463874585),(1461,29319808829440772280672285),(1462,132504104698001),(1463,132506990485703),(1464,132506721984657),(1465,132504104665233),(1466,923349533773119624),(1467,139104395796679),(1468,1715924790516842528),(1469,37783211944482009621430304),(1470,1445673074652561422),(1471,299610809352780439751368310816),(1472,29319845722916825340444701),(1473,1117025214578589865),(1474,73146911988722182323912850),(1475,8929066404872709161106),(1476,16107618358),(1477,11806479223652350337056),(1478,16175087821),(1479,138554572824763),(1480,188022327369750),(1481,139104395993289),(1482,64383048328715367900954771),(1483,96768433111086),(1484,247603725590029681966163705866),(1485,1589839395187032124),(1486,27506309415048039130251290),(1487,122407096840658888262115334),(1488,11806479192865622065184),(1489,8929070911221921120426),(1490,9298140884736309698590),(1491,1139516266358054976),(1492,7084346957107501006992),(1493,122105197422654854925770786),(1494,1558357077607989274),(1495,13758750865),(1496,960671696029296940649682370594),(1497,1860098252708995154),(1498,1139544862049927341),(1499,10551785325185745502233),(1500,1139544862318100653),(1501,851283146058317978),(1502,1540279456911474763),(1503,10671571089),(1504,1558354328828919834),(1505,9298249016216001405142),(1506,102816485294234),(1507,14564376778),(1508,6973684503214254375056),(1509,139104597057709),(1510,1008927827197264073),(1511,100067303571598),(1512,1094478076094881962),(1513,106114684625049),(1514,106114214731921),(1515,106115490029721),(1516,15100985398),(1517,12214599734),(1518,819708464468508697),(1519,1425511),(1520,128106662256808),(1521,70427898814747242390536340),(1522,128105319817359),(1523,103366643761299),(1524,869296444452053046),(1525,10551947455322220896270),(1526,1441255788969852960),(1527,86871083065377),(1528,14429593735),(1529,6789199049178161004692),(1530,132506990272685),(1531,1135012671898673324),(1532,1135012671898673329),(1533,67707778714526292569571424),(1534,873796744135131270),(1535,14630469679),(1536,7158124910807975280774),(1537,13087662239),(1538,118209245339783),(1539,11806208973588706598929),(1540,1135039063399309484),(1541,118210050646163),(1542,15168397482),(1543,111829918476942290041921591),(1544,13556883499),(1545,11409399883),(1546,11437499272096421175334),(1547,96218677321867),(1548,16912449583),(1549,14020088512500852424796),(1550,1089992620221554834),(1551,1008906378531954727),(1552,67705712652168439335567456),(1553,15638012046),(1554,8043496572600890507354),(1555,128107467563142),(1556,6973707030560253272199),(1557,119311374540934),(1558,12617969311018801094687),(1559,1008911880251637793),(1560,1080966175754420251),(1561,12987070831177165439005),(1562,160949132097932079029763121166),(1563,132506319282349),(1564,26296202859679909463449614),(1565,131956428898406),(1566,8929021365024385925136),(1567,1089970077414260850),(1568,6826119563322866843712),(1569,564559297937638673671957897362),(1570,14698274961),(1571,986391134678106271),(1572,96217938993287),(1573,8412526042313250930856),(1574,7158183480145401471146),(1575,465521978694990563564387024926),(1576,810742502202261534),(1577,76473487157030168680571050),(1578,9335169527061367193780),(1579,7084337941660231131200),(1580,37783396492986990186684445),(1581,864791740279365696),(1582,7084391984856363483200),(1583,986399381686542483),(1584,102816753819818),(1585,101716571013289),(1586,139103389049005),(1587,139103388950701),(1588,842269349196808334),(1589,8264857502583775559738),(1590,1008908577354244154),(1591,139104396050608),(1592,788217355763310608),(1593,788217356300238983),(1594,37782510941183411468107802),(1595,8929205985121787617370),(1596,1139547611231781052),(1597,124258371461295),(1598,842269348257185927),(1599,564558995558641345920847175850),(1600,138553297944777),(1601,138553566380233),(1602,136902151110825),(1603,15100256345),(1604,2535548817783202240660741470543901),(1605,14698594504),(1606,132506319184045),(1607,61356379956211997005307926),(1608,1139547610761617589),(1609,139104060145757),(1610,34760011924705551143452694),(1611,132506721837225),(1612,139104597450940),(1613,9150422813659485626426),(1614,103366643605651),(1615,1117015867252736089),(1616,8929233021562488823895),(1617,106115154436265),(1618,1026944423790395545),(1619,8892199937224012447774),(1620,9187347845151808798750),(1621,58639839069350577686372486),(1622,112163810541709),(1623,16174915754),(1624,109413622153383),(1625,87421443252359),(1626,1135030262003892257),(1627,37783211921949165929889821),(1628,114852565094406981922816029),(1629,128106460790951),(1630,599229175598796675348692066443),(1631,99517480624262),(1632,2398346971400487747601),(1633,864744459064320025),(1634,828762948696850455),(1635,123154966913126),(1636,1026944424662884552),(1637,9335169527061702738093),(1638,100615985512601),(1639,80273610948655),(1640,13490184327),(1641,58639654547857848767987850),(1642,842268248410013742),(1643,96217938968721),(1645,11745288327),(1646,114852565094406981989916701),(1647,4624869764775942602002249773301894),(1648,8412584591307564245134),(1649,1116991675178483832),(1650,846818694760842776950768074774),(1651,940910601334199779885021052988),(1652,1794183),(1653,74962292980016535538368664),(1654,139104395591853),(1655,981871590588473482),(1656,1085473625417834557),(1657,102816485335194),(1659,13651113095330339184727),(1661,124806650757288),(1662,8412557571359201657000),(1663,9298249016208954138736),(1664,1117012562744901725),(1665,1089990964980629597),(1666,9150404784419448447030),(1667,1121502422705234089),(1668,111062554108075),(1669,873801694353686703),(1670,16242278570),(1671,1085463728873414798),(1672,103367622207080622914215958),(1673,824254950485901447),(1674,846779546565165203),(1675,1135039062660751530),(1676,132506721984681),(1677,16107421726),(1678,11437499272096421175318),(1679,8375664084311025746090),(1680,12987052816778924843040),(1681,810742502202212376),(1682,1026919682631098536),(1683,119850727104539),(1684,10552519497137359413262),(1685,1974501),(1686,3039519),(1687,1139544861982597307),(1688,8892141388229699272872),(1689,96768767647783),(1690,963853886832238615),(1691,16643981359),(1692,98967590600806),(1693,5387097863744826122273),(1694,83572548182049),(1695,86867525984283),(1696,837719562362544155),(1697,7896044219949998620695),(1698,963870386016215063),(1699,5608057922228349820951),(1700,1008885483583037465),(1701,6641602578040524382241),(1702,139101174431925),(1703,1094476967924981783),(1704,11437373169657520111647),(1705,11843201538727830872090),(1706,11806208974138932191257),(1707,15033172015),(1708,103366643826863),(1709,711652310853885985),(1710,106115489980561),(1711,1085463728873529489),(1712,106115489964177),(1713,15101141191),(1714,309519770017737215563647942678),(1715,7896044216647773003834),(1716,16174669997),(1718,123315045737123898500644930),(1719,124259512172683),(1720,1085467577566945423),(1721,1794063),(1722,68916815309192502525018267),(1723,96217939001489),(1724,96768768458891),(1725,96768768688267),(1726,14765744275),(1727,12618469225971206258775),(1728,100617126535303),(1729,1139541012886437984),(1730,1085467577567010986),(1731,9150404794861318774800),(1732,14362222678),(1733,7651336278),(1734,596758430023459518457370312736),(1735,1135039055009423421),(1736,557110800890329562071922311200),(1737,1080983764852793371),(1738,12765583798204147130397),(1739,8966081495708430155833),(1740,96217938968603),(1741,68916815340722098231640222),(1742,14698274975),(1743,963817603619627025),(1744,299610809352780439751368302624),(1745,8043744286519219970071),(1746,1468229559589068806),(1747,124258371362955),(1748,119857371897991),(1749,20771215915288153484462613428554760226),(1750,1597610),(1751,132504104665263),(1752,10603585566),(1753,833262699832221841),(1754,963817601472126993),(1755,16107880534),(1756,79171347292193),(1757,963853889651286044),(1758,55314186107630342338822174),(1759,98967590600732),(1760,1080962878159519856),(1761,139104395698349),(1762,12886327360),(1763,12885426223),(1764,864744459064320031),(1765,1026919682966642856),(1766,1049464069583937707),(1767,837722860897443871),(1768,1794119),(1769,10551803340134145040398),(1770,1139535513248047272),(1771,9335137993614752719025),(1772,10551974491763392094230),(1773,708177872841491411418101317646),(1774,139101174407321),(1775,1008859095303970833),(1777,36573585121568230725640221),(1778,106115422855313),(1779,131956428505135),(1780,864774697848676383),(1781,711652310518341665),(1782,981883686357368922),(1783,86871619936289),(1784,626466575771405937512113602728),(1785,626455997486016870419141066920),(1786,139101174341777),(1787,76473708765689469166108846),(1788,1135043453593067613),(1790,711652313672720417),(1791,684603224963620951),(1792,1080947480969617441),(1794,9298140900131283918875),(1795,1540309143792574486),(1796,284753715345052498618726211606),(1797,120408805466259),(1798,76473708765663080417181743),(1799,13288743051),(1800,12281905238),(1801,623994927855135657299798253600),(1802,1966127),(1803,10200932376),(1804,10552519427318371049494),(1805,96767694741644),(1806,8338838155103873089670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29b6088810d035d 0x2a7a1cdc39b1c29 0x1d0444e885919fe 0x29b40d8834699b3) (w 0x5d44b7802b197a 0x29b60ab8a7d02ee 0x32f635b81950e51 0x33d6433856310d1)) (q (w 0xcfa118c2311a49 0x1b9c6f842ef85de 0xc541878add19f3 0xd844cb838301b2) (w 0xe8c54b4add8736 0x17ec2fb845b09d6 0x8fc7064d6b838e 0xe6e2df8add0736))) (q (q (w 0xe6a56ec30f1a99 0x158c43a439b8b86 0x37861cd8d569a9b 0x22643b08adb0e7d) (w 0x219a56dc9d710ce 0x1e448d893f1ba2 0x159c3c2871b0e7e 0x37462b38894927f)) (q (w 0x120470b493f927e 0x2b2a49fc27d127e 0x2c742544df181de 0x320c6fdc5030953) (w 0x38360888a369c07 0x21a270fcc9b1001 0x2941c34e219652 0x41418b80c702f2)))) (q (q (q (w 0x388e09f8768814b 0x4dc25784d31b7d 0x254c68880e902ea 0x2a7c21186e10d2a) (w 0x22446718ded0f46 0xc3c61f87bf1a46 0x2814257489185ea 0x1bc434a89531a22)) (q (w 0x1e8c26984230cda 0x1efc6918ce31bda 0xd241ae8dbf187e 0x1123dfc8910706) (w 0x31c0bc8025014a 0x2964a38105125e 0x251c5a98a6d0f7d 0x32fc17947bf814a))) (q (q (w 0x30a40bc4891859e 0x2947014a058222 0x12a2536cde11c2a 0x130a254c50313b6) (w 0x6ec0aa817700c6 0x2c746fd8397073e 0xe1c502823306da 0xe5e70580a50706)) (q (w 0x17fe11f8cfb0bfd 0x140c2c183d71bf5 0x17fc14483850476 0x1efc5368397061e) (w 0x378470a8947014a 0x1c540c28738814b 0x61438043978efa 0x17fe56687268b07))))) (q (q (q (q (w 0x1c563c3817d0ec5 0x1efe28084df1949 0x1c0c3a48191127d 0x160a4edc0a50e4e) (w 0x24fc2c1c5ff02fa 0x12a2052c9db014a 0x29444b44a98522 0x38541cd8d570952)) (q (w 0x220456240a58ace 0xd740e485030742 0xe0c1c38233128e 0x2a442f544a9862e) (w 0x14044e384c50762 0x71c1a48c190b3a 0x4d424e847701d2 0x24bc06e8109008a))) (q (q (w 0x21d4254836d05b6 0x9f41cd83870466 0x2dcc4a385670706 0x225470a80a5062e) (w 0x16fc2b388970ace 0x8fc6f98df6814b 0x4d656e8947137a 0x385409a83611bed)) (q (w 0x170c2df80a5047e 0x4d65c8882c814b 0xe6e2818a89159d 0x219a254c23b0ac1) (w 0x15249fc761027e 0x158c44b49c784f6 0x268a536c89d13b7 0xac40d84a8983b2)))) (q (q (q (w 0x2b366a688769523 0xaba4ecc21513b1 0x337440642af8ac6 0xabc44d889f0ec6) (w 0x278427d86b1131a 0x200423e8804855f 0xabe1578db6959f 0xabe157847d1b6d)) (q (w 0x2014614cc590eb9 0x21f4428887910c2 0x2e3c62642af855e 0x120439f4b8f842a) (w 0x2f0c4014c5990ae 0x233437086950faa 0x202c6a184810b3a 0x2004409880f101a))) (q (q (w 0x200659188110e5e 0x1e1442b8bc315b5 0x23365918563112a 0x26c44c68bc31c41) (w 0x1d8c5a3862b0cce 0x1c743a08c310f0e 0x233444d889f10b2 0x33743a34adb9646)) (q (w 0x200265fc7250e86 0x1582400ca6d15b6 0xaba56dc35f042a 0x2b6c4bf42af9786) (w 0x2c8c400835d06be 0x25fe4d580549003 0x17b42f484d9022d 0x2c5e58b825a9a23)))))) (q (q (q (q (q (w 0x16021edc3db0089 0x45a691c40f184e 0x31dc2f685e909a6 0x17643434c778bd2) (w 0x17a4262859d1a87 0x2c8c4ec4d4d8bda 0x2c8c56d827504f6 0x276456d838493b3)) (q (w 0x276605280551646 0xc3c62085631b81 0xc3e13a827b06e2 0x2c8c5668d3d055d) (w 0x1dfa56dc28114da 0x31065f787171bbe 0x29b46208b23055d 0xe0c1b680dd020a))) (q (q (w 0xa0413a8adb062e 0x8bc11d8d0c855f 0xabc551838506da 0xabe052805513b2) (w 0x27447f82c91801 0xc3c1c18a051396 0x20044ec80a500aa 0xc3c1c1827b0502)) (q (w 0x1ab2187c0a500aa 0x1a62400c5631682 0x128c40086850022 0x3fc0848503093a) (w 0xa041b681c701ba 0xabc18b838304ea 0xc3c05289d900aa 0x21a438a891a81bb)))) (q (q (q (w 0x1d04039809d0f0e 0x29c45e1889b10b2 0x32fa187cb230ac6 0x20066738c9b0902) (w 0x1bdc45f856319b1 0x11dc27f84c51002 0x2332187c349061e 0xc3c4498a71013a)) (q (w 0x1541578a6d06da 0xe1455180a513b2 0x3741c3831705ea 0xa0c5518d3081bb) (w 0x374322894700aa 0x11f442f40dd814a 0x132c27d42af90fa 0x3762e180dc861f))) (q (q (w 0x1d7218bc7150e81 0x171406e44ff82fa 0x96c103833481bb 0x2006684854a8e2b) (w 0x233640585631019 0x227c48dc5631131 0x27662b18d38928f 0x12f2502c56500a9)) (q (w 0x4e419944338866 0x1d9256dc355097b 0x1f6a5e1c74302fa 0x33723edc8970ace) (w 0x6443814c9b89a6 0x160e2c185ff0e92 0x37022ffc2070661 0x158c61d49d993b2))))) (q (q (q (q (w 0x32fe26288e09877 0x158c6634cd9883e 0x216423e8876998f 0x2b3c4084cdd913a) (w 0x342613d838699cf 0x22a44c28ca313b1 0x21b256ec0dd15ba 0x349c3be4ca3899a)) (q (w 0x17140524d319a7e 0xa0c3e840a580aa 0x37456e80a51b6f 0x2b760408d78814b) (w 0x1dd26bcc1af0ac1 0x1c326efcde91bd6 0x158c412419f833e 0x68c6384de19046))) (q (q (w 0x6843944c5798ae 0x1ab42b1868498e3 0x41462b81789bd7 0x132c5bc88d298af) (w 0xf9c59885d89be7 0x382e0cd87629bef 0x11f4710c5c50189 0x20e04182c89c4b)) (q (w 0x1dd2713cc031801 0x317662e8dc99b92 0xd0c1a082b1035d 0x36f60828dbc9c53) (w 0x2c22715c14f0d6d 0x130c260841f098a 0x13144e7899e9613 0x2aac0cf8730939f)))) (q (q (q (w 0x36f40ba419f999a 0x1cc2716c7290d06 0x5e43a98105032a 0x4143924e2f80be) (w 0x3346de87289c63 0x12bc222867e9b7b 0x54447844458962 0x1a24182826a9c67)) (q (w 0x5ac45584190ce2 0xc1610b8d6e84d7 0xd1a20ccb411151 0x9aa344c2150562) (w 0x52455d84c9098e 0x10441ee83e710ce 0x30ec3c2830b011e 0x3a407f810d0e7e))) (q (q (w 0x21fc41d87ad09ea 0x23f45ce426b8ac6 0x27062e189c091fb 0x23f620883dd11f9) (w 0x23f45cec41d114d 0x158c43381491382 0x10440478cc69877 0x26a43c28c3b07ce)) (q (w 0x208c27a80c504d6 0x9ae34488cd0ac6 0x23762ba857311b9 0x1a2471285c504d5) (w 0x106445480a51bd6 0x11f44e08ad684d7 0x13342e2886710ae 0x5642b188670ec2))))))) (q (q (q (q (q (q (w 0x9ac20c8deb026e 0x23c4e088fc9877 0x389409b886711ae 0x30ec2b1885704d6) (w 0x229a4e0c0a51152 0x238420889cf04e2 0x35471289c107ce 0x158c411826b1bd6)) (q (w 0x171461d80a50832 0x66c0c7874884d7 0x1e12453cdc90833 0x38b24e0c823031e) (w 0x116409549cf8342 0x66c3b04459825e 0x9ac2b18c3b9046 0x63c341426b814a))) (q (q (w 0x315c63846838f36 0x4344d44c578f36 0x22a45a086ad18e3 0x18ec14b4cc784d6) (w 0x41466b8b3714e6 0x23c41a78b690e82 0x54c0aa880d0ec6 0x34033805f00ca)) (q (w 0x1c520aac8250022 0x1ae404e82978c1e 0x2e0427d834f04c2 0x38cc712880d0ec6) (w 0x20940aa86ad029e 0x22a40528cc7026e 0x104054415584d6 0x1ab434488a88083)))) (q (q (q (w 0x170c44d471584d6 0x2ef42594b698846 0x18ac31689b112f2 0x2da447e80731212) (w 0x21a42e2814910b2 0x9ac40681550f0e 0x13ec61886f29703 0x130420884c500e6)) (q (w 0x2d0438a8b8107ce 0x22a413581550f0e 0x2ef62e28cdc8e2b 0x1c5613584f50e2a) (w 0x171442c4cc795a6 0x23c456b8b691b93 0x2e0409b815910d2 0x331c35684f5177a))) (q (q (w 0x1bca478c26b0e2a 0x131420884fb00e6 0x2ef447883e711c2 0x13d466386ad01aa) (w 0x4dc13581550f0e 0x9ac4128e0b0e2a 0x158c44e4155814a 0x5560aa8a6c84d7)) (q (w 0x1f3208ac0910229 0x6ac2c746f38ace 0x2c8c58f41a98352 0x22c238acab10357) (w 0x280444847cd80d2 0x22c626687609123 0x2254478c47d05ae 0x159c3d6883b10ae))))) (q (q (q (q (w 0x6c2558c0550b8a 0x8541a3854d072a 0x2c8c5588b698d12 0x219a558c5c30e2a) (w 0xbca379cab10de6 0x2da437940ff81fe 0x1bce2e187151646 0x202a38ac79d075d)) (q (w 0x170c0d5479d8ace 0x2ac623e8e128357 0x1b74523822f1995 0x16741a88df29703) (w 0x3882663c899177b 0x1545918b811562 0x170c0aa80a50de6 0x1a1c5de895a9c17))) (q (q (w 0x17325dec79b0f2e 0x1a5445f87dd0a3e 0x132c27d86af0d66 0x202c40788130b3a) (w 0x282c2c44e1388fa 0x2b5c357814913d6 0x26c45e0458989f6 0x23f403989090c56)) (q (w 0x14942c48ba50292 0x23f22c4c4230762 0x376c0a48bc180e6 0x1abc27d84cb174a) (w 0x1f7434e86950c66 0x11f45de8c710b12 0x108c0d58e0b1c26 0x162637980a5018a)))) (q (q (q (w 0x11f42c48cc71045 0x1bcc05280c51c26 0x17b41f987c08b13 0x22e407c890915f2) (w 0x1e243198953131a 0x31c435c86af0d62 0x228c265835109f6 0x384c2c488270f6a)) (q (w 0x31423e8bbd0166 0x29437981ab1c16 0x1f0613f857e8b13 0x25542628b591012) (w 0x151c1ee880f0846 0x4a404cb230aa6 0x154c5ac89770f82 0x254c57c878892ef))) (q (q (w 0x2554357842318e2 0x20244bb84c509f6 0x151c1ee8395035e 0x162453d8553148e) (w 0x1bcc05280c508fa 0x2c8c0aa8e0b0356 0x1e9a0d5c5c30b8a 0x16265ff80551682)) (q (w 0x16741a889e116f5 0x200c40d84f510de 0x2026062847d10d6 0xaa4198834918a9) (w 0xc4407f42a98532 0x9441bd830b0e72 0x1f04009857f04c2 0x1ae433d860f0552)))))) (q (q (q (q (q (w 0x291c262820709f6 0x35a440489770aa6 0x11f45ff80550b12 0x29440d8155018a) (w 0x1bcc0d5880310ca 0x3fe2e185c51646 0x6ae523822f0db9 0x1a6034800d1621)) (q (w 0x2c422c4caf71c51 0x1a245b483ed87da 0x3fc2e287c50d13 0x1bce05288231646) (w 0x29f471480690685 0xfb600683ec80d3 0x7840fb8af10af5 0x1304068854305e6))) (q (q (w 0x2dec17a84c5097e 0xac41a3859d120a 0x306402a8ccf1ba2 0x154034834907da) (w 0x3fc59181550d12 0x9f2034c5c50de6 0x1a402a85c508fa 0x2da410a8d6e80d3)) (q (w 0x1a607f8b2300d2 0x7862a983e70a8d 0x1a459180ff02aa 0x1a459181ee80d3) (w 0x131454243ed81fe 0xf9c2a384c10a9e 0x316c41584bf8b3a 0x3532344cb23104e)))) (q (q (q (w 0x13042a784c516f2 0xd441f38b410a8e 0x1a2459184bf101e 0x94c21a8d22897f) (w 0x1044261854d12b6 0x2c8c25f83e71682 0x55407f806907da 0x1a40528e25014a)) (q (w 0xb4e16989d280d3 0x1a21f6c54f16dd 0x3fc0aa8b2303c2 0x2dbc20740698b86) (w 0x7865de87a681ff 0x12fe41584d90ea5 0x256c49d842318e9 0x215a344c7a70d0e))) (q (q (w 0x20ec433889505ae 0x21ba379c5670f5a 0x153c1a484b11a22 0x15342a48be707ba) (w 0x26343798055042a 0x13ec35786b112a6 0x28ec09b86890b6e 0x1cc5f546899646)) (q (w 0x188410a825b1156 0x25443bd805504c2 0x214c3ac814f0ace 0x215c42d87a1105a) (w 0x1214427893b1032 0x171434482af08fa 0x2c8c51d84f5014a 0x11f4498462180d2))))) (q (q (q (q (w 0x1e6c49d835b09b2 0x1adc2e2868712b6 0x29451d862102b2 0x1a2310cb2300d2) (w 0x2ac4062468995a6 0x7a411382a28de7 0x2e2c56086df161e 0x221c451876515e6)) (q (w 0x19ec307898d104e 0x2b5c35c86b10846 0x4dc70985b709f6 0x15fa3d3c0c50166) (w 0x1f1612b8251162e 0xcd42e6821d0a59 0x19ec30788bf1742 0x153c2f486fb0dee))) (q (q (w 0x135417987c50a92 0x2dec17a830709ae 0x200c2ce835112da 0x1e94433886b10de) (w 0x1543d3881b1062 0x2c8c09b82e10de6 0x78406680d302aa 0x1a405286210d12)) (q (w 0x18840528e250b8a 0x1a264b48e1c83c3 0x16745bd84c507ce 0x1a1c4ad879b06a2) (w 0x24c2379cb230f2e 0x1d4c25f87a786aa 0x12fe3fd88271056 0x2dea404c35b14c9)))) (q (q (q (w 0x20243a889cd197e 0xa8c10e83349013 0x1ae41848c890c1e 0x210c3da8789101e) (w 0xd6c61987d70896 0x144408b85a30b3a 0x81c46a41179012 0xf9c470854d098a)) (q (w 0x12fc08b8813139a 0x1bcc05980d502a2 0x38945918a3b026e 0x294170862103c2) (w 0xe540d7411780d2 0x154c5238a3b0a8e 0xcf46b58c5483c3 0x13d45918553148e))) (q (q (w 0xa8e08b806902aa 0x78225fc2f505e5 0x2c8c03482a302b2 0xdea0f0c155022e) (w 0x1a7c17942a3897e 0x15fc25882511bda 0x13ec35787c112a6 0x3344bb847d098a)) (q (w 0x17140d780c501a6 0x151c5fa83dd072a 0x154c5238b811476 0x2c8c0348137014a) (w 0x18860f08155022e 0x12e45ac836b0bf5 0x154c5c0854717ea 0x2c8c08b81e10c42)))))))) (q (q (q (q (q (q (q (w 0x170c0348155014a 0x68c0d086fe80d3 0x67c0828aab022f 0x4144e7879a820b) (w 0x4160b3896f02ea 0x4140cfc5671381 0x78603480a500aa 0x31740a9819b1c55)) (q (w 0x66c0d08e3086d7 0x12e602f8e2f02f2 0x68400b8dbd1565 0x12e40b3879b0346) (w 0x68c0468700802f 0x3340bc8dc70336 0x1540528069002e 0x67c02a401783c2))) (q (q (w 0x5e03480a5002e 0x171458b8c270af9 0x30bc142808f0826 0x5c082819f89ea) (w 0x416052815500d2 0x36e43a981990e19 0x3340bc808b03c3 0x343a25cc4b918ae)) (q (w 0x12e40cf457d811e 0x5c03480a5020a 0x1a63ed801782aa 0x41600b86bb1682) (w 0x67e0828c7100d1 0x104425cc4231759 0x1a9c485807310ba 0xc32310c1490c1a)))) (q (q (q (w 0x2b5c11381e908fe 0x2e8416385ed06ee 0x5240c783510996 0x1a7c662430d8f16) (w 0xf7467182a91576 0x1f0426282070f8a 0x289c4bb8a470a8e 0x1be46b4830d114a)) (q (w 0x204431086790cd6 0xb8442e842316d2 0x67c3c5818f0ad6 0x41400680a51052) (w 0x2284591815500d2 0x170c2e2801710da 0x140454e850280d3 0x55604e8e26820b))) (q (q (w 0x2f1a0cfc213068d 0x85414942a987ce 0xb2604982c8861b 0x29da310c9f30bd1) (w 0x11b43c7469f826e 0xd2453b446d8916 0xe541f1848a8de7 0xe4c2aa848a8df3)) (q (w 0x124437c840f152e 0x13cc53147c189fa 0x1f161448d2489e7 0x1bfa3edc48b0a05) (w 0x44c5a14809832e 0x64c0ce870090cb 0x2026404872491ab 0x27d2485c1b91af1))))) (q (q (q (q (w 0x242a4adc35b0b3a 0x8d4038490b8366 0xc3211ac0a9015e 0x15242bc81fd045a) (w 0x54c356430d8afe 0x84c3834969829e 0x25de2dd8ba292df 0xe1c1c289e71281)) (q (w 0x221442083ae9283 0x274e0a98aaa939f 0xcb2404c8d51011 0x2a343f049e79546) (w 0x289e711886e93e7 0x1c060c581810e01 0x1a8c531c149095d 0x35243bf4a659172))) (q (q (w 0x1dd253dcdfd0e76 0x2a163a9873102fa 0x2ff2546c1870e49 0x3b44574a9d8226) (w 0x67438b4ab19aaa 0x314208bc1170e76 0x16042bf85350aae 0x2bde2038a9695e3)) (q (w 0x1bbe200863b0ddd 0x2a32588c2710e35 0xa641984a8d8302 0x2d0e1918d08962f) (w 0x2b560c78ad515f1 0x278e09f834f13c5 0x20743ae81810efd 0xa1412e4b79914e)))) (q (q (q (w 0x2eb61d18bcc96f7 0x2b2a5dec553152d 0x2582595c34f1656 0x23ec4124bcd8922) (w 0x1c9c0c9874891f7 0x140a542ca85151a 0x4ec5db4a8d892a 0x2fd613f81da976f)) (q (w 0xddc13083491899 0x1d240cb870298ab 0x315662a837a98af 0x1f1214ac2951551) (w 0x265c5de47c5851a 0x1c063808c569553 0x2ef664d8a350dbd 0xbc40d8802b04bd))) (q (q (w 0xac6894c578562 0x3514279877098b7 0x3176141805489e7 0x11aa2abc5571619) (w 0xd54405497b92f6 0x57453e4b0d8ec2 0x31c601681e282bb 0x177a63ac95715b1)) (q (w 0xc7c62549c99392 0x2f9412d4325864a 0x22e46a04be584b2 0x134c6474c9b82d6) (w 0x32fe2498502991f 0x301a552cc831549 0x140a5bec13916fa 0x30c5034cc5956a)))))) (q (q (q (q (q (w 0x2dc50340c38886 0x2dc0b54443889a 0x1a1a05bc0eb0242 0xb24075c10301fa) (w 0x11363b281950e86 0x281e191831d187d 0x1e24663c1830ec9 0x23438f444d889a)) (q (w 0x1e240bc87650332 0x1f62226c44d198e 0x140443c4cc78aca 0x343e5b380549a13) (w 0x412688c28d1569 0x21e44228889011a 0x1c7c5e18789089a 0x4163a187650322))) (q (q (w 0x11404980eb0255 0xe0c16d89070822 0x281c61f817f0f12 0xa44144828d0e3e) (w 0x10ac20387650afe 0x22242818501158a 0x113443c892f108a 0x28c402a4045820a)) (q (w 0x14042158565080f 0x21e44448503125e 0x414022889b089a 0x2d860a98b609787) (w 0x344e38f817f0ec9 0x1d940bf8c3d198d 0x11444d8371070e 0x344a022cbc30f12)))) (q (q (q (w 0x331e0828a07050e 0x1d940bf80b10e3d 0x4a466383850472 0x1145038bc30f12) (w 0x113443c8503020a 0x209c0cb8764808b 0x140a082c71f008a 0x5e4075805b024e)) (q (w 0x113443c808d02ee 0x6043b240eb820a 0x11441380eb0f12 0x140c1e8890281d7) (w 0x1d0c0c98764820b 0x116022882701d6 0x24d2075c311187d 0x16fc06e4127811a))) (q (q (w 0x11360ef88ec8253 0x6c2503c2390161 0xd1a5e1c91f012a 0x97a663c2b1019a) (w 0xbc467e825904d2 0x5c41442698426 0x31a4539800e9a27 0x108c2594d238426)) (q (w 0x351616a85f89a83 0x12ca503c233140d 0x2466f4d498d46 0x17411e4cdf801e) (w 0x349202ec4110156 0x2e8a055c3290642 0x35243b6423d98c2 0xc842ef43298276))))) (q (q (q (q (w 0x8a411183348edb 0x27ce57d89f29a9b 0x294a3e1c4e90f85 0x16f44174a53853e) (w 0x5246a4890895f7 0x203c64a88029aab 0x349c55f8e189ad7 0x15742798a851ad6)) (q (w 0xcc5928a671352 0x94c20983b1184e 0x349464880c50356 0xebc523845d040e) (w 0x100426283491b86 0x1b8c2fa85f707ba 0x14d42ea85db0aee 0x16fc2dd8d2b0a66))) (q (q (w 0x24942de87d10d7a 0x154c09e85b08357 0x34ac2de81ab07c2 0x14ce2a988e28357) (w 0x326c40141ab8356 0x61c4b8455d9c32 0x61c55845b181da 0x176e10a8c548bab)) (q (w 0x2cea558c1fd0a75 0xc0c5434b3b8902 0xf7c3488208950f 0x87c02b83f107bf) (w 0xcdc1998a630966 0x1b6c36c860f0d4e 0x9da348c1490b1e 0xf9c2614277841e)))) (q (q (q (w 0x313463f83869937 0x365a63fc2150506 0x13f44284d6b8b86 0x25b426284d908ee) (w 0xaa427e496d996e 0x13642698851109e 0x18e2154c85f098a 0x2cf429681cf0076)) (q (w 0x594035822b0d8e 0x25b42d082a90bda 0x65c311898d10ae 0x1d6442f86730cee) (w 0x4dc1a4836306ea 0x1e8410a8b03067e 0x2064130856b105a 0xafc14287130506))) (q (q (w 0x37201dc85d093e 0x37c14883870632 0x140a06ec0c50072 0x65442885011a22) (w 0x1e8c3ac83230e6e 0xa446f28aa3070e 0x140206fc0dd105e 0x274c49d42a9998a)) (q (w 0xc663bd89991966 0x37c40c80dd0302 0x20643ac81930e6e 0x296c05240dd81be) (w 0x285a06fc03905c2 0x37442c8aa30502 0x2aac03880b081bb 0x5f43bd8aad03fe))))))) (q (q (q (q (q (q (w 0x1d640ca8851190a 0xa2c1c383230e6e 0x37c6f280dd0f46 0x24ec04280a686eb) (w 0xdd40a9814f00e2 0x5f4428877b155a 0x7fc3ac8737032a 0xa2c64283870646)) (q (w 0x37c6f280dd0f46 0x60418c8736810b 0x21440c80c50326 0x6643ac40858eb2) (w 0x376042871310a2 0x1d640bf89070ef5 0x29206fc0850e26 0x6443ac40d981b2))) (q (q (w 0x1c4c06f83198e6e 0x31c18c40df810a 0x7ec06e80850e26 0x1dea063c315070e) (w 0x21438980c71b6a 0x31c14e8128818f 0x264449d40c781b2 0x6443bd87371332)) (q (w 0x31c01c875902fe 0x31e06f80850e26 0x1c4c0638d9f1031 0x160442c4085810a) (w 0x36645e816c818f 0x8341af82751899 0x37e580830e81bb 0x4a61ae835f0f45)))) (q (q (q (w 0x8ec6328237171d 0x96c6388258853b 0xaee06b82ba862b 0x12c218cc92f12c1) (w 0x2b242fb4375899a 0x85452345a186c6 0x362442c80390c73 0x1c4e1418d848cef)) (q (w 0x1d6239bc5c90b8d 0x177c42884770fae 0x318456485771392 0x98442a882f0a92) (w 0x217442c8215093e 0x216450a83148eb3 0x20643ac82151b12 0x19dc42f8d890072))) (q (q (w 0xe0233bc73710ba 0x83450a83250252 0x19dc389828310aa 0x216401c873710ba) (w 0x230a094cb231b12 0x261c33bc2610a52 0x1c4e2bf857910ba 0x19de2bf86770af1)) (q (w 0x2143d185b30e25 0x154c2fb859b1032 0x1e8c1b18d8910b2 0xc0c46545b38072) (w 0x4a609482b68e27 0xade14689ed0701 0x216401c87a306c2 0x26f442c47379b12))))) (q (q (q (q (w 0x154c69747599b12 0x21643ac87370b5a 0x1cde01c81291b12 0x19da0edc09b03b5) (w 0x261c2a98759810a 0x21642cd85a910ba 0x1cdc40c81291b12 0x21542f98b828b53)) (q (w 0x216464c8a550b92 0x4a42c28a191b12 0x16ca2d4c7a30b52 0x16a639b85a9037e) (w 0x166c42e89870eb1 0xd942af8bb918f2 0x4a46c488590b52 0x16a639b88190072))) (q (q (w 0x4a42c2856713f9 0x263c10a8be48b67 0xe42d98055065e 0x1d666b581288e6f) (w 0xee3ac85bb0075 0x4a43f3831517f2 0x1cdc6c488590b52 0xe42d98055042a)) (q (w 0x16a413f81008b53 0xe42d98055042a 0x30ca080cd8910b2 0x342c02a45a9948a) (w 0xe441785b30e6f 0xab46ac47598202 0x1d642d98055093e 0x362442c81290202)))) (q (q (q (w 0xec3f341018072 0x4a401c849f055a 0xe66c488590506 0xe601c85b30f95) (w 0xe40808d89018d 0x34742e58c0e8073 0x1aa433080fb185a 0x108c35286d712f2)) (q (w 0x2c3c60883348077 0x1b8456340c786aa 0x7e46e541018ce2 0x13f2094c3850706) (w 0x84c283449f8916 0x16ce66d81788a0f 0x2743834759813a 0x4fc1ba47a18eb2))) (q (q (w 0x85c47f879286eb 0x1d6604e87590f42 0x1e8620b841b1329 0x104420983d10855) (w 0x21a46c984b087a3 0x18ac4d884c509c2 0x1ab45918ae08f47 0x8540ef8be70566)) (q (w 0xd8c1b28dc08f97 0x15823e5c1d90f96 0x33f43668b03067a 0x1f2e3e581d9110a) (w 0x8bc11d86cd0a91 0x21042c446cd8f96 0x1ab22c4c6cd03be 0x77c2c480d315c2)))))) (q (q (q (q (q (w 0x83436682b31646 0x34e366820d067e 0x267435682151a29 0x76444280d319fa) (w 0x34e0ef85890d9a 0x96463182331b81 0x34c31e42b385aa 0xbbe17782f28b13)) (q (w 0x1ab4069809b11d9 0xbba2c4c5890562 0x34c2c482f30566 0x25a40cf40d3842a) (w 0x34c08681110d5a 0xace4578376833f 0x97c62d805f0d59 0x60445b42ef81a6))) (q (q (w 0x337c130835d104a 0x22144208a71166e 0x1d8c09b87870692 0x7640ef86ad00be) (w 0x3a40cf834705de 0x24aa0cfc0d3198e 0x1c7441287870316 0x2041308c430122)) (q (w 0x97c12c8c5700e6 0xd240cf82a705e2 0x331c07488851082 0x17c62b408181a6) (w 0xcfc1a182f104be 0x85406988410102 0x34e1e885028103 0xbfc3fd419f811e)))) (q (q (q (w 0x128c66442a79022 0x12541d042ef8a06 0x2032178c503158a 0x20722c4c8690292) (w 0x2c0c02a463d9bd2 0x2d8410c8b848d9b 0x2962df80a48433 0x34723e5c95915b5)) (q (w 0x175a3ebc46912e6 0x16442cb8d2f0a82 0x1f9e2d281aa8a83 0x291c36e822d0fa1) (w 0x20be1f58da6845b 0x2bc058805900e1 0x158c523889a80b3 0x1f42058c8951646))) (q (q (w 0xbf461a48419616 0x96c0f888ec909f 0x210461f41f1842a 0x217e35e854890ab) (w 0x221617e81870f91 0x128e24e84a30bc5 0x178e07d897b01c5 0x272a457c2790dcd)) (q (w 0x62439f45338a66 0x18f245bc78510ea 0x1cec3bf863d830e 0x253c46948bd9bbe) (w 0x101465648c386f2 0x1c6c1ad8cc09277 0x253e41188990ec2 0x25b64128d8f06f1))))) (q (q (q (q (w 0x30ba4b9cba50efd 0x330438d4987814e 0x1f3a4c7c8230f0a 0x8542a4474d8e9a) (w 0x1da46e9878c8f9f 0x132c53249919026 0xa1c1c3499d8846 0x274e1408386937b)) (q (w 0x11fc4f6c0f108d1 0x2745578938942b 0x291665d8580942f 0x334a52ac4bb0d31) (w 0x2ab604e8c031682 0x2b2a557c9530961 0x34ac4dd47cb8f96 0x298c2c388d29377))) (q (q (w 0x26c44c68333158f 0x24240a4862b0cce 0x14d464b4acb8996 0x2b860e18c5295b7) (w 0x5ea580c365187d 0xc6c179417b8132 0x12ea0eec10903ba 0x145c1184b0b8112)) (q (w 0x270e70789c28463 0xdfe145832306fd 0x1d4c3ba817f0e19 0x14640d547018e02) (w 0x18f608d863c8357 0x213a59bc17d1be1 0xa743e7484f830e 0x25de2df8976853b)))) (q (q (q (w 0x1b8a54bcd2b152d 0xe8c57b4b6193e2 0x7260e48cde95ef 0x2df20d3c1a71731) (w 0x14643f34b7d8302 0x128e25284a28fcf 0x30a4e1c0051385 0x54c69140c3871e)) (q (w 0x86600682189707 0x111252ac00b14a9 0xdcc30f44458a22 0x2e1604684108c3f) (w 0xa7200bc5c9002d 0xeac57b429d986e 0x2e0e0488b8295ef 0x10e25c7c10318e5))) (q (q (w 0xd841a08a8b0a82 0x296652c87708a83 0x2a2e3ba8b7f0efd 0x1d720ebc52303ad) (w 0x158c4404523827e 0x8e411d85389103 0xd844cb8cf88a73 0x2e6626c875096ff)) (q (w 0x13fe6f784ff0e75 0x15e25dccd1704b5 0x100c2aa857f1b9a 0x17d65da85f497f3) (w 0x302107c20f0629 0x29643c542c18582 0xa9e15387de976b 0x1fcc41282ff1139))))))))) (q (q (q (q (q (q (q (q (w 0x30d617f84a69823 0x204a621c1e304b9 0x31364e6875106b6 0x97a457c27f115d) (w 0x26c4f74bc39786 0x130460e84c298a7 0x2bfe1a88afe983b 0x2f7a114c2290d8d)) (q (w 0x153262bc3e318f6 0x140a118c5470462 0x316e6418b851992 0xcc3cd80650e0d) (w 0x5dc50b8aad16ce 0x6b2632c09d02f2 0x6b6476814f006a 0xcdc1a8829f1145))) (q (q (w 0x340c4514c71866a 0x1fc407d878498e7 0x115622a87d298f3 0x31606280a50071) (w 0x1d7440e81970e2d 0x940bc419783c2 0x2d0c61740258206 0xb1c113860083c3)) (q (w 0xde41bb81e90bda 0x14c10e81a68c03 0xb123e9c3330662 0x78453d42c5878e) (w 0x7cc480825883c3 0xd7c14089d318a2 0x2a14197823f06ba 0x24046ae8a849203)))) (q (q (q (w 0xd741af8c509203 0xd7e1408b43070a 0x2de2177c2ef1175 0xd7c3bc878305e2) (w 0x2a14560435f9202 0x1c9c18587750e92 0x255c53b49018eea 0x2ef614f8bbc990b)) (q (w 0xe1c1c1835d194d 0x280a64bc2f5176a 0x16042bf85290a9e 0x280c1418bde9407) (w 0x1e2c3c2878d098a 0x1e0c3bc89611416 0x2a8c6754a038f12 0xc0c5014cad870e))) (q (q (w 0x280e3b8878b0e4e 0x1d243ba8a85196d 0x32ee2b18786996f 0x1c9c1818cb71406) (w 0x1e2c3c2878d098a 0x1e0c3bc89611416 0xe12501c7710f12 0x314265bcbd7194e)) (q (w 0x32dc1ae8ca717a6 0x1ad459c4b5396a6 0x1e1c64b8b530eea 0x2ef43b98a030ac6) (w 0x1e3426e877d0ee2 0x25843c587850e92 0x280e3c487830ef2 0x19ec4808af71949))))) (q (q (q (q (w 0x19b42b186fb0f0e 0x280c052877506b6 0x25843c684c50f16 0x1e243c187790e92) (w 0x10ac5e349018f0a 0x10ae48087830926 0x140a480c5bd0071 0x2a5a215c5bb0856)) (q (w 0x1de43c18b1d0572 0x10ae68d82b98856 0x273a501c5631621 0x13a427389611102) (w 0x67c45444e79396 0x25820cfc4e7074e 0x2c461c98d2b16ee 0x2c465888d6309cd))) (q (q (w 0x219c3b087050f09 0x2ce64f889ba8e0b 0x21a43c387a317d5 0x131438285630ec6) (w 0xf744548b6709c2 0x2c442098073081e 0x257c2c147059672 0x67c1d38b670e0a)) (q (w 0x2ce44e588a909ce 0x34fc3a8419f9622 0x20844b0413b8276 0x1d5c4b044e7902e) (w 0x114402a47058ebe 0x349c09d88028f47 0xa2c02180588277 0x166593816a8087)))) (q (q (q (w 0x29760108a5d1589 0x2c463ab8181102d 0x2c9e39c82fd1035 0x2ce63c381810ec5) (w 0x2d4e3c584810e4d 0x13ea16cc2d91a89 0x1abc1bc8377058a 0x18ac45586230ce2)) (q (w 0x26cc56c4b77869e 0x36b24d9c4230faa 0x39a64bc5db042a 0x128434c40e7863e) (w 0x8941d7431f8936 0x1cec0cd8730844b 0x64c3ae449b8e4a 0x1fac571877e8943))) (q (q (w 0x2d2452783ae994f 0x1cc49e87fa949f 0x245c45c82eb127b 0x174a5a4c6330cc2) (w 0x27cc5a486eb0ae6 0x15439888290fc2 0x2e9c4154cb78aca 0x1bac18785d3196e)) (q (w 0x20a42438b490d72 0x3b427a863d13e6 0x5325a4c7310fc2 0xbac68e801f009a) (w 0x198448b816b016e 0x174437586330c3a 0x2494415859d1866 0x18f42438799102a)))))) (q (q (q (q (q (w 0x24f205bc0ed09ea 0x198448b82eb1a3a 0x19420a6c0ed0c66 0xf9c51f870d0bb2) (w 0x14a405b8825083a 0x1bac27d85d3098a 0x2d2440d814d0d72 0x1f844148487047e)) (q (w 0x1cc427a863d13e6 0x24942b98824816f 0x174c2ce85291056 0x53624386eb1412) (w 0x1ec20ec3cb0885 0x48c09082eb003e 0x1874330891702d6 0x13ec1fb814d0c66))) (q (q (w 0x121c3cc8815103e 0x53607684f50c7a 0x198448b824d05d5 0x1540a686b90c66) (w 0x20a439880ed016e 0x153205bc9f30fc2 0x94c02a414d8a12 0x150c2b3857f0ae7)) (q (w 0x194659083348c7b 0x357c62480fd160d 0xa4a49eccd71aee 0x326a583c7d11082) (w 0x26864d0843702a2 0x159c590c09b00a9 0x2545ef4b499046 0x1e6c21b8c9a974f)))) (q (q (q (w 0x13725d3cb49174e 0x13bc3c78ac5025a 0x205c4108b79150a 0x31c415412d91c2) (w 0x348423b88290356 0xfb458740c789f6 0x207449184ef09ba 0x26343578de1018e)) (q (w 0x374c31588ab0cce 0xf9c47084c5025a 0x56406480cd0ff6 0x4dc02f879b086e) (w 0x20840398753174e 0x1dd42558b49102e 0x2062063c8231342 0x2f42063c0c70b82))) (q (q (w 0x62c3c3412d86ba 0x298a1f6c8250e3a 0x303a01dc4230076 0x23ac3cd478f8b3a) (w 0x2dec02a48eb814a 0xd44118de10ace 0x2943cd808911d6 0x29470688bc91d7)) (q (w 0x26860a484b29247 0x2dee1ee8b498846 0x5243ba811102f5 0x1e6a5d3c0a5026e) (w 0x372a5e8c0a51c1a 0x4240ee82f30622 0x2d1c19b87310532 0x29441086330c1e))))) (q (q (q (q (w 0x170c41341dd840e 0x77435484b30846 0x206c5d38bd10eea 0x1fec38683dd07ce) (w 0x77c48f809b04ba 0x1e6a0eec0a50f36 0x7760ee80a50c52 0x774188c0a51b89)) (q (w 0x113604d844c83bb 0x23ac0ee879b0622 0x1d820eec0a51032 0x140a188c89906b6) (w 0x31823cdc53d07ae 0x30dc18680090a86 0x14f240cc3b9081e 0x2c8c05288190b7e))) (q (q (w 0x206610085150b86 0x80440c85bf0a75 0x2ac40ed88a89033 0x214a0edc5bf0a76) (w 0x142c431888719ee 0x11f4232453b8a22 0x33f458e853690a7 0xac016857705e6)) (q (w 0x2c0528413061a 0x76c61b8b8d0a2a 0xb62e18b231032 0x225444b88f110e9) (w 0x159c433883b0f5a 0x1542e18ce90b7e 0x1c0ee890d089a 0x15413e802d000a)))) (q (q (q (w 0x80c01b402d889a 0x444668853d03ee 0xb62df802d0132 0x99c01bc9510ec1) (w 0x219c44a88971132 0x2aa20fbc5670e36 0xc360028a470672 0xc340fb8b1d130d)) (q (w 0xebc17981fd1c1a 0xd401480330a7a 0x1bc01683b9005e 0x11345c68c3700aa) (w 0x2c05281db0b7e 0x33a4002800703ba 0x206428a85c31646 0xb622688a88053))) (q (q (w 0x1d82017c02b13fd 0x225444b8899165e 0x170c2b3871b10ce 0x8dc14985bf1082) (w 0x1542c0857904c2 0x1400381dd014a 0x1134016802919d2 0xec44818db08053)) (q (w 0xb621187dd1676 0x374401686950201 0x248c64f8bff04fa 0x77470b8ce90052) (w 0x37ea016c005000e 0xd601480890976 0x22a401a802d1a6d 0x8d2016c5c300aa))))))) (q (q (q (q (q (q (w 0x224002862916ea 0xb6014802d007a 0xa401681df010d 0x100431440298b7e) (w 0xd607789d4805b 0x1be25388ad1171 0x30643c2824b10cd 0x76e2e182bc810f)) (q (w 0x7760528e0d16f1 0x326a0edc1db05e5 0x25ba0fbc0d1019a 0x1d7a0fec005012a) (w 0x9f641087830302 0xa4e5818bf708a1 0x9c0fa801703c5 0x1a5433d85e4857b))) (q (q (w 0x158c3b0430d8d3a 0xee625485488673 0xa7610a829d0ac1 0x11362818bcd0a01) (w 0x12a6089810f0d75 0x2eea29bc945094d 0x15866558b830426 0x155c2bf88010435)) (q (w 0x86e65783e30aaa 0x5e22abcdff10e9 0x4b459145e58226 0x29441418ce11772) (w 0x2443434783842a 0x28fc4354819812e 0x1f666e887d89043 0x179231bc6370251)))) (q (q (q (w 0x33a46a145e58132 0xd6c3b248eb87ce 0x1f445b18b0691e3 0x370c665491f8aa6) (w 0xf745684923960e 0x206463e8686928b 0x25463ec8451029e 0x209c03982611255)) (q (w 0x9a405281f11512 0x11445818b870692 0x84c00680e91112 0x28cc34542138fb2) (w 0x209a134ca3b00ce 0xac476468b86f2 0x33458140318062 0xc4422868717fa))) (q (q (w 0x84c3c440cd8fb2 0xc442288890ac2 0x33413480cd0fb2 0xbaa018c0450fb2) (w 0x158c44a40cd8606 0x13144758c728427 0x154432586ca84d3 0x12c03585518412)) (q (w 0x15860b285ed0442 0x2082325c623131a 0x29142094687827e 0xa0c34546cb84ba) (w 0x1ac1ef468b84c2 0xcd425882210096 0x188c33389b102ca 0x1ae24089ec8097))))) (q (q (q (q (w 0x88645085bf0fe9 0x2c021efc2151591 0x5b43c448eb86c6 0x25be3ec8073013a) (w 0x1834444850101a6 0x1d924c3c3350cd6 0x30f24c3c98706aa 0x1f644f6c28314f2)) (q (w 0x28ce1b8898710f2 0x19ac538860d12dd 0xe14551833506da 0x1784197876506aa) (w 0x83a519ca330fb2 0x158c44d420f837a 0x29e62ba889a948b 0x2a261f782270d8d))) (q (q (w 0x2b4426582c70bda 0x15ac410837703d2 0x19c4378896f14f2 0x19ac332860d0d4e) (w 0x209c5158351066a 0x1ed44c388791466 0x1a2e34587d892df 0xcd433286710fa2)) (q (w 0x209a519c96f1146 0x28cc3e8828313a2 0x25bc451832f0fb2 0x28ce109889a92df) (w 0xc6c0754a7992de 0x1f644f6882681d7 0x8544c3880e8637 0x228a4c3c7d9040e)))) (q (q (q (w 0x129c40749ed86a2 0x1143ec88450bb6 0xc241104ab185fe 0x77c00b422185f6) (w 0xeec04d841483bf 0x27441bc4b0187ce 0xdd4354867b0636 0x28c41ee83e710d6)) (q (w 0xcbc13080450fb2 0x26944a8431b8eca 0x5e21bac7d90062 0x23ac149814f1032) (w 0xa0c13f827906ea 0xc651980310fb2 0xc6018831b101d 0x203c3b2868714f1))) (q (q (w 0x264c1038045042a 0xc601887d9013a 0x81c435814914f1 0x1143ec825b147e) (w 0x2942149c0310f12 0x361218dc9a31ae2 0x4e43b243758c7a 0x15341038a790c7b)) (q (w 0xc6c407829306ea 0xc43c480450fb2 0x22542b1889b1646 0x360400b88a08527) (w 0xa4e3ec82930b7e 0x2d6445182211b55 0x221c42187b5098a 0xdec13c827f187e)))))) (q (q (q (q (q (w 0x1a2c1308283104e 0xa1438f841b008a 0xdea1bac2930fb2 0x1f6414188270442) (w 0x8861498261008a 0x210c13785cb0bcd 0xf7c4e8426f910e 0x228c2e5c5530bee)) (q (w 0x13ec110822904de 0xd2420d841706ea 0x19c4357868b06f6 0x5b431588ab131a) (w 0xc43c480450f6a 0xa0c413856b04c2 0x30fc15f82850e3e 0xa4c3ec827904fe))) (q (q (w 0xa0c2e588268443 0x1f6413c827f187e 0x228a114c3490526 0x114345822911e2) (w 0xa4c3ec8283104e 0x58c06d812e84df 0x1143b284d901b7 0xa0c41388f106eb)) (q (w 0x19cc31182f508ee 0x5ac08e874301d2 0x1f6413786711156 0xc43c480450526) (w 0x1d9426280da8837 0x106c4518b590452 0x5ac074811d0e86 0x19c433988ab0c46)))) (q (q (q (w 0x9fc61f804504de 0x1f64018878904f2 0x36e17a84770526 0x2f419980b113d9) (w 0x81c10486470006 0x8fc42187b514f2 0x22ac0b586650fb2 0xe0188789008a)) (q (w 0x4bc5e482d1067d 0x2f63ec821511da 0xd3405883751145 0x203c53c8003040e) (w 0x9e413f8c3f017a 0x88403a807700e6 0x188c23b82850e3e 0x22ac0b580e90ce6))) (q (q (w 0x209c06d837b0ce2 0xa4c13087d90506 0xe0188789008a 0x1d0c65080ed1435) (w 0x22ac0b584f50006 0x209c06d837b0ce2 0xa4c13087d90506 0xe0188789008a)) (q (w 0x121c3fa83131141 0x1de018878901da 0x22842a284830f41 0x1d0c07583210fea) (w 0x22ac0b5800300ee 0x1ed406d837b0ce2 0x98402288871086 0x9fc61f8283104e))))) (q (q (q (q (w 0x1c7c110807504f2 0x1e2414987d9050a 0xc3c41040038062 0x19ec1374077808a) (w 0x267a03bc0770d72 0x228c5ac8229098a 0x884039800300ee 0x9fc13c8827187e)) (q (w 0x98402287d90506 0x18ea001ca330526 0x203c0a4886b07ce 0x1e243ec823308a2) (w 0xc09b82930062 0x9845be876480ef 0xc018878902d2 0xa1438f8283104e))) (q (q (w 0xa4c3ec82131136 0x2c4679880e8163 0x84c44d827f187e 0xc09b82930fb2) (w 0x1a4c41340b180ee 0xb3c61f827b03e2 0x85422883470692 0xc43c480450fb2)) (q (w 0xc09b829304c2 0x203a03bc0b100ee 0xc43c480770c7a 0x25e470340038006) (w 0x140c43c40318c5a 0x1a1c4b740778006 0x1143ec820704a6 0xfcc2a840b1901e)))) (q (q (q (w 0x2bfc258822300ae 0x2f65d0867112a6 0x291c49282531845 0x1f6c61340db8fa2) (w 0x2f942aa8543081e 0x1b2c2c0857f0136 0x1f6442288890506 0x226c001887905c2)) (q (w 0x21aa075c8950ac6 0x16040a48c2708e2 0x28c431482530f12 0x1f642a1840f0822) (w 0x4dc44a85631136 0xc43c8045130e 0x2c43b2411d9146 0x158c44d811d0afe))) (q (q (w 0x2f92058c80f112a 0x254134411d8aee 0x4742c0826115fe 0x158c44d87d905c2) (w 0x2c4686854f112a 0x203c07588271146 0x1f640588bcf008a 0x131455740b185c2)) (q (w 0x171c55887c10ce2 0x2f144e481371142 0x9fc61f83df18c2 0xf741f3831b10d6) (w 0x1f3c63d8c37023a 0x222445180b1042a 0xb8459187d9108a 0x21e444a85631136)))))))) (q (q (q (q (q (q (q (w 0x2c607588270006 0x67c6338b5910a9 0x1f642b1889b0162 0x2c8c44a800310f2) (w 0x36c2df8a968163 0xe8206dcb230aa6 0xc68440eb8926 0xc2c01a878882d3)) (q (w 0x1d0c42d8073013a 0x2bdc562848b01a6 0x29441380451112 0xc43c80b10fea) (w 0x5a43ec8ab504c2 0x27ea01ac8a1108a 0x2114444803501d6 0x2254522800310f2))) (q (q (w 0x2bdc3e0400380ee 0xd42b18740806b 0x1cd424584930e7e 0x4fc37a40358e7a) (w 0x1161a884d30f6e 0xa03bc0350a05 0x67c27e40b18b82 0x5a62b2872a81d7)) (q (w 0x2652104c8ed00a9 0x126a109c4c70992 0x16ec001422186e2 0x35740b487408447) (w 0x20c394416996da 0x43c559422990ca 0x1cec6f7822904d3 0x9be1b083848453)))) (q (q (q (w 0x9d45bf82150259 0x2dfa137c26f04f6 0x8f213dc27b0266 0x9ec1c080a5042a) (w 0x2b8211ec36104de 0x294137823d041a 0x2941088ae0841b 0xcfc2c985f68423)) (q (w 0x265c1c28129046e 0x4a610881c306c2 0x70e10685191151 0x22a2108c0a50529) (w 0xab42a0420d841a 0xadc5bf42378b5a 0xd8405285c7046e 0x4a60e1820d0252))) (q (q (w 0x1df20e1c4570fe5 0x3b403b420d947e 0xe6a11ec4f3046f 0x8e611c8503094a) (w 0x9be47f816102ed 0x34d213dc28d17a5 0x1f5401c4237846e 0x28fa149c4770926)) (q (w 0xa14acc0d04a6 0xeb427842ad8b22 0xb3e62d85010756 0xa0c4148bed17cd) (w 0x22ac3388563113a 0x964039826102da 0x3404258425f84be 0x291c63d88a507ba))))) (q (q (q (q (w 0x170c54c431390da 0x18ac4d883131646 0x1e2c039825502da 0xde4350831284ab) (w 0x170c13088291646 0x954383825b014a 0x1c5f3834904d6 0x56409b878b04be)) (q (w 0xbbc3904255829e 0x60c0bf874510f6 0x9543b3888d02fa 0x95644b814f0f16) (w 0x97e5698a230d75 0x1cc04e816f0f15 0x96413f8a6c84d7 0x4c462b88c68627))) (q (q (w 0x3ec076885d0e8a 0xc6e0658849111a 0x9ac0c2812b0e89 0xc6c176865f0c1a) (w 0xd1c14c8bfd0196 0x2743c58c631092 0x7d40e5808f0e42 0x95415a8b23112e)) (q (w 0x305c539809b0d76 0x32e18981d90fee 0xac467182330629 0x9545f38347178a) (w 0x26c0dc42558196 0x338c1198a711af6 0x32c4248bc50686 0x95412f40cb84aa)))) (q (q (q (w 0x95610a80cb8196 0x140212fc2b50005 0x2a14497826b8856 0x2c4417842b196f2) (w 0x2de4542827d0562 0xac656d805484fb 0x1bfa15ac16709fd 0x1c9a189c703030e)) (q (w 0x676189819d0316 0xc4e0a483510665 0x7a414f82f70fa5 0xcce4d683368637) (w 0xa1bac5c30005 0x243c001439b8b32 0x106e2ca80028757 0xa228c5970005))) (q (q (w 0x16142e34437886e 0x1296547800288af 0xa2a0c5851645 0x16145ad45458b56) (w 0x112622480028aa3 0x10f2085c5850215 0x10e4001443d8b0a 0x15de2c28cca8873)) (q (w 0xa2c8c58519fd 0x16145d145939a9e 0x165e2c28c768b2b 0x2e022adc5850ab5) (w 0x10cc00145998b0a 0x16ae2c287c28867 0x2e1a10cc5850431 0x161425145ad8b0a)))))) (q (q (q (q (q (w 0x16ee2c28c1c8947 0xa2e0c58518e1 0x31c001412d825a 0x31e2c289228007) (w 0xaea29dc5850a75 0x161406d42bb8b0a 0x16166c3870c81b7 0xeba2e1c8fb1019)) (q (w 0x8c41f189cf1102 0x171e04681968463 0x328c43d45cb82f2 0x30140a981548c77) (w 0x30140aa4153829e 0x191e17f895a8c7b 0x54c31e810f1351 0x269404885068c7b))) (q (q (w 0x4560a9863d022a 0x1c1a0a9cc750dbd 0x160028091042e 0x13ec13082970d71) (w 0x25ac68e4297933e 0x11f443645078ce2 0x28d42f4463d90c2 0xbd467846878662)) (q (w 0x1a4e0d082208d17 0x1a8655c842314e9 0x10f623a843d0161 0x1e4a0b9c17307a1) (w 0x1c2465988db07aa 0x1d3a1e8c7710e5a 0x1bd63968bdb032a 0xe1c1c183670b4d)))) (q (q (q (w 0x1faa37fcdf517d2 0x1bfc38481990632 0xc6637a87e50fde 0x1fbc0cd895f0fd5) (w 0xc643f0471f8fca 0xc663a786f50e3e 0x1d3c38f86ff0fc1 0x1bfe0ca848c8deb)) (q (w 0x1bd439683190e9e 0x1d3c0cc848c8deb 0xc6618c86f50e12 0x70a246c0210a09) (w 0x70e1c38b730502 0x2fa42d3806d1c35 0x60c3b881c3063a 0x65439681990e12))) (q (q (w 0x1b63a7848d0fd6 0x2fa450381251565 0x70a092c387070a 0x496092828717d2) (w 0x1d3c09286ff0e59 0x1cb457687ea824b 0x1c240c881990387 0x1d3c3f287ef024a)) (q (w 0x60c0e1412580da 0x1b4092877102fa 0x1b63a787e50fde 0x6540cc818307a1) (w 0x1b418c87eb09da 0x1b601085030e9e 0x1b43f0819b17b5 0xb54195406d8e9e))))) (q (q (q (q (w 0x9842a78afe824b 0xcae5b784ee8387 0xf460e289890abe 0x157c1e8839f152d) (w 0xf46111855f16ca 0x714299813d1311 0x17740d541c58abe 0x17ec2fa82330af6)) (q (w 0x15da0d5c1c50abe 0x6ae1e881ab1b86 0x205c3ab81930e69 0x2b3c5b58772838b) (w 0xe43a88803100a 0x148c43043d185c2 0x13b609f886c891b 0x141617f8b130b9d))) (q (q (w 0x13aa276c4ed0ecd 0x6ac2fb845b0dde 0x157c67682330bf6 0x6ae2af8b65033e) (w 0x31bc64c8dd70db9 0x148e1b38b6c89d7 0x2c0088683106d 0x1d4401d87668a67)) (q (w 0x26cc39c403b8eb6 0x11dc01d817d0e5e 0x8dc1cf8503077a 0x21427f80a50632) (w 0xee0b38a850252 0x1c144b0817d0e69 0x13fc27084c50076 0x5f43af403b82ce)))) (q (q (q (w 0x1d5c3ed439f8e7a 0xe7c01d807702fa 0xee0b384ff09d2 0x1282087c10f17f5) (w 0x330c40e439f8342 0x1c321cfc49b073e 0x1cc42738191020a 0x4161cf8a850ea6)) (q (w 0x64e39e81930ebd 0x8d4054805b02ed 0x2a1428183d9011a 0x64c4b08809073e) (w 0x7141cf84e9020a 0x22d408f89b2820b 0x1dfa08fc13f01e2 0x15943a641939bde))) (q (q (w 0x148c6ae8e01038b 0x10c6a5423586ce 0x6543ab8235077b 0x67c6fa83a50746) (w 0x7fc1c343a3820a 0x8d46a5828b014e 0x1adc03f817700b6 0x6546fa886504d2)) (q (w 0x347414585ee814f 0x1a7411a86611a96 0x36ec07887510faa 0x1d6c05380850252) (w 0x1d7c3ab83a31312 0x37d40528319032a 0x41401d819f0326 0x10e41b8042814f))))))) (q (q (q (q (w 0x148c6ae81c510ed 0x1394021887306ce 0x201408f886109c6 0xc6426280850252) (w 0x1d740828df5014a 0x2aca021c19f014e 0x360c2a5410f821e 0x47c140825a823f)) (q (w 0x1fc303817700ca 0x64c0538043021e 0xee082803b033e 0x1aa40b4860f0de5) (w 0x10e2118ad9027e 0x13940b483670779 0x1cbc021873909c6 0x1c9411480850252))) (q (q (w 0x37d401d87350e76 0x67c0528319098a 0x6443ae403b820a 0x10e69e87170e76) (w 0x308201dc19f0076 0x16ec0ba817700c6 0x4dc246806391b6 0x2882032c129100a)) (q (w 0x21ca031c063120e 0xe0c5e58323063a 0x29dc2c683490b36 0x1aa4352860f0dae) (w 0x18c430842315b2 0x4a4402829f00ca 0xc6401d84c5010a 0x21ca031c75d014a)))) (q (q (q (w 0xc8c193831d0ab6 0x21cc4df8bf280cb 0xe0c1c3836906ce 0x18c083817500ca) (w 0x6646df40638076 0x277469d40658e32 0x29e4df812b01fa 0x5dc07e80931a75)) (q (w 0x7ec53080a702ea 0xd9c032803f1686 0xe1c1b483610be6 0x3104031803b0706) (w 0x156c032403f832e 0xfc1918327063a 0xec0cb8c4100c6 0x20bc50b81608077))) (w 0x67c01d403f9272 0x108c4da87d48077 0x24e61d887480c7 0x53c59d0e95))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,986393881107906624),(2,100067303481483),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,100614307520609),(16,14564114486),(18,87421443186823),(20,117660295028871),(22,14832738439),(23,1237127),(24,1292611164287197206),(26,1013429227599626264),(27,309521584070598965404646113312),(28,14362787926),(29,1139532211424223265),(31,1017933375036842143),(32,905307647472943244),(33,123155504037921),(34,596724881225056973188738842653),(36,11843327642267988451354),(37,69287875487295499042946359508211023889),(42,1425454),(44,27808651527870649867649046),(46,1067449878442000520),(48,873801694353547418),(49,34760011924706101771321366),(50,6641602578039987511329),(52,9150566945894354174049),(53,12618117929805699014681),(54,12214255649),(55,309512515282083774287235506198),(59,123709487775768),(64,1080966727188471920),(65,1187979),(66,14362001441),(67,623987672086631186031477907488),(73,123158188048417),(82,1581239),(83,37783396492984790827851801),(85,9187505471138766872729),(88,1761394),(91,614076294640189571752417296415),(93,13651153631026661310546),(94,170159794518617228824233075964402372706330),(96,282270278373146871828672757766),(97,2028471242300489109506482273075206),(98,14362820694),(99,76473708761158930228445299),(101,1116995523670524024),(102,11437526291493953937430),(105,125359426871438),(108,19647110820264355939172366),(109,1139543209158238323),(110,873804443132747949),(111,309520072655047512639608127520),(113,10551929453568162258958),(115,136902151200949),(117,16980386008),(127,132506990493897),(128,124528251295934270784405529),(133,616563056637858651560983674995),(135,8265109706362670104672),(138,118210050777247),(139,1008889889078911009),(140,7896026205551691227270),(142,8892398124745010569386),(146,9150449855604658192552),(147,118208171548817),(148,139102583791803),(150,869297544567799922),(153,106115422920879),(154,188030850195478),(157,981886983951605787),(158,136905372827849),(166,14430060714),(169,37782326473739374294351901),(170,788217355763269766),(174,120409610993822),(185,8412710712436887609495),(189,87421510402183),(201,1008893188150403102),(203,123158188392481),(206,711652313672458273),(207,16980386013),(210,10847144907794660253702),(211,30225064158939170161885194),(212,203417369329699),(213,16980517037),(214,60150959396328725181218954),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(219,14905419600110310195234),(220,873793445264703622),(221,873797843311214726),(225,71635385522569407101362208),(228,8412526041763293757582),(233,1116992771199459367),(235,12027750053606685204486),(237,56221839838157080735432850),(238,123157584338977),(239,824254950284402785),(240,8264929567876005888033),(241,100066833784966),(247,124259512303790),(248,102816082632846),(251,14698078355),(254,102816552444043),(258,7416487435123968778406),(260,102815478431790),(261,1342104577746755594),(262,86870948790302),(263,100067370721453),(264,74962256122560483270262928),(265,117269494288334069109948482),(268,6899902026121064046707),(269,132504909987978),(272,1008889883777048600),(273,2039922),(274,75264524628591471094153392),(276,8265109702514378547224),(278,1139543212044009646),(280,72543888060072152385618088),(283,1013393482733314071),(284,75263934157120933631164561),(286,68008792679818029053501463),(288,86742825904327641916506138),(289,3288653839),(293,37782289463144991374442527),(298,136351992635512),(303,842266599142613106),(309,123708481191966),(311,981886984019624074),(313,2271877479334687806636249575604240),(315,96218878451854),(317,132504104542361),(318,12886196257),(327,136905372278929),(329,846826250805483333048840445974),(330,124259512230063),(331,29079742750146929419105613692732178458),(333,1139543209292456105),(334,1135039062660833455),(337,792336940066679315466660741152),(338,11289920815357093109778),(339,9150449853955188408377),(340,132506252230832),(342,16443531378),(343,9298167937122211668057),(344,136905372278830),(345,19647258430245742634549270),(346,123155503128607),(347,132504104698025),(348,8892344074953620176926),(349,950359589014364275),(350,91818415824993),(352,282270278373169389826809610246),(354,3166841946426044110890936057734487742502641690),(355,114859759342597481028821024),(356,1302667),(359,1135030815786524817),(361,139102986346675),(363,19109721485375914416294164928141738016),(364,139102986379445),(366,6369444191570174390306302847287351),(367,11806461178467179749408),(375,1026944421843902609),(376,125359426650265),(386,124259512213643),(390,849264650346164774728439889952),(391,12987070831177367224352),(392,138545310736445),(393,94905288935630121780789279),(394,819751900950118568),(395,1080950782188978209),(397,52174531559270023069093006316749070382),(399,9187505493132019679426),(402,75264044855604722401665196),(404,225331384312115152915699851293),(405,132506990633161),(409,1400651923061030938),(412,925724),(431,6899870500373311791134),(437,58035339139943329654644769),(442,1499250),(447,869298093518168209),(459,8043492068451037167649),(460,13087752366),(461,1099002567986659442),(462,14794739153262386675778),(463,123158188458017),(464,1753293),(468,15101173958),(469,7158178972145177116786),(474,23757373539),(476,1135039062660849834),(488,554663031953063580392747384887),(490,120407194738827),(493,8892123369431062618246),(495,134702725243055),(496,14698594509),(498,139103389311181),(502,8855301933380123099169),(506,12550758446),(509,2767164743340240486406),(513,15168282794),(515,13557293102),(516,8892326051757407010961),(517,96217066496030),(524,86867928686625),(525,15235440754),(526,16617236399591422518548664261655207942),(531,132506319544525),(532,708154901664426648692720926751),(533,1013431425616298014),(535,1933451),(536,15838306347),(537,990912328974811250),(539,120410684416114),(540,9003029042994028437618),(541,136355079839911),(542,8154433776309922652310),(545,16617236399593237087901235419493253126),(546,856689871660317657048476237834),(548,986399381619105906),(549,4612122915974116999197),(550,1139536065151557826),(552,15235178610),(554,72846340947973834647601346),(555,136353804632179),(556,55616786497414924738887814),(559,14362976450),(560,15101296729),(566,8412728727938801524930),(567,896312544523829383),(568,14698602650),(569,896316391606640786),(580,2434136767347830231678982132613144),(581,8412728726839155589314),(587,9187505488733100589209),(591,8412728728488423030978),(593,76472970819352133046050931),(594,986406529451376754),(595,11806479192865622130720),(596,9150553421901131235448),(603,96768768532615),(604,12766061192959392145434),(605,13490045063),(606,11584825526706189361181),(607,824256599484973113),(622,8412728729038447247554),(629,626471413245774496235523522732),(630,1117012562408857627),(631,1794246),(633,963870386419859479),(642,36574286156377732552253472),(643,11843327641718031310870),(644,1859799),(646,206716307021912),(652,139104932995265),(653,132506990272657),(662,2454431560583041301546289728946210),(664,13282160193960348811304),(665,8265019652512937033761),(667,13023964301730452537376),(668,8892181920626211225745),(669,1666451723256750181),(670,136355079848104),(672,1859699),(674,1139540463198052466),(680,9335169523761758765171),(683,1008889886260535383),(684,16980222122),(686,10552519497137359413270),(688,4237528169261099874800303179665015762296455185),(692,62476231120297846563851675032787419202),(697,97318255845422),(702,132502896590993),(705,86871620321313),(706,9150449851753615007760),(708,8855419042361449373723),(712,9298239943588489093232),(713,837732206746263575),(714,6936818044912748806259),(715,940910600226868163180298600508),(716,76473708761177622731669619),(719,13872496542212319518776),(720,1139540460647653546),(722,9335137994166119268546),(724,309521583664748076135027572765),(725,9335169526510873321587),(726,6899902032168378056819),(727,15975443353523779272733),(728,2398324453952576544793),(729,96217938903175),(730,1008926175781429306),(731,138553095626845),(732,9298276025712023183453),(733,8080637785666051260531),(736,777502511240898437642916806682),(737,1080969476168351805),(739,1008911880318738465),(741,1008911880318795809),(746,2398346975798534291481),(747,1139516821147631786),(748,120960977551507),(749,96721223748140275230769184),(753,26297162157928485549760526),(754,14429708423),(759,12953452601),(760,117570471193471488694116358),(766,14351864145614343323654),(767,1414224295265525810),(768,64475265903537215234865257122017591328),(769,14942159955973048975366),(770,15089733908562725388294),(772,309521584070576447955929595929),(773,3481903),(774,3514655),(775,3547451),(776,37782916774058281973399612),(780,3449113),(781,3514649),(782,3547417),(783,34712057819312087065511462699363766470859855093794),(784,37783211994006760236449824),(785,3416349),(786,3514653),(787,3547421),(788,1654919),(792,9150593972441799458873),(793,3547423),(794,14499591230488700059682),(795,1121521664494370987),(796,1139543212044017839),(797,9150593986731289845789),(798,9150593986729276547159),(799,14462706746241732370438),(800,3350823),(801,11745353878),(802,16174817453),(803,309521584070553915114050027549),(805,567611759483417171079223152980776848670737),(806,3383599),(807,8264857497636577525856),(808,37783211921946417352228890),(809,3186995),(810,3219763),(811,20771641845889226296923010266824966161),(812,136905372475561),(813,7379494858986439647366),(814,16926990841650492131688462),(816,3547447),(817,309519768837001462063827255318),(818,3383611),(819,3416379),(822,14020088512500852293692),(823,80273610948675),(827,72846488039983529633185824),(829,3547457),(830,14647165200672710262850),(831,3689727158897085054986),(832,14942313105852063088706),(834,80273610948710),(835,37783211994004011390222378),(836,68312426362018359441178758),(837,1085473624812920889),(839,27808651491856696255627278),(840,284755831075894770665110487071),(841,1008889885924794401),(842,3383639),(844,1026938377013362882),(845,1302663),(847,11585253399457786454071),(848,299616249482075199291347124249),(849,2842911),(851,3514715),(854,1080944184179867760),(858,1843289),(861,1116972981198831736),(862,2040035),(867,33853944681719847509622818),(868,1819515829424324652),(869,1085467577567010958),(870,102816283836462),(871,136355885326525),(872,1085497267870949576),(873,13688047119174080364604),(874,3416435),(875,3449203),(879,11585118278274758623261),(881,117661301801154),(882,131949046661206),(883,1026919683100868776),(886,11806208973589243494429),(892,1026944424662982859),(894,10551929453568162258970),(896,105563720646689),(899,819751350858530950),(905,299616551934913580619228512281),(906,76473708761178723988340930),(923,873801694353686574),(940,100067303481398),(950,9187577554574280925337),(951,869298644481982494),(961,9298185939980077359246),(967,916113412467674390415538610231),(969,819735405792378934),(971,837749804301860922),(973,136355080052904),(974,12482723887),(975,1017924578943811722),(977,103366643630126),(979,2535600816706162261670368614023197),(981,1008886590141939808),(983,123617277192009961460531234),(985,1715922041670549530),(987,4612172457219889520669),(989,309517654212945806846964482062),(991,1026944424797028505),(994,8892357570357997478059),(996,16926990841650492131713038),(997,37781108803955435071840278),(998,1400971),(999,129757540212911),(1000,16980517040),(1002,12618090910408166268950),(1003,284752808613717738307371589654),(1005,1026944424528675010),(1006,12618090910408166268998),(1011,9335174030110702010562),(1024,129755929518255),(1028,83572547919905),(1047,15168037003),(1049,37783211917454912755327005),(1056,16980517033),(1063,2398324453952106733582),(1065,12618117935304398225478),(1071,16712040618),(1074,118208171483271),(1081,1008905284121591904),(1090,2398324455051618361358),(1096,467997858884264306003884032134),(1107,105563720261665),(1108,1966254),(1109,3383583),(1110,2629919),(1111,8892357563211104788655),(1112,56081603338331),(1113,1117015863091576921),(1115,1008893188150968353),(1116,10551947470165694996502),(1117,13557424273),(1118,1008911880251703329),(1119,3449209),(1120,3088705),(1121,309520072249192106574746091552),(1122,8264979067335235330075),(1123,8412692696941886718105),(1124,284755528881373903497283764246),(1125,36574286124867380446691360),(1126,16107651130),(1127,981886980193509403),(1128,2892063),(1129,14020088509750865256508),(1130,79169199546393),(1131,131951059845217),(1132,1080950781651984414),(1134,4464621020978478514208),(1135,36574286084320138245832736),(1136,14765744338),(1137,1933507),(1138,1654855),(1139,13557260427),(1140,1679502),(1142,102816082608270),(1143,15637946537),(1145,1441214007528063008),(1146,11179118752074287013902),(1147,86441553801713007995387935),(1148,708131022280062442320593084447),(1150,5239285192883954139162),(1152,16711598166),(1153,13288857745),(1154,309521584070535900715876286496),(1155,10671562887),(1156,10551947470165694996494),(1157,9298239983722609852550),(1158,1008893187613794337),(1160,11437526296992653131814),(1161,87420973473838),(1162,10588822942266880737311),(1163,10551974489564368805902),(1164,130307229155533),(1165,16912449649),(1166,2629947),(1167,9335137989766394790032),(1168,123708816875679),(1170,16980517096),(1171,16980386011),(1172,139104396001482),(1173,19647258394216945615552526),(1174,2515308503280075497729613917339700),(1176,309521584070576447957808676896),(1177,16711950489),(1178,118208171548814),(1179,118208171557017),(1180,11745353882),(1181,13624508557),(1182,8892204438073652748433),(1183,119853613015067),(1184,76171477090079192823234712),(1185,3514721),(1186,12766061198457352970266),(1187,16913399932),(1188,3449143),(1189,160949132097927575430135726094),(1190,72846488039968136470396960),(1191,76169410834020367063048214),(1193,3383643),(1194,29319845736440270149992480),(1195,2842939),(1196,2580767),(1198,1135013221453201588),(1199,1139536065151385753),(1200,9335079445721964413122),(1201,139102986444973),(1202,87421241475118),(1203,1008893737302753326),(1204,8855279415932480438384),(1205,3383607),(1206,96723363809152954792280096),(1208,19647073926779507122053142),(1209,9298167939323516395550),(1210,1292563883072208918),(1211,1121499673859096746),(1212,3449175),(1213,1292580927314640918),(1214,26599578080260235488083990),(1215,1085473625686343726),(1216,9298023807094487400602),(1217,981847947531182163),(1218,139101174358189),(1220,9335079443522806939842),(1221,9150593984536427307062),(1222,3416445),(1223,58034269161203918065491990),(1224,86447494099215536036773902),(1226,14315123807345938333762),(1228,102815008759955),(1229,1139516821147631770),(1230,2535585955985303265378411156332566),(1232,12765556771658043711519),(1235,129755929600175),(1236,96217939001494),(1237,1085473625686343855),(1239,120410952949907),(1240,3416411),(1243,14430052494),(1244,12765664863547799822362),(1245,139104395993282),(1246,106115221528721),(1248,864777996719628321),(1249,108863329386635),(1250,117661167575174),(1251,106114751733806),(1253,1966275),(1254,138542827675707),(1257,106115221545105),(1258,19647110820264355939139598),(1259,102265185419291),(1260,131953476337832),(1261,16643981425),(1263,27808651550416138681237526),(1264,138553499271261),(1265,27808651491859996669722653),(1266,16174096433),(1267,74960522092585459152912536),(1268,11806208971939372072977),(1269,3383667),(1271,14429569159),(1272,195),(1273,1116998272919207993),(1274,37783211921949166198521888),(1275,68916852360296740290715791),(1276,2332704912893443004169322554933270),(1277,1121521666641985730),(1278,7651246166),(1279,10134601863),(1280,102816753819802),(1281,79172421034033),(1282,1425521),(1284,13872496542762679066649),(1285,9298275992726473170974),(1286,16175169585),(1287,7707625169460437396075983185444930),(1288,16710942806),(1289,8053899350),(1290,12618009843414642122777),(1291,11745353875),(1292,8053997654),(1293,7651115062),(1294,11208343687),(1295,13651153631026661179442),(1296,8265127720761850642528),(1298,9298167939876360110234),(1299,1135026961186775067),(1300,1116976274834137143),(1301,37781330205425513064038426),(1302,9298244486775166140585),(1303,122406174417886809864421391),(1304,13557424287),(1307,10671538311),(1308,14020088509751603503133),(1309,15167873163),(1310,14698463374),(1311,1794190),(1312,15167774859),(1313,1966108),(1315,139104396001450),(1316,1666466560019808306),(1317,96216797241383),(1318,111062486999175),(1319,1026941126128009410),(1320,102816149790862),(1321,34758831188952601950732314),(1322,1026938377012887687),(1323,1080987066475610142),(1324,7084369466306188484638),(1325,16710811702),(1326,5030602150373612557635042657116217),(1327,13651108582383788974135),(1329,12765561280206010277919),(1330,27808651527885493341773846),(1331,119859250946183),(1332,986406529451647123),(1333,14430060745),(1334,16644964472),(1335,68916704763853643288092819),(1336,103915594293390),(1337,96218677321870),(1339,11585073225236054728730),(1341,1008893188151312417),(1342,14698438810),(1343,96768768655495),(1344,213860112490506),(1345,139103322202328),(1346,105563720712225),(1347,13873000948669119651865),(1348,33853944677216248217796642),(1349,37222278495847171376844260680000602142),(1350,15101255833),(1352,7158178974346951868550),(1353,864759852227338299),(1354,128107803230342),(1355,136355617013960),(1357,9187505493132019597506),(1358,7932973748439779303562),(1359,13872496542762007986201),(1360,111063963394207),(1361,12953493680),(1362,5111724359031477696324067205939339),(1363,37783396492986989851140125),(1364,1139547061341454524),(1365,87421510361227),(1366,100617059295383),(1371,1292586425544015904),(1373,27808651491856696322809878),(1374,1418651476888338446),(1375,1292566082363932698),(1376,11806479192865420607517),(1377,1085497268139204777),(1378,8412728726838417309849),(1379,517286689366230118061172669833153459150879),(1380,134702725243050),(1381,2535585955985303143781221217329166),(1382,16107962464),(1383,8265105217604838694970),(1384,12765709902292852490266),(1385,1269899),(1386,240188176272918688670088126495),(1387,29319845736440270149648410),(1390,96768768483467),(1391,16980394189),(1393,26296202859679909463449626),(1394,16926990841650492131721238),(1395,16174817449),(1396,26599578134303431016497166),(1397,26599578080272879938953242),(1399,106115221495953),(1400,9187564015185411948574),(1401,309514329630174497402702397472),(1402,65289853400927223210492040),(1403,136355616891085),(1404,12765561280205473407007),(1405,16711704662),(1406,87421510402187),(1407,37782916774043986778521632),(1408,120410953080967),(1409,102816284008602),(1410,3514711),(1412,542278793642921171429886263318),(1413,13490069639),(1414,102262970826813),(1415,14020088505352482938909),(1418,36573843362462369485094944),(1419,1414228693312036906),(1420,13872964974300141355064),(1421,16980516913),(1422,1843413),(1423,1851531),(1424,9597673518),(1426,65289890366482862352572564),(1427,8043645190834743615543),(1428,940939013525403965817992208413),(1429,19647221536757595215470614),(1430,284744042757759830836367278102),(1431,309521584070549411513952870417),(1432,1135039062661112010),(1433,1135039062661095628),(1434,12618009843415447429145),(1435,10551929455767118389273),(1436,1080950779504238625),(1438,33853944717761840547381292),(1439,13651113095330674655303),(1440,1433739),(1441,106114617516185),(1442,7626953570371634206016490371997718),(1444,104576326557677776622018591),(1445,1139516821147566234),(1446,4021727996733640753158),(1447,12953518141),(1448,11584893080700599877643),(1449,9150296712869919252510),(1450,120410079993883),(1451,12765709898993713274909),(1452,139104395952309),(1454,12214255663),(1455,29319845722916825407553565),(1456,14362951880),(1459,13288988831),(1460,68311208714765065155330182),(1461,29319808829440772280672285),(1462,132504104698001),(1463,132506990485703),(1464,132506721984657),(1465,132504104665233),(1467,390660774542806199975480254115423709274138),(1468,123158188507169),(1469,104579573292723340455665695),(1474,13557293201),(1476,16107618358),(1477,11806479223652350337056),(1478,16175087821),(1479,788217356300263559),(1480,188022327369750),(1481,139104395993289),(1482,64383048328715367900954771),(1483,96768433111086),(1484,837738256677969978),(1485,1589839395187032124),(1486,9597493345),(1487,122407096840658888262115334),(1488,11806479192865622065184),(1490,9298140884736309698590),(1492,7084346957107501006992),(1493,122105197422654854925770786),(1494,123160135155913),(1495,13758750865),(1496,960671696029296940649682370594),(1497,1860098252708995154),(1498,9150449851754554531870),(1499,10551947467966604615705),(1502,37783396492986988307603485),(1503,10671571089),(1504,3357703786016605945871),(1505,7158142941151282643090),(1506,102816485294234),(1507,14564376778),(1513,106114684625049),(1514,106114214731921),(1515,106115490029721),(1516,15100985398),(1518,819708464468508697),(1519,1425511),(1520,128106662256808),(1521,70427898814747242390536340),(1522,1049438780548047018),(1523,103366643761299),(1524,869296444452053046),(1525,10551947455322220896270),(1527,86871083065377),(1528,14429593735),(1529,6789199049178161004692),(1530,1085463728806281351),(1532,1085492869690138804),(1534,873796744135131270),(1536,7158124910807975280774),(1537,13087662239),(1538,118209245339783),(1539,11806208973588706598929),(1540,1135039063399309484),(1541,118210050646163),(1542,15168397482),(1544,9150666030035837517881),(1545,11409399883),(1546,11437499272096421175334),(1548,16912449583),(1549,14020088512500852424796),(1551,1008906378531954727),(1554,8043496572600890507354),(1555,128107467563142),(1556,554634920996343352894042071099),(1557,119311374540934),(1558,12617969311018801094687),(1559,1008911880251637793),(1560,1080966175754420251),(1562,96718677800160054364004384),(1563,132506319282349),(1564,26296202859679909463449614),(1568,123155906691105),(1569,6715407572583236878470),(1570,14698274961),(1571,986391134678106271),(1572,96217938993287),(1573,8412526042313250930856),(1574,138550947881021),(1575,465521978694990563564387024926),(1576,810742502202261534),(1577,14429839495),(1578,792340264944765192415425789984),(1579,124258572787815),(1580,963853891262005337),(1582,132504104607790),(1583,986399381686542483),(1584,102816753819818),(1585,101716571013289),(1586,105564861620288),(1587,139103388950701),(1588,842269349196808334),(1589,8264857502583775559738),(1590,1008908577354244154),(1596,819742000445841431),(1597,124258371461295),(1599,8892357570908625789103),(1600,138553297944777),(1601,138553566380233),(1602,12802558334100885135386),(1603,15100256345),(1604,2535548817783202240660741470543901),(1605,14698594504),(1606,132506319184045),(1607,502641438239300500158173913110),(1608,1139547610761617589),(1609,139104060145757),(1610,34760011924705551143452694),(1611,11806758476516061282336),(1612,139104597450940),(1613,14698561690),(1614,103366643605651),(1615,1117015867252736089),(1618,1026944423790395545),(1619,4543710409148386094868209466605594),(1620,9187347845151808798750),(1622,9150670534185221226648),(1623,16174915754),(1624,109413622153383),(1625,87421443252359),(1626,1135030262003892257),(1628,114852565094406981922816029),(1629,131951999377438),(1630,5608467799828595482657),(1631,16711950551),(1638,100615985512601),(1639,80273610948655),(1640,13490184327),(1642,842268248410013742),(1644,14697603155),(1646,9150666047630171045977),(1650,846818694760842776950768074774),(1651,9150593984536695742522),(1652,1794183),(1655,981871590588473482),(1658,16107913306),(1661,124806650757288),(1666,9150404784419448447030),(1667,1121502422705234089),(1671,13288857646),(1673,9150449852302700060736),(1676,132506721984681),(1677,16107421726),(1678,11437499272096421175318),(1679,8375664084311025746090),(1680,12987052816778924843040),(1682,1026919682631098536),(1684,10552519497137359413262),(1686,3039519),(1688,119857371111451),(1689,96768767647783),(1691,16643981359),(1692,98967590600806),(1693,5387097863744826122273),(1694,83572548182049),(1696,12765664862997775466522),(1699,5608057922228349820951),(1700,1292583126337929242),(1702,1414190210337841178),(1704,11437373169657520111647),(1705,11843201538727830872090),(1706,27506087995559712257204238),(1707,15033172015),(1709,711652310853885985),(1710,106115489980561),(1711,1085463728873529489),(1712,106115489964177),(1714,309519770017737215563647942678),(1715,7896044216647773003834),(1716,16174669997),(1718,123315045737123898500644930),(1721,1794063),(1722,68916815309192502525018267),(1726,14765744275),(1727,12618469225971206258775),(1728,100617126535303),(1730,1085467577567010986),(1733,7651336278),(1734,596758430023459518457370312736),(1735,1135039055009423421),(1736,557110800890329562071922311200),(1737,1080983764852793371),(1738,12765583798204147130397),(1740,96217938968603),(1741,68916815340722098231640222),(1742,14698274975),(1744,299610809352780439751368302624),(1745,8043744286519219970071),(1746,1468229559589068806),(1748,119857371897991),(1751,132504104665263),(1752,10603585566),(1753,833262699832221841),(1755,139104395731119),(1756,79171347292193),(1759,98967590600732),(1760,1080962878159519856),(1763,12885426223),(1764,131953677172822),(1767,837722860897443871),(1769,10551803340134145040398),(1770,1139535513248047272),(1772,10551974491763392094230),(1774,139101174407321),(1776,16107700288),(1777,36573585121568230725640221),(1778,106115422855313),(1779,131956428505135),(1781,131951194357894),(1785,37783211944481459865616416),(1786,139101174341777),(1787,1135039062661095571),(1788,1135043453593067613),(1789,1117016417008943256),(1792,1080947480969617441),(1793,9298276029566891507864),(1794,9298140900131283918875),(1796,284753715345052498618726211606),(1798,12282224775),(1800,12281905238),(1802,1966127),(1803,10200932376),(1807,9150548933144977547322),(1812,58639839069354975732777094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3652082c6d30f1d 0x16e443d411f990a 0x29e21180a6827f 0x20aa033c0671461) (w 0x8c20b4cc4d1526 0xeb41d385130af2 0x70441c85170a2a 0xf745b04195838e)) (q (w 0x7163e780548383 0x23720e3c96b1829 0x160a0ffc2ff08fa 0x244a118c195194a) (w 0x5246a442358ace 0x159c1f5868484d3 0x9a613488b88633 0xd9e0d981af1819))) (q (q (w 0x22921b4c18f1049 0x31343fd42af855e 0x1cc347416982d2 0xe9e0d981ee8747) (w 0xeba1d6c19517f1 0x6544af43af832a 0xf660ca8960877b 0x2622246c195118d)) (q (w 0x6544fb449b832a 0x138e0ca8a6e8943 0x1a62245c1950915 0x65454d44e5832a) (w 0x13a60ca8ac489cf 0x3a009c1950025 0x654004400f832a 0x13fe0ca86d08013)))) (q (q (q (w 0x125a289c1950b49 0x6540854497832a 0x14560ca86e68217 0x329228bc1951895) (w 0x6546cd4523832a 0x156e0ca8d748a97 0x1c522afc1951a49 0x6542364577832a)) (q (w 0x16360ca86f888db 0x1f1226ec19509b9 0x6543ed45a5832a 0x2ae0ca80aa8b4f) (w 0xc920e4c1950391 0x65463f4325832a 0x17d60ca87e68bbb 0x128a303c19514a9))) (q (q (w 0x65411244a3832a 0x11560ca8454844b 0x297218fc195063d 0x6544574683832a) (w 0xbbe0ca82ee8d1f 0xbc2069c19501a5 0x6543df42f1832a 0x1a960ca87828d33)) (q (w 0x18da35bc195149d 0x6542264637832a 0x1b460ca89fa889b 0x127a0b9c19502e5) (w 0x3c40664195832a 0x60407d8b2a819b 0x48420e8122893f 0x36c402a43f787ee))))) (q (q (q (q (w 0x1b4e14182a8883b 0x134c69883550095 0xa040738c4e8dbb 0x2362373c76f1a0e) (w 0x1de406e8ca91356 0x1dcc373876f0efe 0x1bbe1af890c8dcf 0x1bce5648c610bbd)) (q (w 0x2ee1c783910175 0x1d5237ac0730d95 0xe2c07d89df09a6 0x1dda37cc38f071a) (w 0x2e4407480fb0c86 0xa7c2c786d9160a 0xdea37fc38f0722 0x297a382c2ff1636))) (q (q (w 0x268238ac38f0722 0x19ba38cc38f071a 0x27450b8179005e 0xa0c1bd88148e3f) (w 0x174c294858104c2 0x1a7434a867b0dc2 0xe3c1c5847d08ca 0xb84002871e8e4b)) (q (w 0x1ff447b88308e3f 0x178c03988ed147e 0x20c2394c38f0716 0x23b43fe8719147e) (w 0x1b4c41a472b8eee 0x1c3c0c5818d102a 0x72c394872b011e 0x18cc33089b11aa2)))) (q (q (q (w 0x3ec09a869d0d2e 0x20b41c4871f0eee 0x4dc25041358162 0x3b419b882d0e66) (w 0x15343bb820701f6 0x28fc674866f1462 0x1dda182c30507ce 0x20c438c84b31b32)) (q (w 0x1a9c68e80e9060a 0x1b6c36c86610c1e 0xe3c1c6829f0e2a 0x23b2182c1350a82) (w 0xe3604e8b671962 0x19c442389eb0175 0x62c4168c550b7a 0x1dda0c5c3890df2))) (q (q (w 0x18e4425818b071a 0x1c3c141881504fe 0x1f3c08e8581050a 0x1ff410a81350a82) (w 0x20c20c5c2e1060a 0x1ff463d818b07ce 0x4d609a8541060a 0x4d40c5c5670f8d)) (q (w 0x159c41d41359076 0x8541708d84860b 0x88c1b78594871b 0xe2424b82e10de6) (w 0x217a250c215195e 0x1282259c215023a 0x211c39984b30bea 0xa0c40a82ff05fa)))))) (q (q (q (q (q (w 0x854657838d04f2 0xb841c483050f8e 0x1bfc4164389826a 0xe243fe85bd0446) (w 0xbfc6d788148713 0x4d417a8389108e 0x214a09ac83b0316 0x20ea0c5c38f0716)) (q (w 0x4d609a883f0ac6 0x1f8a1c4c30b0e65 0x5a1c6c13506ea 0x17143f144a199d2) (w 0x2ab432144b3826a 0x4d43f185670f8e 0xd3c25e46439076 0x20b40c58846897b))) (q (q (w 0x4d43f185c50b7e 0x12fc392418b906a 0x16fc416884703be 0x1b542c782990b8a) (w 0xe3c1c8818b0d2e 0x20543218777031e 0x20fc1c68835014a 0x20ec2b387c70ac6)) (q (w 0xe220c5c1350fc6 0x211c00b87250212 0x63c2e285bf105a 0x29440a86430eee) (w 0x20fc41a81350fc6 0x20ec2b387c70ac6 0xc143e341098316 0x4d406d87e28317)))) (q (q (q (w 0x158c41f818b071a 0xd6c3aa418b9076 0x11dc27e84c50bd6 0x27ac58286f108ca) (w 0x212c2ce80bb0db2 0xe2c259882d0316 0x1f8c0528815071e 0xe344238109026a)) (q (w 0x2ee09a87e30b7e 0x78a084c0811019 0x72209ac8ed03e2 0x8540f88c69178a) (w 0x7c61f384a48317 0x5ea10ac42d1729 0x2afc0b541138226 0x354402682c0860b))) (q (q (w 0x198437e80e305da 0x1dd2160c0bb0c66 0x674398870d030a 0xd6e00a8532830b) (w 0x20dc40b81a30e21 0xe2e0a483048713 0x24b206fc4cb01bd 0xe3605d84c9098e)) (q (w 0x1fcc44e8c351019 0x215a1c7c89f104a 0x32243b043918aae 0x226443f87ad0f0a) (w 0x1e9a216c0bb10ea 0x4dc0c5446589b2 0x12ce07186fd00e6 0x1eea25fc5671125))))) (q (q (q (q (w 0x227c3c38b391b1e 0x190e1ff86c68a67 0x14cc337c165058e 0x26343118d8f0f62) (w 0x227c56081e90c56 0x22ac338896d0ec6 0x89c1b8878702da 0x22ac338896d0a66)) (q (w 0x89e3c3837102da 0x14411586030d91 0x17b405f801d07e6 0x5ac5ab84b102ca) (w 0x22ac4a98623131a 0x2ec26986710ce6 0x12c405f8b4c803b 0x19ba05fc4d316ae))) (q (q (w 0x1aa44a986270de2 0xfea05fc4d3017e 0x5940b184b1016a 0x1bec378862712a6) (w 0x2d626980bf0bda 0x59416386430bd9 0x5ac3158623131a 0x98c03e807b016a)) (q (w 0x7a41308a5100aa 0x1cc00e8ac112da 0x227c6c784d3044e 0x1d8c3c383710f62) (w 0xef443b407b90d2 0x1d8c3c383170306 0x20942e185d4816b 0x58e34c8876817f)))) (q (q (q (w 0x1cc0f4cb7702d9 0x13140cf841110ee 0x15046fb83e711c2 0x2944128b3906ea) (w 0x35409b88830f62 0x56440681510f0e 0x2af2131c0bb0ec6 0x81c208833700e6)) (q (w 0x37dc1f380b50a9a 0x5443c38137002a 0x1fcc0ac880d053e 0x58a05ac54104c6) (w 0x1d8c3c383170306 0xc14325862a82c7 0xd5442c80fb0dfa 0x311444f871d0162))) (q (q (w 0x20343c3813709c2 0x98c3f9876302b2 0x131444985671152 0x2d40b180d511c2) (w 0x3372131c01502a2 0x1abc27d82230162 0x374a163c8771156 0x131413182c71ae6)) (q (w 0x5405a816311c2 0x20340a8878701aa 0x326c05ac76302b2 0x234469040d5886e) (w 0xb1e362853084c7 0x224a1dbc3b709c5 0x18ac36a858f0a4a 0x21da1f9c0e30bc6))))))) (q (q (q (q (q (q (w 0x3541f9818d0a02 0x1e1c21a8859083e 0x1c7406880b51352 0x58c47285e287e7) (w 0x216420f83f3096a 0x3444d48787086a 0x35cc00a80b5188a 0x30c40f4887687e7)) (q (w 0x2cc426284e10ec6 0xfb42a08d7d07ce 0x2940408109104a 0x1e1c06a88830f62) (w 0x35cc06880b51352 0x20605d8a3f011e 0x354406829f07e5 0x2d458180810fe6))) (q (q (w 0x12fc02a408181ae 0x61c33140818102 0x326a068c2fd01da 0x12f2040c0b50102) (w 0x370205acdd912b2 0x1bb206ac323063a 0x285c45440d78a0e 0xb7c45680e28213)) (q (w 0x7a60698500830f 0xfb62fc859b1631 0x1521f9c18b00a9 0x162459643fb8966) (w 0x321c3ea44b5901a 0x18ac4d888691372 0x364c0b5862d12f2 0x12f608487870102)))) (q (q (q (w 0x224c00a8c570b4d 0x13861de8740897f 0x150425f84b50606 0x2040848787002a) (w 0x227225ac4bd10b2 0x216425a84bf8b7a 0x153c4d344b5897a 0x164425f450787ba)) (q (w 0x12c440685070bce 0x12d444f84d31652 0x26c4333876310d2 0x364c0b5862b131a) (w 0x216408487870102 0x216225ac8a9097a 0x140c23b849500c6 0xc5c1de889f09a6))) (q (q (w 0x1d8c4348015096a 0x20408487871b26 0x67c24a84fc896b 0x12d407d8859046e) (w 0x12fa25ec1090f0e 0xa7440644bf977a 0x2164434889f097e 0x22a425e854101f6)) (q (w 0x1e1c25a80810ec6 0x17143f944b58212 0x16fc44e44bd896a 0x216421188330b22) (w 0x1d8c434889f097a 0x29441280810f0e 0x12f608484b50fe6 0x1e1c02c80ef09c1))))) (q (q (q (q (w 0x108c05288251672 0x131425184fc897f 0x364c25a87f3097e 0x3bc3a0808110d2) (w 0x12f400a81090f0e 0x25e423087d481df 0x1314077816b0c5a 0x364c4348015097e)) (q (w 0x209459c80810f0e 0x42425a87f3014a 0x12d43f98dc9097a 0x89c00e838e81df) (w 0x227c6c7837500f6 0x364c3b188690f62 0x67c13e88250f0e 0x3bc2808081098a))) (q (q (w 0x1ee07782230212 0x89e57583b10751 0x5fc38e82ef1151 0x140c23b84e9044e) (w 0x1b9403d80a50fe6 0x1e1c6c98763002a 0x1ee07780810212 0x1ac113c5270199)) (q (w 0x224c111889d0753 0x25e44a480b110b2 0x2943f98bb70c5a 0x176a251c74110d2) (w 0xdd43f980bf05fa 0x2fe4128d931152 0x2fa25ac0ef06e9 0x1fcc5db88ab0ce2)))) (q (q (q (w 0x128c3a08869096a 0x1e1c3b1807b062e 0x42407780150102 0xc3c161838c80f7) (w 0x22fc35785d109f6 0x2b8c31688ab0782 0x1d8a05fc6fd15d6 0x21dc1118cdd16d6)) (q (w 0x1fcc040886900f6 0x4243c3885906ea 0x30440c780be80f7 0x22743f98883104a) (w 0xb0c1e4838c817f 0x17442e984fb061e 0x18b445588bf0d5e 0x1ea251c16b15ca))) (q (q (w 0x2ec301407b8162 0x12f605d8604896b 0xe7225fc0bb0cf9 0x2ec340439d8176) (w 0x141e05d899489c3 0x2e7a293c0bb0bf9 0x2ec16b45338176 0x15a605d856885af)) (q (w 0x2cf2296c0bb0a59 0x2ec6b6458f8176 0x17e605d8a2e8b23 0x187a2f8c0bb0be1) (w 0x2ec50745fd8176 0x30605d80c08c07 0x1222221c0bb0885 0x2ec16244898176)))))) (q (q (q (q (q (w 0x181605d8b76858b 0xfda109c0bb0425 0x22ac0b640bb8176 0x187e04a86ac87ef) (w 0x64a09dc1670275 0x13d43494193856a 0xdae1b588a68c4f 0x8f218fc5bd063d)) (q (w 0x17842cb423d82ce 0x62e0d6818a8b2f 0x2a120d6c0a51281 0xbbe5bc870105de) (w 0x190e07d897b0df9 0x192e5da8a8b0f15 0x2c7a20dc41b163d 0x12961f484a50a82))) (q (q (w 0x342dd841b0985 0xfa447383e9094a 0x346be8688801b 0xfa62ec800d0366) (w 0xa8420dc5270a0d 0x86a150c2e90b3e 0x2d1210dc555085e 0x7e40e4442f85fe)) (q (w 0x181a0edc25d03b6 0x7e604d85c5163a 0x2092252c3710b85 0x1241bc44c39672) (w 0x141e02781a68093 0x183437e85bd0189 0x20342528a770cd6 0xdc41708c110b12)))) (q (q (q (w 0x29dc332867106ee 0x16262528589101a 0xd4e1a98d4d0bd9 0xf2c00c84c90885) (w 0x250c091812109f6 0x2b94026865f0c36 0x3b40c487c905d2 0x640a380ba809b)) (q (w 0x48c0b5891709f6 0x62430d860d1286 0x161c56b401981da 0xe7415281470992) (w 0x184c30a86530a4e 0x6c05c844f01c2 0x6240918121079e 0xa84060401b8586))) (q (q (w 0x51c00f84c90792 0x1ae40b5891709f6 0x6c30b861d1156 0x28242e982eb0586) (w 0x13400c86e90cbe 0x66243818901da 0x6e67483e707d1 0x34f2026c2831959)) (q (w 0xc9419640b98236 0x9dc1c38aa303e6 0x319404580a50502 0x2e60d0811b0172) (w 0x22c12e828118c9 0x46c0d080b91a7a 0x2a8c578804c8117 0xa0445b85630f0e))))) (q (q (q (q (w 0x22c45e8a7b014a 0x1360c4811b09ea 0x1542b3811b116d 0x2b429c80708117) (w 0xa445b6808311d2 0x159408d8e01011a 0x13d4026808b00aa 0x34f427a811b073e)) (q (w 0x92402a404d8236 0x191403240718662 0x22e69e827b063a 0x116407e82c91a75) (w 0xb6c69e8bef120e 0xe1c1c1828900ca 0x19669e827b0116 0x285c49c80671a75))) (q (q (w 0x1c742b28055120e 0x19e0328bef1a7a 0x19403381991485 0x19e632805480cb) (w 0x22e27a8065032d 0x6ba05cc3690f0d 0x255c4dc40bb93e2 0x1ad403140c1866a)) (q (w 0x38600a80ba80c7 0x2b9208dc51d0b15 0xcda0c4c30301da 0x622150c9111496) (w 0x247416f42c3853e 0x34cc19b436994ee 0xe7632f866b1222 0xcce10383331829)))) (q (q (q (w 0x14421084850835 0x2be46ca84fb07de 0x1834353894302da 0x72c17343c9899a) (w 0x81c1c0825905ea 0x19ac53b83370692 0x204a0e5c29f0cbe 0xb9e26284cb16b2)) (q (w 0x1fea162c6250589 0x1dca1c0c81b0292 0x274c02a44439b9e 0x13d41148d3c889f) (w 0x1dc39d404d809a 0x11661408adc8453 0x15405682911bcd 0x1fc0bb805b08b2))) (q (q (w 0x8a43ae81910e2e 0x64438b810f009a 0x1fe02682290eba 0xe9a087c08d04dd) (w 0x2194087823f135e 0x5d453e8a9c821f 0xb3a137c157188e 0x302c05d826f0bae)) (q (w 0xb3428a426f90ca 0xcec1c283830516 0x43c6f28bbf04de 0x16c552410f80fe) (w 0x441ea8aab089a 0x1c6a02dc07f021e 0x43e2b387610322 0x124c22a828d0f35)))))))) (q (q (q (q (q (q (q (w 0x140c28082a90922 0x134087822884df 0x2bec424405b80b6 0x300c02a410f88c6) (w 0x1fa166c05b0517 0x2484245433b8a06 0x16c02a82cd0676 0x6f411c405b80fe)) (q (w 0xb54140836d035a 0x36fa03fc9d31aba 0xd7c6f2817d1b66 0x16c026822900fe) (w 0x274c6ae82d50502 0x318c196407f889a 0x5408780bb0b92 0xb5403f800b0022))) (q (q (w 0x160c05289d31aba 0x281402d819300b6 0x140c248826a802b 0xa4420485a680ff) (w 0x1d5c2808015062e 0x8a40c9807f02fa 0x16c2c1805b009a 0x21ca026ca8d002b)) (q (w 0x16e6df8c510306 0x159402a808f04ed 0xdfc6b0805a80ff 0x1c2087c04d002a) (w 0x19843078c1505ba 0x2c414f866d0df6 0x379465a844309b2 0xdf402d878b1bea)))) (q (q (q (w 0x1b417a8323064e 0x43c1a48015014a 0x1c63a4804d0efe 0x2bbc628417d937a) (w 0x52038c07102fa 0x5f6026805b17aa 0x5f411d82870afd 0x60c521410f821e)) (q (w 0x21da038c10f00e2 0x5f4087807100fe 0x2f5402d4071809a 0x1c418e8b7280ff) (w 0x60c3b1410f802a 0x2a8c038417d8f0e 0x15940be887680e3 0x154026810f02fb))) (q (q (w 0x13462080710502 0x1c66678054809b 0x4c5e9832317e5 0x241c038410f8192) (w 0x43c49b893500be 0xec4b18937020e 0x2c400a804d1bba 0x34ec4938a208077)) (q (w 0x2614624810f02c2 0x17c083803b022a 0x1346ee8937126a 0x13449a808d002a) (w 0x41c51b403b802a 0x1264012865a80e3 0xe0c16d812f0256 0x13408389351546))))) (q (q (q (q (w 0x9600a831d037e 0x159c02a811512b9 0xe1c119810f0d0a 0x24d402f81070706) (w 0x8d4342410f926e 0xa2413a88a8822b 0x15fc454412b870a 0xdf411d822f04b2)) (q (w 0x78c08a80130256 0xc8c49b893500be 0x13401d8025021e 0x1340388015014a) (w 0x68c43a4013802a 0x1d4a00ac8230e36 0x96404870d0322 0xee009850316f1))) (q (q (w 0x270443a404d8bca 0x12540098b7880bf 0x4c54285e5009a 0x4c2e3404d8bca) (w 0x4c1cf810702f2 0x2b40fd804680e3 0x9401a40478152 0x1c42818013092a)) (q (w 0x2a66af8054806b 0x12442458405008d 0x2e142818395009a 0xd40388a8d011a) (w 0x6145468c2e806b 0x15f402a40478026 0x1c60478054809b 0x17a01dc0350075)))) (q (q (q (w 0xec24a801317be 0x123c1d78baf006a 0x1254023835b0932 0x2a1401a80130076) (w 0x152009c0350026 0x163c5874035850a 0x11e50b80548077 0x13dc20983b10fad)) (q (w 0x38c00f82ec815b 0x7e07d88ab12d6 0x152083c27900a9 0x34b43c740dd81ba) (w 0x1494348410f91ee 0x2dc3ba41158c86 0xd4448240b7903a 0x60e29b830e8257))) (q (q (w 0x18b425188bf0a19 0xe320c2c8b90292 0x143454f82cb0796 0x48409184fb061e) (w 0x1a5430e86af0dc2 0x4860788a150d3a 0x1dca05fc0bf1a35 0x2cfc3ee41918bb6)) (q (w 0x132c211859d05ae 0xc3c35789eb0d2a 0x25e421784668347 0x1520d6c8bf1292) (w 0x359440941bd992e 0x9e410741e39006 0x78e0f188048453 0x8be0528275041d)))))) (q (q (q (q (q (w 0x2182119cc7b00a9 0xdcc18d4235918a 0x12cc4568c968473 0x37cc1a8879884b3) (w 0x9ae23e859d0346 0x9d623e89db19b9 0x2f6213cc0fb1c11 0x642142c35106d2)) (q (w 0x1620c8c779186a 0x127a143c13b18da 0x1fa43ad886d05fe 0x1f7c1e888108597) (w 0x8a611488cc859b 0xb5607d82ff0945 0x30a131c26311ed 0x30b417583c10046))) (q (q (w 0x135c0a2896b08d2 0x36841598671061a 0x30e17f8351186a 0x34820c7c18f1bc1) (w 0x9c42c242dd9736 0x30a138c37906ee 0x245407140c388fa 0xc5e05880c4861b)) (q (w 0x1fdc452835114ed 0xd441b4431b9052 0xcb607d83168647 0xf744bc8d7f081d) (w 0x108c4848d550c5a 0xa7c17f8ca68677 0xcea1adc98b08fa 0x5240b3835b1782)))) (q (q (q (w 0xbfc571433b8846 0xcec14287f9053e 0x43c41542858292 0x43e06282850fc2) (w 0xa1609d81690565 0xabc43e82d50ff1 0x1ba16ac8a5111e 0x3ec142433b81f6)) (q (w 0xa1645287f905fe 0x14a45d088c10b99 0x16742bf857904c2 0x2e844f285cc86b7) (w 0x1bec37b867b117e 0xd441ad854f0bd2 0x108c47e435b8b3a 0xdce04d861e86bf))) (q (q (w 0x16421bec4b50c91 0x126c00d437f897a 0xf2e262801a874f 0x15420d6c0fb0359) (w 0x2b469043d18aa6 0x6b461c86b300e6 0x4ac3fc829f01f6 0xb6417940ad88fa)) (q (w 0xf441d28a96835b 0x108c173895485b3 0x2fd40628ce70392 0x323400b85c50136) (w 0xf9c40183dd0b32 0x201440885411252 0x4ec2da84b085cf 0x19c44a983d19006))))) (q (q (q (q (w 0x204417387df0e0a 0x150449483e707ba 0x98412882a285cf 0x3a419b857f0532) (w 0x1aa4134867b0c1e 0x81c0a48b490846 0x131409d829684a3 0x7245548b590692)) (q (w 0x5c04d8bf50976 0x94443688610c7a 0x323452385c5018a 0xf9c1ee85530b32) (w 0x278a128c5411252 0x1fac3f4874f099a 0xf9c1ee8a47040e 0x94612885411252))) (q (q (w 0x1a9c57c84c505b1 0x81c0a483370cd6 0x24a42a983dd148e 0x2ec2151c29f0a82) (w 0xafc0e781d50be2 0x72448883370662 0x9fc129896b0cca 0x219c38287d10ce2)) (q (w 0xa8c3d2886310da 0xf9c1738251053e 0x291c6468929040e 0xe720eac5410b32) (w 0x242406c860d04c2 0xcdc0e7850684a3 0x73e4b586651222 0x233213fc9ef002d)))) (q (q (q (w 0xb4c0d642d983aa 0x2b5c07484c503b6 0x31423e84231c12 0x77c2e280070136) (w 0x942003c149002e 0xa7c0d6c14905fe 0x90c199825a83b7 0x73c338837b04c2)) (q (w 0x220c44981db00e6 0xd341a588a9047e 0x33d40a482ff06d2 0x199415041db853e) (w 0x19c447941df92d6 0x76c0d6807303be 0x1c5c4829f05fe 0x33d40a488a918ce))) (q (q (w 0xb645368acd0a82 0x35cc0b641db83aa 0x2041b98a3e83bf 0x10d41db849a8103) (w 0x3145808deb07d2 0x158c46e81ff1166 0x12845c482ff0102 0xf9453688a902ba)) (q (w 0x2b341f3800d0a82 0x7560ea816703b6 0x3120edc6fd0189 0x81c06082518b8a) (w 0xd445d0826104b6 0x2634563831284b7 0x19c4339866512a6 0xfbc22242a186a2))))))) (q (q (q (q (q (q (w 0xc3c4698051078e 0x1a9c4a186f115f2 0x96c18d866b0cca 0x52456580730542) (w 0x22941a8886d0b72 0x183c58b40519022 0x17b412b86fb05e6 0xfa40fb84c50822)) (q (w 0xbd41308d810176 0x341a884a71742 0x17b212bc20707ce 0x19944c6833516aa) (w 0x76a12dc6710ce6 0xfa42608b01026e 0x183437885ed098a 0x1fdc11c866b0cca))) (q (q (w 0x96c2538ba104ae 0x151c2a6854f040e 0xd4402a805107ce 0x225c40888a50ace) (w 0x68a028c5411116 0x76e3ca80c519ce 0x1214241856b0c05 0x9ca11cc4cb1196)) (q (w 0x173c297852d082e 0x15ac11c86f7117e 0x132c46584830ace 0x19cc4c686028473) (w 0x120c242823906f6 0x27d4465835706b2 0x132c0ed85c5054e 0x16743ca88070ad6)))) (q (q (q (w 0x191c3a842399016 0x200c25087df1732 0x75402888130472 0x314157835e84e7) (w 0x21bc00b85c50136 0x90c48842d39c0a 0x17043348949035a 0x6b614f854d040e)) (q (w 0x24442e081e70a0d 0x18cc330860f1212 0xda41a6834b053e 0x2be41ee81ac83cf) (w 0x6b602a81e70d52 0x3641bd81cf0ce1 0x2fc462141cf85fe 0x7941368723011e))) (q (q (w 0x174c24284e1036e 0x1bac26484c70a5a 0x73c13081e7035a 0xbfc1b4834b069a) (w 0xb4c08787f9053e 0x223c3de856700aa 0x150443788991c0a 0x43e13981d500a2)) (q (w 0x11f413584650eb5 0x69a0d6c5c5018a 0x13c10e8b8b0612 0x194415089f50fda) (w 0x132c56588c30646 0x13e1a8859d0292 0x14143388521038d 0x219c3f482ff186a))))) (q (q (q (q (w 0x13a0dbc3510b3a 0x6b40db804f8496 0x9cc0ea8051021e 0x5a409b8368821f) (w 0x2c0405d84351936 0x3417f80ad018a 0xcd409b8a24815b 0xd442f486fb0c1e)) (q (w 0x81c05687f91a0a 0x151c2a6854f0942 0x43c21381ef07ce 0x7542a0805104e6) (w 0x18cc130842880a3 0x194437d8207017a 0x1541a8859d0cda 0x254c5bd854c815b))) (q (q (w 0x2e845158671040e 0x8d44f080ac821f 0x21f443a856710c2 0x15ac028880510f6) (w 0x95c31841ad83aa 0x153c103825b094e 0x6b41f385470a9a 0x21f42b3835100aa)) (q (w 0x1504028880510ea 0x37cc67a405183aa 0x17140278cf4835b 0xd440d6847d018a) (w 0x37aa027ca6d0b3a 0x6b66fb8ce9001a 0x15044668947009e 0x144566805103aa)))) (q (q (q (w 0x14628980ea809f 0x229402788490b56 0x238c02841b794da 0x71e02785530b56) (w 0x4c20e7c2371a39 0x213417841d589d2 0x7a20f3c30b0e8e 0x19c4455899100e6)) (q (w 0x71c0b481e706ee 0x71e02781b702ce 0x2e220f3c6b71505 0x1a8416180c50b8a) (w 0x170a121c8cd0292 0x2334125c34f0672 0x158c1de873e84af 0x2e240fc8deb01de))) (q (q (w 0x524121825706d2 0x2b7c41781e719ea 0x23344e588a90a82 0x6dc02781c7128e) (w 0x22ac59b8e10836f 0x2e8413082a8838f 0x21243b381c70ce2 0x1d1406887f70e8a)) (q (w 0xbc40278811036e 0x2f82068c04f1092 0x13742c0843b040a 0x6c277854d04a6) (w 0x9420e3c3e7147e 0x200c41982058846 0x150417a82a7038e 0x90e3ff87510b3a)))))) (q (q (q (q (q (w 0x90c33b854f0c41 0x202c2b3805502d2 0x3442ce804f0bc2 0x13140564243836e) (w 0x11dc39c84fd0292 0x159c02a835b038e 0xbd418587350e7e 0x4aa056c56b0a82)) (q (w 0xd442ce80ad1b22 0x94e230835a815b 0x26342f58257898a 0xd442ce8ba10ce6) (w 0x11745f1853c84b7 0x15742788c8101d2 0x9ac0e381ee84d7 0x17a437d863313e2))) (q (q (w 0x160423b854f0aaa 0x15041ad857f04a6 0xbd41a8859d0bc2 0x90c056825b04c2) (w 0x2b6068804f036e 0xd44056825713e9 0x13c068859d0486 0x43c12840ad836e)) (q (w 0x1edc52140d18292 0x15c450188bb07ba 0x3bc6fb8cf501a2 0x2e240fc8b411bd6) (w 0x29b42f0854105fe 0x4e426d40d19152 0x12fc6a686ab0292 0x173c2b683cd0b1e)))) (q (q (q (w 0x143c1fe8665117e 0x188422386710cea 0x34409584a713ea 0x29b42ce88cd06a2) (w 0x13c27a81b7015a 0x1c075881c809f 0x144c40d82a30fc2 0x2b7c2cc8d6907ce)) (q (w 0x1fec40b85411252 0x3784027882b1052 0x13542964007809e 0x1fec09c8752815b) (w 0x13ec1e3860281a3 0x43e1e3858e81df 0x1fec1028aa70ea5 0x4ae0278829000e))) (q (q (w 0x4ac3f08bbd0ea5 0x13c00388290ff6 0x6de10386508257 0x6c2a684c502d2) (w 0x344095881b07ce 0x20a400385e10b3a 0x1e2a0804f0ff6 0x19c4455859302d5)) (q (w 0xeba027c7df0e0a 0x12ec54b40d1936e 0xf4c54b412b802e 0x152102c553124a) (w 0x146c02a424398a6 0x95e1e58d2084a3 0xde20f3c3e103cd 0x20043e8425b9756))))) (q (q (q (q (w 0xdd4027813b07ce 0x233440880070aa6 0x13e405856700aa 0x28fc21b809b0f2d) (w 0x4dc09d800d1936 0x9ae405856700aa 0xddc338801d07ed 0x204c3ca81690ea2)) (q (w 0xdd4153826b0ac6 0x9ae003804f1016 0x1cc0b481870189 0x200c1f384110162) (w 0x13c1ba87df04d6 0x23e2027c0071022 0x2c431d80c50c0a 0x1fdc3dc888b10f6))) (q (q (w 0xe9a135c86d0292 0x9ac1f380ff81fe 0x86c289876701d6 0x2294536855306ea) (w 0x324c690426b9092 0x22ac12086af0692 0x9b64208cfa8483 0x19cc5f580a3180d)) (q (w 0xd3c266804b0c0a 0x9ce00380b08147 0x1e4438480a30e9d 0xbfc31887e90fda) (w 0x28e2a9851b047e 0x36343f58d530e09 0xdd42a9813b0146 0x9cc0628007009e)))) (q (q (q (w 0x23e40a482408147 0x1fc4433887513fa 0x28c02a85670aa6 0x28e003804f06ea) (w 0x3ac49283d70aed 0x3ae2a988e30a8a 0x2fa051c0070146 0x2c4062827503fe)) (q (w 0x1c1358167159a 0x2fe02781491712 0x18b41a488bf07d9 0x31407d86fd0566) (w 0xbfc05f819f0162 0x28c67a8b890292 0x1c027826b06ea 0xdd414283168147))) (q (q (w 0x3fa051c0070146 0x57405fc3e70aa6 0x2e2207fc1670146 0x2b3404081ff06ea) (w 0x22a405880c503ce 0x9ac0b3815d01fe 0x3fe00380a3009e 0x21f4039860502d9)) (q (w 0x4dc26284dd147e 0x7c42198a6b0ed2 0xf9c42687bd111e 0x5a40c387f883cf) (w 0x314208837500e6 0x28c07f83e703ce 0x28e027800704d6 0x8741f786c70bd9))))))))) (q (q (q (q (q (q (q (q (w 0x263417d82f7017a 0x18ac037838b1576 0xdd43fb88f701f6 0x159c0a48273018a) (w 0x1ee444b886d027e 0x28c1a885e1000e 0x9fa05ec56b009e 0x2b5207fc0170136)) (q (w 0x132c57982dd1512 0xbfc18387e90f22 0x79e23e83510612 0x218c3f48da30185) (w 0x11f40f381830f4a 0x1fac318833a8187 0x2f41ba80c310c2 0x15ac02780a3000e))) (q (q (w 0x1d1205ec273018a 0x1fdc0a485d505e2 0x30e4f8835110da 0x1d3c64081c10089) (w 0x27cc34182ff09fa 0xbc427941e78bc2 0x27c40b381e700de 0x30c05880c50596)) (q (w 0x28c00383750436 0x1ba05ec0bd009e 0xdd45c482ff065a 0x1c05e8cf514da) (w 0x1aea037c0a3009e 0x326c51f84370136 0x4dc58440bd801a 0x70c2bc40c382d6)))) (q (q (q (w 0x2c461384c50b02 0xf9c674840f0036 0x1c03780a3009e 0x3146b981868387) (w 0x29b41ba8b890162 0x28c1a8806f0386 0x1732027c007009e 0xf0428f8d21071a)) (q (w 0x2bac45f86af05f2 0x3ec31688ab030a 0x9cc06288f708fa 0x207c00383750fc2) (w 0x206c41188290ff6 0x2072037c04f0702 0x1c415806f01d6 0x98c062406f809e))) (q (q (w 0x132c1ba87e10162 0x13f2051c81b0ff6 0x2d845e383a509e2 0x2bac113873081d7) (w 0x131427e847709d2 0x252407583dd0962 0x23dc315862d1362 0x2c41ba80c50fc2)) (q (w 0x1784051881d0436 0x20a43fd881700de 0x13c1c0881b1046 0x1be0278de1000e) (w 0x13c0038003147d 0x6043b0400380de 0x12c460985ec800f 0xc0b3827c809f))))) (q (q (q (q (w 0x1be46880c28007 0x28e5748cd909f5 0xf9c12b847d00dd 0x15744f08ab680df) (w 0x1f2c3ad40c389ea 0x1fa44ce87f881d7 0x1adc28141818fd6 0x61e2698152830b)) (q (w 0x70e1c382811881 0x79e0e183270569 0x1d420f8c08f03d1 0x1f520bfc70b02fe) (w 0xbd458289f909f2 0x4c04281c30396 0xaa20e1c0a500da 0x1ffc0bf821d8522))) (q (q (w 0x1054237870682ff 0x79e0b381e6844f 0x33d2120c16713ad 0x52412085630102) (w 0x19ac30681de8103 0xa7c2a68207066e 0x1ba0efc3e70a82 0x29b405880c501f6)) (q (w 0x2945c481df0446 0x72c14088d683bf 0x3cc07b87610792 0x158c3d6887f159a) (w 0x2945c485bd14da 0x18d4000863e8483 0xcdc176821f034e 0xbe4333894914ee)))) (q (q (q (w 0x2b94315862d0602 0x21fc3d6824102d6 0x2e2414f823f0ac6 0x62de8a6d014a) (w 0x69e3338b4f14ed 0x104c10383bb0e0d 0x1d8c1e4866b066e 0x69c315816d00e6)) (q (w 0xa7c67a80f301ee 0x1d0406a88830f62 0x2e242de8a6d0586 0x18aa10fc22f014a) (w 0x35410f816b034e 0x29b416180010e82 0x33d4566822f0b7a 0x19fa000c0a51712))) (q (q (w 0x199c28583f116a2 0x11ec348826914ca 0x9e4211862b08f2 0x406280fb0dfa) (w 0x2945c4823f053e 0x20456681df19ea 0x15a428f88d68003 0x132c1e0808f117e)) (q (w 0xc431684c9098e 0x3ec37e826315d6 0x29b405880c504ea 0x77c67a80010446) (w 0x2940408acd1712 0x311403240019152 0xc656688a90002 0x2ba040c2810385)))))) (q (q (q (q (q (w 0x2041118a6d057a 0xa04047814904ba 0x59c03288a919ea 0x1b4009808501f6) (w 0x2b3401880a50002 0xc604786ca8003 0x115c26084530449 0x20623883e71936)) (q (w 0xa0c052842714fa 0x4ec2a081370002 0x4ec03780bc81ab 0xcb411180b1018a) (w 0x5b205ec13701aa 0x3560e5860d0dea 0x2f40008283014a 0x70e2a18be4834f))) (q (q (w 0xd4c3b384170075 0x1314452847908f6 0x1cc1f480bf0146 0x28fc52688490e42) (w 0x29401883e700de 0x31411182830ad6 0x70c207403b8162 0x25f41d8857f0b02)) (q (w 0x1c8436e87668147 0x30c69082af0c7a 0xc411f81670b6e 0x18ac333898d0076) (w 0x1bf445586af01f6 0x69c11180b1018a 0x2940008283017a 0x11c201dc0011b6e)))) (q (q (q (w 0x4e43a740bd826e 0x1942061c03b014a 0x1fe42628d0506aa 0x24a41f482070e9e) (w 0x2941f38b01181a 0x118c52d41a78b7a 0x24c434588ca8387 0xd540db83148397)) (q (w 0x1cb45f4874f145a 0x132c68281cb17ba 0x70c3fb82830ff2 0x69c3f48db7014a) (w 0x30c01d822f0002 0x29fa0d3c0a50a82 0xb6c09883db004e 0x26ac1418a2d06da))) (q (q (w 0x115a098cbe916e6 0x13ca0e5c0a50a32 0x59c05280e90262 0x26ac1a483048263) (w 0x115c6068325040e 0x3140e581310302 0xa0c2a08021034e 0x29401d822f0002)) (q (w 0x8409841a78186 0x8bc14187d1014a 0x2c450d898b0146 0xec06181a70446) (w 0xee00080a50506 0x1542b381ef119d 0x59c2b3842c8147 0x15041168055053e))))) (q (q (q (q (w 0x2c4061c03b0002 0x1bc11188968263 0x225c4588262834f 0x3140d388670446) (w 0x30c19685670262 0x1545ae803b00aa 0x20201dc0a50076 0x109c05288370506)) (q (w 0x4dc11a80a30a82 0x206000803b0a82 0x2943f5828301a9 0x2f7c04080010076) (w 0x1d72040c03b10ea 0xc12051c03b0272 0x13143ae83550ac2 0x2fc526887d07d2))) (q (q (w 0x8fc41b856b07ce 0x1b746db887c8187 0x263406188610eba 0x3ec37e862b0c46) (w 0x2c401880c50e2e 0x1fac0b3823f0506 0x4051803b014a 0xec43a8bdf0102)) (q (w 0x145c01881e08077 0x59c141822f1546 0xf4c6454081814a 0x159c5b888cf09de) (w 0x20402a801300ca 0x2712051c0010076 0x104c05783d3007a 0x22dc38d829116e2)))) (q (q (q (w 0x2514433403d8026 0x18ac277840f1362 0x22444c8171184e 0x2dc401e87d100e6) (w 0x28c03285670522 0x59c0c6808100aa 0x4c04280fb0002 0xf6052803b00da)) (q (w 0x21d4032c08117bd 0x6000803b007a 0xcb43ef403b919a 0xb3201ec001014a) (w 0x2c440880c500de 0x2940b3803d0446 0xea01ec001100a 0x4405803d00ca))) (q (q (w 0x5b405e8d28807b 0x153c2ce8a3880cb 0x24a42a388111026 0x3ba040c3e70b7a) (w 0x24a424488130b3a 0xf741f783c70882 0x16d41e884af09f6 0x1abc04088030276)) (q (w 0x18ac45589b1131a 0x1504402880700ca 0x3ec062856b007a 0x2943ef80ed0ea2) (w 0xa0c37a80010076 0xec405856700aa 0x2042032c001014a 0xd242ce89ab064a))))))) (q (q (q (q (q (q (w 0x2e64040c5ed0bce 0x151c494854f1026 0xea051c28307ce 0x153c04040af9b6e) (w 0x2bc40984cb0afe 0x18ac4c680a31006 0xa0c01e8541100a 0x159c02a82290076)) (q (w 0xf605280011016 0x19401e86f502dd 0x202c2b380550506 0x110c01d8001014a) (w 0x6000880502ce 0x3ec11b8a8d0189 0x2943ef803b8002 0x2a0c48c8b32807b))) (q (q (w 0x115a032c3e70a8e 0x574032810b08da 0x40b380a507ce 0xec5c440658a82) (w 0xd245eb4081814a 0x18ac33389d914ee 0x28e5a1855d0276 0x4ec2de818914d9)) (q (w 0x28c14f800100ee 0x233411780650102 0x111c1e1867e80ef 0xcdc29d83f100ae) (w 0x1b541348a650c86 0x18ac13c84230cce 0x31409d816b19ea 0x194466829f00ee)))) (q (q (q (w 0x22a40528b890102 0x1961f0818480af 0x15c058816702ba 0xec5ec40778002) (w 0xc1201dc001014a 0x30241a48abb0862 0xef42808bd7098a 0x4ec4e58cf513b2)) (q (w 0xec11788cd1686 0x1d02040c00100ee 0x1a32051c5630752 0x7b40eb81a50c82) (w 0x48c2e98023079e 0x3164066830300d6 0x25244bc80a30e7e 0x23dc31688bf0c32))) (q (q (w 0x2e240628cf514da 0x88c03b803b0102 0x2334052823f0162 0xe6a011c8a900ae) (w 0x137c0c2403b8a7e 0x59c0ae801b8036 0x306c40840578002 0x320427f85bd0a9e)) (q (w 0x18ac4c6819f1026 0x27c40ca84c50aba 0x13f203bc03d0002 0x204426289790526) (w 0x5ac35080590c5a 0x1dc06284230276 0x2945c685230e5e 0x1504011800113e2))))) (q (q (q (q (w 0x16602b8803007a 0x160468281b717c9 0x1fe414181c306aa 0x13142b3819f00aa) (w 0x4ec0ca87f10e9e 0x15c0b384f3046e 0x27c42918059014a 0x25fa03bc0010046)) (q (w 0xbb41a482f50492 0xa7c53b81cf066e 0x1d3c59487f88103 0x27c40528195033e) (w 0x13f426289b8815f 0x1fa40578021018a 0x26c44c689490102 0x5ac315862d0cce))) (q (q (w 0x44f8852300ee 0x15c02c813b014a 0x8c2a08b8d0046 0x204470f8a8680b3) (w 0xa0c05882230b02 0x18b445f856700aa 0x1f7c01e872f0aba 0x103a01ec0a51016)) (q (w 0x2f9404d8543184e 0xa0c2c086cb0afe 0x323c60c4077814a 0x27c427e8513178e) (w 0x32040e08aba8103 0x1d8404084c5033e 0x1dc02a856710ce 0x148c01e82370162)))) (q (q (q (w 0x44f880590436 0x2c201ec02300ae 0x1dc5ef405780b2 0x29401e87f100ae) (w 0xef42c140238046 0x320c24e84e4807b 0x7c401e85030b06 0x4c03281671152)) (q (w 0xe5a01ec0010046 0x131406983dd0746 0x14045e385230522 0x86c28182a902fe) (w 0x40b38065007a 0x1b4009808501f6 0x64f880a50046 0x113c55181f30391))) (q (q (w 0x23c140825d04ee 0x40c0aa4023847e 0x259450b8aa108e6 0x7dc0ba403d80aa) (w 0x28f202cc15100af 0x241c51b809908e6 0x8fc0f780590366 0x12ac05283e7007a)) (q (w 0x27fc600403d801a 0x27450b800502f2 0x140aa4077814a 0x23bc6ea4081942e) (w 0x8b41568c9909d6 0x468d408f80ee 0x2a8c57385168137 0x26c20e822f0506)))))) (q (q (q (q (q (w 0x2362057c03d0002 0x1e1c2b280550046 0x30e000877f017b 0xe1c551829b0a2d) (w 0x14642cc80d38506 0x34c20e40d58a82 0x30e00080c30356 0x1e2c5a186090e4d)) (q (w 0xbd41928c510692 0xa0c1c38aa3070a 0x1e142b38055045e 0x34e00080bd0f1a) (w 0x80416e854f1585 0x3143c58c510692 0x88c1c38aa3070a 0x107411782830162))) (q (q (w 0x1e344b980bd01a6 0x43bf80af0186 0x150401f88a8817b 0x2f403b88a8807f) (w 0x6ac06a808e80ef 0x20203bc0bd00ee 0x294454809d0b66 0xa0c25b8178811f)) (q (w 0x30e052809d0102 0x2c3c1ff822b021d 0x250c378816509f6 0x19ac33284210c4a) (w 0x2c3449f86df02a6 0x219c265880b0ec2 0x34e43a880b053e 0x24fc19a8207009d)))) (q (q (q (w 0x2634433880b161a 0x1abc358860f12a6 0x27f444b8d210d72 0x219c26580d30446) (w 0x1542b3889910ea 0x1dc047856b0186 0x2e2203bc0bd015e 0x30c5ef40af814a)) (q (w 0x2bc0008771017b 0x1de03b80a50fe2 0x3262057cc490d75 0x30e156828d1baa) (w 0x8b2057c005015d 0x30e6db87d10186 0x7ba03bc9f100ed 0x173a069c3e71462))) (q (q (w 0xa7c2ce8c150236 0x204533893881ab 0x42e1ec850081df 0x294454803d01dd) (w 0x2e4c54b410f8136 0xe84278411b8aa6 0x48e1378b1d0a02 0xf409141318036)) (q (w 0x4e622f86d08247 0x76402a413b997e 0x54e10b805482a3 0x27a04bc09700a9) (w 0x24402a409f847e 0x25604a80548123 0x15204ec09d00a9 0x29cc02a415d94e2))))) (q (q (q (q (w 0x59e383805482cb 0x1520b8c23f0f3d 0x4cc02a417f980a 0x61663180548267) (w 0x1520c4c40b00a9 0x347c02a418d9352 0x69611f8398832b 0x16620d3c80100a9)) (q (w 0x8fc0f741ab847e 0x70611f8890836f 0x2ea20e1cb6900a9 0x2f9402a41cb847e) (w 0x7260e48054839f 0x1520ebc5dd00a9 0x18e402a41d98eb2 0x786417805483bf))) (q (q (w 0x1520f6c23f1385 0x2ab402a41ef971e 0x7ce6ce805483e3 0x152100cbc300a9) (w 0x62c02a42178d1e 0x87e11f891e8317 0x31a114c3df00a9 0x24f402a40c7847e)) (q (w 0x7f60fe80548457 0x152116c29d00a9 0x8fc10842378d4a 0x36e06d80548423) (w 0x15208ec11d00a9 0x32c02a423f84aa 0x90614a80548197 0x152124c29700a9)))) (q (q (q (w 0x55402a4005800a 0x956373805482ab 0x15212ec6ef00a9 0x83c02a4135826a) (w 0x98e1778054841f 0x1520c8c19100a9 0x7e402a42699242 0x8be117805483f3)) (q (w 0x15212cc25900a9 0x2bc02a40318062 0x71e0e38054815f 0x152040c08100a9) (w 0x79c02a4227844e 0x3fe07f805483cf 0x152011c02300a9 0x44070405581de))) (q (q (w 0x4c042400b8016 0x159c011808a8023 0x43bf80770f0a 0xcc51e80548003) (w 0x274011c08102f2 0x21600080a50067 0x115c061408b9c2a 0x22c03b8013014a)) (q (w 0x15fc11d836c8187 0x3861488b6d1546 0x2f600080bd0115 0x21d438d81990ec1) (w 0x1dc07080bd01df 0x88a045c0c30116 0x1464000803d007e 0x384047403d8116)))))))) (q (q (q (q (q (q (w 0x3ba000c001007a 0x21403b80010ace 0x1fc42b381d88003 0x46c04d403d814a) (w 0x43c00081310002 0x408d8122807f 0x409d803f021e 0xc68d400193e2)) (q (w 0x10643bf403f8002 0xd3c02540778eea 0x1c0c3a48d31099a 0x1c14339856704a2) (w 0x1dcc05f877d00ee 0x43ba877f0ef2 0x1e143c5803f0aa6 0x1a1a025c0010006))) (q (q (w 0x15342a382070a9e 0x414008407787ce 0xd443be897313ea 0x150450580770f1a) (w 0x1dcc3c68351053e 0xb845da804b0eea 0x21600080030f16 0x250c05882570071)) (q (w 0x2ed43c584a70cf2 0x400187750ee6 0xc3ba877f0832 0x2c43bd408b8002) (w 0x229c3ba83510c96 0x1e343bf808b12e6 0x21400080030ee6 0x3782025c2e10096)))) (q (q (q (w 0x28c01c40858002 0x44c0f7896b0d2a 0xda41bb81370ce2 0x37ac25282ff05c2) (w 0x22e70a85630212 0x237401c89351165 0x274045889303fe 0x233470a8acd000a)) (q (w 0x22e17f804b05c2 0x2b3404089070c4d 0x22c04dce15011f 0x29b4170804b010a) (w 0x2f600080668147 0x152061c1370319 0x15040d589f1017e 0x28e170804b0146))) (q (q (w 0xe2061c0e90185 0xb840ff80e18162 0x41258b1481df 0x299c0f7410585fe) (w 0x41428f81210e82 0xe466e8a3f10d2 0x4244498deb02fe 0x23340518acd01de)) (q (w 0xb84002808505fe 0xb84047804b013a 0x29b470a80850096 0x3be1028d0e811f) (w 0x45a082c04b011e 0x43e0338081120e 0x684110822b1b71 0x4860008dc6822f))))) (q (q (q (q (w 0x36346ab4123820a 0x28c17080b10072 0x48c17f81050aa6 0x28e0828d37011e) (w 0x48e04682050825 0x48c00ac5670029 0x28c082804b0002 0x22c042408f811e)) (q (w 0x28e4a182568117 0x227c0c1867919ea 0xbfc0ff847d071e 0x2c401c88cd010a) (w 0xb8404780010116 0x26c042408b959a 0x29b4170804b0116 0x12c2b380668117))) (q (q (w 0xda2033c0011046 0x1da44e680d70186 0x2782061c81305fe 0x1bb46d086790146) (w 0xe417f8769139a 0x23c40980c30162 0x28e170804b00ce 0x411c8a3f1005)) (q (w 0x112c3a840c3813a 0x22c06180b1159e 0x28c025806705fe 0x1dc46988668187) (w 0x150414f859d01aa 0x368412b89e080ef 0x250c03b80b10072 0x25ac4f5898d117e)))) (q (q (q (w 0x19c433986750cf2 0x28c0618c3506a2 0x19c17f808f05c2 0x95c0c188668147) (w 0x159c03b89fd08fa 0x27ac4c688bf1286 0x19cc33a867912d6 0x1e7461a83510ce2)) (q (w 0xbfc04780a31832 0x148458a407780ce 0x259c01140a3819a 0xb8403b88750ace) (w 0x2a41c440238096 0x24a005c1170016 0x19c00580778ace 0x4025808b0046))) (q (q (w 0x20dc115819680cf 0x19c43a8567073e 0x22c02580010046 0x2c409b831a8047) (w 0xddc3388665031a 0x12a441488a506a2 0xb143354067800a 0x1d9c6fc831b0092)) (q (w 0x1ee450c818d026e 0x12a445283511116 0x2c01c8067000a 0x23c408887b0116) (w 0x8c41482e10096 0x37e412440678002 0x19c04e818d026e 0x20441a880390952)))))) (q (q (q (q (w 0x2c002808f114a 0x22c011882910f6 0x19e00082e10096 0xfe42c784ed06a5) (w 0xc3c2f683c708f2 0x27451f886d027e 0x19e4332898d1286 0x21ec1bb86710ce6)) (q (w 0x2ba049c8a506a2 0x24c51482e1008e 0x15ac025800b00ce 0x23c408887b0116) (w 0x159c00080231052 0x32ea005c023112e 0xcaa011c7850236 0x10ac2f68c810a9e))) (q (q (w 0x1de427484fd098a 0x2d4c05140478f1a 0x2c401c80470e4e 0x263445f80d50436) (w 0x19d43c3896b13d6 0x30d42b186710ce6 0x2c011878d06a2 0x2ed43ba87850ee6)) (q (w 0x98c17080010006 0xc3c285670002 0x27fc04040238002 0x385404e82e102f2) (w 0x12e04e81e8808f 0x13c2033c00b0046 0x140458e8af70d6e 0x249c02a40818a06)))) (q (q (q (w 0x8e011800b05c2 0x69408540559c2a 0x2c01180551726 0x15670a80668047) (w 0x202033c56700cd 0x1540118067107a 0x1143b340238016 0x12c005404590da)) (q (w 0x8c00080030f16 0x2e01188970ace 0xa7c07d80b51485 0x2c2de8039119a) (w 0x88c005402385c2 0x2145668d1b0046 0x17c2b184c28047 0x8c17080328097))) (q (q (w 0x1444285858a8047 0x8e70a80228067 0x67c56f84e709f9 0x15044f880230016) (w 0x122011c00b0446 0xd442b188cf0aea 0x162448d80011bc2 0x46f08d1b035a)) (w 0x15646685410046 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(1,136352328269855),(2,100066229575726),(3,56079455363103),(4,98967590600839),(5,16644522039),(6,1794187),(7,98967590600843),(8,704545),(9,1761313),(10,1008911879311319073),(11,100614307520609),(12,164713282907300581937537245383196120678425),(13,15101288642),(14,436943330585774325228765961568513371095055),(15,124824800856404757194203143),(16,14564114486),(17,139104328564791),(18,864774701002792985),(20,117660295028871),(22,14832738439),(23,1237127),(24,1085467577566765102),(25,203417369485362),(26,132503030603822),(27,309521584070598965404646113312),(28,14362787926),(29,9003078576544293470322),(30,12953313334),(31,136355549495454),(32,905307647472943244),(33,123155504037921),(34,5030634334695619213919778683445280),(35,16107429943),(36,284745856294081232413839851546),(37,1080987068757426209),(38,132502560841774),(39,940939008212741659945257631770),(40,1139543211977048258),(42,8855274911780412252192),(43,120407194812563),(44,14698143891),(45,8264952087524081385505),(46,1067449878442000520),(47,1008911880251293729),(48,873801694353547418),(49,68006320518841043609927702),(50,123709756719298),(52,9150566945894354174049),(53,12618117929805699014681),(54,12214255649),(55,66193153172863779785138198),(56,9731956782),(59,123158187597857),(61,131951261270128),(63,554655474912249341555520970785),(64,1135043461714288834),(65,1187979),(67,623987672086631186031477907488),(72,87420772114478),(74,9597706286),(75,87420772081710),(77,8855446061763344736289),(78,10671480878),(79,5829819724262903169071),(82,1581239),(83,37783396492986990186651673),(85,1121498023584948377),(86,20771641865699894035115444214281109538),(88,1761394),(91,614085966415816501892018495552),(92,8855301933377975492641),(93,94018043199622),(94,102265252216878),(95,139104395944130),(96,284754017687187867269845041178),(98,14362820694),(99,76473708761158928214941743),(101,1116995523334570030),(102,11437526309087280939033),(104,968390481808998542),(105,124259512303775),(108,19647110820264355939172366),(109,1139543209157746734),(110,873804443132731438),(111,37783211994024354503131168),(112,12214747222),(113,10551929453568162258958),(115,136902151200949),(117,539779639380968430153400311830),(119,1139547061341118510),(127,968374533319565358),(128,124528251295934270784405529),(131,132503030833198),(132,16107430035),(135,67706930267886091271258145),(137,118208171556999),(138,1282433060372415482014186588631965640765464602),(140,7896026205551691227270),(142,8892398124745010528302),(143,2332717292293651395036583345496090),(144,12482773039),(145,1139547061341118609),(146,9150449855604658192552),(147,118208171548817),(148,139102583791803),(149,74962293209700663739490401),(150,869297544567799922),(153,106115422920750),(154,842273195406966830),(156,136904298905794),(157,16711950530),(158,136905372827849),(166,14430060714),(168,100616656707630),(169,11476754478),(170,716152614362857518),(174,103915459821614),(177,8855423550362210926625),(178,93469830922286),(179,819748600200347694),(180,138551351525437),(184,1017924578943516719),(185,995414825332072599),(189,87421510402183),(190,1080987066474815521),(192,343041848662203887345714254860955479695382),(194,101716235460654),(195,4612095891077415190557),(196,80273945772062),(197,7342646401887424823342),(198,87421510402094),(199,1080969470195015711),(200,53172324761635594105796638735264383006),(201,123155906756641),(202,8375664084310824402990),(203,123158188392481),(206,711652313672458273),(209,2535600816706162257166770865717280),(211,129755929518126),(212,203417369329699),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(219,124259512303663),(220,873793445264703622),(221,873797843311214726),(222,11806758416042317692960),(224,467997858884264295008499187759),(225,68311208714753519209463854),(226,129757540212782),(227,614091105605122149400161222702),(228,810742502202130478),(229,7084346955458032042031),(231,1049438780548005934),(233,1116992771199459367),(234,557134680053386916845965181064),(235,1085474175777726510),(236,100066228879406),(237,337597330710349140059577042347265154826272),(238,123157584338977),(239,1139543212044017710),(240,15167741998),(241,41875225666774144392830268248814780438),(243,9187487461129847054367),(244,1843342),(246,108862255489071),(247,716157013416009774),(248,100615985487918),(249,14698143790),(251,14698078355),(252,123707340152878),(254,102816552149038),(256,7158142938402234974254),(260,102815478431790),(261,1342104577746755594),(262,86870948790302),(263,100067370704942),(264,74962256122560481793802287),(265,14315123814493904920648),(266,64987621918987124745617555),(267,1085466478256726062),(268,6899902026121064046707),(270,1085491218275115153),(271,9335137989766394544175),(273,2039922),(274,9187564032779477336240),(275,909827191696637998),(276,134702725242926),(278,1135039062660833326),(279,12953428014),(280,8301953674156514082849),(281,124258371461166),(282,8265123232001669980187),(283,1135013221519966254),(286,8301854571868054609943),(287,136351992184878),(288,124259512229934),(289,14429511726),(297,4888617853993263303116805355560992),(298,75263897281637281398374430),(300,463015871227637802397853810719),(301,8194885791725961331990504667365408),(302,67706745692307279495569438),(303,842266599142613106),(305,105563719843873),(308,123708816744494),(310,1139543212111069356),(311,1085491219684409537),(312,6490985149463174689204974150713376),(317,132504104542361),(318,12886196257),(323,4543799549293510889592769497784342),(325,13087531054),(327,136905372278929),(336,6510963002542203947807878729392159),(338,11289920815357093109778),(340,132506252230832),(344,136905372278830),(346,123155503128607),(347,132504104698025),(348,8892344074953620176926),(349,950359589014364275),(352,71946777681972486200700469567958466566),(355,15053047625036465766440),(356,1302667),(359,1135030815786524817),(362,23021416385294900060731287759221440807959687061530),(363,2332729673507802052770283804442656),(367,11806461178467179749408),(376,15101083801),(390,26296202859673312393682958),(391,12987070831177367224352),(392,138545310736445),(393,94905288935630121780789279),(396,111610229211183),(399,136904298930370),(404,225331384312115152915699851293),(429,596724882332046277840820723744),(435,986394980821057670),(437,7084391982655930638369),(442,1499250),(446,1346594981489491974),(447,2535548817784198423378719775211526),(456,1008923974476546137),(463,123158188458017),(464,1753293),(469,7158178972145177116786),(470,132506319429812),(471,116561924391106),(474,23757373539),(476,1135039062660849834),(478,139103321997465),(505,102814673125422),(506,12550758446),(509,86445095576572960602062879),(513,15168282794),(515,13557293102),(525,247613398103517339262421909510),(540,9003029042994028437618),(542,8154433776309922652310),(548,986399381619105906),(552,15235178610),(555,136353804632179),(559,14362976450),(568,14698602650),(582,977399330331181209),(587,1121515617918664857),(595,11806479192865622130720),(604,12766061192959392145434),(609,1080969474289303585),(625,7933045819780329840787),(628,1013429226861772953),(631,1794246),(633,963870386419859479),(644,1859799),(649,1139543211440177346),(659,1751918947952836614),(662,299613227610234533879222730786),(664,13282160193960348811304),(665,14942272545964605792262),(669,1666451723256750181),(672,1859699),(677,8043622688235273388190),(683,1008889886260535383),(684,16980222122),(685,8043591158639566766235),(687,98967590625448),(697,97318255845422),(705,86871620321313),(710,123709622509771),(714,6936818044912748806259),(715,114855996206822390554787900),(720,1139540460647653546),(722,1085473625149415595),(723,123709488201922),(724,309521583664748076135027572765),(726,6899902032168378056819),(727,15975443353523779272733),(728,2398324453952576544793),(739,1008911880318738465),(741,1008911880318795809),(753,26297162157928485549760526),(754,14429708423),(759,12953452601),(762,1139547611097301186),(764,14942074387581001416719),(766,4237311745521495003114192187113910479922520098),(767,1414224295265525810),(768,64475265903537215234865257122017591328),(771,117661972414599),(773,3481903),(775,3547451),(776,37782916774058281973399612),(784,37783211994006760236449824),(788,1654919),(792,9150593972441799458873),(793,3547423),(795,136902151209131),(801,26297162157928485549760538),(802,16174817453),(806,3383599),(807,8264857497636577525856),(810,3219763),(811,20771641845889226296923010266824966161),(812,136905372475561),(814,16926990841650492131688462),(816,3547447),(817,309519768837001462063827255318),(818,3383611),(827,72846488039983529633185824),(829,3547457),(831,3689727158897085054986),(834,80273610948710),(842,3383639),(845,1302663),(847,11585253399457786454071),(849,2842911),(851,3514715),(858,1843289),(859,120411087536322),(861,1116972981198831736),(862,2040035),(870,102816283836462),(871,136355885326525),(872,136904298823874),(874,3416435),(875,3449203),(881,117661301801154),(894,10551929453568162258970),(898,96723400707105666021908512),(905,299616551934913580619228512281),(923,873801694353686574),(950,9187577554574280925337),(951,869298644481982494),(969,819735405792378934),(974,12482723887),(977,103366643630126),(981,1008886590141939808),(983,123617277192009961460531234),(985,1715922041670549530),(989,309517654212945806846964482062),(998,1400971),(1000,16980517040),(1002,12618090910408166268950),(1028,83572547919905),(1049,37783211917454912755327005),(1056,16980517033),(1063,2398324453952106733582),(1071,16712040618),(1090,2398324455051618361358),(1109,3383583),(1113,1117015863091576921),(1119,3449209),(1124,284755528881373903497283764246),(1125,36574286124867380446691360),(1126,16107651130),(1130,79169199546393),(1132,1080950781651984414),(1134,4464621020978478514208),(1135,36574286084320138245832736),(1146,11179118752074287013902),(1147,86441553801713007995387935),(1152,16711598166),(1153,13288857745),(1155,10671562887),(1157,9298239983722609852550),(1160,11437526296992653131814),(1172,139104396001482),(1173,19647258394216945615552526),(1177,16711950489),(1179,118208171557017),(1181,13624508557),(1183,119853613015067),(1185,3514721),(1187,16913399932),(1188,3449143),(1189,160949132097927575430135726094),(1190,72846488039968136470396960),(1191,76169410834020367063048214),(1193,3383643),(1194,29319845736440270149992480),(1196,2580767),(1204,8855279415932480438384),(1205,3383607),(1208,19647073926779507122053142),(1209,9298167939323516395550),(1210,1292563883072208918),(1211,1121499673859096746),(1212,3449175),(1216,9298023807094487400602),(1217,981847947531182163),(1221,9150593984536427307062),(1222,3416445),(1223,58034269161203918065491990),(1228,102815008759955),(1229,1139516821147631770),(1230,2535585955985303265378411156332566),(1240,3416411),(1244,12765664863547799822362),(1245,139104395993282),(1250,117661167575174),(1251,106114751733806),(1258,19647110820264355939139598),(1264,138553499271261),(1267,74960522092585459152912536),(1268,11806208971939372072977),(1269,3383667),(1272,195),(1273,1116998272919207993),(1274,37783211921949166198521888),(1280,102816753819802),(1281,79172421034033),(1284,13872496542762679066649),(1285,9298275992726473170974),(1286,16175169585),(1288,16710942806),(1289,8053899350),(1290,12618009843414642122777),(1294,11208343687),(1295,13651153631026661179442),(1299,1135026961186775067),(1309,15167873163),(1311,1794190),(1312,15167774859),(1313,1966108),(1315,139104396001450),(1316,1666466560019808306),(1321,34758831188952601950732314),(1323,1080987066475610142),(1324,7084369466306188484638),(1329,12765561280206010277919),(1331,119859250946183),(1332,986406529451647123),(1344,213860112490506),(1345,139103322202328),(1346,105563720712225),(1352,7158178974346951868550),(1354,128107803230342),(1355,136355617013960),(1361,12953493680),(1364,1139547061341454524),(1380,134702725243050),(1381,2535585955985303143781221217329166),(1382,16107962464),(1384,12765709902292852490266),(1385,1269899),(1391,16980394189),(1395,16174817449),(1402,65289853400927223210492040),(1406,87421510402187),(1407,37782916774043986778521632),(1413,13490069639),(1418,36573843362462369485094944),(1423,1851531),(1424,9597673518),(1426,65289890366482862352572564),(1427,8043645190834743615543),(1431,309521584070549411513952870417),(1434,12618009843415447429145),(1445,1139516821147566234),(1449,9150296712869919252510),(1451,12765709898993713274909),(1454,12214255663),(1455,29319845722916825407553565),(1461,29319808829440772280672285),(1463,132506990485703),(1464,132506721984657),(1468,123158188507169),(1476,16107618358),(1478,16175087821),(1483,96768433111086),(1486,9597493345),(1488,11806479192865622065184),(1490,9298140884736309698590),(1494,123160135155913),(1497,1860098252708995154),(1498,9150449851754554531870),(1503,10671571089),(1506,102816485294234),(1514,106114214731921),(1515,106115490029721),(1520,128106662256808),(1523,103366643761299),(1525,10551947455322220896270),(1527,86871083065377),(1528,14429593735),(1534,873796744135131270),(1541,118210050646163),(1542,15168397482),(1544,9150666030035837517881),(1551,1008906378531954727),(1554,8043496572600890507354),(1556,554634920996343352894042071099),(1557,119311374540934),(1559,1008911880251637793),(1563,132506319282349),(1568,123155906691105),(1580,963853891262005337),(1582,132504104607790),(1583,986399381686542483),(1589,8264857502583775559738),(1596,819742000445841431),(1600,138553297944777),(1601,138553566380233),(1605,14698594504),(1608,1139547610761617589),(1610,34760011924705551143452694),(1612,139104597450940),(1613,14698561690),(1614,103366643605651),(1615,1117015867252736089),(1623,16174915754),(1625,87421443252359),(1628,114852565094406981922816029),(1630,5608467799828595482657),(1638,100615985512601),(1639,80273610948655),(1640,13490184327),(1642,842268248410013742),(1650,846818694760842776950768074774),(1652,1794183),(1655,981871590588473482),(1658,16107913306),(1661,124806650757288),(1671,13288857646),(1673,9150449852302700060736),(1676,132506721984681),(1677,16107421726),(1680,12987052816778924843040),(1691,16643981359),(1692,98967590600806),(1693,5387097863744826122273),(1694,83572548182049),(1696,12765664862997775466522),(1699,5608057922228349820951),(1704,11437373169657520111647),(1707,15033172015),(1709,711652310853885985),(1715,7896044216647773003834),(1733,7651336278),(1734,596758430023459518457370312736),(1737,1080983764852793371),(1746,1468229559589068806),(1748,119857371897991),(1752,10603585566),(1763,12885426223),(1776,16107700288),(1777,36573585121568230725640221),(1778,106115422855313),(1781,131951194357894),(1789,1117016417008943256),(1793,9298276029566891507864),(1794,9298140900131283918875),(1798,12282224775),(1802,1966127),(1803,10200932376),(1812,58639839069354975732777094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x132c2ba856f15fd 0x632033c5631132 0x19c407486650d3e 0x2161a884a70cc6) (w 0xbf43a0816103dd 0x227c0848deb010a 0x37840698cf500ce 0x233402a8005159a)) (q (w 0x150401182e10002 0x402540239c2a 0xb8404d404b8046 0x3854011804b017a) (w 0x12e07d89008047 0x98a023c04700a9 0x1b42023c0470002 0x2c023828b04d2))) (q (q (w 0x2c1118e150046 0x27c456f85f48047 0x2540a98226808f 0x69c2bf405587d6) (w 0x2a033c55507c6 0x15cc2c0408b8b7a 0xac42778a3f17c2 0x2c01183e7181a)) (q (w 0x200c2118286811f 0x202c2b38541011e 0x22c170803901f6 0xe94645408f8ee6) (w 0x24c12082248127 0x22c00580670a82 0x45204ac02313e2 0x22644378e050846)))) (q (q (q (w 0x206a04dc29f0f1a 0x104a051c81d133a 0x153c42f857f0ae6 0xa7c07540a98bda) (w 0x2be170803901f6 0x2bc47b89590625 0xe414f80fb0146 0x1bc405440af85c2)) (q (w 0x2ac1988b250cca 0x153c30840a9840e 0x2ae2a6854907ba 0xc3c1f7847b0cfd) (w 0x52c3538943095a 0x81c19880c10cd6 0x1df41a884230156 0x1e043ba877f174a))) (q (q (w 0x1504023843f015e 0x2be1708039053e 0x28e3ba80fb0145 0x7c3d2886306fd) (w 0x5140a48141046a 0x2bfc024867112e6 0x153c05183511742 0x8941df813d04c2)) (q (w 0x25404d80af075e 0x1504023800113e2 0x8c033808f053e 0xb8404580390016) (w 0x22e083820e803f 0x11dc24b84f31191 0x21c41140958072 0x23c00f8567036e))))) (q (q (q (q (w 0x8c2a080470002 0x2714687401f8016 0x3f40aa408794ce 0x21e043818d03de) (w 0x1cbc6b380f103c5 0x23e40282e10072 0x4f420885430155 0x132c047808702d2)) (q (w 0x201440988030846 0x7cc002809d0002 0x8c2a08047003e 0xb8400585bd0072) (w 0x1da4513811e810f 0x21f4437842302d2 0x4f4054408f8002 0x101c0b380c90a86))) (q (q (w 0x27840c68a6702c2 0x2145938497184a 0x274000881b06a2 0x22c03380050516) (w 0xe4043808f053e 0x7c0f982e10b7a 0x2c0118541008e 0x18041f78a80810b)) (q (w 0x1bc425680330352 0x52c35386d70ce2 0x30433586690cca 0xd4405582070662) (w 0x108c0c384cb0ea6 0x21421181870eba 0xe4043829f011e 0x7cc17080010b7a)))) (q (q (q (w 0x2c2a08047003e 0x17fc42f40338046 0x1844354854f0c1e 0x260c0b883dd095a) (w 0x15042e48a130592 0x4411835110ce 0x219c14f84cb1016 0x6dc40588751132)) (q (w 0x11c00f80330ace 0x88c00580230a82 0x43c617401f8016 0xc601a80308067) (w 0xb8401180770066 0x1b4200fc01f0002 0x7c019c9f100ce 0x4e203bc00b0046))) (q (q (w 0x294a042c9f10026 0x1cfc02482fd048a 0x24cc2b38823127e 0x11c0db81690f3a) (w 0x21403b80010a82 0x88c0058023003e 0x7cc3ba400b8016 0x1bc42fe8378803f)) (q (w 0xc50540238ce2 0xd415440478002 0x1263d782c6806b 0x344a03bc09d02f1) (w 0xc40e801f14ce 0x7c403b401f8002 0xfc00581d900ef 0x2160058b88807f)))))) (q (q (q (q (q (w 0xfe04285bf007d 0x43b885bd0005 0x1bc430040858016 0x298c150852712a6) (w 0x132c07a80f900ea 0x1fa40c08acb0846 0x1e4404280c5147e 0xd4401887090fda)) (q (w 0xc03385f50ff2 0x1f7c3f2803f0ee2 0x2c3f580010fc2 0x15cc04982248063) (w 0x2b2c3f485bd181a 0x1fe41a8803100e6 0x1dc400180670bea 0x1f843ef87e5007e))) (q (q (w 0x2c2a087eb0002 0x43b880030446 0xcc00140318016 0xc401f80010ee2) (w 0xc600581d90016 0x5c59085530255 0x68c10640338f16 0x2c8423e80330f1a)) (q (w 0xfc07f8017018a 0xc3b5878b0062 0x71c64040338002 0x131415c89f505ea) (w 0x1e34023835104a6 0x1de4019877f01b6 0xc3c587750ee6 0x1504018803f0002)))) (q (q (q (w 0xcc2df80308067 0x11e01f80ef0067 0x201440181db1025 0x30a443040679022) (w 0x229203ac87b10fa 0x7c03a8017008a 0x27401f841107ba 0x19c06281f1031a)) (q (w 0xc4023803303e6 0x7c40c681f314ce 0xc42e280310066 0x17146158502803f) (w 0xc400f81f91a1e 0xdd401885bf0066 0x5c3bf401f8062 0x13a40ce403183ba))) (q (q (w 0xc401a85030742 0x1dc3c587750ef2 0x7c036803f0026 0x16fc00080030016) (w 0x7e005801f00da 0xef454240319c2a 0xc6d8801e8067 0x2c5ae40038002)) (q (w 0x48400f4035803e 0x226435a835a807f 0x5c43a83751376 0x159c405883d112e) (w 0xfc01a8031003e 0x5ec6748a66803f 0xc00f80350222 0x5c0cd8766803f))))) (q (q (q (q (w 0x4342e5403f9a26 0x202022ce0d0f56 0xfc02289f11376 0x400182c91c1a) (w 0x2c00f806d0062 0xe22f85f48003 0x600085bf0069 0x2e40480250e61)) (q (w 0x200fc0170f55 0x2c40944025865e 0x2c840d940318002 0xf9c11384490466) (w 0xd600083f503fa 0x1e1c608825910b1 0x41b887f30162 0x15041ba8034807f))) (q (q (w 0xd600083e70466 0x2022c2ab0001 0xd8c000404786ba 0x1d61fa800080cf) (w 0x203bc3ab0001 0x564000408582b6 0x23e0ab8000810f 0x2049c14f0001)) (q (w 0xd0c000409b867e 0x2a61a280008147 0x2057c3410001 0x9410540b5868e) (w 0x30601282a4817b 0x2061c3610001 0xcf400040c586ca 0x3564cc800081a7)))) (q (q (q (w 0x206bcac90001 0x97c00040db8892 0x3be5f3800081d7 0x207acb4b0001) (w 0x18400040f98266 0x3fe0128c6a80c3 0x2082c2090001 0x3244000410799aa)) (q (w 0x43e60580008217 0x2088ca010001 0x317c0004115993a 0x46e3b78000822f) (w 0x208fc1950001 0x70400041219bca 0x4c60e180008257 0x2099ce290001))) (q (q (w 0x25a4000413d9302 0x5062a58000827f 0x20a2c5950001 0x1b3400041498f46) (w 0x53e2d080008297 0x20a9c1d70001 0x77c0004157838a 0x56e39b800082b3)) (q (w 0x206ec0dd0001 0x25dc00041618432 0x5a62d6800082cf 0x20b8cc370001) (w 0x62c000417f837a 0x4b609680008303 0x20c1c2290001 0x8b400041879336))))))) (q (q (q (q (q (q (w 0x63611b80008317 0x2014c0290001 0x8fc00041298252 0x39e0738000832b) (w 0x20cccbc50001 0xdac00040cb8196 0x67601282548337 0x20cfc25d0001)) (q (w 0x29a400041a19522 0x4d609a80008347 0xb020d2c3f30001 0xfec00041a7804a) (w 0x6601280188357 0x722000c2590001 0x41e083802582ca 0x28720d6c3dd044d))) (q (q (w 0xa20dbc2011642 0x7c35d41bd8486 0x221446e8740803f 0x8405b8a5713e6) (w 0x115c23a84e308ee 0x103415d80cf185e 0x3d403980710532 0x52c2a6819902d2)) (q (w 0x1d42018195034a 0x2de2a0818b0a82 0x41a067c03f1049 0x66405a81b11642) (w 0x15403a80eb81d6 0x1fc0c940b7816e 0x3e40a2407f97de 0x36a409a40f98186)))) (q (q (q (w 0x22ac083c16d00e6 0x378417f817f0ce2 0x62c07c8d1b1712 0x1d42a080cb026e) (w 0x1ea05bc035016e 0x94590890b173a 0x1ee0968031045e 0xbfc01f80011b15)) (q (w 0x32c68d8b891bc2 0x15403a80b700f6 0x1ee09b8106807f 0x17e02f85630171) (w 0x150402f81290315 0x37403f405f8026 0xfc02f8b79025a 0x90c09a403f80ea))) (q (q (w 0xfe01f8acc80bf 0x24ac1948a030ec5 0x33d46f080fb0846 0x1cc03888d91712) (w 0xf7405181a50692 0x1fe2a080750a9a 0x33d40d586a31a81 0x4dc68d80391712)) (q (w 0x1d42a683dd00fe 0x16f409480390a82 0x1fe01a803f0446 0x88c03f85410315) (w 0x1cc0d2407f807e 0x28e0b5816f026e 0x2de0cf819d0ee9 0x1fc05b81e7031d))))) (q (q (q (q (w 0x9b201fcacd007e 0x1d45238553029e 0x2de62e858080ff 0x179c2e784d70159) (w 0xd641ab898d117e 0x5fc31086730cea 0x21bc40d859d05fe 0x2b63f487a510ce)) (q (w 0x4dc23a840d0349 0xf7425684b1083e 0x1d1c24689e10173 0x254c05180e901da) (w 0x433880391156 0x32bc41582ff02fe 0x3a405c40dd80ea 0xe431989530146))) (q (q (w 0x11dc23e86fb0de2 0x167426580df0bce 0x2e406e87f88173 0x153c08e80b7015a) (w 0x1fc2a085490a9a 0x2b603a80cb0116 0x317405cc1cf0b01 0x407040dd80ea)) (q (w 0x37440d82ff01bf 0xb5441540e18fd2 0x6ac45586af061e 0x374058803908fa) (w 0x3ac09b808b00fe 0x32c05680e100aa 0x37601a803f00ea 0x5b456880730359)))) (q (q (q (w 0x1ae4357863312a6 0x132c05880391a42 0x4dc07080dd0ff2 0x1fc02a80ad01d6) (w 0x32c01a803f0116 0x19ec0c840ad80ea 0x2dc37d8bb50eea 0x282c2a7811d0bce)) (q (w 0x1d406585410a92 0x22c03f878d0ee2 0x317408d815a81bb 0xf740a6803881c3) (w 0x254c4a18ad11a42 0x1dd40c886710cf2 0x3ac09b80e1176a 0x1df45d2878d01ba))) (q (q (w 0x1d406580ad0ee2 0xfc045807f00aa 0xd240b340ad806a 0x177c2cd80d70bd2) (w 0x417a8b27092e 0x217c2a7886f1036 0x6ac315898d00ea 0x22641d985268003)) (q (w 0x51c23d84cb0426 0x6a423584ad0286 0x42118d410faa 0x26c436a89790a76) (w 0x3ec0d5862b0c5a 0x1af42a683dd0b7a 0x60c3b6400180ea 0x11fc0b3872d01af)))))) (q (q (q (q (q (w 0x132c05589550692 0x1fa401087f90846 0xf742de80390446 0x8603a86bd0a9a) (w 0x11fc0b380d70e4d 0x25405589550692 0x1df45d2878d0846 0xf7405b80210002)) (q (w 0x217c2a68039023a 0x2b411186bd0b7a 0x22c03f8075195e 0x14b2000c035007e) (w 0x179c2e784d1099e 0xd641ab898d117e 0x5fc31086730cea 0x47405b8631103a))) (q (q (w 0x15042a4859d0a9e 0x1fc43e87a910ea 0x1d406588610116 0x27842a787ba8043) (w 0x73c2bd80730692 0x1d462e818d02b6 0x18c406f881c812b 0x840758137012a)) (q (w 0x21f43f5807500aa 0x106a010c08b00fe 0x134426783c30766 0x33942358143028e) (w 0x26c44bc8d41095a 0x6ac211862b0c5a 0x153401c83dd01f6 0x8411186bd0b7a)))) (q (q (q (w 0x21c43d4886110fa 0x43f5877f10ea 0xfc045807f00ea 0x1346174001806a) (w 0x1d401f800102a6 0x6f400b80ca8003 0x108c428402180ea 0x21f44f085c50156)) (q (w 0x26c1a48acd02b2 0x40de81e10342 0xd4430854100ea 0x41ba80010042) (w 0x343a000c0010b7e 0x14010c09d0302 0xfe0cd80fe800b 0x52c04b80910341))) (q (q (w 0x2740d2404d834a 0x2b4c01040918002 0x115a000c0010122 0x862f984fd0b1a) (w 0x840c582170171 0x5242a681570332 0x862a080750296 0x2048c04717ad)) (q (w 0x290407540218042 0x1d40d280b508a2 0x5b40c440218042 0x115a04ac02500e6) (w 0x150400084030b4e 0x7d45cb409780ea 0x12042e9409d83f6 0x2740ea873113e6))))) (q (q (q (q (w 0x32413888230a56 0x57c677818500e2 0x19c062855b004a 0xd402a80210692) (w 0x1d42ac80310196 0x25c00080b10072 0x22ac338862d117e 0x1c6077815e804b)) (q (w 0x7542958b531629 0x3243c28a590eea 0x33bc03d8185013a 0x314012855b012a) (w 0xe4038834900ce 0xc40588559019e 0x25c01081370002 0x1d4065803500aa))) (q (q (w 0xf8c2748af4804b 0x9c30381c9024a 0x4140c6815d09e6 0x17c09a8165044e) (w 0x4051816d00e6 0x946778075026e 0x9e01a80550042 0x251c02784d31485)) (q (w 0x26341a4807519ea 0x4dc013862b1362 0x8601280350042 0x3bc04d81b71215) (w 0x15401280750042 0x1fc04040219a36 0x8600080210116 0x9600981290065)))) (q (q (q (w 0x9e00080210102 0x47c67d89c7070d 0x9f403a822f025a 0x401280270316) (w 0x409d80970042 0x6141794005800a 0x19c677814102a2 0x62a010c0750136)) (q (w 0x26c11d80210102 0x55c0f081a10262 0xd41ba85410b7e 0x1d4002800103f2) (w 0x21c04286848043 0x2b4c0fc8154804b 0x13400240278126 0x1400080270042))) (q (q (w 0xbfc18640018042 0x8670a8000800b 0x9e07a85a50fa1 0x5c452388410abd) (w 0x172018c0210a82 0x16042bf81410406 0x1cc03c871b147e 0xce69c828d0002)) (q (w 0x2bc3b083491971 0x19743158299131a 0x219c13d8d4702de 0xd614685ef1132) (w 0x1cfc076897502dd 0xa3401a85ef04f6 0x11c444b8d390066 0x15040b880010ace)))))))) (q (q (q (q (q (q (q (w 0x115c018800116ba 0xce0008db10042 0x219a01ac3cd0091 0xed464d86bf0a66) (w 0x27ac50f858b083e 0x275406c867105ca 0x1eb40e8824506f6 0x12617f859d0ace)) (q (w 0xb7c2e780350ba1 0xd617f86710dc2 0x11c44338beb0ec1 0x22ac02480050072) (w 0x21fc44c859d006a 0x15ac00085670f5a 0x34410a8684809b 0x3a439f808317e2))) (q (q (w 0x16c438d82990072 0x1e44888d5105d6 0x1cc1268247009f 0x79401a896b009a) (w 0x208c69c859d05fe 0x1eb443f88971132 0x15ac0008567171a 0x842a081710062)) (q (w 0x2d740008db10066 0x159c00040338002 0x1e4147871a80ab 0xed452485de80bb) (w 0x1ebc39f86c1092e 0x3464411898f110a 0x21fc3d682e905ea 0x18ac36a853503ca)))) (q (q (q (w 0x1740b7862d1292 0x3464411405f8002 0x12c02f82e313aa 0x1741478535048a) (w 0x81c054405f8002 0x263c1338349049e 0xbb414c8d191046 0x18b431789490c16)) (q (w 0x1c6c02f804b02de 0x34e429a805d051e 0xc400080551132 0x8401983ad02e2) (w 0x2d740008db10a82 0x1c41140318002 0x1c32c8456800f 0x15040b880551a72))) (q (q (w 0x36c401880130042 0x81c0cc40138002 0x11c08883828063 0x369202fc0130067) (w 0x1ebc3ea85e30d1a 0x263c433898312f2 0x38c07d84ef0c5a 0x3942de8a13164a)) (q (w 0x6fc0e58225074a 0x208c3c2887f0f5a 0x2e3424b83210b92 0x104a038c5410002) (w 0x16f45858089164a 0xc8402282d10362 0x1cfc24b8071015e 0x7440e6824d109e))))) (q (q (q (q (w 0x2e3444c88230f0a 0x1c63e685410002 0x325203ac8f5049d 0x21d41d883dd0996) (w 0x219c17884130822 0x3ec03a8073147e 0x42d8873f1422 0x1c40cc40759132)) (q (w 0x284407d892a80e3 0x1d412680710692 0x208c3c280130002 0x103a038c05f0042) (w 0x66203ac1bf17c2 0x16042bf80750a86 0x84009807104c2 0x42a018c0130062))) (q (q (w 0x8400980310aa6 0x1934024824e8063 0x12617f837b0ce2 0x1e14039824d009d) (w 0xdec338896b0002 0xdf405e404f85fe 0x6d407980f700a6 0x1340b780d90092)) (q (w 0x19c45c688ab009e 0x842a0800106f6 0x225c17f87850f5a 0x226402f88230062) (w 0x994123804c8093 0x1e1401080010092 0xc444b805f1046 0x32642cd86768093)))) (q (q (q (w 0xbfc02480670aa6 0x4c4118031112e 0x42b3805f0042 0x1a018c00116ba) (w 0x46d880010ace 0x1e00980310066 0x1d82009cce90049 0x4c433898316ae)) (q (w 0x4dc37e862b1362 0x132c45988ca8063 0xe0c43a82f5063a 0x1674009886704de) (w 0xc401c8a130b7a 0x11c00387851132 0x45ae80010ace 0x165c26987b28027))) (q (q (w 0x1d842a783dd10ce 0x34c2a4854d181a 0x196444b82b70692 0x1c09b8d391132) (w 0x159c2a0801302e2 0xee40a240138002 0x40098e148063 0x4050894e8027)) (q (w 0x213c12282ea8067 0x324097404785fa 0x12604486850232 0x28fc20884b910cd) (w 0x1cfc24b83210092 0x31e4019871b008e 0x2e344118a3b0072 0x252431589b10a82)))))) (q (q (q (q (q (w 0x1c09b816d0c5a 0xd2023c0130002 0x225c2ce8005039a 0x15ac0008039008e) (w 0x208c44c887f0f5a 0x4dc0b688ab0026 0x7ac1bd4005800e 0x167417f85cf006a)) (q (w 0x19c400285bd112e 0x5b431688ab117e 0x226443f87ad0ad6 0x1c09b80131046) (w 0x11e4c18642800b 0xc442fc801d04b5 0x2fc434280b30ec2 0x219c1d880470072))) (q (q (w 0x1e438d8a3f0826 0x15ac15f800500e6 0x21fc3d685411476 0x400988231132) (w 0xd2002c007026e 0xcc38d401d8b3a 0x7444b804b051e 0x1eb42b5816d1156)) (q (w 0x4dc411889910fe 0x91c01b401d83ca 0x17444b8a3f10ce 0x1469c801d00e6) (w 0x5c400988991046 0x159c00380010a82 0x2d740008db10002 0x160008e150002)))) (q (q (q (w 0x10f408a802f0631 0x144c1d7845716de 0x17dc200845b0bea 0x154c49480d30bf6) (w 0x38542a08001148e 0x1600280070002 0x1aea003cb5d0001 0x4e006806f19d2)) (q (w 0x1200ec5bf0009 0x4ac09e40338b8a 0x1adc0fb8a83022e 0x29400083e7004a) (w 0x16744198760804b 0x219c4c180511132 0x6843428875004a 0x2c7c42b8b8d002e))) (q (q (w 0x2942a088971046 0x840008567003a 0x1600280330052 0x1400bcdb10001) (w 0x3104090805a800b 0xad41488bd51546 0x2de4002401d9882 0x42b28162804b)) (q (w 0x5f40004033800a 0x15942614035800a 0x18a01bc0050002 0x21a428084c51b26) (w 0x29403680fb0aca 0x440008035006e 0x2a12008c033000a 0x96002802505e2))))) (q (q (q (q (w 0xb4048800f013d 0x140400082310b06 0xaa40f4821d051a 0x440128645003a) (w 0x160008db1000a 0x4fa007c1af02d1 0x58400740118aca 0x48c063400f800a)) (q (w 0x96017817a803b 0x16fc08682c9003d 0x43c007402d800a 0xc22b402f800a) (w 0xb5c06a85568067 0x21d401988990996 0x3c02b88670f5a 0x42b38021000a))) (q (q (w 0x21d2017c02f0072 0x2bf400f805700d2 0x159c002802d0b7e 0x14012802f0002) (w 0x24c5698684803f 0x1794002402d800a 0x254c01185ae805f 0x2264188847b0d52)) (q (w 0xcc3f882d71372 0x10fc017802910ae 0x1d845c684cd075e 0x21fc3d6882310ea) (w 0x23c09b854110ce 0x159c00f802d19a2 0x8e01080050002 0xfa016c5c702ed)))) (q (q (q (w 0xb40cb839f1966 0xe1a011c0050046 0xb6052829113ce 0x61c02280271c29) (w 0xbe1f381a2804f 0x22cc39f859d0e25 0xf443a8899112e 0x9c01789e10ace)) (q (w 0x294000800f0b7a 0x140898023126e 0x6cc18c854c804f 0x2b4c0008033835e) (w 0x179401ac0050126 0x7a013c005004e 0x1eb416b4035806a 0x29401c839110ce))) (q (q (w 0x4a44f0856710ea 0x7c0478035120e 0x8c0028001004e 0x3f469d864e803f) (w 0xac1648bbf0086 0x7c002817502ee 0x2b4c65e80fe8047 0x7c011869b0126)) (q (w 0x241c019401f800a 0x24c5698001003e 0x2d200fc0050046 0x2262011c1a1035e) (w 0x1c6c00e8267165e 0x225c41188670ec2 0xbc2de85671c2a 0x760028bbf0002))))))) (q (q (q (q (q (q (w 0x9e00780570009 0xe0008003018d 0x32043388bb30dc5 0x13f417e89e909a6) (w 0x260c38d873f1132 0x1fc441188670ec2 0x7c01c8001063e 0x9c22b80038006)) (q (w 0x400e85670212 0x760078005177e 0x4ac09e89bb1c29 0x6840998023021a) (w 0x14000801d0592 0x94002401d803e 0x40c007401d803a 0x7406a8ccd02ea))) (q (q (w 0x4e400f401d800a 0x30c02c8c831bf6 0x2940078061021e 0x140ba81770056) (w 0x3540074023803e 0x5d40bb802b0046 0x12007c005014a 0x23544114023977e)) (q (w 0x2ec06a80230e7e 0xb245fe80b50ace 0x740bb81750056 0x3e0008005001e) (w 0x6bc0dd836f0135 0x2b4c0d8801d8372 0x8e002800f0126 0x26ec008809903d1)))) (q (q (q (w 0x1400f800f0002 0x16fc2b380028023 0xb3c00580010b7a 0x3c00f808f0022) (w 0x18da001c021000a 0x1af4018400b81a6 0x3c00580e7014a 0x2c13781388017)) (q (w 0xe008801f0006 0x104c1dd802908ad 0x4400280230132 0x29c3f9400b8006) (w 0x22744348741113e 0xee428480390aca 0xc000821101a6 0x2940478011059e))) (q (q (w 0x7c0058005001e 0xc1378dfa8047 0x7c00580111906 0x8c002800f011e) (w 0xc4838cce8007 0x140078ad30126 0x1605880038002 0x88a005c00306e9)) (q (w 0x36343c5400f8006 0x2008c5530efe 0x9344b8401f9b8e 0x1cfc076894b048e) (w 0x27cc00085670fe2 0xc1ba800f003e 0x159c6ad4023802e 0x8e00f80230002))))) (q (q (q (q (w 0x28fc06d809906cd 0x2012c00307ce 0x166c01d40279a6e 0xec420f88df081e) (w 0x1ac23382450532 0x25ac34a80cd05d2 0x3c4240894d0202 0x1401c80210002)) (q (w 0x3c4f9801f004e 0x470b800306ea 0xc1ba800116ba 0x14040b98178804f) (w 0x140c404808d177e 0x8c013839f003e 0x74c0378c1e8047 0xf9c06d8012804f))) (q (q (w 0x1cc18640138006 0x1cec43d8303147e 0xe400080270026 0x3c01180a509e6) (w 0xc0c5b58018804f 0x1eb444b887510ce 0x9c2b3873f10fe 0x40028039193e)) (q (w 0x6601180a5001e 0xa242a1812d0011 0x16042bc809f051a 0x103c0f6841316e2) (w 0x11a42e983b10a52 0xe4000869d0dd6 0x9e05280030162 0x19840b7824d0199)))) (q (q (q (w 0xc0c70a80270c66 0x439f889718b2 0x2c401c823d001e 0x8c05280030032) (w 0x2d740008db100aa 0x6601180a50002 0x380a013c2c90049 0x9c00c402980ca)) (q (w 0x30432a86c28033 0x7342d183c50a62 0x28242d4842505d2 0x2cd450a8303019a) (w 0x198434a88bf01e2 0x225c3b0889910ce 0x1ae435786b30e7e 0x278427d85670aca))) (q (q (w 0xe464f8d570032 0x400780050252 0x660118003014a 0x1401181290051) (w 0x1c00c8027801e 0xb200cc023014a 0x8c010800f15ce 0x8c69e8d568047)) (q (w 0x6601380190002 0x4a011c6290f25 0x18a43d5401381f6 0xf9c06d800d0026) (w 0x5c00280390006 0x3406d8023001e 0xc1ba800307ce 0x8e02a8874801b)))))) (q (q (q (q (w 0x25ac6a88d8d183d 0x154c17f87050ce2 0x2aa45d685fa804f 0x1d3c2668b5f0692) (w 0x262c3f487eb0aa6 0x9c506800f000a 0x7c00280391a6e 0x3c00685530002)) (q (w 0x1401c40278042 0x9c3ba8bb50022 0x69a008c021001e 0x252c35c807d049a) (w 0x226417f847d061e 0x15444b887510ce 0x2d74001800101f6 0x40028039003e))) (q (q (w 0x5c0078011001a 0xbc400c400b8016 0x102005c27d0016 0x10444e281b91276) (w 0x23409389030592 0x2c00c8cb301aa 0x3e5d68a96801b 0x154c007821f0001)) (q (w 0xc111800d017e 0x11f432b400f8042 0x21d444c871b10ce 0x942b387f1112e) (w 0x7c00280390592 0x2c00180010446 0x3400a800f001a 0x1600c83bd0002)))) (q (q (q (w 0x241c16480770039 0x2c06a8003000a 0x1600183750032 0x2400280910031) (w 0x640028bd50242 0x140588b71152a 0x29400340098006 0x88c0094007800a)) (q (w 0x29400180b10072 0x46d88005000e 0x8c01080091882 0x219c6f187608013) (w 0x8c0038055112e 0x29411180b10072 0x36c40048003000a 0xb2466740078002))) (q (q (w 0x4003890701aa 0x2600d80078032 0x24413d86450281 0x38540048019000a) (w 0x1b3c21c40018002 0x6bc0d9809b016a 0x140448382c900ee 0x1c00080d51266)) (w 0xe4c000c0030032 0x103c1ca80008007 0x6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h78 h80 h95 h103 h115 h117 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4054,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),(R u98 Z1936 98),Z3321⟩,⟨⟨Z329,(R Z4142 u115 115),Z329,Z329⟩,Z1216,Z2233,Z3633⟩,⟨Z542,Z1403,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),(R Z3896 u78 78)⟩,⟨Z780,(R (R Z1654 u95 95) u128 128),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1082 18),Z2070,Z3451⟩,⟨⟨Z353,Z4165,Z353,Z353⟩,Z1251,Z2266,Z3733⟩,⟨Z588,Z1436,(R u55 Z2601 55),Z3916⟩,⟨Z796,(R u98 Z1731 98),Z2977,Z3995⟩⟩,⟨⟨⟨Z185,Z4096,Z185,Z185⟩,(R u55 Z1133 55),(R u34 Z2119 34),Z3506⟩,⟨(R u1 Z423 1),(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),(R u117 Z2733 117),Z3936⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1800 34) 40),(R u127 (R u123 Z3056 123) 127),Z4017⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4124,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,Z2166,Z3579⟩,⟨(R Z484 u2 2),Z1341,Z2358,Z3858⟩,⟨(R Z669 u78 78),Z1530,Z2805,(R (R Z3955 u78 78) u115 115)⟩,⟨(R Z966 u115 115),(R u103 Z1880 103),Z3177,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u53 53),(R u98 Z1949 98),Z3333⟩,⟨⟨(R u103 Z333 103),Z4148,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1223,Z2247,Z3641⟩,⟨Z546,Z1412,(R Z2538 u115 115),Z3901⟩,⟨Z784,Z1659,(R (R Z2933 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),Z2088,Z3460⟩,⟨(R (R Z401 u80 80) u104 104),Z1264,Z2273,Z3741⟩,⟨Z611,Z1440,Z2647,Z3921⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2992,Z3999⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4100,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u55 Z1142 55),(R u34 Z2131 34),Z3524⟩,⟨(R u65 Z437 65),(R u18 Z1306 18),Z2331,Z3816⟩,⟨Z634,Z1500,(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3940 u78 78)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1811 34) 40),Z3071,Z4021⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1191,(R (R Z2195 u47 47) u59 59),Z3593⟩,⟨Z512,(R (R Z1364 u31 31) u59 59),Z2369,Z3863⟩,⟨Z735,Z1541,(R u55 (R (R Z2829 u39 39) u53 53) 55),(R Z3960 u78 78)⟩,⟨(R u18 Z981 18),(R u103 Z1893 103),(R (R Z3199 u61 61) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4063,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u117 Z1058 117),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3341⟩,⟨⟨Z340,Z4152,Z340,Z340⟩,Z1228,Z2254,Z3670⟩,⟨Z555,Z1423,(R u34 (R u18 Z2561 18) 34),Z3905⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),(R u123 Z2940 123),Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2100,Z3465⟩,⟨(R (R Z405 u80 80) u104 104),Z1273,(R (R Z2300 u47 47) u61 61),Z3759⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),Z2670,Z3925⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,Z3003,Z4009⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4115,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,(R u98 Z2145 98),Z3546⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),Z2337,Z3830⟩,⟨Z657,Z1504,(R Z2776 u53 53),(R Z3945 u78 78)⟩,⟨Z934,(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4133,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z1202,(R u123 Z2210 123),Z3614⟩,⟨Z522,Z1381,(R Z2380 u78 78),Z3873⟩,⟨(R (R Z750 u31 31) u47 47),Z1606,(R u55 Z2863 55),Z3964⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z3222,(R Z4044 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4068,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u117 Z1069 117),(R u40 Z2028 40),Z3434⟩,⟨⟨(R u103 Z344 103),(R Z4157 u115 115),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1235,Z2258,Z3719⟩,⟨Z564,Z1427,(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨Z792,(R u98 (R u65 Z1695 65) 98),(R Z2963 u125 125),Z3987⟩⟩,⟨⟨⟨Z147,Z4090,Z147,Z147⟩,(R u82 Z1119 82),Z2112,Z3491⟩,⟨(R u1 Z414 1),Z1283,Z2311,Z3764⟩,⟨Z621,Z1478,Z2693,Z3930⟩,⟨(R u82 Z902 82),(R u103 Z1779 103),Z3017,Z4013⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4120,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),Z3572⟩,⟨Z455,(R u82 Z1329 82),Z2345,Z3840⟩,⟨Z663,Z1515,(R u117 Z2787 117),(R Z3950 u78 78)⟩,⟨Z948,(R u98 Z1840 98),(R u123 Z3105 123),Z4031⟩⟩,⟨⟨⟨Z308,Z4138,Z308,Z308⟩,Z1212,Z2224,Z3618⟩,⟨Z530,Z1398,Z2448,Z3878⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z1630 u31 31) u64 64),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3968⟩,⟨(R u82 Z1007 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3226 u125 125) u128 128),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4055,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1012 82),(R u98 Z1937 98),Z3325⟩,⟨⟨(R u103 Z330 103),Z4145,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1217,Z2235,Z3635⟩,⟨Z543,Z1404,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3897⟩,⟨Z781,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2911 u104 104) u128 128),Z3974⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4073 u115 115),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),Z2076,Z3452⟩,⟨⟨(R u40 Z363 40),Z4166,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1259,Z2267,Z3735⟩,⟨Z590,Z1437,Z2604,Z3917⟩,⟨Z797,(R u98 Z1735 98),Z2978,Z3996⟩⟩,⟨⟨⟨Z186,Z4097,Z186,Z186⟩,Z1135,(R u34 Z2122 34),Z3510⟩,⟨(R u1 Z424 1),(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3794⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),(R u117 Z2736 117),Z3937⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R u127 (R u123 Z3057 123) 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4125,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1184,Z2170,Z3582⟩,⟨Z489,Z1343,Z2361,Z3859⟩,⟨Z694,Z1533,(R u63 (R u55 Z2811 55) 63),(R Z3957 u78 78)⟩,⟨(R Z967 u115 115),(R u117 (R u103 Z1881 103) 117),Z3195,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4059 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1048 u53 53),(R u98 Z1950 98),Z3335⟩,⟨⟨Z334,Z4149,Z334,Z334⟩,Z1225,Z2250,Z3644⟩,⟨Z547,Z1413,(R u34 (R u18 Z2551 18) 34),Z3902⟩,⟨Z785,(R u34 (R u1 Z1663 1) 34),(R (R Z2934 u59 59) u61 61),Z3979⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4078,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1095 18),Z2091,Z3462⟩,⟨(R Z402 u104 104),Z1267,Z2276,Z3745⟩,⟨(R Z612 u80 80),Z1442,Z2652,Z3922⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2997,Z4000⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4101,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u55 Z1145 55),(R u34 Z2132 34),Z3525⟩,⟨(R u65 Z440 65),(R u18 Z1308 18),Z2332,Z3817⟩,⟨Z638,Z1501,(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3942 u78 78)⟩,⟨Z917,(R u40 (R u34 Z1812 34) 40),Z3087,Z4023⟩⟩,⟨⟨⟨Z262,Z4130,Z262,Z262⟩,Z1197,(R (R Z2196 u47 47) u59 59),Z3595⟩,⟨Z513,(R (R Z1366 u31 31) u59 59),(R Z2377 u78 78),Z3864⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1547 u78 78),Z2859,Z3961⟩,⟨(R u18 Z983 18),(R u117 (R u103 Z1894 103) 117),(R (R Z3200 u61 61) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3412⟩,⟨⟨(R u103 Z341 103),(R Z4154 u115 115),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1229,Z2255,Z3697⟩,⟨Z556,Z1424,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨Z789,(R u98 (R u65 Z1689 65) 98),(R u123 Z2942 123),Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),Z2102,Z3467⟩,⟨Z406,Z1274,(R (R Z2302 u47 47) u61 61),Z3760⟩,⟨(R Z616 u80 80),(R (R Z1470 u31 31) u61 61),Z2690,Z3926⟩,⟨(R u82 (R u65 Z866 65) 82),Z1766,Z3004,Z4010⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4116,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1158,(R u98 Z2148 98),Z3553⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2339,Z3833⟩,⟨Z658,Z1509,(R u117 Z2781 117),(R Z3946 u78 78)⟩,⟨Z935,(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨Z300,Z4134,Z300,Z300⟩,Z1205,(R u123 Z2216 123),Z3615⟩,⟨Z524,(R Z1388 u95 95),(R Z2381 u78 78),Z3874⟩,⟨Z761,Z1617,(R u55 (R u40 Z2865 40) 55),Z3965⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z3223,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4069,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1070,(R u40 Z2029 40),Z3437⟩,⟨⟨(R u103 Z345 103),Z4162,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1236,Z2261,Z3722⟩,⟨Z565,Z1428,(R u55 Z2595 55),(R Z3912 u115 115)⟩,⟨Z793,(R u34 Z1719 34),Z2965,Z3988⟩⟩,⟨⟨⟨Z160,(R Z4091 u115 115),Z160,Z160⟩,(R u82 Z1120 82),Z2114,Z3495⟩,⟨(R u1 Z417 1),Z1285,Z2320,Z3765⟩,⟨Z622,Z1479,(R Z2695 u115 115),Z3931⟩,⟨(R u82 Z903 82),(R u103 Z1790 103),(R u127 (R u123 Z3045 123) 127),Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4121,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3574⟩,⟨Z459,(R u82 Z1331 82),Z2351,Z3841⟩,⟨Z664,Z1516,(R u117 Z2788 117),(R Z3951 u78 78)⟩,⟨Z949,(R u98 Z1841 98),(R u123 Z3106 123),Z4032⟩⟩,⟨⟨⟨Z314,Z4139,Z314,Z314⟩,Z1213,Z2228,Z3619⟩,⟨Z531,Z1399,(R (R Z2458 u47 47) u64 64),Z3879⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z3970⟩,⟨(R u82 Z1008 82),(R u40 (R u34 Z1918 34) 40),(R (R Z3227 u125 125) u128 128),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,(R u98 Z1938 98),Z3327⟩,⟨⟨Z331,Z4146,Z331,Z331⟩,Z1218,Z2240,Z3637⟩,⟨Z544,Z1406,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3899⟩,⟨Z782,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2912,(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4075,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1088 18),Z2077,Z3456⟩,⟨⟨Z385,Z4167,Z385,Z385⟩,Z1260,Z2268,Z3737⟩,⟨Z599,Z1438,(R u55 Z2606 55),(R Z3918 u78 78)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),Z2989,Z3997⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4098,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u55 Z1136 55),(R u34 Z2125 34),Z3512⟩,⟨(R u1 Z426 1),(R u18 Z1302 18),Z2329,Z3800⟩,⟨Z632,(R Z1498 u125 125),(R u117 Z2745 117),Z3938⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R u127 (R u123 Z3063 123) 127),Z4019⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4126,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1187,(R (R Z2191 u47 47) u59 59),Z3589⟩,⟨Z501,Z1355,Z2363,Z3860⟩,⟨Z695,Z1535,(R u63 (R u55 Z2815 55) 63),(R Z3958 u78 78)⟩,⟨Z970,(R u117 Z1886 117),Z3196,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,(R u103 Z1997 103),Z3337⟩,⟨⟨(R u103 Z335 103),Z4150,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1226,Z2252,Z3651⟩,⟨Z550,Z1418,(R u34 (R u18 Z2557 18) 34),Z3903⟩,⟨Z786,(R u34 (R u1 Z1666 1) 34),(R (R Z2935 u59 59) u61 61),Z3980⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z2094,Z3463⟩,⟨(R (R Z403 u80 80) u104 104),Z1268,(R (R Z2297 u47 47) u61 61),Z3756⟩,⟨(R Z613 u80 80),Z1444,Z2655,Z3923⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),Z2998,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4102,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u55 Z1148 55),(R u34 Z2135 34),Z3536⟩,⟨(R u65 Z443 65),(R u82 Z1316 82),Z2333,Z3820⟩,⟨Z643,Z1502,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3943 u78 78)⟩,⟨Z922,(R u34 Z1813 34),(R (R Z3092 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨Z289,Z4131,Z289,Z289⟩,Z1199,(R u123 Z2199 123),Z3596⟩,⟨Z518,(R (R Z1367 u31 31) u59 59),(R Z2378 u78 78),Z3866⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1551 u78 78),(R u55 Z2860 55),Z3962⟩,⟨(R u18 Z986 18),(R u117 Z1898 117),(R (R Z3201 u61 61) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u117 Z1064 117),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3417⟩,⟨⟨(R u103 Z342 103),(R Z4155 u115 115),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1231,Z2256,Z3716⟩,⟨Z557,Z1425,(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨Z790,(R u98 (R u65 Z1692 65) 98),(R u123 Z2952 123),Z3985⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1114 82),Z2103,Z3488⟩,⟨(R u1 Z408 1),Z1280,Z2307,Z3762⟩,⟨(R Z617 u80 80),(R (R Z1471 u31 31) u61 61),Z2691,Z3927⟩,⟨(R u18 Z890 18),(R Z1769 u39 39),Z3013,Z4011⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4117,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1161,(R u98 Z2154 98),Z3555⟩,⟨(R u65 Z450 65),(R u82 Z1325 82),Z2341,Z3835⟩,⟨Z659,Z1510,(R u117 Z2782 117),(R Z3947 u78 78)⟩,⟨Z937,(R u98 Z1829 98),(R u123 Z3099 123),(R Z4028 u115 115)⟩⟩,⟨⟨⟨Z302,(R Z4135 u115 115),Z302,Z302⟩,Z1210,(R Z2218 u111 111),Z3616⟩,⟨Z525,Z1394,Z2435,Z3875⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),(R u55 (R u40 Z2869 40) 55),Z3966⟩,⟨(R u82 Z999 82),(R u34 Z1912 34),(R (R Z3224 u125 125) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4070,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R u40 Z2031 40),Z3439⟩,⟨⟨(R u103 Z346 103),Z4163,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1247,Z2262,Z3724⟩,⟨Z575,Z1432,Z2598,Z3914⟩,⟨Z794,(R u34 (R Z1729 u2 2) 34),Z2966,Z3991⟩⟩,⟨⟨⟨Z172,(R Z4092 u115 115),Z172,Z172⟩,(R u82 Z1121 82),Z2115,Z3496⟩,⟨(R u1 Z420 1),Z1286,(R (R Z2323 u111 111) u125 125),Z3767⟩,⟨Z625,Z1481,(R Z2697 u115 115),Z3933⟩,⟨(R u82 Z906 82),(R Z1796 u115 115),(R u127 (R u123 Z3050 123) 127),Z4015⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4122,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3575⟩,⟨Z460,(R u82 Z1332 82),Z2356,Z3848⟩,⟨(R Z665 u78 78),Z1527,Z2793,(R Z3952 u78 78)⟩,⟨Z951,Z1852,Z3111,Z4033⟩⟩,⟨⟨⟨Z317,Z4140,Z317,Z317⟩,Z1214,Z2229,Z3620⟩,⟨Z539,Z1400,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3881⟩,⟨Z778,Z1643,(R (R Z2908 u104 104) u119 119),Z3971⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),Z3317,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u98 Z1948 98),Z3328⟩,⟨⟨Z332,Z4147,Z332,Z332⟩,Z1222,Z2242,Z3639⟩,⟨Z545,Z1407,(R Z2511 u53 53),Z3900⟩,⟨Z783,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2922,Z3977⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),Z2086,Z3458⟩,⟨(R Z400 u80 80),Z1262,Z2269,Z3739⟩,⟨Z600,Z1439,(R u55 Z2613 55),Z3919⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),Z2990,Z3998⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4099,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u55 Z1139 55),(R u34 Z2128 34),Z3521⟩,⟨(R u65 Z434 65),(R u18 Z1303 18),Z2330,Z3813⟩,⟨Z633,(R (R Z1499 u95 95) u125 125),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3939⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1810 34) 40),(R u123 (R Z3068 u115 115) 123),Z4020⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4127 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1190,(R (R Z2193 u47 47) u59 59),Z3591⟩,⟨(R (R Z510 u66 66) u78 78),(R (R Z1363 u31 31) u59 59),Z2367,Z3861⟩,⟨Z724,Z1539,(R u63 (R u55 Z2824 55) 63),(R Z3959 u78 78)⟩,⟨(R u18 Z971 18),(R u117 (R u103 Z1892 103) 117),(R (R Z3198 u61 61) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u117 Z1053 117),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3339⟩,⟨⟨(R u103 Z336 103),Z4151,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1227,Z2253,Z3661⟩,⟨Z551,Z1421,(R u34 (R u18 Z2560 18) 34),Z3904⟩,⟨Z787,(R u34 (R u1 Z1668 1) 34),(R (R Z2938 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4082,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),Z2096,Z3464⟩,⟨(R (R Z404 u80 80) u104 104),Z1271,(R (R Z2299 u47 47) u61 61),Z3758⟩,⟨(R Z614 u80 80),Z1447,Z2656,Z3924⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R Z1745 u66 66) 98),Z3001,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4114,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1150 u31 31),(R u34 Z2137 34),Z3540⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),Z2335,Z3823⟩,⟨Z656,Z1503,Z2753,(R Z3944 u78 78)⟩,⟨Z926,(R u34 Z1815 34),(R (R Z3093 u59 59) u64 64),Z4025⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4132,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1200,(R u123 Z2204 123),Z3613⟩,⟨Z519,(R u123 Z1371 123),(R Z2379 u78 78),Z3868⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1552 u78 78),(R u55 (R u40 Z2862 40) 55),Z3963⟩,⟨Z995,(R u40 (R u34 Z1906 34) 40),Z3221,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4066,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u117 Z1065 117),(R u40 Z2026 40),Z3432⟩,⟨⟨Z343,(R Z4156 u115 115),Z343,Z343⟩,Z1234,Z2257,Z3718⟩,⟨Z562,Z1426,(R u98 (R u82 Z2586 82) 98),Z3909⟩,⟨Z791,(R u98 (R u65 Z1694 65) 98),(R u123 Z2953 123),Z3986⟩⟩,⟨⟨⟨Z139,Z4086,Z139,Z139⟩,(R u82 Z1115 82),Z2109,Z3489⟩,⟨(R u1 Z411 1),Z1282,Z2309,Z3763⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),Z2692,Z3929⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1777 103),Z3015,Z4012⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4118 u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,(R u98 Z2157 98),Z3560⟩,⟨(R u65 Z452 65),(R u82 Z1328 82),Z2343,Z3837⟩,⟨Z660,Z1513,(R u117 Z2783 117),(R Z3948 u78 78)⟩,⟨Z940,(R u98 Z1839 98),(R u123 Z3101 123),Z4030⟩⟩,⟨⟨⟨Z305,Z4137,Z305,Z305⟩,Z1211,Z2223,Z3617⟩,⟨Z529,Z1395,(R u40 Z2446 40),Z3876⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z2898,Z3967⟩,⟨(R u82 Z1000 82),(R u40 (R u34 Z1916 34) 40),(R (R Z3225 u125 125) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4071,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),Z2064,Z3445⟩,⟨⟨Z347,Z4164,Z347,Z347⟩,Z1248,Z2265,Z3726⟩,⟨Z584,Z1433,(R u55 Z2600 55),Z3915⟩,⟨Z795,(R u98 Z1730 98),Z2968,Z3992⟩⟩,⟨⟨⟨Z175,Z4095,Z175,Z175⟩,Z1129,Z2117,Z3500⟩,⟨(R u1 Z421 1),Z1288,(R (R Z2325 u111 111) u125 125),Z3773⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),(R u117 Z2732 117),(R Z3934 u115 115)⟩,⟨(R u82 Z907 82),Z1799,(R u127 (R u123 Z3051 123) 127),Z4016⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4123,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3578⟩,⟨Z472,(R u82 Z1334 82),Z2357,Z3854⟩,⟨(R Z666 u78 78),Z1528,Z2794,(R Z3954 u78 78)⟩,⟨Z960,(R (R Z1875 u39 39) u53 53),(R Z3123 u128 128),Z4034⟩⟩,⟨⟨⟨Z328,(R Z4141 u115 115),Z328,Z328⟩,Z1215,Z2230,Z3632⟩,⟨Z541,Z1401,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3895⟩,⟨Z779,(R (R Z1653 u80 80) u95 95),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3972⟩,⟨(R u82 Z1010 82),(R u34 Z1924 34),Z3318,Z4052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
