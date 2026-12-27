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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12684992683) (lf 120410617757850) (lf 3416479)) (node (lf 11745239183) (lf 31339772698647) (lf 129757540335786) (lf 13087522846)) (node (lf 119307280507017) (lf 1441187618644951072) (lf 3162371) (lf 13087752250)) (node (lf 35736342700049) (lf 15906611405) (lf 3178821) (lf 138554572243056))) (node (node (lf 2617434119) (lf 97318524510351) (lf 139103053766861) (lf 123154966773776)) (node (lf 1812111379) (lf 66524816023577) (lf 24562761774) (lf 12885426211)) (node (lf 32437673615371) (lf 696393) (lf 3522841) (lf 131954281152576)) (node (lf 1384611) (lf 102158438002440724053245970) (lf 3539287) (lf 1384611))) (node (node (lf 900812294115631238) (lf 106114751783057) (lf 1859683) (lf 119856968712216)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 1666395641519685682) (lf 1335416)) (node (lf 981886983952621706) (lf 1646665) (lf 3162407) (lf 1597560)) (node (lf 783718705347707014) (lf 14564368533) (lf 3309923) (lf 783718705347707014))) (node (node (lf 42333143965709) (lf 102816485367955) (lf 1859751) (lf 704540)) (node (lf 47830836371463) (lf 68723570810909) (lf 1693419988130136120) (lf 138550143057966)) (node (lf 18144022470681) (lf 14698520779) (lf 3522871) (lf 138553095848026)) (node (lf 1400875) (lf 66526963769417) (lf 3391859) (lf 1400875)))) (node (node (node (lf 1597575) (lf 15906250925) (lf 68725987057755) (lf 83572547584016)) (node (lf 96217938911367) (lf 1396146124410372118) (lf 68727060930637) (lf 10604027934)) (node (lf 7969822186296669536392) (lf 12953551024) (lf 3293443) (lf 15369453626)) (node (lf 1335331) (lf 1654926) (lf 3342661) (lf 1335331))) (node (node (lf 10134610055) (lf 96768768655502) (lf 1135030266232520916) (lf 9664659472)) (node (lf 3422773267) (lf 106115288703129) (lf 7584194609) (lf 1597603)) (node (lf 85231410240267290920763402) (lf 1679561) (lf 3522845) (lf 704579)) (node (lf 1876137) (lf 1744981) (lf 3490139) (lf 1876137))) (node (node (lf 5033287691) (lf 132504104607917) (lf 893029) (lf 10201481240)) (node (lf 10182981059645553156114) (lf 102816283967642) (lf 66528306159701) (lf 102266258800686)) (node (lf 85837127663781805736280084) (lf 729161) (lf 3244331) (lf 827478)) (node (lf 3825606697) (lf 1540279456911474758) (lf 3309929) (lf 3825606697))) (node (node (lf 17043571204107) (lf 4094107701) (lf 1908841) (lf 1875996)) (node (lf 87421443301511) (lf 139101174472891) (lf 68726792364093) (lf 1597494)) (node (lf 18144022437905) (lf 14698504331) (lf 3391803) (lf 15033319520)) (node (lf 102816082665643) (lf 123159866671304) (lf 3178869) (lf 102816082665643)))) (node (node (node (lf 1335443) (lf 26941189349415) (lf 68725718605853) (lf 10939924496)) (node (lf 6420178585566483398790) (lf 35737953558569) (lf 16175177933) (lf 10604183582)) (node (lf 32437673631771) (lf 614467) (lf 3482023) (lf 138550948364346)) (node (lf 811043) (lf 6510190609) (lf 3342663) (lf 811043))) (node (node (lf 13355901063) (lf 35737416622121) (lf 1843297) (lf 10939990040)) (node (lf 12013707411) (lf 1531963) (lf 16175169768) (lf 14631067738)) (node (lf 102815008776331) (lf 1876173) (lf 3490079) (lf 15033172035)) (node (lf 1026919682631073954) (lf 7852466261) (lf 3408225) (lf 1026919682631073954))) (node (node (lf 9597722763) (lf 132503030800529) (lf 1941733) (lf 286748)) (node (lf 17044108140563) (lf 68723839311931) (lf 112434676543674628493180980) (lf 11677646894)) (node (lf 1288047087694594062) (lf 7047028745) (lf 3440943) (lf 983126)) (node (lf 12416524455) (lf 1777753) (lf 3342701) (lf 12416524455))) (node (node (lf 9961448974183116652550) (lf 12416622771) (lf 16175145161) (lf 16912449564)) (node (lf 86871553228934) (lf 139101174472877) (lf 1711436585126035516) (lf 827446)) (node (lf 53328528793617) (lf 6241755211) (lf 3522875) (lf 16108003440)) (node (lf 12550791339) (lf 1558296054712647706) (lf 3408249) (lf 12550791339)))) (node (node (node (lf 4764803079) (lf 3154468903) (lf 123709890978005) (lf 105562780467216)) (node (lf 96766755192968) (lf 66524279136281) (lf 139104396091597) (lf 442403)) (node (lf 32437539397643) (lf 1663171) (lf 3244303) (lf 119859653066816)) (node (lf 1859747) (lf 1728595) (lf 3359063) (lf 1859747))) (node (node (lf 92919001325703) (lf 97318524526737) (lf 15101296856) (lf 105563317338136)) (node (lf 14161207443) (lf 1414163272303001642) (lf 132506990739632) (lf 16107462768)) (node (lf 120409073868939) (lf 1468213065706651654) (lf 3227941) (lf 16107724912)) (node (lf 10846892702916925472774) (lf 14564368595) (lf 3539297) (lf 10846892702916925472774))) (node (node (lf 13624270987) (lf 8855301943827363070096) (lf 15638225063) (lf 12482723868)) (node (lf 30238650327059) (lf 68723570860061) (lf 134705476960436) (lf 15369355310)) (node (lf 10671571094) (lf 14564270217) (lf 3359031) (lf 15369715802)) (node (lf 15637815465) (lf 53332287348761) (lf 3285391) (lf 15637815465))) (node (node (lf 96216999387271) (lf 16443187381) (lf 15906660523) (lf 10603642910)) (node (lf 84628054252200188107210772) (lf 35738222010417) (lf 139104597410012) (lf 983094)) (node (lf 53328528777241) (lf 630797) (lf 3440961) (lf 1876088)) (node (lf 7315234859) (lf 121510733373595) (lf 3187075) (lf 7315234859))))) (node (node (node (node (lf 1138823) (lf 15906218155) (lf 1810525) (lf 3441021)) (node (lf 96217938911371) (lf 1396146674501828646) (lf 15839346858) (lf 10603905054)) (node (lf 119309428007049) (lf 106115490054320) (lf 3187075) (lf 12482953274)) (node (lf 53328528744465) (lf 1062970472097464460) (lf 3195205) (lf 983154))) (node (node (lf 4764917767) (lf 97318524477583) (lf 139103322218709) (lf 15369109520)) (node (lf 1812127763) (lf 66524279021593) (lf 1974385) (lf 12886237248)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 3244315) (lf 12885835840)) (node (lf 1417379) (lf 102158438020455122562727954) (lf 3359067) (lf 1417379))) (node (node (lf 900812294652502150) (lf 132504104607919) (lf 1594329250314862626) (lf 123155503644696)) (node (lf 1220629) (lf 103366643826858) (lf 1666395090623021106) (lf 16912449571)) (node (lf 981886983751221386) (lf 598087) (lf 3211559) (lf 16912449603)) (node (lf 1384489) (lf 16443482325) (lf 3342691) (lf 1384489))) (node (node (lf 112711552868493) (lf 102266662445218) (lf 15235342503) (lf 14630469660)) (node (lf 47832447049751) (lf 68723570745373) (lf 1693419987324829752) (lf 12482723894)) (node (lf 18144022470673) (lf 1679563) (lf 3211577) (lf 15033213024)) (node (lf 32438747504683) (lf 66526963769369) (lf 3424627) (lf 32438747504683)))) (node (node (node (lf 1204363) (lf 12684992653) (lf 53332555816989) (lf 9663905808)) (node (lf 10671480967) (lf 1515577) (lf 68726792233005) (lf 15369224222)) (node (lf 972878684850667656) (lf 12953518256) (lf 3326211) (lf 131953878499386)) (node (lf 319523) (lf 1622158) (lf 3162439) (lf 319523))) (node (node (lf 11208351879) (lf 96218677297294) (lf 1135030266232520908) (lf 138548129792016)) (node (lf 5570453523) (lf 106115288604825) (lf 925801) (lf 704547)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 3359007) (lf 1597526)) (node (lf 1482925) (lf 6241820755) (lf 3539291) (lf 1482925))) (node (node (lf 2885902347) (lf 132503030833297) (lf 958565) (lf 10201530392)) (node (lf 99516071190675) (lf 1548349) (lf 68727597867093) (lf 105564793733166)) (node (lf 85837127663781805736280076) (lf 860233) (lf 3309867) (lf 1876054)) (node (lf 7046832169) (lf 1540279456911474710) (lf 3342697) (lf 7046832169))) (node (node (lf 25840603766799) (lf 7852204085) (lf 66528037642313) (lf 16107044892)) (node (lf 86871620378770) (lf 139100906021045) (lf 1711436585663037532) (lf 704566)) (node (lf 35736342749209) (lf 1663115) (lf 3440955) (lf 15033368672)) (node (lf 11745468587) (lf 119311240331416) (lf 3309941) (lf 11745468587)))) (node (node (node (lf 1597587) (lf 3288719403) (lf 68725987057749) (lf 95667175669776)) (node (lf 792713258540826760) (lf 35737953558553) (lf 16175177901) (lf 138549069316126)) (node (lf 50029859676187) (lf 680003) (lf 3514795) (lf 12885450816)) (node (lf 1368227) (lf 7584096329) (lf 3162443) (lf 1368227))) (node (node (lf 13356032135) (lf 35737416622097) (lf 6510321753) (lf 95667712540696)) (node (lf 14161191059) (lf 33539064487979) (lf 132506990739632) (lf 15033172003)) (node (lf 120407194820747) (lf 1876181) (lf 3522847) (lf 15033983072)) (node (lf 1368103) (lf 7852499029) (lf 3440993) (lf 1368103))) (node (node (lf 10403029131) (lf 132504104607889) (lf 2007269) (lf 1335324)) (node (lf 30238650343447) (lf 68723570860085) (lf 139104664330421) (lf 119858445107246)) (node (lf 1288047087694561294) (lf 14564270279) (lf 3457327) (lf 16912449622)) (node (lf 11342766217) (lf 53332287348821) (lf 3162479) (lf 11342766217))) (node (node (lf 87420906365067) (lf 12685058227) (lf 16175145129) (lf 10603487262)) (node (lf 1253401) (lf 1135011022429913260) (lf 139104664527069) (lf 1876022)) (node (lf 53330676293663) (lf 5167996941) (lf 3350935) (lf 933989)) (node (lf 11745452171) (lf 1558296054712582170) (lf 3424633) (lf 11745452171)))) (node (node (node (lf 1543626759) (lf 3154468879) (lf 123709890977997) (lf 13087408144)) (node (lf 96766755176584) (lf 66524816023605) (lf 139104396091565) (lf 1335350)) (node (lf 50031738724379) (lf 1728707) (lf 3277077) (lf 123158187999296)) (node (lf 368681) (lf 63227757764691) (lf 3408215) (lf 368681))) (node (node (lf 92919001391241) (lf 132503030849709) (lf 1843420) (lf 10201096216)) (node (lf 12013756563) (lf 1414163272303001626) (lf 64329148424243) (lf 933923)) (node (lf 837756402512576650) (lf 1646791) (lf 3260709) (lf 933955)) (node (lf 10846928731713944436742) (lf 14832804051) (lf 3162467) (lf 10846928731713944436742))) (node (node (lf 11476885643) (lf 1466419) (lf 1908935) (lf 12885426204)) (node (lf 47830836371475) (lf 68723839311925) (lf 66528305946681) (lf 131953073193006)) (node (lf 10671571086) (lf 15638012041) (lf 3408183) (lf 131956025983066)) (node (lf 12416524425) (lf 66526426882121) (lf 3309935) (lf 12416524425))) (node (node (lf 9731956871) (lf 12685058197) (lf 15906463915) (lf 102265185058846)) (node (lf 84628054252200188107210760) (lf 1441187618913452080) (lf 139104597409980) (lf 16912449590)) (node (lf 35736342732817) (lf 7315628109) (lf 3506497) (lf 16913309820)) (node (lf 7315267629) (lf 120410684874907) (lf 3219847) (lf 7315267629))))) (node (node (node (node (lf 1204359) (lf 12685025453) (lf 53332555817045) (lf 3539325)) (node (lf 10671480971) (lf 1396146674501828630) (lf 15168258218) (lf 119857371365406)) (node (lf 828746454143238280) (lf 106115490054320) (lf 3195139) (lf 119859250413626)) (node (lf 53330676293657) (lf 1654982) (lf 3260741) (lf 16912449650))) (node (node (lf 4765048839) (lf 96768768688294) (lf 139103322218701) (lf 131951059927056)) (node (lf 3422740499) (lf 94298575369917379513745432) (lf 7584194665) (lf 1597475)) (node (lf 50031738740763) (lf 1679555) (lf 3391773) (lf 12885884992)) (node (lf 1482915) (lf 120410819158163) (lf 3391835) (lf 1482915))) (node (node (lf 1006739467) (lf 132503030849681) (lf 827491) (lf 15369175064)) (node (lf 15944596496403) (lf 103366643826842) (lf 2007157) (lf 16912769148)) (node (lf 33537319477275) (lf 5973286983) (lf 3309863) (lf 14630469718)) (node (lf 3825541159) (lf 14832803989) (lf 3178857) (lf 3825541159))) (node (node (lf 112161729912970) (lf 98968060313746) (lf 1630375) (lf 15033171996)) (node (lf 47832446984199) (lf 106115557187765) (lf 2072701) (lf 12885426230)) (node (lf 35736342749213) (lf 14698520779) (lf 3277113) (lf 15369764960)) (node (lf 32438747488267) (lf 123709622493337) (lf 3506547) (lf 32438747488267)))) (node (node (node (lf 1335435) (lf 15906349229) (lf 68725718605909) (lf 86871082516496)) (node (lf 11745222791) (lf 35737953558581) (lf 13429734148748914294828) (lf 131951999451166)) (node (lf 972878684850651272) (lf 1597507) (lf 3350935) (lf 12483182650)) (node (lf 352291) (lf 13557612686) (lf 3211591) (lf 352291))) (node (node (lf 13355835527) (lf 1450033) (lf 1135028616763703500) (lf 10200776728)) (node (lf 10134659219) (lf 105565532881048) (lf 925745) (lf 1335382)) (node (lf 102815008776339) (lf 1876169) (lf 3408159) (lf 14630469699)) (node (lf 1876141) (lf 7852433491) (lf 3318163) (lf 1876141))) (node (node (lf 5033385995) (lf 106114751733905) (lf 1876195) (lf 138548666662936)) (node (lf 116560313360530) (lf 35738222026805) (lf 68727597867061) (lf 11677491246)) (node (lf 1302559) (lf 598025) (lf 3326251) (lf 16107044950)) (node (lf 7046897705) (lf 1540279456911376406) (lf 3244397) (lf 7046897705))) (node (node (lf 25840603750411) (lf 4094074901) (lf 66528037642281) (lf 933916)) (node (lf 83573018345606) (lf 139100906021037) (lf 1711436585663037500) (lf 14630469686)) (node (lf 53328528793625) (lf 14698504331) (lf 3473723) (lf 138553498501216)) (node (lf 12550774955) (lf 1794139) (lf 3252619) (lf 12550774955)))) (node (node (node (lf 873787397950750854) (lf 3288719399) (lf 68725987057741) (lf 9664118800)) (node (lf 79724123619464) (lf 66524816023607) (lf 16980484301) (lf 11677319203)) (node (lf 32437539397651) (lf 811075) (lf 3547567) (lf 13087801408)) (node (lf 1400995) (lf 6510157841) (lf 3342667) (lf 1400995))) (node (node (lf 22541666230281) (lf 62126769446929) (lf 1585320401323098144) (lf 10200989720)) (node (lf 10403111059) (lf 33539064487963) (lf 16175169712) (lf 15033720928)) (node (lf 120409073901723) (lf 1026937276964864194) (lf 3178789) (lf 1876163)) (node (lf 30239724216359) (lf 6241820693) (lf 3490145) (lf 30239724216359))) (node (node (lf 10403045515) (lf 7084346957107568115856) (lf 1908963) (lf 11677319196)) (node (lf 47830836387863) (lf 33539064438813) (lf 138554908639444) (lf 123156980039726)) (node (lf 1288046537603203086) (lf 15638012103) (lf 3277107) (lf 123159932829786)) (node (lf 12416589993) (lf 53332287348809) (lf 3211631) (lf 12416589993))) (node (node (lf 9731956875) (lf 16443154611) (lf 1080992018976014504) (lf 10940039198)) (node (lf 48932092846103) (lf 1135012671898681516) (lf 139104664527037) (lf 16107044918)) (node (lf 18143888220177) (lf 761933) (lf 3375425) (lf 1876082)) (node (lf 6862972516324592599178) (lf 1558295504352788506) (lf 3449251) (lf 6862972516324592599178)))) (node (node (node (lf 2617368583) (lf 3154436111) (lf 139103322218715) (lf 9664380944)) (node (lf 1204243) (lf 35737953443865) (lf 9298240007367613317292) (lf 12482723875)) (node (lf 32437673615379) (lf 1859779) (lf 3326229) (lf 12885729344)) (node (lf 434217) (lf 63228026216531) (lf 3424599) (lf 434217))) (node (node (lf 110512261177481) (lf 106114751783081) (lf 1843416) (lf 13087473688)) (node (lf 14161240211) (lf 1414163272302936090) (lf 1666395641519816786) (lf 1335410)) (node (lf 981871590588432522) (lf 13490512007) (lf 3309861) (lf 1597554)) (node (lf 11745435815) (lf 14832836821) (lf 3195235) (lf 11745435815))) (node (node (lf 13624369291) (lf 63225878470707) (lf 1908903) (lf 548892)) (node (lf 47832446984211) (lf 68723839311917) (lf 1693419988130267224) (lf 11677876270)) (node (lf 10671538318) (lf 1663051) (lf 3424567) (lf 14630666330)) (node (lf 15637881001) (lf 66526426882073) (lf 3342703) (lf 15637881001))) (node (node (lf 96217938927759) (lf 16443220149) (lf 15839543498) (lf 105563719991326)) (node (lf 84628054252200188107194376) (lf 1441187618913452064) (lf 139104597278908) (lf 105565599039546)) (node (lf 53328528777233) (lf 14832738507) (lf 3522881) (lf 16107061360)) (node (lf 7315365933) (lf 120960977617098) (lf 3375485) (lf 7315365933))))) (node (node (node (node (lf 1335431) (lf 11879686285) (lf 53332555817037) (lf 3383707)) (node (lf 11745222795) (lf 1396146674501730326) (lf 1941613) (lf 123155906297886)) (node (lf 972878684850667668) (lf 12953551032) (lf 3227907) (lf 123157785346106)) (node (lf 53330676293649) (lf 13557612686) (lf 3293509) (lf 16912449656))) (node (node (lf 9597689991) (lf 96768768688270) (lf 1008927827197329612) (lf 9664610320)) (node (lf 5570224147) (lf 94300641436780481642561560) (lf 925805) (lf 1335363)) (node (lf 50031738707979) (lf 1745091) (lf 3490077) (lf 138551351017536)) (node (lf 1482921) (lf 116562394103954) (lf 3440987) (lf 1482921))) (node (node (lf 1812062219) (lf 106114751766673) (lf 860261) (lf 131951596797976)) (node (lf 46731190542357) (lf 103366643761306) (lf 68727597867123) (lf 11677384750)) (node (lf 51129505521691) (lf 7047028807) (lf 3326247) (lf 15033172054)) (node (lf 7046766631) (lf 48934106587159) (lf 3211625) (lf 7046766631))) (node (node (lf 1171471) (lf 1482805) (lf 127558517047462) (lf 827420)) (node (lf 87421443301523) (lf 106115557187757) (lf 68727329235005) (lf 548918)) (node (lf 53328528793629) (lf 1794251) (lf 3359035) (lf 131956428636256)) (node (lf 10994466657705893576714) (lf 123709622395033) (lf 3539315) (lf 10994466657705893576714)))) (node (node (node (lf 1597579) (lf 1433647) (lf 68725718605901) (lf 9663963152)) (node (lf 11745353871) (lf 66524279136309) (lf 16980517101) (lf 10604134430)) (node (lf 1269787) (lf 581699) (lf 3449251) (lf 12483231802)) (node (lf 417827) (lf 7584096333) (lf 3260743) (lf 417827))) (node (node (lf 11208417415) (lf 35737416622125) (lf 1135030266232471756) (lf 86871619387416)) (node (lf 10403094675) (lf 101716906541208) (lf 132507057856689) (lf 14630469667)) (node (lf 120407194820755) (lf 1745101) (lf 3440927) (lf 14631329882)) (node (lf 1876149) (lf 6241853525) (lf 3375457) (lf 1876149))) (node (node (lf 5033517067) (lf 132504104607913) (lf 1908965) (lf 10603446300)) (node (lf 1237015) (lf 35738222026781) (lf 112434528969722038816768052) (lf 13087653934)) (node (lf 1288047087694594070) (lf 7047159881) (lf 3359023) (lf 933974)) (node (lf 11879653543) (lf 1540278906820018198) (lf 3309933) (lf 11879653543))) (node (node (lf 25840603750407) (lf 7852236853) (lf 13282160193960214593576) (lf 983068)) (node (lf 86871620378758) (lf 139101174472885) (lf 1711436585662906428) (lf 15033172022)) (node (lf 35736342749201) (lf 630859) (lf 3506491) (lf 16107044965)) (node (lf 102816082649227) (lf 1558296054712647754) (lf 3375481) (lf 102816082649227)))) (node (node (node (lf 1006706695) (lf 3288719375) (lf 68725987057693) (lf 102264245534736)) (node (lf 96766755192972) (lf 66524279136297) (lf 16980484269) (lf 11678277678)) (node (lf 50029725442067) (lf 1630403) (lf 3383707) (lf 12885606464)) (node (lf 1466531) (lf 7584096273) (lf 3162451) (lf 1466531))) (node (node (lf 40133852274697) (lf 106114751783085) (lf 15101296856) (lf 102264782405656)) (node (lf 12013723795) (lf 33539064422427) (lf 16175136944) (lf 16107044899)) (node (lf 120409073868947) (lf 1630279) (lf 3195173) (lf 16107044931)) (node (lf 30239724199943) (lf 7852433429) (lf 3514795) (lf 30239724199943))) (node (node (lf 11476787339) (lf 8855234388183685070992) (lf 15638225095) (lf 442396)) (node (lf 47832447000599) (lf 68723570860077) (lf 138554908639412) (lf 11677769774)) (node (lf 87421510402190) (lf 15638143177) (lf 3309875) (lf 14630559834)) (node (lf 11879653513) (lf 66526963769431) (lf 3244399) (lf 11879653513))) (node (node (lf 87420906365063) (lf 12685090997) (lf 15906660555) (lf 95668115193886)) (node (lf 48932092911641) (lf 1581121) (lf 139104127525053) (lf 933942)) (node (lf 35736342732825) (lf 893005) (lf 3408193) (lf 983141)) (node (lf 4094009387) (lf 121510733439179) (lf 3539321) (lf 4094009387)))) (node (node (node (lf 4764852231) (lf 11142049619144025096206) (lf 139103053766869) (lf 119856431841296)) (node (lf 1543675923) (lf 66524816023593) (lf 925743) (lf 12483584058)) (node (lf 50029859659795) (lf 630857) (lf 3424537) (lf 15369502784)) (node (lf 10773348927599370633250) (lf 102157552558725185994768402) (lf 3490135) (lf 10773348927599370633250))) (node (node (lf 110512261243017) (lf 132503030849705) (lf 15101296856) (lf 10201251864)) (node (lf 14161436819) (lf 1414162721943142426) (lf 1666395641519816754) (lf 983075)) (node (lf 981886983952621714) (lf 1630343) (lf 3326245) (lf 983107)) (node (lf 11745419399) (lf 16443449557) (lf 3228003) (lf 11745419399))) (node (node (lf 15944059559947) (lf 92487031319405306755432466) (lf 1859783) (lf 1597468)) (node (lf 30238650327047) (lf 68723839311901) (lf 1693419988130267192) (lf 11677925422)) (node (lf 87421510402190) (lf 1486229663507824650) (lf 3506487) (lf 14630715482)) (node (lf 15637749897) (lf 66526963769429) (lf 3359091) (lf 15637749897))) (node (node (lf 10671497359) (lf 31339772796967) (lf 15839543466) (lf 10603749406)) (node (lf 101715094462601) (lf 1441187618913386528) (lf 139104060407996) (lf 12482797626)) (node (lf 53330676293661) (lf 15906480331) (lf 3547567) (lf 16107110512)) (node (lf 11879686315) (lf 120960977551514) (lf 3391869) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15d4295c6070a55 0x15423c5c14f0f13 0x15c1c445518bea 0x1e3e092814e8f1b) (w 0xe223c8c0570121 0x14542be47938102 0xc04289857a8afb 0x17d42f947958a62)) (q (w 0x137c3ccc5790f2f 0x1c1a3cec3010f37 0x181c2a7479f824a 0x1e862fa85b28a9f) (w 0x14ac2d747a38be6 0x1e9e30385ee8f4b 0x18322b3c6070acd 0x15623d4c68d072e))) (q (q (w 0xd9c1fe47a78f4e 0xc6418e847c8f57 0x1ebe19b83848f5b 0xe223d8c0550711) (w 0x145429947b386c6 0x1ed60f8822a8a67 0x1ede3ad840b0cd5 0xe2a3dcc0e30f1d)) (q (w 0x2d40ad47bb866e 0x4b416247bd82ba 0x19dc0f8867a8f7f 0x1f0e03f838a8f83) (w 0x5423e2c0e902b9 0x5bc31047c7824a 0xa5414147c982e6 0x1f3616882fa8f97)))) (q (q (q (w 0x1f3e0b680d302a5 0xae43e8c5670ae9 0x1f5629781528fa7 0x1c6438d841d0e4d) (w 0x1f6624784b08faf 0x10ea3edc3670cc5 0x1e240a947dd883a 0xaa40d847df85fe)) (q (w 0x1f8e1f3843c8fc3 0x1f962ff86010b61 0x523f3c08f02b5 0x1b1a3f4c72b0d5a) (w 0x145c2fe47eb811e 0x16d62db85b48a2f 0x143c2ae47ed8af6 0x15da3f8c2870fdf))) (q (q (w 0xbfc3f9c5ff0c02 0x168e30385a28feb 0x144c2b747f78b5e 0x15a630085688ff3) (w 0x1fe42d447fb8a5a 0x1cbc35880148ff3 0x1ff62d185fc8d63 0x1a8e38a86a30029)) (q (w 0x1ad635a87330029 0x1a7e380869f0029 0x1ffe19a84250875 0x200621e83e707ca) (w 0x200e21284230669 0xbc427f82090611 0x1f8615587e0900b 0x201e39787591001))))) (q (q (q (q (w 0x154a404c08f0da5 0x2c09f45118a22 0x4c09d413f8282 0xc6c1fe4141801e) (w 0x181c2ac45538632 0x202e3cc84e08ab3 0xa1c406c5590ae9 0x2046289855e901f)) (q (w 0x13e2409c531050e 0x167240ac45108a6 0x206629788178bea 0x181c2cc481b879a) (w 0x14ba40ec5ef0b33 0x2044144481f8fde 0x2d407848218a62 0x1ba434d801481e3))) (q (q (w 0xbc411b83088d37 0x1bac14a87509047 0x108419a48258e2e 0x1bac1eb86f8904f) (w 0x18042ff48298dde 0x144e28985308bff 0x1bbc38d82950ed5 0x158c2fd85368a63)) (q (w 0x8f40d8482b833e 0x1d2c35686d105ca 0x56a416c2050e06 0x20c6098882f810a) (w 0xba43bd86c50fc1 0x23c113483385ce 0x1d2c35681b0906b 0x20de2c083228d5b)))) (q (q (q (w 0x20e60ca81970585 0x20ee228845309f5 0x6c241cc8390fc2 0x20e4362c77b0d8a) (w 0x1e023bdc2a90556 0x127c237483d893e 0x67c286853e907f 0x14fe041815a8a1b)) (q (w 0x4b4420c0e702b1 0x21163f682fe9087 0x892423c13502bd 0x20c0af484983e2) (w 0x7c4241484b8262 0x213e047815e909b 0x156a428c2430609 0x215615d88538ad2))) (q (q (w 0x4bc00a48578512 0x216e30085a490b3 0x217e1f8885d8b36 0x10ea430c39d07e1) (w 0x17d43ea48639006 0x15442ae47d58aba 0x15761e280cc8aa3 0xe1418c837d0669)) (q (w 0xb3c33848658876 0xb3c386486785a2 0x80c11248698cda 0x54a435c23b096a) (w 0x1b3c00a47958f2a 0x2bc2ae486d8d2e 0x199408987548abb 0x21c61ab84b690df)))))) (q (q (q (q (q (w 0x1b7a439c05d0905 0x1d5243ac6d107ae 0x21de332876d0822 0x21e6100820d0905) (w 0xab415781d50611 0xcfc1c542ad84f2 0x21f623484b690f7 0x178a43fc2330601)) (q (w 0x22062b585e38bea 0x15d4303c6070bbd 0xc5c18c83849107 0x221e3f982fc910b) (w 0x18042ad488989de 0xb0a446c5e11117 0x145c2ef488f84b6 0x177e13b82f28a2f))) (q (q (w 0x180a448c3970e99 0x143e2f984ef0a1e 0xb122f9c0310715 0x17c2449c27104ee) (w 0x154414148958bfe 0x225e2fc85008aa3 0x22660cf80010a6a 0x1a4244dc3e309c1)) (q (w 0x18042f0489d898e 0x227e30385ee8bc3 0x1d3c3a984c70ea1 0xf061e080cc9143) (w 0x1a4a451c3590081 0x1404000489d913a 0xda41c445018a06 0xce019838a8a07)))) (q (q (q (w 0x1ad2452c4c70981 0xcc11548a7825e 0x10be1dd842e8067 0x22a614982950c95) (w 0x15c2455c7d10579 0x131c27745158a2a 0x226e14c889a8ae3 0x17f2456c08f0711)) (q (w 0x22c0ae48af8ace 0x16c02e84849163 0x22d61b3838c9167 0xc0245bc3670711) (w 0x123c23f48b9852a 0x22f60f882269177 0x22fe26282cb09f9 0x19f2460c48f09f1))) (q (q (w 0x224430e48c3852a 0x231612e84c29123 0x231e02d805702b5 0x209a464c3970c39) (w 0x20341424827883e 0x214c15c48cb85fa 0x804102822690a7 0x233e0e78226919b)) (q (w 0x12c2468c25d0575 0xe5c3be48d388e2 0x235e1e184fe91ab 0x236618c831b0801) (w 0x16042cbc5f90b2d 0x237626284e091b7 0x21663af874110b1 0x237e045808f10d9))))) (q (q (q (q (w 0x56402a8809025e 0x22c3e2480982ba 0x238623484668f8b 0x1c92471c2e909f9) (w 0x106c19a48e58532 0x23a616c865a91cf 0x962475c3bd0669 0xd4c19a48ed8356)) (q (w 0x222e44585a491df 0x1382473c41911cd 0x23ce26388f187ba 0xe3247ac1f30455) (w 0x18c400a48f7811e 0x9dc18446318c7a 0x6ac12b88f98616 0x225c2c048fb834e))) (q (q (w 0x5244bc3230002 0x75415741a18342 0x56a47ec309060e 0xfac21e48ff80e6) (w 0x572480c329065e 0xb2c27f4903816a 0x241e1df84f8920b 0x24263a2811b0cc1)) (q (w 0xf60d4803d0669 0x10aa422c8450869 0xe12214c429065e 0x107427e442b86ce) (w 0x1b1c03586149217 0x243e3d28434921b 0x14b2488c0d5029d 0xa8c07d49138c02)))) (q (q (q (w 0x222c14242a3806a 0x222e1ce825d07e2 0xbf23eac7d50509 0x202c17e491585be) (w 0x245e09a82c49017 0x169248cc24f0965 0xfcc3c785a59226 0x164c1af4913824a)) (q (w 0x164e19185810bf2 0xf961f383e50669 0xb0a48dc22d10f9 0x53a13ac27504fa) (w 0x58c316491d8222 0x9c021491f8c12 0xfca013c09b012e 0x233c11540438812))) (q (q (w 0x248602e87b0919f 0x1fde1f887f70869 0x16a425e85b70bc9 0x142c2b985949247) (w 0x167a492c00106be 0x207c14248119022 0x10d2493c14f103f 0x54a2cec59d0f42)) (q (w 0x53a3d0c3cb1032 0x24a6071881b9036 0x1952495c1790ca9 0x1624191492d8816) (w 0x1fce3f984f08b13 0x167a497c0750711 0x1f84185459f8b6e 0x16e42be89148fc3))))))) (q (q (q (q (q (q (w 0x15862bf85609263 0xe12499c3bd0875 0xaea016c389005a 0x774185493585b2) (w 0x57249bc24f096e 0x10f249cc38b0062 0xf4421b493b87a2 0x24fe2b08288927b)) (q (w 0x2506309807f0ced 0x16024a1c0e3029d 0x160619185bb0bf2 0x184c31982530fc1) (w 0x5cc0b8816d0d96 0xf2a34bc6d90d2e 0xff23f0c5b3102e 0xc8a4a2c3650836))) (q (q (w 0x61c4a045878b0e 0x5fc32a494182e6 0x236e46d8322928f 0xa122d4c5b70b51) (w 0x24c421a494981c6 0x252e16583049263 0x10f24a6c10f07e1 0x254621d894f877a)) (q (w 0xcd220cc4190f55 0x11a426e495386c6 0x24460b0891092ab 0x13520e0c1930381) (w 0x114c26c44d588a6 0x9960cb826489b3 0xe9a0fac19503e9 0x114c26b431b8636)))) (q (q (q (w 0x98e0cb8262874f 0x127223ac44f08e9 0x21446f449d88a2 0x79e0c681e689af) (w 0x1342237c44708dd 0xc441af44d18896 0x133e22584ce86bf 0x123212fc18f04bd)) (q (w 0xc4c1d1448d8892 0xe7e189839e8747 0x6ea1d0c3130741 0x62c0dc41bb8316) (w 0xce618783388373 0x20fa221c1910885 0x20c47a483f888e 0x1dee419877a91bf))) (q (q (w 0x140a419c6c110b1 0xc444924503810a 0x2496194886490b3 0x2284c5090001) (w 0x1414000450b8a16 0x628380008a0b 0x67a283c535033d 0x14e40cf45358a6e)) (q (w 0x14e629d819e8a6f 0xc8a0cfc53d033d 0x1614191453b8b06 0x14f62eb84a08647) (w 0x12822c1c5d50941 0x177425045858bb6 0x12862e984a08bab 0x147a292c6010a49))))) (q (q (q (q (w 0x16dc293451f8bea 0x14862bf85208a4f 0x16ea294c57f0a51 0x17e42c5457f8bf2) (w 0x15062fc85408b17 0x16f2250c5f90941 0x17ec28245b78bf6 0x14d62fd85348a0b)) (q (w 0x16fa29dc5fb0a75 0x17b400045bb8bda 0x14de2f685368003 0x14e22c7c5d90b1d) (w 0x176419145398bb2 0x14262d685088647 0x14722c3c5ad0b0d 0x15cc2a3451d8ae6))) (q (q (w 0x15362b9854c8a8f 0x52285c5730a15 0x69400a41938326 0x6660cc8014834b) (w 0x520c4c1890029 0x65c00a4195832a 0x68e0d18014832f 0x522b9c6a70029)) (q (w 0x1af400a45ad8cea 0x16fe35c80148b7b 0x522e9c6530029 0x184400a45d78d82) (w 0x1e00381b0802b 0x6c2006c00d0361 0x1aa40d840118022 0x111418a84428363)))) (q (q (q (w 0x66618e81988887 0x15ca0c4c6a50311 0x1cd40d84573861a 0x16b634085ac8363) (w 0x16fa2dec73d0b79 0x197c2e945bf8e72 0x175e3a085d68ba7 0x20e200ac61b0029)) (q (w 0xcc449245d985d2 0x177608d89348bb7 0x17b60068007032d 0x4f22fac2cf05f9) (w 0x5422fcc2c500b6 0x14242ab45fb8b4a 0x138440e83ca8aaf 0x184608989428c03))) (q (q (w 0x143230dc1510ced 0xd741c442dd85ba 0x13c43fe83f28ca7 0x1a9628585c28ceb) (w 0x1a9e180879909c5 0x12d4258822d08d2 0x44003886c8d53 0xaa412486b9801a)) (q (w 0x1b6418383090556 0x1b0600281428d7b 0x252a39ac2e909fd 0xb2c18448398516) (w 0x24d624384ea924b 0x1b3c36c894f0669 0x180606b86009297 0xfc24a7c28b060d)))))) (q (q (q (q (q (w 0x12ec1f849578b4a 0x256e27785dd12b3 0x12d24aec78905f9 0x1dec183495f8926) (w 0x258612e89268ef7 0x104416f87f509dd 0x258e0bd87f5898e 0x12144b2c2030939)) (q (w 0x35c1e5496788fa 0x25ae015819292d3 0x18024a5c94b0875 0x143c27046018532) (w 0xf2c06b86c68a1f 0x25be2c385c892db 0xf7406a81690f41 0x12342c385ce92e3))) (q (q (w 0x14d42e3846e8b9f 0x1a9635284428b8f 0x21b24b9c07702b9 0xfee1fd8921005a) (w 0x25d614284bb09c1 0x1eaa4bbc0410211 0x4bc43643b98772 0xb9c18449798266)) (q (w 0xd9c4b3497b8492 0x25f624984b292cf 0x256e208811b12b5 0x25fe089841107e1) (w 0x13624c0c27d09fd 0x248c1f7427d84fa 0x13e413e84fe9247 0x13e636c86b884fb)))) (q (q (q (w 0x11ba1d0c8db0741 0xaac27c46b9839a 0x241a4c1c2ef0616 0x261613e8907877a) (w 0x12324c3c18505f9 0x1a5c33b45cd8b9a 0x262612983088d2f 0x12c24c5c443097d)) (q (w 0x94c25b435586aa 0x138c13584d0931b 0x29c1d1498f89ba 0x1af2053c3c9079a) (w 0x1b2c30982531306 0x24ac319817f02fa 0x137435c84e09307 0xbbc12684f88d73))) (q (q (w 0x12f4055839e9323 0x94c185439f897e 0xbf43f684349327 0xe7e46d839e8fdb) (w 0xdb609c836d07fd 0x10d246dc5450371 0x9cc13247e18fc2 0x265e16482c7132b)) (q (w 0xc6a4ccc3570fb1 0x25144cdc3ff017a 0x2516197841b06ca 0x12724cec9350961) (w 0x267e242847d03da 0x268617381ed058d 0x3324d1c9990879 0x2b6085810d015a))))) (q (q (q (q (w 0x11f4242838112c9 0x14dc2a481e6819b 0x152624884b0821b 0xff24b2c49108f9) (w 0xb4417e499b9336 0x269e16882fe934b 0x26a624b82ed09fd 0xb0c16380bb04c9)) (q (w 0x26b623487d89357 0x252a4d7c1ff04a9 0x53a4d8c32b065e 0x17f44ce49b381a6) (w 0x126c27d499d8812 0x26de1b18384936b 0x256a4dcc35d0f5d 0x1fc0ad495b85b2))) (q (q (w 0xf244dc83ee9377 0x266a4dec5990b46 0x3364b380cd065e 0x21642c8831f0671) (w 0x8c02680a30a16 0xf2c1e483ef07e2 0x43c4bc861a8b23 0x19c1e483990802)) (q (w 0xe141c4802d066e 0x25e610181f48c37 0x21b603d807510d9 0x25a24dfc49709f5) (w 0xd9c066496987b2 0x251e4a386ca819b 0x270632a817d0c25 0xf2c1e480230671)))) (q (q (q (w 0x16461ce85909387 0x12124cec9551339 0x27161b5878d8f1a 0x123c4cc890707d1) (w 0x26762f7899c938f 0xe121dcc3bd0771 0xee41f489c98676 0xd8c4b249cb86ce)) (q (w 0xffc05e83fa92cb 0x10d21fdc3670f56 0x14ec2c647a38f46 0x273e17784f8939b) (w 0xc2c18382471321 0x273e17889ce9323 0x1b824e8c32b084d 0x26fc27c4935926a))) (q (q (w 0x264415582a9139e 0x1dee174877a89f3 0x12ac275889509b9 0x186a253c4c7094e) (w 0xcec413489586ce 0x1b4c1b383fb070a 0x17bc2cc85a30b22 0x1b6436784ab09ba)) (q (w 0x129c37086950d9a 0x1b7c43a86db0da2 0xa124c8c6d50dba 0xa644b489cf8976) (w 0x16642dc856101ae 0x38c0a949698b5e 0x251c27c89c093a7 0x1b4c4b48633112a)))))))) (q (q (q (q (q (q (q (w 0x14cc2cc85a30b22 0x1a5436685b90b5e 0x21d436886dd0dbe 0x225626286c70daa) (w 0x17bc4b4c39d1379 0x18cc27c89469383 0x10d41cb86131256 0x1b844c884c5112a)) (q (w 0x1b7436f86db094e 0x12c227cc6d510ea 0x137423487d9126a 0x1752309c5ef0bfa) (w 0x13bc0fe82690a1a 0x128c34a86d709d6 0x13740e685b10bfe 0x17562d9879709c2))) (q (q (w 0x11a42ea87d90dc1 0x17562d9879709ba 0x33c43c88090d2d 0xcdc36583cd0d7a) (w 0xe241c286331282 0x1a5e36983671256 0x16642ea843512d2 0x16422eac6dd0c26)) (q (w 0x186a309c5a30b32 0x184c36983670d2e 0x16e42d785330b32 0x186e36e86950d9a) (w 0x12d410289830ca9 0x123c27d861b086a 0x175426284c70dc2 0x1b4436e86df09f2)))) (q (q (q (w 0x1f6227cc6d510ea 0xac0e045d588aa 0x161c2f584ce8c37 0x1a561be88ea899f) (w 0xec613783b1099d 0x13aa267c36b0711 0xcd21d8c4f10762 0x1a5e2478999120e)) (q (w 0x1af6194832f07d1 0x92425a820d0611 0x1b5e23989188d97 0x16ba36dc48f0969) (w 0xfc236fc4350c26 0x161c2f545fb8bf6 0x21e620183fa90eb 0x13e244ac33f0719))) (q (q (w 0x974465487990f2 0xdac0fa48cb85a2 0x1b4a48cc47d08fe 0x13e627c86d5125a) (w 0x24ae41b858b1385 0x9f2496c59f0bc9 0x13e213ec32f0932 0x73c0e0449990f2)) (q (w 0x21e61ce83ca89f3 0x202a49ac39d0791 0xe743d04941898e 0x10ec24c494781aa) (w 0xfbc42e83ce9307 0x135c42189009323 0x256c4bf86c90cee 0x16842cd851510b6))))) (q (q (q (q (w 0xe744de89350bfa 0xdf419b83890da2 0x10ec1e8842d0bb6 0x104424c89b1087a) (w 0x135e32a86e10da6 0x10aa2edc7f90579 0x1b864a586c986a6 0x126437089450931)) (q (w 0xcec21544d789ae 0x126426b843c8dc3 0x205c4b644d78dba 0x260c20183ef0b4e) (w 0x18cc1c2839d06ba 0x1ffc1f383530da2 0x135c36786d91362 0x1b4c36e83d10932))) (q (q (w 0xfea367c499087a 0x126426b86cf083a 0x12660b4894687f7 0x12c226bc0d30fa9) (w 0x222a367c3350702 0x9e418346d381ae 0x1ffe03f815c8db3 0x1bba445c11b07e1)) (q (w 0x102c32b4947872e 0x256e1cb86149297 0x1faa498c4171261 0xa8437c47eb893e) (w 0x260e0f882c892db 0x269a4d8c05b0329 0x48428547f38fe6 0xb6c17e4121823a)))) (q (q (q (w 0x9ac277429b8536 0x26f616d82fd0a17 0x275611782310a0d 0x275e16888ab134d) (w 0x67e1178231033d 0xb224ecc3630f25 0x1a6a4edc2c704e6 0x27763798011001a)) (q (w 0x27324efc7eb0715 0x16444e1840f081a 0x10361ce85a30b32 0x1bb2207c4c70979) (w 0xd4c20485918856 0xe2c040895a939b 0x266437a849f0d8e 0x256e1a989cd0df6))) (q (q (w 0xae015822309f1 0x24ac3ec838f0de9 0x248c26384c90df6 0x270c2c685b70886) (w 0xe741f785a7102e 0x1bac1ae89cb0dda 0x1b9c1c286f70df2 0xd5c1a083d10de2)) (q (w 0x13264ad843106a6 0xac27cc47708cd 0x16de1c284b70962 0x20437b84990c29) (w 0x127c3f586c70cf2 0xd9c37685b70dea 0x1bac1c58067070a 0x132437783e70c6a)))))) (q (q (q (q (q (w 0x12661e8835706a6 0x2772264c40b0fed 0x10344ce45b7800e 0x13741a586eb098e) (w 0x102427586030f2e 0xf4437886990dce 0x10ec377440d898e 0x1bec1de840d0fd7)) (q (w 0x121c248848f066a 0x1bdc24c86f30dd2 0x100c20487ea881b 0x110423e835d07de) (w 0x181c375839d097a 0x131c26e85ef0b46 0x12c423486f707a2 0x271a206c6f9081a))) (q (q (w 0x1bec34b827d1006 0x126437986e9081a 0x1fde015838a881b 0x120a206c40d0b21) (w 0xf944a345918442 0x1bac1ce89710c6a 0x20433c86150df2 0x1bb41c589df00ce)) (q (w 0x1b1c4db83350772 0x103437a86f7093e 0x103637486f30932 0x2672491c1f1058d) (w 0x102437584c70c26 0x1b9c46086fb0df2 0x1b1a309c6f70d32 0x21c1c6492b893e)))) (q (q (q (w 0x2666231848492b7 0x26ec30a499d8456 0xdbc2c98679072a 0xfbc0878125024e) (w 0x24cc377840907e2 0xe7437886e70752 0xf4449a859b10b6 0x11f2093c40d066e)) (q (w 0xe7442f493388be 0x10ec1f449cb926a 0xd8c19789330702 0x8aa1f4c40d0932) (w 0x244431a493388f6 0x272c20586ef07ca 0x168429986570226 0xcdc1e886eb126a))) (q (q (w 0xcd41dc86ed081a 0x1ba4379849907d2 0x24cc1c449118dee 0x1b8c09386fb120e) (w 0x23c232822b03e2 0x1bb448886790dd6 0x12641f483350772 0x103437b86e90de6)) (q (w 0xef430987ea824f 0xcd41dc86ed077e 0x127c37a83d10932 0x1bcc1f481270d8e) (w 0x2f41fe41278dd2 0x23c1c540bd87fe 0xfa62018434877f 0xff61fa885d0791))))) (q (q (q (q (w 0x16da206c875131d 0xaac18544998de6 0xc1a309c24d0b6f 0x49c21e46c78552) (w 0x23ba483c6ef10eb 0x23be1c4838b06fa 0x9a488c0810451 0x9e04d81df06b6)) (q (w 0x892499c03101d9 0x2ec161498f837a 0xaac24c49cd858e 0x44c0a849dd8552) (w 0x278619d833493bf 0x12fa4f1c17d0c9d 0xa40cb49e584ba 0x227c25e49e7816e))) (q (q (w 0x22ae45582fe913f 0x8144f4c27305e9 0x27b605b819693d7 0x137a4f7c9210285) (w 0x64c11549f18f2e 0xc6447b49f3832a 0x5ec17f49f5862e 0x4cc45349f7859e)) (q (w 0x24e60458938914f 0x25e6242897908f9 0x130a099c13302b5 0x97426049f98732) (w 0x27f612e828293f7 0x27fe18a84451131 0xa0a500c4b10ee1 0x1372501c5750ab2)))) (q (q (q (w 0x2c076489f913e 0xeec18d4a058006 0x281e07486b48637 0x522504c4c70ec1) (w 0x1212062c117018a 0xf2a08bc47f06fe 0x5c430c4a0b81c6 0x10d2506c71b0cfa)) (q (w 0x34c3ca4a0f882e 0x284e249847e9423 0x1f5250ac49f0e41 0x9043914a1781c6) (w 0x1c2de4a198c4e 0x1a7a50dc775001a 0x1a7e384800d000e 0x2876074808902b9))) (q (q (w 0x89250fc12f1081 0x3400381950326 0x1544b541938362 0x1a7a4b5c227044a) (w 0x27344b5469f8022 0x64e00881929443 0x16b2510ca21058d 0x443458007001a)) (q (w 0xf0c26c4a238d16 0x443514a2589f6 0x289e38f8007001a 0x1a8a514c7a309c1) (w 0x1002515c12d0262 0x9dc1614a2d817e 0x7540e88224945f 0x125c51289a89463))))))) (q (q (q (q (q (q (w 0xbb44d549a985da 0x136646b84d8944b 0xb1a46bc49708fd 0x28ba519c1e9119a) (w 0x13641d34a2f84e2 0x10242058670874f 0x4c409686b489b3 0x5e43194a358e0e)) (q (w 0xf8c3204a378caa 0x102c32c4a398ebe 0x123c2594a3b8e0e 0x28fe044815e947b) (w 0x136433184170ec1 0x18ac26386269483 0x56c02b82c69487 0x279c16240578262))) (q (q (w 0x167443c49e782b6 0x15e02b89e68b3b 0xe408583c10209 0x7c4517403981d2) (w 0xb9413082c08217 0x88411b823d0022 0xf060f884848583 0x279e0ae802f0f69)) (q (w 0xb9c1728a310325 0xca4195842c948b 0x21de5208876885b 0x24f2523c42d0875) (w 0x42c1834a498806 0x6fc114410b85ca 0x280e50182fa837f 0x292e014802f0451)))) (q (q (q (w 0x2302526c1eb1425 0x13ea4c0c48f1302 0x29461658a4f891e 0x1a121abc35708e9) (w 0x127c3464a538812 0x180252bc48f14ab 0x11c419a460187ba 0xf7431a4a598922)) (q (w 0xf743214a5b8df2 0xf643b54a5d87ae 0x18fa52eca5d0c96 0x29743a8874707c6) (w 0x145e28b84ec94bf 0x298632483d90ed1 0x288a531c3e50879 0x130a532c24f0492))) (q (q (w 0x24b61ce8879125a 0x16524d9c1611365 0x61c343454d8a9a 0x12622cac7c90c1a) (w 0x21b224cc247049a 0x165450647c98102 0x1a5618c86948b2b 0x25ca2f6c0110bd9)) (q (w 0x6444ff486d81d2 0x25ce0d589a88323 0xe824d4c45114b1 0xc442c943a18626) (w 0x23be1de88ee8b27 0x3ba01cc1a70071 0x17b2075c0eb000a 0x1401c40ef8362))))) (q (q (q (q (w 0x428c80708073 0x1db40b3867080e3 0x17b6384869e8a33 0x222234fc3670f25) (w 0x107405e49ff85be 0x29662088570941b 0x1b02533c02f02b9 0x114425946c18006)) (q (w 0x5e432d4a69889e 0x29b602d896a94d7 0xa9629a85630549 0x288a2b1c6950875) (w 0x1f40ae4a6f85de 0x23404385ac94e3 0x29d604685f294e7 0x127253bc2d90ae1))) (q (q (w 0x27ca08bc47f022e 0x442eb449d8022 0x29e63bc8007001a 0x1da43aa88790e8d) (w 0x1d3c263875294f7 0x29fe1b3802c94fb 0x12d23d1c7a309c5 0x2d409e4a818936)) (q (w 0x25fc3fe84ee9507 0xb9c17281928ffb 0x2a1e23d8384950b 0x1cd2544c0b50589) (w 0xe7425e4735891e 0x126c1d389b49517 0x3400881988937 0x1df24dac44d000e)))) (q (q (q (w 0x1d72546c781098e 0x1be2547c66d0822 0x17409e4a91898e 0xb12549c9cd058e) (w 0x2252516c137145a 0x7c45104895811a 0xc64192899e952b 0x118c1c34325863a)) (q (w 0x267e0468032870f 0x8aa54bc245044d 0xf7443c407980f2 0x238619b88e09533) (w 0x15c254dc5991531 0x12da3f2c4350fca 0x8f44c74a9d88e6 0x127c3e08677153f))) (q (q (w 0x288c15889370d1a 0x25aa33bc2e705ca 0x7c454f496b826e 0x2a8e12e82849543) (w 0x26d2552c517097d 0x18c2553ca2f1462 0x1c322800d0022 0x7a44e64aa98c8a)) (q (w 0x4400381949557 0x2abe0888662955b 0x2ac622784510961 0x2aba559c5e30a5d) (w 0xba41614aaf824a 0x2ade17484fa956b 0x2ae60d981e10449 0x2aee07180d30c7d)))))) (q (q (q (q (q (w 0x3400880070d69 0x174c0be8014957b 0x5f40bc8608957f 0x46c092864e9583) (w 0x2b1608986589587 0x2aec31a80d50dd5 0x5a40b68620958f 0x2b2e00680149593)) (q (w 0x286a3b2c7651579 0x38c1434a1b8022 0x235e0f688d6957b 0xae415d804b03cd) (w 0x2b3e2d2897e959b 0x13524fdc39d13f5 0x115c4db4ad18fb2 0x123c469833512ca))) (q (q (w 0xc2226ac4d515a2 0x10443fe4ad18482 0x1f454b47fd85be 0x2b4e1238308952f) (w 0x2b561df83530879 0x25822edc5db07e5 0x5424b0c6eb158e 0x104c2c34ad780d6)) (q (w 0xb6e16d82dc95b3 0x162202bc05702b1 0x2b6216ec4150826 0x840dc4413882a) (w 0xa5c147850c95b3 0x2b7603388b695b7 0x100c20487ab0e89 0x2b860f082be95bf)))) (q (q (q (w 0x2b8e17682eb0d59 0x27963a78a7d13c9 0x21ea497c369125d 0x1f40ad4ae580f6) (w 0x15062a081b895cf 0x2f2574c087044d 0x105c3304aeb86ce 0x12fc44082b895db)) (q (w 0x2bc62cb89d495df 0x102420a8607073d 0x22242ba83df07c2 0x17321cfc2fd1282) (w 0x8ec35645378a6e 0x49402145cd847e 0x2bce1ae83670e8a 0x124457ac3630905))) (q (q (w 0x12d424986ac95ef 0x110c09085c295f3 0x2a8c15d89e50042 0x15642b386070f96) (w 0xb4427286ab0e52 0x173a57dc74f04ba 0xebc1a7837b0952 0x137c2b884ed03f6)) (q (w 0x17bc2fe87cd09c2 0x209453e8afb0aea 0x13943a487290ea2 0x1bac3a7871705a2) (w 0x12441b2848286f7 0x11044fc840086cb 0x43c09284850e8a 0x168c30382bb15e6))))) (q (q (q (q (w 0xdec34144a98ace 0x594330437b8e06 0x2d453a87e893f3 0x23c267815d02b6) (w 0x2bee087884e95e7 0x159c55182bb019e 0x22da57ec25d0ab2 0x16c3f44aff811e)) (q (w 0xdee579837a9603 0x2d41138a4b1601 0x2bce21d87469497 0x2bf617e8afd0ae9) (w 0x2242580c1f30909 0x1982448c2430482 0x6cc1124b038222 0x198452c8750960b))) (q (q (w 0xc2c46685de94b3 0x17f452c4b078612 0x1bac12e82bb0ace 0x198252cc703024a) (w 0x1c0c52c8b0985b2 0xe34243859094b3 0x110422f88a1154a 0x139412180cd06ce)) (q (w 0x19c583438d8e9e 0xaec2b7851302a2 0x974272838d1606 0x29643a287030dd6) (w 0x22443a3438d8e9e 0x1c0c584838c8b23 0x804582438d8d06 0xc2c14585df0506)))) (q (q (q (w 0xe341bd45df8612 0x22463fd8154871b 0x58c3304a59857a 0x2152581c2410c3a) (w 0x139433085df0222 0x97418482cb0e06 0x2c0c38186eb0e9e 0xdee1bd838d0d06)) (q (w 0x215c3f481b311bd 0x43c06780e705b2 0x1f9c3e2815d0cc2 0x24e4076438d811e) (w 0x1bac1c687bd02ba 0x1d3c12e837b011e 0x18721bdc7030dd6 0x11c425b438d80fa))) (q (q (w 0x140606f85008bbf 0x27c00d8349112d 0x13bc1bc8045076e 0x5240a8814f086a) (w 0x144c2da85fd0296 0xaec2b785670a4e 0x6e16c8111082e 0x1ab2022c5870b09)) (q (w 0xc1c11e823704e2 0x11cc51e43498612 0xede1f2843886f3 0x137a27ac4f50969) (w 0x222a293c5ef0396 0x31c1d045858816 0x524062888b06e6 0x316292885b0296))))))))) (q (q (q (q (q (q (q (q (w 0x159c2ba882505f9 0x1bac3a7825d0576 0x1c5c33082cf0222 0xae2063c6830e06) (w 0x9743a743739572 0x215616786608743 0x1c5c34189f9018d 0x27e60878ae0818f)) (q (w 0x23c0ae8a4b02b5 0x2ae6468874e9497 0x2bf2570c17f15e5 0x198416780c7104a) (w 0x1c0c3a786eb0e2e 0xdce1b989fc95e7 0x198438b8ae115e5 0x12c422d83be95c3))) (q (q (w 0x1f8c502814295e7 0x1074538815b016a 0x1d4c395874b1006 0x31c03e8ae106f6) (w 0x1d4c2478af295fb 0x27ba579c0c706f6 0x5740ad80b507f2 0xe5c30e807d0712)) (q (w 0x31c3a38af30e9a 0x159c55c43f995c2 0x242430e89f70aea 0x8b41fc841d15fa) (w 0x2b841bd87530dd6 0x1c5c3818661059e 0xfe452580c687f3 0x15d42b388d0818f)))) (q (q (q (w 0x13f417786d887f3 0x8dc11e86ad05de 0x1b1c4b0874e8db3 0x253c36c841d1212) (w 0xbbc3418b030b22 0x1b6611b823d0d5a 0x164421d8ad51005 0x1c0c395874b0db2)) (q (w 0x1646063837b0ea6 0x28f227ec27909f9 0x13f418246d983ba 0x13d446044fd85de) (w 0x6f448888c889eb 0xbc435688c98e8e 0x164427a874d09fa 0x13d61bd8753018e))) (q (q (w 0x164427a8309018d 0x23243a644f58876 0xbc427b86ad096a 0x16441bd875305de) (w 0x31c18480c709ea 0x258406244fd8b22 0x2b1c0b0852d1226 0x1bac3a486831366)) (q (w 0xa64525863f0806 0xbc435685b70c7e 0x31c37582cb05de 0xd0433085910ea2) (w 0x1d143a5872b1006 0x13f4381841d1212 0xc2427a837b0ea6 0x1ab2062c0c70b22))))) (q (q (q (q (w 0x10542c040c785e2 0x22241f083df0886 0x19821a0c941073e 0x1d3c53e834102fe) (w 0xd063a987490e52 0xdee1b3878d12f1 0x1d4c16883410e8d 0x1c5c3a888250e06)) (q (w 0xf44201850e8683 0x209453e843d0876 0xcd21cfc7530ea2 0x13d625a88710702) (w 0xd02013c0270971 0x1d4c38b82d1073e 0x214c14143418e06 0xe8637583a1073f))) (q (q (w 0x171427ec3e1107d 0x1e5c2bf84e109be 0xae4577856b0886 0x6d4450874f04ba) (w 0x1d1c38186eb0742 0xe863a880c50da2 0xf841ef84150b9d 0x17f4270857109da)) (q (w 0x1d3c12e84a90bde 0xe840f081e31142 0x1c0c37587490e52 0x1b4424f87530e8e) (w 0x14221d0c751018a 0xa24036806f01b2 0x170428887ef043e 0xae4221856d0ad6)))) (q (q (q (w 0x1d3c53e825d15de 0x1c0c37586ab0e52 0x1be3a880c50da2 0x170c254c44313c9) (w 0x29642b581210bc6 0x87413f82810572 0x1aac394806f036e 0xe8406286d10e06)) (q (w 0x1be37587510d06 0x12342fe841509dd 0x279412e8aa50c0e 0x1744221874f14fa) (w 0x1bc0f18adb0b86 0x1bac35587490742 0x1d4c3a386830e06 0x1d4406286d1093e))) (q (q (w 0x9fe2a8821e80df 0x17bc27084fd09bd 0x172c22189e50c0e 0x1aac3a4850d0b86) (w 0x29f43a982d305ae 0x137c129887c8503 0x156403585ef0c3a 0xa040da828304fe)) (q (w 0x1c0c3a78a7d04ba 0x1d1c34183410dd6 0x314368849f0e9a 0xb2c4a7806f0ea2) (w 0x1a9213fc34100de 0x5544f280d901be 0x157c2ad85130bc2 0x22621d0c6ab0e52)))))) (q (q (q (q (q (w 0x27f406c80df052e 0xacc3a783a10512 0x86c10c81e5056e 0x1bc16b82d304fe) (w 0x1c0c35587490e52 0x1b4434187530dd6 0xa02037c751018a 0x27f41cf85590a4e)) (q (w 0x97453e82150426 0xa2c185427f8e9e 0x1bc116827f0567 0xd0438186eb0ea2) (w 0x1be06286d10e8e 0x9fe14b81b50505 0x10dc25883d112a9 0x15c42768403090e))) (q (q (w 0x15ac2b387970bfa 0xa5c0c842b78572 0x36406f89e5051e 0xe8442b85e313fa) (w 0x8640f281e30ad6 0x44415b88d10436 0x1d4453e866105b2 0x127c3a686830ea6)) (q (w 0x1bac3a7825d0da2 0x36606c850081bf 0x31438180df00dd 0x226c3d38aa280df) (w 0x1fa4073863f0532 0x56c0678029010a 0x2b6c14040df82b2 0x170c56f857105ae)))) (q (q (q (w 0x279426084430732 0x1fbc2f185fd04fe 0x1aac3a4856b0ace 0x1d3c12e8a7d0ea6) (w 0x64458488d08323 0x1d3c3a380df021e 0x1bac3a9875114fa 0x1bc38180c50da2)) (q (w 0x37e20484ee80df 0x141c0c8c57f0885 0x181c133827f13ca 0x18142fe86ad0ac2) (w 0x13d42b8824f0492 0x254421d81e30806 0x127c3a6843d056e 0x1cac355874b0e92))) (q (q (w 0x29f43a9874f04ba 0x13820f1c7510dd6 0x15642f781e59276 0x29f4165894f13fa) (w 0xd3c41f427f8e9e 0x181c2f784e109be 0x170c2e58a7d0952 0x253c13f81b50a1a)) (q (w 0x78c16582d705a6 0x1d4c35587490ea2 0x1bc38186d10dd6 0xe7a037c0c50682) (w 0x1d3c12e8a030426 0x31436886eb0e06 0x8643e982fa836b 0x6d43a7825d042a))))) (q (q (q (q (w 0x31436886eb0e06 0x1c0c42a8717104a 0xbbc06341b58e2e 0x13ec1e184d4818f) (w 0x123c36b80c709fe 0x1cac3a5849f0e9a 0x6d403780c50da2 0x31624f86d080df)) (q (w 0x13d2063cac70d05 0x268c43141b5877a 0x9fe047815c83c7 0xa060ff82090905) (w 0xa3e128824b0d59 0x1b6213bc27709f5 0x9e413b4297847e 0xade23987d884ef))) (q (q (w 0x252169c22d0db5 0xa5417e41018202 0xd0614a865685f7 0x97a1a7c39d1149) (w 0x10243af439f8aae 0x8cc45c43a18f0e 0x12361ce84c0882b 0x1f7a254c2cb1245)) (q (w 0x23411544d580ce 0x13d60d987b489df 0xb14164820105e9 0x4291812a89fb) (w 0x161c1bb84f08257 0xf3a0cfc28d033e 0xe7a1bbc30f0626 0xfea054c18f0152)))) (q (q (q (w 0x2340df418f83e2 0xe7e11283fa837f 0x1406071881f1285 0xfea287c087119d) (w 0x7c403c45119466 0x149e1eb843480f3 0x16721adc35b0081 0x8e411345518812)) (q (w 0x22a44b686348473 0x22a447286388aaf 0x160620487a28adb 0x164656380d70c5d) (w 0xfbc091836f0b25 0x17460f68a128b9f 0x1aae0d8800d1559 0x243a36cc49515e9))) (q (q (w 0x4f23c6c6110816 0x254a3d1c011001a 0xce23d3c47d0632 0xcdc49a47d38b1a) (w 0x21563ba8a1a90a7 0x215e4da86ab08fd 0x218e31482950c29 0x21c617f82fd0466)) (q (w 0x1aa243ec4031209 0x294c349489987ae 0x22e602a813c9143 0x232633581130eb5) (w 0x1e8e35587a30591 0x15d415e821305fd 0x2396296852b0ad2 0x1fb61eb82950fd9))))))) (q (q (q (q (q (q (w 0x2416225844709b9 0x1bb2484c9ad0e41 0x2af2487c74501c6 0x92c42b4913901a) (w 0x168242bc48f0db6 0x244c180493f927e 0x1fc24a7c1731227 0x54c3ca852f042a)) (q (w 0x254e10e894e8fe3 0x4f24aac3d70dbd 0x1e8a001c003000a 0xb6c16e47a381de) (w 0x1c0088aca85b7 0x25b609286e292c3 0x412128c2511539 0x148c094403b8076))) (q (q (w 0x61c30540018002 0xf5c271412982fe 0xd043374187852a 0x1c00885d28683) (w 0xe742614523801a 0x81454049a384ba 0x20ae41582a693cb 0x196a4f7c1670cb5)) (q (w 0x83425949f78816 0x7fe0ff86aa8967 0x542501c1670cb1 0xbbc4da4a138222) (w 0x5c43054a1b85e2 0x14643494a3d82ce 0x292e17786c68a33 0x294e0d381ab04ad)))) (q (q (q (w 0x278e51e89e30c19 0x199251ec1671239 0x59c3c64a8182c6 0x2a961738ad28f1b) (w 0x18e2556c49f0ecd 0x18ba55cc17302da 0x1ac2565c173030a 0x2b56008800d000e)) (q (w 0x2b7e0b681670c59 0x2b7c31781790c9d 0x2b8624786d695bf 0x2b521f4c5af07d1) (w 0x1aac55a4ad58eb2 0x2586311896095df 0x2b0431681830c15 0x2aa40bc85229583))) (q (q (w 0x2b4e1788ad295e7 0x2bd63c384170cdd 0x2b5e30e8ad70d05 0x2bf60b881830c5d) (w 0x2bf4306816d0c11 0x191c0bc866a95fb 0x2aa40bc86689607 0x91c1814aa995e6)) (q (w 0x25e61b3897895e7 0xf32582c9210bad 0x123c48c4b078f76 0x21e440c878e9233) (w 0x2c2e19b842a9613 0x1ac30f81250c2d 0x26fa586c153029e 0x125c1d389bf85e2))))) (q (q (q (q (w 0x28ec38243a785e2 0x28ee0ca8484892f 0x1002291c6690a45 0x2bca217c3ff085e) (w 0xf643a64af385ce 0xf643304b0f8c8e 0x231c0fa4b118c5a 0x4ce0398132918f)) (q (w 0x12ce12484b30611 0x29ca589c07f012d 0x6ac1d34a73811e 0x2a2605b8a88874f) (w 0x14da24dc1ab0935 0x59c00d44498892 0x1036482840c8037 0x24c20daca690369))) (q (q (w 0xe0425c453782fe 0x174c0bc86308973 0x80e10186aa8c63 0x1322355c0ef15dd) (w 0x7e415c44c98236 0x24c624f877e83f3 0xfae21e895107d5 0x127c3be4a47948e)) (q (w 0x2c5608d867095df 0x277a58bc1690c15 0x1d74336806b02c6 0x18ba58cc68f0c4e) (w 0x584335491f923e 0xb9453c4b1b8d1a 0xb9442a4b1d85ce 0x106c5314b1f85ce)))) (q (q (q (w 0x58458b441b8876 0xddc3944b17923e 0x2c8e10681169643 0x1c0e38183d70e0d) (w 0xc960f883251441 0x16f2592c47b1159 0x2a043434b27817a 0x1d4a540c9e30c42)) (q (w 0x10d2594c76d07ae 0x2c6c3234b2b8812 0x2cb60b086649637 0x129a597c1e10579) (w 0x127c1fd4b318812 0x2cd608882ba9667 0x5843364b3785b2 0x104453b4b398c92))) (q (q (w 0x2cee12981b494ef 0x196430b806b13bd 0x5d43064b3d8e0a 0x247e58b891f0c9e) (w 0x1eaa58bc1e10571 0x1d9a59fc3990806 0x2d063bf874d07ae 0xc2a5a1c7030e1d)) (q (w 0x2abc3424b45847a 0x2cf433d4b479586 0x2d260ca8116967b 0x2b2e55c8acb0cf9) (w 0x167203ac075099d 0x27d44f94b4b8816 0x27d603f815e93e7 0x28ac4f7c9ef0cf9)))))) (q (q (q (q (q (w 0x2d3609685d29457 0xffc1cc84030fc1 0xeb42c947e18802 0xff22c9c3f307e2) (w 0xff61c4835d0f76 0x1a9e25684ab0d4d 0x193a4fbc9f70e31 0x27be4f7817f02e6)) (q (w 0x228e08388a30209 0x2d3e09681310bad 0x246445d82010935 0x2d4603383fc9233) (w 0xe125a9c2d10fc9 0x105c32d435586aa 0xf5c3f24b558e4e 0x154e2a98a3a96af))) (q (q (w 0x2d5451dc2d90fc9 0x2d325acc7270cb6 0x28ae515813102fe 0x18625a6c17f0ba5) (w 0x4a6094865b02fa 0x22d25adc0810715 0x23bc21e4b5d867e 0x23c4f948ef8876)) (q (w 0xcbc1bf899a93e7 0xdfe04284ce865f 0x2342267c88709d9 0x43c46848819102) (w 0x266e16588d0910f 0x242063c591018d 0x16464e284850442 0x18225afca930909)))) (q (q (q (w 0x6043054b6182f6 0x2d843164b6382ee 0x18940c0864696c3 0x2d260d18b4896cb) (w 0x2d9e16f84c71111 0x1925a4c1991691 0x2da604a8099040e 0x2dae09681310b7d)) (q (w 0x3b63de80ed02b9 0x23fa5b6c02f08cd 0xc543524b6f8262 0x2d865b18b608d4b) (w 0x1d822b6c56d0dc9 0x5943054b15962a 0x4941f8460b82de 0x2dc63c785a516c7))) (q (q (w 0x2bf43218ac90d0d 0x1a140b286629593 0x18e40b0867c95fb 0x5ac3164b738cb6) (w 0x46c16c85da96eb 0x2de612988f896ef 0x2dd2100c201118d 0xaac5a24b7582ca)) (q (w 0x19940b28686968b 0x53a5bdc9ef0e36 0x9142ef48139026 0x274619489d08bbf) (w 0x2576167895d1239 0x148a5bec1630029 0x2dfe52588230c26 0x193a5c0c5570601))))) (q (q (q (q (w 0x2dcc5ba862f02ee 0x19ec5678b3c96e7 0x2b3e38287110cb2 0xbf411682cb1441) (w 0x27c64f8852e967b 0x2e0e327817b0c19 0x1a4259ecb3d0601 0x23f25c2c76b02e6)) (q (w 0x17e455a48fb91f6 0x182c5c145f985d2 0x29dc45785dc8c17 0xaec457857094ef) (w 0x2b1c0638678915f 0x2ad62088b76818f 0xf3a2edc11b0bb5 0x50446c48199032))) (q (q (w 0x23663fc888a8283 0x2b160a7878f1589 0x10f2563c1f116bd 0x2043134b5f836a) (w 0xed4050889696ef 0x3e4050814e912f 0x1cc2de40a181a2 0x39c2de407380ee)) (q (w 0x19241bf80d181d2 0x21525c1c66d02f2 0xaa442a4b87849a 0x19b25c5c2ab1713) (w 0x2e0c3478b8d82ce 0xee01d88549707 0x19b40be807f0c4d 0x2e0c5c6868f02ba)))) (q (q (q (w 0x2e360bc866c9707 0x1b725c3cb870615 0x2e463be8b8f893e 0xfea5c9c1b50875) (w 0x93c0da4b95877e 0x1dd403f88ee972f 0x1a3c5c187690e7a 0x19b40ba86271672)) (q (w 0x34408248ef8c92 0x1f141c48041010a 0x58c347830704f6 0x93c3138b8b10aa) (w 0x19b425a82530492 0x10ec1f286950702 0x1f8c39e8775087a 0x1064778b830ed2))) (q (q (w 0x127c5ccc8ad07f5 0x10f43f1843b0d2a 0x1df45c187690eea 0x19b25cdc8ef0082) (w 0x2e3a5cec62702c6 0xc2c33681631432 0x1a3c020877d05ee 0x91c5ce40419736)) (q (w 0x189a5cec8ef1716 0x82c33681630136 0x1a3c0818b9d0612 0x23bc0208b8b1736) (w 0x1065c18769087a 0x104391817b0cd9 0x40421e41038c4e 0x56c0ae80d100a6)))))))) (q (q (q (q (q (q (q (w 0x40c5c1876900fe 0x1a3c0b2866c8203 0x40602087230202 0x1f0a081c00b14d9) (w 0x19b2477c43d06a6 0x1c8c080864902ee 0x21e438c41018082 0x2e0e105809a94db)) (q (w 0x65e2778087032d 0x2a64263881d11e1 0x166c42d83ee903b 0x2e7640c81549737) (w 0xf325cfc25d0a01 0xe741fa4ba19022 0x2e0e1028b829747 0xfd2440c88113f5))) (q (q (w 0x1c24e45a58b4a 0x28bc4d54007801a 0x2e9612e870a893b 0x2e9e08985a50c21) (w 0x1b925d4c22b07f5 0x1be25d5c63901ae 0x15b25d6c64b01ae 0x109413e45578aae)) (q (w 0x15b612e828884fb 0x10dc27988d31005 0x3c009801489e7 0x4942d287c6802b) (w 0x2ec60f88b3c975f 0xdc41af854d03cd 0x2d8c1fa81f7009e 0x14542d482bf0576)))) (q (q (q (w 0x49426185e70bca 0x79e0f58238809f 0x1214243835d0ce9 0x43c208846108fe) (w 0x9cc17582c90ea6 0x1cac0e78223000e 0x8140f882cb0e96 0x5ec1c6868283d7)) (q (w 0x23c341422382ca 0xbfc2ba852b13be 0x7ac11580670446 0x1c5c11681f10596) (w 0x7ae158820f105a 0x2fc111c3670801 0x544087806f0592 0xbfc2ba852b0d06))) (q (q (w 0xc2a11cc0670e2e 0x7c41218a21148a 0xf4421b874686bf 0x27fc4058403082e) (w 0x9441478af8871b 0xb9c12789b4851f 0x115420a8717096e 0x1056147861d0dd6)) (q (w 0x263c22c897d0d59 0x11660f885cd044a 0x1c5c17389371369 0x1054147861d02f6) (w 0x10f2147c4590da2 0x5e43a3843b172e 0x1ab433082ab0c7e 0x94c55288f90616))))) (q (q (q (q (w 0x10ea20ac06f0e56 0x2dbc3f4454d96be 0x1736341884310da 0x105438b806f02ca) (w 0x1c5c33081770c7e 0x9040624415882a 0x105620a874d11f2 0x76c47f80650135)) (q (w 0x1d1c0b086831202 0xaac31f866102f2 0x1054356824d0616 0x24a33ac06f154a) (w 0x4b403287e900ee 0x1a0c48086750262 0x18fc0bc81610e8e 0xc2c15581db0cc2))) (q (q (w 0x2a9420a86ad049a 0x173431f409380de 0x1c5c037817702ca 0x1a0a049c6610126) (w 0x187433081630f8a 0x5d433044158126 0x24c30e84150c7e 0x210c41887e8882b)) (q (w 0x58c0ba86830c7e 0x24c30e806f0cc2 0xb9c3564093882a 0x824192441585ca) (w 0x2782192c20d11ae 0xd861c4838b06c2 0x9922e6c6e10669 0x1f8c401463f817e)))) (q (q (q (w 0xa0c0f8888e8ceb 0x15d45d8480b8ab2 0x102e20583f29063 0x2094049872b1061) (w 0x20c603780c50e2e 0x223e0f881eb131d 0x73c0a880670f69 0x1d1409a896b0d06)) (q (w 0x1ab44c1810f111e 0x7c417682eb04b6 0x14ac2ac880b0506 0x24c39586611062) (w 0x209403780c50dd6 0xd9c44a87e89017 0x27fa418c1370272 0x1d14330841112b2))) (q (q (w 0x96c4c1810f1062 0x15d42ac85a30506 0x1d4c049872b1762 0x1c5c3a788251016) (w 0x202e03780c50dd6 0x1a0a418caa10829 0xe1c3da488f82a2 0x20c41a482c291af)) (q (w 0x1bc062880b03e2 0x15427787e88693 0x8944168923139a 0x83c15881f10f6a) (w 0xd240d9806f018a 0x23c11c874489df 0xb2c4ca866103d6 0x8b43da84ef0126)))))) (q (q (q (q (q (w 0x6cc03781f1044a 0x9620f5c0c50692 0x1fa40d381ab00f2 0x248c4e689ab00aa) (w 0x8943da84ef0946 0xd240d9806f03e2 0x2243414079818a 0x43c02a81510fd2)) (q (w 0x1ed403389951306 0x15d429583490366 0x13bc38b88251762 0x1bc3958093018a) (w 0x4b4447423980f2 0x260a405c093021e 0x1e411c880b03d6 0x20945d885750a56))) (q (q (w 0x13bc38b87b500ce 0x1bc06283490366 0x13ea03cc0930e56 0x22ea062c2eb04ea) (w 0x72c2e341eb83e2 0x1d340f5806e8397 0xb7c1c641eb80f2 0x90c38b88250cc2)) (q (w 0x8e603c874d0126 0x209426f87991679 0x12dc20a84690e2e 0x1cac11c8a21131e) (w 0x1e43a6806f0126 0x1e6c48a43498ea6 0xe360498717104a 0xb1414589f11015)))) (q (q (q (w 0x19c1c6841510a2 0x1d4c03780790e9a 0x13bc22e822889df 0x9842348a9d0cc2) (w 0x1e43a681bf0fd2 0x1ab425b81ef00de 0x7a403c874d153a 0x29f41a4823900de)) (q (w 0x7ac0dfc7530ea2 0x6fc24780c483d7 0x1bc0f5845903e2 0x1e720dfc0790e9a) (w 0x12d4258822d08d2 0x8e622a84b083d7 0xd2603c85d50e99 0x8e603c82390e99))) (q (q (w 0x1bc23c849d060d 0x15f414742398472 0x1d4453e84ed0c0a 0xb9436b8661090e) (w 0x1bc11c82cb082a 0xd243a980790e9a 0xa5453e84ce8473 0x1982147c7530126)) (q (w 0x7ac243828f05be 0x24c3a8882514fa 0x1d4c03c874d0dd6 0x8e611c87170692) (w 0xe22147c7f708cd 0xb1423d812d0b22 0xcfc3f48261139a 0x1ab420a89c5051e))))) (q (q (q (q (w 0x82411c898d049e 0x1e43a684b70962 0x2bb43a3420980de 0x138420183d1086e) (w 0x15e42ff879709d6 0x29f441283010aee 0x1c5c3a980930ea2 0x121c11687d90412)) (q (w 0x1e43a684b1096e 0x29f457184fa8413 0xa3e04981eb098a 0x1d4c53e838d0cc1) (w 0x1c5c412828f091e 0x1d44239846900de 0xd2603c874d0412 0x82423984150611))) (q (q (w 0xe3603780790e9a 0x1efa22cc4d3156d 0x117649c87e904c2 0x11ee0378893060d) (w 0xfcc26e8a490e8d 0x14bc42d87970086 0x11ec0878ad70a5a 0xd9c1b5874508ba)) (q (w 0x1b44049847d06ba 0x29f43a9841508d2 0x92435684590ea2 0xe34257825308e6) (w 0x6fc11c82090692 0x6fe03780790e9a 0x1d2c1c684af0f4d 0x1d3410484710472)))) (q (q (q (w 0xa3a11cc1bf00f2 0x8e438b88251352 0x1bc2398751037e 0x82403c874d0e56) (w 0x6fe247827680f3 0x1bbc41484170fc9 0x2a8c26d89fa8413 0x16ac2b080e31416)) (q (w 0xe742d385e3102e 0x260c01789ec8473 0x7540ff428f8f6a 0x5720ffc309060e) (w 0x8aa1a4c08f14ea 0xe361df808f08ca 0x1a6a1f9c11b0815 0xd241c681f30f7a))) (q (q (w 0xe5441b4349811e 0xd4c34a438d8722 0x29621a9c3890716 0x16344e1440b8596) (w 0x36c07081230a0a 0x24d41a3839d0796 0x3863c582fc81b7 0x10f220acafd0e31)) (q (w 0x1176040845986a6 0x11ee49a839d1735 0x1a1222ec45d0875 0x12be49a83cd121e) (w 0x133e38782950df9 0x1a3c277c9290ded 0x1fc22c843a8b1b 0x10f41f385628b23))))))) (q (q (q (q (q (q (w 0x1df40b287f487cf 0x1c84335875b0efe 0x12022b1c68d0f02 0x127c2b145c788ae) (w 0x26dc3d384570a92 0x1f8c20d822d1002 0x10f41f2838112a2 0x117403f83fb0876)) (q (w 0x24a22b1c3e70712 0x23243ad89cb0082 0xcdc24f81270d1a 0xfec1c4807f070a) (w 0x10f420183d100f2 0x106c2b1843b04a6 0x274a020c45d07ce 0x117637b868f0202))) (q (q (w 0x158e3ad81250e15 0xfea356cab90e35 0x1fec59b46d19306 0x1bae11f898e8daf) (w 0xf34395c8111545 0x294a3a2c3dd01ae 0x22423a5c8f90216 0x1d3a3a9cb370222)) (q (w 0xdac580478b81c6 0x26c02880648f37 0x93c42a40518132 0x9e442a409b8492) (w 0x1e76184830703aa 0x11723d3c2931421 0x73c3da47bd811e 0x22e23dfc1f1044e)))) (q (q (q (w 0xd6447540bb8176 0x274a3fbc105020e 0x3ba405c0e31032 0x5ac35648118476) (w 0x2b2c32186870d5b 0x1c5e5368716904b 0x1a1a416cb0f0ecd 0x28dc36a48319142)) (q (w 0x223e0f8847e90a3 0x2dc2448c59d0eb5 0x283a450c39d0812 0x2de456448b987ae) (w 0x23fe06b83cc91d7 0x240c3f3490187b2 0x163c19c4903811e 0x117c1c245558aaa))) (q (q (w 0x25664b283630b1f 0x78a36bc6d71239 0xcec1df41e39562 0x25960d58a24923b) (w 0x25ae09b81390b79 0x57a4bec2ed10a9 0x2a240af49a98116 0x80e228820282bf)) (q (w 0x196c33e81630c31 0x3cc35649c38c16 0x40e00781028d5b 0x1e9a197c381065d) (w 0xc94447438182d6 0x1e9e15b8856864b 0x432003c1b1000d 0x111c0e5410d831a))))) (q (q (q (q (w 0x6c614c8744831b 0x164a0e5c45309e5 0xbe40cf44478896 0xbe603f8388833f) (w 0x28fa192c5d10649 0xf5c51444f381d2 0x174646186788b27 0xc223a2c11b0cc9)) (q (w 0x9a11bc237119a 0x1aaa013c20b041a 0x1a42105c2e91076 0x198a355c685069e) (w 0x105c32c485782c6 0x8c44de85389187 0x2b7c59686428a73 0x1f2c4068bb09397))) (q (q (w 0x2e14392480d852a 0x27862e8869093bf 0x1dfa267c4cf0dc5 0x27c637a8721052a) (w 0x12a2508c2951349 0xb7c3884a21821e 0x2042512c8670cb2 0x65c1154811847e)) (q (w 0xffc18d8400832f 0x1fce16887f28637 0x11222c5c58b0b89 0x13442c41fd83fa) (w 0x12122e2c023014a 0x2e72101c47d0406 0xe1419b838900ce 0xfd43fc82be88fb)))) (q (q (q (w 0x237a42cc39d04ba 0x1a8c02e805b1332 0x56c48183bf0062 0x1e12018c08f02ba) (w 0xfc05643bf951e 0x2b61de86ce807f 0x199438d817b0c41 0xf9c3c941298252)) (q (w 0xf9e3fc88d0877b 0x260a367c25d14ed 0x17f41fd85a3129a 0x1f023fcc571093e) (w 0x1fe416582c3093e 0x15c23e0c39d0cf6 0x17f41fd83f11442 0x1794303849f0b52))) (q (q (w 0xe743e0825b0d56 0x1a44367867b0d06 0x193c47386850806 0x200c349868f0cf2) (w 0x1f06346868b0d02 0x180c3cb889d03c9 0x1a44201868f0ae2 0x1a2c34088030d26)) (q (w 0xc1c1728a648ff3 0x253614589e10616 0xc2453282a907d5 0xe743004999860e) (w 0xb7c4cc867c9443 0x19ec4a687f90596 0x1a3c3e086910d9e 0x1a4c47386850cf2)))))) (q (q (q (q (q (w 0x1a2c340864f1006 0x1fe656383fa8f83 0x174a4a6c88503c5 0x3c009868116fa) (w 0xfc40149998012 0x69c0d482ab07ca 0xb0a01fc4250846 0x196205dc2c70176)) (q (w 0x200a51bc1131586 0x200a51fc7150e3e 0x200a522c6690cbe 0xfea529c7090e02) (w 0x28dc3824a599246 0xf40284a37955e 0x255c0a7403d849a 0x2a8c41c88d080a3))) (q (q (w 0x14bc3f7852d0ad2 0x234445f89fa9073 0x1bb245fc5e10ad2 0x8fc1bc495792da) (w 0x1a340b2866a86f3 0xd5e1ab843c92db 0x299634883dd0c5d 0x29b6452825d0cad)) (q (w 0xe7443c885d1115 0x15644e783ca94eb 0x5fc31c49cf8b32 0x199253ec62d0c86) (w 0x14043434a8982ee 0x1b2419a4a8f8dde 0x13d437e43b98772 0x1e3c14384f580ce)))) (q (q (q (w 0x1b2629985610f9e 0x17dc54ec4ab09c5 0x1c9437285570d92 0x2abe24f83fb0c72) (w 0x138c55789090e4d 0x1b242dc85f71656 0x1ab42ab872507c6 0x18e437280d30862)) (q (w 0x74023812a8d93 0x53c05082871546 0x14cc29085610f9e 0x131c50784e10bee) (w 0x1a8438987d90e4e 0x34c21886ad07c6 0xa1c55184f48143 0x34c29985610f9e))) (q (q (w 0x186405e87c88257 0x1c841cb8367116e 0x138c20184690142 0x4ac2dc85f7086a) (w 0xf8c10786c90e32 0x1ab42ab86e50e4a 0x135a050c6390862 0x12ac390412b80ce)) (q (w 0x131c23487270fb2 0xf8c2fb889b09c6 0x1b41a6889689eb 0x3ec07c8287003a) (w 0x14842b087cf029e 0x10d41ba84f50a66 0xf8c35087130e3a 0x1b606984310d5a))))) (q (q (q (q (w 0x15843e7821d050d 0xfec03685b90a66 0x1c9431c80d30142 0x26c2036c5570dca) (w 0x2b9c54b8a1d01ce 0xadc12a40a194e2 0x77c1ad434d8db6 0xe7411c8b6283bf)) (q (w 0x13d61b5895a86b7 0xfd2356c4c713f5 0x1f261ce86c9824a 0x130c25f839d1411) (w 0x1dcc54587488f9f 0x112e22584450eae 0x187c314834f0c55 0x17ce01485f2869f))) (q (q (w 0x1d26325816b0d21 0x88a016c37d0059 0x19a21bec0b9016a 0x1c7e38f868b02ca) (w 0x19a430583bd1665 0x193c17b8b7b16ea 0x225e0d388ec8c17 0x226e19b80671015)) (q (w 0x15d41e386071149 0x2b6c32b48ed9196 0x120c59786589213 0x13a624384e9109a) (w 0x199c32c82d71211 0x267c2e9484d8ca2 0x227a1b6c36d03e2 0xb7422183e108d6)))) (q (q (q (w 0x13b216ec4c70b86 0x17c428a85ff09d2 0x145c53643e18bee 0x1982235c4c7094a) (w 0x11ac26e44e987ae 0xb74274884d07c2 0x2f4087836d0cb2 0x1f6c3d5839907fe)) (q (w 0x1974333849f0caa 0x139426c8403098e 0x12f422080cc85bb 0x17bc30387ab0732) (w 0x131c27284a309c2 0x21dc16e84330cde 0x199433784e50806 0x1994274866e85bb))) (q (q (w 0xb7633782dd094e 0x12f41cc84190b99 0xdb64a280cd0882 0x29401180db0001) (w 0x24d41f88a6d009a 0x12341ce83ef10f2 0x181c330836d0cc6 0x13ac2fe85990b46)) (q (w 0x197c33484dd094a 0x1394251865d0ca2 0x17141f84001898e 0xe741f78879126a) (w 0x19841b68663091a 0x1224328865f0cd2 0x168c30385ff09d6 0x42f785f10b32)))))))))) (q (q (q (q (q (w 0x131c16e84e50946 0x24ec16e40018cde 0x2c8c23f40018002 0x136201843a8047) (w 0x45a000c2dd0002 0x1602052c1f1064a 0x7740c940db87c6 0x29a418588f912f6)) (q (w 0x100c4c083a0822f 0xc9609885bc85bb 0xcec46984f90709 0x2bdc19a836d88e2) (w 0x10ec1a9802b12a2 0xae39e8775087a 0x15402e838711e9 0x2734163899f0332))) (q (q (w 0x2940f88aa1163e 0x1bdc406878287c3 0x2ec12d822b0366 0x5940f8873d0586) (w 0xfc633687230d1e 0x53c20cc78b0ded 0x1c8c17f85750a56 0x8d45bb88bc8867)) (q (w 0xfc41658433045a 0x43c391868f02ca 0x4b42de43f18cda 0x25ac1f881310867) (w 0x22404185bc8263 0x99413883068107 0x4b44fa4089932a 0x4b405b815884cb)))) (q (q (q (w 0x135c32443f18112 0x25ec185828b1716 0x1bdc24f877d0136 0x1b74313810100d6) (w 0x9841f8868f04b6 0x11c65528b8a88d7 0xee2388af30075 0x262238caf3170d)) (q (w 0x76c3248b390256 0x1bdc1458855049a 0x11ac01d8471154a 0x96c05b82610162) (w 0x1d7201dc3f10d1e 0xec0444099916e 0x26cc14c881e8077 0x1764183408981a6))) (q (q (w 0x1df404d830a8257 0xb9c1728b8b171e 0xb0c36381fe8137 0x26e01d87750136) (w 0x1cc436832502b5 0x1e7447140739086 0x100c1df82e9100a 0x94458f830883b7)) (q (w 0xdc2aa42e784a6 0xf340db80ab04be 0xa1426680fb0796 0x14842b08599050e) (w 0x16e42d782991452 0x298406b84350f06 0x192415886f70e9e 0x1e7452740378ed2))))) (q (q (q (q (w 0x189c01b878505d2 0x25ec36e809b05ce 0x2a1a01bc1db1722 0x2ae1f588d30676) (w 0x10ec21e81b50056 0x76e5c8809b0e7a 0x76c3b48b8d006d 0x2c7a01bc09b0c92)) (q (w 0x2e4401d82c5126e 0xec53f896a8077 0x56c3474037806e 0xaa01dc10f024a) (w 0x1e140da82d9165e 0x1df40f1843d0876 0x2c642968569093e 0x1d74092873d0cda))) (q (q (w 0xac5c9409b8d1e 0x1df421e86cb118e 0x1c3404d873d093e 0x1df2015c6dd006e) (w 0x10f421d849f1676 0xae36e873d0056 0x94424988f910a9 0x127c3be8253096a)) (q (w 0x1df42ea89188137 0x76e01b86dd093e 0xd1c19c858b08dd 0x240414380db036e) (w 0xf5c06b82990546 0x16642dc85610a42 0x97e20485270b5e 0x18402f8395088d)))) (q (q (w 0x14a4336811b0296 0x37c2d785a30b72 0x102429385b10bfe 0x12ca02fc3070596) (w 0xa2c5c584e308d2 0x1e5c12f864900be 0x1e0c1eb85270b66 0x127c04d877d0c4e)) (w 0x1b740ed87850812 0x1d7401b870d0dee 0x1d3c080802b0ed2 0x57)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,68727195181084),(1,119857371897991),(3,8412526041763293757582),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(13,2535548817783202240660741470543901),(17,1135039062660849834),(19,8892181920626211225745),(21,119859720863858),(22,14832738439),(24,105564861620288),(25,96218677100679),(27,106115422863474),(28,828755250840281223),(29,639573825356783643),(30,64080595584961861882552465),(31,76472860120860647828562073),(32,8412728714192221315217),(33,12765709902292852490266),(34,33853612676368513775452206),(38,1843293),(39,284755831075894770665110487071),(40,27808651527870649867649046),(43,873801694353547418),(54,7084234334676256817183),(55,1523798),(56,163421989087055435124835434502),(57,842260551761535090),(58,1187979),(60,86),(65,788217355763310706),(68,36572035410387666330664985),(73,704545),(76,9530392666),(80,8892204438073652748433),(82,1135039062660833455),(83,846853145309220565352855535686),(84,282270278373146871828672757766),(85,132506252042392),(86,72846340947973834647601346),(93,8043627195683057156239),(94,120960977551507),(98,1139540460647653546),(99,10604445719),(102,138554573078747),(104,716156463526002802),(108,117570471175457090184601610),(109,309521583664748077784295014425),(112,19647258430245742634549270),(117,10604445847),(118,87421376118918),(119,1026919683100868776),(120,86871821705350),(128,933921),(129,96768768565387),(133,106115422920879),(134,30225064158939170161885194),(139,8892380088356604084399),(144,123615100291544634567647238),(147,1777718),(148,123158188392481),(149,9334921799391759401113),(152,58035339212000923692712049),(153,120407194738827),(159,119859250970779),(160,120409610993822),(175,6936818032266620067982),(195,113643491624268673533354039),(196,80273610948643),(198,33853797089752859659304994),(199,12550758446),(200,3186787),(201,8412526042313250930856),(202,873792345753075846),(203,7158142941151282643090),(204,124804368777350),(207,34712057819312087065511462699363766470859855093794),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(216,36574249186331140179812377),(218,1085489020795371696),(220,1324083581899038726),(221,1324087979945549830),(223,139104395665589),(224,95668787273862),(229,9335156015711991300290),(239,128102769434758),(241,139104395993282),(242,1693477163070554168),(243,96218878451854),(245,72846488039983529633185824),(250,837765199746654346),(252,11585046203638290464813),(254,33853944681724795848818722),(255,1026926830530494635),(256,851282595832750239),(257,124258371403944),(260,554634920996343333100349292573),(261,9334921798841533825192),(273,14698561690),(283,106114617548942),(284,859166961513258265664530341919),(296,16174620817),(305,12483723443),(306,842260551560224913),(314,134702725243050),(315,139104060121269),(318,139104395993293),(319,11745353878),(320,13557440685),(327,58639802121807689665331338),(331,1139543209292456105),(333,11806479223652350337056),(338,2028399433919380983149711151349784),(342,134702792384664),(345,12953452601),(347,16980517033),(352,564558995484809328130700501135),(361,16980516913),(365,20771215915288153484462613428554760226),(366,8892312527760626819165),(380,13557293201),(381,11806461178467179749408),(397,120410080493714),(401,14794739153262386675778),(407,15906595021),(416,4362543132),(420,11745353782),(422,9335137974372024025232),(423,916151799441246122774821748752),(425,125359158403214),(426,132506990493897),(427,131957033541800),(429,299616249518986732075724759071),(431,8892357570908625789103),(432,1026941125792383118),(434,132505849667754),(438,16174882982),(441,52178486817342868605389232924977979442),(443,188022327369750),(444,139104395583657),(445,124259512303790),(446,14698078355),(447,1302667),(448,2398324453952106733582),(451,124808127111310),(454,14315123814493300736017),(463,96768433111086),(464,1135026960918650973),(465,12470512453668838203410),(467,16980123821),(472,517249969341432039186687935647780430217282),(475,8412728728487684751513),(476,1026941126128009410),(478,1026944421843902609),(480,124258371461295),(496,9298239983175605805170),(498,8412728726838417309849),(499,12802558334100885135386),(500,1855604549021794336),(501,15101132952),(505,12765583798203610259485),(508,11843327642267988451354),(509,1425454),(510,5239285192883954139162),(517,57123921881760154756759566),(518,62476231120297846563851675032787419202),(519,13651153631026661310546),(521,122408351372412926619615298),(522,981890282486972449),(524,7650664471),(525,1026944424797028505),(532,138553499295962),(533,1794246),(534,138553297944777),(535,9298167939876360110234),(537,6899798441129537486962),(545,2900067),(548,33853944681719847509622818),(549,24832065637),(556,125359426871438),(558,1288116362497679374),(570,131957033337000),(573,34760011924706101771714630),(574,7452876464028297412630),(582,13651113095329869389874),(587,1008926175781429306),(588,869293696008462390),(589,139104395690157),(590,103366643884202),(592,26106265646),(596,102816082509885),(599,103371201069098900751310918),(601,132506721984685),(604,1085495068377850032),(612,29319808829438023770046493),(615,105565598990393),(616,13724936101522781667380),(618,43221496398194943306489878),(631,34457632877825556996153370),(633,788217356300263559),(634,13288988811),(638,9298023807094487400602),(640,26296202859679909463449626),(641,14698143883),(642,14499438098204019736582),(643,14315123789751604543522),(644,14942159955973048975366),(645,14020088496554242416693),(646,15089887040847405711394),(647,96218677321867),(648,842268248410013742),(649,3514655),(650,3547451),(652,1135030262003892257),(654,3350805),(655,3449113),(656,3547417),(657,98967590600732),(658,3416349),(659,12987052816778924843040),(661,3383583),(664,123158187999289),(665,3547423),(666,14499591230488700059682),(667,4612122915974116999197),(668,4471816694674765146555282767249191843557294112),(669,14499591248083033849922),(670,26576027694),(671,96217939001483),(672,1751925546499235846),(675,3350823),(676,16175136973),(678,132506252230832),(679,3383599),(680,309519770017737215563647942678),(681,68312426362018359441178758),(683,12886147129),(684,3383607),(686,121508115734677),(688,3547447),(689,8855419042361449373723),(691,3383611),(692,3416379),(694,11437499272096353927190),(696,14020088512500852293692),(697,80273610948675),(702,3547457),(703,3187043),(705,26307592238),(706,12765583798204147130397),(707,14942313105852063088706),(708,15052993570294320398402),(710,47756776128791258840956954),(711,1859786),(712,125359426363537),(713,36574286124867380379582496),(714,1008911880251637793),(715,3187027),(716,3383639),(718,284755528881373903497283764246),(719,3514711),(721,3383643),(722,1292583126337929242),(724,3514715),(726,711649014735487006),(730,3514721),(731,106114684625049),(733,3252579),(734,80273610948722),(735,1080944184179867760),(739,1062977618721693866),(743,7017961338679986579646068434395163),(744,864777997994369054),(746,16980517091),(747,80273610948728),(749,27808651491857247890653213),(750,11585118278274758623261),(751,132504641462417),(752,3416435),(753,3449203),(758,837768498281513018),(761,1237127),(762,11806208973589243494429),(764,76472601740338977031045266),(765,27808651527870649867649038),(767,3416445),(768,4464634531228745654297),(771,3383667),(773,711630867893854236),(776,86441553801710807428620317),(777,106114214731921),(781,95668787273871),(792,5608467799828595482657),(799,14161445043),(809,1163339),(826,9335079445721964363929),(827,869298644481982494),(842,1026942225639629000),(843,9335137994166119268546),(845,80273610948662),(847,14698274961),(849,864771402066083904),(850,445875056015392774),(851,4464621020978478514208),(852,72846488039968136470396960),(853,916141521358084541188770512926),(854,916113412467674390415538610231),(856,981864992377716826),(858,1008886590141939808),(860,113652309244507547402698824),(862,15034163405),(864,119859250946183),(866,1135006073687965820),(867,106115490029721),(868,12765556771658043711519),(869,16174817453),(871,37783396492986988307603485),(872,102816283836462),(873,2332704912893443004169322554933273),(875,37781108803955435071840278),(876,16980222122),(877,16980517040),(879,2332717292596215017449750878502944),(880,1794249),(885,132502896591017),(897,1008908579233275962),(907,103371201222221288081719318),(911,125906967576609),(917,12654984380961251581974),(922,1139543211641413819),(930,1008859099196514331),(932,711652312061845537),(933,1080970025991839888),(937,37781108803954885181751310),(946,1008905284121591904),(957,9334921798840996798588),(964,2629919),(966,29319808829440772280672285),(967,10551947470165694996502),(968,6420237140058287759494),(969,13557424273),(970,19647110820264355939139598),(971,3449209),(972,3088705),(973,15168037003),(975,8264979067335235330075),(976,26599578134303431016497166),(977,68916815340722098231640222),(978,2892063),(979,1139543212178178193),(980,1080950781651984414),(982,1933507),(983,1654855),(984,13557260427),(985,1679502),(986,102816082608270),(987,1080983764853334109),(988,86441553801713007995387935),(989,1163335),(990,10552325818719385870350),(991,102816082632846),(992,1013431425616298014),(993,13288857745),(994,10671562887),(995,10551947470165694996494),(996,104576326557677776622018591),(997,11437526296992653131814),(998,11806479192865622130736),(999,916151799441142539984130727986),(1000,2629947),(1001,215509111463942),(1002,16926990841650492131688462),(1003,8154325639884241059904),(1004,16980517096),(1006,16980386011),(1007,19647258394216945615552526),(1008,542278793642921171429886263318),(1009,15101141145),(1010,309521584070576447957808676896),(1011,11745353882),(1012,80273610948694),(1013,14764736566),(1014,299610809352780439751368302624),(1015,3449143),(1016,160949132097927575430135726094),(1017,37782916774043986778521632),(1018,309521584070549411513952895005),(1019,564567458592812495182448738452),(1020,8338910209402127761454),(1021,2580767),(1022,37783211917454912755327005),(1023,10671538321),(1024,1139536065151385753),(1025,9335079445721964413122),(1027,1139534415413846106),(1028,87421241475118),(1029,26297162157928485549760526),(1031,1445686270402805782),(1032,8892357563211104788655),(1033,16926990787607296603275286),(1034,16980418780),(1035,3449175),(1036,1292580927314640918),(1037,26599578080260235488083990),(1038,309521584070549423609117614102),(1040,1292563332980850710),(1041,139101174358189),(1042,1008911880251703329),(1043,9335079443522806939842),(1044,15033114678),(1045,2434136759790973803798492227059736),(1046,1080987066072694873),(1047,10671571083),(1048,9298167939323516395550),(1049,5866762749257175728218),(1050,96768768688287),(1051,14315123807345938333762),(1052,710635919714376543991970873366),(1053,16980418748),(1054,138554572242991),(1055,1621353595046060072),(1056,87421510426771),(1057,102815008759955),(1058,29319845722916825407553568),(1059,986391133402873998),(1060,102816149790886),(1061,842269348257251467),(1063,96217939001494),(1064,1008901984243531809),(1065,12618469225971206258775),(1066,98967590600818),(1067,981834199004864529),(1068,284753715308100463677694885914),(1069,3416411),(1070,2842967),(1071,1544785255830536218),(1072,12765664863547799822362),(1073,79169199742992),(1074,1026944424327315654),(1075,138542827675707),(1076,102262232326205),(1077,132502896615590),(1078,87421443252359),(1079,1008926169741123611),(1080,11806564761258609205280),(1081,129753781854347),(1082,1843254),(1083,138553499271261),(1084,12618090910408166268950),(1085,1163399),(1086,139104059367485),(1087,11806208971939372072977),(1088,287236849089221411937397956634),(1089,3039553),(1090,195),(1091,11585253399457786454071),(1092,37783211921949166198521888),(1093,12765561280206010277917),(1094,3039543),(1095,129757540212911),(1096,39881261723601134788936035002602487830),(1097,102816753819802),(1098,13557424263),(1099,1080969475833340048),(1100,596758430023459518457370312736),(1101,60149335686491133622616095),(1102,1134993975368638494),(1104,2535585955985303265378411156332566),(1105,55616786497414924738887814),(1106,13651153631026661179442),(1107,8265127720761850642528),(1108,83567246254135),(1109,19647258443765338347929626),(1110,13557424287),(1111,309521584070553912365539541018),(1112,10671538311),(1113,15167873163),(1114,14698463374),(1115,1794190),(1116,106390084357094681826557981),(1117,139104396001450),(1118,102816149790862),(1119,8458391268877788209022059355234330),(1120,139104597450972),(1121,837738256677969978),(1122,13651108582383788974135),(1123,837765199746654367),(1124,1080983764852793371),(1125,309519768837001462063827255318),(1126,103915594293390),(1127,96218677321870),(1128,11585073225236054728730),(1129,16175169737),(1130,131949046538257),(1131,1022428178638299278),(1132,11621863147636018077725),(1133,1819479540909793286),(1134,1693488158186602552),(1135,96218408804491),(1136,124255954870343),(1137,1139544860908855483),(1138,86742825904327641916506138),(1139,8412728729038447247554),(1140,864759852227338299),(1141,72846045642420674144436257),(1142,3579439765654531617179110517549393493321203744),(1143,123708548309137),(1144,13872496542762007986201),(1145,113643639274792352479641625),(1147,111063963394207),(1148,12953493680),(1149,8855306453474438480016),(1150,106115490021528),(1151,12617969311017995788313),(1153,11745353875),(1154,206716307021912),(1155,786486),(1157,1139544861244612796),(1158,783705503623798799),(1159,119852807479319),(1160,96768768655505),(1161,215421213946507966182341214239),(1162,11806479192865420607517),(1163,986391685037965471),(1164,1139543212044009646),(1165,16174096433),(1166,13490315423),(1167,86871620321313),(1168,1269899),(1169,103366643802266),(1170,12953452605),(1171,16926990841650492131721238),(1172,26599578080272879938953242),(1173,11677868086),(1174,34760233285634986286137366),(1175,14698029195),(1176,16107110447),(1177,109411608748178),(1179,16174817449),(1180,1302663),(1181,1843289),(1182,15101296729),(1183,1544764912113598486),(1184,309521584070535900715876286496),(1185,10551929453568162258970),(1186,15101288653),(1187,123152886054929),(1188,11437373169657520209951),(1189,53332555817014),(1190,16980517089),(1191,240186664156269352916145717279),(1192,1843413),(1193,1967609152768158539089066319929359),(1194,2454456317570733495200563524288544),(1195,981886976972283931),(1196,1974477),(1197,111063963394187),(1198,19647221536757595215470614),(1199,16174678189),(1200,810742502202146832),(1201,309521584070549411513952870417),(1202,139100771688618),(1203,1135039062661095628),(1204,15237528569424879747159),(1206,1080950779504238625),(1207,13318999627365622546498),(1208,36573216146123571549315086),(1209,16980074669),(1210,7626953570371634206016490371997718),(1211,4381495706021261461097490666356870),(1212,1017933924792647818),(1214,9334903784443024310386),(1215,12765709898993713274909),(1216,139104395952309),(1217,102816284008602),(1218,139104060408025),(1219,11806353092076122865689),(1220,132504104698001),(1221,1666526483470770226),(1222,132506721984657),(1223,96768768688297),(1224,27808651550416138681237526),(1225,132504104665233),(1226,12685041810),(1227,102815746965650),(1228,107212988088353),(1229,11585406521845049909274),(1230,909836537881247886),(1231,11745443975),(1232,106115422855322),(1233,111829881506892948957519927),(1234,11806479192865622130720),(1235,11806479192865622065184),(1236,87421510402183),(1237,103366643843242),(1238,16980516969),(1239,7084346957107501006992),(1242,124806650757288),(1243,1679558),(1244,614471),(1245,10671571089),(1246,114859759342597481028821024),(1247,139104597057709),(1248,13909362996117792030807),(1249,105563720646689),(1250,1851531),(1251,139104395985113),(1252,1654985),(1253,1008893188150403103),(1254,103366643761299),(1255,1022573837773095336522956595222),(1256,123160135155913),(1257,10551929453568162258958),(1258,117269494144196338226946082),(1259,37781330205425513064038426),(1260,13758750865),(1261,102816485294234),(1262,869296444452053046),(1263,1008911880251441185),(1264,105563719933982),(1265,86871083065377),(1266,139104395698349),(1267,842269348257185927),(1268,1135012671898673324),(1269,1135012671898673329),(1270,873796744135131270),(1271,105563720261665),(1272,131954281152569),(1273,788217355763269766),(1275,981890278393356352),(1276,1414224301640867890),(1277,111829918476942290041921591),(1278,11437499272096421175334),(1279,37783211921949165929889821),(1280,129757943210096),(1281,837722860897443871),(1282,10201784459),(1283,67705712652168439335567456),(1285,12617969311018801094687),(1286,1139534415481356435),(1288,96718677800160054364004384),(1289,10551803340134145040398),(1290,131954280759343),(1291,26296202859679909463449614),(1292,797233348962942992),(1293,1139535513248047272),(1295,120407194804371),(1296,36574286205931623916429337),(1297,810742502202261534),(1298,138550947881021),(1299,864790096045736000),(1300,36574286124867380446691360),(1301,58035339139943329654644769),(1302,986399381686542483),(1303,102816753819818),(1304,101716571013289),(1305,842269349196808334),(1306,8264857502583775559738),(1307,981886983951605787),(1308,981868288160776281),(1309,2535600816706162261670368614023197),(1310,10551974491763392094230),(1311,9335065932722649694272),(1312,138553095626845),(1313,1134986279055695888),(1314,1139534415615557660),(1315,138553566380184),(1316,15100256345),(1317,139101174407321),(1318,132506319184045),(1319,139104597450940),(1320,139104597450813),(1321,9335065932722649645114),(1322,131951998918686),(1323,1139541008456212510),(1324,103366643630126),(1325,83568857112630),(1326,123155503587415),(1327,15033630809),(1329,1026944423790395545),(1330,711652309981650974),(1331,91819892392071),(1333,864744459064320025),(1335,76471679385112646035685406),(1337,96217066496030),(1338,284754017687192385712879280150),(1339,37783396492986988307562525),(1340,98967590600824),(1341,12618581872587074895894),(1342,1008911879848075288),(1343,1794183),(1344,123155906691105),(1345,981871590588473482),(1346,68915893012529460567990440),(1347,15906422955),(1348,1008859097451470873),(1350,1135039055613829232),(1351,554644893711891847116704972826),(1352,68727329415222),(1353,8043694750228364476574),(1354,873801694353686703),(1356,103367622207080622914215958),(1357,124826055505240290765250582),(1358,1693419987928809528),(1359,106114617524393),(1360,106115422871721),(1361,11437499272096421175318),(1362,106115422855313),(1363,8375664084311025746090),(1364,6641602578040524382241),(1365,846779546028318867),(1366,131956428505135),(1368,1974501),(1369,3039519),(1370,4612095886679368613917),(1373,83566574952471),(1374,11437373169657520111647),(1375,5387097863744826122273),(1376,83572548182049),(1378,10552375329722481238038),(1380,1008893188151312417),(1382,94911671369464737698267180),(1383,5111707018198229804405542395174944),(1384,106115489980561),(1385,139101174341777),(1386,981883686357368922),(1388,1324083581899038743),(1389,123617129618052973334986786),(1390,1794063),(1391,86871619936289),(1392,139104395731113),(1394,1187975),(1396,96768768688267),(1397,14765744275),(1399,16107061295),(1400,102460152853917130836795426),(1402,138546518958173),(1403,16174915754),(1405,96217938968603),(1407,14698274975),(1409,1080947480969617441),(1410,85221950144632),(1411,1540309143792574486),(1412,284753715345052498618726211606),(1413,1794119),(1414,708167595791243854139286085654),(1416,83569393999900),(1417,96767694741644),(1418,1135026961186775067),(1419,1414224295265525810),(1421,1080950782188978209),(1422,869298644482064504),(1423,869298644482064498),(1424,22951780374),(1426,130303873343647),(1427,8117553791810533376114),(1428,1135030259722166361),(1429,12987070831177367224352),(1432,37783396492999085485940824),(1433,1425521),(1434,11584825526706189361181),(1439,14697603155),(1440,131956428636249),(1441,123157785288762),(1442,106114617516185),(1443,119857371111451),(1444,9298239983722609852550),(1445,284755528844466903997535723542),(1446,5387070839945555353633),(1447,842260551895662712),(1448,3357703786016605945871),(1449,2535600816706162261670369016897568),(1450,1135012665723953216),(1451,309521584070576447957741568032),(1452,5111642625669555764237300981522464),(1453,13288988817),(1454,14698004615),(1456,83572547919905),(1458,8855121781696299016225),(1459,309521584070553915114117136413),(1460,918814048107184264),(1461,8855279415932480438384),(1462,1044959371652685959),(1464,27808651527885493341773846),(1465,105563720712225),(1469,123158188507169),(1471,9334921792242651897884),(1472,1441235448004739104),(1473,103915459846280),(1476,7121276472952225996914),(1479,11677876337),(1482,13288857646),(1484,13557293102),(1487,284752505349182113926925770778),(1488,1400667868462891030),(1489,12765664862997775466522),(1490,8855274888140710928435),(1491,225331384312115152915699851293),(1492,93469629595694),(1493,864774697177841687),(1494,83570937487383),(1495,27506087995559712257204238),(1496,96721223748140275230769184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc1bd845f0855 0x140c2de402b8056 0x1e0a01bc7c5143e 0x1d3a02fc74f07ae) (w 0x165c1908347014e 0x8c41378507031a 0x261c27084e3045e 0x15f42cc87970602)) (q (w 0x1aec2dc85af0b66 0xfb40c286dd0ee6 0xf8c01587230542 0x29fc5934061971e) (w 0x10d4201809b86ce 0x1c8c0c2892f00c2 0x1e0c32483e30056 0x29e1f1878280c3))) (q (q (w 0x27c06440df8c92 0xd4426580fb01fa 0x138428d8915031a 0x26f429c82a101b6) (w 0x8bc36d87850f06 0x1b743b986bb045a 0x14842be84a30eba 0x1e5c2d885ff0b72)) (q (w 0x1c8c0c284350b66 0xa843c140db8056 0x15f406d83010297 0x1c8c0c284350b72) (w 0x26043d340db8056 0x36c20184090f0a 0x1b74577875d0eea 0x1860308649014e)))) (q (q (q (w 0x29e015814b0e45 0x138c1d9896f107d 0x16d421a878309c2 0x21fc2bc857b0f2e) (w 0xe441ca80df014e 0x19240c287730e76 0x184313802b0e46 0x14dc26840db8dba)) (q (w 0x161c28e85eb0192 0xed404f84e10b12 0x10d407d80fd0f06 0x1cec1c8839501be) (w 0x1e5c01a819d0ee6 0x15ec2da85790a3e 0xa740c2862710fe 0x1b74324806101b6))) (q (q (w 0x1d3a01ac02b0e46 0x19b2030c64907ba 0xcdc47f409f85be 0x163a064c4670dee) (w 0x16643a780c908ee 0x12dc0e786a90aea 0x15e43cb84e308d2 0x1c8c324818110fe)) (q (w 0x1e0c03086dd0056 0x11a424984b704aa 0x1e0c03084e30d52 0x1b7443f85790f2e) (w 0x1c8c32486270302 0x2bbc32480a70056 0xe0437b40618dba 0x10f421d835300ce))))) (q (q (q (q (w 0x1dd42c8868f0e46 0x1da4030802b0c92 0x1cf42a64061806a 0x18411680350ed2) (w 0x6d201ac6dd15de 0x18621d843d0082 0x76422b89af0901 0x1a5443280ad0922)) (q (w 0x1f8c4a883e5036a 0x1df40158061087a 0x1cf401a86dd093e 0x81c12a40a78eea) (w 0xd8c25a838308e6 0x10dc1f284910a92 0x127c3be8061014e 0xac36e873d0eea))) (q (q (w 0xeac1d140a7806a 0xf5c1e585271656 0x15d42d7829b15e2 0x1e14297852b102e) (w 0x106436d81530f06 0x1dcc35d822d042e 0xac39181010ed2 0x2b942de874f013a)) (q (w 0x2e3c3be86dd00ea 0x26c3ae409d814e 0x4042938b2b0806 0x26e053876907ae) (w 0x15f418082950ded 0x1c8c080809b0b72 0x32603a874f0056 0x215414580cb020d)))) (q (q (q (w 0x271c247824b0d52 0x3243c286db056e 0xf5c01587230202 0x16f43a787690f06) (w 0xd4053807515ca 0xa544a987948193 0x1e0c06480cf0dee 0x1da436e874f013a)) (q (w 0x29c01587230202 0x10ba04ecb8f0efa 0xd942418921091e 0xd9c53f87910122) (w 0x1da41cb877d116e 0x274313814d014e 0x32e4f2849a8193 0xf5c3a740db869a))) (q (q (w 0x189c1198769108a 0x1c8c0538101013a 0x102404f86dd0056 0x1d743b480db0f0a) (w 0x32424f877d0f06 0x1b7439180a7013a 0x27c391409d8056 0x26c3a740c98056)) (q (w 0x274347837f0f06 0x32417f857b0b6a 0x26e01587230202 0x27434780370069) (w 0x2ad403f8652806f 0x189c039870d0426 0xdc3ae809b0466 0xac39186dd0cda)))))) (q (q (q (q (q (w 0xde04e868f006a 0x1df401b82d30f09 0x1bda04dc6dd093e 0x1d3c2348783030e) (w 0xbfc2bc87970fb2 0x1b7424f877d0136 0xac39181010ed2 0x26e01b8785014e)) (q (w 0x1c8c039c07310d1 0x27434780350056 0x36c46a40358136 0xdc3c280350c4e) (w 0xae01580a70ed2 0x2d1418388231711 0x20043b440358056 0x189c39e8775072e))) (q (q (w 0xd439180730efa 0x279c2de40358596 0xac491812d0106 0xbc592822a806f) (w 0x240c01580830b7a 0xab427d827f0056 0xdc4348723060e 0xd601a82cb0056)) (q (w 0x237c29f84611165 0x2a201ac02b006a 0x21ea00bc017056a 0x1e3c3ae4037811a) (w 0x43c49182230e1a 0x38c50589430732 0x166437b80738056 0x10342fb85ef0a66)))) (q (q (q (w 0xcd43a783a907ae 0x2044ec838b0676 0xe4c1c784ab0c4e 0x1cf43ba873b072e) (w 0x1e0c08084e50596 0x5a04dc02b0efa 0x3ec142804704da 0x158422e894301f2)) (q (w 0x40439d85330a42 0x5e34786f701c6 0xa1c2f480190a81 0x147c3f784d101f6) (w 0x14bc236826f075a 0x282c1e684e309c2 0x5c2d085f700e6 0xac10783dd0532))) (q (q (w 0x1bdc07181010596 0x200432440178d1e 0x26c3b4874f002e 0x139439e87750f06) (w 0x5e01a868f0efa 0xac0f7800b132d 0x1ed4231895a8033 0xd6459805d00aa)) (q (w 0x1ed2039c2ff0e45 0x260a017c02f0052 0x1cf42de89ed016a 0x64017c02b005e) (w 0x66015802f006a 0x1d3a017c1f10055 0x19c4c1825b142e 0xbe017802b0456))))) (q (q (q (q (w 0x26201ac4611499 0x90c039409b8236 0xf7447f4073845a 0x29e0f88274813b) (w 0x1a3a054c2eb12f9 0xac033808f02a2 0x1dd421d8459016b 0x32615e856f0a26)) (q (w 0x32606482d90cd9 0x3ee12188d51431 0xbdc06487690056 0x233428980b481fb) (w 0x23e415e82f30ade 0xac433682d90612 0x3f607e802b09ca 0x11220a5c4ad0ef9))) (q (q (w 0x26f4278836f03f6 0xbf40e480430812 0x2d40a584a30132 0x144c2d485750bfa) (w 0xb4415e856f0ace 0x1da407e872313ae 0xaa021c6bb0192 0x15d436d807380e6)) (q (w 0x10c3c282bd0ace 0x90c43487228193 0xac401580c90db6 0x1c8a064c0430f0a) (w 0x253a07dc02b01f6 0x269438640fd852a 0x404015873d1762 0xa7c3c1414b852a)))) (q (q (q (w 0x2444232838a831b 0xac1cb86270102 0xe5c5ad8626833b 0x19c3de41b58056) (w 0x21a417f41c98056 0xfcc2d5857d01f6 0x22b41ae83670eba 0xac411681010056)) (q (w 0x20c0ae40fb8cda 0x10ca0edc12d0107 0x212c0f8884f133e 0x1c320f7c02b0032) (w 0x2a7207dc1ef01f6 0x1e0c2b582990f2e 0x37c00b86f7057a 0x10c06487850efa))) (q (q (w 0x7c4386866d0136 0x20d40f086490202 0x10e07d802b011e 0x9fa04dc0350449) (w 0xac07d810301a2 0x7cc06840c98086 0x3ec0158835109e 0x112021c0c90086)) (q (w 0xd0c0ce83750756 0x16bc1e683cb0a4e 0x1cec297852b102e 0x404015820f0ee6) (w 0x22d43ae40458e9e 0x22f4232870d024a 0x250c0a980670452 0x1e0c37b80e3008a))))))) (q (q (q (q (q (q (w 0x404015805f0e9e 0x19b2022c0430d1e 0x63416d40c98222 0x1aec20189810f0a) (w 0x8fc42a87730e76 0x90c39183010476 0xe540808073045a 0x11401582450c4e)) (q (w 0x1c8c0c6830081a3 0x8b4080802b0486 0x136c27540df808a 0x3ee3b9873b0762) (w 0x123c27d80a710d1 0x7f407d8785014f 0xe44068843501be 0x1cc18082cb072a))) (q (q (w 0x14ac2ff85750b5e 0x40435d81510a5a 0x128c11680430d1e 0x91431382430e46) (w 0x8ec11f885504ce 0x1c8a068c0450056 0x8fc42a8243014e 0xb2c022802b0476)) (q (w 0x29c04f8784814f 0x90c391810100e6 0x41a039c0450056 0x105c06fc1490186) (w 0x1c8c04f81010cda 0x149414583d10486 0x3d432480cf0aee 0x1cc2ba852b029e)))) (q (q (q (w 0x1a3c08080450056 0x100c06f409f8086 0x1e144c080a70cda 0x33c07a8649013e) (w 0x15dc2958525029e 0x215408080730aea 0x10c347823b047e 0xa2c1e880450056)) (q (w 0x3641ef838c813f 0x14ac0a786f70f06 0x1aec04f83010aea 0x8b408087730e76) (w 0x34403482430e46 0x11401582450c4e 0x262034c0430d1e 0x1ca04cc1011656))) (q (q (w 0x1ce04c85b90afa 0x260405384031089 0x19c03480730f0a 0x8ec391885501a2) (w 0x4040158243047e 0x1d3a034c045045a 0x4040da833709de 0x1a43be80430d1e)) (q (w 0xd9c140405f80be 0x248c38681250eba 0x10c347802b040a 0x1a602f810f008a) (w 0x1ce02184190d1d 0x8f43df84d50e45 0xb24165827310aa 0x40401581f11246))))) (q (q (q (q (w 0x11411680430d1e 0x1cc034805f021e 0x114064870c808b 0x10e02f80430d1e) (w 0x1162978817160d 0xcdc34781250b19 0x4041b189b7115a 0x25143ae870d0056)) (q (w 0xf4402187690e9e 0x10c21e876880bf 0x1a3a02fc05f00d3 0xfb45234073811e) (w 0x1da439e877507ca 0x1a602f80690086 0xee01d812500e5 0x1d7439e87750771))) (q (q (w 0x10c3b48069087a 0xec015405f80be 0x3b43dd858c8077 0x1dd439e88010202) (w 0x1a602187690e9e 0xe6409f80c30181 0x14044b880f904b6 0x1a3c07585bd0a3e)) (q (w 0x23c04386270a5e 0x1a40338081016a 0x19241ee80d70532 0x40439e87751002) (w 0x10c3b486f70e9e 0xdc01d83ed0056 0x17c3c1870d0056 0x271422f895a8077)))) (q (q (q (w 0xdc1b38a0d0b7a 0xac02f803b0eba 0x1c8a01dc0430ed2 0x38c4e687df05d2) (w 0x19c116868f0b7a 0x1ed442488f712b6 0x4041e0846108be 0x1bdc01581f10e9e)) (q (w 0x4c4017868e8087 0x1efc391808f052a 0x273405482e9037a 0xdc021836b0b7a) (w 0x1bdc00b81f10202 0x1df401587830076 0x15d429581c8802f 0x1e0c230814b0f6a))) (q (q (w 0x1c8c05287850e9e 0xec015801707c2 0x20c34740178dee 0x96c39182950a02) (w 0xb0c4e68243021e 0x40439e8a951246 0xbe01581f10032 0x43c4a181db0d1d)) (q (w 0x6600c81010056 0x276c42a88110135 0x15d429580191306 0x2c7c3c287230296) (w 0x1e0c37b802f0152 0xac3ba81f10dd6 0x293a00bc0170e9e 0x5c01d40198396)))))) (q (q (q (q (q (w 0xae08d865a802f 0xbe0a381450ae1 0xdca01dc49f0c65 0x10e12e85610a2a) (w 0x20da02fc63d03c5 0xae2034c405080e 0x1ce12e89fd0422 0x2624568803b0c8d)) (q (w 0x8f4085820a8077 0xc140f8849c8107 0x2592041c2e90106 0x1bd2041c08303d2) (w 0x82a04cc64701ae 0x263418281dd037e 0x1f8204dc2e904a6 0x2d2c376813506ce))) (q (q (w 0x1e452d8657002e 0x1bd42018734813f 0x14ac2d78397086a 0x27c33c890d02a6) (w 0x296c04186150306 0x1bd204fc63500f2 0x27c04d80a79256 0x29a04dc08312e6)) (q (w 0x1bbc374808303c6 0x6fc3a5409b8136 0x1ffc174830711fa 0x26e04d80cf018e) (w 0x13144e783e911c5 0x19041ee875e813f 0x2a61e683cf073a 0x2d632180d714f5)))) (q (q (q (w 0x1d9c04c87b71121 0x32624f86d48187 0x11a421a84e30ed5 0x6cc23387970b5e) (w 0x204c19b852f0a56 0x3464e589291286 0x193c0bc809f1451 0x34431786910d0e)) (q (w 0x26c03c8917018e 0x43c00b82710516 0x9dc517889308f2 0x297c13c88e30806) (w 0x27e174830711fa 0x1dc0ae893316d9 0x109c23a8327032a 0x23ec0ea812d13a2))) (q (q (w 0x11e424a88e3037e 0x9e4449805b0612 0xc1c47e8277145e 0x34452b407785d2) (w 0x297c04f8077018e 0xa2c1fd809b00f2 0x224c0418479021e 0x238c2018277145e)) (q (w 0xba418388fd04f2 0x200c19d846680ef 0x17e400180130382 0x224c23c82711076) (w 0x242c4718277145e 0xc240ea835704f2 0xba418388fd037e 0x652001c0770106))))) (q (q (q (q (w 0x26e18b8803067a 0x119c30d8a670381 0xd5c001812d0136 0x16c471847900ee) (w 0x6fc13c889304ee 0xc2447e8a2f03aa 0x20c174883b060e 0xba44b9812b0007)) (q (w 0x1de41c814e80b7 0x12da041c24f0b6d 0xef4314409b822e 0x59c0b1864b0ed6) (w 0x27e337877902c2 0x3465d1835d08f9 0x14b442d8017073a 0x1d4437c80e31286))) (q (q (w 0x4dc348875f013e 0x2c1206cc10f025a 0xcc5a740df933e 0x3640a7869114e6) (w 0x54c3484033821e 0x260a075c067011e 0x9cc2ba852b0066 0x23341168a7905fe)) (q (w 0x2c7439282cb044e 0xa2412d82c88067 0x1fbc11682250366 0x1a4429780d90fbe) (w 0x23c04680eb0bae 0x1be40198067010e 0x248c58e87250596 0x37e06c80de8067)))) (q (q (q (w 0x12a43ef40338066 0x1c940b7822d00ce 0x1de406c82250582 0x1a44287808d0bae) (w 0x233c0408629011e 0x3d6071875081d7 0x23c34880eb0df2 0xca075c1bd119e)) (q (w 0x213c348809f01ea 0x36416489ed0df2 0x3ac3a080050016 0x2ba404681a28067) (w 0xb1c53c8205119a 0xcc075874113b6 0x3660f8803381be 0x37e5b9871f0835))) (q (q (w 0x3ae3f187c10875 0x5344e540f596e6 0x3ee1e883ca81f3 0x406306816b0c11) (w 0x4040c0816f0c5d 0x26e121809a8203 0x4a2081c8630c31 0xa545b3410780fe)) (q (w 0x45e46c85dc8217 0x4ae2ba85591545 0x4c63aa83d70ebd 0x4fe1e884371059) (w 0x5163b585850cdd 0x1af20a3c82102a9 0x4cc34d4149884a 0x18d430a886d143e)))))))) (q (q (q (q (q (q (q (w 0x5e432b41338cf2 0x12620a5c635120e 0x2774185830705de 0x19d4377415195a6) (w 0x1bcc0a8861502fa 0x1bba0b7c14b0dd2 0x1ba4379817f1002 0x60c0b786e48307)) (q (w 0x1b920a5c6570296 0x54632b818302a2 0x195c0b7c1790fd5 0x5460a886350296) (w 0x185432b817d0fd5 0x10fa0a5c14b02a2 0x9040534151824e 0x2c4a053c30b1326))) (q (q (w 0xaa44ee849900c6 0x18540b38679014e 0x1bbc0bc863502fa 0x1ffa031c65702a2) (w 0xc244ee8b8301fe 0x277405340ff8616 0x18d2053c0ff048e 0x29e32b80a702de)) (q (w 0x3fe31a83b70ddd 0x29c30a817502fa 0x18c32b86e90de6 0x5840b380fe814f) (w 0x1bcc03180a70cf2 0x4ca031c6570dd2 0x10a40bc817d02ce 0x195c031814b0dde)))) (q (q (q (w 0x241a031c127087a 0x195c03186e502fe 0x240bd801480c7 0x109419a8a3f148a) (w 0x197c0bb863c802b 0x1e3433d40a78e2a 0x196438287070e06 0xac38c40ff80f2)) (q (w 0x4ce3a287548057 0x546337811b0ebd 0xa0a0b7c48b09e1 0x26220c1c28515b2) (w 0xaac008418d85de 0x67600987f70552 0x2dec54082530db5 0x19641ad866e836b))) (q (q (w 0x29d432041bf8cc6 0xf440df81610c6e 0x272c0a58abb087a 0x5345b9805b0126) (w 0x5344e5841d0806 0x6fe01b89f282c3 0x191c24f891d07f5 0x72e2ef83fa8393)) (q (w 0x1c6a0eac1851511 0x75653e81d514d6 0x28fc0ba88ef0c31 0x7545b9865b0c72) (w 0x2814029815683b7 0x55e03f8b69012a 0x5de32281770cd1 0x2da404a805302b5))))) (q (q (q (q (w 0x2dcc21e835900fe 0x5dc4018b6103aa 0x29c0ea842503b6 0x10f41ac815680a7) (w 0x29e21280959006 0x35c36980f714e9 0x17b404980f78236 0x6a432286690416)) (q (w 0x2b4c0a58403035e 0xc6417c415780a6 0x252053c157014e 0x107405387590e5e) (w 0x5d43204095884a 0x185a053c61f0cc6 0x52c049805b01ee 0x29c029840302ea))) (q (q (w 0xa643374157883a 0x167c54c866e82ef 0x19640bb8aa30abe 0x55c049805b01ae) (w 0x25405380530296 0x17c0e44095883a 0x254322863d1006 0x16c07b867a80bf)) (q (w 0x18bc342864f0126 0x584201841d00be 0x1a1a02fc0530296 0x127c428409595be) (w 0x6345688b03014f 0xf4554415785de 0x5e432f815702c3 0x17c569832b0652)))) (q (q (q (w 0x934159417780a6 0x55c2b08aa91546 0x35c32c88790b42 0x198c049805b1622) (w 0x19a432f8177104e 0x17c569814b02f2 0x1ccc01e415780a6 0x2b440538766807b)) (q (w 0xf43b282ef031a 0x3dc3aa841f0842 0x100c049805b0e0e 0x19940298ad30296) (w 0x266a01ec05f02ae 0x46c2d5803b0a2a 0x582053c39d1116 0x107c210803b05de))) (q (q (w 0x16c31b80a70c82 0x18f4321862d0126 0x52c2018ad3007a 0x199201dc05300be) (w 0x2b04310864302ea 0x281a01dc05f0076 0xc6c0ac815b00b2 0x43c099803d943e)) (q (w 0x229a029c05b0e0e 0x1d9201ec03d0f8a 0xc1c4df82ab0552 0x234424682cb098a) (w 0x16ac2d385150bc6 0xf43aa839d1116 0x16c383825d00a6 0x52c01d84030126)))))) (q (q (q (q (q (w 0x5f4291403d8cca 0x21cc55f405392c2 0x1662ae810501ce 0x56c0738085157d) (w 0x75c463805902b2 0xbbc0298039168a 0xc2c17882e909ee 0x2a0401e803b060e)) (q (w 0xe9c02940398252 0xf401c82ab0552 0xe601d81291502 0x253412b8739007d) (w 0xe41d3820f093e 0x240c0a1403d8076 0x2d144da87e70f36 0x292c1d3803d07f6))) (q (q (w 0xf601d8039083a 0x16a4445839d0125 0x97408d82bb0ade 0xb2c56a85230bda) (w 0x100c01e83090b6e 0x10740a58a4b074e 0xe9c3bd803b0072 0x148a01ec03b09ca)) (q (w 0x166513896102f6 0x6a400ac7e30029 0xe4211803b00b2 0x6bc00a4059807a) (w 0xe4211803b00b2 0x6b400a4059807a 0x108c01d803d00b2 0x58c31140158072)))) (q (q (q (w 0xf652288030f82 0x266401e832d14c5 0xec01c8425002a 0x17b41ad8092802b) (w 0x6b43bc87590416 0x100c01f8801035e 0x59451f814b083a 0xe601d87e3148a)) (q (w 0x24c02d835b14a5 0x52c01c872f0e82 0x29143e08165147e 0xec201841d0fc6) (w 0xe7442f88788073 0x198c0b38754807b 0x2d141778764807f 0x1d9c0648ad11046))) (q (q (w 0x2dfc1fd405982ce 0x16602c866b093e 0x2b444118b4514dd 0x1643468b3300bf) (w 0xec01c81b516f6 0x5ec3374015802a 0x9cc13140398c52 0x3262638600814f)) (q (w 0x22344d140f78ed6 0x2d34351414393fa 0x1c2c264866a8297 0x21e412e893e82af) (w 0x1daa0b0c3d1024e 0x17445641778742 0x2894474872680bb 0x63620e881482f3))))) (q (q (q (q (w 0x43c09287e70d15 0x7841ae870910b2 0x11fc101888f0eb2 0xfec379807912ce) (w 0xcc4226849f002e 0x128c0d781a908a2 0x6b6228844f1402 0x1dc4384888f1665)) (q (w 0xd740f08ab10bb6 0x11340d7820308fe 0xb2c1968a450352 0x100c228845309f6) (w 0x6b40c68759102a 0x109c1b38202831b 0x6a422681af102a 0x6b40c683330662))) (q (q (w 0xa541eb86a6831b 0x634531891e8353 0x1e3c09285a4835b 0x7265948786835f) (w 0x5e60bc8a250df9 0x76e33d816d0c6d 0x137c27184c70391 0x7a60c6833483bb)) (q (w 0x200a0f7c18d1001 0x63443241f3831a 0x7f60c6882683f7 0x42101c18d07c9) (w 0x6340064011831a 0x81e0c68696801b 0x1a52077c18d01dd 0x634160420b831a)))) (q (q (q (w 0x64e0c681928423 0x298a109c18d1509 0x6343d14225831a 0x8ae0c688e6844f) (w 0x102003c18d000d 0x6341af4041831a 0x7fe0c681fe845f 0x2042056c18d0159)) (q (w 0x6341b04231831a 0x8ee0c683bc8467 0x18211ec18d08b1 0x63420d4061831a) (w 0x6360c6819c848f 0x6760b280e312b9 0x92e1dd86e103d1 0x131444e89bf0319))) (q (q (w 0x2f42d78607097e 0x120c19784850882 0x19e433d825d06fa 0x9360578367002e) (w 0x10041268a810a4d 0x1e405e84030496 0x89434386910102 0x4c1b38483065e)) (q (w 0x2c2c0d8424b811e 0x1e433d824b0c5e 0x23c3488679002e 0x28b410882128497) (w 0xd9c1258aa1026e 0x8444ce88b48423 0x38c590421186ce 0xc5420742138e52))))))) (q (q (q (q (q (q (w 0xb4c180424b8626 0xc54462424d852a 0xc4436442578626 0x944008425f8626) (w 0x1cb4201888a84c7 0xc3412384390cba 0xf5c39f42678626 0x35c31d82670e62)) (q (w 0xc3c1e4837707a2 0x17942d4859f0626 0x99e394801704ae 0x123c10381491309) (w 0x166c2f0824b0e86 0xc3418783d10792 0x526394873f0626 0x93432e817f0e61))) (q (q (w 0x1684396857d083a 0xc4418783c908f6 0x1c4c394873f0626 0x99c37f801700b6) (w 0x78c398417f8806 0x2372136c30d07ae 0x5fc2cc88c10bde 0x1c4c14a826d0792)) (q (w 0x1cfc189830f00b6 0x5fe13386ff0e52 0x100c12383ef0e59 0xf241eb87310872) (w 0x179431d859f0b52 0x5fc3a1824b0192 0xc3c39f87290292 0x5c189830d0622)))) (q (q (q (w 0xfd457d867e8293 0x27e4242417f84be 0xc4c188817e8497 0x1cdc24f86cc82ff) (w 0x84c33f41498292 0x179412b801684bf 0x84c42e8ba284af 0x4dc33f872d0e52)) (q (w 0x260c0878311025a 0x179400b84c304b6 0x95c37f8313062a 0xdac46b42678292) (w 0x99c2b980870f36 0x95c37f81f1133e 0x4e439640878292 0x267c087857307ea))) (q (q (w 0xc440f8898304af 0x52404385a90626 0x7c412b892284cf 0xc4c1888267132a) (w 0x95e04385a90292 0x5241b588ad04bd 0x2c8212fc0870b3e 0x22d4396817f019e)) (q (w 0x15ca046c08d067e 0x95c37f808d04be 0x21c2d4859f0292 0x4bc1fa872c811b) (w 0x19fc067884f021e 0xc4c18882131642 0x21c2d4859f0292 0x8fc1144087811a))))) (q (q (q (q (w 0x5261678b34811b 0x1c6a043c0870dcd 0x7a20bfc76d00b6 0x84e18b833b06c6) (w 0x4ea046c1bd0119 0x1a09dc3ff017a 0x7c43df8a3313b6 0x18640b4867c83e3)) (q (w 0x21fa11fc1010c72 0x284438541818302 0x1e0439086f50efe 0x156455e807884af) (w 0x87410b83010aea 0x1bd4071807884bf 0x27c437a825f0fe2 0x105c51d425f85ee))) (q (q (w 0x59c0f7876684cf 0x9b6335868d1636 0x19ac34680890efd 0x206a044c70b04ba) (w 0x1d345a080e31616 0x43c346826d0fba 0x91e123876684db 0x4c13687810036)) (q (w 0x19ac346876f0d6e 0x224323870b04ba 0x21c087812f026e 0x59c123401b8dea) (w 0x226335868d1636 0x2c5a00dc01b002d 0x179c24182d90a2a 0x130c335832f0f02)))) (q (q (q (w 0x1b8422081e903fa 0x5c385800b12f2 0x4c1fb83a50732 0x97400d8aeb0446) (w 0x119a123c0170e16 0xa240ef84410366 0x17843f781090986 0x14b4297833707a2)) (q (w 0x38c4e9880b0f42 0x9b621d876683bf 0x140ef817182e2 0x1d340598399002e) (w 0x2e400d884f0d1a 0x4fc3d040b38c4a 0x4fe3a6864702d2 0x2cc1458171142d))) (q (q (w 0x38c1cc8625027e 0x2e400d884f0d1a 0x1ebc40540b38e9a 0xe6405983f70112) (w 0x2e4427868d0e9a 0x2b74009801b0d3e 0x1bd400b870b04ba 0x2ce05f801b1306)) (q (w 0x2c0028091116d 0x2e400d81590166 0x22dc44d842a817f 0x1fc423413f8732) (w 0x1a34044813e82d3 0x1d3405c801302d2 0x91a05cc0bf0dea 0x88c37a80b90166)))))) (q (q (q (q (q (w 0x1fec0a4401b8036 0x4ac2fa40b3947a 0x100c3db826c8173 0xe7408b40bf8036) (w 0x6c3ad801704ba 0x7bc3c0874d0e16 0x19ac0028b6b0026 0x2fe05f86f51082)) (q (w 0x19ac0be87ff0c49 0x2d040ab412b8ece 0x4ac3a68017073a 0x145b580e70eb6) (w 0x2fc3b388410036 0x4ae1498180817f 0xbe43e189510425 0x55c0678264827f))) (q (q (w 0x20b43db8b030b3a 0xe7405f813f0ece 0x6c3ad80170e9a 0x1d3441680c2827f) (w 0x191c31281750036 0x10fa061c66b017e 0x157c201859f01f6 0x3ee1ce8aa30da6)) (q (w 0x46c07d82990efd 0x3243bf40fb8dea 0xe7437a80030f02 0x30c04c80fb0e16) (w 0x5c3a6866b027e 0x6c3ad80bf0c8e 0x15d454d877e8007 0xa3a08dc3fb0256)))) (q (q (q (w 0x1c8408d884f011e 0x26407d870b0006 0x191c00580130dea 0x6c3ad874d017e) (w 0x4fc06186250cd6 0x35c07d4003802e 0xc5b5870b0dea 0x1d34335813f0186)) (q (w 0x191c00d875b000a 0x274a001c017017e 0x10ea002c2fb0f12 0x17844fd40bf847a) (w 0x35e0f883fa8187 0x1d6c4308a4910f1 0x14bc40b852d10b6 0x1a3400d88c9029e))) (q (q (w 0x1d3207dc74d0006 0x104421e83d1007a 0x3ec58d81ef0f02 0x2324335875b0026) (w 0x3ee00d80030d1a 0x1a3407d80e30e99 0x5c37a80fb8006 0x4ae04385088237)) (q (w 0x161a09fc0870645 0x21c2c44149810e 0x5c6043853a82d3 0x1b7a0bac0870a09) (w 0x21c0904181810e 0x77e04384128243 0xe320cfc087033d 0x21c03841f1810e))))) (q (q (q (q (w 0x1a6043806880e3 0x1ba043c08712a9 0x53451b42478562 0x25607c809484cb) (w 0x21aa136ca2b13dd 0x2d43a34035806a 0x270c11d8b72816b 0x20644a1423b96f6)) (q (w 0x105c444426f81c6 0xda4005831a84e3 0x154a005c3690f62 0x2c0cc800b15d6) (w 0xa544ba40bd817a 0xae402582ba84e7 0x9d61fc82fe8097 0x1c2c12e850100dd))) (q (q (w 0x23e40c942778ac6 0x29fc1b380bc84f3 0xa0e0798ac084ff 0xc2c47c81d1055d) (w 0x3cc14180310482 0x90401841d1830a 0x744560807d0452 0x2442018c0f3030a)) (q (w 0x79c13c407d8482 0x1f41208081037a 0xc44128ac900fb 0x288a018c0f30862) (w 0x12d4128849311d6 0x2094564868d04a6 0x6161fd849f01e6 0x1ecc04b802700c9)))) (q (q (q (w 0x1fc129898900ea 0xfec24f80f31606 0x10c40b68031030a 0x2b0421880f303aa) (w 0x1b2c029402781e6 0xc656080830552 0x228c073837f157d 0x9ec56089e30f8a)) (q (w 0xc2c183824900a6 0xc656080830062 0x240c3f3805d157d 0x14e24f83fb0f8a) (w 0xc44f18ac10c4a 0x5f4029866a80cb 0x278c560803100ca 0x14e21881290063))) (q (q (w 0x1d40a580e702b9 0x24e4218802714fa 0x19ea032c05300fe 0x1c9a03ac6fd02e6) (w 0x6fa041c69302e6 0x22140ca40979206 0x52e49d803c81e7 0x20c20aecba50de9)) (q (w 0x249a0b6c40309fe 0x34e12e829901a6 0x5f646887d105f5 0x61638c81250df9) (w 0x20deca030cf5 0x433541bf8d9e 0x59c3b240018ce2 0x19aa0e8c5231446))))))))) (q (q (q (q (q (q (q (q (w 0x59e3b3868d02ce 0x8040ff4229893e 0x1d603a870683ff 0x16fa041c0830ed9) (w 0x2041fd40fb81f6 0x9263a487248403 0x4fa122c24507f5 0x20ac2b282d702de)) (q (w 0x9a4285413f854e 0x7141e983d5027e 0x2a8c1448527086a 0x14ac2ff87ef0b5e) (w 0x4fe12e852d0a5e 0x20fa0b7c4c70b25 0x2acc35642838b92 0x5242e042858f72))) (q (q (w 0xa3e43c875e850f 0x1b638d806d0cf9 0x21e2149c2d11281 0x10240c0429b8e56) (w 0x205c13983ca853b 0x1c42139c7970fde 0xfea14fc7050aa2 0x4ac2a242a38782)) (q (w 0xaa63cf8754854f 0x1c5c40b8273051d 0x1a4028428f902e 0x38c1ce81250eee) (w 0x20a409883d707aa 0x9343b04069848e 0x1d7c38c85791422 0x91c0718b09051e)))) (q (q (q (w 0xaae0d4875a848f 0x2282156c0e30ad9 0xf5c0e4869101c6 0x1a9c34642af9052) (w 0xace33e869113c2 0x2c22038c39700e1 0x5d43e942b581c6 0xb440be887482eb)) (q (w 0xb062638880857b 0x672163c3d70539 0x1bb4331875f052a 0x1b8c07f870e833b) (w 0x40e1cb810281ff 0x5f2169c9050eed 0xb4446842d9859e 0xb6e39286f90f0e))) (q (q (w 0x2502173c14d0829 0x1d7c3208a390542 0x2d0c24b81808543 0xbc6037869d0e0e) (w 0x1f1c2fd887d11c9 0x1ecc21342f9824a 0xb2c52784ff0786 0x19c10b821b1156)) (q (w 0x4941fd848f05f2 0x205c429838485f3 0x1f1c5d7852f06ba 0x14ac56242fd873a) (w 0x1b8c12680e30aea 0xc1603786fd0e1e 0x20a4183c4c90cad 0x110c027825d0dde))))) (q (q (q (q (w 0x128c107853d0b76 0xf5c123430d873a 0xbe4372871b0e4a 0x10da123c39d061a) (w 0x234c10382f983e6 0x1bc182824704fa 0x2a3a123c48f0f5a 0x20a41eb825d052a)) (q (w 0xbf65a882fc860b 0xe74092814d060a 0xc3e1eb82b4861b 0x1a743838b430539) (w 0x1ff432c431180de 0x1c3c263806f073a 0xc4e12386fd0e22 0x15bc28987b900dd))) (q (q (w 0xb6e09286f905b6 0x1bec12e82950a01 0xaf6092830d057a 0xaf437282850e4d) (w 0x91c18982db00de 0x1e6426e4247802e 0x12c41168469134e 0x1372142c4c7096a)) (q (w 0x15f43cb89a71236 0x121c27686050c06 0xa1626382d1050a 0x1c64382819d00dd) (w 0x78c0da419d848e 0x91e0ce814d110a 0x20c15482d10581 0x24c0a6807513be)))) (q (q (q (w 0x100c1ad408382e6 0x10ec124863702e7 0x5ac123808300c2 0x270c44282e70126) (w 0x20e0ce8063029a 0x1bf4392823901a1 0xb9c1ce8083030a 0x674049806301c6)) (q (w 0xf5c0374083802e 0x5ae1d4821281a3 0x20c37a89f104ed 0x1c3c26786a6833b) (w 0x64403442139686 0x1bc1ce82b5009e 0x1a637c825d0ed6 0x6460ce8213093e))) (q (q (w 0x1ba081c1030a61 0x185431082478352 0x1bc07189468493 0xc042ba852b0f1e) (w 0x84c0818249046a 0x20a41ce83fc8207 0x926092829500de 0x92403783050d4d)) (q (w 0x4940c881030102 0x67424f83fb0426 0x91c3764103829a 0x40c3af875b0eaa) (w 0x2aec49341038106 0x49412e81ef0aae 0x1d0438786f905b6 0x941ed81748323)))))) (q (q (q (q (q (w 0x282c091811f079e 0xe744a180e3157a 0x14ac2ac859900de 0x1a7411a83010aea) (w 0x38c0268990823f 0xd7419b806f073a 0x185c04087930716 0x133c24f83fb023e)) (q (w 0x40c0ce81910dc6 0x64414a8874809b 0x1bc5cf8874823f 0x40c0268125023e) (w 0x15644878aa2809b 0x1d6c11a83010aea 0x201c320411f8dda 0xcdc46581b10ec2))) (q (q (w 0x2041c5806f121e 0x127c1fd811f0c3e 0x1d7c3ad86ed052a 0x20c081804d0e0a) (w 0x534305896c809b 0x13602681650106 0x140429684db0185 0x97403782b50f72)) (q (w 0x1bf40c287190dca 0x40e3c985948187 0x110c4a48adb0b85 0x179c16b804f0ac2) (w 0x1c9c26386ad1102 0x40c3c9823f03de 0x127c5d183fb06ba 0xe74031825d0472)))) (q (q (q (w 0x1c9439080c30126 0x1c7438c81850dfa 0x53402687150d42 0x1c2a026c0170106) (w 0x2cc33740838426 0x1dac12e806f01c6 0x9fa059c70f0df2 0x1fb437d40c383fa)) (q (w 0x5e4081c3d70fca 0x48e201827e823f 0x2214061806f023e 0x2cc02683671392) (w 0x1db407188ca8167 0x1bbc29880c300de 0x272405987070e66 0x2ce00b804d06ce))) (q (q (w 0x1f8408787af1251 0x1b9403783d701c6 0xd9c059871b0e4a 0x272411540b3809a) (w 0xd9c0b2c27f023f 0x2cc0c2c14102eb 0x2dec059c04d029a 0x50406f4191829a)) (q (w 0x2cc0a6804d0322 0xd2c0ef8282809b 0x2ce1eb85f709ba 0x198a06fc0810465) (w 0x80c084419184ce 0x6c603380be833b 0x2224201893d0509 0x84e367865a83bf))))) (q (q (q (q (w 0x30a091c1230a4d 0xadc4da40c386aa 0xd9c24780c28457 0x53c08787e08187) (w 0x53403089c2829f 0x48609081688467 0x11e023811d00e1 0x208c1208a4b0325)) (q (w 0x1e940a74071968a 0x14cc5098656823b 0x1be403781230b72 0x52446d414f95ba) (w 0xe6c1a1802506ea 0x1e8416983cd086a 0x1e8459f843482d3 0x43c1cc82228473))) (q (q (w 0x86422082bf0986 0x7c211fc3fb06f6 0x18a20f8c3970942 0x4fc3c381f100e2) (w 0x83c44a80bd0806 0x29741e983d9047e 0xd9c09187770472 0x1fbc2d782ad0316)) (q (w 0x14bc29585690bc2 0x10c417b89d30a5a 0x53c12e806f01c6 0xb5429a413f95ba) (w 0x43c2a188d10cca 0xe6401284010372 0x15a407187a1079a 0x7140c588170a5a)))) (q (q (q (w 0x274c29787ef055a 0x963b1825d142e 0xe64220824b0801 0x53e1b384c1097e) (w 0x9ac3b584db0049 0x47a012c25d142e 0x2f40a780250282 0xab411f820f112a)) (q (w 0x14bc2b485e10fde 0x9740a689d30a5a 0x4fc4838add06ce 0x472012c01700de) (w 0x4761b3812307ae 0xd9c08e81650e0d 0x1bc37180e30e02 0xafa012c0250e1e))) (q (q (w 0x6dc1a183750242 0xab41e685270432 0x15a43f788170b5e 0x14b4297852b0736) (w 0x97407189d30f42 0x7140b4412187ae 0x1fbc40b85af055a 0x1f54297852b0f2e)) (q (w 0x4fe12e80e313a6 0x7400f8ba10511 0x12ec3cb88f0803b 0x274c3d087d50a5e) (w 0x13b200fc29901c6 0x15a42ff82d703f2 0x54c3ea852d15b6 0x170c2f0898a8283))))))) (q (q (q (q (q (q (w 0x9740a981410a5a 0x1bb41ce83068283 0x1dfa0a9c4311052 0x250a0b4c75b061e) (w 0x743578045008e 0x38c09f82b500ce 0xf5c034401d84ba 0x5a424f801d0262)) (q (w 0x76218806f02a6 0x12fc3b084c70ebd 0x76012801c808b 0x11e218814d01fd) (w 0x11a034cb310e21 0x7600b8025003a 0x1bb44ab839d05f9 0x1bc21886e31052))) (q (q (w 0x90c1328076808f 0xcdc257407781c6 0xa242af859f0716 0x1d7c0908067043a) (w 0x53415a86af0eae 0x26d207fc25d01c6 0x32c48c8ae105ba 0xf5c1ce82af16e2)) (q (w 0x1dc1fd80ff0262 0x11c0718431029a 0x1de0378025003a 0x100c49b89810bd9) (w 0x2d0c14f859d0196 0x11c07180770e0a 0x74218802500de 0x86c15f401d802e)))) (q (q (q (w 0x1bc0b9843a808f 0x1bd43ad870b0efe 0x127c00e80250ece 0x6c40a0407787f6) (w 0x1d7c3b08755098e 0x1db207fc6af0eae 0x10dc46889fb09ce 0x14b420185690bc2)) (q (w 0xad43dc8b7107a2 0x38c07f8125073a 0x12fc5598b0c81ff 0x13ec36d84c504a6) (w 0x2b8448c84411436 0xfec07180ff091e 0x7403b890704ba 0x2b3a07fc06f004a))) (q (q (w 0x1c44064863700c2 0x2602090c705073a 0x123c2f688d303e6 0x24dc03781210196) (w 0x241c07f870f0e0e 0x940a68077110a 0x1de00b83fb003a 0x9743b086d70cc5)) (q (w 0x99406940ff81c6 0x1d5407f81ef0c82 0xa1a069c72f0ebe 0x11142218371075e) (w 0x13c0d78b71068a 0x4941ce82b504de 0x1bc12e80e301a6 0x744838077041e))))) (q (q (q (q (w 0x994028404f804a 0x38c1ce843b0806 0x13c382870700de 0x5c012801d120e) (w 0x963678664803b 0x16fc018807b16b9 0x5d424f801b0ece 0x74005837b063a)) (q (w 0x22fc3c0404f87f6 0x1d9c43c84090b36 0x10ec03bc4031682 0x158c3ad835b0806) (w 0x13c24f870b0efe 0x74049806301c6 0x104408b404f87f6 0xc2c1208a8080f7))) (q (q (w 0x225400a80bc81a7 0x63200ac367019a 0x27640f380df078a 0xdf404a8a810102) (w 0xd9c44a80bd0332 0x53400a800b063a 0x5340c2804f003a 0x1640df8518802b)) (q (w 0x2545408167013e 0xfe031814d007e 0x76c018807100d1 0x1c145a1870b0e0e) (w 0x740a6803f0e1e 0x2fa018c015009e 0x7dc086403f8102 0x1f2402481c504d2)))) (q (q (q (w 0x55455188d1057e 0x14cc2b0851510b6 0x24b42d0859b088a 0x38c1e8816110f2) (w 0x494031825d0126 0x58c32c4049887a 0x215c30f40598c2e 0xc401f80590092)) (q (w 0x74027820f002a 0x263422b842a802b 0x740a6837b1502 0x11c0aa4031802a) (w 0x157c2ad85130ad2 0x8742058302807f 0x2a8c156828b0432 0x97404980e3007e))) (q (q (w 0xfec129826500c6 0xc6018801d002a 0xc400e814d1501 0x11a40ee866e8063) (w 0x2a7c0c980cb0966 0x234415c811103c2 0x10c2ad85f70ad2 0x23e414582cb1546)) (q (w 0xc412180d30612 0x18c071814d04ba 0xc600a801d0126 0x53401881bd0e0d) (w 0x49401e4031803a 0x1d843a98662807f 0x100c11e8067007e 0x10f40f1843b07a2)))))) (q (q (q (q (q (w 0x18c12e809301c6 0x740a68885030a 0x153201fc031002a 0x1c0402c804784a6) (w 0x7400a8031007e 0x1a944d14015802e 0x3a44f9401d81ca 0x202448188f71266)) (q (w 0xdf40ac403187f6 0x22d2024c12f007f 0x1f14458808b1266 0x83c1bd80490332) (w 0x2c1f683670062 0x145449282b88063 0xe242dc81e10442 0x1bc2d681230422))) (q (q (w 0x127c1fd80370d22 0x1a1c33d800b0d1a 0x5c12e8367002a 0xc400a867b0186) (w 0x1454303814e806f 0x227409185b90b5e 0x19ec12e806f0d22 0x1a1c00a868f002a)) (q (w 0xde0188037002a 0x127c1fd807d0f51 0x13e00a86870d1a 0xc2c47c82970325) (w 0x21a02cc9190486 0x2b8450d806f02da 0x1a14343867300b2 0x1a3c00a8691091e)))) (q (q (q (w 0x13e00a804f0196 0x1a1433982c700dd 0x543498691002a 0x1a1c01b804f0d1e) (w 0x17404b404f802a 0xe740ab405d8fce 0x127c3b38b410eb6 0x5c037805d07f6)) (q (w 0x13e027803700d3 0x16606585d500b1 0x23413c404f809e 0x1c60478243046e) (w 0x1b0c0e48a410301 0x624163407d8ec2 0x642040c5d70d62 0x21e382875f0262))) (q (q (w 0x45c3378651058d 0x21c1ce831104ba 0xdc03e806f10ee 0x943b5407d80de) (w 0x1c1c012c7550eda 0xdc027801700fa 0x540188678806f 0x1a433c404f806e)) (q (w 0x20a40c04069802a 0x1a6402c86fb0812 0x13c03486ed0dde 0xde00b803700de) (w 0x13e0ff81ab118d 0x112034c3d704cd 0xda022c25d1346 0x27240fe407d910a))))) (q (q (q (q (w 0x19440c04087817a 0x2c09d408d8cc6 0x9041fd409586ce 0x56c36080ec812f) (w 0x31c14c829a813f 0x10f431783d100de 0x54347867b03de 0x5434887dd0d0a)) (q (w 0x5d40df868481bf 0x1a3433d80df0d26 0x37e00a868f0d22 0x2561b3811f0129) (w 0x22c1fd849f01f5 0x7bc04f805d010a 0x2042c0170062 0x5743ad878114ee))) (q (q (w 0xfec24f870b0efe 0x5c018808500ba 0x27e10781c0810b 0x7d2048c20f0121) (w 0x83c12a40ed841e 0x23e04783fa81f7 0xfea07fc8cf07f5 0x263c1fd410d9092)) (q (w 0x45e51883fa8223 0xfea08fc84f07f5 0x2a9c1fd41219556 0x4be107837a824b) (w 0xfea09dc20f1231 0x1c1fd413f95a2 0x50611783fa800f 0xfea0a6c34907f5)))) (q (q (q (w 0x267c1fd414f8dd6 0x55627983fa82a7 0xfea0aecaff07f5 0x8c41fd4161832e) (w 0xd601a83fa82c7 0xfea06dc20f01b5 0x2941fd40a18142 0x36606c83fa814b)) (q (w 0xfea019c03307f5 0x17c1fd40438086 0x59e27a83fa80bf 0xfea0b4c9f307f5) (w 0x8ec1fd409b8136 0x5ce54f83fa82db 0xfea0c2c37907f5 0x83c027407180e2))) (q (q (w 0x34e06983fa809f 0xbca02ec05d07f5 0x262447c84b5041a 0x105c457418984a6) (w 0x193c3498605005e 0x18bc165805f0086 0x14c0138097027e 0x34c145869104ba)) (q (w 0x1f400a867b0d0e 0x17dc2704027802e 0x174013402f8086 0x9c02c8a54804f) (w 0x6240294043802a 0x10c24f868d00bf 0x54343802700fa 0xf2018c0310087)))))))) (q (q (q (q (q (q (w 0x1ffc08780cf00ee 0x1d9c5a080531376 0x1f4049875b0e16 0x127c02180170062) (w 0x17c3834027804e 0x6240298024807b 0xc40138059007a 0x5a012c01700fa)) (q (w 0xda013c4411346 0x9601280630dd2 0x941b3888502c9 0xde06f80248063) (w 0xde01b80850049 0x9f417782070031 0x540658ae11446 0x18ba01ec037004a))) (q (q (w 0x10ec51087c10fc6 0xc434280790087 0xf444e8025002a 0x5434780150d22) (w 0x7ec24885c6802b 0x1f8c10180ad0416 0xc64a8843b087a 0x27c018836d07d5)) (q (w 0x1c449c8937009e 0x221400a8037004a 0x5443a8024802b 0x9604588b6802b) (w 0x15ec43b85b50245 0x19c443385f50fda 0x23c05f4037852a 0x13e2568274807b)))) (q (q (q (w 0x33c2b38887023d 0xb444d288cb0aea 0x17e00a816c80b3 0x1c600a80830df9) (w 0x1a4434383d70565 0x1f603c815d00ef 0x1c641eb89f70301 0x20e35087250e36)) (q (w 0x2163aa82ab0ebd 0x19bc0a882cf009d 0x19ba027c0d11682 0x13c0ab84c90352) (w 0x13e03c8085073a 0x1dac332813305b1 0x1f403c8083009e 0x13e00a804d00e2))) (q (q (w 0x2545a382d90c9d 0x134348867b0cfa 0x13e02e804f002a 0x3c00981690d01) (w 0x54026804f0012 0x1e2004c05d00be 0x1a4c007c48f1132 0x1a442e880d10526)) (q (w 0x54026867d0cf6 0x1a4c24788988027 0x174403c83d70526 0x13e343867d0d22) (w 0x1a4c44e82d1005d 0x16541eb8245036a 0x1744343804f0126 0x2b32017c67d0d22))))) (q (q (q (q (w 0x15142a581830336 0x1f2c010804f8256 0x46408a85590ace 0x17d405c817d0aea) (w 0x19cc348864f059e 0x72c1f5405f84ba 0xbc02f80eb0202 0x1a442e8867b0cfa)) (q (w 0xbe0048015009a 0x131c0bc82710cb1 0x1bf4267800f0e22 0x2400a87070e1e) (w 0x12c153818280bf 0x27f427182cb038e 0x1e5c52780e501ba 0x13144e785610a2a))) (q (q (w 0x164c2dc85af0b66 0x26041eb8403086a 0x32c0c28a2700f2 0x1e2038c6a104ba) (w 0x1c43938b5502de 0xfdc07380c080e3 0x55428184830d46 0xae4087802b03c2)) (q (w 0xb2c053827b0576 0x26b426e402b802a 0x1e5c0158a4f098a 0x10d42dc85b30a2a) (w 0x1e44c083d70806 0x32c2478185144e 0x1e2015c25d002a 0x155c015872700d2)))) (q (q (q (w 0x1c9438d865b00e2 0xbc02f8009002a 0x1a647682928057 0x12c07280dd009d) (w 0x15642b382cf0172 0x15d403c86b30cca 0xa5412e824d001e 0x84051804e801f)) (q (w 0x27f4551804b0316 0x5f42ba85590ace 0xa54007817905f6 0x17c12e8009002a) (w 0xf9c430400f8056 0x100c061875f02a2 0x61453c87511302 0x13e33782cf0196))) (q (q (w 0x2e645ca816b02e1 0x18a41c883950b06 0x1e1c02c88a90142 0x3c3bb876b009e) (w 0x24251805f0056 0x19438d400f805e 0x4a405081d48057 0xbc0048015001e)) (q (w 0x260414d87d68013 0x18e45d58a2707ba 0x18aa007c0cb09ca 0x22027c67102f6) (w 0x26442802f007a 0xbe004849f0e15 0xf600a8a150011 0x9c0c381b311c1)))))) (q (q (q (w 0x181c3cb87cb0792 0x15d42bc85590b32 0x110c10a814280b3 0xc0416689d50afe) (w 0x9741ce805905f6 0x942df4059852a 0x2d0402c875b0a06 0x1dbc001876700f2)) (q (w 0x2452a849f0d6e 0xf40178015009a 0x26202cc0091262 0xa5433580b903de) (w 0x1a412b405f893e 0x127c03c805f0f02 0x97400a8009052a 0x24c401e8059005e))) (q (w 0x19455640598012 0x54026800914aa 0xec21d405f80b2 0x1cc3e6403b83de) (w 0xb442be85610a2a 0xd3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,138554572169244),(1,131952066846832),(2,299607786041985620508739362830),(3,810742502202130478),(4,102262299353134),(5,1794187),(6,98967590600843),(7,23112682141456100000602420649301204929339481063479),(8,98967590600851),(9,8892168399927831699488),(10,1581242),(11,114),(12,9335137992516784636092),(13,131956093378672),(14,61479127507488162527379176058528088074),(15,2454456314850465771467085281697806),(17,1135039062660849834),(18,14698143879),(19,13651612981694099316791),(21,1008911880318091297),(22,14832738439),(23,1080966172868296759),(24,1085491218274926745),(25,102815746687022),(26,16174653486),(27,41875225434021771298522736495958614048),(28,79172890796065),(29,1139534413802922017),(30,1080966172868345911),(31,120407194812563),(32,1013416580665778321),(33,4563933386448326231486623579037726),(34,916151799441115509039779242039),(35,1085491218275115153),(36,14698143891),(37,1414163272303001611),(38,12886425631),(39,1134986279256596513),(40,27808651527870649867649046),(41,9664471073),(43,873801694353547418),(44,8855310955970594005024),(45,16980123835),(46,1302574),(47,8855446068362226851895),(48,1085491218274787473),(49,442401),(50,105563787370529),(52,1072093857196046178592678666287),(54,8265006123021954342976),(55,1523798),(58,8265006138415519318049),(59,72543814183000768073957406),(60,86),(61,4612095891077415190557),(64,4421926813800420550590413862002720),(67,1139531115805556870),(68,8855423550362210926625),(70,539776617324822450294512418844),(72,5829819724262903169071),(73,704545),(77,132504104689710),(78,12618117929805699014681),(82,1135039062660833326),(84,103371201042077302919839766),(85,132506252042392),(89,71780847373202465641225140472098709544),(90,103371422700264104410153015),(93,8043627195683057156239),(94,120960977551494),(95,1843342),(97,139104395944130),(98,1139540460647653546),(99,10604445719),(100,37783396492984790827851801),(101,16980517037),(102,138554573078747),(104,102262702350425),(107,102814673125422),(108,12550340654),(109,1139543209761964079),(112,19647258430245742634549270),(117,123705662578718),(118,837764100167647279),(119,98968060395688),(120,86871821705350),(121,94018043199622),(122,1013415479878098974),(123,554634920774896850668200845337),(124,123155503128607),(125,7084346956007787855919),(126,299610809168213914324107051039),(127,93469830922286),(129,5111466836369924405511120174415904),(131,1008911880318738465),(133,309521584070553915114050027549),(134,102816149717038),(136,96768433135662),(139,101716235460654),(141,131956496031856),(142,66193153172863779785138198),(144,846779545893888046),(145,12987494182736882229280),(146,8375664084310824402990),(147,1777718),(148,123158188392481),(151,124259512303663),(152,1008926169338945623),(153,1008926169741352987),(157,1139543212044009519),(160,1085474175777726510),(161,284755831075917288663650066470),(162,12766155771300345954363),(163,16624574865262352122691598),(164,1824012830304206920),(165,68006320518841043609927702),(166,10670751790),(167,132502561038382),(169,11409612846),(175,6936818032266620067982),(176,7158142938402234974254),(177,1085466478256726062),(179,13288693806),(185,106114281971758),(186,15101288642),(187,1135030266030391389),(188,138551351525437),(190,299616248522722925113529073690),(191,1008909129190473792),(192,284755528881373903497283780640),(199,12550758446),(202,873792345753075846),(204,124804368777350),(206,557134680053386916845965181064),(207,4237311745521495003114192187113910479922520098),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(214,8301953674156514082849),(218,1139543211909562401),(221,1324087979945549830),(228,138553498501209),(232,8264952087524081385505),(234,123158188458017),(239,328069588784766946546676218885891290497056),(241,139104395993282),(242,1693477163070554168),(244,116561924391106),(245,72846488039983529633185824),(247,139103321997465),(256,9731956782),(257,1013429226861772953),(260,554634920996343333100349292573),(265,475406758482079012549906882615),(273,14698561690),(274,123708749922457),(275,8043622688235273388190),(276,1080987066474815521),(277,1139543212111069356),(281,72846082540418468168343583),(284,7139950427542293130232330484629518),(290,132503030603822),(294,96723400707105666021908512),(296,16174620817),(303,8854941594276132552735),(305,1085466477786718353),(310,7084391982655930638369),(313,1042382087327481035551121268758),(320,13557440685),(327,1042411406619526875401050054678),(329,309521584070535900715809177632),(334,309519770017737215563647959072),(336,4421941665151181959016831261311008),(337,124258371461166),(338,2028399433919380983149711151349784),(347,16980517033),(355,309521584070576447407985541152),(376,67707889516568129864941600),(380,1139534415280013506),(381,11806461178467179749408),(416,4362543132),(423,916151799441246122774821748752),(434,132505849667754),(447,1302667),(451,124808127111310),(463,96768433111086),(533,1794246),(534,138553297944777),(535,9298167939876360110234),(545,2900067),(548,33853944681719847509622818),(549,24832065637),(582,13651113095329869389874),(604,1085495068377850032),(615,105565598990393),(638,9298023807094487400602),(646,15089887040847405711394),(648,842268248410013742),(650,3547451),(661,3383583),(664,123158187999289),(665,3547423),(675,3350823),(678,132506252230832),(679,3383599),(683,12886147129),(684,3383607),(691,3383611),(702,3547457),(703,3187043),(713,36574286124867380379582496),(716,3383639),(718,284755528881373903497283764246),(721,3383643),(724,3514715),(735,1080944184179867760),(743,7017961338679986579646068434395163),(744,864777997994369054),(747,80273610948728),(752,3416435),(761,1237127),(767,3416445),(768,4464634531228745654297),(771,3383667),(776,86441553801710807428620317),(777,106114214731921),(792,5608467799828595482657),(799,14161445043),(827,869298644481982494),(852,72846488039968136470396960),(853,916141521358084541188770512926),(854,916113412467674390415538610231),(858,1008886590141939808),(860,113652309244507547402698824),(866,1135006073687965820),(867,106115490029721),(869,16174817453),(872,102816283836462),(876,16980222122),(877,16980517040),(971,3449209),(976,26599578134303431016497166),(985,1679502),(994,10671562887),(997,11437526296992653131814),(999,916151799441142539984130727986),(1007,19647258394216945615552526),(1010,309521584070576447957808676896),(1012,80273610948694),(1016,160949132097927575430135726094),(1017,37782916774043986778521632),(1018,309521584070549411513952895005),(1020,8338910209402127761454),(1029,26297162157928485549760526),(1031,1445686270402805782),(1035,3449175),(1038,309521584070549423609117614102),(1044,15033114678),(1047,10671571083),(1049,5866762749257175728218),(1054,138554572242991),(1057,102815008759955),(1069,3416411),(1072,12765664863547799822362),(1078,87421443252359),(1079,1008926169741123611),(1080,11806564761258609205280),(1082,1843254),(1083,138553499271261),(1084,12618090910408166268950),(1089,3039553),(1090,195),(1092,37783211921949166198521888),(1099,1080969475833340048),(1100,596758430023459518457370312736),(1102,1134993975368638494),(1106,13651153631026661179442),(1114,14698463374),(1115,1794190),(1116,106390084357094681826557981),(1117,139104396001450),(1121,837738256677969978),(1124,1080983764852793371),(1125,309519768837001462063827255318),(1129,16175169737),(1145,113643639274792352479641625),(1148,12953493680),(1161,215421213946507966182341214239),(1167,86871620321313),(1168,1269899),(1176,16107110447),(1179,16174817449),(1180,1302663),(1181,1843289),(1185,10551929453568162258970),(1189,53332555817014),(1196,1974477),(1199,16174678189),(1201,309521584070549411513952870417),(1202,139100771688618),(1204,15237528569424879747159),(1209,16980074669),(1211,4381495706021261461097490666356870),(1215,12765709898993713274909),(1216,139104395952309),(1220,132504104698001),(1222,132506721984657),(1224,27808651550416138681237526),(1227,102815746965650),(1232,106115422855322),(1233,111829881506892948957519927),(1234,11806479192865622130720),(1235,11806479192865622065184),(1236,87421510402183),(1237,103366643843242),(1242,124806650757288),(1244,614471),(1245,10671571089),(1248,13909362996117792030807),(1249,105563720646689),(1254,103366643761299),(1257,10551929453568162258958),(1258,117269494144196338226946082),(1261,102816485294234),(1264,105563719933982),(1268,1135012671898673324),(1269,1135012671898673329),(1270,873796744135131270),(1275,981890278393356352),(1279,37783211921949165929889821),(1290,131954280759343),(1291,26296202859679909463449614),(1296,36574286205931623916429337),(1299,864790096045736000),(1300,36574286124867380446691360),(1303,102816753819818),(1306,8264857502583775559738),(1312,138553095626845),(1313,1134986279055695888),(1315,138553566380184),(1319,139104597450940),(1320,139104597450813),(1322,131951998918686),(1324,103366643630126),(1327,15033630809),(1330,711652309981650974),(1339,37783396492986988307562525),(1340,98967590600824),(1343,1794183),(1344,123155906691105),(1345,981871590588473482),(1347,15906422955),(1350,1135039055613829232),(1352,68727329415222),(1353,8043694750228364476574),(1356,103367622207080622914215958),(1362,106115422855313),(1375,5387097863744826122273),(1389,123617129618052973334986786),(1390,1794063),(1402,138546518958173),(1403,16174915754),(1418,1135026961186775067),(1440,131956428636249),(1441,123157785288762),(1444,9298239983722609852550),(1449,2535600816706162261670369016897568),(1450,1135012665723953216),(1451,309521584070576447957741568032),(1452,5111642625669555764237300981522464),(1454,14698004615),(1458,8855121781696299016225),(1461,8855279415932480438384),(1465,105563720712225),(1469,123158188507169),(1472,1441235448004739104),(1491,225331384312115152915699851293),(1492,93469629595694),(1493,864774697177841687),(1494,83570937487383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1d6c038c441025d 0x1a42f3848d097e 0x127c01d8781151a 0xa5402f802f04ba) (w 0xf402c80930012 0x289a017c0091262 0x100c06582b71302 0x1a8406187190302)) (q (w 0x1e45ac80d1002a 0x1bf4017871b01a2 0x3a01dc0150e4a 0x1c940f782b70aae) (w 0x29dc32d400f8862 0x3c39381750e32 0x1c9412e803b00f2 0x3e01780150dfa))) (q (q (w 0xee06182f10e09 0x1c4426388c31451 0x133c3838b430076 0xae201dc0150e1e) (w 0x12fc10c84c514a2 0x15642b386070f96 0xf612e824d0aea 0x268c2f285a90289)) (q (w 0x30c03c875f073a 0x3c09d8441007a 0x166004802f0076 0x5402680130d0d) (w 0x1e401b876c8027 0xf1c2f388a4806f 0xdc14988cb00d2 0x2412e829500f2)))) (q (q (q (w 0x12e414080ec806f 0x10ac217845706ca 0x4bc01280bd1066 0x17e1f6800b06ce) (w 0x179c2b3804b0039 0x232c034857501ba 0x76168825d134a 0x14344ea848b0fe5)) (q (w 0x17042e1857f0292 0x17f40cf89a68097 0x1142f386070afa 0xa44146804b0886) (w 0x6041e983d5003a 0x1e402f875f02ee 0x1afc3bb876b0f0e 0xec02c8013006e))) (q (q (w 0x4e004800f005e 0x7ac31b84910449 0x78c38884c70192 0x5d403c8705073a) (w 0x3c14a802f0026 0x4ec220803c803b 0x5e458a817c806f 0xb440ef403b802a)) (q (w 0xdc0ba803b098e 0xbc0048295003a 0x19ba007c013001e 0x1d7c3c3839d00f6) (w 0x9740ba81e300f2 0xbc009800f0e1e 0x1d40328706801f 0xac33e4013802a))))) (q (q (q (q (w 0x86409982be803b 0x30c3aa825d0286 0x9c2f385150a62 0x6d403280c30eaa) (w 0x24c004813b0882 0x54017800f0026 0x12fc0388754804f 0x131c03485e70d5a)) (q (w 0xa545bd80650eda 0x9c00e825d0126 0x13400780090026 0x1943b54013802a) (w 0x5402680130d22 0x27042704013801e 0x1c441e88403098e 0x78c21e843b0e0a))) (q (q (w 0x5438784cf02ea 0xbc009800f0126 0x5d42f386aa803b 0x174433e869300d2) (w 0x84c38c402784ba 0x13a015c72702ea 0x79201bc0bf00fe 0xdc26380690bee)) (q (w 0x24c013802b052a 0x1fc01c402783c6 0x9c3928691017e 0xbc0078013003a) (w 0x22140048015009a 0x67c17f4009802e 0x1532007c5750bfa 0x2433c4013848a)))) (q (q (q (w 0x19e4004814c803b 0x9e0048015009a 0x72015c1ef16e5 0x9a00ec015009a) (w 0x9e00486f5093e 0x2f437d840316a5 0x1b9401283670186 0x7437486e3002a)) (q (w 0x5600486f901a2 0x1bb400ec94b0301 0x34434c806f002a 0x1bbc00b80090df2) (w 0x2443a80270012 0x540048062802b 0x22141b380868013 0x965b28720802b))) (q (q (w 0x9e38c8a990c71 0x1c9438d88b90e4d 0xde1588008805f 0x2201cc2610011) (w 0xbac004403b85ca 0x1160f68008807b 0x22025c18f0011 0x4dc004404d8272)) (q (w 0x16609a8008809f 0x2202fc12d0011 0xb1400440658586 0x1be164800880d3) (w 0x22038c2e90011 0x210c004407385da 0x1ee4d0800880eb 0x2203ec10d0011)))))) (q (q (q (q (q (w 0x15c0044083939a 0xde01b8a3480af 0x22042c9730011 0x28bc00440878a22) (w 0x2565498008811f 0x2204bc6770011 0x49400440998242 0x2865528008813f)) (q (w 0x22051c4fd0011 0x89c00440a796d6 0x2e64d58008815b 0x2205ec7f90011) (w 0x1b4400440c194b2 0x31606280088193 0x22067c1410011 0x265c00440d182be))) (q (q (w 0x376151800881a7 0x2206fc9650011 0x29400440bb8176 0x16e02d8008814b) (w 0x2206cc0d90011 0xcc00440e593b6 0x39e13680088067 0x2204dc09b0011)) (q (w 0x35c00440ed82fe 0x1e07f80068013 0x43c03380e5010e 0x19f2043c94313a6) (w 0x14cc17f86e51286 0x31411540d78afa 0x31602588bb091e 0x1ce00880730131)))) (q (q (q (w 0x1b1a04cc0e7006d 0x74c1cf40e78076 0x225c17a40ff83ae 0xae02d802a8203) (w 0x25da009c0131385 0x10dc057808f085a 0x184541813d015a 0xd3c30e40618406)) (q (w 0x1b943088718811f 0x1ec07289b4821b 0x12c02d8173014a 0x1b406387de822b) (w 0x1e403b810500db 0x19f42bc82fa8233 0xf440938a17051e 0x6742ab80c7087a))) (q (q (w 0x88c36c80790232 0x44408b80ff045a 0x36408a825b00e6 0x304165800900ce) (w 0x2dc05880e50c7e 0x1ce064804b01a6 0x21c071828f0a5d 0x1b408483d1024e)) (q (w 0x81412c809f01fe 0x1dc230807d045a 0x1b603c80a50596 0x38c0a381130e31) (w 0x8d43fa4005800a 0x1b9437d86ed0c2a 0x227420889fe80ef 0x19f44f086850d26))))) (q (q (q (q (w 0xe7c0d98077000a 0xb2c00882050002 0x285c08285568003 0xbec44186aa800b) (w 0x21d4002867d0d26 0x46c000811701fe 0x804111807900da 0x2403380d904b6)) (q (w 0x39431f80c10596 0x1cc06980b70162 0x608a804b0192 0x45400482011385) (w 0x2d5a000c0170002 0x16393871b16aa 0x1be437d82090cad 0x1b622d838a8013))) (q (q (w 0x40c14a886f01c1 0x160718877000a 0x394077816312bd 0x12c000814f0192) (w 0x1e400280088003 0x193c2088888800b 0x27843428693113a 0xac5bd40738cfa)) (q (w 0x66406e402b80b6 0x1361b3804f009a 0x68411680af0231 0x154088811701fe) (w 0xf400380ad00ce 0x37c02d804d0596 0x12c0a9800101e2 0x2541c3816080ef)))) (q (q (q (w 0x2f403280830176 0xf44147812680cb 0x9c5c0843d0af2 0x35c0ce85a1018e) (w 0x8b4057807900ee 0x45c07f81a11506 0x1c05680550222 0x16c06f86d9007a)) (q (w 0x1941658033021e 0x12c0008153009a 0x5cc01d8010800f 0x804102813d0202) (w 0x117c5d4839f02ce 0x8c0a9804d08c2 0x1340328007004f 0x1e025800102a6))) (q (q (w 0x291a02ac0df0189 0x53c01a892100c2 0x12c0a9804d15ee 0x1403940358002) (w 0x19416580cf006a 0x54c019804d00aa 0x1602580070002 0x134015802700c9)) (q (w 0x14025800102a6 0x26c0098b7a8003 0x17400b80050002 0x1601180b88003) (w 0x36c354804114c9 0x1a0c44c86870db6 0x123c02d867d0002 0x1e02d869113c2))))))) (q (q (q (q (q (q (w 0x2952009cb5d0029 0x2003c001000e 0x97a00ac05b142a 0x7bc38d4023893e) (w 0x1c941ee83d70c72 0x14bc086865a804f 0x540618027051e 0x1c03c80e300b6)) (q (w 0x1c0118000802b 0x26e45d34023802a 0x1d7c1ce866f1016 0x274c2958575049a) (w 0xf42698a4e8057 0x9444698a7903d2 0xce24786290f66 0xcc14a880f0499))) (q (q (w 0xac033806b043a 0x5401180cb0186 0x4003807901c6 0x5624f8000800f) (w 0x1e8416580191051 0x1e402d86e50fbe 0x1bbc414801c8033 0x7bc00ec0790d32)) (q (w 0xe741168019018e 0x1bd406186ed0db6 0x49c03c8679002a 0xbe400e4019800e) (w 0x5437a848f11a6 0x6403380130dda 0x7a003c007024e 0x20f4000401387ba)))) (q (q (q (w 0xf4c2e78050802b 0xcfc0cc40198812 0x2c066801b116a 0x4740ba87668037) (w 0x25fc335401d8efe 0x216c00e875b073a 0x1e407189d30a5a 0x7600a8001093e)) (q (w 0x1d9c03c8b410539 0x1adc00d875b017e 0x19c00a8001093e 0x1e1a00ac007003a) (w 0x6e39381c904e6 0x3a00ec02f0cb5 0x2bd416f83d507a6 0xd0435f87770472))) (q (q (w 0x743f882950a62 0x38c00081750036 0x274c29585af0a5e 0x14c43f8400f80f2) (w 0x202c1a280190e36 0x216c00d8131073a 0xa3c29685e10896 0x1e44e9852f01c6)) (q (w 0x3c14783d1087a 0x1e407189d30a5e 0x1e1a007c0070002 0x6e393876d01fa) (w 0x1c6438d82c70e49 0x3f43af401d8d42 0xcdc4c8401f8eaa 0x19c1c4838b06ba))))) (q (q (q (q (w 0x5dc14a89128047 0x7400f839d0046 0x2b7405f80e30036 0x19c10e821700f2) (w 0x3e0038001001e 0x2c08e8a7f0bad 0x6c53f86b48037 0xd9c005842f009e)) (q (w 0x1e400380e312b2 0x72443c400b802a 0xe7400c401b8ec2 0x14b442d83d50262) (w 0x7e0e684dc8033 0x1d7c26384e10166 0x14cc00c8879086a 0x16bc29788170f2e))) (q (q (w 0x25fc33240198a56 0x6c00c8755073a 0x38c000800b0896 0x14b42f0885b000e) (w 0x1e44e9852f102e 0x1d7c00986408017 0x4c49d88788027 0x205c0058175044a)) (q (w 0x38c4ac89d30a5e 0x1672005c01500f2 0x1d840e4876d10ee 0x66036898c8027) (w 0x183c00982c70c41 0x1822009c6290c3e 0xe740098601044a 0x6430f86291486)))) (q (q (q (w 0x2c033806b116e 0x3c4ac807901c6 0x2e00a80070002 0x3e0058a550001) (w 0x11242e5831f0d71 0x9a417181cd15b6 0x1f9451484eb09ba 0x16cc20b85ff0f2e)) (q (w 0xf5c091864f0b62 0x1a0c343889d0d22 0x1a4c344867302ea 0x3c251800b000e) (w 0x1a1c1638690801f 0x1a0c00386930ce6 0x4e005800f0d0a 0x4c44e80430d21))) (q (q (w 0x1c00786850d06 0x7c152400b8016 0xb8c17087970b26 0x3542d9841705be) (w 0x47409186570012 0x1a6437c8a911052 0x1bbc03c86fb0de2 0x1bb416386f88013)) (q (w 0x1bec34c86ef0012 0x2c33c887500f2 0x743934007800e 0x2a0405081d08013) (w 0x3e4129861311f2 0x2dec003400b9502 0x424f8088801f 0x8a40004013800e)))))) (q (q (q (q (q (w 0x23240a54015800e 0x127c3ad843b0806 0x400a806301c6 0x4e00980070126) (w 0x1c007823316e5 0x3404840158026 0x6b448f802d01ce 0x11c127843b0002)) (q (w 0x1b2c005854d017e 0x2e0038013002a 0x2c00380f5001d 0x14c04b8988801b) (w 0x3e343849f0d1a 0x1c005800d01d6 0x5d434240138002 0x2274009862f1442))) (q (q (w 0x16c031800f0d22 0x1c049800b001a 0x65406940078002 0x3649c80a68017) (w 0x652007c49f014d 0x1c069882f1272 0x424f8003001a 0x20bc005400d800e)) (q (w 0x17cc4d4400b800e 0x27dc01381808027 0x56350871b0e32 0x1c00dc07514bd) (w 0x260415b8010803b 0xf41318870803f 0x16e4527857d0596 0x100c21384350786)))) (q (q (q (w 0x2564042801d003e 0x760068001002a 0x2d200fc075000d 0x15d42cc801f14be) (w 0x74377876b049a 0x560068079002a 0x25a416582a10ec1 0x16bc03f807501a2)) (q (w 0x6043b0401d886a 0x7443882df0d86 0x10d404685b90afa 0x1e40048a410036) (w 0x21dc08586648037 0x6c377876b0eda 0x400380150012 0x1c005803f00f2))) (q (q (w 0x1fa2004c0070026 0x68c45d86c50102 0x6640ca81a1034a 0x17c02c8921006e) (w 0x2449c8015800e 0x56a004c007001a 0x21b404c400d820e 0x24006812903aa)) (q (w 0x24dc0774009800e 0x24dc008400d8072 0xc00680690076 0x2403d8001093e) (w 0x1c009800b000e 0x127c00a85be801b 0x3402f89210002 0xa644794011800e))))) (q (q (q (q (w 0x1bb43b086410ebe 0x16cc2d1879710c2 0x1e452f84350b5e 0xe7407b401580b6) (w 0x3b437787550c86 0x21dc03c82f7002a 0x16400887c500b6 0x24003800d021e)) (q (w 0x248431880368023 0x44006893900be 0x1fc00c4015800e 0x1f1401b8b49157e) (w 0x3402f8921002a 0x24008805b000e 0x1424989e88013 0x39403780b908fe))) (q (q (w 0x2c01f8006800b 0x4606d8000801b 0x2eac38c881d0e49 0x562ab86390e4e) (w 0x144f58455096d 0x16072806f0172 0x12dc25a845b150d 0x19044b1862c8033)) (q (w 0x151c0dd809d0c9a 0x2eb43e784430b86 0xcdc10f80a90042 0x344233808f00ce) (w 0x153c2cc860704b6 0x15d405182f508f2 0x69c0e181cf0962 0x8b407d81d91702)))) (q (q (q (w 0x140f080450032 0xc008800d002a 0x26ec0008079093e 0x1a001c00b000e) (w 0x2a001c0030026 0xc03a815901d2 0x1245234003800e 0xa4005805700e2)) (q (w 0x24003815902b6 0x1403a800a800b 0x1c0ac815b0052 0x2e4dd8006800b) (w 0x1d4055849f0049 0xdfc4f6806f01e6 0x56c01480090002 0x1c002800302b2))) (q (q (w 0x22c05f40038016 0xc00081e3001e 0x2452380070012 0x16003800300b2) (w 0x65424f80310b7d 0x248402f80050f8a 0x400380090006 0xe18b8001802e)) (w 0xc1c283190001 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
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
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1107 82),(R (R Z2328 u111 111) u125 125),Z3875⟩,⟨(R u103 Z336 103),Z1349,(R (R u117 Z2749 117) u119 119),Z3968⟩,⟨Z600,(R (R Z1631 u31 31) u64 64),Z3317,Z4052⟩,⟨Z794,(R u98 Z1948 98),Z3632,Z4164⟩⟩,⟨⟨(R u1 Z102 1),Z1158,Z2363,Z3909⟩,⟨(R u1 Z411 1),Z1413,(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55),Z3987⟩,⟨Z632,(R u34 Z1720 34),Z3439,Z4075⟩,⟨(R u82 Z901 82),Z2088,Z3724,(R u82 Z901 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1216,Z2488,Z3930⟩,⟨Z455,(R Z1494 u95 95),(R (R Z2935 u59 59) u61 61),(R Z4014 u124 124)⟩,⟨(R Z668 u78 78),Z1799,Z3498,(R Z4100 u124 124)⟩,⟨(R Z964 u91 91),(R u98 Z2158 98),Z3773,(R Z964 u91 91)⟩⟩,⟨⟨Z262,Z1267,(R u123 (R u115 Z2635 115) 123),(R (R Z3950 u78 78) u107 107)⟩,⟨Z530,Z1519,(R (R Z3094 u59 59) u64 64),Z4033⟩,⟨Z778,(R u103 Z1880 103),Z3579,Z4132⟩,⟨Z1023,Z2240,Z3835,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1115 82),Z2332,Z3895⟩,⟨Z343,(R (R Z1367 u31 31) u59 59),Z2767,Z3973⟩,⟨Z615,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3325,Z4058⟩,⟨Z830,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3641,Z830⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1180 u95 95) u119 119),(R Z2378 u78 78),(R Z3916 u124 124)⟩,⟨(R u1 Z423 1),Z1432,(R u55 Z2863 55),Z3992⟩,⟨Z639,(R u98 Z1735 98),Z3458,(R Z4081 u107 107)⟩,⟨(R u82 Z909 82),Z2117,Z3739,(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1223,(R u34 (R u18 Z2560 18) 34),(R Z3937 u121 121)⟩,⟨(R Z484 u2 2),(R (R Z1499 u95 95) u125 125),Z2968,Z4018⟩,⟨Z694,(R u40 (R u34 Z1810 34) 40),Z3521,(R Z4116 u107 107)⟩,⟨(R u18 Z981 18),(R (R Z2191 u47 47) u59 59),Z3799,(R u18 Z981 18)⟩⟩,⟨⟨Z302,(R u18 Z1299 18),Z2647,(R Z3954 u78 78)⟩,⟨Z543,Z1530,Z3197,(R Z4037 u91 91)⟩,⟨Z782,(R u103 Z1893 103),Z3591,(R Z4138 u121 121)⟩,⟨Z1051,(R (R Z2270 u107 107) u124 124),Z3842,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1130,Z2339,Z3899⟩,⟨Z347,Z1399,(R u117 Z2782 117),(R Z3979 u124 124)⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),Z3335,Z4064⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2026 40),Z3651,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1187,Z2435,Z3921⟩,⟨(R u65 Z440 65),Z1447,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3998⟩,⟨Z658,(R u98 Z1740 98),Z3465,Z4085⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2131 34),Z3759,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1227,(R u98 (R u82 Z2586 82) 98),(R Z3941 u78 78)⟩,⟨Z513,Z1504,Z2990,(R Z4023 u107 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1815 34),Z3539,(R (R Z4122 u107 107) u124 124)⟩,⟨(R u82 Z998 82),Z2223,Z3817,(R u82 Z998 82)⟩⟩,⟨⟨(R Z323 u39 39),(R u82 Z1316 82),(R u115 Z2679 115),(R Z3960 u78 78)⟩,⟨(R (R Z564 u91 91) u107 107),Z1541,(R (R Z3201 u61 61) u64 64),(R Z4042 u91 91)⟩,⟨Z786,(R u34 Z1910 34),Z3596,Z4146⟩,⟨(R u117 Z1064 117),(R (R Z2299 u47 47) u61 61),Z3859,(R u117 Z1064 117)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u55 Z1142 55),Z2356,Z3903⟩,⟨(R (R Z404 u80 80) u104 104),Z1404,Z2793,(R Z3983 u91 91)⟩,⟨Z626,(R u98 (R u65 Z1692 65) 98),Z3385,Z4069⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,Z3716,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z175,Z1211,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3925⟩,⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),(R (R Z2911 u104 104) u128 128),Z4010⟩,⟨Z664,(R (R Z1769 u39 39) u51 51),Z3491,Z4096⟩,⟨(R Z940 u51 51),(R u98 Z2145 98),Z3764,(R Z940 u51 51)⟩⟩,⟨⟨(R u65 Z233 65),Z1234,(R u115 Z2624 115),(R Z3945 u78 78)⟩,⟨Z524,Z1510,(R (R Z3015 u121 121) u124 124),Z4027⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1840 98),Z3572,Z4126⟩,⟨(R u82 Z1009 82),Z2230,Z3823,(R u82 Z1009 82)⟩⟩,⟨⟨Z332,(R u82 Z1329 82),(R u117 Z2733 117),(R Z3964 u91 91)⟩,⟨Z588,Z1617,(R (R Z3224 u125 125) u128 128),(R (R Z4048 u91 91) u124 124)⟩,⟨Z790,(R u40 (R u34 Z1918 34) 40),Z3616,(R Z4150 u124 124)⟩,⟨(R u18 Z1083 18),Z2311,Z3866,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1109 82),Z2329,Z3876⟩,⟨Z340,(R (R Z1363 u31 31) u59 59),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3970 u107 107)⟩,⟨Z611,(R (R Z1653 u80 80) u95 95),Z3318,(R Z4054 u107 107)⟩,⟨Z795,(R Z1955 u104 104),Z3633,(R (R Z4165 u121 121) u124 124)⟩⟩,⟨⟨(R u1 Z103 1),Z1161,Z2367,Z3911⟩,⟨(R u1 Z417 1),Z1414,Z2859,Z3988⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),Z3445,(R Z4076 u121 121)⟩,⟨(R u82 Z902 82),Z2089,Z3733,(R u82 Z902 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1217,(R (R Z2511 u51 51) u53 53),Z3931⟩,⟨Z459,(R (R Z1495 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),Z4015⟩,⟨(R Z669 u78 78),(R u40 (R u34 Z1800 34) 40),Z3500,Z4101⟩,⟨Z970,(R u98 Z2160 98),Z3774,Z970⟩⟩,⟨⟨Z289,(R (R Z1283 u91 91) u121 121),(R u115 Z2636 115),(R Z3951 u78 78)⟩,⟨Z531,Z1520,(R (R Z3096 u59 59) u64 64),(R Z4034 u91 91)⟩,⟨Z779,(R u117 (R u103 Z1881 103) 117),Z3582,Z4133⟩,⟨Z1025,Z2242,Z3837,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1119 82),Z2333,(R Z3896 u78 78)⟩,⟨(R u103 Z344 103),Z1394,Z2773,Z3974⟩,⟨(R Z616 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3327,Z4061⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3642,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1181 u95 95) u119 119),(R Z2379 u78 78),Z3917⟩,⟨(R u1 Z426 1),Z1437,(R u55 (R u40 Z2865 40) 55),(R Z3995 u107 107)⟩,⟨Z643,(R u98 Z1736 98),Z3460,(R Z4082 u107 107)⟩,⟨(R u82 Z910 82),(R u34 Z2122 34),Z3741,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1224,(R u34 (R u18 Z2561 18) 34),(R Z3938 u124 124)⟩,⟨Z488,Z1500,Z2977,Z4019⟩,⟨Z695,(R u40 (R u34 Z1811 34) 40),Z3524,(R Z4117 u107 107)⟩,⟨(R u18 Z983 18),(R (R Z2193 u47 47) u59 59),Z3800,(R u18 Z983 18)⟩⟩,⟨⟨Z308,(R u18 Z1303 18),Z2664,(R Z3957 u78 78)⟩,⟨(R (R Z561 u91 91) u107 107),Z1533,(R (R Z3198 u61 61) u64 64),(R (R Z4039 u91 91) u107 107)⟩,⟨Z783,(R u117 (R u103 Z1894 103) 117),Z3593,(R Z4139 u124 124)⟩,⟨(R u117 Z1053 117),(R (R Z2273 u107 107) u124 124),Z3848,(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u55 Z1133 55),Z2341,Z3900⟩,⟨(R Z400 u80 80),Z1400,(R u117 Z2783 117),Z3980⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),Z3337,Z4065⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 Z2028 40),Z3661,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1190,(R u40 Z2446 40),Z3922⟩,⟨(R u65 Z441 65),Z1452,(R (R Z2907 u119 119) u128 128),Z3999⟩,⟨Z659,(R u98 Z1742 98),Z3467,Z4086⟩,⟨Z917,(R u34 Z2134 34),Z3760,Z917⟩⟩,⟨⟨(R u65 Z225 65),Z1228,(R u98 (R u82 Z2587 82) 98),(R Z3942 u78 78)⟩,⟨Z518,Z1507,Z3010,Z4024⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1827 98),Z3540,(R Z4123 u107 107)⟩,⟨(R u82 Z999 82),Z2224,Z3818,(R u82 Z999 82)⟩⟩,⟨⟨Z328,(R u82 Z1319 82),(R u115 Z2680 115),Z3961⟩,⟨Z565,(R Z1551 u78 78),Z3220,(R Z4043 u91 91)⟩,⟨Z787,(R u34 Z1912 34),Z3613,(R Z4147 u121 121)⟩,⟨(R u117 Z1065 117),(R (R Z2300 u47 47) u61 61),Z3860,(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u55 Z1145 55),Z2357,Z3905⟩,⟨(R (R Z405 u80 80) u104 104),Z1407,Z2794,(R Z3984 u91 91)⟩,⟨Z628,(R u98 (R u65 Z1694 65) 98),Z3417,Z4070⟩,⟨(R u18 Z890 18),Z2067,Z3718,(R u18 Z890 18)⟩⟩,⟨⟨Z184,Z1212,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3926⟩,⟨(R u65 Z449 65),(R (R Z1470 u31 31) u61 61),Z2922,(R Z4011 u121 121)⟩,⟨(R Z665 u78 78),(R u115 (R u103 Z1778 103) 115),Z3493,(R Z4097 u121 121)⟩,⟨(R Z941 u51 51),(R u98 Z2148 98),Z3765,(R Z941 u51 51)⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R u123 (R u115 Z2628 115) 123),(R Z3946 u78 78)⟩,⟨Z525,Z1513,Z3087,Z4030⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1841 98),Z3574,Z4129⟩,⟨(R u82 Z1010 82),Z2231,Z3824,(R u82 Z1010 82)⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1331 82),(R u117 Z2736 117),Z3965⟩,⟨Z590,(R (R Z1628 u31 31) u64 64),(R (R Z3225 u125 125) u128 128),(R Z4049 u91 91)⟩,⟨Z791,(R u34 Z1922 34),Z3618,Z4152⟩,⟨(R u18 Z1089 18),Z2320,Z3868,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1113 82),Z2330,Z3879⟩,⟨(R u103 Z341 103),(R (R Z1364 u31 31) u59 59),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3971⟩,⟨(R Z612 u80 80),(R (R Z1654 u95 95) u128 128),Z3319,Z4055⟩,⟨Z796,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3637,(R Z4166 u121 121)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1177 u95 95) u119 119),Z2369,Z3914⟩,⟨(R u1 Z420 1),Z1415,(R u55 Z2860 55),Z3990⟩,⟨Z634,(R u98 Z1731 98),Z3452,(R Z4077 u124 124)⟩,⟨(R u82 Z903 82),Z2097,Z3735,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1218,(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨Z460,(R (R Z1496 u95 95) u125 125),Z2965,Z4016⟩,⟨Z674,(R u34 Z1801 34),Z3505,(R Z4114 u107 107)⟩,⟨(R u18 Z972 18),(R u98 Z2161 98),Z3793,(R u18 Z972 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R (R Z1285 u91 91) u121 121),(R u123 (R u115 Z2640 115) 123),(R Z3952 u78 78)⟩,⟨Z532,Z1527,Z3177,(R Z4035 u91 91)⟩,⟨Z780,(R u117 Z1886 117),Z3585,Z4134⟩,⟨Z1037,Z2262,Z3840,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1120 82),Z2335,Z3897⟩,⟨(R u103 Z345 103),Z1395,(R Z2776 u53 53),Z3977⟩,⟨(R Z617 u80 80),Z1659,Z3328,(R Z4062 u121 121)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3644,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R Z2380 u78 78),(R Z3918 u78 78)⟩,⟨(R u65 Z434 65),(R (R Z1443 u91 91) u124 124),(R u55 (R u40 Z2869 40) 55),(R Z3996 u107 107)⟩,⟨Z656,(R u98 Z1737 98),Z3462,Z4083⟩,⟨(R u82 Z912 82),(R u34 Z2125 34),Z3756,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1225,(R u98 (R u82 Z2577 82) 98),Z3939⟩,⟨(R (R Z510 u66 66) u78 78),Z1501,Z2978,Z4020⟩,⟨Z724,(R u40 (R u34 Z1812 34) 40),Z3525,(R Z4120 u107 107)⟩,⟨(R u18 Z985 18),(R (R Z2195 u47 47) u59 59),Z3813,(R u18 Z985 18)⟩⟩,⟨⟨Z314,(R u18 Z1305 18),Z2665,(R (R Z3958 u78 78) u121 121)⟩,⟨(R (R Z562 u91 91) u107 107),Z1535,(R (R Z3199 u61 61) u64 64),(R Z4040 u91 91)⟩,⟨Z784,(R u117 Z1898 117),Z3594,Z4140⟩,⟨(R u117 Z1058 117),Z2276,Z3854,(R u117 Z1058 117)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u55 Z1136 55),Z2343,(R Z3901 u91 91)⟩,⟨(R (R Z401 u80 80) u104 104),Z1401,(R u117 Z2787 117),Z3981⟩,⟨Z624,(R u34 (R u1 Z1669 1) 34),Z3339,Z4066⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 Z2029 40),Z3670,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z158,Z1202,(R (R Z2458 u47 47) u64 64),(R Z3923 u91 91)⟩,⟨(R u65 Z443 65),Z1453,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4000⟩,⟨Z660,(R u98 (R Z1745 u66 66) 98),Z3488,Z4090⟩,⟨Z922,(R u34 Z2135 34),Z3762,Z922⟩⟩,⟨⟨(R u65 Z231 65),Z1229,(R u123 (R u115 Z2622 115) 123),(R Z3943 u78 78)⟩,⟨Z519,Z1508,(R (R Z3012 u121 121) u124 124),Z4025⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1828 98),Z3559,Z4124⟩,⟨(R u82 Z1007 82),Z2228,Z3820,(R u82 Z1007 82)⟩⟩,⟨⟨(R u103 Z330 103),(R u82 Z1323 82),(R Z2699 u124 124),Z3962⟩,⟨Z575,(R Z1552 u78 78),Z3221,(R Z4046 u91 91)⟩,⟨Z788,(R u40 (R u34 Z1916 34) 40),Z3614,(R Z4148 u121 121)⟩,⟨Z1070,(R (R Z2302 u47 47) u61 61),Z3861,Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u55 Z1148 55),Z2358,(R Z3907 u107 107)⟩,⟨Z406,Z1411,Z2805,Z3985⟩,⟨Z630,(R u98 (R u65 Z1695 65) 98),Z3420,Z4071⟩,⟨(R u18 Z891 18),Z2076,Z3719,(R u18 Z891 18)⟩⟩,⟨⟨Z186,Z1213,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3927⟩,⟨(R u65 Z450 65),(R (R Z1471 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),(R Z4012 u121 121)⟩,⟨(R Z666 u78 78),(R u115 Z1782 115),Z3495,(R Z4098 u121 121)⟩,⟨(R u115 Z950 115),(R u98 Z2154 98),Z3767,(R u115 Z950 115)⟩⟩,⟨⟨(R u65 Z238 65),Z1248,(R u123 (R u115 Z2629 115) 123),(R Z3947 u78 78)⟩,⟨Z528,Z1515,(R (R Z3092 u59 59) u64 64),(R Z4031 u121 121)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1852,Z3575,(R Z4130 u121 121)⟩,⟨(R u82 Z1011 82),Z2233,Z3825,(R u82 Z1011 82)⟩⟩,⟨⟨Z334,(R u82 Z1332 82),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3966⟩,⟨Z591,(R (R Z1629 u31 31) u64 64),(R (R Z3226 u125 125) u128 128),Z4050⟩,⟨Z792,(R u98 Z1936 98),Z3619,(R Z4162 u121 121)⟩,⟨(R u18 Z1094 18),(R (R Z2323 u111 111) u125 125),Z3873,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1114 82),Z2331,Z3881⟩,⟨(R u103 Z342 103),(R (R Z1366 u31 31) u59 59),Z2753,Z3972⟩,⟨(R Z614 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3321,Z4056⟩,⟨Z797,(R (R (R u103 Z2007 103) u104 104) u119 119),Z3639,(R Z4167 u124 124)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1179 u95 95) u119 119),(R Z2377 u78 78),(R Z3915 u121 121)⟩,⟨(R u1 Z421 1),Z1420,(R u55 (R u40 Z2862 40) 55),Z3991⟩,⟨Z638,(R u98 Z1732 98),Z3456,Z4078⟩,⟨(R u82 Z907 82),(R (R Z2114 u107 107) u121 121),Z3737,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1222,(R u34 (R u18 Z2557 18) 34),Z3936⟩,⟨Z472,(R (R Z1497 u95 95) u125 125),Z2966,(R Z4017 u91 91)⟩,⟨Z675,(R u34 Z1802 34),Z3506,(R Z4115 u107 107)⟩,⟨(R u18 Z974 18),Z2174,Z3794,(R u18 Z974 18)⟩⟩,⟨⟨Z300,Z1288,(R (R u115 Z2643 115) u119 119),(R Z3953 u78 78)⟩,⟨Z539,Z1528,Z3196,(R Z4036 u91 91)⟩,⟨Z781,(R u117 (R u103 Z1892 103) 117),Z3589,Z4137⟩,⟨(R Z1046 u53 53),Z2267,Z3841,(R Z1046 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1129,Z2337,Z3898⟩,⟨(R u103 Z346 103),Z1398,(R u117 Z2781 117),(R Z3978 u121 121)⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),Z3333,(R Z4063 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2025 40),Z3647,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1184,(R Z2381 u78 78),Z3919⟩,⟨(R u65 Z437 65),(R (R Z1444 u91 91) u124 124),Z2898,Z3997⟩,⟨Z657,(R u98 Z1739 98),Z3463,Z4084⟩,⟨(R u82 Z914 82),(R u34 Z2128 34),Z3758,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1226,(R u98 (R u82 Z2583 82) 98),(R Z3940 u78 78)⟩,⟨Z512,Z1503,Z2989,Z4021⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1813 34),Z3536,(R (R Z4121 u107 107) u121 121)⟩,⟨(R u82 Z997 82),(R (R Z2196 u47 47) u59 59),Z3816,(R u82 Z997 82)⟩⟩,⟨⟨Z317,(R u18 Z1306 18),(R Z2670 u51 51),(R (R Z3959 u78 78) u124 124)⟩,⟨(R (R Z563 u91 91) u107 107),Z1539,(R (R Z3200 u61 61) u64 64),(R Z4041 u91 91)⟩,⟨Z785,(R u40 (R u34 Z1906 34) 40),Z3595,Z4145⟩,⟨Z1063,(R (R Z2297 u47 47) u61 61),Z3858,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u55 Z1139 55),Z2345,Z3902⟩,⟨(R (R Z403 u80 80) u104 104),Z1403,(R u117 Z2788 117),Z3982⟩,⟨Z625,(R u98 (R u65 Z1689 65) 98),Z3341,(R Z4068 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z2031 40),Z3697,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z159,Z1210,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3924⟩,⟨(R u65 Z446 65),Z1455,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4009⟩,⟨Z663,Z1746,Z3489,Z4095⟩,⟨Z934,(R u34 Z2137 34),Z3763,Z934⟩⟩,⟨⟨(R u65 Z232 65),Z1231,(R u115 Z2623 115),(R (R Z3944 u78 78) u91 91)⟩,⟨Z522,Z1509,(R (R Z3013 u121 121) u124 124),Z4026⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1839 98),Z3560,Z4125⟩,⟨(R u82 Z1008 82),Z2229,Z3821,(R u82 Z1008 82)⟩⟩,⟨⟨Z331,(R u82 Z1325 82),(R u117 Z2732 117),Z3963⟩,⟨Z584,Z1606,Z3223,(R (R Z4047 u91 91) u121 121)⟩,⟨Z789,(R u40 (R u34 Z1917 34) 40),Z3615,(R Z4149 u124 124)⟩,⟨(R u18 Z1081 18),Z2307,Z3864,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1150 u31 31),Z2361,Z3908⟩,⟨(R u1 Z408 1),Z1412,(R u63 (R u55 Z2815 55) 63),Z3986⟩,⟨Z631,(R u34 Z1719 34),Z3434,Z4072⟩,⟨(R u18 (R Z900 u2 2) 18),Z2086,Z3722,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z187,Z1215,(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z3929 u107 107)⟩,⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),(R Z4013 u124 124)⟩,⟨(R Z667 u78 78),(R u115 (R u103 Z1791 103) 115),Z3496,(R Z4099 u124 124)⟩,⟨(R u115 Z962 115),(R u98 Z2157 98),Z3769,(R u115 Z962 115)⟩⟩,⟨⟨Z249,Z1260,(R u123 (R u115 Z2634 115) 123),(R Z3948 u78 78)⟩,⟨Z529,Z1516,(R (R Z3093 u59 59) u64 64),(R Z4032 u124 124)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1875 u39 39) u53 53),Z3578,(R Z4131 u124 124)⟩,⟨(R u82 Z1012 82),Z2235,Z3833,(R u82 Z1012 82)⟩⟩,⟨⟨(R u103 Z335 103),Z1343,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3967⟩,⟨Z599,(R (R Z1630 u31 31) u64 64),(R (R Z3227 u125 125) u128 128),Z4051⟩,⟨Z793,(R u98 Z1937 98),Z3620,(R Z4163 u124 124)⟩,⟨(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3874,(R u82 Z1103 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
