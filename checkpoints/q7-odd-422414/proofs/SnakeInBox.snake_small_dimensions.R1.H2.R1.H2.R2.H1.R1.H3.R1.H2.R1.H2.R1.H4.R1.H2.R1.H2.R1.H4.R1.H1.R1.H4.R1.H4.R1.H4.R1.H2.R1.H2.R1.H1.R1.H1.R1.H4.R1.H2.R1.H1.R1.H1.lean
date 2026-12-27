import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138548935098396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876141) (lf 13893157006) (lf 134156727894194)) (node (node (lf 43432789794823) (lf 16644522104) (lf 43432789794823) (lf 43432789794823)) (lf 3288686631) (lf 12617996332616565440534) (lf 3285391)) (node (lf 47832447049751) (lf 101717107957911) (lf 139103053766813) (lf 3342661)) (node (lf 85837127663781805736230924) (lf 56630687883271) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (lf 819747502366670982) (lf 63227623530515) (lf 136905641320629)) (node (node (lf 79724190736521) (lf 128656685744206) (lf 79724190736521) (lf 79724190736521)) (lf 7583703085) (lf 8120901717) (lf 3522841)) (node (lf 6715326495144419672198) (lf 103916399648923) (lf 778329) (lf 3490135)) (node (lf 18144022454287) (lf 1035945575462789254) (lf 13355929156955920744490) (lf 3506559))) (node (node (node (lf 110512261177481) (lf 15704809578) (lf 110512261177481) (lf 110512261177481)) (lf 15637881001) (lf 133605092909203) (lf 206716307144792)) (node (node (lf 12013707411) (lf 126458467762266) (lf 12013707411) (lf 12013707411)) (lf 133602810945683) (lf 1117012018962432152) (lf 3162407)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 860261) (lf 3260771)) (node (lf 2214846489) (lf 50033081294923) (lf 139104396091627) (lf 138548129792016))) (node (node (node (lf 11476885643) (lf 126456051843126) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 16443416787) (lf 1711436585126035516)) (node (node (lf 117108525703317) (lf 128658296356966) (lf 117108525703317) (lf 117108525703317)) (lf 16443154611) (lf 990912328639266970) (lf 3506487)) (node (lf 102814874558603) (lf 811075) (lf 127558852821158) (lf 3178861)) (node (lf 319523) (lf 630859) (lf 16175136944) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 12483543070) (lf 1204363) (lf 1204363)) (lf 3691323431) (lf 925775) (lf 68727597867123)) (node (node (lf 87420906365067) (lf 14630469699) (lf 87420906365067) (lf 87420906365067)) (lf 166029477363750) (lf 118761685926086) (lf 3449251)) (node (lf 100615582834835) (lf 828762948696850582) (lf 138553297944732) (lf 3162443)) (node (lf 121506572230797) (lf 118211393167559) (lf 136905372803273) (lf 3449251))) (node (node (node (lf 13355835527) (lf 1523875) (lf 13355835527) (lf 13355835527)) (lf 3288670247) (lf 63228026183699) (lf 139104933028053)) (node (node (lf 792713258540826760) (lf 138552290541646) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030800529) (lf 5973286937) (lf 3359007)) (node (lf 10330573015638421454868) (lf 102816351084699) (lf 729121) (lf 3473755)) (node (lf 10551960966121102950414) (lf 7047028807) (lf 130307900334251) (lf 86871082516496))) (node (node (node (lf 1812062219) (lf 16241680498) (lf 1812062219) (lf 1812062219)) (lf 7181017131) (lf 1089988771796639890) (lf 136905641107641)) (node (node (lf 14161207443) (lf 138553095848026) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 12765570287955625001034) (lf 3359023)) (node (lf 17044376608779) (lf 1135011022429913260) (lf 1908965) (lf 3424615)) (node (lf 2214830105) (lf 50033081278475) (lf 1080994218402152620) (lf 10939990040))) (node (node (node (lf 9887797121270329483274) (lf 136351656640566) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315365933) (lf 14564368533) (lf 139104127525053)) (node (node (lf 17044108140563) (lf 138553901154406) (lf 17044108140563) (lf 17044108140563)) (lf 12685058197) (lf 6241869901) (lf 3375425)) (node (lf 120407194820755) (lf 11953940565911115726914) (lf 1908841) (lf 3285391)) (node (lf 1368227) (lf 7315628109) (lf 64329148555315) (lf 100066027552796)))) (node (node (node (node (lf 1105927) (lf 119857371365406) (lf 1105927) (lf 1105927)) (lf 6912663591) (lf 630801) (lf 68727329415221)) (node (node (lf 113810124972175) (lf 16241279043) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 118761685827734) (lf 3383707)) (node (lf 118208171548823) (lf 136901614297257) (lf 778319) (lf 3490127)) (node (lf 121508719730837) (lf 118210990497927) (lf 8855486620552901755048) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 14362001443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 120410953392339) (lf 9298276040563618513076)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 63225610018867) (lf 136903762043081) (lf 3490079)) (node (lf 101715631349911) (lf 8389107765) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 10805829775) (lf 14564270279) (lf 129758144512170) (lf 113259361976336))) (node (node (node (lf 5033385995) (lf 16912769148) (lf 5033385995) (lf 5033385995)) (lf 129205167038635) (lf 6241820755) (lf 136904768684216)) (node (node (lf 7748434236364146507923) (lf 15705350250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 121510733439179) (lf 3522863)) (node (lf 10404098780955983101962) (lf 12483739806) (lf 57731273482279) (lf 3178857)) (node (lf 2214797329) (lf 99740291179273090748661770) (lf 62129722695729) (lf 117657945423896))) (node (node (node (lf 1171471) (lf 14362820694) (lf 1171471) (lf 1171471)) (lf 11611234445) (lf 9003002018649834406036) (lf 139104060407996)) (node (node (lf 47830836387863) (lf 138554169589866) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 8389369941) (lf 3506497)) (node (lf 120409073868947) (lf 15302557896) (lf 66527500755017) (lf 3482023)) (node (lf 10773348927599370633250) (lf 5302181903) (lf 1666395641519816754) (lf 117658213859356)))) (node (node (node (node (lf 4764852231) (lf 128653464518686) (lf 4764852231) (lf 4764852231)) (lf 100616656707719) (lf 1728595) (lf 112434676543674628493180980)) (node (node (lf 927820697673220230) (lf 119860592590926) (lf 927820697673220230) (lf 927820697673220230)) (lf 7583703081) (lf 5973401673) (lf 3211543)) (node (lf 118208171532435) (lf 833265998702641304) (lf 6376087583) (lf 3293523)) (node (lf 8117414157133615939724) (lf 127007486173319) (lf 59930565173323) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 1876131) (lf 92919001325703) (lf 92919001325703)) (lf 12416589993) (lf 120410819158163) (lf 2039929)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 11289920812058490978322) (lf 136903761928345) (lf 3227941)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 1053968771944571042) (lf 3490145)) (node (lf 18144022470681) (lf 14564270217) (lf 68727060930667) (lf 128652524994576))) (node (node (node (lf 13624254603) (lf 117659958689846) (lf 13624254603) (lf 13624254603)) (lf 1053936882281627786) (lf 7852499029) (lf 68727329235005)) (node (node (lf 117108257235091) (lf 16242221170) (lf 117108257235091) (lf 117108257235091)) (lf 7852236853) (lf 120960977617098) (lf 3359031)) (node (lf 102815008792731) (lf 21475229728) (lf 1612345848116068390) (lf 3359083)) (node (lf 88521357598865) (lf 129207314768011) (lf 132507057856689) (lf 126454038577176))) (node (node (node (lf 2080497675) (lf 15436562534) (lf 2080497675) (lf 2080497675)) (lf 12684992653) (lf 48934106488855) (lf 3187075)) (node (node (lf 47830836371475) (lf 136355683172466) (lf 47830836371475) (lf 47830836371475)) (lf 170427993604118) (lf 8389369885) (lf 3195205)) (node (lf 8043618172539877081226) (lf 56630687899719) (lf 108807456308923179341512744) (lf 3424627)) (node (lf 1417385) (lf 13893189830) (lf 134706483716275) (lf 128653330300956))))) (node (node (node (node (node (lf 1138823) (lf 10603487262) (lf 1138823) (lf 1138823)) (lf 1876149) (lf 113813011087502) (lf 134156727763122)) (node (node (lf 5301723143) (lf 16912957564) (lf 5301723143) (lf 5301723143)) (lf 3288686607) (lf 119311441748167) (lf 3293443)) (node (lf 47832446984199) (lf 12416639143) (lf 139103053717661) (lf 3162439)) (node (lf 121506840682651) (lf 98530627489893313900199942) (lf 132506789404841) (lf 3375481))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 1035927981128999074) (lf 63228026216531) (lf 139104664576213)) (node (node (lf 97316511015053) (lf 131955220676686) (lf 97316511015053) (lf 97316511015053)) (lf 3288670225) (lf 5973385241) (lf 3244315)) (node (lf 7895918115861830975622) (lf 12550824107) (lf 761945) (lf 3539287)) (node (lf 17044242358287) (lf 1646665) (lf 1630362445917274154) (lf 3539327))) (node (node (node (lf 900812294115631238) (lf 16107044899) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749897) (lf 133605361344659) (lf 206716307046488)) (node (node (lf 14161191059) (lf 131956025983066) (lf 14161191059) (lf 14161191059)) (lf 133603213631667) (lf 1117012018828214424) (lf 3162411)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 893029) (lf 3309923)) (node (lf 2214846481) (lf 58829174317131) (lf 132507057873069) (lf 85772107743256))) (node (node (node (lf 13624369291) (lf 128655075131446) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 14295916693) (lf 139104664527069)) (node (node (lf 954862087250813074) (lf 131956831289446) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685090997) (lf 120410617757850) (lf 3522871)) (node (lf 120407060603019) (lf 630857) (lf 1044962122311188646) (lf 3244397)) (node (lf 352291) (lf 7315497035) (lf 132506990739632) (lf 138548666662936)))) (node (node (node (node (lf 1335435) (lf 10603749406) (lf 1335435) (lf 1335435)) (lf 6912548903) (lf 647185) (lf 66528306159701)) (node (node (lf 113809185431691) (lf 15435874371) (lf 113809185431691) (lf 113809185431691)) (lf 166029477363726) (lf 972895731106496662) (lf 3482023)) (node (lf 118207768879251) (lf 101717107974297) (lf 138553297895580) (lf 3342667)) (node (lf 103914654638221) (lf 127007486189767) (lf 136905372803241) (lf 3539321))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 7046766631) (lf 102157552558725185994768402) (lf 139104933028021)) (node (node (lf 792721505079378060) (lf 119861129461846) (lf 792721505079378060) (lf 792721505079378060)) (lf 97318323159184) (lf 8120901657) (lf 3408159)) (node (lf 10330573015638421454856) (lf 846779546229620890) (lf 1585318752055656480) (lf 3490139)) (node (lf 10551960965571011592206) (lf 729161) (lf 130307900137643) (lf 10939924496))) (node (node (node (lf 2885804043) (lf 16643981347) (lf 2885804043) (lf 2885804043)) (lf 7181000715) (lf 1089990970819895442) (lf 136905574121688)) (node (node (lf 12013756563) (lf 15435874405) (lf 12013756563) (lf 12013756563)) (lf 8929061901273753084066) (lf 12765570287955625000986) (lf 3440943)) (node (lf 50029859676187) (lf 1532087) (lf 1941733) (lf 3457383)) (node (lf 2214830105) (lf 58829174300683) (lf 1135037413930598572) (lf 100065759117336))) (node (node (node (lf 86321394720907) (lf 138550679928886) (lf 86321394720907) (lf 86321394720907)) (lf 7315234829) (lf 16443482325) (lf 139104597410012)) (node (node (lf 30238247673875) (lf 131957099724906) (lf 30238247673875) (lf 30238247673875)) (lf 16443220149) (lf 8389369947) (lf 3408193)) (node (lf 102815008776331) (lf 1745097) (lf 66528037642343) (lf 3375473)) (node (lf 1400995) (lf 1695823) (lf 64329148424243) (lf 12483526684)))) (node (node (node (node (lf 1006706695) (lf 10604027934) (lf 1006706695) (lf 1006706695)) (lf 6912532487) (lf 925769) (lf 68727597867093)) (node (node (lf 113810124955787) (lf 16643981379) (lf 113810124955787) (lf 113810124955787)) (lf 401453) (lf 118211594469526) (lf 3178765)) (node (lf 100615582834823) (lf 136901614297241) (lf 778271) (lf 3244369)) (node (lf 6936696433977169445004) (lf 127007083520135) (lf 9150634525732254580904) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 14362632278) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 133605092925651) (lf 9150688575524852891828)) (node (node (lf 1812111379) (lf 128657222615126) (lf 1812111379) (lf 1812111379)) (lf 63225475784723) (lf 119311441666201) (lf 3522847)) (node (lf 101715094462601) (lf 8389107757) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 10671546511) (lf 15638012103) (lf 129758144315562) (lf 117657408552976))) (node (node (node (lf 5033517067) (lf 12483739702) (lf 5033517067) (lf 5033517067)) (lf 129204227498123) (lf 7852433491) (lf 1121530463204868280)) (node (node (lf 46732801187861) (lf 16107044965) (lf 46732801187861) (lf 46732801187861)) (lf 4094074931) (lf 121510733439131) (lf 3162419)) (node (lf 10404368996933625331722) (lf 21475328048) (lf 57731273252903) (lf 3211625)) (node (lf 270361) (lf 129207314800843) (lf 7584194609) (lf 119856968712216))) (node (node (node (lf 1140973575) (lf 14631256154) (lf 1140973575) (lf 1140973575)) (lf 15906218155) (lf 1761367) (lf 1139544861982818492)) (node (node (lf 30238247673863) (lf 133057014022256) (lf 30238247673863) (lf 30238247673863)) (lf 30239992635415) (lf 6241820701) (lf 3522881)) (node (lf 120409073868939) (lf 1630279) (lf 66527500754985) (lf 3506545)) (node (lf 1384611) (lf 43435743043599) (lf 1666395641519685682) (lf 119857237147676)))) (node (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 50033618231379) (lf 112434676557187076642734132)) (node (node (lf 927828394321764490) (lf 13825253454) (lf 927828394321764490) (lf 927828394321764490)) (lf 401425) (lf 8120901719) (lf 3375385)) (node (lf 118209782145171) (lf 1116994424628740264) (lf 6376054863) (lf 3342675)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 58830516477995) (lf 3408255))) (node (node (node (lf 110511187370119) (lf 15435874339) (lf 110511187370119) (lf 110511187370119)) (lf 11879653513) (lf 133604958691475) (lf 66528306077785)) (node (node (lf 3422773267) (lf 138552827412566) (lf 3422773267) (lf 3422773267)) (lf 133602945179827) (lf 1117012018962530504) (lf 3260709)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 1089997568963535010) (lf 3514795)) (node (lf 2214846493) (lf 15638012041) (lf 68726792478765) (lf 131951059927056))) (node (node (node (lf 10403045515) (lf 119858981978166) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 6241820693) (lf 1711436585663037532)) (node (node (lf 99516339626131) (lf 16643981413) (lf 99516339626131) (lf 99516339626131)) (lf 12416622771) (lf 990912328639266970) (lf 3408183)) (node (lf 120407194837147) (lf 581699) (lf 1612345298024710182) (lf 3391851)) (node (lf 88521223381137) (lf 119860593516682) (lf 16175169768) (lf 128653061865496))) (node (node (node (lf 43432789794827) (lf 15704997994) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 12617996333166656897094) (lf 3195139)) (node (node (lf 47832446984211) (lf 138554706460786) (lf 47832446984211) (lf 47832446984211)) (lf 1396146124410372118) (lf 105181121517887267174711324) (lf 3227973)) (node (lf 1286173) (lf 56630687948871) (lf 108807751456828358694338600) (lf 3506547)) (node (lf 1482921) (lf 113813011087502) (lf 134706483585203) (lf 131951865233436))))) (node (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (lf 1026919682631073954) (lf 647245) (lf 133605831098546)) (node (node (lf 5301854223) (lf 13825065027) (lf 5301854223) (lf 5301854223)) (lf 3288653839) (lf 119311441748119) (lf 3326211)) (node (lf 84023517546404981246148614) (lf 12282388631) (lf 138553297944788) (lf 3211591)) (node (lf 86322065875085) (lf 98531217785703672605851654) (lf 136904835915977) (lf 3408249))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 1035920284480454790) (lf 50033618214931) (lf 139104664576181)) (node (node (lf 6493974569610265067656) (lf 133054732320846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703081) (lf 66526426865689) (lf 3391773)) (node (lf 7896026205551422750854) (lf 12550824091) (lf 6241853473) (lf 3359067)) (node (lf 10551960966121102983190) (lf 598087) (lf 1630361895557480490) (lf 83572547584016))) (node (node (node (lf 900812294652502150) (lf 16107462768) (lf 900812294652502150) (lf 900812294652502150)) (lf 8560118009301034123400) (lf 1089990970954121427) (lf 136905641238745)) (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 133602945163411) (lf 1794139) (lf 3244331)) (node (lf 1269787) (lf 139100905906333) (lf 958565) (lf 3342691)) (node (lf 2214846481) (lf 58829979623499) (lf 139104127639725) (lf 86871619387416))) (node (node (node (lf 13624500363) (lf 131953610063926) (lf 13624500363) (lf 13624500363)) (lf 3288702989) (lf 14832836821) (lf 139104664527037)) (node (node (lf 954862087519248530) (lf 133056342933606) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 1810525) (lf 3277117)) (node (lf 120409073885339) (lf 827469) (lf 127558852591782) (lf 3309933)) (node (lf 417827) (lf 761933) (lf 1990771) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 113260301500446) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 7583948817) (lf 66528306159669)) (node (node (lf 87420906365063) (lf 15704342595) (lf 87420906365063) (lf 87420906365063)) (lf 166029477330958) (lf 118761685926038) (lf 3514795)) (node (lf 87421443301511) (lf 136901614297269) (lf 778331) (lf 3359055)) (node (lf 121506840682637) (lf 113812943986823) (lf 132506789159081) (lf 3187075))) (node (node (node (lf 13355901063) (lf 13825064995) (lf 13355901063) (lf 13355901063)) (lf 3288670217) (lf 102158438002440724053245970) (lf 136905641074869)) (node (node (lf 792721505079378056) (lf 14362124374) (lf 792721505079378056) (lf 792721505079378056)) (lf 131953275011240) (lf 136903762043093) (lf 3440927)) (node (lf 84122774184073) (lf 1548349) (lf 1859683) (lf 3539291)) (node (lf 10805829787) (lf 860233) (lf 129207851638955) (lf 100065222246416))) (node (node (node (lf 5033287691) (lf 16644333688) (lf 5033287691) (lf 5033287691)) (lf 10994736873683535806474) (lf 1744981) (lf 136905574121656)) (node (node (lf 14161240211) (lf 15436914790) (lf 14161240211) (lf 14161240211)) (lf 8929043885775664726162) (lf 12765570287955624935450) (lf 3457327)) (node (lf 50029859659795) (lf 1532063) (lf 2007269) (lf 3506535)) (node (lf 270365) (lf 58829979607051) (lf 1135039063399366828) (lf 12483493912))) (node (node (node (lf 95118293082253) (lf 1523779) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 14832803989) (lf 139104597409980)) (node (node (lf 17044108140551) (lf 133056611369066) (lf 17044108140551) (lf 17044108140551)) (lf 16443154581) (lf 6241869853) (lf 3440961)) (node (lf 120407194820747) (lf 1876169) (lf 62129454243913) (lf 3408241)) (node (lf 1466531) (lf 5302214727) (lf 63228563054643) (lf 10469531676)))) (node (node (node (node (lf 1543626759) (lf 15369224222) (lf 1543626759) (lf 1543626759)) (lf 56628540137479) (lf 925713) (lf 68727597867061)) (node (node (lf 113810124955783) (lf 16912449603) (lf 113810124955783) (lf 113810124955783)) (lf 7583703085) (lf 1777753) (lf 3211535)) (node (lf 118207768879239) (lf 136901614280857) (lf 6376087639) (lf 3162451)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 9150666052578913616040) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 14630469667) (lf 92918464454791) (lf 92918464454791)) (lf 11342766217) (lf 118211795902611) (lf 9298262528114529304756)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 63225610002451) (lf 136903762043033) (lf 3178789)) (node (lf 119307280490633) (lf 8389107741) (lf 106994141370980030466244642) (lf 3408225)) (node (lf 720663361889681550) (lf 13490512009) (lf 129207784521898) (lf 119856431841296))) (node (node (node (lf 9597722763) (lf 12214362166) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 6241853525) (lf 2072701)) (node (node (lf 10182981059645284720658) (lf 16108003440) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 7852171315) (lf 121510733373595) (lf 3277107)) (node (lf 87421711769747) (lf 21475328032) (lf 1612345848116297798) (lf 3309929)) (node (lf 270353) (lf 120410416439435) (lf 7584161841) (lf 10201374744))) (node (node (node (lf 2080514063) (lf 1523813) (lf 2080514063) (lf 2080514063)) (lf 12685025453) (lf 48934106587207) (lf 3129438)) (node (node (lf 47832447000599) (lf 136355548954736) (lf 47832447000599) (lf 47832447000599)) (lf 170427993702438) (lf 8389369933) (lf 3547567)) (node (lf 6862900449933387776138) (lf 47834058006599) (lf 66528037642313) (lf 3539313)) (node (lf 1417379) (lf 12322848423038629232654) (lf 1666395090623021106) (lf 10469810204)))) (node (node (node (node (lf 4764917767) (lf 133051511095326) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 63227757764691) (lf 139104933028083)) (node (node (lf 927828394254614662) (lf 15369617486) (lf 927828394254614662) (lf 927828394254614662)) (lf 925745) (lf 5973401625) (lf 3424537)) (node (lf 118208171532423) (lf 12685107379) (lf 6376054815) (lf 3359063)) (node (lf 8117414157133615890572) (lf 963883583378350214) (lf 1630362445917470794) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 15436374118) (lf 92919001391241) (lf 92919001391241)) (lf 15637815465) (lf 133605361377491) (lf 1693419988130267224)) (node (node (lf 5570256915) (lf 14630559834) (lf 5570256915) (lf 5570256915)) (lf 102816485367955) (lf 977398781112287384) (lf 3309861)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 1089999767986790562) (lf 3539297)) (node (lf 2214846493) (lf 1044953874296258696) (lf 110016382146554406048989228) (lf 133050571571216))) (node (node (node (lf 11476787339) (lf 12214640694) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 14564368595) (lf 1711436585663037500)) (node (node (lf 117108525670547) (lf 16644874360) (lf 117108525670547) (lf 117108525670547)) (lf 12685058227) (lf 120960977617050) (lf 3424567)) (node (lf 102814874558611) (lf 614467) (lf 128108608643271) (lf 3457387)) (node (lf 88521290514584) (lf 128656686538890) (lf 132506990739632) (lf 131951596797976))) (node (node (node (lf 5301723147) (lf 16107651184) (lf 5301723147) (lf 5301723147)) (lf 15906218125) (lf 12617996333166656897046) (lf 3227907)) (node (node (lf 30238650327047) (lf 138555109113976) (lf 30238650327047) (lf 30238650327047)) (lf 12416639155) (lf 139103053766869) (lf 3260741)) (node (lf 51131384569877) (lf 47834057990151) (lf 108807751488355205353373736) (lf 3309941)) (node (lf 1876137) (lf 113813011087502) (lf 133605898215603) (lf 133051376877596))))) (node (node (node (node (node (lf 1335431) (lf 100066161770526) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 647241) (lf 2007157)) (node (node (lf 81605370651179753903570950) (lf 14362001475) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 2886000655) (lf 118211661586583) (lf 3350935)) (node (lf 87421443301523) (lf 12282290327) (lf 121510666338460) (lf 3342663)) (node (lf 121506572230805) (lf 98531217821732469624815622) (lf 136904835915945) (lf 3424633))) (node (node (node (lf 11208351879) (lf 1523747) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 63227757748243) (lf 134706483601589)) (node (node (lf 720655664502898824) (lf 136353267253326) (lf 720655664502898824) (lf 720655664502898824)) (lf 132503030833297) (lf 8120901705) (lf 3490077)) (node (lf 1253401) (lf 12550758555) (lf 761889) (lf 3391835)) (node (lf 10551960966121102983182) (lf 5973286983) (lf 130307900334283) (lf 85771570872336))) (node (node (node (lf 1138699) (lf 16241279011) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 981902380739747986) (lf 136905641238713)) (node (node (lf 12013723795) (lf 136354072559706) (lf 12013723795) (lf 12013723795)) (lf 133603213598867) (lf 51133398278171) (lf 3309867)) (node (lf 17044376608787) (lf 851282596235411612) (lf 1876195) (lf 3359079)) (node (lf 270367) (lf 58829979639883) (lf 139104396091565) (lf 10200834072))) (node (node (node (lf 7453250302387237781643) (lf 133053121708086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315267629) (lf 16443449557) (lf 139104664395965)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 6241869909) (lf 3350935)) (node (lf 102815008776339) (lf 827477) (lf 127008761233574) (lf 3342701)) (node (lf 811043) (lf 893005) (lf 64329148555347) (lf 10940022812)))) (node (node (node (node (lf 89070240874630) (lf 117658348077086) (lf 89070240874630) (lf 89070240874630)) (lf 3691307015) (lf 925773) (lf 68727329415253)) (node (node (lf 113809185431687) (lf 16107044931) (lf 113809185431687) (lf 113809185431687)) (lf 166029074677774) (lf 972895731106496662) (lf 3547567)) (node (lf 100615985504407) (lf 101717107875993) (lf 778327) (lf 3457359)) (node (lf 121506572181645) (lf 127008023060679) (lf 136904835670185) (lf 3219847))) (node (node (node (lf 13356032135) (lf 13825761358) (lf 13356032135) (lf 13356032135)) (lf 7046832169) (lf 102158438020455122562727954) (lf 139104664330421)) (node (node (lf 792721505079361672) (lf 15369683030) (lf 792721505079361672) (lf 792721505079361672)) (lf 1466419) (lf 119311441764505) (lf 3473695)) (node (lf 101715094462613) (lf 4094074909) (lf 63229100089443) (lf 3244381)) (node (lf 10805829783) (lf 7047159881) (lf 129758144512202) (lf 12483428368))) (node (node (node (lf 2885902347) (lf 16912449571) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 5973385299) (lf 136905573990584)) (node (node (lf 14161436819) (lf 15704342629) (lf 14161436819) (lf 14161436819)) (lf 8929061900174174208146) (lf 12765570287405265141786) (lf 3506479)) (node (lf 50029859659787) (lf 1499295) (lf 1892455) (lf 3539303)) (node (lf 2214797329) (lf 99739700883462732043010058) (lf 1974385) (lf 113259898847256))) (node (node (node (lf 94568470126730) (lf 13825949774) (lf 94568470126730) (lf 94568470126730)) (lf 12684992683) (lf 16443416725) (lf 139104597278908)) (node (node (lf 30238650343447) (lf 136355146301546) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424759956) (lf 68725718605853) (lf 3473729)) (node (lf 120409073901723) (lf 1876181) (lf 62129454243881) (lf 3457393)) (node (lf 1859747) (lf 5302214671) (lf 1666395641519816786) (lf 113260167282716)))) (node (node (node (node (lf 2617368583) (lf 126454441230366) (lf 2617368583) (lf 2617368583)) (lf 88859811120682653817520134) (lf 12396716463577138528272) (lf 112434528969722038816768052)) (node (node (lf 711647915559436422) (lf 117661569302606) (lf 711647915559436422) (lf 711647915559436422)) (lf 401449) (lf 5973401685) (lf 3277077)) (node (lf 118209782161559) (lf 136901614182553) (lf 6376087631) (lf 3277139)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 1925227) (lf 3359103))) (node (node (node (lf 110510650499207) (lf 14631067738) (lf 110510650499207) (lf 110510650499207)) (lf 15637749927) (lf 133605361361107) (lf 9298276040562678857908)) (node (node (lf 3422740499) (lf 133055269191766) (lf 3422740499) (lf 3422740499)) (lf 11289650596080848748562) (lf 136903762026649) (lf 3195173)) (node (lf 119307817394313) (lf 11658900734476825231388) (lf 133606435250403) (lf 3440993)) (node (lf 1318945) (lf 15638143177) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 11476770955) (lf 113261912113206) (lf 11476770955) (lf 11476770955)) (lf 837764100167843978) (lf 7852466261) (lf 68727329366077)) (node (node (lf 86321931657363) (lf 16241279077) (lf 86321931657363) (lf 86321931657363)) (lf 4094074901) (lf 120410684874907) (lf 3309875)) (node (lf 87421711769739) (lf 175925887369248) (lf 1612345848116297766) (lf 3342697)) (node (lf 88521357631633) (lf 129206509461643) (lf 1657386792527921200) (lf 15369175064))) (node (node (node (lf 5301739535) (lf 1876154) (lf 5301739535) (lf 5301739535)) (lf 15906250925) (lf 48934106587159) (lf 3162371)) (node (node (lf 30238650327059) (lf 138554572243056) (lf 30238650327059) (lf 30238650327059)) (lf 170427993702422) (lf 6241755165) (lf 3178821)) (node (lf 8043492070650799079562) (lf 56630151028807) (lf 66528037642281) (lf 3391859)) (node (lf 1482915) (lf 113813078204559) (lf 134706483716307) (lf 126454307012636)))) (node (node (node (node (lf 9597689991) (lf 136350046027806) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 63228026200147) (lf 136905641320661)) (node (node (lf 1187857) (lf 126457662455886) (lf 1187857) (lf 1187857)) (lf 7583703057) (lf 66526426882073) (lf 3490073)) (node (lf 118209782145159) (lf 12685107355) (lf 6375989279) (lf 3424599)) (node (lf 1302559) (lf 1035941177416278150) (lf 1630362445917470762) (lf 3473791))) (node (node (node (lf 110511187435657) (lf 15704342563) (lf 110511187435657) (lf 110511187435657)) (lf 12416524425) (lf 120410953375891) (lf 206716307144808)) (node (node (lf 5570453523) (lf 15369715802) (lf 5570453523) (lf 5570453523)) (lf 133603213615283) (lf 1117012018962530456) (lf 3326245)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 827491) (lf 3162467)) (node (lf 2214846489) (lf 1663051) (lf 110016824881924623227781164) (lf 136349106503696))) (node (node (node (lf 13624270987) (lf 15369420854) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 14832804051) (lf 1711436585662906428)) (node (node (lf 99516339658901) (lf 16912449637) (lf 99516339658901) (lf 99516339658901)) (lf 12148170901) (lf 120960977551514) (lf 3473719)) (node (lf 120407060603027) (lf 680003) (lf 127558852821190) (lf 3539307)) (node (lf 88521290514576) (lf 128657491845258) (lf 16175169712) (lf 133051108442136))) (node (node (node (lf 2080497671) (lf 16241868914) (lf 2080497671) (lf 2080497671)) (lf 8707709976289488486540) (lf 12617996333166656798742) (lf 3260675)) (node (lf 47830836371463) (lf 101717107957927) (lf 121510733455517) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 56630151012359) (lf 136905372803303) (lf 3342709)) (node (lf 1482925) (lf 13893189774) (lf 134156727894226) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229a47fc43d0911 0x1d1a480c8f50812 0x1e6435447478f32 0x694481c6e90d53) (w 0x241e02e83fe920b 0x1ba2484c4ab0fb1 0x1a3c379490b8f32 0x239a486c3590de7)) (q (w 0x1a3437849099212 0x1e1a487c6b106b2 0x244e37689118f12 0x100248ac3590c7e) (w 0x14dc2af4917804a 0x246e25983709233 0x1cda364c7990d91 0x247e3c3891d8f12))) (q (q (w 0x1cca490c56b0c79 0x1e5c33a49238d52 0x1e643c146918d22 0x1a243c38640924b) (w 0x249e3cc87968f0f 0x1e0a494c6750e66 0x24842aa892b8e8e 0x10543d4492d8ad6)) (q (w 0x1cc435e492f9036 0x24c61b481f10dfe 0x156c499c68b0e95 0x249e4938782926b) (w 0x1e0c31f49378cea 0x249649286d89273 0xfe249dc3d309b1 0xe541fc493d86e6)))) (q (q (q (w 0x250611b8594927f 0xffa4a1c05f0801 0x251e26f894580b6 0x1a3c359494987aa) (w 0x253604784009297 0x1daa4a7c2110511 0x9c20049518d92 0x255614e835892a7)) (q (w 0x255e46184ed0ff5 0x1e8a4acc7a10ce9 0x1ace35986750d1e 0x256e36687710d5d) (w 0x10024aec3730801 0x1c44ae495f8122 0x258e08a849092c3 0x259628685131021))) (q (q (w 0x259e0f682c7001d 0x25a645583951181 0x18da369c78d0da5 0x15dc2eb496b85ce) (w 0x3bc0d442998532 0xb6c164496d8382 0x9bc139866c92df 0x25ce2e085da92e3)) (q (w 0x180a4bac4b50ca1 0x1e5439a49778c3a 0x20cc00749798f26 0x25f6187813892f7) (w 0x1bc439cc73b0e71 0x1c3e3b8870e92ff 0x1b3c388c73b0e21 0x1a2634486dc8d9f))))) (q (q (q (q (w 0x1b763c987950dd5 0x3a4c0c5151021 0x1c924c1c15f02c6 0x261639987258f32) (w 0x260e414898310e5 0x58441bc837001d 0x260e4c1816502ba 0x3a428c851001d)) (q (w 0x5540ab88299052 0x1e763ce8674930f 0x1b3248dc4af1235 0x1bbc14689898d16) (w 0x225c049800e9317 0x2636288850f1066 0x263e406851d112d 0x263c28f851b101d))) (q (q (w 0xdc441c800e931f 0x1b663cc86d89073 0x1ba24c8c92505f1 0x265617c89938db2) (w 0x1ac417c868d0dc1 0x152c2a6866a932f 0x266e3c4871e9333 0x267e23f899d8d5a)) (q (w 0x1e0c38ec7990e39 0x268e34486ac9343 0x1e7a412c825001d 0x1b3633a86cd0ee2) (w 0x1a3c36849a5851a 0x216424d88688d1f 0x269e38e87328da3 0x1ac24d4c7950f25)))) (q (q (q (w 0x1a0436a468d8d1a 0x812340c6bb0572 0xda2358c8af1066 0x153433648338dee) (w 0x1a1c35f49ab8a96 0x32426e468783e2 0x26b630e864e8d7f 0xd5a4d7c34d10a5)) (q (w 0x143c43849b192fe 0x26d621f848c9367 0x16c24dbc61d0c01 0x262c1ab49b98a6e) (w 0x1c363cc870c9377 0x10024dec7950e4d 0x187432549bf872a 0x270e38786ae9383))) (q (q (w 0x271645a857f1161 0xba4236819101c9 0xfe402f809688db 0x267c0d449c78802) (w 0x26064c0880e933f 0x260428e85191155 0x27261ea84d89303 0x1e5a4e5c4231181)) (q (w 0x1e5e33a83571216 0x243c0d4490b866a 0x20be417800e921f 0x27362878513101d) (w 0x20624e7c513102d 0x274e40e89d18a5e 0xb7c07249d58a26 0x2766289881493af)))))) (q (q (q (q (q (w 0x17fa4edc5131009 0x6a24eec5470a9a 0x12324adc28d12b6 0x278625789df886a) (w 0x1782112c1e90449 0x1e824f1c231046e 0x1acc0d447a18e76 0x15242a6864c93cb)) (q (w 0x27a61db85e093cf 0xef23b7c68b0edd 0x1e643ac49eb8b02 0x10023ccc7830eb3) (w 0x15a42f049ed8732 0x27c614d835893df 0x27ce14d898b06b1 0x1de24a8c9510bad))) (q (q (w 0x16dc2ef47798f12 0x27de1cb840093eb 0x27e60fc81ff0635 0x88a4fdc2390555) (w 0x1b741aa42238466 0x216c10888c093fb 0x27ce10889f293ff 0x28062ce87590f21)) (q (w 0x190a501c2410779 0x152c2e54a058f06 0x28260168400940f 0x1ad4505c78d0ced) (w 0x92c506c1f10002 0x15a431f4a0f8492 0x284e30586409423 0x21bc40480910f5d)))) (q (q (q (w 0x285e2558640942b 0x1dda50cc609103d 0xa442ef47778f2a 0x286650c88209437) (w 0x250ec3bf0b39 0xffa33bc6790cee 0x2494321467987aa 0x84417c492585f2)) (q (w 0x28861b9848a943f 0x14ea511c2110ab5 0x1b7a29dc1ef0a8e 0x18c2da468b8d16) (w 0xf4c2014a2580c2 0x28a61e983fe944f 0x28ae02e805f0b69 0x228a516c50f112d))) (q (q (w 0x15ac5024a2f882a 0x28ce2e085b09463 0x28d628885131019 0x19aa51bc96507a6) (w 0xcb43374a398c0e 0x17043354a3b8c0e 0x28fe28987c4947b 0x201a520c4151035)) (q (w 0x13f41b84a438a26 0x28b2523c4d9148b 0x10fc2714a2d8a22 0x276c0074a4982e2) (w 0x292e1c483f893b7 0x122a526c4670c65 0x28e2245c91b0216 0x137251cc5ef0b6e))))) (q (q (q (q (w 0x144c40c4a4f82e2 0x1d763b8875c94a3 0x1d6a345c68b0e95 0x16042ed474b8f2a) (w 0x1dc610882f48eb7 0x1782529c5b70b39 0x11ac3384a558522 0x1c563c6871494af)) (q (w 0x1e343844a598dee 0x296e30488a88e13 0x19ba52ec3d309c5 0xa6c3dd4a5f8c52) (w 0x16e43304a61853a 0x29961c4849094c7 0x1d22533c43d09c5 0x254414647498f12))) (q (q (w 0xac017849292a3 0x29ae232837094d3 0xe7c536c3b10919 0x177c11e859294df) (w 0xe5c2494a718bb6 0xdc423284dc94e7 0x29de1d8837094eb 0x192c32882e70c69)) (q (w 0x28e651c859c94f3 0x29ee2ac868b05f1 0x164253ec2db0631 0x29fe325864f0482) (w 0x168a500ca010cc1 0x941fd4a818eba 0x2a164c4828a9507 0x1bda3e4c7c9001d)))) (q (q (q (w 0x1bde1b480011416 0x282e33382eb0c6d 0x29e20f9c1f3001d 0x1802543c64b0a9a) (w 0xa442f14a898a5a 0x2a36233866a9517 0x14e2547c45d09b1 0x1041b845398a8e)) (q (w 0x26c4295404183fa 0x2a4621e848c9363 0x17fa4b1c91b12c5 0x10dc26e8a9388d6) (w 0x2a5e1e983f8952b 0x2a662c784b10c95 0x2a6e32582410c9d 0x1eb2536ca6d0925))) (q (q (w 0x1a040f84a9d80ea 0x694491852a8d03 0x147407881a4953f 0x2a8e16186049543) (w 0x1902552c7950d55 0x1824493c675124e 0x24a6494852a954f 0x1324554c9bd0f35)) (q (w 0x14342758aab8cea 0xf041e486f6955b 0x2ac629b85fe955f 0x137426c806307b9) (w 0xbdc4d181a89567 0x2ad619a83549347 0x2ade2b486070c79 0x11255cc5b90b39))))))) (q (q (q (q (q (q (w 0x178255dc023076a 0x2a943934abd8afe 0x109420d86f68e4f 0x2afe14889ee954b) (w 0x1332560c3590c86 0x172a561c3c70296 0x172e2f085db04ee 0x2bc055801f0089)) (q (w 0x2b161ca8492803f 0x2512563c4eb0999 0x2614295494580c6 0x1cec3bd4ac98996) (w 0x10a3bdc72b0bde 0x1b9c3854acb847e 0x1c2e00083d10d0a 0x1c7e38f891d0a55))) (q (q (w 0x15821fec07107f9 0x101c1b4491d8b06 0x1ac0534acd8e02 0x19d43d08720959f) (w 0x19d2568c47f0f43 0x13e44944ad38f36 0x2b5e275892895ab 0x19d43c987950f35)) (q (w 0xda23cdc65b0f27 0x1e4432e47018e02 0x173410e891c95b3 0x1b74330491d840a) (w 0x2b7604583fe95b7 0x2b42390c73b0e41 0x9544b34ad18202 0x1e7e3cf867495bf)))) (q (q (q (w 0x1b8a570c6f31569 0xbdc3d186e38dea 0xb42464ae38cea 0x74c4944ae58912) (w 0xffc01483f895cf 0x2bae189864e95d3 0x2a0e53983971505 0x2bb6572839f0911)) (q (w 0x2bbe1fc8ae90741 0x1552578c1010349 0x266c23e4af38ad6 0x8cc3284af58e6e) (w 0x158257bc5870ac2 0x180257cc5870436 0xda257dc6210576 0xbc1ce46fb8df6))) (q (q (w 0x2bfe2af8afd8ac2 0x159a580c3990acd 0x192a4a0c55f1282 0x254c2b34b038afe) (w 0x18743354b058732 0x188415d8602960f 0x124c08b84c29613 0x1bfc1b44b0b8912)) (q (w 0x181417086368dff 0x24dc3214b0d8bfe 0x156c115857c926f 0x9b42ef422b8aaa) (w 0x296652c8368961f 0x176a588c4b70c9d 0x1cec3954b138ad2 0x2c560b984e28e57))))) (q (q (q (q (w 0x1552587cb0f0b65 0x40417b4b178ad2 0x11c607084709633 0x16c42d7806507b5) (w 0x19d455484ca9637 0x2c761ca84889553 0x275a58fc57f0bb5 0x7bc29c40c18182)) (q (w 0xb3e0f682ce8a73 0x18ca110c1e90441 0x153431a46338a9a 0x14f60f7853c8c6b) (w 0x95a166c1ed0599 0x7ac12c425783d6 0x18c62a6863084b3 0xb22165c1ed0595))) (q (q (w 0x15344b542c983da 0x18de2a6863692d7 0x16422e4c54b0b91 0x15242ca45918a92) (w 0x17362a585cc8b2b 0x25ba2c9c5490b25 0x7a4111496f83da 0x275e2a68a4c8447)) (q (w 0x15e2505c46b1415 0x151430c45798a82 0xe1e1ad83868c33 0xf3a1e8c35d07a1) (w 0x78c12643cf86ba 0x15ee2a0857a849b 0x186a2bec5410af9 0x151430b461b8a8a)))) (q (q (q (w 0xae60f282b88c2f 0x16fa15bc1e5056d 0x150c2de45bf8a86 0x10be1af842e8b7b) (w 0x10b2215c35f0855 0x78410b442d86be 0xe161ad8384842f 0x14ca1c1c35b0705)) (q (w 0x79c298453383ce 0x14d60f385348a63 0x27324b6c51312d9 0x42c4f0498d931a) (w 0x27ae1c589ea93c3 0x1c2a526c50d158d 0x78c507470b86ba 0x2abe1ae8aae941f))) (q (q (w 0x2a92563c50d15ad 0x14345644aa586be 0x2476003891c9593 0x2341c6830001) (w 0x19ec00046858d0a 0x19f633e80008cf7 0x7c2000c67f0001 0x1adc0f8467f8d6a)) (q (w 0x1ade35c81f08d6b 0x7c235cc6bb03e1 0x1be41b441f18d7a 0xda637e83688d77) (w 0x1a9233ac7a30ce9 0x1e2434e46a58f2a 0x1a7e39d869e8d3b 0x1a82353c73b0d4d)))))) (q (q (q (q (q (w 0x1e3439f46a18dea 0x1bd63c687028d7b 0x1b0a360c78d0d81 0x1e3c33d46c38f1a) (w 0x1ad63c786b48cf7 0x19f235dc78f0d75 0x1e0435b467d8f02 0x1be63c086fa8d6f)) (q (w 0x237dc7690e81 0x1da435c40018ed2 0xda63b483688d73 0x1a0a37ec7310e31) (w 0x1cc437f46838e62 0x1a1637386848dff 0x3a0f4c1e9001d 0x7bc00741f783ee))) (q (q (w 0x7ae0f5800e83df 0x3a0f6c1ed001d 0x20ac00741f583ea 0x1c0e402800e8dcf) (w 0x3a38cc83d001d 0x211400747319092 0x1cfe3f3800e8e77 0x3a3a0c84d001d)) (q (w 0x1eac00747699082 0x1e0038204801f 0x812005c00b0409 0xd84299400d801a) (w 0x14c61b08530840b 0x812299c3610a69 0x14fc29842058a7e 0x14ce29f85328a63)))) (q (q (q (w 0x282a29ac5470a79 0x1474578453d8a9a 0x1e2628e8ad08f03 0xfd23c6c54b1239) (w 0x1c3c26784810346 0x1e743cf89bd1336 0x87c164478f95a6 0x7e42c985e08f2b)) (q (w 0x1e8e5388a0704ee 0x7b23d5c30112dd 0x18023f3c00b000e 0x24c2402c447019e) (w 0x1ba2415c5710ae6 0x1a0c36b483d8d22 0x19044d0847c9083 0x212622f8a92908b))) (q (q (w 0x213630084610c09 0x24761fa89c3034d 0xfe44d0c05f07bd 0x9dc5034a0b8802) (w 0x1722549c5db0bc2 0x1a12568c66f04f6 0x2b5e0d480ff01f2 0xffa578c3330d0d)) (q (w 0x187c5814b21877e 0xdf41ba86f69647 0x2c96296859c86eb 0xd5a593c83d06b1) (w 0x17412c4adb95b6 0x1ace35981a49653 0x244e1ac89130c85 0x177c2ed82910ad2))))) (q (q (q (q (w 0x2cb6342871a9657 0x2a22597c0e70369 0x15fc2e54a89855e 0x16dc1488ada9663) (w 0x2b6e2bf85db0bc2 0x124a1e7c053079d 0x10a45574b338736 0x211607a8844966b)) (q (w 0x196a59bc83d06a9 0x26a426485ef0b32 0x2ce638783f48b33 0x17c00183a10801) (w 0xd5259dcaef07be 0x170c2ef4b3d9206 0x2d061a0866e967f 0x2d0e2da82730b99))) (q (q (w 0x3d423e4b458b5e 0x16f437f8764968f 0x1d4c2bc426984d2 0x1e6455c46b58d6a) (w 0x1e66304852f1242 0x2d2634287070709 0x18a4568cad10cd5 0x2d36314866a9697)) (q (w 0x12325a7c3d31689 0x13bc2654b518832 0xbac3384b538296 0x1dee3bd84c896ab) (w 0x16fa5abc0290925 0x10b2130c59d04c2 0xf1c5554a5994b2 0x2d66088848c9557)))) (q (q (q (w 0x19c45adc50306e1 0x2d7e29685f496bb 0x2d862ef82750ce1 0x11c6311843308e1) (w 0x2a323b3c6870ecd 0x74c1aa4a8d88ca 0x2d9620c848896c7 0x124424480c90895)) (q (w 0x2da63b185bc96cf 0x2dae1c785810abd 0x2daa5b6c0e70919 0xecc2ed4b6f8a6e) (w 0x2dce088849096e3 0x2c325bac38f0921 0x541fa4b778a6e 0x16ba1bec37d08fe))) (q (q (w 0x10cc2ff4b798a6e 0x2df610d856496f7 0x15925bdc62316f5 0x18943004b7f871e) (w 0x2e0e2e08ab29703 0x11ec23f80b9085d 0x2e1e1ec84de970b 0x56c26e4b8982c6)) (q (w 0x1be439784fa9717 0x1cbe20c85fe89f7 0x17c42f780bf0855 0x2cce08f8b32971b) (w 0x12225c7c6870ead 0x25e42954b91871e 0x25fc29549798cbe 0x29b4183856492ff)))))))) (q (q (q (q (q (q (q (w 0x2e1a5c9c38f0b02 0xecc2b04b8782e6 0xc7c3384b958ace 0x2bd657a852a972f) (w 0x1bda5ccc2910159 0xe6c2484b9b80f6 0x2e7e5b88488973b 0xbda5d0c3b712e5)) (q (w 0x2e845cf4ba3855e 0xafc3004b9f8b82 0x17dc3364ba58c4a 0x2ea606b80d0974f) (w 0x11225d3cba71635 0x2a4a5d5c4df019a 0x242234bad876e 0xdec23d4baf87b6))) (q (q (w 0x2ece20c847a9763 0x137a5dac0e716a1 0xf7426f4bb7877e 0x2acc2248009019a) (w 0x249c51d83549773 0xdc251dc6750de6 0x4742484bbb89fe 0x2efe2e08b1e977b)) (q (w 0x8825e0c3910921 0xefc51c4bc3805e 0x28e626e84df0832 0x2f0e2b08bc30abd) (w 0x158457b86510606 0x109c07c84808607 0x2f1e2c48370978b 0xdc25cdc4051735)))) (q (q (q (w 0x157a5e4c4b1095a 0xec457f4bcb8b0a 0x12dc1b84bcd8abe 0x11ac53c4bcf8972) (w 0x29e25e8c57f1606 0x136253cc36b0b12 0x15fc1814bab9756 0x2f5619d866e97a7)) (q (w 0x1de42f74bd78c56 0x10645ac4bd98f3a 0x2f7611c85e097b7 0x192c5efc5690ab1) (w 0x2f8e186864e97c3 0x19c2175c2eb0c69 0x2f9e2e28be5868a 0x1942188c3110ca1))) (q (q (w 0x2fa62c585dd0472 0xf40a04beb8b82 0x2fbe2b4897297db 0x2ec259ac41f1669) (w 0x1e863d08bb18846 0x2f0a5f1c62117c5 0x110c3024bf195ee 0xc0e29b830297e7)) (q (w 0x6922f1c2a70bc5 0xafc3014bf581de 0xd042834bf78c42 0x2fe630e8b070cda) (w 0xdc25fdc5c70cd9 0x20142ff4bfd886e 0x2ffe11e8590900b 0x2bba600c3950abd))))) (q (q (q (q (w 0x24ea601c3f90762 0xd8c1c24c0588ba 0x2d4342870b0e0e 0x1324265801d00a2) (w 0x95a1b1c47d08f6 0x8a4498470784e6 0xcac2d585de8e17 0xe5c48b8490980f)) (q (w 0xdac3148a7e9813 0x303604584029817 0xf46419870907a1 0x17bc2fa82d50c35) (w 0x303e15385de8c37 0xf541fc4c118b86 0x2d1e24e8b469827 0xdc260ac2a50d0d))) (q (q (w 0x2d341b84b4b9696 0x52456b4b4d948a 0x2eec26f4ad7834e 0x184415885f0982f) (w 0x11ec00e83849833 0x108c1b14c1b88fa 0xdac1c48b6686c7 0x241e48385b4983b)) (q (w 0x11946024c1f87ae 0x30861c583f8980b 0x342611c3d3127d 0x182432f40d981b2) (w 0x247e48f852a984b 0x3052613c36b0a0d 0x8342ab42a18542 0x17ac17b4c158ae6)))) (q (q (q (w 0x30ae08081a89853 0x30b637f877d0c2d 0x1372617c0710801 0x30ce3018c318196) (w 0x2ab261ac3d31279 0x115c6164c378832 0xf5c1ff4c3985b2 0x110408d848c9877)) (q (w 0x30fe30f85fe987b 0x30e432d4c418866 0x5c42714c398cc2 0x16245494c438886) (w 0x11042464c4586e2 0xc0e2bf8302988f 0x17045d08a8d06e1 0x312e486873c9893))) (q (q (w 0x1002626cbdd0c99 0x26861ca893f1342 0x282a627c3b70975 0xefc2014c518712) (w 0x31562e085de98a7 0x1ccc38e872506c5 0x1b5415b43638a56 0x31662c2864a98af)) (q (w 0x155462dc5691525 0x136a62ec40106e6 0x29ca62fc49307ee 0x2c0248bc397122e) (w 0x11742254b01843e 0x12440648b1c98c3 0xedc4a04c63872a 0xc5c32849418abe)))))) (q (q (q (q (q (w 0xe2c5e54c658b0e 0x319e4f185609797 0xd62634c2310441 0x244437486430baa) (w 0x1002635c79d0d22 0x108c23e4c6d871a 0x2dce48d8b7298df 0x11ea638c1550369)) (q (w 0x1a445184c738846 0xe2460489c69463 0x10f41c4848898eb 0xec45d08a0a98ef) (w 0x176c331864a98f3 0x18943364c7b8b12 0x31fe207870098fb 0x320601580c903d1))) (q (q (w 0x1eb2641c3970921 0x102442b4c85882a 0x32262048864990f 0x322e19a84f91361) (w 0x138a646c40b0f59 0x323e21f849307ee 0x2b1a648c1110f95 0x12ac6484c938956)) (q (w 0x16d2648c8690da2 0x135c2014c958a6e 0x219264bca73072e 0x32144324c99990e) (w 0x326e1e3885a990b 0x19fa64ec33106a9 0x1a0a64fc293052e 0x16fa650c14d029e)))) (q (q (q (w 0x140c52f4ca387ce 0xa4c14b81f094bf 0x340058824994b 0x9c6344ca790be) (w 0x32a61df83fc98d3 0x1194233845d1865 0x11045624c339416 0x30cc26184bb0216)) (q (w 0x329e0038ca69957 0x32b6233845d0bfd 0x11742234caf8a6e 0x137c06684d89963) (w 0x32d61a1866e9967 0x13224cfc0f1133d 0x13024c2c52b130a 0x329a25fc4bf06d6))) (q (q (w 0x251441244c190be 0x2ac11d8aba994f 0x15ac4894abb814e 0x24ac2ac4913853a) (w 0xeec00f492b8c86 0x209200fc0af0486 0x2d0a65bc08f0116 0xdc25a1cb790a6e)) (q (w 0x259c5f94cb9876e 0x18843004cbb904a 0x9d42ef4cbd857e 0x329e0628ca6997f) (w 0x33060a58519034d 0x276a661c38b06e1 0xf544048a4f122e 0x259451a84d709aa))))) (q (q (q (q (w 0x273248bc513139a 0xffa662ca35127e 0x14844964097812e 0x148640f852f1432) (w 0x2594496c1711011 0x276c0b98808998f 0x25942718965198e 0x331e4e68a351506)) (q (w 0xfea664cadd1469 0x2592665c397011e 0x10fc6634ccd89c6 0x276a663c9cd12ca) (w 0x27346658cc71992 0xe5c4a64cc7946a 0x1bc0ee8aba9993 0x1e8c3378a7104f6))) (q (q (w 0x57c2468bc908ce 0xe5421f84d5018a 0xe241b889e1146e 0x33244ed89d90802) (w 0x259466383d5139a 0x291426e4ccb946a 0x2b86570874e999f 0x1f940e58cd198ba)) (q (w 0x278451f84dd1776 0x14e41b88a9513aa 0x20841ca89cf146e 0x10041c48ccb199e) (w 0xf5466489db087e 0x25944e68a35198e 0x7ec31b4ccb93b2 0x159429a82210c06)))) (q (q (q (w 0x1e0c50b4cd38abe 0x28dc5d68a7499ab 0x124c4ec8489018a 0x276c21f8ccb07ee) (w 0x331c1ea89cd1992 0xcaa66bca3512ca 0x176c1a882590cd2 0x13744f483b7054e)) (q (w 0x31c08d8cd7199e 0xfdc2448493018a 0x33244ed843f1996 0xf5451b89cd13b2) (w 0x332e51a8965198e 0x1b242b282070519 0xd6448986e9102e 0x181440e4cd7853a))) (q (q (w 0x10040388cd699b3 0x207c24a8ccb1036 0x28d44e684891792 0x14043f281cb13b2) (w 0x2594663891709ba 0x46c08f89da99af 0x335c51f4cdb939a 0xe2424484b3076e)) (q (w 0x28e266bc9cd146a 0x276a66ec74b0eee 0x335c21f8cdf9992 0x28d44b283d5139a) (w 0x245c26e4cd7998e 0x335c1b88a450862 0x259466389cd13b2 0x2f24290881c99af))))))) (q (q (q (q (q (q (w 0x314065848d0c0a 0xcd43f24521887e 0x13742728bbb1402 0x10fc2908a9513aa) (w 0x273c29c89db06e2 0xdcc1ca83970712 0xf541df89cd13b2 0x20842dc8a3512ca)) (q (w 0x2944665881b19ae 0x3362500ccc7146e 0x2f24063881f0f32 0x10fc2448493092a) (w 0x10f454a8b0c99b3 0x207c2558799103a 0x336466f47999042 0x27344ec854f0a72))) (q (q (w 0x28d44b283d5077e 0x206c6638a3714a2 0x280466b88211996 0x32ac1db8cd299b3) (w 0x31c4a085351866 0x318c2498bc919b6 0x276466489db087e 0x30ce4b28a35139a)) (q (w 0x28046198cd9139d 0x28dc1ea8ccb19ae 0x273e4b28a35198e 0x2f24500cbad0f45) (w 0x206c4ec89cd0912 0x153c4e787a9082a 0xe5c4e78096975b 0x25e51a89cd175a)))) (q (q (q (w 0x25c51a89451999 0x206c53f8798812f 0x1f944ea8cd10a9e 0x2eec232884908d6) (w 0x14e4528882109aa 0x7441fb83bf0a9e 0xe241b889e1147e 0x25c1ea89db13b2)) (q (w 0x27345d6839712ca 0xfde4e787a9146a 0x123440d8bc90f45 0xfdc26e80c50a42) (w 0xdcc2a7853914a2 0xf544ed89d90712 0x2eb41cb8965012e 0xdc204bca35139a))) (q (q (w 0x10c44ec83f78712 0x28d44e68965012e 0x276c5008c088a43 0x27641fc83d5188a) (w 0x148451a8965139a 0x25c218843f0a9e 0x1ea452089cd12ca 0x307c4ed4097939e)) (q (w 0x2a5c51a89cd072e 0x148621f843d0a76 0x1e664b28a35139a 0x138c4a2892d13b5) (w 0x25c51b87991506 0x153c4b28a35139a 0x2a5c1c48a46812f 0x27344ec8a370a42))))) (q (q (q (q (w 0x28d2290c965146a 0x29144a3479987f2 0x1e641cb838913b6 0x10fc04b8a3513b2) (w 0x207a3ccc965139a 0x302424a84b11582 0x1bac3c284151036 0x258c51f81d119ba)) (q (w 0x13441b889db0712 0x27543cc83d509ae 0x10fc21e8431103a 0x1ea451a89cd13b2) (w 0x14845288965139e 0x271a0e8c54f012e 0xe245368401004a 0x291c48b8cce8a43))) (q (q (w 0x28d44e689d90a42 0x25c290c965139e 0x2dac4a0409783a2 0x28dc29a8bc906e2) (w 0x25c40b839513b2 0x2734218843d146a 0x273449f81d192ca 0x148404b8817146a)) (q (w 0x25c49f88168f0b 0x2e523ccc9cd146a 0xf5429a83711902 0x1e142488799146e) (w 0x2764290843d0862 0x25c40b839512ca 0x1242290c9cd146a 0x290a3c2c4891902)))) (q (q (q (w 0x39c66d863d1322 0x2f24562881f1432 0x81c3c2849503a2 0x14d42af85670ad2) (w 0x205c1ca89d9103a 0x28dc29089cd012e 0x74651a896507aa 0x180c36c860719a9)) (q (w 0x276c10380c705f2 0x10041db80250aca 0x28fc2328a4306e2 0x13740738cdb103e) (w 0x2b1448b8bc91236 0xf540e8843d11fe 0x205c1ca896513b2 0x33144e68a35012e))) (q (q (w 0x249204bc097102e 0x157c2b38569040e 0x25e289809683a3 0x167a290c68b0ab5) (w 0x26541ac468b8502 0x245e06381ec8f33 0x17fc496c2e10591 0x29bc24949478c0a)) (q (w 0x264621e860492cb 0x10f42ff82e10c09 0x271e12f8a0c932b 0x10f44ca82c90c09) (w 0x159c11b8220939b 0xd3443949cf8abe 0x12424eac50d012e 0x27661cb8a7308ba)))))) (q (q (q (q (q (w 0x2cba4edc09513d9 0x280614682f900e2 0x28d62468a6d14e9 0x16ba51bc38f139d) (w 0x21ba383c5b50e0e 0x144404b8a3f869a 0x290e1ca85669483 0x3c0f489f30e32)) (q (w 0x24c038898d03de 0x263604b80950122 0x26324f9c1b3012d 0x254048800f03aa) (w 0x24c41280970126 0xd3c04b8a41012a 0x323c4d9498d812e 0x27544c68169069a))) (q (q (w 0x26364f980971482 0x21ba4f9c34d1365 0xd342888829192e 0x26344ea81b502da) (w 0x25c1a689b3012e 0x28b44c68a0894a3 0x2754516867912f6 0x28b6528898d0a1e)) (q (w 0x19e4537c34d1051 0xe3c1b84b2f823a 0x28b45978a3e975b 0x14444ea809714a2) (w 0x4644d94511931a 0x14440b481b5069a 0x14464ea8097131a 0x16d24c6c395139d)))) (q (q (q (w 0x82c50649b387a6 0x6b404b420b8426 0x141c33741ad8a22 0x28fe29785ee945b) (w 0x25a528c5b70b65 0x19fa0d7c511035e 0x1ddc2f94b2f8d86 0x30ce34782888be7)) (q (w 0x27dc51a843f1051 0x27541a6867910ee 0x6b604b81ad035e 0x151c2a48c011199) (w 0x27562418400835f 0x30061b0853f1419 0x1242647c3950ac9 0x290264bc3b70766))) (q (q (w 0x199c17541ad835a 0x9c014856685d7 0x12341c78a749483 0x27a41b84a758926) (w 0x25c0d881ac9957 0x140426f41ad8a22 0x117c22441b182b6 0x6b44f980968a23)) (q (w 0xdc421b8cce812f 0x2a4c1d98400835b 0x33162bf856093e7 0xe82663cb170c95) (w 0xec41d04ccb8766 0x33462c485da999b 0xc8c2d885c50fcd 0x192c4b782db0a92))))) (q (q (q (q (w 0x2012669c64f1536 0x19bc2a584d11792 0xc8c18e85b10b6a 0x335630e85ff0c02) (w 0x25bc1018cb90c99 0x334c66a8cb98592 0x187430085ff019e 0x171419f866c99a7)) (q (w 0x25bc16d85490fce 0x33563278a9b0c96 0x33c66a8cad19a5 0x334e30e86010bfe) (w 0x7e411c85e10b99 0xdc41db864d0632 0x32f42d8854b179e 0x33c6698cb90646))) (q (q (w 0x32e665686010bfe 0x1de03b80850f51 0x1dc40680750f61 0x335e04289e499ab) (w 0x203266cc10108f9 0x13e42954cdb8812 0x337e2e185b099bb 0xf6c001839d139d)) (q (w 0xf5c58281ec99c3 0xdc4620843719c2 0x9442da8cdf14fe 0x193c16d87e712de) (w 0x32e432585491536 0x2c1630085ff019e 0x243a670ccdb1035 0x26c530803101ce)))) (q (q (q (w 0x22d204dc98f19aa 0x1dbc2eb88651856 0xd6437486ef0d52 0x339608089a299c7) (w 0x338c14e8865116a 0x263c04d80a900e2 0x7b467081c70446 0x20145a783d9069a)) (q (w 0x17fc067896f055e 0x243a04dc5b70c02 0x338e04b81c714c2 0x338c4108aad1021) (w 0x4c40578c7519aa 0xd3464b831901ce 0xeec04d843d0776 0x2c141b585850766))) (q (q (w 0x16c41df827d04ee 0x15a420c8cd30b6a 0x1f9c4b7825119be 0x152454d864f05b6) (w 0x17fc0678cb90c96 0xa742eb409b8c02 0x2c0038730960b 0x1c4144c7591b2)) (q (w 0x32e600688770016 0x1c0a671c40910dd 0x3440a80070016 0x247c3204ce7902a) (w 0x33ae5ca839c99d3 0x1582676c5370acd 0x1d1c2ab4cef8a6e 0x33ce22f844699e3))))))))) (q (q (q (q (q (q (q (q (w 0x16c252bca570c65 0x295c3184cf58b8a 0x28be2058a2e8c63 0x295e27584ed1001) (w 0x226467bc4091185 0x33ee27687ea99f3 0x81267ec5c10bb9 0x2592102c6870e8a)) (q (w 0x10243dd4cff8882 0x340e1ee84e29a03 0x13241b98b390e51 0x1fcc27c88c88e53) (w 0x296c45247f394ae 0x213c41588e894af 0x296e2a086090c1a 0x31ba59cc61d0cd9))) (q (q (w 0x14bc430471f8e3e 0x28bc68087b09a0b 0x34062dc8818945f 0x4822e4c5c90cd9) (w 0x137a683c48d15ca 0xd143364d0982c6 0x22c04787029a17 0x343e2b585d69a1b)) (q (w 0x339a633c58d18cd 0x4ea688c2a70552 0x2d5451e4d13807e 0x15fc2ee4b558b82) (w 0x18ac19d866c9a2b 0x98c1f0870a9a2f 0xd641aa85570b3a 0x12a437989330eba)))) (q (q (q (w 0x73449486750f3e 0x193c4e983150f8a 0x204c4058803197a 0x15a440c809705a2) (w 0x2c0c40b85390c96 0x1314283844d08ca 0x20443f2817b09ca 0x17842c48a4516b6)) (q (w 0x16dc5eb862b102a 0x2b9a385cd170b82 0x312c29549d3812e 0x12545e787c503a6) (w 0x18ac40a80970c96 0x1c2c14885d909ca 0x2f72385cbd71a2e 0x102c3d44d198b16))) (q (q (w 0x31362c58c4c9a37 0x116c16b83e51261 0xd64094852b04c6 0x1ba434d873306aa) (w 0xe8c07a81d30d22 0x2f3c1b8880f0f8a 0x202c40188151792 0x201c04b84951026)) (q (w 0x89c62686290696 0x31365ee865088b7 0x1c2c673858b08b6 0x1c2e2e0866c88b7) (w 0x204222dc45b1011 0xf1c2664d1d878e 0x3486148890c9a3f 0xe7a691c16509b9))))) (q (q (q (q (w 0x2d9e2258b67000a 0x193c692cbc91961 0x26c30080cf05fa 0x13ac4084d278b4e) (w 0xedc1d889189a53 0xb2400487069a57 0x32bc1b84d2d8436 0x34c657b8ce69a5f)) (q (w 0x34ce3f2832d0335 0xf5c2da8adf1011 0x14dc426843b0e06 0x160c69685609a6b) (w 0x2d0c1398adf19ce 0x2b7e29b8b790b6a 0x2b7c1eb89671011 0x34d42ff86270c46))) (q (q (w 0xe641c58371109a 0x95a696c537102a 0x2a541b84d3580ca 0xe4c1ed8537102a) (w 0x34b440489670652 0x1104381432980ca 0x110c3814d378736 0x21341b883931636)) (q (w 0x16ac03283290c0a 0xca66968537102a 0x2ebc22183d90e05 0xfd4367828c975f) (w 0x1640548077053a 0x1c0a03bc3bf1456 0x8c403b83db1862 0x1714331881b19ce)))) (q (q (q (w 0x181458682e10b82 0x263c1038baf0bfe 0xe3c1c983b5172a 0x20341b9881506d6) (w 0x14dc19485b11a5a 0x31c53a839c80ef 0x1652367c0050196 0x1e3457f81f919be)) (q (w 0x188c36787030736 0xf6421b85ff0c4e 0xdc442685b11a5a 0x14dc40a832900ee) (w 0x19742778d328d9f 0x11bc34887910cb6 0x2dec2ff88210c0e 0x164031839d0866))) (q (q (w 0x20441ed85170006 0x1dc1b888490d9e 0x205419485b10b6e 0x1de696880d0a6e) (w 0x2dec2ff862715bd 0xca629b884d0866 0xdc2367c4091035 0x1dc40a839b0652)) (q (w 0x1e3415f88088653 0x21342da8b7904e6 0x1c745024a758a6e 0x4fc3e2849f08f6) (w 0x17fc120841908c6 0x29d42e086230b2a 0x8c0168371195e 0x203c57f839d0ad2)))))) (q (q (q (q (q (w 0x205440885170652 0x34b440683730a6e 0x281603b8b79103e 0x17fc31386230f19) (w 0x20541ce8371086e 0x16d45bc82731a5a 0xca4502853700ee 0x335414880a88653)) (q (w 0x206a3c6c28f0512 0x2a43d4840d0bc2 0x15c366878c881b 0x1dc2da82471456) (w 0xe3c696898f076a 0x14dc1948b95040e 0x32c33184e08f1b 0x110c2ff8605161a))) (q (q (w 0x1f1424f884489c3 0x106464080c3027e 0x201c38382c70c0a 0x189467382330436) (w 0x14dc2da8b7904e6 0xd2c383421b8c0e 0x1f1424f8845100e 0x106464080c3027e)) (q (w 0x181c10d8b0d12d6 0x1e3438184e1100a 0xed45ca880f131e 0xdac1d8838f0726) (w 0x207c03b8b790652 0x1de6968537102a 0x2de42da82731a61 0x14dc1d88393175e)))) (q (q (q (w 0x1dc310861f1a5a 0x187c40a8d3706e2 0xb14381421b80ee 0xca62b08bc3005e) (w 0x1dc30f881506e1 0x14dc0fc832889c3 0x13841d885851a62 0x14dc310821b0c0a)) (q (w 0xaec04d421b80ee 0x138629b83298c02 0xb2417e8d2f0c9d 0x14dc2ff8601019e) (w 0xbf4161809a85fb 0x33c381839309c2 0x205410d85ff0c02 0x26e210dc0770a6e))) (q (q (w 0x2be467385c512e2 0x187466986010576 0x349c2ff42fd8a6e 0x16c42da83d9102a) (w 0x14dc03b821b04a6 0x2e5417f86508727 0x187c1b883b10b0a 0xaec57c8ce70726)) (q (w 0xbfe29b8077102a 0xdc41d8858517e1 0x1dc29b88150c3e 0x14dc17f809b05fe) (w 0x8d420642ff80ee 0x9cc02b8ce70462 0xe3c5d74393901a 0x34b440a85b506e2))))) (q (q (q (q (w 0x2134302821b0006 0xe4a206c53705fe 0x1945bc8a2b1a5a 0x94c67385870ac2) (w 0x1804310821b081a 0x1de29b807705fe 0x2d0c10dc58106e1 0x180442682ff8c4a)) (q (w 0x94c4e78ce70576 0x8dc40a800300ca 0x1dc48c85370ace 0xe4e65e825684a7) (w 0x103630082bf04ad 0x339c206862705fd 0x8dc40a82730b56 0x1dc48c85370ace))) (q (q (w 0xd2c12b42ff84a6 0x1b4c64f828889c3 0xbe417a80b70572 0x18fc3c5868f0dc6) (w 0x15a42f288131006 0xb4412382071232 0x1384403881f0c0e 0x94c0ff8393081a)) (q (w 0xe4e29b80770ace 0x1c0a206c9110c7d 0x1e3606784e18f2a 0x213431b858506e1) (w 0x94c40a878d0c02 0xe4c673865504a2 0x246429b8567046e 0xb144e7478d80ee)))) (q (q (q (w 0x13862b384e1000a 0x1cac26484e50ce1 0xbfc5bc83bf12b2 0x11044c0841904de) (w 0x110c408878d1042 0x94412984e10c0a 0x159c11b839319ce 0x1e5603b89190a6e)) (q (w 0xa7c144840d0d95 0x1c0c52080a90f52 0x206c2ca87950776 0x208430e881f0bbe) (w 0x180430286070f1a 0x9b4138825109c2 0x94c17f839319ce 0x8dc1038569048e))) (q (q (w 0x1dc48c85370ace 0x12943bf861884a7 0x190c31f82950d0e 0x1dbc3c185d70532) (w 0x1f1417a86df0db2 0x200c4e7802b027e 0x201c2b382071026 0xabc15d82db05be)) (q (w 0xeec16886250c02 0x206c2ca894119ce 0xbf42e085c5103e 0x15a42f288150caa) (w 0x1dc48c8567046e 0x14dc12985b10b6e 0x335414f895084e3 0x28ac1eb80a90f52))))))) (q (q (q (q (q (q (w 0x81c48c856909c2 0x16dc2da80770ace 0xa5629b82530b62 0x175c3ba86e305e9) (w 0x290405487a9053e 0xa541618807139e 0xeec31b8601055e 0x81c2b4859506d6)) (q (w 0x1dc48c8567046e 0x9dc0ff881b0b6e 0x16c413885cd04fa 0x26a138c53704a6) (w 0x24642c283710c3e 0xa5640a853700ee 0x213414a82c31011 0x2054138858506e2))) (q (q (w 0x9c629b80771232 0x1f1424d80f503a1 0x273c0158021027e 0x10cc40788070ace) (w 0xaec16d82df0bfe 0x339c657884d0c4e 0x15fc66f821b103e 0x159c11b881504e2)) (q (w 0x14dc12980771232 0x86e183849080ef 0x94e5ad83450ce5 0x1e7a138c1d3164d) (w 0x1f2a14ac52f126a 0x1f8214cc869093e 0x1f4214fc49b093a 0x12ac3e242bb8956)))) (q (q (q (w 0xa7c15d88b88587 0xbf61e388f085bf 0xbfe3e7849d112d 0xc1e24483b315d9) (w 0x24b21c9c117101d 0x12342ff80c7060a 0xc164268cad0866 0x17821ebc0771039)) (q (w 0x6e45fa440d8b16 0xd2c1a788088373 0x71c0ea87a8894b 0x19ce06f814289c3) (w 0x2a5a365c08510ad 0x1e434247758716 0x18bc1b8478d8e02 0x2f3c18a86728f2b))) (q (q (w 0xedc1dd8142908b 0x11ac175492d8b26 0xaee24d82ba85d7 0x1f9a49ac0911a19) (w 0x147466c47e7801a 0x25ae28a8c6e92a3 0x11c24c0c5171585 0x14645a94471895e)) (q (w 0x263e28b8bb08a33 0x2f12502c36d14f1 0x14746154a758a3a 0x2b0e289895894f3) (w 0x2c3256fc1e71801 0xd7c52c4af993ba 0x2c361b78c0a94b3 0xf425a1c5451859))))) (q (q (q (q (w 0x145c3d043d186ba 0x2d4e0e68c8a8f43 0x2112129c20104a5 0x146c1be48458406) (w 0x82e0f0820a86fb 0x267a415c5411055 0x182c52d499f8a3a 0x1e3e28f878e8c17)) (q (w 0x11c21b1c50d06c5 0x143c5a344718a06 0x145628a8c728a1f 0x2aaa52dc4b11839) (w 0x21dc65c4aab8a2e 0x213431b8600968f 0x2d5e0128b5696f3 0x2bf25d7c4e509b9))) (q (q (w 0x155a57ec9190a6e 0x102c3e04bb18a5e 0xdec2ac4bc59152 0x2fd62a58b1a97e3) (w 0x30062a4854b0bb9 0x302e454837b11d1 0x16ba60ec39f0921 0x15ea615c5b11a6a)) (q (w 0x17342d8457b971e 0x2c0068740985b 0x159a46ec8dd000e 0x182445d4c3199d6) (w 0xf1c2d24c6f916e 0x322e1e98ae898e7 0x177a48fc91f0c85 0x11842464cb98b8e)))) (q (q (q (w 0x5de062817699b3 0x112675c0c50241 0xe4c3e24d0d8776 0x349e21185ee8727) (w 0x34b62e3863117f5 0x1c005800d03dd 0x340f44d2f8a8e 0x34ce23086349a63)) (q (w 0x21a235cc6b90dc9 0xa6442c46e58c12 0x34d62b5863e8533 0x2b9269bc43d0bfd) (w 0x51c3424d39887a 0x3b43424d3b8292 0x34fe0b284de9a7b 0x6026a0c3d91629))) (q (q (w 0x18c4336406980d2 0x350e1d88a6a8c63 0x2eba6a2c48d0926 0x1e4c6124baf8832) (w 0x30962c185e08f27 0x20626a3c37b1019 0xfd203bc81d00ee 0x193a6a4c9590e22)) (q (w 0x343e44d4b8632 0x1f5c00387d70016 0x2c00387688faf 0x7aa6a6c8d1001a) (w 0x20ba6a7c00d000e 0x2274006800b000e 0x227c10888569aa3 0x35562bf8bc29aa7)))))) (q (q (q (q (q (w 0x355e2a4854b0bb5 0x19b26acc61d0c99 0x3bc3e84d5b8c8e 0x84453d47d18202) (w 0x3576255892894f7 0x1f7a6afc0970f9a 0x21c26aec0971aba 0x35863e6880901e2)) (q (w 0x1f443e580f110b1 0x84407787d88fa3 0x35964de89809ac7 0x2c00680070e31) (w 0x3463a48cd919a 0x30ce619867498eb 0x359e434821111cd 0x23fa6b4c43d1469))) (q (q (w 0xc1a6b5c3b3076e 0x157406381ed07aa 0x212469c88ff0c06 0x35ac1b88a6b08d6) (w 0x10f426e8d6914ce 0x247628f891c9ad7 0x35b61bd808507e9 0x271a6b7c10105f1)) (q (w 0x271e14682890096 0xbd42ab86071511 0x244434487490c7e 0x33d61288cf49513) (w 0xd5a6b8c2470511 0x6fc1aa4d73853a 0xc5418681209aeb 0x65a6bbc0090006)))) (q (q (q (w 0xebc2bc4d798a0a 0xa6c03a890e9af7 0x15342a4864a9afb 0xab611c82ac9aff) (w 0x360618a83171aa1 0x2aa6c1c0c70919 0x203a6c2c27d04ee 0x1d942de4d8780ea)) (q (w 0x36263798b628b7b 0x2bc26c5c4f10dfd 0x12c1264af18662 0x13d427887009b1b) (w 0xa246c6828c9b1f 0x13d627a8d8a9b1b 0x8126c5c3e70cb5 0x25ea102c6090c2a))) (q (q (w 0x2f452c4d9182ba 0xcfc19d86b09b27 0x2b761ea8adc9b2b 0x27b26cbc443149d) (w 0xa8463f49ed811e 0x31fe3ae859e8543 0x2f0a6ccc3d31965 0x15fc3264d9b8462)) (q (w 0x1ade35b8b689b3b 0x16ae2ef85ab07fd 0x153c45a89c50bc1 0x144c0e38b3696d3) (w 0x367e1f087008a27 0x2c7a6d0cb710801 0x1dfc30b4da38b6e 0x1dfe5b88a708c2f))))) (q (q (q (q (w 0x3696302884d088d 0x19d26d3c5810bc1 0x36ae3798da9812e 0x3f433b4dad86ae) (w 0x36c652c84ca9b5f 0x4926d9c58d0bc1 0xb843374db581ae 0x16242f04db785ba)) (q (w 0x676234819c9b73 0x19ba234c4670cdd 0x163c3294dbb8c3a 0xf4c48387068ca7) (w 0x36f63798354920f 0x15f26dfc37317bd 0x37062ab855b0752 0x28426e1c9ef0ab1))) (q (q (w 0x82417a4a119222 0x36be07b8dae9b8b 0x334a6e3c0e705f1 0x18342f84dc98a6e) (w 0x372e3a181f10a62 0x19ba6e6c4d70b69 0x1e43414dcf948a 0x33c1644dd180fe)) (q (w 0x3756311866e9ba7 0x32aa6ebc7d1101d 0x37440f84dd988ca 0x30c629b8c309bb7) (w 0x377613682770b65 0x1ac25e3cbc70bc1 0x2aa6efc2a9054e 0x25c59b4de180da)))) (q (q (q (w 0xb9c171866c9bc7 0x379e29785f49bcb 0x25ea6f4ca5506b1 0xedc5ff4deb8212) (w 0x2d6a5ffc9ad1ab2 0x26b46ac8dbb076e 0x37be41e89549bdb 0x25ca6f8c23d12e5)) (q (w 0x13943374df38b06 0x37de04b8b269beb 0x1d9c2df4df9853a 0x1e5e14e87968ecf) (w 0x31526fdc27518a9 0xcb46d64dfd8522 0x38061d885649bff 0x2d72701c62b0b91))) (q (q (w 0x1d5c6e04b5d8eb6 0x2fca703c6871c0b 0x2f2c5a54bf3858a 0x382e18586729c13) (w 0x231a420c8410571 0xf42706c8fd09d6 0x1a8c0a94e0f80a2 0x162c43241538cfa)) (q (w 0xd7c2404e118982 0x2ec4204e1386b6 0x362c380484183ca 0xcde35c83369b17) (w 0x23aa35cc3350fdd 0xdec5114e158812 0x3866154840c9c2f 0x386e03d808102a5)))))))) (q (q (q (q (q (q (q (w 0x26a70ec5a71a29 0x345270fc5fb0bfa 0x29e268ac27b04ea 0xeec0214e2180e2) (w 0x2a7e0a58a9e8087 0x193423283b70979 0x1b2c4034e238c9e 0x389641a81528d97)) (q (w 0x11cc3e880f50f89 0x38a61288cde9c4f 0x353a715c0850351 0xc543274d4f8016) (w 0x18744024e2d8c56 0x38be1538cb8900b 0x1e324d2c2111349 0x10a422783e100fe))) (q (q (w 0x252c26584cd1982 0x19d449489bd0756 0x1e360a584ed15a6 0x38c615382a90fcd) (w 0x2a7a719c3730a29 0x131c23e4a9f89da 0x256449486b30e42 0x8441bd82949c6b)) (q (w 0x31d646c8c749c6f 0x1ed271cc49b1655 0x3023e0c7c109d6 0x34a4410446f88de) (w 0x38ee027824c9a53 0x13de27b84f30e01 0xd7c4448aab1119 0x38fe25088329c7b)))) (q (q (q (w 0x18f2720c94b1981 0x1942721c5450a82 0x40442d4e458afe 0x1a346604e479156) (w 0x197c1f382689c93 0x264c6b742698cb6 0x37861538de09327 0x2b4c4de83e10999)) (q (w 0x1b40534e4b89d2 0x36460b08d909c9b 0x662727c185014d 0x22c0534e5180da) (w 0xf40534e5380d6 0x395e02e80a69cab 0x21aa72ccaf11b1d 0xd147284e5b958e))) (q (q (w 0x13fc07081949ca3 0x397606f813889ff 0x383a72fc0bb1ba1 0xb4c17a4e0f87c2) (w 0x2fb2731c3371cc3 0x1a640824bed861e 0x17141a28b389ccb 0x39a606f813c9ccf)) (q (w 0x30926c7c4071b1d 0xaa46d94e6b8552 0x9442e1827e9b67 0x1a8c0a8427f80da) (w 0x7543d341518cfa 0x102443e46a3839a 0x39b608487028f4f 0x2cd62668b350995))))) (q (q (q (q (w 0x39be18a86210c9d 0x190a5f8c21117e1 0x1af464f4e718936 0x39d619c86b09ce7) (w 0x193273bc7a710dd 0x2d1a73cc3170b0e 0x1cea73dc3450686 0x39f60058007001a)) (q (w 0x24c273fc1cd0fdd 0x3a0645e88351112 0x9e61a482790329 0x25ba13ac2751971) (w 0xd262ff8601019e 0x292417c409105d 0xcfc3f3496f84ee 0x3a0e20e86f69973))) (q (q (w 0x2602742c5710c85 0x8445d84e8789da 0x6f4720872c9d13 0x34d4440472d9d0e) (w 0x3692720c87910fa 0x2144044e878fce 0x1c542164e8b90de 0x3a3e711866e9d1b)) (q (w 0x1f12748c1d30fb9 0x38d2749c1c703a6 0x3a1a078c49d01e2 0x20da71ac00d1a5e) (w 0x3a1e006800b000e 0x229a73ec8d51cf9 0x3a1a74ac7cf0956 0x12ac4404e87917e)))) (q (q (q (w 0x13e44544e978f9a 0x72c3fd4e998fde 0x1f9c4db41cb8fba 0x32b42c784bc9d37) (w 0x267a2c7cd59135a 0x1704615499f86f6 0x267e042899e9d3b 0x912656ccad15f1)) (q (w 0x22c2004e9f8b16 0x25064a084909d43 0x3a8e08d811f03dd 0x153c1ca81af1281) (w 0x25061ca8490835f 0x34c2752c2550b69 0x24da698c00b000e 0x3a2c0d44ea78ad2))) (q (q (w 0x124c1d884c29d53 0x33ec4394eab891a 0x275c66c863299f7 0x275e1b98b0a8c67) (w 0x2c2e3f5814b10e5 0x28e266cc02f0449 0x16e43cd4a398a5e 0x3abe0f585b49d5b)) (q (w 0x3ac63ee849d1169 0x3ace3e6849d10e1 0x343275acd5f1101 0x9f40374d0d8486) (w 0x35ae2a48d6a9d6f 0x39ea713c2f11c4d 0x146c6b64e7b8682 0x9fe153827e9adb)))))) (q (q (q (q (q (w 0x34b22bdc5410af5 0x79c1024d2d83fe 0x339628e8ce4840b 0x389235bc5430d6d) (w 0x70c6be4e259112 0x1d9e2a187669afb 0x2a7a75cc201178d 0x147c66b4a9f8a1a)) (q (w 0x1c7e286871e8a3f 0x352228dc51b1c6d 0x147456b4cd78a2e 0x2b5e5148c5c8a3b) (w 0x9fa286c50d0f19 0x145c68f427f867a 0x8162a282048f1b 0x3ae268fcc011bb1))) (q (q (w 0x6f454f4d49854e 0x37660e68ad4953f 0x143228bc5171669 0x1454443450d837a) (w 0x353a59ac35b1122 0x1e54337427384e6 0x38de1018a450f2b 0x16664de87770b31)) (q (w 0x205a75cca971149 0x15fc52a4d479a8e 0x384e70988869d77 0x315a75ec49b10e1) (w 0x281c2ef4c578002 0x220c56a87ea940f 0x3b0624d88ba9d7f 0x136248fc91f1101)))) (q (q (q (w 0x2e441b84ec3887a 0x2d4624a8b509723 0x22d2513c071144d 0x2202762c8f50936) (w 0x7ac6164ec79d7a 0x3b2603680ae985b 0x46c30184671d55 0x3b2e2208c3d058a)) (q (w 0x7724dac11b1369 0x3b3605680a900d6 0x62e056818b0151 0x3a4a767c29d0511) (w 0x74c3e64ed1869e 0x3b56304887e9da7 0x239276bc08b1875 0x205c3fb88c10a1a))) (q (q (w 0x3b6641d888b1196 0x39b26f5c1171bd5 0x56439f410f821e 0x139457a415982ce) (w 0x59e27184df0832 0x2bd606b81db0271 0x39440cb83430019 0x35c01e803f16b6)) (q (w 0x205c2948a309ca3 0x39b66f781c7069e 0x125424d848d10e1 0x3146f587c89db7) (w 0x39b41a5887c9bd7 0x3b7608b8e969cdb 0xe4e07386b30725 0x1f9276fc4330c05))))) (q (q (q (q (w 0x2032770c1cd038e 0x140426e4ee3838e 0x3b9e0e388169dcb 0x574774c1c70e05) (w 0xfc0534eeb9dc2 0x23d2777c1db1ddb 0x132a778ce6d1bde 0x2564395892916a2)) (q (w 0x207a5a8c6b301ce 0x39b477881c7069e 0x20f641e89f09cdb 0x112c1b5845d1839) (w 0x7940f385f4983b 0xde438086851de3 0x25ac28a80ff01f2 0x16dc2d14ef38846))) (q (q (w 0x3bde0ed80aa9deb 0xd526f3c4231bcd 0x2254305835904c6 0x249c37484e911f6) (w 0x1a444948ac7126e 0x263c779880c8c17 0xdcc50588791de7 0x13a41a7887f0a2a)) (q (w 0x24a459a8e4309ce 0x1c8402388710936 0x1e743bc891112b2 0x24445604ef98696) (w 0x3bee34886e90f3a 0x2cde337832d166d 0x1e8a77ecefb1cd9 0x117c1b5836f166e)))) (q (q (q (w 0x3b7476d844b08c2 0x39b40048ef91dfa 0x2f9c74e44618696 0x3be647d87fd166f) (w 0x3bcc6058b371db1 0xd3c60f8ef90a2a 0x13b42748b351c86 0x24443bc84e509ce)) (q (w 0x1e7456389290e42 0x126c29d804712b2 0x30744b24b3590e2 0x3bec76e8c1f166f) (w 0x2cd429d80091cda 0x1186736834b08c2 0x209c552838110f1 0x21c423f847d074a))) (q (q (w 0xf1c74583f4966b 0x19dc74288329817 0x209c25280ff01f2 0x1e744888e4310da) (w 0x126c49484e909ce 0x13a4252cb3510f2 0x1c8448889291c86 0x21c44ac879d0936)) (q (w 0x32941ac4b35808e 0xf14742c6ff183b 0x1a443748c9d155a 0x3144605886e9db3) (w 0x1c4443b887b06e2 0x29a605c37312b2 0x302c2484ef380e2 0x3bf424a8edd1df3))))))) (q (q (q (q (q (q (w 0x2cd429c834f060a 0x2a182c34b08c2 0x25cc5f38a710b1a 0x139467d85c116aa) (w 0x21dc56389291106 0x2ab41f08e8488c3 0x128434886e9193a 0x17043bf4b35894e)) (q (w 0x124420c8b351106 0x12547638edd1db6 0x21d4436882708c2 0xd2c1828e6d10ee) (w 0x28f455b8972860b 0x1e74494891109ca 0x1e0c3748ac088c3 0x3b744f08ef88eff))) (q (q (w 0x3bec24a8ec71d2e 0x2ade7368829069e 0x37a2560c29106b1 0xc1455b4be7992e) (w 0x126c3054ab78696 0x28cc1378d2c9d0b 0x2ab4441426f9d3a 0x3b6c20c8707077e)) (q (w 0x9bc74288711dba 0x14ec137860b0a76 0x39b455b834b060a 0x3a1656388829a5b) (w 0x118624d84610936 0x7dc0f68a3316f1 0x21c277cc1ef03d6 0x2adc1a58e6d08c2)))) (q (q (q (w 0x3b2c4ee891a88c3 0x3be42308441187a 0xc147368ab71a5a 0x25e2182c34b10e6) (w 0x2a9c44144618c12 0x21ea4bcc34b10fe 0x3b5443c887f147e 0x3b6a51fc79d0ef2)) (q (w 0x28fc20c8ab79dba 0x30f624d88711106 0x138c08b83d90f91 0x21c44da84ab1db6) (w 0x196a3e4c4950936 0x2f12696c7911daa 0xdc469687e31dde 0x16dc272850b07fe))) (q (q (w 0x137c51580570a96 0x12ac38385b50b5e 0x10c441483d90d22 0x21c44da8c3d0f92) (w 0x14ec4bc84950936 0x1f6a02bc3050696 0x1f263ec87df1472 0x25e649484e51475)) (q (w 0x2adc4384a3980ae 0x45c5f34ab78936 0x1f264cc87c906e2 0x30042f08c971489) (w 0x10c43e48edd1582 0x126c2558871156e 0x1ba43bc874b1472 0x9bc348879d15a6))))) (q (q (q (q (w 0x15c1a5853b1cda 0xdec43c4057860a 0xf5441447c990e2 0x1c8423d87c910de) (w 0xd2c438849b12b2 0x137c20c8443087a 0x28e6182805709ba 0x21c421e8edd0919)) (q (w 0xd2c49484950936 0x28e4272830500ae 0x28e65b883f880af 0x1062c680410779) (w 0x182c4628aa71191 0xdac1b787a2978b 0x2f1455b80cd0896 0x2f1602b8e6d0696))) (q (q (w 0x214419a84f90f25 0x5c40b9873f0e62 0x58c75f485182ca 0x20a40af8ebe9803) (w 0x34b64288c01187b 0x3b6c20c8a3f1105 0x126c25581450726 0x21c44da882902da)) (q (w 0x214469684950936 0x15a428c057178a 0x28fe428853b144a 0x182e1a5860b10e5) (w 0x3b6c066834f02f1 0x182c24d84ab1bd6 0x5e61a58057147e 0x182e29d8a251879)))) (q (q (q (w 0x26d476d81eb1b99 0x126c25588711bd6 0x5e4512860b092a 0x14ec02b88510696) (w 0x7ae690873c82f3 0xdc2305c97902f1 0x134c218899917ce 0xe4c348848d0dd2)) (q (w 0x126c2558871069e 0x15c0a2860b092a 0x5e4182834b1cda 0x20a402384a482f3) (w 0x21cc4cd81451c96 0x126c3ce89111c86 0x334302439390e2 0x14e41c984a58196))) (q (q (w 0xe4e1a5817900ae 0x10cc248834f1815 0x21cc1c98ab71dba 0x3bf424a834b02f2) (w 0x126c60088288727 0x182c24d89788c17 0x15c1c9834b10e2 0x45c74b89288c17)) (q (w 0x18c26c84e51a8a 0x264455189dd03da 0xe4c252860b087a 0xe4e02b81790a72) (w 0x3a6426c87c91765 0x1e74494899b09ca 0x182e61d88710936 0xdac2328a2915d9)))))) (q (q (q (q (q (w 0x182c21e84d90a16 0x1840b185b30b82 0xd2c77c806300b6 0x5e41c98e6d00ae) (w 0x181c4934061860a 0x3340b886031db6 0x15c03080cb018a 0x1e9202bc30502f2)) (q (w 0x2032030c1d503a6 0x34a40bcc8190f1a 0x71c40443059022 0x15c1a7834b0727) (w 0x5ac0e6815880af 0x3b840b08eea82b3 0x1cfa305c39302d7 0x57c774473f839a))) (q (q (w 0x212428247c982c6 0x20560e3881490a3 0x95a213c4271d05 0x25e62ef85b31bba) (w 0x144ec844b14e5 0x27663118ede9333 0x250e1c4894307f1 0x2a4a51fc4630275)) (q (w 0x262a3d1c7a30a92 0x30ea4c5c955053a 0x7bc5214aa38126 0x1e161ca8c630f0a) (w 0x7c255bc43f149d 0x221445086ff0492 0xe3c10d85649767 0xf6426c4bc58b02)))) (q (q (q (w 0x27f432e4be79566 0x30067138dd693fb 0x882605c0e71589 0x15941de89e30042) (w 0xdcc53d40218b02 0x30f615882f49877 0x6d2631c4371565 0x1dc44714d2d8126)) (q (w 0x4646234dcd90ca 0x7d60fa8c2c988f 0x7d2616c00307bd 0x2eb447f41f583de) (w 0x2ef61cb8bbc9baf 0x193c54d8a7d0c01 0x37762d383f894fb 0x31126f5c57f1799))) (q (q (w 0x8c42064c459aae 0x8c66aa857f0ac2 0x4ec0a082e501c9 0x389e2e08b1a9aab) (w 0x390e01480250921 0x20444068aab1031 0x1b3e0e386ce9d07 0x206274cc1c71021)) (q (w 0x1b3c7714ebf838e 0x1f0e0df87c29d97 0x241276ac0971251 0x241604b8d7501de) (w 0x14125fac54717e9 0x18845814edb86d6 0x3b7e20c8aaa9dbb 0xa3a393c7270f19))))) (q (q (q (q (w 0x1b3604b82110d9a 0x339a775c53710a1 0x17842ef858b0b86 0xc4277dcd111ddf) (w 0x27745c843118b16 0x83417c4b918832 0x1eae06387aa9dfb 0x17fa53fcd7f14fd)) (q (w 0x206a77fc64b0aba 0x3bfc2444d019a02 0x1f0e0dd87c29e03 0x16ca781caab1c29) (w 0x1cbc555425784ae 0x159410d80208e5f 0x258a10dc581071e 0x25c3484f058722))) (q (q (w 0x7f42a48bc29e0f 0x2b9c3e741fd8a8e 0x25c6f788a28a93 0x86c6ab8b5a95cf) (w 0x35c085813a9e13 0x20de03588369e17 0x14dc786cb7b0a0d 0x2f0608f8bc09e1f)) (q (w 0x182788c5c114e1 0x8e411d82a90286 0xd0c0c883451a5e 0xdc45cf8c55174e) (w 0x6dc2e08b1b17ea 0xa741a941918a06 0x124401589ce868b 0x3c4e29b838f172a)))) (q (q (q (w 0x2fd45d38b9f06e1 0x274c3e74ba78b82 0x277476f88d097eb 0x10242a448d1913a) (w 0x2344494891b1d22 0x2b4a2a4c097092a 0x7243f249dd9aca 0x22a20e4c7c30f8a)) (q (w 0x260441046b98d72 0x1f0e454880111e2 0x207c434814b0371 0x200604b87e10ffe) (w 0x35963f785191019 0xf1c3fc85191031 0x359604b84c91aca 0x1eb236ec6dd1ae5))) (q (q (w 0x1412748c7b70422 0x360c6834edf88ca 0x3c566bf8b309b07 0x2fd278bc1151739) (w 0x5343c64bf59d2a 0x129c395840514b2 0x2b1c5618aab0942 0x3c6e6ab8b309e33)) (q (w 0x3a0c18284a11b25 0x2f6a182c81f1026 0x3ad44948aab092a 0x2f6e04b886f10f6) (w 0x1c9e04b8727034d 0x364e15382a9168d 0x22045ed8f191011 0x21d42f284e508e6)))))))))) (q (q (q (q (q (q (w 0x2cc4441886f10f6 0x5347464bdb90ee 0xcc45a88ed9193e 0x144c59384a1094e) (w 0x229c450880d1252 0x11cc44d8885105a 0xc125a8c0970bca 0x101c4948ad3137a)) (q (w 0x2882182c097080a 0xf1c55583f50832 0x128452c4a21812e 0x233c4778b351d1b) (w 0x69c0a68a21107e 0x1014387868d01ce 0x147c71e84950756 0x11cc494879f12b2))) (q (q (w 0x2cd604b80850bca 0x3b420386f5070d 0xd6471583f5193e 0x1ccc379894b0e1a) (w 0x1f2c255852b0e7a 0x25c42e8823010a 0x124420c872881db 0xc1237ac097091a)) (q (w 0x17942398b51166a 0x1c362728bdb069a 0x2962394c4950de9 0x113c05c84a7080a) (w 0x23f455589290a3e 0x237c45488f11042 0x179427284730e1a 0x1c3604b8bdb069a)))) (q (q (q (w 0x1c3459acedf1e29 0x1ba464e8e808e1b 0xa4c25084a7080a 0x2c9c4948691052e) (w 0x23245988097118e 0x139438688bf1132 0x125475385ca8e1b 0x2024555841916b2)) (q (w 0x21ec44081c71da6 0x25c272887710de 0x2f6e1a68ee28b97 0x11c1fa801702a1) (w 0x42c774837305f2 0x1234572848901ce 0x25c401880b1d26 0x10643c680bd1236))) (q (q (w 0x2aac4de86890e1e 0xf1c569879d0f3e 0x3a4c0e38819100e 0x7f41a68ea7812e) (w 0x172c5ed817b09ca 0x172c1a585090e1a 0xd3474c41fd8e1a 0x1c3459a81fd10e6)) (q (w 0x172e5a888a883fb 0x2142386c1c71d05 0x7f60fe8b358a72 0x172a5a8c15d03dd) (w 0x147c18245cb9dc6 0x23aa5edc5e508e6 0x21438784091442 0x2f6c182879f01ce))))) (q (q (q (q (w 0x11cc1a685cb1d4e 0x151c0bd85e509ca 0x25c28481fd1cee 0x172c7538928860b) (w 0x13941828495069a 0x14240fe8e7702f6 0x39dc1a580970a8e 0x3c0c2e5430583fa)) (q (w 0x212457c8419069a 0x7f42728e77060a 0x14261e38e14860b 0x14122e5c2590655) (w 0x2f6e1828f0108d6 0x1f3c0e9897f12a9 0x2d424bfc0971146 0x14241fa4b5182c2))) (q (q (w 0x2f245ed4509812e 0x1412182c3050a8e 0x298a182c30508be 0x3bc71545478dba) (w 0x25c432881b0fba 0x33e418288508dbb 0x3bc3d241fd83fa 0x7f459a43058f5a)) (q (w 0x1e967698d5e83fb 0x214622f846515d9 0x7f47758edb0a0a 0x8446b1881683fb) (w 0x1e743448ae305ea 0xa446b84b35812e 0x238c108886497b7 0x2fdc54d8d4a9abf)))) (q (q (q (w 0x3a326a5c45f08d6 0x20240e3852b080a 0x1e3405e891b16b2 0x1064399872b080e) (w 0x2aac34889590f4a 0x21dc27284731102 0x25c437887b10ea 0x21ec29c872e96b3)) (q (w 0x2024745872c8e5f 0xcb46c44d7190de 0x14ac51687cd0e7a 0x139424a8465096a) (w 0x362604b87eb039a 0x18746c48b030f4d 0x2d6c5e48c589d4f 0x2d6430e872f1d4e))) (q (q (w 0x21dc0fe85e509ca 0x141a397c86f10e6 0x309c7878b5990a2 0x3a9e3978c5983fa) (w 0x2d6c4378b6f0f4d 0x26c276cc1fd10ee 0xcb41488b731d2e 0x2e9c62a8b710322)) (q (w 0x2d6c28184e50b82 0x1e9c04b81fd10ee 0xb6419b419190de 0x21f476989129363) (w 0x64424a8c491236 0x7f443b888106a2 0x1cbc7538ed910f2 0x3b6e6958f128323)))))) (q (q (q (w 0x2ce46f28dfb068d 0x36244d68a7f0b82 0x1e9a1a3c61d184e 0x2d6c5e4864b0b12) (w 0x372430e8877068e 0x7f4437872f0322 0xd1e46888be8323 0x38aa3cec0970f39)) (q (w 0x2e8a45fc097132e 0x351430286e301ce 0x139455584190cea 0x277440f48d1812e) (w 0x265e04b87ff11de 0x12844de80f71b61 0x2b4c3598e4b0756 0x52c4eec0971252))) (q (w 0x226445387ef101a 0x17942398a7f9136 0x6441a68ee109ca 0xbd41428a209747) (w 0x2b8c371870f01ce 0x25c33a879f164e 0x1443 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,8596975459854200217740),(16,8892371093802672767158),(32,72845750580094885512421521),(33,1049431081818857606),(43,9150620989088540336222),(48,10201727009),(52,386605299826214757733571640212996262854666),(59,1040418382992457758),(75,95),(77,9187577560622870315190),(96,116560246309013),(108,64383048328715367900954771),(118,2029574724852017106298923191176188636021653535),(120,3468397761254389964825),(135,6752197464743073595422),(168,163418362162067680691423887366),(169,222849155601896803509655912454),(172,842260551895662625),(179,542278793642907660631004151830),(181,842260002139848737),(187,8043492070650799120522),(188,856725236946700783730016108570),(197,6973661979718022447240),(200,73450397984372232077918390),(206,66498926925102680015872140),(214,9335147001365508194458),(215,74962256293718162583183510),(216,1139531115805270173),(220,86441664338046867269173273),(228,86871888822305),(229,1080949682677350433),(232,69823804902845404135481366),(244,91819019944070),(245,23690879008),(246,98416089710726),(247,124804368777350),(248,14905419600110310195234),(249,92918531571846),(250,9298240006262598221958),(251,99515601338502),(254,9298253509369731408078),(258,37783396502000237560561704),(261,255045873673483131460744527882),(267,10847144912192706764806),(269,1085494518286573769),(272,100066833784966),(273,126456253825191),(274,126455112851590),(277,7302553858654636807934968194465862),(280,1121528813870399670),(294,1342130966025822218),(297,9335151509361906786461),(299,8707921659766498492554),(300,128654404575370),(304,7383693401798483610300883088785451),(308,63140865388219903370051416335550316610),(311,76473708765689471985008826),(312,6308626457),(313,1067478468093370536),(314,139104395698349),(316,5111711970866114490478215791067284),(319,8892389092256384262289),(330,4243233078744483151910),(332,9150548930945954291766),(335,136349643120727),(336,279804675123363607700318855202),(342,131953811923116),(347,1378131176279400466),(348,1378164161628233746),(349,117657945710681),(353,711652312129151006),(356,837769598330101906),(357,1089973376620331187),(358,1089971177462849682),(359,1089973376486105234),(367,136353804386393),(373,134706416558269),(382,9298212923638247186507),(383,963883580156223566),(385,9187573055923731357912),(386,6715299469140554866704),(387,8597218685024632193230),(392,1121528812863414441),(404,9187577560622870315189),(411,307039355139001662269479469084),(418,21475762236),(419,8966171588044359581788),(420,9003105606937009922230),(433,156547503123609431374476603121202731696160),(436,14794739153262386675778),(442,16617114724944771795730637837180223498),(446,103375480398456633684475911),(449,12027664488512367419398),(450,12027736546106405347334),(451,12027736550504451858438),(457,12483543073),(487,12175256455500821782571),(488,262473514573395310948597170186),(491,1058472916629209118),(507,1026938926769234119),(510,113813011087375),(518,136905372336297),(531,19109680895795185690677187267669344262),(533,12470404365078758055954),(534,12470512451469814947858),(535,12470512453668838203410),(557,9335174030106943537182),(560,309521584070562937158926565408),(564,1139531666568159420),(566,121508719665298),(567,134702188167317),(568,9335146994218279608473),(581,8412683686993449918611),(594,133605830647955),(607,136354006220952),(608,819754099772031030),(624,10604380193),(634,14942425704639981224002),(635,15052993575241854238749),(637,2515266406971510306941989988876316),(639,66196547657538609962229900),(644,100954161428869262558674958),(646,34760307072599182939512861),(647,1540278906819895321),(648,1089992620221554834),(649,491551),(650,12618090910408166268998),(651,57491443542417847953778846112267059206),(652,12765709898993713274909),(653,4243233078744013463607),(654,8296213655892576140887563882962958),(655,43432857034774),(656,1400676115538296870),(664,194620672491619),(665,194621209395299),(666,16242262243),(668,15705358563),(669,16242229475),(670,136355885326525),(675,4612194984015327363104),(676,601711403275925317177991463003),(700,13282160193960348811304),(701,297137347494716228791800496162),(702,13282196226605859799080),(711,626472924476808980763803721880),(712,1080992019110232232),(713,1117020816129196200),(714,1117024664621220008),(716,8458074324795659913752771180585042),(725,8892389103251701981326),(734,14905473674646081077292),(735,13429788193594314162220),(740,9335151511563211866284),(741,70729097265498519908860042),(742,138554573168812),(753,1085497268139040913),(761,1878064824006098994),(773,86871821565985),(779,15053083660431359901748),(780,13724936101522781667380),(781,921139219441970303187357958226),(792,9335169527061367193780),(793,9150688575523980214422),(794,1135041812513849524),(795,1135043461982617780),(809,9187577545777181294761),(825,65288783476248604570755208),(826,3539038),(827,14351864145614343323654),(828,120410415939723),(829,14499438098204019736582),(830,14647012050793696149510),(831,14315123789751604543522),(832,282280554021248159845097685010),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,3449143),(837,13355929156955920539687),(838,3514655),(839,3547439),(840,3383390),(846,3449113),(847,3514649),(848,3547417),(849,10470162465),(850,3416349),(851,3514653),(852,3383583),(856,963869287847886934),(857,423355959239458838),(858,2271889873848535090615370251567138),(859,277331515939561726010775109666),(860,1135020366264647741),(861,14499591248083033849922),(862,3187043),(863,990912324880752787),(864,3186983),(865,3186987),(868,3383599),(869,927841589400092687),(870,56628540162062),(871,131951999180833),(872,1117010367546597430),(873,3186995),(876,3383607),(878,708174244735740890134583304224),(881,3547447),(882,9150404784419448447030),(883,80273610948675),(889,3547457),(890,534855082268526168386226962446),(891,2028448957264014187361744988487686),(892,14647165200672710262850),(893,3285347),(894,3318099),(895,14942313105852063088706),(896,15052993570294320398402),(897,711649014735487006),(899,1058470170803519626),(900,3187019),(901,1139544862318485692),(902,70730204155700334916419617),(903,3481935),(904,3514703),(906,3187027),(908,1035908187906162790),(910,3383639),(911,34760011924706101771370518),(912,3514711),(914,3383643),(915,264946977058585738679398121486),(916,532359555005559852862892752910),(917,3514715),(918,3948013102772724670478),(919,73450877613230597279957178),(920,1089951383434608754),(924,3514721),(925,1080944184179867760),(927,702641815480746017),(928,1116972981198831736),(931,3383655),(932,3449191),(933,3416427),(940,3383659),(941,132506990731465),(942,3481963),(947,307042983687456028022492430370),(948,1053922586415644778),(951,3481969),(952,170431214968882),(954,1058472920723611849),(955,3416435),(956,3449203),(957,287236849347507371761057022026),(959,1855615545748684832),(960,10551929453568162258970),(962,8523368657784717525126),(963,231455318769752),(964,396364600662482975),(966,12765628834750780792858),(967,27506272499040244306853919),(969,4612231017210527318076),(970,9335079442971775959221),(971,62128715694112),(972,247724370334842902),(973,563013732344250460),(974,420),(975,3473502),(976,4243215057748501389391),(977,9298276038364058403016),(978,102264782921820),(979,16107651151),(981,102266997989527),(992,1135026962529230864),(993,7018337715373039016012984512905307),(996,8080385559347973898273),(1000,963870386016215063),(1003,810742502202212376),(1011,1026919683100868776),(1017,138553096110173),(1024,708176662587380121594640662619),(1026,76473745663672971553325268),(1034,15369224225),(1042,819735405792378934),(1044,102264380407942),(1045,2454431560583041301546289728946210),(1047,927821796849270897),(1049,14315123807345938333762),(1051,65892250104241704473247834),(1052,954873081964347526),(1054,6308495377),(1056,34456821063449881121734662),(1058,9187293788211378331784),(1060,133605831188693),(1062,133605831123122),(1064,8486497687635838484680),(1119,2914833282518483197974),(1126,1035926881885814886),(1128,4929190102657733283864413920157751),(1134,1116991675178483832),(1151,1094495120471548102),(1152,136355549659256),(1153,2629919),(1154,2213857004418918203417),(1155,1058470171944542394),(1156,1117019161626460249),(1157,563001633689305117),(1158,29058531360),(1159,3468204076233776087054),(1160,3449209),(1161,544997684231733280),(1162,544999333565956128),(1163,98416425255046),(1164,1094503917638443206),(1165,125358889951385),(1166,23879015370781403396653070),(1167,74960263473328473252757536),(1168,13872496542763753201752),(1169,2892063),(1170,4464580488581160943638),(1171,66528238878808),(1172,51683221241888),(1173,4464580496829713006630),(1174,614088687900872197106937569428),(1175,131951999713310),(1176,2028448957264014187371642338213922),(1177,3481959),(1178,932325396946477086),(1179,66527433572440),(1180,226507516444776),(1181,1058466873409683663),(1182,13893189703),(1183,127008023109834),(1184,1040450275608486038),(1185,118211393167499),(1186,13892804747),(1187,8966135548799832473746),(1188,120960977592459),(1189,3547423),(1190,113812742217863),(1191,1360143716006101034),(1192,12617969311018801094687),(1193,113812742398087),(1194,21475762208),(1195,1080983767806247005),(1196,3506270),(1197,28411527819529241829228558),(1198,13892698183),(1199,113812742332561),(1200,13892116495),(1201,1026938925829267591),(1202,8486470663288824971398),(1203,1094477525801844870),(1204,8043712770668483002454),(1205,12618090910408166268950),(1206,1288059732078305294),(1207,71635238106271946609098888),(1208,139104596893867),(1209,139104396075240),(1210,1121523864993988761),(1211,1139547611231568050),(1212,8892393622246237094026),(1213,963850593868234838),(1214,55314591967526261657600136),(1215,8855364980472881545294),(1216,104576031414278396255133725),(1217,86322065752154),(1218,28413151371729298268962848),(1219,837756952402681990),(1220,3481903),(1221,62124957368334),(1222,8523413693780991590534),(1223,103367400792108542938767439),(1224,1094498968963571890),(1225,1445703312833036319),(1226,1094498968963571893),(1227,614088987475869826967646462031),(1228,8929206034605582499975),(1229,3449175),(1230,2810143),(1231,31133086873890274568036377),(1232,1053969321029198031),(1233,28411786127989469291397134),(1234,463922442357047310),(1235,2892119),(1236,3416445),(1237,16980418748),(1238,1139547611231617208),(1239,12215115830),(1240,307044494512621594589463330844),(1241,1058470171944542378),(1242,986407080079843475),(1243,1139547611231699122),(1244,1094504467595583658),(1245,270242368471695374),(1246,3416411),(1247,127008023109774),(1248,1139547611231748312),(1249,2744607),(1250,9187528005075795230806),(1251,411077715929231053555777610326019267510278),(1252,990912328639307915),(1253,8486484121853924925523),(1254,73450582456316567458594962),(1255,1040455772025569414),(1256,8633787858466026315806),(1257,6174736409),(1258,977399330801049742),(1259,74961333870937287085711431),(1260,1139544310817661106),(1261,127007485845639),(1262,20106885878557485376720364446039662618),(1263,972895731307430035),(1264,118211795427475),(1265,16174620839),(1266,423355959239426062),(1267,16711983288),(1268,132505715417264),(1269,8892371093803075444872),(1270,127007485730951),(1271,16174678121),(1272,21475098641),(1273,9298244509316563935374),(1274,16174678125),(1275,118211392684167),(1276,136351858475181),(1277,101716705247376),(1278,563013732343971872),(1279,1035947773277192231),(1280,767614104159990935534042480678),(1281,7969898772231695442056),(1282,9298280542513911234761),(1283,1135039612953428140),(1284,113809588076679),(1285,128657491878086),(1286,2028404384168011861222355525255174),(1287,264949393987766173110248816646),(1288,231462835003508),(1289,1693419988063027285),(1290,837748151007035408),(1291,206716307144729),(1292,9298275992726473170974),(1293,16175169585),(1294,1630414672786972770),(1295,170431214968854),(1296,4381532820947813810562706373492768),(1297,1612345298024710199),(1298,129207784136843),(1299,1058466322848464911),(1300,129207314800782),(1301,129207784038539),(1302,9335151499467107565724),(1303,16107815056),(1304,544997684231782488),(1305,1139543212648317098),(1306,8412701704141543784598),(1307,8523413693780588937350),(1308,1085497266461556937),(1309,9335043359741817061408),(1310,1139544862318485724),(1311,65289853522512868277403784),(1312,127008760782983),(1313,1040455773166624934),(1314,1139536064883155144),(1315,9335079442422691348680),(1316,986406529451647123),(1317,118211393175753),(1318,1558314196654440474),(1319,990912328639144083),(1320,129206173646957),(1321,1630433364417462346),(1322,16175136817),(1323,9298248997517256466510),(1324,282280555275775397087943393298),(1325,9187568539678377894089),(1326,1058466323049865370),(1327,1139547609218121885),(1328,16107307057),(1329,14020088508102268911676),(1330,972895730905194646),(1331,1094495120404332698),(1332,118211594215559),(1333,125359158403272),(1334,118211594494102),(1335,87420973432966),(1336,9150670557827942875336),(1337,968389382498336903),(1338,12618090908207934595091),(1339,125358889926855),(1340,10551929453568162258958),(1341,468430990793433110),(1342,75264635376617605148623000),(1343,337596333627023709270175763812502137659424),(1344,1914089222441615402),(1345,968389382498762887),(1346,233649442471950),(1347,9298280542513307254996),(1348,127248408177052279909048358),(1349,132506990739505),(1350,139104060383445),(1351,990912329109119178),(1352,1094495120471548054),(1353,138554640253160),(1354,1094498968963555482),(1355,129207314800838),(1356,1121530462063894697),(1357,136905573990569),(1358,819734300642762767),(1359,409875946682949654),(1360,10551929440923711389721),(1361,129206509101195),(1362,2028466291749516060052333485178886),(1363,563016481593081944),(1364,423388948615282714),(1365,481935743771099215),(1366,68725584314442),(1367,2028466290842674116885172300431366),(1368,1099011915513651410),(1369,1053963273782313166),(1370,175930249314333),(1371,990912328974688403),(1372,13356005721448725102666),(1373,7342524800849396482188),(1374,136905372786864),(1375,16174096433),(1376,21476286496),(1377,3506207),(1378,1040449725517127830),(1379,68725584363552),(1380,3394610785512663023642),(1381,900821639964467334),(1382,15052993570294521757762),(1383,5903665248452677296264),(1384,1139544862251368668),(1385,3407966),(1386,563001636373659677),(1387,886441239347285044121161228386),(1388,1855551773738893372),(1389,75264524642054433703165984),(1390,120410415964299),(1391,29922832695026112912244742),(1392,197370726055965),(1393,51680737902614),(1394,118761685926023),(1395,131955220398112),(1396,13893189767),(1397,1121530462130856089),(1398,8486475169637500305608),(1399,1035945575932575944),(1400,15089999657227509891106),(1401,13208413754460270772294),(1402,55616380669045303061651592),(1403,1121523315976634537),(1404,9298276039463033012434),(1405,1121529913046130869),(1406,73450914556265487358607560),(1407,8560329705974331457736),(1408,1040455772629557383),(1409,1121530463808970968),(1410,202317723697256),(1411,1139547611231781084),(1412,1121529911972389045),(1413,981886983817388059),(1414,9335174029561080512725),(1415,1085497268340605101),(1416,1121530461929537689),(1417,16175169641),(1418,986403780672577675),(1419,1612416766616289350),(1420,1396163716932059167),(1421,1062978719844090062),(1422,1040450275608510671),(1423,136905372827879),(1424,13892698187),(1425,9187573055923462799573),(1426,1630427866926506058),(1427,6308626464),(1428,128654404575375),(1429,1085497260689260576),(1430,12507189738243388162054),(1431,11031603344631304355874),(1432,9298280541963685781732),(1433,1040449725516931207),(1434,1035914785914806322),(1435,599232500292500697545736077446),(1436,1139547611231781052),(1437,8634112174271495790792),(1438,19260735520),(1439,132506923172013),(1440,1139544860908806301),(1441,297140974714950986839901093940),(1442,1135039063265132746),(1443,102266662387880),(1444,2068998919981883390543564107759622),(1445,76473745650166571388862664),(1446,9335174027361923064008),(1447,9298240006267967594703),(1448,1022419930287661190),(1449,563001636373790749),(1450,1139543212648267957),(1451,118211594018951),(1452,69521389070624687260237980),(1453,1139536064882999453),(1454,76473450484245344258850973),(1455,1666456664415027250),(1456,1139543212715376813),(1457,21475328025),(1458,118761685827667),(1459,4908912642396202648349303235002568),(1460,9187518997880835539030),(1461,1085494518957662409),(1462,118761685925911),(1463,8966203116541158547657),(1464,132506990485703),(1465,1026938925829316761),(1466,1040450275608436886),(1467,623996742166823858302160109778),(1468,9298276039463032750258),(1469,1139544311555875029),(1470,1044962120432017577),(1471,1044962121573015718),(1472,1139544311555596466),(1473,76473450488742895968469198),(1474,6937420966373282454330931436748870),(1475,1058466873409495179),(1476,1058466873409249419),(1477,990912328638914717),(1478,916177787583101432530488442964),(1479,13318999609771288756258),(1480,8966158070098450612307),(1481,8892371093253520957623),(1482,127008761258150),(1483,1139540462862295195),(1484,720655664502865969),(1485,16617053865334444458579703742448394246),(1486,1040450275608019079),(1487,9335137998014275797193),(1488,1139543212648243401),(1489,41210997042101471170265910130560843831),(1490,1139544311555645621),(1491,5132051341429416895471237310562492),(1492,63475173277808086433841299),(1493,8929215044004330766538),(1494,1040456872678293703),(1495,120406858768467),(1496,13208386729564038815782),(1497,318538525087338821254070603741081563889698),(1498,118761684885527),(1499,120960977158219),(1500,73148646153823890047664334),(1501,1026942225773822109),(1502,972895730904850567),(1503,1139547611097555175),(1504,972895730502393991),(1505,1044962122311057576),(1506,8892371093803612315831),(1507,1121528813668958384),(1508,136904500256983),(1509,1121523315976560841),(1510,8560329705974532849870),(1511,136904500256921),(1512,623997044361412295409798979800),(1513,1121528813870399704),(1514,1139544860908806325),(1515,1139547609687875765),(1516,522480785271013458),(1517,166038135463974),(1518,132506721919145),(1519,1612416766616059942),(1520,108208048433055081739894822),(1521,1121529912375042229),(1522,1139540462862180509),(1523,990912328639299723),(1524,1121528814205862057),(1525,9335174030111171870889),(1526,65288746528717261354746001),(1527,139104396075113),(1528,13208337187767973437495),(1529,1094498968963309715),(1530,1117005967486845006),(1531,1121529911972421813),(1532,76473745663678469111447739),(1533,1139544862318100653),(1534,1094500068475166920),(1535,76473745663680668939780273),(1536,7896026205551489114135),(1537,1035947225669820618),(1538,1058466323519676623),(1539,596758130817680525437699489946),(1540,118761685901447),(1541,1040449725517127703),(1542,932356186828841099),(1543,132506990256273),(1544,132506923147409),(1545,120410416398475),(1546,13208413748962376736809),(1547,8412701696994047139994),(1548,13651153627726985224245),(1549,6937391252185562137352696987500616),(1550,14906410418417147592736),(1551,129207784562827),(1552,127007486197961),(1553,1058472920723677391),(1554,132506654736553),(1555,121510666248348),(1556,11437508310083813433366),(1557,1062978719843827884),(1558,128657491845255),(1559,13893156879),(1560,73450914551752541345202310),(1561,51680268075046),(1562,129207314800711),(1563,116006866083914),(1564,517249969341432039186687935647780430217282),(1565,896273507364036630),(1566,1396179110094872614),(1567,1121529913046376658),(1568,1121529913046393045),(1569,1094495119531794579),(1570,1135044011470176468),(1571,1094493471136538771),(1572,1139543212648333529),(1573,23689822240),(1574,1121528813937426601),(1575,1117020815256895700),(1576,1053962174002225353),(1577,113812742193227),(1578,139104396075184),(1579,163424407602926079720237907974),(1580,73450914506718744699060380),(1581,138554640253033),(1582,886441239347352598115571785826),(1583,544759813907237043329574289551),(1584,1089990971155439762),(1585,8966171583096624423118),(1586,1121523315305160857),(1587,1085494518957547689),(1588,100067437764751),(1589,544997683627753504),(1590,113812943519879),(1591,9298249001915302977622),(1592,5903674262249538740366),(1593,13355924648408021327914),(1594,1089970077414260850),(1595,8966104026902922125513),(1596,9335137988668561154249),(1597,9335174030110232346825),(1598,1139544312226742453),(1599,1914089222441812010),(1600,116009685147786),(1601,972895730904776839),(1602,131953610326070),(1603,113261912399926),(1604,131953609793590),(1605,129207314800775),(1606,100065222451254),(1607,1044962121573064870),(1608,9150404803113427607606),(1609,563016479981961241),(1610,1094503917571096746),(1611,128107534688406),(1612,131955221250102),(1613,8043600130098720235574),(1614,175930249486368),(1615,1747451634491203618),(1616,122407096840658888262115334),(1617,1639378441600868396),(1618,1819509228529131554),(1619,7637771786870221488182),(1620,113812741644303),(1621,1085492869086216368),(1622,9298276039463033053394),(1623,1094503917571219669),(1624,981904030141407378),(1625,120960977551507),(1626,1139544860908757149),(1627,7637771781922016583734),(1628,76472970657206052846985384),(1629,601707171482019217629267410998),(1630,1121529913046163637),(1631,132506990387373),(1632,10551947455322220896270),(1633,1040456872476926151),(1634,1121528813870399654),(1635,108208048433055081740124230),(1636,118211392708743),(1637,1049465171377447046),(1638,1035947225669755014),(1639,9335079442422691332250),(1640,136905372827849),(1641,9335174031210683580598),(1642,113260302041103),(1643,409871001766641678),(1644,126457193234599),(1645,113260301787166),(1646,12987070829527897997341),(1647,1085496717980573866),(1648,131955221053470),(1649,13825949809),(1650,3209981194294905790478),(1651,810742502202261534),(1652,4464634535077707710496),(1653,6715326496793754263686),(1654,1094503917571063974),(1655,1094503917638443174),(1656,1860043827621675046),(1657,995415378779332754),(1658,1139539913509134509),(1659,131956025802831),(1660,131956026753114),(1661,119859250954333),(1662,1139543212648366256),(1663,73450730012249808406995078),(1664,8855491084563197567006),(1665,8634062630277010899082),(1666,8486321992267675230262),(1667,65289927304997658451706002),(1668,990912328102027403),(1669,1139544861982433437),(1670,128103306305670),(1671,13577348635934797389872),(1672,8892141388778314014750),(1673,65289410570967669760229521),(1674,1121528813870096557),(1675,1139547610761617589),(1676,136905372410025),(1677,86871082917918),(1678,8043492043707663343646),(1679,132505983983792),(1680,29059588128),(1681,990912328639144093),(1682,9187505489283728957586),(1683,13651113095330339184727),(1684,1135026963468754974),(1685,1094503917571219657),(1686,7637672709877644050571),(1687,124806650757288),(1688,1026919682631073959),(1689,1135041812513841332),(1690,1693419988130340967),(1691,1099011914909573335),(1692,1094495120471548039),(1693,123615100178952994481725446),(1694,1012654900665982928595003260938),(1695,990912328102273181),(1696,1058466323049701515),(1697,125359158403271),(1698,1026942225505468566),(1699,8486430102296889712670),(1700,1121528812594897041),(1701,616567589962094740831800311960),(1702,1053941280395296874),(1703,1026919682631098536),(1704,927840490828922958),(1705,1035941176207327271),(1706,534854175943384603354314457224),(1707,1974501),(1708,1139547611231748280),(1709,9335174027362258354361),(1710,8928908745346887942176),(1711,1080990366620844071),(1712,963872585443115031),(1713,8486186851288941322263),(1714,7018293141067373108565363972071506),(1715,1117019163639873575),(1716,8966144560948835467414),(1717,1094502817254269082),(1718,12322888959833657655327),(1719,1396163716931960863),(1720,7600896314767626166301),(1721,175929444237344),(1722,175925887229977),(1723,9187311814154826997899),(1724,623987674079266907793443209364),(1725,13282160193960348950568),(1726,51679127060497),(1727,16711983320),(1728,9187406391946964574286),(1729,65289927304997659861041304),(1730,1067448230181216398),(1731,963857187447382031),(1733,8276163990502950379972210094309442),(1734,11143175551486863441958),(1735,15053106169082238591042),(1736,7896048723000072126550),(1737,1085469776858718353),(1738,9335016375533689962582),(1739,1094495670428459155),(1740,1058466873409659027),(1741,8560329705972183736487),(1742,1121530463808970936),(1743,15052993570294253289538),(1744,1085497266461548686),(1745,136905372786797),(1746,8966135553199758000274),(1747,132506654941360),(1748,432),(1749,321),(1750,4026925088),(1751,117570471175457090184601610),(1753,132504641413265),(1754,529893348768813499840763961478),(1755,139102986346675),(1756,136905372541104),(1757,1139547611231649980),(1758,29058629664),(1759,1612416773058781222),(1760,891425031574052344718489354278),(1761,13208954221050171277350),(1762,170427993702441),(1763,170434436194342),(1764,9335174031210683621558),(1765,549957784193497929607120731413282958934050),(1766,11438062316066542846002),(1767,9335151504965135564988),(1768,14942159955973921456143),(1769,950361788171845811),(1770,1139544311153205436),(1771,73450766964291902237237460),(1772,68725785690141),(1773,2028404384168011861222356397735951),(1774,1067482319538479302),(1775,8892294512816187121750),(1776,8892109854235006476430),(1777,491552),(1778,139104060121269),(1779,111829881547431942942285874),(1780,175938035580960),(1781,75264524642109967430238414),(1782,76473745663674069051441309),(1783,7584071712),(1784,1139543212647915689),(1785,1139543212648358057),(1786,139104597016669),(1787,393248),(1788,925728),(1790,139104396075057),(1791,12683968544),(1792,1044962121707233446),(1793,76473745650166568704188588),(1794,1010267275345448851108805279782),(1795,487304290122605574901487157182466651111458),(1796,5132066196407620030196674308309199),(1797,65288746582760457151651976),(1798,1135043460169924701),(1799,32040223946947669726396443),(1800,75264229273503114548084790),(1801,1540348726613663766),(1802,131957099675727),(1803,13208332681419566997559),(1804,136905372278929),(1805,1825612478803387970104063732891663),(1806,75264524660127115389788336),(1807,9187573052623585460403),(1808,10552181672741024563231),(1809,9187577548526832779416),(1810,65889777709046191922167814),(1811,9335137998015014060238),(1812,1085496717980688557),(1813,10551960991959693385750),(1814,1139547609419391129),(1815,139104395567249),(1816,8892357563211104788625),(1817,12618469225971206258775),(1818,73450656238788712510881960),(1819,1139531115671290037),(1820,1085497260689252384),(1821,1342130966025822235),(1822,1053962165746786371),(1823,117270269065093763763339330),(1824,13873068568094002593908),(1825,118761685377159),(1826,1121528813870317752),(1827,8043744286519219970071),(1828,15827716260403152658446),(1829,51683154042906),(1830,6383294111765278867592),(1831,48362825760364177378099336),(1832,5132014178744612506526785484234889),(1833,7637672708777528352904),(1834,6235720156976579199116),(1835,6309507128873035325576),(1836,309515236398254127625273671714),(1837,9297978718315480530976),(1838,55617266144289887205113992),(1839,122406174435901208373977103),(1840,1396149423280922662),(1841,51510100103062788887320299604199882780),(1842,118477903405421912725274630),(1843,9335174031210683146397),(1844,65288783476248604570755222),(1845,132506654679185),(1846,1117024664419754078),(1847,1121529912375025817),(1848,206716307046487),(1849,1598832846787977250),(1850,64684505060910222651138134),(1851,16107815098),(1852,1121530463137374361),(1853,139100905865373),(1854,1080962878159519856),(1855,113260167282721),(1856,539769061058762446553242501160),(1857,70730204155700334916419614),(1858,1135009366786375712),(1859,981883686357368922),(1860,13208386729564038815799),(1861,113262181203983),(1862,2454453842597238586166346861051922),(1863,76473745668169972097417368),(1864,1035927979517337616),(1865,10604445729),(1866,1117005967486820430),(1867,136351925338201),(1868,119857371365409),(1869,626472924476817994559859818664),(1870,9335137998015013798060),(1871,75264524430413293931511944),(1872,113812742217867),(1873,1022435325195247754),(1874,1058470170803527819),(1875,73450397984372232077918364),(1876,708163969013848086485068406806),(1877,9150553451042148909206),(1878,4612208498113751269468),(1879,8670987639219748421766),(1880,1080981568514555993),(1881,117660227666009),(1882,1116994972370567200),(1883,130302598029450),(1884,8929282597997666779214),(1885,136905372786737),(1886,117660227412057),(1887,128653464518689),(1888,1135024762164027481),(1889,1094495670428688586),(1890,1117024663345430617),(1891,136353804664921),(1892,6494033124652764766344),(1893,131955221053473),(1894,53198565918797843389309064),(1895,166033839439910),(1896,12282167329),(1897,12483493921),(1898,6174736416),(1899,129206508986507),(1900,4929207435329440567276729204687005),(1901,8966176092743297212598),(1902,9187573055923462799541),(1904,10604478497),(1905,113260301500449),(1906,1139531116342124698),(1907,126454441230369),(1908,711649014735487009),(1910,7416311777693990502540),(1911,75264524660099074420359198),(1912,203417369329699),(1913,720655664368648207),(1914,1630433364417265706),(1915,6493961063209630810252),(1916,74962367019223544285446278),(1917,75264524660099073212293150),(1918,1396172513025007638),(1919,75264635376620353927921863),(1920,75264635376620353927962834),(1922,1026938926030594183),(1923,413),(1924,76473450461721847758774429),(1925,65289927079803932852248712),(1926,76473524226180144594346140),(1927,626471110792954175489398464668),(1928,76473708761182573487227080),(1931,1040450275608043655),(1933,1135044011470176487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101c07e80f71735 0x1ba435481a51982 0x35325cdc0970296 0xd541968bfb184a) (w 0x102c3dc8e311736 0x288441f88cf1032 0x276423282af057e 0xd34283844d08d6)) (q (w 0x3a32510c4e51c7a 0x24a40a68405080e 0x1fe43f28aab13ba 0x13942398a210fea) (w 0x265c04b834d0bca 0x13941a3834d09ca 0x6440fe834d1dc2 0x2db417b43479746))) (q (q (w 0x1fd615786e90db2 0xcb45fd8c251d0d 0x1fd41ac83550522 0x11ac4ec8465057e) (w 0x3b841a3850708be 0xd1e0c881fd069a 0x1fea3fac34d0321 0x26f42048ce11302)) (q (w 0x33dc70a809715a6 0xd1c3fa8ee114fe 0xd1e2f284e508e6 0xd3440380850e59) (w 0x215c431885b0fd2 0x3c321a3c191068e 0xd1e0fe83470a72 0x1bb23facf0f03f9)))) (q (q (q (w 0x215c6a989551512 0x229c451889f0ad6 0x265e1088a889303 0x309c1a387f516b1) (w 0x12cc10d88a2868f 0x86e04b8bf51bde 0x2dc408815102f1 0x78c02580850106)) (q (w 0xa2414682f505f2 0x1ba436486d90e4a 0x369a3face3d06b2 0x159410387f50522) (w 0x86c1a6838f0b02 0x15245b249dd89ca 0x102446188eb1556 0x5ec272821b13ba))) (q (q (w 0xd044d58b5b071e 0x86e0c881fd068e 0x3c2416884b301d9 0xaa440385c70982) (w 0x11cc1a6875b1b4e 0x153c1a089ab16b6 0x139420587ad10d2 0x215c43183c71912)) (q (w 0xd1c0c8821b10b6 0x398c1aa40ed83fa 0xa5c14986e90dc6 0x354c59386910cea) (w 0x86e04b889b105a 0xa440738c970bc1 0x238410887f5117e 0x2ba2a4c17b1032))))) (q (q (q (q (w 0xfc2208f05106e 0x1ed46a287d303b6 0xa4414d80e701de 0x204410887f5117e) (w 0xd342a488d11182 0x26ac5ad817b09ca 0x86c29c81fd0682 0x3b41a3817b0caa)) (q (w 0x23aa10dc19103fa 0x14e420488c311a2 0xd044d5821b1302 0x3b40fe83470322) (w 0x29640a6880681db 0x10142508c910f1a 0x2b4c4948d45137a 0x21744318aab0832))) (q (q (w 0x3b442d885710d2 0xe8c2f284e508e6 0x6441a089ab16b6 0x3b604b81fd068e) (w 0xabc29985211b99 0x584341832b0e86 0x1cec1b9804704aa 0x11042598f050922)) (q (w 0x3f407b8d450fba 0x84445f80e701de 0x210c44788e31036 0x32242cb85e50812) (w 0x2e9c76d8981069a 0x26ac5ad850301da 0x7f41a381910682 0x3a0c2598b9081db)))) (q (q (q (w 0x86e27281c71d26 0x201a290c1c7103d 0x140c10d4549838e 0xd041a689ab16b6) (w 0x7f41a380ed0322 0x3a6446888188437 0x26ac10d8539038e 0xd041a685491dc6)) (q (w 0x7f41a380ed0322 0x86c5d38eca8437 0xd0428180ed069a 0x3b60fe83470322) (w 0x206210dc0971551 0x26ac78843479a3a 0x1a4611c8bfe8ceb 0x64428384651a95))) (q (q (w 0x32e4516478d81da 0x64429c8851136e 0x309c0fe80ed0c3a 0x1fd66978e9a8f6b) (w 0x3c0422f8a2d067e 0x26b454d83150f6a 0x6443c684b51afe 0x31640fe80ed0c3a)) (q (w 0x7b40b081928f1b 0x325c782812f0262 0x9f44db8a7d058e 0x16246f685c90a72) (w 0x26ac5e4864b0b0a 0x28ba097c61d0682 0xcac0c18189003e 0x34bc15f8315055a)))))) (q (q (q (q (q (w 0x4bc66985c50b52 0x192c2c48ded1532 0x26ac5ad861d1792 0x1e342818bf90682) (w 0x7e0fe819101da 0x7c3f5834f1ae1 0x15a076c87b10e6 0x4be04b8bc1178a)) (q (w 0x220409784b30f49 0x21bc0768b5b0f4e 0x7c0fe84e510ee 0x3b41a5801e81db) (w 0x21f42b5891e81db 0x3c1424a8c491da6 0x3b6402b88791782 0x7f42728ea716b6))) (q (q (w 0x220443b80ed003e 0x3b600f834b012e 0x2f2454c8be3168d 0x21dc30e8e6716b6) (w 0x3b400f872f1d4e 0x7e00f834b03fa 0x33a2076ca57114d 0x25c0d2412f812e)) (q (w 0x64604b81a88263 0x14aa0d2c09708f5 0x25c0d341a9812e 0x6ae04b81aa834f) (w 0x132a0fec0970999 0x25c26442ad812e 0x11fe04b847e88f7 0x11f2240c0970901)))) (q (q (q (w 0x25c267447d812e 0xfd604b83f48993 0x256a265c09713c9 0x25c48744cd812e) (w 0x14ae04b890a899f 0x2a9a397c0971345 0x25c571478d812e 0x1ed604b89268f4b)) (q (w 0x256241bc09715a5 0x25c3cf48d1812e 0x1dee04b877a8f3f 0x1aca485c0971709) (w 0x25c60d46b3812e 0x247e04b8b52921f 0x2f6214ac0970529 0x25c1384927812e))) (q (q (w 0x6e604b81b884e3 0x1e4a3cdc0970f35 0x25c6194793812e 0x256604b89a49253) (w 0x392a4adc0971bb1 0x25c6be4981812e 0x3c604b80f09347 0x28c23cbc0970f2d)) (q (w 0x25c75649a5812e 0x279604b8cdc93bb 0x3aa249bc097126d 0x25c56a4a21812e) (w 0x295e04b8e129463 0x11822ccc0970b31 0x25c02b4461812e 0x20f604b883c80af))))) (q (q (q (q (w 0x31aa53fc0971cd9 0x25c7154a99812e 0x59e04b8166954f 0x261251dc0971475) (w 0x39244684097812e 0x2aa6390847e930b 0x1f463e88c01100d 0x1202569c5c3161d)) (q (w 0x33944064ad5933a 0x2182571c89710ae 0x2c3e458881719ca 0xe841ef80091a0d) (w 0x1eca593c40107fe 0x1d40c84b539b0e 0x39141738d3296b3 0x1ac0ca4b659606))) (q (q (w 0x128c254870096db 0x2e461738318970b 0x320a4efc11b13bd 0x325c2c84b9b823e) (w 0x114405e86f68b23 0x2e8e21f8ac48def 0x2d400d804f0d09 0x2a9c0d3828d0516)) (q (w 0x6e04286a90d92 0x2c0a5d3c5c718e9 0x9dc55e4bc18c52 0x2cc0984bc5963e) (w 0x4ea059c0e90252 0xd3443f4bd993d2 0x71c5fcc81d17eb 0x30060c480a697ff)))) (q (q (q (w 0x20da60dc68d11a1 0x4d40574c279352 0x55c0ca4c33832a 0x252c0c84c5980d6) (w 0x320e196835498d7 0x119424a8bff1475 0x1f7c0e98de29923 0xcb464888f9096e)) (q (w 0x12de23284670cde 0x324635686891add 0x340a65cc3b1152d 0x86a66ec1710192) (w 0x2b540d54ce58846 0x33de390851499d3 0x207a68ec4230991 0x14bc4774d4b88b6))) (q (q (w 0x2a402c8eb69ae3 0xc546a74d7d87fe 0x162459d4d87862e 0x362662a8abd0bc2) (w 0x356e6c485d91ab5 0x31ee6bf8c7b1489 0x300a4cec99d08f9 0x282c5e48ccd185a)) (q (w 0x30b63b085be9807 0x21c204cc0990369 0xc1c3254db1869a 0x29126eccb03060f) (w 0x2d9c2224ded99a2 0x2d9e2bf8afe888b 0x333c1df81451239 0x171c5f2491d89b2))))))) (q (q (q (q (q (q (w 0x5040158db497cb 0xf44ba82450286 0x162c18882a9062e 0x2bdc5f585349b6b) (w 0xdc26f7c58b1382 0x2f146a84dfb99a2 0x384e581862b1bde 0x2c0038bcb1071)) (q (w 0x384c5e28d2f001a 0x2f046f7854d0c56 0xd346c9454d9606 0x3c1c37483591dd2) (w 0x2c003829113f6 0x171c68c862b001a 0x17842ed86510c96 0xd2c5a348399aae))) (q (q (w 0x1d242ab82111c22 0x31d429785690f3a 0x1da469787e7136e 0x1c6a788cd1466) (w 0x173c697800d0016 0x1da641c858b1aae 0xdc2323c64717f5 0x9d4323864f0c52)) (q (w 0x355c41c85890ed2 0x191e03a81a684eb 0x1da643c895910a5 0x1554108852f10cd) (w 0x108c1564bc18ab2 0x35dc0bb85ca9bdf 0x117c6c48d45069a 0x2d6c2e085d9145a)))) (q (q (q (w 0x355c5eb8d1718f6 0xb6c0ff88390b12 0x9d4315864f05c6 0x2c9c03884ca82ef) (w 0x1eba0e4c45b0392 0x3c1c374806113e2 0x39c0e481b31afa 0x2d6c22f8d891a8a)) (q (w 0xb8c0ff866f18f6 0x1764315864f061a 0x17046ab858906e2 0x9d47168d0d02ee) (w 0x356c6048de51072 0x18ac32782e31b9e 0x355c41c858904ea 0x726211848082ef))) (q (q (w 0x20f20bbc54d02ed 0xd2c43741cf839e 0x29546fb427582ee 0x29142c48e7f0b97) (w 0x354241cc177113a 0x2c9e338833f17d2 0x39fc2c58a8b1b59 0xcb419f83411aa2)) (q (w 0x18ac4378b830ce2 0x229430389270832 0xe8c5d94a8b82ee 0x35441b883c5044e) (w 0x16dc2e3859d0b3e 0x2a2c44c841f164e 0x1d2c44e882d1136 0x18ac4378597106e))))) (q (q (q (q (w 0x17c415889270c52 0x22943ce87790c0e 0x107e0bb827510ae 0xa541b98dc7091d) (w 0x1a2444f88971aa6 0x181c49384190f3a 0x229413a88570a9a 0x37b444c448f82ee)) (q (w 0x249c44e848f0846 0x198c0bb88a50c0e 0x354c2ab441f883e 0x227c20f864b0ad2) (w 0x153413a879d0e92 0xcfc164441f82ee 0x38b46c080cf17f6 0x187453e85ff0c02))) (q (q (w 0x9d60bb8275135a 0x9d4452852f083d 0x5dc44f85970a72 0x140441c42758a9a) (w 0x16bc0328a3d07b6 0x9d44508a330b82 0x22746fd441f82ee 0x22842e0841f0c52)) (q (w 0x39fa20fc17704ea 0xcb41aa8d2f04a6 0x187459c8de50b12 0x14ec5f589ad1382) (w 0x9d445085c1083e 0x15340bb8f070dd2 0x3bc0df879884a7 0x107e0df890484eb)))) (q (q (q (w 0x16ca247c3790aa9 0x6fc550454d8cd2 0x227639084809073 0x16922f9c5f3106d) (w 0x1202482c1e303ce 0x6ae26481ab07e6 0xcb40dd8b3d1981 0x18fc3ab8d7a947b)) (q (w 0x31bc53ecaf10f1a 0x22dc41888ad1176 0x203c5a981a69517 0x2c9e1a6880e9543) (w 0x1e7a59ec1c710e2 0x8e40564a819502 0xe4089897c9707 0x2ece27581a892fb))) (q (q (w 0x203c59e80e70d65 0x22d25f4c1451b62 0x12545d94beb8bc2 0x367a63dc733167a) (w 0x22e425084a715e2 0xc5c5d98a4d06aa 0x1ba43998c7b0282 0x22b435586a9137a)) (q (w 0x51459e88871062 0xe411381651156 0x356e5f488711b22 0xd5464e83331bb5) (w 0x2cf44438831115a 0x89c42c8dab01ee 0x51440781a70262 0x356e6d88d5b167a)))))) (q (q (q (q (q (w 0xec45ad84690975 0x2a8659e8aa088d3 0x29423481850275 0x69c03880311542) (w 0x5144078b3d115e 0x364401c8db1063e 0xc5c119823910e2 0x11a659e89f0814b)) (q (w 0x61423480af0f65 0xb6432084950276 0xd541ac8263066e 0x1ab435489110dd2) (w 0x8e418b88b9014a 0x5ec59e8831115a 0x2fa46c88039044e 0x2964388d5b1176))) (q (q (w 0x102445a8ddf015d 0x35de047889708d3 0x22e26bdc8af179d 0x24446bdcd7b0c82) (w 0x2cf403881a70d5a 0x50424a8145101e 0x4e40c3866f0c0e 0x364401c8be9014a)) (q (w 0x36c418f8d5b1176 0x1e0c6bd4d7d90e2 0x1aa45504d7b892a 0x181c0a081451af6) (w 0x29409c81870cde 0xc7c6c8803917d2 0x21c46ad88bb1b62 0x4e40c28d7d014e)))) (q (q (q (w 0x364401c8be9014a 0x25bc358403990e2 0xc6a052c0df030a 0x2ba173c64905ce) (w 0x37c0c286b104ee 0x1ab43c388b884ef 0x39c1b881310972 0x119c17382770272)) (q (w 0x51459e88af0c0e 0x7ac0574277892a 0x19bc27281890352 0x36440198b3d04ee) (w 0x17ac17a4277892a 0x19fc1ac842d0452 0x36bc22983330e2e 0x196c64e86610002))) (q (q (w 0x1bcc4d480f7009a 0x1cd40d3813103fa 0x1aa436c87250e7a 0x13ac63d8bb31592) (w 0x22b424a82771176 0x203c59e88871062 0x440b288ab028a 0xe442c8db1063e)) (q (w 0x9de2db88711b22 0x1c407380a50275 0x51459e81a70262 0xc6e012813a814b) (w 0xcc05780ad030a 0x1ba41ac82910bd7 0x2cf413b80a50d52 0xcc01c8db1101e))))) (q (q (q (q (w 0x69a052c8711b22 0xd6437486a91de6 0xcc0a28b3d030a 0x240c09842779b22) (w 0x9dc09d80e706b2 0x36440198145167a 0x22ec39c8bb284ef 0xb9c1ac866d0de2)) (q (w 0x19c2324c495167a 0x31ec05388bb0312 0x39c01281310d52 0x22ac0a2880f167a) (w 0xcc6d8831f02ca 0x62605288711b22 0x19c445d8c4b1765 0x19240c48139030e))) (q (q (w 0x203c59e8277092a 0x36c418f81651156 0x21c46c880330072 0x6140574187814a) (w 0x6161488d910066 0x2f3c11786431171 0x32746d783330cfe 0x1bcc488804d06aa)) (q (w 0x1cdc0d38131149a 0x2ecc35487250e7a 0xb9c33688bb18f6 0x22b424a81890272) (w 0x203c59e88871062 0x21640b288ab028a 0x6144578d910066 0xc7c01c80a5030e)))) (q (q (q (w 0xa442f588711b62 0xe64388d91030e 0xe2052c33d1ce9 0x18246c5418583b6) (w 0x6a415c84a70942 0x19fc34384e50da6 0xb4c1318197066e 0x1ba43998355065a)) (q (w 0x1aac35480b11352 0x64439784cf024a 0xc5c07380251172 0x20c445681430276) (w 0x5ec42c8b3d110e 0x61e038880f044e 0x1ac0c4c239015d 0x35c09281f30282))) (q (q (w 0x76c01e8185030e 0xb9e1de837084ef 0x9401481410482 0x22bc0c380e104ee) (w 0x61e0c2803d03b6 0x1ba422c801b0e01 0x2f3c45c83590c82 0x1e2c0d48407080a)) (q (w 0x20c4456890d0e7a 0x125459e88af110e 0x4e407084ba8037 0x1784120c241076e) (w 0x3a7a13bc03d03b6 0xa7445a8277062e 0x9c44b801b0522 0x9de01e808f004a)))))))) (q (q (q (q (q (q (q (w 0x190c0738c6b0f15 0x22e42f085690482 0x76c59e88af179e 0x61c24a8071007a) (w 0x2cf454c4241901e 0xc7e4578bcf1172 0x90445a8187092a 0xede06b81948483)) (q (w 0x6a472984e503e6 0x243400d873d112e 0x9dc12082910146 0x76c59e8187092a) (w 0x6e4078185007a 0x4940c3c02d05cd 0x50c0a080e101ae 0x22bc11c823d063e))) (q (q (w 0x76c056803d03b6 0x2b2120c01b007a 0x76c12088b51bbe 0x90600d803d03f6) (w 0xf40ed8b830285 0x9de12084950036 0x1ac0a0818703e5 0x2b40538239047a)) (q (w 0x125413b80e101ae 0x76c457801b0482 0xdc200dcdb1007a 0x64c07081879dda) (w 0x6c05288af00da 0x9060ed803910e2 0x12540d481eb0159 0x2e646fb41eb89ca)))) (q (q (q (w 0x34213bc1db167a 0x11ac22f82ef0266 0xaf413b803f06e2 0x65c0c9806b12f6) (w 0x22bc12086b101be 0xe4438801b014a 0x214267413383b6 0x2b42008291112e)) (q (w 0x39c6d8880f167a 0x76c0998033005a 0x37c72686b08483 0x7ac09d427783b6) (w 0xcc1208277032e 0x6c0528b3d0266 0xe60ed803910e2 0xae42f282111515))) (q (q (w 0x1bfc3698655081e 0x8a40f8867f066e 0xd5417b82f904c6 0x6a425384a106b2) (w 0x1ac416888451172 0x64c272806d0142 0x1a243748733032e 0x1aa405880d71222)) (q (w 0x6446c881250d5a 0x20c445680e7004a 0x5ec42c8b3d110e 0x2946d8880f03b6) (w 0xe403888710036 0x7ae39c88d08267 0x28409d84951da9 0x2cf40cb819309ca))))) (q (q (q (q (w 0x21c400d80a503b6 0x35da052c1330072 0xfc1b841338066 0x22c44b84690483) (w 0x1ac4036813312f6 0x29407080d701be 0x76c00d8039030a 0x1574325401b915e)) (q (w 0x192c5c886508073 0x4ce3ae879e814b 0x6162dc8f0715b1 0x37e213bcbcf1359) (w 0x2cf46fb42ef967a 0x11a65148538863f 0x203c59e87d1099d 0x192606782cc8bd7))) (q (q (w 0x1a02355c0b70d01 0x7fc701473585a6 0x1ad611786b48f0f 0x1ac249ccf071271) (w 0x19b419d833f1be6 0x15a448a496f8b82 0x176c45c89158522 0x181c58f897b8bbe)) (q (w 0x21c429d8b3d12de 0xbbc45a85350b82 0x177c48a85da92df 0x1ac4315897a922b) (w 0x17043368607167a 0x1ac419d82ef116a 0x31bc4fe462b90e2 0x37da4bdc8bb167a)))) (q (q (q (w 0x1ac461289fd8522 0x2cf463789150b86 0x22d44b785350a76 0x377c55e4a8b85de) (w 0x2b6641e87b29543 0x2cf454588b91542 0x2a2e29d82ef116a 0xaac29d82ef16d1)) (q (w 0x2a8654581ff03f6 0x27c42f08a110dd9 0xaac55088b918de 0xbbc45a8b3d0f66) (w 0x2a2c0ff81fb12de 0x2a2e2b489389423 0x1bb448882bb0c81 0x2a2c2f0829106b2))) (q (q (w 0x25ec19a87f10036 0x22e463789150b6e 0x22ec17788b5167a 0xd6215dca1112de) (w 0x295418f496f967a 0x14ec15d857f12f7 0x18aa15dc2ef116a 0x31544b98251047a)) (q (w 0xbbc45a88711466 0x31bc49c462b8576 0x2a2e15a82f49423 0x20c14b829315be) (w 0xb44144855700fa 0x271435882110d9a 0x15a450888b90b16 0x22dc17788b510b2)))))) (q (q (q (q (q (w 0x24cc6d486e30d1e 0xc7a144c8970f3e 0xa244bd4aa18522 0x22d4438824704a2) (w 0xbd2144c62b05de 0x1bfc1f2879b0bd2 0xc7c6d486e3194a 0x15642ab844d06ee)) (q (w 0x1ac4108837105a2 0x22e42c589c50b12 0x20c445685691422 0x22d44578859110e) (w 0x1e7c49988b705de 0x34842f0431f9176 0x18ac59e831f06ef 0x22d466f88971b52))) (q (q (w 0xa242d885b705de 0x179c2ce42898576 0x22ac27283c71556 0xcec3178e370cde) (w 0x22e435883711272 0x22c44e28c250b02 0x15a42db85c71d12 0x21c455085e10bbe)) (q (w 0xbbc45a88af10b2 0x1d7449988b3116e 0xc7e44b82890f3e 0x284474489c51171) (w 0x22dc17788590ad2 0xc7c1bb879f1266 0x2cf414488b31b52 0x22d2144c2ef116a)))) (q (q (q (w 0x19b218fc2ef12f6 0x24543038c6f1b2a 0x14345934377967a 0x22ac3378b5b0fe2) (w 0x1ac419d8e370c5e 0x221c41888ad0b8e 0xddc50888b7115e 0x16042c1856910e2)) (q (w 0x22d418f857f1172 0x22bc2c0837105de 0xdde18f82ef116a 0x3a242f3c7490f39) (w 0x28ca315c8b71166 0x256249ccc5517b6 0x69a593c859185e 0x4c25b4c6cd1c76))) (q (q (w 0x1fc6e88ca101ee 0x1b0c4af880f16d2 0x1ac41688ca5193e 0xa4c2ef87b30b86) (w 0x162c59382910536 0x20c44568a111172 0x252c2cb8b3d110e 0x15641b98a971156)) (q (w 0x24e4144879f1266 0x15a43158da90d1e 0x22c442c8211063e 0xbbc45a82bb06ee) (w 0xaee1e38a808513 0x181c59e86651229 0xdde59e8914863f 0x22e2315cb3d1bd1))))) (q (q (q (q (w 0x2fec59c860706ee 0xbbc45a833f0b8e 0x13721bbc8710512 0x25ea49cc5fb064a) (w 0x1ac41b8858d8b1a 0x22d445786250c46 0x25ee1bb828905de 0x117c26980cd088d)) (q (w 0x36bc1e18e3e888f 0x1ce455385a10352 0x1ba437886a90eb2 0x221c41888ad0c56) (w 0x3aec2f543c3967a 0x22d44578d591b0e 0x21c41a6828905de 0xf0c45c45a186ee))) (q (q (w 0xffc44b80850b42 0x2ca412c804700ca 0x1604223832b048e 0x14e422f83710746) (w 0x216430086030a5a 0xddc1a6880f115e 0x16dc144866f09ca 0x25ec33685c11166)) (q (w 0x11e17788b510e2 0x86c25380f714b1 0x52c4c08ed50f4a 0x2d6c22688ab0fe2) (w 0x2cf44568371148a 0x21642c684e5115e 0x19bc1a6880f0bca 0xabc17788b512f6)))) (q (q (q (w 0x21c402382bf0d62 0x347a032c3770512 0x162c6ac89c10472 0xafc35880651172) (w 0x22d44bd866f008e 0xddc438828905de 0x8e422e8caa808f 0x162c6ac89c10c06)) (q (w 0x77c09c40658c3a 0x22ac221843701ca 0x268c51e85eb01ce 0x377c11d87b316a6) (w 0x180c5ee85e10522 0x203c14482ef116a 0xd043f8831d069a 0xddc438833b0d62))) (q (q (w 0x265c45840e5808e 0xc7c07285690b06 0xd5437680651172 0xcb419d831d0d62) (w 0x216459e8377008e 0xa2417788b5115e 0x1bec36a404790e2 0x155c05b82b90a66)) (q (w 0x19610882f505f2 0x2cf4072cdab1569 0x125451841399176 0x4e60238138863f) (w 0x4e43f8801b15b1 0x397c3d2401b967a 0xd6465286b30996 0x18544204139993a))))))) (q (q (q (q (q (q (w 0xbe431f8049002e 0x2444098819105ee 0x1ba437686a90db2 0x203c00d87d10272) (w 0x221c41888ad069a 0xa242f28859167a 0x15a443880471176 0x327c1ac401b9172)) (q (w 0xae43a786d30de6 0xbe417a80b700ca 0x14b467840658422 0xd541288cdf0dd2) (w 0x2cf416883310d62 0xd6473985328273 0x1b6449986e90aae 0x22b409c80650dbe))) (q (q (w 0x165c1088b3d1062 0x15a400d858b138a 0xa242f280471176 0x21c442c82ef116a) (w 0x19615782f4808f 0x4e614488590c02 0x25bc14d8d490f65 0xbbc45a858b0d62)) (q (w 0x1ba437181390c3e 0x14e47838cbd1b52 0xa2442c8211008e 0x271445a857f10e2) (w 0x155a00dc2ef0036 0xbbc5f540478bce 0x201a00dcaa10036 0x2aa446841398322)))) (q (q (q (w 0x2832177c37b0513 0x8b4009826305ae 0x4ac1ac80b30252 0x18243cd40138322) (w 0x8b655281a48257 0x39f216bcd430801 0xd521bbc33b067e 0x4cc2d240138026)) (q (w 0x11fc72388108267 0x2ffc53c43c38a2a 0x94a2c6c867103a 0x167444645a19892) (w 0x177a2f5c35d06c2 0x15a42e5462b93fa 0x3a741368c548d63 0x2ffc6fb426d9466))) (q (q (w 0x219a37dc29d0dab 0x306c0d3474f9b5e 0x1afe06286be8eb3 0x344a3d9c03b027d) (w 0x364c62a47f183b6 0x21666f88c549063 0x3002455c15d0325 0x29dc32841838306)) (q (w 0xfd2457c64d0c52 0x70c5ac48b1810a 0x40456a8a788387 0x3b545d7847c9173) (w 0x72245dc79d1336 0xa7440d41c986f6 0x25ee71880a892df 0x228a4cbc29d11ed))))) (q (q (q (q (w 0x270c45849c5853a 0x5845b649c3954e 0x28360db8ee109c2 0xc3618686211b39) (w 0x1e72508c0f508fd 0x33644a94a3d9336 0x46c2494225844a 0x1cc24a9c3950882)) (q (w 0x7740574a5982e6 0x29660b88a5894ef 0x2a061b586291b9d 0x333a550c49b0351) (w 0x5da554c36b0862 0x31b256cc3eb1792 0x152c1394b27811e 0x188c21b860284e7))) (q (q (w 0x2ca67728ee08a97 0x43a5a9c5c716c1 0x18742ff410f8226 0x2da60eb8c5896b3) (w 0x2aca540c36f1501 0x27245f34b6d9392 0x2e0e0048cdc9393 0x29c21b7c36f1551)) (q (w 0x67c5104aa99aae 0x21461b588509443 0x3c235ac5410d69 0xdac02040f18382) (w 0x2e460ed8db48083 0xf0a37bc35f0ded 0xd7c21343c388e6 0x15e31c8056884f)))) (q (q (q (w 0x34e21b6c36d1e09 0x161c29c4b99896a 0xcfc19d8d2e975f 0x19945cb84dc97b7) (w 0xa4c35a46658cce 0x2e5e5ed866e8ccf 0x7a5eecae91049 0x29044df4be787fe)) (q (w 0xf1c4394a41931a 0x1eae3d5860297d3 0x2c6a5f5c61f1dfd 0x3bc42d4b1b8b9a) (w 0x1f0c46447d38fa6 0x9e613c81968f87 0x2fee22082c70c09 0x1f9a17ec2fd1191))) (q (q (w 0x26dc6dd8b0704f6 0x6dc0cc8ee09803 0x205c69a881e9897 0x36ec13d8b0698b3) (w 0x31ae0858af4960f 0x244a637c91b1e15 0x227c45188a71d2a 0x31ee27588a89227)) (q (w 0x336640d80851145 0x220a66ec10b01a1 0x32d266fc7eb066a 0x31ec44c4cb58c4a) (w 0x33c641586b498f7 0x344e22182c70c05 0x138a6a1c37b0349 0xf42288c4df0a22)))))) (q (q (q (q (q (w 0x9cc2da43d187c2 0xd3c2704d5b8b5e 0x218407a87d89aef 0x6926bdcd4308fa) (w 0x188419449a7934e 0x7060e0899e8653 0x245c06281ef0c09 0x2b941ec848d09ba)) (q (w 0x4ea4cfcec3087a 0x25da6bec03303b2 0x229a066c0cd0196 0x343e204889f1a1e) (w 0x6026c3cd8f0351 0x1a5c34380d504ca 0x21c206ac3690e02 0x60624a849b1a72))) (q (q (w 0x22aa132c2050b3d 0x29ac5e8436981ae 0x24f649e84808d2f 0xb960a082e50275) (w 0x2a6a6c4c5c70eb5 0x127c3bf4a9b8c3a 0x1efc2b587b68eff 0x363e54d87f49b17)) (q (w 0x364640d81bb0ff5 0x1f126cac70f0f3d 0x1e126cec81f093e 0x302449f840100be) (w 0x30260ea87be8f0b 0x281267fc00519fd 0xf9c2ce4a058bca 0xb8c3fa43e787c2)))) (q (q (q (w 0x36ec4d68a9b1afe 0x1fd629b84a485c7 0x35fe21984af0919 0x37526cfc38f0041) (w 0x268400f4dab8a06 0x29a45c982209b63 0x18943378db1087a 0x36242b289e31a5e)) (q (w 0x31241c7858116d6 0x193a4d5c9ab06e2 0x14bc43c43498692 0x34144314d8990f6) (w 0x301465c83709a0b 0x36c63ab857c980b 0x385a6dac71107e9 0x1b343ce859b0e92))) (q (q (w 0x373e1bd8d9507ea 0x29826eac6c70499 0x10f45ab4ddb8bc2 0xb8e58382e29bbf) (w 0x388a583c56b1d11 0x10a6f4c61d04ee 0x34ac1b840438486 0x4340da4caf995e)) (q (w 0xba40cc410d811a 0xba6004806b01c6 0x4ea6f6c29b1219 0xcd43fb4df188ba) (w 0x349c4564df391d2 0x151429f88bd11ae 0x1eec03a881a915b 0x28260128a089a4f))))) (q (q (q (q (w 0x4fc0ed846f0c9d 0x20f43d7413f8282 0x21f420a87ae88df 0xdc41dd8589027e) (w 0x193c17082cf0c3e 0x279c0028bcf0ca2 0xd2c18981130612 0x86410f8224827f)) (q (w 0xa7443e413f827e 0x8961a5821f9bee 0x202426580790025 0x21b44138eb31ac2) (w 0x36a437988750f9a 0x2344346869f027e 0xd3c09f8ed10696 0xb3c5e48b9a859f))) (q (q (w 0x3b42112c2251aae 0x258a112c225027e 0xb3e1a78815072e 0x12ea170c30b1cb9) (w 0x2fb401880e1071a 0x3934003821912fa 0xd3c770881505c2 0x35dc0478033059e)) (q (w 0x44e0898225036e 0x29ca10cc4631be1 0x44c76842cf823e 0xc262e185b28227) (w 0xc2e1b980711171 0x165225dccad15c9 0x196a121c3bb0486 0x1c0430987b508aa)))) (q (q (q (w 0x1e44374835315e2 0x1dac2eb85751e0e 0x2240da43bb9e0e 0x121c4a3445582ae) (w 0x34bc6624595939e 0x366c2b045b39a62 0x279e4df801a92c7 0x1e144d08d2b14d5)) (q (w 0x193a656c01f072a 0x10cc30f848d0f56 0x162c62647ab86e2 0xa9c0368ef6989b) (w 0x10cc5764d2b80e2 0x2b126bbc36b095a 0x24c0f784410232 0x11526cdc9bf012a))) (q (q (w 0xe4244445583ae 0xdc45f584888073 0x31c2494beb9792 0x15762ff86030aba) (w 0x211c6f8caf11bc5 0x74c6fc4dfb91ae 0x11641d68cf09c07 0x1ed449b82d904c6)) (q (w 0x6a41f28de31bee 0x74c448884703d6 0x33c20f5ce030956 0x98c22c83ad080a) (w 0x37dc3da893705b2 0x22444238de31aba 0x33c63ef84ab03a6 0x2a9a0f5c1eb0fbd))))))))) (q (q (q (q (q (q (q (q (w 0xdcc75c4e1381de 0x23941088a7b117e 0x20742b4857f01de 0x31345fa8867014a) (w 0x1f7a53dc7df0696 0x30ec4724e159c06 0x2a4c59884890ad2 0x29740778ad91792)) (q (w 0x219c5fa843f103a 0x33241a5873114b2 0x307240ec8d915ba 0x296646b8847193a) (w 0x38c1ee806b0335 0x5942808ab71a7e 0x2a04168832f0ffa 0x378c6fb832d194a))) (q (q (w 0x29ec37f8a5911f6 0x128c25486e9080a 0x229476a8f07092a 0x235c4488847103a) (w 0x23cc47c87df03a6 0x274a071c1eb1c2a 0x1f7c07188b7093a 0x66e29180e390fe)) (q (w 0x235c4488dfb1b0d 0x143c43349d383a6 0x229440e834b116e 0x1ff4691841913a6) (w 0x1c8447c84e51462 0xa5c0e988d10e72 0x38645d385de8a1f 0x143c47d8bd7103b)))) (q (q (q (w 0x139443f88f90522 0x1f7c071819b04e2 0xd2c43f40e383d6 0x380c479419b90ce) (w 0x2072071c7df01c6 0x285c19b88f905a2 0x24441488293052e 0x181c3ce82711bc6)) (q (w 0x139446b88471682 0x13ac47d84ed0ffa 0x21fc0e98df911e6 0x1a1c1088e6083d7) (w 0xa5c55e870111ca 0x1a2420282910526 0x378c47c84a30952 0x33c476a879d04e2))) (q (q (w 0x23cc46b8891108e 0x12a63ef81d31bf2 0x2bc43cd83310c2d 0x94c2ef88fb0b6e) (w 0x12542518291052e 0x3b541388de311f2 0x23cc46b88471aba 0x7ac25481d31bf2)) (q (w 0x66c07187df118a 0x3b542738acc81c7 0x37da0f5c405170a 0x73c3de44a3852e) (w 0x1322071c0e30fbe 0x1cac0a686b30172 0x348c43f41cf91a2 0x403c851d0ffa))))) (q (q (q (q (w 0x231421787170e36 0x10645ff8891108e 0xa0c77a88ec8953 0x23ec0d38c550bbe) (w 0x114425484eb098e 0x11fc0d280f901fe 0x1e7c3ae87210d1a 0x10041b983ff077e)) (q (w 0x1ce40d484e50522 0xf7a254cbff11a2 0x31540ed80ab00d6 0x13ac27688fb0ffa) (w 0x131e07183ff098a 0x143e39889e106e1 0xe2426388c515ba 0x6a425488b7072e))) (q (q (w 0x234439c8bff11b2 0x1bec47980e30802 0x143a254c6d50522 0x38c46c83970712) (w 0x15a409f8bc0872f 0x2a4c4f988e50742 0x126c47c8177157a 0x28a44768397116e)) (q (w 0x10041b983eb15ba 0x301a09fc49501c6 0x31d41ef8339057a 0xcc01e806b0e62) (w 0x76c6f080ad0156 0x21fc0a2814b0ffa 0x4fc46284c703fa 0xefc36a82910952)))) (q (q (q (w 0x234439580e307fe 0x1bec479879d0e92 0xe5e1968de2827f 0x35c09d80a11156) (w 0x330443f87fd03b6 0x1cc4468868d01c6 0x132c073808b011e 0x12a65ff813f00e2)) (q (w 0x1fc40508bbb0329 0x131e0ed80d70276 0xcbc1a5874f193d 0x144c46b8891108e) (w 0x131c3fe814910fe 0x38c46c84a9118a 0x2434045808f0e62 0x51426580e71b52))) (q (q (w 0x2ffc09f8071034e 0x32aa254c8d10d1a 0x23644f288fb096e 0x144a25bcbff092a) (w 0x35c263c197065a 0x139425b87fd03b6 0x51425484950352 0x24340d387310522)) (q (w 0x4fc038808f0116 0x1bec4798bff01c6 0x234439c868d1b52 0x9140708c4e811f) (w 0x1b463a897d061e 0xcc01380af05c2 0x30ca09fc0e303b6 0x4fc056424583b6)))))) (q (q (q (q (q (w 0x76c06b81350e62 0x91403584c701c6 0x246c5e788b70b1a 0x147c073819f11b2) (w 0x5146d4890d0522 0x76c3468085034e 0x139404788a501c6 0x2ffc46887390352)) (q (w 0x4fe1cb8196826b 0xa4036804118e9 0xcc05680af06e2 0x2ba122c1db11b2) (w 0x914398806b0482 0x90606b80e101be 0x6a42728135027e 0x1ce437d88f311b2))) (q (q (w 0x5146d4890d0522 0x23c4528085034e 0x76c468868d17fe 0x2364120413581c6) (w 0x1134380424183b6 0xcb42028af11af2 0x2d6c6f1840711f6 0x9043f8813f1776)) (q (w 0x23640ed8135092a 0x39c37d88f301c6 0x243414b82910a3e 0x235c4238da91122) (w 0x229404281a7028a 0x23443468bff011e 0x34c1978068826b 0x1c0427b8ca50d26)))) (q (q (q (w 0x101469d86830cee 0xa4c45883a5003a 0x352034c149016a 0x327419a865f08ae) (w 0xa3c2cd855a81a7 0x354108819a81ab 0x31546d388ed11ca 0xfb406988fb148a)) (q (w 0x139476a8407080a 0x231403483bf09be 0x2d409a87fd0296 0x69c1488297028a) (w 0x2294042851f121a 0x26244d486e9011e 0x1a9c34687110e92 0x1e7c41b8f071b52))) (q (q (w 0x224442388d10f3a 0x2ffc09388d911ae 0x1bec479809f01c6 0x1a441e87bc80d3) (w 0xefc526406997fe 0x1a60348bf8811f 0x6aa069c49f1421 0x28ea06ac42501f2)) (q (w 0xb6449840e389ca 0x18fc13183ab0942 0x1e744888355126e 0xa2209acf070dd2) (w 0x10842fa413f893e 0x1d8c33b86f90566 0x17442df87670ec2 0x13400c8267045e))))) (q (q (q (q (w 0x2ec414789290752 0x1e7c4998da90d1e 0x4cc1f188370eee 0x18240c2419b8a5e) (w 0x6ae1ca8784830b 0x1a2120c77d0c35 0x11dc156424599da 0x13a441942678a4a)) (q (w 0x39c50f42ad89ce 0xba61748b688567 0xc3e749834d1da5 0x257a1f6cbc90f55) (w 0x334c034442186e6 0x127e4c8806888af 0x2192254ccaf133d 0x3a4225bc7dd01ea))) (q (q (w 0x314a263cd5f082a 0x27cc3d144e786e6 0x143e302806889d3 0x14762c983b31415) (w 0x106429685ed0a1d 0x139e273855a8b1b 0x38022c9c97700d1 0x33fc03445bf8b0a)) (q (w 0x2f1476e85b28ba3 0x181604287588bdb 0x352007c1d5001d 0x189c55840d5829a) (w 0x26e4034461796ee 0xb0e161881e8c37 0x1a221ec43d00d1 0xb0403442bf857e)))) (q (q (q (w 0x188631080688583 0x1a2312c62500d1 0x17fc03446018c02 0x180e30180688bff) (w 0x18d229bc53700d1 0x259c03446278bca 0x14d62f285348c6b 0x1a22fcc5f900d1)) (q (w 0x17dc03445fd8bfa 0xb362f282cc8bef 0x1a2225c5e50895 0x188c034461d8c3a) (w 0x10ce21980688c47 0x1a221bc43700d1 0x1794224443b8876 0x110e22180688893))) (q (q (w 0x1a2220c44100d1 0x179416545fb8bf6 0x187e30f80688597 0x1a2163c2c700d1) (w 0x299c03442c5858a 0x14ee2f2853a8cbf 0x1a2349c5e5150d 0x2be403446a7952a)) (q (w 0x1bee58480688dab 0x1a238dcb7700d1 0x2dec03447319646 0x1d8e5b780688e9f) (w 0x1a23d1c91900d1 0x2124034447188e2 0x1ef642680688f57 0x2f423efcc4100d1))))))) (q (q (q (q (q (q (w 0xc0c03447fd8bca 0x207647f80688607 0x2eaa423c5e51771 0x2ff403448498bca) (w 0x219e5f18068909b 0x1a243fcc4300d1 0x179452d489198ee 0x22ae4e68068914b)) (q (w 0x1a245bc99500d1 0x32f4034409b8136 0x6b60d68068918b 0xbaa46bccbb00d1) (w 0x26dc03442eb8bca 0x23965bc806891b3 0x1a2476cafd00d1 0x34dc03448f39a72))) (q (q (w 0x23ee59c806891f3 0x18c247fcb8100d1 0x356403446318bca 0x24c65fb80689233) (w 0x1a24a3c94700d1 0x35a403449679ad6 0x25f65d2806892ef 0x1a24c8cdbb00d1)) (q (w 0x2bec0344995935a 0x26b66d28068933f 0x1a24dbcdc900d1 0x365c03449b9992a) (w 0x18ce2f28632939b 0x1a24e9cab100d1 0x2fcc034458f8b1e 0x27664ec806893cb)))) (q (q (q (w 0x1a2137c5e504dd 0x17944cc4a119df2 0x285e2f28b369333 0x1a2252c4a500d1) (w 0x318c034401f803e 0x296e761806894b3 0x1a2533ce6700d1 0x2a240344a7b9bae)) (q (w 0x2a266238068950f 0x3b254ace1f00d1 0x1a4403440ed8bca 0x2ac62f28b648d23) (w 0x111255bce3500d1 0x201403444458bca 0x2b365ac8068900b 0x34ca4e0c9c100d1))) (q (q (w 0x9dc0344af98bca 0x2bee677806884ef 0x1a249cc93900d1 0x1794630430d861a) (w 0x2c265cc806895fb 0x1a22a5c54b00d1 0x254c0344b2397ce 0x2cc661f806892a7)) (q (w 0x1a2288c5e50a21 0x363c03440cd819a 0x2ce665a8068966f 0x1a2194c32900d1) (w 0x2a6c0344b599802 0x6060c080689537 0x1a25b2cbfb00d1 0x32b40344b6f9a26))))) (q (q (q (q (w 0x26ae4d5806896ef 0x1a25bccdab00d1 0x179434b4b7b9bd2 0x1fd63fa80688d2f) (w 0x1a22aec55d00d1 0x366c0344b81995e 0x2e965f580689733 0x1a2456c5e51159)) (q (w 0xb8c03445958b2a 0x2a46548806885c7 0x19225d3cd7f00d1 0xd2403445e58bca) (w 0x12ee25d80688693 0x1a2324cd7700d1 0x30c40344bab9bbe 0xfb61f680689773))) (q (q (w 0x1a2254c4a900d1 0x17b40344bc198fa 0x2f4673780688bdb 0x18fa034c61700d1) (w 0x80c3ca461793de 0x1e7c2978c7e8407 0x2f5e24d88c68f2b 0xaee43782bb10e5)) (q (w 0xc361868539133d 0x267e43d829510f1 0x214a5f1c56b1761 0x2f9e43d88791d12) (w 0x3b52150c4130541 0x6f440c4beb99f6 0x139476a47f98ff2 0x201a5fac49517e7)))) (q (q (q (w 0x1fa45fa81bd069a 0xc7e18f87e897ef 0x2f225fccc05190d 0x13b476a4bfb90be) (w 0x2ffe24a8a3a97fb 0x73418f886b10d2 0x214c3f48bf717f6 0x1fa424a895a863f)) (q (w 0x2a3e547884897ef 0x211e559845d108d 0x2fee43484e517fd 0x2f2c6688d0514a5) (w 0x217c4248371077e 0x3412529c53510c6 0xefc2ce8291157a 0xcb452385b706ae))) (q (q (w 0xdac540845d151a 0x1e7c374875d14a6 0x217c60288631e0e 0xc7c4234a53863e) (w 0x21945fd8c4914a6 0x13943f484ed10b6 0x37fc338484790be 0x16742db85d314a7)) (q (w 0x2f2c4248d05077e 0x173c42f8b4b06d6 0x1e7c3ae853510c6 0x174c54c88688ba7) (w 0x211c2048857180a 0x139418f849510be 0x7343f484ed10b6 0x73476a431f8fd2)))))) (q (q (q (q (q (w 0xc7e24a831f0fd2 0xc7e18f8bf710d5 0x25aa2e9c78d10d1 0x12542e94847947a) (w 0x69c0268d1c8ba7 0xe941568677029e 0x211c07c80ff1daa 0x2126468872b0d1a)) (q (w 0x1d622a4c9af0a91 0x1a8c6fb4759828a 0x177c2808291054e 0x2a062e38b610b8e) (w 0x18fa3ffc1cd0ffd 0x2a363ce89111626 0x2a32589c07112b1 0x30242e3866d0c0e))) (q (q (w 0x2a362e38cbf1c5e 0x1faa5b0ce2f0d45 0x16242f14bf7839a 0x178c5ad8be48bc7) (w 0x1eba100c5c70402 0x804270834d03aa 0x31522f1ca8d16c2 0x3af45f54a8d93fa)) (q (w 0x171c3154b619102 0xa5c70345e38bc6 0x6ec0a586048c57 0x125407388468377) (w 0x31ac3398af5167a 0xfc0db8de51782 0xb043014af58686 0x198c38684190846)))) (q (q (q (w 0x3a642728af50b82 0xfc6378b3d0a02 0x6dc270881516b6 0x28c2f042c19d26) (w 0x3140c983ff0a3a 0x211463c82e513d6 0x171c33483df001a 0x35c28080090b82)) (q (w 0x14765ad8db3007e 0xa9c4968de50019 0x1d6c2ef85db19a2 0x2d6c0db8db30a3a) (w 0x3a4c06b84e1102a 0xa9c76442c18582 0x14746d9800c8a3b 0x3a4c5ad803f0582))) (q (q (w 0x3b840db84e1102a 0xe3c1088ee68583 0xb4371812505f2 0x39c2ec83bd1b52) (w 0x186432043bd9bca 0x108c20d86ff0efa 0x3b8c7418783080a 0x34441688c791e0e)) (q (w 0x204440588130caa 0x2e8424a84e10746 0x27a474984b3167a 0x14746a5850109ca) (w 0x140c1b88e93007e 0x71c0db8ee109c2 0x24d418d809c8837 0x2bc056818f00d6))))) (q (q (q (q (w 0x19cc1de8548831f 0x63c6888e0b05ca 0x1384749803f0836 0x71c1b882c1036e) (w 0x63e40a8ee10a06 0x273a160c49b1349 0x36a218dc003175a 0xee424443bd8dc6)) (q (w 0x1fda20dc0a71576 0x26740c84503839a 0x14b430388f88bb3 0xdcc4308af31242) (w 0x2fe442f881d14f6 0x13f421e8b9f10ca 0x1ccc3a3885f148a 0x13940d487371222))) (q (q (w 0x25da27ec8690a92 0x22ac24f84a5018e 0x2f240978868818f 0x23e43038549092a) (w 0x1374272853910be 0x25ec3d644a5887a 0x217c204840b10ca 0xed442b805f00b2)) (q (w 0x23cc40e8891104a 0x1a9c32f8371094a 0x31c24f82c7116e 0x23e2252c85f0a72) (w 0x217c063849f1272 0x20946a084a48c33 0x10f45e488f314f6 0x217c063849f058e)))) (q (q (q (w 0x252c07381308cc7 0x12540d4873d1a8a 0x5bc46b880711e6 0x31c21e854902e6) (w 0x12920b7c4e510be 0xb424a856309fa 0x25dc4b388f314d2 0x1eac33186d510be)) (q (w 0xc6c252402d887a 0x10f401688251a82 0x217c063849f058e 0x5140b7402d8f56) (w 0x2192016c619005a 0x169c5e4840914e2 0xe441cd88570a72 0x10f442f849314e6))) (q (q (w 0x5be4798a5b005a 0x152408e86b3100d 0x13740a2816f01ce 0x119c1b8416f887a) (w 0x124c54886030762 0x5bc41280c50196 0x217c52d84dd00c6 0x2b0468f416f887a)) (q (w 0x15240d4873d0de6 0x32640b784e5092a 0x39c08c81388637 0x13541ea897703de) (w 0x6a439e894b005a 0x139424a854910be 0x2eac038831b02de 0x7bc0b488068273)))))))) (q (q (q (q (q (q (q (w 0x197c0a28945034e 0xb5c0388bab0272 0x6a439e894b005a 0x139424a854910be) (w 0x297209cc31b02de 0x10f458e8539194e 0x4e454888f3005a 0x20946a0885282df)) (q (w 0x4e454888f3018a 0x270c40342d7887a 0xefc1ec81ef0232 0xb42a482d70cbe) (w 0x39c40e837311e6 0x5bc42b81391522 0x2c541df89c2805b 0xd345c18807104a))) (q (q (w 0x10f42a4802d10a6 0x39c40e837311e6 0x5bc42b81391522 0x4e62968cc6805b) (w 0xdc422e8d2310a5 0x3b54272885f063e 0x16720b7c4950a92 0x21846828795079e)) (q (w 0x219438485b910c6 0xe8c5e58c451066 0x195442a885d06d6 0x5bc29a886310ae) (w 0x1d2c1f28857180a 0x3b54278885f106e 0x152424a8ac710b6 0xb5e4fe8abc82df)))) (q (q (q (w 0xa441ab84a31cb1 0x2154411885d157a 0xc6e78386e90a92 0xbbc20c8b8b0fa1) (w 0x219418d88611af6 0x216c0b78409080e 0x3b54272831f158e 0x1e744cd84950a92)) (q (w 0x217c5e78bc90036 0x263c20e84fa82df 0x215442e88611af6 0x219462485351bd6) (w 0x12541f58409080e 0x2f3c1f2831f02f6 0x21ac42f8bc90036 0x15fc29a89628637))) (q (q (w 0x217c62483b1957a 0x38221e7c16f10d6 0x108440344a58a6a 0x301442d80f10a2a) (w 0x10543d684a509ab 0x6c27283cf10ca 0x217c5e787cb1792 0x5bc18d885710d6)) (q (w 0x125476a879d1336 0x135400d43cf8a92 0x217c5e787cb1792 0x266c0b7831b10ae) (w 0x152424a8ed50f3a 0x217c2628c02894b 0x107422c892689ab 0x1bfc2118240883b))))) (q (q (q (q (w 0x1294682841d09f6 0x217420984150f5a 0xf9418f817b10aa 0x1de424a85491daa) (w 0x2f2400d86390f3a 0x9061e7816f10be 0x107427d83ad091d 0x219462484d51a0a)) (q (w 0x215c1e788610482 0x6c0b7886b0636 0x217c42a885d1792 0x3b541f2831f02f6) (w 0x1d244cd84950a92 0x108c487416f8f3a 0x21a437286408483 0xf3e42483c28637))) (q (q (w 0x1ed411782631361 0x1f2c1ac8b63126e 0x201c1e7801b1236 0x266c3748869135e) (w 0x1e74783816f158e 0x208c42e849510b6 0x5ec42f854910aa 0xeb427d43cf863e)) (q (w 0x21742e98a13126e 0x244418f817b10aa 0x125476a83e50f3a 0xf3c26288690a92) (w 0xb74165416f82de 0xc7e18a8b468597 0xd4e6d486f306a5 0xf3e5b38deb1409)))) (q (q (q (w 0x1e5220ecc2714c5 0x15cc31f44598b72 0x21dc1a68814891f 0x12966ab88d51bf2) (w 0x1356270808b1dd1 0x13ee3d481d51079 0x266c24083731d41 0x13ec40784190f3a)) (q (w 0x48a087c10f01ce 0x43e064810f1412 0x13ea091ca3d08f9 0x2e6c38184871d42) (w 0x43e064810f090a 0x13ee252894306e1 0x13f60738c2f0995 0x43e08781c7021e))) (q (q (w 0x18e02c80630329 0x21c228ac89d11a1 0xdcc28a45638696 0x39c2b184190ba7) (w 0x492087c10f090e 0x158e08780c91412 0x132230ccec111f9 0x277441046638e56)) (q (w 0x121c20046699a52 0x1b8c50f46738ac6 0x205c386cda90e13 0x1e14087880701ce) (w 0x43e2b18487090a 0x18e0db80631dc1 0x22c6068059030d 0x121c27e4059894a)))))) (q (q (q (q (q (w 0x1352087c563021e 0x43c0648673004a 0x43e6fc881a8193 0x6a0c3c34f0191) (w 0x39c1b984870902 0x100446887210832 0x32606481870366 0x162c4ba41878912)) (q (w 0xef61de82f88367 0x246a1b8c4a506e1 0x129452244fd894a 0x122e252848a8ac7) (w 0x32339c4a50e35 0x1294005400d894a 0x1e25280068017 0x2d3238dc4a50ff9))) (q (q (w 0x12945e44737894a 0x1d6e2528b4a8e8f 0x21323bec4a51891 0x12945dd4785894a) (w 0x20562528bce8ffb 0x2dca422c4a51469 0x12945ad484d894a 0x1f9e25287e690bf)) (q (w 0x291a0d6c4a50359 0x12946674877894a 0x22ae2528cc2913b 0x351246ac4a51a49) (w 0x12944bb490f894a 0x24862528b5c9237 0x305a496c4a51a9d 0x12941fb4939894a)))) (q (q (q (w 0x250e2528a7a87ef 0x2ada48ec4a51239 0x12946014963894a 0x9de252827692cf) (w 0x34c22d0c4a50b41 0x12944574975894a 0x25de2528ad8915f 0x2f1a4bdc4a5166d)) (q (w 0x12945ac498f894a 0x26be2528a6a933b 0x2dda173c4a505cd 0x12945bd49b1894a) (w 0x1a5e252869693d7 0x2e924fec4a51701 0x12942d94a1f894a 0x28d62528c048b67))) (q (q (w 0xfb2254c4a50951 0x129403443ed894a 0x17b625285ec80d3 0x31ba51ec4a51ca1) (w 0x12940634a45894a 0x129607a82f8818f 0x113c05e8b2d085d 0x2041bd82ef0a2a)) (q (w 0x10be26586b30092 0x154c2b48565102d 0x34c49b820706e6 0x36a437187c5094a) (w 0x1ff2069c8d10e42 0x367406945538eea 0x3332069c639101e 0x40452b44838906))))) (q (q (q (q (w 0xd344054775910e 0x234443687111162 0x291e442835d06b6 0x17aa52bc7470355) (w 0x165c41b874b1b46 0x12540d5877494b7 0x224c2ed8569126e 0x2344390880b14b6)) (q (w 0x20dc3a585eb0b6e 0x176e1a68597148e 0x21b229ec53d0c05 0x37f41ac45db8bb6) (w 0x1dd66ca88b08bd7 0x1ff445c81bd0fd9 0xfe449f838b110e 0xf4c51484df00e2))) (q (q (w 0x176c446835f06b6 0xdc423584a8837b 0x12a629b876311f2 0x1d8e1ae835b0ee9) (w 0x4041cc8a2719d1 0x308c0b888870dce 0x22140de814502e6 0x22341af835b0ec6)) (q (w 0x14520dec86d0bb6 0xd7c1ad86e78202 0x3a4c27580968eeb 0xd743be84fd112a) (w 0x221c0d5849506be 0x67c2ed888d0eea 0x221204bc1bd1112 0x21b204bc0970ec6)))) (q (q (q (w 0x25e04b880b069a 0x8440dec5e70ab5 0x25c445836106b6 0xd340e3880a812f) (w 0x25e04b888f1bf2 0x21b21adc21d0489 0x14dc5204097812e 0x21dc65c889086bb)) (q (w 0x21b21afc43d07a6 0x25e04b88550696 0x2b4c18888671a5d 0x176e4fe830286c3) (w 0x24e23b1c74705c5 0x53c0d347759842 0x3a469e47ed80f6 0x7c3b1480b812e))) (q (q (w 0x1f3c41c889690ab 0x18b631683709073 0x21b614982970d0d 0x2146218885109b9) (w 0x6fc70989031ae9 0x221621f8844837f 0x5d2443c43106e1 0x21da0bac4df1966)) (q (w 0x27da43bc3710862 0xf4c32f4889812a 0x36621a80d89117 0x2236282845f121d) (w 0x3aaa255c4ab1da9 0x11f2447c48d08ca 0x1b8c6b748918dee 0x163c5d789189127))))))) (q (q (q (q (w 0xa8604b82a08b1f 0xdcc1ca87890035 0x46e08d8ba28f13 0x128c14982d30d0d) (w 0x9c40f587a51bc6 0x23920e9c09703a6 0x27f45ba48958a6e 0x27f45ce489786e2)) (q (w 0x225c219848c9207 0x1024573489793fa 0x20c03e86769233 0x13c6d74a27812e) (w 0x206a523c0970c0a 0x21f45238a5b869a 0xb4c64f8a27051e 0xbe417a8df7016e))) (q (q (w 0x234c42188651abe 0x1e743448ae71232 0x291e6f1879f1312 0x69a531c34d10f9) (w 0x36bc6e8828f009e 0x327c6528a63021e 0x373417c80b705a6 0x37dc34489890d1a)) (q (w 0x1e743cf88d11bc6 0x219442188d31abe 0x13f44a04a69812e 0x39c077801b0fba) (w 0x1a3443284cb14f2 0xb4c33f494191a2 0x1e417c82f51b5e 0xa4c14b8941050a)))) (w 0x1e746f18df70d12 0x29a4432884311a6 0x941812e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413281),(9,3568508561317665567577733187623580626793447434),(13,14362787926),(15,995415378846400626),(16,8892371093802672767158),(22,986406528108871734),(28,75264635322574959376261330),(32,8892303531561723437201),(33,128102769434758),(35,57181517660198),(43,126456119214201),(44,64080706283422559432220811),(48,10201727009),(49,8117481710027910766625),(50,170436315242534),(52,76171477279255118063509618),(59,1040418382992457758),(71,1558357079889764378),(75,67),(76,510079659085119510680716787846),(77,9187577556224219463794),(82,9187523502580377649304),(89,86448526675461624815624211),(96,116560246309013),(99,8338914727845095194738),(100,14161666199),(102,1139547605325471858),(105,7895918115859816964126),(106,856757880895007686586643243027),(108,64987621918987124745617555),(113,1139477232420061216),(114,8388870173),(118,9298276019114752237646),(120,50033617788953),(134,5903674260600472608903),(135,131951998795806),(137,113811735502881),(141,8523382168583600005267),(145,48384350765078),(149,563016481593196636),(151,544999332760977440),(152,1288047087694594070),(153,58830449360938),(154,2454429083795973173124245768912928),(156,108208048433061136637419590),(159,544983388365463574),(168,163418362162067680691423887366),(169,222849155601896803509655912454),(172,842260551895662625),(179,66196141802109452939427862),(181,842260002139848737),(183,119309226369078),(186,66499000662538279307149450),(187,9335174030109896728654),(188,856725236946700783730016108570),(192,8080511648040630501465),(193,8154168030943002083464),(194,4612231017211802509372),(195,972895730905170071),(196,6826056503580221866120),(197,6973661979718022447240),(199,1139543211708235809),(200,1288047087694561294),(205,168799163856272483143475468785030770507810),(206,66498926925102680015872140),(210,1540279456911474758),(211,1288047087694594062),(212,193520221224992),(213,127008090284239),(214,1139531115671011442),(215,74962256293718162583183510),(216,1139531115805270173),(217,9187564034427402395801),(220,10551785325185745502233),(221,50033080918045),(222,56631426072614),(223,355817359602343961),(224,3800425643785433899033),(225,157232243326993),(228,103367400792108542871592982),(229,1080949682677350433),(231,409868250168680467),(232,69823804902845404135481366),(233,30226503153601753919987734),(244,91819019944070),(245,123314123359377918959812633),(246,98416089710726),(247,124804368777350),(248,14905419600110310195234),(249,92918531571846),(250,9298240006262598221958),(251,99515601338502),(254,1558296054712582170),(256,9335174030107010637969),(257,1139531665427103925),(258,37783396502000237560561704),(261,255045873673483131460744527882),(267,10847144912192706764806),(268,7859263322892843270280),(269,50583642456090),(271,16107651104),(272,100066833784966),(273,126456253825191),(274,136903090692231),(277,7302553858654636807934968194465862),(278,465522895143708307142464802077541291606022),(280,1121528813870399670),(288,6937391256114866212516770131591240),(289,136355549880457),(290,1058472919313989746),(294,1342130966025822218),(297,1139547611097399374),(299,8707921659766498492554),(300,128654404575370),(304,7383693401798483610300883088785451),(306,60150102410084754279964678472482504744),(307,104575441104955036557066263),(308,63140865388219903370051416335550316610),(310,1139543212648317114),(311,76473708761182573218447475),(312,393241),(313,130304208887976),(314,247724370334834713),(315,1139547607271678066),(316,623988277582909994478114914452),(319,8892389092256384262289),(324,48384350666774),(330,517972787932479526),(332,9150548930945954291766),(335,136349643120727),(336,4169414566804074143778),(342,14315123812294747291714),(345,170434436587575),(347,1378131176279400466),(348,1378164161628233746),(349,8043708259922432843818),(351,102816485367922),(352,66528037625943),(353,1116979579207753758),(354,100617327632498),(355,102816350888050),(356,837769598330101906),(357,851282596369686643),(358,819754100241612915),(359,968389382498607239),(363,136905372786720),(367,136353804386393),(368,55315034689386229911437448),(369,1139547609688113266),(370,7969808679346279465096),(371,1044953875034456200),(372,4462655047742924050855373231497355),(373,134705007009907),(375,463919145969901590),(382,9298212975317508284491),(383,963883580156223566),(385,9187564045425673175154),(386,6715299469140554866704),(387,75264635318065312367788238),(388,1085496716369961130),(389,60149335686491133622616095),(390,9187564044872695849074),(391,1245217),(392,1121528812863414441),(397,113648177448559561736388662),(399,9187316319954417287321),(404,1121525514999603314),(411,307039355139001662269479469084),(418,21475762236),(419,8634058098081557733406),(420,75264635300050911911919730),(425,491568),(429,8671010155020405497970),(430,8671010164368804855922),(431,9335110967620418527346),(432,616566986015743308827255562354),(433,156547503123609431374476603121202731696160),(436,56826413324833400894414988),(438,118210990121095),(439,1139531116678127770),(440,1736904),(442,16617114724944771795730637837180223498),(443,9335133469124001595504),(446,103375480398456633684475911),(449,12027664488512367419398),(450,12027736546106405347334),(451,12027736550504451858438),(457,12483543073),(459,1548320),(472,9187564044875917082739),(475,66496823744058005826723980),(477,20771641885508445931559944649900884002),(478,3691298838),(481,846816880043695580120248672326),(487,623997044324473768516387455091),(488,32040223946947669726396426),(491,1058472916629209118),(499,199018786078797),(502,1121514518138536050),(506,1504245711217672206),(507,118211728761031),(510,113813011087375),(518,136905372336297),(525,532377692914555063382530179212),(526,563012083009683516),(527,270246216292581401),(528,113810124972103),(531,2332724718724998253256490438705158),(533,12470404365078758055954),(534,12470512451469814947858),(535,18943588250979731433760804757630607382),(537,118211795902578),(539,120410819158130),(541,117112149532786),(542,120410953375858),(544,118211661160562),(545,120410684416114),(546,569518312498392242719450267763),(547,121510397894811),(548,963886882650996851),(549,981901281160478835),(554,716158662482206859),(555,9335174026812032729202),(556,4612203994514123972650),(557,9335174030106943537182),(560,37783396492987540009615392),(564,1035952723563503758),(566,121508719665298),(567,12483428384),(568,9335020892325443477618),(573,1558296054712647754),(574,1540279456911474710),(575,1540279456911376406),(576,1540278906820018198),(577,1035947225468428422),(581,968389381894381715),(583,1693419988130258985),(591,1017933926738837618),(593,335904),(594,1396163716931960857),(596,8892389116448727556210),(597,66526627758105),(603,8855256894083166822423),(605,76171477238713925323776114),(607,136354006220952),(608,819754099772031030),(611,1080990366621106215),(612,1558295504352788506),(613,17594266599438),(614,1771058585456223633422),(615,216190376380383246),(618,7637663695530825400353),(624,10604380193),(627,108206498447123605403295782),(628,76171477306278366437564558),(634,14942425704639981224002),(635,15052993575241854238749),(637,118211728760971),(638,14564384921),(639,66196547657538609962229900),(641,126454307012641),(644,100954161428869262558674958),(646,34760307072599182939512861),(647,124258908258418),(648,8080637785666051260531),(649,491551),(650,47834259308566),(651,57491443542417847953778846112267059206),(652,12765709898993713274909),(653,4243233078744013463607),(654,8892109854235006476424),(655,43432857034774),(656,136350046027809),(661,68722698223645),(664,194620672491619),(665,194621209395299),(666,15705333875),(667,129208120270962),(668,15705358563),(669,15436898419),(670,9150580471538992431218),(675,4612194984015327363104),(676,12214255649),(677,1139531116543623282),(678,9335110968719057592490),(681,8671010167668145250461),(686,73753072219680453824766066),(689,139103053766856),(700,13282160193960348811304),(701,297137347494716228791800496162),(702,13282196226605859799080),(710,97863179329587),(711,626472924144713527747822157938),(712,8855486620552029077654),(713,1139547609016713330),(714,4685796232327918672635962653196402),(716,1032479775976032704315389599826),(720,1139547611097555022),(725,8892389103251701981326),(729,9187564043223227007144),(734,14905473674646081077292),(735,1121523315372531878),(740,9335151511563211866284),(741,16175136800),(742,138554573168812),(744,8486470661086043594866),(745,109407246106646),(748,26599578134303431016497166),(749,1121528814138876018),(753,16980517037),(754,950359589014364275),(755,359),(757,1441290985154633760),(758,9187564043225642893426),(761,63779392602162),(763,134705409843314),(764,134705409581170),(765,134704335839346),(766,124808731189362),(767,134155586912370),(768,134155586650226),(769,134154512908402),(770,43432857034778),(773,86871821565985),(779,1693485962854604916),(780,1135043459901522009),(781,1062978720179241074),(782,139104933027954),(783,136905641074802),(784,136905640812658),(785,139104664330354),(786,139104664068210),(787,1135041810500321395),(789,487304290122605574901487157185215698616354),(790,136905640968373),(792,9335169523759611019379),(793,9150688560678224183411),(794,842271545871089778),(795,1135043461982617780),(803,1288047087694594065),(804,9187514494833447780466),(809,9187577545777181294761),(815,986406529451376754),(817,1932094273424539674),(818,9335156003616356540603),(819,33853797224871843798065186),(820,76170370127770295754121246),(825,76171477279255118197964914),(826,76473708761182573486997692),(827,14351864145614343323654),(828,120410415939723),(829,14499438098204019736582),(830,14647012050793696149510),(831,14315123789751604543522),(832,282280554021248159845097685010),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,3449143),(837,13355929156955920539687),(838,3514655),(839,3547439),(840,76473745650164368942637170),(841,9298280537014675341427),(843,76171514199764863985188979),(846,3449113),(847,3514649),(848,3547417),(849,10470162465),(850,3416349),(851,1017933926604423282),(852,3383583),(853,282280554021248159845097685015),(856,16174096416),(857,17594266632214),(858,277330306866150144393750085666),(859,277331515939561726010775109666),(860,1135020366264647741),(861,14499591248083033849922),(862,3187043),(863,120960977133715),(864,3186983),(865,3186987),(868,3383599),(869,927841589400092687),(870,56628540162062),(871,131951999180833),(872,1117010367546597430),(873,3186995),(874,9298276030116244635762),(876,3383607),(878,708174244735740890134583304224),(881,3547447),(882,9150404784419448447030),(883,391858252256043039),(889,3547457),(890,534855082268526168386226962446),(891,2028471242300489109506482273075206),(892,14647165200672710262850),(893,1121511768218574962),(894,3318099),(895,14942313105852063088706),(896,15052993570294320398402),(897,711649014735487006),(899,1058470170803519626),(900,238051180077078),(901,1139544862318485692),(902,6912663574),(903,3481935),(904,3514703),(906,3187027),(908,1035908187906162790),(909,76171514199764863985320051),(910,3383639),(911,34760011924706101771370518),(912,3514711),(914,3383643),(915,264946977058585738679398121486),(916,532359555005559852862892752910),(917,3514715),(918,3948013102772724670478),(919,2029367045683685801998),(920,9187564043225643262066),(922,282280554353289553171869614098),(923,1139547610761879752),(924,3514721),(925,1080944184179867760),(927,702641815480746017),(928,1116972981198831736),(931,16711885015),(932,3449191),(933,3416427),(935,1139534964968824946),(940,85214298890254),(941,9335174029561348980936),(942,3481963),(945,1139547609688105074),(947,307042983687456028022492430370),(948,1035930181090803726),(951,3481969),(952,170431214968882),(954,8523382164185217736858),(955,3416435),(956,3449203),(957,35063091961364546388115530),(958,139104396075225),(959,15201202550773159034905),(960,10551929453568162258970),(962,120410684850290),(963,9335174029561348718773),(964,69823103931107737904537631),(966,68727597850712),(967,27506272499040244306853919),(969,563016481593065532),(970,517973337956999210),(971,7583793184),(972,247724370334842902),(973,68727262249052),(974,420),(975,424),(976,4243215057748501389391),(977,1058473471284658290),(978,3691397142),(979,16107651151),(981,124259646742642),(985,65289410679054060817121415),(986,8121122904),(990,124259109585010),(992,1135026962529230864),(993,7018337715373481954044637315301468),(996,8080385559347973898273),(1000,963870386419859479),(1001,8043600154838469697559),(1003,810742502202212376),(1007,1121520566459342962),(1011,98968060395688),(1014,10551947481160811274251),(1016,65289410557456870878118033),(1017,138553096110173),(1018,1058472916428152946),(1020,1053929184693141537),(1022,121510733349021),(1023,136349911810081),(1024,708176662587380121594640662619),(1026,76473745587107379573063794),(1029,15089589791725851959306),(1034,16711884953),(1038,986407080079966322),(1042,819735405792378934),(1044,102264380407942),(1045,2454431560583041301546289728946210),(1047,927821796849270897),(1048,9335137998012329394321),(1049,14315123807345938333762),(1051,416),(1052,86446092236734625036361754),(1054,262161),(1056,34456821063449881121734662),(1058,986406529988247702),(1059,517963990832963606),(1060,19109680905700217568058613775313666079),(1062,118210788843673),(1064,8486488680436583743642),(1066,9335174017465445892210),(1068,139104396075177),(1071,139103053611165),(1075,1121515066753458290),(1078,1842027226665984034),(1083,1139531116678037704),(1087,986399381619105906),(1090,986406526230118547),(1091,120410953375944),(1092,118211392823431),(1093,8670956121173276180594),(1094,1135028616763728022),(1095,9150580474289180573846),(1096,3813563557349565451057300626683036591835922438),(1097,1950106471098531871),(1098,76171477279255116050219122),(1099,1058472920454709362),(1102,1139531116342476954),(1106,9187460451637516640371),(1109,127007821783239),(1110,1666451723256750181),(1111,1139547610493280440),(1112,1504245711217672223),(1115,1017933926738862194),(1116,26297162157928485549760526),(1117,8080367507011749019670),(1119,2914833282518483197974),(1122,1121520564580032626),(1126,1035926881885814886),(1128,428),(1130,1121516168547033234),(1131,559615093345517799776568885302),(1132,1139547610090455154),(1134,1116991675178483832),(1138,9298276030114096889970),(1142,71032952232058840738758770),(1145,986407080079450226),(1148,1099002568590942322),(1149,1139547610761625714),(1151,1139534962686836850),(1152,136355549659256),(1153,8671010164364979265650),(1154,199018785882147),(1155,1058470171944542394),(1156,1117019161626460249),(1157,846853145309220565352855535686),(1158,29058531360),(1159,121510464995478),(1160,3449209),(1161,74962256289203563610619936),(1162,1085497260689489952),(1163,98416425255046),(1164,131955220684832),(1165,986406526230118514),(1166,42041298039091981039655947453574930446),(1167,68725382709277),(1168,9335137998565105172637),(1169,2892063),(1170,4464580488581160943638),(1171,63779392733266),(1172,3221569574),(1173,4464580496829713006630),(1174,98967590625448),(1175,131951999713310),(1176,1121511768487010418),(1177,3481959),(1178,932325396946477086),(1179,8121024600),(1180,986399382491603098),(1181,1058466873409683663),(1182,12618505302596712546326),(1183,127008023109834),(1184,8855369500566525050911),(1185,8523382169133892927602),(1186,13892804747),(1187,8338874179505261527154),(1188,120960977592459),(1189,3547423),(1190,113812742217863),(1191,1360143716006101034),(1192,12617969311018801094687),(1193,8523364149785433104498),(1194,21475762208),(1195,1080983767806247005),(1196,56628540211214),(1197,8389328925),(1198,13892698183),(1199,113812742332561),(1200,13892116495),(1201,8043744285425212391538),(1202,8486470663288824971398),(1203,9187532517478630105295),(1204,8043712770668483002454),(1205,12618090910408166268950),(1206,1288059732078305294),(1207,131951998935070),(1208,139104596893867),(1209,139104396075240),(1210,98967590600871),(1211,1139547611097391311),(1212,8892393622246237094026),(1213,9335174016363585175666),(1214,1139534963089514610),(1215,8855364980472881545294),(1216,6107537434),(1217,86322065752154),(1218,409845160357371918),(1219,837756952402681990),(1220,3481903),(1221,62124957368334),(1222,8523413693780991590534),(1223,136905372631216),(1224,1139547609687883890),(1225,1445703312833036319),(1226,1139547609419415666),(1227,138554572242993),(1228,8043748803866770071667),(1229,3449175),(1230,76473745587108476802629746),(1231,8634112156672664846374),(1232,1053969321029198031),(1233,2080555025),(1234,66528037625944),(1235,1589819052812550214),(1236,3416445),(1237,626470506182407361891413753970),(1238,8338910223695174844530),(1239,14832836808),(1240,1040453024588947570),(1241,1058470171944542378),(1242,986407080079843475),(1243,9335174026812368273522),(1244,1058472919582457970),(1245,270242368471695374),(1246,3416411),(1247,127008023109774),(1248,1139547610493419634),(1249,2914918868503589281814),(1250,131955220398129),(1251,411077715929231053555777610326019267510278),(1252,120960977617035),(1253,8486484121853924925523),(1254,990912327095312498),(1255,1040455772025569414),(1256,8633787858466026315806),(1257,1099007517198532722),(1258,977399330801049742),(1259,74961333870937287085711431),(1260,1139528917520367730),(1261,127007485845639),(1262,563013732679901276),(1263,972895731307700371),(1264,118211795427475),(1265,16174620839),(1266,1017933924591100018),(1267,1040445325591035990),(1268,132505715417264),(1269,9335174019114646044786),(1270,127007485730951),(1271,16174678121),(1272,21475098641),(1273,9298244509316563935374),(1274,16174678125),(1275,118211392684167),(1276,136351858475181),(1277,101716705247376),(1278,129208120189042),(1279,1035947773277192231),(1280,767614104159990935534042480678),(1281,7969898772231695442056),(1282,9298280541962477576307),(1283,1135039612953428140),(1284,13892771975),(1285,128657491878086),(1286,8117409652433872838689),(1287,264949393987766173110248816646),(1288,74962293205176722878677106),(1289,1693419988063027285),(1290,837748151007035408),(1291,569518312461471699435135221875),(1292,9298275992726473170974),(1293,16175169585),(1294,1630414672786972770),(1295,9187518998432873775218),(1296,10552465453941830967318),(1297,1612345298024710199),(1298,129207784136843),(1299,1751943688038268943),(1300,129207314800782),(1301,129207784038539),(1302,9335151499467107565724),(1303,16107815056),(1304,68725382578205),(1305,1139543212648317098),(1306,129207314882767),(1307,8523413693780588937350),(1308,1085497266461556937),(1309,1139531660124684320),(1310,626446022704158281875865084041),(1311,65289853522512868277403784),(1312,1040455773166624950),(1313,1040455773166624934),(1314,7932820613957418115208),(1315,1080990368232030240),(1316,986406529451647123),(1317,118211393175753),(1318,1558314196654440474),(1319,990912328639144083),(1320,129206173646957),(1321,1139540462861156384),(1322,16175136817),(1323,136904701567183),(1324,8634067138824910782578),(1325,131953945608222),(1326,1058466323049865370),(1327,1139547609218121885),(1328,16107307057),(1329,16107430000),(1330,972895730905194646),(1331,9335174026808475754610),(1332,1080990366620844064),(1334,118211594494102),(1335,87420973432966),(1338,12618090908207934595091),(1339,53198565936816090390823048),(1340,10551929453568162258958),(1342,511805451490984387251145705099331652354082),(1343,136355549855927),(1344,139104395944109),(1345,968389382498762887),(1346,233649442471950),(1347,127243907139973097386860582),(1348,972895727683526770),(1349,1396179110094749715),(1350,139104396075040),(1351,8117553800061971415155),(1352,986407080079573106),(1353,138554640253160),(1354,9187537010630480781426),(1355,129207314800838),(1356,66528037503008),(1357,1139547609419292786),(1358,819734300642762767),(1359,409875946682949654),(1360,1585333595462623264),(1361,129206509101195),(1362,2028466291749516060052333485178886),(1363,1288072926284996630),(1364,1117025214578606280),(1365,481935743771099215),(1366,68725584314442),(1367,2028466290842674116885172300431366),(1368,76171514199764863649734771),(1369,1053963273782313166),(1370,175930249314333),(1372,13356005721448725102666),(1374,136905372786864),(1375,16174096433),(1377,3506207),(1378,1040449725517127830),(1379,68725584363552),(1380,3394610785512663023642),(1381,900821639964467334),(1382,1139547610090717298),(1383,5903665248452677296264),(1384,1139544862251368668),(1385,132506923385005),(1386,1292580927314640918),(1387,886441239347285044121161228386),(1389,75264524642054433703165984),(1390,120410415964299),(1391,29922832695026112912244742),(1392,197370726055965),(1393,529900603209179365515033051150),(1394,118761685926023),(1395,131955220398112),(1396,13893189767),(1397,1121530462130856089),(1398,8486475169637500305608),(1399,1035945575932575944),(1400,15089999657227509891106),(1403,1121523315976634537),(1404,1135041810433212531),(1405,1058473471284396146),(1406,981904029939548275),(1407,8560329705974331457736),(1408,1040455772629557383),(1409,1121530463808970968),(1410,202317723697256),(1411,108203325485551235583762487),(1412,9187464955233519591538),(1413,981886983817388059),(1414,9335174029561080512725),(1415,569517102317950776764293971982),(1416,1121530461929537689),(1417,78621994049584),(1419,1612416766616289350),(1420,1396163716932059167),(1421,76171182131347190468690092),(1423,136905372827879),(1424,13892698187),(1425,8154442783509445722226),(1426,1630427866926506058),(1427,113812943544455),(1428,9335038905074752634913),(1429,1085497260689260576),(1431,11031603344631304355874),(1432,1121520566325100658),(1433,1040449725516931207),(1434,1035914785914806322),(1436,1139531664151781490),(1437,8634112174271495790792),(1438,14362001441),(1439,132506923172013),(1440,1139544860908806301),(1441,297140974714950986839901093940),(1442,1135039063265132746),(1443,102266662387880),(1444,2068998919981883390543564107759622),(1447,9298240006267967594703),(1448,1022419930287661190),(1449,139104395952301),(1450,1139543212648267957),(1451,118211594018951),(1455,1666456664415027250),(1456,9150566962938932068384),(1458,1017931725836279922),(1460,8117283551094550700171),(1461,1085494518957662409),(1462,1053963273782313099),(1463,1098998718152204402),(1464,132506990485703),(1466,1040450275608436886),(1468,1139527816330846322),(1470,1044962120432017577),(1471,1044962121573015718),(1474,15052993573043099418649),(1475,1058466873409495179),(1476,1058466873409249419),(1478,916177787583101432530488442964),(1479,13318999609771288756258),(1480,616566985314505793359047762065),(1481,8892371093253520957623),(1482,127008761258150),(1483,9335151504415446753448),(1484,8523418197380618772594),(1485,972895730905047175),(1487,9335137998014275797193),(1491,968391028141899890),(1492,63475173277808086433841299),(1496,13208386729564038815782),(1497,1585335794418778144),(1498,118761684885527),(1499,120960977158219),(1500,71032915262005098922950770),(1502,972895730904850567),(1503,1139547611097555175),(1504,1139540460714762354),(1505,1044962122311057576),(1506,136905372786861),(1509,1121523315976560841),(1510,8560329705974532849870),(1512,1121515066619011186),(1513,1121528813870399704),(1514,1139544860908806325),(1515,1117012560395837527),(1516,596747853951963501626255376520),(1517,1139535512979595432),(1518,7637861873705840361526),(1519,1612416766616059942),(1520,108208048433055081739894822),(1521,108203325485551235583762470),(1522,1139543211641249949),(1523,108207494967665988297711720),(1524,981886980529446987),(1526,65288746528717261354746001),(1527,139104396075113),(1528,13208337187767973437495),(1529,14831779872),(1530,14832836640),(1531,12483526689),(1534,50033684906013),(1540,136349106503713),(1541,1040449725517127703),(1543,132506990256273),(1544,132506923147409),(1545,120410416398475),(1546,13208413748962376736809),(1548,13651153627726985224245),(1549,287),(1551,129207784562827),(1552,127007486197961),(1553,1058472920723677391),(1554,132506654736553),(1556,11437508310083813433366),(1557,1062978719843827884),(1558,14315231909132372639788),(1559,13893156879),(1562,129207314800711),(1563,116006866083914),(1564,517249969341432039186687935647780430217282),(1566,1396179110094872614),(1570,1135044011470176468),(1573,8117414156033902870561),(1574,136905372663977),(1576,1053962174002225353),(1578,139104396075184),(1579,163424407602926079720237907974),(1580,113648177664750485859344414),(1581,138554640253033),(1582,886441239347352598115571785826),(1583,544759813907237043329574289551),(1586,1121523315305160857),(1587,1085494518957547689),(1588,100067437764751),(1589,64986551913254707258335368),(1590,113812943519879),(1592,5903674262249538740366),(1593,13355924648408021327914),(1596,9335137988668561154249),(1597,1135026966689980494),(1600,116009685147786),(1601,21476384800),(1602,131953610326070),(1604,131953609793590),(1605,129207314800775),(1606,100065222451254),(1607,1044962121573064870),(1608,1292580925502439455),(1609,563016479981961241),(1611,128107534688406),(1612,131955221250102),(1613,8043600130098720235574),(1614,175930249486368),(1615,1747451634491203618),(1616,122407096840658888262115334),(1617,1639378441600868396),(1618,1819509228529131554),(1620,113812741644303),(1624,981904030141407378),(1625,120960977551507),(1627,7637771781922016583734),(1632,10551947455322220896270),(1634,1121528813870399654),(1636,118211392708743),(1637,1049465171377447046),(1638,1035947225669755014),(1640,136905372827849),(1642,113260302041103),(1643,409871001766641678),(1644,1080977170870697999),(1645,113260301787166),(1646,64987511238522682488291475),(1647,138550948626493),(1648,131955221053470),(1649,13825949809),(1650,517964540790104090),(1651,810742502202261534),(1653,6715326496793754263686),(1657,995415378779332754),(1658,1139539913509134509),(1659,15827824379233628250182),(1660,131956026753114),(1661,119859250954333),(1662,1139543212648366256),(1664,8855491084563197567006),(1665,8634062630277010899082),(1666,8634112154473641828406),(1667,65289927304997658451706002),(1668,990912328102027403),(1669,1139544861982433437),(1670,128103306305670),(1671,111230326025547615587631152),(1672,8892141388778314014750),(1674,1121528813870096557),(1675,1139547610761617589),(1676,136905372410025),(1677,86871082917918),(1678,12765664862997775466522),(1679,132505983983792),(1680,29059588128),(1681,990912328639144093),(1683,1080950781652107279),(1684,1135026963468754974),(1685,8892109852585470599183),(1686,7637672709877644050571),(1687,124806650757288),(1690,1693419988130340967),(1696,1058466323049701515),(1697,12618036865563303231567),(1699,8486430102296889712670),(1700,1121528812594897041),(1701,9335137963375833579550),(1702,1053941280395296874),(1704,927840490828922958),(1705,1035941176207327271),(1706,534854175943384603354314457224),(1709,1058470170803470504),(1711,1080990366620844071),(1712,963872585443115031),(1713,8486186851288941322263),(1714,7018293141067373108565363972071506),(1715,1117019163639873575),(1718,12322888959833657655327),(1719,1396163716931960863),(1720,9150638968851158327395),(1721,175929444237344),(1722,175925887229977),(1724,623987674079266907793443209364),(1726,65287861012938631364616327),(1728,9187406391946964574286),(1729,65289927304997659861041304),(1730,1067448230181216398),(1731,1010265462141132818458998226976),(1732,1053968769125081187),(1733,9150620967646654177296),(1734,11143175551486863441958),(1736,1080950782457413665),(1737,1085469776858718353),(1740,1058466873409659027),(1743,8892371093803612315830),(1744,1085497266461548686),(1747,132506654941360),(1748,432),(1750,4026925088),(1751,117570471175457090184601610),(1752,15053083657681976754216),(1753,132504641413265),(1754,1932087675817869326),(1755,139102986346675),(1756,136905372541104),(1758,29058629664),(1759,1612416773058781222),(1760,891425031574052344718489354278),(1761,13208954221050171277350),(1762,170427993702441),(1763,170434436194342),(1765,549957784193497929607120731413282958934050),(1767,3948067150369521065998),(1768,14942159955973921456143),(1769,950361788171845811),(1770,1819512526527094794),(1772,75264635367604908268863694),(1773,127555161161777),(1774,1067482319538479302),(1776,8892109854235006476430),(1777,491552),(1779,111829881547431942942285874),(1781,75264524642109967430238414),(1782,29058400273),(1783,12765664863547799822362),(1784,15089999657226100555808),(1785,1135033560404377661),(1786,139104597016669),(1787,393248),(1788,925728),(1794,1010267275345448851108805279782),(1795,487304290122605574901487157182466651111458),(1798,1135043460169924701),(1799,32040223946947669726396443),(1800,75264229273503114548084790),(1803,13208332681419566997559),(1804,136905372278929),(1805,1825612478803387970104063732891663),(1806,75264524660127115389788336),(1808,10552181672741024563231),(1809,9187577548526832779416),(1810,65889777709046191922167814),(1811,9335137998015014060238),(1812,1085496717980688557),(1814,1139547609419391129),(1817,12618469225971206258775),(1819,1139531115671290037),(1820,1085497260689252384),(1821,1342130966025822235),(1824,13873068568094002593908),(1825,118761685377159),(1826,1121528813870317752),(1831,48362825760364177378099336),(1834,6235720156976579199116),(1835,6309507128873035325576),(1836,309515236398254127625273671714),(1837,9297978718315480530976),(1842,118477903405421912725274630),(1844,65288783476248604570755222),(1845,132506654679185),(1848,206716307046487),(1851,16107815098),(1852,1121530463137374361),(1853,139100905865373),(1854,1080962878159519856),(1856,539769061058762446553242501160),(1857,70730204155700334916419614),(1858,1135009366786375712),(1860,13208386729564038815799),(1861,113262181203983),(1863,76473745668169972097417368),(1864,1035927979517337616),(1865,10604445729),(1866,1117005967486820430),(1867,136351925338201),(1868,119857371365409),(1872,113812742217867),(1873,1022435325195247754),(1874,1058470170803527819),(1877,9150553451042148909206),(1879,8670987639219748421766),(1880,1080981568514555993),(1881,117660227666009),(1882,1116994972370567200),(1886,117660227412057),(1887,128653464518689),(1890,1117024663345430617),(1891,136353804664921),(1894,53198565918797843389309064),(1895,166033839439910),(1897,12483493921),(1898,6174736416),(1899,129206508986507),(1904,10604478497),(1905,113260301500449),(1906,1139531116342124698),(1907,126454441230369),(1908,711649014735487009),(1910,7416311777693990502540),(1911,75264524660099074420359198),(1912,203417369329699),(1917,75264524660099073212293150),(1918,1396172513025007638),(1923,413),(1925,65289927079803932852248712),(1931,1040450275608043655),(1933,1135044011470176487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1a535c1d718e1 0x29c604b81eb0946 0x36a46fb82851125 0x2d22539c1010996) (w 0x1264024814d0032 0x211c26586b30a2a 0x18f253dc0970846 0x15562b88555074e)) (q (w 0x1a6034862513a5 0x2ade15786070c01 0x101c3f68daf0559 0x25c4688ed50d1a) (w 0xdd604b83749577 0x912560cc9716fd 0xae481802b0736 0x228c1a58e930db9))) (q (q (w 0x45408e84011836 0x159a012c39b004a 0x2aac4ab8b410bee 0x124c20c8aad11ee) (w 0x230c1e3839b004a 0xfac00f802b11d6 0x17ec139832a8acf 0x2ce45a081450ce2)) (q (w 0x1cac4ab84c90682 0x2ab447b88d11556 0x124c20c8567043a 0x230c1e3839b004a) (w 0xfac00f802b11d6 0x1eec0e28940804b 0x26fc66480951036 0x961a580251146)))) (q (q (q (w 0x33640e38abb0995 0x125446988431036 0x230c1a683eb10ca 0x5c40b9873a812b) (w 0x9ac34185bc838b 0x2e400a83e3009a 0x14640fe817f0cc2 0x1c9435289a90262)) (q (w 0x13bc37486eb0d52 0x5c443e417f812e 0x127c23485d084d7 0x1aca062c0cb018a) (w 0x71c40d40cb8202 0xfc0c5850a88d3 0x11a44dd829114c2 0xcb433281bf0fba))) (q (q (w 0x357c1958cd906e2 0x228c04e846b1036 0x2dbc1a685370b5a 0xd2c43284dd14ba) (w 0x21f400286350a1e 0x24135844309c6 0x340c1a589408317 0x2443e826b0316)) (q (w 0x21f41a6881b0886 0x6fe0e38a5a8317 0x15e20c5c87d0316 0x245c42244ef8eae) (w 0x159e08084ca8a33 0x24f22dec81b19b2 0x1c8413584e30832 0x10022fdc81b0202))))) (q (q (q (q (w 0x206c34684691c42 0x1fec6c880e48cc3 0x9ac44e87fd11ee 0x2f2c76240e5949e) (w 0x1c8423f80e50d4b 0x22d4432881b0202 0x3960c583d30a6a 0x22d407283730cc1)) (q (w 0x1a941b840e590ca 0x39420c843912a2 0x1c840c583d30a6a 0x17ec45a88651036) (w 0x3961a68865116a 0xc2e514830b152d 0x40426589610a29 0xd3440d84690832))) (q (q (w 0xd2c432843f116a 0x42c48745fb90fa 0xdcc1a686608d4b 0x3944718d5f052a) (w 0xd2c43288eb116a 0x17ec52e88d110fa 0x206a072c18b04d6 0x1ba4196834d1aea)) (q (w 0xdcc24587dd1e0e 0x26344718d5f052a 0x62c29a80050696 0x9ac43e8a5d11d6) (w 0xcaa245c0e50bf6 0x4cc123848b0a32 0x3944c688e30a5e 0x21f41a584e3077e)))) (q (q (q (w 0x17ec52e88eb0a6a 0x62c1358009000a 0x39423485bc81cb 0x22d41a6834b10ca) (w 0x11a4073851e8317 0x206c0c5843f108a 0x394451826b069a 0x62e29788ea81cb)) (q (w 0xbe2072c0e510f9 0x21943ce86891abe 0x76404881b484d7 0x122e08c889683b3) (w 0x72e4ab81cb0351 0x72a28cc41916bd 0x84425241cb9d62 0xf1c1308c72894b))) (q (q (w 0x16f6085848c84c3 0x283a2fdc44119b9 0x25c33e4661812e 0x604b80008cfb) (w 0x1a12341c0970d05 0x25c37c4685812e 0x1bae04b86fe8dbb 0x1c0237cc0971065)) (q (w 0x25c35d46ff812e 0x19de04b86768d77 0x30e233dc0970cf5 0x25c5a14701812e) (w 0x1d5e04b8ca08e4b 0x82a1b1c09706c5 0x25c415420b812e 0x13d604b84f48f77)))))) (q (q (q (q (q (w 0x3742415c097138d 0x25c6d74833812e 0x13de04b84f6916b 0x9a20a9c09702a5) (w 0x25c2864269812e 0x210604b88408a1b 0x542481c0971c35 0x25c5c24151812e)) (q (w 0x4e04b8012927b 0x7aa4a8c0971b0d 0x25c1dd41eb812e 0x258604b8c568777) (w 0x66a09ac0970269 0x25c72c419b812e 0xab604b82ac938f 0x10ba424c0971091))) (q (q (w 0x36f439e4097812e 0xcb41a089570352 0x10bc5f98990885f 0x10be56384c511ee) (w 0x4c24abc1c51235 0x1a84009896d0092 0x6a439e86f31296 0x45427288650fba)) (q (w 0x246c26e80e7023e 0x125421e884311a6 0x6a2507c1c711e6 0x1a74399812902fa) (w 0x107c0dc86ad0d52 0x1f72094c1c701de 0x5943fd812909fa 0x23cc24a8a0f028a)))) (q (q (q (w 0x4a652d834b10ca 0x13f424483731385 0xd3440d84690242 0xefc1ea834b1146) (w 0x255c39d84e301ce 0x39421e8129038a 0x5f60a286b28253 0x6fc0d5834b14d1)) (q (w 0x14241a68cd88373 0xe7c44b88d10e22 0x228c1b981291186 0x291a0e2c4910372) (w 0x954528441f94fe 0xefc1e088eb0e02 0x20dc5568aab1352 0x13ac31c841911a6))) (q (q (w 0x107c21782e311ee 0x1cec0e283a3071e 0x7c45181bf1186 0x124424684410372) (w 0xd2c52341c58252 0x4a40dc81c5004a 0xd2c04a4025837e 0x25645180250252)) (q (w 0x6bc5cc89411035 0x10bc04a834b14d2 0x4a44618025092a 0x39c1354025837e) (w 0x23d204ac34b004a 0x181c64787b50c8a 0xabc17c8603040e 0x12543ce87a50d12))))) (q (q (q (q (w 0x9406480e70356 0x25604a834b10ca 0x147c3ee81111035 0x210c46981bf03a6) (w 0x9407381291186 0xd2c04a88a310ca 0x2560ac816a804b 0x19e2094c49d0381)) (q (w 0xd2c237405b80b6 0xc56e83ff09aa 0x5661ea834f0012 0x5ae0808ad50f01) (w 0x118c10c8acb0279 0x20f43d6413d88ba 0x126c080881e835f 0x694240864b0da2))) (q (q (w 0x6e600d83731996 0x24c001800909a9 0xfdc60941c18cf2 0x7161ea84e30862) (w 0x35543e8829f02cd 0x332c66683b51382 0x49400d81c11156 0x19e404981590006)) (q (w 0x117c0e280090a22 0x137c280856309c6 0x131c266412587aa 0x321453080710202) (w 0x77c09283f883a7 0x19e4049808b0a02 0x3b52092c3d509be 0xdcc62288b90da2)))) (q (q (q (w 0x22c03881d307f2 0x71400d81c10cf2 0x137c22f84e50832 0x5641ea84e3024a) (w 0x74c45583f883a7 0xf5427184df08be 0x3c6c5b883a083a7 0x1c0440f83f90b6e)) (q (w 0x126424d892f0822 0x20847838ed50f22 0x4940e988130f52 0x19e4049808b0006) (w 0x14440ac801b0382 0x137c27281c50012 0x1c840dc408b87aa 0xfe41b9855b0e9a))) (q (q (w 0x49640388170422 0x21a436889a71541 0xc2c1b98ccb0c96 0x28d4092801b07f2) (w 0x26e460f852d0bee 0x137c272808b00ba 0x2428884e30832 0x19e404981c1038a)) (q (w 0x16c00183d502b2 0x22e15a82fa80b7 0x7bc02d8d991d5d 0x1ad2049ccb300b6) (w 0x37dc20382d904c6 0x71c3da89370a26 0x56621e84dc824b 0x31a0dcc6770df1))))))) (q (q (q (q (q (q (w 0x71c41041c196ca 0x74e2f38bb0838b 0x164214fcc290c81 0x19fa185c9c11536) (w 0xf4c04943a38cee 0xe2c01040939916 0xf0629b89468043 0x29aa1eac9ed0e75)) (q (w 0x20540a14411820e 0x34bc6ad4143862e 0x35c5ec8370883f 0x13ac38f4107820e) (w 0x66e0cd8794885f 0x2aba237c52519c9 0x1e3c24c84c7892e 0xdec3d0842301aa))) (q (q (w 0x234439587210d1a 0x4160f5810481ab 0x16461bd8db511a1 0x1a122f3c6b50c7d) (w 0x5421486ff079a 0x1acc10d898103fa 0x2344395814b130a 0xd0c42f82028297)) (q (w 0x2040a686848853 0x7ac40584cb0d66 0x1a343f6882310ba 0x20428b464591a2) (w 0x142467c4517834e 0x19e633d8e648a13 0x22d455d84a10df1 0x1c7e468868d0fda)))) (q (q (q (w 0x1cee08a803305c9 0x1c123a6c5371785 0x28fc246478f8cf6 0x12d471647fb9aaa) (w 0x185e3c186169017 0x239245cc38f06e1 0x112a472c1ef03da 0x12d472149578432)) (q (w 0x269e14d87ae9303 0x24dc2b485650ed1 0xa40138071134e 0x27bc49b40279812) (w 0x390c24a80268053 0x2344c0834f069a 0x124457e8492804f 0x255c27e8ae49303))) (q (q (w 0x56c00289810046 0x47401381b50d46 0x2e9c1b84023836e 0x269e0ea87b692af) (w 0x4741b6802312ad 0x35f472787fa8047 0x8c01981b5000a 0x13f40db811d004e)) (q (w 0xe445014023861e 0x9e0368371000e 0x6dc0198e43014d 0x8c749802309c2) (w 0x1fee0118e9286db 0x50409d80e1004d 0x45427080330e76 0x8c0db836d0ff6))))) (q (q (q (q (w 0x3a4c27e80231dc2 0xcb40c240238046 0x2e240b18ebf0332 0x138477081b700d6) (w 0x10fc0af84da804f 0x58c6848ee882c7 0x2dfa0b1cee10046 0x31a44ac8ee70b02)) (q (w 0x29c05780710522 0x8c774806b036e 0x1384749803f1dc2 0x61677186cf05e2) (w 0xe3c189851d14fd 0x2fb424881410016 0x6142a4811705c2 0x1ff401f84fd036e))) (q (q (w 0x58c02d84e11d26 0x61677080231dd2 0x35c3fe84fd0fe1 0x3a4c0b181850216) (w 0x7120b1c4e11dc2 0x3b8421f815f1652 0xb867768370830b 0x1ac031805f01c2)) (q (w 0x6140e28ee90a02 0x3b847498023036e 0xb82031c16309c2 0x6dc035805f09fe) (w 0x6162708ee11d26 0xb863fe803f1489 0xb840cb82dd04f1 0x3ba406b843f19ba)))) (q (q (q (w 0x3a4c01181b7030a 0x1f2432a84e11dc2 0x8c770816300c6 0x4640b4888480c7) (w 0x58c011882882c7 0x27ec503416980c6 0x5045178a2b13f2 0x1a4c1c783b50a76)) (q (w 0x24e42598c97109a 0x115402f84310362 0xd3c48d81b5108a 0x3b4c0db805b0222) (w 0x1cfa0b4c06302d2 0x1a8c08881b50112 0x58c0118169061e 0x1cfa0b4c063036e))) (q (q (w 0x58c0b4816d02b6 0x6aa031c02300c6 0x12bc1874169892a 0x10d44144185891a) (w 0xc3a0c2c023030a 0x6160c281b18222 0x2fdc0c281b108a9 0x6dc4c381b4830b)) (q (w 0x9e60d880910046 0x29c055823b0089 0x2ae0ab82e8808b 0x20a47698155076d) (w 0x29b41b8423b836e 0xb86031844b05bb 0x8ec53580a11489 0x8c0db88291da6)))))) (q (q (q (q (q (w 0x2865fb81b108aa 0xb840aa8a3d1489 0x28400f8505061e 0x18c0db82790362) (w 0x34b2050c18517ee 0x13f40d5418582ae 0x1844ac89a70363 0x178402181068477)) (q (w 0x1c411d829114c2 0x3c0aa81b513c2 0x6dc0c2834f0a92 0x10e03081110046) (w 0x8c0db81550131 0x1840888023001e 0xe3c42f888c801f 0x3c0048a171302))) (q (q (w 0x4440118043003e 0xa446ed404380c2 0x325c1c789a712b2 0x6540708371109a) (w 0x6d42a4807100aa 0x6dc0078157069e 0x28402180610222 0xdc2007c06317ee)) (q (w 0x21342468389027a 0x13f40888023036e 0x3e0508061001e 0xb8a021c45f06e1) (w 0x187c3014063896a 0x1742050c4330133 0xa4458941078216 0x1ac09680af014e)))) (q (q (q (w 0x3e0078392825b 0x50209ec7930a41 0x55e01e80af0472 0x3ba401f805f159d) (w 0x56432f86a50ffa 0x8c0db8165087a 0x3c2708ee11d26 0x57406b85fa807f)) (q (w 0x3c0118ee90c6a 0x55a0c2cee11d26 0x3b9a096cee7025a 0xdc44ac82e7071e) (w 0x2bc148823d09fa 0x1c41a58549036e 0x2c01e8a0d01c2 0x7c625833d0672))) (q (q (w 0x24011806709aa 0x6140358161007e 0x1384749800f1dc2 0x37c19c819282af) (w 0x17472a800a81bf 0x138403580df049e 0x3a4c770818502c2 0x16202ec1b7001e)) (q (w 0x64c00f80e107ee 0x3954005833d0332 0x37c02e815700be 0xfc0c2816100d6) (w 0x3b84749800f036e 0xb34195403f89c2 0x93c0abc34b00bb 0xcf41b48ee902c2))))) (q (q (q (q (w 0x8c0db81ff00da 0x13847708e93001e 0x37c0ab4185807e 0x3a4a0abc1b7001e) (w 0x45c5f6423989fa 0x189c0708a0c8477 0x3b841a08e9305d6 0x50c272813c847b)) (q (w 0x3a4c01e81b7141a 0xe3c096413d89c2 0x4f407083710a92 0xd0411c81c50476) (w 0x6140058157065a 0x37c270803f0012 0x3c7498ee102c2 0x13ac74c412d836e))) (q (q (w 0x6fc01f80270f26 0xc5c3294027801e 0x4b402080270a42 0x4f4070846d06e2) (w 0xd040e28239047a 0xfc2708157065a 0x58406f800b0012 0x6dc0078e931dc2)) (q (w 0x2c01e8e57030a 0x3c0db816101be 0x6142708ee11d26 0xf40c48c6a804f) (w 0x3ba40ae80df001a 0x3c01181b7004e 0x6142708ee11d26 0x3415e80d8804f)))) (q (q (q (w 0x35c3f8803d06e2 0x13f4522815d0216 0x614013806b1dd2 0x6dc7498ee109c2) (w 0x3c1a6800f0046 0x3e0fb88e4801b 0x21ec46883c70cc5 0x2604249802b0832)) (q (w 0x8e439811d0736 0x21f46c989e906e1 0x2b1c44184091672 0x1244249849508ba) (w 0x10cc1b84027801a 0x14b40de403d8722 0x9c1b9803d128e 0x21e41088873003e))) (q (q (w 0x56c4fb886f0046 0x75c08e81b5028a 0x9e1a78853011a 0x267c01ec3db0e0d) (w 0x9c4c0853b06e6 0x21bc01188790422 0x6d40a2815b10a6 0x29bc046811d13ee)) (q (w 0x8e1a6834f03ae 0x9e2f08c9706e1 0xa44013829d14c5 0xd3c4b284350ed2) (w 0x29ac0488071000a 0x2b0442f403f8232 0xcb410381971af2 0x1a3c14e8797051a)))))))) (q (q (q (q (q (q (q (w 0x58c0068a631b52 0x29ac038815503ae 0x10606184350232 0x9c05183970325) (w 0x3421a80c30082 0x464535815503ae 0x1061a68023007e 0x2af46a482a90b65)) (q (w 0x35c06d80dd1d56 0x28c2ae85e0811b 0x119c0cb81950596 0x23406882dd08ca) (w 0x29ac1a6834f03ae 0x23608c848d02aa 0x1040468df914c5 0x8c1a6800d007e))) (q (q (w 0xfe20d80448047 0x3434328823f0149 0x139475a4041814e 0x8c22a8111001a) (w 0x118c0554045869a 0x44402281d716d2 0x75c01f802308aa 0x44403580890006)) (q (w 0xfa022c02308aa 0x22400181d7090a 0xfe22a811100d6 0xd3c0eb80410089) (w 0x44403580890006 0xfe011803f08aa 0x124a020c5e111d5 0x21ea022c49113aa)))) (q (q (q (w 0x86a044cebf069a 0x22ea046c6b3176a 0x383c55640a3828a 0x15a42ea8040814b) (w 0x243a020c2910c7e 0x23843378b6b0086 0xbe42f480e70aae 0x36a4371853505ea)) (q (w 0x126c459879d0e92 0x1824478863b0c0e 0x8440d588e08087 0x8a409a84051142) (w 0x183415088eb0086 0x378c19680410c76 0x126c25083591166 0x1e0c37488cf107e))) (q (q (w 0x1aca020c4951e0e 0x6414a4043829a 0x1440994017802e 0x1d5c65240a7809e) (w 0x27042c285628157 0x14b458b40c385c6 0x366375874281a3 0x385c17d82af0b19)) (q (w 0x38c76a40db8422 0x37e4a58aa681bb 0x3b543da86591bc5 0x46620286ea81c3) (w 0x11f208ec5371c4d 0x2444344899b053e 0x101c333863c825b 0x2b0c4248cf6827b))))) (q (q (q (q (w 0x1241f288908287 0x3b5439083a50032 0x234414486b30996 0x5564238835117a) (w 0x220a0abc4371661 0x4a0b1c873085e 0x61634f868d0dd2 0x205c40687a11021)) (q (w 0x1c5437c4189901e 0xf9427884071216 0x64e3ce8ed51336 0x345439884650339) (w 0x16420cac06d1a92 0x109c03d81a700a2 0x266c1f284071a86 0x1e7476a80ff1296))) (q (q (w 0x21ca03dc2ef1b52 0x39a20cec5ef0846 0x213c0a141b5862a 0x1ea0dec49b1766) (w 0x21bc43a88271d8e 0x1d420dfc8711012 0x78414741d78cee 0xd0c385422983c6)) (q (w 0x57c5d442398c4a 0x42622182c50212 0x57e42b885d0325 0x210211dcc9114f1) (w 0x1a143a2423d85a6 0x1704490424f8a66 0x128404081b884f3 0xa4438f80290996)))) (q (q (q (w 0x209c4408df7080e 0x534429840510ea 0x206468868d0fda 0x335a144c3330bcd) (w 0xf1c1688661003a 0x171c43d8b470576 0x177c62a8c250b6e 0x1bfa14fc87507d6)) (q (w 0x2b1c6f18af10942 0xa4414b829f1106 0x22042028407121a 0x1814510814d10ea) (w 0x8a4468868d07d6 0xe4c6d4868f010a 0x3a6214fc873033e 0x39ac73d42bb833e))) (q (q (w 0x1fac41e82790f5e 0x9e643a88270a1a 0xaf64198ca51bed 0x50a14fc29f10dd) (w 0x209c4d088711d8e 0x50e13c829f10ea 0x13ac76a816910e1 0x21d44408883037a)) (q (w 0x50c14f88d10e72 0x5a63c688828287 0x38cc1fc41bd9102 0xb2e59587e084f3) (w 0x217c33784290c65 0xb8627e87e2859b 0x2df2173c9ab1b3d 0x2ce45a342e98b06)))))) (q (q (q (q (q (w 0x106460542eb97ca 0x33ec3f58ac9153e 0xe5417482eb1616 0xd440d584951362) (w 0xba614f8143033e 0x2d8455084e505d5 0x20f439c87af1cd6 0xbbe438888111a2)) (q (w 0xda642f8c790041 0xba60a182e905dd 0xd42177c1e91485 0x3a84414436d833e) (w 0x1cf45d943919992 0x12541c887af1bda 0x220c0d5839512a6 0x50e0a182e9053e))) (q (q (w 0x1ccc14fcec71765 0xba444181431e0e 0x3b8a0a1c87306da 0x71c0a142e9833e) (w 0xe4645a867e8287 0xe6e24a81ab1d8d 0x21c20a1c143043d 0xed624a849b0356)) (q (w 0x1b5a1dbca991101 0x71c0a143e58d06 0x106e3c48c2e8287 0x1e4a213c93d12a1) (w 0x220c3f58cdf09f2 0x1adc27a812a8853 0x31544418c9d194a 0x101414882970526)))) (q (q (q (w 0x21bc4408407121a 0x173c2cb8875104e 0x1b1a217cda90de6 0xcc4144444b8d06) (w 0x6f46f18783094e 0x220c30488271e0e 0x39da144cdf71102 0x153c092442f885e)) (q (w 0x173c440882708ab 0x10bc0a184a91d8e 0x8a4092442f8f4e 0x126c0428da90d1e) (w 0x10bc43741258812 0xf4c2e08978885f 0x1ff4049445d80b6 0x117c5f9817488bf))) (q (q (w 0x67c61188710936 0x22041e98c2100b6 0x24a0bac42f0286 0x1394049442f8ac6) (w 0x10dc3fa83c08127 0x5d221bc5370d4e 0xcc10c4175838e 0x158c5b58ec68067)) (q (w 0x14d444084291daa 0x39dc0ba814309ca 0x119e55088808433 0x2dac4388f070e66) (w 0x1ff473b81750a6a 0x71c27281430432 0x11b64438ab28433 0x11b2242ccdf1bc5))))) (q (q (q (q (w 0x8640a1853516d6 0x494440421982ea 0x153c10c887110de 0x12844a841259cee) (w 0x86620284070dfe 0x3b542728a3b02d1 0x46c0f441698736 0x46e580805b1486)) (q (w 0x49609281691101 0x3c1c39980e31541 0x71c09240e38936 0x29644eb891c824b) (w 0x10f45c98563010a 0x46c7518ac482d3 0x56208dc05b087a 0x3b5435984e5028a))) (q (q (w 0x10f424a8ac501ce 0x337c289446d8356 0x101c27981b88927 0x10140a3814901fe) (w 0x3b1c302851f1daa 0x1fac249816910e2 0x209c43a81250286 0x1cf20a3c17510de)) (q (w 0x139474b81a901be 0x246c0ac80e7022e 0x131421e8b331306 0x3b1c22a40df90de) (w 0x4942e7814701be 0x21bc41388810286 0x127a06fc86f0f4e 0x37a08bc1ed03de)))) (q (q (q (w 0x220a06fc36d038e 0x3b542728a3b01c2 0x38608d88710936 0x50a051c0a30d65) (w 0x49444080df01c2 0x784767884281c3 0x44c0848ee88237 0x67c0708e931dc2)) (q (w 0x50c06f805b024a 0x126c05140df86da 0x4266fc88f481c3 0x132a089c9ed0e81) (w 0x19dc3b041258836 0x15c13081cf0022 0x362420283c70fda 0x21bc440887b10a6))) (q (q (w 0x23443468873104e 0x14ec71388370e96 0x50e2e7865501be 0x51e06f853b04dd) (w 0x137c33c84e50955 0x18140a280a7016a 0x4423983dd0a3e 0x362402b81bf0006)) (q (w 0x220443d885310f2 0x51c0cf882710de 0x7c20a1c0df0286 0x17c208cc32f0232) (w 0x5a619b860d05a6 0x305413184a10232 0x37dc1aa840701ba 0x21bc44088791b12))))))) (q (q (q (q (q (q (w 0x1ba432a8875104e 0x1e743bc87491e0e 0x50e06f8143028e 0x332459383df15dd) (w 0x15c001883d0f5e 0x52c3f541b99102 0x21cc413887519f6 0x52c0bd81688297)) (q (w 0x98c01484a1094e 0x37dc60a83550522 0x50c32a81b910a6 0x21e443d882710ea) (w 0x22046d486f31b12 0x51c3ce87790e92 0x292c43b414b81be 0x177c2db859d077e))) (q (q (w 0x37dc06e82911d8e 0x362441b874b0296 0x50c06f888110f6 0x18341504143828e) (w 0xedc6fb8e410942 0x220443e8f070f06 0x37c0a3c875104e 0x21920a1c1430297)) (q (w 0x37e447141699bf2 0x6fe6fc89408373 0x182410c848f1be1 0x2204441887910de) (w 0x1e0c3998875104e 0xede06f81431e0e 0x2b1c25084a704d1 0xf76783879109d6)))) (q (q (q (w 0x18fc0958573138d 0x6f42db84a706aa 0xf7443983d30b5e 0x209c44188790c12) (w 0x1ba42cb853b10ea 0x37c4408f070f06 0x52c1db85cf0286 0x12841f387ba8257)) (q (w 0xd540de863f0666 0x1bcc3c1874b193a 0x36a43048f07106e 0x21ec44188791b12) (w 0x50c06f88271102 0x134341412b8256 0x52e55f863e8287 0x328c25086eb0ec9))) (q (q (w 0xede76a83e70756 0x106e0d483ab04d1 0x8e441e88310f5d 0x20a451e8f0a88ab) (w 0x21bc0ed8ed71992 0x12547638e970f5e 0x21f44d284150812 0x2c2c441814508aa)) (q (w 0x41222ac8791102 0x1a145108d6d0d32 0xbc402b80110cf6 0x20446887110d1a) (w 0x209c43a886f078e 0x5340a788791102 0xdc2040c0df10e6 0x3b1c5bc810598a2))))) (q (q (q (q (w 0x2041aa80dd065a 0x1ba4440812b1616 0x15a040c87b1e0e 0xb64150448f9736) (w 0x12846fb83551c82 0x220c040887d134a 0x21e4440882710ea 0x115478387830dd2)) (q (w 0xbd2040c0df0256 0xdcc4a6420d841a 0x21c46b681a510de 0x137c0ac8419077e) (w 0x20f427287af09ba 0x21e402b81810352 0x1c843888f070e66 0x31c763418191a2))) (q (q (w 0x6042f580dd0a72 0x3c1c37488810256 0xfdc671418181be 0x1254763881d06de) (w 0x21f44418881134a 0x37c44188790302 0x100445341818256 0x31c2f585388543)) (q (w 0x16440d1809687ef 0x5140c0808088ab 0x246c08f80568103 0x190c2b882ac823f) (w 0x114438b842d08ee 0x7f426480010cee 0x1e41ff83bf039e 0x209c43a819f1d16)))) (q (q (q (w 0x1c43958f070f06 0x234434681a7002a 0x220443988790d66 0x10b61608870855b) (w 0x37c040812b0559 0x11465cf8aa8855b 0x41629c874f0209 0x25cc20083b31551)) (q (w 0x9a1d9c0710b82 0x25ca013cdf70522 0xdc2068ce2701a2 0x20a4249c62318da) (w 0x14e426b89e50bfe 0x3a2c02d845d07fe 0x11760d38071033e 0x20a2254c19f1d15))) (q (q (w 0x16c21e80c5059e 0x21f4254842d018b 0x1a340d3807108ba 0x220c43c818111a2) (w 0xab404080df1102 0x170422841818256 0x17fc24981ec859f 0x2db40f6442d8a1e)) (q (w 0x12544d244518a1e 0x21c41fb8a9110fa 0x220443c88530202 0xab4073812b01be) (w 0x6043598f070dd2 0xb3a040c8830102 0x24c5504181887a 0x86400886848127)))))) (q (q (q (q (q (w 0x53c0a6873300ae 0x21d441388731e0e 0x123c24a8ac680af 0x15c156c86f10e6) (w 0x37c04088810c0a 0x220404080df055a 0xab61998dac80af 0x3c1c399829f10e5)) (q (w 0x53c10a884087ef 0x214c3c08d6f1632 0x4ac06f887910e6 0x20402b83f6842b) (w 0x3bf439a82f680af 0x2104106867e85ef 0x53417b80fd116a 0x1254046420d829e))) (q (q (w 0x834046c4eb158e 0x214c64e83550666 0x21d4413887910e6 0x3c1c374879d0d12) (w 0x4ac02b808101be 0x21c464e8214841b 0x1ba43468689041a 0x15c78388d10f3a)) (q (w 0x47c44040578102 0x13d4652890c823f 0x83620c81a506f2 0x3b1c23384e509ba) (w 0x36a443c882710ea 0x327446887210e66 0x21c40a28f070dd2 0xbde55a8152842b)))) (q (q (q (w 0x25c02880b501fe 0x3c1c37484c508aa 0x51408f821486f3 0x37c09580570102) (w 0x246c0628e8a823f 0x327415e40c580e2 0x3e410acf070dd2 0x69c07380c510e2)) (q (w 0x2344346811f0d66 0x67c02b812b0102 0x31606f882710ea 0x240a08fcca506ad) (w 0x5ec3d284cb0176 0x214c41386550a16 0x222c428886f01ce 0x31c48d81590a72))) (q (q (w 0x15c262808101be 0x5660a280c50256 0xccc05d8efd0e69 0x1e746f187a50d12) (w 0x2040ac88710202 0x21e441388750256 0x206062885301be 0x13f43e640bb8d66)) (q (w 0x2ec07380ef1522 0x31442980570256 0x15c065887080af 0x15e06288530102) (w 0x20611c885911b9 0x34ba05dca39085d 0x170405d40c590b2 0xe244ab40bb87a6))))) (q (q (q (q (w 0x13f453283708197 0x112095cba701bf 0x5140b340cb8196 0xf1c2c841598262) (w 0x15e0e3805682cf 0x15a019c0331dd1 0x31342f6423985ae 0x188418a864c857b)) (q (w 0x10be314837087ef 0xd6211cc2391ced 0x7c03142a5854a 0x11561bf88b080c7) (w 0x1fb413087610cee 0x1a34388874b080a 0x23441e38837039e 0x21e44378d8910f6))) (q (q (w 0x173c32a8e27104e 0x30dc576445d8a76 0x724265887107de 0x2b1c24a88d10e42) (w 0x11340088aae87df 0x124437a8445073e 0x3fc06a439f95da 0x39c0d1839f10e2)) (q (w 0x145c502814d07de 0x1a343958407092a 0x21bc27588d1158e 0x21d441388791106) (w 0x21ea06ac05708ba 0x1e741e3874901a2 0x21bc745837b0b22 0x2154438819f10f2)))) (q (q (q (w 0xc444338b4681a3 0x16dc6c985de8623 0x125438087af10ce 0x102c3c88405080e) (w 0x21bc2758f07158e 0x34431c88751106 0x34602b823901aa 0x3562f0858907d9)) (q (w 0x34673b80d110e5 0x18c1cfc08d1151 0x346068836c87db 0x1c6a1f7c1011931) (w 0x2ac2222c6970962 0x113622284dd0e8e 0x11761b584b11285 0x1d9a233cdb90ac5))) (q (q (w 0x17bc2fa859d05aa 0x137426f8419077e 0x315443d8d8908ce 0x1e743bc88270b9e) (w 0xa4414b82930caa 0x18144868405028a 0x28141b844679b52 0x18140a288510e8e)) (q (w 0x14bc2918268891f 0x2bac3a986070456 0x125c75984990d76 0x21c403d837b092a) (w 0x119c4418405091e 0x20dc3c887490e96 0x209c43c8f070f3a 0x15c2e7863910ea))))))))) (q (q (q (q (q (q (q (q (w 0x10c42568aec80f7 0x119e2588a0484d3 0x39dc11c807b01a1 0x364c06a407b90de) (w 0x102443e840b0f5e 0x220a247c43d0df6 0x35841bc831304ee 0x123c43880970c0a)) (q (w 0x13140cf882710f2 0x18743a38dd8812f 0x25c02b4277887a 0x1ee068807b0472) (w 0x10f430e8747060d 0xdb403d886e812f 0x1afc4e481ee80f7 0xe42468ae508d6))) (q (q (w 0x16141b840398862 0xe601c869301a3 0x8e622e843d143d 0xe3c4588563176d) (w 0x10c445c430786e6 0x13f4189c48d0922 0xde610e897486db 0x562177c1ef05dd)) (q (w 0x187c58841599246 0x24c24d81588863 0x319c3a6409387a6 0x45417741598b02) (w 0x2ac449d410b8216 0xf4c6108697146a 0x56629b815885df 0x10aa22ec43706e1)))) (q (q (q (w 0x114e2fa85f108a6 0x11ae460808d11d1 0x123e28f8d5305f5 0xfb644c83ed0f9d) (w 0x370a127c1e7049d 0x16241b8449386e6 0x3dc3c783828933 0x19821c1c10101fa)) (q (w 0x1fc254c2b50562 0x1e7434484cb05f6 0xf14552821a8957 0x1cac52684eb0826) (w 0x1a0c6ea421b91a2 0x2564027c04f04ba 0x3dc07e81a30d9a 0x13f40c380de84bb))) (q (q (w 0x21ba06fc3710712 0x61e43c88730392 0x21e043867b0d29 0x12405a81c9802a) (w 0x21cc1cd8e848093 0xf1630483dc8737 0x220a256c4231559 0x20a214fc873053e)) (q (w 0x126c56344b19512 0x125415e86d08967 0x3ec26344c99daa 0x101c5638aad0206) (w 0x1c844378883030e 0x1de42118ef111a2 0xf6428844c78f3a 0x16f20b6c00902da))))) (q (q (q (q (w 0x1afc24644d5887e 0x2b1c0c944d7887e 0x12540d589088327 0x23646e98acc89b7) (w 0x137e0068b3c89bb 0x241c2968c351445 0x241c28c893a89e3 0x6ac00d44f38aa6)) (q (w 0x202224ec495093a 0xb0443e44f580ae 0x51c26f84ff90f2 0x51e29d826f1102) (w 0x21f427f84df1bf1 0x13fe546826f9102 0x60400f829114a5 0x385c2b4801b19fa))) (q (q (w 0xbc43ce87490aae 0x24da282c8a70b82 0x9bc286c49b17de 0x1ffa28bc4ff09be) (w 0x178c27f85170102 0xa7a040c14704de 0x1ccc66f8a290046 0x28547838de31dae)) (q (w 0xfac02b883d0f5e 0x3b1a011c08109ea 0x1ebc49b8147807e 0x8646f882a30ae6) (w 0x3c1c6f1873319be 0x21e4441886f1bee 0x20427a882710ea 0xa4c1a940238046)))) (q (q (q (w 0xbe405b86810666 0x9be2b9861505ea 0x24dc3c687b50dc6 0x21d443c82111b52) (w 0x126c0408883104e 0x8e440802309be 0x25ea040cab705e9 0x7a151ca6717a2)) (q (w 0xa8a04bc763012e 0xbc41a842a3902a 0x1d1c586837089ff 0x2dc2254517914a) (w 0x540f1825f049a 0x253c17a82f90096 0x21e4225c21112b2 0x1ba42cb829d068a))) (q (q (w 0x36a4371868f1e0e 0x2054187451990fa 0x11a291c9c10a3b 0x112c1a240478422) (w 0x16362cb855d853a 0x87a2d7ce1710dd 0x37e447b45bd8726 0x4e609c809a8ba3)) (q (w 0x175617a80b705f1 0xf422f3c3eb0b41 0x1e0424b8aad029e 0xdc21e8c01b0846) (w 0x33242468829086a 0x36a437188a51b8e 0x125476b88790422 0x220c4838873158e)))))) (q (q (q (q (q (w 0x8c28c853b0bce 0x21cc56383ab07a2 0x220c6f689070f5e 0x165c17888751012) (w 0x179c6d4894b07d6 0xf4601185190a76 0x10d42ac85690d25 0x1244246882906e6)) (q (w 0x36a43718bbd1b8e 0x29221ac79d0e92 0x6c2118ce5092e 0xeac24a8aa3086a) (w 0x84443984eb158e 0x21d443c8883120e 0x179c1f5859705e2 0xf4401185190a76))) (q (q (w 0x1e743a484f0814b 0x10d644484b087a3 0x4e41f084751559 0x125c20d86070e4a) (w 0x125455184350036 0x13ac5638c9d0756 0x220c27f83d110e6 0x18e42cb887510f2)) (q (w 0x1e4439986e90b9e 0x16843ce87491e0e 0x146401180a505e2 0x3d40b140a587d6) (w 0xbc400d87cd1d66 0x10c424c865081eb 0x12b44394163902a 0x28541ff43d19106)))) (q (q (q (w 0xfac1e881d5077e 0xf861c9819f09be 0x29429d85e7120e 0x18220dc0230a32) (w 0x2b4c20f809117a2 0xf4c51a8a29189a 0x140c0488de080c3 0x15a402381b7134e)) (q (w 0x187c04d864b0a5a 0x258c2e18cd106e2 0x58c40a8317062a 0xc3c03082f1001a) (w 0xbc4052841b06a2 0xdc2023c0230a32 0x1863a38a0504d2 0x21e443786b117e1))) (q (q (w 0x18400d879d0e92 0x9b4023802305e2 0x121204dc5190a76 0x102c00d87af007e) (w 0x21d44378873098e 0x11c27f809b05e2 0x26e28c853b04da 0x20a41fa80710821)) (q (w 0x56c383810d077e 0x21bc3d7816d06f6 0x14ec1c9887917ee 0x1c4426f800d036e) (w 0x11c18781d511a2 0x54467240a58136 0x13ac1e4810301f6 0x21cc44183d1030e))))) (q (q (q (q (w 0x71c052882710de 0x137c4688721039a 0x11c29d826d0136 0x337c1ab409b8a32) (w 0x3543d78291007e 0x3c1c374886f0816 0x1464178809706a2 0x29601180470136)) (q (w 0x14cc1d7849701b1 0x385c5f884050326 0x21e4437888306f6 0x165c3ce874910ea) (w 0x29400d809b008e 0x286c6d640a585e2 0x2942e088fb065a 0x29604d80230a32))) (q (q (w 0x178206ac5af10f1 0x1ebc2b483291b26 0x3540ea8bf10a5a 0x1d2428c887910de) (w 0x29426f80230f3a 0x3662011c0470136 0x1e3441040478aa6 0x21ca04dc49b0a1a)) (q (w 0x149c02484f319ca 0xbcc204828b10de 0x3ec19b882b04be 0x4b416c85770206) (w 0x1ed449b868f0ef2 0x7346d4879d06a6 0x2fdc14e878d03aa 0x209c43a887d1d8e)))) (q (q (q (w 0x137c006802302ea 0xf4c2884049843e 0x1260248880814b 0x8c2a78a8d0511) (w 0x6f206cc0490b9e 0x344408ec70a1a 0x12606c804909be 0xf0474b848703a1)) (q (w 0x225c24580e70222 0x14dc0ba83d705e2 0x36644080230092 0x276c55180cf03e5) (w 0x181c5e189d30c02 0x39c4320886f0ad2 0x6c76389110812 0x21f44aa80d90dda))) (q (q (w 0x9b4178817507ae 0x33e01180490a6e 0xac44b848b0b29 0x9b408440d98a6e) (w 0x33c01180490a6e 0x39dc483839a819f 0x33c01180490a6e 0x7ec16488948213)) (q (w 0x19cc2c084431786 0x44629b843708ba 0x3647838733053d 0x424088817507ae) (w 0x33c17880230092 0x1ed43718080819f 0x15a457d40819b52 0x14dc0408937040e))))))) (q (q (q (q (q (q (w 0x2bec11a8bc28103 0x25d206cc5370486 0x50417289f90466 0x137c24d80808213) (w 0x22040118049019e 0x20640a8e2c8093 0x33e2c38bcd15ed 0x4462b48b0510f9)) (q (w 0x15842af8233115d 0x10bc4b841418b0e 0x17145e185b10b0a 0x2efc10f416d83f2) (w 0x2f0a0bac0230092 0x30ac2db81410222 0x8c1788f070ed6 0x124178816d0092))) (q (q (w 0x20418741118046 0xc3c40a8c648103 0x5060ba80230092 0x3b920b6c51d0c95) (w 0x249c20c8bf702b6 0x1cdc2c2816d0c0e 0x2040a08d2f0b8a 0xbc408883510a5a)) (q (w 0x506024802302ea 0x5b63ce87790339 0x39e469785c51a15 0x204187816d0c0e) (w 0x444296814117ee 0x5d426f80230092 0x2060118049177e 0x204088c5cd1855)))) (q (q (q (w 0x135c51281e88283 0xbc2228747089a 0x3314177855f079e 0x20402481410afe) (w 0xf4c12b402f8046 0x1d1c01c414180b6 0x17340a08e768073 0x1c6c26c41418102)) (q (w 0x2c7c0a0416d9562 0x14420bac0230092 0x142c1108183000a 0xee44f182ab18d2) (w 0x26bc68f84650b7e 0x5d42d3816d151e 0x12417881410072 0xbe01780230102))) (q (q (w 0xe604083e1043d 0xc7a0a0c02f1cee 0x3d440a8e4518ca 0x50452b802f0102) (w 0x16ca07ac0230092 0x20547228c65062a 0x206040888282eb 0x3134722831f0f99)) (q (w 0xcc4199849514e2 0x21bc2758adb1daa 0x204413887510e6 0xbc024802301ea) (w 0x5d4769402f8282 0x1240118141005e 0x1245e2821e805f 0x28a2040c02f0046))))) (q (q (q (q (w 0xfac0ea81c7142a 0x1245e28e770102 0xe2040c02f0046 0xbc0118049178a) (w 0xbc5e28e770102 0x2cc2017c0230092 0x29cc00d40398876 0xe601c83708103)) (q (w 0x26b416481ff0221 0x26dc5a78bcb0072 0x7e408840398a6e 0x10dc1b885850e9a) (w 0x2c6a07ac537136e 0x14dc4d682c903fe 0x444004803c8223 0x3401c80f50a6e))) (q (q (w 0x8c02489b7043e 0xbc2ed802f05e2 0x1352011c0230092 0x62c471402f896a) (w 0xf66fc88ea8073 0x1d6a024c1e30235 0x35c22440f58ac6 0x1404772819708c6)) (q (w 0x27b41e3886e8223 0x261c0ad88731a3a 0x72208dc87b028a 0x102417c82f5016e) (w 0x8444ac89290496 0x21f414e882710f2 0x36a437181d5033e 0x87c011887b0726)))) (q (q (q (w 0xcdc12d85c88283 0xeea0c1c32d0caa 0x16142914187881e 0x39e473d899110be) (w 0x39c0ec418b8c3a 0x276c1b9898708fe 0x50473b852912be 0x7543d788d10e42)) (q (w 0x137c1c98ed317ee 0x14041b44141843e 0x676071801a8327 0x67e3d781470051) (w 0x37dc148883d09fe 0xedc3ca41d18282 0x15c400e84f70cc2 0x267c05b82b10d0e))) (q (q (w 0x21ec6c487eb17ce 0xbe417a882710ea 0x8c17888790422 0x36a437181410b9e) (w 0x20dc3a5879d0e92 0x7a66fb82970526 0x209c43a81190fd5 0x7e61da811990de)) (q (w 0x7a401484a1094e 0x5046f1865503a2 0x37dc14b82930522 0x1ebc0a380dc83a3) (w 0x6c0638104828f 0x14e417880dd0936 0x20f40a340c78046 0x31c08c414789fe)))))) (q (q (q (q (q (w 0x37dc14b82931bc6 0x51c06e84a70942 0x128425381f903a2 0xa4c14b814701ba) (w 0x31e4408df71bc6 0x288c06a84210f5d 0x35643c8d8903aa 0x24a208cc02309be)) (q (w 0x40c34086610526 0xbd417c82d5016e 0x39c410887b50ae6 0x209c43a88791d8e) (w 0x36a43718f070f06 0x13fc3ce87490232 0x31c04484df001a 0x319c5e141478046))) (q (q (w 0x4340ec89cf073a 0x14d4096811b01ce 0x4360a0802305e2 0xbc4735819305d5) (w 0x2fa42ce411b8282 0x16dc2968a59025b 0x177442f8aff06e2 0x21bc0a080231b4e)) (q (w 0x14b409641938236 0x2f045e185010b6e 0x364c1548b390686 0x43408d886f0326) (w 0x75473887af0ad2 0xbc47698bf71d8e 0x137c00681b709fe 0x2344395879d0112)))) (q (q (q (w 0x20dc3a58f070f06 0x31c0a380230282 0xac419b40c79102 0x46e5c7857c821b) (w 0xbd413182970219 0x36a43718de31bee 0x924149894e821b 0x434197862a825b)) (q (w 0x173c6c48de31bee 0x209c31c86550282 0x1e743a4821110ea 0x31c6d4868f025a) (w 0x51e011887b10f2 0x13741a48bf51b6d 0x14e40a3861d11b2 0x51e063802305e2))) (q (q (w 0x51a0c9c27710a9 0x51e063814105ae 0x31c01182f10761 0x4641c941d18282) (w 0x4660a3879d0e92 0x137416d89eb1b6d 0xbc429c811911b2 0x51c00680c70046)) (q (w 0x15fc29181d10233 0x50406381470232 0x10a401f87ae818f 0x22040de89f11d8e) (w 0x1ba402b8809018e 0xcc4315403f9e0e 0x3c1c37483551bee 0x466096879d0e92))))) (q (q (q (q (w 0x362443c88830422 0x173c413887510f6 0x31c6d4868f0282 0xfe01f86390046) (w 0xfc26f80d50725 0xfe011879d0e92 0xbe419882970d55 0x1ba41aa8df705ea)) (q (w 0x3566d486e31e0e 0x10041b98bdf1525 0x220c10880d4828f 0x1a3c096803f10ea) (w 0x21ec43c80c71b52 0x51a01fc8270046 0x31c3ce87490122 0x24643c81410046))) (q (q (w 0x2444378c5b17e1 0xe4c10881d50f5e 0x1e743a4814110f2 0xfc01184df018e) (w 0x2460ab8c44807f 0x27c466f8291033d 0x1ba444083551bee 0x13d406381411e0e)) (q (w 0x24dc1178928833f 0xea448541d18412 0xa4c65286b50dfa 0x7a657884ee83b3) (w 0xeb40f482091401 0x13140ad81d906a6 0x1c846d486e30d1e 0x184c30a8e7111a2)))) (q (q (q (w 0x56e78387830c82 0xf9c1168375010d 0x92c296810301f6 0x7445e182f9051a) (w 0xd4c0f482270412 0x56c43983ad0cce 0x19042b486150c26 0x3af40ea8e71037a)) (q (w 0x21d4441839317ee 0x153c2e782f1104e 0x3c1c3c18057007e 0x1c846d486e30d1e) (w 0x50441b874b11a2 0x137c00681b7018e 0x22040cf80230112 0xfc16b814080af))) (q (q (w 0x364c55e40c780ae 0x3b4c0ea83f70f5e 0x50411885350afe 0x8c02b82f1007e) (w 0x2fd462f4023818e 0xc2a01fc43f136a 0x277c1b840578192 0x262063c4670e8e)) (q (w 0x20f43d440998876 0xd3c01188528283 0x6a20adc4f50047 0x1ce44d4819f8e02) (w 0x1dcc3b68413081e 0x103c0cf41a98bae 0xb8a0cfc7330f22 0x164a0deccb119e6)))))))) (q (q (q (q (q (q (w 0x18020ecc2c50886 0x7640f6c1ef03da 0x76630e822500b6 0xf42063c5e7018d) (w 0x31c4388aef077e 0x1ebc5028ed71052 0x220c563883d092a 0x241c1a8822510e6)) (q (w 0x56c29d85bd0bce 0x21c46b080a2818f 0x259c24a8747102a 0x56c2de8177018e) (w 0x287457741f987d6 0x177c01f85890b6e 0x39c14881450bc2 0x1c4265890d034e))) (q (q (w 0x21e46c4882915ae 0x16f41a8822510f6 0x1d2c6d4805b03f2 0x1d24468868d106e) (w 0xfe063815b0f3a 0x1b74227860f0b31 0xeac1f384170e26 0x21cc41e8ac709d6)) (q (w 0x21d443d8d891106 0x173c41b874b07d6 0x7e4063803f0b7a 0xfc16b815a807f) (w 0x179c2de403f8b7a 0x120c50540c782b6 0x7640638539159a 0xd4411283eb02ee)))) (q (q (q (w 0xd82063c5bd02b6 0x56c51a890707a6 0x2cfa0ecc5bd06a2 0x1ebc43383111b26) (w 0xd4476a883d092a 0x21cc275815b0b7a 0xfc0ec80c71106 0x24629c809083b3)) (q (w 0x28421983010919 0x282c30f8ccb0c9e 0x1ebc24a8b471a92 0x172c41e8ac70b16) (w 0x21cc441830d044a 0xd442de80c70122 0xb5c0ec803f02b6 0xe4c404815b0b7a))) (q (q (w 0xee4056403f8046 0xfe01f807a8143 0x116a03dc405084d 0xfc40440ad978a) (w 0x80422d403f8726 0x8e011803e818f 0xfe3f78a311151 0x2b320adc6d11cb5)) (q (w 0xafc01141d9837a 0x7ee19d802283f3 0x8a100c3390045 0x954011421f84a2) (w 0x89631a80228443 0x8a0b9c1730045 0x594011417182e2 0x8b6190802282cb))))) (q (q (q (q (w 0x8a0b0c1610045 0xcac011415d82ba 0x8d61a080228467 0x8a121c34b0045) (w 0xc8c0114251869a 0x95e192802284ab 0x8a131c3270045 0xb1c0114269863a)) (q (w 0x9de19f802284db 0x8a144c33d0045 0x21fc011429f970e 0xafe52780228557) (w 0x8a162c8c50045 0x345c01142c791ae 0xb5669180228593 0x8a16dcd410045))) (q (q (w 0x25f401142e59262 0xbc64e6802285d7 0x8a13fc27f0045 0x3a94011430196a2) (w 0xc3e3328022861b 0x8a188ca0d0045 0x33d4011431d97b6 0xc867148022863f)) (q (w 0x8a191cb970045 0x2dbc011432596ca 0xca65a08022864f 0x8a04ac0950045) (w 0xddc011432b9492 0x9601280228673 0x8a19dcbd50045 0x34142fa402380ba)))) (q (q (q (w 0x17607b80b70172 0x70445b84bb11c9 0x134c4c840b9887a 0x1eac5b641c1845a) (w 0x23e421e80b90c6e 0x1b942f740b9916e 0x239a116cd0510d6 0x1164435433d9ae2)) (q (w 0x191442b433f90c2 0x1d44115434181de 0x2ff2115c8b50706 0xd0e3f4885b0da2) (w 0xd262a285430f35 0x5860b0815d03ed 0x21921a5c52f18b9 0x1f9219fc863067e))) (q (q (w 0x2b321a6c821156a 0x1aca0e0c8d90382 0x234434681a7002a 0x5c40b98718869f) (w 0x1b4421186e686a3 0x1c8400d83c317ae 0x1a1410c436191a2 0xdd64c9835486d3)) (q (w 0x1fa436884f908c1 0xbc21bbc86910d6 0x7da178c4430a7a 0x231a0b8c17102e6) (w 0x250452343939002 0x35ba1cdc10f1bf2 0x69a1cec81b1abe 0x205a1d5c4cb04ba)))))) (q (q (q (q (w 0x262434481c70aba 0x3c1c3cf879d0dd2 0x2c1c40f43b58a92 0xe741da81c7102e) (w 0x1e7c3ce89330d12 0xede1cd84df0a92 0xcb41dcc2af0465 0xf065978d8c8777)) (q (w 0x28a428b8d6f0035 0x1a241d5807119b2 0xedc468879d0d1a 0x238c432881b1086) (w 0xf262cb8df91abe 0x17407e832f0cc1 0x37dc1358de3052e 0xa543bb819b021a))) (q (q (w 0x357c1e488eb106e 0x234c40d886511c6 0x43632a8df91086 0x20ac12380b10045) (w 0xf461fe880c8793 0x32946d683331b19 0x73c33e88330d8a 0x2d3c4618b45077e)) (q (w 0xeac66c807f00f2 0x206c42188f70b2e 0xf863cf898911a6 0xf8401c811911d5) (w 0x1a344c48689187a 0x357c468879f0f3a 0x234c43288e311ee 0x14ec0868df91086)))) (q (q (q (w 0x137a086c3b70c72 0x1e7434481199ade 0x11a21dbcee70422 0x262478386e90b1a) (w 0x3b9c3ce86890f3e 0x15bc25443e18a92 0x74c6f3819b0702 0x3bc41f08089052a)) (q (w 0x8444568e990846 0x3a4c77382350222 0x340db86551dc2 0x1ddc234854909be) (w 0x32a46a34089906e 0xa7455c828d06e6 0x20844e88211052a 0xf840e388171032))) (q (w 0x1e7c3a589890112 0x11a42a484df106e 0x8d40884089821a 0x28cc42c892c821b) (w 0x446044853b0642 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,1761313),(7,9298275986130812846194),(9,435608955238972847603523157626364794945546),(11,517972787932028935),(13,14362787926),(15,995415378846400626),(16,8892371093803075444918),(17,56826228947471803238989939),(18,131955824672880),(19,1085485721924583456),(20,132502963298392),(21,1058472920454586482),(22,986406528108871734),(23,1121516718168154259),(25,35394975372388326405099088443415281697),(28,8855491124144945102947),(30,131957099675680),(31,9298086840440665522208),(32,70726625077493881668821024),(33,409845160357314579),(34,968387732626915470),(35,8671010166567827906707),(36,20268843043),(39,32038342194380374152462342),(43,5132066196407472388682942389018738),(44,64080706283422559432220811),(45,14698537099),(46,916146359717950851494646571027),(48,623997044324469261068536496243),(49,76473745551076932749303922),(50,170436315242534),(52,9150643533480057020530),(59,1040418382992457758),(61,123323420671525001648930841),(64,963870379506663455),(67,193128923104871765245213884422),(68,8855473083361042579571),(69,11437499269896189689875),(70,7932662951678455308314),(71,1558357079889764378),(72,76171514199766513856766066),(73,581898014790249660051473293334),(74,10402971681),(75,9335174024062515658866),(76,1121513417150193778),(77,72846451313131320561557534),(80,8006792248282808721550),(81,8080070268882895757334),(82,71032472540147878844317811),(83,58830448975883),(85,247615512838154366534862200838),(86,9335174030110902960158),(89,86448526675461624815624211),(92,623996741834741925980799418482),(93,1139543212648259791),(96,116560246309013),(97,9335174024612539990130),(98,9335137998015080857772),(99,76473745654628384809033758),(100,14161666199),(101,7933032280940679905394),(102,1139547605325471858),(103,9187519004480456212649),(104,136904835915988),(105,7895918115859816964126),(106,309519467896800622569482108960),(108,74962256311735307656568946),(109,886458763679773548575596142614),(110,139096341807136),(111,118211728760985),(112,8080218887670598983702),(113,139096341798944),(114,131956093378672),(118,9298276019114752237646),(120,50033617788953),(122,9335174029561348972744),(130,76473192202799566863065202),(131,8486470661086244921458),(132,614083548195174838264646516872),(133,8523364149783419871370),(134,626463856462953445856338190451),(135,131951998795806),(136,626468692756626806568196980851),(137,74961924144194459591065720),(139,8080642258478279213170),(140,1396146123605024799),(141,2434166482744992814041768730624034),(142,76473450479741743960539250),(143,122113314147677672334180384),(145,48384350765078),(146,571990866776021933899389329430),(148,463918595676823577),(149,968387729607016562),(150,1360145918250639405),(151,544999332760977440),(152,1288047087694594070),(153,58830449360938),(154,299612925268063122138440417312),(156,7261719206000008070234621592002630),(158,62476170260689030679289814082226888738),(159,544983388365463574),(160,86871082532894),(161,14942200488369695350790),(163,886441239347352598115571785766),(165,1693485959163576369),(168,10276976397484404739489798),(169,27202085446041802861789190),(170,65890700316498841330507798),(171,1121520566727778418),(172,8892389116447519326322),(173,76171477184652579866853408),(174,10537361555),(175,34231312599528915859304573726594875424),(176,99516339675270),(177,1121528810715684978),(178,14698127515),(179,3948067152569081389070),(180,131953609588768),(181,26297162157928485549760538),(182,623997044324473764668230942835),(183,119309226369078),(184,120408671215750),(185,14698111115),(186,1121528813869957273),(187,9335174030109896728654),(188,856725236946700783730016108570),(190,85214298890262),(191,3579439764158967585178246059538173872339894287),(192,626472622171607642006760382578),(193,42041784868923200195219892078146502684),(194,71288207874337423652311625941165195274),(195,309521583996839015654233538594),(196,569518312424578215683681878046),(197,76473745609591838510825505),(199,1139543211708235809),(200,1288047087694561294),(201,9335174030109829611634),(202,616566985867926131068355354738),(205,2515303549404408924402198767779874),(206,1139528365683712032),(207,68457777381263691897149944317988110368),(210,1540279456911474758),(211,1288047087694594062),(212,20771621605576233811008824202485956640),(213,127008090284239),(214,1139531115671011442),(215,100065222246432),(216,127008023109785),(217,9187564034427402395801),(218,75263602079690012673384598),(220,131956831207456),(221,50033080918045),(222,76473745551076383328977010),(223,1080977722236469279),(224,9335174021863760420978),(225,157232243326993),(226,138549069316129),(228,193128923104894284342929514506),(229,106394327545145124940087408),(231,409868250168680467),(232,544983937114783785),(233,517972787999858726),(235,1625818158386462726),(236,76473745587107379572523122),(244,2535578530763325079249585648762914),(245,15052993574142812094489),(246,1098958582689349746),(247,124804368777350),(248,14905419600110310195234),(249,92918531571846),(250,9298240006262598221958),(251,99515601338502),(252,12148170866),(253,16980091061),(254,1558296054712582170),(256,12685058205),(257,1139531665427103925),(258,37783396502000237560561704),(261,31133529438102815655477258),(262,4828576876820751699033988178901706214281068576),(266,37782621364911885217054735),(267,10847144912192706764806),(268,123323420671536547930693664),(269,20771479611373918063140889190218153990),(271,15772000427),(272,15771984011),(273,126456253825191),(274,98415552807026),(276,20267163662),(277,32702437332454480851705722888155690388986840408074),(278,7505115550092952816780514607906870),(280,1121528813870399670),(281,103366039781530),(282,16980091037),(284,1121523315506864242),(285,3209981187697836023822),(286,4206132396422405898246),(288,6937391256114866212516770131591240),(289,183),(290,1058472919313989746),(294,1342130966025822218),(295,4206335084793312657414),(296,159),(297,1139547611097399374),(298,1466539),(299,1466523),(300,128654404575370),(302,32040334496783530580992023),(304,7383693401798483610300884095459404),(305,1400987),(306,60150102410084754279964678472482504744),(307,104575441104955036557066263),(308,1548467),(309,1080990366620844054),(310,12013690994),(311,421970906623859108474403674680804640079906),(312,393241),(313,130304208887976),(314,247724370334834713),(315,16980091053),(316,103370795438887662946811991),(319,1085496714423672977),(324,12684992669),(330,517972787932479526),(332,9150548930945954291766),(335,129207382007947),(336,1117001568769474638),(337,9335174026807401980018),(338,175929444081696),(341,120410080436338),(342,68722698330144),(345,170434436587575),(347,1378131176279400466),(348,1378164161628233746),(349,119852807495711),(350,1121528813870317682),(351,120960977617043),(352,66528037625943),(353,1116979579207753758),(354,136904365744242),(355,68312389301861840631775286),(356,139104932954293),(357,74962293209683617684652056),(358,626472621212219301093000265843),(359,76473708761182573487120594),(362,120960977617053),(363,136905372786720),(365,129207314825355),(366,118211728785558),(367,136353804386393),(368,1135026417538400280),(369,1139547609688113266),(370,136903292002418),(371,5132046386646207308121320438808690),(372,113254932422687),(373,139103388999794),(375,623997044324491785664011559027),(376,9150571452794127147122),(379,6490680585380441344788046563852294),(382,9298212975317508284491),(383,963883580156223566),(384,124805107114118),(385,9187564045425673175154),(386,6715299469140554866704),(387,6774951275103083049049932136308767),(388,1085496716369961130),(389,626472924366146531821647741042),(390,129207784521867),(391,1139545410597699773),(392,990878789373354017),(393,1040451924943102102),(397,113648177448559561736388662),(398,139103456174248),(399,139103993348269),(400,132506923581613),(401,1139544861378838696),(402,124259243548786),(403,134155116634226),(404,139104597278877),(405,120410953302163),(411,307039355139001662269479469084),(412,1139542659805020272),(413,139104597278901),(414,9150639029324633497699),(415,623994323983120690773282439210),(416,62266394734841393131495447),(417,74961444560393532481126432),(418,21475762236),(419,8634058098081557733406),(420,8389435484),(421,7261726632733512483762764874866791),(422,11807051201152098238494),(423,17594266632199),(424,1035948321221427302),(425,491568),(429,8671010155020405497970),(430,8671010164368804855922),(431,9335110967620418527346),(432,614084153838743819188993310751),(433,19109802627393729415829663466943430688),(436,58488567415348470433861599940535468038),(438,1040451924875485334),(439,1139531116678127770),(440,1736904),(442,3210003715042224373791),(443,5111781303063953162301316228628512),(444,1040430481513177223),(446,103375480398456633684475911),(449,193140409412957761349448032266),(450,12027736546106405347334),(451,12027736550504451858438),(456,2028377149487147582856308617043978),(457,708176663915653782392565596280),(459,1548320),(461,1080990366621220896),(462,767595368392434664095450062903),(463,623986767163104373684826267674),(465,247603725516224686323537100806),(469,708133742805734300772947189774),(472,9187564044875917082739),(473,76473708761182573487054863),(474,8486322015907577937953),(475,1035914779405066271),(476,103365502779443),(477,93468823625779),(478,3691298838),(480,6125550173816197136596717717995554),(481,846816880043695580120248672326),(482,309521584070644009649606189088),(484,1851395308294185065628113977463991046020379852918137044998),(487,623997044324473768516387455091),(488,7453376405371531542543),(490,72544072504965201241653360),(491,1058472916629209118),(494,309521584107537497797025292320),(496,8855495627749069144097),(498,1382623778508455942),(502,41376643466475583386916034032106160152),(503,8855364996965219950615),(506,1504245711217672206),(507,1121523862712033394),(518,136905372336297),(526,563012083009683516),(527,1058456975187476648),(531,1010265462141132813510994296857),(533,12470404365078758055954),(534,626465971935775482002084544626),(537,118211795902578),(542,120410953375858),(544,118211661160562),(545,120410684416114),(547,121510397894811),(549,93702893330992471053099056),(552,579424250811919991410277793906),(553,916177787546131378791088799762),(554,12322888955435275247623),(555,9335174026812032729202),(557,9335174030106943537182),(559,1058466322848481437),(563,9298280541962410467443),(564,131951999451169),(565,623991301078208245861194129434),(566,69823546725036846611693599),(567,4243161013453393764378),(568,9335020892325443477618),(573,1558296054712647754),(574,1540279456911474710),(575,1540279456911376406),(576,1540278906820018198),(583,6288116491816483679071803713773590),(585,13208954233699454214182),(590,1040445325590601753),(591,1017933926738837618),(593,335904),(594,1396172515172605977),(597,19109822904840388575423500195379535894),(601,563016479982411808),(603,8855256894083166822423),(607,136354006220952),(608,819754099772031030),(612,596756922297662218694423920672),(613,17594266599438),(614,1771058585456223633422),(615,216190376380383246),(618,986407080079597715),(621,9150553448289477115993),(623,704545),(624,10604380193),(627,108206498447123605403295782),(628,76171477306278366437564558),(637,118211728760971),(638,14564384921),(642,23112760260770772640990453936902388735205100011552),(644,827016490425869025852934111246),(647,124258908258418),(649,491551),(650,47834259308566),(653,4243233078744013463607),(655,43432857034774),(656,136350046027809),(661,68722698223645),(664,194620672491619),(666,15705333875),(667,129208120270962),(668,15705358563),(669,15436898419),(675,4612194984015327363104),(676,12214255649),(677,1139531116543623282),(678,9335110968719057592490),(682,113652235457531251960594505),(691,391843406298734606),(700,13282160193960348811304),(701,297137347494716228791800496162),(711,626472924144713527747822157938),(712,463918595677175822),(713,1139547609016713330),(725,8892389103251701981326),(741,16175136800),(744,138554572242976),(745,109407246106646),(746,170427993604115),(748,26599578134303431016497166),(749,1121528814138876018),(753,16980517037),(754,950359589014364275),(755,1139547611097555151),(757,1441290985154633760),(761,63779392602162),(763,134705409843314),(764,134705409581170),(766,124808731189362),(768,134155586650226),(769,134154512908402),(770,43432857034778),(773,86871821565985),(779,1855615549439942772),(780,1135043459901522009),(781,1062978720179241074),(782,139104933027954),(783,136905641074802),(785,139104664330354),(789,487304290122605574901487157185215698616354),(790,136905640968373),(792,9335169523759611019379),(802,55009482455701102111481881),(803,1288047087694594065),(804,9187514494833447780466),(815,986406529451376754),(816,32342455257716895141478406),(819,33853797224871843798065186),(820,76170370127770295754121246),(825,76171477279255118197964914),(826,76473708761182573486997692),(827,1751918947952836614),(828,212942008510136900825406062598),(833,1823976541990764550),(834,1841990940500246534),(836,3449143),(837,13355929156955920539687),(838,3514655),(839,3547439),(840,76473745650164368942637170),(846,3449113),(848,3547417),(851,1017933926604423282),(852,3383583),(853,282280554021248159845097685015),(857,17594266632214),(860,1135020366264647741),(861,1769969634775760968),(862,3187043),(864,3186983),(865,3186987),(868,3383599),(869,927841589400092687),(870,56628540162062),(872,1117010367546597430),(873,3186995),(874,9298276030116244635762),(876,3383607),(881,3547447),(882,9150404784419448447030),(889,3547457),(891,2028471242300489109506482273075206),(894,3318099),(897,711649014735487006),(900,238051180077078),(901,1139544862318485692),(902,6912663574),(903,3481935),(904,3514703),(906,3187027),(908,1035908187906162790),(910,3383639),(911,164713282785576419195440857789105092943895),(912,3514711),(915,264946977058585738679398121486),(916,532359555005559852862892752910),(917,3514715),(918,3948013102772724670478),(919,2029367045683685801998),(922,282280554353289553171869614098),(924,3514721),(928,1116972981198831736),(931,16711885015),(932,3449191),(933,3416427),(934,8671014676762847412338),(935,1139534964968824946),(939,14942272545964605792262),(940,85214298890254),(942,3481963),(951,3481969),(952,170431214968882),(954,8523382164185217736858),(956,3449203),(957,35063091961364546388115530),(958,139104396075225),(959,15201202550773159034905),(960,10551929453568162258970),(962,120410684850290),(963,9335174029561348718773),(966,68727597850712),(967,1472695771055865862),(969,563016481593065532),(970,517973337956999210),(972,247724370334842902),(974,420),(975,424),(977,1058473471284658290),(978,3691397142),(985,65289410679054060817121415),(986,8121122904),(990,124259109585010),(992,1135026962529230864),(993,7018337715373481954044637315301468),(1000,963870386419859479),(1001,8043600154838469697559),(1003,810742502202212376),(1007,1121520566459342962),(1011,98968060395688),(1014,10551947481160811274251),(1017,138553096110173),(1020,1053929184693141537),(1022,121510733349021),(1026,76473745587107379573063794),(1029,1139547609352282265),(1034,16711884953),(1042,819735405792378934),(1045,50180385232885341968700090921890496518),(1047,927821796849270897),(1049,1823976542863245327),(1051,416),(1052,86446092236734625036361754),(1054,262161),(1068,139104396075177),(1078,1842027226665984034),(1095,9150580474289180573846),(1097,1950106471098531871),(1099,1058472920454709362),(1102,1139531116342476954),(1109,127007821783239),(1112,1504245711217672223),(1114,14351814606019314769930),(1119,2914833282518483197974),(1126,1035926881885814886),(1128,428),(1130,1121516168547033234),(1132,1139547610090455154),(1134,1116991675178483832),(1142,71032952232058840738758770),(1145,986407080079450226),(1149,1139547610761625714),(1151,1139534962686836850),(1152,136355549659256),(1154,199018785882147),(1158,29058531360),(1160,3449209),(1161,74962256289203563610619936),(1162,1085497260689489952),(1163,98416425255046),(1164,131955220684832),(1165,986406526230118514),(1167,68725382709277),(1170,4464580488581160943638),(1171,63779392733266),(1172,3221569574),(1173,4464580496829713006630),(1174,98967590625448),(1175,131951999713310),(1177,3481959),(1178,932325396946477086),(1179,8121024600),(1181,1058466873409683663),(1183,127008023109834),(1184,8855369500566525050911),(1185,8523382169133892927602),(1186,13892804747),(1188,120960977592459),(1189,3547423),(1191,1360143716006101034),(1194,21475762208),(1196,56628540211214),(1197,8389328925),(1198,13892698183),(1200,16322417255883433553510406),(1201,8043744285425212391538),(1202,8486470663288824971398),(1204,8043712770668483002454),(1205,12618090910408166268950),(1206,1288059732078305294),(1207,131951998935070),(1209,139104396075240),(1211,1139547611097391311),(1213,9335174016363585175666),(1215,8855364980472881545294),(1218,409845160357371918),(1220,3481903),(1221,62124957368334),(1222,8523413693780991590534),(1223,136905372631216),(1224,1139547609687883890),(1226,1139547609419415666),(1227,138554572242993),(1228,8043748803866770071667),(1229,3449175),(1230,76473745587108476802629746),(1232,1053969321029198031),(1233,2080555025),(1236,3416445),(1237,626470506182407361891413753970),(1238,8338910223695174844530),(1240,1040453024588947570),(1241,1058470171944542378),(1243,9335174026812368273522),(1245,270242368471695374),(1246,3416411),(1247,127008023109774),(1248,1139547610493419634),(1250,131955220398129),(1251,37782621630646255477915682),(1253,8486484121853924925523),(1255,1040455772025569414),(1256,8633787858466026315806),(1257,1099007517198532722),(1260,1139528917520367730),(1262,563013732679901276),(1267,1040445325591035990),(1270,127007485730951),(1271,16174678121),(1272,21475098641),(1273,9298244509316563935374),(1274,16174678125),(1278,129208120189042),(1279,1035947773277192231),(1282,9298280541962477576307),(1284,13892771975),(1285,128657491878086),(1288,74962293205176722878677106),(1289,1693419988063027285),(1292,9298275992726473170974),(1293,16175169585),(1297,1612345298024710199),(1298,129207784136843),(1299,1751943688038268943),(1300,129207314800782),(1302,9335151499467107565724),(1303,16107815056),(1304,68725382578205),(1305,1139543212648317098),(1307,8523413693780588937350),(1310,626446022704158281875865084041),(1312,1040455773166624950),(1315,1080990368232030240),(1322,16175136817),(1323,136904701567183),(1327,1139547609218121885),(1328,16107307057),(1337,47832447057951),(1338,12618090908207934595091),(1339,53198565936816090390823048),(1340,10551929453568162258958),(1341,2332729671694228797331117286088726),(1342,511805451490984387251145705099331652354082),(1344,139104395944109),(1345,968389382498762887),(1346,233649442471950),(1347,127243907139973097386860582),(1349,1396179110094749715),(1350,139104396075040),(1352,986407080079573106),(1353,138554640253160),(1354,9187537010630480781426),(1357,1139547609419292786),(1358,819734300642762767),(1360,1585333595462623264),(1363,1288072926284996630),(1364,1117025214578606280),(1366,68725584314442),(1370,175930249314333),(1372,13356005721448725102666),(1374,136905372786864),(1375,16174096433),(1378,1040449725517127830),(1379,68725584363552),(1382,1139547610090717298),(1384,1139544862251368668),(1385,132506923385005),(1389,75264524642054433703165984),(1391,29922832695026112912244742),(1392,197370726055965),(1393,529900603209179365515033051150),(1395,131955220398112),(1396,13893189767),(1400,15089999657227509891106),(1404,1135041810433212531),(1405,1058473471284396146),(1409,1121530463808970968),(1410,202317723697256),(1412,9187464955233519591538),(1415,569517102317950776764293971982),(1424,13892698187),(1425,8154442783509445722226),(1426,1630427866926506058),(1429,1085497260689260576),(1434,1035914785914806322),(1436,1139531664151781490),(1437,8634112174271495790792),(1442,1135039063265132746),(1447,9298240006267967594703),(1449,139104395952301),(1450,1139543212648267957),(1451,118211594018951),(1461,1085494518957662409),(1466,1040450275608436886),(1468,1139527816330846322),(1478,916177787583101432530488442964),(1480,616566985314505793359047762065),(1482,127008761258150),(1491,968391028141899890),(1497,1585335794418778144),(1500,71032915262005098922950770),(1506,136905372786861),(1509,1121523315976560841),(1512,1121515066619011186),(1513,1121528813870399704),(1515,1117012560395837527),(1518,7637861873705840361526),(1520,108208048433055081739894822),(1521,108203325485551235583762470),(1543,132506990256273),(1544,132506923147409),(1546,13208413748962376736809),(1548,13651153627726985224245),(1551,129207784562827),(1552,127007486197961),(1553,1058472920723677391),(1558,14315231909132372639788),(1559,13893156879),(1566,1396179110094872614),(1570,1135044011470176468),(1574,136905372663977),(1576,1053962174002225353),(1578,139104396075184),(1580,113648177664750485859344414),(1582,886441239347352598115571785826),(1586,1121523315305160857),(1597,1135026966689980494),(1600,116009685147786),(1601,21476384800),(1604,131953609793590),(1605,129207314800775),(1606,100065222451254),(1609,563016479981961241),(1611,128107534688406),(1612,131955221250102),(1613,8043600130098720235574),(1614,175930249486368),(1615,1747451634491203618),(1618,1819509228529131554),(1624,981904030141407378),(1627,7637771781922016583734),(1632,10551947455322220896270),(1636,118211392708743),(1642,113260302041103),(1644,1080977170870697999),(1645,113260301787166),(1648,131955221053470),(1651,810742502202261534),(1653,6715326496793754263686),(1664,8855491084563197567006),(1666,8634112154473641828406),(1667,65289927304997658451706002),(1670,128103306305670),(1671,111230326025547615587631152),(1672,8892141388778314014750),(1676,136905372410025),(1677,86871082917918),(1678,12765664862997775466522),(1680,29059588128),(1683,1080950781652107279),(1684,1135026963468754974),(1685,8892109852585470599183),(1687,124806650757288),(1690,1693419988130340967),(1700,1121528812594897041),(1701,9335137963375833579550),(1702,1053941280395296874),(1704,927840490828922958),(1705,1035941176207327271),(1711,1080990366620844071),(1713,8486186851288941322263),(1714,7018293141067373108565363972071506),(1715,1117019163639873575),(1721,175929444237344),(1728,9187406391946964574286),(1729,65289927304997659861041304),(1730,1067448230181216398),(1733,9150620967646654177296),(1734,11143175551486863441958),(1744,1085497266461548686),(1747,132506654941360),(1748,432),(1752,15053083657681976754216),(1753,132504641413265),(1755,139102986346675),(1759,1612416773058781222),(1760,891425031574052344718489354278),(1762,170427993702441),(1763,170434436194342),(1765,549957784193497929607120731413282958934050),(1767,3948067150369521065998),(1774,1067482319538479302),(1777,491552),(1781,75264524642109967430238414),(1782,29058400273),(1783,12765664863547799822362),(1785,1135033560404377661),(1786,139104597016669),(1787,393248),(1788,925728),(1794,1010267275345448851108805279782),(1795,487304290122605574901487157182466651111458),(1798,1135043460169924701),(1800,75264229273503114548084790),(1803,13208332681419566997559),(1804,136905372278929),(1806,75264524660127115389788336),(1809,9187577548526832779416),(1810,65889777709046191922167814),(1811,9335137998015014060238),(1819,1139531115671290037),(1820,1085497260689252384),(1821,1342130966025822235),(1845,132506654679185),(1848,206716307046487),(1854,1080962878159519856),(1856,539769061058762446553242501160),(1857,70730204155700334916419614),(1860,13208386729564038815799),(1863,76473745668169972097417368),(1864,1035927979517337616),(1865,10604445729),(1866,1117005967486820430),(1868,119857371365409),(1887,128653464518689),(1894,53198565918797843389309064),(1895,166033839439910),(1898,6174736416),(1899,129206508986507),(1904,10604478497),(1905,113260301500449),(1907,126454441230369),(1908,711649014735487009),(1911,75264524660099074420359198),(1912,203417369329699),(1917,75264524660099073212293150),(1923,413),(1931,1040450275608043655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4430685790c7d 0x37445a8adf094e 0x1742cf85a300a2 0x18c426581a70b6e) (w 0xcb414982850502 0x8241aa8df711c2 0x7846b38211041e 0x1e0c37488d10d1a)) (q (w 0x1de43cf875d1e0e 0xad441941e18f3a 0x233c65283e785ea 0x100c41643fd907e) (w 0xdcc2a083bf0336 0x14bc14a81d30266 0x253c038808507fa 0x30f43cf89890d9a))) (q (q (w 0x19821fec79d0d12 0x3f414b81d30a82 0x132c4ac83ab00ba 0x30f43bc88d10d1a) (w 0x78e0f1879d0d12 0x78c201c2831bed 0xa3a1fec3fd03c7 0x329407e86611066)) (q (w 0x37dc11382f9056a 0x232c47088cd05ea 0x78461e83fd1076 0x262432a85cf0bc6) (w 0x7863ce86890f3e 0x1e542db8c830c61 0x2432208cf070dd2 0x2afc2ab44178502)))) (q (q (q (w 0x24cc6828da9082e 0x104448688610f3e 0x36a40f0886110c6 0xcb412383b883c3) (w 0x378c108841105ea 0x78440b88071032 0x224088879d0d12 0x1ee470c8d4c8223)) (q (w 0xee44fa87948773 0x1b344a780750522 0x1e7c4c4821103c6 0x6ce18b81b283c7) (w 0x1eda1dcc7d90036 0x23346f684119c32 0x78e6d485e303c6 0x84c1f186771859))) (q (q (w 0x262414787950266 0xdfc0eb43e38f3e 0xf8c14082951b82 0x2d405382970526) (w 0x181428f80851bee 0x5bc682886304a6 0x173c0f1882310c2 0x1e7c49986390caa)) (q (w 0x75c2f18d4a83af 0x2240888639151a 0x1e445a8c9e8223 0x37dc1d58c3d05f2) (w 0x2344346884f11be 0x75e108879d0d12 0x234434682290755 0x8ca0f1c79f1312))))) (q (q (q (q (w 0x94e49687e71906 0x3dc0f285410429 0x1e0c17c82f50c7e 0x1a24108859703c6) (w 0xbe21bfcf070f3a 0x30f46fb8c9f116a 0x1e74344889b105a 0xdfa1d5c079010a)) (q (w 0x165c08881d70c12 0x2b7c65282ac86ff 0xdcc0e7855b1066 0x231c1ff8401077e) (w 0x229c61e82271452 0xdfc46d884b11ba 0x1c403f808500f2 0x44410881d703c6))) (q (q (w 0x22429d83210b2e 0x1e74344879f1266 0xdfe1d781e8855b 0x18241aa822714f9) (w 0x232c47388e9119a 0x1ba43c182ad1076 0xc8408885cf1e0e 0x1902156c53b0112)) (q (w 0x1e0c1aa863f06fe 0xa4430b437f8dd2 0x286440f8df71e0e 0xab60448111055a) (w 0xf8e43485510c7d 0xf8c20dce3b051d 0x1b0c36982b70be2 0x243405a8293193e)))) (q (q (q (w 0x208c2cb84cb034e 0x23443468da910ba 0x1e7c4c48f070f06 0x73a15bc79d0ef2) (w 0x28a442d83ff077e 0xadc03886cb042a 0x1b9478386e9193a 0x2174430880710d6)) (q (w 0x73e08882ad1046 0x92c12483910955 0x14bc14a8c150336 0x24cc42788df11e2) (w 0x1a241088c3d0f3e 0x15040f842ad8f3a 0x14bc7448683182a 0x17407e824b0492))) (q (q (w 0x132c11486cd03c6 0x1de43cf89331312 0x1e743448211187a 0x1e7c49981468723) (w 0x92c3428e04828f 0x1b3402e80fd045e 0x1e743bc84cb12b2 0x1e7c49982110aae)) (q (w 0x1c543ab842a87c7 0xebc2bc87510eaa 0x1e3431f85f3089e 0x3c1c3c1820905e6) (w 0x18fa1d7c0fd0c12 0xa341478661045e 0x18fa1d7c3af187a 0x17410a84218a82)))))) (q (q (q (q (q (w 0x1e743bc8f070f06 0xbd40f283910c12 0x1e7434482ad05f2 0x21415042ad8422) (w 0x288c1f1837300e2 0xab4425833d11de 0xa863cf89330b9e 0x18246fb829706fd)) (q (w 0x232c47388e9055b 0x3c1c2e782a11076 0x16ec02683a2867b 0x1b343ca8133002e) (w 0x6452a8958802f 0x15a415a80170cc2 0x305451185f1187a 0x20844e882111d12))) (q (q (w 0x205c50c881f1032 0x24cc19e88031026 0x1e743bc86890f3e 0x19741f486f6802f) (w 0x2fc4b082d30f26 0x84c00e82948033 0x132c0d380a70032 0x17c43c888d10d1a)) (q (w 0x24cc2aa879d0ef2 0x6678387830f3e 0x6403884e90d95 0x341443486e510c6) (w 0x2184403822d10d6 0x1de400b882310ba 0x44404481cf0f3a 0x1e743448770809b)))) (q (q (q (w 0x2be41b98be0817f 0x6c3a3848d0922 0xbe410880e70202 0x1e74344879f1266) (w 0x3bc1dc41338422 0x234434684cb14f2 0xcf603a8410839f 0x44409988cd039e)) (q (w 0x14ec044804d0642 0xe461488eee8267 0xf221d1c81712b2 0xa6c1ab8929065a) (w 0x262478386e9187a 0x1ea43ce86890f3e 0x89c40988031c32 0xee677d8cd48537))) (q (q (w 0x386414d80730f51 0x205c67382110746 0x13429d83210266 0x14bc1f140738112) (w 0x1e7c4c4822903c6 0x1c410881468267 0xea411582f88537 0x20b42978e89052a)) (q (w 0x1e414d88a11136 0x173c1088133010a 0x1a243cf89330c72 0x1ff4460422b8f3a) (w 0x76c03687570332 0xcb41988df3194a 0x20f46f18df70f6e 0x3bc00d87d908ce))))) (q (q (q (q (w 0x29e40d388cd01fa 0x234434681cf0996 0x8ac47488cb1076 0xe8426a83de80db) (w 0x140048d0d026e 0x9f46c280230152 0x2a4c2ef827b04e6 0x27cc15383ff0802)) (q (w 0xcf444f87b7119a 0x1b4038808500ea 0x92408d40238456 0x1b64ac86cd045e) (w 0x2a60388147102d 0x1b405483f11019 0x3a2451183a91832 0x206441089d10422))) (q (q (w 0x8c4018813102e 0x1e7c3ce89330ef2 0x18e408885cf00e6 0x1eb2011c089009a) (w 0xc84260883d1c32 0x17c4169835480e7 0x217412d820b0c22 0x1e743bc8f070dd2)) (q (w 0x1304690840c8153 0x8bc3428db08237 0x74c146801d0752 0x2a408d4137852a) (w 0x69c02e80a7026e 0x208c31c85cf0996 0x23443468da910d6 0x1e743bc879f1312)))) (q (q (q (w 0x2a64318d0510c2 0x46e038834b0d95 0x24cc03988630152 0x8c43088070f3e) (w 0x22429d8111009a 0x1524080870c8047 0x3b9c011804d89be 0x13477340738046)) (q (w 0x137c04d881e809b 0x3a4c40a8b908153 0x339c05484e11dc2 0x66a054c53b0642) (w 0x3ec23c86610f1a 0x200c61e8c1505f2 0x1a243cf89331026 0x84414a83810f3a))) (q (q (w 0x30f4617806c8223 0xea440683730222 0x2744744851b052a 0x24cc34480a91032) (w 0x205c108879f0f3a 0x152403988031026 0x2242e7802309be 0x1ce1d483828047)) (q (w 0x1e7a044c2111251 0x281431640a9950a 0x51e18a88150c9e 0x3dc179875708a5) (w 0xa142658a79034e 0x234434686fd041e 0x22a0e7c79d0ef2 0xa3c03c8833116a))))))) (q (q (q (q (q (q (w 0x1e744c48689039e 0x327c35e85310f3e 0x8c1688df7194a 0x205c465883b0b2e) (w 0x37dc14184ca839f 0x73c0a387d901de 0x73e40b839b0046 0x8c0e785c10591)) (q (w 0x3c1c1bf41cf8736 0x23a43048df7052e 0x232c41d839b0b9e 0x24520e9c1cf11ce) (w 0x7ec2e0870b0c0e 0x8c0e788e703a6 0xcb41ab41cf8736 0x91c05f82af0466))) (q (q (w 0x74e78386e90112 0x83e2f08dbf185d 0xdcc15a8adf1445 0x8c1688c2f017e) (w 0xa4c14b807900fe 0x1e7c499859703c6 0x123a05fc1cf03a6 0x327c41988b5056a)) (q (w 0x2fc416889b194a 0x1a2401182d103a6 0x78c03c80850f3a 0x22a05fc597039e) (w 0xeec59a408b81ee 0x289a0a3c1471bc6 0x1c42d5880d1516 0x327c0a382470d9a)))) (q (q (q (w 0x8c1688df70522 0x1e7434482110736 0x2fc4098803039e 0x28640a58df6828f) (w 0xe6c05f8147103e 0x22205fcf070f06 0x28cc62a82470522 0xe6c29d81cf017e)) (q (w 0x51e3638d8c817f 0x52e4c7836b08bd 0x215c03085910035 0x14442d87e90296) (w 0x84c10587570292 0x106c430885d1046 0x165c26581a7016a 0x1e7c4c488d10d1a))) (q (q (w 0x1b2c142820e80c3 0x327c14986c300c2 0xb446fb8291194a 0x2174411839b0046) (w 0x21843cf8933100e 0x28a442d4061817e 0xadc03886cb078a 0x21742cb85cf05a2)) (q (w 0x21ac3728869100e 0x21841cd802300c2 0x36843654061817e 0xa44145867500e2) (w 0x170462a82470592 0x262403081fb1466 0x8c29d80bf0f3e 0x76c0da40618736))))) (q (q (q (q (w 0x1f640a484b50fee 0x39c07788b50036 0x1a342658a79034e 0xf9a05fc83b11a2) (w 0x1edc05f814b850a 0x37dc41e8ca5193e 0xe6c01182d1002e 0x232c41d879d0d12)) (q (w 0xd5205fc061102e 0x69c45a8149066e 0xa5c149814b0996 0x19546fb8ca5193e) (w 0x20ec4658817017e 0x2344346802305a2 0x1e743448f070dd2 0x2b7c4f78556817f))) (q (q (w 0x1fc03c82970526 0x173c168808b0266 0x1e74344879f1266 0x381a099c2910422) (w 0x204c4e882970526 0x18e46fb81331006 0x173c01182d1002e 0x1843cf89330736)) (q (w 0x8ca00bc0bf0422 0x224123806580ca 0x7ec108879d0d12 0xad400e86608267) (w 0xa5417a82f90336 0xff440188131032 0x5c32a8133052e 0x8c16880bf0422)))) (q (q (q (w 0x5e030879d0d12 0x92c124805d0415 0x2624054828d0996 0x2a63ce87790f3e) (w 0x218c3cf89330235 0x4dc149820a817f 0x208c2e782d10c72 0x1b9400c411b90ba)) (q (w 0x29c08d8869045a 0x132c0d380a900ba 0x1a34168886b017e 0x1de43cf898911a2) (w 0x218442e88230f3a 0x664318d05100e 0xdcc2d284170529 0x1b2c1ff8401077e))) (q (q (w 0x36a416880a900e2 0x218442e879f0eba 0x2a64318d05100e 0x1a0c105801d0ab5) (w 0x132c0d3805d014e 0x1e7c49988d10d1a 0x156a02ec79d0ef2 0x17414282830336)) (q (w 0x19540548293194a 0x201c68288630032 0x5c411885d10c2 0xe6c030879f1266) (w 0xaea00bc02305a2 0xba41df8a291a3a 0x684042872b0b6a 0x2564468824700e2)))))) (q (q (q (q (q (w 0x137c29d8ee70112 0x1a2422583528033 0x205c3cf879d1312 0x5c2cb85490032) (w 0x8041a587f88033 0x21415782e90466 0x256417d824700e2 0x40477382110112)) (q (w 0x1a243cf893309be 0x2574406405d8f3a 0x256428d829500e2 0x17440b88190422) (w 0x5c2a4801909be 0x13400b40198046 0x207c40a81b4809b 0x39c3e88ee10136))) (q (q (w 0x8443ce868905f2 0x6dc011804d102e 0x5c2a484df001a 0x4b4088862a80bb) (w 0x205c40c89d10422 0x24cc1db88031026 0x6402e879f1312 0x152426f802305a2)) (q (w 0x96200cc5cf002e 0xcec11982ed0622 0x7ec0c78b551b6e 0x5c01181ff0032) (w 0x641f080168033 0x186773801680bb 0x146c55c8b211019 0x13440c89d11042)))) (q (q (q (w 0x643cf875d08d2 0x1844ac807109be 0x13600b854900ba 0x1e7434481190a91) (w 0x184108804d12de 0x13600c80170a92 0xe0440f808b0d05 0x1242a0856f03e2)) (q (w 0x4b414a824b17c6 0xe741da8ecf1d12 0x7ec77387870422 0x26244998689009a) (w 0x6402e879f0f3a 0xb4400b84df0a92 0x8e3ac80178046 0x47a026c9cb02d5))) (q (q (w 0x1fdc6f9883302fe 0x332438c81610162 0x23041b9804d0036 0x1d43db8a290802) (w 0x165c168802300e2 0x20ec29d8a250b9e 0x181444f88e91196 0xdfa011c017028a)) (q (w 0x239c783804d8c12 0x23341138759067a 0x20ec46588e90046 0x5c29d83210b9e) (w 0x79c29f82148047 0x75c20083731446 0x24cc2cb81e300e2 0x17635980f70f3e))))) (q (q (q (q (w 0x22a444d882d0429 0x78c35980f700ba 0x5c0a286050046 0x34a40fe40238b2e) (w 0x16d44d983bf1022 0x17629d8017028a 0x1b3414880710b55 0x205c02e82470112)) (q (w 0xf6c0b2834c80bb 0x289436682470b6a 0x3c1c374853b002e 0x205c468872b00ba) (w 0x36c24040618046 0xbd415a86828117 0x1f40418df7194a 0x30f402e880d00c2))) (q (q (w 0x23443ce872b0d12 0x200c40988170422 0x23c42d40238046 0x69c0388a2907fe) (w 0x234442b868d0e56 0x8c403886b0c0a 0x51a011c017028a 0x25044198333053a)) (q (w 0x165c0eb80491bc6 0x1acc07b879f1312 0x514468868d034e 0xa9441540618422) (w 0x20b461e8d73053a 0x8440308cd91136 0xd3c0d380f70372 0x5c0a286050d66)))) (q (q (q (w 0x3c1c37488d10d1a 0x1e74344879f1312 0xccc1e040618046 0x30f46b9829d054a) (w 0x205c410881b0422 0x165c03088031026 0x1e7c4c48f070dd2 0x5a4011879d0d12)) (q (w 0x98c51940238046 0x8c0df80618a76 0x97c126408f802e 0x20cc3638ecf1ae6) (w 0x23c6a98cd9105a 0x262407b81a700f2 0x1e7c359868d0dd2 0x181403088d11e0e))) (q (q (w 0x8c2cb8017028a 0x25542f5881a811f 0x8c0478f070dd2 0x8c0308168811f) (w 0x155a011c08f002e 0x210c01c8a2300e6 0xe6108879f1266 0x1edc664835108d5)) (q (w 0x1a343238605113e 0xa82030c14511a2 0x1e0400d80610456 0x8c0a288d10d1a) (w 0x37e401c4073802e 0x1e400d806100e6 0x181435981a70f02 0x23443468017028a)))))))) (q (q (q (q (q (q (q (w 0xad433040398046 0x1b43048c150be2 0x1e743bc8c190d9a 0x3a2410882950752) (w 0xbe2036c79f1266 0x200c344806d003a 0x84414a879d1026 0xfcc20185a480db)) (q (w 0x1b40388401101a 0x20844e8875d0b9e 0x206414a83730f3e 0xf42036c8170422) (w 0x2ae44ac83bf07e6 0xdcc036881b053a 0x27444108211052a 0x1d7401c88171032))) (q (q (w 0x1fda01cc0230f3e 0x1c640fe84ed02ba 0x25141a883bf12d2 0x1edc66483ff0802) (w 0xa52036c145113e 0x19541fe40738336 0x6c038806d0422 0x1e043238605034e)) (q (w 0x1cac6d4894b028a 0x100c039406d91a2 0x74341408f8422 0x329417a82f9056a) (w 0x1a3c61e808f051a 0x1cc1258da90dc6 0x204c40c8211052a 0x195403688171006)))) (q (q (q (w 0xe601180170072 0xf7c71b838d02e1 0x251420083ff03f6 0x37e4432817703c2) (w 0x1c4302885702de 0x252c00b8145034e 0xe440380231b52 0x2ae414384e680db)) (q (w 0x1e743a48865067e 0x218468288370e96 0x3174435807110c6 0x69c42b807100da) (w 0x341440388610c0a 0x1e744a587490072 0x5c01181451b52 0x26fc4aa88a28047))) (q (q (w 0x21403887810036 0x36a44a58f070dd2 0x1b653d88c28073 0x36a44a5878113cd) (w 0xeac1428df680e7 0x26e14282f8811f 0x23c03981a306b2 0x3c1c6d486e90dc6)) (q (w 0x3292053c0710046 0x1a0c14e8c3d11a6 0x1b8c147828d0496 0x8a426580fd01ee) (w 0x1422054cda90d1e 0x240205fc373060e 0x15a424a84b5126e 0x1f7405f85650922))))) (q (q (q (q (w 0x81c4868955138a 0x1c4478386e90152 0x51407780e711a2 0x29046d4894b034e) (w 0x14d426581010036 0xb44129403d807a 0x167c2d1805115be 0x15842c185df0b6e)) (q (w 0x5142f182070502 0x2a614b82930522 0x1d8438b82611719 0x15141b283671136) (w 0x198445a800115be 0x2a41478c3d0496 0x19546fb8293052e 0x1ba429a803d0b9e))) (q (q (w 0x1e743bc86e31e0e 0x3f407b88370e96 0x252c0d3868f0452 0x626581011b52) (w 0x23bc14880410051 0xa678386e906b2 0x6c0148a410001 0x14d411884cb0202)) (q (w 0x601180a7007a 0x38dc6734029821e 0x15842d18583068e 0x206429a82070502) (w 0xf614885df0b6e 0xfd43e2836d068d 0xad4330801d01e6 0xcbc01e828f05ea)))) (q (q (q (w 0x1a3c40982cd0fca 0x23443888da90dc6 0x178c40c88370e96 0x76073832d052e) (w 0x378c00e80e3101d 0x8c46fb82911b4e 0x42f18d4b0a6a 0xbe200ec0290046)) (q (w 0x36a4371801d007a 0x378c19688370e96 0x178c6fb82911b4e 0x7601480230002) (w 0x26342728aa1101d 0x39ac67389ed0406 0x1ea46d3801d101a 0x37dc4f8832d0522))) (q (q (w 0xa42f18d4b1bc6 0x1ccc37485350046 0x168a00ec0011e0e 0x5465282b50286) (w 0xbe461e82f50b6e 0xa4414282830bbe 0x1b8c40988031bee 0x206441b874b1b52)) (q (w 0x4087801d0002 0xc1c64d88b08003 0x5bc0ce849106e6 0x37d200ac4cb01ce) (w 0xdc455081fb0c5e 0x177c00d85c70982 0x5442b81ab1cd6 0xa440d38da7028a)))))) (q (q (q (q (q (w 0x1a3438887390f5a 0x23446d4883d121a 0x14d4011823110d2 0x4431880702de) (w 0x209200ac00102d2 0x13944a48419057e 0xdcc55083c3034a 0x21a44f684010da2)) (q (w 0x2a7403885350462 0x1c847838733100e 0x1b2c0d5801b11a2 0x40b78023002a) (w 0x2a34000c00102d2 0x17aa00ec10f002b 0xa60c886a90dd2 0x101c38f836d1185))) (q (q (w 0x234c47a87dd080a 0x37dc114801b053a 0x1a3c07380ef0202 0x8c6d484cb15ce) (w 0x6a01ec015003a 0x23c01e40418ace 0x87c119403d803a 0x12342f283391cfa)) (q (w 0x1f7425a880b18ca 0x37dc0d3829d028a 0x132c4a580e701de 0x5400e80011b52) (w 0x74020803d0046 0x29e6fc8cd8807b 0x7200ac015007a 0x45468015037e)))) (q (q (q (w 0x45468168802b 0xdb43ee4001802a 0x39c0778df7053a 0x14c460c40158996) (w 0x763ab8743194a 0x265c14e88d31186 0x3f40248df7034e 0x132c347894b0ef2)) (q (w 0x6c00a8da90f3a 0x562cb854f0ace 0x124469804d11e9 0x1a3c4cb829d052e) (w 0xf66d48f071bee 0x43c00080150045 0xa34027828e802b 0x1f8c3c687e0809f))) (q (q (w 0x39c189836d092a 0xcdc1588dca8153 0x23f40dd875706aa 0x231a05fc8df1192) (w 0x13200ec8db003a 0x74026c6090842 0x22a200ec2970f06 0xa5c054801d017e)) (q (w 0x69c6fb82290526 0x1a34379868f0ef2 0x3c1c3ce80ef01fa 0x153c26588d11b52) (w 0xb5c02085cf0b2e 0x7600a80010046 0x8ca054c2d70045 0x9fc0ba40bf8b52))))) (q (q (q (q (w 0x8c16b801481b7 0x204c40182ac8223 0x44408cc81f1e0e 0x542e7801d1042) (w 0x23c00080230a9e 0x540548ce0802b 0x208467085cf0232 0x4011854f002a)) (q (w 0xf2c1e382f6802b 0x12d424883731162 0x37dc14e88eb0fba 0x3bc07b80e70452) (w 0x69c379871101fa 0x1a3453c801b0ba2 0x36a434784cb11a2 0x29c5738001002a))) (q (q (w 0x742a7803c803b 0xdb200ec0010046 0xf607787e301ce 0x1fb41d2878f070d) (w 0x29e17e88c91162 0x29e4388854f007a 0x3dc6d4868f0452 0x234434684cb01fa)) (q (w 0x2a6330828e807b 0x32943ab836d118d 0x236c3f08de30662 0x3f407780e70452) (w 0x37dc468868d034e 0x1346d4868f0996 0x1e0c2a78df7052e 0x36a434782291e0e)))) (q (q (q (w 0xf1c3948ed4809b 0xf2088c8c71c1a 0x6c11885cf009a 0x14d4468868d14f2) (w 0x3b41d788a6807b 0xf444d88a11152 0x69c11480f701fa 0x1a342a784cb14f2)) (q (w 0x36a4371868f11a2 0x8c42e78f070f06 0x8c00e808f0a6a 0x43c00ec0150002) (w 0x173c1188118807b 0x8c2a7803d009b 0x441080150a6a 0xbcc0274015803a))) (q (q (w 0x2b1429684190bea 0x69c024801b1482 0x39c07b810101fa 0x132c346868f0ef2) (w 0x165c4688da90f3a 0x14d45208040803b 0x26fc00a401d803a 0x1b201ec0710046)) (q (w 0x28a401e801b1bf2 0xe434781a30092 0x1c41f5854f1b52 0x1060118015003a) (w 0x12602d80e507a9 0x230c4e784230ba5 0x37e4693804913da 0x290401c801b0346))))))) (q (q (q (q (q (q (w 0x5400e80410a6a 0x3bc43c7401d8046 0xe9c23a8043070a 0x1de40aa836117ae) (w 0x1f8201cc01b0f3a 0x14b449384fd0c12 0x26641708419131a 0x308c0d58a57158a)) (q (w 0x39c07781010036 0x8c00080150996 0x232455a8e248083 0x6c53a84810846) (w 0x30bc514803d06e6 0x1cc39086f30346 0x400a88d11b52 0x1fc03c80710046))) (q (q (w 0x44c3df403d8082 0x24c64587408083 0x1864092404980b6 0x23ba027c01b0202) (w 0xa14295406d81c2 0x104058815305f2 0x2414070805b098a 0x1d2c1ff83bf00da)) (q (w 0x36a441b80730dc6 0x1d403f807900e2 0x290400d81010996 0x8c4520804f0a6a) (w 0xfac01c40418a6a 0x1fc03c801b0202 0x8c42a784cb0082 0x6c0808001003a)))) (q (q (q (w 0x5401e85351482 0xe6087801d8046 0x126c3f284f9025d 0x203c50c881f08be) (w 0xf4c61182ef1842 0x8c0008821002a 0x207a01ec039003a 0x34a424a8a19025e)) (q (w 0x401181ab14ae 0x10601e801d002a 0x87c3bd83bf0611 0x13e0ba852d0c0e) (w 0x12745e98b030f8a 0x12cc1b1881f092a 0x541f5854f1a52 0x8c00088211006))) (q (q (w 0x203c21180390b2e 0x7401e88110082 0x14d40268038802b 0x153c00e8821002a) (w 0xc4a00ac0010046 0x38740b6401d82de 0x327409e4039879e 0xe443486e50da2)) (q (w 0x1bcc3c18291003a 0x36a47838df701ce 0x208c0b7854f0a3e 0x762e7885710d6) (w 0x1fa443480db0f59 0x26141e2840b0f96 0x173c2cb885d0c8a 0x7442d885710d6))))) (q (q (q (q (w 0x3274436401d82d2 0x36a43798df70073 0x208c020c219007b 0x234439c886910ba) (w 0x21ac42b85350462 0x8c365801d02d2 0x760008015100e 0xdda026c01502d1)) (q (w 0x308422f87e9066a 0x6ac43583d305de 0x13c3e5406d82de 0x21a424e8bd31606) (w 0x13ac259842306c6 0x208c2a7806d10b6 0x6ac00d83eb10d6 0xc6a027c59702de))) (q (q (w 0xec478387830da2 0x740d5804d009e 0x400a816f10d6 0x327405540018046) (w 0x765788426802b 0x53c34281eb0cf1 0x746f14023816a 0x764688739080a)) (q (w 0x1ccc01cc03900f5 0x85c054404d8dd2 0x13e14b8c9f0d82 0x82c361824d051d) (w 0x8a44868293193e 0x90c000406d8d1e 0x432039c1c70003 0x6dc7708e9302ca)))) (q (q (q (w 0x1dd203ac001001a 0x324019408f82ca 0x1ff41b882d50872 0x3b84270805b036e) (w 0x90c00b40339d26 0x3402380a48127 0x8ca023c1650002 0x57429a80a58b5a)) (q (w 0x27b41fc8ee9139e 0x1e9452f82af00b2 0x3b8427081b7046a 0x14541b985491d26) (w 0x16600084df0846 0x2a610f82890465 0x3382055cbc502e9 0x11bc0c440b180e6))) (q (q (w 0x340a281651022 0x2f2c01940db89be 0x477080470a6a 0x28f440a813a8067) (w 0x27b4305870301ae 0x6dc02c80e71dae 0x47498ee109c2 0x11e03980331022)) (q (w 0x2ab41df852904f1 0x234439080471042 0x1cc01988110846 0x11ea023c00109be) (w 0x14941338151079a 0x12041e180fb0206 0x20644f689cf06e6 0x200c2a480470a6a)))))) (q (q (q (q (q (w 0x1cac39081cd09c2 0xcc408842311a2 0x90c00084df00e6 0x1c1420786ba8067) (w 0x208403a8e990482 0x39c43c68a130aea 0x1e0c46887211026 0x207c24d83eb1e0e)) (q (w 0xcc039800109be 0x1cc40d854f0162 0x149407d896a8067 0x20440088def010e) (w 0x5140b2860b0096 0x152400b89590112 0xa740ea8ee11006 0x206c468872b0e42))) (q (q (w 0xcc40b800109be 0x90c05883eb00e6 0xce0c78328802f 0x1e3432088210c0e) (w 0x16640f849b008f 0x126c7838783008d 0x3b8474980ab103e 0x1cc00084df002e)) (q (w 0x3b8406d8092808f 0x1d60008073008e 0x57440c89350695 0x31c2a4801900ba) (w 0x23443958ee10486 0x11c40b879d0e92 0x138400b807500e6 0x3c1c3c180590002)))) (q (q (q (w 0x426f8ee1002e 0xcd42a3400180e6 0x354c17c401789f2 0x11e1bd808a8033) (w 0x202cc3d30655 0x1534119400184a2 0xb6c1ec829f0bfa 0x17619381ef0442)) (q (w 0x25ec34880a10979 0x28b40fd8277063a 0x2fc33640738c3a 0x27404c8073046a) (w 0x26dc04b81ed044a 0x430e845700ba 0x3b3402a80ae80e7 0x3a3c18c8691047e))) (q (q (w 0x6f4172859304d2 0x26dc04b80730012 0x430e845700ba 0x1cbc6448ae28013) (w 0xabc112806700e2 0x6342d385a90466 0x77411a83290cda 0x1f4422b8ce10c3a)) (q (w 0x44db80971d26 0x298426740098012 0x1567498ce119aa 0x1ba439989550395) (w 0x4c40f786a902e6 0x240a280cd0602 0x3a4c02a845719c2 0x44db80970fa2))))) (q (q (q (q (w 0x138c2fe82328013 0x187433685a70b52 0x1bc3488a7680bb 0x17413b8235063a) (w 0xc00081ad006e 0x2c3c09487ca806f 0x12544bf80850e5e 0x19bc18c84e51536)) (q (w 0x1f44670861d1d1e 0xabc1728e930036 0x29da02ec0010b26 0xc74348803500de) (w 0x115c02e8277046a 0x26dc04b87d100aa 0xe00480030002 0xc0de817d006d))) (q (q (w 0x1f4402a8009000a 0x33844db8457012e 0x8ca001c0011d26 0x7e417285a9088e) (w 0xb8c18e83190cda 0x115c30e89951536 0x243be80028013 0x412189b7012e)) (q (w 0xc9417880a48007 0x246c16d8121122e 0x26000843d0cbe 0xd60008537146d) (w 0x2554377876f1a1d 0x16dc1b88035053a 0x9433786710c46 0xc9409040358002)))) (q (q (q (w 0xd201bc537112e 0xc000801f072e 0xc00480359d26 0x1560158a468013) (w 0x260008e930012 0x33ac4b2843d0069 0x1540048001006e 0x642004ce930002)) (q (w 0x1c8c4a588930d96 0x273c103837308fe 0x429b83d71772 0x357c11d40358036) (w 0x102440d8cd910ca 0x229a02ace931226 0x252c3c18aa70c86 0xdcc23f87230e3a))) (q (q (w 0x87457d82450ad2 0xd4175831f000e 0xb7c02a853707ae 0x4004801b0fa2) (w 0x312004ce930006 0x389c00f8b5516a6 0xda00fc0010302 0x400f80378056)) (q (w 0xa6042802880ab 0x229a02ec0dd103d 0xb7c02e80291656 0x242e080550fa2) (w 0x62001c0031d26 0x133c36c86cb010a 0x264aa829d0dd2 0x54a001c2430005))))))))) (q (q (q (q (q (q (q (q (w 0x3c441c80b312b6 0x20b43e782ff1152 0x1fc04286a90d3a 0x133c37486ed00f2) (w 0x1f4400d829d12aa 0x133c354804c8053 0x210c47b886514f2 0x336445187dd11a6)) (q (w 0xa63e8801b0052 0x401b83d70006 0x37ac18140559d26 0x401b853700aa) (w 0xa6749802880ab 0xdac003858311d9 0x14dc19086d500d2 0x20b400987ce800f))) (q (q (w 0x1bcc4a586a11136 0x17643918079010a 0xa4003841908fa 0x3a4c02a82df006a) (w 0x1f4400d83d70006 0x1d32003c001006e 0x2b9a014c0cf01a2 0xd600083d70a3e)) (q (w 0x1f64465803911d1 0x21426788bf0422 0x2a9c35487330dd2 0x1f2c01c886a806f) (w 0x8a401b803990ba 0x1aa44c486e90e66 0x2142678aa70d5e 0x3bc0f187d8806f)))) (q (q (q (w 0xb432287d280ab 0x21400080550f96 0xa444c74055806e 0x1562cb805480cf) (w 0x215c44f80ef0e19 0x15602a806f8f9e 0x1e6417c86d90099 0x200c14b801c80e7)) (q (w 0x1a1200ec8211026 0x1ce4146807b00fa 0xd6437486f10d92 0x1cc07580f3003a) (w 0x201c40b88210422 0x200c40987c5101a 0x10f416e401d80aa 0x1c749801c80ab))) (q (q (w 0x29cc42b401d8006 0x1ca01bc03700eb 0x201c40b88210422 0x200c40987c5101a) (w 0x7400d87d1006e 0xe00380031d26 0x1e6fb829301a9 0xa00ec8210422)) (q (w 0x102401240038486 0x448c8024806f 0x26ac5ba837080e7 0x246c4d8866f0c46) (w 0x147c196814501ce 0x40398de30c0a 0x3a5406e88a680e7 0x1cc6fc88a30326))))) (q (q (q (q (w 0xc8c4ce40738002 0x1ee30e858f1c46 0x6c3e8851f00e9 0x1ce749807300eb) (w 0xe3c5b585f70911 0x22619489ab06e2 0x1f543f183690fc1 0x1f4c07780fd029e)) (q (w 0x39c114891b0072 0x1bcc3478145016a 0x36a4302851f0e72 0x9455e808511a2) (w 0xe61488001053a 0x3bc06a82850995 0x20b43e788571152 0x37dc14980391136))) (q (q (w 0x1d40398e930002 0x358c4c540399d26 0xb4c33040098012 0x89c6f186cd166a) (w 0x1f543ec87db0fae 0x147c07b80ef01fa 0xbac00480250bc6 0x400180390a72)) (q (w 0x132a001ce93010a 0x1f2c016885b0682 0x3a4c00080850006 0x1f8a001c03900de) (w 0x358c3ea87c7000e 0x26000851f01de 0x1f2c016864510b5 0x22a2004c0010012)))) (q (q (q (w 0x20b442b8d53000e 0x400180091136 0x147a001c0391d26 0x1e40c240098fa2) (w 0x6411d86e10db2 0x1f3c42b8d5305fe 0x1f44004889b105a 0x3a4c01c80030036)) (q (w 0x207c16180dc8007 0x3a4c0008037015a 0x9c2004c003101a 0x200c4108f07009a) (w 0xa4c39a40199026 0x128c6f18271166a 0x205c10883bd01d6 0x3a4c00080190012))) (q (q (w 0x201c40688131006 0x352a004c0030f8a 0x6440d85e301c6 0x2034004801b1bf2) (w 0x90c74980030f8a 0x216418e400384a2 0x37e425b826a8013 0xde0f483528033)) (q (w 0x32422088d50615 0x41af824306ba 0x164c3a38d828073 0xe600082430072) (w 0x1363208d3509b5 0xdc433583891bb9 0xe4c02686070a0e 0x44ec824306be)))))) (q (q (q (q (q (w 0x19c40388b2280df 0x91c2d485ad0516 0xd7c03782350466 0x25b443440738002) (w 0x316402680710fc2 0xe2430380c9008a 0xd741b886010a1e 0x11600089d90486)) (q (w 0x24bc32383050261 0x1cc0a283011992 0x90c012804500de 0x482022c0390002) (w 0x17f4337888f1412 0x413682430bf2 0x10546c58b04809b 0x16c411285b71992))) (q (q (w 0x9a412a804d183e 0x1ba436486a9008a 0x1dbc1ae86ed1222 0x90c01c83590dde) (w 0xc0008025053a 0x2e541bc89ce8073 0x1ef418f83710716 0x4121853711fe)) (q (w 0x6600c801a808b 0x8943f3839906b5 0x1141758c1f063e 0x62022c0010a6e) (w 0xe400180450486 0xb3c0648c968073 0x25dc2e08aa912e6 0x359c13a404d808a)))) (q (q (q (w 0x3154595829110d2 0x38e440f406f8b82 0x1bc16540738b82 0x6c2e082df00e6) (w 0x11401c804d0bce 0x9201cc0030486 0x1d6000806f9bf2 0x174045c00108d9)) (q (w 0x26840d5849514ae 0x89202ec0030072 0x10f424f842d16ae 0x14e4192810500b6) (w 0xe4001800100ba 0x5a4539810e80bb 0x90c02e80938036 0x152a04ec2d7012f))) (q (q (w 0x41b881ad04ae 0x1f2c078885a8143 0x2ae1218a73014b 0x2ac40380d3103d) (w 0x12fc01080a10157 0x17404e80970036 0xc62010c0030486 0x90c162807b1a32)) (q (w 0x14e404b805d0002 0x129201cc0390042 0x205c40f877f0db2 0x6c05187c5100e) (w 0x90c01080970fa2 0x2ac01c805d05be 0x90c01c805d0036 0x295c00140219d26))))) (q (q (q (q (w 0x17629b8b4e8073 0xb5c12180390125 0x1ee21e8a828073 0xf4c1558c8b03e9) (w 0xc049c05b0002 0xc0108092812f 0xc943a38d068127 0x640008243087a)) (q (w 0xe412180930a72 0x7dc0f9841e8033 0xf4c56982ab1916 0x244049c00100b6) (w 0x8400180010032 0x97404640198072 0x1f1c3f187d90123 0x37e4135409d81de))) (q (q (w 0x4121806f0fa2 0x1e411e406f8072 0x132c35987a500fe 0x1f4a03fc0011bc6) (w 0x90c2cb807f013a 0x1edc6a488cc8143 0x132c38481c3067a 0x352051cda91296)) (q (w 0x1f1c3f187d9025a 0x3bc6b1809d0faa 0x36a434780a30fa6 0x28429c82c50fbe) (w 0x1302050c0010486 0x416287df1a92 0x89404c80668157 0x14e476b890d104a)))) (q (q (q (w 0x1eb46648e190156 0x90c0508da9107a 0x386405540678002 0x8403340998486) (w 0xc01c806f0032 0x1be00e881680cf 0x2864018813100e 0x90c01c802100ce)) (q (w 0x90c04040678002 0x200c409806e8157 0x201a037c0010156 0x19c00d806f014a) (w 0x8412180390032 0xe604580028033 0x4fc6f183a903d1 0x21ac49b8df90946))) (q (q (w 0x21743e588690532 0x6c3e88a731046 0x90c00c80210072 0x10cc26140398a9e) (w 0x132c0738ac518a2 0xd740d58395185e 0x22aa033c0010486 0x90c11289cf0f7a)) (q (w 0x8dc3f3406f8002 0x26b43d1824503f2 0x1603780050732 0x1a6c4a580790025) (w 0x21743e582990dd2 0x3c1c6d484cb1046 0x19c00d87d114e6 0xc12180190072))))))) (q (q (q (q (q (q (w 0x195c102868a8027 0xa4c1bf874b01aa 0x128c7838df9106e 0x207c4108df71bc6) (w 0x200c409880700ee 0x64010854f0026 0x2842009c0010486 0x16404b803980f6)) (q (w 0xc000805b07a6 0x132c021821480cf 0x208c42e885b10d6 0x64010806700fe) (w 0x223c49d40438486 0x1b2033c0e7087a 0x252c19881a7029e 0x3a410a8da91bc6))) (q (q (w 0x21743e5886110d6 0x19c3e9809d1046 0x4c01085970086 0x400182430032) (w 0x132c03884e88087 0x19e1218df91282 0x2cd43ea87c70e69 0x1be00080ef01ee)) (q (w 0x1f2c4348c9310d5 0xa5c03387d300de 0x2e46fb8de30526 0x4c01080430a72) (w 0x400182430032 0x48c05e82148007 0xa6443584cb0d66 0x1f44539882310ba)))) (q (q (q (w 0x6401080030036 0x200c00340038486 0x6640380011026 0x10e40b88210422) (w 0x90c0098003100e 0xe1288e930042 0x212c6b3800711f9 0x227a009c00111b6)) (q (w 0x866d4851f0e12 0x1cba033c08503c5 0xabc26883fb00e2 0x16403d81f480df) (w 0x166000805b07a6 0x41e982ab0091 0xc25a89428093 0x1de000853702ae))) (q (q (w 0x1dc2ed805d0051 0x14dc12189b702ae 0xb6c11240298002 0x14dc21e849f0056) (w 0x95c3de40778002 0xfbc01a40798d4e 0x6c00083d7008a 0xa7448f407b80ee)) (q (w 0x1fa443586d110ca 0x1ec02e80350202 0x1dc00d800107ae 0x1e40ac8370806b) (w 0x28ba03bc0010a6e 0x2e54640810903b6 0x19cc5a283d906e2 0x36403d803500ba))))) (q (q (q (q (w 0xa44fe807900ee 0xc00082430a6e 0xc742e288fa8053 0x45e88a9b12f6) (w 0x422b88150006 0xb6c41740358006 0x10f4017802500b2 0x16600080031612)) (q (w 0x8202ec10119c1 0x6c02e8cdb0052 0x22fa02ec03500b2 0x206c4518d5f0202) (w 0xd402c801b00ba 0x7ba02ccc990052 0xf4c02d82ab15d2 0x401a8059169e))) (q (q (w 0xbc16d811680b3 0x40018b09087a 0x23a455a87f680bb 0x266c3a486e9008e) (w 0x2a9c35686a90d12 0x1ae41ba40778202 0x6c04980771aa6 0x9fc466407780ba)) (q (w 0x1ec203cc2111d22 0x22fc11d8d811a56 0x58c18b89a300f2 0x40404980030002) (w 0x1de03b805d0036 0xcd41dc83911375 0x1e6000800317a2 0xc5c673827f1a35)))) (q (q (q (w 0x84403c87e502c6 0x1dc4108817101a 0xd4001800117a2 0xa412180590126) (w 0x1e640a800280ef 0x430f8ae10271 0x352462684c080f7 0x2f4403d8c8d0117)) (q (w 0x323203dc0010006 0x58c18b84c104fe 0x21ac1bd807b0fd2 0x2f4403b885710c2) (w 0x24c02e801b00f2 0x4121803500b2 0xe6a01ac0290006 0x12bc02a40598052))) (q (q (w 0xb6c50888f3022a 0xc000843d020e 0x6c080802080ab 0xd402c805500bb) (w 0x1cc00e40778052 0x1dc4018813102e 0x16402a801b0002 0x21aa00ec029006a)) (q (w 0x21841bd8a8d02be 0x6c00e86d110ae 0xa4262800100aa 0xe200ec059006a) (w 0x41e982ab00b6 0x6c08080488073 0x2ec01480430072 0xa601a8059003a)))))) (q (q (q (q (q (w 0x2f7201acded0f59 0xf4c02d82ab0052 0x761218001003a 0x2192014c15b10b5) (w 0x440d80250102 0x23f4048870c804b 0xe6473884b118e 0x961218df90049)) (q (w 0x422b800911f5 0x11408e40098b82 0x359c28240458002 0x14b4000886911ce) (w 0x12602280091c4e 0x12402ac5c11c71 0x24022801f0036 0x286c1d984cc8093))) (q (q (w 0x17044348d670202 0x124026801b00aa 0x94004801d008a 0x6c026801e8093) (w 0x24022804900e6 0x176a004c025003a 0x19c460401f8002 0x2a43fb40459132)) (q (w 0x78c66088cd00c2 0x126468868d0b2e 0x33540428d491aa1 0x123454a80450092) (w 0x19245e880a301ce 0x400184b50366 0x740048025003e 0x9400f805d0b2e)))) (q (q (q (w 0x1fa413f8e10808b 0x6ec2e58bd10f5a 0x21ac5638495107a 0x4022885b10ae) (w 0x2401285cf0006 0x303c3db4045803a 0x126466883d0b86 0x78c6e380710195)) (q (w 0x1e7434480490422 0x2f440d9801f0b2e 0x940008003096a 0x303c38687b68093) (w 0xc544d189630b86 0x6c0808163062e 0x7c02280030092 0x11600e8001004a))) (q (q (w 0x2f446268c110981 0x2b1c41e84950f5a 0xc022885b10d6 0x740048001004a) (w 0x94000801f0142 0x31ec32d401f8012 0x1c3c4d488b11152 0x81c17d86df0db6)) (q (w 0xabc2db858315f6 0x186c1df86070016 0xc344e980690a1e 0x28441b984870442) (w 0xac19280e7139e 0x429b8321112e 0x22a425988a68017 0x6c080851f1132))))) (q (q (q (q (w 0x24012801d0016 0xa5c09a400b803e 0x2b1c6fb84050c76 0x21a442b886b07ba) (w 0x2c411885d10b6 0x942e7801d0b2e 0x12005c01f0012 0xc840058a41183e)) (q (w 0x9400e80010a6e 0x23a4020889e800b 0x1cd2005c8cb1076 0x2a1c17a854103ca) (w 0xa5c005802b8422 0x1ce434480f70526 0x1e740108df71bc6 0x42cb803911a2))) (q (q (w 0xf439c82188017 0x21a442b886b11a2 0x17201cc82310ba 0x2400e80390016) (w 0x4aa005c01f000a 0xc03f803d81ce 0x85403640418002 0x36a430a814f029a)) (q (w 0x21a443583dd011a 0x208c42e885b10c2 0x173c00e85970082 0x7c0028009004a) (w 0x12cc474400b8016 0x40438688e71182 0x2c00d8029004b 0x7c004801d000a)))) (q (q (q (w 0x201c1eb8042800b 0x90c0008009000a 0xc00082a2800b 0x17040c786708013) (w 0x760e380048017 0xa344a7804b010d 0x40c07d837b0d1e 0x39c4492892b0f16)) (q (w 0xa7424d82110ad6 0x7440183d7102e 0x24290800b08d2 0x27c0008ee1046a) (w 0x1426f854909c2 0x2e5e88ce68013 0x385c04180fb049d 0x72200fc001008e))) (q (q (w 0x12c00f82f901f6 0x137c14e8ecf12b2 0x2054005401f8422 0x7c40d827f1c32) (w 0x1a244cd87491312 0x165c001879d0f3e 0x1524270809f1dc2 0xf5c40b8803000a)) (q (w 0x9ba005c001003a 0x1e7449b87b50d12 0x84400585210936 0x200c40983d7102e) (w 0x152400481c5003a 0x90c00284df0002 0x440a80c2800b 0x411c40098006)))))))) (q (q (w 0x25ec25c87848017 0xb140018a81159a 0x246c00d401d8002 0x20200fc0e70202) (w 0xe34037400b8016 0x16c07a822515a2 0x7c01080010c3a 0x446c8acd0382)) (w 0x298a72 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,152),(2,1925278),(3,37783138170996169344565280),(4,139104932913371),(5,75264155653161097581821983),(6,1761313),(7,9298275986130812846194),(9,76171477256710175850946592),(10,53171655380212604102361622816307240966),(11,563012083009191965),(12,6715326480293428461598),(13,14362787926),(14,1139547611097481435),(15,66195403932360796061032471),(16,8486430045668349566998),(17,136128068481310275565407957847654071984134),(18,623996741687131872015597961247),(19,1085485721924583456),(20,42041886280971223250437111189273313311),(21,69956911124774277522619342653179101202),(22,986406528108871734),(23,1121516718168154259),(25,9335151512107867152417),(26,1950158703873671200),(27,2535578530763325079249584776347682),(28,9298276019119113814048),(30,968387729606721559),(31,9298086840440665522208),(35,886468442723354571917809344534),(39,411078879733990671016301320370841003868166),(43,5132066196407472388682942389018738),(45,14698537099),(49,76473745551076932749303922),(50,11437828095898691231782),(58,16107888672),(63,30238717501462),(64,963870379506663455),(68,5132046386646391789078903730184306),(69,616566985314699461338707664950),(70,7932662951678455308314),(71,1040451924339015837),(74,10402971681),(76,9187564040476796526646),(77,1396146124343132175),(83,249954599148662771660113297470406329009853833085599750),(86,9335174030110902960158),(92,623996741834741925980799418482),(96,116560246309013),(100,14161666199),(110,139096341807136),(111,118211728760985),(112,8080218887670598983702),(113,139096341798944),(122,9335174029561348972744),(130,76473192202799566863065202),(133,8523364149783419871370),(135,131951998795806),(136,41875712444613398036528860388632297486),(150,1360145918250639405),(160,86871082532894),(168,10276976397484404739489798),(171,1121520566727778418),(178,14698127515),(179,3948067152569081389070),(180,131953609588768),(188,856725236946700783730016108570),(193,42041784868923200195219892078146502684),(195,309521583996839015654233538594),(197,76473745609591838510825505),(202,616566985867926131068355354738),(206,1139528365683712032),(207,68457777381263691897149944317988110368),(211,1288047087694594062),(212,20771621605576233811008824202485956640),(213,127008090284239),(215,100065222246432),(216,127008023109785),(220,131956831207456),(226,138549069316129),(232,544983937114783785),(236,76473745587107379572523122),(262,4828576876820751699033988178901706214281068576),(266,37782621364911885217054735),(269,20771479611373918063140889190218153990),(273,126456253825191),(274,98415552807026),(276,20267163662),(280,1121528813870399670),(282,16980091037),(289,183),(296,159),(299,1466523),(306,60150102410084754279964678472482504744),(308,1548467),(310,12013690994),(345,170434436587575),(348,1378164161628233746),(350,1121528813870317682),(352,66528037625943),(354,136904365744242),(355,68312389301861840631775286),(362,120960977617053),(371,5132046386646207308121320438808690),(382,9298212975317508284491),(391,1139545410597699773),(417,74961444560393532481126432),(418,21475762236),(420,8389435484),(439,1139531116678127770),(440,1736904),(446,103375480398456633684475911),(447,68457777383740176401710002433700413472),(463,623986767163104373684826267674),(498,1382623778508455942),(502,41376643466475583386916034032106160152),(507,1121523862712033394),(526,563012083009683516),(542,120410953375858),(544,118211661160562),(545,120410684416114),(552,579424250811919991410277793906),(554,12322888955435275247623),(557,9335174030106943537182),(564,131951999451169),(565,623991301078208245861194129434),(568,9335020892325443477618),(585,13208954233699454214182),(608,819754099772031030),(612,596756922297662218694423920672),(613,17594266599438),(623,704545),(624,10604380193),(637,118211728760971),(638,14564384921),(649,491551),(656,136350046027809),(668,15705358563),(676,12214255649),(677,1139531116543623282),(701,297137347494716228791800496162),(746,170427993604115),(753,16980517037),(769,134154512908402),(770,43432857034778),(773,86871821565985),(785,139104664330354),(819,33853797224871843798065186),(820,76170370127770295754121246),(836,3449143),(838,3514655),(853,282280554021248159845097685015),(869,927841589400092687),(870,56628540162062),(872,1117010367546597430),(897,711649014735487006),(902,6912663574),(903,3481935),(911,164713282785576419195440857789105092943895),(912,3514711),(915,264946977058585738679398121486),(918,3948013102772724670478),(932,3449191),(933,3416427),(935,1139534964968824946),(974,420),(975,424),(985,65289410679054060817121415),(986,8121122904),(992,1135026962529230864),(993,7018337715373481954044637315301468),(1007,1121520566459342962),(1017,138553096110173),(1026,76473745587107379573063794),(1034,16711884953),(1042,819735405792378934),(1051,416),(1054,262161),(1102,1139531116342476954),(1112,1504245711217672223),(1114,14351814606019314769930),(1128,428),(1132,1139547610090455154),(1158,29058531360),(1179,8121024600),(1183,127008023109834),(1185,8523382169133892927602),(1213,9335174016363585175666),(1220,3481903),(1224,1139547609687883890),(1229,3449175),(1237,626470506182407361891413753970),(1240,1040453024588947570),(1246,3416411),(1247,127008023109774),(1248,1139547610493419634),(1251,37782621630646255477915682),(1262,563013732679901276),(1270,127007485730951),(1272,21475098641),(1279,1035947773277192231),(1285,128657491878086),(1304,68725382578205),(1315,1080990368232030240),(1337,47832447057951),(1352,986407080079573106),(1360,1585333595462623264),(1366,68725584314442),(1374,136905372786864),(1378,1040449725517127830),(1379,68725584363552),(1382,1139547610090717298),(1389,75264524642054433703165984),(1410,202317723697256),(1412,9187464955233519591538),(1426,1630427866926506058),(1436,1139531664151781490),(1437,8634112174271495790792),(1449,139104395952301),(1468,1139527816330846322),(1491,968391028141899890),(1497,1585335794418778144),(1570,1135044011470176468),(1597,1135026966689980494),(1612,131955221250102),(1614,175930249486368),(1615,1747451634491203618),(1624,981904030141407378),(1627,7637771781922016583734),(1636,118211392708743),(1648,131955221053470),(1664,8855491084563197567006),(1672,8892141388778314014750),(1684,1135026963468754974),(1687,124806650757288),(1705,1035941176207327271),(1714,7018293141067373108565363972071506),(1721,175929444237344),(1747,132506654941360),(1748,432),(1753,132504641413265),(1762,170427993702441),(1767,3948067150369521065998),(1777,491552),(1785,1135033560404377661),(1787,393248),(1788,925728),(1810,65889777709046191922167814),(1856,539769061058762446553242501160),(1857,70730204155700334916419614),(1868,119857371365409),(1887,128653464518689),(1895,166033839439910),(1898,6174736416),(1904,10604478497),(1905,113260301500449),(1907,126454441230369),(1923,413),(1931,1040450275608043655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x10f4017850b08a1 0x40ab80031612 0x238c6f98d72805f 0x404783870d0dd2) (w 0xa429c802f0036 0x1c340dc40298016 0xa40b2801f005f 0x3112014c00b0002)) (q (w 0x55c014801d803a 0x14000800b0a72 0xb1c3af8b248017 0x23c4f6890d077e) (w 0x105464c87ad00b6 0x21ac2dc80170fd2 0x218c4328009053a 0xcd456d40298002))) (q (q (w 0xaa4697404189f2 0x8c455e81db032a 0xc000857f07ee 0x1043f481af0087) (w 0xa4004804590d6 0xc465b81de8013 0xe3401d82230276 0x32416384b90f66)) (q (w 0x30442b805b01ea 0x2364566840904da 0xc3f4801710d6 0x1429c815710c6) (w 0x264200bc8650002 0x271a014c2350a02 0x104c582819f0ade 0x16e46f18f070ed6)))) (q (q (q (w 0x219400b802910d6 0x218c42e88230c72 0x740008861000a 0x2c004853902ae) (w 0x202004c0050002 0x12d415e400b80ea 0x2c04080010006 0x12d402b8062802f)) (q (w 0x2364566826d03b2 0xba00ec0030002 0x5c03a801b0202 0x9b425a8cb0805f) (w 0x178c46c8acd12f6 0xc600082c50006 0x359441a89ff000d 0x123420c87c30692))) (q (q (w 0x37c000802101ce 0xc400184b50fbe 0xc43f980010a72 0xbf4458403b8a72) (w 0x14c36640499152 0x181445888c11c4a 0x12e63d84eb010a 0x8a464f80511169)) (q (w 0x2143028df71162 0x1363cf870f1312 0x2ab40d1859b051d 0x22841f68d530ab6) (w 0x3274026889f1132 0x1064024804b0692 0x3f4248848d06e6 0x49c01080e701ee))))) (q (q (q (q (w 0x1ba400184b50002 0x26243ce87491e0e 0xc406f879f0e1e 0x14e400087df0006) (w 0x20dc4de803b02f6 0x2400b8005005e 0x20544e040178102 0x15fc02280030002)) (q (w 0x3c1c0cf402f82d2 0x13ac2dc81a90ada 0x219400e829d10d6 0x216c42e86390002) (w 0x59c42b401d90c2 0xdac59d403b8d96 0x26400d803b0116 0x20f456387ad092a))) (q (q (w 0x4162886110b6 0x21ac4318539003a 0xbc29c801d0062 0x14004801710c6) (w 0x50200bc10f0013 0x208402087e50086 0x5e0048017015a 0x208200ec5e308b5)) (q (w 0x844087801d000e 0x204c4038017102e 0x1e00080091006 0x32dc08584411589) (w 0x449f89bf00be 0x2c0b440098006 0xdbc173889c8017 0x421e825704d2)))) (q (q (q (w 0xc3c4d58942802f 0x10f400b854b0c06 0x2e9c01340178002 0x1fc000800301ce) (w 0x6c4001401d8016 0x7600e8080805f 0x21a4000802d0339 0x222018c01d000e)) (q (w 0x1cb43f4823508e2 0x26c401786cb10ae 0x1443180010006 0x21a4018819d10b6) (w 0x760058007003a 0x59424a8605007d 0x39c00f8a91028a 0x6c400e800100fe))) (q (q (w 0x243200fc0810006 0x3e464e8215009e 0x384374898901fe 0x6c783879f1b52) (w 0x218c434886b005a 0x400f882310ba 0x742a78007000a 0x229c0428110803f)) (q (w 0x1c7c740402d91de 0x24dc31f84a10a8a 0x101c0538c9d0cce 0x3c1c3c186e9080a) (w 0xa4c07e80f70e1e 0x26241148df7052e 0x226c00a402f8f3e 0x69c01788991152)))))) (q (q (q (q (q (w 0x262478386e90452 0xbe6fb80fd0f3e 0x2140d1839f1131 0x39c0168473005e) (w 0x1c468868d00fe 0x7c00585cf0a9e 0x1f02016c005003a 0x3c1c76a86e913e2)) (q (w 0x2b14220800f1992 0x125425784fb0216 0x1c001802d0356 0x20400e801f0002) (w 0x209427e8f16801f 0x6640cb806b01ae 0x1c9c3d6814503b6 0xc36588570816))) (q (q (w 0xd439e402d89d6 0x6ac24a8bb30012 0x216c00089b1005a 0xcb419a87e90992) (w 0x21ac42d84eb0a26 0x7400f800f10c6 0x2600280010016 0x1fa464e820d05a9)) (q (w 0x28c439086e909ca 0x23447838da91daa 0x217443588610da2 0x2e400d8a731046) (w 0x1429c80010062 0x9a005c0070012 0x291c07380010e9e 0x408285390042)))) (q (q (q (w 0x2c00480050102 0xf1c22a8022801f 0x1b2c42b81a70996 0x1e7c387885d1046) (w 0x218c0008473020a 0x130200ec86110b6 0x2ce45bc83711b66 0x8d443284e516a6)) (q (w 0x6c1a182c11542 0x1eb4399868d003a 0x218441e8f0711a2 0x14000800f10d2) (w 0x3e00580070012 0x23a200ec09b0995 0x20ec460846b002a 0x5678386e91196))) (q (q (w 0x7e34480010055 0x7407b80fd002a 0x37dc1aa8293052e 0x1ba4012801b0026) (w 0x3c3ce86891e0e 0x2600380090016 0x53410a803d0995 0xe456386d1011a)) (q (w 0x208c42e886b10b6 0x4005800f0012 0x205a004c0070006 0x125400b8a910566) (w 0x1a2407180dd0036 0x201c000810f0f3a 0x195c132400b903e 0xa04149874b06fe))))) (q (q (q (q (w 0x3c1c6fc82090422 0x646fb8de3106e 0x201c40988031042 0x3e0028819103e) (w 0x26c4337862306e1 0x7a009c0011b4e 0x4c40b82110baa 0xcb434480e30036)) (q (w 0x1e741488293052e 0x2c0878df71bc6 0x24403881f001e 0x2012003c243000e) (w 0x8d45bc818b0a72 0x71c00340098052 0x3400480028017 0x1400380011dc2))) (q (q (w 0x181c22186028007 0x27b44ee8703044a 0x11a4670852700b6 0x42708ee10086) (w 0x3afc0058003038a 0x192004c007000a 0x149c123841d065a 0x311440d400d9d9e)) (q (w 0x3b9c0ab8211001a 0x3b840b280090a72 0x1a240e28ebf0002 0xc3cf89890f3a) (w 0x1400385490016 0x82404a800c8013 0x104c199857b13da 0x107458282d919c2)))) (q (q (q (w 0x10c2348d010cd2 0x18e42708ee10a9e 0x714783876b1006 0x26243ce86891d7e) (w 0x2469480050f3e 0x2c00385490006 0x92c008821a801f 0x3476781450c16)) (q (w 0x26243ce86891d7e 0x1400384df0f3e 0x1f40a8400d8422 0x373c212847706fa) (w 0x3a0c0bc83c7008e 0x3b840bd8ebf1dc6 0x1a2441b89bd1006 0x1c3c3ce87491336))) (q (q (w 0x3a6400284df0f3e 0x460018d29000e 0x344400884931415 0xb14108800d1036) (w 0x3a6400785391dce 0x7143ce87490012 0x2c40188130006 0x152400284e10002)) (q (w 0xb640c14003800e 0x5ec23483450aee 0x1ba440988031dc2 0x24dc3da86071e0e) (w 0x1484005849b000a 0xcc00384df0006 0x126c77087b50c0e 0x1c26f80030a42))))))) (q (q (q (w 0xa742bb81868013 0x204c40184691a02 0x3626f849b126e 0xae4125810307c9) (w 0x37140e882f9016e 0x1e7434480010412 0xeb43338036801f 0x342e789371026)) (q (w 0x7143da8615001e 0x2c401849b0012 0x3afc2a480030a42 0x3600384df000a) (w 0x4b417a86ab05f1 0x1854007800d0422 0x1e7c3da86891312 0x126c00481c50f3a))) (q (w 0x148400588031026 0x137c00085490006 0x90c00280071d7e 0x4a2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h28 h29 h32 h40 h48 h55 h59 h61 h95 h97 h102 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3960,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z912 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z318,(R Z4063 u29 29),Z318,Z318⟩,(R u23 Z1130 23),(R Z2196 u59 59),Z3324⟩,⟨Z531,Z1370,Z2365,Z3641⟩,⟨Z697,Z1766,Z2679,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z964 u87 87),Z2074,Z2995⟩,⟨⟨Z380,Z4109,Z380,Z380⟩,(R u32 Z1197 32),(R u48 Z2235 48),Z3439⟩,⟨Z559,Z1479,(R u48 (R u40 Z2440 40) 48),Z3722⟩,⟨Z726,(R Z1796 u97 97),(R Z2723 u55 55),Z3885⟩⟩,⟨⟨⟨Z186,Z4008,Z186,Z186⟩,(R u82 Z1011 82),Z2106,(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4127,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1271,(R Z2274 u112 112),Z3498⟩,⟨Z616,Z1536,(R u34 (R u18 Z2557 18) 34),Z3771⟩,⟨(R u48 Z784 48),Z1854,Z2781,Z3917⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z498,Z4153,Z498,Z498⟩,(R u82 Z1323 82),(R Z2327 u125 125),Z3578⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3810⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1906 34) 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3965 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z922 23),(R u48 (R u40 Z2019 40) 48),Z2966⟩,⟨⟨Z328,Z4083,Z328,Z328⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3333⟩,⟨Z541,(R Z1391 u123 123),(R (R Z2379 u102 102) u112 112),Z3661⟩,⟨Z706,Z1777,Z2690,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3986 u29 29),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z971 18),Z2083,Z3003⟩,⟨⟨(R Z402 u104 104),Z4113,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1227,(R u48 Z2241 48),Z3460⟩,⟨(R Z588 u28 28),Z1490,(R u48 (R u40 Z2453 40) 48),Z3738⟩,⟨(R Z749 u31 31),(R u34 Z1802 34),Z2733,Z3897⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4012,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1027 23),(R Z2114 u97 97),Z3113⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,(R Z2297 u61 61),Z3536⟩,⟨Z620,(R Z1548 u96 96),(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨(R u32 Z789 32),Z1867,(R Z2802 u102 102),Z3921⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4048,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1094 18),(R u98 Z2158 98),Z3223⟩,⟨⟨Z513,Z4157,Z513,Z513⟩,(R u82 Z1331 82),(R u48 Z2331 48),Z3614⟩,⟨Z657,(R u34 (R Z1729 u2 2) 34),Z2647,Z3823⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),Z2921,Z3944⟩⟩⟩,⟨⟨⟨⟨Z88,Z3971,Z88,Z88⟩,(R u23 Z935 23),(R u48 (R u40 Z2026 40) 48),Z2972⟩,⟨⟨Z335,Z4097,Z335,Z335⟩,Z1182,(R (R Z2221 u111 111) u123 123),Z3341⟩,⟨Z545,Z1429,(R u63 (R u48 Z2390 48) 63),Z3686⟩,⟨Z716,Z1781,Z2696,Z3873⟩⟩,⟨⟨⟨Z139,Z3995,Z139,Z139⟩,(R u82 Z997 82),Z2091,Z3013⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,Z1239,Z2257,Z3465⟩,⟨Z597,(R u32 Z1513 32),Z2511,Z3756⟩,⟨(R u95 Z758 95),(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4016,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1058,(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,Z1288,Z2307,Z3543⟩,⟨(R Z639 u29 29),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2598,Z3793⟩,⟨(R u48 Z795 48),Z1875,Z2872,Z3929⟩⟩,⟨⟨⟨Z300,(R Z4054 u29 29),Z300,Z300⟩,(R u82 Z1108 82),Z2166,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z519,Z4161,Z519,Z519⟩,Z1341,(R u48 Z2341 48),Z3618⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102),Z2655,Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 Z1965 40),(R (R Z2934 u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,Z951,Z2064,Z2990⟩,⟨⟨(R Z349 u87 87),Z4104,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u23 Z1189 23),(R u48 Z2228 48),Z3424⟩,⟨Z551,(R Z1441 u96 96),(R u63 Z2398 63),Z3704⟩,⟨Z721,Z1791,Z2706,Z3881⟩⟩,⟨⟨⟨Z175,Z4004,Z175,Z175⟩,(R u82 Z1007 82),Z2097,Z3071⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1260 u29 29),Z2269,Z3491⟩,⟨Z612,Z1532,(R Z2537 u97 97),Z3762⟩,⟨Z778,(R u98 Z1840 98),Z2755,Z3913⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4039,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1072 u87 87),(R u34 Z2134 34),Z3196⟩,⟨⟨Z489,Z4148,Z489,Z489⟩,(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨Z647,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨Z808,Z1898,Z2898,Z3934⟩⟩,⟨⟨⟨(R u23 Z314 23),(R Z4059 u29 29),(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1119 82),Z2179,Z3318⟩,⟨⟨Z525,Z4165,Z525,Z525⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u48 Z2345 48),Z3633⟩,⟨Z670,Z1754,Z2670,Z3837⟩,⟨(R u82 Z906 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2947,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3961,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z914 82),(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u23 Z319 23),(R Z4064 u29 29),(R u23 Z319 23),(R u23 Z319 23)⟩,(R u23 Z1132 23),Z2198,Z3325⟩,⟨Z532,(R u95 Z1372 95),Z2374,Z3642⟩,⟨Z701,Z1768,Z2680,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z965 u87 87),Z2076,Z2997⟩,⟨⟨Z382,Z4110,Z382,Z382⟩,(R u32 Z1199 32),(R u48 Z2236 48),Z3445⟩,⟨Z560,(R u95 Z1484 95),(R u48 (R u40 Z2446 40) 48),Z3724⟩,⟨Z735,Z1799,(R (R Z2724 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4009,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1012 82),Z2109,(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4129,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1274,(R Z2275 u112 112),Z3517⟩,⟨Z617,Z1545,(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨(R u32 Z785 32),Z1855,Z2783,Z3918⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4045,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R u98 Z2152 98),Z3220⟩,⟨⟨(R Z509 u66 66),Z4154,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨Z653,(R u34 Z1719 34),(R Z2644 u123 123),Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),(R (R Z2911 u104 104) u128 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3967,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z924 23),(R u48 (R u40 Z2020 40) 48),Z2968⟩,⟨⟨Z330,Z4091,Z330,Z330⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2218 u111 111),Z3335⟩,⟨Z542,Z1423,(R (R Z2381 u102 102) u112 112),Z3670⟩,⟨Z711,Z1778,Z2691,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z974 18),Z2086,Z3004⟩,⟨⟨(R Z403 u104 104),Z4114,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1229 u87 87) u96 96),(R u48 Z2242 48),Z3462⟩,⟨(R Z590 u28 28),(R Z1498 u125 125),(R (R u48 Z2458 48) u64 64),Z3739⟩,⟨(R Z750 u31 31),(R u40 (R u34 Z1810 34) 40),Z2736,Z3899⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4013,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1039 23),(R Z2115 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1283,(R Z2299 u61 61),Z3539⟩,⟨Z622,(R u127 (R u95 Z1592 95) 127),(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨(R u48 Z790 48),Z1868,(R Z2804 u102 102),Z3923⟩⟩,⟨⟨⟨Z275,Z4049,Z275,Z275⟩,(R u18 Z1095 18),(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z515,Z4158,Z515,Z515⟩,(R u82 Z1332 82),(R u48 Z2332 48),Z3615⟩,⟨Z658,(R u98 Z1736 98),Z2652,Z3826⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,Z2922,(R Z3945 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3973,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z936 23),(R u48 (R u40 Z2028 40) 48),Z2977⟩,⟨⟨Z341,Z4099,Z341,Z341⟩,(R u32 (R u23 Z1184 23) 32),(R (R Z2222 u111 111) u123 123),Z3372⟩,⟨Z546,Z1430,(R u63 (R u48 Z2392 48) 63),Z3691⟩,⟨Z718,Z1782,Z2697,Z3874⟩⟩,⟨⟨⟨Z172,Z3996,Z172,Z172⟩,(R u82 Z998 82),Z2093,Z3015⟩,⟨⟨(R u1 Z411 1),Z4119,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1245,Z2258,Z3467⟩,⟨Z599,(R u32 Z1515 32),Z2512,Z3758⟩,⟨(R u95 Z767 95),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4034 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1059,(R u34 Z2125 34),(R Z3123 u128 128)⟩,⟨⟨Z478,Z4145,Z478,Z478⟩,(R u18 Z1293 18),Z2309,Z3553⟩,⟨(R Z643 u29 29),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2604,Z3794⟩,⟨(R u48 (R u32 Z796 32) 48),Z1892,(R u40 Z2875 40),Z3930⟩⟩,⟨⟨⟨(R u23 Z306 23),(R Z4055 u29 29),(R u23 Z306 23),(R u23 Z306 23)⟩,(R u82 Z1109 82),Z2170,(R Z3229 u128 128)⟩,⟨⟨Z520,Z4162,Z520,Z520⟩,Z1355,(R u48 Z2342 48),Z3619⟩,⟨Z664,Z1746,Z2656,Z3831⟩,⟨(R u82 Z901 82),Z1971,(R (R Z2935 u59 59) u61 61),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,Z952,Z2065,Z2991⟩,⟨⟨(R Z350 u87 87),Z4106,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u32 (R u23 Z1190 23) 32),(R u48 Z2229 48),Z3432⟩,⟨Z554,(R Z1442 u96 96),(R u63 Z2399 63),Z3706⟩,⟨Z722,Z1792,Z2719,Z3882⟩⟩,⟨⟨⟨Z176,Z4005,Z176,Z176⟩,(R u82 Z1008 82),Z2100,Z3085⟩,⟨⟨(R u1 Z423 1),Z4123,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1265,(R Z2270 u112 112),Z3493⟩,⟨Z613,Z1533,(R Z2538 u97 97),Z3763⟩,⟨(R u32 Z780 32),(R u98 Z1841 98),Z2762,Z3914⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4040,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u34 Z2135 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z491,Z4149,Z491,Z491⟩,(R u82 Z1316 82),(R Z2324 u111 111),Z3574⟩,⟨Z648,(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨Z814,(R (R Z1900 u97 97) u102 102),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨Z315,(R Z4060 u29 29),Z315,Z315⟩,(R u82 Z1120 82),(R Z2191 u59 59),Z3319⟩,⟨⟨Z528,Z4166,Z528,Z528⟩,(R (R Z1367 u31 31) u59 59),Z2354,Z3635⟩,⟨Z671,Z1763,Z2671,Z3840⟩,⟨(R u82 Z907 82),(R (R Z2006 u104 104) u111 111),Z2948,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3962,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R Z916 u66 66) 82),(R u48 (R u40 Z2013 40) 48),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u23 Z320 23),Z4079,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u23 Z1135 23),Z2200,Z3327⟩,⟨Z536,(R u95 Z1379 95),(R (R Z2376 u102 102) u112 112),Z3644⟩,⟨Z702,Z1769,Z2681,Z3859⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z966 u87 87),Z2077,Z2998⟩,⟨⟨Z400,Z4111,Z400,Z400⟩,(R u32 Z1200 32),Z2239,Z3452⟩,⟨Z564,(R u95 Z1485 95),(R u48 Z2448 48),Z3733⟩,⟨(R Z747 u31 31),(R u40 (R u34 Z1800 34) 40),(R (R Z2726 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4010,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1021,(R Z2111 u97 97),Z3111⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1277,Z2276,Z3521⟩,⟨Z618,Z1546,(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨(R u48 Z786 48),Z1860,Z2788,Z3919⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1088 18),(R u98 Z2154 98),Z3221⟩,⟨⟨(R Z510 u66 66),Z4155,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),Z2329,Z3602⟩,⟨Z654,(R u34 Z1724 34),(R (R Z2645 u119 119) u123 123),Z3816⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1916 34) 40),Z2912,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u40 Z2021 40),Z2969⟩,⟨⟨Z331,Z4093,Z331,Z331⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3337⟩,⟨Z543,Z1424,(R u63 (R u48 Z2385 48) 63),Z3680⟩,⟨Z712,Z1779,Z2692,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3993,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z982 18),Z2088,Z3007⟩,⟨⟨(R Z404 u104 104),Z4116,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1230 u87 87) u96 96),Z2252,Z3463⟩,⟨Z593,Z1500,Z2488,Z3741⟩,⟨(R u95 Z753 95),(R u40 (R u34 Z1811 34) 40),Z2745,Z3901⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4014,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1048 u29 29),Z2117,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1285,(R Z2300 u61 61),Z3540⟩,⟨Z631,(R u127 (R u95 Z1595 95) 127),(R u98 (R u82 Z2587 82) 98),Z3791⟩,⟨(R u48 (R u32 Z793 32) 48),Z1872,(R Z2805 u102 102),(R Z3924 u29 29)⟩⟩,⟨⟨⟨Z287,(R Z4051 u29 29),Z287,Z287⟩,(R u82 Z1103 82),(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z517,Z4159,Z517,Z517⟩,(R u82 Z1334 82),(R u48 Z2333 48),Z3616⟩,⟨Z659,(R u98 Z1737 98),Z2653,Z3827⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z1959 40),Z2932,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3974,(R u1 Z99 1),(R u1 Z99 1)⟩,Z937,(R u48 (R u40 Z2031 40) 48),Z2978⟩,⟨⟨Z344,Z4101,Z344,Z344⟩,(R u23 Z1186 23),Z2223,Z3384⟩,⟨Z547,Z1436,(R u63 Z2394 63),Z3697⟩,⟨Z719,Z1789,Z2699,Z3875⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,(R u82 Z999 82),Z2094,Z3016⟩,⟨⟨(R u1 Z417 1),Z4120,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1251,Z2259,Z3488⟩,⟨Z606,(R u32 Z1516 32),Z2513,Z3759⟩,⟨(R Z772 u111 111),(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4036,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,(R u34 Z2128 34),Z3177⟩,⟨⟨(R Z483 u2 2),Z4146,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1297 18),Z2311,Z3559⟩,⟨Z645,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨(R u48 (R u32 Z797 32) 48),Z1893,(R u40 Z2878 40),Z3932⟩⟩,⟨⟨⟨(R u23 Z308 23),(R Z4057 u29 29),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1113 82),Z2172,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z522,Z4163,Z522,Z522⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u48 Z2343 48),Z3620⟩,⟨Z665,Z1751,Z2664,Z3832⟩,⟨(R u82 Z902 82),(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,Z953,Z2067,Z2992⟩,⟨⟨(R Z352 u87 87),Z4107,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u32 (R u23 Z1191 23) 32),(R u48 Z2230 48),Z3434⟩,⟨Z556,(R u95 Z1474 95),(R u63 Z2401 63),Z3716⟩,⟨Z723,(R Z1794 u97 97),(R (R Z2721 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,(R u82 Z1009 82),Z2102,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4125,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1267,(R Z2271 u112 112),Z3495⟩,⟨Z614,Z1534,(R Z2539 u97 97),Z3764⟩,⟨(R u48 Z781 48),(R Z1850 u104 104),Z2776,Z3915⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4042,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u98 Z2145 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z492,Z4150,Z492,Z492⟩,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨Z650,(R u34 (R u1 Z1666 1) 34),Z2623,Z3806⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z1901 u97 97) u102 102),(R (R Z2907 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R u23 Z316 23),(R Z4061 u29 29),(R u23 Z316 23),(R u23 Z316 23)⟩,(R u82 Z1121 82),(R Z2193 u59 59),Z3321⟩,⟨⟨Z529,Z4167,Z529,Z529⟩,(R u95 Z1368 95),Z2361,Z3637⟩,⟨Z690,Z1764,Z2673,Z3848⟩,⟨(R u82 Z909 82),(R (R Z2007 u104 104) u119 119),Z2958,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,(R u48 (R u40 Z2016 40) 48),Z2965⟩,⟨⟨Z322,Z4081,Z322,Z322⟩,(R u23 Z1141 23),Z2211,Z3328⟩,⟨Z539,(R u95 Z1384 95),(R (R Z2377 u102 102) u112 112),Z3651⟩,⟨Z704,Z1770,Z2682,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3985 u29 29),(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,Z2080,Z3001⟩,⟨⟨(R Z401 u104 104),Z4112,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1224,(R u48 Z2240 48),Z3456⟩,⟨Z565,(R u95 Z1487 95),(R u48 (R u40 Z2450 40) 48),Z3735⟩,⟨(R Z748 u31 31),(R u34 Z1801 34),Z2732,Z3896⟩⟩,⟨⟨⟨Z194,Z4011,Z194,Z194⟩,Z1023,(R Z2112 u97 97),Z3112⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1280,Z2283,Z3524⟩,⟨Z619,(R Z1547 u96 96),(R u98 (R u82 Z2577 82) 98),Z3784⟩,⟨(R u48 (R u32 Z787 32) 48),Z1866,Z2794,Z3920⟩⟩,⟨⟨⟨Z244,Z4047,Z244,Z244⟩,(R u18 Z1089 18),(R u98 Z2157 98),Z3222⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,(R u82 Z1329 82),(R u48 Z2330 48),Z3613⟩,⟨Z656,(R u34 Z1726 34),(R (R Z2646 u119 119) u123 123),Z3817⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1917 34) 40),Z2920,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3970,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z934 23),(R u48 (R u40 Z2025 40) 48),Z2971⟩,⟨⟨Z333,Z4095,Z333,Z333⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2220 u123 123),Z3339⟩,⟨Z544,Z1428,(R u63 (R u48 Z2388 48) 63),Z3684⟩,⟨Z715,Z1780,Z2693,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3994,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z983 18),Z2089,Z3010⟩,⟨⟨(R Z405 u104 104),Z4117,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1235,Z2253,Z3464⟩,⟨Z594,(R u32 Z1512 32),Z2499,Z3745⟩,⟨(R u95 Z756 95),(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),(R Z3902 u29 29)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4015,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,(R u34 Z2119 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1286,(R Z2302 u61 61),Z3542⟩,⟨Z633,(R u127 (R u95 Z1598 95) 127),Z2594,Z3792⟩,⟨(R u32 Z794 32),Z1874,Z2859,Z3928⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R Z4053 u29 29),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,(R u82 Z1107 82),(R u98 Z2163 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z518,Z4160,Z518,Z518⟩,Z1337,Z2339,Z3617⟩,⟨Z660,(R u98 Z1742 98),Z2654,Z3829⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 Z1962 40),(R (R Z2933 u59 59) u61 61),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,(R u40 Z2034 40),Z2989⟩,⟨⟨(R Z347 u87 87),Z4103,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u32 (R u23 Z1187 23) 32),(R u48 Z2224 48),Z3417⟩,⟨Z548,Z1440,(R u63 Z2396 63),Z3703⟩,⟨Z720,Z1790,Z2700,Z3880⟩⟩,⟨⟨⟨Z174,Z3998,Z174,Z174⟩,(R u82 Z1000 82),Z2096,Z3017⟩,⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1256 u29 29),Z2265,Z3489⟩,⟨Z609,(R Z1525 u29 29),Z2525,Z3760⟩,⟨Z777,(R u98 Z1839 98),Z2753,Z3912⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4038,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1070 u87 87),(R u34 Z2131 34),Z3195⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R u18 Z1305 18),Z2320,Z3560⟩,⟨Z646,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨Z805,Z1894,(R (R Z2881 u55 55) u64 64),Z3933⟩⟩,⟨⟨⟨(R u23 Z310 23),(R Z4058 u29 29),(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1115 82),Z2174,Z3317⟩,⟨⟨Z524,Z4164,Z524,Z524⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u48 Z2344 48),Z3632⟩,⟨Z666,Z1752,Z2665,Z3835⟩,⟨(R u82 Z903 82),Z1997,Z2946,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3979,(R u65 Z115 65),(R u65 Z115 65)⟩,Z963,Z2070,Z2994⟩,⟨⟨Z353,Z4108,Z353,Z353⟩,(R u23 Z1192 23),Z2233,Z3437⟩,⟨Z558,(R u95 Z1476 95),(R u63 Z2402 63),Z3719⟩,⟨Z724,(R Z1795 u97 97),(R (R Z2722 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z185,Z4007,Z185,Z185⟩,(R u82 Z1010 82),Z2103,(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4126,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1268,(R Z2272 u112 112),Z3496⟩,⟨Z615,Z1535,(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨(R u32 Z783 32),Z1852,Z2779,Z3916⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4043,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z497,Z4151,Z497,Z497⟩,(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3577⟩,⟨Z651,(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3809⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z1903 u97 97) u102 102),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3937⟩⟩,⟨⟨⟨(R u23 Z317 23),(R Z4062 u29 29),(R u23 Z317 23),(R u23 Z317 23)⟩,Z1126,(R Z2195 u59 59),Z3323⟩,⟨Z530,Z1369,Z2362,Z3639⟩,⟨Z695,Z1765,Z2678,Z3849⟩,⟨(R u82 Z910 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
