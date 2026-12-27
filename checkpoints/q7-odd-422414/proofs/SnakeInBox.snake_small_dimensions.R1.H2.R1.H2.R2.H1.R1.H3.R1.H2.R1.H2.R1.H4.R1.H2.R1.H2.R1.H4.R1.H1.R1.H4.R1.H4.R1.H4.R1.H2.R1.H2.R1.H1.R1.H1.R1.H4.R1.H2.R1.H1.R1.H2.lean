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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 6912532487) (lf 12617996333166656798742) (lf 3506479)) (node (lf 87420906365067) (lf 401425) (lf 6376054815) (lf 3359083)) (node (lf 87421443301511) (lf 12550758555) (lf 129758144315562) (lf 136349643374616)) (node (lf 121508719730837) (lf 14698504331) (lf 136905641238713) (lf 1523779))) (node (node (lf 11208302727) (lf 11342766217) (lf 5973401625) (lf 3506497)) (node (lf 720655664502898824) (lf 133603213615283) (lf 827491) (lf 3309941)) (node (lf 10330573015638421454856) (lf 1135011022429913260) (lf 16175177901) (lf 10940039198)) (node (lf 10805829787) (lf 5302214671) (lf 139104597410012) (lf 16107044931))) (node (node (lf 2885902347) (lf 129205167022219) (lf 12765570287955625000986) (lf 3162451)) (node (lf 12013723795) (lf 16443154611) (lf 127008761233574) (lf 3473791)) (node (lf 10404098780955983101962) (lf 47834058006599) (lf 1666395641519816754) (lf 1523747)) (node (lf 2214797329) (lf 925713) (lf 3514795) (lf 131955757547606))) (node (node (lf 11610988683) (lf 11879686285) (lf 8389369941) (lf 3440993)) (node (lf 17044108140551) (lf 101717107974297) (lf 131957033582760) (lf 136349106503696)) (node (lf 120409073868947) (lf 598087) (lf 68727597867093) (lf 16643981347)) (node (lf 1466531) (lf 133055538446547) (lf 3440927) (lf 128658296356966)))) (node (node (node (lf 1204363) (lf 127005875314855) (lf 118211661586583) (lf 3309875)) (node (lf 113810124972175) (lf 7583703081) (lf 761889) (lf 3178861)) (node (lf 118207768879239) (lf 8389107765) (lf 68727060930667) (lf 100066027552796)) (node (lf 8117414157133615939732) (lf 129206509461643) (lf 136905573990584) (lf 1523813))) (node (node (lf 13355835527) (lf 15637815465) (lf 5973385241) (lf 3227973)) (node (lf 792721505079361672) (lf 133603213598867) (lf 1892455) (lf 3449251)) (node (lf 119307280490633) (lf 12483739806) (lf 7584161841) (lf 113260301500446)) (node (lf 1318945) (lf 113813078204559) (lf 3129438) (lf 119860592590926))) (node (node (lf 11476770955) (lf 3288703019) (lf 121510733373595) (lf 3359063)) (node (lf 14161436819) (lf 12685058197) (lf 62129454243881) (lf 85771570872336)) (node (lf 102815008792731) (lf 56630151012359) (lf 134706483716275) (lf 14362001443)) (node (lf 88521357631633) (lf 63227623530515) (lf 3211535) (lf 14630559834))) (node (node (lf 1171471) (lf 8707709976289488486540) (lf 14832853149) (lf 3162467)) (node (lf 47832447000599) (lf 136901614297241) (lf 59930565173323) (lf 10200834072)) (node (lf 8043618172539877081226) (lf 860233) (lf 136905641320629) (lf 12483739702)) (node (lf 1417379) (lf 5973385299) (lf 3178789) (lf 138553901154406)))) (node (node (node (lf 1105927) (lf 1035920284480454790) (lf 972895731106496662) (lf 3506487)) (node (lf 927820697673220230) (lf 131953275011240) (lf 63229100089443) (lf 3285391)) (node (lf 118208171532423) (lf 103916399665309) (lf 139104396091627) (lf 119857237147676)) (node (lf 1302559) (lf 1941707) (lf 68727329366077) (lf 16241868914))) (node (node (lf 84122371432583) (lf 8560118009301034123400) (lf 136903762043033) (lf 3211591)) (node (lf 3422740499) (lf 8929061900174174208146) (lf 1612345848116297766) (lf 3375485)) (node (lf 7969822190145161576584) (lf 21475229728) (lf 132506990739632) (lf 126454441230366)) (node (lf 2214846489) (lf 13893189774) (lf 3227907) (lf 131955220676686))) (node (node (lf 11476885643) (lf 3288702989) (lf 120960977617050) (lf 3359067)) (node (lf 86321931657363) (lf 30239992635415) (lf 66528037642281) (lf 12483428368)) (node (lf 102814874558603) (lf 98531217821732469624815622) (lf 134156727894194) (lf 15435874339)) (node (lf 88521290514576) (lf 63228026183699) (lf 3424537) (lf 136354072559706))) (node (node (lf 2080497675) (lf 2886000655) (lf 778331) (lf 3359079)) (node (lf 30238650327047) (lf 1116994424628740264) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 85837127663781805736230924) (lf 50033081278475) (lf 138554908754100) (lf 119858981978166)) (node (lf 1482925) (lf 7852466261) (lf 3309861) (lf 133057014022256)))) (node (node (node (lf 4764852231) (lf 3288670217) (lf 5973401685) (lf 3375425)) (node (lf 97316511015053) (lf 63225610002451) (lf 133606435250403) (lf 3482023)) (node (lf 7895918115861830975622) (lf 139100906021021) (lf 139104127639725) (lf 133051376877596)) (node (lf 10551960966121102983190) (lf 1941645) (lf 1711436585662906428) (lf 14362001475))) (node (node (lf 1138699) (lf 10994736873683535806474) (lf 1794139) (lf 3359055)) (node (lf 5570453523) (lf 4094074901) (lf 127558852821190) (lf 3359103)) (node (lf 17044376608779) (lf 811075) (lf 1990771) (lf 136350046027806)) (node (lf 270367) (lf 925775) (lf 3326211) (lf 119861129461846))) (node (node (lf 1206988890464952330) (lf 11879686315) (lf 6241869909) (lf 3539291)) (node (lf 98966516703378) (lf 1396146124410372118) (lf 136905372803303) (lf 126453501706256)) (node (lf 120407194820755) (lf 127008023044231) (lf 68727597867123) (lf 16107044899)) (node (lf 417827) (lf 133605361377491) (lf 3391773) (lf 16107044965))) (node (node (lf 43432789794823) (lf 166029074677774) (lf 6376087639) (lf 3178857)) (node (lf 84023517438318590189256710) (lf 103916399648939) (lf 130307900137643) (lf 126454038577176)) (node (lf 121506572230805) (lf 14698537163) (lf 206716307144808) (lf 131953610063926)) (node (lf 6912548903) (lf 48934106587159) (lf 3309867) (lf 138554706460786))))) (node (node (node (node (lf 1138823) (lf 56628540137479) (lf 12617996332616565440534) (lf 3522863)) (node (lf 113809185431691) (lf 925745) (lf 6375989279) (lf 3391851)) (node (lf 100615985504407) (lf 846779546229620890) (lf 1062978719843958954) (lf 138548666662936)) (node (lf 121508719730829) (lf 15772246155) (lf 136905641107641) (lf 13825949774))) (node (node (lf 13355786375) (lf 15637749927) (lf 66526426882121) (lf 3522881)) (node (lf 792713258540826760) (lf 133602810945683) (lf 860261) (lf 3252619)) (node (lf 101715094462613) (lf 1532087) (lf 1135039063399415980) (lf 100066161770526)) (node (lf 10805829775) (lf 5302181903) (lf 139104597409980) (lf 16241279043))) (node (node (lf 5033385995) (lf 837764100167843978) (lf 12765570287955624935450) (lf 3277139)) (node (lf 14161207443) (lf 12685090997) (lf 1908841) (lf 3506559)) (node (lf 10404368996933625331722) (lf 56630687899719) (lf 1666395641519685682) (lf 1523875)) (node (lf 2214797329) (lf 1513271052682723344) (lf 3547567) (lf 133055269191766))) (node (node (lf 95118293082253) (lf 15906250925) (lf 6241820701) (lf 3490145)) (node (lf 30238650343447) (lf 136901614297269) (lf 136355080093864) (lf 138548129792016)) (node (lf 120409073868939) (lf 5973286983) (lf 68727597867061) (lf 16644333688)) (node (lf 1859747) (lf 119861130453138) (lf 3473695) (lf 131956831289446)))) (node (node (node (lf 1335435) (lf 127004935774343) (lf 118761685926086) (lf 3359031)) (node (lf 113810124955787) (lf 132503030833297) (lf 729121) (lf 3244397)) (node (lf 118209782161559) (lf 8389107757) (lf 68726792478765) (lf 12483526684)) (node (lf 8117414157133615939724) (lf 129207314768011) (lf 136904768684216) (lf 15436562534))) (node (node (lf 11208417415) (lf 12416524425) (lf 8120901705) (lf 3260741)) (node (lf 1204243) (lf 6863008549520194945170) (lf 57731273482279) (lf 3539321)) (node (lf 6789122479188201341064) (lf 21475328048) (lf 1657386792527921200) (lf 117658348077086)) (node (lf 18144022470681) (lf 13893189830) (lf 3162371) (lf 13825253454))) (node (node (lf 10403045515) (lf 4094009387) (lf 120410684874907) (lf 3424599)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 66527500755017) (lf 86871082516496)) (node (lf 120407194837147) (lf 56630687883271) (lf 134706483585203) (lf 14362632278)) (node (lf 88521357598865) (lf 63228026216531) (lf 3277077) (lf 126458467762266))) (node (node (lf 2080514063) (lf 3288686631) (lf 139103053766813) (lf 3260771)) (node (lf 30238650327059) (lf 136901614280857) (lf 59930564976683) (lf 10939990040)) (node (lf 1286173) (lf 7047159881) (lf 139104664576181) (lf 12214362166)) (node (lf 1482915) (lf 6241820755) (lf 3195173) (lf 131957099724906)))) (node (node (node (lf 1006706695) (lf 1384489) (lf 118761685827734) (lf 3522871)) (node (lf 927828394254614662) (lf 1466419) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 118209782210711) (lf 139100906021045) (lf 16175177963) (lf 126454307012636)) (node (lf 18144022454295) (lf 1663117) (lf 68727329235005) (lf 16644522104))) (node (node (lf 92919001325703) (lf 1400875) (lf 16644776150) (lf 3342663)) (node (lf 5570224147) (lf 1482805) (lf 1612345848116068390) (lf 3391869)) (node (lf 7969822190145161560200) (lf 581699) (lf 16175169712) (lf 128653464518686)) (node (lf 2214846489) (lf 13893157006) (lf 3260675) (lf 133054732320846))) (node (node (lf 13624369291) (lf 7315267629) (lf 120960977551514) (lf 3391835)) (node (lf 99516339626131) (lf 170427993702438) (lf 108807456308923179341512744) (lf 113259361976336)) (node (lf 120407060603019) (lf 127008023109831) (lf 134156727763122) (lf 15436374118)) (node (lf 88521290481808) (lf 102157552558725185994768402) (lf 3490073) (lf 138553095848026))) (node (node (lf 43432789794827) (lf 166029477363750) (lf 778327) (lf 3424615)) (node (lf 47830836371463) (lf 12685107379) (lf 1630362445917274154) (lf 117657945423896)) (node (lf 121506840682651) (lf 58829174300683) (lf 138555110105268) (lf 12214640694)) (node (lf 98967590600866) (lf 7852499029) (lf 3326245) (lf 136355548954736)))) (node (node (node (lf 4764917767) (lf 7046832169) (lf 66526426882133) (lf 3408193)) (node (lf 97316511015049) (lf 11289650596080848748562) (lf 128658297348258) (lf 3506545)) (node (lf 7896026205551422750854) (lf 139100905971869) (lf 15906726061) (lf 136349911810076)) (node (lf 10551960966121102983182) (lf 129757137682572) (lf 1711436585126035516) (lf 14630469699))) (node (node (lf 1812062219) (lf 102815948431499) (lf 51133398278219) (lf 3457359)) (node (lf 10403094675) (lf 7852236853) (lf 127558852821158) (lf 3383707)) (node (lf 50029859676187) (lf 827477) (lf 64329148424243) (lf 138549069316126)) (node (lf 2214830105) (lf 647185) (lf 3350935) (lf 14362124374))) (node (node (lf 86321394720907) (lf 12684992683) (lf 8389369947) (lf 3318163)) (node (lf 1237015) (lf 12416639155) (lf 132506789404841) (lf 128652524994576)) (node (lf 102815008776331) (lf 117661570228358) (lf 66528306159669) (lf 16107462768)) (node (lf 811043) (lf 120410953375891) (lf 3490077) (lf 16241279077))) (node (node (lf 5301723143) (lf 1450033) (lf 6376087631) (lf 3211625)) (node (lf 87421443301523) (lf 103916399648923) (lf 129207851638955) (lf 128653061865496)) (node (lf 103914386186381) (lf 15772278987) (lf 206716307144792) (lf 133053121708086)) (node (lf 56628540153895) (lf 48934106488855) (lf 3359023) (lf 138555109113976))))) (node (node (node (node (lf 1204359) (lf 88859811120682653817520134) (lf 119311441748167) (lf 3162419)) (node (lf 87420906365063) (lf 7583703085) (lf 761945) (lf 3457387)) (node (lf 118208171548823) (lf 1548349) (lf 129207784521898) (lf 86871887822876)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 136905574121688) (lf 14362820694))) (node (node (lf 10134610055) (lf 12416589993) (lf 66526426882073) (lf 3547567)) (node (lf 792721505079378060) (lf 133603213631667) (lf 893029) (lf 3375481)) (node (lf 101715631349911) (lf 1532063) (lf 1974385) (lf 12483543070)) (node (lf 10671546511) (lf 43435743043599) (lf 139104597278908) (lf 16643981379))) (node (node (lf 5033517067) (lf 1053936882281627786) (lf 12765570287405265141786) (lf 3293523)) (node (lf 12013756563) (lf 12416622741) (lf 66528037642343) (lf 3539327)) (node (lf 87421711769747) (lf 56630687948871) (lf 1666395090623021106) (lf 13825064995)) (node (lf 270361) (lf 1728595) (lf 3383707) (lf 136353804124246))) (node (node (lf 10537279629) (lf 12684992653) (lf 8389369885) (lf 3514795)) (node (lf 47830836387863) (lf 101717107875993) (lf 136355549880488) (lf 85772107743256)) (node (lf 6862900449933387776138) (lf 7047028807) (lf 112434528969722038816768052) (lf 16912449571)) (node (lf 10773348927599370633250) (lf 133055269986450) (lf 3490079) (lf 133056342933606)))) (node (node (node (lf 1335443) (lf 127005875298439) (lf 972895731106496662) (lf 3424567)) (node (lf 113810124955783) (lf 132503030800529) (lf 1585318752055656480) (lf 3309933)) (node (lf 118208171532435) (lf 8389107741) (lf 13429734148749317144620) (lf 113260167282716)) (node (lf 8117414155484147122316) (lf 1053962173398212746) (lf 2072701) (lf 15704997994))) (node (node (lf 13355901063) (lf 15637881001) (lf 5973286937) (lf 3293509)) (node (lf 1812111379) (lf 8929061901273753084066) (lf 57731273252903) (lf 3187075)) (node (lf 7969714099905612644488) (lf 21475328032) (lf 132507057856689) (lf 119857371365406)) (node (lf 2214846493) (lf 113813011087502) (lf 3187075) (lf 126457662455886))) (node (node (lf 11476787339) (lf 7315234859) (lf 120960977617098) (lf 3490135)) (node (lf 46732801187861) (lf 16443154581) (lf 66527500754985) (lf 10939924496)) (node (lf 102814874558611) (lf 98530627489893313900199942) (lf 133605898215603) (lf 14630469667)) (node (lf 88521223381137) (lf 50033618214931) (lf 3277079) (lf 131956025983066))) (node (node (lf 43432789811215) (lf 3288686607) (lf 16980353181) (lf 3309923)) (node (lf 47830836371475) (lf 136901614182553) (lf 58830516477995) (lf 100065759117336)) (node (lf 51131384569877) (lf 1663051) (lf 139104933028021) (lf 113261912113206)) (node (lf 1417385) (lf 7852433491) (lf 3227941) (lf 136355146301546)))) (node (node (node (lf 1543626759) (lf 3288670247) (lf 118211594469526) (lf 3277117)) (node (lf 1187857) (lf 63225610018867) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 118209782145159) (lf 103916399599773) (lf 132507057873069) (lf 128653330300956)) (node (lf 18144022454287) (lf 1941725) (lf 1711436585663037532) (lf 16912957564))) (node (node (lf 92919001391241) (lf 7181017131) (lf 14564376728) (lf 3162443)) (node (lf 3422773267) (lf 4094074931) (lf 1612345298024710182) (lf 3416479)) (node (lf 1269787) (lf 614467) (lf 16175136944) (lf 131951999451166)) (node (lf 2214846481) (lf 113813011087502) (lf 3285391) (lf 136353267253326))) (node (node (lf 13624500363) (lf 7315365933) (lf 120410617757850) (lf 3473755)) (node (lf 99516339658901) (lf 170427993702422) (lf 108807751456828358694338600) (lf 117657408552976)) (node (lf 120409073885339) (lf 118211393151111) (lf 133605831098546) (lf 15704342563)) (node (lf 319523) (lf 102158438002440724053245970) (lf 3522841) (lf 15435874405))) (node (node (lf 5301723147) (lf 166029477363726) (lf 778319) (lf 3457383)) (node (lf 47832447049751) (lf 12685107371) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 86322065875085) (lf 58829979607051) (lf 2039929) (lf 126456051843126)) (node (lf 1368103) (lf 1761367) (lf 3162407) (lf 138554572243056)))) (node (node (node (lf 9597689991) (lf 11879653543) (lf 5973401673) (lf 3440961)) (node (lf 97317584773263) (lf 11289920812058490978322) (lf 133056343859362) (lf 3391859)) (node (lf 1253401) (lf 139100905906333) (lf 16980517101) (lf 138548935098396)) (node (lf 10551960966121102950414) (lf 1695823) (lf 139104664527037) (lf 15435874371))) (node (node (lf 2885804043) (lf 129205167038635) (lf 51133398278171) (lf 3490127)) (node (lf 14161191059) (lf 12416622771) (lf 1044962122311188646) (lf 3408255)) (node (lf 50029859659795) (lf 1459221260487163970) (lf 63228563054643) (lf 12214255651)) (node (lf 2214830097) (lf 7583948817) (lf 3449251) (lf 126458199326806))) (node (node (lf 9731940491) (lf 15906218155) (lf 6241869853) (lf 3375457)) (node (lf 17044108140563) (lf 12416639143) (lf 136904835915945) (lf 131951059927056)) (node (lf 120407194820747) (lf 126457663250566) (lf 68727329415253) (lf 16241279011)) (node (lf 1368227) (lf 133605092909203) (lf 3359007) (lf 16643981413))) (node (node (lf 5301854223) (lf 401453) (lf 6376087583) (lf 3309929)) (node (lf 100615582834835) (lf 12550824107) (lf 129758144512202) (lf 131951596797976)) (node (lf 121506572230797) (lf 13893197963) (lf 206716307046488) (lf 136351656640566)) (node (lf 3691307015) (lf 12617996333166656897094) (lf 3440943) (lf 3691307015))))) (node (node (node (node (lf 1335431) (lf 100616656707719) (lf 119311441748119) (lf 3277107)) (node (lf 113809185431687) (lf 3288670225) (lf 6241853473) (lf 3539307)) (node (lf 100615582834823) (lf 4094074909) (lf 1941613) (lf 10940022812)) (node (lf 8117288054694580748428) (lf 120410416439435) (lf 136905574121656) (lf 14631256154))) (node (node (lf 11208351879) (lf 11879653513) (lf 8120901717) (lf 3178821)) (node (lf 792721505079378056) (lf 133602945163411) (lf 958565) (lf 3424633)) (node (lf 119307817394327) (lf 1499295) (lf 62129722695729) (lf 10603749406)) (node (lf 720663361889681550) (lf 12322848423038629232654) (lf 139104060407996) (lf 117661569302606))) (node (node (lf 9597722763) (lf 1417261) (lf 121510733439131) (lf 3342675)) (node (lf 14161240211) (lf 16443187381) (lf 62129454243913) (lf 83572547584016)) (node (lf 87421711769739) (lf 47834057990151) (lf 134706483716307) (lf 13825761358)) (node (lf 270353) (lf 50033618231379) (lf 3178765) (lf 138552827412566))) (node (node (lf 11611119757) (lf 15906349229) (lf 16980353243) (lf 3539297)) (node (lf 30238247673863) (lf 136901614297257) (lf 1925227) (lf 86871619387416)) (node (lf 8043618171440365453450) (lf 729161) (lf 139104933028083) (lf 16912769148)) (node (lf 1384611) (lf 133055538421906) (lf 3522847) (lf 136354877866086)))) (node (node (node (lf 89070240874630) (lf 819747502366670982) (lf 118761685926038) (lf 3473719)) (node (lf 711647915559436422) (lf 97318323159184) (lf 1859683) (lf 3342701)) (node (lf 118209782145171) (lf 11658900734476825231388) (lf 13429788193594314358828) (lf 117658213859356)) (node (lf 8117414157133615890572) (lf 1810635) (lf 68727329366109) (lf 16107651184))) (node (node (lf 13356032135) (lf 15637749897) (lf 8120901657) (lf 3342661)) (node (lf 1812127763) (lf 8929043885775664726162) (lf 1612345848116297798) (lf 3219847)) (node (lf 7969822190145161576596) (lf 175925887369248) (lf 16175169768) (lf 10604027934)) (node (lf 2214846493) (lf 113813011087502) (lf 3195139) (lf 128656685744206))) (node (node (lf 13624270987) (lf 4094042157) (lf 990912328639266970) (lf 3539287)) (node (lf 10182981059645284720658) (lf 1499191) (lf 66528037642313) (lf 100065222246416)) (node (lf 120407060603027) (lf 98531217785703672605851654) (lf 134156727894226) (lf 14631067738)) (node (lf 88521290514584) (lf 63227757748243) (lf 3375385) (lf 133055537627226))) (node (node (lf 5301739535) (lf 3288653839) (lf 138553297944732) (lf 3342691)) (node (lf 47832446984211) (lf 833265998702641304) (lf 1630362445917470794) (lf 12483493912)) (node (lf 85837127663781805736280076) (lf 58829979639883) (lf 136355885498548) (lf 117659958689846)) (node (lf 1482921) (lf 6241853525) (lf 3260709) (lf 138554169589866)))) (node (node (node (lf 2617368583) (lf 7046766631) (lf 1777753) (lf 3350935)) (node (lf 79724190736521) (lf 63225475784723) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 6715326495144419672198) (lf 139100906021037) (lf 16980484331) (lf 131951865233436)) (node (lf 17044242358287) (lf 1810573) (lf 1711436585663037500) (lf 13825065027))) (node (node (lf 92369178402950) (lf 7181000715) (lf 16644776088) (lf 3342667)) (node (lf 5570256915) (lf 7852171315) (lf 128108608643271) (lf 3539325)) (node (lf 17044376608787) (lf 680003) (lf 132506990739632) (lf 133051511095326)) (node (lf 2214846481) (lf 647241) (lf 3293443) (lf 138552290541646))) (node (node (lf 7453250302387237781643) (lf 7315234829) (lf 1810525) (lf 3490139)) (node (lf 98966248267922) (lf 170427993604118) (lf 108807751488355205353373736) (lf 119856431841296)) (node (lf 102815008776339) (lf 127007486173319) (lf 2007157) (lf 15704809578)) (node (lf 352291) (lf 102158438020455122562727954) (lf 3244315) (lf 15704342629))) (node (node (lf 2080497671) (lf 166029477330958) (lf 778271) (lf 3539303)) (node (lf 47832446984199) (lf 12685107355) (lf 130307900334251) (lf 10201374744)) (node (lf 103914386186389) (lf 12175328513094792527882) (lf 1693419988130267224) (lf 128655075131446)) (node (lf 3691323431) (lf 48934106587207) (lf 3162411) (lf 136355683172466)))) (node (node (node (lf 10134560903) (lf 12416524455) (lf 8120901719) (lf 3473729)) (node (lf 6493974569610265067656) (lf 133602945179827) (lf 133056612294818) (lf 3424627)) (node (lf 10330573015638421454868) (lf 851282596235411612) (lf 139104396091565) (lf 10603487262)) (node (lf 10551960965571011592206) (lf 5302214727) (lf 139104127525053) (lf 15704342595))) (node (node (lf 5033287691) (lf 129204227498123) (lf 12765570287955625001034) (lf 3244369)) (node (lf 10403111059) (lf 12685058227) (lf 127558852591782) (lf 3441023)) (node (lf 50029859659787) (lf 1630279) (lf 1666395641519816786) (lf 12215148598)) (node (lf 270365) (lf 925769) (lf 3482023) (lf 128657222615126))) (node (node (lf 10537246859) (lf 12685025453) (lf 68725718605853) (lf 3408225)) (node (lf 30238247673875) (lf 828762948696850582) (lf 136905372803241) (lf 133050571571216)) (node (lf 120409073901723) (lf 126458200121478) (lf 68727329415221) (lf 16241680498)) (node (lf 1400995) (lf 133605361344659) (lf 3408159) (lf 16912449637))) (node (node (lf 81605370651179753903570950) (lf 401449) (lf 6376054863) (lf 3342697)) (node (lf 118207768879251) (lf 12550824091) (lf 129758144512170) (lf 133051108442136)) (node (lf 121508719763613) (lf 15772377291) (lf 136905641238745) (lf 138550679928886)) (node (lf 6912663591) (lf 12617996333166656897046) (lf 3457327) (lf 6912663591))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ed23fec3d90815 0x19c23ffc7f30772 0x1aec2ee46718d76 0x664400c6190bbb) (w 0x201602683b09007 0x1862403c42f0df1 0x10bc37e48098d76 0x170c311480b8fe6)) (q (w 0x1f9a406c3310c47 0x17043104807900e 0x1a9a407c5e50662 0x204e30e88118d52) (w 0xeca40ac3310af2 0x126425c4817804a 0x206e35d85fa9033 0x1a9e35386a90cc1))) (q (q (w 0x16a240ec5dd0cb9 0x1a922e2c5c50d72 0x1aec35c481f8d76 0x208e2d4865d1043) (w 0x1b2a412c6710d49 0x17c2413c7350782 0xcf40f2862d0cb6 0x19d62df86749053)) (q (w 0x2084352482b896a 0x15e2416c5a91043 0x20242fd482f8d4a 0x207e40f860a8bf7) (w 0xeaa418c3850899 0xd4c1d54833867e 0x20de11184e4906b 0xec241cc04b0761)))) (q (q (q (w 0x170c2f3483b86f6 0x20fe04383b2907b 0xeca420c1ff04e5 0xa0c1984843804e) (w 0x1f3422e8716908b 0x212636185a8908f 0x179c2d485c30d89 0x17fc34c85e28bcf)) (q (w 0x213619f83b29097 0x2132427c0890765 0x11dc396485180d2 0xaa4007485388e2) (w 0xd4c3e5485583c2 0x1ab430248578f72 0x216615e82aa8c0b 0x162a42dc5110a5d))) (q (q (w 0x159c2a9485d8862 0x1acc35a865e90bf 0x218e3a5800e90c3 0x1884331c6650cc5) (w 0x18ee34c863a90cb 0x180431ec6650c79 0x16f62de860c8c03 0x183635986b50c35)) (q (w 0x3a433c4790e59 0x1942434c14f02a6 0x21ae32e86518d76 0x21a63a188690f0d) (w 0x5443a7c74f001d 0x21a64348155029a 0x3a436c767001d 0x5140a387438e86))))) (q (q (q (q (w 0x1afe35f85a890df 0x21c6233837908a5 0x9dc439c5bf0bfd 0x22c00748758c3e) (w 0x11d4239874b0f4e 0x182e35d860a90ef 0x184243cc2d70c32 0x21ee2f282d70b82)) (q (w 0x1784325c6a90c95 0x192635d864890fb 0x3a43fc5bd0bc1 0x1a64360473f8e7e) (w 0x9dc2ffc5a90bfe 0x170e2e186029103 0x180e3b7841f0ef9 0x1792441c6b50d65))) (q (q (w 0x16d430345c18b82 0x7ca2dac5ef053a 0x189c19e45e58e96 0x1d9e3b381f28e97) (w 0x16ee0f285bb0be5 0x1da22f9c5670b11 0x21941974885864a 0x22262398784910f)) (q (w 0x1542445c3db081d 0x1aec31c488d8ace 0x194a447c65d0c73 0xd4c1d948918d6a) (w 0x22562b385849127 0x1ef244bc63b0bc5 0x14ca44cc7c109b2 0x219c395489b8a3a)))) (q (q (q (w 0x120423e87b890cf 0xf2c3e5486790ce 0xcbc40486b8913b 0x202618686b98b52) (w 0x3a407c80f0339 0x11dc39547478e8e 0x1244399489f88e6 0x228e23b87371143)) (q (w 0x61a452c4770e41 0x148429748a788d2 0x8460ee82109153 0x22ae10e82230a69) (w 0x672361c6650d85 0x16fc34b48ad8bce 0x1a0635d8680915f 0x14d235dc3570765))) (q (q (w 0xa0419848b18986 0xa0443a83309167 0x1a7e354869e916b 0xeca45bc5070a65) (w 0x89414748b986aa 0x22f6306832c9177 0x15f245ac1ff1169 0xf043e048bf8d4a)) (q (w 0x230e01683b29183 0x17a4462c6ad0b55 0x8dc463c1e50002 0x130c2bc48c9846a) (w 0x1c9404486d09197 0x10bc2bd48cd8f06 0x23462ac8738919f 0x14ca34ec6b50d39)))))) (q (q (q (q (q (w 0x234439d48d384f6 0x23561b684ee91a3 0x17ee13a85fb065d 0x16ae2d685ab0001) (w 0x15f22d6c3870761 0xb5a40fc2d7103e 0xcfc20648d783fe 0x23660ff84b4881b)) (q (w 0x141224ec1e30939 0xed246dc05100a6 0xe141d848dd870a 0x134027850491bf) (w 0x238e23987a691c3 0x22fa472c3c10f61 0x144427f48bf898a 0x16fe2df861e91cf))) (q (q (w 0x23a623a84770e51 0x1a5a475c853070a 0xc142d245bf8b7e 0x14442d046978aae) (w 0x23be1e0873491db 0x1132478c4770e45 0x11d447148f388ce 0x2296452800e91c7)) (q (w 0x1a0a47ac6990d09 0x7fc16946838d6a 0x23e613d853491ef 0x189c320c6ad0c81) (w 0x18d6356863491f7 0x115247ec5590f6d 0xa0436e48ff870a 0x14242cd49018506)))) (q (q (q (w 0x24161ec84549207 0x138a339c6a90ce5 0x138e29785330452 0x1142483c3550829) (w 0xb1c2b84909871e 0xeb2485c5850b16 0xaf4177490d86f2 0x162411684e0921f)) (q (w 0x23d427949118b0a 0x245601283ac9227 0x3a48bc87304e9 0x231431346eb8dd6) (w 0x15ca313c33d0002 0x79c00748c58596 0x2466247855083cf 0x123229bc27b0a6d))) (q (q (w 0xf642074887910e 0x119c1bf84529237 0x247e1c283aa923b 0x24862c2822d0b11) (w 0x28a2dac5b503c9 0x18641964923872e 0x66440e848c924b 0x24264848454903b)) (q (w 0x249e24080e50331 0x15ea494c6b50bbd 0x1564410c5a91042 0x208e411848c9257) (w 0x10fc496c8910d79 0x11c422d892f8b52 0x24ce1b886269263 0x24960d6830d1249))))) (q (q (q (q (w 0x67249ac4990a9d 0xcb243fc2d510fe 0x14242774937861a 0x24ee26c85349273) (w 0x189a329c9290ca5 0x22c21e3c3cd078e 0xcc42be892984f6 0xdbc09d8442927b)) (q (w 0x25061ca852e927f 0x10fc34286990ca9 0xda342c36f09ea 0x7605480a5003a) (w 0x110a34cc3530829 0x14c41c494388b6 0x1104435848c9073 0x16e430b8636928b))) (q (q (w 0x13f231bc00106ee 0x25261bd89478a2e 0x12ea1d7c069075d 0xcf24a5c20909b6) (w 0x19324a6c62f076e 0x1004361c5a90d86 0x254635e85a8929f 0x208a4a9c4651045)) (q (w 0x1ad435e495588b6 0x1654359c5a90d66 0x18be317833c8d7b 0x165a4abc0310255) (w 0x20c1d849598d62 0x1936332864c92b7 0x21524a7c0f5129d 0x1b042d4495d8482)))) (q (q (q (w 0x184e31286128d83 0x257e2d482d50d8a 0x2586205802d081d 0xeaa4b1c1c51045) (w 0x24524b2c3b10052 0x102a48ac90706aa 0x105c4b3c96106ba 0xeac4b2835e92d3)) (q (w 0x25b607a819892d7 0x12ba4b7c6c307f9 0x87c2c54971898a 0x12ea4b9c4dd0976) (w 0x15424bac4dd0412 0xcf24bbc569053e 0xbc1ad46298c52 0x13024bcc4b90976))) (q (q (w 0x20dc260497b86ae 0x13642c248378972 0x25fe2b385a092fb 0x25aa4c0c8050a01) (w 0xa7c2a9498386f6 0x42c21b49858ad2 0xcf2085c40b082a 0xb042b9462d8c5a)) (q (w 0x15f24c3c54f0aaa 0x85c26b482d905a 0x14ca10bc4af096a 0x23ec19e498984b2) (w 0x195e332865691f7 0x14024c5c16308a9 0x130c25749899312 0x263e07a82d4931b))))))) (q (q (q (q (q (q (w 0x11024c0c3891301 0x14c2496c5a9125a 0x102a4c8c27b0986 0x1364297499386a6) (w 0x126e0f1849a932b 0x83a158c1e10561 0x78c24f420f83ba 0xabe0f082ae893f)) (q (w 0x912121c1df0485 0x784156424583be 0xaae0f082aa855b 0x134a42cc1e110b1) (w 0xccc1a844d38946 0xdde19a837686a3 0x135211cc1d70471 0x128c26b44d58946))) (q (q (w 0x1596253856489af 0xa6a14ec1d90539 0x1294287429b83b2 0x1436252850c8a1f) (w 0xf4a1ebc33707ad 0xcdc1ea43d3866e 0x8160ea820487ab 0xd321a7c333069d)) (q (w 0x76c24a434d8666 0x124e0ed8492892b 0x227a24bc1db092d 0x11c44a1487790ee) (w 0x18de19a86369287 0x24ca464c1d71191 0x11c44aa4933866a 0xf1e19b83c692ab)))) (q (q (q (w 0x24a2c4711289 0x16e400045b78b6e 0x16be2d780008b73 0x22d8c5b10001) (w 0x17a40f240018b66 0x17a62f581e48b67 0x7922f5c5ed03c9 0x17c40f245ed8bde)) (q (w 0xcf6315833c83cb 0x17622d4c6c50b51 0x1aa42e845d98d6a 0x174e33285d28ba3) (w 0x17522edc6650bb5 0x1ab433445d58c4a 0x17c635685f48bdf 0x16ba2fac6ad0bed))) (q (q (w 0x1abc2f445af8d5e 0x16c635185b08bd3 0x18a22f5c6a30bd5 0x1a4433545f78d46) (w 0x634880008c4b 0xcf22f6c6910bd9 0x196c322433d8d22 0x16de32d85b68c53)) (q (w 0x16e2315c65b0c59 0x77400745b98c2e 0x7ae0f5800e83bb 0x3a0f1c1e3001d) (w 0x78400741df83be 0x7a60f4800e83c3 0x3a30bc721001d 0x1d7c007462d8ea6))))) (q (q (q (q (w 0x196e3ad800e8c8b 0x3a332c707001d 0x1d5c00746698ec6 0x3e366800e8cd7) (w 0x7ca003c00703e5 0x340f9400b8016 0x7ce19c8494801b 0x125a249c3390925)) (q (w 0x12840f944958672 0x124e250849283e7 0x25b224ac4a10929 0x12044a744978902) (w 0x100c0cb83a68d23 0x2244325863b088a 0x1a8e4a886bf0d82 0xf8a354c20d0555))) (q (q (w 0x1ab606481e106b2 0x1abe005800703c1 0x154235ac38f0761 0x14ca362c3e30192) (w 0x147427146cd872a 0x132c26688288e0f 0x1d4e2e286188e43 0x25aa3abc5b70c11)) (q (w 0x225c0cd475b86f2 0xc2c2dd475f874e 0x253e1b683b08ec7 0xd061a383410c4d) (w 0xcc24b6c48f09dd 0x30c1f149978ea6 0x179e2f381989333 0x204e19888130af9)))) (q (q (q (w 0x14cc297827b0986 0x191e2dc86469337 0x24624cec0db034d 0x13644a049198526) (w 0x26861ac8414933f 0xcb24d1c6b30b31 0x13a42ca49a58ea6 0x269e441843f0a7e)) (q (w 0xcb24d4c63b074d 0xc642d249ab9002 0x26be07483fe935b 0x954286862b0d19) (w 0x17a433d84d284ab 0x16e4319834e8bd3 0x19ee1e2840e8c67 0x26c609d845f0881))) (q (q (w 0x15ba4d9c2cb0b4d 0x2ec06b49b58596 0x10524dbc18f0316 0x26d42d349b98052) (w 0xe3c27e49b58b42 0x13bc126850e9377 0x23ee47d83d4849b 0x103a497c36f125d)) (q (w 0x11b42d349bd820a 0x27062478544937f 0xcb2347c5bb0d1d 0x30c1f349c3838a) (w 0x14324e2c4130816 0x12644c349c78d16 0x100400a83a69393 0x126427e4347868e)))))) (q (q (q (q (q (w 0x273610484be9397 0xff420080b307ad 0x27461c58452939f 0xf4a4e9c3c50a9d) (w 0x27562a0853f0172 0x275e289837f09f9 0x26824ecc3930141 0x16ec33f49a1822a)) (q (w 0x1664430848c93b7 0x2776432848c90c3 0x27424efc25b0485 0xbdc2d349d182c6) (w 0x278e1c789ca93c3 0x15424f2c3590825 0x32a4f3c56b0542 0x31c1f249e981a2))) (q (q (w 0xd141fe49eb88a6 0x27be06d867a93db 0x26d24f8c36d08a5 0x1a5c19649b58a3a) (w 0x1a5e2d486231042 0x27924f9c39509f9 0x14444ca49f58222 0x163e2c784ee93ef)) (q (w 0x16824fcc02f041d 0x27e425c49fb8a3a 0x162c16e89f98976 0x14ba16ec4bb12e6) (w 0x3b420149fd8a26 0x144c27e43cf879e 0x242e26c890a93ff 0x27524f5c9eb0899)))) (q (q (q (w 0x85c1a2839f0b1e 0x163e1bf8946873f 0x251e2b683130b49 0x280635f869f0a7d) (w 0x14d2501c3c51379 0x130c2594a05844a 0x28261718588940f 0x162a505c31d0b4d)) (q (w 0x144426f8531044a 0x283e01a8130941b 0xa3a508c4c310b5 0xf2c4f64a1384b2) (w 0x15a450446c38d86 0x28261ef855493db 0x66250ac46712fd 0xe442264a1781c6))) (q (q (w 0x286e1ec8a19872a 0x28762b482a10aa5 0x168a50aca1b1429 0x14744bf4a1b8a3e) (w 0x153a510c467143f 0xdec1d546c58d8a 0x20ce1b688329447 0x20d2512c22909c1)) (q (w 0xde44f54a2786f2 0x28ae12e82429453 0x205e1aa88170825 0xdde3a5863506ed) (w 0x26ba31ac3870755 0xa242dd49af8842 0xdde0218376945b 0x1502517c46908a5))))) (q (q (q (q (w 0x1412518c55f052a 0x28d61c48a33900a 0x27fa51bc3851069 0x15642cc49ff86f6) (w 0x1a9e353848c9473 0x12c2142c2851459 0xb52516c4cd03f6 0x3d40ce4a3b8a76)) (q (w 0x28fe19f84ae947b 0x159631586a10ac9 0x24c2350c0690765 0xfc42b24a41878a) (w 0xe241d84a438576 0x166c52185948713 0xf7c0b084549487 0x291e1c8852e948b))) (q (q (w 0x103a524c4d9106a 0x20343334a4b87ba 0x293e1c884e2949b 0x14ca528c36d0769) (w 0x181c14d4a538a22 0x295e1bc83b094ab 0x296620a83a9089d 0x12fa4bdc20d12f5)) (q (w 0x264a52dc20d06ae 0x29761a984130186 0x297e26e82ed0b15 0xcc2530c21d041d) (w 0x204430c857d0a52 0xffa531c6bf0b8a 0x5140d34a658796 0x29a61e583fc94cf)))) (q (q (q (w 0x168a45fc5c5117d 0x15fc2d04a6b872a 0x14ba536c51d0a5e 0x8a42724a6f8afe) (w 0x29ce24c883694e3 0x29d601580c303b9 0x1c2253bc3550825 0x116c22e877f0632)) (q (w 0x29ee1e086ce94f3 0x1cfa53ec3b90ed9 0xee43bc4a7f828a 0x10541d484549503) (w 0x10bc4aa43a987b6 0x2a1624c85049507 0x241c1aa844b0769 0x2a26217877c950f))) (q (q (w 0x29fa545ca7d0ef1 0x29ec3bc4a7f828e 0x2a36184832c94f7 0x2a3e13e827f0b65) (w 0x2a4609e813f0b6d 0x2a4e13e827f03c9 0x2a56006800b0e7d 0xeba530c02714c1)) (q (w 0x1c54a4a9786da 0x114c063844c952b 0x2a6e18d85a49533 0x10fa54ec5130a65) (w 0x1cfa54fc48d10d6 0x5340c44aa19072 0x13144094aa381a6 0x209425948138506)))))))) (q (q (q (q (q (q (q (w 0x2ec0c748258afa 0x8bc00e40bb8316 0x20c39f401d8152 0x21545044aa5810e) (w 0x15a42a84a098e7e 0x2fc5504aa78542 0x4ec23e819a9543 0x23a441a889e9553)) (q (w 0x23e04783b09557 0x214c556c1610e49 0x22940b18724955f 0x214c22a8853155e) (w 0x2abe44f88e9122a 0xeb2558c95b11d1 0x2aba1d6c355010e 0x2ace44f885307b6))) (q (q (w 0xeb45598ab11149 0x20fa558c8e9113e 0x119c228483f86aa 0x2ad633984b09567) (w 0x214c47483791561 0x23a41bc83aa9563 0xde45574ab790a6 0x23c2557c8e910a6)) (q (w 0x1c9413b832303fe 0x9ec25786770b86 0xe544a085330986 0x20e41d8845300d2) (w 0xcfc1aa88a506fa 0x2abc1ec88a307b6 0x2adc474889f10a6 0x228e55886cb11de)))) (q (q (q (w 0x227c1aa8a351149 0xf6424e891f11d2 0x214c474889f07b6 0x20e455688a491df) (w 0x23ac477891508aa 0x214c474889f1146 0xc8c392489f8952 0x102c53a84129147)) (q (w 0x23a41bc8852914b 0x214e44f87311556 0x130426181f5103d 0x11dc429489f8972) (w 0x23a613584f090a7 0xaaa43cc8790661 0x23ae2aa854f0582 0x1552477c35d0829))) (q (q (w 0xb042aa48f187b2 0x231a48ac3d90a9e 0xaac2aa4a758496 0x83a48ac3d9122a) (w 0x12e625c84c10446 0x11c442983250f0d 0x2ab604686ba9557 0x9dc16b80691339)) (q (w 0x141451584fc933b 0x2abe19287829457 0x1302558c47510a6 0x22d43168ab786a6) (w 0x21dc0f1800f03ba 0x234044808b00d2 0x694429487790a6 0x3c0e38876916b))))) (q (q (q (q (w 0x214c045808d0112 0x2ac4046808b0e7e 0x21de429832710a6 0x56419283a91111) (w 0x214c5588aab10ee 0xc9444443a9916a 0x1d0c543878290ef 0x69c0ae832508ea)) (q (w 0x222442983a91556 0x230a45ac853064a 0x16b443188e30752 0xea42398aab11c6) (w 0xc943a148e3916a 0x2abc08885ad150f 0x2aac42988b511c6 0x222223ac3a908ea))) (q (q (w 0x5640d38325021a 0x2aac42983a908ea 0x11d61a984b88753 0x231a444c3850a09) (w 0x214a0fcc20103f2 0x16920d0c3a90342 0x17d42d948b594d6 0x150e34e854291c7)) (q (w 0x1d0a557c5c304e5 0x16b445c890907b6 0x214c0d08aab064a 0xce425088c68343) (w 0x2ae61a984be9557 0x13020d0c1a11561 0x682558c0270052 0x6861d488530346)))) (q (q (q (w 0x6860d0887710a5 0x1dc20d1c4d90975 0xbe415543a98646 0x168c1c782bf0a06) (w 0x153c06485170b42 0x1412281c5670aa2 0xd6a429c4ff0722 0xc51a84b9080a)) (q (w 0xaac0f8824290ef 0x138443b80c905fa 0xbf415581ef0a26 0x90a43bc0c910a6) (w 0x21dc55dc4fd0706 0xaac42c81f10b0e 0x153c064885305fa 0x1f436548778aa2))) (q (q (w 0x1ac3694abd80de 0x22b255ecabd0e52 0x1940544abf80fa 0x2b0e1dc87289583) (w 0x13fa562c4650919 0x2b0c39a4ac78a2a 0x216411e88529587 0x24842c482bd0d5e)) (q (w 0x15442a780c910ee 0x21de141852a857b 0x1444f984530d89 0x1c3224ac980aa) (w 0x1c3a14acb8016 0xee432d4acd8016 0x2b360068acc959f 0x34003800b0c2d)))))) (q (q (q (q (q (w 0x1a9e353857a95a3 0x12ea569c4990981 0x19c42584ad58932 0x1b441dd87828ce3) (w 0x23961dd88e495af 0x2b6622d845d0e39 0x1ea456dc3b90f99 0x2b7e22e870a95bb)) (q (w 0x7ce2dd866f03e5 0x1b72570c3dd11dd 0x26a432a4ae38772 0x1de232ac43f067e) (w 0x11943e949a98a6a 0x1eca388cad90e22 0x159c2d148fd91fa 0x2b96248877495b3))) (q (q (w 0x23964728ae30da5 0x45a571c5090e65 0x2b42573c40f12c2 0x54c2294ae984ba) (w 0x2bb618e85a295d7 0x185a577c2250a61 0x2b42578c083010e 0x23b2579c28b051a)) (q (w 0x168a4d9c5111366 0x251c1ca856d0626 0x2bde26f8a0495eb 0x14ba57cc3bb0d95) (w 0x162a57dc4df0a3a 0x2bec5684afd940a 0x14442d14af595ea 0x2bd657a872495f7)))) (q (q (q (w 0x203257fc36f0885 0x5542284b0184f6 0x2714002835c9607 0x116c39649c587ce) (w 0xaac0048a2a960b 0x15a44ae8ad10412 0x2c1e24c854f0aaa 0x3242a58ac90c2d)) (q (w 0xf140d0896e9593 0x12644298417160e 0xdec4e5851b0e56 0x153c564855092df) (w 0x15fc4b784ba9593 0xd4c19f84991592 0x25cc568496f86ae 0x28d2564c4990ad2))) (q (q (w 0x154406486170932 0xd5c24c896f1592 0x9741bd89ca92df 0x25be24c885312de) (w 0x2c1c56884dd0975 0x214c1bd89cb0a36 0x12644b7854f0ad2 0x108c1bb496f86ae)) (q (w 0xff421f84410836 0x165435886490ca2 0x219c0c6870508be 0x1c9c1ef80c70e5a) (w 0xdde1e2872b0e5e 0xdda20dca350c2d 0x1b142ab85730596 0x261c20d83df017a))))) (q (q (q (q (w 0xe541cc85170e76 0x139c1bd89cb0a0e 0xb2e39c839d0932 0xdde0f684e513f1) (w 0xd4c1ab896f0595 0x169c4c342cb867e 0xbe41bf89e30d5a 0x15427c84990e4a)) (q (w 0xd6c00283e285f3 0xd641ee86168837 0x1ab61bf841a8847 0x15417c85550846) (w 0x126442982cb0932 0x219e1dc873485f3 0x272c16587290a26 0x14d439a42f985f2))) (q (q (w 0xef605186cb077a 0x214c4e584dd15d1 0x126421186ad12f2 0x25be17c85690596) (w 0x137425d802f160d 0x12644e5825d15a2 0x26545614ac985f2 0xb2c4298ac90722)) (q (w 0x25bc24c82f90ad2 0x154414f82bc92df 0x153c3568a2a9593 0xa9415e46ad8932) (w 0x153c2a884230d5a 0xbe4165849912de 0x2b4411f8852854b 0xbe4152829f12ea)))) (q (q (q (w 0x257442944238932 0xc24c85690556 0x108c17c82a50012 0xbe424c8423057a) (w 0x87411083bc8847 0x1ca412e804915a2 0x1ab624c8852877b 0x272c47082cb0779)) (q (w 0x2b4426e84bb00aa 0x15a415286ad047e 0x126417c84230aa2 0xb2e28984e4854b) (w 0x2b4414f85510ad2 0x15411f89cb0972 0x126426082230006 0x90a17cc2a51032))) (q (q (w 0xa8412143bd954e 0xef416542a18aa2 0x1304111825d15a2 0xbe415288190932) (w 0x108e19182428597 0xa743028a8f04e5 0x184c16b82d30162 0x1c7c2bc86ab0b86)) (q (w 0x206426185390e5e 0x155c159823303ea 0xa8421187230e72 0x130417c81f1077a) (w 0x12e2150c499054a 0xa941f180051146 0x1aa430b43bd8932 0xef2354c0c90847))))))) (q (q (q (q (q (q (w 0x15cc2bf837f114a 0x272c17c86a90aa2 0x2b442c6823d0596 0x126426082230542) (w 0x12e21dec2a51032 0x13042118005054e 0x159c29984e48847 0x15442aa83bd0e76)) (q (w 0x2b4412c823d0846 0x88c17c82cb0542 0xa9440c84990982 0x265a111c49910a6) (w 0x20ac36042a1838a 0x109437642a58922 0x108438042cb8efa 0x10bc37942f9883e))) (q (q (w 0x108e21786e6877b 0xbe617c83bd0f89 0x1e9a354c36f0fdd 0x1cda356c6f10842) (w 0x137c29a482b8446 0x6ae0d58a169147 0x1b2a4aec3b91351 0x1db24b7c1b9038e)) (q (w 0x1c42dc497580fa 0x40439f49a98c5e 0x101c4cc40fb81f6 0xef620f83bc9333) (w 0x3ea50bc08915e1 0xc4455140fb8206 0x1abe00686ae9547 0x24fa532c47914c9)))) (q (q (q (w 0x11f44d8493f88f6 0xf3e24083ce88fb 0x2122240c4811479 0x76c55549b188ee) (w 0x23ee19b88fa947b 0x1b0a2b2c4a70ac9 0x11ec34246c388f6 0xd1e23f83468d0b)) (q (w 0x1c820fcc1d503f1 0x120c35147218946 0x11ce23989ae8d47 0x24ba23cc47914d1) (w 0x15cc2a8492f88f6 0x26be01289b88ae7 0x12c24dcc45708a1 0xd142594a698922))) (q (q (w 0x2ba627284ba9557 0x135255dcabb09fd 0x3433444d593b6 0x1302578c0070016) (w 0x15643e34b0786b6 0xdbc27a4b098f86 0x2c361c289649617 0x45a587c51f0a65)) (q (w 0xf2c29f4b11817e 0x2c562b78a1a9627 0x1c005800d03c5 0x2c6600681dc962f) (w 0x1df22f6c5ed0c29 0xb2c3b746158ab2 0x2c6e26285788597 0x258258ec3d90a9d))))) (q (q (q (q (w 0x4dc2dc4b1f87b2 0x3842dc4b218272 0x2c8e0aa845281c3 0x2b46053803515a1) (w 0x168a02cc05902e1 0xf144dc456f8ade 0x1ace3598a389373 0x1ca251cc4db0a69)) (q (w 0x88c3994b25868a 0xb9c58b42238e6e 0x18f41d342e785c6 0x1544824b279092) (w 0x343754b2980a2 0x19aa375c0070016 0x2cae006800b000e 0x2cb6006800703bd))) (q (q (w 0x3400580070e8d 0x1eb40ff876c8e8f 0x2cc626c89f8965f 0x168a599c5670b0d) (w 0x38c3794b358b02 0x10bc41146f381ea 0x2ce60d086ef166f 0x2cde0d08b370dfd)) (q (w 0x6f60de81bb0d8d 0x1bbc39280e50f09 0x1bb4072876e9677 0x38c37c46f38de6) (w 0x1c3164b3d83fe 0x2b2a59fc00b001a 0x2abc2d44acb801a 0x1df40ff87e6955f)))) (q (q (q (w 0x2d0e1ec89089683 0xb5a3afc4830ebd 0xf453a4b4581ea 0x246253ac27704e6) (w 0x15e416984b10aae 0x246640885bd0ce6 0xcba5a3c23304e5 0x6c41964b498506)) (q (w 0x3fc08481de9697 0xbac1718116969b 0x11f25a7c0090006 0x1940c24b518ca6) (w 0x2d561b584d296a7 0x2d5e140806b101d 0xaaa148c2250521 0xbb43a34b598012))) (q (q (w 0x1ac3954b5b85d6 0x1436346850c96bb 0x18aa346c6231385 0xc243b149c388c2) (w 0x2d7e2b088fa8ec7 0x18ba5b0c03d0471 0x2d8413b4b6388c2 0x158c0f94b6184e6)) (q (w 0x53443141f38ab2 0x2d9e05b88fa96cb 0x2da618b83130bc9 0x1aea4adc38712b5) (w 0x5440f14b6b810e 0xa16142862e96db 0x2a625b7c8f509e1 0x8744fc4b71870a)))))) (q (q (q (q (q (w 0x2dd626c858696e7 0xec22f5c5eb138d 0x14d227cc53309f2 0x271e25487c11132) (w 0x11de23b81b91349 0x144c5bbc37b0a01 0x144c1bf850096f3 0x2df6283899496f7)) (q (w 0x188c5bfc1a10b51 0x16aa5c1c32f1703 0x23ec2204b8581e2 0xafc16085a4970f) (w 0x2e2e2b385a49713 0x28ce1c28a331455 0x281a5c6c6230659 0xd9426b4b8f867e))) (q (q (w 0x12ca5c8c4b1096a 0x144c4ca4b939162 0x232e40888ca972b 0xb625cbc1f705a5) (w 0x2e125ccc279032e 0xadc2cc4b8581d6 0x2e7606d82d69737 0x15025cfc4990a05)) (q (w 0x19b40f284930ab6 0x1dc03885b69743 0x2e9606482aa9747 0x7925d3c6f30e55) (w 0x12645834ba99746 0x9641318500960f 0x2eb629085329757 0x2ebe146828b0bc9)))) (q (q (q (w 0x168a4d2c1a11349 0x15125d8c2c70586 0x28945994bb38922 0x2ed613d8996944b) (w 0x216a5dbc7531089 0x136c42d4bb98452 0x2ef60d089969777 0x1a3c2874bbf8506)) (q (w 0x1ae614186b88d1f 0x294a5e0c25f14a5 0x15b445a4bc384f6 0x2f1e33f8b90978b) (w 0x1d5c14e4bc98b76 0x1fec22d87d08eaf 0x16c42eb81429797 0x2a5426f87788287))) (q (q (w 0xccc19b8402979b 0x76405a8756979f 0x2f4620b88868eaf 0x632187c5ed061d) (w 0x116c2cc418d8092 0x146e28d85008bdb 0x1faa5e9c30d0e19 0xd1446c4bd58772)) (q (w 0x2f6614688a297af 0x207228dc23d0a35 0x116c4d1481d8276 0x25d64ba87229347) (w 0x1b9a5edc74d0285 0x2f761fa86f301d2 0x6725efc23d158d 0x2c5964be180fa))))) (q (q (q (q (w 0x15b41758588965b 0x1b162b386c497c7 0x2c3a5bbc51716ed 0x7fc4404be58516) (w 0xfa403b89a89103 0x20f42208aa907a2 0x16a4411889106ce 0x26a609d845d12a2)) (q (w 0x2f9e145828d0d5d 0x20725f4c33f08f1 0x10f41ff481d88ba 0x212441185e70c9a) (w 0x7fc1a282a4887b 0x2fb626f852e97d7 0x1b5a5f7c36f1285 0x1cea5f8c6e308b6))) (q (q (w 0xc343fa4b05960a 0x10411c4bf38e2e 0x2fde231862e97eb 0xcdc3cd892f0f3d) (w 0x2fee41e8aa897f3 0x2ff63dc80f50ee1 0x16625ffc5c11551 0x28212ac59504aa)) (q (w 0x18c0504c0180ca 0x2d960a88b649807 0x282602c0630315 0x282603c05b0106) (w 0x1340504c09806a 0x30363b18b629817 0x303e001800502d1 0x3012608c9550efd)))) (q (q (q (w 0x9ec0544c05863a 0x305606a812a9827 0x305e06a831b0311 0xb4a05ac0b51745) (w 0xb945074c19856a 0x283e5c28a8e85cb 0x2d8a097c0d5025d 0xa3451c4b63876e)) (q (w 0x16c42eb81409837 0x6fc0e386c88283 0x175e1dc878e8b63 0x2aaa60ec0fd0c2d) (w 0x107c2be4aab83fe 0x30862f78a8e983f 0x308e3d785090f61 0x1e0a612c3110bc9))) (q (q (w 0x13742c34c278bae 0xc6c5664c2985da 0x3432d431d863a 0x1c32615c00b000e) (w 0x1e6c4144c2d837e 0x20a2617c7c90e9a 0x20a63ac87d90f42 0x30c61908265030d)) (q (w 0x2162587c25f161d 0x30ce2a785510192 0x24fa61ac263013d 0x9645964c3788ba) (w 0x7fc5344c398452 0x6bc5fd86589877 0x2c6c3c94bfb986e 0x2ba261bc78b0f1e))))))))) (q (q (q (q (q (q (q (q (w 0x1f43924c3d841e 0x7143734c3f8f06 0x39421e4c418372 0x1c3a740e58842) (w 0x1ed221ec00d0016 0xee4621c6f1085e 0xee4615480b9016 0x311e2178792988b)) (q (w 0x6f437281c30d91 0x70e62386ee837b 0x1b2638684650f6d 0x1d1a372c80b0919) (w 0x1b5a405cc2b0772 0x166a36bc7a900de 0x612623c7b71846 0x1abc4464c4981ae))) (q (q (w 0x313621a85f29897 0x15a627c5111575 0x137c1184c51871e 0x314e1c885328463) (w 0x20c1d94c55906a 0x43c08a81e298af 0x20de1a9883698b3 0x170c13c80410335)) (q (w 0x1c442485a90b82 0x3176120850498b7 0x2c6600580071631 0x67262fc4c31059) (w 0x10dc2074c61987e 0x2b7e56f878698c7 0x1e1a085c33f0215 0x842632c70b0276)))) (q (q (q (w 0x142435e402f805e 0x82411484ba98cf 0x31ae0ef850498d3 0x108637784210f09) (w 0x2d0a59ccb390f25 0xb3c5ee4c6d82ba 0xc7618c831c97bb 0x2c5226ac4a309a9)) (q (w 0x76c0f94b1583e2 0x17ae25285ea83e7 0x2d5a5edc79b17b5 0x12943474b57836a) (w 0x2076238881c8d1f 0x2faa241c483157d 0x11ec593447f88fe 0x26a623889a8957f))) (q (q (w 0x7ca23dc47b15fd 0xa2c5d641f3894e 0x11c623889a295ff 0x254a40ec1af1039) (w 0x6bc4d449a3837e 0x2c9e1f389ae9353 0x26d212ec25d1659 0x1a744d34bad88ce)) (q (w 0x2c9439849a79122 0x2f3e5e78798964b 0x29525f5c41f0f09 0x107c3e34a558002) (w 0x31c61ec844c98df 0x2aa233dc4170cf5 0x1e1c38586d100d6 0x186030839a98e7))))) (q (q (q (q (w 0x1c9263acbeb0f25 0x77c4294c7398e6 0x31e603180a898ef 0x9ca445c10f1115) (w 0xc9c6204c7b8506 0x31fe0e286ee98fb 0x28ba640c0830711 0x40c60e4c8382a6)) (q (w 0x55c0a486648207 0x3440e6812a82af 0x1cc424588be983b 0x32165db81b9064e) (w 0x321664283230f1d 0x1c12643c1cd0309 0x1ca2644c1bf0372 0x11ac2284c8b8372))) (q (q (w 0x323e0dc8730991b 0x534648c1b90c2d 0x2edc3f94c939912 0x19ec2204c95990a) (w 0x36c42486571046 0xc9c39c467b8bce 0x32166428c950372 0x15123a9c7531165)) (q (w 0x29264ac1d903b6 0x1544024c97839a 0x2ece1e58bb2900b 0x186435f88111279) (w 0x23ba64ccc850b8a 0x2a4c1984c9b87ce 0x1864546862b193b 0x1c1c3ca4c9f8b8a)))) (q (q (q (w 0x1e243c08741193e 0x328e03480a09943 0x3264213842b1941 0x138a642cc850646) (w 0x109c64f4c998a22 0x186449e4c9f8856 0x9ec198493d8d4a 0x239c12d8b149943)) (q (w 0x25543ca4b15989e 0x239c12d8c4e994b 0x32a62ac8860994f 0x22ae16f88ab0421) (w 0x1552655cb010ccd 0x1b1a063c0c5018e 0x1ca2656c1c7038a 0x2c14657c73308f6))) (q (q (w 0x6e43924cb18e5a 0xc9c65ac3231967 0x6fc0ab4c85990a 0x544649415782b6) (w 0x324e659815b9912 0x3242332c1bf0cc9 0x2c9a0a9c153029e 0xf742aa4b27800a)) (q (w 0xe042264cb7854e 0x32ee1c889ea9973 0x21d6422828310e9 0x2ada1c4c08b0711) (w 0xd4c52e88a503c6 0x165e45e859694bb 0x224c1c88a610a65 0x2e9a45ec835156e)))))) (q (q (q (q (q (w 0x36c34c4a6197ba 0x2f761c78834974f 0x9da65ec38f13e5 0xa541694cbf8506) (w 0x330e04581a69983 0x33163bc88f70fc5 0x31da525c10d1495 0x243c2a84c7783c6)) (q (w 0x25e2487c5891242 0x874451497989b2 0x2cc659884d90976 0x2372663c0bd01ad) (w 0x94209435786ae 0x24bc39948dd8052 0x2202664c72d0e52 0x1ccc3bb87e100fa))) (q (q (w 0x71c3694ccb8342 0x33360dc88668da7 0x1cca667c1b90e59 0xee43fa4cd18372) (w 0x33560d0882299a7 0x200a447c88f0919 0x200e0d08b4b01c6 0x24ba5a5c56912f9)) (q (w 0x1edc4b38cd7878a 0x194e329847a99b3 0x6840ff85ff04f1 0x278e1ca89e28bff) (w 0xfc41db8a8d0ac9 0x16a423889550c46 0xe5427144718342 0xe3c5d586cc8acb)))) (q (q (q (w 0x33760fd82d699b7 0x1ca437881b30dc9 0xedc47d46e58342 0x12dc2a74cdf87d2) (w 0x2b8c39a4ce18b0a 0x3386670840a95c7 0x24ba671c2430a01 0x310441149d393a6)) (q (w 0x1bf40d9873499cb 0x339e0d088230772 0x261a674c36f1271 0x335e3f7849b19ae) (w 0x292c207811311d5 0x6842e24113878a 0x6845db87b09497 0x23ac0608554976f))) (q (q (w 0xa0c1954ceb881e 0x33be05488e499db 0x16fe42285bf10ed 0x1ce439a89710e61) (w 0x15964f1856492e3 0x30b41dc81bf0e2d 0x1eda678c1a11046 0x4ec0d54bd397a6)) (q (w 0x1c0438d87390efa 0x33643f74cf38342 0x1c945a88c7299b3 0x2d463c387950e16) (w 0x1b3a67ac60d1691 0x279267bc6d903fe 0x4f423d4cf98212 0x109c215865711f6))))) (q (q (q (q (w 0x33ee4aa89b1125e 0x3324658842716cd 0x1b6a5b3c7390e5e 0x6841dd819b0ca6) (w 0x24bc20b8a029963 0x1e0c3c68b391046 0x194c0cd4a038342 0xa3456646538342)) (q (w 0x33ec3924b398516 0x115c1fa87931406 0x1e0c3c687890a72 0x208a67dc99f0f2a) (w 0x1e5c3a287b5193e 0x2d9a67ec1a10f56 0xedc41189511122 0xf142064b678342))) (q (q (w 0x6841b7892f074e 0x1f5c64f87ec881b 0x18ec06d840d0eaa 0x1b042418bf9082e) (w 0x327e0d0807d1046 0x197421f8cdf0919 0x6842ef85dd1122 0x104c1e286548bbf)) (q (w 0x2d9a32ac1a1081e 0x14e41fa8cfd193e 0x337e22b8cfb064a 0x23ea32ac4170ca9) (w 0x120c1f480b30856 0x1cec3fd892f1046 0x337c3ef87b70fde 0xc9429c845707ea)))) (q (q (q (w 0x23ee4cf81a119f6 0x10ac30c8a8d185d 0x171413f827d084e 0x6843e889971046) (w 0x115c47d87d3133e 0x105c62f894091f7 0x1c9449783c5137a 0x1e343c981b918fe)) (q (w 0x317e0d084570f06 0x50266fc3251915 0xb5c01c83a7002e 0x36c07f8c91067e) (w 0x310420789610816 0x33ee0d0871f0e4e 0x33ec20b8b5f1041 0xf1423d83b7016e))) (q (q (w 0x24bc44885bd0c76 0xdbc4a886bf0d82 0x1ccc39c872f0e46 0x6841fa81b90e76) (w 0x14e422b832516bf 0x23ec62f8cdf02d6 0x23ec62f832308de 0x1e1c1928cce98bf)) (q (w 0x23ee47d899f18be 0x1e0c62fc92f0f19 0x33f667e87b699f7 0x332467e8c9f19ad) (w 0xc9424d8987078a 0x335e0dc8cc8993f 0xf1467d8c9f064a 0x23ec24d8457130e))))))) (q (q (q (q (q (q (w 0x24c420b8112993f 0xdbc24d81a11046 0x26f2089c7830f1a 0x44c63f84311482) (w 0x1e0c3c6836f08ae 0xc2454741138f2a 0x1d044408b8508e2 0x4fc3ca87810f12)) (q (w 0x115c0dc878d0ca6 0x2ce436644718342 0x2f84238876912ee 0x194c56b813d0bbe) (w 0x44c3928c3f0372 0x1e343c4878b06de 0x14e422b83f50f06 0x327c2ba88fb0936))) (q (q (w 0x11c619281138342 0x17fc5cc80190ead 0x24c427484eb096a 0x290c5468967078a) (w 0x19cc439841706ce 0x208c44186190b7a 0x171435f86c10cf6 0x1db45978c5b12a2)) (q (w 0x1edc3d787ad0e52 0x13a60d087ab0f2e 0x1ddc6658043141d 0x110424187550fae) (w 0xf14664892f1262 0x105c66c8967151a 0x208c5fc88910c32 0x13a40d089510b8a)))) (q (q (q (w 0x327c22b85750a72 0x335a274c47111f6 0x31042188967078a 0x23ec64f845709d2) (w 0x44e089832308e2 0x66c07580f10285 0x333c03e8c5b0906 0x21242e083250e5a)) (q (w 0x1d343cd816b03fe 0x1f2c1d481a10f0e 0x23ec08987a90f0e 0x5340f1411388de) (w 0x11c66458cfc8753 0x14e41fa848316cd 0xee420687ea89d3 0x1b0406d807d0c76))) (q (q (w 0x11c45af84e916ce 0x14e422b83f5064a 0x11bc0898c2702d6 0x2d7c411440d8342) (w 0x103420b832508e2 0x309c0b5853908ae 0xc8c0d0846f0226 0x2f52206c113184e)) (q (w 0x1a145ea447186de 0x13ae6588af889d3 0x177e2aa896110a9 0x240a682450605) (w 0x19ee58b8a5f15ce 0x48c07f8b6d0309 0x19ec0f682ef024a 0x33842c58549072e))))) (q (q (q (q (w 0x102c19184b7064a 0x309c50e840f12c2 0x48e206811308de 0x1bc40e289dd1089) (w 0xea2092c1a10f62 0x11c41d343a982a2 0x1f443344718342 0x123432e863908e2)) (q (w 0x312420a81a9067e 0x68420b8125022e 0x11c430082748c73 0x248c19f8901157a) (w 0x7b41078037097e 0x15fc119824504b2 0xaa404985530606 0xc941d486390012))) (q (q (w 0x287422b8323024a 0x24e1cb8431082e 0x2844b78abd09d5 0x13ae22b813502e6) (w 0x1cec3998ce90e69 0x197441e868117c2 0x31240d4848d0cce 0x44400f812509d6)) (q (w 0xd644d7841501b6 0x10c41cb8093000a 0x309c50e8123082e 0x44c237840d091e) (w 0x104a049c1a108ae 0x162425b8b17169e 0x492091c5851242 0x48c20b843109d2)))) (q (q (q (w 0xc0c19282330476 0x48e24783a903c6 0x10b430d88831485 0x1bc40928c8b108a) (w 0x1e5c3db8c230f62 0x66c57c44eb8f56 0x19644b78abd107a 0x4d40b984410142)) (q (w 0xbba0b9c1a108ae 0x914490858903e2 0x7c27581730606 0x27d44f288dd0212) (w 0x7e001857508ae 0x194432e8c410919 0x68409a81490882 0xc0c11984e882e7))) (q (q (w 0x105c218812502e6 0xe5c0918323003e 0xf141ee854d0a8e 0x123c61385390126) (w 0x115c089846f081a 0x24e23d8bd4803f 0x1adc3118cdf1691 0x2be2091c7b1188e)) (q (w 0x2a44808abd101e 0xa44115840f01b6 0x3104490858b0a8e 0x13741928a5f0342) (w 0x5ce22b8c270246 0x12fa122cb490fe9 0x154c2c38405043e 0x188c12288610aae)))))) (q (q (q (q (q (w 0xbcc620848d0cce 0x105c26e8305064a 0xc140b981a10862 0xc4458b817f0306) (w 0x11bc613801f062a 0x7e20684570226 0x308c16e84c30b7d 0x33d448141738f62)) (q (w 0xc94645817282ff 0x53456741738f6e 0x77c181418382a2 0x87e2ef885507ba) (w 0x1a4238863b0d81 0x87c005823b00ae 0x12e44b9833f0306 0x309c0b98aa7072e))) (q (q (w 0x229426041838342 0xc8c0c1800306b2 0x25cc6224183984e 0x5cc0c18315154e) (w 0x38c5f04173984e 0x6843bc87350dfa 0x199c41e83b90307 0x223c238421f891a)) (q (w 0x312402b81a900d2 0xaa417f82fd10aa 0x12e419f84050aaa 0x105c5538323024a) (w 0x24a122c1a10862 0x524620848d10d6 0x68420b8125026a 0x6a4192821e8127)))) (q (q (q (w 0xc8c09280931892 0xe5c22b8245000a 0x6842188417154e 0x20f45a481828127) (w 0x310424686670c46 0x48c2188417064a 0x24c18283230342 0x103400f8c2702e6)) (q (w 0x44c1c7846f08ae 0x1b1a00fc11315ba 0x1faa049c6cf01c6 0x1dc2091cccb0506) (w 0xc8c03e82831102 0x1f2c3e683250e5a 0x4963d487870342 0x52600f8113081a))) (q (q (w 0xefc5218cdf1045 0x308c3d889511106 0x6843d587970f6e 0x105c2188ce682e7) (w 0x24bc1e28967043f 0x115c0b983250246 0x52461385750a72 0x309c1918113003e)) (q (w 0x44c00f81250226 0x175c089c565003f 0x2cf439841238f06 0x16f44af82d303fe) (w 0x258a092c1a10d7e 0x68409286ed1512 0x1f8c6478a628293 0x105c16988f71682))))) (q (q (q (q (w 0xc245cd41738342 0x1b940a48cd30eae 0x212433189511106 0x166466941498342) (w 0x1d5c31b82b5056e 0x916021833503b2 0x18644af81931089 0x91466281a10b8a)) (q (w 0x104c19f8971027a 0x10c0088149169a 0x10fc2208c77066a 0x14e44b383c507ba) (w 0x2544441889109ce 0x2a2c35f86730b7a 0x443ab41498342 0x110463b83350086))) (q (q (w 0x154c1e283dd087e 0x68429c8557056e 0x105c3ff882102e6 0x123c12082fd0292) (w 0x115c5458cbd0a02 0x16f44a88891064a 0xe541c781a10d7e 0x44c00f89e30246)) (q (w 0x2d1a089c1230646 0x1b34280812384f6 0x175c0a4c38f072a 0x170c3c5878303fe) (w 0x7c4f187690b52 0x6a44cb41738342 0x64e0d082c516a6 0x162420b843119c9)))) (q (q (q (w 0x2cb42b481a10326 0x137c17a83011426 0x146c280827b064a 0xe5422b86cd0a5e) (w 0xa0c5574193871e 0x9160d087b1165e 0xb763f181ff0ef1 0x87c4b385471221)) (q (w 0x13f42808233048a 0x11bc0c98457064a 0x5cc1c783950226 0x22aa0b9c01f13c6) (w 0x26144f680031332 0xb9c5668243053e 0x13f42808bab09be 0xe541c786cd0a5e))) (q (q (w 0x7c0b989e30226 0x44e0b98323184e 0x17f424784c31569 0xe540a484fd0a5e) (w 0x7fc1dc87cd071e 0x1ea400f89e30f96 0x1e1c19181130ee2 0x280c392401f8226)) (q (w 0x212432b81bf127e 0x44e0d087830f1a 0x115c089846d0e15 0x1e3424d89d28227) (w 0x199c182868c8293 0x10c424688b50dde 0x1c2c0df8457082e 0x25f42eb41738342)))))))) (q (q (q (q (q (q (q (w 0x524236856702e6 0x7c22b81130ace 0x175a089c7830f0e 0x52608987830aca) (w 0x2b645d88bc1063d 0x5cc2f989110a22 0x5245cf846d0ace 0x1afa0b9c01f0226)) (q (w 0x21ec5f041938342 0x3ac5c3421f8342 0x179c1b384271122 0x4ec0d0882312a2) (w 0x1ea43da870d0e52 0x2ed436642458f56 0x5cc1928c890342 0xc7e192817285cf))) (q (q (w 0xee4561893f0e2d 0x2f540d089511122 0xc7c644824515b6 0x14e422b83f505ce) (w 0x1c8c03e8bfa848b 0x1ddc3b88709064a 0x9160b982450eda 0x1d405884270c4d)) (q (w 0xb5c265848d00f6 0x2464331827705a6 0x1874310881b0c16 0x6840ff83310c32) (w 0x10361928c8885cf 0x2cbc42289190c39 0x1ec43d684c50eda 0x109c414446f8f6a)))) (q (q (q (w 0xcb424683b7060e 0x11ee0d0861d0cc2 0xd7401188dd1245 0x105c67844e98826) (w 0x16f416b80db09d2 0x240413f827d08f6 0x1f8c0ff82e704f6 0x1f643ac87a10e2e)) (q (w 0xb9e23784570fe6 0xb9a23dc1ff1231 0x11bc540846f0772 0x103412289e30aca) (w 0x6e439c424582e6 0x10360dc872285cf 0x91600f846d0489 0x2892237c1a11259))) (q (q (w 0x2bbc59944e9844a 0x126c44686af09be 0x8ac67744eb932a 0x73c26e8b330522) (w 0xc5c189880a8523 0x126c179888c8a37 0xc7c275851b0522 0x167c1898317072e)) (q (w 0x9142b38173116a 0x2c5c6254291803e 0xbac45a831709d7 0xa4421885f31242) (w 0x7c122856702e6 0x24040de88868523 0x7600e81a1082e 0x8ac0548901110d))))) (q (q (q (q (w 0x2fb4274801d1666 0x10c418f8c89039e 0xe5c58b8921082e 0xc142cf8313062e) (w 0x159c0b98457116a 0x914148850313c6 0x7c23681a1003e 0x741918148803b)) (q (w 0x30fc11985fa8293 0x1b34193850104f6 0xa0c5e84173871e 0x167c0b9878f1222) (w 0x278c0df88b5060a 0x44c2b384570e16 0x68400f8149003a 0x74191801f08da))) (q (q (w 0x7e47e87b4803b 0x662089c1a10d4d 0x6840ce41498342 0x6660d083fc82e7) (w 0x66a0cec1a10919 0x6840cf419b8342 0x6f60d08442833f 0x10fa115c1a10881)) (q (w 0x68420042458342 0xc7e0d084028523 0x11121fec1a107fd 0x6841d343ff8342) (w 0x10060d088ac874f 0x2022201c1a1101d 0x68443f443f8342 0x110e0d0892a8883)))) (q (q (q (w 0x2082222c1a112bd 0x6844a8448d8342 0x140e0d0884889d3 0x273a28dc1a10d81) (w 0x6842f345658342 0xa960d082a48b3f 0xa822d4c1a11401 0x6840d542a18342)) (q (w 0x16fe0d086bc8357 0x2aba2e2c1a10d65 0x68444045df8342 0x17ee0d089a28bcf) (w 0x3922fec1a116ad 0x68435c40e58342 0x18de0d088be8c03 0x2b1231cc1a118cd))) (q (q (w 0x68441646598342 0x19ee0d08c608cc3 0x2f3a340c1a112a5 0x6844d346858342) (w 0x1a9e0d08ca88d1b 0x1d4a359c1a11909 0x68453146b78342 0x1af60d08be08d73)) (q (w 0x2a7a34bc1a10d2d 0x2ffc28141a18342 0x1b0632682908d7f 0x1b1e3798a610e45) (w 0x262216dc2db10b1 0x21f418f46e58a2a 0x1d4e5ae86d48de7 0x18ba3cdc06b02e5)))))) (q (q (q (q (q (w 0x29da404c429085a 0x1484030480b822a 0xe641ca818e80c3 0x189a093c435024e) (w 0x1a621f5c3eb016e 0x147c565452187b6 0x2654131893a8c4f 0x47c0568148901f)) (q (w 0xc943c840ad81ba 0x20860dc87378e6e 0x13a2411c5c10a05 0x4a405448299106) (w 0x1392416c065030e 0xc1419644e583de 0x17842de8b449093 0x99613280a890b3))) (q (q (w 0x21860b080c31211 0x11e2433c3cb08dd 0xf2c1ff486b8c9a 0x99612f826490f7) (w 0x1fb243fcaf50e71 0x26544c148818922 0x226c2968b34910f 0x21f643e83fc911f)) (q (w 0x69a452c6890a1d 0xc943c240918122 0xf864e283e09157 0x2acc1b681350ebd) (w 0x147c505444d889a 0x22b628e89948ebf 0xcc464883251671 0x9ec45d8a4b0c32)))) (q (q (q (w 0x15b4006800b000e 0x162c2c2851f15ee 0x13ba45dc5350a5e 0x19cc34184af1066) (w 0x2b2c248819309d2 0x1abc5958b3f111a 0x141c28f8511162e 0x20ce45d84df0986)) (q (w 0x7fc5e683231599 0x130c0c986730962 0x1abc4468acb0922 0x2cfc473866b162e) (w 0x340058007165a 0x22ec26f8525162e 0x22c1be83b08cd7 0xc0c2e08c72917f))) (q (q (w 0x20e447dc8710a06 0xdf41cd846d12de 0x2b64130828b055e 0x2c3c45f853304b2) (w 0x23ea47ec8330cd6 0x25bc41c83230562 0x2b641be839b08da 0x2446035819a91f7)) (q (w 0x98414588fb11f9 0x7a445f853304b2 0x7a6419866b161e 0xc9c047c38f011d) (w 0x1da2130c0090b4e 0x169a45fc78b0bce 0x9ec45f80690d6a 0x2c3c14581e904c2))))) (q (q (q (q (w 0x98641985330cd6 0x9842d38325011d 0x14cc14581e90012 0x23e419866b161e) (w 0x169c0f4c38f12c9 0x20cc3358b0f011e 0x9861e5822a811f 0x15b42c482c3111d)) (q (w 0xc7a047c8bb011e 0x22b4047466b8796 0x7060e086b6811f 0x239c66d825b0b4d) (w 0xc8c3c148338a3e 0x23e45de488f811e 0x137c29b8b829177 0xc5c18c8747185a))) (q (q (w 0x1e0c28e85a7060a 0x104247dc08f0ada 0x2cbc152833f173a 0x64c2de87ad0f4e) (w 0x22b42ab85a9078a 0x23c3d9888f0eda 0xf2c23387a88823 0x1ecc2ab85a90822)) (q (w 0x12c2208c8fb011e 0x10442c284c3165e 0x223c0c986730f5a 0xaaa208c08f115a) (w 0x2d6c0648a1b062e 0x243c2a7855117c6 0x23c44785f30ace 0x1ecc24884108b0b)))) (q (q (q (w 0x1eb4273849b0b0a 0x23b2208c8ad011e 0x1ebc28884fd071e 0x1d1a2c2c08f0822) (w 0xe3c2d3825b17da 0x239c27e85850ada 0x23c20887af0a22 0x2c5c5768c2c8b0b)) (q (w 0x2b645d88305065a 0x127450685f30ace 0x10443d785110b0a 0x22b40478a4b0c32) (w 0x16160d888028823 0xc7a3a3c1b1124d 0x150c27448038c9a 0x75c0ed84f48a87))) (q (q (w 0x67c1d2831e911f 0x26ac554419f87fe 0x2d52456c305035a 0x1d8c22185790cfe) (w 0x1cac3a9819a91db 0x1e14192872a91f7 0x244c28d48fd8372 0x244e22d819c921f)) (q (w 0x1cac47e80db0b3d 0x1f02491c1351156 0x105c48949278a6a 0x18ba495c65d11fa) (w 0x1f14213842b0ec6 0x4c41768913065a 0x177430c865d1256 0x23f43cc87490f76))))))) (q (q (q (q (q (q (w 0xcc10981550f72 0x24b6491878516ca 0xcb4546830b1751 0x23f43cc87490f76) (w 0x84c3b78b8101d6 0x4d4395819b0292 0x24b6455892d11fa 0x4b247dc8fd11f5)) (q (w 0x23ec04f843302ea 0x1cac47e819b00d2 0x2d9401988ab026a 0x23ee17682250f0a) (w 0x1b5249fc8fd1165 0x4b40ba893f0152 0xc3c15d857b082e 0x18641968331049e))) (q (q (w 0x23ec2f085dd1022 0x1eec11282ed0f8a 0x84c0b588fd0e92 0x24b44918b650066) (w 0x2ebc05448fb8f0a 0x1e9c49fc3b90f82 0x14744604951810e 0x7bc4a888c18daa)) (q (w 0x4ac0bc85a702ea 0x2d94019892311f6 0x1e1417b892d0f8e 0x5e446085a692a7) (w 0xcc49188fb0256 0x24b43e382f716ca 0x5d44a980a10f0a 0xcc49188fb0256)))) (q (q (q (w 0x1792019c78516ca 0x230606a8175186a 0xb1e2c182c705e1 0x5d42f282630151) (w 0x49c095458381aa 0x2a2093c2c70b06 0x115c0be819d1956 0xc447e81270b4a)) (q (w 0xb4a093c41716ca 0xcc41ea82150a76 0xfb418586430b66 0x2a342cd8001170a) (w 0x220c075803f0b2a 0x66c0a481bd0c46 0x182c32886670cbe 0x24ac48989450bba))) (q (q (w 0x105c09387c708b6 0x23f43cc87490f76 0x5543dc81350e56 0x1dbc45582f70022) (w 0x141c3c28b650066 0x36c460812c824f 0x23f40cd814900d2 0x940964215826a)) (q (w 0xc405480a702ea 0x1864198827b07ab 0x23f409382150bba 0xc401988ab0e56) (w 0x66a093c78516ca 0xcc430c85dd1946 0xc409a88fd02ea 0x20040a4421596ca))))) (q (q (q (q (w 0x85409680db0662 0x2d94018813511fa 0x1f1c3318912842b 0xb1c19885a30c42) (w 0x169a29dc41711fa 0x24ac05087c702fa 0x36c01281490bba 0x1ee409a872b11fa)) (q (w 0xc445582f702aa 0x5f6093878516ca 0x1f1c2c1ca4d1225 0x5f409581790b4e) (w 0x23f410a84170a76 0xbdc0aa87b90e56 0x2d9401880331156 0x2a20bcc1270f0a))) (q (q (w 0x9ec5b2803102ea 0x1a4032809e842b 0x1f1c49585dd0336 0x5f409582c70b46) (w 0x1ee409a872b11fa 0x9ec5b2803102aa 0xcc0938179042a 0xf543c288ab05ee)) (q (w 0x1e145b2817904f6 0x27e18a8c248067 0x18ba093c1cd0065 0x115c0ce842b084e) (w 0xad412781890b76 0x186432e832d060a 0x5cc22084030bba 0x4b417680db0f8a)))) (q (q (q (w 0x1e643a487bb0266 0x1cac109876f11fa 0x894054413380d2 0x79c098805b02f3) (w 0x49c09980d10236 0x2b02099c1cd006a 0x4cc0128131044a 0x20b2099c035039a)) (q (w 0xee422b87c1175e 0x23f44068667033a 0x105c09381ef039a 0x10cc176823082fb) (w 0x5f413d82830f82 0xd404380270f4e 0xd40e68ac0842b 0xbde06881868463))) (q (q (w 0x674603845703ce 0x20340be86670f4e 0x854118827b0132 0x73447e8133082e) (w 0x3002099c127006a 0x22ac0998035039a 0x218c11d8c508267 0x18c0c2818b01a2)) (q (w 0xcc3c28133013e 0x32ac053417d839a 0x85622b8417033a 0x8c60c483970309) (w 0x27c0be85e501aa 0x73401987850266 0x1e9c03e840282fb 0x23f405383b304f6)))))) (q (q (q (q (q (w 0xb406d88ab0e56 0xb60e6817d0062 0x73406a8c030bc9 0x62410a812c87ab) (w 0x5f4018802d07aa 0x1e14099809f11fa 0x8c2016c1cd0066 0x945b2811b01a2)) (q (w 0x4cc04f88ab039a 0x140a019c02d0f0a 0x105c66a417d8cc6 0x61422b8097025a) (w 0x27c0e688fd0312 0xcc01687850266 0x85601889508067 0x24fc3e0809b0d99))) (q (q (w 0x218c04187a70772 0x1794031818b042a 0x49c01980d101aa 0x734099809f005a) (w 0x23d428d402d8f0a 0x26e52589588067 0x23f45df409f8a12 0x4ce47e8bbc824f)) (q (w 0x100a10ac8df0935 0x8c639588fd0d8e 0x16d21eac0c9055d 0xad42da44418162) (w 0x17a610d85e88a77 0x179232fca4b105d 0x168c18983171776 0x130c40a48018a22)))) (q (q (q (w 0x14bc3e2881584f6 0x155c4ca882d8a66 0x1e1424e88fd1002 0x49c3e0849f0a22) (w 0x14cc40a852e9003 0x17942b6882c902b 0x14442d1855711fa 0x179418981270f82)) (q (w 0x2c242cb482d8f0a 0x2ef22cbc7c711fa 0x179451c882f84f6 0x23f458488150a2a) (w 0x1f04400849f093a 0x2ebc49d4863824e 0x230635b86d49157 0x23f443187c51156))) (q (q (w 0x218e24e81270f82 0xa3c24e8127138d 0x22ae43181f103de 0x22cc29a88cb0c39) (w 0xa3c45587c51612 0x49c3e088fd0daa 0x218c0f881ef1002 0x22ae261865e90c7)) (q (w 0x187440883bd0af5 0x22ac29a827b0662 0x165c186870f005a 0x1f1458488150a0e) (w 0x1f1c09387c111fa 0xcc21dec8631002 0x23e4099459791fa 0x12741de84d91003))))) (q (q (q (q (w 0x20b21dec1270f82 0x294c42d823d0452 0x49c3e0878511ce 0x2c2432f4229877a) (w 0x20b614c82d28cbf 0x1ec13f827d147a 0xacc13984b100ea 0x22642f281ff0bfe)) (q (w 0x130c32f87c509be 0x1f0c09387c10ede 0x19d45bf86130b86 0x4ca139c7a70a36) (w 0x9cc400413384f6 0x1f043c28233047a 0x14d2114c229024e 0x8a442942739602))) (q (q (w 0x4cc44d4229877a 0x1f12431c1270f82 0x130c32f8c3b1132 0x19d43e181270ede) (w 0x2dfc43182730a36 0x1f0447e82290f7e 0x20043e04229824e 0x2da42d14273824e)) (q (w 0x23f440a85571612 0x200428e865e9003 0x1e1426d84d90f8a 0x9cc26181270f82) (w 0x218e33981929003 0x1efe3e187bf1876 0x48e529812311cd 0x22ae3b786a10bcd)))) (q (q (q (w 0x232e2ff8bf50335 0x2e8c54880eb0291 0x213c39588cb00ee 0xacc5498a8f0bea) (w 0x14cc36a85150bca 0x22ac13d828104fa 0x1eec32f87c509be 0x139c47e87990e92)) (q (w 0xcfc48f87b9107a 0x8a428d86750966 0x1efc5bf85c30246 0x1dbc0ff82730986) (w 0x1f041de88010f7a 0xdbc4874123824e 0x23f42ce88148453 0x23f440a42738aae))) (q (q (w 0x2b642ab87c5077b 0x1f0418b851f1436 0x12ce3c28123024e 0xbfe2a582ff08a1) (w 0x159c3e2851d0779 0x48c09387c10aae 0x147429843bd916a 0x145626f8b33044a)) (q (w 0xf7c06c81d10255 0x22b411880db0f72 0x89c36a87530bfa 0x281429a827b175e) (w 0x48c09387c10aa6 0x1c3c17983250e56 0x1e1418985e50632 0x1ef206cc3bd0966)))))))))) (q (q (q (q (q (w 0x36426184db08f6 0x187428a87c504e6 0xc1418985e5065a 0x1dbc47e84b3077a) (w 0x1e1409181270f82 0x1254312860681b3 0xb5c25880b1053a 0x24da0e8c1ff05a6)) (q (w 0x8c63e388fd1702 0x8c2139c4170d01 0xb4460423181b2 0xb647e82310e1e) (w 0x167c20080b50889 0x2d654683311526 0xec00b85630ead 0x5cc16a82d70af2))) (q (q (w 0x177430588110292 0x1b1c05a86190c3a 0x1eec192872b005a 0x1dbc47e87990e92) (w 0x3643e381230a72 0xb63e284c30f0a 0x18143118a8f0661 0x2c40e8829d0cee)) (q (w 0x2d60ff82d705a6 0x2b1c30c848f0ce1 0xc242f2832d047a 0x12520e8c8fd0566) (w 0x186425883311842 0x2d4307860b0cea 0x23f43a487bb03a2 0x137c44c84e703fe)))) (q (q (q (w 0x3643e384c3005a 0x49c3e081230a72 0xb4a05ac7850ede 0x2bfc36a40d98526) (w 0x137c2f285970502 0x2a9c30c81270f82 0x48c05a849b1496 0xb43e084d90f0a)) (q (w 0x49c493402d824e 0xeaa016c133005a 0xf6415740b5871e 0x1b04281412387b6) (w 0x231a099c345024f 0x864009824f0572 0x48419880ad023e 0x15642df401382e6))) (q (q (w 0x7461e381988243 0x86618983171855 0x13d2009c0130659 0x2ff439640338066) (w 0x1e7a118c4790522 0xae619a833909de 0x141c1dec82f0a65 0x11ee289888688f3)) (q (w 0x239c627825914a5 0x169c12d84fe84b3 0x12ce4108bbc84b7 0x2e143bd45158506) (w 0x165e411819a8a63 0x100a2cecbb914a5 0x5340c245e581c6 0x181e03e83a68bfb))))) (q (q (q (w 0x12020dac1b50f35 0x17b2307c0f50de6 0xff22f6c32f0c1a 0x64c3258cd51372) (w 0x18961a2866a8c1b 0x18e232fc2830e69 0x2fcc197466b890a 0x19de14187f48ce3)) (q (w 0x1402360c2830f61 0x225c30346d58706 0xa0c2f6470f8d7a 0x17b63d887b70f52) (w 0xb8e171856916e9 0x77a3a4c0e90521 0x192c0c94753818a 0x84401788428edf))) (w 0xf740878414805f 0x58c322421186a6 0x79b82c2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,3568508561317665567577733187623580626793447434),(14,1094496220117393614),(15,9298276038911934242894),(22,14362787926),(23,126457730105511),(25,58830449360938),(44,47193029763937394875020568141133643786),(48,1085488470032752779),(71,1139547611097399503),(72,510079659085119510680716787846),(73,6715299469140554866704),(77,68727262249020),(79,563013732679901244),(86,86448526675461624815624211),(90,14832754886),(93,8117414157133615882380),(99,133605830647955),(108,170436315242534),(112,1012654900665982928595003260938),(114,409875396994261017),(125,716156463526002742),(129,6752197464743073595422),(133,1117010919182229575),(137,544999332760977440),(144,563016481593196636),(145,8080642294215360282803),(146,1035914785914806322),(147,48384350666774),(151,65288783476248604570755222),(153,463919145969901590),(160,163418362162067680691423887366),(161,222849155601896803509655912454),(164,1288047087694594070),(169,8080385559347973898273),(171,842260551895662625),(173,842260002139848737),(185,1288047087694561294),(188,6826056503580221866120),(190,353),(191,4612194984015327363104),(193,708174244735740890134583304224),(198,66497856824778177679360139),(201,420),(204,1540279456911474758),(205,1288047087694594062),(206,193520221224992),(207,57496048109911269118111202800784588822),(208,3394610785512663367712),(209,1121528813870399654),(213,10551785325185745502233),(218,157232243326993),(222,1558296054712582170),(224,204817),(225,136351925338201),(232,56826525286097205461708644909418889222),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,14832754823),(245,99515601338502),(249,37783396502000237560561704),(252,255045873673483131460744527882),(258,10847144912192706764806),(263,100066833784966),(264,8966158069548157690003),(266,1035952723563503758),(267,7302553858654636807934968194465862),(268,9335133469124001595504),(271,2914833282518483197974),(273,1040418382992457758),(276,486447589735653418),(277,1558296054712647706),(280,6937123890990246386647276030976070),(284,1342130966025822218),(289,102266125508746),(290,1558296054712647754),(294,901329760961728956335557001259),(298,63140865388219903370051416335550316610),(300,1139543212648317114),(301,9335115480016877224109),(302,130304208887976),(304,12765664863547799822362),(306,851275448067432584),(313,119305400483869),(322,279804675123363607700318855202),(328,1540279456911376406),(333,1378131176279400466),(334,1378164161628233746),(336,393241),(338,517972787932479526),(341,837769598330101906),(342,1089973376620331187),(343,1089971177462849682),(344,1089973376486105234),(348,199027308986435),(350,9187577560622870315190),(355,1103501218134016168),(357,9150548930945954291766),(365,102266997989522),(366,1080990366620844071),(369,9187573055923462529205),(370,65288746528717261354746001),(371,136350046027809),(379,66496823744058005826723980),(380,136353804386393),(383,9039999091788108751027),(391,307039355139001662269479469084),(398,139100905865373),(399,1540278906820018198),(414,1805998431794692162),(416,2028456387322359815825276063072266),(419,103375480398456633684475911),(422,12027664488512367419398),(423,12027736546106405347334),(424,12027736550504451858438),(427,8671010166567827783815),(443,9150666051479267623085),(452,129206509101195),(463,1247046469598402444111371694857565554346160134192789567782743683227720),(467,1504245711217672206),(468,1022419930287661190),(470,968387732895309959),(471,113813011087375),(478,16175169568),(483,247615514129579594972783525894),(487,12618090908207934595091),(489,12470404365078758055954),(490,1089987120515678387),(491,12470512453668838203410),(496,8929260079450982867150),(501,2028471242300341508532294832439302),(510,1540279456911474710),(511,1558295504352788506),(512,17594266599438),(513,216190376380383246),(518,100066161770529),(520,1139547611097399374),(525,981902380672598215),(528,117660227666009),(529,711652312129151006),(542,981883686357368922),(543,68722698223645),(544,282280554021248159845097685015),(545,68727597850712),(546,3691397142),(550,5131994389537594796814371133841422),(567,50583642456090),(568,100954161428869262558674958),(569,1540278906819895321),(570,8523413693780991590534),(571,491551),(572,16174129184),(573,1121528814138736847),(574,12765709898993713274909),(575,4243233078744013463607),(576,10551929453568162258958),(577,43432857034774),(582,8121122904),(585,194620672491619),(586,194621209395299),(587,10551929453568162258970),(589,15705358563),(590,16242229475),(591,16242262243),(601,16241279024),(604,1040455772025569414),(617,13282160193960348811304),(618,297137347494716228791800496162),(619,13282196226605859799080),(625,136355617013990),(626,136355549880501),(628,416),(629,9335174031206992150696),(636,8892389103251701981326),(641,428),(646,1819515829424570412),(647,1639378441600868396),(650,16241279089),(653,424),(656,8523382168583599734931),(664,7890456553809844866339234337972234),(667,132506990739505),(669,282280554353289553171869614098),(673,63779392602162),(690,846853145309220565352855535686),(695,9335169527061367193780),(697,9298276039463032750258),(705,562999987106349088),(706,270246216292581401),(711,139103993348315),(715,17594266632206),(718,139104396075177),(719,17594266632214),(724,63779392733266),(725,14351864145614343323654),(726,120410415939723),(727,14499438098204019736582),(728,10470162465),(729,14315123789751604543522),(730,282280554021248159845097685010),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,3449143),(735,68727262249052),(736,3514655),(737,3547439),(738,563016481593065532),(744,3449113),(745,3514649),(746,3547417),(747,16107651151),(748,3416349),(749,3514653),(750,3383583),(751,3221569574),(754,2029358038484431085582),(755,56628540211214),(756,2271889873848535090615370587144226),(757,33853944816827836330737698),(758,623994323392716757737153200160),(759,3187043),(760,3186983),(761,1139547611231617208),(762,3186987),(763,1787984033285210178),(765,8389328925),(766,56826413324833400558870668),(767,56628540162062),(768,7583793184),(769,1117010367546597430),(770,3186995),(771,1504245711217672223),(773,3383607),(774,8080367507011749019670),(775,26297162157928485549760526),(777,3547447),(778,9150404784419448447030),(779,711649014735487006),(785,3547457),(786,103367400792108542871592982),(787,76473487400254785128300658),(788,3318099),(789,1824012830304174146),(790,1035908187906162790),(791,1837523629186285634),(793,2068998919981883390543564107759622),(794,120410416398475),(795,66528037625944),(796,563013732679901276),(797,3481935),(798,3514703),(800,3187027),(802,1089951383434608754),(803,12507189738243388162054),(804,3383639),(805,3449175),(806,3514711),(808,3383643),(809,264946977058585738679398121486),(810,532359555005559852862892752910),(811,3514715),(812,1585335794216992797),(813,1080944184179867760),(815,131951998935070),(816,8121024600),(817,3514721),(818,702641815480746017),(820,1116972981198831736),(821,563013732679901273),(824,96723363809133163582980128),(825,3449191),(826,3481959),(827,138554572242993),(829,86445796998760748584001558),(832,68725382578205),(833,3416427),(834,188030850195478),(838,1032479775976032704315389599826),(839,37480832969646964994277410),(840,396364600662482975),(843,1139531660124684320),(844,1040449725517127830),(846,3416435),(847,3449203),(848,13893156879),(849,27506272499040244306853919),(851,37783396492987540009615392),(852,9298212923638247186507),(854,963883580156223566),(855,98968060395688),(857,136354878382201),(858,14832754830),(859,262161),(860,66528037503008),(861,127007485706375),(862,1288072926284996630),(863,409845160357371918),(864,131955220398129),(865,4243215057748501389391),(866,9335174031210079535318),(867,963870386419859479),(868,1135020366264770638),(870,16175046832),(873,113259361976353),(874,129758144053387),(875,981897978128842767),(882,132506923385005),(885,810742502202212376),(889,1292580927314640918),(899,139104865886438),(903,2914918868503589281814),(904,138553096110173),(912,299613227610234528381664591906),(923,16241279006),(927,819735405792378934),(929,102264380407942),(931,1288077324264357913),(932,12617969311017995788313),(933,1747451636638875714),(935,981864992377716826),(937,806238351946498182),(939,34456821063449881121734662),(941,126458535788751),(943,1139543211641249949),(945,15089999657227509891106),(947,1135006073687965820),(951,343),(973,8929210522808557289586),(1022,1094495120471548102),(1023,136355549659256),(1025,1932092074401251350),(1026,13892935819),(1027,1117019161626460249),(1028,1837523629521780761),(1029,972895730905047175),(1030,29058531360),(1031,136905372786861),(1032,3449209),(1033,544997684231733280),(1035,118761685901447),(1036,1094503917638443206),(1037,3383599),(1038,409875946682949654),(1039,4464580488581160943638),(1040,16241279009),(1041,287),(1042,4464580496829713006630),(1043,131951999713310),(1044,381),(1045,1058472916629209118),(1046,1396179110094749715),(1047,1450016),(1048,1058466873409683663),(1049,1139543212648317101),(1050,127008023109834),(1051,9150666051479267893455),(1052,13892804747),(1053,15772278926),(1054,3547423),(1055,118211392708743),(1056,1360143716006101034),(1058,21475762208),(1059,1080983767806247005),(1060,21476384800),(1061,2482463),(1062,13892698183),(1063,113812742332561),(1064,13892116495),(1065,15772434602),(1066,1094477525801844870),(1067,8043712770668483002454),(1068,1292580925502439455),(1069,139104396075240),(1070,1121523864993988761),(1071,1139547611231568050),(1072,120409073836179),(1073,359),(1074,2892097),(1075,517964540790104090),(1076,86322065752154),(1077,15827824379233628250182),(1078,1134987379708313724),(1079,837756952402681990),(1080,139102919450778),(1081,3481903),(1082,62124957368334),(1083,202317723697256),(1084,247724370334842902),(1085,12765664862997775466522),(1086,1292581477406097430),(1087,9335137963375833579550),(1088,9150638968851158327395),(1089,3416445),(1090,12215115830),(1092,1058470171944542378),(1093,986407080079843475),(1094,1139547611231699122),(1095,199018785882147),(1096,3416411),(1097,127008023109774),(1098,1139547611231748312),(1101,16980517040),(1102,8486484121853924925523),(1103,69823804902845404135481366),(1104,8633787858466026315806),(1105,136905372336297),(1106,1747464832657760300),(1107,8080394566547161645196),(1108,16175136941),(1111,3481969),(1112,16174678121),(1113,21475098641),(1114,16980541628),(1115,16174678125),(1116,118211392684167),(1117,16175136800),(1118,8892371099301170503862),(1119,1035930181090803726),(1121,113809588076679),(1122,138555110105277),(1124,264949393987766173110248816646),(1126,837748151007035408),(1127,206716307144729),(1128,9298275992726473170974),(1129,16175169585),(1130,1630414672786972770),(1131,170431214968854),(1132,1612345298024710199),(1133,129207784136843),(1134,118761685377159),(1135,129207314800782),(1136,129207784038539),(1137,11031603344631304355874),(1138,16107815056),(1139,1139543212648317098),(1140,13355929156955920539687),(1141,8966135548799832473746),(1142,511805451490984387251145705099331652354082),(1143,8486470663288824971398),(1144,1094498968963571890),(1145,139102919475402),(1146,3481963),(1147,170431214968882),(1148,16175136817),(1150,14362001441),(1151,1058466323049865370),(1152,16107307057),(1153,14020088508102268911676),(1154,1094495120404332698),(1155,968389382498336903),(1156,14698561690),(1157,9298280542513911357656),(1158,120410416398478),(1160,1288047087694594065),(1161,1585335794418778144),(1162,73450582456316567458594962),(1163,233649442471950),(1164,127248408177052279909048358),(1165,1094495120471548054),(1166,139103993290906),(1168,136905573990569),(1170,226507784183837),(1172,16174096433),(1175,481935743771099215),(1176,68725584314442),(1177,2028466290842674116885172300431366),(1178,1099011915513651410),(1179,175930249314333),(1180,13356005721448725102666),(1181,136905372786864),(1182,1855615545748684832),(1184,16175136989),(1185,1558314196654440474),(1186,3394610785512663023642),(1187,1139547609687875765),(1188,139103993348303),(1189,1085494518957400233),(1190,1837523629186342978),(1191,13892698187),(1194,68725584363552),(1195,55616491349509745386070151),(1197,120410415964299),(1198,1044935180919889974),(1200,118761685926023),(1202,13893189767),(1203,1035946675981140174),(1204,1035946125889749081),(1205,126458200187082),(1206,1630427866926506058),(1207,10604380193),(1210,927841589400092687),(1211,1121529913046130869),(1212,9187564043226314358990),(1213,1040455772629557383),(1215,1139547611231781084),(1216,129758144356491),(1218,1121529911972389045),(1219,1135043461848514770),(1221,986403780672577675),(1222,1612416766616289350),(1223,1396163716932059167),(1224,132506989699121),(1225,1040450275608510671),(1226,136905372827879),(1229,1085497260689260576),(1230,767614104159990935534042480678),(1231,136905372786909),(1232,1040449725516931207),(1234,491552),(1236,34760307072599182939512861),(1238,1139544860908806301),(1239,118211594018951),(1240,3506207),(1241,1139543212648267957),(1242,1139547061408899292),(1243,66497856865312223794495628),(1245,129758144512221),(1246,972895731106177177),(1247,139104060145821),(1248,1666456664415027250),(1249,14942425704639981224002),(1252,9298276039463637147858),(1253,1094504467595583690),(1254,1044962120432017577),(1256,1058466873409495179),(1258,916177787583101432530488442964),(1259,132506923581659),(1260,914318695018381448),(1261,13318999609771288756258),(1263,103916332474506),(1264,1139540462862295195),(1266,1040450275608019079),(1267,1139544311555645621),(1268,63475173277808086433841299),(1269,1089992070801309898),(1270,1121529912375042229),(1271,118761684885527),(1272,120960977158219),(1273,129207784677578),(1275,1139547611097555175),(1276,1044962122311057576),(1277,139104597450972),(1278,16175161576),(1279,132506923581647),(1283,1612416766616059942),(1284,601707171482019217629267410998),(1288,139104396075113),(1289,97318256050320),(1290,1139547611231641815),(1291,932325396946477086),(1292,15906595026),(1295,1139547611231822044),(1296,1139547611231822043),(1297,15772278982),(1299,127008291610831),(1300,1089992070801309903),(1301,1058470170803519626),(1302,13208413748962376736809),(1303,120410080518298),(1304,13651153627726985224245),(1305,1058470171944542394),(1306,129207784562827),(1307,1058472920723677391),(1308,132506654736553),(1309,11437508310083813433366),(1310,29922832695026112912244742),(1311,1612398074985767010),(1312,116006866083914),(1313,63140865398124028221031242144504414274),(1314,1094495119531794579),(1315,16175136971),(1316,1121528813870309583),(1317,413),(1319,136355616964811),(1320,113812742193227),(1321,139104396075184),(1322,163424407602926079720237907974),(1323,14698537102),(1324,544759813907237043329574289551),(1325,1044962121035997319),(1326,8523368657784717525126),(1327,1121523315305160857),(1330,12618090910408166268950),(1331,5903674262249538740366),(1332,13208386729564038815782),(1333,139104597287100),(1334,1139547611097432281),(1335,1121531013564825817),(1336,136355549880497),(1337,9150679567226556440774),(1338,411077715929231053555777610326019267510278),(1340,6973711533054328791094),(1341,131953610326070),(1342,113261912399926),(1343,6715331001493094449206),(1344,131953609793590),(1345,563016479981961241),(1346,1094503917571096746),(1347,87420973432966),(1349,131955221250102),(1350,175930249486368),(1351,1747451634491203618),(1352,122407096840658888262115334),(1353,1819509228529131554),(1354,819754099772031030),(1355,113812741644303),(1356,120960977551507),(1357,1139544860908757149),(1358,16175161520),(1360,7637771786870221488182),(1361,8117409665079062012051),(1362,7637771781922016583734),(1363,1121529913046163637),(1364,10551947455322220896270),(1365,13208337187767973437495),(1366,127007485845639),(1368,127008760782983),(1371,1040455773166624934),(1372,1044962121573064870),(1373,1062978719843827884),(1375,409871001766641678),(1376,792721505884709000),(1377,131955221053470),(1380,9187577560622870315189),(1381,1089970077414260850),(1382,102266662387880),(1384,3651269535540843043352774788104222),(1385,1094503917571063974),(1386,1094503917638443174),(1388,1139547611231781052),(1390,131956026753114),(1391,119859250954333),(1392,73450730012249808406995078),(1393,8855491084563197567006),(1394,8486321992267675230262),(1396,9150666051479267508390),(1397,990912328102027403),(1398,1139544861982433437),(1400,1116991675178483832),(1401,8892141388778314014750),(1402,9335174030106943537182),(1403,136905372410025),(1405,1139544862318485692),(1406,1121528813937426601),(1407,16174653585),(1408,29059588128),(1409,990912328639144093),(1410,1135026963468754974),(1411,73450914551752541345202310),(1413,13355924648408021327914),(1414,129207314800775),(1416,6715326496793754263686),(1417,13651113095330339184727),(1418,76473708765689471985008826),(1419,124806650757288),(1420,98967590600871),(1421,1693419988130340967),(1422,1099011914909573335),(1423,1094495120471548039),(1424,123615100178952994481725446),(1425,990912328102273181),(1426,8486430102296889712670),(1427,1089990971020664967),(1428,1094495120404078731),(1429,1053941280395296874),(1430,98967590625448),(1431,1035941176207327271),(1432,1121528813870399670),(1435,8928908745346887942176),(1436,1085469776858718353),(1437,963872585443115031),(1438,8486186851288941322263),(1439,1035926881885814886),(1440,1117019163639873575),(1441,133605361377434),(1442,1396163716931960863),(1444,175929444237344),(1445,9187573055923462799541),(1448,623987673119901105771829149728),(1449,6936696433977169445009),(1452,837769598330101899),(1456,11143175551486863441958),(1457,15053106169082238591042),(1461,127007485730951),(1463,1914089222441812010),(1464,1058466873409659027),(1465,8560329705972183736487),(1467,139103993192618),(1468,132506923425962),(1469,132506923524266),(1470,136905372786797),(1471,432),(1473,4026925088),(1474,117570471175457090184601610),(1476,139102986346675),(1477,1139547611231649980),(1478,29058629664),(1479,1612416773058781222),(1480,891425031574052344718489354278),(1481,13208954221050171277350),(1482,136905372819687),(1483,170427993702441),(1488,549957784193497929607120731413282958934050),(1489,14942159955973921456143),(1490,950361788171845811),(1491,1040449725517127703),(1494,1139547061408899291),(1497,111829881547431942942285874),(1499,131955220398112),(1502,393248),(1503,925728),(1505,139104396075057),(1506,139104932561077),(1507,1010267275345448851108805279782),(1508,487304290122605574901487157182466651111458),(1509,1135043460169924701),(1513,1135020366264647741),(1515,13208332681419566997559),(1516,136905372278929),(1517,65889777709046191922167814),(1518,127008425828559),(1519,1085496717980688557),(1521,1139547609419391129),(1522,139104395567249),(1523,1085466478256726161),(1524,12618469225971206258775),(1525,117660227412057),(1527,12765709907790410670106),(1528,1135026962529230864),(1530,1342130966025822235),(1531,15052993575241854238749),(1536,720662261774008456),(1537,6383294111765278867592),(1538,76472675437228434505547921),(1540,6235720156976579199116),(1541,6309507128873035325576),(1542,309515236398254127625273671714),(1543,981886983952621703),(1544,9297978718315480530976),(1545,720655664368648241),(1546,55617266144289887205113992),(1547,76472675473257231524511897),(1548,1396149423280922662),(1549,132506654679185),(1550,55616380669045303061651592),(1551,206716307046487),(1555,16107815098),(1556,1121530463137374361),(1557,1080962878159519856),(1559,65889777961272512348520488),(1560,5111711970866114490478215791067284),(1561,9003105606937009922230),(1563,13873068568094002593908),(1564,128105185681579),(1565,13208386729564038815799),(1566,74962256293718160368271494),(1567,113262181203983),(1568,10604445729),(1569,1117005967486820430),(1574,9335174031209273950360),(1576,8154226577188200743051),(1577,16174899376),(1578,1085494518219399344),(1579,113812742217867),(1580,1022435325195247754),(1582,1058470170803527819),(1583,8633913946610403524687),(1585,1117010919181975702),(1586,981886983817388059),(1588,1040455771018895529),(1589,8670987639219748421766),(1590,1094495120403980427),(1591,1135024762164027481),(1592,1094495670428688586),(1594,136353804664921),(1595,129202415288454),(1596,6494033124652764766344),(1597,166033839439910),(1598,12282167329),(1599,12483493921),(1600,129206508986507),(1601,120410080518283),(1603,56825306493165181198278796),(1604,10604478497),(1605,113260301500449),(1606,1139531116342124698),(1607,126454441230369),(1608,711649014735487009),(1609,86871821565985),(1610,203417369329699),(1611,6493961063209630810252),(1612,1139547061341741286),(1613,599232500292500697545736077446),(1614,14906410418417147592736),(1616,21476286496),(1618,1135009366786375712),(1619,9335137998015013822650),(1622,10201727009),(1623,856725236946700783730016108570),(1625,12483543073),(1626,12282216481),(1627,1094498968694874259),(1628,120960977617035),(1629,1090001416717295830),(1631,166033839407118),(1632,1396179110094872614),(1633,7637672709877644050571),(1634,11438062316066542846002),(1635,116010557571221),(1636,70730204155700334916419614),(1638,131951999180833),(1639,119857371365409),(1640,128653464518689),(1642,6174736416),(1646,1396172513025007638),(1649,8707921659766498492554),(1653,73450582442805770187129014),(1654,21475762236),(1657,708176662587380121594640662619),(1659,1035927979517337616),(1660,1040450275608043655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32223dcc41f0339 0x41c08147bd991a 0x1efe2b3854e8207 0x17923e2c3951975) (w 0x64433d41b18362 0x17a625185e88bcb 0x169a072c1b301c9 0xcdc1f5467b8a3a)) (q (w 0x8c61fa823087d7 0x2c7a359c5750d65 0xc4c58b47c78862 0xe5456c4801862e) (w 0x9f42f448158b4a 0x200640085a49087 0x10540ac835903c5 0x221e1ec8c6d1686))) (q (q (w 0x224a44bc3b10039 0x14ba44cc4751562 0x214c28985331872 0x1bd407187709157) (w 0x23066188188915b 0x66a463cb590485 0xaa42aa48cb98ca 0x1aa43e948fb87ba)) (q (w 0x25fc13386ae8d53 0x3222487c88d1716 0x239248fc1a90316 0x99c4bf40a38146) (w 0x3fc60e49239716 0x1ed46218812924f 0x1eda409c7ad0f62 0x1f43d8492b88b6)))) (q (q (q (w 0x3fc065492d8e6a 0x1c2c1868794927f 0x254e2b58a9a92a3 0x17a2495c92b0f51) (w 0x1940c549598e42 0x13f412e850492bf 0x25c61c38c8292c7 0x14024b9c32712dd)) (q (w 0x15a4564450193be 0xc40e5812c92fb 0x26265b1819c9307 0x16ec067825102e1) (w 0x33e19e862f0b96 0x13c20b8c46d0cf5 0x3442fe425183e6 0x4c4162812c8b97))) (q (q (w 0x19ee2b38920858b 0x1b6249ec4251279 0x13aa4cbc6e1098a 0x18ec28d49998cf6) (w 0x1ce421286e69347 0xecc0278a5c934f 0x724d5c817106a 0x71c37049b9920a)) (q (w 0x271e0028ae0938b 0x13aa12dc51904b5 0x2e2c2f9867b0586 0xe3c41a801c89d7) (w 0x273e61985888be7 0x274e3c684910f15 0x135a4eecae50eed 0x18f41d349df8cfe))))) (q (q (q (q (w 0x13b43398bd693c7 0x268c1d385ff0326 0x17e411c49f5868a 0x280e1ec89ae9403) (w 0x26ea275c92309d5 0x131461d49238a22 0x21408081a69377 0x28162618a3e8203)) (q (w 0x1c4a505c2811019 0x1eea506c7e9061a 0x12843e487db1626 0x1ac39a47bb894e) (w 0x944614a0f8dba 0xafc5358b889187 0x159c40a4a1b8582 0x16841c88964902b))) (q (q (w 0x286c158856703d2 0x32943c34a1b800a 0xc41328320943b 0x28740d4896f123e) (w 0x25941bc8393181e 0xa7c1918a1b064e 0x105c08382e905be 0x28961bd8a2a84cb)) (q (w 0xc8451fc91f1439 0x2872526c4e103da 0x29342998be712de 0x293635b86d0943b) (w 0x29762998be712de 0x1e3c3ca866b0f19 0xe4c6078a1d14ba 0x25942ab83790722)))) (q (q (q (w 0x16242a4897b144a 0xc9c14f82650b16 0x41c16f8a1b0006 0x28fa132c32305d2) (w 0xc8c60789650726 0xb0415f8589082e 0x1413282b11452 0x41c16f8a1b064e)) (q (w 0x1b42132c32305d2 0x992158c78f0782 0x83401741e983d2 0x1e3a017c1e9040e) (w 0x296a0f4cbbd0506 0x1c4009420789b2 0x108459d87250802 0x1e2437787810e82))) (q (q (w 0x174c0178b7f0c46 0x99619185030b82 0x1aec04383230561 0x31f41324207840e) (w 0x2d42017c327005e 0x25dc60780d7030e 0xf9c24d897f0646 0x288c1c8839318fa)) (q (w 0xe3c04681d306f2 0x20fc4b28431078a 0x4541aa89071172 0x81c002802f1016) (w 0x21c4ec83ac805f 0x305206bc1a90062 0x10cc17241d385c2 0x32240e98c03000e)))))) (q (q (q (q (q (w 0x21c01880d7064e 0x41c01781a912e6 0x9a41ca818a81af 0x454483406780ce) (w 0x35e06b8c7c820f 0xdf402e880500ad 0x165202ec0831072 0x18bc2b0848d07de)) (q (w 0x1ac430c832b0ec6 0x1a4c29584cf1496 0x57c48a41159496 0x81e5a1888702b2) (w 0x9960a38081034d 0x9a625c840911d5 0x68e58c8b170345 0xb2158cb730975))) (q (q (w 0x1b9412142c19126 0x2bf2121cb7906f6 0x18c64b42df89be 0x43434c42e18516) (w 0x23404581e307ba 0x72413242e59126 0x102c25b8cea84cb 0x12dc060841485d3)) (q (w 0x23ea060c54f0aa6 0x15fc20582e9096e 0x1d8c4d240c18182 0xeb63ed875d05d3) (w 0x25621f7c1c5177d 0xaec12783f306d2 0xfce5de848d0cc2 0x1d740be819d134a)))) (q (q (q (w 0xfbc21781c50f46 0x26941f98b3682fb 0x10bc0e287a30eba 0x5f437f43f38dfe) (w 0x102e1f786fe82fb 0x1e6c210c3db1211 0x10be4ad883f0c8a 0x1f6c3ae8a8d1939)) (q (w 0xc1c0b887188867 0x26945de83051526 0x186431584330ff2 0x33545258429085a) (w 0x7143ed87a30eba 0x102e20587f10dfe 0xeb44c44433890a 0xeb60e287db0f46))) (q (q (w 0xc8c3e184730ef5 0xf141d687b3085e 0x115c34087191606 0x71428186630c9a) (w 0x189c29943ad84fe 0x1fe44a3842f97b2 0x1e443fb827b075a 0x102c21982a108ae)) (q (w 0x1e420bec17d0dfe 0x1fc21d6c77b0646 0x5f637f817d07de 0xc3c3fb82b3085d) (w 0x9ec13e827f119e 0x64c15089a51022 0x1f6c3ae89ad0aae 0x1fe422e871908ae))))) (q (q (q (q (w 0x7145df87f108b6 0x7fc60c43ef8f22 0x24ec31787e50b76 0x16f413d827d04fe) (w 0x26943fb8429085a 0xfcc66a81930542 0x1fc43ed87a30eba 0xfbc37f81c5177e)) (q (w 0xeb40be86ff0f9e 0x335422c894c82fb 0x9fc5de43ad9012 0x1bfc0e086de87df) (w 0x2cc1ff417d82fa 0x140c32b813d0b3e 0x116c44d87f88383 0x102e03280a487e7))) (q (q (w 0x6f409d8719039a 0x9ec52b87cf07e6 0x5f41d8836d0966 0x14543f885030cae) (w 0x10a618289a487e7 0x34409680970bfa 0x2aa43c88719039a 0x191428185c102fa)) (q (w 0x100406d8083010e 0x10b641083f300d2 0x3440968097114d 0x14c45474097839a) (w 0x1e8c3ae83070646 0x4e43c884770fb6 0x10b43e780970e32 0x20c043864502fa)))) (q (q (q (w 0x100406d8b7f101a 0xfcc034819b026a 0x25e28185c11042 0x19643e788710ff1) (w 0x208420b819d08ba 0x6241828476885b 0x10b438c81cd01a2 0x25c20b819d08ae)) (q (w 0x20c0cd8645026a 0x5f41f98069010e 0x140c33185c11042 0x7340188ac0812f) (w 0x19c0c0806087e7 0x13402780351596 0x191402d80a50152 0x73406880d507e6))) (q (q (w 0x6061828b5280cf 0x5f40e68067134a 0x203413d85150fe2 0x1f40cd813516fe) (w 0x170441080970f66 0xc1c02c40678a06 0x2fdc54985c7019a 0x2c842db85ab0c5e)) (q (w 0x9f430383610036 0x33a02cc139015e 0x2a34186859907e2 0x33423387f8819b) (w 0x114c22b8cd5076e 0x4ec3e7805906da 0x4d405780670e32 0x120c406819b04fe))))))) (q (q (q (q (q (q (w 0x186404b87b300fa 0x176c2e0863d1106 0x140c2748a4b16fe 0x4743ed87a30eba) (w 0x16604a817d1042 0x208402c86b70dbd 0x19e1b6894280b3 0x1d2202cc0590e6d)) (q (w 0x3b40cf4097884a 0x115c34b40cd879a 0xa5c1e48544819f 0x1a2434585ab0bee) (w 0x86c293850f0d1e 0xd9401f801904a6 0x170c53482790bbe 0x1a7428d867516fe))) (q (q (w 0x5f6248803309d2 0x26aa04fc559013d 0x12644eb419f86a6 0xa5e569805884a7) (w 0x8aa1e4c48b0265 0x1d2a115c48707f2 0xc9463f43f188b2 0x205402c43f39882)) (q (w 0x10b619f884e884b 0x1db2217c8f100b1 0x1de2036c6cf00da 0x2942219c6fd01d2) (w 0x293c1d84459867e 0x12162aa805888e7 0x12ce1e2848f0a7a 0x16222cc4590969)))) (q (q (q (w 0x744bf44cf90be 0x14564e380588a1f 0x149e4078b4b0345 0x3a298c07d0b2d) (w 0x4f4066400f838e 0x14f603786d0819b 0x1ce22a4c49912f9 0xf6402c44238846)) (q (w 0xa7e14f805887b3 0x162151c2a300b1 0x15ac02c454f8ad2 0x15462a880588aab) (w 0x1622a9c55300b1 0x14e42b844998932 0x15ae42a80588ad3 0x16224fc539093d))) (q (q (w 0x151c02c454d8a9a 0xabe29c82ae8a8f 0x1621f3c53907cd 0x14e41f245678ace) (w 0xf7e1ef805887cb 0x1621eec3dd00b1 0x14e4156454b8a96 0xaa61548058855b)) (q (w 0x162153c2a700b1 0x14e424e4571920a 0x16264c38058893b 0x1622c5c97f00b1) (w 0x272402c4595930a 0x171e40c80588b33 0x1622edc5391215 0x1ff402c45fd9396))))) (q (q (q (q (w 0x191650a80588c4f 0x16232cc53913d5 0x27b402c466b9442 0x1aee52280588d17) (w 0x16236fc5391369 0x245402c46ef94e6 0xaf615e80588dff 0x16238ccaa700b1)) (q (w 0x223402c47379412 0x15ce2b980588e93 0x1623aecb1f00b1 0x2b6402c477b963a) (w 0x15be29c856e8f23 0x1623cdc8eb00b1 0x2d0c02c47a39652 0x1f0e4f380588f67))) (q (q (w 0x1623e7cb8b00b1 0x2a1402c47db92ee 0x1fc649a80588fcb 0x1623fbc5391759) (w 0x32dc02c47f9989a 0x201629c8b148ffb 0x2c9a3e2c5390f89 0x14e464d48158a72)) (q (w 0x31e06380589033 0x16200ec01d00b1 0x246402c482198e2 0x7e29c801e90ab) (w 0x1621f0c53907c1 0x1efc02c46c58d8a 0x217e44a80588f7f 0x162443ca1f00b1)))) (q (q (q (w 0xbfc02c488d95aa 0x225629c8a2885ff 0x162171c2e300b1 0x225c02c47c78f8e) (w 0x8461088058912f 0x162467c99900b1 0x254c02c48eb9372 0x24164be805891e3)) (q (w 0x162485c90f00b1 0x23ec02c467b8cf6 0x17ce2f9805891f7 0x162103c20700b1) (w 0x14e43dd42e585ca 0x9a613480588f77 0x162275c4eb00b1 0x14e41ea490f9236))) (q (q (w 0x14e64e7805887ab 0x162060c0c100b1 0x2c1c02c49159406 0x94e12980589233) (w 0x162287c50f00b1 0x152402c45278a4e 0x15260e688a680b3 0x632453c8b10af1)) (q (w 0x12445b7418d80a2 0x107c3e8491b8a36 0x1e0c1148786926b 0xb8c24d87da8453) (w 0x1e34152878a85c7 0x2ec0b4818a8fb7 0x250e2628a6882d3 0x3352142c3bf0509)))))) (q (q (q (q (q (w 0x6bc399494d95be 0x1a043bf47158e2a 0x256622b8cd492a7 0xc943914973882e) (w 0x6be3848973035e 0x29f2139c2730e11 0x28643bc84050756 0x25de2d3851d0722)) (q (w 0xc1428e86010ef1 0x2e0c29b877892fb 0x25f42d0857f0c02 0x335229bc977060a) (w 0x105c29b877108ba 0x10c437681bb035e 0x1bb40dd89530e12 0x6ee20b87090862))) (q (q (w 0x1df42d0c4170d2d 0x6ec0df82730efe 0x6be3b48709035e 0x6ee38484170bf5) (w 0x29b43be84570b41 0x1db2139c4570ef2 0x6bc13983b9112a 0x1c2422e877108ae)) (q (w 0x19620d7c709037e 0x3352139c37f08ce 0x105c0d78709037e 0x6bc0dd877e835f) (w 0x6ee221877c835f 0x62a2d0c76f14c9 0x19660d781550726 0x61a44ac4170375)))) (q (q (q (w 0x19641888cc70726 0x6bc0aa8b231606 0x105c37681b312b2 0x15dc4c887788cb3) (w 0x185404f81b91706 0x1a9418283190efe 0xe4c52587770316 0x28bc3be837f0722)) (q (w 0x55420b843108d2 0xbda4a9c659035e 0x11a451783e50726 0x55432c89531212) (w 0xfc43d4659835e 0xfc42d5813f0336 0x3b40798cd506c2 0x140c32b85c10b42))) (q (q (w 0x193411881b912a7 0x1cf43b9802d0a06 0x1dc439184170ed6 0x2a9409480a092ef) (w 0x1b3c03280bb031e 0x1de41dc83c10eda 0x1dfc22b8a790dbe 0x10c40dc895519aa)) (q (w 0x1c8c0d7841712ee 0xe644db40bb8ee2 0xc6423685a7128e 0x6cc60881af086e) (w 0x19643b880bb0dda 0x2ee3b48723082e 0x69c050805b01f5 0x6ce442840c8253))))) (q (q (q (q (w 0x4ac2d28225058d 0x5d40bd80fb1306 0x284094805b14fe 0x8b44ae4129814e) (w 0x305c60e8a95044a 0x3ec53f873f180a 0x22404080850eda 0x305c54a40fb8252)) (q (w 0xc401a8a7f180a 0xb0c17840fb81f6 0x4ae09a85968253 0x179a0bdc1bf0e35) (w 0x2f942d8422580d2 0xb0e0df870a845b 0x8b4163c46d0ebd 0xbc64178a52845b))) (q (q (w 0x10363c98beb1299 0x8b6116851f0779 0x14c21dec27f1791 0x31e20d6c1ad0276) (w 0x11b4644428b8516 0x196620f86368b2f 0x1c4a442c61316fd 0x21f40b94947837e)) (q (w 0x1bfc06387b290fb 0x10bc17f877a818f 0x73c05042ff818e 0x1054483802300da) (w 0x5240cd80db00d2 0x57c2ee87230366 0x1f1c20b819d0cba 0x58c39b83970eba)))) (q (q (q (w 0x16243d9813502aa 0x115c06383d90366 0x126a036c2ff08ce 0xf6420a835906fe) (w 0x1c8a0afc82100da 0x36c0d981110b3e 0xf64228813502be 0x12dc2978a8082bf)) (q (w 0x28641bc876d06ba 0x57c39f80bf082a 0xf64410845100a6 0x3284366405380da) (w 0x6cc0ce86670c46 0x2a2c0298457082e 0x14c22487b282bf 0x78c0ac8722839f))) (q (q (w 0x15c409a88390336 0x1ad40348915039e 0x674333883d00da 0x14c22b84170366) (w 0x2a8447f405382be 0x1b41ec89930936 0x1b6029890f0eba 0x1cfc4c5836d0e1d)) (q (w 0x1da419288610e46 0xcfc3ae83d90366 0x14c48780db0c4e 0x1cfa029c06d0eda) (w 0x11a44b289711532 0x6ea036c379035e 0x127c3bc84171662 0x6ee417893a82bf)))))))) (q (q (q (q (q (q (q (w 0x24ec26c849f0561 0xac620b8442839f 0xbfe3be86150af5 0x169c3e2832512ed) (w 0x1da40d7846d0632 0x3ec05d43978efe 0x10dc0d7846d039a 0x16a421d84ee8177)) (q (w 0x1dc466a84e90d06 0x141c2ab81b30a6e 0x1db441a89dd0eee 0x5c43bc89ad0772) (w 0x145c1c88397082e 0x11b43b483190b4e 0x1b3a07dc77f035e 0x1de407d83c10176))) (q (q (w 0x1dfc3b4831902e2 0x3ee44a80bb835e 0x25543b8806d14f9 0xe5e20b81b30176) (w 0x123c4eb815f13b9 0x105c05d89550ee2 0x10ee1cb87790366 0x1ddc0af839f0ee9)) (q (w 0x1a7c33980fb0aea 0x10ec27486830326 0xcf432189c30cfa 0xe5c036876d076e) (w 0x11843b989550ee2 0x2ec0d9841719aa 0x144c1cd40fb8ed6 0x19407d837f02bf)))) (q (q (q (w 0x1b43b683bb0d9e 0x1dc422b83970ef2 0x6cc20b895519aa 0xab2036c0bb035e) (w 0x188c19540bb857e 0x20a448140fb96fe 0xab6284891a835f 0xcae4b780831921)) (q (w 0xcf636581c70d6d 0x192c18f833f18ad 0xcf439583c50326 0x462081c10301b6) (w 0x40e06181031186 0xcf208cc76f07f9 0x202c30b840918ae 0x40e0618103080e))) (q (q (w 0x100219ec37d0755 0x40c1cbc0db0d42 0x140a081c1030372 0xc8c3c2439f9006) (w 0x112619f839e8877 0x102406d843b078a 0x230c08d41038206 0x1fea08dc1030186)) (q (w 0x195c1ff443b98de 0x2c1431c873a896f 0x46c20483b28a6f 0x16a630988d68ae3) (w 0x36c398862796fe 0x101c4d581030e46 0xe5a081c11b0812 0x40e08d81030812))))) (q (q (q (q (w 0x30c2b880250655 0x2efc39a40c38206 0x46e19380c28207 0xcfc204831f0059) (w 0x140c32683c501b6 0x30c08d81a50766 0x46e1f3801c8187 0x17e02f8c510315)) (q (w 0xb5a0d2c4df10b9 0x11a408d4397910a 0x15c652383b0880f 0xf5a074c0e905ad) (w 0xe7c1f480b70c8e 0xec03c83450266 0x1cc2099c4010b3e 0xcfc25684c3097e))) (q (q (w 0x3a404b866103ea 0x19345bf86130dce 0x15d439589a70a06 0xf5e202835e812f) (w 0x12b63cc80f50d09 0x18f430383250e4d 0xcd419985030f02 0x2df415c46478f2e)) (q (w 0x1a1627384e90d06 0x198420b819f0959 0x1a143d2852f0986 0x141c281864d0e4e) (w 0x191c27486830572 0xae63c0832509ce 0x181a256cbc30661 0xcd619a83331346)))) (q (q (q (w 0xccc297c0f5073d 0xd4c5114337866e 0x1e7c19b87990c8f 0xcd43cb42b98572) (w 0xc943c042b98572 0x12d215cc2b90e4e 0xce419981ff10c6 0x1c9a15cc2b90f3a)) (q (w 0x1e845df83250372 0x226215cc7810572 0xe1447943338932 0xc8c3c0433587b2) (w 0x106a15cc2b90ed6 0xa7c4fc4337880a 0xaaa19cc49903de 0x223419c89630412))) (q (q (w 0x4fc0cd42098932 0x374070407380e6 0x7444340e18572 0x1bc43a387a68673) (w 0x15ec2ad85e88837 0x9fc2dd46858afa 0x21940ce46b584fa 0x114c54c81648dff)) (q (w 0x1c3e1f583fc82cb 0x2232393c6131689 0xae414244dd89ba 0xd4c348802c850b) (w 0x43c2904691867e 0x9f415a85ba8a43 0xeb422289a507de 0x71615c81c50542)))))) (q (q (q (q (q (w 0x2f2a2c7c4990b1d 0x1f420d0c1a10cc2 0x14ca0d0c1a10cc2 0x6840d489d91426) (w 0x1bbc28985fd06da 0x171c261849910a6 0xaf62bf82bc8343 0x14442d382f5194d)) (q (w 0x46c15e86ef0342 0x8410583c507b2 0xa5c20a8853041a 0x2ac420b88930b8e) (w 0x126400289e506b2 0x2aec41983768043 0x143c0ef88fb0ffa 0x145c2fe837b0706))) (q (q (w 0x8424c858f10a6 0x6861ee85988237 0x83615584e50411 0x8342b981ef1879) (w 0x840d084990722 0x144c63b839118ba 0x83601081a10932 0x824634822f0145)) (q (w 0x126447085730016 0x9e442588ca8413 0x6344a885ed00fa 0x155c46282cd123e) (w 0xa7c574855103ea 0xc9c415820903de 0x1244758513041a 0x8fc12085fd146a)))) (q (q (q (w 0x6840ef805100aa 0x126442982330042 0x87411080a280a3 0x1264470800b09ba) (w 0x224c27e8513120a 0x23840248383047e 0x46c028849910a6 0x83c0f688c68093)) (q (w 0x304242888d0546 0x77c1ee88fb0ffa 0x214c01080510092 0x10ba024c11b0932) (w 0x1243d187b30ea6 0x12624c802110a6 0x16aa028c3b9176d 0x15615c807b00ea))) (q (q (w 0xae429880411709 0x30619287348147 0x15413c878f0146 0x2ef405882b5151e) (w 0x1de416e82d705a6 0x2edc02887d90eb2 0x146c43981930b7a 0xc943c740a3934a)) (q (w 0x9e4020819a8237 0x46c0818b851746 0x2c415a8a8f1526 0x21cc2e08cc505ae) (w 0x140c4d28bbd0b7a 0x1f6416e81930a36 0x63615c87790eb2 0x686511849f07b9))))) (q (q (q (q (w 0xd4c04180870cb6 0xb434c88371126 0x1de4200848101b6 0x16ca0efc5030b82) (w 0xb5c1698b85056a 0x9fc0ef826f00e2 0x2ef42de827d1202 0x1d643ec8193134a)) (q (w 0x77e15c818d0ef2 0x1c9a0f7c1c914cd 0x10045bf8bbd04de 0x64319420981ea) (w 0xe7c20e803b027a 0xf2c2d084010b3e 0xd8c2bb420d8572 0x26ca107c4cb095e))) (q (q (w 0x155c2a8421d9246 0x2e141f842218526 0x33542e083b700e6 0x22aa117c2b90a06) (w 0xae41a0421d843a 0xac1ac8296847f 0x31040c140218042 0xecc41187b10646)) (q (w 0xd6401281090222 0x26b42a384c0804b 0x24c43fa892f108e 0xd640128415078a) (w 0x843f587cd06de 0xc0a015c39d003a 0x4d42d3854b04ba 0xffc18c88f1135a)))) (q (q (q (w 0x140c4978657108e 0xac10589310fea 0xd640128415078a 0x843f587cd06de) (w 0x77a015c39d003a 0x6c20c1c6dd036e 0x60c21886fd1202 0x20fc034808d0e6a)) (q (w 0x279401587b11126 0x961918779004a 0x24b40dc822f0801 0x105c3ec87590e6a) (w 0x1f34192839d0ef2 0x5840b1865a8057 0x95c2db850c811b 0x166c0598015007e))) (q (q (w 0x52423e81bd02de 0x177432885d91106 0xae422f86190c36 0x60e0b0878e82df) (w 0x2fc21782150a29 0x3d42cf40bf818a 0x6de0dc8734818b 0x30210ac1831211)) (q (w 0x19fc26942578372 0xa7e0328c8684bb 0x24b4151c0f50801 0x21441cf42bd8e6a) (w 0x6dc1e280f50802 0xf6c3e083250e6a 0x8543c783230ef2 0x8540db82bc842b))))))) (q (q (q (q (q (q (w 0x1f0419283230ef2 0x1faa0c1c1830842 0x60c3c742158922 0x16f416e82d68307) (w 0x69a15ec7790326 0x1220e5c1cb0112 0xf144e042cd821a 0x3a60ff80e88683)) (q (w 0x9361b7824d1615 0x24fa1bbc0ff081d 0xae4464437b87ba 0x615c80008707) (w 0x16e21cfc2b90b6d 0xae42fb43f18572 0x117e15c862a87ff 0x18ba23ec2b90e95))) (q (q (w 0xae42d544af8572 0x132e15c85ae8983 0x2a4226ec2b91485 0xae40fc44e58572) (w 0x13f615c872083f3 0x29d2286c2b91385 0xae45d1450f8572 0x163e15c8b848a97)) (q (w 0x9520a1c2b90285 0xae44d442558572 0x16ae15c87568b37 0x20220a0c2b90281) (w 0xae400945af8572 0x16de15c89888027 0x4521d6c2b90759 0xae452a41158572)))) (q (q (q (w 0x5f615c817c8b73 0x254a2ddc2b91819 0xae409945c78572 0x6745c686668267) (w 0xae61828319108e 0x1fd415c89590f9d 0x1eca15cc9550872 0x5b40ce408d811a)) (q (w 0x17742e8865d023e 0x38c2c281ab0bc2 0x24b4226411f8372 0x1ec419f87f508ce) (w 0x42448384150bf6 0x55438b811f0dfa 0x6440dc87b3026a 0xc8c3bc875d082e))) (q (q (w 0x23604680c107b2 0x95c0cf83230319 0x11c4192892c8183 0xd7402485030c7a) (w 0x1ec419f808d0f9a 0x28a08fc4130182 0x30408f80250646 0xaa012c257011a)) (q (w 0x1ec4012808d0646 0xb940ef87348057 0xac191818d106e 0x1f3401284170572) (w 0xaf2012c257011a 0xae191802501b6 0x2ae4246857f0fe5 0xb5c2a981f50aae))))) (q (q (q (q (w 0x64c22285bd0526 0x30c06d819f082e 0xac1918779004a 0x1bf408287348057) (w 0x1f6412b81c50906 0x36c04687cd0eb2 0xac3d88779004a 0x55c0ad40258646)) (q (w 0x12e02585ac8057 0xec419583231499 0xc9c004800312b6 0x1bcc24b408d870e) (w 0x1adc36740c181ea 0xc004832a8187 0x32fa08fc5ad0116 0x240435b867119ee))) (q (q (w 0x1a45bf85c30c46 0x23408f85ad0106 0x22fc13d86cc82af 0x97c091830282b7) (w 0x1b3416f828f03e2 0xe540ab815b09c6 0x18d443883d712e2 0x2340018453106a)) (q (w 0x16b4026808300d2 0x48e1c38455070e 0x265453d41578eb6 0x183c1ca8cd50c06) (w 0x1a40ab83ab067e 0xb408f85ad0106 0x115c1e28123011a 0x55e1c3845508a6)))) (q (q (q (w 0x1ce41d5899f06bd 0x55c66a841f104e 0x16b404580830006 0x48c046802d023e) (w 0x12c1c3845308ae 0x20e14c82d88097 0x78c0258b7118d5 0x17a2045ca990096)) (q (w 0x2ef41db82bb049e 0x6e4246866108ee 0x47e1ec8450811b 0x1cea091c4c108f9) (w 0x2bfc37141578372 0x5b64318a6882b7 0x63628989810485 0x13820d5ca3b0af5))) (q (q (w 0x16ca0e2c85f0cf6 0xe1404542438982 0x12643cd428f961a 0xd765b5865a8573) (w 0x246a1afcb1712c5 0x121c433417d82fa 0xf5e20c8932870f 0xf2c06686a3083a)) (q (w 0x19342e083450d86 0x140a066c5030cae 0x15e220ec34513c6 0xdd41f844558bd2) (w 0x6f400a83d1095e 0x4ec35f859f08de 0xfc21e8c5030cae 0x10042cf8079027a)))))) (q (q (q (q (q (w 0x1cf43b983ad01c2 0x1e628185c100e6 0x482070c47115b9 0x109c23e43ad88b6) (w 0x1704039858f045e 0x132c318422f8a06 0x1386084895688e3 0x229a271c43117c5)) (q (w 0xe04517457f8d4a 0x78c0f085728b0b 0x17660e386e28b5b 0x1b422f0c43111b9) (w 0x12fc45f45ed8502 0x1a42f686610986 0x17de4e28029004e 0x17da2fec8b10cc1))) (q (q (w 0xc9c19288dd082e 0x10522f0c0850bc2 0x1b7c47245f787ce 0x271422185d908da) (w 0xf9c4b084170862 0x16c40a588b9000a 0x6a408885e1034e 0xb6c60a82aa87cf)) (q (w 0x155c24689c48557 0x25842a984170862 0x15cc0b888e485b7 0x2fc423741718b62) (w 0x2392037c6d700de 0xbb42c080071152 0x57a0b8c54702e2 0x1bc1d388e506da)))) (q (q (q (w 0x5c42a885a50936 0x4c4096817502ee 0xb6c1e28337058a 0x8c281863d0556) (w 0x140d4833f06b2 0x7436985b1026a 0x1bc13d88be825b 0x130c47287070a6a)) (q (w 0x1be4e286d30cc2 0x7d42f6853d04ed 0x1984261806f097e 0x2dfc2e18415078a) (w 0x1b62037c9c50da6 0x10c40374131838e 0xf9c0968413082e 0xc9419385b10296))) (q (q (w 0x178445c81a7026a 0x251a037c1a90222 0x3e2096c1a91802 0xb5c05880010b9a) (w 0xf40ff83f511ee 0x170c2f3884103ae 0x4b40d98b7f0c26 0x6a4053827b0022)) (q (w 0xc4193811d0322 0x59a053c5e100de 0x1400182071802 0x1bc0188327034e) (w 0x6a42f08325014e 0x52c161406f8222 0x29c1ac806f0bee 0x6a42f081a7064a))))) (q (q (q (q (w 0x1be1f98111000a 0x29e03784691911 0xa3445f81d3000d 0x42425f83b9036e) (w 0xe6c1318029004e 0x21c64589af0896 0x284034827b02aa 0x322403280a9014e)) (q (w 0x25bc62080310352 0x14b453840f980de 0x26bc225839b01f2 0x2840548431014e) (w 0xc40d48c8900ca 0x3e6037896f1882 0x97c003828d1999 0x3e42a4818b01aa))) (q (q (w 0x28405480871916 0x322405381a900ca 0x1bc620896f0062 0x3e646e80a0814f) (w 0x25bc01880a700ca 0x1bc0d48c411912 0x6a401880f8814f 0x1bc620806f12de)) (q (w 0x3e4032896e81f3 0x3e60378c8900de 0x74c2708129031d 0xa2c146800701aa) (w 0xc405484310212 0x25bc64480650352 0x32ca094c06f01f2 0xe6c1318523135a)))) (q (q (q (w 0x12425e838d0a8e 0x32d40d98225191e 0x2054203812914e2 0x29c0028003135e) (w 0xa401384310212 0x28404380a904f6 0x322403281a90062 0x310403780f912de)) (q (w 0x53c227402780de 0x2bac648402987b6 0x11a464480270052 0x1ef40ab40299912) (w 0xc664483db029e 0x9c01883811921 0xafc46040318052 0xf6c49f84690312))) (q (q (w 0x6a41c08c9101a2 0x16346448c41004e 0x3224014803102a6 0x5642104029804e) (w 0xc401387428063 0x13c517406f8052 0x31fc0d48105034e 0x1992037c02900de)) (q (w 0x16c408281a70102 0xc4013806f07e6 0x1992037c0290352 0xc4037815d0296) (w 0x9da014c0270052 0xc65bf85c31826 0xfca037c417033d 0x21bc0d34087820a))))))))) (q (q (q (q (q (q (q (q (w 0x21c04480270352 0x2941138036814f 0x51417b40378142 0x9c0d48743014b) (w 0x1e1a07cc06504ca 0xf14280878318be 0x34464380bb127e 0x741ca8743028a)) (q (w 0xfcc07c8457071e 0x21c1328327004e 0xb0c0328029014e 0x29e0a38cc2810f) (w 0x1a6423a83530341 0x9c16785e70262 0x9ec36689008177 0x5140d380690176))) (q (q (w 0x29c19381b3001e 0x32b408280270352 0x6a40a280908177 0x414013800f004e) (w 0xac44e24091995a 0x101c4728995137a 0x206423685d9072a 0x2ec00e80910012)) (q (w 0x2ee6568105004e 0xc8428e890101f5 0x62c164830504ce 0x4140d38047030e) (w 0x51c01480bb195a 0xb0c0d480870122 0x69c023804f0736 0xa405d8cad020a)))) (q (q (q (w 0x6a40438091028e 0x14cc48040478586 0x8941d8409184f6 0xe6441a81310122) (w 0x6cc00780a50726 0x2ec02380a7064e 0xb0c0438cad020a 0x3e01480270352)) (q (w 0x103a014c43109d5 0x32ca023c0ff07ba 0x5543d9400f801e 0x62a043c00f1912) (w 0x544640805b003a 0xdea048c00f0352 0x32442b5814d01a2 0x3224620800f004e))) (q (q (w 0x323c0ff8030814b 0x6a402b87e500d2 0xc64b78c8900b6 0xd4018804f0141) (w 0x24418a83110016 0x16c0438c410352 0xc8c0d9824112de 0x3c64480a502a2)) (q (w 0xcac00e839a8063 0x21c004802700ae 0x3224052805b02a2 0xc4291896f001e) (w 0x7448f8319062a 0x2401380570656 0x29402d8151010e 0xc6644800f12de))))) (q (q (q (q (w 0xd4018828d0151 0x247c18a83110016 0x6a402b832b003a 0x240438c41004e) (w 0x29402d800f02a2 0x612018c96f1912 0x2a02bc0d50622 0x15c11d804d1812)) (q (w 0x2940a8896f00b6 0x6a40078c411912 0x2c18a805e809b 0x134018804f1812) (w 0x2940a8805b00ae 0x3224620800f0352 0xabc181403192de 0x54411d804d8646))) (q (q (w 0x18c18a85cb1922 0x3c01381a903e2 0xc44b78c891882 0x3c02b804c80bf) (w 0xa34560404d8352 0x333c28383ac810f 0x27c66885850daa 0x10c4173808704ae)) (q (w 0xd40a880310352 0x25bc620805f0016 0x3c18c8157060a 0x141c04d40919912) (w 0x156404f8cd10daa 0x26c49082e68137 0xd404382570062 0x25bc02f800b1882)))) (q (q (q (w 0x15a400781a91912 0xc64048803102ae 0x24018804d060a 0x3104644815100ae) (w 0xd460581a9001e 0x6a40a880570016 0x25bc6448c41001e 0x5e4493400b80be)) (q (w 0x53402b800d006a 0x9c0d4800b1922 0x25bc6448c41001e 0x32244b7806500be) (w 0x16b2005c00f064a 0x145c2c5400d83d6 0x140c1b784b6801f 0x105401083c50f1a))) (q (q (w 0x1e1c08883590bee 0x1e3c4438706804f 0x105c4aa87950772 0x3002018c00b0826) (w 0xc401180850392 0x1e0c0138787003a 0x69c09a814b1172 0xc604281c90222)) (q (w 0x8c3ed89d91455 0xc42fb849d067e 0x1e0c013878b03fe 0x69c09a814b0ed2) (w 0x2a1c04281111172 0x8e19283270392 0x14cc0328395030d 0x9c141811a804f)))))) (q (q (q (q (q (w 0x23bc05e88bf04f6 0x5140e48005064e 0x4340f7808900d2 0x46c0c086008063) (w 0x2f40a281c90016 0x2642148184806b 0x2c05e8035004e 0x4340f781450392)) (q (w 0xafc0c240358046 0x9e013806517ce 0x24ec57f828d0345 0x13606880d318c6) (w 0x72402680270195 0x46a013c10d028a 0xc401a8027177e 0x8e01183250016))) (q (q (w 0x20400181c9006d 0x8c132810500b6 0x9e29a87ea8007 0xc666883250f19) (w 0xd62cf89ef08dd 0x9a01bc1350c19 0x9ec2bc84c30a52 0x155c28e85a2804f)) (q (w 0xa143f585590fde 0x269418280270ab6 0x1f5c3aa84270662 0x9e52586a50c32) (w 0xa92026c13d0b3d 0xca00bc0170032 0x2a4a02bc0410086 0x123c4c6405b89ca)))) (q (q (q (w 0x20622f866c80bf 0x2f5c16c82930965 0x33c66a408583fe 0x12342c989a4810f) (w 0x6ac1fe409199aa 0x26640885bd0c96 0x26e1db88430aed 0x27e4d885c710d5)) (q (w 0xd8400c803b0e1d 0x167c2008cd50c9a 0x1d343e48503024e 0x186400940a18b42) (w 0x1cb2052c5d30b82 0x1cac39887290d86 0x1594320847c814f 0x33543258461076e))) (q (q (w 0xf2c3c340a98326 0xbac09740bb8a7e 0x244c3b2809e817b 0x130433c40cb883e) (w 0x75c0ea827881a7 0x1da407a820c81f3 0xf2c274869d192a 0xc6c57d410d805a)) (q (w 0x53c4f441118aaa 0x3f61ef82a701fa 0x16aa08dc8590901 0xfc43374127856a) (w 0x14444df4129892a 0x4be1858454825b 0xacc1c1801b157d 0x1e34566822906de))))) (q (q (q (q (w 0x294c51c85070a3e 0x4c63c4839d0a66 0x26943b18427095d 0x9fc098879512aa) (w 0x1e4c1db880d04f6 0x14c42f2813d0f12 0x3e428185c1073a 0x32cc5bf85c300fa)) (q (w 0x1e32098c7870322 0x644667414597de 0x1b4460d831c828f 0x166c38586b7025a) (w 0x2ef2096c7890e82 0x1e0a0a7c54b1526 0x2740b441538262 0x2f741d98c5700ca))) (q (q (w 0x27a032c35318aa 0xc74032878518ea 0x166c35b870b0da2 0x252c0c887890e82) (w 0x196096849f02a6 0x127c25488bd0219 0x4c4032812d0f06 0x3354037878480cb)) (q (w 0x1e4c3ca80cb08b6 0x54c28186630f12 0x110c3ca406580ca 0xeaa04ec79300df) (w 0x136c4e6409f97d2 0x1d7c4788acc8197 0x20741e28ba6821b 0x319456f870b128a)))) (q (q (q (w 0x17cc1a980cb021a 0x644194819f082e 0x432065c15300ca 0x306c20687b908ae) (w 0x140c35b86630da2 0x19406587850f26 0x4b60ee8ab68197 0x1d0a098c1910651)) (q (w 0x244a0acc83f18ae 0x5643688a0b0cce 0x67c1a98211082e 0x19406581530f2a) (w 0x54e63a891280cb 0x1e540328a4b0cba 0x1963c381310196 0x192065c1911915))) (q (q (w 0x163c2d940658372 0x105c0cf8c7482b3 0x19603281e882bf 0x18220b3c6b90f25) (w 0x6e40324169873e 0x5c634886a080cb 0x17120bac5af0b6d 0x1e54385895108ca)) (q (w 0x17ac286812082ef 0x294c3ca8a8d1526 0x203413d827f04fa 0x1d043c18793076e) (w 0x188c29284e70f12 0xe7c2fc412196fe 0x10ac184812e82f3 0x292c04e89a50d4a))))))) (q (q (q (q (q (q (w 0x1e4c3ca85590e82 0x484613412f977a 0x236254808c8243 0x175c090825300c9) (w 0x11a414741218f06 0x6044ac81648303 0x64451b8785083e 0x1943c983850096)) (q (w 0x1e4a090c1b90242 0x25444d241658f72 0x12a43fb812e830b 0x6e4613852500ca) (w 0x12bc21385b6830f 0x1a5c037418f876e 0x1be0af8cd508ae 0x12c55b852103b9))) (q (q (w 0x1bc3c941a192f6 0x33c3dc406f830e 0x33e20f8a4b0cba 0x1132037c1b900dd) (w 0xf64233807d0216 0x68462c86988217 0x11da0c3c04b07b2 0x118c09141a192a2)) (q (w 0x4dc09c80f3076e 0x31d4298848319aa 0x1c2c0d0810b0f0a 0x1d043c4806f00ca) (w 0x21a43d9410b8f06 0x48e21c83d91342 0x42c0918c750119 0x1e4c032806f0a4a)))) (q (q (q (w 0x1e0c2eb87830e82 0x1e52046c1310372 0x335422b86970122 0x2460c38785083e) (w 0x19201bc0370b3d 0x1bc3c9808d0122 0x75463d87588123 0x35c07e8c908217)) (q (w 0x6440488c411912 0x194046804b00de 0x107c01b40658262 0x2365df87f280df) (w 0x1002048cb6b0cd1 0x127440240d782e2 0x117c0f240fd80ca 0xad42a04123860e))) (q (q (w 0x1e4a09bc30f0ab6 0xf4438541718d66 0x1e1c3a0878915be 0x61c0b58136830f) (w 0x93c2fe84270856 0x2ef4516832d04f6 0x1e242c681710ed2 0x274c3c5878d0e82)) (q (w 0x19cc3c98b7f0c46 0x19407e81930d3e 0x156c14240fd8fee 0x59c5de8c37084e) (w 0x1e4c3c78a4b0d4a 0x19409bc7890e82 0x2efc3bc40fd81fa 0x61e5df87e282cf))))) (q (q (q (q (w 0x9520d0cbbf03bd 0x116c4aa84270856 0x13f20d3ca4b0d62 0x2742bc830b084e) (w 0x188c3528a8d065a 0x1e2c5bf85591496 0x1943a087930f2a 0x9ec44d40fd81fa)) (q (w 0xaec14241ab977a 0x109c5de832d186e 0x1e540d5878f0c6e 0x1e2c3c987410f12) (w 0x19452586a50c32 0x74e0fd82d28393 0x4ca0eec3b30f69 0x216a0f7c41d032e))) (q (q (w 0x1d0a02fc21d00be 0x12c1ec80bf020e 0x121465c81e0817f 0x5c60328170820f) (w 0x16aa0f0c30b1705 0x2d144c7813f0406 0x1e2c3c38769092e 0xb520fdc0fd00ca)) (q (w 0x16ca101ccdd0a76 0x3c42c785ab03a6 0x4f609f813d0406 0x116c4aa84170069) (w 0xcb4185813d03a7 0x1e2c3c38769151a 0x64c2de87890e82 0x7240328a4b0c32)))) (q (q (q (w 0x7ea09ec0fd02e2 0x16f409e8785151a 0x140c0c986190b82 0x4f60e481711496) (w 0xd0c2868a931019 0x11440b8c3c50332 0x1e2463a816508ae 0x19745bf878b0e82)) (q (w 0x186454685030c9a 0x5963c281351496 0x3cc0ccc9370285 0x7bc0998043015e) (w 0x4ce52586190872 0x72409a87b302c9 0x59603280fd027a 0x1a43d980bf187d))) (q (q (w 0x1864546814e817f 0x1e14076814f9496 0x5942cf819b017e 0x3f40e485030b82) (w 0x1d043c48191027a 0x2a4c19740bf80ca 0x7ee0b2859e83df 0x17ec41084690e15)) (q (w 0x36c487841706fe 0x194063849b03f6 0x2fc09e81c901fa 0x194062878480cb) (w 0x19605f876902ca 0x2fe088859d15e1 0x6ec032c1b900c9 0x31e16f8526818b)))))) (q (q (q (q (q (w 0x3f62a782eb0b0d 0xcc2062c0c5184d 0x7401441118512 0x13041a486068053) (w 0x1a0c039824d0d12 0x13a40e085c10c7a 0x274c3c6850306de 0x8743a0878b0f06)) (q (w 0x4f624e85250b1a 0x1e141d08a4112cd 0x140c32686250802 0x259a0b2c955082e) (w 0x3cc06641c987c2 0x105c0b281c90f0a 0x1e2c3ca878312aa 0x33609e87890e82))) (q (q (w 0xdbc339805f0f19 0x30fc1a2841d0326 0x1e140c8878b0f06 0x2ce4299405f8672) (w 0x1374368868b0a0e 0xeec35883b7082e 0x1e0c22d8a4b12aa 0x17c2ba87890f2a)) (q (w 0x17e03280c5019a 0x1e1a066c10f0a29 0x1eda02fcc2700be 0xa6014810f83a6) (w 0x114a02fc05f0261 0x28644ca413d93e6 0x13bc15b868e82cb 0xf141b6853f0a8a)))) (q (q (q (w 0x274c233845108a6 0x1d042928a530f1a 0x9f42c681930d3e 0x203409a827b04fe) (w 0x275a0e4cb7f0a62 0xd242dc41fb893a 0x14fc2a286070abe 0x114422983c506da)) (q (w 0x7ec3c689d300ae 0x4d4057827b0d9a 0xb3c2988483101a 0x140c31e8b7f0e82) (w 0x1e2c3ca81930d3e 0x17c27486830392 0x7263c18c27018a 0x29ba101c9690339))) (q (q (w 0x2084083875d0722 0x177432e820308ae 0x1dec3d981350336 0x1b4459c8a9d0936) (w 0x16541dc878f0776 0x1e52066c3d9019a 0x4d4099845308ce 0x1e1420e853106da)) (q (w 0x1f43a0878b019a 0x17c0e480c500ca 0x59202fc1310f06 0x119c4f840c587b2) (w 0x4b2066c33f0c0e 0x3fe07f810903c6 0x11ea084cc530755 0xfb41e9412d946e))))) (q (q (q (q (w 0x1fa2098c5450a82 0xb620b2c7cb03a6 0x1bc20e4c483165e 0x4a2014c7a90052) (w 0xcfc5c9412983b6 0x3ac238834c83c7 0xe0a101c0f501e2 0x1dc103c299052a)) (q (w 0x64c2de840105b2 0xefc1e3846e8423 0xe7c500421d88b6 0x179c020c0410492) (w 0x3ac07881970bfe 0x1e1c3128782844b 0x132c2e442278f16 0x8a600a807f80fe))) (q (q (w 0x329201dc03b015e 0x69a0afc78702be 0xf2c49841a78ab2 0x1e1c0a987948477) (w 0x92620f895482a7 0x335420b80c70c05 0x3dc07783d684ab 0x89c1db89551262)) (q (w 0x140c32687830f2a 0x64c34f83cb192a 0x97e1ed837684af 0x22a054c9550151) (w 0x67c403426388ce 0x2e943df4265882e 0x2c47e42678e92 0x28cc1a08830850b)))) (q (q (q (w 0xd6c25c428988d2 0xa3e03287248517 0xa9e3c586590f1d 0x20143c98137050a) (w 0xa145df4137893a 0xa9e3c9878f054e 0x284433042ab85e2 0xa1415382af883e)) (q (w 0x2fc0bd42b18556 0xa9c11682ab0562 0x8c0a940bf826e 0x320432e895111be) (w 0x1b444668a4b134a 0xa3c1ce80650d6e 0xc63a4023817e 0x13343688661026f))) (q (q (w 0x25440c782e9050e 0x2ef452589a50cba 0x1e243c587950f06 0x8c05f828f0e82) (w 0xc2c13e80fa8047 0xb4c16b80b10b6a 0x184c0bdc4cd0ac6 0x2dfc3308443091a)) (q (w 0x1d043c4878b03fe 0xa1420f80bf0f2a 0xb4a011c7930046 0x191400e40bf8442) (w 0x11b40074221801e 0xa1e1678328801f 0x92c11c80b102f1 0xb5c01e801503ae)))))))) (q (q (q (q (q (q (q (w 0x7fc2f3884105a6 0xa0c676878b02f3 0x170c525861909ce 0xa9e3c78b7f0c26) (w 0xaae141817919d9 0x2f5c3c142b189ce 0x2c344f9808a857f 0x32cc0f4408b870a)) (q (w 0xb265df87f4858b 0xa9a16ac0691075 0x8ec3c342db831a 0x23341d8423b8f2a) (w 0xe7411d81c706da 0xba66598191050a 0x6120fdc1fb054d 0xeec01686d10006))) (q (q (w 0x1e243c1878704ae 0xb6c14381fb059e 0x616153849d04b2 0x3dc077814110cd) (w 0x8ec113845b06e2 0x1d043c187870f2a 0x19340df81b903f6 0x9640c282850a06)) (q (w 0x61615382db093a 0x9ec0018951065d 0x1e0c1dd8a9d0da2 0x8841948a4b0c32) (w 0xb6c0c282a7059e 0x106404041fb8046 0x2aac054849506d6 0x1e0c3ca834517ae)))) (q (q (q (w 0x64c33987890f16 0xb40c282db09ce 0x2e0a040c2cf03f6 0x14443c8830511a6) (w 0x61401182a70102 0x2a615f878a8103 0x130c4828b390a69 0x71c555848f0da2)) (q (w 0xa9c3c587830152 0xa1401181930ce6 0x8e16d81850102 0xec14488670f0d) (w 0xee413a87830912 0xc3c287824b05a2 0xaec26880f701de 0x19842e1869f0132))) (q (q (w 0x2dfc0c980fb091a 0xa0c22181c7037e 0x1e243c78c750586 0x2c01181210e82) (w 0xee3c981e9050a 0x8c25482f1025d 0x272040c03b0a4a 0x2c3c98c75055e)) (q (w 0xee040803b050a 0xae40e18409113d 0x12416680db020a 0x1264090882b059e) (w 0x2063c980230076 0x2ab41c480c903cd 0x155c4fc87f10aa2 0x307c2bd87830986))))) (q (q (q (q (w 0xb463a88110772 0x1e3c42280810c3a 0x96416781211056 0x206011803b0932) (w 0x8402482cd04d1 0x96404640c98932 0x204011803b0932 0x309c519815e8103)) (q (w 0x204011803b0932 0x292c32e8152811b 0x94c090882b0192 0xb3c011803b011a) (w 0x184c05f40818102 0x2232046cb7f091a 0x23433081f50986 0x204142841f0932))) (q (q (w 0xee3c980230076 0x258a040c46d1535 0x7c40f6825b071e 0xec4fb81e8811b) (w 0x145c55d40bf8046 0x2c13940c9811a 0x15b40404105817e 0x64c34f80ba8103)) (q (w 0x2c5c28c8aec8177 0xfcc05d85571852 0x123c08282c30102 0xa14011803b0192) (w 0xe146714081817e 0x309a05dcc270096 0x8c05d87c5144e 0x2ee011803b172a)))) (q (q (q (w 0x20604082e903d1 0x8c5ca80bb184e 0x203c0f440bb8076 0x2fe05d80230076) (w 0x71c0dc88cd11bd 0x203c61380bf073a 0x2fe05d80230076 0x8c01d880f0101)) (q (w 0x203c61380bf0176 0x206011803b0176 0x289205dc2090059 0xf8c15c40098012) (w 0x12640458009017f 0xe2c0ae813c8013 0x22c1bf8a2a8117 0x14145408b8932))) (q (q (w 0xca2002c499017e 0x2c00480050116 0x204167802303d2 0x1402c88aa800b) (w 0x8c01d80810932 0x26218825e800b 0x1faa011c2150fc5 0x75c085403b977e)) (q (w 0x62406883e480b3 0x1e0a040c46b191a 0x1e1c43d8b6b06de 0x1e3409a886f0296) (w 0x2fe17288988117 0xb5c16980b10451 0x179c2ef82370772 0xa0c3a0878b03fe)))))) (q (q (q (q (q (w 0x184c0e381910f1e 0x143c68cb316fe 0x11b43e740c983d2 0x4162b38c29063a) (w 0x21bc14880db0395 0x122c4278aad067e 0x140c32680c9184e 0x31fc16181c70da2)) (q (w 0x3260f482851966 0x6c2085c431033d 0x1c0c39d83b300d2 0xb3c08580bf06a6) (w 0x1b4409b85fc817f 0x1e24091870a8243 0x4dc04341238e82 0x4be14386b70da2))) (q (q (w 0x9fc13e81231349 0x21c2158427177a 0x1b42091c793025e 0x71c46c80a9085a) (w 0xa14054c78b13a6 0x9f42ef412f800a 0x2c407b85b50706 0x133416982d7056e)) (q (w 0x31d460f81ff091a 0x1a943a087890f16 0x4bc5bf86131496 0x2c14381930ce6) (w 0x140918031050a 0x4040e5828a826f 0x127c04c808b01b6 0x432045c005059e)))) (q (q (q (w 0x22c0648c1b08da 0xb0c63a81c70da2 0x2c0d4828718fe 0x140c32b8193050a) (w 0x22e3c98123026e 0x135a04cc295061d 0x9fc04c410193b6 0x26945de82d3049e)) (q (w 0x210204ccb7f0c26 0xef2086c23504fa 0x26945de8099060e 0x1634064852513a6) (w 0x7fc3c487410aea 0x170c08681930ce6 0x1e343c5808b16fe 0x25cc5c44123800a))) (q (q (w 0x159c3a482670a72 0x14167849b0246 0x22c06481bb0116 0x1416781ce8247) (w 0x32ca09bc0c90116 0x48c0c98673025e 0x2e2423386c4825f 0x126c097874904ce)) (q (w 0x2c0458005059e 0x4be09b81238246 0x4bc2b3894113f5 0x324045812309b2) (w 0x5dc00186d08117 0x1e4c04e88b318ea 0x186403287250116 0xc241de40039496))))) (q (q (q (q (w 0x292c30c832d177a 0x48e08681930ce6 0x274c3c5879503fe 0x14943a087890f1a) (w 0x22c5bf85c30192 0xe0018575000a 0xc14280a91965 0xe00281930ce6)) (q (w 0xb5c184827f0881 0x18641968bbd05a6 0x2a65bf86131496 0xec419f8a07148d) (w 0x7fc054412f8766 0x43400187890f2a 0x1e2c0458b7f0b86 0xe3a080050f1a))) (q (q (w 0x64c3398089025d 0x114a044c78b0192 0x4de0a58941148e 0x51449780b30281) (w 0x4dc3c3845b0792 0x2aac03a807b0986 0x1b44044878313ea 0x7fc0dc81c7037e)) (q (w 0x1e2c3ca8cb30586 0x140c32b80c90e82 0xa1404581930ce6 0xe00180050062) (w 0x22cc4a8827b0241 0x18643c9832d177a 0xa3c04580c91496 0x198410d85de8113)))) (q (q (q (w 0xd942b2412183ee 0x9f454985e90c52 0x4f63b1825c826f 0xda409e81f71339) (w 0x10e40a5813701f6 0x19345bf86130b86 0x15842b18c1f0a06 0x4de52586a50af6)) (q (w 0x3bc0e8823f00fd 0xb5c13b823701ee 0x3ec09e81f70242 0x4dc3c383691086) (w 0x2742bd85630ac2 0xb0c5f581c7183e 0x1d043c487951966 0x19400184a90a4a))) (q (q (w 0x184c2e18a4b0d4a 0x324281864d16fe 0xa1400581a90116 0x1e4c04480050062) (w 0xc0dd80c880cb 0x2ce449d408980ca 0x31fc0e380fd0da2 0x324598849f09b2)) (q (w 0x1403282cf0006 0x25cc52c40038112 0x1b2a002c3db1116 0xc3b440658d6e) (w 0x2261478003864e 0x672045c38504c5 0x198c441809d89ba 0x14ac34d8695077e))))))) (w 0x193 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,1523871),(2,4442380079985271903387507995303968),(3,98967590600839),(4,1121516718168154259),(5,1761313),(6,9298275986130812846194),(7,1139547610694262898),(9,435608955238972847603523157626364794945546),(11,517972787932028935),(14,995415378846400626),(15,9298276019114752237646),(16,1058472920454586482),(17,8855491124144945102947),(18,1080982120619196528),(19,8633621225280014852128),(20,41376643466475583386916034032106160152),(21,102814740168737),(22,14362787926),(23,136903090692231),(24,15704342561),(25,58830449360938),(26,65289926773522866186215450),(27,8080070268882895757334),(29,131957099675680),(32,32038342194380374152462342),(35,972895727280873586),(36,1058472920454709362),(37,14698537099),(38,409845160357314579),(40,131955220684832),(41,986406528108871734),(42,1751943688038268943),(43,58830448975883),(44,20268843043),(45,247615512838154366534862200838),(46,13892722827),(47,113262180171807),(48,1085488470032752779),(50,86871082532894),(51,1558357079889764378),(54,119309226369078),(55,8080218887670598983702),(57,10551947481160811274251),(60,55009482455701102111481881),(63,193128923104871765245213884422),(64,5131991912145547659635698408038515),(65,11437499269896189689875),(66,886458763679773548575596142614),(67,139096341807136),(68,2031802),(69,1139539913039536262),(70,139103993348269),(71,1139547611097399503),(72,74961924144194459591065720),(73,6715299469140554866704),(75,7895918115859816964126),(76,307043890049684762378174201884),(77,62476170260689030679289814082226888738),(78,63145469517485271153197664943081062432),(79,103370795438887662946811991),(80,65890700316498841330507798),(81,1080990368232030240),(82,71288207874337423652311625941165195274),(83,569518312424578215683681878046),(84,309519467896800622569482108960),(86,86448526675461624815624211),(90,14832754886),(93,963870379506663455),(94,75263602079690012673384598),(95,5111783784083184181221437271892016),(96,26297162157928485549760538),(97,100065222246432),(98,9187564043225844605042),(99,1121528813870317682),(100,20771621605576233811008824202485956640),(101,113254932422687),(102,100954640976720563257597983),(103,139096341798944),(105,1625818158386462726),(107,571990866776021933899389329430),(108,170436315242534),(112,827016490425869025852934111246),(114,50033617788953),(116,1396172515172605977),(124,20267163662),(125,491568),(126,1121523862712033394),(127,8523364149783419871370),(128,2434166482744992814041768730624034),(129,131951998795806),(130,9335174024608378724466),(131,68312426362022757487657074),(132,132505044304048),(133,1121523315238363289),(134,1360145918250639405),(135,623986767163104373684826267674),(136,175929444081696),(137,544999332760977440),(138,309521583996839015654233538594),(140,48384350765078),(141,3209981187697836023822),(143,990912328974418034),(144,544983937114783785),(145,3367582686102276395203274163834859742032052256),(146,1035914785914806322),(147,4206132396422405898246),(148,4206335084793312657414),(149,85214298890254),(150,9187564045425673199823),(151,13208954238095219023910),(152,916177787546131378791088799762),(153,36390151968093990486555762949703852059),(158,2535578530763325079249585648762914),(160,10276976397484404739489798),(161,27202085446041802861789190),(163,119852807495711),(164,1288047087694594070),(167,37782621364911885217054735),(171,138549069316129),(172,2028377149487147582856308617043978),(173,1135039608859361296),(178,623991301078208245861194129434),(179,131953609588768),(180,1382623778508455942),(182,517972787999858726),(183,3579439764158967585178246059538173872339894287),(184,4828576876820751699033988178901706214281068576),(185,1288047087694561294),(186,123323420671525001648930841),(188,93702893330992471053099056),(189,421970906623859108474403674680804640079906),(190,2515303549404408924402198767779874),(191,4612194984015327363104),(192,129207314800797),(193,131956093378672),(195,131956831207456),(198,132506923425978),(199,123323420671536547930693664),(201,420),(204,6490680585380441344788046563852294),(205,1288047087694594062),(207,127008090284239),(208,9150666038282174070815),(209,9187564043223227007144),(210,9187564034427402395801),(211,309521584070644009649606189088),(213,16980516896),(214,50033080918045),(215,563012083009683516),(216,247724369865023502),(217,12214255649),(218,157232243326993),(219,131951999451169),(221,136905372786720),(222,1558296054712582170),(224,409868250168680467),(226,9335174029561080512626),(228,6288116491816483679071803713773590),(231,9187564044875917082739),(233,7932662951678455308314),(238,1117001568769474638),(239,74962256185607575356833823),(240,68722698330144),(241,13208954233699454214182),(242,14905419600110310195234),(243,92918531571846),(245,99515601338502),(247,122113314147677672334180384),(249,37783396502000237560561704),(252,31133529438102815655477258),(257,193140409412957761349448032266),(258,10847144912192706764806),(259,284758551490908695319070179334),(260,47832447057951),(262,2332729671694228797331117286088726),(263,113652235457531251960594505),(264,19109822904840388575423500195379535894),(267,7302553858654636807934968194465862),(268,9335133469124001595504),(270,2535581005131840488554539142692870),(271,2914833282518483197974),(272,9335174026811294728306),(273,1040418382992457758),(274,32040334496783530580992023),(276,193128923104894284342929514506),(277,104575441104955036557066263),(278,16980517037),(279,20106601902536183836167938757236088855),(280,846816880043695580120248672326),(284,1342130966025822218),(289,247603725516224686323537100806),(290,1558296054712647754),(292,563016479982411808),(294,901329760961728956335557140559),(296,60150102410084754279964678472482504744),(298,596756922297662218694423920672),(304,12765664863547799822362),(306,9150553448289477115993),(322,704545),(328,1540279456911376406),(331,1058472919313989746),(333,1378131176279400466),(334,1378164161628233746),(335,6936682921528952782993),(336,393241),(337,391843406298734606),(338,517972787932479526),(340,102816350888050),(341,96725503910645250885738551),(342,4612203994514123972650),(344,96725503910712321564794935),(350,1080990366620844054),(352,1040445325591035990),(354,16107651230),(355,139104395567261),(356,138554572242976),(357,9150548930945954291766),(362,15772278799),(366,1080990366620844071),(367,136905372663977),(368,8892109852585470599310),(369,9187564044872695849074),(371,136350046027809),(376,139104396075040),(380,136353804386393),(383,113648177448559561736388662),(391,307039355139001662269479469084),(399,1540278906820018198),(409,8671010164368804855922),(410,9335110967620418527346),(414,13893157003),(419,103375480398456633684475911),(423,12027736546106405347334),(424,12027736550504451858438),(427,8671010166567827783815),(430,72544072504965201241653360),(431,1058456975187476648),(449,32342455257716895141478406),(451,4243161013453393764378),(459,3691298838),(463,1823976541990764550),(468,1022419930287661190),(471,113813011087375),(487,12618090908207934595091),(489,12470404365078758055954),(490,950359589014364275),(492,120410953375858),(494,118211661160562),(495,120410684416114),(501,247616118444865889210602700806),(503,335904),(504,1841990940500246534),(510,1540279456911474710),(511,218259769688136),(512,17594266599438),(513,216190376380383246),(517,792721505884709006),(520,1139547611097399374),(525,86446092236734625036361754),(529,1116979579207753758),(530,139104932561010),(532,1548320),(535,1017933926738837618),(537,8855256894083166822423),(541,1135043459901522009),(542,981883686357368922),(543,68722698223645),(544,282280554021248159845097685015),(545,68727597850712),(546,3691397142),(548,109407246106646),(556,108206498447123605403295782),(568,1472695771055865862),(569,1117025214175764622),(571,491551),(572,16174129184),(573,1121528814138736847),(574,213311967363144),(575,4243233078744013463607),(576,10551929453568162258958),(577,43432857034774),(582,8121122904),(585,194620672491619),(587,10551929453568162258970),(588,129208120270962),(589,15705358563),(590,15436898419),(591,15705333875),(598,1441290985154633760),(604,1040455772025569414),(608,1751918947952836614),(615,1139547609016713330),(617,13282160193960348811304),(618,297137347494716228791800496162),(622,7707625170669437038700102800842824),(625,1139547609352282265),(626,14942272545964605792262),(628,416),(636,8892389103251701981326),(641,428),(647,50180385232885341968700090921890496518),(653,424),(663,391858252256043039),(664,43432857034778),(667,76170370127770295754121246),(669,282280554353289553171869614098),(673,63779392602162),(677,1823976542863245327),(678,124808731189362),(681,134154512908402),(691,139104933027954),(693,842271545871089778),(695,9335169523759611019379),(696,132506722099342),(703,1855615549439942772),(705,562999987106349088),(708,1135043460707532914),(711,14351814606019314769930),(715,139103053266977),(716,9298276035065322029170),(718,139104396075177),(719,17594266632214),(724,238051180077078),(732,16322417255883433553510406),(733,37782621630646255477915682),(734,3449143),(735,68727262249052),(736,3514655),(737,3547439),(738,563016481593065532),(744,3449113),(746,3547417),(749,9298280541963484332147),(750,3383583),(751,3221569574),(755,56628540211214),(759,3187043),(760,3186983),(761,1040453024588947570),(762,3186987),(765,8389328925),(766,132502963298392),(767,56628540162062),(769,1117010367546597430),(770,3186995),(771,1504245711217672223),(773,3383607),(777,3547447),(778,9150404784419448447030),(779,711649014735487006),(785,3547457),(787,6912663574),(788,3318099),(790,1035908187906162790),(796,563013732679901276),(797,3481935),(798,3514703),(800,3187027),(803,129208120172751),(804,3383639),(805,3449175),(806,3514711),(809,264946977058585738679398121486),(810,532359555005559852862892752910),(811,3514715),(813,1080944184179867760),(815,131951998935070),(816,8121024600),(817,3514721),(821,1139547611097423986),(824,96723363809133163582980128),(825,3449191),(826,3481959),(827,138554572242993),(832,68725382578205),(833,3416427),(834,62476170258213150600719049683936575522),(838,1032479775976032704315389599826),(844,1040449725517127830),(846,3416435),(847,3449203),(848,13893156879),(851,37783396492987540009615392),(852,9298212975317508284491),(854,963883580156223566),(855,98968060395688),(858,1842027226665984034),(859,262161),(861,986399381619105906),(862,1288072926284996630),(864,131955220398129),(866,9335174021863693795442),(867,963870386419859479),(868,1135020366264770638),(874,129758144053387),(882,132506923385005),(885,810742502202212376),(895,176477790994464),(899,139104865886438),(904,138553096110173),(906,1053929184693141537),(908,1121520564580032626),(915,1950106471098531871),(923,559615093345517799776568885302),(927,819735405792378934),(929,102264380407942),(932,1139547610090455154),(935,981864992377716826),(941,126458535788751),(945,15089999657227509891106),(947,1135006073687965820),(968,1139547610761625714),(985,120410952908914),(989,1666451723256750181),(991,1139547610090717298),(993,1139534963089514610),(995,9187464955233519591538),(999,1139547609687883890),(1020,9335174015264341819506),(1023,136355549659256),(1024,9335151504415446753448),(1030,29058531360),(1031,136905372786861),(1032,3449209),(1033,74962256289203563610619936),(1035,118761685901447),(1037,3383599),(1039,4464580488581160943638),(1042,4464580496829713006630),(1043,131951999713310),(1045,1058472916629209118),(1046,1396179110094749715),(1050,127008023109834),(1052,13892804747),(1053,15772278926),(1054,3547423),(1055,118211392708743),(1056,1360143716006101034),(1057,33853797224871843798065186),(1058,21475762208),(1060,21476384800),(1062,13892698183),(1065,15772434602),(1066,127243907139973097386860582),(1067,8043712770668483002454),(1078,1134987379708313724),(1080,139102919450778),(1081,3481903),(1082,62124957368334),(1083,202317723697256),(1084,247724370334842902),(1085,12765664862997775466522),(1086,26599578134303431016497166),(1087,9335137963375833579550),(1088,9150638968851158327395),(1089,3416445),(1091,1139547611097432178),(1092,1058470171944542378),(1094,1058473471284396146),(1095,199018785882147),(1096,3416411),(1097,127008023109774),(1099,8154442783509445722226),(1100,1040455773166624950),(1102,8486484121853924925523),(1104,8633787858466026315806),(1105,136905372336297),(1106,1747464832657760300),(1109,132506923581620),(1110,8043600154838469697559),(1111,3481969),(1112,16174678121),(1113,21475098641),(1114,16980541628),(1115,16174678125),(1117,16175136800),(1121,13892771975),(1127,9335174016363585175666),(1128,9298275992726473170974),(1130,1630414672786972770),(1132,1612345298024710199),(1133,129207784136843),(1135,129207314800782),(1137,11031603344631304355874),(1139,1139543212648317098),(1140,13355929156955920539687),(1142,511805451490984387251145705099331652354082),(1143,8486470663288824971398),(1146,3481963),(1147,170431214968882),(1148,16175136817),(1149,1017931725836279922),(1156,14698561690),(1157,76473745587108476802629746),(1158,120410416398478),(1159,986407080079573106),(1160,1288047087694594065),(1161,1585335794418778144),(1162,986406525491798130),(1163,233649442471950),(1164,71032915262005098922950770),(1165,517973337956999210),(1166,139103993290906),(1170,226507784183837),(1172,16174096433),(1173,1135026966689980494),(1174,1080977170870697999),(1176,68725584314442),(1178,1117012560395837527),(1179,175930249314333),(1180,13356005721448725102666),(1181,136905372786864),(1182,15201202550773159034905),(1185,108203325485551235583762470),(1188,139103993348303),(1191,13892698187),(1194,68725584363552),(1199,8117414157133615939729),(1205,126458200187082),(1206,1630427866926506058),(1207,10604380193),(1210,927841589400092687),(1212,9187564043226314358990),(1221,986403780672577675),(1226,136905372827879),(1227,9150620967646654177296),(1229,1085497260689260576),(1234,491552),(1238,1139544860908806301),(1245,108203325485551235583762487),(1256,1058466873409495179),(1257,1053968769125081187),(1258,916177787583101432530488442964),(1259,132506923581659),(1262,8634112154473641828406),(1263,15053083657681976754216),(1264,1139540462862295195),(1266,1040450275608019079),(1274,3948067150369521065998),(1278,16175161576),(1279,132506923581647),(1282,1612416773058781282),(1285,29058400273),(1286,1135033560404377661),(1287,1080950781652107279),(1291,932325396946477086),(1297,15772278982),(1299,127008291610831),(1302,13208413748962376736809),(1303,120410080518298),(1304,13651153627726985224245),(1306,129207784562827),(1307,1058472920723677391),(1310,29922832695026112912244742),(1316,1121528813870309583),(1317,413),(1323,14698537102),(1327,1121523315305160857),(1330,12618090910408166268950),(1334,1139547611097432281),(1345,563016479981961241),(1349,131955221250102),(1350,175930249486368),(1351,1747451634491203618),(1353,1819509228529131554),(1354,819754099772031030),(1355,113812741644303),(1358,16175161520),(1361,8117409665079062012051),(1362,7637771781922016583734),(1365,13208337187767973437495),(1377,131955221053470),(1382,102266662387880),(1384,3651269535540843043352774788104222),(1393,8855491084563197567006),(1400,1116991675178483832),(1401,8892141388778314014750),(1402,9335174030106943537182),(1403,136905372410025),(1407,16174653585),(1408,29059588128),(1409,990912328639144093),(1410,1135026963468754974),(1414,129207314800775),(1416,6715326496793754263686),(1419,124806650757288),(1421,1693419988130340967),(1426,8486430102296889712670),(1429,1053941280395296874),(1430,98967590625448),(1431,1035941176207327271),(1432,1121528813870399670),(1438,8486186851288941322263),(1439,1035926881885814886),(1440,1117019163639873575),(1442,1396163716931960863),(1444,175929444237344),(1456,11143175551486863441958),(1461,127007485730951),(1467,139103993192618),(1468,132506923425962),(1469,132506923524266),(1471,432),(1479,1612416773058781222),(1480,891425031574052344718489354278),(1482,136905372819687),(1483,170427993702441),(1488,549957784193497929607120731413282958934050),(1497,111829881547431942942285874),(1499,131955220398112),(1502,393248),(1503,925728),(1506,139104932561077),(1507,1010267275345448851108805279782),(1508,487304290122605574901487157182466651111458),(1509,1135043460169924701),(1513,1135020366264647741),(1515,13208332681419566997559),(1516,136905372278929),(1517,65889777709046191922167814),(1519,1085496717980688557),(1528,1135026962529230864),(1530,1342130966025822235),(1551,206716307046487),(1556,1121530463137374361),(1557,1080962878159519856),(1559,65889777961272512348520488),(1565,13208386729564038815799),(1568,10604445729),(1585,1117010919181975702),(1595,129202415288454),(1597,166033839439910),(1600,129206508986507),(1604,10604478497),(1605,113260301500449),(1607,126454441230369),(1609,86871821565985),(1610,203417369329699),(1612,1139547061341741286),(1623,856725236946700783730016108570),(1625,12483543073),(1632,1396179110094872614),(1636,70730204155700334916419614),(1639,119857371365409),(1640,128653464518689),(1642,6174736416),(1657,708176662587380121594640662619),(1660,1040450275608043655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27632e86b10139 0x4de162849d13fd 0x105c66a845714d9 0x51604482c5011e) (w 0x1428388d512d5 0x36c13d81350a66 0x1a4200880d0336 0x1e344e9874314ae)) (q (w 0x12c1628329005e 0x1704274868316fe 0x1609b80890a06 0xffc1f4855d0d19) (w 0x116c1b383c30c7e 0x1e543c386b712aa 0x13a41ce87890f1a 0x4dc00282c50a4a))) (q (q (w 0x6ec0444005828a 0xb12002c2c5000a 0x2bfc566402f831a 0x22ec35b84df0da2) (w 0x22419482c505c6 0x32cc392802f000a 0x2bd2002c05f0006 0x14392402f901e)) (q (w 0xb1c57a40059966 0xe001800480bf 0x1638686810f6d 0xa044c3e30f7d) (w 0xc4400141378626 0x52e11e8002828b 0xa0a9c2410005 0x58c001415d8ad6)))) (q (q (q (w 0x5860b0800282bf 0xa0aac1550005 0x544001416385f6 0x5360a6800282a3) (w 0xa0bbc3030005 0xc8c00141858632 0x63619280028313 0xa0c8c2fd0005)) (q (w 0xbcc001419d8602 0x72e17a80028387 0xa0e8c2a90005 0x274400141e9862e) (w 0x7c635d800283db 0xa0fdc9e10005 0x262c00142159546 0x8ee38c8002844f))) (q (q (w 0xa11ec7370005 0x1f0c001423f9606 0x93e1d480028483 0xa129cbdf0005) (w 0x23ec00142579002 0x96e4d6800284b3 0xa015c02b0005 0x9400142198432)) (q (w 0x2cc4ee85448007 0x1622012c0eb0162 0x111c3e7425d87b2 0x185429f416382c6) (w 0x1f9a12fc9dd0efe 0xab43bf42639102 0x1e43b642678eea 0x19e410b426981c6))))) (q (q (q (q (w 0x16fa10bc58f0406 0x7aa139c4a7094a 0xeca0a8c151029a 0x1244143c571140a) (w 0x1ddc13387788513 0x1d240b187be84cf 0x66c00a859e82c7 0x18b200ac5030b82)) (q (w 0x14ba0afc16102be 0x8c449a86030796 0x586281864d005a 0x1a9a145c3f1031d) (w 0x1dfc384860308ca 0x33cc3e8428f8efa 0x2efc0ef80a2854f 0xb745a242a98206))) (q (q (w 0x8940cd42ad8e6a 0xaac39842af8802 0x186443985bd0372 0x6cc525851b0326) (w 0x1cc44dd87388557 0x16f415682ab0372 0x6cc28d81930cea 0x5da154c2a9050a)) (q (w 0x238c5b042b78526 0xabc4a4892c8573 0x1d6424e85030b82 0x2efc3f187790e6a) (w 0xc1c1c142bf89ce 0x269413f802501e2 0x5f404c8bbd057a 0x1fac27482a50d3a)))) (q (q (q (w 0x1de43f182dd057e 0x2efc3ac87d90e6a 0xebc39440998b1a 0x1a441d892c857f) (w 0x1cd43ac84e7055e 0x8c09187ea8587 0x170443982c30247 0x1fd416e85030a36)) (q (w 0x1d643ec87790fc6 0xaa42ba8099177e 0xaa65a282848133 0x292c30c82b1036d) (w 0x64c2de851b10e6 0x81a158c1b3191e 0x2ecc0be834b0992 0xac401882a502da))) (q (q (w 0x1eec66783cb192a 0x323c0c2808103fe 0x6a42c68c891882 0x6dc0d982850016) (w 0x2c92018c4e90d3a 0x24e413b833f152e 0x22840ff82a50506 0x6e439887330e76)) (q (w 0x1a0c43980310562 0x6cc14284e90a36 0x2cb2018c099036e 0x127412988e70b3a) (w 0x134c2bc40818062 0x28f421586790ab6 0x13cc02180870b1e 0x66c283802509e2)))))) (q (q (q (q (q (w 0x9bc135856f0802 0x2ef43f0830504fa 0x7fc0fe81f7065a 0x140c2e081d51682) (w 0x23d452586a50c32 0x2660c9869f0a36 0x75616982990a95 0x81e3aa87d71526)) (q (w 0xdb40be83b50e89 0x5b4019833f0946 0x1f41038491054a 0x21cc2ff884100d2) (w 0x64c2de8cc10a36 0x5b42518382840f 0xabc01280f104fe 0x140c2e084010bce))) (q (q (w 0x64c2de8cc10d3e 0x9b45de41d783ae 0x81c0ebc1d7058b 0xe0c2a58278840f) (w 0xb5c14c8a9301e2 0x2cfc1698bbd0426 0x81c3a887d50fc2 0x149411680991982)) (q (w 0x16f428d88730b1a 0x21242b740998326 0x292c30c891b0a0e 0xb36135880c858f) (w 0x2dfc16689290961 0x1dd428d867513ba 0x1dd43bb82c7101a 0xada04ccb7f0132)))) (q (q (q (w 0xb1c16983050466 0x1c8c39989a503fe 0x64c2de80990e62 0x2caa040c0310102) (w 0x246a04cc6db17b2 0x1ac13d8099116e 0x7fc0eb85ff1082 0x69204cc51b10e6)) (q (w 0x1be401681a585da 0xade5ec86d883af 0x8b404c8b3f1416 0x1304452409996fe) (w 0x21cc13c891b0402 0xd2406942c78a36 0xb1c13582a51722 0x2bc02b827f04fa))) (q (q (w 0x14c4241807d177a 0x1b44ee87770822 0x149404c873d0eea 0x146c33a85750b1a) (w 0x264116887e8133 0xc4040857505e2 0x1c42c78a8e8103 0x2ef41578cc105ae)) (q (w 0x140c2e087650fbe 0x2660ff81930b7a 0x140c2e080f9055d 0x5da069c51b10e6) (w 0xabe59686af1092 0x3ac0ec84a3029d 0x1a9416b82d30af2 0x16f40ff84e701a6))))) (q (q (q (q (w 0xb5a163ca4b0326 0x33045de8a8f0b1e 0x64c2de87ab0e8a 0xb1a167c07100fa) (w 0x139c04080990ab2 0x28f454981e0858f 0xcfc0e084b50a96 0x1f441d883b306da)) (q (w 0x1ed4660821311be 0xb1c3ee876115e2 0x1a403b807d00e2 0x2040ff809901a6) (w 0xc424e825309ce 0x64c2de851b0cea 0xb1e1b5813c83c3 0x1564196821311d9))) (q (q (w 0x1f543f387e9167e 0x186435281e10ea2 0x94c04085251496 0x15ea0f0c49d0062) (w 0x1a941968579058e 0x9ec2bf42c78c32 0x234439c8bbd1496 0x786018808103c2)) (q (w 0xb6e3be84ab0af1 0xb6c171cbf504f1 0x17d4302829b0a82 0x2034057827d151e) (w 0x1cf427384010336 0x140c2e08b7f0ee6 0x146c4398a4b0d4a 0x70214dc1930d3e)))) (q (q (q (w 0x237c3b883b106da 0xa6c0348975029e 0x18545258619151a 0x1dcc3ba87230efe) (w 0x70604081e10e7a 0x8dc11a81590421 0x12441528a2d02fa 0x19d43b287df0fde)) (q (w 0x16f40ff8cc10a36 0x128c0f241598326 0x124461d839f145a 0x940788237046a) (w 0x100407c85ff01a6 0x1a7c28d867510e6 0x64c2de81ff1982 0x146c33a812e83c3))) (q (q (w 0x8dc1f88bc6825f 0x17fc01280f10436 0x64c34f84010bce 0x146c33a81ff0962) (w 0x190427283d28423 0xdac26986790cfa 0x110c2bc854307d2 0x292c35281f705a2)) (q (w 0x15e214dc0f10ab2 0x9dc13c83830436 0x15e214dc29b1982 0x940a782db8946) (w 0x64c34f8a4b0d4a 0xb4c0ec81e10ab2 0x64c2de815905ae 0x1f40ee415983fe))))))) (q (q (q (q (q (q (w 0x2364108833f00d2 0x5643b082630fda 0x56628d86750a4a 0x15645de827f058d) (w 0x1f543f387e903bb 0x292c29281590ea2 0x142c01f824284c7 0x17fc48d8033002e)) (q (w 0x6447c85e68067 0x130c14c80330706 0x28b446c85411982 0x1cec45081ff1876) (w 0x1cc446887390e66 0x19d4131871f0e5e 0x64c34f85bd0a36 0xad41f585c48033))) (q (q (w 0xa92019c0b90b72 0x15c01982010036 0x140c2e084010336 0x83c0c9869f0a82) (w 0x292c352851b0cea 0x1a423989748067 0x1df430a87770066 0x1c8c12f877f13ba)) (q (w 0x6439e87730eea 0xc40e081930d3e 0x16f447b403f8102 0x38c0eb40b98326) (w 0x140c2e084010902 0x75e03582b68383 0x83e24e88ab0061 0x3e406984910421)))) (q (q (q (w 0x4ba108c51b10e6 0xb5a121c06903fe 0x30ec1528365042e 0x1ebc3d587450922) (w 0x84403e80710486 0x19d42ba852503fe 0x85e0c985bd0a36 0x13940c584690f95)) (q (w 0x283454981cd00c6 0x2ef436c83050612 0x38c37c86b7134a 0x10040cd8b3f01e2) (w 0x1d4428185c10382 0x18e10b87e90faa 0x75c36c8aff167d 0x85c031806b0317))) (q (q (w 0x86c11a810080c7 0x1cc2080c5e70bfe 0x1ca2097c069025e 0x28c4080812f0746) (w 0x7fc61d88d906ca 0x1cc4399873b1142 0x1a7c031871f0e5e 0x83c28d81930cea)) (q (w 0xfc2ba80810a4a 0x2f6436740638062 0x4be1298a950d6e 0x157c2a082b50659) (w 0x18643b9824703f2 0x7060c9869f1496 0x83e54a8b011145 0xd9410d83f113bd))))) (q (q (q (q (w 0xa940b682770036 0x5b40e0820e82db 0x10040cd802500ae 0x1dfc39e85750a4a) (w 0x21cc28185c116fe 0x1dd40c9869f0a36 0x25d20e0c77713ba 0x704107c0690512)) (q (w 0x146c33a812f0eee 0xfc03187750e46 0xfe018849d0102 0xa140d980f50c4d) (w 0xfc647803f00c7 0x18e0318c8e8103 0x5f2097c49d1155 0x3bc1fd83830886))) (q (q (w 0x1c7c6608a2d05ae 0x16f428d86750e5e 0x7fc152834b0326 0x330435081008383) (w 0xd94394833f0382 0x228461d847f054a 0x19d42de812f0e66 0x1cc40ff851b0326)) (q (w 0x6cc040871f0e5e 0xc4292803f050a 0xfe42287e28063 0x1f8c28185c10585) (w 0x80a040c167177e 0x21140ef412f86ca 0x186409b8bc50146 0x77c16741c19496)))) (q (q (q (w 0x7fc5df87f303c2 0x1f6409187f483c3 0x7842ba8bbf0eb2 0x146c43981ff0382) (w 0xfe5258619007e 0xa6416c80b30a89 0x31ec2f380170706 0x7fc61d84c90506)) (q (w 0x1cc439a87331142 0x21cc159803f0e5e 0x1a7c2de851b0cea 0xc404081670326) (w 0xfe0ff85de802f 0x4c2040c9170a35 0x66c07582d109ca 0x7f413784010902))) (q (q (w 0x1a7c28185c10c52 0x163c04140b38326 0x2cc13c80710a96 0x146c0c988730b7a) (w 0x2a4c54785ef0926 0x139c01882b3177a 0x2ce39887d50ea2 0x2cc091c23310a5)) (q (w 0xc1419740b3893a 0x8cc05c829302ee 0x4c65258619007e 0x70629a8b8f0d41) (w 0xcfc14c8a3d11b1 0xc415986a10172 0x9f413f807100ee 0x146c33a84e701a6)))))) (q (q (q (q (q (w 0x72205cc0b30262 0x2a3c2a5858f0532 0x2e43a287ab1526 0x16f401882b30262) (w 0x34c038807d0326 0x20a05cc4e70166 0x1274429408381d6 0x1ca441680548263)) (q (w 0x8cc2ff806909f2 0x2ef413d8a8f0262 0x7fc00b80310566 0x1c7c05981930b7a) (w 0x1dc202ac0b90e5e 0x127410084e513ae 0x66c17187750e7a 0x21cc28185c109ce))) (q (q (w 0x9bc0e040b38a36 0x9f42fa80b312ea 0x2ef413d8a93151e 0x1cf400b80310566) (w 0x146c33a87230ee6 0x2f202ac0550eea 0x4e42188713039a 0x38c2c7802d0df2)) (q (w 0x1004240819b01b6 0x2ce3a885030b82 0x2cc05cc26f03a9 0x1adc5498a8f0db2) (w 0xc41598019177a 0x1d440c985bd002e 0x2ce02a87310faa 0x163c09c830f0659)))) (q (q (q (w 0x9f405c84010336 0x2ef45498a8f04fe 0x1f5439880b30b1a 0x170401882b30ea2) (w 0x16f452586190a06 0x22c425840b38326 0x1c413f827d147a 0xacc041821100ee)) (q (w 0x16f428d86750a4a 0x2e613d81ff0326 0x228413f827d1791 0x2ef405c871f0e5e) (w 0xc415980190aea 0x146c33a80170a4a 0x6605981ff00aa 0x8cc05cc0d902ed))) (q (q (w 0x7fc0c985bd007e 0x6c1c140bd826e 0xb4c16b817d0532 0x1c7c3978733054a) (w 0x163405e827f040e 0xacc05981ff0032 0x1540c985bd0062 0x8d401281f88033)) (q (w 0x20413b8401046e 0x64c34f851b10e6 0x146c33a820e8103 0x9f40fc40b38eee) (w 0x1494159857502da 0xca05ec7730e7a 0x2f43be825f0c2a 0x66c040802500ae))))) (q (q (q (q (w 0xacc3bf80b30802 0x146c43985030b82 0x1dcc39e81930d3e 0x1ddc4ee87230eea) (w 0x13d416682a48067 0xec41d9836d067e 0xacc040806912ea 0x1dcc28d88f516fe)) (q (w 0x1ddc4ee87230eea 0x7e400d84b48103 0x66c0128057073e 0x19d428185c10802) (w 0x960c9869f0a36 0x9bc136817d0969 0x20413e8a93004a 0x27743bb80330b1a))) (q (q (w 0x1cf43b987750e46 0x15428d86750032 0x5e01882b3002e 0xdb446f887b028d) (w 0x1f432b85050196 0x140c1198069032a 0x1274647803f0bce 0x5e407d4019850a)) (q (w 0x146c0c988730b7a 0x139c0d980190e62 0xa2438a4019802e 0xa4c0658177028a) (w 0xb64119806900fa 0x323c0ff803f0bce 0x146c33a828501ea 0x1ca2012c1930b7a)))) (q (q (q (w 0x11fc1528069109a 0x1cc439981ff0bce 0x6cc00c8285004a 0x5a00cc031002e) (w 0x35414f402580c6 0xb5c3638c89028a 0xa040c986cb0b7a 0xc4012873103fe)) (q (w 0x6400b81b30016 0x6415880168033 0x15664780168067 0x11fc49c894f0e51) (w 0x9439988a10e76 0x6428d88f5036e 0x1542f38069050a 0x9600b81b30066))) (q (q (w 0x64c2de82a90365 0x1540ff80250cbe 0x9600c80170366 0xd2c39c8083073d) (w 0x16425184c903ca 0x43415282371286 0xab41558c7b1876 0x4dc6478bc503fe)) (q (w 0x21cc33a85bd004a 0x6cc00c851b0326 0xc41598017050a 0x302012c12b002f) (w 0x5bc0f74031913a 0x2ac3898a0d0a96 0xb441f862d02a2 0xecc3e5833f0062)))))))) (q (q (q (q (q (q (q (w 0x1a403586d911be 0x149427382b3004a 0x1f543a8849d11b6 0x4d429887ad0fd2) (w 0x15641634025802e 0x75c3f38a4b0063 0x9459f82130256 0x14943a887d50fd2)) (q (w 0x9600b849d04a6 0x23640ed84a1029d 0x1a404c83b3067e 0x146c33a84e701a6) (w 0x53a019c59f01d6 0xcc3db87ab0e8a 0x94069859f01d6 0x139c00b81350a62))) (q (q (w 0x1cb458281bc804b 0x4d4282888906da 0x13e2019c49d002e 0xfc2ff827b00d2) (w 0xce39880330466 0x1cc424e81230bfd 0x21418f4055804a 0xb4c14c839e80af)) (q (w 0x1d403d8bbd1526 0x3304019872900aa 0x140c0c986570b7a 0x1c7c397873103fe) (w 0x19c3b84025804a 0x66c03488df0762 0x140c3b685c10cae 0x94391877f0a62)))) (q (q (q (w 0x66a012c017026a 0x4d428185c105aa 0xa0c088850e80ab 0x1eac3a28cc11692) (w 0x61c0ff8055125a 0x167c00a819b01d6 0x170400b81350a62 0x21cc52586190a06)) (q (w 0x940c985bd0a36 0x44418582b8802b 0x7fc6608b490506 0x1cbc398873b0e6a) (w 0x186427380150e3e 0x16f428d88731496 0x940b380250326 0x12740ce88e6802b))) (q (q (w 0x5424e8948804b 0x2d24125823880ab 0x1d142a585f918f6 0x1c402a8b2f125a) (w 0x186443980eb0336 0x292c28d859f0b82 0x4d429880250a06 0x15600a84e7002e)) (q (w 0x186442284ad0e69 0x15600a80551496 0x5c00a802502cd 0x4bc258401580aa) (w 0x19d43ac802311b2 0x592011c1ff0a36 0x1eb436c883f02be 0x140c2e089110a62))))) (q (q (q (q (w 0x85c0ac4025826a 0x170424b802d004a 0x5c00a81350a06 0x1545df802280ab) (w 0x125c038802d004a 0x4d4298859f0336 0x5428185c1002e 0x150414c83828047)) (q (w 0x17fc0808559145a 0xd940c9869f1462 0x19d461d81ff054a 0x6c16b40258a36) (w 0x1cbc38f85bd004a 0x960ff82a50326 0x1ca41d282c509e9 0x149401280690766))) (q (q (w 0x146c39d88a111ea 0x7fc39982a5067e 0xe9415f40258e62 0xa0c49c85e706da) (w 0xa9419f80250e6a 0x1ccc450873b03fe 0x146c47a80230e62 0x5343894023802a)) (q (w 0x215c31681bd08ba 0xecc41c815f06da 0x1eb436c883f0762 0x5f41524025826a) (w 0x7fc2c6820680ab 0x66c0168069004a 0x4d424b89110a62 0x140c32b8b7f107a)))) (q (q (q (w 0x7fc1628054804b 0xa6400d839e80c7 0x9dc54982d305ae 0x184c2e18cc100c6) (w 0xa9402a823716fe 0x1c7c397873303fe 0x8c2c680250e62 0x1c1a00dc015002e)) (q (w 0x1b45df8779011e 0x5c09a85310eda 0x1162011c01b0e46 0x1de4133893904e2) (w 0x13a434181930ce6 0x1a43bb877513ba 0x1a401182870efe 0x1dd4298819b0eda))) (q (q (w 0x19cc00d89dd0e46 0x4d45bf8193107a 0x1ec200ac017002a 0x125c0168893108a) (w 0x292c30c807d00d2 0x1f3200dcb7f107a 0x125c1604023841a 0x2ef2012cb7f107a)) (q (w 0xb5a02ac2cf04de 0x65c198806384de 0x18643098055004a 0x1a400a8a4b16fe) (w 0x33043ec8a9280cf 0x9dc11b839f0506 0x3c4075861304f2 0x2dfc2e180f90802)))))) (q (q (q (q (q (w 0xcfc06680e08103 0x10c433087fe8107 0x12fc20984c3082e 0x211436086fd0106) (w 0x186404081f5101a 0x36c281863d1496 0x20f40cd813501c6 0x3d4016889916fe)) (q (w 0xee01d849f0802 0x10c51e82b3055d 0x14cc28384f109e6 0x7d413584bb09b6) (w 0x9f413d8135045a 0x9344ea408184fe 0xcec3d586890c86 0x163c0008a3d094e))) (q (q (w 0x9e466082370706 0x2ef413e827f0102 0x127c01d85250b1a 0x1a7c3098a4b0c32) (w 0x3ac27486830326 0x66c2e180f901e2 0x100407a8b7f107a 0x9ec01385fc8003)) (q (w 0x292c30c83310fda 0x9c44c8000804f 0x2cc420080f5005a 0x54033803b093e) (w 0x59a000c1ab0206 0xbc4000c0010356 0x22a01dc103004f 0x1864256406786ae)))) (q (q (q (w 0x1f32040c1730bba 0x1fcc1db822f123a 0x3e414181350fb2 0x2edc2e18bbd0a62) (w 0xec0008b7f0802 0xa8c0164083804e 0xec02a8082810b 0x30ac0a581768107)) (q (w 0x297c20783d50432 0x4d437e843109c6 0x38c5de819b0506 0x2dfc200883d01b6) (w 0x54013803b0002 0x20e01d80850106 0x20c045cbbf1259 0x12a41064027804e))) (q (q (w 0x1f343ac80f5073a 0x2140348067177e 0x4323802d08f6 0x19e013803b002a) (w 0x19c01381a10075 0x59a013c00105e2 0x6013800105e2 0xe54013c1530da9)) (q (w 0x10c467c865b03da 0x2ef414181830dfa 0x28c201dc40101c6 0x13943368a930926) (w 0xa0c3ec87cd00cf 0x1645de819b0cee 0x170c41e869f01e2 0xec5bf81930802))))) (q (q (q (q (w 0x139c25482a3005a 0x1f6401887f28077 0x19dc141827f00b2 0x2dfc5258bbd0b86) (w 0x54254803b0107 0x9e201dc1030002 0x1512020c2770082 0x8cc1e2827905a2)) (q (w 0x275c5bd8909091e 0x64c34f8b7f0b86 0xc3c14a8ba08133 0x1fec0d684e5065a) (w 0x1f42059c7df0fa6 0xc2033c7dd00ce 0x19c018c55905b6 0x1eda033c27f0d4a))) (q (q (w 0x9fc04c80670166 0x2ef407c813504fa 0x188c2e1869f0336 0x292c0c980f10b82) (w 0x12a4200850316fe 0x540dd852509ce 0x52033c03b0002 0x6ec01d40998376)) (q (w 0x1c7c0ee40b3802a 0x2f639c8a4b0e5e 0x1494033873b0166 0x400a84a90076) (w 0x264561403b80aa 0x2b0c29280bd0076 0x54254803b0e76 0xdbc0cc403b8002)))) (q (q (q (w 0x104c19f860706e6 0xa0c3f586fd0862 0x3ac06d80f9177a 0x188c31e80f101c6) (w 0x120401682c90336 0x170c20085030b82 0x2edc000803b16fe 0x12a404140678116)) (q (w 0x19e000801500ce 0x11f443680390b1d 0x1a1420b842719f2 0x1c0c3ef84a9076e) (w 0x149448483db01c6 0xd8423883508073 0x1aa43e9860700e6 0x2ef413e803880e7))) (q (q (w 0x1fec0398a4b0d4a 0x3e4240863d0952 0x3c40758b7f0b86 0x17040cd81350802) (w 0x11a44af40398a06 0x24dc182871b039a 0x20e5bf8623134a 0x1f42045c38304f1)) (q (w 0xc2454984e50106 0x1f7438086e1134a 0x4d407880e301f2 0xa0428185c10336) (w 0x2dfc2e18401177a 0x12a45de827f0062 0x170c07c8a4b0d4a 0x195466a403196fe))))))) (q (q (q (q (q (q (w 0x20e3e88bcb06de 0x2cc429280310071 0x140c2e08481005a 0xa6c3da4031893e) (w 0x1eac3d787b7003e 0x3e407580f10062 0x12a420084810336 0x184c2e185030b82)) (q (w 0x149452586a516fe 0x19c02a849f1662 0x7e01d8001002a 0x2cc405e40318206) (w 0x12a401880398a4a 0x1cec01d849f002a 0x10200fc01f0002 0x123c1e2854505a2))) (q (q (w 0x16401688990d32 0x3ac07a80f10336 0x17042e1869f01b6 0x140c5bf81930802) (w 0x2264042403189ce 0x7a018c031093e 0xee03480151126 0xec0168bbf0045)) (q (w 0x170c0cb805911be 0xe742548b7f0036 0x5400f803100d2 0x12c0c1835c8047) (w 0x12e41e584488083 0x283c0208b6b0f9a 0x6c0168197177e 0xc4011849f1132)))) (q (q (q (w 0x11c200dc015003e 0xfdc026834f192a 0x2840b0893506c6 0x8e01681930d3e) (w 0x100407a86470059 0x2f6a018c015003e 0xc7c1e587d3126e 0xec19f802d079e)) (q (w 0x188c0cb86a111be 0x140c5bf80250c9a 0x1a400a8001003e 0xc6018807700e2) (w 0x35a01dc0910dc1 0x10601680f50876 0x10fa02ac06f0fd9 0x2ac0a182d704de))) (q (q (w 0x1bc02584390076 0xec41b68055111e 0x13a401286130d06 0x1dc038806916fe) (w 0xb407a840100d6 0x2264020849f1132 0x8a012c49f1662 0x1c401680f5073a)) (q (w 0x12a4200802500ee 0x3d4000801b1662 0xc424f8899005a 0x40c00dc015003e) (w 0x1c1423281128047 0x234439c8181083e 0x7c51b812d0e56 0x6c00a80010e76))))) (q (q (q (q (w 0x44c39c40258046 0x2924582841711a2 0x7c0008015033e 0xc601280230036) (w 0x7c124847b0e71 0x1cac01180010e76 0x6c012872d0062 0x127c01c8022803f)) (q (w 0x12a400d873b003e 0x1cfa00dc001002a 0x27941ed8513004e 0x26a00fc06d081e) (w 0x1df430a8603151a 0x188c352801f0bb6 0x2dfc5258bbd01b6 0x1cf403684a90906))) (q (q (w 0x7e292876d0efe 0x1dcc0d38b950ef9 0x1dc43bf852509ce 0x1ad200fc167003e) (w 0x188c5de8023951a 0x1cf40c7802596fe 0x140c331877d0ee6 0x1dfc3b6849f1662)) (q (w 0x1c8c00a801f02ce 0x59a00fc0010036 0xc3414740278036 0x1dfc09681810e12) (w 0x1df2018c06d033e 0xc43b8824908f6 0x1b40cf802d0efe 0x1a9430182fe8063)))) (q (q (q (w 0x9c01881cf1496 0x1b43bf801f033e 0x600a80010036 0x5d200aca8d00b5) (w 0x4dc5e2401b8ec6 0x198c00d89a4803f 0x8c0ba401b8a06 0x9e30c865d0047)) (q (w 0x2a3c2f882050115 0x8e413c403184fe 0x9f454781f90bea 0xe62e180f9101a) (w 0x6e4000c1890001 0x1f4c09d871c8077 0x25e44fe849e8083 0x554517405589b2))) (q (q (w 0x16e0c4801680b3 0x1741ca821503d5 0x2f644ca880f0346 0xec561405d96d6) (w 0x1cb41c380a680cf 0xa14005813502aa 0x32241bc805880d7 0x34414f406d8002)) (q (w 0x32045b58c930c2e 0x3104644896f030a 0x27a042c03b0002 0x1cec498836d0916) (w 0xf2c281864d010a 0xa1401d806d0e5a 0xdd412240858002 0x3dc243822b0282)))))) (q (q (q (q (q (w 0xcfc18f823101de 0x127c3998b6b0972 0x25bc38f81b3010a 0x140c32b864d037e) (w 0xec036872d0796 0x19c0c48001050a 0x121c0778a6480db 0x1cb4008826100fe)) (q (w 0x4d40aa8c93007a 0x6cc00b85e7007e 0xa0c0e38c890e3e 0x1cd428186570c9a) (w 0x1b43988001050a 0x624033839d0076 0x155c2cb825a802f 0x110c2bd873b007f))) (q (q (w 0x1b639c841f00cf 0x2c52586a500aa 0x1a940334055850a 0x17439c841f1496) (w 0x5c4b78c8900aa 0xec00082850352 0x3224035805a80ab 0x16e000803b00aa)) (q (w 0x5343998a170511 0x17c0d980190066 0x140c32b8c890312 0x15439881930ce6) (w 0x25bc00b805b0076 0x292c352806d0002 0xec00082851912 0x1194186817e8003)))) (q (q (q (w 0x6659782d6802f 0x2019c34500ad 0x10d44674001831a 0x159c45a813703d2) (w 0x1eca01dc0010442 0x145c2d340558002 0x12412c811680af 0x10a402b40498932)) (q (w 0x766208001003a 0x84051405580aa 0x23bc1ec801c80af 0x15400080491622) (w 0x76620800100ae 0x20f4393897502e5 0x7d419f82910c9e 0x126441589190972))) (q (q (w 0x46a02ac02d0002 0x1cd4496877905ba 0x15e62088130772 0x1a9435e857d0f69) (w 0xa443278649107a 0x223414b84c3067e 0x90404680070416 0x15c24c882b00aa)) (q (w 0x7401686c705f2 0x1e620803b0002 0x326400ec0210091 0x1f404040218002) (w 0x15604387388093 0x154024899b0f69 0x144401086c705f2 0x1e01d8c41000e))))) (q (q (q (q (w 0x182c4ba807d0031 0x211414186190806 0x1e0c480068043 0x106c05685fb0285) (w 0x1bc435687b701ca 0x1f42ee85d10e8a 0x186430e807100ee 0xb414188450806)) (q (w 0x1774013403b8d8e 0x1fd43bc84810806 0x1ec437e87d90eb2 0x1b1c016803b125a) (w 0x400e882b000e 0x7424c89791882 0x4c378403b8002 0x20f42ea87ab0e8a))) (q (q (w 0x193c038807d0c46 0x16641e283fd10fa 0x1c620803b05f2 0x74363802d1056) (w 0x8c3f4401d8002 0x87c0ff86f90faa 0x197430c807d0806 0x1dfa01dc6bd0bba)) (q (w 0x8e3b986ed0046 0x186432e80f90076 0x1af42f185dd10e6 0x1be201dc07d0806) (w 0x22b2024c0e301a6 0x124376805300f2 0x12601d807d0002 0x12202ac27b1539)))) (q (q (q (w 0x38c313404989ce 0x15e378876d0f5a 0x182c01340498092 0x6a02dc87905ae) (w 0x1cec397871f04fe 0x5d403a83f08037 0x188440d866304ee 0x39c00d83310c32)) (q (w 0x1cec0ff805b01be 0x1b9c39487230e62 0x3104024871f0e5e 0x1db200dc007003a) (w 0xee01d80498412 0x1cc439d81ff00b5 0x1cbc37387290e46 0xb4363803b0e3e))) (q (q (w 0x740038c410036 0x2ef413e80a8800f 0x7639d81ff0037 0xa003c189000d) (w 0x144001403b8772 0x242a028c1ab0002 0x120c024405b84ae 0x144024c02d0d8e)) (q (w 0xa2c38040519882 0x3c409f86f70e06 0x1ecc01188ad01c6 0x170c09a80af01f2) (w 0x14c424186630c46 0x24ec03e850316fe 0x9ec00082830006 0x2a413784008047))))))))) (q (q (q (q (q (q (q (w 0x1bc43b687b701c6 0x9f401187ab0e8a 0x1446208001177a 0x21d2011cc410092) (w 0xe0a010c021167a 0x26942ff8125056a 0x1be437d86eb0426 0x3ac07180f10dee)) (q (w 0x84001822d0906 0x1c011849b0482 0x1e620807d0002 0x14c3b882690801) (w 0x403e80070dda 0x1e01180571882 0x1bdc374801b0e05 0x424180e3167a))) (q (q (w 0x14c03c87708043 0x8600080210dda 0x1db4597801b0f6d 0x1c01087ab0e8a) (w 0x1e0118c410002 0x292010c6c70905 0x46c308860b00e2 0x1db459786ad0032)) (q (w 0x843d587450de2 0x8c003802d0d8e 0x108c04340079882 0x401d802f0e72) (w 0x6600387291882 0x1cec52580270541 0x14ea010c72f0e3e 0x2694150812504fa)))) (q (q (q (w 0x7fc1cb80df07de 0x401080190e62 0x1ca4397871f1882 0x6600386e70e46) (w 0x1cd411680cf10fd 0x640168bbf0042 0x310400386e70e52 0xaf2003c18d0312)) (q (w 0x3ea00ccbbf0866 0x10145114021827a 0x40c48333038a 0x133c0e184248047) (w 0x992011c0010046 0x2dda013c57b1636 0x9c2ab88b50396 0x40c48335054e))) (q (q (w 0x169c0348896804f 0x8cc27b84fb04ea 0xcd4013818502ee 0x24c0a4402f8002) (w 0x93c41f88271222 0x2524013802f026a 0x8c00081890006 0x318c4618116804f)) (q (w 0x40e881890a9a 0xf044cb8876805f 0x13fc0ae8507107e 0x9c0c8802f146a) (w 0x204430c881b0bba 0x187c45783330c3a 0xa0c0c480230662 0x8e00380010006))))) (q (q (q (q (w 0x9e00084991291 0x62400cc0190059 0x8e0118007004e 0x14443c881cb16f1) (w 0x8c0138c990002 0x2efc0014023800e 0x10da017c001004f 0x1c017819f1492)) (q (w 0x1efc20280b48077 0x1c1c000808f110e 0x1c017803b0936 0x824081403b8046) (w 0xec024c02d02ce 0x15e0dd80518312 0x119c28e81fb10e1 0x1bb4072877080bb))) (q (q (w 0x19e0c4820900bf 0x19c39180970e71 0x144016805d00cf 0x1c0c4803b00ae) (w 0x1fe457b82ee80af 0xec00081890476 0x8c02b849b00a2 0x24f430580e88047)) (q (w 0x1b9c39187310e72 0x144363802d006e 0xec17c818900ae 0xec01680670046) (w 0x8e62081890046 0x2fc0d885830de9 0x224c0348001144e 0x1dfa01bc19f082e)))) (q (q (q (w 0x62401b87710b06 0xde0cf8417144e 0xdc58286ff1089 0xc51384170506) (w 0x8c0008007033e 0xde0dd81890092 0xe140f88b0d18ed 0xee003804b0002)) (q (w 0x5741aa89151219 0x1260258001085e 0x62401d849b0032 0xd7a00cc037000e) (w 0x7c458681eb03ce 0x402583850dca 0x126c024875a80a3 0xdc003801900a2))) (q (q (w 0x1be411281d28033 0x12607186e90e06 0x9c3638bbf0579 0x14601b80010312) (w 0x111403b8071024d 0x44d284010b3e 0x15c02488ac80af 0x62a02ec18909ce)) (q (w 0x20f420085a9036a 0x434054406796fe 0x1bdc37487030df2 0x22b40718b3d0092) (w 0x8ec5bf85c300ce 0x40c4805d0936 0x8ec57f8a9480bb 0x15440640678002)))))) (q (q (q (q (q (w 0x1b3c5ec80670936 0x62402e8b7f0d6e 0xdc02880190046 0x7600e873080a3) (w 0x14438f872f0e46 0x40c480370046 0x1760c480ba80a3 0x17438f872f0039)) (q (w 0x17c391401d8002 0x64028802d003a 0x660118189006e 0x4a00ec437033d) (w 0x18642e7883d00e2 0x1cf43b986ed0596 0x8245258b7f0802 0x6400e802d0d8e))) (q (q (w 0x23a2009c0070312 0x1a0c054859103e6 0x2efc274827d058e 0x2ef44d283ef1496) (w 0x1c8c11187390e76 0x12a4009871f0e5e 0x40c480190046 0x1004026814e8027)) (q (w 0x1cf43b987710efe 0x624011803b00ae 0x36c1ec8c62803b 0x66c09f8038806f) (w 0x2dfc4d2883d0612 0x1dd43bf80dd029e 0x12439e87730dda 0x139c00e8037115a)))) (q (q (q (w 0x62400c80130046 0x1a4239401d8002 0x6245df81df0802 0x1bdc374853a806f) (w 0x407180eb024a 0x1df4541877e8073 0xdc45680390dda 0x2ef44d2827d04fe)) (q (w 0x8c00e849b04ba 0x1c0c480190026 0x2dc0a740078002 0x1dfc200859f0232) (w 0x82439e87730596 0x8c003802d0d8e 0x6a003c1890032 0x1c8c000872f0e3e))) (q (q (w 0x1cc439d81ff0033 0x62400980070e46 0x1e0c68c410046 0x1d845a0801b0ff5) (w 0x1eb2009c0010fba 0x765bf84830b52 0x8e57f82df1529 0x1b3a01bc0f50039)) (q (w 0x2ec3bc40399416 0x2efc00087350006 0x76429d403b8312 0x7fc42a82d30946) (w 0x94331818e8093 0x1df43b6877f0a06 0x2ef2012c73d0ee6 0x1fa201dc03b00aa))))) (q (q (q (q (w 0x189c3f387cb0492 0x11c003404d81ea 0x400740478002 0x14442cb85a6801f) (w 0x1560dc803a80a3 0x9dc420803d00fd 0x3dc07783450b86 0x307c40f88250d56)) (q (w 0xa0c20f81ff098a 0x15438f882b0e62 0x3c1738051036e 0x2540008c89030a) (w 0xec14281b312de 0x1ec0778128801f 0x146000803317ae 0x14416b80ef0451))) (q (q (w 0xa0c63d85e7007a 0x27f201ec1ff050a 0x20ac3988aab0986 0x11ec39440518002) (w 0x21cc01e873500a2 0x146c2de864b0ce6 0x25400584e70326 0xec14281b312de)) (q (w 0x15441587310e3e 0x16f40bd403d8002 0x107c0c98661091a 0x1cc40ff803d05ce) (w 0x15438f872f1056 0x40d9800f02ae 0x3e0c4803b050a 0x159c614846700b5)))) (q (q (q (w 0x7e0038001003e 0x47a01dc0010189 0xf60aa800108d2 0xb2028c0010cd5) (w 0x1eda02ac0f50f66 0x1ebc5e986c902fe 0x408580030772 0x19c2001c01f000e)) (q (w 0x1864393826f177e 0x3d45258b7f0802 0xe00f8003005a 0xe001803b0175) (w 0xe001803d0175 0x574083838f044d 0x1f1c1ec8009085e 0x61a004c001000e))) (q (q (w 0x126c004403b8c4e 0xb43ad80368013 0xe00780030012 0xdb411e868712d9) (w 0x12c02c8b6b101a 0x1c241e08a8b0d9e 0xa0c3bf8509002e 0x43bb8779003e)) (q (w 0x2bfc1468b168013 0x136407e8b311276 0x30c00fc0070002 0x1db2004c009006f) (w 0x1dfc0b183b910e2 0x126c3bb8709002e 0x5e3bc8001001e 0xf60c2846b0f9d))))))) (q (q (q (q (q (q (w 0x21dc04e84c90b75 0x26945258693077e 0x5c01e877f0a12 0x1dcc39e85750ef2) (w 0x43ba800f0eee 0x1db40998530802f 0x5c028877f0eb6 0x14c01680090eea)) (q (w 0x3c00080030e7a 0x2601780ba8007 0x40038431018d 0x71200bc0090176) (w 0x1d240e880890862 0xea028c0070002 0x5c017802d01ea 0x74421883e2805f))) (q (q (w 0x8b43a487bf119e 0xee000823b000e 0xd63e980410069 0xd9c139847909b9) (w 0xd42ba804199aa 0x126c01d80070862 0x126c01d87110002 0x1edc3548606806b)) (q (w 0x2f6c02285fe80b3 0x1f429886070f96 0x163a022c92b08b6 0x181c07c8a8f0086) (w 0x21cc03e8531177a 0x9e2021c51b0c76 0x12d4498819709da 0x1ea43d78029165e)))) (q (q (q (w 0x9cc54680430f5a 0xcfc1e28059008a 0x3ac0788413081e 0x408e801d01b6) (w 0x292c30c80070862 0x18ec43981930ce6 0x1adc0ad401d8a36 0xdf403040298ece)) (q (w 0x115c22d843d0e9e 0x7440b80290082 0x11c01d823b0aea 0x400381a50862) (w 0x220c01a816b0936 0x5c007802f09d2 0x59a00bc0bb0006 0x292c04e401d806e))) (q (q (w 0x116c28480c9098e 0x1de402882830efe 0x1dc43b985750002 0x105c01140298eea) (w 0x1dc435b89550d9e 0x126c01480010476 0xa401d877f0eee 0x5c3bb801d0936)) (q (w 0x40c001c00f0006 0x5c00f8064802f 0x8b457a40178006 0x7400d873a803b) (w 0x5c39881ff0206 0xc38f872f0e46 0xf7434c40038002 0x224c0278aa501fe))))) (q (q (q (q (w 0x5e0038001106a 0x6ac004c00902cd 0x105c29880048037 0x154487813502aa) (w 0x6c000805701b6 0x2032002c0bb144e 0x3b4546814f0062 0x1bc30c887301e6)) (q (w 0xb4525851b16fe 0x1ddc3be877f00a6 0x4002873d0ee6 0x6c2548003001e) (w 0x1ed403e8082800b 0x8bc617401d8fda 0x19842bc8427094e 0xedc0398a8d1086))) (q (q (w 0x18ec52586a50c32 0x9fc13e80f101d6 0x146c43980f9177a 0x1edc3d580148047) (w 0x3e40cd80230f52 0x146c4398a4b0c32 0x1ea2011cbbd01e2 0x8c03e8197021e)) (q (w 0x15c06d801d07ea 0x12a400185030b82 0x6c00280090a4a 0x22cc5f8401d801e) (w 0x20fc5258cd50c32 0x3fc34c83dd001a 0x67c1a98417067a 0x40018007003a)))) (q (q (q (w 0x3605d801b000a 0x1b3c09a81cd12bd 0x25d43b683bb0ca6 0x199a00ec45b000e) (w 0x105c48980170072 0x42f9801d033e 0xc3438482550ee2 0x1dc422d8477060a)) (q (w 0x1400687770efe 0x3c00080090036 0x2a340b8823e800b 0x193430c84570e12) (w 0x292c5bf8cd50d02 0x1dfc3ba86030a06 0xb4104873d0ee6 0x126c000801b04ba))) (q (q (w 0x260018005001e 0x2ec0008707004d 0x59a006c003000a 0xc002800d0e0e) (w 0x5e0318400801b 0x1f2c0b280150fd1 0x292c30c87d50ea2 0x16f40008048802b)) (q (w 0x5c07580f1002a 0x2ef4196827d04fe 0x1864026802d0026 0x340c985bd1496) (w 0x1600180050012 0x734406827b0815 0x11c4928aa50e12 0x255436784170c06)))))) (q (q (q (q (q (w 0x1dfc3b880250d6e 0x345258b7f000a 0x1600180070012 0x1a0c163859104a1) (w 0x7dc0ff826b04fa 0x26942748a4b177e 0x1c7c39d8019177a 0x1ccc39c87230e5e)) (q (w 0x6ac0814009801e 0x62400180050012 0x41424d86c48007 0x6e40014005807a) (w 0x2c00280068013 0x3c00180011912 0x155c1ef8552800b 0x2dac31c861702ba))) (q (q (w 0x6dc56184890096 0x55c000896f003e 0x3c6688009000a 0xc1405c400d8006) (w 0x31ec2448233035e 0x1a41708ad08027 0x1d6c5798c8b13ea 0x8ec0ff80130e6a)) (q (w 0x554006849b191e 0x322400581a9000e 0x55c4b78cd10002 0x146c43981930b7a) (w 0xa140d98009000a 0x4a003c00f0006 0x13545b581f70056 0xaec56183bf0616)))) (q (q (q (w 0x2b8c29b81af10ee 0x25bc254801f036e 0x292c349871f0aea 0x64c2de8cd102ae) (w 0x2c14007851b10e6 0xc0d98005000e 0x4410e400b8012 0x31ec09a8c93046e)) (q (w 0x64c2de8cd10026 0xc142851b10e6 0x502006c1ff001e 0xf341fc834700ea) (w 0x32bc1b7803313ea 0x5ac6688c8b1992 0x13a4448871f1912 0x64c339864b0b7a))) (q (q (w 0x3c142851b0c76 0x145828003199e 0x440f181088023 0x7fc006873515e6) (w 0x2c24d8c8f0476 0x64c3398007199e 0x1c7c397800502ae 0x3c4b780010012)) (q (w 0x1232002c0030366 0xb9c20f8c89007e 0x1e0018285000a 0x2b8c14184d10229) (w 0x1984397871f036e 0x5a2005c285083e 0x2c414e823701ee 0x7dc5cb812105ae))))) (q (q (q (w 0x360c985bd0002 0x1cbc1b488430041 0x3400585250cc2 0x1c0ab848d0ac6) (w 0xb9c004871f083e 0x3c66881b3000a 0xb5a005c003050a 0x7fc08682d30882)) (q (w 0x21cc2b1800d0016 0x64c28d848d0b7a 0x1cbc20f800702ae 0x1417380090e3e) (w 0x334414280010366 0x6340c4800f0006 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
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
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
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
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u114 := (R u102 (R u98 Z1740 98) 102)
  have u38 := (R u102 Z1905 102)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u23 Z936 23),(R Z2195 u59 59),Z3542⟩,⟨Z328,(R u32 (R u23 Z1190 23) 32),(R u63 Z2401 63),Z3801⟩,⟨Z543,(R u95 Z1487 95),(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨Z716,(R u102 Z1887 102),Z3112,(R Z4051 u29 29)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z999 82),(R u48 Z2230 48),Z3618⟩,⟨(R Z401 u104 104),Z1268,(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨(R Z590 u28 28),(R Z1548 u96 96),(R u102 Z2795 102),Z3962⟩,⟨(R u95 Z753 95),(R u40 Z1962 40),(R (R Z3224 u125 125) u128 128),Z4095⟩⟩,⟨⟨(R u1 Z211 1),Z1069,(R Z2299 u61 61),Z3697⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R (R Z2646 u119 119) u123 123),Z3884⟩,⟨(R Z639 u29 29),Z1751,(R (R Z2934 u59 59) u61 61),(R Z3985 u29 29)⟩,⟨(R u32 Z794 32),(R u48 (R u40 Z2031 40) 48),Z3337,Z4120⟩⟩,⟨⟨(R u102 Z283 102),(R u82 Z1114 82),(R u48 Z2341 48),Z3760⟩,⟨Z517,Z1423,(R (R Z2696 u100 100) u114 114),Z3916⟩,⟨Z663,(R u40 (R u34 Z1800 34) 40),Z2977,Z4013⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2111 u97 97) u106 106),Z3463,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z952,Z2211,Z3560⟩,⟨Z335,(R u32 Z1200 32),(R u48 (R u40 Z2450 40) 48),Z3810⟩,⟨Z547,(R u32 Z1513 32),Z2755,Z3944⟩,⟨Z720,Z1894,(R (R Z3120 u123 123) u128 128),(R Z4057 u29 29)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1009 82),(R u48 Z2236 48),Z3635⟩,⟨(R Z405 u104 104),Z1280,Z2594,Z3861⟩,⟨Z606,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u40 Z2878 40),Z3969⟩,⟨Z777,Z1997,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4104⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1077 18),Z2311,Z3716⟩,⟨(R u65 Z452 65),(R u82 Z1331 82),Z2654,Z3896⟩,⟨Z647,Z1765,Z2947,Z3995⟩,⟨Z805,Z2074,Z3384,Z4125⟩⟩,⟨⟨Z300,Z1126,(R u102 Z2364 102),Z3765⟩,⟨Z522,Z1430,Z2706,Z3920⟩,⟨Z670,(R u40 (R u34 Z1811 34) 40),Z2995,(R Z4034 u29 29)⟩,⟨(R u82 Z902 82),(R u34 Z2119 34),Z3488,Z4157⟩⟩⟩,⟨⟨⟨Z88,(R Z966 u87 87),(R Z2220 u123 123),Z3578⟩,⟨(R Z349 u87 87),(R (R Z1230 u87 87) u96 96),Z2499,Z3823⟩,⟨Z556,Z1532,Z2781,Z3951⟩,⟨Z724,(R u102 (R u98 Z1937 98) 102),Z3195,(R Z4062 u29 29)⟩⟩,⟨⟨Z172,Z1021,Z2259,Z3644⟩,⟨(R u1 Z420 1),Z1286,(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨Z616,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2907 u119 119) u128 128),Z3975⟩,⟨(R u32 Z783 32),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3321,Z4110⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1088 18),(R (R Z2325 u111 111) u125 125),Z3733⟩,⟨Z486,Z1355,Z2665,(R Z3902 u29 29)⟩,⟨Z652,Z1770,(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨(R (R Z827 u96 96) u112 112),Z2083,Z3434,Z4131⟩⟩,⟨⟨(R u23 Z314 23),(R u23 Z1141 23),(R u63 (R u48 Z2385 48) 63),Z3784⟩,⟨Z529,(R Z1442 u96 96),(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨Z697,Z1867,(R (R Z3016 u106 106) u114 114),Z4040⟩,⟨(R u82 Z910 82),(R u34 Z2131 34),Z3495,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z982 18),(R u48 Z2224 48),Z3614⟩,⟨Z382,Z1251,Z2525,Z3830⟩,⟨Z560,Z1536,Z2788,Z3958⟩,⟨(R Z747 u31 31),(R u102 (R u98 Z1950 98) 102),(R (R Z3200 u61 61) u64 64),Z4081⟩⟩,⟨⟨Z194,(R Z1048 u29 29),Z2276,Z3680⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),(R (R Z2641 u119 119) u123 123),Z3880⟩,⟨Z620,(R u34 (R u1 Z1669 1) 34),Z2912,Z3979⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 (R u40 Z2019 40) 48),Z3327,Z4114⟩⟩,⟨⟨(R (R Z270 u2 2) u38 38),(R u82 Z1103 82),(R u48 Z2330 48),Z3741⟩,⟨(R (R Z510 u66 66) u106 106),(R (R Z1367 u31 31) u59 59),Z2678,Z3912⟩,⟨Z657,Z1792,Z2966,Z4009⟩,⟨(R u18 (R u1 Z838 1) 18),Z2102,Z3452,Z4145⟩⟩,⟨⟨Z318,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u63 Z2394 63),Z3793⟩,⟨Z534,Z1478,Z2736,Z3934⟩,⟨Z704,(R u102 Z1880 102),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4046⟩,⟨(R u23 Z924 23),Z2174,Z3524,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z937,(R Z2196 u59 59),Z3543⟩,⟨Z330,(R u32 (R u23 Z1191 23) 32),(R u63 Z2402 63),Z3803⟩,⟨Z544,(R Z1498 u125 125),(R Z2751 u125 125),Z3939⟩,⟨Z717,(R u102 Z1888 102),Z3113,(R Z4053 u29 29)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1000 82),Z2231,Z3619⟩,⟨(R Z402 u104 104),Z1271,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z594,(R u127 (R u95 Z1592 95) 127),(R Z2801 u114 114),Z3964⟩,⟨(R u95 Z758 95),(R u40 Z1965 40),(R (R Z3225 u125 125) u128 128),Z4097⟩⟩,⟨⟨(R u1 Z212 1),(R Z1070 u87 87),(R Z2300 u61 61),Z3703⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),Z2647,Z3885⟩,⟨(R Z643 u29 29),Z1754,(R (R Z2935 u59 59) u61 61),(R Z3986 u29 29)⟩,⟨(R u48 Z795 48),(R u40 (R Z2034 u38 38) 40),Z3339,Z4121⟩⟩,⟨⟨Z287,(R u82 Z1115 82),(R u48 Z2342 48),Z3762⟩,⟨Z518,Z1424,(R (R Z2697 u100 100) u114 114),Z3917⟩,⟨Z664,(R u34 Z1801 34),Z2978,Z4014⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2112 u97 97) u106 106),Z3464,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z953,(R (R Z2217 u111 111) u123 123),Z3572⟩,⟨Z341,Z1224,(R u48 (R u40 Z2453 40) 48),Z3813⟩,⟨Z548,(R u32 Z1515 32),Z2762,(R Z3945 u29 29)⟩,⟨Z721,Z1898,(R (R Z3122 u123 123) u128 128),(R Z4059 u29 29)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1010 82),(R u48 Z2240 48),Z3637⟩,⟨Z406,Z1282,Z2598,Z3864⟩,⟨Z612,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2881 u55 55) u64 64),Z3970⟩,⟨Z778,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3317,Z4106⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1081 18),Z2320,Z3719⟩,⟨Z455,(R u82 Z1332 82),Z2655,Z3897⟩,⟨Z648,Z1766,Z2948,Z3996⟩,⟨Z808,Z2076,Z3417,Z4127⟩⟩,⟨⟨(R u23 Z308 23),(R u23 Z1130 23),Z2365,Z3771⟩,⟨Z524,Z1436,Z2710,Z3921⟩,⟨Z671,(R u34 Z1813 34),Z2998,Z4036⟩,⟨(R u82 Z903 82),(R u34 Z2122 34),Z3489,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z970,(R (R Z2221 u111 111) u123 123),Z3579⟩,⟨(R Z352 u87 87),Z1235,Z2511,Z3826⟩,⟨Z557,Z1533,(R u102 Z2782 102),Z3955⟩,⟨Z725,(R u102 (R u98 Z1938 98) 102),Z3196,(R Z4063 u29 29)⟩⟩,⟨⟨Z175,Z1023,(R (R (R Z2270 u100 100) u106 106) u112 112),Z3651⟩,⟨(R u1 Z421 1),Z1288,(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨Z617,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3976⟩,⟨(R u48 Z784 48),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3323,Z4111⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1089 18),(R (R Z2326 u111 111) u125 125),Z3735⟩,⟨Z491,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2670,Z3906⟩,⟨Z653,Z1789,(R (R Z2961 u123 123) u125 125),Z4006⟩,⟨(R (R Z828 u96 96) u112 112),Z2086,Z3437,Z4132⟩⟩,⟨⟨Z315,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u63 (R u48 Z2388 48) 63),Z3787⟩,⟨Z530,(R u95 Z1474 95),(R (R Z2724 u55 55) u61 61),Z3929⟩,⟨Z701,Z1868,(R (R Z3017 u106 106) u114 114),Z4042⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z2134 34),Z3496,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z983 18),Z2226,Z3615⟩,⟨Z385,(R Z1256 u29 29),(R (R Z2537 u97 97) u114 114),Z3831⟩,⟨Z564,Z1545,(R u102 Z2789 102),Z3959⟩,⟨(R Z748 u31 31),(R (R u102 Z1955 102) u104 104),(R (R Z3201 u61 61) u64 64),Z4083⟩⟩,⟨⟨(R u1 Z205 1),Z1057,Z2281,Z3684⟩,⟨(R u65 Z437 65),(R u18 Z1306 18),(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨Z622,(R u34 Z1726 34),Z2922,Z3980⟩,⟨(R u48 Z790 48),(R u48 (R u40 Z2020 40) 48),Z3328,Z4116⟩⟩,⟨⟨Z275,(R u82 Z1107 82),(R u48 Z2332 48),Z3756⟩,⟨Z512,(R u95 Z1368 95),Z2680,Z3913⟩,⟨Z658,(R (R Z1794 u97 97) u100 100),Z2969,Z4010⟩,⟨(R u18 (R u1 Z840 1) 18),Z2103,Z3456,Z4147⟩⟩,⟨⟨(R u23 Z319 23),Z1182,(R u63 Z2396 63),Z3794⟩,⟨Z539,Z1479,Z2745,Z3935⟩,⟨Z705,(R u102 Z1881 102),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4047⟩,⟨Z926,Z2179,Z3536,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z941,Z2198,Z3553⟩,⟨Z331,(R u32 Z1197 32),(R u48 (R u40 Z2446 40) 48),Z3806⟩,⟨Z545,Z1500,(R (R Z2752 u119 119) u125 125),Z3940⟩,⟨Z718,Z1892,(R (R Z3118 u123 123) u128 128),(R Z4054 u29 29)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1007 82),Z2233,Z3620⟩,⟨(R Z403 u104 104),Z1274,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨Z597,(R u127 (R u95 Z1595 95) 127),Z2859,(R Z3965 u29 29)⟩,⟨(R u95 Z767 95),Z1971,(R (R Z3226 u125 125) u128 128),Z4099⟩⟩,⟨⟨(R u1 Z213 1),(R Z1072 u87 87),(R Z2302 u61 61),Z3704⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),Z2652,Z3886⟩,⟨Z645,Z1763,(R (R Z2938 u59 59) u61 61),Z3993⟩,⟨(R u48 (R u32 Z796 32) 48),Z2064,Z3341,Z4122⟩⟩,⟨⟨(R u102 Z288 102),(R u82 Z1119 82),(R u48 Z2345 48),Z3763⟩,⟨Z519,Z1428,(R (R Z2699 u100 100) u114 114),Z3918⟩,⟨Z665,(R u34 Z1802 34),Z2989,Z4015⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2114 u97 97) u106 106),Z3465,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z963,(R Z2218 u111 111),Z3575⟩,⟨Z344,Z1227,(R (R u48 Z2458 48) u64 64),Z3816⟩,⟨Z551,(R u32 Z1516 32),(R Z2776 u38 38),Z3949⟩,⟨Z722,(R Z1904 u97 97),Z3177,(R Z4060 u29 29)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1011 82),(R u48 Z2241 48),Z3639⟩,⟨(R u1 Z411 1),Z1283,Z2604,Z3866⟩,⟨Z613,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2898,Z3971⟩,⟨(R u32 Z780 32),(R (R Z2006 u104 104) u111 111),Z3318,Z4108⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1083 18),(R (R Z2323 u111 111) u125 125),Z3722⟩,⟨Z478,(R u82 Z1334 82),Z2656,Z3899⟩,⟨Z650,Z1768,Z2958,Z3997⟩,⟨Z814,Z2077,Z3427,Z4129⟩⟩,⟨⟨Z309,(R u23 Z1132 23),(R u102 Z2375 102),Z3773⟩,⟨Z525,Z1440,Z2719,Z3923⟩,⟨Z690,Z1852,Z3004,Z4038⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z3491,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z971 18),(R (R Z2222 u111 111) u123 123),Z3602⟩,⟨Z353,Z1239,Z2512,Z3827⟩,⟨Z558,Z1534,Z2783,Z3956⟩,⟨Z726,(R u102 (R u98 Z1948 98) 102),(R (R Z3198 u61 61) u64 64),(R Z4064 u29 29)⟩⟩,⟨⟨Z184,(R u23 Z1027 23),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3661⟩,⟨(R u1 Z423 1),(R u18 Z1293 18),(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3977⟩,⟨(R u32 Z785 32),(R (R Z2010 u111 111) u119 119),Z3324,Z4112⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1094 18),(R (R Z2328 u111 111) u125 125),Z3738⟩,⟨Z497,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2671,Z3907⟩,⟨Z654,Z1790,(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨(R u18 (R u1 Z833 1) 18),Z2088,Z3439,Z4141⟩⟩,⟨⟨(R u23 Z316 23),(R (R (R u23 Z1153 23) u31 31) u55 55),(R u63 (R u48 Z2390 48) 63),Z3789⟩,⟨Z531,(R u95 Z1475 95),(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨Z702,Z1872,Z3071,Z4044⟩,⟨Z917,Z2170,Z3498,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z997 82),(R u48 Z2228 48),Z3616⟩,⟨Z387,(R Z1260 u29 29),(R (R Z2538 u97 97) u114 114),Z3835⟩,⟨Z565,Z1546,(R u102 Z2793 102),Z3960⟩,⟨(R Z749 u31 31),Z1958,Z3221,Z4091⟩⟩,⟨⟨(R u1 Z206 1),Z1058,Z2283,Z3686⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),(R Z2644 u123 123),Z3882⟩,⟨Z631,(R (R u34 (R Z1729 u2 2) 34) u38 38),Z2932,Z3983⟩,⟨(R u48 Z792 48),(R u40 Z2021 40),Z3333,Z4118⟩⟩,⟨⟨(R u102 Z277 102),(R u82 Z1109 82),(R u48 Z2333 48),Z3758⟩,⟨Z513,(R u95 Z1372 95),Z2682,Z3914⟩,⟨Z659,(R (R Z1795 u97 97) u100 100),Z2971,Z4011⟩,⟨(R u82 (R u65 Z859 65) 82),Z2106,Z3460,Z4149⟩⟩,⟨⟨(R u23 Z320 23),(R u32 (R u23 Z1184 23) 32),(R u63 Z2398 63),Z3799⟩,⟨Z541,(R u95 Z1484 95),(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨Z706,(R u102 Z1882 102),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4048⟩,⟨(R u23 Z934 23),(R Z2191 u59 59),Z3539,(R u23 Z934 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z951,Z2200,Z3559⟩,⟨Z333,(R u32 Z1199 32),(R u48 Z2448 48),Z3809⟩,⟨Z546,(R u32 Z1512 32),Z2753,Z3942⟩,⟨Z719,Z1893,(R (R Z3119 u123 123) u128 128),(R Z4055 u29 29)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1008 82),(R u48 Z2235 48),Z3632⟩,⟨(R Z404 u104 104),Z1277,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z598,(R u127 (R u95 Z1598 95) 127),Z2872,Z3967⟩,⟨(R Z772 u111 111),(R Z1984 u55 55),(R (R Z3227 u125 125) u128 128),Z4103⟩⟩,⟨⟨(R u65 Z221 65),Z1076,Z2309,Z3706⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),Z2653,Z3895⟩,⟨Z646,Z1764,Z2946,Z3994⟩,⟨(R u48 (R u32 Z797 32) 48),Z2065,Z3372,Z4123⟩⟩,⟨⟨(R u102 Z293 102),(R u82 Z1120 82),(R u102 Z2363 102),Z3764⟩,⟨Z520,Z1429,Z2700,Z3919⟩,⟨Z669,(R u40 (R u34 Z1810 34) 40),Z2992,Z4016⟩,⟨(R u82 Z901 82),(R (R Z2115 u97 97) u106 106),Z3467,Z4156⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z964 u87 87),(R (R Z2219 u111 111) u123 123),Z3577⟩,⟨(R Z347 u87 87),(R (R Z1229 u87 87) u96 96),Z2488,Z3817⟩,⟨Z554,(R Z1525 u29 29),(R Z2779 u38 38),Z3950⟩,⟨Z723,(R u102 (R u98 Z1936 98) 102),Z3194,(R Z4061 u29 29)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1012 82),(R u48 Z2242 48),Z3641⟩,⟨(R u1 Z417 1),Z1285,(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨Z614,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3973⟩,⟨(R u48 Z781 48),(R (R Z2007 u104 104) u119 119),Z3319,Z4109⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1087 18),(R Z2324 u111 111),Z3724⟩,⟨(R Z483 u2 2),Z1341,Z2664,Z3901⟩,⟨Z651,Z1769,(R (R Z2959 u123 123) u125 125),Z3998⟩,⟨(R (R Z826 u96 96) u112 112),Z2080,Z3432,Z4130⟩⟩,⟨⟨(R u23 Z310 23),(R u23 Z1135 23),(R (R Z2378 u106 106) u112 112),Z3774⟩,⟨Z528,(R Z1441 u96 96),(R (R Z2721 u55 55) u61 61),(R Z3924 u29 29)⟩,⟨Z695,Z1866,(R (R Z3015 u106 106) u114 114),Z4039⟩,⟨(R u82 Z907 82),(R u34 Z2128 34),Z3493,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z974 18),Z2223,Z3613⟩,⟨Z380,Z1245,Z2513,Z3829⟩,⟨Z559,Z1535,(R u102 Z2787 102),Z3957⟩,⟨Z735,(R u102 (R u98 Z1949 98) 102),(R (R Z3199 u61 61) u64 64),Z4079⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),(R u23 Z1039 23),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3670⟩,⟨(R u1 Z424 1),(R u18 Z1297 18),Z2623,Z3879⟩,⟨Z619,(R u34 (R u1 Z1668 1) 34),(R (R Z2911 u104 104) u128 128),Z3978⟩,⟨(R u48 Z786 48),(R u48 (R u40 Z2016 40) 48),Z3325,Z4113⟩⟩,⟨⟨Z244,(R u18 Z1095 18),Z2329,Z3739⟩,⟨(R (R Z509 u66 66) u106 106),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2673,Z3908⟩,⟨Z656,Z1791,Z2965,Z4008⟩,⟨(R u18 (R u1 Z836 1) 18),Z2089,Z3445,Z4143⟩⟩,⟨⟨(R u23 Z317 23),(R (R (R u23 Z1154 23) u31 31) u55 55),(R u63 (R u48 Z2392 48) 63),Z3792⟩,⟨Z532,(R u95 Z1476 95),Z2733,Z3932⟩,⟨Z703,(R Z1875 u38 38),(R (R Z3092 u59 59) u64 64),Z4045⟩,⟨(R u23 Z922 23),Z2172,Z3517,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z998 82),(R u48 Z2229 48),Z3617⟩,⟨Z400,Z1265,(R (R Z2539 u97 97) u114 114),Z3837⟩,⟨(R Z588 u28 28),(R Z1547 u96 96),Z2794,Z3961⟩,⟨(R Z750 u31 31),(R u40 Z1959 40),Z3223,Z4093⟩⟩,⟨⟨(R u1 Z207 1),Z1059,(R Z2297 u61 61),Z3691⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),(R (R Z2645 u119 119) u123 123),Z3883⟩,⟨Z633,Z1746,(R (R Z2933 u59 59) u61 61),Z3984⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 (R u40 Z2028 40) 48),Z3335,Z4119⟩⟩,⟨⟨(R u102 Z282 102),(R u82 Z1113 82),Z2339,Z3759⟩,⟨Z515,(R Z1391 u123 123),Z2691,Z3915⟩,⟨Z660,(R (R Z1796 u97 97) u100 100),Z2972,Z4012⟩,⟨(R u82 (R u65 Z862 65) 82),Z2109,Z3462,Z4151⟩⟩,⟨⟨Z322,(R u32 (R u23 Z1187 23) 32),(R u63 Z2399 63),Z3800⟩,⟨Z542,(R u95 Z1485 95),(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨Z713,(R u102 Z1886 102),Z3111,Z4049⟩,⟨(R u23 Z935 23),(R Z2193 u59 59),Z3540,(R u23 Z935 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
