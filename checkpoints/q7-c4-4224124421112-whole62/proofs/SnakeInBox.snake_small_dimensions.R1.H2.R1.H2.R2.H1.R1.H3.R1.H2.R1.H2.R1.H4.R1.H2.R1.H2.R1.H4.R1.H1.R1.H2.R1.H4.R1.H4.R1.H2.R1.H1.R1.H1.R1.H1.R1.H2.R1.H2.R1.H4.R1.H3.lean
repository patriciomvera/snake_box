import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2253949 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 127008023109831) (lf 3408183) (lf 9518817198302440800262)) (node (lf 1269899) (lf 7852433491) (lf 3375481) (lf 1269899)) (node (lf 12684992683) (lf 1876195) (lf 16107044892) (lf 12684992683)) (node (lf 31339772813337) (lf 2007157) (lf 1015866) (lf 31339772813337))) (node (node (lf 22541666230281) (lf 12175202411205714526218) (lf 3195205) (lf 22541666230281)) (node (lf 1859747) (lf 119311441748119) (lf 3408255) (lf 1859747)) (node (lf 62125695688749) (lf 62129454243913) (lf 868387) (lf 62125695688749)) (node (lf 11584834534455804051482) (lf 136905641238745) (lf 117661569302606) (lf 11584834534455804051482))) (node (node (lf 5436219409) (lf 15906611405) (lf 3490145) (lf 5436219409)) (node (lf 100617059377319) (lf 136903762043081) (lf 868368) (lf 100617059377319)) (node (lf 63225878454323) (lf 9150666052578913616040) (lf 11677769774) (lf 63225878454323)) (node (lf 1548473) (lf 8658067569) (lf 1876074) (lf 1548473))) (node (node (lf 30238247673863) (lf 7583965257) (lf 3539307) (lf 30238247673863)) (node (lf 15637815465) (lf 778319) (lf 16107044888) (lf 15637815465)) (node (lf 9002857885867424759956) (lf 62129722695761) (lf 12214681654) (lf 9002857885867424759956)) (node (lf 1876169) (lf 3522841) (lf 1015914) (lf 1876169)))) (node (node (node (lf 1597575) (lf 7896134315035445444742) (lf 3522871) (lf 1597575)) (node (lf 10478164980977407000588) (lf 14564368595) (lf 3473785) (lf 10478164980977407000588)) (node (lf 15906349229) (lf 1892455) (lf 11677319203) (lf 15906349229)) (node (lf 66524279136281) (lf 68727329415253) (lf 1876163) (lf 66524279136281))) (node (node (lf 11476885643) (lf 927853687049044106) (lf 3211591) (lf 11476885643)) (node (lf 1876137) (lf 118761685926038) (lf 3539327) (lf 1876137)) (node (lf 11215841098488869093392) (lf 66528037642313) (lf 933923) (lf 11215841098488869093392)) (node (lf 33539064504349) (lf 136905573990584) (lf 131955220676686) (lf 33539064504349))) (node (node (lf 3422773267) (lf 114363102478534) (lf 3309923) (lf 3422773267)) (node (lf 127005875298439) (lf 14161633435) (lf 1015824) (lf 127005875298439)) (node (lf 100617462112403) (lf 1630361895557480490) (lf 131953073193006) (lf 100617462112403)) (node (lf 581699) (lf 1056881) (lf 16643981413) (lf 581699))) (node (node (lf 12282159239) (lf 132505178595529) (lf 3441009) (lf 12282159239)) (node (lf 58827831894059) (lf 1585337443887579224) (lf 286748) (lf 58827831894059)) (node (lf 11437260579666835947558) (lf 13577380161131920359472) (lf 12214829110) (lf 11437260579666835947558)) (node (lf 1026937276964864194) (lf 3227941) (lf 16643981426) (lf 1026937276964864194)))) (node (node (node (lf 1335443) (lf 14027399367) (lf 3440955) (lf 1335443)) (node (lf 1261718) (lf 16443482325) (lf 3375485) (lf 1261718)) (node (lf 97318524510375) (lf 1612345298024710182) (lf 475171) (lf 97318524510375)) (node (lf 12416639157) (lf 112434676557187076642734132) (lf 16107044931) (lf 12416639157))) (node (node (lf 15944059559947) (lf 6241787981) (lf 3359063) (lf 15944059559947)) (node (lf 1026919682631073954) (lf 8120901719) (lf 11677319184) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 132506789404873) (lf 1015843) (lf 132503030849705)) (node (lf 68723570860061) (lf 14020102025498824900668) (lf 126458199326806) (lf 68723570860061))) (node (node (lf 12013756563) (lf 1712209) (lf 3424615) (lf 12013756563)) (node (lf 3288670247) (lf 1810525) (lf 12214255640) (lf 3288670247)) (node (lf 7852171315) (lf 62129722712109) (lf 12214288438) (lf 7852171315)) (node (lf 1630403) (lf 3326211) (lf 15435907174) (lf 1630403))) (node (node (lf 48932092846103) (lf 63227757764691) (lf 3359091) (lf 48932092846103)) (node (lf 783720904639398026) (lf 63229100089443) (lf 475164) (lf 783720904639398026)) (node (lf 11437260579116744491030) (lf 132506990543024) (lf 14362001466) (lf 11437260579116744491030)) (node (lf 56630687948871) (lf 3408175) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 11208417415) (lf 15638077641) (lf 3162431) (lf 11208417415)) (node (lf 811043) (lf 12617996333166656897046) (lf 3506557) (lf 811043)) (node (lf 11812593830) (lf 127558852591782) (lf 14362632278) (lf 11812593830)) (node (lf 16711622837) (lf 13872528070710125199448) (lf 16643981379) (lf 16711622837))) (node (node (lf 3154255879) (lf 15906480331) (lf 3375457) (lf 3154255879)) (node (lf 56628540153895) (lf 8120901705) (lf 13825064976) (lf 56628540153895)) (node (lf 1080961229026328744) (lf 136905372803273) (lf 11677491246) (lf 1080961229026328744)) (node (lf 4228341815) (lf 1056831) (lf 136353804124246) (lf 4228341815))) (node (node (lf 46731190542357) (lf 62127843434513) (lf 3342697) (lf 46731190542357)) (node (lf 11879653543) (lf 6241755165) (lf 14362001432) (lf 11879653543)) (node (lf 16443154611) (lf 68727060930637) (lf 117659958689846) (lf 16443154611)) (node (lf 11953940565911115726914) (lf 3547567) (lf 15436054630) (lf 11953940565911115726914))) (node (node (lf 1269787) (lf 14430150867) (lf 3539315) (lf 1269787)) (node (lf 4094042157) (lf 827491) (lf 14362001436) (lf 4094042157)) (node (lf 101167352135830) (lf 1666395641519816786) (lf 868410) (lf 101167352135830)) (node (lf 98531217785703672605851654) (lf 3211569) (lf 98531217785703672605851654) (lf 98531217785703672605851654))))) (node (node (node (node (lf 1138823) (lf 118211393151111) (lf 3424567) (lf 1138823)) (node (lf 51131384569883) (lf 5704933397) (lf 3408249) (lf 51131384569883)) (node (lf 15906218155) (lf 1908965) (lf 933916) (lf 15906218155)) (node (lf 66524279136309) (lf 68727597867123) (lf 13826023502) (lf 66524279136309))) (node (node (lf 40133852274697) (lf 13893214411) (lf 3260741) (lf 40133852274697)) (node (lf 10773348927599370633250) (lf 119311441649815) (lf 3441023) (lf 10773348927599370633250)) (node (lf 26941189333009) (lf 62129454243881) (lf 1335402) (lf 26941189333009)) (node (lf 11584834534455803985946) (lf 136904835801273) (lf 15369617486) (lf 11584834534455803985946))) (node (node (lf 10035389090457605734408) (lf 14832738445) (lf 3514795) (lf 10035389090457605734408)) (node (lf 100617059360903) (lf 119311374647496) (lf 16107044880) (lf 100617059360903)) (node (lf 63225878470707) (lf 1630362445917470794) (lf 15369355310) (lf 63225878470707)) (node (lf 1548465) (lf 1056893) (lf 16107044965) (lf 1548465))) (node (node (lf 47832447000599) (lf 5436416017) (lf 3285391) (lf 47832447000599)) (node (lf 15637881001) (lf 6376104025) (lf 933912) (lf 15637881001)) (node (lf 1499191) (lf 13577380161132188991568) (lf 131953610063926) (lf 1499191)) (node (lf 1745101) (lf 3522845) (lf 16107061360) (lf 1745101)))) (node (node (node (lf 1204363) (lf 8486430125394151096454) (lf 3211577) (lf 1204363)) (node (lf 10478164998020038606868) (lf 16443416787) (lf 3506553) (lf 10478164998020038606868)) (node (lf 8707709976289488486540) (lf 1612345848116297798) (lf 11678277678) (lf 8707709976289488486540)) (node (lf 66524279119897) (lf 68727329415221) (lf 15436636262) (lf 66524279119897))) (node (node (lf 13624369291) (lf 5436448843) (lf 3260743) (lf 13624369291)) (node (lf 1482925) (lf 118761685827734) (lf 196624) (lf 1482925)) (node (lf 11879702701) (lf 66528037642281) (lf 1335410) (lf 11879702701)) (node (lf 68723570860085) (lf 136904768684216) (lf 13825359950) (lf 68723570860085))) (node (node (lf 5570453523) (lf 13960339658) (lf 3342691) (lf 5570453523)) (node (lf 6715398561535624495238) (lf 1728667) (lf 229400) (lf 6715398561535624495238)) (node (lf 98968060313746) (lf 1941613) (lf 11677876270) (lf 98968060313746)) (node (lf 614467) (lf 3162371) (lf 16644874360) (lf 614467))) (node (node (lf 14429642887) (lf 114912791199944) (lf 3457393) (lf 14429642887)) (node (lf 58827831861259) (lf 1585337443887579216) (lf 1335324) (lf 58827831861259)) (node (lf 11437260579666835947542) (lf 132506789224625) (lf 548922) (lf 11437260579666835947542)) (node (lf 1630279) (lf 3309861) (lf 1015922) (lf 1630279)))) (node (node (node (lf 873787397950750854) (lf 14564270279) (lf 3473723) (lf 873787397950750854)) (node (lf 319523) (lf 1761367) (lf 3391869) (lf 319523)) (node (lf 96768768688294) (lf 128108608413863) (lf 1335354) (lf 96768768688294)) (node (lf 136901614297269) (lf 136905641074869) (lf 16107724912) (lf 136901614297269))) (node (node (lf 24740957921293) (lf 7315628109) (lf 3424599) (lf 24740957921293)) (node (lf 1368103) (lf 5973401625) (lf 12214255632) (lf 1368103)) (node (lf 16174686383) (lf 132506789404841) (lf 1335420) (lf 16174686383)) (node (lf 68723570810909) (lf 14020102025498824769596) (lf 14362165334) (lf 68723570810909))) (node (node (lf 14161436819) (lf 5436465225) (lf 3457383) (lf 14161436819)) (node (lf 3825541159) (lf 8389369941) (lf 475160) (lf 3825541159)) (node (lf 7852204085) (lf 68726792478797) (lf 12214362166) (lf 7852204085)) (node (lf 1663171) (lf 3350935) (lf 131956831289446) (lf 1663171))) (node (node (lf 10330573011789929414664) (lf 63227623530515) (lf 3391859) (lf 10330573011789929414664)) (node (lf 94569476931722) (lf 106993846205060452603936802) (lf 548892) (lf 94569476931722)) (node (lf 101717107859607) (lf 132506722107568) (lf 827450) (lf 101717107859607)) (node (lf 47834057990151) (lf 3440943) (lf 47834057990151) (lf 47834057990151)))) (node (node (node (lf 13355901063) (lf 15638143177) (lf 3350935) (lf 13355901063)) (node (lf 1368227) (lf 12617996333166656798742) (lf 3539325) (lf 1368227)) (node (lf 11745444006) (lf 127008761233574) (lf 1876003) (lf 11745444006)) (node (lf 16711622825) (lf 13872528070710125199416) (lf 16644595832) (lf 16711622825))) (node (node (lf 5301739527) (lf 14832771277) (lf 3408225) (lf 5301739527)) (node (lf 30239724199943) (lf 5973286937) (lf 14362001424) (lf 30239724199943)) (node (lf 1466419) (lf 136905372803241) (lf 13087653934) (lf 1466419)) (node (lf 4228341807) (lf 778303) (lf 14362312790) (lf 4228341807))) (node (node (lf 1237015) (lf 7583965261) (lf 3359083) (lf 1237015)) (node (lf 12416524455) (lf 8389369885) (lf 1875992) (lf 12416524455)) (node (lf 12685090997) (lf 68727060930605) (lf 12214640694) (lf 12685090997)) (node (lf 1646787) (lf 3383707) (lf 16107044970) (lf 1646787))) (node (node (lf 32437539397651) (lf 14430134419) (lf 3277173) (lf 32437539397651)) (node (lf 7315267629) (lf 860261) (lf 827420) (lf 7315267629)) (node (lf 101167352037526) (lf 1666395641519816754) (lf 16107044922) (lf 101167352037526)) (node (lf 118211393167559) (lf 3162419) (lf 118211393167559) (lf 118211393167559))))) (node (node (node (node (lf 1204359) (lf 127007486173319) (lf 3473719) (lf 1204359)) (node (lf 33537050976269) (lf 6241853525) (lf 3424633) (lf 33537050976269)) (node (lf 12685025453) (lf 1941733) (lf 16643981340) (lf 12685025453)) (node (lf 31339772715033) (lf 66528306159701) (lf 14362894422) (lf 31339772715033))) (node (node (lf 1138699) (lf 13758980235) (lf 3293509) (lf 1138699)) (node (lf 1417385) (lf 118211661586583) (lf 3473791) (lf 1417385)) (node (lf 62125695688721) (lf 66527500755017) (lf 16107044899) (lf 62125695688721)) (node (lf 11584834533905444192282) (lf 136905574121688) (lf 126457662455886) (lf 11584834533905444192282))) (node (node (lf 1204243) (lf 1695823) (lf 3539297) (lf 1204243)) (node (lf 127005875364007) (lf 136354006204616) (lf 933904) (lf 127005875364007)) (node (lf 92484965266054652776169490) (lf 1630362445917470762) (lf 126455514972206) (lf 92484965266054652776169490)) (node (lf 1515697) (lf 8658034801) (lf 16108003440) (lf 1515697))) (node (node (lf 12282159251) (lf 7583965201) (lf 3375473) (lf 12282159251)) (node (lf 1400875) (lf 6241853521) (lf 16643981336) (lf 1400875)) (node (lf 34638441930803) (lf 13577380161132188991536) (lf 12214747190) (lf 34638441930803)) (node (lf 1876173) (lf 3178789) (lf 136355548954736) (lf 1876173)))) (node (node (node (lf 1335435) (lf 8486466154191170060422) (lf 3359035) (lf 1335435)) (node (lf 10478164998020038606860) (lf 14832836821) (lf 3187075) (lf 10478164998020038606860)) (node (lf 1433647) (lf 1612345848116297766) (lf 12214255651) (lf 1433647)) (node (lf 66524279021593) (lf 68727597867093) (lf 868419) (lf 66524279021593))) (node (node (lf 13624500363) (lf 6241755211) (lf 3244363) (lf 13624500363)) (node (lf 1876141) (lf 118211594469526) (lf 229392) (lf 1876141)) (node (lf 132503030849709) (lf 108807456308923179341512744) (lf 16643981347) (lf 132503030849709)) (node (lf 33539064438813) (lf 68727329366077) (lf 136353267253326) (lf 33539064438813))) (node (node (lf 10134659219) (lf 13960339654) (lf 3359079) (lf 10134659219)) (node (lf 8486285992611741450374) (lf 1663131) (lf 1335320) (lf 8486285992611741450374)) (node (lf 1482805) (lf 68727060930667) (lf 136351119769646) (lf 1482805)) (node (lf 680003) (lf 3187075) (lf 1015909) (lf 680003))) (node (node (lf 14429905047) (lf 131955422757064) (lf 3482023) (lf 14429905047)) (node (lf 90067113590792198824411146) (lf 1585337443887546448) (lf 11677319196) (lf 90067113590792198824411146)) (node (lf 11437233557518980268054) (lf 132506990739664) (lf 1597498) (lf 11437233557518980268054)) (node (lf 47834058006599) (lf 3326245) (lf 16644014200) (lf 47834058006599)))) (node (node (node (lf 2617434119) (lf 15638012103) (lf 3506491) (lf 2617434119)) (node (lf 352291) (lf 48934106587207) (lf 3416479) (lf 352291)) (node (lf 96768768688294) (lf 127558852821190) (lf 1597603) (lf 96768768688294)) (node (lf 12416639145) (lf 134705476960436) (lf 933955) (lf 12416639145))) (node (node (lf 13691617421) (lf 7315496973) (lf 3490135) (lf 13691617421)) (node (lf 30239724216359) (lf 8120901717) (lf 475152) (lf 30239724216359)) (node (lf 16174686381) (lf 136904835915977) (lf 100067235512366) (lf 16174686381)) (node (lf 68723570745373) (lf 14020102025498287898684) (lf 131955757547606) (lf 68723570745373))) (node (node (lf 15944596496403) (lf 7583965263) (lf 3506535) (lf 15944596496403)) (node (lf 3825606697) (lf 6241820701) (lf 1597464) (lf 3825606697)) (node (lf 12416622771) (lf 68726792478765) (lf 13087719478) (lf 12416622771)) (node (lf 1728707) (lf 3449251) (lf 15435972710) (lf 1728707))) (node (node (lf 10330573028832560988180) (lf 63227757748243) (lf 3424627) (lf 10330573028832560988180)) (node (lf 1417261) (lf 125359560868002) (lf 1597468) (lf 1417261)) (node (lf 100617327796375) (lf 64329148555347) (lf 1876026) (lf 100617327796375)) (node (lf 56630687883271) (lf 3457327) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 13356032135) (lf 1663051) (lf 3547567) (lf 13356032135)) (node (lf 1400995) (lf 12617996332616565440534) (lf 3359103) (lf 1400995)) (node (lf 1450033) (lf 1908841) (lf 1876131) (lf 1450033)) (node (lf 1116994424628740264) (lf 13872528070710125068344) (lf 1015875) (lf 1116994424628740264))) (node (node (lf 5301985297) (lf 15906513101) (lf 3440993) (lf 5301985297)) (node (lf 56628540203047) (lf 8120901657) (lf 1875984) (lf 56628540203047)) (node (lf 32439284441139) (lf 8855486620552901755048) (lf 113261375242286) (lf 32439284441139)) (node (lf 4228309039) (lf 210015311609918) (lf 15436914790) (lf 4228309039))) (node (node (lf 30238247673875) (lf 5436448785) (lf 3391851) (lf 30238247673875)) (node (lf 15637749927) (lf 14832795852) (lf 15435874328) (lf 15637749927)) (node (lf 16443187381) (lf 130307430383788) (lf 15369420854) (lf 16443187381)) (node (lf 1679561) (lf 3522833) (lf 933994) (lf 1679561))) (node (node (lf 32437539397643) (lf 963886882651390098) (lf 3342709) (lf 32437539397643)) (node (lf 7315365933) (lf 893029) (lf 15435874332) (lf 7315365933)) (node (lf 100617260679318) (lf 1666395641519685682) (lf 933946) (lf 100617260679318)) (node (lf 127007486189767) (lf 3277107) (lf 127007486189767) (lf 127007486189767))))) (node (node (node (node (lf 1335431) (lf 127008023044231) (lf 3506487) (lf 1335431)) (node (lf 10478020865789331144716) (lf 7852499029) (lf 3449251) (lf 10478020865789331144716)) (node (lf 15906250925) (lf 2007269) (lf 1015836) (lf 15906250925)) (node (lf 66524279136297) (lf 66528306159669) (lf 1876035) (lf 66524279136297))) (node (node (lf 5033517067) (lf 13893197963) (lf 3342661) (lf 5033517067)) (node (lf 1482921) (lf 118761685926086) (lf 3506559) (lf 1482921)) (node (lf 62125695672337) (lf 66527500754985) (lf 16107462768) (lf 62125695672337)) (node (lf 1548349) (lf 136905574121656) (lf 13825294414) (lf 1548349))) (node (node (lf 5570224147) (lf 114912858300615) (lf 3162467) (lf 5570224147)) (node (lf 127005338427527) (lf 1728715) (lf 16643981328) (lf 127005338427527)) (node (lf 92487031319405306755432466) (lf 1630362445917274154) (lf 11677810734) (lf 92487031319405306755432466)) (node (lf 12617973936) (lf 1056889) (lf 933989) (lf 12617973936))) (node (node (lf 14429642899) (lf 132505178595533) (lf 3408241) (lf 14429642899)) (node (lf 58827831877675) (lf 12987084340327049003088) (lf 1015832) (lf 58827831877675)) (node (lf 34638441930791) (lf 13577380161132188794928) (lf 136351656640566) (lf 34638441930791)) (node (lf 1876181) (lf 3195173) (lf 16107143280) (lf 1876181)))) (node (node (node (lf 1597579) (lf 1646665) (lf 3391803) (lf 1597579)) (node (lf 1269911) (lf 16443449557) (lf 3219847) (lf 1269911)) (node (lf 11142112670088899674150) (lf 1612345848116068390) (lf 12215148598) (lf 11142112670088899674150)) (node (lf 11511025036863824265240) (lf 68727597867061) (lf 1597546) (lf 11511025036863824265240))) (node (node (lf 909820593553113227) (lf 7315497035) (lf 3162451) (lf 909820593553113227)) (node (lf 1876149) (lf 1777753) (lf 1335312) (lf 1876149)) (node (lf 11879702697) (lf 136905372803303) (lf 16644333688) (lf 11879702697)) (node (lf 68723570860077) (lf 14020102025498824900700) (lf 13825441870) (lf 68723570860077))) (node (node (lf 12013723795) (lf 13893189830) (lf 3408231) (lf 12013723795)) (node (lf 8486322021408760414342) (lf 120960373571738) (lf 11677319192) (lf 8486322021408760414342)) (node (lf 4094074931) (lf 62129722712141) (lf 11677958190) (lf 4094074931)) (node (lf 811075) (lf 3293443) (lf 1876092) (lf 811075))) (node (node (lf 963870385950048390) (lf 1728595) (lf 3506545) (lf 963870385950048390)) (node (lf 96218878664843) (lf 1585337443753328720) (lf 12214255644) (lf 96218878664843)) (node (lf 11437260579666835849238) (lf 132506990739632) (lf 13825065018) (lf 11437260579666835849238)) (node (lf 56630151028807) (lf 3162411) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 4765048839) (lf 14564335817) (lf 3522875) (lf 4765048839)) (node (lf 417827) (lf 12617996333166656897094) (lf 3441021) (lf 417827)) (node (lf 11812593834) (lf 127558852821158) (lf 13825761358) (lf 11812593834)) (node (lf 16711622839) (lf 2039929) (lf 1597554) (lf 16711622839))) (node (node (lf 3154255883) (lf 14027432139) (lf 3318163) (lf 3154255883)) (node (lf 56628003282983) (lf 5973385241) (lf 1597456) (lf 56628003282983)) (node (lf 16174686377) (lf 136904835915945) (lf 11677417518) (lf 16174686377)) (node (lf 12685050028) (lf 1056863) (lf 14362230870) (lf 12685050028))) (node (node (lf 29139004497941) (lf 5436465169) (lf 3539303) (lf 29139004497941)) (node (lf 7046897705) (lf 8389369933) (lf 13825064984) (lf 7046897705)) (node (lf 12685058227) (lf 59930564993069) (lf 113261912113206) (lf 12685058227)) (node (lf 1859779) (lf 3482023) (lf 136354877866086) (lf 1859779))) (node (node (lf 10330573028832560988168) (lf 12470386349580669698066) (lf 3506547) (lf 10330573028832560988168)) (node (lf 3288703019) (lf 1876069) (lf 13825064988) (lf 3288703019)) (node (lf 101167352135846) (lf 64329148424243) (lf 15435874362) (lf 101167352135846)) (node (lf 98530627489893313900199942) (lf 3522863) (lf 98530627489893313900199942) (lf 98530627489893313900199942)))) (node (node (node (lf 13745036271623) (lf 58829174317131) (lf 3178821) (lf 13745036271623)) (node (lf 1466531) (lf 119311441748167) (lf 3383707) (lf 1466531)) (node (lf 26941189365777) (lf 66528037642343) (lf 15436374118) (lf 26941189365777)) (node (lf 11584834534455804051498) (lf 13872528070709319761976) (lf 1597564) (lf 11584834534455804051498))) (node (node (lf 5301985291) (lf 14027432077) (lf 3473761) (lf 5301985291)) (node (lf 56628003266567) (lf 136903762043093) (lf 15435874320) (lf 56628003266567)) (node (lf 63225610018867) (lf 9150634525732254580904) (lf 117659421818926) (lf 63225610018867)) (node (lf 1432179320012849198) (lf 8658067577) (lf 868453) (lf 1432179320012849198))) (node (node (lf 47830433718291) (lf 62127843418129) (lf 3457387) (lf 47830433718291)) (node (lf 12416589993) (lf 778327) (lf 868376) (lf 12416589993)) (node (lf 16443220149) (lf 1974385) (lf 126456051843126) (lf 16443220149)) (node (lf 1745097) (lf 3490073) (lf 16643981418) (lf 1745097))) (node (node (lf 1269907) (lf 6241820755) (lf 3252619) (lf 1269907)) (node (lf 11879686315) (lf 958565) (lf 868380) (lf 11879686315)) (node (lf 1515577) (lf 1666395090623021106) (lf 16643981370) (lf 1515577)) (node (lf 127008023060679) (lf 3359031) (lf 127008023060679) (lf 127008023060679))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17be0e481cf0615 0x17c604980990619 0x92a2f9c21703d1 0x84412545f584a2) (w 0x127c22645f7849e 0x114424383f2889b 0x17e615e84dc87e7 0x17ee2f282bd09c1)) (q (w 0x12122fcc5f90bad 0x121c23445fd890e 0x121c21e45ff890a 0x180e1768601890a) (w 0xef2302c31f0731 0x10e2303c3db093a 0x127c24e4609893e 0x18361de84390c17))) (q (q (w 0x127c206460f85da 0x174c13284be881b 0x109421b83ea8c23 0x114a309c1d90146) (w 0x182c240461587ae 0x181430bc3bd0c17 0x186e152824e8c33 0x17ca30ec0dd0681)) (q (w 0x9322f9c24d046e 0x127c232461f846e 0x2f40874621893a 0x1896128824c8c47) (w 0x12a2253c4a70779 0x932313c3bd07b2 0x994176462983d6 0x17ce2f9824e8c57)))) (q (q (q (w 0xfea316c227049d 0x1b404843fb891a 0x82c13381e88c5f 0x125421d46318422) (w 0x146400946338926 0xf6c24845198b0a 0x18d6221844087b7 0x103a201c3d50805)) (q (w 0x167c009440f892a 0x144c009459f8a66 0x80412445138ada 0x128e25183bc8c6f) (w 0xfd2313c6270811 0xb7c29f43f587ae 0x147628e80128c73 0x18ee03f80810025))) (q (q (w 0x10ca1ffc49f07fd 0x127c2184433890e 0x155428780128863 0x18f623684a48a1f) (w 0x45a1fbc3d907ed 0x10c421c463f81de 0x190e24a84928c83 0x14cc2a7812b0161)) (q (w 0x4bc2a746458b9e 0x107c0ec46458c8a 0x173c29980b08c8f 0x28c1e983ec8a67) (w 0xfb616f857087a7 0x173e04d809f02f9 0x19260e881d50559 0xbba325c133038d))))) (q (q (q (q (w 0x31408c464d8c66 0x932328c1330c9f 0x4cc2f346538402 0xcbc2d846558a9e) (w 0x5fc1d446578b6a 0x8360e8820c8cb3 0x46a18cc0c50631 0x75c18d465b818a)) (q (w 0xc7c187465d83a2 0x142c29d80128cbf 0x19242e780128cc3 0x160c28b80128b9f) (w 0x33604d80cc8a2f 0xdc41b78219067d 0x19960ac814a8cc7 0x199e060812f0231))) (q (q (w 0x19a61818307074d 0x93c10b823704d9 0xf5c235466b849a 0x14fc158854c87af) (w 0x77c0f1826c88d7 0x19be1c1839c8cdb 0xe7a22dc49f08b5 0x3a40d145ff8bfe)) (q (w 0x2ac0ce41a38362 0x121c23a4671814a 0x127e24f847088eb 0xd72339c34b06dd) (w 0x38c1b9836f047a 0xf6423c46758152 0x19de24f846488f3 0x19e623984950801)))) (q (q (q (w 0xecc1edc3db08e1 0xedc0a181b106f6 0x19ee30082ee88e3 0x12141d983d5092d) (w 0x1216182835c87ab 0x124233ec6430905 0x12341e5467f87fe 0x28c00083e50d03)) (q (w 0x1a1615e839c8d07 0x1202343c49508e5 0x5aa344c37b093e 0x1a2e1dd837b0cf2) (w 0xeec1bd867902e1 0xf341e580008cf3 0xf36108820c8797 0x113a346c2bd05dd))) (q (q (w 0x190c233468f881e 0xdf2349c3b50d23 0xf34125437d8706 0x1a5611383cd849e) (w 0xfc207fc0ff01e5 0x6dc0e343f1892a 0x29c34cc1370d2f 0x3a42a6469b814a)) (q (w 0xb842d5469d8afe 0x1a8617085568d3f 0x16ba351c2e10b59 0x9a40f446a585c2) (w 0xeec0a181a48d4f 0xf661ec84168d53 0xeca20bc3830765 0xedc355c2db0362)))))) (q (q (q (q (q (w 0x1a160c486848d5b 0x24233dc2bd0cf6 0x2f418846af80b6 0x1ace16f85a08d63) (w 0x1ad6132812506d1 0x160a2ffc5ff06d1 0xb8435946b785c2 0xfc61f884728d67)) (q (w 0x45a22fc46d08bd 0x45a236c101020a 0x1a3c354447381b2 0xbc405e80e90622) (w 0x117624a845c8d53 0xb8428b46b98802 0x1af6145827c8d77 0x67a35fc195038d))) (q (q (w 0xb842b746c187b2 0x1b1605e81688d87 0x1692363c34b06d9 0xb8426b45a585c2) (w 0x1b2e35181890d93 0xc2a217c48d085d 0xc741cf46cd863a 0xed2368c3730d9f)) (q (w 0x6404846d3869a 0x1b5e02880908dab 0x114236cc34d06cd 0x8041274451890e) (w 0x6400e82ac890f 0x102423c837e8db7 0xaaa23cc17105e2 0x24236ec019003a)))) (q (q (q (w 0x38419f46df80fe 0xab2070c36d06e2 0x5741ca46e18406 0xb3a371c3a50756) (w 0xac125461b8c36 0xea4071833c8057 0x74412740e3874a 0x1b9e06d80cc8dcb)) (q (w 0x133626a84cd0025 0x107a26ac1d30dc9 0x107e0ec80010d02 0x16402a8023003e) (w 0x1b8a02cc07500ee 0x169a340c3a5060e 0xb8429e46e585c2 0x1bae10982088dd3))) (q (q (w 0x5e2376c44308dd 0x182c1ce46ef8292 0x1bc61c1860b877a 0x1da379c60d05d1) (w 0xd7237ac021031a 0xd341a1435d8482 0x1be619783728def 0x1bee14d864105d9)) (q (w 0xd7237ec31d06e5 0xd761b9836d020e 0xc7c15e8603073d 0x11ce239811a8c07) (w 0x110237fc21d0495 0x9841b146ed8dda 0x189c0b547018642 0x1c0e12a83628c4f))))) (q (q (q (q (w 0x332382c2bd05d1 0x12841de470781b2 0x1c2616d86f28943 0x1c2e24984950941) (w 0x109c0ec470d875e 0x125421d82e8884f 0x18f422944938926 0x152418f830b077a)) (q (w 0x125612882ea88a7 0xb9a31ec189073d 0x10d224ec49d0c12 0xf6425444358886) (w 0x18ea0d2c3bd034a 0x1022285c50b0a76 0x6c1544409883a 0x7c429e4609854e))) (q (q (w 0x1c3e13583728c77 0x110422184990769 0x182410582a68883 0x1c4612a82ea8c13) (w 0x5dc0bc80190199 0x188631083bc8e27 0xeaa38ac31f0615 0xcde19b831701b6)) (q (w 0xc5418b801d0411 0xc5430e831a8e2f 0x1c6619783a48c3b 0xeac38dc0dd0679) (w 0x109621281d88e3b 0xef238fc6010731 0x12741de44a5894a 0x186630c8548893b)))) (q (q (q (w 0x1512229c4530a89 0x189417346198c32 0x1c860dc85368c4b 0x71a306c60d05d5) (w 0x94424e4723834e 0x1c9610082a6893b 0xaaa393c0b30619 0x65c1d4472980d6)) (q (w 0x52e04f814a8e57 0xe52065c09b0195 0x28417a4395860e 0x8260e8820885eb) (w 0x3ca078c09d01e1 0x75413e40f3813a 0x33e04d80ce84fb 0x8a2105c1d10415))) (q (q (w 0xc0c19e422983a6 0xd061818340867b 0x199219fc303067d 0x75435e4665813e) (w 0x3fe04e80fe8d7b 0x1812375c1d10dd5 0xbec1964605878a 0x8860e58220865b)) (q (w 0x51a1c8c2ff0721 0x25c0a24147812e 0x7360e68276828b 0x7e2076c09501d9) (w 0x7240fb41f98392 0x7de04c82f28393 0x18aa13bc3c70d09 0x74431842f38792))))))) (q (q (q (q (q (q (w 0x18c61e3867a8c57 0x180a33dc2df0df5 0xf3c0004603878e 0x61e88000879f) (w 0x28a1e8c3e50145 0xfa405143e587ce 0x28e1f580a287cf 0x7620dfc419037d)) (q (w 0x108c0ec43e98842 0xef625483bc83b3 0xf721efc44307bd 0x10741f043dd883a) (w 0xf8e20e83e287c3 0xfba1f5c48d088d 0x12340df43ef891a 0xf9624783e4837f))) (q (q (w 0xf9a1f4c48f07d1 0x118c21543e788fe 0x76623181d88833 0x10921e7c437079d) (w 0x106c000441d886e 0x26e04d80128003 0x4a050c0a10025 0x27c009409d813a)) (q (w 0x106e28f8012813f 0x4a210c52b0025 0x13ac00944238a4e 0x10ae2978012884b) (w 0x4a21bc5230025 0x1c0584013895e 0x3600680b0800f 0x2c2008c0110161)))) (q (q (q (w 0x73c0fb40b18a2a 0x162428e41f785f2 0xbd618082f48887 0x2c2050c1d70141) (w 0x162c20d40b18b12 0x10862cb84208837 0x1092211c5930845 0x166c215442589ea)) (q (w 0x10de2c784368857 0x68a009c4b70025 0xd3434941a38376 0x6e40cb8534888f) (w 0x6e4036853488c7 0x34003809e88ff 0xc941938612891b 0x5dc0348706864f))) (q (q (w 0x18841b3448f82f2 0xdcc08384848953 0x18841b1410786da 0xd9c34883b0895f) (w 0x440038660896f 0x1b415544eb801a 0xd76197835c89eb 0x12a228ac34d0a91)) (q (w 0x190c22744a9869a 0x11fe23f85368a3b 0x1982231c4630a6d 0xa6228fc06900ca) (w 0xf541ce452380c6 0x149e1c0837887ab 0x184a27ac1eb09e9 0xd8a295c35b06b2))))) (q (q (q (q (w 0xe041d4452f869a 0xaa22c4c3b302fe 0x65c1d5458b82e6 0x166e0f582ac8b2f) (w 0x18860f5826f054d 0xcb2275c54309d5 0xd341d740d781ae 0x1a1615e84ce865b)) (q (w 0xe641d7831d0d8d 0x7fe0ff83148d23 0x1a4e1b8821906dd 0x153c363c2db09d9) (w 0xe6406b839c8df7 0xde402581cc81af 0x8b41a1404b86f6 0x124c1d9422d8466))) (q (q (w 0x124e12b84b08467 0xc5a196c3830659 0xaaa383c31b042a 0xcc4083472d840e) (w 0x17f4348433183ba 0xe041d346918c86 0x1cb6035872c8e5f 0xbaa398c197038d)) (q (w 0x1cce16d81b10882 0x18d424986c705d5 0x32a249c54f094e 0x1b1e18b8315003a) (w 0x5f40bd81550295 0x32603480c90e6b 0x1cde16082bf03d1 0x7fa39cc3350629)))) (q (q (q (w 0x84c38b41ff866a 0xa443714335862a 0x77c19c86e28e77 0x1b1c13c858a8e7b) (w 0x1b8c38b83ab062e 0x162e197873d066e 0x3b61e883ef01d9 0xfbe251847506f1)) (q (w 0xc3a39fc31d0629 0x29c1ca4741863a 0xabc3794743867a 0x1d1e12883708e8b) (w 0xcc219bc3370d8d 0x9542974217842e 0x14be10083148663 0x7ac2a282f10615))) (q (q (w 0xe4231bc2490c6e 0x1d261bc837f02a2 0x114411184950c6d 0x128c0f4831d0872) (w 0xbd40ff852f0c0e 0x14fc39282790a8e 0x14f42a585430a76 0xacc29141ff8926)) (q (w 0x1bcc15984ce8a47 0x14520ffc74503fe 0xe040f183af020e 0x151c2a183a50dc6) (w 0x18a418545158a9e 0x124c29e8515063a 0x1144303849105e2 0x14562a585470946)))))) (q (q (q (q (q (w 0x151231bc26505d5 0x181c21c84950a2a 0xd9a0ffc74503fe 0x1a4421e43678dda) (w 0x18cc1d944958876 0xe641c1854e8a2b 0x944173843d0bfa 0x14bc18e86850ca6)) (q (w 0xbd42a581ff0a9a 0x18ce249853d0a76 0x181c248832d0a9d 0xba2329c5470a92) (w 0x194c2a78383092a 0x18cc235849d0a96 0xba224ac1ff0a9a 0x10a40e4449d8c02))) (q (q (w 0xe1418683e9002e 0x186418f826104b6 0x14e42a0854908a6 0x128c22885450926) (w 0xd2c37f8342802f 0x150c12681fb01c2 0x124c29e82e7002e 0x1174303843905e2)) (q (w 0xa4c2a685450942 0x5e2a5854d0d0a 0x5c128868505cd 0x5e2a686070872) (w 0xd441b280f70689 0xc3420e80d30146 0x96c1c28387073e 0x152430c831f04c2)))) (q (q (q (w 0xbc428485390a82 0x1144303848108ca 0x1514250845d0946 0x8ac013841e81c3) (w 0xdb41a58343068a 0x9d400a831d064a 0xa5c14d830b04e2 0x38431281eb0622)) (q (w 0x14fc23582e704a2 0x142429c8541002e 0x10e417884930a7a 0x114425384350c0e) (w 0x1514250845d0946 0x12542a585470a9a 0x8e41b6401783fe 0x3de13386a681c3))) (q (q (w 0x41a070c0e1020d 0xbb20e4c24d042a 0x1bec00b41ff8562 0x816102824c802f) (w 0x8ae18a821b0c39 0xbb211cc4810731 0x7f439c425b8e3e 0xbcc376836883fb)) (q (w 0xe7a138c26504cf 0x4ec0bb42938c2e 0x5c1e1854e852f 0xc961978314802f) (w 0x1cca1a8c19b0755 0xd3425884ed04ca 0x5c1dc85470a6e 0x69c08e81c687d3))))) (q (q (q (q (w 0xfa61f485488853 0x110616d844105d1 0xe521f4c3e90a9d 0xbca229c3a7051e) (w 0xe9a1b3c26506ce 0x1940a5446b82be 0x8ca249c17702f6 0xee425b423385b6)) (q (w 0x9cc0b28144892b 0xfec0fb837906f6 0x14ac1e983d10896 0x5961c1854a828b) (w 0x9ce1c7838d0a55 0x6c419583290289 0xe6430281b50366 0xecc19683af073a))) (q (q (w 0x10e424f83b90706 0x10f42fe843b0c86 0xcb60c6839e828b 0xda21bcc3b90656) (w 0x9861dc82610652 0x45a1c6c1b10769 0xb24127438f81ca 0x112e370820307f7)) (q (w 0xca6194832b0a55 0x1574008800d0a1d 0x33c08d449f800e 0x3fc08d44b788e6) (w 0xe0c28a45438232 0x18062fe83988a2b 0xebc177834b0e8d 0x120c24586430c6a)))) (q (q (q (w 0x120e2ae849e875f 0x13ba24fc0dd019d 0x12ca30bc2eb05b6 0x964259461984ae) (w 0x1934369461d8ac6 0x1cec1d2462584ca 0x1b8c3a180e28c67 0xa7e14f85f28c9b)) (q (w 0x18960d882db0c49 0x1a2a329c103022d 0x1b32342c3830312 0xe0420283a50c2a) (w 0x1a2e1dd868b02d6 0x1b6a348c0670dbd 0x1ac04885430592 0x1acc34882250d76))) (q (q (w 0x1aec36d8542844b 0xb2c35986910102 0x27e027809e8593 0x1a9e00180190a85) (w 0x1b3606780a501e5 0x93a370c543096e 0x1bee2a1801d059a 0x1b8625b80290dc1)) (q (w 0xab415482130415 0x150c16586da8417 0x168403580910006 0x111a37fc2e105be) (w 0x111e0d886d905b6 0x12e42d482650d4a 0x474372813309ee 0x15bc17083b70232)))))))) (q (q (q (q (q (q (q (w 0x1fc35d471f85c2 0x189427b46bb8102 0x19ba312c2e1076e 0x19be1db86a30d96) (w 0x8ec1ae849f06d9 0x1cdc11282cf0482 0x5c41ff84810cde 0x168c1dd869f0286)) (q (w 0x1c7c05981630d6e 0x168415082af00b6 0x1aec04882df05c2 0xaf433742258dfe) (w 0xc4c30442418d46 0x9ac13c8107054e 0x127a083c6b703d2 0x41c0f186e3065e))) (q (q (w 0xffc24082410e7a 0x89434f814302e2 0x2cc0b185a30776 0x24426b805b0e3e) (w 0xb7c2d086ff0d76 0x1b4a083c2e10ade 0x50c0d881710cfe 0x1894171869f09ee)) (q (w 0xedc25c81070b52 0x16c38f80b30776 0x15bc37f86bb0122 0xb842d786e505c2) (w 0x896062817a820f 0x1a8403682c90121 0xb8416f85a1020e 0x9f411d82ce820f)))) (q (q (q (w 0xc5c1b5866d04da 0x834062811905ea 0x89c127824b0422 0x19403485850a32) (w 0x41c04882df00da 0x9e4037809084f3 0x4cc136427d8016 0x9f415282cf0476)) (q (w 0x92c10880910232 0x8460838227049e 0x44405380db0d2d 0x80425b80cf01de) (w 0x8440378227049e 0x9e408380910016 0x846099811680df 0x67c36980e50b6a))) (q (q (w 0x5c4200840f0c86 0x16cc0a181b10166 0x16ec16d83ed0a86 0xeec1db85b709f2) (w 0x1bc13c855900b6 0x46a13cc2df0122 0x1a4413ec09d0136 0x41c26a806f04f2)) (q (w 0x9f2037c0910d4e 0x20426a807f0df6 0x33a037c10700de 0x45c06d802d090e) (w 0x37406541078232 0xc6a065c3150636 0x6c42cf42798402 0xb2610080ca8543))))) (q (q (q (q (w 0x185418882f1086d 0xeec15081a10826 0xa8634783108343 0x68605e81430341) (w 0x106a171c3fb0559 0xb8c0f582010342 0x144c2e7850f0842 0x20403f850b084a)) (q (w 0x52c0bc41a180f2 0x1cd406680a701b6 0x23c03781a085c7 0x172a0d0c08f0896) (w 0x8ec136435d8cd2 0x186c127824b03f6 0x112e1fb810e87f7 0x16f225bc14302d1))) (q (q (w 0x142e18083030a5e 0x121c06582270141 0xa2414f44878402 0x73c17c86828513) (w 0xbe612882ee853f 0x67a1fdc1a107f5 0x6c417881430542 0x17b42ef85e90d3a)) (q (w 0x101c31a868c8543 0xeec1db818902de 0xa842eb452f85a2 0x3a40a1819e8543) (w 0x17642e885d50362 0x1854207830f0a8a 0xc740b784050802 0xa841d483a502fe)))) (q (q (q (w 0xea40bf868a8543 0x141417881430c4b 0xa8427e850309fe 0xa4403783bb0a5e) (w 0x5fc1d4857e8a5f 0x102431a816f0d1a 0xbc4188845708aa 0x14bc2bb857d0af2)) (q (w 0xeec1db862b0522 0x115612881eb05a2 0x11c216ec1e705b9 0x132c17882a10706) (w 0x134c27184e709be 0xeec1fd845509ba 0x19c035848700b6 0x7ac168806f0c5e))) (q (q (w 0x8ec0f482910546 0x93c0e881fb0496 0x1a0a150c1a10c36 0x48c01c80490282) (w 0x43c0d1819f023e 0xc4422b83f707b2 0x3a417881b10966 0x15442b2856909de)) (q (w 0x156c29a855f0ac2 0xeec150850d0aa6 0x18bc033806b090e 0x8ec16e802503d6) (w 0x68430d806f0496 0xd5434143fb849e 0x67c1a280490282 0x113c1ec845d0346)))))) (q (q (q (q (q (w 0x6c407483bb08ae 0x159c28a868c8093 0x124185831d0c66 0x2fc05b82f10362) (w 0x15442b2856909de 0x14d42af84d10ac2 0x1bc1db85530ab6 0x1532024c09305a2)) (q (w 0xbc40a186850c4a 0x133c2a3854b0a9e 0x19642eb4093817a 0x18d4201868d02d6) (w 0x6c40cf84150822 0x175427e80e90286 0x151426e85d90ba2 0x1bc1dd83b70126))) (q (q (w 0x14dc05e85768127 0xa441fd80490126 0x16c01282dd03d2 0x18bc033806b090e) (w 0x7440f582d100de 0x94412782a303f6 0x68430d824b0476 0x106c05e82a08093)) (q (w 0x124330850f0886 0x18bc033806b090e 0x5c2024c06f0342 0xbc40a183490d72) (w 0x144c21080e9017a 0x198428784370836 0x121c024821d044e 0xeec02d806700d6)))) (q (q (q (w 0x24403781a10c5e 0xb842d140498342 0x86c10a82aa8127 0xb2c36d8734816f) (w 0x12404886bb017f 0x81c35485a48343 0x1b9434f82ad03d6 0x1e403786e90596)) (q (w 0x15bc0d086a10d76 0x1a44024809105c2 0xeec05e84788343 0x6c417084f68347) (w 0x68c06585a483d3 0x1bc374826f054a 0xbd4372806b00b6 0x1a7c36181430d6e))) (q (q (w 0x1240d0806d0d42 0x12442c4816a8347 0x67c208840d0806 0xedc16782d103d2) (w 0xb842d441e98776 0xd940bf842883f7 0xf64232816b033e 0xd1c230845b0812)) (q (w 0x7a410e81fb069a 0xedc2c58337063a 0x3a404986b70776 0x50c352806f0dd2) (w 0x902049c6a10d3e 0x1b2c0b583ff0902 0x24a0f4c1430776 0x23c03580cb0546))))) (q (q (q (q (w 0x7a40d186b705ea 0x1a7c352806f0dca 0x1b435086c90d86 0x1ae02481a100b6) (w 0x103c1a283ad033d 0x19e4202840108be 0x169405e82f102e2 0x1a940a180e900d6)) (q (w 0x1a8436186e50d3e 0x1ba40d0805b00da 0x12603783bb0092 0x18e2035c2650bc5) (w 0x1462049c04900de 0x12ea065c06900ca 0x111c2dd41a1824a 0x12ec13281a38b66))) (q (q (w 0x6841f683b709f2 0x686024809305be 0xa5a0f4c0cb0121 0xf64087819f0166) (w 0x1a404f41fb87ee 0xec204fc17b02ee 0xb7c2da42078cfa 0x72211dc1a10092)) (q (w 0xcbc18b41c984d2 0xeac14782c28483 0x1acc19781fd074e 0x1a5a148c23b0092) (w 0x33405380a501b2 0xa860bc817700d2 0x92c12782690419 0xaf41d7839c84d3)))) (q (q (q (w 0x7140cb85b90706 0xaf41ea42dd82fe 0xbe412543378706 0x8741c083a9055e) (w 0x18d423a834906f6 0x104c20a841108be 0xa84178813b033e 0x1bc1dd82910b62)) (q (w 0x16cc074858505ea 0xb741f681b10126 0x16ec26c84f905b6 0x8ec35982df0b6e) (w 0x1bf2037c3b70092 0x1a341cc821d84a2 0x7ec31a85fd023a 0x105c24d8499092e))) (q (q (w 0x1bc2dc8383057a 0x8ec1dd83b705ba 0x24c2d980e90b6e 0xb6c1f681b109b2) (w 0x12416f85bb09f2 0x474311865680df 0x16c20fdc37106da 0xabc38c86590d8a)) (q (w 0xd2c0fd825105de 0x105c1da83810b72 0x18d420184910d5a 0x1054208840d07ea) (w 0x15640a1819f0826 0x13e40d882db00de 0x16cc2db85bb01d2 0x68411d83ed05be))))))) (q (q (q (q (q (q (w 0xedc1dd80490126 0x4f40d5819e8093 0x1b5c0bc406f8372 0x4f610a820c8127) (w 0x8320d0c34d0761 0xcc34141ab8426 0xbc41bd40318062 0x7ee16d82e88067)) (q (w 0xef211dc3c90e05 0x4ac00342918d82 0x4ac24642ef825e 0x1c28942f9825e) (w 0x1c821b6c575001a 0x26c08a43af837a 0x2c40068007013a 0xede31a8476822b))) (q (q (w 0x4521eac01106d9 0xfb623681158022 0xe6a1fdc6890735 0xd3418f83b9040e) (w 0xdcc11e8484840f 0x12741ce423d86de 0x8263838208873b 0xffe178844d0619)) (q (w 0x103612b82650b51 0x1046040807f0a25 0x173a20ac66d0495 0x132a210c06d00fe) (w 0x1082214c505057a 0x2dc19f44218102 0x8a611482ce816f 0x18ba221c2650c05)))) (q (q (q (w 0xf42b744218842 0x1b405f8090888f 0x46205fc421000a 0x6e42414421838a) (w 0x6e42ba436d86da 0x45a227c0110906 0x66c0dc84830256 0x24222ac0bf0332)) (q (w 0x27400c86db0596 0x115407786910597 0x66c0dc85550906 0x115621080bf0332) (w 0x1403384110121 0x45c07782ca8823 0x66c0cc841106da 0x2fc0e284210ada))) (q (q (w 0x6ec2a842cb88aa 0x2fc16583af08c6 0x6c416d83368597 0x6e41dc85690aca) (w 0x1344165856709de 0xcde0bf80bf0372 0x36c067800301e5 0x15441d786710232)) (q (w 0xd1c1ab829e8823 0x87c02a801f0692 0x16403a86f500ee 0x111421c83e108b6) (w 0x15bc02d825705da 0x9401481070122 0x534278857901e6 0x46406d80c7033a))))) (q (q (q (q (w 0xeec1dc80e50822 0x15cc2b5867102fe 0x2fc2a883af0a22 0x134c165857f057a) (w 0x15441d78117066e 0x160202cc337017e 0x98413b837904e6 0x10fc21e83d70bfa)) (q (w 0x4cc2bd82f306ce 0xeec1dc8059023a 0xebc28885730ad6 0x15fc15e80bf0aa2) (w 0x12d419b84d30596 0xb6c3184059866e 0x1b42e740bf84ae 0x13241c184c4818f))) (q (q (w 0xeec1dc839c81b7 0x67600c8118820f 0xe9c1d4821b0e35 0xa3c0ef871c843f) (w 0x9aa130c21f072a 0xc7c1b2427383c6 0xb2e197836e853f 0x12ba19bc101022d)) (q (w 0x184a1a3c3c1069a 0x17b2010c0230042 0x5da1abc3c3078e 0x18d430b4379832e) (w 0x9941b4856908de 0x12cc08e81330ac6 0xea40af81b6873b 0xcdc0dc855900b2)))) (q (q (q (w 0xeac18e839d038e 0xabc159855900b2 0x6ec29a83bb0772 0xaf42b3439d8372) (w 0xe760dc84d1073a 0x1392208c09b013d 0x1362210c2b10566 0x14c0a54455857a)) (q (w 0xdac08b445d82b2 0x26a10cc219067a 0x16e2238c07f0102 0x168222ac42108aa) (w 0x5da23bc4d70566 0x11740bc447982b2 0x173c28c44838552 0x1640cb85b8890f))) (q (q (w 0x20424380c302f6 0xacc243c08f00fe 0x108426c449b857a 0x30c0bd8059032e) (w 0x23c03f8081099a 0xec2210c39d0936 0x85430443db87b6 0x14741864215854e)) (q (w 0x6c417883b30937 0x16c42dd85b705b6 0x12761dc84f90b66 0x139a257c2b309bd) (w 0x133615984cb0d56 0x124226cc2b309c5 0xacc26684dd07fe 0x127425784d90772)))))) (q (q (q (q (q (w 0x165c18e872b0702 0x314157839d08aa 0xe74210862f0166 0x5dc032866487ff) (w 0x115439583ff02f6 0xabc1ce84210c5e 0xe743178455032e 0x1b424143ff8842)) (q (w 0x153429f84630e56 0xffc26782bd0566 0xe760dd82af073a 0x9321ffc0dd0231) (w 0x72209ec13d0432 0xcec11e41c983ba 0x118e0f8867a8843 0xbd2241c1e30585))) (q (q (w 0x1b406542f583ae 0x12761e086d88197 0x105a246c0110919 0xf043694417877e) (w 0xdb6227836c899b 0xfa2227c1e10e79 0x18bc0f443e98092 0x13661e4871083d3)) (q (w 0xcc2064c0050191 0x75414443318792 0x87e334821e8513 0x1bc2210c0a50841) (w 0xbf429544dd877e 0xd9e1e4836689cb 0x8ca194c2fb0651 0xbec193450d8786)))) (q (q (q (w 0x96e1e3825a864f 0x123216ec3c305b9 0xf24380448d8162 0x147616f85228a2b) (w 0x1cca170c2e109b1 0xf240d144d98786 0x4f6239813c8347 0xbb21eac57507a9)) (q (w 0x11ce1ce83bb0772 0x11ca1d1c3a306dd 0x1abc33d45238872 0x57c08a452b8772) (w 0xb6407e86128a5f 0x154044808705aa 0xbc4186408780f6 0xcbc059855f0113))) (q (q (w 0x4cc1b78119063a 0x159c2b0834d0ac6 0x190c291844d082e 0x6ec29a84730876) (w 0x13641a581b105b6 0x6e427783bb0ad2 0x71a07ec1b90aca 0xb407f42d58ce2)) (q (w 0x92c08c80ff8236 0x4cc30e447384a2 0x14d423985570232 0x11ce07e81b90376) (w 0x148e07e81b90c31 0x154e00e8313093d 0x15562b182650965 0x944126855306e6))))) (q (q (q (q (w 0x6e4291855701fa 0x4cc2aa447388e6 0x6e40dd853508e6 0x18d417440fd81fa) (w 0xe7c2a7848b05b6 0xee40bf81970a9a 0x3f41ce81bb0776 0xeec1dc844088e7)) (q (w 0x71c0d3854f0883 0xc741ce84ed08e6 0x6ec1b8834b06e6 0x95c264447384a2) (w 0x95c27b448b8b5e 0x6c42204523895a 0xe7424585230a6b 0xb408180f28aab))) (q (q (w 0x157e12581170ab7 0xcfc31782c30e55 0x3cc0ee81e30052 0xc3a2b3c103090a) (w 0x157c2aa4585889a 0x9441b8834b08e6 0x14d61ce853488e7 0x15560ca81910229)) (q (w 0x1bba0eec1dd0909 0x2cc08c458980ca 0x169623880908b17 0x8f421c831d0b09) (w 0x2cc1dd83b905da 0x161608b80ef0232 0x113418682f10b6d 0xbb411e8439063a)))) (q (q (q (w 0xee42c281f10b66 0x2cc239839d0776 0x161608b80ef0232 0x1a4c1d4848304d5) (w 0x159c241c66306e2 0x16f408a815f047a 0x199c0b981c70b0a 0x3bc07e8119018a)) (q (w 0x55c0bc4173822e 0x155408a8567838e 0x794181870e8b0b 0x3bc0b9858503c2) (w 0x3f433381170c5e 0x11b4398866281df 0x199c08b80ad0206 0x106a0b9c119018a))) (q (q (w 0x7a402d806508c6 0x31406180ef0122 0x3f41ce83b90232 0x9d420f40ef88e6) (w 0x6c428683530712 0x153c2a3854b0a6a 0x7cc21c84310532 0x13b429582ed03da)) (q (w 0x24402d851f004a 0x14242a085390a7e 0x6ec1dd83b901de 0x3f43178473073a) (w 0x14d41a5848281df 0x71c0af85af09ee 0x5cc0628555022a 0x14f42d181190cce))))))))) (q (q (q (q (q (q (q (q (w 0x3f40dd862f01de 0x5cc01480f281df 0x78607780fd022e 0x5fc0cb839f0a99) (w 0x4041b781c7063a 0x6ec1dc80f10206 0x153a078c0fd073a 0x15320f2c34b09b2)) (q (w 0x15c018872b065a 0x22c046838100aa 0x69c2a782db0a1a 0x78c11f82c30216) (w 0xdc4349831d04d6 0x142407e81e506de 0xf8c26785390a82 0xec21e85fd088a))) (q (q (w 0xeec1dc839d05da 0x11cc0dd84b10a7a 0x13ac0c885668063 0xc40f2836f01ba) (w 0x1e423980fd0776 0x15604781bb09da 0x13aa045c02901e1 0x5ec046c1950322)) (q (w 0x1e407e80550062 0x17f4045808f09da 0xee41ce82ed087a 0xc60dd83bb08e6) (w 0x71c02881570295 0x23c018805902f2 0xc607781e101fa 0x10f41b785fd0d9d)))) (q (q (q (w 0x65c2a682ed03ca 0xe741dd83b902fe 0x6ec276847301fa 0x15340b2854e80ab) (w 0x10f42fe83990376 0x11cc1dc839d05da 0x1e60dd854d0776 0x22e1dd81bb03c9)) (q (w 0x124c0a580050199 0x3761508157019b 0xc7403c832f0676 0x1540e3808b06de) (w 0x6ec07e847309da 0x9f4016826880ab 0x45c2c2858900da 0x31426a81730cce))) (q (q (w 0x6dc05781190186 0xdba03cc1c102e6 0x71a045c303060a 0x5cc045855500f2) (w 0xc607e803100aa 0x8ca02ac1dd067d 0x87a03cc3bb0772 0x7c429540ef818a)) (q (w 0x42e01683cc81e3 0x3bc333846d0a5d 0xe5c1ae87310232 0xc40dd83e9032e) (w 0x3bc0bd416581fa 0x45c01485ce82e7 0x5e40bd80510186 0x1c1c1a041b780b2))))) (q (q (q (q (w 0x3c42da41dd862e 0x3f41ce808f00da 0xee423140f184ae 0x420f2c25503c3) (w 0xc7c2f641e98b12 0x19436f41ed8bb2 0xb4119c09b03e7 0x12e426a824b022e)) (q (w 0x464061825504ca 0x108a11fc25101fa 0x92c08b802d03e6 0x94411f84c3081a) (w 0x3f408c80c30062 0x9a60f980fc847f 0x11c4078c0f10121 0x3142e980c30b52))) (q (q (w 0x832135c4c301fa 0xa412785f70c5e 0x9ac08b8275805a 0xc41348423001e) (w 0x3f408c80c50186 0x45c13a8232865b 0x46406280c309aa 0xe0c286423381fa)) (q (w 0x9d61ce83bb0362 0xf3c2138235010d 0x14642db8025070a 0x11c4317408785fe) (w 0x8d6061806d0c92 0x16840f7803b010d 0x102c094818f046a 0x28c1e983e507f2)))) (q (q (q (w 0xe7c07d80d502a6 0x17bc2f8836906c6 0x11341eb85fd0cbe 0x10fc21e82ff07c6) (w 0xbb412d84450872 0xe740dd83bb0772 0x3f406180b30372 0x6dc317403b863e)) (q (w 0x46406285b100da 0x121c317408781fa 0x594043803b0b72 0xcb411f80fd0232) (w 0x169201dc2690466 0x16b400781e100b6 0x30c1ce85d70856 0xa62043c0fd018a))) (q (q (w 0xdd401283cf00be 0x135c2d585170146 0xbfc07d80d502a6 0x17bc2f881f103ea) (w 0xc341b48363073e 0xee418f865f0c0a 0x10e422684310776 0x10f42fe843f07ae)) (q (w 0x175413a85d8804b 0xeec1dc82ed004a 0x31406180b3073a 0xec043802581fa) (w 0xcb411f811902ca 0x13e201dc2690466 0x113432f81f1046a 0x13f427b82ed0872)))))) (q (q (q (q (q (w 0xcb4119803b0a0a 0xe741dd83b9047e 0x46406280b302ca 0x6ec01883e901fa) (w 0xee0dd83e88063 0x153402fc32f074d 0x14341c0854b04ea 0xec1ce83bb0362)) (q (w 0xd7c32a81bb09da 0x7140dd80310076 0x18ec29f403b8062 0x5ec04f847f0c5a) (w 0xc3418580b303d6 0xe9c18e854705e2 0x11342a582750a9a 0x1e417483810872))) (q (q (w 0xee42a781b105b6 0xec2a2839d0776 0x4d404684ed0a76 0xee0dd803101fa) (w 0x21e05380ab0271 0xee0dd803b07d1 0x23604f80c30135 0x196032806904f9)) (q (w 0x3f40f482270119 0x135425e812f0256 0x71401d80310972 0x99412a84b90496) (w 0x5e206ac2510062 0x11a207dc3a702b2 0x4413e41298c02 0x4bc05882ef001a)))) (q (q (q (w 0x4a41b441398256 0xc408e839d0772 0x4420d412981aa 0x4bc09582ef001a) (w 0xe741dc85fe82a7 0x59606a8031023a 0x63e2de819102a5 0x10aa0dbc1910021)) (q (w 0x172c003800d0022 0x4ac0c881970373 0x82418d40df81be 0xc406f80fc8377) (w 0x19404940df8076 0xd20f7c4d5011a 0xbe01782cf0486 0x16c06a839d03c1))) (q (q (w 0xd9a01ac0810122 0x17642e881f5869a 0x4741ce83bb097e 0x7d425c42098062) (w 0xe741dd85af0b4e 0x13e20fac031023a 0x89c01741a38346 0x3bc01a86bd03ea)) (q (w 0x2c32d811b0412 0x68c1af80df0256 0xec07e80810c5e 0xbe018811d01aa) (w 0xcf416184150375 0x199439583a70436 0xbc088802d02ee 0x18bc005800305ea))))) (q (q (q (q (w 0xc404080df025e 0xbe07e803b06be 0x175c0f086950b59 0xf5c1b4831d0632) (w 0x19ec17681eb087e 0x24402d802f0b72 0xee400180810c5e 0x47407e839d0776)) (q (w 0xbe06a803b0062 0x7a404680090855 0x23c0b940358b96 0x12541688381059e) (w 0x119c32181b1099a 0x167c21b834d093a 0x75406a835f023a 0x234004842503a6))) (q (q (w 0xbc01a866903d2 0xec095812f01be 0x1922017c0fd0062 0xd600485190196) (w 0x1232047c0810121 0x3140be83170602 0x59418e831f031e 0x4ac01780fd02fe)) (q (w 0x32e018803b025e 0x2c406580930119 0xec097812b01fa 0x9421240938062) (w 0x23406184d5006a 0x24c0c8858902f6 0xbc06a80fd011e 0xbcc26240258076)))) (q (q (q (w 0x1134059830d06ea 0x10c414c846f0c6a 0xeec012805b08ca 0xd60178129073a) (w 0xd4049c2f3097d 0x18d407e803b018a 0xd61ce83bb08de 0x18d401a831f0125)) (q (w 0xbc1ce83bb08de 0xd607e803b018a 0x7b418f849d0ba1 0xee401a8369072e) (w 0x31401780d5023a 0xd607e803b0062 0x12ec2d8831f04cd 0xeec1dc80c5006a))) (q (q (w 0xbc06a811d073a 0xec07e802500da 0xeec17640258062 0xda42378635073a) (w 0xee406a8031023a 0xd418f8208806b 0xbd40ee4035805e 0xe5c0978025006a)) (q (w 0xec018835f005e 0xbe33682c2804b 0x7740dd872b0496 0x18bc0ac82f50e0e) (w 0x644016802902ee 0x314001800d0236 0x2340c882ee806b 0x23609985c50846))))))) (q (q (q (q (q (q (w 0xd404681b7013d 0x4cc095812f0b8a 0xc407e80c50cba 0x7ba01ac0250076) (w 0x171409c81910102 0xc401d80250266 0x1a54032409381fa 0x24c317809100d2)) (q (w 0xec01a80fd09aa 0x174c07884c280cb 0x4cc03285a9006a 0xd601280310076) (w 0x162404680090845 0x171407e81390322 0x94018803b0266 0x3c032826a8013))) (q (q (w 0xd400480290236 0x94018803b0266 0x9609b86be8013 0xc615e82db020d) (w 0xd34178849b0761 0x4405040358772 0xee1808007001a 0x34032c0110135)) (q (w 0xe0c2f1408d8162 0x19dc1b240938bce 0xee4178831f06f6 0x66c09781c6813f) (w 0x32e18f839a8143 0x18da06ac01d0499 0x127206fc3bb0772 0x1bb424e40ef87ae)))) (q (q (q (w 0x3f61dc83fa81e3 0x41e1dd83b90e09 0xd61c1831f0069 0x8f2060c0c10231) (w 0x1c2c20b405580aa 0x114c2cb4129877e 0x5ce0a1816a82cb 0x10da0c7c3db06f5)) (q (w 0x1704008800d000e 0x44003809c8347 0x6ee0048536836f 0xcbc36341e1802e) (w 0xdec1f8810e83d3 0x7d622384b4821f 0x82600481bd0aa1 0x8ce262803d0b55))) (q (q (w 0x12da11ac3c70c1d 0x1c20d423f8012 0x90e2de800d0022 0x129212dc44b0779) (w 0x28a133c0090782 0xc0c1d242698716 0x964254426b860e 0xb4c20e42598782)) (q (w 0xb5c169842684eb 0x9d616b827484fb 0x60e0c3818307a5 0xdea0c3c45f0689) (w 0x2430342ef876e 0xb2c081823c85ff 0xd340c38266860f 0xc9e193830c8633))))) (q (q (q (q (w 0x1832196c31d0ce5 0xd0627c82db04ae 0x1832089c0b30225 0xdd6024826505b6) (w 0xdd21c2c3d704cd 0x2427c83758782 0x15c409985b50976 0x16842af8370873b)) (q (w 0xdd412882570b6a 0x13e41e182db0c1a 0x15c400480490976 0x554325439d873a) (w 0xa041c8415582ae 0x6b60d683d08503 0x18321c8c04906cd 0xe742dd439f84ca))) (q (q (w 0xede0d884f8873b 0xa4600480e90521 0x50c02483c30b66 0x15642b883b70b6e) (w 0xe762dd839d0a7e 0x7dc1bd828106fd 0xf441e983eb08fa 0x7dc1c3837a8503)) (q (w 0xc621c3c4490146 0x56413043b785e2 0x56c0bb43bb843e 0x4cc38943c782ae) (w 0x16b21e6c197065e 0xba417582b104ae 0x42408282ca87b7 0xba415884c6820b)))) (q (q (q (w 0x148c0ff43db87b6 0x122c0ff43e38a0a 0xf6c1f182db0bda 0x12e412a84c283ff) (w 0xac42f243db881a 0xf8e17582e904ca 0x51616d814501bd 0x6de058800d036d)) (q (w 0xc521f2c32f0755 0x177a0ebc1d703a2 0xf426443eb8d3a 0x1c0088422807b) (w 0x9443684011801a 0xdbc084823c87e3 0xfee05e808887f3 0xd0625d83410b75))) (q (q (w 0x15dc2bd80cb0afd 0xf241e185e68817 0xd061a085a0881b 0x4220ac2650c1d) (w 0xaf42d640118b8a 0xaf42bf441789ae 0x131c15e84aa8837 0xba4175841704ae)) (q (w 0x7d600481f4882f 0x107e27382bd0bd9 0x141220dc41b09a5 0xb6c2d7442b85b6) (w 0xb6c280444789ee 0xacc2dd444b8bce 0x10ac2f6446389ce 0x119e1e384928857)))))) (q (q (q (q (q (w 0xc52234c35d0919 0xaaa18ac2a70742 0x3ec0b2422b8456 0x95c26243a1832e) (w 0x9e4114446f8b56 0x91c167422985ea 0x8a410580b706e6 0x79c0f1848d026a)) (q (w 0xaa410982c5051a 0x2c0288053055a 0x14639a817d000a 0x2de2f384dd0bc5) (w 0x5f6100850b0455 0x79e2c080e90bc1 0x177c1f583b70bc9 0x15fc2f685e90bae))) (q (q (w 0x5f6184817c8427 0x35639a80d505c5 0x184426180db0c09 0x80415540db898e) (w 0x2c400380648453 0x110c25a4007801a 0x1962bf85770af6 0x29409b83330479)) (q (w 0x6c15186ea8163 0x8ae1978596826f 0x91e043815f0e61 0x1794215839f098d) (w 0x19a41308492851b 0xb1618f86b4855b 0xca066c0cd0e25 0xce2f185db0126)))) (q (q (q (w 0x17542e883830341 0x9c20d0c5d30bb2 0xd3438642e3824a 0x10e40ff83408667) (w 0x99422541ff8c0e 0x1204379860f01b6 0xdd42dd43418c0e 0xac425d85b509f2)) (q (w 0x1a621bac3970682 0xa8c161439f814a 0xc9410b83a1051e 0xbd4115832f00be) (w 0x74c1138410842f 0x9440f981d38496 0x32422a81ff0c1e 0x19242d241ff842e))) (q (q (w 0x7fc115c06d02f6 0x16c03941ff8192 0x11c402180850122 0x35c18b802304c6) (w 0xe6422c811d063a 0xf842fe83d3038e 0x62c0d381b507ba 0x1e4222843d031a)) (q (w 0xb6c1c181070062 0x13c42be857f0836 0x15cc2b68581096a 0x7fc00484d30a22) (w 0xc2406482f5042e 0xb6c291402386be 0x1a40e940438916 0x10c307407381aa))))) (q (q (q (q (w 0x1cc0fa80798de6 0x1cac1d382af06d6 0x55c0e381590b12 0x434150869b019a) (w 0x107c16d8428810b 0x10e403c841701af 0x35c30740798c0e 0x1e403982510c1a)) (q (w 0xe0c177810680e7 0x15f42bf82f105b6 0x16042bc857709e2 0x214039800909a6) (w 0x1a6c09d80cd0b12 0x8e011810d0542 0x1ce27082b30b69 0x21625682650a01))) (q (q (w 0x15c2066c4af0b65 0x212083c4d30566 0x179a0c5c60f0e12 0x74e0c584c9082a) (w 0x7d626582b309f1 0x71a0ffc45503a5 0xab4150808702ae 0xaf416284aa810f)) (q (w 0x85e2fc85fb07ae 0xe9a131c4a5051a 0x5120b2c165048e 0x15cc288857f0836) (w 0xc740b280090ad6 0x37c21f83d706d2 0x15ec16d8265024a 0x160425a84f10afa)))) (q (q (q (w 0x140206fc10d0012 0x179a092c4ad05c6 0x49438484c905c6 0x12ac15984ba824b) (w 0x126431a82eb04ca 0x7d416d81b10766 0xc54083846300e6 0x124c1ca83130516)) (q (w 0xabc1d48381048e 0x4340b2831d024a 0x49601180df05ea 0x17b42f382650469) (w 0x11520b2c18b0992 0x32409281650456 0x1292092c02301be 0x21c1a08213042e))) (q (q (w 0x43401180df024a 0x19603284d28047 0x183c24083f10855 0xc2043c6070de6) (w 0x15f42bf84f10706 0x37e00484d30b02 0x37c0e28455010d 0x21e011817f032e)) (q (w 0x192406485a500a1 0x65c0c8808700da 0x1e2064c023032a 0x7fc03682f502fa) (w 0x65c0bf80df0192 0xa2436e40c98046 0x14403c86e70db6 0x1b40ca8191021a)))))))) (q (q (q (q (q (q (q (w 0x37c06480870116 0x8c0e2819702fe 0x14413181d280a3 0x65c0bf80df0192) (w 0x240cf40238046 0x1e600481be80a3 0x3ea043c5bd02a5 0xcec1e640c98326)) (q (w 0x4961e2829e81f7 0x3b20a9c08b0cc5 0x240d240ed812a 0x5f61e4827082cb) (w 0x9820c5c2df07c5 0x19a41dd419f8cd2 0x5ce0048172834b 0x9ca0dfc3c10951))) (q (q (w 0xcc2e941d383be 0x99406d40338bca 0x9941a684c081b7 0x6da0ffc36906ca) (w 0xd9c25a42178206 0xd34092422b8af6 0x91e09783e8846b 0xbc40598297031d)) (q (w 0xd601a8383069a 0x15342a3854f0a8a 0x63e2a58549002e 0xfa2123c023048d) (w 0x30612380230182 0x131c0c5826501e1 0x16e42f685e50bbe 0x16041a6857a81e3)))) (q (q (q (w 0xdd4004822b0af2 0x62e0e38455023a 0x4740c5842b01e1 0x2403240f1838e) (w 0x2dc24080da80cb 0x19405bc6070c1e 0x1bca032c45502fe 0x1942bf80090856)) (q (w 0x772032c0f108aa 0xbd403280db818a 0x19601183e90182 0x144425a814509e1) (w 0x15f42bd85730ad6 0x11541ba80090b02 0xd041a684408183 0x17b42f285df0a0a))) (q (q (w 0x3060d384550182 0x304078c0c508cd 0x1940e0802307d2 0xf440c6803080cb) (w 0x152c2a085090706 0x452018c1b3036a 0x6440a9808b0ca6 0x96012864b0266)) (q (w 0x143400b80790061 0x153c26784ed0706 0x15340b180250a96 0x8c0328455004a) (w 0x9432881e0804b 0x54a012c0650046 0x54c084805580aa 0x940e0869b0386))))) (q (q (q (q (w 0x8c0f080f100ca 0x183a012c0250382 0xffc02a40658c22 0x1c9c0bb4055847a) (w 0x119409d844d0183 0xd341b2809f01e3 0x151c18f838305e2 0x15342a785450a96)) (q (w 0x7140118549002e 0x1c8c0c74109823a 0x8c00b8059028b 0x420c5c0250212) (w 0x47404381a3046a 0x512043c12b025e 0x21a084c1090046 0xf543228011070a))) (q (q (w 0x46095812f021a 0xd3404f80f10249 0x15dc1c182f1063e 0x16042be857b0af2) (w 0x17e403240878012 0x19418f81fe80cb 0x222032c60708ca 0x17ac2f085d903da)) (q (w 0x1b439a80b300ca 0x9409d81490066 0x12843438011023a 0x5e2008c4a308a2) (w 0x424008806580da 0x46012811d010e 0xc8c1f3842d0441 0xd0c12f80e701d6)))) (q (q (q (w 0xc64232845f06ca 0xd340df8259029a 0xbc417f800904ce 0x15fc2ef81b9098e) (w 0x17242f685e50bae 0x4ac00885e90a5a 0x46084811d025e 0x15ec2bc80350aed)) (q (w 0xc3a01ac0090afa 0x2cc0ba80530b36 0x14e0ab84930296 0x128c228831f00ca) (w 0xc9a032c1a7006a 0xfbc0bb827f0166 0xd54178813b0282 0x15ec09483b106a6))) (q (q (w 0x164404985db0066 0x68403285e30a4a 0x128c248868708a2 0x69c01a86070942) (w 0x114402980c08067 0x160417880090946 0x179c2f085d903da 0xc8430940358bd6)) (q (w 0x119c059830d0646 0xe2c1c4822d01ce 0x117c1d883b5068a 0xd3417884910c2a) (w 0x15fc2ef82ff04ce 0x16642e485e50bae 0xd401985e90a5a 0x4401281c7034e)))))) (q (q (q (q (q (w 0x3b2019c1c50023 0xd1409280d1004e 0x116c1eb830d0686 0x1204244814f089a) (w 0x81c07a840b01fa 0xe0c18f834d05e2 0x15cc2bc857707aa 0x242c0857d0af6)) (q (w 0xe0c15e84e2804f 0x181c240839b016e 0xbc427a8714806b 0xc7c01a85eb0bc2) (w 0xabc2518451004a 0x62c0868027016e 0x440bf8191032a 0x9c05b85f90bf6))) (q (q (w 0x6440bf818b021a 0x184a012c011032a 0xec411682870716 0xc8428281b1071a) (w 0x17242cc852d0646 0x124407a82f1069a 0x9e133845f05fe 0x39401381130619)) (q (w 0xbc430a845f068a 0x84c0dc8267069a 0x17942eb857f0bbe 0xcc01285e90bda) (w 0x460088191032a 0x36a012c02307d1 0x4bc327402785ea 0x8c2a64027804e)))) (q (q (q (w 0x4401380248067 0xaf4018850c8023 0x152c26780790706 0x58c011801709da) (w 0x94011854e804b 0x6541cf40258066 0x194c02a4027814e 0x94099802702a6)) (q (w 0x94099864f0022 0xb412540118022 0x4e431f800c804b 0x7540e882a6801b) (w 0xc36e85428063 0x1dc02b80208067 0x80c394402180ea 0x14e1978334806b))) (q (q (w 0xcbc18b80d90841 0x4fc341405583d2 0x196024860680af 0xbfa03cc26b01c5) (w 0x12430640878092 0x27e02486f28127 0x16ba05bc04905d1 0x12425140c18786)) (q (w 0x36602482ec81a3 0xbaa06dc04905e5 0x12417340e38092 0x3c6024829a81db) (w 0xa6207ec0490539 0x12426e41098092 0x49602486268227 0xef2095c0490c15))))) (q (q (q (q (w 0x124250412f8092 0x4fe02484a68277 0x5920a0c0490949 0x12400b41458092) (w 0x52e024860e802f 0x110a0a6c049068d 0x12438641538092 0x5de02481e082cb)) (q (w 0x5f2094c0490251 0x12418c417d8092 0x63602482908317 0x96a0c7c049037d) (w 0x12420b41918092 0x8e0248022832b 0x7ea0d0c0490665 0x12414941a38092))) (q (q (w 0x6d602487088367 0x17aa008c0490021 0xcec1a840498786 0xcec0cd84530373) (w 0x74402941bf814e 0x6c42bb4053864a 0x66408a41c189fa 0xaec21341158336)) (q (w 0x11e41d441d1856e 0x11e402f41d58326 0x165c00841dd8326 0x7a6032849083c3) (w 0x3c20f6c0e90289 0xee415981a30c82 0x3cc001810a8347 0x2f40a1810e8217)))) (q (q (q (w 0xcbc0eb410f8772 0xcbc0eb871683f7 0x14034873483af 0xda4032846480d3) (w 0x3f621a80fc83ff 0x11aa0f4c1e90761 0x117c0a0415b82b6 0xd341e081e8840f)) (q (w 0x84e12a80d883d3 0x24a095c1890255 0x592110c3c305b6 0x81c1a441658706) (w 0x5160a18144840f 0x8ae2558189098d 0xa601580290431 0xa4317810b0279))) (q (q (w 0x29c0c981ef0006 0x154c12640298156 0x2ae10d833c8057 0x29e15683a7014e) (w 0x15f42ee80e90321 0x4f615981b48217 0x22a0c8c2a30419 0x7942b841938266)) (q (w 0x52c004857b0ade 0x7ee0fd8592841b 0x37a0d1c0630345 0xa8c0b3831d0756) (w 0xbc404883110616 0x80c22685770dc2 0xe7421c80590402 0x134c16d81a301c6))))))) (q (q (q (q (q (q (w 0x93c0f581630772 0x16042bc824b04a2 0x37e004857d09e2 0x3c6159806301e1) (w 0x59e28982cd0da9 0x3fe07f8009044e 0x17f413b83ab0afd 0x7ac21e831d0cd6)) (q (w 0xe0433d80d902fa 0x1340b0839d020e 0x24402d804f00ce 0x7140e184d300fe) (w 0x58c1dc80ff04ca 0x15ec2ba8139023a 0x13600484b50266 0xb408c800902cd))) (q (q (w 0xdca07fc04d022e 0x994126857b0aa6 0x18f42bf413984a2 0xdbc18e849f065e) (w 0x5860b183b90012 0x7c1fe841903f1 0x1dc1bb8151028e 0x62413b816d02a6)) (q (w 0xbd40fe401f8012 0x15fc01681630d9a 0x15ec136820f003e 0x8dc28e855b02c2) (w 0xf8420484310bfa 0x111421c843d049a 0x41c33d80d903d6 0x24402d8067073a)))) (q (q (q (w 0x12d4269813900fe 0x2cc07f8005008a 0x37c0268119022e 0x15bc0b183b90012) (w 0x8a002c3af0012 0x240dd85510772 0x242a8401f800a 0xa3c2f94005800a)) (q (w 0xa2022c3a70356 0x782026c0c9044a 0x19a426a8029008a 0x440cb81ef0006) (w 0x7742fb802e808b 0x314016802503aa 0x13403680450cb6 0x65c33481ef001a))) (q (q (w 0x141dc86670022 0x16004856f003e 0x5ec0bc82250349 0x13da006c011032e) (w 0x1b42d084d7027a 0x7e00680050b5e 0x112016c2f50635 0x65c06282ad00da)) (q (w 0xbc01240458022 0x19ac00d8201013a 0x29c10d865d0236 0x13c0ea8159074e) (w 0x65c02283790926 0x36006801f0022 0x5a00dc61f049d 0x1034002800d0046))))) (q (q (q (q (w 0x1a40c8824c801b 0x17c1e3873106d6 0x19941d383390e56 0x65c1bc817b009e) (w 0xd5c0cb8493001a 0xdac06a401f8046 0x5240ac80c900be 0x92a012c19702ea)) (q (w 0x17c1c980f701c2 0x9424780fb03f6 0x960cb866906be 0x55c0af805f0e25) (w 0x960cb80250e62 0x1c4c00c81050119 0x41406e401982f2 0xe5c398801908d2))) (q (q (w 0x1a00cc1970cd2 0x65c3348019026a 0xd5c0084019804a 0x5c00f80190023) (w 0x34013800d000a 0x6406080228033 0x11da00cc005002e 0x140da84710c5e)) (q (w 0x13dc06185af0b06 0x30400c81330232 0x65c008401f801a 0x192c014815a804b) (w 0x4409980250c9e 0x94325808b07da 0x6400f86670266 0xc1410b400d801a)))) (q (q (q (w 0x7e0de86228033 0x1822012c3c90425 0xc410a40278062 0xbe0f280048053) (w 0x6d2018c3c10341 0x9ac32640458786 0x13e16e839c809b 0x8f2034c3bf02c9)) (q (w 0x3bc2bc4077865e 0x27601183e8811b 0x3142a140a7881a 0x75405583a68183) (w 0x65c156866702b2 0x441bc80a70182 0xe44157804c8157 0x10dc00981db069a))) (q (q (w 0x162404d859f0846 0x57c1c981c7023a 0x3040cb821f033e 0x29c05580c30022) (w 0x82c22e821e8027 0x914036817902f6 0xc0088197001a 0x41c106404d8026)) (q (w 0x8840fa409b8aee 0x24055c14b08c6 0xf6c048805b0136 0x2040068245081a) (w 0xb2026c04d0026 0x193c17c81d5026e 0x9141bc817b014e 0x65c1cb835d001a)))))) (w 0x4c005800f0022 0xf809a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(2,639039),(3,1026919682631073959),(4,516155),(6,1499214),(7,16107626662),(8,2031799),(11,11677450286),(12,130304208887976),(13,13893214406),(15,11142297321521979711530),(16,25577393810344079191474197003519500690074068238353),(17,12281970735),(18,193521630511183),(19,8486475169637500305608),(20,8597218685024632193230),(21,1049453076279640231),(23,4169428079804328435734),(24,4612208498113751253054),(25,118761685639303),(26,118761685901447),(29,124806650757288),(30,8322146351),(33,13825187921),(34,68725382823965),(36,1056882),(37,111838108835827811588161620),(38,16108011703),(39,596751783292760995616273383449),(40,1414163272303001642),(41,75264524642109967430238414),(42,9187564043226314096814),(43,156546505472354227302322950545310788698118),(44,14429921343),(47,1121530463808970936),(50,27717009470),(52,4612231017211466842174),(53,131949046407185),(55,11585118260682304167978),(57,131955757547609),(59,1121528813869990060),(60,9187577558973267247304),(66,16106790940),(67,27717009467),(68,13208386729564038815782),(69,16175112368),(70,15680295474734316339248),(71,1228939),(73,70374918848574),(78,131953677680768),(79,70374918914110),(80,136901815558313),(81,14905419600110310195234),(85,117656334762046),(88,16175128745),(91,193522637176920),(95,309521584107388850967010287633),(99,968374534997622918),(101,113643749955257346237980728),(102,14362165337),(103,1035927981128999046),(104,28186771518),(107,16643760217),(108,193522637144144),(109,193521630511121),(112,132506722107595),(113,193522637176912),(118,1585337443753328720),(120,1540278906014588953),(121,11544125578),(123,8892357580805304344770),(126,1932092074401251350),(130,1121528813870096557),(131,14362026042),(132,1540279456911474710),(133,4722879927315247521830),(135,21436154476303134535663187721095340074),(137,4612231017210124419128),(138,9187505471139035340972),(146,4722645736836559159318),(148,4612231017210392854588),(149,38690090862199910749888537),(151,28992077886),(157,27918336062),(159,28723642430),(160,28455206974),(162,4722884429266077171738),(165,70374650413118),(166,4612194984016132833342),(170,132503299317935),(173,136904768463029),(185,11437499272096421175318),(187,1425454),(193,123617129618052973334986786),(195,1914089222441812010),(197,4612194984015730008106),(198,4722848401019082522671),(199,4612194984014522073136),(201,16175112367),(202,1585403422101733468),(206,96768768532615),(214,960671695881713977011655163933),(217,4722911475605067776056),(219,1026919682631098536),(220,136905372663977),(223,16712081577),(224,126452226637885),(228,16174932169),(230,1522263958689046546),(232,15052993573043099418649),(233,14295900366),(235,75264524642109967228846280),(236,14794739153262386675778),(243,8321884203),(244,4612208498113751007292),(246,4722848400468722704410),(249,1499283),(250,14362026012),(251,194620672491619),(255,4722875446807511941168),(258,127007553347719),(259,4722848421910810181674),(260,12214329391),(264,16174669994),(270,132502963167313),(272,68724845953053),(276,1040450275608486038),(277,136343267500048),(281,13825359919),(284,15200693644017212915800),(285,1657386792527921231),(286,132506721845420),(287,11437499272096421175334),(288,1121528813870399654),(289,1035926881885814886),(308,1000293334991506301463919132706),(314,14942425704639981224002),(315,1693419988129865753),(316,1040455773166624934),(318,15053106169082238533698),(320,4125806661722910743014263376384913609589063714),(356,69823804979453883109982342),(357,1121528814205984944),(362,1116996073896149165),(368,193521630543951),(378,227),(387,9187564043776405405867),(404,2535600816102142132265419658395682),(406,132502963200105),(408,13577366650333239771215),(411,103915661418669),(415,1117020816129196200),(427,2031745),(430,15369437304),(438,819754099772031039),(446,13651153631026661179442),(451,549957784193497929607120731413282958934050),(454,114852675792881974466011165),(455,11812593707),(462,14362787926),(465,9187564045974489211056),(485,14351864145614343323654),(487,14942159955973048975366),(489,15089887040847405711394),(491,3481969),(492,3547451),(493,16107814993),(495,3514649),(498,1121528813870317752),(505,2941231),(506,3481903),(507,3547439),(508,132506721951920),(509,108203104088588605979025455),(513,3449143),(516,3547447),(518,1966209),(519,3416379),(525,16643727418),(526,14942313105852063088706),(527,16644014169),(528,136905372336297),(529,1080944184179867760),(530,80273610948636),(531,15052993570294320398402),(533,16643981405),(535,3187027),(537,3449175),(538,3514711),(539,80273610948714),(547,13825187918),(549,16107044957),(550,3383655),(551,136905372664009),(552,3449191),(554,16644751449),(559,3481963),(566,12685009069),(567,13825359953),(570,3449203),(578,15906472108),(581,13825441873),(591,1049465169229701254),(614,14020088508102268911676),(618,1695939),(626,2535581007851665260734022372622370),(647,819735405792378934),(650,1657386792527913033),(651,927821796849270862),(659,1666466560019808338),(665,98967590600828),(673,11745411210),(709,11812593703),(719,80273610948732),(760,196819561537571),(762,13893189713),(764,136354877718617),(766,3449209),(778,3481959),(784,118761684885575),(788,13960339527),(794,3514721),(801,3416445),(803,14315123807345938333762),(805,132503769120943),(825,132506721845357),(826,1085469226834428073),(829,4722762847470978908182),(832,136904768684244),(835,3416435),(845,16174743721),(855,1261591),(856,13208332681418425950255),(867,8560329705972183711912),(891,13356005721448725102666),(892,1121528813870252208),(908,1121530463808970968),(914,1040450275608510671),(917,136905573990583),(918,127008090284167),(919,136904768422005),(923,9187505488733838868674),(927,127008761233513),(928,1612416766616059942),(932,921139219441970303187357958226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2253949,get4 s2253949 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2253949 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x13400780c50139 0x41403b400f881a 0xb601e800c8027 0x8e01683c30045) (w 0x78c0e9848506e1 0xce4395806d0586 0x5540ad815f02f2 0x91408b846d036e)) (q (w 0x192c1cb835d001a 0x8c0bb81330d36 0x360078011032e 0x3e0a58043013d) (w 0x9f2008c00d0739 0x8e05b80d904a6 0x132c0c4800d09dd 0x15e41788576805b))) (q (q (w 0x10e074801e807b 0x422026c2570295 0xf0c2f0406d886a 0xc24f811880ef) (w 0x45c08080f3047a 0x1a2001c64b0266 0x19421c80ed06c2 0x340c184ee8137)) (q (w 0x13a427d84f1035e 0x29e0898504813b 0xdf40b580470399 0xf4c006814f09de) (w 0x7dc0f4818f01f2 0x34420484750096 0xe6c065832b025e 0x112421780650902)))) (q (q (q (w 0xb9413e82750c8e 0xb405382b10572 0x13a427d82d305ae 0x14141c183c509e6) (w 0xca40a78386805b 0xf141cd80cb0656 0x107404e835b0706 0x1a423a8359084e)) (q (w 0x13a427d80d10252 0xe0c01883c509e6 0xad415c80650902 0x12e0168505078a) (w 0x12c032809b0471 0x14141c183c5005a 0x1c01d8240805b 0xee1048176800f))) (q (q (w 0x86010828300e9 0x8ca025c0090af9 0x742034c54b048a 0x140c110804504ba) (w 0x14a4091811f07a6 0x103c03785c70b2a 0x17ac02580490276 0x1774074800d0aca)) (q (w 0x16da037c54b0afa 0xc6c13c81eb01e2 0x42c02180b30baa 0x50421983f500de) (w 0x1594025804901a2 0x177417a857d001a 0x13142a580690b56 0x4cc08c404989c6))))) (q (q (q (q (w 0x1be12a822080d3 0x124262813300d5 0x17ac110850280d7 0xcbc183404b8096) (w 0x26e237804a80eb 0xae1b9802b0231 0x26c26282650bc6 0x12c128806b001a)) (q (w 0x4cc01540498092 0xfe416a823c8057 0x139a025c00d0266 0x95c33d406b8786) (w 0xf0c0f3409b83e2 0x29e1e18532813b 0x167205bc3c30bb1 0xf0c2e640c18786))) (q (q (w 0x3161e184c88187 0xfea064c6af02e1 0x15a2065c01f07e6 0x15206ac00d0786) (w 0xf0c2c040dd85ea 0x2c408280a681bf 0xc741fc40b186ae 0x144209861507f6)) (q (w 0x2740e180490286 0x37c06a81a700ee 0xcbc0ad80b081db 0x2c61ab80ed016e) (w 0x37a06ec00d01b9 0xbc41d38381021e 0x37405b80770092 0x6640e3811d021a)))) (q (q (q (w 0x27406a80b106ae 0xc74065804881db 0x47406e80b701da 0x2740868199038e) (w 0x2c406a835700ee 0x17404b805681db 0x5a401bc039006e 0x48c22b840902de)) (q (w 0x1ac02480cb07f6 0x71c06280c102fe 0x29c05e80f5026a 0xc74197833b016e) (w 0xd5c03b809d0772 0x3b405880d50186 0x1dc33983448073 0x5a4091803680af))) (q (q (w 0xfdc204801f02de 0x5fc035805708c2 0xbc40e380c50182 0x2dc07a8135017a) (w 0xbd40df8055014e 0x274086800d0772 0xd5c06a80c300ee 0x12401c80ed0162)) (q (w 0xe61e18506806f 0x29a01bc0370819 0x103202bc19b0332 0xdc00b80978266) (w 0xdc00b81170772 0x57c053409d8772 0x15c0e383a90372 0x5c206813306ae)))))) (q (q (q (q (q (w 0x27408083b9006e 0xa541178020814f 0xc2c1a4834506fe 0x117c1ef86870be2) (w 0x101420384010c2a 0x304072806302d6 0x31401c806b0186 0xdbc18e80f502fe)) (q (w 0xbc406a80df0286 0x66400c82cb016e 0x15c03b81330142 0xdc00b80a70c96) (w 0xd5c206809d0772 0xc2c310837e8043 0x101420086150d0e 0x37c0a1836f063a))) (q (q (w 0xb2c05b82f101aa 0x4cc05081990032 0x5c053864b00ee 0xe7404e83b9006e) (w 0xd5c206800d0042 0x642c581688033 0x37c0bf80d50286 0x1034053864b0266)) (q (w 0x1241dc8037002e 0x40c1d1864a8033 0xee401b80170202 0x6600c809d06ae) (w 0x71c00680130005 0xdc00b801900ae 0x25c20683570772 0xe1dc8037002e)))) (q (q (q (w 0x5c42048019825e 0xde00181fe8043 0x36201cc7410755 0xc1b140578006) (w 0x1de00183b480d7 0x38a04bc0030761 0xc33d409d8006 0x27e001809e8143)) (q (w 0x192053c0030249 0xc06840658006 0x2de001813a8163 0x502060c003027d) (w 0xc04340c38006 0x316001814a810f 0x632049c0030125 0xc0ca40cb8006))) (q (q (w 0x35600181b281a3 0x51206cc0030719 0xc10340df8006 0x2ae00180aa81c7) (w 0x7b2007c003001d 0xc09540ed8006 0x8e001802281df 0x26a026c0030099)) (q (w 0x4c32540038006 0x29433a40138266 0x29603284908137 0x61a063c0c70a1d) (w 0x1d2079c0c305e2 0x22207ac2410222 0xfec2a840898b16 0x3b207cc5790aee))))) (q (q (q (q (w 0x1cbc04b40ed8286 0xf5c198834d063a 0x3ee21d8643087e 0x12d42698383017d) (w 0x15fc2c084f10ade 0x15bc037857a817f 0x1a07fc58109e2 0x4b41f2871902ba)) (q (w 0x3f406040078262 0x75c029844e81fb 0x29605284cc80a7 0x136a080c34d01e5) (w 0x15740bf835d0312 0x9d41344103801a 0xbc428a80e706f6 0xbdc2e0834d0202))) (q (q (w 0x50c29985870a36 0x1242ba808708ca 0x2e41b680b108ea 0xc0c05983170486) (w 0x2bc05480ad0602 0xf3a073c00d0aba 0x3ac1bf80a3008e 0x404178838b035e)) (q (w 0x146c17b8031014a 0x342ae81430b0e 0x39c2e080b108ea 0x2cc18b82430172) (w 0x8fc00a83010606 0x10242ae810302e6 0x341b680490032 0x2b405485330aea)))) (q (q (q (w 0x10c2e04015815e 0x47400b86c70486 0x542e2808b0326 0x15d41b6801907ee) (w 0x342ae83030602 0x5605780ad0152 0x16c122800501f9 0xa941ce81eb04de)) (q (w 0xc6163824f001a 0x3da023c0150e6d 0x5408a408b802a 0x1e00a80068147) (w 0x32c1e581a90359 0x3b40a1807d00f6 0x33a00ac0b50176 0x1d6006842100ea))) (q (q (w 0x72c0bb80e901c5 0x1ee2b58009039e 0x73c0e5838f01c5 0x15ac03d81330012) (w 0x1c94018822880f7 0x1ee03d858c80fb 0x1f4100801b008d 0x296004856a8037)) (q (w 0x30c22f86f70b39 0x16440e781cb0b1a 0x14a03dc0a500f6 0x18c001857705ea) (w 0x2fc02c804f020e 0x160427882db0092 0x342a884d3096a 0xe0048005048a))))))) (q (q (q (q (q (q (w 0x4cc00183370c95 0xc7404485788007 0x1dc2bb834b06de 0x192c0af81a700be) (w 0x4cc00180a306da 0x2fc21d8643089a 0xb6c04e84390092 0x12d412b858109e2)) (q (w 0x14122800d0aa2 0x12405f81bf0012 0x1412280090aa2 0xe006803b001a) (w 0x95407d82db0139 0xc2bd800509e2 0x15e40d3858100b2 0x17f413b403b8012))) (q (q (w 0x15fc1c18097092e 0x69c2bc834d0076 0x342a880030af6 0xee00484d30b02) (w 0xb6c170808d087d 0x71c08e83db09e2 0x15ec00282450076 0x242c080590006)) (q (w 0xbd439f83308077 0x15dc0f583d70af2 0x15c01780a1087e 0x1412283db020e) (w 0x18c2c080030af6 0x154401d839d09a6 0xe024800d0012 0xc00c40058182)))) (q (q (q (w 0x1be40e986808013 0xbe00180648033 0x29a01dc0030189 0x54064404f8006) (w 0x7cc2b181430a02 0x149400b80b10806 0x1fc2ed80490b86 0x5603d80030af6)) (q (w 0x16c2a180b30041 0x5403f800b0122 0xc024857b0286 0x2c0f985628017) (w 0x56001809e8017 0x5a200bc00302dd 0xc0b840218006 0x15e00180b080a7))) (q (q (w 0x202cc003016d 0x1ec0ec400180f6 0x19603d84e480bf 0x24a03bc0030299) (w 0xc06a407f8006 0x11600180448113 0x882046c07b03a1 0xc05540938006)) (q (w 0x3e001800e812f 0x8a04ec00301dd 0xc01b402380f6 0xb6001802c806f) (w 0x1ba026c0030099 0xc07f406f8006 0xe00180f280f7 0xc416782d100fd))))) (q (q (q (q (w 0x89c1258251011e 0x26e04d869a811f 0x1b2047c081011d 0x274027800506ee) (w 0x62027c18900c6 0x82003c32f000e 0x140200cc17f0166 0xaa2010c507005a)) (q (w 0x1a2016c27b00ce 0x4cc04d8007019e 0x169c27f806f0bb6 0xcc0168437011e) (w 0x33415e85df0bc2 0x1e26f800d055e 0x45a019c04d0981 0x13fa026c13301ea))) (q (q (w 0x1e00385e1008a 0x18e01d821d0111 0xe200dc58f0035 0x5c153817f03d6) (w 0x10da00bc05b0062 0xaa4155827b0406 0x114400b4031811e 0xc400480570812)) (q (w 0x88c2fa803a802f 0x163c00b82af008e 0x5dc00d85d1017a 0x5e0068561000e) (w 0x10d4128862901e1 0x137c2b080050076 0x5c066800d0b66 0x169c0668032802f)))) (q (q (q (w 0x8c2f0401b802e 0x18402e80710002 0xfc0a1823f00a6 0x14842e88049017a) (w 0x137c00685610b7e 0xbc21c85790b4e 0x5dc00b80090812 0x4841404001800e)) (q (w 0xc7411d803700ca 0x5fc0c281810756 0x12402d814302e6 0x1cb421b80810122) (w 0xabc15b82bb005a 0x3742ed802504aa 0x1a1c20480010612 0x164004843908ca))) (q (q (w 0x15842df8521005e 0x169c1cb84df001a 0x6c0038177002e 0x1142f040018af2) (w 0x13fc00085df057a 0x474031400189be 0xbec17e823a800f 0xd3c118806a802f)) (q (w 0x5c04384648037 0x8e160844e802f 0x149a012c0290749 0xa6013807904de) (w 0x264290818b0a61 0x13402a4031812a 0x1762019c00d05ea 0x3401540398382)))))) (q (q (q (q (q (w 0xfe02080428057 0xc740f580e10491 0xf407c85770d62 0x145c0378424807b) (w 0x1d22020c59f0846 0xe94137831d00ee 0x17e2012c397004a 0x362023c2af00fa)) (q (w 0x24a026c34d05b6 0x160425a84f104ca 0x13421240598af6 0x23c01680350b3e) (w 0x21416d84c880bb 0xabc01d801501b6 0x1244002863500ba 0xabc01a405d805e))) (q (q (w 0x14042f38423008a 0x2e047805d0016 0x136132804d0991 0x1342f380730089) (w 0x1640058097010a 0x2e000802f0922 0x86010806f083d 0xc7401481df0d01)) (q (w 0x141c27e807705e2 0x11ec1c080248053 0xaec178805f06f6 0x24c16c84e70bb2) (w 0xa1402b84750052 0x112c0108097055e 0x9603f84470076 0x49c046818107a5)))) (q (q (q (w 0xdc00d84e70992 0x34c1d5831d00ee 0x16c0b9805302fe 0x1cb402080810122) (w 0xc4010802d004a 0x111c2258143002e 0xec157807b012e 0x102400083db00fe)) (q (w 0x2c01784650012 0x35c068400b8092 0x1c2634017801e 0x3a401f801f0456) (w 0x1e00483f70076 0x94401e802b02ed 0x342c084f10126 0xcfa00dc05708a2))) (q (q (w 0x4cc025809b0392 0xdec1d6841e803f 0x11d417880070006 0x50c06580e900ae) (w 0x7c0bb80cb0072 0xaaa003c01b0286 0x67400e8097057e 0xac03a82510116)) (q (w 0x4cc26a80690422 0xc08e832c803b 0xe4074804307f6 0x1c00e81770196) (w 0x2c000801b0286 0x15c228800907ee 0x13c420d80448007 0xc02440078b02))))) (q (q (q (q (w 0x15bc12b80928007 0x6e2c084b509e2 0x8c1bf826f004d 0xabc27e81f505e2) (w 0x20c245807e803b 0xf6406f80510362 0x5da00fc1430012 0x8607280e90422)) (q (w 0x3c0a1801f0039 0x84024805708ea 0x1431a801b002e 0xe000800b0006) (w 0x4a007c04708a9 0x50c02a82410032 0x132a009c00d05ea 0x32c0088083009e))) (q (q (w 0x50c0bb82c901da 0x124102802b05ea 0x5401d842b04a2 0x4006800f000e) (w 0xcc00580030612 0x5a000c0030016 0x122002c0050c6a 0x2400d84090026)) (q (w 0xc0058001000a 0xb401a80c68003 0x11415782b3073a 0x13442778569011e) (w 0x15a2001c00d0002 0x155c12b84ef0126 0x3400084b30006 0x0)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h48 h55 h59 h61 h79 h80 h95 h96 h109 h111 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have good : Claims4 f s2253949 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1789,Z3574,(R (R u1 Z18 1) u2 2)⟩,⟨(R u109 (R u79 Z659 79) 109),(R u34 Z2125 34),Z3858,(R u109 (R u79 Z659 79) 109)⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2577 82) 98),(R Z3957 u78 78),(R u82 Z1107 82)⟩,⟨Z1397,Z2965,(R (R Z4064 u93 93) u126 126),Z1397⟩⟩,⟨⟨Z158,(R Z1874 u45 45),Z3633,Z158⟩,⟨(R u82 (R u65 Z866 65) 82),Z2200,Z3882,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1186,Z2653,(R Z4007 u117 117),Z1186⟩,⟨(R Z1470 u61 61),Z3111,Z4103,(R Z1470 u61 61)⟩⟩,⟨⟨(R u7 Z363 7),(R u98 Z1948 98),Z3762,(R u7 Z363 7)⟩,⟨Z948,Z2257,(R (R Z3913 u72 72) u117 117),Z948⟩,⟨Z1242,Z2699,Z4026,Z1242⟩,⟨(R u96 (R u80 Z1644 80) 96),(R u63 Z3266 63),(R Z4144 u117 117),(R u96 (R u80 Z1644 80) 96)⟩⟩,⟨⟨Z520,(R u48 Z2028 48),Z3809,Z520⟩,⟨(R u82 Z1009 82),(R u63 (R u48 Z2390 48) 63),(R Z3936 u76 76),(R u82 Z1009 82)⟩,⟨Z1337,Z2871,(R Z4045 u117 117),Z1337⟩,⟨(R u98 Z1737 98),Z3439,(R (R Z4161 u117 117) u126 126),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1794,Z3579,(R u65 Z27 65)⟩,⟨(R Z693 u16 16),(R u98 Z2145 98),Z3862,(R Z693 u16 16)⟩,⟨(R u82 Z1120 82),Z2594,Z3981,(R u82 Z1120 82)⟩,⟨Z1404,Z2971,Z4090,Z1404⟩⟩,⟨⟨(R u65 Z237 65),(R Z1901 u117 117),Z3644,(R u65 Z237 65)⟩,⟨(R u82 Z909 82),(R (R Z2219 u111 111) u123 123),Z3886,(R u82 Z909 82)⟩,⟨(R Z1203 u32 32),Z2664,(R Z4011 u121 121),(R Z1203 u32 32)⟩,⟨Z1506,(R (R Z3120 u123 123) u128 128),Z4110,Z1506⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z2005 u111 111) u119 119),Z3773,(R u1 Z423 1)⟩,⟨Z963,(R u109 Z2320 109),(R (R Z3917 u72 72) u126 126),Z963⟩,⟨Z1264,(R (R Z2726 u55 55) u61 61),Z4030,Z1264⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u63 (R u48 Z3272 48) 63),Z4149,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u79 Z555 79),Z2043,Z3828,(R u79 Z555 79)⟩,⟨Z1038,(R u48 (R Z2458 u16 16) 48),(R Z3941 u78 78),Z1038⟩,⟨(R Z1363 u59 59),(R Z2884 u55 55),(R Z4049 u126 126),(R Z1363 u59 59)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3491,(R Z4165 u121 121),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1826 98),Z3593,(R u65 Z31 65)⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u98 Z2160 98),Z3873,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,⟨Z1156,(R (R Z2620 u55 55) u59 59),(R Z3985 u93 93),Z1156⟩,⟨(R u96 Z1421 96),Z2991,Z4095,(R u96 Z1421 96)⟩⟩,⟨⟨Z249,(R u34 Z1916 34),Z3716,Z249⟩,⟨(R u82 (R Z916 u66 66) 82),(R u48 Z2229 48),(R Z3900 u72 72),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,Z2679,(R Z4015 u126 126),Z1215⟩,⟨Z1510,(R Z3199 u61 61),Z4118,Z1510⟩⟩,⟨⟨(R u65 Z449 65),Z2011,Z3787,(R u65 Z449 65)⟩,⟨(R u18 Z971 18),Z2329,(R Z3923 u76 76),(R u18 Z971 18)⟩,⟨(R u18 Z1297 18),Z2757,(R Z4034 u93 93),(R u18 Z1297 18)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3327,(R Z4153 u117 117),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z575,Z2067,Z3833,Z575⟩,⟨(R Z1070 u93 93),Z2499,(R (R Z3945 u78 78) u93 93),(R Z1070 u93 93)⟩,⟨(R Z1367 u59 59),(R (R Z2909 u119 119) u128 128),(R Z4054 u93 93),(R Z1367 u59 59)⟩,⟨Z1763,Z3538,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1837 98),Z3606,(R u65 Z128 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2193 u59 59),Z3878,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2645 u119 119) u123 123),Z3996,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1433 96),(R Z3092 u59 59),Z4099,(R u96 Z1433 96)⟩⟩,⟨⟨(R u7 Z306 7),(R u98 Z1937 98),Z3758,(R u7 Z306 7)⟩,⟨Z926,(R u48 Z2240 48),(R Z3906 u72 72),Z926⟩,⟨(R Z1231 u72 72),Z2690,Z4020,(R Z1231 u72 72)⟩,⟨(R u63 Z1566 63),(R u63 Z3236 63),Z4122,(R u63 Z1566 63)⟩⟩,⟨⟨Z472,Z2021,Z3800,Z472⟩,⟨(R u82 Z997 82),(R u48 Z2344 48),(R Z3929 u76 76),(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),Z2767,Z4039,(R u82 Z1323 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3339,(R Z4157 u126 126),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z618,(R u109 Z2091 109),Z3841,Z618⟩,⟨(R u18 Z1087 18),(R u34 (R u18 Z2551 18) 34),(R Z3950 u78 78),(R u18 Z1087 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R (R Z4060 u93 93) u117 117),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1769,Z3546,Z1769,Z1769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1790,Z3575,(R u65 Z24 65)⟩,⟨Z681,(R u34 Z2126 34),Z3859,Z681⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2583 82) 98),(R (R Z3958 u78 78) u121 121),(R u82 Z1109 82)⟩,⟨Z1398,Z2966,Z4080,Z1398⟩⟩,⟨⟨Z159,(R u109 Z1880 109),Z3637,Z159⟩,⟨(R u18 (R Z900 u2 2) 18),Z2205,Z3883,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1188,Z2654,(R Z4008 u117 117),Z1188⟩,⟨(R Z1471 u61 61),Z3117,Z4107,(R Z1471 u61 61)⟩⟩,⟨⟨(R Z379 u16 16),(R u98 Z1949 98),Z3763,(R Z379 u16 16)⟩,⟨Z960,(R (R Z2271 u76 76) u112 112),(R Z3914 u72 72),Z960⟩,⟨Z1248,(R (R Z2721 u55 55) u61 61),Z4027,Z1248⟩,⟨(R u96 (R u80 Z1646 80) 96),(R u63 (R u48 Z3267 48) 63),Z4145,(R u96 (R u80 Z1646 80) 96)⟩⟩,⟨⟨Z522,(R u48 Z2029 48),Z3823,Z522⟩,⟨(R u82 Z1011 82),(R u48 Z2436 48),(R (R Z3937 u76 76) u121 121),(R u82 Z1011 82)⟩,⟨Z1341,(R Z2880 u55 55),Z4046,Z1341⟩,⟨(R u98 Z1739 98),Z3458,(R Z4162 u121 121),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1795,Z3582,(R u65 Z28 65)⟩,⟨(R Z694 u16 16),(R u98 Z2151 98),Z3863,(R Z694 u16 16)⟩,⟨Z1126,(R (R Z2615 u55 55) u59 59),Z3982,Z1126⟩,⟨Z1410,Z2972,Z4092,Z1410⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1906 34),Z3647,(R u65 Z238 65)⟩,⟨(R u82 Z910 82),(R (R Z2221 u111 111) u123 123),(R (R Z3895 u72 72) u76 76),(R u82 Z910 82)⟩,⟨(R u96 Z1210 96),Z2665,(R Z4012 u121 121),(R u96 Z1210 96)⟩,⟨Z1507,(R (R Z3122 u123 123) u128 128),(R Z4111 u121 121),Z1507⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3774,(R u1 Z426 1)⟩,⟨Z964,(R u125 (R u109 Z2321 109) 125),(R (R Z3918 u76 76) u78 78),Z964⟩,⟨(R (R Z1286 u93 93) u121 121),Z2753,(R Z4031 u121 121),(R (R Z1286 u93 93) u121 121)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3317,Z4150,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z2059 u72 72) u112 112),Z3829,(R u79 Z556 79)⟩,⟨Z1043,(R u48 (R Z2459 u16 16) 48),(R Z3942 u78 78),Z1043⟩,⟨(R Z1364 u59 59),Z2904,(R Z4051 u93 93),(R Z1364 u59 59)⟩,⟨Z1746,Z3495,(R (R Z4166 u121 121) u126 126),Z1746⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1827 98),Z3594,(R (R u65 Z34 65) u66 66)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2170,Z3874,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2630,(R Z3986 u93 93),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1424,Z3007,Z4096,Z1424⟩⟩,⟨⟨Z261,(R u34 Z1922 34),Z3719,Z261⟩,⟨Z917,(R u48 Z2230 48),(R Z3901 u72 72),Z917⟩,⟨(R u96 Z1217 96),Z2680,(R Z4016 u126 126),(R u96 Z1217 96)⟩,⟨Z1519,(R Z3200 u61 61),(R Z4119 u117 117),Z1519⟩⟩,⟨⟨(R u65 Z452 65),(R u48 Z2016 48),Z3789,(R u65 Z452 65)⟩,⟨(R u18 Z972 18),(R u48 Z2341 48),(R (R Z3924 u76 76) u93 93),(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),Z2761,Z4036,(R u18 Z1303 18)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3328,Z4154,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R Z587 u16 16),Z2074,Z3835,(R Z587 u16 16)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2511,(R Z3947 u78 78),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1375,(R (R Z2910 u119 119) u128 128),(R Z4057 u93 93),Z1375⟩,⟨Z1764,Z3539,Z1764,Z1764⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1839 98),Z3613,(R u65 Z129 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2195 u59 59),Z3879,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2646 u119 119) u123 123),Z4002,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1438 96),(R Z3093 u59 59),Z4100,(R u96 Z1438 96)⟩⟩,⟨⟨(R u7 Z307 7),(R u98 Z1942 98),Z3759,(R u7 Z307 7)⟩,⟨Z934,(R u48 Z2241 48),(R Z3907 u72 72),Z934⟩,⟨Z1235,Z2691,Z4021,Z1235⟩,⟨(R u63 Z1568 63),(R u63 Z3246 63),(R Z4123 u126 126),(R u63 Z1568 63)⟩⟩,⟨⟨Z512,(R u48 Z2025 48),Z3801,Z512⟩,⟨(R u82 Z998 82),(R u48 Z2345 48),(R Z3933 u76 76),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z2768,Z4042,(R u82 Z1325 82)⟩,⟨(R u98 Z1730 98),Z3341,(R Z4158 u117 117),(R u98 Z1730 98)⟩⟩,⟨⟨Z624,(R u109 Z2103 109),Z3847,Z624⟩,⟨(R u18 Z1089 18),(R u34 (R u18 Z2557 18) 34),(R Z3953 u78 78),(R u18 Z1089 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),(R Z4061 u93 93),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1777,Z3553,Z1777,Z1777⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1791,Z3577,(R u65 Z25 65)⟩,⟨Z688,(R u34 Z2128 34),Z3860,Z688⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2586 82) 98),(R Z3959 u78 78),(R u82 Z1113 82)⟩,⟨Z1402,Z2968,Z4082,Z1402⟩⟩,⟨⟨Z194,(R u109 Z1887 109),Z3639,Z194⟩,⟨(R u82 Z906 82),Z2211,Z3884,(R u82 Z906 82)⟩,⟨Z1192,Z2655,Z4009,Z1192⟩,⟨(R Z1473 u61 61),(R (R Z3118 u123 123) u128 128),Z4108,(R Z1473 u61 61)⟩⟩,⟨⟨Z406,Z1958,Z3764,Z406⟩,⟨Z961,(R (R Z2275 u76 76) u112 112),(R (R Z3915 u72 72) u121 121),Z961⟩,⟨Z1256,(R (R Z2722 u55 55) u61 61),Z4028,Z1256⟩,⟨(R u96 (R u80 Z1649 80) 96),(R u63 Z3269 63),Z4146,(R u96 (R u80 Z1649 80) 96)⟩⟩,⟨⟨(R u79 Z550 79),(R u48 Z2031 48),Z3826,(R u79 Z550 79)⟩,⟨Z1023,(R u48 Z2446 48),(R Z3938 u76 76),Z1023⟩,⟨Z1342,(R Z2881 u55 55),(R Z4047 u121 121),Z1342⟩,⟨(R u98 Z1740 98),Z3488,Z4163,(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1796,Z3589,(R u65 Z29 65)⟩,⟨(R Z695 u16 16),(R u98 Z2154 98),Z3866,(R Z695 u16 16)⟩,⟨Z1129,(R (R Z2616 u55 55) u59 59),Z3983,Z1129⟩,⟨Z1414,Z2977,(R Z4093 u117 117),Z1414⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1910 34),Z3665,(R u65 Z239 65)⟩,⟨(R u82 Z912 82),(R (R Z2222 u111 111) u123 123),(R (R Z3896 u72 72) u78 78),(R u82 Z912 82)⟩,⟨Z1212,Z2670,Z4013,Z1212⟩,⟨Z1508,Z3195,Z4112,Z1508⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3784,(R u65 Z434 65)⟩,⟨Z966,(R u125 (R u109 Z2322 109) 125),(R Z3921 u76 76),Z966⟩,⟨Z1288,Z2755,Z4032,Z1288⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3318,(R Z4151 u126 126),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z2063 u72 72) u112 112),Z3830,(R u79 Z557 79)⟩,⟨Z1044,(R u48 (R Z2460 u16 16) 48),(R Z3943 u78 78),Z1044⟩,⟨(R Z1365 u59 59),(R (R Z2906 u119 119) u128 128),(R Z4052 u93 93),(R Z1365 u59 59)⟩,⟨Z1751,Z3496,(R Z4167 u126 126),Z1751⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1828 98),Z3595,(R u1 Z102 1)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2172,Z3875,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),Z3992,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 Z1425 96),(R (R Z3016 u121 121) u126 126),(R Z4097 u121 121),(R u96 Z1425 96)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R u34 Z1924 34),Z3722,(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨Z922,(R u48 Z2235 48),(R (R Z3902 u72 72) u93 93),Z922⟩,⟨(R u96 Z1223 96),Z2681,Z4017,(R u96 Z1223 96)⟩,⟨Z1520,(R Z3201 u61 61),Z4120,Z1520⟩⟩,⟨⟨Z460,(R u48 Z2019 48),Z3791,Z460⟩,⟨(R u18 Z981 18),(R u48 Z2342 48),(R Z3927 u76 76),(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),Z2762,Z4037,(R u82 Z1316 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3333,(R Z4155 u121 121),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R Z588 u16 16),Z2080,Z3837,(R Z588 u16 16)⟩,⟨Z1076,(R (R Z2539 u117 117) u121 121),(R Z3948 u78 78),Z1076⟩,⟨Z1381,Z2920,(R Z4058 u93 93),Z1381⟩,⟨Z1766,Z3540,Z1766,Z1766⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1852,Z3620,(R u65 Z130 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2196 u59 59),Z3880,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,Z2647,Z4004,Z1182⟩,⟨(R Z1444 u76 76),(R Z3094 u59 59),(R Z4101 u126 126),(R Z1444 u76 76)⟩⟩,⟨⟨(R u7 Z310 7),(R u98 Z1943 98),Z3760,(R u7 Z310 7)⟩,⟨Z935,(R u48 Z2242 48),(R Z3911 u72 72),Z935⟩,⟨Z1236,Z2696,Z4022,Z1236⟩,⟨(R u63 Z1571 63),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4142,(R u63 Z1571 63)⟩⟩,⟨⟨Z515,(R u48 Z2026 48),Z3803,Z515⟩,⟨(R u82 Z1000 82),(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z3934 u76 76),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R (R Z2804 u117 117) u126 126),Z4043,(R u82 Z1329 82)⟩,⟨(R u98 Z1735 98),Z3399,(R (R Z4159 u117 117) u121 121),(R u98 Z1735 98)⟩⟩,⟨⟨Z626,(R Z2114 u121 121),Z3849,Z626⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2560 18) 34),(R Z3955 u78 78),(R u18 Z1094 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2935 u59 59) u61 61),(R (R Z4062 u93 93) u121 121),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1778,Z3559,Z1778,Z1778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1792,Z3578,(R u65 Z26 65)⟩,⟨(R Z692 u16 16),(R u34 Z2134 34),Z3861,(R Z692 u16 16)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2587 82) 98),(R (R Z3960 u78 78) u126 126),(R u82 Z1115 82)⟩,⟨Z1403,Z2969,Z4088,Z1403⟩⟩,⟨⟨(R u1 Z213 1),(R u109 Z1893 109),Z3641,(R u1 Z213 1)⟩,⟨(R u82 Z907 82),(R (R Z2217 u111 111) u123 123),Z3885,(R u82 Z907 82)⟩,⟨Z1198,Z2656,Z4010,Z1198⟩,⟨Z1500,(R (R Z3119 u123 123) u128 128),(R Z4109 u117 117),Z1500⟩⟩,⟨⟨(R u1 Z421 1),Z1985,Z3765,(R u1 Z421 1)⟩,⟨Z962,(R u125 (R u109 Z2319 109) 125),(R Z3916 u72 72),Z962⟩,⟨Z1260,(R (R Z2724 u55 55) u61 61),(R Z4029 u117 117),Z1260⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 (R u48 Z3270 48) 63),(R Z4147 u121 121),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z2040,Z3827,(R u79 Z551 79)⟩,⟨Z1032,(R u48 Z2456 48),(R (R Z3939 u76 76) u126 126),Z1032⟩,⟨Z1346,(R Z2883 u55 55),Z4048,Z1346⟩,⟨(R u98 Z1742 98),Z3489,(R Z4164 u126 126),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1799,Z3591,(R u65 Z30 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2157 98),Z3868,(R u80 (R u79 Z751 79) 80)⟩,⟨(R Z1151 u55 55),(R (R Z2619 u55 55) u59 59),Z3984,(R Z1151 u55 55)⟩,⟨(R Z1415 u32 32),Z2978,(R Z4094 u117 117),(R Z1415 u32 32)⟩⟩,⟨⟨(R Z244 u71 71),(R u34 Z1911 34),Z3697,(R Z244 u71 71)⟩,⟨(R u82 Z914 82),Z2223,(R Z3899 u72 72),(R u82 Z914 82)⟩,⟨(R u96 Z1213 96),Z2678,Z4014,(R u96 Z1213 96)⟩,⟨Z1509,(R Z3198 u61 61),(R Z4113 u126 126),Z1509⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3786,(R u65 Z446 65)⟩,⟨Z967,(R (R u109 Z2324 109) u111 111),(R Z3922 u76 76),Z967⟩,⟨(R u18 Z1293 18),Z2756,(R Z4033 u126 126),(R u18 Z1293 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3325,(R Z4152 u126 126),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R Z562 u76 76),Z2064,Z3831,(R Z562 u76 76)⟩,⟨Z1052,(R u48 (R Z2461 u16 16) 48),(R Z3944 u78 78),Z1052⟩,⟨(R Z1366 u59 59),(R (R Z2907 u119 119) u128 128),(R Z4053 u93 93),(R Z1366 u59 59)⟩,⟨Z1752,Z3517,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z1836 98),Z3596,(R u1 Z104 1)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2191 u59 59),Z3876,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2642 u119 119) u123 123),Z3994,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u96 Z1427 96),Z3071,(R Z4098 u121 121),(R u96 Z1427 96)⟩⟩,⟨⟨(R u7 Z303 7),(R u98 Z1932 98),Z3756,(R u7 Z303 7)⟩,⟨Z924,(R u48 Z2236 48),(R Z3905 u72 72),Z924⟩,⟨(R u96 Z1226 96),Z2682,(R Z4018 u93 93),(R u96 Z1226 96)⟩,⟨(R (R (R Z1551 u78 78) u93 93) u126 126),(R u63 Z3235 63),(R Z4121 u121 121),(R (R (R Z1551 u78 78) u93 93) u126 126)⟩⟩,⟨⟨Z471,(R u48 Z2020 48),Z3792,Z471⟩,⟨(R u18 Z985 18),(R u48 Z2343 48),(R Z3928 u76 76),(R u18 Z985 18)⟩,⟨(R u82 Z1319 82),Z2763,Z4038,(R u82 Z1319 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3335,Z4156,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R Z590 u16 16),(R Z2086 u45 45),Z3840,(R Z590 u16 16)⟩,⟨(R u18 Z1077 18),Z2541,(R Z3949 u78 78),(R u18 Z1077 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2922,(R Z4059 u93 93),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1768,Z3543,Z1768,Z1768⟩⟩⟩,⟨⟨⟨Z146,Z1855,Z3632,Z146⟩,⟨(R u82 (R u65 Z864 65) 82),Z2198,Z3881,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1185,Z2652,Z4006,Z1185⟩,⟨(R Z1469 u61 61),(R Z3096 u59 59),(R Z4102 u126 126),(R Z1469 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R u98 Z1944 98),Z3761,(R u7 Z316 7)⟩,⟨Z936,Z2252,(R Z3912 u72 72),Z936⟩,⟨Z1239,Z2697,Z4023,Z1239⟩,⟨(R (R Z1574 u15 15) u32 32),(R u63 Z3265 63),(R Z4143 u117 117),(R (R Z1574 u15 15) u32 32)⟩⟩,⟨⟨Z516,Z2027,Z3806,Z516⟩,⟨(R u82 Z1007 82),(R u63 (R u48 Z2388 48) 63),(R (R Z3935 u76 76) u117 117),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),Z2859,Z4044,(R u82 Z1332 82)⟩,⟨(R u98 Z1736 98),Z3437,(R Z4160 u117 117),(R u98 Z1736 98)⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R u34 Z2122 34),Z3854,(R u109 (R u79 Z657 79) 109)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2561 18) 34),(R (R Z3956 u78 78) u117 117),(R u82 Z1103 82)⟩,⟨Z1394,(R (R Z2938 u59 59) u61 61),(R Z4063 u93 93),Z1394⟩,⟨Z1780,Z3572,Z1780,Z1780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
